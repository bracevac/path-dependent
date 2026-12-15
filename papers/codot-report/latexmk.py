#!/usr/bin/env python3
"""Wrapper for latexmk that filters verbose output.

Passes all arguments through to latexmk, logs full output to latexmk.log,
and shows only error messages in the console.
"""

import subprocess
import sys
import re
import os
import shutil

LOGFILE = "latexmk.log"
TERM_WIDTH = shutil.get_terminal_size((80, 24)).columns
CLEAR_LINE = "\r\033[2K"

# Patterns
# With -file-line-error, pdflatex outputs: ./path/file.tex:42: Error message
FILE_LINE_ERROR_RE = re.compile(r"^(\./[^\s:]+):(\d+): (.+)")
ERROR_RE = re.compile(r"^!")
FATAL_RE = re.compile(r"Fatal error|Emergency stop")
BIBER_ERROR_RE = re.compile(r"^ERROR - ")
LINE_REF_RE = re.compile(r"^l\.(\d+)\s")
PROGRESS_RE = re.compile(r"^Latexmk: applying rule '([^']+)'")

CONTEXT_LINES = 3
RULER_WIDTH = 60

# ANSI colors
DIM = "\033[2m"
RED = "\033[31m"
BOLD = "\033[1m"
RESET = "\033[0m"


def read_source_context(filepath, lineno):
    """Read source file and return context lines around lineno (1-indexed)."""
    try:
        with open(filepath) as f:
            lines = f.readlines()
    except (OSError, UnicodeDecodeError):
        return None

    start = max(0, lineno - 1 - CONTEXT_LINES)
    end = min(len(lines), lineno + CONTEXT_LINES)
    width = len(str(end))

    result = []
    for i in range(start, end):
        num = i + 1
        text = lines[i].rstrip("\n")
        if num == lineno:
            result.append(f"  {RED}{BOLD}{num:>{width}} │ {text}{RESET}")
        else:
            result.append(f"  {DIM}{num:>{width}} │{RESET} {text}")
    return result


def render_error(error_msg, filepath, lineno):
    """Render a formatted error block with source context."""
    ruler = "─" * RULER_WIDTH
    print()
    print(f"{RED}{BOLD}{ruler}{RESET}")

    # Error message
    msg = error_msg.lstrip("! ").strip()
    print(f"  {RED}{BOLD}Error:{RESET} {msg}")

    # Location and source context
    if filepath and lineno:
        print(f"  {DIM}{filepath}:{lineno}{RESET}")
        print()
        context = read_source_context(filepath, lineno)
        if context:
            for line in context:
                print(line)

    print(f"{RED}{BOLD}{ruler}{RESET}")


def find_latex_log(args):
    """Find the LaTeX log file path from CLI args."""
    outdir = "."
    for j, arg in enumerate(args):
        if arg.startswith("-outdir="):
            outdir = arg.split("=", 1)[1].rstrip("/")
        elif arg == "-outdir" and j + 1 < len(args):
            outdir = args[j + 1].rstrip("/")
    # Try outdir first, then project root
    for path in [os.path.join(outdir, "paper.log"), "paper.log"]:
        if os.path.exists(path):
            return path
    return None


def recover_errors_from_log(args):
    """Parse the LaTeX .log file to find errors when latexmk skips compilation."""
    logpath = find_latex_log(args)
    if not logpath:
        return 0

    try:
        with open(logpath, errors="replace") as f:
            lines = f.readlines()
    except OSError:
        return 0

    errors = 0
    i = 0
    while i < len(lines):
        line = lines[i].rstrip("\n")

        # Check for file:line: style error
        fl_match = FILE_LINE_ERROR_RE.match(line)
        if fl_match:
            filepath, lineno = fl_match.group(1), int(fl_match.group(2))
            render_error(fl_match.group(3), filepath, lineno)
            errors += 1
        elif ERROR_RE.search(line):
            error_msg = line
            error_lineno = None
            error_file = None
            # Scan ahead for l.NNN
            for j in range(i + 1, min(i + 10, len(lines))):
                ref = LINE_REF_RE.match(lines[j].rstrip("\n"))
                if ref:
                    error_lineno = int(ref.group(1))
                    break
            render_error(error_msg, error_file, error_lineno)
            errors += 1
        i += 1
    return errors


def main():
    # Inject -file-line-error so pdflatex reports file:line: on errors
    cmd = ["latexmk", "-file-line-error"] + sys.argv[1:]

    errors = 0
    phase = ""

    # State for collecting error blocks
    in_error = False
    error_msg = ""
    error_file = None
    error_lineno = None

    proc = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )

    with open(LOGFILE, "wb") as log:
        for raw_line in proc.stdout:
            log.write(raw_line)
            line = raw_line.decode("utf-8", errors="replace").rstrip("\n")

            # Progress: track current phase
            prog = PROGRESS_RE.match(line)
            if prog:
                phase = prog.group(1)

            # Update status line: phase + latest output
            if phase and not in_error:
                prefix = f"  {phase}: "
                max_tail = TERM_WIDTH - len(prefix) - 1
                tail = line[:max_tail] if len(line) > max_tail else line
                print(f"{CLEAR_LINE}{DIM}{prefix}{tail}{RESET}", end="", flush=True)

            # Check for file:line: style error (from -file-line-error)
            fl_match = FILE_LINE_ERROR_RE.match(line)

            if fl_match:
                print(CLEAR_LINE, end="")
                errors += 1
                # Flush any pending error block first
                if in_error:
                    render_error(error_msg, error_file, error_lineno)
                    in_error = False
                render_error(fl_match.group(3), fl_match.group(1), int(fl_match.group(2)))
            elif ERROR_RE.search(line):
                print(CLEAR_LINE, end="")
                if in_error:
                    render_error(error_msg, error_file, error_lineno)
                in_error = True
                error_msg = line
                error_file = None
                error_lineno = None
                errors += 1
            elif in_error:
                # Look for l.NNN to get line number
                ref = LINE_REF_RE.match(line)
                if ref:
                    error_lineno = int(ref.group(1))
                    render_error(error_msg, error_file, error_lineno)
                    in_error = False
                elif line == "":
                    render_error(error_msg, error_file, error_lineno)
                    in_error = False
            elif FATAL_RE.search(line):
                print(CLEAR_LINE, end="")
                errors += 1
                print(f"{RED}{BOLD}  Fatal: {line}{RESET}")
            elif BIBER_ERROR_RE.search(line):
                print(CLEAR_LINE, end="")
                errors += 1
                print(f"{RED}{BOLD}  Biber: {line}{RESET}")

    # Flush any pending error
    if in_error:
        render_error(error_msg, error_file, error_lineno)

    rc = proc.wait()

    # If latexmk failed but we saw no errors (e.g. cached failure, no recompilation),
    # recover errors from the LaTeX log file.
    if rc != 0 and errors == 0:
        errors = recover_errors_from_log(sys.argv[1:])

    # Summary — clear the status line first
    print(CLEAR_LINE, end="")
    if rc == 0:
        print(f"Build succeeded. {errors} error(s).")
    else:
        print(f"Build failed (exit code {rc}). {errors} error(s).")
    print(f"Full log: {LOGFILE}")

    sys.exit(rc)


if __name__ == "__main__":
    main()
