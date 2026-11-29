# Coercions

Lean formalizations of DOT and related coercive calculi, with safety proofs
and type-preserving translations between them.

## The main line: DOT-MNF → FCdot

```
 DotMNF (source)          DotToFCdot (translation)       FCdot (target)
 DOT in monadic           derivations ↦ terms,           explicit-evidence
 normal form              evidence, atoms                coercion calculus
        \                                                       /
         \______________ Runtime (untyped, shared) _____________/
```

**`DotMNF/`** is WadlerFest DOT in monadic normal form: objects with type and
term members, recursive self types, unrestricted intersections, type
selections on variables, and bad bounds admitted.  The body of a recursive
self type may be any type.  It has subtyping, term
and definition typing, a store machine, and an erasure into the runtime.
Its definitions are shared by two safety proofs: the one through FCdot on
this line and the direct one in `CoDot/`.  Its own metatheory is renaming, the erasure
simulation, and a correspondence with the annotated WadlerFest rules.

**`FCdot/`** is the target.  Types are `⊤`, `⊥`, block names `x ∙ ℓ`,
dependent functions, and object types, i.e. telescopes of propositions
(inclusions, equalities, field presence) over a self block.  Evidence is a
proof-term language for inclusion, equality, and presence; there is no
subsumption.  Object literals carry witnesses and fields only, and the
store binds each location transparently, so a block name is defined by the
stored literal.  The metatheory: a checker with completeness, preservation,
progress, erasure simulations in both directions, and canonical forms of
closed evidence over a typed store, obtained by a structural normalizer that
turns any closed inclusion into a head form and any atom into a view of its
object type.  Canonical forms are what makes application through casts
executable and progress provable without inverting evidence syntactically.

**`DotToFCdot/`** translates derivations: types homomorphically, with
declaration-shaped types becoming object types over a fresh self and every
other shape becoming the single self-bound proposition `⊑ ⟦B⟧`, which is
what makes an intersection with a non-declaration operand translatable;
subtyping derivations to closed evidence; variable typings to atoms rooted
at the variable; terms to terms with the same erasure.  Its theorems are
typedness of the translation, erasure equality `⌊h.translate⌋ = ⌊t⌋`,
coherence, `dot_safety` (a closed well-typed DOT-MNF program never gets
stuck, proven by running the translation alongside), and the consistency of
every store reachable by a translated program.

**`Runtime.lean`** is the untyped language both machines erase into, with
objects that keep their term members.

**`Frontend/`** is a front end for the source language and is not part of the
metatheory.  A program is written in the paper's notation inside a `dot%`
quotation.  The programmer may leave out the domain of a lambda and the self
type of an object literal.  An elaborator fills them from the expected type of
the term, and rejects the program with the compiler's missing parameter type or
cyclic reference where it cannot.  Name resolution and let-insertion turn the
program into DOT-MNF in monadic normal form, a typer returns the `DotMNF.HasTy`
derivation rather than an answer, and the pipeline sends that derivation
through the translation, past the target's checker, and into either machine
written as a function.  What the front end proves is that composition and
nothing about the calculus.  The typer follows the subtype checker of the
Scala 3 compiler in its case order and takes no middle type from the context.
It runs on one fuel tank and reports a recursion limit when the tank runs
short.  It is sound by construction, because it returns the derivation, and
complete up to that limit with respect to its algorithmic judgment.  It
rejects the examples E1, E3 and E4, as scalac does, and their variants E1s and
E3s, which write the middle type, compile.  Every definition is structural, so
each example's verdict is a theorem the kernel checks.  It builds as the library
`Frontend`, which is not a default target, so the metatheory does not wait on
it.  See [Frontend/README.md](Frontend/README.md).

## The second line: OOPSLA 2016 DOT and FCdotR

**`Oopsla16/`** ports the DOT calculus of Rompf and Amin (OOPSLA 2016) from its Coq artifact
(`minidot`, `oopsla16/dot.v`).  Unlike the WadlerFest DOT of the main line, it has recursive
subtyping: `stp_bindx` proves `μ(z. S) <: μ(z. T)` from `S <: T` under the assumption `z : S`.
WadlerFest DOT only packs a variable into a recursive type or unpacks it.  Objects hold methods,
types include unions, and terms are not in normal form.  Type selections in subtyping go through a
variable typing, `htp`, with no packing rule, and `PackingCounterexample` shows that adding one is
unsound.  Its front end, the library `Oopsla16Frontend` in
[Oopsla16/Frontend/](Oopsla16/Frontend/README.md), writes, types, elaborates, checks and runs
programs in the paper's notation.  Its typer follows the subtype checker of the Scala 3 compiler
and is complete up to its recursion limit.

**`FCdotR/`** is its target with explicit evidence.  It keeps `Oopsla16`'s types, so the type
translation is the identity, and its coercion `bindx` is checked under the self assumption that
`stp_bindx` needs.  The main line's target FCdot has no rule that checks a coercion under an assumption
about the self, so this line has a target of its own.  The headline is
`Oopsla16.oopsla16_safety`: a closed program typed over the empty store never gets stuck on
`Oopsla16`'s own machine.  It is proved by elaborating the program into FCdotR and simulating the
run there.  An executable checker decides FCdotR typing and is proved sound and complete.  The
line shares only `FCdot/Debruijn.lean` with the main line.  See [`Oopsla16/README.md`](Oopsla16/README.md)
and [`FCdotR/README.md`](FCdotR/README.md).

**`coq/oopsla16/`** at the repository root proves, in the reference's own Coq definitions, that
packing in `htp` is unsound and what the port's restrictions cost.

Axioms throughout both lines: `propext` and `Quot.sound`.  Neither line contains `sorry`, `axiom`,
`partial` or `native_decide`.  The main line's examples E1 to E5 and its acceptance test E8 (the
refinement `x.A ∧ {a : ⊤}` of an abstract type) have equal erasures on the two sides.  The
target side is decided in the kernel.  The source side is a derivation built by hand.

## The third line: full pDOT and FCp

**`PDot/`** is full pDOT (Rapoport and Lhoták, OOPSLA 2019) by coercions, a tree of its own.  The
source transcribes pDOT's Coq formalization rule for rule: paths of any length, singleton types,
fields that hold paths, lambdas or nested literals, and the replacement of a path by its alias.
Every source derivation translates to a typed term of the coercion calculus FCp, whose machine is
pDOT's reduction with casts, and FCp is type safe.  The source and an untyped runtime agree step
for step, and the FCp machine agrees with the runtime up to steps that keep the erasure.  So
`PDot.safety` holds of pDOT's own reduction and lookup: in a configuration that a typed closed
program reaches, the term is a normal form or the configuration steps, and a path in focus has a
safe lookup.  `PDot.reachable_typed` gives every reachable configuration an FCp state typed at the
translated type with the same erasure, over a store that proves no `⊤ ≤ ⊥`.  The restrictions of
`Paths/` on fields, replacement, singleton-typed variables and `let` over a path do not apply here.
Library `PDot`, see [PDot/README.md](PDot/README.md).

pDOT's disjunctive safety, that a run ends or diverges, is not stated, since its proof needs
excluded middle.  FCp types some terms that pDOT rejects, among them the reflexive singleton
`x : x.type`, and its theorems cover them.  The path layer is imported from `Paths/FCdot` and the
Paths tree does not change.  Axioms: `propext` and `Quot.sound`.

The pDOT front end, the library `PDotFrontend` in [PDot/Frontend/](PDot/Frontend/README.md), writes,
types, checks and runs pDOT programs in the paper's notation under `pdt%`.  It fills a lambda's
domain, a literal's self type and the declared type of a lambda field, and returns the
`PDot.Source.HasTy` derivation, so it is sound by construction.  A path stays a path, so programs
that the paths front end rejects compile here, among them a path as an argument (R7) and a
singleton used at the type of its path (R2).  It is not a default target.

**`Nominal/`** is pDOT-C, pDOT with classes and traits (plan XII), a copy of `PDot/` that adds one source
definition, two source rules and a class primitive in the target, and leaves `PDot/` as plan X left it.  A
class definition `{class C = T}` declares `C` with the bounds `⊥` and `T`, and the seal gives `T <: p.C` only
inside the literal that defines `C`.  The target FCn is FCp with a class entry and a seal, and
`Nominal.safety`, `Nominal.reachable_typed` and `Nominal.reachable_run` carry FCn's safety to pDOT-C as the
PDot tree does for pDOT.  A class-free program types as in pDOT.  The front end, the library `NominalFrontend`
in [Nominal/Frontend/](Nominal/Frontend/README.md), reads the notation under `pdc%` and Scala files with classes
and traits.  Its search is nominal: every subtyping into a class type that it derives goes up through declared
parents, aliases and `⊥`, and a compiled program seals a value at a class only at a constructor's instance.
What the tree takes from Martres' thesis, and what it does otherwise, is a section of
[Nominal/README.md](Nominal/README.md).  Library `Nominal`, a default target.

## Extensions

Each extension copies a base tree, named in its `BASE` file, into a library of its own, keeps
every theorem of that base, and is a default target.

**`Captures/`** models Scala 3's capture checking the DOT way.  A type is a shape with a capture
set, `S ^ C`, and a capture parameter is a capture member of an object.  The target proves that along a
run from a typed state the use set only shrinks, up to renaming (`capture_prediction`), that the
root a state reads lies in its use set (`inspects_covered`), and, from the two, that a capability
that is not a root of the use set is never read (`effect_safety`, which also assumes a typed
store and has content at a rigid or star capability binder only).  The source inherits the first and the last over a platform as `dot_capture_prediction`
and `dot_effect_safety`.  Library `Captures`, see [Captures/README.md](Captures/README.md).  Its front end, the library
`CapturesFrontend` in [Captures/Frontend/](Captures/Frontend/README.md), writes, types, checks and
runs programs in the paper's notation, and its typer inserts the boxes and unboxings a program
leaves out.  The typer follows the subtype checker and the subcapturing of the Scala 3 compiler and
is complete up to its recursion limit.

**`CapturesCC/`** models capture checking the way the Scala 3 compiler does it, with scopes, levels
and fresh capabilities, as a copy of `Captures/`.  `source_lvl_safety` says that
in a well-formed context, if a source subcapturing `C <: D` reads no capture bound and every
resolution of `D` is confined to a root `r`, then so is every resolution of `C`.  Its instance `W5_no_escape` says that no such subcapturing
puts `{f}` below the platform capability in the `withFile` callback's context.  It says nothing
about a derivation that reads a capture bound.  Every prediction theorem of
`Captures/` holds.  Library `CapturesCC`, see [CapturesCC/README.md](CapturesCC/README.md).  Its front end, the library
`CapturesCCFrontend` in [CapturesCC/Frontend/](CapturesCC/Frontend/README.md), writes, types,
checks and runs programs in the paper's notation, and rejects the `withFile` escape with a
certificate at the goal its typer reached.  The typer follows the subtype checker, the
subcapturing and the levels of the Scala 3 compiler and is complete up to its recursion limit.

**`Classifiers/`** adds the capability classifiers of Capless(K) to a copy of `CapturesCC/`.  A
library can classify its capabilities, say as `Control`, and `cap.only[Control]` then stands for
the capabilities of that class alone.  `classified_effect_safety` says that a program whose use set
has kind `φ` never reads a capability classified outside `φ`, and the source inherits it as
`dot_classified_effect_safety`.  Library `Classifiers`, see [Classifiers/README.md](Classifiers/README.md).  Its front end, the library
`ClassifiersFrontend` in [Classifiers/Frontend/](Classifiers/Frontend/README.md), writes, types,
checks and runs programs over classified platforms in the paper's notation, and proves of
`Try.apply` that a run reads only `Control` capabilities.  The typer follows the subtype checker,
the subcapturing and the levels of the Scala 3 compiler, searches kinds by the same algorithm, and
is complete up to its recursion limit.

**`Paths/`** adds pDOT's paths `x.a.b` and singleton types to a copy of the main line.  Scala types
mention such paths all the time, as in `x.a.T`, while WadlerFest DOT selects types on variables
only.  It keeps `dot_safety` and passes two of gDOT's tests, `acceptance_fig2` and
`acceptance_gdot3_any`.  Library `Paths`, see [Paths/README.md](Paths/README.md).  Its front end,
the library `PathsFrontend` in [Paths/Frontend/](Paths/Frontend/README.md), writes, types, checks
and runs programs in pDOT's notation, gDOT's Fig. 2 among them.  Its typer follows the subtype
checker of the Scala 3 compiler and is complete up to its recursion limit.

## DOT with coercions, proved directly (`Direct/`)

**`Direct/`** collects the direct coercion-evaluation line, which keeps DOT/pDOT types
unchanged, attaches explicit casts to terms, and normalizes casts into immutable views
without an FC target or runtime proxy store:

- **[Direct/CoDot/](Direct/CoDot/README.md)** proves safety of plain DOT-MNF and the
  WadlerFest presentations by annotation, coercion evaluation, and erasure.
- **[Direct/CoDotFix/](Direct/CoDotFix/README.md)** extends `CoDot` with guarded
  coinductive subtyping (`fix` + lazy sealing), native union types with distributivity,
  and non-dependent unfolding (`unfoldFree`), with unconditional constructive termination.
- **`Direct/CoPDotFix/`** scales `CoDotFix` to all 33 rules of full pDOT (multi-step
  paths, nested literals, singleton aliases, `PathSafe`) plus guarded cycles and unions,
  including proved-sound computable runners.

The accompanying technical report lives in [../../papers/codot-fix/](../../papers/codot-fix/).

## Selective transitivity

**`Selective/`** defines two calculi in which primitive subtyping has no transitivity rule and the
only coercions are `step[S,T]` and `c ; d`: one for full System F-sub and one for WadlerFest DOT in
monadic normal form.  Each has its own typing and a direct type safety proof for erased execution,
and each is related to its plain source system by an elaboration computed from a typing derivation
and by erasure.  In DOT the receiver of a type selection can carry a cast, written inside the
endpoint of a step.  Library `Selective`, see [Selective/README.md](Selective/README.md).

## Scala syntax

**`ScalaSyntax/`** is the reader that the Scala-syntax front ends share, the library `ScalaSyntax`.
It reads the characters of a `.scala` file into a syntax tree and prints a tree back to text.  It
refuses a file with a position and a reason, and it takes only layouts that scalac reads alike with
and without `-no-indent`.  Every definition is structural, so the kernel runs the reader on the bytes
of a file.  The vanilla front end translates the tree into its surface syntax in
`Frontend/Scala.lean`, and its commands read files in `Frontend/ScalaCmd.lean`.  See
[ScalaSyntax/README.md](ScalaSyntax/README.md).

**`ScalaCorpus/`** judges the corpora of Scala files under `scala/` in the kernel, one module per
front end.  The library `ScalaCorpusVanilla` reads each of the 169 files of `scala/vanilla/` at build
time and proves the kind of the vanilla front end's outcome on its bytes, and for 77 of them that the
file and an example program resolve to the same term.  The claim it backs is that every corpus file
the front end accepts, scalac 3.8.4 accepts too, apart from the files of `disagree/`.  The kernel
proves our side of each file.  scalac's side is tested by the harness `scripts/scala/Agree.lean` and
not proved.  See [ScalaCorpus/README.md](ScalaCorpus/README.md) and
[scala/README.md](../../scala/README.md).  `ScalaCorpusPDot` and `ScalaCorpusNominal` do the same for the 78 files
of `scala/pdot/` and the 115 files of `scala/nominal/`.

## Earlier targets, standalone

**`FCsub/`** is System F-sub with explicit coercions, telescope-constrained
quantifiers, and head-contractive recursive projections, with preservation, progress,
and a complete checker.

**`ManySortedFC/`** is the static layer of a two-sorted target with type and
capture sorts: syntax, checked logical evidence, sound and complete
checkers, theory models and maps, consistency models, and a classifier-kind
algebra.  It has no operational semantics.

Each directory has a README. The papers and slides live in top-level [../../papers/](../../papers/):

- **`papers/fcdot/`** is a tutorial report on the main FCdot line (acmart, `latexmk -pdf main.tex`) for a reader who knows System F but not DOT, with a table mapping its results to the Lean declarations.
- **`papers/fcdot-captures/`** is its sequel, a tutorial report on `Captures/`, `CapturesCC/` and `Classifiers/` (`make`, which builds `../fcdot/` first for its cross-references).
- **`papers/codot-fix/`** is the technical report on the `Direct/` coercion-evaluation line (`CoDotFix` and `CoPDotFix`, `make`).
- **`papers/presentation/`** holds the slide deck.
