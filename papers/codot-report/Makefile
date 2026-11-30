OUTDIR = latex.out
all: paper

paper:
	@python3 latexmk.py -synctex=1 -interaction=nonstopmode -pdf -outdir=$(OUTDIR)/ paper.tex
	@cp $(OUTDIR)/paper.pdf .

clean:
	@latexmk -c -outdir=$(OUTDIR)/ paper.tex
	@rm -rf $(OUTDIR)/
