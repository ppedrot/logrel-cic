all: CoqMakefile
	$(MAKE) -f CoqMakefile

CoqMakefile: _CoqProject
	rocq makefile -f _CoqProject -o CoqMakefile

# Regenerates the syntax from its signature; needs autosubst-ocaml >= 1.1.
# The patch fixes the allfv lemmas for binders of two variables (tIdElim, tAccElim).
autosubst:
	autosubst -allfv -f -s urocq -v ge813 -p ./logrel/AutoSubst/Ast_preamble -no-static -o ./logrel/AutoSubst/Ast.v ./logrel/AutoSubst/Ast.sig
	patch --no-backup-if-mismatch ./logrel/AutoSubst/Ast.v ./logrel/AutoSubst/Ast.patch

clean: CoqMakefile
	$(MAKE) -f CoqMakefile clean
	rm -f CoqMakefile CoqMakefile.conf

.PHONY: all autosubst clean
