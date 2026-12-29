# When can one identify $r$ parameters with $r+1$ experiments in which the first $r$ are predetermined?

A short note by Eduardo D. Sontag. This repository also contains a Lean 4 + Mathlib
formalization of the topological core of the argument, which is not part of the note itself.

Let $\beta(x,u)$ be a real-analytic response, with parameter $x\in\mathbb R^r$ and input
$u\in\mathbb R^m$, normalized so that $\beta(0,\cdot)\equiv0$. A generic set of $r+1$ inputs
distinguishes the base point from every parameter distinguishable from it, and $r$ inputs do not
suffice in general. The note asks when $r$ *prescribed* inputs can be completed by one more
generic input. It shows that this holds if the Jacobian of the prescribed measurements is
invertible at every parameter that they fail to distinguish from the base point but that is
distinguishable from it, gives a rank version of this condition, and includes very simple
examples showing that some hypothesis is needed.

## Contents

- `note/generic-completion.tex`, `note/generic-completion.pdf`: the note.
- `lean/`: a Lake project with the formalization `GenericCompletion.lean`, pinned to
  Lean `v4.38.0-rc2` and Mathlib commit `0da687ccd4a49a248f756f61bdae3163d5adebb6`.

## Building

The note (pdflatex with TeX Live; uses newtx, enumitem, pgfplots, hyperref):

```bash
cd note && latexmk -pdf generic-completion.tex
```

The formalization (needs [elan](https://github.com/leanprover/elan)):

```bash
cd lean && lake exe cache get && lake build
```

The file compiles without errors or warnings, and all its theorems depend only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`. It writes `b` for the response
that the note calls $\beta$, and its docstrings refer to the numbering of the note.

## References

- [M20] B.S. Mityagin, The zero set of a real analytic function, *Mathematical Notes* 107
  (2020) 529–530, [doi:10.1134/S0001434620030189](https://doi.org/10.1134/S0001434620030189).

- [S96] E.D. Sontag, Critical points for least-squares problems involving certain analytic
  functions, with applications to sigmoidal nets, *Advances in Computational Mathematics* 5
  (1996) 245–268, [doi:10.1007/BF02124746](https://doi.org/10.1007/BF02124746).
- [S02] E.D. Sontag, For differential equations with r parameters, 2r+1 experiments are enough
  for identification, *Journal of Nonlinear Science* 12 (2002) 553–583,
  [doi:10.1007/s00332-002-0506-0](https://doi.org/10.1007/s00332-002-0506-0).
