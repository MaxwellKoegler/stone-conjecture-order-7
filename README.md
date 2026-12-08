# Stone's conjecture for matrices of order seven

Maxwell Koegler · [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24854774.svg)](https://doi.org/10.5281/zenodo.24854774) · [PDF](Koegler_Stone_conjecture_order_7.pdf) · source: `main.tex` · Lean proof: [`lean/`](lean/)

In 1981 R. E. Stone conjectured that every fully semimonotone Q₀-matrix is a P₀-matrix, a question from the theory of linear complementarity problems. It has been settled one order at a time: Murthy and Parthasarathy proved it for order at most 4, and last month Cao proved it for order at most 6. This paper proves it for order 7. The proof re-derives every result of Cao's that it uses, so it does not depend on his preprint, and it doesn't need the 1995 block-form theorem that his argument rests on.

## Formally verified

The main theorem is formally verified in Lean 4 with Mathlib (`lean/`):

```lean
theorem Stone.stone_conjecture_le_seven {ι : Type} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι ≤ 7) (A : Matrix ι ι ℝ) (hE : E0f A) (hQ : Q0 A) : P0 A
```

The definitions of E0, E0f, Q0 and P0 in `lean/Stone7/Defs.lean` are the standard ones. The proof has no `sorry` and adds no axioms; `#print axioms` gives Lean's three standard axioms plus three finite checks evaluated with `native_decide`, which trusts Lean's compiler (they also pass in Lean's interpreter). The definitions and the pivot calculus are adapted from Asad Shahab's [formalization of the order-five case](https://github.com/Asad-Shahab/math-results); see `lean/NOTICE`. `lean/VERIFICATION.md` describes the modules, the route and the points where it differs from the paper.

To build (about 30 minutes, almost all of it the three checks):

```
cd lean
lake exe cache get
lake build
```

## Checking the work by hand

The finite sign-level statements in the paper were also checked by independently written Python programs in exact integer and symbolic arithmetic (Python 3 with SymPy). They are in `anc/`: `lemmas/` for the frame lemmas, `n7/` for order seven, and `n8/` for the order-eight observations. Appendix A of the paper lists every command; the `.out` files are the outputs of our runs.

An AI system was used in developing and checking the proof (see the paper's acknowledgements). The paper hasn't yet been read by an independent human expert, so corrections and questions are very welcome: open an issue or email max.koeg@gmail.com.

## Citing and license

Please cite the Zenodo record: Maxwell Koegler, *Stone's conjecture for fully semimonotone Q0-matrices of order seven*, preprint (2026), [doi:10.5281/zenodo.24854774](https://doi.org/10.5281/zenodo.24854774). The paper is licensed under CC BY 4.0, the Python code under the MIT License, and the Lean code under the Apache License 2.0; see `LICENSE` and `lean/NOTICE`.
