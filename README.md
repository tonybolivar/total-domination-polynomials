# Total Domination Polynomials: Disproof of the Alikhani-Jafari Conjectures

Formal Lean 4 proofs and zero-float verification scripts accompanying the paper:

> **Non-Unimodality and Root Distributions of Total Domination Polynomials: Disproving the Alikhani-Jafari Conjectures**

Settling both **Conjecture 2.9** (unimodality of $D_t(G, x)$) and **Conjecture 3.10** (integer roots of $D_t(G, x)$) from S. Alikhani & N. Jafari (*"On the roots of total domination polynomial of graphs"*, `arXiv:1605.02222`, 2016; *J. Discrete Math. Sci. Cryptogr.* **23**(4), 2020, 795-807).

## Repository Layout

- `lean/`: Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.35.0`, no Mathlib, zero `sorry`, zero `native_decide`):
  - `TotalDomDisproof.lean`: Formally verifies:
    - `connected_counterexample_AlikhaniJafariConjecture2_9` & `not_AlikhaniJafariConjecture2_9` ($n = 5{,}068$ connected counterexample $G_{\mathrm{clq}}^*$ via pure-kernel Kronecker substitution at $B = 2^{5070}$).
    - `every_neg_int_le_neg2_is_totalDom_root`, `not_AlikhaniJafariConjecture3_10` ($n = 10$ connected bipartite counterexample $S(K_4)$ with root $-4$), and `integer_root_totalDom_iff` (exact integer-root set $\mathbb{Z}_{\le 0}$).
  - `lean-toolchain` & `lakefile.toml`: Pinned toolchain configuration.
- `scripts/verify_all.py`: Standalone zero-float Python 3 verifier (standard library only, pure `int` and `Fraction` arithmetic): 29 $2^n$ brute-force open-neighborhood checks, full-spectrum exact integer audits of all three compact witnesses ($n = 5{,}068$, $6{,}852$, $7{,}605$), Theorem 3 rational bounds, and the 153-interval exact rational certificate for Theorem 4 ($\Delta \le 20$).
- `scripts/generate_figures.py`: Regenerates `paper/fig_profiles.tex` directly from exact integer spectra.
- `paper/`: LaTeX source (`main.tex`, `fig_profiles.tex`) and compiled PDF (`main.pdf`).

## Reproducing All Checks

### 1. Lean 4 Formalization (~10 seconds)
Requires Lean 4 `v4.35.0` (e.g., via `elan`, which reads `lean/lean-toolchain` automatically):

```bash
cd lean
lake build
```

All five main theorems depend exclusively on Lean's standard foundational axioms:
```text
[propext, Classical.choice, Quot.sound]
```

### 2. Zero-Float Python Verification (~45 seconds)
Requires Python 3.10+ (standard library only):

```bash
python3 scripts/verify_all.py
```

### 3. Building the Paper
```bash
cd paper
pdflatex main.tex && pdflatex main.tex
# or: tectonic main.tex
```
