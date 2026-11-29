# Total Domination Polynomials: Disproof of the Alikhani-Jafari Conjectures

Formal Lean 4 proofs and zero-float verification scripts accompanying the paper:

> **Non-Unimodality and Root Distributions of Total Domination Polynomials: Disproving the Alikhani-Jafari Conjectures**

Settling both **Conjecture 2.9** (unimodality of $D_t(G, x)$) and **Conjecture 3.10** (integer roots of $D_t(G, x)$) from S. Alikhani & N. Jafari (*"On the roots of total domination polynomial of graphs"*, `arXiv:1605.02222`, 2016; *J. Discrete Math. Sci. Cryptogr.* **23**(4), 2020, 795-807).

## Repository Layout

- `lean/`: Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.35.0`, no Mathlib, zero `sorry` in the proof development, zero `native_decide`):
  - `Challenge.lean`: Self-contained, human-auditable statement file defining `SimpleGraph`, `NoIsolated`, `IsConnected`, `IsBipartite`, open-neighborhood `IsTotalDom`, `totalDomCoeff`, `IsUnimodal`, `AlikhaniJafariConjecture2_9`, `polyEvalInt`, `AlikhaniJafariConjecture3_10`, and the five main theorems.
  - `TotalDomDisproof.lean` & `Solution.lean`: Complete pure-kernel proofs of:
    - `TotalDomDisproof.connected_counterexample_AlikhaniJafariConjecture2_9` & `TotalDomDisproof.not_AlikhaniJafariConjecture2_9` ($n = 5{,}068$ connected counterexample $G_{\mathrm{clq}}^*$ via pure-kernel Kronecker substitution at $B = 2^{5070}$).
    - `TotalDomDisproof.every_neg_int_le_neg2_is_totalDom_root`, `TotalDomDisproof.not_AlikhaniJafariConjecture3_10` ($n = 10$ connected bipartite counterexample $S(K_4)$ with root $-4$), and `TotalDomDisproof.integer_root_totalDom_iff` (exact integer-root set $\mathbb{Z}_{\le 0}$).
  - `comparator.json`, `formalization.yaml`, `lean-toolchain`, `lakefile.toml`, & `lake-manifest.json`: Comparator configuration, structured formalization metadata, and pinned toolchain files.
- `scripts/verify_all.py`: Standalone zero-float Python 3 verifier (standard library only, pure `int` and `Fraction` arithmetic): 29 $2^n$ brute-force open-neighborhood checks, full-spectrum exact integer audits of all three compact witnesses ($n = 5{,}068$, $6{,}852$, $7{,}605$), Theorem 3 rational bounds, and the 153-interval exact rational certificate for Theorem 4 ($\Delta \le 20$).
- `scripts/generate_figures.py`: Regenerates `paper/fig_profiles.tex` directly from exact integer spectra.
- `paper/`: LaTeX source (`main.tex`, `fig_profiles.tex`) and compiled PDF (`main.pdf`).

## Proof Architecture (Lean 4)

1. **Conjecture 2.9 (`G_star`, `n = 5068`):** Defines the anchored subdivided-$K_{24}$ clique-switch graph `G_star` directly on `Fin 5068`, proves symmetry, looplessness, connectivity, and absence of isolated vertices, establishes the exact generating-function identity `polyEval (totalDomCoeff G_star) 5068 x = evalClq x` for all `x : Nat` by decomposing subsets along the anchor, switch, left-block, and right-gadget layers, and certifies `d_t(G_star, 2685) > d_t(G_star, 2720) < d_t(G_star, 2731)` purely in the Lean 4 kernel via Kronecker base-$B$ extraction at $B = 2^{5070} > 2^{5068}$.
2. **Conjecture 3.10 & Integer Roots (`S(K_r)` and `P_4`):** Constructs the connected bipartite edge-subdivision graph `G_SK r` ($S(K_r)$ on $r + \binom{r}{2}$ vertices) for every $r \ge 2$, proves the bipartite factorization $D_t(S(K_r), x) = (r x^{r-1} + x^r) Q_r(x)$ over `Nat` and transfers the coefficient identity to `Int` via Kronecker uniqueness, giving $D_t(S(K_r), -r) = 0$. Combining $S(K_4)$ (root $-4$), $P_4$ (roots $0$ and $-1$), and positivity of $D_t(G, r)$ for $r > 0$ yields the exact characterization `integer_root_totalDom_iff`.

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

## License and Provenance

Licensed under the [MIT License](LICENSE). Research direction, mathematical verification, statement audits, and repository maintenance are by Anthony Bolivar; Gemini 4 Neon (via Antigravity) assisted with counterexample exploration, algebraic derivations, and Lean 4 formalization.
