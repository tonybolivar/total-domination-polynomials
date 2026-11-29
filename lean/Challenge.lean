module

@[expose] public section

/-!
# Disproof of the Alikhani-Jafari Conjectures on Total Domination Polynomials

This module states the five principal theorems verified in `TotalDomDisproof` and
`Solution`, with zero external library dependencies (pure Lean 4 core).

## Mathematical Background

Let `G = (V, E)` be a finite, simple, undirected, loopless graph on `n = |V| ≥ 1`
vertices without isolated vertices (`NoIsolated G`, i.e., minimum degree `δ(G) ≥ 1`).
A subset `S ⊆ V` is an open-neighborhood *total dominating set* (`IsTotalDom G S`)
if every vertex `v ∈ V` (including vertices in `S`) has a neighbor `u ∈ S`. Since `G`
is loopless, `G.adj v u` implies `u ≠ v`.

The *total domination polynomial* of `G` is
`D_t(G, x) = ∑_{k=0}^{n} d_t(G, k) x^k`,
where `d_t(G, k) = totalDomCoeff G k` counts total dominating sets of size `k`.
(Because `d_t(G, k) = 0` for all `k < γ_t(G)`, summing from `k = 0` to `n` coincides
identically with the convention `∑_{k = γ_t(G)}^{n} d_t(G, k) x^k`.)

S. Alikhani and N. Jafari (*"On the roots of total domination polynomial of graphs"*,
`arXiv:1605.02222`, 2016; *J. Discrete Math. Sci. Cryptogr.* 23(4), 2020, 795-807)
conjectured:
1. **Conjecture 2.9**: For every finite simple graph without isolated vertices,
   `D_t(G, x)` is unimodal.
2. **Conjecture 3.10**: Every integer root of `D_t(G, x)` lies in `{-3, -2, -1, 0}`.

## Main Results Stated Here

1. `connected_counterexample_AlikhaniJafariConjecture2_9`: There exists a finite,
   simple, connected, isolate-free graph whose total domination polynomial is not
   unimodal (proved via an explicit `5068`-vertex graph `G_star` with
   `d_t(2685) > d_t(2720) < d_t(2731)`).
2. `not_AlikhaniJafariConjecture2_9`: Negation of Conjecture 2.9.
3. `every_neg_int_le_neg2_is_totalDom_root`: For every natural number `r ≥ 2`, `-r`
   is an integer root of `D_t(G, x)` for a finite, simple, connected, bipartite,
   isolate-free graph (proved via the edge-subdivision graph `S(K_r)` on
   `r + r(r-1)/2` vertices).
4. `not_AlikhaniJafariConjecture3_10`: Negation of Conjecture 3.10 (witnessed by the
   10-vertex connected bipartite graph `S(K_4)` with root `-4`).
5. `integer_root_totalDom_iff`: An integer `r : Int` is a root of `D_t(G, x)` for
   some finite, simple, connected, bipartite, isolate-free graph `G` if and only if
   `r ≤ 0`.

## Formalization Notes

- `SimpleGraph (Fin n)` carries an explicit `[DecidableRel G.adj]` argument so
  `totalDomCoeff` is directly computable in zero-dependency Lean 4 core without
  Mathlib. Classically every adjacency relation admits a `DecidableRel` instance,
  and `totalDomCoeff` is independent of the choice of instance; quantifying over
  `[DecidableRel G.adj]` makes the counterexample theorems and conjecture negations
  strictly stronger, while the forward direction of `integer_root_totalDom_iff`
  holds for every finite isolate-free graph.
- `IsConnected` requires `Nonempty V`, and both conjecture definitions require
  `0 < n`, excluding the empty graph `Fin 0` in accordance with standard graph theory.
-/

namespace TotalDomDisproof

/-- A simple, undirected, loopless graph on vertex type `V`. -/
structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v : V}, adj u v → adj v u
  loopless : ∀ v : V, ¬ adj v v

/-- Every vertex has at least one neighbor (minimum degree `δ(G) ≥ 1`). -/
def NoIsolated {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ u : V, G.adj v u

/-- Graph reachability: reflexive-transitive closure of `G.adj`. -/
inductive Reachable {V : Type} (G : SimpleGraph V) : V → V → Prop where
  | refl (v : V) : Reachable G v v
  | step {u v w : V} : G.adj u v → Reachable G v w → Reachable G u w

/-- A graph is connected if its vertex set is nonempty and every pair of vertices is
connected by a walk. -/
def IsConnected {V : Type} (G : SimpleGraph V) : Prop :=
  Nonempty V ∧ ∀ u v : V, Reachable G u v

/-- A graph is bipartite if it admits a proper 2-coloring `V → Bool`. -/
def IsBipartite {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.adj u v → c u ≠ c v

/-- Open-neighborhood total dominating set: every vertex `v` (including `v ∈ S`)
has an adjacent vertex `u` with `S u = true`. Since `G` is loopless, `u ≠ v`. -/
def IsTotalDom {V : Type} (G : SimpleGraph V) (S : V → Bool) : Prop :=
  ∀ v : V, ∃ u : V, G.adj v u ∧ S u = true

/-- Canonical duplicate-free enumeration of all `2^n` characteristic functions
`S : Fin n → Bool`. -/
def allBoolFns : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    let rest := allBoolFns n
    rest.map (fun f i => Fin.cases false f i) ++
    rest.map (fun f i => Fin.cases true f i)

/-- Cardinality `|S|` of a subset represented by its characteristic function
`S : Fin n → Bool`. -/
def subsetWeight {n : Nat} (S : Fin n → Bool) : Nat :=
  (List.finRange n).countP S

/-- Decidability of `IsTotalDom` on `Fin n` given decidable adjacency. -/
instance instDecidableIsTotalDom {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj]
    (S : Fin n → Bool) : Decidable (IsTotalDom G S) := by
  unfold IsTotalDom
  infer_instance

/-- Exact coefficient `d_t(G, k)`: the number of open-neighborhood total dominating
sets of `G` having cardinality `k`. -/
def totalDomCoeff {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj] (k : Nat) : Nat :=
  (allBoolFns n).countP (fun S => (subsetWeight S == k) && decide (IsTotalDom G S))

/-- Unimodality of a finite nonnegative sequence `(a 0, a 1, ..., a n)`: there exists
a peak index `m ≤ n` such that `a` is nondecreasing up to `m` and nonincreasing
from `m` to `n`. -/
def IsUnimodal (a : Nat → Nat) (n : Nat) : Prop :=
  ∃ m : Nat, m ≤ n ∧
    (∀ i : Nat, i < m → a i ≤ a (i + 1)) ∧
    (∀ i : Nat, m ≤ i → i < n → a (i + 1) ≤ a i)

/-- Alikhani & Jafari (2016/2020), Conjecture 2.9: every finite nonempty simple
graph without isolated vertices has a unimodal total domination polynomial. -/
def AlikhaniJafariConjecture2_9 : Prop :=
  ∀ (n : Nat), 0 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.adj],
    NoIsolated G → IsUnimodal (totalDomCoeff G) n

/-- Exact integer evaluation `∑_{k=0}^{n} c(k) * x^k` of a polynomial with
natural-number coefficients `c`. -/
def polyEvalInt (c : Nat → Nat) : Nat → Int → Int
  | 0, _ => (c 0 : Int)
  | n + 1, x => polyEvalInt c n x + (c (n + 1) : Int) * x ^ (n + 1)

/-- Alikhani & Jafari (2016/2020), Conjecture 3.10: every integer root of the total
domination polynomial of a finite nonempty simple graph without isolated vertices
lies in `{-3, -2, -1, 0}`. -/
def AlikhaniJafariConjecture3_10 : Prop :=
  ∀ (n : Nat), 0 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.adj],
    NoIsolated G →
    ∀ (r : Int), polyEvalInt (totalDomCoeff G) n r = 0 →
      r = -3 ∨ r = -2 ∨ r = -1 ∨ r = 0

/-- There exists a finite, simple, connected, isolate-free graph whose total
domination polynomial is not unimodal. -/
theorem connected_counterexample_AlikhaniJafariConjecture2_9 :
    ∃ (n : Nat) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.adj),
      IsConnected G ∧ NoIsolated G ∧ ¬ IsUnimodal (totalDomCoeff G) n := by
  sorry

/-- Disproof of Alikhani & Jafari (2016/2020) Conjecture 2.9. -/
theorem not_AlikhaniJafariConjecture2_9 : ¬ AlikhaniJafariConjecture2_9 := by
  sorry

/-- For every `r ≥ 2`, `-r` is an integer root of the total domination polynomial
of a finite, simple, connected, bipartite, isolate-free graph (realized by the
subdivided complete graph `S(K_r)` on `r + r(r-1)/2` vertices). -/
theorem every_neg_int_le_neg2_is_totalDom_root (r : Nat) (hr : 2 ≤ r) :
    ∃ (n : Nat) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.adj),
      IsConnected G ∧ IsBipartite G ∧ NoIsolated G ∧
      polyEvalInt (totalDomCoeff G) n (-(r : Int)) = 0 := by
  sorry

/-- Disproof of Alikhani & Jafari (2016/2020) Conjecture 3.10 (witnessed by `S(K_4)`
on 10 vertices with root `-4`). -/
theorem not_AlikhaniJafariConjecture3_10 : ¬ AlikhaniJafariConjecture3_10 := by
  sorry

/-- Complete characterization of integer roots of total domination polynomials:
an integer `r` is a root of `D_t(G, x)` for some finite, simple, connected,
bipartite, isolate-free graph `G` if and only if `r ≤ 0`. -/
theorem integer_root_totalDom_iff (r : Int) :
    (∃ (n : Nat) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.adj),
      IsConnected G ∧ IsBipartite G ∧ NoIsolated G ∧
      polyEvalInt (totalDomCoeff G) n r = 0) ↔ r ≤ 0 := by
  sorry

end TotalDomDisproof
