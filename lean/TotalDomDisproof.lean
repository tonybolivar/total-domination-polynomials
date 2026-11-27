/-!
# Formal Disproof of Alikhani & Jafari (2016/2020) Conjectures 2.9 and 3.10
  - Conjecture 2.9: "The total domination polynomial of a graph is unimodal"
  - Conjecture 3.10: "Every integer root of D_t(G, x) lies in {-3, -2, -1, 0}"

Reference:
  S. Alikhani & N. Jafari, "On the roots of total domination polynomial of graphs",
  arXiv:1605.02222 (2016), J. Discrete Math. Sci. Cryptogr. 23(4) (2020), 795–807.

Architecture (ZERO external dependencies, ZERO sorry, ZERO native_decide / Lean.ofReduceBool):
  1. Transparent, standard definitions of `SimpleGraph`, `NoIsolated`, `IsConnected`,
     `IsBipartite`, open-neighborhood `IsTotalDom`, exact coefficient `totalDomCoeff`,
     `IsUnimodal`, `AlikhaniJafariConjecture2_9`, and `AlikhaniJafariConjecture3_10`.
  2. Explicit connected simple graph `G_star` on `n = 5068` vertices (Family A: anchored
     `S(K_24)` clique-switch with `(p_1, p_2) = (1, 23)`, `g_1 = 4`, clique tuple `(3, 4)`),
     proved symmetric, loopless, isolate-free, and connected.
  3. Complete formal generating-function proof (Lemma 2.1):
       `∀ x : Nat, polyEval (totalDomCoeff G_star) 5068 x = evalClq x`.
  4. Pure Lean 4 kernel evaluation at Kronecker base `B = 2^5070` (strictly greater than
     `2^5068 ≥ totalDomCoeff G_star k` for every `k`), extracting exact coefficients via
     `coeff k = (evalClq B / B^k) % B` and certifying:
       `totalDomCoeff G_star 2720 < totalDomCoeff G_star 2685`
       `totalDomCoeff G_star 2720 < totalDomCoeff G_star 2731`,
     yielding `connected_counterexample_AlikhaniJafariConjecture2_9` and
     `not_AlikhaniJafariConjecture2_9 : ¬ AlikhaniJafariConjecture2_9`.
  5. Complete algebraic proof for all `r ≥ 2` that the connected bipartite subdivision graph
     `S(K_r)` on `r + r(r-1)/2` vertices satisfies `D_t(S(K_r), -r) = 0`, yielding the 10-vertex
     counterexample `S(K_4)` (`not_AlikhaniJafariConjecture3_10`) and the complete integer-root
     characterization `integer_root_totalDom_iff` (precisely `r ≤ 0`).
-/

namespace TotalDomDisproof

/-! ## Section 1: Standard Graph Theory & Total Domination Polynomial Definitions -/

structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {u v : V}, adj u v → adj v u
  loopless : ∀ v : V, ¬ adj v v

def NoIsolated {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ u : V, G.adj v u

inductive Reachable {V : Type} (G : SimpleGraph V) : V → V → Prop where
  | refl (v : V) : Reachable G v v
  | step {u v w : V} : G.adj u v → Reachable G v w → Reachable G u w

theorem Reachable.trans {V : Type} {G : SimpleGraph V} {u v w : V}
    (h1 : Reachable G u v) (h2 : Reachable G v w) : Reachable G u w := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact Reachable.step hadj (ih h2)

theorem Reachable.symm {V : Type} {G : SimpleGraph V} {u v : V}
    (h : Reachable G u v) : Reachable G v u := by
  induction h with
  | refl _ => exact Reachable.refl _
  | step hadj _ ih => exact ih.trans (Reachable.step (G.symm hadj) (Reachable.refl _))

def IsConnected {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, Reachable G u v

/-- Open-neighborhood total dominating set: EVERY vertex `v` (including `v ∈ S`)
    has a neighbor `u` in `S` (since `G.loopless`, `u ≠ v` automatically). -/
def IsTotalDom {V : Type} (G : SimpleGraph V) (S : V → Bool) : Prop :=
  ∀ v : V, ∃ u : V, G.adj v u ∧ S u = true

/-- Canonical duplicate-free enumeration of all `2^n` subsets `S : Fin n → Bool`. -/
def allBoolFns : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    let rest := allBoolFns n
    rest.map (fun f i => Fin.cases false f i) ++
    rest.map (fun f i => Fin.cases true f i)

def subsetWeight {n : Nat} (S : Fin n → Bool) : Nat :=
  (List.finRange n).countP S

instance instDecidableIsTotalDom {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj]
    (S : Fin n → Bool) : Decidable (IsTotalDom G S) := by
  unfold IsTotalDom
  infer_instance

/-- Exact coefficient `d_t(G, k)`: number of total dominating sets of `G` of size `k`. -/
def totalDomCoeff {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj] (k : Nat) : Nat :=
  (allBoolFns n).countP (fun S => (subsetWeight S == k) && decide (IsTotalDom G S))

/-- Standard unimodality of the coefficient sequence `(a 0, a 1, ..., a n)`. -/
def IsUnimodal (a : Nat → Nat) (n : Nat) : Prop :=
  ∃ m : Nat, m ≤ n ∧
    (∀ i : Nat, i < m → a i ≤ a (i + 1)) ∧
    (∀ i : Nat, m ≤ i → i < n → a (i + 1) ≤ a i)

/-- **Alikhani & Jafari (2016/2020), Conjecture 2.9**:
    Every finite simple graph without isolated vertices has a unimodal
    total domination polynomial. -/
def AlikhaniJafariConjecture2_9 : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)) [DecidableRel G.adj],
    NoIsolated G → IsUnimodal (totalDomCoeff G) n

/-! ## Section 2: Unimodality Dip Refutation & Base-`B` Coefficient Extraction -/

theorem mono_le_of_step {a : Nat → Nat} {i j : Nat}
    (hstep : ∀ k, i ≤ k → k < j → a k ≤ a (k + 1)) (hij : i ≤ j) : a i ≤ a j := by
  induction j with
  | zero =>
    have : i = 0 := Nat.le_zero.mp hij
    subst this; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Nat.le_refl _
    · have hij' : i ≤ j := Nat.lt_succ_iff.mp hlt
      exact Nat.le_trans
        (ih (fun k hk1 hk2 => hstep k hk1 (Nat.lt_succ_of_lt hk2)) hij')
        (hstep j hij' (Nat.lt_succ_self j))

theorem anti_le_of_step {a : Nat → Nat} {i j : Nat}
    (hstep : ∀ k, i ≤ k → k < j → a (k + 1) ≤ a k) (hij : i ≤ j) : a j ≤ a i := by
  induction j with
  | zero =>
    have : i = 0 := Nat.le_zero.mp hij
    subst this; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Nat.le_refl _
    · have hij' : i ≤ j := Nat.lt_succ_iff.mp hlt
      exact Nat.le_trans
        (hstep j hij' (Nat.lt_succ_self j))
        (ih (fun k hk1 hk2 => hstep k hk1 (Nat.lt_succ_of_lt hk2)) hij')

theorem not_isUnimodal_of_dip {a : Nat → Nat} {n k1 k2 k3 : Nat}
    (h12 : k1 < k2) (h23 : k2 < k3) (h3n : k3 ≤ n)
    (hdip1 : a k2 < a k1) (hdip2 : a k2 < a k3) : ¬ IsUnimodal a n := by
  rintro ⟨m, _, hinc, hdec⟩
  by_cases hm : k2 ≤ m
  · have hle : a k1 ≤ a k2 :=
      mono_le_of_step (fun k _ hk2 => hinc k (Nat.lt_of_lt_of_le hk2 hm)) (Nat.le_of_lt h12)
    omega
  · have hm2 : m ≤ k2 := Nat.le_of_lt (Nat.gt_of_not_le hm)
    have hle : a k3 ≤ a k2 :=
      anti_le_of_step (fun k hk1 hk2 => hdec k (Nat.le_trans hm2 hk1) (Nat.lt_of_lt_of_le hk2 h3n))
        (Nat.le_of_lt h23)
    omega

/-- Evaluating a coefficient function `c : Nat → Nat` as a polynomial of degree `≤ n` at `x`. -/
def polyEval (c : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => c 0
  | n + 1, x => polyEval c n x + c (n + 1) * x ^ (n + 1)

theorem polyEval_zero_fn (n x : Nat) : polyEval (fun _ => 0) n x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [polyEval, ih]

theorem polyEval_add_fn (f g : Nat → Nat) (n x : Nat) :
    polyEval (fun k => f k + g k) n x = polyEval f n x + polyEval g n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [polyEval, ih, Nat.add_mul]; omega

theorem polyEval_congr {f g : Nat → Nat} (n x : Nat) (h : ∀ k ≤ n, f k = g k) :
    polyEval f n x = polyEval g n x := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [polyEval, ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (n + 1) (Nat.le_refl _)]

theorem polyEval_lt_pow {c : Nat → Nat} {B : Nat} (n : Nat)
    (hB : ∀ k ≤ n, c k < B) : polyEval c n B < B ^ (n + 1) := by
  induction n with
  | zero =>
    simp only [polyEval, Nat.zero_add, Nat.pow_one]
    exact hB 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [polyEval]
    have h1 : polyEval c n B < B ^ (n + 1) := ih (fun k hk => hB k (Nat.le_succ_of_le hk))
    have h2 : c (n + 1) + 1 ≤ B := hB (n + 1) (Nat.le_refl _)
    calc polyEval c n B + c (n + 1) * B ^ (n + 1)
        < B ^ (n + 1) + c (n + 1) * B ^ (n + 1) := Nat.add_lt_add_right h1 _
      _ = (c (n + 1) + 1) * B ^ (n + 1) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ B * B ^ (n + 1) := Nat.mul_le_mul_right _ h2
      _ = B ^ (n + 2) := by rw [Nat.pow_succ B (n + 1), Nat.mul_comm]

theorem polyEval_split (c : Nat → Nat) (n k x : Nat) (hk : k ≤ n) :
    polyEval c n x =
      (if k = 0 then 0 else polyEval c (k - 1) x) +
      c k * x ^ k +
      (polyEval (fun j => c (k + 1 + j)) (n - k - 1) x * x ^ (k + 1) * (if k = n then 0 else 1)) := by
  induction n with
  | zero =>
    have : k = 0 := Nat.le_zero.mp hk
    subst this
    simp [polyEval]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · simp [polyEval]
    · have hkn : k ≤ n := Nat.lt_succ_iff.mp hlt
      have ih' := ih hkn
      simp only [polyEval]
      rw [ih']
      by_cases hkeq : k = n
      · subst hkeq
        simp [polyEval]
      · have hneq1 : k ≠ n + 1 := by omega
        have hsub : n + 1 - k - 1 = (n - k - 1) + 1 := by omega
        have hexp : k + 1 + ((n - k - 1) + 1) = n + 1 := by omega
        simp only [hkeq, hneq1, ↓reduceIte, Nat.mul_one]
        rw [hsub]
        simp only [polyEval]
        rw [hexp, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
        have hexp2 : (n - k - 1 + 1) + (k + 1) = n + 1 := by omega
        rw [hexp2, Nat.add_assoc]

/-- Fundamental base-`B` Kronecker coefficient extraction:
    if `c i < B` for all `i ≤ n`, then `(polyEval c n B / B^k) % B = c k`. -/
theorem coeff_eq_polyEval_div_mod {c : Nat → Nat} {n k B : Nat}
    (hk : k ≤ n) (hB : ∀ i ≤ n, c i < B) :
    (polyEval c n B / B ^ k) % B = c k := by
  have hBpos : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (hB k hk)
  have hpowpos : 0 < B ^ k := Nat.pow_pos hBpos
  have hsplit := polyEval_split c n k B hk
  let low := if k = 0 then 0 else polyEval c (k - 1) B
  let high := polyEval (fun j => c (k + 1 + j)) (n - k - 1) B * (if k = n then 0 else 1)
  have hlow_lt : low < B ^ k := by
    by_cases hk0 : k = 0
    · simp [low, hk0]
    · simp only [low, hk0, ↓reduceIte]
      have hkm : (k - 1) + 1 = k := by omega
      rw [← hkm]
      exact polyEval_lt_pow (k - 1) (fun i hi => hB i (by omega))
  have hrew : polyEval c n B = low + (c k + high * B) * B ^ k := by
    rw [hsplit]
    have hpow : B ^ (k + 1) = B * B ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hhigh :
        polyEval (fun j => c (k + 1 + j)) (n - k - 1) B * B ^ (k + 1) * (if k = n then 0 else 1)
        = high * B * B ^ k := by
      simp only [high]
      rw [hpow]
      ac_rfl
    rw [hhigh, Nat.add_mul, Nat.add_assoc]
  rw [hrew, Nat.add_mul_div_right _ _ hpowpos, Nat.div_eq_of_lt hlow_lt, Nat.zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hB k hk)]

/-! ## Section 3: Exact Finite-Type Bijections (`Equiv`) & Weighted Subset Sums -/

structure Equiv (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

def Equiv.refl (α : Type) : Equiv α α :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def Equiv.trans {α β γ : Type} (e1 : Equiv α β) (e2 : Equiv β γ) : Equiv α γ :=
  ⟨fun a => e2.toFun (e1.toFun a),
   fun c => e1.invFun (e2.invFun c),
   fun a => by simp [e2.left_inv, e1.left_inv],
   fun c => by simp [e1.right_inv, e2.right_inv]⟩

def Equiv.sumCongr {α1 β1 α2 β2 : Type} (e1 : Equiv α1 β1) (e2 : Equiv α2 β2) :
    Equiv (α1 ⊕ α2) (β1 ⊕ β2) where
  toFun := Sum.map e1.toFun e2.toFun
  invFun := Sum.map e1.invFun e2.invFun
  left_inv := fun s => by cases s <;> simp [e1.left_inv, e2.left_inv]
  right_inv := fun s => by cases s <;> simp [e1.right_inv, e2.right_inv]

def equivSumFin (a b : Nat) : Equiv (Fin a ⊕ Fin b) (Fin (a + b)) where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr j => ⟨a + j.val, by omega⟩
  invFun k :=
    if h : k.val < a then .inl ⟨k.val, h⟩
    else .inr ⟨k.val - a, by omega⟩
  left_inv s := by
    cases s with
    | inl i => simp [i.isLt]
    | inr j =>
      have h : ¬ (a + j.val < a) := by omega
      simp [h]
  right_inv k := by
    by_cases h : k.val < a
    · simp [h]
    · simp only [h, ↓reduceDIte]
      apply Fin.ext
      simp only
      omega

def equivProdFin (a b : Nat) : Equiv (Fin a × Fin b) (Fin (a * b)) where
  toFun p := ⟨p.1.val * b + p.2.val, by
    have h1 : p.1.val + 1 ≤ a := p.1.isLt
    have h2 : p.2.val < b := p.2.isLt
    have hm : (p.1.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega⟩
  invFun k :=
    have hb : 0 < b := by
      cases b with
      | zero => exact absurd (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_zero a)) (Nat.not_lt_zero _)
      | succ _ => exact Nat.succ_pos _
    have hklt : k.val < b * a := Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm a b)
    (⟨k.val / b, Nat.div_lt_of_lt_mul hklt⟩,
     ⟨k.val % b, Nat.mod_lt _ hb⟩)
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
    apply Prod.ext <;> apply Fin.ext
    · simp only
      rw [Nat.mul_comm i b, Nat.mul_add_div hb, Nat.div_eq_of_lt hj, Nat.add_zero]
    · simp only
      rw [Nat.mul_comm i b, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  right_inv k := by
    have hb : 0 < b := by
      cases b with
      | zero => exact absurd (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_zero a)) (Nat.not_lt_zero _)
      | succ _ => exact Nat.succ_pos _
    apply Fin.ext
    simp only
    rw [Nat.mul_comm (k.val / b) b]
    exact Nat.div_add_mod k.val b

/-! ### Properties of `allBoolFns` and Generating-Function Sums -/

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : Function.Injective f) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rcases List.nodup_cons.mp h with ⟨hnot, hl⟩
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj hinj hl⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact hnot (hinj hfb ▸ hb)

theorem allBoolFns_length (n : Nat) : (allBoolFns n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allBoolFns, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem subsetWeight_le {n : Nat} (S : Fin n → Bool) : subsetWeight S ≤ n := by
  unfold subsetWeight
  calc (List.finRange n).countP S
      ≤ (List.finRange n).length := List.countP_le_length
    _ = n := List.length_finRange

theorem totalDomCoeff_le_pow {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj] (k : Nat) :
    totalDomCoeff G k ≤ 2 ^ n := by
  unfold totalDomCoeff
  calc (allBoolFns n).countP _
      ≤ (allBoolFns n).length := List.countP_le_length
    _ = 2 ^ n := allBoolFns_length n

/-- Sum of `f S` over all `2^n` functions `S : Fin n → Bool`. -/
def sumFns (n : Nat) (f : (Fin n → Bool) → Nat) : Nat :=
  ((allBoolFns n).map f).sum

theorem sumFns_congr {n : Nat} {f g : (Fin n → Bool) → Nat} (h : ∀ S, f S = g S) :
    sumFns n f = sumFns n g := by
  unfold sumFns
  congr 1
  exact List.map_congr_left (fun S _ => h S)

theorem sumFns_zero_fn (n : Nat) : sumFns n (fun _ => 0) = 0 := by
  unfold sumFns
  induction (allBoolFns n) with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem sumFns_add {n : Nat} (f g : (Fin n → Bool) → Nat) :
    sumFns n (fun S => f S + g S) = sumFns n f + sumFns n g := by
  unfold sumFns
  induction (allBoolFns n) with
  | nil => simp
  | cons a l ih => simp [List.map, List.sum_cons, ih]; omega

theorem sumFns_mul_left {n : Nat} (c : Nat) (f : (Fin n → Bool) → Nat) :
    sumFns n (fun S => c * f S) = c * sumFns n f := by
  unfold sumFns
  induction (allBoolFns n) with
  | nil => simp
  | cons a l ih => simp [List.map, List.sum_cons, ih, Nat.mul_add]

theorem sumFns_mul_right {n : Nat} (f : (Fin n → Bool) → Nat) (c : Nat) :
    sumFns n (fun S => f S * c) = sumFns n f * c := by
  unfold sumFns
  induction (allBoolFns n) with
  | nil => simp
  | cons a l ih => simp [List.map, List.sum_cons, ih, Nat.add_mul]

theorem sumFns_zero (f : (Fin 0 → Bool) → Nat) :
    sumFns 0 f = f (fun i => Fin.elim0 i) := by
  simp [sumFns, allBoolFns]

theorem sumFns_succ (n : Nat) (f : (Fin (n + 1) → Bool) → Nat) :
    sumFns (n + 1) f =
      sumFns n (fun g => f (Fin.cases false g)) +
      sumFns n (fun g => f (Fin.cases true g)) := by
  simp [sumFns, allBoolFns, List.map_append, List.sum_append, List.map_map]
  rfl

theorem sumFns_cast {m n : Nat} (h : m = n) (f : (Fin m → Bool) → Nat) :
    sumFns m f = sumFns n (fun S => f (fun i => S (i.cast h))) := by
  subst h; rfl

theorem subsetWeight_zero (S : Fin 0 → Bool) : subsetWeight S = 0 := rfl

theorem subsetWeight_cast {m n : Nat} (h : m = n) (S : Fin n → Bool) :
    subsetWeight (fun i : Fin m => S (i.cast h)) = subsetWeight S := by
  subst h; rfl

theorem subsetWeight_cases {n : Nat} (b : Bool) (g : Fin n → Bool) :
    subsetWeight (Fin.cases b g) = (if b then 1 else 0) + subsetWeight g := by
  unfold subsetWeight
  rw [List.finRange_succ]
  simp only [List.countP_cons, List.countP_map, Fin.cases_zero]
  have hcomp : ((Fin.cases b g) ∘ Fin.succ) = g := by
    funext i; simp [Function.comp]
  rw [hcomp]
  cases b <;> simp <;> omega

theorem subsetWeight_cases_false {n : Nat} (g : Fin n → Bool) :
    subsetWeight (Fin.cases false g) = subsetWeight g := by
  rw [subsetWeight_cases]; simp

theorem subsetWeight_cases_true {n : Nat} (g : Fin n → Bool) :
    subsetWeight (Fin.cases true g) = 1 + subsetWeight g := by
  rw [subsetWeight_cases]; simp

/-- Grouping `sumFns` by `subsetWeight` recovers `polyEval (totalDomCoeff G) n x`! -/
theorem list_sum_if_eq {α : Type} (L : List α) (w : α → Nat) (P : α → Bool) (x : Nat) :
    ∀ m : Nat, (∀ a ∈ L, w a ≤ m) →
      polyEval (fun k => L.countP (fun a => (w a == k) && P a)) m x =
        (L.map (fun a => if P a then x ^ w a else 0)).sum := by
  intro m hm
  induction L with
  | nil =>
    simpa [List.countP_nil] using polyEval_zero_fn m x
  | cons a l ih =>
    have ha : w a ≤ m := hm a (List.mem_cons_self ..)
    have hl : ∀ b ∈ l, w b ≤ m := fun b hb => hm b (List.mem_cons_of_mem _ hb)
    have hstep : ∀ k,
        (a :: l).countP (fun z => (w z == k) && P z) =
          (if (w a == k) && P a then 1 else 0) + l.countP (fun z => (w z == k) && P z) := by
      intro k
      rw [List.countP_cons]
      cases ((w a == k) && P a) <;> simp <;> omega
    have hdelta : ∀ (d : Nat), w a ≤ d →
        polyEval (fun k => if (w a == k) && P a then 1 else 0) d x =
          if P a then x ^ w a else 0 := by
      intro d hd
      induction d with
      | zero =>
        have hwa : w a = 0 := Nat.le_zero.mp hd
        simp only [polyEval, hwa, BEq.rfl, Bool.true_and, Nat.pow_zero]
      | succ d ihd =>
        simp only [polyEval]
        rcases Nat.eq_or_lt_of_le hd with heq | hlt
        · have hzero : polyEval (fun k => if (w a == k) && P a then 1 else 0) d x = 0 := by
            have h0 : ∀ k ≤ d, (if (w a == k) && P a then 1 else 0) = 0 := by
              intro k hk
              have hne : (w a == k) = false := by simp [beq_eq_false_iff_ne]; omega
              simp [hne]
            rw [polyEval_congr d x h0, polyEval_zero_fn]
          rw [hzero, Nat.zero_add, heq]
          simp only [BEq.rfl, Bool.true_and]
          cases P a <;> simp
        · have hne : (w a == d + 1) = false := by simp [beq_eq_false_iff_ne]; omega
          rw [ihd (Nat.lt_succ_iff.mp hlt)]
          simp [hne]
    rw [polyEval_congr m x (fun k _ => hstep k), polyEval_add_fn, hdelta m ha, ih hl]
    simp [List.map_cons, List.sum_cons]

theorem polyEval_totalDomCoeff {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj] (x : Nat) :
    polyEval (totalDomCoeff G) n x =
      sumFns n (fun S => if decide (IsTotalDom G S) then x ^ subsetWeight S else 0) := by
  unfold totalDomCoeff sumFns
  exact list_sum_if_eq (allBoolFns n) subsetWeight (fun S => decide (IsTotalDom G S)) x n
    (fun S _ => subsetWeight_le S)

theorem mem_allBoolFns {n : Nat} (S : Fin n → Bool) : S ∈ allBoolFns n := by
  induction n with
  | zero =>
    simp only [allBoolFns, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [allBoolFns, List.mem_append, List.mem_map]
    cases hb : S ⟨0, Nat.succ_pos n⟩ with
    | false =>
      left
      refine ⟨fun j => S j.succ, ih _, ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => simpa using hb.symm
      | succ j => simp
    | true =>
      right
      refine ⟨fun j => S j.succ, ih _, ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => simpa using hb.symm
      | succ j => simp

theorem nodup_allBoolFns (n : Nat) : (allBoolFns n).Nodup := by
  induction n with
  | zero => simp [allBoolFns]
  | succ n ih =>
    simp only [allBoolFns]
    have hinj : ∀ b : Bool, Function.Injective (fun (f : Fin n → Bool) (i : Fin (n + 1)) => Fin.cases (motive := fun _ => Bool) b f i) := by
      intro b f g hfg
      funext j
      have := congrFun hfg j.succ
      simpa using this
    have h1 : ((allBoolFns n).map (fun f i => Fin.cases (motive := fun _ => Bool) false f i)).Nodup :=
      nodup_map_of_inj (hinj false) ih
    have h2 : ((allBoolFns n).map (fun f i => Fin.cases (motive := fun _ => Bool) true f i)).Nodup :=
      nodup_map_of_inj (hinj true) ih
    refine List.nodup_append.mpr ⟨h1, h2, ?_⟩
    intro f hf g hg heq
    rcases List.mem_map.mp hf with ⟨f', _, rfl⟩
    rcases List.mem_map.mp hg with ⟨g', _, rfl⟩
    have h0 := congrFun heq ⟨0, Nat.succ_pos n⟩
    simp at h0

/-- Splitting `Fin (a + b) → Bool` into `(Fin a → Bool) × (Fin b → Bool)`. -/
def joinFn {a b : Nat} (S1 : Fin a → Bool) (S2 : Fin b → Bool) : Fin (a + b) → Bool :=
  fun k => if h : k.val < a then S1 ⟨k.val, h⟩ else S2 ⟨k.val - a, by omega⟩

theorem joinFn_left {a b : Nat} (S1 : Fin a → Bool) (S2 : Fin b → Bool) (i : Fin a) :
    joinFn S1 S2 ⟨i.val, by omega⟩ = S1 i := by
  simp [joinFn, i.isLt]

theorem joinFn_right {a b : Nat} (S1 : Fin a → Bool) (S2 : Fin b → Bool) (j : Fin b) :
    joinFn S1 S2 ⟨a + j.val, by omega⟩ = S2 j := by
  have h : ¬ (a + j.val < a) := by omega
  simp [joinFn, h]

theorem subsetWeight_join {a b : Nat} (S1 : Fin a → Bool) (S2 : Fin b → Bool) :
    subsetWeight (joinFn S1 S2) = subsetWeight S1 + subsetWeight S2 := by
  induction a with
  | zero =>
    have hcast : 0 + b = b := Nat.zero_add b
    have hrew : joinFn S1 S2 = fun k : Fin (0 + b) => S2 (k.cast hcast) := by
      funext k; simp [joinFn, Fin.cast]
    rw [hrew, subsetWeight_cast hcast S2, subsetWeight_zero, Nat.zero_add]
  | succ a ih =>
    have hcast : (a + 1) + b = (a + b) + 1 := by omega
    let g : Fin ((a + b) + 1) → Bool := Fin.cases (S1 ⟨0, Nat.succ_pos a⟩) (joinFn (fun i => S1 i.succ) S2)
    have hrew : joinFn S1 S2 = fun k : Fin ((a + 1) + b) => g (k.cast hcast) := by
      funext k
      by_cases hk0 : k.val = 0
      · have hlt : k.val < a + 1 := by omega
        have heq0 : k.cast hcast = (⟨0, Nat.succ_pos _⟩ : Fin ((a + b) + 1)) := Fin.ext hk0
        have hk0' : (⟨k.val, hlt⟩ : Fin (a + 1)) = ⟨0, Nat.succ_pos a⟩ := Fin.ext hk0
        simp [joinFn, hlt, g, heq0, hk0']
      · have heqs : k.cast hcast = (⟨k.val - 1, by omega⟩ : Fin (a + b)).succ := by
          apply Fin.ext; simp [Fin.cast]; omega
        simp only [g, heqs, Fin.cases_succ]
        by_cases hlt : k.val < a + 1
        · have hlt' : k.val - 1 < a := by omega
          have heqs' : (⟨k.val, hlt⟩ : Fin (a + 1)) = (⟨k.val - 1, hlt'⟩ : Fin a).succ := by
            apply Fin.ext; simp; omega
          simp [joinFn, hlt, hlt', heqs']
        · have hlt' : ¬ (k.val - 1 < a) := by omega
          simp only [joinFn, hlt, hlt', ↓reduceDIte]
          congr 1; apply Fin.ext; simp only; omega
    rw [hrew, subsetWeight_cast hcast g]
    simp only [g]
    rw [subsetWeight_cases, ih]
    have hS1eq : S1 = Fin.cases (S1 ⟨0, Nat.succ_pos a⟩) (fun i => S1 i.succ) := by
      funext i; cases i using Fin.cases <;> simp
    have hS1 : subsetWeight S1 = (if S1 ⟨0, Nat.succ_pos a⟩ then 1 else 0) +
        subsetWeight (fun i => S1 i.succ) := by
      calc subsetWeight S1
          = subsetWeight (Fin.cases (S1 ⟨0, Nat.succ_pos a⟩) (fun i => S1 i.succ)) := congrArg subsetWeight hS1eq
        _ = _ := subsetWeight_cases _ _
    rw [hS1, Nat.add_assoc]

/-- Fundamental factorization of `sumFns` over `Fin (a + b)`. -/
theorem sumFns_add_split (a b : Nat) (f : (Fin (a + b) → Bool) → Nat) :
    sumFns (a + b) f = sumFns a (fun S1 => sumFns b (fun S2 => f (joinFn S1 S2))) := by
  induction a with
  | zero =>
    rw [sumFns_zero]
    have h0 : 0 + b = b := Nat.zero_add b
    rw [sumFns_cast h0 f]
    apply sumFns_congr; intro S2
    apply congrArg f
    funext k; simp [joinFn, Fin.cast]
  | succ a ih =>
    have hcast : (a + 1) + b = (a + b) + 1 := by omega
    rw [sumFns_cast hcast f, sumFns_succ]
    rw [ih, ih, sumFns_succ]
    have hside : ∀ (bit : Bool),
        sumFns a (fun S1 => sumFns b (fun S2 =>
          f (fun i => Fin.cases bit (joinFn S1 S2) (i.cast hcast)))) =
        sumFns a (fun S1 => sumFns b (fun S2 =>
          f (joinFn (Fin.cases bit S1) S2))) := by
      intro bit
      apply sumFns_congr; intro S1
      apply sumFns_congr; intro S2
      congr 1
      funext i
      by_cases hi0 : i.val = 0
      · have hlt : i.val < a + 1 := by omega
        have heq0 : i.cast hcast = (⟨0, Nat.succ_pos _⟩ : Fin ((a + b) + 1)) := Fin.ext hi0
        have heq0' : (⟨i.val, hlt⟩ : Fin (a + 1)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext hi0
        simp [joinFn, hlt, heq0, heq0']
      · have heqs : i.cast hcast = (⟨i.val - 1, by omega⟩ : Fin (a + b)).succ := by
          apply Fin.ext; simp [Fin.cast]; omega
        rw [heqs, Fin.cases_succ]
        by_cases hlt : i.val < a + 1
        · have hlt' : i.val - 1 < a := by omega
          have heqs' : (⟨i.val, hlt⟩ : Fin (a + 1)) = (⟨i.val - 1, hlt'⟩ : Fin a).succ := by
            apply Fin.ext; simp; omega
          simp [joinFn, hlt, hlt', heqs']
        · have hlt' : ¬ (i.val - 1 < a) := by omega
          simp only [joinFn, hlt, hlt', ↓reduceDIte]
          congr 1; apply Fin.ext; simp only; omega
    rw [hside false, hside true]

/-- Universal generating-function identity for unconstrained `Fin m → Bool`: `∑ x^{|S|} = (1 + x)^m`. -/
theorem sumFns_pow_weight (m x : Nat) :
    sumFns m (fun S => x ^ subsetWeight S) = (1 + x) ^ m := by
  induction m with
  | zero => simp [sumFns_zero, subsetWeight_zero]
  | succ m ih =>
    rw [sumFns_succ]
    have h1 : sumFns m (fun g => x ^ subsetWeight (Fin.cases false g)) = (1 + x) ^ m := by
      rw [sumFns_congr (g := fun g => x ^ subsetWeight g) (fun g => by rw [subsetWeight_cases_false])]
      exact ih
    have h2 : sumFns m (fun g => x ^ subsetWeight (Fin.cases true g)) = x * (1 + x) ^ m := by
      rw [sumFns_congr (g := fun g => x * x ^ subsetWeight g) (fun g => by
        rw [subsetWeight_cases_true, Nat.pow_add, Nat.pow_one])]
      rw [sumFns_mul_left, ih]
    rw [h1, h2, Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((1 + x) ^ m) x]

/-- Product factorization over `m` independent blocks of size `d`: `Fin (m * d)`. -/
def blockSlice {m d : Nat} (S : Fin (m * d) → Bool) (r : Fin m) : Fin d → Bool :=
  fun j => S (equivProdFin m d |>.toFun (r, j))

def prodList : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 1
  | m + 1, f => f ⟨0, Nat.succ_pos m⟩ * prodList m (fun i => f i.succ)

theorem prodList_congr {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i = g i) :
    prodList m f = prodList m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prodList, h]

theorem sumFns_prod_blocks (m d : Nat) (F : Fin m → (Fin d → Bool) → Nat) :
    sumFns (m * d) (fun S => prodList m (fun r => F r (blockSlice S r))) =
      prodList m (fun r => sumFns d (fun T => F r T)) := by
  induction m with
  | zero =>
    have h0 : 0 * d = 0 := Nat.zero_mul d
    rw [sumFns_cast h0]
    simp [prodList, sumFns_zero]
  | succ m ih =>
    have hmul : (m + 1) * d = d + m * d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [sumFns_cast hmul, sumFns_add_split]
    have hrew : ∀ (S1 : Fin d → Bool) (S2 : Fin (m * d) → Bool),
        prodList (m + 1) (fun r => F r (blockSlice (fun k => joinFn S1 S2 (k.cast hmul)) r)) =
        F ⟨0, Nat.succ_pos m⟩ S1 * prodList m (fun r => F r.succ (blockSlice S2 r)) := by
      intro S1 S2
      simp only [prodList]
      congr 1
      · congr 1; funext j
        simp [blockSlice, equivProdFin, Fin.cast, joinFn, j.isLt]
      · apply prodList_congr; intro r
        congr 1; funext j
        simp only [blockSlice, equivProdFin, Fin.cast]
        have hval : (r.succ.val * d + j.val) = d + (r.val * d + j.val) := by
          simp [Fin.val_succ, Nat.add_mul, Nat.one_mul]; omega
        have hnotlt : ¬ (r.succ.val * d + j.val < d) := by omega
        simp only [joinFn, hnotlt, ↓reduceDIte]
        congr 1; apply Fin.ext; simp only; omega
    have hstep1 : ∀ S1 : Fin d → Bool,
        sumFns (m * d) (fun S2 => prodList (m + 1) (fun r => F r (blockSlice (fun k => joinFn S1 S2 (k.cast hmul)) r))) =
        F ⟨0, Nat.succ_pos m⟩ S1 * prodList m (fun r => sumFns d (fun T => F r.succ T)) := by
      intro S1
      rw [sumFns_congr (fun S2 => hrew S1 S2), sumFns_mul_left, ih (fun r => F r.succ)]
    rw [sumFns_congr hstep1, sumFns_mul_right]
    rfl

def sumList : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => f ⟨0, Nat.succ_pos m⟩ + sumList m (fun i => f i.succ)

theorem pow_sumList (x : Nat) : ∀ (m : Nat) (f : Fin m → Nat),
    x ^ sumList m f = prodList m (fun i => x ^ f i)
  | 0, _ => by simp [sumList, prodList]
  | m + 1, f => by simp [sumList, prodList, Nat.pow_add, pow_sumList x m]

theorem subsetWeight_prod_blocks (m d : Nat) (S : Fin (m * d) → Bool) :
    subsetWeight S = sumList m (fun r => subsetWeight (blockSlice S r)) := by
  induction m with
  | zero =>
    have h0 : 0 * d = 0 := Nat.zero_mul d
    have hrew : S = fun k : Fin (0 * d) => (fun i : Fin 0 => Fin.elim0 i) (k.cast h0) := by
      funext k; exact Fin.elim0 (k.cast h0)
    rw [hrew, subsetWeight_cast h0]
    rfl
  | succ m ih =>
    have hmul : (m + 1) * d = d + m * d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    let S1 : Fin d → Bool := blockSlice S ⟨0, Nat.succ_pos m⟩
    let S2 : Fin (m * d) → Bool := fun k => S ⟨d + k.val, by omega⟩
    have hS : S = fun k : Fin ((m + 1) * d) => joinFn S1 S2 (k.cast hmul) := by
      funext k
      by_cases hlt : k.val < d
      · simp only [Fin.cast, joinFn, hlt, ↓reduceDIte, S1, blockSlice, equivProdFin]
        congr 1; apply Fin.ext; simp
      · simp only [Fin.cast, joinFn, hlt, ↓reduceDIte, S2]
        congr 1; apply Fin.ext; simp only; omega
    rw [hS, subsetWeight_cast hmul, subsetWeight_join, ih S2]
    simp only [sumList]
    have hfirst : blockSlice (fun k => joinFn S1 S2 (k.cast hmul)) ⟨0, Nat.succ_pos m⟩ = S1 := by
      funext j; simp [blockSlice, equivProdFin, Fin.cast, joinFn, j.isLt]
    have hrest : ∀ r : Fin m,
        blockSlice (fun k => joinFn S1 S2 (k.cast hmul)) r.succ = blockSlice S2 r := by
      intro r; funext j
      simp only [blockSlice, equivProdFin, Fin.cast]
      have hval : (r.succ.val * d + j.val) = d + (r.val * d + j.val) := by
        simp [Fin.val_succ, Nat.add_mul, Nat.one_mul]; omega
      have hnotlt : ¬ (r.succ.val * d + j.val < d) := by omega
      simp only [joinFn, hnotlt, ↓reduceDIte]
      congr 1; apply Fin.ext; simp only; omega
    rw [hfirst]
    congr 1
    apply congrArg (sumList m)
    funext r
    rw [hrest r]

/-! ### Exact Generating Functions for Small Building Blocks (`K_3`, `K_4`, `NotAll`, `Anchor`) -/

def allTrue {g : Nat} (S : Fin g → Bool) : Bool :=
  (List.finRange g).all S

theorem allTrue_eq_true_iff {g : Nat} (S : Fin g → Bool) :
    allTrue S = true ↔ ∀ i : Fin g, S i = true := by
  unfold allTrue
  simp [List.all_eq_true, List.mem_finRange]

theorem sumFns_allTrue (g x : Nat) :
    sumFns g (fun S => if allTrue S then x ^ subsetWeight S else 0) = x ^ g := by
  induction g with
  | zero => simp [sumFns_zero, allTrue, subsetWeight_zero]
  | succ g ih =>
    rw [sumFns_succ]
    have hfalse : sumFns g (fun f => if allTrue (Fin.cases false f) then x ^ subsetWeight (Fin.cases false f) else 0) = 0 := by
      have hz : ∀ f : Fin g → Bool, allTrue (Fin.cases false f) = false := by
        intro f
        cases h : allTrue (Fin.cases false f) with
        | false => rfl
        | true =>
          have := (allTrue_eq_true_iff _).mp h ⟨0, Nat.succ_pos g⟩
          simp at this
      rw [sumFns_congr (g := fun _ => 0) (fun f => by simp [hz f]), sumFns_zero_fn]
    have htrue : ∀ f : Fin g → Bool, allTrue (Fin.cases true f) = allTrue f := by
      intro f
      cases h1 : allTrue (Fin.cases true f) <;> cases h2 : allTrue f
      · rfl
      · exfalso
        have hf := (allTrue_eq_true_iff f).mp h2
        have : allTrue (Fin.cases true f) = true := (allTrue_eq_true_iff _).mpr (fun i => by
          cases i using Fin.cases with
          | zero => rfl
          | succ j => exact hf j)
        rw [h1] at this; cases this
      · exfalso
        have hf := (allTrue_eq_true_iff _).mp h1
        have : allTrue f = true := (allTrue_eq_true_iff f).mpr (fun j => hf j.succ)
        rw [h2] at this; cases this
      · rfl
    rw [hfalse, Nat.zero_add]
    have hmul : sumFns g (fun f => if allTrue (Fin.cases true f) then x ^ subsetWeight (Fin.cases true f) else 0) =
        sumFns g (fun f => x * (if allTrue f then x ^ subsetWeight f else 0)) := by
      apply sumFns_congr; intro f
      rw [htrue f, subsetWeight_cases_true, Nat.pow_add, Nat.pow_one]
      cases allTrue f <;> simp
    rw [hmul, sumFns_mul_left, ih, Nat.pow_succ, Nat.mul_comm]

theorem sumFns_notAllTrue (g x : Nat) :
    sumFns g (fun S => if !allTrue S then x ^ subsetWeight S else 0) = (1 + x) ^ g - x ^ g := by
  have hsplit :
      sumFns g (fun S => if allTrue S then x ^ subsetWeight S else 0) +
      sumFns g (fun S => if !allTrue S then x ^ subsetWeight S else 0) = (1 + x) ^ g := by
    rw [← sumFns_add,
        sumFns_congr (g := fun S => x ^ subsetWeight S) (fun S => by cases allTrue S <;> simp)]
    exact sumFns_pow_weight g x
  rw [sumFns_allTrue] at hsplit
  omega

/-- Exact generating function for total dominating subsets of `K_3` (`weight ≥ 2`): `3x^2 + x^3`. -/
theorem sumFns_K3 (x : Nat) :
    sumFns 3 (fun S => if decide (subsetWeight S ≥ 2) then x ^ subsetWeight S else 0) =
      3 * x * x + x * x * x := by
  simp only [sumFns_succ, sumFns_zero, subsetWeight_cases_false, subsetWeight_cases_true, subsetWeight_zero]
  simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  omega

/-- Exact generating function for total dominating subsets of `K_4` (`weight ≥ 2`): `6x^2 + 4x^3 + x^4`. -/
theorem sumFns_K4 (x : Nat) :
    sumFns 4 (fun S => if decide (subsetWeight S ≥ 2) then x ^ subsetWeight S else 0) =
      6 * x * x + 4 * x * x * x + x * x * x * x := by
  simp only [sumFns_succ, sumFns_zero, subsetWeight_cases_false, subsetWeight_cases_true, subsetWeight_zero]
  simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  omega

/-! ## Section 4: Explicit `S(K_24)` Pair Indexing & Exact Witness Graph `G_star` (`n = 5068`) -/

/-- Fast O(24) structurally recursive decoding of `e ∈ Fin 276` into `(a, b)` with `0 ≤ a < b < 24`. -/
def decodePairAux : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (22, 23)
  | fuel + 1, idx, a =>
    let row := 23 - a
    if idx < row then (a, a + 1 + idx)
    else decodePairAux fuel (idx - row) (a + 1)

def triOff (a : Nat) : Nat := a * 24 - a * (a + 1) / 2

theorem triOff_step (a : Nat) (ha : a ≤ 23) : triOff (a + 1) = triOff a + (23 - a) := by
  have h : ∀ k : Fin 24, triOff (k.val + 1) = triOff k.val + (23 - k.val) := by decide
  exact h ⟨a, by omega⟩

theorem triOff_23 : triOff 23 = 276 := by decide

theorem triOff_mono {a b : Nat} (hab : a ≤ b) (hb : b ≤ 23) : triOff a ≤ triOff b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact Nat.le_refl _
    · have hstep := triOff_step b (by omega)
      have hprev := ih (by omega) (by omega)
      omega

theorem decodePairAux_spec :
    ∀ (fuel idx a0 : Nat), a0 ≤ 23 → 24 - a0 ≤ fuel → idx < 276 - triOff a0 →
      let p := decodePairAux fuel idx a0
      p.1 < p.2 ∧ p.2 < 24 ∧ triOff p.1 + (p.2 - p.1 - 1) = triOff a0 + idx
  | 0, _, a0, ha0, hfuel, _ => by omega
  | fuel + 1, idx, a0, ha0, hfuel, hidx => by
    unfold decodePairAux
    dsimp only
    split
    · rename_i hlt
      dsimp only
      exact ⟨by omega, by omega, by omega⟩
    · rename_i hge
      have ha0_lt : a0 < 23 := by
        by_cases h23 : a0 = 23
        · subst h23; rw [triOff_23] at hidx; omega
        · omega
      have hstep := triOff_step a0 ha0
      have ih := decodePairAux_spec fuel (idx - (23 - a0)) (a0 + 1) (by omega) (by omega) (by omega)
      refine ⟨ih.1, ih.2.1, ?_⟩
      omega

theorem decodePairAux_inv (a b : Nat) (hab : a < b) (hb : b < 24) :
    ∀ (fuel a0 : Nat), a0 ≤ a → 24 - a0 ≤ fuel →
      decodePairAux fuel (triOff a - triOff a0 + (b - a - 1)) a0 = (a, b)
  | 0, a0, ha0, hfuel => by omega
  | fuel + 1, a0, ha0, hfuel => by
    unfold decodePairAux
    dsimp only
    by_cases heq : a0 = a
    · subst heq
      have hlt : triOff a0 - triOff a0 + (b - a0 - 1) < 23 - a0 := by omega
      simp only [hlt, ↓reduceIte]
      exact Prod.ext rfl (by omega)
    · have hstep := triOff_step a0 (by omega)
      have hmono := triOff_mono (a := a0 + 1) (b := a) (by omega) (by omega)
      have hnotlt : ¬ (triOff a - triOff a0 + (b - a - 1) < 23 - a0) := by omega
      simp only [hnotlt, ↓reduceIte]
      have hsub : triOff a - triOff a0 + (b - a - 1) - (23 - a0) =
          triOff a - triOff (a0 + 1) + (b - a - 1) := by omega
      rw [hsub]
      exact decodePairAux_inv a b hab hb fuel (a0 + 1) (by omega) (by omega)

def pair24 (e : Fin 276) : Fin 24 × Fin 24 :=
  let (a, b) := decodePairAux 24 e.val 0
  if ha : a < 24 then
    if hb : b < 24 then (⟨a, ha⟩, ⟨b, hb⟩) else (⟨0, by omega⟩, ⟨1, by omega⟩)
  else (⟨0, by omega⟩, ⟨1, by omega⟩)

/-- Given `(a, b)` with `a ≠ b`, encode the unordered pair `{a, b}` into `Fin 276`. -/
def pairIdx24 (a b : Fin 24) : Fin 276 :=
  let lo := min a.val b.val
  let hi := max a.val b.val
  let idx := triOff lo + (hi - lo - 1)
  if h : idx < 276 then ⟨idx, h⟩ else ⟨0, by omega⟩

theorem pairIdx24_comm (a b : Fin 24) : pairIdx24 a b = pairIdx24 b a := by
  unfold pairIdx24
  simp only [Nat.min_comm a.val b.val, Nat.max_comm a.val b.val]

theorem pair24_lt (e : Fin 276) : (pair24 e).1.val < (pair24 e).2.val := by
  have hspec := decodePairAux_spec 24 e.val 0 (by omega) (by omega) (by simp [triOff, e.isLt])
  unfold pair24
  dsimp only
  have ha : (decodePairAux 24 e.val 0).1 < 24 := by omega
  have hb : (decodePairAux 24 e.val 0).2 < 24 := hspec.2.1
  simp only [ha, hb, ↓reduceDIte]
  exact hspec.1

theorem pair24_pairIdx24 (a b : Fin 24) (hab : a.val < b.val) : pair24 (pairIdx24 a b) = (a, b) := by
  have hmin : min a.val b.val = a.val := Nat.min_eq_left (Nat.le_of_lt hab)
  have hmax : max a.val b.val = b.val := Nat.max_eq_right (Nat.le_of_lt hab)
  have hlt276 : triOff a.val + (b.val - a.val - 1) < 276 := by
    have hstep := triOff_step a.val (by omega)
    have hmono := triOff_mono (a := a.val + 1) (b := 23) (by omega) (by omega)
    rw [triOff_23] at hmono
    omega
  have hidx : (pairIdx24 a b).val = triOff a.val + (b.val - a.val - 1) := by
    unfold pairIdx24
    dsimp only
    rw [hmin, hmax, dite_eq_left hlt276]
  have hdec : decodePairAux 24 (pairIdx24 a b).val 0 = (a.val, b.val) := by
    rw [hidx]
    have hinv := decodePairAux_inv a.val b.val hab b.isLt 24 0 (by omega) (by omega)
    simpa [triOff] using hinv
  unfold pair24
  rw [hdec]
  dsimp only
  simp only [a.isLt, b.isLt, ↓reduceDIte]

theorem pairIdx24_pair24 (e : Fin 276) : pairIdx24 (pair24 e).1 (pair24 e).2 = e := by
  have hspec := decodePairAux_spec 24 e.val 0 (by omega) (by omega) (by simp [triOff, e.isLt])
  unfold pair24
  dsimp only
  have ha : (decodePairAux 24 e.val 0).1 < 24 := by omega
  have hb : (decodePairAux 24 e.val 0).2 < 24 := hspec.2.1
  simp only [ha, hb, ↓reduceDIte]
  unfold pairIdx24
  dsimp only
  have hmin : min (decodePairAux 24 e.val 0).1 (decodePairAux 24 e.val 0).2 = (decodePairAux 24 e.val 0).1 :=
    Nat.min_eq_left (Nat.le_of_lt hspec.1)
  have hmax : max (decodePairAux 24 e.val 0).1 (decodePairAux 24 e.val 0).2 = (decodePairAux 24 e.val 0).2 :=
    Nat.max_eq_right (Nat.le_of_lt hspec.1)
  rw [hmin, hmax]
  have heq : triOff (decodePairAux 24 e.val 0).1 + ((decodePairAux 24 e.val 0).2 - (decodePairAux 24 e.val 0).1 - 1) = e.val := by
    simpa [triOff] using hspec.2.2
  have hlt : triOff (decodePairAux 24 e.val 0).1 + ((decodePairAux 24 e.val 0).2 - (decodePairAux 24 e.val 0).1 - 1) < 276 := by
    rw [heq]; exact e.isLt
  rw [dite_eq_left hlt]
  exact Fin.ext heq

/-- Map each of the `119` left vertices (`Fin 4 ⊕ (Fin 23 × Fin 5)`) to its block `a ∈ Fin 24`. -/
def leftBlock (x : Fin 119) : Fin 24 :=
  if h : x.val < 4 then ⟨0, by omega⟩
  else ⟨1 + (x.val - 4) / 5, by omega⟩

/-- The `j`-th other block (`j : Fin 23`) distinct from `a : Fin 24`. -/
def skipBlock (a : Fin 24) (j : Fin 23) : Fin 24 :=
  if j.val < a.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

/-- The unique pair index in `Fin 276` associated to switch vertex `(x : Fin 119, j : Fin 23)`. -/
def switchPair (x : Fin 119) (j : Fin 23) : Fin 276 :=
  pairIdx24 (leftBlock x) (skipBlock (leftBlock x) j)

theorem skipBlock_ne (a : Fin 24) (j : Fin 23) : skipBlock a j ≠ a := by
  unfold skipBlock
  split <;> (intro h; have := congrArg Fin.val h; dsimp only at this; omega)

theorem switchPair_block_covers (e : Fin 276) (a : Fin 24) :
    (a = (pair24 e).1 ∨ a = (pair24 e).2) ↔
    ∃ j : Fin 23, pairIdx24 a (skipBlock a j) = e := by
  constructor
  · rintro (rfl | rfl)
    · have hlt := pair24_lt e
      refine ⟨⟨(pair24 e).2.val - 1, by omega⟩, ?_⟩
      have hskip : skipBlock (pair24 e).1 ⟨(pair24 e).2.val - 1, by omega⟩ = (pair24 e).2 := by
        unfold skipBlock
        have hnotlt : ¬ ((pair24 e).2.val - 1 < (pair24 e).1.val) := by omega
        simp only [hnotlt, ↓reduceIte]
        apply Fin.ext; simp only; omega
      rw [hskip, pairIdx24_pair24]
    · have hlt := pair24_lt e
      refine ⟨⟨(pair24 e).1.val, by omega⟩, ?_⟩
      have hskip : skipBlock (pair24 e).2 ⟨(pair24 e).1.val, by omega⟩ = (pair24 e).1 := by
        unfold skipBlock
        simp only [hlt, ↓reduceIte]
      rw [hskip, pairIdx24_comm, pairIdx24_pair24]
  · rintro ⟨j, hj⟩
    let b := skipBlock a j
    have hne : b ≠ a := skipBlock_ne a j
    have hneval : b.val ≠ a.val := fun h => hne (Fin.ext h)
    by_cases hlt : a.val < b.val
    · left
      have hp := pair24_pairIdx24 a b hlt
      rw [hj] at hp
      exact (congrArg Prod.fst hp).symm
    · right
      have hlt' : b.val < a.val := by omega
      have hp := pair24_pairIdx24 b a hlt'
      rw [pairIdx24_comm, hj] at hp
      exact (congrArg Prod.snd hp).symm

theorem switchPair_covers (e : Fin 276) (x : Fin 119) :
    (leftBlock x = (pair24 e).1 ∨ leftBlock x = (pair24 e).2) ↔
    ∃ j : Fin 23, switchPair x j = e :=
  switchPair_block_covers e (leftBlock x)

/-- Concrete structured vertex type for `G_star` (`n = 5068` vertices):
    - `anchor`: `Fin 4` (`0 = p'`, `1 = p`, `2 = q`, `3 = q'`)
    - `sw`: `Fin 119 × Fin 23` (`2737` degree-2 switch vertices `B_cross`)
    - `left`: `Fin 119` (`X_0` of size 4, `X_1..X_23` of size 5)
    - `rc`: `Fin 276 × Fin 8` (`276` gadgets, each with `0 = root u_e`, `1..3 = K_3`, `4..7 = K_4`). -/
abbrev VClq := Fin 4 ⊕ (Fin 119 × Fin 23) ⊕ Fin 119 ⊕ (Fin 276 × Fin 8)

def equivVClq : Equiv VClq (Fin 5068) :=
  let eSw : Equiv (Fin 119 × Fin 23) (Fin 2737) := equivProdFin 119 23
  let eRC : Equiv (Fin 276 × Fin 8) (Fin 2208) := equivProdFin 276 8
  let e34 : Equiv (Fin 119 ⊕ (Fin 276 × Fin 8)) (Fin 2327) :=
    (Equiv.sumCongr (Equiv.refl _) eRC).trans (equivSumFin 119 2208)
  let e234 : Equiv ((Fin 119 × Fin 23) ⊕ (Fin 119 ⊕ (Fin 276 × Fin 8))) (Fin 5064) :=
    (Equiv.sumCongr eSw e34).trans (equivSumFin 2737 2327)
  (Equiv.sumCongr (Equiv.refl _) e234).trans (equivSumFin 4 5064)

/-- Explicit symmetric loopless adjacency relation on `VClq` (Definition 2.1 with
    `p_1 = 1, p_2 = 23, g_1 = 4, F = (3, 4)`). -/
def adjClqBool : VClq → VClq → Bool
  -- Anchor path 0 - 1 - 2 - 3
  | .inl i, .inl j =>
    (i.val == 0 && j.val == 1) || (i.val == 1 && j.val == 0) ||
    (i.val == 1 && j.val == 2) || (i.val == 2 && j.val == 1) ||
    (i.val == 2 && j.val == 3) || (i.val == 3 && j.val == 2)
  -- Anchor hub `1` (= p) connected to all of `left` (X) and all gadget roots `(e, 0)` (U)
  | .inl i, .inr (.inr (.inl _)) => i.val == 1
  | .inr (.inr (.inl _)), .inl i => i.val == 1
  | .inl i, .inr (.inr (.inr (_, t))) => i.val == 1 && t.val == 0
  | .inr (.inr (.inr (_, t))), .inl i => i.val == 1 && t.val == 0
  -- Switch vertex `(x, j)` connected to `left x` and gadget root `(switchPair x j, 0)`
  | .inr (.inl (x, _)), .inr (.inr (.inl y)) => x == y
  | .inr (.inr (.inl y)), .inr (.inl (x, _)) => x == y
  | .inr (.inl (x, j)), .inr (.inr (.inr (e, t))) => switchPair x j == e && t.val == 0
  | .inr (.inr (.inr (e, t))), .inr (.inl (x, j)) => switchPair x j == e && t.val == 0
  -- Inside gadget `e`: root `0` connected to `1..7`; `1..3` form `K_3`; `4..7` form `K_4`
  | .inr (.inr (.inr (e1, t1))), .inr (.inr (.inr (e2, t2))) =>
    e1 == e2 && t1 != t2 &&
      (t1.val == 0 || t2.val == 0 ||
       (decide (1 ≤ t1.val) && decide (t1.val ≤ 3) && decide (1 ≤ t2.val) && decide (t2.val ≤ 3)) ||
       (decide (4 ≤ t1.val) && decide (4 ≤ t2.val)))
  | _, _ => false

theorem adjClqBool_symm : ∀ u v : VClq, adjClqBool u v = adjClqBool v u := by
  intro u v
  rcases u with i | ⟨⟨x, j⟩ | x | ⟨e1, t1⟩⟩ <;>
  rcases v with i' | ⟨⟨x', j'⟩ | x' | ⟨e2, t2⟩⟩ <;>
  simp only [adjClqBool]
  · revert i i'; decide
  · by_cases he : e1 = e2
    · subst he; simp only [BEq.rfl, Bool.true_and]; revert t1 t2; decide
    · have h1 : (e1 == e2) = false := beq_eq_false_iff_ne.mpr he
      have h2 : (e2 == e1) = false := beq_eq_false_iff_ne.mpr (Ne.symm he)
      simp [h1, h2]

theorem adjClqBool_loopless : ∀ v : VClq, adjClqBool v v = false := by
  intro v
  rcases v with i | ⟨⟨x, j⟩ | x | ⟨e, t⟩⟩ <;> simp only [adjClqBool]
  · revert i; decide
  · simp

/-- The explicit finite simple graph `G_star` on `Fin 5068`. -/
def G_star : SimpleGraph (Fin 5068) where
  adj u v := adjClqBool (equivVClq.invFun u) (equivVClq.invFun v) = true
  symm h := by rw [adjClqBool_symm]; exact h
  loopless v := by simp [adjClqBool_loopless]

instance instDecidableG_star : DecidableRel G_star.adj :=
  fun _ _ => inferInstanceAs (Decidable (adjClqBool _ _ = true))

def G_clq_raw : SimpleGraph VClq where
  adj u v := adjClqBool u v = true
  symm h := by rw [adjClqBool_symm]; exact h
  loopless v := by simp [adjClqBool_loopless]

theorem anchor_to_hub : ∀ i : Fin 4, Reachable G_clq_raw (.inl i) (.inl ⟨1, by omega⟩) := by
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact Reachable.step (by simp [G_clq_raw, adjClqBool]) (Reachable.refl _)
  | 1, _ => exact Reachable.refl _
  | 2, _ => exact Reachable.step (by simp [G_clq_raw, adjClqBool]) (Reachable.refl _)
  | 3, _ =>
    exact Reachable.step
      (v := .inl ⟨2, by omega⟩)
      (by simp [G_clq_raw, adjClqBool]; right; rfl)
      (Reachable.step (by simp [G_clq_raw, adjClqBool]) (Reachable.refl _))

theorem G_clq_raw_to_hub (v : VClq) : Reachable G_clq_raw v (.inl ⟨1, by omega⟩) := by
  rcases v with i | ⟨⟨x, j⟩ | x | ⟨e, ⟨t, ht⟩⟩⟩
  · exact anchor_to_hub i
  · exact Reachable.step (v := .inr (.inr (.inl x))) (by simp [G_clq_raw, adjClqBool])
      (Reachable.step (by simp [G_clq_raw, adjClqBool]) (Reachable.refl _))
  · exact Reachable.step (by simp [G_clq_raw, adjClqBool]) (Reachable.refl _)
  · by_cases ht0 : t = 0
    · subst ht0
      exact Reachable.step (by simp [G_clq_raw, adjClqBool]) (Reachable.refl _)
    · exact Reachable.step (v := .inr (.inr (.inr (e, ⟨0, by omega⟩))))
        (by simp [G_clq_raw, adjClqBool, ht0])
        (Reachable.step (by simp [G_clq_raw, adjClqBool]) (Reachable.refl _))

theorem G_star_connected : IsConnected G_star := by
  intro u v
  have h1 : Reachable G_clq_raw (equivVClq.invFun u) (equivVClq.invFun v) :=
    (G_clq_raw_to_hub _).trans (G_clq_raw_to_hub _).symm
  have htr : ∀ a b : VClq, Reachable G_clq_raw a b →
      Reachable G_star (equivVClq.toFun a) (equivVClq.toFun b) := by
    intro a b hab
    induction hab with
    | refl _ => exact Reachable.refl _
    | step hadj _ ih =>
      exact Reachable.step (by
        change adjClqBool (equivVClq.invFun (equivVClq.toFun _)) (equivVClq.invFun (equivVClq.toFun _)) = true
        rw [equivVClq.left_inv, equivVClq.left_inv]
        exact hadj) ih
  simpa [equivVClq.right_inv] using htr _ _ h1

theorem G_star_noIsolated : NoIsolated G_star := by
  intro v
  have hv_raw : ∃ w : VClq, G_clq_raw.adj (equivVClq.invFun v) w := by
    rcases equivVClq.invFun v with ⟨i, hi⟩ | ⟨⟨x, j⟩ | x | ⟨e, ⟨t, ht⟩⟩⟩
    · match i, hi with
      | 0, _ => exact ⟨.inl ⟨1, by omega⟩, by simp [G_clq_raw, adjClqBool]⟩
      | 1, _ => exact ⟨.inl ⟨0, by omega⟩, by simp [G_clq_raw, adjClqBool]⟩
      | 2, _ => exact ⟨.inl ⟨1, by omega⟩, by simp [G_clq_raw, adjClqBool]⟩
      | 3, _ => exact ⟨.inl ⟨2, by omega⟩, by simp [G_clq_raw, adjClqBool]; right; rfl⟩
    · exact ⟨.inr (.inr (.inl x)), by simp [G_clq_raw, adjClqBool]⟩
    · exact ⟨.inl ⟨1, by omega⟩, by simp [G_clq_raw, adjClqBool]⟩
    · by_cases ht0 : t = 0
      · subst ht0
        exact ⟨.inl ⟨1, by omega⟩, by simp [G_clq_raw, adjClqBool]⟩
      · exact ⟨.inr (.inr (.inr (e, ⟨0, by omega⟩))), by simp [G_clq_raw, adjClqBool, ht0]⟩
  rcases hv_raw with ⟨w, hw⟩
  refine ⟨equivVClq.toFun w, ?_⟩
  change adjClqBool (equivVClq.invFun v) (equivVClq.invFun (equivVClq.toFun w)) = true
  rw [equivVClq.left_inv]
  exact hw

/-! ## Section 5: Formal Proof of Lemma 2.1 (`polyEval (totalDomCoeff G_star) 5068 x = evalClq x`) -/

def assembleFn (S_anc : Fin 4 → Bool) (S_sw : Fin 2737 → Bool)
    (S_left : Fin 119 → Bool) (S_rc : Fin 2208 → Bool) : Fin 5068 → Bool :=
  joinFn S_anc (joinFn S_sw (joinFn S_left S_rc))

def gadgetOk (forced : Bool) (T : Fin 8 → Bool) : Bool :=
  let root := T (0 : Fin 8)
  let w3 : Nat := (if T ⟨1, by omega⟩ then 1 else 0) +
                  (if T ⟨2, by omega⟩ then 1 else 0) +
                  (if T ⟨3, by omega⟩ then 1 else 0)
  let w4 : Nat := (if T ⟨4, by omega⟩ then 1 else 0) +
                  (if T ⟨5, by omega⟩ then 1 else 0) +
                  (if T ⟨6, by omega⟩ then 1 else 0) +
                  (if T ⟨7, by omega⟩ then 1 else 0)
  if root then true
  else (!forced) && decide (w3 ≥ 2) && decide (w4 ≥ 2)

def blockFull (S_left : Fin 119 → Bool) (a : Fin 24) : Bool :=
  if a.val == 0 then
    (List.finRange 4).all (fun i => S_left ⟨i.val, by omega⟩)
  else
    (List.finRange 5).all (fun i => S_left ⟨4 + (a.val - 1) * 5 + i.val, by omega⟩)

theorem blockFull_iff (S_left : Fin 119 → Bool) (a : Fin 24) :
    blockFull S_left a = true ↔ ∀ x : Fin 119, leftBlock x = a → S_left x = true := by
  have h0 : ∀ x : Fin 119, leftBlock x = ⟨0, by omega⟩ ↔ x.val < 4 := by
    intro x
    by_cases hlt : x.val < 4
    · simp [leftBlock, hlt]
    · simp only [leftBlock, hlt, ↓reduceDIte, iff_false]
      intro h; have := congrArg Fin.val h; simp at this
  by_cases ha0 : a.val = 0
  · have ha : a = ⟨0, by omega⟩ := Fin.ext ha0
    rw [ha]
    unfold blockFull
    simp only [BEq.rfl, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies]
    constructor
    · intro h x hx
      have hlt : x.val < 4 := (h0 x).mp hx
      exact h ⟨x.val, hlt⟩
    · intro h i
      exact h ⟨i.val, by omega⟩ ((h0 _).mpr i.isLt)
  · unfold blockFull
    have hbeq : (a.val == 0) = false := beq_eq_false_iff_ne.mpr ha0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies]
    constructor
    · intro h x hx
      have hge : ¬ (x.val < 4) := by
        intro hlt
        have := (h0 x).mpr hlt
        rw [hx] at this
        exact ha0 (congrArg Fin.val this)
      have hdiv : 1 + (x.val - 4) / 5 = a.val := by
        have := congrArg Fin.val hx
        simpa [leftBlock, hge] using this
      have hrem : (x.val - 4) % 5 < 5 := Nat.mod_lt _ (by omega)
      have hi := h ⟨(x.val - 4) % 5, hrem⟩
      have hxeq : (⟨4 + (a.val - 1) * 5 + (x.val - 4) % 5, by omega⟩ : Fin 119) = x := by
        apply Fin.ext
        simp only
        have hdm : 5 * ((x.val - 4) / 5) + (x.val - 4) % 5 = x.val - 4 := Nat.div_add_mod _ 5
        omega
      rw [hxeq] at hi
      exact hi
    · intro h i
      apply h
      have hge : ¬ (4 + (a.val - 1) * 5 + i.val < 4) := by omega
      apply Fin.ext
      simp only [leftBlock, hge, ↓reduceDIte]
      have hi : i.val < 5 := i.isLt
      have hdiv : ((a.val - 1) * 5 + i.val) / 5 = a.val - 1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
      have hsub : 4 + (a.val - 1) * 5 + i.val - 4 = (a.val - 1) * 5 + i.val := by omega
      rw [hsub, hdiv]
      omega

theorem k3_of_forall_ne (f : Fin 8 → Bool)
    (h : ∀ t : Fin 8, 1 ≤ t.val → t.val ≤ 3 → ∃ t' : Fin 8, 1 ≤ t'.val ∧ t'.val ≤ 3 ∧ t' ≠ t ∧ f t' = true) :
    (if f ⟨1, by omega⟩ then 1 else 0) + (if f ⟨2, by omega⟩ then 1 else 0) + (if f ⟨3, by omega⟩ then 1 else 0) ≥ 2 := by
  have hdec : ∀ (b1 b2 b3 : Bool),
      (∀ i : Fin 3, ∃ j : Fin 3, j ≠ i ∧ (match j.val with | 0 => b1 | 1 => b2 | _ => b3) = true) →
      (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) ≥ 2 := by decide
  refine hdec (f 1) (f 2) (f 3) (fun i => ?_)
  rcases h ⟨i.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) with ⟨⟨tv, htv⟩, ht1, ht2, hne, hbt⟩
  dsimp at ht1 ht2
  refine ⟨⟨tv - 1, by omega⟩, fun heq => hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this ⊢; omega)), ?_⟩
  dsimp
  match tv, htv, ht1, ht2, hbt with
  | 1, _, _, _, hbt => exact hbt
  | 2, _, _, _, hbt => exact hbt
  | 3, _, _, _, hbt => exact hbt

theorem k4_of_forall_ne (f : Fin 8 → Bool)
    (h : ∀ t : Fin 8, 4 ≤ t.val → ∃ t' : Fin 8, 4 ≤ t'.val ∧ t' ≠ t ∧ f t' = true) :
    (if f ⟨4, by omega⟩ then 1 else 0) + (if f ⟨5, by omega⟩ then 1 else 0) +
    (if f ⟨6, by omega⟩ then 1 else 0) + (if f ⟨7, by omega⟩ then 1 else 0) ≥ 2 := by
  have hdec : ∀ (b4 b5 b6 b7 : Bool),
      (∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧ (match j.val with | 0 => b4 | 1 => b5 | 2 => b6 | _ => b7) = true) →
      (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) + (if b7 then 1 else 0) ≥ 2 := by decide
  refine hdec (f 4) (f 5) (f 6) (f 7) (fun i => ?_)
  rcases h ⟨i.val + 4, by omega⟩ (by dsimp; omega) with ⟨⟨tv, htv⟩, ht4, hne, hbt⟩
  dsimp at ht4
  refine ⟨⟨tv - 4, by omega⟩, fun heq => hne (Fin.ext (by have := congrArg Fin.val heq; dsimp at this ⊢; omega)), ?_⟩
  dsimp
  match tv, htv, ht4, hbt with
  | 4, _, _, hbt => exact hbt
  | 5, _, _, hbt => exact hbt
  | 6, _, _, hbt => exact hbt
  | 7, _, _, hbt => exact hbt

theorem isTotalDom_assemble_iff
    (S_anc : Fin 4 → Bool) (S_sw : Fin 2737 → Bool)
    (S_left : Fin 119 → Bool) (S_rc : Fin 2208 → Bool) :
    IsTotalDom G_star (assembleFn S_anc S_sw S_left S_rc) ↔
      (S_anc ⟨1, by omega⟩ = true ∧ S_anc ⟨2, by omega⟩ = true ∧
       ∀ e : Fin 276,
         gadgetOk (!(blockFull S_left (pair24 e).1 && blockFull S_left (pair24 e).2))
           (blockSlice S_rc e) = true) := by
  let S := assembleFn S_anc S_sw S_left S_rc
  have hAnc : ∀ i : Fin 4, S (equivVClq.toFun (.inl i)) = S_anc i := by
    intro i
    simp [S, assembleFn, equivVClq, Equiv.trans, Equiv.sumCongr, Equiv.refl, equivSumFin, joinFn, i.isLt]
  have hLeft : ∀ x : Fin 119,
      S (equivVClq.toFun (.inr (.inr (.inl x)))) = S_left x := by
    intro x
    have hx := x.isLt
    change joinFn S_anc (joinFn S_sw (joinFn S_left S_rc)) ⟨4 + (2737 + x.val), by omega⟩ = S_left x
    rw [joinFn_right S_anc _ ⟨2737 + x.val, by omega⟩,
        joinFn_right S_sw _ ⟨x.val, by omega⟩,
        joinFn_left S_left S_rc x]
  have hRC : ∀ (e : Fin 276) (t : Fin 8),
      S (equivVClq.toFun (.inr (.inr (.inr (e, t))))) = blockSlice S_rc e t := by
    intro e t
    let idx := equivProdFin 276 8 |>.toFun (e, t)
    have hrc := idx.isLt
    change joinFn S_anc (joinFn S_sw (joinFn S_left S_rc))
        ⟨4 + (2737 + (119 + idx.val)), by omega⟩ = S_rc idx
    rw [joinFn_right S_anc _ ⟨2737 + (119 + idx.val), by omega⟩,
        joinFn_right S_sw _ ⟨119 + idx.val, by omega⟩,
        joinFn_right S_left S_rc idx]
  have hTD : IsTotalDom G_star S ↔ ∀ v : VClq, ∃ u : VClq, adjClqBool v u = true ∧ S (equivVClq.toFun u) = true := by
    constructor
    · intro h v
      rcases h (equivVClq.toFun v) with ⟨u, hu1, hu2⟩
      refine ⟨equivVClq.invFun u, ?_, ?_⟩
      · simpa [G_star, equivVClq.left_inv] using hu1
      · simpa [equivVClq.right_inv] using hu2
    · intro h v
      rcases h (equivVClq.invFun v) with ⟨u, hu1, hu2⟩
      exact ⟨equivVClq.toFun u, by simpa [G_star, equivVClq.left_inv] using hu1, hu2⟩
  rw [hTD]
  constructor
  · intro h
    have hp : S_anc ⟨1, by omega⟩ = true := by
      rcases h (.inl ⟨0, by omega⟩) with ⟨u, hu1, hu2⟩
      rcases u with ⟨i, hi⟩ | ⟨⟨_, _⟩ | _ | ⟨_, _⟩⟩
      · have hi1 : i = 1 := by simp [adjClqBool] at hu1; omega
        subst hi1; simpa [hAnc] using hu2
      · simp [adjClqBool] at hu1
      · simp [adjClqBool] at hu1
      · simp [adjClqBool] at hu1
    have hq : S_anc ⟨2, by omega⟩ = true := by
      rcases h (.inl ⟨3, by omega⟩) with ⟨u, hu1, hu2⟩
      rcases u with ⟨i, hi⟩ | ⟨⟨_, _⟩ | _ | ⟨_, _⟩⟩
      · have hi2 : i = 2 := by simp [adjClqBool] at hu1; omega
        subst hi2; simpa [hAnc] using hu2
      · simp [adjClqBool] at hu1
      · simp [adjClqBool] at hu1
      · simp [adjClqBool] at hu1
    refine ⟨hp, hq, fun e => ?_⟩
    unfold gadgetOk
    by_cases hroot : blockSlice (m := 276) (d := 8) S_rc e (0 : Fin 8) = true
    · simp [hroot]
    · have hrootf : blockSlice (m := 276) (d := 8) S_rc e (0 : Fin 8) = false := Bool.eq_false_iff.mpr hroot
      simp only [hrootf, Bool.false_eq_true, ↓reduceIte]
      have hfull : (blockFull S_left (pair24 e).1 && blockFull S_left (pair24 e).2) = true := by
        rw [Bool.and_eq_true, blockFull_iff, blockFull_iff]
        have hblock : ∀ x : Fin 119, (leftBlock x = (pair24 e).1 ∨ leftBlock x = (pair24 e).2) → S_left x = true := by
          intro x hx
          rcases (switchPair_covers e x).mp hx with ⟨j, hj⟩
          rcases h (.inr (.inl (x, j))) with ⟨u, hu1, hu2⟩
          rcases u with _ | ⟨⟨_, _⟩ | y | ⟨e', t'⟩⟩
          · simp [adjClqBool] at hu1
          · simp [adjClqBool] at hu1
          · simp [adjClqBool] at hu1
            subst hu1; simpa [hLeft] using hu2
          · simp [adjClqBool] at hu1
            rcases hu1 with ⟨he', ht'⟩
            have heq : e' = e := by rw [← hj]; exact he'.symm
            subst heq; subst ht'
            rw [hRC, hrootf] at hu2; cases hu2
        exact ⟨fun x hx => hblock x (.inl hx), fun x hx => hblock x (.inr hx)⟩
      have hw3 : (if blockSlice (m := 276) (d := 8) S_rc e ⟨1, by omega⟩ then 1 else 0) +
                 (if blockSlice (m := 276) (d := 8) S_rc e ⟨2, by omega⟩ then 1 else 0) +
                 (if blockSlice (m := 276) (d := 8) S_rc e ⟨3, by omega⟩ then 1 else 0) ≥ 2 := by
        apply k3_of_forall_ne (blockSlice (m := 276) (d := 8) S_rc e)
        intro t ht1 ht2
        rcases h (.inr (.inr (.inr (e, t)))) with ⟨u, hu1, hu2⟩
        rcases u with _ | ⟨⟨_, _⟩ | _ | ⟨e', t'⟩⟩
        · simp only [adjClqBool, Bool.and_eq_true, beq_iff_eq] at hu1; omega
        · simp only [adjClqBool, Bool.and_eq_true, beq_iff_eq] at hu1; omega
        · simp [adjClqBool] at hu1
        · simp only [adjClqBool, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hu1
          rcases hu1 with ⟨⟨he', hne⟩, hor⟩
          subst he'
          by_cases ht'0 : t'.val = 0
          · have : t' = (0 : Fin 8) := Fin.ext ht'0
            subst this; rw [hRC, hrootf] at hu2; cases hu2
          · refine ⟨t', ?_, ?_, fun h => hne h.symm, by simpa [hRC] using hu2⟩ <;> omega
      have hw4 : (if blockSlice (m := 276) (d := 8) S_rc e ⟨4, by omega⟩ then 1 else 0) +
                 (if blockSlice (m := 276) (d := 8) S_rc e ⟨5, by omega⟩ then 1 else 0) +
                 (if blockSlice (m := 276) (d := 8) S_rc e ⟨6, by omega⟩ then 1 else 0) +
                 (if blockSlice (m := 276) (d := 8) S_rc e ⟨7, by omega⟩ then 1 else 0) ≥ 2 := by
        apply k4_of_forall_ne (blockSlice (m := 276) (d := 8) S_rc e)
        intro t ht4
        rcases h (.inr (.inr (.inr (e, t)))) with ⟨u, hu1, hu2⟩
        rcases u with _ | ⟨⟨_, _⟩ | _ | ⟨e', t'⟩⟩
        · simp only [adjClqBool, Bool.and_eq_true, beq_iff_eq] at hu1; omega
        · simp only [adjClqBool, Bool.and_eq_true, beq_iff_eq] at hu1; omega
        · simp [adjClqBool] at hu1
        · simp only [adjClqBool, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hu1
          rcases hu1 with ⟨⟨he', hne⟩, hor⟩
          subst he'
          by_cases ht'0 : t'.val = 0
          · have : t' = (0 : Fin 8) := Fin.ext ht'0
            subst this; rw [hRC, hrootf] at hu2; cases hu2
          · refine ⟨t', ?_, fun h => hne h.symm, by simpa [hRC] using hu2⟩; omega
      rw [hfull]
      simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hw3, hw4⟩
  · rintro ⟨hp, hq, hgad⟩ v
    rcases v with ⟨i, hi⟩ | ⟨⟨x, j⟩ | x | ⟨e, ⟨t, ht⟩⟩⟩
    · match i, hi with
      | 0, _ => exact ⟨.inl ⟨1, by omega⟩, by simp [adjClqBool], by simpa [hAnc] using hp⟩
      | 1, _ => exact ⟨.inl ⟨2, by omega⟩, by simp [adjClqBool], by simpa [hAnc] using hq⟩
      | 2, _ => exact ⟨.inl ⟨1, by omega⟩, by simp [adjClqBool], by simpa [hAnc] using hp⟩
      | 3, _ => exact ⟨.inl ⟨2, by omega⟩, by simp [adjClqBool], by simpa [hAnc] using hq⟩
    · let e := switchPair x j
      have hge := hgad e
      unfold gadgetOk at hge
      by_cases hroot : blockSlice (m := 276) (d := 8) S_rc e (0 : Fin 8) = true
      · exact ⟨.inr (.inr (.inr (e, (0 : Fin 8)))),
          by simp [adjClqBool, e], by simpa [hRC] using hroot⟩
      · have hrootf : blockSlice (m := 276) (d := 8) S_rc e (0 : Fin 8) = false := Bool.eq_false_iff.mpr hroot
        simp only [hrootf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hge
        have hfull : (blockFull S_left (pair24 e).1 && blockFull S_left (pair24 e).2) = true := by
          cases h : (blockFull S_left (pair24 e).1 && blockFull S_left (pair24 e).2) <;> simp_all
        rw [Bool.and_eq_true, blockFull_iff, blockFull_iff] at hfull
        have hcov : leftBlock x = (pair24 e).1 ∨ leftBlock x = (pair24 e).2 :=
          (switchPair_covers e x).mpr ⟨j, rfl⟩
        have hxS : S_left x = true := by
          rcases hcov with h1 | h2
          · exact hfull.1 x h1
          · exact hfull.2 x h2
        exact ⟨.inr (.inr (.inl x)), by simp [adjClqBool], by simpa [hLeft] using hxS⟩
    · exact ⟨.inl ⟨1, by omega⟩, by simp [adjClqBool], by simpa [hAnc] using hp⟩
    · by_cases ht0 : t = 0
      · subst ht0
        exact ⟨.inl ⟨1, by omega⟩, by simp [adjClqBool], by simpa [hAnc] using hp⟩
      · have hge := hgad e
        unfold gadgetOk at hge
        by_cases hroot : blockSlice (m := 276) (d := 8) S_rc e (0 : Fin 8) = true
        · exact ⟨.inr (.inr (.inr (e, (0 : Fin 8)))),
            by simp [adjClqBool, ht0], by simpa [hRC] using hroot⟩
        · have hrootf : blockSlice (m := 276) (d := 8) S_rc e (0 : Fin 8) = false := Bool.eq_false_iff.mpr hroot
          simp only [hrootf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hge
          rcases hge with ⟨⟨_, hw3⟩, hw4⟩
          by_cases ht3 : t ≤ 3
          · have hex : ∃ t' : Fin 8, 1 ≤ t'.val ∧ t'.val ≤ 3 ∧ t' ≠ ⟨t, ht⟩ ∧ blockSlice (m := 276) (d := 8) S_rc e t' = true := by
              have hchoose3 : ∀ (b1 b2 b3 : Bool),
                  (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) ≥ 2 →
                  ∀ s : Fin 3, ∃ s' : Fin 3, s' ≠ s ∧
                    (match s'.val with | 0 => b1 | 1 => b2 | _ => b3) = true := by
                decide
              rcases hchoose3 _ _ _ hw3 ⟨t - 1, by omega⟩ with ⟨s', hsne, hstrue⟩
              refine ⟨⟨1 + s'.val, by omega⟩, by dsimp; omega, by dsimp; omega, ?_, ?_⟩
              · intro h; have := congrArg Fin.val h; dsimp at this; apply hsne; apply Fin.ext; dsimp; omega
              · rcases s' with ⟨sv, hsv⟩
                match sv, hsv with
                | 0, _ => simpa using hstrue
                | 1, _ => simpa using hstrue
                | 2, _ => simpa using hstrue
            rcases hex with ⟨t', h1, h2, hne, hbt⟩
            exact ⟨.inr (.inr (.inr (e, t'))),
              by
                have hne' : (⟨t, ht⟩ : Fin 8) ≠ t' := fun h => hne h.symm
                simp only [adjClqBool, BEq.rfl, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
                exact ⟨hne', .inl (.inr ⟨⟨⟨by omega, by omega⟩, h1⟩, h2⟩)⟩,
              by simpa [hRC] using hbt⟩
          · have hex : ∃ t' : Fin 8, 4 ≤ t'.val ∧ t' ≠ ⟨t, ht⟩ ∧ blockSlice (m := 276) (d := 8) S_rc e t' = true := by
              have hchoose : ∀ (b4 b5 b6 b7 : Bool),
                  (if b4 then 1 else 0) + (if b5 then 1 else 0) + (if b6 then 1 else 0) + (if b7 then 1 else 0) ≥ 2 →
                  ∀ s : Fin 4, ∃ s' : Fin 4, s' ≠ s ∧
                    (match s'.val with | 0 => b4 | 1 => b5 | 2 => b6 | _ => b7) = true := by
                decide
              rcases hchoose _ _ _ _ hw4 ⟨t - 4, by omega⟩ with ⟨s', hsne, hstrue⟩
              refine ⟨⟨4 + s'.val, by omega⟩, by dsimp; omega, ?_, ?_⟩
              · intro h; have := congrArg Fin.val h; dsimp at this; apply hsne; apply Fin.ext; dsimp; omega
              · rcases s' with ⟨sv, hsv⟩
                match sv, hsv with
                | 0, _ => simpa using hstrue
                | 1, _ => simpa using hstrue
                | 2, _ => simpa using hstrue
                | 3, _ => simpa using hstrue
            rcases hex with ⟨t', h4, hne, hbt⟩
            exact ⟨.inr (.inr (.inr (e, t'))),
              by
                have hne' : (⟨t, ht⟩ : Fin 8) ≠ t' := fun h => hne h.symm
                simp only [adjClqBool, BEq.rfl, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
                exact ⟨hne', .inr ⟨by omega, h4⟩⟩,
              by simpa [hRC] using hbt⟩

/-! ### Exact Generating Function of Each Layer -/

def polyA (x : Nat) : Nat := x * (1 + x) ^ 7
def polyB (x : Nat) : Nat := (3 * x * x + x * x * x) * (6 * x * x + 4 * x * x * x + x * x * x * x)
def polyP (x : Nat) : Nat := polyA x + polyB x

theorem subsetWeight_3 (T : Fin 3 → Bool) :
    subsetWeight T = (if T ⟨0, by omega⟩ then 1 else 0) +
                     (if T ⟨1, by omega⟩ then 1 else 0) +
                     (if T ⟨2, by omega⟩ then 1 else 0) := by
  have h1 : T = Fin.cases (T ⟨0, by omega⟩) (fun i => T i.succ) := by
    funext i; cases i using Fin.cases <;> rfl
  have h2 : (fun i : Fin 2 => T i.succ) = Fin.cases (T ⟨1, by omega⟩) (fun i => T i.succ.succ) := by
    funext i; cases i using Fin.cases <;> rfl
  have h3 : (fun i : Fin 1 => T i.succ.succ) = Fin.cases (T ⟨2, by omega⟩) (fun i => Fin.elim0 i) := by
    funext i; cases i using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have hcalc : subsetWeight T =
      (if T ⟨0, by omega⟩ then 1 else 0) +
      ((if T ⟨1, by omega⟩ then 1 else 0) +
       ((if T ⟨2, by omega⟩ then 1 else 0) + 0)) :=
    calc subsetWeight T
        = subsetWeight (Fin.cases (T ⟨0, by omega⟩) (fun i => T i.succ)) := congrArg subsetWeight h1
      _ = (if T ⟨0, by omega⟩ then 1 else 0) + subsetWeight (fun i => T i.succ) := subsetWeight_cases _ _
      _ = (if T ⟨0, by omega⟩ then 1 else 0) + subsetWeight (Fin.cases (T ⟨1, by omega⟩) (fun i => T i.succ.succ)) := by
            rw [h2]
      _ = (if T ⟨0, by omega⟩ then 1 else 0) + ((if T ⟨1, by omega⟩ then 1 else 0) + subsetWeight (fun i => T i.succ.succ)) := by
            rw [subsetWeight_cases]
      _ = (if T ⟨0, by omega⟩ then 1 else 0) + ((if T ⟨1, by omega⟩ then 1 else 0) +
            subsetWeight (Fin.cases (T ⟨2, by omega⟩) (fun i => Fin.elim0 i))) := by
            rw [h3]
      _ = _ := by rw [subsetWeight_cases, subsetWeight_zero]
  omega

theorem subsetWeight_4 (T : Fin 4 → Bool) :
    subsetWeight T = (if T ⟨0, by omega⟩ then 1 else 0) +
                     (if T ⟨1, by omega⟩ then 1 else 0) +
                     (if T ⟨2, by omega⟩ then 1 else 0) +
                     (if T ⟨3, by omega⟩ then 1 else 0) := by
  have h1 : T = Fin.cases (T ⟨0, by omega⟩) (fun i => T i.succ) := by
    funext i; cases i using Fin.cases <;> rfl
  have h2 : (fun i : Fin 3 => T i.succ) = Fin.cases (T ⟨1, by omega⟩) (fun i => T i.succ.succ) := by
    funext i; cases i using Fin.cases <;> rfl
  have h3 : (fun i : Fin 2 => T i.succ.succ) = Fin.cases (T ⟨2, by omega⟩) (fun i => T i.succ.succ.succ) := by
    funext i; cases i using Fin.cases <;> rfl
  have h4 : (fun i : Fin 1 => T i.succ.succ.succ) = Fin.cases (T ⟨3, by omega⟩) (fun i => Fin.elim0 i) := by
    funext i; cases i using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have hcalc : subsetWeight T =
      (if T ⟨0, by omega⟩ then 1 else 0) +
      ((if T ⟨1, by omega⟩ then 1 else 0) +
       ((if T ⟨2, by omega⟩ then 1 else 0) +
        ((if T ⟨3, by omega⟩ then 1 else 0) + 0))) :=
    calc subsetWeight T
        = subsetWeight (Fin.cases (T ⟨0, by omega⟩) (fun i => T i.succ)) := congrArg subsetWeight h1
      _ = (if T ⟨0, by omega⟩ then 1 else 0) + subsetWeight (fun i => T i.succ) := subsetWeight_cases _ _
      _ = (if T ⟨0, by omega⟩ then 1 else 0) + subsetWeight (Fin.cases (T ⟨1, by omega⟩) (fun i => T i.succ.succ)) := by
            rw [h2]
      _ = (if T ⟨0, by omega⟩ then 1 else 0) + ((if T ⟨1, by omega⟩ then 1 else 0) + subsetWeight (fun i => T i.succ.succ)) := by
            rw [subsetWeight_cases]
      _ = (if T ⟨0, by omega⟩ then 1 else 0) + ((if T ⟨1, by omega⟩ then 1 else 0) +
            subsetWeight (Fin.cases (T ⟨2, by omega⟩) (fun i => T i.succ.succ.succ))) := by
            rw [h3]
      _ = (if T ⟨0, by omega⟩ then 1 else 0) + ((if T ⟨1, by omega⟩ then 1 else 0) +
            ((if T ⟨2, by omega⟩ then 1 else 0) + subsetWeight (fun i => T i.succ.succ.succ))) := by
            rw [subsetWeight_cases]
      _ = (if T ⟨0, by omega⟩ then 1 else 0) + ((if T ⟨1, by omega⟩ then 1 else 0) +
            ((if T ⟨2, by omega⟩ then 1 else 0) + subsetWeight (Fin.cases (T ⟨3, by omega⟩) (fun i => Fin.elim0 i)))) := by
            rw [h4]
      _ = _ := by rw [subsetWeight_cases, subsetWeight_zero]
  omega

theorem sumFns_gadget (forced : Bool) (x : Nat) :
    sumFns 8 (fun T => if gadgetOk forced T then x ^ subsetWeight T else 0) =
      if forced then polyA x else polyP x := by
  rw [sumFns_succ 7]
  have htrue :
      sumFns 7 (fun g => if gadgetOk forced (Fin.cases true g) then x ^ subsetWeight (Fin.cases true g) else 0) =
      polyA x := by
    rw [sumFns_congr (g := fun g => x * x ^ subsetWeight g) (fun g => by
      have h0 : Fin.cases true g (0 : Fin 8) = true := rfl
      simp only [gadgetOk, h0, ↓reduceIte]
      rw [subsetWeight_cases_true, Nat.pow_add, Nat.pow_one])]
    rw [sumFns_mul_left, sumFns_pow_weight]
    rfl
  have hfalse :
      sumFns 7 (fun g => if gadgetOk forced (Fin.cases false g) then x ^ subsetWeight (Fin.cases false g) else 0) =
      if forced then 0 else polyB x := by
    cases forced with
    | true =>
      rw [sumFns_congr (g := fun _ => 0) (fun g => by simp [gadgetOk]), sumFns_zero_fn]
      rfl
    | false =>
      change sumFns (3 + 4) _ = polyB x
      rw [sumFns_add_split 3 4]
      have hrew : ∀ (T3 : Fin 3 → Bool) (T4 : Fin 4 → Bool),
          (if gadgetOk false (Fin.cases false (joinFn T3 T4))
           then x ^ subsetWeight (Fin.cases false (joinFn T3 T4)) else 0) =
          (if decide (subsetWeight T3 ≥ 2) then x ^ subsetWeight T3 else 0) *
          (if decide (subsetWeight T4 ≥ 2) then x ^ subsetWeight T4 else 0) := by
        intro T3 T4
        have hg : gadgetOk false (Fin.cases false (joinFn T3 T4)) =
            (decide (subsetWeight T3 ≥ 2) && decide (subsetWeight T4 ≥ 2)) := by
          unfold gadgetOk
          have h0 : Fin.cases false (joinFn T3 T4) (0 : Fin 8) = false := rfl
          have h1 : Fin.cases false (joinFn T3 T4) ⟨1, by omega⟩ = T3 ⟨0, by omega⟩ := rfl
          have h2 : Fin.cases false (joinFn T3 T4) ⟨2, by omega⟩ = T3 ⟨1, by omega⟩ := rfl
          have h3 : Fin.cases false (joinFn T3 T4) ⟨3, by omega⟩ = T3 ⟨2, by omega⟩ := rfl
          have h4 : Fin.cases false (joinFn T3 T4) ⟨4, by omega⟩ = T4 ⟨0, by omega⟩ := rfl
          have h5 : Fin.cases false (joinFn T3 T4) ⟨5, by omega⟩ = T4 ⟨1, by omega⟩ := rfl
          have h6 : Fin.cases false (joinFn T3 T4) ⟨6, by omega⟩ = T4 ⟨2, by omega⟩ := rfl
          have h7 : Fin.cases false (joinFn T3 T4) ⟨7, by omega⟩ = T4 ⟨3, by omega⟩ := rfl
          simp only [h0, h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
          rw [← subsetWeight_3 T3, ← subsetWeight_4 T4]
        rw [hg, subsetWeight_cases_false, subsetWeight_join, Nat.pow_add]
        cases decide (subsetWeight T3 ≥ 2) <;> cases decide (subsetWeight T4 ≥ 2) <;> simp
      have hstep : ∀ T3 : Fin 3 → Bool,
          sumFns 4 (fun T4 => if gadgetOk false (Fin.cases false (joinFn T3 T4))
            then x ^ subsetWeight (Fin.cases false (joinFn T3 T4)) else 0) =
          (if decide (subsetWeight T3 ≥ 2) then x ^ subsetWeight T3 else 0) *
          (6 * x * x + 4 * x * x * x + x * x * x * x) := by
        intro T3
        rw [sumFns_congr (fun T4 => hrew T3 T4), sumFns_mul_left, sumFns_K4]
      rw [sumFns_congr hstep, sumFns_mul_right, sumFns_K3]
      rfl
  rw [hfalse, htrue]
  cases forced <;> simp [polyP, Nat.add_comm]

private theorem fin_cases_mk0 {n : Nat} (a : Bool) (f : Fin n → Bool) (h : 0 < n + 1) :
    Fin.cases a f ⟨0, h⟩ = a := rfl

private theorem fin_cases_mk1 {n : Nat} (a : Bool) (f : Fin (n + 1) → Bool) (h : 1 < n + 2) :
    Fin.cases a f ⟨1, h⟩ = f ⟨0, Nat.succ_pos n⟩ := rfl

private theorem fin_cases_mk2 {n : Nat} (a : Bool) (f : Fin (n + 2) → Bool) (h : 2 < n + 3) :
    Fin.cases a f ⟨2, h⟩ = f ⟨1, Nat.succ_lt_succ (Nat.succ_pos n)⟩ := rfl

theorem sumFns_anchor (x : Nat) :
    sumFns 4 (fun S => if S ⟨1, by omega⟩ && S ⟨2, by omega⟩ then x ^ subsetWeight S else 0) =
      x * x * (1 + x) ^ 2 := by
  simp only [sumFns_succ, sumFns_zero, subsetWeight_cases_false, subsetWeight_cases_true, subsetWeight_zero,
    fin_cases_mk2, fin_cases_mk1, fin_cases_mk0]
  simp [Nat.pow_succ, Nat.pow_zero, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]

/-- Counting how many pairs `e : Fin 276` have BOTH endpoints full (`!W a && !W b`). -/
def fullPairsCount (W : Fin 24 → Bool) : Nat :=
  (List.finRange 276).countP (fun e => !W (pair24 e).1 && !W (pair24 e).2)

theorem countP_not_add_countP {α : Type} (l : List α) (p : α → Bool) :
    l.countP (fun a => !p a) + l.countP p = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.countP_cons]; cases p a <;> simp <;> omega

theorem nodup_flatMap_prod {α β : Type} (l1 : List α) (l2 : List β)
    (h1 : l1.Nodup) (h2 : l2.Nodup) :
    (l1.flatMap (fun a => l2.map (fun b => (a, b)))).Nodup := by
  induction l1 with
  | nil => simp
  | cons a l1 ih =>
    rcases List.nodup_cons.mp h1 with ⟨ha, hl1⟩
    simp only [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_, ih hl1, ?_⟩
    · exact nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).2) h2
    · intro p hp q hq heq
      subst heq
      rcases List.mem_map.mp hp with ⟨b, _, rfl⟩
      rcases List.mem_flatMap.mp hq with ⟨a', ha', hmem'⟩
      rcases List.mem_map.mp hmem' with ⟨_, _, hpair⟩
      exact ha ((Prod.mk.inj hpair).1 ▸ ha')

theorem nodup_filter {α : Type} (p : α → Bool) : ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rcases List.nodup_cons.mp h with ⟨ha, hl⟩
    simp only [List.filter_cons]
    cases p a
    · exact nodup_filter p hl
    · refine List.nodup_cons.mpr ⟨fun hmem => ha (List.mem_filter.mp hmem).1, nodup_filter p hl⟩

theorem countP_fin24_eq (a : Fin 24) :
    (List.finRange 24).countP (fun b => decide (a.val = b.val)) = 1 := by
  revert a; decide

theorem prodList_ite_countP {m : Nat} (P : Fin m → Bool) (a b : Nat) :
    prodList m (fun i => if P i then a else b) =
      a ^ ((List.finRange m).countP P) * b ^ (m - (List.finRange m).countP P) := by
  induction m with
  | zero => simp [prodList]
  | succ m ih =>
    simp only [prodList]
    rw [ih (fun i => P i.succ)]
    rw [List.finRange_succ, List.countP_cons, List.countP_map]
    have hcomp : (P ∘ Fin.succ) = (fun i => P i.succ) := rfl
    rw [hcomp]
    let c := (List.finRange m).countP (fun i => P i.succ)
    have hcle : c ≤ m := by
      calc c ≤ (List.finRange m).length := List.countP_le_length
        _ = m := List.length_finRange
    have h0eq : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0eq]
    cases hP0 : P 0 with
    | false =>
      have hsub : m + 1 - c = (m - c) + 1 := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      change b * (a ^ c * b ^ (m - c)) = a ^ c * b ^ (m + 1 - c)
      rw [hsub, Nat.pow_succ]; ac_rfl
    | true =>
      have hsub : m + 1 - (c + 1) = m - c := by omega
      simp only [↓reduceIte]
      change a * (a ^ c * b ^ (m - c)) = a ^ (c + 1) * b ^ (m + 1 - (c + 1))
      rw [hsub, Nat.pow_succ]; ac_rfl

/-- Pure combinatorial double-counting: for ANY `W : Fin 24 → Bool`,
    the number of unordered pairs `a < b` with `W a = false ∧ W b = false` is `rem * (rem - 1) / 2`
    where `rem = 24 - subsetWeight W`! -/
theorem fullPairsCount_eq (W : Fin 24 → Bool) :
    fullPairsCount W = (24 - subsetWeight W) * (24 - subsetWeight W - 1) / 2 := by
  let full := (List.finRange 24).countP (fun i => !W i)
  have hfull_eq : full = 24 - subsetWeight W := by
    have hsum := countP_not_add_countP (List.finRange 24) W
    rw [List.length_finRange] at hsum
    unfold subsetWeight; change (List.finRange 24).countP (fun i => !W i) = _; omega
  rw [← hfull_eq]
  let L24 := List.finRange 24
  let allOrd := L24.flatMap (fun a => L24.map (fun b => (a, b)))
  have hnod_allOrd : allOrd.Nodup :=
    nodup_flatMap_prod L24 L24 (List.nodup_finRange 24) (List.nodup_finRange 24)
  have hmem_allOrd : ∀ q : Fin 24 × Fin 24, q ∈ allOrd := by
    intro ⟨a, b⟩
    exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩
  have htot : allOrd.countP (fun p => !W p.1 && !W p.2) = full * full := by
    have hfm : ∀ (l1 l2 : List (Fin 24)),
        (l1.flatMap (fun a => l2.map (fun b => (a, b)))).countP (fun p => !W p.1 && !W p.2) =
        l1.countP (fun a => !W a) * l2.countP (fun b => !W b) := by
      intro l1 l2
      induction l1 with
      | nil => simp
      | cons a l1 ih =>
        simp only [List.flatMap_cons, List.countP_append, List.countP_map, List.countP_cons, ih]
        cases hWa : !W a with
        | false =>
          have hcomp : ((fun p : Fin 24 × Fin 24 => !W p.1 && !W p.2) ∘ fun b => (a, b)) = fun _ => false := by
            funext b; simp [Function.comp, hWa]
          rw [hcomp]
          simp
        | true =>
          have hcomp : ((fun p : Fin 24 × Fin 24 => !W p.1 && !W p.2) ∘ fun b => (a, b)) = fun b => !W b := by
            funext b; simp [Function.comp, hWa]
          rw [hcomp]
          simp [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact hfm L24 L24
  have hsplit :
      allOrd.countP (fun p => !W p.1 && !W p.2) =
      allOrd.countP (fun p => !W p.1 && !W p.2 && decide (p.1.val < p.2.val)) +
      allOrd.countP (fun p => !W p.1 && !W p.2 && decide (p.2.val < p.1.val)) +
      allOrd.countP (fun p => !W p.1 && !W p.2 && decide (p.1.val = p.2.val)) := by
    clear htot hnod_allOrd hmem_allOrd
    induction allOrd with
    | nil => simp
    | cons p l ih =>
      simp only [List.countP_cons, ih]
      by_cases h1 : p.1.val < p.2.val
      · have h2 : ¬ (p.2.val < p.1.val) := by omega
        have h3 : ¬ (p.1.val = p.2.val) := by omega
        cases (!W p.1 && !W p.2) <;> simp [h1, h2, h3] <;> omega
      · by_cases h2 : p.2.val < p.1.val
        · have h3 : ¬ (p.1.val = p.2.val) := by omega
          cases (!W p.1 && !W p.2) <;> simp [h1, h2, h3] <;> omega
        · have h3 : p.1.val = p.2.val := by omega
          cases (!W p.1 && !W p.2) <;> simp [h3] <;> omega
  have hdiag : allOrd.countP (fun p => !W p.1 && !W p.2 && decide (p.1.val = p.2.val)) = full := by
    have hrow : ∀ a : Fin 24,
        (L24.map (fun b => (a, b))).countP (fun p => !W p.1 && !W p.2 && decide (p.1.val = p.2.val)) =
        if !W a then 1 else 0 := by
      intro a
      rw [List.countP_map]
      have heq : (L24.countP ((fun p : Fin 24 × Fin 24 => !W p.1 && !W p.2 && decide (p.1.val = p.2.val)) ∘ fun b => (a, b))) =
          if !W a then L24.countP (fun b => decide (a.val = b.val)) else 0 := by
        cases hWa : !W a with
        | false => simp [Function.comp, hWa, List.countP_eq_zero]
        | true =>
          simp only [↓reduceIte]
          apply List.countP_congr
          intro b _
          simp only [Function.comp, hWa, Bool.true_and]
          by_cases hab : a.val = b.val
          · have : b = a := Fin.ext hab.symm; subst this; simp [hWa]
          · simp [hab]
      rw [heq]
      have h1 : L24.countP (fun b => decide (a.val = b.val)) = 1 := countP_fin24_eq a
      cases !W a <;> simp [h1]
    have hfm2 : ∀ l : List (Fin 24),
        (l.flatMap (fun a => L24.map (fun b => (a, b)))).countP
          (fun p => !W p.1 && !W p.2 && decide (p.1.val = p.2.val)) =
        l.countP (fun a => !W a) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.flatMap_cons, List.countP_append, List.countP_cons, hrow a, ih]
        cases !W a <;> simp <;> omega
    exact hfm2 L24
  have hsymm :
      allOrd.countP (fun p => !W p.1 && !W p.2 && decide (p.2.val < p.1.val)) =
      allOrd.countP (fun p => !W p.1 && !W p.2 && decide (p.1.val < p.2.val)) := by
    let swap : Fin 24 × Fin 24 → Fin 24 × Fin 24 := fun p => (p.2, p.1)
    have hperm : List.Perm (allOrd.map swap) allOrd := by
      have hinj : Function.Injective swap := fun p q h => by
        rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
        simp [swap] at h; exact Prod.ext h.2 h.1
      refine (List.perm_ext_iff_of_nodup (nodup_map_of_inj hinj hnod_allOrd) hnod_allOrd).mpr (fun p => ?_)
      exact ⟨fun _ => hmem_allOrd p, fun _ => List.mem_map.mpr ⟨swap p, hmem_allOrd _, by cases p; rfl⟩⟩
    rw [← hperm.countP_eq, List.countP_map]
    apply List.countP_congr
    intro p _
    simp only [Function.comp, swap]
    cases !W p.1 <;> cases !W p.2 <;> simp
  have hlt_eq :
      allOrd.countP (fun p => !W p.1 && !W p.2 && decide (p.1.val < p.2.val)) =
      fullPairsCount W := by
    have hpair_inj : Function.Injective pair24 := by
      intro e1 e2 h
      have h1 := pairIdx24_pair24 e1
      have h2 := pairIdx24_pair24 e2
      rw [h] at h1
      exact h1.symm.trans h2
    have hperm_lt : List.Perm (allOrd.filter (fun p => decide (p.1.val < p.2.val)))
        ((List.finRange 276).map pair24) := by
      refine (List.perm_ext_iff_of_nodup (nodup_filter _ hnod_allOrd)
        (nodup_map_of_inj hpair_inj (List.nodup_finRange 276))).mpr (fun p => ?_)
      simp only [List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hlt⟩
        exact ⟨pairIdx24 p.1 p.2, pair24_pairIdx24 p.1 p.2 hlt⟩
      · rintro ⟨e, rfl⟩
        exact ⟨hmem_allOrd _, pair24_lt e⟩
    have hfilt : ∀ (l : List (Fin 24 × Fin 24)) (q r : Fin 24 × Fin 24 → Bool),
        l.countP (fun p => q p && r p) = (l.filter r).countP q := by
      intro l q r
      induction l with
      | nil => simp
      | cons p l ih =>
        simp only [List.countP_cons, List.filter_cons]
        cases r p <;> simp [List.countP_cons, ih]
    rw [hfilt, hperm_lt.countP_eq, List.countP_map]
    rfl
  rw [htot, hsymm, hdiag, hlt_eq] at hsplit
  have hmul : full * (full - 1) = 2 * fullPairsCount W := by
    cases h : full with
    | zero => rw [h] at hsplit; simp at hsplit; omega
    | succ f =>
      rw [h] at hsplit
      simp only [Nat.succ_sub_one, Nat.mul_succ] at hsplit ⊢
      omega
  rw [hmul, Nat.mul_div_right _ (by omega)]

/-! ### Exact Left-Layer Grouping `X_u(x)` via `natChoose` -/

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

theorem natChoose_eq_zero_of_lt : ∀ n k, n < k → natChoose n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [natChoose]
    rw [natChoose_eq_zero_of_lt n k (by omega), natChoose_eq_zero_of_lt n (k + 1) (by omega)]

theorem natChoose_succ_self (n : Nat) : natChoose n (n + 1) = 0 :=
  natChoose_eq_zero_of_lt n (n + 1) (by omega)

theorem natChoose_self (n : Nat) : natChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natChoose, ih, natChoose_succ_self]

theorem list_range_split_head (d : Nat) (g : Nat → Nat) :
    ((List.range (d + 1)).map g).sum = g 0 + ((List.range d).map (fun i => g (i + 1))).sum := by
  induction d with
  | zero => simp [List.range_succ]
  | succ d ih =>
    rw [List.range_succ (n := d + 1)]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [ih, List.range_succ (n := d)]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    omega

theorem list_sum_add (l : List Nat) (g1 g2 : Nat → Nat) :
    (l.map g1).sum + (l.map g2).sum = (l.map (fun i => g1 i + g2 i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega

theorem sumFns_weight_eq_choose (m : Nat) (F : Nat → Nat) :
    sumFns m (fun W => F (subsetWeight W)) =
      ((List.range (m + 1)).map (fun u => natChoose m u * F u)).sum := by
  revert F
  induction m with
  | zero =>
    intro F
    simp [sumFns_zero, subsetWeight_zero, List.range_succ, natChoose]
  | succ m ih =>
    intro F
    rw [sumFns_succ]
    have h0 : sumFns m (fun g => F (subsetWeight (Fin.cases false g))) =
        ((List.range (m + 1)).map (fun u => natChoose m u * F u)).sum := by
      rw [sumFns_congr (g := fun g => F (subsetWeight g)) (fun g => by rw [subsetWeight_cases_false])]
      exact ih F
    have h1 : sumFns m (fun g => F (subsetWeight (Fin.cases true g))) =
        ((List.range (m + 1)).map (fun u => natChoose m u * F (u + 1))).sum := by
      rw [sumFns_congr (g := fun g => F (subsetWeight g + 1)) (fun g => by
        rw [subsetWeight_cases_true, Nat.add_comm])]
      exact ih (fun u => F (u + 1))
    rw [h0, h1]
    rw [list_range_split_head (m + 1) (fun u => natChoose (m + 1) u * F u)]
    rw [list_range_split_head m (fun u => natChoose m u * F u)]
    rw [List.range_succ (n := m)]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hmid :
        ((List.range m).map (fun i => natChoose m (i + 1) * F (i + 1))).sum +
        ((List.range m).map (fun i => natChoose m i * F (i + 1))).sum =
        ((List.range m).map (fun i => natChoose (m + 1) (i + 1) * F (i + 1))).sum := by
      rw [list_sum_add]
      congr 1; apply List.map_congr_left; intro i _
      simp only [natChoose, Nat.add_mul]; omega
    have hc0 : natChoose (m + 1) 0 = 1 := rfl
    have hc0' : natChoose m 0 = 1 := by cases m <;> rfl
    rw [hc0, hc0', natChoose_self, natChoose_self]
    omega

/-- Binary exponentiation for fast pure-kernel evaluation. -/
def powBin (b : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, e =>
    if e == 0 then 1
    else
      let half := powBin b fuel (e / 2)
      if e % 2 == 0 then half * half else b * (half * half)

theorem powBin_eq_pow (b : Nat) : ∀ (fuel e : Nat), e < 2 ^ fuel → powBin b fuel e = b ^ e
  | 0, e, he => by
    have : e = 0 := by simp at he; omega
    subst this; rfl
  | fuel + 1, e, he => by
    unfold powBin
    by_cases he0 : e = 0
    · subst he0; simp
    · have hbeq : (e == 0) = false := beq_eq_false_iff_ne.mpr he0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : e / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at he; omega
      rw [powBin_eq_pow b fuel (e / 2) hhalf_lt]
      by_cases heven : e % 2 = 0
      · simp only [heven, BEq.rfl, ↓reduceIte]
        rw [← Nat.pow_add]
        have : e / 2 + e / 2 = e := by omega
        rw [this]
      · have hmod1 : (e % 2 == 0) = false := beq_eq_false_iff_ne.mpr heven
        simp only [hmod1, Bool.false_eq_true, ↓reduceIte]
        rw [← Nat.pow_add, Nat.mul_comm, ← Nat.pow_succ]
        have : (e / 2 + e / 2).succ = e := by omega
        rw [this]

def chooseFast (n k : Nat) : Nat :=
  if k > n then 0
  else
    let k := min k (n - k)
    let rec go (rem i acc : Nat) : Nat :=
      match rem with
      | 0 => acc
      | rem' + 1 => go rem' (i + 1) (acc * (n - i) / (i + 1))
    go k 0 1

theorem chooseFast_23_eq : ∀ u : Fin 24, chooseFast 23 u.val = natChoose 23 u.val := by
  decide

def evalClqTerm (x a p g4 g5 u : Nat) : Nat :=
  let rem := 24 - u
  let fu := rem * (rem - 1) / 2
  let t0 := if u <= 23 then chooseFast 23 u * powBin x 10 (4 + (23 - u) * 5) * powBin g5 6 u else 0
  let t1 := if u >= 1 then chooseFast 23 (u - 1) * powBin x 10 ((24 - u) * 5) * g4 * powBin g5 6 (u - 1) else 0
  (t0 + t1) * powBin a 10 (276 - fu) * powBin p 10 fu

def evalClq (x : Nat) : Nat :=
  let a := x * powBin (1 + x) 4 7
  let b := (3 * x * x + x * x * x) * (6 * x * x + 4 * x * x * x + x * x * x * x)
  let p := a + b
  let g4 := powBin (1 + x) 4 4 - powBin x 4 4
  let g5 := powBin (1 + x) 4 5 - powBin x 4 5
  let rec sumDown : Nat → Nat → Nat
    | 0, acc => acc + evalClqTerm x a p g4 g5 0
    | u + 1, acc => sumDown u (acc + evalClqTerm x a p g4 g5 (u + 1))
  x * x * powBin (1 + x) 13 2739 * sumDown 24 0

def evalClqTermStd (x u : Nat) : Nat :=
  let rem := 24 - u
  let fu := rem * (rem - 1) / 2
  let g4 := (1 + x) ^ 4 - x ^ 4
  let g5 := (1 + x) ^ 5 - x ^ 5
  let t0 := if u ≤ 23 then natChoose 23 u * x ^ (4 + (23 - u) * 5) * g5 ^ u else 0
  let t1 := if u ≥ 1 then natChoose 23 (u - 1) * x ^ ((24 - u) * 5) * g4 * g5 ^ (u - 1) else 0
  (t0 + t1) * polyA x ^ (276 - fu) * polyP x ^ fu

theorem evalClq_eq_std (x : Nat) :
    evalClq x = x * x * (1 + x) ^ 2739 * ((List.range 25).map (evalClqTermStd x)).sum := by
  unfold evalClq
  have ha : x * powBin (1 + x) 4 7 = polyA x := by
    rw [powBin_eq_pow (1 + x) 4 7 (by decide)]; rfl
  have hg4 : powBin (1 + x) 4 4 - powBin x 4 4 = (1 + x) ^ 4 - x ^ 4 := by
    rw [powBin_eq_pow (1 + x) 4 4 (by decide), powBin_eq_pow x 4 4 (by decide)]
  have hg5 : powBin (1 + x) 4 5 - powBin x 4 5 = (1 + x) ^ 5 - x ^ 5 := by
    rw [powBin_eq_pow (1 + x) 4 5 (by decide), powBin_eq_pow x 4 5 (by decide)]
  have h13 : 2739 < 2 ^ 13 := by decide
  have h2739 : powBin (1 + x) 13 2739 = (1 + x) ^ 2739 :=
    powBin_eq_pow (1 + x) 13 2739 h13
  have hterm : ∀ u ≤ 24,
      evalClqTerm x (polyA x) (polyP x) ((1 + x) ^ 4 - x ^ 4) ((1 + x) ^ 5 - x ^ 5) u =
      evalClqTermStd x u := by
    intro u hu
    unfold evalClqTerm evalClqTermStd
    dsimp only
    have hrem_fu : (24 - u) * (24 - u - 1) / 2 ≤ 276 := by
      have hle24 : 24 - u ≤ 24 := by omega
      have hle23 : 24 - u - 1 ≤ 23 := by omega
      have hprod : (24 - u) * (24 - u - 1) ≤ 24 * 23 := Nat.mul_le_mul hle24 hle23
      omega
    have ht0 :
        (if u ≤ 23 then chooseFast 23 u * powBin x 10 (4 + (23 - u) * 5) * powBin ((1 + x) ^ 5 - x ^ 5) 6 u else 0) =
        (if u ≤ 23 then natChoose 23 u * x ^ (4 + (23 - u) * 5) * ((1 + x) ^ 5 - x ^ 5) ^ u else 0) := by
      by_cases h23 : u ≤ 23
      · simp only [h23, ↓reduceIte]
        rw [chooseFast_23_eq ⟨u, by omega⟩]
        rw [powBin_eq_pow x 10 _ (by omega), powBin_eq_pow _ 6 _ (by omega)]
      · simp [h23]
    have ht1 :
        (if u ≥ 1 then chooseFast 23 (u - 1) * powBin x 10 ((24 - u) * 5) * ((1 + x) ^ 4 - x ^ 4) * powBin ((1 + x) ^ 5 - x ^ 5) 6 (u - 1) else 0) =
        (if u ≥ 1 then natChoose 23 (u - 1) * x ^ ((24 - u) * 5) * ((1 + x) ^ 4 - x ^ 4) * ((1 + x) ^ 5 - x ^ 5) ^ (u - 1) else 0) := by
      by_cases h1 : u ≥ 1
      · simp only [h1, ↓reduceIte]
        rw [chooseFast_23_eq ⟨u - 1, by omega⟩]
        rw [powBin_eq_pow x 10 _ (by omega), powBin_eq_pow _ 6 _ (by omega)]
      · simp [h1]
    rw [ht0, ht1, powBin_eq_pow (polyA x) 10 _ (by omega), powBin_eq_pow (polyP x) 10 _ (by omega)]
  have hsum : ∀ (k acc : Nat), k ≤ 24 →
      evalClq.sumDown x (polyA x) (polyP x) ((1 + x) ^ 4 - x ^ 4) ((1 + x) ^ 5 - x ^ 5) k acc =
      acc + ((List.range (k + 1)).map (evalClqTermStd x)).sum := by
    intro k
    induction k with
    | zero =>
      intro acc _
      simp [evalClq.sumDown, List.range_succ, hterm 0 (by omega)]
    | succ k ih =>
      intro acc hk
      simp only [evalClq.sumDown]
      rw [ih _ (by omega), hterm (k + 1) hk, List.range_succ (n := k + 1)]
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      omega
  have hp : polyA x + (3 * x * x + x * x * x) * (6 * x * x + 4 * x * x * x + x * x * x * x) = polyP x := rfl
  dsimp only
  rw [ha, hp, hg4, hg5, h2739, hsum 24 0 (Nat.le_refl 24), Nat.zero_add]

private theorem G_star_hinner (x : Nat)
    (S_anc : Fin 4 → Bool) (S_sw : Fin 2737 → Bool)
    (S_left : Fin 119 → Bool) (S_rc : Fin 2208 → Bool) :
    (if decide (IsTotalDom G_star (assembleFn S_anc S_sw S_left S_rc))
     then x ^ subsetWeight (assembleFn S_anc S_sw S_left S_rc) else 0) =
    ((if S_anc ⟨1, by omega⟩ && S_anc ⟨2, by omega⟩ then x ^ subsetWeight S_anc else 0) *
     x ^ subsetWeight S_sw * x ^ subsetWeight S_left) *
    (prodList 276 (fun e =>
      if gadgetOk (!(blockFull S_left (pair24 e).1 && blockFull S_left (pair24 e).2))
           (blockSlice (m := 276) (d := 8) S_rc e)
      then x ^ subsetWeight (blockSlice (m := 276) (d := 8) S_rc e) else 0)) := by
  have hiff := isTotalDom_assemble_iff S_anc S_sw S_left S_rc
  have hw : subsetWeight (assembleFn S_anc S_sw S_left S_rc) =
      subsetWeight S_anc + subsetWeight S_sw + subsetWeight S_left +
      sumList 276 (fun e => subsetWeight (blockSlice (m := 276) (d := 8) S_rc e)) := by
    unfold assembleFn
    rw [subsetWeight_join, subsetWeight_join, subsetWeight_join, subsetWeight_prod_blocks 276 8]
    omega
  have hprod :
      prodList 276 (fun e =>
        if gadgetOk (!(blockFull S_left (pair24 e).1 && blockFull S_left (pair24 e).2))
             (blockSlice (m := 276) (d := 8) S_rc e)
        then x ^ subsetWeight (blockSlice (m := 276) (d := 8) S_rc e) else 0) =
      if decide (∀ e : Fin 276,
          gadgetOk (!(blockFull S_left (pair24 e).1 && blockFull S_left (pair24 e).2))
            (blockSlice (m := 276) (d := 8) S_rc e) = true)
      then x ^ sumList 276 (fun e => subsetWeight (blockSlice (m := 276) (d := 8) S_rc e)) else 0 := by
    have hgen : ∀ (m : Nat) (P : Fin m → Bool) (F : Fin m → Nat),
        prodList m (fun i => if P i then F i else 0) =
        if decide (∀ i : Fin m, P i = true) then prodList m F else 0 := by
      intro m
      induction m with
      | zero =>
        intro P F
        have : ∀ i : Fin 0, P i = true := fun i => Fin.elim0 i
        simp [prodList, this]
      | succ m ihm =>
        intro P F
        simp only [prodList]
        rw [ihm (fun i => P i.succ) (fun i => F i.succ)]
        cases hP0 : P ⟨0, Nat.succ_pos m⟩ with
        | false =>
          have hnot : ¬ ∀ i : Fin (m + 1), P i = true := fun hall => by
            have := hall ⟨0, Nat.succ_pos m⟩; rw [hP0] at this; cases this
          simp [hnot]
        | true =>
          by_cases hall : ∀ i : Fin m, P i.succ = true
          · have hall' : ∀ i : Fin (m + 1), P i = true := fun i => by
              cases i using Fin.cases with
              | zero => exact hP0
              | succ j => exact hall j
            simp [hall, hall']
          · have hnot : ¬ ∀ i : Fin (m + 1), P i = true := fun h => hall (fun j => h j.succ)
            simp [hall, hnot]
    rw [hgen, pow_sumList]
  rw [hprod]
  by_cases htd : IsTotalDom G_star (assembleFn S_anc S_sw S_left S_rc)
  · rcases hiff.mp htd with ⟨hp, hq, hgad⟩
    have hdec_t : decide (∀ e : Fin 276,
        gadgetOk (!(blockFull S_left (pair24 e).1 && blockFull S_left (pair24 e).2))
          (blockSlice (m := 276) (d := 8) S_rc e) = true) = true :=
      decide_eq_true hgad
    simp only [htd, decide_true, ↓reduceIte, hp, hq, Bool.and_self, hdec_t, hw, Nat.pow_add]
  · have hfalse : decide (IsTotalDom G_star (assembleFn S_anc S_sw S_left S_rc)) = false :=
      decide_eq_false htd
    rw [hfalse]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hcond : S_anc ⟨1, by omega⟩ = true ∧ S_anc ⟨2, by omega⟩ = true
    · rcases hcond with ⟨hp, hq⟩
      have hngad : ¬ ∀ e : Fin 276,
          gadgetOk (!(blockFull S_left (pair24 e).1 && blockFull S_left (pair24 e).2))
            (blockSlice (m := 276) (d := 8) S_rc e) = true :=
        fun hg => htd (hiff.mpr ⟨hp, hq, hg⟩)
      have hdec_f : decide (∀ e : Fin 276,
          gadgetOk (!(blockFull S_left (pair24 e).1 && blockFull S_left (pair24 e).2))
            (blockSlice (m := 276) (d := 8) S_rc e) = true) = false :=
        decide_eq_false hngad
      rw [hdec_f]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
    · have hand : (S_anc ⟨1, by omega⟩ && S_anc ⟨2, by omega⟩) = false := by
        cases h1 : S_anc ⟨1, by omega⟩ <;> cases h2 : S_anc ⟨2, by omega⟩ <;> simp_all
      rw [hand]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]

private theorem G_star_hrc_eval (x : Nat) (S_left : Fin 119 → Bool) :
    sumFns 2208 (fun S_rc =>
      prodList 276 (fun e =>
        if gadgetOk (!(blockFull S_left (pair24 e).1 && blockFull S_left (pair24 e).2))
             (blockSlice (m := 276) (d := 8) S_rc e)
        then x ^ subsetWeight (blockSlice (m := 276) (d := 8) S_rc e) else 0)) =
    let W := fun a : Fin 24 => !blockFull S_left a
    let fu := (24 - subsetWeight W) * (24 - subsetWeight W - 1) / 2
    polyA x ^ (276 - fu) * polyP x ^ fu := by
  change sumFns (276 * 8) _ = _
  rw [sumFns_prod_blocks 276 8 (fun e T =>
    if gadgetOk (!(blockFull S_left (pair24 e).1 && blockFull S_left (pair24 e).2)) T
    then x ^ subsetWeight T else 0)]
  rw [prodList_congr (fun e => sumFns_gadget _ x)]
  let W := fun a : Fin 24 => !blockFull S_left a
  have hnot : ∀ e : Fin 276,
      (!(blockFull S_left (pair24 e).1 && blockFull S_left (pair24 e).2)) =
      (!(!W (pair24 e).1 && !W (pair24 e).2)) := by
    intro e; simp [W]
  have hnot_if : ∀ e : Fin 276,
      (if !(blockFull S_left (pair24 e).1 && blockFull S_left (pair24 e).2) then polyA x else polyP x) =
      (if !(!W (pair24 e).1 && !W (pair24 e).2) then polyA x else polyP x) :=
    fun e => by rw [hnot e]
  rw [prodList_congr hnot_if]
  rw [prodList_ite_countP]
  have hcomp :
      (List.finRange 276).countP (fun e => !(!W (pair24 e).1 && !W (pair24 e).2)) =
      276 - fullPairsCount W := by
    unfold fullPairsCount
    have hs := countP_not_add_countP (List.finRange 276) (fun e => !W (pair24 e).1 && !W (pair24 e).2)
    rw [List.length_finRange] at hs; omega
  have hle : fullPairsCount W ≤ 276 := by
    unfold fullPairsCount
    calc _ ≤ (List.finRange 276).length := List.countP_le_length
      _ = 276 := List.length_finRange
  rw [hcomp, fullPairsCount_eq W]
  have hsub : 276 - (276 - (24 - subsetWeight W) * (24 - subsetWeight W - 1) / 2) =
      (24 - subsetWeight W) * (24 - subsetWeight W - 1) / 2 := by
    rw [← fullPairsCount_eq W]; omega
  rw [hsub]

private theorem G_star_hSrest_group (x : Nat) (S0 : Fin 4 → Bool) :
    sumFns (23 * 5) (fun Srest =>
      x ^ subsetWeight (joinFn S0 Srest) *
      (let W := fun a : Fin 24 => !blockFull (joinFn S0 Srest) a
       let fu := (24 - subsetWeight W) * (24 - subsetWeight W - 1) / 2
       polyA x ^ (276 - fu) * polyP x ^ fu)) =
    x ^ subsetWeight S0 *
    sumFns 23 (fun Wrest =>
      let u := (if !allTrue S0 then 1 else 0) + subsetWeight Wrest
      let fu := (24 - u) * (24 - u - 1) / 2
      (x ^ ((23 - subsetWeight Wrest) * 5) * ((1 + x) ^ 5 - x ^ 5) ^ subsetWeight Wrest) *
      (polyA x ^ (276 - fu) * polyP x ^ fu)) := by
  have hbf0 : ∀ (Srest : Fin (23 * 5) → Bool),
      blockFull (joinFn S0 Srest) (0 : Fin 24) = allTrue S0 := by
    intro Srest
    simp only [blockFull, Fin.val_zero, BEq.rfl, ↓reduceIte, allTrue]
    exact List.all_congr rfl (fun i => joinFn_left S0 Srest i)
  have hbfr : ∀ (Srest : Fin (23 * 5) → Bool) (r : Fin 23),
      blockFull (joinFn S0 Srest) r.succ = allTrue (blockSlice Srest r) := by
    intro Srest r
    have hne : (r.succ.val == 0) = false := by simp [Fin.val_succ]
    simp only [blockFull, hne, Bool.false_eq_true, ↓reduceIte, allTrue]
    refine List.all_congr rfl (fun i => ?_)
    have hval : 4 + (r.succ.val - 1) * 5 + i.val = 4 + (r.val * 5 + i.val) := by
      simp [Fin.val_succ]; omega
    have hnotlt : ¬ (4 + (r.succ.val - 1) * 5 + i.val < 4) := by omega
    simp only [joinFn, hnotlt, ↓reduceDIte, blockSlice, equivProdFin]
    congr 1; apply Fin.ext; simp only; omega
  have huniq : ∀ (Srest : Fin (23 * 5) → Bool) (val : Nat),
      val = sumFns 23 (fun Wrest =>
        if decide (∀ r : Fin 23, Wrest r = !allTrue (blockSlice Srest r)) then val else 0) := by
    intro Srest val
    let target : Fin 23 → Bool := fun r => !allTrue (blockSlice Srest r)
    have hcount : (allBoolFns 23).countP (fun W => decide (∀ r, W r = target r)) = 1 := by
      have hmem : target ∈ allBoolFns 23 := mem_allBoolFns target
      have hnod : (allBoolFns 23).Nodup := nodup_allBoolFns 23
      have hpred : ∀ W, decide (∀ r, W r = target r) = true ↔ W = target := by
        intro W; simp [funext_iff]
      have hgen : ∀ (l : List (Fin 23 → Bool)), l.Nodup → target ∈ l →
          l.countP (fun W => decide (∀ r, W r = target r)) = 1 := by
        intro l hnd hm
        induction l with
        | nil => cases hm
        | cons a l ih =>
          rcases List.nodup_cons.mp hnd with ⟨hnotin, hnd'⟩
          simp only [List.countP_cons]
          by_cases ha : a = target
          · subst ha
            have hzero : l.countP (fun W => decide (∀ r, W r = target r)) = 0 := by
              rw [List.countP_eq_zero]
              intro W hW hdec
              exact hnotin ((hpred W).mp hdec ▸ hW)
            simp [hzero]
          · have hfalse : decide (∀ r, a r = target r) = false := by
              cases h : decide (∀ r, a r = target r) with
              | false => rfl
              | true => exact absurd ((hpred a).mp h) ha
            have hm' : target ∈ l := by
              rcases List.mem_cons.mp hm with rfl | hmem'
              · exact absurd rfl ha
              · exact hmem'
            simp [hfalse, ih hnd' hm']
      exact hgen _ hnod hmem
    have hsc : ∀ (l : List (Fin 23 → Bool)) (P : (Fin 23 → Bool) → Bool),
        (l.map (fun W => if P W then val else 0)).sum = l.countP P * val := by
      intro l P
      induction l with
      | nil => simp
      | cons a l ihl =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ihl]
        cases P a <;> simp [Nat.add_mul] <;> omega
    unfold sumFns
    rw [hsc, hcount, Nat.one_mul]
  have hswap : ∀ (F : (Fin (23 * 5) → Bool) → (Fin 23 → Bool) → Nat),
      sumFns (23 * 5) (fun Srest => sumFns 23 (fun Wrest => F Srest Wrest)) =
      sumFns 23 (fun Wrest => sumFns (23 * 5) (fun Srest => F Srest Wrest)) := by
    intro F
    unfold sumFns
    have hsum_add : ∀ {α : Type} (l : List α) (g1 g2 : α → Nat),
        (l.map g1).sum + (l.map g2).sum = (l.map (fun i => g1 i + g2 i)).sum := by
      intro α l g1 g2
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega
    have hsum_zero : ∀ {α : Type} (l : List α), (l.map (fun _ => (0 : Nat))).sum = 0 := by
      intro α l
      induction l with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, Nat.zero_add]
    generalize allBoolFns (23 * 5) = l1
    generalize allBoolFns 23 = l2
    induction l1 with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      exact (hsum_zero l2).symm
    | cons a l1 ih1 =>
      simp only [List.map_cons, List.sum_cons, ih1]
      exact hsum_add l2 (fun W => F a W) (fun W => (l1.map (fun S => F S W)).sum)
  rw [sumFns_congr (fun Srest => huniq Srest _), hswap, ← sumFns_mul_left]
  apply sumFns_congr; intro Wrest
  have hW_match : ∀ (Srest : Fin (23 * 5) → Bool),
      (∀ r : Fin 23, Wrest r = !allTrue (blockSlice Srest r)) →
      (fun a : Fin 24 => !blockFull (joinFn S0 Srest) a) = Fin.cases (!allTrue S0) Wrest := by
    intro Srest hmatch
    funext a
    cases a using Fin.cases with
    | zero => simp [hbf0]
    | succ r => simp [hbfr, hmatch r]
  let u := (if !allTrue S0 then 1 else 0) + subsetWeight Wrest
  let fu := (24 - u) * (24 - u - 1) / 2
  have hinner_W : ∀ Srest : Fin (23 * 5) → Bool,
      (if decide (∀ r : Fin 23, Wrest r = !allTrue (blockSlice Srest r)) then
        x ^ subsetWeight (joinFn S0 Srest) *
        (polyA x ^ (276 - (24 - subsetWeight (fun a : Fin 24 => !blockFull (joinFn S0 Srest) a)) *
          (24 - subsetWeight (fun a : Fin 24 => !blockFull (joinFn S0 Srest) a) - 1) / 2) *
         polyP x ^ ((24 - subsetWeight (fun a : Fin 24 => !blockFull (joinFn S0 Srest) a)) *
          (24 - subsetWeight (fun a : Fin 24 => !blockFull (joinFn S0 Srest) a) - 1) / 2))
       else 0) =
      (x ^ subsetWeight S0 * (polyA x ^ (276 - fu) * polyP x ^ fu)) *
      prodList 23 (fun r =>
        if (Wrest r == !allTrue (blockSlice Srest r))
        then x ^ subsetWeight (blockSlice Srest r) else 0) := by
    intro Srest
    by_cases hm : ∀ r : Fin 23, Wrest r = !allTrue (blockSlice Srest r)
    · have hdec_t : decide (∀ r : Fin 23, Wrest r = !allTrue (blockSlice Srest r)) = true :=
        decide_eq_true hm
      have hWeq := hW_match Srest hm
      have hswW : subsetWeight (fun a : Fin 24 => !blockFull (joinFn S0 Srest) a) = u := by
        rw [hWeq, subsetWeight_cases]
      have hpr : prodList 23 (fun r =>
          if (Wrest r == !allTrue (blockSlice Srest r))
          then x ^ subsetWeight (blockSlice Srest r) else 0) =
          x ^ subsetWeight Srest := by
        rw [subsetWeight_prod_blocks 23 5, pow_sumList]
        apply prodList_congr; intro r; simp [hm r]
      rw [hdec_t, hpr, hswW, subsetWeight_join, Nat.pow_add]
      simp only [↓reduceIte]
      change (x ^ subsetWeight S0 * x ^ subsetWeight Srest) * (polyA x ^ (276 - fu) * polyP x ^ fu) = _
      ac_rfl
    · have hdec_f : decide (∀ r : Fin 23, Wrest r = !allTrue (blockSlice Srest r)) = false :=
        decide_eq_false hm
      rw [hdec_f]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hex : ∃ r : Fin 23, Wrest r ≠ !allTrue (blockSlice Srest r) :=
        Decidable.byContradiction fun hno =>
          hm fun r => Decidable.byContradiction fun hne => hno ⟨r, hne⟩
      rcases hex with ⟨r0, hr0⟩
      have hgen0 : ∀ (m : Nat) (f : Fin m → Nat) (i : Fin m), f i = 0 → prodList m f = 0 := by
        intro m
        induction m with
        | zero => intro _ i; exact Fin.elim0 i
        | succ m ihm =>
          intro f i hi
          cases i using Fin.cases with
          | zero => simp [prodList, hi]
          | succ j => simp [prodList, ihm (fun k => f k.succ) j hi]
      have hpr0 : prodList 23 (fun r =>
          if (Wrest r == !allTrue (blockSlice Srest r))
          then x ^ subsetWeight (blockSlice Srest r) else 0) = 0 := by
        refine hgen0 23 _ r0 ?_
        have hbf : (Wrest r0 == !allTrue (blockSlice Srest r0)) = false :=
          beq_eq_false_iff_ne.mpr hr0
        simp [hbf]
      rw [hpr0, Nat.mul_zero]
  rw [sumFns_congr hinner_W, sumFns_mul_left,
      sumFns_prod_blocks 23 5 (fun r T => if (Wrest r == !allTrue T) then x ^ subsetWeight T else 0)]
  have hblk5 : ∀ (b : Bool),
      sumFns 5 (fun T => if (b == !allTrue T) then x ^ subsetWeight T else 0) =
      if b then (1 + x) ^ 5 - x ^ 5 else x ^ 5 := by
    intro b
    cases b with
    | false =>
      rw [sumFns_congr (g := fun T => if allTrue T then x ^ subsetWeight T else 0)
          (fun T => by cases allTrue T <;> simp)]
      exact sumFns_allTrue 5 x
    | true =>
      rw [sumFns_congr (g := fun T => if !allTrue T then x ^ subsetWeight T else 0)
          (fun T => by cases allTrue T <;> simp)]
      exact sumFns_notAllTrue 5 x
  rw [prodList_congr (fun r => hblk5 (Wrest r))]
  rw [prodList_ite_countP Wrest ((1 + x) ^ 5 - x ^ 5) (x ^ 5)]
  rw [← Nat.pow_mul, Nat.mul_comm 5]
  change (x ^ subsetWeight S0 * (polyA x ^ (276 - fu) * polyP x ^ fu)) *
    (((1 + x) ^ 5 - x ^ 5) ^ subsetWeight Wrest * x ^ ((23 - subsetWeight Wrest) * 5)) = _
  dsimp only [fu, u]
  ac_rfl

private theorem sumFns_allTrue_split (g x A B : Nat) :
    sumFns g (fun S0 => x ^ subsetWeight S0 * (if allTrue S0 then A else B)) =
      x ^ g * A + ((1 + x) ^ g - x ^ g) * B := by
  rw [← sumFns_notAllTrue g x, ← sumFns_allTrue g x]
  rw [← sumFns_mul_right, ← sumFns_mul_right, ← sumFns_add]
  apply sumFns_congr; intro S0
  cases allTrue S0 <;> simp

private theorem G_star_left_layer (x : Nat) :
    sumFns 119 (fun S_left =>
      x ^ subsetWeight S_left *
      (let W := fun a : Fin 24 => !blockFull S_left a
       let fu := (24 - subsetWeight W) * (24 - subsetWeight W - 1) / 2
       polyA x ^ (276 - fu) * polyP x ^ fu)) =
    ((List.range 25).map (evalClqTermStd x)).sum := by
  change sumFns (4 + 23 * 5) _ = _
  rw [sumFns_add_split 4 (23 * 5)]
  rw [sumFns_congr (fun S0 => G_star_hSrest_group x S0)]
  let F0 : Nat → Nat := fun u =>
    let fu := (24 - u) * (24 - u - 1) / 2
    x ^ ((23 - u) * 5) * ((1 + x) ^ 5 - x ^ 5) ^ u * (polyA x ^ (276 - fu) * polyP x ^ fu)
  let F1 : Nat → Nat := fun u =>
    let fu := (24 - (1 + u)) * (24 - (1 + u) - 1) / 2
    x ^ ((23 - u) * 5) * ((1 + x) ^ 5 - x ^ 5) ^ u * (polyA x ^ (276 - fu) * polyP x ^ fu)
  have hS0_branch : ∀ S0 : Fin 4 → Bool,
      sumFns 23 (fun Wrest =>
        let u := (if !allTrue S0 then 1 else 0) + subsetWeight Wrest
        let fu := (24 - u) * (24 - u - 1) / 2
        x ^ ((23 - subsetWeight Wrest) * 5) * ((1 + x) ^ 5 - x ^ 5) ^ subsetWeight Wrest *
        (polyA x ^ (276 - fu) * polyP x ^ fu)) =
      if allTrue S0 then sumFns 23 (fun W => F0 (subsetWeight W))
                    else sumFns 23 (fun W => F1 (subsetWeight W)) := by
    intro S0
    cases h : allTrue S0 with
    | true =>
      simp only [↓reduceIte]
      apply sumFns_congr; intro W
      dsimp only [F0]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply sumFns_congr; intro W
      dsimp only [F1]
      simp only [Bool.not_false, ↓reduceIte]
  rw [sumFns_congr (fun S0 => congrArg (x ^ subsetWeight S0 * ·) (hS0_branch S0))]
  rw [sumFns_allTrue_split 4 x]
  rw [sumFns_weight_eq_choose 23 F0, sumFns_weight_eq_choose 23 F1]
  have hmul_sum : ∀ (c : Nat) (l : List Nat) (g : Nat → Nat),
      c * (l.map g).sum = (l.map (fun u => c * g u)).sum := by
    intro c l g
    induction l with
    | nil => simp
    | cons a l ih => simp [List.map_cons, List.sum_cons, Nat.mul_add, ih]
  rw [hmul_sum, hmul_sum]
  let f0 : Nat → Nat := fun u =>
    let fu := (24 - u) * (24 - u - 1) / 2
    natChoose 23 u * x ^ (4 + (23 - u) * 5) * ((1 + x) ^ 5 - x ^ 5) ^ u * polyA x ^ (276 - fu) * polyP x ^ fu
  let f1 : Nat → Nat := fun u =>
    let fu := (24 - u) * (24 - u - 1) / 2
    natChoose 23 (u - 1) * x ^ ((24 - u) * 5) * ((1 + x) ^ 4 - x ^ 4) * ((1 + x) ^ 5 - x ^ 5) ^ (u - 1) *
      polyA x ^ (276 - fu) * polyP x ^ fu
  have hL1 :
      ((List.range 24).map (fun u => x ^ 4 * (natChoose 23 u * F0 u))).sum =
      ((List.range 24).map f0).sum := by
    apply congrArg List.sum; apply List.map_congr_left; intro u _
    simp only [F0, f0, Nat.pow_add]; ac_rfl
  have hL2 :
      ((List.range 24).map (fun u => ((1 + x) ^ 4 - x ^ 4) * (natChoose 23 u * F1 u))).sum =
      ((List.range 24).map (fun u => f1 (u + 1))).sum := by
    apply congrArg List.sum; apply List.map_congr_left; intro u _
    have h1 : 24 - (u + 1) = 23 - u := by omega
    have h2 : 24 - (1 + u) = 23 - u := by omega
    have h3 : u + 1 - 1 = u := by omega
    simp only [F1, f1, h1, h2, h3]; ac_rfl
  rw [hL1, hL2]
  have hr25_tail :
      ((List.range 25).map (evalClqTermStd x)).sum =
      ((List.range 24).map (evalClqTermStd x)).sum + evalClqTermStd x 24 := by
    rw [List.range_succ (n := 24)]; simp [List.map_append, List.sum_append]
  have hr24_tail : ∀ (g : Nat → Nat),
      ((List.range 24).map g).sum = ((List.range 23).map g).sum + g 23 := by
    intro g; rw [List.range_succ (n := 23)]; simp [List.map_append, List.sum_append]
  rw [hr25_tail, list_range_split_head 23 (evalClqTermStd x),
      list_range_split_head 23 f0, hr24_tail (fun u => f1 (u + 1))]
  have hmid_eq :
      ((List.range 23).map (fun i => f0 (i + 1))).sum +
      ((List.range 23).map (fun i => f1 (i + 1))).sum =
      ((List.range 23).map (fun i => evalClqTermStd x (i + 1))).sum := by
    rw [list_sum_add]
    apply congrArg List.sum; apply List.map_congr_left; intro i hi
    have hi23 : i < 23 := List.mem_range.mp hi
    have hle23 : i + 1 ≤ 23 := by omega
    have hge1 : i + 1 ≥ 1 := by omega
    simp only [evalClqTermStd, hle23, hge1, ↓reduceIte, f0, f1, Nat.add_mul]
  have h0_eq : evalClqTermStd x 0 = f0 0 := by simp [evalClqTermStd, f0]
  have h24_eq : evalClqTermStd x 24 = f1 (23 + 1) := by simp [evalClqTermStd, f1]
  rw [h0_eq, h24_eq, ← hmid_eq]
  omega

/-- **Main Bridge Theorem (Formal Proof of Lemma 2.1 for `G_star`)**:
    For every `x : Nat`, the total domination generating function of `G_star`
    equals `evalClq x`. -/
theorem polyEval_G_star_eq_evalClq (x : Nat) :
    polyEval (totalDomCoeff G_star) 5068 x = evalClq x := by
  rw [polyEval_totalDomCoeff, evalClq_eq_std]
  change sumFns (4 + 5064) _ = _
  rw [sumFns_add_split 4 5064]
  have hsplit3 : ∀ S_anc : Fin 4 → Bool,
      sumFns 5064 (fun Srest =>
        if decide (IsTotalDom G_star (joinFn S_anc Srest))
        then x ^ subsetWeight (joinFn S_anc Srest) else 0) =
      sumFns 2737 (fun S_sw => sumFns 119 (fun S_left => sumFns 2208 (fun S_rc =>
        if decide (IsTotalDom G_star (assembleFn S_anc S_sw S_left S_rc))
        then x ^ subsetWeight (assembleFn S_anc S_sw S_left S_rc) else 0))) := by
    intro S_anc
    change sumFns (2737 + 2327) _ = _
    rw [sumFns_add_split 2737 2327]
    apply sumFns_congr; intro S_sw
    change sumFns (119 + 2208) _ = _
    rw [sumFns_add_split 119 2208]
    apply sumFns_congr; intro S_left
    apply sumFns_congr; intro S_rc
    unfold assembleFn
    rfl
  rw [sumFns_congr hsplit3]
  have hstep_rc : ∀ (S_anc : Fin 4 → Bool) (S_sw : Fin 2737 → Bool),
      sumFns 119 (fun S_left => sumFns 2208 (fun S_rc =>
        if decide (IsTotalDom G_star (assembleFn S_anc S_sw S_left S_rc))
        then x ^ subsetWeight (assembleFn S_anc S_sw S_left S_rc) else 0)) =
      ((if S_anc ⟨1, by omega⟩ && S_anc ⟨2, by omega⟩ then x ^ subsetWeight S_anc else 0) *
       x ^ subsetWeight S_sw) *
      sumFns 119 (fun S_left =>
        x ^ subsetWeight S_left *
        (let W := fun a : Fin 24 => !blockFull S_left a
         let fu := (24 - subsetWeight W) * (24 - subsetWeight W - 1) / 2
         polyA x ^ (276 - fu) * polyP x ^ fu)) := by
    intro S_anc S_sw
    have h1 : ∀ S_left : Fin 119 → Bool,
        sumFns 2208 (fun S_rc =>
          if decide (IsTotalDom G_star (assembleFn S_anc S_sw S_left S_rc))
          then x ^ subsetWeight (assembleFn S_anc S_sw S_left S_rc) else 0) =
        ((if S_anc ⟨1, by omega⟩ && S_anc ⟨2, by omega⟩ then x ^ subsetWeight S_anc else 0) *
         x ^ subsetWeight S_sw) *
        (x ^ subsetWeight S_left *
         (let W := fun a : Fin 24 => !blockFull S_left a
          let fu := (24 - subsetWeight W) * (24 - subsetWeight W - 1) / 2
          polyA x ^ (276 - fu) * polyP x ^ fu)) := by
      intro S_left
      rw [sumFns_congr (fun S_rc => G_star_hinner x S_anc S_sw S_left S_rc),
          sumFns_mul_left, G_star_hrc_eval x S_left, Nat.mul_assoc]
    rw [sumFns_congr h1, sumFns_mul_left]
  have hstep_sw : ∀ S_anc : Fin 4 → Bool,
      sumFns 2737 (fun S_sw => sumFns 119 (fun S_left => sumFns 2208 (fun S_rc =>
        if decide (IsTotalDom G_star (assembleFn S_anc S_sw S_left S_rc))
        then x ^ subsetWeight (assembleFn S_anc S_sw S_left S_rc) else 0))) =
      (if S_anc ⟨1, by omega⟩ && S_anc ⟨2, by omega⟩ then x ^ subsetWeight S_anc else 0) *
      (1 + x) ^ 2737 *
      sumFns 119 (fun S_left =>
        x ^ subsetWeight S_left *
        (let W := fun a : Fin 24 => !blockFull S_left a
         let fu := (24 - subsetWeight W) * (24 - subsetWeight W - 1) / 2
         polyA x ^ (276 - fu) * polyP x ^ fu)) := by
    intro S_anc
    rw [sumFns_congr (fun S_sw => hstep_rc S_anc S_sw),
        sumFns_mul_right, sumFns_mul_left, sumFns_pow_weight 2737 x]
  rw [sumFns_congr hstep_sw, sumFns_mul_right, sumFns_mul_right, sumFns_anchor x]
  have hexp2739 : x * x * (1 + x) ^ 2 * (1 + x) ^ 2737 = x * x * (1 + x) ^ 2739 := by
    rw [Nat.mul_assoc, ← Nat.pow_add]
  rw [hexp2739, G_star_left_layer x]

/-! ## Section 6: Pure-Kernel Kronecker Computation & Final Disproof of Conjecture 2.9 -/

def checkDipKronecker : Bool :=
  let B := 5070
  let base := powBin 2 14 B
  let v := evalClq base
  let p2685 := powBin base 13 2685
  let p35 := powBin base 7 35
  let p11 := powBin base 5 11
  let v2685 := v / p2685
  let c2685 := v2685 % base
  let v2720 := v2685 / p35
  let c2720 := v2720 % base
  let v2731 := v2720 / p11
  let c2731 := v2731 % base
  decide (c2685 > c2720 ∧ c2720 < c2731)

/-- Certified purely in Lean 4's kernel (ZERO `native_decide`, ZERO external axioms!). -/
theorem checkDipKronecker_eq_true : checkDipKronecker = true := by decide

theorem G_star_nonunimodal_dip :
    totalDomCoeff G_star 2720 < totalDomCoeff G_star 2685 ∧
    totalDomCoeff G_star 2720 < totalDomCoeff G_star 2731 := by
  let B : Nat := 2 ^ 5070
  have hbound : ∀ i ≤ 5068, totalDomCoeff G_star i < B := by
    intro i _
    have hle : totalDomCoeff G_star i ≤ 2 ^ 5068 := totalDomCoeff_le_pow G_star i
    have hlt : 2 ^ 5068 < 2 ^ 5070 := by
      rw [show (5070 : Nat) = 5068 + 2 from rfl, Nat.pow_add]
      have hpos : 0 < 2 ^ 5068 := Nat.pow_pos (by decide)
      have h4 : (2 : Nat) ^ 2 = 4 := rfl
      rw [h4]
      exact (fun a (ha : 0 < a) => by omega) _ hpos
    exact Nat.lt_of_le_of_lt hle hlt
  have hbase : powBin 2 14 5070 = B := powBin_eq_pow 2 14 5070 (by decide)
  have hp2685 : powBin B 13 2685 = B ^ 2685 := powBin_eq_pow B 13 2685 (by decide)
  have hp35 : powBin B 7 35 = B ^ 35 := powBin_eq_pow B 7 35 (by decide)
  have hp11 : powBin B 5 11 = B ^ 11 := powBin_eq_pow B 5 11 (by decide)
  have heval : evalClq B = polyEval (totalDomCoeff G_star) 5068 B :=
    (polyEval_G_star_eq_evalClq B).symm
  have hdec := checkDipKronecker_eq_true
  unfold checkDipKronecker at hdec
  simp only [hbase, hp2685, hp35, hp11, heval, decide_eq_true_eq] at hdec
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 2685 + 35 = 2720 by rfl] at hdec
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show 2720 + 11 = 2731 by rfl] at hdec
  rw [coeff_eq_polyEval_div_mod (by omega) hbound,
      coeff_eq_polyEval_div_mod (by omega) hbound,
      coeff_eq_polyEval_div_mod (by omega) hbound] at hdec
  exact hdec

/-- **MAIN THEOREM 1 (Connected Explicit Counterexample):**
    There exists a finite, simple, undirected, connected, isolate-free graph on `5068` vertices
    whose total domination polynomial is NOT unimodal. -/
theorem connected_counterexample_AlikhaniJafariConjecture2_9 :
    ∃ (n : Nat) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.adj),
      IsConnected G ∧ NoIsolated G ∧ ¬ IsUnimodal (totalDomCoeff G) n := by
  refine ⟨5068, G_star, instDecidableG_star, G_star_connected, G_star_noIsolated, ?_⟩
  rcases G_star_nonunimodal_dip with ⟨hdip1, hdip2⟩
  exact not_isUnimodal_of_dip (k1 := 2685) (k2 := 2720) (k3 := 2731)
    (by omega) (by omega) (by omega) hdip1 hdip2

/-- **MAIN THEOREM 2 (Disproof of Alikhani & Jafari 2016/2020 Conjecture 2.9):** -/
theorem not_AlikhaniJafariConjecture2_9 : ¬ AlikhaniJafariConjecture2_9 := by
  intro hconj
  rcases connected_counterexample_AlikhaniJafariConjecture2_9 with ⟨n, G, hdec, _, hnoiso, hnotuni⟩
  exact hnotuni (@hconj n G hdec hnoiso)

#print axioms connected_counterexample_AlikhaniJafariConjecture2_9
#print axioms not_AlikhaniJafariConjecture2_9

/-! ## Section 7: Formal Disproof of Conjecture 3.10 & Exact Integer-Root Characterization

Reference:
  S. Alikhani & N. Jafari, "On the roots of total domination polynomial of graphs",
  arXiv:1605.02222 (2016), J. Discrete Math. Sci. Cryptogr. 23(4) (2020), 795–807,
  Conjecture 3.10: "If r is an integer root of D_t(G, x), then r ∈ {-3, -2, -1, 0}."

We formally prove (zero `sorry`, zero `native_decide`, zero extra axioms):
  1. For EVERY integer `r ≥ 2`, the subdivided complete graph `S(K_r)` on `r + r(r-1)/2`
     vertices is simple, connected, bipartite, isolate-free, and satisfies
     `D_t(S(K_r), -r) = 0`.
  2. Specializing to `r = 4` yields a 10-vertex connected bipartite counterexample `S(K_4)`
     with `D_t(S(K_4), -4) = 0`, proving `¬ AlikhaniJafariConjecture3_10`.
  3. Together with `P_4` (root `-1`), `S(K_2)` (root `0`), and non-negativity of coefficients
     for `r > 0`, the set of integer roots of `D_t(G, x)` over finite simple connected
     bipartite isolate-free graphs is EXACTLY `{r : Int | r ≤ 0}`.
-/

def IsBipartite {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.adj u v → c u ≠ c v

/-- Integer evaluation of the polynomial `∑_{k=0}^{n} c(k) * x^k`. -/
def polyEvalInt (c : Nat → Nat) : Nat → Int → Int
  | 0, _ => (c 0 : Int)
  | n + 1, x => polyEvalInt c n x + (c (n + 1) : Int) * x ^ (n + 1)

/-- **Alikhani & Jafari (2016/2020), Conjecture 3.10**:
    Every integer root of the total domination polynomial of a finite simple graph
    without isolated vertices lies in `{-3, -2, -1, 0}`. -/
def AlikhaniJafariConjecture3_10 : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)) [DecidableRel G.adj],
    NoIsolated G →
    ∀ (r : Int), polyEvalInt (totalDomCoeff G) n r = 0 →
      r = -3 ∨ r = -2 ∨ r = -1 ∨ r = 0

theorem int_pow_add (x : Int) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

theorem polyEvalInt_zero_fn (n : Nat) (x : Int) : polyEvalInt (fun _ => 0) n x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [polyEvalInt, ih]

theorem polyEvalInt_congr {f g : Nat → Nat} (n : Nat) (x : Int) (h : ∀ k ≤ n, f k = g k) :
    polyEvalInt f n x = polyEvalInt g n x := by
  induction n with
  | zero => simp [polyEvalInt, h 0 (Nat.le_refl 0)]
  | succ n ih =>
    simp only [polyEvalInt, ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (n + 1) (Nat.le_refl _)]

theorem polyEvalInt_add_fn (f g : Nat → Nat) (n : Nat) (x : Int) :
    polyEvalInt (fun k => f k + g k) n x = polyEvalInt f n x + polyEvalInt g n x := by
  induction n with
  | zero => simp [polyEvalInt, Int.natCast_add]
  | succ n ih =>
    simp only [polyEvalInt, ih, Int.natCast_add, Int.add_mul]
    omega

def shiftMulCoeff (s mult : Nat) (q : Nat → Nat) (k : Nat) : Nat :=
  if s ≤ k then mult * q (k - s) else 0

theorem polyEval_shiftMulCoeff (s mult m x : Nat) (q : Nat → Nat) :
    polyEval (shiftMulCoeff s mult q) (s + m) x = mult * x ^ s * polyEval q m x := by
  induction m with
  | zero =>
    cases s with
    | zero =>
      simp [polyEval, shiftMulCoeff]
    | succ s' =>
      simp only [polyEval]
      have h0 : polyEval (shiftMulCoeff (s' + 1) mult q) s' x = 0 := by
        rw [polyEval_congr (g := fun _ => 0) s' x (fun k hk => by
          have hnot : ¬ (s' + 1 ≤ k) := by omega
          simp [shiftMulCoeff, hnot]), polyEval_zero_fn]
      rw [h0, Nat.zero_add]
      simp only [shiftMulCoeff, Nat.le_refl, ↓reduceIte, Nat.sub_self]
      ac_rfl
  | succ m ih =>
    have hrew : s + (m + 1) = (s + m) + 1 := by omega
    rw [hrew]
    simp only [polyEval, ih, shiftMulCoeff]
    have hle : s ≤ s + m + 1 := by omega
    have hsub : s + m + 1 - s = m + 1 := by omega
    simp only [hle, ↓reduceIte, hsub]
    have hexp : s + m + 1 = s + (m + 1) := by omega
    rw [hexp, Nat.pow_add, Nat.mul_add]
    congr 1
    ac_rfl

theorem polyEvalInt_shiftMulCoeff (s mult m : Nat) (x : Int) (q : Nat → Nat) :
    polyEvalInt (shiftMulCoeff s mult q) (s + m) x =
      (mult : Int) * x ^ s * polyEvalInt q m x := by
  induction m with
  | zero =>
    cases s with
    | zero =>
      simp [polyEvalInt, shiftMulCoeff, Int.natCast_mul]
    | succ s' =>
      simp only [polyEvalInt]
      have h0 : polyEvalInt (shiftMulCoeff (s' + 1) mult q) s' x = 0 := by
        rw [polyEvalInt_congr (g := fun _ => 0) s' x (fun k hk => by
          have hnot : ¬ (s' + 1 ≤ k) := by omega
          simp [shiftMulCoeff, hnot]), polyEvalInt_zero_fn]
      rw [h0, Int.zero_add]
      simp only [shiftMulCoeff, Nat.le_refl, ↓reduceIte, Nat.sub_self, Int.natCast_mul]
      rw [Int.mul_assoc, Int.mul_comm (q 0 : Int) (x ^ (s' + 1)), ← Int.mul_assoc]
  | succ m ih =>
    have hrew : s + (m + 1) = (s + m) + 1 := by omega
    rw [hrew]
    simp only [polyEvalInt, ih, shiftMulCoeff]
    have hle : s ≤ s + m + 1 := by omega
    have hsub : s + m + 1 - s = m + 1 := by omega
    simp only [hle, ↓reduceIte, hsub, Int.natCast_mul]
    have hexp : s + m + 1 = s + (m + 1) := by omega
    rw [hexp, int_pow_add, Int.mul_add]
    congr 1
    rw [Int.mul_assoc (mult : Int) (x ^ s),
        Int.mul_assoc (mult : Int) (q (m + 1) : Int),
        ← Int.mul_assoc (q (m + 1) : Int) (x ^ s),
        Int.mul_comm (q (m + 1) : Int) (x ^ s),
        Int.mul_assoc (x ^ s)]

theorem coeff_eq_of_polyEval_eq {f g : Nat → Nat} {n B : Nat}
    (heq : ∀ x : Nat, polyEval f n x = polyEval g n x)
    (hf : ∀ k ≤ n, f k < B) (hg : ∀ k ≤ n, g k < B) :
    ∀ k ≤ n, f k = g k := by
  intro k hk
  rw [← coeff_eq_polyEval_div_mod hk hf, ← coeff_eq_polyEval_div_mod hk hg, heq B]

/-! ### General Subdivision Graph `S(K_r)` for All `r ≥ 2` -/

def numPairs : Nat → Nat
  | 0 => 0
  | m + 1 => numPairs m + m

def decodePairGen : (r : Nat) → Fin (numPairs r) → Fin r × Fin r
  | 0, e => Fin.elim0 e
  | m + 1, e =>
    if h : e.val < numPairs m then
      let p := decodePairGen m ⟨e.val, h⟩
      (⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, ⟨p.2.val, Nat.lt_succ_of_lt p.2.isLt⟩)
    else
      (⟨e.val - numPairs m, by
        have he : e.val < numPairs m + m := e.isLt
        omega⟩, ⟨m, Nat.lt_succ_self m⟩)

def encodePairGen : (r : Nat) → (i j : Fin r) → i.val < j.val → Fin (numPairs r)
  | 0, i, _, _ => Fin.elim0 i
  | m + 1, i, j, hij =>
    if hjm : j.val < m then
      let e := encodePairGen m ⟨i.val, by omega⟩ ⟨j.val, hjm⟩ hij
      ⟨e.val, by
        have he := e.isLt
        simp only [numPairs]
        omega⟩
    else
      ⟨numPairs m + i.val, by
        have hi : i.val < m := by omega
        simp only [numPairs]
        omega⟩

theorem decodePairGen_lt (r : Nat) (e : Fin (numPairs r)) :
    (decodePairGen r e).1.val < (decodePairGen r e).2.val := by
  induction r with
  | zero => exact Fin.elim0 e
  | succ m ih =>
    simp only [decodePairGen]
    split
    · next h =>
      exact ih ⟨e.val, h⟩
    · next h =>
      have he : e.val < numPairs m + m := e.isLt
      simp only
      omega

theorem decodePairGen_encodePairGen (r : Nat) (i j : Fin r) (hij : i.val < j.val) :
    decodePairGen r (encodePairGen r i j hij) = (i, j) := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [encodePairGen]
    split
    · next hjm =>
      simp only [decodePairGen]
      split
      · next hlt =>
        have hrec := ih ⟨i.val, by omega⟩ ⟨j.val, hjm⟩ hij
        apply Prod.ext <;> apply Fin.ext
        · exact congrArg (fun p => p.1.val) hrec
        · exact congrArg (fun p => p.2.val) hrec
      · next hnot =>
        exact absurd (encodePairGen m ⟨i.val, by omega⟩ ⟨j.val, hjm⟩ hij).isLt hnot
    · next hjm =>
      have hj : j.val = m := by omega
      have hnot : ¬ (numPairs m + i.val < numPairs m) := by omega
      simp only [decodePairGen, hnot, ↓reduceDIte]
      apply Prod.ext <;> apply Fin.ext <;> simp only
      · omega
      · omega

def skAdj (r : Nat) (u v : Fin (r + numPairs r)) : Bool :=
  if hu : u.val < r then
    if hv : v.val < r then false
    else
      let p := decodePairGen r ⟨v.val - r, by omega⟩
      (u.val == p.1.val) || (u.val == p.2.val)
  else
    if hv : v.val < r then
      let p := decodePairGen r ⟨u.val - r, by omega⟩
      (v.val == p.1.val) || (v.val == p.2.val)
    else false

def G_SK (r : Nat) : SimpleGraph (Fin (r + numPairs r)) where
  adj u v := skAdj r u v = true
  symm {u v} h := by
    unfold skAdj at h ⊢
    by_cases hu : u.val < r <;> by_cases hv : v.val < r <;> simp [hu, hv] at h ⊢
    · exact h
    · exact h
  loopless v := by
    unfold skAdj
    by_cases hv : v.val < r <;> simp [hv]

instance instDecidableG_SK (r : Nat) : DecidableRel (G_SK r).adj :=
  fun u v => inferInstanceAs (Decidable (skAdj r u v = true))

theorem G_SK_bipartite (r : Nat) : IsBipartite (G_SK r) := by
  refine ⟨fun v => decide (v.val < r), fun u v h => ?_⟩
  change skAdj r u v = true at h
  unfold skAdj at h
  by_cases hu : u.val < r <;> by_cases hv : v.val < r <;> simp [hu, hv] at h ⊢

theorem G_SK_adj_pair (r : Nat) (e : Fin (numPairs r)) :
    (G_SK r).adj ⟨(decodePairGen r e).1.val, by omega⟩ ⟨r + e.val, by omega⟩ ∧
    (G_SK r).adj ⟨(decodePairGen r e).2.val, by omega⟩ ⟨r + e.val, by omega⟩ := by
  have h1lt : (decodePairGen r e).1.val < r := (decodePairGen r e).1.isLt
  have h2lt : (decodePairGen r e).2.val < r := (decodePairGen r e).2.isLt
  have hnot : ¬ (r + e.val < r) := by omega
  constructor <;> (change skAdj r _ _ = true; unfold skAdj; simp [h1lt, h2lt, hnot])

theorem G_SK_noIsolated (r : Nat) (hr : 2 ≤ r) : NoIsolated (G_SK r) := by
  intro v
  by_cases hv : v.val < r
  · by_cases hv0 : v.val = 0
    · let e := encodePairGen r ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one
      refine ⟨⟨r + e.val, by omega⟩, ?_⟩
      have hadj := (G_SK_adj_pair r e).1
      have hdec := decodePairGen_encodePairGen r ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one
      have hv_eq : (⟨(decodePairGen r e).1.val, by omega⟩ : Fin (r + numPairs r)) = v := by
        apply Fin.ext; simp only; rw [hdec]; exact hv0.symm
      exact (congrArg (fun x => (G_SK r).adj x ⟨r + e.val, by omega⟩) hv_eq).mp hadj
    · have hpos : (0 : Nat) < v.val := Nat.pos_of_ne_zero hv0
      let e := encodePairGen r ⟨0, by omega⟩ ⟨v.val, hv⟩ hpos
      refine ⟨⟨r + e.val, by omega⟩, ?_⟩
      have hadj := (G_SK_adj_pair r e).2
      have hdec := decodePairGen_encodePairGen r ⟨0, by omega⟩ ⟨v.val, hv⟩ hpos
      have hv_eq : (⟨(decodePairGen r e).2.val, by omega⟩ : Fin (r + numPairs r)) = v := by
        apply Fin.ext; simp only; rw [hdec]
      exact (congrArg (fun x => (G_SK r).adj x ⟨r + e.val, by omega⟩) hv_eq).mp hadj
  · let e : Fin (numPairs r) := ⟨v.val - r, by omega⟩
    refine ⟨⟨(decodePairGen r e).1.val, by omega⟩, ?_⟩
    have hv_eq : (⟨r + e.val, by omega⟩ : Fin (r + numPairs r)) = v := by
      apply Fin.ext; simp [e]; omega
    exact (congrArg (fun x => (G_SK r).adj x ⟨(decodePairGen r e).1.val, by omega⟩) hv_eq).mp
      ((G_SK r).symm (G_SK_adj_pair r e).1)

theorem G_SK_reach_zero (r : Nat) (hr : 2 ≤ r) (v : Fin (r + numPairs r)) :
    Reachable (G_SK r) v ⟨0, by omega⟩ := by
  have hA : ∀ (a : Fin r), Reachable (G_SK r) ⟨a.val, by omega⟩ ⟨0, by omega⟩ := by
    intro a
    by_cases ha0 : a.val = 0
    · have heq : (⟨a.val, by omega⟩ : Fin (r + numPairs r)) = ⟨0, by omega⟩ := Fin.ext ha0
      rw [heq]; exact Reachable.refl _
    · have hpos : (0 : Nat) < a.val := Nat.pos_of_ne_zero ha0
      let e := encodePairGen r ⟨0, by omega⟩ a hpos
      have hdec := decodePairGen_encodePairGen r ⟨0, by omega⟩ a hpos
      have h1 := (G_SK_adj_pair r e).1
      have h2 := (G_SK_adj_pair r e).2
      have ha_eq : (⟨(decodePairGen r e).2.val, by omega⟩ : Fin (r + numPairs r)) = ⟨a.val, by omega⟩ := by
        apply Fin.ext; simp only; rw [hdec]
      have h0_eq : (⟨(decodePairGen r e).1.val, by omega⟩ : Fin (r + numPairs r)) = ⟨0, by omega⟩ := by
        apply Fin.ext; simp only; rw [hdec]
      have h2' : (G_SK r).adj ⟨a.val, by omega⟩ ⟨r + e.val, by omega⟩ :=
        (congrArg (fun x => (G_SK r).adj x ⟨r + e.val, by omega⟩) ha_eq).mp h2
      have h1' : (G_SK r).adj ⟨r + e.val, by omega⟩ ⟨0, by omega⟩ :=
        (congrArg (fun x => (G_SK r).adj ⟨r + e.val, by omega⟩ x) h0_eq).mp ((G_SK r).symm h1)
      exact Reachable.step h2' (Reachable.step h1' (Reachable.refl _))
  by_cases hv : v.val < r
  · exact hA ⟨v.val, hv⟩
  · let e : Fin (numPairs r) := ⟨v.val - r, by omega⟩
    have hv_eq : (⟨r + e.val, by omega⟩ : Fin (r + numPairs r)) = v := by
      apply Fin.ext; simp [e]; omega
    have hadj : (G_SK r).adj v ⟨(decodePairGen r e).1.val, by omega⟩ :=
      (congrArg (fun x => (G_SK r).adj x ⟨(decodePairGen r e).1.val, by omega⟩) hv_eq).mp
        ((G_SK r).symm (G_SK_adj_pair r e).1)
    exact Reachable.step hadj (hA (decodePairGen r e).1)

theorem G_SK_connected (r : Nat) (hr : 2 ≤ r) : IsConnected (G_SK r) :=
  fun u v => (G_SK_reach_zero r hr u).trans (G_SK_reach_zero r hr v).symm

/-! ### Combinatorial Weight Lemmas for Vertex Covers of `K_r` -/

theorem subsetWeight_allTrue (n : Nat) : subsetWeight (fun _ : Fin n => true) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hrew : (fun _ : Fin (n + 1) => true) = Fin.cases true (fun _ : Fin n => true) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [hrew, subsetWeight_cases_true, ih]
    omega

theorem subsetWeight_split_head {m : Nat} (S : Fin (m + 1) → Bool) :
    subsetWeight S = (if S ⟨0, Nat.succ_pos m⟩ then 1 else 0) + subsetWeight (fun k => S k.succ) := by
  have hS : S = Fin.cases (S ⟨0, Nat.succ_pos m⟩) (fun k => S k.succ) := by
    funext i; cases i using Fin.cases <;> simp
  calc subsetWeight S
      = subsetWeight (Fin.cases (S ⟨0, Nat.succ_pos m⟩) (fun k => S k.succ)) := congrArg subsetWeight hS
    _ = _ := subsetWeight_cases _ _

theorem weight_lt_of_false {n : Nat} (S : Fin n → Bool) (j : Fin n) (hj : S j = false) :
    subsetWeight S + 1 ≤ n := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    have hw := subsetWeight_split_head S
    cases j using Fin.cases with
    | zero =>
      have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
      rw [hw, h0, hj]
      have hle := subsetWeight_le (fun k : Fin m => S k.succ)
      simp; omega
    | succ j' =>
      have hih := ih (fun k => S k.succ) j' hj
      rw [hw]
      cases S ⟨0, Nat.succ_pos m⟩ <;> simp <;> omega

theorem exists_false_of_weight_lt {n : Nat} (S : Fin n → Bool) (hlt : subsetWeight S < n) :
    ∃ j : Fin n, S j = false := by
  induction n with
  | zero => omega
  | succ m ih =>
    have hw := subsetWeight_split_head S
    cases h0 : S ⟨0, Nat.succ_pos m⟩ with
    | false => exact ⟨⟨0, Nat.succ_pos m⟩, h0⟩
    | true =>
      rw [hw, h0] at hlt
      simp only [↓reduceIte] at hlt
      rcases ih (fun k => S k.succ) (by omega) with ⟨j', hj'⟩
      exact ⟨j'.succ, hj'⟩

theorem weight_add_two_le_of_two_false {n : Nat} (S : Fin n → Bool)
    (i j : Fin n) (hij : i.val < j.val) (hi : S i = false) (hj : S j = false) :
    subsetWeight S + 2 ≤ n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    have hw := subsetWeight_split_head S
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j' =>
        have hlt := weight_lt_of_false (fun k => S k.succ) j' hj
        have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
        rw [hw, h0, hi]; simp; omega
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j' =>
        have hij' : i'.val < j'.val := by simp [Fin.succ] at hij; omega
        have hih := ih (fun k => S k.succ) i' j' hij' hi hj
        rw [hw]
        cases S ⟨0, Nat.succ_pos m⟩ <;> simp <;> omega

theorem exists_two_false_of_weight_lt {n : Nat} (S : Fin n → Bool) (hlt : subsetWeight S + 1 < n) :
    ∃ i j : Fin n, i.val < j.val ∧ S i = false ∧ S j = false := by
  induction n with
  | zero => omega
  | succ m ih =>
    have hw := subsetWeight_split_head S
    cases h0 : S ⟨0, Nat.succ_pos m⟩ with
    | false =>
      rw [hw, h0] at hlt
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hlt
      rcases exists_false_of_weight_lt (fun k => S k.succ) (by omega) with ⟨j', hj'⟩
      exact ⟨⟨0, Nat.succ_pos m⟩, j'.succ, by simp [Fin.succ], h0, hj'⟩
    | true =>
      rw [hw, h0] at hlt
      simp only [↓reduceIte] at hlt
      rcases ih (fun k => S k.succ) (by omega) with ⟨i', j', hij', hi', hj'⟩
      exact ⟨i'.succ, j'.succ, by simp [Fin.succ]; omega, hi', hj'⟩

/-! ### Exact Generating Function Factorization of `S(K_r)` & Disproof of Conjecture 3.10 -/

def BDomA (r : Nat) (S_B : Fin (numPairs r) → Bool) : Prop :=
  ∀ a : Fin r, ∃ e : Fin (numPairs r),
    (a.val = (decodePairGen r e).1.val ∨ a.val = (decodePairGen r e).2.val) ∧ S_B e = true

instance instDecidableBDomA (r : Nat) (S_B : Fin (numPairs r) → Bool) : Decidable (BDomA r S_B) := by
  unfold BDomA; infer_instance

def edgeCoverCoeff (r k : Nat) : Nat :=
  (allBoolFns (numPairs r)).countP (fun S_B => (subsetWeight S_B == k) && decide (BDomA r S_B))

theorem edgeCoverCoeff_le_pow (r k : Nat) : edgeCoverCoeff r k ≤ 2 ^ numPairs r := by
  unfold edgeCoverCoeff
  calc (allBoolFns (numPairs r)).countP _
      ≤ (allBoolFns (numPairs r)).length := List.countP_le_length
    _ = 2 ^ numPairs r := allBoolFns_length (numPairs r)

theorem edgeCoverCoeff_eq_zero_of_gt (r k : Nat) (hk : numPairs r < k) :
    edgeCoverCoeff r k = 0 := by
  unfold edgeCoverCoeff
  apply List.countP_eq_zero.mpr
  intro S_B _
  have hle := subsetWeight_le S_B
  have hne : (subsetWeight S_B == k) = false := by simp [beq_eq_false_iff_ne]; omega
  simp [hne]

theorem isTotalDom_G_SK_iff (r : Nat) (S_A : Fin r → Bool) (S_B : Fin (numPairs r) → Bool) :
    IsTotalDom (G_SK r) (joinFn S_A S_B) ↔ (r - 1 ≤ subsetWeight S_A ∧ BDomA r S_B) := by
  constructor
  · intro htd
    constructor
    · apply Decidable.byContradiction
      intro hnot
      have hlt : subsetWeight S_A + 1 < r := by omega
      rcases exists_two_false_of_weight_lt S_A hlt with ⟨i, j, hij, hi, hj⟩
      let e := encodePairGen r i j hij
      rcases htd ⟨r + e.val, by omega⟩ with ⟨u, hadj, hu⟩
      change skAdj r ⟨r + e.val, by omega⟩ u = true at hadj
      unfold skAdj at hadj
      have hnot_e : ¬ (r + e.val < r) := by omega
      simp only [hnot_e, ↓reduceDIte] at hadj
      by_cases huA : u.val < r
      · simp only [huA, ↓reduceDIte] at hadj
        have hsub : (⟨r + e.val - r, by omega⟩ : Fin (numPairs r)) = e := by apply Fin.ext; simp
        rw [hsub, decodePairGen_encodePairGen] at hadj
        have hu_eq : joinFn S_A S_B u = S_A ⟨u.val, huA⟩ := by
          simp [joinFn, huA]
        rw [hu_eq] at hu
        rcases Bool.or_eq_true_iff.mp hadj with h1 | h2
        · have h1' : (⟨u.val, huA⟩ : Fin r) = i := Fin.ext (beq_iff_eq.mp h1)
          rw [h1', hi] at hu; exact Bool.noConfusion hu
        · have h2' : (⟨u.val, huA⟩ : Fin r) = j := Fin.ext (beq_iff_eq.mp h2)
          rw [h2', hj] at hu; exact Bool.noConfusion hu
      · simp [huA] at hadj
    · intro a
      rcases htd ⟨a.val, by omega⟩ with ⟨u, hadj, hu⟩
      change skAdj r ⟨a.val, by omega⟩ u = true at hadj
      unfold skAdj at hadj
      simp only [a.isLt, ↓reduceDIte] at hadj
      by_cases huA : u.val < r
      · simp [huA] at hadj
      · simp only [huA, ↓reduceDIte] at hadj
        let e : Fin (numPairs r) := ⟨u.val - r, by omega⟩
        refine ⟨e, ?_, ?_⟩
        · rcases Bool.or_eq_true_iff.mp hadj with h1 | h2
          · left; exact beq_iff_eq.mp h1
          · right; exact beq_iff_eq.mp h2
        · have hu_eq : joinFn S_A S_B u = S_B e := by
            simp [joinFn, huA, e]
          rw [← hu_eq]; exact hu
  · rintro ⟨hwA, hB⟩ v
    by_cases hv : v.val < r
    · rcases hB ⟨v.val, hv⟩ with ⟨e, he, hSBe⟩
      refine ⟨⟨r + e.val, by omega⟩, ?_, ?_⟩
      · change skAdj r v ⟨r + e.val, by omega⟩ = true
        unfold skAdj
        have hnot_e : ¬ (r + e.val < r) := by omega
        have hsub : (⟨r + e.val - r, by omega⟩ : Fin (numPairs r)) = e := by apply Fin.ext; simp
        simp only [hv, hnot_e, ↓reduceDIte, hsub]
        rcases he with h1 | h2
        · simp only at h1; simp [h1]
        · simp only at h2; simp [h2]
      · rw [joinFn_right]; exact hSBe
    · let e : Fin (numPairs r) := ⟨v.val - r, by omega⟩
      let p := decodePairGen r e
      have hv_eq : (⟨r + e.val, by omega⟩ : Fin (r + numPairs r)) = v := by
        apply Fin.ext; simp [e]; omega
      cases hp1 : S_A p.1 with
      | true =>
        refine ⟨⟨p.1.val, by omega⟩, ?_, ?_⟩
        · exact (congrArg (fun x => (G_SK r).adj x ⟨p.1.val, by omega⟩) hv_eq).mp
            ((G_SK r).symm (G_SK_adj_pair r e).1)
        · rw [joinFn_left]; exact hp1
      | false =>
        cases hp2 : S_A p.2 with
        | true =>
          refine ⟨⟨p.2.val, by omega⟩, ?_, ?_⟩
          · exact (congrArg (fun x => (G_SK r).adj x ⟨p.2.val, by omega⟩) hv_eq).mp
              ((G_SK r).symm (G_SK_adj_pair r e).2)
          · rw [joinFn_left]; exact hp2
        | false =>
          have hbad := weight_add_two_le_of_two_false S_A p.1 p.2 (decodePairGen_lt r e) hp1 hp2
          omega

theorem sumFns_allTrue_weight (m x : Nat) :
    sumFns m (fun g => if m ≤ subsetWeight g then x ^ subsetWeight g else 0) = x ^ m := by
  induction m with
  | zero =>
    rw [sumFns_zero]; simp [subsetWeight_zero]
  | succ m ih =>
    rw [sumFns_succ]
    have hfalse : sumFns m (fun g =>
        if m + 1 ≤ subsetWeight (Fin.cases false g) then x ^ subsetWeight (Fin.cases false g) else 0) = 0 := by
      have hcongr : ∀ g : Fin m → Bool,
          (if m + 1 ≤ subsetWeight (Fin.cases false g) then x ^ subsetWeight (Fin.cases false g) else 0) = 0 := by
        intro g
        rw [subsetWeight_cases_false]
        have hle := subsetWeight_le g
        have hnot : ¬ (m + 1 ≤ subsetWeight g) := by omega
        simp [hnot]
      rw [sumFns_congr hcongr, sumFns_zero_fn]
    have htrue : sumFns m (fun g =>
        if m + 1 ≤ subsetWeight (Fin.cases true g) then x ^ subsetWeight (Fin.cases true g) else 0) =
        x * x ^ m := by
      have hcongr : ∀ g : Fin m → Bool,
          (if m + 1 ≤ subsetWeight (Fin.cases true g) then x ^ subsetWeight (Fin.cases true g) else 0) =
          x * (if m ≤ subsetWeight g then x ^ subsetWeight g else 0) := by
        intro g
        rw [subsetWeight_cases_true]
        have hiff : (m + 1 ≤ 1 + subsetWeight g) ↔ (m ≤ subsetWeight g) := by omega
        by_cases h : m ≤ subsetWeight g
        · have h' : m + 1 ≤ 1 + subsetWeight g := hiff.mpr h
          simp only [h', h, ↓reduceIte, Nat.pow_add, Nat.pow_one]
        · have h' : ¬ (m + 1 ≤ 1 + subsetWeight g) := fun hc => h (hiff.mp hc)
          simp only [h', h, ↓reduceIte, Nat.mul_zero]
      rw [sumFns_congr hcongr, sumFns_mul_left, ih]
    rw [hfalse, htrue, Nat.zero_add, Nat.pow_succ, Nat.mul_comm]

theorem sumFns_atLeast_pred (r x : Nat) (hr : 1 ≤ r) :
    sumFns r (fun S => if r - 1 ≤ subsetWeight S then x ^ subsetWeight S else 0) =
      r * x ^ (r - 1) + x ^ r := by
  induction r with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [sumFns_succ, sumFns_zero, sumFns_zero]
      simp [subsetWeight_cases_false, subsetWeight_cases_true, subsetWeight_zero]
    | succ k =>
      rw [sumFns_succ]
      have hfalse : sumFns (k + 1) (fun g =>
          if k + 1 + 1 - 1 ≤ subsetWeight (Fin.cases false g) then x ^ subsetWeight (Fin.cases false g) else 0) =
          x ^ (k + 1) := by
        have hcongr : ∀ g : Fin (k + 1) → Bool,
            (if k + 1 + 1 - 1 ≤ subsetWeight (Fin.cases false g) then x ^ subsetWeight (Fin.cases false g) else 0) =
            (if k + 1 ≤ subsetWeight g then x ^ subsetWeight g else 0) := by
          intro g
          rw [subsetWeight_cases_false]
          simp
        rw [sumFns_congr hcongr]
        exact sumFns_allTrue_weight (k + 1) x
      have htrue : sumFns (k + 1) (fun g =>
          if k + 1 + 1 - 1 ≤ subsetWeight (Fin.cases true g) then x ^ subsetWeight (Fin.cases true g) else 0) =
          x * ((k + 1) * x ^ k + x ^ (k + 1)) := by
        have hcongr : ∀ g : Fin (k + 1) → Bool,
            (if k + 1 + 1 - 1 ≤ subsetWeight (Fin.cases true g) then x ^ subsetWeight (Fin.cases true g) else 0) =
            x * (if k + 1 - 1 ≤ subsetWeight g then x ^ subsetWeight g else 0) := by
          intro g
          rw [subsetWeight_cases_true]
          have hiff : (k + 1 + 1 - 1 ≤ 1 + subsetWeight g) ↔ (k + 1 - 1 ≤ subsetWeight g) := by omega
          by_cases h : k + 1 - 1 ≤ subsetWeight g
          · have h' : k + 1 + 1 - 1 ≤ 1 + subsetWeight g := hiff.mpr h
            simp only [h', h, ↓reduceIte, Nat.pow_add, Nat.pow_one]
          · have h' : ¬ (k + 1 + 1 - 1 ≤ 1 + subsetWeight g) := fun hc => h (hiff.mp hc)
            simp only [h', h, ↓reduceIte, Nat.mul_zero]
        rw [sumFns_congr hcongr, sumFns_mul_left, ih (by omega)]
        simp only [Nat.add_sub_cancel]
      rw [hfalse, htrue, Nat.mul_add]
      have h1 : x * ((k + 1) * x ^ k) = (k + 1) * x ^ (k + 1) := by
        rw [Nat.pow_succ]; ac_rfl
      have h2 : x * x ^ (k + 1) = x ^ (k + 1 + 1) := by
        rw [Nat.pow_succ x (k + 1), Nat.mul_comm]
      have hsub : k + 1 + 1 - 1 = k + 1 := by omega
      have hdist : (k + 1 + 1) * x ^ (k + 1) = (k + 1) * x ^ (k + 1) + x ^ (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [h1, h2, hsub, hdist]
      omega

theorem polyEval_G_SK (r x : Nat) (hr : 2 ≤ r) :
    polyEval (totalDomCoeff (G_SK r)) (r + numPairs r) x =
      (r * x ^ (r - 1) + x ^ r) * polyEval (edgeCoverCoeff r) (numPairs r) x := by
  rw [polyEval_totalDomCoeff, sumFns_add_split]
  have hinner : ∀ S_A : Fin r → Bool,
      sumFns (numPairs r) (fun S_B =>
        if decide (IsTotalDom (G_SK r) (joinFn S_A S_B))
        then x ^ subsetWeight (joinFn S_A S_B) else 0) =
      (if r - 1 ≤ subsetWeight S_A then x ^ subsetWeight S_A else 0) *
      sumFns (numPairs r) (fun S_B => if decide (BDomA r S_B) then x ^ subsetWeight S_B else 0) := by
    intro S_A
    rw [← sumFns_mul_left]
    apply sumFns_congr; intro S_B
    rw [subsetWeight_join, Nat.pow_add]
    by_cases hA : r - 1 ≤ subsetWeight S_A
    · by_cases hB : BDomA r S_B
      · have htd : IsTotalDom (G_SK r) (joinFn S_A S_B) := (isTotalDom_G_SK_iff r S_A S_B).mpr ⟨hA, hB⟩
        simp [hA, hB, htd]
      · have hntd : ¬ IsTotalDom (G_SK r) (joinFn S_A S_B) := fun hc => hB ((isTotalDom_G_SK_iff r S_A S_B).mp hc).2
        simp [hA, hB, hntd]
    · have hntd : ¬ IsTotalDom (G_SK r) (joinFn S_A S_B) := fun hc => hA ((isTotalDom_G_SK_iff r S_A S_B).mp hc).1
      simp [hA, hntd]
  rw [sumFns_congr hinner, sumFns_mul_right, sumFns_atLeast_pred r x (by omega)]
  congr 1
  unfold edgeCoverCoeff sumFns
  exact (list_sum_if_eq (allBoolFns (numPairs r)) subsetWeight (fun S_B => decide (BDomA r S_B))
    x (numPairs r) (fun S_B _ => subsetWeight_le S_B)).symm

theorem G_SK_root_neg (r : Nat) (hr : 2 ≤ r) :
    polyEvalInt (totalDomCoeff (G_SK r)) (r + numPairs r) (-(r : Int)) = 0 := by
  let m := numPairs r
  let q := edgeCoverCoeff r
  let p : Nat → Nat := fun k => shiftMulCoeff (r - 1) r q k + shiftMulCoeff r 1 q k
  have hpolyNat : ∀ x : Nat, polyEval (totalDomCoeff (G_SK r)) (r + m) x = polyEval p (r + m) x := by
    intro x
    rw [polyEval_G_SK r x hr]
    show (r * x ^ (r - 1) + x ^ r) * polyEval q m x =
         polyEval (fun k => shiftMulCoeff (r - 1) r q k + shiftMulCoeff r 1 q k) (r + m) x
    rw [polyEval_add_fn]
    have hrm : r + m = ((r - 1) + m) + 1 := by omega
    have h1 : polyEval (shiftMulCoeff (r - 1) r q) (r + m) x = r * x ^ (r - 1) * polyEval q m x := by
      rw [hrm, polyEval, polyEval_shiftMulCoeff]
      have htop : shiftMulCoeff (r - 1) r q ((r - 1) + m + 1) = 0 := by
        simp only [shiftMulCoeff]
        have hle : r - 1 ≤ (r - 1) + m + 1 := by omega
        have hsub : (r - 1) + m + 1 - (r - 1) = m + 1 := by omega
        simp only [hle, ↓reduceIte, hsub, q, edgeCoverCoeff_eq_zero_of_gt r (m + 1) (by omega), Nat.mul_zero]
      rw [htop, Nat.zero_mul, Nat.add_zero]
    have h2 : polyEval (shiftMulCoeff r 1 q) (r + m) x = x ^ r * polyEval q m x := by
      rw [polyEval_shiftMulCoeff, Nat.one_mul]
    rw [h1, h2, Nat.add_mul]
  let B := 2 ^ (r + m) + (r + 1) * 2 ^ m + 1
  have hfB : ∀ k ≤ r + m, totalDomCoeff (G_SK r) k < B := by
    intro k _
    have hle : totalDomCoeff (G_SK r) k ≤ 2 ^ (r + m) := totalDomCoeff_le_pow (G_SK r) k
    dsimp only [B]
    omega
  have hpB : ∀ k ≤ r + m, p k < B := by
    intro k _
    have hq1 : shiftMulCoeff (r - 1) r q k ≤ r * 2 ^ m := by
      unfold shiftMulCoeff
      split
      · exact Nat.mul_le_mul_left r (edgeCoverCoeff_le_pow r _)
      · exact Nat.zero_le _
    have hq2 : shiftMulCoeff r 1 q k ≤ 2 ^ m := by
      unfold shiftMulCoeff
      split
      · rw [Nat.one_mul]; exact edgeCoverCoeff_le_pow r _
      · exact Nat.zero_le _
    have hmul : (r + 1) * 2 ^ m = r * 2 ^ m + 2 ^ m := by rw [Nat.add_mul, Nat.one_mul]
    have hsum : shiftMulCoeff (r - 1) r q k + shiftMulCoeff r 1 q k ≤ (r + 1) * 2 ^ m := by
      rw [hmul]; exact Nat.add_le_add hq1 hq2
    calc p k
        = shiftMulCoeff (r - 1) r q k + shiftMulCoeff r 1 q k := rfl
      _ ≤ (r + 1) * 2 ^ m := hsum
      _ ≤ 2 ^ (r + m) + (r + 1) * 2 ^ m := Nat.le_add_left _ _
      _ < B := Nat.lt_succ_self _
  have hcoeff := coeff_eq_of_polyEval_eq hpolyNat hfB hpB
  rw [polyEvalInt_congr (r + m) (-(r : Int)) hcoeff]
  dsimp only [p]
  rw [polyEvalInt_add_fn]
  have hrm : r + m = ((r - 1) + m) + 1 := by omega
  have h1 : polyEvalInt (shiftMulCoeff (r - 1) r q) (r + m) (-(r : Int)) =
      (r : Int) * (-(r : Int)) ^ (r - 1) * polyEvalInt q m (-(r : Int)) := by
    rw [hrm, polyEvalInt, polyEvalInt_shiftMulCoeff]
    have htop : shiftMulCoeff (r - 1) r q ((r - 1) + m + 1) = 0 := by
      simp only [shiftMulCoeff]
      have hle : r - 1 ≤ (r - 1) + m + 1 := by omega
      have hsub : (r - 1) + m + 1 - (r - 1) = m + 1 := by omega
      simp only [hle, ↓reduceIte, hsub, q, edgeCoverCoeff_eq_zero_of_gt r (m + 1) (by omega), Nat.mul_zero]
    rw [htop]
    simp
  have h2 : polyEvalInt (shiftMulCoeff r 1 q) (r + m) (-(r : Int)) =
      (-(r : Int)) ^ r * polyEvalInt q m (-(r : Int)) := by
    rw [polyEvalInt_shiftMulCoeff]
    simp
  rw [h1, h2, ← Int.add_mul]
  have hzero : (r : Int) * (-(r : Int)) ^ (r - 1) + (-(r : Int)) ^ r = 0 := by
    have hr1 : (r - 1) + 1 = r := by omega
    have hpow : (-(r : Int)) ^ r = (-(r : Int)) ^ (r - 1) * (-(r : Int)) := by
      calc (-(r : Int)) ^ r
          = (-(r : Int)) ^ ((r - 1) + 1) := congrArg (fun k => (-(r : Int)) ^ k) hr1.symm
        _ = (-(r : Int)) ^ (r - 1) * (-(r : Int)) := Int.pow_succ _ _
    rw [hpow, Int.mul_comm (r : Int) ((-(r : Int)) ^ (r - 1)), ← Int.mul_add]
    have hcancel : (r : Int) + -(r : Int) = 0 := by omega
    rw [hcancel, Int.mul_zero]
  rw [hzero, Int.zero_mul]

/-- **MAIN THEOREM 3 (Infinite Family of Connected Bipartite Integer Roots):**
    For EVERY integer `r ≥ 2`, `-r` is an integer root of the total domination polynomial
    of the connected simple bipartite graph `S(K_r)` on `r + r(r-1)/2` vertices. -/
theorem every_neg_int_le_neg2_is_totalDom_root (r : Nat) (hr : 2 ≤ r) :
    ∃ (n : Nat) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.adj),
      IsConnected G ∧ IsBipartite G ∧ NoIsolated G ∧
      polyEvalInt (totalDomCoeff G) n (-(r : Int)) = 0 :=
  ⟨r + numPairs r, G_SK r, instDecidableG_SK r,
   G_SK_connected r hr, G_SK_bipartite r, G_SK_noIsolated r hr, G_SK_root_neg r hr⟩

/-- **MAIN THEOREM 4 (Disproof of Alikhani & Jafari 2016/2020 Conjecture 3.10):**
    Witnessed explicitly by the 10-vertex connected bipartite graph `S(K_4)` with root `-4`. -/
theorem not_AlikhaniJafariConjecture3_10 : ¬ AlikhaniJafariConjecture3_10 := by
  intro hconj
  have hroot := G_SK_root_neg 4 (by omega)
  have hmem := @hconj (4 + numPairs 4) (G_SK 4) (instDecidableG_SK 4)
    (G_SK_noIsolated 4 (by omega)) (-4 : Int) hroot
  omega

/-! ### Exact Characterization of All Integer Roots: Precisely `{r : Int | r ≤ 0}` -/

def p4Adj (u v : Fin 4) : Bool :=
  (u.val + 1 == v.val) || (v.val + 1 == u.val)

def G_P4 : SimpleGraph (Fin 4) where
  adj u v := p4Adj u v = true
  symm {u v} h := by
    unfold p4Adj at h ⊢
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · exact Bool.or_eq_true_iff.mpr (Or.inr h1)
    · exact Bool.or_eq_true_iff.mpr (Or.inl h2)
  loopless v := by unfold p4Adj; simp

instance instDecidableG_P4 : DecidableRel G_P4.adj :=
  fun u v => inferInstanceAs (Decidable (p4Adj u v = true))

theorem G_P4_adj_of_diff (a b : Fin 4) (h : a.val + 1 = b.val ∨ b.val + 1 = a.val) :
    G_P4.adj a b := by
  change p4Adj a b = true
  unfold p4Adj
  rcases h with h1 | h2
  · simp [h1]
  · simp [h2]

theorem G_P4_noIsolated : NoIsolated G_P4 := by
  intro v
  match v with
  | ⟨0, _⟩ => exact ⟨⟨1, by decide⟩, G_P4_adj_of_diff _ _ (Or.inl rfl)⟩
  | ⟨1, _⟩ => exact ⟨⟨0, by decide⟩, G_P4_adj_of_diff _ _ (Or.inr rfl)⟩
  | ⟨2, _⟩ => exact ⟨⟨1, by decide⟩, G_P4_adj_of_diff _ _ (Or.inr rfl)⟩
  | ⟨3, _⟩ => exact ⟨⟨2, by decide⟩, G_P4_adj_of_diff _ _ (Or.inr rfl)⟩

theorem G_P4_bipartite : IsBipartite G_P4 := by
  refine ⟨fun v => decide (v.val % 2 = 0), fun u v h => ?_⟩
  change p4Adj u v = true at h
  unfold p4Adj at h
  match u, v with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
    simp at h ⊢

theorem G_P4_connected : IsConnected G_P4 := by
  let v0 : Fin 4 := ⟨0, by decide⟩
  let v1 : Fin 4 := ⟨1, by decide⟩
  let v2 : Fin 4 := ⟨2, by decide⟩
  have h10 : G_P4.adj v1 v0 := G_P4_adj_of_diff v1 v0 (Or.inr rfl)
  have h21 : G_P4.adj v2 v1 := G_P4_adj_of_diff v2 v1 (Or.inr rfl)
  have hreach : ∀ v : Fin 4, Reachable G_P4 v v0 := by
    intro v
    match v with
    | ⟨0, _⟩ => exact Reachable.refl _
    | ⟨1, _⟩ => exact Reachable.step h10 (Reachable.refl _)
    | ⟨2, _⟩ => exact Reachable.step h21 (Reachable.step h10 (Reachable.refl _))
    | ⟨3, _⟩ =>
      have h32 : G_P4.adj ⟨3, by decide⟩ v2 := G_P4_adj_of_diff _ v2 (Or.inr rfl)
      exact Reachable.step h32 (Reachable.step h21 (Reachable.step h10 (Reachable.refl _)))
  exact fun u v => (hreach u).trans (hreach v).symm

theorem G_P4_root_neg1 : polyEvalInt (totalDomCoeff G_P4) 4 (-1) = 0 := by decide
theorem G_P4_root_zero : polyEvalInt (totalDomCoeff G_P4) 4 0 = 0 := by decide

theorem polyEvalInt_nonneg_of_pos (c : Nat → Nat) (n : Nat) (r : Int) (hr : 0 < r) :
    0 ≤ polyEvalInt c n r := by
  induction n with
  | zero => simp [polyEvalInt]
  | succ n ih =>
    simp only [polyEvalInt]
    have hpow : ∀ k : Nat, 0 < r ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk => rw [Int.pow_succ]; exact Int.mul_pos ihk hr
    have hterm : 0 ≤ (c (n + 1) : Int) * r ^ (n + 1) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt (hpow (n + 1)))
    omega

theorem totalDomCoeff_full_pos {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj]
    (hnoiso : NoIsolated G) : 0 < totalDomCoeff G n := by
  unfold totalDomCoeff
  apply List.countP_pos_iff.mpr
  refine ⟨fun _ => true, mem_allBoolFns _, ?_⟩
  have hw : subsetWeight (fun _ : Fin n => true) = n := subsetWeight_allTrue n
  have htd : IsTotalDom G (fun _ => true) := fun v => by
    rcases hnoiso v with ⟨u, hadj⟩
    exact ⟨u, hadj, rfl⟩
  simp [hw, htd]

theorem no_pos_int_totalDom_root {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.adj]
    (hnoiso : NoIsolated G) (r : Int) (hr : 0 < r) :
    polyEvalInt (totalDomCoeff G) n r ≠ 0 := by
  have hpow : ∀ k : Nat, 0 < r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk => rw [Int.pow_succ]; exact Int.mul_pos ihk hr
  have hpos : 0 < polyEvalInt (totalDomCoeff G) n r := by
    cases n with
    | zero =>
      simp only [polyEvalInt]
      have hc := totalDomCoeff_full_pos G hnoiso
      omega
    | succ m =>
      simp only [polyEvalInt]
      have hge := polyEvalInt_nonneg_of_pos (totalDomCoeff G) m r hr
      have hc : (0 : Int) < (totalDomCoeff G (m + 1) : Int) := by
        have h := totalDomCoeff_full_pos G hnoiso
        omega
      have hterm : 0 < (totalDomCoeff G (m + 1) : Int) * r ^ (m + 1) :=
        Int.mul_pos hc (hpow (m + 1))
      omega
  omega

/-- **MAIN THEOREM 5 (Complete Integer-Root Characterization):**
    An integer `r : Int` is a root of `D_t(G, x)` for some finite simple connected
    bipartite graph `G` without isolated vertices IF AND ONLY IF `r ≤ 0`. -/
theorem integer_root_totalDom_iff (r : Int) :
    (∃ (n : Nat) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.adj),
      IsConnected G ∧ IsBipartite G ∧ NoIsolated G ∧
      polyEvalInt (totalDomCoeff G) n r = 0) ↔ r ≤ 0 := by
  constructor
  · rintro ⟨n, G, hdec, _, _, hnoiso, hroot⟩
    apply Decidable.byContradiction
    intro hnot
    exact no_pos_int_totalDom_root G hnoiso r (by omega) hroot
  · intro hle
    by_cases h0 : r = 0
    · subst h0
      exact ⟨4, G_P4, instDecidableG_P4, G_P4_connected, G_P4_bipartite, G_P4_noIsolated, G_P4_root_zero⟩
    · by_cases h1 : r = -1
      · subst h1
        exact ⟨4, G_P4, instDecidableG_P4, G_P4_connected, G_P4_bipartite, G_P4_noIsolated, G_P4_root_neg1⟩
      · have hk : 2 ≤ r.natAbs := by omega
        have hr_eq : -(r.natAbs : Int) = r := by omega
        rw [← hr_eq]
        exact every_neg_int_le_neg2_is_totalDom_root r.natAbs hk

#print axioms every_neg_int_le_neg2_is_totalDom_root
#print axioms not_AlikhaniJafariConjecture3_10
#print axioms integer_root_totalDom_iff

end TotalDomDisproof
