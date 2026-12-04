module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import Mathlib.Analysis.Real.Sqrt

/-!
# Shearer's Two-Step Random Cut for Triangle-Free Graphs

This module formalizes Shearer's (1992) randomized two-step maximum-cut lower bound for finite
triangle-free simple graphs, in both edge-weighted and unweighted forms:

1. **Shearer excess and central binomial lower bound**: `SimpleGraph.shearerExcess` and
   `SimpleGraph.inv_two_mul_sqrt_le_shearerExcess` proving
   `1 / (2 * Real.sqrt (2 * d)) ≤ shearerExcess d` for `d ≥ 1` via
   `SimpleGraph.four_pow_two_mul_le_mul_choose_sq` (`4 ^ (2 * r) ≤ 4 * r * (C(2r, r)) ^ 2`).
2. **Two-step randomized cut**: `SimpleGraph.edgeShearerFactor`, `SimpleGraph.shearerIsGood`,
   `SimpleGraph.shearerCut`, and the exact uniform-expectation identity
   `SimpleGraph.sum_shearerCut_indicator_eq`.
3. **Weighted and unweighted maximum-cut bounds** (`exists_isBipartition_weighted_cut_ge_*` and
   `maxCutSize_ge_*`), plus weighted bridge lemmas (`between_edgeFinset_eq_filter`,
   `sum_interedges_eq_sum_between_edgeFinset`).
4. **Sharpness witnesses**: `SimpleGraph.cycleGraph_five_shearer_witness` (triangle-free `5`-cycle
   with `Δ = 2`, `maxCutSize = 4 > 25 / 8`) and `SimpleGraph.completeGraph_nine_shearer_sharpness`
   (`K₉` with `Δ = 8`, `36` edges, `maxCutSize ≤ 20 < 81 / 4`), showing `CliqueFree 3` is essential.

## Main declarations

- `SimpleGraph.shearerExcess`, `SimpleGraph.four_pow_two_mul_le_mul_choose_sq`,
  `SimpleGraph.inv_two_mul_sqrt_le_shearerExcess`.
- `SimpleGraph.edgeShearerFactor`, `SimpleGraph.shearerIsGood`, `SimpleGraph.shearerCut`,
  `SimpleGraph.sum_shearerCut_indicator_eq`.
- `SimpleGraph.between_edgeFinset_eq_filter`,
  `SimpleGraph.sum_interedges_eq_sum_between_edgeFinset`.
- `SimpleGraph.exists_isBipartition_weighted_cut_ge_edgeShearerFactor`,
  `SimpleGraph.exists_isBipartition_weighted_cut_ge_inv_sqrt_degree`,
  `SimpleGraph.exists_isBipartition_weighted_cut_ge_of_maxDegree_le`.
- `SimpleGraph.maxCutSize_ge_sum_edgeShearerFactor`,
  `SimpleGraph.maxCutSize_ge_sum_inv_sqrt_degree`,
  `SimpleGraph.maxCutSize_ge_of_cliqueFree_three_of_maxDegree_le`.
- `SimpleGraph.cycleGraph_five_shearer_witness`, `SimpleGraph.completeGraph_nine_shearer_sharpness`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Shearer Excess and Central Binomial Lower Bound -/

section ShearerExcess

/-- The per-endpoint Shearer excess `Nat.choose (2 * (d / 2)) (d / 2) / 2 ^ (2 * (d / 2) + 1)`
for positive degree `d`, and `0` for `d = 0`. -/
noncomputable def shearerExcess (d : ℕ) : ℝ :=
  if d = 0 then 0
  else (Nat.choose (2 * (d / 2)) (d / 2) : ℝ) / (2 : ℝ) ^ (2 * (d / 2) + 1)

theorem shearerExcess_def (d : ℕ) : shearerExcess d = if d = 0 then 0
    else (Nat.choose (2 * (d / 2)) (d / 2) : ℝ) / (2 : ℝ) ^ (2 * (d / 2) + 1) := rfl

@[simp, grind =]
theorem shearerExcess_zero : shearerExcess 0 = 0 := by simp [shearerExcess_def]

/-- Evaluation of `SimpleGraph.shearerExcess` at any positive degree `d`. -/
theorem shearerExcess_of_pos {d : ℕ} (hd : 0 < d) : shearerExcess d =
    (Nat.choose (2 * (d / 2)) (d / 2) : ℝ) / (2 : ℝ) ^ (2 * (d / 2) + 1) := by
  simp [shearerExcess_def, hd.ne']

/-- Value of `SimpleGraph.shearerExcess` at degree `1`. -/
theorem shearerExcess_one : shearerExcess 1 = 1 / 2 := by
  rw [shearerExcess_of_pos (by omega)]; norm_num

/-- `SimpleGraph.shearerExcess d` is always nonnegative. -/
theorem shearerExcess_nonneg (d : ℕ) : 0 ≤ shearerExcess d := by
  by_cases hd : d = 0
  · subst hd; simp
  · rw [shearerExcess_of_pos (Nat.pos_of_ne_zero hd)]; positivity

private lemma choose_two_mul_step (r : ℕ) :
    (r + 1) * Nat.choose (2 * r + 2) (r + 1) = 2 * (2 * r + 1) * Nat.choose (2 * r) r := by
  have h1 := Nat.add_one_mul_choose_eq (2 * r + 1) r
  have h2 : Nat.choose (2 * r + 1) r = Nat.choose (2 * r + 1) (r + 1) := by
    rw [show 2 * r + 1 = r + (r + 1) by omega, Nat.choose_symm_add]
  have h3 := Nat.add_one_mul_choose_eq (2 * r) r; nlinarith

private lemma nat_four_pow_two_mul_le_choose_sq :
    ∀ r : ℕ, 1 ≤ r → 4 ^ (2 * r) ≤ 4 * r * (Nat.choose (2 * r) r) ^ 2
  | 0, hr => by omega
  | 1, _ => by norm_num [Nat.choose]
  | r + 2, _ => by
    have ih := nat_four_pow_two_mul_le_choose_sq (r + 1) (by omega)
    set k : ℕ := r + 1
    have hstep := choose_two_mul_step k
    have hpow : 4 ^ (2 * (k + 1)) = 16 * 4 ^ (2 * k) := by
      rw [mul_add, mul_one, pow_add]; norm_num; ring
    have hpoly : 4 * k * (k + 1) ≤ (2 * k + 1) ^ 2 := by nlinarith
    have hmul : 4 ^ (2 * (k + 1)) * (k + 1) ^ 2 ≤
        (4 * (k + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2) * (k + 1) ^ 2 := by
      calc 4 ^ (2 * (k + 1)) * (k + 1) ^ 2
          = 16 * (k + 1) ^ 2 * 4 ^ (2 * k) := by rw [hpow]; ring
        _ ≤ 16 * (k + 1) ^ 2 * (4 * k * (Nat.choose (2 * k) k) ^ 2) := Nat.mul_le_mul_left _ ih
        _ = 16 * (k + 1) * (4 * k * (k + 1)) * (Nat.choose (2 * k) k) ^ 2 := by ring
        _ ≤ 16 * (k + 1) * (2 * k + 1) ^ 2 * (Nat.choose (2 * k) k) ^ 2 := by gcongr
        _ = 4 * (k + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1)) ^ 2 := by
            rw [hstep]; ring
        _ = (4 * (k + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2) * (k + 1) ^ 2 := by
            rw [show 2 * k + 2 = 2 * (k + 1) by ring]; ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- **Central binomial lower bound**: for every integer `r ≥ 1`,
`(4 : ℝ) ^ (2 * r) ≤ (4 * r : ℝ) * (Nat.choose (2 * r) r : ℝ) ^ 2`. -/
theorem four_pow_two_mul_le_mul_choose_sq {r : ℕ} (hr : 1 ≤ r) :
    (4 : ℝ) ^ (2 * r) ≤ (4 * r : ℝ) * (Nat.choose (2 * r) r : ℝ) ^ 2 := by
  exact_mod_cast nat_four_pow_two_mul_le_choose_sq r hr

/-- **Shearer excess square-root lower bound**: for every positive degree `d ≥ 1`,
`1 / (2 * Real.sqrt (2 * d)) ≤ shearerExcess d`. -/
theorem inv_two_mul_sqrt_le_shearerExcess {d : ℕ} (hd : 1 ≤ d) :
    1 / (2 * Real.sqrt (2 * (d : ℝ))) ≤ shearerExcess d := by
  by_cases hd1 : d = 1
  · subst hd1; rw [shearerExcess_one, one_div_le_one_div (by positivity) (by norm_num)]
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * ((1 : ℕ) : ℝ)) := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  · set r : ℕ := d / 2
    have hcb := four_pow_two_mul_le_mul_choose_sq (show 1 ≤ r by omega)
    have hsq_le : ((2 : ℝ) ^ (2 * r)) ^ 2 ≤
        ((Nat.choose (2 * r) r : ℝ) * Real.sqrt (2 * (d : ℝ))) ^ 2 := by
      have h4eq : ((2 : ℝ) ^ (2 * r)) ^ 2 = (4 : ℝ) ^ (2 * r) := by
        rw [← pow_mul, mul_comm (2 * r) 2, pow_mul]; norm_num
      have h2r_real : (2 * r : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 * r ≤ d)
      rw [h4eq, mul_pow, Real.sq_sqrt (by positivity)]
      calc (4 : ℝ) ^ (2 * r) ≤ (4 * r : ℝ) * (Nat.choose (2 * r) r : ℝ) ^ 2 := hcb
        _ ≤ (2 * (d : ℝ)) * (Nat.choose (2 * r) r : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (Nat.choose (2 * r) r : ℝ) ^ 2 * (2 * (d : ℝ)) := by ring
    have hmain : (2 : ℝ) ^ (2 * r) ≤ (Nat.choose (2 * r) r : ℝ) * Real.sqrt (2 * (d : ℝ)) := by
      nlinarith [sq_nonneg ((Nat.choose (2 * r) r : ℝ) * Real.sqrt (2 * (d : ℝ)) -
        (2 : ℝ) ^ (2 * r)), show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * r) by positivity,
        show (0 : ℝ) ≤ (Nat.choose (2 * r) r : ℝ) * Real.sqrt (2 * (d : ℝ)) by positivity]
    rw [shearerExcess_of_pos (by omega), pow_succ' 2 (2 * r),
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

end ShearerExcess

/-! ### 2. Shearer Two-Step Random Cut and Edge Factor -/

section ShearerCutDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The symmetric edgewise Shearer cut factor
`1 / 2 + (shearerExcess (G.degree u) + shearerExcess (G.degree v)) / 4` on `e = s(u, v)`. -/
noncomputable def edgeShearerFactor (e : Sym2 V) : ℝ :=
  Sym2.lift
    ⟨fun u v ↦ 1 / 2 + (shearerExcess (G.degree u) + shearerExcess (G.degree v)) / 4,
      fun u v ↦ by ring⟩ e

theorem edgeShearerFactor_def (e : Sym2 V) :
    G.edgeShearerFactor e = Sym2.lift ⟨fun u v ↦ 1 / 2 +
      (shearerExcess (G.degree u) + shearerExcess (G.degree v)) / 4, fun u v ↦ by ring⟩ e := rfl

@[simp, grind =]
theorem edgeShearerFactor_mk (u v : V) :
    G.edgeShearerFactor s(u, v) =
      1 / 2 + (shearerExcess (G.degree u) + shearerExcess (G.degree v)) / 4 := rfl

/-- A vertex `x` is *good* under step-1 coloring `c₁` and tie-breaker `tie` if strictly more than
half its neighbors have the opposite color in `c₁`, or exactly half do and `tie x = true`. -/
def shearerIsGood (c₁ tie : V → Bool) (x : V) : Bool :=
  let cutDeg := ((G.neighborFinset x).filter fun y ↦ c₁ y != c₁ x).card
  decide (G.degree x < 2 * cutDeg) || (decide (2 * cutDeg = G.degree x) && tie x)

theorem shearerIsGood_def (c₁ tie : V → Bool) (x : V) :
    G.shearerIsGood c₁ tie x = let cutDeg := ((G.neighborFinset x).filter fun y ↦ c₁ y != c₁ x).card
      decide (G.degree x < 2 * cutDeg) || (decide (2 * cutDeg = G.degree x) && tie x) := rfl

@[simp, grind =]
theorem shearerIsGood_eq_true_iff (c₁ tie : V → Bool) (x : V) :
    G.shearerIsGood c₁ tie x = true ↔
      G.degree x < 2 * ((G.neighborFinset x).filter fun y ↦ c₁ y != c₁ x).card ∨
        (2 * ((G.neighborFinset x).filter fun y ↦ c₁ y != c₁ x).card = G.degree x ∧
          tie x = true) := by simp [shearerIsGood_def, Bool.or_eq_true, Bool.and_eq_true]

/-- Shearer's two-step random cut on sample `ω = (c₁, tie, c₂)`: good vertices keep their step-1
color `c₁ x`, while bad vertices are reassigned using the independent step-2 coloring `c₂ x`. -/
def shearerCut (ω : (V → Bool) × (V → Bool) × (V → Bool)) (x : V) : Bool :=
  if G.shearerIsGood ω.1 ω.2.1 x then ω.1 x else ω.2.2 x

theorem shearerCut_def (ω : (V → Bool) × (V → Bool) × (V → Bool)) (x : V) :
    G.shearerCut ω x = if G.shearerIsGood ω.1 ω.2.1 x then ω.1 x else ω.2.2 x := rfl

@[simp, grind =]
theorem shearerCut_apply (c₁ tie c₂ : V → Bool) (x : V) :
    G.shearerCut (c₁, tie, c₂) x = if G.shearerIsGood c₁ tie x then c₁ x else c₂ x := rfl

end ShearerCutDefs

/-! ### 3. Exact Edge-Cut Probability Under `SimpleGraph.shearerCut` -/

section ExactCutProbability

private def splitPairEquiv {V : Type*} [DecidableEq V] (u v : V) (huv : u ≠ v) :
    (V → Bool) ≃ Bool × Bool × ({x : V // x ≠ u ∧ x ≠ v} → Bool) where
  toFun f := (f u, f v, fun x ↦ f x.1)
  invFun p x := if hx : x = u then p.1 else if hy : x = v then p.2.1 else p.2.2 ⟨x, hx, hy⟩
  left_inv f := by
    funext x; by_cases hxu : x = u
    · subst hxu; simp
    · by_cases hxv : x = v <;> simp [hxu, hxv, huv.symm]
  right_inv p := by
    rcases p with ⟨a, b, r⟩
    refine Prod.ext (by simp) (Prod.ext (by simp [huv.symm]) ?_)
    funext ⟨x, hxu, hxv⟩; simp [hxu, hxv]

private lemma card_fun_bool_eq_four_mul {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    (Fintype.card (V → Bool) : ℝ) =
      4 * (Fintype.card ({x : V // x ≠ u ∧ x ≠ v} → Bool) : ℝ) := by
  have h := Fintype.card_congr (splitPairEquiv u v huv)
  simp only [Fintype.card_prod, Fintype.card_bool] at h
  exact_mod_cast (by omega : Fintype.card (V → Bool) =
    4 * Fintype.card ({x : V // x ≠ u ∧ x ≠ v} → Bool))

private lemma sum_splitPair {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (F : Bool → Bool → ℝ) :
    ∑ f : V → Bool, F (f u) (f v) =
      (Fintype.card ({x : V // x ≠ u ∧ x ≠ v} → Bool) : ℝ) * ∑ a : Bool, ∑ b : Bool, F a b := by
  have heq : ∑ f : V → Bool, F (f u) (f v) =
      ∑ p : Bool × Bool × ({x : V // x ≠ u ∧ x ≠ v} → Bool), F p.1 p.2.1 :=
    Fintype.sum_equiv (splitPairEquiv u v huv) _ _ fun _ ↦ rfl
  rw [heq]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]

private noncomputable def goodProb (d k : ℕ) : ℝ :=
  if d < 2 * k then 1 else if 2 * k = d then 1 / 2 else 0

private lemma goodProb_bool_sum (d k : ℕ) :
    (if d < 2 * k ∨ (2 * k = d ∧ true = true) then (1 : ℝ) else 0) +
        (if d < 2 * k ∨ (2 * k = d ∧ false = true) then (1 : ℝ) else 0) =
      2 * goodProb d k := by
  by_cases h1 : d < 2 * k <;> by_cases h2 : 2 * k = d <;> simp [goodProb, h1, h2]; norm_num

private lemma goodProb_add_compl {d k : ℕ} (hd : 1 ≤ d) :
    goodProb d (1 + k) + goodProb d (d - 1 - k) = 1 := by
  simp only [goodProb]; split_ifs <;> norm_num <;> omega

private lemma goodProb_sub_odd {r k : ℕ} :
    goodProb (2 * r + 1) (1 + k) - goodProb (2 * r + 1) k = if k = r then 1 else 0 := by
  simp only [goodProb]; split_ifs <;> norm_num <;> omega

private lemma goodProb_sub_even {r k : ℕ} (hr : 1 ≤ r) :
    goodProb (2 * r) (1 + k) - goodProb (2 * r) k =
      (if k = r - 1 then (1 / 2 : ℝ) else 0) + (if k = r then (1 / 2 : ℝ) else 0) := by
  simp only [goodProb]; split_ifs <;> norm_num <;> omega

private def countTrue {A : Type*} [Fintype A] (f : A → Bool) : ℕ :=
  (Finset.univ.filter fun a ↦ f a = true).card

private lemma countTrue_le_card {A : Type*} [Fintype A] (f : A → Bool) :
    countTrue f ≤ Fintype.card A :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

private def boolPiNot (A : Type*) : (A → Bool) ≃ (A → Bool) where
  toFun f a := !(f a)
  invFun f a := !(f a)
  left_inv f := funext fun a ↦ Bool.not_not (f a)
  right_inv f := funext fun a ↦ Bool.not_not (f a)

private lemma countTrue_boolPiNot {A : Type*} [Fintype A] (f : A → Bool) :
    countTrue (boolPiNot A f) = Fintype.card A - countTrue f := by
  classical
  unfold countTrue boolPiNot
  simp only [Equiv.coe_fn_mk, Bool.not_eq_true']
  have hdisj : Disjoint (Finset.univ.filter fun a ↦ f a = false)
      (Finset.univ.filter fun a ↦ f a = true) := by
    rw [Finset.disjoint_filter]; intro a _ h1 h2; simp [h1] at h2
  have hunion : (Finset.univ.filter fun a ↦ f a = false) ∪
      (Finset.univ.filter fun a ↦ f a = true) = Finset.univ := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases f a <;> simp
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ] at hcard
  omega

private lemma sum_ite_countTrue_eq {A : Type*} [Fintype A] [DecidableEq A] (k : ℕ) :
    ∑ f : A → Bool, (if countTrue f = k then (1 : ℝ) else 0) =
      (Nat.choose (Fintype.card A) k : ℝ) := by
  have hbij : (Finset.univ.filter fun f : A → Bool ↦ countTrue f = k).card =
      Nat.choose (Fintype.card A) k := by
    rw [← Finset.card_univ (α := A), ← Finset.card_powersetCard]
    refine Finset.card_bij (fun f _ ↦ Finset.univ.filter fun a ↦ f a = true) ?_ ?_ ?_
    · intro f hf
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
    · intro f _ g _ hfg; funext a
      have ha := Finset.ext_iff.mp hfg a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      cases hfa : f a <;> cases hga : g a <;> simp_all
    · intro s hs; rw [Finset.mem_powersetCard] at hs
      refine ⟨fun a ↦ decide (a ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hfilt : (Finset.univ.filter fun a ↦ decide (a ∈ s) = true) = s := by ext a; simp
        exact (congrArg Finset.card hfilt).trans hs.2
      · ext a; simp
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hbij

private lemma sum_goodProb_add {A : Type*} [Fintype A] [DecidableEq A] {d : ℕ}
    (hd : Fintype.card A + 1 = d) :
    ∑ f : A → Bool, (goodProb d (1 + countTrue f) + goodProb d (countTrue f)) =
      (Fintype.card (A → Bool) : ℝ) := by
  have hflip : ∑ f : A → Bool, goodProb d (countTrue f) =
      ∑ f : A → Bool, goodProb d (d - 1 - countTrue f) :=
    (Fintype.sum_equiv (boolPiNot A) _ _ fun f ↦ by
      rw [countTrue_boolPiNot, show Fintype.card A = d - 1 by omega]).symm
  rw [Finset.sum_add_distrib, hflip, ← Finset.sum_add_distrib]
  simp [goodProb_add_compl (by omega : 1 ≤ d)]

private lemma sum_goodProb_sub {A : Type*} [Fintype A] [DecidableEq A] {d : ℕ}
    (hd : Fintype.card A + 1 = d) :
    ∑ f : A → Bool, (goodProb d (1 + countTrue f) - goodProb d (countTrue f)) =
      2 * (Fintype.card (A → Bool) : ℝ) * shearerExcess d := by
  have h2_mul : 2 * (Fintype.card (A → Bool) : ℝ) = (2 : ℝ) ^ d := by
    rw [show (Fintype.card (A → Bool) : ℝ) = (2 : ℝ) ^ (Fintype.card A) by
      rw [Fintype.card_fun, Fintype.card_bool]; push_cast; rfl, ← hd, pow_succ']
  rw [h2_mul, shearerExcess_of_pos (by omega)]
  set r : ℕ := d / 2
  rcases Nat.even_or_odd d with ⟨r', hr'⟩ | ⟨r', hr'⟩
  · have hr1 : 1 ≤ r := by omega
    have hcardA : Fintype.card A = 2 * r - 1 := by omega
    have hsum : ∑ f : A → Bool, (goodProb d (1 + countTrue f) - goodProb d (countTrue f)) =
        ∑ f : A → Bool, ((if countTrue f = r - 1 then (1 / 2 : ℝ) else 0) +
          (if countTrue f = r then (1 / 2 : ℝ) else 0)) :=
      Finset.sum_congr rfl fun f _ ↦ by rw [show d = 2 * r by omega]; exact goodProb_sub_even hr1
    have hite : ∀ k : ℕ, ∑ f : A → Bool, (if countTrue f = k then (1 / 2 : ℝ) else 0) =
        (1 / 2 : ℝ) * (Nat.choose (2 * r - 1) k : ℝ) := fun k ↦ by
      have hc : ∀ f : A → Bool, (if countTrue f = k then (1 / 2 : ℝ) else 0) =
          (1 / 2 : ℝ) * (if countTrue f = k then 1 else 0) := fun f ↦ by split_ifs <;> ring
      simp_rw [hc, ← Finset.mul_sum, sum_ite_countTrue_eq, hcardA]
    have hpascal : (Nat.choose (2 * r - 1) (r - 1) : ℝ) + (Nat.choose (2 * r - 1) r : ℝ) =
        (Nat.choose (2 * r) r : ℝ) := by
      exact_mod_cast (by
        simpa [show 2 * r - 1 + 1 = 2 * r by omega, show r - 1 + 1 = r by omega] using
          (Nat.choose_succ_succ (2 * r - 1) (r - 1)).symm)
    rw [hsum, Finset.sum_add_distrib, hite (r - 1), hite r]
    have hpow_eq : (2 : ℝ) ^ d * ((Nat.choose (2 * r) r : ℝ) / (2 : ℝ) ^ (2 * r + 1)) =
        (1 / 2 : ℝ) * (Nat.choose (2 * r) r : ℝ) := by
      rw [show d = 2 * r by omega, pow_succ']; field_simp
    linarith
  · have hcardA : Fintype.card A = 2 * r := by omega
    have hsum : ∑ f : A → Bool, (goodProb d (1 + countTrue f) - goodProb d (countTrue f)) =
        ∑ f : A → Bool, (if countTrue f = r then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun f _ ↦ by rw [show d = 2 * r + 1 by omega]; exact goodProb_sub_odd
    rw [hsum, sum_ite_countTrue_eq, hcardA, show d = 2 * r + 1 by omega]; field_simp

private lemma neighborFinset_disjoint_of_cliqueFree_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    Disjoint ((G.neighborFinset u).erase v) ((G.neighborFinset v).erase u) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rw [Finset.mem_erase, mem_neighborFinset] at hwu hwv
  exact hcf {u, v, w} (is3Clique_iff.mpr ⟨u, v, w, huv, hwu.2, hwv.2, rfl⟩)

private def splitNeighborsInv {V : Type*} [Fintype V] [DecidableEq V] (u v : V)
    (Nu Nv : Finset V) (bu bv : Bool) (gu : Nu → Bool) (gv : Nv → Bool)
    (gr : (({u, v} ∪ Nu ∪ Nv)ᶜ : Finset V) → Bool) (x : V) : Bool :=
  if hxu : x = u then bu else if hxv : x = v then bv
  else if hxNu : x ∈ Nu then gu ⟨x, hxNu⟩ != bu
  else if hxNv : x ∈ Nv then gv ⟨x, hxNv⟩ != bv
  else gr ⟨x, by
    rw [Finset.mem_compl, Finset.mem_union, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]; tauto⟩

private def splitNeighborsEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    (V → Bool) ≃ Bool × Bool × (((G.neighborFinset u).erase v) → Bool) ×
      (((G.neighborFinset v).erase u) → Bool) ×
      ((({u, v} ∪ ((G.neighborFinset u).erase v) ∪ ((G.neighborFinset v).erase u))ᶜ :
        Finset V) → Bool) :=
  let Nu := (G.neighborFinset u).erase v
  let Nv := (G.neighborFinset v).erase u
  have hdisj : Disjoint Nu Nv := neighborFinset_disjoint_of_cliqueFree_three hcf huv
  { toFun := fun c ↦ (c u, c v, fun w ↦ c w.1 != c u, fun z ↦ c z.1 != c v, fun r ↦ c r.1)
    invFun := fun p ↦ splitNeighborsInv u v Nu Nv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    left_inv := fun c ↦ by
      funext x; dsimp only [splitNeighborsInv]
      by_cases hxu : x = u
      · subst hxu; simp
      · by_cases hxv : x = v
        · subst hxv; simp [huv.ne.symm]
        · by_cases hxNu : x ∈ Nu
          · simp only [hxu, ↓reduceDIte, hxv, hxNu]; cases c x <;> cases c u <;> rfl
          · by_cases hxNv : x ∈ Nv
            · simp only [hxu, ↓reduceDIte, hxv, hxNu, hxNv]; cases c x <;> cases c v <;> rfl
            · simp [hxu, hxv, hxNu, hxNv]
    right_inv := fun ⟨bu, bv, gu, gv, gr⟩ ↦ by
      let f := splitNeighborsInv u v Nu Nv bu bv gu gv gr
      have hfu : f u = bu := by simp [f, splitNeighborsInv]
      have hfv : f v = bv := by simp [f, splitNeighborsInv, huv.ne.symm]
      refine Prod.ext hfu (Prod.ext hfv (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · funext ⟨w, hwNu⟩
        have hwu : w ≠ u := ((G.mem_neighborFinset u w).mp (Finset.mem_of_mem_erase hwNu)).ne.symm
        have hwv : w ≠ v := (Finset.mem_erase.mp hwNu).1
        have hfw : f w = (gu ⟨w, hwNu⟩ != bu) := by
          simp [f, splitNeighborsInv, Nu, hwu, hwv, hwNu]
        have hxor : (f w != f u) = gu ⟨w, hwNu⟩ := by
          rw [hfw, hfu]; cases gu ⟨w, hwNu⟩ <;> cases bu <;> rfl
        exact hxor
      · funext ⟨z, hzNv⟩
        have hzu : z ≠ u := (Finset.mem_erase.mp hzNv).1
        have hzv : z ≠ v := ((G.mem_neighborFinset v z).mp (Finset.mem_of_mem_erase hzNv)).ne.symm
        have hfz : f z = (gv ⟨z, hzNv⟩ != bv) := by
          simp [f, splitNeighborsInv, Nu, Nv, hzu, hzv, Finset.disjoint_right.mp hdisj hzNv, hzNv]
        have hxor : (f z != f v) = gv ⟨z, hzNv⟩ := by
          rw [hfz, hfv]; cases gv ⟨z, hzNv⟩ <;> cases bv <;> rfl
        exact hxor
      · funext ⟨r, hrR⟩
        have hr_not : ¬ (r = u ∨ r = v ∨ r ∈ Nu ∨ r ∈ Nv) := fun h ↦
          (Finset.mem_compl.mp hrR) (by
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto)
        simp [splitNeighborsInv, Nu, Nv, show r ≠ u from fun h ↦ hr_not (Or.inl h),
          show r ≠ v from fun h ↦ hr_not (Or.inr (Or.inl h)),
          show r ∉ Nu from fun h ↦ hr_not (Or.inr (Or.inr (Or.inl h))),
          show r ∉ Nv from fun h ↦ hr_not (Or.inr (Or.inr (Or.inr h)))] }

private lemma card_filter_neighborFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) (c : V → Bool) :
    ((G.neighborFinset u).filter fun y ↦ c y != c u).card =
      (if c v != c u then 1 else 0) +
        countTrue (fun w : (G.neighborFinset u).erase v ↦ c w.1 != c u) := by
  have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
  have hsplit : G.neighborFinset u = insert v ((G.neighborFinset u).erase v) :=
    (Finset.insert_erase hv_mem).symm
  have hcount : countTrue (fun w : (G.neighborFinset u).erase v ↦ c w.1 != c u) =
      (((G.neighborFinset u).erase v).filter fun y ↦ c y != c u).card := by
    unfold countTrue
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨w.2, by simpa using hw.2⟩
    · intro y hy; rw [Finset.mem_filter] at hy
      exact ⟨⟨y, hy.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy.2⟩, rfl⟩
  conv_lhs => rw [hsplit, Finset.filter_insert]
  by_cases hcv : c v != c u
  · have hv_not : v ∉ ((G.neighborFinset u).erase v).filter fun y ↦ c y != c u := fun h ↦
      Finset.notMem_erase v _ (Finset.mem_filter.mp h).1
    simp only [hcv, ↓reduceIte, Finset.card_insert_of_notMem hv_not, ← hcount]; omega
  · simp only [hcv, Bool.false_eq_true, ↓reduceIte, ← hcount, zero_add]

private lemma sum_c2_step {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) (c1u c1v : Bool) (gu gv : Bool) :
    ∑ c₂ : V → Bool,
        (if (if gu then c1u else c₂ u) != (if gv then c1v else c₂ v) then (1 : ℝ) else 0) =
      (Fintype.card (V → Bool) : ℝ) *
        (1 / 2 + (if c1u != c1v then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
          (if gu then 1 else 0) * (if gv then 1 else 0)) := by
  rw [sum_splitPair huv (fun a b ↦
    if (if gu then c1u else a) != (if gv then c1v else b) then (1 : ℝ) else 0)]
  have hbool4 :
      (∑ a : Bool, ∑ b : Bool,
        (if (if gu then c1u else a) != (if gv then c1v else b) then (1 : ℝ) else 0)) =
      4 * (1 / 2 + (if c1u != c1v then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
        (if gu then 1 else 0) * (if gv then 1 else 0)) := by
    cases gu <;> cases gv <;> cases c1u <;> cases c1v <;> norm_num
  rw [hbool4, card_fun_bool_eq_four_mul huv]; ring

private lemma sum_tie_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (c₁ : V → Bool) :
    ∑ tie : V → Bool,
        (1 / 2 + (if c₁ u != c₁ v then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
          (if G.shearerIsGood c₁ tie u then 1 else 0) *
          (if G.shearerIsGood c₁ tie v then 1 else 0)) =
      (Fintype.card (V → Bool) : ℝ) *
        (1 / 2 + (if c₁ u != c₁ v then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
          goodProb (G.degree u) ((G.neighborFinset u).filter fun y ↦ c₁ y != c₁ u).card *
          goodProb (G.degree v) ((G.neighborFinset v).filter fun y ↦ c₁ y != c₁ v).card) := by
  set cu := ((G.neighborFinset u).filter fun y ↦ c₁ y != c₁ u).card
  set cv := ((G.neighborFinset v).filter fun y ↦ c₁ y != c₁ v).card
  set s : ℝ := if c₁ u != c₁ v then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  let guB : Bool → Bool := fun tu ↦
    decide (G.degree u < 2 * cu) || (decide (2 * cu = G.degree u) && tu)
  let gvB : Bool → Bool := fun tv ↦
    decide (G.degree v < 2 * cv) || (decide (2 * cv = G.degree v) && tv)
  change ∑ tie : V → Bool,
      (1 / 2 + s * (if guB (tie u) then 1 else 0) * (if gvB (tie v) then 1 else 0)) = _
  rw [sum_splitPair huv (fun a b ↦ 1 / 2 + s * (if guB a then 1 else 0) *
    (if gvB b then 1 else 0))]
  have hgu : (if guB true then (1 : ℝ) else 0) + (if guB false then 1 else 0) =
      2 * goodProb (G.degree u) cu := by
    simpa [guB, Bool.or_eq_true, Bool.and_eq_true] using goodProb_bool_sum (G.degree u) cu
  have hgv : (if gvB true then (1 : ℝ) else 0) + (if gvB false then 1 else 0) =
      2 * goodProb (G.degree v) cv := by
    simpa [gvB, Bool.or_eq_true, Bool.and_eq_true] using goodProb_bool_sum (G.degree v) cv
  have hbool : (∑ a : Bool, ∑ b : Bool,
        (1 / 2 + s * (if guB a then 1 else 0) * (if gvB b then 1 else 0))) =
      4 * (1 / 2 + s * goodProb (G.degree u) cu * goodProb (G.degree v) cv) := by
    simp only [Fintype.sum_bool]
    have hfact : (1 / 2 + s * (if guB true then 1 else 0) * (if gvB true then 1 else 0) +
          (1 / 2 + s * (if guB true then 1 else 0) * (if gvB false then 1 else 0))) +
        (1 / 2 + s * (if guB false then 1 else 0) * (if gvB true then 1 else 0) +
          (1 / 2 + s * (if guB false then 1 else 0) * (if gvB false then 1 else 0))) =
        2 + s * ((if guB true then 1 else 0) + (if guB false then 1 else 0)) *
          ((if gvB true then 1 else 0) + (if gvB false then 1 else 0)) := by ring
    rw [hfact, hgu, hgv]; ring
  rw [hbool, card_fun_bool_eq_four_mul huv]; ring

private lemma sum_prod_goodProb {Nu Nv : Type*} [Fintype Nu] [Fintype Nv]
    [DecidableEq Nu] [DecidableEq Nv] (s : ℝ) (fu : (Nu → Bool) → ℝ) (fv : (Nv → Bool) → ℝ) :
    ∑ gu : Nu → Bool, ∑ gv : Nv → Bool, (1 / 2 + s * fu gu * fv gv) =
      (1 / 2 : ℝ) * (Fintype.card (Nu → Bool) : ℝ) * (Fintype.card (Nv → Bool) : ℝ) +
        s * (∑ gu : Nu → Bool, fu gu) * (∑ gv : Nv → Bool, fv gv) := by
  have hf : ∀ gu : Nu → Bool, (∑ gv : Nv → Bool, (1 / 2 + s * fu gu * fv gv)) =
      (1 / 2 : ℝ) * (Fintype.card (Nv → Bool) : ℝ) + (s * fu gu) * (∑ gv : Nv → Bool, fv gv) :=
    fun gu ↦ by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_assoc, ← Finset.mul_sum]; ring
  simp_rw [hf, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum]; ring

private lemma sum_neighborPair_step {Nu Nv : Type*} [Fintype Nu] [Fintype Nv]
    [DecidableEq Nu] [DecidableEq Nv] {du dv : ℕ}
    (hdu : Fintype.card Nu + 1 = du) (hdv : Fintype.card Nv + 1 = dv) :
    ∑ bu : Bool, ∑ bv : Bool, ∑ gu : Nu → Bool, ∑ gv : Nv → Bool,
        (1 / 2 + (if bu != bv then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
          goodProb du ((if bv != bu then 1 else 0) + countTrue gu) *
          goodProb dv ((if bu != bv then 1 else 0) + countTrue gv)) =
      4 * (Fintype.card (Nu → Bool) : ℝ) * (Fintype.card (Nv → Bool) : ℝ) *
        (1 / 2 + (shearerExcess du + shearerExcess dv) / 4) := by
  set Au : ℝ := (Fintype.card (Nu → Bool) : ℝ); set Av : ℝ := (Fintype.card (Nv → Bool) : ℝ)
  set Spu : ℝ := ∑ gu : Nu → Bool, goodProb du (1 + countTrue gu)
  set Smu : ℝ := ∑ gu : Nu → Bool, goodProb du (countTrue gu)
  set Spv : ℝ := ∑ gv : Nv → Bool, goodProb dv (1 + countTrue gv)
  set Smv : ℝ := ∑ gv : Nv → Bool, goodProb dv (countTrue gv)
  have hu_add : Spu + Smu = Au := by rw [← Finset.sum_add_distrib]; exact sum_goodProb_add hdu
  have hv_add : Spv + Smv = Av := by rw [← Finset.sum_add_distrib]; exact sum_goodProb_add hdv
  have hu_sub : Spu - Smu = 2 * Au * shearerExcess du := by
    rw [← Finset.sum_sub_distrib]; exact sum_goodProb_sub hdu
  have hv_sub : Spv - Smv = 2 * Av * shearerExcess dv := by
    rw [← Finset.sum_sub_distrib]; exact sum_goodProb_sub hdv
  have hpair : ∀ bu bv : Bool,
      (∑ gu : Nu → Bool, ∑ gv : Nv → Bool,
        (1 / 2 + (if bu != bv then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
          goodProb du ((if bv != bu then 1 else 0) + countTrue gu) *
          goodProb dv ((if bu != bv then 1 else 0) + countTrue gv))) =
      if bu != bv then (1 / 2 : ℝ) * Au * Av + (1 / 2 : ℝ) * Spu * Spv
      else (1 / 2 : ℝ) * Au * Av - (1 / 2 : ℝ) * Smu * Smv := by
    intro bu bv; by_cases hne : (bu != bv) = true
    · have hne' : (bv != bu) = true := by cases bu <;> cases bv <;> simp_all
      simp only [hne, ↓reduceIte, hne']
      simpa [Spu, Spv, Au, Av] using sum_prod_goodProb (1 / 2 : ℝ)
        (fun gu : Nu → Bool ↦ goodProb du (1 + countTrue gu))
        (fun gv : Nv → Bool ↦ goodProb dv (1 + countTrue gv))
    · have hne' : (bv != bu) = false := by cases bu <;> cases bv <;> simp_all
      simp only [Bool.eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte, hne', zero_add]
      rw [sum_prod_goodProb (-(1 / 2 : ℝ)) (fun gu : Nu → Bool ↦ goodProb du (countTrue gu))
        (fun gv : Nv → Bool ↦ goodProb dv (countTrue gv))]; ring
  simp_rw [hpair, Fintype.sum_bool]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.bne_true, Bool.not_false,
    Bool.bne_false]
  have hprod : Spu * Spv - Smu * Smv =
      ((Spu + Smu) * (Spv - Smv) + (Spu - Smu) * (Spv + Smv)) / 2 := by ring
  rw [hu_add, hv_add, hu_sub, hv_sub] at hprod; linarith

/-- **Exact Shearer edge-cut count**: in a finite triangle-free graph `G`, for every edge
`G.Adj u v`, the number of two-step random colorings `ω` cutting `{u, v}` equals
`Fintype.card ((V → Bool) × (V → Bool) × (V → Bool)) * G.edgeShearerFactor s(u, v)`. -/
theorem sum_shearerCut_indicator_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) {u v : V} (huv : G.Adj u v) :
    ∑ ω : (V → Bool) × (V → Bool) × (V → Bool),
        (if G.shearerCut ω u != G.shearerCut ω v then (1 : ℝ) else 0) =
      (Fintype.card ((V → Bool) × (V → Bool) × (V → Bool)) : ℝ) *
        G.edgeShearerFactor s(u, v) := by
  have h1 : ∀ c₁ tie : V → Bool,
      ∑ c₂ : V → Bool,
          (if G.shearerCut (c₁, tie, c₂) u != G.shearerCut (c₁, tie, c₂) v then (1 : ℝ) else 0) =
        (Fintype.card (V → Bool) : ℝ) *
          (1 / 2 + (if c₁ u != c₁ v then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
            (if G.shearerIsGood c₁ tie u then 1 else 0) *
            (if G.shearerIsGood c₁ tie v then 1 else 0)) := fun c₁ tie ↦ by
    simpa [shearerCut_apply] using sum_c2_step huv.ne (c₁ u) (c₁ v)
      (G.shearerIsGood c₁ tie u) (G.shearerIsGood c₁ tie v)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, h1, ← Finset.mul_sum, sum_tie_step G huv.ne]
  rw [← Finset.mul_sum]
  set Nu := (G.neighborFinset u).erase v; set Nv := (G.neighborFinset v).erase u
  set R := ({u, v} ∪ Nu ∪ Nv)ᶜ
  have hNu_deg : Fintype.card Nu + 1 = G.degree u := by
    rw [Fintype.card_coe, Finset.card_erase_add_one ((G.mem_neighborFinset u v).mpr huv),
      card_neighborFinset_eq_degree]
  have hNv_deg : Fintype.card Nv + 1 = G.degree v := by
    rw [Fintype.card_coe, Finset.card_erase_add_one ((G.mem_neighborFinset v u).mpr huv.symm),
      card_neighborFinset_eq_degree]
  let e := splitNeighborsEquiv G hcf huv
  have hcard_c1 : (Fintype.card (V → Bool) : ℝ) =
      4 * (Fintype.card (Nu → Bool) : ℝ) * (Fintype.card (Nv → Bool) : ℝ) *
        (Fintype.card (R → Bool) : ℝ) := by
    have hc := Fintype.card_congr e; simp only [Fintype.card_prod, Fintype.card_bool] at hc
    exact_mod_cast (by rw [hc]; ring : Fintype.card (V → Bool) =
      4 * Fintype.card (Nu → Bool) * Fintype.card (Nv → Bool) * Fintype.card (R → Bool))
  have hequiv : ∑ c₁ : V → Bool,
        (1 / 2 + (if c₁ u != c₁ v then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
          goodProb (G.degree u) ((G.neighborFinset u).filter fun y ↦ c₁ y != c₁ u).card *
          goodProb (G.degree v) ((G.neighborFinset v).filter fun y ↦ c₁ y != c₁ v).card) =
      ∑ p : Bool × Bool × (Nu → Bool) × (Nv → Bool) × (R → Bool),
        (1 / 2 + (if p.1 != p.2.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
          goodProb (G.degree u) ((if p.2.1 != p.1 then 1 else 0) + countTrue p.2.2.1) *
          goodProb (G.degree v) ((if p.1 != p.2.1 then 1 else 0) + countTrue p.2.2.2.1)) := by
    refine Fintype.sum_equiv e _ _ fun c₁ ↦ ?_
    rw [card_filter_neighborFinset_eq G huv c₁, card_filter_neighborFinset_eq G huv.symm c₁]; rfl
  rw [hequiv]; simp only [Fintype.sum_prod_type]
  have hR : ∀ (bu bv : Bool) (gu : Nu → Bool) (gv : Nv → Bool),
      (∑ _r : R → Bool, (1 / 2 + (if bu != bv then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
        goodProb (G.degree u) ((if bv != bu then 1 else 0) + countTrue gu) *
        goodProb (G.degree v) ((if bu != bv then 1 else 0) + countTrue gv))) =
      (Fintype.card (R → Bool) : ℝ) * (1 / 2 + (if bu != bv then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) *
        goodProb (G.degree u) ((if bv != bu then 1 else 0) + countTrue gu) *
        goodProb (G.degree v) ((if bu != bv then 1 else 0) + countTrue gv)) := fun _ _ _ _ ↦ by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hR, ← Finset.mul_sum, sum_neighborPair_step hNu_deg hNv_deg]
  have hcard_omega : (Fintype.card ((V → Bool) × (V → Bool) × (V → Bool)) : ℝ) =
      (Fintype.card (V → Bool) : ℝ) * (Fintype.card (V → Bool) : ℝ) *
        (Fintype.card (V → Bool) : ℝ) := by simp only [Fintype.card_prod, Nat.cast_mul]; ring
  rw [edgeShearerFactor_mk, hcard_omega, hcard_c1]; ring

end ExactCutProbability

/-! ### 4. Weighted and Unweighted Cut Bridge Lemmas and Shearer's Theorems -/

section WeightedBridge

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For disjoint finite vertex sets `X` and `Y`, `(G.between (X : Set V) (Y : Set V)).edgeFinset`
is the filter of `G.edgeFinset` to edges with one endpoint in `X` and the other in `Y`. -/
theorem between_edgeFinset_eq_filter (X Y : Finset V) :
    (G.between (X : Set V) (Y : Set V)).edgeFinset = G.edgeFinset.filter fun e ↦
      Sym2.lift ⟨fun u v ↦ decide ((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)),
        fun u v ↦ by simp [or_comm, and_comm]⟩ e := by
  ext e; induction e using Sym2.ind with | _ u v =>
  simp only [mem_edgeFinset, mem_edgeSet, between_adj, Finset.mem_coe, Finset.mem_filter,
    Sym2.lift_mk, decide_eq_true_eq]

/-- For disjoint finite vertex sets `X` and `Y`, summing an edge weight `w` over `G.interedges X Y`
equals summing `w` over `(G.between (X : Set V) (Y : Set V)).edgeFinset`. -/
theorem sum_interedges_eq_sum_between_edgeFinset {X Y : Finset V} (h : Disjoint X Y)
    (w : Sym2 V → ℝ) :
    ∑ p ∈ G.interedges X Y, w s(p.1, p.2) =
      ∑ e ∈ (G.between (X : Set V) (Y : Set V)).edgeFinset, w e := by
  refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro p hp; rw [SimpleGraph.mem_interedges_iff] at hp
    rw [mem_edgeFinset, mem_edgeSet, between_adj]; exact ⟨hp.2.2, Or.inl ⟨hp.1, hp.2.1⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq; rw [SimpleGraph.mem_interedges_iff] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hp₂.2.1) (Finset.disjoint_left.mp h hp₁.1)
  · intro e he; induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, between_adj] at he
    rcases he.2 with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
    · exact ⟨(u, v), G.mk_mem_interedges_iff.mpr ⟨huX, hvY, he.1⟩, rfl⟩
    · exact ⟨(v, u), G.mk_mem_interedges_iff.mpr ⟨hvX, huY, he.1.symm⟩, Sym2.eq_swap⟩

end WeightedBridge

section ShearerTheorems

private lemma adj_one_le_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩

private lemma inv_sqrt_degree_le_edgeShearerFactor {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Sym2.lift
      ⟨fun u v ↦ 1 / 2 + (1 / (8 * Real.sqrt (2 * (G.degree u : ℝ))) +
        1 / (8 * Real.sqrt (2 * (G.degree v : ℝ)))), fun u v ↦ by ring⟩
      e ≤ G.edgeShearerFactor e := by
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet] at he
  have hsu := inv_two_mul_sqrt_le_shearerExcess (adj_one_le_degree G he)
  have hsv := inv_two_mul_sqrt_le_shearerExcess (adj_one_le_degree G he.symm)
  have h8u : 1 / (8 * Real.sqrt (2 * (G.degree u : ℝ))) =
      (1 / (2 * Real.sqrt (2 * (G.degree u : ℝ)))) / 4 := by ring
  have h8v : 1 / (8 * Real.sqrt (2 * (G.degree v : ℝ))) =
      (1 / (2 * Real.sqrt (2 * (G.degree v : ℝ)))) / 4 := by ring
  simp only [Sym2.lift_mk, edgeShearerFactor_mk]; linarith

private lemma inv_sqrt_maxDegree_le_edgeShearerFactor {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔ : G.maxDegree ≤ Δ) {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    1 / 2 + 1 / (4 * Real.sqrt (2 * (Δ : ℝ))) ≤ G.edgeShearerFactor e := by
  have h1 := inv_sqrt_degree_le_edgeShearerFactor G he
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet] at he
  have hΔ_pos : (0 : ℝ) < 2 * (Δ : ℝ) := by exact_mod_cast Nat.mul_pos (by decide) hΔ1
  have hbound : ∀ x : V, 1 ≤ G.degree x →
      1 / (8 * Real.sqrt (2 * (Δ : ℝ))) ≤
        1 / (8 * Real.sqrt (2 * (G.degree x : ℝ))) := fun x hx ↦ by
    have hle : 2 * (G.degree x : ℝ) ≤ 2 * (Δ : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 ((G.degree_le_maxDegree x).trans hΔ)
    rw [div_le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hΔ_pos))
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity)))]
    linarith [Real.sqrt_le_sqrt hle]
  have hsu := hbound u (adj_one_le_degree G he)
  have hsv := hbound v (adj_one_le_degree G he.symm)
  have hsum4 : 1 / (4 * Real.sqrt (2 * (Δ : ℝ))) =
      1 / (8 * Real.sqrt (2 * (Δ : ℝ))) + 1 / (8 * Real.sqrt (2 * (Δ : ℝ))) := by ring
  simp only [Sym2.lift_mk] at h1; linarith

private def boolCutPred {V : Type*} (c : V → Bool) (e : Sym2 V) : Bool :=
  Sym2.lift ⟨fun u v ↦ c u != c v, fun u v ↦ by cases h1 : c u <;> cases h2 : c v <;> simp [h1, h2]⟩
    e

private lemma boolCutPred_mk {V : Type*} (c : V → Bool) (u v : V) :
    boolCutPred c s(u, v) = (c u != c v) := rfl

private lemma ite_boolCutPred_mk {V : Type*} (c : V → Bool) (u v : V) :
    (if boolCutPred c s(u, v) then (1 : ℝ) else 0) = (if c u != c v then (1 : ℝ) else 0) := by
  cases h1 : c u <;> cases h2 : c v <;> simp [boolCutPred_mk, h1, h2]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma sum_between_edgeFinset_boolCut (c : V → Bool) (w : Sym2 V → ℝ) :
    ∑ e ∈ (G.between ((Finset.univ.filter fun x ↦ c x = true) : Set V)
        (((Finset.univ.filter fun x ↦ c x = true)ᶜ : Finset V) : Set V)).edgeFinset, w e =
      ∑ e ∈ G.edgeFinset, w e * (if boolCutPred c e then 1 else 0) := by
  set X : Finset V := Finset.univ.filter fun x ↦ c x = true
  have hfilt : (G.between (X : Set V) ((Xᶜ : Finset V) : Set V)).edgeFinset =
      G.edgeFinset.filter fun e ↦ boolCutPred c e = true := by
    ext e; induction e using Sym2.ind with | _ u v =>
    have hmem : ∀ z : V, z ∈ X ↔ c z = true := fun z ↦ by simp [X]
    simp only [mem_edgeFinset, mem_edgeSet, between_adj, Finset.mem_coe, Finset.mem_compl,
      Finset.mem_filter, boolCutPred_mk]
    cases hcu : c u <;> cases hcv : c v <;> simp [hmem, hcu, hcv]
  rw [hfilt, Finset.sum_filter]
  exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring

/-- **Shearer's weighted cut lower bound (exact degree-excess form)**: in any finite triangle-free
simple graph `G`, for every edge weight `w : Sym2 V → ℝ`, there exists a bipartition `(X, Y)`
such that the cut weight between `X` and `Y` is at least
`∑ e ∈ G.edgeFinset, w e * G.edgeShearerFactor e`. -/
theorem exists_isBipartition_weighted_cut_ge_edgeShearerFactor
    (hcf : G.CliqueFree 3) (w : Sym2 V → ℝ) :
    ∃ X Y : Finset V, IsBipartition X Y ∧
      ∑ e ∈ G.edgeFinset, w e * G.edgeShearerFactor e ≤
        ∑ e ∈ (G.between (X : Set V) (Y : Set V)).edgeFinset, w e := by
  let f : ((V → Bool) × (V → Bool) × (V → Bool)) → ℝ := fun ω ↦
    ∑ e ∈ (G.between ((Finset.univ.filter fun x ↦ G.shearerCut ω x = true) : Set V)
      (((Finset.univ.filter fun x ↦ G.shearerCut ω x = true)ᶜ : Finset V) : Set V)).edgeFinset,
      w e
  have hsum_f : ∑ ω : (V → Bool) × (V → Bool) × (V → Bool), f ω =
      (Fintype.card ((V → Bool) × (V → Bool) × (V → Bool)) : ℝ) *
        ∑ e ∈ G.edgeFinset, w e * G.edgeShearerFactor e := by
    have hrewrite : ∑ ω : (V → Bool) × (V → Bool) × (V → Bool), f ω =
        ∑ ω : (V → Bool) × (V → Bool) × (V → Bool),
          ∑ e ∈ G.edgeFinset, w e * (if boolCutPred (G.shearerCut ω) e then 1 else 0) :=
      Finset.sum_congr rfl fun ω _ ↦ sum_between_edgeFinset_boolCut G (G.shearerCut ω) w
    rw [hrewrite, Finset.sum_comm]
    have hedge : ∀ e ∈ G.edgeFinset,
        ∑ ω : (V → Bool) × (V → Bool) × (V → Bool),
            w e * (if boolCutPred (G.shearerCut ω) e then 1 else 0) =
          (Fintype.card ((V → Bool) × (V → Bool) × (V → Bool)) : ℝ) *
            (w e * G.edgeShearerFactor e) := by
      intro e he; induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he; rw [← Finset.mul_sum]
      have hind : (∑ ω : (V → Bool) × (V → Bool) × (V → Bool),
            if boolCutPred (G.shearerCut ω) s(u, v) then (1 : ℝ) else 0) =
          (Fintype.card ((V → Bool) × (V → Bool) × (V → Bool)) : ℝ) *
            G.edgeShearerFactor s(u, v) := by
        simp_rw [ite_boolCutPred_mk]; exact sum_shearerCut_indicator_eq G hcf he
      rw [hind]; ring
    rw [Finset.sum_congr rfl hedge, ← Finset.mul_sum]
  have hle_sum : ∑ _ω ∈ (Finset.univ : Finset ((V → Bool) × (V → Bool) × (V → Bool))),
      (∑ e ∈ G.edgeFinset, w e * G.edgeShearerFactor e) ≤ ∑ ω ∈ Finset.univ, f ω := by
    rw [hsum_f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨ω₀, _, hω₀⟩ := Finset.exists_le_of_sum_le
    ⟨(fun _ ↦ false, fun _ ↦ false, fun _ ↦ false), Finset.mem_univ _⟩ hle_sum
  let X : Finset V := Finset.univ.filter fun x ↦ G.shearerCut ω₀ x = true
  exact ⟨X, Xᶜ, isBipartition_compl X, hω₀⟩

/-- **Shearer's weighted cut lower bound (degree-by-degree square-root form)**: in any finite
triangle-free simple graph `G` with nonnegative edge weights `w` on `G.edgeFinset`, there exists
a bipartition `(X, Y)` cutting weight at least
`∑ e ∈ G.edgeFinset, w e * (1 / 2 + 1 / (8 * √(2 * d(u))) + 1 / (8 * √(2 * d(v))))`. -/
theorem exists_isBipartition_weighted_cut_ge_inv_sqrt_degree
    (hcf : G.CliqueFree 3) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    ∃ X Y : Finset V, IsBipartition X Y ∧
      ∑ e ∈ G.edgeFinset, w e *
        Sym2.lift ⟨fun u v ↦ 1 / 2 + (1 / (8 * Real.sqrt (2 * (G.degree u : ℝ))) +
          1 / (8 * Real.sqrt (2 * (G.degree v : ℝ)))), fun u v ↦ by ring⟩ e ≤
        ∑ e ∈ (G.between (X : Set V) (Y : Set V)).edgeFinset, w e := by
  obtain ⟨X, Y, hXY, hcut⟩ := exists_isBipartition_weighted_cut_ge_edgeShearerFactor G hcf w
  refine ⟨X, Y, hXY, le_trans ?_ hcut⟩
  exact Finset.sum_le_sum fun e he ↦
    mul_le_mul_of_nonneg_left (inv_sqrt_degree_le_edgeShearerFactor G (mem_edgeFinset.mp he))
      (hw e he)

/-- **Shearer's weighted cut lower bound (bounded-maximum-degree form)**: in any finite
triangle-free simple graph `G` of maximum degree at most `Δ` (`1 ≤ Δ`), for any nonnegative edge
weight `w` on `G.edgeFinset`, there exists a bipartition `(X, Y)` whose cut weight is at least
`(1 / 2 + 1 / (4 * Real.sqrt (2 * Δ))) * ∑ e ∈ G.edgeFinset, w e`. -/
theorem exists_isBipartition_weighted_cut_ge_of_maxDegree_le
    (hcf : G.CliqueFree 3) {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔ : G.maxDegree ≤ Δ)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    ∃ X Y : Finset V, IsBipartition X Y ∧
      (1 / 2 + 1 / (4 * Real.sqrt (2 * (Δ : ℝ)))) * ∑ e ∈ G.edgeFinset, w e ≤
        ∑ e ∈ (G.between (X : Set V) (Y : Set V)).edgeFinset, w e := by
  obtain ⟨X, Y, hXY, hcut⟩ := exists_isBipartition_weighted_cut_ge_edgeShearerFactor G hcf w
  refine ⟨X, Y, hXY, le_trans ?_ hcut⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun e he ↦ by
    rw [mul_comm (1 / 2 + 1 / (4 * Real.sqrt (2 * (Δ : ℝ)))) (w e)]
    exact mul_le_mul_of_nonneg_left
      (inv_sqrt_maxDegree_le_edgeShearerFactor G hΔ1 hΔ (mem_edgeFinset.mp he)) (hw e he)

private lemma sum_between_edgeFinset_one_le_maxCutSize {X Y : Finset V} (hXY : IsBipartition X Y) :
    ∑ _e ∈ (G.between (X : Set V) (Y : Set V)).edgeFinset, (1 : ℝ) ≤ (G.maxCutSize : ℝ) := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← G.cutEdgeCount_eq_card_edgeFinset_between hXY.1]
  exact_mod_cast G.cutEdgeCount_le_maxCutSize hXY

/-- **Shearer's unweighted maximum-cut bound (exact degree-excess form)**: every finite
triangle-free simple graph `G` satisfies
`∑ e ∈ G.edgeFinset, G.edgeShearerFactor e ≤ G.maxCutSize`. -/
theorem maxCutSize_ge_sum_edgeShearerFactor (hcf : G.CliqueFree 3) :
    ∑ e ∈ G.edgeFinset, G.edgeShearerFactor e ≤ (G.maxCutSize : ℝ) := by
  obtain ⟨X, Y, hXY, hcut⟩ :=
    exists_isBipartition_weighted_cut_ge_edgeShearerFactor G hcf (fun _ ↦ (1 : ℝ))
  simp only [one_mul] at hcut
  exact hcut.trans (sum_between_edgeFinset_one_le_maxCutSize G hXY)

/-- **Shearer's unweighted maximum-cut bound (degree-by-degree square-root form)**: every finite
triangle-free simple graph `G` has maximum cut at least the sum of
`1 / 2 + 1 / (8 * √(2 * d(u))) + 1 / (8 * √(2 * d(v)))` over all edges `s(u, v)`. -/
theorem maxCutSize_ge_sum_inv_sqrt_degree (hcf : G.CliqueFree 3) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ 1 / 2 +
      (1 / (8 * Real.sqrt (2 * (G.degree u : ℝ))) + 1 / (8 * Real.sqrt (2 * (G.degree v : ℝ)))),
      fun u v ↦ by ring⟩ e ≤ (G.maxCutSize : ℝ) := by
  obtain ⟨X, Y, hXY, hcut⟩ :=
    exists_isBipartition_weighted_cut_ge_inv_sqrt_degree G hcf (fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ zero_le_one)
  simp only [one_mul] at hcut
  exact hcut.trans (sum_between_edgeFinset_one_le_maxCutSize G hXY)

/-- **Shearer's (1992) triangle-free maximum-cut theorem**: every finite triangle-free simple
graph `G` with maximum degree at most `Δ` (`1 ≤ Δ`) satisfies
`(1 / 2 + 1 / (4 * Real.sqrt (2 * Δ))) * #G.edgeFinset ≤ G.maxCutSize`. -/
theorem maxCutSize_ge_of_cliqueFree_three_of_maxDegree_le (hcf : G.CliqueFree 3)
    {Δ : ℕ} (hΔ1 : 1 ≤ Δ) (hΔ : G.maxDegree ≤ Δ) :
    (1 / 2 + 1 / (4 * Real.sqrt (2 * (Δ : ℝ)))) * (G.edgeFinset.card : ℝ) ≤
      (G.maxCutSize : ℝ) := by
  obtain ⟨X, Y, hXY, hcut⟩ :=
    exists_isBipartition_weighted_cut_ge_of_maxDegree_le G hcf hΔ1 hΔ (fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ zero_le_one)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hcut
  exact hcut.trans (sum_between_edgeFinset_one_le_maxCutSize G hXY)

end ShearerTheorems

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness on `cycleGraph 5`**: the `5`-cycle is a nontrivial, triangle-free graph of
maximum degree `2` with `5` edges and `maxCutSize = 4`, strictly exceeding Shearer's lower bound
`(1 / 2 + 1 / (4 * √4)) * 5 = 25 / 8`. -/
theorem cycleGraph_five_shearer_witness :
    Nontrivial (Fin 5) ∧ (cycleGraph 5).CliqueFree 3 ∧ (cycleGraph 5).maxDegree = 2 ∧
      (cycleGraph 5).edgeFinset.card = 5 ∧ (cycleGraph 5).maxCutSize = 4 ∧
      (1 / 2 + 1 / (4 * Real.sqrt (2 * (2 : ℝ)))) * ((cycleGraph 5).edgeFinset.card : ℝ) <
        ((cycleGraph 5).maxCutSize : ℝ) := by
  have hcf : (cycleGraph 5).CliqueFree 3 := by
    intro s hs; obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
    revert a b c hab hac hbc; decide
  have hmax : (cycleGraph 5).maxDegree = 2 := by
    refine le_antisymm (maxDegree_le_of_forall_degree_le _ 2 fun v ↦ by fin_cases v <;> decide) ?_
    exact le_trans (by decide : 2 ≤ (cycleGraph 5).degree 0) ((cycleGraph 5).degree_le_maxDegree 0)
  have hedge : (cycleGraph 5).edgeFinset.card = 5 := by decide
  have hcut : (cycleGraph 5).maxCutSize = 4 := by
    have hle : (cycleGraph 5).bipartiteDist ≤ 1 :=
      ((cycleGraph 5).isCloseToBipartite_iff_bipartiteDist_le 1).mp isCloseToBipartite_witness_pos
    have hgt : ¬ (cycleGraph 5).bipartiteDist ≤ 0 := fun h0 ↦
      isCloseToBipartite_witness_neg
        (((cycleGraph 5).isCloseToBipartite_iff_bipartiteDist_le 0).mpr h0)
    have hadd := (cycleGraph 5).bipartiteDist_add_maxCutSize; omega
  refine ⟨inferInstance, hcf, hmax, hedge, hcut, ?_⟩
  rw [hedge, hcut, show Real.sqrt (2 * (2 : ℝ)) = 2 by
    rw [show 2 * (2 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

/-- **Negative sharpness witness on `completeGraph (Fin 9)`**: `K₉` has maximum degree `8`, `36`
edges, and `maxCutSize ≤ 20`, violating both Shearer's `Δ`-bound
`(1 / 2 + 1 / (4 * √16)) * 36 = 81 / 4 = 20.25` and the exact `edgeShearerFactor` sum
`36 * (291 / 512) = 2619 / 128`. Thus `CliqueFree 3` cannot be dropped. -/
theorem completeGraph_nine_shearer_sharpness :
    Nontrivial (Fin 9) ∧ ¬ (⊤ : SimpleGraph (Fin 9)).CliqueFree 3 ∧
      (⊤ : SimpleGraph (Fin 9)).maxDegree = 8 ∧
      (⊤ : SimpleGraph (Fin 9)).edgeFinset.card = 36 ∧
      (⊤ : SimpleGraph (Fin 9)).maxCutSize ≤ 20 ∧
      ((⊤ : SimpleGraph (Fin 9)).maxCutSize : ℝ) <
        (1 / 2 + 1 / (4 * Real.sqrt (2 * (8 : ℝ)))) *
          ((⊤ : SimpleGraph (Fin 9)).edgeFinset.card : ℝ) ∧
      ((⊤ : SimpleGraph (Fin 9)).maxCutSize : ℝ) <
        ∑ e ∈ (⊤ : SimpleGraph (Fin 9)).edgeFinset,
          (⊤ : SimpleGraph (Fin 9)).edgeShearerFactor e := by
  have hnot_cf : ¬ (⊤ : SimpleGraph (Fin 9)).CliqueFree 3 := fun hcf ↦ hcf {0, 1, 2} (by decide)
  have hmax : (⊤ : SimpleGraph (Fin 9)).maxDegree = 8 := by rw [maxDegree_top, Fintype.card_fin]
  have hedge : (⊤ : SimpleGraph (Fin 9)).edgeFinset.card = 36 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; norm_num [Nat.choose]
  have hcut : (⊤ : SimpleGraph (Fin 9)).maxCutSize ≤ 20 := by
    rw [maxCutSize_def]; refine Finset.sup_le fun X _ ↦ ?_
    have hmul : (⊤ : SimpleGraph (Fin 9)).cutEdgeCount X Xᶜ ≤ X.card * Xᶜ.card :=
      (⊤ : SimpleGraph (Fin 9)).card_interedges_le_mul X Xᶜ
    have hsum : X.card + Xᶜ.card = 9 := by
      have h := (isBipartition_compl X).card_add_card; rwa [Fintype.card_fin] at h
    have hprod : X.card * Xᶜ.card ≤ 20 := by
      rw [show Xᶜ.card = 9 - X.card by omega]
      exact (by decide : ∀ k ≤ 9, k * (9 - k) ≤ 20) X.card (by omega)
    exact hmul.trans hprod
  have hcut_real : ((⊤ : SimpleGraph (Fin 9)).maxCutSize : ℝ) ≤ 20 := by exact_mod_cast hcut
  have hlt1 : ((⊤ : SimpleGraph (Fin 9)).maxCutSize : ℝ) <
      (1 / 2 + 1 / (4 * Real.sqrt (2 * (8 : ℝ)))) *
        ((⊤ : SimpleGraph (Fin 9)).edgeFinset.card : ℝ) := by
    rw [hedge, show Real.sqrt (2 * (8 : ℝ)) = 4 by
      rw [show 2 * (8 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; linarith
  have hlt2 : ((⊤ : SimpleGraph (Fin 9)).maxCutSize : ℝ) <
      ∑ e ∈ (⊤ : SimpleGraph (Fin 9)).edgeFinset,
        (⊤ : SimpleGraph (Fin 9)).edgeShearerFactor e := by
    have hfac : ∀ e ∈ (⊤ : SimpleGraph (Fin 9)).edgeFinset,
        (⊤ : SimpleGraph (Fin 9)).edgeShearerFactor e = 291 / 512 := by
      intro e _; induction e using Sym2.ind with | _ u v =>
      simp only [edgeShearerFactor_mk, IsRegularOfDegree.top.degree_eq, Fintype.card_fin,
        shearerExcess_of_pos (by decide : 0 < 8)]; norm_num [Nat.choose]
    rw [Finset.sum_congr rfl hfac, Finset.sum_const, hedge, nsmul_eq_mul]; linarith
  exact ⟨inferInstance, hnot_cf, hmax, hedge, hcut, hlt1, hlt2⟩

end Witnesses

end SimpleGraph
