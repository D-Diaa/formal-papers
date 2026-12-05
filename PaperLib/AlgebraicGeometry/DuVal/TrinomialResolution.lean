module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import PaperLib.AlgebraicGeometry.DuVal.AxisBlowup
public import PaperLib.AlgebraicGeometry.DuVal.Basic
public import PaperLib.AlgebraicGeometry.DuVal.ZetaPoleIndex

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Embedded Monomial Log Resolutions of Trinomials and ADE Du Val Surfaces

Constructs explicit embedded simple-normal-crossings monomial log resolutions for all
Newton-nondegenerate trinomials `X^{m₁} + X^{m₂} + X^{m₃}` via binary coordinate-axis blowup trees
(`PaperLib.AlgebraicGeometry.DuVal.AxisBlowup`), specialized to all valid ADE Du Val surfaces:
1. **Newton-nondegenerate trinomials**: `twoTermBlowupTree` and `trinomialResolutionTree` factor
   `leafChartEnd R ... (trinomialPoly R m₁ m₂ m₃)` on every leaf into
   `(∏ s, X s ^ trinomialLeafMult) * (1 + X^{α_ℓ} + X^{β_ℓ})` with `α_ℓ, β_ℓ` linearly independent
   over `ℚ`, smooth strict transform transverse to all coordinate hyperplanes in characteristic `0`,
   cone lower bound `(∑ w_r) / D ≤ (h_ℓ(s) + 1) / N_ℓ(s)` (plus sharpness counterexample),
   attainment on a central-fiber ray, and complex vs real central-fiber zero-locus dichotomy.
2. **ADE Du Val specialization**: `duValResolutionTree`, `duValLeafMult`, `duValStrictTransform`,
   and `duValExceptionalMin = 1 + 1 / t.coxeterNumber > 1`, with complex central-fiber zeros for
   all valid `t`, global positivity `≥ 1` over `ℝ` for odd `A_n`, and real zeros otherwise.

## Main declarations
* `AlgebraicGeometry.trinomialPoly`, `AlgebraicGeometry.twoTermBlowupTree`,
  `AlgebraicGeometry.trinomialResolutionTree`, `AlgebraicGeometry.trinomialLeafMult`,
  `AlgebraicGeometry.trinomialLeafAlpha`, `AlgebraicGeometry.trinomialLeafBeta`,
  `AlgebraicGeometry.trinomialStrictTransform`, `AlgebraicGeometry.leafChartEnd_trinomialPoly`,
  `AlgebraicGeometry.linearIndependent_trinomialLeafAlpha_trinomialLeafBeta`,
  `AlgebraicGeometry.exists_ne_zero_eval_pderiv_trinomialStrictTransform`,
  `AlgebraicGeometry.div_le_zetaPoleIndex_trinomialLeaf`,
  `AlgebraicGeometry.exists_lt_zetaPoleIndex_trinomial_sharpness`,
  `AlgebraicGeometry.exists_trinomialLeaf_zetaPoleIndex_eq`,
  `AlgebraicGeometry.exists_leaf_eval_trinomialStrictTransform_complex_eq_zero`,
  `AlgebraicGeometry.one_le_eval_trinomialStrictTransform_real_of_even`,
  `AlgebraicGeometry.exists_leaf_eval_trinomialStrictTransform_real_eq_zero_of_mod_two_ne`.
* `AlgebraicGeometry.duValExp1`, `AlgebraicGeometry.duValExp2`, `AlgebraicGeometry.duValExp3`,
  `AlgebraicGeometry.duValResolutionTree`, `AlgebraicGeometry.duValLeafMult`,
  `AlgebraicGeometry.duValStrictTransform`, `AlgebraicGeometry.leafChartEnd_duValPoly`,
  `AlgebraicGeometry.exists_ne_zero_eval_pderiv_duValStrictTransform`,
  `AlgebraicGeometry.duValExceptionalMin`,
  `AlgebraicGeometry.duValExceptionalMin_eq_one_add_inv_coxeterNumber`,
  `AlgebraicGeometry.one_lt_duValExceptionalMin`,
  `AlgebraicGeometry.exists_leaf_eval_duValStrictTransform_complex_eq_zero`,
  `AlgebraicGeometry.one_le_eval_duValStrictTransform_real_A_odd`,
  `AlgebraicGeometry.exists_leaf_eval_duValStrictTransform_real_eq_zero_of_not_A_odd`,
  `AlgebraicGeometry.exists_nontrivial_axisBlowup_witnesses`.
-/

public section

namespace AlgebraicGeometry

open Matrix MvPolynomial PaperLib.AlgebraicGeometry TauCeti

/-! ### Section 1: Newton-Nondegenerate Trinomial SNC Resolution -/

section TrinomialResolution

local notation "det3(" m₁ ", " m₂ ", " m₃ ")" =>
  Matrix.det (of ![fun r ↦ (m₁ r : ℤ), fun r ↦ (m₂ r : ℤ), fun r ↦ (m₃ r : ℤ)])

/-- The three-variable trinomial `X^{m₁} + X^{m₂} + X^{m₃} ∈ R[X₀, X₁, X₂]`. -/
noncomputable def trinomialPoly (R : Type*) [CommSemiring R] (m₁ m₂ m₃ : Fin 3 → ℕ) :
    MvPolynomial (Fin 3) R := (∏ r, X r ^ m₁ r) + (∏ r, X r ^ m₂ r) + (∏ r, X r ^ m₃ r)

theorem trinomialPoly_def (R : Type*) [CommSemiring R] (m₁ m₂ m₃ : Fin 3 → ℕ) :
    trinomialPoly R m₁ m₂ m₃ = (∏ r, X r ^ m₁ r) + (∏ r, X r ^ m₂ r) + (∏ r, X r ^ m₃ r) := by rfl

@[simp] theorem eval_trinomialPoly {R : Type*} [CommSemiring R] (m₁ m₂ m₃ : Fin 3 → ℕ)
    (u : Fin 3 → R) : eval u (trinomialPoly R m₁ m₂ m₃) =
      (∏ r, u r ^ m₁ r) + (∏ r, u r ^ m₂ r) + (∏ r, u r ^ m₃ r) := by simp [trinomialPoly_def]

private def maxDiff (A B : Fin 3 → ℕ) : ℕ := Finset.univ.sup fun k ↦ B k - A k

private def critSet (A B : Fin 3 → ℕ) : Finset (Fin 3) :=
  Finset.univ.filter fun k ↦ B k - A k = maxDiff A B ∨ A k - B k = maxDiff B A

private def twoTermMeasure (A B : Fin 3 → ℕ) : ℕ :=
  4 * (maxDiff A B + maxDiff B A) + (critSet A B).card

private def pickMax (f : Fin 3 → ℕ) : Fin 3 :=
  if f 1 ≤ f 0 ∧ f 2 ≤ f 0 then 0 else if f 2 ≤ f 1 then 1 else 2

private lemma twoTermMeasure_comm (A B : Fin 3 → ℕ) : twoTermMeasure B A = twoTermMeasure A B := by
  have hc : critSet B A = critSet A B := by ext k; simp [critSet, or_comm]
  simp [twoTermMeasure, hc, add_comm]

private lemma pickMax_spec (f : Fin 3 → ℕ) : f (pickMax f) = Finset.univ.sup f := by
  apply le_antisymm (Finset.le_sup (Finset.mem_univ _))
  rw [Finset.sup_le_iff]; intro k _; fin_cases k <;> dsimp [pickMax] <;> split_ifs <;> omega

private lemma twoTermMeasure_upd_lt {A B : Fin 3 → ℕ} {i j : Fin 3}
    (hi : A i < B i) (hj : A j - B j = maxDiff B A) (hm : 0 < maxDiff B A) :
    twoTermMeasure (fun k ↦ if k = j then A i + A j else A k)
      (fun k ↦ if k = j then B i + B j else B k) < twoTermMeasure A B := by
  set A' : Fin 3 → ℕ := fun k ↦ if k = j then A i + A j else A k
  set B' : Fin 3 → ℕ := fun k ↦ if k = j then B i + B j else B k
  have hbi : B i - A i ≤ maxDiff A B := Finset.le_sup (f := fun k ↦ B k - A k) (Finset.mem_univ i)
  have hbj : B' j - A' j < maxDiff A B := by simp only [A', B', ↓reduceIte]; omega
  have haj : A' j - B' j < maxDiff B A := by simp only [A', B', ↓reduceIte]; omega
  have hsup : ∀ (X Y X' Y' : Fin 3 → ℕ), (∀ k ≠ j, X' k = X k ∧ Y' k = Y k) →
      Y' j - X' j ≤ maxDiff X Y → maxDiff X' Y' ≤ maxDiff X Y := fun X Y X' Y' hne hj' ↦
    Finset.sup_le fun k _ ↦ by
      by_cases hkj : k = j; · exact hkj ▸ hj'
      · rw [(hne k hkj).1, (hne k hkj).2]
        exact Finset.le_sup (f := fun t ↦ Y t - X t) (Finset.mem_univ k)
  have hle1 := hsup A B A' B' (fun k hk ↦ by simp [A', B', hk]) hbj.le
  have hle2 := hsup B A B' A' (fun k hk ↦ by simp [A', B', hk]) haj.le
  change twoTermMeasure A' B' < twoTermMeasure A B
  rcases lt_or_eq_of_le (Nat.add_le_add hle1 hle2) with hlt | heq
  · have : (critSet A' B').card ≤ 3 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
    unfold twoTermMeasure; omega
  · have heq1 : maxDiff A' B' = maxDiff A B := by omega
    have heq2 : maxDiff B' A' = maxDiff B A := by omega
    have hcard : (critSet A' B').card < (critSet A B).card := Finset.card_lt_card <|
      Finset.ssubset_iff_of_subset (fun k hk ↦ by
        simp only [critSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        have hkj : k ≠ j := by rintro rfl; simp [heq1, heq2, hbj.ne, haj.ne] at hk
        simpa [A', B', hkj, heq1, heq2] using hk) |>.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Or.inr hj⟩,
          by simp [critSet, heq1, heq2, hbj.ne, haj.ne]⟩
    unfold twoTermMeasure; omega

/-- Recursive binary axis-blowup tree in dimension `3` resolving dominance between `A` and `B`. -/
def twoTermBlowupTree (A B : Fin 3 → ℕ) : AxisBlowupTree 3 :=
  if h : maxDiff A B = 0 ∨ maxDiff B A = 0 then .leaf
  else
    let i := pickMax fun k ↦ B k - A k; let j := pickMax fun k ↦ A k - B k
    have hi : B i - A i = maxDiff A B := pickMax_spec fun k ↦ B k - A k
    have hj : A j - B j = maxDiff B A := pickMax_spec fun k ↦ A k - B k
    have hai : A i < B i := by omega
    have hbj : B j < A j := by omega
    .branch i j (fun heq ↦ by rw [heq] at hai; omega)
      (twoTermBlowupTree (fun k ↦ if k = j then A i + A j else A k)
        (fun k ↦ if k = j then B i + B j else B k))
      (twoTermBlowupTree (fun k ↦ if k = i then A j + A i else A k)
        (fun k ↦ if k = i then B j + B i else B k))
termination_by twoTermMeasure A B
decreasing_by
  · exact twoTermMeasure_upd_lt hai hj (by omega)
  · exact (twoTermMeasure_comm _ _).symm.trans_lt
      ((twoTermMeasure_upd_lt hbj hi (by omega)).trans_eq (twoTermMeasure_comm A B))

private def pullExp {d : ℕ} (V : Matrix (Fin d) (Fin d) ℕ) (m : Fin d → ℕ) : Fin d → ℕ :=
  fun s ↦ ∑ r : Fin d, V r s * m r

private lemma pullExp_mul {d : ℕ} (V₁ V₂ : Matrix (Fin d) (Fin d) ℕ) (m : Fin d → ℕ) :
    pullExp (V₁ * V₂) m = pullExp V₂ (pullExp V₁ m) := by
  ext s; simp only [pullExp, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma pullExp_axisStep {i j : Fin 3} (m : Fin 3 → ℕ) :
    pullExp (axisStepMatrix 3 i j) m = fun k ↦ if k = j then m i + m j else m k := by
  ext k; simp only [pullExp, axisStepMatrix_def, add_mul, boole_mul, Finset.sum_add_distrib]
  rw [show (∑ r : Fin 3, if r = k then m r else 0) = m k by simp]
  by_cases hkj : k = j; · subst hkj; simp [add_comm]
  · simp [hkj]

private lemma pullExp_mono {d : ℕ} (V : Matrix (Fin d) (Fin d) ℕ) {m₁ m₂ : Fin d → ℕ}
    (h : ∀ r, m₁ r ≤ m₂ r) (s : Fin d) : pullExp V m₁ s ≤ pullExp V m₂ s :=
  Finset.sum_le_sum fun r _ ↦ Nat.mul_le_mul_left _ (h r)

private lemma twoTerm_dom (A B : Fin 3 → ℕ) :
    ∀ l : AxisBlowupLeaf (twoTermBlowupTree A B),
      (∀ s, pullExp (leafMatrix _ l) A s ≤ pullExp (leafMatrix _ l) B s) ∨
        (∀ s, pullExp (leafMatrix _ l) B s ≤ pullExp (leafMatrix _ l) A s) := by
  fun_induction twoTermBlowupTree A B with
  | case1 A B h =>
    intro l; cases l
    have hid : ∀ m : Fin 3 → ℕ, pullExp (leafMatrix (.leaf : AxisBlowupTree 3) .here) m = m :=
      fun m ↦ by ext s; simp [pullExp, Matrix.one_apply]
    rw [hid, hid]; rcases h with h0 | h0
    · refine Or.inr fun s ↦ ?_
      have hs : B s - A s ≤ maxDiff A B :=
        Finset.le_sup (f := fun k ↦ B k - A k) (Finset.mem_univ s)
      omega
    · refine Or.inl fun s ↦ ?_
      have hs : A s - B s ≤ maxDiff B A :=
        Finset.le_sup (f := fun k ↦ A k - B k) (Finset.mem_univ s)
      omega
  | case2 _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    intro l; cases l with
    | left l' => simpa [leafMatrix_left, pullExp_mul, pullExp_axisStep] using ih1 l'
    | right r' => simpa [leafMatrix_right, pullExp_mul, pullExp_axisStep] using ih2 r'

/-- Two-stage binary axis-blowup tree resolving the trinomial `X^{m₁} + X^{m₂} + X^{m₃}`. -/
def trinomialResolutionTree (m₁ m₂ m₃ : Fin 3 → ℕ) : AxisBlowupTree 3 :=
  (twoTermBlowupTree m₁ m₂).bind fun l₁ ↦
    let V₁ := leafMatrix (twoTermBlowupTree m₁ m₂) l₁
    twoTermBlowupTree (fun s ↦ min (∑ r, V₁ r s * m₁ r) (∑ r, V₁ r s * m₂ r))
      (fun s ↦ ∑ r, V₁ r s * m₃ r)

theorem trinomialResolutionTree_def (m₁ m₂ m₃ : Fin 3 → ℕ) :
    trinomialResolutionTree m₁ m₂ m₃ = (twoTermBlowupTree m₁ m₂).bind fun l₁ ↦
      let V₁ := leafMatrix (twoTermBlowupTree m₁ m₂) l₁
      twoTermBlowupTree (fun s ↦ min (∑ r, V₁ r s * m₁ r) (∑ r, V₁ r s * m₂ r))
        (fun s ↦ ∑ r, V₁ r s * m₃ r) := by rfl

local notation "TriLeaf(" m₁ ", " m₂ ", " m₃ ")" =>
  AxisBlowupLeaf (trinomialResolutionTree m₁ m₂ m₃)

private lemma trinomialTree_dom (m₁ m₂ m₃ : Fin 3 → ℕ) (l : TriLeaf(m₁, m₂, m₃)) :
    let V := leafMatrix (trinomialResolutionTree m₁ m₂ m₃) l
    (∀ s, pullExp V m₁ s ≤ pullExp V m₂ s ∧ pullExp V m₁ s ≤ pullExp V m₃ s) ∨
      (∀ s, pullExp V m₂ s ≤ pullExp V m₁ s ∧ pullExp V m₂ s ≤ pullExp V m₃ s) ∨
      (∀ s, pullExp V m₃ s ≤ pullExp V m₁ s ∧ pullExp V m₃ s ≤ pullExp V m₂ s) := by
  dsimp only
  have hV : leafMatrix (trinomialResolutionTree m₁ m₂ m₃) l = _ :=
    leafMatrix_bind (twoTermBlowupTree m₁ m₂) _ l
  rw [hV]; simp only [pullExp_mul]; set p := AxisBlowupLeaf.bindEquiv (twoTermBlowupTree m₁ m₂) _ l
  have hd2 := twoTerm_dom _ _ p.2
  rcases twoTerm_dom m₁ m₂ p.1 with h12 | h21
  · have hm : (fun s ↦ min (∑ r, leafMatrix _ p.1 r s * m₁ r) (∑ r, leafMatrix _ p.1 r s * m₂ r)) =
        pullExp (leafMatrix _ p.1) m₁ := funext fun s ↦ min_eq_left (h12 s)
    rw [congrArg (pullExp _) hm] at hd2; rcases hd2 with h13 | h31
    · exact Or.inl fun s ↦ ⟨pullExp_mono _ h12 s, h13 s⟩
    · exact Or.inr (Or.inr fun s ↦ ⟨h31 s, (h31 s).trans (pullExp_mono _ h12 s)⟩)
  · have hm : (fun s ↦ min (∑ r, leafMatrix _ p.1 r s * m₁ r) (∑ r, leafMatrix _ p.1 r s * m₂ r)) =
        pullExp (leafMatrix _ p.1) m₂ := funext fun s ↦ min_eq_right (h21 s)
    rw [congrArg (pullExp _) hm] at hd2; rcases hd2 with h23 | h32
    · exact Or.inr (Or.inl fun s ↦ ⟨pullExp_mono _ h21 s, h23 s⟩)
    · exact Or.inr (Or.inr fun s ↦ ⟨(h32 s).trans (pullExp_mono _ h21 s), h32 s⟩)

/-- Dominant monomial multiplicity vector `N_ℓ : Fin 3 → ℕ` on leaf `l`. -/
def trinomialLeafMult (m₁ m₂ m₃ : Fin 3 → ℕ) (l : TriLeaf(m₁, m₂, m₃)) (s : Fin 3) : ℕ :=
  let V := leafMatrix (trinomialResolutionTree m₁ m₂ m₃) l
  min (min (∑ r, V r s * m₁ r) (∑ r, V r s * m₂ r)) (∑ r, V r s * m₃ r)

theorem trinomialLeafMult_def (m₁ m₂ m₃ : Fin 3 → ℕ) (l : TriLeaf(m₁, m₂, m₃)) (s : Fin 3) :
    trinomialLeafMult m₁ m₂ m₃ l s =
      min (min (∑ r, leafMatrix (trinomialResolutionTree m₁ m₂ m₃) l r s * m₁ r)
        (∑ r, leafMatrix (trinomialResolutionTree m₁ m₂ m₃) l r s * m₂ r))
        (∑ r, leafMatrix (trinomialResolutionTree m₁ m₂ m₃) l r s * m₃ r) := by rfl

/-- First residual exponent vector `α_ℓ : Fin 3 → ℕ` of the strict transform on leaf `l`. -/
def trinomialLeafAlpha (m₁ m₂ m₃ : Fin 3 → ℕ) (l : TriLeaf(m₁, m₂, m₃)) : Fin 3 → ℕ :=
  let V := leafMatrix (trinomialResolutionTree m₁ m₂ m₃) l
  if ∀ s, pullExp V m₁ s ≤ pullExp V m₂ s ∧ pullExp V m₁ s ≤ pullExp V m₃ s then
    fun s ↦ pullExp V m₂ s - pullExp V m₁ s
  else if ∀ s, pullExp V m₂ s ≤ pullExp V m₁ s ∧ pullExp V m₂ s ≤ pullExp V m₃ s then
    fun s ↦ pullExp V m₁ s - pullExp V m₂ s
  else fun s ↦ pullExp V m₁ s - pullExp V m₃ s

theorem trinomialLeafAlpha_def (m₁ m₂ m₃ : Fin 3 → ℕ) (l : TriLeaf(m₁, m₂, m₃)) :
    trinomialLeafAlpha m₁ m₂ m₃ l =
      let V := leafMatrix (trinomialResolutionTree m₁ m₂ m₃) l
      if ∀ s, (∑ r, V r s * m₁ r) ≤ (∑ r, V r s * m₂ r) ∧
          (∑ r, V r s * m₁ r) ≤ (∑ r, V r s * m₃ r) then
        fun s ↦ (∑ r, V r s * m₂ r) - (∑ r, V r s * m₁ r)
      else if ∀ s, (∑ r, V r s * m₂ r) ≤ (∑ r, V r s * m₁ r) ∧
          (∑ r, V r s * m₂ r) ≤ (∑ r, V r s * m₃ r) then
        fun s ↦ (∑ r, V r s * m₁ r) - (∑ r, V r s * m₂ r)
      else fun s ↦ (∑ r, V r s * m₁ r) - (∑ r, V r s * m₃ r) := by rfl

/-- Second residual exponent vector `β_ℓ : Fin 3 → ℕ` of the strict transform on leaf `l`. -/
def trinomialLeafBeta (m₁ m₂ m₃ : Fin 3 → ℕ) (l : TriLeaf(m₁, m₂, m₃)) : Fin 3 → ℕ :=
  let V := leafMatrix (trinomialResolutionTree m₁ m₂ m₃) l
  if ∀ s, pullExp V m₁ s ≤ pullExp V m₂ s ∧ pullExp V m₁ s ≤ pullExp V m₃ s then
    fun s ↦ pullExp V m₃ s - pullExp V m₁ s
  else if ∀ s, pullExp V m₂ s ≤ pullExp V m₁ s ∧ pullExp V m₂ s ≤ pullExp V m₃ s then
    fun s ↦ pullExp V m₃ s - pullExp V m₂ s
  else fun s ↦ pullExp V m₂ s - pullExp V m₃ s

theorem trinomialLeafBeta_def (m₁ m₂ m₃ : Fin 3 → ℕ) (l : TriLeaf(m₁, m₂, m₃)) :
    trinomialLeafBeta m₁ m₂ m₃ l =
      let V := leafMatrix (trinomialResolutionTree m₁ m₂ m₃) l
      if ∀ s, (∑ r, V r s * m₁ r) ≤ (∑ r, V r s * m₂ r) ∧
          (∑ r, V r s * m₁ r) ≤ (∑ r, V r s * m₃ r) then
        fun s ↦ (∑ r, V r s * m₃ r) - (∑ r, V r s * m₁ r)
      else if ∀ s, (∑ r, V r s * m₂ r) ≤ (∑ r, V r s * m₁ r) ∧
          (∑ r, V r s * m₂ r) ≤ (∑ r, V r s * m₃ r) then
        fun s ↦ (∑ r, V r s * m₃ r) - (∑ r, V r s * m₂ r)
      else fun s ↦ (∑ r, V r s * m₂ r) - (∑ r, V r s * m₃ r) := by rfl

/-- Strict-transform polynomial `1 + X^{α_ℓ} + X^{β_ℓ} ∈ R[X₀, X₁, X₂]` on leaf `l`. -/
noncomputable def trinomialStrictTransform (R : Type*) [CommSemiring R] (m₁ m₂ m₃ : Fin 3 → ℕ)
    (l : TriLeaf(m₁, m₂, m₃)) : MvPolynomial (Fin 3) R :=
  1 + (∏ s, X s ^ trinomialLeafAlpha m₁ m₂ m₃ l s) + (∏ s, X s ^ trinomialLeafBeta m₁ m₂ m₃ l s)

theorem trinomialStrictTransform_def (R : Type*) [CommSemiring R] (m₁ m₂ m₃ : Fin 3 → ℕ)
    (l : TriLeaf(m₁, m₂, m₃)) : trinomialStrictTransform R m₁ m₂ m₃ l =
      1 + (∏ s, X s ^ trinomialLeafAlpha m₁ m₂ m₃ l s) +
        (∏ s, X s ^ trinomialLeafBeta m₁ m₂ m₃ l s) := by rfl

@[simp] theorem eval_trinomialStrictTransform {R : Type*} [CommSemiring R] (m₁ m₂ m₃ : Fin 3 → ℕ)
    (l : TriLeaf(m₁, m₂, m₃)) (u : Fin 3 → R) :
    eval u (trinomialStrictTransform R m₁ m₂ m₃ l) =
      1 + (∏ s, u s ^ trinomialLeafAlpha m₁ m₂ m₃ l s) +
        (∏ s, u s ^ trinomialLeafBeta m₁ m₂ m₃ l s) := by simp [trinomialStrictTransform_def]

private lemma trinomialLeaf_perm (m₁ m₂ m₃ : Fin 3 → ℕ) (l : TriLeaf(m₁, m₂, m₃)) :
    let V := leafMatrix (trinomialResolutionTree m₁ m₂ m₃) l; let N := trinomialLeafMult m₁ m₂ m₃ l
    let α := trinomialLeafAlpha m₁ m₂ m₃ l; let β := trinomialLeafBeta m₁ m₂ m₃ l
    ((∀ s, pullExp V m₁ s = N s ∧ pullExp V m₂ s = N s + α s ∧ pullExp V m₃ s = N s + β s) ∨
      (∀ s, pullExp V m₂ s = N s ∧ pullExp V m₁ s = N s + α s ∧ pullExp V m₃ s = N s + β s) ∨
      (∀ s, pullExp V m₃ s = N s ∧ pullExp V m₁ s = N s + α s ∧ pullExp V m₂ s = N s + β s)) := by
  dsimp only; have hdom := trinomialTree_dom m₁ m₂ m₃ l; dsimp only at hdom
  have hN : ∀ s, trinomialLeafMult m₁ m₂ m₃ l s =
      min (min (pullExp (leafMatrix _ l) m₁ s) (pullExp (leafMatrix _ l) m₂ s))
        (pullExp (leafMatrix _ l) m₃ s) := fun _ ↦ rfl
  by_cases h1 : ∀ s, pullExp (leafMatrix _ l) m₁ s ≤ pullExp (leafMatrix _ l) m₂ s ∧
      pullExp (leafMatrix _ l) m₁ s ≤ pullExp (leafMatrix _ l) m₃ s
  · refine Or.inl fun s ↦ ?_; have := h1 s; unfold trinomialLeafAlpha trinomialLeafBeta
    rw [ite_eq_left h1, ite_eq_left h1, hN]; omega
  · by_cases h2 : ∀ s, pullExp (leafMatrix _ l) m₂ s ≤ pullExp (leafMatrix _ l) m₁ s ∧
        pullExp (leafMatrix _ l) m₂ s ≤ pullExp (leafMatrix _ l) m₃ s
    · refine Or.inr (Or.inl fun s ↦ ?_); have := h2 s; unfold trinomialLeafAlpha trinomialLeafBeta
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2, hN]; omega
    · refine Or.inr (Or.inr fun s ↦ ?_); have := (hdom.resolve_left h1 |>.resolve_left h2) s
      unfold trinomialLeafAlpha trinomialLeafBeta
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, hN]; omega

/-- On every leaf `l` of `trinomialResolutionTree m₁ m₂ m₃`, pulling back `trinomialPoly` factors
into `(∏ s, X s ^ trinomialLeafMult) * trinomialStrictTransform`. -/
theorem leafChartEnd_trinomialPoly (R : Type*) [CommSemiring R] (m₁ m₂ m₃ : Fin 3 → ℕ)
    (l : TriLeaf(m₁, m₂, m₃)) :
    leafChartEnd R (trinomialResolutionTree m₁ m₂ m₃) l (trinomialPoly R m₁ m₂ m₃) =
      (∏ s, X s ^ trinomialLeafMult m₁ m₂ m₃ l s) * trinomialStrictTransform R m₁ m₂ m₃ l := by
  have hmon : ∀ m : Fin 3 → ℕ, leafChartEnd R _ l (∏ r, X r ^ m r) =
      ∏ s, X s ^ pullExp (leafMatrix _ l) m s := fun m ↦ by
    rw [leafChartEnd_def, map_prod]
    have ht : ∀ r, aeval (leafChartPoly R _ l) ((X r : MvPolynomial (Fin 3) R) ^ m r) =
        ∏ s, X s ^ (leafMatrix _ l r s * m r) := fun r ↦ by
      rw [map_pow, aeval_X, leafChartPoly_eq_prod_X_pow]
      exact (Finset.prod_pow _ _ _).symm.trans
        (Finset.prod_congr rfl fun _ _ ↦ (pow_mul _ _ _).symm)
    simp_rw [ht]; rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_pow_eq_pow_sum _ _ _
  have hmul : ∀ a b : Fin 3 → ℕ, (∏ s, (X s : MvPolynomial (Fin 3) R) ^ a s) *
      (∏ s, X s ^ b s) = ∏ s, X s ^ (a s + b s) := fun a b ↦ by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ (pow_add _ _ _).symm
  rw [trinomialPoly_def, map_add, map_add, hmon, hmon, hmon, trinomialStrictTransform_def]
  rcases trinomialLeaf_perm m₁ m₂ m₃ l with hp | hp | hp
  · simp_rw [fun s ↦ (hp s).1, fun s ↦ (hp s).2.1, fun s ↦ (hp s).2.2]
    rw [mul_add, mul_add, mul_one, hmul, hmul]
  · simp_rw [fun s ↦ (hp s).1, fun s ↦ (hp s).2.1, fun s ↦ (hp s).2.2]
    rw [mul_add, mul_add, mul_one, hmul, hmul]; ring
  · simp_rw [fun s ↦ (hp s).1, fun s ↦ (hp s).2.1, fun s ↦ (hp s).2.2]
    rw [mul_add, mul_add, mul_one, hmul, hmul]; ring

/-- When `det [m₁, m₂, m₃] ≠ 0`, `trinomialLeafAlpha` and `trinomialLeafBeta` are linearly
independent over `ℚ`. -/
theorem linearIndependent_trinomialLeafAlpha_trinomialLeafBeta {m₁ m₂ m₃ : Fin 3 → ℕ}
    (hdet : det3(m₁, m₂, m₃) ≠ 0) (l : TriLeaf(m₁, m₂, m₃)) :
    LinearIndependent ℚ ![fun s ↦ (trinomialLeafAlpha m₁ m₂ m₃ l s : ℚ),
      fun s ↦ (trinomialLeafBeta m₁ m₂ m₃ l s : ℚ)] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hrel : ∀ s, g 0 * (trinomialLeafAlpha m₁ m₂ m₃ l s : ℚ) +
      g 1 * (trinomialLeafBeta m₁ m₂ m₃ l s : ℚ) = 0 := fun s ↦ by
    simpa [Fin.sum_univ_two] using congrFun hg s
  let A : Matrix (Fin 3) (Fin 3) ℚ := of ![fun s ↦ (pullExp (leafMatrix _ l) m₁ s : ℚ),
    fun s ↦ (pullExp (leafMatrix _ l) m₂ s : ℚ), fun s ↦ (pullExp (leafMatrix _ l) m₃ s : ℚ)]
  have hAdet : A.det ≠ 0 := by
    let Mℤ := of ![fun r ↦ (m₁ r : ℤ), fun r ↦ (m₂ r : ℤ), fun r ↦ (m₃ r : ℤ)]
    rw [show A = (Int.castRingHom ℚ).mapMatrix (Mℤ * (leafMatrix _ l).map Int.ofNat) by
        ext a s; fin_cases a <;> simp [A, Mℤ, pullExp, vecMul, dotProduct, mul_comm],
      ← RingHom.map_det, Int.coe_castRingHom, Int.cast_ne_zero, det_mul, det_leafMatrix_int,
      mul_one]; exact hdet
  have hzero : ∀ w : Fin 3 → ℚ, w ᵥ* A = 0 → w = 0 := fun w hw ↦
    (smul_eq_zero.mp (show A.det • w = 0 by
      calc A.det • w = w ᵥ* (A.det • (1 : Matrix (Fin 3) (Fin 3) ℚ)) := by
              ext s; simp [vecMul, dotProduct, Matrix.one_apply, mul_comm]
        _ = (w ᵥ* A) ᵥ* A.adjugate := by rw [← mul_adjugate, vecMul_vecMul]
        _ = 0 := by rw [hw, zero_vecMul])).resolve_left hAdet
  have hw_ex : ∃ w : Fin 3 → ℚ, w ᵥ* A = 0 ∧
      ((w 1 = g 0 ∧ w 2 = g 1) ∨ (w 0 = g 0 ∧ w 2 = g 1) ∨ (w 0 = g 0 ∧ w 1 = g 1)) := by
    rcases trinomialLeaf_perm m₁ m₂ m₃ l with hp | hp | hp
    · refine ⟨![-g 0 - g 1, g 0, g 1], funext fun s ↦ ?_, Or.inl ⟨rfl, rfl⟩⟩
      simp [vecMul, dotProduct, Fin.sum_univ_three, A, (hp s).1, (hp s).2.1, (hp s).2.2]
      linarith [hrel s]
    · refine ⟨![g 0, -g 0 - g 1, g 1], funext fun s ↦ ?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      simp [vecMul, dotProduct, Fin.sum_univ_three, A, (hp s).1, (hp s).2.1, (hp s).2.2]
      linarith [hrel s]
    · refine ⟨![g 0, g 1, -g 0 - g 1], funext fun s ↦ ?_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      simp [vecMul, dotProduct, Fin.sum_univ_three, A, (hp s).1, (hp s).2.1, (hp s).2.2]
      linarith [hrel s]
  obtain ⟨w, hw, hcases⟩ := hw_ex; have hw0 := hzero w hw
  intro a; fin_cases a <;> rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp [← h0, ← h1, hw0]

/-- When `det [m₁, m₂, m₃] ≠ 0`, `trinomialLeafAlpha` is nonzero on every leaf. -/
theorem trinomialLeafAlpha_ne_zero {m₁ m₂ m₃ : Fin 3 → ℕ} (hdet : det3(m₁, m₂, m₃) ≠ 0)
    (l : TriLeaf(m₁, m₂, m₃)) : trinomialLeafAlpha m₁ m₂ m₃ l ≠ 0 := fun h0 ↦
  (linearIndependent_trinomialLeafAlpha_trinomialLeafBeta hdet l).ne_zero 0 (by ext s; simp [h0])

/-- When `det [m₁, m₂, m₃] ≠ 0`, `trinomialLeafBeta` is nonzero on every leaf. -/
theorem trinomialLeafBeta_ne_zero {m₁ m₂ m₃ : Fin 3 → ℕ} (hdet : det3(m₁, m₂, m₃) ≠ 0)
    (l : TriLeaf(m₁, m₂, m₃)) : trinomialLeafBeta m₁ m₂ m₃ l ≠ 0 := fun h0 ↦
  (linearIndependent_trinomialLeafAlpha_trinomialLeafBeta hdet l).ne_zero 1 (by ext s; simp [h0])

/-- When `det [m₁, m₂, m₃] ≠ 0`, `trinomialStrictTransform` evaluates to `1` at `0`. -/
theorem eval_zero_trinomialStrictTransform {R : Type*} [CommSemiring R]
    {m₁ m₂ m₃ : Fin 3 → ℕ} (hdet : det3(m₁, m₂, m₃) ≠ 0) (l : TriLeaf(m₁, m₂, m₃)) :
    eval (0 : Fin 3 → R) (trinomialStrictTransform R m₁ m₂ m₃ l) = 1 := by
  obtain ⟨s₁, hs₁⟩ := Function.ne_iff.mp (trinomialLeafAlpha_ne_zero hdet l)
  obtain ⟨s₂, hs₂⟩ := Function.ne_iff.mp (trinomialLeafBeta_ne_zero hdet l)
  rw [eval_trinomialStrictTransform, Finset.prod_eq_zero (Finset.mem_univ s₁) (zero_pow hs₁),
    Finset.prod_eq_zero (Finset.mem_univ s₂) (zero_pow hs₂)]; simp

/-- When `det [m₁, m₂, m₃] ≠ 0`, `trinomialStrictTransform` has constant coefficient `1`. -/
@[simp] theorem constantCoeff_trinomialStrictTransform {R : Type*} [CommSemiring R]
    {m₁ m₂ m₃ : Fin 3 → ℕ} (hdet : det3(m₁, m₂, m₃) ≠ 0) (l : TriLeaf(m₁, m₂, m₃)) :
    constantCoeff (trinomialStrictTransform R m₁ m₂ m₃ l) = 1 := by
  rw [← eval_zero, eval_zero_trinomialStrictTransform hdet l]

private lemma exists_minor_ne_zero {m₁ m₂ m₃ : Fin 3 → ℕ} (hdet : det3(m₁, m₂, m₃) ≠ 0)
    (l : TriLeaf(m₁, m₂, m₃)) : ∃ s₁ s₂ : Fin 3,
      trinomialLeafAlpha m₁ m₂ m₃ l s₁ * trinomialLeafBeta m₁ m₂ m₃ l s₂ ≠
        trinomialLeafAlpha m₁ m₂ m₃ l s₂ * trinomialLeafBeta m₁ m₂ m₃ l s₁ := by
  by_contra hall; push Not at hall
  obtain ⟨s₁, hs₁⟩ := Function.ne_iff.mp (trinomialLeafAlpha_ne_zero hdet l)
  have hli := Fintype.linearIndependent_iff.mp
    (linearIndependent_trinomialLeafAlpha_trinomialLeafBeta hdet l)
    ![(trinomialLeafBeta m₁ m₂ m₃ l s₁ : ℚ), -(trinomialLeafAlpha m₁ m₂ m₃ l s₁ : ℚ)]
  have h1 : -((trinomialLeafAlpha m₁ m₂ m₃ l s₁ : ℚ)) = 0 := hli (funext fun s₂ ↦ by
    have hm : (trinomialLeafAlpha m₁ m₂ m₃ l s₁ : ℚ) * (trinomialLeafBeta m₁ m₂ m₃ l s₂ : ℚ) =
        (trinomialLeafAlpha m₁ m₂ m₃ l s₂ : ℚ) * (trinomialLeafBeta m₁ m₂ m₃ l s₁ : ℚ) := by
      exact_mod_cast hall s₁ s₂
    simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]; linarith) 1
  exact hs₁ (Nat.cast_eq_zero.mp (neg_eq_zero.mp h1))

private lemma mul_eval_pderiv_monomial {R : Type*} [CommSemiring R] (γ : Fin 3 → ℕ)
    (u : Fin 3 → R) (s : Fin 3) :
    u s * eval u (pderiv s (∏ t : Fin 3, X t ^ γ t)) = (γ s : R) * ∏ t : Fin 3, u t ^ γ t := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s), Derivation.leibniz]
  have herase : ∀ S : Finset (Fin 3), s ∉ S →
      pderiv s (∏ t ∈ S, (X t : MvPolynomial (Fin 3) R) ^ γ t) = 0 := fun S hsS ↦ by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a B _ ih =>
      have has : a ≠ s := fun h ↦ hsS (h ▸ Finset.mem_cons_self a B)
      rw [Finset.prod_cons, Derivation.leibniz, ih fun h ↦ hsS (Finset.mem_cons_of_mem h),
        smul_zero, zero_add, Derivation.leibniz_pow, pderiv_X_of_ne has]; simp
  rw [herase _ (by simp), smul_zero, zero_add, Derivation.leibniz_pow, pderiv_X_self]
  simp only [smul_eq_mul, mul_one, map_mul, map_pow, eval_X, map_prod, nsmul_eq_mul, map_natCast]
  rcases Nat.eq_zero_or_pos (γ s) with h0 | hpos; · simp [h0]
  · rw [show u s * ((∏ x ∈ Finset.univ.erase s, u x ^ γ x) * ((γ s : R) * u s ^ (γ s - 1))) =
        (γ s : R) * ((u s * u s ^ (γ s - 1)) * ∏ x ∈ Finset.univ.erase s, u x ^ γ x) by ring,
      ← pow_succ', Nat.sub_add_cancel hpos,
      Finset.mul_prod_erase Finset.univ (fun t ↦ u t ^ γ t) (Finset.mem_univ s)]

/-- Over any characteristic-zero field `K`, if `det [m₁, m₂, m₃] ≠ 0`, then at every zero `u` of
`trinomialStrictTransform` some `s` has `u s ≠ 0` and `(∂_{X_s} trinomialStrictTransform)(u) ≠ 0`.
-/
theorem exists_ne_zero_eval_pderiv_trinomialStrictTransform {K : Type*} [Field K] [CharZero K]
    {m₁ m₂ m₃ : Fin 3 → ℕ} (hdet : det3(m₁, m₂, m₃) ≠ 0) (l : TriLeaf(m₁, m₂, m₃)) {u : Fin 3 → K}
    (hu : eval u (trinomialStrictTransform K m₁ m₂ m₃ l) = 0) :
    ∃ s : Fin 3, u s ≠ 0 ∧ eval u (pderiv s (trinomialStrictTransform K m₁ m₂ m₃ l)) ≠ 0 := by
  by_contra hnone; push Not at hnone
  set x : K := ∏ t, u t ^ trinomialLeafAlpha m₁ m₂ m₃ l t
  set y : K := ∏ t, u t ^ trinomialLeafBeta m₁ m₂ m₃ l t
  have hlog : ∀ s, (trinomialLeafAlpha m₁ m₂ m₃ l s : K) * x +
      (trinomialLeafBeta m₁ m₂ m₃ l s : K) * y = 0 := fun s ↦ by
    have hz : u s * eval u (pderiv s (trinomialStrictTransform K m₁ m₂ m₃ l)) = 0 := by
      by_cases hus : u s = 0 <;> simp [hus, hnone s]
    simpa [trinomialStrictTransform_def, mul_add, mul_eval_pderiv_monomial, x, y] using hz
  obtain ⟨s₁, s₂, hmin⟩ := exists_minor_ne_zero hdet l
  have hΔ : (trinomialLeafAlpha m₁ m₂ m₃ l s₁ : K) * (trinomialLeafBeta m₁ m₂ m₃ l s₂ : K) -
      (trinomialLeafAlpha m₁ m₂ m₃ l s₂ : K) * (trinomialLeafBeta m₁ m₂ m₃ l s₁ : K) ≠ 0 := by
    exact_mod_cast (fun h0 ↦ hmin (by exact_mod_cast sub_eq_zero.mp h0) :
      ((trinomialLeafAlpha m₁ m₂ m₃ l s₁ : ℤ) * (trinomialLeafBeta m₁ m₂ m₃ l s₂ : ℤ) -
        (trinomialLeafAlpha m₁ m₂ m₃ l s₂ : ℤ) * (trinomialLeafBeta m₁ m₂ m₃ l s₁ : ℤ)) ≠ 0)
  have hx : x = 0 := mul_left_cancel₀ hΔ (by
    rw [mul_zero]; linear_combination (trinomialLeafBeta m₁ m₂ m₃ l s₂ : K) * hlog s₁ -
      (trinomialLeafBeta m₁ m₂ m₃ l s₁ : K) * hlog s₂)
  have hy : y = 0 := mul_left_cancel₀ hΔ (by
    rw [mul_zero]; linear_combination -(trinomialLeafAlpha m₁ m₂ m₃ l s₂ : K) * hlog s₁ +
      (trinomialLeafAlpha m₁ m₂ m₃ l s₁ : K) * hlog s₂)
  rw [eval_trinomialStrictTransform] at hu; change 1 + x + y = 0 at hu; simp [hx, hy] at hu

/-- When `m₁, m₂, m₃` have positive weighted degree `D > 0`, every leaf `l` has at least one
active exceptional coordinate `0 < trinomialLeafMult m₁ m₂ m₃ l s`. -/
theorem nonempty_filter_trinomialLeafMult_pos {m₁ m₂ m₃ w : Fin 3 → ℕ} {D : ℕ}
    (hD : 0 < D) (hm₁ : ∑ r, w r * m₁ r = D) (hm₂ : ∑ r, w r * m₂ r = D)
    (hm₃ : ∑ r, w r * m₃ r = D) (l : TriLeaf(m₁, m₂, m₃)) :
    (Finset.univ.filter fun s : Fin 3 ↦ 0 < trinomialLeafMult m₁ m₂ m₃ l s).Nonempty := by
  have hsp : ∀ m : Fin 3 → ℕ, ∑ r, w r * m r = D → 0 < ∑ s, pullExp (leafMatrix _ l) m s :=
    fun m hm ↦ by
      have ⟨r₀, hr₀⟩ : ∃ r, 0 < m r := by
        by_contra h; push Not at h; simp [fun r ↦ Nat.eq_zero_of_le_zero (h r)] at hm; omega
      rw [show (∑ s, pullExp (leafMatrix _ l) m s) = ∑ r, (∑ s, leafMatrix _ l r s) * m r by
        simp only [pullExp, Finset.sum_mul]; exact Finset.sum_comm]
      exact lt_of_lt_of_le (Nat.mul_pos (row_sum_leafMatrix_pos _ l r₀) hr₀)
        (Finset.single_le_sum (f := fun r ↦ (∑ s, leafMatrix _ l r s) * m r)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r₀))
  have hNp : 0 < ∑ s, trinomialLeafMult m₁ m₂ m₃ l s := by
    rcases trinomialLeaf_perm m₁ m₂ m₃ l with hp | hp | hp
    · simpa [fun s ↦ (hp s).1] using hsp m₁ hm₁
    · simpa [fun s ↦ (hp s).1] using hsp m₂ hm₂
    · simpa [fun s ↦ (hp s).1] using hsp m₃ hm₃
  have ⟨s, hs⟩ : ∃ s, 0 < trinomialLeafMult m₁ m₂ m₃ l s := by
    by_contra h; push Not at h; simp [fun s ↦ Nat.eq_zero_of_le_zero (h s)] at hNp
  exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩

/-- If `(1, 1, 1) = c₁ m₁ + c₂ m₂ + c₃ m₃` with `c₁, c₂, c₃ ≥ 0` in `ℚ`, every active exceptional
divisor `(l, s)` has `(∑ r, w r) / D ≤ zetaPoleIndex (leafJacExp l s) (trinomialLeafMult l s)`. -/
theorem div_le_zetaPoleIndex_trinomialLeaf {m₁ m₂ m₃ w : Fin 3 → ℕ} {D : ℕ} (hD : 0 < D)
    (hm₁ : ∑ r, w r * m₁ r = D) (hm₂ : ∑ r, w r * m₂ r = D) (hm₃ : ∑ r, w r * m₃ r = D)
    {c₁ c₂ c₃ : ℚ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hcone : ∀ r : Fin 3, (1 : ℚ) = c₁ * (m₁ r : ℚ) + c₂ * (m₂ r : ℚ) + c₃ * (m₃ r : ℚ))
    (l : TriLeaf(m₁, m₂, m₃)) {s : Fin 3} (hs : 0 < trinomialLeafMult m₁ m₂ m₃ l s) :
    (∑ r : Fin 3, (w r : ℚ)) / (D : ℚ) ≤
      zetaPoleIndex (leafJacExp (trinomialResolutionTree m₁ m₂ m₃) l s : ℚ)
        (trinomialLeafMult m₁ m₂ m₃ l s : ℚ) := by
  have hDQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  have hpair : ∀ v : Fin 3 → ℕ, (∑ r, (v r : ℚ)) = c₁ * (∑ r, (v r * m₁ r : ℕ)) +
      c₂ * (∑ r, (v r * m₂ r : ℕ)) + c₃ * (∑ r, (v r * m₃ r : ℕ)) := fun v ↦ by
    have hp : ∀ r, (v r : ℚ) = c₁ * ((v r * m₁ r : ℕ) : ℚ) + c₂ * ((v r * m₂ r : ℕ) : ℚ) +
        c₃ * ((v r * m₃ r : ℕ) : ℚ) := fun r ↦ by
      push_cast; linear_combination (v r : ℚ) * hcone r
    simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]; push_cast; rfl
  rw [le_zetaPoleIndex_iff (by exact_mod_cast hs),
    show (∑ r, (w r : ℚ)) = (c₁ + c₂ + c₃) * (D : ℚ) by rw [hpair w, hm₁, hm₂, hm₃]; ring,
    mul_div_cancel_right₀ _ hDQ.ne',
    show (leafJacExp _ l s : ℚ) + 1 = ∑ r, (leafMatrix _ l r s : ℚ) by
      exact_mod_cast leafJacExp_add_one _ l s, hpair (fun r ↦ leafMatrix _ l r s)]
  have h1 : (trinomialLeafMult m₁ m₂ m₃ l s : ℚ) ≤ (∑ r, leafMatrix _ l r s * m₁ r : ℕ) := by
    exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)
  have h2 : (trinomialLeafMult m₁ m₂ m₃ l s : ℚ) ≤ (∑ r, leafMatrix _ l r s * m₂ r : ℕ) := by
    exact_mod_cast (min_le_left _ _).trans (min_le_right _ _)
  have h3 : (trinomialLeafMult m₁ m₂ m₃ l s : ℚ) ≤ (∑ r, leafMatrix _ l r s * m₃ r : ℕ) := by
    exact_mod_cast min_le_right _ _
  nlinarith

/-- Sharpness counterexample when `(1, 1, 1) ∈ Cone_{≥ 0}(m₁, m₂, m₃)` fails (`2 / 3 < 3 / 4`). -/
theorem exists_lt_zetaPoleIndex_trinomial_sharpness :
    let m₁ : Fin 3 → ℕ := ![4, 0, 0]; let m₂ : Fin 3 → ℕ := ![3, 1, 0]
    let m₃ : Fin 3 → ℕ := ![0, 0, 4]; let w : Fin 3 → ℕ := ![1, 1, 1]
    let v : Fin 3 → ℕ := ![1, 0, 1]
    det3(m₁, m₂, m₃) ≠ 0 ∧ (∀ r, 0 < w r) ∧ (∑ r, w r * m₁ r = 4) ∧ (∑ r, w r * m₂ r = 4) ∧
      (∑ r, w r * m₃ r = 4) ∧
      (¬ ∃ c₁ c₂ c₃ : ℚ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧
        ∀ r : Fin 3, (1 : ℚ) = c₁ * (m₁ r : ℚ) + c₂ * (m₂ r : ℚ) + c₃ * (m₃ r : ℚ)) ∧
      (∑ r, v r) - 1 = 1 ∧ min (min (∑ r, v r * m₁ r) (∑ r, v r * m₂ r)) (∑ r, v r * m₃ r) = 3 ∧
      zetaPoleIndex (1 : ℚ) 3 = 2 / 3 ∧ zetaPoleIndex 1 3 < (∑ r : Fin 3, (w r : ℚ)) / 4 := by
  refine ⟨by decide, fun r ↦ by fin_cases r <;> decide, by decide, by decide, by decide, ?_,
    by decide, by decide, by rw [zetaPoleIndex_def]; norm_num,
    by rw [zetaPoleIndex_def, Fin.sum_univ_three]; norm_num⟩
  rintro ⟨c₁, c₂, c₃, hc₁, _, _, hcone⟩; have h0 := hcone 0; have h1 := hcone 1
  simp only [cons_val_zero, cons_val_one, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at h0 h1
  linarith

/-- Attainment of `(∑ r, w r) / D` on some leaf `l₀` and central-fiber ray `s₀` (`V_{r, s₀} > 0`,
`α s₀ = β s₀ = 0`). -/
theorem exists_trinomialLeaf_zetaPoleIndex_eq {m₁ m₂ m₃ w : Fin 3 → ℕ} {D : ℕ}
    (hdet : det3(m₁, m₂, m₃) ≠ 0) (hw : ∀ r : Fin 3, 0 < w r) (hD : 0 < D)
    (hm₁ : ∑ r, w r * m₁ r = D) (hm₂ : ∑ r, w r * m₂ r = D) (hm₃ : ∑ r, w r * m₃ r = D) :
    ∃ (l₀ : TriLeaf(m₁, m₂, m₃)) (s₀ : Fin 3), 0 < trinomialLeafMult m₁ m₂ m₃ l₀ s₀ ∧
      (∀ r : Fin 3, 0 < leafMatrix (trinomialResolutionTree m₁ m₂ m₃) l₀ r s₀) ∧
      trinomialLeafAlpha m₁ m₂ m₃ l₀ s₀ = 0 ∧ trinomialLeafBeta m₁ m₂ m₃ l₀ s₀ = 0 ∧
      zetaPoleIndex (leafJacExp (trinomialResolutionTree m₁ m₂ m₃) l₀ s₀ : ℚ)
        (trinomialLeafMult m₁ m₂ m₃ l₀ s₀ : ℚ) = (∑ r : Fin 3, (w r : ℚ)) / (D : ℚ) := by
  obtain ⟨l₀, lam, hlam⟩ := exists_leaf_cone_combination (trinomialResolutionTree m₁ m₂ m₃) w
  have hp : ∀ m : Fin 3 → ℕ, ∑ r, w r * m r = D → ∑ s, lam s * pullExp (leafMatrix _ l₀) m s = D :=
    fun m hm ↦ by
      rw [← hm]; simp_rw [hlam, Finset.sum_mul, pullExp, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hp1 := hp m₁ hm₁; have hp2 := hp m₂ hm₂; have hp3 := hp m₃ hm₃
  have hαβ : (∑ s, lam s * trinomialLeafAlpha m₁ m₂ m₃ l₀ s) = 0 ∧
      (∑ s, lam s * trinomialLeafBeta m₁ m₂ m₃ l₀ s) = 0 := by
    rcases trinomialLeaf_perm m₁ m₂ m₃ l₀ with h | h | h <;>
      (simp_rw [fun s ↦ (h s).1, fun s ↦ (h s).2.1, fun s ↦ (h s).2.2, mul_add,
        Finset.sum_add_distrib] at hp1 hp2 hp3; omega)
  have ⟨s₀, hs₀⟩ : ∃ s₀, 0 < lam s₀ := by
    by_contra h; push Not at h; have hw0 := hw 0; rw [hlam 0] at hw0
    simp [fun s ↦ Nat.eq_zero_of_le_zero (h s)] at hw0
  have hz0 : ∀ γ : Fin 3 → ℕ, (∑ s, lam s * γ s) = 0 → γ s₀ = 0 := fun γ hγ ↦
    (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero (hγ ▸ Finset.single_le_sum
      (f := fun s ↦ lam s * γ s) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s₀)))).resolve_left
      hs₀.ne'
  have hα0 := hz0 _ hαβ.1; have hβ0 := hz0 _ hαβ.2
  have hMeq : pullExp (leafMatrix _ l₀) m₁ s₀ = trinomialLeafMult m₁ m₂ m₃ l₀ s₀ ∧
      pullExp (leafMatrix _ l₀) m₂ s₀ = trinomialLeafMult m₁ m₂ m₃ l₀ s₀ ∧
      pullExp (leafMatrix _ l₀) m₃ s₀ = trinomialLeafMult m₁ m₂ m₃ l₀ s₀ := by
    rcases trinomialLeaf_perm m₁ m₂ m₃ l₀ with h | h | h
    · exact ⟨(h s₀).1, by rw [(h s₀).2.1, hα0, add_zero], by rw [(h s₀).2.2, hβ0, add_zero]⟩
    · exact ⟨by rw [(h s₀).2.1, hα0, add_zero], (h s₀).1, by rw [(h s₀).2.2, hβ0, add_zero]⟩
    · exact ⟨by rw [(h s₀).2.1, hα0, add_zero], by rw [(h s₀).2.2, hβ0, add_zero], (h s₀).1⟩
  let Aℤ := of ![fun r ↦ (m₁ r : ℤ), fun r ↦ (m₂ r : ℤ), fun r ↦ (m₃ r : ℤ)]
  let diff : Fin 3 → ℤ := fun r ↦
    (D : ℤ) * (leafMatrix _ l₀ r s₀ : ℤ) - (trinomialLeafMult m₁ m₂ m₃ l₀ s₀ : ℤ) * (w r : ℤ)
  have hmul : Aℤ *ᵥ diff = 0 := by
    have hrow : ∀ m : Fin 3 → ℕ, ∑ r, w r * m r = D →
        pullExp (leafMatrix _ l₀) m s₀ = trinomialLeafMult m₁ m₂ m₃ l₀ s₀ →
        ∑ r : Fin 3, (m r : ℤ) * diff r = 0 := fun m hm hpm ↦ by
      have hd : (D : ℤ) = ∑ r, (w r : ℤ) * (m r : ℤ) := by exact_mod_cast hm.symm
      have hn : (trinomialLeafMult m₁ m₂ m₃ l₀ s₀ : ℤ) =
          ∑ r, (leafMatrix _ l₀ r s₀ : ℤ) * (m r : ℤ) := by exact_mod_cast hpm.symm
      simp only [diff, hd, hn, Fin.sum_univ_three]; ring
    ext a; fin_cases a
    · exact hrow m₁ hm₁ hMeq.1
    · exact hrow m₂ hm₂ hMeq.2.1
    · exact hrow m₃ hm₃ hMeq.2.2
  have hdiff : diff = 0 := (smul_eq_zero.mp (show Aℤ.det • diff = 0 by
    calc Aℤ.det • diff = (Aℤ.det • (1 : Matrix (Fin 3) (Fin 3) ℤ)) *ᵥ diff := by simp
      _ = Aℤ.adjugate *ᵥ (Aℤ *ᵥ diff) := by rw [← adjugate_mul, mulVec_mulVec]
      _ = 0 := by rw [hmul, mulVec_zero])).resolve_left hdet
  have hprop : ∀ r, D * leafMatrix _ l₀ r s₀ = trinomialLeafMult m₁ m₂ m₃ l₀ s₀ * w r :=
    fun r ↦ by exact_mod_cast sub_eq_zero.mp (congrFun hdiff r)
  have hNp : 0 < trinomialLeafMult m₁ m₂ m₃ l₀ s₀ := by
    have hcol := col_sum_leafMatrix_pos _ l₀ s₀
    have ⟨r, hr⟩ : ∃ r, 0 < leafMatrix (trinomialResolutionTree m₁ m₂ m₃) l₀ r s₀ := by
      by_contra h; push Not at h; simp [fun r ↦ Nat.eq_zero_of_le_zero (h r)] at hcol
    exact Nat.pos_of_mul_pos_right (hprop r ▸ Nat.mul_pos hD hr)
  refine ⟨l₀, s₀, hNp,
    fun r ↦ Nat.pos_of_mul_pos_left ((hprop r).symm ▸ Nat.mul_pos hNp (hw r)), hα0, hβ0, ?_⟩
  have hsum : (D : ℚ) * ((leafJacExp (trinomialResolutionTree m₁ m₂ m₃) l₀ s₀ : ℚ) + 1) =
      (trinomialLeafMult m₁ m₂ m₃ l₀ s₀ : ℚ) * ∑ r, (w r : ℚ) := by
    exact_mod_cast (show D * (leafJacExp _ l₀ s₀ + 1) = trinomialLeafMult m₁ m₂ m₃ l₀ s₀ * ∑ r, w r
      by rw [leafJacExp_add_one, Finset.mul_sum, Finset.mul_sum]
         exact Finset.sum_congr rfl fun r _ ↦ hprop r)
  rw [zetaPoleIndex_def,
    div_eq_div_iff (Nat.cast_ne_zero.mpr hNp.ne') (Nat.cast_ne_zero.mpr hD.ne')]; linarith

private lemma central_fiber_eval {R : Type*} [CommSemiring R] {m₁ m₂ m₃ : Fin 3 → ℕ}
    {l₀ : TriLeaf(m₁, m₂, m₃)} {s₀ t₁ t₂ : Fin 3} (hvpos : ∀ r, 0 < leafMatrix _ l₀ r s₀)
    (ht10 : t₁ ≠ s₀) (ht20 : t₂ ≠ s₀) (ht12 : t₁ ≠ t₂)
    (hα0 : trinomialLeafAlpha m₁ m₂ m₃ l₀ s₀ = 0) (hβ0 : trinomialLeafBeta m₁ m₂ m₃ l₀ s₀ = 0)
    (z₁ z₂ : R) :
    let p : Fin 3 → R := fun s ↦ if s = t₁ then z₁ else if s = t₂ then z₂ else 0
    leafChartMap _ l₀ p = 0 ∧ eval p (trinomialStrictTransform R m₁ m₂ m₃ l₀) =
      1 + z₁ ^ trinomialLeafAlpha m₁ m₂ m₃ l₀ t₁ * z₂ ^ trinomialLeafAlpha m₁ m₂ m₃ l₀ t₂ +
        z₁ ^ trinomialLeafBeta m₁ m₂ m₃ l₀ t₁ * z₂ ^ trinomialLeafBeta m₁ m₂ m₃ l₀ t₂ := by
  intro p
  have huniv : (Finset.univ : Finset (Fin 3)) = {s₀, t₁, t₂} := by
    ext s; fin_cases s₀ <;> fin_cases t₁ <;> fin_cases t₂ <;> fin_cases s <;> simp_all
  have hpr : ∀ γ : Fin 3 → ℕ, γ s₀ = 0 → (∏ s, p s ^ γ s) = z₁ ^ γ t₁ * z₂ ^ γ t₂ := fun γ hγ ↦ by
    rw [huniv, Finset.prod_insert (by simp [ht10.symm, ht20.symm]),
      Finset.prod_insert (by simp [ht12]), Finset.prod_singleton]
    simp [p, ht10.symm, ht20.symm, ht12.symm, hγ]
  exact ⟨funext fun r ↦ by
      rw [leafChartMap_def, Pi.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ s₀)
        (by simp [p, ht10.symm, ht20.symm, zero_pow (hvpos r).ne']),
    by rw [eval_trinomialStrictTransform, hpr _ hα0, hpr _ hβ0]⟩

private lemma cramer_two {K : Type*} [Field K] {a₁ a₂ b₁ b₂ : K} (hΔ : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (L₁ L₂ : K) : let u₁ := (b₂ * L₁ - a₂ * L₂) / (a₁ * b₂ - a₂ * b₁)
    let u₂ := (a₁ * L₂ - b₁ * L₁) / (a₁ * b₂ - a₂ * b₁)
    a₁ * u₁ + a₂ * u₂ = L₁ ∧ b₁ * u₁ + b₂ * u₂ = L₂ := by
  dsimp only; exact ⟨(show _ = L₁ * ((a₁ * b₂ - a₂ * b₁) / (a₁ * b₂ - a₂ * b₁)) by ring).trans
    (by rw [div_self hΔ, mul_one]),
    (show _ = L₂ * ((a₁ * b₂ - a₂ * b₁) / (a₁ * b₂ - a₂ * b₁)) by ring).trans
      (by rw [div_self hΔ, mul_one])⟩

/-- Over `ℂ`, under the hypotheses of `exists_trinomialLeaf_zetaPoleIndex_eq`, some leaf `l₀` and
central-fiber point `p` satisfy `leafChartMap l₀ p = 0` and `(trinomialStrictTransform ℂ)(p) = 0`.
-/
theorem exists_leaf_eval_trinomialStrictTransform_complex_eq_zero {m₁ m₂ m₃ w : Fin 3 → ℕ} {D : ℕ}
    (hdet : det3(m₁, m₂, m₃) ≠ 0) (hw : ∀ r : Fin 3, 0 < w r) (hD : 0 < D)
    (hm₁ : ∑ r, w r * m₁ r = D) (hm₂ : ∑ r, w r * m₂ r = D) (hm₃ : ∑ r, w r * m₃ r = D) :
    ∃ (l₀ : TriLeaf(m₁, m₂, m₃)) (p : Fin 3 → ℂ),
      leafChartMap (trinomialResolutionTree m₁ m₂ m₃) l₀ p = 0 ∧
        eval p (trinomialStrictTransform ℂ m₁ m₂ m₃ l₀) = 0 := by
  obtain ⟨l₀, s₀, _, hvpos, hα0, hβ0, _⟩ :=
    exists_trinomialLeaf_zetaPoleIndex_eq hdet hw hD hm₁ hm₂ hm₃
  obtain ⟨t₁, t₂, hmin⟩ := exists_minor_ne_zero hdet l₀
  let a₁ := trinomialLeafAlpha m₁ m₂ m₃ l₀ t₁; let a₂ := trinomialLeafAlpha m₁ m₂ m₃ l₀ t₂
  let b₁ := trinomialLeafBeta m₁ m₂ m₃ l₀ t₁; let b₂ := trinomialLeafBeta m₁ m₂ m₃ l₀ t₂
  have hΔ : (a₁ : ℂ) * b₂ - (a₂ : ℂ) * b₁ ≠ 0 := by
    exact_mod_cast (fun h0 ↦ hmin (by exact_mod_cast sub_eq_zero.mp h0) :
      ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁) ≠ 0)
  let w₀ : ℂ := -(Real.log 2 : ℂ) + (Real.pi : ℂ) * Complex.I
  have hexp : Complex.exp w₀ = -1 / 2 := by
    rw [Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
      Real.exp_log two_pos]; push_cast; ring
  obtain ⟨hl1, hl2⟩ := cramer_two hΔ w₀ w₀
  have ht10 : t₁ ≠ s₀ := fun h ↦ hmin (by rw [h, hα0, hβ0]; simp)
  have ht20 : t₂ ≠ s₀ := fun h ↦ hmin (by rw [h, hα0, hβ0]; simp)
  obtain ⟨hp0, hpeval⟩ := central_fiber_eval hvpos ht10 ht20 (fun h ↦ hmin (by rw [h])) hα0 hβ0
    (Complex.exp (((b₂ : ℂ) * w₀ - (a₂ : ℂ) * w₀) / ((a₁ : ℂ) * b₂ - (a₂ : ℂ) * b₁)))
    (Complex.exp (((a₁ : ℂ) * w₀ - (b₁ : ℂ) * w₀) / ((a₁ : ℂ) * b₂ - (a₂ : ℂ) * b₁)))
  refine ⟨l₀, _, hp0, ?_⟩
  rw [hpeval, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, hl1,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, hl2, hexp]; ring

/-- Over `ℝ`, if all entries of `m₁, m₂, m₃` are even, `trinomialStrictTransform ℝ` is `≥ 1`
everywhere on every leaf. -/
theorem one_le_eval_trinomialStrictTransform_real_of_even {m₁ m₂ m₃ : Fin 3 → ℕ}
    (heven : ∀ r : Fin 3, Even (m₁ r) ∧ Even (m₂ r) ∧ Even (m₃ r))
    (l : TriLeaf(m₁, m₂, m₃)) (u : Fin 3 → ℝ) :
    1 ≤ eval u (trinomialStrictTransform ℝ m₁ m₂ m₃ l) := by
  have hp_ev : ∀ m : Fin 3 → ℕ, (∀ r, Even (m r)) → ∀ s, Even (pullExp (leafMatrix _ l) m s) :=
    fun m hm s ↦ by
      rw [pullExp, Fin.sum_univ_three]
      exact (((hm 0).mul_left _).add ((hm 1).mul_left _)).add ((hm 2).mul_left _)
  have hev_add : ∀ {n c : ℕ}, Even n → Even (n + c) → Even c := by
    rintro n c ⟨k₁, rfl⟩ ⟨k₂, hk⟩; exact ⟨k₂ - k₁, by omega⟩
  have hαβ : ∀ s, Even (trinomialLeafAlpha m₁ m₂ m₃ l s) ∧
      Even (trinomialLeafBeta m₁ m₂ m₃ l s) := fun s ↦ by
    have e1 := hp_ev m₁ (fun r ↦ (heven r).1) s; have e2 := hp_ev m₂ (fun r ↦ (heven r).2.1) s
    have e3 := hp_ev m₃ (fun r ↦ (heven r).2.2) s
    rcases trinomialLeaf_perm m₁ m₂ m₃ l with hp | hp | hp
    · rw [(hp s).1] at e1; rw [(hp s).2.1] at e2; rw [(hp s).2.2] at e3
      exact ⟨hev_add e1 e2, hev_add e1 e3⟩
    · rw [(hp s).1] at e2; rw [(hp s).2.1] at e1; rw [(hp s).2.2] at e3
      exact ⟨hev_add e2 e1, hev_add e2 e3⟩
    · rw [(hp s).1] at e3; rw [(hp s).2.1] at e1; rw [(hp s).2.2] at e2
      exact ⟨hev_add e3 e1, hev_add e3 e2⟩
  rw [eval_trinomialStrictTransform]
  linarith [Finset.prod_nonneg fun s (_ : s ∈ Finset.univ) ↦ (hαβ s).1.pow_nonneg (u s),
    Finset.prod_nonneg fun s (_ : s ∈ Finset.univ) ↦ (hαβ s).2.pow_nonneg (u s)]

private lemma exists_odd_alpha_beta {m₁ m₂ m₃ : Fin 3 → ℕ}
    (hmod : (∃ r, m₁ r % 2 ≠ m₂ r % 2) ∨ ∃ r, m₁ r % 2 ≠ m₃ r % 2) (l : TriLeaf(m₁, m₂, m₃)) :
    (∃ s, Odd (trinomialLeafAlpha m₁ m₂ m₃ l s)) ∨ ∃ s, Odd (trinomialLeafBeta m₁ m₂ m₃ l s) := by
  by_contra hnot; push Not at hnot
  have hMmod : ∀ s, pullExp (leafMatrix _ l) m₁ s % 2 = pullExp (leafMatrix _ l) m₂ s % 2 ∧
      pullExp (leafMatrix _ l) m₁ s % 2 = pullExp (leafMatrix _ l) m₃ s % 2 := fun s ↦ by
    obtain ⟨k₁, hk₁⟩ := hnot.1 s
    obtain ⟨k₂, hk₂⟩ := hnot.2 s
    rcases trinomialLeaf_perm m₁ m₂ m₃ l with hp | hp | hp <;>
      (have := (hp s).1; have := (hp s).2.1; have := (hp s).2.2; omega)
  let Vℤ : Matrix (Fin 3) (Fin 3) ℤ := (leafMatrix _ l).map Int.ofNat
  have hcong : ∀ a b : Fin 3 → ℕ,
      (∀ s, pullExp (leafMatrix _ l) a s % 2 = pullExp (leafMatrix _ l) b s % 2) →
      ∀ r, a r % 2 = b r % 2 := fun a b hab r ↦ by
    let d : Fin 3 → ℤ := fun t ↦ (a t : ℤ) - (b t : ℤ)
    have hdV : ∀ s, (2 : ℤ) ∣ (d ᵥ* Vℤ) s := fun s ↦ by
      rw [show (d ᵥ* Vℤ) s = (pullExp (leafMatrix _ l) a s : ℤ) - (pullExp (leafMatrix _ l) b s : ℤ)
        by simp [d, Vℤ, vecMul, dotProduct, pullExp, sub_mul, Finset.sum_sub_distrib, mul_comm]]
      have := hab s; omega
    have hdr : d r = ∑ s, (d ᵥ* Vℤ) s * Vℤ.adjugate s r := by
      change d r = ((d ᵥ* Vℤ) ᵥ* Vℤ.adjugate) r
      rw [vecMul_vecMul, mul_adjugate, det_leafMatrix_int, one_smul, vecMul_one]
    have hdvd : (2 : ℤ) ∣ d r := hdr ▸ Finset.dvd_sum fun s _ ↦ dvd_mul_of_dvd_left (hdV s) _
    dsimp [d] at hdvd; omega
  rcases hmod with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact hr (hcong m₁ m₂ (fun s ↦ (hMmod s).1) r)
  · exact hr (hcong m₁ m₃ (fun s ↦ (hMmod s).2) r)

/-- Over `ℝ`, when `m₁, m₂, m₃` are not all congruent mod `2` (under the weighted nondegeneracy
hypotheses), some leaf `l₀` has a real central-fiber zero of `trinomialStrictTransform`. -/
theorem exists_leaf_eval_trinomialStrictTransform_real_eq_zero_of_mod_two_ne
    {m₁ m₂ m₃ w : Fin 3 → ℕ} {D : ℕ} (hdet : det3(m₁, m₂, m₃) ≠ 0) (hw : ∀ r : Fin 3, 0 < w r)
    (hD : 0 < D) (hm₁ : ∑ r, w r * m₁ r = D) (hm₂ : ∑ r, w r * m₂ r = D)
    (hm₃ : ∑ r, w r * m₃ r = D) (hmod : (∃ r, m₁ r % 2 ≠ m₂ r % 2) ∨ ∃ r, m₁ r % 2 ≠ m₃ r % 2) :
    ∃ (l₀ : TriLeaf(m₁, m₂, m₃)) (p : Fin 3 → ℝ),
      leafChartMap (trinomialResolutionTree m₁ m₂ m₃) l₀ p = 0 ∧
        eval p (trinomialStrictTransform ℝ m₁ m₂ m₃ l₀) = 0 := by
  obtain ⟨l₀, s₀, _, hvpos, hα0, hβ0, _⟩ :=
    exists_trinomialLeaf_zetaPoleIndex_eq hdet hw hD hm₁ hm₂ hm₃
  obtain ⟨t₁, t₂, hmin⟩ := exists_minor_ne_zero hdet l₀
  have ht10 : t₁ ≠ s₀ := fun h ↦ hmin (by rw [h, hα0, hβ0]; simp)
  have ht20 : t₂ ≠ s₀ := fun h ↦ hmin (by rw [h, hα0, hβ0]; simp)
  have ht12 : t₁ ≠ t₂ := fun h ↦ hmin (by rw [h])
  let a₁ := trinomialLeafAlpha m₁ m₂ m₃ l₀ t₁; let a₂ := trinomialLeafAlpha m₁ m₂ m₃ l₀ t₂
  let b₁ := trinomialLeafBeta m₁ m₂ m₃ l₀ t₁; let b₂ := trinomialLeafBeta m₁ m₂ m₃ l₀ t₂
  have hodd : Odd a₁ ∨ Odd a₂ ∨ Odd b₁ ∨ Odd b₂ := by
    have huniv : ∀ s : Fin 3, s = s₀ ∨ s = t₁ ∨ s = t₂ := fun s ↦ by
      fin_cases s₀ <;> fin_cases t₁ <;> fin_cases t₂ <;> fin_cases s <;> simp_all
    rcases exists_odd_alpha_beta hmod l₀ with ⟨s, hs⟩ | ⟨s, hs⟩ <;>
      rcases huniv s with rfl | rfl | rfl
    · rw [hα0] at hs; exact absurd hs (by decide)
    · exact Or.inl hs
    · exact Or.inr (Or.inl hs)
    · rw [hβ0] at hs; exact absurd hs (by decide)
    · exact Or.inr (Or.inr (Or.inl hs))
    · exact Or.inr (Or.inr (Or.inr hs))
  have ⟨ε₁, ε₂, Lα, Lβ, hL⟩ : ∃ ε₁ ε₂ Lα Lβ : ℝ,
      1 + (ε₁ ^ a₁ * ε₂ ^ a₂) * Real.exp Lα + (ε₁ ^ b₁ * ε₂ ^ b₂) * Real.exp Lβ = 0 := by
    have ⟨ε₁, ε₂, sα, sβ, h1, h2, hcs⟩ : ∃ ε₁ ε₂ sα sβ : ℝ,
        ε₁ ^ a₁ * ε₂ ^ a₂ = sα ∧ ε₁ ^ b₁ * ε₂ ^ b₂ = sβ ∧
        ((sα = 1 ∧ sβ = -1) ∨ (sα = -1 ∧ sβ = 1) ∨ (sα = -1 ∧ sβ = -1)) := by
      rcases hodd with ho | ho | ho | ho
      · rcases neg_one_pow_eq_or ℝ b₁ with h | h
        · exact ⟨-1, 1, -1, 1, by simp [ho.neg_one_pow], by simp [h], Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨-1, 1, -1, -1, by simp [ho.neg_one_pow], by simp [h], Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · rcases neg_one_pow_eq_or ℝ b₂ with h | h
        · exact ⟨1, -1, -1, 1, by simp [ho.neg_one_pow], by simp [h], Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨1, -1, -1, -1, by simp [ho.neg_one_pow], by simp [h], Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · rcases neg_one_pow_eq_or ℝ a₁ with h | h
        · exact ⟨-1, 1, 1, -1, by simp [h], by simp [ho.neg_one_pow], Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨-1, 1, -1, -1, by simp [h], by simp [ho.neg_one_pow], Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · rcases neg_one_pow_eq_or ℝ a₂ with h | h
        · exact ⟨1, -1, 1, -1, by simp [h], by simp [ho.neg_one_pow], Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨1, -1, -1, -1, by simp [h], by simp [ho.neg_one_pow], Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ε₁, ε₂, 0, Real.log 2, by rw [h1, h2, Real.exp_zero, Real.exp_log two_pos]; ring⟩
    · exact ⟨ε₁, ε₂, Real.log 2, 0, by rw [h1, h2, Real.exp_log two_pos, Real.exp_zero]; ring⟩
    · exact ⟨ε₁, ε₂, -Real.log 2, -Real.log 2,
        by rw [h1, h2, Real.exp_neg, Real.exp_log two_pos]; ring⟩
  have hΔ : (a₁ : ℝ) * b₂ - (a₂ : ℝ) * b₁ ≠ 0 := by
    exact_mod_cast (fun h0 ↦ hmin (by exact_mod_cast sub_eq_zero.mp h0) :
      ((a₁ : ℤ) * b₂ - (a₂ : ℤ) * b₁) ≠ 0)
  obtain ⟨hl1, hl2⟩ := cramer_two hΔ Lα Lβ
  set u₁ := ((b₂ : ℝ) * Lα - (a₂ : ℝ) * Lβ) / ((a₁ : ℝ) * b₂ - (a₂ : ℝ) * b₁)
  set u₂ := ((a₁ : ℝ) * Lβ - (b₁ : ℝ) * Lα) / ((a₁ : ℝ) * b₂ - (a₂ : ℝ) * b₁)
  obtain ⟨hp0, hpeval⟩ := central_fiber_eval hvpos ht10 ht20 ht12 hα0 hβ0
    (ε₁ * Real.exp u₁) (ε₂ * Real.exp u₂)
  refine ⟨l₀, _, hp0, ?_⟩
  rw [hpeval, mul_pow, mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  calc 1 + ε₁ ^ a₁ * Real.exp (a₁ * u₁) * (ε₂ ^ a₂ * Real.exp (a₂ * u₂)) +
          ε₁ ^ b₁ * Real.exp (b₁ * u₁) * (ε₂ ^ b₂ * Real.exp (b₂ * u₂))
      = 1 + (ε₁ ^ a₁ * ε₂ ^ a₂) * (Real.exp (a₁ * u₁) * Real.exp (a₂ * u₂)) +
          (ε₁ ^ b₁ * ε₂ ^ b₂) * (Real.exp (b₁ * u₁) * Real.exp (b₂ * u₂)) := by ring
    _ = 0 := by rw [← Real.exp_add, ← Real.exp_add, hl1, hl2, hL]

end TrinomialResolution

/-! ### Section 2: Specialization to ADE Du Val Singularities -/

section DuValResolution

/-- First trinomial exponent vector `![2, 0, 0]` of a Du Val surface polynomial. -/
def duValExp1 : AffineDynkinType → Fin 3 → ℕ := fun _ ↦ ![2, 0, 0]

theorem duValExp1_def (t : AffineDynkinType) : duValExp1 t = ![2, 0, 0] := by rfl

@[simp] theorem duValExp1_apply (t : AffineDynkinType) : duValExp1 t = ![2, 0, 0] := by rfl

/-- Second trinomial exponent vector of a Du Val surface polynomial. -/
def duValExp2 : AffineDynkinType → Fin 3 → ℕ
  | .A _ => ![0, 2, 0] | .D _ => ![0, 2, 1] | .E6 | .E7 | .E8 => ![0, 3, 0]

theorem duValExp2_def (t : AffineDynkinType) : duValExp2 t = match t with
  | .A _ => ![0, 2, 0] | .D _ => ![0, 2, 1] | .E6 | .E7 | .E8 => ![0, 3, 0] := by rfl

@[simp] theorem duValExp2_A (n : ℕ) : duValExp2 (.A n) = ![0, 2, 0] := by rfl

@[simp] theorem duValExp2_D (n : ℕ) : duValExp2 (.D n) = ![0, 2, 1] := by rfl

@[simp] theorem duValExp2_E6 : duValExp2 .E6 = ![0, 3, 0] := by rfl

@[simp] theorem duValExp2_E7 : duValExp2 .E7 = ![0, 3, 0] := by rfl

@[simp] theorem duValExp2_E8 : duValExp2 .E8 = ![0, 3, 0] := by rfl

/-- Third trinomial exponent vector of a Du Val surface polynomial. -/
def duValExp3 : AffineDynkinType → Fin 3 → ℕ
  | .A n => ![0, 0, n + 1] | .D n => ![0, 0, n - 1]
  | .E6 => ![0, 0, 4] | .E7 => ![0, 1, 3] | .E8 => ![0, 0, 5]

theorem duValExp3_def (t : AffineDynkinType) : duValExp3 t = match t with
  | .A n => ![0, 0, n + 1] | .D n => ![0, 0, n - 1]
  | .E6 => ![0, 0, 4] | .E7 => ![0, 1, 3] | .E8 => ![0, 0, 5] := by rfl

@[simp] theorem duValExp3_A (n : ℕ) : duValExp3 (.A n) = ![0, 0, n + 1] := by rfl

@[simp] theorem duValExp3_D (n : ℕ) : duValExp3 (.D n) = ![0, 0, n - 1] := by rfl

@[simp] theorem duValExp3_E6 : duValExp3 .E6 = ![0, 0, 4] := by rfl

@[simp] theorem duValExp3_E7 : duValExp3 .E7 = ![0, 1, 3] := by rfl

@[simp] theorem duValExp3_E8 : duValExp3 .E8 = ![0, 0, 5] := by rfl

/-- The trinomial of `(duValExp1 t, duValExp2 t, duValExp3 t)` equals `duValPoly R t`. -/
theorem trinomialPoly_duValExp_eq_duValPoly (R : Type*) [CommSemiring R]
    (t : AffineDynkinType) : trinomialPoly R (duValExp1 t) (duValExp2 t) (duValExp3 t) =
      duValPoly R t := by
  rw [trinomialPoly_def]
  cases t <;> simp [duValPoly_A, duValPoly_D, duValPoly_E6, duValPoly_E7, duValPoly_E8,
    Fin.prod_univ_three]

private lemma det_duValExp_ne_zero {t : AffineDynkinType} (ht : t.Valid) :
    (of ![fun r ↦ (duValExp1 t r : ℤ), fun r ↦ (duValExp2 t r : ℤ),
      fun r ↦ (duValExp3 t r : ℤ)]).det ≠ 0 := by
  rw [det_fin_three]
  cases t with | A n | D n => simp at ht ⊢; omega | E6 | E7 | E8 => simp

private lemma sum_duValWeights_duValExp {t : AffineDynkinType} (ht : t.Valid) :
    (∑ r, duValWeights t r * duValExp1 t r = duValWeightedDeg t) ∧
      (∑ r, duValWeights t r * duValExp2 t r = duValWeightedDeg t) ∧
      (∑ r, duValWeights t r * duValExp3 t r = duValWeightedDeg t) := by
  simp only [Fin.sum_univ_three]
  cases t with | A n => simp; ring | D n => simp at ht ⊢; omega | E6 | E7 | E8 => simp

private lemma exists_cone_duValExp {t : AffineDynkinType} (ht : t.Valid) :
    ∃ c₁ c₂ c₃ : ℚ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ ∀ r : Fin 3, (1 : ℚ) =
      c₁ * (duValExp1 t r : ℚ) + c₂ * (duValExp2 t r : ℚ) + c₃ * (duValExp3 t r : ℚ) := by
  cases t with
  | A n => refine ⟨1 / 2, 1 / 2, 1 / (n + 1), by norm_num, by norm_num, by positivity, fun r ↦ ?_⟩
           have : ((n : ℚ) + 1) ≠ 0 := by positivity
           fin_cases r <;> simp; field_simp
  | D n => simp only [AffineDynkinType.valid_D] at ht
           have hn : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < n - 1)
           refine ⟨1 / 2, 1 / 2, 1 / (2 * ((n - 1 : ℕ) : ℚ)), by norm_num, by norm_num,
             by positivity, fun r ↦ ?_⟩
           fin_cases r <;> simp; have := hn.ne'; field_simp; ring
  | E6 => exact ⟨1 / 2, 1 / 3, 1 / 4, by norm_num, by norm_num, by norm_num, fun r ↦ by
      fin_cases r <;> simp⟩
  | E7 => exact ⟨1 / 2, 2 / 9, 1 / 3, by norm_num, by norm_num, by norm_num, fun r ↦ by
      fin_cases r <;> simp; norm_num⟩
  | E8 => exact ⟨1 / 2, 1 / 3, 1 / 5, by norm_num, by norm_num, by norm_num, fun r ↦ by
      fin_cases r <;> simp⟩

/-- Binary axis-blowup resolution tree of the canonical Du Val polynomial of type `t`. -/
@[expose] def duValResolutionTree (t : AffineDynkinType) : AxisBlowupTree 3 :=
  trinomialResolutionTree (duValExp1 t) (duValExp2 t) (duValExp3 t)

theorem duValResolutionTree_def (t : AffineDynkinType) :
    duValResolutionTree t = trinomialResolutionTree (duValExp1 t) (duValExp2 t) (duValExp3 t) := by
  rfl

local notation "DVLeaf(" t ")" => AxisBlowupLeaf (duValResolutionTree t)

/-- Exceptional divisor multiplicity vector `N_ℓ` on leaf `l` of `duValResolutionTree t`. -/
def duValLeafMult (t : AffineDynkinType) (l : DVLeaf(t)) : Fin 3 → ℕ :=
  trinomialLeafMult (duValExp1 t) (duValExp2 t) (duValExp3 t) l

theorem duValLeafMult_def (t : AffineDynkinType) (l : DVLeaf(t)) :
    duValLeafMult t l = trinomialLeafMult (duValExp1 t) (duValExp2 t) (duValExp3 t) l := by rfl

/-- Strict-transform polynomial of `duValPoly R t` on leaf `l` of `duValResolutionTree t`. -/
noncomputable def duValStrictTransform (R : Type*) [CommSemiring R] (t : AffineDynkinType)
    (l : DVLeaf(t)) : MvPolynomial (Fin 3) R :=
  trinomialStrictTransform R (duValExp1 t) (duValExp2 t) (duValExp3 t) l

theorem duValStrictTransform_def (R : Type*) [CommSemiring R] (t : AffineDynkinType)
    (l : DVLeaf(t)) : duValStrictTransform R t l =
      trinomialStrictTransform R (duValExp1 t) (duValExp2 t) (duValExp3 t) l := by rfl

@[simp] theorem eval_duValStrictTransform {R : Type*} [CommSemiring R] (t : AffineDynkinType)
    (l : DVLeaf(t)) (u : Fin 3 → R) : eval u (duValStrictTransform R t l) =
      eval u (trinomialStrictTransform R (duValExp1 t) (duValExp2 t) (duValExp3 t) l) := by
  rw [duValStrictTransform_def]

/-- For every valid Du Val type `t`, `duValStrictTransform R t l` evaluates to `1` at `0`. -/
theorem eval_zero_duValStrictTransform {R : Type*} [CommSemiring R] {t : AffineDynkinType}
    (ht : t.Valid) (l : DVLeaf(t)) : eval (0 : Fin 3 → R) (duValStrictTransform R t l) = 1 := by
  rw [eval_duValStrictTransform]
  exact eval_zero_trinomialStrictTransform (det_duValExp_ne_zero ht) l

/-- Normal-crossings monomial factorization of `duValPoly R t` on every leaf. -/
theorem leafChartEnd_duValPoly (R : Type*) [CommSemiring R] (t : AffineDynkinType)
    (l : DVLeaf(t)) : leafChartEnd R (duValResolutionTree t) l (duValPoly R t) =
      (∏ s, X s ^ duValLeafMult t l s) * duValStrictTransform R t l := by
  rw [← trinomialPoly_duValExp_eq_duValPoly, duValLeafMult_def, duValStrictTransform_def]
  exact leafChartEnd_trinomialPoly R (duValExp1 t) (duValExp2 t) (duValExp3 t) l

/-- Smoothness and hyperplane transversality of `duValStrictTransform K t l` in characteristic `0`.
-/
theorem exists_ne_zero_eval_pderiv_duValStrictTransform {K : Type*} [Field K] [CharZero K]
    {t : AffineDynkinType} (ht : t.Valid) (l : DVLeaf(t)) {u : Fin 3 → K}
    (hu : eval u (duValStrictTransform K t l) = 0) :
    ∃ s : Fin 3, u s ≠ 0 ∧ eval u (pderiv s (duValStrictTransform K t l)) ≠ 0 := by
  rw [eval_duValStrictTransform] at hu
  rw [duValStrictTransform_def]
  exact exists_ne_zero_eval_pderiv_trinomialStrictTransform (det_duValExp_ne_zero ht) l hu

/-- Every leaf `l` of a valid Du Val resolution tree has at least one active coordinate `s`. -/
theorem nonempty_filter_duValLeafMult_pos {t : AffineDynkinType} (ht : t.Valid) (l : DVLeaf(t)) :
    (Finset.univ.filter fun s : Fin 3 ↦ 0 < duValLeafMult t l s).Nonempty := by
  obtain ⟨h1, h2, h3⟩ := sum_duValWeights_duValExp ht
  exact nonempty_filter_trinomialLeafMult_pos (duValWeightedDeg_pos ht) h1 h2 h3 l

/-- Minimal exceptional pole index across leaves and active coordinates of `duValResolutionTree`. -/
def duValExceptionalMin (t : AffineDynkinType) (ht : t.Valid) : ℚ :=
  twoLevelZetaPoleMin Finset.univ Finset.univ_nonempty
    (fun l ↦ Finset.univ.filter fun s : Fin 3 ↦ 0 < duValLeafMult t l s)
    (fun l _ ↦ nonempty_filter_duValLeafMult_pos ht l)
    (fun l s ↦ (leafJacExp (duValResolutionTree t) l s : ℚ))
    (fun l s ↦ (duValLeafMult t l s : ℚ))

theorem duValExceptionalMin_def (t : AffineDynkinType) (ht : t.Valid) :
    duValExceptionalMin t ht = twoLevelZetaPoleMin Finset.univ Finset.univ_nonempty
      (fun l ↦ Finset.univ.filter fun s : Fin 3 ↦ 0 < duValLeafMult t l s)
      (fun l _ ↦ nonempty_filter_duValLeafMult_pos ht l)
      (fun l s ↦ (leafJacExp (duValResolutionTree t) l s : ℚ))
      (fun l s ↦ (duValLeafMult t l s : ℚ)) := by rfl

/-- `duValExceptionalMin t ht` bounds every active exceptional pole index from below. -/
theorem duValExceptionalMin_le {t : AffineDynkinType} (ht : t.Valid) (l : DVLeaf(t)) {s : Fin 3}
    (hs : 0 < duValLeafMult t l s) : duValExceptionalMin t ht ≤
      zetaPoleIndex (leafJacExp (duValResolutionTree t) l s : ℚ) (duValLeafMult t l s : ℚ) := by
  exact twoLevelZetaPoleMin_le _ _ _ _ _ _ (Finset.mem_univ l)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

/-- `q ≤ duValExceptionalMin t ht` iff `q` bounds every active exceptional pole index from below. -/
theorem le_duValExceptionalMin_iff {t : AffineDynkinType} (ht : t.Valid) {q : ℚ} :
    q ≤ duValExceptionalMin t ht ↔ ∀ (l : DVLeaf(t)) (s : Fin 3), 0 < duValLeafMult t l s →
      q ≤ zetaPoleIndex (leafJacExp (duValResolutionTree t) l s : ℚ)
        (duValLeafMult t l s : ℚ) := by
  rw [duValExceptionalMin_def, le_twoLevelZetaPoleMin_iff]
  exact ⟨fun h l s hs ↦ h l (Finset.mem_univ l) s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩),
    fun h l _ s hs ↦ h l s (Finset.mem_filter.mp hs).2⟩

/-- `duValExceptionalMin t ht` is attained at some leaf `l` and active coordinate `s`. -/
theorem exists_duValExceptionalMin_eq {t : AffineDynkinType} (ht : t.Valid) :
    ∃ (l : DVLeaf(t)) (s : Fin 3), 0 < duValLeafMult t l s ∧ duValExceptionalMin t ht =
      zetaPoleIndex (leafJacExp (duValResolutionTree t) l s : ℚ) (duValLeafMult t l s : ℚ) := by
  obtain ⟨l, _, s, hs, hEq⟩ := exists_twoLevelZetaPoleMin_eq Finset.univ Finset.univ_nonempty
    (fun l ↦ Finset.univ.filter fun s : Fin 3 ↦ 0 < duValLeafMult t l s)
    (fun l _ ↦ nonempty_filter_duValLeafMult_pos ht l)
    (fun l s ↦ (leafJacExp (duValResolutionTree t) l s : ℚ))
    (fun l s ↦ (duValLeafMult t l s : ℚ))
  exact ⟨l, s, (Finset.mem_filter.mp hs).2, hEq⟩

/-- For every valid Du Val type `t`, `duValExceptionalMin t ht = 1 + 1 / t.coxeterNumber`. -/
theorem duValExceptionalMin_eq_one_add_inv_coxeterNumber {t : AffineDynkinType} (ht : t.Valid) :
    duValExceptionalMin t ht = 1 + 1 / (t.coxeterNumber : ℚ) := by
  rw [← duValWeights_surfaceRatio_eq ht]
  obtain ⟨h1, h2, h3⟩ := sum_duValWeights_duValExp ht
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hcone⟩ := exists_cone_duValExp ht
  refine le_antisymm ?_ (le_duValExceptionalMin_iff ht |>.mpr fun l s hs ↦
    div_le_zetaPoleIndex_trinomialLeaf (duValWeightedDeg_pos ht) h1 h2 h3 hc₁ hc₂ hc₃ hcone l hs)
  obtain ⟨l₀, s₀, hs₀, _, _, _, hEq⟩ := exists_trinomialLeaf_zetaPoleIndex_eq
    (det_duValExp_ne_zero ht) (duValWeights_pos ht) (duValWeightedDeg_pos ht) h1 h2 h3
  exact (duValExceptionalMin_le ht l₀ hs₀).trans_eq hEq

/-- Every valid Du Val type satisfies `1 < duValExceptionalMin t ht`. -/
theorem one_lt_duValExceptionalMin {t : AffineDynkinType} (ht : t.Valid) :
    1 < duValExceptionalMin t ht := by
  rw [duValExceptionalMin_eq_one_add_inv_coxeterNumber ht, ← duValWeights_surfaceRatio_eq ht]
  exact one_lt_duValWeights_surfaceRatio ht

/-- Over `ℂ`, every valid Du Val type admits a central-fiber zero of `duValStrictTransform`. -/
theorem exists_leaf_eval_duValStrictTransform_complex_eq_zero {t : AffineDynkinType}
    (ht : t.Valid) : ∃ (l : DVLeaf(t)) (p : Fin 3 → ℂ),
      leafChartMap (duValResolutionTree t) l p = 0 ∧ eval p (duValStrictTransform ℂ t l) = 0 := by
  obtain ⟨h1, h2, h3⟩ := sum_duValWeights_duValExp ht
  obtain ⟨l, p, hp0, hpe⟩ := exists_leaf_eval_trinomialStrictTransform_complex_eq_zero
    (det_duValExp_ne_zero ht) (duValWeights_pos ht) (duValWeightedDeg_pos ht) h1 h2 h3
  exact ⟨l, p, hp0, (eval_duValStrictTransform t l p).trans hpe⟩

/-- Over `ℝ`, for odd `n`, `duValStrictTransform ℝ (.A n) l` is `≥ 1` everywhere on every leaf. -/
theorem one_le_eval_duValStrictTransform_real_A_odd {n : ℕ} (hn : Odd n)
    (l : DVLeaf(.A n)) (u : Fin 3 → ℝ) : 1 ≤ eval u (duValStrictTransform ℝ (.A n) l) := by
  rw [eval_duValStrictTransform]
  exact one_le_eval_trinomialStrictTransform_real_of_even (fun r ↦ by
    fin_cases r <;> simp [hn.add_odd odd_one]) l u

/-- Over `ℝ`, every valid Du Val type except `A n` with odd `n` admits a central-fiber zero of
`duValStrictTransform`. -/
theorem exists_leaf_eval_duValStrictTransform_real_eq_zero_of_not_A_odd
    {t : AffineDynkinType} (ht : t.Valid) (hnot : ¬ ∃ n, t = .A n ∧ Odd n) :
    ∃ (l : DVLeaf(t)) (p : Fin 3 → ℝ),
      leafChartMap (duValResolutionTree t) l p = 0 ∧ eval p (duValStrictTransform ℝ t l) = 0 := by
  obtain ⟨h1, h2, h3⟩ := sum_duValWeights_duValExp ht
  obtain ⟨l, p, hp0, hpe⟩ := exists_leaf_eval_trinomialStrictTransform_real_eq_zero_of_mod_two_ne
    (det_duValExp_ne_zero ht) (duValWeights_pos ht) (duValWeightedDeg_pos ht) h1 h2 h3 (by
      cases t with
      | A n =>
        obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp fun ho ↦ hnot ⟨n, rfl, ho⟩
        exact Or.inr ⟨2, by simp; omega⟩
      | D _ => exact Or.inl ⟨2, by simp⟩
      | E6 | E7 | E8 => exact Or.inl ⟨1, by simp⟩)
  exact ⟨l, p, hp0, (eval_duValStrictTransform t l p).trans hpe⟩

/-- Concrete non-vacuity and sharpness witnesses for `duValExceptionalMin`, real strict-transform
zeros vs positivity (`A 1` vs `E8`), and the non-cone trinomial sharpness counterexample. -/
theorem exists_nontrivial_axisBlowup_witnesses :
    duValExceptionalMin (.A 1) (by simp) = 3 / 2 ∧ duValExceptionalMin (.A 2) (by simp) = 4 / 3 ∧
      duValExceptionalMin (.D 4) (by simp) = 7 / 6 ∧ duValExceptionalMin .E6 (by simp) = 13 / 12 ∧
      duValExceptionalMin .E7 (by simp) = 19 / 18 ∧ duValExceptionalMin .E8 (by simp) = 31 / 30 ∧
      (∀ (l : DVLeaf(.A 1)) (u : Fin 3 → ℝ), 1 ≤ eval u (duValStrictTransform ℝ (.A 1) l)) ∧
      (∃ (l : DVLeaf(.E8)) (p : Fin 3 → ℝ),
        leafChartMap (duValResolutionTree .E8) l p = 0 ∧
          eval p (duValStrictTransform ℝ .E8 l) = 0) ∧
      zetaPoleIndex 1 3 < (3 : ℚ) / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun l u ↦ one_le_eval_duValStrictTransform_real_A_odd odd_one l u,
    exists_leaf_eval_duValStrictTransform_real_eq_zero_of_not_A_odd (by simp)
      (by rintro ⟨_, ⟨⟩, _⟩),
    by rw [zetaPoleIndex_def]; norm_num⟩
  all_goals rw [duValExceptionalMin_eq_one_add_inv_coxeterNumber]; norm_num

end DuValResolution

end AlgebraicGeometry
