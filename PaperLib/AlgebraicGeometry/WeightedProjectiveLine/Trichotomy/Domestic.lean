module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.Trichotomy.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Star.Classification

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real

/-!
# Domestic Weight Sequences, Lagrange Sum-of-Squares, and ADE Classification

Domestic-branch theory for `PaperLib.AlgebraicGeometry.WeightedProjectiveLine.Trichotomy`:
exact Lagrange sum-of-squares diagonalization of the star Cartan quadratic form over
characteristic-zero fields (`ℚ`, `ℝ`), exact determinant formula
$\det A_{\mathrm{star}}(\mathbf{p}) = \chi_{\mathrm{orb}}(\mathbf{p}) \prod_{i=0}^{t-1} p_i$,
positive-definiteness criteria over `ℚ` and `ℝ`, unconditional equivalence
`IsDomesticWeight p ↔ TauCeti.IsFiniteType (TauCeti.starCartanMatrix (armExcess p))`, complete
normalized domestic classification, explicit ADE realizations, and unique valid
`TauCeti.DynkinType` (`A`, `D`, `E₆`, `E₇`, `E₈`) for every positive domestic weight sequence.

## Main declarations

* `AlgebraicGeometry.starCartanMatrix_quadratic_eq_lagrange`,
  `AlgebraicGeometry.starCartanMatrix_quadratic_rat_eq_lagrange`,
  `AlgebraicGeometry.starCartanMatrix_quadratic_real_eq_lagrange`
* `AlgebraicGeometry.det_starCartanMatrix_armExcess`,
  `AlgebraicGeometry.posDef_starCartanMatrix_rat_iff`,
  `AlgebraicGeometry.posDef_starCartanMatrix_real_iff`
* `AlgebraicGeometry.isDomesticWeight_iff_isFiniteType_starCartanMatrix`,
  `AlgebraicGeometry.degree_dualizing_neg_iff_isFiniteType_starCartanMatrix`
* `AlgebraicGeometry.orbifoldEulerChar_le_two_sub_half_of_isNormalizedWeight`,
  `AlgebraicGeometry.isDomesticWeight_of_le_two`,
  `AlgebraicGeometry.le_three_of_isNormalizedWeight_of_isDomesticWeight`,
  `AlgebraicGeometry.isDomesticWeight_fin_three_iff`,
  `AlgebraicGeometry.isDomesticWeight_iff_of_isNormalizedWeight`
* `AlgebraicGeometry.starHasCartanType_fin_zero`, `AlgebraicGeometry.starHasCartanType_fin_one`,
  `AlgebraicGeometry.starHasCartanType_fin_two`, `AlgebraicGeometry.starHasCartanType_two_two_r`,
  `AlgebraicGeometry.starHasCartanType_two_three_three`,
  `AlgebraicGeometry.starHasCartanType_two_three_four`,
  `AlgebraicGeometry.starHasCartanType_two_three_five`,
  `AlgebraicGeometry.existsUnique_dynkinType_of_isDomesticWeight`
-/

public section

open scoped Matrix

namespace AlgebraicGeometry

/-! ### 1. Lagrange sum-of-squares, determinant, finite type, and domestic ADE classification -/

section LagrangeAndDomestic

private lemma sum_starIndex_ring {R : Type*} [AddCommMonoid R] {t : ℕ} {ℓ : Fin t → ℕ}
    (f : TauCeti.StarIndex ℓ → R) :
    ∑ v, f v = f none + ∑ i : Fin t, ∑ s : Fin (ℓ i), f (some ⟨i, s⟩) := by
  rw [Fintype.sum_option, ← Finset.univ_sigma_univ, Finset.sum_sigma]

private def starParentMatrix {t : ℕ} (p : Fin t → ℕ) :
    Matrix (TauCeti.StarIndex (armExcess p)) (TauCeti.StarIndex (armExcess p)) ℤ :=
  Matrix.of fun v w ↦ match v with
    | none => 0 | some ⟨i, s⟩ => if w = starArmPrev i s then 1 else 0

private lemma some_eq_starArmPrev_iff {t : ℕ} {p : Fin t → ℕ} (i j : Fin t)
    (s : Fin (armExcess p i)) (u : Fin (armExcess p j)) :
    (some ⟨j, u⟩ : TauCeti.StarIndex (armExcess p)) = starArmPrev i s ↔
      (j = i ∧ (s : ℕ) = (u : ℕ) + 1) := by
  rw [starArmPrev_def]; split_ifs with hs0
  · simp; omega
  · simp only [Option.some.injEq, Sigma.ext_iff]
    refine ⟨fun ⟨hij, hfin⟩ ↦ ⟨hij, ?_⟩, fun ⟨hij, hval⟩ ↦ ⟨hij, ?_⟩⟩
    · subst hij; have := congrArg Fin.val (eq_of_heq hfin); dsimp at this; omega
    · subst hij; exact heq_of_eq (Fin.ext (by dsimp; omega))

private lemma starCartanMatrix_eq_two_sub_parent {t : ℕ} (p : Fin t → ℕ) :
    TauCeti.starCartanMatrix (armExcess p) =
      (2 : ℤ) • 1 - starParentMatrix p - (starParentMatrix p)ᵀ := by
  ext v w
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
    smul_eq_mul, starParentMatrix, Matrix.of_apply]
  rcases v with _ | ⟨i, s⟩ <;> rcases w with _ | ⟨j, u⟩
  · simp
  · dsimp; rw [TauCeti.starCartanMatrix_none_some, starArmPrev_def]; split_ifs <;> simp_all
  · dsimp; rw [TauCeti.starCartanMatrix_some_none, starArmPrev_def]; split_ifs <;> simp_all
  · dsimp; rw [TauCeti.starCartanMatrix_some_some]
    have hdiag : (some ⟨i, s⟩ : TauCeti.StarIndex (armExcess p)) = some ⟨j, u⟩ ↔
        (i = j ∧ (s : ℕ) = (u : ℕ)) := by
      simp only [Option.some.injEq, Sigma.ext_iff]
      exact ⟨fun ⟨hij, hfin⟩ ↦ ⟨hij, by subst hij; exact congrArg Fin.val (eq_of_heq hfin)⟩,
        fun ⟨hij, hval⟩ ↦ ⟨hij, by subst hij; exact heq_of_eq (Fin.ext hval)⟩⟩
    simp only [some_eq_starArmPrev_iff, hdiag]
    by_cases hij : i = j
    · subst hij; simp only [true_and]; split_ifs <;> omega
    · simp [hij, Ne.symm hij]

private lemma starCartanMatrix_quadratic_arm_sum {K : Type*} [Field K] [CharZero K] {t : ℕ}
    (p : Fin t → ℕ) (x : TauCeti.StarIndex (armExcess p) → K) :
    (1 / 2 : K) *
        (x ⬝ᵥ ((TauCeti.starCartanMatrix (armExcess p)).map (Int.cast : ℤ → K) *ᵥ x)) =
      (x none) ^ 2 + ∑ i : Fin t, ∑ s : Fin (armExcess p i),
        (x (some ⟨i, s⟩) ^ 2 - x (some ⟨i, s⟩) * x (starArmPrev i s)) := by
  let P := (starParentMatrix p).map (Int.cast : ℤ → K)
  have hmap : (TauCeti.starCartanMatrix (armExcess p)).map (Int.cast : ℤ → K) =
      (2 : K) • 1 - P - Pᵀ := by
    rw [starCartanMatrix_eq_two_sub_parent]; ext v w
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.transpose_apply, P]
    by_cases hvw : v = w <;> simp [hvw]
  have hP : x ⬝ᵥ (P *ᵥ x) =
      ∑ i : Fin t, ∑ s : Fin (armExcess p i), x (some ⟨i, s⟩) * x (starArmPrev i s) := by
    rw [dotProduct, sum_starIndex_ring]
    have h0 : x none * (P *ᵥ x) none = 0 := by simp [P, starParentMatrix, Matrix.mulVec]
    rw [h0, zero_add]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [P, Matrix.map_apply, starParentMatrix, Matrix.of_apply]
    rw [Fintype.sum_eq_single (starArmPrev i s) fun w hw ↦ by rw [ite_eq_right hw]; simp]; simp
  have hPT : x ⬝ᵥ (Pᵀ *ᵥ x) = x ⬝ᵥ (P *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have h1 : x ⬝ᵥ (((2 : K) • (1 : Matrix _ _ K)) *ᵥ x) =
      2 * (x none) ^ 2 + 2 * ∑ i : Fin t, ∑ s : Fin (armExcess p i), x (some ⟨i, s⟩) ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct,
      sum_starIndex_ring]; simp only [sq]; ring
  rw [hmap, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, h1, hPT, hP]
  simp_rw [Finset.sum_sub_distrib]; field_simp [show (2 : K) ≠ 0 from two_ne_zero]; ring

private lemma chain_quadratic_arm {K : Type*} [Field K] [CharZero K] (L : ℕ) (g : ℕ → K) :
    ∑ s ∈ Finset.range L, ((((L + 1 : ℕ) : K) - (s : K)) / (2 * ((L : K) - (s : K))) *
        (g (s + 1) - (((L : K) - (s : K)) / (((L + 1 : ℕ) : K) - (s : K))) * g s) ^ 2) =
      (L : K) / (2 * ((L + 1 : ℕ) : K)) * (g 0) ^ 2 +
        ∑ s ∈ Finset.range L, (g (s + 1) ^ 2 - g (s + 1) * g s) := by
  let f : ℕ → K := fun s ↦ ((L : K) - (s : K)) / (2 * (((L + 1 : ℕ) : K) - (s : K))) * (g s) ^ 2
  have hstep : ∀ s ∈ Finset.range L,
      ((((L + 1 : ℕ) : K) - (s : K)) / (2 * ((L : K) - (s : K))) *
          (g (s + 1) - (((L : K) - (s : K)) / (((L + 1 : ℕ) : K) - (s : K))) * g s) ^ 2) =
        (g (s + 1) ^ 2 - g (s + 1) * g s) + (f s - f (s + 1)) := by
    intro s hs; have hslt : s < L := Finset.mem_range.mp hs
    have h1 : (L : K) - (s : K) ≠ 0 :=
      fun h ↦ (by omega : L ≠ s) (Nat.cast_injective (sub_eq_zero.mp h))
    have h2 : ((L + 1 : ℕ) : K) - (s : K) ≠ 0 :=
      fun h ↦ (by omega : L + 1 ≠ s) (Nat.cast_injective (sub_eq_zero.mp h))
    have h2' : ((L + 1 : ℕ) : K) - ((s + 1 : ℕ) : K) ≠ 0 :=
      fun h ↦ (by omega : L + 1 ≠ s + 1) (Nat.cast_injective (sub_eq_zero.mp h))
    dsimp [f]
    have hcast1 : ((L + 1 : ℕ) : K) = (L : K) + 1 := by push_cast; rfl
    have hcast2 : ((s + 1 : ℕ) : K) = (s : K) + 1 := by push_cast; rfl
    rw [hcast1] at h2 h2' ⊢; rw [hcast2] at h2' ⊢
    field_simp [h1, h2, h2', show (2 : K) ≠ 0 from two_ne_zero]; ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_range_sub' f L]
  simp only [f, sub_self, zero_div, zero_mul, Nat.cast_zero, sub_zero]; ring

/-- Exact Lagrange sum-of-squares decomposition of the quadratic form of
`TauCeti.starCartanMatrix (armExcess p)` over any characteristic-zero field `K` (`0 < p i`). -/
theorem starCartanMatrix_quadratic_eq_lagrange {K : Type*} [Field K] [CharZero K] {t : ℕ}
    {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) (x : TauCeti.StarIndex (armExcess p) → K) :
    (1 / 2 : K) *
        (x ⬝ᵥ ((TauCeti.starCartanMatrix (armExcess p)).map (Int.cast : ℤ → K) *ᵥ x)) =
      (1 / 2 : K) * (orbifoldEulerChar p : K) * (x none) ^ 2 +
        ∑ i : Fin t, ∑ s : Fin (armExcess p i),
          ((p i : K) - (s : K)) / (2 * ((p i : K) - ((s : K) + 1))) *
            (x (some ⟨i, s⟩) -
              (((p i : K) - ((s : K) + 1)) / ((p i : K) - (s : K))) * x (starArmPrev i s)) ^ 2 := by
  rw [starCartanMatrix_quadratic_arm_sum p x]
  have harm : ∀ i : Fin t,
      ∑ s : Fin (armExcess p i),
          ((p i : K) - (s : K)) / (2 * ((p i : K) - ((s : K) + 1))) *
            (x (some ⟨i, s⟩) -
              (((p i : K) - ((s : K) + 1)) / ((p i : K) - (s : K))) * x (starArmPrev i s)) ^ 2 =
        (1 / 2 : K) * (1 - (p i : K)⁻¹) * (x none) ^ 2 +
          ∑ s : Fin (armExcess p i),
            (x (some ⟨i, s⟩) ^ 2 - x (some ⟨i, s⟩) * x (starArmPrev i s)) := by
    intro i; let L := armExcess p i
    have hpi : L + 1 = p i := by dsimp [L]; rw [armExcess_apply]; exact Nat.sub_add_cancel (hp i)
    let g : ℕ → K := fun k ↦
      if k = 0 then x none else if hk : k - 1 < L then x (some ⟨i, ⟨k - 1, hk⟩⟩) else 0
    have hg0 : g 0 = x none := by simp [g]
    have hgsucc : ∀ s : Fin L, g ((s : ℕ) + 1) = x (some ⟨i, s⟩) := fun s ↦ by
      dsimp [g]; exact dite_eq_left_iff.mpr fun h ↦ absurd s.isLt h
    have hgprev : ∀ s : Fin L, g (s : ℕ) = x (starArmPrev i s) := fun s ↦ by
      by_cases hs0 : (s : ℕ) = 0
      · rw [hs0, hg0, starArmPrev_of_val_eq_zero i s hs0]
      · rw [starArmPrev_of_val_ne_zero i s hs0]; dsimp [g]; rw [ite_eq_right hs0]
        split_ifs with hlt; exacts [rfl, absurd (by have := s.isLt; omega) hlt]
    have hLcast : (L : K) = (p i : K) - 1 := by
      have hc : ((L + 1 : ℕ) : K) = (p i : K) := by exact_mod_cast hpi
      push_cast at hc; linear_combination hc
    have hchain := chain_quadratic_arm (K := K) L g
    rw [hpi, hg0, ← Fin.sum_univ_eq_sum_range _ L, ← Fin.sum_univ_eq_sum_range _ L] at hchain
    have hcoef : (L : K) / (2 * (p i : K)) = (1 / 2 : K) * (1 - (p i : K)⁻¹) := by
      rw [hLcast]; field_simp [Nat.cast_ne_zero.mpr (hp i).ne', show (2 : K) ≠ 0 from two_ne_zero]
    have hlhs : ∑ s : Fin L,
        ((p i : K) - (s : K)) / (2 * ((p i : K) - ((s : K) + 1))) *
          (x (some ⟨i, s⟩) -
            (((p i : K) - ((s : K) + 1)) / ((p i : K) - (s : K))) * x (starArmPrev i s)) ^ 2 =
        ∑ s : Fin L, ((p i : K) - (s : K)) / (2 * ((L : K) - (s : K))) *
          (g ((s : ℕ) + 1) - (((L : K) - (s : K)) / ((p i : K) - (s : K))) * g (s : ℕ)) ^ 2 :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [hgsucc s, hgprev s, show (p i : K) - ((s : K) + 1) = (L : K) - (s : K) by
          rw [hLcast]; ring]
    have hrhs_sum : ∑ s : Fin L, (g ((s : ℕ) + 1) ^ 2 - g ((s : ℕ) + 1) * g (s : ℕ)) =
        ∑ s : Fin L, (x (some ⟨i, s⟩) ^ 2 - x (some ⟨i, s⟩) * x (starArmPrev i s)) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hgsucc s, hgprev s]
    rw [hlhs, hchain, hrhs_sum, hcoef]
  simp_rw [harm, Finset.sum_add_distrib]
  have horb : (orbifoldEulerChar p : K) = 2 - ∑ i : Fin t, (1 - (p i : K)⁻¹) := by
    rw [orbifoldEulerChar_def]; push_cast; rfl
  rw [horb, ← Finset.sum_mul, ← Finset.mul_sum]; ring

/-- Exact Lagrange sum-of-squares decomposition of the star Cartan quadratic form over `ℚ`
(`0 < p i`). -/
theorem starCartanMatrix_quadratic_rat_eq_lagrange {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) (x : TauCeti.StarIndex (armExcess p) → ℚ) :
    (1 / 2 : ℚ) *
        (x ⬝ᵥ ((TauCeti.starCartanMatrix (armExcess p)).map (Int.cast : ℤ → ℚ) *ᵥ x)) =
      (1 / 2 : ℚ) * orbifoldEulerChar p * (x none) ^ 2 +
        ∑ i : Fin t, ∑ s : Fin (armExcess p i),
          ((p i : ℚ) - (s : ℚ)) / (2 * ((p i : ℚ) - ((s : ℚ) + 1))) *
            (x (some ⟨i, s⟩) -
              (((p i : ℚ) - ((s : ℚ) + 1)) / ((p i : ℚ) - (s : ℚ))) * x (starArmPrev i s)) ^ 2 := by
  simpa using starCartanMatrix_quadratic_eq_lagrange (K := ℚ) hp x

/-- Exact Lagrange sum-of-squares decomposition of the star Cartan quadratic form over `ℝ`
(`0 < p i`). -/
theorem starCartanMatrix_quadratic_real_eq_lagrange {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) (x : TauCeti.StarIndex (armExcess p) → ℝ) :
    (1 / 2 : ℝ) *
        (x ⬝ᵥ ((TauCeti.starCartanMatrix (armExcess p)).map (Int.cast : ℤ → ℝ) *ᵥ x)) =
      (1 / 2 : ℝ) * (orbifoldEulerChar p : ℝ) * (x none) ^ 2 +
        ∑ i : Fin t, ∑ s : Fin (armExcess p i),
          ((p i : ℝ) - (s : ℝ)) / (2 * ((p i : ℝ) - ((s : ℝ) + 1))) *
            (x (some ⟨i, s⟩) -
              (((p i : ℝ) - ((s : ℝ) + 1)) / ((p i : ℝ) - (s : ℝ))) * x (starArmPrev i s)) ^ 2 :=
  starCartanMatrix_quadratic_eq_lagrange (K := ℝ) hp x

private def starVertexDepth {t : ℕ} {p : Fin t → ℕ} : TauCeti.StarIndex (armExcess p) → ℕ
  | none => 0 | some v => (v.2 : ℕ) + 1

private lemma starVertexDepth_prev_lt {t : ℕ} {p : Fin t → ℕ} (i : Fin t)
    (s : Fin (armExcess p i)) :
    starVertexDepth (starArmPrev i s) < starVertexDepth (p := p) (some ⟨i, s⟩) := by
  rw [starArmPrev_def]; split_ifs with hs <;> simp only [starVertexDepth] <;> omega

private def lagrangeUpper {t : ℕ} (p : Fin t → ℕ) :
    Matrix (TauCeti.StarIndex (armExcess p)) (TauCeti.StarIndex (armExcess p)) ℚ :=
  Matrix.of fun v w ↦ match v with
    | none => if w = none then 1 else 0
    | some ⟨i, s⟩ =>
        if w = some ⟨i, s⟩ then 1
        else if w = starArmPrev i s then -(((p i : ℚ) - ((s : ℚ) + 1)) / ((p i : ℚ) - (s : ℚ)))
        else 0

private def lagrangeDiag {t : ℕ} (p : Fin t → ℕ) : TauCeti.StarIndex (armExcess p) → ℚ
  | none => orbifoldEulerChar p
  | some ⟨i, s⟩ => ((p i : ℚ) - (s : ℚ)) / ((p i : ℚ) - ((s : ℚ) + 1))

private lemma lagrangeDiag_some_pos {t : ℕ} (p : Fin t → ℕ) (i : Fin t)
    (s : Fin (armExcess p i)) : 0 < lagrangeDiag p (some ⟨i, s⟩) := by
  have hslt : (s : ℕ) + 1 < p i := by have := s.isLt; simp only [armExcess_apply] at this; omega
  have hcast : ((s : ℚ) + 1) < (p i : ℚ) := by exact_mod_cast hslt
  exact div_pos (by linarith) (by linarith)

private theorem det_lagrangeUpper {t : ℕ} (p : Fin t → ℕ) : (lagrangeUpper p).det = 1 := by
  rw [← Matrix.det_transpose]
  have hbt : (lagrangeUpper p)ᵀ.BlockTriangular starVertexDepth := fun v w hlt ↦ by
    rw [Matrix.transpose_apply]; rcases w with _ | ⟨i, s⟩
    · dsimp [lagrangeUpper]; exact ite_eq_right (by rintro rfl; exact lt_irrefl _ hlt)
    · dsimp [lagrangeUpper]
      have hne : v ≠ starArmPrev i s := fun h ↦ by
        have hp := starVertexDepth_prev_lt i s; rw [← h] at hp; exact lt_asymm hlt hp
      rw [ite_eq_right (by rintro rfl; exact lt_irrefl _ hlt), ite_eq_right hne]
  rw [hbt.det]; refine Finset.prod_eq_one fun k _ ↦ ?_
  have hone : (lagrangeUpper p)ᵀ.toSquareBlock starVertexDepth k = 1 := by
    ext ⟨v, hv⟩ ⟨w, hw⟩
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    simp only [Subtype.ext_iff]; rcases w with _ | ⟨i, s⟩
    · by_cases hvw : v = none <;> simp [lagrangeUpper, hvw]
    · dsimp [lagrangeUpper]; by_cases hvw : v = some ⟨i, s⟩
      · simp [hvw]
      · have hprev : v ≠ starArmPrev i s := fun h ↦ by
          have hlt := starVertexDepth_prev_lt i s; rw [← h, hv, hw] at hlt; exact lt_irrefl _ hlt
        rw [ite_eq_right hvw, ite_eq_right hprev, ite_eq_right hvw]
  rw [hone, Matrix.det_one]

private lemma lagrangeUpper_mulVec_none {t : ℕ} (p : Fin t → ℕ)
    (x : TauCeti.StarIndex (armExcess p) → ℚ) : (lagrangeUpper p *ᵥ x) none = x none := by
  rw [Matrix.mulVec_apply_eq_sum]; dsimp [lagrangeUpper]
  rw [Fintype.sum_eq_single none fun w hw ↦ by rw [ite_eq_right hw, zero_mul]]; simp

private lemma lagrangeUpper_mulVec_some {t : ℕ} (p : Fin t → ℕ)
    (x : TauCeti.StarIndex (armExcess p) → ℚ) (i : Fin t) (s : Fin (armExcess p i)) :
    (lagrangeUpper p *ᵥ x) (some ⟨i, s⟩) = x (some ⟨i, s⟩) -
      (((p i : ℚ) - ((s : ℚ) + 1)) / ((p i : ℚ) - (s : ℚ))) * x (starArmPrev i s) := by
  rw [Matrix.mulVec_apply_eq_sum]
  have hne : some ⟨i, s⟩ ≠ starArmPrev i s := fun h ↦ by
    have hlt := starVertexDepth_prev_lt i s; rw [← h] at hlt; exact lt_irrefl _ hlt
  rw [Fintype.sum_eq_add (some ⟨i, s⟩) (starArmPrev i s) hne fun w ⟨hw1, hw2⟩ ↦ by
    dsimp [lagrangeUpper]; rw [ite_eq_right hw1, ite_eq_right hw2, zero_mul]]
  dsimp [lagrangeUpper]; rw [ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]; ring

private theorem starCartanMatrix_map_rat_eq_congruence {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) : (TauCeti.starCartanMatrix (armExcess p)).map (Int.cast : ℤ → ℚ) =
      (lagrangeUpper p)ᵀ * Matrix.diagonal (lagrangeDiag p) * lagrangeUpper p := by
  rw [← LinearMap.BilinForm.toMatrix'_toBilin'
        ((TauCeti.starCartanMatrix (armExcess p)).map (Int.cast : ℤ → ℚ)),
      ← LinearMap.BilinForm.toMatrix'_toBilin'
        ((lagrangeUpper p)ᵀ * Matrix.diagonal (lagrangeDiag p) * lagrangeUpper p)]
  congr 1
  refine LinearMap.BilinForm.ext_of_isSymm ?_ ?_ fun x ↦ ?_
  · rw [Matrix.isSymm_toBilin'_iff_isSymm, Matrix.IsSymm, ← Matrix.transpose_map,
      TauCeti.starCartanMatrix_transpose]
  · rw [Matrix.isSymm_toBilin'_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
    have hlag := starCartanMatrix_quadratic_rat_eq_lagrange hp x
    have hrhs : x ⬝ᵥ (((lagrangeUpper p)ᵀ * Matrix.diagonal (lagrangeDiag p) * lagrangeUpper p) *ᵥ
        x) = (lagrangeUpper p *ᵥ x) ⬝ᵥ
          (Matrix.diagonal (lagrangeDiag p) *ᵥ (lagrangeUpper p *ᵥ x)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    rw [hrhs]
    conv_rhs => rw [dotProduct, sum_starIndex_ring, Matrix.mulVec_diagonal,
      lagrangeUpper_mulVec_none]
    have hmul : ∀ (i : Fin t) (s : Fin (armExcess p i)),
        (lagrangeUpper p *ᵥ x) (some ⟨i, s⟩) *
          (Matrix.diagonal (lagrangeDiag p) *ᵥ (lagrangeUpper p *ᵥ x)) (some ⟨i, s⟩) =
        2 * (((p i : ℚ) - (s : ℚ)) / (2 * ((p i : ℚ) - ((s : ℚ) + 1))) *
          (x (some ⟨i, s⟩) -
            (((p i : ℚ) - ((s : ℚ) + 1)) / ((p i : ℚ) - (s : ℚ))) * x (starArmPrev i s)) ^ 2) :=
      fun i s ↦ by
        rw [Matrix.mulVec_diagonal, lagrangeUpper_mulVec_some]; dsimp [lagrangeDiag]
        have hslt : (s : ℕ) + 1 < p i := by
          have := s.isLt; simp only [armExcess_apply] at this; omega
        have h1 : (p i : ℚ) - ((s : ℚ) + 1) ≠ 0 := by
          have : ((s : ℚ) + 1) < (p i : ℚ) := by exact_mod_cast hslt
          linarith
        field_simp [h1]
    simp_rw [hmul, ← Finset.mul_sum]; dsimp [lagrangeDiag]; linear_combination 2 * hlag

/-- Exact determinant formula $\det A_{\mathrm{star}}(\mathbf{p}) =
\chi_{\mathrm{orb}}(\mathbf{p}) \prod_{i=0}^{t-1} p_i$ for positive weights `0 < p i`. -/
theorem det_starCartanMatrix_armExcess {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    ((TauCeti.starCartanMatrix (armExcess p)).det : ℚ) =
      orbifoldEulerChar p * ∏ i : Fin t, (p i : ℚ) := by
  have hcast : ((TauCeti.starCartanMatrix (armExcess p)).det : ℚ) =
      ((TauCeti.starCartanMatrix (armExcess p)).map (Int.cast : ℤ → ℚ)).det := by
    simpa [RingHom.mapMatrix_apply] using
      (Int.castRingHom ℚ).map_det (TauCeti.starCartanMatrix (armExcess p))
  rw [hcast, starCartanMatrix_map_rat_eq_congruence hp, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_lagrangeUpper, one_mul, mul_one, Matrix.det_diagonal,
    Fintype.prod_option, ← Finset.univ_sigma_univ, Finset.prod_sigma]
  dsimp [lagrangeDiag]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ ((p i : ℚ) - k) / ((p i : ℚ) - (k + 1)))
    (armExcess p i)]
  have htel : ∀ r : ℕ, r < p i →
      (∏ k ∈ Finset.range r, (((p i : ℚ) - (k : ℚ)) / ((p i : ℚ) - ((k : ℚ) + 1)))) *
        ((p i : ℚ) - (r : ℚ)) = (p i : ℚ) := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ihr =>
      intro hr; rw [Finset.prod_range_succ]
      have hne : (p i : ℚ) - ((r : ℚ) + 1) ≠ 0 := by
        have : ((r + 1 : ℕ) : ℚ) < (p i : ℚ) := by exact_mod_cast hr
        push_cast at this; linarith
      calc _ = (∏ k ∈ Finset.range r, (((p i : ℚ) - k) / ((p i : ℚ) - (k + 1)))) *
            ((p i : ℚ) - r) := by push_cast; field_simp [hne]
        _ = (p i : ℚ) := ihr (by omega)
  have hlt : armExcess p i < p i := by rw [armExcess_apply]; have := hp i; omega
  have h1 : (p i : ℚ) - (armExcess p i : ℚ) = 1 := by
    have hc : (armExcess p i : ℚ) + 1 = (p i : ℚ) := by
      rw [armExcess_apply]; exact_mod_cast Nat.sub_add_cancel (hp i)
    linarith
  have h := htel (armExcess p i) hlt
  rwa [h1, mul_one] at h

/-- Over `ℚ`, the star Cartan matrix of positive weights `p` (`0 < p i`) is positive definite iff
`p` is domestic. -/
theorem posDef_starCartanMatrix_rat_iff {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    ((TauCeti.starCartanMatrix (armExcess p)).map (Int.cast : ℤ → ℚ)).PosDef ↔
      IsDomesticWeight p := by
  have hunit : IsUnit (lagrangeUpper p) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_lagrangeUpper]; exact isUnit_one
  have hstar : star (lagrangeUpper p) = (lagrangeUpper p)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [starCartanMatrix_map_rat_eq_congruence hp, ← hstar,
    Matrix.IsUnit.posDef_star_left_conjugate_iff hunit, Matrix.posDef_diagonal_iff,
    isDomesticWeight_iff]
  exact ⟨fun h ↦ h none, fun h v ↦ Option.casesOn v h fun ⟨i, s⟩ ↦ lagrangeDiag_some_pos p i s⟩

/-- Over `ℝ`, the star Cartan matrix of positive weights `p` (`0 < p i`) is positive definite iff
`p` is domestic. -/
theorem posDef_starCartanMatrix_real_iff {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    ((TauCeti.starCartanMatrix (armExcess p)).map (Int.cast : ℤ → ℝ)).PosDef ↔
      IsDomesticWeight p := by
  have hmap : (TauCeti.starCartanMatrix (armExcess p)).map (Int.cast : ℤ → ℝ) =
      ((TauCeti.starCartanMatrix (armExcess p)).map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) := by
    ext v w; simp
  rw [hmap, TauCeti.Matrix.posDef_map_ratCast_iff, posDef_starCartanMatrix_rat_iff hp]

private lemma starCartanMatrix_diag_eq_two {α : Type*} [DecidableEq α] (ℓ : α → ℕ)
    (v : TauCeti.StarIndex ℓ) : TauCeti.starCartanMatrix ℓ v v = 2 := by
  rcases v with _ | ⟨i, s⟩ <;> simp

private lemma starCartanMatrix_offDiag_nonpos {α : Type*} [DecidableEq α] (ℓ : α → ℕ)
    {v w : TauCeti.StarIndex ℓ} (hvw : v ≠ w) : TauCeti.starCartanMatrix ℓ v w ≤ 0 := by
  rcases v with _ | ⟨i, s⟩ <;> rcases w with _ | ⟨j, u⟩
  · exact absurd rfl hvw
  · simp only [TauCeti.starCartanMatrix_none_some]; split_ifs <;> omega
  · simp only [TauCeti.starCartanMatrix_some_none]; split_ifs <;> omega
  · simp only [TauCeti.starCartanMatrix_some_some]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_right fun h ↦
        hvw (congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext h))))]; split_ifs <;> omega
    · rw [ite_eq_right hij]

/-- Unconditional equivalence between domesticity (`0 < orbifoldEulerChar p`) and finite
Cartan–Killing type (`TauCeti.IsFiniteType`) of `TauCeti.starCartanMatrix (armExcess p)` for
positive weights (`0 < p i`). -/
theorem isDomesticWeight_iff_isFiniteType_starCartanMatrix {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) :
    IsDomesticWeight p ↔ TauCeti.IsFiniteType (TauCeti.starCartanMatrix (armExcess p)) := by
  refine ⟨fun hdom ↦ TauCeti.isFiniteType_of_posDef_map_intCast
    (starCartanMatrix_diag_eq_two _) (fun _ _ hne ↦ starCartanMatrix_offDiag_nonpos _ hne)
    ((posDef_starCartanMatrix_rat_iff hp).mpr hdom), fun hft ↦ ?_⟩
  have hfork := TauCeti.card_sub_two_lt_sum_inv_of_isFiniteType_star hft
  have hinv : ∑ i : Fin t, ((armExcess p i : ℚ) + 1)⁻¹ = ∑ i : Fin t, (p i : ℚ)⁻¹ :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show (armExcess p i : ℚ) + 1 = (p i : ℚ) by
        rw [armExcess_apply]; exact_mod_cast Nat.sub_add_cancel (hp i)]
  rw [Fintype.card_fin, hinv] at hfork
  rw [isDomesticWeight_iff, orbifoldEulerChar_eq_two_sub_add_sum_inv]; linarith

/-- For positive weights (`0 < p i`), negative dualizing degree is equivalent to finite
Cartan–Killing type of the star matrix. -/
theorem degree_dualizing_neg_iff_isFiniteType_starCartanMatrix {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) : StringGroup.degree p (StringGroup.dualizing p) < 0 ↔
      TauCeti.IsFiniteType (TauCeti.starCartanMatrix (armExcess p)) := by
  rw [← isDomesticWeight_iff_degree_dualizing_neg hp,
    isDomesticWeight_iff_isFiniteType_starCartanMatrix hp]

/-- For normalized `p : Fin t → ℕ`, `orbifoldEulerChar p ≤ 2 - t / 2`. -/
theorem orbifoldEulerChar_le_two_sub_half_of_isNormalizedWeight {t : ℕ} {p : Fin t → ℕ}
    (hp : IsNormalizedWeight p) : orbifoldEulerChar p ≤ 2 - (t : ℚ) / 2 := by
  rw [orbifoldEulerChar_def]
  have hle : (t : ℚ) * (1 / 2) ≤ ∑ i : Fin t, (1 - (p i : ℚ)⁻¹) := by
    calc (t : ℚ) * (1 / 2) = ∑ _i : Fin t, (1 / 2 : ℚ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin t, (1 - (p i : ℚ)⁻¹) := Finset.sum_le_sum fun i _ ↦ by
          have hp2 : (2 : ℚ) ≤ (p i : ℚ) := by exact_mod_cast isNormalizedWeight_iff.mp hp i
          have hinv : (p i : ℚ)⁻¹ ≤ 1 / 2 :=
            (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by simpa using hp2)
          linarith
  linarith

/-- Every positive weight sequence with at most two arms (`t ≤ 2`) is domestic. -/
theorem isDomesticWeight_of_le_two {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) (ht : t ≤ 2) :
    IsDomesticWeight p := by
  rw [isDomesticWeight_iff]; interval_cases t
  · rw [orbifoldEulerChar_fin_zero]; norm_num
  · rw [orbifoldEulerChar_fin_one]; linarith [inv_pos.mpr (Nat.cast_pos.mpr (hp 0) : (0 : ℚ) < p 0)]
  · rw [orbifoldEulerChar_fin_two]
    exact add_pos (inv_pos.mpr (Nat.cast_pos.mpr (hp 0))) (inv_pos.mpr (Nat.cast_pos.mpr (hp 1)))

/-- Every normalized domestic weight sequence has at most three arms (`t ≤ 3`). -/
theorem le_three_of_isNormalizedWeight_of_isDomesticWeight {t : ℕ} {p : Fin t → ℕ}
    (hp : IsNormalizedWeight p) (hdom : IsDomesticWeight p) : t ≤ 3 := by
  by_contra hgt; have ht4 : (4 : ℚ) ≤ (t : ℚ) := by exact_mod_cast (by omega : 4 ≤ t)
  linarith [orbifoldEulerChar_le_two_sub_half_of_isNormalizedWeight hp,
    isDomesticWeight_iff.mp hdom]

private lemma sorted_fin_three_props {p : Fin 3 → ℕ} (hp : IsNormalizedWeight p) :
    let q : Fin 3 → ℕ := p ∘ Tuple.sort p
    IsNormalizedWeight q ∧ q 0 ≤ q 1 ∧ q 1 ≤ q 2 ∧ q = ![q 0, q 1, q 2] :=
  ⟨(isNormalizedWeight_comp_equiv p (Tuple.sort p)).mpr hp,
    Tuple.monotone_sort p (by decide), Tuple.monotone_sort p (by decide),
    by ext i; fin_cases i <;> rfl⟩

/-- ADE classification of normalized three-arm domestic weight sequences `p : Fin 3 → ℕ`. -/
theorem isDomesticWeight_fin_three_iff {p : Fin 3 → ℕ} (hp : IsNormalizedWeight p) :
    IsDomesticWeight p ↔
      (∃ r, 2 ≤ r ∧ p ∘ Tuple.sort p = ![2, 2, r]) ∨ p ∘ Tuple.sort p = ![2, 3, 3] ∨
        p ∘ Tuple.sort p = ![2, 3, 4] ∨ p ∘ Tuple.sort p = ![2, 3, 5] := by
  obtain ⟨hq, h01, h12, hq_eq⟩ := sorted_fin_three_props hp
  set q : Fin 3 → ℕ := p ∘ Tuple.sort p
  rw [← isDomesticWeight_comp_equiv p (Tuple.sort p)]
  change IsDomesticWeight q ↔ _
  rw [isDomesticWeight_iff_isFiniteType_starCartanMatrix hq.pos,
    show armExcess q = ![q 0 - 1, q 1 - 1, q 2 - 1] by ext i; fin_cases i <;> simp,
    TauCeti.isFiniteType_starCartanMatrix_three_iff (by omega) (by omega)]
  have hq0 := isNormalizedWeight_iff.mp hq 0
  have hq1 := isNormalizedWeight_iff.mp hq 1
  have hq2 := isNormalizedWeight_iff.mp hq 2
  refine ⟨?_, ?_⟩
  · rintro (ha0 | ⟨ha1, hb1⟩ | ⟨ha1, hb2, hc4⟩)
    · omega
    · exact Or.inl ⟨q 2, hq2, hq_eq.trans (by rw [show q 0 = 2 by omega, show q 1 = 2 by omega])⟩
    · have h0 : q 0 = 2 := by omega
      have h1 : q 1 = 3 := by omega
      rcases (by omega : q 2 = 3 ∨ q 2 = 4 ∨ q 2 = 5) with h2 | h2 | h2
      · exact Or.inr (Or.inl (hq_eq.trans (by rw [h0, h1, h2])))
      · exact Or.inr (Or.inr (Or.inl (hq_eq.trans (by rw [h0, h1, h2]))))
      · exact Or.inr (Or.inr (Or.inr (hq_eq.trans (by rw [h0, h1, h2]))))
  · rintro (⟨r, _, hr⟩ | h233 | h234 | h235)
    · have h0 : q 0 = 2 := congrFun hr 0; have h1 : q 1 = 2 := congrFun hr 1
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have h0 := congrFun h233 0; have h1 := congrFun h233 1; have h2 := congrFun h233 2
      exact Or.inr (Or.inr ⟨by simp at h0; omega, by simp at h1; omega, by simp at h2; omega⟩)
    · have h0 := congrFun h234 0; have h1 := congrFun h234 1; have h2 := congrFun h234 2
      exact Or.inr (Or.inr ⟨by simp at h0; omega, by simp at h1; omega, by simp at h2; omega⟩)
    · have h0 := congrFun h235 0; have h1 := congrFun h235 1; have h2 := congrFun h235 2
      exact Or.inr (Or.inr ⟨by simp at h0; omega, by simp at h1; omega, by simp at h2; omega⟩)

/-- Complete classification of normalized domestic weight sequences `p : Fin t → ℕ`. -/
theorem isDomesticWeight_iff_of_isNormalizedWeight {t : ℕ} {p : Fin t → ℕ}
    (hp : IsNormalizedWeight p) :
    IsDomesticWeight p ↔ t ≤ 2 ∨ ∃ ht : t = 3,
      let q : Fin 3 → ℕ := p ∘ finCongr ht.symm
      (∃ r, 2 ≤ r ∧ q ∘ Tuple.sort q = ![2, 2, r]) ∨ q ∘ Tuple.sort q = ![2, 3, 3] ∨
        q ∘ Tuple.sort q = ![2, 3, 4] ∨ q ∘ Tuple.sort q = ![2, 3, 5] :=
  ⟨fun hdom ↦ (Nat.lt_or_eq_of_le (le_three_of_isNormalizedWeight_of_isDomesticWeight hp hdom)).elim
      (fun hlt ↦ Or.inl (by omega)) (fun ht ↦ by
        subst ht; exact Or.inr ⟨rfl, (isDomesticWeight_fin_three_iff hp).mp hdom⟩),
    by rintro (ht2 | ⟨rfl, h3⟩)
       exacts [isDomesticWeight_of_le_two hp.pos ht2, (isDomesticWeight_fin_three_iff hp).mpr h3]⟩

private def chainTwoEmbedding (a b : ℕ) : TauCeti.StarIndex (![a, b] : Fin 2 → ℕ) → Fin (a + b + 1)
  | none => ⟨a, by omega⟩
  | some ⟨0, s⟩ => ⟨a - 1 - (s : ℕ), by have hs := s.isLt; simp at hs; omega⟩
  | some ⟨1, s⟩ => ⟨a + 1 + (s : ℕ), by have hs := s.isLt; simp at hs; omega⟩

private lemma chainTwoEmbedding_injective (a b : ℕ) :
    Function.Injective (chainTwoEmbedding a b) := by
  intro v w h; rcases v with _ | ⟨i, s⟩ <;> rcases w with _ | ⟨j, u⟩
  · rfl
  · fin_cases j <;> (have hu := u.isLt; simp [chainTwoEmbedding] at h hu; omega)
  · fin_cases i <;> (have hs := s.isLt; simp [chainTwoEmbedding] at h hs; omega)
  · fin_cases i <;> fin_cases j
    · have hs := s.isLt; have hu := u.isLt
      simp [chainTwoEmbedding] at h hs hu
      have hsu : s = u := Fin.ext (by omega)
      rw [hsu]
    · have hs := s.isLt; have hu := u.isLt; simp [chainTwoEmbedding] at h hs hu; omega
    · have hs := s.isLt; have hu := u.isLt; simp [chainTwoEmbedding] at h hs hu; omega
    · have hs := s.isLt; have hu := u.isLt
      simp [chainTwoEmbedding] at h hs hu
      have hsu : s = u := Fin.ext (by omega)
      rw [hsu]

private noncomputable def starIndexEquivChainTwo (a b : ℕ) :
    TauCeti.StarIndex (![a, b] : Fin 2 → ℕ) ≃ Fin (a + b + 1) :=
  Equiv.ofBijective (chainTwoEmbedding a b) <|
    (Fintype.bijective_iff_injective_and_card _).2 ⟨chainTwoEmbedding_injective a b, by
      rw [Fintype.card_option, Fintype.card_sigma, Fin.sum_univ_two]
      simp only [Fintype.card_fin]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]⟩

private lemma starHasCartanType_chain_two (a b : ℕ) :
    TauCeti.StarHasCartanType (![a, b] : Fin 2 → ℕ) (TauCeti.DynkinType.A (a + b + 1)) := by
  rw [TauCeti.starHasCartanType_iff]; refine ⟨starIndexEquivChainTwo a b, fun v w ↦ ?_⟩
  rw [TauCeti.DynkinType.cartanMatrix_A]
  change TauCeti.starCartanMatrix ![a, b] v w =
    CartanMatrix.A (a + b + 1) (chainTwoEmbedding a b v) (chainTwoEmbedding a b w)
  rcases v with _ | ⟨i, s⟩ <;> rcases w with _ | ⟨j, u⟩
  · simp [chainTwoEmbedding, CartanMatrix.A]
  · fin_cases j <;> simp [chainTwoEmbedding, CartanMatrix.A] at u ⊢ <;> split_ifs <;> omega
  · fin_cases i <;> simp [chainTwoEmbedding, CartanMatrix.A] at s ⊢ <;> split_ifs <;> omega
  · fin_cases i <;> fin_cases j <;>
      simp [chainTwoEmbedding, CartanMatrix.A] at s u ⊢ <;> split_ifs <;> omega

private lemma starHasCartanType_of_starIndexEquiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ℓ : α → ℕ} {m : β → ℕ} {D : TauCeti.DynkinType} (e : TauCeti.StarIndex ℓ ≃ TauCeti.StarIndex m)
    (he : ∀ v w, TauCeti.starCartanMatrix ℓ v w = TauCeti.starCartanMatrix m (e v) (e w))
    (hm : TauCeti.StarHasCartanType m D) : TauCeti.StarHasCartanType ℓ D := by
  obtain ⟨f, hf⟩ := (TauCeti.starHasCartanType_iff m D).mp hm
  exact (TauCeti.starHasCartanType_iff ℓ D).mpr ⟨e.trans f, fun v w ↦ (he v w).trans (hf _ _)⟩

/-- An empty weight sequence `p : Fin 0 → ℕ` realizes Dynkin type $A_1$. -/
theorem starHasCartanType_fin_zero (p : Fin 0 → ℕ) :
    TauCeti.StarHasCartanType (armExcess p) (TauCeti.DynkinType.A 1) := by
  let e : TauCeti.StarIndex (armExcess p) ≃ TauCeti.StarIndex (![0, 0] : Fin 2 → ℕ) :=
    { toFun := fun | none => none | some ⟨i, _⟩ => i.elim0
      invFun := fun | none => none | some ⟨0, s⟩ | some ⟨1, s⟩ => Fin.elim0 s
      left_inv := fun | none => rfl | some ⟨i, _⟩ => i.elim0
      right_inv := fun | none => rfl | some ⟨i, s⟩ => by fin_cases i <;> exact Fin.elim0 s }
  refine starHasCartanType_of_starIndexEquiv e (fun v w ↦ ?_) (starHasCartanType_chain_two 0 0)
  rcases v with _ | ⟨i, _⟩
  · rcases w with _ | ⟨j, _⟩; exacts [by simp [e], j.elim0]
  · exact i.elim0

/-- A one-arm positive weight sequence `p : Fin 1 → ℕ` (`0 < p 0`) realizes Dynkin type
$A_{p_0}$. -/
theorem starHasCartanType_fin_one {p : Fin 1 → ℕ} (hp : 0 < p 0) :
    TauCeti.StarHasCartanType (armExcess p) (TauCeti.DynkinType.A (p 0)) := by
  let e : TauCeti.StarIndex (armExcess p) ≃ TauCeti.StarIndex (![0, p 0 - 1] : Fin 2 → ℕ) :=
    { toFun := fun | none => none | some ⟨0, s⟩ => some ⟨1, Fin.cast (armExcess_apply p 0) s⟩
      invFun := fun
        | none => none
        | some ⟨0, s⟩ => Fin.elim0 s
        | some ⟨1, s⟩ => some ⟨0, Fin.cast (armExcess_apply p 0).symm s⟩
      left_inv := fun | none => rfl | some ⟨0, _⟩ => by simp
      right_inv := fun
        | none => rfl
        | some ⟨0, s⟩ => Fin.elim0 s
        | some ⟨1, _⟩ => congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext rfl))) }
  rw [← show 0 + (p 0 - 1) + 1 = p 0 by omega]
  refine starHasCartanType_of_starIndexEquiv e (fun v w ↦ ?_)
    (starHasCartanType_chain_two 0 (p 0 - 1))
  rcases v with _ | ⟨i, s⟩ <;> rcases w with _ | ⟨j, u⟩ <;>
    (try fin_cases i) <;> (try fin_cases j) <;> simp [e]

/-- A two-arm positive weight sequence `p : Fin 2 → ℕ` (`0 < p i`) realizes Dynkin type
$A_{p_0 + p_1 - 1}$. -/
theorem starHasCartanType_fin_two {p : Fin 2 → ℕ} (hp : ∀ i, 0 < p i) :
    TauCeti.StarHasCartanType (armExcess p) (TauCeti.DynkinType.A (p 0 + p 1 - 1)) := by
  rw [show armExcess p = ![p 0 - 1, p 1 - 1] by ext i; fin_cases i <;> simp,
    ← show (p 0 - 1) + (p 1 - 1) + 1 = p 0 + p 1 - 1 by have := hp 0; have := hp 1; omega]
  exact starHasCartanType_chain_two (p 0 - 1) (p 1 - 1)

/-- For `1 ≤ r`, the domestic star `![2, 2, r]` realizes Dynkin type $D_{r+2}$. -/
theorem starHasCartanType_two_two_r {r : ℕ} (hr : 1 ≤ r) :
    TauCeti.StarHasCartanType (armExcess ![2, 2, r]) (TauCeti.DynkinType.D (r + 2)) := by
  rw [show armExcess ![2, 2, r] = ![1, 1, r - 1] by ext i; fin_cases i <;> simp,
    ← show r - 1 + 3 = r + 2 by omega]
  exact TauCeti.starHasCartanType_D (r - 1)

/-- The domestic star `![2, 3, 3]` realizes Dynkin type $E_6$. -/
theorem starHasCartanType_two_three_three :
    TauCeti.StarHasCartanType (armExcess ![2, 3, 3]) TauCeti.DynkinType.E6 := by
  rw [show armExcess ![2, 3, 3] = ![1, 2, 2] by ext i; fin_cases i <;> simp]
  exact TauCeti.starHasCartanType_E6

/-- The domestic star `![2, 3, 4]` realizes Dynkin type $E_7$. -/
theorem starHasCartanType_two_three_four :
    TauCeti.StarHasCartanType (armExcess ![2, 3, 4]) TauCeti.DynkinType.E7 := by
  rw [show armExcess ![2, 3, 4] = ![1, 2, 3] by ext i; fin_cases i <;> simp]
  exact TauCeti.starHasCartanType_E7

/-- The domestic star `![2, 3, 5]` realizes Dynkin type $E_8$. -/
theorem starHasCartanType_two_three_five :
    TauCeti.StarHasCartanType (armExcess ![2, 3, 5]) TauCeti.DynkinType.E8 := by
  rw [show armExcess ![2, 3, 5] = ![1, 2, 4] by ext i; fin_cases i <;> simp]
  exact TauCeti.starHasCartanType_E8

/-- Every positive domestic weight sequence (`0 < p i`) realizes a unique valid
`TauCeti.DynkinType`. -/
theorem existsUnique_dynkinType_of_isDomesticWeight {t : ℕ} {p : Fin t → ℕ}
    (hp : ∀ i, 0 < p i) (hdom : IsDomesticWeight p) :
    ∃! D : TauCeti.DynkinType, D.Valid ∧ TauCeti.StarHasCartanType (armExcess p) D := by
  have hnorm : IsNormalizedWeight (normalizedWeight p) := isNormalizedWeight_normalizedWeight p
  have hndom : IsDomesticWeight (normalizedWeight p) :=
    (isDomesticWeight_normalizedWeight_iff hp).mpr hdom
  have hex : ∀ {r : ℕ} (q : Fin r → ℕ), IsNormalizedWeight q → IsDomesticWeight q →
      ∃ D : TauCeti.DynkinType, D.Valid ∧ TauCeti.StarHasCartanType (armExcess q) D := by
    intro r q hq hqd
    rcases (isDomesticWeight_iff_of_isNormalizedWeight hq).mp hqd with hr2 | ⟨rfl, _⟩
    · interval_cases r
      · exact ⟨.A 1, by simp, starHasCartanType_fin_zero q⟩
      · exact ⟨.A (q 0), by simp; have := isNormalizedWeight_iff.mp hq 0; omega,
          starHasCartanType_fin_one (hq.pos 0)⟩
      · exact ⟨.A (q 0 + q 1 - 1), by
          simp; have := isNormalizedWeight_iff.mp hq 0; have := isNormalizedWeight_iff.mp hq 1
          omega,
          starHasCartanType_fin_two hq.pos⟩
    · obtain ⟨D, hD, _⟩ := TauCeti.IsFiniteType.existsUnique_dynkinType_of_star
        (fun i ↦ by have := isNormalizedWeight_iff.mp hq i; rw [armExcess_apply]; omega)
        ((isDomesticWeight_iff_isFiniteType_starCartanMatrix hq.pos).mp hqd)
      exact ⟨D, hD⟩
  obtain ⟨D, hDv, hDn⟩ := hex (normalizedWeight p) hnorm hndom
  have hDp : TauCeti.StarHasCartanType (armExcess p) D :=
    starHasCartanType_of_starIndexEquiv (starIndexNormalizedEquiv p).symm
      (fun v w ↦ by rw [starCartanMatrix_normalizedWeight, Matrix.submatrix_apply]; simp) hDn
  exact ⟨D, ⟨hDv, hDp⟩, fun D' hD' ↦ hD'.2.eq_of_valid hDp hD'.1 hDv⟩

end LagrangeAndDomestic

end AlgebraicGeometry
