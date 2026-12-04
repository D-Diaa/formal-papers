module

public import PaperLib.Analysis.Fourier.FejerRiesz.SpectralFactor
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Extreme Rays of Nonnegative Trigonometric Polynomials and Bauer's Minimum Principle

This module characterizes the extreme rays of `AddCircle.nonnegTrigPolyCone L` via the
unit-circle root multiplicity `AddCircle.unitCircleRootMult` and the trigonometric product
representation `c * ∏ j : Fin L, 4 * Real.sin ((θ - φ j) / 2) ^ 2`, proves Bauer's minimum
principle `Convex.exists_isMinOn_mem_extremePoints` on compact convex sets, and deduces
extreme-ray attainment on strictly positive slices
`AddCircle.exists_isExtremeTrigPoly_isMinOn_of_strictPos`.

## Main declarations

* `AddCircle.unitCircleRootMult`, `AddCircle.unitCircleRootMult_def`,
  `AddCircle.unitCircleRootMult_eq_card_filter`,
  `Polynomial.rootMultiplicity_conjReverse_of_norm_eq_one`,
  `AddCircle.count_roots_realTrigPolyEquivConjRecip_of_norm_eq_one`,
  `AddCircle.unitCircleRootMult_eq_two_mul_iff`: unit-circle root multiplicity of nonnegative
  trigonometric polynomials and evenness of unit-circle root multiplicities.
* `AddCircle.IsExtremeTrigPoly`, `AddCircle.isExtremeTrigPoly_def`,
  `AddCircle.isExtremeTrigPoly_iff`, `AddCircle.isExtremeTrigPoly_iff_unitCircleRootMult_eq`,
  `Complex.norm_exp_sub_exp_sq`, `Real.four_sin_sq_eq_four_cos_sq`,
  `AddCircle.isExtremeTrigPoly_iff_exists_prod_sin_sq`: characterization of extreme rays of
  `AddCircle.nonnegTrigPolyCone L` via `unitCircleRootMult L T = 2 * L` and explicit sine-squared
  factorization.
* `Convex.exists_isMinOn_mem_extremePoints`, `AddCircle.coneSlice`,
  `AddCircle.isCompact_coneSlice`, `AddCircle.mem_extremePoints_coneSlice_imp_isExtremeTrigPoly`,
  `AddCircle.exists_isExtremeTrigPoly_isMinOn_of_strictPos`: Bauer's minimum principle and
  extreme-ray minimization over normalized cone slices.
* `AddCircle.unitCircleRootMult_one`, `AddCircle.not_isExtremeTrigPoly_one_of_ne_zero`,
  `AddCircle.not_isExtremeTrigPoly_one`: unit-circle root multiplicity and non-extremality of the
  constant trigonometric polynomial `1`.
-/

public section

noncomputable section

open scoped Polynomial Real

/-! ### 1. Unit-Circle Root Multiplicity and Conjugate-Reciprocal Parity -/

namespace Polynomial

private lemma conjReverse_one_X_sub_C' (a : ℂ) :
    (X - C a).conjReverse 1 = 1 - C (starRingEnd ℂ a) * X := by
  ext j; rcases j with _ | _ | j <;> simp [coeff_conjReverse, coeff_one, coeff_X, coeff_monomial]

private lemma conjReverse_X_sub_C_pow_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) (m : ℕ) :
    ((X - C w) ^ m).conjReverse m = C ((-starRingEnd ℂ w) ^ m) * (X - C w) ^ m := by
  have h1 : (X - C w).conjReverse 1 = C (-starRingEnd ℂ w) * (X - C w) := by
    have hzz : starRingEnd ℂ w * w = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one]
    rw [conjReverse_one_X_sub_C', ← C_1, ← hzz, map_mul, map_neg]; ring
  have hdeg : ∀ j > 1, (X - C w).coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_natDegree_lt ((natDegree_X_sub_C_le w).trans_lt hj)
  have hc := conjReverse_pow hdeg m
  rw [mul_one, h1, mul_pow, ← C_pow] at hc
  exact hc

/-- On the unit circle `‖w‖ = 1`, `P.conjReverse L` has the same root multiplicity at `w` as `P`
whenever `P ≠ 0` and `P.natDegree ≤ L`. -/
theorem rootMultiplicity_conjReverse_of_norm_eq_one (L : ℕ) {P : ℂ[X]} (hP : P.natDegree ≤ L)
    (hP0 : P ≠ 0) {w : ℂ} (hw : ‖w‖ = 1) :
    (P.conjReverse L).rootMultiplicity w = P.rootMultiplicity w := by
  set m := P.rootMultiplicity w; obtain ⟨Q, hQ⟩ := pow_rootMultiplicity_dvd P w
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hP0)
  have hm_add : P.rootMultiplicity w = m + Q.rootMultiplicity w := by
    conv_lhs => rw [hQ]
    rw [rootMultiplicity_mul (hQ ▸ hP0), rootMultiplicity_X_sub_C_pow]
  have hQ_rm : Q.rootMultiplicity w = 0 := by omega
  have hQw : Q.eval w ≠ 0 := fun h ↦ by
    have hpos : 0 < Q.rootMultiplicity w := (rootMultiplicity_pos hQ0).mpr h; omega
  have hP_deg : P.natDegree = m + Q.natDegree := by
    rw [hQ, natDegree_mul ((monic_X_sub_C w).pow m).ne_zero hQ0,
      (monic_X_sub_C w).natDegree_pow m, natDegree_X_sub_C, mul_one]
  have hmL : m ≤ L := by omega
  have hQL : Q.natDegree ≤ L - m := by omega
  have hpow_c : ∀ j > m, ((X - C w) ^ m).coeff j = 0 := fun j hj ↦ coeff_eq_zero_of_natDegree_lt
    (by rw [(monic_X_sub_C w).natDegree_pow m, natDegree_X_sub_C, mul_one]; omega)
  have hQ_c : ∀ j > L - m, Q.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_natDegree_lt (hQL.trans_lt hj)
  have hcr_eq : P.conjReverse L =
      (C ((-starRingEnd ℂ w) ^ m) * (X - C w) ^ m) * Q.conjReverse (L - m) := by
    have hL_eq : L = m + (L - m) := (Nat.add_sub_of_le hmL).symm
    conv_lhs => rw [hL_eq, hQ]
    rw [conjReverse_mul hpow_c hQ_c, conjReverse_X_sub_C_pow_of_norm_eq_one hw m]
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hc0 : (-starRingEnd ℂ w) ^ m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr (star_ne_zero.mpr hw0))
  have hQ_cr_eval : (Q.conjReverse (L - m)).eval w ≠ 0 := by
    rw [eval_conjReverse_of_norm_eq_one hQ_c hw]
    exact mul_ne_zero (pow_ne_zero (L - m) hw0) (star_ne_zero.mpr hQw)
  have hprod0 : (C ((-starRingEnd ℂ w) ^ m) * (X - C w) ^ m) * Q.conjReverse (L - m) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc0) ((monic_X_sub_C w).pow m).ne_zero)
      fun h ↦ hQ_cr_eval (by simp [h])
  rw [hcr_eq, rootMultiplicity_mul hprod0, rootMultiplicity_C_mul hc0,
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hQ_cr_eval, add_zero]

end Polynomial

namespace AddCircle

local instance instFactTwoPiPosExtremeRayUnitCircle : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

section UnitCircleRoots

/-- Total number of unit-circle roots (counted with algebraic multiplicity) of the
conjugate-reciprocal polynomial `AddCircle.realTrigPolyEquivConjRecip L T`. -/
def unitCircleRootMult (L : ℕ) (T : realTrigPolySubspace (2 * Real.pi) L) : ℕ :=
  let _ : DecidablePred (fun w : ℂ ↦ ‖w‖ = 1) := Classical.decPred _
  ((realTrigPolyEquivConjRecip L T).1.roots.filter fun w : ℂ ↦ ‖w‖ = 1).card

/-- Definitional unfolding of `AddCircle.unitCircleRootMult`. -/
theorem unitCircleRootMult_def (L : ℕ) (T : realTrigPolySubspace (2 * Real.pi) L) :
    unitCircleRootMult L T =
      let _ : DecidablePred (fun w : ℂ ↦ ‖w‖ = 1) := Classical.decPred _
      ((realTrigPolyEquivConjRecip L T).1.roots.filter fun w : ℂ ↦ ‖w‖ = 1).card := by rfl

/-- `AddCircle.unitCircleRootMult` expressed with an arbitrary `DecidablePred`. -/
theorem unitCircleRootMult_eq_card_filter (L : ℕ) (T : realTrigPolySubspace (2 * Real.pi) L)
    [DecidablePred (fun w : ℂ ↦ ‖w‖ = 1)] :
    unitCircleRootMult L T =
      ((realTrigPolyEquivConjRecip L T).1.roots.filter fun w : ℂ ↦ ‖w‖ = 1).card := by
  rw [unitCircleRootMult_def]; convert rfl

/-- Unit-circle root multiplicity parity: for any nonzero `T ∈ nonnegTrigPolyCone L` with
spectral factor `P`, every unit-circle root `w` has multiplicity `2 * P.roots.count w` in
`realTrigPolyEquivConjRecip L T`. -/
theorem count_roots_realTrigPolyEquivConjRecip_of_norm_eq_one {L : ℕ}
    {T : realTrigPolySubspace (2 * Real.pi) L} (hT0 : T ≠ 0) {P : ℂ[X]} (hP : P.natDegree ≤ L)
    (heq : ∀ θ : ℝ,
      T.1 (θ : AddCircle (2 * Real.pi)) = ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2)
    {w : ℂ} (hw : ‖w‖ = 1) :
    (realTrigPolyEquivConjRecip L T).1.roots.count w = 2 * P.roots.count w := by
  classical
  have hT_eq := eq_trigPolyOfPolyNormSq_of_forall_eq hP heq
  have hP0 : P ≠ 0 := fun h ↦ hT0 (by rw [hT_eq, trigPolyOfPolyNormSq_eq_zero_iff]; exact h)
  have hR_eq : (realTrigPolyEquivConjRecip L T).1 = P * P.conjReverse L := by
    rw [hT_eq, realTrigPolyEquivConjRecip_trigPolyOfPolyNormSq]
  have hR0 : P * P.conjReverse L ≠ 0 := fun h ↦ hT0 <|
    (realTrigPolyEquivConjRecip L).injective (Subtype.ext (by simp [hR_eq, h]))
  rw [hR_eq, Polynomial.roots_mul hR0, Multiset.count_add, Polynomial.count_roots,
    Polynomial.count_roots, Polynomial.rootMultiplicity_conjReverse_of_norm_eq_one L hP hP0 hw,
    two_mul]

/-- Twice-factor count formula for `AddCircle.unitCircleRootMult`. -/
theorem unitCircleRootMult_eq_two_mul_card {L : ℕ}
    {T : realTrigPolySubspace (2 * Real.pi) L} (hT0 : T ≠ 0) {P : ℂ[X]} (hP : P.natDegree ≤ L)
    (heq : ∀ θ : ℝ,
      T.1 (θ : AddCircle (2 * Real.pi)) = ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2)
    [DecidablePred (fun w : ℂ ↦ ‖w‖ = 1)] :
    unitCircleRootMult L T = 2 * (P.roots.filter fun w : ℂ ↦ ‖w‖ = 1).card := by
  classical
  have hT_eq := eq_trigPolyOfPolyNormSq_of_forall_eq hP heq
  have hP0 : P ≠ 0 := fun h ↦ hT0 (by rw [hT_eq, trigPolyOfPolyNormSq_eq_zero_iff]; exact h)
  have hR_eq : (realTrigPolyEquivConjRecip L T).1 = P * P.conjReverse L := by
    rw [hT_eq, realTrigPolyEquivConjRecip_trigPolyOfPolyNormSq]
  have hR0 : P * P.conjReverse L ≠ 0 := fun h ↦ hT0 <|
    (realTrigPolyEquivConjRecip L).injective (Subtype.ext (by simp [hR_eq, h]))
  have hfilt : (P.conjReverse L).roots.filter (fun w : ℂ ↦ ‖w‖ = 1) =
      P.roots.filter (fun w : ℂ ↦ ‖w‖ = 1) := by
    ext w; rw [Multiset.count_filter, Multiset.count_filter]; split_ifs with hw
    · rw [Polynomial.count_roots, Polynomial.count_roots,
        Polynomial.rootMultiplicity_conjReverse_of_norm_eq_one L hP hP0 hw]
    · rfl
  rw [unitCircleRootMult_eq_card_filter L T, hR_eq, Polynomial.roots_mul hR0,
    Multiset.filter_add, Multiset.card_add, hfilt, two_mul]

/-- Every nonzero `T ∈ nonnegTrigPolyCone L` has `unitCircleRootMult L T ≤ 2 * L`, with equality
if and only if any spectral factor `P` has `P.natDegree = L` and all its roots on the unit circle.
-/
theorem unitCircleRootMult_eq_two_mul_iff {L : ℕ}
    {T : realTrigPolySubspace (2 * Real.pi) L} (hT0 : T ≠ 0) {P : ℂ[X]} (hP : P.natDegree ≤ L)
    (heq : ∀ θ : ℝ,
      T.1 (θ : AddCircle (2 * Real.pi)) = ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2) :
    unitCircleRootMult L T ≤ 2 * L ∧
      (unitCircleRootMult L T = 2 * L ↔ P.natDegree = L ∧ ∀ w ∈ P.roots, ‖w‖ = 1) := by
  classical
  have hcard : P.roots.card = P.natDegree := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have hsub : P.roots.filter (fun w : ℂ ↦ ‖w‖ = 1) ≤ P.roots := Multiset.filter_le _ _
  have hle_roots : (P.roots.filter fun w : ℂ ↦ ‖w‖ = 1).card ≤ P.natDegree := by
    rw [← hcard]; exact Multiset.card_le_card hsub
  rw [unitCircleRootMult_eq_two_mul_card hT0 hP heq]
  refine ⟨by omega, ⟨fun heq_card ↦ ?_, fun ⟨hdeg, hall⟩ ↦ ?_⟩⟩
  · have hfilt_eq : P.roots.filter (fun w : ℂ ↦ ‖w‖ = 1) = P.roots :=
      Multiset.eq_of_le_of_card_le hsub (by omega)
    refine ⟨by omega, fun w hw ↦ ?_⟩; rw [← hfilt_eq, Multiset.mem_filter] at hw; exact hw.2
  · rw [Multiset.filter_eq_self.mpr hall, hcard, hdeg]

end UnitCircleRoots

/-! ### 2. Extreme Rays of `AddCircle.nonnegTrigPolyCone` -/

section ExtremeRays

/-- `T` spans an extreme ray of `AddCircle.nonnegTrigPolyCone L`: `T ∈ nonnegTrigPolyCone L`,
`T ≠ 0`, and any additive decomposition `T = T₁ + T₂` within `nonnegTrigPolyCone L` satisfies
`T₁ = a₁ • T` and `T₂ = a₂ • T` for some `a₁, a₂ ≥ 0`. -/
def IsExtremeTrigPoly (L : ℕ) (T : realTrigPolySubspace (2 * Real.pi) L) : Prop :=
  T ∈ nonnegTrigPolyCone L ∧ T ≠ 0 ∧
    ∀ T₁ T₂, T₁ ∈ nonnegTrigPolyCone L → T₂ ∈ nonnegTrigPolyCone L → T = T₁ + T₂ →
      ∃ a₁ : ℝ, 0 ≤ a₁ ∧ ∃ a₂ : ℝ, 0 ≤ a₂ ∧ T₁ = a₁ • T ∧ T₂ = a₂ • T

/-- Definitional unfolding of `AddCircle.IsExtremeTrigPoly`. -/
theorem isExtremeTrigPoly_def (L : ℕ) (T : realTrigPolySubspace (2 * Real.pi) L) :
    IsExtremeTrigPoly L T ↔ T ∈ nonnegTrigPolyCone L ∧ T ≠ 0 ∧
      ∀ T₁ T₂, T₁ ∈ nonnegTrigPolyCone L → T₂ ∈ nonnegTrigPolyCone L → T = T₁ + T₂ →
        ∃ a₁ : ℝ, 0 ≤ a₁ ∧ ∃ a₂ : ℝ, 0 ≤ a₂ ∧ T₁ = a₁ • T ∧ T₂ = a₂ • T := by rfl

/-- Characterization of `AddCircle.IsExtremeTrigPoly`. -/
theorem isExtremeTrigPoly_iff {L : ℕ} {T : realTrigPolySubspace (2 * Real.pi) L} :
    IsExtremeTrigPoly L T ↔ T ∈ nonnegTrigPolyCone L ∧ T ≠ 0 ∧
      ∀ T₁ T₂, T₁ ∈ nonnegTrigPolyCone L → T₂ ∈ nonnegTrigPolyCone L → T = T₁ + T₂ →
        ∃ a₁ : ℝ, 0 ≤ a₁ ∧ ∃ a₂ : ℝ, 0 ≤ a₂ ∧ T₁ = a₁ • T ∧ T₂ = a₂ • T := by rfl

private lemma dvd_of_norm_sq_eval_exp_le :
    ∀ (n : ℕ) {P P₁ : ℂ[X]}, P.natDegree = n → P ≠ 0 → (∀ w ∈ P.roots, ‖w‖ = 1) →
      (∀ θ : ℝ, ‖P₁.eval (Complex.exp (θ * Complex.I))‖ ^ 2 ≤
        ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2) → P ∣ P₁
  | 0, P, P₁, hdeg, hP0, _, _ => by
    have hPc := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc0 : P.coeff 0 ≠ 0 := fun h ↦ hP0 (by rw [hPc, h, Polynomial.C_0])
    have hinv : P * Polynomial.C (P.coeff 0)⁻¹ = 1 := by
      nth_rw 1 [hPc]; rw [← Polynomial.C_mul, mul_inv_cancel₀ hc0, Polynomial.C_1]
    exact ⟨Polynomial.C (P.coeff 0)⁻¹ * P₁, by rw [← mul_assoc, hinv, one_mul]⟩
  | n + 1, P, P₁, hdeg, hP0, hroots, hle => by
    have hcard : P.roots.card = n + 1 := by
      rw [(IsAlgClosed.splits P).natDegree_eq_card_roots.symm, hdeg]
    obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < P.roots.card)
    have hnw : ‖w‖ = 1 := hroots w hw
    have hw_root : P.eval w = 0 := (Polynomial.mem_roots hP0).mp hw
    have hw_exp : Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
      simpa [hnw] using Complex.norm_mul_exp_arg_mul_I w
    have hP₁w : P₁.eval w = 0 := by
      have h0 := hle w.arg; rw [hw_exp, hw_root, norm_zero, zero_pow two_ne_zero] at h0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hw_root
    obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hP₁w
    have hQ0 : Q ≠ 0 := fun h ↦ hP0 (by rw [hQ, h, mul_zero])
    have hQ_deg : Q.natDegree = n := by
      have hnd : P.natDegree = 1 + Q.natDegree := by
        rw [hQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero w) hQ0,
          Polynomial.natDegree_X_sub_C]
      omega
    have hQ_roots : ∀ z ∈ Q.roots, ‖z‖ = 1 := fun z hz ↦ hroots z <| by
      rw [hQ, Polynomial.roots_mul (hQ ▸ hP0), Multiset.mem_add]; exact Or.inr hz
    have hQ_le_ne : ∀ θ : ℝ, Complex.exp (θ * Complex.I) ≠ w →
        ‖Q₁.eval (Complex.exp (θ * Complex.I))‖ ^ 2 ≤
          ‖Q.eval (Complex.exp (θ * Complex.I))‖ ^ 2 := fun θ hne ↦ by
      have h0 := hle θ
      rw [hQ, hQ₁, Polynomial.eval_mul, Polynomial.eval_mul, norm_mul, norm_mul, mul_pow,
        mul_pow] at h0
      exact le_of_mul_le_mul_left h0
        (sq_pos_of_pos (norm_pos_iff.mpr (by simpa [sub_eq_zero] using hne)))
    have hQ_le : ∀ θ : ℝ, ‖Q₁.eval (Complex.exp (θ * Complex.I))‖ ^ 2 ≤
        ‖Q.eval (Complex.exp (θ * Complex.I))‖ ^ 2 := fun θ ↦ by
      by_cases hne : Complex.exp (θ * Complex.I) ≠ w; · exact hQ_le_ne θ hne
      have heqw : Complex.exp (θ * Complex.I) = w := not_not.mp hne
      have hs_ne : ∀ k : ℕ, Complex.exp (((θ + ((k : ℝ) + 2)⁻¹ : ℝ) : ℂ) * Complex.I) ≠ w :=
        fun k heq ↦ by
          let t : ℝ := ((k : ℝ) + 2)⁻¹
          have hmul : w * Complex.exp ((t : ℂ) * Complex.I) = w := by
            rw [← heqw, ← Complex.exp_add]; convert heq using 2; dsimp only [t]; push_cast; ring
          obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp
            (mul_left_cancel₀ (heqw ▸ Complex.exp_ne_zero _) (hmul.trans (mul_one w).symm))
          have him : t = (m : ℝ) * (2 * Real.pi) := by
            simpa [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_assoc] using congrArg Complex.im hm
          have hpos : 0 < t := by dsimp only [t]; positivity
          have hlt : t < 2 * Real.pi := (inv_anti₀ (by norm_num) (by linarith) : t ≤ 2⁻¹).trans_lt
            (by linarith [Real.two_le_pi])
          rcases le_or_gt m 0 with hm0 | hm1
          · have : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0; nlinarith [Real.two_pi_pos]
          · have hle : 2 * Real.pi ≤ (m : ℝ) * (2 * Real.pi) :=
              le_mul_of_one_le_left Real.two_pi_pos.le (by exact_mod_cast hm1); linarith
      have hs_lim : Filter.Tendsto (fun k : ℕ ↦ θ + ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds θ) := by
        have hseq : (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) = (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) ∘ (· + 1) := by
          ext k; simp only [Function.comp_def, one_div]; push_cast; ring_nf
        simpa using tendsto_const_nhds.add (show Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹)
          Filter.atTop (nhds 0) by
            rw [hseq]
            exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1))
      have hc1 : Continuous fun t : ℝ ↦ ‖Q₁.eval (Complex.exp (t * Complex.I))‖ ^ 2 :=
        (continuous_norm.comp (Q₁.continuous.comp
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).pow 2
      have hc2 : Continuous fun t : ℝ ↦ ‖Q.eval (Complex.exp (t * Complex.I))‖ ^ 2 :=
        (continuous_norm.comp (Q.continuous.comp
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).pow 2
      exact le_of_tendsto_of_tendsto ((hc1.tendsto θ).comp hs_lim) ((hc2.tendsto θ).comp hs_lim)
        (Filter.Eventually.of_forall fun k ↦ hQ_le_ne _ (hs_ne k))
    obtain ⟨S, hS⟩ := dvd_of_norm_sq_eval_exp_le n hQ_deg hQ0 hQ_roots hQ_le
    exact ⟨S, by rw [hQ₁, hQ, hS, mul_assoc]⟩

private lemma not_isExtreme_of_natDegree_lt {L : ℕ}
    {T : realTrigPolySubspace (2 * Real.pi) L} (hT0 : T ≠ 0) {P : ℂ[X]} (hP_lt : P.natDegree < L)
    (heq : ∀ θ : ℝ,
      T.1 (θ : AddCircle (2 * Real.pi)) = ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2) :
    ¬ IsExtremeTrigPoly L T := by
  intro ⟨_, _, hsplit⟩
  have hP_le : P.natDegree ≤ L - 1 := by omega
  have hL : 1 ≤ L := by omega
  let P₁ : ℂ[X] := (1 / 2 : ℂ) • ((Polynomial.X + 1) * P)
  let P₂ : ℂ[X] := (1 / 2 : ℂ) • ((Polynomial.X - 1) * P)
  have hP₁_deg : P₁.natDegree ≤ L := (Polynomial.natDegree_smul_le _ _).trans <|
    Polynomial.natDegree_mul_le.trans <|
      (Nat.add_le_add (show (Polynomial.X + 1 : ℂ[X]).natDegree ≤ 1 by simp) hP_le).trans
        (by omega)
  have hP₂_deg : P₂.natDegree ≤ L := (Polynomial.natDegree_smul_le _ _).trans <|
    Polynomial.natDegree_mul_le.trans <| (Nat.add_le_add
      (show (Polynomial.X - 1 : ℂ[X]).natDegree ≤ 1 by
        rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_sub_C_le 1) hP_le).trans (by omega)
  let T₁ := trigPolyOfPolyNormSq L P₁ hP₁_deg
  let T₂ := trigPolyOfPolyNormSq L P₂ hP₂_deg
  have hsum : T = T₁ + T₂ := by
    ext x; obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change T.1 (θ : AddCircle (2 * Real.pi)) =
      T₁.1 (θ : AddCircle (2 * Real.pi)) + T₂.1 (θ : AddCircle (2 * Real.pi))
    rw [heq θ, trigPolyOfPolyNormSq_coe_apply, trigPolyOfPolyNormSq_coe_apply]
    dsimp only [P₁, P₂]
    simp only [Polynomial.eval_smul, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, smul_eq_mul, norm_mul, mul_pow]
    have hpar : ‖(1 / 2 : ℂ)‖ ^ 2 *
        (‖Complex.exp (θ * Complex.I) + 1‖ ^ 2 + ‖Complex.exp (θ * Complex.I) - 1‖ ^ 2) = 1 := by
      have hpl := parallelogram_law_with_norm ℂ (Complex.exp (θ * Complex.I)) 1
      rw [Complex.norm_exp_ofReal_mul_I, norm_one] at hpl; norm_num at hpl ⊢; linarith
    calc ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2
        = (‖(1 / 2 : ℂ)‖ ^ 2 * (‖Complex.exp (θ * Complex.I) + 1‖ ^ 2 +
            ‖Complex.exp (θ * Complex.I) - 1‖ ^ 2)) *
            ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2 := by rw [hpar, one_mul]
      _ = _ := by ring
  obtain ⟨a₁, _, _, _, hT₁, _⟩ := hsplit T₁ T₂
    (trigPolyOfPolyNormSq_mem_nonnegTrigPolyCone L P₁ hP₁_deg)
    (trigPolyOfPolyNormSq_mem_nonnegTrigPolyCone L P₂ hP₂_deg) hsum
  have hT_eq := eq_trigPolyOfPolyNormSq_of_forall_eq (hP_le.trans (Nat.sub_le L 1)) heq
  have hP0 : P ≠ 0 := fun h ↦ hT0 (by rw [hT_eq, trigPolyOfPolyNormSq_eq_zero_iff]; exact h)
  have hsm (r : ℝ) (q : ℂ[X]) : r • q = (r : ℂ) • q := by ext n; simp [Complex.real_smul]
  have hR_eq := congrArg (fun S : realTrigPolySubspace (2 * Real.pi) L ↦
    (realTrigPolyEquivConjRecip L S).1) hT₁
  rw [map_smul, SetLike.val_smul, hsm] at hR_eq; dsimp only [T₁] at hR_eq
  rw [realTrigPolyEquivConjRecip_trigPolyOfPolyNormSq, hT_eq,
    realTrigPolyEquivConjRecip_trigPolyOfPolyNormSq] at hR_eq
  have hP_c : ∀ j > L - 1, P.coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (hP_le.trans_lt hj)
  have hX1_c : ∀ j > 1, (Polynomial.X + 1 : ℂ[X]).coeff j = 0 := fun j hj ↦ by
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one,
      ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  have hX1_cr : (Polynomial.X + 1 : ℂ[X]).conjReverse 1 = Polynomial.X + 1 := by
    ext j; rcases j with _ | _ | j <;>
      simp [Polynomial.coeff_conjReverse, Polynomial.coeff_X, Polynomial.coeff_one]
  have hP₁_cr : P₁.conjReverse L = (1 / 2 : ℂ) • ((Polynomial.X + 1) * P.conjReverse (L - 1)) := by
    have hL_eq : L = 1 + (L - 1) := (Nat.add_sub_of_le hL).symm
    have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    dsimp only [P₁]
    rw [Polynomial.smul_eq_C_mul, Polynomial.conjReverse_C_mul, hhalf]
    nth_rw 1 [hL_eq]; rw [Polynomial.conjReverse_mul hX1_c hP_c, hX1_cr, Polynomial.smul_eq_C_mul]
  have hP_cr : P.conjReverse L = Polynomial.X * P.conjReverse (L - 1) := by
    have hL_eq : L = 1 + (L - 1) := (Nat.add_sub_of_le hL).symm
    have h1_c : ∀ j > 1, (1 : ℂ[X]).coeff j = 0 := fun j hj ↦ by
      rw [Polynomial.coeff_one, ite_eq_right (by omega)]
    conv_lhs => rw [hL_eq, ← one_mul P]
    rw [Polynomial.conjReverse_mul h1_c hP_c, Polynomial.conjReverse_one, pow_one]
  have hPcr0 : P * P.conjReverse (L - 1) ≠ 0 := mul_ne_zero hP0 fun h ↦ hP0 <| by
    have h2 := congrArg (fun q : ℂ[X] ↦ q.conjReverse (L - 1)) h
    simpa [Polynomial.conjReverse_conjReverse hP_c] using h2
  have hfac : ((1 / 4 : ℂ) • (Polynomial.X + 1) ^ 2) * (P * P.conjReverse (L - 1)) =
      ((a₁ : ℂ) • Polynomial.X) * (P * P.conjReverse (L - 1)) := by
    calc ((1 / 4 : ℂ) • (Polynomial.X + 1) ^ 2) * (P * P.conjReverse (L - 1))
        = P₁ * P₁.conjReverse L := by
          rw [hP₁_cr]; dsimp only [P₁]; simp only [Polynomial.smul_eq_C_mul]
          rw [show Polynomial.C (1 / 4 : ℂ) = Polynomial.C (1 / 2 : ℂ) * Polynomial.C (1 / 2 : ℂ)
            by rw [← Polynomial.C_mul]; norm_num]; ring
      _ = (a₁ : ℂ) • (P * P.conjReverse L) := hR_eq
      _ = ((a₁ : ℂ) • Polynomial.X) * (P * P.conjReverse (L - 1)) := by
          rw [hP_cr]; simp only [Polynomial.smul_eq_C_mul]; ring
  have hc0 := congrArg (fun q : ℂ[X] ↦ q.coeff 0) (mul_right_cancel₀ hPcr0 hfac)
  have hc_lhs : (((1 / 4 : ℂ) • (Polynomial.X + 1) ^ 2) : ℂ[X]).coeff 0 = 1 / 4 := by
    simp [Polynomial.smul_eq_C_mul, pow_two, Polynomial.coeff_mul]
  have hc_rhs : (((a₁ : ℂ) • Polynomial.X) : ℂ[X]).coeff 0 = 0 := by simp
  rw [hc_lhs, hc_rhs] at hc0; norm_num at hc0

/-- **Extreme-ray characterization by unit-circle root multiplicity**: for a nonzero
`T ∈ nonnegTrigPolyCone L`, `T` spans an extreme ray iff `unitCircleRootMult L T = 2 * L`. -/
theorem isExtremeTrigPoly_iff_unitCircleRootMult_eq {L : ℕ}
    {T : realTrigPolySubspace (2 * Real.pi) L} (hT : T ∈ nonnegTrigPolyCone L) (hT0 : T ≠ 0) :
    IsExtremeTrigPoly L T ↔ unitCircleRootMult L T = 2 * L := by
  obtain ⟨P, hP, heq⟩ := exists_fejerRiesz_factor hT
  have hT_eq := eq_trigPolyOfPolyNormSq_of_forall_eq hP heq
  have hP0 : P ≠ 0 := fun h ↦ hT0 (by rw [hT_eq, trigPolyOfPolyNormSq_eq_zero_iff]; exact h)
  rw [(unitCircleRootMult_eq_two_mul_iff hT0 hP heq).2]
  constructor
  · intro hExt; by_contra hnot
    by_cases hlt : P.natDegree < L
    · exact not_isExtreme_of_natDegree_lt hT0 hlt heq hExt
    have hdeg_eq : P.natDegree = L := le_antisymm hP (not_lt.mp hlt)
    obtain ⟨w, hw_mem, hnw⟩ : ∃ w ∈ P.roots, ‖w‖ ≠ 1 := by
      by_contra! hall; exact hnot ⟨hdeg_eq, hall⟩
    have hw_root : P.eval w = 0 := (Polynomial.mem_roots hP0).mp hw_mem
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hw_root
    have hQ0 : Q ≠ 0 := fun h ↦ hP0 (by rw [hQ, h, mul_zero])
    have hQ_deg : Q.natDegree = L - 1 := by
      have hnd : P.natDegree = 1 + Q.natDegree := by
        rw [hQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero w) hQ0,
          Polynomial.natDegree_X_sub_C]
      omega
    have hP_pos : 0 < P.natDegree := by
      rw [(IsAlgClosed.splits P).natDegree_eq_card_roots]
      exact Multiset.card_pos_iff_exists_mem.mpr ⟨w, hw_mem⟩
    have hL : 1 ≤ L := by omega
    by_cases hw0 : w = 0
    · have heqQ : ∀ θ : ℝ, T.1 (θ : AddCircle (2 * Real.pi)) =
          ‖Q.eval (Complex.exp (θ * Complex.I))‖ ^ 2 := fun θ ↦ by
        rw [heq θ, hQ, hw0, Polynomial.C_0, sub_zero, Polynomial.eval_mul, Polynomial.eval_X,
          norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact not_isExtreme_of_natDegree_lt hT0 (by omega : Q.natDegree < L) heqQ hExt
    · let ε : ℝ := (1 - ‖w‖) ^ 2 / 2
      have hε : 0 < ε := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hnw))) zero_lt_two
      have hQ_le : Q.natDegree ≤ L := by omega
      let T₀ := trigPolyOfPolyNormSq L Q hQ_le
      let T₁ : realTrigPolySubspace (2 * Real.pi) L := ε • T₀
      let T₂ : realTrigPolySubspace (2 * Real.pi) L := T - T₁
      have hT₁_mem : T₁ ∈ nonnegTrigPolyCone L :=
        Submodule.smul_mem _ ⟨ε, hε.le⟩ (trigPolyOfPolyNormSq_mem_nonnegTrigPolyCone L Q hQ_le)
      have hT₂_mem : T₂ ∈ nonnegTrigPolyCone L := by
        rw [mem_nonnegTrigPolyCone_iff_forall_real]; intro θ
        change 0 ≤ T.1 (θ : AddCircle (2 * Real.pi)) - ε * T₀.1 (θ : AddCircle (2 * Real.pi))
        rw [heq θ, trigPolyOfPolyNormSq_coe_apply, hQ, Polynomial.eval_mul, norm_mul, mul_pow]
        have hbd : 2 * ε ≤
            ‖(Polynomial.X - Polynomial.C w).eval (Complex.exp (θ * Complex.I))‖ ^ 2 := by
          have htri : |1 - ‖w‖| ≤ ‖Complex.exp (θ * Complex.I) - w‖ := by
            simpa [Complex.norm_exp_ofReal_mul_I] using
              abs_norm_sub_norm_le (Complex.exp (θ * Complex.I)) w
          have hsq : (1 - ‖w‖) ^ 2 ≤ ‖Complex.exp (θ * Complex.I) - w‖ ^ 2 := by
            nlinarith [sq_abs (1 - ‖w‖), abs_nonneg (1 - ‖w‖),
              norm_nonneg (Complex.exp (θ * Complex.I) - w)]
          dsimp only [ε]; simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          linarith
        nlinarith [sq_nonneg ‖Q.eval (Complex.exp (θ * Complex.I))‖]
      obtain ⟨a₁, _, _, _, hT₁_eq, _⟩ := hExt.2.2 T₁ T₂ hT₁_mem hT₂_mem (by simp [T₂])
      have hsm (r : ℝ) (q : ℂ[X]) : r • q = (r : ℂ) • q := by ext n; simp [Complex.real_smul]
      have hR_eq := congrArg (fun S : realTrigPolySubspace (2 * Real.pi) L ↦
        (realTrigPolyEquivConjRecip L S).1) hT₁_eq
      dsimp only [T₁] at hR_eq
      rw [map_smul, SetLike.val_smul, hsm, map_smul, SetLike.val_smul, hsm] at hR_eq
      dsimp only [T₀] at hR_eq
      rw [realTrigPolyEquivConjRecip_trigPolyOfPolyNormSq, hT_eq,
        realTrigPolyEquivConjRecip_trigPolyOfPolyNormSq] at hR_eq
      have hQ_c : ∀ j > L - 1, Q.coeff j = 0 := fun j hj ↦
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg.le.trans_lt hj)
      have h1_c : ∀ j > 1, (1 : ℂ[X]).coeff j = 0 := fun j hj ↦ by
        rw [Polynomial.coeff_one, ite_eq_right (by omega)]
      have hX_c : ∀ j > 1, (Polynomial.X - Polynomial.C w).coeff j = 0 := fun j hj ↦
        Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_X_sub_C_le w).trans_lt hj)
      have hQ_crL : Q.conjReverse L = Polynomial.X * Q.conjReverse (L - 1) := by
        have hL_eq : L = 1 + (L - 1) := (Nat.add_sub_of_le hL).symm
        conv_lhs => rw [hL_eq, ← one_mul Q]
        rw [Polynomial.conjReverse_mul h1_c hQ_c, Polynomial.conjReverse_one, pow_one]
      have hP_crL : P.conjReverse L =
          (Polynomial.X - Polynomial.C w).conjReverse 1 * Q.conjReverse (L - 1) := by
        have hL_eq : L = 1 + (L - 1) := (Nat.add_sub_of_le hL).symm
        conv_lhs => rw [hL_eq, hQ]; exact Polynomial.conjReverse_mul hX_c hQ_c
      have hQcr0 : Q * Q.conjReverse (L - 1) ≠ 0 := mul_ne_zero hQ0 fun h ↦ hQ0 <| by
        have h2 := congrArg (fun q : ℂ[X] ↦ q.conjReverse (L - 1)) h
        simpa [Polynomial.conjReverse_conjReverse hQ_c] using h2
      have hfac : ((ε : ℂ) • Polynomial.X) * (Q * Q.conjReverse (L - 1)) =
          ((a₁ : ℂ) • ((Polynomial.X - Polynomial.C w) *
            (Polynomial.X - Polynomial.C w).conjReverse 1)) * (Q * Q.conjReverse (L - 1)) := by
        calc ((ε : ℂ) • Polynomial.X) * (Q * Q.conjReverse (L - 1))
            = (ε : ℂ) • (Q * Q.conjReverse L) := by
              rw [hQ_crL]; simp only [Polynomial.smul_eq_C_mul]; ring
          _ = (a₁ : ℂ) • (P * P.conjReverse L) := hR_eq
          _ = _ := by rw [hP_crL]; nth_rw 1 [hQ]; simp only [Polynomial.smul_eq_C_mul]; ring
      have hpoly := mul_right_cancel₀ hQcr0 hfac
      have hc0 := congrArg (fun q : ℂ[X] ↦ q.coeff 0) hpoly
      rw [Polynomial.conjReverse_one_X_sub_C'] at hc0
      simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
        mul_zero] at hc0
      have hXw0 : ((Polynomial.X - Polynomial.C w) *
          (1 - Polynomial.C (starRingEnd ℂ w) * Polynomial.X)).coeff 0 = -w := by
        simp [Polynomial.coeff_zero_eq_eval_zero]
      rw [hXw0, mul_neg, eq_comm, neg_eq_zero, mul_eq_zero] at hc0
      have ha₁0 : (a₁ : ℂ) = 0 := hc0.resolve_right hw0
      rw [ha₁0, zero_smul] at hpoly
      have hc1 := congrArg (fun q : ℂ[X] ↦ q.coeff 1) hpoly
      simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_zero, Complex.ofReal_eq_zero] at hc1
      exact hε.ne' hc1
  · rintro ⟨hdeg, hall⟩
    refine ⟨hT, hT0, fun T₁ T₂ hT₁ hT₂ hsum ↦ ?_⟩
    have hfac : ∀ U ∈ nonnegTrigPolyCone L,
        (∀ θ : ℝ, U.1 (θ : AddCircle (2 * Real.pi)) ≤ T.1 (θ : AddCircle (2 * Real.pi))) →
        ∃ a : ℝ, 0 ≤ a ∧ U = a • T := fun U hU hUT ↦ by
      by_cases hU0 : U = 0; · exact ⟨0, le_rfl, by simp [hU0]⟩
      obtain ⟨P₁, hP₁_deg, heq₁⟩ := exists_fejerRiesz_factor hU
      have hU_eq := eq_trigPolyOfPolyNormSq_of_forall_eq hP₁_deg heq₁
      have hP₁0 : P₁ ≠ 0 := fun h ↦ hU0 (by rw [hU_eq, trigPolyOfPolyNormSq_eq_zero_iff]; exact h)
      have hle_U : ∀ θ : ℝ, ‖P₁.eval (Complex.exp (θ * Complex.I))‖ ^ 2 ≤
          ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2 := fun θ ↦ by
        rw [← heq₁ θ, ← heq θ]; exact hUT θ
      obtain ⟨S, hS⟩ := dvd_of_norm_sq_eval_exp_le L hdeg hP0 hall hle_U
      have hS0 : S ≠ 0 := fun h ↦ hP₁0 (by rw [hS, h, mul_zero])
      have hS_deg : S.natDegree = 0 := by
        have hnd : P₁.natDegree = P.natDegree + S.natDegree := by
          rw [hS, Polynomial.natDegree_mul hP0 hS0]
        omega
      have hSc := Polynomial.eq_C_of_natDegree_eq_zero hS_deg
      refine ⟨‖S.coeff 0‖ ^ 2, sq_nonneg _, ?_⟩
      ext x; obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      change U.1 (θ : AddCircle (2 * Real.pi)) =
        (‖S.coeff 0‖ ^ 2) * T.1 (θ : AddCircle (2 * Real.pi))
      rw [heq₁ θ, heq θ, hS]
      nth_rw 1 [hSc]
      rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, mul_pow, mul_comm (‖P.eval _‖ ^ 2)]
    have hle1 : ∀ θ : ℝ, T₁.1 (θ : AddCircle (2 * Real.pi)) ≤
        T.1 (θ : AddCircle (2 * Real.pi)) := fun θ ↦ by
      have ht := congrArg (fun S : realTrigPolySubspace (2 * Real.pi) L ↦
        S.1 (θ : AddCircle (2 * Real.pi))) hsum
      have hp : 0 ≤ T₂.1 (θ : AddCircle (2 * Real.pi)) :=
        (mem_nonnegTrigPolyCone_iff.mp hT₂) _
      change T.1 _ = T₁.1 _ + T₂.1 _ at ht; linarith
    have hle2 : ∀ θ : ℝ, T₂.1 (θ : AddCircle (2 * Real.pi)) ≤
        T.1 (θ : AddCircle (2 * Real.pi)) := fun θ ↦ by
      have ht := congrArg (fun S : realTrigPolySubspace (2 * Real.pi) L ↦
        S.1 (θ : AddCircle (2 * Real.pi))) hsum
      have hp : 0 ≤ T₁.1 (θ : AddCircle (2 * Real.pi)) :=
        (mem_nonnegTrigPolyCone_iff.mp hT₁) _
      change T.1 _ = T₁.1 _ + T₂.1 _ at ht; linarith
    obtain ⟨a₁, ha₁, h₁⟩ := hfac T₁ hT₁ hle1
    obtain ⟨a₂, ha₂, h₂⟩ := hfac T₂ hT₂ hle2
    exact ⟨a₁, ha₁, a₂, ha₂, h₁, h₂⟩

end ExtremeRays

end AddCircle

namespace Complex

/-- Unit-circle chord squared identity in sine-squared form:
`‖exp (θ i) - exp (φ i)‖ ^ 2 = 4 * sin ((θ - φ) / 2) ^ 2`. -/
theorem norm_exp_sub_exp_sq (θ φ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - Complex.exp (φ * Complex.I)‖ ^ 2 =
      4 * Real.sin ((θ - φ) / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  have hcos : Real.cos (θ - φ) = Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ :=
    Real.cos_sub θ φ
  have hsin_sq : 2 * Real.sin ((θ - φ) / 2) ^ 2 = 1 - Real.cos (θ - φ) := by
    have h := Real.cos_two_mul ((θ - φ) / 2)
    rw [show 2 * ((θ - φ) / 2) = θ - φ by ring, Real.cos_sq'] at h; linarith
  nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ]

end Complex

namespace Real

/-- Half-angle shift identity `4 * sin ((θ - φ) / 2) ^ 2 = 4 * cos ((θ - (φ + π)) / 2) ^ 2`. -/
theorem four_sin_sq_eq_four_cos_sq (θ φ : ℝ) :
    4 * Real.sin ((θ - φ) / 2) ^ 2 = 4 * Real.cos ((θ - (φ + Real.pi)) / 2) ^ 2 := by
  rw [show (θ - φ) / 2 = (θ - (φ + Real.pi)) / 2 + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two]

end Real

namespace AddCircle

local instance instFactTwoPiPosExtremeRaySinSq : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

section ExtremeRays

/-- **Trigonometric factorization of extreme rays**: `T : realTrigPolySubspace (2 * Real.pi) L`
spans an extreme ray of `AddCircle.nonnegTrigPolyCone L` if and only if
`T(θ) = c * ∏ j : Fin L, 4 * Real.sin ((θ - φ j) / 2) ^ 2` for some `c > 0` and `φ : Fin L → ℝ`.
-/
theorem isExtremeTrigPoly_iff_exists_prod_sin_sq {L : ℕ}
    {T : realTrigPolySubspace (2 * Real.pi) L} :
    IsExtremeTrigPoly L T ↔ ∃ c : ℝ, 0 < c ∧ ∃ φ : Fin L → ℝ, ∀ θ : ℝ,
      T.1 (θ : AddCircle (2 * Real.pi)) =
        c * ∏ j : Fin L, 4 * Real.sin ((θ - φ j) / 2) ^ 2 := by
  constructor
  · intro hExt
    have hT : T ∈ nonnegTrigPolyCone L := hExt.1
    have hT0 : T ≠ 0 := hExt.2.1
    obtain ⟨P, hP, heq⟩ := exists_fejerRiesz_factor hT
    have hT_eq := eq_trigPolyOfPolyNormSq_of_forall_eq hP heq
    have hP0 : P ≠ 0 := fun h ↦ hT0 (by rw [hT_eq, trigPolyOfPolyNormSq_eq_zero_iff]; exact h)
    have hmult := (isExtremeTrigPoly_iff_unitCircleRootMult_eq hT hT0).mp hExt
    obtain ⟨hdeg_eq, hroots⟩ := (unitCircleRootMult_eq_two_mul_iff hT0 hP heq).2.mp hmult
    have hsplit : P = Polynomial.C P.leadingCoeff *
        (P.roots.map fun w ↦ Polynomial.X - Polynomial.C w).prod :=
      (IsAlgClosed.splits P).eq_prod_roots
    have hcard : P.roots.toList.length = L := by
      rw [Multiset.length_toList, ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hdeg_eq]
    let w : Fin L → ℂ := fun j ↦ P.roots.toList[j.1]'(by omega)
    have hw_norm : ∀ j : Fin L, ‖w j‖ = 1 := fun j ↦
      hroots (w j) (Multiset.mem_toList.mp (List.getElem_mem _))
    let φ : Fin L → ℝ := fun j ↦ (w j).arg
    have hprod_eq : (P.roots.map fun z ↦ Polynomial.X - Polynomial.C z).prod =
        ∏ j : Fin L, (Polynomial.X - Polynomial.C (Complex.exp ((φ j : ℂ) * Complex.I))) := by
      have hlist : (P.roots.map fun z ↦ Polynomial.X - Polynomial.C z).prod =
          ((P.roots.toList.map fun z ↦ Polynomial.X - Polynomial.C z)).prod := by
        conv_lhs => rw [← Multiset.coe_toList P.roots]
        simp
      rw [hlist, ← Fin.prod_univ_getElem (P.roots.toList.map fun z ↦ Polynomial.X - Polynomial.C z)]
      have hlen : (P.roots.toList.map fun z ↦ Polynomial.X - Polynomial.C z).length = L := by
        rw [List.length_map, hcard]
      refine Finset.prod_bij (fun i _ ↦ ⟨i.1, hlen ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.1, hlen.symm ▸ j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun i _ ↦ ?_)
      simp only [List.getElem_map]; congr 2; have hi : i.1 < L := hlen ▸ i.2
      exact (by simpa [φ, hw_norm] using Complex.norm_mul_exp_arg_mul_I (w ⟨i.1, hi⟩) :
        Complex.exp ((φ ⟨i.1, hi⟩ : ℂ) * Complex.I) = w ⟨i.1, hi⟩).symm
    refine ⟨‖P.leadingCoeff‖ ^ 2, sq_pos_of_pos (norm_pos_iff.mpr
      (Polynomial.leadingCoeff_ne_zero.mpr hP0)), φ, fun θ ↦ ?_⟩
    rw [heq θ]; conv_lhs => rw [hsplit, hprod_eq]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, norm_mul, norm_prod, mul_pow]
    rw [← Finset.prod_pow]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ Complex.norm_exp_sub_exp_sq θ (φ j)
  · rintro ⟨c, hc, φ, heq⟩
    let P : ℂ[X] := Polynomial.C (Real.sqrt c : ℂ) *
      ∏ j : Fin L, (Polynomial.X - Polynomial.C (Complex.exp ((φ j : ℂ) * Complex.I)))
    have hmonic : (∏ j : Fin L,
        (Polynomial.X - Polynomial.C (Complex.exp ((φ j : ℂ) * Complex.I)))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
    have hP_deg : P.natDegree = L := by
      dsimp only [P]; rw [Polynomial.natDegree_C_mul (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr hc).ne'), Polynomial.natDegree_prod_of_monic _ _
        (fun j _ ↦ Polynomial.monic_X_sub_C _)]; simp
    have hP0 : P ≠ 0 := by dsimp only [P]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne')) hmonic.ne_zero
    have hP_eval : ∀ θ : ℝ, T.1 (θ : AddCircle (2 * Real.pi)) =
        ‖P.eval (Complex.exp (θ * Complex.I))‖ ^ 2 := fun θ ↦ by
      rw [heq θ]; dsimp only [P]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg c),
        mul_pow, Real.sq_sqrt hc.le, norm_prod]
      rw [← Finset.prod_pow]; congr 1
      exact Finset.prod_congr rfl fun j _ ↦ (Complex.norm_exp_sub_exp_sq θ (φ j)).symm
    have hT_eq := eq_trigPolyOfPolyNormSq_of_forall_eq (le_of_eq hP_deg) hP_eval
    have hT_mem : T ∈ nonnegTrigPolyCone L := by
      rw [hT_eq]; exact trigPolyOfPolyNormSq_mem_nonnegTrigPolyCone L P (le_of_eq hP_deg)
    have hT0 : T ≠ 0 := by
      rw [hT_eq]; exact mt (trigPolyOfPolyNormSq_eq_zero_iff L P (le_of_eq hP_deg)).mp hP0
    have hP_roots : ∀ w ∈ P.roots, ‖w‖ = 1 := fun w hw ↦ by
      dsimp only [P] at hw
      rw [Polynomial.roots_C_mul _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne')] at hw
      have hmem_prod : (∏ j : Fin L,
          (Polynomial.X - Polynomial.C (Complex.exp ((φ j : ℂ) * Complex.I)))).eval w = 0 :=
        (Polynomial.mem_roots hmonic.ne_zero).mp hw
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hmem_prod
      obtain ⟨j, _, hj⟩ := hmem_prod
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
      rw [hj, Complex.norm_exp_ofReal_mul_I]
    rw [isExtremeTrigPoly_iff_unitCircleRootMult_eq hT_mem hT0,
      (unitCircleRootMult_eq_two_mul_iff hT0 (le_of_eq hP_deg) hP_eval).2]
    exact ⟨hP_deg, hP_roots⟩

end ExtremeRays

end AddCircle

/-! ### 3. Bauer's Minimum Principle and Normalized Cone Slices -/

namespace Convex

/-- **Bauer minimum principle**: a continuous linear functional `f : StrongDual ℝ E` attains its
minimum on any nonempty compact convex subset `K` of a real normed space `E` at an extreme point
of `K`. -/
theorem exists_isMinOn_mem_extremePoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (_hK_conv : Convex ℝ K)
    (f : StrongDual ℝ E) : ∃ x ∈ K.extremePoints ℝ, IsMinOn f K x := by
  have h : IsExposed ℝ K { y ∈ K | ∀ z ∈ K, (-f) z ≤ (-f) y } := fun _ ↦ ⟨-f, rfl⟩
  obtain ⟨z, hzK, hz⟩ := hK_comp.exists_isMinOn hK_ne f.continuous.continuousOn
  obtain ⟨y, hy⟩ := (h.isCompact hK_comp).extremePoints_nonempty
    ⟨z, hzK, fun w hw ↦ neg_le_neg (hz hw)⟩
  exact ⟨y, h.isExtreme.extremePoints_subset_extremePoints hy,
    fun w hw ↦ neg_le_neg_iff.mp (hy.1.2 w hw)⟩

end Convex

namespace AddCircle

local instance instFactTwoPiPosExtremeRayConeSlice : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

section ConeSlice

/-- The normalized slice `{ T ∈ nonnegTrigPolyCone L | ℓ T = 1 }` cut out by a continuous linear
functional `ℓ : StrongDual ℝ (realTrigPolySubspace (2 * Real.pi) L)`. -/
def coneSlice (L : ℕ) (ℓ : StrongDual ℝ (realTrigPolySubspace (2 * Real.pi) L)) :
    Set (realTrigPolySubspace (2 * Real.pi) L) :=
  { T | T ∈ nonnegTrigPolyCone L ∧ ℓ T = 1 }

/-- Definitional unfolding of `AddCircle.coneSlice`. -/
theorem coneSlice_def (L : ℕ) (ℓ : StrongDual ℝ (realTrigPolySubspace (2 * Real.pi) L)) :
    coneSlice L ℓ = { T | T ∈ nonnegTrigPolyCone L ∧ ℓ T = 1 } := by rfl

/-- Membership characterization for `AddCircle.coneSlice`. -/
@[simp, grind =]
theorem mem_coneSlice_iff {L : ℕ} {ℓ : StrongDual ℝ (realTrigPolySubspace (2 * Real.pi) L)}
    {T : realTrigPolySubspace (2 * Real.pi) L} :
    T ∈ coneSlice L ℓ ↔ T ∈ nonnegTrigPolyCone L ∧ ℓ T = 1 := by rfl

/-- Convexity of `AddCircle.coneSlice L ℓ`. -/
theorem convex_coneSlice (L : ℕ) (ℓ : StrongDual ℝ (realTrigPolySubspace (2 * Real.pi) L)) :
    Convex ℝ (coneSlice L ℓ) :=
  (nonnegTrigPolyCone L).convex.inter ((convex_singleton (1 : ℝ)).linear_preimage ℓ.toLinearMap)

/-- Nonemptiness of `AddCircle.coneSlice L ℓ` when `ℓ` is strictly positive on
`nonnegTrigPolyCone L \ {0}`. -/
theorem nonempty_coneSlice_of_strictPos {L : ℕ}
    {ℓ : StrongDual ℝ (realTrigPolySubspace (2 * Real.pi) L)}
    (hℓ : ∀ T : realTrigPolySubspace (2 * Real.pi) L,
      T ∈ nonnegTrigPolyCone L → T ≠ 0 → 0 < ℓ T) : (coneSlice L ℓ).Nonempty := by
  let T₀ : realTrigPolySubspace (2 * Real.pi) L := ⟨1, one_mem_realTrigPolySubspace L⟩
  have hT₀_ne : T₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun S : realTrigPolySubspace (2 * Real.pi) L ↦
      S.1 (0 : AddCircle (2 * Real.pi))) h; simp [T₀] at h0
  have hpos : 0 < ℓ T₀ := hℓ T₀ (one_mem_nonnegTrigPolyCone L) hT₀_ne
  refine ⟨(ℓ T₀)⁻¹ • T₀, Submodule.smul_mem _ ⟨(ℓ T₀)⁻¹, inv_nonneg.mpr hpos.le⟩
    (one_mem_nonnegTrigPolyCone L), ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne']

/-- Compactness of `AddCircle.coneSlice L ℓ` when `ℓ` is strictly positive on
`nonnegTrigPolyCone L \ {0}`. -/
theorem isCompact_coneSlice {L : ℕ}
    {ℓ : StrongDual ℝ (realTrigPolySubspace (2 * Real.pi) L)}
    (hℓ : ∀ T : realTrigPolySubspace (2 * Real.pi) L,
      T ∈ nonnegTrigPolyCone L → T ≠ 0 → 0 < ℓ T) :
    IsCompact (coneSlice L ℓ) := by
  have hclosed : IsClosed (coneSlice L ℓ) :=
    (isClosed_nonnegTrigPolyCone L).inter (isClosed_singleton.preimage ℓ.continuous)
  let S_C : Set (realTrigPolySubspace (2 * Real.pi) L) :=
    (nonnegTrigPolyCone L : Set _) ∩ Metric.sphere 0 1
  have hS_comp : IsCompact S_C :=
    (isCompact_sphere (0 : realTrigPolySubspace (2 * Real.pi) L) 1).inter_left
      (isClosed_nonnegTrigPolyCone L)
  let T₀ : realTrigPolySubspace (2 * Real.pi) L := ⟨1, one_mem_realTrigPolySubspace L⟩
  have hT₀_ne : T₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun S : realTrigPolySubspace (2 * Real.pi) L ↦
      S.1 (0 : AddCircle (2 * Real.pi))) h; simp [T₀] at h0
  have hnorm_inv : ∀ U : realTrigPolySubspace (2 * Real.pi) L, U ≠ 0 → ‖‖U‖⁻¹ • U‖ = 1 :=
    fun U hU ↦ by
      change ‖(‖U‖⁻¹ • U).1‖ = 1
      rw [SetLike.val_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg U))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hU)
  have hS_ne : S_C.Nonempty := ⟨‖T₀‖⁻¹ • T₀,
    Submodule.smul_mem _ ⟨‖T₀‖⁻¹, inv_nonneg.mpr (norm_nonneg T₀)⟩ (one_mem_nonnegTrigPolyCone L),
    by simpa [Metric.mem_sphere, dist_zero_right] using hnorm_inv T₀ hT₀_ne⟩
  obtain ⟨u₀, hu₀, hmin⟩ := hS_comp.exists_isMinOn hS_ne ℓ.continuous.continuousOn
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by have hs := hu₀.2; simp [h] at hs
  have hm_pos : 0 < ℓ u₀ := hℓ u₀ hu₀.1 hu₀_ne
  have hsub : coneSlice L ℓ ⊆ Metric.closedBall 0 (ℓ u₀)⁻¹ := fun T ⟨hTC, hTℓ⟩ ↦ by
    have hT0 : T ≠ 0 := fun h ↦ by simp [h] at hTℓ
    have hu_mem : ‖T‖⁻¹ • T ∈ S_C := ⟨Submodule.smul_mem _ ⟨‖T‖⁻¹, inv_nonneg.mpr (norm_nonneg T)⟩
      hTC, by simpa [Metric.mem_sphere, dist_zero_right] using hnorm_inv T hT0⟩
    have hle : ℓ u₀ ≤ ℓ (‖T‖⁻¹ • T) := hmin hu_mem
    rw [map_smul, smul_eq_mul, hTℓ, mul_one] at hle
    rw [Metric.mem_closedBall, dist_zero_right, le_inv_comm₀ (norm_pos_iff.mpr hT0) hm_pos]
    exact hle
  exact (isCompact_closedBall (0 : realTrigPolySubspace (2 * Real.pi) L)
    (ℓ u₀)⁻¹).of_isClosed_subset hclosed hsub

/-- Every extreme point of `AddCircle.coneSlice L ℓ` spans an extreme ray of
`AddCircle.nonnegTrigPolyCone L`. -/
theorem mem_extremePoints_coneSlice_imp_isExtremeTrigPoly {L : ℕ}
    {ℓ : StrongDual ℝ (realTrigPolySubspace (2 * Real.pi) L)}
    (hℓ : ∀ T : realTrigPolySubspace (2 * Real.pi) L,
      T ∈ nonnegTrigPolyCone L → T ≠ 0 → 0 < ℓ T)
    {T : realTrigPolySubspace (2 * Real.pi) L} (hT : T ∈ (coneSlice L ℓ).extremePoints ℝ) :
    IsExtremeTrigPoly L T := by
  have hTK : T ∈ coneSlice L ℓ := extremePoints_subset hT
  have hTℓ : ℓ T = 1 := hTK.2; have hT0 : T ≠ 0 := fun h ↦ by simp [h] at hTℓ
  refine ⟨hTK.1, hT0, fun T₁ T₂ hT₁ hT₂ hsum ↦ ?_⟩
  by_cases hT₁0 : T₁ = 0
  · exact ⟨0, le_rfl, 1, zero_le_one, by simp [hT₁0], by simpa [hT₁0] using hsum.symm⟩
  by_cases hT₂0 : T₂ = 0
  · exact ⟨1, zero_le_one, 0, le_rfl, by simpa [hT₂0] using hsum.symm, by simp [hT₂0]⟩
  have h1_pos : 0 < ℓ T₁ := hℓ T₁ hT₁ hT₁0; have h2_pos : 0 < ℓ T₂ := hℓ T₂ hT₂ hT₂0
  have hsum_ℓ : ℓ T₁ + ℓ T₂ = 1 := by rw [← map_add, ← hsum, hTℓ]
  let x₁ := (ℓ T₁)⁻¹ • T₁; let x₂ := (ℓ T₂)⁻¹ • T₂
  have hx₁ : x₁ ∈ coneSlice L ℓ := ⟨Submodule.smul_mem _ ⟨(ℓ T₁)⁻¹, inv_nonneg.mpr h1_pos.le⟩ hT₁,
    by simp [x₁, inv_mul_cancel₀ h1_pos.ne']⟩
  have hx₂ : x₂ ∈ coneSlice L ℓ := ⟨Submodule.smul_mem _ ⟨(ℓ T₂)⁻¹, inv_nonneg.mpr h2_pos.le⟩ hT₂,
    by simp [x₂, inv_mul_cancel₀ h2_pos.ne']⟩
  have hseg : T ∈ openSegment ℝ x₁ x₂ := ⟨ℓ T₁, ℓ T₂, h1_pos, h2_pos, hsum_ℓ, by
    simp [x₁, x₂, smul_smul, mul_inv_cancel₀ h1_pos.ne', mul_inv_cancel₀ h2_pos.ne', hsum.symm]⟩
  have heq₁ : x₁ = T := hT.2 hx₁ hx₂ hseg
  have heq₂ : x₂ = T := hT.2 hx₂ hx₁ (let ⟨c₁, c₂, hc₁, hc₂, ha, hb⟩ := hseg
    ⟨c₂, c₁, hc₂, hc₁, add_comm c₁ c₂ ▸ ha, add_comm (c₁ • x₁) (c₂ • x₂) ▸ hb⟩)
  refine ⟨ℓ T₁, h1_pos.le, ℓ T₂, h2_pos.le, ?_, ?_⟩
  · rw [← heq₁]; simp [x₁, smul_smul, mul_inv_cancel₀ h1_pos.ne']
  · rw [← heq₂]; simp [x₂, smul_smul, mul_inv_cancel₀ h2_pos.ne']

/-- **Extreme-ray attainment on strictly positive cone slices**: given any continuous linear
functional `ℓ` strictly positive on `nonnegTrigPolyCone L \ {0}` and any objective
`obj : StrongDual ℝ (realTrigPolySubspace (2 * Real.pi) L)`, `obj` attains its minimum over
`coneSlice L ℓ` at an extreme ray `T` of `nonnegTrigPolyCone L`. -/
theorem exists_isExtremeTrigPoly_isMinOn_of_strictPos {L : ℕ}
    {ℓ : StrongDual ℝ (realTrigPolySubspace (2 * Real.pi) L)}
    (hℓ : ∀ T : realTrigPolySubspace (2 * Real.pi) L,
      T ∈ nonnegTrigPolyCone L → T ≠ 0 → 0 < ℓ T)
    (obj : StrongDual ℝ (realTrigPolySubspace (2 * Real.pi) L)) :
    ∃ T ∈ coneSlice L ℓ, IsExtremeTrigPoly L T ∧ IsMinOn obj (coneSlice L ℓ) T := by
  obtain ⟨T, hT_ext, hT_min⟩ := Convex.exists_isMinOn_mem_extremePoints
    (nonempty_coneSlice_of_strictPos hℓ) (isCompact_coneSlice hℓ) (convex_coneSlice L ℓ) obj
  exact ⟨T, extremePoints_subset hT_ext,
    mem_extremePoints_coneSlice_imp_isExtremeTrigPoly hℓ hT_ext, hT_min⟩

end ConeSlice

/-! ### 4. Nontrivial Witnesses at `L = 1` -/

section Witnesses

/-- Positive witness at `L = 1`: `θ ↦ 2 * (1 - Real.cos θ) = 4 * Real.sin (θ / 2) ^ 2`
generated by `P(z) = z - 1`. -/
def fejerExtremeWitness : realTrigPolySubspace (2 * Real.pi) 1 :=
  trigPolyOfPolyNormSq 1 (Polynomial.X - 1)
    (by rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_sub_C_le 1)

/-- Definitional unfolding of `AddCircle.fejerExtremeWitness`. -/
theorem fejerExtremeWitness_def :
    fejerExtremeWitness = trigPolyOfPolyNormSq 1 (Polynomial.X - 1)
      (by rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_sub_C_le 1) := by rfl

/-- Sine-squared formula for `AddCircle.fejerExtremeWitness`. -/
@[simp, grind =]
theorem fejerExtremeWitness_coe_apply_sin (θ : ℝ) :
    fejerExtremeWitness.1 (θ : AddCircle (2 * Real.pi)) = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [fejerExtremeWitness_def, trigPolyOfPolyNormSq_coe_apply]
  have h1 : (Polynomial.X - 1 : ℂ[X]).eval (Complex.exp (θ * Complex.I)) =
      Complex.exp (θ * Complex.I) - Complex.exp ((0 : ℝ) * Complex.I) := by simp
  rw [h1, Complex.norm_exp_sub_exp_sq, sub_zero]

/-- Cosine formula `2 * (1 - Real.cos θ)` for `AddCircle.fejerExtremeWitness`. -/
theorem fejerExtremeWitness_coe_apply (θ : ℝ) :
    fejerExtremeWitness.1 (θ : AddCircle (2 * Real.pi)) = 2 * (1 - Real.cos θ) := by
  rw [fejerExtremeWitness_coe_apply_sin]
  have h := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h; linarith

/-- Positive witness: `AddCircle.fejerExtremeWitness` spans an extreme ray of
`AddCircle.nonnegTrigPolyCone 1`. -/
theorem isExtremeTrigPoly_fejerExtremeWitness : IsExtremeTrigPoly 1 fejerExtremeWitness := by
  rw [isExtremeTrigPoly_iff_exists_prod_sin_sq]
  exact ⟨1, zero_lt_one, fun _ ↦ 0, fun θ ↦ by simp⟩

/-- Unit-circle root multiplicity of `AddCircle.fejerExtremeWitness` equals `2`. -/
theorem unitCircleRootMult_fejerExtremeWitness : unitCircleRootMult 1 fejerExtremeWitness = 2 := by
  have hmem : fejerExtremeWitness ∈ nonnegTrigPolyCone 1 := by
    rw [fejerExtremeWitness_def]; exact trigPolyOfPolyNormSq_mem_nonnegTrigPolyCone _ _ _
  exact (isExtremeTrigPoly_iff_unitCircleRootMult_eq hmem
    isExtremeTrigPoly_fejerExtremeWitness.2.1).mp isExtremeTrigPoly_fejerExtremeWitness

/-- The constant function `1` in `AddCircle.realTrigPolySubspace (2 * Real.pi) L` has
unit-circle root multiplicity `0`. -/
theorem unitCircleRootMult_one (L : ℕ) :
    unitCircleRootMult L ⟨1, one_mem_realTrigPolySubspace L⟩ = 0 := by
  classical
  have h1_eq : (⟨1, one_mem_realTrigPolySubspace L⟩ : realTrigPolySubspace (2 * Real.pi) L) =
      trigPolyOfPolyNormSq L 1 (by simp) :=
    eq_trigPolyOfPolyNormSq_of_forall_eq (by simp) fun θ ↦ by simp
  have hroots : ∀ n : ℕ, (Polynomial.X ^ n : ℂ[X]).roots = Multiset.replicate n 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Polynomial.roots_mul (mul_ne_zero (pow_ne_zero n Polynomial.X_ne_zero)
        Polynomial.X_ne_zero), ih, Polynomial.roots_X, Multiset.replicate_succ, add_comm]; rfl
  rw [unitCircleRootMult_eq_card_filter, h1_eq, realTrigPolyEquivConjRecip_trigPolyOfPolyNormSq,
    one_mul, Polynomial.conjReverse_one, hroots L, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro w hw; rw [(Multiset.mem_replicate.mp hw).2, norm_zero]; exact zero_ne_one

/-- Negative witness at `L = 1`: the constant function `1` is not an extreme ray of
`AddCircle.nonnegTrigPolyCone 1`. -/
theorem not_isExtremeTrigPoly_one :
    ¬ IsExtremeTrigPoly 1 ⟨1, one_mem_realTrigPolySubspace 1⟩ := by
  intro hExt
  have hne : (⟨1, one_mem_realTrigPolySubspace 1⟩ : realTrigPolySubspace (2 * Real.pi) 1) ≠ 0 :=
    fun h ↦ by
      have h0 := congrArg (fun S : realTrigPolySubspace (2 * Real.pi) 1 ↦
        S.1 (0 : AddCircle (2 * Real.pi))) h; simp at h0
  have hmult :=
    (isExtremeTrigPoly_iff_unitCircleRootMult_eq (one_mem_nonnegTrigPolyCone 1) hne).mp hExt
  rw [unitCircleRootMult_one 1] at hmult; omega

end Witnesses

end AddCircle
