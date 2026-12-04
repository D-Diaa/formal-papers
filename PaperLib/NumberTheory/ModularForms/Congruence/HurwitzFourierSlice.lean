module

public import PaperLib.NumberTheory.ModularForms.Congruence.HurwitzEisenstein

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Fourier Slices and Weight-Two Projection Coefficients of Hurwitz Theta Products

This module computes the exact horizontal Fourier slices, $y \to 0^+$ asymptotic bounds, and
weight-$2$ holomorphic-projection constant terms and positive Fourier coefficients (under standard
Lean axioms) for products of progression-projected Zagier Hurwitz Eisenstein series
`ModularForm.progProj a b zagierEisensteinSeries` with coset and progression-projected unary theta
series, as well as the vanishing of `ModularForm.progProj a b zagierNonholPart` when $-b$ is not
a square modulo $a$.

## Main declarations

- `PaperLib.ModularForm.fourierCoeffAtHeight_progProj_zagierNonhol_mul_cosetTheta_isBigO`,
  `PaperLib.ModularForm.holProjConstTerm_progProj_zagierNonhol_mul_cosetTheta`,
  `PaperLib.ModularForm.holProjCoeff_progProj_zagierNonhol_mul_cosetTheta`,
  `PaperLib.ModularForm.fourierCoeffAtHeight_progProj_zagierNonhol_mul_pair_isBigO`,
  `PaperLib.ModularForm.holProjConstTerm_progProj_zagierNonhol_mul_pair`,
  `PaperLib.ModularForm.holProjCoeff_progProj_zagierNonhol_mul_pair`,
  `PaperLib.ModularForm.fourierCoeffAtHeight_progProj_zagierNonhol_mul_progProj_theta_isBigO`,
  `PaperLib.ModularForm.holProjConstTerm_progProj_zagierNonhol_mul_progProj_theta`,
  `PaperLib.ModularForm.holProjCoeff_progProj_zagierNonhol_mul_progProj_theta`,
  `PaperLib.ModularForm.holProjConstTerm_progProj_zagier_mul_pair`,
  `PaperLib.ModularForm.holProjCoeff_progProj_zagier_mul_pair`,
  `PaperLib.ModularForm.holProjConstTerm_progProj_zagier_mul_progProj_theta`,
  `PaperLib.ModularForm.holProjCoeff_progProj_zagier_mul_progProj_theta`,
  `PaperLib.ModularForm.progProj_zagierNonholPart_eq_zero_of_not_isSquare`,
  `PaperLib.ModularForm.progProj_zagierEisensteinSeries_eq_holPart_of_not_isSquare`.
-/

public noncomputable section

open Asymptotics Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup MeasureTheory
open Real Set
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups ModularForm Topology

open ModularForm

namespace PaperLib.ModularForm

private lemma re_two_pi_I_mul (r : ℝ) (z : ℂ) :
    (2 * (π : ℂ) * I * (r : ℂ) * z).re = -2 * π * r * z.im := by
  rw [show (2 : ℂ) * π * I * (r : ℂ) * z = (((2 * π * r : ℝ) : ℂ) * z) * I by
      push_cast; ring,
    Complex.mul_I_re, Complex.im_ofReal_mul]
  ring

/-! ### 2. Exact Product Fourier Coefficients and Holomorphic Projections -/

section ProductFourierAndHolProj

private lemma sum_fin_cexp_orth' {a : ℕ} (ha : 0 < a) (m : ℤ) :
    ((a : ℂ))⁻¹ * ∑ j : Fin a, cexp (2 * π * I * ((j : ℕ) : ℂ) * (m : ℂ) / (a : ℂ)) =
      if (a : ℤ) ∣ m then 1 else 0 := by
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  let ζ : ℂ := cexp (2 * π * I * (m : ℂ) / (a : ℂ))
  have hpow (j : ℕ) : cexp (2 * π * I * (j : ℂ) * (m : ℂ) / (a : ℂ)) = ζ ^ j := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [show ∑ j : Fin a, cexp (2 * π * I * ((j : ℕ) : ℂ) * (m : ℂ) / (a : ℂ)) =
      ∑ j : Fin a, ζ ^ (j : ℕ) from Finset.sum_congr rfl fun j _ ↦ hpow j,
    Fin.sum_univ_eq_sum_range]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      rw [show 2 * π * I * (((a : ℤ) * q : ℤ) : ℂ) / (a : ℂ) = (q : ℂ) * (2 * π * I) by
        push_cast; field_simp [ha0], Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1, ha0]
  · have hζ_ne : ζ ≠ 1 := by
      intro h1; obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hdiv : (m : ℂ) / (a : ℂ) = (q : ℂ) := mul_left_cancel₀ h2piI (by linear_combination hq)
      have hmul : (m : ℂ) = (((a : ℤ) * q : ℤ) : ℂ) := by
        push_cast; rw [mul_comm, ← (div_eq_iff ha0).mp hdiv]
      exact hdvd ⟨q, by exact_mod_cast hmul⟩
    have hζa : ζ ^ a = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul, show (a : ℂ) * (2 * π * I * (m : ℂ) / (a : ℂ)) =
        (m : ℂ) * (2 * π * I) by field_simp [ha0], Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne, hζa, sub_self, zero_div, mul_zero]

private lemma dvd_neg_sq_sub_iff_modEq {a : ℕ} (m b : ℤ) :
    (a : ℤ) ∣ -(m ^ 2) - b ↔ -(m ^ 2) ≡ b [ZMOD a] :=
  (Int.modEq_iff_dvd.trans dvd_sub_comm).symm

private lemma ofComplex_add_div_eq_vadd' (a j : ℕ) (τ : ℍ) :
    UpperHalfPlane.ofComplex ((τ : ℂ) + (j : ℂ) / (a : ℂ)) = ((j : ℝ) / (a : ℝ)) +ᵥ τ := by
  have him : 0 < ((τ : ℂ) + (j : ℂ) / (a : ℂ)).im := by
    rw [add_im, ← ofReal_natCast, ← ofReal_natCast, ← ofReal_div, ofReal_im, add_zero]
    exact τ.im_pos
  ext; rw [UpperHalfPlane.ofComplex_apply_of_im_pos him, UpperHalfPlane.coe_mk,
    UpperHalfPlane.coe_vadd]
  push_cast; ring

private def nholSingleWeight (m₂ : ℤ) (y : ℝ) : ℂ :=
  if m₂ = 0 then ((1 / (8 * π) : ℝ) : ℂ) * ((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  else ((1 / (8 * Real.sqrt π) : ℝ) : ℂ) * ((|m₂| : ℤ) : ℂ) *
    (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m₂ : ℝ) ^ 2 * y) : ℂ)

private def nholIntTerm (a : ℕ) (b m₂ : ℤ) (τ : ℍ) : ℂ :=
  if -(m₂ ^ 2) ≡ b [ZMOD a] then
    nholSingleWeight m₂ τ.im * cexp (-2 * π * I * ((m₂ : ℂ) ^ 2) * (τ : ℂ))
  else 0

private lemma nholIntTerm_even (a : ℕ) (b m₂ : ℤ) (τ : ℍ) :
    nholIntTerm a b (-m₂) τ = nholIntTerm a b m₂ τ := by
  simp only [nholIntTerm, nholSingleWeight, neg_eq_zero, abs_neg, Int.cast_neg, neg_sq]

private lemma norm_nholIntTerm_le (a : ℕ) (b m₂ : ℤ) (τ : ℍ) :
    ‖nholIntTerm a b m₂ τ‖ ≤
      if m₂ = 0 then (1 / (8 * π)) * τ.im ^ (-(1 / 2 : ℝ))
      else (4 * π * Real.sqrt τ.im)⁻¹ * (Real.exp (-2 * π * τ.im)) ^ m₂.natAbs := by
  by_cases hm : m₂ = 0
  · subst hm
    simp only [nholIntTerm, nholSingleWeight, ↓reduceIte]
    split_ifs
    · rw [Int.cast_zero, zero_pow two_ne_zero, mul_zero, zero_mul, Complex.exp_zero,
        mul_one, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (rpow_nonneg τ.im_pos.le _)]
    · rw [norm_zero]; positivity
  · simp only [nholIntTerm, nholSingleWeight, ite_eq_right hm]
    split_ifs
    · have hmn : m₂.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
      have hterm := norm_zagierNonholTerm_le_geom τ.im_pos m₂.natAbs le_rfl
      rw [ite_eq_right hmn] at hterm
      have habs : ((|m₂| : ℤ) : ℂ) = (m₂.natAbs : ℂ) := by
        rw [← Int.natCast_natAbs, Int.cast_natCast]
      have hsqR : (m₂ : ℝ) ^ 2 = (m₂.natAbs : ℝ) ^ 2 := by
        rw [← sq_abs (m₂ : ℝ), ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have hsqC : (m₂ : ℂ) ^ 2 = (m₂.natAbs : ℂ) ^ 2 := by
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_pow, hsqR,
          Complex.ofReal_pow, Complex.ofReal_natCast]
      rw [habs, hsqR, hsqC]
      rw [show ((1 / (8 * Real.sqrt π) : ℝ) : ℂ) * (m₂.natAbs : ℂ) *
            (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m₂.natAbs : ℝ) ^ 2 * τ.im) : ℂ) *
            cexp (-2 * π * I * (m₂.natAbs : ℂ) ^ 2 * (τ : ℂ)) =
          ((1 / (8 * Real.sqrt π) : ℝ) : ℂ) * ((m₂.natAbs : ℂ) *
            (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m₂.natAbs : ℝ) ^ 2 * τ.im) : ℂ) *
            cexp (-2 * π * I * (m₂.natAbs : ℂ) ^ 2 * (τ : ℂ))) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left hterm (by positivity)).trans ?_
      have hsc : (1 / (8 * Real.sqrt π)) * (Real.sqrt π * Real.sqrt τ.im)⁻¹ ≤
          (4 * π * Real.sqrt τ.im)⁻¹ := by
        have hsq : 8 * Real.sqrt π * (Real.sqrt π * Real.sqrt τ.im) = 8 * π * Real.sqrt τ.im := by
          calc 8 * Real.sqrt π * (Real.sqrt π * Real.sqrt τ.im)
              = 8 * (Real.sqrt π * Real.sqrt π) * Real.sqrt τ.im := by ring
            _ = 8 * π * Real.sqrt τ.im := by rw [Real.mul_self_sqrt Real.pi_pos.le]
        rw [one_div, ← mul_inv, hsq]
        exact inv_anti₀ (by positivity)
          (by nlinarith [Real.pi_pos, Real.sqrt_pos.mpr τ.im_pos])
      calc (1 / (8 * Real.sqrt π)) *
              ((Real.sqrt π * Real.sqrt τ.im)⁻¹ * (Real.exp (-2 * π * τ.im)) ^ m₂.natAbs)
          = ((1 / (8 * Real.sqrt π)) * (Real.sqrt π * Real.sqrt τ.im)⁻¹) *
              (Real.exp (-2 * π * τ.im)) ^ m₂.natAbs := by ring
        _ ≤ (4 * π * Real.sqrt τ.im)⁻¹ * (Real.exp (-2 * π * τ.im)) ^ m₂.natAbs :=
            mul_le_mul_of_nonneg_right hsc (by positivity)
    · rw [norm_zero]; positivity

private lemma summable_nholIntBound (y : ℝ) (hy : 0 < y) :
    Summable (fun m₂ : ℤ ↦
      if m₂ = 0 then (1 / (8 * π)) * y ^ (-(1 / 2 : ℝ))
      else (4 * π * Real.sqrt y)⁻¹ * (Real.exp (-2 * π * y)) ^ m₂.natAbs) := by
  have hr : Summable (fun n : ℕ ↦ (4 * π * Real.sqrt y)⁻¹ * (Real.exp (-2 * π * y)) ^ n) := by
    refine Summable.mul_left _ (summable_geometric_of_lt_one (Real.exp_pos _).le ?_)
    rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
  have h1 : (1 / (8 * π)) * y ^ (-(1 / 2 : ℝ)) ≤ (4 * π * Real.sqrt y)⁻¹ := by
    rw [Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow]
    have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    field_simp [Real.pi_ne_zero, hsy.ne']; nlinarith [Real.pi_pos, hsy]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> refine hr.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) ?_
  · intro n; by_cases hn : n = 0
    · simpa [hn] using h1
    · simp [hn]
  · intro n; by_cases hn : n = 0
    · simpa [hn] using h1
    · simp [hn]

private lemma summable_nholIntTerm (a : ℕ) (b : ℤ) (τ : ℍ) :
    Summable (fun m₂ : ℤ ↦ nholIntTerm a b m₂ τ) :=
  (summable_nholIntBound τ.im τ.im_pos).of_norm_bounded (fun m₂ ↦ norm_nholIntTerm_le a b m₂ τ)

private lemma progProj_zagierNonholPart_eq_tsum_int {a : ℕ} (ha : 0 < a) (b : ℤ) (τ : ℍ) :
    progProj a b zagierNonholPart τ = ∑' m₂ : ℤ, nholIntTerm a b m₂ τ := by
  let c0 : ℂ := ((1 / (8 * π) : ℝ) : ℂ) * ((τ.im ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  let g : Fin a → ℕ → ℂ := fun j m ↦
    cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
      (((1 / (4 * Real.sqrt π) : ℝ) : ℂ) *
        (if m = 0 then (0 : ℂ)
         else (m : ℂ) *
           (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m : ℝ) ^ 2 * τ.im) : ℂ) *
           cexp (-2 * π * I * ((m : ℂ) ^ 2) *
             ((UpperHalfPlane.ofComplex ((τ : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ)) : ℍ) : ℂ))))
  have hterm_j (j : Fin a) (m : ℕ) :
      g j m =
        (cexp (2 * π * I * ((j : ℕ) : ℂ) * ((-(m : ℤ) ^ 2 - b : ℤ) : ℂ) / (a : ℂ))) *
          ((1 / (4 * Real.sqrt π) : ℝ) : ℂ) *
          (if m = 0 then (0 : ℂ)
           else (m : ℂ) *
             (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m : ℝ) ^ 2 * τ.im) : ℂ) *
             cexp (-2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ))) := by
    dsimp only [g]
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      rw [ofComplex_add_div_eq_vadd', UpperHalfPlane.coe_vadd, ← mul_assoc, ← mul_assoc]
      have hexp :
          cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
              cexp (-2 * π * I * ((m : ℂ) ^ 2) * ((((j : ℝ) / (a : ℝ) : ℝ) : ℂ) + (τ : ℂ))) =
            cexp (2 * π * I * ((j : ℕ) : ℂ) * ((-(m : ℤ) ^ 2 - b : ℤ) : ℂ) / (a : ℂ)) *
              cexp (-2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination ((1 / (4 * Real.sqrt π) : ℝ) : ℂ) * (m : ℂ) *
        (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m : ℝ) ^ 2 * τ.im) : ℂ) * hexp
  have hsum_j (j : Fin a) : Summable (g j) := by
    refine ((summable_zagierNonholPart τ).mul_left
      ((1 / (4 * Real.sqrt π) : ℝ) : ℂ)).norm.of_norm_bounded fun m ↦ ?_
    rw [hterm_j j m, mul_assoc, norm_mul,
      show 2 * π * I * ((j : ℕ) : ℂ) * ((-(m : ℤ) ^ 2 - b : ℤ) : ℂ) / (a : ℂ) =
        ((2 * π * ((j : ℕ) : ℝ) * ((-(m : ℤ) ^ 2 - b : ℤ) : ℝ) / (a : ℝ) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have him_j (j : Fin a) :
      (UpperHalfPlane.ofComplex ((τ : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ))).im = τ.im := by
    rw [ofComplex_add_div_eq_vadd']; simp
  have hprog :
      progProj a b zagierNonholPart τ =
        ((a : ℂ))⁻¹ * ∑ j : Fin a,
          (cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) * c0 + ∑' m : ℕ, g j m) := by
    rw [progProj_def, ite_eq_right ha.ne']
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zagierNonholPart_def, him_j j, mul_add, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
  have h0_sum :
      ((a : ℂ))⁻¹ * (∑ j : Fin a, cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ))) * c0 =
        nholIntTerm a b 0 τ := by
    have hce : (∑ j : Fin a, cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ))) =
        ∑ j : Fin a, cexp (2 * π * I * ((j : ℕ) : ℂ) * ((-b : ℤ) : ℂ) / (a : ℂ)) :=
      Finset.sum_congr rfl fun j _ ↦ by congr 1; push_cast; ring
    rw [hce, sum_fin_cexp_orth' ha (-b)]
    simp only [nholIntTerm, nholSingleWeight, ↓reduceIte, c0]
    have hiff : (a : ℤ) ∣ -b ↔ -(0 : ℤ) ^ 2 ≡ b [ZMOD a] := by
      simpa using dvd_neg_sq_sub_iff_modEq 0 b
    split_ifs with h1 h2 <;> simp_all
  rw [hprog, Finset.sum_add_distrib, mul_add, ← Finset.sum_mul, ← mul_assoc, h0_sum,
    ← Summable.tsum_finsetSum (fun j _ ↦ hsum_j j), ← tsum_mul_left]
  have htsum_nat :
      (∑' m : ℕ, ((a : ℂ))⁻¹ * ∑ j : Fin a, g j m) =
        ∑' m : ℕ, if m = 0 then (0 : ℂ) else 2 * nholIntTerm a b m τ := by
    refine tsum_congr fun m ↦ ?_
    simp_rw [hterm_j, ← Finset.sum_mul, ← mul_assoc, sum_fin_cexp_orth' ha (-(m : ℤ) ^ 2 - b),
      dvd_neg_sq_sub_iff_modEq]
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte, nholIntTerm, nholSingleWeight, Nat.cast_eq_zero, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg (α := ℤ) m)]
      split_ifs
      · push_cast; ring
      · simp
  rw [htsum_nat]
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat (f := fun m₂ : ℤ ↦ nholIntTerm a b m₂ τ)
    (fun m₂ ↦ nholIntTerm_even a b m₂ τ) (summable_nholIntTerm a b τ)
  have hs_two : Summable (fun m : ℕ ↦ if m = 0 then (0 : ℂ) else 2 * nholIntTerm a b m τ) := by
    rw [← summable_nat_add_iff 1]
    exact (((summable_int_iff_summable_nat_and_neg.mp
      (summable_nholIntTerm a b τ)).1).comp_injective Nat.succ_injective).const_smul 2
      |>.congr fun m ↦ by simp
  have hpnat : (2 : ℂ) * ∑' m : ℕ+, nholIntTerm a b (m : ℤ) τ =
      ∑' m : ℕ, if m = 0 then (0 : ℂ) else 2 * nholIntTerm a b m τ := by
    rw [← tsum_mul_left, tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ 2 * nholIntTerm a b (n : ℤ) τ),
      hs_two.tsum_eq_zero_add, ite_eq_left rfl, zero_add]
    exact tsum_congr fun n ↦ (ite_eq_right (Nat.succ_ne_zero n)).symm
  rw [hsplit, nsmul_eq_mul, Nat.cast_ofNat, hpnat]

private def thetaIntTerm (a : ℕ) (β m₁ : ℤ) (τ : ℍ) : ℂ :=
  if m₁ ≡ β [ZMOD a] then cexp (2 * π * I * (m₁ : ℂ) ^ 2 * (τ : ℂ)) else 0

private lemma norm_thetaIntTerm_le (a : ℕ) (β m₁ : ℤ) (τ : ℍ) :
    ‖thetaIntTerm a β m₁ τ‖ ≤ (Real.exp (-2 * π * τ.im)) ^ m₁.natAbs := by
  dsimp only [thetaIntTerm]
  split_ifs
  · rw [Complex.norm_exp, show (m₁ : ℂ) ^ 2 = (((m₁ : ℝ) ^ 2 : ℝ) : ℂ)
        by push_cast; rfl, re_two_pi_I_mul ((m₁ : ℝ) ^ 2) τ, UpperHalfPlane.coe_im,
      ← Real.exp_nat_mul, Real.exp_le_exp]
    have hsqR : (m₁.natAbs : ℝ) ≤ (m₁.natAbs : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero m₁.natAbs
    have hsq' : (m₁.natAbs : ℝ) ^ 2 = (m₁ : ℝ) ^ 2 := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs, sq_abs]
    have hsq : (m₁.natAbs : ℝ) ≤ (m₁ : ℝ) ^ 2 := hsqR.trans_eq hsq'
    have h2piy : 0 ≤ 2 * π * τ.im := by positivity
    nlinarith
  · rw [norm_zero]; positivity

private lemma summable_thetaIntBound (y : ℝ) (hy : 0 < y) :
    Summable (fun m₁ : ℤ ↦ (Real.exp (-2 * π * y)) ^ m₁.natAbs) := by
  have hr : Summable (fun n : ℕ ↦ (Real.exp (-2 * π * y)) ^ n) := by
    refine summable_geometric_of_lt_one (Real.exp_pos _).le ?_
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hr, hr.congr fun n ↦ by simp⟩

private lemma summable_thetaIntTerm (a : ℕ) (β : ℤ) (τ : ℍ) :
    Summable (fun m₁ : ℤ ↦ thetaIntTerm a β m₁ τ) :=
  (summable_thetaIntBound τ.im τ.im_pos).of_norm_bounded fun m₁ ↦ norm_thetaIntTerm_le a β m₁ τ

private lemma cosetTheta_eq_tsum_int {a : ℕ} (ha : 0 < a) (β : ℤ) (τ : ℍ) :
    cosetTheta a β τ = ∑' m₁ : ℤ, thetaIntTerm a β m₁ τ := by
  rw [cosetTheta_def]
  let φ : ℤ → ℤ := fun k ↦ (a : ℤ) * k + β
  have hφ : Function.Injective φ := fun k₁ k₂ h ↦ by
    have h0 : (a : ℤ) * (k₁ - k₂) = 0 := by dsimp [φ] at h; linarith
    exact (mul_eq_zero.mp h0).elim (fun h1 ↦ absurd (Nat.cast_eq_zero.mp h1) ha.ne') fun h2 ↦ by
      linarith
  have hrange (m₁ : ℤ) : m₁ ∈ Set.range φ ↔ m₁ ≡ β [ZMOD a] :=
    ⟨fun ⟨k, hk⟩ ↦ Int.modEq_iff_dvd.mpr ⟨-k, by rw [← hk]; dsimp [φ]; ring⟩,
      fun hm ↦ by obtain ⟨q, hq⟩ := hm.symm.dvd; exact ⟨q, by dsimp [φ]; linarith⟩⟩
  rw [← ((hφ.hasSum_iff fun m₁ hm ↦ ite_eq_right ((hrange m₁).not.mp hm)).mpr
    (summable_thetaIntTerm a β τ).hasSum).tsum_eq]
  exact tsum_congr fun k ↦ by
    dsimp only [Function.comp_apply, thetaIntTerm]
    rw [ite_eq_left ((hrange (φ k)).mp ⟨k, rfl⟩)]

private lemma norm_nholSingleWeight_le (m₂ : ℤ) {y : ℝ} (hy : 0 < y) :
    ‖nholSingleWeight m₂ y‖ ≤ (1 / (4 * π)) * y ^ (-(1 / 2 : ℝ)) := by
  by_cases hm : m₂ = 0
  · subst hm
    rw [nholSingleWeight, ite_eq_left rfl, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (rpow_nonneg hy.le _)]
    have h1 : (1 / (8 * π) : ℝ) ≤ 1 / (4 * π) := by gcongr; norm_num
    exact mul_le_mul_of_nonneg_right h1 (rpow_nonneg hy.le _)
  · simp only [nholSingleWeight, ite_eq_right hm]
    have hmR : (m₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hA : 0 < 4 * π * (m₂ : ℝ) ^ 2 * y := by positivity
    have hsqrtA : Real.sqrt (4 * π * (m₂ : ℝ) ^ 2 * y) =
        2 * Real.sqrt π * (|(m₂ : ℝ)|) * Real.sqrt y := by
      rw [show 4 * π * (m₂ : ℝ) ^ 2 * y = (2 * Real.sqrt π * |(m₂ : ℝ)|) ^ 2 * y by
            rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, sq_abs]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hΓ := (upperIncompleteGamma_neg_half_le hA).trans_eq (by rw [hsqrtA])
    have hle1 : Real.exp (-(4 * π * (m₂ : ℝ) ^ 2 * y)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have habs_pos : (0 : ℝ) < |(m₂ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
    have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.upperIncompleteGamma_nonneg _ _), Int.cast_abs, abs_abs]
    calc (1 / (8 * Real.sqrt π)) * |(m₂ : ℝ)| *
          Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m₂ : ℝ) ^ 2 * y)
        ≤ (1 / (8 * Real.sqrt π)) * |(m₂ : ℝ)| *
            (2 * (2 * Real.sqrt π * |(m₂ : ℝ)| * Real.sqrt y)⁻¹ * 1) := by
          gcongr; exact hΓ.trans (mul_le_mul_of_nonneg_left hle1 (by positivity))
      _ = (1 / (8 * π)) * y ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow]
          field_simp [hpi, habs_pos.ne', hsy]; rw [Real.sq_sqrt Real.pi_pos.le]
      _ ≤ (1 / (4 * π)) * y ^ (-(1 / 2 : ℝ)) := by
          gcongr; norm_num

private lemma intervalIntegral_cexp_two_pi_I_int (M : ℤ) :
    ∫ x in (0 : ℝ)..(1 : ℝ), cexp (2 * π * I * (M : ℂ) * (x : ℂ)) =
      if M = 0 then 1 else 0 := by
  split_ifs with hM
  · simp [hM]
  · have hc : (2 * π * I * (M : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (Int.cast_ne_zero.mpr hM)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (2 * π * I * (M : ℂ))⁻¹ * cexp (2 * π * I * (M : ℂ) * (t : ℂ)))
          (cexp (2 * π * I * (M : ℂ) * (x : ℂ))) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (2 * π * I * (M : ℂ)) * (t : ℂ))
          (2 * π * I * (M : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * π * I * (M : ℂ))
      convert h1.cexp.const_mul (2 * π * I * (M : ℂ))⁻¹ using 1; field_simp [hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦
        cexp (2 * π * I * (M : ℂ) * (x : ℂ))).intervalIntegrable 0 1),
      Complex.ofReal_one, mul_one,
      show 2 * (π : ℂ) * I * (M : ℂ) = (M : ℂ) * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
    simp

private lemma mem_box_of_sq_sub_sq_eq {k : ℕ} (hk : 0 < k) {m₁ m₂ : ℤ}
    (h : m₁ ^ 2 - m₂ ^ 2 = (k : ℤ)) :
    (m₁, m₂) ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
  have hprod : (|m₁| - |m₂|) * (|m₁| + |m₂|) = (k : ℤ) := by
    linear_combination h + sq_abs m₁ - sq_abs m₂
  have hpos_sum : 0 < |m₁| + |m₂| := by
    by_contra hle
    have h0 : |m₁| + |m₂| = 0 := by linarith [abs_nonneg m₁, abs_nonneg m₂]
    rw [h0, mul_zero] at hprod; omega
  have hpos_diff_pos : 0 < |m₁| - |m₂| := by nlinarith
  have hpos_diff : 1 ≤ |m₁| - |m₂| := by omega
  have hle_sum : |m₁| + |m₂| ≤ (k : ℤ) := by nlinarith
  exact Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (abs_le.mp (by linarith [abs_nonneg m₂])),
      Finset.mem_Icc.mpr (abs_le.mp (by linarith [abs_nonneg m₁]))⟩

private lemma fourierCoeffAtHeight_progProj_zagierNonhol_mul_cosetTheta {a : ℕ} (ha : 0 < a)
    (b β : ℤ) {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 < y) :
    fourierCoeffAtHeight 1
        (fun τ ↦ progProj a b zagierNonholPart τ * cosetTheta a β τ) (k : ℤ) y =
      ∑ p ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ (Finset.Icc (-(k : ℤ)) (k : ℤ)),
        if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ p.1 ≡ β [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a] then
          nholSingleWeight p.2 y
        else 0 := by
  rw [fourierCoeffAtHeight_def, ite_eq_left ⟨hy, one_ne_zero⟩, Nat.cast_one, inv_one, one_mul]
  let τ : ℝ → ℍ := fun x ↦ UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)
  have hτ_coe (x : ℝ) : ((τ x : ℍ) : ℂ) = (x : ℂ) + (y : ℂ) * I := by
    dsimp only [τ]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy), UpperHalfPlane.coe_mk]
  have hτ_im (x : ℝ) : (τ x).im = y := by rw [← UpperHalfPlane.coe_im, hτ_coe]; simp
  let F : ℤ × ℤ → ℝ → ℂ := fun p x ↦
    thetaIntTerm a β p.1 (τ x) * nholIntTerm a b p.2 (τ x) *
      cexp (-2 * π * I * ((k : ℤ) : ℂ) * ((τ x : ℍ) : ℂ))
  have hprod_x (x : ℝ) :
      progProj a b zagierNonholPart (τ x) * cosetTheta a β (τ x) *
          cexp (-2 * π * I * ((k : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (1 : ℂ)) =
        ∑' p : ℤ × ℤ, F p x := by
    rw [div_one, ← hτ_coe x, mul_comm (progProj a b zagierNonholPart (τ x)),
      cosetTheta_eq_tsum_int ha β (τ x), progProj_zagierNonholPart_eq_tsum_int ha b (τ x),
      tsum_mul_tsum_of_summable_norm (summable_thetaIntTerm a β (τ x)).norm
        (summable_nholIntTerm a b (τ x)).norm, ← tsum_mul_right]
  let u₁ : ℤ → ℝ := fun m₁ ↦ (Real.exp (-2 * π * y)) ^ m₁.natAbs
  let u₂ : ℤ → ℝ := fun m₂ ↦
    if m₂ = 0 then (1 / (8 * π)) * y ^ (-(1 / 2 : ℝ))
    else (4 * π * Real.sqrt y)⁻¹ * (Real.exp (-2 * π * y)) ^ m₂.natAbs
  have hF_bd (p : ℤ × ℤ) (x : ℝ) : ‖F p x‖ ≤ u₁ p.1 * u₂ p.2 * Real.exp (2 * π * (k : ℝ) * y) := by
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_exp, hτ_coe,
      show -2 * (π : ℂ) * I * ((k : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) =
        2 * π * I * (((-(k : ℝ) : ℝ) : ℂ)) * ((x : ℂ) + (y : ℂ) * I) by push_cast; ring,
      re_two_pi_I_mul]
    have hre : -2 * π * -(k : ℝ) * ((x : ℂ) + (y : ℂ) * I).im = 2 * π * (k : ℝ) * y := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (by simpa [u₁, hτ_im] using norm_thetaIntTerm_le a β p.1 (τ x))
      (by simpa [u₂, hτ_im] using norm_nholIntTerm_le a b p.2 (τ x))
      (norm_nonneg _) (by positivity)) (Real.exp_pos _).le
  have hF_cont (p : ℤ × ℤ) : Continuous (F p) := by
    have hτ_cont : Continuous τ := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr <| by
      change Continuous fun x : ℝ ↦ ((τ x : ℍ) : ℂ); simp_rw [hτ_coe]; fun_prop
    have h1 : Continuous (fun x : ℝ ↦ thetaIntTerm a β p.1 (τ x)) := by
      dsimp only [thetaIntTerm]; split_ifs
      · exact Complex.continuous_exp.comp
          (continuous_const.mul (UpperHalfPlane.continuous_coe.comp hτ_cont))
      · exact continuous_const
    have h2 : Continuous (fun x : ℝ ↦ nholIntTerm a b p.2 (τ x)) := by
      dsimp only [nholIntTerm]; simp_rw [hτ_im]; split_ifs
      · exact continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (UpperHalfPlane.continuous_coe.comp hτ_cont)))
      · exact continuous_const
    exact (h1.mul h2).mul (Complex.continuous_exp.comp
      (continuous_const.mul (UpperHalfPlane.continuous_coe.comp hτ_cont)))
  have hF_int (p : ℤ × ℤ) : Integrable (F p) (volume.restrict (Set.Ioc 0 1)) :=
    (hF_cont p).integrableOn_Ioc
  have hF_sum : Summable (fun p : ℤ × ℤ ↦ ∫ x in Set.Ioc (0 : ℝ) 1, ‖F p x‖) := by
    have hu_sum : Summable (fun p : ℤ × ℤ ↦ u₁ p.1 * u₂ p.2 * Real.exp (2 * π * (k : ℝ) * y)) := by
      have hu₁ : ∀ m₁ : ℤ, 0 ≤ u₁ m₁ := fun m₁ ↦ by dsimp [u₁]; positivity
      have hu₂ : ∀ m₂ : ℤ, 0 ≤ u₂ m₂ := fun m₂ ↦ by dsimp [u₂]; split_ifs <;> positivity
      refine ((summable_mul_of_summable_norm (summable_thetaIntBound y hy).norm
        (summable_nholIntBound y hy).norm).mul_right
        (Real.exp (2 * π * (k : ℝ) * y))).congr fun p ↦ ?_
      dsimp only [u₁, u₂]
    refine hu_sum.of_nonneg_of_le (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hmono := setIntegral_mono_on (hF_int p).norm
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x _ ↦ hF_bd p x
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul] at hmono
    exact hmono
  rw [Nat.cast_one, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc (fun x _ ↦ by
      simpa only [Nat.cast_one] using hprod_x x),
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hslice (p : ℤ × ℤ) :
      ∫ x in Set.Ioc (0 : ℝ) 1, F p x =
        if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ p.1 ≡ β [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a] then
          nholSingleWeight p.2 y
        else 0 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    by_cases hmod : p.1 ≡ β [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a]
    · have hF_rw (x : ℝ) :
          F p x =
            (nholSingleWeight p.2 y *
                (Real.exp (-2 * π * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2 - k) * y) : ℂ)) *
              cexp (2 * π * I * ((p.1 ^ 2 - p.2 ^ 2 - (k : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
        dsimp only [F, thetaIntTerm, nholIntTerm]
        rw [ite_eq_left hmod.1, ite_eq_left hmod.2, hτ_coe, hτ_im]
        have hexp :
            cexp (2 * π * I * (p.1 : ℂ) ^ 2 * ((x : ℂ) + (y : ℂ) * I)) *
                cexp (-2 * π * I * (p.2 : ℂ) ^ 2 * ((x : ℂ) + (y : ℂ) * I)) *
                cexp (-2 * π * I * ((k : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I)) =
              (Real.exp (-2 * π * ((p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2 - k) * y) : ℂ) *
                cexp (2 * π * I * ((p.1 ^ 2 - p.2 ^ 2 - (k : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast
          linear_combination 2 * (π : ℂ) * (((p.1 : ℂ) ^ 2 - (p.2 : ℂ) ^ 2 - k) * y) * I_sq
        linear_combination nholSingleWeight p.2 y * hexp
      simp_rw [hF_rw, intervalIntegral.integral_const_mul, intervalIntegral_cexp_two_pi_I_int]
      by_cases hk_eq : p.1 ^ 2 - p.2 ^ 2 = (k : ℤ)
      · have h0 : p.1 ^ 2 - p.2 ^ 2 - (k : ℤ) = 0 := sub_eq_zero.mpr hk_eq
        have h0R : (p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2 - k = 0 := by exact_mod_cast h0
        simp [hk_eq, hmod.1, hmod.2, h0R]
      · have hne : p.1 ^ 2 - p.2 ^ 2 - (k : ℤ) ≠ 0 := sub_ne_zero.mpr hk_eq
        simp [hk_eq, hne]
    · have hzero : ∀ x : ℝ, F p x = 0 := fun x ↦ by
        dsimp only [F, thetaIntTerm, nholIntTerm]
        by_cases h1 : p.1 ≡ β [ZMOD a]
        · simp [h1, show ¬ -(p.2 ^ 2) ≡ b [ZMOD a] from fun h2 ↦ hmod ⟨h1, h2⟩]
        · simp [h1]
      simp_rw [hzero]; simp [show ¬ (p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧
        p.1 ≡ β [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a]) from fun h ↦ hmod h.2]
  simp_rw [hslice]
  exact tsum_eq_sum fun p hp ↦ ite_eq_right fun h ↦ absurd (mem_box_of_sq_sub_sq_eq hk h.1) hp

private lemma holProjConstTerm_eq_zero_of_isBigO {f : ℍ → ℂ} (hfcont : Continuous f)
    (hfO : f =O[atImInfty] (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ)))) :
    Tendsto (fun y : ℝ ↦ fourierCoeffAtHeight 1 f 0 y) atTop (𝓝 0) ∧
      holProjConstTerm 1 f = 0 := by
  have _ := hfcont
  rw [isBigO_iff] at hfO
  obtain ⟨C, hC⟩ := hfO
  rw [Filter.Eventually, atImInfty, Filter.mem_comap] at hC
  obtain ⟨S, hS, hle⟩ := hC
  obtain ⟨Y, hY⟩ := mem_atTop_sets.mp hS
  have htend : Tendsto (fun y : ℝ ↦ fourierCoeffAtHeight 1 f 0 y) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (g := fun y : ℝ ↦ |C| * y ^ (-(1 / 2 : ℝ)))
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [eventually_ge_atTop (max Y 1)] with y hy
      have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one ((le_max_right Y 1).trans hy)
      rw [fourierCoeffAtHeight_def, ite_eq_left ⟨hy0, one_ne_zero⟩, Nat.cast_one, inv_one, one_mul]
      have hbd : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
          ‖f (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
            cexp (-2 * π * I * ((0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) / (1 : ℂ))‖ ≤
            |C| * y ^ (-(1 / 2 : ℝ)) := fun x _ ↦ by
        let τx : ℍ := UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)
        have him : τx.im = y := by
          simp [τx, UpperHalfPlane.ofComplex_apply_of_im_pos
            (show 0 < ((x : ℂ) + (y : ℂ) * I).im by simpa using hy0)]
        have hτ_le : ‖f τx‖ ≤ C * ‖τx.im ^ (-(1 / 2 : ℝ))‖ :=
          hle (hY τx.im (him ▸ ((le_max_left Y 1).trans hy)))
        rw [him, Real.norm_of_nonneg (rpow_nonneg hy0.le _)] at hτ_le
        simpa [τx] using hτ_le.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (rpow_nonneg hy0.le _))
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
    · simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul |C|
  exact ⟨htend, holProjConstTerm_eq_of_tendsto htend⟩

private lemma progProj_zagierNonhol_asymptotic {a : ℕ} (ha : 0 < a) (b : ℤ) :
    progProj a b zagierNonholPart =O[atImInfty] (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rw [show progProj a b zagierNonholPart = fun τ : ℍ ↦ ((a : ℂ))⁻¹ *
      (∑ j : Fin a, fun w : ℍ ↦
        cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
          zagierNonholPart (UpperHalfPlane.ofComplex ((w : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ)))) τ by
    ext τ; rw [progProj_def, ite_eq_right ha.ne', Finset.sum_apply]]
  have hterm (j : Fin a) :
      (fun w : ℍ ↦ zagierNonholPart (UpperHalfPlane.ofComplex ((w : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ))))
        =O[atImInfty] (fun w : ℍ ↦ (w.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have him (w : ℍ) :
        (UpperHalfPlane.ofComplex ((w : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ))).im = w.im := by
      have hpos : 0 < ((w : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ)).im := by
        rw [add_im, ← ofReal_natCast, ← ofReal_natCast, ← ofReal_div, ofReal_im, add_zero]
        exact w.im_pos
      simp [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
    have ht : Tendsto (fun w : ℍ ↦ UpperHalfPlane.ofComplex ((w : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ)))
        atImInfty atImInfty := by
      rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
      simp_rw [Function.comp_def, him]; exact tendsto_comap
    simpa [Function.comp_def, him] using zagierNonholPart_asymptotic.comp_tendsto ht
  exact (IsBigO.sum fun j _ ↦ (hterm j).const_mul_left _).const_mul_left _

private lemma isBigO_nholSingleWeight (m₂ : ℤ) :
    (fun y : ℝ ↦ nholSingleWeight m₂ y) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun y : ℝ ↦ y ^ ((1 / 2 : ℝ) - 1)) := by
  refine IsBigO.of_bound (1 / (4 * π)) ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.norm_of_nonneg (rpow_nonneg hy.le _)]
  exact norm_nholSingleWeight_le m₂ hy

private lemma integrableOn_nholSingleWeight {k : ℕ} (hk : 0 < k) (m₂ : ℤ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn
      (fun y : ℝ ↦ nholSingleWeight m₂ y * cexp (-(4 * π * (k : ℝ) * y : ℝ)) * ((y ^ s : ℝ) : ℂ))
      (Set.Ioi 0) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_pos : (0 : ℝ) < 4 * π * (k : ℝ) := by positivity
  have hdom : IntegrableOn
      (fun y : ℝ ↦ (1 / (4 * π)) * (y ^ ((s + 1 / 2) - 1) * Real.exp (-(4 * π * (k : ℝ) * y))))
      (Set.Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by linarith : 0 < s + 1 / 2) hk_pos
      le_rfl).const_mul _
  have hcont : ContinuousOn
      (fun y : ℝ ↦ nholSingleWeight m₂ y * cexp (-(4 * π * (k : ℝ) * y : ℝ)) * ((y ^ s : ℝ) : ℂ))
      (Set.Ioi 0) := by
    have hrp : ContinuousOn (fun y : ℝ ↦ ((y ^ s : ℝ) : ℂ)) (Set.Ioi 0) :=
      Complex.continuous_ofReal.comp_continuousOn fun y hy ↦
        (Real.continuousAt_rpow_const y s (Or.inl (Set.mem_Ioi.mp hy).ne')).continuousWithinAt
    have hw : ContinuousOn (fun y : ℝ ↦ nholSingleWeight m₂ y) (Set.Ioi 0) := by
      by_cases hm : m₂ = 0
      · simp only [nholSingleWeight, hm, ↓reduceIte]
        exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn fun y hy ↦
          (Real.continuousAt_rpow_const y _ (Or.inl (Set.mem_Ioi.mp hy).ne')).continuousWithinAt)
      · simp only [nholSingleWeight, ite_eq_right hm]
        have hΓ : ContinuousOn (fun y : ℝ ↦
            Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m₂ : ℝ) ^ 2 * y)) (Set.Ioi 0) :=
          (Real.continuousOn_upperIncompleteGamma_Ioi _).comp
            (continuous_const.mul continuous_id).continuousOn fun y hy ↦
            by have hmR : (m₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm; exact mul_pos (by positivity) hy
        exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΓ)
    exact (hw.mul (by fun_prop : Continuous fun y : ℝ ↦
      cexp (-(4 * π * (k : ℝ) * y : ℝ))).continuousOn).mul hrp
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [norm_mul, norm_mul, show -(4 * π * (k : ℝ) * y : ℝ) = ((- (4 * π * (k : ℝ) * y) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (rpow_nonneg hy.le _)]
  have h1 := norm_nholSingleWeight_le m₂ hy
  have hpow : y ^ (-(1 / 2 : ℝ)) * y ^ s = y ^ ((s + 1 / 2) - 1) := by
    rw [← Real.rpow_add hy]; congr 1; ring
  calc ‖nholSingleWeight m₂ y‖ * Real.exp (-(4 * π * (k : ℝ) * y)) * y ^ s
      ≤ (1 / (4 * π)) * y ^ (-(1 / 2 : ℝ)) * Real.exp (-(4 * π * (k : ℝ) * y)) * y ^ s := by
        gcongr
    _ = (1 / (4 * π)) * (y ^ ((s + 1 / 2) - 1) * Real.exp (-(4 * π * (k : ℝ) * y))) := by
        rw [← hpow]; ring

private lemma tendsto_nholSingleWeight_mellin {k : ℕ} (hk : 0 < k) {p : ℤ × ℤ}
    (hp : p.1 ^ 2 - p.2 ^ 2 = (k : ℤ)) :
    Tendsto
      (fun s : ℝ ↦
        (((4 * π * (k : ℝ) : ℝ) : ℂ)) *
          ∫ y in Set.Ioi (0 : ℝ),
            nholSingleWeight p.2 y * cexp (-(4 * π * (k : ℝ) * y : ℝ)) * ((y ^ s : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (((1 / 4 : ℚ) * ((|p.1| - |p.2| : ℤ) : ℚ) : ℚ) : ℂ)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hB : 0 < 4 * π * (k : ℝ) := by positivity
  by_cases hm₂ : p.2 = 0
  · simp only [nholSingleWeight, hm₂, ↓reduceIte, abs_zero, sub_zero]
    have hsqrt_k : Real.sqrt (k : ℝ) = |(p.1 : ℝ)| := by
      have hp1_sq : (k : ℝ) = |(p.1 : ℝ)| ^ 2 := by
        rw [sq_abs]; exact_mod_cast (by rw [← hp, hm₂]; ring : (k : ℤ) = p.1 ^ 2)
      rw [hp1_sq, Real.sqrt_sq (abs_nonneg _)]
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have ht_real : (4 * π * (k : ℝ)) * ((1 / (8 * π)) * Real.sqrt (π / (4 * π * (k : ℝ)))) =
        (((1 / 4 : ℚ) * ((|p.1| : ℤ) : ℚ) : ℚ) : ℝ) := by
      have hsq : Real.sqrt (π / (4 * π * (k : ℝ))) = 1 / (2 * Real.sqrt (k : ℝ)) := by
        rw [show π / (4 * π * (k : ℝ)) = 1 / (4 * (k : ℝ)) by field_simp [Real.pi_ne_zero],
          Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num), hsq4]
      rw [hsq, hsqrt_k]; push_cast
      have hp1_pos : (0 : ℝ) < |(p.1 : ℝ)| := hsqrt_k ▸ Real.sqrt_pos.mpr hkR
      field_simp [Real.pi_ne_zero, hp1_pos.ne']
      rw [← hsqrt_k, Real.sq_sqrt hkR.le]; ring
    have ht1 := (tendsto_integral_Ioi_rpow_neg_half_mul_exp hB).const_mul
      ((((4 * π * (k : ℝ) : ℝ) : ℂ)) * ((1 / (8 * π) : ℝ) : ℂ))
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc (4 * π * (k : ℝ)), ht_real,
      Complex.ofReal_ratCast] at ht1
    refine ht1.congr fun s ↦ ?_
    rw [Complex.ofReal_mul, mul_assoc ((4 * π * (k : ℝ) : ℝ) : ℂ), ← integral_const_mul]
    exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring)
  · simp only [nholSingleWeight, ite_eq_right hm₂]
    let A : ℝ := 4 * π * (p.2 : ℝ) ^ 2
    let B : ℝ := 4 * π * (k : ℝ)
    have hm₂R : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm₂
    have hA : 0 < A := by positivity
    have hAB : A + B = 4 * π * (p.1 : ℝ) ^ 2 := by
      have hpR : (p.1 : ℝ) ^ 2 - (p.2 : ℝ) ^ 2 = (k : ℝ) := by exact_mod_cast hp
      dsimp only [A, B]; linear_combination -4 * π * hpR
    have hsqrtA : Real.sqrt A = 2 * Real.sqrt π * |(p.2 : ℝ)| := by
      dsimp only [A]
      rw [show 4 * π * (p.2 : ℝ) ^ 2 = (2 * Real.sqrt π * |(p.2 : ℝ)|) ^ 2 by
            rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, sq_abs]; ring,
        Real.sqrt_sq (mul_nonneg (by positivity) (abs_nonneg _))]
    have hsqrtAB : Real.sqrt (A + B) = 2 * Real.sqrt π * |(p.1 : ℝ)| := by
      rw [hAB, show 4 * π * (p.1 : ℝ) ^ 2 = (2 * Real.sqrt π * |(p.1 : ℝ)|) ^ 2 by
            rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, sq_abs]; ring,
        Real.sqrt_sq (mul_nonneg (by positivity) (abs_nonneg _))]
    have ht_real : (4 * π * (k : ℝ)) * ((1 / (8 * Real.sqrt π)) * ((|p.2| : ℤ) : ℝ) *
        (2 * Real.sqrt π / (Real.sqrt A * (Real.sqrt (A + B) + Real.sqrt A)))) =
        (((1 / 4 : ℚ) * ((|p.1| - |p.2| : ℤ) : ℚ) : ℚ) : ℝ) := by
      have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hp2_pos : (0 : ℝ) < |(p.2 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm₂)
      have hsum_pos : (0 : ℝ) < |(p.1 : ℝ)| + |(p.2 : ℝ)| := by linarith [abs_nonneg (p.1 : ℝ)]
      have hdiff_sq : (k : ℝ) = (|(p.1 : ℝ)| - |(p.2 : ℝ)|) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|) := by
        rw [mul_comm, ← sq_sub_sq, sq_abs, sq_abs]; exact_mod_cast hp.symm
      rw [hsqrtA, hsqrtAB, hdiff_sq]; push_cast
      field_simp [hpi, hp2_pos.ne', hsum_pos.ne']
      rw [Real.sq_sqrt Real.pi_pos.le]; ring
    have ht1 := (tendsto_integral_Ioi_upperIncompleteGamma_neg_half_mul_exp hA hB).const_mul
      ((((4 * π * (k : ℝ) : ℝ) : ℂ)) * (((1 / (8 * Real.sqrt π) : ℝ) : ℂ) * ((|p.2| : ℤ) : ℂ)))
    have ht_eq : 4 * π * (k : ℝ) * (1 / (8 * Real.sqrt π) * ((|p.2| : ℤ) : ℝ)) *
        (2 * Real.sqrt π / (Real.sqrt A * (Real.sqrt (A + 4 * π * (k : ℝ)) + Real.sqrt A))) =
        (((1 / 4 : ℚ) * ((|p.1| - |p.2| : ℤ) : ℚ) : ℚ) : ℝ) := by
      simpa [B, mul_assoc] using ht_real
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ht_eq, Complex.ofReal_ratCast] at ht1
    have hpref : (((4 * π * (k : ℝ) * (1 / (8 * Real.sqrt π) * ((|p.2| : ℤ) : ℝ)) : ℝ) : ℂ)) =
        ((4 * π * (k : ℝ) : ℝ) : ℂ) *
          (((1 / (8 * Real.sqrt π) : ℝ) : ℂ) * ((|p.2| : ℤ) : ℂ)) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
    refine ht1.congr fun s ↦ ?_
    rw [hpref, mul_assoc ((4 * π * (k : ℝ) : ℝ) : ℂ), ← integral_const_mul]
    refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_)
    dsimp only [A, B]; ring

private lemma holProjCoeff_of_box_formula {P : ℍ → ℂ} {k : ℕ} (hk : 0 < k)
    (cond : ℤ × ℤ → Prop) [DecidablePred cond]
    (hfc : ∀ y : ℝ, 0 < y →
      fourierCoeffAtHeight 1 P (k : ℤ) y =
        ∑ p ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ (Finset.Icc (-(k : ℤ)) (k : ℤ)),
          if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then nholSingleWeight p.2 y else 0) :
    ((fun y : ℝ ↦ fourierCoeffAtHeight 1 P (k : ℤ) y) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        (fun y : ℝ ↦ y ^ ((1 / 2 : ℝ) - 1))) ∧
    (∀ᶠ s : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), IntegrableOn
      (fun y : ℝ ↦ fourierCoeffAtHeight 1 P (k : ℤ) y *
        cexp (-(4 * π * (k : ℝ) / (1 : ℕ) * y : ℝ)) * ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ))
      (Set.Ioi 0)) ∧
    Tendsto
      (fun s : ℝ ↦
        (((4 * π * (k : ℝ) / (1 : ℕ) : ℝ) ^ (2 - 1) / Real.Gamma ((2 - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          ∫ y in Set.Ioi (0 : ℝ), fourierCoeffAtHeight 1 P (k : ℤ) y *
            cexp (-(4 * π * (k : ℝ) / (1 : ℕ) * y : ℝ)) * ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (((1 / 4 : ℚ) * ∑ p ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ
          (Finset.Icc (-(k : ℤ)) (k : ℤ)),
        if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then ((|p.1| - |p.2| : ℤ) : ℚ)
        else 0 : ℚ) : ℂ)) ∧
    holProjCoeff 2 1 P k =
      (((1 / 4 : ℚ) * ∑ p ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ
          (Finset.Icc (-(k : ℤ)) (k : ℤ)),
        if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then ((|p.1| - |p.2| : ℤ) : ℚ)
        else 0 : ℚ) : ℂ) := by
  let S := (Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ (Finset.Icc (-(k : ℤ)) (k : ℤ))
  have hO : (fun y : ℝ ↦ fourierCoeffAtHeight 1 P (k : ℤ) y) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun y : ℝ ↦ y ^ ((1 / 2 : ℝ) - 1)) := by
    have hsumO : (fun y : ℝ ↦ ∑ p ∈ S,
          if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then nholSingleWeight p.2 y else 0)
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun y : ℝ ↦ y ^ ((1 / 2 : ℝ) - 1)) := by
      rw [show (fun y : ℝ ↦ ∑ p ∈ S,
            if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then nholSingleWeight p.2 y else 0) =
          ∑ p ∈ S, (fun y : ℝ ↦
            if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then nholSingleWeight p.2 y else 0) from
        by ext y; simp]
      refine IsBigO.sum fun p _ ↦ ?_
      by_cases hp : p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p
      · rw [show (fun y : ℝ ↦ if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then
            nholSingleWeight p.2 y else 0) = fun y ↦ nholSingleWeight p.2 y from
          funext fun _ ↦ ite_eq_left hp]
        exact isBigO_nholSingleWeight p.2
      · rw [show (fun y : ℝ ↦ if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then
            nholSingleWeight p.2 y else 0) = 0 from funext fun _ ↦ ite_eq_right hp]
        exact Asymptotics.isBigO_zero _ _
    exact hsumO.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hfc y hy).symm)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hint : ∀ᶠ s : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), IntegrableOn
      (fun y : ℝ ↦ fourierCoeffAtHeight 1 P (k : ℤ) y *
        cexp (-(4 * π * (k : ℝ) / (1 : ℕ) * y : ℝ)) * ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ))
      (Set.Ioi 0) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hint_sum : IntegrableOn
        (fun y : ℝ ↦ ∑ p ∈ S,
          (if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then nholSingleWeight p.2 y else 0) *
            cexp (-(4 * π * (k : ℝ) * y : ℝ)) * ((y ^ s : ℝ) : ℂ)) (Set.Ioi 0) :=
      integrable_finsetSum _ fun p _ ↦ by
        split_ifs
        · exact integrableOn_nholSingleWeight hk p.2 hs
        · simp
    refine hint_sum.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    rw [hfc y hy, Nat.cast_one, div_one, add_sub_cancel_right, Finset.sum_mul, Finset.sum_mul]
  have hterm_tend (p : ℤ × ℤ) :
      Tendsto (fun s : ℝ ↦
        (((4 * π * (k : ℝ) : ℝ) : ℂ)) * ∫ y in Set.Ioi (0 : ℝ),
          (if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then nholSingleWeight p.2 y else 0) *
            cexp (-(4 * π * (k : ℝ) * y : ℝ)) * ((y ^ s : ℝ) : ℂ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then
          (((1 / 4 : ℚ) * ((|p.1| - |p.2| : ℤ) : ℚ) : ℚ) : ℂ) else 0)) := by
    split_ifs with hp
    · exact tendsto_nholSingleWeight_mellin hk hp.1
    · simp
  have htend_full :
      Tendsto (fun s : ℝ ↦
        (((4 * π * (k : ℝ) / (1 : ℕ) : ℝ) ^ (2 - 1) / Real.Gamma ((2 - 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          ∫ y in Set.Ioi (0 : ℝ), fourierCoeffAtHeight 1 P (k : ℤ) y *
            cexp (-(4 * π * (k : ℝ) / (1 : ℕ) * y : ℝ)) * ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (((1 / 4 : ℚ) * ∑ p ∈ S,
          if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then ((|p.1| - |p.2| : ℤ) : ℚ)
          else 0 : ℚ) : ℂ)) := by
    have ht_sum := tendsto_finsetSum S fun p _ ↦ hterm_tend p
    have hlim_rw :
        ∑ p ∈ S, (if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then
          (((1 / 4 : ℚ) * ((|p.1| - |p.2| : ℤ) : ℚ) : ℚ) : ℂ) else 0) =
        (((1 / 4 : ℚ) * ∑ p ∈ S,
          if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then ((|p.1| - |p.2| : ℤ) : ℚ)
          else 0 : ℚ) : ℂ) := by
      push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hlim_rw] at ht_sum
    refine ht_sum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hswap :
        ∫ y in Set.Ioi (0 : ℝ), fourierCoeffAtHeight 1 P (k : ℤ) y *
            cexp (-(4 * π * (k : ℝ) / (1 : ℕ) * y : ℝ)) * ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ) =
          ∑ p ∈ S, ∫ y in Set.Ioi (0 : ℝ),
            (if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then nholSingleWeight p.2 y else 0) *
              cexp (-(4 * π * (k : ℝ) * y : ℝ)) * ((y ^ s : ℝ) : ℂ) := by
      rw [← integral_finsetSum S fun p _ ↦ by
        split_ifs
        · exact integrableOn_nholSingleWeight hk p.2 hs
        · simp]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [hfc y hy, Nat.cast_one, div_one, add_sub_cancel_right, Finset.sum_mul, Finset.sum_mul]
    rw [hswap]
    simp only [Nat.cast_one, div_one, Nat.reduceSub, pow_one, Real.Gamma_one, Finset.mul_sum]
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpref_ne :
      ((((4 * π * (k : ℝ) / (1 : ℕ) : ℝ) ^ (2 - 1) /
        Real.Gamma ((2 - 1 : ℕ) : ℝ) : ℝ) : ℂ)) ≠ 0 := by
    simp only [Nat.cast_one, div_one, Nat.reduceSub, pow_one, Real.Gamma_one]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hpref_simp :
      ((((4 * π * (k : ℝ) / (1 : ℕ) : ℝ) ^ (2 - 1) / Real.Gamma ((2 - 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
        ((4 * π * (k : ℝ) : ℝ) : ℂ) := by
    simp [Nat.cast_one, div_one]
  have htend_raw :
      Tendsto (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), fourierCoeffAtHeight 1 P (k : ℤ) y *
          cexp (-(4 * π * (k : ℝ) / (1 : ℕ) * y : ℝ)) * ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 ((((4 * π * (k : ℝ) / (1 : ℕ) : ℝ) ^ (2 - 1) /
            Real.Gamma ((2 - 1 : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
          (((1 / 4 : ℚ) * ∑ p ∈ S,
            if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ cond p then ((|p.1| - |p.2| : ℤ) : ℚ)
            else 0 : ℚ) : ℂ))) := by
    refine (htend_full.const_mul
      ((((4 * π * (k : ℝ) / (1 : ℕ) : ℝ) ^ (2 - 1) /
        Real.Gamma ((2 - 1 : ℕ) : ℝ) : ℝ) : ℂ))⁻¹).congr
      fun s ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hpref_ne, one_mul]
  have hcoeff := holProjCoeff_eq_of_tendsto one_ne_zero hk.ne' le_rfl htend_raw
  rw [mul_inv_cancel_left₀ hpref_ne] at hcoeff
  exact ⟨hO, hint, htend_full, hcoeff⟩

/-- Decay bound as `y → 0⁺` for the `k`-th Fourier slice (`k > 0`) of
`progProj a b zagierNonholPart * cosetTheta a β`. -/
theorem fourierCoeffAtHeight_progProj_zagierNonhol_mul_cosetTheta_isBigO {a : ℕ} (ha : 0 < a)
    (b β : ℤ) {k : ℕ} (hk : 0 < k) :
    (fun y : ℝ ↦ fourierCoeffAtHeight 1
      (fun τ ↦ progProj a b zagierNonholPart τ * cosetTheta a β τ) (k : ℤ) y)
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun y : ℝ ↦ y ^ ((1 / 2 : ℝ) - 1)) :=
  (holProjCoeff_of_box_formula hk
    (fun p : ℤ × ℤ ↦ p.1 ≡ β [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a])
    fun _ hy ↦ fourierCoeffAtHeight_progProj_zagierNonhol_mul_cosetTheta ha b β hk hy).1

/-- Constant term of the holomorphic projection of
`progProj a b zagierNonholPart * cosetTheta a β`. -/
@[simp]
theorem holProjConstTerm_progProj_zagierNonhol_mul_cosetTheta {a : ℕ} (ha : 0 < a) (b β : ℤ) :
    holProjConstTerm 1 (fun τ ↦ progProj a b zagierNonholPart τ * cosetTheta a β τ) = 0 := by
  have hcont : Continuous (fun τ ↦ progProj a b zagierNonholPart τ * cosetTheta a β τ) :=
    (progProj_continuous a b zagierNonholPart_continuous).mul (cosetTheta_continuous a β)
  have hO : (fun τ ↦ progProj a b zagierNonholPart τ * cosetTheta a β τ) =O[atImInfty]
      (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simpa using (progProj_zagierNonhol_asymptotic ha b).mul (cosetTheta_isBoundedAtImInfty ha β)
  exact (holProjConstTerm_eq_zero_of_isBigO hcont hO).2

/-- Exact weight-`2` holomorphic projection coefficient (`k > 0`) of
`progProj a b zagierNonholPart * cosetTheta a β`. -/
theorem holProjCoeff_progProj_zagierNonhol_mul_cosetTheta {a : ℕ} (ha : 0 < a) (b β : ℤ)
    {k : ℕ} (hk : 0 < k) :
    holProjCoeff 2 1 (fun τ ↦ progProj a b zagierNonholPart τ * cosetTheta a β τ) k =
      (((1 / 4 : ℚ) * ∑ p ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ
          (Finset.Icc (-(k : ℤ)) (k : ℤ)),
        if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ p.1 ≡ β [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a] then
          ((|p.1| - |p.2| : ℤ) : ℚ) else 0 : ℚ) : ℂ) :=
  (holProjCoeff_of_box_formula hk (fun p : ℤ × ℤ ↦ p.1 ≡ β [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a])
    fun _ hy ↦ fourierCoeffAtHeight_progProj_zagierNonhol_mul_cosetTheta ha b β hk hy).2.2.2

private lemma progProj_zagierNonhol_mul_pair_eq (a : ℕ) (b β : ℤ) :
    (fun τ : ℍ ↦ progProj a b zagierNonholPart τ * (cosetTheta a β τ + cosetTheta a (-β) τ)) =
      (2 : ℂ) • (fun τ : ℍ ↦ progProj a b zagierNonholPart τ * cosetTheta a β τ) := by
  ext τ; simp [cosetTheta_neg, smul_eq_mul]; ring

/-- Decay bound as `y → 0⁺` for the `k`-th Fourier slice (`k > 0`) of
`progProj a b zagierNonholPart * (cosetTheta a β + cosetTheta a (-β))`. -/
theorem fourierCoeffAtHeight_progProj_zagierNonhol_mul_pair_isBigO {a : ℕ} (ha : 0 < a)
    (b β : ℤ) {k : ℕ} (hk : 0 < k) :
    (fun y : ℝ ↦ fourierCoeffAtHeight 1
      (fun τ ↦ progProj a b zagierNonholPart τ * (cosetTheta a β τ + cosetTheta a (-β) τ))
      (k : ℤ) y) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun y : ℝ ↦ y ^ ((1 / 2 : ℝ) - 1)) := by
  rw [progProj_zagierNonhol_mul_pair_eq]; simp_rw [fourierCoeffAtHeight_smul]
  exact (fourierCoeffAtHeight_progProj_zagierNonhol_mul_cosetTheta_isBigO ha b β
    hk).const_mul_left 2

/-- Constant term of the holomorphic projection of
`progProj a b zagierNonholPart * (cosetTheta a β + cosetTheta a (-β))`. -/
theorem holProjConstTerm_progProj_zagierNonhol_mul_pair {a : ℕ} (ha : 0 < a) (b β : ℤ) :
    holProjConstTerm 1
      (fun τ ↦ progProj a b zagierNonholPart τ * (cosetTheta a β τ + cosetTheta a (-β) τ)) = 0 := by
  have hcont : Continuous (fun τ ↦ progProj a b zagierNonholPart τ * cosetTheta a β τ) :=
    (progProj_continuous a b zagierNonholPart_continuous).mul (cosetTheta_continuous a β)
  have hO : (fun τ ↦ progProj a b zagierNonholPart τ * cosetTheta a β τ) =O[atImInfty]
      (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simpa using (progProj_zagierNonhol_asymptotic ha b).mul (cosetTheta_isBoundedAtImInfty ha β)
  rw [progProj_zagierNonhol_mul_pair_eq,
    holProjConstTerm_smul 2 ⟨0, (holProjConstTerm_eq_zero_of_isBigO hcont hO).1⟩,
    (holProjConstTerm_eq_zero_of_isBigO hcont hO).2, mul_zero]

/-- Exact weight-`2` holomorphic projection coefficient (`k > 0`) of
`progProj a b zagierNonholPart * (cosetTheta a β + cosetTheta a (-β))`. -/
theorem holProjCoeff_progProj_zagierNonhol_mul_pair {a : ℕ} (ha : 0 < a) (b β : ℤ)
    {k : ℕ} (hk : 0 < k) :
    holProjCoeff 2 1
        (fun τ ↦ progProj a b zagierNonholPart τ * (cosetTheta a β τ + cosetTheta a (-β) τ)) k =
      (((1 / 2 : ℚ) * ∑ p ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ
          (Finset.Icc (-(k : ℤ)) (k : ℤ)),
        if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ p.1 ≡ β [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a] then
          ((|p.1| - |p.2| : ℤ) : ℚ) else 0 : ℚ) : ℂ) := by
  have hbox := holProjCoeff_of_box_formula hk
    (fun p : ℤ × ℤ ↦ p.1 ≡ β [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a])
    fun _ hy ↦ fourierCoeffAtHeight_progProj_zagierNonhol_mul_cosetTheta ha b β hk hy
  set pref : ℂ := (((4 * π * (k : ℝ) / (1 : ℕ) : ℝ) ^ (2 - 1) /
      Real.Gamma ((2 - 1 : ℕ) : ℝ) : ℝ) : ℂ)
  have hpref : pref ≠ 0 := by
    dsimp only [pref]
    simp only [Nat.cast_one, div_one, Nat.reduceSub, pow_one, Real.Gamma_one]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hsmul_lim : ∃ l : ℂ, Tendsto
      (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
        fourierCoeffAtHeight 1 (fun τ ↦ progProj a b zagierNonholPart τ * cosetTheta a β τ)
          (k : ℤ) y * cexp (-(4 * π * (k : ℝ) / (1 : ℕ) * y : ℝ)) *
          ((y ^ (s + ((2 : ℕ) : ℝ) - 2) : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 l) := by
    refine ⟨_, (hbox.2.2.1.const_mul pref⁻¹).congr fun s ↦ ?_⟩
    rw [← mul_assoc, inv_mul_cancel₀ hpref, one_mul]
    simp only [Nat.cast_ofNat]
  rw [progProj_zagierNonhol_mul_pair_eq, holProjCoeff_smul 2 hsmul_lim, hbox.2.2.2]
  push_cast; ring

private lemma fourierCoeffAtHeight_sum_of_continuous {ι : Type*} (s : Finset ι) (N : ℕ)
    (F : ι → ℍ → ℂ) (hF : ∀ i ∈ s, Continuous (F i)) (n : ℤ) (y : ℝ) :
    fourierCoeffAtHeight N (∑ i ∈ s, F i) n y = ∑ i ∈ s, fourierCoeffAtHeight N (F i) n y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsum_cont : Continuous (∑ x ∈ s, F x) := by
      rw [show (∑ x ∈ s, F x) = fun τ ↦ ∑ x ∈ s, F x τ from by ext τ; simp]
      exact continuous_finsetSum s fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      fourierCoeffAtHeight_add_of_continuous (hF i (Finset.mem_insert_self i s)) hsum_cont n y,
      ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]

private lemma fourierCoeffAtHeight_progProj_zagierNonhol_mul_progProj_theta {a : ℕ} (ha : 0 < a)
    (b b' : ℤ) {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 < y) :
    fourierCoeffAtHeight 1
        (fun τ ↦ progProj a b zagierNonholPart τ * progProj a b' thetaSeriesOne τ) (k : ℤ) y =
      ∑ p ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ (Finset.Icc (-(k : ℤ)) (k : ℤ)),
        if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ p.1 ^ 2 ≡ b' [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a] then
          nholSingleWeight p.2 y
        else 0 := by
  let Rset : Finset (Fin a) :=
    (Finset.univ : Finset (Fin a)).filter (fun r : Fin a ↦ ((r : ℕ) : ℤ) ^ 2 ≡ b' [ZMOD a])
  have hrew :
      (fun τ ↦ progProj a b zagierNonholPart τ * progProj a b' thetaSeriesOne τ) =
        ∑ r ∈ Rset, fun τ ↦ progProj a b zagierNonholPart τ * cosetTheta a (r : ℕ) τ := by
    ext τ
    rw [Finset.sum_apply, progProj_thetaSeriesOne_eq_sum_cosetTheta ha b' τ, Finset.mul_sum]
  rw [hrew, fourierCoeffAtHeight_sum_of_continuous Rset 1
    (fun r τ ↦ progProj a b zagierNonholPart τ * cosetTheta a (r : ℕ) τ)
    fun r _ ↦ (progProj_continuous a b zagierNonholPart_continuous).mul
      (cosetTheta_continuous a (r : ℕ))]
  simp_rw [fun r : Fin a ↦
    fourierCoeffAtHeight_progProj_zagierNonhol_mul_cosetTheta ha b (r : ℕ) hk hy]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ -(p.2 ^ 2) ≡ b [ZMOD a]
  · let r₀ : Fin a := ⟨(p.1 % (a : ℤ)).toNat, by
      have haZ : (0 : ℤ) < (a : ℤ) := Nat.cast_pos.mpr ha
      have := Int.emod_lt_of_pos p.1 haZ; have := Int.emod_nonneg p.1 haZ.ne'; omega⟩
    have hr₀_mod : p.1 ≡ ((r₀ : ℕ) : ℤ) [ZMOD a] := by
      have haZ : (0 : ℤ) < (a : ℤ) := Nat.cast_pos.mpr ha
      have hnn : 0 ≤ p.1 % (a : ℤ) := Int.emod_nonneg p.1 haZ.ne'
      rw [show ((r₀ : ℕ) : ℤ) = p.1 % (a : ℤ) by dsimp [r₀]; omega]
      exact (Int.mod_modEq p.1 (a : ℤ)).symm
    have huniq : ∀ r : Fin a, p.1 ≡ ((r : ℕ) : ℤ) [ZMOD a] ↔ r = r₀ := fun r ↦ by
      refine ⟨fun hr ↦ ?_, by rintro rfl; exact hr₀_mod⟩
      have hmod : ((r : ℕ) : ℤ) ≡ ((r₀ : ℕ) : ℤ) [ZMOD a] := hr.symm.trans hr₀_mod
      rw [Int.ModEq, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast r.isLt),
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast r₀.isLt)] at hmod
      exact Fin.ext (by omega)
    have hsum_r :
        (∑ r ∈ Rset, if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ p.1 ≡ (r : ℕ) [ZMOD a] ∧
            -(p.2 ^ 2) ≡ b [ZMOD a] then nholSingleWeight p.2 y else 0) =
          if p.1 ^ 2 ≡ b' [ZMOD a] then nholSingleWeight p.2 y else 0 := by
      split_ifs with hsq
      · have hr₀_mem : r₀ ∈ Rset :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, (hr₀_mod.symm.pow 2).trans hsq⟩
        rw [Finset.sum_eq_single r₀ (fun r _ hrne ↦ by simp [(huniq r).not.mpr hrne])
          (fun hnm ↦ absurd hr₀_mem hnm)]
        simp [hp.1, hp.2, hr₀_mod]
      · exact Finset.sum_eq_zero fun r hr ↦ by
          have hr_sq := (Finset.mem_filter.mp hr).2
          simp [show ¬ p.1 ≡ (r : ℕ) [ZMOD a] from fun hm ↦ hsq ((hm.pow 2).trans hr_sq)]
    simpa [hp.1, hp.2] using hsum_r
  · rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun h ↦ hp ⟨h.1, h.2.2⟩,
      ite_eq_right fun h ↦ hp ⟨h.1, h.2.2⟩]

/-- Decay bound as `y → 0⁺` for the `k`-th Fourier slice (`k > 0`) of
`progProj a b zagierNonholPart * progProj a b' thetaSeriesOne`. -/
theorem fourierCoeffAtHeight_progProj_zagierNonhol_mul_progProj_theta_isBigO {a : ℕ} (ha : 0 < a)
    (b b' : ℤ) {k : ℕ} (hk : 0 < k) :
    (fun y : ℝ ↦ fourierCoeffAtHeight 1
      (fun τ ↦ progProj a b zagierNonholPart τ * progProj a b' thetaSeriesOne τ) (k : ℤ) y)
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun y : ℝ ↦ y ^ ((1 / 2 : ℝ) - 1)) :=
  (holProjCoeff_of_box_formula hk (fun p : ℤ × ℤ ↦ p.1 ^ 2 ≡ b' [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a])
    fun _ hy ↦ fourierCoeffAtHeight_progProj_zagierNonhol_mul_progProj_theta ha b b' hk hy).1

private lemma continuous_progProj_zagierNonhol_mul_progProj_theta (a : ℕ) (b b' : ℤ) :
    Continuous (fun τ ↦ progProj a b zagierNonholPart τ * progProj a b' thetaSeriesOne τ) := by
  rw [show thetaSeriesOne = cosetTheta 1 0 from funext thetaSeriesOne_def]
  exact (progProj_continuous a b zagierNonholPart_continuous).mul
    (progProj_continuous a b' (cosetTheta_continuous 1 0))

private lemma isBoundedAtImInfty_progProj_theta {a : ℕ} (ha : 0 < a) (b' : ℤ) :
    IsBoundedAtImInfty (progProj a b' thetaSeriesOne) := by
  have _ := ha
  rw [show thetaSeriesOne = cosetTheta 1 0 from funext thetaSeriesOne_def]
  exact progProj_isBoundedAtImInfty b' (cosetTheta_isBoundedAtImInfty one_pos 0)

/-- Constant term of the holomorphic projection of
`progProj a b zagierNonholPart * progProj a b' thetaSeriesOne`. -/
@[simp]
theorem holProjConstTerm_progProj_zagierNonhol_mul_progProj_theta {a : ℕ} (ha : 0 < a) (b b' : ℤ) :
    holProjConstTerm 1
      (fun τ ↦ progProj a b zagierNonholPart τ * progProj a b' thetaSeriesOne τ) = 0 := by
  have hcont := continuous_progProj_zagierNonhol_mul_progProj_theta a b b'
  have hbdd := isBoundedAtImInfty_progProj_theta ha b'
  have hO : (fun τ ↦ progProj a b zagierNonholPart τ * progProj a b' thetaSeriesOne τ) =O[atImInfty]
      (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simpa using (progProj_zagierNonhol_asymptotic ha b).mul hbdd
  exact (holProjConstTerm_eq_zero_of_isBigO hcont hO).2

/-- Exact weight-`2` holomorphic projection coefficient (`k > 0`) of
`progProj a b zagierNonholPart * progProj a b' thetaSeriesOne`. -/
theorem holProjCoeff_progProj_zagierNonhol_mul_progProj_theta {a : ℕ} (ha : 0 < a) (b b' : ℤ)
    {k : ℕ} (hk : 0 < k) :
    holProjCoeff 2 1
        (fun τ ↦ progProj a b zagierNonholPart τ * progProj a b' thetaSeriesOne τ) k =
      (((1 / 4 : ℚ) * ∑ p ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ
          (Finset.Icc (-(k : ℤ)) (k : ℤ)),
        if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ p.1 ^ 2 ≡ b' [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a] then
          ((|p.1| - |p.2| : ℤ) : ℚ) else 0 : ℚ) : ℂ) :=
  (holProjCoeff_of_box_formula hk (fun p : ℤ × ℤ ↦ p.1 ^ 2 ≡ b' [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a])
    fun _ hy ↦ fourierCoeffAtHeight_progProj_zagierNonhol_mul_progProj_theta ha b b' hk hy).2.2.2

private lemma continuous_horiz_slice {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ ↦ UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) := by
  have h1 : (fun x : ℝ ↦ UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) =
      fun x : ℝ ↦ (⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ : ℍ) := by
    ext x
    exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy))
  rw [h1]
  exact continuous_induced_rng.mpr (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I)

private lemma intervalIntegrable_slice_of_cont {f : ℍ → ℂ} (hf : Continuous f) (k : ℕ) {y : ℝ}
    (hy : 0 < y) :
    IntervalIntegrable
      (fun x : ℝ ↦ f (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
        cexp (-2 * π * I * ((k : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) / ((1 : ℕ) : ℂ)))
      volume 0 (1 : ℕ) := by
  let hcexp : Continuous (fun x : ℝ ↦ cexp (-2 * π * I * ((k : ℤ) : ℂ) *
      ((x : ℂ) + (y : ℂ) * I) / ((1 : ℕ) : ℂ))) := by
    simp only [Nat.cast_one, div_one]; fun_prop
  have hfn : Continuous (fun x : ℝ ↦ f (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I)) *
      cexp (-2 * π * I * ((k : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) / ((1 : ℕ) : ℂ))) :=
    (hf.comp (continuous_horiz_slice hy)).mul hcexp
  simpa using hfn.intervalIntegrable 0 1

private lemma progProj_zagier_mul_split (a : ℕ) (b : ℤ) (g : ℍ → ℂ) :
    (fun τ : ℍ ↦ progProj a b zagierEisensteinSeries τ * g τ) =
      (fun τ : ℍ ↦ progProj a b zagierHolPart τ * g τ) +
      (fun τ : ℍ ↦ progProj a b zagierNonholPart τ * g τ) := by
  ext τ
  rw [show zagierEisensteinSeries = zagierHolPart + zagierNonholPart from
    funext zagierEisensteinSeries_def, progProj_add, Pi.add_apply]
  ring

private lemma progProj_zagierHol_mul_props (a : ℕ) (b : ℤ) {g : ℍ → ℂ} (hgm : MDiff g)
    (hgp : ∀ τ : ℍ, g ((1 : ℝ) +ᵥ τ) = g τ) (hgb : IsBoundedAtImInfty g) :
    MDiff (fun τ ↦ progProj a b zagierHolPart τ * g τ) ∧
      Function.Periodic ((fun τ ↦ progProj a b zagierHolPart τ * g τ) ∘
        UpperHalfPlane.ofComplex) 1 ∧
      IsBoundedAtImInfty (fun τ ↦ progProj a b zagierHolPart τ * g τ) :=
  ⟨(progProj_mdifferentiable a b zagierHolPart_mdifferentiable).mul hgm,
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      simp [progProj_periodic a b zagierHolPart_periodic, hgp τ],
    (progProj_isBoundedAtImInfty b zagierHolPart_isBoundedAtImInfty).mul hgb⟩

private lemma holProjConstTerm_add_holomorphic {f_hol f_nhol : ℍ → ℂ}
    (hhol : MDiff f_hol) (hper : Function.Periodic (f_hol ∘ UpperHalfPlane.ofComplex) 1)
    (hbdd : IsBoundedAtImInfty f_hol) (hcont : Continuous f_nhol)
    (hO : f_nhol =O[atImInfty] (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ)))) :
    holProjConstTerm 1 (f_hol + f_nhol) = (UpperHalfPlane.qExpansion 1 f_hol).coeff 0 := by
  have hper' : Function.Periodic (f_hol ∘ UpperHalfPlane.ofComplex) ((1 : ℕ) : ℝ) := by
    simpa using hper
  have ht_hol : Tendsto (fun y : ℝ ↦ fourierCoeffAtHeight 1 f_hol 0 y) atTop
      (𝓝 ((UpperHalfPlane.qExpansion 1 f_hol).coeff 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simpa using (fourierCoeffAtHeight_of_holomorphic_periodic one_pos hhol hper' hbdd 0 hy).symm
  have ht_nhol := (holProjConstTerm_eq_zero_of_isBigO hcont hO).1
  have hint_hol (y : ℝ) (hy : 0 < y) : IntervalIntegrable
      (fun x : ℝ ↦ f_hol (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) volume 0 (1 : ℝ) :=
    ((hhol.continuous.comp (continuous_horiz_slice hy)).intervalIntegrable 0 1 : _)
  have hint_nhol (y : ℝ) (hy : 0 < y) : IntervalIntegrable
      (fun x : ℝ ↦ f_nhol (UpperHalfPlane.ofComplex ((x : ℂ) + (y : ℂ) * I))) volume 0 (1 : ℝ) :=
    ((hcont.comp (continuous_horiz_slice hy)).intervalIntegrable 0 1 : _)
  have hzero_lim : holProjConstTerm 1 f_hol = (UpperHalfPlane.qExpansion 1 f_hol).coeff 0 := by
    simpa using holProjConstTerm_of_holomorphic_periodic one_pos hhol hper' hbdd
  rw [holProjConstTerm_add (by simpa using hint_hol) (by simpa using hint_nhol)
      ⟨_, ht_hol⟩ ⟨_, ht_nhol⟩,
    hzero_lim, (holProjConstTerm_eq_zero_of_isBigO hcont hO).2, add_zero]

private lemma holProjCoeff_two_add_holomorphic {f_hol f_nhol : ℍ → ℂ} {k : ℕ} (hk : 0 < k)
    (hhol : MDiff f_hol) (hper : Function.Periodic (f_hol ∘ UpperHalfPlane.ofComplex) 1)
    (hbdd : IsBoundedAtImInfty f_hol) (hcont : Continuous f_nhol)
    (h_int : ∀ᶠ s : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), IntegrableOn
      (fun y : ℝ ↦ fourierCoeffAtHeight 1 f_nhol (k : ℤ) y *
        cexp (-(4 * π * (k : ℝ) / (1 : ℕ) * y : ℝ)) * ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ))
      (Set.Ioi 0))
    (h_tend : ∃ l : ℂ, Tendsto
      (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), fourierCoeffAtHeight 1 f_nhol (k : ℤ) y *
        cexp (-(4 * π * (k : ℝ) / (1 : ℕ) * y : ℝ)) * ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 l)) :
    holProjCoeff 2 1 (f_hol + f_nhol) k =
      (UpperHalfPlane.qExpansion 1 f_hol).coeff k + holProjCoeff 2 1 f_nhol k := by
  have hper' : Function.Periodic (f_hol ∘ UpperHalfPlane.ofComplex) ((1 : ℕ) : ℝ) := by
    simpa using hper
  let B : ℝ := 4 * π * (k : ℝ) / (1 : ℕ)
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hB : 0 < B := by positivity
  let c : ℂ := (UpperHalfPlane.qExpansion 1 f_hol).coeff k
  have hhol_int : ∀ᶠ s : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), IntegrableOn
      (fun y : ℝ ↦ fourierCoeffAtHeight 1 f_hol (k : ℤ) y *
        cexp (-(B * y : ℝ)) * ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ)) (Set.Ioi 0) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hint := (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := s + 1)
      (by linarith) hB le_rfl).congr_fun
      (fun _ _ ↦ by rw [add_sub_cancel_right]) measurableSet_Ioi
    have hintC : IntegrableOn
        (fun y : ℝ ↦ c * ((y ^ s * Real.exp (-(B * y)) : ℝ) : ℂ)) (Set.Ioi 0) :=
      (Complex.ofRealCLM.integrable_comp hint).const_mul c
    refine hintC.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    rw [fourierCoeffAtHeight_of_holomorphic_periodic one_pos hhol hper' hbdd (k : ℤ) hy,
      ite_eq_left (Nat.cast_nonneg k), Int.toNat_natCast, add_sub_cancel_right,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast; ring
  have hhol_tend : ∃ l₁ : ℂ, Tendsto
      (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), fourierCoeffAtHeight 1 f_hol (k : ℤ) y *
        cexp (-(B * y : ℝ)) * ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 l₁) := by
    refine ⟨c * ((B⁻¹ : ℝ) : ℂ), ?_⟩
    have hlim : Tendsto (fun s : ℝ ↦ B ^ (-(s + 1)) * Real.Gamma (s + 1))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 B⁻¹) := by
      have h1 : Tendsto (fun s : ℝ ↦ B ^ (-(s + 1))) (𝓝 (0 : ℝ)) (𝓝 (B ^ (-(0 + 1 : ℝ)))) :=
        (Real.continuousAt_const_rpow (b := -(0 + 1 : ℝ)) hB.ne').tendsto.comp
          (((continuousAt_id (x := (0 : ℝ))).add continuousAt_const).neg.tendsto)
      have h2 : Tendsto (fun s : ℝ ↦ Real.Gamma (s + 1)) (𝓝 (0 : ℝ)) (𝓝 (Real.Gamma (0 + 1))) :=
        (Real.differentiableAt_Gamma
          (fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt.tendsto.comp
          ((continuousAt_id (x := (0 : ℝ))).add continuousAt_const).tendsto
      simpa [zero_add, Real.rpow_neg_one, Real.Gamma_one] using
        (h1.mul h2).mono_left nhdsWithin_le_nhds
    have hlimC := Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
    simp only [Function.comp_def] at hlimC
    refine (hlimC.const_mul c).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hcongr :
        (∫ y in Set.Ioi (0 : ℝ), fourierCoeffAtHeight 1 f_hol (k : ℤ) y *
            cexp (-(B * y : ℝ)) * ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ)) =
          ∫ y in Set.Ioi (0 : ℝ), c * ((y ^ ((s + 1) - 1) * Real.exp (-(B * y)) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [fourierCoeffAtHeight_of_holomorphic_periodic one_pos hhol hper' hbdd (k : ℤ) hy,
        ite_eq_left (Nat.cast_nonneg k), Int.toNat_natCast, add_sub_cancel_right,
        add_sub_cancel_right, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      dsimp only [c]; rw [Nat.cast_one]; push_cast; ring
    rw [hcongr, integral_const_mul, integral_complex_ofReal,
      Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by linarith : 0 < s + 1) hB]
  have hhol_coeff : holProjCoeff 2 1 f_hol k = c := by
    simpa [c] using holProjCoeff_two_of_holomorphic_periodic one_pos hhol hper' hbdd hk
  rw [holProjCoeff_add (fun y hy ↦ intervalIntegrable_slice_of_cont hhol.continuous k hy)
      (fun y hy ↦ intervalIntegrable_slice_of_cont hcont k hy) hhol_int h_int hhol_tend h_tend,
    hhol_coeff]

/-- Constant term of the holomorphic projection of
`progProj a b zagierEisensteinSeries * (cosetTheta a β + cosetTheta a (-β))`. -/
theorem holProjConstTerm_progProj_zagier_mul_pair {a : ℕ} (ha : 0 < a) (b β : ℤ) :
    holProjConstTerm 1
        (fun τ ↦ progProj a b zagierEisensteinSeries τ * (cosetTheta a β τ + cosetTheta a (-β) τ)) =
      (UpperHalfPlane.qExpansion 1
        (fun τ ↦ progProj a b zagierHolPart τ *
          (cosetTheta a β τ + cosetTheta a (-β) τ))).coeff 0 := by
  obtain ⟨hhol, hper, hbdd⟩ := progProj_zagierHol_mul_props a b
    (g := fun τ ↦ cosetTheta a β τ + cosetTheta a (-β) τ)
    ((cosetTheta_mdifferentiable a β).add (cosetTheta_mdifferentiable a (-β)))
    (fun τ ↦ by simp)
    ((cosetTheta_isBoundedAtImInfty ha β).add (cosetTheta_isBoundedAtImInfty ha (-β)))
  have hcont : Continuous
      (fun τ ↦ progProj a b zagierNonholPart τ * (cosetTheta a β τ + cosetTheta a (-β) τ)) :=
    (progProj_continuous a b zagierNonholPart_continuous).mul
      ((cosetTheta_continuous a β).add (cosetTheta_continuous a (-β)))
  have hO : (fun τ ↦ progProj a b zagierNonholPart τ * (cosetTheta a β τ + cosetTheta a (-β) τ))
      =O[atImInfty] (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simpa using (progProj_zagierNonhol_asymptotic ha b).mul
      ((cosetTheta_isBoundedAtImInfty ha β).add (cosetTheta_isBoundedAtImInfty ha (-β)))
  rw [progProj_zagier_mul_split]
  exact holProjConstTerm_add_holomorphic hhol hper hbdd hcont hO

/-- Exact weight-`2` holomorphic projection coefficient (`k > 0`) of
`progProj a b zagierEisensteinSeries * (cosetTheta a β + cosetTheta a (-β))`. -/
theorem holProjCoeff_progProj_zagier_mul_pair {a : ℕ} (ha : 0 < a) (b β : ℤ)
    {k : ℕ} (hk : 0 < k) :
    holProjCoeff 2 1
        (fun τ ↦ progProj a b zagierEisensteinSeries τ * (cosetTheta a β τ + cosetTheta a (-β) τ))
        k =
      (UpperHalfPlane.qExpansion 1
        (fun τ ↦ progProj a b zagierHolPart τ * (cosetTheta a β τ + cosetTheta a (-β) τ))).coeff k +
        (((1 / 2 : ℚ) * ∑ p ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ
            (Finset.Icc (-(k : ℤ)) (k : ℤ)),
          if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ p.1 ≡ β [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a] then
            ((|p.1| - |p.2| : ℤ) : ℚ) else 0 : ℚ) : ℂ) := by
  obtain ⟨hhol, hper, hbdd⟩ := progProj_zagierHol_mul_props a b
    (g := fun τ ↦ cosetTheta a β τ + cosetTheta a (-β) τ)
    ((cosetTheta_mdifferentiable a β).add (cosetTheta_mdifferentiable a (-β)))
    (fun τ ↦ by simp)
    ((cosetTheta_isBoundedAtImInfty ha β).add (cosetTheta_isBoundedAtImInfty ha (-β)))
  have hcont : Continuous
      (fun τ ↦ progProj a b zagierNonholPart τ * (cosetTheta a β τ + cosetTheta a (-β) τ)) :=
    (progProj_continuous a b zagierNonholPart_continuous).mul
      ((cosetTheta_continuous a β).add (cosetTheta_continuous a (-β)))
  have hbox := holProjCoeff_of_box_formula hk
    (fun p : ℤ × ℤ ↦ p.1 ≡ β [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a])
    fun _ hy ↦ fourierCoeffAtHeight_progProj_zagierNonhol_mul_cosetTheta ha b β hk hy
  have hint_pair : ∀ᶠ s : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), IntegrableOn
      (fun y : ℝ ↦ fourierCoeffAtHeight 1
        (fun τ ↦ progProj a b zagierNonholPart τ * (cosetTheta a β τ + cosetTheta a (-β) τ))
        (k : ℤ) y * cexp (-(4 * π * (k : ℝ) / (1 : ℕ) * y : ℝ)) *
        ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ)) (Set.Ioi 0) := by
    filter_upwards [hbox.2.1] with s hs
    rw [progProj_zagierNonhol_mul_pair_eq]
    have hs2 : IntegrableOn
        (fun y : ℝ ↦ (2 : ℂ) * (fourierCoeffAtHeight 1
          (fun τ ↦ progProj a b zagierNonholPart τ * cosetTheta a β τ) (k : ℤ) y *
          cexp (-(4 * π * (k : ℝ) / (1 : ℕ) * y : ℝ)) *
          ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ))) (Set.Ioi 0) := hs.const_mul (2 : ℂ)
    exact hs2.congr_fun (fun _ _ ↦ by rw [fourierCoeffAtHeight_smul]; ring) measurableSet_Ioi
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set pref : ℂ := (((4 * π * (k : ℝ) / (1 : ℕ) : ℝ) ^ (2 - 1) /
      Real.Gamma ((2 - 1 : ℕ) : ℝ) : ℝ) : ℂ)
  have hpref : pref ≠ 0 := by
    dsimp only [pref]
    simp only [Nat.cast_one, div_one, Nat.reduceSub, pow_one, Real.Gamma_one]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have htend_pair : ∃ l : ℂ, Tendsto
      (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), fourierCoeffAtHeight 1
        (fun τ ↦ progProj a b zagierNonholPart τ * (cosetTheta a β τ + cosetTheta a (-β) τ))
        (k : ℤ) y * cexp (-(4 * π * (k : ℝ) / (1 : ℕ) * y : ℝ)) *
        ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 l) := by
    refine ⟨_, (hbox.2.2.1.const_mul (2 * pref⁻¹)).congr fun s ↦ ?_⟩
    rw [progProj_zagierNonhol_mul_pair_eq]
    simp_rw [fourierCoeffAtHeight_smul, mul_assoc, integral_const_mul]
    rw [← mul_assoc pref⁻¹ pref _, inv_mul_cancel₀ hpref, one_mul]
  rw [progProj_zagier_mul_split, holProjCoeff_two_add_holomorphic hk hhol hper hbdd hcont hint_pair
    htend_pair, holProjCoeff_progProj_zagierNonhol_mul_pair ha b β hk]

private lemma progProj_zagierHol_mul_progProj_theta_props {a : ℕ} (ha : 0 < a) (b b' : ℤ) :
    MDiff (fun τ ↦ progProj a b zagierHolPart τ * progProj a b' thetaSeriesOne τ) ∧
      Function.Periodic
        ((fun τ ↦ progProj a b zagierHolPart τ * progProj a b' thetaSeriesOne τ) ∘
          UpperHalfPlane.ofComplex) 1 ∧
      IsBoundedAtImInfty (fun τ ↦ progProj a b zagierHolPart τ * progProj a b' thetaSeriesOne τ) :=
  progProj_zagierHol_mul_props a b
    (progProj_mdifferentiable a b' (by
      rw [show thetaSeriesOne = cosetTheta 1 0 from funext thetaSeriesOne_def]
      exact cosetTheta_mdifferentiable 1 0))
    (fun τ ↦ progProj_periodic a b'
      (fun w ↦ by simp only [thetaSeriesOne_def]; exact cosetTheta_periodic 1 0 w) τ)
    (isBoundedAtImInfty_progProj_theta ha b')

/-- Constant term of the holomorphic projection of
`progProj a b zagierEisensteinSeries * progProj a b' thetaSeriesOne`. -/
theorem holProjConstTerm_progProj_zagier_mul_progProj_theta {a : ℕ} (ha : 0 < a) (b b' : ℤ) :
    holProjConstTerm 1
        (fun τ ↦ progProj a b zagierEisensteinSeries τ * progProj a b' thetaSeriesOne τ) =
      (UpperHalfPlane.qExpansion 1
        (fun τ ↦ progProj a b zagierHolPart τ * progProj a b' thetaSeriesOne τ)).coeff 0 := by
  have hbdd_θ := isBoundedAtImInfty_progProj_theta ha b'
  obtain ⟨hhol, hper, hbdd⟩ := progProj_zagierHol_mul_progProj_theta_props ha b b'
  have hcont := continuous_progProj_zagierNonhol_mul_progProj_theta a b b'
  have hO : (fun τ ↦ progProj a b zagierNonholPart τ * progProj a b' thetaSeriesOne τ) =O[atImInfty]
      (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
    simpa using (progProj_zagierNonhol_asymptotic ha b).mul hbdd_θ
  rw [progProj_zagier_mul_split]
  exact holProjConstTerm_add_holomorphic hhol hper hbdd hcont hO

/-- Exact weight-`2` holomorphic projection coefficient (`k > 0`) of
`progProj a b zagierEisensteinSeries * progProj a b' thetaSeriesOne`. -/
theorem holProjCoeff_progProj_zagier_mul_progProj_theta {a : ℕ} (ha : 0 < a) (b b' : ℤ)
    {k : ℕ} (hk : 0 < k) :
    holProjCoeff 2 1
        (fun τ ↦ progProj a b zagierEisensteinSeries τ * progProj a b' thetaSeriesOne τ) k =
      (UpperHalfPlane.qExpansion 1
        (fun τ ↦ progProj a b zagierHolPart τ * progProj a b' thetaSeriesOne τ)).coeff k +
        (((1 / 4 : ℚ) * ∑ p ∈ (Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ
            (Finset.Icc (-(k : ℤ)) (k : ℤ)),
          if p.1 ^ 2 - p.2 ^ 2 = (k : ℤ) ∧ p.1 ^ 2 ≡ b' [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a] then
            ((|p.1| - |p.2| : ℤ) : ℚ) else 0 : ℚ) : ℂ) := by
  obtain ⟨hhol, hper, hbdd⟩ := progProj_zagierHol_mul_progProj_theta_props ha b b'
  have hcont := continuous_progProj_zagierNonhol_mul_progProj_theta a b b'
  have hbox := holProjCoeff_of_box_formula hk
    (fun p : ℤ × ℤ ↦ p.1 ^ 2 ≡ b' [ZMOD a] ∧ -(p.2 ^ 2) ≡ b [ZMOD a])
    fun _ hy ↦ fourierCoeffAtHeight_progProj_zagierNonhol_mul_progProj_theta ha b b' hk hy
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpref : (((4 * π * (k : ℝ) / (1 : ℕ) : ℝ) ^ (2 - 1) /
      Real.Gamma ((2 - 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    simp only [Nat.cast_one, div_one, Nat.reduceSub, pow_one, Real.Gamma_one]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have htend : ∃ l : ℂ, Tendsto
      (fun s : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ), fourierCoeffAtHeight 1
        (fun τ ↦ progProj a b zagierNonholPart τ * progProj a b' thetaSeriesOne τ) (k : ℤ) y *
        cexp (-(4 * π * (k : ℝ) / (1 : ℕ) * y : ℝ)) * ((y ^ (s + (2 : ℝ) - 2) : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 l) := by
    refine ⟨_, (hbox.2.2.1.const_mul ((((4 * π * (k : ℝ) / (1 : ℕ) : ℝ) ^ (2 - 1) /
      Real.Gamma ((2 - 1 : ℕ) : ℝ) : ℝ) : ℂ))⁻¹).congr fun s ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hpref, one_mul]⟩
  rw [progProj_zagier_mul_split, holProjCoeff_two_add_holomorphic hk hhol hper hbdd hcont hbox.2.1
    htend, holProjCoeff_progProj_zagierNonhol_mul_progProj_theta ha b b' hk]


/-- If `-b` is not a square modulo `a`, then `progProj a b zagierNonholPart = 0`. -/
theorem progProj_zagierNonholPart_eq_zero_of_not_isSquare {a : ℕ} {b : ℤ}
    (hb : ¬ IsSquare ((-b : ℤ) : ZMod a)) :
    progProj a b zagierNonholPart = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · ext τ; exact progProj_zero_left b zagierNonholPart τ
  · ext τ
    rw [progProj_zagierNonholPart_eq_tsum_int ha b τ, Pi.zero_apply]
    refine (tsum_congr fun m₂ ↦ ?_).trans tsum_zero
    dsimp only [nholIntTerm]
    refine ite_eq_right fun hm ↦ absurd ⟨(m₂ : ZMod a), ?_⟩ hb
    have hm' : (-b : ℤ) ≡ m₂ ^ 2 [ZMOD a] := by simpa using hm.neg.symm
    have hZ : ((-b : ℤ) : ZMod a) = ((m₂ ^ 2 : ℤ) : ZMod a) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hm'
    rw [hZ, Int.cast_pow, sq]

/-- If `-b` is not a square modulo `a`, then `progProj a b zagierEisensteinSeries` equals its
holomorphic part `progProj a b zagierHolPart`. -/
theorem progProj_zagierEisensteinSeries_eq_holPart_of_not_isSquare {a : ℕ} {b : ℤ}
    (hb : ¬ IsSquare ((-b : ℤ) : ZMod a)) :
    progProj a b zagierEisensteinSeries = progProj a b zagierHolPart := by
  ext τ
  rw [show zagierEisensteinSeries = zagierHolPart + zagierNonholPart from
    funext zagierEisensteinSeries_def, progProj_add,
    progProj_zagierNonholPart_eq_zero_of_not_isSquare hb, Pi.zero_apply, add_zero]

end ProductFourierAndHolProj

end PaperLib.ModularForm

end
