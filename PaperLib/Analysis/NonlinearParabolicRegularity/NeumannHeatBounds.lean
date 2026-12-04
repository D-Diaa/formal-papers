module

public import PaperLib.Analysis.PDE.HestenesExtension
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicBarrier

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Nash Inequality and Small-Time Neumann Heat Kernel Bounds

This module proves:
- `nash_inequality_euclidean`: the global Nash inequality on `ℝⁿ` (`n ≥ 2`) via Gagliardo–
  Nirenberg–Sobolev (`lintegral_pow_le_pow_lintegral_fderiv`) and Hölder interpolation.
- `nash_inequality_smoothDomain`: the Nash inequality on any smooth bounded domain `Ω ⊆ ℝⁿ`
  using the `C¹` Hestenes reflection extension `hestenesExtend`.
- `integral_abs_neumannHeatSemigroup_le`: `L¹(Ω)` contractivity of the Neumann heat semigroup.
- `hasDerivAt_integral_sq_neumannHeatSemigroup`: Dirichlet energy dissipation
  `d/dt ∫_Ω u(t)² = -2 ∫_Ω |∇u(t)|²`.
- `exists_neumannHeatKernel_smallTime_bound`: small-time (`0 < t ≤ 1`) ultracontractive bound
  `p(t, x, y) ≤ C t^{-n/2}` on `closure Ω × closure Ω`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Topology Real
open PaperLib.PDE
open scoped ENNReal NNReal ContDiff InnerProductSpace BigOperators

namespace TauCeti.PDE

section NashInequality

variable {n : ℕ}

private theorem hasCompactSupport_sq_of {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ (f x) ^ 2) :=
  hf.comp_left (zero_pow two_ne_zero)

/-- **Global Nash inequality on `ℝⁿ` (`n ≥ 2`).** For every compactly supported `C¹`
function `g`, `(∫ g²)^(1 + 2/n) ≤ C (∫ |g|)^(4/n) (∫ ‖Df‖²)`. -/
theorem nash_inequality_euclidean (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ},
      ContDiff ℝ 1 g → HasCompactSupport g →
      (∫ x, (g x) ^ 2) ^ (1 + 2 / (n : ℝ)) ≤
        C * (∫ x, |g x|) ^ (4 / (n : ℝ)) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  let p : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hp_pos : 0 < p := div_pos hn_pos hnm1_pos
  have hp_conj : Real.HolderConjugate
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) p := by
    rw [finrank_euclideanSpace_fin]
    refine ⟨?_, hn_pos, hp_pos⟩
    dsimp only [p]; field_simp [hn_pos.ne', hnm1_pos.ne']; ring
  let C₀ : ℝ≥0 := lintegralPowLePowLIntegralFDerivConst
    (volume : Measure (EuclideanSpace ℝ (Fin n))) p
  let K : ℝ := max 1 ((C₀ : ℝ) ^ (1 / p))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC₀_le : (C₀ : ℝ) ^ (1 / p) ≤ K := le_max_right _ _
  refine ⟨4 * K ^ 2, by positivity, fun {g} hg_cd hg_cs ↦ ?_⟩
  let I₁ : ℝ := ∫ x, |g x|
  let I₂ : ℝ := ∫ x, (g x) ^ 2
  let Id : ℝ := ∫ x, ‖fderiv ℝ g x‖ ^ 2
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hId_nn : 0 ≤ Id := integral_nonneg fun _ ↦ sq_nonneg _
  change I₂ ^ (1 + 2 / (n : ℝ)) ≤ 4 * K ^ 2 * I₁ ^ (4 / (n : ℝ)) * Id
  rcases eq_or_lt_of_le hI₂_nn with hI₂_zero | hI₂_pos
  · rw [← hI₂_zero, Real.zero_rpow (by positivity)]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hI₁_nn _)) hId_nn
  -- Convert the three `ℝ`-integrals to `ENNReal` lintegrals.
  have hg1_int : Integrable (fun x ↦ |g x|) :=
    hg_cd.continuous.abs.integrable_of_hasCompactSupport hg_cs.abs
  have hg2_int : Integrable (fun x ↦ (g x) ^ 2) :=
    (hg_cd.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq_of hg_cs)
  have hgd_int : Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2) :=
    ((hg_cd.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq_of (hg_cs.fderiv ℝ).norm)
  have hL1_eq : (∫⁻ x, ‖g x‖ₑ) = ENNReal.ofReal I₁ := by
    rw [ofReal_integral_eq_lintegral_ofReal hg1_int (ae_of_all _ fun _ ↦ abs_nonneg _)]
    congr 1; funext x; rw [Real.eNorm_eq_ofReal_abs]
  have hL2_eq : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal I₂ := by
    rw [ofReal_integral_eq_lintegral_ofReal hg2_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    congr 1; funext x
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  have hLd_eq : (∫⁻ x, ‖fderiv ℝ g x‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal Id := by
    rw [ofReal_integral_eq_lintegral_ofReal hgd_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    congr 1; funext x
    have hne : ‖fderiv ℝ g x‖ₑ = ENNReal.ofReal ‖fderiv ℝ g x‖ := by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
    rw [hne, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
  -- Step 1: Sobolev inequality on `u := fun x ↦ (g x) ^ 2` + Cauchy–Schwarz.
  have hsob : (∫⁻ x, ‖g x‖ₑ ^ (2 * p)) ^ (1 / p) ≤
      ENNReal.ofReal (2 * K * I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ))) := by
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (g x) ^ 2
    have hu_cd : ContDiff ℝ 1 u := hg_cd.pow 2
    have hu_cs : HasCompactSupport u := hasCompactSupport_sq_of hg_cs
    have hdu : ∀ x, ‖fderiv ℝ u x‖ₑ = 2 * (‖g x‖ₑ * ‖fderiv ℝ g x‖ₑ) :=
      fun x ↦ by
        have hfd := ((hg_cd.differentiable one_ne_zero x).hasFDerivAt.mul
          (hg_cd.differentiable one_ne_zero x).hasFDerivAt).fderiv
        have hu_eq : u = g * g := funext fun y ↦ sq (g y)
        rw [hu_eq, hfd, ← add_smul, ← two_mul, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_mul (by norm_num),
          ← Real.eNorm_eq_ofReal_abs, mul_assoc]
        simp
    have hsob0 := lintegral_pow_le_pow_lintegral_fderiv (μ := volume) hu_cd hu_cs hp_conj
    have hlhs_eq : (∫⁻ x, ‖u x‖ₑ ^ p) = ∫⁻ x, ‖g x‖ₑ ^ (2 * p) := by
      congr 1; funext x
      change ‖(g x) ^ 2‖ₑ ^ p = _
      rw [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat]
    have hcs : ∫⁻ x, ‖g x‖ₑ * ‖fderiv ℝ g x‖ₑ ≤
        (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫⁻ x, ‖fderiv ℝ g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      have h22 : Real.HolderConjugate (2 : ℝ) 2 := ⟨by norm_num, by norm_num, by norm_num⟩
      simpa using ENNReal.lintegral_mul_le_Lp_mul_Lq volume h22
        hg_cd.continuous.eNorm.aemeasurable
        (hg_cd.continuous_fderiv one_ne_zero).eNorm.aemeasurable
    have hdu_int : ∫⁻ x, ‖fderiv ℝ u x‖ₑ ≤
        ENNReal.ofReal (2 * I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ))) := by
      calc ∫⁻ x, ‖fderiv ℝ u x‖ₑ
          = 2 * ∫⁻ x, ‖g x‖ₑ * ‖fderiv ℝ g x‖ₑ := by
            simp_rw [hdu]
            exact lintegral_const_mul _
              (hg_cd.continuous.eNorm.measurable.mul
                (hg_cd.continuous_fderiv one_ne_zero).eNorm.measurable)
        _ ≤ 2 * ((∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
              (∫⁻ x, ‖fderiv ℝ g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) := by gcongr
        _ = ENNReal.ofReal (2 * I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ))) := by
            rw [hL2_eq, hLd_eq,
              ENNReal.ofReal_rpow_of_nonneg hI₂_nn (by positivity),
              ENNReal.ofReal_rpow_of_nonneg hId_nn (by positivity),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hI₂_nn _),
              show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num), mul_assoc]
    have hpow := ENNReal.rpow_le_rpow (hlhs_eq ▸ hsob0) (show 0 ≤ 1 / p by positivity)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
    have hC₀_enn : (C₀ : ℝ≥0∞) ^ (1 / p) ≤ ENNReal.ofReal K := by
      rw [← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg C₀.coe_nonneg (by positivity)]
      exact ENNReal.ofReal_le_ofReal hC₀_le
    calc (∫⁻ x, ‖g x‖ₑ ^ (2 * p)) ^ (1 / p)
        ≤ (C₀ : ℝ≥0∞) ^ (1 / p) * ∫⁻ x, ‖fderiv ℝ u x‖ₑ := hpow
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal (2 * I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ))) :=
          mul_le_mul' hC₀_enn hdu_int
      _ = ENNReal.ofReal (2 * K * I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul hK_pos.le]; congr 1; ring
  -- Step 2: Hölder interpolation between `L¹` and `L^{2p}` for `L²`.
  let a : ℝ := ((n : ℝ) + 1) / 2
  let b : ℝ := ((n : ℝ) + 1) / ((n : ℝ) - 1)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := div_pos hnp1_pos hnm1_pos
  have hab : a.HolderConjugate b := by
    refine ⟨?_, ha_pos, hb_pos⟩
    dsimp only [a, b]; field_simp [hnp1_pos.ne', hnm1_pos.ne']; ring
  have h1a : 1 / a = 2 / ((n : ℝ) + 1) := by dsimp only [a]; field_simp [hnp1_pos.ne']
  have h1b : 1 / b = (1 / p) * ((n : ℝ) / ((n : ℝ) + 1)) := by
    dsimp only [b, p]; field_simp [hnp1_pos.ne', hnm1_pos.ne', hn_pos.ne']
  have hI2_enn : ENNReal.ofReal I₂ ≤ ENNReal.ofReal
      ((2 * K) ^ ((n : ℝ) / ((n : ℝ) + 1)) * I₁ ^ (2 / ((n : ℝ) + 1)) *
        I₂ ^ ((n : ℝ) / (2 * ((n : ℝ) + 1))) * Id ^ ((n : ℝ) / (2 * ((n : ℝ) + 1)))) := by
    have hpt : ∀ x, ‖g x‖ₑ ^ (2 : ℝ) =
        (‖g x‖ₑ ^ (1 / a)) * (‖g x‖ₑ ^ (2 * p / b)) := fun x ↦ by
      have hexp : (2 : ℝ) = 1 / a + 2 * p / b := by
        dsimp only [a, b, p]; field_simp [hnp1_pos.ne', hnm1_pos.ne']; ring
      have hadd := ENNReal.rpow_add_of_nonneg (x := ‖g x‖ₑ) (y := 1 / a) (z := 2 * p / b)
        (by positivity) (by positivity)
      rw [← hexp] at hadd; exact hadd
    have hhold : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ x, ‖g x‖ₑ) ^ (1 / a) * (∫⁻ x, ‖g x‖ₑ ^ (2 * p)) ^ (1 / b) := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hab
        (hg_cd.continuous.eNorm.measurable.pow_const (1 / a)).aemeasurable
        (hg_cd.continuous.eNorm.measurable.pow_const (2 * p / b)).aemeasurable
      have h1 : (fun x ↦ (‖g x‖ₑ ^ (1 / a)) ^ a) = fun x ↦ ‖g x‖ₑ :=
        funext fun x ↦ by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel ha_pos.ne', ENNReal.rpow_one]
      have h2 : (fun x ↦ (‖g x‖ₑ ^ (2 * p / b)) ^ b) = fun x ↦ ‖g x‖ₑ ^ (2 * p) :=
        funext fun x ↦ by rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hb_pos.ne']
      simpa only [Pi.mul_apply, ← hpt, h1, h2] using h
    rw [hL2_eq, hL1_eq, h1a, h1b, ENNReal.rpow_mul] at hhold
    have hstep : (ENNReal.ofReal I₁) ^ (2 / ((n : ℝ) + 1)) *
          ((∫⁻ x, ‖g x‖ₑ ^ (2 * p)) ^ (1 / p)) ^ ((n : ℝ) / ((n : ℝ) + 1)) ≤
        (ENNReal.ofReal I₁) ^ (2 / ((n : ℝ) + 1)) *
          (ENNReal.ofReal (2 * K * I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ)))) ^
            ((n : ℝ) / ((n : ℝ) + 1)) := by
      gcongr
    refine hhold.trans (hstep.trans_eq ?_)
    have hbase_nn : 0 ≤ 2 * K * I₂ ^ (1 / (2 : ℝ)) * Id ^ (1 / (2 : ℝ)) := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg hI₁_nn (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hbase_nn (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hI₁_nn _)]
    congr 1
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hId_nn _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hI₂_nn _),
      ← Real.rpow_mul hI₂_nn, ← Real.rpow_mul hId_nn]
    have he : (1 / (2 : ℝ)) * ((n : ℝ) / ((n : ℝ) + 1)) =
        (n : ℝ) / (2 * ((n : ℝ) + 1)) := by field_simp [hnp1_pos.ne']
    rw [he]; ring
  have hI2_real : I₂ ≤ (2 * K) ^ ((n : ℝ) / ((n : ℝ) + 1)) * I₁ ^ (2 / ((n : ℝ) + 1)) *
      I₂ ^ ((n : ℝ) / (2 * ((n : ℝ) + 1))) * Id ^ ((n : ℝ) / (2 * ((n : ℝ) + 1))) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hI2_enn
  -- Step 3: Divide by `I₂ ^ (n / (2 (n + 1)))` and raise to `2 (n + 1) / n`.
  have hdiv : I₂ ^ (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) ≤
      (2 * K) ^ ((n : ℝ) / ((n : ℝ) + 1)) * I₁ ^ (2 / ((n : ℝ) + 1)) *
        Id ^ ((n : ℝ) / (2 * ((n : ℝ) + 1))) := by
    have hsplit : I₂ = I₂ ^ (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) *
        I₂ ^ ((n : ℝ) / (2 * ((n : ℝ) + 1))) := by
      rw [← Real.rpow_add hI₂_pos]
      have hexp : ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) +
          (n : ℝ) / (2 * ((n : ℝ) + 1)) = 1 := by
        field_simp [hnp1_pos.ne']; ring
      rw [hexp, Real.rpow_one]
    have hpos_fac : 0 < I₂ ^ ((n : ℝ) / (2 * ((n : ℝ) + 1))) :=
      Real.rpow_pos_of_pos hI₂_pos _
    nlinarith [show I₂ ^ (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) *
        I₂ ^ ((n : ℝ) / (2 * ((n : ℝ) + 1))) ≤
        ((2 * K) ^ ((n : ℝ) / ((n : ℝ) + 1)) * I₁ ^ (2 / ((n : ℝ) + 1)) *
          Id ^ ((n : ℝ) / (2 * ((n : ℝ) + 1)))) *
          I₂ ^ ((n : ℝ) / (2 * ((n : ℝ) + 1))) by
      rw [← hsplit]; linarith]
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hI₂_nn _) hdiv
    (show 0 ≤ 2 * ((n : ℝ) + 1) / (n : ℝ) by positivity)
  rw [← Real.rpow_mul hI₂_nn,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hId_nn _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hI₁_nn _),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hI₁_nn,
    ← Real.rpow_mul hId_nn] at hrpow
  have he1 : ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1) / (n : ℝ)) =
      1 + 2 / (n : ℝ) := by field_simp [hn_pos.ne', hnp1_pos.ne']
  have he2 : (n : ℝ) / ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) / (n : ℝ)) = 2 := by
    field_simp [hn_pos.ne', hnp1_pos.ne']
  have he3 : 2 / ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) / (n : ℝ)) = 4 / (n : ℝ) := by
    field_simp [hn_pos.ne', hnp1_pos.ne']; ring
  have he4 : (n : ℝ) / (2 * ((n : ℝ) + 1)) * (2 * ((n : ℝ) + 1) / (n : ℝ)) = 1 := by
    field_simp [hn_pos.ne', hnp1_pos.ne']
  rw [he1, he2, he3, he4, Real.rpow_two, Real.rpow_one] at hrpow
  refine hrpow.trans_eq ?_; ring

/-- **Nash inequality on a smooth bounded domain `Ω ⊆ ℝⁿ` (`n ≥ 2`).** -/
theorem nash_inequality_smoothDomain (hn : 2 ≤ n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
      ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      DifferentiableOn ℝ f (Ω : Set (EuclideanSpace ℝ (Fin n))) →
      ContinuousOn (gradient f) (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (f x) ^ 2) ^ (1 + 2 / (n : ℝ)) ≤
        C * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |f x|) ^ (4 / (n : ℝ)) *
          ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖gradient f x‖ ^ 2) +
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (f x) ^ 2) := by
  obtain ⟨A⟩ := exists_smoothBoundaryAtlas hn hΩ
  obtain ⟨C_E, hCE_pos, hNash⟩ := nash_inequality_euclidean hn
  obtain ⟨C₁, C₂, hC₁_pos, hC₂_pos, hExt⟩ := exists_hestenesExtend_bounds hn hΩ A
  refine ⟨C_E * C₁ ^ (4 / (n : ℝ)) * C₂, by positivity,
    fun {f} hf_cont hf_diff hf_grad ↦ ?_⟩
  let g := hestenesExtend hn A f
  have hg_cd : ContDiff ℝ 1 g := contDiff_hestenesExtend hn A hf_cont hf_diff hf_grad
  have hg_cs : HasCompactSupport g := hasCompactSupport_hestenesExtend hn A f
  obtain ⟨hL1, hH1⟩ := hExt hf_cont hf_diff hf_grad
  have hI2_le : ∫ x in (Ω : Set _), (f x) ^ 2 ≤ ∫ x, (g x) ^ 2 := by
    have heq : ∫ x in (Ω : Set _), (f x) ^ 2 = ∫ x in (Ω : Set _), (g x) ^ 2 :=
      setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
        dsimp only [g]; rw [hestenesExtend_eq_on_closure hn A f (subset_closure hx)]
    rw [heq]
    exact setIntegral_le_integral
      ((hg_cd.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq_of hg_cs))
      (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hI1_nn : 0 ≤ ∫ x in (Ω : Set _), |f x| := integral_nonneg fun _ ↦ abs_nonneg _
  have hJ_nn : 0 ≤ (∫ x in (Ω : Set _), ‖gradient f x‖ ^ 2) +
      ∫ x in (Ω : Set _), (f x) ^ 2 :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  calc (∫ x in (Ω : Set _), (f x) ^ 2) ^ (1 + 2 / (n : ℝ))
      ≤ (∫ x, (g x) ^ 2) ^ (1 + 2 / (n : ℝ)) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hI2_le (by positivity)
    _ ≤ C_E * (∫ x, |g x|) ^ (4 / (n : ℝ)) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 :=
        hNash hg_cd hg_cs
    _ ≤ C_E * (C₁ * ∫ x in (Ω : Set _), |f x|) ^ (4 / (n : ℝ)) *
          (C₂ * ((∫ x in (Ω : Set _), ‖gradient f x‖ ^ 2) +
            ∫ x in (Ω : Set _), (f x) ^ 2)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hL1 (by positivity))
          hCE_pos.le) hH1 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    _ = C_E * C₁ ^ (4 / (n : ℝ)) * C₂ *
          (∫ x in (Ω : Set _), |f x|) ^ (4 / (n : ℝ)) *
          ((∫ x in (Ω : Set _), ‖gradient f x‖ ^ 2) + ∫ x in (Ω : Set _), (f x) ^ 2) := by
        rw [Real.mul_rpow hC₁_pos.le hI1_nn]; ring

end NashInequality

section SmallTimeHeatBounds

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **`L¹(Ω)` contractivity of the Neumann heat semigroup.** -/
theorem integral_abs_neumannHeatSemigroup_le (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |neumannHeatSemigroup S h t x| ≤
      ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), |h y| := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hL1 : Integrable (h : EuclideanSpace ℝ (Fin n) → ℝ) μ :=
    (Lp.memLp h).integrable one_le_two
  have hKprod : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hΩ.isBounded.isCompact_closure.prod hΩ.isBounded.isCompact_closure
  obtain ⟨Mp, hMp⟩ := hKprod.exists_bound_of_continuousOn
    (contDiff_neumannHeatKernel_uncurry_space S ht).continuous.continuousOn
  have hprod_int : Integrable (Function.uncurry fun x y ↦ neumannHeatKernel S t x y * |h y|)
      (μ.prod μ) := by
    have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Mp * |h q.2|) (μ.prod μ) := by
      have hc : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ Mp) μ := integrable_const Mp
      simpa using hc.mul_prod hL1.norm
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun x y ↦ neumannHeatKernel S t x y * |h y|) (μ.prod μ) :=
      (contDiff_neumannHeatKernel_uncurry_space S ht).continuous.aestronglyMeasurable.mul
        (hL1.norm.aestronglyMeasurable.comp_snd)
    refine hdom.mono' hmeas ?_
    have hprod_eq : μ.prod μ = (volume.prod volume).restrict
        ((Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      Measure.prod_restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
        (Ω : Set (EuclideanSpace ℝ (Fin n)))
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem
      (Ω.isOpen.measurableSet.prod Ω.isOpen.measurableSet)] with q hq
    change ‖neumannHeatKernel S t q.1 q.2 * |h q.2|‖ ≤ Mp * |h q.2|
    rw [norm_mul, Real.norm_eq_abs (|h q.2|), abs_abs]
    exact mul_le_mul_of_nonneg_right
      (hMp q ⟨subset_closure hq.1, subset_closure hq.2⟩) (abs_nonneg _)
  have hu_int : Integrable (fun x ↦ |neumannHeatSemigroup S h t x|) μ :=
    ((contDiff_neumannHeatSemigroup_space S h ht).continuous.abs.continuousOn.integrableOn_compact
      hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have hpt : ∀ x ∈ (Ω : Set _), |neumannHeatSemigroup S h t x| ≤
      ∫ y in (Ω : Set _), neumannHeatKernel S t x y * |h y| := fun x hx ↦ by
    rw [neumannHeatSemigroup_eq_integral S h ht x]
    calc |∫ y in (Ω : Set _), neumannHeatKernel S t x y * h y|
        ≤ ∫ y in (Ω : Set _), |neumannHeatKernel S t x y * h y| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y ↦ neumannHeatKernel S t x y * h y)
      _ = ∫ y in (Ω : Set _), neumannHeatKernel S t x y * |h y| := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
          rw [abs_mul, abs_of_nonneg (neumannHeatKernel_nonneg S hρ_cd hρ_pos hρ_zero hρ_neg
            hρ_norm ht (subset_closure hx) (subset_closure hy))]
  calc ∫ x in (Ω : Set _), |neumannHeatSemigroup S h t x|
      ≤ ∫ x in (Ω : Set _), ∫ y in (Ω : Set _), neumannHeatKernel S t x y * |h y| :=
        setIntegral_mono_on hu_int hprod_int.integral_prod_left Ω.isOpen.measurableSet hpt
    _ = ∫ y in (Ω : Set _), ∫ x in (Ω : Set _), neumannHeatKernel S t x y * |h y| :=
        integral_integral_swap hprod_int
    _ = ∫ y in (Ω : Set _), |h y| := by
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y hy ↦ ?_
        rw [integral_mul_const]
        have hsymm : (∫ x in (Ω : Set _), neumannHeatKernel S t x y) =
            ∫ x in (Ω : Set _), neumannHeatKernel S t y x :=
          setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ neumannHeatKernel_symm S t x y
        rw [hsymm, integral_neumannHeatKernel_eq_one S ht (subset_closure hy), one_mul]

private lemma exists_bound_neumannHeatSemigroup_and_deriv (S : NeumannEigenbasis hn Ω hΩ ρ)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧
      (∀ s > t / 2, ∀ x, |neumannHeatSemigroup S h s x| ≤ M₀) ∧
      (∀ s > t / 2, ∀ x, |deriv (fun r ↦ neumannHeatSemigroup S h r x) s| ≤ M₁) := by
  let u₀ : S.idx → ℝ := fun i ↦ (‖h‖ * S.polyBoundC 0) *
    ((1 + S.eigval i) ^ S.polyBoundDeg 0 * Real.exp (-(S.eigval i) * (t / 2)))
  let u₁ : S.idx → ℝ := fun i ↦ (‖h‖ * S.polyBoundC 0) *
    ((1 + S.eigval i) ^ (1 + S.polyBoundDeg 0) * Real.exp (-(S.eigval i) * (t / 2)))
  have hu₀_sum : Summable u₀ :=
    (S.summable_poly_exp (S.polyBoundDeg 0) (by linarith only [ht])).mul_left _
  have hu₁_sum : Summable u₁ :=
    (S.summable_poly_exp (1 + S.polyBoundDeg 0) (by linarith only [ht])).mul_left _
  have hrepr : ∀ i, ‖S.basis.repr h i‖ ≤ ‖h‖ := fun i ↦ by
    rw [S.basis.repr_apply_apply, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by rw [S.basis.orthonormal.1 i, one_mul])
  have heig0 : ∀ i x,
      ‖S.eigfun i x‖ ≤ S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0 :=
    fun i x ↦ by simpa [norm_iteratedFDeriv_zero] using S.eigfun_iteratedFDeriv_le 0 i x
  refine ⟨∑' i, u₀ i, ∑' i, u₁ i, tsum_nonneg fun i ↦ ?_, fun s hs x ↦ ?_, fun s hs x ↦ ?_⟩
  · have := S.polyBoundC_nonneg 0; have := S.eigval_nonneg i; positivity
  · rw [neumannHeatSemigroup_eq_tsum]
    have hle : ∀ i,
        ‖Real.exp (-(S.eigval i) * s) * S.basis.repr h i * S.eigfun i x‖ ≤ u₀ i :=
      fun i ↦ by
        rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-(S.eigval i) * s) ≤ Real.exp (-(S.eigval i) * (t / 2)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hs, S.eigval_nonneg i])
        have h12 : Real.exp (-(S.eigval i) * s) * ‖S.basis.repr h i‖ ≤
            Real.exp (-(S.eigval i) * (t / 2)) * ‖h‖ :=
          mul_le_mul hexp (hrepr i) (norm_nonneg _) (Real.exp_pos _).le
        have h123 : Real.exp (-(S.eigval i) * s) * ‖S.basis.repr h i‖ * ‖S.eigfun i x‖ ≤
            Real.exp (-(S.eigval i) * (t / 2)) * ‖h‖ *
              (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) :=
          mul_le_mul h12 (heig0 i x) (norm_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        exact h123.trans_eq (by dsimp only [u₀]; ring)
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hu₀_sum
    exact (norm_tsum_le_tsum_norm hsum).trans (Summable.tsum_le_tsum hle hsum hu₀_sum)
  · rw [(hasDerivAt_neumannHeatSemigroup S h (by linarith only [ht, hs]) x).deriv]
    have hle : ∀ i, ‖-(S.eigval i) * Real.exp (-(S.eigval i) * s) *
        S.basis.repr h i * S.eigfun i x‖ ≤ u₁ i := fun i ↦ by
      rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (S.eigval_nonneg i), Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(S.eigval i) * s) ≤ Real.exp (-(S.eigval i) * (t / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hs, S.eigval_nonneg i])
      have hlam_nn : 0 ≤ 1 + S.eigval i := by linarith only [S.eigval_nonneg i]
      have h1 : S.eigval i * Real.exp (-(S.eigval i) * s) ≤
          (1 + S.eigval i) * Real.exp (-(S.eigval i) * (t / 2)) :=
        mul_le_mul (by linarith only []) hexp (Real.exp_pos _).le hlam_nn
      have h2 : S.eigval i * Real.exp (-(S.eigval i) * s) * ‖S.basis.repr h i‖ ≤
          (1 + S.eigval i) * Real.exp (-(S.eigval i) * (t / 2)) * ‖h‖ :=
        mul_le_mul h1 (hrepr i) (norm_nonneg _) (mul_nonneg hlam_nn (Real.exp_pos _).le)
      have h3 : S.eigval i * Real.exp (-(S.eigval i) * s) * ‖S.basis.repr h i‖ *
            ‖S.eigfun i x‖ ≤
          (1 + S.eigval i) * Real.exp (-(S.eigval i) * (t / 2)) * ‖h‖ *
            (S.polyBoundC 0 * (1 + S.eigval i) ^ S.polyBoundDeg 0) :=
        mul_le_mul h2 (heig0 i x) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hlam_nn (Real.exp_pos _).le) (norm_nonneg _))
      exact h3.trans_eq (by dsimp only [u₁]; rw [pow_add, pow_one]; ring)
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hu₁_sum
    exact (norm_tsum_le_tsum_norm hsum).trans (Summable.tsum_le_tsum hle hsum hu₁_sum)

/-- **Dirichlet energy dissipation:** for `t > 0`,
`d/dt ∫_Ω u(t, x)² dx = -2 ∫_Ω ‖∇u(t, x)‖² dx`. -/
theorem hasDerivAt_integral_sq_neumannHeatSemigroup (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (neumannHeatSemigroup S h s x) ^ 2)
      (-2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖gradient (neumannHeatSemigroup S h t) x‖ ^ 2) t := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨M₀, M₁, hM₀_nn, hu_bd, hdu_bd⟩ := exists_bound_neumannHeatSemigroup_and_deriv S h ht
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s x ↦ (neumannHeatSemigroup S h s x) ^ 2
  let F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s x ↦ 2 * neumannHeatSemigroup S h s x * deriv (fun r ↦ neumannHeatSemigroup S h r x) s
  have hF'_t_eq : F' t =ᵐ[μ] fun x ↦
      2 * (Laplacian.laplacian (neumannHeatSemigroup S h t) x * neumannHeatSemigroup S h t x) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    dsimp only [F']
    rw [deriv_neumannHeatSemigroup_eq_laplacian S h ht (subset_closure hx)]; ring
  have hut_c2 : ContDiff ℝ 2 (neumannHeatSemigroup S h t) :=
    (contDiff_neumannHeatSemigroup_space S h ht).of_le (by simp)
  have hF'_meas : AEStronglyMeasurable (F' t) μ :=
    ((continuous_const.mul (hut_c2.continuous_laplacian.mul
      (contDiff_neumannHeatSemigroup_space S h ht).continuous)).aestronglyMeasurable).congr
        hF'_t_eq.symm
  have ht_mem : t ∈ Ioi (t / 2) := Set.mem_Ioi.mpr (by linarith only [ht])
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht_mem) fun s hs ↦
      ((contDiff_neumannHeatSemigroup_space S h
        (by linarith only [ht, Set.mem_Ioi.mp hs])).continuous.pow 2).aestronglyMeasurable
  have hF_int : Integrable (F t) μ :=
    (((contDiff_neumannHeatSemigroup_space S h ht).continuous.pow 2).continuousOn
      |>.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure
  have hF_bd : ∀ᵐ x ∂μ, ∀ s ∈ Ioi (t / 2), ‖F' s x‖ ≤ 2 * M₀ * M₁ :=
    ae_of_all _ fun x s hs ↦ by
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hu_bd s hs x) (by norm_num))
        (hdu_bd s hs x) (abs_nonneg _) (by positivity)
  have hF_diff : ∀ᵐ x ∂μ, ∀ s ∈ Ioi (t / 2), HasDerivAt (F · x) (F' s x) s :=
    ae_of_all _ fun x s hs ↦ by
      have hs_pos : 0 < s := by linarith only [ht, Set.mem_Ioi.mp hs]
      have hd := hasDerivAt_neumannHeatSemigroup S h hs_pos x
      have hmul := hd.mul hd
      rw [← hd.deriv] at hmul
      refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ sq _)).congr_deriv ?_
      dsimp only [F']; ring
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (s := Ioi (t / 2)) (bound := fun _ ↦ 2 * M₀ * M₁)
    (isOpen_Ioi.mem_nhds ht_mem) hF_meas hF_int hF'_meas hF_bd
    (integrable_const (2 * M₀ * M₁)) hF_diff).2
  have hint_eq : ∫ x in (Ω : Set _), F' t x =
      -2 * ∫ x in (Ω : Set _), ‖gradient (neumannHeatSemigroup S h t) x‖ ^ 2 := by
    rw [integral_congr_ae hF'_t_eq, integral_const_mul,
      greenFirstIdentity_zeroNeumann hn hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero hρ_norm
        hut_c2 ((contDiff_neumannHeatSemigroup_space S h ht).of_le (by simp))
        (fun x hx ↦ neumann_neumannHeatSemigroup S h ht hx)]
    have hsq : ∫ x in (Ω : Set _), ⟪gradient (neumannHeatSemigroup S h t) x,
        gradient (neumannHeatSemigroup S h t) x⟫_ℝ =
        ∫ x in (Ω : Set _), ‖gradient (neumannHeatSemigroup S h t) x‖ ^ 2 :=
      setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ real_inner_self_eq_norm_sq _
    rw [hsq]; ring
  rwa [hint_eq] at hderiv

/-- **Small-time `L¹ → L²` ultracontractivity** of the Neumann heat semigroup via Nash's ODE. -/
theorem exists_integral_sq_neumannHeatSemigroup_smallTime_bound
    (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
      {t : ℝ}, 0 < t → t ≤ 1 →
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (neumannHeatSemigroup S h t x) ^ 2 ≤
        C * t ^ (-(n : ℝ) / 2) *
          (∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), |h y|) ^ 2 := by
  obtain ⟨C_N, hCN_pos, hNash⟩ := nash_inequality_smoothDomain hn hΩ.isSmoothBoundedDomain
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let C : ℝ := Real.exp 2 * ((n : ℝ) * C_N / 2) ^ ((n : ℝ) / 2)
  refine ⟨C, by positivity, fun h {t} ht ht1 ↦ ?_⟩
  let E : ℝ → ℝ := fun s ↦ ∫ x in (Ω : Set _), (neumannHeatSemigroup S h s x) ^ 2
  let A : ℝ := ∫ y in (Ω : Set _), |h y|
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ abs_nonneg _
  have hEt_nn : 0 ≤ E t := integral_nonneg fun _ ↦ sq_nonneg _
  change E t ≤ C * t ^ (-(n : ℝ) / 2) * A ^ 2
  rcases eq_or_lt_of_le hEt_nn with hEt_zero | hEt_pos
  · rw [← hEt_zero]; positivity
  have hE_anti : ∀ {s r : ℝ}, 0 < s → s ≤ r → E r ≤ E s := fun {s r} hs hsr ↦ by
    have hnorm : ∀ {u : ℝ}, 0 < u → E u = ‖neumannHeatOpL2 S u h‖ ^ 2 := fun {u} hu ↦ by
      have hinner : ⟪neumannHeatOpL2 S u h, neumannHeatOpL2 S u h⟫_ℝ =
          ∫ x in (Ω : Set _), ⟪(neumannHeatOpL2 S u h) x, (neumannHeatOpL2 S u h) x⟫_ℝ :=
        L2.inner_def _ _
      rw [real_inner_self_eq_norm_sq] at hinner; rw [hinner]
      refine integral_congr_ae ?_
      filter_upwards [neumannHeatOpL2_ae_eq_semigroup S h hu] with x hx
      rw [hx]; simp [sq]
    rw [hnorm (lt_of_lt_of_le hs hsr), hnorm hs]
    have hadd : neumannHeatOpL2 S r h = neumannHeatOpL2 S (r - s) (neumannHeatOpL2 S s h) := by
      simpa [sub_add_cancel] using neumannHeatOpL2_add S (sub_nonneg.mpr hsr) hs.le h
    rw [hadd]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_neumannHeatOpL2_le S (r - s) _) 2
  have hE_pos : ∀ s ∈ Icc (t / 2) t, 0 < E s := fun s hs ↦
    lt_of_lt_of_le hEt_pos (hE_anti (by linarith [hs.1]) hs.2)
  have hA_pos : 0 < A := by
    rcases eq_or_lt_of_le hA_nn with hA0 | hAp
    · exfalso
      have hu_cd := contDiff_neumannHeatSemigroup_space S h ht
      have hgrad_c : Continuous (gradient (neumannHeatSemigroup S h t)) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hu_cd.continuous_fderiv (by simp))
      have h1 := hNash hu_cd.continuous.continuousOn
        (hu_cd.differentiable (by simp)).differentiableOn hgrad_c.continuousOn
      have hL1 : ∫ x in (Ω : Set _), |neumannHeatSemigroup S h t x| ≤ 0 :=
        (integral_abs_neumannHeatSemigroup_le S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm h
          ht).trans_eq hA0.symm
      have hL1_eq : ∫ x in (Ω : Set _), |neumannHeatSemigroup S h t x| = 0 :=
        le_antisymm hL1 (integral_nonneg fun _ ↦ abs_nonneg _)
      rw [hL1_eq, Real.zero_rpow (by positivity), mul_zero, zero_mul] at h1
      linarith [Real.rpow_pos_of_pos hEt_pos (1 + 2 / (n : ℝ))]
    · exact hAp
  let z : ℝ → ℝ := fun s ↦ Real.exp (-2 * s) * E s
  have hz_pos : ∀ s ∈ Icc (t / 2) t, 0 < z s := fun s hs ↦
    mul_pos (Real.exp_pos _) (hE_pos s hs)
  have hz_deriv : ∀ s > 0, HasDerivAt z
      (-2 * Real.exp (-2 * s) *
        ((∫ x in (Ω : Set _), ‖gradient (neumannHeatSemigroup S h s) x‖ ^ 2) + E s)) s :=
    fun s hs ↦ by
      have he : HasDerivAt (fun r ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * s)) s := by
        have h1 := (Real.hasDerivAt_exp (-2 * s)).comp s ((hasDerivAt_id s).const_mul (-2))
        simpa [Function.comp_def, mul_comm] using h1
      have hE := hasDerivAt_integral_sq_neumannHeatSemigroup S hρ_cd hρ_pos hρ_zero hρ_norm h hs
      exact (he.mul hE).congr_deriv (by ring)
  let Φ : ℝ → ℝ := fun s ↦ z s ^ (-2 / (n : ℝ))
  have hΦ_deriv : ∀ s ∈ Icc (t / 2) t, HasDerivAt Φ
      ((4 / (n : ℝ)) * Real.exp (-2 * s) * z s ^ (-(1 + 2 / (n : ℝ))) *
        ((∫ x in (Ω : Set _), ‖gradient (neumannHeatSemigroup S h s) x‖ ^ 2) + E s)) s :=
    fun s hs ↦ by
      have hs_pos : 0 < s := by linarith [hs.1]
      have hd : HasDerivAt Φ
          ((-2 / (n : ℝ)) * z s ^ (-2 / (n : ℝ) - 1) *
            (-2 * Real.exp (-2 * s) *
              ((∫ x in (Ω : Set _),
                ‖gradient (neumannHeatSemigroup S h s) x‖ ^ 2) + E s))) s :=
        (Real.hasDerivAt_rpow_const (Or.inl (hz_pos s hs).ne')).comp s (hz_deriv s hs_pos)
      refine hd.congr_deriv ?_
      have heq : (-2 / (n : ℝ) - 1) = -(1 + 2 / (n : ℝ)) := by ring
      rw [heq]; ring
  have hΦ_cont : ContinuousOn Φ (Icc (t / 2) t) := fun s hs ↦
    (hΦ_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_hasDerivAt_eq_slope Φ _ (show t / 2 < t by linarith) hΦ_cont
      fun s hs ↦ hΦ_deriv s (Ioo_subset_Icc_self hs)
  have hξ_mem : ξ ∈ Icc (t / 2) t := Ioo_subset_Icc_self hξ
  have hξ_pos : 0 < ξ := by linarith [hξ.1]
  -- Lower bound `Φ'(ξ)` via Nash inequality on `Ω`.
  have hΦ'_ge : 4 / ((n : ℝ) * C_N * A ^ (4 / (n : ℝ))) ≤
      (4 / (n : ℝ)) * Real.exp (-2 * ξ) * z ξ ^ (-(1 + 2 / (n : ℝ))) *
        ((∫ x in (Ω : Set _), ‖gradient (neumannHeatSemigroup S h ξ) x‖ ^ 2) + E ξ) := by
    have hu_cd := contDiff_neumannHeatSemigroup_space S h hξ_pos
    have hgrad_c : Continuous (gradient (neumannHeatSemigroup S h ξ)) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hu_cd.continuous_fderiv (by simp))
    have hnash := hNash hu_cd.continuous.continuousOn
      (hu_cd.differentiable (by simp)).differentiableOn hgrad_c.continuousOn
    have hL1 :=
      integral_abs_neumannHeatSemigroup_le S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm h hξ_pos
    have hnash2 : E ξ ^ (1 + 2 / (n : ℝ)) ≤ C_N * A ^ (4 / (n : ℝ)) *
        ((∫ x in (Ω : Set _), ‖gradient (neumannHeatSemigroup S h ξ) x‖ ^ 2) + E ξ) :=
      hnash.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hL1 (by positivity))
        hCN_pos.le) (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
          (integral_nonneg fun _ ↦ sq_nonneg _)))
    have hJ_ge : E ξ ^ (1 + 2 / (n : ℝ)) / (C_N * A ^ (4 / (n : ℝ))) ≤
        (∫ x in (Ω : Set _), ‖gradient (neumannHeatSemigroup S h ξ) x‖ ^ 2) + E ξ :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hEz : E ξ = Real.exp (2 * ξ) * z ξ := by
      dsimp only [z]; rw [← mul_assoc, ← Real.exp_add]; simp
    have hprod_ge : Real.exp (-2 * ξ) * z ξ ^ (-(1 + 2 / (n : ℝ))) *
        E ξ ^ (1 + 2 / (n : ℝ)) ≥ 1 := by
      rw [hEz, Real.mul_rpow (Real.exp_pos _).le (hz_pos ξ hξ_mem).le,
        ← Real.exp_mul, ← mul_assoc, mul_assoc (Real.exp (-2 * ξ)),
        mul_comm (z ξ ^ (-(1 + 2 / (n : ℝ)))), ← mul_assoc (Real.exp (-2 * ξ)),
        ← Real.exp_add, mul_assoc, ← Real.rpow_add (hz_pos ξ hξ_mem), neg_add_cancel,
        Real.rpow_zero, mul_one]
      exact Real.one_le_exp (by
        have : -2 * ξ + 2 * ξ * (1 + 2 / (n : ℝ)) = 4 * ξ / (n : ℝ) := by ring
        rw [this]; positivity)
    calc 4 / ((n : ℝ) * C_N * A ^ (4 / (n : ℝ)))
        = (4 / (n : ℝ)) * (1 / (C_N * A ^ (4 / (n : ℝ)))) := by ring
      _ ≤ (4 / (n : ℝ)) * ((Real.exp (-2 * ξ) * z ξ ^ (-(1 + 2 / (n : ℝ))) *
            E ξ ^ (1 + 2 / (n : ℝ))) / (C_N * A ^ (4 / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod_ge (by positivity))
            (by positivity)
      _ = (4 / (n : ℝ)) * Real.exp (-2 * ξ) * z ξ ^ (-(1 + 2 / (n : ℝ))) *
            (E ξ ^ (1 + 2 / (n : ℝ)) / (C_N * A ^ (4 / (n : ℝ)))) := by ring
      _ ≤ (4 / (n : ℝ)) * Real.exp (-2 * ξ) * z ξ ^ (-(1 + 2 / (n : ℝ))) *
            ((∫ x in (Ω : Set _), ‖gradient (neumannHeatSemigroup S h ξ) x‖ ^ 2) + E ξ) :=
          mul_le_mul_of_nonneg_left hJ_ge (by have := hz_pos ξ hξ_mem; positivity)
  have hΦt_ge : 2 * t / ((n : ℝ) * C_N * A ^ (4 / (n : ℝ))) ≤ Φ t := by
    have hdiff : ((4 / (n : ℝ)) * Real.exp (-2 * ξ) * z ξ ^ (-(1 + 2 / (n : ℝ))) *
          ((∫ x in (Ω : Set _), ‖gradient (neumannHeatSemigroup S h ξ) x‖ ^ 2) + E ξ)) *
          (t - t / 2) = Φ t - Φ (t / 2) := by
      have htsub : t - t / 2 ≠ 0 := by linarith
      exact (eq_div_iff htsub).mp hslope
    have hΦ_half : 0 < Φ (t / 2) :=
      Real.rpow_pos_of_pos (hz_pos (t / 2) ⟨le_rfl, by linarith⟩) _
    have hmul := mul_le_mul_of_nonneg_right hΦ'_ge (show 0 ≤ t - t / 2 by linarith)
    have hsimp : 4 / ((n : ℝ) * C_N * A ^ (4 / (n : ℝ))) * (t - t / 2) =
        2 * t / ((n : ℝ) * C_N * A ^ (4 / (n : ℝ))) := by ring
    linarith
  -- Invert `z(t) ^ (-2/n) ≥ 2 t / (n C_N A^(4/n))` to bound `z(t)` and `E(t)`.
  have hzt_pos : 0 < z t := hz_pos t ⟨by linarith, le_rfl⟩
  have hrhs_pos : 0 < 2 * t / ((n : ℝ) * C_N * A ^ (4 / (n : ℝ))) := by positivity
  have hzt_le : z t ≤ ((n : ℝ) * C_N / 2) ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) * A ^ 2 := by
    have h1 := Real.rpow_le_rpow_of_nonpos hrhs_pos hΦt_ge (show -(n : ℝ) / 2 ≤ 0 by linarith)
    have hlhs : Φ t ^ (-(n : ℝ) / 2) = z t := by
      dsimp only [Φ]; rw [← Real.rpow_mul hzt_pos.le]
      have : -2 / (n : ℝ) * (-(n : ℝ) / 2) = 1 := by field_simp [hn_pos.ne']
      rw [this, Real.rpow_one]
    rw [hlhs] at h1
    refine h1.trans_eq ?_
    have hrew : 2 * t / ((n : ℝ) * C_N * A ^ (4 / (n : ℝ))) =
        (((n : ℝ) * C_N / 2)⁻¹ * t) * (A ^ (4 / (n : ℝ)))⁻¹ := by
      field_simp [hn_pos.ne', hCN_pos.ne', (Real.rpow_pos_of_pos hA_pos _).ne']
    have hneg_half : -(-(n : ℝ) / 2) = (n : ℝ) / 2 := by ring
    rw [hrew, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) ht.le,
      Real.inv_rpow (by positivity), Real.inv_rpow (Real.rpow_nonneg hA_nn _),
      ← Real.rpow_neg (by positivity), ← Real.rpow_neg (Real.rpow_nonneg hA_nn _),
      hneg_half, ← Real.rpow_mul hA_nn]
    have heA : 4 / (n : ℝ) * ((n : ℝ) / 2) = 2 := by field_simp [hn_pos.ne']; ring
    rw [heA, Real.rpow_two]
  have hEt_eq : E t = Real.exp (2 * t) * z t := by
    dsimp only [z]; rw [← mul_assoc, ← Real.exp_add]; simp
  calc E t = Real.exp (2 * t) * z t := hEt_eq
    _ ≤ Real.exp 2 * (((n : ℝ) * C_N / 2) ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) * A ^ 2) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hzt_le hzt_pos.le (Real.exp_pos _).le
    _ = C * t ^ (-(n : ℝ) / 2) * A ^ 2 := by dsimp only [C]; ring

/-- **Small-time `L²` norm bound on the Neumann heat kernel** (`0 < t ≤ 1`). -/
theorem exists_integral_sq_neumannHeatKernel_smallTime_bound
    (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (neumannHeatKernel S t x y) ^ 2 ≤
          C * t ^ (-(n : ℝ) / 2) := by
  obtain ⟨C₁, hC₁_pos, hbd⟩ := exists_integral_sq_neumannHeatSemigroup_smallTime_bound
    S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  refine ⟨C₁ * 2 ^ ((n : ℝ) / 2), by positivity, fun {t} ht ht1 y hy ↦ ?_⟩
  have hhalf : 0 < t / 2 := half_pos ht
  have hf_cont : Continuous (fun z ↦ neumannHeatKernel S (t / 2) z y) :=
    (contDiff_neumannHeatKernel_left S hhalf y).continuous
  obtain ⟨M, hM⟩ :=
    hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn hf_cont.continuousOn
  have hmem : MemLp (fun z ↦ neumannHeatKernel S (t / 2) z y) 2
      (volume.restrict (Ω : Set _)) :=
    MemLp.of_bound hf_cont.aestronglyMeasurable M
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun z hz ↦ hM z (subset_closure hz))
  let h := hmem.toLp (fun z ↦ neumannHeatKernel S (t / 2) z y)
  have hu_eq : ∀ x, neumannHeatSemigroup S h (t / 2) x = neumannHeatKernel S t x y := fun x ↦ by
    rw [neumannHeatSemigroup_eq_integral S h hhalf x]
    have hcongr : ∫ z in (Ω : Set _), neumannHeatKernel S (t / 2) x z * h z =
        ∫ z in (Ω : Set _),
          neumannHeatKernel S (t / 2) x z * neumannHeatKernel S (t / 2) z y := by
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with z hz; rw [hz]
    rw [hcongr, chapmanKolmogorov_neumannHeatKernel S hhalf hhalf x y, add_halves]
  have hL1_eq : ∫ z in (Ω : Set _), |h z| = 1 := by
    have h1 : ∫ z in (Ω : Set _), |h z| =
        ∫ z in (Ω : Set _), |neumannHeatKernel S (t / 2) y z| := by
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with z hz
      rw [hz, neumannHeatKernel_symm]
    rw [h1,
      integral_abs_neumannHeatKernel_eq_one S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm hhalf hy]
  have happly := hbd h hhalf (by linarith)
  simp_rw [hu_eq] at happly
  rw [hL1_eq, one_pow, mul_one] at happly
  refine happly.trans_eq ?_
  have hneg_half : -(-(n : ℝ) / 2) = (n : ℝ) / 2 := by ring
  rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv (t ^ _),
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), hneg_half]
  ring

/-- **Small-time pointwise ultracontractive bound on the Neumann heat kernel:**
for `0 < t ≤ 1` and `x, y ∈ closure Ω`, `p(t, x, y) ≤ C t^{-n/2}`. -/
theorem exists_neumannHeatKernel_smallTime_bound (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ∀ y ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n))),
        neumannHeatKernel S t x y ≤ C * t ^ (-(n : ℝ) / 2) := by
  obtain ⟨C₂, hC₂_pos, hL2⟩ := exists_integral_sq_neumannHeatKernel_smallTime_bound
    S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
  refine ⟨C₂ * 2 ^ ((n : ℝ) / 2), by positivity, fun {t} ht ht1 x hx y hy ↦ ?_⟩
  have hhalf : 0 < t / 2 := half_pos ht
  have hpx_int : IntegrableOn (fun z ↦ (neumannHeatKernel S (t / 2) z x) ^ 2) (Ω : Set _) :=
    (((contDiff_neumannHeatKernel_left S hhalf x).continuous.pow
      2).continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
        subset_closure
  have hpy_int : IntegrableOn (fun z ↦ (neumannHeatKernel S (t / 2) z y) ^ 2) (Ω : Set _) :=
    (((contDiff_neumannHeatKernel_left S hhalf y).continuous.pow
      2).continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
        subset_closure
  have hprod_int : IntegrableOn
      (fun z ↦ neumannHeatKernel S (t / 2) x z * neumannHeatKernel S (t / 2) z y)
      (Ω : Set _) := by
    have hcont : Continuous (fun z ↦ neumannHeatKernel S (t / 2) z x *
        neumannHeatKernel S (t / 2) z y) :=
      (contDiff_neumannHeatKernel_left S hhalf x).continuous.mul
        (contDiff_neumannHeatKernel_left S hhalf y).continuous
    have hrew : (fun z ↦ neumannHeatKernel S (t / 2) x z * neumannHeatKernel S (t / 2) z y) =
        fun z ↦ neumannHeatKernel S (t / 2) z x * neumannHeatKernel S (t / 2) z y :=
      funext fun z ↦ by rw [neumannHeatKernel_symm]
    rw [hrew]
    exact (hcont.continuousOn.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set
      subset_closure
  calc neumannHeatKernel S t x y
      = ∫ z in (Ω : Set _),
          neumannHeatKernel S (t / 2) x z * neumannHeatKernel S (t / 2) z y := by
        rw [chapmanKolmogorov_neumannHeatKernel S hhalf hhalf x y, add_halves]
    _ ≤ ∫ z in (Ω : Set _), ((neumannHeatKernel S (t / 2) z x) ^ 2 +
          (neumannHeatKernel S (t / 2) z y) ^ 2) / 2 := by
        refine setIntegral_mono_on hprod_int ((hpx_int.add hpy_int).div_const 2)
          Ω.isOpen.measurableSet fun z _ ↦ ?_
        rw [neumannHeatKernel_symm S (t / 2) x z]
        nlinarith [sq_nonneg (neumannHeatKernel S (t / 2) z x - neumannHeatKernel S (t / 2) z y)]
    _ = ((∫ z in (Ω : Set _), (neumannHeatKernel S (t / 2) z x) ^ 2) +
          ∫ z in (Ω : Set _), (neumannHeatKernel S (t / 2) z y) ^ 2) / 2 := by
        rw [integral_div, integral_add hpx_int hpy_int]
    _ ≤ (C₂ * (t / 2) ^ (-(n : ℝ) / 2) + C₂ * (t / 2) ^ (-(n : ℝ) / 2)) / 2 :=
        div_le_div_of_nonneg_right
          (add_le_add (hL2 hhalf (by linarith) x hx) (hL2 hhalf (by linarith) y hy)) (by norm_num)
    _ = C₂ * 2 ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) := by
        have hneg_half : -(-(n : ℝ) / 2) = (n : ℝ) / 2 := by ring
        rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv (t ^ _),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), hneg_half]
        ring

end SmallTimeHeatBounds

end TauCeti.PDE
end
end
