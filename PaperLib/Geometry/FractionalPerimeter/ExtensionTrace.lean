module

public import PaperLib.Geometry.FractionalPerimeter.Stationary
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic

import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The Caffarelli--Roquejoffre--Savin Extension--Trace Energy Estimate

This module proves the Caffarelli--Roquejoffre--Savin extension--trace energy estimate
(Caffarelli--Roquejoffre--Savin 2010, *Comm. Pure Appl. Math.* 63(9), Proposition 7.1(a))
under standard Lean axioms, together with its general Gagliardo boundary-energy form for functions
in the weighted tail space `L_{s/2}(E)` and the shifted-ball hypothesis-sharpness counterexample:

1. **General Gagliardo extension--trace bound
   (`MeasureTheory.csExtensionEnergyBall_le_setLIntegral_gagliardo`)**:
   in any finite-dimensional real inner product space `E` of dimension `n ≥ 1`, there exists a
   dimensional constant `C > 0` (independent of `s ∈ (0, 1)`) such that for every
   `g ∈ L_{s/2}(E)`, `x ∈ E`, and `R > 0`,
   `Φ_s(g; x, R) ≤ C R^{s - n} ∫_{z ∈ B_R(x)} ∫_{y ∈ E} |g(y) - g(z)|² ‖z - y‖^{-(n + s)} dy dz`.
2. **Sharp `s`-uniform set extension--trace bound
   (`MeasureTheory.csPhi_le_fractionalPerimeter_ball`)**:
   specializing `g` to the signed indicator `χ̃_{E₀}` of any Lebesgue null-measurable set `E₀ ⊆ E`
   gives `Φ_{E₀, x}(R) ≤ C R^{s - n} Per_s(E₀, B_R(x))` with `C > 0` independent of `s ∈ (0, 1)`.
3. **Caffarelli--Roquejoffre--Savin Proposition 7.1(a)
   (`MeasureTheory.caffarelli_roquejoffre_savin_extension_trace` and
   `MeasureTheory.caffarelli_roquejoffre_savin_extension_trace_innerProductSpace`)**:
   deduces `Φ_{E₀, x}(R) ≤ C s⁻¹ R^{s - n} Per_s(E₀, B_{2R}(x))` on `EuclideanSpace ℝ (Fin n)`
   and on any finite-dimensional real inner product space `E` (`1 ≤ Module.finrank ℝ E`).
4. **Sharpness of centering `B_{2R}(x)` at `x`
   (`MeasureTheory.tendsto_fractionalPerimeter_shifted_ball_ball_zero`)**:
   as `‖v‖ → ∞`, `Per_s(B_1(v), B_2(0)) → 0` while `Φ_{B_1(v), x₀ + v}(1) = Φ_{B_1(0), x₀}(1)`.

## Main declarations

* `MeasureTheory.csExtensionEnergyBall_le_setLIntegral_gagliardo`
* `MeasureTheory.csPhi_le_fractionalPerimeter_ball`
* `MeasureTheory.caffarelli_roquejoffre_savin_extension_trace`
* `MeasureTheory.caffarelli_roquejoffre_savin_extension_trace_innerProductSpace`
* `MeasureTheory.tendsto_fractionalPerimeter_shifted_ball_ball_zero`
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Private Gamma and fractional-Poisson-constant asymptotics -/

section GammaBounds

private theorem exists_pos_bounds_Gamma_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x ∈ Icc a b, m ≤ Real.Gamma x ∧ Real.Gamma x ≤ M := by
  have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha hx.1
  have hcont := Real.differentiableOn_Gamma_Ioi.continuousOn.mono hsub
  obtain ⟨x₁, hx₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hcont
  obtain ⟨x₂, hx₂, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont
  exact ⟨Real.Gamma x₁, Real.Gamma x₂, Real.Gamma_pos_of_pos (hsub hx₁),
    Real.Gamma_pos_of_pos (hsub hx₂), fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩

private theorem exists_fracPoissonConst_bounds {n : ℕ} (hn : 1 ≤ n) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {σ : ℝ}, 0 < σ → σ < 1 / 2 →
        TauCeti.RealFracSobolev.fracPoissonConst n σ ≤ C₁ * σ ∧
          (TauCeti.RealFracSobolev.fracPoissonConst n σ)⁻¹ ≤ C₂ * σ⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  obtain ⟨m₁, M₁, hm₁, hM₁, hb₁⟩ :=
    exists_pos_bounds_Gamma_Icc hn_pos (by linarith : (n : ℝ) / 2 ≤ (n : ℝ) / 2 + 1 / 2)
  obtain ⟨m₂, M₂, hm₂, hM₂, hb₂⟩ :=
    exists_pos_bounds_Gamma_Icc zero_lt_one (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hpi : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  refine ⟨M₁ / (Real.pi ^ ((n : ℝ) / 2) * m₂), Real.pi ^ ((n : ℝ) / 2) * M₂ / m₁,
    by positivity, by positivity, fun {σ} hσ0 hσ1 ↦ ?_⟩
  obtain ⟨hG₁_lo, hG₁_hi⟩ := hb₁ ((n : ℝ) / 2 + σ) ⟨by linarith, by linarith⟩
  obtain ⟨hG₂_lo, hG₂_hi⟩ := hb₂ (σ + 1) ⟨by linarith, by linarith⟩
  have hGσ1_pos : 0 < Real.Gamma (σ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG₁_pos : 0 < Real.Gamma ((n : ℝ) / 2 + σ) := Real.Gamma_pos_of_pos (by linarith)
  have hrec : Real.Gamma σ = Real.Gamma (σ + 1) / σ := by
    rw [Real.Gamma_add_one hσ0.ne', mul_div_cancel_left₀ _ hσ0.ne']
  have hrew : TauCeti.RealFracSobolev.fracPoissonConst n σ =
      Real.Gamma ((n : ℝ) / 2 + σ) / (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (σ + 1)) * σ := by
    rw [TauCeti.RealFracSobolev.fracPoissonConst_def, hrec]
    field_simp [hpi.ne', hGσ1_pos.ne', hσ0.ne']
  refine ⟨hrew ▸ mul_le_mul_of_nonneg_right
    (div_le_div₀ hM₁.le hG₁_hi (mul_pos hpi hm₂) (mul_le_mul_of_nonneg_left hG₂_lo hpi.le))
    hσ0.le, ?_⟩
  have hinv : (TauCeti.RealFracSobolev.fracPoissonConst n σ)⁻¹ =
      (Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (σ + 1) / Real.Gamma ((n : ℝ) / 2 + σ)) * σ⁻¹ := by
    rw [hrew]; field_simp [hpi.ne', hGσ1_pos.ne', hG₁_pos.ne', hσ0.ne']
  exact hinv ▸ mul_le_mul_of_nonneg_right
    (div_le_div₀ (mul_pos hpi hM₂).le (mul_le_mul_of_nonneg_left hG₂_hi hpi.le) hm₁ hG₁_lo)
    (inv_nonneg.mpr hσ0.le)

end GammaBounds

/-! ### Private Poisson-kernel domination and parametric differentiation -/

section ParametricDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def extKernelAux (n : ℕ) (s : ℝ) (w : E) (t : ℝ) : ℝ :=
  t ^ (s - 1) / (‖w‖ ^ 2 + t ^ 2) ^ (((n : ℝ) + s) / 2)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem extKernelAux_nonneg {n : ℕ} {s : ℝ} (w : E) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ extKernelAux n s w t :=
  div_nonneg (Real.rpow_nonneg ht _) (Real.rpow_nonneg (by positivity) _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem extKernelAux_eq_mul_fracPoissonKernel {s : ℝ} (w : E) {t : ℝ} (ht : 0 < t) :
    TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
        extKernelAux (Module.finrank ℝ E) s w t =
      t⁻¹ * TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t w := by
  rw [extKernelAux, TauCeti.RealFracSobolev.fracPoissonKernel_def, show 2 * (s / 2) = s by ring]
  have ht_pow : t ^ (s - 1) = t⁻¹ * t ^ s := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht, show -1 + s = s - 1 by ring]
  rw [ht_pow]; ring

private theorem integrable_extKernelAux_mul {s : ℝ} (hs0 : 0 < s)
    {f : E → ℝ} (hf : TauCeti.RealFracSobolev.MemWeightedLs (s / 2) f) (z₀ : E)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Integrable (fun y : E ↦ extKernelAux (Module.finrank ℝ E) s (z₀ - y) t₀ * |f y|) volume := by
  set c : ℝ := TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2)
  have hc : 0 < c := TauCeti.RealFracSobolev.fracPoissonConst_pos _ (half_pos hs0)
  refine ((TauCeti.RealFracSobolev.integrable_fracPoissonKernel_mul (half_pos hs0) ht₀ hf.abs
    z₀).const_mul (t₀⁻¹ / c)).congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [c]
  have h2 := extKernelAux_eq_mul_fracPoissonKernel (s := s) (z₀ - y) ht₀
  calc t₀⁻¹ / TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
        (TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t₀ (z₀ - y) * |f y|)
      = (t₀⁻¹ * TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t₀ (z₀ - y)) /
          TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) * |f y| := by ring
    _ = extKernelAux (Module.finrank ℝ E) s (z₀ - y) t₀ * |f y| := by
        rw [← h2, mul_div_cancel_left₀ _ hc.ne']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fracPoissonKernel_le_uniform_weighted {σ : ℝ} (hσ : 0 < σ) (z₀ : E)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ ball z₀ 1, ∀ t ∈ Ioo (t₀ / 2) (2 * t₀), ∀ y : E,
      TauCeti.RealFracSobolev.fracPoissonKernel σ t (z - y) ≤
        M / (1 + ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ)) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := n + 2 * σ
  set c : ℝ := TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) σ
  have hc : 0 < c := TauCeti.RealFracSobolev.fracPoissonConst_pos _ hσ
  set R₀ : ℝ := max 1 (2 * (‖z₀‖ + 1))
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set M₁ : ℝ := c * (t₀ / 2) ^ (-n) * (1 + R₀ ^ α)
  set M₂ : ℝ := 2 * 2 ^ α * c * (2 * t₀) ^ (2 * σ)
  refine ⟨max M₁ M₂, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun z hz t ht y ↦ ?_⟩
  have ht_pos : 0 < t := lt_trans (half_pos ht₀) ht.1
  have hden_pos : 0 < 1 + ‖y‖ ^ α :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (norm_nonneg y) α)
  by_cases hyR : ‖y‖ ≤ R₀
  · have hkern := TauCeti.RealFracSobolev.fracPoissonKernel_le_const hσ ht_pos (z - y)
    have ht_pow : t ^ (-n) ≤ (t₀ / 2) ^ (-n) := by
      rw [Real.rpow_neg ht_pos.le, Real.rpow_neg (half_pos ht₀).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos ht₀) _)
        (Real.rpow_le_rpow (half_pos ht₀).le ht.1.le (Nat.cast_nonneg _))
    have hy_pow : 1 + ‖y‖ ^ α ≤ 1 + R₀ ^ α := by gcongr
    calc TauCeti.RealFracSobolev.fracPoissonKernel σ t (z - y)
        ≤ c * (t₀ / 2) ^ (-n) := hkern.trans (mul_le_mul_of_nonneg_left ht_pow hc.le)
      _ = (c * (t₀ / 2) ^ (-n) * (1 + ‖y‖ ^ α)) / (1 + ‖y‖ ^ α) := by
          rw [mul_div_cancel_right₀ _ hden_pos.ne']
      _ ≤ max M₁ M₂ / (1 + ‖y‖ ^ α) := div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hy_pow (by positivity)).trans (le_max_left _ _)) hden_pos.le
  · push Not at hyR
    have hy1 : 1 ≤ ‖y‖ := (le_max_left 1 _).trans hyR.le
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
      have htri := norm_add_le z₀ (z - z₀)
      rw [add_sub_cancel] at htri; linarith
    have hzy : 2 * ‖z‖ ≤ ‖y‖ := by linarith [le_max_right 1 (2 * (‖z₀‖ + 1))]
    have htail := TauCeti.RealFracSobolev.fracPoissonKernel_sub_le_tail hσ ht_pos hy1 hzy
    have ht_up : t ^ (2 * σ) ≤ (2 * t₀) ^ (2 * σ) :=
      Real.rpow_le_rpow ht_pos.le ht.2.le (by positivity)
    exact htail.trans (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left ht_up (by positivity)).trans (le_max_right _ _)) hden_pos.le)

private theorem csPoissonExtension_const {σ : ℝ} (hσ : 0 < σ) (a : ℝ) (z : E)
    {t : ℝ} (ht : 0 < t) :
    TauCeti.RealFracSobolev.csPoissonExtension σ (fun _ : E ↦ a) z t = a := by
  rw [TauCeti.RealFracSobolev.csPoissonExtension_def, integral_mul_const,
    integral_sub_left_eq_self (TauCeti.RealFracSobolev.fracPoissonKernel σ t) volume z,
    TauCeti.RealFracSobolev.integral_fracPoissonKernel hσ ht, one_mul]

private def spatialDerivIntegrand (s t : ℝ) (f : E → ℝ) (z y : E) : E →L[ℝ] ℝ :=
  (-(TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
      ((Module.finrank ℝ E : ℝ) + s) * t ^ s * f y /
      (‖z - y‖ ^ 2 + t ^ 2) ^ (((Module.finrank ℝ E : ℝ) + s + 2) / 2))) •
    innerSL ℝ (z - y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasFDerivAt_fracPoissonKernel_mul {s t : ℝ} (ht : 0 < t) (f : E → ℝ)
    (z y : E) :
    HasFDerivAt (fun w : E ↦ TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t (w - y) * f y)
      (spatialDerivIntegrand s t f z y) z := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set c : ℝ := TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2)
  have hq_pos : 0 < ‖z - y‖ ^ 2 + t ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)
  have hq : HasFDerivAt (fun w : E ↦ ‖w - y‖ ^ 2 + t ^ 2) (2 • innerSL ℝ (z - y)) z :=
    (TauCeti.hasFDerivAt_norm_sq_sub y z).add_const (t ^ 2)
  have hrpow : HasFDerivAt (fun w : E ↦ (‖w - y‖ ^ 2 + t ^ 2) ^ (-((n + s) / 2)))
      ((-((n + s) / 2) * (‖z - y‖ ^ 2 + t ^ 2) ^ (-((n + s) / 2) - 1)) •
        (2 • innerSL ℝ (z - y))) z :=
    hq.rpow_const (Or.inl hq_pos.ne')
  have hrew_fn : (fun w : E ↦ TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t (w - y) * f y) =
      fun w : E ↦ (c * t ^ s * f y) * (‖w - y‖ ^ 2 + t ^ 2) ^ (-((n + s) / 2)) := by
    ext w
    have hw_pos : 0 < ‖w - y‖ ^ 2 + t ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)
    rw [TauCeti.RealFracSobolev.fracPoissonKernel_def, show 2 * (s / 2) = s by ring,
      Real.rpow_neg hw_pos.le]
    dsimp [c, n]; ring
  rw [hrew_fn]
  refine (hrpow.const_mul (c * t ^ s * f y)).congr_fderiv ?_
  ext v
  simp only [spatialDerivIntegrand, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hexp : (‖z - y‖ ^ 2 + t ^ 2) ^ (-((n + s) / 2) - 1) =
      ((‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s + 2) / 2))⁻¹ := by
    rw [show -((n + s) / 2) - 1 = -((n + s + 2) / 2) by ring, Real.rpow_neg hq_pos.le]
  rw [hexp]; dsimp [c, n]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_spatialDerivIntegrand_le {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) (f : E → ℝ) (z y : E) :
    ‖spatialDerivIntegrand s t f z y‖ ≤
      ((Module.finrank ℝ E : ℝ) + 1) *
        TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
          extKernelAux (Module.finrank ℝ E) s (z - y) t * |f y| := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set c : ℝ := TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2)
  have hc : 0 < c := TauCeti.RealFracSobolev.fracPoissonConst_pos _ (half_pos hs0)
  have hq_pos : 0 < ‖z - y‖ ^ 2 + t ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)
  rw [spatialDerivIntegrand, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_neg,
    abs_div, abs_mul, abs_of_pos (mul_pos (mul_pos hc (by positivity)) (Real.rpow_pos_of_pos ht _)),
    abs_of_pos (Real.rpow_pos_of_pos hq_pos _)]
  have hsplit_den : (‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s + 2) / 2) =
      (‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2) * (‖z - y‖ ^ 2 + t ^ 2) := by
    rw [← Real.rpow_add_one hq_pos.ne', show (n + s) / 2 + 1 = (n + s + 2) / 2 by ring]
  have ht_pow : t ^ s = t ^ (s - 1) * t := by
    rw [← Real.rpow_add_one ht.ne', show s - 1 + 1 = s by ring]
  have hfrac_le : t * ‖z - y‖ / (‖z - y‖ ^ 2 + t ^ 2) ≤ 1 :=
    (div_le_one hq_pos).mpr (by nlinarith [sq_nonneg (‖z - y‖ - t), norm_nonneg (z - y)])
  have hrew : c * (n + s) * t ^ s * |f y| /
        (‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s + 2) / 2) * ‖z - y‖ =
      (n + s) * (c * extKernelAux (Module.finrank ℝ E) s (z - y) t * |f y|) *
        (t * ‖z - y‖ / (‖z - y‖ ^ 2 + t ^ 2)) := by
    rw [hsplit_den, ht_pow, extKernelAux]; dsimp [n]
    field_simp [hq_pos.ne', (Real.rpow_pos_of_pos hq_pos ((n + s) / 2)).ne']
  rw [hrew]
  have hfac_nn : 0 ≤ c * extKernelAux (Module.finrank ℝ E) s (z - y) t * |f y| :=
    mul_nonneg (mul_nonneg hc.le (extKernelAux_nonneg _ ht.le)) (abs_nonneg _)
  calc (n + s) * (c * extKernelAux (Module.finrank ℝ E) s (z - y) t * |f y|) *
          (t * ‖z - y‖ / (‖z - y‖ ^ 2 + t ^ 2))
      ≤ (n + s) * (c * extKernelAux (Module.finrank ℝ E) s (z - y) t * |f y|) * 1 :=
        mul_le_mul_of_nonneg_left hfrac_le (mul_nonneg (by positivity) hfac_nn)
    _ ≤ (n + 1) * c * extKernelAux (Module.finrank ℝ E) s (z - y) t * |f y| := by
        linarith [mul_le_mul_of_nonneg_right (by linarith : n + s ≤ n + 1) hfac_nn]

private theorem norm_fderiv_csPoissonExtension_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {f : E → ℝ} (hf : TauCeti.RealFracSobolev.MemWeightedLs (s / 2) f) (z₀ : E)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ‖fderiv ℝ (fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) f z t₀) z₀‖ ≤
      ((Module.finrank ℝ E : ℝ) + 1) *
        TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
          ∫ y : E, extKernelAux (Module.finrank ℝ E) s (z₀ - y) t₀ * |f y| := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨M, hM, hdom⟩ := fracPoissonKernel_le_uniform_weighted (half_pos hs0) z₀ ht₀
  have ht_mem : t₀ ∈ Ioo (t₀ / 2) (2 * t₀) := ⟨by linarith, by linarith⟩
  set bound : E → ℝ := fun y ↦ ((n + 1) * t₀⁻¹ * M) * (|f y| / (1 + ‖y‖ ^ (n + 2 * (s / 2))))
  have hbound_int : Integrable bound volume :=
    hf.abs.integrable_weighted.const_mul ((n + 1) * t₀⁻¹ * M)
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable
      (fun y : E ↦ TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t₀ (z - y) * f y) volume :=
    Filter.Eventually.of_forall fun z ↦
      ((TauCeti.RealFracSobolev.continuous_fracPoissonKernel (s / 2) ht₀).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hF_int := TauCeti.RealFracSobolev.integrable_fracPoissonKernel_mul (half_pos hs0) ht₀ hf z₀
  have hF'_meas : AEStronglyMeasurable (spatialDerivIntegrand s t₀ f z₀) volume := by
    unfold spatialDerivIntegrand
    have hsc : AEStronglyMeasurable (fun y : E ↦
        -(TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
          (n + s) * t₀ ^ s / (‖z₀ - y‖ ^ 2 + t₀ ^ 2) ^ ((n + s + 2) / 2)) * f y) volume := by
      refine (Continuous.aestronglyMeasurable ?_).mul hf.aestronglyMeasurable
      refine Continuous.neg (continuous_const.div ?_ fun _ ↦ ?_)
      · exact (((continuous_const.sub continuous_id).norm.pow 2).add
          continuous_const).rpow_const fun _ ↦
          Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht₀)).ne'
      · exact (Real.rpow_pos_of_pos
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht₀)) _).ne'
    have hclm : AEStronglyMeasurable (fun y : E ↦ innerSL ℝ (z₀ - y)) volume :=
      ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    exact (hsc.smul hclm).congr (Filter.Eventually.of_forall fun y ↦ by dsimp [n]; congr 1; ring)
  have h_le : ∀ᵐ y ∂volume, ∀ z ∈ ball z₀ 1, ‖spatialDerivIntegrand s t₀ f z y‖ ≤ bound y :=
    Filter.Eventually.of_forall fun y z hz ↦ by
      have h1 := norm_spatialDerivIntegrand_le hs0 hs1 ht₀ f z y
      have h2 := extKernelAux_eq_mul_fracPoissonKernel (s := s) (z - y) ht₀
      have h3 := hdom z hz t₀ ht_mem y
      calc ‖spatialDerivIntegrand s t₀ f z y‖
          ≤ (n + 1) * (TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
              extKernelAux (Module.finrank ℝ E) s (z - y) t₀) * |f y| := by linarith
        _ = (n + 1) * t₀⁻¹ * TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t₀ (z - y) *
              |f y| := by rw [h2]; ring
        _ ≤ bound y := by
            dsimp only [bound, n]
            refine (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h3 (by positivity)) (abs_nonneg (f y))).trans_eq ?_
            ring
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds z₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_le hbound_int
    (Filter.Eventually.of_forall fun y z _ ↦ hasFDerivAt_fracPoissonKernel_mul ht₀ f z y)
  have hF'_int : Integrable (spatialDerivIntegrand s t₀ f z₀) volume :=
    hbound_int.mono' hF'_meas (h_le.mono fun y hy ↦ hy z₀ (mem_ball_self zero_lt_one))
  have hK_int := integrable_extKernelAux_mul hs0 hf z₀ ht₀
  rw [funext fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension_def (s / 2) f z t₀, hdiff.fderiv]
  calc ‖∫ y : E, spatialDerivIntegrand s t₀ f z₀ y‖
      ≤ ∫ y : E, ‖spatialDerivIntegrand s t₀ f z₀ y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : E, (n + 1) *
          TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
            extKernelAux (Module.finrank ℝ E) s (z₀ - y) t₀ * |f y| := by
        refine integral_mono hF'_int.norm ?_
          (fun y ↦ norm_spatialDerivIntegrand_le hs0 hs1 ht₀ f z₀ y)
        simpa [mul_assoc] using hK_int.const_mul
          ((n + 1) * TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2))
    _ = (n + 1) * TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
          ∫ y : E, extKernelAux (Module.finrank ℝ E) s (z₀ - y) t₀ * |f y| := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)

private def verticalDerivIntegrand (s t : ℝ) (f : E → ℝ) (z y : E) : ℝ :=
  TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
    (s - ((Module.finrank ℝ E : ℝ) + s) * t ^ 2 / (‖z - y‖ ^ 2 + t ^ 2)) *
    extKernelAux (Module.finrank ℝ E) s (z - y) t * f y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasDerivAt_fracPoissonKernel_mul {s t : ℝ} (ht : 0 < t) (f : E → ℝ)
    (z y : E) :
    HasDerivAt (fun τ : ℝ ↦ TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) τ (z - y) * f y)
      (verticalDerivIntegrand s t f z y) t := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set c : ℝ := TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2)
  have hq_pos : 0 < ‖z - y‖ ^ 2 + t ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)
  have ht_pow : HasDerivAt (fun τ : ℝ ↦ τ ^ s) (s * t ^ (s - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hq : HasDerivAt (fun τ : ℝ ↦ ‖z - y‖ ^ 2 + τ ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add (‖z - y‖ ^ 2)
  have hrpow : HasDerivAt (fun τ : ℝ ↦ (‖z - y‖ ^ 2 + τ ^ 2) ^ (-((n + s) / 2)))
      (-((n + s) / 2) * (‖z - y‖ ^ 2 + t ^ 2) ^ (-((n + s) / 2) - 1) * (2 * t)) t :=
    (hq.rpow_const (Or.inl hq_pos.ne')).congr_deriv (by ring)
  have hprod := (ht_pow.mul hrpow).const_mul (c * f y)
  have hrew_fn :
      (fun τ : ℝ ↦ TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) τ (z - y) * f y) =ᶠ[𝓝 t]
        fun τ : ℝ ↦ (c * f y) * (τ ^ s * (‖z - y‖ ^ 2 + τ ^ 2) ^ (-((n + s) / 2))) := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    have hτq_pos : 0 < ‖z - y‖ ^ 2 + τ ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hτ)
    rw [TauCeti.RealFracSobolev.fracPoissonKernel_def, show 2 * (s / 2) = s by ring,
      Real.rpow_neg hτq_pos.le]
    dsimp [c, n]; ring
  refine (hprod.congr_of_eventuallyEq hrew_fn).congr_deriv ?_
  have hexp1 : (‖z - y‖ ^ 2 + t ^ 2) ^ (-((n + s) / 2)) =
      ((‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2))⁻¹ := Real.rpow_neg hq_pos.le ((n + s) / 2)
  have hexp2 : (‖z - y‖ ^ 2 + t ^ 2) ^ (-((n + s) / 2) - 1) =
      ((‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2))⁻¹ * (‖z - y‖ ^ 2 + t ^ 2)⁻¹ := by
    rw [show -((n + s) / 2) - 1 = -((n + s) / 2 + 1) by ring, Real.rpow_neg hq_pos.le,
      Real.rpow_add_one hq_pos.ne', mul_inv]
  have ht_split : t ^ s * t = t ^ (s - 1) * t ^ 2 := by
    have h1 : t ^ s = t ^ (s - 1) * t := by
      rw [← Real.rpow_add_one ht.ne', show s - 1 + 1 = s by ring]
    rw [h1]; ring
  rw [verticalDerivIntegrand, extKernelAux, hexp1, hexp2]
  dsimp [c, n]
  calc c * f y * (s * t ^ (s - 1) * ((‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2))⁻¹ +
          t ^ s * (-((n + s) / 2) * (((‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2))⁻¹ *
            (‖z - y‖ ^ 2 + t ^ 2)⁻¹) * (2 * t)))
      = c * f y * (s * t ^ (s - 1) * ((‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2))⁻¹ -
          (n + s) * (t ^ s * t) * ((‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2))⁻¹ *
            (‖z - y‖ ^ 2 + t ^ 2)⁻¹) := by ring
    _ = c * (s - (n + s) * t ^ 2 / (‖z - y‖ ^ 2 + t ^ 2)) *
          (t ^ (s - 1) / (‖z - y‖ ^ 2 + t ^ 2) ^ ((n + s) / 2)) * f y := by rw [ht_split]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem abs_verticalDerivIntegrand_le {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) (f : E → ℝ) (z y : E) :
    |verticalDerivIntegrand s t f z y| ≤
      ((Module.finrank ℝ E : ℝ) + 2) *
        TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
          extKernelAux (Module.finrank ℝ E) s (z - y) t * |f y| := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set c : ℝ := TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2)
  have hc : 0 < c := TauCeti.RealFracSobolev.fracPoissonConst_pos _ (half_pos hs0)
  have hq_pos : 0 < ‖z - y‖ ^ 2 + t ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht)
  have hfrac_le : t ^ 2 / (‖z - y‖ ^ 2 + t ^ 2) ≤ 1 :=
    (div_le_one hq_pos).mpr (by linarith [sq_nonneg ‖z - y‖])
  have habs_mid : |s - (n + s) * t ^ 2 / (‖z - y‖ ^ 2 + t ^ 2)| ≤ n + 2 := by
    have hprod_le : (n + s) * t ^ 2 / (‖z - y‖ ^ 2 + t ^ 2) ≤ n + s := by
      rw [mul_div_assoc]; exact mul_le_of_le_one_right (by positivity) hfrac_le
    have hprod_nn : 0 ≤ (n + s) * t ^ 2 / (‖z - y‖ ^ 2 + t ^ 2) := by positivity
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  rw [verticalDerivIntegrand, abs_mul, abs_mul, abs_mul, abs_of_pos hc,
    abs_of_nonneg (extKernelAux_nonneg _ ht.le)]
  have hfac_nn : 0 ≤ extKernelAux (Module.finrank ℝ E) s (z - y) t * |f y| :=
    mul_nonneg (extKernelAux_nonneg _ ht.le) (abs_nonneg _)
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs_mid hc.le) hfac_nn]

private theorem abs_deriv_csPoissonExtension_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {f : E → ℝ} (hf : TauCeti.RealFracSobolev.MemWeightedLs (s / 2) f) (z₀ : E)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    |deriv (fun t ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) f z₀ t) t₀| ≤
      ((Module.finrank ℝ E : ℝ) + 2) *
        TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
          ∫ y : E, extKernelAux (Module.finrank ℝ E) s (z₀ - y) t₀ * |f y| := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨M, hM, hdom⟩ := fracPoissonKernel_le_uniform_weighted (half_pos hs0) z₀ ht₀
  have hs_nhds : Ioo (t₀ / 2) (2 * t₀) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  set bound : E → ℝ := fun y ↦
    ((n + 2) * (t₀ / 2)⁻¹ * M) * (|f y| / (1 + ‖y‖ ^ (n + 2 * (s / 2))))
  have hbound_int : Integrable bound volume :=
    hf.abs.integrable_weighted.const_mul ((n + 2) * (t₀ / 2)⁻¹ * M)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable
      (fun y : E ↦ TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t (z₀ - y) * f y) volume := by
    filter_upwards [Ioi_mem_nhds ht₀] with t ht
    exact ((TauCeti.RealFracSobolev.continuous_fracPoissonKernel (s / 2) ht).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hF_int := TauCeti.RealFracSobolev.integrable_fracPoissonKernel_mul (half_pos hs0) ht₀ hf z₀
  have hF'_meas : AEStronglyMeasurable (verticalDerivIntegrand s t₀ f z₀) volume := by
    unfold verticalDerivIntegrand extKernelAux
    refine (Continuous.aestronglyMeasurable ?_).mul hf.aestronglyMeasurable
    refine (continuous_const.mul (continuous_const.sub (continuous_const.div ?_ fun _ ↦ ?_))).mul
      (continuous_const.div ?_ fun _ ↦ ?_)
    · exact ((continuous_const.sub continuous_id).norm.pow 2).add continuous_const
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht₀)).ne'
    · exact (((continuous_const.sub continuous_id).norm.pow 2).add
        continuous_const).rpow_const fun _ ↦
        Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht₀)).ne'
    · exact (Real.rpow_pos_of_pos
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht₀)) _).ne'
  have h_le : ∀ᵐ y ∂volume, ∀ t ∈ Ioo (t₀ / 2) (2 * t₀),
      ‖verticalDerivIntegrand s t f z₀ y‖ ≤ bound y :=
    Filter.Eventually.of_forall fun y t ht ↦ by
      have ht_pos : 0 < t := lt_trans (half_pos ht₀) ht.1
      rw [Real.norm_eq_abs]
      have h1 := abs_verticalDerivIntegrand_le hs0 hs1 ht_pos f z₀ y
      have h2 := extKernelAux_eq_mul_fracPoissonKernel (s := s) (z₀ - y) ht_pos
      have h3 := hdom z₀ (mem_ball_self zero_lt_one) t ht y
      have ht_inv : t⁻¹ ≤ (t₀ / 2)⁻¹ := inv_anti₀ (half_pos ht₀) ht.1.le
      calc |verticalDerivIntegrand s t f z₀ y|
          ≤ (n + 2) * (TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
              extKernelAux (Module.finrank ℝ E) s (z₀ - y) t) * |f y| := by linarith
        _ = (n + 2) * t⁻¹ * TauCeti.RealFracSobolev.fracPoissonKernel (s / 2) t (z₀ - y) *
              |f y| := by rw [h2]; ring
        _ ≤ bound y := by
            dsimp only [bound, n]
            have hmul := mul_le_mul
              (mul_le_mul_of_nonneg_left ht_inv
                (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) + 2))
              h3 (TauCeti.RealFracSobolev.fracPoissonKernel_nonneg (half_pos hs0) ht_pos.le _)
              (by positivity)
            exact (mul_le_mul_of_nonneg_right hmul (abs_nonneg (f y))).trans_eq (by ring)
  obtain ⟨hF'_int, hdiff⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas h_le
      hbound_int (Filter.Eventually.of_forall fun y t ht ↦
        hasDerivAt_fracPoissonKernel_mul (lt_trans (half_pos ht₀) ht.1) f z₀ y)
  have hK_int := integrable_extKernelAux_mul hs0 hf z₀ ht₀
  rw [funext fun t ↦ TauCeti.RealFracSobolev.csPoissonExtension_def (s / 2) f z₀ t,
    hdiff.deriv, ← Real.norm_eq_abs]
  calc ‖∫ y : E, verticalDerivIntegrand s t₀ f z₀ y‖
      ≤ ∫ y : E, ‖verticalDerivIntegrand s t₀ f z₀ y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : E, (n + 2) *
          TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
            extKernelAux (Module.finrank ℝ E) s (z₀ - y) t₀ * |f y| := by
        refine integral_mono hF'_int.norm ?_ (fun y ↦ ?_)
        · simpa [mul_assoc] using hK_int.const_mul
            ((n + 2) * TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2))
        · rw [Real.norm_eq_abs]; exact abs_verticalDerivIntegrand_le hs0 hs1 ht₀ f z₀ y
    _ = (n + 2) * TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) *
          ∫ y : E, extKernelAux (Module.finrank ℝ E) s (z₀ - y) t₀ * |f y| := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)

private theorem csEnergyDensity_le_sq_lintegral_sub {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {g : E → ℝ} (hg : TauCeti.RealFracSobolev.MemWeightedLs (s / 2) g) (z₀ : E)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ENNReal.ofReal (csEnergyDensity s g z₀ t₀) ≤
      ENNReal.ofReal (2 * ((Module.finrank ℝ E : ℝ) + 2) ^ 2 *
          TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) ^ 2) *
        ENNReal.ofReal (t₀ ^ (1 - s)) *
        (∫⁻ y : E,
          ENNReal.ofReal (extKernelAux (Module.finrank ℝ E) s (z₀ - y) t₀ * |g y - g z₀|)) ^ 2 := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set c : ℝ := TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2)
  have hc : 0 < c := TauCeti.RealFracSobolev.fracPoissonConst_pos _ (half_pos hs0)
  set h : E → ℝ := g - fun _ ↦ g z₀
  have hh : TauCeti.RealFracSobolev.MemWeightedLs (s / 2) h :=
    hg.sub (TauCeti.RealFracSobolev.memWeightedLs_const (half_pos hs0) (g z₀))
  have hadd : ∀ z : E, ∀ t : ℝ, 0 < t →
      TauCeti.RealFracSobolev.csPoissonExtension (s / 2) g z t =
        TauCeti.RealFracSobolev.csPoissonExtension (s / 2) h z t + g z₀ := fun z t ht ↦ by
    have hg_eq : g = h + fun _ ↦ g z₀ := by ext y; simp [h]
    conv_lhs => rw [hg_eq]
    rw [TauCeti.RealFracSobolev.csPoissonExtension_add (half_pos hs0) ht hh
      (TauCeti.RealFracSobolev.memWeightedLs_const (half_pos hs0) (g z₀)) z,
      csPoissonExtension_const (half_pos hs0) (g z₀) z ht]
  have hfderiv_eq :
      fderiv ℝ (fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) g z t₀) z₀ =
        fderiv ℝ (fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) h z t₀) z₀ := by
    rw [funext fun z ↦ hadd z t₀ ht₀, fderiv_add_const]
  have hderiv_eq :
      deriv (fun t ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) g z₀ t) t₀ =
        deriv (fun t ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) h z₀ t) t₀ := by
    have hev : (fun t ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) g z₀ t) =ᶠ[𝓝 t₀]
        fun t ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) h z₀ t + g z₀ := by
      filter_upwards [Ioi_mem_nhds ht₀] with t ht using hadd z₀ t ht
    rw [hev.deriv_eq, deriv_add_const]
  set I : ℝ := ∫ y : E, extKernelAux (Module.finrank ℝ E) s (z₀ - y) t₀ * |h y|
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦
    mul_nonneg (extKernelAux_nonneg _ ht₀.le) (abs_nonneg _)
  have h1 : ‖fderiv ℝ (fun z ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) g z t₀) z₀‖ ≤
      (n + 2) * c * I :=
    hfderiv_eq ▸ (norm_fderiv_csPoissonExtension_le hs0 hs1 hh z₀ ht₀).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hc.le) hI_nn)
  have h2 : |deriv (fun t ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) g z₀ t) t₀| ≤
      (n + 2) * c * I := hderiv_eq ▸ abs_deriv_csPoissonExtension_le hs0 hs1 hh z₀ ht₀
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq2 : deriv (fun t ↦ TauCeti.RealFracSobolev.csPoissonExtension (s / 2) g z₀ t) t₀ ^ 2 ≤
      ((n + 2) * c * I) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hed_le : csEnergyDensity s g z₀ t₀ ≤
      (2 * (n + 2) ^ 2 * c ^ 2) * (t₀ ^ (1 - s) * I ^ 2) := by
    rw [csEnergyDensity_def]
    linarith [mul_le_mul_of_nonneg_left (add_le_add hsq1 hsq2) (Real.rpow_nonneg ht₀.le (1 - s))]
  have hI_enn : ENNReal.ofReal I = ∫⁻ y : E,
      ENNReal.ofReal (extKernelAux (Module.finrank ℝ E) s (z₀ - y) t₀ * |g y - g z₀|) :=
    ofReal_integral_eq_lintegral_ofReal (integrable_extKernelAux_mul hs0 hh z₀ ht₀)
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (extKernelAux_nonneg _ ht₀.le) (abs_nonneg _))
  calc ENNReal.ofReal (csEnergyDensity s g z₀ t₀)
      ≤ ENNReal.ofReal ((2 * (n + 2) ^ 2 * c ^ 2) * (t₀ ^ (1 - s) * I ^ 2)) :=
        ENNReal.ofReal_le_ofReal hed_le
    _ = ENNReal.ofReal (2 * (n + 2) ^ 2 * c ^ 2) * ENNReal.ofReal (t₀ ^ (1 - s)) *
          (ENNReal.ofReal I) ^ 2 := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.rpow_nonneg ht₀.le _),
          ENNReal.ofReal_pow hI_nn 2, ← mul_assoc]
    _ = _ := by rw [hI_enn]

end ParametricDiff

/-! ### Private Cauchy--Schwarz factorization and vertical `t`-integration -/

section KernelFactorization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem csEnergyDensity_ofReal_le_lintegral {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {g : E → ℝ} (hg : TauCeti.RealFracSobolev.MemWeightedLs (s / 2) g) (hg_meas : Measurable g)
    (z₀ : E) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ENNReal.ofReal (csEnergyDensity s g z₀ t₀) ≤
      ENNReal.ofReal (2 * ((Module.finrank ℝ E : ℝ) + 2) ^ 2 *
          TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2) ^ 2 *
          (TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 4))⁻¹) *
        ∫⁻ y : E, ENNReal.ofReal (|g y - g z₀| ^ 2) *
          ENNReal.ofReal (t₀ ^ (s / 2 - 1) /
            (‖z₀ - y‖ ^ 2 + t₀ ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2 + 3 * s / 4)) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hs4 : 0 < s / 4 := by linarith
  set c₂ : ℝ := TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 2)
  set c₄ : ℝ := TauCeti.RealFracSobolev.fracPoissonConst (Module.finrank ℝ E) (s / 4)
  have hc₄ : 0 < c₄ := TauCeti.RealFracSobolev.fracPoissonConst_pos _ hs4
  set fA : E → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (t₀ ^ (s / 4) * (‖z₀ - y‖ ^ 2 + t₀ ^ 2) ^ (-((n + s / 2) / 4)))
  set fB : E → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (t₀ ^ (3 * s / 4 - 1) *
      (‖z₀ - y‖ ^ 2 + t₀ ^ 2) ^ (-(n / 4 + 3 * s / 8)) * |g y - g z₀|)
  have hfA_meas : Measurable fA :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((((measurable_const.sub measurable_id).norm.pow_const 2).add measurable_const).pow_const _))
  have hfB_meas : Measurable fB :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul
      ((((measurable_const.sub measurable_id).norm.pow_const 2).add
        measurable_const).pow_const _)).mul
      (continuous_abs.measurable.comp (hg_meas.sub measurable_const)))
  have hfact : ∀ y : E,
      ENNReal.ofReal (extKernelAux (Module.finrank ℝ E) s (z₀ - y) t₀ * |g y - g z₀|) =
        fA y * fB y := fun y ↦ by
    have hq_pos : 0 < ‖z₀ - y‖ ^ 2 + t₀ ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht₀)
    dsimp only [fA, fB]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [extKernelAux, div_eq_mul_inv, ← Real.rpow_neg hq_pos.le]
    have ht_eq : t₀ ^ (s / 4) * t₀ ^ (3 * s / 4 - 1) = t₀ ^ (s - 1) := by
      rw [← Real.rpow_add ht₀]; congr 1; ring
    have hq_eq : (‖z₀ - y‖ ^ 2 + t₀ ^ 2) ^ (-((n + s / 2) / 4)) *
        (‖z₀ - y‖ ^ 2 + t₀ ^ 2) ^ (-(n / 4 + 3 * s / 8)) =
          (‖z₀ - y‖ ^ 2 + t₀ ^ 2) ^ (-((n + s) / 2)) := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    rw [← ht_eq, ← hq_eq]; ring
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume
    (Real.holderConjugate_iff.mpr (by norm_num : 1 < (2 : ℝ) ∧ (2 : ℝ)⁻¹ + 2⁻¹ = 1))
    hfA_meas.aemeasurable hfB_meas.aemeasurable
  have hcs_sq : (∫⁻ y : E, fA y * fB y) ^ 2 ≤
      (∫⁻ y : E, fA y ^ (2 : ℝ)) * (∫⁻ y : E, fB y ^ (2 : ℝ)) := by
    have hpow := pow_le_pow_left' hcs 2
    have hhalf : ∀ u : ℝ≥0∞, (u ^ (1 / 2 : ℝ)) ^ 2 = u := fun u ↦ by
      rw [sq]; conv_lhs => rhs; rw [show (1 / 2 : ℝ) = 1 - 1 / 2 by norm_num]
      exact ENNReal.rpow_mul_rpow_one_sub u (by norm_num) (by norm_num)
    simpa only [Pi.mul_apply, mul_pow, hhalf] using hpow
  have hfA_sq : (∫⁻ y : E, fA y ^ (2 : ℝ)) = ENNReal.ofReal c₄⁻¹ := by
    have hpt : ∀ y : E, fA y ^ (2 : ℝ) =
        ENNReal.ofReal (c₄⁻¹ * TauCeti.RealFracSobolev.fracPoissonKernel (s / 4) t₀ (z₀ - y)) :=
      fun y ↦ by
        dsimp only [fA]
        have hq_pos : 0 < ‖z₀ - y‖ ^ 2 + t₀ ^ 2 :=
          add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht₀)
        have hpos : 0 < t₀ ^ (s / 4) * (‖z₀ - y‖ ^ 2 + t₀ ^ 2) ^ (-((n + s / 2) / 4)) := by
          positivity
        rw [ENNReal.ofReal_rpow_of_pos hpos, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul ht₀.le, ← Real.rpow_mul hq_pos.le,
          show s / 4 * 2 = 2 * (s / 4) by ring,
          show -((n + s / 2) / 4) * 2 = -((n + 2 * (s / 4)) / 2) by ring,
          Real.rpow_neg hq_pos.le, TauCeti.RealFracSobolev.fracPoissonKernel_def]
        dsimp [c₄, n] at hc₄ ⊢; congr 1; field_simp [hc₄.ne']
    simp_rw [hpt]
    have hint : Integrable
        (fun y : E ↦ c₄⁻¹ * TauCeti.RealFracSobolev.fracPoissonKernel (s / 4) t₀ (z₀ - y))
        volume :=
      ((TauCeti.RealFracSobolev.integrable_fracPoissonKernel (E := E) hs4 ht₀).comp_sub_left
        z₀).const_mul c₄⁻¹
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (inv_nonneg.mpr hc₄.le)
        (TauCeti.RealFracSobolev.fracPoissonKernel_nonneg hs4 ht₀.le _)),
      integral_const_mul,
      integral_sub_left_eq_self (TauCeti.RealFracSobolev.fracPoissonKernel (s / 4) t₀) volume z₀,
      TauCeti.RealFracSobolev.integral_fracPoissonKernel hs4 ht₀, mul_one]
  have hfB_sq : ∀ y : E, ENNReal.ofReal (t₀ ^ (1 - s)) * fB y ^ (2 : ℝ) =
      ENNReal.ofReal (|g y - g z₀| ^ 2) *
        ENNReal.ofReal (t₀ ^ (s / 2 - 1) / (‖z₀ - y‖ ^ 2 + t₀ ^ 2) ^ (n / 2 + 3 * s / 4)) :=
    fun y ↦ by
      dsimp only [fB]
      have hq_pos : 0 < ‖z₀ - y‖ ^ 2 + t₀ ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht₀)
      have hnn : 0 ≤ t₀ ^ (3 * s / 4 - 1) *
          (‖z₀ - y‖ ^ 2 + t₀ ^ 2) ^ (-(n / 4 + 3 * s / 8)) * |g y - g z₀| := by positivity
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hnn 2,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht₀.le _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (t₀ ^ (3 * s / 4 - 1)) 2, ← Real.rpow_mul ht₀.le,
        ← Real.rpow_natCast ((‖z₀ - y‖ ^ 2 + t₀ ^ 2) ^ (-(n / 4 + 3 * s / 8))) 2,
        ← Real.rpow_mul hq_pos.le,
        show (3 * s / 4 - 1) * (2 : ℕ) = 3 * s / 2 - 2 by push_cast; ring,
        show -(n / 4 + 3 * s / 8) * (2 : ℕ) = -(n / 2 + 3 * s / 4) by push_cast; ring,
        Real.rpow_neg hq_pos.le]
      have ht_comb : t₀ ^ (1 - s) * t₀ ^ (3 * s / 2 - 2) = t₀ ^ (s / 2 - 1) := by
        rw [← Real.rpow_add ht₀]; congr 1; ring
      calc t₀ ^ (1 - s) * (t₀ ^ (3 * s / 2 - 2) *
            ((‖z₀ - y‖ ^ 2 + t₀ ^ 2) ^ (n / 2 + 3 * s / 4))⁻¹ * |g y - g z₀| ^ 2)
          = |g y - g z₀| ^ 2 * ((t₀ ^ (1 - s) * t₀ ^ (3 * s / 2 - 2)) *
              ((‖z₀ - y‖ ^ 2 + t₀ ^ 2) ^ (n / 2 + 3 * s / 4))⁻¹) := by ring
        _ = |g y - g z₀| ^ 2 *
              (t₀ ^ (s / 2 - 1) / (‖z₀ - y‖ ^ 2 + t₀ ^ 2) ^ (n / 2 + 3 * s / 4)) := by
            rw [ht_comb]; ring
  have step1 := csEnergyDensity_le_sq_lintegral_sub hs0 hs1 hg z₀ ht₀
  simp_rw [hfact] at step1
  refine step1.trans ?_
  calc ENNReal.ofReal (2 * (n + 2) ^ 2 * c₂ ^ 2) * ENNReal.ofReal (t₀ ^ (1 - s)) *
          (∫⁻ y : E, fA y * fB y) ^ 2
      ≤ ENNReal.ofReal (2 * (n + 2) ^ 2 * c₂ ^ 2) * ENNReal.ofReal (t₀ ^ (1 - s)) *
          ((∫⁻ y : E, fA y ^ (2 : ℝ)) * (∫⁻ y : E, fB y ^ (2 : ℝ))) :=
        mul_le_mul_right hcs_sq _
    _ = ENNReal.ofReal (2 * (n + 2) ^ 2 * c₂ ^ 2 * c₄⁻¹) *
          (ENNReal.ofReal (t₀ ^ (1 - s)) * ∫⁻ y : E, fB y ^ (2 : ℝ)) := by
        rw [hfA_sq, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (n + 2) ^ 2 * c₂ ^ 2)]
        ring
    _ = ENNReal.ofReal (2 * (n + 2) ^ 2 * c₂ ^ 2 * c₄⁻¹) *
          ∫⁻ y : E, ENNReal.ofReal (|g y - g z₀| ^ 2) *
            ENNReal.ofReal (t₀ ^ (s / 2 - 1) /
              (‖z₀ - y‖ ^ 2 + t₀ ^ 2) ^ (n / 2 + 3 * s / 4)) := by
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr hfB_sq

private theorem setLIntegral_Ioi_kernel_le {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 < s)
    {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (s / 2 - 1) / (r ^ 2 + t ^ 2) ^ ((n : ℝ) / 2 + 3 * s / 4))) ≤
      ENNReal.ofReal (3 * s⁻¹) * (ENNReal.ofReal r)⁻¹ ^ ((n : ℝ) + s) := by
  set α : ℝ := (n : ℝ) / 2 + 3 * s / 4
  have hα : 0 < α := by dsimp [α]; positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [(Ioc_union_Ioi_eq_Ioi hr.le).symm,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have h_lo : (∫⁻ t in Ioc 0 r, ENNReal.ofReal (t ^ (s / 2 - 1) / (r ^ 2 + t ^ 2) ^ α)) ≤
      ENNReal.ofReal (2 * s⁻¹ * r ^ (-((n : ℝ) + s))) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hpt : ∀ t ∈ Ioo (0 : ℝ) r,
        ENNReal.ofReal (t ^ (s / 2 - 1) / (r ^ 2 + t ^ 2) ^ α) ≤
          ENNReal.ofReal (r ^ (-((n : ℝ) + 3 * s / 2)) * t ^ (s / 2 - 1)) := fun t ht ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hden : r ^ ((n : ℝ) + 3 * s / 2) ≤ (r ^ 2 + t ^ 2) ^ α := by
        have hpow : (r ^ 2) ^ α = r ^ ((n : ℝ) + 3 * s / 2) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
          congr 1; dsimp [α]; ring
        rw [← hpow]
        exact Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg t]) hα.le
      calc t ^ (s / 2 - 1) / (r ^ 2 + t ^ 2) ^ α
          ≤ t ^ (s / 2 - 1) / r ^ ((n : ℝ) + 3 * s / 2) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg ht.1.le _) (Real.rpow_pos_of_pos hr _) hden
        _ = r ^ (-((n : ℝ) + 3 * s / 2)) * t ^ (s / 2 - 1) := by
            rw [Real.rpow_neg hr.le, div_eq_mul_inv, mul_comm]
    have hint_Ioo : IntegrableOn (fun t : ℝ ↦ r ^ (-((n : ℝ) + 3 * s / 2)) * t ^ (s / 2 - 1))
        (Ioo 0 r) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hr).mpr (by linarith)).const_mul _
    refine (setLIntegral_mono' measurableSet_Ioo hpt).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun t ht ↦
        mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg ht.1.le _)))]
    congr 1
    rw [integral_const_mul, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      ← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl (by linarith : -1 < s / 2 - 1)),
      show s / 2 - 1 + 1 = s / 2 by ring, Real.zero_rpow (by linarith : s / 2 ≠ 0), sub_zero]
    have hr_comb : r ^ (-((n : ℝ) + 3 * s / 2)) * r ^ (s / 2) = r ^ (-((n : ℝ) + s)) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    calc r ^ (-((n : ℝ) + 3 * s / 2)) * (r ^ (s / 2) / (s / 2))
        = 2 * s⁻¹ * (r ^ (-((n : ℝ) + 3 * s / 2)) * r ^ (s / 2)) := by field_simp [hs0.ne']
      _ = 2 * s⁻¹ * r ^ (-((n : ℝ) + s)) := by rw [hr_comb]
  have h_hi : (∫⁻ t in Ioi r, ENNReal.ofReal (t ^ (s / 2 - 1) / (r ^ 2 + t ^ 2) ^ α)) ≤
      ENNReal.ofReal (s⁻¹ * r ^ (-((n : ℝ) + s))) := by
    have hpt : ∀ t ∈ Ioi r,
        ENNReal.ofReal (t ^ (s / 2 - 1) / (r ^ 2 + t ^ 2) ^ α) ≤
          ENNReal.ofReal (t ^ (-((n : ℝ) + s + 1))) := fun t ht ↦ by
      have ht_pos : 0 < t := lt_trans hr ht
      refine ENNReal.ofReal_le_ofReal ?_
      have hden : t ^ ((n : ℝ) + 3 * s / 2) ≤ (r ^ 2 + t ^ 2) ^ α := by
        have hpow : (t ^ 2) ^ α = t ^ ((n : ℝ) + 3 * s / 2) := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]
          congr 1; dsimp [α]; ring
        rw [← hpow]
        exact Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg r]) hα.le
      calc t ^ (s / 2 - 1) / (r ^ 2 + t ^ 2) ^ α
          ≤ t ^ (s / 2 - 1) / t ^ ((n : ℝ) + 3 * s / 2) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg ht_pos.le _)
              (Real.rpow_pos_of_pos ht_pos _) hden
        _ = t ^ (-((n : ℝ) + s + 1)) := by rw [← Real.rpow_sub ht_pos]; congr 1; ring
    have hexp_lt : -((n : ℝ) + s + 1) < -1 := by linarith
    refine (setLIntegral_mono' measurableSet_Ioi hpt).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hexp_lt hr)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht ↦
        Real.rpow_nonneg (lt_trans hr ht).le _)),
      integral_Ioi_rpow_of_lt hexp_lt hr, show -((n : ℝ) + s + 1) + 1 = -((n : ℝ) + s) by ring]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [neg_div_neg_eq, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hs0 (by linarith)) (Real.rpow_nonneg hr.le _)
  calc (∫⁻ t in Ioc 0 r, ENNReal.ofReal (t ^ (s / 2 - 1) / (r ^ 2 + t ^ 2) ^ α)) +
          (∫⁻ t in Ioi r, ENNReal.ofReal (t ^ (s / 2 - 1) / (r ^ 2 + t ^ 2) ^ α))
      ≤ ENNReal.ofReal (2 * s⁻¹ * r ^ (-((n : ℝ) + s))) +
          ENNReal.ofReal (s⁻¹ * r ^ (-((n : ℝ) + s))) := add_le_add h_lo h_hi
    _ = ENNReal.ofReal (3 * s⁻¹ * r ^ (-((n : ℝ) + s))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ = ENNReal.ofReal (3 * s⁻¹) * (ENNReal.ofReal r)⁻¹ ^ ((n : ℝ) + s) := by
          rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos hr,
            ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hr), Real.inv_rpow hr.le, Real.rpow_neg hr.le]

end KernelFactorization

/-! ### Public extension--trace theorems and shifted-ball sharpness -/

section PublicTheorems

/-- **General Gagliardo extension--trace bound**: in any finite-dimensional real inner product space
`E` of dimension `n ≥ 1`, there exists a constant `C > 0` (independent of `s ∈ (0, 1)`) such that
for every `g ∈ L_{s/2}(E)`, `x ∈ E`, and `R > 0`, the half-ball Caffarelli--Silvestre extension
energy is bounded by `C R^{s - n}` times the localized Gagliardo boundary integral over
`B_R(x) × E`. -/
theorem csExtensionEnergyBall_le_setLIntegral_gagliardo
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 1 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s : ℝ}, 0 < s → s < 1 →
      ∀ {g : E → ℝ}, TauCeti.RealFracSobolev.MemWeightedLs (s / 2) g →
      ∀ (x : E) {R : ℝ}, 0 < R →
        csExtensionEnergyBall s g x R ≤
          ENNReal.ofReal (C * R ^ (s - (Module.finrank ℝ E : ℝ))) *
            ∫⁻ z in ball x R, ∫⁻ y : E,
              ENNReal.ofReal (|g y - g z| ^ 2) *
                (ENNReal.ofReal ‖z - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
  set d : ℕ := Module.finrank ℝ E
  set n : ℝ := (d : ℝ)
  obtain ⟨C₁, C₂, hC₁, hC₂, hP_bounds⟩ := exists_fracPoissonConst_bounds hn
  set K₀ : ℝ := 2 * (n + 2) ^ 2 * (C₁ / 2) ^ 2 * (4 * C₂)
  set C : ℝ := 3 * K₀
  refine ⟨C, by positivity, fun {s} hs0 hs1 {g} hg x {R} hR ↦ ?_⟩
  set g₀ : E → ℝ := hg.aestronglyMeasurable.aemeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.aemeasurable.measurable_mk
  have hgg₀ : g =ᵐ[volume] g₀ := hg.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hg₀_ls : TauCeti.RealFracSobolev.MemWeightedLs (s / 2) g₀ := hg.congr_ae hgg₀
  have hcs_eq : csExtensionEnergyBall s g x R = csExtensionEnergyBall s g₀ x R := by
    simp only [csExtensionEnergyBall_def]
    exact congrArg _ (lintegral_congr fun p ↦
      congrArg ENNReal.ofReal (csEnergyDensity_congr_ae hgg₀ p.1 p.2))
  have hrhs_eq :
      (∫⁻ z in ball x R, ∫⁻ y : E,
          ENNReal.ofReal (|g₀ y - g₀ z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s)) =
        ∫⁻ z in ball x R, ∫⁻ y : E,
          ENNReal.ofReal (|g y - g z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s) :=
    lintegral_congr_ae (ae_restrict_of_ae (hgg₀.mono fun _ hz ↦
      lintegral_congr_ae (hgg₀.mono fun _ hy ↦ by dsimp only; rw [hz, hy])))
  rw [hcs_eq, ← hrhs_eq, csExtensionEnergyBall_def]
  have hsub_uhb : upperHalfBall x R ⊆ ball x R ×ˢ Ioi (0 : ℝ) := fun p hp ↦ by
    rw [mem_upperHalfBall] at hp
    refine ⟨?_, hp.2⟩
    rw [mem_ball, dist_eq_norm]
    nlinarith [sq_nonneg p.2, norm_nonneg (p.1 - x)]
  obtain ⟨hc₂_le, _⟩ := hP_bounds (half_pos hs0) (by linarith : s / 2 < 1 / 2)
  obtain ⟨_, hc₄_le⟩ := hP_bounds (by linarith : 0 < s / 4) (by linarith : s / 4 < 1 / 2)
  have hc_prod :
      2 * (n + 2) ^ 2 * TauCeti.RealFracSobolev.fracPoissonConst d (s / 2) ^ 2 *
          (TauCeti.RealFracSobolev.fracPoissonConst d (s / 4))⁻¹ ≤ K₀ * s := by
    have h1 : TauCeti.RealFracSobolev.fracPoissonConst d (s / 2) ^ 2 ≤ (C₁ / 2) ^ 2 * s ^ 2 := by
      have hnn := (TauCeti.RealFracSobolev.fracPoissonConst_pos d (half_pos hs0)).le
      linarith [pow_le_pow_left₀ hnn hc₂_le 2]
    have h2 : (TauCeti.RealFracSobolev.fracPoissonConst d (s / 4))⁻¹ ≤ 4 * C₂ * s⁻¹ :=
      hc₄_le.trans_eq (by rw [inv_div, div_eq_mul_inv]; ring)
    have hmul := mul_le_mul h1 h2
      (inv_nonneg.mpr (TauCeti.RealFracSobolev.fracPoissonConst_pos d (by linarith)).le)
      (by positivity)
    have hs_sq : s ^ 2 * s⁻¹ = s := by field_simp [hs0.ne']
    calc 2 * (n + 2) ^ 2 * TauCeti.RealFracSobolev.fracPoissonConst d (s / 2) ^ 2 *
            (TauCeti.RealFracSobolev.fracPoissonConst d (s / 4))⁻¹
        = 2 * (n + 2) ^ 2 * (TauCeti.RealFracSobolev.fracPoissonConst d (s / 2) ^ 2 *
            (TauCeti.RealFracSobolev.fracPoissonConst d (s / 4))⁻¹) := by ring
      _ ≤ 2 * (n + 2) ^ 2 * (((C₁ / 2) ^ 2 * s ^ 2) * (4 * C₂ * s⁻¹)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = K₀ * (s ^ 2 * s⁻¹) := by dsimp [K₀]; ring
      _ = K₀ * s := by rw [hs_sq]
  have hz_bound : ∀ z : E,
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (csEnergyDensity s g₀ z t)) ≤
        ENNReal.ofReal C * ∫⁻ y : E,
          ENNReal.ofReal (|g₀ y - g₀ z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s) := fun z ↦ by
    have ht_pt : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (csEnergyDensity s g₀ z t) ≤
          ENNReal.ofReal (K₀ * s) * ∫⁻ y : E,
            ENNReal.ofReal (|g₀ y - g₀ z| ^ 2) *
              ENNReal.ofReal (t ^ (s / 2 - 1) / (‖z - y‖ ^ 2 + t ^ 2) ^ (n / 2 + 3 * s / 4)) :=
      fun t ht ↦ (csEnergyDensity_ofReal_le_lintegral hs0 hs1 hg₀_ls hg₀_meas z ht).trans
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc_prod) _)
    have hmeas_ty : Measurable (Function.uncurry fun (t : ℝ) (y : E) ↦
        ENNReal.ofReal (|g₀ y - g₀ z| ^ 2) *
          ENNReal.ofReal (t ^ (s / 2 - 1) / (‖z - y‖ ^ 2 + t ^ 2) ^ (n / 2 + 3 * s / 4))) :=
      (ENNReal.measurable_ofReal.comp
        ((continuous_abs.measurable.comp
          ((hg₀_meas.comp measurable_snd).sub measurable_const)).pow_const 2)).mul
        (ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const _).div
          ((((measurable_const.sub measurable_snd).norm.pow_const 2).add
            (measurable_fst.pow_const 2)).pow_const _)))
    have hy_pt : ∀ y : E,
        (∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (|g₀ y - g₀ z| ^ 2) *
              ENNReal.ofReal (t ^ (s / 2 - 1) / (‖z - y‖ ^ 2 + t ^ 2) ^ (n / 2 + 3 * s / 4))) ≤
          ENNReal.ofReal (3 * s⁻¹) *
            (ENNReal.ofReal (|g₀ y - g₀ z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s)) :=
      fun y ↦ by
        by_cases hyz : y = z
        · subst hyz; simp
        · have hw_pos : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyz))
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine (mul_le_mul_right (setLIntegral_Ioi_kernel_le hn hs0 hw_pos) _).trans_eq ?_
          ring
    calc (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (csEnergyDensity s g₀ z t))
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (K₀ * s) * ∫⁻ y : E,
            ENNReal.ofReal (|g₀ y - g₀ z| ^ 2) *
              ENNReal.ofReal (t ^ (s / 2 - 1) / (‖z - y‖ ^ 2 + t ^ 2) ^ (n / 2 + 3 * s / 4)) :=
          setLIntegral_mono' measurableSet_Ioi ht_pt
      _ = ENNReal.ofReal (K₀ * s) * ∫⁻ y : E, ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (|g₀ y - g₀ z| ^ 2) *
              ENNReal.ofReal (t ^ (s / 2 - 1) / (‖z - y‖ ^ 2 + t ^ 2) ^ (n / 2 + 3 * s / 4)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_lintegral_swap hmeas_ty.aemeasurable]
      _ ≤ ENNReal.ofReal (K₀ * s) * ∫⁻ y : E, ENNReal.ofReal (3 * s⁻¹) *
            (ENNReal.ofReal (|g₀ y - g₀ z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s)) :=
          mul_le_mul_right (lintegral_mono hy_pt) _
      _ = ENNReal.ofReal C * ∫⁻ y : E,
            ENNReal.ofReal (|g₀ y - g₀ z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; dsimp [C]; field_simp [hs0.ne']
  have huhb_le :
      (∫⁻ p in upperHalfBall x R, ENNReal.ofReal (csEnergyDensity s g₀ p.1 p.2)
          ∂(volume.prod volume)) ≤
        ENNReal.ofReal C * ∫⁻ z in ball x R, ∫⁻ y : E,
          ENNReal.ofReal (|g₀ y - g₀ z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s) := by
    refine (lintegral_mono_set hsub_uhb).trans ?_
    rw [← Measure.prod_restrict]
    exact (lintegral_prod_le _).trans
      ((lintegral_mono hz_bound).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))
  calc (ENNReal.ofReal R) ^ (s - n) *
          ∫⁻ p in upperHalfBall x R, ENNReal.ofReal (csEnergyDensity s g₀ p.1 p.2)
            ∂(volume.prod volume)
      ≤ (ENNReal.ofReal R) ^ (s - n) *
          (ENNReal.ofReal C * ∫⁻ z in ball x R, ∫⁻ y : E,
            ENNReal.ofReal (|g₀ y - g₀ z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s)) :=
        mul_le_mul_right huhb_le _
    _ = ENNReal.ofReal (C * R ^ (s - n)) * ∫⁻ z in ball x R, ∫⁻ y : E,
          ENNReal.ofReal (|g₀ y - g₀ z| ^ 2) * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s) := by
        rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos hR,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), mul_comm (R ^ (s - n)) C]

/-- **Sharp `s`-uniform set extension--trace bound**: in dimension `1 ≤ Module.finrank ℝ E`, there
exists `C > 0` (independent of `s ∈ (0, 1)`) such that for every Lebesgue null-measurable set
`E₀ ⊆ E`, every center `x ∈ E`, and every radius `R > 0`,
`Φ_{E₀, x}(R) ≤ C R^{s - n} Per_s(E₀, B_R(x))`. -/
theorem csPhi_le_fractionalPerimeter_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 1 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s : ℝ}, 0 < s → s < 1 →
      ∀ {E₀ : Set E}, NullMeasurableSet E₀ volume →
      ∀ (x : E) {R : ℝ}, 0 < R →
        csPhi s E₀ x R ≤
          ENNReal.ofReal (C * R ^ (s - (Module.finrank ℝ E : ℝ))) *
            fractionalPerimeter s E₀ (ball x R) := by
  classical
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := csExtensionEnergyBall_le_setLIntegral_gagliardo hn
  refine ⟨8 * C₀, by positivity, fun {s} hs0 hs1 {E₀} hE₀ x {R} hR ↦ ?_⟩
  obtain ⟨A, hAm, hAae⟩ := hE₀
  rw [csPhi_congr_ae hAae x R, fractionalPerimeter_congr_ae s hAae Filter.EventuallyEqSet.rfl,
    csPhi_def]
  have hgA : TauCeti.RealFracSobolev.MemWeightedLs (s / 2) (signedIndicator A) :=
    memWeightedLs_signedIndicator hs0 hAm.nullMeasurableSet
  set u : E → ℝ := fun z ↦ if z ∈ A then (1 : ℝ) else -1
  have hu_meas : Measurable u := measurable_const.ite hAm measurable_const
  set G : E → E → ℝ≥0∞ := fun z y ↦
    (ENNReal.ofReal |u z - u y|) ^ 2 * (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s)
  have hG_meas : Measurable (Function.uncurry G) :=
    ((ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp
        ((hu_meas.comp measurable_fst).sub (hu_meas.comp measurable_snd)))).pow_const 2).mul
      (((ENNReal.measurable_ofReal.comp (measurable_fst.sub measurable_snd).norm).inv).pow_const _)
  have hpt_eq : ∀ z y : E,
      ENNReal.ofReal (|signedIndicator A y - signedIndicator A z| ^ 2) *
          (ENNReal.ofReal ‖z - y‖)⁻¹ ^ (n + s) = G z y := fun z y ↦ by
    dsimp only [G, u]; rw [ENNReal.ofReal_pow (abs_nonneg _) 2]; congr 2
    by_cases hz : z ∈ A <;> by_cases hy : y ∈ A <;> simp [hz, hy]
  have hint_le :
      (∫⁻ z in ball x R, ∫⁻ y : E, G z y) ≤ fractionalGagliardoBall s (ball x R) u := by
    have hz_split : ∀ z : E, (∫⁻ y : E, G z y) ≤
        (∫⁻ y in ball x R, G z y) + 2 * ∫⁻ y in (ball x R)ᶜ, G z y := fun z ↦ by
      rw [← lintegral_add_compl _ measurableSet_ball]
      refine add_le_add le_rfl ?_
      simpa only [one_mul] using
        mul_le_mul_left (by norm_num : (1 : ℝ≥0∞) ≤ 2) (∫⁻ y in (ball x R)ᶜ, G z y)
    refine (lintegral_mono hz_split).trans_eq ?_
    rw [lintegral_add_left (hG_meas.lintegral_prod_right :
        Measurable fun z : E ↦ ∫⁻ y in ball x R, G z y),
      lintegral_const_mul 2 (hG_meas.lintegral_prod_right :
        Measurable fun z : E ↦ ∫⁻ y in (ball x R)ᶜ, G z y),
      fractionalGagliardoBall_def]
  calc csExtensionEnergyBall s (signedIndicator A) x R
      ≤ ENNReal.ofReal (C₀ * R ^ (s - n)) * ∫⁻ z in ball x R, ∫⁻ y : E, G z y := by
        dsimp only [n] at hpt_eq ⊢
        simp_rw [← hpt_eq]
        exact hC₀ hs0 hs1 hgA x hR
    _ ≤ ENNReal.ofReal (C₀ * R ^ (s - n)) * fractionalGagliardoBall s (ball x R) u :=
        mul_le_mul_right hint_le _
    _ = ENNReal.ofReal (C₀ * R ^ (s - n)) * (8 * fractionalPerimeter s A (ball x R)) := by
        rw [fractionalGagliardoBall_indicator_sub_compl s hAm.nullMeasurableSet
          measurableSet_ball.nullMeasurableSet]
    _ = ENNReal.ofReal (8 * C₀ * R ^ (s - n)) * fractionalPerimeter s A (ball x R) := by
        rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← mul_assoc,
          ← ENNReal.ofReal_mul (mul_nonneg hC₀_pos.le (Real.rpow_nonneg hR.le _))]
        congr 2; ring

/-- **Caffarelli--Roquejoffre--Savin extension--trace energy estimate on inner product spaces**
(Caffarelli--Roquejoffre--Savin 2010, *Comm. Pure Appl. Math.* 63(9), Proposition 7.1(a)):
in any finite-dimensional real inner product space `E` with `1 ≤ Module.finrank ℝ E`, there exists
`C > 0` depending only on `Module.finrank ℝ E` such that for all `0 < s < 1`, every set `E₀ ⊆ E`
of locally finite perimeter, every `x ∈ ∂*E₀`, and every `R > 0`,
`Φ_{E₀, x}(R) ≤ C s⁻¹ R^{s - n} Per_s(E₀, B_{2R}(x))`. -/
theorem caffarelli_roquejoffre_savin_extension_trace_innerProductSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hn : 1 ≤ Module.finrank ℝ E) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s : ℝ}, 0 < s → s < 1 →
      ∀ {E₀ : Set E}, PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume ⊤ E₀ →
      ∀ {x : E}, x ∈ TauCeti.reducedBoundary volume ⊤ E₀ →
      ∀ {R : ℝ}, 0 < R →
        csPhi s E₀ x R ≤
          ENNReal.ofReal (C * s⁻¹ * R ^ (s - (Module.finrank ℝ E : ℝ))) *
            fractionalPerimeter s E₀ (ball x (2 * R)) := by
  obtain ⟨C, hC_pos, hC⟩ := csPhi_le_fractionalPerimeter_ball hn
  refine ⟨C, hC_pos, fun {s} hs0 hs1 {E₀} hper {x} _ {R} hR ↦ ?_⟩
  have hE₀ : NullMeasurableSet E₀ volume := by simpa using hper.nullMeasurableSet_restrict
  have hcoef : ENNReal.ofReal (C * R ^ (s - (Module.finrank ℝ E : ℝ))) ≤
      ENNReal.ofReal (C * s⁻¹ * R ^ (s - (Module.finrank ℝ E : ℝ))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hs_inv : 1 ≤ s⁻¹ := (one_le_inv₀ hs0).mpr hs1.le
    linarith [mul_le_mul_of_nonneg_right hs_inv
      (mul_nonneg hC_pos.le (Real.rpow_nonneg hR.le (s - (Module.finrank ℝ E : ℝ))))]
  exact (hC hs0 hs1 hE₀ x hR).trans (mul_le_mul' hcoef
    (fractionalPerimeter_mono_domain s E₀ hE₀ measurableSet_ball.nullMeasurableSet
      (ball_subset_ball (by linarith))))

/-- **Caffarelli--Roquejoffre--Savin extension--trace energy estimate**
(Caffarelli--Roquejoffre--Savin 2010, *Comm. Pure Appl. Math.* 63(9), Proposition 7.1(a)):
for every dimension `n ≥ 1`, there exists `C > 0` (depending only on `n`) such that for all
`0 < s < 1`, every set `E₀ ⊆ ℝⁿ` of locally finite perimeter, every `x ∈ ∂*E₀`, and every `R > 0`,
`Φ_{E₀, x}(R) ≤ C s⁻¹ R^{s - n} Per_s(E₀, B_{2R}(x))`. -/
theorem caffarelli_roquejoffre_savin_extension_trace {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {s : ℝ}, 0 < s → s < 1 →
      ∀ {E₀ : Set (EuclideanSpace ℝ (Fin n))},
        PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn volume ⊤ E₀ →
        ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ TauCeti.reducedBoundary volume ⊤ E₀ →
        ∀ {R : ℝ}, 0 < R →
          csPhi s E₀ x R ≤
            ENNReal.ofReal (C * s⁻¹ * R ^ (s - (n : ℝ))) *
              fractionalPerimeter s E₀ (ball x (2 * R)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  simpa only [hfin] using
    caffarelli_roquejoffre_savin_extension_trace_innerProductSpace
      (E := EuclideanSpace ℝ (Fin n)) (hfin.symm ▸ hn)

/-- **Sharpness of centering `B_{2R}(x)` at `x` in `caffarelli_roquejoffre_savin_extension_trace`**:
for `s > 0`, as `‖v‖ → +∞` in `E`, the `s`-perimeter of the translated unit ball `ball v 1` inside
the origin-centered ball `ball 0 2` tends to `0`, while `x₀ + v ∈ ∂*(ball v 1)`
(`1 ≤ Module.finrank ℝ E`, `‖x₀‖ = 1`) preserves `Φ_{ball v 1, x₀ + v}(1) = Φ_{ball 0 1, x₀}(1)`
for all `v : E`. -/
theorem tendsto_fractionalPerimeter_shifted_ball_ball_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (h1 : 1 ≤ Module.finrank ℝ E)
    {s : ℝ} (hs0 : 0 < s) {x₀ : E} (hx₀ : ‖x₀‖ = 1) :
    (∀ v : E, x₀ + v ∈ TauCeti.reducedBoundary volume ⊤ (ball v 1) ∧
      csPhi s (ball v 1) (x₀ + v) 1 = csPhi s (ball (0 : E) 1) x₀ 1) ∧
      Tendsto (fun v : E ↦ fractionalPerimeter s (ball v 1) (ball (0 : E) 2))
        (Filter.comap norm atTop) (𝓝 0) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hns_pos : 0 < n + s := by positivity
  refine ⟨fun v ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [TauCeti.reducedBoundary_ball h1 v one_pos, mem_sphere, dist_eq_norm, add_sub_cancel_right]
    exact hx₀
  · have hpre : (· + (-v)) ⁻¹' ball (0 : E) 1 = ball v 1 := by
      ext y; simp [dist_eq_norm, sub_eq_add_neg]
    rw [← hpre, csPhi_preimage_addRight, add_assoc, add_neg_cancel, add_zero]
  · have hbound : ∀ v : E, 4 ≤ ‖v‖ →
        fractionalPerimeter s (ball v 1) (ball (0 : E) 2) ≤
          ENNReal.ofReal ((‖v‖ - 3) ^ (-(n + s))) *
            (volume (ball (0 : E) 1) * volume (ball (0 : E) 2)) := fun v hv ↦ by
      have hv3_pos : 0 < ‖v‖ - 3 := by linarith
      have hdisj : ball v 1 ∩ ball (0 : E) 2 = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_ball, dist_eq_norm, sub_zero, mem_empty_iff_false, iff_false,
          not_and]
        intro hy1 hy2
        have htri := norm_add_le (v - y) y
        rw [sub_add_cancel, norm_sub_rev] at htri; linarith
      rw [fractionalPerimeter_def, hdisj, nonlocalInteraction_empty_left, zero_add]
      refine (nonlocalInteraction_mono Set.sdiff_subset inter_subset_right).trans ?_
      rw [nonlocalInteraction_def]
      have hpt : ∀ y ∈ ball (0 : E) 2, ∀ x ∈ ball v 1,
          (ENNReal.ofReal ‖x - y‖)⁻¹ ^ (n + s) ≤ ENNReal.ofReal ((‖v‖ - 3) ^ (-(n + s))) := by
        intro y hy x hx
        have hx1 : ‖x - v‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
        have hy2 : ‖y‖ < 2 := by simpa [mem_ball_zero_iff] using hy
        have hxy : ‖v‖ - 3 ≤ ‖x - y‖ := by
          have h1 := norm_add_le ((v - x) + (x - y)) y
          have h2 := norm_add_le (v - x) (x - y)
          rw [sub_add_sub_cancel, sub_add_cancel] at h1
          rw [sub_add_sub_cancel, norm_sub_rev v x] at h2; linarith
        have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le hv3_pos hxy
        rw [← ENNReal.ofReal_inv_of_pos hxy_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hxy_pos),
          Real.inv_rpow hxy_pos.le, Real.rpow_neg hv3_pos.le]
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ (Real.rpow_pos_of_pos hv3_pos _)
          (Real.rpow_le_rpow hv3_pos.le hxy hns_pos.le))
      have hvol : volume (ball v 1) = volume (ball (0 : E) 1) := by
        have hpre : (· + (-v)) ⁻¹' ball (0 : E) 1 = ball v 1 := by
          ext z; simp [dist_eq_norm, sub_eq_add_neg]
        rw [← hpre, (measurePreserving_add_right volume (-v)).measure_preimage
          measurableSet_ball.nullMeasurableSet]
      calc (∫⁻ y in ball (0 : E) 2, ∫⁻ x in ball v 1, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ (n + s))
          ≤ ∫⁻ _ in ball (0 : E) 2, ∫⁻ _ in ball v 1,
              ENNReal.ofReal ((‖v‖ - 3) ^ (-(n + s))) :=
            setLIntegral_mono' measurableSet_ball fun y hy ↦
              setLIntegral_mono' measurableSet_ball fun x hx ↦ hpt y hy x hx
        _ = ENNReal.ofReal ((‖v‖ - 3) ^ (-(n + s))) *
              (volume (ball (0 : E) 1) * volume (ball (0 : E) 2)) := by simp [mul_assoc, hvol]
    set M : ℝ≥0∞ := volume (ball (0 : E) 1) * volume (ball (0 : E) 2)
    have hM_fin : M ≠ ⊤ := ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne
    have htend_real : Tendsto (fun r : ℝ ↦ (r - 3) ^ (-(n + s))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hns_pos).comp (tendsto_atTop_add_const_right atTop (-3) tendsto_id)
    have htend_enn :
        Tendsto (fun v : E ↦ ENNReal.ofReal ((‖v‖ - 3) ^ (-(n + s))) * M)
          (Filter.comap norm atTop) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal ((r - 3) ^ (-(n + s))) * M) atTop (𝓝 0) := by
        simpa [ENNReal.ofReal_zero, zero_mul] using
          ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal htend_real) (Or.inr hM_fin)
      exact h0.comp tendsto_comap
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_enn
      (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Filter.preimage_mem_comap (Ici_mem_atTop (4 : ℝ))] with v hv using hbound v hv

end PublicTheorems

end MeasureTheory

end
