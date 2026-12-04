module

public import PaperLib.Analysis.Approximation.PronyMethod.Hankel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Szegő Weights and Hankel Moment Matrices on Compact Intervals

This module develops Szegő's logarithmic integrability condition on compact intervals
`[α, β]` for nonnegative integrable weights `h : ℝ → ℝ`, cosine change-of-variables formulas
between `(0, π)` and `(α, β)` via `MeasureTheory.kOfTheta`, and basic algebraic and positivity
properties of real and complex Hankel moment matrices (`MeasureTheory.momentHankelMatrixReal`,
`MeasureTheory.momentHankelMatrix`) constructed via `PaperLib.Matrix.hankel` on `[a, b]`.
-/

@[expose] public section

noncomputable section

open scoped Real ENNReal ComplexOrder Matrix

namespace MeasureTheory

/-! ### 1. Cosine Parametrization and Interval Integrability Helpers -/

/-- Affine-cosine parametrization `θ ↦ (α + β) / 2 + ((β - α) / 2) * Real.cos θ` mapping
`(0, π)` diffeomorphically onto `(α, β)`. -/
def kOfTheta (α β θ : ℝ) : ℝ :=
  (α + β) / 2 + (β - α) / 2 * Real.cos θ

/-- Within-set derivative of `MeasureTheory.kOfTheta α β` at `θ`. -/
theorem hasDerivWithinAt_kOfTheta (α β : ℝ) {s : Set ℝ} {θ : ℝ} :
    HasDerivWithinAt (kOfTheta α β) (-((β - α) / 2 * Real.sin θ)) s θ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (α + β) / 2 + (β - α) / 2 * Real.cos x)
      (0 + (β - α) / 2 * -Real.sin θ) θ :=
    (hasDerivAt_const θ ((α + β) / 2)).add ((Real.hasDerivAt_cos θ).const_mul ((β - α) / 2))
  exact (h1.congr_deriv (by ring)).hasDerivWithinAt

/-- Injectivity of `MeasureTheory.kOfTheta α β` on `(0, π)` whenever `α < β`. -/
theorem injOn_kOfTheta {α β : ℝ} (hαβ : α < β) :
    Set.InjOn (kOfTheta α β) (Set.Ioo 0 Real.pi) := by
  intro x hx y hy hxy
  have hδ : (β - α) / 2 ≠ 0 := by linarith
  have hcos : Real.cos x = Real.cos y := mul_left_cancel₀ hδ (by dsimp [kOfTheta] at hxy; linarith)
  exact (Real.strictAntiOn_cos.injOn.mono Set.Ioo_subset_Icc_self) hx hy hcos

/-- Image of `(0, π)` under `MeasureTheory.kOfTheta α β` equals `(α, β)` when `α < β`. -/
theorem image_kOfTheta_Ioo {α β : ℝ} (hαβ : α < β) :
    kOfTheta α β '' Set.Ioo 0 Real.pi = Set.Ioo α β := by
  have hδ : 0 < (β - α) / 2 := by linarith
  ext y
  simp only [Set.mem_image, Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · rintro ⟨θ, ⟨h0, hπ⟩, rfl⟩
    have hc1 : Real.cos θ < 1 := by
      simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨h0.le, hπ.le⟩ h0
    have hc2 : -1 < Real.cos θ := by
      simpa using Real.strictAntiOn_cos ⟨h0.le, hπ.le⟩ (Set.right_mem_Icc.mpr Real.pi_pos.le) hπ
    dsimp [kOfTheta]; constructor <;> nlinarith
  · rintro ⟨hα, hβ⟩
    set t : ℝ := (y - (α + β) / 2) / ((β - α) / 2)
    have ht1 : -1 < t := by rw [lt_div_iff₀ hδ]; linarith
    have ht2 : t < 1 := by rw [div_lt_iff₀ hδ]; linarith
    refine ⟨Real.arccos t, ⟨?_, ?_⟩, ?_⟩
    · refine lt_of_le_of_ne (Real.arccos_nonneg t) fun h0 ↦ ht2.ne ?_
      have := congrArg Real.cos h0.symm
      rwa [Real.cos_arccos ht1.le ht2.le, Real.cos_zero] at this
    · refine lt_of_le_of_ne (Real.arccos_le_pi t) fun hπ ↦ ht1.ne' ?_
      have := congrArg Real.cos hπ
      rwa [Real.cos_arccos ht1.le ht2.le, Real.cos_pi] at this
    · dsimp [kOfTheta]; rw [Real.cos_arccos ht1.le ht2.le]; dsimp [t]; field_simp [hδ.ne']; ring

/-- Chebyshev Jacobian factor `√((β - k) * (k - α)) = ((β - α) / 2) * Real.sin θ` along
`k = MeasureTheory.kOfTheta α β θ` for `θ ∈ (0, π)`. -/
theorem sqrt_sub_mul_kOfTheta {α β θ : ℝ} (hαβ : α < β) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Real.sqrt ((β - kOfTheta α β θ) * (kOfTheta α β θ - α)) = (β - α) / 2 * Real.sin θ := by
  have hpos : 0 ≤ (β - α) / 2 * Real.sin θ :=
    mul_nonneg (by linarith) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le
  have hsq : (β - kOfTheta α β θ) * (kOfTheta α β θ - α) = ((β - α) / 2 * Real.sin θ) ^ 2 := by
    dsimp [kOfTheta]
    have htrig : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    calc
      (β - ((α + β) / 2 + (β - α) / 2 * Real.cos θ)) *
            (((α + β) / 2 + (β - α) / 2 * Real.cos θ) - α)
          = ((β - α) / 2) ^ 2 * (1 - Real.cos θ ^ 2) := by ring
      _ = ((β - α) / 2 * Real.sin θ) ^ 2 := by rw [htrig, mul_pow]
  rw [hsq, Real.sqrt_sq hpos]

/-- Chebyshev-weighted integrability on `(α, β)` is equivalent to unweighted integrability of
`θ ↦ f (MeasureTheory.kOfTheta α β θ)` on `(0, π)`. -/
theorem integrableOn_div_sqrt_iff_comp_kOfTheta {α β : ℝ} (hαβ : α < β) (f : ℝ → ℝ) :
    IntegrableOn (fun k ↦ f k / Real.sqrt ((β - k) * (k - α))) (Set.Ioo α β) volume ↔
      IntegrableOn (fun θ ↦ f (kOfTheta α β θ)) (Set.Ioo 0 Real.pi) volume := by
  rw [← image_kOfTheta_Ioo hαβ,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun _ _ ↦ hasDerivWithinAt_kOfTheta α β) (injOn_kOfTheta hαβ)]
  refine integrableOn_congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioo
  have hpos : 0 < (β - α) / 2 * Real.sin θ :=
    mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  rw [abs_neg, abs_of_pos hpos, smul_eq_mul, sqrt_sub_mul_kOfTheta hαβ hθ,
    mul_div_cancel₀ _ hpos.ne']

/-- Change-of-variables identity `∫ k in (α, β), f k / √((β - k) * (k - α)) =
∫ θ in (0, π), f (MeasureTheory.kOfTheta α β θ)`. -/
theorem integral_Ioo_div_sqrt_eq_integral_kOfTheta {α β : ℝ} (hαβ : α < β) (f : ℝ → ℝ) :
    ∫ k in Set.Ioo α β, f k / Real.sqrt ((β - k) * (k - α)) =
      ∫ θ in Set.Ioo 0 Real.pi, f (kOfTheta α β θ) := by
  rw [← image_kOfTheta_Ioo hαβ,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun _ _ ↦ hasDerivWithinAt_kOfTheta α β) (injOn_kOfTheta hαβ)]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hpos : 0 < (β - α) / 2 * Real.sin θ :=
    mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  rw [abs_neg, abs_of_pos hpos, smul_eq_mul, sqrt_sub_mul_kOfTheta hαβ hθ,
    mul_div_cancel₀ _ hpos.ne']

/-- Change-of-variables identity `∫ k in (α, β), f k =
∫ θ in (0, π), ((β - α) / 2) * Real.sin θ * f (MeasureTheory.kOfTheta α β θ)`. -/
theorem integral_Ioo_eq_integral_kOfTheta {α β : ℝ} (hαβ : α < β) (f : ℝ → ℝ) :
    ∫ k in Set.Ioo α β, f k =
      ∫ θ in Set.Ioo 0 Real.pi, (β - α) / 2 * Real.sin θ * f (kOfTheta α β θ) := by
  rw [← image_kOfTheta_Ioo hαβ,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun _ _ ↦ hasDerivWithinAt_kOfTheta α β) (injOn_kOfTheta hαβ)]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hpos : 0 < (β - α) / 2 * Real.sin θ :=
    mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  rw [abs_neg, abs_of_pos hpos, smul_eq_mul]

/-- Pulling back an almost-everywhere property on `(α, β)` along `MeasureTheory.kOfTheta α β` to
an almost-everywhere property on `(0, π)`. -/
theorem ae_comp_kOfTheta_of_ae_Ioo {α β : ℝ} (hαβ : α < β) {P : ℝ → Prop}
    (hP : ∀ᵐ k ∂volume.restrict (Set.Ioo α β), P k) :
    ∀ᵐ θ ∂volume.restrict (Set.Ioo 0 Real.pi), P (kOfTheta α β θ) := by
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hP
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hP
  have h0 : ∫⁻ k in Set.Ioo α β, N.indicator 1 k = 0 := by
    rw [lintegral_indicator hN_meas]
    simp [Measure.restrict_apply hN_meas, measure_mono_null Set.inter_subset_left hN_zero]
  rw [← image_kOfTheta_Ioo hαβ,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun _ _ ↦ hasDerivWithinAt_kOfTheta α β) (injOn_kOfTheta hαβ)] at h0
  have hmeas : AEMeasurable (fun θ ↦
      ENNReal.ofReal |(-((β - α) / 2 * Real.sin θ))| * N.indicator 1 (kOfTheta α β θ))
      (volume.restrict (Set.Ioo 0 Real.pi)) :=
    ((Measurable.ennreal_ofReal (continuous_const.mul Real.continuous_sin).neg.abs.measurable).mul
      ((measurable_one.indicator hN_meas).comp
        (continuous_const.add (continuous_const.mul Real.continuous_cos)).measurable)).aemeasurable
  have hae := (lintegral_eq_zero_iff' hmeas).mp h0
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with θ hθ hmem
  change ENNReal.ofReal |(-((β - α) / 2 * Real.sin θ))| * N.indicator 1 (kOfTheta α β θ) = 0 at hθ
  have hpos : 0 < (β - α) / 2 * Real.sin θ :=
    mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2)
  rw [abs_neg, abs_of_pos hpos, mul_eq_zero] at hθ
  rcases hθ with hδ0 | hind
  · exact absurd hpos (ENNReal.ofReal_eq_zero.mp hδ0).not_gt
  · by_contra hnot
    have hkN : kOfTheta α β θ ∈ N :=
      hN_sub fun himp ↦ hnot (himp (image_kOfTheta_Ioo hαβ ▸ ⟨θ, hmem, rfl⟩))
    simp [hkN] at hind

/-- Multiplying an integrable weight `h` on `[a, b]` by a continuous function `f` preserves
`MeasureTheory.IntegrableOn` on `[a, b]`. -/
theorem integrableOn_continuous_mul_Icc {a b : ℝ} {f h : ℝ → ℝ} (hf : Continuous f)
    (hh : IntegrableOn h (Set.Icc a b) volume) :
    IntegrableOn (fun k ↦ f k * h k) (Set.Icc a b) volume := by
  rcases isCompact_Icc.bddAbove_image (K := Set.Icc a b) hf.norm.continuousOn with ⟨C, hC⟩
  refine hh.bdd_mul hf.aestronglyMeasurable (c := max C 0) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun k hk ↦ (hC ⟨k, hk, rfl⟩).trans (le_max_left C 0)

/-! ### 2. Szegő Weights on Compact Subintervals -/

/-- A function `h : ℝ → ℝ` is a *Szegő weight* on the compact interval `[α, β]` if `α < β`, `h` is
Lebesgue-integrable and almost everywhere nonnegative on `[α, β]`, `h` is almost everywhere strictly
positive on `(α, β)` (guarding `Real.log 0 = 0`), and `k ↦ Real.log (h k) / √((β - k) * (k - α))`
is integrable on `(α, β)`. -/
def IsSzegoWeightOn (α β : ℝ) (h : ℝ → ℝ) : Prop :=
  α < β ∧
    IntegrableOn h (Set.Icc α β) volume ∧
    (∀ᵐ k ∂volume.restrict (Set.Icc α β), 0 ≤ h k) ∧
    (∀ᵐ k ∂volume.restrict (Set.Ioo α β), 0 < h k) ∧
    IntegrableOn (fun k ↦ Real.log (h k) / Real.sqrt ((β - k) * (k - α))) (Set.Ioo α β) volume

/-- Unfolding characterization of `MeasureTheory.IsSzegoWeightOn`. -/
theorem isSzegoWeightOn_def (α β : ℝ) (h : ℝ → ℝ) :
    IsSzegoWeightOn α β h ↔
      α < β ∧
        IntegrableOn h (Set.Icc α β) volume ∧
        (∀ᵐ k ∂volume.restrict (Set.Icc α β), 0 ≤ h k) ∧
        (∀ᵐ k ∂volume.restrict (Set.Ioo α β), 0 < h k) ∧
        IntegrableOn (fun k ↦ Real.log (h k) / Real.sqrt ((β - k) * (k - α)))
          (Set.Ioo α β) volume :=
  Iff.rfl

/-- Strict endpoint inequality extracted from `MeasureTheory.IsSzegoWeightOn`. -/
theorem IsSzegoWeightOn.lt {α β : ℝ} {h : ℝ → ℝ} (hsz : IsSzegoWeightOn α β h) : α < β := hsz.1

/-- Integrability of `h` on `[α, β]` extracted from `MeasureTheory.IsSzegoWeightOn`. -/
theorem IsSzegoWeightOn.integrableOn {α β : ℝ} {h : ℝ → ℝ} (hsz : IsSzegoWeightOn α β h) :
    IntegrableOn h (Set.Icc α β) volume := hsz.2.1

/-- Almost-everywhere nonnegativity of `h` on `[α, β]` from `MeasureTheory.IsSzegoWeightOn`. -/
theorem IsSzegoWeightOn.ae_nonneg {α β : ℝ} {h : ℝ → ℝ} (hsz : IsSzegoWeightOn α β h) :
    ∀ᵐ k ∂volume.restrict (Set.Icc α β), 0 ≤ h k := hsz.2.2.1

/-- Almost-everywhere strict positivity of `h` on `(α, β)` from `MeasureTheory.IsSzegoWeightOn`. -/
theorem IsSzegoWeightOn.ae_pos {α β : ℝ} {h : ℝ → ℝ} (hsz : IsSzegoWeightOn α β h) :
    ∀ᵐ k ∂volume.restrict (Set.Ioo α β), 0 < h k := hsz.2.2.2.1

/-- Chebyshev-weighted logarithmic integrability extracted from `MeasureTheory.IsSzegoWeightOn`. -/
theorem IsSzegoWeightOn.integrableOn_log_div_sqrt {α β : ℝ} {h : ℝ → ℝ}
    (hsz : IsSzegoWeightOn α β h) :
    IntegrableOn (fun k ↦ Real.log (h k) / Real.sqrt ((β - k) * (k - α))) (Set.Ioo α β) volume :=
  hsz.2.2.2.2

/-- Almost-everywhere invariance of `MeasureTheory.IsSzegoWeightOn` on `Set.Icc α β`. -/
theorem IsSzegoWeightOn.congr_ae {α β : ℝ} {h₁ h₂ : ℝ → ℝ} (hsz : IsSzegoWeightOn α β h₁)
    (hae : h₁ =ᵐ[volume.restrict (Set.Icc α β)] h₂) : IsSzegoWeightOn α β h₂ := by
  have hae_oo : h₁ =ᵐ[volume.restrict (Set.Ioo α β)] h₂ :=
    ae_mono (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl) hae
  refine ⟨hsz.lt, hsz.integrableOn.congr_fun_ae hae, ?_, ?_, ?_⟩
  · filter_upwards [hsz.ae_nonneg, hae] with k hk h12 using h12 ▸ hk
  · filter_upwards [hsz.ae_pos, hae_oo] with k hk h12 using h12 ▸ hk
  · refine hsz.integrableOn_log_div_sqrt.congr_fun_ae ?_
    filter_upwards [hae_oo] with k h12 using by rw [h12]

private lemma integrableOn_inv_fourth_root_Ioo {α β : ℝ} (hαβ : α < β) :
    IntegrableOn (fun k ↦ (Real.sqrt (Real.sqrt ((β - k) * (k - α))))⁻¹ ^ 3)
      (Set.Ioo α β) volume := by
  set μ := (α + β) / 2
  set δ := (β - α) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hαμ : α ≤ μ := by dsimp [μ]; linarith
  have hμβ : μ ≤ β := by dsimp [μ]; linarith
  have hmeas : AEStronglyMeasurable
      (fun k ↦ (Real.sqrt (Real.sqrt ((β - k) * (k - α))))⁻¹ ^ 3)
      (volume.restrict (Set.Ioo α β)) :=
    (((Real.continuous_sqrt.comp (Real.continuous_sqrt.comp
      ((continuous_const.sub continuous_id).mul
        (continuous_id.sub continuous_const)))).measurable).inv.pow_const 3).aestronglyMeasurable
  have hint1 : IntegrableOn (fun k ↦ (k - α) ^ (-3 / 4 : ℝ)) (Set.Ioc α μ) volume := by
    have hi := (intervalIntegral.intervalIntegrable_rpow' (a := α - α) (b := μ - α)
      (by norm_num : (-1 : ℝ) < -3 / 4)).comp_sub_right α
    simp only [sub_self, zero_add, sub_add_cancel] at hi
    rwa [intervalIntegrable_iff, Set.uIoc_of_le hαμ] at hi
  have hint2 : IntegrableOn (fun k ↦ (β - k) ^ (-3 / 4 : ℝ)) (Set.Ioc μ β) volume := by
    have hi := (intervalIntegral.intervalIntegrable_rpow' (a := β - β) (b := β - μ)
      (by norm_num : (-1 : ℝ) < -3 / 4)).symm.comp_sub_left β
    simp only [sub_self, sub_zero, sub_sub_cancel] at hi
    rwa [intervalIntegrable_iff, Set.uIoc_of_le hμβ] at hi
  have hpow4 : ∀ x : ℝ, 0 < x → (Real.sqrt (Real.sqrt x))⁻¹ ^ 3 = x ^ (-3 / 4 : ℝ) := fun x hx ↦ by
    have h1 : Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; norm_num
    rw [h1, ← Real.rpow_neg hx.le, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hsub : Set.Ioo α β ⊆ Set.Ioo α μ ∪ {μ} ∪ Set.Ioo μ β := fun k hk ↦ by
    rcases lt_trichotomy k μ with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨hk.1, hlt⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨hgt, hk.2⟩
  refine IntegrableOn.mono_set ((IntegrableOn.union ?_
    (IntegrableOn.of_measure_zero (by simp))).union ?_) hsub
  · refine ((hint1.mono_set Set.Ioo_subset_Ioc_self).const_mul (δ ^ (-3 / 4 : ℝ))).mono'
      (hmeas.mono_set (by intro k hk; exact ⟨hk.1, hk.2.trans_le hμβ⟩)) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun k hk ↦ ?_
    have hkα : 0 < k - α := sub_pos.mpr hk.1
    have hβk : δ ≤ β - k := by dsimp [δ, μ] at *; linarith [hk.2]
    rw [Real.norm_of_nonneg (by positivity), hpow4 _ (mul_pos (hδ.trans_le hβk) hkα),
      Real.mul_rpow (hδ.trans_le hβk).le hkα.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hδ hβk (by norm_num)) (by positivity)
  · refine ((hint2.mono_set Set.Ioo_subset_Ioc_self).const_mul (δ ^ (-3 / 4 : ℝ))).mono'
      (hmeas.mono_set (by intro k hk; exact ⟨hαμ.trans_lt hk.1, hk.2⟩)) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun k hk ↦ ?_
    have hβk : 0 < β - k := sub_pos.mpr hk.2
    have hkα : δ ≤ k - α := by dsimp [δ, μ] at *; linarith [hk.1]
    rw [Real.norm_of_nonneg (by positivity), hpow4 _ (mul_pos hβk (hδ.trans_le hkα)),
      Real.mul_rpow hβk.le (hδ.trans_le hkα).le, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hδ hkα (by norm_num)) (by positivity)

/-- **One-sided logarithmic divergence criterion for Szegő weights**: when `h ∈ L¹([α, β])`
(`α < β`) is nonnegative almost everywhere on `[α, β]` and strictly positive almost everywhere on
`(α, β)`, full $L^1((\alpha, \beta))$ integrability of `Real.log (h k) / √((β - k) * (k - α))` is
equivalent to finiteness of the lower Lebesgue integral
`∫⁻ k in Set.Ioo α β, ENNReal.ofReal (-Real.log (h k) / √((β - k) * (k - α))) < ⊤`. -/
theorem isSzegoWeightOn_iff_lintegral_neg_log_lt_top {α β : ℝ} {h : ℝ → ℝ} :
    IsSzegoWeightOn α β h ↔
      α < β ∧
        IntegrableOn h (Set.Icc α β) volume ∧
        (∀ᵐ k ∂volume.restrict (Set.Icc α β), 0 ≤ h k) ∧
        (∀ᵐ k ∂volume.restrict (Set.Ioo α β), 0 < h k) ∧
        ∫⁻ k in Set.Ioo α β,
          ENNReal.ofReal (-Real.log (h k) / Real.sqrt ((β - k) * (k - α))) < ⊤ := by
  rw [isSzegoWeightOn_def]
  refine and_congr_right fun hαβ ↦ and_congr_right fun hh_int ↦
    and_congr_right fun _hh_nn ↦ and_congr_right fun hh_pos ↦ ⟨fun hg ↦ ?_, fun hlint ↦ ?_⟩
  · have hgneg : IntegrableOn (fun k ↦ -Real.log (h k) / Real.sqrt ((β - k) * (k - α)))
        (Set.Ioo α β) volume :=
      hg.neg.congr_fun_ae (Filter.Eventually.of_forall fun _ ↦ (neg_div _ _).symm)
    refine lt_of_le_of_lt (lintegral_mono fun k ↦ ?_) hgneg.2
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · set s : ℝ → ℝ := fun k ↦ Real.sqrt ((β - k) * (k - α))
    set g : ℝ → ℝ := fun k ↦ Real.log (h k) / s k
    set M : ℝ → ℝ := fun k ↦ h k + 2 * (Real.sqrt (s k))⁻¹ ^ 3
    have hh_oo : IntegrableOn h (Set.Ioo α β) volume := hh_int.mono_set Set.Ioo_subset_Icc_self
    have hM_int : IntegrableOn M (Set.Ioo α β) volume :=
      hh_oo.add ((integrableOn_inv_fourth_root_Ioo hαβ).const_mul 2)
    have hs_meas : Measurable s :=
      (Real.continuous_sqrt.comp
        ((continuous_const.sub continuous_id).mul (continuous_id.sub continuous_const))).measurable
    refine ⟨((Real.measurable_log.comp_aemeasurable hh_oo.aemeasurable).div
      hs_meas.aemeasurable).aestronglyMeasurable, ?_⟩
    have hbound : ∀ᵐ k ∂volume.restrict (Set.Ioo α β),
        ‖g k‖ₑ ≤ ‖M k‖ₑ + ENNReal.ofReal (-Real.log (h k) / s k) := by
      filter_upwards [hh_pos, ae_restrict_mem measurableSet_Ioo] with k hk_pos hk_mem
      have hs_pos : 0 < s k :=
        Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hk_mem.2) (sub_pos.mpr hk_mem.1))
      set u := (h k) ^ (1 / 3 : ℝ)
      set w := (Real.sqrt (s k))⁻¹
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hk_pos _
      have hw_pos : 0 < w := inv_pos.mpr (Real.sqrt_pos.mpr hs_pos)
      have hu3 : u ^ (3 : ℕ) = h k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
      have hlog : Real.log (h k) ≤ 3 * u := by
        rw [← hu3, Real.log_pow]; have := Real.log_le_sub_one_of_pos hu_pos; push_cast; linarith
      have hyoung : 3 * u * w ^ 2 ≤ u ^ 3 + 2 * w ^ 3 := by
        have hsq : 0 ≤ (u - w) ^ 2 * (u + 2 * w) := mul_nonneg (sq_nonneg _) (by positivity)
        linarith
      have hgM : g k ≤ M k := by
        calc
          g k = Real.log (h k) * w ^ 2 := by
            dsimp [g, w]; rw [div_eq_mul_inv, inv_pow, Real.sq_sqrt hs_pos.le]
          _ ≤ 3 * u * w ^ 2 := mul_le_mul_of_nonneg_right hlog (by positivity)
          _ ≤ u ^ 3 + 2 * w ^ 3 := hyoung
          _ = M k := by rw [hu3]
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal (add_nonneg hk_pos.le (by positivity))]
      rcases le_or_gt 0 (g k) with hg0 | hg0
      · rw [abs_of_nonneg hg0]; exact (ENNReal.ofReal_le_ofReal hgM).trans le_self_add
      · rw [abs_of_neg hg0, neg_div]; exact le_add_self
    refine lt_of_le_of_lt (lintegral_mono_ae hbound) ?_
    rw [lintegral_add_left' hM_int.aestronglyMeasurable.eNorm]
    exact ENNReal.add_lt_top.mpr ⟨hM_int.2, hlint⟩

/-- **Subinterval divergence criterion for Szegő weights**: if `a ≤ α < β ≤ b`, `h ∈ L¹([a, b])` is
almost everywhere nonnegative on `[a, b]`, `0 < h k` almost everywhere on `(α, β)`, and
`∫⁻ k in Set.Ioo α β, ENNReal.ofReal (-Real.log (h k) / √((β - k) * (k - α))) < ⊤`, then
`MeasureTheory.IsSzegoWeightOn α β h`. -/
theorem isSzegoWeightOn_of_lintegral_neg_log_lt_top {a b α β : ℝ} {h : ℝ → ℝ}
    (haα : a ≤ α) (hβb : β ≤ b) (hαβ : α < β)
    (hh_int : IntegrableOn h (Set.Icc a b) volume)
    (hh_nn : ∀ᵐ k ∂volume.restrict (Set.Icc a b), 0 ≤ h k)
    (hh_pos : ∀ᵐ k ∂volume.restrict (Set.Ioo α β), 0 < h k)
    (hlint : ∫⁻ k in Set.Ioo α β,
      ENNReal.ofReal (-Real.log (h k) / Real.sqrt ((β - k) * (k - α))) < ⊤) :
    IsSzegoWeightOn α β h := by
  have hsub : Set.Icc α β ⊆ Set.Icc a b := Set.Icc_subset_Icc haα hβb
  exact isSzegoWeightOn_iff_lintegral_neg_log_lt_top.mpr
    ⟨hαβ, hh_int.mono_set hsub, ae_mono (Measure.restrict_mono hsub le_rfl) hh_nn, hh_pos, hlint⟩

/-- Scaling a Szegő weight by a strictly positive constant `c > 0` preserves
`MeasureTheory.IsSzegoWeightOn`. -/
theorem IsSzegoWeightOn.const_mul {α β c : ℝ} {h : ℝ → ℝ} (hsz : IsSzegoWeightOn α β h)
    (hc : 0 < c) : IsSzegoWeightOn α β (fun k ↦ c * h k) := by
  refine ⟨hsz.lt, hsz.integrableOn.const_mul c, ?_, ?_, ?_⟩
  · filter_upwards [hsz.ae_nonneg] with k hk using mul_nonneg hc.le hk
  · filter_upwards [hsz.ae_pos] with k hk using mul_pos hc hk
  · have hconst : IntegrableOn (fun k ↦ Real.log c / Real.sqrt ((β - k) * (k - α)))
        (Set.Ioo α β) volume :=
      (integrableOn_div_sqrt_iff_comp_kOfTheta hsz.lt (fun _ ↦ Real.log c)).mpr
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    refine (hconst.add hsz.integrableOn_log_div_sqrt).congr_fun_ae ?_
    filter_upwards [hsz.ae_pos] with k hk
    dsimp only [Pi.add_apply]; rw [Real.log_mul hc.ne' hk.ne', add_div]

/-! ### 3. Real and Complex Hankel Moment Matrices -/

/-- The real `(n + 1) × (n + 1)` Hankel moment matrix of a weight `h : ℝ → ℝ` on `[a, b]`, with
`(i, j)`-entry `∫ k in Set.Icc a b, k ^ (i + j) * h k`. -/
def momentHankelMatrixReal (a b : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  PaperLib.Matrix.hankel (n + 1) (n + 1) fun m ↦ ∫ k in Set.Icc a b, k ^ m * h k

/-- Unfolding equation for `MeasureTheory.momentHankelMatrixReal`. -/
theorem momentHankelMatrixReal_def (a b : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    momentHankelMatrixReal a b h n =
      PaperLib.Matrix.hankel (n + 1) (n + 1) fun m ↦ ∫ k in Set.Icc a b, k ^ m * h k := rfl

/-- Entrywise evaluation of `MeasureTheory.momentHankelMatrixReal`. -/
@[simp, grind =]
theorem momentHankelMatrixReal_apply (a b : ℝ) (h : ℝ → ℝ) (n : ℕ) (i j : Fin (n + 1)) :
    momentHankelMatrixReal a b h n i j = ∫ k in Set.Icc a b, k ^ (i.1 + j.1) * h k := rfl

/-- The complex `(n + 1) × (n + 1)` Hankel moment matrix of a real weight `h : ℝ → ℝ` on `[a, b]`,
obtained by embedding `MeasureTheory.momentHankelMatrixReal` into `ℂ`. -/
def momentHankelMatrix (a b : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (momentHankelMatrixReal a b h n).map Complex.ofReal

/-- Unfolding equation for `MeasureTheory.momentHankelMatrix`. -/
theorem momentHankelMatrix_def (a b : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    momentHankelMatrix a b h n = (momentHankelMatrixReal a b h n).map Complex.ofReal := rfl

/-- Entrywise evaluation of `MeasureTheory.momentHankelMatrix`. -/
@[simp, grind =]
theorem momentHankelMatrix_apply (a b : ℝ) (h : ℝ → ℝ) (n : ℕ) (i j : Fin (n + 1)) :
    momentHankelMatrix a b h n i j =
      ((∫ k in Set.Icc a b, k ^ (i.1 + j.1) * h k : ℝ) : ℂ) := rfl

/-- The real Hankel moment matrix is symmetric. -/
theorem isSymm_momentHankelMatrixReal (a b : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    (momentHankelMatrixReal a b h n).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, add_comm]

/-- The real Hankel moment matrix is Hermitian. -/
theorem isHermitian_momentHankelMatrixReal (a b : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    (momentHankelMatrixReal a b h n).IsHermitian := by
  simpa [Matrix.isHermitian_iff_isSymm] using isSymm_momentHankelMatrixReal a b h n

/-- The complex Hankel moment matrix of a real weight is Hermitian. -/
theorem isHermitian_momentHankelMatrix (a b : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    (momentHankelMatrix a b h n).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, add_comm]

/-- Polynomial $L^2(h)$ quadratic-form identity for `MeasureTheory.momentHankelMatrixReal`. -/
theorem dotProduct_momentHankelMatrixReal_mulVec {a b : ℝ} {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Icc a b) volume) (n : ℕ) (ξ : Fin (n + 1) → ℝ) :
    dotProduct ξ (momentHankelMatrixReal a b h n *ᵥ ξ) =
      ∫ k in Set.Icc a b, (∑ j : Fin (n + 1), ξ j * k ^ j.1) ^ 2 * h k := by
  simp only [dotProduct, Matrix.mulVec, momentHankelMatrixReal_apply, Finset.mul_sum]
  have hint : ∀ i j : Fin (n + 1),
      IntegrableOn (fun k ↦ ξ i * (k ^ (i.1 + j.1) * h k) * ξ j) (Set.Icc a b) volume :=
    fun i j ↦ ((integrableOn_continuous_mul_Icc (continuous_pow (i.1 + j.1)) hh).const_mul
      (ξ i)).mul_const (ξ j)
  have hrow : ∀ i : Fin (n + 1),
      (∑ j : Fin (n + 1), ξ i * ((∫ k in Set.Icc a b, k ^ (i.1 + j.1) * h k) * ξ j)) =
        ∫ k in Set.Icc a b, ∑ j : Fin (n + 1), ξ i * (k ^ (i.1 + j.1) * h k) * ξ j := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hint i j]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← integral_mul_const, ← integral_const_mul]; congr 1 with k; ring
  simp_rw [hrow]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine setIntegral_congr_fun measurableSet_Icc fun k _ ↦ ?_
  rw [sq, Finset.sum_mul_sum]; simp_rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring

/-- Hermitian polynomial $L^2(h)$ quadratic-form identity for `MeasureTheory.momentHankelMatrix`. -/
theorem star_dotProduct_momentHankelMatrix_mulVec {a b : ℝ} {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Icc a b) volume) (n : ℕ) (ξ : Fin (n + 1) → ℂ) :
    dotProduct (star ξ) (momentHankelMatrix a b h n *ᵥ ξ) =
      ((∫ k in Set.Icc a b, ‖∑ j : Fin (n + 1), ξ j * (k : ℂ) ^ j.1‖ ^ 2 * h k : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, momentHankelMatrix_apply, Finset.mul_sum]
  have hintC : ∀ i j : Fin (n + 1),
      IntegrableOn (fun k ↦ star (ξ i) * (((k ^ (i.1 + j.1) * h k : ℝ) : ℂ) * ξ j))
        (Set.Icc a b) volume := fun i j ↦
    (((integrableOn_continuous_mul_Icc (continuous_pow (i.1 + j.1)) hh).ofReal.mul_const
      (ξ j)).const_mul (star (ξ i)))
  have hrow : ∀ i : Fin (n + 1),
      (∑ j : Fin (n + 1), star (ξ i) * (((∫ k in Set.Icc a b, k ^ (i.1 + j.1) * h k : ℝ) : ℂ) *
        ξ j)) =
        ∫ k in Set.Icc a b,
          ∑ j : Fin (n + 1), star (ξ i) * (((k ^ (i.1 + j.1) * h k : ℝ) : ℂ) * ξ j) := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hintC i j]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← integral_complex_ofReal, ← integral_mul_const, ← integral_const_mul]
  simp_rw [hrow]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hintC i j]
  refine (setIntegral_congr_fun measurableSet_Icc fun k _ ↦ ?_).trans integral_complex_ofReal
  set z : ℂ := ∑ j : Fin (n + 1), ξ j * (k : ℂ) ^ j.1
  symm
  rw [Complex.ofReal_mul, show ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z by
    rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]]
  dsimp [z]; rw [map_sum, Finset.sum_mul_sum]; simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow, pow_add]; ring

/-- Any nonnegative integrable weight on `[a, b]` yields a positive-semidefinite real Hankel moment
matrix. -/
theorem posSemidef_momentHankelMatrixReal {a b : ℝ} {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Set.Icc a b) volume)
    (hh_nn : ∀ᵐ k ∂volume.restrict (Set.Icc a b), 0 ≤ h k) (n : ℕ) :
    (momentHankelMatrixReal a b h n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_momentHankelMatrixReal a b h n) fun ξ ↦ ?_
  rw [star_trivial, dotProduct_momentHankelMatrixReal_mulVec hh_int]
  exact setIntegral_nonneg_of_ae_restrict <| by
    filter_upwards [hh_nn] with k hk using mul_nonneg (sq_nonneg _) hk

/-- Any nonnegative integrable weight on `[a, b]` yields a positive-semidefinite complex Hankel
moment matrix. -/
theorem posSemidef_momentHankelMatrix {a b : ℝ} {h : ℝ → ℝ}
    (hh_int : IntegrableOn h (Set.Icc a b) volume)
    (hh_nn : ∀ᵐ k ∂volume.restrict (Set.Icc a b), 0 ≤ h k) (n : ℕ) :
    (momentHankelMatrix a b h n).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_momentHankelMatrix a b h n) fun ξ ↦ ?_
  rw [star_dotProduct_momentHankelMatrix_mulVec hh_int]
  exact RCLike.ofReal_nonneg.mpr <| setIntegral_nonneg_of_ae_restrict <| by
    filter_upwards [hh_nn] with k hk using mul_nonneg (sq_nonneg _) hk

end MeasureTheory
