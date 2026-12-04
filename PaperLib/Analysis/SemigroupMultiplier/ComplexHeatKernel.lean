/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.HeatMaximal
public import PaperLib.Analysis.SemigroupMultiplier.RealKernelEstimates

import PaperLib.Analysis.SemigroupMultiplier.QuadrantBarrier
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Complex Heat Kernel Estimates and Weighted `L²` Bounds

Complex-time integral-kernel estimates for self-adjoint semigroups satisfying polynomial volume
doubling `(D)`, upper Gaussian bounds `(UG)`, and the Chapman–Kolmogorov semigroup identity, with
zero logarithmic loss in the complex time parameter `z = (1 + i τ) R⁻¹`. Re-exports real kernel
estimates (`Lemma s21` and `Lemma s44` from `RealKernelEstimates`) and heat maximal operator
bounds (`HeatMaximal`).

## Main declarations

* `MeasureTheory.complexKernelLp`, `MeasureTheory.complexKernel`,
  `MeasureTheory.complexKernel_ae_eq_complexKernelLp`: the complex-time heat kernel in `Lp ℂ 2 μ`
  and its pointwise representative `x ↦ ⟪P_{Re z / 2}(·, x), e^{-i Im z A} P_{Re z / 2}(·, y)⟫`.
* `PaperLib.MeasureTheory.HasChapmanKolmogorov.semigroupOp_realKernelLp_eq`,
  `PaperLib.MeasureTheory.HasChapmanKolmogorov.complexKernelLp_eq_semigroupOp_realKernelLp`:
  semigroup propagation and split-invariance under the Chapman–Kolmogorov identity.
* `MeasureTheory.setIntegral_sq_complexKernelLp_compl_ball_le`,
  `MeasureTheory.setLIntegral_sq_complexKernelLp_compl_ball_le`,
  `MeasureTheory.setIntegral_sq_complexKernel_compl_ball_le`: zero-log-loss off-ball exponential
  decay for `P_z` on `{z : ℂ | 0 < z.re}` via `Complex.norm_le_of_re_nonneg_of_segment_decay`.
* `MeasureTheory.lintegral_sq_complexKernelLp_mul_weight_le`,
  `MeasureTheory.integral_sq_complexKernelLp_mul_weight_le`,
  `MeasureTheory.lintegral_sq_complexKernel_mul_weight_le`,
  `MeasureTheory.integral_sq_complexKernel_mul_weight_le`: weighted `L²` complex heat kernel
  estimate (`Lemma s41`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Topology Real
open Filter Metric Set TauCeti PaperLib.Spectral PaperLib.MeasureTheory

namespace MeasureTheory

/-! ### 1. Complex Heat Kernel and Chapman–Kolmogorov Propagation -/

section ComplexKernelDefs

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- The complex-time heat kernel slice `x ↦ P_z(x, y)` in `Lp ℂ 2 μ` for `0 < z.re`,
defined canonically as `semigroupOp E (z - z.re / 2) (realKernelLp (z.re / 2) y)`. -/
def complexKernelLp (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {z : ℂ} (hz : 0 < z.re) (y : Y) : Lp ℂ 2 μ :=
  semigroupOp E (z - ((z.re / 2 : ℝ) : ℂ))
    (realKernelLp hD hUG (half_pos hz) y (hK.measurable_left (half_pos hz) y))

/-- Pointwise representative of the complex-time heat kernel `P_z(x, y)` for `0 < z.re`:
`⟪realKernelLp (z.re / 2) x, semigroupOp E (i z.im) (realKernelLp (z.re / 2) y)⟫_ℂ`. -/
def complexKernel (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {z : ℂ} (hz : 0 < z.re) (x y : Y) : ℂ :=
  ⟪realKernelLp hD hUG (half_pos hz) x (hK.measurable_left (half_pos hz) x),
    semigroupOp E (Complex.I * (z.im : ℂ))
      (realKernelLp hD hUG (half_pos hz) y (hK.measurable_left (half_pos hz) y))⟫_ℂ

/-- Definitional unfolding of `MeasureTheory.complexKernelLp`. -/
theorem complexKernelLp_def (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {z : ℂ} (hz : 0 < z.re) (y : Y) :
    complexKernelLp E hD hUG hK hz y =
      semigroupOp E (z - ((z.re / 2 : ℝ) : ℂ))
        (realKernelLp hD hUG (half_pos hz) y (hK.measurable_left (half_pos hz) y)) :=
  rfl

/-- Definitional unfolding of `MeasureTheory.complexKernel`. -/
theorem complexKernel_def (E : ProjValMeasure ℝ (Lp ℂ 2 μ)) {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {z : ℂ} (hz : 0 < z.re) (x y : Y) :
    complexKernel E hD hUG hK hz x y =
      ⟪realKernelLp hD hUG (half_pos hz) x (hK.measurable_left (half_pos hz) x),
        semigroupOp E (Complex.I * (z.im : ℂ))
          (realKernelLp hD hUG (half_pos hz) y (hK.measurable_left (half_pos hz) y))⟫_ℂ :=
  rfl

/-- `complexKernel` represents `complexKernelLp` `μ`-almost everywhere in `x`. -/
theorem complexKernel_ae_eq_complexKernelLp {E : ProjValMeasure ℝ (Lp ℂ 2 μ)}
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) {z : ℂ} (hz : 0 < z.re) (y : Y) :
    (complexKernelLp E hD hUG hK hz y : Y → ℂ) =ᵐ[μ]
      fun x ↦ complexKernel E hD hUG hK hz x y := by
  have hz_split : z - ((z.re / 2 : ℝ) : ℂ) =
      ((z.re / 2 : ℝ) : ℂ) + Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp; ring
  have h1 : complexKernelLp E hD hUG hK hz y =
      semigroupOp E ((z.re / 2 : ℝ) : ℂ)
        (semigroupOp E (Complex.I * (z.im : ℂ))
          (realKernelLp hD hUG (half_pos hz) y (hK.measurable_left (half_pos hz) y))) := by
    rw [complexKernelLp_def, hz_split,
      semigroupOp_add_apply E (by simp; linarith) (by simp)]
  rw [h1]
  set v : Lp ℂ 2 μ := semigroupOp E (Complex.I * (z.im : ℂ))
    (realKernelLp hD hUG (half_pos hz) y (hK.measurable_left (half_pos hz) y))
  filter_upwards [hK.semigroupOp_eq_integral_ae hD hUG (half_pos hz) v] with x hx
  rw [hx, complexKernel_def, inner_realKernelLp hD hUG (half_pos hz) x
    (hK.measurable_left (half_pos hz) x) v]
  exact integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [hK.symm (half_pos hz) x w])

end ComplexKernelDefs

end MeasureTheory

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section ChapmanKolmogorov

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- Under `HasChapmanKolmogorov`, applying `semigroupOp E s` to `realKernelLp t y` yields
`realKernelLp (s + t) y`. -/
theorem HasChapmanKolmogorov.semigroupOp_realKernelLp_eq {E : ProjValMeasure ℝ (Lp ℂ 2 μ)}
    {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (y : Y) :
    semigroupOp E (s : ℂ) (realKernelLp hD hUG ht y (hK.measurable_left ht y)) =
      realKernelLp hD hUG (add_pos hs ht) y (hK.measurable_left (add_pos hs ht) y) := by
  ext1
  have hrep := hK.semigroupOp_eq_integral_ae hD hUG hs
    (realKernelLp hD hUG ht y (hK.measurable_left ht y))
  have hae_y := realKernelLp_coe_ae hD hUG ht y (hK.measurable_left ht y)
  filter_upwards [hrep, hCK.ae_eq hs ht y,
    realKernelLp_coe_ae hD hUG (add_pos hs ht) y (hK.measurable_left (add_pos hs ht) y)]
    with x hx1 hx2 hx3
  rw [hx1, hx3, hx2]
  have heq_int : ∫ w, (P s x w : ℂ) * (realKernelLp hD hUG ht y (hK.measurable_left ht y) : Y → ℂ) w
      ∂μ = ∫ w, ((P s x w * P t w y : ℝ) : ℂ) ∂μ :=
    integral_congr_ae <| hae_y.mono fun w hw ↦ by dsimp only; rw [hw]; push_cast; rfl
  rw [heq_int, integral_complex_ofReal]

/-- Under `HasChapmanKolmogorov`, `complexKernelLp z y` is independent of the real-part split
`s ∈ (0, z.re)`: `complexKernelLp z y = semigroupOp E (z - s) (realKernelLp s y)`. -/
theorem HasChapmanKolmogorov.complexKernelLp_eq_semigroupOp_realKernelLp
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    {z : ℂ} (hz : 0 < z.re) {s : ℝ} (hs : 0 < s) (hsz : s < z.re) (y : Y) :
    complexKernelLp E hD hUG hK hz y =
      semigroupOp E (z - (s : ℂ)) (realKernelLp hD hUG hs y (hK.measurable_left hs y)) := by
  rw [complexKernelLp_def]
  rcases lt_trichotomy s (z.re / 2) with hlt | rfl | hgt
  · have hδ : 0 < z.re / 2 - s := sub_pos.mpr hlt
    have hsum : (z.re / 2 - s) + s = z.re / 2 := by ring
    have hsplit : z - (s : ℂ) = (z - ((z.re / 2 : ℝ) : ℂ)) + ((z.re / 2 - s : ℝ) : ℂ) := by
      push_cast; ring
    have hprop := hCK.semigroupOp_realKernelLp_eq hD hUG hK hδ hs y
    rw [hsplit, semigroupOp_add_apply E (by simp; linarith) (by simp [hδ.le]), hprop]
    congr 1; ext1
    filter_upwards [realKernelLp_coe_ae hD hUG (half_pos hz) y (hK.measurable_left (half_pos hz) y),
      realKernelLp_coe_ae hD hUG (add_pos hδ hs) y (hK.measurable_left (add_pos hδ hs) y)]
      with x hx1 hx2
    rw [hx1, hx2, hsum]
  · rfl
  · have hδ : 0 < s - z.re / 2 := sub_pos.mpr hgt
    have hsum : (s - z.re / 2) + z.re / 2 = s := by ring
    have hsplit : z - ((z.re / 2 : ℝ) : ℂ) = (z - (s : ℂ)) + ((s - z.re / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hprop := hCK.semigroupOp_realKernelLp_eq hD hUG hK hδ (half_pos hz) y
    rw [hsplit, semigroupOp_add_apply E (by simp; linarith) (by simp [hδ.le]), hprop]
    congr 1; ext1
    filter_upwards [realKernelLp_coe_ae hD hUG (add_pos hδ (half_pos hz)) y
      (hK.measurable_left (add_pos hδ (half_pos hz)) y),
      realKernelLp_coe_ae hD hUG hs y (hK.measurable_left hs y)] with x hx1 hx2
    rw [hx1, hx2, hsum]

end ChapmanKolmogorov

end PaperLib.MeasureTheory

/-! ### 2. Zero-Log-Loss Off-Ball Decay and Weighted `L²` Bound (`Lemma s41`) -/

namespace MeasureTheory

section ComplexDecayAndS41

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure Y}

/-- General zero-log-loss off-ball exponential `L²` decay for `complexKernelLp z y` (`0 < z.re`):
`∫_{B(y, r)ᶜ} ‖P_z(x, y)‖² dμ(x) ≤ C₂ μ(B(y, √(Re z)))⁻¹ exp(-r² Re z / (180 π c ‖z‖²))`. -/
theorem setIntegral_sq_complexKernelLp_compl_ball_le
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P) :
    ∃ C₂ > 0, ∀ {z : ℂ} (hz : 0 < z.re) (y : Y) {r : ℝ}, 0 ≤ r →
      ∫ x in (ball y r)ᶜ, ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ ^ 2 ∂μ ≤
        C₂ * (μ (ball y (Real.sqrt z.re))).toReal⁻¹ *
          Real.exp (-r ^ 2 * z.re / (180 * π * c * ‖z‖ ^ 2)) := by
  obtain ⟨C₁, hC₁, hs21⟩ := hUG.setIntegral_sq_kernel_compl_ball_le hD
  have hc := hUG.2.1
  have hCd := hD.const_pos
  set C₂ : ℝ := C₁ * C_d * (2 : ℝ) ^ d
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₂, hC₂_pos, fun {z} hz y {r} hr ↦ ?_⟩
  set s : ℝ := z.re / 4
  have hs : 0 < s := by dsimp [s]; linarith
  set s₀ : ℝ := z.re / 2
  have hs₀ : 0 < s₀ := half_pos hz
  set v : Lp ℂ 2 μ := complexKernelLp E hD hUG hK hz y
  have hv_mem : MemLp (v : Y → ℂ) 2 μ := Lp.memLp v
  have hbc_nm : NullMeasurableSet (ball y r)ᶜ μ := measurableSet_ball.compl.nullMeasurableSet
  set vr : Lp ℂ 2 μ := (hv_mem.indicator hbc_nm).toLp ((ball y r)ᶜ.indicator (v : Y → ℂ))
  have hvr_ae : (vr : Y → ℂ) =ᵐ[μ] (ball y r)ᶜ.indicator (v : Y → ℂ) :=
    (hv_mem.indicator hbc_nm).coeFn_toLp
  have hvr_sq : ∫ x in (ball y r)ᶜ, ‖(v : Y → ℂ) x‖ ^ 2 ∂μ = ‖vr‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral, ← integral_indicator measurableSet_ball.compl]
    refine integral_congr_ae <| hvr_ae.mono fun x hx ↦ ?_
    dsimp only; rw [hx]
    by_cases hmem : x ∈ (ball y r)ᶜ <;> simp [hmem]
  rw [hvr_sq]
  rcases eq_or_ne (μ (ball y (Real.sqrt s))) 0 with h0 | h0
  · have huniv0 : μ univ = 0 :=
      hD.measure_univ_eq_zero_of_ball_eq_zero y (Real.sqrt_pos.mpr hs) h0
    have hae0 : ∀ᵐ x ∂μ, ‖(vr : Y → ℂ) x‖ ^ 2 = 0 := by
      rw [ae_iff]
      exact measure_mono_null (subset_univ _) huniv0
    have hvr0 : ‖vr‖ ^ 2 = 0 := by
      rw [lp_norm_sq_eq_integral, integral_eq_zero_of_ae hae0]
    rw [hvr0]
    positivity
  rcases eq_or_ne (μ (ball y (Real.sqrt s))) ⊤ with htop | htop
  · have hrt_pos : 0 < Real.sqrt (z.re / 2) := Real.sqrt_pos.mpr hs₀
    have htop2 : μ (ball y (Real.sqrt (z.re / 2))) = ⊤ :=
      (hD.measure_ball_eq_top_iff y y (Real.sqrt_pos.mpr hs) hrt_pos).mp htop
    have hP0 : ∀ x, P (z.re / 2) x y = 0 := fun x ↦ by
      have h1 := hUG.2.2 (z.re / 2) hs₀ x y
      rw [htop2, ENNReal.toReal_top, inv_zero, mul_zero, zero_mul] at h1
      exact abs_nonpos_iff.mp h1
    have hker0 : realKernelLp hD hUG hs₀ y (hK.measurable_left hs₀ y) = 0 := by
      ext1
      filter_upwards [realKernelLp_coe_ae hD hUG hs₀ y (hK.measurable_left hs₀ y),
        Lp.coeFn_zero ℂ 2 μ] with x hx hz0
      rw [hx, hz0, hP0 x]; simp
    have hv0 : v = 0 := by
      dsimp [v]; rw [complexKernelLp_def, hker0, map_zero]
    have hvr0 : vr = 0 := by
      ext1
      filter_upwards [hvr_ae, Lp.coeFn_zero ℂ 2 μ] with x hx hz0
      rw [hx, hv0, hz0]
      by_cases hmem : x ∈ (ball y r)ᶜ
      · rw [indicator_of_mem hmem]; exact hz0
      · simp [indicator_of_notMem hmem]
    rw [hvr0, norm_zero, zero_pow two_ne_zero]
    positivity
  by_cases hvr_zero : ‖vr‖ = 0
  · rw [hvr_zero, zero_pow two_ne_zero]; positivity
  have hvr_pos : 0 < ‖vr‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hvr_zero)
  let c0 : ℂ := ((‖vr‖⁻¹ : ℝ) : ℂ)
  let g : Lp ℂ 2 μ := c0 • vr
  have hg_norm : ‖g‖ = 1 := by
    change ‖c0 • vr‖ = 1
    rw [norm_smul, show ‖c0‖ = ‖vr‖⁻¹ by
      dsimp [c0]; rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvr_pos.le)],
      inv_mul_cancel₀ hvr_pos.ne']
  have hg_zero_ball : ∀ᵐ x ∂μ, x ∈ ball y r → (g : Y → ℂ) x = 0 := by
    filter_upwards [Lp.coeFn_smul c0 vr, hvr_ae] with x h1 h2 hxb
    change ((c0 • vr : Lp ℂ 2 μ) : Y → ℂ) x = 0
    rw [h1, Pi.smul_apply, h2, indicator_of_notMem (by simpa using hxb), smul_zero]
  set k_s : Lp ℂ 2 μ := realKernelLp hD hUG hs y (hK.measurable_left hs y)
  let F : ℂ → ℂ := fun ζ ↦ ⟪g, semigroupOp E (ζ + (s : ℂ)) k_s⟫_ℂ
  set M : ℝ := Real.sqrt (C₁ * (μ (ball y (Real.sqrt s))).toReal⁻¹)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hks_norm : ‖k_s‖ ≤ M := by
    have hsq : ‖k_s‖ ^ 2 ≤ C₁ * (μ (ball y (Real.sqrt s))).toReal⁻¹ := by
      rw [lp_norm_sq_eq_integral]
      have hcongr : ∫ x, ‖(k_s : Y → ℂ) x‖ ^ 2 ∂μ = ∫ x, |P s x y| ^ 2 ∂μ :=
        integral_congr_ae <| (realKernelLp_coe_ae hD hUG hs y (hK.measurable_left hs y)).mono
          fun x hx ↦ by dsimp only; rw [hx, Complex.norm_real, Real.norm_eq_abs]
      rw [hcongr]
      have hball0 : (ball y (0 : ℝ))ᶜ = univ := by ext x; simp
      simpa [hball0] using hs21 s hs y (r := 0) le_rfl (hK.measurable_left hs y)
    exact Real.le_sqrt_of_sq_le hsq
  have hF_diff : DifferentiableOn ℂ F {ζ : ℂ | -s < ζ.re} := by
    intro ζ hζ
    have hmem : ζ + (s : ℂ) ∈ {w : ℂ | 0 < w.re} := by
      simp only [mem_ofPred_eq, Complex.add_re, Complex.ofReal_re] at hζ ⊢; linarith
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1 := ((differentiableOn_inner_semigroupOp E k_s g).differentiableAt
      (hopen.mem_nhds hmem))
    exact (h1.comp ζ (differentiableAt_id.add (differentiableAt_const _))).differentiableWithinAt
  have hF_bd : ∀ ζ : ℂ, 0 ≤ ζ.re → ‖F ζ‖ ≤ M := fun ζ _ ↦ by
    dsimp [F]
    calc ‖⟪g, semigroupOp E (ζ + (s : ℂ)) k_s⟫_ℂ‖
      _ ≤ ‖g‖ * ‖semigroupOp E (ζ + (s : ℂ)) k_s‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖k_s‖ := by
        rw [hg_norm]
        exact mul_le_mul_of_nonneg_left (norm_semigroupOp_apply_le E _ _) zero_le_one
      _ ≤ M := by rwa [one_mul]
  set u : ℝ := z.im
  set A : ℝ := r ^ 2 / (6 * c * (s₀ + |u|))
  have hA_nn : 0 ≤ A := by positivity
  have hF_seg : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (s₀ + |u|) → ‖F x‖ ≤ M * Real.exp (-A) :=
    fun x hx1 hx2 ↦ by
      dsimp [F]
      have hxs : 0 < x + s := by linarith
      have hcast : (x : ℂ) + (s : ℂ) = ((x + s : ℝ) : ℂ) := by push_cast; rfl
      have hprop := hCK.semigroupOp_realKernelLp_eq hD hUG hK hxs hs y
      rw [hcast, hprop]
      set t' : ℝ := (x + s) + s
      have ht' : 0 < t' := by linarith
      have ht'_eq : t' = x + s₀ := by dsimp [t', s, s₀]; ring
      let wLp : Lp ℂ 2 μ := realKernelLp hD hUG ht' y (hK.measurable_left ht' y)
      let wr : Lp ℂ 2 μ := ((Lp.memLp wLp).indicator hbc_nm).toLp
        ((ball y r)ᶜ.indicator (wLp : Y → ℂ))
      have hwr_ae : (wr : Y → ℂ) =ᵐ[μ] (ball y r)ᶜ.indicator (wLp : Y → ℂ) :=
        ((Lp.memLp wLp).indicator hbc_nm).coeFn_toLp
      have hinner_eq : ⟪g, wLp⟫_ℂ = ⟪g, wr⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hg_zero_ball, hwr_ae] with p hp1 hp2
        by_cases hmem : p ∈ ball y r
        · simp [hp1 hmem]
        · rw [hp2, indicator_of_mem hmem]
      rw [hinner_eq]
      have hcs : ‖⟪g, wr⟫_ℂ‖ ≤ ‖wr‖ := by
        simpa [hg_norm] using norm_inner_le_norm g wr
      refine hcs.trans ?_
      have hwr_sq : ‖wr‖ ^ 2 = ∫ p in (ball y r)ᶜ, |P t' p y| ^ 2 ∂μ := by
        rw [lp_norm_sq_eq_integral, ← integral_indicator measurableSet_ball.compl]
        refine integral_congr_ae ?_
        filter_upwards [hwr_ae, realKernelLp_coe_ae hD hUG ht' y (hK.measurable_left ht' y)]
          with p hp1 hp2
        rw [hp1]
        by_cases hmem : p ∈ (ball y r)ᶜ
        · rw [indicator_of_mem hmem, indicator_of_mem hmem, hp2, Complex.norm_real,
            Real.norm_eq_abs]
        · simp [hmem]
      have hvol_mono : (μ (ball y (Real.sqrt t'))).toReal⁻¹ ≤
          (μ (ball y (Real.sqrt s))).toReal⁻¹ := by
        have htop_t' : μ (ball y (Real.sqrt t')) ≠ ⊤ :=
          mt (hD.measure_ball_eq_top_iff y y (Real.sqrt_pos.mpr hs)
            (Real.sqrt_pos.mpr ht')).mpr htop
        have hsub : ball y (Real.sqrt s) ⊆ ball y (Real.sqrt t') :=
          ball_subset_ball (Real.sqrt_le_sqrt (by dsimp [t']; linarith))
        exact inv_anti₀ (ENNReal.toReal_pos h0 htop)
          (ENNReal.toReal_mono htop_t' (measure_mono hsub))
      have ht'_le : t' ≤ 3 * (s₀ + |u|) := by
        have : 0 ≤ |u| := abs_nonneg u
        linarith [ht'_eq]
      have hexp_le : Real.exp (-r ^ 2 / (c * t')) ≤ Real.exp (-(2 * A)) := by
        refine Real.exp_le_exp.mpr ?_
        dsimp [A]
        rw [show -(2 * (r ^ 2 / (6 * c * (s₀ + |u|)))) = -(r ^ 2 / (3 * c * (s₀ + |u|))) by
          field_simp [hc.ne', (show 0 < s₀ + |u| by positivity).ne']; ring,
          neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (by nlinarith)
      have hsq_bd : ‖wr‖ ^ 2 ≤ (M * Real.exp (-A)) ^ 2 := by
        rw [hwr_sq, mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt (by positivity :
          0 ≤ C₁ * (μ (ball y (Real.sqrt s))).toReal⁻¹)]
        calc ∫ p in (ball y r)ᶜ, |P t' p y| ^ 2 ∂μ
          _ ≤ C₁ * (μ (ball y (Real.sqrt t'))).toReal⁻¹ * Real.exp (-r ^ 2 / (c * t')) :=
            hs21 t' ht' y hr (hK.measurable_left ht' y)
          _ ≤ C₁ * (μ (ball y (Real.sqrt s))).toReal⁻¹ * Real.exp (-(2 * A)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hvol_mono hC₁.le) hexp_le
              (Real.exp_pos _).le (by positivity)
          _ = C₁ * (μ (ball y (Real.sqrt s))).toReal⁻¹ * Real.exp ((2 : ℕ) * -A) := by
            congr 2; push_cast; ring
      exact le_of_sq_le_sq hsq_bd (by positivity)
  have hPL := Complex.norm_le_of_re_nonneg_of_segment_decay hs hF_diff hM_nn hA_nn hs₀ hF_bd hF_seg
  have hζ_val : F ((s₀ : ℂ) + (u : ℂ) * Complex.I) = (‖vr‖ : ℂ) := by
    have hz_eq : ((s₀ : ℂ) + (u : ℂ) * Complex.I) + (s : ℂ) = z - (s : ℂ) := by
      apply Complex.ext <;> simp [s, s₀, u]; ring
    have hprop := hCK.complexKernelLp_eq_semigroupOp_realKernelLp hD hUG hK hz hs
      (by dsimp [s]; linarith) y
    dsimp [F]
    rw [hz_eq, ← hprop]
    have hinner_v : ⟪g, v⟫_ℂ = ⟪g, vr⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_zero_ball, hvr_ae] with p hp1 hp2
      by_cases hmem : p ∈ ball y r
      · simp [hp1 hmem]
      · rw [hp2, indicator_of_mem hmem]
    rw [hinner_v]
    change ⟪c0 • vr, vr⟫_ℂ = (‖vr‖ : ℂ)
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
    dsimp [c0]
    rw [starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
    push_cast
    field_simp [hvr_pos.ne']
  rw [hζ_val, Complex.norm_real, Real.norm_of_nonneg hvr_pos.le] at hPL
  have hvr_sq_le : ‖vr‖ ^ 2 ≤
      C₁ * (μ (ball y (Real.sqrt s))).toReal⁻¹ *
        Real.exp (-r ^ 2 * z.re / (180 * π * c * ‖z‖ ^ 2)) := by
    have h1 := pow_le_pow_left₀ hvr_pos.le hPL 2
    rw [mul_pow, Real.sq_sqrt (by positivity :
      0 ≤ C₁ * (μ (ball y (Real.sqrt s))).toReal⁻¹), ← Real.exp_nat_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + u ^ 2 := by
      dsimp [u]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsu_sq : (s₀ + |u|) ^ 2 ≤ 2 * ‖z‖ ^ 2 := by
      rw [hnorm_sq]
      have h1 : s₀ ≤ z.re := by dsimp [s₀]; linarith
      have h2 : (z.re + |u|) ^ 2 ≤ 2 * (z.re ^ 2 + u ^ 2) := by
        nlinarith [sq_nonneg (z.re - |u|), sq_abs u]
      have h3 : (s₀ + |u|) ^ 2 ≤ (z.re + |u|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    have hsu_pos : 0 < s₀ + |u| := by positivity
    have hzn_pos : 0 < ‖z‖ ^ 2 := by rw [hnorm_sq]; nlinarith
    have hpi : 0 < π := Real.pi_pos
    rw [show ((2 : ℕ) : ℝ) * (-(A / π) * (s₀ / (15 * (s₀ + |u|)))) =
        -(r ^ 2 * z.re / (90 * π * c * (s₀ + |u|) ^ 2)) by
      dsimp [A, s₀]; field_simp [hpi.ne', hc.ne', hsu_pos.ne']; ring,
      show -r ^ 2 * z.re / (180 * π * c * ‖z‖ ^ 2) =
        -(r ^ 2 * z.re / (180 * π * c * ‖z‖ ^ 2)) by ring,
      neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by
      have : 0 < 90 * π * c := by positivity
      nlinarith)
  have hdoub_vol : (μ (ball y (Real.sqrt s))).toReal⁻¹ ≤
      C_d * (2 : ℝ) ^ d * (μ (ball y (Real.sqrt z.re))).toReal⁻¹ := by
    have hsr_eq : Real.sqrt z.re = 2 * Real.sqrt s := by
      rw [show z.re = 4 * s by dsimp [s]; ring, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
    have htop_z : μ (ball y (Real.sqrt z.re)) ≠ ⊤ :=
      mt (hD.measure_ball_eq_top_iff y y (Real.sqrt_pos.mpr hs)
        (Real.sqrt_pos.mpr hz)).mpr htop
    have hle := hD.measure_ball_mul_le y (Real.sqrt_pos.mpr hs) (by norm_num : (1 : ℝ) ≤ 2)
    rw [← hsr_eq] at hle
    have hreal : (μ (ball y (Real.sqrt z.re))).toReal ≤
        C_d * (2 : ℝ) ^ d * (μ (ball y (Real.sqrt s))).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
    have hz_pos : 0 < (μ (ball y (Real.sqrt z.re))).toReal :=
      ENNReal.toReal_pos (mt (hD.measure_ball_eq_zero_iff y y (Real.sqrt_pos.mpr hs)
        (Real.sqrt_pos.mpr hz)).mpr h0) htop_z
    have hs_pos : 0 < (μ (ball y (Real.sqrt s))).toReal := ENNReal.toReal_pos h0 htop
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hs_pos hz_pos, one_mul]
    linarith
  calc ‖vr‖ ^ 2
    _ ≤ C₁ * (μ (ball y (Real.sqrt s))).toReal⁻¹ *
          Real.exp (-r ^ 2 * z.re / (180 * π * c * ‖z‖ ^ 2)) := hvr_sq_le
    _ ≤ C₁ * (C_d * (2 : ℝ) ^ d * (μ (ball y (Real.sqrt z.re))).toReal⁻¹) *
          Real.exp (-r ^ 2 * z.re / (180 * π * c * ‖z‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdoub_vol hC₁.le) (Real.exp_pos _).le
    _ = C₂ * (μ (ball y (Real.sqrt z.re))).toReal⁻¹ *
          Real.exp (-r ^ 2 * z.re / (180 * π * c * ‖z‖ ^ 2)) := by dsimp [C₂]; ring

/-- `lintegral` form of the general complex off-ball exponential decay. -/
theorem setLIntegral_sq_complexKernelLp_compl_ball_le
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P) :
    ∃ C₂ > 0, ∀ {z : ℂ} (hz : 0 < z.re) (y : Y) {r : ℝ}, 0 ≤ r →
      ∫⁻ x in (ball y r)ᶜ, ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal (C₂ * (μ (ball y (Real.sqrt z.re))).toReal⁻¹ *
          Real.exp (-r ^ 2 * z.re / (180 * π * c * ‖z‖ ^ 2))) := by
  obtain ⟨C₂, hC₂, hint⟩ := setIntegral_sq_complexKernelLp_compl_ball_le hD hUG hK hCK
  refine ⟨C₂, hC₂, fun {z} hz y {r} hr ↦ ?_⟩
  have hsq : IntegrableOn (fun x ↦ ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ ^ 2)
      (ball y r)ᶜ μ := (Lp.memLp _).norm.integrable_sq.integrableOn
  have heq : ∫⁻ x in (ball y r)ᶜ, ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (∫ x in (ball y r)ᶜ,
        ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal (hint hz y hr)

/-- Companion off-ball decay stated directly for the pointwise kernel `complexKernel`. -/
theorem setIntegral_sq_complexKernel_compl_ball_le
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P) :
    ∃ C₂ > 0, ∀ {z : ℂ} (hz : 0 < z.re) (y : Y) {r : ℝ}, 0 ≤ r →
      ∫ x in (ball y r)ᶜ, ‖complexKernel E hD hUG hK hz x y‖ ^ 2 ∂μ ≤
        C₂ * (μ (ball y (Real.sqrt z.re))).toReal⁻¹ *
          Real.exp (-r ^ 2 * z.re / (180 * π * c * ‖z‖ ^ 2)) := by
  obtain ⟨C₂, hC₂, hint⟩ := setIntegral_sq_complexKernelLp_compl_ball_le hD hUG hK hCK
  refine ⟨C₂, hC₂, fun {z} hz y {r} hr ↦ ?_⟩
  have hcongr : ∫ x in (ball y r)ᶜ, ‖complexKernel E hD hUG hK hz x y‖ ^ 2 ∂μ =
      ∫ x in (ball y r)ᶜ, ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ ^ 2 ∂μ :=
    setIntegral_congr_ae measurableSet_ball.compl
      ((complexKernel_ae_eq_complexKernelLp hD hUG hK hz y).mono fun x hx _ ↦ by
        rw [hx])
  rw [hcongr]
  exact hint hz y hr

/-- Weighted `L²` complex-time heat kernel estimate (`lintegral` form): for `κ ≥ 0`, `R > 0`,
`τ : ℝ`, `z = (1 + i τ) R⁻¹`,
`∫⁻ x, ‖P_z(x, y)‖ₑ² (1 + √R d(x, y))^κ dμ(x) ≤ C(κ) μ(B(y, 1/√R))⁻¹ (1 + |τ|)^κ`. -/
theorem lintegral_sq_complexKernelLp_mul_weight_le
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c κ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P) (hκ : 0 ≤ κ) :
    ∃ C_κ > 0, ∀ {R : ℝ} (hR : 0 < R) (τ : ℝ) (y : Y),
      let z : ℂ := ((1 : ℂ) + (τ : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ)
      have hz : 0 < z.re := by simp [z, hR]
      ∫⁻ x, ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 *
          ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ ≤
        ENNReal.ofReal (C_κ * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹ * (1 + |τ|) ^ κ) := by
  obtain ⟨C₂, hC₂, hdec⟩ := setLIntegral_sq_complexKernelLp_compl_ball_le hD hUG hK hCK
  have hc := hUG.2.1
  set a : ℝ := (180 * π * c)⁻¹
  have ha : 0 < a := by have := Real.pi_pos; positivity
  have hsum := summable_dyadic_gaussian (β := κ) (a := a) hκ ha
  set S : ℝ := ∑' k : ℕ, (2 : ℝ) ^ (((k : ℝ) + 1) * κ) * Real.exp (-(a * ((2 : ℝ) ^ k) ^ 2))
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  set C_κ : ℝ := C₂ * (2 : ℝ) ^ κ * (1 + S)
  have hCκ_pos : 0 < C_κ := by
    have : 0 < (2 : ℝ) ^ κ := Real.rpow_pos_of_pos two_pos κ
    positivity
  refine ⟨C_κ, hCκ_pos, fun {R} hR τ y ↦ ?_⟩
  intro z hz
  have hz_re : z.re = R⁻¹ := by simp [z]
  have hz_im : z.im = τ * R⁻¹ := by simp [z]
  have hsr_eq : Real.sqrt z.re = 1 / Real.sqrt R := by
    rw [hz_re, Real.sqrt_inv, one_div]
  have hz_norm_sq : ‖z‖ ^ 2 = (1 + τ ^ 2) * (R⁻¹) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]; ring
  set ρ₀ : ℝ := (1 + |τ|) / Real.sqrt R
  have hρ₀ : 0 < ρ₀ := by positivity
  let f : Y → ℝ≥0∞ := fun x ↦
    ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 *
      ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ)
  let A : ℕ → Set Y := fun k ↦ ball y ((2 : ℝ) ^ (k + 1) * ρ₀) \ ball y ((2 : ℝ) ^ k * ρ₀)
  have hcover : (univ : Set Y) ⊆ ball y ρ₀ ∪ ⋃ k : ℕ, A k := fun x _ ↦ by
    by_cases hx : dist x y < ρ₀
    · exact Or.inl hx
    · obtain ⟨k, hk1, hk2⟩ := exists_two_pow_le_lt_of_one_le ((one_le_div hρ₀).mpr (not_lt.mp hx))
      exact Or.inr <| mem_iUnion.mpr
        ⟨k, (div_lt_iff₀ hρ₀).mp hk2, by rw [mem_ball, not_lt]; exact (le_div_iff₀ hρ₀).mp hk1⟩
  set Vinv : ℝ := (μ (ball y (1 / Real.sqrt R))).toReal⁻¹
  have hVinv_nn : 0 ≤ Vinv := inv_nonneg.mpr ENNReal.toReal_nonneg
  have hB0 : ∫⁻ x in ball y ρ₀, f x ∂μ ≤
      ENNReal.ofReal (C₂ * (2 : ℝ) ^ κ * Vinv * (1 + |τ|) ^ κ) := by
    have hpt : ∀ x ∈ ball y ρ₀, f x ≤
        ENNReal.ofReal ((2 : ℝ) ^ κ * (1 + |τ|) ^ κ) *
          ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 := fun x hx ↦ by
      dsimp [f]; rw [mul_comm]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have hd : Real.sqrt R * dist x y < 1 + |τ| := by
        have := mem_ball.mp hx
        have hlt := (lt_div_iff₀ (Real.sqrt_pos.mpr hR)).mp this
        linarith
      calc (1 + Real.sqrt R * dist x y) ^ κ
        _ ≤ (2 * (1 + |τ|)) ^ κ :=
          Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg τ]) hκ
        _ = (2 : ℝ) ^ κ * (1 + |τ|) ^ κ := Real.mul_rpow two_pos.le (by positivity)
    have hball0 : (ball y (0 : ℝ))ᶜ = univ := by ext x; simp
    have hfull : ∫⁻ x in ball y ρ₀,
        ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal (C₂ * Vinv) := by
      have h0 := hdec hz y (r := 0) le_rfl
      rw [hball0, hsr_eq] at h0
      simp only [zero_pow two_ne_zero, neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one] at h0
      exact (lintegral_mono_set (subset_univ _)).trans h0
    calc ∫⁻ x in ball y ρ₀, f x ∂μ
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ κ * (1 + |τ|) ^ κ) *
            ∫⁻ x in ball y ρ₀, ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 ∂μ :=
        (setLIntegral_mono' measurableSet_ball hpt).trans_eq
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ κ * (1 + |τ|) ^ κ) * ENNReal.ofReal (C₂ * Vinv) :=
        mul_le_mul_right hfull _
      _ = ENNReal.ofReal (C₂ * (2 : ℝ) ^ κ * Vinv * (1 + |τ|) ^ κ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hAk : ∀ k : ℕ, ∫⁻ x in A k, f x ∂μ ≤
      ENNReal.ofReal (C₂ * (2 : ℝ) ^ κ * Vinv * (1 + |τ|) ^ κ *
        ((2 : ℝ) ^ (((k : ℝ) + 1) * κ) * Real.exp (-(a * ((2 : ℝ) ^ k) ^ 2)))) := fun k ↦ by
    have hpt : ∀ x ∈ A k, f x ≤
        ENNReal.ofReal ((2 : ℝ) ^ κ * (2 : ℝ) ^ (((k : ℝ) + 1) * κ) * (1 + |τ|) ^ κ) *
          ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 := fun x hx ↦ by
      dsimp [f]; rw [mul_comm]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have hd : Real.sqrt R * dist x y < (2 : ℝ) ^ (k + 1) * (1 + |τ|) := by
        have hlt := mem_ball.mp hx.1
        have hsR_pos := Real.sqrt_pos.mpr hR
        have hmul : Real.sqrt R * dist x y < Real.sqrt R * ((2 : ℝ) ^ (k + 1) * ρ₀) :=
          mul_lt_mul_of_pos_left hlt hsR_pos
        refine hmul.trans_eq ?_
        dsimp [ρ₀]; field_simp [hsR_pos.ne']
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (1 + |τ|) := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ one_le_two
        nlinarith [abs_nonneg τ]
      calc (1 + Real.sqrt R * dist x y) ^ κ
        _ ≤ (2 * ((2 : ℝ) ^ (k + 1) * (1 + |τ|))) ^ κ :=
          Real.rpow_le_rpow (by positivity) (by linarith) hκ
        _ = (2 : ℝ) ^ κ * (((2 : ℝ) ^ (k + 1)) ^ κ * (1 + |τ|) ^ κ) := by
          rw [Real.mul_rpow two_pos.le (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
        _ = (2 : ℝ) ^ κ * (2 : ℝ) ^ (((k : ℝ) + 1) * κ) * (1 + |τ|) ^ κ := by
          rw [← Real.rpow_natCast 2 (k + 1), ← Real.rpow_mul two_pos.le, Nat.cast_add, Nat.cast_one]
          ring
    have hsub : A k ⊆ (ball y ((2 : ℝ) ^ k * ρ₀))ᶜ := fun _ hx ↦ hx.2
    have htail_k : ∫⁻ x in A k, ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal (C₂ * Vinv * Real.exp (-(a * ((2 : ℝ) ^ k) ^ 2))) := by
      refine (lintegral_mono_set hsub).trans ((hdec hz y (by positivity)).trans ?_)
      rw [hsr_eq]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (by positivity))
      have hratio : ((2 : ℝ) ^ k * ρ₀) ^ 2 * z.re / (180 * π * c * ‖z‖ ^ 2) =
          a * ((2 : ℝ) ^ k) ^ 2 * ((1 + |τ|) ^ 2 / (1 + τ ^ 2)) := by
        rw [hz_re, hz_norm_sq, mul_pow]
        dsimp [a, ρ₀]
        rw [div_pow, Real.sq_sqrt hR.le]
        have hpi : π ≠ 0 := Real.pi_pos.ne'
        have h1τ : 1 + τ ^ 2 ≠ 0 := by positivity
        field_simp [hR.ne', hc.ne', hpi, h1τ]
      have hge1 : 1 ≤ (1 + |τ|) ^ 2 / (1 + τ ^ 2) := by
        rw [one_le_div (by positivity)]
        nlinarith [sq_abs τ, abs_nonneg τ]
      have hneg : -(((2 : ℝ) ^ k * ρ₀) ^ 2) * z.re / (180 * π * c * ‖z‖ ^ 2) =
          -(((2 : ℝ) ^ k * ρ₀) ^ 2 * z.re / (180 * π * c * ‖z‖ ^ 2)) := by ring
      rw [hneg, hratio, neg_le_neg_iff]
      nlinarith [show 0 ≤ a * ((2 : ℝ) ^ k) ^ 2 by positivity]
    calc ∫⁻ x in A k, f x ∂μ
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ κ * (2 : ℝ) ^ (((k : ℝ) + 1) * κ) * (1 + |τ|) ^ κ) *
            ∫⁻ x in A k, ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 ∂μ :=
        (setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt).trans_eq
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ κ * (2 : ℝ) ^ (((k : ℝ) + 1) * κ) * (1 + |τ|) ^ κ) *
            ENNReal.ofReal (C₂ * Vinv * Real.exp (-(a * ((2 : ℝ) ^ k) ^ 2))) :=
        mul_le_mul_right htail_k _
      _ = ENNReal.ofReal (C₂ * (2 : ℝ) ^ κ * Vinv * (1 + |τ|) ^ κ *
            ((2 : ℝ) ^ (((k : ℝ) + 1) * κ) * Real.exp (-(a * ((2 : ℝ) ^ k) ^ 2)))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc ∫⁻ x, f x ∂μ
    _ = ∫⁻ x in univ, f x ∂μ := (setLIntegral_univ f).symm
    _ ≤ ∫⁻ x in ball y ρ₀ ∪ ⋃ k : ℕ, A k, f x ∂μ := lintegral_mono_set hcover
    _ ≤ ∫⁻ x in ball y ρ₀, f x ∂μ + ∑' k : ℕ, ∫⁻ x in A k, f x ∂μ :=
      (lintegral_union_le f _ _).trans (add_le_add_right (lintegral_iUnion_le A f) _)
    _ ≤ ENNReal.ofReal (C₂ * (2 : ℝ) ^ κ * Vinv * (1 + |τ|) ^ κ) +
        ∑' k : ℕ, ENNReal.ofReal (C₂ * (2 : ℝ) ^ κ * Vinv * (1 + |τ|) ^ κ *
          ((2 : ℝ) ^ (((k : ℝ) + 1) * κ) * Real.exp (-(a * ((2 : ℝ) ^ k) ^ 2)))) :=
      add_le_add hB0 (tsum_le_tsum hAk)
    _ = ENNReal.ofReal (C_κ * Vinv * (1 + |τ|) ^ κ) := by
      have hterm_nn : ∀ k : ℕ, 0 ≤ C₂ * (2 : ℝ) ^ κ * Vinv * (1 + |τ|) ^ κ *
          ((2 : ℝ) ^ (((k : ℝ) + 1) * κ) * Real.exp (-(a * ((2 : ℝ) ^ k) ^ 2))) :=
        fun _ ↦ by positivity
      rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn (hsum.mul_left _), tsum_mul_left,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; dsimp [C_κ, S]; ring

/-- Weighted `L²` complex-time heat kernel estimate (Bochner integral form for
`complexKernelLp`). -/
theorem integral_sq_complexKernelLp_mul_weight_le
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c κ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P) (hκ : 0 ≤ κ) :
    ∃ C_κ > 0, ∀ {R : ℝ} (hR : 0 < R) (τ : ℝ) (y : Y),
      let z : ℂ := ((1 : ℂ) + (τ : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ)
      have hz : 0 < z.re := by simp [z, hR]
      ∫ x, ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ ^ 2 *
          (1 + Real.sqrt R * dist x y) ^ κ ∂μ ≤
        C_κ * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹ * (1 + |τ|) ^ κ := by
  obtain ⟨C_κ, hCκ, hlint⟩ := lintegral_sq_complexKernelLp_mul_weight_le hD hUG hK hCK hκ
  refine ⟨C_κ, hCκ, fun {R} hR τ y ↦ ?_⟩
  intro z hz
  have hbd := hlint hR τ y
  have hw_meas : Measurable fun x : Y ↦ (1 + Real.sqrt R * dist x y) ^ κ :=
    ((continuous_const.add (continuous_const.mul (continuous_id.dist continuous_const))).rpow_const
      fun x ↦ Or.inl (by positivity : (0 : ℝ) < 1 + Real.sqrt R * dist x y).ne').measurable
  have hf_asm : AEStronglyMeasurable
      (fun x : Y ↦ ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ ^ 2 *
        (1 + Real.sqrt R * dist x y) ^ κ) μ :=
    ((Lp.aestronglyMeasurable _).norm.pow 2).mul hw_meas.aestronglyMeasurable
  have heq : ∫⁻ x, ENNReal.ofReal (‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ ^ 2 *
      (1 + Real.sqrt R * dist x y) ^ κ) ∂μ =
      ∫⁻ x, ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 *
        ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ :=
    lintegral_congr fun x ↦ by
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hint : Integrable (fun x : Y ↦ ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ ^ 2 *
      (1 + Real.sqrt R * dist x y) ^ κ) μ := by
    refine ⟨hf_asm, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∫⁻ x, ‖‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ ^ 2 *
        (1 + Real.sqrt R * dist x y) ^ κ‖ₑ ∂μ =
        ∫⁻ x, ENNReal.ofReal (‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ ^ 2 *
          (1 + Real.sqrt R * dist x y) ^ κ) ∂μ :=
      lintegral_congr fun x ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    rw [hnorm, heq]
    exact hbd.trans_lt ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity :
      0 ≤ C_κ * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹ * (1 + |τ|) ^ κ),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity), heq]
  exact hbd

/-- Weighted `L²` complex-time heat kernel estimate (`lintegral` form for the pointwise kernel
`complexKernel`). -/
theorem lintegral_sq_complexKernel_mul_weight_le
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c κ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P) (hκ : 0 ≤ κ) :
    ∃ C_κ > 0, ∀ {R : ℝ} (hR : 0 < R) (τ : ℝ) (y : Y),
      let z : ℂ := ((1 : ℂ) + (τ : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ)
      have hz : 0 < z.re := by simp [z, hR]
      ∫⁻ x, ‖complexKernel E hD hUG hK hz x y‖ₑ ^ 2 *
          ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ ≤
        ENNReal.ofReal (C_κ * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹ * (1 + |τ|) ^ κ) := by
  obtain ⟨C_κ, hCκ, hlint⟩ := lintegral_sq_complexKernelLp_mul_weight_le hD hUG hK hCK hκ
  refine ⟨C_κ, hCκ, fun {R} hR τ y ↦ ?_⟩
  intro z hz
  have hcongr : ∫⁻ x, ‖complexKernel E hD hUG hK hz x y‖ₑ ^ 2 *
        ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ =
      ∫⁻ x, ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ₑ ^ 2 *
        ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) ∂μ :=
    lintegral_congr_ae <| (complexKernel_ae_eq_complexKernelLp hD hUG hK hz y).mono
      fun x hx ↦ by dsimp only; rw [hx]
  rw [hcongr]
  exact hlint hR τ y

/-- Weighted `L²` complex-time heat kernel estimate (Bochner integral form for the pointwise kernel
`complexKernel`). -/
theorem integral_sq_complexKernel_mul_weight_le
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c κ : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P) (hκ : 0 ≤ κ) :
    ∃ C_κ > 0, ∀ {R : ℝ} (hR : 0 < R) (τ : ℝ) (y : Y),
      let z : ℂ := ((1 : ℂ) + (τ : ℂ) * Complex.I) * ((R⁻¹ : ℝ) : ℂ)
      have hz : 0 < z.re := by simp [z, hR]
      ∫ x, ‖complexKernel E hD hUG hK hz x y‖ ^ 2 * (1 + Real.sqrt R * dist x y) ^ κ ∂μ ≤
        C_κ * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹ * (1 + |τ|) ^ κ := by
  obtain ⟨C_κ, hCκ, hint⟩ := integral_sq_complexKernelLp_mul_weight_le hD hUG hK hCK hκ
  refine ⟨C_κ, hCκ, fun {R} hR τ y ↦ ?_⟩
  intro z hz
  have hcongr : ∫ x, ‖complexKernel E hD hUG hK hz x y‖ ^ 2 *
        (1 + Real.sqrt R * dist x y) ^ κ ∂μ =
      ∫ x, ‖(complexKernelLp E hD hUG hK hz y : Y → ℂ) x‖ ^ 2 *
        (1 + Real.sqrt R * dist x y) ^ κ ∂μ :=
    integral_congr_ae <| (complexKernel_ae_eq_complexKernelLp hD hUG hK hz y).mono
      fun x hx ↦ by dsimp only; rw [hx]
  rw [hcongr]
  exact hint hR τ y

end ComplexDecayAndS41

end MeasureTheory
