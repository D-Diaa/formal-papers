module

public import PaperLib.MeasureTheory.Function.NFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lieberman $(PC)$–$(QC)$ Orlicz Profiles and Nonlinear $g$-Laplacian Flux Vector Fields

Structural theory of Lieberman's primitive and quotient conditions $(PC)$–$(QC)$ for real-valued
Krasnosel'skii–Rutickii $N$-functions `G : ℝ → ℝ` with right-derivative density `g : ℝ → ℝ` and
exponents `0 < δ₀ ≤ g₀`, together with the associated nonlinear flux vector field
`orliczFlux g ξ = (g ‖ξ‖ / ‖ξ‖) • ξ` on real inner product spaces.

## Main declarations
* `PaperLib.MeasureTheory.IsLiebermanProfile`, `PaperLib.MeasureTheory.isLiebermanProfile_def`,
  `PaperLib.MeasureTheory.isLiebermanProfile_iff`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.map_zero_deriv`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.pos_of_pos`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.strictMonoOn_Ici`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.hasDerivAt_all`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.tendsto_deriv_atTop`.
* `PaperLib.MeasureTheory.IsLiebermanProfile.deriv_scaling_bounds`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.contDiff_one`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.contDiffOn_two_compl_zero`,
  `PaperLib.MeasureTheory.isLiebermanProfile_rpow_three_halves`,
  `PaperLib.MeasureTheory.not_contDiffAt_two_rpow_three_halves`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.mul_div_le_and_le_mul_div`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.hasScalingBounds`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.hasScalingBounds_nComplement`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.nComplement_deriv_eq`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.le_nComplement_deriv`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.nComplement_deriv_le`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.nComplement_one_le`.
* `PaperLib.MeasureTheory.IsLiebermanProfile.const_mul`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.comp_mul_right`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.add_smul`,
  `PaperLib.MeasureTheory.isLiebermanProfile_rpow`,
  `PaperLib.MeasureTheory.isLiebermanProfile_rpow_mul_log`,
  `PaperLib.MeasureTheory.twoSlopeDensity`, `PaperLib.MeasureTheory.twoSlopeNFunction`,
  `PaperLib.MeasureTheory.isLiebermanProfile_twoSlope`,
  `PaperLib.MeasureTheory.convexOn_Ici_twoSlopeDensity`,
  `PaperLib.MeasureTheory.twoSlopeDensity_lt_sq`.
* `PaperLib.MeasureTheory.orliczFlux`, `PaperLib.MeasureTheory.norm_orliczFlux`,
  `PaperLib.MeasureTheory.continuous_orliczFlux`,
  `PaperLib.MeasureTheory.memOrlicz_nComplement_orliczFlux`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.inner_orliczFlux_sub_nonneg`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.inner_orliczFlux_sub_pos`,
  `PaperLib.MeasureTheory.IsLiebermanProfile.inner_orliczFlux_sub_ge_of_one_le`,
  `PaperLib.MeasureTheory.not_exists_orliczFlux_coercivity_independent_of_g0`.
-/

public noncomputable section
open Filter MeasureTheory Set Topology intervalIntegral
open scoped ENNReal NNReal InnerProductSpace
namespace PaperLib.MeasureTheory

section BasicProperties

/-- A pair `(G, g)` of functions `ℝ → ℝ` with exponents `δ₀, g₀ : ℝ` is a *Lieberman $(PC)$–$(QC)$
profile* if `G` is a Krasnosel'skii–Rutickii $N$-function, `g` is continuous on `[0, ∞)` and $C^1$
on `(0, ∞)`, `G` has right derivative `g` on `[0, ∞)`, `0 < δ₀ ≤ g₀`, and
`δ₀ ≤ t * deriv g t / g t ≤ g₀` for all `t > 0`. -/
def IsLiebermanProfile (G g : ℝ → ℝ) (δ₀ g₀ : ℝ) : Prop :=
  IsNFunction G ∧ ContinuousOn g (Ici 0) ∧ ContDiffOn ℝ 1 g (Ioi 0) ∧
    (∀ t ≥ 0, HasDerivWithinAt G (g t) (Ici 0) t) ∧
    0 < δ₀ ∧ δ₀ ≤ g₀ ∧ ∀ t > 0, δ₀ ≤ t * deriv g t / g t ∧ t * deriv g t / g t ≤ g₀

theorem isLiebermanProfile_def (G g : ℝ → ℝ) (δ₀ g₀ : ℝ) :
    IsLiebermanProfile G g δ₀ g₀ =
      (IsNFunction G ∧ ContinuousOn g (Ici 0) ∧ ContDiffOn ℝ 1 g (Ioi 0) ∧
        (∀ t ≥ 0, HasDerivWithinAt G (g t) (Ici 0) t) ∧
        0 < δ₀ ∧ δ₀ ≤ g₀ ∧ ∀ t > 0, δ₀ ≤ t * deriv g t / g t ∧ t * deriv g t / g t ≤ g₀) := (rfl)

variable {G g : ℝ → ℝ} {δ₀ g₀ : ℝ}

theorem isLiebermanProfile_iff :
    IsLiebermanProfile G g δ₀ g₀ ↔
      IsNFunction G ∧ ContinuousOn g (Ici 0) ∧ ContDiffOn ℝ 1 g (Ioi 0) ∧
        (∀ t ≥ 0, HasDerivWithinAt G (g t) (Ici 0) t) ∧
        0 < δ₀ ∧ δ₀ ≤ g₀ ∧ ∀ t > 0, δ₀ ≤ t * deriv g t / g t ∧ t * deriv g t / g t ≤ g₀ := Iff.rfl

/-- Underlying $N$-function property of a Lieberman profile. -/
theorem IsLiebermanProfile.isNFunction (h : IsLiebermanProfile G g δ₀ g₀) : IsNFunction G := h.1

/-- Continuity of the derivative profile `g` on `[0, ∞)`. -/
theorem IsLiebermanProfile.continuousOn_deriv (h : IsLiebermanProfile G g δ₀ g₀) :
    ContinuousOn g (Ici 0) := h.2.1

/-- Continuous differentiability of `g` on `(0, ∞)`. -/
theorem IsLiebermanProfile.contDiffOn_deriv (h : IsLiebermanProfile G g δ₀ g₀) :
    ContDiffOn ℝ 1 g (Ioi 0) := h.2.2.1

/-- Primitive condition on `[0, ∞)`: `G` has derivative `g t` within `[0, ∞)` at every `t ≥ 0`. -/
theorem IsLiebermanProfile.hasDerivWithinAt (h : IsLiebermanProfile G g δ₀ g₀) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt G (g t) (Ici 0) t := h.2.2.2.1 t ht

/-- Strict positivity of the lower Lieberman exponent `δ₀`. -/
theorem IsLiebermanProfile.delta0_pos (h : IsLiebermanProfile G g δ₀ g₀) : 0 < δ₀ := h.2.2.2.2.1

/-- Ordering `δ₀ ≤ g₀` of the Lieberman exponents. -/
theorem IsLiebermanProfile.delta0_le_g0 (h : IsLiebermanProfile G g δ₀ g₀) : δ₀ ≤ g₀ :=
  h.2.2.2.2.2.1

/-- Strict positivity of the upper Lieberman exponent `g₀`. -/
theorem IsLiebermanProfile.g0_pos (h : IsLiebermanProfile G g δ₀ g₀) : 0 < g₀ :=
  lt_of_lt_of_le h.delta0_pos h.delta0_le_g0

/-- Two-sided Lieberman quotient condition on `(0, ∞)`. -/
theorem IsLiebermanProfile.quotient_bounds (h : IsLiebermanProfile G g δ₀ g₀) {t : ℝ} (ht : 0 < t) :
    δ₀ ≤ t * deriv g t / g t ∧ t * deriv g t / g t ≤ g₀ := h.2.2.2.2.2.2 t ht

/-- On `(0, ∞)`, `G` has classical two-sided derivative `g t`. -/
theorem IsLiebermanProfile.hasDerivAt_of_pos (h : IsLiebermanProfile G g δ₀ g₀) {t : ℝ}
    (ht : 0 < t) : HasDerivAt G (g t) t := (h.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- At `0`, the derivative density `g` vanishes (`g 0 = 0`). -/
theorem IsLiebermanProfile.map_zero_deriv (h : IsLiebermanProfile G g δ₀ g₀) : g 0 = 0 := by
  have h1 : Tendsto (slope G 0) (𝓝[>] 0) (𝓝 (g 0)) := by
    have hd := hasDerivWithinAt_iff_tendsto_slope.1 (h.hasDerivWithinAt le_rfl)
    rwa [show Ici (0 : ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, eq_comm]] at hd
  exact tendsto_nhds_unique h1 (h.isNFunction.tendsto_div_nhdsWithin_zero.congr'
    (eventually_nhdsWithin_of_forall fun _ _ ↦ by
      simp [slope, h.isNFunction.map_zero, div_eq_inv_mul]))

/-- At `0`, `G` is differentiable with derivative `0`. -/
theorem IsLiebermanProfile.hasDerivAt_zero (h : IsLiebermanProfile G g δ₀ g₀) :
    HasDerivAt G 0 0 := by
  have hright : HasDerivWithinAt G 0 (Ici 0) 0 := by
    simpa [h.map_zero_deriv] using h.hasDerivWithinAt le_rfl
  have hright' : HasDerivWithinAt G 0 (Ici 0) (-(0 : ℝ)) := by simpa using hright
  have hleft : HasDerivWithinAt G 0 (Iic 0) 0 := by
    have hc := hright'.comp (0 : ℝ) (hasDerivWithinAt_neg 0 (Iic 0))
      (fun x hx ↦ mem_Ici.2 (neg_nonneg.2 (mem_Iic.1 hx)))
    rw [show G ∘ Neg.neg = G from funext h.isNFunction.map_neg] at hc; simpa using hc
  have hunion := hright.union hleft
  rwa [show Ici (0 : ℝ) ∪ Iic 0 = univ by ext x; simp, hasDerivWithinAt_univ] at hunion

/-- Global differentiability of `G` on `ℝ`, with odd derivative agreeing with `g` on `[0, ∞)`. -/
theorem IsLiebermanProfile.hasDerivAt_all (h : IsLiebermanProfile G g δ₀ g₀) (t : ℝ) :
    HasDerivAt G (if 0 ≤ t then g t else -g (-t)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [ite_eq_right_iff.2 fun hle ↦ (not_le.2 ht hle).elim]
    have hc := (h.hasDerivAt_of_pos (neg_pos.2 ht)).comp t (hasDerivAt_neg t)
    rw [show G ∘ Neg.neg = G from funext h.isNFunction.map_neg] at hc; simpa using hc
  · simpa [h.map_zero_deriv] using h.hasDerivAt_zero
  · rw [ite_eq_left_iff.2 fun hle ↦ (hle ht.le).elim]; exact h.hasDerivAt_of_pos ht

private lemma IsLiebermanProfile.hasDerivAt_of_nonneg (h : IsLiebermanProfile G g δ₀ g₀) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivAt G (g t) t := by
  have hd := h.hasDerivAt_all t; rwa [ite_eq_left_iff.2 fun hle ↦ (hle ht).elim] at hd

private lemma IsLiebermanProfile.differentiableAt_deriv_of_pos (h : IsLiebermanProfile G g δ₀ g₀)
    {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ g t :=
  (h.contDiffOn_deriv.contDiffAt (Ioi_mem_nhds ht)).differentiableAt one_ne_zero

/-- Convexity upper bound `G t ≤ t * g t` for every `t ≥ 0`. -/
theorem IsLiebermanProfile.le_mul_deriv (h : IsLiebermanProfile G g δ₀ g₀) {t : ℝ} (ht : 0 ≤ t) :
    G t ≤ t * g t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp [h.isNFunction.map_zero]
  have hslope := h.isNFunction.convexOn.slope_le_of_hasDerivAt (mem_univ (0 : ℝ))
    (mem_univ t) ht_pos (h.hasDerivAt_of_pos ht_pos)
  rw [slope_def_field, h.isNFunction.map_zero, sub_zero, sub_zero, div_le_iff₀ ht_pos] at hslope
  linarith

/-- For every `t > 0`, `g t` is strictly positive. -/
theorem IsLiebermanProfile.pos_of_pos (h : IsLiebermanProfile G g δ₀ g₀) {t : ℝ} (ht : 0 < t) :
    0 < g t := pos_of_mul_pos_right
  (lt_of_lt_of_le (h.isNFunction.pos_of_ne_zero ht.ne') (h.le_mul_deriv ht.le)) ht.le

/-- For every `t ≥ 0`, `g t` is nonnegative. -/
theorem IsLiebermanProfile.nonneg_of_nonneg (h : IsLiebermanProfile G g δ₀ g₀) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ g t := (eq_or_lt_of_le ht).elim (fun h0 ↦ by simp [← h0, h.map_zero_deriv])
  (fun hpos ↦ (h.pos_of_pos hpos).le)

private lemma IsLiebermanProfile.mul_deriv_bounds (h : IsLiebermanProfile G g δ₀ g₀) {t : ℝ}
    (ht : 0 < t) : δ₀ * g t ≤ t * deriv g t ∧ t * deriv g t ≤ g₀ * g t :=
  ⟨(le_div_iff₀ (h.pos_of_pos ht)).1 (h.quotient_bounds ht).1,
    (div_le_iff₀ (h.pos_of_pos ht)).1 (h.quotient_bounds ht).2⟩

/-- For every `t > 0`, `deriv g t` is strictly positive. -/
theorem IsLiebermanProfile.deriv_pos_of_pos (h : IsLiebermanProfile G g δ₀ g₀) {t : ℝ}
    (ht : 0 < t) : 0 < deriv g t := pos_of_mul_pos_right
  (lt_of_lt_of_le (mul_pos h.delta0_pos (h.pos_of_pos ht)) (h.mul_deriv_bounds ht).1) ht.le

/-- Strict monotonicity of the derivative density `g` on `[0, ∞)`. -/
theorem IsLiebermanProfile.strictMonoOn_Ici (h : IsLiebermanProfile G g δ₀ g₀) :
    StrictMonoOn g (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) h.continuousOn_deriv ?_
  rw [interior_Ici]; exact fun _ hx ↦ h.deriv_pos_of_pos hx

/-- Coercivity of the derivative density: `g t → +∞` as `t → +∞`. -/
theorem IsLiebermanProfile.tendsto_deriv_atTop (h : IsLiebermanProfile G g δ₀ g₀) :
    Tendsto g atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
    (div_le_iff₀ ht).2 (by rw [mul_comm]; exact h.le_mul_deriv ht.le))
    h.isNFunction.tendsto_div_atTop

end BasicProperties

section ScalingAndRegularity

private lemma hasScalingBounds_of_deriv_bounds {F f : ℝ → ℝ} {ℓ m : ℝ}
    (hF0 : F 0 = 0) (hℓ : 0 < ℓ) (hℓm : ℓ ≤ m) (hderiv : ∀ τ > 0, HasDerivAt F (f τ) τ)
    (hsim : ∀ τ > 0, ℓ * F τ ≤ τ * f τ ∧ τ * f τ ≤ m * F τ) : HasScalingBounds F ℓ m := by
  have hd_pow : ∀ (p : ℝ) {τ : ℝ}, 0 < τ →
      HasDerivAt (fun x ↦ F x * x ^ (-p)) (τ ^ (-p - 1) * (τ * f τ - p * F τ)) τ := by
    intro p τ hτ
    convert (hderiv τ hτ).mul (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hτ.ne')) using 1
    have hr : τ ^ (-p) = τ ^ (-p - 1) * τ := by rw [← Real.rpow_add_one hτ.ne']; ring_nf
    linear_combination -(f τ) * hr
  have hcont : ∀ p : ℝ, ContinuousOn (fun τ ↦ F τ * τ ^ (-p)) (Ioi 0) :=
    fun p _ hx ↦ (hd_pow p hx).continuousAt.continuousWithinAt
  have hdiff : ∀ p : ℝ, DifferentiableOn ℝ (fun τ ↦ F τ * τ ^ (-p)) (interior (Ioi 0)) := fun p ↦ by
    rw [interior_Ioi]; exact fun _ hx ↦ (hd_pow p hx).differentiableAt.differentiableWithinAt
  have hmon : MonotoneOn (fun τ ↦ F τ * τ ^ (-ℓ)) (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0) (hcont ℓ) (hdiff ℓ) (by
      rw [interior_Ioi]; intro x hx; rw [(hd_pow ℓ hx).deriv]
      exact mul_nonneg (Real.rpow_pos_of_pos hx _).le (sub_nonneg.2 (hsim x hx).1))
  have hant : AntitoneOn (fun τ ↦ F τ * τ ^ (-m)) (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0) (hcont m) (hdiff m) (by
      rw [interior_Ioi]; intro x hx; rw [(hd_pow m hx).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hx _).le
        (sub_nonpos.2 (hsim x hx).2))
  have hcancel : ∀ {ρ t p A B : ℝ}, 0 < ρ → 0 < t →
      (A * ρ ^ (-p) ≤ B * (ρ * t) ^ (-p) → t ^ p * A ≤ B) ∧
        (B * (ρ * t) ^ (-p) ≤ A * ρ ^ (-p) → B ≤ t ^ p * A) := by
    intro ρ t p A B hρ ht; have hρt := mul_pos hρ ht
    have h2 : ρ ^ (-p) * (ρ * t) ^ p = t ^ p := by
      rw [Real.mul_rpow hρ.le ht.le, ← mul_assoc, ← Real.rpow_add hρ, neg_add_cancel,
        Real.rpow_zero, one_mul]
    have h3 : (ρ * t) ^ (-p) * (ρ * t) ^ p = 1 := by
      rw [← Real.rpow_add hρt, neg_add_cancel, Real.rpow_zero]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩ <;>
    · have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hρt p).le
      rwa [mul_assoc A, h2, mul_assoc B, h3, mul_one, mul_comm A] at hm
  rw [hasScalingBounds_iff]; intro ρ hρ t ht
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos; · simp [hF0]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hF0, simonenkoLower_zero hℓ (lt_of_lt_of_le hℓ hℓm),
      simonenkoUpper_zero hℓ (lt_of_lt_of_le hℓ hℓm)]
  have hρt := mul_pos hρ_pos ht_pos
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [simonenkoLower_of_le_one hℓ hℓm ht ht1, simonenkoUpper_of_le_one hℓ hℓm ht ht1]
    have hle := mul_le_of_le_one_right hρ_pos.le ht1
    exact ⟨(hcancel hρ_pos ht_pos).1 (hant hρt hρ_pos hle),
      (hcancel hρ_pos ht_pos).2 (hmon hρt hρ_pos hle)⟩
  · rw [simonenkoLower_of_one_le hℓm ht1.le, simonenkoUpper_of_one_le hℓm ht1.le]
    have hle := le_mul_of_one_le_right hρ_pos.le ht1.le
    exact ⟨(hcancel hρ_pos ht_pos).1 (hmon hρ_pos hρt hle),
      (hcancel hρ_pos ht_pos).2 (hant hρ_pos hρt hle)⟩

variable {G g : ℝ → ℝ} {δ₀ g₀ : ℝ}

/-- Fukagai–Narukawa scaling bounds `HasScalingBounds g δ₀ g₀` on the derivative density `g`. -/
theorem IsLiebermanProfile.hasScalingBounds_deriv (h : IsLiebermanProfile G g δ₀ g₀) :
    HasScalingBounds g δ₀ g₀ :=
  hasScalingBounds_of_deriv_bounds h.map_zero_deriv h.delta0_pos h.delta0_le_g0
    (fun _ hτ ↦ (h.differentiableAt_deriv_of_pos hτ).hasDerivAt) (fun _ hτ ↦ h.mul_deriv_bounds hτ)

/-- Derivative scaling inequalities: for all `s ≥ 0` and `t ≥ 0`,
`simonenkoLower δ₀ g₀ s * g t ≤ g (s * t) ≤ simonenkoUpper δ₀ g₀ s * g t`. -/
theorem IsLiebermanProfile.deriv_scaling_bounds (h : IsLiebermanProfile G g δ₀ g₀) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    simonenkoLower δ₀ g₀ s * g t ≤ g (s * t) ∧ g (s * t) ≤ simonenkoUpper δ₀ g₀ s * g t := by
  rw [mul_comm s t]; exact hasScalingBounds_iff.1 h.hasScalingBounds_deriv t ht s hs

/-- Global $C^1$ regularity of `G` on `ℝ`. -/
theorem IsLiebermanProfile.contDiff_one (h : IsLiebermanProfile G g δ₀ g₀) : ContDiff ℝ 1 G := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (h.hasDerivAt_all t).differentiableAt, ?_⟩
  rw [show deriv G = fun t ↦ if 0 ≤ t then g t else -g (-t) from
    funext fun t ↦ (h.hasDerivAt_all t).deriv, ← continuousOn_univ,
    show (univ : Set ℝ) = Iic 0 ∪ Ici 0 by ext x; simp]
  refine ContinuousOn.union_of_isClosed ?_
    (h.continuousOn_deriv.congr fun x hx ↦ ite_eq_left_iff.2 fun hle ↦ (hle hx).elim)
    isClosed_Iic isClosed_Ici
  refine ((h.continuousOn_deriv.comp continuousOn_neg
    (fun x hx ↦ mem_Ici.2 (neg_nonneg.2 (mem_Iic.1 hx)))).neg).congr fun x hx ↦ ?_
  rcases eq_or_lt_of_le (mem_Iic.1 hx) with rfl | hx_neg
  · simp [h.map_zero_deriv]
  · simp [not_le.2 hx_neg]

/-- $C^2$ regularity of `G` on `(0, ∞)`. -/
theorem IsLiebermanProfile.contDiffOn_two_Ioi (h : IsLiebermanProfile G g δ₀ g₀) :
    ContDiffOn ℝ 2 G (Ioi 0) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun _ hx ↦ (h.hasDerivAt_of_pos hx).differentiableAt.differentiableWithinAt,
    by simp, h.contDiffOn_deriv.congr fun _ hx ↦ (h.hasDerivAt_of_pos hx).deriv⟩

/-- $C^2$ regularity of `G` on `ℝ \ {0}`. -/
theorem IsLiebermanProfile.contDiffOn_two_compl_zero (h : IsLiebermanProfile G g δ₀ g₀) :
    ContDiffOn ℝ 2 G ({0}ᶜ) := by
  rw [show ({0}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 by ext x; exact ne_iff_lt_or_gt]
  refine ContDiffOn.union_of_isOpen ?_ h.contDiffOn_two_Ioi isOpen_Iio isOpen_Ioi
  have hcomp : ContDiffOn ℝ 2 (G ∘ Neg.neg) (Iio 0) :=
    h.contDiffOn_two_Ioi.comp contDiff_neg.contDiffOn
      (fun _ hx ↦ mem_Ioi.2 (neg_pos.2 (mem_Iio.1 hx)))
  rwa [show G ∘ Neg.neg = G from funext h.isNFunction.map_neg] at hcomp

/-- Two-sided comparability between `G t` and `t * g t`: for every `t ≥ 0`,
`t * g t / (1 + g₀) ≤ G t ≤ t * g t / (1 + δ₀)`. -/
theorem IsLiebermanProfile.mul_div_le_and_le_mul_div (h : IsLiebermanProfile G g δ₀ g₀) {t : ℝ}
    (ht : 0 ≤ t) : t * g t / (1 + g₀) ≤ G t ∧ G t ≤ t * g t / (1 + δ₀) := by
  have h1δ : 0 < 1 + δ₀ := by linarith [h.delta0_pos]
  have h1g : 0 < 1 + g₀ := by linarith [h.g0_pos]
  have hd_tg : ∀ s > 0, HasDerivAt (fun x ↦ x * g x) (g s + s * deriv g s) s := fun s hs ↦ by
    convert (hasDerivAt_id' s).mul (h.differentiableAt_deriv_of_pos hs).hasDerivAt using 1; ring
  have hF₁ : MonotoneOn (fun s ↦ (1 + g₀) * G s - s * g s) (Ici 0) := by
    have hd : ∀ s > 0, HasDerivAt (fun x ↦ (1 + g₀) * G x - x * g x)
        (g₀ * g s - s * deriv g s) s := fun s hs ↦ by
      convert ((h.hasDerivAt_of_pos hs).const_mul (1 + g₀)).sub (hd_tg s hs) using 1; ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((h.isNFunction.continuous.continuousOn.const_mul _).sub
        (continuousOn_id.mul h.continuousOn_deriv))
      (by rw [interior_Ici]; exact fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]; intro s hs
    rw [(hd s hs).deriv]; exact sub_nonneg.2 (h.mul_deriv_bounds hs).2
  have hF₂ : MonotoneOn (fun s ↦ s * g s - (1 + δ₀) * G s) (Ici 0) := by
    have hd : ∀ s > 0, HasDerivAt (fun x ↦ x * g x - (1 + δ₀) * G x)
        (s * deriv g s - δ₀ * g s) s := fun s hs ↦ by
      convert (hd_tg s hs).sub ((h.hasDerivAt_of_pos hs).const_mul (1 + δ₀)) using 1; ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((continuousOn_id.mul h.continuousOn_deriv).sub
        (h.isNFunction.continuous.continuousOn.const_mul _))
      (by rw [interior_Ici]; exact fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]; intro s hs
    rw [(hd s hs).deriv]; exact sub_nonneg.2 (h.mul_deriv_bounds hs).1
  have hlo := hF₁ (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have hhi := hF₂ (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [h.isNFunction.map_zero, mul_zero, zero_mul, sub_zero] at hlo hhi
  exact ⟨(div_le_iff₀ h1g).2 (by linarith), (le_div_iff₀ h1δ).2 (by linarith)⟩

/-- Exact Fukagai–Narukawa scaling bounds on `G` with exponents `(1 + δ₀, 1 + g₀)`. -/
theorem IsLiebermanProfile.hasScalingBounds (h : IsLiebermanProfile G g δ₀ g₀) :
    HasScalingBounds G (1 + δ₀) (1 + g₀) := by
  have h1δ : 0 < 1 + δ₀ := by linarith [h.delta0_pos]
  have h1g : 0 < 1 + g₀ := by linarith [h.g0_pos]
  refine hasScalingBounds_of_deriv_bounds h.isNFunction.map_zero h1δ
    (by linarith [h.delta0_le_g0]) (fun _ hτ ↦ h.hasDerivAt_of_pos hτ) fun τ hτ ↦ ?_
  obtain ⟨hlo, hhi⟩ := h.mul_div_le_and_le_mul_div hτ.le
  exact ⟨by linarith [(le_div_iff₀ h1δ).1 hhi], by linarith [(div_le_iff₀ h1g).1 hlo]⟩

/-- Weakened scaling bounds on `G` with `(1 + g₀)` prefactors. -/
theorem IsLiebermanProfile.scaling_bounds_div_mul (h : IsLiebermanProfile G g δ₀ g₀) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    simonenkoLower (1 + δ₀) (1 + g₀) s * (G t / (1 + g₀)) ≤ G (s * t) ∧
      G (s * t) ≤ (1 + g₀) * simonenkoUpper (1 + δ₀) (1 + g₀) s * G t := by
  rw [mul_comm s t]
  obtain ⟨hlo, hhi⟩ := hasScalingBounds_iff.1 h.hasScalingBounds t ht s hs
  have h1g : 1 ≤ 1 + g₀ := by linarith [h.g0_pos]
  have hGt : 0 ≤ G t := h.isNFunction.nonneg t
  exact ⟨(mul_le_mul_of_nonneg_left (div_le_self hGt h1g)
    (simonenkoLower_nonneg _ _ hs)).trans hlo, hhi.trans (by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg (simonenkoUpper_nonneg _ _ hs) hGt) h1g)⟩

/-- Every Lieberman profile satisfies the global `Δ₂` condition. -/
theorem IsLiebermanProfile.satisfiesDelta2 (h : IsLiebermanProfile G g δ₀ g₀) :
    SatisfiesDelta2 (toYoungFunction G) :=
  h.hasScalingBounds.satisfiesDelta2 h.isNFunction (by linarith [h.delta0_le_g0])

/-- Subadditivity-up-to-constant inequality: `G (a + b) ≤ 2 ^ g₀ * (G a + G b)` for
`a, b ≥ 0`. -/
theorem IsLiebermanProfile.apply_add_le (h : IsLiebermanProfile G g δ₀ g₀) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : G (a + b) ≤ 2 ^ g₀ * (G a + G b) := by
  have hsc := (hasScalingBounds_iff.1 h.hasScalingBounds _
    (by positivity : 0 ≤ (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) 2 zero_le_two).2
  rw [show ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) * 2 = a + b by ring,
    simonenkoUpper_of_one_le (by linarith [h.delta0_le_g0]) one_le_two,
    Real.rpow_one_add' zero_le_two (by linarith [h.g0_pos])] at hsc
  have hconv := h.isNFunction.convexOn.2 (mem_univ a) (mem_univ b)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  linarith [mul_le_mul_of_nonneg_left hconv
    (mul_nonneg zero_le_two (Real.rpow_pos_of_pos zero_lt_two g₀).le)]

/-- Weakened subadditivity bound: `G (a + b) ≤ 2 ^ g₀ * (1 + g₀) * (G a + G b)` for
`a, b ≥ 0`. -/
theorem IsLiebermanProfile.apply_add_le_mul_one_add (h : IsLiebermanProfile G g δ₀ g₀) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : G (a + b) ≤ 2 ^ g₀ * (1 + g₀) * (G a + G b) := by
  have hnn : 0 ≤ 2 ^ g₀ * (G a + G b) := mul_nonneg (Real.rpow_pos_of_pos zero_lt_two g₀).le
    (add_nonneg (h.isNFunction.nonneg a) (h.isNFunction.nonneg b))
  have h1g : 1 ≤ 1 + g₀ := by linarith [h.g0_pos]
  exact (h.apply_add_le ha hb).trans (by nlinarith)

/-- **Complementary Fukagai–Narukawa scaling bounds** on `nComplement G` with exponents
`(1 + 1 / g₀, 1 + 1 / δ₀)`. -/
theorem IsLiebermanProfile.hasScalingBounds_nComplement (h : IsLiebermanProfile G g δ₀ g₀) :
    HasScalingBounds (nComplement G) (1 + 1 / g₀) (1 + 1 / δ₀) := by
  have hδ := h.delta0_pos; have hg := h.g0_pos
  have hc := h.hasScalingBounds.hasScalingBounds_nComplement h.isNFunction
    (by linarith) (by linarith [h.delta0_le_g0])
  rwa [show (1 + g₀) / (1 + g₀ - 1) = 1 + 1 / g₀ by field_simp [hg.ne']; ring,
    show (1 + δ₀) / (1 + δ₀ - 1) = 1 + 1 / δ₀ by field_simp [hδ.ne']; ring] at hc

/-- Global `Δ₂` condition for the Legendre–Fenchel complement `nComplement G`. -/
theorem IsLiebermanProfile.satisfiesDelta2_nComplement (h : IsLiebermanProfile G g δ₀ g₀) :
    SatisfiesDelta2 (toYoungFunction (nComplement G)) :=
  h.hasScalingBounds_nComplement.satisfiesDelta2 h.isNFunction.nComplement
    (by linarith [one_div_le_one_div_of_le h.delta0_pos h.delta0_le_g0])

/-- **Legendre–Fenchel attainment identity**: `nComplement G (g t) = t * g t - G t` for `t ≥ 0`. -/
theorem IsLiebermanProfile.nComplement_deriv_eq (h : IsLiebermanProfile G g δ₀ g₀) {t : ℝ}
    (ht : 0 ≤ t) : nComplement G (g t) = t * g t - G t := by
  have hgnn := h.nonneg_of_nonneg ht; have hsub := h.isNFunction.sub_le_nComplement ht (g t)
  rw [abs_of_nonneg hgnn] at hsub; refine le_antisymm ?_ hsub; rw [nComplement_def]
  refine csSup_le ⟨0, 0, le_rfl, by simp [h.isNFunction.map_zero]⟩ ?_
  rintro _ ⟨u, _, rfl⟩; rw [abs_of_nonneg hgnn]
  rcases lt_trichotomy u t with hut | rfl | htu
  · have hsl := h.isNFunction.convexOn.slope_le_of_hasDerivAt (mem_univ u) (mem_univ t) hut
      (h.hasDerivAt_of_nonneg ht)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hut)] at hsl; linarith
  · exact le_rfl
  · have hsl := h.isNFunction.convexOn.le_slope_of_hasDerivAt (mem_univ t) (mem_univ u) htu
      (h.hasDerivAt_of_nonneg ht)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 htu)] at hsl; linarith

/-- Lower complementary derivative bound: `δ₀ * G t ≤ nComplement G (g t)` for all `t ≥ 0`. -/
theorem IsLiebermanProfile.le_nComplement_deriv (h : IsLiebermanProfile G g δ₀ g₀) {t : ℝ}
    (ht : 0 ≤ t) : δ₀ * G t ≤ nComplement G (g t) := by
  rw [h.nComplement_deriv_eq ht]; have h1δ : 0 < 1 + δ₀ := by linarith [h.delta0_pos]
  linarith [(le_div_iff₀ h1δ).1 (h.mul_div_le_and_le_mul_div ht).2]

/-- Upper complementary derivative bound: `nComplement G (g t) ≤ g₀ * G t` for all `t ≥ 0`. -/
theorem IsLiebermanProfile.nComplement_deriv_le (h : IsLiebermanProfile G g δ₀ g₀) {t : ℝ}
    (ht : 0 ≤ t) : nComplement G (g t) ≤ g₀ * G t := by
  rw [h.nComplement_deriv_eq ht]; have h1g : 0 < 1 + g₀ := by linarith [h.g0_pos]
  linarith [(div_le_iff₀ h1g).1 (h.mul_div_le_and_le_mul_div ht).1]

/-- **Quantitative unit-scale complement bound**: `nComplement G 1` is explicitly controlled by
`(δ₀, g₀, G 1)` (with equality for all homogeneous power profiles `G(t) = |t|^p / p`). -/
theorem IsLiebermanProfile.nComplement_one_le (h : IsLiebermanProfile G g δ₀ g₀) :
    nComplement G 1 ≤
      g₀ * G 1 * simonenkoUpper (1 + 1 / g₀) (1 + 1 / δ₀) (1 / ((1 + δ₀) * G 1)) := by
  have hδ := h.delta0_pos; have hg := h.g0_pos
  have hg1_pos : 0 < g 1 := h.pos_of_pos zero_lt_one
  have hG1_pos : 0 < G 1 := h.isNFunction.pos_of_ne_zero one_ne_zero
  have h1δ_pos : 0 < 1 + δ₀ := by linarith
  have hg1_ge : (1 + δ₀) * G 1 ≤ g 1 := by
    have hhi := (h.mul_div_le_and_le_mul_div zero_le_one).2
    rw [one_mul, le_div_iff₀ h1δ_pos] at hhi; linarith
  have hinv_le : 1 / g 1 ≤ 1 / ((1 + δ₀) * G 1) :=
    one_div_le_one_div_of_le (mul_pos h1δ_pos hG1_pos) hg1_ge
  have hsc := (hasScalingBounds_iff.1 h.hasScalingBounds_nComplement (g 1) hg1_pos.le
    (1 / g 1) (by positivity)).2
  rw [mul_one_div_cancel hg1_pos.ne'] at hsc
  have hup_mono : simonenkoUpper (1 + 1 / g₀) (1 + 1 / δ₀) (1 / g 1) ≤
      simonenkoUpper (1 + 1 / g₀) (1 + 1 / δ₀) (1 / ((1 + δ₀) * G 1)) := by
    rw [simonenkoUpper_def, simonenkoUpper_def]
    exact max_le_max (Real.rpow_le_rpow (by positivity) hinv_le (by positivity))
      (Real.rpow_le_rpow (by positivity) hinv_le (by positivity))
  exact (hsc.trans (mul_le_mul hup_mono (h.nComplement_deriv_le zero_le_one)
    (h.isNFunction.nComplement_nonneg _) (simonenkoUpper_nonneg _ _ (by positivity)))).trans_eq
    (mul_comm _ _)

end ScalingAndRegularity

section ClosureAndExamples

/-- Closure of `IsLiebermanProfile` under positive scalar multiplication `(c • G, c • g)`. -/
theorem IsLiebermanProfile.const_mul {G g : ℝ → ℝ} {δ₀ g₀ c : ℝ}
    (h : IsLiebermanProfile G g δ₀ g₀) (hc : 0 < c) : IsLiebermanProfile (c • G) (c • g) δ₀ g₀ := by
  refine ⟨isNFunction_iff.2 ⟨fun t ↦ by simp [Pi.smul_apply, h.isNFunction.map_neg],
    h.isNFunction.convexOn.smul hc.le,
    fun t ↦ by simp [Pi.smul_apply, hc.ne', h.isNFunction.eq_zero_iff],
    by simpa [Pi.smul_apply, mul_div_assoc] using
      h.isNFunction.tendsto_div_nhdsWithin_zero.const_mul c,
    (Filter.Tendsto.const_mul_atTop hc h.isNFunction.tendsto_div_atTop).congr fun t ↦
      (mul_div_assoc c (G t) t).symm⟩,
    continuousOn_const.smul h.continuousOn_deriv, contDiffOn_const.smul h.contDiffOn_deriv,
    fun _ ht ↦ (h.hasDerivWithinAt ht).const_mul c, h.delta0_pos, h.delta0_le_g0, fun t ht ↦ ?_⟩
  have hd : HasDerivAt (c • g) (c * deriv g t) t :=
    (h.differentiableAt_deriv_of_pos ht).hasDerivAt.const_mul c
  rw [hd.deriv, Pi.smul_apply, smul_eq_mul,
    show t * (c * deriv g t) / (c * g t) = t * deriv g t / g t by field_simp [hc.ne']]
  exact h.quotient_bounds ht

/-- Closure of `IsLiebermanProfile` under positive argument rescaling `t ↦ G (r * t)`. -/
theorem IsLiebermanProfile.comp_mul_right {G g : ℝ → ℝ} {δ₀ g₀ r : ℝ}
    (h : IsLiebermanProfile G g δ₀ g₀) (hr : 0 < r) :
    IsLiebermanProfile (fun t ↦ G (r * t)) (fun t ↦ r * g (r * t)) δ₀ g₀ := by
  have hc_mul : Continuous (fun t : ℝ ↦ r * t) := continuous_const.mul continuous_id
  have ht0 : Tendsto (fun t : ℝ ↦ r * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (hc_mul.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ ht ↦ mem_Ioi.2 (mul_pos hr ht))
  have hN : IsNFunction (fun t ↦ G (r * t)) := isNFunction_iff.2
    ⟨fun _ ↦ by simp [mul_neg, h.isNFunction.map_neg],
      h.isNFunction.convexOn.comp_linearMap (LinearMap.mulLeft ℝ r),
      fun _ ↦ by simp [h.isNFunction.eq_zero_iff, hr.ne'],
      by have hc := (h.isNFunction.tendsto_div_nhdsWithin_zero.comp ht0).const_mul r
         rw [mul_zero] at hc
         exact hc.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by
           dsimp; field_simp [hr.ne', (ne_of_gt ht)]),
      (Filter.Tendsto.const_mul_atTop hr (h.isNFunction.tendsto_div_atTop.comp
        (Filter.Tendsto.const_mul_atTop hr tendsto_id))).congr'
        ((eventually_gt_atTop 0).mono fun t ht ↦ by dsimp; field_simp [hr.ne', ht.ne'])⟩
  refine ⟨hN, continuousOn_const.mul (h.continuousOn_deriv.comp hc_mul.continuousOn
      fun _ ht ↦ mem_Ici.2 (mul_nonneg hr.le (mem_Ici.1 ht))),
    contDiffOn_const.mul (h.contDiffOn_deriv.comp (contDiffOn_const.mul contDiffOn_id)
      fun _ ht ↦ mem_Ioi.2 (mul_pos hr (mem_Ioi.1 ht))),
    fun t ht ↦ ?_, h.delta0_pos, h.delta0_le_g0, fun t ht ↦ ?_⟩
  · have hlin : HasDerivWithinAt (fun x ↦ r * x) r (Ici 0) t :=
      ((hasDerivWithinAt_id t (Ici 0)).const_mul r).congr_deriv (mul_one r)
    exact ((h.hasDerivWithinAt (mul_nonneg hr.le ht)).comp t hlin
      (fun _ hx ↦ mem_Ici.2 (mul_nonneg hr.le (mem_Ici.1 hx)))).congr_deriv (mul_comm _ _)
  · have hrt : 0 < r * t := mul_pos hr ht
    have h1 : HasDerivAt (fun x ↦ r * x) r t := by
      convert (hasDerivAt_id' t).const_mul r using 1; ring
    have hd : HasDerivAt (fun x ↦ r * g (r * x)) (r * (deriv g (r * t) * r)) t :=
      (((h.differentiableAt_deriv_of_pos hrt).hasDerivAt).comp t h1).const_mul r
    rw [hd.deriv, show t * (r * (deriv g (r * t) * r)) / (r * g (r * t)) =
      (r * t) * deriv g (r * t) / g (r * t) by field_simp [hr.ne']]
    exact h.quotient_bounds hrt

/-- Closure of `IsLiebermanProfile` under addition `(G₁ + G₂, g₁ + g₂)` with exponents
`(min δ₁ δ₂, max g₁₀ g₂₀)`. -/
theorem IsLiebermanProfile.add {G₁ g₁ G₂ g₂ : ℝ → ℝ} {δ₁ g₁₀ δ₂ g₂₀ : ℝ}
    (h₁ : IsLiebermanProfile G₁ g₁ δ₁ g₁₀) (h₂ : IsLiebermanProfile G₂ g₂ δ₂ g₂₀) :
    IsLiebermanProfile (G₁ + G₂) (g₁ + g₂) (min δ₁ δ₂) (max g₁₀ g₂₀) := by
  have hz : Tendsto (fun t ↦ (G₁ + G₂) t / t) (𝓝[>] 0) (𝓝 0) := by
    simpa [add_div] using
      h₁.isNFunction.tendsto_div_nhdsWithin_zero.add h₂.isNFunction.tendsto_div_nhdsWithin_zero
  have htop : Tendsto (fun t ↦ (G₁ + G₂) t / t) atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      simp only [Pi.add_apply, add_div]
      exact le_add_of_nonneg_right (div_nonneg (h₂.isNFunction.nonneg t) ht.le))
      h₁.isNFunction.tendsto_div_atTop
  have hN : IsNFunction (G₁ + G₂) := isNFunction_iff.2
    ⟨fun _ ↦ by simp [h₁.isNFunction.map_neg, h₂.isNFunction.map_neg],
      h₁.isNFunction.convexOn.add h₂.isNFunction.convexOn, fun t ↦ ⟨fun h0 ↦
        h₁.isNFunction.eq_zero_iff.1 (le_antisymm
          (by simp only [Pi.add_apply] at h0; linarith [h₂.isNFunction.nonneg t])
          (h₁.isNFunction.nonneg t)),
        fun ht ↦ by simp [ht, h₁.isNFunction.map_zero, h₂.isNFunction.map_zero]⟩, hz, htop⟩
  refine ⟨hN, h₁.continuousOn_deriv.add h₂.continuousOn_deriv,
    h₁.contDiffOn_deriv.add h₂.contDiffOn_deriv,
    fun _ ht ↦ (h₁.hasDerivWithinAt ht).add (h₂.hasDerivWithinAt ht),
    lt_min h₁.delta0_pos h₂.delta0_pos,
    (min_le_left _ _).trans (h₁.delta0_le_g0.trans (le_max_left _ _)), fun t ht ↦ ?_⟩
  have hd : deriv (g₁ + g₂) t = deriv g₁ t + deriv g₂ t :=
    ((h₁.differentiableAt_deriv_of_pos ht).hasDerivAt.add
      (h₂.differentiableAt_deriv_of_pos ht).hasDerivAt).deriv
  have hg₁ := h₁.pos_of_pos ht; have hg₂ := h₂.pos_of_pos ht
  have hg_sum : 0 < g₁ t + g₂ t := add_pos hg₁ hg₂
  obtain ⟨hlo₁, hhi₁⟩ := h₁.mul_deriv_bounds ht; obtain ⟨hlo₂, hhi₂⟩ := h₂.mul_deriv_bounds ht
  rw [hd, Pi.add_apply, le_div_iff₀ hg_sum, div_le_iff₀ hg_sum]
  exact ⟨by nlinarith [min_le_left δ₁ δ₂, min_le_right δ₁ δ₂],
    by nlinarith [le_max_left g₁₀ g₂₀, le_max_right g₁₀ g₂₀]⟩

/-- Closure of `IsLiebermanProfile` under positive linear combinations
`(a • G₁ + b • G₂, a • g₁ + b • g₂)`. -/
theorem IsLiebermanProfile.add_smul {G₁ g₁ G₂ g₂ : ℝ → ℝ} {δ₁ g₁₀ δ₂ g₂₀ a b : ℝ}
    (h₁ : IsLiebermanProfile G₁ g₁ δ₁ g₁₀) (h₂ : IsLiebermanProfile G₂ g₂ δ₂ g₂₀)
    (ha : 0 < a) (hb : 0 < b) :
    IsLiebermanProfile (a • G₁ + b • G₂) (a • g₁ + b • g₂) (min δ₁ δ₂) (max g₁₀ g₂₀) :=
  (h₁.const_mul ha).add (h₂.const_mul hb)

/-- **Homogeneous $p$-Laplacian Lieberman profile**: for `p > 1`, `G(t) = |t| ^ p / p` and
`g(t) = |t| ^ (p - 1)` satisfy `IsLiebermanProfile` with sharp indices `δ₀ = g₀ = p - 1`. -/
theorem isLiebermanProfile_rpow {p : ℝ} (hp : 1 < p) :
    IsLiebermanProfile (fun t ↦ |t| ^ p / p) (fun t ↦ |t| ^ (p - 1)) (p - 1) (p - 1) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  refine ⟨isNFunction_rpow_div hp,
    (Continuous.rpow_const continuous_abs fun _ ↦ Or.inr hp1.le).continuousOn,
    (contDiffOn_id.rpow_const_of_ne fun _ hx ↦ (mem_Ioi.1 hx).ne').congr
      (fun _ hx ↦ by rw [abs_of_pos (mem_Ioi.1 hx)]; rfl),
    fun t ht ↦ ?_, hp1, le_rfl, fun t ht ↦ ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ s ^ p / p) (t ^ (p - 1)) t := by
      convert (Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inr hp.le)).div_const p using 1
      field_simp [hp0]
    exact (hd.hasDerivWithinAt.congr (fun s hs ↦ by rw [abs_of_nonneg (mem_Ici.1 hs)])
      (by rw [abs_of_nonneg ht])).congr_deriv (by dsimp only; rw [abs_of_nonneg ht])
  · have heq : (fun s : ℝ ↦ |s| ^ (p - 1)) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ (p - 1) :=
      Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ by dsimp only; rw [abs_of_pos hs]
    have hd : HasDerivAt (fun s : ℝ ↦ |s| ^ (p - 1)) ((p - 1) * t ^ (p - 2)) t := by
      have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := p - 1)
        (Or.inl ht.ne')).congr_of_eventuallyEq heq
      simpa [show p - 1 - 1 = p - 2 by ring] using h1
    dsimp only; rw [hd.deriv, abs_of_pos ht,
      show t * ((p - 1) * t ^ (p - 2)) = (p - 1) * t ^ (p - 1) by
        rw [mul_left_comm, ← Real.rpow_one_add' ht.le (by linarith),
          show 1 + (p - 2) = p - 1 by ring],
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos ht _).ne']
    exact ⟨le_rfl, le_rfl⟩

/-- For `p ≥ 2`, the power derivative density `t ↦ |t| ^ (p - 1)` is convex on `[0, ∞)`. -/
theorem convexOn_Ici_rpow_sub_one {p : ℝ} (hp : 2 ≤ p) :
    ConvexOn ℝ (Ici 0) (fun t : ℝ ↦ |t| ^ (p - 1)) :=
  (convexOn_rpow (by linarith : 1 ≤ p - 1)).congr fun _ hx ↦ by
    dsimp only; rw [abs_of_nonneg (mem_Ici.1 hx)]

/-- Sharpness benchmark for $C^2$ regularity at `0`: `G(t) = (2 / 3) * |t| ^ (3 / 2)` and
`g(t) = |t| ^ (1 / 2)` form a Lieberman profile with `δ₀ = g₀ = 1 / 2`. -/
theorem isLiebermanProfile_rpow_three_halves :
    IsLiebermanProfile (fun t ↦ (2 / 3 : ℝ) * |t| ^ (3 / 2 : ℝ))
      (fun t ↦ |t| ^ (1 / 2 : ℝ)) (1 / 2) (1 / 2) := by
  convert isLiebermanProfile_rpow (p := 3 / 2) (by norm_num) using 2 <;> norm_num
  ring

/-- **Failure of $C^2$ regularity at `0`**: the Lieberman profile
`t ↦ (2 / 3) * |t| ^ (3 / 2)` is not $C^2$ at `0`, showing that `contDiffOn_two_compl_zero`
cannot be strengthened to `ContDiff ℝ 2 G`. -/
theorem not_contDiffAt_two_rpow_three_halves :
    ¬ ContDiffAt ℝ 2 (fun t : ℝ ↦ (2 / 3 : ℝ) * |t| ^ (3 / 2 : ℝ)) 0 := by
  intro hcont
  set F : ℝ → ℝ := fun t ↦ (2 / 3 : ℝ) * |t| ^ (3 / 2 : ℝ)
  have hd : DifferentiableAt ℝ (deriv F) 0 :=
    (hcont.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsl : Tendsto (slope (deriv F) 0) (𝓝[>] 0) (𝓝 (deriv (deriv F) 0)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd.hasDerivAt.hasDerivWithinAt
  have hdF0 : deriv F 0 = 0 := isLiebermanProfile_rpow_three_halves.hasDerivAt_zero.deriv
  have hdF_pos : ∀ {t : ℝ}, 0 < t → deriv F t = t ^ (1 / 2 : ℝ) := fun {t} ht ↦ by
    have h1 := (isLiebermanProfile_rpow_three_halves.hasDerivAt_of_pos ht).deriv
    rwa [abs_of_pos ht] at h1
  let xSeq : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) ^ 2
  have hx_pos : ∀ n, 0 < xSeq n := fun _ ↦ by dsimp [xSeq]; positivity
  have hx_tend : Tendsto xSeq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [xSeq] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)
      (Eventually.of_forall fun n ↦ mem_Ioi.2 (hx_pos n))
  have hcomp : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop (𝓝 (deriv (deriv F) 0)) :=
    (hsl.comp hx_tend).congr fun n ↦ by
      dsimp [slope]; rw [sub_zero, hdF0, sub_zero, hdF_pos (hx_pos n)]
      have hn : 0 < (n : ℝ) + 1 := by positivity
      have hsqrt : xSeq n ^ (1 / 2 : ℝ) = 1 / ((n : ℝ) + 1) := by
        dsimp [xSeq]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hsqrt]; dsimp [xSeq]; field_simp [hn.ne']
  exact not_tendsto_nhds_of_tendsto_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) _ hcomp

/-- **Logarithmic Lieberman profile**: for `a > 0`, `b > 0`, and `c ≥ 1`,
`g(t) = |t| ^ a * log (b * |t| + c)` and `G(t) = ∫ s in 0..|t|, s ^ a * log (b * s + c)`
satisfy `IsLiebermanProfile` with exponents `δ₀ = a` and `g₀ = a + 1`. -/
theorem isLiebermanProfile_rpow_mul_log {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 1 ≤ c) :
    IsLiebermanProfile (fun t ↦ ∫ s in (0 : ℝ)..|t|, s ^ a * Real.log (b * s + c))
      (fun t ↦ |t| ^ a * Real.log (b * |t| + c)) a (a + 1) := by
  let ϕ : ℝ → ℝ := fun s ↦ s ^ (a - 1) * Real.log (b * s + c)
  have hmul_ϕ : ∀ {s : ℝ}, 0 ≤ s → s * ϕ s = s ^ a * Real.log (b * s + c) := fun {s} hs ↦
    (eq_or_lt_of_le hs).elim (fun h0 ↦ by simp [← h0, Real.zero_rpow ha.ne'])
      fun hs_pos ↦ by dsimp [ϕ]; rw [← mul_assoc, ← Real.rpow_one_add' hs_pos.le (by linarith),
        add_sub_cancel]
  have hG_eq : (fun t ↦ ∫ s in (0 : ℝ)..|t|, s ^ a * Real.log (b * s + c)) =
      nFunctionOfDensity ϕ := funext fun t ↦ by
    rw [nFunctionOfDensity_def]
    exact integral_congr fun s hs ↦
      (hmul_ϕ (by rw [uIcc_of_le (abs_nonneg t)] at hs; exact hs.1)).symm
  have hcont_g : Continuous (fun t : ℝ ↦ |t| ^ a * Real.log (b * |t| + c)) :=
    (Continuous.rpow_const continuous_abs fun _ ↦ Or.inr ha.le).mul
      (Continuous.log (by fun_prop : Continuous fun s : ℝ ↦ b * |s| + c)
        fun s ↦ (by positivity : 0 < b * |s| + c).ne')
  have hϕ : IsNFunctionDensity ϕ := isNFunctionDensity_iff.2
    ⟨(ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (mem_Ioi.1 hx).ne').mul
      ((Continuous.continuousOn (by fun_prop : Continuous fun s : ℝ ↦ b * s + c)).log
        fun s hs ↦ (by nlinarith [mem_Ioi.1 hs] : 0 < b * s + c).ne'),
      fun s hs ↦ mul_pos (Real.rpow_pos_of_pos hs _) (Real.log_pos (by nlinarith : 1 < b * s + c)),
      fun x hx y hy hxy ↦ by
        dsimp; rw [hmul_ϕ (mem_Ioi.1 hx).le, hmul_ϕ (mem_Ioi.1 hy).le]
        exact mul_le_mul (Real.rpow_le_rpow (mem_Ioi.1 hx).le hxy ha.le)
          (Real.log_le_log (by nlinarith [mem_Ioi.1 hx]) (by nlinarith))
          (Real.log_nonneg (by nlinarith [mem_Ioi.1 hx])) (Real.rpow_nonneg (mem_Ioi.1 hy).le _),
      ((by simpa [Real.zero_rpow ha.ne'] using (hcont_g.tendsto 0).mono_left nhdsWithin_le_nhds :
        Tendsto (fun s : ℝ ↦ |s| ^ a * Real.log (b * |s| + c)) (𝓝[>] 0) (𝓝 0))).congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ by dsimp; rw [abs_of_pos hs, hmul_ϕ hs.le]),
      (Tendsto.atTop_mul_atTop₀ (tendsto_rpow_atTop ha) (Real.tendsto_log_atTop.comp
        ((Filter.Tendsto.const_mul_atTop hb tendsto_id).atTop_add tendsto_const_nhds))).congr'
        ((eventually_gt_atTop 0).mono fun _ hs ↦ (hmul_ϕ hs.le).symm)⟩
  have hcd_g : ContDiffOn ℝ 1 (fun t : ℝ ↦ |t| ^ a * Real.log (b * |t| + c)) (Ioi 0) :=
    ((contDiffOn_id.rpow_const_of_ne fun _ hx ↦ (mem_Ioi.1 hx).ne').mul
      (((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).log fun x hx ↦
        (by nlinarith [mem_Ioi.1 hx] : 0 < b * x + c).ne')).congr
      fun _ hx ↦ by rw [abs_of_pos (mem_Ioi.1 hx)]; rfl
  rw [hG_eq]
  refine ⟨hϕ.isNFunction, hcont_g.continuousOn, hcd_g, fun t ht ↦ ?_, ha, by linarith,
    fun t ht ↦ ?_⟩
  · convert (hϕ.hasDerivAt_all t).hasDerivWithinAt (s := Ici 0) using 1
    dsimp only; rw [abs_of_nonneg ht, hmul_ϕ ht]
  · have hbt1 : 1 < b * t + c := by nlinarith
    have hbt0 : 0 < b * t + c := lt_trans zero_lt_one hbt1
    have hlog_pos : 0 < Real.log (b * t + c) := Real.log_pos hbt1
    have heq : (fun s : ℝ ↦ |s| ^ a * Real.log (b * |s| + c)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ s ^ a * Real.log (b * s + c) :=
      Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ by dsimp only; rw [abs_of_pos hs]
    have hd : HasDerivAt (fun s : ℝ ↦ |s| ^ a * Real.log (b * |s| + c))
        (a * t ^ (a - 1) * Real.log (b * t + c) + t ^ a * (b / (b * t + c))) t := by
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (b * s + c)) (b / (b * t + c)) t := by
        simpa [mul_one, add_zero] using (((hasDerivAt_id' t).const_mul b).add_const c).log hbt0.ne'
      exact ((Real.hasDerivAt_rpow_const (x := t) (p := a) (Or.inl ht.ne')).mul
        hlog).congr_of_eventuallyEq heq
    have hta : 0 < t ^ a := Real.rpow_pos_of_pos ht a
    have hr : t * (a * t ^ (a - 1)) = a * t ^ a := by
      rw [mul_left_comm, ← Real.rpow_one_add' ht.le (by linarith), add_sub_cancel]
    dsimp only; rw [hd.deriv, abs_of_pos ht,
      show t * (a * t ^ (a - 1) * Real.log (b * t + c) + t ^ a * (b / (b * t + c))) /
          (t ^ a * Real.log (b * t + c)) = a + b * t / (b * t + c) / Real.log (b * t + c) by
        calc _ = (t * (a * t ^ (a - 1)) * Real.log (b * t + c) + t ^ a * (b * t / (b * t + c))) /
              (t ^ a * Real.log (b * t + c)) := by ring
          _ = _ := by rw [hr]; field_simp [hta.ne', hlog_pos.ne']]
    refine ⟨by linarith [show 0 ≤ b * t / (b * t + c) / Real.log (b * t + c) by positivity], ?_⟩
    have hexp := Real.add_one_le_exp (-Real.log (b * t + c))
    rw [Real.exp_neg, Real.exp_log hbt0] at hexp
    have hlog_ge : b * t / (b * t + c) ≤ Real.log (b * t + c) :=
      (by gcongr; linarith : b * t / (b * t + c) ≤ (b * t + c - 1) / (b * t + c)).trans
        (by rw [show (b * t + c - 1) / (b * t + c) = 1 - (b * t + c)⁻¹ by field_simp [hbt0.ne']]
            linarith)
    linarith [(div_le_one hlog_pos).2 hlog_ge]

/-- **Two-slope strictly convex benchmark derivative density**
`twoSlopeDensity t = |t| ^ 5 / (1 + |t| ^ 3)`, transitioning smoothly from degree-5 growth near `0`
(`g₀ = 5`) to quadratic growth near `∞` (`δ₀ = 2`). -/
def twoSlopeDensity (t : ℝ) : ℝ := |t| ^ 5 / (1 + |t| ^ 3)

theorem twoSlopeDensity_def (t : ℝ) : twoSlopeDensity t = |t| ^ 5 / (1 + |t| ^ 3) := (rfl)

@[simp, grind =] theorem twoSlopeDensity_zero : twoSlopeDensity 0 = 0 := by
  simp [twoSlopeDensity_def]

@[simp, grind =] theorem twoSlopeDensity_neg (t : ℝ) :
    twoSlopeDensity (-t) = twoSlopeDensity t := by simp [twoSlopeDensity_def]

@[simp, grind =] theorem twoSlopeDensity_abs (t : ℝ) :
    twoSlopeDensity |t| = twoSlopeDensity t := by simp [twoSlopeDensity_def]

theorem twoSlopeDensity_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    twoSlopeDensity t = t ^ 5 / (1 + t ^ 3) := by rw [twoSlopeDensity_def, abs_of_nonneg ht]

/-- **Two-slope benchmark $N$-function**
`twoSlopeNFunction t = ∫ s in 0..|t|, s ^ 5 / (1 + s ^ 3)`. -/
def twoSlopeNFunction (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..|t|, s ^ 5 / (1 + s ^ 3)

theorem twoSlopeNFunction_def (t : ℝ) :
    twoSlopeNFunction t = ∫ s in (0 : ℝ)..|t|, s ^ 5 / (1 + s ^ 3) := (rfl)

@[simp, grind =] theorem twoSlopeNFunction_zero : twoSlopeNFunction 0 = 0 := by
  simp [twoSlopeNFunction_def]

@[simp, grind =] theorem twoSlopeNFunction_neg (t : ℝ) :
    twoSlopeNFunction (-t) = twoSlopeNFunction t := by simp [twoSlopeNFunction_def]

@[simp, grind =] theorem twoSlopeNFunction_abs (t : ℝ) :
    twoSlopeNFunction |t| = twoSlopeNFunction t := by simp [twoSlopeNFunction_def]

theorem twoSlopeNFunction_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    twoSlopeNFunction t = ∫ s in (0 : ℝ)..t, s ^ 5 / (1 + s ^ 3) := by
  rw [twoSlopeNFunction_def, abs_of_nonneg ht]

private lemma hasDerivAt_twoSlope_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s ^ 5 / (1 + s ^ 3))
      ((5 * t ^ 4 + 2 * t ^ 7) / (1 + t ^ 3) ^ 2) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 5) (5 * t ^ 4) t := by simpa using hasDerivAt_pow 5 t
  have hd2 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 3) (3 * t ^ 2) t := by
    simpa using (hasDerivAt_pow 3 t).const_add 1
  convert hd1.div hd2 (by positivity) using 1; ring

private lemma continuous_twoSlopeDensity : Continuous twoSlopeDensity := by
  rw [show twoSlopeDensity = fun t : ℝ ↦ |t| ^ 5 / (1 + |t| ^ 3) from funext twoSlopeDensity_def]
  exact Continuous.div (by fun_prop) (by fun_prop) fun t ↦ (by positivity : 0 < 1 + |t| ^ 3).ne'

/-- **Strict subquadratic upper bound** `twoSlopeDensity t < t ^ 2` for every `t > 0`. -/
theorem twoSlopeDensity_lt_sq {t : ℝ} (ht : 0 < t) : twoSlopeDensity t < t ^ 2 := by
  rw [twoSlopeDensity_of_nonneg ht.le, div_lt_iff₀ (by positivity)]; linarith [sq_pos_of_pos ht]

/-- **Convexity of `twoSlopeDensity` on `[0, ∞)`** (verified via positivity of its second
derivative `(20 * t ^ 3 + 4 * t ^ 6 + 2 * t ^ 9) / (1 + t ^ 3) ^ 3` on `(0, ∞)`). -/
theorem convexOn_Ici_twoSlopeDensity : ConvexOn ℝ (Ici 0) twoSlopeDensity := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) continuous_twoSlopeDensity.continuousOn
    (f' := fun t ↦ (5 * t ^ 4 + 2 * t ^ 7) / (1 + t ^ 3) ^ 2)
    (f'' := fun t ↦ (20 * t ^ 3 + 4 * t ^ 6 + 2 * t ^ 9) / (1 + t ^ 3) ^ 3) ?_ ?_ ?_
  · rw [interior_Ici]; intro t ht
    have heq : EqOn twoSlopeDensity (fun s : ℝ ↦ s ^ 5 / (1 + s ^ 3)) (Ioi 0) :=
      fun _ hs ↦ twoSlopeDensity_of_nonneg (mem_Ioi.1 hs).le
    exact (hasDerivAt_twoSlope_pos ht).hasDerivWithinAt.congr heq (heq ht)
  · rw [interior_Ici]; intro t ht; rw [mem_Ioi] at ht
    have hnum : HasDerivAt (fun s : ℝ ↦ 5 * s ^ 4 + 2 * s ^ 7) (20 * t ^ 3 + 14 * t ^ 6) t := by
      convert ((hasDerivAt_pow 4 t).const_mul 5).add ((hasDerivAt_pow 7 t).const_mul 2) using 1
      ring
    have hden : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 3) ^ 2) (2 * (1 + t ^ 3) * (3 * t ^ 2)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 3) (3 * t ^ 2) t := by
        simpa using (hasDerivAt_pow 3 t).const_add 1
      convert h1.pow 2 using 1; ring
    have hq : HasDerivAt (fun s : ℝ ↦ (5 * s ^ 4 + 2 * s ^ 7) / (1 + s ^ 3) ^ 2)
        ((20 * t ^ 3 + 4 * t ^ 6 + 2 * t ^ 9) / (1 + t ^ 3) ^ 3) t := by
      convert hnum.div hden (by positivity) using 1
      have hpos : 1 + t ^ 3 ≠ 0 := by positivity
      field_simp [hpos]; ring
    exact hq.hasDerivWithinAt
  · rw [interior_Ici]; intro t ht; rw [mem_Ioi] at ht; positivity

/-- **`(twoSlopeNFunction, twoSlopeDensity)` is a Lieberman profile with exponents
`δ₀ = 2` and `g₀ = 5`.** -/
theorem isLiebermanProfile_twoSlope :
    IsLiebermanProfile twoSlopeNFunction twoSlopeDensity 2 5 := by
  let ϕ : ℝ → ℝ := fun s ↦ s ^ 4 / (1 + s ^ 3)
  have hmul_ϕ : ∀ s : ℝ, s * ϕ s = s ^ 5 / (1 + s ^ 3) := fun s ↦ by dsimp [ϕ]; ring
  have hG_eq : twoSlopeNFunction = nFunctionOfDensity ϕ := by
    ext t; simp [twoSlopeNFunction_def, nFunctionOfDensity_def, hmul_ϕ]
  have hϕ : IsNFunctionDensity ϕ := isNFunctionDensity_iff.2
    ⟨ContinuousOn.div (f := fun s : ℝ ↦ s ^ 4) (g := fun s : ℝ ↦ 1 + s ^ 3)
      (continuousOn_id.pow 4) (continuousOn_const.add (continuousOn_id.pow 3))
      fun s hs ↦ (by have : 0 < s := mem_Ioi.1 hs; positivity : 0 < 1 + s ^ 3).ne',
      fun _ hs ↦ by dsimp [ϕ]; positivity,
      (monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun _ hs ↦ (hasDerivAt_twoSlope_pos hs).continuousAt.continuousWithinAt)
        (by rw [interior_Ioi]; exact fun _ hs ↦
          (hasDerivAt_twoSlope_pos hs).differentiableAt.differentiableWithinAt)
        (by rw [interior_Ioi]; intro s hs
            have hp : 0 < s := hs; rw [(hasDerivAt_twoSlope_pos hp).deriv]; positivity)).congr
        fun s _ ↦ (hmul_ϕ s).symm,
      ((by simpa [twoSlopeDensity_zero] using
          (continuous_twoSlopeDensity.tendsto 0).mono_left nhdsWithin_le_nhds :
        Tendsto twoSlopeDensity (𝓝[>] 0) (𝓝 0))).congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ by
          rw [twoSlopeDensity_of_nonneg hs.le, ← hmul_ϕ s]),
      tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℝ)).mono fun s hs ↦ by
        dsimp; rw [hmul_ϕ s, le_div_iff₀ (by positivity)]
        nlinarith [one_le_pow₀ (n := 3) hs, sq_nonneg s])
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))⟩
  have hcd_g : ContDiffOn ℝ 1 twoSlopeDensity (Ioi 0) :=
    (ContDiffOn.div (f := fun s : ℝ ↦ s ^ 5) (g := fun s : ℝ ↦ 1 + s ^ 3)
      (contDiffOn_id.pow 5) (contDiffOn_const.add (contDiffOn_id.pow 3))
      fun s hs ↦ (by have : 0 < s := mem_Ioi.1 hs; positivity : 0 < 1 + s ^ 3).ne').congr
      fun _ hs ↦ twoSlopeDensity_of_nonneg (mem_Ioi.1 hs).le
  rw [hG_eq]
  refine ⟨hϕ.isNFunction, continuous_twoSlopeDensity.continuousOn, hcd_g, fun t ht ↦ ?_,
    by norm_num, by norm_num, fun t ht ↦ ?_⟩
  · convert (hϕ.hasDerivAt_all t).hasDerivWithinAt (s := Ici 0) using 1
    rw [abs_of_nonneg ht, hmul_ϕ t, twoSlopeDensity_of_nonneg ht]
  · have heq : twoSlopeDensity =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 5 / (1 + s ^ 3) :=
      Eventually.mono (Ioi_mem_nhds ht) fun _ hs ↦ twoSlopeDensity_of_nonneg hs.le
    rw [((hasDerivAt_twoSlope_pos ht).congr_of_eventuallyEq heq).deriv,
      twoSlopeDensity_of_nonneg ht.le]
    have ht5 : t ^ 5 ≠ 0 := pow_ne_zero 5 ht.ne'
    have hden : 1 + t ^ 3 ≠ 0 := by positivity
    rw [show t * ((5 * t ^ 4 + 2 * t ^ 7) / (1 + t ^ 3) ^ 2) / (t ^ 5 / (1 + t ^ 3)) =
      (5 + 2 * t ^ 3) / (1 + t ^ 3) by field_simp [ht.ne', ht5, hden],
      le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact ⟨by linarith [pow_pos ht 3], by linarith [pow_pos ht 3]⟩

/-- Negative sanity witness: the identically zero functions never form a Lieberman profile. -/
theorem not_isLiebermanProfile_zero (δ₀ g₀ : ℝ) : ¬ IsLiebermanProfile 0 0 δ₀ g₀ :=
  fun h ↦ not_isNFunction_zero h.isNFunction

end ClosureAndExamples

section OrliczFluxNormed

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Nonlinear $g$-Laplacian flux vector field** `orliczFlux g ξ = (g ‖ξ‖ / ‖ξ‖) • ξ`
(evaluating to `0` at `ξ = 0` via `• 0 = 0`). -/
def orliczFlux (g : ℝ → ℝ) (ξ : E) : E := (g ‖ξ‖ / ‖ξ‖) • ξ

theorem orliczFlux_def (g : ℝ → ℝ) (ξ : E) : orliczFlux g ξ = (g ‖ξ‖ / ‖ξ‖) • ξ := (rfl)

@[simp, grind =] theorem orliczFlux_zero (g : ℝ → ℝ) : orliczFlux g (0 : E) = 0 := by
  simp [orliczFlux_def]

@[simp, grind =] theorem orliczFlux_neg (g : ℝ → ℝ) (ξ : E) :
    orliczFlux g (-ξ) = -orliczFlux g ξ := by simp [orliczFlux_def]

/-- Norm identity `‖orliczFlux g ξ‖ = g ‖ξ‖` for any Lieberman profile `(G, g)`. -/
theorem norm_orliczFlux {G g : ℝ → ℝ} {δ₀ g₀ : ℝ} (h : IsLiebermanProfile G g δ₀ g₀) (ξ : E) :
    ‖orliczFlux g ξ‖ = g ‖ξ‖ := by
  rcases eq_or_ne ξ 0 with rfl | hξ; · simp [h.map_zero_deriv]
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  rw [orliczFlux_def, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (h.nonneg_of_nonneg hpos.le), abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne']

/-- Global continuity of the nonlinear flux map `orliczFlux g : E → E`. -/
theorem continuous_orliczFlux {G g : ℝ → ℝ} {δ₀ g₀ : ℝ} (h : IsLiebermanProfile G g δ₀ g₀) :
    Continuous (orliczFlux g : E → E) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, orliczFlux_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_orliczFlux h]
    have ht0 : Tendsto (fun ξ : E ↦ ‖ξ‖) (𝓝 0) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using continuous_norm.tendsto (0 : E))
        (Eventually.of_forall fun ξ ↦ mem_Ici.2 (norm_nonneg ξ))
    have hg0 := (h.continuousOn_deriv 0 (mem_Ici.2 le_rfl)).tendsto
    rw [h.map_zero_deriv] at hg0; exact hg0.comp ht0
  · have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    exact (((h.continuousOn_deriv.continuousAt (Ici_mem_nhds hpos)).comp
      continuous_norm.continuousAt).div continuous_norm.continuousAt hpos.ne').smul continuousAt_id

/-- **Nemytskii duality mapping into the complementary Orlicz space**: if `v ∈ L^G(μ)`, then
`x ↦ orliczFlux g (v x)` belongs to `L^{\tilde{G}}(μ)`. -/
theorem memOrlicz_nComplement_orliczFlux {G g : ℝ → ℝ} {δ₀ g₀ : ℝ}
    (h : IsLiebermanProfile G g δ₀ g₀) {v : α → E} {μ : Measure α}
    (hv : MemOrlicz (toYoungFunction G) v μ) :
    MemOrlicz (toYoungFunction (nComplement G)) (fun x ↦ orliczFlux g (v x)) μ := by
  have hv_mod : orliczModular (toYoungFunction G) v μ < ∞ :=
    ((memOrlicz_iff_orliczModular_lt_top h.isNFunction.isYoungFunction h.satisfiesDelta2).1 hv).2
  rw [memOrlicz_iff_orliczModular_lt_top h.isNFunction.nComplement.isYoungFunction
    h.satisfiesDelta2_nComplement]
  refine ⟨(continuous_orliczFlux h).comp_aestronglyMeasurable hv.aestronglyMeasurable, ?_⟩
  have hpt : ∀ x, toYoungFunction (nComplement G) ‖orliczFlux g (v x)‖₊ ≤
      ENNReal.ofReal g₀ * toYoungFunction G ‖v x‖₊ := fun x ↦ by
    simp only [toYoungFunction_apply, coe_nnNorm, norm_orliczFlux h]
    rw [← ENNReal.ofReal_mul h.g0_pos.le]
    exact ENNReal.ofReal_le_ofReal (h.nComplement_deriv_le (norm_nonneg _))
  calc orliczModular (toYoungFunction (nComplement G)) (fun x ↦ orliczFlux g (v x)) μ
      ≤ ∫⁻ x, ENNReal.ofReal g₀ * toYoungFunction G ‖v x‖₊ ∂μ := by
        rw [orliczModular_def]; exact lintegral_mono hpt
    _ = ENNReal.ofReal g₀ * orliczModular (toYoungFunction G) v μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, orliczModular_def]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv_mod

end OrliczFluxNormed

section OrliczFluxInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section FixedProfile
variable {G g : ℝ → ℝ} {δ₀ g₀ : ℝ}

private lemma inner_orliczFlux_sub_decomp (h : IsLiebermanProfile G g δ₀ g₀) (a b : E) :
    ⟪orliczFlux g a - orliczFlux g b, a - b⟫_ℝ =
      (g ‖a‖ - g ‖b‖) * (‖a‖ - ‖b‖) +
        (g ‖a‖ / ‖a‖ + g ‖b‖ / ‖b‖) * (‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ) := by
  have hsq : ∀ x : E, (g ‖x‖ / ‖x‖) * ⟪x, x⟫_ℝ = g ‖x‖ * ‖x‖ := fun x ↦ by
    rw [real_inner_self_eq_norm_sq]
    exact (eq_or_ne x 0).elim (fun h0 ↦ by simp [h0]) fun hx ↦ by field_simp [norm_ne_zero_iff.2 hx]
  have hmul : ∀ x y : E, (g ‖x‖ / ‖x‖) * (‖x‖ * ‖y‖) = g ‖x‖ * ‖y‖ := fun x y ↦
    (eq_or_ne x 0).elim (fun h0 ↦ by simp [h0, h.map_zero_deriv])
      fun hx ↦ by field_simp [norm_ne_zero_iff.2 hx]
  have h1 := hsq a; have h2 := hsq b; have h3 := hmul a b; have h4 := hmul b a
  simp only [orliczFlux_def, inner_sub_left, inner_sub_right, inner_smul_left,
    real_inner_comm b a, RCLike.conj_to_real]
  linear_combination h1 + h2 - h3 - h4

/-- **Monotonicity of `orliczFlux`**: `0 ≤ ⟪orliczFlux g a - orliczFlux g b, a - b⟫_ℝ` for all
`a, b : E`. -/
theorem IsLiebermanProfile.inner_orliczFlux_sub_nonneg (h : IsLiebermanProfile G g δ₀ g₀)
    (a b : E) : 0 ≤ ⟪orliczFlux g a - orliczFlux g b, a - b⟫_ℝ := by
  rw [inner_orliczFlux_sub_decomp h]
  refine add_nonneg ?_ (mul_nonneg (add_nonneg
    (div_nonneg (h.nonneg_of_nonneg (norm_nonneg a)) (norm_nonneg a))
    (div_nonneg (h.nonneg_of_nonneg (norm_nonneg b)) (norm_nonneg b)))
    (sub_nonneg.2 (real_inner_le_norm a b)))
  rcases le_total ‖b‖ ‖a‖ with hba | hab
  · exact mul_nonneg (sub_nonneg.2 (h.strictMonoOn_Ici.monotoneOn
      (mem_Ici.2 (norm_nonneg b)) (mem_Ici.2 (norm_nonneg a)) hba)) (sub_nonneg.2 hba)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (h.strictMonoOn_Ici.monotoneOn
      (mem_Ici.2 (norm_nonneg a)) (mem_Ici.2 (norm_nonneg b)) hab)) (sub_nonpos.2 hab)

/-- **Strict monotonicity of `orliczFlux`**: `0 < ⟪orliczFlux g a - orliczFlux g b, a - b⟫_ℝ`
whenever `a ≠ b`. -/
theorem IsLiebermanProfile.inner_orliczFlux_sub_pos (h : IsLiebermanProfile G g δ₀ g₀) {a b : E}
    (hab : a ≠ b) : 0 < ⟪orliczFlux g a - orliczFlux g b, a - b⟫_ℝ := by
  rw [inner_orliczFlux_sub_decomp h]
  have h2 : 0 ≤ (g ‖a‖ / ‖a‖ + g ‖b‖ / ‖b‖) * (‖a‖ * ‖b‖ - ⟪a, b⟫_ℝ) :=
    mul_nonneg (add_nonneg (div_nonneg (h.nonneg_of_nonneg (norm_nonneg a)) (norm_nonneg a))
      (div_nonneg (h.nonneg_of_nonneg (norm_nonneg b)) (norm_nonneg b)))
      (sub_nonneg.2 (real_inner_le_norm a b))
  rcases lt_trichotomy ‖a‖ ‖b‖ with hlt | heq | hgt
  · linarith [mul_pos_of_neg_of_neg (sub_neg.2 (h.strictMonoOn_Ici
      (mem_Ici.2 (norm_nonneg a)) (mem_Ici.2 (norm_nonneg b)) hlt)) (sub_neg.2 hlt)]
  · have ha0 : a ≠ 0 := fun ha0 ↦ hab (by
      subst ha0; rw [norm_zero] at heq; exact (norm_eq_zero.1 heq.symm).symm)
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha0
    have hcs_lt : ⟪a, b⟫_ℝ < ‖a‖ * ‖b‖ := lt_of_le_of_ne (real_inner_le_norm a b) fun hcs ↦
      hab (smul_right_injective E ha_pos.ne' (heq ▸ inner_eq_norm_mul_iff_real.1 hcs))
    rw [heq, sub_self, zero_mul, zero_add]; rw [← heq] at hcs_lt ⊢
    exact mul_pos (by linarith [div_pos (h.pos_of_pos ha_pos) ha_pos]) (sub_pos.2 hcs_lt)
  · linarith [mul_pos (sub_pos.2 (h.strictMonoOn_Ici
      (mem_Ici.2 (norm_nonneg b)) (mem_Ici.2 (norm_nonneg a)) hgt)) (sub_pos.2 hgt)]

/-- Characterization of strict positivity:
`0 < ⟪orliczFlux g a - orliczFlux g b, a - b⟫_ℝ ↔ a ≠ b`. -/
theorem IsLiebermanProfile.inner_orliczFlux_sub_pos_iff (h : IsLiebermanProfile G g δ₀ g₀)
    {a b : E} : 0 < ⟪orliczFlux g a - orliczFlux g b, a - b⟫_ℝ ↔ a ≠ b :=
  ⟨fun hpos heq ↦ by simp [heq] at hpos, h.inner_orliczFlux_sub_pos⟩

private lemma IsLiebermanProfile.monotoneOn_div_id (h : IsLiebermanProfile G g δ₀ g₀)
    (hδ : 1 ≤ δ₀) : MonotoneOn (fun t ↦ g t / t) (Ioi 0) := by
  have hd : ∀ t > 0, HasDerivAt (fun x ↦ g x / x) ((t * deriv g t - g t) / t ^ 2) t := fun t ht ↦ by
    convert ((h.differentiableAt_deriv_of_pos ht).hasDerivAt).div (hasDerivAt_id' t) ht.ne' using 1
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (by rw [interior_Ioi]; exact fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ioi]; intro t ht; rw [(hd t ht).deriv]
  exact div_nonneg (by nlinarith [(h.mul_deriv_bounds ht).1, (h.pos_of_pos ht).le]) (sq_nonneg t)

private lemma inner_orliczFlux_sub_ge_of_norm_le (h : IsLiebermanProfile G g δ₀ g₀) (hδ : 1 ≤ δ₀)
    {a b : E} (hab_ne : a ≠ b) (hba : ‖b‖ ≤ ‖a‖) :
    ((1 + δ₀) / 4 ^ g₀) * G ‖a - b‖ ≤ ⟪orliczFlux g a - orliczFlux g b, a - b⟫_ℝ := by
  set v : E := a - b; set d : ℝ := ‖v‖
  have hd_pos : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hab_ne)
  have hd_le_2a : d ≤ 2 * ‖a‖ := (norm_sub_le a b).trans (by linarith)
  have hseg_ge : ∀ {s : ℝ}, 3 / 4 ≤ s → s ≤ 1 → d / 4 ≤ ‖b + s • v‖ := by
    intro s hs_lo hs_hi
    have hid : s • a = (b + s • v) + (s - 1) • b := by dsimp [v]; module
    have htri : s * ‖a‖ ≤ ‖b + s • v‖ + (1 - s) * ‖a‖ := by
      calc s * ‖a‖ = ‖s • a‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        _ = ‖(b + s • v) + (s - 1) • b‖ := by rw [hid]
        _ ≤ ‖b + s • v‖ + ‖(s - 1) • b‖ := norm_add_le _ _
        _ = ‖b + s • v‖ + (1 - s) * ‖b‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
        _ ≤ ‖b + s • v‖ + (1 - s) * ‖a‖ := by gcongr
    nlinarith [norm_nonneg a]
  let φ : ℝ → ℝ := fun τ ↦ ⟪orliczFlux g (b + τ • v), v⟫_ℝ
  let φ' : ℝ → ℝ := fun s ↦
    ((‖b + s • v‖ * deriv g ‖b + s • v‖ - g ‖b + s • v‖) / ‖b + s • v‖ ^ 2) *
      (⟪b + s • v, v⟫_ℝ / ‖b + s • v‖) * ⟪b + s • v, v⟫_ℝ +
      (g ‖b + s • v‖ / ‖b + s • v‖) * d ^ 2
  have hφ_deriv : ∀ s ∈ Icc (3 / 4 : ℝ) 1,
      HasDerivAt φ (φ' s) s ∧ d * g (d / 4) * 4 ≤ φ' s := fun s hs ↦ by
    set ξ : E := b + s • v; set r : ℝ := ‖ξ‖
    have hr_ge : d / 4 ≤ r := hseg_ge hs.1 hs.2
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr_ge
    have hnorm_deriv : HasDerivAt (fun τ : ℝ ↦ ‖b + τ • v‖) (⟪ξ, v⟫_ℝ / r) s := by
      have hquad_eq : (fun τ : ℝ ↦ ‖b + τ • v‖) =
          fun τ : ℝ ↦ √(⟪b, b⟫_ℝ + 2 * ⟪b, v⟫_ℝ * τ + ⟪v, v⟫_ℝ * τ ^ 2) := by
        ext τ; rw [norm_eq_sqrt_real_inner]; congr 1
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          real_inner_comm v b, RCLike.conj_to_real]; ring
      have hq : HasDerivAt (fun τ : ℝ ↦ ⟪b, b⟫_ℝ + 2 * ⟪b, v⟫_ℝ * τ + ⟪v, v⟫_ℝ * τ ^ 2)
          (2 * ⟪ξ, v⟫_ℝ) s := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ ⟪b, b⟫_ℝ + 2 * ⟪b, v⟫_ℝ * τ) (2 * ⟪b, v⟫_ℝ) s := by
          convert ((hasDerivAt_id' s).const_mul (2 * ⟪b, v⟫_ℝ)).const_add ⟪b, b⟫_ℝ using 1; ring
        have h2 : HasDerivAt (fun τ : ℝ ↦ ⟪v, v⟫_ℝ * τ ^ 2) (⟪v, v⟫_ℝ * (2 * s)) s := by
          simpa using (hasDerivAt_pow 2 s).const_mul ⟪v, v⟫_ℝ
        convert h1.add h2 using 1
        dsimp [ξ]; simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
      have hval : ⟪b, b⟫_ℝ + 2 * ⟪b, v⟫_ℝ * s + ⟪v, v⟫_ℝ * s ^ 2 = r ^ 2 := by
        dsimp [r, ξ]; rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          real_inner_comm v b, RCLike.conj_to_real]; ring
      have hcomp : HasDerivAt (fun τ : ℝ ↦ √(⟪b, b⟫_ℝ + 2 * ⟪b, v⟫_ℝ * τ + ⟪v, v⟫_ℝ * τ ^ 2))
          (1 / (2 * √(⟪b, b⟫_ℝ + 2 * ⟪b, v⟫_ℝ * s + ⟪v, v⟫_ℝ * s ^ 2)) * (2 * ⟪ξ, v⟫_ℝ)) s :=
        (Real.hasDerivAt_sqrt (by rw [hval]; positivity)).comp s hq
      rw [hquad_eq]; convert hcomp using 1
      rw [hval, Real.sqrt_sq hr_pos.le]; field_simp [hr_pos.ne']
    have hdiv_deriv : HasDerivAt (fun τ : ℝ ↦ g ‖b + τ • v‖ / ‖b + τ • v‖)
        (((r * deriv g r - g r) / r ^ 2) * (⟪ξ, v⟫_ℝ / r)) s := by
      have hg_d : HasDerivAt (fun x : ℝ ↦ g x / x) ((r * deriv g r - g r) / r ^ 2) r := by
        convert ((h.differentiableAt_deriv_of_pos hr_pos).hasDerivAt).div
          (hasDerivAt_id' r) hr_pos.ne' using 1; ring
      exact hg_d.comp s hnorm_deriv
    have hlin_deriv : HasDerivAt (fun τ : ℝ ↦ ⟪b + τ • v, v⟫_ℝ) (d ^ 2) s := by
      have heq : (fun τ : ℝ ↦ ⟪b + τ • v, v⟫_ℝ) = fun τ : ℝ ↦ ⟪b, v⟫_ℝ + d ^ 2 * τ := by
        ext τ
        simp only [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
        ring
      rw [heq]; convert ((hasDerivAt_id' s).const_mul (d ^ 2)).const_add ⟪b, v⟫_ℝ using 1; ring
    have hprod : HasDerivAt (fun τ : ℝ ↦ (g ‖b + τ • v‖ / ‖b + τ • v‖) * ⟪b + τ • v, v⟫_ℝ)
        (φ' s) s := hdiv_deriv.mul hlin_deriv
    have hφ_eq : (fun τ : ℝ ↦ (g ‖b + τ • v‖ / ‖b + τ • v‖) * ⟪b + τ • v, v⟫_ℝ) = φ := by
      ext τ; simp only [φ, orliczFlux_def, inner_smul_left, RCLike.conj_to_real]
    rw [hφ_eq] at hprod; refine ⟨hprod, ?_⟩
    have hrad_nn : 0 ≤ ((r * deriv g r - g r) / r ^ 2) * (⟪ξ, v⟫_ℝ / r) * ⟪ξ, v⟫_ℝ := by
      have hnum : 0 ≤ r * deriv g r - g r := by
        nlinarith [(h.mul_deriv_bounds hr_pos).1, (h.pos_of_pos hr_pos).le]
      rw [show ((r * deriv g r - g r) / r ^ 2) * (⟪ξ, v⟫_ℝ / r) * ⟪ξ, v⟫_ℝ =
        (r * deriv g r - g r) * ⟪ξ, v⟫_ℝ ^ 2 / r ^ 3 by ring]
      exact div_nonneg (mul_nonneg hnum (sq_nonneg _)) (pow_nonneg hr_pos.le 3)
    have hmono := h.monotoneOn_div_id hδ (mem_Ioi.2 (by positivity : 0 < d / 4))
      (mem_Ioi.2 hr_pos) hr_ge
    have htan : d * g (d / 4) * 4 ≤ (g r / r) * d ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hmono (sq_nonneg d)
      rw [show g (d / 4) / (d / 4) * d ^ 2 = d * g (d / 4) * 4 by field_simp [hd_pos.ne']] at h1
      exact h1
    dsimp [φ', r, ξ] at hrad_nn htan ⊢; linarith
  have hφ_cont : ContinuousOn φ (Icc (3 / 4 : ℝ) 1) :=
    fun s hs ↦ (hφ_deriv s hs).1.continuousAt.continuousWithinAt
  obtain ⟨s₀, hs₀, hmvt⟩ := exists_hasDerivAt_eq_slope φ φ'
    (by norm_num : (3 / 4 : ℝ) < 1) hφ_cont fun s hs ↦ (hφ_deriv s (Ioo_subset_Icc_self hs)).1
  rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num, eq_div_iff (by norm_num : (1 / 4 : ℝ) ≠ 0)] at hmvt
  have hφ'_ge := (hφ_deriv s₀ (Ioo_subset_Icc_self hs₀)).2
  set c : E := b + (3 / 4 : ℝ) • v
  have hmon_cb : 0 ≤ ⟪orliczFlux g c - orliczFlux g b, v⟫_ℝ := by
    rw [show v = (4 / 3 : ℝ) • (c - b) by dsimp [c, v]; module, inner_smul_right]
    exact mul_nonneg (by norm_num) (h.inner_orliczFlux_sub_nonneg c b)
  have hsplit : ⟪orliczFlux g a - orliczFlux g b, v⟫_ℝ =
      (φ 1 - φ (3 / 4)) + ⟪orliczFlux g c - orliczFlux g b, v⟫_ℝ := by
    dsimp [φ, c]; rw [show b + (1 : ℝ) • v = a by dsimp [v]; module,
      ← inner_sub_left, ← inner_add_left, sub_add_sub_cancel]
  have h1δ_pos : 0 < 1 + δ₀ := by linarith
  have hdg_ge : 4 * (1 + δ₀) * G (d / 4) ≤ d * g (d / 4) := by
    linarith [(le_div_iff₀ h1δ_pos).1 (h.mul_div_le_and_le_mul_div (by positivity : 0 ≤ d / 4)).2]
  have hsc := (hasScalingBounds_iff.1 h.hasScalingBounds (d / 4) (by positivity) 4 (by norm_num)).2
  rw [div_mul_cancel₀ d (by norm_num : (4 : ℝ) ≠ 0),
    simonenkoUpper_of_one_le (by linarith [h.delta0_le_g0]) (by norm_num : (1 : ℝ) ≤ 4),
    Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 4) (by linarith [h.g0_pos])] at hsc
  have hG_ge : ((1 + δ₀) / 4 ^ g₀) * G d ≤ 4 * (1 + δ₀) * G (d / 4) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) g₀)]; nlinarith
  linarith

/-- **Superquadratic coercivity of `orliczFlux`**: if `IsLiebermanProfile G g δ₀ g₀` with
`1 ≤ δ₀`, then `((1 + δ₀) / 4 ^ g₀) * G ‖a - b‖ ≤ ⟪orliczFlux g a - orliczFlux g b, a - b⟫_ℝ`
for all `a, b : E`. -/
theorem IsLiebermanProfile.inner_orliczFlux_sub_ge_of_one_le (h : IsLiebermanProfile G g δ₀ g₀)
    (hδ : 1 ≤ δ₀) (a b : E) :
    ((1 + δ₀) / 4 ^ g₀) * G ‖a - b‖ ≤ ⟪orliczFlux g a - orliczFlux g b, a - b⟫_ℝ := by
  rcases eq_or_ne a b with rfl | hab; · simp [h.isNFunction.map_zero]
  rcases le_total ‖b‖ ‖a‖ with hba | h_ab
  · exact inner_orliczFlux_sub_ge_of_norm_le h hδ hab hba
  · have hsym := inner_orliczFlux_sub_ge_of_norm_le h hδ hab.symm h_ab
    rwa [norm_sub_rev b a, show ⟪orliczFlux g b - orliczFlux g a, b - a⟫_ℝ =
      ⟪orliczFlux g a - orliczFlux g b, a - b⟫_ℝ by
      rw [← neg_sub (orliczFlux g a), ← neg_sub a b, inner_neg_left, inner_neg_right, neg_neg]]
      at hsym

end FixedProfile

private lemma mul_succ_le_two_pow_succ (k : ℕ) :
    ((k : ℝ) * ((k : ℝ) + 1)) ≤ (2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ m ih =>
      rcases m with _ | _ | n; · norm_num
      · norm_num
      · push_cast at ih ⊢; rw [pow_succ _ (n + 3)]; nlinarith

/-- **Sharpness of `g₀`-dependence in `inner_orliczFlux_sub_ge_of_one_le`**: on any nontrivial
real inner product space `E` and for any fixed `δ₀ > 1`, there is no positive constant `C`
independent of `g₀` such that `C * G ‖a - b‖ ≤ ⟪orliczFlux g a - orliczFlux g b, a - b⟫_ℝ` holds
uniformly over all `g₀ ≥ δ₀` and all Lieberman profiles `(G, g)` with convex `g` on `[0, ∞)`. -/
theorem not_exists_orliczFlux_coercivity_independent_of_g0 [Nontrivial E] {δ₀ : ℝ} (hδ : 1 < δ₀) :
    ¬ ∃ C > 0, ∀ g₀ ≥ δ₀, ∀ G g : ℝ → ℝ,
      IsLiebermanProfile G g δ₀ g₀ → ConvexOn ℝ (Ici 0) g →
        ∀ a b : E, C * G ‖a - b‖ ≤ ⟪orliczFlux g a - orliczFlux g b, a - b⟫_ℝ := by
  rintro ⟨C, hC_pos, hbound⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.2 hv₀
  let u : E := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv₀_pos, inv_mul_cancel₀ hv₀_pos.ne']
  obtain ⟨k, hk⟩ := exists_nat_ge (max δ₀ (8 / C + 1))
  have hk_δ : δ₀ ≤ (k : ℝ) := (le_max_left _ _).trans hk
  have hk_C : 8 / C + 1 ≤ (k : ℝ) := (le_max_right _ _).trans hk
  set g₀ : ℝ := (k : ℝ)
  let G₁ : ℝ → ℝ := fun t ↦ |t| ^ (1 + δ₀) / (1 + δ₀)
  let g₁ : ℝ → ℝ := fun t ↦ |t| ^ δ₀
  let G₂ : ℝ → ℝ := fun t ↦ |t| ^ (1 + g₀) / (1 + g₀)
  let g₂ : ℝ → ℝ := fun t ↦ |t| ^ g₀
  have hp₁ := isLiebermanProfile_rpow (p := 1 + δ₀) (by linarith)
  have hp₂ := isLiebermanProfile_rpow (p := 1 + g₀) (by linarith)
  have hprof : IsLiebermanProfile (G₁ + G₂) (g₁ + g₂) δ₀ g₀ := by
    have hadd := hp₁.add hp₂
    rwa [add_sub_cancel_left, add_sub_cancel_left, min_eq_left hk_δ, max_eq_right hk_δ] at hadd
  have hconv : ConvexOn ℝ (Ici 0) (g₁ + g₂) := by
    have hc := (convexOn_Ici_rpow_sub_one (p := 1 + δ₀) (by linarith)).add
      (convexOn_Ici_rpow_sub_one (p := 1 + g₀) (by linarith))
    rwa [add_sub_cancel_left, add_sub_cancel_left] at hc
  have htest := hbound g₀ hk_δ (G₁ + G₂) (g₁ + g₂) hprof hconv u (-u)
  have hu_sub : ‖u - (-u)‖ = 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ u, norm_smul, Real.norm_of_nonneg zero_le_two, hu_norm,
      mul_one]
  have hflux_u : orliczFlux (g₁ + g₂) u = (2 : ℝ) • u := by
    rw [orliczFlux_def, hu_norm, show (g₁ + g₂) 1 = 2 by norm_num [g₁, g₂], div_one]
  have hinner : ⟪orliczFlux (g₁ + g₂) u - orliczFlux (g₁ + g₂) (-u), u - (-u)⟫_ℝ = 8 := by
    rw [orliczFlux_neg, sub_neg_eq_add, sub_neg_eq_add, hflux_u, ← add_smul, ← two_smul ℝ u,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, RCLike.conj_to_real]
    norm_num
  have hG_two_ge : (k : ℝ) ≤ (G₁ + G₂) 2 := by
    have hG₁_nn : 0 ≤ G₁ 2 := hp₁.isNFunction.nonneg 2
    have hG₂_eq : G₂ 2 = (2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) := by
      dsimp [G₂, g₀]
      rw [abs_of_nonneg zero_le_two,
        show (1 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      push_cast; ring
    have hpow_ge : (k : ℝ) ≤ (2 : ℝ) ^ (k + 1) / ((k : ℝ) + 1) :=
      (le_div_iff₀ (by positivity)).2 (mul_succ_le_two_pow_succ k)
    simp only [Pi.add_apply]; linarith
  rw [hu_sub, hinner] at htest
  have hCk : C * (k : ℝ) ≤ 8 := le_trans (mul_le_mul_of_nonneg_left hG_two_ge hC_pos.le) htest
  have h8 : 8 + C ≤ C * (k : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hk_C hC_pos.le
    have hc_div : C * (8 / C + 1) = 8 + C := by field_simp [hC_pos.ne']
    linarith
  linarith

end OrliczFluxInner
end PaperLib.MeasureTheory
