module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Leibniz Integral Rule with Variable Limits

This module establishes differentiation under the Bochner interval integral with moving integration
limits for functions valued in a real Banach space.

Building on Mathlib's fixed-endpoint parametric interval integral theorem
`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, we prove moving-right,
moving-left, and two-sided moving-limit Leibniz rules under local integrability, local domination
of the parameter derivative, and joint continuity of the integrand at the boundary points
$(s_0, a(s_0))$ and $(s_0, b(s_0))$. We then package these into an ergonomic `ContinuousOn` form
on a compact rectangle $[s_0 - \delta, s_0 + \delta] \times [m, M]$ that constructs the uniform
dominating bound automatically by compactness, together with a concrete example verifying
non-vacuity across both endpoint orderings.

All results are proved under standard Lean axioms.

## Main declarations

- `intervalIntegral.hasDerivAt_integral_variable_right`,
  `intervalIntegral.deriv_integral_variable_right`: Leibniz rule with a moving upper limit.
- `intervalIntegral.hasDerivAt_integral_variable_left`,
  `intervalIntegral.deriv_integral_variable_left`: Leibniz rule with a moving lower limit.
- `intervalIntegral.hasDerivAt_integral_variable_limits`,
  `intervalIntegral.deriv_integral_variable_limits`: full Leibniz rule with both variable limits.
- `intervalIntegral.hasDerivAt_integral_variable_limits_of_continuousOn`,
  `intervalIntegral.deriv_integral_variable_limits_of_continuousOn`,
  `intervalIntegral.hasDerivAt_integral_variable_right_of_continuousOn`,
  `intervalIntegral.hasDerivAt_integral_variable_left_of_continuousOn`: compact-rectangle
  `ContinuousOn` specializations constructing the uniform derivative bound automatically.
- `intervalIntegral.hasDerivAt_integral_add_variable_limits`: concrete non-vacuous example
  computing the derivative of $s \mapsto \int_{-s}^{s^2} (s + z)\,dz$ for every
  $s_0 \in \mathbb{R}$.

## Source correspondence

- `\label{leibniz-var:right}`: `intervalIntegral.hasDerivAt_integral_variable_right`,
  `intervalIntegral.deriv_integral_variable_right`.
- `\label{leibniz-var:left}`: `intervalIntegral.hasDerivAt_integral_variable_left`,
  `intervalIntegral.deriv_integral_variable_left`.
- `\label{leibniz-var:both}`: `intervalIntegral.hasDerivAt_integral_variable_limits`,
  `intervalIntegral.deriv_integral_variable_limits`.
- `\label{leibniz-var:continuousOn}`:
  `intervalIntegral.hasDerivAt_integral_variable_limits_of_continuousOn`,
  `intervalIntegral.deriv_integral_variable_limits_of_continuousOn`,
  `intervalIntegral.hasDerivAt_integral_variable_right_of_continuousOn`,
  `intervalIntegral.hasDerivAt_integral_variable_left_of_continuousOn`.
- `\label{leibniz-var:example}`: `intervalIntegral.hasDerivAt_integral_add_variable_limits`.
-/

open MeasureTheory Set Filter
open scoped Topology Interval

namespace intervalIntegral

public section

section VariableLimits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Auxiliary boundary-tail derivative: if `b` has derivative `b'` at `s₀`, `F` is jointly
continuous at `(s₀, b s₀)`, and `F x` is locally interval-integrable on `[b s₀, b x]`, then the
shrinking tail integral `x ↦ ∫ z in b s₀..b x, F x z` has derivative `b' • F s₀ (b s₀)` at `s₀`. -/
private theorem hasDerivAt_tail_integral
    {F : ℝ → ℝ → E} {b : ℝ → ℝ} {s₀ b' : ℝ}
    (hb : HasDerivAt b b' s₀)
    (hF_cont : ContinuousAt (Function.uncurry F) (s₀, b s₀))
    (hF_int : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (b s₀) (b x)) :
    HasDerivAt (fun x ↦ ∫ z in b s₀..b x, F x z) (b' • F s₀ (b s₀)) s₀ := by
  have hmain : HasDerivAt (fun x ↦ (b x - b s₀) • F s₀ (b s₀)) (b' • F s₀ (b s₀)) s₀ :=
    (hb.sub_const (b s₀)).smul_const (F s₀ (b s₀))
  have hrem : HasDerivAt (fun x ↦ ∫ z in b s₀..b x, (F x z - F s₀ (b s₀))) 0 s₀ := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [integral_same, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hM_pos : 0 < ‖b'‖ + 1 := by positivity
    have hε_pos : 0 < c / (‖b'‖ + 1) := div_pos hc hM_pos
    have hcont_ball : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, b s₀),
        dist (Function.uncurry F p) (F s₀ (b s₀)) < c / (‖b'‖ + 1) :=
      (Metric.tendsto_nhds.mp hF_cont.tendsto) _ hε_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hcont_ball
    have hb_lip : ∀ᶠ x in 𝓝 s₀, ‖b x - b s₀‖ ≤ (‖b'‖ + 1) * ‖x - s₀‖ := by
      have h1 := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hb) zero_lt_one
      filter_upwards [h1] with x hx
      have htri : ‖b x - b s₀‖ ≤ ‖b x - b s₀ - (x - s₀) • b'‖ + ‖(x - s₀) • b'‖ := by
        simpa [sub_add_cancel] using norm_add_le (b x - b s₀ - (x - s₀) • b') ((x - s₀) • b')
      rw [norm_smul] at htri
      rw [one_mul] at hx
      nlinarith [norm_nonneg (x - s₀)]
    have hx_dist : ∀ᶠ x in 𝓝 s₀, dist x s₀ < δ :=
      Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun _ h ↦ h⟩
    have hb_dist : ∀ᶠ x in 𝓝 s₀, dist (b x) (b s₀) < δ :=
      (Metric.tendsto_nhds.mp hb.continuousAt.tendsto) δ hδ_pos
    filter_upwards [hb_lip, hx_dist, hb_dist] with x hlip hxδ hbδ
    have hbound : ∀ z ∈ Ι (b s₀) (b x), ‖F x z - F s₀ (b s₀)‖ ≤ c / (‖b'‖ + 1) := by
      intro z hz
      have hz_uIcc : z ∈ uIcc (b s₀) (b x) := uIoc_subset_uIcc hz
      have hz_dist : dist z (b s₀) < δ := by
        rw [Real.dist_eq] at hbδ ⊢
        have hle : |z - b s₀| ≤ |b x - b s₀| := by
          rcases le_total (b s₀) (b x) with hle | hle
          · rw [uIcc_of_le hle] at hz_uIcc
            rw [abs_of_nonneg (sub_nonneg.mpr hz_uIcc.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hz_uIcc.2]
          · rw [uIcc_of_ge hle] at hz_uIcc
            rw [abs_of_nonpos (sub_nonpos.mpr hz_uIcc.2), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [hz_uIcc.1]
        exact lt_of_le_of_lt hle hbδ
      have hp_dist : dist (x, z) (s₀, b s₀) < δ := by
        rw [Prod.dist_eq]
        exact max_lt hxδ hz_dist
      have hdist := hδ hp_dist
      rw [Function.uncurry_apply_pair, dist_eq_norm] at hdist
      exact le_of_lt hdist
    calc
      ‖∫ z in b s₀..b x, (F x z - F s₀ (b s₀))‖
          ≤ (c / (‖b'‖ + 1)) * |b x - b s₀| :=
        norm_integral_le_of_norm_le_const hbound
      _ = (c / (‖b'‖ + 1)) * ‖b x - b s₀‖ := by rw [← Real.norm_eq_abs (b x - b s₀)]
      _ ≤ (c / (‖b'‖ + 1)) * ((‖b'‖ + 1) * ‖x - s₀‖) := by gcongr
      _ = c * ‖x - s₀‖ := by field_simp [hM_pos.ne']
  have hsum : HasDerivAt
      (fun x ↦ (b x - b s₀) • F s₀ (b s₀) + ∫ z in b s₀..b x, (F x z - F s₀ (b s₀)))
      (b' • F s₀ (b s₀)) s₀ := by
    simpa only [add_zero] using hmain.fun_add hrem
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hF_int] with x hx
  have hsub :
      (∫ z in b s₀..b x, (F x z - F s₀ (b s₀))) =
        (∫ z in b s₀..b x, F x z) - (b x - b s₀) • F s₀ (b s₀) := by
    rw [integral_sub hx intervalIntegrable_const, integral_const]
  rw [hsub, add_sub_cancel]

/-- Leibniz integral rule with a variable upper limit `b`: the derivative of
`x ↦ ∫ z in a..b x, F x z` at `s₀` equals `b' • F s₀ (b s₀) + ∫ z in a..b s₀, F' s₀ z`. -/
theorem hasDerivAt_integral_variable_right
    {F F' : ℝ → ℝ → E} {b : ℝ → ℝ} {a s₀ b' : ℝ} {s : Set ℝ} {bound : ℝ → ℝ}
    (hb : HasDerivAt b b' s₀)
    (hF_cont : ContinuousAt (Function.uncurry F) (s₀, b s₀))
    (hs : s ∈ 𝓝 s₀)
    (hF_int_left : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume a (b s₀))
    (hF_int_tail : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (b s₀) (b x))
    (hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ι a (b s₀))))
    (h_bound : ∀ᵐ z ∂volume.restrict (Ι a (b s₀)), ∀ x ∈ s, ‖F' x z‖ ≤ bound z)
    (bound_integrable : IntervalIntegrable bound volume a (b s₀))
    (h_diff : ∀ᵐ z ∂volume.restrict (Ι a (b s₀)), ∀ x ∈ s, HasDerivAt (F · z) (F' x z) x) :
    HasDerivAt (fun x ↦ ∫ z in a..b x, F x z)
      (b' • F s₀ (b s₀) + ∫ z in a..b s₀, F' s₀ z) s₀ := by
  have hF_meas : ∀ᶠ x in 𝓝 s₀, AEStronglyMeasurable (F x) (volume.restrict (Ι a (b s₀))) :=
    hF_int_left.mono fun _ hx ↦
      AEStronglyMeasurable.aestronglyMeasurable_uIoc_iff.mpr
        ⟨hx.1.aestronglyMeasurable, hx.2.aestronglyMeasurable⟩
  have h_bound' : ∀ᵐ z ∂volume, z ∈ Ι a (b s₀) → ∀ x ∈ s, ‖F' x z‖ ≤ bound z :=
    (ae_restrict_iff' measurableSet_uIoc).mp h_bound
  have h_diff' : ∀ᵐ z ∂volume, z ∈ Ι a (b s₀) → ∀ x ∈ s, HasDerivAt (F · z) (F' x z) x :=
    (ae_restrict_iff' measurableSet_uIoc).mp h_diff
  have hfixed : HasDerivAt (fun x ↦ ∫ z in a..b s₀, F x z) (∫ z in a..b s₀, F' s₀ z) s₀ :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hs hF_meas hF_int_left.self_of_nhds hF'_meas h_bound' bound_integrable h_diff').2
  have htail : HasDerivAt (fun x ↦ ∫ z in b s₀..b x, F x z) (b' • F s₀ (b s₀)) s₀ :=
    hasDerivAt_tail_integral hb hF_cont hF_int_tail
  refine (htail.fun_add hfixed).congr_of_eventuallyEq ?_
  filter_upwards [hF_int_left, hF_int_tail] with x hxl hxt
  rw [add_comm, integral_add_adjacent_intervals hxl hxt]

/-- Formula for `deriv` of an interval integral with a variable upper limit `b`. -/
theorem deriv_integral_variable_right
    {F F' : ℝ → ℝ → E} {b : ℝ → ℝ} {a s₀ b' : ℝ} {s : Set ℝ} {bound : ℝ → ℝ}
    (hb : HasDerivAt b b' s₀)
    (hF_cont : ContinuousAt (Function.uncurry F) (s₀, b s₀))
    (hs : s ∈ 𝓝 s₀)
    (hF_int_left : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume a (b s₀))
    (hF_int_tail : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (b s₀) (b x))
    (hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ι a (b s₀))))
    (h_bound : ∀ᵐ z ∂volume.restrict (Ι a (b s₀)), ∀ x ∈ s, ‖F' x z‖ ≤ bound z)
    (bound_integrable : IntervalIntegrable bound volume a (b s₀))
    (h_diff : ∀ᵐ z ∂volume.restrict (Ι a (b s₀)), ∀ x ∈ s, HasDerivAt (F · z) (F' x z) x) :
    deriv (fun x ↦ ∫ z in a..b x, F x z) s₀ =
      b' • F s₀ (b s₀) + ∫ z in a..b s₀, F' s₀ z :=
  (hasDerivAt_integral_variable_right
    hb hF_cont hs hF_int_left hF_int_tail hF'_meas h_bound bound_integrable h_diff).deriv

/-- Leibniz integral rule with a variable lower limit `a`: the derivative of
`x ↦ ∫ z in a x..b, F x z` at `s₀` equals `-(a' • F s₀ (a s₀)) + ∫ z in a s₀..b, F' s₀ z`. -/
theorem hasDerivAt_integral_variable_left
    {F F' : ℝ → ℝ → E} {a : ℝ → ℝ} {b s₀ a' : ℝ} {s : Set ℝ} {bound : ℝ → ℝ}
    (ha : HasDerivAt a a' s₀)
    (hF_cont : ContinuousAt (Function.uncurry F) (s₀, a s₀))
    (hs : s ∈ 𝓝 s₀)
    (hF_int_right : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (a s₀) b)
    (hF_int_tail : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (a x) (a s₀))
    (hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ι (a s₀) b)))
    (h_bound : ∀ᵐ z ∂volume.restrict (Ι (a s₀) b), ∀ x ∈ s, ‖F' x z‖ ≤ bound z)
    (bound_integrable : IntervalIntegrable bound volume (a s₀) b)
    (h_diff : ∀ᵐ z ∂volume.restrict (Ι (a s₀) b), ∀ x ∈ s, HasDerivAt (F · z) (F' x z) x) :
    HasDerivAt (fun x ↦ ∫ z in a x..b, F x z)
      (-(a' • F s₀ (a s₀)) + ∫ z in a s₀..b, F' s₀ z) s₀ := by
  have hcomm : Ι b (a s₀) = Ι (a s₀) b := uIoc_comm _ _
  have hright := hasDerivAt_integral_variable_right
    (a := b) ha hF_cont hs
    (hF_int_right.mono fun _ hx ↦ hx.symm)
    (hF_int_tail.mono fun _ hx ↦ hx.symm)
    (hcomm ▸ hF'_meas)
    (hcomm ▸ h_bound)
    bound_integrable.symm
    (hcomm ▸ h_diff)
  have hneg := hright.fun_neg
  have hfun : (fun x ↦ -(∫ z in b..a x, F x z)) = (fun x ↦ ∫ z in a x..b, F x z) := by
    ext x
    rw [integral_symm b (a x)]
  have hval :
      -(a' • F s₀ (a s₀) + ∫ z in b..a s₀, F' s₀ z) =
        -(a' • F s₀ (a s₀)) + ∫ z in a s₀..b, F' s₀ z := by
    rw [neg_add, integral_symm b (a s₀)]
  rwa [hfun, hval] at hneg

/-- Formula for `deriv` of an interval integral with a variable lower limit `a`. -/
theorem deriv_integral_variable_left
    {F F' : ℝ → ℝ → E} {a : ℝ → ℝ} {b s₀ a' : ℝ} {s : Set ℝ} {bound : ℝ → ℝ}
    (ha : HasDerivAt a a' s₀)
    (hF_cont : ContinuousAt (Function.uncurry F) (s₀, a s₀))
    (hs : s ∈ 𝓝 s₀)
    (hF_int_right : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (a s₀) b)
    (hF_int_tail : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (a x) (a s₀))
    (hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ι (a s₀) b)))
    (h_bound : ∀ᵐ z ∂volume.restrict (Ι (a s₀) b), ∀ x ∈ s, ‖F' x z‖ ≤ bound z)
    (bound_integrable : IntervalIntegrable bound volume (a s₀) b)
    (h_diff : ∀ᵐ z ∂volume.restrict (Ι (a s₀) b), ∀ x ∈ s, HasDerivAt (F · z) (F' x z) x) :
    deriv (fun x ↦ ∫ z in a x..b, F x z) s₀ =
      -(a' • F s₀ (a s₀)) + ∫ z in a s₀..b, F' s₀ z :=
  (hasDerivAt_integral_variable_left
    ha hF_cont hs hF_int_right hF_int_tail hF'_meas h_bound bound_integrable h_diff).deriv

/-- Full Leibniz integral rule with variable lower and upper limits `a` and `b`:
the derivative of `x ↦ ∫ z in a x..b x, F x z` at `s₀` equals
`b' • F s₀ (b s₀) - a' • F s₀ (a s₀) + ∫ z in a s₀..b s₀, F' s₀ z`. -/
theorem hasDerivAt_integral_variable_limits
    {F F' : ℝ → ℝ → E} {a b : ℝ → ℝ} {s₀ a' b' : ℝ} {s : Set ℝ} {bound : ℝ → ℝ}
    (ha : HasDerivAt a a' s₀)
    (hb : HasDerivAt b b' s₀)
    (hF_cont_a : ContinuousAt (Function.uncurry F) (s₀, a s₀))
    (hF_cont_b : ContinuousAt (Function.uncurry F) (s₀, b s₀))
    (hs : s ∈ 𝓝 s₀)
    (hF_int_mid : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (a s₀) (b s₀))
    (hF_int_left : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (a x) (a s₀))
    (hF_int_right : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (b s₀) (b x))
    (hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ι (a s₀) (b s₀))))
    (h_bound : ∀ᵐ z ∂volume.restrict (Ι (a s₀) (b s₀)), ∀ x ∈ s, ‖F' x z‖ ≤ bound z)
    (bound_integrable : IntervalIntegrable bound volume (a s₀) (b s₀))
    (h_diff : ∀ᵐ z ∂volume.restrict (Ι (a s₀) (b s₀)), ∀ x ∈ s, HasDerivAt (F · z) (F' x z) x) :
    HasDerivAt (fun x ↦ ∫ z in a x..b x, F x z)
      (b' • F s₀ (b s₀) - a' • F s₀ (a s₀) + ∫ z in a s₀..b s₀, F' s₀ z) s₀ := by
  have hleft_tail :
      HasDerivAt (fun x ↦ ∫ z in a x..a s₀, F x z) (-(a' • F s₀ (a s₀))) s₀ := by
    have h1 := (hasDerivAt_tail_integral ha hF_cont_a
      (hF_int_left.mono fun _ hx ↦ hx.symm)).fun_neg
    have hfun : (fun x ↦ -(∫ z in a s₀..a x, F x z)) = (fun x ↦ ∫ z in a x..a s₀, F x z) := by
      ext x
      rw [integral_symm (a s₀) (a x)]
    rwa [hfun] at h1
  have hright_part :
      HasDerivAt (fun x ↦ ∫ z in a s₀..b x, F x z)
        (b' • F s₀ (b s₀) + ∫ z in a s₀..b s₀, F' s₀ z) s₀ :=
    hasDerivAt_integral_variable_right
      hb hF_cont_b hs hF_int_mid hF_int_right hF'_meas h_bound bound_integrable h_diff
  have hsum := hleft_tail.fun_add hright_part
  have hval :
      -(a' • F s₀ (a s₀)) + (b' • F s₀ (b s₀) + ∫ z in a s₀..b s₀, F' s₀ z) =
        b' • F s₀ (b s₀) - a' • F s₀ (a s₀) + ∫ z in a s₀..b s₀, F' s₀ z := by
    abel
  rw [hval] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hF_int_left, hF_int_mid, hF_int_right] with x hxl hxm hxr
  exact (integral_add_adjacent_intervals hxl (hxm.trans hxr)).symm

/-- Formula for `deriv` of an interval integral with variable lower and upper limits `a` and `b`. -/
theorem deriv_integral_variable_limits
    {F F' : ℝ → ℝ → E} {a b : ℝ → ℝ} {s₀ a' b' : ℝ} {s : Set ℝ} {bound : ℝ → ℝ}
    (ha : HasDerivAt a a' s₀)
    (hb : HasDerivAt b b' s₀)
    (hF_cont_a : ContinuousAt (Function.uncurry F) (s₀, a s₀))
    (hF_cont_b : ContinuousAt (Function.uncurry F) (s₀, b s₀))
    (hs : s ∈ 𝓝 s₀)
    (hF_int_mid : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (a s₀) (b s₀))
    (hF_int_left : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (a x) (a s₀))
    (hF_int_right : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (b s₀) (b x))
    (hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ι (a s₀) (b s₀))))
    (h_bound : ∀ᵐ z ∂volume.restrict (Ι (a s₀) (b s₀)), ∀ x ∈ s, ‖F' x z‖ ≤ bound z)
    (bound_integrable : IntervalIntegrable bound volume (a s₀) (b s₀))
    (h_diff : ∀ᵐ z ∂volume.restrict (Ι (a s₀) (b s₀)), ∀ x ∈ s, HasDerivAt (F · z) (F' x z) x) :
    deriv (fun x ↦ ∫ z in a x..b x, F x z) s₀ =
      b' • F s₀ (b s₀) - a' • F s₀ (a s₀) + ∫ z in a s₀..b s₀, F' s₀ z :=
  (hasDerivAt_integral_variable_limits
    ha hb hF_cont_a hF_cont_b hs hF_int_mid hF_int_left hF_int_right
    hF'_meas h_bound bound_integrable h_diff).deriv

section CompactBox

/-- Auxiliary lemma: a rectangle `Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc m M` is a neighborhood of `(s₀, z₀)`
whenever `0 < δ` and `m < z₀ < M`. -/
private lemma box_mem_nhds {s₀ δ m M z₀ : ℝ}
    (hδ : 0 < δ) (hm : m < z₀) (hM : z₀ < M) :
    Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc m M ∈ 𝓝 (s₀, z₀) := by
  rw [nhds_prod_eq]
  exact Filter.prod_mem_prod
    (Icc_mem_nhds (by linarith) (by linarith))
    (Icc_mem_nhds hm hM)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Auxiliary lemma: slice continuity of `F x` on `Icc m M` from joint continuity on the rectangle
`Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc m M`. -/
private lemma continuousOn_slice {F : ℝ → ℝ → E} {s₀ δ m M x : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc m M))
    (hx : x ∈ Icc (s₀ - δ) (s₀ + δ)) :
    ContinuousOn (F x) (Icc m M) :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hz ↦ ⟨hx, hz⟩

/-- Leibniz integral rule with variable lower and upper limits on a compact rectangle
`Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc m M`. Continuity of `F` and `F'` on the rectangle yields the
integrability and uniform derivative bound automatically via compactness. -/
theorem hasDerivAt_integral_variable_limits_of_continuousOn
    {F F' : ℝ → ℝ → E} {a b : ℝ → ℝ} {s₀ a' b' δ m M : ℝ}
    (hδ : 0 < δ)
    (ha : HasDerivAt a a' s₀)
    (hb : HasDerivAt b b' s₀)
    (ham : m < a s₀) (haM : a s₀ < M)
    (hbm : m < b s₀) (hbM : b s₀ < M)
    (hF : ContinuousOn (Function.uncurry F) (Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc m M))
    (hF' : ContinuousOn (Function.uncurry F') (Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc m M))
    (hdiff : ∀ x ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ z ∈ Icc m M, HasDerivAt (F · z) (F' x z) x) :
    HasDerivAt (fun x ↦ ∫ z in a x..b x, F x z)
      (b' • F s₀ (b s₀) - a' • F s₀ (a s₀) + ∫ z in a s₀..b s₀, F' s₀ z) s₀ := by
  have hs : Ioo (s₀ - δ) (s₀ + δ) ∈ 𝓝 s₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hs_Icc : Icc (s₀ - δ) (s₀ + δ) ∈ 𝓝 s₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hs₀_mem : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have ha₀_mem : a s₀ ∈ Icc m M := ⟨ham.le, haM.le⟩
  have hb₀_mem : b s₀ ∈ Icc m M := ⟨hbm.le, hbM.le⟩
  have ha_ev : ∀ᶠ x in 𝓝 s₀, a x ∈ Icc m M :=
    ha.continuousAt.eventually (Icc_mem_nhds ham haM)
  have hb_ev : ∀ᶠ x in 𝓝 s₀, b x ∈ Icc m M :=
    hb.continuousAt.eventually (Icc_mem_nhds hbm hbM)
  have hF_cont_a : ContinuousAt (Function.uncurry F) (s₀, a s₀) :=
    hF.continuousAt (box_mem_nhds hδ ham haM)
  have hF_cont_b : ContinuousAt (Function.uncurry F) (s₀, b s₀) :=
    hF.continuousAt (box_mem_nhds hδ hbm hbM)
  have hF_int_mid : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (a s₀) (b s₀) := by
    filter_upwards [hs_Icc] with x hx
    exact ((continuousOn_slice hF hx).mono (uIcc_subset_Icc ha₀_mem hb₀_mem)).intervalIntegrable
  have hF_int_left : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (a x) (a s₀) := by
    filter_upwards [hs_Icc, ha_ev] with x hx hax
    exact ((continuousOn_slice hF hx).mono (uIcc_subset_Icc hax ha₀_mem)).intervalIntegrable
  have hF_int_right : ∀ᶠ x in 𝓝 s₀, IntervalIntegrable (F x) volume (b s₀) (b x) := by
    filter_upwards [hs_Icc, hb_ev] with x hx hbx
    exact ((continuousOn_slice hF hx).mono (uIcc_subset_Icc hb₀_mem hbx)).intervalIntegrable
  have hF'_int : IntervalIntegrable (F' s₀) volume (a s₀) (b s₀) :=
    ((continuousOn_slice hF' hs₀_mem).mono (uIcc_subset_Icc ha₀_mem hb₀_mem)).intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ι (a s₀) (b s₀))) :=
    AEStronglyMeasurable.aestronglyMeasurable_uIoc_iff.mpr
      ⟨hF'_int.1.aestronglyMeasurable, hF'_int.2.aestronglyMeasurable⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'
  have h_bound : ∀ᵐ z ∂volume.restrict (Ι (a s₀) (b s₀)),
      ∀ x ∈ Ioo (s₀ - δ) (s₀ + δ), ‖F' x z‖ ≤ C := by
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun z hz x hx ↦ ?_
    have hz_mem : z ∈ Icc m M := uIcc_subset_Icc ha₀_mem hb₀_mem (uIoc_subset_uIcc hz)
    exact hC (x, z) ⟨Ioo_subset_Icc_self hx, hz_mem⟩
  have h_diff : ∀ᵐ z ∂volume.restrict (Ι (a s₀) (b s₀)),
      ∀ x ∈ Ioo (s₀ - δ) (s₀ + δ), HasDerivAt (F · z) (F' x z) x := by
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun z hz x hx ↦ ?_
    exact hdiff x hx z (uIcc_subset_Icc ha₀_mem hb₀_mem (uIoc_subset_uIcc hz))
  exact hasDerivAt_integral_variable_limits
    ha hb hF_cont_a hF_cont_b hs hF_int_mid hF_int_left hF_int_right
    hF'_meas h_bound intervalIntegrable_const h_diff

/-- Formula for `deriv` of an interval integral with variable limits on a compact rectangle. -/
theorem deriv_integral_variable_limits_of_continuousOn
    {F F' : ℝ → ℝ → E} {a b : ℝ → ℝ} {s₀ a' b' δ m M : ℝ}
    (hδ : 0 < δ)
    (ha : HasDerivAt a a' s₀)
    (hb : HasDerivAt b b' s₀)
    (ham : m < a s₀) (haM : a s₀ < M)
    (hbm : m < b s₀) (hbM : b s₀ < M)
    (hF : ContinuousOn (Function.uncurry F) (Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc m M))
    (hF' : ContinuousOn (Function.uncurry F') (Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc m M))
    (hdiff : ∀ x ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ z ∈ Icc m M, HasDerivAt (F · z) (F' x z) x) :
    deriv (fun x ↦ ∫ z in a x..b x, F x z) s₀ =
      b' • F s₀ (b s₀) - a' • F s₀ (a s₀) + ∫ z in a s₀..b s₀, F' s₀ z :=
  (hasDerivAt_integral_variable_limits_of_continuousOn
    hδ ha hb ham haM hbm hbM hF hF' hdiff).deriv

/-- Leibniz integral rule with a fixed lower limit `a` and variable upper limit `b` on a compact
rectangle `Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc m M`. -/
theorem hasDerivAt_integral_variable_right_of_continuousOn
    {F F' : ℝ → ℝ → E} {b : ℝ → ℝ} {a s₀ b' δ m M : ℝ}
    (hδ : 0 < δ)
    (hb : HasDerivAt b b' s₀)
    (ham : m < a) (haM : a < M)
    (hbm : m < b s₀) (hbM : b s₀ < M)
    (hF : ContinuousOn (Function.uncurry F) (Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc m M))
    (hF' : ContinuousOn (Function.uncurry F') (Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc m M))
    (hdiff : ∀ x ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ z ∈ Icc m M, HasDerivAt (F · z) (F' x z) x) :
    HasDerivAt (fun x ↦ ∫ z in a..b x, F x z)
      (b' • F s₀ (b s₀) + ∫ z in a..b s₀, F' s₀ z) s₀ := by
  simpa only [zero_smul, sub_zero] using
    hasDerivAt_integral_variable_limits_of_continuousOn
      hδ (hasDerivAt_const s₀ a) hb ham haM hbm hbM hF hF' hdiff

/-- Leibniz integral rule with a variable lower limit `a` and fixed upper limit `b` on a compact
rectangle `Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc m M`. -/
theorem hasDerivAt_integral_variable_left_of_continuousOn
    {F F' : ℝ → ℝ → E} {a : ℝ → ℝ} {b s₀ a' δ m M : ℝ}
    (hδ : 0 < δ)
    (ha : HasDerivAt a a' s₀)
    (ham : m < a s₀) (haM : a s₀ < M)
    (hbm : m < b) (hbM : b < M)
    (hF : ContinuousOn (Function.uncurry F) (Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc m M))
    (hF' : ContinuousOn (Function.uncurry F') (Icc (s₀ - δ) (s₀ + δ) ×ˢ Icc m M))
    (hdiff : ∀ x ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ z ∈ Icc m M, HasDerivAt (F · z) (F' x z) x) :
    HasDerivAt (fun x ↦ ∫ z in a x..b, F x z)
      (-(a' • F s₀ (a s₀)) + ∫ z in a s₀..b, F' s₀ z) s₀ := by
  simpa only [zero_smul, zero_sub] using
    hasDerivAt_integral_variable_limits_of_continuousOn
      hδ ha (hasDerivAt_const s₀ b) ham haM hbm hbM hF hF' hdiff

end CompactBox

end VariableLimits

/-- Concrete non-vacuity witness for the variable-limits Leibniz rule: for every `s₀ : ℝ`
(covering both `-s₀ ≤ s₀ ^ 2` and `s₀ ^ 2 < -s₀`), the integral `s ↦ ∫ z in (-s)..(s ^ 2), (s + z)`
has derivative `2 * s₀ ^ 3 + 3 * s₀ ^ 2 + s₀` at `s₀`. -/
theorem hasDerivAt_integral_add_variable_limits (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ z in (-s)..(s ^ 2), (s + z))
      (2 * s₀ ^ 3 + 3 * s₀ ^ 2 + s₀) s₀ := by
  have ha : HasDerivAt (fun s : ℝ ↦ -s) (-1) s₀ := (hasDerivAt_id s₀).neg
  have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * s₀) s₀ := by
    simpa using (hasDerivAt_pow 2 s₀)
  have h := hasDerivAt_integral_variable_limits_of_continuousOn
    (F := fun s z : ℝ ↦ s + z)
    (F' := fun _ _ : ℝ ↦ (1 : ℝ))
    (a := fun s : ℝ ↦ -s)
    (b := fun s : ℝ ↦ s ^ 2)
    (s₀ := s₀) (δ := 1)
    (m := min (-s₀) (s₀ ^ 2) - 1)
    (M := max (-s₀) (s₀ ^ 2) + 1)
    zero_lt_one ha hb
    (by linarith [min_le_left (-s₀) (s₀ ^ 2)])
    (by linarith [le_max_left (-s₀) (s₀ ^ 2)])
    (by linarith [min_le_right (-s₀) (s₀ ^ 2)])
    (by linarith [le_max_right (-s₀) (s₀ ^ 2)])
    (continuous_fst.add continuous_snd).continuousOn
    continuous_const.continuousOn
    (fun x _ z _ ↦ by simpa using (hasDerivAt_id x).add_const z)
  have hval :
      (2 * s₀) • (s₀ + s₀ ^ 2) - (-1 : ℝ) • (s₀ + -s₀) + ∫ _ in (-s₀)..(s₀ ^ 2), (1 : ℝ) =
        2 * s₀ ^ 3 + 3 * s₀ ^ 2 + s₀ := by
    rw [integral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rwa [hval] at h

end

end intervalIntegral
