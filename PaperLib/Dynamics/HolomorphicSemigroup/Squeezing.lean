module

public import PaperLib.Dynamics.HolomorphicSemigroup.Generator

import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Exponentially Squeezing Semigroups and Sectorial Analytic Extensions

This module develops quantitative squeezing and sectorial analyticity criteria for continuous
one-parameter holomorphic semigroups on `Metric.ball (0 : ℂ) 1`: exponentially squeezing semigroups
and their generator characterization via `Re(dslope f 0 z)`, function and class squeezing ratios
$K(f)$ and $K(\mathcal{F})$ with sharpness, open complex sectors, sectorial analytic extensions,
the Elin–Shoikhet–Tarkhanov characterization of sectorial extendability via `|(dslope f 0 z).arg|`,
and the class argument supremum constant $B(\mathcal{F})$ with maximality of the extension angle.

## Main declarations

- `Complex.IsExponentiallySqueezing`, `Complex.isExponentiallySqueezing_iff_re_dslope_ge`,
  `Complex.isExponentiallySqueezing_iff_re_div_ge`, `Complex.isExponentiallySqueezing_tfae`.
- `Complex.functionSqueezingConstant`, `Complex.squeezingConstant`,
  `Complex.isExponentiallySqueezing_iff_le_functionSqueezingConstant`,
  `Complex.isExponentiallySqueezing_squeezingConstant_of_mem`,
  `Complex.exists_not_isExponentiallySqueezing_of_squeezingConstant_lt`.
- `Complex.openSector`, `Complex.isOpen_openSector`, `Complex.isConnected_openSector`,
  `Complex.convex_openSector`, `Complex.HasSectorAnalyticExtension`,
  `Complex.sectorFlowOfCaratheodory`.
- `Complex.hasSectorAnalyticExtension_semigroupOfCaratheodory_iff`,
  `Complex.hasSectorAnalyticExtension_iff_abs_arg_dslope_le`,
  `Complex.hasSectorAnalyticExtension_iff_abs_arg_div_le`,
  `Complex.hasSectorAnalyticExtension_tfae`,
  `Complex.exists_isInfinitesimalGeneratorOf_hasSectorAnalyticExtension_not_abs_arg_div_le`.
- `Complex.argSupConstant`, `Complex.hasSectorAnalyticExtension_of_argSupConstant_lt_one`,
  `Complex.exists_not_hasSectorAnalyticExtension_of_gt`.
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Auxiliary argument helpers -/

section Helpers

private lemma re_conj_mul_neg_mul_self (z c : ℂ) :
    (starRingEnd ℂ z * -(z * c)).re = -(‖z‖ ^ 2 * c.re) := by
  have hzz : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [conj_mul']; push_cast; rfl
  rw [show starRingEnd ℂ z * -(z * c) = -(((‖z‖ ^ 2 : ℝ) : ℂ) * c) by linear_combination -c * hzz,
    neg_re, re_ofReal_mul]

private lemma forall_le_re_dslope_iff_div {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (k : ℝ) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, k ≤ (dslope f 0 z).re) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, k ≤ (f z / z).re := by
  refine ⟨fun h z hz ↦ by rw [← hf.dslope_eq_div hz.2]; exact h z hz.1, fun h z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0
    have htend : Tendsto (fun w : ℂ ↦ (dslope f 0 w).re) (𝓝[≠] (0 : ℂ)) (𝓝 (dslope f 0 0).re) :=
      (Complex.continuous_re.continuousAt.comp ((hf.differentiableOn_dslope.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt)).tendsto.mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self one_pos)),
      self_mem_nhdsWithin] with w hw hne
    rw [hf.dslope_eq_div hne]; exact h w ⟨hw, hne⟩
  · rw [hf.dslope_eq_div hz0]; exact h z ⟨hz, hz0⟩

private lemma re_exp_mul_I_mul_eq (β : ℝ) (w : ℂ) :
    (Complex.exp ((β : ℂ) * I) * w).re = ‖w‖ * Real.cos (β + w.arg) := by
  have hw : Complex.exp ((β : ℂ) * I) * w =
      ((‖w‖ : ℝ) : ℂ) * Complex.exp (((β + w.arg : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
    rw [← mul_left_comm, ← Complex.exp_add]; push_cast; ring_nf
  rw [hw, re_ofReal_mul, Complex.exp_mul_I, add_re, Complex.cos_ofReal_re, mul_re,
    Complex.sin_ofReal_re, I_re, Complex.sin_ofReal_im, I_im]; ring

private lemma re_exp_mul_I_mul_nonneg_of_abs_arg_le {α β : ℝ} {w : ℂ}
    (hβ : |β| ≤ Real.pi * (1 - α) / 2) (hw : |w.arg| ≤ Real.pi * α / 2) :
    0 ≤ (Complex.exp ((β : ℂ) * I) * w).re := by
  rw [re_exp_mul_I_mul_eq]
  exact mul_nonneg (norm_nonneg w)
    (Real.cos_nonneg_of_mem_Icc (abs_le.mp ((abs_add_le β w.arg).trans (by linarith))))

private lemma abs_arg_le_of_forall_re_exp_mul_nonneg {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {w : ℂ}
    (hw : 0 < w.re)
    (h : ∀ β : ℝ, |β| < Real.pi * (1 - α) / 2 → 0 ≤ (Complex.exp ((β : ℂ) * I) * w).re) :
    |w.arg| ≤ Real.pi * α / 2 := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hw; exact lt_irrefl 0 hw
  have harg_lt : |w.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
  by_contra hnot; push Not at hnot
  let r : ℝ := (Real.pi * (1 - α) / 2 + (Real.pi / 2 - |w.arg|)) / 2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr_pos : 0 < r := by dsimp only [r]; nlinarith [hα.2]
  have hr_gt : Real.pi / 2 - |w.arg| < r := by dsimp only [r]; linarith
  have hr_lt : r < Real.pi * (1 - α) / 2 := by dsimp only [r]; linarith
  let β : ℝ := if 0 ≤ w.arg then r else -r
  have hcos_neg : Real.cos (β + w.arg) < 0 := by
    dsimp only [β]
    split_ifs with h0
    · exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [abs_of_nonneg h0])
        (by nlinarith [hα.1, abs_of_nonneg h0])
    · push Not at h0; rw [← Real.cos_neg]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [abs_of_neg h0])
        (by nlinarith [hα.1, abs_of_neg h0])
  have hnn := h β (by dsimp only [β]; split_ifs <;> simp [abs_of_pos hr_pos, hr_lt])
  rw [re_exp_mul_I_mul_eq] at hnn
  linarith [mul_neg_of_pos_of_neg (norm_pos_iff.mpr hw_ne) hcos_neg]

end Helpers

/-! ### Exponentially squeezing semigroups and squeezing ratio -/

section ExponentialSqueezing

/-- A continuous one-parameter holomorphic semigroup `φ` on `Metric.ball (0 : ℂ) 1` is
exponentially squeezing with rate `k > 0` if `‖φ t z‖ ≤ Real.exp (-k * t) * ‖z‖` for `t ≥ 0`. -/
def IsExponentiallySqueezing (φ : ℝ → ℂ → ℂ) (k : ℝ) : Prop :=
  IsHolomorphicSemigroup φ ∧ 0 < k ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃z : ℂ⦄, z ∈ Metric.ball (0 : ℂ) 1 →
      ‖φ t z‖ ≤ Real.exp (-k * t) * ‖z‖

/-- Definitional characterization of `Complex.IsExponentiallySqueezing`. -/
@[simp, grind =]
theorem isExponentiallySqueezing_iff {φ : ℝ → ℂ → ℂ} {k : ℝ} :
    IsExponentiallySqueezing φ k ↔
      IsHolomorphicSemigroup φ ∧ 0 < k ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃z : ℂ⦄, z ∈ Metric.ball (0 : ℂ) 1 →
          ‖φ t z‖ ≤ Real.exp (-k * t) * ‖z‖ := Iff.rfl

section SqueezingAPI
variable {φ : ℝ → ℂ → ℂ} {k : ℝ}

/-- Semigroup projection of `Complex.IsExponentiallySqueezing`. -/
theorem IsExponentiallySqueezing.isHolomorphicSemigroup (h : IsExponentiallySqueezing φ k) :
    IsHolomorphicSemigroup φ := h.1

/-- Positivity of the exponential squeezing rate `k`. -/
theorem IsExponentiallySqueezing.k_pos (h : IsExponentiallySqueezing φ k) : 0 < k := h.2.1

/-- Exponential contraction bound `‖φ t z‖ ≤ Real.exp (-k * t) * ‖z‖`. -/
theorem IsExponentiallySqueezing.norm_le (h : IsExponentiallySqueezing φ k) {t : ℝ} (ht : 0 ≤ t)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖φ t z‖ ≤ Real.exp (-k * t) * ‖z‖ := h.2.2 ht hz

/-- Every exponentially squeezing semigroup fixes the origin for all `t ≥ 0`. -/
theorem IsExponentiallySqueezing.map_zero (h : IsExponentiallySqueezing φ k) {t : ℝ} (ht : 0 ≤ t) :
    φ t 0 = 0 :=
  norm_le_zero_iff.mp (by simpa using h.norm_le ht (mem_ball_self one_pos))

/-- Monotonicity of `Complex.IsExponentiallySqueezing` in the squeezing rate `k`. -/
theorem IsExponentiallySqueezing.mono {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hle : k₁ ≤ k₂)
    (h : IsExponentiallySqueezing φ k₂) : IsExponentiallySqueezing φ k₁ :=
  ⟨h.isHolomorphicSemigroup, hk₁, fun _ ht _ hz ↦ (h.norm_le ht hz).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _))⟩
end SqueezingAPI

section SqueezingCriterion
variable {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {k : ℝ}

/-- **Generator criterion for exponential squeezing (`dslope` form).** -/
theorem isExponentiallySqueezing_iff_re_dslope_ge (hf : IsNormalizedGenerator f)
    (hgen : IsInfinitesimalGeneratorOf f φ) (hk : 0 < k) :
    IsExponentiallySqueezing φ k ↔ ∀ z ∈ Metric.ball (0 : ℂ) 1, k ≤ (dslope f 0 z).re := by
  constructor
  · intro hsq
    refine (forall_le_re_dslope_iff_div hf.isNormalizedAnalytic k).mpr fun z hz ↦ ?_
    have hnsq := hasDerivWithinAt_norm_sq (by
      simpa [hgen.isHolomorphicSemigroup.zero_apply hz.1] using hgen.hasDerivWithinAt hz.1 le_rfl)
    rw [hgen.isHolomorphicSemigroup.zero_apply hz.1, hf.isNormalizedAnalytic.eq_mul_dslope z,
      re_conj_mul_neg_mul_self] at hnsq
    have hexp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-2 * k * s) * ‖z‖ ^ 2)
        (-2 * k * ‖z‖ ^ 2) (Set.Ici 0) 0 :=
      ((by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 * k)).exp :
        HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * k * s)) (-2 * k) 0).mul_const _).hasDerivWithinAt
    have hd_nonpos : 2 * -(‖z‖ ^ 2 * (dslope f 0 z).re) - -2 * k * ‖z‖ ^ 2 ≤ 0 :=
      le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp (hnsq.sub hexp)).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := Ici 0 \ {0}) fun _ ht ↦ ⟨ht.le, ht.ne'⟩))
        (by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          simp only [slope_def_field, Pi.sub_apply, sub_zero,
            hgen.isHolomorphicSemigroup.zero_apply hz.1, mul_zero, Real.exp_zero, one_mul, sub_self]
          have hsq_le : ‖φ t z‖ ^ 2 ≤ Real.exp (-2 * k * t) * ‖z‖ ^ 2 := by
            have h1 : ‖φ t z‖ ^ 2 ≤ Real.exp (-k * t) ^ 2 * ‖z‖ ^ 2 := by
              nlinarith [hsq.norm_le ht.le hz.1, norm_nonneg (φ t z), Real.exp_pos (-k * t),
                norm_nonneg z, mul_pow (Real.exp (-k * t)) ‖z‖ 2]
            rwa [← Real.exp_nat_mul, show (2 : ℕ) * (-k * t) = -2 * k * t by push_cast; ring] at h1
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq_le) ht.le)
    rw [← hf.isNormalizedAnalytic.dslope_eq_div hz.2]
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hz.2)]
  · intro hre
    refine ⟨hgen.isHolomorphicSemigroup, hk, fun t ht z hz ↦ ?_⟩
    let E : ℝ → ℝ := fun s ↦ Real.exp (2 * k * s) * ‖φ s z‖ ^ 2
    have hEd : ∀ s > 0, HasDerivAt E
        (2 * Real.exp (2 * k * s) * ‖φ s z‖ ^ 2 * (k - (dslope f 0 (φ s z)).re)) s := fun s hs ↦
      ((by simpa using ((hasDerivAt_id s).const_mul (2 * k)).exp :
          HasDerivAt (fun r : ℝ ↦ Real.exp (2 * k * r)) (Real.exp (2 * k * s) * (2 * k)) s).mul
        (hasDerivAt_norm_sq (hgen.hasDerivAt hz hs))).congr_deriv (by
          rw [hf.isNormalizedAnalytic.eq_mul_dslope (φ s z), re_conj_mul_neg_mul_self]; ring)
    have hE_anti : AntitoneOn E (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        ((Continuous.continuousOn (by fun_prop)).mul
          ((continuous_norm.comp_continuousOn (hgen.continuousOn_t hz)).pow 2))
        (fun s hs ↦ (hEd s (by rwa [interior_Ici] at hs)).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          have hs' : 0 < s := by rwa [interior_Ici] at hs
          rw [(hEd s hs').deriv]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) (sq_nonneg _))
            (sub_nonpos.mpr (hre _ (hgen.isHolomorphicSemigroup.mem_ball hs'.le hz)))
    have hEt : E t ≤ E 0 := hE_anti le_rfl ht ht
    dsimp only [E] at hEt
    rw [mul_zero, Real.exp_zero, one_mul, hgen.isHolomorphicSemigroup.zero_apply hz] at hEt
    have hsq : ‖φ t z‖ ^ 2 ≤ (Real.exp (-k * t) * ‖z‖) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-k * t) = -(2 * k * t) by push_cast; ring]
      calc ‖φ t z‖ ^ 2 = Real.exp (-(2 * k * t)) * (Real.exp (2 * k * t) * ‖φ t z‖ ^ 2) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(2 * k * t)) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hEt (Real.exp_pos _).le
    nlinarith [norm_nonneg (φ t z), mul_nonneg (Real.exp_pos (-k * t)).le (norm_nonneg z)]

/-- **Generator criterion for exponential squeezing (punctured-disc form).** -/
theorem isExponentiallySqueezing_iff_re_div_ge (hf : IsNormalizedGenerator f)
    (hgen : IsInfinitesimalGeneratorOf f φ) (hk : 0 < k) :
    IsExponentiallySqueezing φ k ↔ ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, k ≤ (f z / z).re :=
  (isExponentiallySqueezing_iff_re_dslope_ge hf hgen hk).trans
    (forall_le_re_dslope_iff_div hf.isNormalizedAnalytic k)

/-- **Equivalence (`List.TFAE`) for exponential squeezing.** -/
theorem isExponentiallySqueezing_tfae (hf : IsNormalizedGenerator f)
    (hgen : IsInfinitesimalGeneratorOf f φ) (hk : 0 < k) :
    List.TFAE [IsExponentiallySqueezing φ k, ∀ z ∈ Metric.ball (0 : ℂ) 1, k ≤ (dslope f 0 z).re,
      ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, k ≤ (f z / z).re] := by
  tfae_have 1 ↔ 2 := isExponentiallySqueezing_iff_re_dslope_ge hf hgen hk
  tfae_have 1 ↔ 3 := isExponentiallySqueezing_iff_re_div_ge hf hgen hk
  tfae_finish
end SqueezingCriterion

/-- Individual squeezing constant $K(f) = \inf_{\mathbb{D}} \mathrm{Re}(\mathrm{dslope}\,f\,0)$. -/
noncomputable def functionSqueezingConstant (f : ℂ → ℂ) : ℝ :=
  sInf ((fun z : ℂ ↦ (dslope f 0 z).re) '' Metric.ball (0 : ℂ) 1)

/-- Definitional formula for `Complex.functionSqueezingConstant`. -/
theorem functionSqueezingConstant_def (f : ℂ → ℂ) : functionSqueezingConstant f =
    sInf ((fun z : ℂ ↦ (dslope f 0 z).re) '' Metric.ball (0 : ℂ) 1) := by rfl

/-- Uniform squeezing constant $K(\mathcal{F}) = \inf_{f \in \mathcal{F}} K(f)$ of `ℱ`. -/
noncomputable def squeezingConstant (ℱ : Set (ℂ → ℂ)) : ℝ := sInf (functionSqueezingConstant '' ℱ)

/-- Definitional formula for `Complex.squeezingConstant`. -/
theorem squeezingConstant_def (ℱ : Set (ℂ → ℂ)) :
    squeezingConstant ℱ = sInf (functionSqueezingConstant '' ℱ) := by rfl

section SqueezingConstantsAPI
variable {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {ℱ : Set (ℂ → ℂ)} {k : ℝ}

/-- Boundedness below of `(dslope f 0 ·).re '' Metric.ball 0 1` for a normalized generator. -/
theorem bddBelow_image_re_dslope_of_isNormalizedGenerator (hf : IsNormalizedGenerator f) :
    BddBelow ((fun z : ℂ ↦ (dslope f 0 z).re) '' Metric.ball (0 : ℂ) 1) :=
  ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact (hf.isNormalizedCaratheodory_dslope.re_pos hz).le⟩

/-- Lower-bound characterization of `Complex.functionSqueezingConstant`. -/
theorem le_functionSqueezingConstant_iff (hf : IsNormalizedGenerator f) :
    k ≤ functionSqueezingConstant f ↔ ∀ z ∈ Metric.ball (0 : ℂ) 1, k ≤ (dslope f 0 z).re := by
  rw [functionSqueezingConstant_def, le_csInf_iff
    (bddBelow_image_re_dslope_of_isNormalizedGenerator hf) ⟨_, 0, mem_ball_self one_pos, rfl⟩]
  exact ⟨fun h z hz ↦ h _ ⟨z, hz, rfl⟩, fun h _ ⟨z, hz, hEq⟩ ↦ hEq ▸ h z hz⟩

/-- Pointwise bound `functionSqueezingConstant f ≤ (dslope f 0 z).re` on `Metric.ball 0 1`. -/
theorem functionSqueezingConstant_le_re_dslope (hf : IsNormalizedGenerator f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : functionSqueezingConstant f ≤ (dslope f 0 z).re :=
  csInf_le (bddBelow_image_re_dslope_of_isNormalizedGenerator hf) ⟨z, hz, rfl⟩

/-- Nonnegativity `0 ≤ functionSqueezingConstant f` for every normalized generator. -/
theorem functionSqueezingConstant_nonneg (hf : IsNormalizedGenerator f) :
    0 ≤ functionSqueezingConstant f :=
  (le_functionSqueezingConstant_iff hf).mpr fun _ hz ↦
    (hf.isNormalizedCaratheodory_dslope.re_pos hz).le

/-- Upper bound `functionSqueezingConstant f ≤ 1` for every normalized generator. -/
theorem functionSqueezingConstant_le_one (hf : IsNormalizedGenerator f) :
    functionSqueezingConstant f ≤ 1 := by
  have h := functionSqueezingConstant_le_re_dslope hf (mem_ball_self one_pos)
  rwa [hf.isNormalizedAnalytic.dslope_zero, one_re] at h

/-- Punctured-disc formula for `Complex.functionSqueezingConstant` on normalized analytic maps. -/
theorem functionSqueezingConstant_eq_sInf_div (hf : IsNormalizedAnalytic f) :
    functionSqueezingConstant f =
      sInf ((fun z : ℂ ↦ (f z / z).re) '' (Metric.ball (0 : ℂ) 1 \ {0})) := by
  let S₁ : Set ℝ := (fun z : ℂ ↦ (dslope f 0 z).re) '' Metric.ball (0 : ℂ) 1
  let S₂ : Set ℝ := (fun z : ℂ ↦ (f z / z).re) '' (Metric.ball (0 : ℂ) 1 \ {0})
  have hlb : ∀ m : ℝ, m ∈ lowerBounds S₁ ↔ m ∈ lowerBounds S₂ := fun m ↦ by
    have h₁ : m ∈ lowerBounds S₁ ↔ ∀ z ∈ Metric.ball (0 : ℂ) 1, m ≤ (dslope f 0 z).re :=
      ⟨fun hm z hz ↦ hm ⟨z, hz, rfl⟩, fun hm _ ⟨z, hz, hEq⟩ ↦ hEq ▸ hm z hz⟩
    have h₂ : m ∈ lowerBounds S₂ ↔ ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, m ≤ (f z / z).re :=
      ⟨fun hm z hz ↦ hm ⟨z, hz, rfl⟩, fun hm _ ⟨z, hz, hEq⟩ ↦ hEq ▸ hm z hz⟩
    rw [h₁, h₂]; exact forall_le_re_dslope_iff_div hf m
  by_cases hbdd : BddBelow S₁
  · have hbdd₂ : BddBelow S₂ := hbdd.elim fun m hm ↦ ⟨m, (hlb m).mp hm⟩
    exact le_antisymm
      ((le_csInf_iff hbdd₂ ⟨_, 1 / 2, ⟨by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩, rfl⟩).mpr
        fun _ hx ↦ ((hlb (sInf S₁)).mp (fun _ hy ↦ csInf_le hbdd hy)) hx)
      ((le_csInf_iff hbdd ⟨_, 0, mem_ball_self one_pos, rfl⟩).mpr
        fun _ hx ↦ ((hlb (sInf S₂)).mpr (fun _ hy ↦ csInf_le hbdd₂ hy)) hx)
  · rw [functionSqueezingConstant_def, Real.sInf_of_not_bddBelow hbdd,
      Real.sInf_of_not_bddBelow fun ⟨m, hm⟩ ↦ hbdd ⟨m, (hlb m).mpr hm⟩]

/-- Exponential squeezing at rate `k > 0` is equivalent to `k ≤ functionSqueezingConstant f`. -/
theorem isExponentiallySqueezing_iff_le_functionSqueezingConstant (hf : IsNormalizedGenerator f)
    (hgen : IsInfinitesimalGeneratorOf f φ) (hk : 0 < k) :
    IsExponentiallySqueezing φ k ↔ k ≤ functionSqueezingConstant f :=
  (isExponentiallySqueezing_iff_re_dslope_ge hf hgen hk).trans
    (le_functionSqueezingConstant_iff hf).symm

/-- Every squeezing rate of `φ` is bounded above by `functionSqueezingConstant f`. -/
theorem le_functionSqueezingConstant_of_isExponentiallySqueezing (hf : IsNormalizedGenerator f)
    (hgen : IsInfinitesimalGeneratorOf f φ) (hsq : IsExponentiallySqueezing φ k) :
    k ≤ functionSqueezingConstant f :=
  (isExponentiallySqueezing_iff_le_functionSqueezingConstant hf hgen hsq.k_pos).mp hsq

/-- Boundedness below of `functionSqueezingConstant '' ℱ` for a family of normalized generators. -/
theorem bddBelow_image_functionSqueezingConstant (hℱ : ∀ f ∈ ℱ, IsNormalizedGenerator f) :
    BddBelow (functionSqueezingConstant '' ℱ) :=
  ⟨0, by rintro _ ⟨f, hf, rfl⟩; exact functionSqueezingConstant_nonneg (hℱ f hf)⟩

/-- Nonnegativity `0 ≤ squeezingConstant ℱ` for any family of normalized generators. -/
theorem squeezingConstant_nonneg (hℱ : ∀ f ∈ ℱ, IsNormalizedGenerator f) :
    0 ≤ squeezingConstant ℱ := by
  by_cases hne : ℱ.Nonempty
  · exact (le_csInf_iff (bddBelow_image_functionSqueezingConstant hℱ) (hne.image _)).mpr
      fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ functionSqueezingConstant_nonneg (hℱ f hf)
  · rw [not_nonempty_iff_eq_empty.mp hne, squeezingConstant_def, image_empty, Real.sInf_empty]

/-- Member bound `squeezingConstant ℱ ≤ functionSqueezingConstant f` for `f ∈ ℱ`. -/
theorem squeezingConstant_le_functionSqueezingConstant (hℱ : ∀ f ∈ ℱ, IsNormalizedGenerator f)
    (hf : f ∈ ℱ) : squeezingConstant ℱ ≤ functionSqueezingConstant f :=
  csInf_le (bddBelow_image_functionSqueezingConstant hℱ) ⟨f, hf, rfl⟩

/-- Lower-bound characterization of `Complex.squeezingConstant` on a nonempty family. -/
theorem le_squeezingConstant_iff (hℱ : ∀ f ∈ ℱ, IsNormalizedGenerator f) (hne : ℱ.Nonempty) :
    k ≤ squeezingConstant ℱ ↔ ∀ f ∈ ℱ, k ≤ functionSqueezingConstant f := by
  rw [squeezingConstant_def,
    le_csInf_iff (bddBelow_image_functionSqueezingConstant hℱ) (hne.image _)]
  exact ⟨fun h f hf ↦ h _ ⟨f, hf, rfl⟩, fun h _ ⟨f, hf, hEq⟩ ↦ hEq ▸ h f hf⟩

/-- **Uniform exponential squeezing on a class.** -/
theorem isExponentiallySqueezing_squeezingConstant_of_mem
    (hℱ : ∀ f ∈ ℱ, IsNormalizedGenerator f) (hpos : 0 < squeezingConstant ℱ)
    (hf : f ∈ ℱ) (hgen : IsInfinitesimalGeneratorOf f φ) :
    IsExponentiallySqueezing φ (squeezingConstant ℱ) :=
  (isExponentiallySqueezing_iff_le_functionSqueezingConstant (hℱ f hf) hgen hpos).mpr
    (squeezingConstant_le_functionSqueezingConstant hℱ hf)

/-- **Sharpness of the class squeezing constant.** -/
theorem exists_not_isExponentiallySqueezing_of_squeezingConstant_lt
    (hℱ : ∀ f ∈ ℱ, IsNormalizedGenerator f) (hne : ℱ.Nonempty) (hk : squeezingConstant ℱ < k) :
    ∃ f ∈ ℱ, ∀ φ : ℝ → ℂ → ℂ, IsInfinitesimalGeneratorOf f φ → ¬ IsExponentiallySqueezing φ k := by
  obtain ⟨_, ⟨f, hf, rfl⟩, hlt⟩ :=
    (csInf_lt_iff (bddBelow_image_functionSqueezingConstant hℱ) (hne.image _)).mp hk
  exact ⟨f, hf, fun _ hgen hsq ↦
    not_lt_of_ge (le_functionSqueezingConstant_of_isExponentiallySqueezing (hℱ f hf) hgen hsq) hlt⟩
end SqueezingConstantsAPI

/-- Positive witness: `Complex.expNegSemigroup` is exponentially squeezing with rate `1`. -/
theorem isExponentiallySqueezing_expNegSemigroup : IsExponentiallySqueezing expNegSemigroup 1 :=
  ⟨isHolomorphicSemigroup_expNegSemigroup, zero_lt_one, fun t _ z _ ↦ by
    rw [expNegSemigroup_apply, norm_mul, Complex.norm_exp, neg_one_mul]; simp⟩

/-- Negative witness: `Complex.expNegSemigroup` is not exponentially squeezing with rate `2`. -/
theorem not_isExponentiallySqueezing_expNegSemigroup_two :
    ¬ IsExponentiallySqueezing expNegSemigroup 2 := fun h ↦ by
  have hle := h.norm_le zero_le_one (by rw [mem_ball_zero_iff]; norm_num : (1 / 2 : ℂ) ∈ _)
  rw [expNegSemigroup_apply, norm_mul, Complex.norm_exp,
    show (-((1 : ℝ) : ℂ)).re = -1 by simp] at hle
  linarith [mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) * 1 < -1))
    (show (0 : ℝ) < ‖(1 / 2 : ℂ)‖ by norm_num)]

/-- Positive non-vacuity witness for `Complex.IsExponentiallySqueezing`. -/
theorem exists_isExponentiallySqueezing : ∃ φ k, IsExponentiallySqueezing φ k :=
  ⟨expNegSemigroup, 1, isExponentiallySqueezing_expNegSemigroup⟩

/-- Negative non-tautology witness for `Complex.IsExponentiallySqueezing`. -/
theorem exists_not_isExponentiallySqueezing : ∃ φ k, ¬ IsExponentiallySqueezing φ k :=
  ⟨expNegSemigroup, 2, not_isExponentiallySqueezing_expNegSemigroup_two⟩

/-- The squeezing constant of the identity generator `id` is `1`. -/
theorem functionSqueezingConstant_id : functionSqueezingConstant id = 1 :=
  le_antisymm (functionSqueezingConstant_le_one isNormalizedGenerator_id)
    ((le_functionSqueezingConstant_iff isNormalizedGenerator_id).mpr fun z _ ↦ by
      by_cases hz0 : z = 0
      · subst hz0; rw [isNormalizedAnalytic_id.dslope_zero]; norm_num
      · rw [isNormalizedAnalytic_id.dslope_eq_div hz0, id_eq, div_self hz0]; norm_num)

/-- The squeezing constant of the singleton class `{id}` is `1`. -/
theorem squeezingConstant_singleton_id : squeezingConstant {id} = 1 := by
  rw [squeezingConstant_def, image_singleton, csInf_singleton, functionSqueezingConstant_id]

end ExponentialSqueezing

/-! ### Open sectors, analytic extensions, Elin–Shoikhet–Tarkhanov theorem, and $B(\mathcal{F})$ -/

section SectorAnalyticExtension

/-- The open complex sector $\{ \zeta \in \mathbb{C} \setminus \{0\} : |\arg \zeta| < \theta \}$
symmetric about the positive real axis, explicitly excluding `0` where `Complex.arg 0 = 0`. -/
def openSector (θ : ℝ) : Set ℂ := {ζ : ℂ | ζ ≠ 0 ∧ |ζ.arg| < θ}

/-- Definitional membership characterization of `Complex.openSector`. -/
@[simp, grind =]
theorem mem_openSector_iff {θ : ℝ} {ζ : ℂ} : ζ ∈ openSector θ ↔ ζ ≠ 0 ∧ |ζ.arg| < θ := Iff.rfl

/-- Monotonicity of `Complex.openSector` in the half-angle `θ`. -/
theorem openSector_mono {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) : openSector θ₁ ⊆ openSector θ₂ :=
  fun _ hζ ↦ ⟨hζ.1, lt_of_lt_of_le hζ.2 h⟩

/-- For nonpositive half-angle `θ ≤ 0`, `openSector θ` is empty. -/
theorem openSector_eq_empty_of_nonpos {θ : ℝ} (h : θ ≤ 0) : openSector θ = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ hζ ↦ not_lt_of_ge (h.trans (abs_nonneg _)) hζ.2

/-- Every positive real number lies in `openSector θ` for `0 < θ`. -/
theorem ofReal_mem_openSector {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) : (t : ℂ) ∈ openSector θ :=
  ⟨ofReal_ne_zero.mpr ht.ne', by rw [arg_ofReal_of_nonneg ht.le, abs_zero]; exact hθ⟩

/-- `openSector θ` is nonempty whenever `0 < θ`. -/
theorem openSector_nonempty {θ : ℝ} (hθ : 0 < θ) : (openSector θ).Nonempty :=
  ⟨1, by simpa using ofReal_mem_openSector hθ one_pos⟩

/-- For `θ ≤ Real.pi`, `openSector θ` is contained in `Complex.slitPlane`. -/
theorem openSector_subset_slitPlane {θ : ℝ} (hθ : θ ≤ Real.pi) :
    openSector θ ⊆ Complex.slitPlane := fun ζ hζ ↦ by
  rw [mem_slitPlane_iff]; by_contra hnot; push Not at hnot
  have hpi : ζ.arg = Real.pi :=
    arg_eq_pi_iff.mpr ⟨lt_of_le_of_ne hnot.1 fun hre0 ↦ hζ.1 (Complex.ext hre0 hnot.2), hnot.2⟩
  linarith [hζ.2, show |ζ.arg| = Real.pi by rw [hpi, abs_of_pos Real.pi_pos]]

/-- Every polar point `t * exp (β * I)` with `0 < t` and `|β| < θ` lies in `openSector θ`. -/
theorem mul_exp_I_mem_openSector {θ t β : ℝ} (ht : 0 < t) (hβ : |β| < θ) :
    (t : ℂ) * Complex.exp ((β : ℂ) * I) ∈ openSector θ := by
  refine ⟨mul_ne_zero (ofReal_ne_zero.mpr ht.ne') (Complex.exp_ne_zero _), ?_⟩
  by_cases hθ : θ ≤ Real.pi
  · have hβ_mem : β ∈ Set.Ioc (-Real.pi) Real.pi :=
      let h1 := abs_lt.mp (lt_of_lt_of_le hβ hθ); ⟨h1.1, h1.2.le⟩
    rw [arg_real_mul _ ht, Complex.exp_mul_I, arg_cos_add_sin_mul_I hβ_mem]; exact hβ
  · push Not at hθ; exact (abs_arg_le_pi _).trans_lt hθ

/-- For every `θ : ℝ`, `openSector θ` is open in `ℂ`. -/
theorem isOpen_openSector (θ : ℝ) : IsOpen (openSector θ) := by
  by_cases hθ : θ ≤ Real.pi
  · rw [Metric.isOpen_iff]; intro ζ hζ
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
      (isOpen_compl_singleton.mem_nhds hζ.1)
      ((continuous_abs.continuousAt.comp
        (continuousAt_arg (openSector_subset_slitPlane hθ hζ))).eventually (gt_mem_nhds hζ.2)))
    exact ⟨ε, hε, fun _ hw ↦ hball hw⟩
  · push Not at hθ
    rw [show openSector θ = ({0} : Set ℂ)ᶜ by
      ext ζ; simp only [mem_openSector_iff, mem_compl_iff, mem_singleton_iff,
        and_iff_left_iff_imp]; intro _; exact (abs_arg_le_pi ζ).trans_lt hθ]
    exact isOpen_compl_singleton

/-- For every `θ > 0`, `openSector θ` is connected in `ℂ`. -/
theorem isConnected_openSector {θ : ℝ} (hθ : 0 < θ) : IsConnected (openSector θ) := by
  let f : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)
  have hf_img : f '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-θ) θ) = openSector θ := by
    ext ζ
    exact ⟨fun ⟨⟨_, _⟩, ⟨hr, hβ⟩, hEq⟩ ↦ hEq ▸ mul_exp_I_mem_openSector hr (abs_lt.mpr hβ),
      fun hζ ↦ ⟨(‖ζ‖, ζ.arg), ⟨norm_pos_iff.mpr hζ.1, abs_lt.mp hζ.2⟩, norm_mul_exp_arg_mul_I ζ⟩⟩
  rw [← hf_img]
  exact ((isConnected_Ioi).prod (isConnected_Ioo (by linarith))).image f
    (Continuous.continuousOn (by fun_prop))

/-- For `θ ≤ Real.pi / 2`, every `ζ ∈ openSector θ` has strictly positive real part. -/
theorem re_pos_of_mem_openSector {θ : ℝ} (hθ : θ ≤ Real.pi / 2) {ζ : ℂ} (hζ : ζ ∈ openSector θ) :
    0 < ζ.re :=
  (abs_arg_lt_pi_div_two_iff.mp (lt_of_lt_of_le hζ.2 hθ)).resolve_right hζ.1

private lemma mem_openSector_iff_re_pos_and_im_mul_cos_lt {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : θ ≤ Real.pi / 2) {ζ : ℂ} :
    ζ ∈ openSector θ ↔ 0 < ζ.re ∧ |ζ.im| * Real.cos θ < ζ.re * Real.sin θ := by
  have hid : ∀ w : ℂ, 0 < w.re →
      w.re * Real.sin θ - |w.im| * Real.cos θ = ‖w‖ * Real.sin (θ - |w.arg|) := fun w hw ↦ by
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hw; exact lt_irrefl 0 hw
    have harg_lt : |w.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw)
    have hre : w.re = ‖w‖ * Real.cos |w.arg| := by
      rw [Real.cos_abs, cos_arg hw_ne, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw_ne)]
    have hsin_abs : |Real.sin w.arg| = Real.sin |w.arg| := by
      rcases le_total 0 w.arg with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [(abs_lt.mp harg_lt).2]))]
      · rw [abs_of_nonpos h0, ← abs_neg (Real.sin w.arg), ← Real.sin_neg, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
            (by linarith [(abs_lt.mp harg_lt).1]))]
    have him : |w.im| = ‖w‖ * Real.sin |w.arg| := by
      rw [show w.im = ‖w‖ * Real.sin w.arg by
        rw [sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hw_ne)],
        abs_mul, abs_of_nonneg (norm_nonneg w), hsin_abs]
    rw [hre, him, Real.sin_sub]; ring
  constructor
  · intro hζ; have hre := re_pos_of_mem_openSector hθ hζ
    have hpos := mul_pos (norm_pos_iff.mpr hζ.1) (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hζ.2)
      (by linarith [abs_nonneg ζ.arg, Real.pi_pos]))
    exact ⟨hre, by linarith [hid ζ hre]⟩
  · rintro ⟨hre, hineq⟩
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
    have harg_lt : |ζ.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hsin_pos : 0 < Real.sin (θ - |ζ.arg|) :=
      (mul_pos_iff_of_pos_left (norm_pos_iff.mpr hζ_ne)).mp (by linarith [hid ζ hre])
    refine ⟨hζ_ne, ?_⟩; by_contra hle; push Not at hle
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hle)
      (by linarith [Real.pi_pos])]

/-- For `θ ≤ Real.pi / 2`, `openSector θ` is convex over `ℝ`. -/
theorem convex_openSector {θ : ℝ} (hθ : θ ≤ Real.pi / 2) : Convex ℝ (openSector θ) := by
  by_cases hθ0 : 0 < θ
  · intro ζ₁ hζ₁ ζ₂ hζ₂ a b ha hb hab
    rw [mem_openSector_iff_re_pos_and_im_mul_cos_lt hθ0 hθ] at hζ₁ hζ₂ ⊢
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ⟩
    simp only [add_im, add_re, real_smul, im_ofReal_mul, re_ofReal_mul]
    have habs : |a * ζ₁.im + b * ζ₂.im| * Real.cos θ ≤
        a * (|ζ₁.im| * Real.cos θ) + b * (|ζ₂.im| * Real.cos θ) := by
      have h := (abs_add_le (a * ζ₁.im) (b * ζ₂.im)).trans
        (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      nlinarith [mul_le_mul_of_nonneg_right h hcos_nn]
    rcases ha.lt_or_eq with ha' | rfl
    · exact ⟨by nlinarith [hζ₁.1, hζ₂.1], by nlinarith [hζ₁.2, hζ₂.2]⟩
    · simp only [zero_add] at hab; subst hab
      exact ⟨by nlinarith [hζ₂.1], by nlinarith [hζ₂.2]⟩
  · rw [openSector_eq_empty_of_nonpos (not_lt.mp hθ0)]; exact convex_empty

/-- A family `φ : ℝ → ℂ → ℂ` admits an analytic extension to `openSector θ` if there exists
`Φ : ℂ → ℂ → ℂ` holomorphic in `ζ ∈ openSector θ`, acting as a holomorphic self-map of
`Metric.ball (0 : ℂ) 1` for each `ζ ∈ openSector θ`, and agreeing with `φ t` for `t > 0`. -/
def HasSectorAnalyticExtension (φ : ℝ → ℂ → ℂ) (θ : ℝ) : Prop :=
  ∃ Φ : ℂ → ℂ → ℂ,
    (∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableOn ℂ (fun ζ ↦ Φ ζ z) (openSector θ)) ∧
    (∀ ζ ∈ openSector θ,
      DifferentiableOn ℂ (Φ ζ) (Metric.ball 0 1) ∧
        Set.MapsTo (Φ ζ) (Metric.ball 0 1) (Metric.ball 0 1)) ∧
    (∀ t : ℝ, 0 < t → ∀ z ∈ Metric.ball (0 : ℂ) 1, Φ (t : ℂ) z = φ t z)

/-- Definitional characterization of `Complex.HasSectorAnalyticExtension`. -/
@[simp, grind =]
theorem hasSectorAnalyticExtension_iff {φ : ℝ → ℂ → ℂ} {θ : ℝ} :
    HasSectorAnalyticExtension φ θ ↔
      ∃ Φ : ℂ → ℂ → ℂ,
        (∀ z ∈ Metric.ball (0 : ℂ) 1, DifferentiableOn ℂ (fun ζ ↦ Φ ζ z) (openSector θ)) ∧
        (∀ ζ ∈ openSector θ,
          DifferentiableOn ℂ (Φ ζ) (Metric.ball 0 1) ∧
            Set.MapsTo (Φ ζ) (Metric.ball 0 1) (Metric.ball 0 1)) ∧
        (∀ t : ℝ, 0 < t → ∀ z ∈ Metric.ball (0 : ℂ) 1, Φ (t : ℂ) z = φ t z) := Iff.rfl

/-- Restriction monotonicity of `Complex.HasSectorAnalyticExtension` to smaller sectors. -/
theorem HasSectorAnalyticExtension.mono {φ : ℝ → ℂ → ℂ} {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂)
    (hΦ : HasSectorAnalyticExtension φ θ₂) : HasSectorAnalyticExtension φ θ₁ :=
  let ⟨Φ, hζ, hz, heq⟩ := hΦ
  ⟨Φ, fun z hzm ↦ (hζ z hzm).mono (openSector_mono h),
    fun ζ hζm ↦ hz ζ (openSector_mono h hζm), heq⟩

/-- Positive witness: `Complex.expNegSemigroup` extends to `openSector θ` for `θ ≤ Real.pi / 2`. -/
theorem hasSectorAnalyticExtension_expNegSemigroup {θ : ℝ} (hθ : θ ≤ Real.pi / 2) :
    HasSectorAnalyticExtension expNegSemigroup θ :=
  ⟨fun ζ z ↦ Complex.exp (-ζ) * z, fun z _ ↦ differentiableOn_id.neg.cexp.mul_const z,
    fun ζ hζ ↦ ⟨differentiableOn_id.const_mul _, fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp, neg_re]
      have hre := re_pos_of_mem_openSector hθ hζ
      nlinarith [Real.exp_lt_one_iff.mpr (show -ζ.re < 0 by linarith),
        mem_ball_zero_iff.mp hz, norm_nonneg z, Real.exp_pos (-ζ.re)]⟩,
    fun _ _ _ _ ↦ (expNegSemigroup_apply _ _).symm⟩

/-- Negative witness: the constant family `1` admits no extension to `openSector θ` (`θ > 0`). -/
theorem not_hasSectorAnalyticExtension_const_one {θ : ℝ} (hθ : 0 < θ) :
    ¬ HasSectorAnalyticExtension (fun _ _ ↦ (1 : ℂ)) θ := fun ⟨Φ, _, hz, heq⟩ ↦ by
  have h1 := (hz 1 (by simpa using ofReal_mem_openSector hθ one_pos)).2 (mem_ball_self one_pos)
  have h2 := heq 1 one_pos 0 (mem_ball_self one_pos)
  rw [ofReal_one] at h2; rw [h2, mem_ball_zero_iff, norm_one] at h1; exact lt_irrefl 1 h1

/-- Positive non-vacuity witness for `Complex.HasSectorAnalyticExtension`. -/
theorem exists_hasSectorAnalyticExtension : ∃ φ θ, 0 < θ ∧ HasSectorAnalyticExtension φ θ :=
  ⟨expNegSemigroup, Real.pi / 2, by positivity, hasSectorAnalyticExtension_expNegSemigroup le_rfl⟩

/-- Negative non-tautology witness for `Complex.HasSectorAnalyticExtension`. -/
theorem exists_not_hasSectorAnalyticExtension : ∃ φ θ, 0 < θ ∧ ¬ HasSectorAnalyticExtension φ θ :=
  ⟨fun _ _ ↦ 1, Real.pi / 2, by positivity,
    not_hasSectorAnalyticExtension_const_one (by positivity)⟩

/-- Complex-time sector flow `Φ(ζ, z) = h⁻¹(exp(-ζ) * h(z))` via `Complex.starlikeLinearizer`. -/
noncomputable def sectorFlowOfCaratheodory (p : ℂ → ℂ) (ζ z : ℂ) : ℂ :=
  Function.invFunOn (starlikeLinearizer p) (Metric.ball 0 1)
    (Complex.exp (-ζ) * starlikeLinearizer p z)

/-- Definitional formula for `Complex.sectorFlowOfCaratheodory`. -/
theorem sectorFlowOfCaratheodory_def (p : ℂ → ℂ) (ζ z : ℂ) :
    sectorFlowOfCaratheodory p ζ z =
      Function.invFunOn (starlikeLinearizer p) (Metric.ball 0 1)
        (Complex.exp (-ζ) * starlikeLinearizer p z) := by rfl

/-- Along real times `t : ℝ`, `Complex.sectorFlowOfCaratheodory` coincides with
`Complex.semigroupOfCaratheodory`. -/
@[simp, grind =]
theorem sectorFlowOfCaratheodory_ofReal (p : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    sectorFlowOfCaratheodory p (t : ℂ) z = semigroupOfCaratheodory p t z := by
  rw [sectorFlowOfCaratheodory_def, semigroupOfCaratheodory_def]

private lemma frequently_ofReal_pos_nhdsWithin_one :
    ∃ᶠ ζ in 𝓝[≠] (1 : ℂ), ∃ t : ℝ, 0 < t ∧ ζ = (t : ℂ) := by
  let r : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have hr_tend : Tendsto (fun n : ℕ ↦ (r n : ℂ)) atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have h1 : Tendsto r atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1; exact (Complex.continuous_ofReal.tendsto 1).comp h1,
      Eventually.of_forall fun n h ↦ by
        have hre := congrArg Complex.re h; simp only [r, ofReal_re, one_re] at hre
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
  exact hr_tend.frequently ((Eventually.of_forall fun n ↦
    ⟨r n, by dsimp only [r]; positivity, rfl⟩).frequently)

/-- **Elin–Shoikhet–Tarkhanov sector analytic extension theorem (Carathéodory form).** -/
theorem hasSectorAnalyticExtension_semigroupOfCaratheodory_iff {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    HasSectorAnalyticExtension (semigroupOfCaratheodory p) (Real.pi * (1 - α) / 2) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, |(p z).arg| ≤ Real.pi * α / 2 := by
  let θ : ℝ := Real.pi * (1 - α) / 2
  have hθ_pos : 0 < θ := by dsimp only [θ]; nlinarith [Real.pi_pos, hα.2]
  constructor
  · rintro ⟨Φ, hΦ_ζ, hΦ_z, hΦ_eq⟩
    have h1mem : (1 : ℂ) ∈ openSector θ := by
      have h := ofReal_mem_openSector hθ_pos one_pos; rwa [ofReal_one] at h
    have hlin : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ ζ ∈ openSector θ,
        starlikeLinearizer p (Φ ζ z) = Complex.exp (-ζ) * starlikeLinearizer p z := fun z hz ↦ by
      refine (((differentiableOn_starlikeLinearizer hp).comp (hΦ_ζ z hz)
          (fun ζ hζ ↦ (hΦ_z ζ hζ).2 hz)).analyticOnNhd
          (isOpen_openSector θ)).eqOn_of_preconnected_of_frequently_eq
        ((differentiableOn_id.neg.cexp.mul_const _).analyticOnNhd (isOpen_openSector θ))
        (isConnected_openSector hθ_pos).2 h1mem
        (frequently_ofReal_pos_nhdsWithin_one.mono fun ζ ⟨t, ht, hEq⟩ ↦ ?_)
      subst hEq; dsimp only [Function.comp_apply]
      rw [hΦ_eq t ht z hz, starlikeLinearizer_semigroupOfCaratheodory hp ht.le hz]
    have hΦ_eq_flow : ∀ ζ ∈ openSector θ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Φ ζ z = sectorFlowOfCaratheodory p ζ z := fun ζ hζ z hz ↦ by
      rw [sectorFlowOfCaratheodory_def, ← hlin z hz ζ hζ]
      exact ((injOn_starlikeLinearizer hp).leftInvOn_invFunOn ((hΦ_z ζ hζ).2 hz)).symm
    have hΦ_norm : ∀ ζ ∈ openSector θ, ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Φ ζ z‖ ≤ ‖z‖ :=
      fun ζ hζ z hz ↦ IsSchwarzMap.norm_le_norm (isSchwarzMap_iff.mpr
        ⟨(hΦ_z ζ hζ).1, (hΦ_z ζ hζ).2,
          injOn_starlikeLinearizer hp ((hΦ_z ζ hζ).2 (mem_ball_self one_pos))
            (mem_ball_self one_pos)
            (by rw [hlin 0 (mem_ball_self one_pos) ζ hζ, starlikeLinearizer_zero, mul_zero])⟩) hz
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; rw [(isNormalizedCaratheodory_iff.mp hp).2, arg_one, abs_zero]
      nlinarith [Real.pi_pos, hα.1]
    · refine abs_arg_le_of_forall_re_exp_mul_nonneg hα (hp.re_pos hz) fun β hβ ↦ ?_
      let cβ : ℂ := Complex.exp ((β : ℂ) * I)
      let ψ : ℝ → ℂ := fun t ↦ sectorFlowOfCaratheodory p ((t : ℂ) * cβ) z
      have hψ0 : ψ 0 = z := by
        simpa [ψ, sectorFlowOfCaratheodory_def] using
          (injOn_starlikeLinearizer hp).leftInvOn_invFunOn hz
      have hinner : HasDerivAt (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * cβ)) * starlikeLinearizer p z)
          (-(cβ * starlikeLinearizer p z)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) * cβ)) (-cβ) 0 := by
          rw [show (fun t : ℝ ↦ -((t : ℂ) * cβ)) = fun t : ℝ ↦ (t : ℂ) * (-cβ) from
            funext fun _ ↦ (mul_neg _ _).symm]
          simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (-cβ)
        simpa [neg_mul] using (by simpa using h1.cexp :
          HasDerivAt (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * cβ))) (-cβ) 0).mul_const _
      have hdψ : HasDerivAt ψ (-(z * (cβ * p z))) 0 := by
        have hinv' : HasDerivAt (Function.invFunOn (starlikeLinearizer p) (Metric.ball 0 1))
            (deriv (starlikeLinearizer p) z)⁻¹
            (Complex.exp (-(((0 : ℝ) : ℂ) * cβ)) * starlikeLinearizer p z) := by
          simpa using TauCeti.hasDerivAt_invFunOn (differentiableOn_starlikeLinearizer hp)
            isOpen_ball (injOn_starlikeLinearizer hp) hz
        refine (hinv'.scomp (0 : ℝ) hinner).congr_deriv ?_
        have hdz_ne := TauCeti.deriv_ne_zero_of_injOn (differentiableOn_starlikeLinearizer hp)
          isOpen_ball (injOn_starlikeLinearizer hp) hz
        rw [smul_eq_mul, ← mul_deriv_starlikeLinearizer_eq hp hz]; field_simp [hdz_ne]
      have hnsq := hasDerivAt_norm_sq hdψ
      rw [hψ0, re_conj_mul_neg_mul_self] at hnsq
      have hd_nonpos : 2 * -(‖z‖ ^ 2 * (cβ * p z).re) ≤ 0 :=
        le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hnsq).mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht))
          (by
            filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            rw [slope_def_field, sub_zero, hψ0]
            have hmem_sec : (t : ℂ) * cβ ∈ openSector θ := mul_exp_I_mem_openSector ht hβ
            have hle : ‖ψ t‖ ≤ ‖z‖ := by
              rw [show ψ t = Φ ((t : ℂ) * cβ) z from (hΦ_eq_flow _ hmem_sec z hz).symm]
              exact hΦ_norm _ hmem_sec z hz
            exact div_nonpos_of_nonpos_of_nonneg
              (by nlinarith [norm_nonneg (ψ t), norm_nonneg z]) ht.le)
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hz0)]
  · intro harg
    have hmem_img : ∀ ζ ∈ openSector θ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.exp (-ζ) * starlikeLinearizer p z ∈
          starlikeLinearizer p '' Metric.ball (0 : ℂ) 1 := fun ζ hζ z hz ↦ by
      have h := exp_neg_mul_starlikeLinearizer_mem_image hp
        (fun w hw ↦ re_exp_mul_I_mul_nonneg_of_abs_arg_le hζ.2.le (harg w hw))
        (norm_nonneg ζ) hz
      rwa [show -(‖ζ‖ : ℂ) * Complex.exp ((ζ.arg : ℂ) * I) = -ζ by
        rw [neg_mul, norm_mul_exp_arg_mul_I]] at h
    have hinv_diff := (differentiableOn_starlikeLinearizer hp).invFunOn isOpen_ball
      (injOn_starlikeLinearizer hp)
    exact ⟨sectorFlowOfCaratheodory p, fun z hz ↦ hinv_diff.comp
        (differentiableOn_id.neg.cexp.mul_const (starlikeLinearizer p z))
        fun ζ hζ ↦ hmem_img ζ hζ z hz,
      fun ζ hζ ↦ ⟨hinv_diff.comp ((differentiableOn_starlikeLinearizer hp).const_mul
          (Complex.exp (-ζ))) fun z hz ↦ hmem_img ζ hζ z hz,
        fun z hz ↦ Function.invFunOn_mem (hmem_img ζ hζ z hz)⟩,
      fun t _ z _ ↦ sectorFlowOfCaratheodory_ofReal p t z⟩

section SectorExtensionGenerator
variable {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {α : ℝ}

private lemma hasSectorAnalyticExtension_congr_of_isInfinitesimalGeneratorOf {θ : ℝ}
    (hf : IsNormalizedGenerator f) (hgen : IsInfinitesimalGeneratorOf f φ) :
    HasSectorAnalyticExtension φ θ ↔
      HasSectorAnalyticExtension (semigroupOfCaratheodory (dslope f 0)) θ := by
  constructor <;> rintro ⟨Φ, hζ, hz, heq⟩ <;> refine ⟨Φ, hζ, hz, fun t ht z hzm ↦ ?_⟩
  · rw [heq t ht z hzm, eq_semigroupOfCaratheodory_of_isInfinitesimalGeneratorOf hf hgen ht.le hzm]
  · rw [heq t ht z hzm,
      ← eq_semigroupOfCaratheodory_of_isInfinitesimalGeneratorOf hf hgen ht.le hzm]

/-- **Elin–Shoikhet–Tarkhanov sector analytic extension theorem (`dslope` form).** -/
theorem hasSectorAnalyticExtension_iff_abs_arg_dslope_le (hf : IsNormalizedGenerator f)
    (hgen : IsInfinitesimalGeneratorOf f φ) (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    HasSectorAnalyticExtension φ (Real.pi * (1 - α) / 2) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, |(dslope f 0 z).arg| ≤ Real.pi * α / 2 :=
  (hasSectorAnalyticExtension_congr_of_isInfinitesimalGeneratorOf hf hgen).trans
    (hasSectorAnalyticExtension_semigroupOfCaratheodory_iff hf.isNormalizedCaratheodory_dslope hα)

/-- **Elin–Shoikhet–Tarkhanov sector analytic extension theorem (punctured-disc form).** -/
theorem hasSectorAnalyticExtension_iff_abs_arg_div_le (hf : IsNormalizedGenerator f)
    (hgen : IsInfinitesimalGeneratorOf f φ) (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    HasSectorAnalyticExtension φ (Real.pi * (1 - α) / 2) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, |(f z / z).arg| ≤ Real.pi * α / 2 := by
  rw [hasSectorAnalyticExtension_iff_abs_arg_dslope_le hf hgen hα]
  refine ⟨fun h z hz ↦ by rw [← hf.isNormalizedAnalytic.dslope_eq_div hz.2]; exact h z hz.1,
    fun h z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; rw [hf.isNormalizedAnalytic.dslope_zero, arg_one, abs_zero]
    nlinarith [Real.pi_pos, hα.1]
  · rw [hf.isNormalizedAnalytic.dslope_eq_div hz0]; exact h z ⟨hz, hz0⟩

/-- **Equivalence (`List.TFAE`) for sector analytic extension.** -/
theorem hasSectorAnalyticExtension_tfae (hf : IsNormalizedGenerator f)
    (hgen : IsInfinitesimalGeneratorOf f φ) (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    List.TFAE [HasSectorAnalyticExtension φ (Real.pi * (1 - α) / 2),
      ∀ z ∈ Metric.ball (0 : ℂ) 1, |(dslope f 0 z).arg| ≤ Real.pi * α / 2,
      ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, |(f z / z).arg| ≤ Real.pi * α / 2] := by
  tfae_have 1 ↔ 2 := hasSectorAnalyticExtension_iff_abs_arg_dslope_le hf hgen hα
  tfae_have 1 ↔ 3 := hasSectorAnalyticExtension_iff_abs_arg_div_le hf hgen hα
  tfae_finish
end SectorExtensionGenerator

/-- Sharpness of normalization in the Elin–Shoikhet–Tarkhanov sector criterion: there exists a
non-normalized infinitesimal generator `f` whose semigroup `φ` admits an analytic extension to the
entire right half-plane `openSector (Real.pi / 2)`, yet for every `θ < 2` the punctured-disc
argument bound `|(f z / z).arg| ≤ Real.pi * θ / 2` fails on `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem exists_isInfinitesimalGeneratorOf_hasSectorAnalyticExtension_not_abs_arg_div_le :
    ∃ (f : ℂ → ℂ) (φ : ℝ → ℂ → ℂ),
      IsInfinitesimalGeneratorOf f φ ∧
      HasSectorAnalyticExtension φ (Real.pi / 2) ∧
      ∀ θ : ℝ, θ < 2 →
        ∃ z ∈ Metric.ball (0 : ℂ) 1 \ {(0 : ℂ)}, Real.pi * θ / 2 < |(f z / z).arg| := by
  let M : ℂ → ℂ := fun w ↦ (1 - 2 * w) / (2 - w)
  let f : ℂ → ℂ := fun z ↦ (z - (1 / 2 : ℂ)) * (1 - (1 / 2 : ℂ) * z)
  let Φ : ℂ → ℂ → ℂ := fun ζ z ↦ M (Complex.exp (-(3 / 4 : ℂ) * ζ) * M z)
  let φ : ℝ → ℂ → ℂ := fun t z ↦ Φ (t : ℂ) z
  have hden_lb : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → (1 : ℝ) < ‖(2 : ℂ) - w‖ := fun {w} hw ↦ by
    have htri : ‖(2 : ℂ)‖ - ‖w‖ ≤ ‖(2 : ℂ) - w‖ := norm_sub_norm_le _ _
    rw [show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at htri
    linarith [mem_ball_zero_iff.mp hw]
  have hden_ne : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → (2 : ℂ) - w ≠ 0 :=
    fun hw ↦ norm_ne_zero_iff.mp (by linarith [hden_lb hw])
  have hM_maps : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → M w ∈ Metric.ball (0 : ℂ) 1 :=
    fun {w} hw ↦ by
      rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← normSq_eq_norm_sq]
      dsimp only [M]; rw [map_div₀, div_lt_one (normSq_pos.mpr (hden_ne hw))]
      have hw2 : w.re * w.re + w.im * w.im < 1 := by
        have hsq : ‖w‖ ^ 2 < 1 := by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
        rwa [← normSq_eq_norm_sq, normSq_apply] at hsq
      simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, one_re, one_im, re_ofNat, im_ofNat]
      nlinarith
  have hM_inv : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 → M (M w) = w := fun {w} hw ↦ by
    have hd1 := hden_ne hw; have hd2 := hden_ne (hM_maps hw)
    dsimp only [M] at hd2 ⊢; rw [div_eq_iff hd2]; field_simp [hd1]; ring
  have hM_deriv : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 →
      HasDerivAt M (-3 / (2 - w) ^ 2) w := fun {w} hw ↦ by
    have h1 : HasDerivAt (fun u : ℂ ↦ (1 : ℂ) - 2 * u) (-2) w := by
      simpa using ((hasDerivAt_id w).const_mul (2 : ℂ)).const_sub (1 : ℂ)
    have h2 : HasDerivAt (fun u : ℂ ↦ (2 : ℂ) - u) (-1) w := (hasDerivAt_id w).const_sub _
    exact (h1.div h2 (hden_ne hw)).congr_deriv (by field_simp [hden_ne hw]; ring)
  have hM_diff : DifferentiableOn ℂ M (Metric.ball 0 1) :=
    fun _ hw ↦ (hM_deriv hw).differentiableAt.differentiableWithinAt
  have hexp_mem : ∀ {ζ z : ℂ}, 0 ≤ ζ.re → z ∈ Metric.ball (0 : ℂ) 1 →
      Complex.exp (-(3 / 4 : ℂ) * ζ) * M z ∈ Metric.ball (0 : ℂ) 1 := fun {ζ z} hζ hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp,
      show (-(3 / 4 : ℂ) * ζ).re = -(3 / 4 : ℝ) * ζ.re by simp [mul_re]]
    nlinarith [Real.exp_le_one_iff.mpr (show -(3 / 4 : ℝ) * ζ.re ≤ 0 by linarith),
      mem_ball_zero_iff.mp (hM_maps hz), norm_nonneg (M z), Real.exp_pos (-(3 / 4 : ℝ) * ζ.re)]
  have hsemi : IsHolomorphicSemigroup φ := by
    rw [isHolomorphicSemigroup_iff]
    refine ⟨fun t ht ↦ ⟨hM_diff.comp (hM_diff.const_mul _) fun z hz ↦
        hexp_mem (by simpa using ht) hz, fun z hz ↦ hM_maps (hexp_mem (by simpa using ht) hz)⟩,
      fun z hz ↦ by simp [φ, Φ, hM_inv hz], fun t _ s hs z hz ↦ by
        have hs_mem := hexp_mem (by simpa using hs : 0 ≤ (s : ℂ).re) hz
        simp only [φ, Φ, Function.comp_apply, hM_inv hs_mem]
        rw [← mul_assoc, ← Complex.exp_add,
          show -(3 / 4 : ℂ) * ((t + s : ℝ) : ℂ) = -(3 / 4 : ℂ) * (t : ℂ) + -(3 / 4 : ℂ) * (s : ℂ)
            by push_cast; ring],
      TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.mpr ?_)⟩
    intro ε hε
    have hlim : Tendsto (fun t : ℝ ↦ ‖Complex.exp (-(3 / 4 : ℂ) * (t : ℂ)) - 1‖)
        (𝓝[≥] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ ‖Complex.exp (-(3 / 4 : ℂ) * (t : ℂ)) - 1‖) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))]
      with t (ht : 0 ≤ t) htε z hz
    have hw₁ := hexp_mem (by simpa using ht : 0 ≤ (t : ℂ).re) hz; have hw₂ := hM_maps hz
    have hM_sub : ∀ {u v : ℂ}, u ∈ Metric.ball (0 : ℂ) 1 → v ∈ Metric.ball (0 : ℂ) 1 →
        M u - M v = (-3 * (u - v)) / ((2 - u) * (2 - v)) := fun {u v} hu hv ↦ by
      have h1 := hden_ne hu; have h2 := hden_ne hv
      dsimp only [M]; field_simp [h1, h2]; ring
    have hdiff : φ t z - z = (-3 * ((Complex.exp (-(3 / 4 : ℂ) * (t : ℂ)) - 1) * M z)) /
        ((2 - Complex.exp (-(3 / 4 : ℂ) * (t : ℂ)) * M z) * (2 - M z)) := by
      have hsub := hM_sub hw₁ hw₂
      rw [hM_inv hz, show Complex.exp (-(3 / 4 : ℂ) * (t : ℂ)) * M z - M z =
        (Complex.exp (-(3 / 4 : ℂ) * (t : ℂ)) - 1) * M z by ring] at hsub
      exact hsub
    have hprod : 1 < ‖(2 : ℂ) - Complex.exp (-(3 / 4 : ℂ) * (t : ℂ)) * M z‖ * ‖(2 : ℂ) - M z‖ :=
      by nlinarith [hden_lb hw₁, hden_lb hw₂]
    rw [dist_comm, dist_eq_norm, id_eq, hdiff, norm_div, norm_mul, norm_mul, norm_mul,
      show ‖(-3 : ℂ)‖ = (3 : ℝ) by norm_num, div_lt_iff₀ (by linarith)]
    nlinarith [mem_ball_zero_iff.mp hw₂, norm_nonneg (M z),
      norm_nonneg (Complex.exp (-(3 / 4 : ℂ) * (t : ℂ)) - 1)]
  have hderiv_t : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ≥ 0,
      HasDerivAt (fun s : ℝ ↦ φ s z) (-f (φ t z)) t := fun z hz t ht ↦ by
    have hu_mem := hexp_mem (by simpa using ht : 0 ≤ (t : ℂ).re) hz
    have hu_d : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(3 / 4 : ℂ) * (s : ℂ)) * M z)
        (-(3 / 4 : ℂ) * (Complex.exp (-(3 / 4 : ℂ) * (t : ℂ)) * M z)) t :=
      ((((hasDerivAt_id t).ofReal_comp.const_mul (-(3 / 4 : ℂ))).cexp).mul_const (M z)).congr_deriv
        (by simp; ring)
    refine ((hM_deriv hu_mem).scomp t hu_d).congr_deriv ?_
    have hden := hden_ne hu_mem
    dsimp only [φ, Φ]; rw [smul_eq_mul]
    generalize Complex.exp (-(3 / 4 : ℂ) * (t : ℂ)) * M z = u at hden ⊢
    dsimp only [f, M]; field_simp [hden]; ring
  refine ⟨f, φ, isInfinitesimalGeneratorOf_iff.mpr ⟨hsemi, ((differentiableOn_id.sub_const _).mul
      ((differentiableOn_const _).sub (differentiableOn_id.const_mul _))), fun z hz ↦ ?_,
      fun z hz t ht ↦ (hderiv_t z hz t ht).hasDerivWithinAt⟩,
    ⟨Φ, fun z hz ↦ hM_diff.comp ((differentiableOn_id.const_mul _).cexp.mul_const (M z))
        fun ζ hζ ↦ hexp_mem (re_pos_of_mem_openSector le_rfl hζ).le hz,
      fun ζ hζ ↦ ⟨hM_diff.comp (hM_diff.const_mul _)
          fun z hz ↦ hexp_mem (re_pos_of_mem_openSector le_rfl hζ).le hz,
        fun z hz ↦ hM_maps (hexp_mem (re_pos_of_mem_openSector le_rfl hζ).le hz)⟩,
      fun _ _ _ _ ↦ rfl⟩, fun θ hθ ↦ ?_⟩
  · have hlim := ((hasDerivAt_iff_tendsto_slope.mp (hderiv_t z hz 0 le_rfl)).neg).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦ ne_of_gt ht)
    rw [neg_neg, hsemi.zero_apply hz] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [slope_def_module, sub_zero, Complex.real_smul, ofReal_inv, hsemi.zero_apply hz]; ring
  · refine ⟨(1 / 4 : ℂ), ⟨by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩, ?_⟩
    rw [show f (1 / 4 : ℂ) / (1 / 4 : ℂ) = ((-7 / 8 : ℝ) : ℂ) by dsimp only [f]; norm_num,
      Complex.arg_ofReal_of_neg (by norm_num : (-7 / 8 : ℝ) < 0), abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]

/-- Normalized argument supremum constant $B(\mathcal{F}) = \frac{2}{\pi}
\sup_{(f, z) \in \mathcal{F} \times \mathbb{D}} |\arg(\mathrm{dslope}\,f\,0\,z)|$. -/
noncomputable def argSupConstant (ℱ : Set (ℂ → ℂ)) : ℝ := (2 / Real.pi) *
  sSup ((fun p : (ℂ → ℂ) × ℂ ↦ |(dslope p.1 0 p.2).arg|) '' (ℱ ×ˢ Metric.ball (0 : ℂ) 1))

/-- Definitional formula for `Complex.argSupConstant`. -/
theorem argSupConstant_def (ℱ : Set (ℂ → ℂ)) :
    argSupConstant ℱ = (2 / Real.pi) *
      sSup ((fun p : (ℂ → ℂ) × ℂ ↦ |(dslope p.1 0 p.2).arg|) '' (ℱ ×ˢ Metric.ball (0 : ℂ) 1)) := by
  rfl

section ArgSupConstantAPI
variable {ℱ : Set (ℂ → ℂ)} {f : ℂ → ℂ}

private lemma pi_mul_argSupConstant_div_two (ℱ : Set (ℂ → ℂ)) : Real.pi * argSupConstant ℱ / 2 =
    sSup ((fun p : (ℂ → ℂ) × ℂ ↦ |(dslope p.1 0 p.2).arg|) '' (ℱ ×ˢ Metric.ball (0 : ℂ) 1)) := by
  rw [argSupConstant_def]; field_simp [Real.pi_ne_zero]

/-- Boundedness above of `|(dslope · 0 ·).arg|` on `ℱ ×ˢ Metric.ball 0 1` (by `Real.pi`). -/
theorem bddAbove_image_abs_arg_dslope (ℱ : Set (ℂ → ℂ)) :
    BddAbove ((fun p : (ℂ → ℂ) × ℂ ↦ |(dslope p.1 0 p.2).arg|) '' (ℱ ×ˢ Metric.ball (0 : ℂ) 1)) :=
  ⟨Real.pi, by rintro _ ⟨_, _, rfl⟩; exact abs_arg_le_pi _⟩

/-- Nonnegativity `0 ≤ argSupConstant ℱ` for every family `ℱ`. -/
theorem argSupConstant_nonneg (ℱ : Set (ℂ → ℂ)) : 0 ≤ argSupConstant ℱ := by
  rw [argSupConstant_def]; refine mul_nonneg (by positivity) ?_
  by_cases hne : ℱ.Nonempty
  · exact le_trans (abs_nonneg _) (le_csSup (bddAbove_image_abs_arg_dslope ℱ)
      ⟨(hne.some, 0), ⟨hne.some_mem, mem_ball_self one_pos⟩, rfl⟩)
  · rw [not_nonempty_iff_eq_empty.mp hne, empty_prod, image_empty, Real.sSup_empty]

/-- Upper bound `argSupConstant ℱ ≤ 1` for every family of normalized generators. -/
theorem argSupConstant_le_one (hℱ : ∀ f ∈ ℱ, IsNormalizedGenerator f) : argSupConstant ℱ ≤ 1 := by
  by_cases hne : ℱ.Nonempty
  · have hs : Real.pi * argSupConstant ℱ / 2 ≤ Real.pi / 2 := by
      rw [pi_mul_argSupConstant_div_two]
      refine csSup_le ((hne.prod ⟨0, mem_ball_self one_pos⟩).image _) ?_
      rintro _ ⟨⟨f, z⟩, ⟨hf, hz⟩, rfl⟩
      exact abs_arg_le_pi_div_two_iff.mpr ((hℱ f hf).isNormalizedCaratheodory_dslope.re_pos hz).le
    nlinarith [Real.pi_pos]
  · rw [not_nonempty_iff_eq_empty.mp hne, argSupConstant_def, empty_prod, image_empty,
      Real.sSup_empty, mul_zero]; exact zero_le_one

/-- Pointwise bound `|(dslope f 0 z).arg| ≤ Real.pi * argSupConstant ℱ / 2`. -/
theorem abs_arg_dslope_le_pi_mul_argSupConstant_div_two (hf : f ∈ ℱ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : |(dslope f 0 z).arg| ≤ Real.pi * argSupConstant ℱ / 2 := by
  rw [pi_mul_argSupConstant_div_two]
  exact le_csSup (bddAbove_image_abs_arg_dslope ℱ) ⟨(f, z), ⟨hf, hz⟩, rfl⟩

/-- Punctured-disc bound `|(f z / z).arg| ≤ Real.pi * argSupConstant ℱ / 2`. -/
theorem abs_arg_div_le_pi_mul_argSupConstant_div_two (hf : f ∈ ℱ) (hfA : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    |(f z / z).arg| ≤ Real.pi * argSupConstant ℱ / 2 := by
  rw [← hfA.dslope_eq_div hz.2]; exact abs_arg_dslope_le_pi_mul_argSupConstant_div_two hf hz.1

/-- Punctured-disc formula for `Complex.argSupConstant` on families of normalized analytic maps. -/
theorem argSupConstant_eq_sSup_div (hℱ : ∀ f ∈ ℱ, IsNormalizedAnalytic f) : argSupConstant ℱ =
    (2 / Real.pi) * sSup ((fun p : (ℂ → ℂ) × ℂ ↦ |(p.1 p.2 / p.2).arg|) ''
      (ℱ ×ˢ (Metric.ball (0 : ℂ) 1 \ {0}))) := by
  rw [argSupConstant_def]; congr 1
  by_cases hne : ℱ.Nonempty
  · have h12 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
      ⟨by rw [mem_ball_zero_iff]; norm_num, by norm_num⟩
    have hbdd₂ : BddAbove ((fun p : (ℂ → ℂ) × ℂ ↦ |(p.1 p.2 / p.2).arg|) ''
        (ℱ ×ˢ (Metric.ball (0 : ℂ) 1 \ {0}))) :=
      ⟨Real.pi, by rintro _ ⟨_, _, rfl⟩; exact abs_arg_le_pi _⟩
    refine le_antisymm (csSup_le ((hne.prod ⟨0, mem_ball_self one_pos⟩).image _) ?_)
      (csSup_le ((hne.prod ⟨1 / 2, h12⟩).image _) ?_)
    · rintro _ ⟨⟨f, z⟩, ⟨hf, hz⟩, rfl⟩; dsimp only
      by_cases hz0 : z = 0
      · subst hz0; rw [(hℱ f hf).dslope_zero, arg_one, abs_zero]
        exact le_trans (abs_nonneg _) (le_csSup hbdd₂ ⟨(f, 1 / 2), ⟨hf, h12⟩, rfl⟩)
      · rw [(hℱ f hf).dslope_eq_div hz0]; exact le_csSup hbdd₂ ⟨(f, z), ⟨hf, ⟨hz, hz0⟩⟩, rfl⟩
    · rintro _ ⟨⟨f, z⟩, ⟨hf, hz⟩, rfl⟩; dsimp only; rw [← (hℱ f hf).dslope_eq_div hz.2]
      exact le_csSup (bddAbove_image_abs_arg_dslope ℱ) ⟨(f, z), ⟨hf, hz.1⟩, rfl⟩
  · rw [not_nonempty_iff_eq_empty.mp hne, empty_prod, empty_prod, image_empty, image_empty]

/-- Monotonicity of `Complex.argSupConstant` under family inclusion. -/
theorem argSupConstant_mono {ℱ₁ ℱ₂ : Set (ℂ → ℂ)} (h : ℱ₁ ⊆ ℱ₂) :
    argSupConstant ℱ₁ ≤ argSupConstant ℱ₂ := by
  by_cases hne : ℱ₁.Nonempty
  · rw [argSupConstant_def, argSupConstant_def]
    refine mul_le_mul_of_nonneg_left (csSup_le_csSup (bddAbove_image_abs_arg_dslope ℱ₂)
      ((hne.prod ⟨0, mem_ball_self one_pos⟩).image _) (image_mono (prod_mono_left h))) ?_
    positivity
  · rw [not_nonempty_iff_eq_empty.mp hne, argSupConstant_def, empty_prod, image_empty,
      Real.sSup_empty, mul_zero]; exact argSupConstant_nonneg ℱ₂

/-- The argument supremum constant of the singleton class `{id}` is `0`. -/
theorem argSupConstant_singleton_id : argSupConstant {id} = 0 := by
  refine le_antisymm ?_ (argSupConstant_nonneg {id})
  have hs : Real.pi * argSupConstant {id} / 2 ≤ 0 := by
    rw [pi_mul_argSupConstant_div_two]
    refine csSup_le (((Set.singleton_nonempty id).prod ⟨0, mem_ball_self one_pos⟩).image _) ?_
    rintro _ ⟨⟨f, z⟩, ⟨hf, _⟩, rfl⟩; rw [mem_singleton_iff] at hf; subst hf; dsimp only
    by_cases hz0 : z = 0
    · subst hz0; rw [isNormalizedAnalytic_id.dslope_zero, arg_one, abs_zero]
    · rw [isNormalizedAnalytic_id.dslope_eq_div hz0, id_eq, div_self hz0, arg_one, abs_zero]
  nlinarith [Real.pi_pos]

/-- **Uniform sector analytic extension on a class.** -/
theorem hasSectorAnalyticExtension_of_argSupConstant_lt_one
    (hℱ : ∀ f ∈ ℱ, IsNormalizedGenerator f) (hB : argSupConstant ℱ < 1)
    (hf : f ∈ ℱ) {φ : ℝ → ℂ → ℂ} (hgen : IsInfinitesimalGeneratorOf f φ) :
    HasSectorAnalyticExtension φ (Real.pi * (1 - argSupConstant ℱ) / 2) :=
  (hasSectorAnalyticExtension_iff_abs_arg_dslope_le (hℱ f hf) hgen
    ⟨argSupConstant_nonneg ℱ, hB⟩).mpr fun _ hz ↦
      abs_arg_dslope_le_pi_mul_argSupConstant_div_two hf hz

/-- **Maximality of the uniform extension sector angle.** -/
theorem exists_not_hasSectorAnalyticExtension_of_gt (hℱ : ∀ f ∈ ℱ, IsNormalizedGenerator f)
    (hne : ℱ.Nonempty) {θ' : ℝ} (hθ'_gt : Real.pi * (1 - argSupConstant ℱ) / 2 < θ')
    (hθ'_le : θ' ≤ Real.pi / 2) :
    ∃ f ∈ ℱ, ∀ φ : ℝ → ℂ → ℂ, IsInfinitesimalGeneratorOf f φ →
      ¬ HasSectorAnalyticExtension φ θ' := by
  let α' : ℝ := 1 - 2 * θ' / Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ'_eq : Real.pi * (1 - α') / 2 = θ' := by
    dsimp only [α']; field_simp [Real.pi_ne_zero]; ring
  have hα'_nn : 0 ≤ α' := by dsimp only [α']; rw [sub_nonneg, div_le_one hpi]; linarith
  have hα'_lt_B : α' < argSupConstant ℱ := by
    have hmul : 1 - argSupConstant ℱ < 2 * θ' / Real.pi := by rw [lt_div_iff₀ hpi]; linarith
    dsimp only [α']; linarith
  have hs_gt : Real.pi * α' / 2 < sSup ((fun p : (ℂ → ℂ) × ℂ ↦ |(dslope p.1 0 p.2).arg|) ''
      (ℱ ×ˢ Metric.ball (0 : ℂ) 1)) := by rw [← pi_mul_argSupConstant_div_two]; nlinarith
  obtain ⟨_, ⟨⟨f, z⟩, ⟨hf, hz⟩, rfl⟩, hlt⟩ := (lt_csSup_iff (bddAbove_image_abs_arg_dslope ℱ)
    ((hne.prod ⟨0, mem_ball_self one_pos⟩).image _)).mp hs_gt
  refine ⟨f, hf, fun φ hgen hΦ ↦ ?_⟩; rw [← hθ'_eq] at hΦ
  linarith [(hasSectorAnalyticExtension_iff_abs_arg_dslope_le (hℱ f hf) hgen
    ⟨hα'_nn, lt_of_lt_of_le hα'_lt_B (argSupConstant_le_one hℱ)⟩).mp hΦ z hz]
end ArgSupConstantAPI

end SectorAnalyticExtension

end Complex
