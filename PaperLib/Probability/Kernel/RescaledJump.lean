module

public import PaperLib.Probability.Kernel.TransitionDensity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Rescaled Translation Jump Kernels, Moment Calculus, and Drift–Diffusion Generators

This module develops $\varepsilon$-rescaled translation jump kernels
$K_\varepsilon(v, w) = \varepsilon^{-1} \mathcal{M}((v - w) / \varepsilon)$ on $\mathbb{R}$,
centered and standardized third absolute moments, one-dimensional Kolmogorov backward and forward
Fokker–Planck drift–diffusion generators, rescaled and shifted jump moment identities, and
location-scale third-moment bounds accompanying `PaperLib.Probability.Kernel.TransitionDensity`
and `PaperLib.Probability.Kernel.FokkerPlanckJump`.

## Main declarations

- `ProbabilityTheory.rescaledTranslationKernel`, `ProbabilityTheory.centeredAbsMoment3`,
  `ProbabilityTheory.standardizedAbsMoment3`: $\varepsilon$-rescaled translation jump kernel on
  $\mathbb{R}$ and centered and standardized third absolute moments.
- `ProbabilityTheory.kolmogorovBackwardGen`, `ProbabilityTheory.fokkerPlanckSpatialOp`:
  one-dimensional Kolmogorov backward generator and forward Fokker–Planck spatial operator.
- `ProbabilityTheory.isBistochasticDensity_rescaledTranslationKernel`,
  `ProbabilityTheory.markovDensityOp_rescaledTranslationKernel`,
  `ProbabilityTheory.integral_mul_rescaledTranslationKernel`: bistochasticity and shift
  representations of `rescaledTranslationKernel`.
- `ProbabilityTheory.integral_mul_rescaledTranslationKernel_first_moment`,
  `ProbabilityTheory.integral_centered_sq_mul_rescaledTranslationKernel`,
  `ProbabilityTheory.integral_sq_sub_mul_rescaledTranslationKernel`,
  `ProbabilityTheory.integral_abs_pow_three_le_centeredAbsMoment3`,
  `ProbabilityTheory.integral_abs_pow_three_le_standardizedAbsMoment3_add_one`: exact first and
  second rescaled moments, location-scale third-moment bounds, and $\xi$-shifted profile moment
  identities.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set

section RescaledTranslationKernels

/-- The $\varepsilon$-rescaled translation jump kernel $K_\varepsilon(v, w) = \varepsilon^{-1}
\mathcal{M}((v - w) / \varepsilon)$ on $\mathbb{R}$. -/
noncomputable def rescaledTranslationKernel (M : ℝ → ℝ) (ε v w : ℝ) : ℝ :=
  ε⁻¹ * M ((v - w) / ε)

/-- Pointwise evaluation of `ProbabilityTheory.rescaledTranslationKernel`. -/
@[simp, grind =]
lemma rescaledTranslationKernel_apply (M : ℝ → ℝ) (ε v w : ℝ) :
    rescaledTranslationKernel M ε v w = ε⁻¹ * M ((v - w) / ε) := rfl

/-- Function-level unfolding of `ProbabilityTheory.rescaledTranslationKernel`. -/
lemma rescaledTranslationKernel_def (M : ℝ → ℝ) (ε : ℝ) :
    rescaledTranslationKernel M ε = fun v w ↦ ε⁻¹ * M ((v - w) / ε) := rfl

/-- The centered third absolute moment $\int_{\mathbb{R}} |z - \xi|^3 \mathcal{M}(z)\,dz$. -/
noncomputable def centeredAbsMoment3 (M : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ z, |z - ξ| ^ 3 * M z

/-- Pointwise evaluation of `ProbabilityTheory.centeredAbsMoment3`. -/
@[simp, grind =]
lemma centeredAbsMoment3_apply (M : ℝ → ℝ) (ξ : ℝ) :
    centeredAbsMoment3 M ξ = ∫ z, |z - ξ| ^ 3 * M z := rfl

/-- Function-level unfolding of `ProbabilityTheory.centeredAbsMoment3`. -/
lemma centeredAbsMoment3_def (M : ℝ → ℝ) :
    centeredAbsMoment3 M = fun ξ ↦ ∫ z, |z - ξ| ^ 3 * M z := rfl

/-- The standardized third absolute moment
$\int_{\mathbb{R}} (|z - \xi| / \sqrt{\beta})^3 \mathcal{M}(z)\,dz$. -/
noncomputable def standardizedAbsMoment3 (M : ℝ → ℝ) (ξ β : ℝ) : ℝ :=
  ∫ z, (|z - ξ| / Real.sqrt β) ^ 3 * M z

/-- Pointwise evaluation of `ProbabilityTheory.standardizedAbsMoment3`. -/
@[simp, grind =]
lemma standardizedAbsMoment3_apply (M : ℝ → ℝ) (ξ β : ℝ) :
    standardizedAbsMoment3 M ξ β = ∫ z, (|z - ξ| / Real.sqrt β) ^ 3 * M z := rfl

/-- Function-level unfolding of `ProbabilityTheory.standardizedAbsMoment3`. -/
lemma standardizedAbsMoment3_def (M : ℝ → ℝ) :
    standardizedAbsMoment3 M = fun ξ β ↦ ∫ z, (|z - ξ| / Real.sqrt β) ^ 3 * M z := rfl

private lemma integral_div_sub_right (g : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    ∫ v, g ((v - w) / ε) = ε * ∫ z, g z := by
  have h1 : (fun v : ℝ ↦ g ((v - w) / ε)) = fun v : ℝ ↦ (fun u : ℝ ↦ g (u / ε)) (v - w) := rfl
  rw [h1, integral_sub_right_eq_self (fun u : ℝ ↦ g (u / ε)) w, Measure.integral_comp_div g ε,
    abs_of_pos hε, smul_eq_mul]

private lemma integral_div_sub_left (g : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    ∫ w, g ((v - w) / ε) = ε * ∫ z, g z := by
  have h1 : (fun w : ℝ ↦ g ((v - w) / ε)) =
      fun w : ℝ ↦ (fun u : ℝ ↦ g (u / -ε)) (w - v) := by
    ext w; dsimp only; congr 1; field_simp; ring
  rw [h1, integral_sub_right_eq_self (fun u : ℝ ↦ g (u / -ε)) v,
    Measure.integral_comp_div g (-ε), abs_neg, abs_of_pos hε, smul_eq_mul]

/-- Outgoing unit-mass identity $\int_{\mathbb{R}} K_\varepsilon(v, w)\,dv = 1$ for $\varepsilon >
0$ when $\int_{\mathbb{R}} \mathcal{M}(z)\,dz = 1$. -/
theorem integral_rescaledTranslationKernel_fst {M : ℝ → ℝ} (hM_mass : ∫ z, M z = 1) {ε : ℝ}
    (hε : 0 < ε) (w : ℝ) : ∫ v, rescaledTranslationKernel M ε v w = 1 := by
  simp only [rescaledTranslationKernel_apply]
  rw [integral_const_mul, integral_div_sub_right M hε w, hM_mass, mul_one, inv_mul_cancel₀ hε.ne']

/-- Incoming unit-mass identity $\int_{\mathbb{R}} K_\varepsilon(v, w)\,dw = 1$ for $\varepsilon >
0$ when $\int_{\mathbb{R}} \mathcal{M}(z)\,dz = 1$. -/
theorem integral_rescaledTranslationKernel_snd {M : ℝ → ℝ} (hM_mass : ∫ z, M z = 1) {ε : ℝ}
    (hε : 0 < ε) (v : ℝ) : ∫ w, rescaledTranslationKernel M ε v w = 1 := by
  simp only [rescaledTranslationKernel_apply]
  rw [integral_const_mul, integral_div_sub_left M hε v, hM_mass, mul_one, inv_mul_cancel₀ hε.ne']

/-- If $\mathcal{M} : \mathbb{R} \to \mathbb{R}$ is Borel measurable, non-negative, and integrable
with $\int_{\mathbb{R}} \mathcal{M}(z)\,dz = 1$, then `rescaledTranslationKernel M ε` is a
bistochastic transition density on $(\mathbb{R}, \mathrm{Leb})$ for every $\varepsilon > 0$. -/
theorem isBistochasticDensity_rescaledTranslationKernel {M : ℝ → ℝ} (hM_meas : Measurable M)
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1) {ε : ℝ}
    (hε : 0 < ε) : IsBistochasticDensity volume (rescaledTranslationKernel M ε) :=
  ⟨⟨measurable_const.mul (hM_meas.comp ((measurable_fst.sub measurable_snd).div_const ε)),
    fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hε.le) (hM_nonneg _),
    fun w ↦ ((hM_int.comp_div hε.ne').comp_sub_right w).const_mul ε⁻¹,
    integral_rescaledTranslationKernel_fst hM_mass hε⟩,
    fun v ↦ (((hM_int.comp_div (neg_ne_zero.mpr hε.ne')).comp_sub_right v).const_mul ε⁻¹).congr
      (ae_of_all _ fun w ↦ by
        dsimp only [rescaledTranslationKernel_apply]
        congr 2; field_simp; ring),
    integral_rescaledTranslationKernel_snd hM_mass hε⟩

/-- If $\mathcal{M} : \mathbb{R} \to \mathbb{R}$ is Borel measurable, non-negative, and integrable
with $\int_{\mathbb{R}} \mathcal{M}(z)\,dz = 1$, then `rescaledTranslationKernel M ε` is a Markov
transition density on $(\mathbb{R}, \mathrm{Leb})$ for every $\varepsilon > 0$. -/
theorem isMarkovTransitionDensity_rescaledTranslationKernel {M : ℝ → ℝ} (hM_meas : Measurable M)
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1) {ε : ℝ}
    (hε : 0 < ε) : IsMarkovTransitionDensity volume (rescaledTranslationKernel M ε) :=
  (isBistochasticDensity_rescaledTranslationKernel hM_meas hM_nonneg hM_int hM_mass
    hε).isMarkovTransitionDensity

/-- Shift representation $(\mathcal{T}_{\mathrm{Leb}, K_\varepsilon} f)(v) = \int_{\mathbb{R}}
\mathcal{M}(z) f(v - \varepsilon z)\,dz$ for $\varepsilon > 0$. -/
theorem markovDensityOp_rescaledTranslationKernel (M : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (f : ℝ → ℝ) (v : ℝ) :
    markovDensityOp volume (rescaledTranslationKernel M ε) f v = ∫ z, M z * f (v - ε * z) := by
  rw [markovDensityOp_apply]
  let g : ℝ → ℝ := fun z ↦ M z * f (v - ε * z)
  have hcongr : (fun w ↦ rescaledTranslationKernel M ε v w * f w) =
      fun w ↦ ε⁻¹ * g ((v - w) / ε) := by
    ext w; dsimp only [rescaledTranslationKernel_apply, g]
    have hvw : v - ε * ((v - w) / ε) = w := by rw [mul_div_cancel₀ _ hε.ne']; ring
    rw [hvw, mul_assoc]
  rw [hcongr, integral_const_mul, integral_div_sub_left g hε v, inv_mul_cancel_left₀ hε.ne']

/-- Shift representation $\int_{\mathbb{R}} \varphi(v) K_\varepsilon(v, w)\,dv =
\int_{\mathbb{R}} \varphi(w + \varepsilon z) \mathcal{M}(z)\,dz$ for $\varepsilon > 0$. -/
theorem integral_mul_rescaledTranslationKernel (M : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (φ : ℝ → ℝ) (w : ℝ) :
    ∫ v, φ v * rescaledTranslationKernel M ε v w = ∫ z, φ (w + ε * z) * M z := by
  let g : ℝ → ℝ := fun z ↦ φ (w + ε * z) * M z
  have hcongr : (fun v ↦ φ v * rescaledTranslationKernel M ε v w) =
      fun v ↦ ε⁻¹ * g ((v - w) / ε) := by
    ext v; dsimp only [rescaledTranslationKernel_apply, g]
    have hvw : w + ε * ((v - w) / ε) = v := by rw [mul_div_cancel₀ _ hε.ne']; ring
    rw [hvw]; ring
  rw [hcongr, integral_const_mul, integral_div_sub_right g hε w, inv_mul_cancel_left₀ hε.ne']

/-- $L^1(\mathbb{R})$ preservation of `markovDensityOp` for `rescaledTranslationKernel`. -/
theorem integrable_markovDensityOp_rescaledTranslationKernel {M : ℝ → ℝ} (hM_meas : Measurable M)
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1) {ε : ℝ}
    (hε : 0 < ε) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (markovDensityOp volume (rescaledTranslationKernel M ε) f) :=
  (isMarkovTransitionDensity_rescaledTranslationKernel hM_meas hM_nonneg hM_int hM_mass
    hε).integrable_markovDensityOp hf

/-- $L^1(\mathbb{R})$ mass conservation for `rescaledTranslationKernel`. -/
theorem integral_markovDensityOp_rescaledTranslationKernel {M : ℝ → ℝ} (hM_meas : Measurable M)
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1) {ε : ℝ}
    (hε : 0 < ε) {f : ℝ → ℝ} (hf : Integrable f) :
    ∫ v, markovDensityOp volume (rescaledTranslationKernel M ε) f v = ∫ w, f w :=
  (isMarkovTransitionDensity_rescaledTranslationKernel hM_meas hM_nonneg hM_int hM_mass
    hε).integral_markovDensityOp hf

/-- Pointwise $L^\infty$ contraction for `rescaledTranslationKernel`. -/
theorem abs_markovDensityOp_rescaledTranslationKernel_le {M : ℝ → ℝ} (hM_meas : Measurable M)
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1) {ε : ℝ}
    (hε : 0 < ε) {f : ℝ → ℝ} {B : ℝ} (hf : ∀ w, |f w| ≤ B) (v : ℝ) :
    |markovDensityOp volume (rescaledTranslationKernel M ε) f v| ≤ B :=
  (isBistochasticDensity_rescaledTranslationKernel hM_meas hM_nonneg hM_int hM_mass
    hε).abs_markovDensityOp_le hf v

/-- Quadratic $L^2(\mathbb{R})$ contraction for `rescaledTranslationKernel`. -/
theorem integral_rescaledTranslationKernel_mul_self_le {M : ℝ → ℝ} (hM_meas : Measurable M)
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1) {ε : ℝ}
    (hε : 0 < ε) {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    ∫ v, ∫ w, rescaledTranslationKernel M ε v w * f w * f v ≤ ∫ w, f w ^ 2 :=
  (isBistochasticDensity_rescaledTranslationKernel hM_meas hM_nonneg hM_int hM_mass
    hε).integral_mul_self_le hf

end RescaledTranslationKernels

section RescaledKernelMoments

/-- Integrability of $z \mapsto z \mathcal{M}(z)$ from $\mathcal{M}, |z|^3 \mathcal{M} \in
L^1(\mathbb{R})$. -/
theorem integrable_first_moment_of_abs_cube {M : ℝ → ℝ} (hM_nonneg : ∀ z, 0 ≤ M z)
    (hM_int : Integrable M) (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z)) :
    Integrable (fun z ↦ z * M z) := by
  refine (hM_int.add hM3).mono' (continuous_id.aestronglyMeasurable.mul hM_int.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM_nonneg z)]
  have hz : |z| ≤ 1 + |z| ^ 3 := by
    rcases le_or_gt |z| 1 with h | h
    · linarith [pow_nonneg (abs_nonneg z) 3]
    · linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) h.le) (abs_nonneg z),
        show |z| * |z| ^ 2 = |z| ^ 3 by ring]
  dsimp only [Pi.add_apply]; nlinarith [hM_nonneg z]

/-- Integrability of $z \mapsto z^2 \mathcal{M}(z)$ from $\mathcal{M}, |z|^3 \mathcal{M} \in
L^1(\mathbb{R})$. -/
theorem integrable_second_moment_of_abs_cube {M : ℝ → ℝ} (hM_nonneg : ∀ z, 0 ≤ M z)
    (hM_int : Integrable M) (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z)) :
    Integrable (fun z ↦ z ^ 2 * M z) := by
  refine (hM_int.add hM3).mono'
    ((continuous_pow 2).aestronglyMeasurable.mul hM_int.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_sq, abs_of_nonneg (hM_nonneg z)]
  have hz : z ^ 2 ≤ 1 + |z| ^ 3 := by
    rcases le_or_gt |z| 1 with h | h
    · rw [← sq_abs]; linarith [pow_le_one₀ (n := 2) (abs_nonneg z) h, pow_nonneg (abs_nonneg z) 3]
    · have := mul_le_mul_of_nonneg_left h.le (sq_nonneg |z|)
      rw [sq_abs] at this
      linarith [show z ^ 2 * |z| = |z| ^ 3 by rw [← sq_abs]; ring]
  dsimp only [Pi.add_apply]; nlinarith [hM_nonneg z]

/-- Integrability of $z \mapsto z \mathcal{M}(z)$ from $\mathcal{M}, z^2 \mathcal{M} \in
L^1(\mathbb{R})$. -/
theorem integrable_first_moment_of_second_moment {M : ℝ → ℝ} (hM_nonneg : ∀ z, 0 ≤ M z)
    (hM_int : Integrable M) (hM2 : Integrable (fun z ↦ z ^ 2 * M z)) :
    Integrable (fun z ↦ z * M z) := by
  refine (hM_int.add hM2).mono' (continuous_id.aestronglyMeasurable.mul hM_int.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM_nonneg z)]
  have hz : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (|z| - 1), sq_abs z]
  dsimp only [Pi.add_apply]; nlinarith [hM_nonneg z]

/-- Equivalence of centered and raw second-moment integrability. -/
theorem integrable_centered_sq_iff {M : ℝ → ℝ} (hM_int : Integrable M)
    (hM1 : Integrable (fun z ↦ z * M z)) (ξ : ℝ) :
    Integrable (fun z ↦ (z - ξ) ^ 2 * M z) ↔ Integrable (fun z ↦ z ^ 2 * M z) := by
  constructor <;> intro h
  · have heq : (fun z ↦ z ^ 2 * M z) =
        fun z ↦ (z - ξ) ^ 2 * M z + 2 * ξ * (z * M z) - ξ ^ 2 * M z := by ext z; ring
    rw [heq]; exact (h.add (hM1.const_mul (2 * ξ))).sub (hM_int.const_mul (ξ ^ 2))
  · have heq : (fun z ↦ (z - ξ) ^ 2 * M z) =
        fun z ↦ z ^ 2 * M z - 2 * ξ * (z * M z) + ξ ^ 2 * M z := by ext z; ring
    rw [heq]; exact (h.sub (hM1.const_mul (2 * ξ))).add (hM_int.const_mul (ξ ^ 2))

/-- Variance-mean decomposition $\int_{\mathbb{R}} z^2 \mathcal{M}(z)\,dz =
\int_{\mathbb{R}} (z - \xi)^2 \mathcal{M}(z)\,dz + \xi^2$. -/
theorem integral_sq_eq_centered_sq_add {M : ℝ → ℝ} (hM_nonneg : ∀ z, 0 ≤ M z)
    (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1) {ξ : ℝ}
    (hM_mean : ∫ z, z * M z = ξ) (hM2 : Integrable (fun z ↦ z ^ 2 * M z)) :
    ∫ z, z ^ 2 * M z = (∫ z, (z - ξ) ^ 2 * M z) + ξ ^ 2 := by
  have hM1 := integrable_first_moment_of_second_moment hM_nonneg hM_int hM2
  have hc := (integrable_centered_sq_iff hM_int hM1 ξ).mpr hM2
  have hlin : Integrable (fun z ↦ 2 * ξ * (z * M z) - ξ ^ 2 * M z) :=
    (hM1.const_mul (2 * ξ)).sub (hM_int.const_mul (ξ ^ 2))
  have heq : (fun z ↦ z ^ 2 * M z) =
      fun z ↦ (z - ξ) ^ 2 * M z + (2 * ξ * (z * M z) - ξ ^ 2 * M z) := by ext z; ring
  rw [heq, integral_add hc hlin,
    integral_sub (hM1.const_mul (2 * ξ)) (hM_int.const_mul (ξ ^ 2)),
    integral_const_mul, integral_const_mul, hM_mean, hM_mass]
  ring

/-- Integrability of the first rescaled kernel moment $v \mapsto v K_\varepsilon(v, w)$. -/
theorem integrable_mul_rescaledTranslationKernel_first_moment {M : ℝ → ℝ}
    (hM_int : Integrable M) (hM1 : Integrable (fun z ↦ z * M z)) {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    Integrable (fun v ↦ v * rescaledTranslationKernel M ε v w) := by
  let g : ℝ → ℝ := fun z ↦ w * M z + ε * (z * M z)
  have hg : Integrable g := (hM_int.const_mul w).add (hM1.const_mul ε)
  refine (((hg.comp_div hε.ne').comp_sub_right w).const_mul ε⁻¹).congr (ae_of_all _ fun v ↦ ?_)
  dsimp only [rescaledTranslationKernel_apply, g]
  have : ε * ((v - w) / ε) = v - w := mul_div_cancel₀ _ hε.ne'
  calc
    ε⁻¹ * (w * M ((v - w) / ε) + ε * ((v - w) / ε * M ((v - w) / ε)))
      = (w + ε * ((v - w) / ε)) * (ε⁻¹ * M ((v - w) / ε)) := by ring
    _ = v * (ε⁻¹ * M ((v - w) / ε)) := by rw [this]; ring

/-- Exact first rescaled kernel moment $\int_{\mathbb{R}} v K_\varepsilon(v, w)\,dv = w + \alpha
\varepsilon^2$. -/
theorem integral_mul_rescaledTranslationKernel_first_moment {M : ℝ → ℝ}
    (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1) (hM1 : Integrable (fun z ↦ z * M z))
    {α ε : ℝ} (hε : 0 < ε) (hM_mean : ∫ z, z * M z = α * ε) (w : ℝ) :
    ∫ v, v * rescaledTranslationKernel M ε v w = w + α * ε ^ 2 := by
  rw [integral_mul_rescaledTranslationKernel M hε (fun v ↦ v) w]
  have heq : (fun z ↦ (w + ε * z) * M z) = fun z ↦ w * M z + ε * (z * M z) := by ext z; ring
  rw [heq, integral_add (hM_int.const_mul w) (hM1.const_mul ε),
    integral_const_mul, integral_const_mul, hM_mass, hM_mean]
  ring

/-- Integrability of $v \mapsto (v - w - \alpha \varepsilon^2)^2 K_\varepsilon(v, w)$. -/
theorem integrable_centered_sq_mul_rescaledTranslationKernel {M : ℝ → ℝ} {α ε : ℝ} (hε : 0 < ε)
    (hMc2 : Integrable (fun z ↦ (z - α * ε) ^ 2 * M z)) (w : ℝ) :
    Integrable (fun v ↦ (v - w - α * ε ^ 2) ^ 2 * rescaledTranslationKernel M ε v w) := by
  have hg : Integrable (fun z ↦ ε ^ 2 * ((z - α * ε) ^ 2 * M z)) := hMc2.const_mul (ε ^ 2)
  refine (((hg.comp_div hε.ne').comp_sub_right w).const_mul ε⁻¹).congr (ae_of_all _ fun v ↦ ?_)
  dsimp only [rescaledTranslationKernel_apply]
  have hvw : v - w - α * ε ^ 2 = ε * ((v - w) / ε - α * ε) := by
    linarith [mul_div_cancel₀ (v - w) hε.ne', show ε * (α * ε) = α * ε ^ 2 by ring]
  rw [hvw]; ring

/-- Exact centered second rescaled kernel moment $\int_{\mathbb{R}} (v - w - \alpha
\varepsilon^2)^2 K_\varepsilon(v, w)\,dv = \beta \varepsilon^2$. -/
theorem integral_centered_sq_mul_rescaledTranslationKernel {M : ℝ → ℝ} {α β ε : ℝ} (hε : 0 < ε)
    (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β) (w : ℝ) :
    ∫ v, (v - w - α * ε ^ 2) ^ 2 * rescaledTranslationKernel M ε v w = β * ε ^ 2 := by
  rw [integral_mul_rescaledTranslationKernel M hε (fun v ↦ (v - w - α * ε ^ 2) ^ 2) w]
  have heq : (fun z ↦ (w + ε * z - w - α * ε ^ 2) ^ 2 * M z) =
      fun z ↦ ε ^ 2 * ((z - α * ε) ^ 2 * M z) := by ext z; ring
  rw [heq, integral_const_mul, hM_var]; ring

/-- Integrability of $v \mapsto (v - w)^2 K_\varepsilon(v, w)$. -/
theorem integrable_sq_sub_mul_rescaledTranslationKernel {M : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hM2 : Integrable (fun z ↦ z ^ 2 * M z)) (w : ℝ) :
    Integrable (fun v ↦ (v - w) ^ 2 * rescaledTranslationKernel M ε v w) := by
  have hg : Integrable (fun z ↦ ε ^ 2 * (z ^ 2 * M z)) := hM2.const_mul (ε ^ 2)
  refine (((hg.comp_div hε.ne').comp_sub_right w).const_mul ε⁻¹).congr (ae_of_all _ fun v ↦ ?_)
  dsimp only [rescaledTranslationKernel_apply]
  have hvw : ε * ((v - w) / ε) = v - w := mul_div_cancel₀ _ hε.ne'
  calc
    ε⁻¹ * (ε ^ 2 * (((v - w) / ε) ^ 2 * M ((v - w) / ε)))
      = (ε * ((v - w) / ε)) ^ 2 * (ε⁻¹ * M ((v - w) / ε)) := by ring
    _ = (v - w) ^ 2 * (ε⁻¹ * M ((v - w) / ε)) := by rw [hvw]

/-- Exact uncentered second rescaled kernel moment $\int_{\mathbb{R}} (v - w)^2 K_\varepsilon(v,
w)\,dv = (\beta + \alpha^2 \varepsilon^2) \varepsilon^2$. -/
theorem integral_sq_sub_mul_rescaledTranslationKernel {M : ℝ → ℝ} (hM_nonneg : ∀ z, 0 ≤ M z)
    (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1) {α β ε : ℝ} (hε : 0 < ε)
    (hM_mean : ∫ z, z * M z = α * ε) (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β)
    (hM2 : Integrable (fun z ↦ z ^ 2 * M z)) (w : ℝ) :
    ∫ v, (v - w) ^ 2 * rescaledTranslationKernel M ε v w = (β + α ^ 2 * ε ^ 2) * ε ^ 2 := by
  rw [integral_mul_rescaledTranslationKernel M hε (fun v ↦ (v - w) ^ 2) w]
  have heq : (fun z ↦ (w + ε * z - w) ^ 2 * M z) = fun z ↦ ε ^ 2 * (z ^ 2 * M z) := by ext z; ring
  rw [heq, integral_const_mul, integral_sq_eq_centered_sq_add hM_nonneg hM_int hM_mass hM_mean hM2,
    hM_var]
  ring

end RescaledKernelMoments

section RescaledKernelThirdMomentBounds

/-- Integrability of $z \mapsto |z - \xi|^3 \mathcal{M}(z)$ from $\mathcal{M}, |z|^3 \mathcal{M}
\in L^1(\mathbb{R})$. -/
theorem integrable_centered_abs_cube_of_abs_cube {M : ℝ → ℝ} (hM_nonneg : ∀ z, 0 ≤ M z)
    (hM_int : Integrable M) (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z)) (ξ : ℝ) :
    Integrable (fun z ↦ |z - ξ| ^ 3 * M z) := by
  have h2 := integrable_second_moment_of_abs_cube hM_nonneg hM_int hM3
  have h1_abs : Integrable (fun z ↦ |z| * M z) :=
    (integrable_first_moment_of_abs_cube hM_nonneg hM_int hM3).norm.congr (ae_of_all _ fun z ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM_nonneg z)])
  have hdom : Integrable (fun z ↦ |z| ^ 3 * M z + 3 * |ξ| * (z ^ 2 * M z) +
      3 * ξ ^ 2 * (|z| * M z) + |ξ| ^ 3 * M z) :=
    ((hM3.add (h2.const_mul (3 * |ξ|))).add (h1_abs.const_mul (3 * ξ ^ 2))).add
      (hM_int.const_mul (|ξ| ^ 3))
  refine hdom.mono' (((continuous_id.sub continuous_const).abs.pow 3).aestronglyMeasurable.mul
    hM_int.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3),
    abs_of_nonneg (hM_nonneg z)]
  have hcube : |z - ξ| ^ 3 ≤ |z| ^ 3 + 3 * |ξ| * z ^ 2 + 3 * ξ ^ 2 * |z| + |ξ| ^ 3 := by
    calc
      |z - ξ| ^ 3 ≤ (|z| + |ξ|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub z ξ) 3
      _ = |z| ^ 3 + 3 * |ξ| * |z| ^ 2 + 3 * |ξ| ^ 2 * |z| + |ξ| ^ 3 := by ring
      _ = |z| ^ 3 + 3 * |ξ| * z ^ 2 + 3 * ξ ^ 2 * |z| + |ξ| ^ 3 := by rw [sq_abs z, sq_abs ξ]
  linarith [mul_le_mul_of_nonneg_right hcube (hM_nonneg z)]

/-- Location-scale upper bound on $\int_{\mathbb{R}} |z|^3 \mathcal{M}(z)\,dz$ in terms of
`centeredAbsMoment3 M (α * ε)`. -/
theorem integral_abs_pow_three_le_centeredAbsMoment3 {M : ℝ → ℝ} (hM_nonneg : ∀ z, 0 ≤ M z)
    (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1) (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z))
    {α β ε : ℝ} (hε : 0 < ε) (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β) :
    ∫ z, |z| ^ 3 * M z ≤ centeredAbsMoment3 M (α * ε) + 3 * |α| * β * ε +
      3 * α ^ 2 * Real.sqrt β * ε ^ 2 + |α| ^ 3 * ε ^ 3 := by
  have h2 := integrable_second_moment_of_abs_cube hM_nonneg hM_int hM3
  have h1 := integrable_first_moment_of_abs_cube hM_nonneg hM_int hM3
  have hc2 := (integrable_centered_sq_iff hM_int h1 (α * ε)).mpr h2
  have hc3 := integrable_centered_abs_cube_of_abs_cube hM_nonneg hM_int hM3 (α * ε)
  have hc1 : Integrable (fun z ↦ |z - α * ε| * M z) := by
    have hd : Integrable (fun z ↦ z * M z - (α * ε) * M z) := h1.sub (hM_int.const_mul (α * ε))
    exact hd.norm.congr (ae_of_all _ fun z ↦ by
      dsimp only; rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hM_nonneg z)])
  have hc1_le : ∫ z, |z - α * ε| * M z ≤ Real.sqrt β := by
    let c : ℝ := ∫ z, |z - α * ε| * M z
    have hβ_nn : 0 ≤ β := by
      rw [← hM_var]; exact integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hM_nonneg z)
    have hquad : 0 ≤ ∫ z, (|z - α * ε| - c) ^ 2 * M z :=
      integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hM_nonneg z)
    have hexp : (fun z ↦ (|z - α * ε| - c) ^ 2 * M z) =
        fun z ↦ ((z - α * ε) ^ 2 * M z - (2 * c) * (|z - α * ε| * M z)) + c ^ 2 * M z := by
      ext z
      have hsq : |z - α * ε| ^ 2 = (z - α * ε) ^ 2 := sq_abs _
      calc
        (|z - α * ε| - c) ^ 2 * M z
          = (|z - α * ε| ^ 2 - 2 * c * |z - α * ε| + c ^ 2) * M z := by ring
        _ = ((z - α * ε) ^ 2 * M z - (2 * c) * (|z - α * ε| * M z)) + c ^ 2 * M z := by
          rw [hsq]; ring
    have hsub : Integrable (fun z ↦ (z - α * ε) ^ 2 * M z - (2 * c) * (|z - α * ε| * M z)) :=
      hc2.sub (hc1.const_mul (2 * c))
    rw [hexp, integral_add hsub (hM_int.const_mul (c ^ 2)),
      integral_sub hc2 (hc1.const_mul (2 * c)), integral_const_mul, integral_const_mul,
      hM_var, hM_mass] at hquad
    have hc_sq : c ^ 2 ≤ β := by dsimp only [c] at hquad ⊢; nlinarith
    exact Real.le_sqrt_of_sq_le hc_sq
  let t2 : ℝ → ℝ := fun z ↦ (3 * |α| * ε) * ((z - α * ε) ^ 2 * M z)
  let t3 : ℝ → ℝ := fun z ↦ (3 * α ^ 2 * ε ^ 2) * (|z - α * ε| * M z)
  let t4 : ℝ → ℝ := fun z ↦ (|α| ^ 3 * ε ^ 3) * M z
  have ht2 : Integrable t2 := hc2.const_mul _
  have ht3 : Integrable t3 := hc1.const_mul _
  have ht4 : Integrable t4 := hM_int.const_mul _
  have hint_le := integral_mono hM3 (((hc3.add ht2).add ht3).add ht4) fun z ↦ by
    dsimp only [Pi.add_apply, t2, t3, t4]
    have htri : |z| ≤ |z - α * ε| + |α| * ε := by
      calc
        |z| = |(z - α * ε) + α * ε| := congrArg abs (by ring)
        _ ≤ |z - α * ε| + |α * ε| := abs_add_le _ _
        _ = |z - α * ε| + |α| * ε := by rw [abs_mul, abs_of_pos hε]
    have hcube : |z| ^ 3 ≤ |z - α * ε| ^ 3 + 3 * |α| * ε * (z - α * ε) ^ 2 +
        3 * α ^ 2 * ε ^ 2 * |z - α * ε| + |α| ^ 3 * ε ^ 3 := by
      calc
        |z| ^ 3 ≤ (|z - α * ε| + |α| * ε) ^ 3 := pow_le_pow_left₀ (abs_nonneg z) htri 3
        _ = |z - α * ε| ^ 3 + 3 * |α| * ε * |z - α * ε| ^ 2 +
              3 * |α| ^ 2 * ε ^ 2 * |z - α * ε| + |α| ^ 3 * ε ^ 3 := by ring
        _ = |z - α * ε| ^ 3 + 3 * |α| * ε * (z - α * ε) ^ 2 +
              3 * α ^ 2 * ε ^ 2 * |z - α * ε| + |α| ^ 3 * ε ^ 3 := by
            rw [sq_abs (z - α * ε), sq_abs α]
    linarith [mul_le_mul_of_nonneg_right hcube (hM_nonneg z)]
  rw [integral_add' ((hc3.add ht2).add ht3) ht4, integral_add' (hc3.add ht2) ht3,
    integral_add' hc3 ht2] at hint_le
  dsimp only [t2, t3, t4] at hint_le
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    hM_var, hM_mass, ← centeredAbsMoment3_apply] at hint_le
  linarith [mul_le_mul_of_nonneg_left hc1_le (show 0 ≤ 3 * α ^ 2 * ε ^ 2 by positivity)]

/-- Scaling relation `centeredAbsMoment3 M ξ = β ^ (3 / 2) * standardizedAbsMoment3 M ξ β`. -/
theorem centeredAbsMoment3_eq_rpow_mul_standardizedAbsMoment3 (M : ℝ → ℝ) (ξ : ℝ) {β : ℝ}
    (hβ : 0 < β) :
    centeredAbsMoment3 M ξ = β ^ ((3 : ℝ) / 2) * standardizedAbsMoment3 M ξ β := by
  rw [centeredAbsMoment3_apply, standardizedAbsMoment3_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hrpow : β ^ ((3 : ℝ) / 2) = Real.sqrt β ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ.le]; norm_num
  dsimp only
  rw [hrpow, div_pow]
  have : Real.sqrt β ^ 3 ≠ 0 := pow_ne_zero 3 hs_pos.ne'
  field_simp

/-- Standardized third-moment bound $\int_{\mathbb{R}} |z|^3 \mathcal{M}(z)\,dz \le
\beta^{3/2} \tilde{\mu}_{3, |\cdot|}(\mathcal{M}, \alpha \varepsilon, \beta) + 1$. -/
theorem integral_abs_pow_three_le_standardizedAbsMoment3_add_one {M : ℝ → ℝ}
    (hM_nonneg : ∀ z, 0 ≤ M z) (hM_int : Integrable M) (hM_mass : ∫ z, M z = 1)
    (hM3 : Integrable (fun z ↦ |z| ^ 3 * M z)) {α β ε : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    (hM_var : ∫ z, (z - α * ε) ^ 2 * M z = β)
    (hsmall : 3 * |α| * β * ε + 3 * α ^ 2 * Real.sqrt β * ε ^ 2 + |α| ^ 3 * ε ^ 3 ≤ 1) :
    ∫ z, |z| ^ 3 * M z ≤ β ^ ((3 : ℝ) / 2) * standardizedAbsMoment3 M (α * ε) β + 1 := by
  have hbase := integral_abs_pow_three_le_centeredAbsMoment3 hM_nonneg hM_int hM_mass hM3 hε hM_var
  rw [centeredAbsMoment3_eq_rpow_mul_standardizedAbsMoment3 M (α * ε) hβ] at hbase
  linarith

end RescaledKernelThirdMomentBounds

section DriftDiffusionGenerators

/-- The one-dimensional Kolmogorov backward drift-diffusion generator
$(\mathcal{L}^*_{\alpha, \beta} \varphi)(w) = \alpha \varphi'(w) + \frac{\beta}{2} \varphi''(w)$
with drift coefficient $\alpha \in \mathbb{R}$ and diffusion variance $\beta \in \mathbb{R}$. -/
noncomputable def kolmogorovBackwardGen (α β : ℝ) (φ : ℝ → ℝ) (w : ℝ) : ℝ :=
  α * deriv φ w + (β / 2) * iteratedDeriv 2 φ w

/-- Function-level unfolding of `ProbabilityTheory.kolmogorovBackwardGen`. -/
lemma kolmogorovBackwardGen_def (α β : ℝ) (φ : ℝ → ℝ) :
    kolmogorovBackwardGen α β φ = fun w ↦ α * deriv φ w + (β / 2) * iteratedDeriv 2 φ w :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.kolmogorovBackwardGen`. -/
@[simp, grind =]
lemma kolmogorovBackwardGen_apply (α β : ℝ) (φ : ℝ → ℝ) (w : ℝ) :
    kolmogorovBackwardGen α β φ w = α * deriv φ w + (β / 2) * iteratedDeriv 2 φ w :=
  rfl

/-- The one-dimensional forward Fokker–Planck spatial operator
$(\mathcal{L}_{\alpha, \beta} f)(v) = -\alpha f'(v) + \frac{\beta}{2} f''(v)$
with drift coefficient $\alpha \in \mathbb{R}$ and diffusion variance $\beta \in \mathbb{R}$. -/
noncomputable def fokkerPlanckSpatialOp (α β : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  -α * deriv f v + (β / 2) * iteratedDeriv 2 f v

/-- Function-level unfolding of `ProbabilityTheory.fokkerPlanckSpatialOp`. -/
lemma fokkerPlanckSpatialOp_def (α β : ℝ) (f : ℝ → ℝ) :
    fokkerPlanckSpatialOp α β f = fun v ↦ -α * deriv f v + (β / 2) * iteratedDeriv 2 f v :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.fokkerPlanckSpatialOp`. -/
@[simp, grind =]
lemma fokkerPlanckSpatialOp_apply (α β : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    fokkerPlanckSpatialOp α β f v = -α * deriv f v + (β / 2) * iteratedDeriv 2 f v :=
  rfl

/-- Drift-reversal duality `fokkerPlanckSpatialOp α β f v = kolmogorovBackwardGen (-α) β f v`. -/
lemma fokkerPlanckSpatialOp_eq_kolmogorovBackwardGen_neg (α β : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    fokkerPlanckSpatialOp α β f v = kolmogorovBackwardGen (-α) β f v :=
  rfl

/-- Drift-reversal duality `kolmogorovBackwardGen α β φ w = fokkerPlanckSpatialOp (-α) β φ w`. -/
lemma kolmogorovBackwardGen_eq_fokkerPlanckSpatialOp_neg (α β : ℝ) (φ : ℝ → ℝ) (w : ℝ) :
    kolmogorovBackwardGen α β φ w = fokkerPlanckSpatialOp (-α) β φ w := by
  simp only [kolmogorovBackwardGen_apply, fokkerPlanckSpatialOp_apply, neg_neg]

/-- `kolmogorovBackwardGen` vanishes on constant functions. -/
lemma kolmogorovBackwardGen_const (α β c w : ℝ) :
    kolmogorovBackwardGen α β (fun _ ↦ c) w = 0 := by
  have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ c) w = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp
  simp only [kolmogorovBackwardGen_apply, deriv_const, hd2, mul_zero, add_zero]

/-- `fokkerPlanckSpatialOp` vanishes on constant functions. -/
lemma fokkerPlanckSpatialOp_const (α β c v : ℝ) :
    fokkerPlanckSpatialOp α β (fun _ ↦ c) v = 0 := by
  rw [fokkerPlanckSpatialOp_eq_kolmogorovBackwardGen_neg, kolmogorovBackwardGen_const]

/-- `kolmogorovBackwardGen` maps the zero function to $0$. -/
lemma kolmogorovBackwardGen_zero_fun (α β w : ℝ) :
    kolmogorovBackwardGen α β (0 : ℝ → ℝ) w = 0 :=
  kolmogorovBackwardGen_const α β 0 w

/-- `fokkerPlanckSpatialOp` maps the zero function to $0$. -/
lemma fokkerPlanckSpatialOp_zero_fun (α β v : ℝ) :
    fokkerPlanckSpatialOp α β (0 : ℝ → ℝ) v = 0 :=
  fokkerPlanckSpatialOp_const α β 0 v

/-- Scalar homogeneity of `kolmogorovBackwardGen` on $C^2(\mathbb{R})$ functions. -/
lemma kolmogorovBackwardGen_const_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (α β c w : ℝ) :
    kolmogorovBackwardGen α β (fun x ↦ c * φ x) w = c * kolmogorovBackwardGen α β φ w := by
  have hd1 : deriv (fun x ↦ c * φ x) w = c * deriv φ w :=
    deriv_const_mul c (hφ.differentiable (by norm_num) w)
  have hd2 : iteratedDeriv 2 (fun x ↦ c * φ x) w = c * iteratedDeriv 2 φ w := by
    simpa only [Pi.smul_def, smul_eq_mul] using
      iteratedDeriv_const_smul (n := 2) (x := w) hφ.contDiffAt c
  rw [kolmogorovBackwardGen_apply, kolmogorovBackwardGen_apply, hd1, hd2]
  ring

/-- Scalar homogeneity of `fokkerPlanckSpatialOp` on $C^2(\mathbb{R})$ functions. -/
lemma fokkerPlanckSpatialOp_const_mul {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (α β c v : ℝ) :
    fokkerPlanckSpatialOp α β (fun x ↦ c * f x) v = c * fokkerPlanckSpatialOp α β f v := by
  rw [fokkerPlanckSpatialOp_eq_kolmogorovBackwardGen_neg,
    kolmogorovBackwardGen_const_mul hf, ← fokkerPlanckSpatialOp_eq_kolmogorovBackwardGen_neg]

/-- Additivity of `kolmogorovBackwardGen` on $C^2(\mathbb{R})$ functions. -/
lemma kolmogorovBackwardGen_add {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ)
    (α β w : ℝ) :
    kolmogorovBackwardGen α β (fun x ↦ φ x + ψ x) w =
      kolmogorovBackwardGen α β φ w + kolmogorovBackwardGen α β ψ w := by
  have hd1 : deriv (fun x ↦ φ x + ψ x) w = deriv φ w + deriv ψ w :=
    deriv_add (hφ.differentiable (by norm_num) w) (hψ.differentiable (by norm_num) w)
  have hd2 : iteratedDeriv 2 (fun x ↦ φ x + ψ x) w =
      iteratedDeriv 2 φ w + iteratedDeriv 2 ψ w :=
    iteratedDeriv_add (n := 2) hφ.contDiffAt hψ.contDiffAt
  rw [kolmogorovBackwardGen_apply, kolmogorovBackwardGen_apply, kolmogorovBackwardGen_apply,
    hd1, hd2]
  ring

/-- Additivity of `fokkerPlanckSpatialOp` on $C^2(\mathbb{R})$ functions. -/
lemma fokkerPlanckSpatialOp_add {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (α β v : ℝ) :
    fokkerPlanckSpatialOp α β (fun x ↦ f x + g x) v =
      fokkerPlanckSpatialOp α β f v + fokkerPlanckSpatialOp α β g v := by
  rw [fokkerPlanckSpatialOp_eq_kolmogorovBackwardGen_neg,
    kolmogorovBackwardGen_add hf hg, ← fokkerPlanckSpatialOp_eq_kolmogorovBackwardGen_neg,
    ← fokkerPlanckSpatialOp_eq_kolmogorovBackwardGen_neg]

end DriftDiffusionGenerators

section ShiftedDensityMoments

/-- Integrability of the $\xi$-shifted jump profile $z \mapsto \mathcal{M}_0(z - \xi)$. -/
lemma integrable_shifted_density {M₀ : ℝ → ℝ} (hM₀_int : Integrable M₀) (ξ : ℝ) :
    Integrable (fun z ↦ M₀ (z - ξ)) :=
  hM₀_int.comp_sub_right ξ

/-- Unit-mass preservation $\int_{\mathbb{R}} \mathcal{M}_0(z - \xi)\,\mathrm{d}z = 1$ for a unit
density $\mathcal{M}_0$. -/
lemma integral_shifted_density_eq_one {M₀ : ℝ → ℝ} (hM₀_mass : ∫ z, M₀ z = 1) (ξ : ℝ) :
    ∫ z, M₀ (z - ξ) = 1 := by
  rw [integral_sub_right_eq_self M₀ ξ, hM₀_mass]

/-- Third-absolute-moment integrability of $z \mapsto |z|^3 \mathcal{M}_0(z - \xi)$ from
$\mathcal{M}_0 \ge 0$ and $\mathcal{M}_0, |z|^3 \mathcal{M}_0 \in L^1(\mathbb{R})$. -/
lemma integrable_abs_cube_shifted_density {M₀ : ℝ → ℝ} (hM₀_nonneg : ∀ z, 0 ≤ M₀ z)
    (hM₀_int : Integrable M₀) (hM₀3 : Integrable (fun z ↦ |z| ^ 3 * M₀ z)) (ξ : ℝ) :
    Integrable (fun z ↦ |z| ^ 3 * M₀ (z - ξ)) := by
  have hshift :=
    (integrable_centered_abs_cube_of_abs_cube hM₀_nonneg hM₀_int hM₀3 (-ξ)).comp_sub_right ξ
  refine hshift.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have hz : z - ξ - -ξ = z := by ring
  rw [hz]

/-- Exact mean $\int_{\mathbb{R}} z \mathcal{M}_0(z - \xi)\,\mathrm{d}z = \xi$ for a centered unit
density $\mathcal{M}_0$ ($\int z \mathcal{M}_0(z)\,\mathrm{d}z = 0$). -/
lemma integral_mul_shifted_density_eq {M₀ : ℝ → ℝ} (hM₀_nonneg : ∀ z, 0 ≤ M₀ z)
    (hM₀_int : Integrable M₀) (hM₀_mass : ∫ z, M₀ z = 1)
    (hM₀3 : Integrable (fun z ↦ |z| ^ 3 * M₀ z))
    (hM₀_mean : ∫ z, z * M₀ z = 0) (ξ : ℝ) :
    ∫ z, z * M₀ (z - ξ) = ξ := by
  have h1 := integrable_first_moment_of_abs_cube hM₀_nonneg hM₀_int hM₀3
  let g : ℝ → ℝ := fun u ↦ (u + ξ) * M₀ u
  have heq : (fun z ↦ z * M₀ (z - ξ)) = fun z ↦ g (z - ξ) := by
    ext z; dsimp only [g]; rw [sub_add_cancel]
  rw [heq, integral_sub_right_eq_self g ξ]
  have hg_eq : g = fun u ↦ u * M₀ u + ξ * M₀ u := by ext u; dsimp only [g]; ring
  rw [hg_eq, integral_add h1 (hM₀_int.const_mul ξ), hM₀_mean, zero_add,
    integral_const_mul, hM₀_mass, mul_one]

/-- Exact centered variance $\int_{\mathbb{R}} (z - \xi)^2 \mathcal{M}_0(z - \xi)\,\mathrm{d}z =
\beta$ when $\int z^2 \mathcal{M}_0(z)\,\mathrm{d}z = \beta$. -/
lemma integral_centered_sq_shifted_density_eq {M₀ : ℝ → ℝ} {β : ℝ}
    (hM₀_var : ∫ z, z ^ 2 * M₀ z = β) (ξ : ℝ) :
    ∫ z, (z - ξ) ^ 2 * M₀ (z - ξ) = β := by
  let g : ℝ → ℝ := fun u ↦ u ^ 2 * M₀ u
  have heq : (fun z ↦ (z - ξ) ^ 2 * M₀ (z - ξ)) = fun z ↦ g (z - ξ) := rfl
  rw [heq, integral_sub_right_eq_self g ξ, hM₀_var]

/-- Shift-invariance of the centered third absolute moment:
`centeredAbsMoment3 (fun z ↦ M₀ (z - ξ)) ξ = ∫ u, |u| ^ 3 * M₀ u`, independent of $\xi$. -/
lemma centeredAbsMoment3_shifted_density_eq (M₀ : ℝ → ℝ) (ξ : ℝ) :
    centeredAbsMoment3 (fun z ↦ M₀ (z - ξ)) ξ = ∫ u, |u| ^ 3 * M₀ u := by
  rw [centeredAbsMoment3_apply]
  let g : ℝ → ℝ := fun u ↦ |u| ^ 3 * M₀ u
  have heq : (fun z ↦ |z - ξ| ^ 3 * M₀ (z - ξ)) = fun z ↦ g (z - ξ) := rfl
  rw [heq, integral_sub_right_eq_self g ξ]

end ShiftedDensityMoments

end ProbabilityTheory
