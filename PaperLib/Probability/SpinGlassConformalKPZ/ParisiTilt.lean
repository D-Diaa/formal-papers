module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiVariance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Tilted Markov Step Operator and Uniform Update Regularity

Defines the tilted Gaussian transition step `tiltStep α v f φ x` and establishes:
1. Linearity, `1`-contraction, and `C^1` gradient stability `|deriv (tiltStep α v f φ) x| ≤
   (1 + 2 * (parisiMomConst V 2 + parisiMomConst V 0 * parisiMomConst V 2) * v) * L`
   (in fact `parisiCovBound V * v`).
2. Perturbation stability of `tiltStep` in `α` and `f`, plus the semigroup identity
   `tiltStep α (v₁ + v₂) f φ = tiltStep α v₁ (parisiStepOp α v₂ f) (tiltStep α v₂ f φ)`.
3. Uniform `HasParisiBounds`, `t`-Lipschitz stability, and `1`D difference-quotient
   interpolation bounds for `Function.update β p (Real.sqrt t)`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ParisiTiltOperator

/-- One-step tilted Gaussian Markov transition operator
`(T_{α, v, f} φ)(x) = E_Z[e^{α f(x + Z √v)} φ(x + Z √v)] / E_Z[e^{α f(x + Z √v)}]`. -/
noncomputable def tiltStep (α v : ℝ) (f φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  parisiTiltExpect α v f x (fun z ↦ φ (x + z * Real.sqrt v))

lemma tiltStep_def (α v : ℝ) (f φ : ℝ → ℝ) (x : ℝ) :
    tiltStep α v f φ x = parisiTiltExpect α v f x (fun z ↦ φ (x + z * Real.sqrt v)) := rfl

lemma tiltStep_one {α v : ℝ} {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) :
    tiltStep α v f (fun _ ↦ 1) x = 1 := by
  rw [tiltStep_def, parisiTiltExpect_const hf x 1]

lemma abs_tiltStep_le {α v : ℝ} {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|)
    {φ : ℝ → ℝ} (hφc : Continuous φ) {B : ℝ} (hB : 0 ≤ B) (hφb : ∀ y, |φ y| ≤ B) (x : ℝ) :
    |tiltStep α v f φ x| ≤ B := by
  let γ : Measure ℝ := gaussianReal 0 1
  rw [tiltStep_def, parisiTiltExpect_def]
  have hZpos := parisiTiltZ_pos (α := α) (v := v) hf x
  have hZnn : 0 ≤ (parisiTiltZ α v f x)⁻¹ := inv_nonneg.mpr hZpos.le
  rw [abs_mul, abs_of_nonneg hZnn]
  have hm : AEStronglyMeasurable (fun z ↦ φ (x + z * Real.sqrt v)) γ :=
    (hφc.comp (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable
  have hint := (integrable_exp_alpha_step_mul_pow (α := α) (v := v) hf x hm (C := B) (k := 0)
    fun z ↦ by simp only [pow_zero]; linarith [hφb (x + z * Real.sqrt v)]).abs
  have hintB := (integrable_exp_alpha_step hf x (α := α) (v := v)).mul_const B
  have hle : (∫ z, |Real.exp (α * f (x + z * Real.sqrt v)) * φ (x + z * Real.sqrt v)| ∂γ) ≤
      ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * B ∂γ := by
    refine integral_mono hint hintB fun z ↦ ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hφb _) (Real.exp_pos _).le
  have hI : (∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * B ∂γ) = parisiTiltZ α v f x * B := by
    rw [integral_mul_const, ← parisiTiltZ_def]
  calc (parisiTiltZ α v f x)⁻¹ *
        |∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * φ (x + z * Real.sqrt v) ∂γ|
      ≤ (parisiTiltZ α v f x)⁻¹ *
          ∫ z, |Real.exp (α * f (x + z * Real.sqrt v)) * φ (x + z * Real.sqrt v)| ∂γ :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hZnn
    _ ≤ (parisiTiltZ α v f x)⁻¹ * (parisiTiltZ α v f x * B) :=
        mul_le_mul_of_nonneg_left (hle.trans_eq hI) hZnn
    _ = B := inv_mul_cancel_left₀ hZpos.ne' B

lemma tiltStep_nonneg {α v : ℝ} {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|)
    {φ : ℝ → ℝ} (hφ : ∀ y, 0 ≤ φ y) (x : ℝ) :
    0 ≤ tiltStep α v f φ x := by
  rw [tiltStep_def, parisiTiltExpect_def]
  exact mul_nonneg (inv_nonneg.mpr (parisiTiltZ_pos hf x).le)
    (integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le (hφ _))

lemma tiltStep_add {α v : ℝ} {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁c : Continuous φ₁) (hφ₂c : Continuous φ₂) {B₁ B₂ : ℝ}
    (hφ₁b : ∀ y, |φ₁ y| ≤ B₁) (hφ₂b : ∀ y, |φ₂ y| ≤ B₂) (x : ℝ) :
    tiltStep α v f (fun y ↦ φ₁ y + φ₂ y) x = tiltStep α v f φ₁ x + tiltStep α v f φ₂ x := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hm1 : AEStronglyMeasurable (fun z ↦ φ₁ (x + z * Real.sqrt v)) γ :=
    (hφ₁c.comp (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun z ↦ φ₂ (x + z * Real.sqrt v)) γ :=
    (hφ₂c.comp (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable
  have hi1 := integrable_exp_alpha_step_mul_pow (α := α) (v := v) hf x hm1 (C := |B₁|) (k := 0)
    fun z ↦ by
      simp only [pow_zero]; linarith [hφ₁b (x + z * Real.sqrt v), le_abs_self B₁, abs_nonneg B₁]
  have hi2 := integrable_exp_alpha_step_mul_pow (α := α) (v := v) hf x hm2 (C := |B₂|) (k := 0)
    fun z ↦ by
      simp only [pow_zero]; linarith [hφ₂b (x + z * Real.sqrt v), le_abs_self B₂, abs_nonneg B₂]
  rw [tiltStep_def, tiltStep_def, tiltStep_def, parisiTiltExpect_def, parisiTiltExpect_def,
    parisiTiltExpect_def, ← mul_add]
  congr 1
  rw [← integral_add hi1 hi2]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)

lemma tiltStep_const_mul {α v : ℝ} (f : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    tiltStep α v f (fun y ↦ c * φ y) x = c * tiltStep α v f φ x := by
  rw [tiltStep_def, tiltStep_def, parisiTiltExpect_def, parisiTiltExpect_def]
  have heq : (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * (c * φ (x + z * Real.sqrt v))) =
      fun z ↦ c * (Real.exp (α * f (x + z * Real.sqrt v)) * φ (x + z * Real.sqrt v)) := by
    ext z; ring
  rw [heq, integral_const_mul]; ring

lemma tiltStep_sub {α v : ℝ} {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁c : Continuous φ₁) (hφ₂c : Continuous φ₂) {B₁ B₂ : ℝ}
    (hφ₁b : ∀ y, |φ₁ y| ≤ B₁) (hφ₂b : ∀ y, |φ₂ y| ≤ B₂) (x : ℝ) :
    tiltStep α v f (fun y ↦ φ₁ y - φ₂ y) x = tiltStep α v f φ₁ x - tiltStep α v f φ₂ x := by
  have heq : (fun y ↦ φ₁ y - φ₂ y) = fun y ↦ φ₁ y + (-1) * φ₂ y := by ext y; ring
  have hadd := tiltStep_add (α := α) (v := v) hf hφ₁c (continuous_const.mul hφ₂c) hφ₁b
    (φ₂ := fun y ↦ (-1) * φ₂ y) (B₂ := B₂) (fun y ↦ by
      rw [abs_mul, abs_neg, abs_one, one_mul]; exact hφ₂b y) x
  rw [heq, hadd, tiltStep_const_mul]
  ring

lemma abs_tiltStep_sub_le {α v : ℝ} {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁c : Continuous φ₁) (hφ₂c : Continuous φ₂) {B₁ B₂ : ℝ}
    (hφ₁b : ∀ y, |φ₁ y| ≤ B₁) (hφ₂b : ∀ y, |φ₂ y| ≤ B₂) {ε : ℝ} (hε : 0 ≤ ε)
    (hsub : ∀ y, |φ₁ y - φ₂ y| ≤ ε) (x : ℝ) :
    |tiltStep α v f φ₁ x - tiltStep α v f φ₂ x| ≤ ε := by
  rw [← tiltStep_sub hf hφ₁c hφ₂c hφ₁b hφ₂b x]
  exact abs_tiltStep_le hf (hφ₁c.sub hφ₂c) hε hsub x

private lemma integrable_exp_mul_abs_mul_self_gaussianReal (c : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (c * |z|) * (1 + |z|)) (gaussianReal 0 1) := by
  have h0 := integrable_exp_mul_abs_gaussianReal c
  have h1 := integrable_exp_mul_abs_mul_pow_gaussianReal c 1
  have heq : (fun z : ℝ ↦ Real.exp (c * |z|) * (1 + |z|)) =
      fun z ↦ Real.exp (c * |z|) + Real.exp (c * |z|) * |z| ^ 1 := by
    ext z; simp [pow_one]; ring
  rw [heq]; exact h0.add h1

private lemma hasDerivAt_tiltRatio
    {α α' : ℝ → ℝ} {g g' φ φ' : ℝ → ℝ → ℝ}
    {s₀ δ A G₀ G₁ G₀' G₁' B₀ B₀' : ℝ} (hδ : 0 < δ)
    (hα_diff : ∀ t ∈ Metric.ball s₀ δ, HasDerivAt α (α' t) t)
    (hα_bd : ∀ t ∈ Metric.ball s₀ δ, |α t| ≤ A)
    (hα'_bd : ∀ t ∈ Metric.ball s₀ δ, |α' t| ≤ A)
    (hg_diff : ∀ z, ∀ t ∈ Metric.ball s₀ δ, HasDerivAt (fun s ↦ g s z) (g' t z) t)
    (hg_cont : ∀ t ∈ Metric.ball s₀ δ, Continuous (fun z ↦ g t z))
    (hg'_cont : Continuous (fun z ↦ g' s₀ z))
    (hg_bd : ∀ t ∈ Metric.ball s₀ δ, ∀ z, |g t z| ≤ G₀ + G₁ * |z|)
    (hg'_bd : ∀ t ∈ Metric.ball s₀ δ, ∀ z, |g' t z| ≤ G₀' + G₁' * |z|)
    (hφ_diff : ∀ z, ∀ t ∈ Metric.ball s₀ δ, HasDerivAt (fun s ↦ φ s z) (φ' t z) t)
    (hφ_cont : ∀ t ∈ Metric.ball s₀ δ, Continuous (fun z ↦ φ t z))
    (hφ'_cont : Continuous (fun z ↦ φ' s₀ z))
    (hφ_bd : ∀ t ∈ Metric.ball s₀ δ, ∀ z, |φ t z| ≤ B₀)
    (hφ'_bd : ∀ t ∈ Metric.ball s₀ δ, ∀ z, |φ' t z| ≤ B₀') :
    let γ : Measure ℝ := gaussianReal 0 1
    let Z : ℝ → ℝ := fun t ↦ ∫ z, Real.exp (α t * g t z) ∂γ
    let N : ℝ → ℝ := fun t ↦ ∫ z, Real.exp (α t * g t z) * φ t z ∂γ
    0 < Z s₀ ∧
    HasDerivAt Z (∫ z, Real.exp (α s₀ * g s₀ z) *
      (α' s₀ * g s₀ z + α s₀ * g' s₀ z) ∂γ) s₀ ∧
    HasDerivAt N (∫ z, Real.exp (α s₀ * g s₀ z) *
      (φ' s₀ z + φ s₀ z * (α' s₀ * g s₀ z + α s₀ * g' s₀ z)) ∂γ) s₀ := by
  let γ : Measure ℝ := gaussianReal 0 1
  let Z : ℝ → ℝ := fun t ↦ ∫ z, Real.exp (α t * g t z) ∂γ
  let N : ℝ → ℝ := fun t ↦ ∫ z, Real.exp (α t * g t z) * φ t z ∂γ
  let A₀ : ℝ := |A| * |G₀|
  let A₁ : ℝ := |A| * |G₁|
  have hexp_ub : ∀ t ∈ Metric.ball s₀ δ, ∀ z,
      Real.exp (α t * g t z) ≤ Real.exp A₀ * Real.exp (A₁ * |z|) := fun t ht z ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : α t * g t z ≤ |α t| * |g t z| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |α t| * |g t z| ≤ |A| * (|G₀| + |G₁| * |z|) := by
      refine mul_le_mul ((hα_bd t ht).trans (le_abs_self A)) ?_ (abs_nonneg _) (abs_nonneg A)
      exact (hg_bd t ht z).trans (add_le_add (le_abs_self G₀)
        (mul_le_mul_of_nonneg_right (le_abs_self G₁) (abs_nonneg z)))
    calc α t * g t z ≤ |A| * (|G₀| + |G₁| * |z|) := h1.trans h2
      _ = A₀ + A₁ * |z| := by dsimp only [A₀, A₁]; ring
  have hs_nhds : Metric.ball s₀ δ ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hδ
  have hs₀_mem : s₀ ∈ Metric.ball s₀ δ := Metric.mem_ball_self hδ
  have hint_exp (t : ℝ) (ht : t ∈ Metric.ball s₀ δ) :
      Integrable (fun z ↦ Real.exp (α t * g t z)) γ :=
    ((integrable_exp_mul_abs_gaussianReal A₁).const_mul (Real.exp A₀)).mono'
      ((Real.continuous_exp.comp (continuous_const.mul (hg_cont t ht))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hexp_ub t ht z)
  have hZ_pos : 0 < Z s₀ := by
    have hint_g : Integrable (fun z ↦ α s₀ * g s₀ z) γ :=
      ((integrable_const (|A| * |G₀|)).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (|A| * |G₁|))).mono'
        ((continuous_const.mul (hg_cont s₀ hs₀_mem)).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_mul]
          refine (mul_le_mul ((hα_bd s₀ hs₀_mem).trans (le_abs_self A))
            ((hg_bd s₀ hs₀_mem z).trans (add_le_add (le_abs_self G₀)
              (mul_le_mul_of_nonneg_right (le_abs_self G₁) (abs_nonneg z))))
            (abs_nonneg _) (abs_nonneg A)).trans_eq (by ring))
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) hint_g (hint_exp s₀ hs₀_mem)
    exact (Real.exp_pos _).trans_le hj
  let M₀ : ℝ := |A| * (|G₀| + |G₀'|)
  let M₁ : ℝ := |A| * (|G₁| + |G₁'|)
  let M : ℝ := max M₀ M₁
  let bndZ : ℝ → ℝ := fun z ↦ Real.exp A₀ * M * (Real.exp (A₁ * |z|) * (1 + |z|))
  have hbmZ : Integrable bndZ γ := (integrable_exp_mul_abs_mul_self_gaussianReal A₁).const_mul _
  have hderivZ : HasDerivAt Z (∫ z, Real.exp (α s₀ * g s₀ z) *
      (α' s₀ * g s₀ z + α s₀ * g' s₀ z) ∂γ) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t z ↦ Real.exp (α t * g t z))
      (F' := fun t z ↦ Real.exp (α t * g t z) * (α' t * g t z + α t * g' t z)) hs_nhds
      (eventually_of_mem hs_nhds fun t ht ↦
        (Real.continuous_exp.comp (continuous_const.mul (hg_cont t ht))).aestronglyMeasurable)
      (hint_exp s₀ hs₀_mem)
      (((Real.continuous_exp.comp (continuous_const.mul (hg_cont s₀ hs₀_mem))).mul
        ((continuous_const.mul (hg_cont s₀ hs₀_mem)).add
          (continuous_const.mul hg'_cont))).aestronglyMeasurable)
      (ae_of_all _ fun z t ht ↦ ?_) hbmZ (ae_of_all _ fun z t ht ↦ ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hfac : |α' t * g t z + α t * g' t z| ≤ M₀ + M₁ * |z| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 : |α' t| * |g t z| ≤ |A| * (|G₀| + |G₁| * |z|) :=
          mul_le_mul ((hα'_bd t ht).trans (le_abs_self A))
            ((hg_bd t ht z).trans (add_le_add (le_abs_self G₀)
              (mul_le_mul_of_nonneg_right (le_abs_self G₁) (abs_nonneg z))))
            (abs_nonneg _) (abs_nonneg A)
        have h2 : |α t| * |g' t z| ≤ |A| * (|G₀'| + |G₁'| * |z|) :=
          mul_le_mul ((hα_bd t ht).trans (le_abs_self A))
            ((hg'_bd t ht z).trans (add_le_add (le_abs_self G₀')
              (mul_le_mul_of_nonneg_right (le_abs_self G₁') (abs_nonneg z))))
            (abs_nonneg _) (abs_nonneg A)
        calc |α' t| * |g t z| + |α t| * |g' t z|
            ≤ |A| * (|G₀| + |G₁| * |z|) + |A| * (|G₀'| + |G₁'| * |z|) := add_le_add h1 h2
          _ = M₀ + M₁ * |z| := by dsimp only [M₀, M₁]; ring
      calc Real.exp (α t * g t z) * |α' t * g t z + α t * g' t z|
          ≤ (Real.exp A₀ * Real.exp (A₁ * |z|)) * (M * (1 + |z|)) :=
            mul_le_mul (hexp_ub t ht z) (hfac.trans (by
              have := le_max_left M₀ M₁; have := le_max_right M₀ M₁
              nlinarith [abs_nonneg z])) (abs_nonneg _) (by positivity)
        _ = bndZ z := by dsimp only [bndZ]; ring
    · exact ((hα_diff t ht).mul (hg_diff z t ht)).exp.congr_deriv
        (by dsimp only [Pi.mul_apply])
  let bndN : ℝ → ℝ := fun z ↦
    Real.exp A₀ * (|B₀'| + |B₀| * M) * (Real.exp (A₁ * |z|) * (1 + |z|))
  have hbmN : Integrable bndN γ := (integrable_exp_mul_abs_mul_self_gaussianReal A₁).const_mul _
  have hint_N₀ : Integrable (fun z ↦ Real.exp (α s₀ * g s₀ z) * φ s₀ z) γ :=
    ((hint_exp s₀ hs₀_mem).mul_const |B₀|).mono'
      (((Real.continuous_exp.comp (continuous_const.mul (hg_cont s₀ hs₀_mem))).mul
        (hφ_cont s₀ hs₀_mem)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left ((hφ_bd s₀ hs₀_mem z).trans (le_abs_self B₀))
          (Real.exp_pos _).le)
  have hderivN : HasDerivAt N (∫ z, Real.exp (α s₀ * g s₀ z) *
      (φ' s₀ z + φ s₀ z * (α' s₀ * g s₀ z + α s₀ * g' s₀ z)) ∂γ) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t z ↦ Real.exp (α t * g t z) * φ t z)
      (F' := fun t z ↦ Real.exp (α t * g t z) *
        (φ' t z + φ t z * (α' t * g t z + α t * g' t z))) hs_nhds
      (eventually_of_mem hs_nhds fun t ht ↦
        ((Real.continuous_exp.comp (continuous_const.mul (hg_cont t ht))).mul
          (hφ_cont t ht)).aestronglyMeasurable)
      hint_N₀
      (((Real.continuous_exp.comp (continuous_const.mul (hg_cont s₀ hs₀_mem))).mul
        (hφ'_cont.add ((hφ_cont s₀ hs₀_mem).mul ((continuous_const.mul (hg_cont s₀ hs₀_mem)).add
          (continuous_const.mul hg'_cont))))).aestronglyMeasurable)
      (ae_of_all _ fun z t ht ↦ ?_) hbmN (ae_of_all _ fun z t ht ↦ ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hfac : |α' t * g t z + α t * g' t z| ≤ M * (1 + |z|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 : |α' t| * |g t z| ≤ |A| * (|G₀| + |G₁| * |z|) :=
          mul_le_mul ((hα'_bd t ht).trans (le_abs_self A))
            ((hg_bd t ht z).trans (add_le_add (le_abs_self G₀)
              (mul_le_mul_of_nonneg_right (le_abs_self G₁) (abs_nonneg z))))
            (abs_nonneg _) (abs_nonneg A)
        have h2 : |α t| * |g' t z| ≤ |A| * (|G₀'| + |G₁'| * |z|) :=
          mul_le_mul ((hα_bd t ht).trans (le_abs_self A))
            ((hg'_bd t ht z).trans (add_le_add (le_abs_self G₀')
              (mul_le_mul_of_nonneg_right (le_abs_self G₁') (abs_nonneg z))))
            (abs_nonneg _) (abs_nonneg A)
        have hsum : |α' t| * |g t z| + |α t| * |g' t z| ≤ M₀ + M₁ * |z| :=
          (add_le_add h1 h2).trans_eq (by dsimp only [M₀, M₁]; ring)
        have := le_max_left M₀ M₁; have := le_max_right M₀ M₁
        nlinarith [abs_nonneg z]
      have hφ_fac : |φ' t z + φ t z * (α' t * g t z + α t * g' t z)| ≤
          (|B₀'| + |B₀| * M) * (1 + |z|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have h1 : |φ' t z| ≤ |B₀'| := (hφ'_bd t ht z).trans (le_abs_self B₀')
        have h2 : |φ t z| * |α' t * g t z + α t * g' t z| ≤ |B₀| * (M * (1 + |z|)) :=
          mul_le_mul ((hφ_bd t ht z).trans (le_abs_self B₀)) hfac (abs_nonneg _) (abs_nonneg B₀)
        nlinarith [abs_nonneg z, abs_nonneg B₀']
      calc Real.exp (α t * g t z) * |φ' t z + φ t z * (α' t * g t z + α t * g' t z)|
          ≤ (Real.exp A₀ * Real.exp (A₁ * |z|)) * ((|B₀'| + |B₀| * M) * (1 + |z|)) :=
            mul_le_mul (hexp_ub t ht z) hφ_fac (abs_nonneg _) (by positivity)
        _ = bndN z := by dsimp only [bndN]; ring
    · exact (((hα_diff t ht).mul (hg_diff z t ht)).exp.mul (hφ_diff z t ht)).congr_deriv
        (by dsimp only [Pi.mul_apply]; ring)
  exact ⟨hZ_pos, hderivZ, hderivN⟩

lemma hasDerivAt_tiltStep_x {α v : ℝ} {f φ : ℝ → ℝ}
    (hf_lip : ∀ a b, |f a - f b| ≤ |a - b|) (hf_diff : Differentiable ℝ f)
    (hf1_cont : Continuous (deriv f)) (hf1_bd : ∀ y, |deriv f y| ≤ 1)
    (hφ_diff : Differentiable ℝ φ) (hφ1_cont : Continuous (deriv φ))
    {B₀ B₁ : ℝ} (hφ_bd : ∀ y, |φ y| ≤ B₀) (hφ1_bd : ∀ y, |deriv φ y| ≤ B₁) (x₀ : ℝ) :
    HasDerivAt (tiltStep α v f φ)
      (tiltStep α v f (deriv φ) x₀ + α * parisiTiltCov α v f x₀
        (fun z ↦ φ (x₀ + z * Real.sqrt v)) (fun z ↦ deriv f (x₀ + z * Real.sqrt v))) x₀ := by
  let γ : Measure ℝ := gaussianReal 0 1
  have h1 := hasDerivAt_tiltRatio (α := fun _ ↦ α) (α' := fun _ ↦ 0)
    (g := fun t z ↦ f (t + z * Real.sqrt v)) (g' := fun t z ↦ deriv f (t + z * Real.sqrt v))
    (φ := fun t z ↦ φ (t + z * Real.sqrt v)) (φ' := fun t z ↦ deriv φ (t + z * Real.sqrt v))
    (s₀ := x₀) (δ := 1) (A := |α|) (G₀ := |f x₀| + 1) (G₁ := Real.sqrt v)
    (G₀' := 1) (G₁' := 0) (B₀ := B₀) (B₀' := B₁) zero_lt_one
    (fun t _ ↦ hasDerivAt_const t α) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
    (fun z t _ ↦ by
      have hu : HasDerivAt (fun s ↦ s + z * Real.sqrt v) 1 t :=
        (hasDerivAt_id t).add_const (z * Real.sqrt v)
      exact ((hf_diff _).hasDerivAt.comp t hu).congr_deriv (mul_one _))
    (fun _ _ ↦ hf_diff.continuous.comp (continuous_const.add (continuous_id.mul continuous_const)))
    (hf1_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
    (fun t ht z ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have hsub := hf_lip (t + z * Real.sqrt v) x₀
      have htri : |t + z * Real.sqrt v - x₀| ≤ |t - x₀| + |z * Real.sqrt v| := by
        rw [show t + z * Real.sqrt v - x₀ = (t - x₀) + z * Real.sqrt v by ring]
        exact abs_add_le _ _
      have hle : |f (t + z * Real.sqrt v)| - |f x₀| ≤ 1 + Real.sqrt v * |z| := by
        refine (abs_sub_abs_le_abs_sub _ _).trans (hsub.trans (htri.trans ?_))
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
        linarith [ht]
      linarith)
    (fun _ _ z ↦ by simp only [zero_mul, add_zero]; exact hf1_bd _)
    (fun z t _ ↦ by
      have hu : HasDerivAt (fun s ↦ s + z * Real.sqrt v) 1 t :=
        (hasDerivAt_id t).add_const (z * Real.sqrt v)
      exact ((hφ_diff _).hasDerivAt.comp t hu).congr_deriv (mul_one _))
    (fun _ _ ↦ hφ_diff.continuous.comp (continuous_const.add (continuous_id.mul continuous_const)))
    (hφ1_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
    (fun _ _ z ↦ hφ_bd _) (fun _ _ z ↦ hφ1_bd _)
  have hZpos : 0 < parisiTiltZ α v f x₀ := parisiTiltZ_pos hf_lip x₀
  have hdiv := h1.2.2.div h1.2.1 hZpos.ne'
  have heq : tiltStep α v f φ =
      fun t ↦ (∫ z, Real.exp (α * f (t + z * Real.sqrt v)) * φ (t + z * Real.sqrt v) ∂γ) /
        (∫ z, Real.exp (α * f (t + z * Real.sqrt v)) ∂γ) := by
    ext t; rw [tiltStep_def, parisiTiltExpect_def, parisiTiltZ_def, div_eq_inv_mul]
  rw [heq]
  have hconn : Continuous (fun z ↦ x₀ + z * Real.sqrt v) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hf_int_s₀ : Integrable (fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v)) *
      deriv φ (x₀ + z * Real.sqrt v)) γ :=
    integrable_exp_alpha_step_mul_pow hf_lip x₀
      (hφ1_cont.comp hconn).aestronglyMeasurable
      (C := |B₁|) (k := 0) fun z ↦ by
        simp only [pow_zero]
        nlinarith [hφ1_bd (x₀ + z * Real.sqrt v), le_abs_self B₁, abs_nonneg B₁,
          abs_nonneg (deriv φ (x₀ + z * Real.sqrt v))]
  have hφf'_int : Integrable (fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v)) *
      (φ (x₀ + z * Real.sqrt v) * deriv f (x₀ + z * Real.sqrt v))) γ :=
    integrable_exp_alpha_step_mul_pow hf_lip x₀
      ((hφ_diff.continuous.comp hconn).mul
        (hf1_cont.comp hconn)).aestronglyMeasurable
      (C := |B₀|) (k := 0) fun z ↦ by
        simp only [pow_zero, abs_mul]
        have hmul : |φ (x₀ + z * Real.sqrt v)| * |deriv f (x₀ + z * Real.sqrt v)| ≤ |B₀| * 1 :=
          mul_le_mul ((hφ_bd _).trans (le_abs_self B₀)) (hf1_bd _) (abs_nonneg _) (abs_nonneg B₀)
        nlinarith [abs_nonneg B₀, hmul]
  have hN_split : (∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) *
      (deriv φ (x₀ + z * Real.sqrt v) + φ (x₀ + z * Real.sqrt v) *
        (0 * f (x₀ + z * Real.sqrt v) + α * deriv f (x₀ + z * Real.sqrt v))) ∂γ) =
      (∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) * deriv φ (x₀ + z * Real.sqrt v) ∂γ) +
        α * (∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) *
          (φ (x₀ + z * Real.sqrt v) * deriv f (x₀ + z * Real.sqrt v)) ∂γ) := by
    rw [← integral_const_mul, ← integral_add hf_int_s₀ (hφf'_int.const_mul α)]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  have hZ_split : (∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) *
      (0 * f (x₀ + z * Real.sqrt v) + α * deriv f (x₀ + z * Real.sqrt v)) ∂γ) =
      α * (∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) * deriv f (x₀ + z * Real.sqrt v) ∂γ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  refine hdiv.congr_deriv ?_
  rw [hN_split, hZ_split, tiltStep_def, parisiTiltCov_def, parisiTiltExpect_def,
    parisiTiltExpect_def, parisiTiltExpect_def, parisiTiltExpect_def]
  have hZeq : (∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) ∂γ) = parisiTiltZ α v f x₀ :=
    (parisiTiltZ_def α v f x₀).symm
  rw [hZeq]
  dsimp only [γ]
  have hcomm (z : ℝ) : x₀ + z * Real.sqrt v = x₀ + Real.sqrt v * z := by ring
  simp_rw [hcomm]
  field_simp [hZpos.ne']
  ring

lemma abs_deriv_tiltStep_le {α v V M : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hv0 : 0 ≤ v) (hvV : v ≤ V)
    {f φ : ℝ → ℝ} (hf : HasParisiBounds M f)
    (hφ_diff : Differentiable ℝ φ) (hφ1_cont : Continuous (deriv φ))
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hφ_bd : ∀ y, |φ y| ≤ B₀) (hφ1_bd : ∀ y, |deriv φ y| ≤ B₁) (x : ℝ) :
    |deriv (tiltStep α v f φ) x| ≤ (1 + parisiCovBound V * v) * B₁ := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hf_lip := hf.lipschitz_one
  have hf_diff : Differentiable ℝ f := hf.contDiff.differentiable (by decide)
  have hf1_cont : Continuous (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff).2.2.continuous
  rw [(hasDerivAt_tiltStep_x hf_lip hf_diff hf1_cont hf.abs_deriv_le_one
    hφ_diff hφ1_cont hφ_bd hφ1_bd x).deriv]
  have h1 : |tiltStep α v f (deriv φ) x| ≤ B₁ := abs_tiltStep_le hf_lip hφ1_cont hB₁ hφ1_bd x
  have hφ_lip : ∀ z₁ z₂,
      |φ (x + z₁ * Real.sqrt v) - φ (x + z₂ * Real.sqrt v)| ≤ B₁ * Real.sqrt v * |z₁ - z₂| := by
    intro z₁ z₂
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := deriv φ) (C := B₁)
      (fun y _ ↦ (hφ_diff y).hasDerivAt.hasDerivWithinAt)
      (fun y _ ↦ by simpa [Real.norm_eq_abs] using hφ1_bd y) convex_univ
      (mem_univ (x + z₂ * Real.sqrt v)) (mem_univ (x + z₁ * Real.sqrt v))
    simp only [Real.norm_eq_abs] at hmv
    calc |φ (x + z₁ * Real.sqrt v) - φ (x + z₂ * Real.sqrt v)|
        ≤ B₁ * |(x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v)| := hmv
      _ = B₁ * Real.sqrt v * |z₁ - z₂| := by
          rw [show (x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v) = (z₁ - z₂) * Real.sqrt v
            by ring, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]; ring
  have hf_lipz : ∀ z₁ z₂,
      |deriv f (x + z₁ * Real.sqrt v) - deriv f (x + z₂ * Real.sqrt v)| ≤
        1 * Real.sqrt v * |z₁ - z₂| := fun z₁ z₂ ↦ by
    calc |deriv f (x + z₁ * Real.sqrt v) - deriv f (x + z₂ * Real.sqrt v)|
        ≤ |(x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v)| := hf.deriv_lipschitz_one _ _
      _ = 1 * Real.sqrt v * |z₁ - z₂| := by
          rw [show (x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v) = (z₁ - z₂) * Real.sqrt v
            by ring, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]; ring
  have hcov := abs_parisiTiltCov_le_of_lip hα0 hα1 hv0 hvV hf_lip x
    (hφ_diff.continuous.comp (continuous_const.add
      (continuous_id.mul continuous_const))).aestronglyMeasurable
    (hf1_cont.comp (continuous_const.add
      (continuous_id.mul continuous_const))).aestronglyMeasurable
    (C₁ := B₀) (C₂ := 1) (k₁ := 0) (k₂ := 0)
    (fun z ↦ by
      simp only [pow_zero]
      dsimp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, id_eq]
      nlinarith [hB₀, hφ_bd (x + z * Real.sqrt v)])
    (fun z ↦ by
      simp only [pow_zero]
      dsimp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, id_eq]
      nlinarith [hf.abs_deriv_le_one (x + z * Real.sqrt v)])
    hB₁ zero_le_one hφ_lip hf_lipz
  rw [← parisiCovBound_def, mul_one] at hcov
  have h2 : |α * parisiTiltCov α v f x (fun z ↦ φ (x + z * Real.sqrt v))
      (fun z ↦ deriv f (x + z * Real.sqrt v))| ≤ parisiCovBound V * v * B₁ := by
    rw [abs_mul, abs_of_nonneg hα0]
    calc α * |parisiTiltCov α v f x _ _|
        ≤ 1 * (parisiCovBound V * B₁ * v) := mul_le_mul hα1 hcov (abs_nonneg _) zero_le_one
      _ = parisiCovBound V * v * B₁ := by ring
  calc |tiltStep α v f (deriv φ) x + α * parisiTiltCov α v f x
          (fun z ↦ φ (x + z * Real.sqrt v)) (fun z ↦ deriv f (x + z * Real.sqrt v))|
      ≤ |tiltStep α v f (deriv φ) x| +
          |α * parisiTiltCov α v f x (fun z ↦ φ (x + z * Real.sqrt v))
            (fun z ↦ deriv f (x + z * Real.sqrt v))| := abs_add_le _ _
    _ ≤ B₁ + parisiCovBound V * v * B₁ := add_le_add h1 h2
    _ = (1 + parisiCovBound V * v) * B₁ := by ring

lemma continuous_tiltStep {α v : ℝ} {f φ : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|)
    (hφc : Continuous φ) {B : ℝ} (hφb : ∀ y, |φ y| ≤ B) :
    Continuous (tiltStep α v f φ) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  rw [continuous_iff_continuousAt]; intro x₀
  have hZ_cont : ContinuousAt (parisiTiltZ α v f) x₀ := by
    let bndZ : ℝ → ℝ := fun z ↦ Real.exp (α * f x₀ + |α|) * Real.exp (|α * Real.sqrt v| * |z|)
    have hbmZ : Integrable bndZ γ := (integrable_exp_mul_abs_gaussianReal _).const_mul _
    refine continuousAt_of_dominated (bound := bndZ) ?_ ?_ hbmZ ?_
    · exact Eventually.of_forall fun t ↦ (Real.continuous_exp.comp (continuous_const.mul
        (hf_cont.comp (continuous_const.add
          (continuous_id.mul continuous_const))))).aestronglyMeasurable
    · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with t ht
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hdist : |t - x₀| < 1 := by simpa [Real.dist_eq] using ht
      have hdiff : |f (t + z * Real.sqrt v) - f x₀| ≤ 1 + |z * Real.sqrt v| := by
        have htri : |t + z * Real.sqrt v - x₀| ≤ |t - x₀| + |z * Real.sqrt v| := by
          rw [show t + z * Real.sqrt v - x₀ = (t - x₀) + z * Real.sqrt v by ring]
          exact abs_add_le _ _
        linarith [hf (t + z * Real.sqrt v) x₀]
      have hmul : α * (f (t + z * Real.sqrt v) - f x₀) ≤ |α| + |α * Real.sqrt v| * |z| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        calc |α| * |f (t + z * Real.sqrt v) - f x₀|
            ≤ |α| * (1 + |z * Real.sqrt v|) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg α)
          _ = |α| + |α * Real.sqrt v| * |z| := by rw [mul_add, mul_one, abs_mul, abs_mul]; ring
      calc Real.exp (α * f (t + z * Real.sqrt v))
          = Real.exp (α * f x₀) * Real.exp (α * (f (t + z * Real.sqrt v) - f x₀)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (α * f x₀) * Real.exp (|α| + |α * Real.sqrt v| * |z|) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) (Real.exp_pos _).le
        _ = bndZ z := by dsimp only [bndZ]; rw [Real.exp_add, Real.exp_add]; ring
    · exact ae_of_all _ fun z ↦ (Real.continuous_exp.comp (continuous_const.mul
        (hf_cont.comp (continuous_id.add continuous_const)))).continuousAt
  have hN_cont : ContinuousAt (fun t ↦ ∫ z, Real.exp (α * f (t + z * Real.sqrt v)) *
      φ (t + z * Real.sqrt v) ∂γ) x₀ := by
    let bndN : ℝ → ℝ := fun z ↦
      |B| * Real.exp (α * f x₀ + |α|) * Real.exp (|α * Real.sqrt v| * |z|)
    have hbmN : Integrable bndN γ := (integrable_exp_mul_abs_gaussianReal _).const_mul _
    refine continuousAt_of_dominated (bound := bndN) ?_ ?_ hbmN ?_
    · exact Eventually.of_forall fun t ↦ ((Real.continuous_exp.comp (continuous_const.mul
        (hf_cont.comp (continuous_const.add (continuous_id.mul continuous_const))))).mul
        (hφc.comp (continuous_const.add (continuous_id.mul continuous_const)))).aestronglyMeasurable
    · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with t ht
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hdist : |t - x₀| < 1 := by simpa [Real.dist_eq] using ht
      have hdiff : |f (t + z * Real.sqrt v) - f x₀| ≤ 1 + |z * Real.sqrt v| := by
        have htri : |t + z * Real.sqrt v - x₀| ≤ |t - x₀| + |z * Real.sqrt v| := by
          rw [show t + z * Real.sqrt v - x₀ = (t - x₀) + z * Real.sqrt v by ring]
          exact abs_add_le _ _
        linarith [hf (t + z * Real.sqrt v) x₀]
      have hmul : α * (f (t + z * Real.sqrt v) - f x₀) ≤ |α| + |α * Real.sqrt v| * |z| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        calc |α| * |f (t + z * Real.sqrt v) - f x₀|
            ≤ |α| * (1 + |z * Real.sqrt v|) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg α)
          _ = |α| + |α * Real.sqrt v| * |z| := by rw [mul_add, mul_one, abs_mul, abs_mul]; ring
      have hexp : Real.exp (α * f (t + z * Real.sqrt v)) ≤
          Real.exp (α * f x₀ + |α|) * Real.exp (|α * Real.sqrt v| * |z|) := by
        calc Real.exp (α * f (t + z * Real.sqrt v))
            = Real.exp (α * f x₀) * Real.exp (α * (f (t + z * Real.sqrt v) - f x₀)) := by
              rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (α * f x₀) * Real.exp (|α| + |α * Real.sqrt v| * |z|) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) (Real.exp_pos _).le
          _ = Real.exp (α * f x₀ + |α|) * Real.exp (|α * Real.sqrt v| * |z|) := by
              rw [Real.exp_add, Real.exp_add]; ring
      calc Real.exp (α * f (t + z * Real.sqrt v)) * |φ (t + z * Real.sqrt v)|
          ≤ (Real.exp (α * f x₀ + |α|) * Real.exp (|α * Real.sqrt v| * |z|)) * |B| :=
            mul_le_mul hexp ((hφb _).trans (le_abs_self B)) (abs_nonneg _) (by positivity)
        _ = bndN z := by dsimp only [bndN]; ring
    · exact ae_of_all _ fun z ↦ ((Real.continuous_exp.comp (continuous_const.mul
        (hf_cont.comp (continuous_id.add continuous_const)))).mul
        (hφc.comp (continuous_id.add continuous_const))).continuousAt
  have heq : tiltStep α v f φ = fun t ↦ (parisiTiltZ α v f t)⁻¹ *
      ∫ z, Real.exp (α * f (t + z * Real.sqrt v)) * φ (t + z * Real.sqrt v) ∂γ := by
    ext t; rw [tiltStep_def, parisiTiltExpect_def]
  rw [heq]
  exact (hZ_cont.inv₀ (parisiTiltZ_pos hf x₀).ne').mul hN_cont

lemma continuous_deriv_tiltStep {α v M : ℝ} {f φ : ℝ → ℝ} (hf : HasParisiBounds M f)
    (hφ_diff : Differentiable ℝ φ) (hφ1_cont : Continuous (deriv φ))
    {B₀ B₁ : ℝ} (hφ_bd : ∀ y, |φ y| ≤ B₀) (hφ1_bd : ∀ y, |deriv φ y| ≤ B₁) :
    Continuous (deriv (tiltStep α v f φ)) := by
  have hf_lip := hf.lipschitz_one
  have hf_diff : Differentiable ℝ f := hf.contDiff.differentiable (by decide)
  have hf1_cont : Continuous (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff).2.2.continuous
  have heq : deriv (tiltStep α v f φ) = fun x ↦
      tiltStep α v f (deriv φ) x + α * (tiltStep α v f (fun y ↦ φ y * deriv f y) x -
        tiltStep α v f φ x * tiltStep α v f (deriv f) x) := by
    ext x
    rw [(hasDerivAt_tiltStep_x hf_lip hf_diff hf1_cont hf.abs_deriv_le_one
      hφ_diff hφ1_cont hφ_bd hφ1_bd x).deriv, parisiTiltCov_def, tiltStep_def, tiltStep_def,
      tiltStep_def]
    congr 2
  rw [heq]
  refine (continuous_tiltStep hf_lip hφ1_cont hφ1_bd).add (continuous_const.mul ?_)
  refine (continuous_tiltStep hf_lip (hφ_diff.continuous.mul hf1_cont) (B := |B₀|) fun y ↦ ?_).sub
    ((continuous_tiltStep hf_lip hφ_diff.continuous hφ_bd).mul
      (continuous_tiltStep hf_lip hf1_cont (B := 1) hf.abs_deriv_le_one))
  dsimp only [Pi.mul_apply]; rw [abs_mul]
  calc |φ y| * |deriv f y| ≤ |B₀| * 1 :=
        mul_le_mul ((hφ_bd y).trans (le_abs_self B₀)) (hf.abs_deriv_le_one y)
          (abs_nonneg _) (abs_nonneg B₀)
    _ = |B₀| := mul_one _

lemma tiltStep_sub_const (α v : ℝ) (f : ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    tiltStep α v (fun y ↦ f y - c) φ x = tiltStep α v f φ x := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hZ : parisiTiltZ α v (fun y ↦ f y - c) x =
      Real.exp (-(α * c)) * parisiTiltZ α v f x := by
    rw [parisiTiltZ_def, parisiTiltZ_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  have hN : (∫ z, Real.exp (α * (f (x + z * Real.sqrt v) - c)) * φ (x + z * Real.sqrt v) ∂γ) =
      Real.exp (-(α * c)) *
        ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * φ (x + z * Real.sqrt v) ∂γ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [tiltStep_def, tiltStep_def, parisiTiltExpect_def, parisiTiltExpect_def, hZ, hN]
  calc (Real.exp (-(α * c)) * parisiTiltZ α v f x)⁻¹ *
        (Real.exp (-(α * c)) * ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) *
          φ (x + z * Real.sqrt v) ∂γ)
      = ((Real.exp (-(α * c)))⁻¹ * Real.exp (-(α * c))) * ((parisiTiltZ α v f x)⁻¹ *
          ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * φ (x + z * Real.sqrt v) ∂γ) := by
        rw [mul_inv]; ring
    _ = (parisiTiltZ α v f x)⁻¹ *
          ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) *
            φ (x + z * Real.sqrt v) ∂gaussianReal 0 1 := by
        rw [inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

lemma abs_tiltStep_alpha_sub_le {α₁ α₂ v V L B : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hv0 : 0 ≤ v) (hvV : v ≤ V) (hL : 0 ≤ L) (hB : 0 ≤ B)
    {f φ : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|)
    (hφ_lip : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (hφ_bd : ∀ y, |φ y| ≤ B) (x : ℝ) :
    |tiltStep α₁ v f φ x - tiltStep α₂ v f φ x| ≤ parisiCovBound V * L * |α₁ - α₂| * v := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ by
      refine ⟨ε / (L + 1), by positivity, fun s hs ↦ (hφ_lip s t).trans_lt ?_⟩
      have hdist : |s - t| < ε / (L + 1) := by simpa [Real.dist_eq] using hs
      calc L * |s - t| ≤ L * (ε / (L + 1)) := by gcongr
        _ < (L + 1) * (ε / (L + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by linarith)
  let g_s : ℝ → ℝ := fun y ↦ f y - f x
  have hg_lip : ∀ a b, |g_s a - g_s b| ≤ |a - b| := fun a b ↦ by
    dsimp only [g_s]; rw [sub_sub_sub_cancel_right]; exact hf a b
  have hg_cont : Continuous g_s := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun s hs ↦ (hg_lip s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  let F : ℝ → ℝ := fun t ↦ tiltStep t v f φ x
  have hF_eq : F = fun t ↦ tiltStep t v g_s φ x :=
    funext fun t ↦ (tiltStep_sub_const t v f (f x) φ x).symm
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt F (parisiTiltCov s v g_s x (fun z ↦ φ (x + z * Real.sqrt v))
        (fun z ↦ g_s (x + z * Real.sqrt v))) s := by
    intro s hs
    have h1 := hasDerivAt_tiltRatio (α := fun t ↦ t) (α' := fun _ ↦ 1)
      (g := fun _ z ↦ g_s (x + z * Real.sqrt v)) (g' := fun _ _ ↦ 0)
      (φ := fun _ z ↦ φ (x + z * Real.sqrt v)) (φ' := fun _ _ ↦ 0)
      (s₀ := s) (δ := 1) (A := 2) (G₀ := 0) (G₁ := Real.sqrt v) (G₀' := 0) (G₁' := 0)
      (B₀ := B) (B₀' := 0) zero_lt_one
      (fun t _ ↦ hasDerivAt_id t)
      (fun t ht ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
        linarith [abs_sub_abs_le_abs_sub t s])
      (fun _ _ ↦ by norm_num)
      (fun z t _ ↦ hasDerivAt_const t _)
      (fun _ _ ↦ hg_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
      continuous_const
      (fun _ _ z ↦ by
        have h0 := hf (x + z * Real.sqrt v) x
        dsimp only [g_s]
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at h0
        linarith)
      (fun _ _ _ ↦ by simp)
      (fun z t _ ↦ hasDerivAt_const t _)
      (fun _ _ ↦ hφ_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
      continuous_const
      (fun _ _ z ↦ hφ_bd _) (fun _ _ _ ↦ by simp)
    have hZpos := parisiTiltZ_pos (α := s) (v := v) hg_lip x
    have hdiv := h1.2.2.div h1.2.1 hZpos.ne'
    have hF_rat : F = fun t ↦ (∫ z, Real.exp (t * g_s (x + z * Real.sqrt v)) *
        φ (x + z * Real.sqrt v) ∂γ) / ∫ z, Real.exp (t * g_s (x + z * Real.sqrt v)) ∂γ := by
      rw [hF_eq]; ext t; rw [tiltStep_def, parisiTiltExpect_def, parisiTiltZ_def, div_eq_inv_mul]
    rw [hF_rat]
    refine hdiv.congr_deriv ?_
    rw [parisiTiltCov_def, parisiTiltExpect_def, parisiTiltExpect_def, parisiTiltExpect_def]
    have hZeq : (∫ z, Real.exp (s * g_s (x + z * Real.sqrt v)) ∂γ) = parisiTiltZ s v g_s x :=
      (parisiTiltZ_def s v g_s x).symm
    have h0a : (∫ z, Real.exp (s * g_s (x + z * Real.sqrt v)) *
        (0 + φ (x + z * Real.sqrt v) * (1 * g_s (x + z * Real.sqrt v) + s * 0)) ∂γ) =
        ∫ z, Real.exp (s * g_s (x + z * Real.sqrt v)) *
          (φ (x + z * Real.sqrt v) * g_s (x + z * Real.sqrt v)) ∂γ :=
      integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    have h0b : (∫ z, Real.exp (s * g_s (x + z * Real.sqrt v)) *
        (1 * g_s (x + z * Real.sqrt v) + s * 0) ∂γ) =
        ∫ z, Real.exp (s * g_s (x + z * Real.sqrt v)) * g_s (x + z * Real.sqrt v) ∂γ :=
      integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    rw [hZeq, h0a, h0b]
    dsimp only [γ]
    set Z := parisiTiltZ s v g_s x
    set N := ∫ z, Real.exp (s * g_s (x + z * Real.sqrt v)) * φ (x + z * Real.sqrt v)
      ∂gaussianReal 0 1
    set I1 := ∫ z, Real.exp (s * g_s (x + z * Real.sqrt v)) *
      (φ (x + z * Real.sqrt v) * g_s (x + z * Real.sqrt v)) ∂gaussianReal 0 1
    set I2 := ∫ z, Real.exp (s * g_s (x + z * Real.sqrt v)) * g_s (x + z * Real.sqrt v)
      ∂gaussianReal 0 1
    field_simp [hZpos.ne']
  have hbd : ∀ s ∈ Set.Icc (min α₁ α₂) (max α₁ α₂),
      ‖parisiTiltCov s v g_s x (fun z ↦ φ (x + z * Real.sqrt v))
        (fun z ↦ g_s (x + z * Real.sqrt v))‖ ≤ parisiCovBound V * L * v := fun s hs ↦ by
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(le_min hα₁0 hα₂0).trans hs.1, hs.2.trans (max_le hα₁1 hα₂1)⟩
    have hconn : Continuous (fun z ↦ x + z * Real.sqrt v) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hφ_lipz : ∀ z₁ z₂,
        |φ (x + z₁ * Real.sqrt v) - φ (x + z₂ * Real.sqrt v)| ≤ L * Real.sqrt v * |z₁ - z₂| :=
      fun z₁ z₂ ↦ by
        calc |φ (x + z₁ * Real.sqrt v) - φ (x + z₂ * Real.sqrt v)|
            ≤ L * |(x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v)| := hφ_lip _ _
          _ = L * Real.sqrt v * |z₁ - z₂| := by
              rw [show (x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v) = (z₁ - z₂) * Real.sqrt v
                by ring, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]; ring
    have hg_lipz : ∀ z₁ z₂,
        |g_s (x + z₁ * Real.sqrt v) - g_s (x + z₂ * Real.sqrt v)| ≤
          1 * Real.sqrt v * |z₁ - z₂| := fun z₁ z₂ ↦ by
      calc |g_s (x + z₁ * Real.sqrt v) - g_s (x + z₂ * Real.sqrt v)|
          ≤ |(x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v)| := hg_lip _ _
        _ = 1 * Real.sqrt v * |z₁ - z₂| := by
            rw [show (x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v) = (z₁ - z₂) * Real.sqrt v
              by ring, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]; ring
    have hcov := abs_parisiTiltCov_le_of_lip hs01.1 hs01.2 hv0 hvV hg_lip x
      (hφ_cont.comp hconn).aestronglyMeasurable (hg_cont.comp hconn).aestronglyMeasurable
      (C₁ := B) (C₂ := Real.sqrt v) (k₁ := 0) (k₂ := 1)
      (fun z ↦ by
        simp only [pow_zero]; dsimp only [Function.comp_def]
        nlinarith [hB, hφ_bd (x + z * Real.sqrt v)])
      (fun z ↦ by
        simp only [pow_one]; dsimp only [Function.comp_def]
        have h0 := hf (x + z * Real.sqrt v) x
        dsimp only [g_s]
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at h0
        nlinarith [Real.sqrt_nonneg v])
      hL zero_le_one hφ_lipz hg_lipz
    rw [← parisiCovBound_def, mul_one] at hcov
    simpa [Real.norm_eq_abs, Function.comp_def] using hcov
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (min α₁ α₂) (max α₁ α₂))
    (f := F) (f' := fun s ↦ parisiTiltCov s v g_s x (fun z ↦ φ (x + z * Real.sqrt v))
      (fun z ↦ g_s (x + z * Real.sqrt v)))
    (fun s hs ↦ (hderiv s ⟨(le_min hα₁0 hα₂0).trans hs.1,
      hs.2.trans (max_le hα₁1 hα₂1)⟩).hasDerivWithinAt)
    hbd (convex_Icc _ _) (Set.left_mem_Icc.mpr min_le_max) (Set.right_mem_Icc.mpr min_le_max)
  have hdiff : |F α₁ - F α₂| = ‖F (max α₁ α₂) - F (min α₁ α₂)‖ := by
    rw [Real.norm_eq_abs]
    rcases le_total α₁ α₂ with h | h
    · rw [max_eq_right h, min_eq_left h, abs_sub_comm]
    · rw [max_eq_left h, min_eq_right h]
  have hnorm : ‖max α₁ α₂ - min α₁ α₂‖ = |α₁ - α₂| := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr min_le_max)]
    rcases le_total α₁ α₂ with h | h
    · rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  calc |tiltStep α₁ v f φ x - tiltStep α₂ v f φ x| = |F α₁ - F α₂| := rfl
    _ = ‖F (max α₁ α₂) - F (min α₁ α₂)‖ := hdiff
    _ ≤ parisiCovBound V * L * v * ‖max α₁ α₂ - min α₁ α₂‖ := hmvt
    _ = parisiCovBound V * L * |α₁ - α₂| * v := by rw [hnorm]; ring

lemma abs_tiltStep_f_sub_le {α v V L B ε : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hv0 : 0 ≤ v) (hvV : v ≤ V) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hε : 0 ≤ ε) {f₁ f₂ φ : ℝ → ℝ}
    (hf₁ : ∀ a b, |f₁ a - f₁ b| ≤ |a - b|) (hf₂ : ∀ a b, |f₂ a - f₂ b| ≤ |a - b|)
    (hφ_lip : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (hφ_bd : ∀ y, |φ y| ≤ B)
    (hf_diff : ∀ a b, |(f₂ a - f₁ a) - (f₂ b - f₁ b)| ≤ ε * |a - b|) (x : ℝ) :
    |tiltStep α v f₁ φ x - tiltStep α v f₂ φ x| ≤ parisiCovBound V * L * ε * v := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun δ hδ ↦ by
      refine ⟨δ / (L + 1), by positivity, fun s hs ↦ (hφ_lip s t).trans_lt ?_⟩
      have hdist : |s - t| < δ / (L + 1) := by simpa [Real.dist_eq] using hs
      calc L * |s - t| ≤ L * (δ / (L + 1)) := by gcongr
        _ < (L + 1) * (δ / (L + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = δ := mul_div_cancel₀ δ (by linarith)
  let d : ℝ → ℝ := fun y ↦ (f₂ y - f₁ y) - (f₂ x - f₁ x)
  let fs : ℝ → ℝ → ℝ := fun s y ↦ (f₁ y - f₁ x) + s * d y
  have hd_lip : ∀ a b, |d a - d b| ≤ ε * |a - b| := fun a b ↦ by
    dsimp only [d]; rw [sub_sub_sub_cancel_right]; exact hf_diff a b
  have hd_cont : Continuous d := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun δ hδ ↦ by
      refine ⟨δ / (ε + 1), by positivity, fun s hs ↦ (hd_lip s t).trans_lt ?_⟩
      have hdist : |s - t| < δ / (ε + 1) := by simpa [Real.dist_eq] using hs
      calc ε * |s - t| ≤ ε * (δ / (ε + 1)) := by gcongr
        _ < (ε + 1) * (δ / (ε + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = δ := mul_div_cancel₀ δ (by linarith)
  have hf₁_cont : Continuous f₁ := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun δ hδ ↦
      ⟨δ, hδ, fun s hs ↦ (hf₁ s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  have hfs_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a b, |fs s a - fs s b| ≤ |a - b| := fun s hs a b ↦ by
    have heq : fs s a - fs s b = (1 - s) * (f₁ a - f₁ b) + s * (f₂ a - f₂ b) := by
      dsimp only [fs, d]; ring
    rw [heq]
    calc |(1 - s) * (f₁ a - f₁ b) + s * (f₂ a - f₂ b)|
        ≤ |(1 - s) * (f₁ a - f₁ b)| + |s * (f₂ a - f₂ b)| := abs_add_le _ _
      _ = (1 - s) * |f₁ a - f₁ b| + s * |f₂ a - f₂ b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
      _ ≤ (1 - s) * |a - b| + s * |a - b| :=
          add_le_add (mul_le_mul_of_nonneg_left (hf₁ a b) (sub_nonneg.mpr hs.2))
            (mul_le_mul_of_nonneg_left (hf₂ a b) hs.1)
      _ = |a - b| := by ring
  let F : ℝ → ℝ := fun s ↦ tiltStep α v (fs s) φ x
  have hF0 : F 0 = tiltStep α v f₁ φ x := by
    dsimp only [F]
    have heq : fs 0 = fun y ↦ f₁ y - f₁ x := by ext y; simp [fs]
    rw [heq, tiltStep_sub_const]
  have hF1 : F 1 = tiltStep α v f₂ φ x := by
    dsimp only [F]
    have heq : fs 1 = fun y ↦ f₂ y - f₂ x := by ext y; dsimp only [fs, d]; ring
    rw [heq, tiltStep_sub_const]
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt F (α * parisiTiltCov α v (fs s) x (fun z ↦ φ (x + z * Real.sqrt v))
        (fun z ↦ d (x + z * Real.sqrt v))) s := by
    intro s hs
    have h1 := hasDerivAt_tiltRatio (α := fun _ ↦ α) (α' := fun _ ↦ 0)
      (g := fun t z ↦ fs t (x + z * Real.sqrt v)) (g' := fun _ z ↦ d (x + z * Real.sqrt v))
      (φ := fun _ z ↦ φ (x + z * Real.sqrt v)) (φ' := fun _ _ ↦ 0)
      (s₀ := s) (δ := 1) (A := 1) (G₀ := 0) (G₁ := (1 + 2 * ε) * Real.sqrt v)
      (G₀' := 0) (G₁' := ε * Real.sqrt v) (B₀ := B) (B₀' := 0) zero_lt_one
      (fun t _ ↦ hasDerivAt_const t α)
      (fun _ _ ↦ by rw [abs_of_nonneg hα0]; exact hα1)
      (fun _ _ ↦ by norm_num)
      (fun z t _ ↦ by
        have hlin : HasDerivAt (fun u ↦ (f₁ (x + z * Real.sqrt v) - f₁ x) +
            u * d (x + z * Real.sqrt v)) (d (x + z * Real.sqrt v)) t := by
          simpa using ((hasDerivAt_id t).mul_const (d (x + z * Real.sqrt v))).const_add
            (f₁ (x + z * Real.sqrt v) - f₁ x)
        exact hlin)
      (fun t _ ↦ ((hf₁_cont.sub continuous_const).add (continuous_const.mul hd_cont)).comp
        (continuous_const.add (continuous_id.mul continuous_const)))
      (hd_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
      (fun t ht z ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht2 : |t| ≤ 2 := by
          have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
          linarith [abs_sub_abs_le_abs_sub t s]
        have h1z : |f₁ (x + z * Real.sqrt v) - f₁ x| ≤ Real.sqrt v * |z| := by
          have h := hf₁ (x + z * Real.sqrt v) x
          rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at h
          linarith
        have hdz : |d (x + z * Real.sqrt v)| ≤ ε * Real.sqrt v * |z| := by
          have h := hd_lip (x + z * Real.sqrt v) x
          have hdx : d x = 0 := by simp [d]
          rw [hdx, sub_zero, add_sub_cancel_left, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg v)] at h
          linarith
        calc |fs t (x + z * Real.sqrt v)|
            ≤ |f₁ (x + z * Real.sqrt v) - f₁ x| + |t| * |d (x + z * Real.sqrt v)| := by
              dsimp only [fs]; exact (abs_add_le _ _).trans (by rw [abs_mul])
          _ ≤ Real.sqrt v * |z| + 2 * (ε * Real.sqrt v * |z|) :=
              add_le_add h1z (mul_le_mul ht2 hdz (abs_nonneg _) zero_le_two)
          _ = 0 + (1 + 2 * ε) * Real.sqrt v * |z| := by ring)
      (fun _ _ z ↦ by
        have h := hd_lip (x + z * Real.sqrt v) x
        have hdx : d x = 0 := by simp [d]
        rw [hdx, sub_zero, add_sub_cancel_left, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg v)] at h
        linarith)
      (fun z t _ ↦ hasDerivAt_const t _)
      (fun _ _ ↦ hφ_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
      continuous_const
      (fun _ _ z ↦ hφ_bd _) (fun _ _ _ ↦ by simp)
    have hZpos := parisiTiltZ_pos (α := α) (v := v) (hfs_lip s hs) x
    have hdiv := h1.2.2.div h1.2.1 hZpos.ne'
    have hF_rat : F = fun t ↦ (∫ z, Real.exp (α * fs t (x + z * Real.sqrt v)) *
        φ (x + z * Real.sqrt v) ∂γ) / ∫ z, Real.exp (α * fs t (x + z * Real.sqrt v)) ∂γ := by
      ext t; dsimp only [F]
      rw [tiltStep_def, parisiTiltExpect_def, parisiTiltZ_def, div_eq_inv_mul]
    rw [hF_rat]
    refine hdiv.congr_deriv ?_
    rw [parisiTiltCov_def, parisiTiltExpect_def, parisiTiltExpect_def, parisiTiltExpect_def]
    have hZeq : (∫ z, Real.exp (α * fs s (x + z * Real.sqrt v)) ∂γ) =
        parisiTiltZ α v (fs s) x := (parisiTiltZ_def α v (fs s) x).symm
    have h0a : (∫ z, Real.exp (α * fs s (x + z * Real.sqrt v)) *
        (0 + φ (x + z * Real.sqrt v) * (0 * fs s (x + z * Real.sqrt v) +
          α * d (x + z * Real.sqrt v))) ∂γ) =
        α * ∫ z, Real.exp (α * fs s (x + z * Real.sqrt v)) *
          (φ (x + z * Real.sqrt v) * d (x + z * Real.sqrt v)) ∂γ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    have h0b : (∫ z, Real.exp (α * fs s (x + z * Real.sqrt v)) *
        (0 * fs s (x + z * Real.sqrt v) + α * d (x + z * Real.sqrt v)) ∂γ) =
        α * ∫ z, Real.exp (α * fs s (x + z * Real.sqrt v)) * d (x + z * Real.sqrt v) ∂γ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    rw [hZeq, h0a, h0b]
    dsimp only [γ]
    set Z := parisiTiltZ α v (fs s) x
    set N := ∫ z, Real.exp (α * fs s (x + z * Real.sqrt v)) * φ (x + z * Real.sqrt v)
      ∂gaussianReal 0 1
    set I1 := ∫ z, Real.exp (α * fs s (x + z * Real.sqrt v)) *
      (φ (x + z * Real.sqrt v) * d (x + z * Real.sqrt v)) ∂gaussianReal 0 1
    set I2 := ∫ z, Real.exp (α * fs s (x + z * Real.sqrt v)) * d (x + z * Real.sqrt v)
      ∂gaussianReal 0 1
    field_simp [hZpos.ne']
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖α * parisiTiltCov α v (fs s) x (fun z ↦ φ (x + z * Real.sqrt v))
        (fun z ↦ d (x + z * Real.sqrt v))‖ ≤ parisiCovBound V * L * ε * v := fun s hs ↦ by
    have hconn : Continuous (fun z ↦ x + z * Real.sqrt v) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hφ_lipz : ∀ z₁ z₂,
        |φ (x + z₁ * Real.sqrt v) - φ (x + z₂ * Real.sqrt v)| ≤ L * Real.sqrt v * |z₁ - z₂| :=
      fun z₁ z₂ ↦ by
        calc |φ (x + z₁ * Real.sqrt v) - φ (x + z₂ * Real.sqrt v)|
            ≤ L * |(x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v)| := hφ_lip _ _
          _ = L * Real.sqrt v * |z₁ - z₂| := by
              rw [show (x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v) = (z₁ - z₂) * Real.sqrt v
                by ring, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]; ring
    have hd_lipz : ∀ z₁ z₂,
        |d (x + z₁ * Real.sqrt v) - d (x + z₂ * Real.sqrt v)| ≤
          ε * Real.sqrt v * |z₁ - z₂| := fun z₁ z₂ ↦ by
      calc |d (x + z₁ * Real.sqrt v) - d (x + z₂ * Real.sqrt v)|
          ≤ ε * |(x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v)| := hd_lip _ _
        _ = ε * Real.sqrt v * |z₁ - z₂| := by
            rw [show (x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v) = (z₁ - z₂) * Real.sqrt v
              by ring, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]; ring
    have hcov := abs_parisiTiltCov_le_of_lip hα0 hα1 hv0 hvV (hfs_lip s hs) x
      (hφ_cont.comp hconn).aestronglyMeasurable (hd_cont.comp hconn).aestronglyMeasurable
      (C₁ := B) (C₂ := ε * Real.sqrt v) (k₁ := 0) (k₂ := 1)
      (fun z ↦ by
        simp only [pow_zero]; dsimp only [Function.comp_def]
        nlinarith [hB, hφ_bd (x + z * Real.sqrt v)])
      (fun z ↦ by
        simp only [pow_one]; dsimp only [Function.comp_def]
        have h := hd_lip (x + z * Real.sqrt v) x
        have hdx : d x = 0 := by simp [d]
        rw [hdx, sub_zero, add_sub_cancel_left, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg v)] at h
        nlinarith [hε, Real.sqrt_nonneg v])
      hL hε hφ_lipz hd_lipz
    rw [← parisiCovBound_def] at hcov
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hα0]
    calc α * |parisiTiltCov α v (fs s) x _ _|
        ≤ 1 * (parisiCovBound V * L * ε * v) := mul_le_mul hα1 hcov (abs_nonneg _) zero_le_one
      _ = parisiCovBound V * L * ε * v := one_mul _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := fun s ↦ α * parisiTiltCov α v (fs s) x (fun z ↦ φ (x + z * Real.sqrt v))
      (fun z ↦ d (x + z * Real.sqrt v)))
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) hbd (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one, abs_sub_comm, hF0, hF1]
    at hmvt
  exact hmvt

lemma tiltStep_semigroup {α v₁ v₂ : ℝ} (hα : 0 ≤ α) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    {f φ : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|) (hφc : Continuous φ)
    {B : ℝ} (hφb : ∀ y, |φ y| ≤ B) (x : ℝ) :
    tiltStep α (v₁ + v₂) f φ x =
      tiltStep α v₁ (parisiStepOp α v₂ f) (tiltStep α v₂ f φ) x := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hm12 : AEMeasurable (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)
      (γ.prod γ) :=
    ((measurable_fst.mul_const _).add (measurable_snd.mul_const _)).aemeasurable
  have hm_single : AEMeasurable (fun z : ℝ ↦ z * Real.sqrt (v₁ + v₂)) γ :=
    (measurable_id.mul_const _).aemeasurable
  have hmap_law : (γ.prod γ).map (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂) =
      γ.map (fun z : ℝ ↦ z * Real.sqrt (v₁ + v₂)) := by
    refine Measure.ext_of_charFun <| funext fun t ↦ ?_
    have hL : charFun ((γ.prod γ).map (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) t =
        ∫ p : ℝ × ℝ, Complex.exp (((t * Real.sqrt v₁ * p.1 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((t * Real.sqrt v₂ * p.2 : ℝ) : ℂ) * Complex.I) ∂(γ.prod γ) := by
      rw [charFun_apply_real, integral_map hm12 (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hmul : (∫ p : ℝ × ℝ, Complex.exp (((t * Real.sqrt v₁ * p.1 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((t * Real.sqrt v₂ * p.2 : ℝ) : ℂ) * Complex.I) ∂(γ.prod γ)) =
        (∫ z : ℝ, Complex.exp (((t * Real.sqrt v₁ * z : ℝ) : ℂ) * Complex.I) ∂γ) *
          ∫ z : ℝ, Complex.exp (((t * Real.sqrt v₂ * z : ℝ) : ℂ) * Complex.I) ∂γ :=
      integral_prod_mul (f := fun z : ℝ ↦ Complex.exp (((t * Real.sqrt v₁ * z : ℝ) : ℂ) *
            Complex.I))
        (g := fun z : ℝ ↦ Complex.exp (((t * Real.sqrt v₂ * z : ℝ) : ℂ) * Complex.I))
    have hcf (c : ℝ) : (∫ z : ℝ, Complex.exp (((t * c * z : ℝ) : ℂ) * Complex.I) ∂γ) =
        Complex.exp (-((t * c : ℝ) : ℂ) ^ 2 / 2) := by
      have h1 : charFun γ (t * c) =
          ∫ z : ℝ, Complex.exp (((t * c * z : ℝ) : ℂ) * Complex.I) ∂γ := by
        rw [charFun_apply_real]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        push_cast; ring_nf
      rw [← h1, charFun_gaussianReal]; simp [sq]; ring_nf
    have hR : charFun (γ.map (fun z : ℝ ↦ z * Real.sqrt (v₁ + v₂))) t =
        Complex.exp (-((t * Real.sqrt (v₁ + v₂) : ℝ) : ℂ) ^ 2 / 2) := by
      rw [charFun_apply_real, integral_map hm_single (by fun_prop), ← hcf (Real.sqrt (v₁ + v₂))]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only; push_cast; ring_nf
    rw [hL, hmul, hcf (Real.sqrt v₁), hcf (Real.sqrt v₂), hR, ← Complex.exp_add]
    congr 1
    simp only [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hv₁, Real.sq_sqrt hv₂,
      Real.sq_sqrt (add_nonneg hv₁ hv₂)]
    push_cast; ring
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (α * f (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂))) *
        φ (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂))) (γ.prod γ) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦
        (B * Real.exp (α * |f x|)) *
          (Real.exp (α * Real.sqrt v₁ * |p.1|) * Real.exp (α * Real.sqrt v₂ * |p.2|)))
        (γ.prod γ) :=
      ((integrable_exp_mul_abs_gaussianReal (α * Real.sqrt v₁)).mul_prod
        (integrable_exp_mul_abs_gaussianReal (α * Real.sqrt v₂))).const_mul _
    refine hdom.mono' (((Real.continuous_exp.comp (continuous_const.mul
        (hf_cont.comp (by fun_prop)))).mul (hφc.comp (by fun_prop))).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : α * f (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) ≤
        α * |f x| + α * Real.sqrt v₁ * |p.1| + α * Real.sqrt v₂ * |p.2| := by
      have hd := hf (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) x
      rw [add_sub_cancel_left] at hd
      have htri : |p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂| ≤
          Real.sqrt v₁ * |p.1| + Real.sqrt v₂ * |p.2| :=
        (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (Real.sqrt_nonneg _)]; ring)
      have hfx : f (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) ≤
          |f x| + (Real.sqrt v₁ * |p.1| + Real.sqrt v₂ * |p.2|) := by
        linarith [le_abs_self (f x),
          le_abs_self (f (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) - f x)]
      nlinarith [hα]
    have hexp : Real.exp (α * f (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂))) ≤
        Real.exp (α * |f x|) * (Real.exp (α * Real.sqrt v₁ * |p.1|) *
          Real.exp (α * Real.sqrt v₂ * |p.2|)) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [h1])
    calc Real.exp (α * f (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂))) *
          |φ (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂))|
        ≤ (Real.exp (α * |f x|) * (Real.exp (α * Real.sqrt v₁ * |p.1|) *
            Real.exp (α * Real.sqrt v₂ * |p.2|))) * B :=
          mul_le_mul hexp (hφb _) (abs_nonneg _) (by positivity)
      _ = (B * Real.exp (α * |f x|)) *
          (Real.exp (α * Real.sqrt v₁ * |p.1|) * Real.exp (α * Real.sqrt v₂ * |p.2|)) := by ring
  have hnum_eq : (∫ z₁, (∫ z₂, Real.exp (α * f (x + z₁ * Real.sqrt v₁ + z₂ * Real.sqrt v₂)) *
        φ (x + z₁ * Real.sqrt v₁ + z₂ * Real.sqrt v₂) ∂γ) ∂γ) =
      ∫ z, Real.exp (α * f (x + z * Real.sqrt (v₁ + v₂))) *
        φ (x + z * Real.sqrt (v₁ + v₂)) ∂γ := by
    have hint_prod2 : Integrable (fun p : ℝ × ℝ ↦
        Real.exp (α * f (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) *
          φ (x + p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) (γ.prod γ) :=
      hint_prod.congr (ae_of_all _ fun p ↦ by dsimp only; ring_nf)
    have h1 : (∫ z₁, (∫ z₂, Real.exp (α * f (x + z₁ * Real.sqrt v₁ + z₂ * Real.sqrt v₂)) *
          φ (x + z₁ * Real.sqrt v₁ + z₂ * Real.sqrt v₂) ∂γ) ∂γ) =
        ∫ p : ℝ × ℝ, Real.exp (α * f (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂))) *
          φ (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) ∂(γ.prod γ) := by
      rw [← integral_prod _ hint_prod2]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; ring_nf)
    have h2 : (∫ p : ℝ × ℝ, Real.exp (α * f (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂))) *
          φ (x + (p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) ∂(γ.prod γ)) =
        ∫ u, Real.exp (α * f (x + u)) * φ (x + u)
          ∂((γ.prod γ).map (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt v₁ + p.2 * Real.sqrt v₂)) :=
      (integral_map hm12 (((Real.continuous_exp.comp (continuous_const.mul
        (hf_cont.comp (continuous_const.add continuous_id)))).mul
        (hφc.comp (continuous_const.add continuous_id))).aestronglyMeasurable)).symm
    have h3 : (∫ u, Real.exp (α * f (x + u)) * φ (x + u)
          ∂(γ.map (fun z : ℝ ↦ z * Real.sqrt (v₁ + v₂)))) =
        ∫ z, Real.exp (α * f (x + z * Real.sqrt (v₁ + v₂))) *
          φ (x + z * Real.sqrt (v₁ + v₂)) ∂γ :=
      integral_map hm_single (((Real.continuous_exp.comp (continuous_const.mul
        (hf_cont.comp (continuous_const.add continuous_id)))).mul
        (hφc.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
    rw [h1, h2, hmap_law, h3]
  rcases hα.eq_or_lt with rfl | hαpos
  · have hZ1 : ∀ y g, parisiTiltZ 0 v₁ g y = 1 := fun y g ↦ by
      rw [parisiTiltZ_def]; simp [probReal_univ]
    have hZ2 : ∀ y g, parisiTiltZ 0 v₂ g y = 1 := fun y g ↦ by
      rw [parisiTiltZ_def]; simp [probReal_univ]
    have hZ12 : parisiTiltZ 0 (v₁ + v₂) f x = 1 := by
      rw [parisiTiltZ_def]; simp [probReal_univ]
    rw [tiltStep_def, tiltStep_def, parisiTiltExpect_def, parisiTiltExpect_def, hZ12, hZ1]
    simp only [inv_one, one_mul, zero_mul, Real.exp_zero] at hnum_eq ⊢
    calc (∫ z, φ (x + z * Real.sqrt (v₁ + v₂)) ∂γ)
        = ∫ z₁, (∫ z₂, φ (x + z₁ * Real.sqrt v₁ + z₂ * Real.sqrt v₂) ∂γ) ∂γ := by
          simpa using hnum_eq.symm
      _ = ∫ z₁, tiltStep 0 v₂ f φ (x + z₁ * Real.sqrt v₁) ∂γ := by
          refine integral_congr_ae (ae_of_all _ fun z₁ ↦ ?_)
          dsimp only [γ]; rw [tiltStep_def, parisiTiltExpect_def, hZ2]
          simp [add_assoc]
  · have hstep_eq : ∀ y, Real.exp (α * parisiStepOp α v₂ f y) = parisiTiltZ α v₂ f y := fun y ↦ by
      rw [parisiStepOp_eq_log_tiltZ hαpos, mul_inv_cancel_left₀ hαpos.ne',
        Real.exp_log (parisiTiltZ_pos hf y)]
    have hZ_eq : parisiTiltZ α v₁ (parisiStepOp α v₂ f) x = parisiTiltZ α (v₁ + v₂) f x := by
      have heq1 : parisiTiltZ α (v₁ + v₂) f x =
          Real.exp (α * parisiStepOp α (v₁ + v₂) f x) := by
        rw [parisiStepOp_eq_log_tiltZ hαpos, mul_inv_cancel_left₀ hαpos.ne',
          Real.exp_log (parisiTiltZ_pos hf x)]
      have heq2 : parisiTiltZ α v₁ (parisiStepOp α v₂ f) x =
          Real.exp (α * parisiStepOp α v₁ (parisiStepOp α v₂ f) x) := by
        rw [parisiStepOp_eq_log_tiltZ hαpos, mul_inv_cancel_left₀ hαpos.ne',
          Real.exp_log (parisiTiltZ_pos (parisiStepOp_lipschitz_one hα hf) x)]
      rw [heq1, heq2, parisiStepOp_semigroupGen hα hv₁ hv₂ hf x]
    have hnum2 : (∫ z₁, Real.exp (α * parisiStepOp α v₂ f (x + z₁ * Real.sqrt v₁)) *
          tiltStep α v₂ f φ (x + z₁ * Real.sqrt v₁) ∂γ) =
        ∫ z, Real.exp (α * f (x + z * Real.sqrt (v₁ + v₂))) *
          φ (x + z * Real.sqrt (v₁ + v₂)) ∂γ := by
      rw [← hnum_eq]
      refine integral_congr_ae (ae_of_all _ fun z₁ ↦ ?_)
      dsimp only
      rw [tiltStep_def, parisiTiltExpect_def, hstep_eq,
        mul_inv_cancel_left₀ (parisiTiltZ_pos hf _).ne']
    rw [tiltStep_def, tiltStep_def, parisiTiltExpect_def, parisiTiltExpect_def, hZ_eq, hnum2]

lemma abs_deriv_le_of_sup_and_deriv2_step {g : ℝ → ℝ}
    (hg_diff : Differentiable ℝ g) (hg1_diff : Differentiable ℝ (deriv g))
    {E K δ : ℝ} (hδ : 0 < δ) (hg_bd : ∀ y, |g y| ≤ E) (hg2_bd : ∀ y, |deriv (deriv g) y| ≤ K)
    (x : ℝ) :
    |deriv g x| ≤ 2 * E / δ + K * δ := by
  have hlt : x < x + δ := by linarith
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
    hg_diff.continuous.continuousOn (fun t _ ↦ (hg_diff t).hasDerivAt)
  have hc_bd : |deriv g c| ≤ 2 * E / δ := by
    rw [hc_eq, add_sub_cancel_left x δ, abs_div, abs_of_pos hδ]
    refine div_le_div_of_nonneg_right ?_ hδ.le
    calc |g (x + δ) - g x| ≤ |g (x + δ)| + |g x| := abs_sub _ _
      _ ≤ E + E := add_le_add (hg_bd _) (hg_bd _)
      _ = 2 * E := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := deriv g) (f' := deriv (deriv g)) (C := K)
    (fun y _ ↦ (hg1_diff y).hasDerivAt.hasDerivWithinAt)
    (fun y _ ↦ by simpa [Real.norm_eq_abs] using hg2_bd y) convex_univ
    (mem_univ c) (mem_univ x)
  simp only [Real.norm_eq_abs] at hmv
  have hxc : |x - c| ≤ δ := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc_mem.1.le)]
    linarith [hc_mem.2]
  have hdiff_bd : |deriv g x - deriv g c| ≤ K * δ := by
    have hK : 0 ≤ K := (abs_nonneg _).trans (hg2_bd 0)
    exact hmv.trans (mul_le_mul_of_nonneg_left hxc hK)
  calc |deriv g x| = |(deriv g x - deriv g c) + deriv g c| := by ring_nf
    _ ≤ |deriv g x - deriv g c| + |deriv g c| := abs_add_le _ _
    _ ≤ K * δ + 2 * E / δ := add_le_add hdiff_bd hc_bd
    _ = 2 * E / δ + K * δ := by ring

lemma abs_deriv_le_of_sup_and_deriv2 {g : ℝ → ℝ}
    (hg_diff : Differentiable ℝ g) (hg1_diff : Differentiable ℝ (deriv g))
    {E K : ℝ} (hE : 0 ≤ E) (hK : 0 < K) (hg_bd : ∀ y, |g y| ≤ E)
    (hg2_bd : ∀ y, |deriv (deriv g) y| ≤ K) (x : ℝ) :
    |deriv g x| ≤ 2 * Real.sqrt (2 * E * K) := by
  rcases hE.eq_or_lt with rfl | hE_pos
  · have hg0 : ∀ y, g y = 0 := fun y ↦ abs_nonpos_iff.mp (hg_bd y)
    have hd0 : deriv g x = 0 := by simp [funext hg0]
    rw [hd0, abs_zero]; positivity
  · let δ := Real.sqrt (2 * E / K)
    have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hstep := abs_deriv_le_of_sup_and_deriv2_step hg_diff hg1_diff hδ hg_bd hg2_bd x
    have heq1 : 2 * E / δ = Real.sqrt (2 * E * K) := by
      have hpos : 0 < 2 * E * K := by positivity
      rw [div_eq_iff hδ.ne']
      calc 2 * E = Real.sqrt ((2 * E) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = Real.sqrt (2 * E * K * (2 * E / K)) := by congr 1; field_simp [hK.ne']
        _ = Real.sqrt (2 * E * K) * δ := by
            dsimp only [δ]; rw [Real.sqrt_mul (by positivity)]
    have heq2 : K * δ = Real.sqrt (2 * E * K) := by
      calc K * δ = Real.sqrt (K ^ 2) * Real.sqrt (2 * E / K) := by
            rw [Real.sqrt_sq hK.le]
        _ = Real.sqrt (K ^ 2 * (2 * E / K)) := by rw [← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt (2 * E * K) := by congr 1; field_simp [hK.ne']
    linarith [heq1, heq2, hstep]

end ParisiTiltOperator

section ParisiUpdateRegularity

/-- Uniform `HasParisiBounds` constant for `parisiInit (Function.update β p (Real.sqrt t)) ζ`
across `t ∈ Set.Icc 0 T`. -/
noncomputable def parisiUpdateBound (β : ℕ → ℝ) (p : ℕ) (T : ℝ) : ℝ :=
  3 * Real.exp (3 * parisiCovBound (pSpinCovDeriv β 1 + p * T) *
    (pSpinCovDeriv β 1 + p * T)) - 1

lemma parisiUpdateBound_def (β : ℕ → ℝ) (p : ℕ) (T : ℝ) :
    parisiUpdateBound β p T =
      3 * Real.exp (3 * parisiCovBound (pSpinCovDeriv β 1 + p * T) *
        (pSpinCovDeriv β 1 + p * T)) - 1 := rfl

lemma parisiUpdateBound_nonneg {β : ℕ → ℝ} (p : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ parisiUpdateBound β p T := by
  have hV : 0 ≤ pSpinCovDeriv β 1 + p * T :=
    add_nonneg (pSpinCovDeriv_nonneg zero_le_one) (mul_nonneg (Nat.cast_nonneg p) hT)
  have hcb := parisiCovBound_nonneg (pSpinCovDeriv β 1 + p * T)
  have hexp : 1 ≤ Real.exp (3 * parisiCovBound (pSpinCovDeriv β 1 + p * T) *
      (pSpinCovDeriv β 1 + p * T)) := Real.one_le_exp (by positivity)
  rw [parisiUpdateBound_def]; linarith

lemma pSpinCovDeriv_update_sqrt_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    pSpinCovDeriv (Function.update β p (Real.sqrt t)) 1 ≤ pSpinCovDeriv β 1 + p * T := by
  rw [pSpinCovDeriv_update hβ hp (Real.sqrt t) (by norm_num), Real.sq_sqrt ht0, one_pow, mul_one]
  nlinarith [sq_nonneg (β p)]

lemma pSpinCovSecondDeriv_update_sqrt_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    pSpinCovSecondDeriv (Function.update β p (Real.sqrt t)) 1 ≤
      pSpinCovSecondDeriv β 1 + p * (p - 1 : ℕ) * T := by
  rw [pSpinCovSecondDeriv_update hβ hp (Real.sqrt t) (by norm_num), Real.sq_sqrt ht0,
    one_pow, mul_one]
  have hnn : 0 ≤ (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by positivity
  nlinarith [sq_nonneg (β p)]

lemma hasParisiBounds_parisiDyadicBackward_update {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (ζ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n)
    {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    HasParisiBounds (parisiUpdateBound β p T)
      (parisiDyadicBackward (Function.update β p (Real.sqrt t)) ζ n m) := by
  let βt := Function.update β p (Real.sqrt t)
  have hadm := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t)
  have hbase := hasParisiBounds_parisiDyadicBackward hadm ζ n m hm
  let V := pSpinCovDeriv βt 1
  let VT := pSpinCovDeriv β 1 + p * T
  have hV_nn : 0 ≤ V := pSpinCovDeriv_nonneg zero_le_one
  have hV_le : V ≤ VT := pSpinCovDeriv_update_sqrt_le hβ hp ht0 htT
  have hdiff_le : V - pSpinCovDeriv βt (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ VT := by
    have hq0 : 0 ≤ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) := by positivity
    linarith [pSpinCovDeriv_nonneg hq0 (β := βt)]
  have hmom_mono : ∀ k, parisiMomConst V k ≤ parisiMomConst VT k := fun k ↦ by
    rw [parisiMomConst_def, parisiMomConst_def]
    have hsq : Real.sqrt V ≤ Real.sqrt VT := Real.sqrt_le_sqrt hV_le
    refine mul_le_mul (Real.exp_le_exp.mpr hsq) (integral_mono
      (((integrable_exp_mul_abs_gaussianReal (Real.sqrt V)).add
        (integrable_exp_mul_abs_mul_pow_gaussianReal (Real.sqrt V) k)).congr
        (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply]; ring))
      (((integrable_exp_mul_abs_gaussianReal (Real.sqrt VT)).add
        (integrable_exp_mul_abs_mul_pow_gaussianReal (Real.sqrt VT) k)).congr
        (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply]; ring))
      fun z ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg z]))
        (by positivity))
      (integral_nonneg fun z ↦ by positivity) (Real.exp_pos _).le
  have hcb_mono : parisiCovBound V ≤ parisiCovBound VT := by
    rw [parisiCovBound_def, parisiCovBound_def]
    have h0 := hmom_mono 0; have h2 := hmom_mono 2
    have h0nn := parisiMomConst_nonneg V 0; have h2nn := parisiMomConst_nonneg VT 2
    nlinarith
  have hM_le : 3 * Real.exp (3 * parisiCovBound V *
        (V - pSpinCovDeriv βt (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))) - 1 ≤
      parisiUpdateBound β p T := by
    rw [parisiUpdateBound_def]
    have hdiff_nn : 0 ≤ V - pSpinCovDeriv βt (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
      refine sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hadm ⟨by positivity, ?_⟩
        ⟨zero_le_one, le_rfl⟩ ?_)
      · rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le (2 ^ n) m
      · rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le (2 ^ n) m
    have h1 : 3 * parisiCovBound V *
          (V - pSpinCovDeriv βt (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n)) ≤
        3 * parisiCovBound VT * VT := by
      have hcbnn := parisiCovBound_nonneg V
      nlinarith
    gcongr
  exact ⟨hbase.contDiff, hbase.abs_deriv_le_one, hbase.deriv2_nonneg, hbase.deriv2_le_one_sub_sq,
    fun x ↦ (hbase.abs_deriv3_le x).trans hM_le⟩

lemma abs_parisiDyadicBackward_update_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (ζ : ParisiMeasure) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (n m : ℕ) (hm : m ≤ 2 ^ n) (x : ℝ) :
    |parisiDyadicBackward (Function.update β p (Real.sqrt t₁)) ζ n m x -
        parisiDyadicBackward (Function.update β p (Real.sqrt t₂)) ζ n m x| ≤
      (1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂| *
        (1 - (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) := by
  let β₁ := Function.update β p (Real.sqrt t₁)
  let β₂ := Function.update β p (Real.sqrt t₂)
  have h1 := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₁)
  have h2 := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₂)
  induction m generalizing x with
  | zero =>
    have hq1 : (((2 ^ n - 0 : ℕ) : ℝ) / (2 : ℝ) ^ n) = 1 := by simp
    simp only [parisiDyadicBackward_zero, sub_self, abs_zero, hq1, one_pow, mul_zero, le_refl]
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    have ih' := fun y ↦ ih hlt.le y
    set r : ℕ := 2 ^ n - 1 - m
    have hrSucc : r + 1 = 2 ^ n - m := by omega
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let v₁ : ℝ := pSpinCovDeriv β₁ qNext - pSpinCovDeriv β₁ qR
    let v₂ : ℝ := pSpinCovDeriv β₂ qNext - pSpinCovDeriv β₂ qR
    have hqR0 : 0 ≤ qR := by positivity
    have hqLe : qR ≤ qNext := by dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
    have hqNext1 : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hqRabs : |qR| ≤ 1 := abs_le.mpr ⟨by linarith, hqLe.trans hqNext1⟩
    have hqNextabs : |qNext| ≤ 1 := abs_le.mpr ⟨by linarith [hqR0.trans hqLe], hqNext1⟩
    have hv₁0 : 0 ≤ v₁ := sub_nonneg.mpr (monotoneOn_pSpinCovDeriv h1
      ⟨hqR0, hqLe.trans hqNext1⟩ ⟨hqR0.trans hqLe, hqNext1⟩ hqLe)
    have hv₂0 : 0 ≤ v₂ := sub_nonneg.mpr (monotoneOn_pSpinCovDeriv h2
      ⟨hqR0, hqLe.trans hqNext1⟩ ⟨hqR0.trans hqLe, hqNext1⟩ hqLe)
    have heq_back₁ : parisiDyadicBackward β₁ ζ n (m + 1) =
        parisiStepOp (parisiCDF ζ qR) v₁ (parisiDyadicBackward β₁ ζ n m) := by
      change (if m < 2 ^ n then _ else _) = _; split_ifs; rfl
    have heq_back₂ : parisiDyadicBackward β₂ ζ n (m + 1) =
        parisiStepOp (parisiCDF ζ qR) v₂ (parisiDyadicBackward β₂ ζ n m) := by
      change (if m < 2 ^ n then _ else _) = _; split_ifs; rfl
    rw [heq_back₁, heq_back₂]
    have hvar : |parisiStepOp (parisiCDF ζ qR) v₁ (parisiDyadicBackward β₁ ζ n m) x -
          parisiStepOp (parisiCDF ζ qR) v₂ (parisiDyadicBackward β₁ ζ n m) x| ≤
        (1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂| * (qNext ^ (p - 1) - qR ^ (p - 1)) := by
      have hbd := hasParisiBounds_parisiDyadicBackward h1 ζ n m hlt.le
      have hlip := abs_parisiStepOp_var_sub_le (parisiCDF_nonnegGen ζ qR) (parisiCDF_le_oneGen ζ qR)
        hv₁0 hv₂0 hbd x
      have hv_diff : |v₁ - v₂| =
          (p : ℝ) * |t₁ - t₂| * (qNext ^ (p - 1) - qR ^ (p - 1)) := by
        have hv_eq : v₁ - v₂ = (p : ℝ) * (t₁ - t₂) * (qNext ^ (p - 1) - qR ^ (p - 1)) := by
          dsimp only [v₁, v₂]
          rw [pSpinCovDeriv_update hβ hp (Real.sqrt t₁) hqNextabs,
            pSpinCovDeriv_update hβ hp (Real.sqrt t₁) hqRabs,
            pSpinCovDeriv_update hβ hp (Real.sqrt t₂) hqNextabs,
            pSpinCovDeriv_update hβ hp (Real.sqrt t₂) hqRabs,
            Real.sq_sqrt ht₁, Real.sq_sqrt ht₂]
          ring
        have hpow_nn : 0 ≤ qNext ^ (p - 1) - qR ^ (p - 1) :=
          sub_nonneg.mpr (pow_le_pow_left₀ hqR0 hqLe _)
        rw [hv_eq, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg p), abs_of_nonneg hpow_nn]
      linarith [hlip, hv_diff]
    have hf_step : |parisiStepOp (parisiCDF ζ qR) v₂ (parisiDyadicBackward β₁ ζ n m) x -
          parisiStepOp (parisiCDF ζ qR) v₂ (parisiDyadicBackward β₂ ζ n m) x| ≤
        (1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂| * (1 - qNext ^ (p - 1)) := by
      refine abs_parisiStepOp_sub_leGen (parisiCDF_nonnegGen ζ qR)
        (parisiDyadicBackward_lipschitz_one β₁ ζ n m)
        (parisiDyadicBackward_lipschitz_one β₂ ζ n m) (fun y ↦ ?_) x
      have hqNext_eq : (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) = qNext := by
        dsimp only [qNext]; rw [hrSucc]
      exact (ih' y).trans_eq (by rw [hqNext_eq])
    have hqR_eq : (((2 ^ n - (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) = qR := by
      dsimp only [qR]; rw [show 2 ^ n - (m + 1) = r by omega]
    rw [hqR_eq]
    calc |parisiStepOp (parisiCDF ζ qR) v₁ (parisiDyadicBackward β₁ ζ n m) x -
            parisiStepOp (parisiCDF ζ qR) v₂ (parisiDyadicBackward β₂ ζ n m) x|
        ≤ |parisiStepOp (parisiCDF ζ qR) v₁ (parisiDyadicBackward β₁ ζ n m) x -
              parisiStepOp (parisiCDF ζ qR) v₂ (parisiDyadicBackward β₁ ζ n m) x| +
            |parisiStepOp (parisiCDF ζ qR) v₂ (parisiDyadicBackward β₁ ζ n m) x -
              parisiStepOp (parisiCDF ζ qR) v₂ (parisiDyadicBackward β₂ ζ n m) x| :=
          abs_sub_le _ _ _
      _ ≤ (1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂| * (qNext ^ (p - 1) - qR ^ (p - 1)) +
            (1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂| * (1 - qNext ^ (p - 1)) := add_le_add hvar hf_step
      _ = (1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂| * (1 - qR ^ (p - 1)) := by ring

lemma abs_parisiInit_update_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (ζ : ParisiMeasure) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (x : ℝ) :
    |parisiInit (Function.update β p (Real.sqrt t₁)) ζ x -
        parisiInit (Function.update β p (Real.sqrt t₂)) ζ x| ≤
      (1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂| := by
  let β₁ := Function.update β p (Real.sqrt t₁)
  let β₂ := Function.update β p (Real.sqrt t₂)
  have h1 := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₁)
  have h2 := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₂)
  have hbound (n : ℕ) :
      |parisiDyadicInit β₁ ζ n x - parisiDyadicInit β₂ ζ n x| ≤
        (1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂| := by
    have h := abs_parisiDyadicBackward_update_sub_le hβ hp ζ ht₁ ht₂ n (2 ^ n) le_rfl x
    have h0 : (((2 ^ n - 2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) = 0 := by
      simp [zero_div, zero_pow (by omega : p - 1 ≠ 0)]
    rw [h0, sub_zero, mul_one] at h
    exact h
  exact le_of_tendsto ((tendsto_parisiDyadicInitGen h1 ζ x).sub
    (tendsto_parisiDyadicInitGen h2 ζ x)).abs (Eventually.of_forall hbound)

lemma abs_parisiFunctional_update_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (h : ℝ) (ζ : ParisiMeasure) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |parisiFunctional (Function.update β p (Real.sqrt t₁)) h ζ -
        parisiFunctional (Function.update β p (Real.sqrt t₂)) h ζ| ≤
      (p : ℝ) * |t₁ - t₂| := by
  let β₁ := Function.update β p (Real.sqrt t₁)
  let β₂ := Function.update β p (Real.sqrt t₂)
  have h1 := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₁)
  have h2 := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₂)
  rw [parisiFunctional_def, parisiFunctional_def, integral_Icc_mul_parisiCDF_eq h1 ζ,
    integral_Icc_mul_parisiCDF_eq h2 ζ]
  have hinit := abs_parisiInit_update_sub_le hβ hp ζ ht₁ ht₂ h
  let μ := (ζ : Measure (Set.Icc (0 : ℝ) 1))
  have hpt : ∀ q : Set.Icc (0 : ℝ) 1,
      |(pSpinCovTheta β₁ 1 - pSpinCovTheta β₁ (q : ℝ)) -
          (pSpinCovTheta β₂ 1 - pSpinCovTheta β₂ (q : ℝ))| ≤ (p : ℝ) * |t₁ - t₂| := fun q ↦ by
    have hq1 : |(q : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [q.2.1], q.2.2⟩
    rw [pSpinCovTheta_update hβ hp (Real.sqrt t₁) (by norm_num),
      pSpinCovTheta_update hβ hp (Real.sqrt t₂) (by norm_num),
      pSpinCovTheta_update hβ hp (Real.sqrt t₁) hq1,
      pSpinCovTheta_update hβ hp (Real.sqrt t₂) hq1,
      Real.sq_sqrt ht₁, Real.sq_sqrt ht₂]
    simp only [one_pow, mul_one]
    have hcast : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
    have hqpow : |1 - (q : ℝ) ^ p| ≤ 1 := by
      have h0 : 0 ≤ (q : ℝ) ^ p := pow_nonneg q.2.1 p
      have hle : (q : ℝ) ^ p ≤ 1 := pow_le_one₀ q.2.1 q.2.2
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
    calc |((pSpinCovTheta β 1 + ((p - 1 : ℕ) : ℝ) * (t₁ - (β p) ^ 2)) -
            (pSpinCovTheta β (q : ℝ) + ((p - 1 : ℕ) : ℝ) * (t₁ - (β p) ^ 2) * (q : ℝ) ^ p)) -
          ((pSpinCovTheta β 1 + ((p - 1 : ℕ) : ℝ) * (t₂ - (β p) ^ 2)) -
            (pSpinCovTheta β (q : ℝ) + ((p - 1 : ℕ) : ℝ) * (t₂ - (β p) ^ 2) * (q : ℝ) ^ p))|
        = |((p - 1 : ℕ) : ℝ) * (t₁ - t₂) * (1 - (q : ℝ) ^ p)| := by ring_nf
      _ = ((p - 1 : ℕ) : ℝ) * |t₁ - t₂| * |1 - (q : ℝ) ^ p| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ (p : ℝ) * |t₁ - t₂| * 1 := mul_le_mul (by gcongr) hqpow (abs_nonneg _) (by positivity)
      _ = (p : ℝ) * |t₁ - t₂| := mul_one _
  have hI1 : Integrable
      (fun q : Set.Icc (0 : ℝ) 1 ↦ pSpinCovTheta β₁ 1 - pSpinCovTheta β₁ (q : ℝ)) μ :=
    ((continuous_const.sub (continuousOn_iff_continuous_domRestrict.mp
      (((continuousOn_id.mul (continuousOn_pSpinCovDeriv h1)).sub
        (continuousOn_pSpinCovSeries h1)).mono
          (Set.Icc_subset_Icc (by norm_num) le_rfl)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hI2 : Integrable
      (fun q : Set.Icc (0 : ℝ) 1 ↦ pSpinCovTheta β₂ 1 - pSpinCovTheta β₂ (q : ℝ)) μ :=
    ((continuous_const.sub (continuousOn_iff_continuous_domRestrict.mp
      (((continuousOn_id.mul (continuousOn_pSpinCovDeriv h2)).sub
        (continuousOn_pSpinCovSeries h2)).mono
          (Set.Icc_subset_Icc (by norm_num) le_rfl)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hint_sub : |∫ q, (pSpinCovTheta β₁ 1 - pSpinCovTheta β₁ (q : ℝ)) ∂μ -
        ∫ q, (pSpinCovTheta β₂ 1 - pSpinCovTheta β₂ (q : ℝ)) ∂μ| ≤ (p : ℝ) * |t₁ - t₂| := by
    rw [← integral_sub hI1 hI2]
    calc |∫ q, ((pSpinCovTheta β₁ 1 - pSpinCovTheta β₁ (q : ℝ)) -
            (pSpinCovTheta β₂ 1 - pSpinCovTheta β₂ (q : ℝ))) ∂μ|
        ≤ ∫ q, |(pSpinCovTheta β₁ 1 - pSpinCovTheta β₁ (q : ℝ)) -
            (pSpinCovTheta β₂ 1 - pSpinCovTheta β₂ (q : ℝ))| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Set.Icc (0 : ℝ) 1, (p : ℝ) * |t₁ - t₂| ∂μ :=
          integral_mono (hI1.sub hI2).abs (integrable_const _) hpt
      _ = (p : ℝ) * |t₁ - t₂| := by simp [μ]
  let A₁ := parisiInit β₁ ζ h -
    (1 / 2 : ℝ) * ∫ q, (pSpinCovTheta β₁ 1 - pSpinCovTheta β₁ (q : ℝ)) ∂μ
  let A₂ := parisiInit β₂ ζ h -
    (1 / 2 : ℝ) * ∫ q, (pSpinCovTheta β₂ 1 - pSpinCovTheta β₂ (q : ℝ)) ∂μ
  change |A₁ - A₂| ≤ (p : ℝ) * |t₁ - t₂|
  calc |A₁ - A₂|
      ≤ |parisiInit β₁ ζ h - parisiInit β₂ ζ h| +
          |(1 / 2 : ℝ) * (∫ q, (pSpinCovTheta β₁ 1 - pSpinCovTheta β₁ (q : ℝ)) ∂μ -
            ∫ q, (pSpinCovTheta β₂ 1 - pSpinCovTheta β₂ (q : ℝ)) ∂μ)| := by
        rw [show A₁ - A₂ = (parisiInit β₁ ζ h - parisiInit β₂ ζ h) +
            -((1 / 2 : ℝ) * (∫ q, (pSpinCovTheta β₁ 1 - pSpinCovTheta β₁ (q : ℝ)) ∂μ -
              ∫ q, (pSpinCovTheta β₂ 1 - pSpinCovTheta β₂ (q : ℝ)) ∂μ)) by
          dsimp only [A₁, A₂]; ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    _ ≤ (1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂| + (1 / 2 : ℝ) * ((p : ℝ) * |t₁ - t₂|) := by
        refine add_le_add hinit ?_
        rw [abs_mul, abs_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left hint_sub (by norm_num)
    _ = (p : ℝ) * |t₁ - t₂| := by ring

theorem exists_parisiMinimizer {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) :
    ∃ ζ : ParisiMeasure, parisiFunctional β h ζ = parisiVariationalInf β h := by
  obtain ⟨ζ, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨parisiDiracZero, mem_univ _⟩
    (continuous_parisiFunctionalGen hβ h).continuousOn
  have hbdd : BddBelow (Set.range (parisiFunctional β h)) := by
    rw [← Set.image_univ]
    exact isCompact_univ.bddBelow_image (continuous_parisiFunctionalGen hβ h).continuousOn
  refine ⟨ζ, le_antisymm ?_ ?_⟩
  · rw [parisiVariationalInf_def]
    exact le_csInf (Set.range_nonempty _)
      (fun y hy ↦ by rcases hy with ⟨η, rfl⟩; exact hmin (mem_univ η))
  · rw [parisiVariationalInf_def]
    exact csInf_le hbdd ⟨ζ, rfl⟩

lemma abs_parisiVariationalInf_update_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (h : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |parisiVariationalInf (Function.update β p (Real.sqrt t₁)) h -
        parisiVariationalInf (Function.update β p (Real.sqrt t₂)) h| ≤
      (p : ℝ) * |t₁ - t₂| := by
  let β₁ := Function.update β p (Real.sqrt t₁)
  let β₂ := Function.update β p (Real.sqrt t₂)
  have h1 := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₁)
  have h2 := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₂)
  obtain ⟨ζ₁, hζ₁⟩ := exists_parisiMinimizer h1 h
  obtain ⟨ζ₂, hζ₂⟩ := exists_parisiMinimizer h2 h
  have hle (ζ : ParisiMeasure) (a : ℕ → ℝ) (ha : IsAdmissiblePSpinWeights a) :
      parisiVariationalInf a h ≤ parisiFunctional a h ζ := by
    have hbdd : BddBelow (Set.range (parisiFunctional a h)) := by
      rw [← Set.image_univ]
      exact isCompact_univ.bddBelow_image (continuous_parisiFunctionalGen ha h).continuousOn
    rw [parisiVariationalInf_def]
    exact csInf_le hbdd ⟨ζ, rfl⟩
  have hup : parisiVariationalInf β₁ h - parisiVariationalInf β₂ h ≤ (p : ℝ) * |t₁ - t₂| := by
    have h12 := hle ζ₂ β₁ h1
    have hdiff : |parisiFunctional β₁ h ζ₂ - parisiVariationalInf β₂ h| ≤ (p : ℝ) * |t₁ - t₂| :=
      hζ₂ ▸ abs_parisiFunctional_update_sub_le hβ hp h ζ₂ ht₁ ht₂
    linarith [(abs_le.mp hdiff).2]
  have hlo : -(parisiVariationalInf β₁ h - parisiVariationalInf β₂ h) ≤
      (p : ℝ) * |t₁ - t₂| := by
    have h21 := hle ζ₁ β₂ h2
    have hdiff : |parisiFunctional β₂ h ζ₁ - parisiVariationalInf β₁ h| ≤ (p : ℝ) * |t₂ - t₁| :=
      hζ₁ ▸ abs_parisiFunctional_update_sub_le hβ hp h ζ₁ ht₂ ht₁
    rw [abs_sub_comm t₂ t₁] at hdiff
    linarith [(abs_le.mp hdiff).2]
  exact abs_le.mpr ⟨by linarith, hup⟩

end ParisiUpdateRegularity

end ProbabilityTheory
