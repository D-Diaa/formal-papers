/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BulkCorrelation
public import PaperLib.Probability.RandomMatrixUniversality.BulkFourierMollifier
public import PaperLib.Probability.RandomMatrixUniversality.BulkPoissonLimit
public import PaperLib.Probability.RandomMatrixUniversality.GaussianResolvent
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Asymptotic GOE vs. GUE Bulk Correlation Separation (under standard Lean axioms)

standard Lean axioms Gaussian divergence variance lower bound, orthonormal symmetric GOE basis
contractions,
GOE resolvent calculus, and bulk-rescaled slope and Hessian kernels supporting the asymptotic
GOE vs. GUE bulk correlation separation theorem.

## Source correspondence

Under standard Lean axioms, hypothesis-sharpness separation infrastructure for the `β = 2` bulk
universality statement
in `PaperLib.Probability.RandomMatrixUniversality.BulkGapUniversality`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Complex Matrix
open scoped BigOperators NNReal ENNReal

namespace ProbabilityTheory

/-! ### Section 1: Finite-dimensional Gaussian divergence variance lower bound -/

section GaussianDivergence

private lemma hasDerivAt_update_real {ι : Type*} [Finite ι] [DecidableEq ι]
    (x : ι → ℝ) (a : ι) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Function.update x a t) (Pi.single a (1 : ℝ)) s := by
  have : Fintype ι := Fintype.ofFinite ι
  have hL : HasDerivAt (fun t : ℝ ↦ (t - x a) • (Pi.single a (1 : ℝ) : ι → ℝ) + x)
      (Pi.single a (1 : ℝ)) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - x a) 1 s := (hasDerivAt_id s).sub_const (x a)
    simpa [one_smul] using (h1.smul_const (Pi.single a (1 : ℝ) : ι → ℝ)).add_const x
  refine hL.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  ext j
  by_cases hj : j = a
  · subst hj; simp [Function.update_self, Pi.single_eq_same]
  · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]

private lemma differentiable_update_comp {ι : Type*} [Finite ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} (hg : Differentiable ℝ g) (x : ι → ℝ) (a : ι) :
    Differentiable ℝ (fun s : ℝ ↦ g (Function.update x a s)) := by
  have : Fintype ι := Fintype.ofFinite ι
  intro s
  exact (hg (Function.update x a s)).comp s (hasDerivAt_update_real x a s).differentiableAt

private lemma coord_memLp_two {ι : Type*} [Fintype ι] (a : ι) :
    MemLp (fun x : ι → ℝ ↦ x a) 2 (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a)

private lemma integrable_of_bdd_cont {ι : Type*} [Fintype ι]
    {g : (ι → ℝ) → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable g (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (integrable_const C).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private lemma integrable_mul_of_bdd {ι : Type*} [Fintype ι]
    {u v : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hu : AEStronglyMeasurable u (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hv : AEStronglyMeasurable v (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hb₁ : ∀ x, |u x| ≤ C₁) (hb₂ : ∀ x, |v x| ≤ C₂) :
    Integrable (fun x ↦ u x * v x) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (integrable_const (C₁ * C₂)).mono' (hu.mul hv) (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hb₁ x) (hb₂ x) (abs_nonneg _) hC₁)

private lemma integrable_coord_mul_of_bdd {ι : Type*} [Fintype ι]
    (a : ι) {u v : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hu : Continuous u) (hv : Continuous v)
    (hb₁ : ∀ x, |u x| ≤ C₁) (hb₂ : ∀ x, |v x| ≤ C₂) :
    Integrable (fun x ↦ x a * (u x * v x)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have habs := ((coord_memLp_two a).integrable one_le_two).norm
  refine (habs.const_mul (max (C₁ * C₂) 0)).mono'
    ((continuous_apply a).mul (hu.mul hv)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm (max _ 0)]
  have hprod : |u x * v x| ≤ max (C₁ * C₂) 0 :=
    ((abs_mul _ _).le.trans
      (mul_le_mul (hb₁ x) (hb₂ x) (abs_nonneg _) hC₁)).trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)

private lemma integrable_coord_mul_coord_of_bdd {ι : Type*} [Fintype ι]
    (a b : ι) {u v : (ι → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu : Continuous u) (hv : Continuous v)
    (hb₁ : ∀ x, |u x| ≤ C) (hb₂ : ∀ x, |v x| ≤ C) :
    Integrable (fun x ↦ x a * x b * (u x * v x))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hprod : Integrable (fun x : ι → ℝ ↦ |x a| * |x b|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
    have hsq : ∀ c : ι, Integrable (fun x : ι → ℝ ↦ (x c) ^ 2)
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := fun c ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using (coord_memLp_two c).integrable_sq
    refine ((hsq a).add (hsq b)).mono'
      ((continuous_apply a).abs.mul (continuous_apply b).abs).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    change ‖|x a| * |x b|‖ ≤ (x a) ^ 2 + (x b) ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    nlinarith [sq_nonneg (|x a| - |x b|), sq_abs (x a), sq_abs (x b)]
  refine (hprod.const_mul (C * C)).mono'
    (((continuous_apply a).mul (continuous_apply b)).mul (hu.mul hv)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, mul_comm (C * C)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hb₁ x) (hb₂ x) (abs_nonneg _) hC)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

private lemma aestronglyMeasurable_partial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} (hg : Differentiable ℝ g) (a : ι) :
    AEStronglyMeasurable (fun x : ι → ℝ ↦ deriv (fun s ↦ g (Function.update x a s)) (x a))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hlim : ∀ x : ι → ℝ,
      Tendsto (fun n : ℕ ↦
          ((n : ℝ) + 1) * (g (Function.update x a (x a + ((n : ℝ) + 1)⁻¹)) - g x))
        atTop (𝓝 (deriv (fun s ↦ g (Function.update x a s)) (x a))) := fun x ↦ by
    have hd := (differentiable_update_comp hg x a (x a)).hasDerivAt
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (Eventually.of_forall fun n ↦ inv_pos.mpr (by positivity))
    exact (hd.tendsto_slope_zero_right.comp hinv).congr fun n ↦ by
      simp [smul_eq_mul, Function.update_eq_self]
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) (ae_of_all _ hlim)
  have hupd : Continuous (fun x : ι → ℝ ↦
      Function.update x a (x a + ((n : ℝ) + 1)⁻¹)) := by
    rw [continuous_pi_iff]; intro j
    by_cases hj : j = a
    · subst hj
      have hc : Continuous (fun x : ι → ℝ ↦ x j + ((n : ℝ) + 1)⁻¹) :=
        (continuous_apply j).add continuous_const
      simpa [Function.update_self] using hc
    · simpa [Function.update_of_ne hj] using continuous_apply j
  exact (continuous_const.mul ((hg.continuous.comp hupd).sub hg.continuous)).aestronglyMeasurable

private lemma integral_coord_mul_eq_integral_deriv_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι) {g : (ι → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (hxg : Integrable (fun x ↦ x a * g x) (Measure.pi fun _ : ι ↦ gaussianReal 0 1))
    (hdg : Integrable (fun x ↦ deriv (fun s ↦ g (Function.update x a s)) (x a))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1)) :
    ∫ x, x a * g x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, deriv (fun s ↦ g (Function.update x a s)) (x a)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hmul : (fun x : ι → ℝ ↦ (x a : ℂ) * (g x : ℂ)) =
      fun x ↦ ((x a * g x : ℝ) : ℂ) := by ext x; push_cast; rfl
  have hder : (fun x : ι → ℝ ↦ deriv (fun s ↦ (g (Function.update x a s) : ℂ)) (x a)) =
      fun x ↦ ((deriv (fun s ↦ g (Function.update x a s)) (x a) : ℝ) : ℂ) :=
    funext fun x ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x a)
      (differentiable_update_comp hg x a (x a)).hasDerivAt).deriv
  have hre := congrArg Complex.re <|
    integral_coord_mul_eq_integral_deriv_gaussianPi (ι := ι) (f := fun x ↦ (g x : ℂ)) a
      (Complex.ofRealCLM.differentiable.comp hg)
      (by rw [hmul]; exact Complex.ofRealCLM.integrable_comp hxg)
      (by rw [hder]; exact Complex.ofRealCLM.integrable_comp hdg)
  rw [hmul, hder] at hre
  have h1 := (Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hxg)).symm
  have h2 := (Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hdg)).symm
  simp only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re] at h1 h2
  linarith

private lemma integrable_finset_sum_real {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun x ↦ ∑ b ∈ s, f b x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hbs ih =>
    simp_rw [Finset.sum_insert hbs]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma integral_finset_sum_real {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ b ∈ s, Integrable (f b) μ) :
    ∫ x, ∑ b ∈ s, f b x ∂μ = ∑ b ∈ s, ∫ x, f b x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hbs ih =>
    simp_rw [Finset.sum_insert hbs]
    rw [integral_add (hf b (Finset.mem_insert_self b s))
      (integrable_finset_sum_real s fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)),
      ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)]

private lemma memLp_finset_sum_real {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} {p : ℝ≥0∞} (hf : ∀ b ∈ s, MemLp (f b) p μ) :
    MemLp (fun x ↦ ∑ b ∈ s, f b x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hbs ih =>
    simp_rw [Finset.sum_insert hbs]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma cauchy_schwarz_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g D : α → ℝ} (hg : MemLp g 2 μ) (hD : MemLp D 2 μ) :
    (∫ x, g x * D x ∂μ) ^ 2 ≤ (∫ x, g x ^ 2 ∂μ) * ∫ x, D x ^ 2 ∂μ := by
  have hgD : Integrable (fun x ↦ g x * D x) μ := hg.integrable_mul hD
  have hg2 : Integrable (fun x ↦ g x ^ 2) μ := hg.integrable_sq
  have hD2 : Integrable (fun x ↦ D x ^ 2) μ := hD.integrable_sq
  have hquad : ∀ t : ℝ, 0 ≤ (∫ x, D x ^ 2 ∂μ) * t ^ 2 +
      2 * (∫ x, g x * D x ∂μ) * t + ∫ x, g x ^ 2 ∂μ := fun t ↦ by
    have h0 : 0 ≤ ∫ x, (g x + t * D x) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have h12 : Integrable (fun x ↦ g x ^ 2 + (2 * t) * (g x * D x)) μ :=
      hg2.add (hgD.const_mul _)
    rw [show (fun x ↦ (g x + t * D x) ^ 2) =
        fun x ↦ (g x ^ 2 + (2 * t) * (g x * D x)) + (t ^ 2) * (D x ^ 2) by ext x; ring,
      integral_add h12 (hD2.const_mul _),
      integral_add hg2 (hgD.const_mul _), integral_const_mul, integral_const_mul] at h0
    linarith
  rcases eq_or_lt_of_le (integral_nonneg fun x ↦ sq_nonneg (D x)) with h0 | hpos
  · have hzero : ∫ x, g x * D x ∂μ = 0 := by
      by_contra hne
      have hlin := hquad ((-(∫ x, g x ^ 2 ∂μ) - 1) / (2 * ∫ x, g x * D x ∂μ))
      rw [← h0, zero_mul, zero_add, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hne)] at hlin
      linarith
    rw [hzero, ← h0]; simp
  · have hval := mul_nonneg hpos.le (hquad (-(∫ x, g x * D x ∂μ) / ∫ x, D x ^ 2 ∂μ))
    have halg : (∫ x, D x ^ 2 ∂μ) *
        ((∫ x, D x ^ 2 ∂μ) * (-(∫ x, g x * D x ∂μ) / ∫ x, D x ^ 2 ∂μ) ^ 2 +
          2 * (∫ x, g x * D x ∂μ) * (-(∫ x, g x * D x ∂μ) / ∫ x, D x ^ 2 ∂μ) +
          ∫ x, g x ^ 2 ∂μ) =
        (∫ x, g x ^ 2 ∂μ) * (∫ x, D x ^ 2 ∂μ) - (∫ x, g x * D x ∂μ) ^ 2 := by
      field_simp [hpos.ne']; ring
    linarith

private lemma deriv_mul_at_update {ι : Type*} [Finite ι] [DecidableEq ι]
    {u v : (ι → ℝ) → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (a : ι) (x : ι → ℝ) :
    deriv (fun s ↦ u (Function.update x a s) * v (Function.update x a s)) (x a) =
      deriv (fun s ↦ u (Function.update x a s)) (x a) * v x +
        u x * deriv (fun s ↦ v (Function.update x a s)) (x a) := by
  have h3 := ((differentiable_update_comp hu x a (x a)).hasDerivAt.mul
    (differentiable_update_comp hv x a (x a)).hasDerivAt).deriv
  simp only [Function.update_eq_self] at h3; exact h3

/-- **Finite-dimensional Gaussian divergence (Cramér--Rao) variance lower bound.**
For standard i.i.d. Gaussians on `ι → ℝ`, a bounded `C¹` observable `f` with bounded partial
derivatives, and a bounded `C²` vector field `V` with bounded first and second partial derivatives
and commuting mixed partials, the variance of `f` satisfies the Cramér--Rao lower bound. -/
theorem gaussian_divergence_variance_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {V : ι → (ι → ℝ) → ℝ} {B : ℝ}
    (hf_diff : Differentiable ℝ f)
    (hV_diff : ∀ a, Differentiable ℝ (V a))
    (hdV_diff : ∀ a b,
      Differentiable ℝ (fun x ↦ deriv (fun s ↦ V a (Function.update x b s)) (x b)))
    (hsymm : ∀ a b x,
      deriv (fun s ↦
        deriv (fun t ↦ V a (Function.update (Function.update x b s) a t))
          (Function.update x b s a)) (x b) =
      deriv (fun t ↦
        deriv (fun s ↦ V a (Function.update (Function.update x a t) b s))
          (Function.update x a t b)) (x a))
    (hf_bdd : ∀ x, |f x| ≤ B)
    (hdf_bdd : ∀ a x, |deriv (fun s ↦ f (Function.update x a s)) (x a)| ≤ B)
    (hV_bdd : ∀ a x, |V a x| ≤ B)
    (hdV_bdd : ∀ a b x, |deriv (fun s ↦ V a (Function.update x b s)) (x b)| ≤ B)
    (hddV_bdd : ∀ a b c x,
      |deriv (fun t ↦
        deriv (fun s ↦ V a (Function.update (Function.update x c t) b s))
          (Function.update x c t b)) (x c)| ≤ B) :
    (∫ x, ∑ a, deriv (fun s ↦ f (Function.update x a s)) (x a) * V a x
      ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1) ^ 2 ≤
    variance f (Measure.pi fun _ : ι ↦ gaussianReal 0 1) *
      ∫ x, (∑ a, V a x ^ 2 +
        ∑ a, ∑ b, deriv (fun s ↦ V a (Function.update x b s)) (x b) *
          deriv (fun s ↦ V b (Function.update x a s)) (x a))
        ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1 with hμ_def
  have hμ_prob : IsProbabilityMeasure μ := by rw [hμ_def]; infer_instance
  let m : ℝ := ∫ x, f x ∂μ
  let g : (ι → ℝ) → ℝ := fun x ↦ f x - m
  let dV : ι → ι → (ι → ℝ) → ℝ :=
    fun a b x ↦ deriv (fun s ↦ V a (Function.update x b s)) (x b)
  let dF : ι → (ι → ℝ) → ℝ :=
    fun a x ↦ deriv (fun s ↦ f (Function.update x a s)) (x a)
  let D : (ι → ℝ) → ℝ := fun x ↦ ∑ a, (x a * V a x - dV a a x)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hf_bdd 0)
  have hg_diff : Differentiable ℝ g := hf_diff.sub (differentiable_const m)
  have hg_bdd : ∀ x, |g x| ≤ B + |m| := fun x ↦ (abs_sub _ _).trans (by linarith [hf_bdd x])
  have hg_memLp : MemLp g 2 μ :=
    (memLp_const (B + |m|)).mono' hg_diff.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bdd x)
  have hD_term_memLp : ∀ a, MemLp (fun x ↦ x a * V a x - dV a a x) 2 μ := fun a ↦ by
    have h1 : MemLp (fun x : ι → ℝ ↦ x a * V a x) 2 μ :=
      ((coord_memLp_two a).norm.const_mul B).mono'
        ((continuous_apply a).mul (hV_diff a).continuous).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          simp only [Real.norm_eq_abs, abs_mul, mul_comm B]
          exact mul_le_mul_of_nonneg_left (hV_bdd a x) (abs_nonneg _))
    exact h1.sub ((memLp_const B).mono' (hdV_diff a a).continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hdV_bdd a a x))
  have hD_memLp : MemLp D 2 μ := memLp_finset_sum_real Finset.univ fun a _ ↦ hD_term_memLp a
  have hdFV_int : ∀ a, Integrable (fun x ↦ dF a x * V a x) μ := fun a ↦
    integrable_mul_of_bdd hB0 (aestronglyMeasurable_partial hf_diff a)
      (hV_diff a).continuous.aestronglyMeasurable (hdf_bdd a) (hV_bdd a)
  have hstep1 : ∫ x, g x * D x ∂μ = ∫ x, ∑ a, dF a x * V a x ∂μ := by
    have hsum1 : (fun x ↦ g x * D x) = fun x ↦ ∑ a, g x * (x a * V a x - dV a a x) := by
      ext x; exact Finset.mul_sum _ _ _
    have hgD_term : ∀ a, Integrable (fun x ↦ g x * (x a * V a x - dV a a x)) μ := fun a ↦
      hg_memLp.integrable_mul (hD_term_memLp a)
    rw [hsum1, integral_finset_sum_real Finset.univ fun a _ ↦ hgD_term a,
      integral_finset_sum_real Finset.univ fun a _ ↦ hdFV_int a]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hprod_deriv : ∀ x,
        deriv (fun s ↦ g (Function.update x a s) * V a (Function.update x a s)) (x a) =
          dF a x * V a x + g x * dV a a x := fun x ↦ by
      rw [deriv_mul_at_update hg_diff (hV_diff a) a x,
        ((differentiable_update_comp hf_diff x a (x a)).hasDerivAt.sub_const m).deriv]
    have hxf : Integrable (fun x ↦ x a * (g x * V a x)) μ :=
      integrable_coord_mul_of_bdd a (by positivity) hg_diff.continuous (hV_diff a).continuous
        hg_bdd (hV_bdd a)
    have hgdV_int : Integrable (fun x ↦ g x * dV a a x) μ :=
      integrable_mul_of_bdd (by positivity) hg_diff.continuous.aestronglyMeasurable
        (hdV_diff a a).continuous.aestronglyMeasurable hg_bdd (hdV_bdd a a)
    have hibp := integral_coord_mul_eq_integral_deriv_real a
      (show Differentiable ℝ fun x ↦ g x * V a x from hg_diff.mul (hV_diff a)) hxf
      (by simp_rw [hprod_deriv]; exact (hdFV_int a).add hgdV_int)
    simp_rw [hprod_deriv] at hibp
    rw [integral_add (hdFV_int a) hgdV_int] at hibp
    rw [show (fun x ↦ g x * (x a * V a x - dV a a x)) =
        fun x ↦ x a * (g x * V a x) - g x * dV a a x by ext x; ring,
      integral_sub hxf hgdV_int, hibp]; ring
  let ddV : ι → ι → ι → (ι → ℝ) → ℝ := fun a b c x ↦
    deriv (fun t ↦
      deriv (fun s ↦ V a (Function.update (Function.update x c t) b s))
        (Function.update x c t b)) (x c)
  have hpair : ∀ a b,
      ∫ x, (x a * V a x - dV a a x) * (x b * V b x - dV b b x) ∂μ =
      (if a = b then ∫ x, V a x ^ 2 ∂μ else 0) +
      ∫ x, dV a b x * dV b a x ∂μ +
      ∫ x, V a x * (ddV b a b x - ddV b b a x) ∂μ := fun a b ↦ by
    let ψ : (ι → ℝ) → ℝ := fun x ↦ x b * V b x - dV b b x
    have hψ_diff : Differentiable ℝ ψ :=
      ((differentiable_apply b).mul (hV_diff b)).sub (hdV_diff b b)
    have hψ_deriv : ∀ x,
        deriv (fun s ↦ ψ (Function.update x a s)) (x a) =
          (if a = b then V b x else 0) + x b * dV b a x - ddV b b a x := fun x ↦ by
      have hcoord : HasDerivAt (fun s ↦ Function.update x a s b)
          (if a = b then 1 else 0) (x a) := by
        by_cases hab : a = b
        · subst hab
          have hid : HasDerivAt (fun s : ℝ ↦ s) 1 (x a) := hasDerivAt_id (x a)
          simpa [Function.update_self] using hid
        · simpa [hab, Function.update_of_ne (Ne.symm hab)] using hasDerivAt_const (x a) (x b)
      have hval := ((hcoord.mul (differentiable_update_comp (hV_diff b) x a (x a)).hasDerivAt).sub
        (differentiable_update_comp (hdV_diff b b) x a (x a)).hasDerivAt).deriv
      change deriv (fun s ↦ ψ (Function.update x a s)) (x a) = _ at hval
      simp only [Function.update_eq_self] at hval; rw [hval]; split_ifs <;> ring
    have hVψ_deriv : ∀ x,
        deriv (fun s ↦ V a (Function.update x a s) * ψ (Function.update x a s)) (x a) =
          dV a a x * ψ x +
            V a x * ((if a = b then V b x else 0) + x b * dV b a x - ddV b b a x) := fun x ↦ by
      rw [deriv_mul_at_update (hV_diff a) hψ_diff a x, hψ_deriv x]
    have h1_int : Integrable (fun x ↦ x a * (V a x * ψ x)) μ := by
      rw [show (fun x ↦ x a * (V a x * ψ x)) =
          fun x ↦ x a * x b * (V a x * V b x) - x a * (V a x * dV b b x) by
        ext x; simp [ψ]; ring]
      exact (integrable_coord_mul_coord_of_bdd a b hB0 (hV_diff a).continuous (hV_diff b).continuous
        (hV_bdd a) (hV_bdd b)).sub (integrable_coord_mul_of_bdd a hB0 (hV_diff a).continuous
        (hdV_diff b b).continuous (hV_bdd a) (hdV_bdd b b))
    have h2_int : Integrable (fun x ↦ dV a a x * ψ x) μ := by
      rw [show (fun x ↦ dV a a x * ψ x) =
          fun x ↦ x b * (dV a a x * V b x) - dV a a x * dV b b x by ext x; simp [ψ]; ring]
      exact (integrable_coord_mul_of_bdd b hB0 (hdV_diff a a).continuous (hV_diff b).continuous
        (hdV_bdd a a) (hV_bdd b)).sub (integrable_mul_of_bdd hB0
        (hdV_diff a a).continuous.aestronglyMeasurable
        (hdV_diff b b).continuous.aestronglyMeasurable (hdV_bdd a a) (hdV_bdd b b))
    have hdiag_int : Integrable (fun x ↦ V a x * (if a = b then V b x else 0)) μ := by
      by_cases hab : a = b
      · subst hab
        simpa using integrable_mul_of_bdd hB0 (hV_diff a).continuous.aestronglyMeasurable
          (hV_diff a).continuous.aestronglyMeasurable (hV_bdd a) (hV_bdd a)
      · simp [hab]
    have hmid_int : Integrable (fun x ↦ x b * (V a x * dV b a x)) μ :=
      integrable_coord_mul_of_bdd b hB0 (hV_diff a).continuous (hdV_diff b a).continuous
        (hV_bdd a) (hdV_bdd b a)
    have hdd1_int : Integrable (fun x ↦ V a x * ddV b b a x) μ :=
      integrable_mul_of_bdd hB0 (hV_diff a).continuous.aestronglyMeasurable
        (aestronglyMeasurable_partial (hdV_diff b b) a) (hV_bdd a) (hddV_bdd b b a)
    have hdd2_int : Integrable (fun x ↦ V a x * ddV b a b x) μ :=
      integrable_mul_of_bdd hB0 (hV_diff a).continuous.aestronglyMeasurable
        (aestronglyMeasurable_partial (hdV_diff b a) b) (hV_bdd a) (hddV_bdd b a b)
    have hcross_int : Integrable (fun x ↦ dV a b x * dV b a x) μ :=
      integrable_mul_of_bdd hB0 (hdV_diff a b).continuous.aestronglyMeasurable
        (hdV_diff b a).continuous.aestronglyMeasurable (hdV_bdd a b) (hdV_bdd b a)
    have hadd_int : Integrable
        (fun x ↦ V a x * (if a = b then V b x else 0) + x b * (V a x * dV b a x)) μ :=
      hdiag_int.add hmid_int
    have hVψ_rhs_int : Integrable
        (fun x ↦ V a x * ((if a = b then V b x else 0) + x b * dV b a x - ddV b b a x)) μ := by
      rw [show (fun x ↦ V a x * ((if a = b then V b x else 0) + x b * dV b a x - ddV b b a x)) =
          fun x ↦ (V a x * (if a = b then V b x else 0) + x b * (V a x * dV b a x)) -
            V a x * ddV b b a x by ext x; ring]
      exact hadd_int.sub hdd1_int
    have hibp1 := integral_coord_mul_eq_integral_deriv_real a
      (show Differentiable ℝ fun x ↦ V a x * ψ x from (hV_diff a).mul hψ_diff) h1_int
      (by simp_rw [hVψ_deriv]; exact h2_int.add hVψ_rhs_int)
    simp_rw [hVψ_deriv] at hibp1
    rw [integral_add h2_int hVψ_rhs_int] at hibp1
    have hmid_deriv : ∀ x,
        deriv (fun s ↦ V a (Function.update x b s) * dV b a (Function.update x b s)) (x b) =
          dV a b x * dV b a x + V a x * ddV b a b x := fun x ↦
      deriv_mul_at_update (hV_diff a) (hdV_diff b a) b x
    have hibp2 := integral_coord_mul_eq_integral_deriv_real b
      (show Differentiable ℝ fun x ↦ V a x * dV b a x from (hV_diff a).mul (hdV_diff b a))
      hmid_int (by simp_rw [hmid_deriv]; exact hcross_int.add hdd2_int)
    simp_rw [hmid_deriv] at hibp2
    rw [integral_add hcross_int hdd2_int] at hibp2
    have hLHS : ∫ x, (x a * V a x - dV a a x) * ψ x ∂μ =
        ∫ x, V a x * ((if a = b then V b x else 0) + x b * dV b a x - ddV b b a x) ∂μ := by
      rw [show (fun x ↦ (x a * V a x - dV a a x) * ψ x) =
          fun x ↦ x a * (V a x * ψ x) - dV a a x * ψ x by ext x; ring,
        integral_sub h1_int h2_int, hibp1]; ring
    have hsplit :
        ∫ x, V a x * ((if a = b then V b x else 0) + x b * dV b a x - ddV b b a x) ∂μ =
        (∫ x, V a x * (if a = b then V b x else 0) ∂μ) +
        (∫ x, x b * (V a x * dV b a x) ∂μ) - ∫ x, V a x * ddV b b a x ∂μ := by
      rw [show (fun x ↦ V a x * ((if a = b then V b x else 0) + x b * dV b a x - ddV b b a x)) =
          fun x ↦ (V a x * (if a = b then V b x else 0) + x b * (V a x * dV b a x)) -
            V a x * ddV b b a x by ext x; ring,
        integral_sub hadd_int hdd1_int, integral_add hdiag_int hmid_int]
    have hdiag_val : ∫ x, V a x * (if a = b then V b x else 0) ∂μ =
        if a = b then ∫ x, V a x ^ 2 ∂μ else 0 := by
      by_cases hab : a = b
      · subst hab; simp [sq]
      · simp [hab]
    have hdd_sub : ∫ x, V a x * (ddV b a b x - ddV b b a x) ∂μ =
        (∫ x, V a x * ddV b a b x ∂μ) - ∫ x, V a x * ddV b b a x ∂μ := by
      rw [show (fun x ↦ V a x * (ddV b a b x - ddV b b a x)) =
          fun x ↦ V a x * ddV b a b x - V a x * ddV b b a x by ext x; ring,
        integral_sub hdd2_int hdd1_int]
    rw [hLHS, hsplit, hdiag_val, hibp2, hdd_sub]; ring
  have hstep2 : ∫ x, D x ^ 2 ∂μ =
      ∫ x, (∑ a, V a x ^ 2 + ∑ a, ∑ b, dV a b x * dV b a x) ∂μ := by
    have hD2 : (fun x ↦ D x ^ 2) =
        fun x ↦ ∑ a, ∑ b, (x a * V a x - dV a a x) * (x b * V b x - dV b b x) :=
      funext fun x ↦ by
        change (∑ a, (x a * V a x - dV a a x)) ^ 2 = _
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
    have hpair_int : ∀ a b,
        Integrable (fun x ↦ (x a * V a x - dV a a x) * (x b * V b x - dV b b x)) μ := fun a b ↦
      (hD_term_memLp a).integrable_mul (hD_term_memLp b)
    rw [hD2, integral_finset_sum_real Finset.univ fun a _ ↦
      integrable_finset_sum_real Finset.univ fun b _ ↦ hpair_int a b]
    have hinner : ∀ a,
        ∫ x, ∑ b, (x a * V a x - dV a a x) * (x b * V b x - dV b b x) ∂μ =
          ∑ b, ∫ x, (x a * V a x - dV a a x) * (x b * V b x - dV b b x) ∂μ := fun a ↦
      integral_finset_sum_real Finset.univ fun b _ ↦ hpair_int a b
    simp_rw [hinner, hpair]
    have hcancel : ∀ a b, ∫ x, V a x * (ddV b a b x - ddV b b a x) ∂μ = 0 := fun a b ↦ by
      have h0 : ∀ x, ddV b a b x - ddV b b a x = 0 := fun x ↦ sub_eq_zero.mpr (hsymm b a x).symm
      simp [h0]
    simp_rw [hcancel, add_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [↓reduceIte]
    have hVsq_int : ∀ a, Integrable (fun x ↦ V a x ^ 2) μ := fun a ↦
      integrable_of_bdd_cont ((hV_diff a).continuous.pow 2) (C := B ^ 2) fun x ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hV_bdd a x) 2
    have hcross_int : ∀ a b, Integrable (fun x ↦ dV a b x * dV b a x) μ := fun a b ↦
      integrable_mul_of_bdd hB0 (hdV_diff a b).continuous.aestronglyMeasurable
        (hdV_diff b a).continuous.aestronglyMeasurable (hdV_bdd a b) (hdV_bdd b a)
    rw [integral_add (integrable_finset_sum_real Finset.univ fun a _ ↦ hVsq_int a)
      (integrable_finset_sum_real Finset.univ fun a _ ↦
        integrable_finset_sum_real Finset.univ fun b _ ↦ hcross_int a b),
      integral_finset_sum_real Finset.univ fun a _ ↦ hVsq_int a,
      integral_finset_sum_real Finset.univ fun a _ ↦
        integrable_finset_sum_real Finset.univ fun b _ ↦ hcross_int a b]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦
      (integral_finset_sum_real Finset.univ fun b _ ↦ hcross_int a b).symm
  have hvar : variance f μ = ∫ x, g x ^ 2 ∂μ :=
    variance_eq_integral hf_diff.continuous.aemeasurable
  rw [← hstep1, hvar, ← hstep2]
  exact cauchy_schwarz_integral_sq hg_memLp hD_memLp

end GaussianDivergence

/-! ### Section 2: GOE resolvent calculus and spectral Cramér--Rao lower bound -/

section GoeResolventCalculus

/-- Orthonormal symmetric basis `E_p` (`p : Fin N × Fin N`) for the GOE matrix space. -/
def goeBasis {N : ℕ} (p : Fin N × Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  if p.1 = p.2 then ((Real.sqrt 2 / Real.sqrt N : ℝ) : ℂ) • Matrix.single p.1 p.1 1
  else if p.1 < p.2 then
    ((Real.sqrt N)⁻¹ : ℂ) • (Matrix.single p.1 p.2 1 + Matrix.single p.2 p.1 1)
  else 0

/-- Definitional expansion of `goeBasis`. -/
theorem goeBasis_def {N : ℕ} (p : Fin N × Fin N) :
    goeBasis p =
      if p.1 = p.2 then ((Real.sqrt 2 / Real.sqrt N : ℝ) : ℂ) • Matrix.single p.1 p.1 1
      else if p.1 < p.2 then
        ((Real.sqrt N)⁻¹ : ℂ) • (Matrix.single p.1 p.2 1 + Matrix.single p.2 p.1 1)
      else 0 := by
  unfold goeBasis; rfl

/-- Symmetry `(goeBasis p)ᵀ = goeBasis p`. -/
@[simp]
theorem goeBasis_transpose {N : ℕ} (p : Fin N × Fin N) :
    (goeBasis p)ᵀ = goeBasis p := by
  rw [goeBasis_def]
  split_ifs with h1 h2
  · simp [Matrix.transpose_single]
  · simp [Matrix.transpose_add, Matrix.transpose_single, add_comm]
  · simp

private lemma trace_mul_single {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (A * Matrix.single i j (1 : ℂ)).trace = A j i := by
  rw [Matrix.trace, Finset.sum_eq_single j]
  · simp [Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
  · intro k _ hkj
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
    exact Finset.sum_eq_zero fun r _ ↦ by simp [hkj.symm]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma trace_mul_goeBasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : Aᵀ = A)
    (p : Fin N × Fin N) :
    (A * goeBasis p).trace =
      if p.1 = p.2 then ((Real.sqrt 2 / Real.sqrt N : ℝ) : ℂ) * A p.1 p.1
      else if p.1 < p.2 then ((Real.sqrt N)⁻¹ : ℂ) * (2 * A p.1 p.2)
      else 0 := by
  rw [goeBasis_def]
  split_ifs with h1 h2
  · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_single]
  · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add, Matrix.trace_add,
      trace_mul_single, trace_mul_single]
    have hsym : A p.2 p.1 = A p.1 p.2 := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hA p.1) p.2
    rw [hsym]; ring
  · simp

private lemma sum_double_split_tri {N : ℕ} (f : Fin N → Fin N → ℂ) :
    ∑ i : Fin N, ∑ j : Fin N, f i j =
      ∑ i : Fin N, ∑ j : Fin N,
        (if i = j then f i j else if i < j then f i j + f j i else 0) := by
  have hsplit : ∀ i j : Fin N,
      f i j = (if i = j then f i j else 0) + (if i < j then f i j else 0) +
        (if j < i then f i j else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  calc ∑ i : Fin N, ∑ j : Fin N, f i j
      = ∑ i : Fin N, ∑ j : Fin N,
          ((if i = j then f i j else 0) + (if i < j then f i j else 0) +
            (if j < i then f i j else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    _ = (∑ i, ∑ j, if i = j then f i j else 0) +
        (∑ i, ∑ j, if i < j then f i j else 0) +
        (∑ i, ∑ j, if j < i then f i j else 0) := by simp_rw [Finset.sum_add_distrib]
    _ = (∑ i, ∑ j, if i = j then f i j else 0) +
        (∑ i, ∑ j, if i < j then f i j else 0) +
        (∑ i, ∑ j, if i < j then f j i else 0) := by congr 1; exact Finset.sum_comm
    _ = ∑ i : Fin N, ∑ j : Fin N,
          ((if i = j then f i j else 0) + (if i < j then f i j else 0) +
            (if i < j then f j i else 0)) := by simp_rw [Finset.sum_add_distrib]
    _ = ∑ i : Fin N, ∑ j : Fin N,
          (if i = j then f i j else if i < j then f i j + f j i else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h, h.ne]
        · simp
        · simp [h.ne', h.not_gt]

private lemma goeBasis_diag_sq {N : ℕ} (hN : N ≠ 0) :
    ((Real.sqrt 2 / Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt 2 / Real.sqrt N : ℝ) : ℂ) =
      2 * (N : ℂ)⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.mul_self_sqrt hNpos.le, div_eq_mul_inv]; push_cast; rfl

private lemma goeBasis_offdiag_sq {N : ℕ} (hN : N ≠ 0) :
    ((Real.sqrt N)⁻¹ : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) = (N : ℂ)⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hNpos.le]
  push_cast; rfl

/-- GOE basis trace contraction `∑_p tr(A E_p) tr(B E_p) = (2 / N) tr(A B)`. -/
theorem sum_trace_goeBasis_mul_eq {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : Aᵀ = A) (hB : Bᵀ = B) :
    ∑ p : Fin N × Fin N, (A * goeBasis p).trace * (B * goeBasis p).trace =
      ((2 / (N : ℝ) : ℝ) : ℂ) * (A * B).trace := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have h2N : ((2 / (N : ℝ) : ℝ) : ℂ) = 2 * (N : ℂ)⁻¹ := by push_cast; rw [div_eq_mul_inv]
  let f : Fin N → Fin N → ℂ := fun i j ↦ ((2 / (N : ℝ) : ℝ) : ℂ) * (A i j * B j i)
  have hterm : ∀ i j : Fin N,
      (A * goeBasis (i, j)).trace * (B * goeBasis (i, j)).trace =
        if i = j then f i j else if i < j then f i j + f j i else 0 := fun i j ↦ by
    rw [trace_mul_goeBasis hA (i, j), trace_mul_goeBasis hB (i, j)]; simp only [f]
    split_ifs with h1 h2
    · subst h1
      calc ((Real.sqrt 2 / Real.sqrt N : ℝ) : ℂ) * A i i *
            (((Real.sqrt 2 / Real.sqrt N : ℝ) : ℂ) * B i i)
          = ((Real.sqrt 2 / Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt 2 / Real.sqrt N : ℝ) : ℂ) *
              (A i i * B i i) := by ring
        _ = ((2 / (N : ℝ) : ℝ) : ℂ) * (A i i * B i i) := by rw [goeBasis_diag_sq hN, h2N]
    · have hAs : A j i = A i j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
      have hBs : B j i = B i j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hB i) j
      rw [hAs, hBs, h2N]
      calc ((Real.sqrt N)⁻¹ : ℂ) * (2 * A i j) * (((Real.sqrt N)⁻¹ : ℂ) * (2 * B i j))
          = 4 * (((Real.sqrt N)⁻¹ : ℂ) * ((Real.sqrt N)⁻¹ : ℂ)) * (A i j * B i j) := by
            ring
        _ = 2 * (N : ℂ)⁻¹ * (A i j * B i j) + 2 * (N : ℂ)⁻¹ * (A i j * B i j) := by
            rw [goeBasis_offdiag_sq hN]; ring
    · simp
  rw [Fintype.sum_prod_type]; simp_rw [hterm]; rw [← sum_double_split_tri f]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum, f]

private lemma trace_mul_single_mul_single {N : ℕ} (B A : Matrix (Fin N) (Fin N) ℂ)
    (i j k l : Fin N) :
    (B * Matrix.single i j (1 : ℂ) * A * Matrix.single k l (1 : ℂ)).trace =
      B l i * A j k := by
  rw [trace_mul_single, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp
    · exact fun m _ hmi ↦ by simp [hmi.symm]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  · exact fun m _ hmj ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun r _ ↦ by simp [hmj.symm], zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

/-- GOE basis double-trace contraction identity. -/
theorem sum_trace_mul_goeBasis_mul_goeBasis {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∑ p : Fin N × Fin N, (B * goeBasis p * A * goeBasis p).trace =
      (N : ℂ)⁻¹ * ((B * Aᵀ).trace + B.trace * A.trace) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  let f : Fin N → Fin N → ℂ := fun i j ↦ (N : ℂ)⁻¹ * (B i j * A i j + B i i * A j j)
  have hterm : ∀ i j : Fin N,
      (B * goeBasis (i, j) * A * goeBasis (i, j)).trace =
        if i = j then f i j else if i < j then f i j + f j i else 0 := fun i j ↦ by
    rw [goeBasis_def]; dsimp only
    split_ifs with h1 h2
    · subst h1
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        trace_mul_single_mul_single, f]
      calc ((Real.sqrt 2 / Real.sqrt N : ℝ) : ℂ) *
            (((Real.sqrt 2 / Real.sqrt N : ℝ) : ℂ) * (B i i * A i i))
          = ((Real.sqrt 2 / Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt 2 / Real.sqrt N : ℝ) : ℂ) *
              (B i i * A i i) := by ring
        _ = (N : ℂ)⁻¹ * (B i i * A i i + B i i * A i i) := by rw [goeBasis_diag_sq hN]; ring
    · simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, trace_mul_single_mul_single, f]
      have halg :
          ((Real.sqrt N)⁻¹ : ℂ) *
            (((Real.sqrt N)⁻¹ : ℂ) * (B j i * A j i + B j j * A i i) +
              ((Real.sqrt N)⁻¹ : ℂ) * (B i i * A j j + B i j * A i j)) =
          (((Real.sqrt N)⁻¹ : ℂ) * ((Real.sqrt N)⁻¹ : ℂ)) *
            (B i j * A i j + B i i * A j j + (B j i * A j i + B j j * A i i)) := by ring
      rw [halg, goeBasis_offdiag_sq hN]; ring
    · simp
  rw [Fintype.sum_prod_type]; simp_rw [hterm]; rw [← sum_double_split_tri f]
  have htr1 : (B * Aᵀ).trace = ∑ i : Fin N, ∑ j : Fin N, B i j * A i j := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  have htr2 : B.trace * A.trace = ∑ i : Fin N, ∑ j : Fin N, B i i * A j j := by
    rw [Matrix.trace, Matrix.trace, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]; rfl
  rw [htr1, htr2, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_add_distrib, Finset.mul_sum]

/-- Transpose symmetry of the resolvent of a complex-symmetric matrix. -/
theorem resolvent_transpose_of_realSymm {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hT : Hᵀ = H) (z : ℂ) :
    ((H - z • 1)⁻¹)ᵀ = (H - z • 1)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, hT, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- Transpose symmetry `(gaussianEnsemble 1 N g)ᵀ = gaussianEnsemble 1 N g`. -/
theorem gaussianEnsemble_one_transpose {N : ℕ} (g : Fin N × Fin N → ℝ) :
    (TauCeti.Probability.gaussianEnsemble 1 N g)ᵀ =
      TauCeti.Probability.gaussianEnsemble 1 N g := by
  ext i j; rw [Matrix.transpose_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [TauCeti.Probability.gaussianEnsemble_apply_of_gt_of_eq_one (g := g) rfl h,
      TauCeti.Probability.gaussianEnsemble_apply_of_lt_of_eq_one (g := g) rfl h]
  · rfl
  · rw [TauCeti.Probability.gaussianEnsemble_apply_of_lt_of_eq_one (g := g) rfl h,
      TauCeti.Probability.gaussianEnsemble_apply_of_gt_of_eq_one (g := g) rfl h]

private lemma gaussianEnsemble_one_eq_sum_goeBasis {N : ℕ} (g : Fin N × Fin N → ℝ) :
    TauCeti.Probability.gaussianEnsemble 1 N g =
      ∑ p : Fin N × Fin N, (g p : ℂ) • goeBasis p := by
  ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [TauCeti.Probability.gaussianEnsemble_apply_of_lt_of_eq_one (g := g) rfl hij,
      Finset.sum_eq_single (i, j)]
    · simp only [goeBasis_def, hij.ne, ↓reduceIte, hij, Matrix.smul_apply, Matrix.add_apply,
        Matrix.single_apply, hij.ne', and_self, add_zero, smul_eq_mul, mul_one]; ring
    · intro p _ hp; rw [goeBasis_def]; split_ifs with h1 h2
      · simp [show ¬(p.1 = i ∧ p.1 = j) from fun ⟨a, b⟩ ↦ hij.ne (a.symm.trans b)]
      · simp [show ¬(p.1 = i ∧ p.2 = j) from fun ⟨a, b⟩ ↦ hp (Prod.ext a b),
          show ¬(p.2 = i ∧ p.1 = j) from fun ⟨a, b⟩ ↦ lt_asymm hij (a ▸ b ▸ h2)]
      · simp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [TauCeti.Probability.gaussianEnsemble_apply_self_of_eq_one (g := g) rfl i,
      Finset.sum_eq_single (i, i)]
    · simp only [goeBasis_def, ↓reduceIte, Matrix.smul_apply, Matrix.single_apply, and_self,
        smul_eq_mul, mul_one]; push_cast; ring
    · intro p _ hp; rw [goeBasis_def]; split_ifs with h1 h2
      · simp [show p.1 ≠ i from fun h ↦ hp (Prod.ext h (h1.symm.trans h))]
      · simp [show ¬(p.1 = i ∧ p.2 = i) from fun ⟨a, b⟩ ↦ h2.ne (a.trans b.symm),
          show ¬(p.2 = i ∧ p.1 = i) from fun ⟨a, b⟩ ↦ h2.ne (b.trans a.symm)]
      · simp
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [TauCeti.Probability.gaussianEnsemble_apply_of_gt_of_eq_one (g := g) rfl hji,
      Finset.sum_eq_single (j, i)]
    · simp only [goeBasis_def, hji.ne, ↓reduceIte, hji, Matrix.smul_apply, Matrix.add_apply,
        Matrix.single_apply, hji.ne', and_self, zero_add, smul_eq_mul, mul_one]; ring
    · intro p _ hp; rw [goeBasis_def]; split_ifs with h1 h2
      · simp [show ¬(p.1 = i ∧ p.1 = j) from fun ⟨a, b⟩ ↦ hji.ne' (a.symm.trans b)]
      · simp [show ¬(p.1 = i ∧ p.2 = j) from fun ⟨a, b⟩ ↦ lt_asymm hji (a ▸ b ▸ h2),
          show ¬(p.2 = i ∧ p.1 = j) from fun ⟨a, b⟩ ↦ hp (Prod.ext b a)]
      · simp
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Fréchet derivative of the GOE resolvent with respect to Gaussian coordinates. -/
theorem hasFDerivAt_resolvent_goe_entry {N : ℕ} {z : ℂ} (hz : z.im ≠ 0)
    (g : Fin N × Fin N → ℝ) :
    HasFDerivAt
      (fun x : Fin N × Fin N → ℝ ↦
        (TauCeti.Probability.gaussianEnsemble 1 N x - z • 1)⁻¹)
      ({ toFun := fun dx ↦
          -((TauCeti.Probability.gaussianEnsemble 1 N g - z • 1)⁻¹) *
            (∑ p : Fin N × Fin N, (dx p : ℂ) • goeBasis p) *
            (TauCeti.Probability.gaussianEnsemble 1 N g - z • 1)⁻¹
         map_add' := fun dx dy ↦ by
           have hsum : (∑ p : Fin N × Fin N, (((dx + dy) p : ℝ) : ℂ) • goeBasis p) =
               (∑ p, (dx p : ℂ) • goeBasis p) + ∑ p, (dy p : ℂ) • goeBasis p := by
             rw [← Finset.sum_add_distrib]
             exact Finset.sum_congr rfl fun p _ ↦ by simp [add_smul]
           rw [hsum, Matrix.mul_add, Matrix.add_mul]
         map_smul' := fun c dx ↦ by
           have hsum : (∑ p : Fin N × Fin N, (((c • dx) p : ℝ) : ℂ) • goeBasis p) =
               c • ∑ p, (dx p : ℂ) • goeBasis p := by
             rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
             simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul]; rfl
           rw [hsum, Matrix.mul_smul, Matrix.smul_mul]; rfl
         cont := by
           have hlin : Continuous (fun dx : Fin N × Fin N → ℝ ↦
               ∑ p : Fin N × Fin N, (dx p : ℂ) • goeBasis p) := by fun_prop
           exact (continuous_const.mul hlin).mul continuous_const } :
        (Fin N × Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ)
      g := by
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.instL2OpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.l2OpNormedAlgebraReal
  obtain ⟨u, hu⟩ :=
    (TauCeti.Probability.isHermitian_gaussianEnsemble 1 N g).isUnit_sub_smul_one_of_im_ne_zero hz
  let L : (Fin N × Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := fun dx ↦ ∑ p : Fin N × Fin N, (dx p : ℂ) • goeBasis p
      map_add' := fun dx dy ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by simp [add_smul]
      map_smul' := fun c dx ↦ by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul]; rfl
      cont := by fun_prop }
  have hlin : HasFDerivAt
      (fun x : Fin N × Fin N → ℝ ↦
        TauCeti.Probability.gaussianEnsemble 1 N x - z • 1) L g := by
    have hEq : (fun x : Fin N × Fin N → ℝ ↦
        TauCeti.Probability.gaussianEnsemble 1 N x - z • 1) = fun x ↦ L x - z • 1 := by
      ext x i j; simp [L, gaussianEnsemble_one_eq_sum_goeBasis]
    rw [hEq]; exact L.hasFDerivAt.sub_const (z • 1)
  have hi := (hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp g hlin
  rw [show (Ring.inverse ∘ fun x : Fin N × Fin N → ℝ ↦
        TauCeti.Probability.gaussianEnsemble 1 N x - z • 1) =
      fun x ↦ (TauCeti.Probability.gaussianEnsemble 1 N x - z • 1)⁻¹ from
    funext fun x ↦ (Matrix.nonsing_inv_eq_ringInverse _).symm] at hi
  refine hi.congr_fderiv ?_; ext dx
  have huinv : (↑u⁻¹ : Matrix (Fin N) (Fin N) ℂ) =
      (TauCeti.Probability.gaussianEnsemble 1 N g - z • 1)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, huinv, L]; simp

/-- Coordinate partial derivative of the GOE resolvent. -/
theorem hasDerivAt_resolvent_goe_update {N : ℕ} {z : ℂ} (hz : z.im ≠ 0)
    (g : Fin N × Fin N → ℝ) (p : Fin N × Fin N) :
    HasDerivAt
      (fun s : ℝ ↦
        (TauCeti.Probability.gaussianEnsemble 1 N (Function.update g p s) - z • 1)⁻¹)
      (-((TauCeti.Probability.gaussianEnsemble 1 N g - z • 1)⁻¹) * goeBasis p *
        (TauCeti.Probability.gaussianEnsemble 1 N g - z • 1)⁻¹)
      (g p) := by
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.instL2OpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.l2OpNormedAlgebraReal
  have hcomp := (hasFDerivAt_resolvent_goe_entry hz g).comp_hasDerivAt_of_eq (g p)
    (hasDerivAt_update_real g p (g p)) (Function.update_eq_self p g).symm
  have hsum : (∑ q : Fin N × Fin N,
      ((Pi.single p (1 : ℝ) : Fin N × Fin N → ℝ) q : ℂ) • goeBasis q) = goeBasis p := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [Pi.single_eq_of_ne hqp]
    · intro h; exact absurd (Finset.mem_univ p) h
  simpa only [Function.comp_def, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    hsum] using! hcomp

/-- Spectral sum formula for `tr((H - z I)⁻¹^a (H - z̄ I)⁻¹^b)`. -/
theorem trace_resolvent_pow_mul_conj_eq_sum {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (a b : ℕ) :
    ((H - z • 1)⁻¹ ^ a * (H - star z • 1)⁻¹ ^ b).trace =
      ∑ j : Fin N,
        ((hH.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) : ℂ) - z)⁻¹ ^ a *
        ((hH.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) : ℂ) - star z)⁻¹ ^ b := by
  have hz' : RCLike.im (star z) ≠ 0 := by simpa [RCLike.im, Complex.star_def] using hz
  rw [hH.inv_sub_smul_one_eq_conjStarAlgAut_diagonal (hH.notMem_spectrum_of_im_ne_zero hz),
    hH.inv_sub_smul_one_eq_conjStarAlgAut_diagonal (hH.notMem_spectrum_of_im_ne_zero hz'),
    ← map_pow, ← map_pow, ← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Matrix.mul_assoc, ← Matrix.mul_assoc (star _),
    Unitary.coe_star_mul_self hH.eigenvectorUnitary,
    Matrix.one_mul, Matrix.diagonal_pow, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  simp only [RCLike.ofReal_eq_complex_ofReal, Pi.pow_apply]
  let e : Fin N ≃ Fin N :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm.trans
      (finCongr (Fintype.card_fin N))
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  rw [show hH.eigenvalues k = hH.eigenvalues₀ ((e k).cast (Fintype.card_fin N).symm) by
    rw [Matrix.IsHermitian.eigenvalues]; simp [e]]

/-- Slope kernel `S_η(x) = 2 η x / (x^2 + η^2)^2` arising from the GOE resolvent
Cramér--Rao score `(Im ((λ - i y)^{-2}))` at bulk rescaling `x = N ρ λ`, `y = η / (N ρ)`. -/
def goeSlopeKernel (η x : ℝ) : ℝ :=
  2 * η * x / (x ^ 2 + η ^ 2) ^ 2

/-- Definition lemma for `goeSlopeKernel`. -/
theorem goeSlopeKernel_def (η x : ℝ) :
    goeSlopeKernel η x = 2 * η * x / (x ^ 2 + η ^ 2) ^ 2 := by
  unfold goeSlopeKernel; rfl

/-- `goeSlopeKernel` vanishes at `x = 0`. -/
@[simp]
theorem goeSlopeKernel_zero (η : ℝ) : goeSlopeKernel η 0 = 0 := by
  simp [goeSlopeKernel_def]

/-- Hessian kernel
`K_η(x, w) = Im(-(x - i η)^{-1}(w - i η)^{-2} - (x - i η)^{-2}(w - i η)^{-1})`
arising from the Hilbert--Schmidt norm of the GOE score vector field. -/
def goeHessKernel (η x w : ℝ) : ℝ :=
  (-(((x : ℂ) - Complex.I * η)⁻¹ * ((w : ℂ) - Complex.I * η)⁻¹ ^ 2) -
    ((x : ℂ) - Complex.I * η)⁻¹ ^ 2 * ((w : ℂ) - Complex.I * η)⁻¹).im

/-- Definition lemma for `goeHessKernel`. -/
theorem goeHessKernel_def (η x w : ℝ) :
    goeHessKernel η x w =
      (-(((x : ℂ) - Complex.I * η)⁻¹ * ((w : ℂ) - Complex.I * η)⁻¹ ^ 2) -
        ((x : ℂ) - Complex.I * η)⁻¹ ^ 2 * ((w : ℂ) - Complex.I * η)⁻¹).im := by
  unfold goeHessKernel; rfl

/-- Symmetry of the GOE Hessian kernel `goeHessKernel η x w`. -/
theorem goeHessKernel_symm (η x w : ℝ) :
    goeHessKernel η x w = goeHessKernel η w x := by
  rw [goeHessKernel_def, goeHessKernel_def]; congr 1; ring

private lemma normSq_ofReal_sub_I_mul (x y : ℝ) :
    Complex.normSq ((x : ℂ) - Complex.I * y) = x ^ 2 + y ^ 2 := by
  simp [Complex.normSq_apply]; ring

/-- Imaginary part of `(x - i y)^{-2}` equals `goeSlopeKernel y x`. -/
theorem im_inv_sq_sub_I_mul {x y : ℝ} :
    (((x : ℂ) - Complex.I * y)⁻¹ ^ 2).im = goeSlopeKernel y x := by
  have hre : (((x : ℂ) - Complex.I * y)⁻¹).re = x / (x ^ 2 + y ^ 2) := by
    rw [Complex.inv_re, normSq_ofReal_sub_I_mul]; simp
  have him : (((x : ℂ) - Complex.I * y)⁻¹).im = y / (x ^ 2 + y ^ 2) := by
    rw [Complex.inv_im, normSq_ofReal_sub_I_mul]; simp
  rw [sq, Complex.mul_im, hre, him, goeSlopeKernel_def, div_mul_div_comm, div_mul_div_comm,
    ← add_div, ← sq]; ring

/-- Rescaling identity for `goeSlopeKernel` at `y = η / (N ρ)` and `x = N ρ t`. -/
theorem goeSlopeKernel_rescaled {N : ℕ} (hN : 0 < N) {ρ η : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    let y := η / (N * ρ)
    let x := N * ρ * t
    2 * y * t / (t ^ 2 + y ^ 2) ^ 2 = (N * ρ) ^ 2 * goeSlopeKernel η x := by
  intro y x
  have hNr : (N : ℝ) * ρ ≠ 0 := mul_ne_zero (Nat.cast_pos.mpr hN).ne' hρ.ne'
  rw [goeSlopeKernel_def]; dsimp only [y, x]; field_simp [hNr]

/-- Rescaling identity for `goeHessKernel` at `y = η / (N ρ)`, `x = N ρ t`, `w = N ρ s`. -/
theorem goeHessKernel_rescaled {N : ℕ} (hN : 0 < N) {ρ η : ℝ} (hρ : 0 < ρ) (t s : ℝ) :
    let y := η / (N * ρ)
    let x := N * ρ * t
    let w := N * ρ * s
    (-(((t : ℂ) - Complex.I * y)⁻¹ * ((s : ℂ) - Complex.I * y)⁻¹ ^ 2) -
      ((t : ℂ) - Complex.I * y)⁻¹ ^ 2 * ((s : ℂ) - Complex.I * y)⁻¹).im =
      (N * ρ) ^ 3 * goeHessKernel η x w := by
  intro y x w
  have hNr : (((N : ℝ) * ρ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (Nat.cast_pos.mpr hN).ne' hρ.ne')
  have hres : ∀ u : ℝ,
      ((u : ℂ) - Complex.I * (y : ℂ))⁻¹ =
        (((N : ℝ) * ρ : ℝ) : ℂ) *
          ((((N : ℝ) * ρ * u : ℝ) : ℂ) - Complex.I * η)⁻¹ := fun u ↦ by
    have hmul : (((N : ℝ) * ρ * u : ℝ) : ℂ) - Complex.I * η =
        (((N : ℝ) * ρ : ℝ) : ℂ) * ((u : ℂ) - Complex.I * (y : ℂ)) := by
      have hNne : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mpr hN).ne'
      have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
      simp only [y, Complex.ofReal_div, Complex.ofReal_mul]; field_simp [hNne, hρne]
    rw [hmul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hNr, one_mul]
  rw [goeHessKernel_def, hres t, hres s]
  set c : ℂ := (((N : ℝ) * ρ : ℝ) : ℂ)
  have halg :
      -(c * ((x : ℂ) - Complex.I * η)⁻¹ * (c * ((w : ℂ) - Complex.I * η)⁻¹) ^ 2) -
        (c * ((x : ℂ) - Complex.I * η)⁻¹) ^ 2 * (c * ((w : ℂ) - Complex.I * η)⁻¹) =
      ((((N : ℝ) * ρ) ^ 3 : ℝ) : ℂ) *
        (-(((x : ℂ) - Complex.I * η)⁻¹ * ((w : ℂ) - Complex.I * η)⁻¹ ^ 2) -
          ((x : ℂ) - Complex.I * η)⁻¹ ^ 2 * ((w : ℂ) - Complex.I * η)⁻¹) := by
    simp only [c, x, w, Complex.ofReal_pow]; ring
  rw [halg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

end GoeResolventCalculus

end ProbabilityTheory
