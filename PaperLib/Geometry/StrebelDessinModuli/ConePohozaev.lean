module

public import PaperLib.Geometry.StrebelDessinModuli.ConeSphericalMetric

import PaperLib.Geometry.StrebelDessinModuli.ConeGradientEstimate
import PaperLib.Geometry.StrebelDessinModuli.ReducibleConeMetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cylindrical Pohozaev Conservation, Equal Cone Angles, and No Spherical Teardrops

Foundations (Lean with standard axioms) for passing from a constant-curvature `+1` spherical
cone metric supported in `{0, ∞}` to cylindrical coordinates `z = exp(t + i θ)`, establishing
uniform decay of first and second derivatives at both ends via interior `C¹` bounds, proving
Troyanov's equal-angles theorem via the cylindrical Pohozaev conservation law, and ruling out
single-singularity spherical teardrops.

## Main declarations

* `SphericalConeGeometry.cylindrical_metric_setup`: smoothness, `2π`-periodicity, cylindrical
  Liouville PDE `Δ u = -exp(2 u)`, and uniform `C²` decay at both ends `t → -∞` and `t → +∞`.
* `SphericalConeGeometry.troyanov_equal_cone_angles`: any spherical cone metric supported in
  `{0, ∞}` satisfies `g.divisor 0 = g.divisor ∞`.
* `SphericalConeGeometry.no_spherical_teardrop`: any spherical cone metric supported in a
  singleton `{p₀}` has divisor `0` (no spherical teardrops).
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology
open scoped Interval

namespace SphericalConeGeometry

open TauCeti.RiemannSurface

/-! ### 1. Cylindrical Coordinate Derivatives and End Decay -/

private def pd (v : ℂ) (f : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ f z v

private lemma pd_contDiff (v : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (pd v f) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf.fderiv_right (by simp))

private lemma pd_pd_eq_sndFDeriv (v w : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℂ) :
    pd v (pd w f) z = fderiv ℝ (fderiv ℝ f) z v w := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) z
  have h : HasFDerivAt (fun x ↦ fderiv ℝ f x w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z hfd.hasFDerivAt
  rw [pd, show pd w f = fun x ↦ fderiv ℝ f x w from rfl, h.fderiv]
  rfl

private lemma pd_comm (v w : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℂ) :
    pd v (pd w f) z = pd w (pd v f) z := by
  rw [pd_pd_eq_sndFDeriv v w hf, pd_pd_eq_sndFDeriv w v hf]
  exact ((hf.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq v w

private lemma complexLaplacian_eq_pd {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℂ) :
    complexLaplacian f z = pd 1 (pd 1 f) z + pd I (pd I f) z := by
  rw [complexLaplacian_eq_sndFDeriv (hf.contDiffAt.of_le (by simp)),
    pd_pd_eq_sndFDeriv 1 1 hf, pd_pd_eq_sndFDeriv I I hf]

private lemma pd_add (v : ℂ) {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : pd v (fun w ↦ f w + g w) z = pd v f z + pd v g z := by
  rw [pd, (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]; rfl

private lemma pd_const_mul (v : ℂ) (c : ℝ) {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    pd v (fun w ↦ c * f w) z = c * pd v f z := by
  rw [pd, (hf.hasFDerivAt.const_mul c).fderiv]; simp [pd]

private lemma pd_neg (v : ℂ) {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    pd v (fun w ↦ -f w) z = -pd v f z := by
  rw [pd, hf.hasFDerivAt.fun_neg.fderiv]; rfl

private lemma pd_exp (v : ℂ) {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    pd v (fun w ↦ Real.exp (f w)) z = Real.exp (f z) * pd v f z := by
  rw [pd, show (fun w ↦ Real.exp (f w)) = Real.exp ∘ f from rfl,
    ((Real.hasDerivAt_exp (f z)).comp_hasFDerivAt z hf.hasFDerivAt).fderiv]
  simp [pd]

private lemma complexLaplacian_pd (v : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℂ) :
    complexLaplacian (pd v f) z = pd v (complexLaplacian f) z := by
  have hfun : complexLaplacian f = fun w ↦ pd 1 (pd 1 f) w + pd I (pd I f) w :=
    funext (complexLaplacian_eq_pd hf)
  rw [hfun, complexLaplacian_eq_pd (pd_contDiff v hf),
    pd_add v ((pd_contDiff 1 (pd_contDiff 1 hf)).differentiable (by simp) z)
      ((pd_contDiff I (pd_contDiff I hf)).differentiable (by simp) z),
    pd_comm v 1 (pd_contDiff 1 hf), pd_comm v I (pd_contDiff I hf)]
  congr 1
  · congr 1; exact funext (pd_comm 1 v hf)
  · congr 1; exact funext (pd_comm I v hf)

private lemma hasDerivAt_re_slice {f : ℂ → ℝ} (t θ : ℝ)
    (hf : DifferentiableAt ℝ f ((t : ℂ) + (θ : ℂ) * I)) :
    HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) + (θ : ℂ) * I)) (pd 1 f ((t : ℂ) + (θ : ℂ) * I)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (θ : ℂ) * I) 1 t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((θ : ℂ) * I)
  exact hf.hasFDerivAt.comp_hasDerivAt t hlin

private lemma hasDerivAt_im_slice {f : ℂ → ℝ} (t θ : ℝ)
    (hf : DifferentiableAt ℝ f ((t : ℂ) + (θ : ℂ) * I)) :
    HasDerivAt (fun s : ℝ ↦ f ((t : ℂ) + (s : ℂ) * I)) (pd I f ((t : ℂ) + (θ : ℂ) * I)) θ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (t : ℂ) + (s : ℂ) * I) I θ := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I).const_add (t : ℂ)
  exact hf.hasFDerivAt.comp_hasDerivAt θ hlin

private lemma pd_periodic (v : ℂ) {f : ℂ → ℝ} {c : ℂ} (hper : ∀ z, f (z + c) = f z) (z : ℂ) :
    pd v f (z + c) = pd v f z := by
  have h : fderiv ℝ (fun w ↦ f (w + c)) z = fderiv ℝ f (z + c) := by rw [fderiv_comp_add_right]
  rw [pd, ← h, show (fun w ↦ f (w + c)) = f from funext hper]; rfl

private lemma pd_comp_neg (v : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℂ) :
    pd v (fun w ↦ f (-w)) z = -pd v f (-z) := by
  have h := (hf.differentiable (by simp) (-z)).hasFDerivAt.comp z (hasFDerivAt_id z).neg
  rw [pd, show (fun w ↦ f (-w)) = f ∘ Neg.neg from rfl, h.fderiv]; simp [pd]

private lemma hasDerivAt_intervalIntegral_of_continuous {a b x₀ δ : ℝ} (hδ : 0 < δ)
    {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), ContinuousOn (F x) (uIcc a b))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2)
      (Icc (x₀ - δ / 2) (x₀ + δ / 2) ×ˢ uIcc a b))
    (hderiv : ∀ x ∈ Icc (x₀ - δ / 2) (x₀ + δ / 2), ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ F s t) (F' x t) x) :
    HasDerivAt (fun x ↦ ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀ := by
  have hcomp : IsCompact (Icc (x₀ - δ / 2) (x₀ + δ / 2) ×ˢ uIcc a b) :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF'_cont
  have hs_mem : Icc (x₀ - δ / 2) (x₀ + δ / 2) ∈ 𝓝 x₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Ι a b)) := by
    filter_upwards [Ioo_mem_nhds (by linarith : x₀ - δ < x₀) (by linarith : x₀ < x₀ + δ)]
      with x hx
    exact ((hF_cont x hx).aestronglyMeasurable measurableSet_uIcc).mono_set uIoc_subset_uIcc
  have hF0_int : IntervalIntegrable (F x₀) volume a b :=
    (hF_cont x₀ ⟨by linarith, by linarith⟩).intervalIntegrable
  have hF'0_cont : ContinuousOn (F' x₀) (uIcc a b) :=
    hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht ↦ ⟨⟨by linarith, by linarith⟩, ht⟩)
  have hF'0_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ι a b)) :=
    (hF'0_cont.aestronglyMeasurable measurableSet_uIcc).mono_set uIoc_subset_uIcc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C)
    hs_mem hF_meas hF0_int hF'0_meas ?_ intervalIntegrable_const ?_).2
  · exact Filter.Eventually.of_forall fun t ht x hx ↦
      hC (x, t) ⟨hx, uIoc_subset_uIcc ht⟩
  · exact Filter.Eventually.of_forall fun t ht x hx ↦
      hderiv x hx t (uIoc_subset_uIcc ht)

private lemma cylindrical_end_decay {u : ℂ → ℝ} {α ψ : ℝ}
    (hu_cd : ContDiff ℝ (⊤ : ℕ∞) u)
    (hu_pde : ∀ z : ℂ, complexLaplacian u z = -Real.exp (2 * u z))
    (hu_lim : ∀ ε > 0, ∃ T : ℝ, ∀ z : ℂ, z.re ≤ T →
      |u z - α * z.re - ψ| ≤ ε ∧ Real.exp (2 * u z) ≤ ε) :
    ∀ ε > 0, ∃ T : ℝ, ∀ z : ℂ, z.re ≤ T →
      |pd 1 u z - α| ≤ ε ∧ |pd I u z| ≤ ε ∧
      |pd 1 (pd 1 u) z| ≤ ε ∧ |pd 1 (pd I u) z| ≤ ε ∧ |pd I (pd I u) z| ≤ ε := by
  have hball_re : ∀ (z₀ z : ℂ) (T : ℝ), z₀.re ≤ T - 1 → z ∈ closedBall z₀ 1 → z.re ≤ T :=
    fun z₀ z T hz₀ hz ↦ by
      have h1 : |z.re - z₀.re| ≤ 1 :=
        (Complex.abs_re_le_norm (z - z₀)).trans (by simpa [mem_closedBall, dist_eq_norm] using hz)
      linarith [(abs_le.mp h1).2]
  have hfirst : ∀ ε > 0, ∃ T : ℝ, ∀ z : ℂ, z.re ≤ T → |pd 1 u z - α| ≤ ε ∧ |pd I u z| ≤ ε := by
    intro ε hε
    obtain ⟨T, hT⟩ := hu_lim (ε / 3) (by positivity)
    refine ⟨T - 1, fun z₀ hz₀ ↦ ?_⟩
    let v : ℂ → ℝ := fun z ↦ u z - α * z.re - ψ
    have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v :=
      (hu_cd.sub (contDiff_const.mul Complex.reCLM.contDiff)).sub contDiff_const
    have hv_lap : ∀ z : ℂ, complexLaplacian v z = -Real.exp (2 * u z) := fun z ↦ by
      rw [complexLaplacian_eq_pd hv_cd, ← hu_pde z, complexLaplacian_eq_pd hu_cd]
      have hfd_v : ∀ w, fderiv ℝ v w = fderiv ℝ u w - α • Complex.reCLM := fun w ↦
        (((hu_cd.differentiable (by simp) w).hasFDerivAt.fun_sub
          ((Complex.reCLM.hasFDerivAt (x := w)).const_mul α)).sub_const ψ).fderiv
      have h1 : pd 1 v = fun w ↦ pd 1 u w - α := funext fun w ↦ by
        rw [pd, hfd_v]; simp [pd]
      have h2 : pd I v = pd I u := funext fun w ↦ by
        rw [pd, hfd_v]; simp [pd]
      rw [h1, h2]
      have h1' : pd 1 (fun w ↦ pd 1 u w - α) z = pd 1 (pd 1 u) z := by
        rw [pd, (((pd_contDiff 1 hu_cd).differentiable (by simp) z).hasFDerivAt.sub_const α).fderiv]
        rfl
      rw [h1']
    have hbd := interior_deriv_le_of_contDiff (w := v) (z₀ := z₀) (M := ε / 3) (L := ε / 3)
      (fun z _ ↦ hv_cd.contDiffAt.of_le (by simp))
      (fun z hz ↦ (hT z (hball_re z₀ z T hz₀ hz)).1)
      (fun z hz ↦ by
        rw [hv_lap, abs_neg, abs_of_pos (Real.exp_pos _)]
        exact (hT z (hball_re z₀ z T hz₀ hz)).2)
    have hfd_v : fderiv ℝ v z₀ = fderiv ℝ u z₀ - α • Complex.reCLM :=
      (((hu_cd.differentiable (by simp) z₀).hasFDerivAt.fun_sub
        ((Complex.reCLM.hasFDerivAt (x := z₀)).const_mul α)).sub_const ψ).fderiv
    rw [hfd_v] at hbd
    simp only [sub_apply, smul_apply, Complex.reCLM_apply, Complex.one_re,
      Complex.I_re, smul_eq_mul, mul_one, mul_zero, sub_zero] at hbd
    change |fderiv ℝ u z₀ 1 - α| ≤ ε ∧ |fderiv ℝ u z₀ I| ≤ ε
    exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := hfirst (min 1 (ε / 3)) (lt_min zero_lt_one (by positivity))
  have hM_bound : 0 < 2 * (|α| + 1) := by positivity
  obtain ⟨T₂, hT₂⟩ := hu_lim (ε / (3 * (2 * (|α| + 1)))) (by positivity)
  refine ⟨min T₁ T₂ - 1, fun z₀ hz₀ ↦ ?_⟩
  have hlap_pd : ∀ (v : ℂ) (c : ℝ) (z : ℂ),
      complexLaplacian (fun w ↦ pd v u w - c) z = -2 * Real.exp (2 * u z) * pd v u z :=
    fun v c z ↦ by
      rw [show (fun w ↦ pd v u w - c) = fun w ↦ pd v u w + (-c) from
          funext fun w ↦ sub_eq_add_neg _ _,
        complexLaplacian_add ((pd_contDiff v hu_cd).contDiffAt.of_le (by simp)) contDiffAt_const,
        complexLaplacian_const, add_zero, complexLaplacian_pd v hu_cd,
        show complexLaplacian u = fun w ↦ -Real.exp (2 * u w) from funext hu_pde,
        pd_neg v ((hu_cd.differentiable (by simp) z).const_mul 2).exp,
        pd_exp v ((hu_cd.differentiable (by simp) z).const_mul 2),
        pd_const_mul v 2 (hu_cd.differentiable (by simp) z)]
      ring
  have hstep2 : ∀ (v : ℂ) (c : ℝ),
      (∀ z : ℂ, z.re ≤ T₁ → |pd v u z - c| ≤ min 1 (ε / 3) ∧ |pd v u z| ≤ |α| + 1) →
      |pd 1 (pd v u) z₀| ≤ ε ∧ |pd I (pd v u) z₀| ≤ ε := fun v c hvc ↦ by
    have hbd := interior_deriv_le_of_contDiff (w := fun w ↦ pd v u w - c) (z₀ := z₀)
      (M := ε / 3) (L := ε / 3)
      (fun z _ ↦ ((pd_contDiff v hu_cd).sub contDiff_const).contDiffAt.of_le (by simp))
      (fun z hz ↦ le_trans (hvc z (hball_re z₀ z T₁ (by linarith [min_le_left T₁ T₂]) hz)).1
        (min_le_right _ _))
      (fun z hz ↦ by
        rw [hlap_pd, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
        have h1 := (hvc z (hball_re z₀ z T₁ (by linarith [min_le_left T₁ T₂]) hz)).2
        have h2 := (hT₂ z (hball_re z₀ z T₂ (by linarith [min_le_right T₁ T₂]) hz)).2
        calc 2 * Real.exp (2 * u z) * |pd v u z|
            ≤ 2 * (ε / (3 * (2 * (|α| + 1)))) * (|α| + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2 two_pos.le) h1 (abs_nonneg _) (by positivity)
          _ = ε / 3 := by field_simp [hM_bound.ne'])
    have hfd : fderiv ℝ (fun w ↦ pd v u w - c) z₀ = fderiv ℝ (pd v u) z₀ :=
      (((pd_contDiff v hu_cd).differentiable (by simp) z₀).hasFDerivAt.sub_const c).fderiv
    rw [hfd] at hbd
    change |fderiv ℝ (pd v u) z₀ 1| ≤ ε ∧ |fderiv ℝ (pd v u) z₀ I| ≤ ε
    exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  have hb1 := hstep2 1 α fun z hz ↦ ⟨(hT₁ z hz).1, by
    have h := le_trans (hT₁ z hz).1 (min_le_left _ _)
    calc |pd 1 u z| = |(pd 1 u z - α) + α| := by ring_nf
      _ ≤ |pd 1 u z - α| + |α| := abs_add_le _ _
      _ ≤ |α| + 1 := by linarith⟩
  have hb2 := hstep2 I 0 fun z hz ↦ ⟨by simpa using (hT₁ z hz).2, by
    have h := le_trans (hT₁ z hz).2 (min_le_left _ _)
    linarith [abs_nonneg α]⟩
  have hz0 := hT₁ z₀ (by linarith [min_le_left T₁ T₂])
  exact ⟨le_trans hz0.1 (le_trans (min_le_right _ _) (by linarith)),
    le_trans hz0.2 (le_trans (min_le_right _ _) (by linarith)),
    hb1.1, hb2.1, hb2.2⟩

private lemma cylindrical_end_from_tendsto {u : ℂ → ℝ} {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    {F : ℂ → ℝ} (hF : Tendsto F (𝓝[≠] 0) (𝓝 c))
    (hrew : ∀ z : ℂ, (1 / 2 : ℝ) * Real.log (F (Complex.exp z)) = u z - α * z.re) :
    ∀ ε > 0, ∃ T : ℝ, ∀ z : ℂ, z.re ≤ T →
      |u z - α * z.re - (1 / 2) * Real.log c| ≤ ε ∧ Real.exp (2 * u z) ≤ ε := by
  intro ε hε
  have hlog_t : Tendsto (fun w : ℂ ↦ (1 / 2 : ℝ) * Real.log (F w))
      (𝓝[≠] 0) (𝓝 ((1 / 2) * Real.log c)) :=
    ((Real.continuousAt_log hc.ne').tendsto.comp hF).const_mul (1 / 2)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlog_t (Metric.closedBall_mem_nhds _ hε))
  let T := min (Real.log (δ / 2))
    ((Real.log (ε / Real.exp (2 * ((1 / 2) * Real.log c + ε)))) / (2 * α))
  refine ⟨T, fun z hz ↦ ?_⟩
  have hexp_lt : ‖Complex.exp z‖ < δ := by
    rw [Complex.norm_exp]
    calc Real.exp z.re ≤ Real.exp T := Real.exp_le_exp.mpr hz
      _ ≤ Real.exp (Real.log (δ / 2)) := Real.exp_le_exp.mpr (min_le_left _ _)
      _ = δ / 2 := Real.exp_log (half_pos hδ)
      _ < δ := half_lt_self hδ
  have hval : |(1 / 2 : ℝ) * Real.log (F (Complex.exp z)) - (1 / 2) * Real.log c| ≤ ε := by
    have hm := hball ⟨by simpa [mem_ball_zero_iff] using hexp_lt, Complex.exp_ne_zero z⟩
    simpa [mem_closedBall, Real.dist_eq] using hm
  rw [hrew] at hval
  refine ⟨hval, ?_⟩
  have hu_le : u z ≤ α * z.re + ((1 / 2) * Real.log c + ε) := by linarith [(abs_le.mp hval).2]
  have h2a : 0 < 2 * α := by positivity
  have h2az : 2 * α * z.re ≤ Real.log (ε / Real.exp (2 * ((1 / 2) * Real.log c + ε))) := by
    rw [mul_comm (2 * α)]
    exact (le_div_iff₀ h2a).mp (le_trans hz (min_le_right _ _))
  calc Real.exp (2 * u z)
      ≤ Real.exp (2 * α * z.re + 2 * ((1 / 2) * Real.log c + ε)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (2 * α * z.re) * Real.exp (2 * ((1 / 2) * Real.log c + ε)) := Real.exp_add _ _
    _ ≤ (ε / Real.exp (2 * ((1 / 2) * Real.log c + ε))) *
          Real.exp (2 * ((1 / 2) * Real.log c + ε)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc Real.exp (2 * α * z.re)
            ≤ Real.exp (Real.log (ε / Real.exp (2 * ((1 / 2) * Real.log c + ε)))) :=
              Real.exp_le_exp.mpr h2az
          _ = ε / Real.exp (2 * ((1 / 2) * Real.log c + ε)) := Real.exp_log (by positivity)
    _ = ε := div_mul_cancel₀ ε (Real.exp_pos _).ne'

/-- Cylindrical-coordinate properties of a two-point cone spherical metric supported in `{0, ∞}`:
smoothness, `2π`-periodicity, the cylindrical Liouville PDE `Δ u = -exp(2 u)`, and uniform
`C²` derivative decay at both cylindrical ends `t → -∞` and `t → +∞`. -/
theorem cylindrical_metric_setup (g : ConeSphericalMetric)
    (hsupp : (g.divisor.support : Set (OnePoint ℂ)) ⊆ {((0 : ℂ) : OnePoint ℂ), ∞}) :
    let u : ℂ → ℝ := fun z ↦ (1 / 2) * Real.log (g.density (Complex.exp z)) + z.re
    let α₁ : ℝ := g.divisor ((0 : ℂ) : OnePoint ℂ) + 1
    let α₂ : ℝ := g.divisor ∞ + 1
    0 < α₁ ∧ 0 < α₂ ∧ ContDiff ℝ (⊤ : ℕ∞) u ∧
    (∀ z : ℂ, u (z + ((2 * Real.pi : ℝ) : ℂ) * I) = u z) ∧
    (∀ z : ℂ, complexLaplacian u z = -Real.exp (2 * u z)) ∧
    (∀ ε > 0, ∃ T : ℝ, ∀ z : ℂ, z.re ≤ T →
      |fderiv ℝ u z 1 - α₁| ≤ ε ∧ |fderiv ℝ u z I| ≤ ε ∧ Real.exp (2 * u z) ≤ ε ∧
      |fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1| ≤ ε ∧
      |fderiv ℝ (fun w ↦ fderiv ℝ u w I) z 1| ≤ ε ∧
      |fderiv ℝ (fun w ↦ fderiv ℝ u w I) z I| ≤ ε) ∧
    (∀ ε > 0, ∃ T : ℝ, ∀ z : ℂ, T ≤ z.re →
      |fderiv ℝ u z 1 + α₂| ≤ ε ∧ |fderiv ℝ u z I| ≤ ε ∧ Real.exp (2 * u z) ≤ ε ∧
      |fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1| ≤ ε ∧
      |fderiv ℝ (fun w ↦ fderiv ℝ u w I) z 1| ≤ ε ∧
      |fderiv ℝ (fun w ↦ fderiv ℝ u w I) z I| ≤ ε) := by
  intro u α₁ α₂
  have hα₁ : 0 < α₁ := by linarith [g.gt_neg_one ((0 : ℂ) : OnePoint ℂ)]
  have hα₂ : 0 < α₂ := by linarith [g.gt_neg_one ∞]
  have hnotmem : ∀ z : ℂ, ((Complex.exp z : ℂ) : OnePoint ℂ) ∉ g.divisor.support := fun z hz ↦ by
    rcases hsupp hz with h0 | hinf
    · exact Complex.exp_ne_zero z (OnePoint.coe_injective h0)
    · exact OnePoint.coe_ne_infty _ hinf
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have hlog := (contDiffAt_log_density_of_notMem_support g (hnotmem z)).comp z
      ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ |>.contDiffAt.of_le le_top)
    exact (contDiffAt_const.mul hlog).add (Complex.reCLM.contDiff.contDiffAt.of_le le_top)
  have hu_per : ∀ z : ℂ, u (z + ((2 * Real.pi : ℝ) : ℂ) * I) = u z := fun z ↦ by
    have hre : (z + ((2 * Real.pi : ℝ) : ℂ) * I).re = z.re := by simp
    have hexp : Complex.exp (z + ((2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp z := by
      rw [Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I,
        mul_one]
    simp only [u, hre, hexp]
  have hu_pde : ∀ z : ℂ, complexLaplacian u z = -Real.exp (2 * u z) := fun z ↦ by
    have hexp_cd2 : ContDiffAt ℂ 2 Complex.exp z :=
      (Complex.contDiff_exp (𝕜 := ℂ) (n := 2)).contDiffAt
    have hlog_cd : ContDiffAt ℝ 2 (fun w ↦ Real.log (g.density (Complex.exp w))) z :=
      ((contDiffAt_log_density_of_notMem_support g (hnotmem z)).of_le (by simp)).comp z
        (hexp_cd2.restrict_scalars ℝ)
    have hre_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ ↦ w.re) := Complex.reCLM.contDiff
    have hre_lap : complexLaplacian (fun w : ℂ ↦ w.re) z = 0 := by
      rw [complexLaplacian_eq_pd hre_cd]
      have h1 : pd 1 (fun w : ℂ ↦ w.re) = fun _ ↦ 1 := funext fun w ↦ by
        rw [pd, show (fun w : ℂ ↦ w.re) = Complex.reCLM from rfl,
          Complex.reCLM.hasFDerivAt.fderiv]; rfl
      have h2 : pd I (fun w : ℂ ↦ w.re) = fun _ ↦ 0 := funext fun w ↦ by
        rw [pd, show (fun w : ℂ ↦ w.re) = Complex.reCLM from rfl,
          Complex.reCLM.hasFDerivAt.fderiv]; rfl
      rw [h1, h2]; simp [pd]
    have hcomp := complexLaplacian_comp_holomorphic (u := fun w ↦ Real.log (g.density w))
      (f := Complex.exp) ((contDiffAt_log_density_of_notMem_support g (hnotmem z)).of_le (by simp))
      hexp_cd2
    have hre_cd2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ w.re) z :=
      (Complex.reCLM.contDiff (n := 2)).contDiffAt
    rw [show u = fun w ↦ (1 / 2 : ℝ) * Real.log (g.density (Complex.exp w)) + w.re from rfl,
      complexLaplacian_add (contDiffAt_const.mul hlog_cd) hre_cd2,
      hre_lap, add_zero, complexLaplacian_const_mul _ hlog_cd, hcomp, Complex.deriv_exp,
      g.curvature_one _ (hnotmem z), Complex.norm_exp]
    have hexp2 : Real.exp (2 * u z) = g.density (Complex.exp z) * Real.exp z.re ^ 2 := by
      calc Real.exp (2 * u z) = Real.exp (Real.log (g.density (Complex.exp z)) + 2 * z.re) := by
            congr 1; simp only [u]; ring
        _ = Real.exp (Real.log (g.density (Complex.exp z))) * Real.exp (2 * z.re) :=
            Real.exp_add _ _
        _ = g.density (Complex.exp z) * Real.exp z.re ^ 2 := by
            rw [Real.exp_log (g.density_pos _ (hnotmem z)), two_mul, Real.exp_add, sq]
    rw [hexp2]; ring
  obtain ⟨c₁, hc₁, htc₁⟩ := g.asymptotic_coe 0
  have hψ₁ := cylindrical_end_from_tendsto (u := u) hα₁ hc₁ htc₁ fun z ↦ by
    rw [sub_zero, Complex.norm_exp,
      Real.log_mul (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne' (g.density_pos _ (hnotmem z)).ne',
      Real.log_rpow (Real.exp_pos _), Real.log_exp]
    simp only [u, α₁]; ring
  let uNeg : ℂ → ℝ := fun z ↦ u (-z)
  have huNeg_cd : ContDiff ℝ (⊤ : ℕ∞) uNeg := hu_cd.comp contDiff_neg
  have huNeg_pde : ∀ z : ℂ, complexLaplacian uNeg z = -Real.exp (2 * uNeg z) := fun z ↦ by
    have hcomp := complexLaplacian_comp_holomorphic (u := u) (f := fun w : ℂ ↦ -w) (z := z)
      ((hu_cd.contDiffAt (x := -z)).of_le (by simp))
      ((contDiff_neg (n := 2)).contDiffAt (x := z))
    have hd : HasDerivAt (fun w : ℂ ↦ -w) (-1) z := (hasDerivAt_id z).neg
    change complexLaplacian (fun w ↦ u (-w)) z = -Real.exp (2 * u (-z))
    rw [hcomp, hd.deriv, norm_neg, norm_one, one_pow, one_mul, hu_pde]
  obtain ⟨c₂, hc₂, htc₂⟩ := g.asymptotic_infty
  have hψ₂ := cylindrical_end_from_tendsto (u := uNeg) hα₂ hc₂ htc₂ fun z ↦ by
    rw [← Complex.exp_neg, Complex.norm_exp,
      Real.log_mul (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
        (g.density_pos _ (hnotmem (-z))).ne',
      Real.log_rpow (Real.exp_pos _), Real.log_exp]
    simp only [uNeg, u, α₂, Complex.neg_re]; ring
  have hdec_neg := cylindrical_end_decay hu_cd hu_pde hψ₁
  have hdec_pos := cylindrical_end_decay huNeg_cd huNeg_pde hψ₂
  refine ⟨hα₁, hα₂, hu_cd, hu_per, hu_pde, ?_, ?_⟩
  · intro ε hε
    obtain ⟨T₁, hT₁⟩ := hdec_neg ε hε
    obtain ⟨T₂, hT₂⟩ := hψ₁ ε hε
    refine ⟨min T₁ T₂, fun z hz ↦ ?_⟩
    have h1 := hT₁ z (le_trans hz (min_le_left _ _))
    have h2 := hT₂ z (le_trans hz (min_le_right _ _))
    exact ⟨h1.1, h1.2.1, h2.2, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
  · intro ε hε
    obtain ⟨T₁, hT₁⟩ := hdec_pos ε hε
    obtain ⟨T₂, hT₂⟩ := hψ₂ ε hε
    refine ⟨-(min T₁ T₂), fun z hz ↦ ?_⟩
    have hneg_re : (-z).re ≤ min T₁ T₂ := by simp only [Complex.neg_re]; linarith
    have h1 := hT₁ (-z) (le_trans hneg_re (min_le_left _ _))
    have h2 := hT₂ (-z) (le_trans hneg_re (min_le_right _ _))
    have h2nd : ∀ v w : ℂ, pd v (pd w uNeg) (-z) = pd v (pd w u) z := fun v w ↦ by
      have hsub1 : pd w uNeg = fun s ↦ -pd w u (-s) := funext fun s ↦ pd_comp_neg w hu_cd s
      have hdiff1 : DifferentiableAt ℝ (fun s ↦ pd w u (-s)) (-z) :=
        ((pd_contDiff w hu_cd).differentiable (by simp) _).comp (-z) differentiableAt_id.neg
      rw [hsub1, pd_neg v hdiff1, pd_comp_neg v (pd_contDiff w hu_cd) (-z), neg_neg, neg_neg]
    rw [pd_comp_neg 1 hu_cd (-z), pd_comp_neg I hu_cd (-z), neg_neg, h2nd 1 1, h2nd 1 I,
      h2nd I I] at h1
    change |pd 1 u z + α₂| ≤ ε ∧ |pd I u z| ≤ ε ∧ Real.exp (2 * u z) ≤ ε ∧
      |pd 1 (pd 1 u) z| ≤ ε ∧ |pd 1 (pd I u) z| ≤ ε ∧ |pd I (pd I u) z| ≤ ε
    refine ⟨?_, by simpa [abs_neg] using h1.2.1, by simpa [uNeg] using h2.2,
      h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
    rw [show pd 1 u z + α₂ = -(-pd 1 u z - α₂) by ring, abs_neg]; exact h1.1

/-! ### 2. Pohozaev Conservation and Equal Cone Angles -/

/-- Troyanov's equal-angles theorem (via cylindrical Pohozaev conservation): any constant-curvature
`+1` spherical cone metric on `OnePoint ℂ` whose conical support is contained in `{0, ∞}` has
equal conical weights at `0` and `∞`. -/
theorem troyanov_equal_cone_angles (g : ConeSphericalMetric)
    (hsupp : (g.divisor.support : Set (OnePoint ℂ)) ⊆ {((0 : ℂ) : OnePoint ℂ), ∞}) :
    g.divisor ((0 : ℂ) : OnePoint ℂ) = g.divisor ∞ := by
  obtain ⟨hα₁, hα₂, hu_cd, hu_per, hu_pde, hdec_neg, hdec_pos⟩ := cylindrical_metric_setup g hsupp
  set u : ℂ → ℝ := fun z ↦ (1 / 2) * Real.log (g.density (Complex.exp z)) + z.re
  set α₁ : ℝ := g.divisor ((0 : ℂ) : OnePoint ℂ) + 1
  set α₂ : ℝ := g.divisor ∞ + 1
  let eInt : ℝ → ℝ → ℝ := fun t θ ↦
    (1 / 2 : ℝ) * (pd 1 u ((t : ℂ) + (θ : ℂ) * I) ^ 2 - pd I u ((t : ℂ) + (θ : ℂ) * I) ^ 2 +
      Real.exp (2 * u ((t : ℂ) + (θ : ℂ) * I)))
  let P : ℝ → ℝ := fun t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), eInt t θ
  have hF_cont : ∀ s : ℝ, Continuous (eInt s) := fun s ↦ by
    have hm : Continuous (fun θ : ℝ ↦ (s : ℂ) + (θ : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact continuous_const.mul
      (((((pd_contDiff 1 hu_cd).continuous.comp hm).pow 2).sub
        (((pd_contDiff I hu_cd).continuous.comp hm).pow 2)).add
        (Real.continuous_exp.comp (continuous_const.mul (hu_cd.continuous.comp hm))))
  have hP_deriv : ∀ t : ℝ, HasDerivAt P 0 t := fun t ↦ by
    let eInt' : ℝ → ℝ → ℝ := fun s θ ↦
      -(pd 1 u ((s : ℂ) + (θ : ℂ) * I) * pd I (pd I u) ((s : ℂ) + (θ : ℂ) * I) +
        pd I u ((s : ℂ) + (θ : ℂ) * I) * pd 1 (pd I u) ((s : ℂ) + (θ : ℂ) * I))
    have hmap_cont : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have hF'_cont : Continuous (fun p : ℝ × ℝ ↦ eInt' p.1 p.2) :=
      ((((pd_contDiff 1 hu_cd).continuous.comp hmap_cont).mul
          ((pd_contDiff I (pd_contDiff I hu_cd)).continuous.comp hmap_cont)).add
        (((pd_contDiff I hu_cd).continuous.comp hmap_cont).mul
          ((pd_contDiff 1 (pd_contDiff I hu_cd)).continuous.comp hmap_cont))).neg
    have hderiv_pt : ∀ s θ : ℝ, HasDerivAt (fun r ↦ eInt r θ) (eInt' s θ) s := fun s θ ↦ by
      have hd1 := hasDerivAt_re_slice s θ ((pd_contDiff 1 hu_cd).differentiable (by simp) _)
      have hd2 := hasDerivAt_re_slice s θ ((pd_contDiff I hu_cd).differentiable (by simp) _)
      have hdu := hasDerivAt_re_slice s θ (hu_cd.differentiable (by simp) _)
      have hcomb := (((hd1.pow 2).sub (hd2.pow 2)).add ((hdu.const_mul 2).exp)).const_mul (1 / 2)
      refine hcomb.congr_deriv ?_
      have hpde := hu_pde ((s : ℂ) + (θ : ℂ) * I)
      rw [complexLaplacian_eq_pd hu_cd] at hpde
      simp only [eInt']
      linear_combination pd 1 u ((s : ℂ) + (θ : ℂ) * I) * hpde
    have hdP := hasDerivAt_intervalIntegral_of_continuous (a := 0) (b := 2 * Real.pi)
      (x₀ := t) zero_lt_one (fun s _ ↦ (hF_cont s).continuousOn) hF'_cont.continuousOn
      (fun s _ θ _ ↦ hderiv_pt s θ)
    have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), eInt' t θ = 0 := by
      let G : ℝ → ℝ := fun θ ↦ -(pd 1 u ((t : ℂ) + (θ : ℂ) * I) * pd I u ((t : ℂ) + (θ : ℂ) * I))
      have hG_deriv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt G (eInt' t θ) θ := fun θ _ ↦ by
        have hd1 := hasDerivAt_im_slice t θ ((pd_contDiff 1 hu_cd).differentiable (by simp) _)
        have hd2 := hasDerivAt_im_slice t θ ((pd_contDiff I hu_cd).differentiable (by simp) _)
        refine (hd1.mul hd2).neg.congr_deriv ?_
        rw [← pd_comm 1 I hu_cd]; simp only [eInt']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
        ((hF'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
          0 (2 * Real.pi))]
      have hp1 : pd 1 u ((t : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I) = pd 1 u (t : ℂ) := by
        simpa [add_assoc] using pd_periodic 1 hu_per (t : ℂ)
      have hp2 : pd I u ((t : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I) = pd I u (t : ℂ) := by
        simpa [add_assoc] using pd_periodic I hu_per (t : ℂ)
      simp only [G, Complex.ofReal_zero, zero_mul, add_zero]
      rw [hp1, hp2]; ring
    rwa [hzero] at hdP
  have hP_const : ∀ t : ℝ, P t = P 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hP_deriv s).differentiableAt) (fun s ↦ (hP_deriv s).deriv)
      t 0
  have hP_eq : ∀ (c : ℝ),
      (∀ η > 0, ∃ t : ℝ, ∀ θ : ℝ,
        |pd 1 u ((t : ℂ) + (θ : ℂ) * I) - c| ≤ η ∧
        |pd I u ((t : ℂ) + (θ : ℂ) * I)| ≤ η ∧
        Real.exp (2 * u ((t : ℂ) + (θ : ℂ) * I)) ≤ η) →
      P 0 = Real.pi * c ^ 2 := fun c hlim ↦ by
    apply eq_of_forall_dist_le
    intro ε hε
    let δ := ε / (2 * Real.pi)
    have hδ : 0 < δ := by positivity
    let η := min 1 (δ / (2 * |c| + 3))
    obtain ⟨t, ht⟩ := hlim η (lt_min zero_lt_one (by positivity))
    rw [← hP_const t, Real.dist_eq]
    have hconst_int : Real.pi * c ^ 2 = ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 / 2) * c ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    simp only [P]
    rw [hconst_int, ← intervalIntegral.integral_sub
      ((hF_cont t).intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun θ ↦ eInt t θ - (1 / 2) * c ^ 2) (a := 0) (b := 2 * Real.pi)
      (C := δ) fun θ _ ↦ by
        rw [Real.norm_eq_abs]
        have h1 := ht θ
        have hη1 : η ≤ 1 := min_le_left _ _
        have hη_nn : 0 ≤ η := le_min zero_le_one (div_nonneg hδ.le (by positivity))
        have hη2 : η * (2 * |c| + 3) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        have hsq1 : |pd 1 u ((t : ℂ) + (θ : ℂ) * I) ^ 2 - c ^ 2| ≤ η * (2 * |c| + 1) := by
          rw [show pd 1 u ((t : ℂ) + (θ : ℂ) * I) ^ 2 - c ^ 2 =
            (pd 1 u ((t : ℂ) + (θ : ℂ) * I) - c) * (pd 1 u ((t : ℂ) + (θ : ℂ) * I) + c) by ring,
            abs_mul]
          have hsum : |pd 1 u ((t : ℂ) + (θ : ℂ) * I) + c| ≤ 2 * |c| + 1 := by
            have h2c : |(2 : ℝ) * c| = 2 * |c| := by rw [abs_mul, abs_of_pos two_pos]
            have hadd := abs_add_le (pd 1 u ((t : ℂ) + (θ : ℂ) * I) - c) (2 * c)
            rw [show (pd 1 u ((t : ℂ) + (θ : ℂ) * I) - c) + 2 * c =
              pd 1 u ((t : ℂ) + (θ : ℂ) * I) + c by ring, h2c] at hadd
            linarith [h1.1, hη1]
          exact mul_le_mul h1.1 hsum (abs_nonneg _) hη_nn
        have hsq2 : pd I u ((t : ℂ) + (θ : ℂ) * I) ^ 2 ≤ η := by
          have := abs_le.mp h1.2.1; nlinarith [hη1, hη_nn]
        have hrew : eInt t θ - (1 / 2) * c ^ 2 =
            (1 / 2) * ((pd 1 u ((t : ℂ) + (θ : ℂ) * I) ^ 2 - c ^ 2) -
              pd I u ((t : ℂ) + (θ : ℂ) * I) ^ 2 +
              Real.exp (2 * u ((t : ℂ) + (θ : ℂ) * I))) := by simp only [eInt]; ring
        rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have htri : |(pd 1 u ((t : ℂ) + (θ : ℂ) * I) ^ 2 - c ^ 2) -
            pd I u ((t : ℂ) + (θ : ℂ) * I) ^ 2 +
            Real.exp (2 * u ((t : ℂ) + (θ : ℂ) * I))| ≤
            |pd 1 u ((t : ℂ) + (θ : ℂ) * I) ^ 2 - c ^ 2| +
            pd I u ((t : ℂ) + (θ : ℂ) * I) ^ 2 +
            Real.exp (2 * u ((t : ℂ) + (θ : ℂ) * I)) := by
          have ha := abs_add_le
            ((pd 1 u ((t : ℂ) + (θ : ℂ) * I) ^ 2 - c ^ 2) - pd I u ((t : ℂ) + (θ : ℂ) * I) ^ 2)
            (Real.exp (2 * u ((t : ℂ) + (θ : ℂ) * I)))
          have hb := abs_sub (pd 1 u ((t : ℂ) + (θ : ℂ) * I) ^ 2 - c ^ 2)
            (pd I u ((t : ℂ) + (θ : ℂ) * I) ^ 2)
          rw [abs_of_pos (Real.exp_pos _)] at ha
          rw [abs_of_nonneg (sq_nonneg (pd I u ((t : ℂ) + (θ : ℂ) * I)))] at hb
          linarith
        have hdist : η * (2 * |c| + 1) + 2 * η = η * (2 * |c| + 3) := by ring
        linarith [h1.2.2, hη2, hδ]
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (mul_pos two_pos Real.pi_pos)] at hnorm
    calc |∫ θ in (0 : ℝ)..(2 * Real.pi), (eInt t θ - (1 / 2) * c ^ 2)|
        ≤ δ * (2 * Real.pi) := hnorm
      _ = ε := div_mul_cancel₀ ε (mul_pos two_pos Real.pi_pos).ne'
  have hP1 : P 0 = Real.pi * α₁ ^ 2 := hP_eq α₁ fun η hη ↦ by
    obtain ⟨T, hT⟩ := hdec_neg η hη
    exact ⟨T, fun θ ↦ let h := hT ((T : ℂ) + (θ : ℂ) * I) (by simp); ⟨h.1, h.2.1, h.2.2.1⟩⟩
  have hP2 : P 0 = Real.pi * (-α₂) ^ 2 := hP_eq (-α₂) fun η hη ↦ by
    obtain ⟨T, hT⟩ := hdec_pos η hη
    exact ⟨T, fun θ ↦ by
      have h := hT ((T : ℂ) + (θ : ℂ) * I) (by simp)
      exact ⟨by simpa [pd, sub_neg_eq_add] using h.1, h.2.1, h.2.2.1⟩⟩
  have hsq_eq : α₁ ^ 2 = α₂ ^ 2 := by
    have := mul_left_cancel₀ Real.pi_ne_zero (hP1.symm.trans hP2)
    simpa using this
  have hα_eq : α₁ = α₂ := by nlinarith
  linarith

/-- Non-existence of spherical teardrops: a constant-curvature `+1` spherical cone metric on
`OnePoint ℂ` cannot have a single conical singularity (if its divisor is supported in `{p₀}`,
then its divisor is `0`). -/
theorem no_spherical_teardrop (g : ConeSphericalMetric) (p₀ : OnePoint ℂ)
    (hsupp : (g.divisor.support : Set (OnePoint ℂ)) ⊆ {p₀}) :
    g.divisor = 0 := by
  obtain ⟨p₁, hp₁⟩ : ∃ p₁ : OnePoint ℂ, p₀ ≠ p₁ := by
    cases p₀ with
    | infty => exact ⟨((0 : ℂ) : OnePoint ℂ), (OnePoint.coe_ne_infty 0).symm⟩
    | coe _ => exact ⟨∞, OnePoint.coe_ne_infty _⟩
  let A := mobiusOfTwoPoints hp₁
  have hsuppA : ((g.pullback A).divisor.support : Set (OnePoint ℂ)) ⊆
      {((0 : ℂ) : OnePoint ℂ), ∞} := by
    intro x hx
    rw [Finset.mem_coe, g.divisor_pullback, mem_support_pullbackDivisor_iff] at hx
    have hAx : A • x = p₀ := by simpa using hsupp hx
    have hx0 : x = ((0 : ℂ) : OnePoint ℂ) :=
      (MulAction.injective A) (by dsimp only; rw [hAx, mobiusOfTwoPoints_smul_zero])
    exact Or.inl hx0
  have heq := troyanov_equal_cone_angles (g.pullback A) hsuppA
  rw [g.divisor_pullback_apply, g.divisor_pullback_apply,
    mobiusOfTwoPoints_smul_zero, mobiusOfTwoPoints_smul_infty] at heq
  have hp1_zero : g.divisor p₁ = 0 := by
    by_contra hne
    exact hp₁.symm (by simpa using hsupp (Finsupp.mem_support_iff.mpr hne))
  ext x
  by_cases hx : x = p₀
  · subst hx; rw [heq, hp1_zero]; rfl
  · by_contra hne
    exact hx (by simpa using hsupp (Finsupp.mem_support_iff.mpr (by simpa using hne)))

end SphericalConeGeometry
