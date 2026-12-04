module

public import PaperLib.Analysis.PDE.Carleman
public import PaperLib.Analysis.PrimitiveEquations.StratifiedEnergy.Defs

import PaperLib.Analysis.PrimitiveEquations.HydrostaticKinematics.Convective
import PaperLib.Analysis.PrimitiveEquations.HydrostaticKinematics.Diagnostic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Coupled Energy Dissipation and Monotonicity for Rotating Stratified Primitive Equations

This module proves the exact Lorenz coupled kinetic–available potential energy dissipation identity
and monotonicity law for smooth, horizontally compactly supported classical solutions of the
rotating stratified primitive equations on a cylindrical slab $\Omega_h \times [a, b]$.

Coupling the hydrostatic momentum balance with a stably stratified buoyancy evolution ($N \ne 0$)
under rigid-lid and homogeneous Neumann vertical boundary conditions produces four exact energetic
cancellations:

* self-advection of velocity and buoyancy vanish by three-dimensional hydrostatic convective
  skew-symmetry (`hydrostaticConvectiveForm_self_eq_zero`);
* variable-parameter Coriolis acceleration $f_{\mathrm{cor}}(x)\,J(v(t, x, z))$ performs zero
  pointwise work for every skew-symmetric rotation operator $J$ without any regularity hypothesis
  on $f_{\mathrm{cor}}$;
* horizontal hydrostatic pressure-gradient work converts into vertical buoyancy flux
  (`setIntegral_inner_gradient_hydrostaticPressure_eq`) and cancels the stratification restoring
  transfer $N^2 W_a[v]\,\rho$ scaled by $N^{-2}$;
* horizontal and vertical diffusion integrate by parts without boundary terms into negative-definite
  Hilbert–Schmidt and gradient Dirichlet dissipation integrals.

## Main declarations

* `PDE.hasDerivAt_totalStratifiedEnergy`, `PDE.deriv_totalStratifiedEnergy`: exact Lorenz coupled
  kinetic–available potential energy dissipation identity along any orthonormal basis of $E_h$.
* `PDE.antitoneOn_totalStratifiedEnergy`: energy nonincreasing monotonicity on $[t_0, t_1]$ when
  $\nu_h, \nu_z, \kappa_h, \kappa_z \ge 0$.
-/

public section

noncomputable section

namespace PDE

open Filter InnerProductSpace Laplacian _root_.MeasureTheory Set TauCeti.PDE
open scoped Gradient InnerProductSpace Topology

/-! ### Coupled kinetic–available potential energy dissipation and monotonicity -/

section DissipationHelpers

private lemma setIntegral_five_combo {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    {f₁ f₂ f₃ f₄ f₅ : α → ℝ} (c₃ c₄ c₅ : ℝ)
    (h₁ : IntegrableOn f₁ S μ) (h₂ : IntegrableOn f₂ S μ) (h₃ : IntegrableOn f₃ S μ)
    (h₄ : IntegrableOn f₄ S μ) (h₅ : IntegrableOn f₅ S μ) :
    ∫ x in S, (-f₁ x - f₂ x + c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x) ∂μ =
      -(∫ x in S, f₁ x ∂μ) - (∫ x in S, f₂ x ∂μ) + c₃ * (∫ x in S, f₃ x ∂μ) +
        c₄ * (∫ x in S, f₄ x ∂μ) + c₅ * (∫ x in S, f₅ x ∂μ) := by
  have h12 : IntegrableOn (fun x ↦ -f₁ x - f₂ x) S μ := h₁.neg.sub h₂
  have h123 : IntegrableOn (fun x ↦ -f₁ x - f₂ x + c₃ * f₃ x) S μ := h12.add (h₃.const_mul c₃)
  have h1234 : IntegrableOn (fun x ↦ -f₁ x - f₂ x + c₃ * f₃ x + c₄ * f₄ x) S μ :=
    h123.add (h₄.const_mul c₄)
  have hsub : (∫ a in S, (-f₁ a - f₂ a) ∂μ) = -(∫ x in S, f₁ x ∂μ) - ∫ x in S, f₂ x ∂μ := by
    change (∫ a in S, ((-f₁) a - f₂ a) ∂μ) = _
    rw [integral_sub h₁.neg h₂]
    change (∫ a in S, (-f₁ a) ∂μ) - (∫ a in S, f₂ a ∂μ) = _
    rw [integral_neg]
  rw [integral_add h1234 (h₅.const_mul c₅), integral_add h123 (h₄.const_mul c₄),
    integral_add h12 (h₃.const_mul c₃), hsub,
    integral_const_mul, integral_const_mul, integral_const_mul]

private lemma integrableOn_Icc_slice {Eₕ : Type*} [TopologicalSpace Eₕ] {a b : ℝ}
    {H : Eₕ → ℝ → ℝ} (hH : Continuous H.uncurry) (x : Eₕ) :
    IntegrableOn (H x) (Icc a b) :=
  (hH.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc

private lemma hasDerivAt_half_slab_norm_sq {Eₕ F : Type*}
    [NormedAddCommGroup Eₕ] [NormedSpace ℝ Eₕ] [MeasurableSpace Eₕ] [BorelSpace Eₕ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μₕ : Measure Eₕ} [IsFiniteMeasureOnCompacts μₕ] [SFinite μₕ]
    {Ωₕ K : Set Eₕ} {a b : ℝ} {u : ℝ → Eₕ → ℝ → F}
    (hu : ContDiff ℝ 1 (fun q : ℝ × Eₕ × ℝ ↦ u q.1 q.2.1 q.2.2))
    (hK : IsCompact K) (hKΩ : K ⊆ Ωₕ)
    (huK : ∀ s, ∀ x ∉ K, ∀ z ∈ Icc a b, u s x z = 0) (t : ℝ) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∫ x in Ωₕ, (∫ z in Icc a b, ‖u s x z‖ ^ 2) ∂μₕ)
      (∫ x in Ωₕ, (∫ z in Icc a b, ⟪deriv (fun s ↦ u s x z) t, u t x z⟫_ℝ) ∂μₕ) t := by
  let S : Set (Eₕ × ℝ) := K ×ˢ Icc a b
  have hS_comp : IsCompact S := hK.prod isCompact_Icc
  let ν : Measure (Eₕ × ℝ) := (μₕ.prod volume).restrict S
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hS_comp.measure_lt_top.ne
  let f : ℝ → Eₕ × ℝ → ℝ := fun s p ↦ (1 / 2 : ℝ) * ‖u s p.1 p.2‖ ^ 2
  let f' : ℝ → Eₕ × ℝ → ℝ := fun s p ↦ ⟪deriv (fun r ↦ u r p.1 p.2) s, u s p.1 p.2⟫_ℝ
  have hf_cont : Continuous f.uncurry :=
    continuous_const.mul ((hu.continuous.norm).pow 2)
  have hf'_cont : Continuous f'.uncurry := by
    have hcomp : ContDiff ℝ 1 (Function.uncurry fun q : ℝ × (Eₕ × ℝ) ↦ fun r : ℝ ↦
        u r q.2.1 q.2.2) :=
      hu.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact ((Continuous.fderiv_one hcomp continuous_fst).clm_apply continuous_const).inner
      hu.continuous
  obtain ⟨B, hB⟩ := ((isCompact_closedBall t 1).prod hS_comp).exists_bound_of_continuousOn
    hf'_cont.continuousOn
  have h_diff : ∀ p : Eₕ × ℝ, ∀ s : ℝ, HasDerivAt (fun r ↦ f r p) (f' s p) s := fun p s ↦ by
    have hus : DifferentiableAt ℝ (fun r ↦ u r p.1 p.2) s :=
      ((hu.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero) s
    refine (hus.hasDerivAt.norm_sq.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    dsimp only [f']
    rw [real_inner_comm]
    ring
  have hd_prod : HasDerivAt (fun s ↦ ∫ p, f s p ∂ν) (∫ p, f' t p ∂ν) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := f) (F' := f')
      (bound := fun _ ↦ B) (Metric.closedBall_mem_nhds t zero_lt_one) ?_ ?_ ?_ ?_
      (integrable_const B) ?_).2
    · exact Filter.Eventually.of_forall fun s ↦
        (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact (hf_cont.comp (continuous_const.prodMk continuous_id)
        ).continuousOn.integrableOn_compact hS_comp
    · exact (hf'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · rw [ae_restrict_iff' (hK.measurableSet.prod measurableSet_Icc)]
      exact Filter.Eventually.of_forall fun p hpS s hsB ↦ hB (s, p) ⟨hsB, hpS⟩
    · exact Filter.Eventually.of_forall fun p s _ ↦ h_diff p s
  have hlhs_eq : (fun s ↦ (1 / 2 : ℝ) * ∫ x in Ωₕ, (∫ z in Icc a b, ‖u s x z‖ ^ 2) ∂μₕ) =
      fun s ↦ ∫ p, f s p ∂ν := by
    ext s
    have hslice0 : ∀ x ∉ K, ∫ z in Icc a b, ‖u s x z‖ ^ 2 = 0 := fun x hxK ↦
      setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by simp [huK s x hxK z hz]
    have hΩK : (∫ x in Ωₕ, (∫ z in Icc a b, ‖u s x z‖ ^ 2) ∂μₕ) =
        ∫ x in K, (∫ z in Icc a b, ‖u s x z‖ ^ 2) ∂μₕ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hxΩ ↦ hslice0 x fun hxK ↦ hxΩ (hKΩ hxK)),
        setIntegral_eq_integral_of_forall_compl_eq_zero hslice0]
    have hint_s : IntegrableOn (f s) S (μₕ.prod volume) :=
      (hf_cont.comp (continuous_const.prodMk continuous_id)
        ).continuousOn.integrableOn_compact hS_comp
    change (1 / 2 : ℝ) * ∫ x in Ωₕ, (∫ z in Icc a b, ‖u s x z‖ ^ 2) ∂μₕ =
      ∫ p in S, f s p ∂(μₕ.prod volume)
    rw [hΩK, setIntegral_prod (f s) hint_s]
    simp_rw [f, integral_const_mul]
  have hrhs_eq : (∫ p, f' t p ∂ν) =
      ∫ x in Ωₕ, (∫ z in Icc a b, ⟪deriv (fun s ↦ u s x z) t, u t x z⟫_ℝ) ∂μₕ := by
    have hint_g : IntegrableOn (f' t) S (μₕ.prod volume) :=
      (hf'_cont.comp (continuous_const.prodMk continuous_id)
        ).continuousOn.integrableOn_compact hS_comp
    change (∫ p in S, f' t p ∂(μₕ.prod volume)) = _
    rw [setIntegral_prod (f' t) hint_g]
    have hslice0 : ∀ x ∉ K, ∫ z in Icc a b, f' t (x, z) = 0 := fun x hxK ↦
      setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by simp [f', huK t x hxK z hz]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hslice0,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hxΩ ↦ hslice0 x fun hxK ↦ hxΩ (hKΩ hxK))]
  rw [hlhs_eq, ← hrhs_eq]
  exact hd_prod

private lemma setIntegral_inner_laplacian_self_eq_neg_sum
    {Eₕ F : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ]
    [FiniteDimensional ℝ Eₕ] [MeasurableSpace Eₕ] [BorelSpace Eₕ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μₕ : Measure Eₕ} [μₕ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (bE : OrthonormalBasis ι ℝ Eₕ)
    {Ωₕ K : Set Eₕ} {w : Eₕ → F}
    (hw : ContDiff ℝ 2 w) (hK : IsCompact K) (hKΩ : K ⊆ Ωₕ) (hwK : ∀ x ∉ K, w x = 0) :
    ∫ x in Ωₕ, ⟪Δ w x, w x⟫_ℝ ∂μₕ = -∫ x in Ωₕ, (∑ i, ‖fderiv ℝ w x (bE i)‖ ^ 2) ∂μₕ := by
  have hwc : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
      by_contra hxK; exact hx (hwK x hxK)
  have hint_zero : ∫ x, Δ (fun x ↦ ‖w x‖ ^ 2) x ∂μₕ = 0 :=
    TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport (hw.norm_sq ℝ)
      (hwc.norm.comp_left (g := (· ^ 2)) (by simp))
  have hpt : ∀ x, Δ (fun y ↦ ‖w y‖ ^ 2) x =
      2 * (∑ i, ‖fderiv ℝ w x (bE i)‖ ^ 2) + 2 * ⟪Δ w x, w x⟫_ℝ := fun x ↦ by
    rw [real_inner_comm]
    exact hw.contDiffAt.laplacian_norm_sq bE
  have h1_van : ∀ x ∉ K, ∑ i, ‖fderiv ℝ w x (bE i)‖ ^ 2 = 0 := fun x hxK ↦ by
    have hev : w =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦ hwK y hy
    simp [hev.fderiv_eq]
  have h2_van : ∀ x ∉ K, ⟪Δ w x, w x⟫_ℝ = 0 := fun x hxK ↦ by simp [hwK x hxK]
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have h1_cont : Continuous (fun x ↦ ∑ i, ‖fderiv ℝ w x (bE i)‖ ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (((hw1.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm).pow 2
  have h1_int : Integrable (fun x ↦ ∑ i, ‖fderiv ℝ w x (bE i)‖ ^ 2) μₕ :=
    h1_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
        by_contra hxK; exact hx (h1_van x hxK))
  have h2_int : Integrable (fun x ↦ ⟪Δ w x, w x⟫_ℝ) μₕ :=
    (hw.continuous_laplacian.inner hw.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
        by_contra hxK; exact hx (h2_van x hxK))
  simp_rw [hpt] at hint_zero
  rw [integral_add (h1_int.const_mul 2) (h2_int.const_mul 2),
    integral_const_mul, integral_const_mul] at hint_zero
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hxΩ ↦ h2_van x fun hxK ↦ hxΩ (hKΩ hxK)),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hxΩ ↦ h1_van x fun hxK ↦ hxΩ (hKΩ hxK))]
  linarith

private lemma setIntegral_inner_deriv_deriv_self_eq_neg {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a b : ℝ} (hab : a < b)
    {g : ℝ → F} (hg : ContDiff ℝ 2 g) (hga : deriv g a = 0) (hgb : deriv g b = 0) :
    ∫ z in Icc a b, ⟪deriv (deriv g) z, g z⟫_ℝ = -∫ z in Icc a b, ‖deriv g z‖ ^ 2 := by
  have hg1 : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hg2_cont : Continuous (deriv (deriv g)) := hg1.continuous_deriv_one
  have hg0 : Differentiable ℝ g := (hg.of_le (by norm_num)).differentiable one_ne_zero
  have hP_deriv : ∀ z ∈ uIcc a b,
      HasDerivAt (fun r ↦ ⟪deriv g r, g r⟫_ℝ) (⟪deriv (deriv g) z, g z⟫_ℝ + ‖deriv g z‖ ^ 2) z := by
    intro z _
    have hin := (hg1.differentiable one_ne_zero z).hasDerivAt.inner ℝ (hg0 z).hasDerivAt
    rwa [real_inner_self_eq_norm_sq, add_comm] at hin
  have h_a_cont : Continuous (fun z ↦ ⟪deriv (deriv g) z, g z⟫_ℝ) := hg2_cont.inner hg.continuous
  have h_b_cont : Continuous (fun z ↦ ‖deriv g z‖ ^ 2) := hg1.continuous.norm.pow 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv
    ((h_a_cont.add h_b_cont).intervalIntegrable a b)
  have hsub0 : ⟪deriv g b, g b⟫_ℝ - ⟪deriv g a, g a⟫_ℝ = 0 := by
    rw [hgb, hga, inner_zero_left, inner_zero_left, sub_self]
  have hivl_eq : (∫ z in a..b, (⟪deriv (deriv g) z, g z⟫_ℝ + ‖deriv g z‖ ^ 2)) =
      (∫ z in Icc a b, ⟪deriv (deriv g) z, g z⟫_ℝ) + ∫ z in Icc a b, ‖deriv g z‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    exact integral_add h_a_cont.continuousOn.integrableOn_Icc h_b_cont.continuousOn.integrableOn_Icc
  rw [hsub0, hivl_eq] at hftc
  linarith

private lemma continuous_laplacian_horiz {Eₕ F : Type*} [NormedAddCommGroup Eₕ]
    [InnerProductSpace ℝ Eₕ] [FiniteDimensional ℝ Eₕ]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Eₕ → ℝ → F} (hw : ContDiff ℝ 2 w.uncurry) :
    Continuous (fun p : Eₕ × ℝ ↦ Δ (fun y ↦ w y p.2) p.1) := by
  let b := stdOrthonormalBasis ℝ Eₕ
  have hd1 : ContDiff ℝ 1 (fun p : Eₕ × ℝ ↦ fderiv ℝ (fun y ↦ w y p.2) p.1) := by
    have h := (hw.contDiffOn (s := univ ×ˢ univ)).fderiv_left isOpen_univ (n := 1)
    rwa [univ_prod_univ, contDiffOn_univ] at h
  have hd2_i : ∀ i, Continuous (fun p : Eₕ × ℝ ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ w x p.2) y (b i)) p.1 (b i)) := fun i ↦ by
    let gi : Eₕ → ℝ → F := fun x z ↦ fderiv ℝ (fun y ↦ w y z) x (b i)
    have hgi : ContDiff ℝ 1 gi.uncurry := hd1.clm_apply contDiff_const
    have h := (hgi.contDiffOn (s := univ ×ˢ univ)).fderiv_left isOpen_univ (n := 0)
    rw [univ_prod_univ, contDiffOn_univ] at h
    exact h.continuous.clm_apply continuous_const
  refine (continuous_finsetSum Finset.univ fun i _ ↦ hd2_i i).congr fun p ↦ ?_
  have hwz : ContDiff ℝ 2 (fun y ↦ w y p.2) := hw.comp (contDiff_id.prodMk contDiff_const)
  exact (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hwz.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p.1)).symm

private lemma continuous_deriv_deriv_vert {Eₕ F : Type*} [NormedAddCommGroup Eₕ]
    [NormedSpace ℝ Eₕ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Eₕ → ℝ → F} (hw : ContDiff ℝ 2 w.uncurry) :
    Continuous (fun p : Eₕ × ℝ ↦ deriv (deriv (w p.1)) p.2) := by
  let sw : ℝ → Eₕ → F := fun z x ↦ w x z
  have hsw : ContDiff ℝ 2 sw.uncurry := hw.comp (contDiff_snd.prodMk contDiff_fst)
  have hf1 : ContDiff ℝ 1 (fun q : ℝ × Eₕ ↦ fderiv ℝ (fun z ↦ w q.2 z) q.1 (1 : ℝ)) := by
    have h := (hsw.contDiffOn (s := univ ×ˢ univ)).fderiv_left isOpen_univ (n := 1)
    rw [univ_prod_univ, contDiffOn_univ] at h
    exact h.clm_apply contDiff_const
  have hfun1 : (fun q : ℝ × Eₕ ↦ deriv (w q.2) q.1) =
      fun q : ℝ × Eₕ ↦ fderiv ℝ (fun z ↦ w q.2 z) q.1 (1 : ℝ) := funext fun _ ↦ by simp
  have hd1 : ContDiff ℝ 1 (fun q : ℝ × Eₕ ↦ deriv (w q.2) q.1) := hfun1 ▸ hf1
  let d1w : ℝ → Eₕ → F := fun z x ↦ deriv (w x) z
  have hd1w : ContDiff ℝ 1 d1w.uncurry := hd1
  have hf2 : Continuous (fun q : ℝ × Eₕ ↦ fderiv ℝ (fun z ↦ deriv (w q.2) z) q.1 (1 : ℝ)) := by
    have h := (hd1w.contDiffOn (s := univ ×ˢ univ)).fderiv_left isOpen_univ (n := 0)
    rw [univ_prod_univ, contDiffOn_univ] at h
    exact h.continuous.clm_apply continuous_const
  have hfun2 : (fun q : ℝ × Eₕ ↦ deriv (deriv (w q.2)) q.1) =
      fun q : ℝ × Eₕ ↦ fderiv ℝ (fun z ↦ deriv (w q.2) z) q.1 (1 : ℝ) := funext fun _ ↦ by simp
  exact (hfun2 ▸ hf2).comp (continuous_snd.prodMk continuous_fst)

private lemma continuous_gradient_hydrostaticPressure_uncurry
    {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ] [CompleteSpace Eₕ]
    (b : ℝ) {pₛ : Eₕ → ℝ} {ρ : Eₕ → ℝ → ℝ}
    (hpₛ : ContDiff ℝ 1 pₛ) (hρ : ContDiff ℝ 1 ρ.uncurry) :
    Continuous fun p : Eₕ × ℝ ↦ ∇ (fun y ↦ hydrostaticPressure b pₛ ρ y p.2) p.1 := by
  have hps_cont : Continuous fun p : Eₕ × ℝ ↦ ∇ pₛ p.1 :=
    ((toDual ℝ Eₕ).symm.continuous.comp (hpₛ.continuous_fderiv one_ne_zero)).comp continuous_fst
  let Q : (Eₕ × ℝ) → ℝ → Eₕ := fun p ζ ↦ ∇ (fun y ↦ ρ y ζ) p.1
  have hQ : Continuous Q.uncurry :=
    ((toDual ℝ Eₕ).symm.continuous.comp (continuous_fderiv_horiz hρ)).comp
      (continuous_fst.fst.prodMk continuous_snd)
  have hbc_cont : Continuous fun p : Eₕ × ℝ ↦ -(∫ ζ in b..p.2, Q p ζ) :=
    continuous_neg.comp
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hQ continuous_snd)
  refine (hps_cont.add hbc_cont).congr fun p ↦ ?_
  change ∇ pₛ p.1 + (-(∫ ζ in b..p.2, ∇ (fun y ↦ ρ y ζ) p.1)) =
    ∇ (fun y ↦ hydrostaticPressure b pₛ ρ y p.2) p.1
  rw [gradient_hydrostaticPressure_eq hpₛ hρ p.1 p.2, intervalIntegral.integral_symm b p.2]

private lemma slab_inner_laplacian_self_eq_neg_sum
    {Eₕ F : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ]
    [FiniteDimensional ℝ Eₕ] [MeasurableSpace Eₕ] [BorelSpace Eₕ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μₕ : Measure Eₕ} [μₕ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (bE : OrthonormalBasis ι ℝ Eₕ)
    {Ωₕ K : Set Eₕ} {a b : ℝ} {w : Eₕ → ℝ → F}
    (hw : ContDiff ℝ 2 w.uncurry) (hK : IsCompact K) (hKΩ : K ⊆ Ωₕ)
    (hwK : ∀ x ∉ K, ∀ z ∈ Icc a b, w x z = 0) :
    ∫ x in Ωₕ, (∫ z in Icc a b, ⟪Δ (fun y ↦ w y z) x, w x z⟫_ℝ) ∂μₕ =
      -∫ x in Ωₕ, (∫ z in Icc a b, ∑ i, ‖fderiv ℝ (fun y ↦ w y z) x (bE i)‖ ^ 2) ∂μₕ := by
  let L : Eₕ → ℝ → ℝ := fun x z ↦ ⟪Δ (fun y ↦ w y z) x, w x z⟫_ℝ
  let R : Eₕ → ℝ → ℝ := fun x z ↦ ∑ i, ‖fderiv ℝ (fun y ↦ w y z) x (bE i)‖ ^ 2
  have hL_cont : Continuous L.uncurry := (continuous_laplacian_horiz hw).inner hw.continuous
  have hR_cont : Continuous R.uncurry :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (((continuous_fderiv_horiz (hw.of_le (by norm_num))).clm_apply
        continuous_const).norm).pow 2
  have hL_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, L x z = 0 :=
    fun x hxK z hz ↦ by simp [L, hwK x hxK z hz]
  have hR_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, R x z = 0 := fun x hxK z hz ↦ by
    have hev : (fun y ↦ w y z) =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦ hwK y hy z hz
    simp [R, hev.fderiv_eq]
  rw [setIntegral_swap_slab L hK hKΩ hL_cont hL_supp,
    setIntegral_swap_slab R hK hKΩ hR_cont hR_supp, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Icc fun z hz ↦ ?_
  have hwz : ContDiff ℝ 2 (fun y ↦ w y z) := hw.comp (contDiff_id.prodMk contDiff_const)
  exact setIntegral_inner_laplacian_self_eq_neg_sum bE hwz hK hKΩ fun x hxK ↦ hwK x hxK z hz

end DissipationHelpers

section EnergyDissipationTheorem

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ]
  [FiniteDimensional ℝ Eₕ] [MeasurableSpace Eₕ] [BorelSpace Eₕ]

/-- Coupled Lorenz kinetic–available potential energy dissipation identity along any orthonormal
basis `bE` of $E_h$: for $a < b$, skew-symmetric $J : E_h \to E_h$, open $\Omega_h \subseteq E_h$,
$N \ne 0$, and a classical solution $(v, p_s, \rho)$ of the rotating stratified primitive equations
on $I \times \Omega_h \times [a, b]$ with $C^2$ joint regularity of $(v, \rho)$, $C^1$ joint
regularity of $p_s$, and uniform horizontal compact support inside $K \subseteq \Omega_h$ across
$z \in [a, b]$, at every $t \in I$ the total energy $\mathcal{E}_{N, \Omega_h}(v, \rho)$ is
differentiable at $t$ with derivative
\begin{align*}
  \frac{d}{dt}\,\mathcal{E}_{N, \Omega_h}(v, \rho)(t)
  &= -\nu_h \int_{\Omega_h} \Bigl(\int_{[a, b]}
       \sum_i \|D_h(v(t, \cdot, z))(x)(b_i)\|^2\,dz\Bigr)\,d\mu_h(x) \\
  &\quad -\nu_z \int_{\Omega_h} \Bigl(\int_{[a, b]}
       \|\partial_z(v(t, x, \cdot))(z)\|^2\,dz\Bigr)\,d\mu_h(x) \\
  &\quad -\frac{\kappa_h}{N^2} \int_{\Omega_h} \Bigl(\int_{[a, b]}
       \|\nabla_h(\rho(t, \cdot, z))(x)\|^2\,dz\Bigr)\,d\mu_h(x) \\
  &\quad -\frac{\kappa_z}{N^2} \int_{\Omega_h} \Bigl(\int_{[a, b]}
       \bigl(\partial_z(\rho(t, x, \cdot))(z)\bigr)^2\,dz\Bigr)\,d\mu_h(x).
\end{align*}
No regularity hypothesis on the Coriolis profile $f_{\mathrm{cor}}$ is needed. -/
theorem hasDerivAt_totalStratifiedEnergy
    (μₕ : Measure Eₕ) [μₕ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (bE : OrthonormalBasis ι ℝ Eₕ)
    {νₕ νz κₕ κz N : ℝ} {fCor : Eₕ → ℝ} {J : Eₕ →ₗ[ℝ] Eₕ}
    {I : Set ℝ} {Ωₕ : Set Eₕ} {a b : ℝ}
    {v : ℝ → Eₕ → ℝ → Eₕ} {pₛ : ℝ → Eₕ → ℝ} {ρ : ℝ → Eₕ → ℝ → ℝ}
    (hab : a < b) (hJ : J.IsSkewSymmetric) (hΩ : IsOpen Ωₕ) (hN : N ≠ 0)
    (hsol : IsClassicalRotatingStratifiedPEOn νₕ νz κₕ κz N fCor J I Ωₕ a b v pₛ ρ)
    (hv_cd : ContDiff ℝ 2 (fun q : ℝ × Eₕ × ℝ ↦ v q.1 q.2.1 q.2.2))
    (hρ_cd : ContDiff ℝ 2 (fun q : ℝ × Eₕ × ℝ ↦ ρ q.1 q.2.1 q.2.2))
    (hpₛ_cd : ContDiff ℝ 1 (fun q : ℝ × Eₕ ↦ pₛ q.1 q.2))
    (hsupp : ∃ K : Set Eₕ, IsCompact K ∧ K ⊆ Ωₕ ∧
      ∀ s, ∀ x ∉ K, ∀ z ∈ Icc a b, v s x z = 0 ∧ ρ s x z = 0)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (totalStratifiedEnergy μₕ Ωₕ a b N v ρ)
      (-νₕ * (∫ x in Ωₕ, (∫ z in Icc a b,
          ∑ i, ‖fderiv ℝ (fun y ↦ v t y z) x (bE i)‖ ^ 2) ∂μₕ) -
        νz * (∫ x in Ωₕ, (∫ z in Icc a b, ‖deriv (v t x) z‖ ^ 2) ∂μₕ) -
        (κₕ / N ^ 2) * (∫ x in Ωₕ, (∫ z in Icc a b, ‖∇ (fun y ↦ ρ t y z) x‖ ^ 2) ∂μₕ) -
        (κz / N ^ 2) * (∫ x in Ωₕ, (∫ z in Icc a b, deriv (ρ t x) z ^ 2) ∂μₕ)) t := by
  obtain ⟨K, hK, hKΩ, hKsupp⟩ := hsupp
  have hvK : ∀ s, ∀ x ∉ K, ∀ z ∈ Icc a b, v s x z = 0 := fun s x hxK z hz ↦ (hKsupp s x hxK z hz).1
  have hρK : ∀ s, ∀ x ∉ K, ∀ z ∈ Icc a b, ρ s x z = 0 := fun s x hxK z hz ↦ (hKsupp s x hxK z hz).2
  obtain ⟨-, -, hvt_z_cd, hρt_z_cd, -, -, hlid, hbc, hmom, hbuoy⟩ :=
    isClassicalRotatingStratifiedPEOn_iff.mp hsol t ht
  have hd_ke := hasDerivAt_half_slab_norm_sq (μₕ := μₕ) (Ωₕ := Ωₕ) (a := a) (b := b)
    (hv_cd.of_le (by norm_num)) hK hKΩ hvK t
  have hd_ρ_raw := hasDerivAt_half_slab_norm_sq (μₕ := μₕ) (Ωₕ := Ωₕ) (a := a) (b := b)
    (hρ_cd.of_le (by norm_num)) hK hKΩ hρK t
  have hd_ape : HasDerivAt
      (fun s ↦ (1 / (2 * N ^ 2)) * ∫ x in Ωₕ, (∫ z in Icc a b, ρ s x z ^ 2) ∂μₕ)
      ((1 / N ^ 2) * ∫ x in Ωₕ, (∫ z in Icc a b, deriv (fun s ↦ ρ s x z) t * ρ t x z) ∂μₕ) t := by
    have hfun : (fun s ↦ (1 / (2 * N ^ 2)) * ∫ x in Ωₕ, (∫ z in Icc a b, ρ s x z ^ 2) ∂μₕ) =
        fun s ↦ (1 / N ^ 2) *
          ((1 / 2 : ℝ) * ∫ x in Ωₕ, (∫ z in Icc a b, ‖ρ s x z‖ ^ 2) ∂μₕ) := by
      ext1 s
      have hsq : ∀ x z, ‖ρ s x z‖ ^ 2 = ρ s x z ^ 2 := fun x z ↦ by rw [Real.norm_eq_abs, sq_abs]
      simp_rw [hsq]
      ring
    rw [hfun]
    refine (hd_ρ_raw.const_mul (1 / N ^ 2)).congr_deriv ?_
    congr 1
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦
      setIntegral_congr_fun measurableSet_Icc fun z _ ↦ by simp [mul_comm]
  have hvt_cd2 : ContDiff ℝ 2 (v t).uncurry := hv_cd.comp (contDiff_const.prodMk contDiff_id)
  have hρt_cd2 : ContDiff ℝ 2 (ρ t).uncurry := hρ_cd.comp (contDiff_const.prodMk contDiff_id)
  have hvt_cd1 : ContDiff ℝ 1 (v t).uncurry := hvt_cd2.of_le (by norm_num)
  have hρt_cd1 : ContDiff ℝ 1 (ρ t).uncurry := hρt_cd2.of_le (by norm_num)
  have hpₛt_cd1 : ContDiff ℝ 1 (pₛ t) := hpₛ_cd.comp (contDiff_const.prodMk contDiff_id)
  let kv_adv_h : Eₕ → ℝ → ℝ :=
    fun x z ↦ ⟪horizAdvection (fun y ↦ v t y z) (fun y ↦ v t y z) x, v t x z⟫_ℝ
  let kv_adv_z : Eₕ → ℝ → ℝ :=
    fun x z ↦ diagnosticVertVel a (v t) x z * ⟪deriv (v t x) z, v t x z⟫_ℝ
  let kv_press : Eₕ → ℝ → ℝ :=
    fun x z ↦ ⟪∇ (fun y ↦ hydrostaticPressure b (pₛ t) (ρ t) y z) x, v t x z⟫_ℝ
  let kv_visc_h : Eₕ → ℝ → ℝ := fun x z ↦ ⟪Δ (fun y ↦ v t y z) x, v t x z⟫_ℝ
  let kv_visc_z : Eₕ → ℝ → ℝ := fun x z ↦ ⟪deriv (deriv (v t x)) z, v t x z⟫_ℝ
  have hkv_adv_h_cont : Continuous kv_adv_h.uncurry :=
    ((continuous_fderiv_horiz hvt_cd1).clm_apply hvt_cd1.continuous).inner hvt_cd1.continuous
  have hkv_adv_z_cont : Continuous kv_adv_z.uncurry :=
    (continuous_diagnosticVertVel_uncurry a hvt_cd1).mul
      ((continuous_deriv_vert hvt_cd1).inner hvt_cd1.continuous)
  have hkv_press_cont : Continuous kv_press.uncurry :=
    (continuous_gradient_hydrostaticPressure_uncurry b hpₛt_cd1 hρt_cd1).inner hvt_cd1.continuous
  have hkv_visc_h_cont : Continuous kv_visc_h.uncurry :=
    (continuous_laplacian_horiz hvt_cd2).inner hvt_cd1.continuous
  have hkv_visc_z_cont : Continuous kv_visc_z.uncurry :=
    (continuous_deriv_deriv_vert hvt_cd2).inner hvt_cd1.continuous
  have hkv_adv_h_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, kv_adv_h x z = 0 :=
    fun x hxK z hz ↦ by simp [kv_adv_h, hvK t x hxK z hz]
  have hkv_adv_z_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, kv_adv_z x z = 0 :=
    fun x hxK z hz ↦ by simp [kv_adv_z, hvK t x hxK z hz]
  have hkv_press_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, kv_press x z = 0 :=
    fun x hxK z hz ↦ by simp [kv_press, hvK t x hxK z hz]
  have hkv_visc_h_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, kv_visc_h x z = 0 :=
    fun x hxK z hz ↦ by simp [kv_visc_h, hvK t x hxK z hz]
  have hkv_visc_z_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, kv_visc_z x z = 0 :=
    fun x hxK z hz ↦ by simp [kv_visc_z, hvK t x hxK z hz]
  have hke_split :
      (∫ x in Ωₕ, (∫ z in Icc a b, ⟪deriv (fun s ↦ v s x z) t, v t x z⟫_ℝ) ∂μₕ) =
        -hydrostaticConvectiveForm μₕ Ωₕ a b (v t) (v t) (v t) -
        (∫ x in Ωₕ, (∫ z in Icc a b, kv_press x z) ∂μₕ) +
        νₕ * (∫ x in Ωₕ, (∫ z in Icc a b, kv_visc_h x z) ∂μₕ) +
        νz * (∫ x in Ωₕ, (∫ z in Icc a b, kv_visc_z x z) ∂μₕ) := by
    have hpt : ∀ x ∈ Ωₕ, ∀ z ∈ Icc a b,
        ⟪deriv (fun s ↦ v s x z) t, v t x z⟫_ℝ =
          -kv_adv_h x z - kv_adv_z x z + (-1 : ℝ) * kv_press x z +
            νₕ * kv_visc_h x z + νz * kv_visc_z x z := by
      intro x hxΩ z hz
      have hdt_eq : deriv (fun s ↦ v s x z) t =
          νₕ • Δ (fun y ↦ v t y z) x + νz • deriv (deriv (v t x)) z -
            horizAdvection (fun y ↦ v t y z) (fun y ↦ v t y z) x -
            diagnosticVertVel a (v t) x z • deriv (v t x) z -
            fCor x • J (v t x z) -
            ∇ (fun y ↦ hydrostaticPressure b (pₛ t) (ρ t) y z) x := by
        have hm := hmom x hxΩ z hz
        calc deriv (fun s ↦ v s x z) t
            = (deriv (fun s ↦ v s x z) t +
                horizAdvection (fun y ↦ v t y z) (fun y ↦ v t y z) x +
                diagnosticVertVel a (v t) x z • deriv (v t x) z +
                fCor x • J (v t x z) +
                ∇ (fun y ↦ hydrostaticPressure b (pₛ t) (ρ t) y z) x) -
              horizAdvection (fun y ↦ v t y z) (fun y ↦ v t y z) x -
              diagnosticVertVel a (v t) x z • deriv (v t x) z -
              fCor x • J (v t x z) -
              ∇ (fun y ↦ hydrostaticPressure b (pₛ t) (ρ t) y z) x := by abel
          _ = _ := by rw [hm]
      have hcor0 : ⟪fCor x • J (v t x z), v t x z⟫_ℝ = 0 := by
        rw [real_inner_smul_left, hJ.inner_self_eq_zero, mul_zero]
      rw [hdt_eq]
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hcor0,
        kv_adv_h, kv_adv_z, kv_press, kv_visc_h, kv_visc_z]
      ring
    have hslice_eq : ∀ x ∈ Ωₕ,
        ∫ z in Icc a b, ⟪deriv (fun s ↦ v s x z) t, v t x z⟫_ℝ =
          -(∫ z in Icc a b, kv_adv_h x z) - (∫ z in Icc a b, kv_adv_z x z) +
            (-1 : ℝ) * (∫ z in Icc a b, kv_press x z) +
            νₕ * (∫ z in Icc a b, kv_visc_h x z) +
            νz * (∫ z in Icc a b, kv_visc_z x z) := fun x hxΩ ↦ by
      rw [setIntegral_congr_fun measurableSet_Icc (hpt x hxΩ)]
      exact setIntegral_five_combo (-1) νₕ νz
        (integrableOn_Icc_slice hkv_adv_h_cont x) (integrableOn_Icc_slice hkv_adv_z_cont x)
        (integrableOn_Icc_slice hkv_press_cont x) (integrableOn_Icc_slice hkv_visc_h_cont x)
        (integrableOn_Icc_slice hkv_visc_z_cont x)
    rw [setIntegral_congr_fun hΩ.measurableSet hslice_eq,
      setIntegral_five_combo (-1) νₕ νz
        (integrableOn_slab_vert kv_adv_h hK hkv_adv_h_cont hkv_adv_h_supp)
        (integrableOn_slab_vert kv_adv_z hK hkv_adv_z_cont hkv_adv_z_supp)
        (integrableOn_slab_vert kv_press hK hkv_press_cont hkv_press_supp)
        (integrableOn_slab_vert kv_visc_h hK hkv_visc_h_cont hkv_visc_h_supp)
        (integrableOn_slab_vert kv_visc_z hK hkv_visc_z_cont hkv_visc_z_supp),
      hydrostaticConvectiveForm_def, horizConvectiveForm_def, vertConvectiveForm_def]
    ring
  let kρ_adv_h : Eₕ → ℝ → ℝ :=
    fun x z ↦ ⟪horizAdvection (fun y ↦ v t y z) (fun y ↦ ρ t y z) x, ρ t x z⟫_ℝ
  let kρ_adv_z : Eₕ → ℝ → ℝ :=
    fun x z ↦ diagnosticVertVel a (v t) x z * ⟪deriv (ρ t x) z, ρ t x z⟫_ℝ
  let kρ_strat : Eₕ → ℝ → ℝ := fun x z ↦ ρ t x z * diagnosticVertVel a (v t) x z
  let kρ_diff_h : Eₕ → ℝ → ℝ := fun x z ↦ ⟪Δ (fun y ↦ ρ t y z) x, ρ t x z⟫_ℝ
  let kρ_diff_z : Eₕ → ℝ → ℝ := fun x z ↦ ⟪deriv (deriv (ρ t x)) z, ρ t x z⟫_ℝ
  have hkρ_adv_h_cont : Continuous kρ_adv_h.uncurry :=
    ((continuous_fderiv_horiz hρt_cd1).clm_apply hvt_cd1.continuous).inner hρt_cd1.continuous
  have hkρ_adv_z_cont : Continuous kρ_adv_z.uncurry :=
    (continuous_diagnosticVertVel_uncurry a hvt_cd1).mul
      ((continuous_deriv_vert hρt_cd1).inner hρt_cd1.continuous)
  have hkρ_strat_cont : Continuous kρ_strat.uncurry :=
    hρt_cd1.continuous.mul (continuous_diagnosticVertVel_uncurry a hvt_cd1)
  have hkρ_diff_h_cont : Continuous kρ_diff_h.uncurry :=
    (continuous_laplacian_horiz hρt_cd2).inner hρt_cd1.continuous
  have hkρ_diff_z_cont : Continuous kρ_diff_z.uncurry :=
    (continuous_deriv_deriv_vert hρt_cd2).inner hρt_cd1.continuous
  have hkρ_adv_h_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, kρ_adv_h x z = 0 :=
    fun x hxK z hz ↦ by simp [kρ_adv_h, hρK t x hxK z hz]
  have hkρ_adv_z_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, kρ_adv_z x z = 0 :=
    fun x hxK z hz ↦ by simp [kρ_adv_z, hρK t x hxK z hz]
  have hkρ_strat_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, kρ_strat x z = 0 :=
    fun x hxK z hz ↦ by simp [kρ_strat, hρK t x hxK z hz]
  have hkρ_diff_h_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, kρ_diff_h x z = 0 :=
    fun x hxK z hz ↦ by simp [kρ_diff_h, hρK t x hxK z hz]
  have hkρ_diff_z_supp : ∀ x ∉ K, ∀ z ∈ Icc a b, kρ_diff_z x z = 0 :=
    fun x hxK z hz ↦ by simp [kρ_diff_z, hρK t x hxK z hz]
  have hape_split :
      (∫ x in Ωₕ, (∫ z in Icc a b, deriv (fun s ↦ ρ s x z) t * ρ t x z) ∂μₕ) =
        -hydrostaticConvectiveForm μₕ Ωₕ a b (v t) (ρ t) (ρ t) +
        N ^ 2 * (∫ x in Ωₕ, (∫ z in Icc a b, kρ_strat x z) ∂μₕ) +
        κₕ * (∫ x in Ωₕ, (∫ z in Icc a b, kρ_diff_h x z) ∂μₕ) +
        κz * (∫ x in Ωₕ, (∫ z in Icc a b, kρ_diff_z x z) ∂μₕ) := by
    have hpt : ∀ x ∈ Ωₕ, ∀ z ∈ Icc a b,
        deriv (fun s ↦ ρ s x z) t * ρ t x z =
          -kρ_adv_h x z - kρ_adv_z x z + N ^ 2 * kρ_strat x z +
            κₕ * kρ_diff_h x z + κz * kρ_diff_z x z := by
      intro x hxΩ z hz
      have hb_eq := hbuoy x hxΩ z hz
      have hdt_ρ : deriv (fun s ↦ ρ s x z) t =
          κₕ * Δ (fun y ↦ ρ t y z) x + κz * deriv (deriv (ρ t x)) z -
            horizAdvection (fun y ↦ v t y z) (fun y ↦ ρ t y z) x -
            diagnosticVertVel a (v t) x z * deriv (ρ t x) z +
            N ^ 2 * diagnosticVertVel a (v t) x z := by linarith
      rw [hdt_ρ]
      simp only [kρ_adv_h, kρ_adv_z, kρ_strat, kρ_diff_h, kρ_diff_z, RCLike.inner_apply,
        conj_trivial]
      ring
    have hslice_eq : ∀ x ∈ Ωₕ,
        ∫ z in Icc a b, deriv (fun s ↦ ρ s x z) t * ρ t x z =
          -(∫ z in Icc a b, kρ_adv_h x z) - (∫ z in Icc a b, kρ_adv_z x z) +
            N ^ 2 * (∫ z in Icc a b, kρ_strat x z) +
            κₕ * (∫ z in Icc a b, kρ_diff_h x z) +
            κz * (∫ z in Icc a b, kρ_diff_z x z) := fun x hxΩ ↦ by
      rw [setIntegral_congr_fun measurableSet_Icc (hpt x hxΩ)]
      exact setIntegral_five_combo (N ^ 2) κₕ κz
        (integrableOn_Icc_slice hkρ_adv_h_cont x) (integrableOn_Icc_slice hkρ_adv_z_cont x)
        (integrableOn_Icc_slice hkρ_strat_cont x) (integrableOn_Icc_slice hkρ_diff_h_cont x)
        (integrableOn_Icc_slice hkρ_diff_z_cont x)
    rw [setIntegral_congr_fun hΩ.measurableSet hslice_eq,
      setIntegral_five_combo (N ^ 2) κₕ κz
        (integrableOn_slab_vert kρ_adv_h hK hkρ_adv_h_cont hkρ_adv_h_supp)
        (integrableOn_slab_vert kρ_adv_z hK hkρ_adv_z_cont hkρ_adv_z_supp)
        (integrableOn_slab_vert kρ_strat hK hkρ_strat_cont hkρ_strat_supp)
        (integrableOn_slab_vert kρ_diff_h hK hkρ_diff_h_cont hkρ_diff_h_supp)
        (integrableOn_slab_vert kρ_diff_z hK hkρ_diff_z_cont hkρ_diff_z_supp),
      hydrostaticConvectiveForm_def, horizConvectiveForm_def, vertConvectiveForm_def]
    ring
  have hconv_v0 : hydrostaticConvectiveForm μₕ Ωₕ a b (v t) (v t) (v t) = 0 :=
    hydrostaticConvectiveForm_self_eq_zero hab hΩ hvt_cd1 hvt_cd1 hK hKΩ (hvK t) hlid
  have hconv_ρ0 : hydrostaticConvectiveForm μₕ Ωₕ a b (v t) (ρ t) (ρ t) = 0 :=
    hydrostaticConvectiveForm_self_eq_zero hab hΩ hvt_cd1 hρt_cd1 hK hKΩ (hρK t) hlid
  have hpress_eq : (∫ x in Ωₕ, (∫ z in Icc a b, kv_press x z) ∂μₕ) =
      ∫ x in Ωₕ, (∫ z in Icc a b, kρ_strat x z) ∂μₕ :=
    setIntegral_inner_gradient_hydrostaticPressure_eq hab hΩ hpₛt_cd1 hvt_cd1 hρt_cd1 hK hKΩ
      (hvK t) hlid
  have hlap_v : (∫ x in Ωₕ, (∫ z in Icc a b, kv_visc_h x z) ∂μₕ) =
      -∫ x in Ωₕ, (∫ z in Icc a b,
        ∑ i, ‖fderiv ℝ (fun y ↦ v t y z) x (bE i)‖ ^ 2) ∂μₕ :=
    slab_inner_laplacian_self_eq_neg_sum bE hvt_cd2 hK hKΩ (hvK t)
  have hlap_ρ : (∫ x in Ωₕ, (∫ z in Icc a b, kρ_diff_h x z) ∂μₕ) =
      -∫ x in Ωₕ, (∫ z in Icc a b, ‖∇ (fun y ↦ ρ t y z) x‖ ^ 2) ∂μₕ := by
    rw [slab_inner_laplacian_self_eq_neg_sum bE hρt_cd2 hK hKΩ (hρK t)]
    congr 1
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦
      setIntegral_congr_fun measurableSet_Icc fun z _ ↦ ?_
    rw [← bE.sum_sq_inner_left (∇ (fun y ↦ ρ t y z) x)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_gradient_left, Real.norm_eq_abs, sq_abs]
  have hvert_v : (∫ x in Ωₕ, (∫ z in Icc a b, kv_visc_z x z) ∂μₕ) =
      -∫ x in Ωₕ, (∫ z in Icc a b, ‖deriv (v t x) z‖ ^ 2) ∂μₕ := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦
      setIntegral_inner_deriv_deriv_self_eq_neg hab (hvt_z_cd x hxΩ)
        (hbc x hxΩ).1 (hbc x hxΩ).2.1
  have hvert_ρ : (∫ x in Ωₕ, (∫ z in Icc a b, kρ_diff_z x z) ∂μₕ) =
      -∫ x in Ωₕ, (∫ z in Icc a b, deriv (ρ t x) z ^ 2) ∂μₕ := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ ?_
    have h := setIntegral_inner_deriv_deriv_self_eq_neg hab (hρt_z_cd x hxΩ)
      (hbc x hxΩ).2.2.1 (hbc x hxΩ).2.2.2
    have hsq : ∀ z, ‖deriv (ρ t x) z‖ ^ 2 = deriv (ρ t x) z ^ 2 := fun z ↦ by
      rw [Real.norm_eq_abs, sq_abs]
    simpa only [hsq] using h
  rw [totalStratifiedEnergy_def]
  refine (hd_ke.add hd_ape).congr_deriv ?_
  have hN2 : N ^ 2 ≠ 0 := pow_ne_zero 2 hN
  rw [hke_split, hape_split, hconv_v0, hconv_ρ0, hpress_eq, hlap_v, hlap_ρ, hvert_v, hvert_ρ]
  field_simp
  ring

/-- `deriv` form of the coupled Lorenz kinetic–available potential energy dissipation identity. -/
theorem deriv_totalStratifiedEnergy
    (μₕ : Measure Eₕ) [μₕ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] (bE : OrthonormalBasis ι ℝ Eₕ)
    {νₕ νz κₕ κz N : ℝ} {fCor : Eₕ → ℝ} {J : Eₕ →ₗ[ℝ] Eₕ}
    {I : Set ℝ} {Ωₕ : Set Eₕ} {a b : ℝ}
    {v : ℝ → Eₕ → ℝ → Eₕ} {pₛ : ℝ → Eₕ → ℝ} {ρ : ℝ → Eₕ → ℝ → ℝ}
    (hab : a < b) (hJ : J.IsSkewSymmetric) (hΩ : IsOpen Ωₕ) (hN : N ≠ 0)
    (hsol : IsClassicalRotatingStratifiedPEOn νₕ νz κₕ κz N fCor J I Ωₕ a b v pₛ ρ)
    (hv_cd : ContDiff ℝ 2 (fun q : ℝ × Eₕ × ℝ ↦ v q.1 q.2.1 q.2.2))
    (hρ_cd : ContDiff ℝ 2 (fun q : ℝ × Eₕ × ℝ ↦ ρ q.1 q.2.1 q.2.2))
    (hpₛ_cd : ContDiff ℝ 1 (fun q : ℝ × Eₕ ↦ pₛ q.1 q.2))
    (hsupp : ∃ K : Set Eₕ, IsCompact K ∧ K ⊆ Ωₕ ∧
      ∀ s, ∀ x ∉ K, ∀ z ∈ Icc a b, v s x z = 0 ∧ ρ s x z = 0)
    {t : ℝ} (ht : t ∈ I) :
    deriv (totalStratifiedEnergy μₕ Ωₕ a b N v ρ) t =
      -νₕ * (∫ x in Ωₕ, (∫ z in Icc a b,
          ∑ i, ‖fderiv ℝ (fun y ↦ v t y z) x (bE i)‖ ^ 2) ∂μₕ) -
        νz * (∫ x in Ωₕ, (∫ z in Icc a b, ‖deriv (v t x) z‖ ^ 2) ∂μₕ) -
        (κₕ / N ^ 2) * (∫ x in Ωₕ, (∫ z in Icc a b, ‖∇ (fun y ↦ ρ t y z) x‖ ^ 2) ∂μₕ) -
        (κz / N ^ 2) * (∫ x in Ωₕ, (∫ z in Icc a b, deriv (ρ t x) z ^ 2) ∂μₕ) :=
  (hasDerivAt_totalStratifiedEnergy μₕ bE hab hJ hΩ hN hsol hv_cd hρ_cd hpₛ_cd hsupp ht).deriv

/-- Energy monotonicity for the rotating stratified primitive equations: under nonnegative
viscosities and buoyancy diffusivities $\nu_h, \nu_z, \kappa_h, \kappa_z \ge 0$, the coupled
kinetic plus available potential energy $t \mapsto \mathcal{E}_{N, \Omega_h}(v, \rho)(t)$ is
nonincreasing (`AntitoneOn`) on $[t_0, t_1]$. -/
theorem antitoneOn_totalStratifiedEnergy
    (μₕ : Measure Eₕ) [μₕ.IsAddHaarMeasure]
    {νₕ νz κₕ κz N : ℝ} {fCor : Eₕ → ℝ} {J : Eₕ →ₗ[ℝ] Eₕ}
    {t₀ t₁ : ℝ} {Ωₕ : Set Eₕ} {a b : ℝ}
    {v : ℝ → Eₕ → ℝ → Eₕ} {pₛ : ℝ → Eₕ → ℝ} {ρ : ℝ → Eₕ → ℝ → ℝ}
    (hab : a < b) (hJ : J.IsSkewSymmetric) (hΩ : IsOpen Ωₕ) (hN : N ≠ 0)
    (hνₕ : 0 ≤ νₕ) (hνz : 0 ≤ νz) (hκₕ : 0 ≤ κₕ) (hκz : 0 ≤ κz)
    (hsol : IsClassicalRotatingStratifiedPEOn νₕ νz κₕ κz N fCor J (Icc t₀ t₁) Ωₕ a b v pₛ ρ)
    (hv_cd : ContDiff ℝ 2 (fun q : ℝ × Eₕ × ℝ ↦ v q.1 q.2.1 q.2.2))
    (hρ_cd : ContDiff ℝ 2 (fun q : ℝ × Eₕ × ℝ ↦ ρ q.1 q.2.1 q.2.2))
    (hpₛ_cd : ContDiff ℝ 1 (fun q : ℝ × Eₕ ↦ pₛ q.1 q.2))
    (hsupp : ∃ K : Set Eₕ, IsCompact K ∧ K ⊆ Ωₕ ∧
      ∀ s, ∀ x ∉ K, ∀ z ∈ Icc a b, v s x z = 0 ∧ ρ s x z = 0) :
    AntitoneOn (totalStratifiedEnergy μₕ Ωₕ a b N v ρ) (Icc t₀ t₁) := by
  let bE := stdOrthonormalBasis ℝ Eₕ
  have hd : ∀ t ∈ Icc t₀ t₁, HasDerivAt (totalStratifiedEnergy μₕ Ωₕ a b N v ρ)
      (-νₕ * (∫ x in Ωₕ, (∫ z in Icc a b,
          ∑ i, ‖fderiv ℝ (fun y ↦ v t y z) x (bE i)‖ ^ 2) ∂μₕ) -
        νz * (∫ x in Ωₕ, (∫ z in Icc a b, ‖deriv (v t x) z‖ ^ 2) ∂μₕ) -
        (κₕ / N ^ 2) * (∫ x in Ωₕ, (∫ z in Icc a b, ‖∇ (fun y ↦ ρ t y z) x‖ ^ 2) ∂μₕ) -
        (κz / N ^ 2) * (∫ x in Ωₕ, (∫ z in Icc a b, deriv (ρ t x) z ^ 2) ∂μₕ)) t :=
    fun t ht ↦ hasDerivAt_totalStratifiedEnergy μₕ bE hab hJ hΩ hN hsol hv_cd hρ_cd hpₛ_cd hsupp ht
  refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  rw [(hd t (interior_subset ht)).deriv]
  have h1 : 0 ≤ νₕ * ∫ x in Ωₕ, (∫ z in Icc a b,
      ∑ i, ‖fderiv ℝ (fun y ↦ v t y z) x (bE i)‖ ^ 2) ∂μₕ :=
    mul_nonneg hνₕ (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : 0 ≤ νz * ∫ x in Ωₕ, (∫ z in Icc a b, ‖deriv (v t x) z‖ ^ 2) ∂μₕ :=
    mul_nonneg hνz (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have h3 : 0 ≤ (κₕ / N ^ 2) * ∫ x in Ωₕ, (∫ z in Icc a b, ‖∇ (fun y ↦ ρ t y z) x‖ ^ 2) ∂μₕ :=
    mul_nonneg (div_nonneg hκₕ (sq_nonneg N))
      (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have h4 : 0 ≤ (κz / N ^ 2) * ∫ x in Ωₕ, (∫ z in Icc a b, deriv (ρ t x) z ^ 2) ∂μₕ :=
    mul_nonneg (div_nonneg hκz (sq_nonneg N))
      (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

end EnergyDissipationTheorem

end PDE
