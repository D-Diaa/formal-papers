module

public import PaperLib.Geometry.DifferentialGeometry.SolitonScalarPositivity

import PaperLib.Geometry.Riemannian.BusemannFunction
import PaperLib.Geometry.Riemannian.ParallelTransport
import PaperLib.Geometry.Riemannian.SecondVariation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Potential Growth Estimates on Shrinking Gradient Ricci Solitons

Formalizes Hamilton's potential normalization and the Cao--Zhou quadratic potential growth bounds on
complete preconnected boundaryless shrinking gradient Ricci solitons
$\mathrm{Ric} + \mathrm{Hess}\,f = \frac{1}{2} g$, together with the resulting linear gradient
bound, global minimum attainment, and Euclidean shrinking Gaussian soliton witness.

## Main declarations

- `Manifold.isGradientRicciSoliton_add_const`,
  `Manifold.exists_normalized_isGradientRicciSoliton_half`: constant-shift invariance and Hamilton
  potential normalization $\mathrm{Scal} + |\nabla \tilde f|^2 = \tilde f$.
- `Manifold.norm_mgradient_le_sqrt_of_isGradientRicciSoliton_half`,
  `Manifold.shrinkingSoliton_potential_le`, `Manifold.norm_mgradient_le_shrinkingSoliton`:
  nonnegativity of the normalized potential and quadratic upper growth bounds.
- `Manifold.shrinkingSoliton_caoZhou_bounds`,
  `Manifold.exists_isMin_of_isGradientRicciSoliton_half`: Cao--Zhou two-sided quadratic potential
  growth bounds and global minimum attainment.
- `Manifold.isGradientRicciSoliton_shrinking_gaussian_euclideanSpace`: Euclidean shrinking Gaussian
  soliton witness with $c_2 = 0$.

## Source correspondence

- `\label{sec:shrinking-soliton-growth}`:
  `Manifold.isGradientRicciSoliton_add_const`,
  `Manifold.exists_normalized_isGradientRicciSoliton_half`,
  `Manifold.norm_mgradient_le_sqrt_of_isGradientRicciSoliton_half`,
  `Manifold.shrinkingSoliton_potential_le`,
  `Manifold.norm_mgradient_le_shrinkingSoliton`,
  `Manifold.shrinkingSoliton_caoZhou_bounds`,
  `Manifold.exists_isMin_of_isGradientRicciSoliton_half`,
  `Manifold.isGradientRicciSoliton_shrinking_gaussian_euclideanSpace`
- `\label{subsec:shrinking-upper}`:
  `Manifold.isGradientRicciSoliton_add_const`,
  `Manifold.exists_normalized_isGradientRicciSoliton_half`,
  `Manifold.norm_mgradient_le_sqrt_of_isGradientRicciSoliton_half`,
  `Manifold.shrinkingSoliton_potential_le`,
  `Manifold.norm_mgradient_le_shrinkingSoliton`
- `\label{prop:shrinking-normalization}`:
  `Manifold.isGradientRicciSoliton_add_const`,
  `Manifold.exists_normalized_isGradientRicciSoliton_half`
- `\label{prop:shrinking-upper-bound}`:
  `Manifold.norm_mgradient_le_sqrt_of_isGradientRicciSoliton_half`,
  `Manifold.shrinkingSoliton_potential_le`,
  `Manifold.norm_mgradient_le_shrinkingSoliton`
- `\label{subsec:shrinking-cao-zhou}`:
  `Manifold.shrinkingSoliton_caoZhou_bounds`,
  `Manifold.exists_isMin_of_isGradientRicciSoliton_half`
- `\label{thm:cao-zhou-bounds}`:
  `Manifold.shrinkingSoliton_caoZhou_bounds`,
  `Manifold.exists_isMin_of_isGradientRicciSoliton_half`
- `\label{subsec:shrinking-witness}`:
  `Manifold.isGradientRicciSoliton_shrinking_gaussian_euclideanSpace`
- `\label{prop:shrinking-gaussian-witness}`:
  `Manifold.isGradientRicciSoliton_shrinking_gaussian_euclideanSpace`
-/

public section

noncomputable section

namespace Manifold

open Bundle CovariantDerivative Filter Function MeasureTheory Metric Module Set TauCeti
  TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

private lemma hasDerivAt_comp_curve_sg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {g : M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hg : MDifferentiableAt I 𝓘(ℝ) g (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    HasDerivAt (g ∘ γ) (mvfderiv I g (γ t) (curveVelocity I γ t)) t := by
  have hm := hasMFDerivAt_iff_hasFDerivAt.mp (hg.hasMFDerivAt.comp t hγ.hasMFDerivAt)
  refine hasDerivAt_iff_hasFDerivAt.mpr
    (hm.congr_fderiv (ContinuousLinearMap.ext fun x : ℝ ↦ ?_))
  have hx1 : (x : TangentSpace 𝓘(ℝ, ℝ) t) = x • (1 : TangentSpace 𝓘(ℝ, ℝ) t) := by
    change x = x * 1; ring
  have h1 : (mfderiv 𝓘(ℝ, ℝ) I γ t) x = x • curveVelocity I γ t := by
    nth_rw 1 [hx1]; rw [map_smul, curveVelocity_apply]; rfl
  change (mfderiv I 𝓘(ℝ) g (γ t)) ((mfderiv 𝓘(ℝ, ℝ) I γ t) x) =
    x • mvfderiv I g (γ t) (curveVelocity I γ t)
  rw [h1, map_smul]; rfl

private lemma deriv_smoothTransition_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  have hψ_d1 : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  have hgt1 : ∀ s : ℝ, 1 < s → deriv Real.smoothTransition s = 0 := fun s hs ↦
    (EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds hs)
      fun y hy ↦ Real.smoothTransition.one_of_one_le (le_of_lt hy))).trans (deriv_const s 1)
  rcases eq_or_lt_of_le ht with rfl | ht1
  · exact tendsto_nhds_unique
      (hψ_d1.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ))))
      (tendsto_const_nhds.congr' (eventually_of_mem
        (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] (1 : ℝ))
        fun s hs ↦ (hgt1 s hs).symm))
  · exact hgt1 t ht1

private lemma deriv_smoothTransition_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  have hψ_d1 : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  have hlt0 : ∀ s < (0 : ℝ), deriv Real.smoothTransition s = 0 := fun s hs ↦
    (EventuallyEq.deriv_eq (Filter.eventually_of_mem (Iio_mem_nhds hs)
      fun y hy ↦ Real.smoothTransition.zero_of_nonpos (le_of_lt hy))).trans (deriv_const s 0)
  rcases eq_or_lt_of_le ht with rfl | ht0
  · exact tendsto_nhds_unique
      (hψ_d1.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ))))
      (tendsto_const_nhds.congr' (eventually_of_mem
        (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] (0 : ℝ))
        fun s hs ↦ (hlt0 s hs).symm))
  · exact hlt0 t ht0

private lemma exists_forall_abs_deriv_smoothTransition_le :
    ∃ M : ℝ, ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hψ_d1 : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hψ_d1.abs.continuousOn
  refine ⟨max 0 |deriv Real.smoothTransition t₀|, fun t ↦ ?_⟩
  by_cases ht0 : t ≤ 0
  · rw [deriv_smoothTransition_of_nonpos ht0, abs_zero]; exact le_max_left _ _
  · by_cases ht1 : 1 ≤ t
    · rw [deriv_smoothTransition_of_one_le ht1, abs_zero]; exact le_max_left _ _
    · exact (ht₀ ⟨le_of_not_ge ht0, le_of_not_ge ht1⟩).trans (le_max_right _ _)

section Normalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma mgradient_add_const {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (c : M → ℝ) (x : M)
    (hc : c = fun _ ↦ c x) :
    mgradient I (fun y ↦ f y + c y) x = mgradient I f x := by
  rw [eq_mgradient_iff]; intro v
  rw [inner_mgradient]
  have hsum : (fun y ↦ f y + c y) = f + c := rfl
  have hc_sm : ContMDiff I 𝓘(ℝ) ∞ c := hc ▸ contMDiff_const
  rw [hsum, mvfderiv_add (hf.mdifferentiableAt (by simp)) (hc_sm.mdifferentiableAt (by simp)),
    add_apply]
  have hcf : mvfderiv I c x v = 0 := by
    rw [hc, mvfderiv_const, zero_apply]
  rw [hcf, add_zero]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma mgradient_add_const_val {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (c : ℝ) (x : M) :
    mgradient I (fun y ↦ f y + c) x = mgradient I f x :=
  mgradient_add_const hf (fun _ ↦ c) x rfl

omit [T2Space M] in
private lemma hessian_add_const_val {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (c : ℝ) (x : M)
    (u v : TangentSpace I x) :
    hessian I (fun y ↦ f y + c) x u v = hessian I f x u v := by
  have hm : mgradient I (fun y ↦ f y + c) = mgradient I f :=
    funext fun y ↦ mgradient_add_const_val hf c y
  rw [hessian_def, hessian_def, hm]

/-- **Constant-shift invariance**: adding a constant `c : ℝ` to the potential `f` preserves the
gradient Ricci soliton equation $\mathrm{Ric} + \mathrm{Hess}\,f = \lambda g$. -/
theorem isGradientRicciSoliton_add_const {f : M → ℝ} {c lam : ℝ} :
    IsGradientRicciSoliton I (fun x ↦ f x + c) lam ↔ IsGradientRicciSoliton I f lam := by
  refine ⟨fun ⟨hf, h⟩ ↦ ?_, fun ⟨hf, h⟩ ↦ ?_⟩
  · have hf0 : ContMDiff I 𝓘(ℝ) ∞ f := by
      have hsub : f = fun x ↦ (f x + c) - c := funext fun x ↦ by ring
      rw [hsub]; exact hf.sub contMDiff_const
    refine ⟨hf0, fun x u v ↦ ?_⟩
    have hx := h x u v
    rwa [bakryEmeryRicci_apply, hessian_add_const_val hf0 c x u v, ← bakryEmeryRicci_apply] at hx
  · have hfc : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ f x + c) := hf.add contMDiff_const
    refine ⟨hfc, fun x u v ↦ ?_⟩
    rw [bakryEmeryRicci_apply, hessian_add_const_val hf c x u v, ← bakryEmeryRicci_apply]
    exact h x u v

/-- **Hamilton potential normalization**: on a preconnected boundaryless smooth Riemannian manifold,
any shrinking gradient Ricci soliton $\mathrm{Ric} + \mathrm{Hess}\,f = \frac{1}{2} g$ admits a
constant shift $\tilde f = f + c$ solving the same soliton equation and satisfying
$\mathrm{Scal}(x) + |\nabla \tilde f(x)|^2 = \tilde f(x)$ everywhere. -/
theorem exists_normalized_isGradientRicciSoliton_half [PreconnectedSpace M] {f : M → ℝ}
    (hsol : IsGradientRicciSoliton I f (1 / 2)) :
    ∃ c : ℝ, IsGradientRicciSoliton I (fun x ↦ f x + c) (1 / 2) ∧
      ∀ x : M, (leviCivitaConnection I M).scalarCurvature x +
        ‖mgradient I (fun y ↦ f y + c) x‖ ^ 2 = f x + c := by
  by_cases hne : Nonempty M
  · obtain ⟨p⟩ := hne
    set c : ℝ := (leviCivitaConnection I M).scalarCurvature p + ‖mgradient I f p‖ ^ 2 - f p
    refine ⟨c, isGradientRicciSoliton_add_const.mpr hsol, fun x ↦ ?_⟩
    have hcons := hsol.scalarCurvature_add_norm_sq_sub_eq x p
    rw [show 2 * (1 / 2 : ℝ) * f x = f x by ring,
      show 2 * (1 / 2 : ℝ) * f p = f p by ring] at hcons
    rw [mgradient_add_const_val hsol.contMDiff c x]
    dsimp only [c]; linarith
  · refine ⟨0, isGradientRicciSoliton_add_const.mpr hsol, fun x ↦ ?_⟩
    exact absurd ⟨x⟩ hne

end Normalization

section UpperBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem isGeodesicCurve_exp_smul_sg [CompleteSpace M] (q : M) (w : TangentSpace I q) :
    IsGeodesicCurve I (fun s : ℝ ↦ riemannianExp I M q (s • w)) := by
  have hJ : geodesicInterval I M q w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace q, preimage_univ]
  have heq : (fun s : ℝ ↦ riemannianExp I M q (s • w)) = maximalGeodesic I M q w :=
    funext fun s ↦ riemannianExp_smul q w s
  rw [heq, ← isGeodesicCurveOn_univ, ← hJ]
  exact (isGeodesicCurveOnFrom_maximalGeodesic q w).isGeodesicCurveOn

/-- **Potential nonnegativity and pointwise gradient bound**: for a normalized complete shrinking
gradient Ricci soliton $\mathrm{Scal} + |\nabla f|^2 = f$, we have $0 \le f(x)$ and
$|\nabla f(x)| \le \sqrt{f(x)}$ at every $x \in M$. -/
theorem norm_mgradient_le_sqrt_of_isGradientRicciSoliton_half [CompleteSpace M] {f : M → ℝ}
    (hsol : IsGradientRicciSoliton I f (1 / 2))
    (hnorm : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x + ‖mgradient I f x‖ ^ 2 = f x)
    (x : M) :
    0 ≤ f x ∧ ‖mgradient I f x‖ ≤ Real.sqrt (f x) := by
  have hSx : 0 ≤ (leviCivitaConnection I M).scalarCurvature x :=
    scalarCurvature_nonneg_of_isGradientRicciSoliton hsol (by norm_num) x
  have hfx := hnorm x
  have hnn : 0 ≤ f x := by rw [← hfx]; positivity
  refine ⟨hnn, Real.le_sqrt_of_sq_le ?_⟩
  linarith

/-- **Upper quadratic potential growth** on a normalized complete shrinking gradient Ricci soliton:
$f(x) \le \frac{1}{4}(d(p, x) + 2\sqrt{f(p)})^2$ for all $p, x \in M$. -/
theorem shrinkingSoliton_potential_le [CompleteSpace M] {f : M → ℝ}
    (hsol : IsGradientRicciSoliton I f (1 / 2))
    (hnorm : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x + ‖mgradient I f x‖ ^ 2 = f x)
    (p x : M) :
    f x ≤ (1 / 4 : ℝ) * (dist p x + 2 * Real.sqrt (f p)) ^ 2 := by
  have _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
  have hnn : ∀ y : M, 0 ≤ f y := fun y ↦
    (norm_mgradient_le_sqrt_of_isGradientRicciSoliton_half hsol hnorm y).1
  have hgrad : ∀ y : M, ‖mgradient I f y‖ ≤ Real.sqrt (f y) := fun y ↦
    (norm_mgradient_le_sqrt_of_isGradientRicciSoliton_half hsol hnorm y).2
  by_cases hxp : x = p
  · subst hxp; rw [dist_self, zero_add, mul_pow, Real.sq_sqrt (hnn x)]; ring_nf; exact le_rfl
  set L : ℝ := dist p x
  have hL_pos : 0 < L := dist_pos.mpr (Ne.symm hxp)
  have hcomp_p : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  obtain ⟨v₀, hv₀_exp, hv₀_norm⟩ := exists_riemannianExp_eq_and_norm_eq_dist (I := I) hcomp_p x
  have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (hv₀_norm ▸ hL_pos.ne')
  set u : TangentSpace I p := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv₀_ne
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
  have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurve_exp_smul_sg p u
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := hγ_geo.contMDiff_infty
  have hγ0 : γ 0 = p := by simp [γ]
  have hγL : γ L = x := by
    dsimp only [γ, L]; rw [← hv₀_norm, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv₀_ne), hv₀_exp]
  have hγ_speed : ∀ t : ℝ, ‖curveVelocity I γ t‖ = 1 := fun t ↦ by
    have heq : γ = maximalGeodesic I M p u := funext fun s ↦ riemannianExp_smul p u s
    have hJ : geodesicInterval I M p u = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, hcomp_p, preimage_univ]
    have h1 := norm_curveVelocityWithin_maximalGeodesic (I := I) (M := M) (p := p) (v := u)
      (hJ ▸ mem_univ t)
    rwa [hJ, curveVelocityWithin_univ, ← heq, hu_norm] at h1
  have hfg_sm : ContDiff ℝ ∞ (f ∘ γ) := (hsol.contMDiff.comp hγ_sm).contDiff
  have hsqrt_eps : ∀ ε : ℝ, 0 < ε →
      Real.sqrt (f x + ε) - Real.sqrt (f p + ε) ≤ L / 2 := fun ε hε ↦ by
    let h : ℝ → ℝ := fun t ↦ Real.sqrt (f (γ t) + ε)
    have hpos : ∀ t : ℝ, 0 < f (γ t) + ε := fun t ↦ add_pos_of_nonneg_of_pos (hnn (γ t)) hε
    have hh_hasDeriv : ∀ t : ℝ, HasDerivAt h
        (deriv (f ∘ γ) t / (2 * Real.sqrt (f (γ t) + ε))) t := fun t ↦ by
      have hf1 : HasDerivAt (fun s ↦ f (γ s) + ε) (deriv (f ∘ γ) t) t :=
        ((hfg_sm.differentiable (by simp) t).hasDerivAt).add_const ε
      exact hf1.sqrt (hpos t).ne'
    have hh_c1 : Continuous (deriv h) := by
      have hh_sm : ContDiff ℝ 1 h := by
        refine ContDiff.sqrt ((hfg_sm.of_le (by simp)).add contDiff_const) fun t ↦ (hpos t).ne'
      exact hh_sm.continuous_deriv le_rfl
    have hftc : ∫ t in (0 : ℝ)..L, deriv h t = Real.sqrt (f x + ε) - Real.sqrt (f p + ε) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hh_hasDeriv t).differentiableAt.hasDerivAt)
        (hh_c1.intervalIntegrable 0 L)]
      simp only [h, hγL, hγ0]
    have hbound : ∀ t ∈ uIcc (0 : ℝ) L, ‖deriv h t‖ ≤ (1 / 2 : ℝ) := fun t _ ↦ by
      rw [(hh_hasDeriv t).deriv, Real.norm_eq_abs, abs_div,
        abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr (hpos t)))]
      have hc := hasDerivAt_comp_curve_sg ((hsol.contMDiff (γ t)).mdifferentiableAt (by simp))
        ((hγ_sm t).mdifferentiableAt (by simp))
      have hdf : |deriv (f ∘ γ) t| ≤ Real.sqrt (f (γ t)) := by
        rw [hc.deriv, ← inner_mgradient]
        exact (abs_real_inner_le_norm _ _).trans
          (by rw [hγ_speed t, mul_one]; exact hgrad (γ t))
      have hsq_le : Real.sqrt (f (γ t)) ≤ Real.sqrt (f (γ t) + ε) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le)
      rw [div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr (hpos t)))]
      linarith
    calc Real.sqrt (f x + ε) - Real.sqrt (f p + ε)
        = ∫ t in (0 : ℝ)..L, deriv h t := hftc.symm
      _ ≤ ‖∫ t in (0 : ℝ)..L, deriv h t‖ := le_abs_self _
      _ ≤ (1 / 2 : ℝ) * |L - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const
            fun t ht ↦ hbound t (uIoc_subset_uIcc ht)
      _ = L / 2 := by rw [sub_zero, abs_of_pos hL_pos]; ring
  have hsqrt_le : Real.sqrt (f x) ≤ L / 2 + Real.sqrt (f p) := by
    have ht1 : Tendsto (fun ε : ℝ ↦ Real.sqrt (f x + ε) - Real.sqrt (f p + ε)) (𝓝[>] 0)
        (𝓝 (Real.sqrt (f x) - Real.sqrt (f p))) := by
      have hx_t : Tendsto (fun ε : ℝ ↦ Real.sqrt (f x + ε)) (𝓝[>] 0)
          (𝓝 (Real.sqrt (f x))) := by
        have h : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (f x + ε)) 0 :=
          (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).continuousAt
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds
      have hp_t : Tendsto (fun ε : ℝ ↦ Real.sqrt (f p + ε)) (𝓝[>] 0)
          (𝓝 (Real.sqrt (f p))) := by
        have h : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (f p + ε)) 0 :=
          (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).continuousAt
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds
      exact hx_t.sub hp_t
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Real.sqrt (f x + ε) - Real.sqrt (f p + ε) ≤ L / 2 :=
      eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hsqrt_eps ε hε
    have hlim := le_of_tendsto ht1 hev
    linarith
  have hsq : (Real.sqrt (f x)) ^ 2 ≤ ((L + 2 * Real.sqrt (f p)) / 2) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  rw [Real.sq_sqrt (hnn x)] at hsq
  calc f x ≤ ((L + 2 * Real.sqrt (f p)) / 2) ^ 2 := hsq
    _ = (1 / 4 : ℝ) * (dist p x + 2 * Real.sqrt (f p)) ^ 2 := by dsimp only [L]; ring

/-- **Linear gradient growth** on a normalized complete shrinking gradient Ricci soliton:
$|\nabla f(x)| \le \frac{1}{2}(d(p, x) + 2\sqrt{f(p)})$ for all $p, x \in M$. -/
theorem norm_mgradient_le_shrinkingSoliton [CompleteSpace M] {f : M → ℝ}
    (hsol : IsGradientRicciSoliton I f (1 / 2))
    (hnorm : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x + ‖mgradient I f x‖ ^ 2 = f x)
    (p x : M) :
    ‖mgradient I f x‖ ≤ (1 / 2 : ℝ) * (dist p x + 2 * Real.sqrt (f p)) := by
  have hnn_p : 0 ≤ f p := (norm_mgradient_le_sqrt_of_isGradientRicciSoliton_half hsol hnorm p).1
  have hsq : ‖mgradient I f x‖ ^ 2 ≤ ((1 / 2 : ℝ) * (dist p x + 2 * Real.sqrt (f p))) ^ 2 := by
    have h1 := (norm_mgradient_le_sqrt_of_isGradientRicciSoliton_half hsol hnorm x).2
    have h2 : ‖mgradient I f x‖ ^ 2 ≤ f x := by
      have := Real.sq_sqrt (norm_mgradient_le_sqrt_of_isGradientRicciSoliton_half hsol hnorm x).1
      nlinarith [norm_nonneg (mgradient I f x)]
    have h3 := shrinkingSoliton_potential_le hsol hnorm p x
    linarith [show (1 / 4 : ℝ) * (dist p x + 2 * Real.sqrt (f p)) ^ 2 =
      ((1 / 2 : ℝ) * (dist p x + 2 * Real.sqrt (f p))) ^ 2 by ring]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * (dist p x + 2 * Real.sqrt (f p)) := by positivity
  exact (sq_le_sq₀ (norm_nonneg _) hnonneg).mp hsq

end UpperBounds

section CaoZhou

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
private theorem exists_parallelOrthonormalFrame_along_geodesic_sg
    {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ → M} {p : M}
    (hσ_geo : IsGeodesicCurve I σ) (hσ0 : σ 0 = p)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) :
    ∃ Eframe : ι → ∀ t, TangentSpace I (σ t),
      (∀ i, Eframe i 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0))) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (σ t) (Eframe i t))) ∧
      (∀ i t, alongCurve (leviCivitaConnection I M) σ (Eframe i) t = 0) ∧
      (∀ i j t, inner ℝ (Eframe i t) (Eframe j t) = if i = j then 1 else 0) := by
  have hσ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ := hσ_geo.contMDiff_infty
  have hpar_ex : ∀ i, ∃ W : ∀ t, TangentSpace I (σ t),
      W 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0)) ∧
      ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (W t)) ∧
      (∀ t : ℝ, alongCurve (leviCivitaConnection I M) σ W t = 0) := fun i ↦ by
    obtain ⟨W, hW0, hWsm, hWpar, -⟩ :=
      hσ_geo.exists_parallelSection_univ 0 (hσ0.symm ▸ b i : TangentSpace I (σ 0))
    exact ⟨W, hW0, hWsm, hWpar⟩
  let Eframe : ι → ∀ t, TangentSpace I (σ t) := fun i ↦ (hpar_ex i).choose
  have hEf0 : ∀ i, Eframe i 0 = (hσ0.symm ▸ b i : TangentSpace I (σ 0)) :=
    fun i ↦ (hpar_ex i).choose_spec.1
  have hEf_sm :
      ∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (Eframe i t)) :=
    fun i ↦ (hpar_ex i).choose_spec.2.1
  have hEf_par : ∀ i t, alongCurve (leviCivitaConnection I M) σ (Eframe i) t = 0 :=
    fun i ↦ (hpar_ex i).choose_spec.2.2
  refine ⟨Eframe, hEf0, hEf_sm, hEf_par, fun i j t ↦ ?_⟩
  have hconst :=
    (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurveWithin_eq_zero
      (s := univ) isPreconnected_univ
      (fun s _ ↦ ((hσ_smooth s).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      (fun s _ ↦ (differentiableAt_sectionCoord σ (Eframe i)
        ((hEf_sm i s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
      (fun s _ ↦ (differentiableAt_sectionCoord σ (Eframe j)
        ((hEf_sm j s).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt)
      (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hEf_par i s)
      (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hEf_par j s)
      (mem_univ t) (mem_univ 0)
  rw [hconst, hEf0 i, hEf0 j]
  have hcast : ∀ (q : M) (hq : q = p) (x y : TangentSpace I p),
      inner ℝ (hq.symm ▸ x : TangentSpace I q) (hq.symm ▸ y : TangentSpace I q) =
        inner ℝ x y := by
    intro q hq x y; subst hq; rfl
  rw [hcast (σ 0) hσ0 (b i) (b j), orthonormal_iff_ite.mp b.orthonormal i j]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private theorem sum_inner_curvatureTensor_eq_ricciTensor_sg
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : M}
    {e : ι → TangentSpace I q} (he : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ (TangentSpace I q))
    (v : TangentSpace I q) :
    ∑ i : ι, inner ℝ ((leviCivitaConnection I M).curvatureTensor q (e i) v v) (e i) =
      (leviCivitaConnection I M).ricciTensor q v v := by
  have horth : Orthonormal ℝ e := orthonormal_iff_ite.mpr he
  let b0 := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent hcard
  have hb0 : ∀ i, b0 i = e i := fun i ↦ by
    simp only [b0, coe_basisOfLinearIndependentOfCardEqFinrank]
  let bt : OrthonormalBasis ι ℝ (TangentSpace I q) :=
    b0.toOrthonormalBasis (by rwa [show (⇑b0 : ι → TangentSpace I q) = e from funext hb0])
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner q bt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbt : bt i = e i := by
    rw [Basis.coe_toOrthonormalBasis, hb0]
  rw [hbt, real_inner_comm]

private theorem shrinkingSoliton_lower_of_two_lt [CompleteSpace M]
    (hdim : 0 < Module.finrank ℝ E) {f : M → ℝ}
    (hsol : IsGradientRicciSoliton I f (1 / 2))
    (hnorm : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x + ‖mgradient I f x‖ ^ 2 = f x)
    {Mψ : ℝ} (hMψ : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ Mψ)
    (p x : M) (hL_gt : 2 < dist p x) :
    (dist p x - 2) / 2 ≤ 2 * (Module.finrank ℝ E : ℝ) * Mψ ^ 2 +
      (Real.sqrt (f p) + 1 / 2) + (Real.sqrt (f x) + 1 / 2) := by
  classical
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
  set L : ℝ := dist p x
  have hL_pos : 0 < L := by linarith
  have hcomp_p : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
  obtain ⟨v₀, hv₀_exp, hv₀_norm⟩ := exists_riemannianExp_eq_and_norm_eq_dist (I := I) hcomp_p x
  have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (hv₀_norm ▸ hL_pos.ne')
  set u : TangentSpace I p := ‖v₀‖⁻¹ • v₀
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv₀_ne
  let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
  have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurve_exp_smul_sg p u
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := hγ_geo.contMDiff_infty
  have hγ0 : γ 0 = p := by simp [γ]
  have hγL : γ L = x := by
    dsimp only [γ, L]; rw [← hv₀_norm, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv₀_ne), hv₀_exp]
  have hγ_speed : ∀ t : ℝ, ‖curveVelocity I γ t‖ = 1 := fun t ↦ by
    have heq : γ = maximalGeodesic I M p u := funext fun s ↦ riemannianExp_smul p u s
    have hJ : geodesicInterval I M p u = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, hcomp_p, preimage_univ]
    have h1 := norm_curveVelocityWithin_maximalGeodesic (I := I) (M := M) (p := p) (v := u)
      (hJ ▸ mem_univ t)
    rwa [hJ, curveVelocityWithin_univ, ← heq, hu_norm] at h1
  have hγ_dist : ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L, dist (γ s) (γ t) = |t - s| :=
    fun s hs t ht ↦ by
      have hmin : dist p (riemannianExp I M p (L • u)) = ‖L • u‖ := by
        rw [show riemannianExp I M p (L • u) = x from hγL, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg hL_pos.le]
      have hdist_st := dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hmin hs ht
      rw [hu_norm, mul_one, abs_sub_comm] at hdist_st
      exact hdist_st
  have hγ_icc : IsGeodesicCurveOn I γ (Icc 0 L) :=
    (isGeodesicCurveOn_univ.mpr hγ_geo).mono (uniqueDiffOn_Icc hL_pos) (subset_univ _)
  have hγ_min : pathELength I γ 0 L = ENNReal.ofReal (dist (γ 0) (γ L)) := by
    rw [hγ_icc.pathELength_eq isPreconnected_Icc ⟨le_rfl, hL_pos.le⟩ ⟨hL_pos.le, le_rfl⟩
      ⟨le_rfl, hL_pos.le⟩, ← ofReal_norm,
      curveVelocityWithin_subset (subset_univ _) (hγ_icc.uniqueDiffOn 0 ⟨le_rfl, hL_pos.le⟩)
        ((hγ_sm 0).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
      curveVelocityWithin_univ, hγ_speed 0, ENNReal.ofReal_one, one_mul, sub_zero, hγ0, hγL]
  have hdim_p : 0 < Module.finrank ℝ (TangentSpace I p) := by rwa [TauCeti.finrank_tangentSpace]
  let _ : Nonempty (Fin (Module.finrank ℝ (TangentSpace I p))) := Fin.pos_iff_nonempty.mp hdim_p
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  obtain ⟨Eframe, _, hEf_sm, hEf_par, hEf_inner⟩ :=
    exists_parallelOrthonormalFrame_along_geodesic_sg hγ_geo hγ0 b
  let φ : ℝ → ℝ := fun t ↦ Real.smoothTransition t * Real.smoothTransition (L - t)
  have hφ_sm : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_id))
  have hφ_0 : φ 0 = 0 := by simp [φ, Real.smoothTransition.zero_of_nonpos le_rfl]
  have hφ_L : φ L = 0 := by simp [φ, Real.smoothTransition.zero_of_nonpos le_rfl]
  have hφ_01_eq : ∀ t ∈ Icc (0 : ℝ) 1, φ t = Real.smoothTransition t := fun t ht ↦ by
    dsimp only [φ]
    rw [Real.smoothTransition.one_of_one_le (x := L - t) (by linarith [ht.2, hL_gt]), mul_one]
  have hφ_mid_eq : ∀ t ∈ Icc (1 : ℝ) (L - 1), φ t = 1 := fun t ht ↦ by
    dsimp only [φ]
    rw [Real.smoothTransition.one_of_one_le ht.1,
      Real.smoothTransition.one_of_one_le (x := L - t) (by linarith [ht.2, hL_gt]), mul_one]
  have hφ_tail_eq : ∀ t ∈ Icc (L - 1) L, φ t = Real.smoothTransition (L - t) := fun t ht ↦ by
    dsimp only [φ]
    rw [Real.smoothTransition.one_of_one_le (x := t) (by linarith [ht.1, hL_gt]), one_mul]
  have hφ_deriv_eq : ∀ t : ℝ, deriv φ t =
      deriv Real.smoothTransition t * Real.smoothTransition (L - t) -
        Real.smoothTransition t * deriv Real.smoothTransition (L - t) := fun t ↦ by
    have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.smoothTransition (L - s))
        (-deriv Real.smoothTransition (L - t)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ L - s) (-1 : ℝ) t := by
        simpa only [zero_sub] using (hasDerivAt_const t L).fun_sub (hasDerivAt_id' t)
      have hb : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (L - t)) (L - t) :=
        ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (L - t)).hasDerivAt
      exact ((hb.comp t ha).congr_deriv (mul_neg_one _)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hprod : HasDerivAt φ
        (deriv Real.smoothTransition t * Real.smoothTransition (L - t) +
          Real.smoothTransition t * -deriv Real.smoothTransition (L - t)) t :=
      h1.mul h2
    rw [hprod.deriv]; ring
  have hφ_d_01 : ∀ t ∈ Icc (0 : ℝ) 1, deriv φ t = deriv Real.smoothTransition t := fun t ht ↦ by
    rw [hφ_deriv_eq, Real.smoothTransition.one_of_one_le (x := L - t) (by linarith [ht.2, hL_gt]),
      deriv_smoothTransition_of_one_le (t := L - t) (by linarith [ht.2, hL_gt]),
      mul_one, mul_zero, sub_zero]
  have hφ_d_mid : ∀ t ∈ Icc (1 : ℝ) (L - 1), deriv φ t = 0 := fun t ht ↦ by
    rw [hφ_deriv_eq, deriv_smoothTransition_of_one_le ht.1,
      deriv_smoothTransition_of_one_le (t := L - t) (by linarith [ht.2, hL_gt]),
      zero_mul, mul_zero, sub_zero]
  have hφ_d_tail : ∀ t ∈ Icc (L - 1) L, deriv φ t = -deriv Real.smoothTransition (L - t) :=
    fun t ht ↦ by
      rw [hφ_deriv_eq, Real.smoothTransition.one_of_one_le (x := t) (by linarith [ht.1, hL_gt]),
        deriv_smoothTransition_of_one_le (t := t) (by linarith [ht.1, hL_gt]),
        zero_mul, one_mul, zero_sub]
  have hψ_deriv_nn : ∀ t : ℝ, 0 ≤ deriv Real.smoothTransition t := fun t ↦
    Real.smoothTransition.monotone.deriv_nonneg
  let cov := leviCivitaConnection I M
  have hidx_nonneg : ∀ i : Fin (Module.finrank ℝ (TangentSpace I p)),
      0 ≤ ∫ t in (0 : ℝ)..L, ((deriv φ t) ^ 2 - (φ t) ^ 2 *
        inner ℝ (cov.curvatureTensor (γ t) (Eframe i t) (curveVelocity I γ t)
          (curveVelocity I γ t)) (Eframe i t)) := fun i ↦ by
    let Vi : ∀ t, TangentSpace I (γ t) := fun t ↦ φ t • Eframe i t
    have hVi_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (Vi t)) :=
      (contMDiff_iff_contDiff.mpr hφ_sm).smul_totalSpace (hEf_sm i)
    have hnn := geodesicIndexForm_nonneg_of_pathELength_eq_ofReal_dist hL_pos.le hγ_icc hγ_min
      hVi_sm.contMDiffOn (by simp [Vi, hφ_0]) (by simp [Vi, hφ_L])
    rw [geodesicIndexForm_eq_integral_alongCurve isOpen_univ (subset_univ _)
      (hVi_sm.of_le (by simp)).contMDiffOn (hVi_sm.of_le (by simp)).contMDiffOn] at hnn
    refine hnn.trans_eq (intervalIntegral.integral_congr fun t _ ↦ ?_)
    have hEf_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (Eframe i) (γ t)) t :=
      differentiableAt_sectionCoord γ (Eframe i) ((hEf_sm i t).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hDtVi : alongCurve cov γ Vi t = deriv φ t • Eframe i t := by
      have hs := alongCurveWithin_smul cov γ (Eframe i) φ univ
        ((hφ_sm.differentiable (by simp) t).hasDerivAt.differentiableAt.differentiableWithinAt)
        hEf_coord.differentiableWithinAt
      simp only [alongCurveWithin_univ, derivWithin_univ] at hs
      change cov.alongCurve γ Vi t = deriv φ t • Eframe i t +
        φ t • (leviCivitaConnection I M).alongCurve γ (Eframe i) t at hs
      rwa [hEf_par i t, smul_zero, add_zero] at hs
    have hnorm_Ef : inner ℝ (Eframe i t) (Eframe i t) = 1 := by
      have h := hEf_inner i i t; simp only [↓reduceIte] at h; exact h
    rw [hDtVi, real_inner_smul_left, real_inner_smul_right, hnorm_Ef]
    dsimp only [Vi]
    simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  let term : Fin (Module.finrank ℝ (TangentSpace I p)) → ℝ → ℝ := fun i t ↦
    (deriv φ t) ^ 2 - (φ t) ^ 2 * inner ℝ (cov.curvatureTensor (γ t) (Eframe i t)
      (curveVelocity I γ t) (curveVelocity I γ t)) (Eframe i t)
  have hφd_cont : Continuous (deriv φ) :=
    (hφ_sm.of_le (by simp) : ContDiff ℝ 1 φ).continuous_deriv le_rfl
  have hint_each : ∀ i, IntervalIntegrable (term i) volume 0 L := fun i ↦ by
    have hvel_sm : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
        (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) (Icc 0 L) := by
      have hv : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (curveVelocityLiftWithin I γ univ) univ :=
        (isGeodesicCurveOn_univ.mpr hγ_geo).contMDiffOn_curveVelocityLiftWithin_infty
      refine (hv.mono (subset_univ _)).congr fun t _ ↦ ?_
      rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
    have hEf_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
        (fun t ↦ TotalSpace.mk' E (γ t) (Eframe i t)) (Icc 0 L) := (hEf_sm i).contMDiffOn
    have hcurv_cont : ContinuousOn (fun t ↦
        inner ℝ (cov.curvatureTensor (γ t) (Eframe i t)
          (curveVelocity I γ t) (curveVelocity I γ t)) (Eframe i t)) (Icc 0 L) :=
      continuousOn_inner_sectionAlong
        (contMDiffOn_curvatureTensor_sectionAlong cov hEf_on hvel_sm hvel_sm).continuousOn
        (hEf_sm i).continuous.continuousOn
    exact ((hφd_cont.pow 2).continuousOn.sub
      (((hφ_sm.continuous.pow 2).continuousOn).mul hcurv_cont)).intervalIntegrable_of_Icc hL_pos.le
  have hsum_Ric : ∀ t : ℝ,
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I p)),
        inner ℝ (cov.curvatureTensor (γ t) (Eframe i t)
          (curveVelocity I γ t) (curveVelocity I γ t)) (Eframe i t) =
        cov.ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t) := fun t ↦
    sum_inner_curvatureTensor_eq_ricciTensor_sg (fun i j ↦ hEf_inner i j t)
      (by rw [Fintype.card_fin, TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace])
      (curveVelocity I γ t)
  have hsum_nonneg : 0 ≤ ∫ t in (0 : ℝ)..L,
      ((Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2 -
        (φ t) ^ 2 * cov.ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) := by
    have hsum_ge0 : 0 ≤ ∑ i, ∫ t in (0 : ℝ)..L, term i t :=
      Finset.sum_nonneg fun i _ ↦ hidx_nonneg i
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint_each i] at hsum_ge0
    refine hsum_ge0.trans_eq (intervalIntegral.integral_congr fun t _ ↦ ?_)
    dsimp only [term]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hsum_Ric t, TauCeti.finrank_tangentSpace]
  have hRic_eq : ∀ t : ℝ,
      cov.ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t) =
        (1 / 2 : ℝ) - deriv (deriv (f ∘ γ)) t := fun t ↦ by
    have hsol_t := hsol.bakryEmeryRicci_eq (γ t) (curveVelocity I γ t) (curveVelocity I γ t)
    rw [bakryEmeryRicci_apply, real_inner_self_eq_norm_sq, hγ_speed t, one_pow, mul_one] at hsol_t
    let γt : ℝ → M := γ ∘ fun r ↦ (1 : ℝ) * r + t
    have hγt_geo : IsGeodesicCurve I γt := hγ_geo.comp_affine 1 t
    have hγt0 : γt 0 = γ t := by simp [γt]
    have hγt_vel0 :
        (hγt0 ▸ curveVelocity I γt 0 : TangentSpace I (γ t)) = curveVelocity I γ t := by
      have haff : HasDerivAt (fun r : ℝ ↦ (1 : ℝ) * r + t) 1 0 := by
        simpa only [one_mul] using ((hasDerivAt_id' 0).const_mul (1 : ℝ)).add_const t
      have hc := curveVelocity_comp haff ((hγ_sm (1 * 0 + t)).mdifferentiableAt (by simp))
      rw [show (1 : ℝ) * 0 + t = t by ring] at hc
      simp only [one_smul] at hc
      have hcast : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (w : TangentSpace I q₁),
          (hq ▸ w : TangentSpace I q₂) ≍ w := fun hq w ↦ by subst hq; rfl
      exact eq_of_heq ((hcast hγt0 (curveVelocity I γt 0)).trans (heq_of_eq hc))
    have h2 := hasDerivAt_deriv_comp_geodesic_eq_hessian
      (hsol.contMDiff.contMDiffAt.of_le (by simp)) hγt_geo hγt0
    rw [hγt_vel0] at h2
    have hshift : ∀ r : ℝ, deriv (f ∘ γ) (r + t) = deriv (f ∘ γt) r := fun r ↦ by
      have hcomp : f ∘ γt = fun s ↦ (f ∘ γ) (s + t) := funext fun s ↦ by simp [γt]
      rw [hcomp, deriv_comp_add_const]
    have h3 : HasDerivAt (deriv (f ∘ γ)) (hessian I f (γ t) (curveVelocity I γ t)
        (curveVelocity I γ t)) t := by
      let gshift : ℝ → ℝ := fun s ↦ s - t
      have hgshift : HasDerivAt gshift 1 t := (hasDerivAt_id' t).sub_const t
      have h2' : HasDerivAt (fun s ↦ deriv (f ∘ γ) (s + t))
          (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) (gshift t) := by
        simpa only [gshift, sub_self] using h2.congr_of_eventuallyEq (Eventually.of_forall hshift)
      have hsub : HasDerivAt (deriv (f ∘ γ))
          (hessian I f (γ t) (curveVelocity I γ t) (curveVelocity I γ t) * 1) t :=
        (h2'.comp t hgshift).congr_of_eventuallyEq
          (Eventually.of_forall fun y : ℝ ↦ by simp [gshift])
      simpa only [mul_one] using hsub
    linarith [h3.deriv]
  have hfg_sm : ContDiff ℝ ∞ (f ∘ γ) := (hsol.contMDiff.comp hγ_sm).contDiff
  have hfg_d1 : Continuous (deriv (f ∘ γ)) := hfg_sm.continuous_deriv (by simp)
  have hfg_d2 : Continuous (deriv (deriv (f ∘ γ))) := (hfg_sm.iterate_deriv 2).continuous
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2)
      volume 0 L := (continuous_const.mul (hφd_cont.pow 2)).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (φ t) ^ 2 * (1 / 2 : ℝ)) volume 0 L :=
    ((hφ_sm.continuous.pow 2).mul continuous_const).intervalIntegrable 0 L
  have hint3 : IntervalIntegrable (fun t : ℝ ↦ (φ t) ^ 2 * deriv (deriv (f ∘ γ)) t) volume 0 L :=
    ((hφ_sm.continuous.pow 2).mul hfg_d2).intervalIntegrable 0 L
  have hsplit_int : ∫ t in (0 : ℝ)..L,
      ((Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2 -
        (φ t) ^ 2 * cov.ricciTensor (γ t) (curveVelocity I γ t) (curveVelocity I γ t)) =
      (∫ t in (0 : ℝ)..L, (Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2) -
      (∫ t in (0 : ℝ)..L, (φ t) ^ 2 * (1 / 2 : ℝ)) +
      (∫ t in (0 : ℝ)..L, (φ t) ^ 2 * deriv (deriv (f ∘ γ)) t) := by
    simp_rw [hRic_eq, show ∀ a b c d : ℝ, a - b * (c - d) = a - b * c + b * d from
      fun _ _ _ _ ↦ by ring]
    rw [intervalIntegral.integral_add (hint1.sub hint2) hint3,
      intervalIntegral.integral_sub hint1 hint2]
  have hibp_cont : Continuous fun t : ℝ ↦ (2 * φ t * deriv φ t) * deriv (f ∘ γ) t :=
    ((continuous_const.mul hφ_sm.continuous).mul hφd_cont).mul hfg_d1
  have hibp : ∫ t in (0 : ℝ)..L, (φ t) ^ 2 * deriv (deriv (f ∘ γ)) t =
      -∫ t in (0 : ℝ)..L, (2 * φ t * deriv φ t) * deriv (f ∘ γ) t := by
    have hcu' : Continuous fun t : ℝ ↦ 2 * φ t * deriv φ t :=
      (continuous_const.mul hφ_sm.continuous).mul hφd_cont
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
      (u := fun t ↦ φ t ^ 2) (v := deriv (f ∘ γ))
      (u' := fun t ↦ 2 * φ t * deriv φ t) (v' := deriv (deriv (f ∘ γ)))
      (fun t _ ↦ ((hφ_sm.differentiable (by simp) t).hasDerivAt.pow 2).congr_deriv (by ring))
      (fun t _ ↦ ((hfg_sm.of_le (by simp)).differentiable_deriv_two t).hasDerivAt)
      (hcu'.intervalIntegrable (μ := volume) 0 L)
      (hfg_d2.intervalIntegrable (μ := volume) 0 L)
    rw [hφ_L, hφ_0, zero_pow two_ne_zero, zero_mul, zero_mul, sub_self, zero_sub] at h1
    exact h1
  have hderiv_term_le : ∫ t in (0 : ℝ)..L, (Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2 ≤
      2 * (Module.finrank ℝ E : ℝ) * Mψ ^ 2 := by
    have hi01 : IntervalIntegrable (fun t : ℝ ↦ (Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2)
        volume 0 1 := (continuous_const.mul (hφd_cont.pow 2)).intervalIntegrable 0 1
    have hi1m : IntervalIntegrable (fun t : ℝ ↦ (Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2)
        volume 1 (L - 1) := (continuous_const.mul (hφd_cont.pow 2)).intervalIntegrable 1 (L - 1)
    have himL : IntervalIntegrable (fun t : ℝ ↦ (Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2)
        volume (L - 1) L := (continuous_const.mul (hφd_cont.pow 2)).intervalIntegrable (L - 1) L
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi01.trans hi1m) himL,
      ← intervalIntegral.integral_add_adjacent_intervals hi01 hi1m]
    have hmid0 : ∫ t in (1 : ℝ)..(L - 1), (Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht; simp [hφ_d_mid t ht], intervalIntegral.integral_zero]
    have h01_le : ∫ t in (0 : ℝ)..1, (Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2 ≤
        (Module.finrank ℝ E : ℝ) * Mψ ^ 2 := by
      have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
          (Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2 ≤ (Module.finrank ℝ E : ℝ) * Mψ ^ 2 :=
        fun t ht ↦ by
          rw [hφ_d_01 t ht, ← sq_abs]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hMψ t) 2)
            (Nat.cast_nonneg _)
      calc ∫ t in (0 : ℝ)..1, (Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2
          ≤ ∫ _ in (0 : ℝ)..1, (Module.finrank ℝ E : ℝ) * Mψ ^ 2 :=
            intervalIntegral.integral_mono_on zero_le_one hi01 intervalIntegrable_const hpt
        _ = (Module.finrank ℝ E : ℝ) * Mψ ^ 2 := by simp
    have hmL_le : ∫ t in (L - 1)..L, (Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2 ≤
        (Module.finrank ℝ E : ℝ) * Mψ ^ 2 := by
      have hpt : ∀ t ∈ Icc (L - 1) L,
          (Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2 ≤ (Module.finrank ℝ E : ℝ) * Mψ ^ 2 :=
        fun t ht ↦ by
          rw [hφ_d_tail t ht, neg_sq, ← sq_abs]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hMψ (L - t)) 2)
            (Nat.cast_nonneg _)
      calc ∫ t in (L - 1)..L, (Module.finrank ℝ E : ℝ) * (deriv φ t) ^ 2
          ≤ ∫ _ in (L - 1)..L, (Module.finrank ℝ E : ℝ) * Mψ ^ 2 :=
            intervalIntegral.integral_mono_on (by linarith) himL intervalIntegrable_const hpt
        _ = (Module.finrank ℝ E : ℝ) * Mψ ^ 2 := by simp
    linarith
  have hmid_low : (L - 2) / 2 ≤ ∫ t in (0 : ℝ)..L, (φ t) ^ 2 * (1 / 2 : ℝ) := by
    have hi01 : IntervalIntegrable (fun t : ℝ ↦ (φ t) ^ 2 * (1 / 2 : ℝ)) volume 0 1 :=
      ((hφ_sm.continuous.pow 2).mul continuous_const).intervalIntegrable 0 1
    have hi1m : IntervalIntegrable (fun t : ℝ ↦ (φ t) ^ 2 * (1 / 2 : ℝ)) volume 1 (L - 1) :=
      ((hφ_sm.continuous.pow 2).mul continuous_const).intervalIntegrable 1 (L - 1)
    have himL : IntervalIntegrable (fun t : ℝ ↦ (φ t) ^ 2 * (1 / 2 : ℝ)) volume (L - 1) L :=
      ((hφ_sm.continuous.pow 2).mul continuous_const).intervalIntegrable (L - 1) L
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi01.trans hi1m) himL,
      ← intervalIntegral.integral_add_adjacent_intervals hi01 hi1m]
    have h01_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (φ t) ^ 2 * (1 / 2 : ℝ) :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ by positivity
    have hmL_nn : 0 ≤ ∫ t in (L - 1)..L, (φ t) ^ 2 * (1 / 2 : ℝ) :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦ by positivity
    have hmid_eq : ∫ t in (1 : ℝ)..(L - 1), (φ t) ^ 2 * (1 / 2 : ℝ) = (L - 2) / 2 := by
      have hc : ∫ t in (1 : ℝ)..(L - 1), (φ t) ^ 2 * (1 / 2 : ℝ) =
          ∫ _ in (1 : ℝ)..(L - 1), (1 / 2 : ℝ) := intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht; rw [hφ_mid_eq t ht, one_pow, one_mul]
      rw [hc, intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  have hibp_bound : -∫ t in (0 : ℝ)..L, (2 * φ t * deriv φ t) * deriv (f ∘ γ) t ≤
      (Real.sqrt (f p) + 1 / 2) + (Real.sqrt (f x) + 1 / 2) := by
    have hi01 := hibp_cont.intervalIntegrable (μ := volume) 0 1
    have hi1m := hibp_cont.intervalIntegrable (μ := volume) 1 (L - 1)
    have himL := hibp_cont.intervalIntegrable (μ := volume) (L - 1) L
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi01.trans hi1m) himL,
      ← intervalIntegral.integral_add_adjacent_intervals hi01 hi1m]
    have hmid0 : ∫ t in (1 : ℝ)..(L - 1), (2 * φ t * deriv φ t) * deriv (f ∘ γ) t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht; simp [hφ_d_mid t ht], intervalIntegral.integral_zero]
    have hd_f_bd : ∀ q t, t ∈ Icc (0 : ℝ) L →
        |deriv (f ∘ γ) t| ≤ (1 / 2 : ℝ) * (dist q (γ t) + 2 * Real.sqrt (f q)) :=
      fun q t _ ↦ by
        have hc := hasDerivAt_comp_curve_sg ((hsol.contMDiff (γ t)).mdifferentiableAt (by simp))
          ((hγ_sm t).mdifferentiableAt (by simp))
        rw [hc.deriv, ← inner_mgradient]
        exact (abs_real_inner_le_norm _ _).trans
          (by rw [hγ_speed t, mul_one]; exact norm_mgradient_le_shrinkingSoliton hsol hnorm q (γ t))
    have hφ2_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ φ s ^ 2) (2 * φ t * deriv φ t) t :=
      fun t ↦ ((hφ_sm.differentiable (by simp) t).hasDerivAt.pow 2).congr_deriv (by ring)
    have hcu' : Continuous fun t : ℝ ↦ 2 * φ t * deriv φ t :=
      (continuous_const.mul hφ_sm.continuous).mul hφd_cont
    have h01_bd : -∫ t in (0 : ℝ)..1, (2 * φ t * deriv φ t) * deriv (f ∘ γ) t ≤
        Real.sqrt (f p) + 1 / 2 := by
      rw [← intervalIntegral.integral_neg]
      have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
          -((2 * φ t * deriv φ t) * deriv (f ∘ γ) t) ≤
            (2 * φ t * deriv φ t) * (Real.sqrt (f p) + 1 / 2) := fun t ht ↦ by
        have htL : t ∈ Icc (0 : ℝ) L := ⟨ht.1, ht.2.trans (by linarith)⟩
        have hφ_nn : 0 ≤ 2 * φ t * deriv φ t := by
          rw [hφ_01_eq t ht, hφ_d_01 t ht]
          exact mul_nonneg (mul_nonneg zero_le_two (Real.smoothTransition.nonneg t))
            (hψ_deriv_nn t)
        have hd_le : -deriv (f ∘ γ) t ≤ Real.sqrt (f p) + 1 / 2 := by
          have h1 := hd_f_bd p t htL
          have hdist_pt : dist p (γ t) = t := by
            rw [← hγ0, hγ_dist 0 ⟨le_rfl, hL_pos.le⟩ t htL, sub_zero, abs_of_nonneg ht.1]
          rw [hdist_pt] at h1
          have h2 : |deriv (f ∘ γ) t| ≤ Real.sqrt (f p) + 1 / 2 := by
            linarith [ht.2]
          exact (neg_le_abs _).trans h2
        calc -((2 * φ t * deriv φ t) * deriv (f ∘ γ) t)
            = (2 * φ t * deriv φ t) * (-deriv (f ∘ γ) t) := by ring
          _ ≤ (2 * φ t * deriv φ t) * (Real.sqrt (f p) + 1 / 2) :=
              mul_le_mul_of_nonneg_left hd_le hφ_nn
      have hint_rhs : IntervalIntegrable
          (fun t : ℝ ↦ (2 * φ t * deriv φ t) * (Real.sqrt (f p) + 1 / 2)) volume 0 1 :=
        (hcu'.mul continuous_const).intervalIntegrable 0 1
      have hrhs_eq : ∫ t in (0 : ℝ)..1, (2 * φ t * deriv φ t) * (Real.sqrt (f p) + 1 / 2) =
          Real.sqrt (f p) + 1 / 2 := by
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ2_deriv t)
            (hcu'.intervalIntegrable 0 1),
          hφ_01_eq 1 ⟨zero_le_one, le_rfl⟩, Real.smoothTransition.one_of_one_le le_rfl,
          hφ_0, one_pow, zero_pow two_ne_zero, sub_zero, one_mul]
      exact (intervalIntegral.integral_mono_on zero_le_one hi01.neg hint_rhs hpt).trans_eq hrhs_eq
    have hmL_bd : -∫ t in (L - 1)..L, (2 * φ t * deriv φ t) * deriv (f ∘ γ) t ≤
        Real.sqrt (f x) + 1 / 2 := by
      rw [← intervalIntegral.integral_neg]
      have hpt : ∀ t ∈ Icc (L - 1) L,
          -((2 * φ t * deriv φ t) * deriv (f ∘ γ) t) ≤
            -(2 * φ t * deriv φ t) * (Real.sqrt (f x) + 1 / 2) := fun t ht ↦ by
        have htL : t ∈ Icc (0 : ℝ) L := ⟨by linarith [ht.1], ht.2⟩
        have hφ_np : 0 ≤ -(2 * φ t * deriv φ t) := by
          rw [hφ_tail_eq t ht, hφ_d_tail t ht]
          have : -(2 * Real.smoothTransition (L - t) * -deriv Real.smoothTransition (L - t)) =
              2 * Real.smoothTransition (L - t) * deriv Real.smoothTransition (L - t) := by ring
          rw [this]
          exact mul_nonneg (mul_nonneg zero_le_two (Real.smoothTransition.nonneg (L - t)))
            (hψ_deriv_nn (L - t))
        have hd_le : deriv (f ∘ γ) t ≤ Real.sqrt (f x) + 1 / 2 := by
          have h1 := hd_f_bd x t htL
          have hdist_xt : dist x (γ t) = L - t := by
            rw [← hγL, hγ_dist L ⟨hL_pos.le, le_rfl⟩ t htL, abs_sub_comm, abs_of_nonneg
              (sub_nonneg.mpr ht.2)]
          rw [hdist_xt] at h1
          have h2 : |deriv (f ∘ γ) t| ≤ Real.sqrt (f x) + 1 / 2 := by linarith [ht.1]
          exact (le_abs_self _).trans h2
        calc -((2 * φ t * deriv φ t) * deriv (f ∘ γ) t)
            = -(2 * φ t * deriv φ t) * deriv (f ∘ γ) t := by ring
          _ ≤ -(2 * φ t * deriv φ t) * (Real.sqrt (f x) + 1 / 2) :=
              mul_le_mul_of_nonneg_left hd_le hφ_np
      have hint_rhs : IntervalIntegrable
          (fun t : ℝ ↦ -(2 * φ t * deriv φ t) * (Real.sqrt (f x) + 1 / 2)) volume (L - 1) L :=
        (hcu'.neg.mul continuous_const).intervalIntegrable (L - 1) L
      have hrhs_eq : ∫ t in (L - 1)..L, -(2 * φ t * deriv φ t) * (Real.sqrt (f x) + 1 / 2) =
          Real.sqrt (f x) + 1 / 2 := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ2_deriv t)
            (hcu'.intervalIntegrable (L - 1) L),
          hφ_tail_eq (L - 1) ⟨le_rfl, by linarith⟩, hφ_L, zero_pow two_ne_zero,
          show L - (L - 1) = 1 by ring, Real.smoothTransition.one_of_one_le le_rfl,
          one_pow, zero_sub, neg_neg, one_mul]
      exact (intervalIntegral.integral_mono_on (by linarith) himL.neg hint_rhs hpt).trans_eq hrhs_eq
    linarith
  linarith

/-- **Cao--Zhou potential growth bounds**: on a complete preconnected boundaryless shrinking
gradient Ricci soliton $\mathrm{Ric} + \mathrm{Hess}\,f = \frac{1}{2} g$ normalized so that
$\mathrm{Scal} + |\nabla f|^2 = f$, for every $p \in M$ there exists $c_2 \ge 0$ such that for all
$x \in M$,
\[
  \frac{1}{4}\bigl(\max(d(p, x) - c_2, 0)\bigr)^2 \le f(x) \le \frac{1}{4}(d(p, x) + c_2)^2,
  \qquad
  |\nabla f(x)| \le \frac{1}{2}(d(p, x) + c_2).
\] -/
theorem shrinkingSoliton_caoZhou_bounds [PreconnectedSpace M] [CompleteSpace M] {f : M → ℝ}
    (hsol : IsGradientRicciSoliton I f (1 / 2))
    (hnorm : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x + ‖mgradient I f x‖ ^ 2 = f x)
    (p : M) :
    ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ∀ x : M,
      (1 / 4 : ℝ) * (max (dist p x - c₂) 0) ^ 2 ≤ f x ∧
      f x ≤ (1 / 4 : ℝ) * (dist p x + c₂) ^ 2 ∧
      ‖mgradient I f x‖ ≤ (1 / 2 : ℝ) * (dist p x + c₂) := by
  obtain ⟨Mψ0, hMψ0⟩ := exists_forall_abs_deriv_smoothTransition_le
  set Mψ : ℝ := max 0 Mψ0
  have hMψ : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ Mψ := fun t ↦
    (hMψ0 t).trans (le_max_right _ _)
  set c₂ : ℝ := max (2 * Real.sqrt (f p))
    (4 * (Module.finrank ℝ E : ℝ) * Mψ ^ 2 + 2 * Real.sqrt (f p) + 4)
  have hc₂_nn : 0 ≤ c₂ := le_trans (by positivity) (le_max_left _ _)
  have hc₂_1 : 2 * Real.sqrt (f p) ≤ c₂ := le_max_left _ _
  have hc₂_2 : 4 * (Module.finrank ℝ E : ℝ) * Mψ ^ 2 + 2 * Real.sqrt (f p) + 4 ≤ c₂ :=
    le_max_right _ _
  refine ⟨c₂, hc₂_nn, fun x ↦ ?_⟩
  have hnn_x : 0 ≤ f x := (norm_mgradient_le_sqrt_of_isGradientRicciSoliton_half hsol hnorm x).1
  have hupp_pot : f x ≤ (1 / 4 : ℝ) * (dist p x + c₂) ^ 2 := by
    refine (shrinkingSoliton_potential_le hsol hnorm p x).trans ?_
    have hsum_nn : 0 ≤ dist p x + 2 * Real.sqrt (f p) := by positivity
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_nn (by linarith) 2) (by norm_num)
  have hupp_grad : ‖mgradient I f x‖ ≤ (1 / 2 : ℝ) * (dist p x + c₂) :=
    (norm_mgradient_le_shrinkingSoliton hsol hnorm p x).trans (by linarith)
  refine ⟨?_, hupp_pot, hupp_grad⟩
  rcases eq_or_lt_of_le (Nat.zero_le (Module.finrank ℝ E)) with hdim0 | hdim
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim0.symm
    have hp_open : IsOpen ({p} : Set M) := by
      have hsrc : (chartAt H p).source = {p} := by
        ext q; refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ mem_chart_source H p⟩
        apply (extChartAt I p).injOn
        · rwa [extChartAt_source]
        · rw [extChartAt_source]; exact mem_chart_source H p
        · exact Subsingleton.elim _ _
      exact hsrc ▸ (chartAt H p).open_source
    have huniv : ({p} : Set M) = Set.univ :=
      IsClopen.eq_univ ⟨isClosed_singleton, hp_open⟩ (singleton_nonempty p)
    have hx_eq_p : x = p := mem_singleton_iff.mp (huniv ▸ mem_univ x)
    subst hx_eq_p
    rw [dist_self, zero_sub, max_eq_right (neg_nonpos.mpr hc₂_nn), zero_pow two_ne_zero, mul_zero]
    exact hnn_x
  · by_cases hle2 : dist p x ≤ 2
    · have h4 : (4 : ℝ) ≤ c₂ := by
        linarith [hc₂_2, show 0 ≤ 4 * (Module.finrank ℝ E : ℝ) * Mψ ^ 2 + 2 * Real.sqrt (f p)
          by positivity]
      have hsub0 : dist p x - c₂ ≤ 0 := by linarith
      rw [max_eq_right hsub0, zero_pow two_ne_zero, mul_zero]
      exact hnn_x
    · have hlt2 : 2 < dist p x := lt_of_not_ge hle2
      have hlow := shrinkingSoliton_lower_of_two_lt hdim hsol hnorm hMψ p x hlt2
      have hsqrt_ge : (dist p x - c₂) / 2 ≤ Real.sqrt (f x) := by linarith
      by_cases hsign : dist p x - c₂ ≤ 0
      · rw [max_eq_right hsign, zero_pow two_ne_zero, mul_zero]; exact hnn_x
      · have hpos : 0 < dist p x - c₂ := lt_of_not_ge hsign
        rw [max_eq_left hpos.le]
        have hsq : ((dist p x - c₂) / 2) ^ 2 ≤ (Real.sqrt (f x)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsqrt_ge 2
        rw [Real.sq_sqrt hnn_x] at hsq
        linarith [show (1 / 4 : ℝ) * (dist p x - c₂) ^ 2 = ((dist p x - c₂) / 2) ^ 2 by ring]

/-- **Global minimum attainment**: on any nonempty complete preconnected boundaryless shrinking
gradient Ricci soliton $\mathrm{Ric} + \mathrm{Hess}\,f = \frac{1}{2} g$ (without normalizing $f$),
the potential $f$ attains its global minimum at some $x_0 \in M$, where $\nabla f(x_0) = 0$. -/
theorem exists_isMin_of_isGradientRicciSoliton_half [PreconnectedSpace M] [Nonempty M]
    [CompleteSpace M] {f : M → ℝ} (hsol : IsGradientRicciSoliton I f (1 / 2)) :
    ∃ x₀ : M, IsMinOn f Set.univ x₀ ∧ mgradient I f x₀ = 0 := by
  have _ : ProperSpace M := properSpace_of_completeSpace I
  obtain ⟨p⟩ := ‹Nonempty M›
  obtain ⟨c, hsol_c, hnorm_c⟩ := exists_normalized_isGradientRicciSoliton_half hsol
  obtain ⟨c₂, hc₂_nn, hc₂⟩ := shrinkingSoliton_caoZhou_bounds hsol_c hnorm_c p
  set R : ℝ := c₂ + 2 * Real.sqrt (max 0 (f p + c)) + 1
  have hR_nn : 0 ≤ R := by positivity
  obtain ⟨x₀, hx₀_ball, hx₀_min⟩ := (isCompact_closedBall p R).exists_isMinOn
    (nonempty_closedBall.mpr hR_nn) hsol.contMDiff.continuous.continuousOn
  have hx₀_univ : IsMinOn f Set.univ x₀ := fun y _ ↦ by
    by_cases hy : y ∈ closedBall p R
    · exact hx₀_min hy
    · have hgt : R < dist p y := by rwa [mem_closedBall, dist_comm, not_le] at hy
      have hpos : 0 < dist p y - c₂ := by linarith [Real.sqrt_nonneg (max 0 (f p + c))]
      have hlow := (hc₂ y).1
      rw [max_eq_left hpos.le] at hlow
      have hsq_strict : (Real.sqrt (max 0 (f p + c))) ^ 2 < ((dist p y - c₂) / 2) ^ 2 := by
        have h1 : Real.sqrt (max 0 (f p + c)) < (dist p y - c₂) / 2 := by linarith
        exact pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
      rw [Real.sq_sqrt (le_max_left _ _)] at hsq_strict
      have hfp_lt : f p < f y := by
        have hfp_le : f p + c ≤ max 0 (f p + c) := le_max_right _ _
        linarith [show (1 / 4 : ℝ) * (dist p y - c₂) ^ 2 = ((dist p y - c₂) / 2) ^ 2 by ring]
      have hp_mem : p ∈ closedBall p R := mem_closedBall_self hR_nn
      exact (hx₀_min hp_mem).trans hfp_lt.le
  refine ⟨x₀, hx₀_univ, ?_⟩
  symm; rw [eq_mgradient_iff]; intro v
  rw [inner_zero_left]
  let γ : ℝ → M := fun t ↦ riemannianExp I M x₀ (t • v)
  have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurve_exp_smul_sg x₀ v
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hvel0 : (hγ0 ▸ curveVelocity I γ 0 : TangentSpace I x₀) = v := by
    have hcomp : expDomain I M x₀ = univ := expDomain_eq_univ_of_completeSpace x₀
    have heq : γ = maximalGeodesic I M x₀ v := funext fun s ↦ riemannianExp_smul x₀ v s
    have hJ : geodesicInterval I M x₀ v = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, hcomp, preimage_univ]
    have hvel := (isGeodesicCurveOnFrom_maximalGeodesic x₀ v).velocity_heq
    rw [hJ, curveVelocityWithin_univ, ← heq] at hvel
    have hcast : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (w : TangentSpace I q₁),
        (hq ▸ w : TangentSpace I q₂) ≍ w := fun hq w ↦ by subst hq; rfl
    exact eq_of_heq ((hcast hγ0 (curveVelocity I γ 0)).trans hvel)
  have hmin0 : IsLocalMin (f ∘ γ) 0 := by
    filter_upwards with t
    simp only [Function.comp_apply, hγ0]
    exact hx₀_univ (mem_univ (γ t))
  have hderiv := hasDerivAt_comp_curve_sg ((hsol.contMDiff (γ 0)).mdifferentiableAt (by simp))
    ((hγ_geo.contMDiff_infty 0).mdifferentiableAt (by simp))
  have hd0 : deriv (f ∘ γ) 0 = 0 := hmin0.deriv_eq_zero
  rw [hderiv.deriv] at hd0
  have hcast : ∀ (q : M) (hq : q = x₀) (w : TangentSpace I q),
      mvfderiv I f q w = mvfderiv I f x₀ (hq ▸ w) := fun q hq w ↦ by subst hq; rfl
  rw [hcast (γ 0) hγ0 (curveVelocity I γ 0), hvel0] at hd0
  exact hd0.symm

end CaoZhou

section Witnesses

private theorem mgradient_norm_sq_euclidean {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    mgradient (𝓡 d) (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x =
      (tangentSpaceCastModel (𝓡 d) x).symm ((2 : ℝ) • x) := by
  symm; rw [eq_mgradient_iff]; intro v
  rw [inner_tangentSpace_vectorSpace, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    fderiv_norm_sq_apply]
  change inner ℝ (tangentSpaceCastModel (𝓡 d) x
      ((tangentSpaceCastModel (𝓡 d) x).symm ((2 : ℝ) • x)))
      (NormedSpace.fromTangentSpace x v) = _
  simp [real_inner_smul_left]

/-- **Euclidean shrinking Gaussian soliton witness**: on `EuclideanSpace ℝ (Fin d)`, the potential
$f(x) = \frac{1}{4}\|x\|^2$ satisfies `IsGradientRicciSoliton (𝓡 d) f (1 / 2)` with normalized
identity $\mathrm{Scal} + |\nabla f|^2 = f$, global minimum at $0$, and Cao--Zhou constant
$c_2 = 0$. -/
theorem isGradientRicciSoliton_shrinking_gaussian_euclideanSpace (d : ℕ) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2
    IsGradientRicciSoliton (𝓡 d) f (1 / 2) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        (leviCivitaConnection (𝓡 d) (EuclideanSpace ℝ (Fin d))).scalarCurvature x +
          ‖mgradient (𝓡 d) f x‖ ^ 2 = f x) ∧
      IsMinOn f Set.univ 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        (1 / 4 : ℝ) * (max (dist 0 x - 0) 0) ^ 2 ≤ f x ∧
        f x ≤ (1 / 4 : ℝ) * (dist 0 x + 0) ^ 2 ∧
        ‖mgradient (𝓡 d) f x‖ ≤ (1 / 2 : ℝ) * (dist 0 x + 0)) := by
  intro f
  have hf_eq : f = fun x : EuclideanSpace ℝ (Fin d) ↦ ((1 / 2 : ℝ) / 2) * ‖x‖ ^ 2 := by
    ext x; dsimp only [f]; ring
  have hsol : IsGradientRicciSoliton (𝓡 d) f (1 / 2) := by
    rw [hf_eq]; exact TauCeti.Manifold.isGradientRicciSoliton_gaussian_euclideanSpace d (1 / 2)
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin d), ‖mgradient (𝓡 d) f x‖ = (1 / 2 : ℝ) * ‖x‖ :=
    fun x ↦ by
      have hsmul : f = (1 / 4 : ℝ) • fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 := rfl
      rw [hsmul, mgradient_smul, Pi.smul_apply, mgradient_norm_sq_euclidean x,
        norm_smul, norm_tangentSpace_vectorSpace]
      have hnorm : ‖(tangentSpaceCastModel (𝓡 d) x)
          ((tangentSpaceCastModel (𝓡 d) x).symm ((2 : ℝ) • x))‖ = ‖(2 : ℝ) • x‖ :=
        congrArg norm (ContinuousLinearEquiv.apply_symm_apply _ _)
      change |(1 / 4 : ℝ)| * ‖(tangentSpaceCastModel (𝓡 d) x)
          ((tangentSpaceCastModel (𝓡 d) x).symm ((2 : ℝ) • x))‖ = (1 / 2 : ℝ) * ‖x‖
      rw [hnorm, norm_smul, Real.norm_of_nonneg (by norm_num), abs_of_nonneg (by norm_num)]
      ring
  refine ⟨hsol, fun x ↦ ?_, fun y _ ↦ ?_, fun x ↦ ?_⟩
  · rw [scalarCurvature_leviCivitaConnection_model_space, zero_add, hgrad x]
    dsimp only [f]; ring
  · dsimp only [f]; simp only [norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (by norm_num) (sq_nonneg _)
  · simp only [sub_zero, add_zero, dist_zero_left]
    rw [max_eq_left (norm_nonneg x), hgrad x]
    exact ⟨le_rfl, le_rfl, le_rfl⟩

end Witnesses

end Manifold
