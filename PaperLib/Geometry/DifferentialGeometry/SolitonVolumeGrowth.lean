module

public import PaperLib.Geometry.DifferentialGeometry.SolitonScalarPositivity
public import PaperLib.Geometry.Riemannian.BallAnnulusBounds

import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov
import PaperLib.Geometry.Riemannian.WeightedBishopGromov.SmoothCutoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Steady Soliton Gradient Bounds and Infinite Volume Theorems

Formalizes the uniform gradient bound on complete connected steady gradient Ricci solitons, Yau's
infinite-volume theorem for complete connected noncompact manifolds with $\mathrm{Ric} \ge 0$, the
Munteanu--\v{S}e\v{s}um infinite-volume theorem for complete connected noncompact steady gradient
Ricci solitons, and concrete Euclidean and flat-torus witnesses.

## Main declarations

- `Manifold.norm_mgradient_le_of_isGradientRicciSoliton_zero`: uniform gradient bound on complete
  connected steady gradient Ricci solitons.
- `Manifold.riemannianVolume_univ_eq_top_of_ricciTensor_nonneg`: Yau's infinite-volume theorem for
  complete connected noncompact manifolds with $\mathrm{Ric} \ge 0$.
- `Manifold.riemannianVolume_univ_eq_top_of_isGradientRicciSoliton_zero`: Munteanu--\v{S}e\v{s}um
  infinite-volume theorem for complete connected noncompact steady gradient Ricci solitons.
- `Manifold.isGradientRicciSoliton_gaussian_euclideanSpace_two`,
  `Manifold.isGradientRicciSoliton_linear_euclideanSpace_one`,
  `Manifold.not_riemannianVolume_univ_eq_top_flatRiemannian_one`: Euclidean and flat-torus
  non-vacuity and compactness-sharpness witnesses.

## Source correspondence

- `\label{sec:soliton-volume-growth}`:
  `Manifold.norm_mgradient_le_of_isGradientRicciSoliton_zero`,
  `Manifold.riemannianVolume_univ_eq_top_of_ricciTensor_nonneg`,
  `Manifold.riemannianVolume_univ_eq_top_of_isGradientRicciSoliton_zero`,
  `Manifold.isGradientRicciSoliton_gaussian_euclideanSpace_two`,
  `Manifold.isGradientRicciSoliton_linear_euclideanSpace_one`,
  `Manifold.not_riemannianVolume_univ_eq_top_flatRiemannian_one`
- `\label{subsec:steady-soliton-volume}`:
  `Manifold.norm_mgradient_le_of_isGradientRicciSoliton_zero`,
  `Manifold.riemannianVolume_univ_eq_top_of_ricciTensor_nonneg`,
  `Manifold.riemannianVolume_univ_eq_top_of_isGradientRicciSoliton_zero`
- `\label{cor:steady-soliton-grad-bound}`:
  `Manifold.norm_mgradient_le_of_isGradientRicciSoliton_zero`
- `\label{thm:yau-infinite-volume}`:
  `Manifold.riemannianVolume_univ_eq_top_of_ricciTensor_nonneg`
- `\label{thm:munteanu-sesum-infinite-volume}`:
  `Manifold.riemannianVolume_univ_eq_top_of_isGradientRicciSoliton_zero`
- `\label{subsec:soliton-witnesses}`:
  `Manifold.isGradientRicciSoliton_gaussian_euclideanSpace_two`,
  `Manifold.isGradientRicciSoliton_linear_euclideanSpace_one`,
  `Manifold.not_riemannianVolume_univ_eq_top_flatRiemannian_one`
- `\label{prop:soliton-witnesses}`:
  `Manifold.isGradientRicciSoliton_gaussian_euclideanSpace_two`,
  `Manifold.isGradientRicciSoliton_linear_euclideanSpace_one`,
  `Manifold.not_riemannianVolume_univ_eq_top_flatRiemannian_one`
-/

public section

noncomputable section

namespace Manifold

open Bundle CovariantDerivative Filter Function MeasureTheory Metric Module Set TauCeti
  TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology
open scoped PaperLib.Geometry.Riemannian

private lemma hasDerivAt_comp_curve_vg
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

section SteadyVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem isGeodesicCurve_exp_smul [CompleteSpace M] (q : M) (w : TangentSpace I q) :
    IsGeodesicCurve I (fun s : ℝ ↦ riemannianExp I M q (s • w)) := by
  have hJ : geodesicInterval I M q w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace q,
      preimage_univ]
  have heq : (fun s : ℝ ↦ riemannianExp I M q (s • w)) = maximalGeodesic I M q w :=
    funext fun s ↦ riemannianExp_smul q w s
  rw [heq, ← isGeodesicCurveOn_univ, ← hJ]
  exact (isGeodesicCurveOnFrom_maximalGeodesic q w).isGeodesicCurveOn

/-- **Uniform gradient bound on steady gradient Ricci solitons**: on a complete connected
boundaryless steady soliton $\mathrm{Ric} + \mathrm{Hess}\,f = 0$, the quantity
$\mathrm{Scal}(p) + |\nabla f(p)|^2$ is nonnegative and bounds $|\nabla f(x)|$ uniformly:
$|\nabla f(x)| \le \sqrt{\mathrm{Scal}(p) + |\nabla f(p)|^2}$. -/
theorem norm_mgradient_le_of_isGradientRicciSoliton_zero [PreconnectedSpace M] [CompleteSpace M]
    {f : M → ℝ} (hsol : IsGradientRicciSoliton I f 0) (p x : M) :
    0 ≤ (leviCivitaConnection I M).scalarCurvature p + ‖mgradient I f p‖ ^ 2 ∧
      ‖mgradient I f x‖ ≤
        Real.sqrt ((leviCivitaConnection I M).scalarCurvature p + ‖mgradient I f p‖ ^ 2) := by
  have hSx : 0 ≤ (leviCivitaConnection I M).scalarCurvature x :=
    scalarCurvature_nonneg_of_isGradientRicciSoliton hsol le_rfl x
  have hcons := hsol.scalarCurvature_add_norm_sq_sub_eq x p
  simp only [zero_mul, mul_zero, sub_zero] at hcons
  have hnn : 0 ≤ (leviCivitaConnection I M).scalarCurvature p + ‖mgradient I f p‖ ^ 2 := by
    rw [← hcons]; positivity
  refine ⟨hnn, ?_⟩
  have hsq : ‖mgradient I f x‖ ^ 2 ≤
      (leviCivitaConnection I M).scalarCurvature p + ‖mgradient I f p‖ ^ 2 := by
    linarith
  exact Real.le_sqrt_of_sq_le hsq

section WithMeasure

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Yau's infinite-volume theorem**: every complete connected noncompact boundaryless smooth
Riemannian manifold with $\mathrm{Ric} \ge 0$ has infinite Riemannian volume $V_g(M) = \infty$. -/
theorem riemannianVolume_univ_eq_top_of_ricciTensor_nonneg
    [ConnectedSpace M] [NoncompactSpace M] [CompleteSpace M]
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v) :
    TauCeti.riemannianVolume I M Set.univ = ⊤ := by
  classical
  have _ : ProperSpace M := properSpace_of_completeSpace I
  obtain ⟨p⟩ := ‹ConnectedSpace M›.toNonempty
  rcases Nat.lt_trichotomy (Module.finrank ℝ E) 1 with hdim0 | hdim1 | hdim2
  · have hdim_eq0 : Module.finrank ℝ E = 0 := Nat.lt_one_iff.mp hdim0
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim_eq0
    have hp_open : IsOpen ({p} : Set M) := by
      have hsrc : (chartAt H p).source = {p} := by
        ext q; refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ mem_chart_source H p⟩
        apply (extChartAt I p).injOn
        · rwa [extChartAt_source]
        · rw [extChartAt_source]; exact mem_chart_source H p
        · exact Subsingleton.elim _ _
      exact hsrc ▸ (chartAt H p).open_source
    have hclopen : IsClopen ({p} : Set M) := ⟨isClosed_singleton, hp_open⟩
    have huniv : ({p} : Set M) = Set.univ := hclopen.eq_univ (singleton_nonempty p)
    have hsubM : Subsingleton M := ⟨fun a b ↦ by
      have ha : a ∈ ({p} : Set M) := huniv ▸ mem_univ a
      have hb : b ∈ ({p} : Set M) := huniv ▸ mem_univ b
      rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]⟩
    exact absurd (inferInstance : CompactSpace M) (not_compactSpace_iff.mpr inferInstance)
  · have hfin_p : Module.finrank ℝ (TangentSpace I p) = 1 :=
      (TauCeti.finrank_tangentSpace (I := I) p).trans hdim1
    have hne_fin : Nonempty (Fin (Module.finrank ℝ (TangentSpace I p))) :=
      ⟨⟨0, by rw [hfin_p]; exact zero_lt_one⟩⟩
    let u : TangentSpace I p :=
      stdOrthonormalBasis ℝ (TangentSpace I p) ⟨0, by rw [hfin_p]; exact zero_lt_one⟩
    have hu_norm : ‖u‖ = 1 := (stdOrthonormalBasis ℝ (TangentSpace I p)).orthonormal.1 _
    let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
    have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurve_exp_smul p u
    have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := hγ_geo.contMDiff_infty
    have hγ_speed : ∀ t : ℝ, ‖curveVelocity I γ t‖ = 1 := fun t ↦ by
      have hcomp_p : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
      have heq : γ = maximalGeodesic I M p u := funext fun s ↦ riemannianExp_smul p u s
      have hJ : geodesicInterval I M p u = univ := by
        rw [geodesicInterval_eq_preimage_expDomain, hcomp_p, preimage_univ]
      have h1 := norm_curveVelocityWithin_maximalGeodesic (I := I) (M := M) (p := p) (v := u)
        (hJ ▸ mem_univ t)
      rwa [hJ, curveVelocityWithin_univ, ← heq, hu_norm] at h1
    have hγ_mfderiv_inj : ∀ t : ℝ, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I γ t) :=
      fun t (a b : ℝ) hab ↦ by
        have h1 : (mfderiv 𝓘(ℝ, ℝ) I γ t) a = a • curveVelocity I γ t := by
          have ha1 : (a : TangentSpace 𝓘(ℝ, ℝ) t) = a • (1 : TangentSpace 𝓘(ℝ, ℝ) t) :=
            (mul_one a).symm
          nth_rw 1 [ha1]; rw [map_smul, curveVelocity_apply]; rfl
        have h2 : (mfderiv 𝓘(ℝ, ℝ) I γ t) b = b • curveVelocity I γ t := by
          have hb1 : (b : TangentSpace 𝓘(ℝ, ℝ) t) = b • (1 : TangentSpace 𝓘(ℝ, ℝ) t) :=
            (mul_one b).symm
          nth_rw 1 [hb1]; rw [map_smul, curveVelocity_apply]; rfl
        rw [h1, h2, ← sub_eq_zero, ← sub_smul] at hab
        have hn0 := congrArg norm hab
        rw [norm_smul, hγ_speed t, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero] at hn0
        exact sub_eq_zero.mp hn0
    have hγ_ld1 : IsLocalDiffeomorph 𝓘(ℝ, ℝ) I 1 γ := fun t ↦
      TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (hγ_sm.of_le (by simp)).contMDiffOn
        isOpen_univ (mem_univ t) BoundarylessManifold.isInteriorPoint le_rfl (hγ_mfderiv_inj t)
        (by simpa [Module.finrank_self] using hdim1.symm)
    have hγ_inj : Function.Injective γ := by
      intro t₁ t₂ h12
      by_contra hne
      wlog hlt : t₁ < t₂ generalizing t₁ t₂
      · exact this h12.symm (Ne.symm hne) ((lt_or_gt_of_ne hne).resolve_left hlt)
      have hfin_t1 : Module.finrank ℝ (TangentSpace I (γ t₁)) = 1 :=
        (TauCeti.finrank_tangentSpace (I := I) (γ t₁)).trans hdim1
      let e₀ : TangentSpace I (γ t₁) := curveVelocity I γ t₁
      let v : TangentSpace I (γ t₁) := h12 ▸ curveVelocity I γ t₂
      have he₀_norm : ‖e₀‖ = 1 := hγ_speed t₁
      have hnorm_cast : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (w : TangentSpace I q₂),
          ‖(hq ▸ w : TangentSpace I q₁)‖ = ‖w‖ := by rintro _ _ rfl _; rfl
      have hv_norm : ‖v‖ = 1 := by
        dsimp only [v]; rw [hnorm_cast h12 (curveVelocity I γ t₂), hγ_speed t₂]
      have horth : Orthonormal ℝ (fun _ : Fin 1 ↦ e₀) := by
        rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j
        simp [he₀_norm]
      let b1 := OrthonormalBasis.mk horth
        (horth.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hfin_t1])).ge
      have hv_repr : v = inner ℝ e₀ v • e₀ := by
        have hr := (b1.sum_repr' v).symm
        simpa [b1] using hr
      have hc_sq : (inner ℝ e₀ v) ^ 2 = 1 := by
        have hn := congrArg (fun z : TangentSpace I (γ t₁) ↦ ‖z‖ ^ 2) hv_repr
        rw [hv_norm, one_pow, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs] at hn
        exact hn.symm
      rcases sq_eq_one_iff.mp hc_sq with hplus | hminus
      · have hv_eq : (h12 ▸ curveVelocity I γ t₂ : TangentSpace I (γ t₁)) = e₀ := by
          change v = e₀; rw [hv_repr, hplus, one_smul]
        let δ : ℝ := t₂ - t₁
        let σ : ℝ → M := γ ∘ fun s : ℝ ↦ (1 : ℝ) * s + δ
        have hσ_geo : IsGeodesicCurve I σ := hγ_geo.comp_affine 1 δ
        have hσt1 : σ t₁ = γ t₁ := by simp [σ, δ, h12]
        have hσ_vel : curveVelocity I σ t₁ = (hσt1 ▸ e₀ : TangentSpace I (σ t₁)) := by
          have haff : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) * s + δ) 1 t₁ := by
            simpa only [one_mul] using ((hasDerivAt_id' t₁).const_mul (1 : ℝ)).add_const δ
          have hc := curveVelocity_comp haff ((hγ_sm (1 * t₁ + δ)).mdifferentiableAt (by simp))
          have hc' : curveVelocity I σ t₁ = curveVelocity I γ t₂ := by
            rw [show (1 : ℝ) * t₁ + δ = t₂ by dsimp [δ]; ring, one_smul] at hc
            exact hc
          have hcast : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (w : TangentSpace I q₂),
              (hq ▸ w : TangentSpace I q₁) ≍ w := by rintro _ _ rfl _; rfl
          have heq_vel : HEq (curveVelocity I σ t₁) e₀ :=
            (heq_of_eq hc').trans ((hcast h12 (curveVelocity I γ t₂)).symm.trans (heq_of_eq hv_eq))
          exact eq_of_heq (heq_vel.trans (hcast hσt1 e₀).symm)
        have hper : ∀ s : ℝ, γ (s + δ) = γ s := fun s ↦ by
          have hheq : curveVelocityLiftWithin I σ univ t₁ =
              curveVelocityLiftWithin I γ univ t₁ := by
            rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
              curveVelocityWithin_univ, curveVelocityWithin_univ]
            refine TotalSpace.ext (by simp [σ, δ, h12]) ?_
            rw [hσ_vel]; exact eqRec_heq _ _
          have heq := (isGeodesicCurveOn_univ.mpr hσ_geo).eqOn_of_curveVelocityLiftWithin_eq
            (isGeodesicCurveOn_univ.mpr hγ_geo) isPreconnected_univ (mem_univ t₁) hheq (mem_univ s)
          simpa [σ, one_mul] using heq
        have hper_z : ∀ (k : ℤ) (s : ℝ), γ (s + (k : ℝ) * δ) = γ s := fun k s ↦ by
          induction k using Int.induction_on generalizing s with
          | zero => simp
          | succ k ih =>
            calc γ (s + ((k + 1 : ℤ) : ℝ) * δ) = γ ((s + (k : ℝ) * δ) + δ) := by
                  push_cast; ring_nf
              _ = γ (s + (k : ℝ) * δ) := hper _
              _ = γ s := ih s
          | pred k ih =>
            have hstep := hper (s + ((-k - 1 : ℤ) : ℝ) * δ)
            have hadd : s + ((-k - 1 : ℤ) : ℝ) * δ + δ = s + ((-k : ℤ) : ℝ) * δ := by
              push_cast; ring
            rw [hadd] at hstep
            exact hstep.symm.trans (ih s)
        have hrange_eq : range γ = γ '' Icc t₁ t₂ := by
          refine subset_antisymm ?_ (image_subset_range _ _)
          rintro _ ⟨s, rfl⟩
          have hδ_pos : 0 < δ := sub_pos.mpr hlt
          let k : ℤ := ⌊(s - t₁) / δ⌋
          refine ⟨s - (k : ℝ) * δ, ?_, ?_⟩
          · have hk1 : (k : ℝ) ≤ (s - t₁) / δ := Int.floor_le _
            have hk2 : (s - t₁) / δ < (k : ℝ) + 1 := Int.lt_floor_add_one _
            rw [le_div_iff₀ hδ_pos] at hk1
            rw [div_lt_iff₀ hδ_pos] at hk2
            exact ⟨by linarith, by dsimp [δ] at hk2; linarith⟩
          · have h1 := hper_z k (s - (k : ℝ) * δ)
            rw [sub_add_cancel] at h1; exact h1.symm
        have hcomp_ran : IsCompact (range γ) := hrange_eq ▸ isCompact_Icc.image hγ_sm.continuous
        have hclopen_ran : IsClopen (range γ) := ⟨hcomp_ran.isClosed, hγ_ld1.isOpen_range⟩
        have huniv_ran : range γ = univ := hclopen_ran.eq_univ ⟨γ 0, mem_range_self 0⟩
        have hcomp_M : CompactSpace M := ⟨huniv_ran ▸ hcomp_ran⟩
        exact absurd hcomp_M (not_compactSpace_iff.mpr inferInstance)
      · have hv_eq : v = -e₀ := by rw [hv_repr, hminus, neg_one_smul]
        let c₀ : ℝ := t₁ + t₂
        let σ : ℝ → M := γ ∘ fun s : ℝ ↦ (-1 : ℝ) * s + c₀
        have hσ_geo : IsGeodesicCurve I σ := hγ_geo.comp_affine (-1) c₀
        have hσ_vel_t1 : curveVelocity I σ t₁ =
            (by simp [σ, c₀, h12] : σ t₁ = γ t₁) ▸ e₀ := by
          have haff : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) * s + c₀) (-1 : ℝ) t₁ := by
            simpa only [mul_one] using ((hasDerivAt_id' t₁).const_mul (-1 : ℝ)).add_const c₀
          have hc := curveVelocity_comp haff ((hγ_sm _).mdifferentiableAt (by simp))
          simp only [neg_one_smul] at hc
          rw [show (-1 : ℝ) * t₁ + c₀ = t₂ by dsimp [c₀]; ring] at hc
          have hneg_cast : ∀ {q₁ q₂ : M} (hq : q₁ = q₂) (w : TangentSpace I q₂)
              (z : TangentSpace I q₁), (hq ▸ w : TangentSpace I q₁) = -z →
              (-w : TangentSpace I q₂) = (hq.symm ▸ z : TangentSpace I q₂) := by
            rintro _ _ rfl w z hw; dsimp at hw ⊢; rw [hw, neg_neg]
          have hv' : -curveVelocity I γ t₂ = (h12.symm ▸ e₀ : TangentSpace I (γ t₂)) :=
            hneg_cast h12 (curveVelocity I γ t₂) e₀ hv_eq
          have heq_vel : HEq (curveVelocity I σ t₁) e₀ := by
            rw [hc, hv']; exact eqRec_heq _ _
          exact eq_of_heq (heq_vel.trans (eqRec_heq _ _).symm)
        have hsym : ∀ s : ℝ, γ (c₀ - s) = γ s := fun s ↦ by
          have hheq : curveVelocityLiftWithin I σ univ t₁ =
              curveVelocityLiftWithin I γ univ t₁ := by
            rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
              curveVelocityWithin_univ, curveVelocityWithin_univ]
            refine TotalSpace.ext (by simp [σ, c₀, h12]) ?_
            rw [hσ_vel_t1]; exact eqRec_heq _ _
          have heq := (isGeodesicCurveOn_univ.mpr hσ_geo).eqOn_of_curveVelocityLiftWithin_eq
            (isGeodesicCurveOn_univ.mpr hγ_geo) isPreconnected_univ (mem_univ t₁) hheq (mem_univ s)
          dsimp only [σ, Function.comp_apply] at heq
          rwa [show (-1 : ℝ) * s + c₀ = c₀ - s by ring] at heq
        let m : ℝ := c₀ / 2
        have hm_eq : (-1 : ℝ) * m + c₀ = m := by dsimp [m]; ring
        have hσ_eq_γ : σ = γ := funext fun s ↦ by
          dsimp only [σ, Function.comp_apply]
          rw [show (-1 : ℝ) * s + c₀ = c₀ - s by ring, hsym s]
        have haff : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) * s + c₀) (-1 : ℝ) m := by
          simpa only [mul_one] using ((hasDerivAt_id' m).const_mul (-1 : ℝ)).add_const c₀
        have hc := curveVelocity_comp haff ((hγ_sm _).mdifferentiableAt (by simp))
        have hvel_neg : curveVelocity I γ m = -curveVelocity I γ m := by
          have hc' : curveVelocity I σ m = -curveVelocity I γ ((-1 : ℝ) * m + c₀) := by
            simpa only [neg_one_smul] using hc
          rw [hσ_eq_γ, hm_eq] at hc'
          exact hc'
        have hvel0 : curveVelocity I γ m = 0 := by
          have h2 : (2 : ℝ) • curveVelocity I γ m = 0 := by
            rw [two_smul]; nth_rw 2 [hvel_neg]; exact add_neg_cancel _
          exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
        have hsp := hγ_speed m
        rw [hvel0, norm_zero] at hsp
        exact zero_ne_one hsp
    let Φ := (hγ_ld1.isLocalDiffeomorphOn univ).partialDiffeomorphOfInjOn isOpen_univ hγ_inj.injOn
    let b₁ := (stdOrthonormalBasis ℝ ℝ).reindex (finCongr (Module.finrank_self ℝ))
    have hcov := Φ.setLIntegral_riemannianVolume_eq one_ne_zero b₁.toBasis (fun _ ↦ (1 : ℝ≥0∞))
    have hjac : ∀ t : ℝ, TauCeti.riemannianJacobian (I := I) b₁.toBasis Φ t = 1 := fun t ↦ by
      rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
      have hgram : Matrix.gram ℝ (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ℝ) I Φ t (b₁.toBasis i)) = 1 := by
        ext i j; fin_cases i; fin_cases j
        rw [Matrix.gram_apply, Matrix.one_apply_eq]
        have hcoe : (Φ : ℝ → M) = γ := IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _
        rw [hcoe]
        change inner ℝ (mfderiv 𝓘(ℝ, ℝ) I γ t (b₁ 0 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I γ t (b₁ 0 : ℝ)) = 1
        have h1 : mfderiv 𝓘(ℝ, ℝ) I γ t (b₁ 0 : ℝ) = (b₁ 0 : ℝ) • curveVelocity I γ t := by
          have hx1 : (b₁ 0 : TangentSpace 𝓘(ℝ, ℝ) t) =
              (b₁ 0 : ℝ) • (1 : TangentSpace 𝓘(ℝ, ℝ) t) := (mul_one (b₁ 0)).symm
          nth_rw 1 [hx1]; rw [map_smul, curveVelocity_apply]; rfl
        rw [h1, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hγ_speed t, one_pow, mul_one]
        have hbn : |b₁ 0| = 1 := b₁.orthonormal.1 0
        rw [← sq, ← sq_abs, hbn, one_pow]
      rw [hgram, Matrix.det_one, Real.sqrt_one]
    have hran_top : TauCeti.riemannianVolume I M (range γ) = ⊤ := by
      rw [← image_univ, ← IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target
        (hγ_ld1.isLocalDiffeomorphOn univ) isOpen_univ hγ_inj.injOn,
        ← setLIntegral_one Φ.target (μ := TauCeti.riemannianVolume I M), hcov]
      simp_rw [hjac, ENNReal.ofReal_one, mul_one]
      rw [IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source, b₁.addHaar_eq_volume,
        setLIntegral_one, Real.volume_univ]
    exact eq_top_iff.mpr (hran_top ▸ measure_mono (subset_univ _))
  · have hdim2' : 2 ≤ Module.finrank ℝ E := hdim2
    by_contra hne_top
    have hfin : TauCeti.riemannianVolume I M univ < ⊤ := lt_top_iff_ne_top.mpr hne_top
    set V : ℝ := (TauCeti.riemannianVolume I M).real univ
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    have hball1_pos : 0 < (TauCeti.riemannianVolume I M).real (ball p 1) :=
      ENNReal.toReal_pos (isOpen_ball.measure_pos _ ⟨p, mem_ball_self zero_lt_one⟩).ne'
        (ne_top_of_le_ne_top hne_top (measure_mono (subset_univ _)))
    let r : ℝ := max 3 (4 * (Module.finrank ℝ E : ℝ) * 2 ^ (Module.finrank ℝ E) * (V + 1) /
      ((TauCeti.riemannianVolume I M).real (ball p 1)) + 3)
    have hr_ge3 : 3 ≤ r := le_max_left _ _
    have hr_sub_ge2 : 2 ≤ r - 1 := by linarith
    have hr_sub_pos : 0 < r - 1 := by linarith
    have hex_far : ∃ y : M, r ≤ dist p y := by
      by_contra hlt; push Not at hlt
      have huniv_sub : univ ⊆ closedBall p r := fun y _ ↦ mem_closedBall_comm.mp (hlt y).le
      have hcomp : CompactSpace M := ⟨(isCompact_closedBall p r).of_isClosed_subset
        isClosed_univ (by simpa using huniv_sub)⟩
      exact absurd hcomp (not_compactSpace_iff.mpr inferInstance)
    obtain ⟨y, hy⟩ := hex_far
    obtain ⟨q, -, hq⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ p) (mem_univ y)
      (continuous_const.dist continuous_id).continuousOn continuous_const.continuousOn
      (by simp only [id_eq, dist_self]; linarith) hy
    have hball_sub : ball p 1 ⊆ ball q (r + 1) \ ball q (r - 1) := fun z hz ↦ by
      rw [mem_ball] at hz
      have h1 : dist z q < r + 1 := by
        calc dist z q ≤ dist z p + dist p q := dist_triangle _ _ _
          _ < 1 + r := by dsimp only [id_eq] at hq; linarith
          _ = r + 1 := add_comm _ _
      have h2 : r - 1 ≤ dist z q := by
        have htri := dist_triangle p z q
        rw [dist_comm p z] at htri; dsimp only [id_eq] at hq; linarith
      exact ⟨h1, by rw [mem_ball, not_lt]; exact h2⟩
    have hvol_diff : (TauCeti.riemannianVolume I M).real (ball p 1) ≤
        (TauCeti.riemannianVolume I M).real (ball q (r + 1)) -
          (TauCeti.riemannianVolume I M).real (ball q (r - 1)) := by
      have hle_diff : (TauCeti.riemannianVolume I M).real (ball p 1) ≤
          (TauCeti.riemannianVolume I M).real (ball q (r + 1) \ ball q (r - 1)) :=
        measureReal_mono hball_sub
          (ne_top_of_le_ne_top hne_top (measure_mono (subset_univ _)))
      rw [measureReal_sdiff (Metric.ball_subset_ball (by linarith)) measurableSet_ball
        (ne_top_of_le_ne_top hne_top (measure_mono (subset_univ _)))] at hle_diff
      exact hle_diff
    have hRic_nn : ∀ (x : M) (w : TangentSpace I x),
        ((Module.finrank ℝ E : ℝ) - 1) * (0 : ℝ) * ‖w‖ ^ 2 ≤
          (leviCivitaConnection I M).ricciTensor x w w := fun x w ↦ by
      rw [mul_zero, zero_mul]; exact hRic x w
    have hbg := riemannianVolume_ball_div_modelBallVolume_antitoneOn (I := I) hdim2' (K := 0)
      hRic_nn q hr_sub_pos (by linarith : 0 < r + 1) (by linarith)
    have hmb1 : 0 < modelBallVolume (Module.finrank ℝ E) 0 (r - 1) :=
      modelBallVolume_pos (by omega) hr_sub_pos
    have hmb2 : 0 < modelBallVolume (Module.finrank ℝ E) 0 (r + 1) :=
      modelBallVolume_pos (by omega) (by linarith)
    let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
    let v₁ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := WithLp.toLp 2 (fun _ ↦ 1)
    have _ : Nontrivial (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
      ⟨0, v₁, fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ v.ofLp i₀) h
        simp [v₁] at h0⟩
    have hratio : modelBallVolume (Module.finrank ℝ E) 0 (r + 1) /
        modelBallVolume (Module.finrank ℝ E) 0 (r - 1) =
        ((r + 1) / (r - 1)) ^ Module.finrank ℝ E := by
      rw [modelBallVolume_zero_curvature (by omega) (by linarith),
        modelBallVolume_zero_curvature (by omega) hr_sub_pos.le,
        Measure.addHaar_ball volume
          (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (by linarith),
        Measure.addHaar_ball volume
          (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) hr_sub_pos.le,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (by linarith) _),
        ENNReal.toReal_ofReal (pow_nonneg hr_sub_pos.le _)]
      have hvol_ball_pos :
          0 < (volume (ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1)).toReal :=
        ENNReal.toReal_pos (isOpen_ball.measure_pos _ ⟨0, mem_ball_self zero_lt_one⟩).ne'
          measure_ball_lt_top.ne
      rw [mul_div_mul_right _ _ hvol_ball_pos.ne', div_pow]
    have hvol_le : (TauCeti.riemannianVolume I M).real (ball q (r + 1)) ≤
        ((r + 1) / (r - 1)) ^ Module.finrank ℝ E *
          (TauCeti.riemannianVolume I M).real (ball q (r - 1)) := by
      have h1 := (div_le_iff₀ hmb2).mp hbg
      calc (TauCeti.riemannianVolume I M).real (ball q (r + 1))
          ≤ (TauCeti.riemannianVolume I M).real (ball q (r - 1)) /
              modelBallVolume (Module.finrank ℝ E) 0 (r - 1) *
                modelBallVolume (Module.finrank ℝ E) 0 (r + 1) := h1
        _ = (modelBallVolume (Module.finrank ℝ E) 0 (r + 1) /
              modelBallVolume (Module.finrank ℝ E) 0 (r - 1)) *
                (TauCeti.riemannianVolume I M).real (ball q (r - 1)) := by ring
        _ = ((r + 1) / (r - 1)) ^ Module.finrank ℝ E *
              (TauCeti.riemannianVolume I M).real (ball q (r - 1)) := by rw [hratio]
    have hq_le_V : (TauCeti.riemannianVolume I M).real (ball q (r - 1)) ≤ V :=
      measureReal_mono (subset_univ _) hne_top
    have hsub_le : (TauCeti.riemannianVolume I M).real (ball p 1) ≤
        (((r + 1) / (r - 1)) ^ Module.finrank ℝ E - 1) * V := by
      have hpow_ge1 : 1 ≤ ((r + 1) / (r - 1)) ^ Module.finrank ℝ E :=
        one_le_pow₀ ((one_le_div hr_sub_pos).mpr (by linarith))
      calc (TauCeti.riemannianVolume I M).real (ball p 1)
          ≤ (TauCeti.riemannianVolume I M).real (ball q (r + 1)) -
              (TauCeti.riemannianVolume I M).real (ball q (r - 1)) := hvol_diff
        _ ≤ (((r + 1) / (r - 1)) ^ Module.finrank ℝ E - 1) *
              (TauCeti.riemannianVolume I M).real (ball q (r - 1)) := by linarith
        _ ≤ (((r + 1) / (r - 1)) ^ Module.finrank ℝ E - 1) * V :=
              mul_le_mul_of_nonneg_left hq_le_V (sub_nonneg.mpr hpow_ge1)
    set n : ℕ := Module.finrank ℝ E
    set a : ℝ := (r + 1) / (r - 1)
    have ha_sub : a - 1 = 2 / (r - 1) := by
      dsimp only [a]; field_simp [hr_sub_pos.ne']; ring
    have ha_ge1 : 1 ≤ a := (one_le_div hr_sub_pos).mpr (by linarith)
    have ha_le2 : a ≤ 2 := (div_le_iff₀ hr_sub_pos).mpr (by linarith)
    have hpow_sub : a ^ n - 1 = (a - 1) * ∑ k ∈ Finset.range n, a ^ k := by
      simpa [mul_comm] using (geom_sum_mul a n).symm
    have hsum_le : ∑ k ∈ Finset.range n, a ^ k ≤ (n : ℝ) * 2 ^ n := by
      calc ∑ k ∈ Finset.range n, a ^ k
          ≤ ∑ _ ∈ Finset.range n, (2 : ℝ) ^ n := Finset.sum_le_sum fun k hk ↦
            (pow_le_pow_left₀ (by linarith) ha_le2 k).trans
              (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hk).le)
        _ = (n : ℝ) * 2 ^ n := by simp
    have hprod_le : (a ^ n - 1) * V ≤ (2 * (n : ℝ) * 2 ^ n * V) / (r - 1) := by
      rw [hpow_sub, ha_sub]
      have h1 : 2 / (r - 1) * (∑ k ∈ Finset.range n, a ^ k) ≤
          2 / (r - 1) * ((n : ℝ) * 2 ^ n) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      calc (2 / (r - 1) * ∑ k ∈ Finset.range n, a ^ k) * V
          ≤ (2 / (r - 1) * ((n : ℝ) * 2 ^ n)) * V := mul_le_mul_of_nonneg_right h1 hV_nn
        _ = (2 * (n : ℝ) * 2 ^ n * V) / (r - 1) := by ring
    have hr_bound : 4 * (n : ℝ) * 2 ^ n * (V + 1) /
        ((TauCeti.riemannianVolume I M).real (ball p 1)) ≤ r - 1 := by
      have hrm : 4 * (n : ℝ) * 2 ^ n * (V + 1) /
          ((TauCeti.riemannianVolume I M).real (ball p 1)) + 3 ≤ r := le_max_right _ _
      linarith
    have hdiv_lt : (2 * (n : ℝ) * 2 ^ n * V) / (r - 1) <
        (TauCeti.riemannianVolume I M).real (ball p 1) := by
      have hr_mul : 4 * (n : ℝ) * 2 ^ n * (V + 1) ≤
          (r - 1) * (TauCeti.riemannianVolume I M).real (ball p 1) :=
        (div_le_iff₀ hball1_pos).mp hr_bound
      have h2_mul : 2 * (n : ℝ) * 2 ^ n * V <
          (r - 1) * (TauCeti.riemannianVolume I M).real (ball p 1) := by
        have hpos : (0 : ℝ) < 4 * (n : ℝ) * 2 ^ n := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (show V ≤ 2 * (V + 1) by linarith) hpos.le]
      exact (div_lt_iff₀ hr_sub_pos).mpr (by linarith [h2_mul])
    linarith

/-- **Munteanu--Šešum infinite-volume theorem**: every complete connected noncompact boundaryless
steady gradient Ricci soliton $\mathrm{Ric} + \mathrm{Hess}\,f = 0$ has infinite Riemannian volume
$V_g(M) = \infty$. -/
theorem riemannianVolume_univ_eq_top_of_isGradientRicciSoliton_zero
    [ConnectedSpace M] [NoncompactSpace M] [CompleteSpace M]
    {f : M → ℝ} (hsol : IsGradientRicciSoliton I f 0) :
    TauCeti.riemannianVolume I M Set.univ = ⊤ := by
  classical
  have _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have _ : ProperSpace M := properSpace_of_completeSpace I
  set μ := TauCeti.riemannianVolume I M
  by_contra hne_top
  have _ : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hne_top⟩
  obtain ⟨p⟩ := ‹ConnectedSpace M›.toNonempty
  set cov := leviCivitaConnection I M
  set lam0 : ℝ := cov.scalarCurvature p + ‖mgradient I f p‖ ^ 2
  have hlam0_nn : 0 ≤ lam0 := (norm_mgradient_le_of_isGradientRicciSoliton_zero hsol p p).1
  have hgrad_bd : ∀ x : M, ‖mgradient I f x‖ ≤ Real.sqrt lam0 :=
    fun x ↦ (norm_mgradient_le_of_isGradientRicciSoliton_zero hsol p x).2
  rcases eq_or_lt_of_le hlam0_nn with hlam0_eq | hlam0_pos
  · have hgrad0 : ∀ x : M, mgradient I f x = 0 := fun x ↦ by
      have hle := hgrad_bd x
      rw [← hlam0_eq, Real.sqrt_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hmf0 : ∀ x : M, mfderiv I 𝓘(ℝ) f x = 0 := fun x ↦ by
      have hmv := mgradient_eq_zero_iff.mp (hgrad0 x)
      ext v; simpa [mvfderiv] using congrArg (fun L ↦ L v) hmv
    have hf_const : f = fun _ : M ↦ f p := funext fun x ↦
      (hsol.contMDiff.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hmf0 x p
    have hRic : ∀ (x : M) (v : TangentSpace I x), 0 ≤ cov.ricciTensor x v v := fun x v ↦ by
      have hsol_c : IsGradientRicciSoliton I (fun _ : M ↦ f p) 0 := hf_const ▸ hsol
      have h0 := (isGradientRicciSoliton_const_iff (f p) 0).mp hsol_c x v v
      rw [zero_mul] at h0; exact h0.ge
    exact hne_top (riemannianVolume_univ_eq_top_of_ricciTensor_nonneg hRic)
  · set V : ℝ := μ.real Set.univ
    have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
    have hScal_nn : ∀ x : M, 0 ≤ cov.scalarCurvature x :=
      fun x ↦ scalarCurvature_nonneg_of_isGradientRicciSoliton hsol le_rfl x
    have hScal_int_le : ∀ r : ℝ, 0 < r → ∀ (φ : M → ℝ),
        ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
        (∀ x, ‖mgradient I φ x‖ ≤ 5 / r) →
        ∫ x, φ x ^ 2 * cov.scalarCurvature x ∂μ ≤ (10 * Real.sqrt lam0 / r) * V := by
      intro r hr φ hφ_sm hφ_cs hφ_01 hφ_grad
      have hφ2_sm : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ φ x ^ 2) := (hφ_sm.pow 2).of_le (by simp)
      have hφ2_cs : HasCompactSupport (fun x ↦ φ x ^ 2) :=
        hφ_cs.comp_left (zero_pow two_ne_zero)
      have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami hφ2_sm hφ2_cs
        (hsol.contMDiff.of_le (by simp))
      have hpt_eq : ∀ x : M, φ x ^ 2 * cov.scalarCurvature x =
          -(φ x ^ 2 * laplaceBeltrami I f x) := fun x ↦ by
        have htr := hsol.scalarCurvature_add_laplaceBeltrami x
        rw [mul_zero] at htr
        have hS : cov.scalarCurvature x = -laplaceBeltrami I f x := by
          dsimp only [cov]; linarith
        rw [hS]; ring
      have hgrad_φ2 : ∀ x : M, mgradient I (fun y ↦ φ y ^ 2) x =
          (2 * φ x) • mgradient I φ x := fun x ↦ by
        have hmul : (fun y ↦ φ y ^ 2) = φ * φ := funext fun y ↦ sq (φ y)
        have hmd := hφ_sm.mdifferentiable (by simp)
        rw [hmul, mgradient_mul hmd hmd]; dsimp only
        rw [← add_smul, two_mul]
      have hInt_inn : Integrable (fun x ↦
          inner ℝ (mgradient I (fun y ↦ φ y ^ 2) x) (mgradient I f x)) μ := by
        have hcont : Continuous (fun x ↦
            inner ℝ (mgradient I (fun y ↦ φ y ^ 2) x) (mgradient I f x)) := by
          have h1 := contMDiff_inner_mgradient (I := I) (n := 1)
            (hφ_sm.pow 2 |>.of_le (by simp)) (hsol.contMDiff.of_le (by simp))
          exact h1.continuous
        exact hcont.integrable_of_hasCompactSupport (hφ2_cs.inner_mgradient (mgradient I f))
      have hInt_const : Integrable (fun _ : M ↦ 10 * Real.sqrt lam0 / r) μ :=
        integrable_const _
      have hpt_le : ∀ x : M,
          inner ℝ (mgradient I (fun y ↦ φ y ^ 2) x) (mgradient I f x) ≤
            10 * Real.sqrt lam0 / r := fun x ↦ by
        rw [hgrad_φ2 x, real_inner_smul_left]
        have h1 : 2 * φ x * inner ℝ (mgradient I φ x) (mgradient I f x) ≤
            2 * φ x * (‖mgradient I φ x‖ * ‖mgradient I f x‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _)
            (mul_nonneg zero_le_two (hφ_01 x).1)
        have h2 : 2 * φ x * (‖mgradient I φ x‖ * ‖mgradient I f x‖) ≤
            2 * 1 * ((5 / r) * Real.sqrt lam0) := by
          gcongr
          · exact (hφ_01 x).2
          · exact hφ_grad x
          · exact hgrad_bd x
        calc 2 * φ x * inner ℝ (mgradient I φ x) (mgradient I f x)
            ≤ 2 * 1 * ((5 / r) * Real.sqrt lam0) := h1.trans h2
          _ = 10 * Real.sqrt lam0 / r := by ring
      calc ∫ x, φ x ^ 2 * cov.scalarCurvature x ∂μ
          = -∫ x, φ x ^ 2 * laplaceBeltrami I f x ∂μ := by
              rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall hpt_eq)
        _ = ∫ x, inner ℝ (mgradient I (fun y ↦ φ y ^ 2) x) (mgradient I f x) ∂μ := by
              rw [hgreen, neg_neg]
        _ ≤ ∫ _, 10 * Real.sqrt lam0 / r ∂μ := integral_mono hInt_inn hInt_const hpt_le
        _ = (10 * Real.sqrt lam0 / r) * V := by
              rw [integral_const, smul_eq_mul, mul_comm]
    have hScal_zero : ∀ x : M, cov.scalarCurvature x = 0 := fun x₀ ↦ by
      by_contra hne0
      have hpos : 0 < cov.scalarCurvature x₀ := lt_of_le_of_ne (hScal_nn x₀) (Ne.symm hne0)
      set c : ℝ := cov.scalarCurvature x₀ / 2
      have hc_pos : 0 < c := half_pos hpos
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
        cov.contMDiff_scalarCurvature.continuous.continuousAt c hc_pos
      have hball_pos : 0 < μ.real (ball x₀ δ) :=
        ENNReal.toReal_pos (isOpen_ball.measure_pos μ ⟨x₀, mem_ball_self hδ_pos⟩).ne'
          (ne_top_of_le_ne_top hne_top (measure_mono (subset_univ _)))
      set r : ℝ := max 1 (dist p x₀ + δ +
        (10 * Real.sqrt lam0 * V + 1) / (c * μ.real (ball x₀ δ)))
      have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hr_ge : dist p x₀ + δ +
          (10 * Real.sqrt lam0 * V + 1) / (c * μ.real (ball x₀ δ)) ≤ r := le_max_right _ _
      have hr_ge_sum : dist p x₀ + δ ≤ r := by
        have hpos_div : 0 ≤ (10 * Real.sqrt lam0 * V + 1) / (c * μ.real (ball x₀ δ)) := by
          positivity
        linarith
      have hr_lt_2r : r < 2 * r := by linarith
      obtain ⟨φ, hφ_sm, hφ_cs, hφ_supp, hφ_01, hφ_one, hφ_grad⟩ :=
        TauCeti.Manifold.exists_smooth_cutoff_ball (I := I) p (r := r) (R := 2 * r) hr_lt_2r
      have hφ_grad' : ∀ y, ‖mgradient I φ y‖ ≤ 5 / r := fun y ↦ by
        simpa [show 2 * r - r = r by ring] using hφ_grad y
      have hInt_φ2S : Integrable (fun y ↦ φ y ^ 2 * cov.scalarCurvature y) μ :=
        (((hφ_sm.continuous.pow 2).mul
          cov.contMDiff_scalarCurvature.continuous).integrable_of_hasCompactSupport
            ((hφ_cs.comp_left (zero_pow two_ne_zero)).mul_right))
      have hsub_ball : ball x₀ δ ⊆ ball p r := fun y hy ↦ by
        rw [mem_ball] at hy ⊢; rw [dist_comm] at hy ⊢
        exact (dist_triangle p x₀ y).trans_lt (by linarith)
      have hlow_on : ∀ y ∈ ball x₀ δ, c ≤ φ y ^ 2 * cov.scalarCurvature y := fun y hy ↦ by
        have hφ1 : φ y = 1 := hφ_one y (hsub_ball hy)
        have hd := hδ_ball (mem_ball.mp hy)
        rw [Real.dist_eq, abs_sub_lt_iff] at hd
        rw [hφ1, one_pow, one_mul]; dsimp only [c] at hd ⊢; linarith
      have hc_le_set : c * μ.real (ball x₀ δ) ≤
          ∫ y in ball x₀ δ, φ y ^ 2 * cov.scalarCurvature y ∂μ := by
        have hconst_int : IntegrableOn (fun _ : M ↦ c) (ball x₀ δ) μ :=
          (integrable_const c).integrableOn
        calc c * μ.real (ball x₀ δ)
            = ∫ _ in ball x₀ δ, c ∂μ := by
                rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ y in ball x₀ δ, φ y ^ 2 * cov.scalarCurvature y ∂μ :=
                MeasureTheory.setIntegral_mono_on hconst_int hInt_φ2S.integrableOn
                  measurableSet_ball hlow_on
      have hset_le_all : ∫ y in ball x₀ δ, φ y ^ 2 * cov.scalarCurvature y ∂μ ≤
          ∫ y, φ y ^ 2 * cov.scalarCurvature y ∂μ :=
        MeasureTheory.setIntegral_le_integral hInt_φ2S
          (Eventually.of_forall fun y ↦ mul_nonneg (sq_nonneg _) (hScal_nn y))
      have hupp := hScal_int_le r hr_pos φ hφ_sm hφ_cs hφ_01 hφ_grad'
      have hr_ge_div : (10 * Real.sqrt lam0 * V + 1) / (c * μ.real (ball x₀ δ)) ≤ r := by
        have hnn : 0 ≤ dist p x₀ + δ := add_nonneg dist_nonneg hδ_pos.le
        linarith
      have hmul_lt : 10 * Real.sqrt lam0 * V < r * (c * μ.real (ball x₀ δ)) := by
        have h1 := (div_le_iff₀ (mul_pos hc_pos hball_pos)).mp hr_ge_div
        linarith
      have hdiv_lt : (10 * Real.sqrt lam0 / r) * V < c * μ.real (ball x₀ δ) := by
        have h2 : (10 * Real.sqrt lam0 * V) / r < c * μ.real (ball x₀ δ) :=
          (div_lt_iff₀ hr_pos).mpr (by linarith [hmul_lt])
        linarith [show (10 * Real.sqrt lam0 / r) * V = (10 * Real.sqrt lam0 * V) / r by ring]
      linarith [hc_le_set, hset_le_all, hupp, hdiv_lt]
    have hΔf_zero : ∀ x : M, laplaceBeltrami I f x = 0 := fun x ↦ by
      have htr := hsol.scalarCurvature_add_laplaceBeltrami x
      dsimp only [cov] at hScal_zero; rw [hScal_zero x, zero_add, mul_zero] at htr; exact htr
    have hgrad_sq_eq : ∀ x : M, ‖mgradient I f x‖ ^ 2 = lam0 := fun x ↦ by
      have hcons := hsol.scalarCurvature_add_norm_sq_sub_eq x p
      dsimp only [cov] at hScal_zero
      rw [hScal_zero x, hScal_zero p] at hcons
      dsimp only [lam0]; rw [hScal_zero p]; linarith
    have hdist_pot : ∀ x : M, |f x - f p| ≤ Real.sqrt lam0 * dist p x := fun x ↦ by
      by_cases hxp : x = p
      · subst hxp; simp
      set L : ℝ := dist p x
      have hL_pos : 0 < L := dist_pos.mpr (Ne.symm hxp)
      have hcomp_p : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace p
      obtain ⟨v₀, hv₀_exp, hv₀_norm⟩ :=
        exists_riemannianExp_eq_and_norm_eq_dist (I := I) hcomp_p x
      have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (hv₀_norm ▸ hL_pos.ne')
      set u : TangentSpace I p := ‖v₀‖⁻¹ • v₀
      have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv₀_ne
      let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • u)
      have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurve_exp_smul p u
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
      have hftc : ∫ t in (0 : ℝ)..L, deriv (f ∘ γ) t = f x - f p := by
        have hderiv_all : ∀ t ∈ uIcc (0 : ℝ) L,
            HasDerivAt (f ∘ γ) (deriv (f ∘ γ) t) t := fun t _ ↦
          ((hasDerivAt_comp_curve_vg ((hsol.contMDiff (γ t)).mdifferentiableAt (by simp))
            ((hγ_sm t).mdifferentiableAt (by simp))).differentiableAt).hasDerivAt
        have hint : IntervalIntegrable (deriv (f ∘ γ)) volume 0 L :=
          ((hsol.contMDiff.comp hγ_sm).contDiff.continuous_deriv (by simp)).intervalIntegrable 0 L
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_all hint,
          Function.comp_apply, Function.comp_apply, hγL, hγ0]
      have hbound : ∀ t ∈ uIcc (0 : ℝ) L, ‖deriv (f ∘ γ) t‖ ≤ Real.sqrt lam0 := fun t _ ↦ by
        have hc := hasDerivAt_comp_curve_vg ((hsol.contMDiff (γ t)).mdifferentiableAt (by simp))
          ((hγ_sm t).mdifferentiableAt (by simp))
        rw [hc.deriv, ← inner_mgradient, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (by rw [hγ_speed t, mul_one]; exact hgrad_bd (γ t))
      rw [← hftc, ← Real.norm_eq_abs]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const
        fun t ht ↦ hbound t (uIoc_subset_uIcc ht)).trans_eq
        (by rw [sub_zero, abs_of_pos hL_pos, mul_comm])
    have hball_ineq : ∀ r : ℝ, 0 < r → μ.real (ball p r) ≤ 20 * (V - μ.real (ball p r)) := by
      intro r hr
      have hr_lt_2r : r < 2 * r := by linarith
      obtain ⟨φ, hφ_sm, hφ_cs, hφ_supp, hφ_01, hφ_one, hφ_grad⟩ :=
        TauCeti.Manifold.exists_smooth_cutoff_ball (I := I) p (r := r) (R := 2 * r) hr_lt_2r
      have hφ_grad' : ∀ y, ‖mgradient I φ y‖ ≤ 5 / r := fun y ↦ by
        simpa [show 2 * r - r = r by ring] using hφ_grad y
      let v : M → ℝ := fun x ↦ φ x ^ 2 * (f x - f p)
      have hv_sm : ContMDiff I 𝓘(ℝ) 1 v :=
        ((hφ_sm.pow 2).mul (hsol.contMDiff.sub contMDiff_const)).of_le (by simp)
      have hφ2_cs : HasCompactSupport (fun x ↦ φ x ^ 2) :=
        hφ_cs.comp_left (zero_pow two_ne_zero)
      have hv_cs : HasCompactSupport v := hφ2_cs.mul_right
      have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami hv_sm hv_cs
        (hsol.contMDiff.of_le (by simp))
      have hgrad_sub : ∀ x : M, mgradient I (fun y ↦ f y - f p) x = mgradient I f x := fun x ↦ by
        symm; rw [eq_mgradient_iff]; intro w; rw [inner_mgradient]
        have heq : (fun y ↦ f y - f p) = f - fun _ : M ↦ f p := rfl
        rw [heq, mvfderiv_sub ((hsol.contMDiff x).mdifferentiableAt (by simp))
          mdifferentiableAt_const, sub_apply, mvfderiv_const, zero_apply, sub_zero]
      have hgrad_v : ∀ x : M, mgradient I v x =
          φ x ^ 2 • mgradient I f x + (2 * φ x * (f x - f p)) • mgradient I φ x := fun x ↦ by
        have hvmul : v = (fun y ↦ φ y ^ 2) * (fun y ↦ f y - f p) := rfl
        have hmd1 : MDifferentiable I 𝓘(ℝ) (fun y ↦ φ y ^ 2) :=
          (hφ_sm.pow 2).mdifferentiable (by simp)
        have hmd2 : MDifferentiable I 𝓘(ℝ) (fun y ↦ f y - f p) :=
          (hsol.contMDiff.sub contMDiff_const).mdifferentiable (by simp)
        have hgrad_φ2 : mgradient I (fun y ↦ φ y ^ 2) x = (2 * φ x) • mgradient I φ x := by
          have hmul : (fun y ↦ φ y ^ 2) = φ * φ := funext fun y ↦ sq (φ y)
          have hmdφ := hφ_sm.mdifferentiable (by simp)
          rw [hmul, mgradient_mul hmdφ hmdφ]; dsimp only
          rw [← add_smul, two_mul]
        rw [hvmul, mgradient_mul hmd1 hmd2]; dsimp only
        rw [hgrad_sub x, hgrad_φ2, smul_smul]; ring_nf
      have hLHS_int : Integrable (fun x ↦ φ x ^ 2 * lam0) μ :=
        (((hφ_sm.continuous.pow 2).mul continuous_const).integrable_of_hasCompactSupport
          hφ2_cs.mul_right)
      have hRHS_int : Integrable (fun x ↦
          -(2 * φ x * (f x - f p) * inner ℝ (mgradient I φ x) (mgradient I f x))) μ := by
        have hcont_inn := (contMDiff_inner_mgradient (I := I) (n := 1)
          (hφ_sm.of_le (by simp)) (hsol.contMDiff.of_le (by simp))).continuous
        have hcont : Continuous (fun x ↦
            -(2 * φ x * (f x - f p) * inner ℝ (mgradient I φ x) (mgradient I f x))) :=
          ((continuous_const.mul hφ_sm.continuous).mul
            (hsol.contMDiff.continuous.sub continuous_const)).mul hcont_inn |>.neg
        have hcs : HasCompactSupport (fun x ↦
            -(2 * φ x * (f x - f p) * inner ℝ (mgradient I φ x) (mgradient I f x))) :=
          ((hφ_cs.comp_left (mul_zero _)).mul_right.mul_right).neg
        exact hcont.integrable_of_hasCompactSupport hcs
      have heq_int : ∫ x, φ x ^ 2 * lam0 ∂μ =
          ∫ x, -(2 * φ x * (f x - f p) * inner ℝ (mgradient I φ x) (mgradient I f x)) ∂μ := by
        have hzero : ∫ x, inner ℝ (mgradient I v x) (mgradient I f x) ∂μ = 0 := by
          have h0 : ∫ x, v x * laplaceBeltrami I f x ∂μ = 0 := by simp [hΔf_zero]
          linarith
        have hsplit : ∀ x : M, inner ℝ (mgradient I v x) (mgradient I f x) =
            φ x ^ 2 * lam0 -
              (-(2 * φ x * (f x - f p) *
                inner ℝ (mgradient I φ x) (mgradient I f x))) := fun x ↦ by
          rw [hgrad_v x, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, hgrad_sq_eq x]
          ring
        rw [integral_congr_ae (Eventually.of_forall hsplit),
          integral_sub hLHS_int hRHS_int] at hzero
        linarith
      have hlow_LHS : lam0 * μ.real (ball p r) ≤ ∫ x, φ x ^ 2 * lam0 ∂μ := by
        have hind_int : Integrable ((ball p r).indicator fun _ : M ↦ lam0) μ :=
          ((integrable_const lam0).integrableOn).integrable_indicator measurableSet_ball
        have hind_le : ∀ x : M, ((ball p r).indicator fun _ : M ↦ lam0) x ≤ φ x ^ 2 * lam0 :=
          fun x ↦ by
            by_cases hx : x ∈ ball p r
            · rw [indicator_of_mem hx, hφ_one x hx, one_pow, one_mul]
            · rw [indicator_of_notMem hx]
              exact mul_nonneg (sq_nonneg _) hlam0_pos.le
        calc lam0 * μ.real (ball p r)
            = ∫ _ in ball p r, lam0 ∂μ := by
                rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
          _ = ∫ x, ((ball p r).indicator fun _ : M ↦ lam0) x ∂μ :=
                (integral_indicator measurableSet_ball).symm
          _ ≤ ∫ x, φ x ^ 2 * lam0 ∂μ := integral_mono hind_int hLHS_int hind_le
      have hupp_RHS :
          ∫ x, -(2 * φ x * (f x - f p) * inner ℝ (mgradient I φ x) (mgradient I f x)) ∂μ ≤
            20 * lam0 * (V - μ.real (ball p r)) := by
        have hind_int : Integrable ((Set.univ \ ball p r).indicator fun _ : M ↦ 20 * lam0) μ :=
          ((integrable_const (20 * lam0)).integrableOn).integrable_indicator
            (MeasurableSet.univ.diff measurableSet_ball)
        have hgrad_ball : ∀ x ∈ ball p r, mgradient I φ x = 0 := fun x hx ↦ by
          rw [mgradient_eq_zero_iff]
          have hev : φ =ᶠ[𝓝 x] fun _ : M ↦ (1 : ℝ) :=
            Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hφ_one
          rw [hev.mvfderiv_eq, mvfderiv_const]
        have hind_le : ∀ x : M,
            -(2 * φ x * (f x - f p) * inner ℝ (mgradient I φ x) (mgradient I f x)) ≤
              ((Set.univ \ ball p r).indicator fun _ : M ↦ 20 * lam0) x := fun x ↦ by
          by_cases hx : x ∈ ball p r
          · simp [hx, hgrad_ball x hx]
          · rw [indicator_of_mem (mem_sdiff_of_mem (mem_univ x) hx)]
            by_cases hts : x ∈ tsupport φ
            · have hdist_2r : dist p x < 2 * r := by
                rw [dist_comm]; exact mem_ball.mp (hφ_supp hts)
              have hfp_bd : |f x - f p| ≤ Real.sqrt lam0 * (2 * r) :=
                (hdist_pot x).trans (mul_le_mul_of_nonneg_left hdist_2r.le (Real.sqrt_nonneg _))
              have hgrad_f_eq : ‖mgradient I f x‖ = Real.sqrt lam0 := by
                rw [← hgrad_sq_eq x, Real.sqrt_sq (norm_nonneg _)]
              have habs : |2 * φ x * (f x - f p) * inner ℝ (mgradient I φ x) (mgradient I f x)| ≤
                  20 * lam0 := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
                  abs_of_nonneg (hφ_01 x).1]
                calc 2 * φ x * |f x - f p| * |inner ℝ (mgradient I φ x) (mgradient I f x)|
                    ≤ 2 * 1 * (Real.sqrt lam0 * (2 * r)) *
                        ((5 / r) * Real.sqrt lam0) := by
                      gcongr
                      · exact (hφ_01 x).2
                      · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hφ_grad' x)
                          hgrad_f_eq.le (norm_nonneg _) (by positivity))
                  _ = 20 * (Real.sqrt lam0 * Real.sqrt lam0) := by
                      field_simp [hr.ne']; ring
                  _ = 20 * lam0 := by rw [Real.mul_self_sqrt hlam0_pos.le]
              exact (neg_le_abs _).trans habs
            · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hts
              rw [hφ0, mul_zero, zero_mul, zero_mul, neg_zero]
              exact mul_nonneg (by norm_num) hlam0_pos.le
        calc ∫ x, -(2 * φ x * (f x - f p) * inner ℝ (mgradient I φ x) (mgradient I f x)) ∂μ
            ≤ ∫ x, ((Set.univ \ ball p r).indicator fun _ : M ↦ 20 * lam0) x ∂μ :=
              integral_mono hRHS_int hind_int hind_le
          _ = ∫ _ in Set.univ \ ball p r, 20 * lam0 ∂μ :=
              integral_indicator (MeasurableSet.univ.diff measurableSet_ball)
          _ = 20 * lam0 * μ.real (Set.univ \ ball p r) := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
          _ = 20 * lam0 * (V - μ.real (ball p r)) := by
              rw [measureReal_sdiff (subset_univ _) measurableSet_ball hne_top]
      have hcomb : lam0 * μ.real (ball p r) ≤ lam0 * (20 * (V - μ.real (ball p r))) := by
        linarith
      exact le_of_mul_le_mul_left hcomb hlam0_pos
    have hmono : Monotone (fun n : ℕ ↦ ball p ((n : ℝ) + 1)) := fun m n hmn ↦
      Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hunion : ⋃ n : ℕ, ball p ((n : ℝ) + 1) = Set.univ :=
      iUnion_eq_univ_iff.mpr fun y ↦ ⟨Nat.floor (dist p y), mem_ball.mpr (by
        rw [dist_comm]; exact Nat.lt_floor_add_one _)⟩
    have htend_m : Tendsto (fun n : ℕ ↦ μ (ball p ((n : ℝ) + 1))) atTop (𝓝 (μ Set.univ)) := by
      rw [← hunion]; exact tendsto_measure_iUnion_atTop hmono
    have htend : Tendsto (fun n : ℕ ↦ μ.real (ball p ((n : ℝ) + 1))) atTop (𝓝 V) :=
      (ENNReal.tendsto_toReal hne_top).comp htend_m
    have htend_rhs : Tendsto (fun n : ℕ ↦ 20 * (V - μ.real (ball p ((n : ℝ) + 1))))
        atTop (𝓝 (20 * (V - V))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub htend)
    have hle_lim : V ≤ 20 * (V - V) :=
      le_of_tendsto_of_tendsto htend htend_rhs
        (Eventually.of_forall fun n : ℕ ↦ hball_ineq ((n : ℝ) + 1) (by positivity))
    have hball1_pos : 0 < μ.real (ball p 1) :=
      ENNReal.toReal_pos (isOpen_ball.measure_pos μ ⟨p, mem_ball_self zero_lt_one⟩).ne'
        (ne_top_of_le_ne_top hne_top (measure_mono (subset_univ _)))
    have hball1_le : μ.real (ball p 1) ≤ V := measureReal_mono (subset_univ _) hne_top
    linarith

end WithMeasure

end SteadyVolume

section Witnesses

private theorem riemannianVolume_euclideanSpace_univ_eq_top (d : ℕ) [NeZero d] :
    TauCeti.riemannianVolume (𝓡 d) (EuclideanSpace ℝ (Fin d)) Set.univ = ⊤ := by
  rw [TauCeti.Manifold.riemannianVolume_euclideanSpace d]
  by_contra hfin
  let V : ℝ := (volume (Set.univ : Set (EuclideanSpace ℝ (Fin d)))).toReal
  have hb1_pos : 0 < modelBallVolume d 0 1 :=
    modelBallVolume_pos (Nat.pos_of_ne_zero (NeZero.ne d)) zero_lt_one
  have hb1_eq := modelBallVolume_zero_curvature (n := d)
    (Nat.pos_of_ne_zero (NeZero.ne d)) zero_le_one
  let R : ℝ := |V| / modelBallVolume d 0 1 + 1
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [div_nonneg (abs_nonneg V) hb1_pos.le]
  have hle : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)).toReal ≤ V :=
    ENNReal.toReal_mono hfin (measure_mono (subset_univ _))
  rw [Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin d)) (by linarith),
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← hb1_eq] at hle
  have hpow : R ≤ R ^ d := le_self_pow₀ hR1 (NeZero.ne d)
  have hVR : |V| + modelBallVolume d 0 1 ≤ R ^ d * modelBallVolume d 0 1 := by
    calc |V| + modelBallVolume d 0 1 = R * modelBallVolume d 0 1 := by
            dsimp [R]; field_simp [hb1_pos.ne']
      _ ≤ R ^ d * modelBallVolume d 0 1 := mul_le_mul_of_nonneg_right hpow hb1_pos.le
  linarith [le_abs_self V]

/-- **Gaussian steady soliton witness on $\mathbb{R}^2$**: `f = 0`, `λ = 0`,
`Scal(0) + |∇f(0)|² = 0`, and infinite Riemannian volume. -/
theorem isGradientRicciSoliton_gaussian_euclideanSpace_two :
    IsGradientRicciSoliton (𝓡 2) (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) 0 ∧
      (leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))).scalarCurvature 0 +
        ‖mgradient (𝓡 2) (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) 0‖ ^ 2 = 0 ∧
      TauCeti.riemannianVolume (𝓡 2) (EuclideanSpace ℝ (Fin 2)) Set.univ = ⊤ := by
  have hsol : IsGradientRicciSoliton (𝓡 2) (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) 0 := by
    simpa using TauCeti.Manifold.isGradientRicciSoliton_gaussian_euclideanSpace 2 0
  refine ⟨hsol, ?_, riemannianVolume_euclideanSpace_univ_eq_top 2⟩
  rw [scalarCurvature_leviCivitaConnection_model_space, mgradient_const, Pi.zero_apply,
    norm_zero, zero_pow two_ne_zero, add_zero]

/-- **Linear steady soliton witness on $\mathbb{R}^1$**: `f(x) = x 0`, `λ = 0`,
`Scal(0) + |∇f(0)|² = 1 > 0`, and infinite Riemannian volume. -/
theorem isGradientRicciSoliton_linear_euclideanSpace_one :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    IsGradientRicciSoliton (𝓡 1) f 0 ∧
      (leviCivitaConnection (𝓡 1) (EuclideanSpace ℝ (Fin 1))).scalarCurvature 0 +
        ‖mgradient (𝓡 1) f 0‖ ^ 2 = 1 ∧
      TauCeti.riemannianVolume (𝓡 1) (EuclideanSpace ℝ (Fin 1)) Set.univ = ⊤ := by
  intro f
  let F1 := EuclideanSpace ℝ (Fin 1)
  let e₀ : F1 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg e₀])
  have hf_eq : f = fun x : F1 ↦ inner ℝ e₀ x := funext fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp [f, e₀]
  have hf_sm : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ f := by
    rw [hf_eq]; exact (innerSL ℝ e₀).contDiff.contMDiff
  have hgrad_f : ∀ x : F1, mgradient (𝓡 1) f x =
      (tangentSpaceCastModel (𝓡 1) x).symm e₀ := fun x ↦ by
    symm; rw [eq_mgradient_iff]; intro v
    rw [inner_tangentSpace_vectorSpace]
    change inner ℝ ((tangentSpaceCastModel (𝓡 1) x) ((tangentSpaceCastModel (𝓡 1) x).symm e₀))
      (NormedSpace.fromTangentSpace x v) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, mvfderiv_eq_fderiv, hf_eq]
    have hfd : fderiv ℝ (fun y : F1 ↦ inner ℝ e₀ y) x = innerSL ℝ e₀ :=
      (innerSL ℝ e₀).hasFDerivAt.fderiv
    rw [hfd]; rfl
  have hhess_f : ∀ (x : F1) (u v : TangentSpace (𝓡 1) x), hessian (𝓡 1) f x u v = 0 := by
    intro x u v
    rw [hessian_def]
    have hm : mgradient (𝓡 1) f = fun _ : F1 ↦ e₀ := funext hgrad_f
    have hconn := leviCivitaConnection_eq_fderiv_model_space (F := F1)
      (V := mgradient (𝓡 1) f) (x := x) (by rw [hm]; exact differentiableAt_const e₀)
      (tangentSpaceCastModel (𝓡 1) x u)
    rw [ContinuousLinearEquiv.symm_apply_apply] at hconn
    have hfderiv : fderiv ℝ (mgradient (𝓡 1) f) x = 0 := by
      rw [hm]; exact fderiv_const_apply e₀
    rw [inner_tangentSpace_vectorSpace]
    change inner ℝ (tangentSpaceCastModel (𝓡 1) x _) (tangentSpaceCastModel (𝓡 1) x v) = 0
    rw [hconn, hfderiv, zero_apply, inner_zero_left]
  refine ⟨⟨hf_sm, fun x u v ↦ ?_⟩, ?_, riemannianVolume_euclideanSpace_univ_eq_top 1⟩
  · rw [bakryEmeryRicci_apply, ricciTensor_leviCivitaConnection_model_space x,
      LinearMap.zero_apply, LinearMap.zero_apply, zero_add, hhess_f x u v, zero_mul]
  · rw [scalarCurvature_leviCivitaConnection_model_space, zero_add, hgrad_f 0]
    have hnorm : ‖(tangentSpaceCastModel (𝓡 1) (0 : F1)).symm e₀‖ = ‖e₀‖ := by
      rw [norm_tangentSpace_vectorSpace]
      change ‖(tangentSpaceCastModel (𝓡 1) (0 : F1))
        ((tangentSpaceCastModel (𝓡 1) (0 : F1)).symm e₀)‖ = ‖e₀‖
      rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [hnorm, he₀_norm, one_pow]

/-- **Compactness-sharpness witness on the flat $1$-torus $\mathbb{T}^1$**:
`FlatRiemannian 1` satisfies `Ric = 0` and is a steady soliton (`f = 0`), yet has finite volume. -/
theorem not_riemannianVolume_univ_eq_top_flatRiemannian_one :
    let J1 := ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)
    let T1 := UnitAddTorus.FlatRiemannian 1
    IsGradientRicciSoliton J1 (fun _ : T1 ↦ (0 : ℝ)) 0 ∧
      (∀ (x : T1) (v w : TangentSpace J1 x),
        (leviCivitaConnection J1 T1).ricciTensor x v w = 0) ∧
      TauCeti.riemannianVolume J1 T1 Set.univ ≠ ⊤ := by
  intro J1 T1
  let _ : IsManifold (𝓡 1) 2 (EuclideanSpace ℝ (Fin 1)) :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : IsManifold J1 2 T1 :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : IsContMDiffRiemannianBundle (𝓡 1) 1 (EuclideanSpace ℝ (Fin 1))
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ TangentSpace (𝓡 1) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : IsContMDiffRiemannianBundle J1 1 (Fin 1 → ℝ) (fun x : T1 ↦ TangentSpace J1 x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hf := UnitAddTorus.isLocalRiemannianIsometry_ofEuclideanFlatRiemannian (n := 1)
  have hRic : ∀ (x : T1) (v w : TangentSpace J1 x),
      (leviCivitaConnection J1 T1).ricciTensor x v w = 0 := fun x v w ↦ by
    obtain ⟨c, rfl⟩ := UnitAddTorus.surjective_ofEuclideanFlatRiemannian 1 x
    obtain ⟨L_c, hLc⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv c
    obtain ⟨u, rfl⟩ := L_c.surjective v
    obtain ⟨z, rfl⟩ := L_c.surjective w
    rw [hLc u, hLc z, hf.ricciTensor_mfderiv c u z,
      ricciTensor_leviCivitaConnection_model_space c]
    simp
  refine ⟨(isGradientRicciSoliton_const_iff 0 0).mpr (fun x v w ↦ by
    rw [hRic x v w, zero_mul]), hRic, measure_ne_top _ Set.univ⟩

end Witnesses

end Manifold
