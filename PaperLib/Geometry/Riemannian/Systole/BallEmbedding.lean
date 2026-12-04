/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.Systole.Defs
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal

import Mathlib.Analysis.Convex.Contractible
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Scaling

/-!
# Universal Cover Ball Embeddings and Constant Metric Rescaling

This module develops:
1. Volume preservation for local Riemannian isometries injective on an open set, together with
   injectivity and volume comparison for universal-cover metric balls of radius
   `0 < r < sys_g(M) / 2`.
2. Constant conformal metric rescaling (`WithMetric (g.rescale (fun _ ↦ λ ^ 2) ...)`), proving
   that the Riemannian systole scales by `λ > 0` and that the systolic ratio is scale invariant
   in dimension `2`.

## Main results

* `PaperLib.Riemannian.riemannianVolume_eq_of_isLocalRiemannianIsometry_injOn`: a local Riemannian
  isometry injective on an open set preserves `TauCeti.riemannianVolume`.
* `PaperLib.Riemannian.injOn_metricBall_of_isCoveringMap_of_lt_half_systole`,
  `PaperLib.Riemannian.riemannianVolume_metricBall_le_of_lt_half_systole`: universal-cover metric
  balls of radius `0 < r < sys_g(M) / 2` embed injectively and have volume at most `Vol_g(M)`.
* `PaperLib.Riemannian.riemannianSystole_rescale_const`,
  `PaperLib.Riemannian.riemannianSystoleReal_rescale_const`,
  `PaperLib.Riemannian.systolicRatio_rescale_const_two`: scaling of `riemannianSystole` by `λ > 0`
  and scale invariance of `systolicRatio` in dimension `2` under `λ ^ 2 • g`.
* `PaperLib.Riemannian.riemannianSystole_euclideanSpace_two_eq_top`: concrete base-case check on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* M. Berger, *A Panoramic View of Riemannian Geometry*, Springer-Verlag, Berlin, 2003.
* M. Gromov, *Filling Riemannian manifolds*, J. Differential Geom. 18 (1983), 1–147.
* M. G. Katz, *Systolic Geometry and Topology*, Math. Surveys Monogr. 137, AMS, 2007.
-/

public section

open Bundle Filter Function MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace PaperLib.Riemannian

universe u v

/-! ### 1. Volume preservation on injective open sets and universal-cover ball comparison -/

section BallEmbedding

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

private theorem isLocalDiffeomorph_of_isLocalRiemannianIsometry
    [I.Boundaryless]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {N : Type v} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) :
    IsLocalDiffeomorph I J ∞ f :=
  TauCeti.isLocalDiffeomorph_of_mfderiv_eq hf.contMDiff (by simp) fun x ↦ by
    obtain ⟨A, hA⟩ := hf.isInvertible_mfderiv x
    exact ⟨A, hA⟩

/-- A local Riemannian isometry `f : M → N` between boundaryless smooth Riemannian manifolds
that is injective on an open set `U ⊆ M` preserves the Riemannian volume of `U`. -/
theorem riemannianVolume_eq_of_isLocalRiemannianIsometry_injOn
    [I.Boundaryless]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {N : Type v} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [LindelofSpace N] [MeasurableSpace N] [BorelSpace N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace J y)]
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f)
    {U : Set M} (hU : IsOpen U) (hinj : Set.InjOn f U) :
    TauCeti.riemannianVolume I M U = TauCeti.riemannianVolume J N (f '' U) := by
  by_cases hU_empty : U = ∅
  · subst hU_empty
    simp
  have hM_ne : Nonempty M :=
    let ⟨x, _⟩ := Set.nonempty_iff_ne_empty.mpr hU_empty
    ⟨x⟩
  have hf_ld : IsLocalDiffeomorph I J ∞ f := isLocalDiffeomorph_of_isLocalRiemannianIsometry hf
  let Φ : PartialDiffeomorph I J M N ∞ :=
    (hf_ld.isLocalDiffeomorphOn U).partialDiffeomorphOfInjOn hU hinj
  have hΦ_src : Φ.source = U :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source (hf_ld.isLocalDiffeomorphOn U) hU hinj
  have hΦ_tgt : Φ.target = f '' U :=
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target (hf_ld.isLocalDiffeomorphOn U) hU hinj
  have hΦ_coe : ∀ x ∈ U, (Φ x : N) = f x := fun x _ ↦
    congrFun (IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn
      (hf_ld.isLocalDiffeomorphOn U) hU hinj) x
  have hf_img_meas : ∀ s : Set M, MeasurableSet s → s ⊆ U → MeasurableSet (f '' s) := by
    intro s hs hsU
    let gInv : Φ.target → M := Φ.target.domRestrict Φ.toPartialEquiv.symm
    have hgInv_cont : Continuous gInv := Φ.contMDiffOn_invFun.continuousOn.domRestrict
    have hpre_meas : MeasurableSet (gInv ⁻¹' s) := hgInv_cont.measurable hs
    have himg_meas : MeasurableSet ((Subtype.val : Φ.target → N) '' (gInv ⁻¹' s)) :=
      (Φ.open_target.isOpenEmbedding_subtypeVal.measurableEmbedding).measurableSet_image.mpr
        hpre_meas
    have himg_eq : (Subtype.val : Φ.target → N) '' (gInv ⁻¹' s) = f '' s := by
      ext y
      simp only [gInv, domRestrict_apply, mem_image, mem_preimage, Subtype.exists]
      constructor
      · rintro ⟨y, hy_tgt, hsym_s, rfl⟩
        refine ⟨Φ.toPartialEquiv.symm y, hsym_s, ?_⟩
        rw [← hΦ_coe _ (hsU hsym_s)]
        exact Φ.toPartialEquiv.right_inv hy_tgt
      · rintro ⟨x, hxs, rfl⟩
        have hx_src : x ∈ Φ.source := hΦ_src ▸ hsU hxs
        have hfx_eq : (Φ x : N) = f x := hΦ_coe x (hsU hxs)
        have hfx_tgt : f x ∈ Φ.target := hfx_eq ▸ Φ.toPartialEquiv.map_source hx_src
        refine ⟨f x, hfx_tgt, ?_, rfl⟩
        rw [← hfx_eq, Φ.toPartialEquiv.left_inv hx_src]
        exact hxs
    rwa [himg_eq] at himg_meas
  obtain ⟨tM, htM_cnt, htM_cov⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : M ↦ (chartAt H x).source) fun x ↦ chart_source_mem_nhds H x
  obtain ⟨tN, htN_cnt, htN_cov⟩ := LindelofSpace.elim_nhds_subcover
    (fun y : N ↦ (chartAt H' y).source) fun y ↦ chart_source_mem_nhds H' y
  let P : Set (M × N) := tM ×ˢ tN
  have hP_cnt : P.Countable := htM_cnt.prod htN_cnt
  have hP_ne : P.Nonempty := by
    obtain ⟨x₀⟩ := hM_ne
    obtain ⟨α, hα, _⟩ := mem_iUnion₂.mp (htM_cov ▸ mem_univ x₀)
    obtain ⟨β, hβ, _⟩ := mem_iUnion₂.mp (htN_cov ▸ mem_univ (f x₀))
    exact ⟨(α, β), hα, hβ⟩
  obtain ⟨u, hu_range⟩ := hP_cnt.exists_eq_range hP_ne
  let W : ℕ → Set M := fun n ↦
    U ∩ ((chartAt H (u n).1).source ∩ f ⁻¹' (chartAt H' (u n).2).source)
  have hW_open : ∀ n : ℕ, IsOpen (W n) := fun n ↦
    hU.inter ((chartAt H (u n).1).open_source.inter
      ((chartAt H' (u n).2).open_source.preimage hf.contMDiff.continuous))
  have hW_union : (⋃ n : ℕ, W n) = U := by
    ext x
    simp only [mem_iUnion, W, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨_, hxU, _⟩; exact hxU
    · intro hxU
      obtain ⟨α, hα, hxα⟩ := mem_iUnion₂.mp (htM_cov ▸ mem_univ x)
      obtain ⟨β, hβ, hfxβ⟩ := mem_iUnion₂.mp (htN_cov ▸ mem_univ (f x))
      have hab : (α, β) ∈ Set.range u := hu_range ▸ ⟨hα, hβ⟩
      obtain ⟨n, hn⟩ := hab
      refine ⟨n, hxU, ?_, ?_⟩
      · simpa [hn] using hxα
      · simpa [hn] using hfxβ
  let D : ℕ → Set M := disjointed W
  have hD_meas : ∀ n : ℕ, MeasurableSet (D n) :=
    MeasurableSet.disjointed fun n ↦ (hW_open n).measurableSet
  have hD_sub_W : ∀ n : ℕ, D n ⊆ W n := fun n ↦ disjointed_subset W n
  have hD_disj : Pairwise (Disjoint on D) := disjoint_disjointed W
  have hD_union : (⋃ n : ℕ, D n) = U := iUnion_disjointed.trans hW_union
  have hfD_disj : Pairwise (Disjoint on fun n ↦ f '' D n) := by
    intro m n hmn
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hxm, rfl⟩ ⟨y, hyn, hxy⟩
    have hxy_eq : x = y := hinj ((hD_sub_W m hxm).1) ((hD_sub_W n hyn).1) hxy.symm
    exact disjoint_left.mp (hD_disj hmn) hxm (hxy_eq ▸ hyn)
  have hfD_union : (⋃ n : ℕ, f '' D n) = f '' U := by
    rw [← image_iUnion, hD_union]
  have hpiece : ∀ n : ℕ,
      TauCeti.riemannianVolume I M (D n) = TauCeti.riemannianVolume J N (f '' D n) := by
    intro n
    have hsubU : D n ⊆ U := (hD_sub_W n).trans inter_subset_left
    have hsubα : D n ⊆ (chartAt H (u n).1).source :=
      (hD_sub_W n).trans (inter_subset_right.trans inter_subset_left)
    have hsubβ : MapsTo f (D n) (chartAt H' (u n).2).source := fun x hx ↦
      ((hD_sub_W n hx).2).2
    have hfDn_subβ : f '' D n ⊆ (chartAt H' (u n).2).source := hsubβ.image_subset
    rw [TauCeti.riemannianVolume_apply_of_subset hsubα,
      TauCeti.riemannianVolume_apply_of_subset hfDn_subβ,
      TauCeti.chartRiemannianVolume_image_of_inner_mfderiv (hD_meas n)
        (hinj.mono hsubU) hsubα hsubβ (fun x _ v w ↦ hf.inner_mfderiv x v w)]
  rw [← hfD_union, ← hD_union, measure_iUnion hD_disj hD_meas,
    measure_iUnion hfD_disj fun n ↦ hf_img_meas (D n) (hD_meas n)
      ((hD_sub_W n).trans inter_subset_left)]
  exact tsum_congr hpiece

omit [FiniteDimensional ℝ E] in
/-- **Universal-cover ball injectivity**: if `p : M' → M` is a universal Riemannian covering of a
smooth Riemannian manifold `(M, g)` (with simply connected `M'`), and `0 < 2 * r < sys_g(M)`, then
`p` is injective on every open metric ball `Metric.ball x' r` in `M'`. -/
theorem injOn_metricBall_of_isCoveringMap_of_lt_half_systole
    {M' : Type u} [MetricSpace M'] [ChartedSpace H M'] [SimplyConnectedSpace M']
    [RiemannianBundle (fun x' : M' ↦ TangentSpace I x')]
    [IsRiemannianManifold I M']
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {p : M' → M} (hp : IsCoveringMap p) (hloc : IsLocalRiemannianIsometry I I p)
    {r : ℝ} (hr : ENNReal.ofReal (2 * r) < riemannianSystole I M) (x' : M') :
    Set.InjOn p (Metric.ball x' r) := by
  intro y' hy' z' hz' hp_eq
  by_contra hne
  have hr_nonneg : 0 ≤ r := le_trans dist_nonneg (Metric.mem_ball.mp hy').le
  have hyx : edist y' x' < ENNReal.ofReal r := by
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr (Metric.mem_ball.mp hy')
  have hxz : edist x' z' < ENNReal.ofReal r := by
    rw [edist_dist, dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr (Metric.mem_ball.mp hz')
  have hyz_lt : Manifold.riemannianEDist I y' z' < ENNReal.ofReal (2 * r) := by
    rw [← IsRiemannianManifold.out (I := I)]
    calc
      edist y' z' ≤ edist y' x' + edist x' z' := edist_triangle y' x' z'
      _ < ENNReal.ofReal r + ENNReal.ofReal r := ENNReal.add_lt_add hyx hxz
      _ = ENNReal.ofReal (2 * r) := by
        rw [← ENNReal.ofReal_add hr_nonneg hr_nonneg, ← two_mul]
  rw [riemannianEDist_eq_iInf_pathELength_piecewise_zero_one I y' z'] at hyz_lt
  simp only [iInf_lt_iff] at hyz_lt
  obtain ⟨γ', hγ'_pw, hγ'0, hγ'1, hlen_lt⟩ := hyz_lt
  let γ : ℝ → M := p ∘ γ'
  have hγ_pw : IsPiecewiseContMDiffOn I 1 γ 0 1 :=
    hγ'_pw.induction_on (fun _ _ huv hpiece ↦
      .of_contMDiffOn huv ((hloc.contMDiff.of_le (by simp)).comp_contMDiffOn hpiece))
      fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂
  have hγ_loop : γ 0 = γ 1 := by
    simp only [γ, Function.comp_apply, hγ'0, hγ'1, hp_eq]
  have hγ_nc : ¬ IsContractibleLoop γ := by
    change ¬ IsContractibleLoop fun t ↦ p (γ' t)
    rw [isContractibleLoop_iff_lift_eq hp hγ'_pw.continuousOn fun _ _ ↦ rfl, hγ'0, hγ'1]
    exact Ne.symm hne
  have hsys_le : riemannianSystole I M ≤ ENNReal.ofReal (2 * r) := by
    calc
      riemannianSystole I M ≤ Manifold.pathELength I γ 0 1 :=
        riemannianSystole_le_pathELength
          ((isNonContractiblePiecewiseLoop_iff I γ).mpr ⟨hγ_pw, hγ_loop, hγ_nc⟩)
      _ = Manifold.pathELength I γ' 0 1 :=
        IsPiecewiseContMDiffOn.pathELength_comp_of_isLocalRiemannianIsometry hloc hγ'_pw
      _ ≤ ENNReal.ofReal (2 * r) := hlen_lt.le
  exact not_lt_of_ge hsys_le hr

/-- **Universal-cover ball volume comparison**: if `p : M' → M` is a universal Riemannian covering
of a smooth Riemannian manifold `(M, g)` and `0 < 2 * r < sys_g(M)`, then every open metric ball
`Metric.ball x' r` in `M'` has Riemannian volume at most `TauCeti.riemannianVolume I M Set.univ`. -/
theorem riemannianVolume_metricBall_le_of_lt_half_systole
    [I.Boundaryless]
    {M' : Type u} [MetricSpace M'] [ChartedSpace H M'] [SimplyConnectedSpace M']
    [IsManifold I ∞ M'] [LindelofSpace M'] [MeasurableSpace M'] [BorelSpace M']
    [RiemannianBundle (fun x' : M' ↦ TangentSpace I x')]
    [IsContinuousRiemannianBundle E (fun x' : M' ↦ TangentSpace I x')]
    [IsRiemannianManifold I M']
    {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {p : M' → M} (hp : IsCoveringMap p) (hloc : IsLocalRiemannianIsometry I I p)
    {r : ℝ} (hr : ENNReal.ofReal (2 * r) < riemannianSystole I M) (x' : M') :
    TauCeti.riemannianVolume I M' (Metric.ball x' r) ≤ TauCeti.riemannianVolume I M Set.univ := by
  have hinj := injOn_metricBall_of_isCoveringMap_of_lt_half_systole hp hloc hr x'
  rw [riemannianVolume_eq_of_isLocalRiemannianIsometry_injOn hloc Metric.isOpen_ball hinj]
  exact measure_mono (Set.subset_univ _)

end BallEmbedding

/-! ### 2. Constant conformal rescaling and scale invariance in dimension 2 -/

section ConstantRescaling

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem mfderiv_toWithMetric_comp_apply
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) I (TauCeti.WithMetric.toWithMetric g ∘ γ) t 1 : E) =
      mfderiv 𝓘(ℝ, ℝ) I γ t 1 := by
  by_cases hγt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t
  · have hcomp := mfderiv_comp t
      (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := g) (γ t)).mdifferentiableAt hγt
    rw [hcomp, TauCeti.WithMetric.mfderiv_toWithMetric]
    rfl
  · have hcomp_not : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (TauCeti.WithMetric.toWithMetric g ∘ γ) t := by
      intro h
      have h' := (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric
        ((TauCeti.WithMetric.toWithMetric g ∘ γ) t)).mdifferentiableAt.comp t h
      have heq : (TauCeti.WithMetric.ofWithMetric ∘ (TauCeti.WithMetric.toWithMetric g ∘ γ)) = γ :=
        funext fun s ↦ TauCeti.WithMetric.ofWithMetric_toWithMetric g (γ s)
      rw [heq] at h'
      exact hγt h'
    rw [mfderiv_zero_of_not_mdifferentiableAt hcomp_not, mfderiv_zero_of_not_mdifferentiableAt hγt]
    rfl

private theorem pathELength_toWithMetric_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (γ : ℝ → M) (a b : ℝ) :
    let ĝ := g.rescale (fun _ : M ↦ c) contMDiff_const fun _ ↦ hc
    Manifold.pathELength I ((TauCeti.WithMetric.toWithMetric ĝ) ∘ γ) a b =
      ENNReal.ofReal (Real.sqrt c) *
        Manifold.pathELength I ((TauCeti.WithMetric.toWithMetric g) ∘ γ) a b := by
  intro ĝ
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
    Manifold.pathELength_eq_lintegral_mfderiv_Ioo,
    ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  congr 1
  let v : TangentSpace I ((TauCeti.WithMetric.toWithMetric ĝ ∘ γ) t) :=
    mfderiv 𝓘(ℝ, ℝ) I (TauCeti.WithMetric.toWithMetric ĝ ∘ γ) t 1
  let w : TangentSpace I ((TauCeti.WithMetric.toWithMetric g ∘ γ) t) :=
    mfderiv 𝓘(ℝ, ℝ) I (TauCeti.WithMetric.toWithMetric g ∘ γ) t 1
  change ‖v‖ = Real.sqrt c * ‖w‖
  have hv_eq : mfderiv I I TauCeti.WithMetric.ofWithMetric
      ((TauCeti.WithMetric.toWithMetric ĝ ∘ γ) t) v = v := by
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
    rfl
  have hw_eq : mfderiv I I TauCeti.WithMetric.ofWithMetric
      ((TauCeti.WithMetric.toWithMetric g ∘ γ) t) w = w := by
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
    rfl
  have hvw : (v : E) = (w : E) :=
    (mfderiv_toWithMetric_comp_apply ĝ γ t).trans (mfderiv_toWithMetric_comp_apply g γ t).symm
  have hnorm_v : ‖v‖ ^ 2 = c * ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      TauCeti.WithMetric.inner_rescale, TauCeti.WithMetric.inner_def, hv_eq, hw_eq, hvw]
    rfl
  calc
    ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
    _ = Real.sqrt (c * ‖w‖ ^ 2) := by rw [hnorm_v]
    _ = Real.sqrt c * Real.sqrt (‖w‖ ^ 2) := Real.sqrt_mul hc.le _
    _ = Real.sqrt c * ‖w‖ := by rw [Real.sqrt_sq (norm_nonneg w)]

/-- Under constant positive metric rescaling `ĝ = (λ ^ 2) g` (`0 < λ`), the Riemannian systole
scales by `ENNReal.ofReal λ`. -/
theorem riemannianSystole_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {lam : ℝ} (hlam : 0 < lam) :
    let hc : 0 < lam ^ 2 := sq_pos_of_pos hlam
    let ĝ := g.rescale (fun _ : M ↦ lam ^ 2) contMDiff_const fun _ ↦ hc
    riemannianSystole I (TauCeti.WithMetric ĝ) =
      ENNReal.ofReal lam * riemannianSystole I (TauCeti.WithMetric g) := by
  intro hc ĝ
  let Φ : TauCeti.WithMetric g ≃ₘ^∞⟮I, I⟯ TauCeti.WithMetric ĝ :=
    (TauCeti.WithMetric.diffeomorph g ∞).trans (TauCeti.WithMetric.diffeomorph ĝ ∞).symm
  have hΦ_apply : ∀ x : TauCeti.WithMetric g,
      Φ x = TauCeti.WithMetric.toWithMetric ĝ x.ofWithMetric := fun x ↦ by
    simp [Φ]
  have hlen : ∀ γ : ℝ → TauCeti.WithMetric g,
      Manifold.pathELength I (Φ ∘ γ) 0 1 =
        ENNReal.ofReal lam * Manifold.pathELength I γ 0 1 := by
    intro γ
    have hcomp1 :
        Φ ∘ γ = TauCeti.WithMetric.toWithMetric ĝ ∘ (TauCeti.WithMetric.ofWithMetric ∘ γ) :=
      funext fun t ↦ hΦ_apply (γ t)
    have hcomp2 : TauCeti.WithMetric.toWithMetric g ∘ (TauCeti.WithMetric.ofWithMetric ∘ γ) = γ :=
      funext fun t ↦ TauCeti.WithMetric.toWithMetric_ofWithMetric g (γ t)
    rw [hcomp1, pathELength_toWithMetric_rescale_const g hc, hcomp2,
      Real.sqrt_sq hlam.le]
  have hne : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  refine le_antisymm ?_ ?_
  · rw [mul_comm, ← ENNReal.div_le_iff hne ENNReal.ofReal_ne_top]
    refine le_riemannianSystole_of_forall fun γ hγ ↦ ?_
    have hγ' : IsNonContractiblePiecewiseLoop I (Φ ∘ γ) :=
      (isNonContractiblePiecewiseLoop_comp_iff_of_diffeomorph (by simp) Φ γ).mpr hγ
    rw [ENNReal.div_le_iff hne ENNReal.ofReal_ne_top, mul_comm, ← hlen γ]
    exact riemannianSystole_le_pathELength hγ'
  · refine le_riemannianSystole_of_forall fun δ hδ ↦ ?_
    have hγ : IsNonContractiblePiecewiseLoop I (Φ.symm ∘ δ) :=
      (isNonContractiblePiecewiseLoop_comp_iff_of_diffeomorph (by simp) Φ.symm δ).mpr hδ
    have hcomp : Φ ∘ (Φ.symm ∘ δ) = δ := funext fun t ↦ Φ.apply_symm_apply (δ t)
    calc
      ENNReal.ofReal lam * riemannianSystole I (TauCeti.WithMetric g) ≤
          ENNReal.ofReal lam * Manifold.pathELength I (Φ.symm ∘ δ) 0 1 := by
        gcongr
        exact riemannianSystole_le_pathELength hγ
      _ = Manifold.pathELength I (Φ ∘ (Φ.symm ∘ δ)) 0 1 := (hlen (Φ.symm ∘ δ)).symm
      _ = Manifold.pathELength I δ 0 1 := by rw [hcomp]

/-- Real-valued scaling of `riemannianSystoleReal` under constant positive rescaling `(λ ^ 2) g`. -/
theorem riemannianSystoleReal_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {lam : ℝ} (hlam : 0 < lam) :
    let hc : 0 < lam ^ 2 := sq_pos_of_pos hlam
    let ĝ := g.rescale (fun _ : M ↦ lam ^ 2) contMDiff_const fun _ ↦ hc
    riemannianSystoleReal I (TauCeti.WithMetric ĝ) =
      lam * riemannianSystoleReal I (TauCeti.WithMetric g) := by
  intro hc ĝ
  rw [riemannianSystoleReal_def, riemannianSystoleReal_def,
    riemannianSystole_rescale_const g hlam, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le]

/-- In dimension `2`, the systolic ratio is invariant under constant positive metric rescaling
`ĝ = (λ ^ 2) g`. -/
theorem systolicRatio_rescale_const_two
    [CompactSpace M] (hdim : Module.finrank ℝ E = 2)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {lam : ℝ} (hlam : 0 < lam) :
    let hc : 0 < lam ^ 2 := sq_pos_of_pos hlam
    let ĝ := g.rescale (fun _ : M ↦ lam ^ 2) contMDiff_const fun _ ↦ hc
    systolicRatio I (TauCeti.WithMetric ĝ) = systolicRatio I (TauCeti.WithMetric g) := by
  intro hc ĝ
  have hvol : TauCeti.riemannianTotalVolume I (TauCeti.WithMetric ĝ) =
      lam ^ 2 * TauCeti.riemannianTotalVolume I (TauCeti.WithMetric g) := by
    rw [TauCeti.WithMetric.riemannianTotalVolume_rescale, hdim, Nat.cast_ofNat]
    norm_num [MeasureTheory.integral_const, TauCeti.riemannianTotalVolume_def, Measure.real,
      mul_comm]
  rw [systolicRatio_def, systolicRatio_def, riemannianSystoleReal_rescale_const g hlam, hvol,
    mul_pow]
  have hlam_sq : lam ^ 2 ≠ 0 := (sq_pos_of_pos hlam).ne'
  exact mul_div_mul_left _ _ hlam_sq

end ConstantRescaling

/-! ### 3. Concrete model-space check on the Euclidean plane -/

section ModelChecks

/-- The Euclidean plane `EuclideanSpace ℝ (Fin 2)` is simply connected and therefore has
infinite Riemannian systole `⊤`. -/
theorem riemannianSystole_euclideanSpace_two_eq_top :
    riemannianSystole (𝓡 2) (EuclideanSpace ℝ (Fin 2)) = ⊤ :=
  riemannianSystole_eq_top_of_simplyConnectedSpace (𝓡 2) (EuclideanSpace ℝ (Fin 2))

end ModelChecks

end PaperLib.Riemannian
