module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.LipschitzMaxwellRegularity.HalfSpaceTrace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.AreaFormula.Graph

/-!
# Gagliardo $H^1(\mathbb{R}^3) \to H^{1/2}(\partial\Omega_1)$ Boundary Trace Theory

On every bounded open domain $\Omega_1 \subset \mathbb{R}^3$ with uniformly $C^{2,0}$ boundary,
this module constructs the Euclidean frontier trace operator
`MeasureTheory.euclidFrontierTrace` on `TauCeti.W1p (volume : Measure Euclid3) ⊤ 2` and proves
the Gagliardo boundary trace inequality into $H^{1/2}(\partial\Omega_1)$:
1. Single $C^2$ chart flattening with a near/far split on $\partial\Omega_1 \times
   \partial\Omega_1$, reducing to `MeasureTheory.lintegral_flat_trace_sq_le` and
   `MeasureTheory.lintegral_flat_gagliardo_le` from `HalfSpaceTrace`.
2. Construction of `MeasureTheory.euclidFrontierTrace` by conjugating `TauCeti.W1p.frontierTrace`
   via `TauCeti.PDE.euclideanSplitEquiv`.
3. Global $H^{1/2}(\partial\Omega_1)$ bound on test functions via a smooth partition of unity,
   extended to all $u \in W^{1,2}(\mathbb{R}^3)$ by density and Fatou's lemma.

## Main declarations

* `MeasureTheory.euclidFrontierTrace`: bounded linear trace operator from
  `TauCeti.W1p volume ⊤ 2` into `Lp ℝ 2 ((μHE[2]).restrict (frontier Ω₁))`.
* `MeasureTheory.euclidFrontierTrace_ae_eq_of_continuous`: on a function agreeing a.e. with a
  continuous function $f$, `euclidFrontierTrace` equals $f$ a.e. on $\partial\Omega_1$.
* `MeasureTheory.euclidFrontierTrace_ofTestFunction_ae`: specialization to test functions.
* `MeasureTheory.exists_boundarySlobodeckijNorm_euclidFrontierTrace_le`: uniform Gagliardo
  $H^{1/2}(\partial\Omega_1)$ trace membership and norm estimate for $u \in W^{1,2}(\mathbb{R}^3)$.
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal Topology

namespace MeasureTheory

private abbrev Tan2 := EuclideanSpace ℝ (Fin 2)

private abbrev Split3 := WithLp 2 (ℝ × Tan2)

private abbrev splitEquiv3 : Euclid3 ≃ₗᵢ[ℝ] Split3 :=
  TauCeti.PDE.euclideanSplitEquiv (by omega : 0 < 3)

section SingleChartTrace

/-- Operator norm bound for the derivative of the graph-flattening shear
`S(t, y') = (t + ψ(y'), y')` when `‖Dψ(y')‖ ≤ M`. -/
private lemma norm_shear_fderiv_le {ψ : Tan2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ a b : Tan2, |ψ a - ψ b| ≤ M * ‖a - b‖) (y' : Tan2) :
    ‖((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Tan2).symm.toContinuousLinearMap.comp
      (((WithLp.fstL 2 ℝ ℝ Tan2) + (fderiv ℝ ψ y').comp (WithLp.sndL 2 ℝ ℝ Tan2)).prod
        (WithLp.sndL 2 ℝ ℝ Tan2)))‖ ≤ Real.sqrt (2 * M ^ 2 + 2) := by
  have hfd_le : ‖fderiv ℝ ψ y'‖ ≤ M := by
    have hlw : LipschitzWith M.toNNReal ψ := LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM]; exact hlip a b
    simpa [Real.coe_toNNReal M hM] using norm_fderiv_le_of_lipschitz ℝ hlw
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
    Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖v.fst + fderiv ℝ ψ y' v.snd‖ ^ 2 + ‖v.snd‖ ^ 2 ≤
    (2 * M ^ 2 + 2) * (‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2)
  have h1 : ‖fderiv ℝ ψ y' v.snd‖ ≤ M * ‖v.snd‖ :=
    ((fderiv ℝ ψ y').le_opNorm v.snd).trans (mul_le_mul_of_nonneg_right hfd_le (norm_nonneg _))
  have h2 : ‖v.fst + fderiv ℝ ψ y' v.snd‖ ^ 2 ≤ 2 * ‖v.fst‖ ^ 2 + 2 * (M * ‖v.snd‖) ^ 2 := by
    have htr := norm_add_le v.fst (fderiv ℝ ψ y' v.snd)
    have hsq : ‖v.fst + fderiv ℝ ψ y' v.snd‖ ^ 2 ≤ (‖v.fst‖ + M * ‖v.snd‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (htr.trans (add_le_add le_rfl h1)) 2
    nlinarith [sq_nonneg (‖v.fst‖ - M * ‖v.snd‖)]
  nlinarith [sq_nonneg ‖v.fst‖, sq_nonneg ‖v.snd‖, sq_nonneg M]

/-- The graph-flattening shear `S(t, y') = (t + ψ(y'), y')` preserves Lebesgue measure on
`Split3`. -/
private lemma measurePreserving_shear_split3 {ψ : Tan2 → ℝ} (hψ : Continuous ψ) :
    MeasurePreserving (fun w : Split3 ↦ WithLp.toLp 2 (w.fst + ψ w.snd, w.snd)) volume volume := by
  let eLp : ℝ × Tan2 ≃ₜ Split3 := (WithLp.homeomorphProd 2 ℝ Tan2).symm
  let sh : ℝ × Tan2 ≃ᵐ ℝ × Tan2 :=
    { toFun := fun p ↦ (p.1 + ψ p.2, p.2)
      invFun := fun p ↦ (p.1 - ψ p.2, p.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp
      measurable_toFun :=
        (measurable_fst.add (hψ.measurable.comp measurable_snd)).prodMk measurable_snd
      measurable_invFun :=
        (measurable_fst.sub (hψ.measurable.comp measurable_snd)).prodMk measurable_snd }
  have hsh_mp : MeasurePreserving sh volume volume := by
    refine ⟨sh.measurable, ?_⟩
    rw [Measure.volume_eq_prod]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply sh.measurable hs, Measure.prod_apply_symm (sh.measurable hs),
      Measure.prod_apply_symm hs]
    refine lintegral_congr fun y' ↦ ?_
    have hsec : MeasurableSet ((fun t : ℝ ↦ (t, y')) ⁻¹' s) :=
      hs.preimage (measurable_id.prodMk measurable_const)
    have hpre : (fun t : ℝ ↦ (t, y')) ⁻¹' (sh ⁻¹' s) =
        (fun t : ℝ ↦ t + ψ y') ⁻¹' ((fun t : ℝ ↦ (t, y')) ⁻¹' s) := rfl
    simpa only [hpre, Measure.map_apply (measurable_add_const _) hsec] using
      congrArg (fun μ : Measure ℝ ↦ μ ((fun t : ℝ ↦ (t, y')) ⁻¹' s))
        (map_add_right_eq_self (volume : Measure ℝ) (ψ y'))
  have hlp_mp := measurePreserving_toLp_split3
  have hlp_inv : MeasurePreserving eLp.symm volume volume :=
    ⟨eLp.symm.continuous.measurable, by
      have heLp : (WithLp.toLp 2 : ℝ × Tan2 → Split3) = eLp := rfl
      rw [← hlp_mp.map_eq, heLp,
        Measure.map_map eLp.symm.continuous.measurable eLp.continuous.measurable]
      have : (eLp.symm ∘ eLp) = id := funext fun p ↦ eLp.symm_apply_apply p
      simp [this]⟩
  have hcomp : (fun w : Split3 ↦ WithLp.toLp 2 (w.fst + ψ w.snd, w.snd)) =
      (WithLp.toLp 2) ∘ sh ∘ eLp.symm := rfl
  rw [hcomp]
  exact hlp_mp.comp (hsh_mp.comp hlp_inv)

/-- Single $C^2$ chart surface integral upper bound: for any nonnegative function $F$ on
`Euclid3`, integrating $F$ over `ball C.center r₀ ∩ frontier Ω₁` against `μHE[2]` is bounded by
`√(1 + M²)` times the Lebesgue integral of `F ∘ Φ` over `Tan2`. -/
private lemma setLIntegral_chartFrontier_le {Ω₁ : Set Euclid3} {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 ≤ M) (C : BoundaryGraphChart 3)
    (hψ : ContDiff ℝ 2 C.profile) (hlip : ∀ a b : Tan2, |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hm : C.MatchesCylinder r₀ M Ω₁) (F : Euclid3 → ℝ≥0∞) :
    (∫⁻ x in ball C.center r₀ ∩ frontier Ω₁, F x ∂(μHE[2] : Measure Euclid3)) ≤
      ENNReal.ofReal (Real.sqrt (1 + M ^ 2)) *
        ∫⁻ y' : Tan2,
          F (C.fromCoord (splitEquiv3.symm (TauCeti.normalGraphEmbedding C.profile y'))) := by
  let e_aff : Euclid3 ≃ᵃⁱ[ℝ] Euclid3 :=
    (AffineIsometryEquiv.constVAdd ℝ Euclid3 (-C.center)).trans C.rotation.toAffineIsometryEquiv
  have he_from : ∀ y : Euclid3, e_aff.symm y = C.fromCoord y := fun y ↦ by
    refine e_aff.symm_apply_eq.mpr ?_
    simp [e_aff, BoundaryGraphChart.fromCoord_apply, vadd_eq_add]
  have hmp_aff :
      MeasurePreserving e_aff.symm (μHE[2] : Measure Euclid3) (μHE[2] : Measure Euclid3) :=
    ⟨e_aff.symm.continuous.measurable, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply e_aff.symm.continuous.measurable hs]
      have hpre : e_aff.symm ⁻¹' s = e_aff '' s := by
        ext y; simp only [mem_preimage, mem_image]
        exact ⟨fun hy ↦ ⟨e_aff.symm y, hy, e_aff.apply_symm_apply y⟩,
          by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
      rw [hpre, e_aff.isometry.euclideanHausdorffMeasure_image]⟩
  have hmp_sp : MeasurePreserving splitEquiv3.symm (μHE[2] : Measure Split3)
      (μHE[2] : Measure Euclid3) :=
    ⟨splitEquiv3.symm.continuous.measurable, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply splitEquiv3.symm.continuous.measurable hs]
      have hpre : splitEquiv3.symm ⁻¹' s = splitEquiv3 '' s := by
        ext w; simp only [mem_preimage, mem_image]
        exact ⟨fun hw ↦ ⟨splitEquiv3.symm w, hw, splitEquiv3.apply_symm_apply w⟩,
          by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
      rw [hpre, splitEquiv3.isometry.euclideanHausdorffMeasure_image]⟩
  let Φ : Split3 → Euclid3 := fun w ↦ e_aff.symm (splitEquiv3.symm w)
  have hmp_Φ : MeasurePreserving Φ (μHE[2] : Measure Split3) (μHE[2] : Measure Euclid3) :=
    hmp_aff.comp hmp_sp
  have hemb_Φ : MeasurableEmbedding Φ :=
    e_aff.symm.toHomeomorph.measurableEmbedding.comp
      splitEquiv3.symm.toHomeomorph.measurableEmbedding
  have hsub : ball C.center r₀ ∩ frontier Ω₁ ⊆
      Φ '' (TauCeti.normalGraphEmbedding C.profile '' (univ : Set Tan2)) := fun x hx ↦ by
    rw [C.inter_ball_frontier_eq hm hr₀ hM, mem_ofPred_eq] at hx
    refine ⟨TauCeti.normalGraphEmbedding C.profile (tangentialCoord (C.toCoord x)),
      ⟨tangentialCoord (C.toCoord x), mem_univ _, rfl⟩, ?_⟩
    dsimp only [Φ]
    rw [he_from]
    have hsp : splitEquiv3.symm
        (TauCeti.normalGraphEmbedding C.profile (tangentialCoord (C.toCoord x))) = C.toCoord x := by
      apply splitEquiv3.injective
      rw [splitEquiv3.apply_symm_apply]
      apply WithLp.ofLp_injective 2; ext1
      · change (TauCeti.normalGraphEmbedding C.profile (tangentialCoord (C.toCoord x))).fst =
          (splitEquiv3 (C.toCoord x)).fst
        rw [TauCeti.normalGraphEmbedding_fst, splitEquiv3, TauCeti.PDE.fst_euclideanSplitEquiv]
        exact hx.2.symm
      · change (TauCeti.normalGraphEmbedding C.profile (tangentialCoord (C.toCoord x))).snd =
          (splitEquiv3 (C.toCoord x)).snd
        rw [TauCeti.normalGraphEmbedding_snd, splitEquiv3, TauCeti.PDE.snd_euclideanSplitEquiv]
    rw [hsp, C.fromCoord_toCoord]
  have hfd_le : ∀ y' : Tan2, ‖fderiv ℝ C.profile y'‖ ≤ M := fun y' ↦ by
    have hlw : LipschitzWith M.toNNReal C.profile := LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM]; exact hlip a b
    simpa [Real.coe_toNNReal M hM] using norm_fderiv_le_of_lipschitz ℝ hlw
  have hfr : Module.finrank ℝ Tan2 = 2 := finrank_euclideanSpace_fin
  have harea :=
    TauCeti.lintegral_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq_mul
      (φ := C.profile) MeasurableSet.univ (fun y' _ ↦ hψ.differentiable (by decide) y')
      (fun w ↦ F (Φ w))
  rw [hfr, Measure.restrict_univ] at harea
  calc ∫⁻ x in ball C.center r₀ ∩ frontier Ω₁, F x ∂(μHE[2] : Measure Euclid3)
    _ ≤ ∫⁻ x in Φ '' (TauCeti.normalGraphEmbedding C.profile '' univ), F x
          ∂(μHE[2] : Measure Euclid3) := lintegral_mono_set hsub
    _ = ∫⁻ w in TauCeti.normalGraphEmbedding C.profile '' univ, F (Φ w)
          ∂(μHE[2] : Measure Split3) :=
        (hmp_Φ.setLIntegral_comp_emb hemb_Φ F _).symm
    _ = ∫⁻ y' : Tan2, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)) *
          F (Φ (TauCeti.normalGraphEmbedding C.profile y')) := harea
    _ ≤ ∫⁻ y' : Tan2, ENNReal.ofReal (Real.sqrt (1 + M ^ 2)) *
          F (Φ (TauCeti.normalGraphEmbedding C.profile y')) := by
        refine lintegral_mono fun y' ↦ ?_
        gcongr
        exact hfd_le y'
    _ = ENNReal.ofReal (Real.sqrt (1 + M ^ 2)) *
          ∫⁻ y' : Tan2,
            F (C.fromCoord (splitEquiv3.symm (TauCeti.normalGraphEmbedding C.profile y'))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine congrArg _ (lintegral_congr fun y' ↦ by dsimp only [Φ]; rw [he_from])

/-- Single $C^2$ chart Gagliardo $H^{1/2}$ trace estimate on `μHE[2].restrict (frontier Ω₁)` for
every $v \in C_c^1(\mathbb{R}^3; \mathbb{R})$ with `tsupport v ⊆ ball C.center (r₀ / 2)`. -/
private lemma lintegral_chart_gagliardo_le {Ω₁ : Set Euclid3} {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 ≤ M) (hfin : (μHE[2] : Measure Euclid3) (frontier Ω₁) < ⊤)
    (C : BoundaryGraphChart 3) (hψ : ContDiff ℝ 2 C.profile)
    (hlip : ∀ a b : Tan2, |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hm : C.MatchesCylinder r₀ M Ω₁) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (v : Euclid3 → ℝ), ContDiff ℝ 1 v → HasCompactSupport v →
        tsupport v ⊆ ball C.center (r₀ / 2) →
        (∫⁻ x in frontier Ω₁, ∫⁻ y in frontier Ω₁,
            ENNReal.ofReal ((v x - v y) ^ 2 / ‖x - y‖ ^ 3)
            ∂(μHE[2] : Measure Euclid3) ∂(μHE[2] : Measure Euclid3)) ≤
          ENNReal.ofReal K *
            ∫⁻ x : Euclid3, ENNReal.ofReal (v x ^ 2 + ‖fderiv ℝ v x‖ ^ 2) := by
  let S_area : ℝ := Real.sqrt (1 + M ^ 2)
  let S_sh : ℝ := 2 * M ^ 2 + 2
  let c_sp : ℝ := ((volume : Measure Tan2).toSphere univ).toReal
  let c_fr : ℝ := ((μHE[2] : Measure Euclid3) (frontier Ω₁)).toReal
  let K : ℝ :=
    (1 + M ^ 2) * (27 * c_sp) * S_sh +
    2 * (2 / r₀) ^ 3 * c_fr * S_area * S_sh
  refine ⟨K, by positivity, fun v hv hvc hsupp ↦ ?_⟩
  let sh : Split3 → Split3 := fun w ↦ WithLp.toLp 2 (w.fst + C.profile w.snd, w.snd)
  let sh_inv : Split3 → Split3 := fun w ↦ WithLp.toLp 2 (w.fst - C.profile w.snd, w.snd)
  let sh_homeo : Split3 ≃ₜ Split3 :=
    { toFun := sh
      invFun := sh_inv
      left_inv := fun w ↦ by apply WithLp.ofLp_injective 2; ext <;> simp [sh, sh_inv]
      right_inv := fun w ↦ by apply WithLp.ofLp_injective 2; ext <;> simp [sh, sh_inv]
      continuous_toFun := (WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.comp
        (((WithLp.continuous_fst 2 ℝ Tan2).add
          (hψ.continuous.comp (WithLp.continuous_snd 2 ℝ Tan2))).prodMk
            (WithLp.continuous_snd 2 ℝ Tan2))
      continuous_invFun := (WithLp.homeomorphProd 2 ℝ Tan2).symm.continuous.comp
        (((WithLp.continuous_fst 2 ℝ Tan2).sub
          (hψ.continuous.comp (WithLp.continuous_snd 2 ℝ Tan2))).prodMk
            (WithLp.continuous_snd 2 ℝ Tan2)) }
  let e_aff : Euclid3 ≃ᵃⁱ[ℝ] Euclid3 :=
    (AffineIsometryEquiv.constVAdd ℝ Euclid3 (-C.center)).trans C.rotation.toAffineIsometryEquiv
  have he_from : ∀ y : Euclid3, e_aff.symm y = C.fromCoord y := fun y ↦ by
    refine e_aff.symm_apply_eq.mpr ?_
    simp [e_aff, BoundaryGraphChart.fromCoord_apply, vadd_eq_add]
  let Ψ : Split3 → Euclid3 := fun w ↦ e_aff.symm (splitEquiv3.symm (sh w))
  let vtilde : Split3 → ℝ := fun w ↦ v (Ψ w)
  have hsh_cd : ContDiff ℝ 2 sh :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Tan2).symm.toContinuousLinearMap.contDiff.comp
      (((WithLp.fstL 2 ℝ ℝ Tan2).contDiff.add
        (hψ.comp (WithLp.sndL 2 ℝ ℝ Tan2).contDiff)).prodMk (WithLp.sndL 2 ℝ ℝ Tan2).contDiff)
  have he_aff_eq : ⇑e_aff.symm = fun z ↦ e_aff.symm.linearIsometryEquiv z + e_aff.symm 0 :=
    funext fun z ↦ by simpa using e_aff.symm.map_vadd 0 z
  have hΨ_cd : ContDiff ℝ 2 Ψ := by
    have he_cd : ContDiff ℝ 2 (e_aff.symm : Euclid3 → Euclid3) := by
      rw [he_aff_eq]
      exact e_aff.symm.linearIsometryEquiv.toContinuousLinearMap.contDiff.add contDiff_const
    exact (he_cd.comp splitEquiv3.symm.toContinuousLinearMap.contDiff).comp hsh_cd
  have hvtilde_cd : ContDiff ℝ 1 vtilde := hv.comp (hΨ_cd.of_le (by decide))
  let hΨ_homeo : Split3 ≃ₜ Euclid3 :=
    sh_homeo.trans (splitEquiv3.symm.toHomeomorph.trans e_aff.symm.toHomeomorph)
  have hΨ_eq : (hΨ_homeo : Split3 → Euclid3) = Ψ := funext fun _ ↦ rfl
  have hΨ_emb : MeasurableEmbedding Ψ := hΨ_eq ▸ hΨ_homeo.measurableEmbedding
  have hvtilde_cpt : HasCompactSupport vtilde := by
    have hv_eq : vtilde = v ∘ ⇑hΨ_homeo := funext fun w ↦ by simp [vtilde, hΨ_eq]
    rw [hv_eq]
    exact hvc.comp_homeomorph hΨ_homeo
  have hΨ_mp : MeasurePreserving Ψ volume volume := by
    have h1 : MeasurePreserving e_aff.symm volume volume := by
      rw [he_aff_eq]
      exact (measurePreserving_add_right volume (e_aff.symm 0)).comp
        e_aff.symm.linearIsometryEquiv.measurePreserving
    have h2 : MeasurePreserving splitEquiv3.symm volume volume := splitEquiv3.symm.measurePreserving
    have h3 : MeasurePreserving sh volume volume := measurePreserving_shear_split3 hψ.continuous
    exact h1.comp (h2.comp h3)
  have hvtilde_0 : ∀ y' : Tan2,
      vtilde (WithLp.toLp 2 (0, y')) =
        v (C.fromCoord (splitEquiv3.symm (TauCeti.normalGraphEmbedding C.profile y'))) :=
    fun y' ↦ by
    dsimp only [vtilde, Ψ]
    rw [he_from]
    apply congrArg v
    apply congrArg C.fromCoord
    apply congrArg splitEquiv3.symm
    apply WithLp.ofLp_injective 2; ext1
    · change 0 + C.profile y' = (TauCeti.normalGraphEmbedding C.profile y').fst
      rw [zero_add, TauCeti.normalGraphEmbedding_fst]
    · change y' = (TauCeti.normalGraphEmbedding C.profile y').snd
      rw [TauCeti.normalGraphEmbedding_snd]
  have hdv_bound : ∀ w : Split3,
      ‖fderiv ℝ vtilde w‖ ^ 2 ≤ S_sh * ‖fderiv ℝ v (Ψ w)‖ ^ 2 := fun w ↦ by
    let dS : Split3 →L[ℝ] Split3 :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Tan2).symm.toContinuousLinearMap.comp
        (((WithLp.fstL 2 ℝ ℝ Tan2) +
          (fderiv ℝ C.profile w.snd).comp (WithLp.sndL 2 ℝ ℝ Tan2)).prod
            (WithLp.sndL 2 ℝ ℝ Tan2))
    have hsh_fd : HasFDerivAt sh dS w := by
      have hψd : HasFDerivAt C.profile (fderiv ℝ C.profile w.snd) w.snd :=
        (hψ.differentiable (by decide) _).hasFDerivAt
      have h1 : HasFDerivAt (fun z : Split3 ↦ z.fst + C.profile z.snd)
          ((WithLp.fstL 2 ℝ ℝ Tan2) +
            (fderiv ℝ C.profile w.snd).comp (WithLp.sndL 2 ℝ ℝ Tan2)) w :=
        (WithLp.fstL 2 ℝ ℝ Tan2).hasFDerivAt.add
          (hψd.comp w (WithLp.sndL 2 ℝ ℝ Tan2).hasFDerivAt)
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Tan2).symm.toContinuousLinearMap.hasFDerivAt
        |>.comp w (h1.prodMk (WithLp.sndL 2 ℝ ℝ Tan2).hasFDerivAt)
    have haff_fd : HasFDerivAt e_aff.symm e_aff.symm.linearIsometryEquiv.toContinuousLinearMap
        (splitEquiv3.symm (sh w)) := by
      rw [he_aff_eq]
      exact e_aff.symm.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt.add_const _
    have hcomp := (((hv.differentiable one_ne_zero _).hasFDerivAt.comp _ haff_fd).comp _
      splitEquiv3.symm.toContinuousLinearMap.hasFDerivAt).comp w hsh_fd
    rw [show vtilde = ((v ∘ ⇑e_aff.symm) ∘ ⇑splitEquiv3.symm) ∘ sh from rfl, hcomp.fderiv]
    have hn1 : ‖((fderiv ℝ v (Ψ w)).comp e_aff.symm.linearIsometryEquiv.toContinuousLinearMap).comp
        splitEquiv3.symm.toContinuousLinearMap‖ ≤ ‖fderiv ℝ v (Ψ w)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
      simp only [ContinuousLinearMap.comp_apply]
      calc ‖fderiv ℝ v (Ψ w) (e_aff.symm.linearIsometryEquiv (splitEquiv3.symm z))‖
        _ ≤ ‖fderiv ℝ v (Ψ w)‖ * ‖e_aff.symm.linearIsometryEquiv (splitEquiv3.symm z)‖ :=
            (fderiv ℝ v (Ψ w)).le_opNorm _
        _ = ‖fderiv ℝ v (Ψ w)‖ * ‖z‖ := by
            rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    have hnorm : ‖(((fderiv ℝ v (Ψ w)).comp
          e_aff.symm.linearIsometryEquiv.toContinuousLinearMap).comp
          splitEquiv3.symm.toContinuousLinearMap).comp dS‖ ≤
        Real.sqrt S_sh * ‖fderiv ℝ v (Ψ w)‖ := by
      calc _ ≤ ‖((fderiv ℝ v (Ψ w)).comp e_aff.symm.linearIsometryEquiv.toContinuousLinearMap).comp
              splitEquiv3.symm.toContinuousLinearMap‖ * ‖dS‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ v (Ψ w)‖ * Real.sqrt S_sh :=
            mul_le_mul hn1 (norm_shear_fderiv_le hM hlip w.snd) (norm_nonneg _) (norm_nonneg _)
        _ = Real.sqrt S_sh * ‖fderiv ℝ v (Ψ w)‖ := mul_comm _ _
    calc _ ≤ (Real.sqrt S_sh * ‖fderiv ℝ v (Ψ w)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = S_sh * ‖fderiv ℝ v (Ψ w)‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  let E_tot : ℝ≥0∞ := ∫⁻ x : Euclid3, ENNReal.ofReal (v x ^ 2 + ‖fderiv ℝ v x‖ ^ 2)
  have hbulk_grad :
      (∫⁻ w in (TauCeti.normalHalfSpace (E := Tan2) 0 : Set Split3),
          ENNReal.ofReal (‖fderiv ℝ vtilde w‖ ^ 2)) ≤ ENNReal.ofReal S_sh * E_tot := by
    calc ∫⁻ w in (TauCeti.normalHalfSpace (E := Tan2) 0 : Set Split3),
          ENNReal.ofReal (‖fderiv ℝ vtilde w‖ ^ 2)
      _ ≤ ∫⁻ w : Split3, ENNReal.ofReal (‖fderiv ℝ vtilde w‖ ^ 2) :=
          setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ w : Split3,
            ENNReal.ofReal S_sh * ENNReal.ofReal (v (Ψ w) ^ 2 + ‖fderiv ℝ v (Ψ w)‖ ^ 2) := by
          refine lintegral_mono fun w ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal
            ((hdv_bound w).trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (v (Ψ w))])
              (by positivity)))
      _ = ENNReal.ofReal S_sh * E_tot := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact congrArg (ENNReal.ofReal S_sh * ·)
            (hΨ_mp.lintegral_comp_emb hΨ_emb
              (fun x ↦ ENNReal.ofReal (v x ^ 2 + ‖fderiv ℝ v x‖ ^ 2)))
  have hbulk_both :
      (∫⁻ w in (TauCeti.normalHalfSpace (E := Tan2) 0 : Set Split3),
          ENNReal.ofReal (vtilde w ^ 2 + ‖fderiv ℝ vtilde w‖ ^ 2)) ≤
        ENNReal.ofReal S_sh * E_tot := by
    have hS_ge1 : (1 : ℝ) ≤ S_sh := by dsimp only [S_sh]; nlinarith [sq_nonneg M]
    calc ∫⁻ w in (TauCeti.normalHalfSpace (E := Tan2) 0 : Set Split3),
          ENNReal.ofReal (vtilde w ^ 2 + ‖fderiv ℝ vtilde w‖ ^ 2)
      _ ≤ ∫⁻ w : Split3, ENNReal.ofReal (vtilde w ^ 2 + ‖fderiv ℝ vtilde w‖ ^ 2) :=
          setLIntegral_le_lintegral _ _
      _ ≤ ∫⁻ w : Split3, ENNReal.ofReal S_sh *
            ENNReal.ofReal (v (Ψ w) ^ 2 + ‖fderiv ℝ v (Ψ w)‖ ^ 2) := by
          refine lintegral_mono fun w ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by
            have h1 : vtilde w ^ 2 ≤ S_sh * v (Ψ w) ^ 2 := by
              change v (Ψ w) ^ 2 ≤ S_sh * v (Ψ w) ^ 2; nlinarith [sq_nonneg (v (Ψ w))]
            linarith [hdv_bound w])
      _ = ENNReal.ofReal S_sh * E_tot := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact congrArg (ENNReal.ofReal S_sh * ·)
            (hΨ_mp.lintegral_comp_emb hΨ_emb
              (fun x ↦ ENNReal.ofReal (v x ^ 2 + ‖fderiv ℝ v x‖ ^ 2)))
  have hL2_v : (∫⁻ x in frontier Ω₁, ENNReal.ofReal (v x ^ 2) ∂(μHE[2] : Measure Euclid3)) ≤
      ENNReal.ofReal (S_area * S_sh) * E_tot := by
    have hsupp_sub : frontier Ω₁ ∩ Function.support (fun x ↦ ENNReal.ofReal (v x ^ 2)) ⊆
        ball C.center r₀ ∩ frontier Ω₁ := by
      rintro x ⟨hxF, hxS⟩
      have hne : v x ≠ 0 := fun h0 ↦ hxS (by simp [h0])
      have hball : x ∈ ball C.center (r₀ / 2) := hsupp (subset_tsupport v hne)
      exact ⟨ball_subset_ball (by linarith) hball, hxF⟩
    have hres : (∫⁻ x in frontier Ω₁, ENNReal.ofReal (v x ^ 2) ∂(μHE[2] : Measure Euclid3)) ≤
        ∫⁻ x in ball C.center r₀ ∩ frontier Ω₁, ENNReal.ofReal (v x ^ 2)
          ∂(μHE[2] : Measure Euclid3) := by
      rw [← lintegral_indicator isClosed_frontier.measurableSet,
        ← lintegral_indicator (isOpen_ball.measurableSet.inter isClosed_frontier.measurableSet)]
      refine lintegral_mono fun x ↦ ?_
      by_cases hxF : x ∈ frontier Ω₁
      · rw [indicator_of_mem hxF]
        by_cases h0 : ENNReal.ofReal (v x ^ 2) = 0
        · rw [h0]; exact bot_le
        · rw [indicator_of_mem (hsupp_sub ⟨hxF, h0⟩)]
      · rw [indicator_of_notMem hxF]; exact bot_le
    calc ∫⁻ x in frontier Ω₁, ENNReal.ofReal (v x ^ 2) ∂(μHE[2] : Measure Euclid3)
      _ ≤ ENNReal.ofReal S_area *
            ∫⁻ y' : Tan2, ENNReal.ofReal (vtilde (WithLp.toLp 2 (0, y')) ^ 2) := by
          refine hres.trans ?_
          simpa only [hvtilde_0] using setLIntegral_chartFrontier_le hr₀ hM C hψ hlip hm
            (fun x ↦ ENNReal.ofReal (v x ^ 2))
      _ ≤ ENNReal.ofReal S_area * (ENNReal.ofReal S_sh * E_tot) := by
          gcongr
          exact (lintegral_flat_trace_sq_le hvtilde_cd hvtilde_cpt).trans hbulk_both
      _ = ENNReal.ofReal (S_area * S_sh) * E_tot := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  let B₁ : Set Euclid3 := ball C.center r₀
  let dq : Euclid3 → Euclid3 → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal ((v x - v y) ^ 2 / ‖x - y‖ ^ 3)
  let nearFn : Euclid3 × Euclid3 → ℝ≥0∞ := (B₁ ×ˢ B₁).indicator (fun p ↦ dq p.1 p.2)
  have hsplit_pt : ∀ x y : Euclid3, dq x y ≤
      nearFn (x, y) +
      ENNReal.ofReal ((2 / r₀) ^ 3) * (ENNReal.ofReal (v x ^ 2) + ENNReal.ofReal (v y ^ 2)) := by
    intro x y
    by_cases hxy : (x, y) ∈ B₁ ×ˢ B₁
    · simp only [nearFn, indicator_of_mem hxy]
      exact le_self_add
    · simp only [nearFn, indicator_of_notMem hxy, zero_add]
      have hfar : (v x - v y) ^ 2 / ‖x - y‖ ^ 3 ≤ (2 / r₀) ^ 3 * (v x ^ 2 + v y ^ 2) := by
        by_cases hx0 : x ∈ ball C.center (r₀ / 2)
        · have hy_not : y ∉ B₁ := fun hy ↦ hxy ⟨ball_subset_ball (by linarith) hx0, hy⟩
          have hvy : v y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
            hy_not (ball_subset_ball (by linarith) (hsupp hm))
          have hdist : r₀ / 2 ≤ ‖x - y‖ := by
            have h1 : dist x C.center < r₀ / 2 := mem_ball.mp hx0
            have h2 : r₀ ≤ dist y C.center := not_lt.mp (by simpa [B₁, mem_ball] using hy_not)
            have htri := dist_triangle y x C.center
            rw [dist_comm y x, dist_eq_norm x y] at htri
            linarith
          rw [hvy, sub_zero, zero_pow two_ne_zero, add_zero]
          calc v x ^ 2 / ‖x - y‖ ^ 3
            _ ≤ v x ^ 2 / (r₀ / 2) ^ 3 :=
                div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
                  (pow_le_pow_left₀ (by positivity) hdist 3)
            _ = (2 / r₀) ^ 3 * v x ^ 2 := by field_simp [hr₀.ne']
        · have hvx : v x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx0 (hsupp hm)
          by_cases hy0 : y ∈ ball C.center (r₀ / 2)
          · have hx_not : x ∉ B₁ := fun hx ↦ hxy ⟨hx, ball_subset_ball (by linarith) hy0⟩
            have hdist : r₀ / 2 ≤ ‖x - y‖ := by
              have h1 : dist y C.center < r₀ / 2 := mem_ball.mp hy0
              have h2 : r₀ ≤ dist x C.center := not_lt.mp (by simpa [B₁, mem_ball] using hx_not)
              have htri := dist_triangle x y C.center
              rw [dist_eq_norm x y] at htri
              linarith
            rw [hvx, zero_sub, neg_sq, zero_pow two_ne_zero, zero_add]
            calc v y ^ 2 / ‖x - y‖ ^ 3
              _ ≤ v y ^ 2 / (r₀ / 2) ^ 3 :=
                  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
                    (pow_le_pow_left₀ (by positivity) hdist 3)
              _ = (2 / r₀) ^ 3 * v y ^ 2 := by field_simp [hr₀.ne']
          · have hvy : v y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy0 (hsupp hm)
            simp [hvx, hvy]
      calc dq x y
        _ ≤ ENNReal.ofReal ((2 / r₀) ^ 3 * (v x ^ 2 + v y ^ 2)) := ENNReal.ofReal_le_ofReal hfar
        _ = ENNReal.ofReal ((2 / r₀) ^ 3) *
              (ENNReal.ofReal (v x ^ 2) + ENNReal.ofReal (v y ^ 2)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have hnear :
      (∫⁻ x in frontier Ω₁, ∫⁻ y in frontier Ω₁,
          nearFn (x, y) ∂(μHE[2] : Measure Euclid3) ∂(μHE[2] : Measure Euclid3)) ≤
        ENNReal.ofReal ((1 + M ^ 2) * (27 * c_sp) * S_sh) * E_tot := by
    have hrew : (∫⁻ x in frontier Ω₁, ∫⁻ y in frontier Ω₁,
          nearFn (x, y) ∂(μHE[2] : Measure Euclid3) ∂(μHE[2] : Measure Euclid3)) =
        ∫⁻ x in B₁ ∩ frontier Ω₁, ∫⁻ y in B₁ ∩ frontier Ω₁, dq x y
          ∂(μHE[2] : Measure Euclid3) ∂(μHE[2] : Measure Euclid3) := by
      have hB1m : MeasurableSet B₁ := isOpen_ball.measurableSet
      rw [← Measure.restrict_restrict hB1m, ← lintegral_indicator hB1m]
      refine setLIntegral_congr_fun isClosed_frontier.measurableSet fun x _ ↦ ?_
      by_cases hx : x ∈ B₁
      · rw [indicator_of_mem hx, ← lintegral_indicator hB1m]
        refine setLIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ ?_
        by_cases hy : y ∈ B₁
        · simp [nearFn, hx, hy]
        · simp [nearFn, hx, hy]
      · rw [indicator_of_notMem hx]
        simp [nearFn, hx]
    let Φ_g : Tan2 → Euclid3 :=
      fun y' ↦ C.fromCoord (splitEquiv3.symm (TauCeti.normalGraphEmbedding C.profile y'))
    have hmetric : ∀ x' y' : Tan2, ‖x' - y'‖ ≤ ‖Φ_g x' - Φ_g y'‖ := fun x' y' ↦ by
      have h1 : ‖Φ_g x' - Φ_g y'‖ =
          ‖TauCeti.normalGraphEmbedding C.profile x' -
            TauCeti.normalGraphEmbedding C.profile y'‖ := by
        dsimp only [Φ_g]
        rw [BoundaryGraphChart.fromCoord_apply, BoundaryGraphChart.fromCoord_apply,
          add_sub_add_left_eq_sub, ← map_sub, C.rotation.symm.norm_map,
          ← map_sub, splitEquiv3.symm.norm_map]
      rw [h1, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      have hsnd : (TauCeti.normalGraphEmbedding C.profile x' -
          TauCeti.normalGraphEmbedding C.profile y').snd = x' - y' := by
        change (TauCeti.normalGraphEmbedding C.profile x').snd -
          (TauCeti.normalGraphEmbedding C.profile y').snd = x' - y'
        rw [TauCeti.normalGraphEmbedding_snd, TauCeti.normalGraphEmbedding_snd]
      rw [hsnd]; linarith [sq_nonneg ‖(TauCeti.normalGraphEmbedding C.profile x' -
        TauCeti.normalGraphEmbedding C.profile y').fst‖]
    have hstep1 :
        (∫⁻ x in B₁ ∩ frontier Ω₁, ∫⁻ y in B₁ ∩ frontier Ω₁, dq x y
            ∂(μHE[2] : Measure Euclid3) ∂(μHE[2] : Measure Euclid3)) ≤
          ENNReal.ofReal S_area * ENNReal.ofReal S_area *
            ∫⁻ x' : Tan2, ∫⁻ y' : Tan2, dq (Φ_g x') (Φ_g y') := by
      calc _ ≤ ENNReal.ofReal S_area * ∫⁻ x' : Tan2,
              ∫⁻ y in B₁ ∩ frontier Ω₁, dq (Φ_g x') y ∂(μHE[2] : Measure Euclid3) :=
            setLIntegral_chartFrontier_le hr₀ hM C hψ hlip hm _
        _ ≤ ENNReal.ofReal S_area * ∫⁻ x' : Tan2,
              ENNReal.ofReal S_area * ∫⁻ y' : Tan2, dq (Φ_g x') (Φ_g y') := by
            gcongr with x'
            exact setLIntegral_chartFrontier_le hr₀ hM C hψ hlip hm _
        _ = ENNReal.ofReal S_area * ENNReal.ofReal S_area *
              ∫⁻ x' : Tan2, ∫⁻ y' : Tan2, dq (Φ_g x') (Φ_g y') := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
    have hstep2 :
        (∫⁻ x' : Tan2, ∫⁻ y' : Tan2, dq (Φ_g x') (Φ_g y')) ≤
          ∫⁻ x' : Tan2, ∫⁻ y' : Tan2,
            ENNReal.ofReal ((vtilde (WithLp.toLp 2 (0, x')) -
              vtilde (WithLp.toLp 2 (0, y'))) ^ 2 / ‖x' - y'‖ ^ 3) := by
      refine lintegral_mono fun x' ↦ lintegral_mono fun y' ↦ ENNReal.ofReal_le_ofReal ?_
      rw [hvtilde_0 x', hvtilde_0 y']
      by_cases hxy : x' = y'
      · subst hxy; simp
      · have hpos : 0 < ‖x' - y'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hpos 3)
          (pow_le_pow_left₀ hpos.le (hmetric x' y') 3)
    have hS_sq : ENNReal.ofReal S_area * ENNReal.ofReal S_area = ENNReal.ofReal (1 + M ^ 2) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (by positivity)]
    have hc_sp_eq : 27 * (volume : Measure Tan2).toSphere univ = ENNReal.ofReal (27 * c_sp) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal (measure_ne_top _ _)]
      norm_num
    rw [hrew]
    calc _ ≤ ENNReal.ofReal (1 + M ^ 2) *
            ((27 * (volume : Measure Tan2).toSphere univ) *
              ∫⁻ w in (TauCeti.normalHalfSpace (E := Tan2) 0 : Set Split3),
                ENNReal.ofReal (‖fderiv ℝ vtilde w‖ ^ 2)) := by
          rw [← hS_sq]
          refine hstep1.trans ?_
          gcongr
          exact hstep2.trans (lintegral_flat_gagliardo_le hvtilde_cd hvtilde_cpt)
      _ ≤ ENNReal.ofReal (1 + M ^ 2) *
            (ENNReal.ofReal (27 * c_sp) * (ENNReal.ofReal S_sh * E_tot)) := by
          rw [hc_sp_eq]
          gcongr
      _ = ENNReal.ofReal ((1 + M ^ 2) * (27 * c_sp) * S_sh) * E_tot := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  have hfar_int :
      (∫⁻ x in frontier Ω₁, ∫⁻ y in frontier Ω₁,
          ENNReal.ofReal ((2 / r₀) ^ 3) * (ENNReal.ofReal (v x ^ 2) + ENNReal.ofReal (v y ^ 2))
          ∂(μHE[2] : Measure Euclid3) ∂(μHE[2] : Measure Euclid3)) ≤
        ENNReal.ofReal (2 * (2 / r₀) ^ 3 * c_fr * S_area * S_sh) * E_tot := by
    have hv2m : Measurable (fun x : Euclid3 ↦ ENNReal.ofReal (v x ^ 2)) :=
      (hv.continuous.pow 2).measurable.ennreal_ofReal
    have hinner : ∀ x : Euclid3,
        (∫⁻ y in frontier Ω₁,
            ENNReal.ofReal ((2 / r₀) ^ 3) * (ENNReal.ofReal (v x ^ 2) + ENNReal.ofReal (v y ^ 2))
            ∂(μHE[2] : Measure Euclid3)) =
          ENNReal.ofReal ((2 / r₀) ^ 3) *
            (ENNReal.ofReal (v x ^ 2) * (μHE[2] : Measure Euclid3) (frontier Ω₁) +
              ∫⁻ y in frontier Ω₁,
                ENNReal.ofReal (v y ^ 2) ∂(μHE[2] : Measure Euclid3)) := fun x ↦ by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
        setLIntegral_const]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_right _ measurable_const, lintegral_mul_const _ hv2m, setLIntegral_const]
    have hsum2 :
        (∫⁻ x in frontier Ω₁, ENNReal.ofReal (v x ^ 2) ∂(μHE[2] : Measure Euclid3)) *
            (μHE[2] : Measure Euclid3) (frontier Ω₁) +
          (∫⁻ y in frontier Ω₁, ENNReal.ofReal (v y ^ 2) ∂(μHE[2] : Measure Euclid3)) *
            (μHE[2] : Measure Euclid3) (frontier Ω₁) =
        2 * (μHE[2] : Measure Euclid3) (frontier Ω₁) *
          (∫⁻ x in frontier Ω₁, ENNReal.ofReal (v x ^ 2) ∂(μHE[2] : Measure Euclid3)) := by ring
    rw [hsum2, ← ENNReal.ofReal_toReal hfin.ne]
    calc ENNReal.ofReal ((2 / r₀) ^ 3) *
          (2 * ENNReal.ofReal c_fr *
            ∫⁻ x in frontier Ω₁, ENNReal.ofReal (v x ^ 2) ∂(μHE[2] : Measure Euclid3))
      _ ≤ ENNReal.ofReal ((2 / r₀) ^ 3) *
            (2 * ENNReal.ofReal c_fr * (ENNReal.ofReal (S_area * S_sh) * E_tot)) := by
          gcongr
      _ = ENNReal.ofReal (2 * (2 / r₀) ^ 3 * c_fr * S_area * S_sh) * E_tot := by
          have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [h2]
          calc ENNReal.ofReal ((2 / r₀) ^ 3) *
                (ENNReal.ofReal 2 * ENNReal.ofReal c_fr *
                  (ENNReal.ofReal (S_area * S_sh) * E_tot))
            _ = (ENNReal.ofReal 2 * ENNReal.ofReal ((2 / r₀) ^ 3) * ENNReal.ofReal c_fr *
                  ENNReal.ofReal (S_area * S_sh)) * E_tot := by ring
            _ = ENNReal.ofReal (2 * (2 / r₀) ^ 3 * c_fr * S_area * S_sh) * E_tot := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_mul (by positivity)]
                congr 2; ring
  have hmeas_near : Measurable nearFn := by
    have hm_dq : Measurable (fun p : Euclid3 × Euclid3 ↦ dq p.1 p.2) :=
      ((((hv.continuous.measurable.comp measurable_fst).sub
        (hv.continuous.measurable.comp measurable_snd)).pow_const 2).div
          ((measurable_fst.sub measurable_snd).norm.pow_const 3)).ennreal_ofReal
    exact hm_dq.indicator (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet)
  have hmeas_near_outer : Measurable (fun x : Euclid3 ↦
      ∫⁻ y in frontier Ω₁, nearFn (x, y) ∂(μHE[2] : Measure Euclid3)) := by
    have : IsFiniteMeasure ((μHE[2] : Measure Euclid3).restrict (frontier Ω₁)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    exact Measurable.lintegral_prod_right' hmeas_near
  calc ∫⁻ x in frontier Ω₁, ∫⁻ y in frontier Ω₁, dq x y
        ∂(μHE[2] : Measure Euclid3) ∂(μHE[2] : Measure Euclid3)
    _ ≤ ∫⁻ x in frontier Ω₁, ∫⁻ y in frontier Ω₁,
          (nearFn (x, y) +
            ENNReal.ofReal ((2 / r₀) ^ 3) * (ENNReal.ofReal (v x ^ 2) + ENNReal.ofReal (v y ^ 2)))
          ∂(μHE[2] : Measure Euclid3) ∂(μHE[2] : Measure Euclid3) :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hsplit_pt x y
    _ = (∫⁻ x in frontier Ω₁, ∫⁻ y in frontier Ω₁,
            nearFn (x, y) ∂(μHE[2] : Measure Euclid3) ∂(μHE[2] : Measure Euclid3)) +
        (∫⁻ x in frontier Ω₁, ∫⁻ y in frontier Ω₁,
            ENNReal.ofReal ((2 / r₀) ^ 3) * (ENNReal.ofReal (v x ^ 2) + ENNReal.ofReal (v y ^ 2))
            ∂(μHE[2] : Measure Euclid3) ∂(μHE[2] : Measure Euclid3)) := by
        have hadd_in : ∀ x : Euclid3,
            (∫⁻ y in frontier Ω₁,
                (nearFn (x, y) +
                  ENNReal.ofReal ((2 / r₀) ^ 3) *
                    (ENNReal.ofReal (v x ^ 2) + ENNReal.ofReal (v y ^ 2)))
                ∂(μHE[2] : Measure Euclid3)) =
              (∫⁻ y in frontier Ω₁, nearFn (x, y) ∂(μHE[2] : Measure Euclid3)) +
              (∫⁻ y in frontier Ω₁, ENNReal.ofReal ((2 / r₀) ^ 3) *
                  (ENNReal.ofReal (v x ^ 2) + ENNReal.ofReal (v y ^ 2))
                  ∂(μHE[2] : Measure Euclid3)) := fun x ↦
          lintegral_add_left (hmeas_near.comp (measurable_const.prodMk measurable_id)) _
        simp_rw [hadd_in]
        exact lintegral_add_left hmeas_near_outer _
    _ ≤ ENNReal.ofReal ((1 + M ^ 2) * (27 * c_sp) * S_sh) * E_tot +
          ENNReal.ofReal (2 * (2 / r₀) ^ 3 * c_fr * S_area * S_sh) * E_tot :=
        add_le_add hnear hfar_int
    _ = ENNReal.ofReal K * E_tot := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]

end SingleChartTrace

section EuclideanFrontierTrace

private lemma frontierSurfaceMeasure_eq_smul_euclidean (Ω₁ : Set Euclid3) :
    frontierSurfaceMeasure Ω₁ =
      (volume (ball (0 : Tan2) 1) / 2 ^ 2)⁻¹ •
        ((μHE[2] : Measure Euclid3).restrict (frontier Ω₁)) := by
  have hc0 : (volume (ball (0 : Tan2) 1) / 2 ^ 2) ≠ 0 := by
    refine ENNReal.div_ne_zero.mpr ⟨(measure_ball_pos volume (0 : Tan2) one_pos).ne', by norm_num⟩
  have hctop : (volume (ball (0 : Tan2) 1) / 2 ^ 2) ≠ ⊤ :=
    ENNReal.div_ne_top measure_ball_lt_top.ne (by norm_num)
  rw [frontierSurfaceMeasure_def, TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure 2,
    Measure.restrict_smul, smul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul]

/-- **Euclidean frontier trace operator** `W^{1,2}(ℝ³) →L[ℝ] L²(∂Ω₁, μHE[2])` on any bounded
Lipschitz domain `Ω₁ ⊂ ℝ³`, obtained by conjugating `TauCeti.W1p.frontierTrace` by
`TauCeti.PDE.euclideanSplitEquiv`. -/
def euclidFrontierTrace {Ω₁ : Set Euclid3} (hΩ₁ : IsBoundedLipschitzDomain Ω₁) :
    TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 →L[ℝ]
      Lp ℝ 2 ((μHE[2] : Measure Euclid3).restrict (frontier Ω₁)) := by
  let hex := TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ₁
    (by omega : 0 < 3)
  let hLD := hex.choose_spec.1
  let hbdd := hex.choose_spec.2
  let V : Opens Split3 := ⟨splitEquiv3 '' Ω₁, splitEquiv3.toHomeomorph.isOpen_image.mpr hΩ₁.isOpen⟩
  let g : Split3 ≃ᵃⁱ[ℝ] Euclid3 := splitEquiv3.symm.toAffineIsometryEquiv
  have htop : (⊤ : Opens Split3) = g ⁻¹' (⊤ : Opens Euclid3) := by ext z; simp
  let T_in : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2 →L[ℝ]
      TauCeti.W1p (volume : Measure Split3) V 2 :=
    (TauCeti.W1p.restrictL (le_top : V ≤ ⊤)).comp
      (TauCeti.W1p.compAffineIsometryEquivL g htop)
  let T_tr : TauCeti.W1p (volume : Measure Split3) V 2 →L[ℝ]
      Lp ℝ 2
        ((μHE[Module.finrank ℝ Tan2] : Measure Split3).restrict (frontier (V : Set Split3))) :=
    TauCeti.W1p.frontierTrace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hLD hbdd
  have hmp : MeasurePreserving splitEquiv3
      ((μHE[2] : Measure Euclid3).restrict (frontier Ω₁))
      ((μHE[Module.finrank ℝ Tan2] : Measure Split3).restrict (frontier (V : Set Split3))) := by
    refine ⟨splitEquiv3.continuous.measurable, ?_⟩
    have hfr : Module.finrank ℝ Tan2 = 2 := finrank_euclideanSpace_fin
    rw [hfr]
    have hF : splitEquiv3 '' frontier Ω₁ = frontier (V : Set Split3) :=
      splitEquiv3.toHomeomorph.image_frontier Ω₁
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply splitEquiv3.continuous.measurable hs,
      Measure.restrict_apply (splitEquiv3.continuous.measurable hs),
      Measure.restrict_apply hs, ← hF]
    have himg : splitEquiv3 '' (splitEquiv3 ⁻¹' s ∩ frontier Ω₁) =
        s ∩ splitEquiv3 '' frontier Ω₁ :=
      image_preimage_inter _ _ _
    rw [← himg, splitEquiv3.isometry.euclideanHausdorffMeasure_image]
  exact (Lp.compMeasurePreservingₗᵢ ℝ splitEquiv3 hmp).toContinuousLinearMap.comp (T_tr.comp T_in)

/-- If `u ∈ W^{1,2}(ℝ³)` agrees a.e. with a continuous function `f`, then its Euclidean frontier
trace agrees a.e. on `∂Ω₁` with `f`. -/
theorem euclidFrontierTrace_ae_eq_of_continuous {Ω₁ : Set Euclid3}
    (hΩ₁ : IsBoundedLipschitzDomain Ω₁) {u : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2}
    {f : Euclid3 → ℝ} (hf : Continuous f)
    (hu : (TauCeti.W1p.value u : Euclid3 → ℝ) =ᵐ[volume] f) :
    (euclidFrontierTrace hΩ₁ u : Euclid3 → ℝ) =ᵐ[
      (μHE[2] : Measure Euclid3).restrict (frontier Ω₁)] f := by
  let hex := TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ₁
    (by omega : 0 < 3)
  let hLD := hex.choose_spec.1
  let hbdd := hex.choose_spec.2
  let V : Opens Split3 := ⟨splitEquiv3 '' Ω₁, splitEquiv3.toHomeomorph.isOpen_image.mpr hΩ₁.isOpen⟩
  let g : Split3 ≃ᵃⁱ[ℝ] Euclid3 := splitEquiv3.symm.toAffineIsometryEquiv
  have htop : (⊤ : Opens Split3) = g ⁻¹' (⊤ : Opens Euclid3) := by ext z; simp
  let u_sp : TauCeti.W1p (volume : Measure Split3) V 2 :=
    TauCeti.W1p.restrictL (le_top : V ≤ ⊤) (TauCeti.W1p.compAffineIsometryEquivL g htop u)
  have hu_sp : (TauCeti.W1p.value u_sp : Split3 → ℝ) =ᵐ[volume.restrict (V : Set Split3)]
      fun w ↦ f (splitEquiv3.symm w) := by
    have h1 := TauCeti.W1p.value_restrictL_ae (le_top : V ≤ ⊤)
      (TauCeti.W1p.compAffineIsometryEquivL g htop u)
    have h2 := TauCeti.W1p.value_compAffineIsometryEquivL_ae g htop u
    simp only [Opens.coe_top, Measure.restrict_univ] at h2
    have h3 : (fun w : Split3 ↦ TauCeti.W1p.value u (g w)) =ᵐ[volume]
        fun w : Split3 ↦ f (g w) :=
      splitEquiv3.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp hu
    exact h1.trans (ae_restrict_of_ae (h2.trans h3))
  have htr_sp := TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hLD hbdd
    (hf.comp splitEquiv3.symm.continuous).continuousOn hu_sp
  have hmp : MeasurePreserving splitEquiv3
      ((μHE[2] : Measure Euclid3).restrict (frontier Ω₁))
      ((μHE[Module.finrank ℝ Tan2] : Measure Split3).restrict (frontier (V : Set Split3))) := by
    refine ⟨splitEquiv3.continuous.measurable, ?_⟩
    have hfr : Module.finrank ℝ Tan2 = 2 := finrank_euclideanSpace_fin
    rw [hfr]
    have hF : splitEquiv3 '' frontier Ω₁ = frontier (V : Set Split3) :=
      splitEquiv3.toHomeomorph.image_frontier Ω₁
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply splitEquiv3.continuous.measurable hs,
      Measure.restrict_apply (splitEquiv3.continuous.measurable hs),
      Measure.restrict_apply hs, ← hF]
    have himg : splitEquiv3 '' (splitEquiv3 ⁻¹' s ∩ frontier Ω₁) =
        s ∩ splitEquiv3 '' frontier Ω₁ :=
      image_preimage_inter _ _ _
    rw [← himg, splitEquiv3.isometry.euclideanHausdorffMeasure_image]
  have hcoe := Lp.coeFn_compMeasurePreserving
    (TauCeti.W1p.frontierTrace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hLD hbdd u_sp) hmp
  have hpull : (fun x : Euclid3 ↦
      TauCeti.W1p.frontierTrace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hLD hbdd u_sp
        (splitEquiv3 x)) =ᵐ[(μHE[2] : Measure Euclid3).restrict (frontier Ω₁)] f := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp htr_sp] with x hx
    simpa only [Function.comp_apply, splitEquiv3.symm_apply_apply] using hx
  exact hcoe.trans hpull

/-- On any test function `φ ∈ 𝓓(⊤, ℝ)`, `euclidFrontierTrace` agrees a.e. on `∂Ω₁` with `φ`. -/
theorem euclidFrontierTrace_ofTestFunction_ae {Ω₁ : Set Euclid3}
    (hΩ₁ : IsBoundedLipschitzDomain Ω₁) (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    (euclidFrontierTrace hΩ₁ (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) : Euclid3 → ℝ) =ᵐ[
      (μHE[2] : Measure Euclid3).restrict (frontier Ω₁)] (φ : Euclid3 → ℝ) :=
  euclidFrontierTrace_ae_eq_of_continuous hΩ₁ φ.contDiff.continuous
    (TauCeti.W1p.value_ofTestFunctionₗ_top_ae φ)

end EuclideanFrontierTrace

section GlobalGagliardoTrace

/-- Almost-everywhere congruence of `gagliardoSeminorm`. -/
private lemma gagliardoSeminorm_congr_ae {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (d : ℕ) (s p : ℝ) (S : Set E) (μ : Measure E)
    {u v : E → ℝ} (huv : u =ᵐ[μ.restrict S] v) :
    gagliardoSeminorm d s p S μ u = gagliardoSeminorm d s p S μ v := by
  let ν := (μ.restrict S).prod (μ.restrict S)
  have h1 : (fun z : E × E ↦ u z.1) =ᵐ[ν] fun z ↦ v z.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp huv
  have h2 : (fun z : E × E ↦ u z.2) =ᵐ[ν] fun z ↦ v z.2 :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp huv
  have hdq : gagliardoDiffQuotient d s p u =ᵐ[ν] gagliardoDiffQuotient d s p v := by
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [gagliardoDiffQuotient_apply, hz1, hz2]
  rw [gagliardoSeminorm_apply, gagliardoSeminorm_apply]
  exact eLpNorm'_congr_ae hdq

/-- Finite-sum Minkowski inequality for `gagliardoSeminorm` at `p = 2`. -/
private lemma gagliardoSeminorm_two_sum_le {ι : Type*} (s : Finset ι) (d : ℕ) (r : ℝ)
    (S : Set Euclid3) (μ : Measure Euclid3)
    (f : ι → Euclid3 → ℝ) (hf : ∀ i ∈ s, AEMeasurable (f i) (μ.restrict S)) :
    gagliardoSeminorm d r 2 S μ (fun x ↦ ∑ i ∈ s, f i x) ≤
      ∑ i ∈ s, gagliardoSeminorm d r 2 S μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : (fun _ : Euclid3 ↦ (0 : ℝ)) = 0 := rfl
    rw [hz, gagliardoSeminorm_zero d r zero_lt_two]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : AEMeasurable (f a) (μ.restrict S) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AEMeasurable (f i) (μ.restrict S) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_m : AEMeasurable (fun x ↦ ∑ i ∈ s, f i x) (μ.restrict S) :=
      Finset.aemeasurable_fun_sum s hfs
    have hstep := gagliardoSeminorm_two_add_le d r S μ hfa hsum_m
    exact hstep.trans (add_le_add le_rfl (ih hfs))

/-- Relating `gagliardoSeminorm 2 (1/2) 2` to the double `lintegral` of
`(u x - u y)^2 / ‖x - y‖^3`. -/
private lemma gagliardoSeminorm_half_two_eq_lintegral (Ω₁ : Set Euclid3)
    (hfin : (μHE[2] : Measure Euclid3) (frontier Ω₁) < ⊤)
    (u : Euclid3 → ℝ) (hu : Measurable u) :
    gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω₁) u =
      ((volume (ball (0 : Tan2) 1) / 2 ^ 2)⁻¹ * (volume (ball (0 : Tan2) 1) / 2 ^ 2)⁻¹ *
        ∫⁻ x in frontier Ω₁, ∫⁻ y in frontier Ω₁,
          ENNReal.ofReal ((u x - u y) ^ 2 / ‖x - y‖ ^ 3)
          ∂(μHE[2] : Measure Euclid3) ∂(μHE[2] : Measure Euclid3)) ^ (1 / 2 : ℝ) := by
  let c : ℝ≥0∞ := (volume (ball (0 : Tan2) 1) / 2 ^ 2)⁻¹
  let σ : Measure Euclid3 := (μHE[2] : Measure Euclid3).restrict (frontier Ω₁)
  have hσ_fin : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hc_top : c ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ENNReal.div_ne_zero.mpr ⟨(measure_ball_pos volume (0 : Tan2) one_pos).ne', by norm_num⟩)
  have hσH : frontierSurfaceMeasure Ω₁ = c • σ := frontierSurfaceMeasure_eq_smul_euclidean Ω₁
  have hσH_fin : IsFiniteMeasure (frontierSurfaceMeasure Ω₁) := by
    rw [hσH]
    exact ⟨by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top hc_top.lt_top hfin⟩
  rw [gagliardoSeminorm_apply, Measure.restrict_univ, eLpNorm'_eq_lintegral_eNorm]
  congr 1
  have hpt : ∀ z : Euclid3 × Euclid3,
      ‖gagliardoDiffQuotient 2 (1 / 2) 2 u z‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal ((u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ 3) := fun z ↦ by
    rw [gagliardoDiffQuotient_apply, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs, div_pow]
    congr 2
    have hexp : (((2 : ℕ) : ℝ) + 1 / 2 * 2) / 2 = 3 / 2 := by norm_num
    rw [hexp]
    by_cases h0 : ‖z.1 - z.2‖ = 0
    · rw [h0, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), zero_pow two_ne_zero,
        zero_pow (by norm_num)]
    · have hpos : 0 < ‖z.1 - z.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
      norm_num
  simp_rw [hpt]
  have hm : Measurable (fun z : Euclid3 × Euclid3 ↦
      ENNReal.ofReal ((u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ 3)) :=
    ((((hu.comp measurable_fst).sub (hu.comp measurable_snd)).pow_const 2).div
      ((measurable_fst.sub measurable_snd).norm.pow_const 3)).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable, hσH]
  simp_rw [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ hc_top, mul_assoc]

/-- The $W^{1,2}(\mathbb{R}^3)$ squared norm of a test function equals
$\int (\varphi^2 + \|D\varphi\|^2)$. -/
private lemma lintegral_sq_add_fderiv_ofTestFunction (φ : 𝓓((⊤ : Opens Euclid3), ℝ)) :
    (∫⁻ x : Euclid3, ENNReal.ofReal ((φ x) ^ 2 + ‖fderiv ℝ (φ : Euclid3 → ℝ) x‖ ^ 2)) =
      ENNReal.ofReal (‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖ ^ 2) := by
  have hφ2_int : Integrable (fun x : Euclid3 ↦ (φ x) ^ 2) volume :=
    (φ.contDiff.continuous.pow 2).integrable_of_hasCompactSupport (μ := volume)
      (φ.hasCompactSupport.comp_left (zero_pow two_ne_zero))
  have hdφ2_int : Integrable (fun x : Euclid3 ↦ ‖fderiv ℝ (φ : Euclid3 → ℝ) x‖ ^ 2) volume :=
    ((φ.contDiff.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
      (μ := volume) (((φ.hasCompactSupport.fderiv ℝ).comp_left norm_zero).comp_left
        (zero_pow two_ne_zero))
  have hsum_int :
      Integrable (fun x : Euclid3 ↦ (φ x) ^ 2 + ‖fderiv ℝ (φ : Euclid3 → ℝ) x‖ ^ 2) volume :=
    hφ2_int.add hdφ2_int
  have hval := TauCeti.W1p.norm_value_ofTestFunctionₗ_top_sq (mu := (volume : Measure Euclid3)) φ
  have hgrad :=
    TauCeti.W1p.norm_gradient_ofTestFunctionₗ_top_sq (mu := (volume : Measure Euclid3)) φ
  have hsq := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
    (TauCeti.W1p.ofTestFunctionₗ (volume : Measure Euclid3) ⊤ 2 φ)
  have hnorm_sq : ∫ x : Euclid3, ((φ x) ^ 2 + ‖fderiv ℝ (φ : Euclid3 → ℝ) x‖ ^ 2) =
      ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖ ^ 2 := by
    rw [integral_add hφ2_int hdφ2_int, ← hval, ← hgrad, ← hsq]
  rw [← ofReal_integral_eq_lintegral_ofReal hsum_int
    (Eventually.of_forall fun _ ↦ by positivity), hnorm_sq]

private lemma ofReal_sq_rpow_half {a : ℝ} (ha : 0 ≤ a) :
    (ENNReal.ofReal (a ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal a := by
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg a) (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul ha]
  norm_num

private lemma ennreal_rpow_half_eq_ofReal_sqrt {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    c ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt c.toReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal hc]
  rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), ← Real.sqrt_eq_rpow]

/-- Per-chart Gagliardo seminorm bound for a smooth cutoff `η` supported in `ball C.center (r₀/2)`
multiplying any test function `φ`. -/
private lemma exists_gagliardoSeminorm_cutoff_testFunction_le {Ω₁ : Set Euclid3} {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 ≤ M) (hfin : (μHE[2] : Measure Euclid3) (frontier Ω₁) < ⊤)
    (C : BoundaryGraphChart 3) (hcd2 : ContDiff ℝ 2 C.profile)
    (hlip : ∀ a b : Tan2, |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M Ω₁)
    (η : Euclid3 → ℝ) (hη_cd : ContDiff ℝ ∞ η) (hη_cpt : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ ball C.center (r₀ / 2)) :
    ∃ C_η : ℝ, 0 ≤ C_η ∧
      ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ),
        gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω₁)
            (fun x ↦ η x * φ x) ≤
          ENNReal.ofReal (C_η * ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖) := by
  let cH : ℝ≥0∞ := (volume (ball (0 : Tan2) 1) / 2 ^ 2)⁻¹
  have hcH_top : cH ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ENNReal.div_ne_zero.mpr ⟨(measure_ball_pos volume (0 : Tan2) one_pos).ne', by norm_num⟩)
  obtain ⟨K_z, hKz0, hKz⟩ := lintegral_chart_gagliardo_le hr₀ hM hfin C hcd2 hlip hmatch
  obtain ⟨M_η, hM_η⟩ := hη_cpt.exists_bound_of_continuous hη_cd.continuous
  obtain ⟨M_dη, hM_dη⟩ := ((hη_cpt.fderiv ℝ).comp_left norm_zero).exists_bound_of_continuous
    (hη_cd.continuous_fderiv (by simp)).norm
  let B_z : ℝ := max M_η 0 + max M_dη 0 + 1
  have hB_pos : 0 ≤ B_z := by positivity
  let C_z : ℝ := Real.sqrt (cH.toReal ^ 2 * K_z * (3 * B_z ^ 2))
  refine ⟨C_z, Real.sqrt_nonneg _, fun φ ↦ ?_⟩
  let v : Euclid3 → ℝ := fun x ↦ η x * φ x
  have hv_cd : ContDiff ℝ 1 v := (hη_cd.of_le (by simp)).mul (φ.contDiff.of_le (by simp))
  have hv_cpt : HasCompactSupport v := hη_cpt.mul_right
  have hv_supp : tsupport v ⊆ ball C.center (r₀ / 2) :=
    (tsupport_mul_subset_left (f := η) (g := φ)).trans hη_supp
  have hpt_bulk : ∀ x : Euclid3,
      v x ^ 2 + ‖fderiv ℝ v x‖ ^ 2 ≤
        (3 * B_z ^ 2) * (φ x ^ 2 + ‖fderiv ℝ (φ : Euclid3 → ℝ) x‖ ^ 2) := fun x ↦ by
    have hηx : |η x| ≤ B_z := by
      have := hM_η x; rw [Real.norm_eq_abs] at this
      linarith [le_max_left M_η 0, le_max_right M_dη 0]
    have hdηx : ‖fderiv ℝ η x‖ ≤ B_z := by
      have := hM_dη x
      simp only [Function.comp_apply, Real.norm_of_nonneg (norm_nonneg _)] at this
      linarith [le_max_right M_η 0, le_max_left M_dη 0]
    have hfd_v : fderiv ℝ v x =
        η x • fderiv ℝ (φ : Euclid3 → ℝ) x + (φ x) • fderiv ℝ η x :=
      ((hη_cd.differentiable (by simp) x).hasFDerivAt.fun_mul
        ((φ.contDiff.differentiable (by simp) x).hasFDerivAt)).fderiv
    have hnorm_fd : ‖fderiv ℝ v x‖ ≤
        B_z * ‖fderiv ℝ (φ : Euclid3 → ℝ) x‖ + B_z * |φ x| := by
      rw [hfd_v]
      calc ‖η x • fderiv ℝ (φ : Euclid3 → ℝ) x + (φ x) • fderiv ℝ η x‖
        _ ≤ ‖η x • fderiv ℝ (φ : Euclid3 → ℝ) x‖ + ‖(φ x) • fderiv ℝ η x‖ := norm_add_le _ _
        _ = |η x| * ‖fderiv ℝ (φ : Euclid3 → ℝ) x‖ + |φ x| * ‖fderiv ℝ η x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ B_z * ‖fderiv ℝ (φ : Euclid3 → ℝ) x‖ + |φ x| * B_z :=
            add_le_add (mul_le_mul_of_nonneg_right hηx (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hdηx (abs_nonneg _))
        _ = B_z * ‖fderiv ℝ (φ : Euclid3 → ℝ) x‖ + B_z * |φ x| := by ring
    have hsq_fd : ‖fderiv ℝ v x‖ ^ 2 ≤
        2 * B_z ^ 2 * ‖fderiv ℝ (φ : Euclid3 → ℝ) x‖ ^ 2 + 2 * B_z ^ 2 * φ x ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_fd 2
      nlinarith [sq_nonneg (B_z * ‖fderiv ℝ (φ : Euclid3 → ℝ) x‖ - B_z * |φ x|), sq_abs (φ x)]
    have hsq_v : v x ^ 2 ≤ B_z ^ 2 * φ x ^ 2 := by
      change (η x * φ x) ^ 2 ≤ B_z ^ 2 * φ x ^ 2
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hηx 2) (sq_nonneg _)
    nlinarith [sq_nonneg (B_z * ‖fderiv ℝ (φ : Euclid3 → ℝ) x‖)]
  have hE_tot : (∫⁻ x : Euclid3, ENNReal.ofReal (v x ^ 2 + ‖fderiv ℝ v x‖ ^ 2)) ≤
      ENNReal.ofReal (3 * B_z ^ 2 * ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖ ^ 2) := by
    calc ∫⁻ x : Euclid3, ENNReal.ofReal (v x ^ 2 + ‖fderiv ℝ v x‖ ^ 2)
      _ ≤ ∫⁻ x : Euclid3,
            ENNReal.ofReal ((3 * B_z ^ 2) * (φ x ^ 2 + ‖fderiv ℝ (φ : Euclid3 → ℝ) x‖ ^ 2)) :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hpt_bulk x)
      _ = ENNReal.ofReal (3 * B_z ^ 2) *
            ∫⁻ x : Euclid3, ENNReal.ofReal (φ x ^ 2 + ‖fderiv ℝ (φ : Euclid3 → ℝ) x‖ ^ 2) := by
          simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 * B_z ^ 2)]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (3 * B_z ^ 2 * ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖ ^ 2) := by
          rw [lintegral_sq_add_fderiv_ofTestFunction φ, ← ENNReal.ofReal_mul (by positivity)]
  have hsq_bound : cH * cH *
      (∫⁻ x in frontier Ω₁, ∫⁻ y in frontier Ω₁,
          ENNReal.ofReal ((v x - v y) ^ 2 / ‖x - y‖ ^ 3)
          ∂(μHE[2] : Measure Euclid3) ∂(μHE[2] : Measure Euclid3)) ≤
      ENNReal.ofReal ((C_z * ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖) ^ 2) := by
    have hcH_eq : cH * cH = ENNReal.ofReal (cH.toReal ^ 2) := by
      rw [sq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hcH_top]
    calc cH * cH * _
      _ ≤ cH * cH *
            (ENNReal.ofReal K_z *
              ∫⁻ x : Euclid3, ENNReal.ofReal (v x ^ 2 + ‖fderiv ℝ v x‖ ^ 2)) := by
          gcongr
          exact hKz v hv_cd hv_cpt hv_supp
      _ ≤ ENNReal.ofReal (cH.toReal ^ 2) *
            (ENNReal.ofReal K_z *
              ENNReal.ofReal
                (3 * B_z ^ 2 * ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖ ^ 2)) := by
          rw [hcH_eq]
          gcongr
      _ = ENNReal.ofReal ((C_z * ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖) ^ 2) := by
          rw [← ENNReal.ofReal_mul hKz0, ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow,
            Real.sq_sqrt (by positivity)]
          congr 1; ring
  rw [gagliardoSeminorm_half_two_eq_lintegral Ω₁ hfin v hv_cd.continuous.measurable]
  calc _ ≤ (ENNReal.ofReal
            ((C_z * ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖) ^ 2)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq_bound (by norm_num)
    _ = ENNReal.ofReal (C_z * ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖) :=
        ofReal_sq_rpow_half (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- **Global Gagliardo $H^{1/2}$ trace inequality on test functions** for a bounded $C^2$ domain. -/
private lemma exists_gagliardoSeminorm_testFunction_le {Ω₁ : Set Euclid3} {r₀ M : ℝ}
    (hbdd : Bornology.IsBounded Ω₁) (hC2 : HasCkHolderBoundary 2 0 r₀ M Ω₁) :
    ∃ C_g : ℝ, 0 ≤ C_g ∧
      ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ),
        gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω₁) (φ : Euclid3 → ℝ) ≤
          ENNReal.ofReal (C_g * ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖) := by
  have hLip : HasLipschitzBoundary r₀ M Ω₁ := hC2.hasLipschitzBoundary
  have hBLD : IsBoundedLipschitzDomain Ω₁ := isBoundedLipschitzDomain_iff.mpr ⟨hbdd, r₀, M, hLip⟩
  have hfin : (μHE[2] : Measure Euclid3) (frontier Ω₁) < ⊤ := by
    have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hBLD
    rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω₁ isClosed_frontier.measurableSet,
      inter_self] at hlt
  rcases hasCkHolderBoundary_iff.mp hC2 with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  have hF_cpt : IsCompact (frontier Ω₁) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t_set, ht_sub_set, ht_fin, ht_cov⟩ := hF_cpt.elim_finite_subcover_image
    (fun (z : Euclid3) (_ : z ∈ frontier Ω₁) ↦ isOpen_ball (x := z) (ε := r₀ / 2))
    (fun z hz ↦ mem_biUnion hz (mem_ball_self (by linarith)))
  let t : Finset Euclid3 := ht_fin.toFinset
  have ht_sub : ∀ z ∈ t, z ∈ frontier Ω₁ := fun z hz ↦ ht_sub_set (ht_fin.mem_toFinset.mp hz)
  have ht_cov' : frontier Ω₁ ⊆ ⋃ z : t, ball (z : Euclid3) (r₀ / 2) := fun x hx ↦ by
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov hx)
    exact mem_iUnion.mpr ⟨⟨z, ht_fin.mem_toFinset.mpr hzt⟩, hxz⟩
  let U : t → Set Euclid3 := fun z ↦ ball (z : Euclid3) (r₀ / 2)
  have hU_open : ∀ z : t, IsOpen (U z) := fun _ ↦ isOpen_ball
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Euclid3)
    isClosed_frontier U hU_open ht_cov'
  have hρ_cd : ∀ z : t, ContDiff ℝ ∞ (ρ z) := fun z ↦ (ρ z).contMDiff.contDiff
  have hρ_supp : ∀ z : t, tsupport (ρ z) ⊆ ball (z : Euclid3) (r₀ / 2) := fun z ↦ hρ z
  have hρ_cpt : ∀ z : t, HasCompactSupport (ρ z) := fun z ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (z : Euclid3) (r₀ / 2))
      ((subset_tsupport _).trans ((hρ_supp z).trans ball_subset_closedBall))
  let cH : ℝ≥0∞ := (volume (ball (0 : Tan2) 1) / 2 ^ 2)⁻¹
  have hcH_top : cH ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ENNReal.div_ne_zero.mpr ⟨(measure_ball_pos volume (0 : Tan2) one_pos).ne', by norm_num⟩)
  have hσH_fin : IsFiniteMeasure (frontierSurfaceMeasure Ω₁) := by
    rw [frontierSurfaceMeasure_eq_smul_euclidean]
    exact ⟨by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top hcH_top.lt_top hfin⟩
  have hchart_bound : ∀ z : t, ∃ C_z : ℝ, 0 ≤ C_z ∧
      ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ),
        gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω₁)
            (fun x ↦ ρ z x * φ x) ≤
          ENNReal.ofReal (C_z * ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖) := fun z ↦ by
    obtain ⟨C, hcent, _, hcd2, hbd, _, hmatch⟩ := hcharts z.1 (ht_sub z.1 z.2)
    have hlip_C : ∀ a b : Tan2, |C.profile a - C.profile b| ≤ M * ‖a - b‖ := fun a b ↦ by
      have hd : ∀ x : Tan2, DifferentiableAt ℝ C.profile x :=
        (hcd2.of_le (by decide)).differentiable one_ne_zero
      have hfd_le : ∀ x : Tan2, ‖fderiv ℝ C.profile x‖ ≤ M := fun x ↦ by
        rw [← norm_iteratedFDeriv_one]; exact hbd 1 (by omega) x
      simpa only [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hd x) (fun x _ ↦ hfd_le x)
          (mem_univ b) (mem_univ a)
    exact exists_gagliardoSeminorm_cutoff_testFunction_le hr₀ hM.le hfin C hcd2 hlip_C hmatch
      (ρ z) (hρ_cd z) (hρ_cpt z) (hcent.symm ▸ hρ_supp z)
  let C_fn : t → ℝ := fun z ↦ (hchart_bound z).choose
  have hC_fn0 : ∀ z : t, 0 ≤ C_fn z := fun z ↦ (hchart_bound z).choose_spec.1
  have hC_fn : ∀ z : t, ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ),
      gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω₁) (fun x ↦ ρ z x * φ x) ≤
        ENNReal.ofReal (C_fn z * ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖) :=
    fun z ↦ (hchart_bound z).choose_spec.2
  refine ⟨∑ z : t, C_fn z, Finset.sum_nonneg fun z _ ↦ hC_fn0 z, fun φ ↦ ?_⟩
  have hae_sum : (φ : Euclid3 → ℝ) =ᵐ[(frontierSurfaceMeasure Ω₁).restrict univ]
      fun x ↦ ∑ z : t, ρ z x * φ x := by
    rw [Measure.restrict_univ, frontierSurfaceMeasure_eq_smul_euclidean]
    refine Measure.ae_smul_measure ?_ _
    refine (ae_restrict_iff' isClosed_frontier.measurableSet).mpr
      (Eventually.of_forall fun x hx ↦ ?_)
    have hsum1 : ∑ z : t, ρ z x = 1 := by
      simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
    dsimp only
    rw [← Finset.sum_mul, hsum1, one_mul]
  rw [gagliardoSeminorm_congr_ae 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω₁) hae_sum]
  calc gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω₁)
        (fun x ↦ ∑ z : t, ρ z x * φ x)
    _ ≤ ∑ z : t, gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω₁)
          (fun x ↦ ρ z x * φ x) :=
        gagliardoSeminorm_two_sum_le Finset.univ 2 (1 / 2) univ (frontierSurfaceMeasure Ω₁)
          (fun z x ↦ ρ z x * φ x) fun z _ ↦
            ((hρ_cd z).continuous.mul φ.contDiff.continuous).measurable.aemeasurable
    _ ≤ ∑ z : t, ENNReal.ofReal (C_fn z * ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖) :=
        Finset.sum_le_sum fun z _ ↦ hC_fn z φ
    _ = ENNReal.ofReal
          ((∑ z : t, C_fn z) * ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖) := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun z _ ↦
          mul_nonneg (hC_fn0 z) (norm_nonneg _)]

/-- Extension of the test-function Gagliardo seminorm bound to all `u ∈ W^{1,2}(ℝ³)` via density
and Fatou's lemma. -/
private lemma gagliardoSeminorm_euclidFrontierTrace_le {Ω₁ : Set Euclid3}
    (hBLD : IsBoundedLipschitzDomain Ω₁) {C_g : ℝ} (hCg0 : 0 ≤ C_g)
    (hCg : ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ),
      gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω₁) (φ : Euclid3 → ℝ) ≤
        ENNReal.ofReal (C_g * ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ‖))
    (u : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) :
    gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω₁)
        (euclidFrontierTrace hBLD u : Euclid3 → ℝ) ≤ ENNReal.ofReal (C_g * ‖u‖) := by
  let T := euclidFrontierTrace hBLD
  let σ : Measure Euclid3 := (μHE[2] : Measure Euclid3).restrict (frontier Ω₁)
  let cH : ℝ≥0∞ := (volume (ball (0 : Tan2) 1) / 2 ^ 2)⁻¹
  have hcH_top : cH ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ENNReal.div_ne_zero.mpr ⟨(measure_ball_pos volume (0 : Tan2) one_pos).ne', by norm_num⟩)
  have hfin : (μHE[2] : Measure Euclid3) (frontier Ω₁) < ⊤ := by
    have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hBLD
    rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω₁ isClosed_frontier.measurableSet,
      inter_self] at hlt
  have hσH : frontierSurfaceMeasure Ω₁ = cH • σ := frontierSurfaceMeasure_eq_smul_euclidean Ω₁
  have hσ_fin : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hσH_fin : IsFiniteMeasure (frontierSurfaceMeasure Ω₁) := by
    rw [hσH]
    exact ⟨by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top hcH_top.lt_top hfin⟩
  have hdense : u ∈ closure (Set.range (TauCeti.W1p.ofTestFunctionₗ (volume : Measure Euclid3)
      ⊤ 2)) :=
    TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure Euclid3))
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) u
  obtain ⟨vseq, hvseq_mem, hvseq_lim⟩ := mem_closure_iff_seq_limit.mp hdense
  choose φ hφ using hvseq_mem
  have hT_lim : Tendsto (fun n ↦ T (vseq n)) atTop (𝓝 (T u)) :=
    (T.continuous.tendsto u).comp hvseq_lim
  have hmeas_lim : TendstoInMeasure σ (fun n ↦ (T (vseq n) : Euclid3 → ℝ)) atTop
      (T u : Euclid3 → ℝ) :=
    tendstoInMeasure_of_tendsto_Lp hT_lim
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_lim.exists_seq_tendsto_ae
  have hφ_ae_all : ∀ᵐ x ∂σ, ∀ k : ℕ, (T (vseq (ns k)) : Euclid3 → ℝ) x = φ (ns k) x := by
    rw [ae_all_iff]
    intro k
    rw [← hφ (ns k)]
    exact euclidFrontierTrace_ofTestFunction_ae hBLD (φ (ns k))
  have hφ_tendsto_σ : ∀ᵐ x ∂σ,
      Tendsto (fun k ↦ (φ (ns k) : Euclid3 → ℝ) x) atTop (𝓝 ((T u : Euclid3 → ℝ) x)) := by
    filter_upwards [hns_ae, hφ_ae_all] with x hx_lim hx_eq
    exact hx_lim.congr hx_eq
  have hφ_tendsto_H : ∀ᵐ x ∂frontierSurfaceMeasure Ω₁,
      Tendsto (fun k ↦ (φ (ns k) : Euclid3 → ℝ) x) atTop (𝓝 ((T u : Euclid3 → ℝ) x)) := by
    rw [hσH]; exact Measure.ae_smul_measure hφ_tendsto_σ cH
  let ν := (frontierSurfaceMeasure Ω₁).prod (frontierSurfaceMeasure Ω₁)
  have hfst : ∀ᵐ z ∂ν,
      Tendsto (fun k ↦ (φ (ns k) : Euclid3 → ℝ) z.1) atTop (𝓝 ((T u : Euclid3 → ℝ) z.1)) :=
    Measure.quasiMeasurePreserving_fst.ae hφ_tendsto_H
  have hsnd : ∀ᵐ z ∂ν,
      Tendsto (fun k ↦ (φ (ns k) : Euclid3 → ℝ) z.2) atTop (𝓝 ((T u : Euclid3 → ℝ) z.2)) :=
    Measure.quasiMeasurePreserving_snd.ae hφ_tendsto_H
  let F_k : ℕ → Euclid3 × Euclid3 → ℝ≥0∞ :=
    fun k z ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 (φ (ns k) : Euclid3 → ℝ) z‖ₑ ^ (2 : ℝ)
  let F_u : Euclid3 × Euclid3 → ℝ≥0∞ :=
    fun z ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 (T u : Euclid3 → ℝ) z‖ₑ ^ (2 : ℝ)
  have hFk_meas : ∀ k : ℕ, Measurable (F_k k) := fun k ↦ by
    have hm_dq : Measurable (gagliardoDiffQuotient 2 (1 / 2) 2 (φ (ns k) : Euclid3 → ℝ)) := by
      rw [gagliardoDiffQuotient_def]
      exact (((φ (ns k)).contDiff.continuous.measurable.comp measurable_fst).sub
        ((φ (ns k)).contDiff.continuous.measurable.comp measurable_snd)).div
        ((measurable_fst.sub measurable_snd).norm.pow_const _)
    exact hm_dq.eNorm.pow_const 2
  have hF_ae : F_u =ᵐ[ν] fun z ↦ liminf (fun k ↦ F_k k z) atTop := by
    filter_upwards [hfst, hsnd] with z hz1 hz2
    have hsub : Tendsto (fun k ↦ (φ (ns k) : Euclid3 → ℝ) z.1 - (φ (ns k) : Euclid3 → ℝ) z.2)
        atTop (𝓝 ((T u : Euclid3 → ℝ) z.1 - (T u : Euclid3 → ℝ) z.2)) := hz1.sub hz2
    have hdiv : Tendsto (fun k ↦ gagliardoDiffQuotient 2 (1 / 2) 2 (φ (ns k) : Euclid3 → ℝ) z)
        atTop (𝓝 (gagliardoDiffQuotient 2 (1 / 2) 2 (T u : Euclid3 → ℝ) z)) := by
      simp only [gagliardoDiffQuotient_def]
      exact hsub.div_const _
    have hten : Tendsto (fun k ↦ F_k k z) atTop (𝓝 (F_u z)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp
        ((continuous_eNorm.tendsto _).comp hdiv)
    exact hten.liminf_eq.symm
  have hfatou : (∫⁻ z, F_u z ∂ν) ≤ liminf (fun k ↦ ∫⁻ z, F_k k z ∂ν) atTop := by
    rw [lintegral_congr_ae hF_ae]
    exact lintegral_liminf_le hFk_meas
  have hFk_le : ∀ k : ℕ,
      (∫⁻ z, F_k k z ∂ν) ≤ ENNReal.ofReal ((C_g * ‖vseq (ns k)‖) ^ 2) := fun k ↦ by
    have h1 := hCg (φ (ns k))
    rw [hφ (ns k), gagliardoSeminorm_apply, Measure.restrict_univ,
      eLpNorm'_eq_lintegral_eNorm] at h1
    have hpow := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hCg0 (norm_nonneg _)) (by norm_num),
      Real.rpow_two] at hpow
    exact hpow
  have hlim_rhs : Tendsto (fun k ↦ ENNReal.ofReal ((C_g * ‖vseq (ns k)‖) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal ((C_g * ‖u‖) ^ 2))) := by
    have hnorm_lim : Tendsto (fun k ↦ ‖vseq (ns k)‖) atTop (𝓝 ‖u‖) :=
      (continuous_norm.tendsto u).comp (hvseq_lim.comp hns_mono.tendsto_atTop)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul hnorm_lim).pow 2)
  have hsq_le : (∫⁻ z, F_u z ∂ν) ≤ ENNReal.ofReal ((C_g * ‖u‖) ^ 2) := by
    calc ∫⁻ z, F_u z ∂ν
      _ ≤ liminf (fun k ↦ ∫⁻ z, F_k k z ∂ν) atTop := hfatou
      _ ≤ liminf (fun k ↦ ENNReal.ofReal ((C_g * ‖vseq (ns k)‖) ^ 2)) atTop :=
          liminf_le_liminf (Eventually.of_forall hFk_le)
      _ = ENNReal.ofReal ((C_g * ‖u‖) ^ 2) := hlim_rhs.liminf_eq
  rw [gagliardoSeminorm_apply, Measure.restrict_univ, eLpNorm'_eq_lintegral_eNorm]
  calc (∫⁻ z, F_u z ∂ν) ^ (1 / 2 : ℝ)
    _ ≤ (ENNReal.ofReal ((C_g * ‖u‖) ^ 2)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq_le (by norm_num)
    _ = ENNReal.ofReal (C_g * ‖u‖) :=
        ofReal_sq_rpow_half (mul_nonneg hCg0 (norm_nonneg _))

private lemma eLpNorm_smul_two_eq {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (σ : Measure Euclid3) (f : Euclid3 → ℝ) :
    eLpNorm f (ENNReal.ofReal 2) (c • σ) =
      ENNReal.ofReal (Real.sqrt c.toReal) * eLpNorm f 2 σ := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [h2, eLpNorm_smul_measure_of_ne_zero hc0]
  have hexp : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by
    rw [one_div, ENNReal.toReal_inv]; norm_num
  rw [hexp, smul_eq_mul, ennreal_rpow_half_eq_ofReal_sqrt hc]

/-- **Global Gagliardo $H^1(\mathbb{R}^3) \to H^{1/2}(\partial\Omega_1)$ boundary trace theorem**:
on every bounded $C^{2,0}$ domain $\Omega_1 \subset \mathbb{R}^3$, `euclidFrontierTrace` maps
every `u ∈ W^{1,2}(ℝ³)` into `MemBoundarySlobodeckij (1/2) 2 Ω₁` with a uniform linear norm
estimate. -/
theorem exists_boundarySlobodeckijNorm_euclidFrontierTrace_le
    {Ω₁ : Set Euclid3} {r₀ M : ℝ}
    (hbdd : Bornology.IsBounded Ω₁) (hC2 : HasCkHolderBoundary 2 0 r₀ M Ω₁) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2,
        MemBoundarySlobodeckij (1 / 2) 2 Ω₁
          (euclidFrontierTrace
            (isBoundedLipschitzDomain_iff.mpr ⟨hbdd, r₀, M, hC2.hasLipschitzBoundary⟩) u) ∧
        boundarySlobodeckijNorm (1 / 2) 2 Ω₁
          (euclidFrontierTrace
            (isBoundedLipschitzDomain_iff.mpr ⟨hbdd, r₀, M, hC2.hasLipschitzBoundary⟩) u) ≤
          C * ‖u‖ := by
  have hBLD : IsBoundedLipschitzDomain Ω₁ :=
    isBoundedLipschitzDomain_iff.mpr ⟨hbdd, r₀, M, hC2.hasLipschitzBoundary⟩
  let σ : Measure Euclid3 := (μHE[2] : Measure Euclid3).restrict (frontier Ω₁)
  let cH : ℝ≥0∞ := (volume (ball (0 : Tan2) 1) / 2 ^ 2)⁻¹
  have hcH_pos : cH ≠ 0 := ENNReal.inv_ne_zero.mpr
    (ENNReal.div_ne_top measure_ball_lt_top.ne (by norm_num))
  have hcH_top : cH ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (ENNReal.div_ne_zero.mpr ⟨(measure_ball_pos volume (0 : Tan2) one_pos).ne', by norm_num⟩)
  have hσH : frontierSurfaceMeasure Ω₁ = cH • σ := frontierSurfaceMeasure_eq_smul_euclidean Ω₁
  obtain ⟨C_g, hCg0, hCg⟩ := exists_gagliardoSeminorm_testFunction_le hbdd hC2
  let C_L2 : ℝ := Real.sqrt cH.toReal * ‖euclidFrontierTrace hBLD‖
  have hC_L2_nonneg : 0 ≤ C_L2 := by positivity
  refine ⟨C_L2 + C_g, by positivity, fun u ↦ ?_⟩
  have hL2_eq : eLpNorm (euclidFrontierTrace hBLD u : Euclid3 → ℝ) (ENNReal.ofReal 2)
        (frontierSurfaceMeasure Ω₁) =
      ENNReal.ofReal (Real.sqrt cH.toReal) *
        eLpNorm (euclidFrontierTrace hBLD u : Euclid3 → ℝ) 2 σ := by
    rw [hσH]
    exact eLpNorm_smul_two_eq hcH_pos hcH_top σ _
  have hmemLp : MemLp (euclidFrontierTrace hBLD u : Euclid3 → ℝ) (ENNReal.ofReal 2)
      ((frontierSurfaceMeasure Ω₁).restrict univ) := by
    rw [Measure.restrict_univ, memLp_iff, hL2_eq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top (euclidFrontierTrace hBLD u))
  have hL2_le : (eLpNorm (euclidFrontierTrace hBLD u : Euclid3 → ℝ) (ENNReal.ofReal 2)
      (frontierSurfaceMeasure Ω₁)).toReal ≤ C_L2 * ‖u‖ := by
    have hTu : (eLpNorm (euclidFrontierTrace hBLD u : Euclid3 → ℝ) 2 σ).toReal =
        ‖euclidFrontierTrace hBLD u‖ := (Lp.norm_def (euclidFrontierTrace hBLD u)).symm
    rw [hL2_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), hTu]
    calc Real.sqrt cH.toReal * ‖euclidFrontierTrace hBLD u‖
      _ ≤ Real.sqrt cH.toReal * (‖euclidFrontierTrace hBLD‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((euclidFrontierTrace hBLD).le_opNorm u) (Real.sqrt_nonneg _)
      _ = C_L2 * ‖u‖ := by ring
  have hgag_le : gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω₁)
      (euclidFrontierTrace hBLD u : Euclid3 → ℝ) ≤ ENNReal.ofReal (C_g * ‖u‖) :=
    gagliardoSeminorm_euclidFrontierTrace_le hBLD hCg0 hCg u
  refine ⟨memBoundarySlobodeckij_iff.mpr (memSlobodeckij_iff.mpr
    ⟨hmemLp, hgag_le.trans_lt ENNReal.ofReal_lt_top⟩), ?_⟩
  rw [boundarySlobodeckijNorm_apply]
  have hgag_real : (gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω₁)
      (euclidFrontierTrace hBLD u : Euclid3 → ℝ)).toReal ≤ C_g * ‖u‖ := by
    calc _ ≤ (ENNReal.ofReal (C_g * ‖u‖)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hgag_le
      _ = C_g * ‖u‖ := ENNReal.toReal_ofReal (mul_nonneg hCg0 (norm_nonneg _))
  have hsq_sum :
      (eLpNorm (euclidFrontierTrace hBLD u : Euclid3 → ℝ) (ENNReal.ofReal 2)
        (frontierSurfaceMeasure Ω₁)).toReal ^ 2 +
      (gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω₁)
        (euclidFrontierTrace hBLD u : Euclid3 → ℝ)).toReal ^ 2 ≤ ((C_L2 + C_g) * ‖u‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hL2_le 2
    have h2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hgag_real 2
    nlinarith [mul_nonneg hC_L2_nonneg hCg0, sq_nonneg ‖u‖]
  calc Real.sqrt _ ≤ Real.sqrt (((C_L2 + C_g) * ‖u‖) ^ 2) := Real.sqrt_le_sqrt hsq_sum
    _ = (C_L2 + C_g) * ‖u‖ := Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg _))

end GlobalGagliardoTrace

end MeasureTheory

end
