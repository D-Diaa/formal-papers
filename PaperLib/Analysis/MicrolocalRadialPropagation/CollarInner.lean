module

public import PaperLib.Analysis.MicrolocalRadialPropagation.CollarChart

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Exact $\mathrm{b}$-Inner Product Localization and Duality Identities

Establishes the exact chart-by-chart integral formulas relating the $\mathrm{b}$-inner product
`bInner hρ u v` on a compact smooth $(n + 1)$-manifold with boundary $(X, \rho)$ equipped with a
product collar metric `hc : IsCollarProductMetric c` and a finite `BChartAtlas c`:

1. `integral_collar_chart_eq`: transforms a boundary-chart collar integral over
   $\partial X \times (0, \varepsilon / 4)$ into a Euclidean integral over $\mathbb{R}^{n+1}$ in
   logarithmic coordinates $(x, z)$ via $t = e^x$.
2. `bInner_eq_sum_integrals`: exact $L^2_{\mathrm{b}}$ partition-of-unity identity pairing weight
   $-\ell$ against weight $+\ell$ across interior and log-collar charts.
3. `bInner_bIntReconSmooth` and `bInner_bCollarReconSmooth`: exact chart-by-chart adjointness
   between localization and smooth reconstruction.
4. `eq_zero_of_bLoc_eq_zero`: injectivity of the combined interior + log-collar localization map
   on $\dot{C}^\infty(X; \mathbb{C})$ for every weight $\ell \in \mathbb{R}$.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace Manifold Topology SchwartzMap
open Bundle MeasureTheory Set Filter

noncomputable section

namespace Microlocal

open PaperLib.Analysis.MicrolocalRadialPropagation

universe u

private lemma integral_exp_Iio_eq_Ioo {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (c : RhoCollar ρ) (g : ℝ → ℂ) :
    ∫ t in Ioo (0 : ℝ) (c.eps / 4), g t =
      ∫ x in Iio (Real.log (c.eps / 4)), (Real.exp x : ℂ) * g (Real.exp x) := by
  have hpos4 : 0 < c.eps / 4 := by linarith [c.eps_pos]
  have himg : Real.exp '' Iio (Real.log (c.eps / 4)) = Ioo (0 : ℝ) (c.eps / 4) := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Real.exp_pos x, ?_⟩
      calc Real.exp x < Real.exp (Real.log (c.eps / 4)) := Real.exp_lt_exp.mpr hx
        _ = c.eps / 4 := Real.exp_log hpos4
    · rintro ⟨ht0, ht4⟩
      exact ⟨Real.log t, Real.log_lt_log ht0 ht4, Real.exp_log ht0⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Iio
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g]
  refine setIntegral_congr_fun measurableSet_Iio fun x _ ↦ ?_
  rw [abs_of_pos (Real.exp_pos x), Complex.real_smul]

private lemma vanishing_eq_zero_of_rho_eq_zero {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
    {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (u : vanishingToInfiniteOrder ρ) {x : X}
    (hx : ρ x = 0) : u.1 x = 0 := by
  rcases u.2 1 with ⟨w, hw⟩
  have h1 := congrArg (fun f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ ↦ f x) hw
  simpa [hx] using h1

private lemma divRho_mulVanishing_conj_of_pos {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
    {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯} (hρ : IsSmoothBoundaryDefFun ρ)
    (u v : vanishingToInfiniteOrder ρ) {x : X} (hx : 0 < ρ x) :
    (divRho hρ (mulVanishing (conjOnVanishing u) v)).1 x =
      starRingEnd ℂ (u.1 x) * v.1 x / (ρ x : ℂ) := by
  rw [divRho_eq_div_of_pos hρ _ hx, mulVanishing_coe]
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, conjOnVanishing_coe, ContMDiffMap.conj_apply,
    Complex.star_def]

section CollarInnerIdentities

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

omit [MeasurableSpace X] [BorelSpace X] [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma continuous_collar_innerBdry (c : RhoCollar ρ) {F : X → ℂ} (hF : Continuous F) :
    Continuous (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦
      ∫ t in Ioo (0 : ℝ) (c.eps / 4),
        if ht : t ∈ Ico (0 : ℝ) c.eps then F (collarParam c y ht) else 0) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  let μ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) (c.eps / 4))
  have hfin : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top⟩
  have hbound_int : Integrable (fun _ : ℝ ↦ max M 0) μ :=
    integrable_const_iff.mpr (Or.inr hfin)
  have hparam_cont : ∀ t : ℝ, (ht : t ∈ Ico (0 : ℝ) c.eps) →
      Continuous (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ collarParam c y ht) := fun t ht ↦ by
    have heq : (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ collarParam c y ht) =
        fun y ↦ (c.toDiffeomorph.symm (y, ⟨TauCeti.EuclideanHalfSpace.normalRay t, by
          rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
            TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left ht.1]
          exact ht.2⟩)).1 := funext fun y ↦ collarParam_eq c y ht
    rw [heq]
    exact continuous_subtype_val.comp (c.toDiffeomorph.symm.continuous.comp
      (continuous_id.prodMk continuous_const))
  let tMap : ℝ → NormalHalf c.eps := fun t ↦
    if ht : t ∈ Ico (0 : ℝ) c.eps then
      ⟨TauCeti.EuclideanHalfSpace.normalRay t, by
        rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
          TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_eq_left (Set.mem_Ico.mp ht).1]
        exact (Set.mem_Ico.mp ht).2⟩
    else
      ⟨TauCeti.EuclideanHalfSpace.normalRay 0, by
        rw [TauCeti.EuclideanHalfSpace.mem_normalIioOpens,
          TauCeti.EuclideanHalfSpace.normalRay_coe_apply, max_self]
        exact c.eps_pos⟩
  have htMap_cont : ContinuousOn tMap (Ioo (0 : ℝ) (c.eps / 4)) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
    refine (TauCeti.EuclideanHalfSpace.continuous_normalRay.comp continuous_subtype_val).congr
      fun ⟨t, ht⟩ ↦ ?_
    have ht' : t ∈ Ico (0 : ℝ) c.eps := Set.mem_Ico.mpr ⟨ht.1.le, by linarith [c.eps_pos, ht.2]⟩
    change TauCeti.EuclideanHalfSpace.normalRay t = (tMap t).1
    dsimp only [tMap]
    rw [dite_eq_left ht']
  have hparam_t_cont : ∀ y : ↥((𝓡∂ (n + 1)).boundary X),
      ContinuousOn (fun t : ℝ ↦
        if ht : t ∈ Ico (0 : ℝ) c.eps then F (collarParam c y ht) else 0) (Ioo 0 (c.eps / 4)) := by
    intro y
    have hcomp : ContinuousOn (fun t : ℝ ↦ F (c.toDiffeomorph.symm (y, tMap t)).1)
        (Ioo 0 (c.eps / 4)) :=
      hF.comp_continuousOn (continuous_subtype_val.comp_continuousOn
        (c.toDiffeomorph.symm.continuous.comp_continuousOn (continuousOn_const.prodMk htMap_cont)))
    refine hcomp.congr fun t ht ↦ ?_
    have ht' : t ∈ Ico (0 : ℝ) c.eps := Set.mem_Ico.mpr ⟨ht.1.le, by linarith [c.eps_pos, ht.2]⟩
    rw [dite_eq_left ht', collarParam_eq]
    dsimp only [tMap]
    rw [dite_eq_left ht']
  refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ max M 0) ?_ ?_ hbound_int ?_
  · intro y
    exact (hparam_t_cont y).aestronglyMeasurable measurableSet_Ioo
  · intro y
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' : t ∈ Ico (0 : ℝ) c.eps := Set.mem_Ico.mpr ⟨ht.1.le, by linarith [c.eps_pos, ht.2]⟩
    rw [dite_eq_left ht']
    exact (hM (collarParam c y ht') trivial).trans (le_max_left _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' : t ∈ Ico (0 : ℝ) c.eps := Set.mem_Ico.mpr ⟨ht.1.le, by linarith [c.eps_pos, ht.2]⟩
    exact (hF.comp (hparam_cont t ht')).congr fun y ↦ by
      dsimp only [Function.comp_apply]; rw [dite_eq_left ht']

omit [T2Space X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- Transforms a boundary-chart collar integral over $\partial X \times (0, \varepsilon / 4)$ into a
Euclidean integral over $\mathbb{R}^{n+1}$ in logarithmic collar coordinates $(x, z)$ with
$\rho = e^x$. -/
theorem integral_collar_chart_eq {c : RhoCollar ρ} (hρ : IsSmoothBoundaryDefFun ρ)
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    {F : X → ℂ} (hF : Continuous F) (hF_supp : ∀ x : X, ¬ ρ x < c.eps / 4 → F x = 0)
    {ψ : ↥((𝓡∂ (n + 1)).boundary X) → ℝ} (hψ : Continuous ψ)
    (hsupp : ∀ y : ↥((𝓡∂ (n + 1)).boundary X),
      y ∉ tsupport (atlas.bdryCov.cutoff i : ↥((𝓡∂ (n + 1)).boundary X) → ℝ) →
      ∀ {t : ℝ} (ht : t ∈ Ico (0 : ℝ) c.eps), t ∈ Ioo (0 : ℝ) (c.eps / 4) →
        (ψ y : ℂ) * F (collarParam c y ht) = 0) :
    let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
      IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    ∫ y : ↥((𝓡∂ (n + 1)).boundary X),
      (ψ y : ℂ) * (∫ t in Ioo (0 : ℝ) (c.eps / 4),
        if ht : t ∈ Ico (0 : ℝ) c.eps then F (collarParam c y ht) else 0)
      ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X) =
    ∫ p : TauCeti.CoordinateSpace (n + 1),
      (collarLogOpen c atlas i).indicator (fun p ↦
        ((ψ ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm (tailCoord p)) *
          closedChartDensity atlas.bdryCov i (tailCoord p) * Real.exp (p 0) : ℝ) : ℂ) *
          F (collarRawParam atlas i p)) p := by
  intro _
  have _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  let b₀ : ℝ := Real.log (c.eps / 4)
  let K : Set (TauCeti.CoordinateSpace n) := closedChartCompact atlas.bdryCov i
  have hpos4 : 0 < c.eps / 4 := by linarith [c.eps_pos]
  have hb₀_lt : b₀ < Real.log c.eps := Real.log_lt_log hpos4 (by linarith [c.eps_pos])
  -- Step 1: restrict boundary integral to `ei.source` and pull back to `ei.target`
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ei.source) fun y hy ↦ by
        have hns : y ∉ tsupport (atlas.bdryCov.cutoff i :
            ↥((𝓡∂ (n + 1)).boundary X) → ℝ) := fun hm ↦
          hy (atlas.bdryCov.tsupport_cutoff_subset i hm)
        rw [← integral_const_mul]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        have ht' : t ∈ Ico (0 : ℝ) c.eps := ⟨ht.1.le, by linarith [c.eps_pos, ht.2]⟩
        rw [dite_eq_left ht']
        exact hsupp y hns ht' ht,
    TauCeti.setIntegral_riemannianVolume_of_subset (I := 𝓡 n) subset_rfl
      ei.open_source.measurableSet]
  have himg : extChartAt (𝓡 n) (atlas.bdryCov.center i) '' ei.source = ei.target := by
    simpa [extChartAt, ei] using ei.image_source_eq_target
  rw [himg, setIntegral_finBasis_addHaar]
  -- Define the product integrand `G : ℝ × CoordinateSpace n → ℂ`
  let H : TauCeti.CoordinateSpace (n + 1) → ℂ :=
    (collarLogOpen c atlas i).indicator fun p ↦
      ((ψ (ei.symm (tailCoord p)) * closedChartDensity atlas.bdryCov i (tailCoord p) *
        Real.exp (p 0) : ℝ) : ℂ) * F (collarRawParam atlas i p)
  let G : ℝ × TauCeti.CoordinateSpace n → ℂ := fun q ↦ H (consCoord q.1 q.2)
  -- Step 2: match the `z ∈ ei.target` set integral with `∫ z, ∫ x, G (x, z)`
  have hstep2 :
      ∫ z : TauCeti.CoordinateSpace n in ei.target,
        finBasisVolumeFactor n •
          TauCeti.chartVolumeDensity (I := 𝓡 n) (atlas.bdryCov.center i)
            ((extChartAt (𝓡 n) (atlas.bdryCov.center i)).symm z) •
          ((ψ ((extChartAt (𝓡 n) (atlas.bdryCov.center i)).symm z) : ℂ) *
            ∫ t in Ioo (0 : ℝ) (c.eps / 4),
              if ht : t ∈ Ico (0 : ℝ) c.eps then
                F (collarParam c ((extChartAt (𝓡 n) (atlas.bdryCov.center i)).symm z) ht)
              else 0) =
      ∫ z : TauCeti.CoordinateSpace n, ∫ x : ℝ, G (x, z) := by
    conv_rhs =>
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ei.target) fun z hz ↦ by
        refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
        have hnot : consCoord x z ∉ collarLogOpen c atlas i := fun hm ↦ by
          have ht : tailCoord (consCoord x z) ∈ ei.target := hm.2
          rw [tailCoord_consCoord] at ht
          exact hz ht
        exact Set.indicator_of_notMem hnot _]
    refine setIntegral_congr_fun (E := ℂ) ei.open_target.measurableSet fun z hz ↦ ?_
    have hsymm_eq : (extChartAt (𝓡 n) (atlas.bdryCov.center i)).symm z = ei.symm z := by
      simp [extChartAt, ei]
    rw [hsymm_eq, smul_smul, Complex.real_smul, ← mul_assoc, ← integral_const_mul,
      integral_exp_Iio_eq_Ioo]
    conv_rhs =>
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iio b₀) fun x hx ↦ by
        have hge : b₀ ≤ x := le_of_not_gt hx
        by_cases hlt : x < Real.log c.eps
        · have hmem : consCoord x z ∈ collarLogOpen c atlas i := by
            refine ⟨by rw [consCoord_zero]; exact hlt, by rw [tailCoord_consCoord]; exact hz⟩
          have hF0 : F (collarRawParam atlas i (consCoord x z)) = 0 := by
            refine hF_supp _ (not_lt.mpr ?_)
            rw [rho_collarRawParam atlas i (by rw [consCoord_zero]; exact hlt), consCoord_zero]
            calc c.eps / 4 = Real.exp b₀ := (Real.exp_log hpos4).symm
              _ ≤ Real.exp x := Real.exp_le_exp.mpr hge
          change H (consCoord x z) = 0
          dsimp only [H]
          rw [Set.indicator_of_mem hmem, hF0, mul_zero]
        · have hnot : consCoord x z ∉ collarLogOpen c atlas i := fun hm ↦ by
            have hx' : (consCoord x z) 0 < Real.log c.eps := hm.1
            rw [consCoord_zero] at hx'
            exact hlt hx'
          exact Set.indicator_of_notMem hnot _]
    refine setIntegral_congr_fun (E := ℂ) measurableSet_Iio fun x hx ↦ ?_
    have hlt : x < Real.log c.eps := lt_trans hx hb₀_lt
    have hmem : consCoord x z ∈ collarLogOpen c atlas i :=
      ⟨by rw [consCoord_zero]; exact hlt, by rw [tailCoord_consCoord]; exact hz⟩
    have ht' : Real.exp x ∈ Ico (0 : ℝ) c.eps :=
      ⟨(Real.exp_pos x).le, by
        calc Real.exp x < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hlt
          _ = c.eps := Real.exp_log c.eps_pos⟩
    rw [dite_eq_left ht']
    have hraw : collarRawParam atlas i (consCoord x z) = collarParam c (ei.symm z) ht' := by
      rw [collarRawParam_of_lt atlas i (by rw [consCoord_zero]; exact hlt)]
      simp only [consCoord_zero, tailCoord_consCoord]
      rfl
    have hdens : ((finBasisVolumeFactor n *
        TauCeti.chartVolumeDensity (I := 𝓡 n) (atlas.bdryCov.center i) (ei.symm z) : ℝ) : ℂ) =
        (closedChartDensity atlas.bdryCov i z : ℂ) := rfl
    change ((Real.exp x : ℂ) * (((finBasisVolumeFactor n *
        TauCeti.chartVolumeDensity (I := 𝓡 n) (atlas.bdryCov.center i) (ei.symm z) : ℝ) : ℂ) *
        (ψ (ei.symm z) : ℂ) * F (collarParam c (ei.symm z) ht'))) = H (consCoord x z)
    dsimp only [H]
    rw [Set.indicator_of_mem hmem, hraw, consCoord_zero, tailCoord_consCoord, hdens]
    simp only [Complex.ofReal_mul]
    ring
  rw [hstep2]
  -- Step 3: prove `Integrable G (volume.prod volume)` and swap integrals
  have hG_int : Integrable G (volume.prod volume) := by
    have hF_bd : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x : X, ‖F x‖ ≤ M₂ := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
      exact ⟨max M 0, le_max_right _ _, fun x ↦ (hM x trivial).trans (le_max_left _ _)⟩
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := hF_bd
    have hψd_cont : ContinuousOn
        (fun z : TauCeti.CoordinateSpace n ↦
          |ψ (ei.symm z) * closedChartDensity atlas.bdryCov i z|) ei.target := by
      have h1 : ContinuousOn (fun z ↦ ψ (ei.symm z)) ei.target :=
        hψ.comp_continuousOn ei.continuousOn_symm
      have h2 : ContinuousOn (fun z ↦ closedChartDensity atlas.bdryCov i z) ei.target := by
        have hsq := (contDiffOn_sqrt_closedChartDensity atlas.bdryCov i).continuousOn
        refine (hsq.mul hsq).congr fun z hz ↦ ?_
        exact (Real.mul_self_sqrt (closedChartDensity_pos atlas.bdryCov i hz).le).symm
      exact (h1.mul h2).abs
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedChartCompact atlas.bdryCov i).exists_bound_of_continuousOn
      (hψd_cont.mono (closedChartCompact_subset_target atlas.bdryCov i))
    let M₁' : ℝ := max M₁ 0
    have hM₁'_nn : 0 ≤ M₁' := le_max_right _ _
    have hdom_x : Integrable ((Iic b₀).indicator Real.exp) (volume : Measure ℝ) :=
      (integrableOn_exp_Iic b₀).integrable_indicator measurableSet_Iic
    have hdom_z : Integrable (K.indicator fun _ : TauCeti.CoordinateSpace n ↦ M₁' * M₂)
        (volume : Measure (TauCeti.CoordinateSpace n)) :=
      (integrableOn_const (hs := (isCompact_closedChartCompact atlas.bdryCov i).measure_lt_top.ne))
        |>.integrable_indicator (isCompact_closedChartCompact atlas.bdryCov i).measurableSet
    have hdom : Integrable (fun q : ℝ × TauCeti.CoordinateSpace n ↦
        ((Iic b₀).indicator Real.exp q.1) * (K.indicator (fun _ ↦ M₁' * M₂) q.2))
        (volume.prod volume) := hdom_x.mul_prod hdom_z
    have hG_meas : AEStronglyMeasurable G (volume.prod volume) := by
      let U : Set (ℝ × TauCeti.CoordinateSpace n) := Iio (Real.log c.eps) ×ˢ ei.target
      have hU_open : IsOpen U := isOpen_Iio.prod ei.open_target
      have hcons_cont : Continuous (fun q : ℝ × TauCeti.CoordinateSpace n ↦ consCoord q.1 q.2) := by
        let tailLin : TauCeti.CoordinateSpace n →ₗ[ℝ] TauCeti.CoordinateSpace (n + 1) :=
          { toFun := fun z ↦ consCoord 0 z
            map_add' := fun z₁ z₂ ↦ by
              ext k
              refine Fin.cases (by simp [consCoord_zero]) (fun j ↦ by simp [consCoord_succ]) k
            map_smul' := fun r z ↦ by
              ext k
              refine Fin.cases (by simp [consCoord_zero]) (fun j ↦ by simp [consCoord_succ]) k }
        have hEq : (fun q : ℝ × TauCeti.CoordinateSpace n ↦ consCoord q.1 q.2) =
            fun q ↦ q.1 • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) +
              LinearMap.toContinuousLinearMap tailLin q.2 := by
          funext q; ext k
          refine Fin.cases (by simp [tailLin, consCoord_zero])
            (fun j ↦ by simp [tailLin, consCoord_succ]) k
        rw [hEq]
        exact (continuous_fst.smul continuous_const).add
          ((LinearMap.toContinuousLinearMap tailLin).continuous.comp continuous_snd)
      have hG_eq : G = U.indicator fun q ↦
          ((ψ (ei.symm q.2) * closedChartDensity atlas.bdryCov i q.2 *
            Real.exp q.1 : ℝ) : ℂ) * F (collarRawParam atlas i (consCoord q.1 q.2)) := by
        funext q
        by_cases hq : q ∈ U
        · have hm : consCoord q.1 q.2 ∈ collarLogOpen c atlas i :=
            ⟨by rw [consCoord_zero]; exact hq.1, by rw [tailCoord_consCoord]; exact hq.2⟩
          change H (consCoord q.1 q.2) = _
          dsimp only [H]
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hq, consCoord_zero, tailCoord_consCoord]
        · have hm : consCoord q.1 q.2 ∉ collarLogOpen c atlas i := fun h ↦ by
            have h1 : (consCoord q.1 q.2) 0 < Real.log c.eps := h.1
            have h2 : tailCoord (consCoord q.1 q.2) ∈ ei.target := h.2
            rw [consCoord_zero] at h1
            rw [tailCoord_consCoord] at h2
            exact hq ⟨h1, h2⟩
          change H (consCoord q.1 q.2) = _
          dsimp only [H]
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hq]
      rw [hG_eq]
      have hcont_on : ContinuousOn (fun q : ℝ × TauCeti.CoordinateSpace n ↦
          ((ψ (ei.symm q.2) * closedChartDensity atlas.bdryCov i q.2 *
            Real.exp q.1 : ℝ) : ℂ) * F (collarRawParam atlas i (consCoord q.1 q.2))) U := by
        have hc1 : ContinuousOn (fun q : ℝ × TauCeti.CoordinateSpace n ↦ ψ (ei.symm q.2)) U :=
          (hψ.comp_continuousOn ei.continuousOn_symm).comp continuous_snd.continuousOn
            fun _ hq ↦ hq.2
        have hc2 : ContinuousOn (fun q : ℝ × TauCeti.CoordinateSpace n ↦
            closedChartDensity atlas.bdryCov i q.2) U := by
          have hsq := (contDiffOn_sqrt_closedChartDensity atlas.bdryCov i).continuousOn
          have hd : ContinuousOn (fun z ↦ closedChartDensity atlas.bdryCov i z) ei.target :=
            (hsq.mul hsq).congr fun z hz ↦
              (Real.mul_self_sqrt (closedChartDensity_pos atlas.bdryCov i hz).le).symm
          exact hd.comp continuous_snd.continuousOn fun _ hq ↦ hq.2
        have hc3 : ContinuousOn (fun q : ℝ × TauCeti.CoordinateSpace n ↦ Real.exp q.1) U :=
          (Real.continuous_exp.comp continuous_fst).continuousOn
        have hc4 : ContinuousOn
            (fun q : ℝ × TauCeti.CoordinateSpace n ↦ F (collarRawParam atlas i (consCoord q.1 q.2)))
            U :=
          (hF.comp_continuousOn (contMDiffOn_collarRawParam atlas i).continuousOn).comp
            hcons_cont.continuousOn fun q hq ↦
              ⟨by rw [consCoord_zero]; exact hq.1, by rw [tailCoord_consCoord]; exact hq.2⟩
        exact (Complex.continuous_ofReal.comp_continuousOn ((hc1.mul hc2).mul hc3)).mul hc4
      exact (aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
        (hcont_on.aestronglyMeasurable hU_open.measurableSet)
    refine hdom.mono' hG_meas (.of_forall fun q ↦ ?_)
    by_cases hqU : consCoord q.1 q.2 ∈ collarLogOpen c atlas i
    · have hq1 : q.1 < Real.log c.eps := by
        have := hqU.1; rwa [consCoord_zero] at this
      have hq2 : q.2 ∈ ei.target := by
        have := hqU.2; rwa [tailCoord_consCoord] at this
      by_cases hxb : q.1 < b₀
      · by_cases hzK : q.2 ∈ K
        · change ‖H (consCoord q.1 q.2)‖ ≤ _
          dsimp only [H]
          rw [Set.indicator_of_mem hqU, consCoord_zero, tailCoord_consCoord,
            Set.indicator_of_mem hxb.le, Set.indicator_of_mem hzK, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos q.1)]
          have hbd1 : |ψ (ei.symm q.2) * closedChartDensity atlas.bdryCov i q.2| ≤ M₁' := by
            have h := hM₁ q.2 hzK
            rw [Real.norm_of_nonneg (abs_nonneg _)] at h
            exact h.trans (le_max_left _ _)
          have hbd2 : ‖F (collarRawParam atlas i (consCoord q.1 q.2))‖ ≤ M₂ := hM₂ _
          calc |ψ (ei.symm q.2) * closedChartDensity atlas.bdryCov i q.2| * Real.exp q.1 *
                ‖F (collarRawParam atlas i (consCoord q.1 q.2))‖
              = Real.exp q.1 *
                (|ψ (ei.symm q.2) * closedChartDensity atlas.bdryCov i q.2| *
                  ‖F (collarRawParam atlas i (consCoord q.1 q.2))‖) := by ring
            _ ≤ Real.exp q.1 * (M₁' * M₂) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hbd1 hbd2 (norm_nonneg _) hM₁'_nn) (Real.exp_pos _).le
        · have hy_ns : ei.symm q.2 ∉
              tsupport (atlas.bdryCov.cutoff i : ↥((𝓡∂ (n + 1)).boundary X) → ℝ) := fun hm ↦
            hzK ⟨_, hm, ei.right_inv hq2⟩
          have ht' : Real.exp q.1 ∈ Ico (0 : ℝ) c.eps :=
            ⟨(Real.exp_pos _).le, by
              calc Real.exp q.1 < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hq1
                _ = c.eps := Real.exp_log c.eps_pos⟩
          have ht_oo : Real.exp q.1 ∈ Ioo (0 : ℝ) (c.eps / 4) :=
            ⟨Real.exp_pos _, by
              calc Real.exp q.1 < Real.exp b₀ := Real.exp_lt_exp.mpr hxb
                _ = c.eps / 4 := Real.exp_log hpos4⟩
          have hraw : collarRawParam atlas i (consCoord q.1 q.2) =
              collarParam c (ei.symm q.2) ht' := by
            rw [collarRawParam_of_lt atlas i (by rw [consCoord_zero]; exact hq1)]
            simp only [consCoord_zero, tailCoord_consCoord]
            rfl
          have hzero : (ψ (ei.symm q.2) : ℂ) * F (collarRawParam atlas i (consCoord q.1 q.2)) = 0 :=
            hraw ▸ hsupp (ei.symm q.2) hy_ns ht' ht_oo
          have hG0 : G q = 0 := by
            change H (consCoord q.1 q.2) = 0
            dsimp only [H]
            rw [Set.indicator_of_mem hqU, consCoord_zero, tailCoord_consCoord]
            calc ((ψ (ei.symm q.2) * closedChartDensity atlas.bdryCov i q.2 *
                  Real.exp q.1 : ℝ) : ℂ) * F (collarRawParam atlas i (consCoord q.1 q.2))
                = ((closedChartDensity atlas.bdryCov i q.2 * Real.exp q.1 : ℝ) : ℂ) *
                  ((ψ (ei.symm q.2) : ℂ) * F (collarRawParam atlas i (consCoord q.1 q.2))) := by
                    simp only [Complex.ofReal_mul]; ring
              _ = 0 := by rw [hzero, mul_zero]
          rw [hG0, norm_zero]
          exact mul_nonneg (indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
            (indicator_nonneg (fun _ _ ↦ mul_nonneg hM₁'_nn hM₂_nn) _)
      · have hge : b₀ ≤ q.1 := le_of_not_gt hxb
        have hF0 : F (collarRawParam atlas i (consCoord q.1 q.2)) = 0 := by
          refine hF_supp _ (not_lt.mpr ?_)
          rw [rho_collarRawParam atlas i (by rw [consCoord_zero]; exact hq1), consCoord_zero]
          calc c.eps / 4 = Real.exp b₀ := (Real.exp_log hpos4).symm
            _ ≤ Real.exp q.1 := Real.exp_le_exp.mpr hge
        have hG0 : G q = 0 := by
          change H (consCoord q.1 q.2) = 0
          dsimp only [H]
          rw [Set.indicator_of_mem hqU, hF0, mul_zero]
        rw [hG0, norm_zero]
        exact mul_nonneg (indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
          (indicator_nonneg (fun _ _ ↦ mul_nonneg hM₁'_nn hM₂_nn) _)
    · have hG0 : G q = 0 := Set.indicator_of_notMem hqU _
      rw [hG0, norm_zero]
      exact mul_nonneg (indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
        (indicator_nonneg (fun _ _ ↦ mul_nonneg hM₁'_nn hM₂_nn) _)
  rw [← MeasureTheory.integral_prod_symm G hG_int, ← Measure.volume_eq_prod]
  have hG_eq : G = fun q ↦ H (consCoordMeasEquiv n q) :=
    funext fun ⟨x, y⟩ ↦ by simp only [G, consCoordMeasEquiv_apply]
  rw [hG_eq]
  exact (measurePreserving_consCoordMeasEquiv n).integral_comp
    (consCoordMeasEquiv n).measurableEmbedding H

omit [T2Space X] [CompactSpace X]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma integral_int_chart_eq (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (a : Fin atlas.intCount)
    {F : X → ℂ}
    (hF_supp : ∀ x : X,
      x ∉ (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩ {y : X | 0 < ρ y} →
      F x = 0) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    ∫ x, F x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X =
      ∫ z : TauCeti.CoordinateSpace (n + 1),
        (intChartOpen ρ (atlas.intCenter a)).indicator (fun z ↦
          ((intBDensity atlas a z *
            ρ ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z) : ℝ) : ℂ) *
            F ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z)) z := by
  intro _
  let S : Set X :=
    (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩ {y : X | 0 < ρ y}
  have hS_open : IsOpen S :=
    (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).open_source.inter
      (isOpen_lt continuous_const ρ.contMDiff.continuous)
  have hS_sub : S ⊆ (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source :=
    fun _ hx ↦ hx.1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) hF_supp,
    TauCeti.setIntegral_riemannianVolume_of_subset (I := 𝓡∂ (n + 1)) hS_sub hS_open.measurableSet,
    setIntegral_finBasis_addHaar]
  have himg : extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a) '' S =
      intChartOpen ρ (atlas.intCenter a) := rfl
  rw [himg]
  symm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := intChartOpen ρ (atlas.intCenter a))
    fun z hz ↦ Set.indicator_of_notMem hz _]
  symm
  refine setIntegral_congr_fun (E := ℂ) (isOpen_intChartOpen hρ _).measurableSet fun z hz ↦ ?_
  rw [Set.indicator_of_mem hz, smul_smul, Complex.real_smul]
  congr 1
  have hpos : 0 < ρ ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z) :=
    (symm_mem_intSource_of_mem_intChartOpen hz).2
  have hdens : intBDensity atlas a z =
      finBasisVolumeFactor (n + 1) *
        TauCeti.chartVolumeDensity (I := 𝓡∂ (n + 1)) (atlas.intCenter a)
          ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z) /
        ρ ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z) := rfl
  rw [hdens, div_mul_cancel₀ _ hpos.ne']

/-- Exact $L^2_{\mathrm{b}}$ partition-of-unity identity pairing weight $-\ell$ against $+\ell$
across interior and log-collar charts. -/
theorem bInner_eq_sum_integrals (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c) (ℓ : ℝ)
    (u v : vanishingToInfiniteOrder ρ) :
    bInner hρ u v =
      (∑ a : Fin atlas.intCount,
        ∫ z : TauCeti.CoordinateSpace (n + 1),
          starRingEnd ℂ (bIntLocSchwartz hρ atlas a u z) * bIntLocSchwartz hρ atlas a v z) +
      (∑ i : Fin atlas.bdryCov.count,
        ∫ p : TauCeti.CoordinateSpace (n + 1),
          starRingEnd ℂ (bCollarLocSchwartz hρ atlas i (-ℓ) u p) *
            bCollarLocSchwartz hρ atlas i ℓ v p) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  let _ : IsLocallyFiniteMeasure (TauCeti.riemannianVolume (𝓡∂ (n + 1)) X) :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡∂ (n + 1))
  let _ : IsLocallyFiniteMeasure (TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X)) :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡 n)
  let D : X → ℂ := fun x ↦ (divRho hρ (mulVanishing (conjOnVanishing u) v)).1 x
  have hD_cont : Continuous D :=
    (divRho hρ (mulVanishing (conjOnVanishing u) v)).1.contMDiff.continuous
  have hD_pos : ∀ {x : X}, 0 < ρ x → D x = starRingEnd ℂ (u.1 x) * v.1 x / (ρ x : ℂ) :=
    fun hx ↦ divRho_mulVanishing_conj_of_pos hρ u v hx
  -- Split `D = (radCut1 c)^2 * D + (radCut0 c)^2 * D`
  have hsplit : D = (fun x ↦ (((radCut1 c x) ^ 2 : ℝ) : ℂ) * D x) +
      (fun x ↦ (((radCut0 c x) ^ 2 : ℝ) : ℂ) * D x) := by
    funext x
    simp only [Pi.add_apply, ← add_mul, ← Complex.ofReal_add]
    have h1 := radCut0_sq_add_radCut1_sq c x
    rw [add_comm, h1, Complex.ofReal_one, one_mul]
  have hint1 : Integrable (fun x ↦ (((radCut1 c x) ^ 2 : ℝ) : ℂ) * D x)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) X) :=
    ((Complex.continuous_ofReal.comp ((radCut1 c).contMDiff.continuous.pow 2)).mul hD_cont)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint0 : Integrable (fun x ↦ (((radCut0 c x) ^ 2 : ℝ) : ℂ) * D x)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) X) :=
    ((Complex.continuous_ofReal.comp ((radCut0 c).contMDiff.continuous.pow 2)).mul hD_cont)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [bInner_def, bInt_def]
  change ∫ x, D x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X = _
  rw [hsplit]
  simp only [Pi.add_apply]
  rw [integral_add hint1 hint0]
  congr 1
  · -- Interior sum
    have hsum_int : (fun x ↦ (((radCut1 c x) ^ 2 : ℝ) : ℂ) * D x) =
        fun x ↦ ∑ a : Fin atlas.intCount, (((intWeight atlas a x) ^ 2 : ℝ) : ℂ) * D x := by
      funext x
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_intWeight_sq atlas x]
    rw [hsum_int, integral_finsetSum]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_int_chart_eq hρ atlas a fun x hx ↦ by
        have h0 : intWeight atlas a x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_intWeight_subset atlas a hm)
        simp [h0]]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      by_cases hz : z ∈ intChartOpen ρ (atlas.intCenter a)
      · rw [Set.indicator_of_mem hz, bIntLocSchwartz_apply, bIntLocSchwartz_apply,
          bIntLocFun_apply_of_mem atlas a u hz, bIntLocFun_apply_of_mem atlas a v hz]
        have hpos : 0 < ρ ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z) :=
          (symm_mem_intSource_of_mem_intChartOpen hz).2
        have hdens_pos : 0 < intBDensity atlas a z := intBDensity_pos atlas a hz
        rw [hD_pos hpos]
        have hsq : (√(intBDensity atlas a z) : ℂ) * (√(intBDensity atlas a z) : ℂ) =
            (intBDensity atlas a z : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdens_pos.le]
        have hρ_ne : (ρ ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hpos.ne'
        simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
        field_simp [hρ_ne]
        rw [← hsq]
        ring
      · rw [Set.indicator_of_notMem hz, bIntLocSchwartz_apply, bIntLocSchwartz_apply,
          bIntLocFun_apply_of_notMem atlas a u hz, map_zero, zero_mul]
    · intro a _
      exact ((Complex.continuous_ofReal.comp
        ((intWeight atlas a).contMDiff.continuous.pow 2)).mul hD_cont)
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · -- Collar sum
    have hF0_cont : Continuous (fun x ↦ (((radCut0 c x) ^ 2 : ℝ) : ℂ) * D x) :=
      (Complex.continuous_ofReal.comp ((radCut0 c).contMDiff.continuous.pow 2)).mul hD_cont
    have hF0_supp : ∀ x : X, ¬ ρ x < c.eps / 4 → (((radCut0 c x) ^ 2 : ℝ) : ℂ) * D x = 0 := by
      intro x hx
      have hge : c.eps / 5 ≤ ρ x := by linarith [c.eps_pos, le_of_not_gt hx]
      rw [radCut0_apply, radCutVal0_eq_zero_of_le c hge]
      simp
    rw [integral_collar_eq c (by linarith [c.eps_pos]) (by linarith [c.eps_pos])
      hc hint0 hF0_supp]
    let innerB : ↥((𝓡∂ (n + 1)).boundary X) → ℂ := fun y ↦
      ∫ t in Ioo (0 : ℝ) (c.eps / 4),
        if ht : t ∈ Ico (0 : ℝ) c.eps then
          (((radCut0 c (collarParam c y ht)) ^ 2 : ℝ) : ℂ) * D (collarParam c y ht)
        else 0
    have hinner_cont : Continuous innerB := continuous_collar_innerBdry c hF0_cont
    have hsum_bdry : innerB = fun y ↦
        ∑ i : Fin atlas.bdryCov.count, (((atlas.bdryCov.cutoff i y) ^ 2 : ℝ) : ℂ) * innerB y := by
      funext y
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, atlas.bdryCov.sum_cutoff_sq y,
        Complex.ofReal_one, one_mul]
    change ∫ y, innerB y ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary X) = _
    rw [hsum_bdry, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [innerB]
      rw [integral_collar_chart_eq hρ atlas i hF0_cont hF0_supp
        (ψ := fun y ↦ (atlas.bdryCov.cutoff i y) ^ 2)
        ((continuous_pow 2).comp (atlas.bdryCov.cutoff i).contMDiff.continuous)
        fun y hy _ _ _ ↦ by
          rw [image_eq_zero_of_notMem_tsupport hy]; simp]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only
      by_cases hp : p ∈ collarLogOpen c atlas i
      · rw [Set.indicator_of_mem hp, bCollarLocSchwartz_apply, bCollarLocSchwartz_apply,
          bCollarLocFun_apply_of_mem atlas i (-ℓ) u hp, bCollarLocFun_apply_of_mem atlas i ℓ v hp]
        have hlt : p 0 < Real.log c.eps := hp.1
        have hrho : ρ (collarRawParam atlas i p) = Real.exp (p 0) := rho_collarRawParam atlas i hlt
        have hpos : 0 < ρ (collarRawParam atlas i p) := by rw [hrho]; exact Real.exp_pos _
        have hdens_pos : 0 < closedChartDensity atlas.bdryCov i (tailCoord p) :=
          closedChartDensity_pos atlas.bdryCov i hp.2
        rw [hD_pos hpos, radCut0_apply, hrho]
        have hexp_ne : (Real.exp (p 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
        have hexp_cancel : Real.exp (ℓ * p 0) * Real.exp (-ℓ * p 0) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        have hsq : (√(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℂ) *
            (√(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℂ) =
            (closedChartDensity atlas.bdryCov i (tailCoord p) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdens_pos.le]
        have hexp_cancelC : (Real.exp (ℓ * p 0) : ℂ) * (Real.exp (-ℓ * p 0) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, hexp_cancel, Complex.ofReal_one]
        simp only [neg_neg, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
        field_simp [hexp_ne]
        rw [← hsq]
        calc _ = 1 * _ := (one_mul _).symm
          _ = ((Real.exp (ℓ * p 0) : ℂ) * (Real.exp (-ℓ * p 0) : ℂ)) * _ := by rw [hexp_cancelC]
          _ = _ := by ring_nf
      · rw [Set.indicator_of_notMem hp, bCollarLocSchwartz_apply, bCollarLocSchwartz_apply,
          bCollarLocFun_apply_of_notMem atlas i (-ℓ) u hp, map_zero, zero_mul]
    · intro i _
      exact ((Complex.continuous_ofReal.comp
        ((atlas.bdryCov.cutoff i).contMDiff.continuous.pow 2)).mul hinner_cont)
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [T2Space X]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
/-- Exact adjointness between `bIntLocSchwartz` and `bIntReconSmooth` under `bInner`. -/
theorem bInner_bIntReconSmooth (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (a : Fin atlas.intCount)
    (u : vanishingToInfiniteOrder ρ) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) :
    bInner hρ u (bIntReconSmooth atlas a w) =
      ∫ z : TauCeti.CoordinateSpace (n + 1),
        starRingEnd ℂ (bIntLocSchwartz hρ atlas a u z) * w z := by
  let v := bIntReconSmooth atlas a w
  rw [bInner_def, bInt_def]
  rw [integral_int_chart_eq hρ atlas a fun x hx ↦ by
    by_cases hpos : 0 < ρ x
    · change (divRho hρ (mulVanishing (conjOnVanishing u) v)).1 x = 0
      rw [divRho_mulVanishing_conj_of_pos hρ u v hpos]
      dsimp only [v]
      rw [bIntReconSmooth_apply, bIntReconFunVal_apply_of_notMem atlas a w hx, mul_zero, zero_div]
    · exact vanishing_eq_zero_of_rho_eq_zero _
        (le_antisymm (le_of_not_gt hpos) (hρ.nonneg x))]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  by_cases hz : z ∈ intChartOpen ρ (atlas.intCenter a)
  · rw [Set.indicator_of_mem hz, bIntLocSchwartz_apply, bIntLocFun_apply_of_mem atlas a u hz]
    have hxS := symm_mem_intSource_of_mem_intChartOpen hz
    have hpos : 0 < ρ ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z) := hxS.2
    have hri : extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)
        ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z) = z :=
      (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).right_inv (intChartOpen_subset_target _ hz)
    have hdens_pos : 0 < intBDensity atlas a z := intBDensity_pos atlas a hz
    have hsq_ne : (√(intBDensity atlas a z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdens_pos).ne'
    have hρ_ne : (ρ ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpos.ne'
    have hsq : (√(intBDensity atlas a z) : ℂ) * (√(intBDensity atlas a z) : ℂ) =
        (intBDensity atlas a z : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdens_pos.le]
    change ((intBDensity atlas a z *
        ρ ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z) : ℝ) : ℂ) *
      (divRho hρ (mulVanishing (conjOnVanishing u) v)).1
        ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z) = _
    rw [divRho_mulVanishing_conj_of_pos hρ u v hpos]
    dsimp only [v]
    rw [bIntReconSmooth_apply, bIntReconFunVal_apply_of_mem atlas a w hxS, hri]
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp [hρ_ne, hsq_ne]
    rw [← hsq]
    ring
  · rw [Set.indicator_of_notMem hz, bIntLocSchwartz_apply,
      bIntLocFun_apply_of_notMem atlas a u hz, map_zero, zero_mul]

omit [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- Exact adjointness between `bCollarLocSchwartz` (at weight `-ℓ`) and `bCollarReconSmooth`
(at weight `+ℓ`) under `bInner`. -/
theorem bInner_bCollarReconSmooth (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (hc : IsCollarProductMetric c (c.eps / 4)) (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) (ℓ : ℝ)
    (u : vanishingToInfiniteOrder ρ) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
    (hw : HasCompactSupport w) :
    bInner hρ u (bCollarReconSmooth atlas i ℓ w hw) =
      ∫ p : TauCeti.CoordinateSpace (n + 1),
        starRingEnd ℂ (bCollarLocSchwartz hρ atlas i (-ℓ) u p) * w p := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 X := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsManifold (𝓡 n) 1 ↥((𝓡∂ (n + 1)).boundary X) :=
    IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  let _ : IsLocallyFiniteMeasure (TauCeti.riemannianVolume (𝓡∂ (n + 1)) X) :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡∂ (n + 1))
  let v := bCollarReconSmooth atlas i ℓ w hw
  let F : X → ℂ := fun x ↦ (divRho hρ (mulVanishing (conjOnVanishing u) v)).1 x
  have hF_cont : Continuous F :=
    (divRho hρ (mulVanishing (conjOnVanishing u) v)).1.contMDiff.continuous
  have hF_int : Integrable F (TauCeti.riemannianVolume (𝓡∂ (n + 1)) X) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF_supp : ∀ x : X, ¬ ρ x < c.eps / 4 → F x = 0 := fun x hx ↦ by
    have hpos : 0 < ρ x := lt_of_lt_of_le (by linarith [c.eps_pos]) (le_of_not_gt hx)
    have hge : c.eps / 5 ≤ ρ x := by linarith [c.eps_pos, le_of_not_gt hx]
    change (divRho hρ (mulVanishing (conjOnVanishing u) v)).1 x = 0
    rw [divRho_mulVanishing_conj_of_pos hρ u v hpos]
    dsimp only [v]
    rw [bCollarReconSmooth_apply]
    by_cases hsrc : x ∈ collarChartSource atlas i
    · rw [bCollarReconFunVal_apply_of_mem atlas i ℓ w hsrc, radCut0_apply,
        radCutVal0_eq_zero_of_le c hge]
      simp
    · rw [bCollarReconFunVal_apply_of_notMem atlas i ℓ w hsrc, mul_zero, zero_div]
  rw [bInner_def, bInt_def]
  change ∫ x, F x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) X = _
  rw [integral_collar_eq c (by linarith [c.eps_pos]) (by linarith [c.eps_pos])
    hc hF_int hF_supp]
  have hones : (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦
      ∫ t in Ioo (0 : ℝ) (c.eps / 4),
        if ht : t ∈ Ico (0 : ℝ) c.eps then F (collarParam c y ht) else 0) =
      fun y ↦ ((1 : ℝ) : ℂ) * ∫ t in Ioo (0 : ℝ) (c.eps / 4),
        if ht : t ∈ Ico (0 : ℝ) c.eps then F (collarParam c y ht) else 0 := by
    funext y; simp
  rw [hones, integral_collar_chart_eq hρ atlas i hF_cont hF_supp continuous_const
    fun y hy {t} ht htoo ↦ by
      rw [Complex.ofReal_one, one_mul]
      have hpos : 0 < ρ (collarParam c y ht) := by rw [rho_collarParam]; exact htoo.1
      change (divRho hρ (mulVanishing (conjOnVanishing u) v)).1 (collarParam c y ht) = 0
      rw [divRho_mulVanishing_conj_of_pos hρ u v hpos]
      dsimp only [v]
      rw [bCollarReconSmooth_apply]
      by_cases hsrc : collarParam c y ht ∈ collarChartSource atlas i
      · rw [bCollarReconFunVal_apply_of_mem atlas i ℓ w hsrc]
        have hcol : collarParam c y ht ∈ (c.collarOpens : Set X) :=
          collarParam_mem_collarOpens c y ht
        have htail : tailCoord (collarLogCoord atlas i (collarParam c y ht)) =
            chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i) y := by
          rw [collarLogCoord_of_mem atlas i hcol, tailCoord_consCoord,
            collarBdryProj_collarParam c y ht]
        have hysrc : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).source := by
          rcases hsrc with ⟨_, hcol', hmem⟩
          have hsub : (⟨collarParam c y ht, hcol'⟩ : c.collarOpens) =
              ⟨collarParam c y ht, hcol⟩ := Subtype.ext rfl
          rw [hsub, collarBdryProj_collarParam c y ht] at hmem
          exact hmem
        rw [htail, (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).left_inv hysrc,
          image_eq_zero_of_notMem_tsupport hy]
        simp
      · rw [bCollarReconFunVal_apply_of_notMem atlas i ℓ w hsrc, mul_zero, zero_div]]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  by_cases hp : p ∈ collarLogOpen c atlas i
  · rw [Set.indicator_of_mem hp, bCollarLocSchwartz_apply,
      bCollarLocFun_apply_of_mem atlas i (-ℓ) u hp]
    have hlt : p 0 < Real.log c.eps := hp.1
    have hsrc : collarRawParam atlas i p ∈ collarChartSource atlas i :=
      collarRawParam_mem_collarChartSource atlas i hp
    have hrho : ρ (collarRawParam atlas i p) = Real.exp (p 0) := rho_collarRawParam atlas i hlt
    have hpos : 0 < ρ (collarRawParam atlas i p) := by rw [hrho]; exact Real.exp_pos _
    have hdens_pos : 0 < closedChartDensity atlas.bdryCov i (tailCoord p) :=
      closedChartDensity_pos atlas.bdryCov i hp.2
    have hsq_ne : (√(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdens_pos).ne'
    have hexp_ne : (Real.exp (p 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hsq : (√(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℂ) *
        (√(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℂ) =
        (closedChartDensity atlas.bdryCov i (tailCoord p) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdens_pos.le]
    have hcoord : collarLogCoord atlas i (collarRawParam atlas i p) = p :=
      collarLogCoord_collarRawParam atlas i hp
    change ((1 * closedChartDensity atlas.bdryCov i (tailCoord p) * Real.exp (p 0) : ℝ) : ℂ) *
      (divRho hρ (mulVanishing (conjOnVanishing u) v)).1 (collarRawParam atlas i p) = _
    rw [one_mul, divRho_mulVanishing_conj_of_pos hρ u v hpos]
    dsimp only [v]
    rw [bCollarReconSmooth_apply, bCollarReconFunVal_apply_of_mem atlas i ℓ w hsrc, hcoord,
      radCut0_apply, hrho]
    simp only [neg_neg, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp [hexp_ne, hsq_ne]
    rw [← hsq]
    ring
  · rw [Set.indicator_of_notMem hp, bCollarLocSchwartz_apply,
      bCollarLocFun_apply_of_notMem atlas i (-ℓ) u hp, map_zero, zero_mul]

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
/-- If every interior and log-collar localization of `u ∈ vanishingToInfiniteOrder ρ` vanishes
(for any fixed weight `ℓ : ℝ`), then `u = 0`. -/
theorem eq_zero_of_bLoc_eq_zero (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (ℓ : ℝ) (u : vanishingToInfiniteOrder ρ)
    (hint : ∀ a : Fin atlas.intCount, bIntLocSchwartz hρ atlas a u = 0)
    (hcol : ∀ i : Fin atlas.bdryCov.count, bCollarLocSchwartz hρ atlas i ℓ u = 0) :
    u = 0 := by
  apply Subtype.ext; ext x
  by_cases hpos : 0 < ρ x
  · by_cases hcut1 : radCut1 c x ≠ 0
    · have hge : c.eps / 10 ≤ ρ x := by
        by_contra hlt
        exact hcut1 (radCutVal1_eq_zero_of_le c (le_of_not_ge hlt))
      have hsum := atlas.sum_intCutoff_sq x hge
      have hex : ∃ a : Fin atlas.intCount, atlas.intCutoff a x ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ a : Fin atlas.intCount, (atlas.intCutoff a x) ^ 2 = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by simp [hall a]
        linarith
      rcases hex with ⟨a, ha⟩
      have hxS : x ∈ (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩
          {y : X | 0 < ρ y} :=
        atlas.tsupport_intCutoff_subset a (subset_tsupport _ ha)
      let z := extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a) x
      have hz : z ∈ intChartOpen ρ (atlas.intCenter a) := ⟨x, hxS, rfl⟩
      have hli : (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm z = x :=
        (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).left_inv
          (by rw [extChartAt_source]; exact hxS.1)
      have h0 : bIntLocSchwartz hρ atlas a u z = 0 := by rw [hint a]; rfl
      rw [bIntLocSchwartz_apply, bIntLocFun_apply_of_mem atlas a u hz, hli] at h0
      have hcoeff_ne : ((intWeight atlas a x * √(intBDensity atlas a z) : ℝ) : ℂ) ≠ 0 := by
        refine Complex.ofReal_ne_zero.mpr (mul_ne_zero ?_ ?_)
        · rw [intWeight_apply]; exact mul_ne_zero hcut1 ha
        · exact (Real.sqrt_pos.mpr (intBDensity_pos atlas a hz)).ne'
      exact (mul_eq_zero.mp h0).resolve_left hcoeff_ne
    · push Not at hcut1
      have hcut0 : radCut0 c x ≠ 0 := by
        have hsq := radCut0_sq_add_radCut1_sq c x
        rw [hcut1] at hsq
        intro h0; rw [h0] at hsq; norm_num at hsq
      have hlt4 : ρ x < c.eps / 4 :=
        tsupport_radCut0_subset_collarSub c (subset_tsupport _ hcut0)
      have hcol_mem : x ∈ (c.collarOpens : Set X) := by
        rw [c.collarOpens_eq]; change ρ x < c.eps; linarith [c.eps_pos]
      let y := collarBdryProj c ⟨x, hcol_mem⟩
      have hex : ∃ i : Fin atlas.bdryCov.count, atlas.bdryCov.cutoff i y ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ i : Fin atlas.bdryCov.count, (atlas.bdryCov.cutoff i y) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
        linarith [atlas.bdryCov.sum_cutoff_sq y]
      rcases hex with ⟨i, hi⟩
      have hysrc : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).source :=
        atlas.bdryCov.tsupport_cutoff_subset i (subset_tsupport _ hi)
      have hxsrc : x ∈ collarChartSource atlas i := ⟨hpos, hcol_mem, hysrc⟩
      let p := collarLogCoord atlas i x
      have hp : p ∈ collarLogOpen c atlas i := collarLogCoord_mem_collarLogOpen atlas i hxsrc
      have h0 : bCollarLocSchwartz hρ atlas i ℓ u p = 0 := by rw [hcol i]; rfl
      rw [bCollarLocSchwartz_apply, bCollarLocFun_apply_of_mem atlas i ℓ u hp,
        collarRawParam_collarLogCoord atlas i hxsrc] at h0
      have hhead : p 0 = Real.log (ρ x) := by
        rw [show p = collarLogCoord atlas i x from rfl, collarLogCoord_of_mem atlas i hcol_mem,
          consCoord_zero]
      have htail : tailCoord p =
          chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i) y := by
        rw [show p = collarLogCoord atlas i x from rfl, collarLogCoord_of_mem atlas i hcol_mem,
          tailCoord_consCoord]
      have hsymm : (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm (tailCoord p)
          = y := by
        rw [htail, (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).left_inv hysrc]
      have hcoeff_ne : ((Real.exp (-ℓ * p 0) * radCutVal0 c (Real.exp (p 0)) *
          atlas.bdryCov.cutoff i
            ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm (tailCoord p)) *
          √(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℝ) : ℂ) ≠ 0 := by
        rw [hsymm, hhead, Real.exp_log hpos]
        refine Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hi) ?_)
        · exact (Real.exp_pos _).ne'
        · exact hcut0
        · exact (Real.sqrt_pos.mpr (closedChartDensity_pos atlas.bdryCov i hp.2)).ne'
      exact (mul_eq_zero.mp h0).resolve_left hcoeff_ne
  · exact vanishing_eq_zero_of_rho_eq_zero u (le_antisymm (le_of_not_gt hpos) (hρ.nonneg x))

end CollarInnerIdentities

end Microlocal
