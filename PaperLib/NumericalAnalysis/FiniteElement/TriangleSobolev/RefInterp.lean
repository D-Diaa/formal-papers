module

public import PaperLib.NumericalAnalysis.FiniteElement.TriangleSobolev.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Reference Triangle Morrey Trace, Deny–Lions Approximation, and Local `P_1` Error

Develops continuous Morrey trace representatives on bounded planar Lipschitz domains via
`TauCeti.Wkp.exists_holderEmbeddingL_of_isLipschitzDomainWith`, constructs the reference triangle
nodal evaluation functionals `refTriNodalEval` and `Module.polyFunSubmodule Vec2 1`-reproducing
local `P_1` interpolant `refTriP1InterpL`, proves the constructive 2D Deny–Lions / Bramble–Hilbert
theorem on `refTriOpen` via `TauCeti.eLpNorm_sub_setAverage_le_of_convex`, deduces the reference
triangle `P_1` interpolation error estimate, and proves the shape-regular affine pullback error
estimate on arbitrary triangles `T : Affine.Triangle ℝ Vec2`.

## Main declarations

- Morrey trace & local `P_1` interpolation:
  `PaperLib.FiniteElement.isLipschitzDomainWith_interior_closure_eq`,
  `PaperLib.FiniteElement.exists_wkp2_continuousRepresentativeL_of_isLipschitzDomainWith`,
  `PaperLib.FiniteElement.refTriContRepL`, `PaperLib.FiniteElement.refTriNodalEval`,
  `PaperLib.FiniteElement.triP1InterpAffineMap`, `PaperLib.FiniteElement.triP1InterpFun`,
  `PaperLib.FiniteElement.triP1InterpW1p`, `PaperLib.FiniteElement.refTriP1InterpFun`,
  `PaperLib.FiniteElement.refTriP1InterpL`.
- Reference Deny–Lions & `P_1` error: `PaperLib.FiniteElement.refTriPolyToWkp`,
  `PaperLib.FiniteElement.refTriPolyToWkpLM`,
  `PaperLib.FiniteElement.exists_refTriOpen_poly_approx_const`,
  `PaperLib.FiniteElement.exists_refTriOpen_p1Interp_error_const`.
- Triangle affine pullback error:
  `PaperLib.FiniteElement.exists_triangle_p1Interp_error_const`.

## References
- S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2007, DOI: 10.1007/978-0-387-75934-0.
- J. H. Bramble and S. R. Hilbert, *Estimation of Linear Functionals on Sobolev Spaces with
  Application to Fourier Transforms and Spline Interpolation*, SIAM J. Numer. Anal. 7 (1970),
  DOI: 10.1137/0707006.
- W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991, MR1157815.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal ContDiff InnerProductSpace

open FiniteElement PaperLib.FiniteElement.TaylorHood

namespace PaperLib.FiniteElement

/-! ### 1. Continuous Morrey Trace and Local `P_1` Nodal Interpolation -/

section MorreyAndLocalP1

/-- Every open set `Ω : Opens Vec2` whose `vec2AffineEquivProdL2` image is a uniform
`L`-Lipschitz domain is regular open: `interior (closure (Ω : Set Vec2)) = Ω`. -/
theorem isLipschitzDomainWith_interior_closure_eq {Ω : Opens Vec2} {L : ℝ≥0}
    (hΩ : (vec2AffineEquivProdL2 '' (Ω : Set Vec2)).IsLipschitzDomainWith L) :
    interior (closure (Ω : Set Vec2)) = (Ω : Set Vec2) := by
  let U : Set (WithLp 2 (ℝ × ℝ)) := vec2AffineEquivProdL2 '' (Ω : Set Vec2)
  have hU_reg : interior (closure U) = U := by
    obtain ⟨hUopen, hUchart⟩ := (Set.isLipschitzDomainWith_iff ..).1 hΩ
    refine Subset.antisymm (fun x hx ↦ ?_) hUopen.subset_interior_closure
    by_contra hxU
    have hxfr : x ∈ frontier U := ⟨interior_subset hx, by rwa [hUopen.interior_eq]⟩
    obtain ⟨e, φ, a, b, hex, hchart⟩ := (Set.isLipschitzDomainAtWith_iff ..).1 (hUchart x hxfr)
    let V : Set (WithLp 2 (ℝ × ℝ)) :=
      e ⁻¹' ({z : WithLp 2 (ℝ × ℝ) | z.fst < φ z.snd} ∩ TauCeti.normalCylinder a b)
    have hVopen : IsOpen V :=
      ((isOpen_lt (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst
        (hchart.lipschitzWith.continuous.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd)).inter
        (TauCeti.isOpen_normalCylinder a b)).preimage e.continuous
    have hVdisj : Disjoint V U := Set.disjoint_left.2 fun y hyV hyU ↦
      lt_asymm hyV.1 ((hchart.mem_iff hyV.2).1 hyU)
    have hVcl : Disjoint V (closure U) := hVdisj.closure_right hVopen
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hx)
    set δ : ℝ := min (a / 2) (r / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hchart.toIsLipschitzChart.height_pos) (half_pos hr_pos)
    set p : WithLp 2 (ℝ × ℝ) := e.symm (WithLp.toLp 2 (-δ, (0 : ℝ)))
    have hpV : p ∈ V := by
      simp only [V, mem_preimage, mem_inter_iff, mem_ofPred_eq, p, e.apply_symm_apply,
        TauCeti.mem_normalCylinder, WithLp.toLp_fst, WithLp.toLp_snd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hchart.apply_zero, hδ_pos]
      · linarith [min_le_left (a / 2) (r / 2)]
      · linarith [hchart.toIsLipschitzChart.height_pos]
      · simpa using hchart.toIsLipschitzChart.radius_pos
    have hp_ball : p ∈ Metric.ball x r := by
      rw [Metric.mem_ball, ← e.isometry.dist_eq p x, hex]
      simp only [p, e.apply_symm_apply, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hr_pos.le,
        WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_neg,
        Real.norm_of_nonneg hδ_pos.le, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      exact sq_lt_sq' (by linarith) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos))
    exact Set.disjoint_left.1 hVcl hpV (interior_subset (hr_sub hp_ball))
  have him : vec2AffineEquivProdL2 '' interior (closure (Ω : Set Vec2)) =
      vec2AffineEquivProdL2 '' (Ω : Set Vec2) := by
    have h1 := vec2AffineEquivProdL2.toHomeomorph.image_interior (closure (Ω : Set Vec2))
    have h2 := vec2AffineEquivProdL2.toHomeomorph.image_closure (Ω : Set Vec2)
    change vec2AffineEquivProdL2.toHomeomorph '' interior (closure (Ω : Set Vec2)) = U
    rw [h1, h2]
    exact hU_reg
  exact vec2AffineEquivProdL2.injective.image_injective him

private def wkp2ConjL {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (e : E ≃ₗᵢ[ℝ] E') : (E →L[ℝ] E) →L[ℝ] (E' →L[ℝ] E') :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ (e : E →L[ℝ] E').comp (A.comp (e.symm : E' →L[ℝ] E))
      map_add' := fun A B ↦ by ext x; simp
      map_smul' := fun c A ↦ by ext x; simp }
    1 fun A ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun y ↦ ?_
      change ‖e (A (e.symm y))‖ ≤ ‖A‖ * ‖y‖
      rw [e.norm_map]
      simpa only [e.symm.norm_map] using A.le_opNorm (e.symm y)

private lemma wkp2ConjL_apply {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (e : E ≃ₗᵢ[ℝ] E') (A : E →L[ℝ] E) :
    wkp2ConjL e A = (e : E →L[ℝ] E').comp (A.comp (e.symm : E' →L[ℝ] E)) := rfl

private lemma norm_wkp2ConjL_le {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (e : E ≃ₗᵢ[ℝ] E') : ‖wkp2ConjL e‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma exists_wkp2Transport {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hVU : (V : Set E') = e.symm.toAffineIsometryEquiv ⁻¹' (U : Set E))
    (u : TauCeti.Wkp volume U 2 2) :
    ∃ w : TauCeti.Wkp volume V 2 2,
      (TauCeti.Wkp.value 2 w : E' → ℝ) =ᵐ[volume.restrict (V : Set E')]
        (fun y ↦ TauCeti.Wkp.value 2 u (e.symm y)) ∧
      ‖w‖ ≤ ‖u‖ := by
  let L := wkp2ConjL e
  let hmp : MeasurePreserving e.symm (volume.restrict (V : Set E')) (volume.restrict (U : Set E)) :=
    (show (V : Set E') = e.symm ⁻¹' (U : Set E) from hVU) ▸
      e.symm.measurePreserving.restrict_preimage U.isOpen.measurableSet
  let u₁ : TauCeti.W1p volume U 2 := TauCeti.Wkp.lowerOrder 1 u
  let v₁ : TauCeti.W1p volume V 2 :=
    TauCeti.W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv hVU u₁
  let v₁' : TauCeti.Wkp volume V 2 1 := v₁
  let D : Lp (TauCeti.IteratedGradient E' 1) 2 (volume.restrict (V : Set E')) :=
    L.compLp (Lp.compMeasurePreserving e.symm hmp (TauCeti.Wkp.iteratedGradient 1 u))
  have hD : (D : E' → E' →L[ℝ] E') =ᵐ[volume.restrict (V : Set E')]
      fun y ↦ (e : E →L[ℝ] E').comp
        ((TauCeti.Wkp.iteratedGradient 1 u (e.symm y)).comp (e.symm : E' →L[ℝ] E)) := by
    filter_upwards [L.coeFn_compLp
      (Lp.compMeasurePreserving e.symm hmp (TauCeti.Wkp.iteratedGradient 1 u)),
      Lp.coeFn_compMeasurePreserving (TauCeti.Wkp.iteratedGradient 1 u) hmp] with y hy1 hy2
    rw [show (D : E' → E' →L[ℝ] E') y =
      L ((Lp.compMeasurePreserving e.symm hmp (TauCeti.Wkp.iteratedGradient 1 u)) y) from hy1,
      hy2, Function.comp_apply, wkp2ConjL_apply]
  have hweak0 : TauCeti.HasWeakFDerivOn volume V
      (fun y ↦ TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) (e.symm y))
      (fun y ↦ (TauCeti.Wkp.iteratedGradient 1 u (e.symm y)).comp (e.symm : E' →L[ℝ] E)) :=
    (TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u).comp_continuousLinearEquiv
      e.symm.toContinuousLinearEquiv e.symm.measurePreserving
      ((show (V : Set E') = e.symm ⁻¹' (U : Set E) from hVU) ▸ mapsTo_preimage _ _)
  have hweak1 : TauCeti.HasWeakFDerivOn volume V
      (fun y ↦ e (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) (e.symm y)))
      (fun y ↦ (e : E →L[ℝ] E').comp
        ((TauCeti.Wkp.iteratedGradient 1 u (e.symm y)).comp (e.symm : E' →L[ℝ] E))) :=
    hweak0.clm_comp (e : E →L[ℝ] E')
  have hgrad_ae : (TauCeti.Wkp.iteratedGradient 0 v₁' : E' → E') =ᵐ[volume.restrict (V : Set E')]
      fun y ↦ e (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) (e.symm y)) := by
    rw [TauCeti.Wkp.iteratedGradient_zero v₁']
    filter_upwards [TauCeti.W1p.gradient_compAffineIsometryEquivL_ae
      (p := (2 : ℝ≥0∞)) e.symm.toAffineIsometryEquiv hVU u₁] with y hy
    change (TauCeti.W1p.gradient v₁ : E' → E') y = _
    rw [hy, TauCeti.Wkp.iteratedGradient_zero]
    rfl
  have hweak : TauCeti.HasWeakFDerivOn volume V (TauCeti.Wkp.iteratedGradient 0 v₁') D :=
    (hweak1.congr_ae hgrad_ae.symm).congr_ae_deriv hD.symm
  let w : TauCeti.Wkp volume V 2 2 := TauCeti.Wkp.mk 0 v₁' D hweak
  refine ⟨w, ?_, ?_⟩
  · have hmk : TauCeti.Wkp.value 2 w = TauCeti.Wkp.value 1 v₁' :=
      TauCeti.Wkp.value_mk 0 v₁' D hweak
    rw [hmk, TauCeti.Wkp.value_one v₁']
    filter_upwards [TauCeti.W1p.value_compAffineIsometryEquivL_ae
      (p := (2 : ℝ≥0∞)) e.symm.toAffineIsometryEquiv hVU u₁] with y hy
    rw [hy]
    change TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 u) (e.symm y) =
      TauCeti.Wkp.value 2 u (e.symm y)
    rw [TauCeti.Wkp.value_lowerOrder_one]
  · have hsq := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 w
    have hsqU := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u
    have hlow : TauCeti.Wkp.lowerOrder 1 w = v₁' := TauCeti.Wkp.lowerOrder_mk 0 v₁' D hweak
    have hhigh : TauCeti.Wkp.iteratedGradient 1 w = D :=
      TauCeti.Wkp.iteratedGradient_mk 0 v₁' D hweak
    have h1 : ‖TauCeti.Wkp.lowerOrder 1 w‖ ≤ ‖TauCeti.Wkp.lowerOrder 1 u‖ := by
      rw [hlow]
      exact TauCeti.W1p.norm_compAffineIsometryEquivL_le e.symm.toAffineIsometryEquiv hVU u₁
    have h2 : ‖TauCeti.Wkp.iteratedGradient 1 w‖ ≤ ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
      rw [hhigh]
      refine (L.norm_compLp_le _).trans ?_
      rw [Lp.norm_compMeasurePreserving]
      exact (mul_le_mul_of_nonneg_right (norm_wkp2ConjL_le e) (norm_nonneg _)).trans_eq (one_mul _)
    have hn1 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h1
    have hn2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h2
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by linarith)

private def wkp2TransportAux {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hVU : (V : Set E') = e.symm.toAffineIsometryEquiv ⁻¹' (U : Set E))
    (u : TauCeti.Wkp volume U 2 2) : TauCeti.Wkp volume V 2 2 :=
  (exists_wkp2Transport e hVU u).choose

private lemma value_wkp2TransportAux_ae {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hVU : (V : Set E') = e.symm.toAffineIsometryEquiv ⁻¹' (U : Set E))
    (u : TauCeti.Wkp volume U 2 2) :
    (TauCeti.Wkp.value 2 (wkp2TransportAux e hVU u) : E' → ℝ) =ᵐ[volume.restrict (V : Set E')]
      fun y ↦ TauCeti.Wkp.value 2 u (e.symm y) :=
  (exists_wkp2Transport e hVU u).choose_spec.1

private lemma norm_wkp2TransportAux_le {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hVU : (V : Set E') = e.symm.toAffineIsometryEquiv ⁻¹' (U : Set E))
    (u : TauCeti.Wkp volume U 2 2) :
    ‖wkp2TransportAux e hVU u‖ ≤ ‖u‖ :=
  (exists_wkp2Transport e hVU u).choose_spec.2

private def wkp2TransportL {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hVU : (V : Set E') = e.symm.toAffineIsometryEquiv ⁻¹' (U : Set E)) :
    TauCeti.Wkp volume U 2 2 →L[ℝ] TauCeti.Wkp volume V 2 2 :=
  let hmp : MeasurePreserving e.symm (volume.restrict (V : Set E')) (volume.restrict (U : Set E)) :=
    (show (V : Set E') = e.symm ⁻¹' (U : Set E) from hVU) ▸
      e.symm.measurePreserving.restrict_preimage U.isOpen.measurableSet
  LinearMap.mkContinuous
    { toFun := wkp2TransportAux e hVU
      map_add' := fun u₁ u₂ ↦ by
        apply TauCeti.Wkp.ext 2; apply Lp.ext
        rw [TauCeti.Wkp.value_add]
        filter_upwards [value_wkp2TransportAux_ae e hVU (u₁ + u₂),
          value_wkp2TransportAux_ae e hVU u₁, value_wkp2TransportAux_ae e hVU u₂,
          Lp.coeFn_add (TauCeti.Wkp.value 2 (wkp2TransportAux e hVU u₁))
            (TauCeti.Wkp.value 2 (wkp2TransportAux e hVU u₂)),
          hmp.quasiMeasurePreserving.ae (Lp.coeFn_add (TauCeti.Wkp.value 2 u₁)
            (TauCeti.Wkp.value 2 u₂))] with y h12 h1 h2 haddL haddR
        rw [h12, haddL, Pi.add_apply, h1, h2, TauCeti.Wkp.value_add, haddR, Pi.add_apply]
      map_smul' := fun c u ↦ by
        apply TauCeti.Wkp.ext 2; apply Lp.ext
        simp only [RingHom.id_apply]
        rw [TauCeti.Wkp.value_smul]
        filter_upwards [value_wkp2TransportAux_ae e hVU (c • u),
          value_wkp2TransportAux_ae e hVU u,
          Lp.coeFn_smul c (TauCeti.Wkp.value 2 (wkp2TransportAux e hVU u)),
          hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c (TauCeti.Wkp.value 2 u))]
          with y hcu hu hsmL hsmR
        rw [hcu, hsmL, Pi.smul_apply, hu, TauCeti.Wkp.value_smul, hsmR, Pi.smul_apply] }
    1 fun u ↦ (norm_wkp2TransportAux_le e hVU u).trans_eq (one_mul _).symm

/-- **Continuous Morrey representative operator on bounded planar Lipschitz domains**: for any
bounded open set `Ω : Opens Vec2` whose `vec2AffineEquivProdL2` image is `L`-Lipschitz, every
`u ∈ W^{2,2}(Ω)` admits a unique continuous representative on `closure Ω` depending boundedly and
linearly on `u`. -/
theorem exists_wkp2_continuousRepresentativeL_of_isLipschitzDomainWith {Ω : Opens Vec2} {L : ℝ≥0}
    (hΩ : (vec2AffineEquivProdL2 '' (Ω : Set Vec2)).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set Vec2)) :
    ∃ T : TauCeti.Wkp volume Ω 2 2 →L[ℝ] (closure (Ω : Set Vec2) →ᵇ ℝ),
      ∀ u : TauCeti.Wkp volume Ω 2 2, ∀ᵐ x ∂volume, ∀ hx : x ∈ Ω,
        T u ⟨x, subset_closure hx⟩ = TauCeti.Wkp.value 2 u x := by
  let e := vec2LinearIsometryEquivProdL2
  let V : Opens (WithLp 2 (ℝ × ℝ)) :=
    ⟨e '' (Ω : Set Vec2), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hV_eq : (V : Set (WithLp 2 (ℝ × ℝ))) = vec2AffineEquivProdL2 '' (Ω : Set Vec2) := by
    ext y; simp [V, e, vec2AffineEquivProdL2_def]
  have hV_lip : (V : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L := hV_eq ▸ hΩ
  have hV_bdd : Bornology.IsBounded (V : Set (WithLp 2 (ℝ × ℝ))) :=
    e.isometry.lipschitzWith.isBounded_image hb
  have hVU : (V : Set (WithLp 2 (ℝ × ℝ))) = e.symm.toAffineIsometryEquiv ⁻¹' (Ω : Set Vec2) := by
    ext y
    change y ∈ e '' (Ω : Set Vec2) ↔ e.symm y ∈ (Ω : Set Vec2)
    rw [mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, e.symm_apply_apply],
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  have hkp : (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ≥0) < (2 : ℕ) * (2 : ℝ≥0) := by
    have hfr : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
      rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    rw [hfr]; norm_num
  obtain ⟨H, hH_ae⟩ := @TauCeti.Wkp.exists_holderEmbeddingL_of_isLipschitzDomainWith
    ℝ _ _ _ _ _ V L (2 : ℝ≥0) ⟨by norm_num⟩ 2 hkp hV_lip hV_bdd
  have he_cl : ∀ x : closure (Ω : Set Vec2), e x.1 ∈ closure (V : Set (WithLp 2 (ℝ × ℝ))) :=
    fun x ↦ by
      have hcl : e '' closure (Ω : Set Vec2) = closure (V : Set (WithLp 2 (ℝ × ℝ))) :=
        e.toHomeomorph.image_closure (Ω : Set Vec2)
      rw [← hcl]; exact mem_image_of_mem e x.2
  let eCl : C(closure (Ω : Set Vec2), closure (V : Set (WithLp 2 (ℝ × ℝ)))) :=
    ⟨fun x ↦ ⟨e x.1, he_cl x⟩, (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let pull : (closure (V : Set (WithLp 2 (ℝ × ℝ))) →ᵇ ℝ) →L[ℝ] (closure (Ω : Set Vec2) →ᵇ ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun (f : closure (V : Set (WithLp 2 (ℝ × ℝ))) →ᵇ ℝ) ↦ f.compContinuous eCl
        map_add' := fun f₁ f₂ ↦ by ext x; rfl
        map_smul' := fun c f ↦ by ext x; rfl }
      1 fun (f : closure (V : Set (WithLp 2 (ℝ × ℝ))) →ᵇ ℝ) ↦ by
        rw [one_mul]; exact BoundedContinuousFunction.norm_compContinuous_le f eCl
  let toBCF : TauCeti.HolderSpace
      (1 - Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) / ((2 : ℕ) * (2 : ℝ≥0)))
      (closure (V : Set (WithLp 2 (ℝ × ℝ)))) ℝ →L[ℝ]
      (closure (V : Set (WithLp 2 (ℝ × ℝ))) →ᵇ ℝ) :=
    TauCeti.HolderSpace.toBoundedContinuousFunctionCLM
  let tr : TauCeti.Wkp volume Ω 2 2 →L[ℝ] TauCeti.Wkp volume V 2 2 :=
    wkp2TransportL e hVU
  let T : TauCeti.Wkp volume Ω 2 2 →L[ℝ] (closure (Ω : Set Vec2) →ᵇ ℝ) :=
    (pull.comp toBCF).comp (H.comp tr)
  refine ⟨T, fun u ↦ ?_⟩
  have h1 : ∀ᵐ x ∂volume, ∀ hx : e x ∈ V,
      H (tr u) ⟨e x, subset_closure hx⟩ = TauCeti.Wkp.value 2 (tr u) (e x) :=
    e.measurePreserving.quasiMeasurePreserving.ae (hH_ae (tr u))
  have h2 : ∀ᵐ x ∂volume, ∀ _ : x ∈ Ω,
      TauCeti.Wkp.value 2 (tr u) (e x) = TauCeti.Wkp.value 2 u x := by
    have htr : tr u = wkp2TransportAux e hVU u := by
      dsimp only [tr, wkp2TransportL]
      rw [LinearMap.mkContinuous_apply]
      rfl
    have hv := (ae_restrict_iff' V.isOpen.measurableSet).mp (value_wkp2TransportAux_ae e hVU u)
    have hv' := e.measurePreserving.quasiMeasurePreserving.ae hv
    filter_upwards [hv'] with x hx hxΩ
    have hexV : e x ∈ V := mem_image_of_mem e hxΩ
    rw [htr]
    simpa only [e.symm_apply_apply] using hx hexV
  filter_upwards [h1, h2] with x hx1 hx2 hxΩ
  have hexV : e x ∈ V := mem_image_of_mem e hxΩ
  have hTapp : T u ⟨x, subset_closure hxΩ⟩ = H (tr u) ⟨e x, subset_closure hexV⟩ := by
    dsimp only [T]
    change pull (toBCF ((H.comp tr) u)) ⟨x, subset_closure hxΩ⟩ = _
    simp only [pull, toBCF, eCl, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, BoundedContinuousFunction.compContinuous_apply,
      ContinuousMap.coe_mk, TauCeti.HolderSpace.toBoundedContinuousFunctionCLM_apply,
      TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
    rfl
  rw [hTapp, hx1 hexV, hx2 hxΩ]

/-- Continuous Morrey representative operator `W^{2,2}(\widehat{T}^\circ) →L[ℝ]
C(\overline{\widehat{T}})` on the open reference triangle `refTriOpen`. -/
def refTriContRepL :
    TauCeti.Wkp volume refTriOpen 2 2 →L[ℝ] (closure (refTriOpen : Set Vec2) →ᵇ ℝ) :=
  (exists_wkp2_continuousRepresentativeL_of_isLipschitzDomainWith
    exists_isLipschitzDomainWith_refTriOpen.choose_spec isBounded_refTriOpen).choose

theorem refTriContRepL_def :
    refTriContRepL =
      (exists_wkp2_continuousRepresentativeL_of_isLipschitzDomainWith
        exists_isLipschitzDomainWith_refTriOpen.choose_spec isBounded_refTriOpen).choose := by rfl

theorem refTriContRepL_ae (w : TauCeti.Wkp volume refTriOpen 2 2) :
    ∀ᵐ x ∂volume, ∀ hx : x ∈ refTriOpen,
      refTriContRepL w ⟨x, subset_closure hx⟩ = TauCeti.Wkp.value 2 w x :=
  (exists_wkp2_continuousRepresentativeL_of_isLipschitzDomainWith
    exists_isLipschitzDomainWith_refTriOpen.choose_spec isBounded_refTriOpen).choose_spec w

theorem refTriContRepL_eq_of_ae_eq (w : TauCeti.Wkp volume refTriOpen 2 2) {f : Vec2 → ℝ}
    (hf : ContinuousOn f (closure (refTriOpen : Set Vec2)))
    (hae : (TauCeti.Wkp.value 2 w : Vec2 → ℝ) =ᵐ[volume.restrict (refTriOpen : Set Vec2)] f)
    {x : Vec2} (hx : x ∈ closure (refTriOpen : Set Vec2)) :
    refTriContRepL w ⟨x, hx⟩ = f x := by
  let g : closure (refTriOpen : Set Vec2) → ℝ := fun y ↦ f y.1
  have hg : Continuous g := hf.domRestrict
  have hae' : ∀ᵐ z ∂volume, ∀ hz : z ∈ refTriOpen,
      refTriContRepL w ⟨z, subset_closure hz⟩ = g ⟨z, subset_closure hz⟩ := by
    have hval := (ae_restrict_iff' isOpen_refTriOpen.measurableSet).mp hae
    filter_upwards [refTriContRepL_ae w, hval] with z h1 h2 hz
    exact (h1 hz).trans (h2 hz)
  exact congrArg (fun h ↦ h ⟨x, hx⟩)
    (IsOpen.ext_closure_of_ae_eq (μ := volume) isOpen_refTriOpen
      (refTriContRepL w).continuous hg hae')

/-- Each vertex of `refTriangle2D` lies in `closure (refTriOpen : Set Vec2)`. -/
theorem refTriangle2D_point_mem_closure (i : Fin 3) :
    refTriangle2D.points i ∈ closure (refTriOpen : Set Vec2) := by
  rw [closure_refTriOpen]
  exact refTriangle2D.point_mem_closedInterior i

/-- Vertex nodal evaluation functional `w ↦ w̃(v_i)` on `W^{2,2}(\widehat{T}^\circ)`. -/
def refTriNodalEval (i : Fin 3) : TauCeti.Wkp volume refTriOpen 2 2 →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ
    (⟨refTriangle2D.points i, refTriangle2D_point_mem_closure i⟩ :
      closure (refTriOpen : Set Vec2))).comp refTriContRepL

theorem refTriNodalEval_def (i : Fin 3) :
    refTriNodalEval i = (BoundedContinuousFunction.evalCLM ℝ
      (⟨refTriangle2D.points i, refTriangle2D_point_mem_closure i⟩ :
        closure (refTriOpen : Set Vec2))).comp refTriContRepL := by rfl

/-- Pointwise evaluation formula for `refTriNodalEval`. -/
theorem refTriNodalEval_apply (i : Fin 3) (w : TauCeti.Wkp volume refTriOpen 2 2) :
    refTriNodalEval i w =
      refTriContRepL w ⟨refTriangle2D.points i, refTriangle2D_point_mem_closure i⟩ := by rfl

theorem refTriNodalEval_eq_of_ae_eq (w : TauCeti.Wkp volume refTriOpen 2 2) {f : Vec2 → ℝ}
    (hf : ContinuousOn f refTriangle2D.closedInterior)
    (hae : (TauCeti.Wkp.value 2 w : Vec2 → ℝ) =ᵐ[volume.restrict (refTriOpen : Set Vec2)] f)
    (i : Fin 3) :
    refTriNodalEval i w = f (refTriangle2D.points i) :=
  refTriContRepL_eq_of_ae_eq w (closure_refTriOpen.symm ▸ hf) hae
    (refTriangle2D_point_mem_closure i)

private lemma contDiff_affineMap_vec2 (f : Vec2 →ᵃ[ℝ] ℝ) : ContDiff ℝ (⊤ : ℕ∞) f := by
  have h : (f : Vec2 → ℝ) = fun x ↦ f 0 + f.linear.toContinuousLinearMap x := by
    ext x
    have hv := f.map_vadd (0 : Vec2) x
    rw [vadd_eq_add, add_zero] at hv
    rw [hv, add_comm]
    rfl
  rw [h]
  exact contDiff_const.add f.linear.toContinuousLinearMap.contDiff

/-- Every affine functional `f : Vec2 →ᵃ[ℝ] ℝ` belongs to `Module.polyFunSubmodule Vec2 1`. -/
theorem affineMap_mem_polyFunSubmodule_one (f : Vec2 →ᵃ[ℝ] ℝ) :
    (f : Vec2 → ℝ) ∈ Module.polyFunSubmodule Vec2 1 := by
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  let c₀ : ℝ := f 0
  let a₀ : ℝ := f.linear (EuclideanSpace.single 0 1)
  let a₁ : ℝ := f.linear (EuclideanSpace.single 1 1)
  let P : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C c₀ + MvPolynomial.C a₀ * MvPolynomial.X 0 + MvPolynomial.C a₁ * MvPolynomial.X 1
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    fun i ↦ (MvPolynomial.totalDegree_X i).le
  have hP : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_add _ _).trans <| max_le ?_ ?_
    · refine (MvPolynomial.totalDegree_add _ _).trans <| max_le ?_ ?_
      · rw [MvPolynomial.totalDegree_C]; exact zero_le_one
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX 0)
    · exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX 1)
  refine ⟨P, hP, fun x ↦ ?_⟩
  have hx : x = x 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      x 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext j; fin_cases j <;> simp
  have hf : f x = c₀ + f.linear x := by
    have hv := f.map_vadd (0 : Vec2) x
    rw [vadd_eq_add, add_zero] at hv
    rw [hv, add_comm]; rfl
  rw [hf]
  conv_lhs => rw [hx, map_add, map_smul, map_smul]
  simp only [P, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, smul_eq_mul]
  change c₀ + (x 0 * a₀ + x 1 * a₁) = c₀ + a₀ * x.ofLp 0 + a₁ * x.ofLp 1
  ring

/-- Local `P_1` nodal interpolant on a planar triangle `T` as an affine map `Vec2 →ᵃ[ℝ] ℝ`. -/
def triP1InterpAffineMap (T : Affine.Triangle ℝ Vec2) (v : Vec2 → ℝ) : Vec2 →ᵃ[ℝ] ℝ :=
  ∑ i : Fin 3, v (T.points i) • barycentricCoord T i

private lemma affineMap_sum_apply_vec2 {ι : Type*} (s : Finset ι) (f : ι → (Vec2 →ᵃ[ℝ] ℝ))
    (x : Vec2) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Local `P_1` nodal interpolant `I_T v(x) = ∑ i, v(T_i) λ_i(x)` on a planar triangle `T`. -/
def triP1InterpFun (T : Affine.Triangle ℝ Vec2) (v : Vec2 → ℝ) (x : Vec2) : ℝ :=
  ∑ i : Fin 3, v (T.points i) * barycentricCoord T i x

theorem triP1InterpFun_def (T : Affine.Triangle ℝ Vec2) (v : Vec2 → ℝ) (x : Vec2) :
    triP1InterpFun T v x = ∑ i : Fin 3, v (T.points i) * barycentricCoord T i x := by rfl

@[simp, grind =]
theorem triP1InterpFun_apply (T : Affine.Triangle ℝ Vec2) (v : Vec2 → ℝ) (x : Vec2) :
    triP1InterpFun T v x = ∑ i : Fin 3, v (T.points i) * barycentricCoord T i x := by rfl

theorem triP1InterpFun_eq_affineMap (T : Affine.Triangle ℝ Vec2) (v : Vec2 → ℝ) (x : Vec2) :
    triP1InterpFun T v x = triP1InterpAffineMap T v x := by
  rw [triP1InterpFun_def, triP1InterpAffineMap, affineMap_sum_apply_vec2]; rfl

/-- `triP1InterpFun T v` agrees with `v` at every vertex `T.points j`. -/
theorem triP1InterpFun_apply_vertex (T : Affine.Triangle ℝ Vec2) (v : Vec2 → ℝ) (j : Fin 3) :
    triP1InterpFun T v (T.points j) = v (T.points j) := by
  simp [triP1InterpFun_apply, barycentricCoord_apply_vertex]

theorem triP1InterpFun_mem_polyFunSubmodule (T : Affine.Triangle ℝ Vec2) (v : Vec2 → ℝ) :
    triP1InterpFun T v ∈ Module.polyFunSubmodule Vec2 1 := by
  have heq : triP1InterpFun T v = (triP1InterpAffineMap T v : Vec2 → ℝ) :=
    funext (triP1InterpFun_eq_affineMap T v)
  rw [heq]
  exact affineMap_mem_polyFunSubmodule_one (triP1InterpAffineMap T v)

theorem contDiff_triP1InterpFun (T : Affine.Triangle ℝ Vec2) (v : Vec2 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (triP1InterpFun T v) := by
  have heq : triP1InterpFun T v = (triP1InterpAffineMap T v : Vec2 → ℝ) :=
    funext (triP1InterpFun_eq_affineMap T v)
  rw [heq]
  exact contDiff_affineMap_vec2 _

theorem continuous_triP1InterpFun (T : Affine.Triangle ℝ Vec2) (v : Vec2 → ℝ) :
    Continuous (triP1InterpFun T v) :=
  (contDiff_triP1InterpFun T v).continuous

private lemma principalNode_one_mem_points (T : Affine.Triangle ℝ Vec2)
    (α : MvPolynomial.PrincipalLattice 2 1) :
    ∃ i : Fin 3, T.principalNode α = T.points i := by
  have hsum : α.1 0 + α.1 1 + MvPolynomial.barycentricSlack α = 1 := by
    have hs := MvPolynomial.sum_add_barycentricSlack α
    rwa [Fin.sum_univ_two] at hs
  have hw0 : Affine.Simplex.principalWeights 2 1 α (Fin.castSucc 0) = (α.1 0 : ℝ) := by
    simpa using Affine.Simplex.principalWeights_castSucc_of_pos (d := 2) (k := 1) one_pos α 0
  have hw1 : Affine.Simplex.principalWeights 2 1 α (Fin.castSucc 1) = (α.1 1 : ℝ) := by
    simpa using Affine.Simplex.principalWeights_castSucc_of_pos (d := 2) (k := 1) one_pos α 1
  have hw2 : Affine.Simplex.principalWeights 2 1 α (Fin.last 2) =
      (MvPolynomial.barycentricSlack α : ℝ) := by
    simpa using Affine.Simplex.principalWeights_last_of_pos (d := 2) (k := 1) one_pos α
  have hnode : T.principalNode α =
      (α.1 0 : ℝ) • T.points 0 + (α.1 1 : ℝ) • T.points 1 +
        (MvPolynomial.barycentricSlack α : ℝ) • T.points 2 := by
    rw [T.principalNode_eq_sum_smul α, Fin.sum_univ_castSucc, Fin.sum_univ_two]
    change Affine.Simplex.principalWeights 2 1 α (Fin.castSucc 0) • T.points 0 +
        Affine.Simplex.principalWeights 2 1 α (Fin.castSucc 1) • T.points 1 +
        Affine.Simplex.principalWeights 2 1 α (Fin.last 2) • T.points 2 = _
    rw [hw0, hw1, hw2]
  have hle0 : α.1 0 ≤ 1 := by omega
  have hle1 : α.1 1 ≤ 1 := by omega
  interval_cases α.1 0 <;> interval_cases α.1 1
  · have hbs : MvPolynomial.barycentricSlack α = 1 := by omega
    refine ⟨2, ?_⟩; simp [hnode, hbs]
  · have hbs : MvPolynomial.barycentricSlack α = 0 := by omega
    refine ⟨1, ?_⟩; simp [hnode, hbs]
  · have hbs : MvPolynomial.barycentricSlack α = 0 := by omega
    refine ⟨0, ?_⟩; simp [hnode, hbs]
  · omega

theorem triP1InterpFun_of_mem_polyFunSubmodule (T : Affine.Triangle ℝ Vec2) {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 1) :
    triP1InterpFun T q = q := by
  have hsub : q - triP1InterpFun T q ∈ Module.polyFunSubmodule Vec2 1 :=
    Submodule.sub_mem _ hq (triP1InterpFun_mem_polyFunSubmodule T q)
  have hzero : ∀ α : MvPolynomial.PrincipalLattice 2 1,
      (q - triP1InterpFun T q) (T.principalNode α) = 0 := fun α ↦ by
    obtain ⟨i, hi⟩ := principalNode_one_mem_points T α
    rw [hi, Pi.sub_apply, triP1InterpFun_apply_vertex, sub_self]
  exact (sub_eq_zero.mp (T.eq_zero_of_forall_apply_euclidean_principalNode_eq_zero hsub hzero)).symm

private lemma polyFunSubmodule_one_eq_affineMap {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 1) :
    ∃ f : Vec2 →ᵃ[ℝ] ℝ, ∀ x, q x = f x := by
  refine ⟨triP1InterpAffineMap refTriangle2D q, fun x ↦ ?_⟩
  rw [← triP1InterpFun_eq_affineMap, triP1InterpFun_of_mem_polyFunSubmodule refTriangle2D hq]

private lemma contDiff_of_mem_polyFunSubmodule_one {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 1) : ContDiff ℝ (⊤ : ℕ∞) q := by
  obtain ⟨f, hf⟩ := polyFunSubmodule_one_eq_affineMap hq
  have heq : q = (f : Vec2 → ℝ) := funext hf
  rw [heq]
  exact contDiff_affineMap_vec2 f

/-- Along any edge `segment ℝ (T.points i₁) (T.points i₂)`, `triP1InterpFun T v` depends only on
the endpoint values `v (T.points i₁)` and `v (T.points i₂)`. -/
theorem triP1InterpFun_lineMap (T : Affine.Triangle ℝ Vec2) (v : Vec2 → ℝ) (i₁ i₂ : Fin 3)
    (t : ℝ) :
    triP1InterpFun T v (AffineMap.lineMap (T.points i₁) (T.points i₂) t) =
      (1 - t) * v (T.points i₁) + t * v (T.points i₂) := by
  rw [triP1InterpFun_eq_affineMap, AffineMap.apply_lineMap, ← triP1InterpFun_eq_affineMap,
    ← triP1InterpFun_eq_affineMap, triP1InterpFun_apply_vertex, triP1InterpFun_apply_vertex,
    AffineMap.lineMap_apply_module]
  ring

theorem triP1InterpFun_eq_of_mem_shared_edge {T₁ T₂ : Affine.Triangle ℝ Vec2} (v : Vec2 → ℝ)
    {i₁ i₂ j₁ j₂ : Fin 3} (h1 : T₁.points i₁ = T₂.points j₁) (h2 : T₁.points i₂ = T₂.points j₂)
    {x : Vec2} (hx : x ∈ segment ℝ (T₁.points i₁) (T₁.points i₂)) :
    triP1InterpFun T₁ v x = triP1InterpFun T₂ v x := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  rw [triP1InterpFun_lineMap, h1, h2, triP1InterpFun_lineMap]

/-- Canonical `W^{1,2}(T^\circ)` element associated with `triP1InterpFun T v`. -/
def triP1InterpW1p (T : Affine.Triangle ℝ Vec2) (v : Vec2 → ℝ) :
    TauCeti.Wkp volume (triInteriorOpen T) 2 1 :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := triInteriorOpen T) (p := 2) 1 isOpen_univ
    ((contDiff_triP1InterpFun T v).of_le (by simp)).contDiffOn T.isCompact_closedInterior
    (by rw [coe_triInteriorOpen]; exact interior_subset) (subset_univ _)).choose

theorem value_triP1InterpW1p_ae (T : Affine.Triangle ℝ Vec2) (v : Vec2 → ℝ) :
    (TauCeti.Wkp.value 1 (triP1InterpW1p T v) : Vec2 → ℝ) =ᵐ[
      volume.restrict (triInteriorOpen T : Set Vec2)] triP1InterpFun T v :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := triInteriorOpen T) (p := 2) 1 isOpen_univ
    ((contDiff_triP1InterpFun T v).of_le (by simp)).contDiffOn T.isCompact_closedInterior
    (by rw [coe_triInteriorOpen]; exact interior_subset) (subset_univ _)).choose_spec

/-- Canonical `W^{1,2}(\widehat{T}^\circ)` element of the `i`-th barycentric coordinate of
`refTriangle2D`. -/
def refTriBarycentricW1p (i : Fin 3) : TauCeti.Wkp volume refTriOpen 2 1 :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := refTriOpen) (p := 2) 1 isOpen_univ
    ((contDiff_affineMap_vec2 (barycentricCoord refTriangle2D i)).of_le (by simp)).contDiffOn
    isBounded_refTriOpen.isCompact_closure subset_closure (subset_univ _)).choose

theorem value_refTriBarycentricW1p_ae (i : Fin 3) :
    (TauCeti.Wkp.value 1 (refTriBarycentricW1p i) : Vec2 → ℝ) =ᵐ[
      volume.restrict (refTriOpen : Set Vec2)] barycentricCoord refTriangle2D i :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := refTriOpen) (p := 2) 1 isOpen_univ
    ((contDiff_affineMap_vec2 (barycentricCoord refTriangle2D i)).of_le (by simp)).contDiffOn
    isBounded_refTriOpen.isCompact_closure subset_closure (subset_univ _)).choose_spec

/-- Pointwise local `P_1` nodal interpolant on the reference triangle from `W^{2,2}` Morrey traces.
-/
def refTriP1InterpFun (w : TauCeti.Wkp volume refTriOpen 2 2) (x : Vec2) : ℝ :=
  ∑ i : Fin 3, refTriNodalEval i w * barycentricCoord refTriangle2D i x

theorem refTriP1InterpFun_def (w : TauCeti.Wkp volume refTriOpen 2 2) (x : Vec2) :
    refTriP1InterpFun w x =
      ∑ i : Fin 3, refTriNodalEval i w * barycentricCoord refTriangle2D i x := by rfl

theorem refTriP1InterpFun_eq_of_ae_eq (w : TauCeti.Wkp volume refTriOpen 2 2) {f : Vec2 → ℝ}
    (hf : ContinuousOn f refTriangle2D.closedInterior)
    (hae : (TauCeti.Wkp.value 2 w : Vec2 → ℝ) =ᵐ[volume.restrict (refTriOpen : Set Vec2)] f) :
    refTriP1InterpFun w = triP1InterpFun refTriangle2D f := by
  ext x
  simp only [refTriP1InterpFun_def, triP1InterpFun_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [refTriNodalEval_eq_of_ae_eq w hf hae i]

/-- Bounded linear local `P_1` interpolation operator `W^{2,2}(\widehat{T}^\circ) →L[ℝ]
W^{1,2}(\widehat{T}^\circ)` reproducing `Module.polyFunSubmodule Vec2 1`. -/
def refTriP1InterpL :
    TauCeti.Wkp volume refTriOpen 2 2 →L[ℝ] TauCeti.Wkp volume refTriOpen 2 1 :=
  ∑ i : Fin 3, (refTriNodalEval i).smulRight (refTriBarycentricW1p i)

theorem refTriP1InterpL_def :
    refTriP1InterpL = ∑ i : Fin 3, (refTriNodalEval i).smulRight (refTriBarycentricW1p i) := by
  rfl

theorem value_refTriP1InterpL_ae (w : TauCeti.Wkp volume refTriOpen 2 2) :
    (TauCeti.Wkp.value 1 (refTriP1InterpL w) : Vec2 → ℝ) =ᵐ[
      volume.restrict (refTriOpen : Set Vec2)] refTriP1InterpFun w := by
  rw [refTriP1InterpL_def, sum_apply]
  filter_upwards [TauCeti.Wkp.value_finsetSum_ae 1 Finset.univ
      (fun i : Fin 3 ↦ (refTriNodalEval i).smulRight (refTriBarycentricW1p i) w),
    ae_all_iff.2 fun i : Fin 3 ↦ Lp.coeFn_smul (refTriNodalEval i w)
      (TauCeti.Wkp.value 1 (refTriBarycentricW1p i)),
    ae_all_iff.2 fun i : Fin 3 ↦ value_refTriBarycentricW1p_ae i] with x hsum hsmul hbary
  rw [hsum, refTriP1InterpFun_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change TauCeti.Wkp.value 1 (refTriNodalEval i w • refTriBarycentricW1p i) x = _
  rw [TauCeti.Wkp.value_smul, hsmul i, Pi.smul_apply, smul_eq_mul, hbary i]

/-- Exact reproduction of `Module.polyFunSubmodule Vec2 1` by `refTriP1InterpL`. -/
theorem refTriP1InterpL_of_mem_polyFunSubmodule (w : TauCeti.Wkp volume refTriOpen 2 2)
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 1)
    (hw : (TauCeti.Wkp.value 2 w : Vec2 → ℝ) =ᵐ[volume.restrict (refTriOpen : Set Vec2)] q) :
    refTriP1InterpL w = TauCeti.Wkp.lowerOrder 1 w := by
  apply TauCeti.Wkp.ext 1; apply Lp.ext
  have hcont : ContinuousOn q refTriangle2D.closedInterior :=
    (continuous_of_mem_polyFunSubmodule hq).continuousOn
  have hfun : refTriP1InterpFun w = q := by
    rw [refTriP1InterpFun_eq_of_ae_eq w hcont hw]
    exact triP1InterpFun_of_mem_polyFunSubmodule refTriangle2D hq
  filter_upwards [value_refTriP1InterpL_ae w, hw] with x h1 h2
  rw [h1, hfun, ← TauCeti.Wkp.value_succ 1 w, h2]

end MorreyAndLocalP1

/-! ### 2. Constructive 2D Deny–Lions / Bramble–Hilbert and Reference `P_1` Error -/

section RefDenyLions

/-- Canonical embedding of `Module.polyFunSubmodule Vec2 1` into `W^{m,2}(\widehat{T}^\circ)`. -/
def refTriPolyToWkp (m : ℕ) (q : Module.polyFunSubmodule Vec2 1) :
    TauCeti.Wkp volume refTriOpen 2 m :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := refTriOpen) (p := 2) m isOpen_univ
    ((contDiff_of_mem_polyFunSubmodule_one q.2).of_le (by simp)).contDiffOn
    isBounded_refTriOpen.isCompact_closure subset_closure (subset_univ _)).choose

theorem value_refTriPolyToWkp_ae (m : ℕ) (q : Module.polyFunSubmodule Vec2 1) :
    (TauCeti.Wkp.value m (refTriPolyToWkp m q) : Vec2 → ℝ) =ᵐ[
      volume.restrict (refTriOpen : Set Vec2)] q.1 :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := refTriOpen) (p := 2) m isOpen_univ
    ((contDiff_of_mem_polyFunSubmodule_one q.2).of_le (by simp)).contDiffOn
    isBounded_refTriOpen.isCompact_closure subset_closure (subset_univ _)).choose_spec

@[simp, grind =]
theorem refTriPolyToWkp_add (m : ℕ) (q₁ q₂ : Module.polyFunSubmodule Vec2 1) :
    refTriPolyToWkp m (q₁ + q₂) = refTriPolyToWkp m q₁ + refTriPolyToWkp m q₂ := by
  apply TauCeti.Wkp.ext m; apply Lp.ext; rw [TauCeti.Wkp.value_add]
  filter_upwards [value_refTriPolyToWkp_ae m (q₁ + q₂), value_refTriPolyToWkp_ae m q₁,
    value_refTriPolyToWkp_ae m q₂,
    Lp.coeFn_add (TauCeti.Wkp.value m (refTriPolyToWkp m q₁))
      (TauCeti.Wkp.value m (refTriPolyToWkp m q₂))] with x h12 h1 h2 hadd
  rw [h12, hadd, Pi.add_apply, h1, h2]; rfl

@[simp, grind =]
theorem refTriPolyToWkp_smul (m : ℕ) (c : ℝ) (q : Module.polyFunSubmodule Vec2 1) :
    refTriPolyToWkp m (c • q) = c • refTriPolyToWkp m q := by
  apply TauCeti.Wkp.ext m; apply Lp.ext; rw [TauCeti.Wkp.value_smul]
  filter_upwards [value_refTriPolyToWkp_ae m (c • q), value_refTriPolyToWkp_ae m q,
    Lp.coeFn_smul c (TauCeti.Wkp.value m (refTriPolyToWkp m q))] with x hcq hq hsmul
  rw [hcq, hsmul, Pi.smul_apply, hq]; rfl

/-- Linear embedding `Module.polyFunSubmodule Vec2 1 →ₗ[ℝ] W^{m,2}(\widehat{T}^\circ)`. -/
def refTriPolyToWkpLM (m : ℕ) :
    Module.polyFunSubmodule Vec2 1 →ₗ[ℝ] TauCeti.Wkp volume refTriOpen 2 m where
  toFun := refTriPolyToWkp m
  map_add' := refTriPolyToWkp_add m
  map_smul' := refTriPolyToWkp_smul m

@[simp, grind =]
theorem refTriPolyToWkpLM_apply (m : ℕ) (q : Module.polyFunSubmodule Vec2 1) :
    refTriPolyToWkpLM m q = refTriPolyToWkp m q := by rfl

private theorem polyFunSubmodule_one_eq_zero_of_ae_zero_refTriOpen
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 1)
    (hae : q =ᵐ[volume.restrict (refTriOpen : Set Vec2)] 0) : q = 0 := by
  have hae' : ∀ᵐ x ∂volume, ∀ _ : x ∈ refTriOpen, q x = (0 : Vec2 → ℝ) x :=
    (ae_restrict_iff' isOpen_refTriOpen.measurableSet).mp hae
  have hcl : (fun y : closure (refTriOpen : Set Vec2) ↦ q y.1) = fun _ ↦ 0 :=
    IsOpen.ext_closure_of_ae_eq (μ := volume) isOpen_refTriOpen
      (continuous_of_mem_polyFunSubmodule hq).continuousOn.domRestrict continuous_const hae'
  have hzero : ∀ i : Fin 3, q (refTriangle2D.points i) = 0 := fun i ↦
    congrArg (fun h ↦ h ⟨refTriangle2D.points i, refTriangle2D_point_mem_closure i⟩) hcl
  rw [← triP1InterpFun_of_mem_polyFunSubmodule refTriangle2D hq]
  ext x
  simp [triP1InterpFun_apply, hzero]

private lemma iteratedFDeriv_two_affine_eq_zero (f : Vec2 →ᵃ[ℝ] ℝ) (x : Vec2) :
    iteratedFDeriv ℝ 2 (f : Vec2 → ℝ) x = 0 := by
  have h1 : fderiv ℝ (f : Vec2 → ℝ) = fun _ ↦ f.linear.toContinuousLinearMap := by
    ext y v
    have hfun : (f : Vec2 → ℝ) = fun z ↦ f 0 + f.linear.toContinuousLinearMap z := by
      ext z
      have hz := f.map_vadd (0 : Vec2) z
      rw [vadd_eq_add, add_zero] at hz
      rw [hz, add_comm]; rfl
    have hfun' : (f : Vec2 → ℝ) = (fun _ ↦ f 0) + (f.linear.toContinuousLinearMap : Vec2 → ℝ) :=
      hfun
    rw [hfun']
    have hd := (hasFDerivAt_const (f 0) y).add f.linear.toContinuousLinearMap.hasFDerivAt
    simp only [zero_add] at hd
    rw [hd.fderiv]
  change iteratedFDeriv ℝ (1 + 1) (f : Vec2 → ℝ) x = 0
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, h1]
  have hz : iteratedFDeriv ℝ 1 (fun _ : Vec2 ↦ f.linear.toContinuousLinearMap) x = 0 := by
    ext v; rw [iteratedFDeriv_one_apply, fderiv_const_apply]; simp
  rw [hz]
  exact LinearIsometryEquiv.map_zero _

private theorem exists_refTriOpen_poly_approx_const_smooth :
    ∃ C > 0, ∀ (f : Vec2 → ℝ), ContDiffOn ℝ 2 f refTriOpen →
      (∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i f) 2 (volume.restrict (refTriOpen : Set Vec2))) →
      ∃ q : Module.polyFunSubmodule Vec2 1, ∀ k ≤ 2,
        lpNorm (iteratedFDeriv ℝ k (fun x ↦ f x - q.1 x)) 2
            (volume.restrict (refTriOpen : Set Vec2)) ≤
          C * lpNorm (iteratedFDeriv ℝ 2 f) 2 (volume.restrict (refTriOpen : Set Vec2)) := by
  let Cpw : ℝ := volume.real (Metric.ball (0 : Vec2) 1) *
    Metric.diam (refTriOpen : Set Vec2) ^ (Module.finrank ℝ Vec2 + 1) /
    volume.real (refTriOpen : Set Vec2)
  have hCpw_nn : 0 ≤ Cpw := by positivity
  let C : ℝ := max 1 (max Cpw (Cpw ^ 2))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun f hf hmem ↦ ?_⟩
  have hvol_ne0 : volume (refTriOpen : Set Vec2) ≠ 0 := by
    rw [volume_refTriOpen]; norm_num
  have hvol_fin : volume (refTriOpen : Set Vec2) ≠ ⊤ := by
    rw [volume_refTriOpen]; exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict (refTriOpen : Set Vec2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol_fin.lt_top⟩
  let A₁ : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ Vec2) ℝ :=
    ⨍ x in (refTriOpen : Set Vec2), iteratedFDeriv ℝ 1 f x ∂volume
  let ℓ₁ : Vec2 →L[ℝ] ℝ := continuousMultilinearCurryFin1 ℝ Vec2 ℝ A₁
  have hℓ₁_fderiv : ∀ x : Vec2, iteratedFDeriv ℝ 1 (ℓ₁ : Vec2 → ℝ) x = A₁ := fun x ↦ by
    ext v
    rw [iteratedFDeriv_one_apply, ℓ₁.fderiv]
    change (continuousMultilinearCurryFin1 ℝ Vec2 ℝ A₁) (v 0) = A₁ v
    rw [continuousMultilinearCurryFin1_apply]
    have hv : Fin.snoc 0 (v 0) = v := by
      ext i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      rfl
    rw [hv]
  let g : Vec2 → ℝ := fun x ↦ f x - ℓ₁ x
  let c₀ : ℝ := ⨍ x in (refTriOpen : Set Vec2), g x ∂volume
  let qAff : Vec2 →ᵃ[ℝ] ℝ := ℓ₁.toLinearMap.toAffineMap + AffineMap.const ℝ Vec2 c₀
  let q : Module.polyFunSubmodule Vec2 1 := ⟨qAff, affineMap_mem_polyFunSubmodule_one qAff⟩
  have hf1 : ContDiffOn ℝ 1 f refTriOpen := hf.of_le (by norm_num)
  have hℓ₁_cd : ContDiff ℝ (⊤ : ℕ∞) (ℓ₁ : Vec2 → ℝ) := ℓ₁.contDiff
  have hg_cd : ContDiffOn ℝ 1 g refTriOpen := hf1.sub (hℓ₁_cd.of_le (by simp)).contDiffOn
  have hD1_cd : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 1 f) refTriOpen := fun x hx ↦
    ((hf.contDiffAt (isOpen_refTriOpen.mem_nhds hx)).iteratedFDeriv_right
      (by norm_num)).contDiffWithinAt
  have hPW1 := TauCeti.eLpNorm_sub_setAverage_le_of_convex (μ := volume)
    convex_refTriOpen isBounded_refTriOpen hD1_cd subset_rfl
    hvol_ne0 one_le_two (by norm_num)
  have hg1_ae : iteratedFDeriv ℝ 1 g =ᵐ[volume.restrict (refTriOpen : Set Vec2)]
      fun x ↦ iteratedFDeriv ℝ 1 f x - A₁ := by
    filter_upwards [ae_restrict_mem isOpen_refTriOpen.measurableSet] with x hx
    rw [show iteratedFDeriv ℝ 1 g x = iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 (ℓ₁ : Vec2 → ℝ) x
      from iteratedFDeriv_sub_apply (hf1.contDiffAt (isOpen_refTriOpen.mem_nhds hx))
        (hℓ₁_cd.of_le (by simp)).contDiffAt, hℓ₁_fderiv x]
  have hPW1_norm : eLpNorm (fderiv ℝ (iteratedFDeriv ℝ 1 f)) 2
        (volume.restrict (refTriOpen : Set Vec2)) =
      eLpNorm (iteratedFDeriv ℝ 2 f) 2 (volume.restrict (refTriOpen : Set Vec2)) :=
    eLpNorm_congr_norm_ae
      ((hD1_cd.continuousOn_fderiv_of_isOpen isOpen_refTriOpen le_rfl).aestronglyMeasurable
        isOpen_refTriOpen.measurableSet)
      ((ContinuousOn.continuousOn_iteratedFDeriv hf isOpen_refTriOpen le_rfl).aestronglyMeasurable
        isOpen_refTriOpen.measurableSet)
      (Filter.Eventually.of_forall fun _ ↦ norm_fderiv_iteratedFDeriv)
  have hD2_nn : 0 ≤ lpNorm (iteratedFDeriv ℝ 2 f) 2 (volume.restrict (refTriOpen : Set Vec2)) :=
    ENNReal.toReal_nonneg
  have hg1_lp : lpNorm (iteratedFDeriv ℝ 1 g) 2 (volume.restrict (refTriOpen : Set Vec2)) ≤
      Cpw * lpNorm (iteratedFDeriv ℝ 2 f) 2 (volume.restrict (refTriOpen : Set Vec2)) := by
    have he : eLpNorm (iteratedFDeriv ℝ 1 g) 2 (volume.restrict (refTriOpen : Set Vec2)) ≤
        ENNReal.ofReal Cpw *
          eLpNorm (iteratedFDeriv ℝ 2 f) 2 (volume.restrict (refTriOpen : Set Vec2)) := by
      rw [eLpNorm_congr_ae hg1_ae, ← hPW1_norm]; exact hPW1
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hmem 2 le_rfl).eLpNorm_ne_top) he
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCpw_nn] at htr
    exact htr
  have hg1_mem : MemLp (iteratedFDeriv ℝ 1 g) 2 (volume.restrict (refTriOpen : Set Vec2)) := by
    have hℓ1_mem : MemLp (iteratedFDeriv ℝ 1 (ℓ₁ : Vec2 → ℝ)) 2
        (volume.restrict (refTriOpen : Set Vec2)) :=
      ContinuousOn.memLp_restrict_of_subset_isCompact
        (hℓ₁_cd.continuous_iteratedFDeriv (m := 1) (by simp)).continuousOn
        isBounded_refTriOpen.isCompact_closure isOpen_refTriOpen.measurableSet subset_closure 2
    have hae : iteratedFDeriv ℝ 1 g =ᵐ[volume.restrict (refTriOpen : Set Vec2)]
        fun x ↦ iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 (ℓ₁ : Vec2 → ℝ) x := by
      filter_upwards [ae_restrict_mem isOpen_refTriOpen.measurableSet] with x hx
      exact iteratedFDeriv_sub_apply (hf1.contDiffAt (isOpen_refTriOpen.mem_nhds hx))
        (hℓ₁_cd.of_le (by simp)).contDiffAt
    exact ((hmem 1 (by decide)).sub hℓ1_mem).ae_eq hae.symm
  have hPW0 := TauCeti.eLpNorm_sub_setAverage_le_of_convex (μ := volume)
    convex_refTriOpen isBounded_refTriOpen hg_cd subset_rfl
    hvol_ne0 one_le_two (by norm_num)
  have hsub_eq : (fun x ↦ f x - q.1 x) = fun x ↦ g x - c₀ := by
    ext x
    change f x - (ℓ₁ x + c₀) = (f x - ℓ₁ x) - c₀
    ring
  have hfq0_norm : eLpNorm (iteratedFDeriv ℝ 0 (fun x ↦ f x - q.1 x)) 2
        (volume.restrict (refTriOpen : Set Vec2)) =
      eLpNorm (fun x ↦ g x - c₀) 2 (volume.restrict (refTriOpen : Set Vec2)) := by
    refine eLpNorm_congr_norm_ae ?_ ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact (ContinuousOn.continuousOn_iteratedFDeriv
        (hf1.sub ((contDiff_of_mem_polyFunSubmodule_one q.2).of_le (by simp)).contDiffOn)
        isOpen_refTriOpen (by simp)).aestronglyMeasurable isOpen_refTriOpen.measurableSet
    · exact ((hg_cd.continuousOn.sub continuousOn_const).aestronglyMeasurable
        isOpen_refTriOpen.measurableSet)
    · rw [norm_iteratedFDeriv_zero, congrFun hsub_eq x]
  have hfderiv_g : eLpNorm (fderiv ℝ g) 2 (volume.restrict (refTriOpen : Set Vec2)) =
      eLpNorm (iteratedFDeriv ℝ 1 g) 2 (volume.restrict (refTriOpen : Set Vec2)) := by
    have hcont_d1 :=
      (ContinuousOn.continuousOn_iteratedFDeriv hg_cd isOpen_refTriOpen le_rfl).aestronglyMeasurable
        (μ := volume) isOpen_refTriOpen.measurableSet
    exact eLpNorm_congr_norm_ae
      ((hg_cd.continuousOn_fderiv_of_isOpen isOpen_refTriOpen le_rfl).aestronglyMeasurable
        isOpen_refTriOpen.measurableSet) hcont_d1
      (Filter.Eventually.of_forall fun x ↦ (norm_iteratedFDeriv_one (f := g) (x := x)).symm)
  have hfq0_lp : lpNorm (iteratedFDeriv ℝ 0 (fun x ↦ f x - q.1 x)) 2
        (volume.restrict (refTriOpen : Set Vec2)) ≤
      Cpw ^ 2 * lpNorm (iteratedFDeriv ℝ 2 f) 2 (volume.restrict (refTriOpen : Set Vec2)) := by
    have he : eLpNorm (iteratedFDeriv ℝ 0 (fun x ↦ f x - q.1 x)) 2
          (volume.restrict (refTriOpen : Set Vec2)) ≤
        ENNReal.ofReal Cpw *
          eLpNorm (iteratedFDeriv ℝ 1 g) 2 (volume.restrict (refTriOpen : Set Vec2)) := by
      rw [hfq0_norm, ← hfderiv_g]; exact hPW0
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg1_mem.eLpNorm_ne_top) he
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCpw_nn] at htr
    calc lpNorm (iteratedFDeriv ℝ 0 (fun x ↦ f x - q.1 x)) 2
          (volume.restrict (refTriOpen : Set Vec2))
        ≤ Cpw * lpNorm (iteratedFDeriv ℝ 1 g) 2 (volume.restrict (refTriOpen : Set Vec2)) := htr
      _ ≤ Cpw * (Cpw * lpNorm (iteratedFDeriv ℝ 2 f) 2
            (volume.restrict (refTriOpen : Set Vec2))) := mul_le_mul_of_nonneg_left hg1_lp hCpw_nn
      _ = Cpw ^ 2 * lpNorm (iteratedFDeriv ℝ 2 f) 2
            (volume.restrict (refTriOpen : Set Vec2)) := by ring
  refine ⟨q, fun k hk ↦ ?_⟩
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q.1 := contDiff_affineMap_vec2 qAff
  have hfk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hfk with rfl | rfl | rfl
  · exact hfq0_lp.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hD2_nn)
  · have hfq1_ae : iteratedFDeriv ℝ 1 (fun x ↦ f x - q.1 x) =ᵐ[
        volume.restrict (refTriOpen : Set Vec2)] iteratedFDeriv ℝ 1 g := by
      filter_upwards [ae_restrict_mem isOpen_refTriOpen.measurableSet] with _ _
      rw [hsub_eq]
      ext v
      rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
        fderiv_sub_const (f := g) (c := c₀)]
    rw [lpNorm_congr_ae hfq1_ae]
    exact hg1_lp.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hD2_nn)
  · have hfq2_ae : iteratedFDeriv ℝ 2 (fun x ↦ f x - q.1 x) =ᵐ[
        volume.restrict (refTriOpen : Set Vec2)] iteratedFDeriv ℝ 2 f := by
      filter_upwards [ae_restrict_mem isOpen_refTriOpen.measurableSet] with x hx
      rw [show iteratedFDeriv ℝ 2 (fun x ↦ f x - q.1 x) x =
          iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 q.1 x from
        iteratedFDeriv_sub_apply (hf.contDiffAt (isOpen_refTriOpen.mem_nhds hx))
          (hq_cd.of_le (by simp)).contDiffAt,
        show iteratedFDeriv ℝ 2 q.1 x = 0 from iteratedFDeriv_two_affine_eq_zero qAff x, sub_zero]
    rw [lpNorm_congr_ae hfq2_ae]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) _) hD2_nn

/-- **2D Deny–Lions / Bramble–Hilbert lemma on `refTriOpen`**: every
`w ∈ W^{2,2}(\widehat{T}^\circ)` admits an affine approximation `q ∈ Module.polyFunSubmodule Vec2 1`
such that `|w - q|_{H^k} ≤ C · |w|_{H^2}` for `k = 0, 1, 2`. -/
theorem exists_refTriOpen_poly_approx_const :
    ∃ C > 0, ∀ w : TauCeti.Wkp volume refTriOpen 2 2,
      ∃ q : Module.polyFunSubmodule Vec2 1,
        ∀ k (hk : k ≤ 2),
          sobolevSeminorm refTriOpen k 2 hk (w - refTriPolyToWkp 2 q) ≤
            C * sobolevSeminorm refTriOpen 2 2 le_rfl w := by
  obtain ⟨C, hC, hsmooth⟩ := exists_refTriOpen_poly_approx_const_smooth
  refine ⟨C, hC, fun w ↦ ?_⟩
  obtain ⟨v, f, hf, hvf, hvlim⟩ := TauCeti.Wkp.exists_contDiffOn_approximation
    (mu := volume) (Omega := refTriOpen) (p := 2) (by norm_num) 2 w
  have hq_step : ∀ j, ∃ q : Module.polyFunSubmodule Vec2 1, ∀ k (hk : k ≤ 2),
      sobolevSeminorm refTriOpen k 2 hk (v j - refTriPolyToWkp 2 q) ≤
        C * sobolevSeminorm refTriOpen 2 2 le_rfl (v j) := by
    intro j
    have hfj : ContDiffOn ℝ 2 (f j) refTriOpen := (hf j).of_le (by simp)
    have hmemj : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i (f j)) 2
        (volume.restrict (refTriOpen : Set Vec2)) :=
      fun i hi ↦ TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 (v j) hfj (hvf j) i hi
    obtain ⟨qj, hqj⟩ := hsmooth (f j) hfj hmemj
    refine ⟨qj, fun k hk ↦ ?_⟩
    have hsub_cd : ContDiffOn ℝ 2 (fun x ↦ f j x - qj.1 x) refTriOpen :=
      hfj.sub ((contDiff_of_mem_polyFunSubmodule_one qj.2).of_le (by simp)).contDiffOn
    have hsub_ae : (TauCeti.Wkp.value 2 (v j - refTriPolyToWkp 2 qj) : Vec2 → ℝ) =ᵐ[
        volume.restrict (refTriOpen : Set Vec2)] (fun x ↦ f j x - qj.1 x) := by
      have hs : TauCeti.Wkp.value 2 (v j - refTriPolyToWkp 2 qj) =
          TauCeti.Wkp.value 2 (v j) - TauCeti.Wkp.value 2 (refTriPolyToWkp 2 qj) := by
        simpa only [← TauCeti.Wkp.valueL_apply] using
          map_sub (TauCeti.Wkp.valueL 2) (v j) (refTriPolyToWkp 2 qj)
      rw [hs]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value 2 (v j))
          (TauCeti.Wkp.value 2 (refTriPolyToWkp 2 qj)),
        hvf j, value_refTriPolyToWkp_ae 2 qj] with x hx h1 h2
      rw [hx, Pi.sub_apply, h1, h2]
    rw [sobolevSeminorm_of_contDiffOn refTriOpen k 2 hk (v j - refTriPolyToWkp 2 qj)
        hsub_cd hsub_ae,
      sobolevSeminorm_of_contDiffOn refTriOpen 2 2 le_rfl (v j) hfj (hvf j)]
    exact hqj k hk
  choose qseq hqseq using hq_step
  let emb := refTriPolyToWkpLM 2
  let valMap : Module.polyFunSubmodule Vec2 1 →ₗ[ℝ]
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (refTriOpen : Set Vec2)) :=
    (TauCeti.Wkp.valueL (mu := volume) (Omega := refTriOpen) (p := 2) 2).toLinearMap.comp emb
  have hval_inj : Function.Injective valMap := fun q₁ q₂ h ↦ by
    have h1 := value_refTriPolyToWkp_ae 2 q₁
    have h2 := value_refTriPolyToWkp_ae 2 q₂
    have h' : TauCeti.Wkp.value 2 (refTriPolyToWkp 2 q₁) =
        TauCeti.Wkp.value 2 (refTriPolyToWkp 2 q₂) := by
      have h0 : (TauCeti.Wkp.valueL (mu := volume) (Omega := refTriOpen) (p := 2) 2)
          (refTriPolyToWkp 2 q₁) = (TauCeti.Wkp.valueL 2) (refTriPolyToWkp 2 q₂) := h
      rwa [TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply] at h0
    have hae : (q₁.1 - q₂.1) =ᵐ[volume.restrict (refTriOpen : Set Vec2)] 0 := by
      filter_upwards [h1, h2] with x hx1 hx2
      have hpt := congrFun (congrArg (fun z : Lp ℝ 2 (volume.restrict (refTriOpen : Set Vec2)) ↦
        (z : Vec2 → ℝ)) h') x
      rw [Pi.sub_apply, Pi.zero_apply, ← hx1, ← hx2, hpt, sub_self]
    exact Subtype.ext (sub_eq_zero.mp
      (polyFunSubmodule_one_eq_zero_of_ae_zero_refTriOpen (Submodule.sub_mem _ q₁.2 q₂.2) hae))
  let eVal : Module.polyFunSubmodule Vec2 1 ≃ₗ[ℝ] LinearMap.range valMap :=
    LinearEquiv.ofInjective valMap hval_inj
  have hfd_range : FiniteDimensional ℝ (LinearMap.range valMap) :=
    LinearMap.finiteDimensional_range valMap
  let L : LinearMap.range valMap →L[ℝ] TauCeti.Wkp volume refTriOpen 2 2 :=
    (emb.comp eVal.symm.toLinearMap).toContinuousLinearMap
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto v hvlim).subset_closedBall 0
  have hM : ∀ j, ‖v j‖ ≤ R := fun j ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨j, rfl⟩
  let B : ℝ := (1 + C) * max R 0
  have hy_mem : ∀ j, eVal (qseq j) ∈ Metric.closedBall (0 : LinearMap.range valMap) B := fun j ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_y : ‖eVal (qseq j)‖ =
        sobolevSeminorm refTriOpen 0 2 (Nat.zero_le 2) (emb (qseq j)) := by
      rw [sobolevSeminorm_zero_order]
      change ‖(TauCeti.Wkp.valueL 2) (emb (qseq j))‖ = ‖TauCeti.Wkp.value 2 (emb (qseq j))‖
      rw [TauCeti.Wkp.valueL_apply]
    have htri : sobolevSeminorm refTriOpen 0 2 (Nat.zero_le 2) (emb (qseq j)) ≤
        sobolevSeminorm refTriOpen 0 2 (Nat.zero_le 2) (v j) +
        sobolevSeminorm refTriOpen 0 2 (Nat.zero_le 2) (v j - emb (qseq j)) := by
      have heq : emb (qseq j) = v j + -(v j - emb (qseq j)) := by abel
      calc sobolevSeminorm refTriOpen 0 2 (Nat.zero_le 2) (emb (qseq j))
          = sobolevSeminorm refTriOpen 0 2 (Nat.zero_le 2) (v j + -(v j - emb (qseq j))) :=
            congrArg _ heq
        _ ≤ sobolevSeminorm refTriOpen 0 2 (Nat.zero_le 2) (v j) +
              sobolevSeminorm refTriOpen 0 2 (Nat.zero_le 2) (-(v j - emb (qseq j))) :=
            sobolevSeminorm_add_le _ _ _ _ _ _
        _ = sobolevSeminorm refTriOpen 0 2 (Nat.zero_le 2) (v j) +
              sobolevSeminorm refTriOpen 0 2 (Nat.zero_le 2) (v j - emb (qseq j)) := by
            rw [sobolevSeminorm_neg]
    have hv_le : ‖v j‖ ≤ max R 0 := (hM j).trans (le_max_left _ _)
    rw [hnorm_y]
    calc sobolevSeminorm refTriOpen 0 2 (Nat.zero_le 2) (emb (qseq j))
        ≤ sobolevSeminorm refTriOpen 0 2 (Nat.zero_le 2) (v j) +
            sobolevSeminorm refTriOpen 0 2 (Nat.zero_le 2) (v j - emb (qseq j)) := htri
      _ ≤ ‖v j‖ + C * sobolevSeminorm refTriOpen 2 2 le_rfl (v j) :=
          add_le_add (sobolevSeminorm_le_norm refTriOpen 0 2 (Nat.zero_le 2) (v j))
            (hqseq j 0 (Nat.zero_le 2))
      _ ≤ ‖v j‖ + C * ‖v j‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_left
            (sobolevSeminorm_le_norm refTriOpen 2 2 le_rfl (v j)) hC.le) _
      _ = (1 + C) * ‖v j‖ := by ring
      _ ≤ (1 + C) * max R 0 := by gcongr
  obtain ⟨y₀, _, φ, hφ_mono, hy_lim⟩ :=
    (isCompact_closedBall (0 : LinearMap.range valMap) B).tendsto_subseq hy_mem
  let q₀ : Module.polyFunSubmodule Vec2 1 := eVal.symm y₀
  have hLq_lim : Filter.Tendsto (fun j ↦ emb (qseq (φ j))) Filter.atTop (nhds (emb q₀)) := by
    have hL : Filter.Tendsto (fun j ↦ L (eVal (qseq (φ j)))) Filter.atTop (nhds (L y₀)) :=
      (L.continuous.tendsto y₀).comp hy_lim
    have hfun : (fun j ↦ L (eVal (qseq (φ j)))) = fun j ↦ emb (qseq (φ j)) := by
      ext j; simp [L]
    have hpt : L y₀ = emb q₀ := by simp [L, q₀]
    rwa [hfun, hpt] at hL
  refine ⟨q₀, fun k hk ↦ ?_⟩
  have hdiff_lim : Filter.Tendsto (fun j ↦ v (φ j) - emb (qseq (φ j))) Filter.atTop
      (nhds (w - emb q₀)) :=
    (hvlim.comp hφ_mono.tendsto_atTop).sub hLq_lim
  have htL := ((continuous_sobolevSeminorm refTriOpen k 2 hk).tendsto (w - emb q₀)).comp hdiff_lim
  have htR : Filter.Tendsto (fun j ↦ C * sobolevSeminorm refTriOpen 2 2 le_rfl (v (φ j)))
      Filter.atTop (nhds (C * sobolevSeminorm refTriOpen 2 2 le_rfl w)) :=
    tendsto_const_nhds.mul
      (((continuous_sobolevSeminorm refTriOpen 2 2 le_rfl).tendsto w).comp
        (hvlim.comp hφ_mono.tendsto_atTop))
  exact le_of_tendsto_of_tendsto htL htR (Filter.Eventually.of_forall fun j ↦ hqseq (φ j) k hk)

/-- **Reference triangle `P_1` interpolation error**: there exists `C > 0` such that for all
`w ∈ W^{2,2}(\widehat{T}^\circ)`, `‖Wkp.lowerOrder 1 w - refTriP1InterpL w‖ ≤ C · |w|_{H^2}`
and hence `|Wkp.lowerOrder 1 w - refTriP1InterpL w|_{H^k} ≤ C · |w|_{H^2}` for `k = 0, 1`. -/
theorem exists_refTriOpen_p1Interp_error_const :
    ∃ C > 0, ∀ w : TauCeti.Wkp volume refTriOpen 2 2,
      ‖TauCeti.Wkp.lowerOrder 1 w - refTriP1InterpL w‖ ≤
        C * sobolevSeminorm refTriOpen 2 2 le_rfl w ∧
      ∀ k (hk : k ≤ 1),
        sobolevSeminorm refTriOpen k 1 hk (TauCeti.Wkp.lowerOrder 1 w - refTriP1InterpL w) ≤
          C * sobolevSeminorm refTriOpen 2 2 le_rfl w := by
  obtain ⟨Cdl, hCdl, hdl⟩ := exists_refTriOpen_poly_approx_const
  let ι : TauCeti.Wkp volume refTriOpen 2 2 →L[ℝ] TauCeti.Wkp volume refTriOpen 2 1 :=
    lowerOrderNL refTriOpen (by decide : 1 ≤ 2)
  let diffL : TauCeti.Wkp volume refTriOpen 2 2 →L[ℝ] TauCeti.Wkp volume refTriOpen 2 1 :=
    ι - refTriP1InterpL
  let C : ℝ := (‖diffL‖ + 1) * Real.sqrt (Cdl ^ 2 + Cdl ^ 2 + 1)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun w ↦ ?_⟩
  obtain ⟨q, hq⟩ := hdl w
  let qw := refTriPolyToWkp 2 q
  have hrepro : refTriP1InterpL qw = TauCeti.Wkp.lowerOrder 1 qw :=
    refTriP1InterpL_of_mem_polyFunSubmodule qw q.2 (value_refTriPolyToWkp_ae 2 q)
  have hι_eq : ∀ u : TauCeti.Wkp volume refTriOpen 2 2, ι u = TauCeti.Wkp.lowerOrder 1 u :=
    fun u ↦ TauCeti.Wkp.ext 1 (by
      dsimp only [ι]
      rw [← lowerOrderN_def]
      exact (value_lowerOrderN refTriOpen (by decide : 1 ≤ 2) u).trans (TauCeti.Wkp.value_succ 1 u))
  have hdiff_eq : TauCeti.Wkp.lowerOrder 1 w - refTriP1InterpL w = diffL (w - qw) := by
    rw [← hι_eq w]
    change ι w - refTriP1InterpL w = ι (w - qw) - refTriP1InterpL (w - qw)
    rw [map_sub, map_sub, hι_eq qw, hrepro]
    abel
  have hq2_zero : sobolevSeminorm refTriOpen 2 2 le_rfl qw = 0 := by
    obtain ⟨fAff, hfAff⟩ := polyFunSubmodule_one_eq_affineMap q.2
    have hq_cd : ContDiffOn ℝ 2 q.1 refTriOpen :=
      ((contDiff_of_mem_polyFunSubmodule_one q.2).of_le (by simp)).contDiffOn
    rw [sobolevSeminorm_of_contDiffOn refTriOpen 2 2 le_rfl qw hq_cd (value_refTriPolyToWkp_ae 2 q)]
    have hq_eq : q.1 = (fAff : Vec2 → ℝ) := funext hfAff
    have hae0 : iteratedFDeriv ℝ 2 q.1 =ᵐ[volume.restrict (refTriOpen : Set Vec2)] 0 :=
      Filter.Eventually.of_forall fun x ↦ by
        rw [hq_eq, iteratedFDeriv_two_affine_eq_zero fAff x]; rfl
    rw [lpNorm_congr_ae hae0, lpNorm, eLpNorm_zero, ENNReal.toReal_zero]
  have hwq2 : sobolevSeminorm refTriOpen 2 2 le_rfl (w - qw) =
      sobolevSeminorm refTriOpen 2 2 le_rfl w := by
    have hle1 : sobolevSeminorm refTriOpen 2 2 le_rfl (w - qw) ≤
        sobolevSeminorm refTriOpen 2 2 le_rfl w := by
      rw [sub_eq_add_neg]
      have h := sobolevSeminorm_add_le refTriOpen 2 2 le_rfl w (-qw)
      rw [sobolevSeminorm_neg, hq2_zero, add_zero] at h
      exact h
    have hle2 : sobolevSeminorm refTriOpen 2 2 le_rfl w ≤
        sobolevSeminorm refTriOpen 2 2 le_rfl (w - qw) := by
      have h := sobolevSeminorm_add_le refTriOpen 2 2 le_rfl (w - qw) qw
      rw [sub_add_cancel, hq2_zero, add_zero] at h
      exact h
    exact le_antisymm hle1 hle2
  have hnorm_sq : ‖w - qw‖ ^ 2 ≤
      (Real.sqrt (Cdl ^ 2 + Cdl ^ 2 + 1) * sobolevSeminorm refTriOpen 2 2 le_rfl w) ^ 2 := by
    rw [norm_sq_eq_sum_sobolevSeminorm_sq refTriOpen 2 (w - qw), Fin.sum_univ_three,
      mul_pow, Real.sq_sqrt (by positivity)]
    have h0 := hq 0 (by decide)
    have h1 := hq 1 (by decide)
    change (sobolevSeminorm refTriOpen 0 2 (by decide) (w - qw)) ^ 2 +
      (sobolevSeminorm refTriOpen 1 2 (by decide) (w - qw)) ^ 2 +
      (sobolevSeminorm refTriOpen 2 2 (by decide) (w - qw)) ^ 2 ≤ _
    rw [hwq2]
    have hs0 : (sobolevSeminorm refTriOpen 0 2 (by decide) (w - qw)) ^ 2 ≤
        (Cdl * sobolevSeminorm refTriOpen 2 2 le_rfl w) ^ 2 :=
      pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _) h0 2
    have hs1 : (sobolevSeminorm refTriOpen 1 2 (by decide) (w - qw)) ^ 2 ≤
        (Cdl * sobolevSeminorm refTriOpen 2 2 le_rfl w) ^ 2 :=
      pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _) h1 2
    nlinarith
  have hnorm_le : ‖w - qw‖ ≤
      Real.sqrt (Cdl ^ 2 + Cdl ^ 2 + 1) * sobolevSeminorm refTriOpen 2 2 le_rfl w :=
    le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (Real.sqrt_nonneg _) (sobolevSeminorm_nonneg _ _ _ _ _)) hnorm_sq
  have hmain : ‖TauCeti.Wkp.lowerOrder 1 w - refTriP1InterpL w‖ ≤
      C * sobolevSeminorm refTriOpen 2 2 le_rfl w := by
    rw [hdiff_eq]
    calc ‖diffL (w - qw)‖ ≤ ‖diffL‖ * ‖w - qw‖ := diffL.le_opNorm _
      _ ≤ (‖diffL‖ + 1) * ‖w - qw‖ := by gcongr; linarith
      _ ≤ (‖diffL‖ + 1) * (Real.sqrt (Cdl ^ 2 + Cdl ^ 2 + 1) *
            sobolevSeminorm refTriOpen 2 2 le_rfl w) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = C * sobolevSeminorm refTriOpen 2 2 le_rfl w := by ring
  refine ⟨hmain, fun k hk ↦ (sobolevSeminorm_le_norm refTriOpen k 1 hk _).trans hmain⟩

end RefDenyLions

/-! ### 3. Triangle Affine Pullback Error Under Shape Regularity -/

section TriangleAffineError

/-- **Shape-regular local `P_1` triangle interpolation error**: for every `σ`-shape-regular
triangle `T`, `|u - I_T u|_{H^k(T^\circ)} ≤ C(σ) · (diam T)^{2 - k} · |u|_{H^2(T^\circ)}`
for `k = 0, 1`, with `C(σ)` independent of `T` and `u`. -/
theorem exists_triangle_p1Interp_error_const (σ : ℝ) :
    ∃ C > 0, ∀ (T : Affine.Triangle ℝ Vec2), IsShapeRegularTriangle σ T →
      ∀ (u : TauCeti.Wkp volume (triInteriorOpen T) 2 2)
        {uCont : Vec2 → ℝ}, ContinuousOn uCont T.closedInterior →
        (TauCeti.Wkp.value 2 u : Vec2 → ℝ) =ᵐ[
          volume.restrict (triInteriorOpen T : Set Vec2)] uCont →
        ∀ (k : ℕ) (hkm : k ≤ 1),
          sobolevSeminorm (triInteriorOpen T) k 1 hkm
            (TauCeti.Wkp.lowerOrder 1 u - triP1InterpW1p T uCont) ≤
            C * (Metric.diam T.closedInterior) ^ (2 - k) *
              sobolevSeminorm (triInteriorOpen T) 2 2 le_rfl u := by
  obtain ⟨Cref, hCref, href⟩ := exists_refTriOpen_p1Interp_error_const
  let C : ℝ := 2 * max 1 σ * Cref
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun T hσ u uCont huCont hu_ae k hkm ↦ ?_⟩
  obtain ⟨hσ_pos, _⟩ := (isShapeRegularTriangle_iff).mp hσ
  have hd_pos : 0 < Metric.diam T.closedInterior := TriangleSobolev.diam_closedInterior_pos T
  have hvol_pos : 0 < 2 * volume.real T.closedInterior := by
    linarith [TriangleSobolev.volume_real_closedInterior_pos T]
  obtain ⟨w, hw_ae, hfwd_w, _⟩ := exists_pullback_triangle_Wkp_of_isShapeRegular T hσ 2 u
  obtain ⟨wdiff, hwdiff_ae, _, hrev_diff⟩ :=
    exists_pullback_triangle_Wkp_of_isShapeRegular T hσ 1
      (TauCeti.Wkp.lowerOrder 1 u - triP1InterpW1p T uCont)
  have hfun : ∀ x, triangleLinearEquiv T x + T.points 0 = triangleAffineEquiv T x := fun x ↦ by
    rw [triangleAffineEquiv_apply, add_comm]
  have hUV : (refTriOpen : Set Vec2) =
      (fun x ↦ triangleLinearEquiv T x + T.points 0) ⁻¹' (triInteriorOpen T : Set Vec2) := by
    have hEq : (fun x ↦ triangleLinearEquiv T x + T.points 0) = triangleAffineEquiv T := funext hfun
    rw [hEq, coe_triInteriorOpen, preimage_triangleAffineEquiv_interior]
  have hqmp := qmp_affine_restrict (triangleLinearEquiv T) (T.points 0) hUV
  have huCont_ref_cont : ContinuousOn (fun x ↦ uCont (triangleAffineEquiv T x))
      refTriangle2D.closedInterior := by
    refine huCont.comp (continuous_triangleAffineEquiv T).continuousOn ?_
    intro x hx
    rw [← image_triangleAffineEquiv_closedInterior T]
    exact mem_image_of_mem _ hx
  have hw_uCont_ae : (TauCeti.Wkp.value 2 w : Vec2 → ℝ) =ᵐ[
      volume.restrict (refTriOpen : Set Vec2)] fun x ↦ uCont (triangleAffineEquiv T x) := by
    filter_upwards [hw_ae, hqmp.ae hu_ae] with x h1 h2
    rw [h1, ← hfun x]; exact h2
  have hp1_comp : (fun x ↦ triP1InterpFun T uCont (triangleAffineEquiv T x)) =
      refTriP1InterpFun w := by
    have hmem : (fun x ↦ triP1InterpFun T uCont (triangleAffineEquiv T x)) ∈
        Module.polyFunSubmodule Vec2 1 := by
      let A : Vec2 →ᵃ[ℝ] ℝ := (triP1InterpAffineMap T uCont).comp
        (triangleAffineEquiv T).toAffineMap
      have hA : (fun x ↦ triP1InterpFun T uCont (triangleAffineEquiv T x)) = (A : Vec2 → ℝ) := by
        ext x
        change triP1InterpFun T uCont (triangleAffineEquiv T x) =
          triP1InterpAffineMap T uCont (triangleAffineEquiv T x)
        rw [triP1InterpFun_eq_affineMap]
      rw [hA]
      exact affineMap_mem_polyFunSubmodule_one A
    rw [refTriP1InterpFun_eq_of_ae_eq w huCont_ref_cont hw_uCont_ae]
    refine (triP1InterpFun_of_mem_polyFunSubmodule refTriangle2D hmem).symm.trans ?_
    ext x
    simp only [triP1InterpFun_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [triangleAffineEquiv_refTriangle2D_points]
    simp_rw [barycentricCoord_apply_vertex]
    simp
  have hwdiff_eq : wdiff = TauCeti.Wkp.lowerOrder 1 w - refTriP1InterpL w := by
    apply TauCeti.Wkp.ext 1; apply Lp.ext
    have hval_subT : TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 u - triP1InterpW1p T uCont) =
        TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 u) -
          TauCeti.Wkp.value 1 (triP1InterpW1p T uCont) := by
      simpa only [← TauCeti.Wkp.valueL_apply] using
        map_sub (TauCeti.Wkp.valueL 1) (TauCeti.Wkp.lowerOrder 1 u) (triP1InterpW1p T uCont)
    have hval_subR : TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 w - refTriP1InterpL w) =
        TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 w) -
          TauCeti.Wkp.value 1 (refTriP1InterpL w) := by
      simpa only [← TauCeti.Wkp.valueL_apply] using
        map_sub (TauCeti.Wkp.valueL 1) (TauCeti.Wkp.lowerOrder 1 w) (refTriP1InterpL w)
    rw [hval_subR]
    have hsub_aeT : (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 u - triP1InterpW1p T uCont) :
        Vec2 → ℝ) =ᵐ[volume.restrict (triInteriorOpen T : Set Vec2)]
        fun y ↦ TauCeti.Wkp.value 2 u y - triP1InterpFun T uCont y := by
      rw [hval_subT]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 u))
          (TauCeti.Wkp.value 1 (triP1InterpW1p T uCont)),
        value_triP1InterpW1p_ae T uCont] with y h1 h2
      rw [h1, Pi.sub_apply, ← TauCeti.Wkp.value_succ 1 u, h2]
    filter_upwards [hwdiff_ae, hqmp.ae hsub_aeT, hw_ae, value_refTriP1InterpL_ae w,
      Lp.coeFn_sub (TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 w))
        (TauCeti.Wkp.value 1 (refTriP1InterpL w))] with x h1 h2 h3 h4 h5
    have h2' : TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 u - triP1InterpW1p T uCont)
        (triangleAffineEquiv T x) =
        TauCeti.Wkp.value 2 u (triangleAffineEquiv T x) -
          triP1InterpFun T uCont (triangleAffineEquiv T x) := by
      rw [← hfun x]; exact h2
    have hp1_pt := congrFun hp1_comp x
    rw [h1, h2', h5, Pi.sub_apply, ← TauCeti.Wkp.value_succ 1 w, h3, h4, hp1_pt]
  have hstep1 := hrev_diff k hkm
  rw [hwdiff_eq] at hstep1
  have hstep2 := (href w).2 k hkm
  have hstep3 := hfwd_w 2 le_rfl
  have hfac_nn : 0 ≤ ((Real.sqrt 2 / 2) * σ / Metric.diam T.closedInterior) ^ k *
      (2 * volume.real T.closedInterior) ^ ((1 : ℝ) / 2) := by positivity
  have hJ_cancel : (2 * volume.real T.closedInterior) ^ ((1 : ℝ) / 2) *
      (2 * volume.real T.closedInterior) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hvol_pos]; norm_num
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpow_bound : ((Real.sqrt 2 / 2) * σ / Metric.diam T.closedInterior) ^ k *
      (Real.sqrt 2 * Metric.diam T.closedInterior) ^ 2 ≤
      (2 * max 1 σ) * (Metric.diam T.closedInterior) ^ (2 - k) := by
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · simp only [pow_zero, one_mul, mul_pow, hsqrt2, Nat.sub_zero]
      have hm : 1 ≤ max 1 σ := le_max_left _ _
      nlinarith [sq_nonneg (Metric.diam T.closedInterior)]
    · simp only [pow_one, mul_pow, hsqrt2, show 2 - 1 = 1 from rfl]
      rw [show (Real.sqrt 2 / 2) * σ / Metric.diam T.closedInterior *
          (2 * (Metric.diam T.closedInterior) ^ 2) =
          Real.sqrt 2 * σ * Metric.diam T.closedInterior by
        field_simp [hd_pos.ne']]
      have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hσm : σ ≤ max 1 σ := le_max_right _ _
      have hprod : Real.sqrt 2 * σ ≤ 2 * max 1 σ :=
        mul_le_mul hs2 hσm hσ_pos.le (by positivity)
      exact mul_le_mul_of_nonneg_right hprod hd_pos.le
  calc sobolevSeminorm (triInteriorOpen T) k 1 hkm
        (TauCeti.Wkp.lowerOrder 1 u - triP1InterpW1p T uCont)
      ≤ ((Real.sqrt 2 / 2) * σ / Metric.diam T.closedInterior) ^ k *
          (2 * volume.real T.closedInterior) ^ ((1 : ℝ) / 2) *
          sobolevSeminorm refTriOpen k 1 hkm (TauCeti.Wkp.lowerOrder 1 w - refTriP1InterpL w) :=
        hstep1
    _ ≤ ((Real.sqrt 2 / 2) * σ / Metric.diam T.closedInterior) ^ k *
          (2 * volume.real T.closedInterior) ^ ((1 : ℝ) / 2) *
          (Cref * sobolevSeminorm refTriOpen 2 2 le_rfl w) :=
        mul_le_mul_of_nonneg_left hstep2 hfac_nn
    _ ≤ ((Real.sqrt 2 / 2) * σ / Metric.diam T.closedInterior) ^ k *
          (2 * volume.real T.closedInterior) ^ ((1 : ℝ) / 2) *
          (Cref * ((Real.sqrt 2 * Metric.diam T.closedInterior) ^ 2 *
            (2 * volume.real T.closedInterior) ^ (-(1 : ℝ) / 2) *
            sobolevSeminorm (triInteriorOpen T) 2 2 le_rfl u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 hCref.le) hfac_nn
    _ = (((Real.sqrt 2 / 2) * σ / Metric.diam T.closedInterior) ^ k *
          (Real.sqrt 2 * Metric.diam T.closedInterior) ^ 2) * Cref *
          ((2 * volume.real T.closedInterior) ^ ((1 : ℝ) / 2) *
            (2 * volume.real T.closedInterior) ^ (-(1 : ℝ) / 2)) *
          sobolevSeminorm (triInteriorOpen T) 2 2 le_rfl u := by ring
    _ = (((Real.sqrt 2 / 2) * σ / Metric.diam T.closedInterior) ^ k *
          (Real.sqrt 2 * Metric.diam T.closedInterior) ^ 2) * Cref *
          sobolevSeminorm (triInteriorOpen T) 2 2 le_rfl u := by rw [hJ_cancel, mul_one]
    _ ≤ (2 * max 1 σ * (Metric.diam T.closedInterior) ^ (2 - k)) * Cref *
          sobolevSeminorm (triInteriorOpen T) 2 2 le_rfl u := by
        gcongr; exact sobolevSeminorm_nonneg _ _ _ _ _
    _ = C * (Metric.diam T.closedInterior) ^ (2 - k) *
          sobolevSeminorm (triInteriorOpen T) 2 2 le_rfl u := by dsimp [C]; ring

end TriangleAffineError

end PaperLib.FiniteElement

end
