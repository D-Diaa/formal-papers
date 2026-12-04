module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.VariationalForms
public import TauCeti.Analysis.Distribution.TestFunction.Basic
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Density
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Morrey
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Planar Sobolev Transport, Punctured-Ball Connectivity, and Polynomial Kernels

This module provides the foundational analytic infrastructure on `Euc[2] = EuclideanSpace ℝ (Fin 2)`
and open convex domains `Ω ⊆ Euc[d]` needed for planar finite element interpolation and boundary
trace analysis:

1. **Planar splitting isometry and `Wkp` transport**: the isometric linear equivalence
   `euclid2SplitEquiv : Euc[2] ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)`, transport of `Wkp` spaces along linear
   isometries (`wkpCompLIE`), planar Lipschitz-domain predicate `IsPlanarLipschitzOpens`,
   Rellich–Kondrachov compactness of `Wkp.lowerOrderL`, test-function density up to the boundary,
   and higher-order Morrey continuous representatives up to the closure (`k ≥ 1`).
2. **Planar punctured-ball connectivity**: `isPreconnected_ball_diff_singleton` proves that every
   punctured open disk `Metric.ball v r \ {v}` in `Euc[2]` is preconnected, enabling boundary
   trace localization around mesh vertices.
3. **Polynomial kernel of `(k + 1)`-st iterated weak gradients**: on any nonempty open convex
   domain `Ω ⊆ Euc[d]`, `Wkp.iteratedGradient k u = 0` forces `Wkp.value (k + 1) u` to agree
   almost everywhere on `Ω` with a multivariate polynomial of total degree at most `k`
   (`exists_polyFunSubmodule_ae_eq_of_iteratedGradient_eq_zero`).

## Main declarations

* `FiniteElement.euclid2SplitEquiv`, `FiniteElement.euclid2ImageOpens`.
* `FiniteElement.IsPlanarLipschitzOpens`, `FiniteElement.isPlanarLipschitzOpens_of_convex`.
* `FiniteElement.isCompactOperator_lowerOrderL_of_convex`,
  `FiniteElement.denseRange_restrictL_ofTestFunctionₗ_top_of_convex`.
* `FiniteElement.exists_boundedContinuousL_of_isPlanarLipschitzOpens`,
  `FiniteElement.exists_boundedContinuousL_of_convex`.
* `FiniteElement.isPreconnected_ball_diff_singleton`.
* `FiniteElement.exists_contDiff_ae_eq_of_iteratedGradient_eq_zero`,
  `FiniteElement.exists_polyFunSubmodule_eqOn_of_iteratedFDeriv_eq_zero`,
  `FiniteElement.exists_polyFunSubmodule_ae_eq_of_iteratedGradient_eq_zero`.
-/

@[expose] public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal NNReal
  RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Planar Splitting Isometry, `Wkp` Transport, and Punctured-Ball Connectivity -/

section PlanarTransportAndTopology

/-- Canonical isometric linear equivalence `Euc[2] ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)`. -/
def euclid2SplitEquiv : Euc[2] ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
  let lin : Euc[2] ≃ₗ[ℝ] WithLp 2 (ℝ × ℝ) :=
    { toFun := fun x ↦ WithLp.toLp 2 (x.ofLp 0, x.ofLp 1)
      invFun := fun z ↦ WithLp.toLp 2 ![z.fst, z.snd]
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun z ↦ by apply WithLp.ofLp_injective 2; ext <;> rfl
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective 2; ext <;> rfl
      map_smul' := fun c x ↦ by apply WithLp.ofLp_injective 2; ext <;> rfl }
  { toLinearEquiv := lin
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 = _
      simp only [Real.norm_eq_abs, sq_abs] }

@[simp, grind =]
theorem euclid2SplitEquiv_apply (x : Euc[2]) :
    euclid2SplitEquiv x = WithLp.toLp 2 (x.ofLp 0, x.ofLp 1) := rfl

@[simp, grind =]
theorem euclid2SplitEquiv_symm_apply (z : WithLp 2 (ℝ × ℝ)) :
    euclid2SplitEquiv.symm z = WithLp.toLp 2 ![z.fst, z.snd] := rfl

/-- Image of a planar open set `U : Opens Euc[2]` under `euclid2SplitEquiv`. -/
abbrev euclid2ImageOpens (U : Opens Euc[2]) : Opens (WithLp 2 (ℝ × ℝ)) :=
  ⟨euclid2SplitEquiv '' (U : Set Euc[2]),
    euclid2SplitEquiv.toHomeomorph.isOpenMap _ U.isOpen⟩

private lemma coe_euclid2ImageOpens_eq_preimage (U : Opens Euc[2]) :
    (euclid2ImageOpens U : Set (WithLp 2 (ℝ × ℝ))) =
      euclid2SplitEquiv.symm ⁻¹' (U : Set Euc[2]) :=
  euclid2SplitEquiv.toEquiv.image_eq_preimage_symm _

private lemma preimage_euclid2ImageOpens (U : Opens Euc[2]) :
    (U : Set Euc[2]) = euclid2SplitEquiv ⁻¹' (euclid2ImageOpens U : Set (WithLp 2 (ℝ × ℝ))) :=
  (euclid2SplitEquiv.injective.preimage_image _).symm

private lemma measurePreserving_restrict_of_lie {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'} (hUV : (U : Set E) = e ⁻¹' (V : Set E')) :
    MeasurePreserving e (volume.restrict (U : Set E)) (volume.restrict (V : Set E')) := by
  have h := e.measurePreserving.restrict_preimage V.isOpen.measurableSet
  rwa [← hUV] at h

private def iteratedGradLIE {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (e : E ≃ₗᵢ[ℝ] E') : (j : ℕ) → IteratedGradient E' j ≃ₗᵢ[ℝ] IteratedGradient E j
  | 0 => e.symm
  | j + 1 =>
    let L := iteratedGradLIE e j
    { toFun := fun A ↦ L.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)
      invFun := fun B ↦ L.symm.toContinuousLinearMap.comp (B.comp e.symm.toContinuousLinearMap)
      left_inv := fun A ↦ by ext y; simp
      right_inv := fun B ↦ by ext x; simp
      map_add' := fun A B ↦ by ext x; simp
      map_smul' := fun c A ↦ by ext x; simp
      norm_map' := fun A ↦ by
        refine le_antisymm ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
          change ‖L (A (e x))‖ ≤ ‖A‖ * ‖x‖
          rw [L.norm_map]
          simpa only [e.norm_map] using A.le_opNorm (e x)
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
          have h1 := (L.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)).le_opNorm
            (e.symm y)
          change ‖L (A (e (e.symm y)))‖ ≤ _ * ‖e.symm y‖ at h1
          change ‖A y‖ ≤
            ‖L.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap)‖ * ‖y‖
          simpa only [L.norm_map, e.apply_symm_apply, e.symm.norm_map] using h1 }

private lemma exists_wkpComp_succ {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hUV : (U : Set E) = e ⁻¹' (V : Set E')) :
    ∀ (k : ℕ) (u : Wkp volume V p (k + 1)),
      ∃ w : Wkp volume U p (k + 1),
        (Wkp.value (k + 1) w : E → ℝ) =ᵐ[volume.restrict (U : Set E)]
          (fun x ↦ Wkp.value (k + 1) u (e x)) ∧
        (Wkp.iteratedGradient k w : E → IteratedGradient E k) =ᵐ[volume.restrict (U : Set E)]
          (fun x ↦ iteratedGradLIE e k (Wkp.iteratedGradient k u (e x))) ∧
        ‖w‖ ≤ ‖u‖ := by
  intro k
  induction k with
  | zero =>
    intro u
    let g := e.toAffineIsometryEquiv
    let w : Wkp volume U p 1 := W1p.compAffineIsometryEquivL g hUV u
    refine ⟨w, ?_, ?_, W1p.norm_compAffineIsometryEquivL_le g hUV u⟩
    · change (Wkp.value 1 w : E → ℝ) =ᵐ[volume.restrict (U : Set E)]
        fun x ↦ Wkp.value 1 u (e x)
      rw [Wkp.value_one, Wkp.value_one]
      filter_upwards [W1p.value_compAffineIsometryEquivL_ae g hUV u] with x hx
      simpa only [w, g, LinearIsometryEquiv.coe_toAffineIsometryEquiv] using hx
    · rw [Wkp.iteratedGradient_zero, Wkp.iteratedGradient_zero]
      filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae g hUV u] with x hx
      simpa only [w, g, iteratedGradLIE, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
        LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv] using hx
  | succ k ih =>
    intro u
    obtain ⟨v, hv, hDv, hnorm⟩ := ih (Wkp.lowerOrder (k + 1) u)
    have hmp : MeasurePreserving e (volume.restrict (U : Set E)) (volume.restrict (V : Set E')) :=
      measurePreserving_restrict_of_lie e hUV
    let L := iteratedGradLIE e (k + 1)
    let D : Lp (IteratedGradient E (k + 1)) p (volume.restrict (U : Set E)) :=
      L.toContinuousLinearMap.compLp
        (Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient (k + 1) u))
    have hD : (D : E → IteratedGradient E (k + 1)) =ᵐ[volume.restrict (U : Set E)]
        fun x ↦ L (Wkp.iteratedGradient (k + 1) u (e x)) := by
      filter_upwards [L.toContinuousLinearMap.coeFn_compLp
        (Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient (k + 1) u)),
        Lp.coeFn_compMeasurePreserving (Wkp.iteratedGradient (k + 1) u) hmp] with x hx1 hx2
      rw [show (D : E → IteratedGradient E (k + 1)) x =
        L.toContinuousLinearMap
          ((Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient (k + 1) u)) x)
        from hx1, hx2]
      rfl
    have hDn : ‖D‖ ≤ ‖Wkp.iteratedGradient (k + 1) u‖ := by
      have hLop : ‖L.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
      calc ‖D‖ ≤ ‖L.toContinuousLinearMap‖ *
              ‖Lp.compMeasurePreserving e hmp (Wkp.iteratedGradient (k + 1) u)‖ :=
            L.toContinuousLinearMap.norm_compLp_le _
        _ ≤ 1 * ‖Wkp.iteratedGradient (k + 1) u‖ := by
            rw [Lp.norm_compMeasurePreserving]
            exact mul_le_mul_of_nonneg_right hLop (norm_nonneg _)
        _ = ‖Wkp.iteratedGradient (k + 1) u‖ := one_mul _
    have hweak0 : HasWeakFDerivOn volume U
        (fun x ↦ Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) u) (e x))
        (fun x ↦ (Wkp.iteratedGradient (k + 1) u (e x)).comp e.toContinuousLinearMap) :=
      (Wkp.hasWeakFDerivOn_iteratedGradient k u).comp_continuousLinearEquiv
        e.toContinuousLinearEquiv e.measurePreserving (hUV ▸ Set.mapsTo_preimage e (V : Set E'))
    have hweak1 : HasWeakFDerivOn volume U
        (fun x ↦ iteratedGradLIE e k (Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) u) (e x)))
        (fun x ↦ L (Wkp.iteratedGradient (k + 1) u (e x))) :=
      hweak0.clm_comp (iteratedGradLIE e k).toContinuousLinearMap
    have hweak : HasWeakFDerivOn volume U (Wkp.iteratedGradient k v) D :=
      (hweak1.congr_ae hDv.symm).congr_ae_deriv hD.symm
    let w := Wkp.mk k v D hweak
    refine ⟨w, ?_, ?_, ?_⟩
    · rw [show Wkp.value (k + 1 + 1) w = Wkp.value (k + 1) v from Wkp.value_mk k v D hweak]
      filter_upwards [hv] with x hx
      rwa [← Wkp.value_succ] at hx
    · simpa only [w, Wkp.iteratedGradient_mk] using hD
    · have ht := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k u
      have hn := (sq_le_sq₀ (norm_nonneg v) (norm_nonneg _)).2 hnorm
      have hd := (sq_le_sq₀ (norm_nonneg D) (norm_nonneg _)).2 hDn
      have heq := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ k w
      simp only [w, Wkp.lowerOrder_mk, Wkp.iteratedGradient_mk] at heq
      nlinarith [norm_nonneg w, norm_nonneg u]

private def wkpCompFun {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hUV : (U : Set E) = e ⁻¹' (V : Set E')) :
    (k : ℕ) → Wkp volume V p k → Wkp volume U p k
  | 0, u => Lp.compMeasurePreserving e (measurePreserving_restrict_of_lie e hUV) u
  | k + 1, u => (exists_wkpComp_succ e hUV k u).choose

private lemma value_wkpCompFun_ae {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hUV : (U : Set E) = e ⁻¹' (V : Set E')) (k : ℕ) (u : Wkp volume V p k) :
    (Wkp.value k (wkpCompFun e hUV k u) : E → ℝ) =ᵐ[volume.restrict (U : Set E)]
      fun x ↦ Wkp.value k u (e x) := by
  cases k with
  | zero =>
    rw [wkpCompFun, Wkp.value_zero, Wkp.value_zero]
    exact Lp.coeFn_compMeasurePreserving u (measurePreserving_restrict_of_lie e hUV)
  | succ k =>
    exact (exists_wkpComp_succ e hUV k u).choose_spec.1

private lemma norm_wkpCompFun_le {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hUV : (U : Set E) = e ⁻¹' (V : Set E')) (k : ℕ) (u : Wkp volume V p k) :
    ‖wkpCompFun e hUV k u‖ ≤ ‖u‖ := by
  cases k with
  | zero => simp only [wkpCompFun, Lp.norm_compMeasurePreserving, le_rfl]
  | succ k => exact (exists_wkpComp_succ e hUV k u).choose_spec.2.2

private def wkpCompLIE {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hUV : (U : Set E) = e ⁻¹' (V : Set E')) (k : ℕ) :
    Wkp volume V p k ≃ₗᵢ[ℝ] Wkp volume U p k :=
  have hVU : (V : Set E') = e.symm ⁻¹' (U : Set E) := by ext y; simp [hUV]
  have hmpUV := measurePreserving_restrict_of_lie e hUV
  have hmpVU := measurePreserving_restrict_of_lie e.symm hVU
  have hleft : ∀ u : Wkp volume V p k, wkpCompFun e.symm hVU k (wkpCompFun e hUV k u) = u := by
    intro u; apply Wkp.ext k; apply Lp.ext
    filter_upwards [value_wkpCompFun_ae e.symm hVU k (wkpCompFun e hUV k u),
      hmpVU.quasiMeasurePreserving.ae_eq_comp (value_wkpCompFun_ae e hUV k u)] with y h1 h2
    simpa only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] using h1.trans h2
  have hright : ∀ v : Wkp volume U p k, wkpCompFun e hUV k (wkpCompFun e.symm hVU k v) = v := by
    intro v; apply Wkp.ext k; apply Lp.ext
    filter_upwards [value_wkpCompFun_ae e hUV k (wkpCompFun e.symm hVU k v),
      hmpUV.quasiMeasurePreserving.ae_eq_comp (value_wkpCompFun_ae e.symm hVU k v)] with x h1 h2
    simpa only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using h1.trans h2
  { toFun := wkpCompFun e hUV k
    invFun := wkpCompFun e.symm hVU k
    left_inv := hleft
    right_inv := hright
    map_add' := fun u v ↦ by
      apply Wkp.ext k; apply Lp.ext; rw [Wkp.value_add]
      filter_upwards [value_wkpCompFun_ae e hUV k (u + v),
        value_wkpCompFun_ae e hUV k u, value_wkpCompFun_ae e hUV k v,
        Lp.coeFn_add (Wkp.value k (wkpCompFun e hUV k u)) (Wkp.value k (wkpCompFun e hUV k v)),
        hmpUV.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_add (Wkp.value k u) (Wkp.value k v))] with x h1 h2 h3 h4 h5
      rw [h1, Wkp.value_add, h4, Pi.add_apply, h2, h3]; exact h5
    map_smul' := fun c u ↦ by
      apply Wkp.ext k; apply Lp.ext; simp only [RingHom.id_apply]; rw [Wkp.value_smul]
      filter_upwards [value_wkpCompFun_ae e hUV k (c • u),
        value_wkpCompFun_ae e hUV k u,
        Lp.coeFn_smul c (Wkp.value k (wkpCompFun e hUV k u)),
        hmpUV.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_smul c (Wkp.value k u))] with x h1 h2 h3 h4
      rw [h1, Wkp.value_smul, h3, Pi.smul_apply, h2]; exact h4
    norm_map' := fun u ↦ le_antisymm (norm_wkpCompFun_le e hUV k u) (by
      have h := norm_wkpCompFun_le e.symm hVU k (wkpCompFun e hUV k u)
      rwa [hleft u] at h) }

private lemma value_wkpCompLIE_ae {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E']
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (e : E ≃ₗᵢ[ℝ] E') {U : Opens E} {V : Opens E'}
    (hUV : (U : Set E) = e ⁻¹' (V : Set E')) (k : ℕ) (u : Wkp volume V p k) :
    (Wkp.value k (wkpCompLIE e hUV k u) : E → ℝ) =ᵐ[volume.restrict (U : Set E)]
      fun x ↦ Wkp.value k u (e x) :=
  value_wkpCompFun_ae e hUV k u

/-- A planar open set `U : Opens Euc[2]` whose image under the canonical splitting
`Euc[2] ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)` is a Lipschitz domain. -/
def IsPlanarLipschitzOpens (U : Opens Euc[2]) : Prop :=
  ∃ L : ℝ≥0, (euclid2ImageOpens U : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L

@[simp, grind =]
theorem isPlanarLipschitzOpens_iff (U : Opens Euc[2]) :
    IsPlanarLipschitzOpens U ↔
      ∃ L : ℝ≥0, (euclid2ImageOpens U : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L := Iff.rfl

/-- Every bounded open convex planar domain satisfies `IsPlanarLipschitzOpens`. -/
theorem isPlanarLipschitzOpens_of_convex {U : Opens Euc[2]}
    (hconv : Convex ℝ (U : Set Euc[2])) (hbdd : Bornology.IsBounded (U : Set Euc[2])) :
    IsPlanarLipschitzOpens U := by
  have h : (euclid2ImageOpens U : Set (WithLp 2 (ℝ × ℝ))) =
      euclid2SplitEquiv.toAffineIsometryEquiv '' (U : Set Euc[2]) := rfl
  rw [IsPlanarLipschitzOpens, h]
  exact hconv.exists_isLipschitzDomainWith_image_of_isBounded U.isOpen hbdd
    euclid2SplitEquiv.toAffineIsometryEquiv

/-- Compactness of `Wkp.lowerOrderL` (`W^{k+1,2}(U) → W^{k,2}(U)`) on any bounded open convex
planar domain `U : Opens Euc[2]`. -/
theorem isCompactOperator_lowerOrderL_of_convex {U : Opens Euc[2]}
    (hconv : Convex ℝ (U : Set Euc[2])) (hbdd : Bornology.IsBounded (U : Set Euc[2])) (k : ℕ) :
    IsCompactOperator (Wkp.lowerOrderL (mu := volume) (Omega := U) (p := 2) k) := by
  obtain ⟨L, hLip⟩ := isPlanarLipschitzOpens_of_convex hconv hbdd
  have hb' : Bornology.IsBounded (euclid2ImageOpens U : Set (WithLp 2 (ℝ × ℝ))) :=
    euclid2SplitEquiv.lipschitzWith.isBounded_image hbdd
  have hK' := Wkp.isCompactOperator_lowerOrderL_of_isLipschitzDomainWith (p := 2) hLip hb' k
  let eU := wkpCompLIE (p := 2) euclid2SplitEquiv (preimage_euclid2ImageOpens U) k
  let eU1 := wkpCompLIE (p := 2) euclid2SplitEquiv (preimage_euclid2ImageOpens U) (k + 1)
  have hfac : Wkp.lowerOrderL (mu := volume) (Omega := U) (p := 2) k =
      eU.toLinearIsometry.toContinuousLinearMap.comp ((Wkp.lowerOrderL (mu := volume)
        (Omega := euclid2ImageOpens U) (p := 2) k).comp
          eU1.symm.toLinearIsometry.toContinuousLinearMap) := by
    refine ContinuousLinearMap.ext fun u ↦ Wkp.ext k (Lp.ext ?_)
    have hmp := measurePreserving_restrict_of_lie euclid2SplitEquiv (preimage_euclid2ImageOpens U)
    have h1 := value_wkpCompLIE_ae euclid2SplitEquiv (preimage_euclid2ImageOpens U) k
      (Wkp.lowerOrder k (eU1.symm u))
    have h2 : (Wkp.value k (Wkp.lowerOrder k (eU1.symm u)) : WithLp 2 (ℝ × ℝ) → ℝ)
        =ᵐ[volume.restrict (euclid2ImageOpens U : Set _)]
        fun y ↦ Wkp.value (k + 1) u (euclid2SplitEquiv.symm y) := by
      rw [← Wkp.value_succ]
      exact value_wkpCompFun_ae euclid2SplitEquiv.symm (coe_euclid2ImageOpens_eq_preimage U)
        (k + 1) u
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    filter_upwards [h1, hmp.quasiMeasurePreserving.ae h2] with x hx1 hx2
    rw [Wkp.lowerOrderL_apply k u, Wkp.lowerOrderL_apply k (eU1.symm u), ← Wkp.value_succ]
    dsimp only [eU] at *
    rw [hx1, hx2, LinearIsometryEquiv.symm_apply_apply]
  rw [hfac]
  exact (hK'.comp_clm eU1.symm.toLinearIsometry.toContinuousLinearMap).clm_comp
    eU.toLinearIsometry.toContinuousLinearMap

/-- Density of global test functions restricted to `U` inside `W^{k,2}(U)` for any bounded open
convex planar domain `U : Opens Euc[2]`. -/
theorem denseRange_restrictL_ofTestFunctionₗ_top_of_convex {U : Opens Euc[2]}
    (hconv : Convex ℝ (U : Set Euc[2])) (hbdd : Bornology.IsBounded (U : Set Euc[2])) (k : ℕ) :
    DenseRange fun φ : 𝓓((⊤ : Opens Euc[2]), ℝ) ↦
      Wkp.restrictL (le_top : U ≤ ⊤) k (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k φ) := by
  obtain ⟨L, hLip⟩ := isPlanarLipschitzOpens_of_convex hconv hbdd
  have hb' : Bornology.IsBounded (euclid2ImageOpens U : Set (WithLp 2 (ℝ × ℝ))) :=
    euclid2SplitEquiv.lipschitzWith.isBounded_image hbdd
  have hd' := Wkp.denseRange_restrictL_ofTestFunctionₗ_top_of_isLipschitzDomainWith
    (mu := volume) (p := 2) (by norm_num) hLip hb' k
  let eU := wkpCompLIE (p := 2) euclid2SplitEquiv (preimage_euclid2ImageOpens U) k
  have hd := eU.toHomeomorph.surjective.denseRange.comp hd' eU.continuous
  refine hd.mono ?_
  rintro _ ⟨ψ, rfl⟩
  let φ : 𝓓((⊤ : Opens Euc[2]), ℝ) :=
    { toFun := fun x ↦ ψ (euclid2SplitEquiv x)
      contDiff' := ψ.contDiff.comp euclid2SplitEquiv.toContinuousLinearEquiv.contDiff
      hasCompactSupport' := ψ.hasCompactSupport.comp_homeomorph euclid2SplitEquiv.toHomeomorph
      tsupport_subset' := subset_univ _ }
  refine ⟨φ, Wkp.ext k (Lp.ext ?_)⟩
  have hmp := measurePreserving_restrict_of_lie euclid2SplitEquiv (preimage_euclid2ImageOpens U)
  have hphi_val : (Wkp.value k (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k φ) :
      Euc[2] → ℝ) =ᵐ[volume.restrict (U : Set Euc[2])] φ := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact ae_restrict_of_ae_restrict_of_subset (subset_univ (U : Set Euc[2]))
      (TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ)
  have hpsi_val : (Wkp.value k (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k ψ) :
      WithLp 2 (ℝ × ℝ) → ℝ) =ᵐ[volume.restrict (euclid2ImageOpens U : Set _)] ψ := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact ae_restrict_of_ae_restrict_of_subset
      (subset_univ (euclid2ImageOpens U : Set (WithLp 2 (ℝ × ℝ))))
      (TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψ)
  filter_upwards [Wkp.value_restrictL_ae (le_top : U ≤ ⊤) k
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k φ),
    hphi_val,
    value_wkpCompLIE_ae euclid2SplitEquiv (preimage_euclid2ImageOpens U) k
      (Wkp.restrictL (le_top : euclid2ImageOpens U ≤ ⊤) k
        (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k ψ)),
    hmp.quasiMeasurePreserving.ae (Wkp.value_restrictL_ae (le_top : euclid2ImageOpens U ≤ ⊤) k
      (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) k ψ)),
    hmp.quasiMeasurePreserving.ae hpsi_val]
    with x hx1 hx2 hx4 hx5 hx6
  exact hx1.trans (hx2.trans (hx4.trans (hx5.trans hx6)).symm)

/-- Continuous representative embedding `W^{k+1,2}(U) →L[ℝ] C_b(closure U)` for any bounded
planar Lipschitz domain `U : Opens Euc[2]` and `k ≥ 1` (Morrey's embedding). -/
theorem exists_boundedContinuousL_of_isPlanarLipschitzOpens {U : Opens Euc[2]}
    (hLip : IsPlanarLipschitzOpens U) (hbdd : Bornology.IsBounded (U : Set Euc[2]))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ T : Wkp volume U 2 (k + 1) →L[ℝ] (closure (U : Set Euc[2]) →ᵇ ℝ),
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ U, T u ⟨x, subset_closure hx⟩ = Wkp.value (k + 1) u x := by
  obtain ⟨L, hL⟩ := hLip
  let _ : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := (inferInstance : Fact (1 ≤ (2 : ℝ≥0∞)))
  have hb' : Bornology.IsBounded (euclid2ImageOpens U : Set (WithLp 2 (ℝ × ℝ))) :=
    euclid2SplitEquiv.lipschitzWith.isBounded_image hbdd
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 :=
    euclid2SplitEquiv.toLinearEquiv.symm.finrank_eq.trans finrank_euclideanSpace_fin
  have hkp : (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ≥0) < ((k + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0) := by
    rw [hdim]; exact_mod_cast (by omega : 2 < (k + 1) * 2)
  obtain ⟨H, hH⟩ := Wkp.exists_holderEmbeddingL_of_isLipschitzDomainWith (p := (2 : ℝ≥0))
    hkp hL hb'
  let eU := wkpCompLIE (p := 2) euclid2SplitEquiv (preimage_euclid2ImageOpens U) (k + 1)
  have himg_cl : closure (euclid2ImageOpens U : Set (WithLp 2 (ℝ × ℝ))) =
      euclid2SplitEquiv '' closure (U : Set Euc[2]) :=
    (euclid2SplitEquiv.toHomeomorph.image_closure (U : Set Euc[2])).symm
  let gcl : closure (U : Set Euc[2]) → closure (euclid2ImageOpens U : Set (WithLp 2 (ℝ × ℝ))) :=
    fun x ↦ ⟨euclid2SplitEquiv x.1, himg_cl ▸ mem_image_of_mem _ x.2⟩
  have hgcl_lip : LipschitzWith 1 gcl := fun x y ↦ by
    change edist (euclid2SplitEquiv x.1) (euclid2SplitEquiv y.1) ≤ 1 * edist x.1 y.1
    rw [one_mul, euclid2SplitEquiv.isometry.edist_eq]
  let T : Wkp volume U 2 (k + 1) →L[ℝ] (closure (U : Set Euc[2]) →ᵇ ℝ) :=
    (HolderSpace.toBoundedContinuousFunctionCLM).comp
      ((HolderSpace.compLipschitzL gcl hgcl_lip).comp
        (H.comp eU.symm.toLinearIsometry.toContinuousLinearMap))
  refine ⟨T, fun u ↦ ?_⟩
  have hV_eq : (euclid2ImageOpens U : Set (WithLp 2 (ℝ × ℝ))) =
      euclid2SplitEquiv.symm ⁻¹' (U : Set Euc[2]) := coe_euclid2ImageOpens_eq_preimage U
  have hmp_pre := measurePreserving_restrict_of_lie euclid2SplitEquiv (preimage_euclid2ImageOpens U)
  have hH_ae : ∀ᵐ x ∂volume, ∀ hx : x ∈ U,
      H (eU.symm u) ⟨euclid2SplitEquiv x, subset_closure (mem_image_of_mem _ hx)⟩ =
        Wkp.value (k + 1) (eU.symm u) (euclid2SplitEquiv x) := by
    have hpre := euclid2SplitEquiv.measurePreserving.quasiMeasurePreserving.ae (hH (eU.symm u))
    filter_upwards [hpre] with x hx hxu
    exact hx (mem_image_of_mem _ hxu)
  have hval_inv := value_wkpCompFun_ae (p := 2) euclid2SplitEquiv.symm hV_eq (k + 1) u
  have hval_pull : (fun x : Euc[2] ↦ Wkp.value (k + 1) (eU.symm u) (euclid2SplitEquiv x))
      =ᵐ[volume.restrict (U : Set Euc[2])] Wkp.value (k + 1) u := by
    have heq_symm : eU.symm u = wkpCompFun euclid2SplitEquiv.symm hV_eq (k + 1) u := rfl
    rw [heq_symm]
    filter_upwards [hmp_pre.quasiMeasurePreserving.ae hval_inv] with x hx
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hx
  filter_upwards [hH_ae, (ae_restrict_iff' U.isOpen.measurableSet).mp hval_pull]
    with x hx1 hx2 hxu
  have hT_eval : T u ⟨x, subset_closure hxu⟩ =
      H (eU.symm u) ⟨euclid2SplitEquiv x, subset_closure (mem_image_of_mem _ hxu)⟩ := by
    have hH_comp : (H.comp eU.symm.toLinearIsometry.toContinuousLinearMap) u = H (eU.symm u) := rfl
    simp only [T, ContinuousLinearMap.comp_apply, HolderSpace.toBoundedContinuousFunctionCLM_apply,
      HolderSpace.toBoundedContinuousFunction_compLipschitzL,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]
    rw [hH_comp, HolderSpace.toBoundedContinuousFunction_apply]
  rw [hT_eval]
  exact (hx1 hxu).trans (hx2 hxu)

/-- Continuous representative embedding `W^{k+1,2}(U) →L[ℝ] C_b(closure U)` for any bounded
open convex planar domain `U : Opens Euc[2]` and `k ≥ 1`. -/
theorem exists_boundedContinuousL_of_convex {U : Opens Euc[2]}
    (hconv : Convex ℝ (U : Set Euc[2])) (hbdd : Bornology.IsBounded (U : Set Euc[2]))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ T : Wkp volume U 2 (k + 1) →L[ℝ] (closure (U : Set Euc[2]) →ᵇ ℝ),
      ∀ u, ∀ᵐ x ∂volume, ∀ hx : x ∈ U, T u ⟨x, subset_closure hx⟩ = Wkp.value (k + 1) u x :=
  exists_boundedContinuousL_of_isPlanarLipschitzOpens
    (isPlanarLipschitzOpens_of_convex hconv hbdd) hbdd hk

private def rot90Euc2 (w : Euc[2]) : Euc[2] := WithLp.toLp 2 ![-w.ofLp 1, w.ofLp 0]

private lemma inner_rot90Euc2_self (w : Euc[2]) : ⟪rot90Euc2 w, w⟫ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two, rot90Euc2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma norm_rot90Euc2 (w : Euc[2]) : ‖rot90Euc2 w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [rot90Euc2, Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sq]
  ring

private lemma segment_punctured_ball_subset {v a b : Euc[2]} {r : ℝ}
    (ha : a ∈ Metric.ball v r) (hb : b ∈ Metric.ball v r)
    (horth : ⟪b - v, a - v⟫ = 0) (hne : a ≠ v) (hneb : b ≠ v) :
    segment ℝ a b ⊆ Metric.ball v r \ {v} := by
  intro z hz
  refine ⟨(convex_ball v r).segment_subset ha hb hz, ?_⟩
  rw [segment_eq_image] at hz
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  intro hzv
  change (1 - t) • a + t • b = v at hzv
  have hsub : (1 - t) • (a - v) + t • (b - v) = 0 := by
    calc (1 - t) • (a - v) + t • (b - v)
        = ((1 - t) • a + t • b) - ((1 - t) + t) • v := by rw [add_smul]; module
      _ = v - (1 : ℝ) • v := by rw [hzv]; norm_num
      _ = 0 := by simp
  have hsq : (1 - t) ^ 2 * ‖a - v‖ ^ 2 + t ^ 2 * ‖b - v‖ ^ 2 = 0 := by
    have h0 := congrArg (fun w : Euc[2] ↦ ‖w‖ ^ 2) hsub
    have h1t : 0 ≤ 1 - t := by linarith
    rw [norm_zero, zero_pow two_ne_zero, norm_add_sq_real, real_inner_smul_left,
      real_inner_smul_right, mul_comm t _, real_inner_comm, horth, zero_mul, mul_zero,
      mul_zero, add_zero, norm_smul, norm_smul, Real.norm_of_nonneg h1t,
      Real.norm_of_nonneg ht0, mul_pow, mul_pow] at h0
    exact h0
  have ha0 : 0 < ‖a - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hb0 : 0 < ‖b - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hneb))
  by_cases ht : t = 0
  · subst ht
    simp only [sub_zero, one_pow, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, add_zero] at hsq
    linarith
  · have ht2 : 0 < t ^ 2 := sq_pos_of_pos (lt_of_le_of_ne ht0 (Ne.symm ht))
    nlinarith [sq_nonneg (1 - t), mul_pos ht2 hb0]

/-- A punctured open ball `ball v r \ {v}` in `Euc[2]` is preconnected for every `v` and `r`. -/
theorem isPreconnected_ball_diff_singleton (v : Euc[2]) {r : ℝ} :
    IsPreconnected (Metric.ball v r \ {v}) := by
  by_cases hr : r ≤ 0
  · rw [Metric.ball_eq_empty.mpr hr, empty_sdiff]; exact isPreconnected_empty
  have hrpos : 0 < r := lt_of_not_ge hr
  let x₀ : Euc[2] := v + EuclideanSpace.single 0 (r / 2)
  have hx₀ : x₀ ∈ Metric.ball v r \ {v} := by
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · have h0 := congrArg (fun z : Euc[2] ↦ (z - v).ofLp 0) h
      simp [x₀] at h0
      linarith
  have hconn_from_x₀ : ∀ y ∈ Metric.ball v r \ {v},
      ∃ S ⊆ Metric.ball v r \ {v}, IsPreconnected S ∧ x₀ ∈ S ∧ y ∈ S := by
    intro y hy
    by_cases hv : v ∉ segment ℝ x₀ y
    · refine ⟨segment ℝ x₀ y, fun z hz ↦ ⟨(convex_ball v r).segment_subset hx₀.1 hy.1 hz,
        fun hzv ↦ hv (hzv ▸ hz)⟩,
        (convex_segment x₀ y).isPreconnected, left_mem_segment ℝ x₀ y, right_mem_segment ℝ x₀ y⟩
    · rw [not_not] at hv
      let u := ((r / 2) / ‖x₀ - v‖) • rot90Euc2 (x₀ - v)
      have hx₀v : x₀ - v ≠ 0 := sub_ne_zero.mpr hx₀.2
      have hu_norm : ‖u‖ = r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_rot90Euc2,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx₀v)]
      have hvu_mem : v + u ∈ Metric.ball v r \ {v} := by
        refine ⟨?_, fun h ↦ ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hu_norm]; linarith
        · have hn : ‖u‖ = 0 := by
            have := sub_eq_zero.mpr h; simp only [add_sub_cancel_left] at this; simp [this]
          linarith [hu_norm]
      have horth1 : ⟪(v + u) - v, x₀ - v⟫ = 0 := by
        rw [add_sub_cancel_left, real_inner_smul_left, inner_rot90Euc2_self, mul_zero]
      have horth2 : ⟪(v + u) - v, y - v⟫ = 0 := by
        rw [segment_eq_image] at hv
        rcases hv with ⟨t, ⟨ht0, ht1⟩, htv⟩
        change (1 - t) • x₀ + t • y = v at htv
        have hrel : t • (y - v) = (t - 1) • (x₀ - v) := by
          calc t • (y - v) = ((1 - t) • x₀ + t • y - v) - (1 - t) • (x₀ - v) := by
                rw [smul_sub, smul_sub]; module
            _ = (v - v) - (1 - t) • (x₀ - v) := by rw [htv]
            _ = (t - 1) • (x₀ - v) := by rw [sub_self, zero_sub, ← neg_smul, neg_sub]
        have ht0' : t ≠ 0 := by
          rintro rfl
          simp only [sub_zero, one_smul, zero_smul, add_zero] at htv
          exact hx₀.2 htv
        have hy_scale : y - v = ((t - 1) / t) • (x₀ - v) := by
          calc y - v = t⁻¹ • (t • (y - v)) := by rw [smul_smul, inv_mul_cancel₀ ht0', one_smul]
            _ = t⁻¹ • ((t - 1) • (x₀ - v)) := by rw [hrel]
            _ = ((t - 1) / t) • (x₀ - v) := by rw [smul_smul, div_eq_inv_mul]
        rw [hy_scale, real_inner_smul_right, horth1, mul_zero]
      refine ⟨segment ℝ x₀ (v + u) ∪ segment ℝ (v + u) y,
        union_subset (segment_punctured_ball_subset hx₀.1 hvu_mem.1 horth1 hx₀.2 hvu_mem.2)
          ((segment_symm ℝ y (v + u)) ▸
            segment_punctured_ball_subset hy.1 hvu_mem.1 horth2 hy.2 hvu_mem.2),
        (convex_segment x₀ (v + u)).isPreconnected.union (v + u)
          (right_mem_segment ℝ x₀ (v + u)) (left_mem_segment ℝ (v + u) y)
          (convex_segment (v + u) y).isPreconnected,
        Or.inl (left_mem_segment ℝ x₀ (v + u)), Or.inr (right_mem_segment ℝ (v + u) y)⟩
  choose S hSsub hSconn hx₀S hyS using fun y : ↥(Metric.ball v r \ {v}) ↦ hconn_from_x₀ y.1 y.2
  have hunion : Metric.ball v r \ {v} = ⋃ y : ↥(Metric.ball v r \ {v}), S y := by
    ext z; exact ⟨fun hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hyS ⟨z, hz⟩⟩,
      fun hz ↦ let ⟨y, hy⟩ := mem_iUnion.mp hz; hSsub y hy⟩
  rw [hunion]
  exact isPreconnected_iUnion ⟨x₀, mem_iInter.mpr fun y ↦ hx₀S y⟩ (fun y ↦ hSconn y)

end PlanarTransportAndTopology

/-! ### 2. Polynomial Kernel of `(k + 1)`-st Iterated Weak Gradient on Open Convex Domains -/

section PolynomialKernel

private lemma exists_contDiff_ae_eq_of_iteratedGradient_ae_eq {d : ℕ} {Ω : Opens Euc[d]} :
    ∀ (k : ℕ) (u : Wkp volume Ω 2 (k + 1)) (F : Euc[d] → IteratedGradient Euc[d] k),
      ContDiffOn ℝ ∞ F Ω →
      (Wkp.iteratedGradient k u : Euc[d] → IteratedGradient Euc[d] k) =ᵐ[volume.restrict Ω] F →
      ∃ g : Euc[d] → ℝ, ContDiffOn ℝ ∞ g Ω ∧
        (Wkp.value (k + 1) u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] g
  | 0, u, F, hF, huF => by
    have hweak := (Wkp.hasWeakFDerivOn_value u).congr_ae_deriv
      (huF.mono fun x hx ↦ show innerSL ℝ (Wkp.iteratedGradient 0 u x) = innerSL ℝ (F x) by
        rw [hx])
    have hIF : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ innerSL ℝ (F x)) Ω :=
      (innerSL ℝ (E := Euc[d])).contDiff.contDiffOn.comp hF (mapsTo_univ _ _)
    obtain ⟨g, hg, hug, -⟩ := hweak.exists_contDiffOn_succ_ae_eq hIF
    exact ⟨g, hg.of_le (by simp), hug⟩
  | k + 1, u, F, hF, huF => by
    have hweak := (Wkp.hasWeakFDerivOn_iteratedGradient k u).congr_ae_deriv huF
    obtain ⟨G, hG, huG, -⟩ := hweak.exists_contDiffOn_succ_ae_eq (n := (⊤ : ℕ∞)) hF
    obtain ⟨g, hg, hug⟩ := exists_contDiff_ae_eq_of_iteratedGradient_ae_eq k
      (Wkp.lowerOrder (k + 1) u) G (hG.of_le (by simp)) huG
    exact ⟨g, hg, by simpa only [Wkp.value_succ] using hug⟩

/-- If `Wkp.iteratedGradient k u = 0` on an open set `Ω ⊆ Euc[d]`, then `Wkp.value (k + 1) u`
has a smooth representative `g` on `Ω` with `iteratedFDeriv ℝ (k + 1) g = 0` everywhere on `Ω`. -/
theorem exists_contDiff_ae_eq_of_iteratedGradient_eq_zero {d : ℕ} {Ω : Opens Euc[d]}
    (k : ℕ) {u : Wkp volume Ω 2 (k + 1)} (hu : Wkp.iteratedGradient k u = 0) :
    ∃ g : Euc[d] → ℝ, ContDiffOn ℝ ∞ g Ω ∧
      (Wkp.value (k + 1) u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] g ∧
      ∀ x ∈ Ω, iteratedFDeriv ℝ (k + 1) g x = 0 := by
  have huF : (Wkp.iteratedGradient k u : Euc[d] → IteratedGradient Euc[d] k)
      =ᵐ[volume.restrict Ω] 0 := by
    rw [hu]; exact Lp.coeFn_zero _ _ _
  obtain ⟨g, hg, hug⟩ := exists_contDiff_ae_eq_of_iteratedGradient_ae_eq k u 0 contDiffOn_const huF
  have hchain : (iteratedGradientChain g k : Euc[d] → IteratedGradient Euc[d] k)
      =ᵐ[volume.restrict Ω] 0 :=
    (Wkp.iteratedGradient_ae_eq_of_contDiffOn k u (hg.of_le (by simp)) hug).symm.trans huF
  have hcont : ContinuousOn (iteratedGradientChain g k) Ω := fun x hx ↦
    (TauCeti.contDiffAt_iteratedGradientChain
      (hg.contDiffAt (Ω.isOpen.mem_nhds hx)) k (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hzero : EqOn (iteratedGradientChain g k) 0 Ω :=
    Measure.eqOn_open_of_ae_eq hchain Ω.isOpen hcont continuousOn_const
  refine ⟨g, hg, hug, fun x hx ↦ ?_⟩
  rw [← norm_eq_zero, ← TauCeti.norm_iteratedGradientChain g k x, hzero hx, Pi.zero_apply,
    norm_zero]

private lemma continuous_mvPolynomial_eval {d : ℕ} (r : MvPolynomial (Fin d) ℝ) :
    Continuous (fun y : Fin d → ℝ ↦ MvPolynomial.eval y r) := by
  induction r using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    simp_rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp_rw [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

private def evalLineMvPoly {d : ℕ} (x₀ : Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ →ₐ[ℝ] Polynomial (MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.aeval fun i ↦
    Polynomial.C (MvPolynomial.C (x₀ i)) +
      Polynomial.C (MvPolynomial.X i - MvPolynomial.C (x₀ i)) * Polynomial.X

private lemma evalLineMvPoly_coeff_mem_restrictTotalDegree {d : ℕ} (x₀ : Fin d → ℝ) :
    ∀ (k : ℕ) (r : MvPolynomial (Fin d) ℝ),
      r ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k →
      ∀ j : ℕ, (evalLineMvPoly x₀ r).coeff j ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k := by
  intro k r hr
  rw [MvPolynomial.restrictTotalDegree_eq_span] at hr
  induction hr using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨s, hs, rfl⟩
    change s.degree ≤ k at hs
    clear r
    revert k
    induction s using Finsupp.induction with
    | zero =>
      intro k _ j
      simp only [MvPolynomial.monomial_zero', map_one, Polynomial.coeff_one]
      split_ifs
      · exact MvPolynomial.monomial_mem_restrictTotalDegree (Nat.zero_le k) 1
      · exact Submodule.zero_mem _
    | single_add i a s hi ha ih =>
      intro k hs j
      have hdeg1 : (Finsupp.single i a + s).degree =
          ∑ m : Fin d, (Finsupp.single i a + s) m := by
        change (Finsupp.single i a + s).sum (fun _ n ↦ n) = _
        exact Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
      have hdeg2 : s.degree = ∑ m : Fin d, s m := by
        change s.sum (fun _ n ↦ n) = _
        exact Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
      have hdeg : (Finsupp.single i a + s).degree = a + s.degree := by
        rw [hdeg1, hdeg2]
        simp [Finsupp.coe_add, Finset.sum_add_distrib, Finsupp.single_apply]
      rw [hdeg] at hs
      clear hdeg hdeg1 hdeg2 ha
      induction a generalizing k j with
      | zero =>
        simp only [zero_add, Finsupp.single_zero] at hs ⊢
        exact ih k hs j
      | succ n ihn =>
        have hstep : (MvPolynomial.monomial (Finsupp.single i (n + 1) + s) (1 : ℝ)) =
            MvPolynomial.X i * MvPolynomial.monomial (Finsupp.single i n + s) (1 : ℝ) := by
          change MvPolynomial.monomial (Finsupp.single i (n + 1) + s) 1 =
            MvPolynomial.monomial (Finsupp.single i 1) 1 *
              MvPolynomial.monomial (Finsupp.single i n + s) 1
          rw [MvPolynomial.monomial_mul_monomial, one_mul, ← add_assoc,
            add_comm (Finsupp.single i 1), ← Finsupp.single_add]
        have hgoal : ∀ (q : MvPolynomial (Fin d) ℝ),
            q = (fun x ↦ MvPolynomial.monomial x (1 : ℝ)) (Finsupp.single i (n + 1) + s) →
            ∀ j, (evalLineMvPoly x₀ q).coeff j ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k := by
          rintro _ rfl j
          rw [show (fun x ↦ MvPolynomial.monomial x (1 : ℝ)) (Finsupp.single i (n + 1) + s) =
            MvPolynomial.X i * MvPolynomial.monomial (Finsupp.single i n + s) 1 from hstep,
            map_mul]
          have hX : evalLineMvPoly x₀ (MvPolynomial.X i) =
              Polynomial.C (MvPolynomial.C (x₀ i)) +
                Polynomial.C (MvPolynomial.X i - MvPolynomial.C (x₀ i)) * Polynomial.X := by
            simp [evalLineMvPoly]
          rw [hX, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
          have hprev : ∀ m, (evalLineMvPoly x₀ (MvPolynomial.monomial
              (Finsupp.single i n + s) 1)).coeff m ∈
              MvPolynomial.restrictTotalDegree (Fin d) ℝ (k - 1) :=
            fun m ↦ ihn (k - 1) (by omega) m
          have hc0 : MvPolynomial.C (x₀ i) *
              (evalLineMvPoly x₀ (MvPolynomial.monomial (Finsupp.single i n + s) 1)).coeff j ∈
              MvPolynomial.restrictTotalDegree (Fin d) ℝ k := by
            rw [← MvPolynomial.smul_eq_C_mul]
            exact MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ (Nat.sub_le k 1)
              (Submodule.smul_mem _ (x₀ i) (hprev j))
          refine Submodule.add_mem _ hc0 ?_
          have hl1 : ∀ q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (k - 1),
              (MvPolynomial.X i - MvPolynomial.C (x₀ i)) * q ∈
                MvPolynomial.restrictTotalDegree (Fin d) ℝ k := by
            intro q hq
            rw [sub_mul, MvPolynomial.C_mul']
            refine Submodule.sub_mem _ ?_
              (MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ (Nat.sub_le k 1)
                (Submodule.smul_mem _ (x₀ i) hq))
            rw [MvPolynomial.mem_restrictTotalDegree] at hq ⊢
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            have hXi : (MvPolynomial.X i : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 :=
              (MvPolynomial.totalDegree_X (R := ℝ) i).le
            omega
          cases j with
          | zero =>
            rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero]
            exact Submodule.zero_mem _
          | succ m =>
            rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
            exact hl1 _ (hprev m)
        exact hgoal _ rfl j
  | zero => intro j; simp
  | add x y _ _ hx hy =>
    intro j
    change ((evalLineMvPoly x₀) (x + y)).coeff j ∈ _
    rw [map_add, Polynomial.coeff_add]
    exact Submodule.add_mem _ (hx j) (hy j)
  | smul c x _ hx =>
    intro j
    change ((evalLineMvPoly x₀) (c • x)).coeff j ∈ _
    rw [map_smul, AddMonoidAlgebra.coeff_smul_apply]
    exact Submodule.smul_mem _ c (hx j)

private lemma eval_evalLineMvPoly {d : ℕ} (x₀ x : Fin d → ℝ) (t : ℝ)
    (r : MvPolynomial (Fin d) ℝ) :
    ((evalLineMvPoly x₀ r).map (MvPolynomial.eval x)).eval t =
      MvPolynomial.eval (fun i ↦ x₀ i + t * (x i - x₀ i)) r := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    simp [evalLineMvPoly, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    simp only [evalLineMvPoly, MvPolynomial.aeval_X, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    ring

private lemma exists_poly_integral_line {d k : ℕ} (x₀ : Fin d → ℝ)
    {r : MvPolynomial (Fin d) ℝ} (hr : r ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k) :
    ∃ Q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k,
      ∀ x : Fin d → ℝ,
        (∫ t in (0 : ℝ)..1, MvPolynomial.eval (fun i ↦ x₀ i + t * (x i - x₀ i)) r) =
          MvPolynomial.eval x Q := by
  let R := evalLineMvPoly x₀ r
  let Q : MvPolynomial (Fin d) ℝ :=
    ∑ j ∈ R.support, MvPolynomial.C (((j : ℝ) + 1)⁻¹) * R.coeff j
  refine ⟨Q, Submodule.sum_mem _ fun j _ ↦ ?_, fun x ↦ ?_⟩
  · rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (evalLineMvPoly_coeff_mem_restrictTotalDegree x₀ k r hr j)
  · have hpt : (fun t : ℝ ↦ MvPolynomial.eval (fun i ↦ x₀ i + t * (x i - x₀ i)) r) =
        fun t ↦ ∑ j ∈ R.support, MvPolynomial.eval x (R.coeff j) * t ^ j := by
      ext t
      rw [← eval_evalLineMvPoly x₀ x t r, Polynomial.eval_eq_sum, Polynomial.sum_def]
      refine (Finset.sum_subset (Polynomial.support_map_subset _ _) fun j _ hj ↦ ?_).trans ?_
      · rw [Polynomial.notMem_support_iff.mp hj, zero_mul]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (R.map (MvPolynomial.eval x)).coeff j * t ^ j =
          MvPolynomial.eval x (R.coeff j) * t ^ j
        rw [Polynomial.coeff_map]
    rw [hpt, intervalIntegral.integral_finsetSum]
    · simp only [Q, map_sum, map_mul, MvPolynomial.eval_C]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hid : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ s ^ (j + 1) / ((j : ℝ) + 1)) (t ^ j) t := fun t _ ↦ by
        convert (hasDerivAt_pow (j + 1) t).div_const ((j : ℝ) + 1) using 1
        push_cast; field_simp
      have hpow : ∫ t in (0 : ℝ)..1, t ^ j = ((j : ℝ) + 1)⁻¹ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hid
          ((continuous_pow j).intervalIntegrable 0 1)]
        simp [one_div]
      rw [intervalIntegral.integral_const_mul, hpow, mul_comm]
    · exact fun j _ ↦ (continuous_const.mul (continuous_pow j)).intervalIntegrable 0 1

/-- Any smooth function `g` on a nonempty open convex domain `Ω ⊆ Euc[d]` satisfying
`iteratedFDeriv ℝ (k + 1) g = 0` on `Ω` agrees on `Ω` with a polynomial in
`Module.polyFunSubmodule Euc[d] k`. -/
theorem exists_polyFunSubmodule_eqOn_of_iteratedFDeriv_eq_zero {d : ℕ} :
    ∀ (k : ℕ) {Ω : Set Euc[d]} (_hopen : IsOpen Ω) (_hconv : Convex ℝ Ω)
      (_hne : Ω.Nonempty) {g : Euc[d] → ℝ},
      ContDiffOn ℝ (k + 1) g Ω →
      (∀ x ∈ Ω, iteratedFDeriv ℝ (k + 1) g x = 0) →
      ∃ p ∈ Module.polyFunSubmodule Euc[d] k, EqOn g (p : Euc[d] → ℝ) Ω
  | 0, Ω, hopen, hconv, ⟨x₀, hx₀⟩, g, hg, hzero => by
    have hfd : ∀ x ∈ Ω, fderivWithin ℝ g Ω x = 0 := fun x hx ↦ by
      rw [fderivWithin_of_isOpen hopen hx]
      ext v
      have h0 := congrArg (fun M ↦ M ![v]) (hzero x hx)
      simpa [iteratedFDeriv_one_apply] using h0
    have hconst : ∀ x ∈ Ω, g x = g x₀ := fun x hx ↦
      hconv.is_const_of_fderivWithin_eq_zero (hg.differentiableOn (by simp)) hfd hx hx₀
    refine ⟨fun _ ↦ g x₀, ?_, hconst⟩
    exact Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨MvPolynomial.C (g x₀), (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp),
        fun _ ↦ by simp⟩
  | k + 1, Ω, hopen, hconv, ⟨x₀, hx₀⟩, g, hg, hzero => by
    have hfd_at : ∀ x ∈ Ω, ContDiffAt ℝ (k + 1) (fderiv ℝ g) x := fun x hx ↦
      (hg.contDiffAt (hopen.mem_nhds hx)).fderiv_right (by norm_cast)
    have ih_l : ∀ l : Fin d, ∃ p ∈ Module.polyFunSubmodule Euc[d] k,
        EqOn (fun x ↦ fderiv ℝ g x (EuclideanSpace.single l 1)) (p : Euc[d] → ℝ) Ω := by
      intro l
      let e_l := EuclideanSpace.single l (1 : ℝ)
      let L : (Euc[d] →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e_l
      let g_l : Euc[d] → ℝ := fun x ↦ fderiv ℝ g x e_l
      have hg_l_cd : ContDiffOn ℝ (k + 1) g_l Ω := fun x hx ↦
        (L.contDiff.contDiffAt.comp x (hfd_at x hx)).contDiffWithinAt
      refine exists_polyFunSubmodule_eqOn_of_iteratedFDeriv_eq_zero k hopen hconv ⟨x₀, hx₀⟩
        hg_l_cd fun x hx ↦ ?_
      rw [← norm_eq_zero]
      refine le_antisymm ?_ (norm_nonneg _)
      calc ‖iteratedFDeriv ℝ (k + 1) g_l x‖
          ≤ ‖L‖ * ‖iteratedFDeriv ℝ (k + 1) (fderiv ℝ g) x‖ :=
            L.norm_iteratedFDeriv_comp_left (hfd_at x hx) le_rfl
        _ = ‖L‖ * ‖iteratedFDeriv ℝ (k + 2) g x‖ := by rw [norm_iteratedFDeriv_fderiv]
        _ = 0 := by rw [hzero x hx, norm_zero, mul_zero]
    choose p hp_mem hp_eq using ih_l
    choose r hr_deg hr_eq using fun l : Fin d ↦
      Module.mem_polyFunSubmodule_euclidean_iff.mp (hp_mem l)
    choose Q hQ_deg hQ_eq using fun l : Fin d ↦ exists_poly_integral_line x₀.ofLp (hr_deg l)
    let R_tot : MvPolynomial (Fin d) ℝ := MvPolynomial.C (g x₀) +
      ∑ l : Fin d, (MvPolynomial.X l - MvPolynomial.C (x₀.ofLp l)) * Q l
    have hR_deg : R_tot ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1) := by
      refine Submodule.add_mem _ (MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ (Nat.zero_le _)
          ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)))
        (Submodule.sum_mem _ fun l _ ↦ ?_)
      rw [sub_mul, MvPolynomial.C_mul']
      refine Submodule.sub_mem _ ?_ (MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ (Nat.le_succ k)
          (Submodule.smul_mem _ (x₀.ofLp l) (hQ_deg l)))
      rw [MvPolynomial.mem_restrictTotalDegree]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hQl := (MvPolynomial.mem_restrictTotalDegree (Fin d) k (Q l)).mp (hQ_deg l)
      have hXl : (MvPolynomial.X l : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_X (R := ℝ) l).le
      omega
    refine ⟨fun x ↦ MvPolynomial.eval x.ofLp R_tot,
      Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨R_tot, hR_deg, fun _ ↦ rfl⟩, fun x hx ↦ ?_⟩
    let γ : ℝ → Euc[d] := fun t ↦ x₀ + t • (x - x₀)
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ by
      have hcomb : γ t = (1 - t) • x₀ + t • x := by
        simp only [γ, smul_sub, sub_smul, one_smul]; module
      rw [hcomb]
      exact hconv hx₀ hx (by linarith [ht.1, ht.2]) ht.1 (by ring)
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ g (γ s)) (fderiv ℝ g (γ t) (x - x₀)) t := fun t ht ↦ by
      have hdiff : HasFDerivAt g (fderiv ℝ g (γ t)) (γ t) :=
        ((hg.contDiffAt (hopen.mem_nhds (hγ_mem t ht))).differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt γ (x - x₀) t := by
        simpa [γ] using ((hasDerivAt_id t).smul_const (x - x₀)).const_add x₀
      exact hdiff.comp_hasDerivAt t hline
    have hderiv_eq : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ g (γ t) (x - x₀) =
        ∑ l : Fin d, ((x.ofLp l - x₀.ofLp l) *
          MvPolynomial.eval (fun i ↦ x₀.ofLp i + t * (x.ofLp i - x₀.ofLp i)) (r l)) := by
      intro t ht
      have hvec : x - x₀ = ∑ l : Fin d, (x.ofLp l - x₀.ofLp l) • EuclideanSpace.single l 1 := by
        ext i
        simp [WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, Pi.single_apply]
      rw [hvec, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hpl : fderiv ℝ g (γ t) (EuclideanSpace.single l 1) = p l (γ t) :=
        hp_eq l (hγ_mem t ht)
      rw [map_smul, smul_eq_mul, hpl, hr_eq l (γ t)]
      have hcoord : (γ t).ofLp = fun i ↦ x₀.ofLp i + t * (x.ofLp i - x₀.ofLp i) := by
        ext i; simp [γ, smul_eq_mul]
      rw [hcoord]
    have hcont_l : ∀ l : Fin d, Continuous fun t : ℝ ↦
        (x.ofLp l - x₀.ofLp l) *
          MvPolynomial.eval (fun i ↦ x₀.ofLp i + t * (x.ofLp i - x₀.ofLp i)) (r l) :=
      fun l ↦ continuous_const.mul ((continuous_mvPolynomial_eval (r l)).comp
        (continuous_pi fun i ↦ continuous_const.add (continuous_id.mul continuous_const)))
    have hcont_d : ContinuousOn (fun t ↦ fderiv ℝ g (γ t) (x - x₀)) (Icc 0 1) := by
      have hcont_d' : ContinuousOn (fun t ↦ ∑ l : Fin d, ((x.ofLp l - x₀.ofLp l) *
          MvPolynomial.eval (fun i ↦ x₀.ofLp i + t * (x.ofLp i - x₀.ofLp i)) (r l))) (Icc 0 1) :=
        Continuous.continuousOn (continuous_finsetSum Finset.univ fun l _ ↦ hcont_l l)
      exact hcont_d'.congr fun t ht ↦ hderiv_eq t ht
    have hftc' := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv t (by simpa [uIcc_of_le zero_le_one] using ht))
      (hcont_d.intervalIntegrable_of_Icc zero_le_one)
    have hγ0 : γ 0 = x₀ := by simp [γ]
    have hγ1 : γ 1 = x := by simp [γ]
    rw [hγ0, hγ1] at hftc'
    have hint_eq : ∫ t in (0 : ℝ)..1, fderiv ℝ g (γ t) (x - x₀) =
        ∑ l : Fin d, (x.ofLp l - x₀.ofLp l) * MvPolynomial.eval x.ofLp (Q l) := by
      have hcongr : EqOn (fun t ↦ fderiv ℝ g (γ t) (x - x₀))
          (fun t ↦ ∑ l : Fin d, ((x.ofLp l - x₀.ofLp l) *
            MvPolynomial.eval (fun i ↦ x₀.ofLp i + t * (x.ofLp i - x₀.ofLp i)) (r l)))
          (uIcc 0 1) := fun t ht ↦ hderiv_eq t (by simpa [uIcc_of_le zero_le_one] using ht)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, hQ_eq l x.ofLp]
      · exact fun l _ ↦ (hcont_l l).intervalIntegrable 0 1
    simp only [R_tot, map_add, MvPolynomial.eval_C, map_sum, map_mul, map_sub, MvPolynomial.eval_X]
    linarith

/-- On any nonempty open convex set `Ω : Opens Euc[d]`, if `Wkp.iteratedGradient k u = 0`, then
`Wkp.value (k + 1) u` agrees almost everywhere on `Ω` with a polynomial of degree at most `k`. -/
theorem exists_polyFunSubmodule_ae_eq_of_iteratedGradient_eq_zero {d : ℕ} {Ω : Opens Euc[d]}
    (hconv : Convex ℝ (Ω : Set Euc[d])) (hne : (Ω : Set Euc[d]).Nonempty)
    (k : ℕ) {u : Wkp volume Ω 2 (k + 1)} (hu : Wkp.iteratedGradient k u = 0) :
    ∃ p ∈ Module.polyFunSubmodule Euc[d] k,
      (Wkp.value (k + 1) u : Euc[d] → ℝ) =ᵐ[volume.restrict (Ω : Set Euc[d])] (p : Euc[d] → ℝ) := by
  obtain ⟨g, hg, hug, hzero⟩ := exists_contDiff_ae_eq_of_iteratedGradient_eq_zero k hu
  obtain ⟨p, hp, hgp⟩ := exists_polyFunSubmodule_eqOn_of_iteratedFDeriv_eq_zero k Ω.isOpen hconv hne
    (hg.of_le (by simp)) hzero
  refine ⟨p, hp, hug.trans ?_⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact hgp hx

end PolynomialKernel

end FiniteElement

end
