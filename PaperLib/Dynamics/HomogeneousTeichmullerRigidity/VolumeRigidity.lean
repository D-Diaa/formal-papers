/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Orientation.Quotient
public import TauCeti.Geometry.Manifold.Orientation.Sign
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.Sard.EqualDimension
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BarycenterDerivative
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BarycenterRigidity
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HyperbolicUniformization
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RiemannianCovering

/-!
# Quotient Hyperbolic Manifolds, Proper Homotopy Degree, and BCG Volume Rigidity

This file builds the quotient-manifold geometry, homological degree surjectivity, and the
Besson–Courtois–Gallot (BCG) volume-to-global-isometry rigidity engine over
`E := EuclideanSpace ℝ (Fin d)` and `V := WithLp 2 (E × ℝ)` (so `UpperHalfSpace E` and its
quotients live in `Type 0`, matching `TauCeti.HomologicalOrientation`):

1. **Quotient manifold setup & orientation descent**:
   - Action of `SpecialOrthochronousLorentz V` (and any discrete freely acting subgroup `Γ`) on
     `UpperHalfSpace E`, with `ContMDiffConstSMul`, `ProperlyDiscontinuousSMul`, and `IsCancelSMul`.
   - `TauCeti.HyperbolicQuotient Γ`: the smooth Riemannian quotient manifold `UpperHalfSpace E ⧸ Γ`
     equipped with the descended hyperbolic metric `TauCeti.quotientHyperbolicMetric Γ`.
   - `TauCeti.upperHalfSpaceOrientation`,
     `TauCeti.isOrientationPreservingAt_lorentzToUpperHalfSpaceIsom`, and
     `TauCeti.quotientOrientation Γ`: every `g ∈ SO⁺(V)` preserves the standard orientation of
     `UpperHalfSpace E`, descending an orientation to `HyperbolicQuotient Γ`.
2. **Proper homotopy surjectivity**:
   - `TauCeti.surjective_of_proper_homotopy_inverse`: if `Fbar : C(Q(Γ₁), Q(Γ₂))` and
     `Gbar : C(Q(Γ₂), Q(Γ₁))` are proper continuous maps such that `Fbar ∘ Gbar` is properly
     homotopic to `id`, then `Fbar` is surjective.
3. **BCG volume-to-global-isometry rigidity engine**:
   - `TauCeti.riemannianVolume_le_of_bcg_surjective`: if the descended BCG map `F̄` is surjective,
     then `Vol(Q(Γ₂)) ≤ ∫⁻ y, bcgQuotientJac f y ∂Vol(Q(Γ₁)) ≤ Vol(Q(Γ₁))`.
   - `TauCeti.bcgMap_eq_lorentz_of_surjective`: if both descended BCG maps `F̄` and `Ḡ` between
     finite-volume quotients (`2 ≤ d`) are surjective, then `bcgMapUpperHalfSpace f` is a global
     hyperbolic isometry `lorentzToUpperHalfSpaceIsom h` conjugating `Γ₁` onto `Γ₂` via `φ`.
-/

@[expose] public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Real

namespace TauCeti

/-! ### 1. Action of `SO⁺(V)` and Discrete Subgroups on `UpperHalfSpace E` -/

section ActionSetup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Left action of `SpecialOrthochronousLorentz (WithLp 2 (E × ℝ))` on `UpperHalfSpace E` via
`lorentzToUpperHalfSpaceIsom`. -/
instance instMulActionSpecialOrthochronousLorentzUpperHalfSpace :
    MulAction (SpecialOrthochronousLorentz (WithLp 2 (E × ℝ))) (UpperHalfSpace E) where
  smul g p := lorentzToUpperHalfSpaceIsom g.1 p
  one_smul p := by
    change lorentzToUpperHalfSpaceIsom (1 : OrthochronousLorentz (WithLp 2 (E × ℝ))) p = p
    rw [lorentzToUpperHalfSpaceIsom_apply, one_smul, hyperboloidToUpperHalfSpace_cayley]
  mul_smul g₁ g₂ p := by
    change lorentzToUpperHalfSpaceIsom (g₁.1 * g₂.1) p =
      lorentzToUpperHalfSpaceIsom g₁.1 (lorentzToUpperHalfSpaceIsom g₂.1 p)
    simp only [lorentzToUpperHalfSpaceIsom_apply, cayley_hyperboloidToUpperHalfSpace, mul_smul]

@[simp] theorem specialLorentz_smul_upperHalfSpace
    (g : SpecialOrthochronousLorentz (WithLp 2 (E × ℝ))) (p : UpperHalfSpace E) :
    g • p = lorentzToUpperHalfSpaceIsom g.1 p := rfl

@[simp] theorem subgroupSpecialLorentz_smul_upperHalfSpace
    {Γ : Subgroup (SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)))}
    (γ : Γ) (p : UpperHalfSpace E) :
    γ • p = lorentzToUpperHalfSpaceIsom γ.1.1 p := rfl

instance instContMDiffConstSMulSpecialLorentzUpperHalfSpace :
    ContMDiffConstSMul 𝓘(ℝ, WithLp 2 (E × ℝ)) ∞
      (SpecialOrthochronousLorentz (WithLp 2 (E × ℝ))) (UpperHalfSpace E) where
  contMDiff_const_smul g := (lorentzToUpperHalfSpaceIsom g.1).contMDiff_toFun

instance instContMDiffConstSMulSubgroupUpperHalfSpace
    (Γ : Subgroup (SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)))) :
    ContMDiffConstSMul 𝓘(ℝ, WithLp 2 (E × ℝ)) ∞ Γ (UpperHalfSpace E) where
  contMDiff_const_smul γ := (lorentzToUpperHalfSpaceIsom γ.1.1).contMDiff_toFun

instance instContMDiffConstSMulOneSubgroupUpperHalfSpace
    (Γ : Subgroup (SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)))) :
    ContMDiffConstSMul 𝓘(ℝ, WithLp 2 (E × ℝ)) 1 Γ (UpperHalfSpace E) where
  contMDiff_const_smul γ :=
    (lorentzToUpperHalfSpaceIsom γ.1.1).contMDiff_toFun.of_le (by simp)

instance instContinuousConstSMulSubgroupUpperHalfSpace
    (Γ : Subgroup (SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)))) :
    ContinuousConstSMul Γ (UpperHalfSpace E) where
  continuous_const_smul γ := (lorentzToUpperHalfSpaceIsom γ.1.1).contMDiff_toFun.continuous

/-- A freely acting subgroup of `SO⁺` acts cancellatively on `UpperHalfSpace E`. -/
theorem isCancelSMul_of_free
    {Γ : Subgroup (SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)))}
    (hfree : ∀ γ : Γ, γ ≠ 1 → ∀ x : UpperHalfSpace E,
      lorentzToUpperHalfSpaceIsom γ.1.1 x ≠ x) :
    IsCancelSMul Γ (UpperHalfSpace E) := by
  refine ⟨fun {γ₁ γ₂} {x} h ↦ ?_⟩
  by_contra hne
  have h1 : γ₂⁻¹ * γ₁ ≠ 1 := fun heq ↦ hne (inv_mul_eq_one.mp heq).symm
  refine hfree (γ₂⁻¹ * γ₁) h1 x ?_
  change (γ₂⁻¹ * γ₁) • x = x
  rw [mul_smul, h, inv_smul_smul]

/-- Every discrete subgroup `Γ ≤ SO⁺(WithLp 2 (E × ℝ))` acts properly discontinuously on
`UpperHalfSpace E`. -/
instance instProperlyDiscontinuousSMulSubgroupUpperHalfSpace [FiniteDimensional ℝ E]
    (Γ : Subgroup (SpecialOrthochronousLorentz (WithLp 2 (E × ℝ)))) [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ (UpperHalfSpace E) where
  finite_disjoint_inter_image {K₁ K₂} hK₁ hK₂ := by
    let V := WithLp 2 (E × ℝ)
    let e := specialLorentzHomeomorphUpperHalfSpaceProdK (E := E)
    have he_fst : ∀ g : SpecialOrthochronousLorentz V,
        (e g).1 = lorentzToUpperHalfSpaceIsom g.1 (upperHalfSpaceBasePoint (E := E)) := fun g ↦ rfl
    let S₂ : Set (SpecialOrthochronousLorentz V) := e ⁻¹' (K₂ ×ˢ Set.univ)
    have hS₂ : IsCompact S₂ := e.isClosedEmbedding.isCompact_preimage (hK₂.prod isCompact_univ)
    let σ := upperHalfSpaceIwasawaSection (E := E)
    let S₁ : Set (SpecialOrthochronousLorentz V) := Inv.inv '' (σ '' K₁)
    have hS₁ : IsCompact S₁ :=
      (hK₁.image continuous_upperHalfSpaceIwasawaSection).image continuous_inv
    let S : Set (SpecialOrthochronousLorentz V) := (fun p : _ × _ ↦ p.1 * p.2) '' (S₂ ×ˢ S₁)
    have hS : IsCompact S := (hS₂.prod hS₁).image continuous_mul
    have _ : T2Space (OrthochronousLorentz V) := by
      refine ⟨fun g₁ g₂ hne ↦ ?_⟩
      have hne' : g₁.toCLM ≠ g₂.toCLM := fun h ↦
        hne (OrthochronousLorentz.ext fun v ↦ congrArg (fun T ↦ T v) h)
      obtain ⟨U, U', hUo, hU'o, h1U, h2U', hdisj⟩ := t2_separation hne'
      have hc := (OrthochronousLorentz.isInducing_toCLM (V := V)).continuous
      exact ⟨_, _, hUo.preimage hc, hU'o.preimage hc, h1U, h2U', hdisj.preimage _⟩
    have _ : T2Space (SpecialOrthochronousLorentz V) := inferInstance
    have hΓ_closed : IsClosed (Γ : Set (SpecialOrthochronousLorentz V)) :=
      Subgroup.isClosed_of_discreteTopology
    have hpre : IsCompact (((↑) : Γ → SpecialOrthochronousLorentz V) ⁻¹' S) :=
      hΓ_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hS
    refine hpre.finite_of_discrete.subset fun γ hγ ↦ ?_
    rcases hγ with ⟨y, ⟨x, hxK₁, rfl⟩, hyK₂⟩
    have hσx : lorentzToUpperHalfSpaceIsom (σ x).1 (upperHalfSpaceBasePoint (E := E)) = x := by
      rw [lorentzToUpperHalfSpaceIsom_apply]
      have h := upperHalfSpaceIwasawaSection_smul_base x
      rw [h, hyperboloidToUpperHalfSpace_cayley]
    have hprod_mem : γ.1 * σ x ∈ S₂ := by
      refine ⟨?_, Set.mem_univ _⟩
      rw [he_fst]
      change (γ.1 * σ x) • upperHalfSpaceBasePoint (E := E) ∈ K₂
      rw [mul_smul, specialLorentz_smul_upperHalfSpace, specialLorentz_smul_upperHalfSpace, hσx]
      exact hyK₂
    have hinv_mem : (σ x)⁻¹ ∈ S₁ := ⟨σ x, ⟨x, hxK₁, rfl⟩, rfl⟩
    exact ⟨(γ.1 * σ x, (σ x)⁻¹), ⟨hprod_mem, hinv_mem⟩, by group⟩

end ActionSetup

/-! ### 2. Quotient Hyperbolic Manifolds and Standard Orientation Descent -/

section QuotientManifold

variable {d : ℕ}

local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "ModV" => WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)

/-- The hyperbolic quotient manifold `UpperHalfSpace (EuclideanSpace ℝ (Fin d)) ⧸ Γ` in `Type 0`. -/
abbrev HyperbolicQuotient
    (Γ : Subgroup (SpecialOrthochronousLorentz (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)))) :
    Type :=
  MulAction.orbitRel.Quotient Γ (UpperHalfSpace (EuclideanSpace ℝ (Fin d)))

theorem finrank_withLp_euc (d : ℕ) :
    Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) = d + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × ℝ)).finrank_eq,
    Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

private theorem hyperbolicMetric_inner_eq (x : UpperHalfSpace Euc)
    (v w : TangentSpace 𝓘(ℝ, ModV) x) :
    (UpperHalfSpace.hyperbolicMetric (E := Euc)).metric.inner x v w = ⟪v, w⟫_ℝ := by
  have h1 : (UpperHalfSpace.hyperbolicMetric (E := Euc)).metric.inner x v w =
      (UpperHalfSpace.riemannianMetric (E := Euc)).inner x v w := by
    change (UpperHalfSpace.hyperbolicMetric (E := Euc)).metric.toRiemannianMetric.inner x v w =
      (UpperHalfSpace.riemannianMetric (E := Euc)).toRiemannianMetric.inner x v w
    rw [UpperHalfSpace.hyperbolicMetric_toRiemannianMetric]
  rw [h1, UpperHalfSpace.riemannianMetric_inner, UpperHalfSpace.inner_def]

/-- The hyperbolic metric on `UpperHalfSpace (EuclideanSpace ℝ (Fin d))` descended to
`HyperbolicQuotient Γ`. -/
def quotientHyperbolicMetric
    (Γ : Subgroup (SpecialOrthochronousLorentz ModV))
    [DiscreteTopology Γ] [IsCancelSMul Γ (UpperHalfSpace Euc)] :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ModV) ∞ ModV
      (fun y : HyperbolicQuotient Γ ↦ TangentSpace 𝓘(ℝ, ModV) y) :=
  (UpperHalfSpace.hyperbolicMetric (E := Euc)).metric.quotient (G := Γ) fun γ x v w ↦ by
    rw [hyperbolicMetric_inner_eq, hyperbolicMetric_inner_eq]
    have hsmul : (fun y : UpperHalfSpace Euc ↦ γ • y) = lorentzToUpperHalfSpaceIsom γ.1.1 :=
      funext fun _ ↦ rfl
    change ⟪mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) (fun y : UpperHalfSpace Euc ↦ γ • y) x v,
        mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) (fun y : UpperHalfSpace Euc ↦ γ • y) x w⟫_ℝ = ⟪v, w⟫_ℝ
    rw [hsmul]
    exact (lorentzToUpperHalfSpaceIsom γ.1.1).inner_mfderiv' x v w

instance instRiemannianBundleHyperbolicQuotient
    (Γ : Subgroup (SpecialOrthochronousLorentz ModV))
    [DiscreteTopology Γ] [IsCancelSMul Γ (UpperHalfSpace Euc)] :
    Bundle.RiemannianBundle (fun y : HyperbolicQuotient Γ ↦ TangentSpace 𝓘(ℝ, ModV) y) :=
  ⟨(quotientHyperbolicMetric Γ).toRiemannianMetric⟩

instance instIsContinuousRiemannianBundleHyperbolicQuotient
    (Γ : Subgroup (SpecialOrthochronousLorentz ModV))
    [DiscreteTopology Γ] [IsCancelSMul Γ (UpperHalfSpace Euc)] :
    IsContinuousRiemannianBundle ModV
      (fun y : HyperbolicQuotient Γ ↦ TangentSpace 𝓘(ℝ, ModV) y) :=
  instIsContinuousRiemannianBundle
    (quotientHyperbolicMetric Γ).toContinuousRiemannianMetric

instance instSecondCountableTopologyHyperbolicQuotient
    (Γ : Subgroup (SpecialOrthochronousLorentz ModV)) :
    SecondCountableTopology (HyperbolicQuotient Γ) :=
  ContinuousConstSMul.secondCountableTopology

instance instLindelofSpaceHyperbolicQuotient
    (Γ : Subgroup (SpecialOrthochronousLorentz ModV)) :
    LindelofSpace (HyperbolicQuotient Γ) :=
  inferInstance

instance instNonemptyHyperbolicQuotient
    (Γ : Subgroup (SpecialOrthochronousLorentz ModV)) :
    Nonempty (HyperbolicQuotient Γ) :=
  ⟨Quotient.mk _ (upperHalfSpaceBasePoint (E := Euc))⟩

instance instConnectedSpaceHyperbolicQuotient
    (Γ : Subgroup (SpecialOrthochronousLorentz ModV)) :
    ConnectedSpace (HyperbolicQuotient Γ) :=
  connectedSpace_iff_univ.mpr <| by
    have hcont : Continuous (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace Euc))) :=
      continuous_quotient_mk'
    simpa only [Set.image_univ, Quotient.mk_surjective.range_eq] using
      isConnected_univ.image _ hcont.continuousOn

/-- The orbit projection `UpperHalfSpace (EuclideanSpace ℝ (Fin d)) → HyperbolicQuotient Γ` is a
smooth local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_quotientMk
    (Γ : Subgroup (SpecialOrthochronousLorentz ModV))
    [DiscreteTopology Γ] [IsCancelSMul Γ (UpperHalfSpace Euc)] :
    IsLocalRiemannianIsometry 𝓘(ℝ, ModV) 𝓘(ℝ, ModV)
      (Quotient.mk (MulAction.orbitRel Γ (UpperHalfSpace Euc))) where
  contMDiff := (isLocalDiffeomorph_quotientMk (G := Γ) (I := 𝓘(ℝ, ModV)) (n := ∞)).contMDiff
  isInvertible_mfderiv x :=
    (isLocalDiffeomorph_quotientMk (G := Γ) (I := 𝓘(ℝ, ModV)) (n := ∞) x).isInvertible_mfderiv
      (by simp)
  inner_mfderiv x v w := by
    change (quotientHyperbolicMetric Γ).inner (Quotient.mk _ x)
        (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) (Quotient.mk _) x v)
        (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) (Quotient.mk _) x w) = ⟪v, w⟫_ℝ
    rw [quotientHyperbolicMetric, Bundle.ContMDiffRiemannianMetric.quotient_inner_mfderiv,
      hyperbolicMetric_inner_eq]

/-- Standard linear orientation on `WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)` indexed by
`Fin (d + 1)`. -/
def modelOrientation (d : ℕ) :
    _root_.Orientation ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (Fin (d + 1)) :=
  (Module.finBasisOfFinrankEq ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
    (finrank_withLp_euc d)).orientation

/-- The differential of `UpperHalfSpace.coe` is invertible at every point. -/
theorem isInvertible_mfderiv_upperHalfSpace_coe (x : UpperHalfSpace Euc) :
    (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) (UpperHalfSpace.coe (E := Euc)) x).IsInvertible := by
  let s : Set ModV := {p : ModV | 0 < p.snd}
  have hs_open : IsOpen s := isOpen_lt continuous_const (WithLp.sndL 2 ℝ Euc ℝ).continuous
  have hx_mem : (x : ModV) ∈ s := by
    change 0 < (x : ModV).snd
    rw [UpperHalfSpace.snd_coe]
    exact UpperHalfSpace.height_pos x
  let _ : DecidablePred (fun p : ModV ↦ 0 < p.snd) := Classical.decPred _
  let g : ModV → UpperHalfSpace Euc := fun p ↦ if hp : 0 < p.snd then UpperHalfSpace.mk p hp else x
  have hg_coe : EqOn (UpperHalfSpace.coe ∘ g) id s := fun p hp ↦ by
    change UpperHalfSpace.coe (if h : 0 < p.snd then UpperHalfSpace.mk p h else x) = p
    split_ifs with h
    · exact UpperHalfSpace.coe_mk p h
    · exact absurd hp h
  have hg_cd : ContMDiffAt 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) ∞ g (x : ModV) := by
    have hcomp_cd : ContMDiffOn 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) ∞ (UpperHalfSpace.coe ∘ g) s :=
      contMDiffOn_id.congr hg_coe
    have h1 : ContMDiff 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) ∞
        (fun q : (⟨s, hs_open⟩ : TopologicalSpace.Opens ModV) ↦ UpperHalfSpace.coe (g q.1)) :=
      fun q ↦ (hcomp_cd.contMDiffAt (hs_open.mem_nhds q.2)).comp q (contMDiff_subtype_val q)
    have h2 : ContMDiff 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) ∞
        (fun q : (⟨s, hs_open⟩ : TopologicalSpace.Opens ModV) ↦ g q.1) :=
      (UpperHalfSpace.contMDiff_coe_comp_iff).mp h1
    have hloc := (isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ModV))
      (U := (⟨s, hs_open⟩ : TopologicalSpace.Opens ModV)) (n := ∞) ⟨(x : ModV), hx_mem⟩)
    have hcomp2 : ContMDiffAt 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) ∞
        ((fun q : (⟨s, hs_open⟩ : TopologicalSpace.Opens ModV) ↦ g q.1) ∘ hloc.localInverse)
        (x : ModV) :=
      (h2 _).comp _ hloc.contMDiffAt_localInverse
    refine hcomp2.congr_of_eventuallyEq ?_
    filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source] with z hz
    simp only [Function.comp_apply]
    exact congrArg g (hloc.localInverse_right_inv hz).symm
  have hleft : g ∘ UpperHalfSpace.coe = id := funext fun y ↦ by
    have hy : 0 < (y : ModV).snd := UpperHalfSpace.snd_coe y ▸ UpperHalfSpace.height_pos y
    change (if hp : 0 < (y : ModV).snd then UpperHalfSpace.mk (y : ModV) hp else x) = y
    split_ifs
    exact UpperHalfSpace.coe_injective (UpperHalfSpace.coe_mk (y : ModV) hy)
  have hinv_comp : (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) (g ∘ UpperHalfSpace.coe) x).IsInvertible := by
    rw [hleft, mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  exact (isInvertible_mfderiv_of_isInvertible_mfderiv_comp rfl
    (hg_cd.mdifferentiableAt (by simp))
    ((UpperHalfSpace.contMDiff_coe (E := Euc)).mdifferentiableAt (by simp)) hinv_comp).1

/-- Standard smooth orientation on `UpperHalfSpace (EuclideanSpace ℝ (Fin d))`, pulled back from
`WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)` along `UpperHalfSpace.coe`. -/
def upperHalfSpaceOrientation (d : ℕ) :
    Manifold.Orientation 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))
      (UpperHalfSpace (EuclideanSpace ℝ (Fin d))) (Fin (d + 1)) :=
  (Manifold.Orientation.model (modelOrientation d)
      (by rw [Fintype.card_fin, finrank_withLp_euc])).pullback
    ((UpperHalfSpace.contMDiff_coe (E := EuclideanSpace ℝ (Fin d))).of_le (by simp))
    isInvertible_mfderiv_upperHalfSpace_coe
    (by rw [Fintype.card_fin, finrank_withLp_euc])

private theorem isOrientationPreservingAt_model_of_det_fderiv_pos
    {o : Manifold.Orientation 𝓘(ℝ, ModV) ModV (Fin (d + 1))}
    {F : ModV → ModV} {v : ModV} (hdet : 0 < (fderiv ℝ F v).det) :
    o.IsOrientationPreservingAt o F v := by
  let D : ModV ≃L[ℝ] ModV := (fderiv ℝ F v).toContinuousLinearEquivOfDetNeZero hdet.ne'
  refine (Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq o o F v D ?_).mpr ?_
  · rw [mfderiv_eq_fderiv]
    exact (fderiv ℝ F v).coe_toContinuousLinearEquivOfDetNeZero hdet.ne'
  · rw [Manifold.Orientation.orientationAt_eq_orientationAt o (F v) v]
    exact (_root_.Orientation.map_eq_iff_det_pos _ _ o.card_eq).mpr hdet

private theorem isOrientationPreservingAt_upperHalfSpace_of_det_pos
    {φ : UpperHalfSpace Euc → UpperHalfSpace Euc} {F : ModV → ModV} {x : UpperHalfSpace Euc}
    (hφ : MDifferentiableAt 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) φ x)
    (hcomp : UpperHalfSpace.coe ∘ φ = F ∘ UpperHalfSpace.coe)
    (hdet : 0 < (fderiv ℝ F (x : ModV)).det) :
    (upperHalfSpaceOrientation d).IsOrientationPreservingAt
      (upperHalfSpaceOrientation d) φ x := by
  let oM : Manifold.Orientation 𝓘(ℝ, ModV) ModV (Fin (d + 1)) :=
    Manifold.Orientation.model (modelOrientation d)
      (by rw [Fintype.card_fin, finrank_withLp_euc])
  have hcoe : ∀ p : UpperHalfSpace Euc,
      (upperHalfSpaceOrientation d).IsOrientationPreservingAt oM UpperHalfSpace.coe p :=
    fun p ↦ Manifold.Orientation.isOrientationPreservingAt_pullback oM
      ((UpperHalfSpace.contMDiff_coe (E := Euc)).of_le (by simp))
      isInvertible_mfderiv_upperHalfSpace_coe
      (by rw [Fintype.card_fin, finrank_withLp_euc]) p
  have hF : oM.IsOrientationPreservingAt oM F (x : ModV) :=
    isOrientationPreservingAt_model_of_det_fderiv_pos hdet
  have hcomp_pres :
      (upperHalfSpaceOrientation d).IsOrientationPreservingAt oM (UpperHalfSpace.coe ∘ φ) x := by
    rw [hcomp]
    exact hF.comp (hcoe x)
  exact (hcoe (φ x)).of_comp hcomp_pres hφ

private theorem isOrientationPreservingAt_lorentzUpperHorocycleSO (b : Euc)
    (x : UpperHalfSpace Euc) :
    (upperHalfSpaceOrientation d).IsOrientationPreservingAt (upperHalfSpaceOrientation d)
      (lorentzToUpperHalfSpaceIsom (lorentzUpperHorocycleSO b).1) x := by
  let c : ModV := WithLp.toLp 2 (b, 0)
  let F : ModV → ModV := fun p ↦ p + c
  have hcomp : UpperHalfSpace.coe ∘ lorentzToUpperHalfSpaceIsom (lorentzUpperHorocycleSO b).1 =
      F ∘ UpperHalfSpace.coe := funext fun p ↦ by
    change (lorentzToUpperHalfSpaceIsom (lorentzUpperHorocycle b) p : ModV) = (p : ModV) + c
    rw [lorentzUpperHorocycle_eq_similarity]
    have hsim := congrArg (fun Ψ : Isom 𝓘(ℝ, ModV) (UpperHalfSpace Euc) ↦ (Ψ p : ModV))
      (lorentzToUpperHalfSpaceIsomHom_similarity 1 one_pos (LinearIsometryEquiv.refl ℝ Euc) b)
    change (lorentzToUpperHalfSpaceIsom _ p : ModV) = _ at hsim
    rw [hsim]
    apply (WithLp.ext_iff 2).mpr
    refine Prod.ext ?_ ?_ <;> simp [UpperHalfSpace.coe_similarity_apply, c]
  have hfderiv : fderiv ℝ F (x : ModV) = ContinuousLinearMap.id ℝ ModV :=
    ((hasFDerivAt_id (x : ModV)).add (hasFDerivAt_const c (x : ModV))).congr_fderiv
      (by simp) |>.fderiv
  refine isOrientationPreservingAt_upperHalfSpace_of_det_pos
    ((lorentzToUpperHalfSpaceIsom _).contMDiff_toFun.mdifferentiable (by simp) x) hcomp ?_
  rw [hfderiv]
  change 0 < LinearMap.det (LinearMap.id (R := ℝ) (M := ModV))
  rw [LinearMap.det_id]
  exact zero_lt_one

private theorem isOrientationPreservingAt_lorentzBoostSO (t : ℝ) (x : UpperHalfSpace Euc) :
    (upperHalfSpaceOrientation d).IsOrientationPreservingAt (upperHalfSpaceOrientation d)
      (lorentzToUpperHalfSpaceIsom (lorentzBoostSO t).1) x := by
  let F : ModV → ModV := fun p ↦ Real.exp t • p
  have hcomp : UpperHalfSpace.coe ∘ lorentzToUpperHalfSpaceIsom (lorentzBoostSO t).1 =
      F ∘ UpperHalfSpace.coe := funext fun p ↦ by
    change (lorentzToUpperHalfSpaceIsom (lorentzBoost t) p : ModV) = Real.exp t • (p : ModV)
    rw [lorentzBoost_eq_similarity]
    have hsim := congrArg (fun Ψ : Isom 𝓘(ℝ, ModV) (UpperHalfSpace Euc) ↦ (Ψ p : ModV))
      (lorentzToUpperHalfSpaceIsomHom_similarity (Real.exp t) (Real.exp_pos t)
        (LinearIsometryEquiv.refl ℝ Euc) 0)
    change (lorentzToUpperHalfSpaceIsom _ p : ModV) = _ at hsim
    rw [hsim]
    apply (WithLp.ext_iff 2).mpr
    refine Prod.ext ?_ ?_ <;> simp [UpperHalfSpace.coe_similarity_apply]
  have hfderiv : fderiv ℝ F (x : ModV) = Real.exp t • ContinuousLinearMap.id ℝ ModV :=
    ((hasFDerivAt_id (x : ModV)).const_smul (Real.exp t)).fderiv
  refine isOrientationPreservingAt_upperHalfSpace_of_det_pos
    ((lorentzToUpperHalfSpaceIsom _).contMDiff_toFun.mdifferentiable (by simp) x) hcomp ?_
  rw [hfderiv]
  change 0 < LinearMap.det (Real.exp t • LinearMap.id (R := ℝ) (M := ModV))
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_pos (Real.exp_pos t) _

private theorem cayleyDeriv_basePoint_fst (u : ModV) :
    (cayleyDeriv (upperHalfSpaceBasePoint (E := Euc) : ModV) u).1 = 0 := by
  let p₀ := upperHalfSpaceBasePoint (E := Euc)
  have hp₀ : 0 < (p₀ : ModV).snd := UpperHalfSpace.snd_coe p₀ ▸ UpperHalfSpace.height_pos p₀
  have hcay_base : cayleyAmbient (p₀ : ModV) = (1, 0) :=
    cayleyToHyperboloid_basePoint (E := Euc)
  let h : ModV → ℝ := fun q ↦
    (cayleyAmbient q).1 ^ 2 - ⟪(cayleyAmbient q).2, (cayleyAmbient q).2⟫_ℝ
  have hev : h =ᶠ[𝓝 (p₀ : ModV)] fun _ ↦ (1 : ℝ) := by
    have hopen : IsOpen {q : ModV | 0 < q.snd} :=
      isOpen_lt continuous_const (WithLp.sndL 2 ℝ Euc ℝ).continuous
    filter_upwards [hopen.mem_nhds hp₀] with q hq
    have hform := (mem_hyperboloid.mp (cayleyAmbient_mem_hyperboloid hq)).2
    simpa only [h, minkowskiNormSq_def, real_inner_self_eq_norm_sq] using hform
  have hfst : HasFDerivAt (fun q : ModV ↦ (cayleyAmbient q).1)
      ((ContinuousLinearMap.fst ℝ ℝ ModV).comp (cayleyDeriv (p₀ : ModV))) (p₀ : ModV) :=
    (ContinuousLinearMap.fst ℝ ℝ ModV).hasFDerivAt.comp (p₀ : ModV)
      (hasFDerivAt_cayleyAmbient hp₀)
  have hsnd : HasFDerivAt (fun q : ModV ↦ (cayleyAmbient q).2)
      ((ContinuousLinearMap.snd ℝ ℝ ModV).comp (cayleyDeriv (p₀ : ModV))) (p₀ : ModV) :=
    (ContinuousLinearMap.snd ℝ ℝ ModV).hasFDerivAt.comp (p₀ : ModV)
      (hasFDerivAt_cayleyAmbient hp₀)
  have hderiv := (hfst.pow 2).sub (hsnd.inner ℝ hsnd)
  have hzero := (hderiv.congr_of_eventuallyEq hev.symm).unique
    (hasFDerivAt_const (1 : ℝ) (p₀ : ModV))
  have hu := congrArg (fun L : ModV →L[ℝ] ℝ ↦ L u) hzero
  have hu' : ((cayleyDeriv (p₀ : ModV)) u).1 = 0 := by simpa [hcay_base] using hu
  exact hu'

private theorem isOrientationPreservingAt_specialLorentzBaseStabilizer
    (k : specialLorentzBaseStabilizer ModV) (x : UpperHalfSpace Euc) :
    (upperHalfSpaceOrientation d).IsOrientationPreservingAt (upperHalfSpaceOrientation d)
      (lorentzToUpperHalfSpaceIsom k.1.1) x := by
  let φ := lorentzToUpperHalfSpaceIsom k.1.1
  let p₀ := upperHalfSpaceBasePoint (E := Euc)
  have hsign_const : IsLocallyConstant
      (Manifold.Orientation.orientationSign (upperHalfSpaceOrientation d)
        (upperHalfSpaceOrientation d) φ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    exact Manifold.Orientation.eventually_orientationSign_eq
      (φ.contMDiff_toFun.of_le (by simp) p)
      (φ.isLocalRiemannianIsometry.isInvertible_mfderiv p)
  rw [← Manifold.Orientation.orientationSign_eq_one_iff,
    hsign_const.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ x) (Set.mem_univ p₀),
    Manifold.Orientation.orientationSign_eq_one_iff]
  let F : ModV → ModV := cayleyInvAmbient ∘ (fun z ↦ k.1.1.toCLM z) ∘ cayleyAmbient
  have hcomp : UpperHalfSpace.coe ∘ φ = F ∘ UpperHalfSpace.coe :=
    funext fun p ↦ coe_hyperboloidToUpperHalfSpace _
  have hp₀ : 0 < (p₀ : ModV).snd := UpperHalfSpace.snd_coe p₀ ▸ UpperHalfSpace.height_pos p₀
  have hk_base : k.1.1 (1, 0) = (1, 0) := mem_specialLorentzBaseStabilizer_iff.mp k.2
  have hk_snd_zero : ∀ u : ModV, (k.1.1 (0, u)).1 = 0 := fun u ↦ by
    have h := k.1.1.lorentzForm_map (0, u) (1, 0)
    rw [hk_base] at h
    simpa [lorentzForm_apply] using h
  let R : ModV →ₗ[ℝ] ModV :=
    { toFun := fun u ↦ (k.1.1 (0, u)).2
      map_add' := fun u₁ u₂ ↦ by
        have : ((0 : ℝ), u₁ + u₂) = (0, u₁) + (0, u₂) := by simp
        rw [this, map_add]; rfl
      map_smul' := fun c u ↦ by
        have : ((0 : ℝ), c • u) = c • (0, u) := by simp
        rw [this, map_smul]; rfl }
  have hk_eq_prod : k.1.1.toCLM.toLinearMap =
      LinearMap.prodMap (LinearMap.id (R := ℝ) (M := ℝ)) R := by
    refine LinearMap.ext fun q ↦ ?_
    rcases q with ⟨t, u⟩
    have hdecomp : (t, u) = t • ((1 : ℝ), (0 : ModV)) + (0, u) := by simp
    refine Prod.ext ?_ ?_
    · change (k.1.1 (t, u)).1 = t
      rw [hdecomp, map_add, map_smul, hk_base, Prod.fst_add, Prod.smul_fst, hk_snd_zero u]
      simp
    · change (k.1.1 (t, u)).2 = (k.1.1 (0, u)).2
      rw [hdecomp, map_add, map_smul, hk_base, Prod.snd_add, Prod.smul_snd]
      simp
  have hdet_R : LinearMap.det R = 1 := by
    have hdet_k : LinearMap.det k.1.1.toCLM.toLinearMap = 1 := by
      have h := mem_specialOrthochronousLorentzSubgroup.mp k.1.2
      exact h
    rw [hk_eq_prod, LinearMap.det_prodMap, LinearMap.det_id, one_mul] at hdet_k
    exact hdet_k
  have hcay_base : cayleyAmbient (p₀ : ModV) = (1, 0) :=
    cayleyToHyperboloid_basePoint (E := Euc)
  have hinv_diff : DifferentiableAt ℝ (cayleyInvAmbient (E := Euc)) ((1 : ℝ), (0 : ModV)) := by
    have hne : ((1 : ℝ), (0 : ModV)).1 - ((1 : ℝ), (0 : ModV)).2.snd ≠ 0 := by simp
    exact (contDiffAt_cayleyInvAmbient (E := Euc) hne).differentiableAt (by simp)
  let A₂ : ModV →ₗ[ℝ] ModV :=
    (LinearMap.snd ℝ ℝ ModV).comp (cayleyDeriv (p₀ : ModV)).toLinearMap
  let B₂ : ModV →ₗ[ℝ] ModV :=
    (fderiv ℝ (cayleyInvAmbient (E := Euc)) ((1 : ℝ), (0 : ModV))).toLinearMap.comp
      (LinearMap.inr ℝ ℝ ModV)
  have hA_eq : ∀ u : ModV, cayleyDeriv (p₀ : ModV) u = (0, A₂ u) := fun u ↦
    Prod.ext (cayleyDeriv_basePoint_fst u) rfl
  have hBA : B₂.comp A₂ = LinearMap.id := by
    have hev : (cayleyInvAmbient ∘ cayleyAmbient) =ᶠ[𝓝 (p₀ : ModV)] id := by
      have hopen : IsOpen {q : ModV | 0 < q.snd} :=
        isOpen_lt continuous_const (WithLp.sndL 2 ℝ Euc ℝ).continuous
      filter_upwards [hopen.mem_nhds hp₀] with q hq
      let qU : UpperHalfSpace Euc := UpperHalfSpace.mk q hq
      have hqU : (qU : ModV) = q := UpperHalfSpace.coe_mk q hq
      have h1 : cayleyInvAmbient (cayleyAmbient (qU : ModV)) = (qU : ModV) := by
        simpa only [← coe_cayleyToHyperboloid, ← coe_hyperboloidToUpperHalfSpace] using
          congrArg UpperHalfSpace.coe (hyperboloidToUpperHalfSpace_cayley qU)
      simpa only [Function.comp_apply, id_eq, hqU] using h1
    have h1 : HasFDerivAt (cayleyInvAmbient ∘ cayleyAmbient)
        ((fderiv ℝ cayleyInvAmbient (1, 0)).comp (cayleyDeriv (p₀ : ModV))) (p₀ : ModV) := by
      have hinv' : HasFDerivAt cayleyInvAmbient (fderiv ℝ cayleyInvAmbient (1, 0))
          (cayleyAmbient (p₀ : ModV)) := by
        rw [hcay_base]; exact hinv_diff.hasFDerivAt
      exact hinv'.comp (p₀ : ModV) (hasFDerivAt_cayleyAmbient hp₀)
    have h2 := (h1.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (p₀ : ModV))
    refine LinearMap.ext fun u ↦ ?_
    have h3 : (fderiv ℝ cayleyInvAmbient (1, 0)) (cayleyDeriv (p₀ : ModV) u) = u :=
      congrArg (fun L : ModV →L[ℝ] ModV ↦ L u) h2
    rw [hA_eq u] at h3
    exact h3
  have hF_deriv : (fderiv ℝ F (p₀ : ModV)).toLinearMap = B₂.comp (R.comp A₂) := by
    have h1 : HasFDerivAt F ((fderiv ℝ cayleyInvAmbient (1, 0)).comp
        (k.1.1.toCLM.comp (cayleyDeriv (p₀ : ModV)))) (p₀ : ModV) := by
      have hmid : HasFDerivAt ((fun z ↦ k.1.1.toCLM z) ∘ cayleyAmbient)
          (k.1.1.toCLM.comp (cayleyDeriv (p₀ : ModV))) (p₀ : ModV) :=
        k.1.1.toCLM.hasFDerivAt.comp (p₀ : ModV) (hasFDerivAt_cayleyAmbient hp₀)
      have hinv' : HasFDerivAt cayleyInvAmbient (fderiv ℝ cayleyInvAmbient (1, 0))
          (k.1.1.toCLM (cayleyAmbient (p₀ : ModV))) := by
        rw [hcay_base]
        have hk' : k.1.1.toCLM (1, 0) = (1, 0) := hk_base
        rw [hk']; exact hinv_diff.hasFDerivAt
      exact hinv'.comp (p₀ : ModV) hmid
    rw [h1.fderiv]
    refine LinearMap.ext fun u ↦ ?_
    change fderiv ℝ cayleyInvAmbient (1, 0) (k.1.1.toCLM (cayleyDeriv (p₀ : ModV) u)) =
      fderiv ℝ cayleyInvAmbient (1, 0) (0, R (A₂ u))
    have hku : k.1.1.toCLM (0, A₂ u) = (0, R (A₂ u)) := Prod.ext (hk_snd_zero (A₂ u)) rfl
    rw [hA_eq u, hku]
  refine isOrientationPreservingAt_upperHalfSpace_of_det_pos
    (φ.contMDiff_toFun.mdifferentiable (by simp) p₀) hcomp ?_
  change 0 < LinearMap.det (fderiv ℝ F (p₀ : ModV)).toLinearMap
  rw [hF_deriv, LinearMap.det_comp, LinearMap.det_comp, hdet_R, one_mul,
    ← LinearMap.det_comp, hBA, LinearMap.det_id]
  exact zero_lt_one

/-- Every element of `SO⁺(WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))` preserves the standard
orientation of `UpperHalfSpace (EuclideanSpace ℝ (Fin d))` at every point. -/
theorem isOrientationPreservingAt_lorentzToUpperHalfSpaceIsom
    (g : SpecialOrthochronousLorentz ModV) (x : UpperHalfSpace Euc) :
    (upperHalfSpaceOrientation d).IsOrientationPreservingAt (upperHalfSpaceOrientation d)
      (lorentzToUpperHalfSpaceIsom g.1) x := by
  let pk := specialLorentzHomeomorphUpperHalfSpaceProdK (E := Euc) g
  let p := pk.1
  let k := pk.2
  have hg_eq : g = lorentzUpperHorocycleSO (p : ModV).fst *
      lorentzBoostSO (Real.log (UpperHalfSpace.height p)) * k.1 := by
    have h := (specialLorentzHomeomorphUpperHalfSpaceProdK (E := Euc)).left_inv g
    exact h.symm
  have hfun : (lorentzToUpperHalfSpaceIsom g.1 : UpperHalfSpace Euc → UpperHalfSpace Euc) =
      (lorentzToUpperHalfSpaceIsom (lorentzUpperHorocycleSO (p : ModV).fst).1) ∘
        ((lorentzToUpperHalfSpaceIsom
            (lorentzBoostSO (Real.log (UpperHalfSpace.height p))).1) ∘
          (lorentzToUpperHalfSpaceIsom k.1.1)) := by
    funext q
    change g • q = _
    rw [hg_eq, mul_smul, mul_smul]
    rfl
  rw [hfun]
  exact (isOrientationPreservingAt_lorentzUpperHorocycleSO (p : ModV).fst _).comp
    ((isOrientationPreservingAt_lorentzBoostSO (Real.log (UpperHalfSpace.height p)) _).comp
      (isOrientationPreservingAt_specialLorentzBaseStabilizer k x))

/-- The smooth orientation of `HyperbolicQuotient Γ` descended from `upperHalfSpaceOrientation d`.
-/
def quotientOrientation
    (Γ : Subgroup (SpecialOrthochronousLorentz ModV))
    [DiscreteTopology Γ] [IsCancelSMul Γ (UpperHalfSpace Euc)] :
    Manifold.Orientation 𝓘(ℝ, ModV) (HyperbolicQuotient Γ) (Fin (d + 1)) :=
  (upperHalfSpaceOrientation d).quotient (G := Γ) fun γ x ↦
    isOrientationPreservingAt_lorentzToUpperHalfSpaceIsom γ.1 x

/-! ### 3. Proper Homotopy Surjectivity via Homological Degree -/

/-- **Proper homotopy surjectivity**: if `Fbar : C(Q(Γ₁), Q(Γ₂))` and `Gbar : C(Q(Γ₂), Q(Γ₁))`
are proper continuous maps between oriented hyperbolic quotient manifolds such that `Fbar ∘ Gbar`
is properly homotopic to `id`, then `Fbar` is surjective. -/
theorem surjective_of_proper_homotopy_inverse
    (Γ₁ Γ₂ : Subgroup (SpecialOrthochronousLorentz ModV))
    [DiscreteTopology Γ₁] [IsCancelSMul Γ₁ (UpperHalfSpace Euc)]
    [DiscreteTopology Γ₂] [IsCancelSMul Γ₂ (UpperHalfSpace Euc)]
    (Fbar : C(HyperbolicQuotient Γ₁, HyperbolicQuotient Γ₂))
    (Gbar : C(HyperbolicQuotient Γ₂, HyperbolicQuotient Γ₁))
    (hF : IsProperMap Fbar) (hG : IsProperMap Gbar)
    (H : (ContinuousMap.id (HyperbolicQuotient Γ₂)).Homotopy (Fbar.comp Gbar))
    (hH : IsProperMap H) :
    Function.Surjective Fbar := by
  have hdim : Module.finrank ℝ ModV = d + 1 := finrank_withLp_euc d
  let o₁ := (quotientOrientation Γ₁).toHomologicalOrientation hdim
  let o₂ := (quotientOrientation Γ₂).toHomologicalOrientation hdim
  have hdeg_id : o₂.degree o₂ hdim (ContinuousMap.id (HyperbolicQuotient Γ₂)) = 1 :=
    HomologicalOrientation.degree_id o₂ hdim
  have hdeg_hom : o₂.degree o₂ hdim (ContinuousMap.id (HyperbolicQuotient Γ₂)) =
      o₂.degree o₂ hdim (Fbar.comp Gbar) :=
    o₂.degree_eq_of_homotopy o₂ hdim hdim H hH
  have hdeg_comp : o₂.degree o₂ hdim (Fbar.comp Gbar) =
      o₁.degree o₂ hdim Fbar * o₂.degree o₁ hdim Gbar :=
    o₂.degree_comp o₁ o₂ hdim hdim hdim hF hG
  have hne : o₁.degree o₂ hdim Fbar ≠ 0 := by
    intro h0
    rw [hdeg_id, hdeg_comp, h0, zero_mul] at hdeg_hom
    exact one_ne_zero hdeg_hom
  exact o₁.surjective_of_degree_ne_zero o₂ hdim hdim hF hne

end QuotientManifold

/-! ### 4. General Riemannian Area Inequality for Smooth Surjective Maps -/

section RiemannianAreaInequality

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ, V) 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, V) x)]
  [IsContinuousRiemannianBundle V (fun x : M ↦ TangentSpace 𝓘(ℝ, V) x)]
  {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace V N]
  [IsManifold 𝓘(ℝ, V) 1 N] [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, V) y)]
  [IsContinuousRiemannianBundle V (fun y : N ↦ TangentSpace 𝓘(ℝ, V) y)]

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [T2Space N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [MeasurableSpace V] [BorelSpace V] [IsManifold 𝓘(ℝ, V) 1 N]
  [IsContinuousRiemannianBundle V (fun x : M ↦ TangentSpace 𝓘(ℝ, V) x)]
  [IsContinuousRiemannianBundle V (fun y : N ↦ TangentSpace 𝓘(ℝ, V) y)] in
private theorem riemannianJacobian_comp_chart_eq_normDet_mul
    {F : M → N} (hF : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) 1 F) (α : M)
    {z : V} (hz : z ∈ (extChartAt 𝓘(ℝ, V) α).target) :
    let b := stdOrthonormalBasis ℝ V
    riemannianJacobian (I := 𝓘(ℝ, V)) b.toBasis (F ∘ (extChartAt 𝓘(ℝ, V) α).symm) z =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) F ((extChartAt 𝓘(ℝ, V) α).symm z)).toLinearMap.normDet *
        riemannianJacobian (I := 𝓘(ℝ, V)) b.toBasis (extChartAt 𝓘(ℝ, V) α).symm z := by
  intro b
  rw [riemannianJacobian_eq_normDet b, riemannianJacobian_eq_normDet b]
  have hsymm_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) α).symm z := by
    have hz' : z ∈ (chartAt V α).target := by simpa [extChartAt_target] using hz
    exact ((contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (x := α)).contMDiffAt
      ((chartAt V α).open_target.mem_nhds hz')).mdifferentiableAt one_ne_zero
  have hF_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) F ((extChartAt 𝓘(ℝ, V) α).symm z) :=
    (hF _).mdifferentiableAt one_ne_zero
  have hcomp : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (F ∘ (extChartAt 𝓘(ℝ, V) α).symm) z =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) F ((extChartAt 𝓘(ℝ, V) α).symm z)).comp
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) α).symm z) :=
    mfderiv_comp z hF_md hsymm_md
  let L₁ : V →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) ((extChartAt 𝓘(ℝ, V) α).symm z) :=
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) α).symm z).toLinearMap
  let L₂ : TangentSpace 𝓘(ℝ, V) ((extChartAt 𝓘(ℝ, V) α).symm z) →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, V) (F ((extChartAt 𝓘(ℝ, V) α).symm z)) :=
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) F ((extChartAt 𝓘(ℝ, V) α).symm z)).toLinearMap
  have hlin : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (F ∘ (extChartAt 𝓘(ℝ, V) α).symm) z).toLinearMap =
      L₂ ∘ₗ L₁ := by
    rw [hcomp]; rfl
  have hrank : Module.finrank ℝ (TangentSpace 𝓘(ℝ, V) ((extChartAt 𝓘(ℝ, V) α).symm z)) =
      Module.finrank ℝ V := rfl
  rw [hlin]
  exact LinearMap.normDet_comp_of_finrank_eq L₁ L₂ hrank.symm

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [T2Space N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [MeasurableSpace V] [BorelSpace V] in
/-- Continuity of `y ↦ (mfderiv F y).toLinearMap.normDet` for any `C¹` map `F : M → N` between
equal-dimensional Riemannian manifolds. -/
theorem continuous_normDet_mfderiv {F : M → N} (hF : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) 1 F) :
    Continuous (fun y : M ↦ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) F y).toLinearMap.normDet) := by
  rw [continuous_iff_continuousAt]
  intro α
  let b := stdOrthonormalBasis ℝ V
  let φ := extChartAt 𝓘(ℝ, V) α
  have hsymm_cd : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) 1 φ.symm φ.target :=
    contMDiffOn_extChartAt_symm α
  have hFsymm_cd : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) 1 (F ∘ φ.symm) φ.target :=
    hF.comp_contMDiffOn hsymm_cd
  have hopen_tgt : IsOpen φ.target := by
    simpa [φ, extChartAt_target] using (chartAt V α).open_target
  have hopen_src : IsOpen φ.source := by
    simpa [φ, extChartAt_source] using (chartAt V α).open_source
  have hnum_cont : ContinuousOn
      (fun z ↦ riemannianJacobian (I := 𝓘(ℝ, V)) b.toBasis (F ∘ φ.symm) z) φ.target :=
    continuousOn_riemannianJacobian b.toBasis hFsymm_cd hopen_tgt
  have hden_cont : ContinuousOn
      (fun z ↦ riemannianJacobian (I := 𝓘(ℝ, V)) b.toBasis φ.symm z) φ.target :=
    continuousOn_riemannianJacobian b.toBasis hsymm_cd hopen_tgt
  have hden_pos : ∀ z ∈ φ.target,
      0 < riemannianJacobian (I := 𝓘(ℝ, V)) b.toBasis φ.symm z := fun z hz ↦ by
    rw [riemannianJacobian_eq_normDet b]
    have hz' : z ∈ (chartAt V α).target := by simpa [φ, extChartAt_target] using hz
    have hinv : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm z).IsInvertible :=
      ((chartAt V α).isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas α) hz').isInvertible_mfderiv one_ne_zero
    let L : V →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (φ.symm z) :=
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm z).toLinearMap
    have hne : L.normDet ≠ 0 := fun h0 ↦
      (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h0) (LinearMap.ker_eq_bot.mpr hinv.bijective.1)
    exact lt_of_le_of_ne (LinearMap.normDet_nonneg L) hne.symm
  have hquot_cont : ContinuousAt
      (fun y ↦ riemannianJacobian (I := 𝓘(ℝ, V)) b.toBasis (F ∘ φ.symm) (φ y) /
        riemannianJacobian (I := 𝓘(ℝ, V)) b.toBasis φ.symm (φ y)) α := by
    have hφ_cont : ContinuousAt φ α := (continuousOn_extChartAt α).continuousAt
      (extChartAt_source_mem_nhds α)
    have hα_tgt : φ α ∈ φ.target := mem_extChartAt_target α
    exact ((hnum_cont.continuousAt (hopen_tgt.mem_nhds hα_tgt)).div
      (hden_cont.continuousAt (hopen_tgt.mem_nhds hα_tgt)) (hden_pos _ hα_tgt).ne').comp hφ_cont
  refine hquot_cont.congr ?_
  filter_upwards [hopen_src.mem_nhds (mem_extChartAt_source α)] with y hy
  have hφy : φ y ∈ φ.target := φ.map_source hy
  have hleft : φ.symm (φ y) = y := φ.left_inv hy
  have hprod := riemannianJacobian_comp_chart_eq_normDet_mul hF α hφy
  dsimp only [φ] at hprod hleft hφy ⊢
  rw [hleft] at hprod
  rw [hprod, mul_div_cancel_right₀ _ (hden_pos _ hφy).ne']

omit [T2Space M] [T2Space N] in
/-- **Riemannian change-of-variables area inequality**: for any `C¹` surjective map `F : M → N`
between equal-dimensional second-countable Riemannian manifolds without boundary,
`Vol_N(univ) ≤ ∫⁻ y, ENNReal.ofReal (normDet (mfderiv F y)) ∂Vol_M`. -/
theorem riemannianVolume_le_lintegral_normDet_of_surjective
    {F : M → N} (hF : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) 1 F) (hsurj : Function.Surjective F) :
    riemannianVolume 𝓘(ℝ, V) N Set.univ ≤
      ∫⁻ y : M, ENNReal.ofReal (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) F y).toLinearMap.normDet
        ∂riemannianVolume 𝓘(ℝ, V) M := by
  let b := stdOrthonormalBasis ℝ V
  let U : Set M := {y | IsRegularPoint 𝓘(ℝ, V) 𝓘(ℝ, V) F y}
  have hcrit : riemannianVolume 𝓘(ℝ, V) N (F '' Uᶜ) = 0 :=
    (isNullSet_image_criticalPoints (I := 𝓘(ℝ, V)) (J := 𝓘(ℝ, V)) rfl
      (hF.mdifferentiable one_ne_zero)).riemannianVolume_eq_zero
  have huniv_eq : (Set.univ : Set N) = (F '' U) ∪ (F '' Uᶜ) := by
    rw [← Set.image_union, Set.union_compl_self, Set.image_univ, hsurj.range_eq]
  have hvol_U : riemannianVolume 𝓘(ℝ, V) N Set.univ ≤ riemannianVolume 𝓘(ℝ, V) N (F '' U) := by
    calc riemannianVolume 𝓘(ℝ, V) N Set.univ
        = riemannianVolume 𝓘(ℝ, V) N ((F '' U) ∪ (F '' Uᶜ)) := by rw [huniv_eq]
      _ ≤ riemannianVolume 𝓘(ℝ, V) N (F '' U) + riemannianVolume 𝓘(ℝ, V) N (F '' Uᶜ) :=
            measure_union_le _ _
      _ = riemannianVolume 𝓘(ℝ, V) N (F '' U) := by rw [hcrit, add_zero]
  have hloc_open : ∀ y ∈ U, ∃ W : Set M, y ∈ W ∧ IsOpen W ∧ W ⊆ U ∧
      W ⊆ (chartAt V y).source ∧ MapsTo F W (chartAt V (F y)).source ∧
      InjOn F W ∧ ∀ {D : Set M}, MeasurableSet D → D ⊆ W → MeasurableSet (F '' D) := by
    intro y hy
    obtain ⟨e, he⟩ := (isRegularPoint_iff_isInvertible_mfderiv (I := 𝓘(ℝ, V)) (J := 𝓘(ℝ, V))
      rfl).mp hy
    have hld : IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) 1 F y :=
      isLocalDiffeomorphAt_of_mfderiv_eq hF.contMDiffOn isOpen_univ (Set.mem_univ y)
        BoundarylessManifold.isInteriorPoint le_rfl he
    let loc := hld.localInverse
    let W := (chartAt V y).source ∩ F ⁻¹' (chartAt V (F y)).source ∩
      (loc.target ∩ F ⁻¹' loc.source)
    have hW_open : IsOpen W :=
      ((chartAt V y).open_source.inter
        ((chartAt V (F y)).open_source.preimage hF.continuous)).inter
        (loc.open_target.inter (loc.open_source.preimage hF.continuous))
    have hyW : y ∈ W :=
      ⟨⟨mem_chart_source V y, mem_chart_source V (F y)⟩,
        hld.localInverse_mem_target, hld.localInverse_mem_source⟩
    have hW_sub_U : W ⊆ U := fun w hw ↦ by
      have hloc_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) loc (F w) :=
        (hld.contMDiffOn_localInverse.contMDiffAt
          (loc.open_source.mem_nhds hw.2.2)).mdifferentiableAt one_ne_zero
      have hev : (loc ∘ F) =ᶠ[𝓝 w] id := by
        filter_upwards [loc.open_target.mem_nhds hw.2.1] with w' hw'
        exact hld.localInverse_left_inv hw'
      have hcomp_inv : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (loc ∘ F) w).IsInvertible := by
        rw [hev.mfderiv_eq, mfderiv_id]
        exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
      exact (isRegularPoint_iff_isInvertible_mfderiv rfl).mpr
        (isInvertible_mfderiv_of_isInvertible_mfderiv_comp rfl
          hloc_md ((hF w).mdifferentiableAt one_ne_zero) hcomp_inv).1
    have hW_inj : InjOn F W := fun a ha b hb hab ↦ by
      have ha' := hld.localInverse_left_inv ha.2.1
      have hb' := hld.localInverse_left_inv hb.2.1
      rw [← ha', ← hb', hab]
    refine ⟨W, hyW, hW_open, hW_sub_U, fun _ hw ↦ hw.1.1, fun _ hw ↦ hw.1.2, hW_inj, ?_⟩
    intro D hD hDW
    have hF_im : F '' D = Subtype.val '' ((fun z : loc.source ↦ loc z.1) ⁻¹' D) := by
      ext z
      constructor
      · rintro ⟨w, hwD, rfl⟩
        have hwW := hDW hwD
        refine ⟨⟨F w, hwW.2.2⟩, ?_, rfl⟩
        change loc (F w) ∈ D
        dsimp only [loc]
        simpa only [hld.localInverse_left_inv hwW.2.1] using hwD
      · rintro ⟨⟨z, hz⟩, hmem, rfl⟩
        exact ⟨loc z, hmem, hld.localInverse_right_inv hz⟩
    rw [hF_im]
    have hcont_symm : Continuous (fun z : loc.source ↦ loc z.1) :=
      hld.contMDiffOn_localInverse.continuousOn.comp_continuous continuous_subtype_val
        (fun z ↦ z.2)
    exact (MeasurableEmbedding.subtype_coe loc.open_source.measurableSet).measurableSet_image.mpr
      (hcont_symm.measurable hD)
  have hpiece : ∀ (α : M) {W D : Set M},
      W ⊆ (chartAt V α).source → MapsTo F W (chartAt V (F α)).source → InjOn F W →
      MeasurableSet D → D ⊆ W → MeasurableSet (F '' D) →
      riemannianVolume 𝓘(ℝ, V) N (F '' D) =
        ∫⁻ y in D, ENNReal.ofReal (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) F y).toLinearMap.normDet
          ∂riemannianVolume 𝓘(ℝ, V) M := by
    intro α W D hWsrc _ hWinj hD hDW _
    let φ := extChartAt 𝓘(ℝ, V) α
    let S : Set V := φ '' D
    have hD_src : D ⊆ φ.source := by
      rw [extChartAt_source]; exact hDW.trans hWsrc
    have hopen_tgt : IsOpen φ.target := by
      simpa [φ, extChartAt_target] using (chartAt V α).open_target
    have hS_meas : MeasurableSet S := by
      have hS_eq : S = Subtype.val '' ((fun z : φ.target ↦ φ.symm z.1) ⁻¹' D) := by
        ext z
        constructor
        · rintro ⟨w, hwD, rfl⟩
          refine ⟨⟨φ w, φ.map_source (hD_src hwD)⟩, ?_, rfl⟩
          change φ.symm (φ w) ∈ D
          simpa only [φ.left_inv (hD_src hwD)] using hwD
        · rintro ⟨⟨z, hz⟩, hmem, rfl⟩
          exact ⟨φ.symm z, hmem, φ.right_inv hz⟩
      rw [hS_eq]
      have hcont_symm : Continuous (fun z : φ.target ↦ φ.symm z.1) :=
        (continuousOn_extChartAt_symm α).comp_continuous continuous_subtype_val (fun z ↦ z.2)
      exact (MeasurableEmbedding.subtype_coe hopen_tgt.measurableSet).measurableSet_image.mpr
        (hcont_symm.measurable hD)
    have hS_tgt : S ⊆ φ.target := by
      rintro _ ⟨w, hwD, rfl⟩; exact φ.map_source (hD_src hwD)
    have him_symm : φ.symm '' S = D := by
      ext w
      constructor
      · rintro ⟨_, ⟨x, hxD, rfl⟩, rfl⟩; rwa [φ.left_inv (hD_src hxD)]
      · intro hwD; exact ⟨φ w, ⟨w, hwD, rfl⟩, φ.left_inv (hD_src hwD)⟩
    have him_F : (F ∘ φ.symm) '' S = F '' D := by
      rw [Set.image_comp, him_symm]
    have hsymm_inj : InjOn φ.symm S := φ.symm.injOn.mono hS_tgt
    have hFsymm_inj : InjOn (F ∘ φ.symm) S :=
      (hWinj.mono hDW).comp hsymm_inj (fun z hz ↦ him_symm ▸ mem_image_of_mem φ.symm hz)
    have hsymm_md : ∀ z ∈ S, MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) φ.symm z := fun z hz ↦ by
      have hz' : z ∈ (chartAt V α).target := by simpa [φ, extChartAt_target] using hS_tgt hz
      exact ((contMDiffOn_chart_symm (I := 𝓘(ℝ, V)) (x := α)).contMDiffAt
        ((chartAt V α).open_target.mem_nhds hz')).mdifferentiableAt one_ne_zero
    have hFsymm_md : ∀ z ∈ S, MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (F ∘ φ.symm) z := fun z hz ↦
      ((hF _).mdifferentiableAt one_ne_zero).comp z (hsymm_md z hz)
    have hcov_N := b.toBasis.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓘(ℝ, V)) rfl
      hS_meas hFsymm_inj hFsymm_md (fun _ ↦ (1 : ℝ≥0∞))
    simp only [him_F, setLIntegral_one, mul_one] at hcov_N
    have hcov_M := b.toBasis.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓘(ℝ, V)) rfl
      hS_meas hsymm_inj hsymm_md
      (fun y ↦ ENNReal.ofReal (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) F y).toLinearMap.normDet)
    rw [him_symm] at hcov_M
    rw [hcov_N, hcov_M]
    refine setLIntegral_congr_fun hS_meas fun z hz ↦ ?_
    rw [riemannianJacobian_comp_chart_eq_normDet_mul hF α (hS_tgt hz),
      ENNReal.ofReal_mul (LinearMap.normDet_nonneg _), mul_comm]
  rcases U.eq_empty_or_nonempty with hU_emp | hU_ne
  · calc riemannianVolume 𝓘(ℝ, V) N Set.univ
        ≤ riemannianVolume 𝓘(ℝ, V) N (F '' U) := hvol_U
      _ = 0 := by simp [hU_emp]
      _ ≤ ∫⁻ y : M, ENNReal.ofReal (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) F y).toLinearMap.normDet
            ∂riemannianVolume 𝓘(ℝ, V) M := zero_le
  · choose W hyW hWopen hWU hWsrc hWtgt hWinj hWmeas using fun y : U ↦ hloc_open y.1 y.2
    have hcov_sub : (Set.univ : Set U) ⊆ ⋃ y : U, ((↑) : U → M) ⁻¹' (W y) := fun y _ ↦
      Set.mem_iUnion.mpr ⟨y, hyW y⟩
    obtain ⟨t, ht_count, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun y : U ↦ ((↑) : U → M) ⁻¹' (W y))
      (fun y : U ↦ (hWopen y).preimage continuous_subtype_val)
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · exfalso
      obtain ⟨y₀, hy₀⟩ := hU_ne
      have hmem : (⟨y₀, hy₀⟩ : U) ∈ ⋃ y : U, ((↑) : U → M) ⁻¹' (W y) :=
        hcov_sub (Set.mem_univ _)
      rw [← ht_cov] at hmem
      simp at hmem
    · obtain ⟨seq, hseq⟩ := ht_count.exists_eq_range ht_ne
      let D : ℕ → Set M := fun k ↦ W (seq k) \ ⋃ j < k, W (seq j)
      have hD_meas : ∀ k, MeasurableSet (D k) := fun k ↦
        (hWopen (seq k)).measurableSet.diff
          (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ (hWopen (seq j)).measurableSet)
      have hD_sub : ∀ k, D k ⊆ W (seq k) := fun _ ↦ Set.sdiff_subset
      have hD_disj : Pairwise (Function.onFun Disjoint D) := by
        intro i j hij
        wlog hlt : i < j generalizing i j
        · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
        change Disjoint (D i) (D j)
        rw [Set.disjoint_left]
        intro x hxi hxj
        exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
      have hD_union : ⋃ k, D k = U := by
        ext x
        constructor
        · rintro ⟨_, ⟨k, rfl⟩, hx⟩; exact hWU (seq k) hx.1
        · intro hxU
          have hmem : (⟨x, hxU⟩ : U) ∈ ⋃ y ∈ t, ((↑) : U → M) ⁻¹' (W y) := by
            rw [ht_cov]; exact hcov_sub (Set.mem_univ _)
          rw [hseq] at hmem
          simp only [Set.mem_iUnion, Set.mem_range, Set.mem_preimage] at hmem
          obtain ⟨y, ⟨k₀, rfl⟩, hxk₀⟩ := hmem
          let _ : DecidablePred (fun k ↦ x ∈ W (seq k)) := Classical.decPred _
          let k := Nat.find (⟨k₀, hxk₀⟩ : ∃ k, x ∈ W (seq k))
          have hxk : x ∈ W (seq k) := Nat.find_spec (⟨k₀, hxk₀⟩ : ∃ k, x ∈ W (seq k))
          have hmin : ∀ j < k, x ∉ W (seq j) := fun j hj ↦ Nat.find_min _ hj
          exact Set.mem_iUnion.mpr ⟨k, hxk, by simpa using hmin⟩
      calc riemannianVolume 𝓘(ℝ, V) N Set.univ
          ≤ riemannianVolume 𝓘(ℝ, V) N (F '' U) := hvol_U
        _ = riemannianVolume 𝓘(ℝ, V) N (⋃ k, F '' D k) := by rw [← Set.image_iUnion, hD_union]
        _ ≤ ∑' k, riemannianVolume 𝓘(ℝ, V) N (F '' D k) := measure_iUnion_le _
        _ = ∑' k, ∫⁻ y in D k, ENNReal.ofReal (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) F y).toLinearMap.normDet
              ∂riemannianVolume 𝓘(ℝ, V) M := by
            refine tsum_congr fun k ↦ hpiece (seq k).1 (hWsrc (seq k)) (hWtgt (seq k))
              (hWinj (seq k)) (hD_meas k) (hD_sub k) (hWmeas (seq k) (hD_meas k) (hD_sub k))
        _ = ∫⁻ y in ⋃ k, D k, ENNReal.ofReal (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) F y).toLinearMap.normDet
              ∂riemannianVolume 𝓘(ℝ, V) M := (lintegral_iUnion hD_meas hD_disj _).symm
        _ ≤ ∫⁻ y : M, ENNReal.ofReal (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) F y).toLinearMap.normDet
              ∂riemannianVolume 𝓘(ℝ, V) M := setLIntegral_le_lintegral _ _

end RiemannianAreaInequality

/-! ### 5. BCG Volume-to-Global-Isometry Rigidity Engine -/

section BCGVolumeRigidity

variable {d : ℕ}

local notation "Euc" => EuclideanSpace ℝ (Fin d)
local notation "ModV" => WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
local notation "Sph" => Metric.sphere (0 : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) 1

/-- If `Measure.map f (sphereProbMeasure V)` has no atoms, then every pushforward visual measure
`(visualMeasure p).map f` satisfies `HasNoHeavyAtom`. -/
theorem hasNoHeavyAtom_visualMeasure_map_of_atomless
    {f : Sph → Sph} (hf : Measurable f)
    (hatomless : ∀ ξ : Sph, (Measure.map f (sphereProbMeasure ModV)) {ξ} = 0)
    (p : hyperboloid ModV) :
    HasNoHeavyAtom ((visualMeasure p).map f) := by
  intro ξ
  have h1 : (sphereProbMeasure ModV) (f ⁻¹' {ξ}) = 0 := by
    have h := hatomless ξ
    rwa [Measure.map_apply hf (measurableSet_singleton ξ)] at h
  have h2 : visualMeasure p (f ⁻¹' {ξ}) = 0 := visualMeasure_absolutelyContinuous p h1
  rw [Measure.map_apply hf (measurableSet_singleton ξ), h2]
  exact ENNReal.div_pos one_ne_zero (by norm_num)

/-- The BCG natural map `bcgMapUpperHalfSpace f` descended to `HyperbolicQuotient Γ₁ →
HyperbolicQuotient Γ₂` under a.e. `φ`-equivariance. -/
def bcgQuotientMap
    {Γ₁ Γ₂ : Subgroup (SpecialOrthochronousLorentz ModV)}
    (φ : Γ₁ ≃* Γ₂)
    {f : Sph → Sph} (hf : Measurable f)
    (hatomless : ∀ ξ : Sph, (Measure.map f (sphereProbMeasure ModV)) {ξ} = 0)
    (hequiv : ∀ γ : Γ₁, ∀ᵐ θ ∂(sphereProbMeasure ModV), f (γ.1.1 • θ) = (φ γ).1.1 • f θ) :
    HyperbolicQuotient Γ₁ → HyperbolicQuotient Γ₂ :=
  Quotient.lift (fun x : UpperHalfSpace Euc ↦
      (Quotient.mk (MulAction.orbitRel Γ₂ (UpperHalfSpace Euc)) (bcgMapUpperHalfSpace f x)))
    fun x₁ x₂ hrel ↦ by
      obtain ⟨γ, rfl⟩ := MulAction.orbitRel_apply.mp hrel
      have hnoatom := hasNoHeavyAtom_visualMeasure_map_of_atomless hf hatomless
      dsimp only
      rw [subgroupSpecialLorentz_smul_upperHalfSpace,
        bcgMapUpperHalfSpace_lorentz hf hnoatom (hequiv γ) x₂]
      exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨φ γ, rfl⟩)

@[simp] theorem bcgQuotientMap_mk
    {Γ₁ Γ₂ : Subgroup (SpecialOrthochronousLorentz ModV)}
    (φ : Γ₁ ≃* Γ₂)
    {f : Sph → Sph} (hf : Measurable f)
    (hatomless : ∀ ξ : Sph, (Measure.map f (sphereProbMeasure ModV)) {ξ} = 0)
    (hequiv : ∀ γ : Γ₁, ∀ᵐ θ ∂(sphereProbMeasure ModV), f (γ.1.1 • θ) = (φ γ).1.1 • f θ)
    (x : UpperHalfSpace Euc) :
    bcgQuotientMap φ hf hatomless hequiv
        (Quotient.mk (MulAction.orbitRel Γ₁ (UpperHalfSpace Euc)) x) =
      Quotient.mk (MulAction.orbitRel Γ₂ (UpperHalfSpace Euc)) (bcgMapUpperHalfSpace f x) :=
  rfl

/-- The descended BCG map `bcgQuotientMap` is smooth (`C^∞`). -/
theorem contMDiff_bcgQuotientMap
    {Γ₁ Γ₂ : Subgroup (SpecialOrthochronousLorentz ModV)}
    [DiscreteTopology Γ₁] [IsCancelSMul Γ₁ (UpperHalfSpace Euc)]
    [DiscreteTopology Γ₂] [IsCancelSMul Γ₂ (UpperHalfSpace Euc)]
    (φ : Γ₁ ≃* Γ₂)
    {f : Sph → Sph} (hf : Measurable f)
    (hatomless : ∀ ξ : Sph, (Measure.map f (sphereProbMeasure ModV)) {ξ} = 0)
    (hequiv : ∀ γ : Γ₁, ∀ᵐ θ ∂(sphereProbMeasure ModV), f (γ.1.1 • θ) = (φ γ).1.1 • f θ) :
    ContMDiff 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) ∞ (bcgQuotientMap φ hf hatomless hequiv) := by
  intro y
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  have hloc := isLocalDiffeomorph_quotientMk (G := Γ₁) (I := 𝓘(ℝ, ModV)) (n := ∞) x
  have hnoatom := hasNoHeavyAtom_visualMeasure_map_of_atomless hf hatomless
  have hcomp : ContMDiffAt 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) ∞
      ((Quotient.mk (MulAction.orbitRel Γ₂ (UpperHalfSpace Euc))) ∘
        (bcgMapUpperHalfSpace f) ∘ hloc.localInverse)
      (Quotient.mk (MulAction.orbitRel Γ₁ (UpperHalfSpace Euc)) x) := by
    have hπ₂ : ContMDiff 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) ∞
        (Quotient.mk (MulAction.orbitRel Γ₂ (UpperHalfSpace Euc))) :=
      (isLocalDiffeomorph_quotientMk (G := Γ₂) (I := 𝓘(ℝ, ModV)) (n := ∞)).contMDiff
    have hF : ContMDiff 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) ∞ (bcgMapUpperHalfSpace f) :=
      contMDiff_bcgMapUpperHalfSpace hf hnoatom
    exact (hπ₂ _).comp _ ((hF _).comp _ hloc.contMDiffAt_localInverse)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source] with z hz
  have hrz : Quotient.mk (MulAction.orbitRel Γ₁ (UpperHalfSpace Euc)) (hloc.localInverse z) = z :=
    hloc.localInverse_right_inv hz
  conv_lhs => rw [← hrz]
  rfl

/-- The Riemannian Jacobian determinant `|det d_y Fbar|` of the descended BCG map on
`HyperbolicQuotient Γ₁`. -/
def bcgQuotientJac
    {Γ₁ Γ₂ : Subgroup (SpecialOrthochronousLorentz ModV)}
    [DiscreteTopology Γ₁] [IsCancelSMul Γ₁ (UpperHalfSpace Euc)]
    [DiscreteTopology Γ₂] [IsCancelSMul Γ₂ (UpperHalfSpace Euc)]
    (φ : Γ₁ ≃* Γ₂)
    {f : Sph → Sph} (hf : Measurable f)
    (hatomless : ∀ ξ : Sph, (Measure.map f (sphereProbMeasure ModV)) {ξ} = 0)
    (hequiv : ∀ γ : Γ₁, ∀ᵐ θ ∂(sphereProbMeasure ModV), f (γ.1.1 • θ) = (φ γ).1.1 • f θ)
    (y : HyperbolicQuotient Γ₁) : ℝ :=
  (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) (bcgQuotientMap φ hf hatomless hequiv) y).toLinearMap.normDet

theorem bcgQuotientJac_mk
    {Γ₁ Γ₂ : Subgroup (SpecialOrthochronousLorentz ModV)}
    [DiscreteTopology Γ₁] [IsCancelSMul Γ₁ (UpperHalfSpace Euc)]
    [DiscreteTopology Γ₂] [IsCancelSMul Γ₂ (UpperHalfSpace Euc)]
    (φ : Γ₁ ≃* Γ₂)
    {f : Sph → Sph} (hf : Measurable f)
    (hatomless : ∀ ξ : Sph, (Measure.map f (sphereProbMeasure ModV)) {ξ} = 0)
    (hequiv : ∀ γ : Γ₁, ∀ᵐ θ ∂(sphereProbMeasure ModV), f (γ.1.1 • θ) = (φ γ).1.1 • f θ)
    (x : UpperHalfSpace Euc) :
    bcgQuotientJac φ hf hatomless hequiv
        (Quotient.mk (MulAction.orbitRel Γ₁ (UpperHalfSpace Euc)) x) =
      (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) (bcgMapUpperHalfSpace f) x).toLinearMap.normDet := by
  let π₁ := Quotient.mk (MulAction.orbitRel Γ₁ (UpperHalfSpace Euc))
  let π₂ := Quotient.mk (MulAction.orbitRel Γ₂ (UpperHalfSpace Euc))
  let Fbar := bcgQuotientMap φ hf hatomless hequiv
  let F := bcgMapUpperHalfSpace f
  have hnoatom := hasNoHeavyAtom_visualMeasure_map_of_atomless hf hatomless
  have hπ₁_iso := isLocalRiemannianIsometry_quotientMk Γ₁
  have hπ₂_iso := isLocalRiemannianIsometry_quotientMk Γ₂
  let L₁ := mfderivLinearIsometryEquiv hπ₁_iso x
  let L₂ := mfderivLinearIsometryEquiv hπ₂_iso (F x)
  have hchain : (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) Fbar (π₁ x)).comp
      (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) π₁ x) =
      (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) π₂ (F x)).comp
        (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) F x) := by
    rw [← mfderiv_comp x ((contMDiff_bcgQuotientMap φ hf hatomless hequiv).mdifferentiable
          (by simp) (π₁ x)) (hπ₁_iso.mdifferentiableAt x),
      ← mfderiv_comp x (hπ₂_iso.mdifferentiableAt (F x))
          ((contMDiff_bcgMapUpperHalfSpace hf hnoatom).mdifferentiable (by simp) x)]
    rfl
  have hconj : L₂.toLinearMap ∘ₗ (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) F x).toLinearMap ∘ₗ
      L₁.symm.toLinearMap =
      (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) Fbar (π₁ x)).toLinearMap := by
    refine LinearMap.ext fun v ↦ ?_
    have h1 : mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) Fbar (π₁ x)
        (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) π₁ x (L₁.symm v)) =
      mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) π₂ (F x)
        (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) F x (L₁.symm v)) :=
      congrArg (fun T ↦ T (L₁.symm v)) hchain
    have hL₁ : mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) π₁ x (L₁.symm v) = v :=
      (mfderivLinearIsometryEquiv_apply hπ₁_iso x (L₁.symm v)).symm.trans (L₁.apply_symm_apply v)
    rw [hL₁] at h1
    exact (mfderivLinearIsometryEquiv_apply hπ₂_iso (F x) _).trans h1.symm
  have hnorm : (L₂.toLinearMap ∘ₗ (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) F x).toLinearMap ∘ₗ
      L₁.symm.toLinearMap).normDet =
      (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) F x).toLinearMap.normDet := by
    have h1 := LinearMap.normDet_comp_of_finrank_eq
      ((mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) F x).toLinearMap ∘ₗ L₁.symm.toLinearMap)
      L₂.toLinearMap rfl
    have h2 := LinearMap.normDet_comp_of_finrank_eq
      L₁.symm.toLinearMap (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) F x).toLinearMap rfl
    have hL₂_eq : L₂.toLinearEquiv.toLinearMap = L₂.toLinearIsometry.toLinearMap := rfl
    have hL₁_eq : L₁.symm.toLinearEquiv.toLinearMap = L₁.symm.toLinearIsometry.toLinearMap := rfl
    have hL₂_det : L₂.toLinearEquiv.toLinearMap.normDet = 1 :=
      hL₂_eq.symm ▸ L₂.toLinearIsometry.normDet_eq_one
    have hL₁_det : L₁.symm.toLinearEquiv.toLinearMap.normDet = 1 :=
      hL₁_eq.symm ▸ L₁.symm.toLinearIsometry.normDet_eq_one
    rw [h1, h2, hL₂_det, hL₁_det, one_mul, mul_one]
  exact (congrArg LinearMap.normDet hconj.symm).trans hnorm

theorem bcgQuotientJac_le_one (hd : 2 ≤ d)
    {Γ₁ Γ₂ : Subgroup (SpecialOrthochronousLorentz ModV)}
    [DiscreteTopology Γ₁] [IsCancelSMul Γ₁ (UpperHalfSpace Euc)]
    [DiscreteTopology Γ₂] [IsCancelSMul Γ₂ (UpperHalfSpace Euc)]
    (φ : Γ₁ ≃* Γ₂)
    {f : Sph → Sph} (hf : Measurable f)
    (hatomless : ∀ ξ : Sph, (Measure.map f (sphereProbMeasure ModV)) {ξ} = 0)
    (hequiv : ∀ γ : Γ₁, ∀ᵐ θ ∂(sphereProbMeasure ModV), f (γ.1.1 • θ) = (φ γ).1.1 • f θ)
    (y : HyperbolicQuotient Γ₁) :
    bcgQuotientJac φ hf hatomless hequiv y ≤ 1 := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  rw [bcgQuotientJac_mk]
  have hE : 2 ≤ Module.finrank ℝ Euc := by simpa [finrank_euclideanSpace_fin] using hd
  exact mfderiv_bcgMapUpperHalfSpace_normDet_le_one hE hf
    (hasNoHeavyAtom_visualMeasure_map_of_atomless hf hatomless) x

/-- **Step 3A — BCG volume inequality**: if the descended BCG map `Fbar` is surjective (`2 ≤ d`),
then `Vol(Q(Γ₂)) ≤ ∫⁻ y, bcgQuotientJac f y ∂Vol(Q(Γ₁)) ≤ Vol(Q(Γ₁))`. -/
theorem riemannianVolume_le_of_bcg_surjective (hd : 2 ≤ d)
    {Γ₁ Γ₂ : Subgroup (SpecialOrthochronousLorentz ModV)}
    [DiscreteTopology Γ₁] [IsCancelSMul Γ₁ (UpperHalfSpace Euc)]
    [DiscreteTopology Γ₂] [IsCancelSMul Γ₂ (UpperHalfSpace Euc)]
    [MeasurableSpace (HyperbolicQuotient Γ₁)] [BorelSpace (HyperbolicQuotient Γ₁)]
    [MeasurableSpace (HyperbolicQuotient Γ₂)] [BorelSpace (HyperbolicQuotient Γ₂)]
    (φ : Γ₁ ≃* Γ₂)
    {f : Sph → Sph} (hf : Measurable f)
    (hatomless : ∀ ξ : Sph, (Measure.map f (sphereProbMeasure ModV)) {ξ} = 0)
    (hequiv : ∀ γ : Γ₁, ∀ᵐ θ ∂(sphereProbMeasure ModV), f (γ.1.1 • θ) = (φ γ).1.1 • f θ)
    (hsurj : Function.Surjective (bcgQuotientMap φ hf hatomless hequiv)) :
    riemannianVolume 𝓘(ℝ, ModV) (HyperbolicQuotient Γ₂) Set.univ ≤
        ∫⁻ y : HyperbolicQuotient Γ₁,
          ENNReal.ofReal (bcgQuotientJac φ hf hatomless hequiv y)
          ∂riemannianVolume 𝓘(ℝ, ModV) (HyperbolicQuotient Γ₁) ∧
      riemannianVolume 𝓘(ℝ, ModV) (HyperbolicQuotient Γ₂) Set.univ ≤
        riemannianVolume 𝓘(ℝ, ModV) (HyperbolicQuotient Γ₁) Set.univ := by
  have hF1 : ContMDiff 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) 1 (bcgQuotientMap φ hf hatomless hequiv) :=
    (contMDiff_bcgQuotientMap φ hf hatomless hequiv).of_le (by simp)
  have h1 := riemannianVolume_le_lintegral_normDet_of_surjective hF1 hsurj
  refine ⟨h1, h1.trans ?_⟩
  calc ∫⁻ y : HyperbolicQuotient Γ₁,
        ENNReal.ofReal (bcgQuotientJac φ hf hatomless hequiv y)
        ∂riemannianVolume 𝓘(ℝ, ModV) (HyperbolicQuotient Γ₁)
      ≤ ∫⁻ _ : HyperbolicQuotient Γ₁, (1 : ℝ≥0∞)
          ∂riemannianVolume 𝓘(ℝ, ModV) (HyperbolicQuotient Γ₁) :=
        lintegral_mono fun y ↦ by
          simpa only [ENNReal.ofReal_one] using
            ENNReal.ofReal_le_ofReal (bcgQuotientJac_le_one hd φ hf hatomless hequiv y)
    _ = riemannianVolume 𝓘(ℝ, ModV) (HyperbolicQuotient Γ₁) Set.univ := by
        rw [lintegral_one]

/-- **Step 3B — BCG Volume-to-Global-Isometry Rigidity Engine**: if `2 ≤ d`, `Γ₁, Γ₂ ≤ SO⁺(V)` are
discrete freely acting subgroups with `Vol(Q(Γ₁)) < ∞`, `φ : Γ₁ ≃* Γ₂`, and measurable
`φ`- / `φ.symm`-equivariant boundary maps `f, g` with atomless pushforwards induce surjective
descended BCG maps `Fbar, Gbar`, then `bcgMapUpperHalfSpace f` is a global hyperbolic isometry
`lorentzToUpperHalfSpaceIsom h` conjugating `Γ₁` onto `Γ₂` via `φ`. -/
theorem bcgMap_eq_lorentz_of_surjective (hd : 2 ≤ d)
    {Γ₁ Γ₂ : Subgroup (SpecialOrthochronousLorentz ModV)}
    [DiscreteTopology Γ₁] [IsCancelSMul Γ₁ (UpperHalfSpace Euc)]
    [DiscreteTopology Γ₂] [IsCancelSMul Γ₂ (UpperHalfSpace Euc)]
    [MeasurableSpace (HyperbolicQuotient Γ₁)] [BorelSpace (HyperbolicQuotient Γ₁)]
    [MeasurableSpace (HyperbolicQuotient Γ₂)] [BorelSpace (HyperbolicQuotient Γ₂)]
    [IsFiniteMeasure (riemannianVolume 𝓘(ℝ, ModV) (HyperbolicQuotient Γ₁))]
    (φ : Γ₁ ≃* Γ₂)
    {f g : Sph → Sph} (hf : Measurable f) (hg : Measurable g)
    (hf_atomless : ∀ ξ : Sph, (Measure.map f (sphereProbMeasure ModV)) {ξ} = 0)
    (hg_atomless : ∀ ξ : Sph, (Measure.map g (sphereProbMeasure ModV)) {ξ} = 0)
    (hf_equiv : ∀ γ : Γ₁, ∀ᵐ θ ∂(sphereProbMeasure ModV), f (γ.1.1 • θ) = (φ γ).1.1 • f θ)
    (hg_equiv : ∀ γ : Γ₂, ∀ᵐ θ ∂(sphereProbMeasure ModV), g (γ.1.1 • θ) = (φ.symm γ).1.1 • g θ)
    (hF_surj : Function.Surjective (bcgQuotientMap φ hf hf_atomless hf_equiv))
    (hG_surj : Function.Surjective (bcgQuotientMap φ.symm hg hg_atomless hg_equiv)) :
    ∃ h : OrthochronousLorentz ModV,
      (∀ x : UpperHalfSpace Euc, bcgMapUpperHalfSpace f x = lorentzToUpperHalfSpaceIsom h x) ∧
      (∀ γ : Γ₁, h * γ.1.1 * h⁻¹ = (φ γ).1.1) := by
  let μ₁ := riemannianVolume 𝓘(ℝ, ModV) (HyperbolicQuotient Γ₁)
  let μ₂ := riemannianVolume 𝓘(ℝ, ModV) (HyperbolicQuotient Γ₂)
  let J : HyperbolicQuotient Γ₁ → ℝ := bcgQuotientJac φ hf hf_atomless hf_equiv
  obtain ⟨hvol_int, hvol_le₁⟩ :=
    riemannianVolume_le_of_bcg_surjective hd φ hf hf_atomless hf_equiv hF_surj
  obtain ⟨_, hvol_le₂⟩ :=
    riemannianVolume_le_of_bcg_surjective hd φ.symm hg hg_atomless hg_equiv hG_surj
  have hvol_eq : μ₂ Set.univ = μ₁ Set.univ := le_antisymm hvol_le₁ hvol_le₂
  have hJ_le : ∀ y, J y ≤ 1 := bcgQuotientJac_le_one hd φ hf hf_atomless hf_equiv
  have hJ_cont : Continuous J :=
    continuous_normDet_mfderiv
      ((contMDiff_bcgQuotientMap φ hf hf_atomless hf_equiv).of_le (by simp))
  have hint_eq : ∫⁻ y, ENNReal.ofReal (J y) ∂μ₁ = ∫⁻ _, (1 : ℝ≥0∞) ∂μ₁ := by
    refine le_antisymm ?_ ?_
    · exact lintegral_mono fun y ↦ by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hJ_le y)
    · rw [lintegral_one, ← hvol_eq]
      exact hvol_int
  have hJ_nonneg : ∀ y, 0 ≤ J y := fun _ ↦ LinearMap.normDet_nonneg _
  have hJ_ae : ∀ᵐ y ∂μ₁, J y = 1 := by
    have hdiff_zero : ∫⁻ y, ENNReal.ofReal (1 - J y) ∂μ₁ = 0 := by
      have hsum : ∫⁻ y, (ENNReal.ofReal (1 - J y) + ENNReal.ofReal (J y)) ∂μ₁ =
          ∫⁻ _, (1 : ℝ≥0∞) ∂μ₁ := by
        refine lintegral_congr fun y ↦ ?_
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hJ_le y)) (hJ_nonneg y),
          sub_add_cancel, ENNReal.ofReal_one]
      have hmeas_lhs : Measurable (fun y ↦ ENNReal.ofReal (1 - J y)) :=
        ENNReal.continuous_ofReal.measurable.comp (continuous_const.sub hJ_cont).measurable
      rw [lintegral_add_left hmeas_lhs (fun y ↦ ENNReal.ofReal (J y)), hint_eq] at hsum
      have hfin : (∫⁻ _, (1 : ℝ≥0∞) ∂μ₁) ≠ ⊤ := by
        rw [lintegral_one]; exact measure_ne_top μ₁ Set.univ
      exact (ENNReal.add_left_inj hfin).mp (hsum.trans (zero_add _).symm)
    have hmeas_diff : AEMeasurable (fun y ↦ ENNReal.ofReal (1 - J y)) μ₁ :=
      (ENNReal.continuous_ofReal.comp (continuous_const.sub hJ_cont)).measurable.aemeasurable
    filter_upwards [(lintegral_eq_zero_iff' hmeas_diff).mp hdiff_zero] with y hy
    have hle0 : 1 - J y ≤ 0 := ENNReal.ofReal_eq_zero.mp hy
    linarith [hJ_le y]
  have hJ_all : ∀ y : HyperbolicQuotient Γ₁, J y = 1 := fun y ↦ by
    by_contra hne
    have hlt : J y < 1 := lt_of_le_of_ne (hJ_le y) hne
    let W : Set (HyperbolicQuotient Γ₁) := {z | J z < 1}
    have hW_open : IsOpen W := isOpen_lt hJ_cont continuous_const
    have hW_pos : 0 < μ₁ W := hW_open.measure_pos μ₁ ⟨y, hlt⟩
    have hW_zero : μ₁ W = 0 := by
      refine measure_mono_null (fun z hz ↦ ?_) hJ_ae
      change J z ≠ 1
      exact ne_of_lt hz
    exact hW_pos.ne' hW_zero
  have hnoatom := hasNoHeavyAtom_visualMeasure_map_of_atomless hf hf_atomless
  have hE : 2 ≤ Module.finrank ℝ Euc := by simpa [finrank_euclideanSpace_fin] using hd
  have hF_inner : ∀ (p : UpperHalfSpace Euc) (u v : TangentSpace 𝓘(ℝ, ModV) p),
      ⟪mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) (bcgMapUpperHalfSpace f) p u,
        mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) (bcgMapUpperHalfSpace f) p v⟫_ℝ = ⟪u, v⟫_ℝ := fun p ↦ by
    refine (mfderiv_bcgMapUpperHalfSpace_normDet_eq_one_iff hE hf hnoatom p).mp ?_
    rw [← bcgQuotientJac_mk φ hf hf_atomless hf_equiv p]
    exact hJ_all _
  have hF_loc : IsLocalRiemannianIsometry 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) (bcgMapUpperHalfSpace f) :=
    { contMDiff := contMDiff_bcgMapUpperHalfSpace hf hnoatom
      isInvertible_mfderiv := fun p ↦ by
        have hinj : Function.Injective
            (mfderiv 𝓘(ℝ, ModV) 𝓘(ℝ, ModV) (bcgMapUpperHalfSpace f) p) := fun u v huv ↦ by
          have hsq : ‖u - v‖ ^ 2 = 0 := by
            rw [← real_inner_self_eq_norm_sq, ← hF_inner p (u - v) (u - v), map_sub, huv, sub_self,
              inner_zero_left]
          exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
        exact isInvertible_mfderiv_of_injective rfl hinj
      inner_mfderiv := hF_inner }
  let _ : MetricSpace (UpperHalfSpace Euc) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, ModV) (UpperHalfSpace Euc)
  have _ : CompleteSpace (UpperHalfSpace Euc) := UpperHalfSpace.completeSpace_of_riemannianMetric
  let Φ : Isom 𝓘(ℝ, ModV) (UpperHalfSpace Euc) := hF_loc.toRiemannianIsometry
  let h : OrthochronousLorentz ModV := upperHalfSpaceIsomMulEquivLorentz Φ
  have hΦ_eq : lorentzToUpperHalfSpaceIsom h = Φ :=
    upperHalfSpaceIsomMulEquivLorentz.symm_apply_apply Φ
  have hF_eq : ∀ x : UpperHalfSpace Euc,
      bcgMapUpperHalfSpace f x = lorentzToUpperHalfSpaceIsom h x := fun x ↦ by
    have hx := congrArg (fun Ψ : Isom 𝓘(ℝ, ModV) (UpperHalfSpace Euc) ↦ Ψ x) hΦ_eq
    exact (hF_loc.coe_toRiemannianIsometry x).symm.trans hx.symm
  refine ⟨h, hF_eq, fun γ ↦ ?_⟩
  apply OrthochronousLorentz.ext_on_hyperboloid
  intro q
  let x := hyperboloidToUpperHalfSpace q
  have hx : cayleyToHyperboloid x = q := cayley_hyperboloidToUpperHalfSpace q
  have h1 := bcgMapUpperHalfSpace_lorentz hf hnoatom (hf_equiv γ)
    (lorentzToUpperHalfSpaceIsom h⁻¹ x)
  rw [hF_eq, hF_eq] at h1
  have h2 := congrArg cayleyToHyperboloid h1
  simp only [cayleyToHyperboloid_lorentzToUpperHalfSpaceIsom, hx] at h2
  have h3 : (h * γ.1.1 * h⁻¹) • q = (φ γ).1.1 • q := by
    rw [mul_smul, mul_smul]
    simpa only [← mul_smul, mul_inv_cancel, one_smul] using h2
  simpa only [OrthochronousLorentz.coe_smul_hyperboloid] using congrArg Subtype.val h3

end BCGVolumeRigidity

end TauCeti

end
