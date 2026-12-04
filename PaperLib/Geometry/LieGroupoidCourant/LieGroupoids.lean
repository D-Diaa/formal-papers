module

public import PaperLib.Geometry.Manifold.LieGroupoid.Basic
public import PaperLib.Geometry.Manifold.LieGroupoid.Morphism
public import Mathlib.CategoryTheory.Groupoid.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.FiberProduct.Manifold
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.Submersion.Basic
public import TauCeti.Geometry.Manifold.Submersion.Split

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Smooth Lie Groupoids, Canonical Constructors, and Induced Groupoid Functors

This module extends `_root_.LieGroupoid` (`PaperLib.Geometry.Manifold.LieGroupoid.Basic`) and
`LieGroupoid.Morphism` (`PaperLib.Geometry.Manifold.LieGroupoid.Morphism`) with the global
differential-geometric theory of composable arrow manifolds, tangent multiplication, orbits,
canonical Lie groupoid constructors, and induced category functors over finite-dimensional
boundaryless `C^∞` real manifolds. All results are proved under standard Lean axioms.

## Main declarations

* `Manifold.transverse_of_isSubmersion_left`, `Manifold.transverse_of_isSubmersion_right`,
  `Manifold.isSubmersion_snd`, `Manifold.isSubmersion_const_unit`,
  `Manifold.isSubmersion_const_zero`: transversality against a smooth submersion, submersion of
  the second product projection, and submersion of constant maps to `Unit` and `Fin 0 → ℝ`.
* `LieGroupoid.ComposablePairs`, `LieGroupoid.composableModel`,
  `LieGroupoid.composablePairsHomeomorph`, `LieGroupoid.composablePairsDiffeomorph`: nominal
  embedded smooth fiber-product manifold `G^{(2)} = {(g, h) ∈ G × G | src g = tgt h}` with
  `PullbackGroupoid` charts and smooth multiplication `LieGroupoid.contMDiff_mul_composablePairs`.
* `LieGroupoid.composableTangentSubmodule`, `LieGroupoid.composableTangentEquiv`,
  `LieGroupoid.mulTangent`, `LieGroupoid.rightTransEquiv`:
  tangent fiber product, linearized multiplication, and right
  translation `ker(ds_{unit(tgt g)}) ≃ₗ[ℝ] ker(ds_g)`.
* `LieGroupoid.orbit`, `LieGroupoid.orbitSetoid`, `LieGroupoid.OrbitSpace`,
  `LieGroupoid.isotropyGroup_one_coe`, `LieGroupoid.isotropyGroup_inv_coe`,
  `LieGroupoid.isotropyGroup_mul_coe`: orbits, orbit quotient, and isotropy-group coercions on
  `LieGroupoid.isotropyGroup`.
* `LieGroupoid.discrete_orbit`, `LieGroupoid.ofLieAddGroup`, `LieGroupoid.action`,
  `LieGroupoid.realAddGroupoid`, `LieGroupoid.realPairGroupoid`: discrete orbit law, additive Lie
  group delooping, and action groupoids, plus `pair_*` / `ofLieGroupIsotropyEquiv` bridges and
  non-vacuity witnesses.
* `LieGroupoid.Morphism.toFunctor`: induced functor `M₁ ⥤ M₂` on `LieGroupoid.toCategoryGroupoid`
  from a smooth Lie groupoid morphism `G₁.Morphism G₂`.
-/

public section

noncomputable section

open Bundle CategoryTheory Function Set Filter
open scoped Manifold Topology ContDiff

namespace Manifold

/-! ### Transversality of submersions and basic projection submersions -/

section SubmersionTransverse

variable {EX HX X EY HY Y EN HN N : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IX : ModelWithCorners ℝ EX HX} {IY : ModelWithCorners ℝ EY HY}
  {IN : ModelWithCorners ℝ EN HN}
  [TopologicalSpace X] [ChartedSpace HX X]
  [TopologicalSpace Y] [ChartedSpace HY Y]
  [TopologicalSpace N] [ChartedSpace HN N]
  {n : ℕ∞ω} {f : X → N} {g : Y → N}

/-- If `f : X → N` is a `C^n` submersion (`1 ≤ n`), then `f` and any map `g : Y → N` are
transverse at every pair `(x, y)` with `f x = g y`. -/
theorem transverse_of_isSubmersion_left (hn : 1 ≤ n) (hf : IsSubmersion IX IN n f)
    (g : Y → N) :
    ∀ p : X × Y, f p.1 = g p.2 →
      (mfderiv IX IN f p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (f p.1)).toContinuousLinearMap).comp
          (mfderiv IY IN g p.2)).range = ⊤ := by
  intro p _
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have htop : (mfderiv IX IN f p.1).range = ⊤ :=
    LinearMap.range_eq_top.mpr (hf.surjective_mfderiv hn0 p.1)
  rw [htop, top_sup_eq]

/-- If `g : Y → N` is a `C^n` submersion (`1 ≤ n`), then any map `f : X → N` and `g` are
transverse at every pair `(x, y)` with `f x = g y`. -/
theorem transverse_of_isSubmersion_right (hn : 1 ≤ n) (f : X → N)
    (hg : IsSubmersion IY IN n g) :
    ∀ p : X × Y, f p.1 = g p.2 →
      (mfderiv IX IN f p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (f p.1)).toContinuousLinearMap).comp
          (mfderiv IY IN g p.2)).range = ⊤ := by
  intro p _
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have htop : (((tangentSpaceCast IN (g p.2) (f p.1)).toContinuousLinearMap).comp
      (mfderiv IY IN g p.2)).range = ⊤ :=
    LinearMap.range_eq_top.mpr
      ((tangentSpaceCast IN (g p.2) (f p.1)).surjective.comp (hg.surjective_mfderiv hn0 p.2))
  rw [htop, sup_top_eq]

/-- The second projection of a product of `C^n` manifolds is a `C^n` submersion. -/
theorem isSubmersion_snd [IsManifold IX n X] [IsManifold IY n Y] :
    IsSubmersion (IX.prod IY) IY n (@Prod.snd X Y) := by
  refine ((isSubmersionOfComplement_iff (F := EX)).mpr fun p ↦ ?_).isSubmersion
  refine .mk_of_continuousAt continuous_snd.continuousAt
    (ContinuousLinearEquiv.prodComm ℝ EX EY) (chartAt (ModelProd HX HY) p) (chartAt HY p.2)
    (mem_chart_source _ p) (mem_chart_source _ p.2) (IsManifold.chart_mem_maximalAtlas p)
    (IsManifold.chart_mem_maximalAtlas p.2) fun y hy ↦ ?_
  rw [← extChartAt, ← extChartAt] at *
  rw [extChartAt_prod] at hy ⊢
  exact (extChartAt IY p.2).right_inv hy.2

/-- The constant map to `Unit` on a boundaryless finite-dimensional `C^∞` manifold is a `C^∞`
submersion. -/
theorem isSubmersion_const_unit [FiniteDimensional ℝ EX] [IX.Boundaryless] [IsManifold IX ∞ X] :
    IsSubmersion IX 𝓘(ℝ, Unit) ∞ (fun _ : X ↦ ()) :=
  (ContMDiff.isSubmersionOfComplement_of_surjective_mfderiv
    (contMDiff_const : ContMDiff IX 𝓘(ℝ, Unit) ∞ fun _ : X ↦ ()) (WithTop.coe_le_coe.mpr le_top)
    fun _ (u : Unit) ↦ ⟨0, Subsingleton.elim _ u⟩).isSubmersion

/-- The constant map to the zero-dimensional model `Fin 0 → ℝ` on a `C^∞` manifold is a `C^∞`
submersion. -/
theorem isSubmersion_const_zero [IsManifold IX ∞ X] :
    IsSubmersion IX 𝓘(ℝ, Fin 0 → ℝ) ∞ (fun _ : X ↦ (0 : Fin 0 → ℝ)) := by
  refine IsSubmersionOfComplement.isSubmersion (F := EX)
    (isSubmersionOfComplement_iff.2 fun x ↦ ?_)
  let eqv : EX ≃L[ℝ] ((Fin 0 → ℝ) × EX) :=
    { toFun := fun v ↦ (0, v)
      invFun := fun p ↦ p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      continuous_toFun := continuous_const.prodMk continuous_id
      continuous_invFun := continuous_snd }
  exact IsSubmersionAtOfComplement.mk_of_charts eqv (chartAt HX x)
    (chartAt (Fin 0 → ℝ) (0 : Fin 0 → ℝ))
    (mem_chart_source HX x) (mem_chart_source (Fin 0 → ℝ) (0 : Fin 0 → ℝ))
    (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas (0 : Fin 0 → ℝ))
    (fun _ _ ↦ mem_chart_source (Fin 0 → ℝ) (0 : Fin 0 → ℝ)) (fun _ _ ↦ rfl)

end SubmersionTransverse

end Manifold

/-! ### Composable pairs, smooth basic properties, and tangent multiplication -/

namespace LieGroupoid

universe u v w z

/-- The Euclidean model with corners of `LG.ComposablePairs` for model spaces `EG` and `EM`. -/
abbrev composableModel (EG EM : Type*)
    [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] :=
  𝓘(ℝ, Fin (Module.finrank ℝ EG + Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ)

section ComposablePairs

variable {EM HM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {EG HG : Type v} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {M : Type w} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {G : Type z} [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G]
  (LG : LieGroupoid IM IG M G)

/-- The space `G^{(2)} = {(g, h) ∈ G × G | src g = tgt h}` of composable arrow pairs, packaged as
a nominal structure to carry its own manifold atlas without polluting `Subtype`. -/
@[ext] structure ComposablePairs where
  /-- Underlying arrow pair `(g, h) ∈ G × G`. -/
  pair : G × G
  /-- Composability condition `src g = tgt h`. -/
  composable : LG.src pair.1 = LG.tgt pair.2

/-- Subspace topology on `LG.ComposablePairs` induced by `ComposablePairs.pair`. -/
instance instTopologicalSpaceComposablePairs : TopologicalSpace LG.ComposablePairs :=
  TopologicalSpace.induced ComposablePairs.pair inferInstance

/-- Canonical homeomorphism between `LG.ComposablePairs` and the subtype
`{p : G × G // LG.src p.1 = LG.tgt p.2}`. -/
@[expose] def composablePairsHomeomorph :
    LG.ComposablePairs ≃ₜ {p : G × G // LG.src p.1 = LG.tgt p.2} where
  toFun p := ⟨p.pair, p.composable⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

end ComposablePairs

section Basic

variable {EM HM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {EG HG : Type v} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {M : Type w} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {G : Type z} [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G]
  (LG : LieGroupoid IM IG M G)

section ComposablePairsManifold

variable [FiniteDimensional ℝ EM] [IM.Boundaryless] [FiniteDimensional ℝ EG] [IG.Boundaryless]

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [FiniteDimensional ℝ EG] [IG.Boundaryless] in
private theorem transverse_src_tgt :
    ∀ p : G × G, LG.src p.1 = LG.tgt p.2 →
      (mfderiv IG IM LG.src p.1).range ⊔
        (((tangentSpaceCast IM (LG.tgt p.2) (LG.src p.1)).toContinuousLinearMap).comp
          (mfderiv IG IM LG.tgt p.2)).range = ⊤ :=
  Manifold.transverse_of_isSubmersion_left (WithTop.coe_le_coe.mpr le_top)
    LG.isSubmersion_src LG.tgt

private theorem tpIsManifold :
    let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
      LG.contMDiff_src LG.contMDiff_tgt (transverse_src_tgt LG)
    IsManifold (composableModel EG EM) ∞ {p : G × G // LG.src p.1 = LG.tgt p.2} :=
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    LG.contMDiff_src LG.contMDiff_tgt (transverse_src_tgt LG)
  TauCeti.isManifold_transverseFiberProduct (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    LG.contMDiff_src LG.contMDiff_tgt (transverse_src_tgt LG)

/-- Canonical transverse fiber-product `ChartedSpace` structure on `LG.ComposablePairs`. -/
instance instChartedSpaceComposablePairs :
    ChartedSpace (Fin (Module.finrank ℝ EG + Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ)
      LG.ComposablePairs :=
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    LG.contMDiff_src LG.contMDiff_tgt
    (Manifold.transverse_of_isSubmersion_left (WithTop.coe_le_coe.mpr le_top)
      LG.isSubmersion_src LG.tgt)
  LG.composablePairsHomeomorph.pullbackChartedSpace

/-- Canonical `C^∞` manifold structure on `LG.ComposablePairs`. -/
instance instIsManifoldComposablePairs {n : ℕ∞ω} [ENat.LEInfty n] :
    IsManifold (composableModel EG EM) n LG.ComposablePairs := by
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    LG.contMDiff_src LG.contMDiff_tgt (transverse_src_tgt LG)
  have _ := tpIsManifold LG
  have _ : IsManifold (composableModel EG EM) ∞ LG.ComposablePairs :=
    LG.composablePairsHomeomorph.pullback_isManifold (composableModel EG EM) ∞
  exact IsManifold.of_le ENat.LEInfty.out

/-- Canonical `C^∞` diffeomorphism identifying `LG.ComposablePairs` with the transverse
fiber-product subtype `{p : G × G // LG.src p.1 = LG.tgt p.2}`. -/
def composablePairsDiffeomorph :
    let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
      LG.contMDiff_src LG.contMDiff_tgt
      (Manifold.transverse_of_isSubmersion_left (WithTop.coe_le_coe.mpr le_top)
        LG.isSubmersion_src LG.tgt)
    LG.ComposablePairs ≃ₘ^∞⟮composableModel EG EM, composableModel EG EM⟯
      {p : G × G // LG.src p.1 = LG.tgt p.2} :=
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    LG.contMDiff_src LG.contMDiff_tgt (transverse_src_tgt LG)
  have _ := tpIsManifold LG
  LG.composablePairsHomeomorph.pullbackDiffeomorph (composableModel EG EM) ∞

@[simp] theorem composablePairsDiffeomorph_apply (p : LG.ComposablePairs) :
    LG.composablePairsDiffeomorph p = ⟨p.pair, p.composable⟩ :=
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    LG.contMDiff_src LG.contMDiff_tgt (transverse_src_tgt LG)
  have _ := tpIsManifold LG
  congrFun (LG.composablePairsHomeomorph.coe_pullbackDiffeomorph (composableModel EG EM) ∞) p

@[simp] theorem composablePairsDiffeomorph_symm_apply
    (p : {p : G × G // LG.src p.1 = LG.tgt p.2}) :
    (let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
      LG.contMDiff_src LG.contMDiff_tgt
      (Manifold.transverse_of_isSubmersion_left (WithTop.coe_le_coe.mpr le_top)
        LG.isSubmersion_src LG.tgt)
    LG.composablePairsDiffeomorph.symm p) = ⟨p.1, p.2⟩ :=
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    LG.contMDiff_src LG.contMDiff_tgt (transverse_src_tgt LG)
  have _ := tpIsManifold LG
  congrFun
    (LG.composablePairsHomeomorph.coe_pullbackDiffeomorph_symm (composableModel EG EM) ∞) p

/-- The inclusion `ComposablePairs.pair : LG.ComposablePairs → G × G` is a smooth embedding. -/
theorem isSmoothEmbedding_coe_composablePairs :
    Manifold.IsSmoothEmbedding (composableModel EG EM) (IG.prod IG) ∞
      (ComposablePairs.pair : LG.ComposablePairs → G × G) := by
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    LG.contMDiff_src LG.contMDiff_tgt (transverse_src_tgt LG)
  have _ := tpIsManifold LG
  have hsub := TauCeti.isSmoothEmbedding_coe_transverseFiberProduct (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) LG.contMDiff_src LG.contMDiff_tgt (transverse_src_tgt LG)
  have hcomp := TauCeti.isSmoothEmbedding_comp_diffeomorph LG.composablePairsDiffeomorph hsub
  rwa [show (Subtype.val ∘ LG.composablePairsDiffeomorph : LG.ComposablePairs → G × G) =
      ComposablePairs.pair from
    funext fun p ↦ congrArg Subtype.val (LG.composablePairsDiffeomorph_apply p)] at hcomp

/-- Smoothness of the first projection `LG.ComposablePairs → G`. -/
theorem contMDiff_fst_composablePairs :
    ContMDiff (composableModel EG EM) IG ∞ (fun p : LG.ComposablePairs ↦ p.pair.1) :=
  contMDiff_fst.comp (isSmoothEmbedding_coe_composablePairs LG).contMDiff

/-- Smoothness of the second projection `LG.ComposablePairs → G`. -/
theorem contMDiff_snd_composablePairs :
    ContMDiff (composableModel EG EM) IG ∞ (fun p : LG.ComposablePairs ↦ p.pair.2) :=
  contMDiff_snd.comp (isSmoothEmbedding_coe_composablePairs LG).contMDiff

/-- Smoothness of groupoid multiplication as a map `LG.ComposablePairs → G`. -/
theorem contMDiff_mul_composablePairs :
    ContMDiff (composableModel EG EM) IG ∞
      (fun p : LG.ComposablePairs ↦ LG.mul p.pair.1 p.pair.2) :=
  LG.contMDiffOn_mul.comp_contMDiff
    (isSmoothEmbedding_coe_composablePairs LG).contMDiff (fun p ↦ p.composable)

/-- Pairing two smooth maps `f₁, f₂ : Z → G` with `LG.src ∘ f₁ = LG.tgt ∘ f₂` gives a smooth map
into `LG.ComposablePairs`. -/
theorem contMDiff_mk_composablePairs {EZ HZ Z : Type*}
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
    {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z]
    {f₁ f₂ : Z → G} (hf₁ : ContMDiff IZ IG ∞ f₁) (hf₂ : ContMDiff IZ IG ∞ f₂)
    (h : ∀ z : Z, LG.src (f₁ z) = LG.tgt (f₂ z)) :
    ContMDiff IZ (composableModel EG EM) ∞
      (fun z ↦ (⟨(f₁ z, f₂ z), h z⟩ : LG.ComposablePairs)) :=
  (isSmoothEmbedding_coe_composablePairs LG).contMDiff_iff_comp.mpr (hf₁.prodMk hf₂)

/-- Multiplying two smooth maps `f₁, f₂ : Z → G` with `LG.src ∘ f₁ = LG.tgt ∘ f₂` is smooth. -/
theorem contMDiff_mul_mk {EZ HZ Z : Type*}
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
    {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z]
    {f₁ f₂ : Z → G} (hf₁ : ContMDiff IZ IG ∞ f₁) (hf₂ : ContMDiff IZ IG ∞ f₂)
    (h : ∀ z : Z, LG.src (f₁ z) = LG.tgt (f₂ z)) :
    ContMDiff IZ IG ∞ (fun z ↦ LG.mul (f₁ z) (f₂ z)) :=
  (contMDiff_mul_composablePairs LG).comp (contMDiff_mk_composablePairs LG hf₁ hf₂ h)

end ComposablePairsManifold

/-- Congruence helper for `LG.mul` when composable arrow components are equal. -/
theorem mul_congr {p q : LG.ComposablePairs}
    (h₁ : p.pair.1 = q.pair.1) (h₂ : p.pair.2 = q.pair.2) :
    LG.mul p.pair.1 p.pair.2 = LG.mul q.pair.1 q.pair.2 := by
  rw [h₁, h₂]

/-- Multiplying on the left by an arrow equal to `LG.unit (LG.tgt h)` acts as the identity. -/
theorem mul_eq_right_of_eq_unit {g h : G} (hg : g = LG.unit (LG.tgt h)) :
    LG.mul g h = h := by
  subst hg; exact LG.mul_unit_left h

/-- Multiplying on the right by an arrow equal to `LG.unit (LG.src g)` acts as the identity. -/
theorem mul_eq_left_of_eq_unit {g h : G} (hh : h = LG.unit (LG.src g)) :
    LG.mul g h = g := by
  subst hh; exact LG.mul_unit_right g

/-- The differential of `src` splits the differential of `unit` at every base point. -/
theorem mfderiv_src_comp_unit (x : M) :
    (mfderiv IG IM LG.src (LG.unit x)).comp (mfderiv IM IG LG.unit x) =
      ContinuousLinearMap.id ℝ (TangentSpace IM x) := by
  rw [← mfderiv_comp x (LG.contMDiff_src.mdifferentiableAt (by simp))
    (LG.contMDiff_unit.mdifferentiableAt (by simp)),
    LeftInverse.comp_eq_id LG.src_unit, mfderiv_id]

/-- The differential of `tgt` splits the differential of `unit` at every base point. -/
theorem mfderiv_tgt_comp_unit (x : M) :
    (mfderiv IG IM LG.tgt (LG.unit x)).comp (mfderiv IM IG LG.unit x) =
      ContinuousLinearMap.id ℝ (TangentSpace IM x) := by
  rw [← mfderiv_comp x (LG.contMDiff_tgt.mdifferentiableAt (by simp))
    (LG.contMDiff_unit.mdifferentiableAt (by simp)),
    LeftInverse.comp_eq_id LG.tgt_unit, mfderiv_id]

/-- The differential of `unit` is injective at every base point `x : M`. -/
theorem injective_mfderiv_unit (x : M) : Injective (mfderiv IM IG LG.unit x) :=
  LeftInverse.injective fun v ↦ DFunLike.congr_fun (LG.mfderiv_src_comp_unit x) v

/-! ### Tangent fiber product and linear right translation on `src`-fibers -/

/-- The `ℝ`-submodule of `T_{p.pair.1} G × T_{p.pair.2} G` consisting of tangent pairs `(u, w)`
satisfying `ds(u) = dt(w)`. -/
@[expose] def composableTangentSubmodule (p : LG.ComposablePairs) :
    Submodule ℝ (TangentSpace IG p.pair.1 × TangentSpace IG p.pair.2) :=
  LinearMap.ker
    ((mfderiv IG IM LG.src p.pair.1).toLinearMap.comp
        (LinearMap.fst ℝ (TangentSpace IG p.pair.1) (TangentSpace IG p.pair.2)) -
      (tangentSpaceCast IM (LG.tgt p.pair.2) (LG.src p.pair.1)).toLinearMap.comp
        ((mfderiv IG IM LG.tgt p.pair.2).toLinearMap.comp
          (LinearMap.snd ℝ (TangentSpace IG p.pair.1) (TangentSpace IG p.pair.2))))

@[simp] theorem mem_composableTangentSubmodule_iff (p : LG.ComposablePairs)
    (uw : TangentSpace IG p.pair.1 × TangentSpace IG p.pair.2) :
    uw ∈ LG.composableTangentSubmodule p ↔
      mfderiv IG IM LG.src p.pair.1 uw.1 =
        tangentSpaceCast IM (LG.tgt p.pair.2) (LG.src p.pair.1)
          (mfderiv IG IM LG.tgt p.pair.2 uw.2) := by
  simp [composableTangentSubmodule, sub_eq_zero]

section TangentMultiplication

variable [FiniteDimensional ℝ EM] [IM.Boundaryless] [FiniteDimensional ℝ EG] [IG.Boundaryless]

private theorem mem_composableTangentSubmodule_mfderiv_coe (p : LG.ComposablePairs)
    (ξ : TangentSpace (composableModel EG EM) p) :
    (mfderiv (composableModel EG EM) IG (fun q : LG.ComposablePairs ↦ q.pair.1) p ξ,
      mfderiv (composableModel EG EM) IG (fun q : LG.ComposablePairs ↦ q.pair.2) p ξ) ∈
      LG.composableTangentSubmodule p := by
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    LG.contMDiff_src LG.contMDiff_tgt (transverse_src_tgt LG)
  have _ := tpIsManifold LG
  rw [mem_composableTangentSubmodule_iff]
  have hval :=
    ((isSmoothEmbedding_coe_composablePairs LG).contMDiff p).mdifferentiableAt (by simp)
  set η := mfderiv (composableModel EG EM) (composableModel EG EM)
    LG.composablePairsDiffeomorph p ξ
  have hchain : mfderiv (composableModel EG EM) (IG.prod IG) ComposablePairs.pair p ξ =
      mfderiv (composableModel EG EM) (IG.prod IG) Subtype.val
        (LG.composablePairsDiffeomorph p) η := by
    have hfun : (ComposablePairs.pair : LG.ComposablePairs → G × G) =
        Subtype.val ∘ LG.composablePairsDiffeomorph :=
      funext fun q ↦ (congrArg Subtype.val (LG.composablePairsDiffeomorph_apply q)).symm
    have hsub := (TauCeti.isSmoothEmbedding_coe_transverseFiberProduct (n := ∞)
      (WithTop.coe_le_coe.mpr le_top) LG.contMDiff_src LG.contMDiff_tgt
      (transverse_src_tgt LG)).contMDiff
    have hd := mfderiv_comp p ((hsub (LG.composablePairsDiffeomorph p)).mdifferentiableAt (by simp))
      (LG.composablePairsDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    rw [← hfun] at hd
    exact DFunLike.congr_fun hd ξ
  have hmem_at : ∀ (q : {p : G × G // LG.src p.1 = LG.tgt p.2})
      (_ : q = ⟨p.pair, p.composable⟩) (ζ : TangentSpace (composableModel EG EM) q),
      mfderiv IG IM LG.src p.pair.1
          (mfderiv (composableModel EG EM) (IG.prod IG) Subtype.val q ζ).1 =
        tangentSpaceCast IM (LG.tgt p.pair.2) (LG.src p.pair.1)
          (mfderiv IG IM LG.tgt p.pair.2
            (mfderiv (composableModel EG EM) (IG.prod IG) Subtype.val q ζ).2) := by
    rintro q rfl ζ
    exact (TauCeti.mem_range_mfderiv_coe_transverseFiberProduct_iff (n := ∞)
      (WithTop.coe_le_coe.mpr le_top) LG.contMDiff_src LG.contMDiff_tgt
      (transverse_src_tgt LG) ⟨p.pair, p.composable⟩
      (mfderiv (composableModel EG EM) (IG.prod IG) Subtype.val
        ⟨p.pair, p.composable⟩ ζ)).mp ⟨ζ, rfl⟩
  have h₁ : mfderiv (composableModel EG EM) IG
      (fun q : LG.ComposablePairs ↦ q.pair.1) p ξ =
      (mfderiv (composableModel EG EM) (IG.prod IG) ComposablePairs.pair p ξ).1 :=
    hval.mfderiv_fst_apply ξ
  have h₂ : mfderiv (composableModel EG EM) IG
      (fun q : LG.ComposablePairs ↦ q.pair.2) p ξ =
      (mfderiv (composableModel EG EM) (IG.prod IG) ComposablePairs.pair p ξ).2 :=
    hval.mfderiv_snd_apply ξ
  rw [h₁, h₂, hchain]
  exact hmem_at (LG.composablePairsDiffeomorph p) (LG.composablePairsDiffeomorph_apply p) η

private def composableTangentLinearMap (p : LG.ComposablePairs) :
    TangentSpace (composableModel EG EM) p →ₗ[ℝ] LG.composableTangentSubmodule p where
  toFun ξ :=
    ⟨(mfderiv (composableModel EG EM) IG (fun q : LG.ComposablePairs ↦ q.pair.1) p ξ,
      mfderiv (composableModel EG EM) IG (fun q : LG.ComposablePairs ↦ q.pair.2) p ξ),
      LG.mem_composableTangentSubmodule_mfderiv_coe p ξ⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private theorem composableTangentLinearMap_bijective (p : LG.ComposablePairs) :
    Bijective (LG.composableTangentLinearMap p) := by
  let _ := TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
    LG.contMDiff_src LG.contMDiff_tgt (transverse_src_tgt LG)
  have _ := tpIsManifold LG
  have hsub := (TauCeti.isSmoothEmbedding_coe_transverseFiberProduct (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) LG.contMDiff_src LG.contMDiff_tgt
    (transverse_src_tgt LG)).contMDiff
  have hfun : (ComposablePairs.pair : LG.ComposablePairs → G × G) =
      Subtype.val ∘ LG.composablePairsDiffeomorph :=
    funext fun q ↦ (congrArg Subtype.val (LG.composablePairsDiffeomorph_apply q)).symm
  have hcomp_deriv : ∀ (q : LG.ComposablePairs) (ζ : TangentSpace (composableModel EG EM) q),
      mfderiv (composableModel EG EM) (IG.prod IG) ComposablePairs.pair q ζ =
        mfderiv (composableModel EG EM) (IG.prod IG) Subtype.val
          (LG.composablePairsDiffeomorph q)
          (mfderiv (composableModel EG EM) (composableModel EG EM)
            LG.composablePairsDiffeomorph q ζ) := fun q ζ ↦ by
    have hd := mfderiv_comp q ((hsub (LG.composablePairsDiffeomorph q)).mdifferentiableAt (by simp))
      (LG.composablePairsDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    rw [← hfun] at hd
    exact DFunLike.congr_fun hd ζ
  have hval := ((isSmoothEmbedding_coe_composablePairs LG).contMDiff p).mdifferentiableAt (by simp)
  refine ⟨fun ξ₁ ξ₂ h ↦ sub_eq_zero.mp ?_, fun uw ↦ ?_⟩
  · have hdiff1 : mfderiv (composableModel EG EM) IG
        (fun q : LG.ComposablePairs ↦ q.pair.1) p (ξ₁ - ξ₂) = 0 := by
      rw [ContinuousLinearMap.map_sub, sub_eq_zero]
      exact congrArg (fun x : LG.composableTangentSubmodule p ↦ x.1.1) h
    have hdiff2 : mfderiv (composableModel EG EM) IG
        (fun q : LG.ComposablePairs ↦ q.pair.2) p (ξ₁ - ξ₂) = 0 := by
      rw [ContinuousLinearMap.map_sub, sub_eq_zero]
      exact congrArg (fun x : LG.composableTangentSubmodule p ↦ x.1.2) h
    have heq0 := hcomp_deriv p (ξ₁ - ξ₂)
    have hsub_val : mfderiv (composableModel EG EM) (IG.prod IG) ComposablePairs.pair p (ξ₁ - ξ₂) =
        (mfderiv (composableModel EG EM) IG (fun q : LG.ComposablePairs ↦ q.pair.1) p (ξ₁ - ξ₂),
         mfderiv (composableModel EG EM) IG (fun q : LG.ComposablePairs ↦ q.pair.2) p (ξ₁ - ξ₂)) :=
      Prod.ext (hval.mfderiv_fst_apply _).symm (hval.mfderiv_snd_apply _).symm
    rw [hsub_val, hdiff1, hdiff2] at heq0
    have hsub_md := (hsub (LG.composablePairsDiffeomorph p)).mdifferentiableAt (by simp)
    have hη0 := TauCeti.eq_zero_of_mfderiv_transverseFiberProduct (n := ∞)
      (WithTop.coe_le_coe.mpr le_top) LG.contMDiff_src LG.contMDiff_tgt
      (transverse_src_tgt LG) (LG.composablePairsDiffeomorph p) _
      ((hsub_md.mfderiv_fst_apply _).trans (congrArg Prod.fst heq0.symm))
      ((hsub_md.mfderiv_snd_apply _).trans (congrArg Prod.snd heq0.symm))
    have hinv := congrArg
      (mfderiv (composableModel EG EM) (composableModel EG EM)
        LG.composablePairsDiffeomorph.symm (LG.composablePairsDiffeomorph p)) hη0
    rw [LG.composablePairsDiffeomorph.mfderiv_symm_apply_mfderiv_apply (by simp), map_zero] at hinv
    exact hinv
  · have hex : ∀ (q : {p : G × G // LG.src p.1 = LG.tgt p.2}), q = ⟨p.pair, p.composable⟩ →
        ∃ η : TangentSpace (composableModel EG EM) q,
          mfderiv (composableModel EG EM) (IG.prod IG) Subtype.val q η =
            (uw.1.1, uw.1.2) := by
      rintro q rfl
      obtain ⟨η, h₁, h₂⟩ := TauCeti.exists_mfderiv_eq_of_transverseFiberProduct (n := ∞)
        (WithTop.coe_le_coe.mpr le_top) LG.contMDiff_src LG.contMDiff_tgt
        (transverse_src_tgt LG) ⟨p.pair, p.composable⟩
        uw.1.1 uw.1.2 ((LG.mem_composableTangentSubmodule_iff p uw.1).mp uw.2)
      have hqd := (hsub ⟨p.pair, p.composable⟩).mdifferentiableAt (by simp)
      refine ⟨η, Prod.ext ?_ ?_⟩
      · exact (hqd.mfderiv_fst_apply η).symm.trans h₁
      · exact (hqd.mfderiv_snd_apply η).symm.trans h₂
    obtain ⟨η, hη⟩ := hex (LG.composablePairsDiffeomorph p) (LG.composablePairsDiffeomorph_apply p)
    let ξ := mfderiv (composableModel EG EM) (composableModel EG EM)
      LG.composablePairsDiffeomorph.symm (LG.composablePairsDiffeomorph p) η
    have hpair := hcomp_deriv p ξ
    rw [LG.composablePairsDiffeomorph.mfderiv_apply_mfderiv_symm_apply (by simp), hη] at hpair
    refine ⟨ξ, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (hval.mfderiv_fst_apply ξ).trans (congrArg Prod.fst hpair)
    · exact (hval.mfderiv_snd_apply ξ).trans (congrArg Prod.snd hpair)

/-- Canonical `ℝ`-linear equivalence identifying `TangentSpace (composableModel EG EM) p` with
`LG.composableTangentSubmodule p`. -/
def composableTangentEquiv (p : LG.ComposablePairs) :
    TangentSpace (composableModel EG EM) p ≃ₗ[ℝ] LG.composableTangentSubmodule p :=
  LinearEquiv.ofBijective (LG.composableTangentLinearMap p)
    (LG.composableTangentLinearMap_bijective p)

@[simp] theorem composableTangentEquiv_fst (p : LG.ComposablePairs)
    (ξ : TangentSpace (composableModel EG EM) p) :
    (LG.composableTangentEquiv p ξ).1.1 =
      mfderiv (composableModel EG EM) IG (fun q : LG.ComposablePairs ↦ q.pair.1) p ξ := by
  rfl

@[simp] theorem composableTangentEquiv_snd (p : LG.ComposablePairs)
    (ξ : TangentSpace (composableModel EG EM) p) :
    (LG.composableTangentEquiv p ξ).1.2 =
      mfderiv (composableModel EG EM) IG (fun q : LG.ComposablePairs ↦ q.pair.2) p ξ := by
  rfl

theorem mfderiv_fst_composableTangentEquiv_symm (p : LG.ComposablePairs)
    (uw : LG.composableTangentSubmodule p) :
    mfderiv (composableModel EG EM) IG (fun q : LG.ComposablePairs ↦ q.pair.1) p
        ((LG.composableTangentEquiv p).symm uw) = uw.1.1 :=
  congrArg (fun x : LG.composableTangentSubmodule p ↦ x.1.1)
    ((LG.composableTangentEquiv p).apply_symm_apply uw)

theorem mfderiv_snd_composableTangentEquiv_symm (p : LG.ComposablePairs)
    (uw : LG.composableTangentSubmodule p) :
    mfderiv (composableModel EG EM) IG (fun q : LG.ComposablePairs ↦ q.pair.2) p
        ((LG.composableTangentEquiv p).symm uw) = uw.1.2 :=
  congrArg (fun x : LG.composableTangentSubmodule p ↦ x.1.2)
    ((LG.composableTangentEquiv p).apply_symm_apply uw)

/-- Linearized multiplication map on composable tangent pairs over `p : LG.ComposablePairs`. -/
@[expose] def mulTangent (p : LG.ComposablePairs) :
    LG.composableTangentSubmodule p →ₗ[ℝ] TangentSpace IG (LG.mul p.pair.1 p.pair.2) :=
  (mfderiv (composableModel EG EM) IG
      (fun q : LG.ComposablePairs ↦ LG.mul q.pair.1 q.pair.2) p).toLinearMap.comp
    (LG.composableTangentEquiv p).symm.toLinearMap

@[simp] theorem mulTangent_composableTangentEquiv (p : LG.ComposablePairs)
    (ξ : TangentSpace (composableModel EG EM) p) :
    LG.mulTangent p (LG.composableTangentEquiv p ξ) =
      mfderiv (composableModel EG EM) IG
        (fun q : LG.ComposablePairs ↦ LG.mul q.pair.1 q.pair.2) p ξ := by
  change (mfderiv (composableModel EG EM) IG
    (fun q : LG.ComposablePairs ↦ LG.mul q.pair.1 q.pair.2) p)
    ((LG.composableTangentEquiv p).symm (LG.composableTangentEquiv p ξ)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Differentials of two smooth maps `f₁, f₂ : Z → G` with `LG.src ∘ f₁ = LG.tgt ∘ f₂` land in
`LG.composableTangentSubmodule`. -/
theorem mfderiv_mk_mem_composableTangentSubmodule {EZ HZ Z : Type*}
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
    {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z]
    {f₁ f₂ : Z → G} (hf₁ : ContMDiff IZ IG ∞ f₁) (hf₂ : ContMDiff IZ IG ∞ f₂)
    (h : ∀ z : Z, LG.src (f₁ z) = LG.tgt (f₂ z)) (z : Z) (v : TangentSpace IZ z) :
    (mfderiv IZ IG f₁ z v, mfderiv IZ IG f₂ z v) ∈
      LG.composableTangentSubmodule ⟨(f₁ z, f₂ z), h z⟩ := by
  let Φ : Z → LG.ComposablePairs := fun y ↦ ⟨(f₁ y, f₂ y), h y⟩
  have hΦ := (contMDiff_mk_composablePairs LG hf₁ hf₂ h z).mdifferentiableAt (by simp)
  have h₁ : mfderiv IZ IG f₁ z v =
      (LG.composableTangentEquiv (Φ z) (mfderiv IZ (composableModel EG EM) Φ z v)).1.1 :=
    mfderiv_comp_apply z ((contMDiff_fst_composablePairs LG).mdifferentiableAt (by simp)) hΦ v
  have h₂ : mfderiv IZ IG f₂ z v =
      (LG.composableTangentEquiv (Φ z) (mfderiv IZ (composableModel EG EM) Φ z v)).1.2 :=
    mfderiv_comp_apply z ((contMDiff_snd_composablePairs LG).mdifferentiableAt (by simp)) hΦ v
  rw [mem_composableTangentSubmodule_iff]
  dsimp only
  rw [h₁, h₂]
  exact (LG.mem_composableTangentSubmodule_iff (Φ z) _).mp
    (LG.composableTangentEquiv (Φ z) (mfderiv IZ (composableModel EG EM) Φ z v)).2

/-- Chain-rule evaluation of `LG.mulTangent` along a pair of smooth maps `f₁, f₂`. -/
theorem mulTangent_mfderiv_comp {EZ HZ Z : Type*}
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
    {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z]
    {f₁ f₂ : Z → G} (hf₁ : ContMDiff IZ IG ∞ f₁) (hf₂ : ContMDiff IZ IG ∞ f₂)
    (h : ∀ z : Z, LG.src (f₁ z) = LG.tgt (f₂ z)) (z : Z) (v : TangentSpace IZ z) :
    LG.mulTangent ⟨(f₁ z, f₂ z), h z⟩
      ⟨(mfderiv IZ IG f₁ z v, mfderiv IZ IG f₂ z v),
        LG.mfderiv_mk_mem_composableTangentSubmodule hf₁ hf₂ h z v⟩ =
      mfderiv IZ IG (fun y ↦ LG.mul (f₁ y) (f₂ y)) z v := by
  let Φ : Z → LG.ComposablePairs := fun y ↦ ⟨(f₁ y, f₂ y), h y⟩
  have hΦ := (contMDiff_mk_composablePairs LG hf₁ hf₂ h z).mdifferentiableAt (by simp)
  have h₁ : mfderiv IZ IG f₁ z v =
      (LG.composableTangentEquiv (Φ z) (mfderiv IZ (composableModel EG EM) Φ z v)).1.1 :=
    mfderiv_comp_apply z ((contMDiff_fst_composablePairs LG).mdifferentiableAt (by simp)) hΦ v
  have h₂ : mfderiv IZ IG f₂ z v =
      (LG.composableTangentEquiv (Φ z) (mfderiv IZ (composableModel EG EM) Φ z v)).1.2 :=
    mfderiv_comp_apply z ((contMDiff_snd_composablePairs LG).mdifferentiableAt (by simp)) hΦ v
  have heq : (⟨(mfderiv IZ IG f₁ z v, mfderiv IZ IG f₂ z v),
      LG.mfderiv_mk_mem_composableTangentSubmodule hf₁ hf₂ h z v⟩ :
      LG.composableTangentSubmodule (Φ z)) =
      LG.composableTangentEquiv (Φ z) (mfderiv IZ (composableModel EG EM) Φ z v) :=
    Subtype.ext (Prod.ext h₁ h₂)
  rw [heq, LG.mulTangent_composableTangentEquiv]
  exact (mfderiv_comp_apply z
    ((contMDiff_mul_composablePairs LG).mdifferentiableAt (by simp)) hΦ v).symm

/-- Source of a tangent product: `ds(mulTangent p (u, w)) = ds(w)`. -/
theorem mfderiv_src_mulTangent (p : LG.ComposablePairs) (uw : LG.composableTangentSubmodule p) :
    mfderiv IG IM LG.src (LG.mul p.pair.1 p.pair.2) (LG.mulTangent p uw) =
      tangentSpaceCast IM (LG.src p.pair.2) (LG.src (LG.mul p.pair.1 p.pair.2))
        (mfderiv IG IM LG.src p.pair.2 uw.1.2) := by
  set ξ := (LG.composableTangentEquiv p).symm uw
  have huw : uw = LG.composableTangentEquiv p ξ :=
    ((LG.composableTangentEquiv p).apply_symm_apply uw).symm
  rw [huw, LG.mulTangent_composableTangentEquiv]
  have hcomp₁ := mfderiv_comp_apply p (LG.contMDiff_src.mdifferentiableAt (by simp))
    ((contMDiff_mul_composablePairs LG).mdifferentiableAt (by simp)) ξ
  have hcomp₂ := mfderiv_comp_apply p (LG.contMDiff_src.mdifferentiableAt (by simp))
    ((contMDiff_snd_composablePairs LG).mdifferentiableAt (by simp)) ξ
  dsimp only [Function.comp_apply] at hcomp₂
  have hfun : (LG.src ∘ fun q : LG.ComposablePairs ↦ LG.mul q.pair.1 q.pair.2) =
      LG.src ∘ (fun q : LG.ComposablePairs ↦ q.pair.2) := funext fun q ↦ LG.src_mul q.composable
  rw [← hcomp₁, LG.composableTangentEquiv_snd, ← hcomp₂]
  have hcast : ∀ {f₁ f₂ : LG.ComposablePairs → M} (hf : f₁ = f₂),
      mfderiv (composableModel EG EM) IM f₁ p ξ =
        tangentSpaceCast IM (f₂ p) (f₁ p) (mfderiv (composableModel EG EM) IM f₂ p ξ) := by
    intro f₁ f₂ hf; subst hf; rfl
  exact hcast hfun

/-- Target of a tangent product: `dt(mulTangent p (u, w)) = dt(u)`. -/
theorem mfderiv_tgt_mulTangent (p : LG.ComposablePairs) (uw : LG.composableTangentSubmodule p) :
    mfderiv IG IM LG.tgt (LG.mul p.pair.1 p.pair.2) (LG.mulTangent p uw) =
      tangentSpaceCast IM (LG.tgt p.pair.1) (LG.tgt (LG.mul p.pair.1 p.pair.2))
        (mfderiv IG IM LG.tgt p.pair.1 uw.1.1) := by
  set ξ := (LG.composableTangentEquiv p).symm uw
  have huw : uw = LG.composableTangentEquiv p ξ :=
    ((LG.composableTangentEquiv p).apply_symm_apply uw).symm
  rw [huw, LG.mulTangent_composableTangentEquiv]
  have hcomp₁ := mfderiv_comp_apply p (LG.contMDiff_tgt.mdifferentiableAt (by simp))
    ((contMDiff_mul_composablePairs LG).mdifferentiableAt (by simp)) ξ
  have hcomp₂ := mfderiv_comp_apply p (LG.contMDiff_tgt.mdifferentiableAt (by simp))
    ((contMDiff_fst_composablePairs LG).mdifferentiableAt (by simp)) ξ
  dsimp only [Function.comp_apply] at hcomp₂
  have hfun : (LG.tgt ∘ fun q : LG.ComposablePairs ↦ LG.mul q.pair.1 q.pair.2) =
      LG.tgt ∘ (fun q : LG.ComposablePairs ↦ q.pair.1) := funext fun q ↦ LG.tgt_mul q.composable
  rw [← hcomp₁, LG.composableTangentEquiv_fst, ← hcomp₂]
  have hcast : ∀ {f₁ f₂ : LG.ComposablePairs → M} (hf : f₁ = f₂),
      mfderiv (composableModel EG EM) IM f₁ p ξ =
        tangentSpaceCast IM (f₂ p) (f₁ p) (mfderiv (composableModel EG EM) IM f₂ p ξ) := by
    intro f₁ f₂ hf; subst hf; rfl
  exact hcast hfun

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [FiniteDimensional ℝ EG] [IG.Boundaryless] in
private theorem mfderiv_src_tangentSpaceCast_eq_zero {x y : G} (hxy : x = y)
    {w : TangentSpace IG x} (hw : mfderiv IG IM LG.src x w = 0) :
    mfderiv IG IM LG.src y (tangentSpaceCast IG x y w) = 0 := by
  subst hxy; exact hw

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [FiniteDimensional ℝ EG] [IG.Boundaryless] in
/-- Any source-vertical tangent vector `(v, 0)` over `p.pair.1` lies in
`LG.composableTangentSubmodule p`. -/
theorem ker_src_zero_mem_composableTangent (p : LG.ComposablePairs)
    (v : (mfderiv IG IM LG.src p.pair.1).ker) :
    (v.1, (0 : TangentSpace IG p.pair.2)) ∈ LG.composableTangentSubmodule p := by
  simp

private theorem mulTangent_right_cancel_aux {h₀ k : G} (hhk : LG.src h₀ = LG.tgt k)
    (v : (mfderiv IG IM LG.src h₀).ker) :
    let p₁ : LG.ComposablePairs := ⟨(h₀, k), hhk⟩
    let w₁ : TangentSpace IG (LG.mul h₀ k) :=
      LG.mulTangent p₁ ⟨(v.1, 0), LG.ker_src_zero_mem_composableTangent p₁ v⟩
    let p₂ : LG.ComposablePairs := ⟨(LG.mul h₀ k, LG.inv k), by simp [hhk]⟩
    tangentSpaceCast IG (LG.mul (LG.mul h₀ k) (LG.inv k)) h₀
      (LG.mulTangent p₂ ⟨(w₁, 0), by
        rw [mem_composableTangentSubmodule_iff, map_zero, map_zero]
        have hm := LG.mfderiv_src_mulTangent p₁
          ⟨(v.1, 0), LG.ker_src_zero_mem_composableTangent p₁ v⟩
        simpa using hm⟩) = v.1 := by
  intro p₁ w₁ p₂
  let cMap : Unit → M := fun _ ↦ LG.tgt k
  have hcMap : ContMDiff 𝓘(ℝ, Unit) IM ∞ cMap := contMDiff_const
  have htrans := Manifold.transverse_of_isSubmersion_left (IY := 𝓘(ℝ, Unit))
    (WithTop.coe_le_coe.mpr le_top) LG.isSubmersion_src cMap
  let instCS : ChartedSpace _ {q : G × Unit // LG.src q.1 = cMap q.2} :=
    TauCeti.transverseFiberProductChartedSpace (n := ∞) (WithTop.coe_le_coe.mpr le_top)
      LG.contMDiff_src hcMap htrans
  have hMan : IsManifold _ ∞ {q : G × Unit // LG.src q.1 = cMap q.2} :=
    TauCeti.isManifold_transverseFiberProduct (n := ∞) (WithTop.coe_le_coe.mpr le_top)
      LG.contMDiff_src hcMap htrans
  let q₀ : {q : G × Unit // LG.src q.1 = cMap q.2} := ⟨(h₀, ()), hhk⟩
  obtain ⟨ζ, hζ₁, _⟩ := TauCeti.exists_mfderiv_eq_of_transverseFiberProduct (n := ∞)
    (WithTop.coe_le_coe.mpr le_top) LG.contMDiff_src hcMap htrans q₀ v.1 0
    (by simp [cMap])
  let fstS : {q : G × Unit // LG.src q.1 = cMap q.2} → G := Prod.fst ∘ Subtype.val
  have hfstS : ContMDiff _ IG ∞ fstS :=
    contMDiff_fst.comp (TauCeti.isSmoothEmbedding_coe_transverseFiberProduct (n := ∞)
      (WithTop.coe_le_coe.mpr le_top) LG.contMDiff_src hcMap htrans).contMDiff
  let R₁ : {q : G × Unit // LG.src q.1 = cMap q.2} → G := fun q ↦ LG.mul q.1.1 k
  have hR₁ : ContMDiff _ IG ∞ R₁ := contMDiff_mul_mk LG hfstS contMDiff_const (fun q ↦ q.2)
  let R₂ : {q : G × Unit // LG.src q.1 = cMap q.2} → G := fun q ↦ LG.mul (R₁ q) (LG.inv k)
  have hR₂_eq : R₂ = fstS := funext fun q ↦ by
    dsimp [R₂, R₁, fstS]
    rw [LG.mul_assoc q.2 (LG.tgt_inv k).symm]
    exact LG.mul_eq_left_of_eq_unit ((LG.mul_inv_right k).trans (congrArg LG.unit q.2.symm))
  have hm₁ := LG.mulTangent_mfderiv_comp hfstS (contMDiff_const (I' := IG) (c := k))
    (fun q ↦ q.2) q₀ ζ
  have hm₂ := LG.mulTangent_mfderiv_comp hR₁ (contMDiff_const (I' := IG) (c := LG.inv k))
    (fun q ↦ by rw [LG.src_mul q.2, LG.tgt_inv]) q₀ ζ
  have hw₁ : w₁ = mfderiv _ IG R₁ q₀ ζ := by
    have harg : (⟨(v.1, (0 : TangentSpace IG k)),
        LG.ker_src_zero_mem_composableTangent p₁ v⟩ :
        LG.composableTangentSubmodule p₁) =
        ⟨(mfderiv _ IG fstS q₀ ζ, mfderiv _ IG (fun _ ↦ k) q₀ ζ),
          LG.mfderiv_mk_mem_composableTangentSubmodule hfstS
            (contMDiff_const (I' := IG) (c := k)) (fun q ↦ q.2) q₀ ζ⟩ :=
      Subtype.ext (Prod.ext hζ₁.symm (by simp))
    exact (congrArg (LG.mulTangent p₁) harg).trans hm₁
  have hw₂ : ∀ hm : (w₁, (0 : TangentSpace IG (LG.inv k))) ∈ LG.composableTangentSubmodule p₂,
      LG.mulTangent p₂ ⟨(w₁, 0), hm⟩ = mfderiv _ IG R₂ q₀ ζ := fun hm ↦ by
    have harg : (⟨(w₁, (0 : TangentSpace IG (LG.inv k))), hm⟩ :
        LG.composableTangentSubmodule p₂) =
        ⟨(mfderiv _ IG R₁ q₀ ζ, mfderiv _ IG (fun _ ↦ LG.inv k) q₀ ζ),
          LG.mfderiv_mk_mem_composableTangentSubmodule hR₁
            (contMDiff_const (I' := IG) (c := LG.inv k))
            (fun q ↦ by rw [LG.src_mul q.2, LG.tgt_inv]) q₀ ζ⟩ :=
      Subtype.ext (Prod.ext hw₁ (by simp))
    exact (congrArg (LG.mulTangent p₂) harg).trans hm₂
  rw [hw₂]
  have hcast : ∀ {f₁ f₂ : {q : G × Unit // LG.src q.1 = cMap q.2} → G} (hf : f₁ = f₂),
      tangentSpaceCast IG (f₁ q₀) (f₂ q₀) (mfderiv _ IG f₁ q₀ ζ) = mfderiv _ IG f₂ q₀ ζ := by
    intro f₁ f₂ hf; subst hf; rfl
  exact (hcast hR₂_eq).trans hζ₁

/-- Right-translation linear equivalence `ker(ds_{unit(tgt g)}) ≃ₗ[ℝ] ker(ds_g)` induced by
`c ↦ d(mul)_{(unit(tgt g), g)}(c, 0)`. -/
def rightTransEquiv (g : G) :
    (mfderiv IG IM LG.src (LG.unit (LG.tgt g))).ker ≃ₗ[ℝ] (mfderiv IG IM LG.src g).ker :=
  let p₁ : LG.ComposablePairs := ⟨(LG.unit (LG.tgt g), g), LG.src_unit (LG.tgt g)⟩
  let p₂ : LG.ComposablePairs := ⟨(g, LG.inv g), (LG.tgt_inv g).symm⟩
  { toFun := fun c ↦
      ⟨tangentSpaceCast IG (LG.mul (LG.unit (LG.tgt g)) g) g
        (LG.mulTangent p₁ ⟨(c.1, 0), LG.ker_src_zero_mem_composableTangent p₁ c⟩),
        LinearMap.mem_ker.mpr <| LG.mfderiv_src_tangentSpaceCast_eq_zero (LG.mul_unit_left g) <| by
          simpa using LG.mfderiv_src_mulTangent p₁
            ⟨(c.1, 0), LG.ker_src_zero_mem_composableTangent p₁ c⟩⟩
    map_add' := fun c₁ c₂ ↦ by
      ext
      have hadd : (⟨((c₁ + c₂).1, 0), LG.ker_src_zero_mem_composableTangent p₁ (c₁ + c₂)⟩ :
          LG.composableTangentSubmodule p₁) =
          ⟨(c₁.1, 0), LG.ker_src_zero_mem_composableTangent p₁ c₁⟩ +
            ⟨(c₂.1, 0), LG.ker_src_zero_mem_composableTangent p₁ c₂⟩ := by
        ext <;> simp
      change tangentSpaceCast IG (LG.mul (LG.unit (LG.tgt g)) g) g
          (LG.mulTangent p₁ ⟨((c₁ + c₂).1, 0), _⟩) =
        tangentSpaceCast IG (LG.mul (LG.unit (LG.tgt g)) g) g
            (LG.mulTangent p₁ ⟨(c₁.1, 0), _⟩) +
          tangentSpaceCast IG (LG.mul (LG.unit (LG.tgt g)) g) g
            (LG.mulTangent p₁ ⟨(c₂.1, 0), _⟩)
      rw [hadd, map_add, map_add]
    map_smul' := fun r c ↦ by
      ext
      have hsmul : (⟨((r • c).1, 0), LG.ker_src_zero_mem_composableTangent p₁ (r • c)⟩ :
          LG.composableTangentSubmodule p₁) =
          r • ⟨(c.1, 0), LG.ker_src_zero_mem_composableTangent p₁ c⟩ := by
        ext <;> simp
      change tangentSpaceCast IG (LG.mul (LG.unit (LG.tgt g)) g) g
          (LG.mulTangent p₁ ⟨((r • c).1, 0), _⟩) =
        r • tangentSpaceCast IG (LG.mul (LG.unit (LG.tgt g)) g) g
          (LG.mulTangent p₁ ⟨(c.1, 0), _⟩)
      rw [hsmul, map_smul, map_smul]
    invFun := fun v ↦
      ⟨tangentSpaceCast IG (LG.mul g (LG.inv g)) (LG.unit (LG.tgt g))
        (LG.mulTangent p₂ ⟨(v.1, 0), LG.ker_src_zero_mem_composableTangent p₂ v⟩),
        LinearMap.mem_ker.mpr <| LG.mfderiv_src_tangentSpaceCast_eq_zero (LG.mul_inv_right g) <| by
          simpa using LG.mfderiv_src_mulTangent p₂
            ⟨(v.1, 0), LG.ker_src_zero_mem_composableTangent p₂ v⟩⟩
    left_inv := fun c ↦ Subtype.ext <| by
      have key := LG.mulTangent_right_cancel_aux (LG.src_unit (LG.tgt g)) c
      dsimp only at key ⊢
      have hp₁ : LG.mul (LG.unit (LG.tgt g)) g = g := LG.mul_unit_left g
      have hsub : ∀ {x : G} (hx : x = g) (hxk : LG.src x = LG.tgt (LG.inv g))
          (w : TangentSpace IG x)
          (hm₁ : (tangentSpaceCast IG x g w, (0 : TangentSpace IG (LG.inv g))) ∈
            LG.composableTangentSubmodule p₂)
          (hm₂ : (w, (0 : TangentSpace IG (LG.inv g))) ∈
            LG.composableTangentSubmodule ⟨(x, LG.inv g), hxk⟩),
          tangentSpaceCast IG (LG.mul g (LG.inv g)) (LG.unit (LG.tgt g))
            (LG.mulTangent p₂ ⟨(tangentSpaceCast IG x g w, 0), hm₁⟩) =
          tangentSpaceCast IG (LG.mul x (LG.inv g)) (LG.unit (LG.tgt g))
            (LG.mulTangent ⟨(x, LG.inv g), hxk⟩ ⟨(w, 0), hm₂⟩) := by
        intro x hx _ _ _ _; subst x; rfl
      exact (hsub hp₁ (by simp) _ _ _).trans key
    right_inv := fun v ↦ Subtype.ext <| by
      have hhk : LG.src g = LG.tgt (LG.inv g) := (LG.tgt_inv g).symm
      have key := LG.mulTangent_right_cancel_aux hhk v
      dsimp only at key ⊢
      have hp₂ : LG.mul g (LG.inv g) = LG.unit (LG.tgt g) := LG.mul_inv_right g
      have hinv : LG.inv (LG.inv g) = g := LG.inv_inv g
      have hsub : ∀ {u k' : G} (hu : u = LG.unit (LG.tgt g)) (hk' : k' = g)
          (huk : LG.src u = LG.tgt k') (w : TangentSpace IG u)
          (hm₁ : (tangentSpaceCast IG u (LG.unit (LG.tgt g)) w, (0 : TangentSpace IG g)) ∈
            LG.composableTangentSubmodule p₁)
          (hm₂ : (w, (0 : TangentSpace IG k')) ∈ LG.composableTangentSubmodule ⟨(u, k'), huk⟩),
          tangentSpaceCast IG (LG.mul (LG.unit (LG.tgt g)) g) g
            (LG.mulTangent p₁ ⟨(tangentSpaceCast IG u (LG.unit (LG.tgt g)) w, 0), hm₁⟩) =
          tangentSpaceCast IG (LG.mul u k') g
            (LG.mulTangent ⟨(u, k'), huk⟩ ⟨(w, 0), hm₂⟩) := by
        intro u k' hu hk' _ _ _ _; subst u; subst k'; rfl
      exact (hsub hp₂ hinv (by simp) _ _ _).trans key }

@[simp] theorem rightTransEquiv_coe (g : G)
    (c : (mfderiv IG IM LG.src (LG.unit (LG.tgt g))).ker) :
    (LG.rightTransEquiv g c).1 =
      tangentSpaceCast IG (LG.mul (LG.unit (LG.tgt g)) g) g
        (LG.mulTangent ⟨(LG.unit (LG.tgt g), g), LG.src_unit (LG.tgt g)⟩
          ⟨(c.1, 0), LG.ker_src_zero_mem_composableTangent
            ⟨(LG.unit (LG.tgt g), g), LG.src_unit (LG.tgt g)⟩ c⟩) := by
  rfl

@[simp] theorem rightTransEquiv_symm_coe (g : G) (v : (mfderiv IG IM LG.src g).ker) :
    ((LG.rightTransEquiv g).symm v).1 =
      tangentSpaceCast IG (LG.mul g (LG.inv g)) (LG.unit (LG.tgt g))
        (LG.mulTangent ⟨(g, LG.inv g), (LG.tgt_inv g).symm⟩
          ⟨(v.1, 0), LG.ker_src_zero_mem_composableTangent
            ⟨(g, LG.inv g), (LG.tgt_inv g).symm⟩ v⟩) := by
  rfl

end TangentMultiplication

end Basic

/-! ### Orbits and isotropy group API -/

section OrbitsAndIsotropy

variable {EM HM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {EG HG : Type v} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  {M : Type w} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {G : Type z} [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G]
  (LG : LieGroupoid IM IG M G)

/-- The `LG`-orbit of a base point `x : M`. -/
@[expose] def orbit (x : M) : Set M := {y : M | ∃ g : G, LG.src g = x ∧ LG.tgt g = y}

@[simp] theorem mem_orbit_iff {x y : M} :
    y ∈ LG.orbit x ↔ ∃ g : G, LG.src g = x ∧ LG.tgt g = y := Iff.rfl

theorem mem_orbit_self (x : M) : x ∈ LG.orbit x :=
  ⟨LG.unit x, LG.src_unit x, LG.tgt_unit x⟩

theorem mem_orbit_symm {x y : M} (h : y ∈ LG.orbit x) : x ∈ LG.orbit y := by
  obtain ⟨g, hs, ht⟩ := h
  exact ⟨LG.inv g, (LG.src_inv g).trans ht, (LG.tgt_inv g).trans hs⟩

theorem mem_orbit_trans {x y z : M} (hxy : y ∈ LG.orbit x) (hyz : z ∈ LG.orbit y) :
    z ∈ LG.orbit x := by
  obtain ⟨g, hgs, hgt⟩ := hxy
  obtain ⟨h, hhs, hht⟩ := hyz
  have hhg : LG.src h = LG.tgt g := hhs.trans hgt.symm
  exact ⟨LG.mul h g, by simp [hhg, hgs], by simp [hhg, hht]⟩

/-- The orbit equivalence relation on `M` induced by `LG`. -/
@[expose] def orbitSetoid : Setoid M where
  r x y := y ∈ LG.orbit x
  iseqv := ⟨LG.mem_orbit_self, LG.mem_orbit_symm, LG.mem_orbit_trans⟩

@[simp] theorem orbitSetoid_r {x y : M} : LG.orbitSetoid.r x y ↔ y ∈ LG.orbit x := Iff.rfl

/-- The orbit space `M / LG` as the quotient by `LG.orbitSetoid`. -/
@[expose] def OrbitSpace : Type _ := Quotient LG.orbitSetoid

@[simp] theorem isotropyGroup_one_coe (p : M) :
    (1 : LG.isotropyGroup p).1 = LG.unit p := rfl

@[simp] theorem isotropyGroup_inv_coe {p : M} (g : LG.isotropyGroup p) :
    (g⁻¹ : LG.isotropyGroup p).1 = LG.inv g.1 := rfl

@[simp] theorem isotropyGroup_mul_coe {p : M} (g h : LG.isotropyGroup p) :
    (g * h : LG.isotropyGroup p).1 = LG.mul g.1 h.1 := rfl

end OrbitsAndIsotropy

/-! ### Canonical Lie groupoid constructors and positive-dimensional witnesses -/

section Constructors

variable {EM HM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {EG HG : Type v} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]

@[simp] theorem pair_src (IM : ModelWithCorners ℝ EM HM)
    (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] (p : M × M) :
    (pair IM M).src p = p.1 := rfl

@[simp] theorem pair_tgt (IM : ModelWithCorners ℝ EM HM)
    (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] (p : M × M) :
    (pair IM M).tgt p = p.2 := rfl

@[simp] theorem pair_unit (IM : ModelWithCorners ℝ EM HM)
    (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] (x : M) :
    (pair IM M).unit x = (x, x) := rfl

@[simp] theorem pair_inv (IM : ModelWithCorners ℝ EM HM)
    (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] (p : M × M) :
    (pair IM M).inv p = (p.2, p.1) := rfl

@[simp] theorem pair_mul (IM : ModelWithCorners ℝ EM HM)
    (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    (p q : M × M) : (pair IM M).mul p q = (q.1, p.2) := rfl

/-- Every orbit of the pair Lie groupoid `M × M ⇉ M` equals `Set.univ`. -/
@[simp] theorem pair_orbit (IM : ModelWithCorners ℝ EM HM)
    (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] (x : M) :
    (pair IM M).orbit x = Set.univ := by
  ext y
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(x, y), rfl, rfl⟩⟩

/-- Concrete two-dimensional pair Lie groupoid `ℝ × ℝ ⇉ ℝ`. -/
@[expose] def realPairGroupoid :
    LieGroupoid 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ℝ (ℝ × ℝ) :=
  pair 𝓘(ℝ, ℝ) ℝ

/-- Every orbit of the discrete Lie groupoid `M ⇉ M` at `x` is `{x}`. -/
@[simp] theorem discrete_orbit (IM : ModelWithCorners ℝ EM HM)
    (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] (x : M) :
    (discrete IM M).orbit x = {x} := by
  ext y
  refine ⟨fun ⟨g, hs, ht⟩ ↦ ?_, fun hy ↦ ⟨x, by simp, by simp [hy.symm]⟩⟩
  simp only [discrete_src, discrete_tgt] at hs ht
  exact ht.symm.trans hs

/-- The isotropy group of `LieGroupoid.ofLieGroup IG 𝔊` at `0 : Fin 0 → ℝ` is canonically
isomorphic to `𝔊`. -/
@[expose] def ofLieGroupIsotropyEquiv (IG : ModelWithCorners ℝ EG HG)
    (𝔊 : Type z) [TopologicalSpace 𝔊] [ChartedSpace HG 𝔊] [Group 𝔊] [LieGroup IG ∞ 𝔊] :
    (ofLieGroup IG 𝔊).isotropyGroup (0 : Fin 0 → ℝ) ≃* 𝔊 where
  toFun g := g.1
  invFun g := ⟨g, rfl, rfl⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem ofLieGroupIsotropyEquiv_apply (IG : ModelWithCorners ℝ EG HG)
    (𝔊 : Type z) [TopologicalSpace 𝔊] [ChartedSpace HG 𝔊] [Group 𝔊] [LieGroup IG ∞ 𝔊]
    (g : (ofLieGroup IG 𝔊).isotropyGroup (0 : Fin 0 → ℝ)) :
    ofLieGroupIsotropyEquiv IG 𝔊 g = g.1 := rfl

@[simp] theorem ofLieGroupIsotropyEquiv_symm_apply (IG : ModelWithCorners ℝ EG HG)
    (𝔊 : Type z) [TopologicalSpace 𝔊] [ChartedSpace HG 𝔊] [Group 𝔊] [LieGroup IG ∞ 𝔊]
    (g : 𝔊) :
    (ofLieGroupIsotropyEquiv IG 𝔊).symm g = ⟨g, rfl, rfl⟩ := rfl

/-- The delooping Lie groupoid `G ⇉ (Fin 0 → ℝ)` associated with a `C^∞` additive Lie group
`(G, IG)`. -/
@[expose] def ofLieAddGroup (IG : ModelWithCorners ℝ EG HG)
    (G : Type z) [TopologicalSpace G] [ChartedSpace HG G] [AddGroup G] [LieAddGroup IG ∞ G] :
    LieGroupoid 𝓘(ℝ, Fin 0 → ℝ) IG (Fin 0 → ℝ) G where
  src _ := 0
  tgt _ := 0
  unit _ := 0
  inv g := -g
  mul g h := g + h
  src_unit _ := Subsingleton.elim _ _
  tgt_unit _ := Subsingleton.elim _ _
  src_mul _ := rfl
  tgt_mul _ := rfl
  mul_unit_right g := add_zero g
  mul_unit_left g := zero_add g
  mul_assoc _ _ := add_assoc _ _ _
  src_inv _ := rfl
  tgt_inv _ := rfl
  mul_inv_right g := add_neg_cancel g
  mul_inv_left g := neg_add_cancel g
  contMDiff_src := contMDiff_const
  contMDiff_tgt := contMDiff_const
  contMDiff_unit := contMDiff_const
  contMDiff_inv := LieAddGroup.contMDiff_neg
  contMDiffOn_mul := (contMDiff_add (I := IG) (G := G) (n := ∞)).contMDiffOn
  isSubmersion_src := Manifold.isSubmersion_const_zero
  isSubmersion_tgt := Manifold.isSubmersion_const_zero

/-- The isotropy group of `LieGroupoid.ofLieAddGroup IG G` at `0 : Fin 0 → ℝ` is canonically
isomorphic to `Multiplicative G`. -/
@[expose] def ofLieAddGroupIsotropyEquiv (IG : ModelWithCorners ℝ EG HG)
    (G : Type z) [TopologicalSpace G] [ChartedSpace HG G] [AddGroup G] [LieAddGroup IG ∞ G] :
    (ofLieAddGroup IG G).isotropyGroup (0 : Fin 0 → ℝ) ≃* Multiplicative G where
  toFun g := Multiplicative.ofAdd g.1
  invFun g := ⟨Multiplicative.toAdd g, rfl, rfl⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem ofLieAddGroupIsotropyEquiv_apply (IG : ModelWithCorners ℝ EG HG)
    (G : Type z) [TopologicalSpace G] [ChartedSpace HG G] [AddGroup G] [LieAddGroup IG ∞ G]
    (g : (ofLieAddGroup IG G).isotropyGroup (0 : Fin 0 → ℝ)) :
    ofLieAddGroupIsotropyEquiv IG G g = Multiplicative.ofAdd g.1 := rfl

@[simp] theorem ofLieAddGroupIsotropyEquiv_symm_apply (IG : ModelWithCorners ℝ EG HG)
    (G : Type z) [TopologicalSpace G] [ChartedSpace HG G] [AddGroup G] [LieAddGroup IG ∞ G]
    (g : Multiplicative G) :
    (ofLieAddGroupIsotropyEquiv IG G).symm g = ⟨Multiplicative.toAdd g, rfl, rfl⟩ := rfl

/-- Concrete positive-dimensional Lie groupoid `ℝ ⇉ (Fin 0 → ℝ)` delooping the additive Lie
group `ℝ`. -/
@[expose] def realAddGroupoid :
    LieGroupoid 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, ℝ) (Fin 0 → ℝ) ℝ :=
  ofLieAddGroup 𝓘(ℝ, ℝ) ℝ

/-- Non-vacuity witness: the isotropy group of `realAddGroupoid` at `0 : Fin 0 → ℝ` is
nontrivial. -/
theorem nontrivial_isotropy_realAddGroupoid :
    Nontrivial (realAddGroupoid.isotropyGroup (0 : Fin 0 → ℝ)) :=
  ⟨⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩

/-- The action Lie groupoid `G × M ⇉ M` associated with a smooth action of a Lie group `G` on `M`,
with `src (g, x) = x`, `tgt (g, x) = g • x`, and `mul (h, g • x) (g, x) = (h * g, x)`. -/
@[expose] def action [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EM]
    (IG : ModelWithCorners ℝ EG HG) [IG.Boundaryless]
    (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
    (G : Type z) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    [MulAction G M] [ContMDiffSMul IG IM ∞ G M] :
    LieGroupoid IM (IG.prod IM) M (G × M) where
  src := Prod.snd
  tgt p := p.1 • p.2
  unit x := (1, x)
  inv p := (p.1⁻¹, p.1 • p.2)
  mul p q := (p.1 * q.1, q.2)
  src_unit _ := rfl
  tgt_unit x := one_smul G x
  src_mul _ := rfl
  tgt_mul {p q} hpq := by dsimp; rw [mul_smul, ← hpq]
  mul_unit_right p := Prod.ext (mul_one p.1) rfl
  mul_unit_left p := Prod.ext (one_mul p.1) rfl
  mul_assoc _ _ := Prod.ext (_root_.mul_assoc _ _ _) rfl
  src_inv _ := rfl
  tgt_inv p := inv_smul_smul p.1 p.2
  mul_inv_right p := Prod.ext (mul_inv_cancel p.1) rfl
  mul_inv_left p := Prod.ext (inv_mul_cancel p.1) rfl
  contMDiff_src := contMDiff_snd
  contMDiff_tgt := contMDiff_smul
  contMDiff_unit := contMDiff_const.prodMk contMDiff_id
  contMDiff_inv := (LieGroup.contMDiff_inv.comp contMDiff_fst).prodMk contMDiff_smul
  contMDiffOn_mul :=
    (((contMDiff_fst.comp contMDiff_fst).mul (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)).contMDiffOn
  isSubmersion_src := Manifold.isSubmersion_snd
  isSubmersion_tgt :=
    (ContMDiff.isSubmersionOfComplement_of_surjective_mfderiv contMDiff_smul
      (WithTop.coe_le_coe.mpr le_top) fun p v ↦ by
        let σ : M → G × M := fun y ↦ (p.1, p.1⁻¹ • y)
        have hσ : ContMDiff IM (IG.prod IM) ∞ σ :=
          contMDiff_const.prodMk ((contMDiff_const (I' := IG)).smul contMDiff_id)
        have hcomp : (fun q : G × M ↦ q.1 • q.2) ∘ σ = id :=
          funext fun y ↦ smul_inv_smul p.1 y
        have hpt : σ (p.1 • p.2) = p := Prod.ext rfl (inv_smul_smul p.1 p.2)
        have hd := mfderiv_comp_apply (p.1 • p.2)
          ((contMDiff_smul (n := ∞)).mdifferentiableAt (by simp))
          (hσ.mdifferentiableAt (by simp)) v
        rw [hcomp, mfderiv_id, ContinuousLinearMap.id_apply, hpt] at hd
        exact ⟨mfderiv IM (IG.prod IM) σ (p.1 • p.2) v, hd.symm⟩).isSubmersion

/-- The orbits of the action Lie groupoid `G × M ⇉ M` coincide with `MulAction.orbit G x`. -/
@[simp] theorem action_orbit_eq [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EM]
    (IG : ModelWithCorners ℝ EG HG) [IG.Boundaryless]
    (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
    (G : Type z) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    [MulAction G M] [ContMDiffSMul IG IM ∞ G M] (x : M) :
    (action IG IM G M).orbit x = MulAction.orbit G x := by
  ext y
  simp only [MulAction.mem_orbit_iff]
  exact ⟨fun ⟨p, hx, hy⟩ ↦ ⟨p.1, hx.symm ▸ hy⟩, fun ⟨g, hg⟩ ↦ ⟨(g, x), rfl, hg⟩⟩

end Constructors

/-! ### Induced functors of smooth Lie groupoid morphisms -/

namespace Morphism

universe u₁ v₁ w₁ z₁ u₂ v₂ w₂ z₂

/-- Underlying functor `M₁ ⥤ M₂` induced by a smooth Lie groupoid morphism on the induced
`CategoryTheory.Groupoid` structures `G₁.toCategoryGroupoid` and `G₂.toCategoryGroupoid`. -/
@[expose] def toFunctor
    {EM₁ HM₁ : Type u₁} [NormedAddCommGroup EM₁] [NormedSpace ℝ EM₁] [TopologicalSpace HM₁]
    {IM₁ : ModelWithCorners ℝ EM₁ HM₁}
    {EG₁ HG₁ : Type v₁} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [TopologicalSpace HG₁]
    {IG₁ : ModelWithCorners ℝ EG₁ HG₁}
    {M₁ : Type w₁} [TopologicalSpace M₁] [ChartedSpace HM₁ M₁] [IsManifold IM₁ ∞ M₁]
    {G₀₁ : Type z₁} [TopologicalSpace G₀₁] [ChartedSpace HG₁ G₀₁] [IsManifold IG₁ ∞ G₀₁]
    {EM₂ HM₂ : Type u₂} [NormedAddCommGroup EM₂] [NormedSpace ℝ EM₂] [TopologicalSpace HM₂]
    {IM₂ : ModelWithCorners ℝ EM₂ HM₂}
    {EG₂ HG₂ : Type v₂} [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [TopologicalSpace HG₂]
    {IG₂ : ModelWithCorners ℝ EG₂ HG₂}
    {M₂ : Type w₂} [TopologicalSpace M₂] [ChartedSpace HM₂ M₂] [IsManifold IM₂ ∞ M₂]
    {G₀₂ : Type z₂} [TopologicalSpace G₀₂] [ChartedSpace HG₂ G₀₂] [IsManifold IG₂ ∞ G₀₂]
    {G₁ : LieGroupoid IM₁ IG₁ M₁ G₀₁} {G₂ : LieGroupoid IM₂ IG₂ M₂ G₀₂}
    (Φ : G₁.Morphism G₂) :
    let _ := G₁.toCategoryGroupoid
    let _ := G₂.toCategoryGroupoid
    M₁ ⥤ M₂ :=
  let _ := G₁.toCategoryGroupoid
  let _ := G₂.toCategoryGroupoid
  { obj := Φ.mapObj
    map := fun f ↦ ⟨Φ.mapHom f.1, by rw [Φ.map_src, f.2.1], by rw [Φ.map_tgt, f.2.2]⟩
    map_id := fun x ↦ Subtype.ext (Φ.map_unit x)
    map_comp := fun f g ↦ Subtype.ext (Φ.map_mul (g.2.1.trans f.2.2.symm)) }

end Morphism

end LieGroupoid

end
