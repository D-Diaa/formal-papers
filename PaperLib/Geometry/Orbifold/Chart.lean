/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Real

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Effective Smooth Orbifold Charts and Orbifold Chart Embeddings

Reusable geometric infrastructure for Satake-style effective smooth orbifold charts and
real-analytic (`C^⊤`) equivariant orbifold chart embeddings on topological spaces:

- `PaperLib.Geometry.OrbifoldChart`: an effective smooth orbifold chart `(X_U, G_U, Γ_U)` of
  dimension `n` on a topological space `X`, consisting of an open subset `X_U ⊆ ℝⁿ`, a finite
  group `G_U` acting faithfully and real-analytically (`C^⊤`) on `X_U`, an open subset `U ⊆ X`,
  and a homeomorphism `X_U / G_U ≃ₜ U` inducing the chart projection `Γ_U : X_U → X`.
- `PaperLib.Geometry.OrbifoldChartEmbedding`: a real-analytic (`C^⊤`) strongly equivariant
  topological embedding and immersion `f : X_U ↪ X_{U'}` between orbifold charts on `X` compatible
  with the chart projections (`Γ_{U'} ∘ f = Γ_U`), having injective differential (`mfderiv`) at
  every point and equivariant with respect to an injective isotropy homomorphism `G_U →* G_{U'}`
  inducing isomorphisms on point stabilizers. Every deck transformation `g • ·` yields a
  self-embedding `OrbifoldChartEmbedding C C`, and when `dim₁ = dim₂`, every embedding is
  automatically a local diffeomorphism and an open embedding.
- Canonical Euclidean manifold charts (`OrbifoldChart.ofOpenEuclidean`) and open-subset chart
  embeddings (`OrbifoldChartEmbedding.ofOpenSubset`). Concrete half-line, unit-interval, and cubic
  counterexample witnesses reside in `PaperLib.Geometry.Orbifold.Examples`.

## Main declarations

- `PaperLib.Geometry.OrbifoldChart`: orbifold chart structure, `chartOpens`, `targetOpens`,
  `continuous_smul`, `continuousConstSMul`, `quotientMap`, `inducedMap`, `proj`, `proj_smul`,
  `range_proj`, `isOpenMap_proj`, `isQuotientMap_proj_codRestrict`.
- `PaperLib.Geometry.OrbifoldChartEmbedding`: strongly equivariant orbifold chart embedding
  structure, `toContinuousMap`, `proj_comp`, `injective`, `toHomeomorphRange`,
  `toHomeomorphRange_apply`, `apply_toHomeomorphRange_symm`, `id`, `comp`, `smul`, `smul_one`,
  `smul_mul`, `equivariant_mem_range`, `stabilizerMulEquiv`, `stabilizerMulEquiv_apply`,
  `stabilizerMulEquiv_symm_apply`, `isLocalDiffeomorph`, `isOpenEmbedding`, `isOpen_range`.
- `PaperLib.Geometry.OrbifoldChart.ofOpenEuclidean`,
  `PaperLib.Geometry.OrbifoldChartEmbedding.ofOpenSubset`: Euclidean open-set manifold charts and
  subset embeddings.

## References

- I. Satake, *On a generalization of the notion of manifold*, Proc. Nat. Acad. Sci. U.S.A. **42**
  (1956), 359–363.
- I. Moerdijk and D. A. Pronk, *Simplicial cohomology of orbifolds*, Indag. Math. (N.S.) **10**
  (1999), 269–293.
- A. Adem, J. Leida, and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics **171**, Cambridge University Press, 2007, Chapter 1.
-/

public section

open Filter Function Set Topology TopologicalSpace
open scoped Manifold

namespace PaperLib.Geometry

/-! ### 1. Effective Smooth Orbifold Charts -/

section ChartDef

universe u v

/-- An effective smooth orbifold chart `(X_U, G_U, Γ_U)` of dimension `dim` on a topological space
`X`: an open subset `chartSet ⊆ ℝ^dim`, a finite group `IsotropyGroup` acting faithfully and
real-analytically (`C^⊤`) on `chartSet`, an open subset `targetSet ⊆ X`, and a homeomorphism from
the orbit space `chartSet / IsotropyGroup` onto `targetSet`. -/
structure OrbifoldChart (X : Type u) [TopologicalSpace X] (dim : ℕ) where
  /-- The Euclidean open domain `X_U ⊆ ℝ^dim`. -/
  chartSet : Set (EuclideanSpace ℝ (Fin dim))
  /-- Openness of `chartSet` in `ℝ^dim`. -/
  isOpen_chartSet : IsOpen chartSet
  /-- The local isotropy / uniformizing group `G_U`. -/
  IsotropyGroup : Type v
  /-- Group structure on `IsotropyGroup`. -/
  [groupInst : Group IsotropyGroup]
  /-- Finiteness of `IsotropyGroup`. -/
  [finiteGroup : Finite IsotropyGroup]
  /-- Left action of `IsotropyGroup` on `chartSet`. -/
  [mulAction : MulAction IsotropyGroup chartSet]
  /-- Effectiveness (faithfulness) of the `IsotropyGroup`-action on `chartSet`. -/
  [faithfulSMul : FaithfulSMul IsotropyGroup chartSet]
  /-- Real-analyticity (`C^⊤`) of each group element's action on the open Euclidean chart domain.
  -/
  contMDiff_smul : ∀ g : IsotropyGroup,
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ⊤
      (fun x : (⟨chartSet, isOpen_chartSet⟩ : Opens (EuclideanSpace ℝ (Fin dim))) ↦
        (⟨(g • (⟨x.1, x.2⟩ : chartSet)).1, (g • (⟨x.1, x.2⟩ : chartSet)).2⟩ :
          (⟨chartSet, isOpen_chartSet⟩ : Opens (EuclideanSpace ℝ (Fin dim)))))
  /-- The target open neighborhood `U ⊆ X`. -/
  targetSet : Set X
  /-- Openness of `targetSet` in `X`. -/
  isOpen_targetSet : IsOpen targetSet
  /-- The induced homeomorphism `X_U / G_U ≃ₜ U`. -/
  quotientHomeomorph :
    Quotient (@MulAction.orbitRel IsotropyGroup chartSet groupInst mulAction) ≃ₜ targetSet

attribute [instance] OrbifoldChart.groupInst OrbifoldChart.finiteGroup
  OrbifoldChart.mulAction OrbifoldChart.faithfulSMul

namespace OrbifoldChart

variable {X : Type u} [TopologicalSpace X] {dim : ℕ} (C : OrbifoldChart.{u, v} X dim)

/-- The domain `chartSet` bundled as an open set in `EuclideanSpace ℝ (Fin dim)`. -/
@[expose] def chartOpens : Opens (EuclideanSpace ℝ (Fin dim)) :=
  ⟨C.chartSet, C.isOpen_chartSet⟩

/-- The target `targetSet` bundled as an open set in `X`. -/
@[expose] def targetOpens : Opens X :=
  ⟨C.targetSet, C.isOpen_targetSet⟩

/-- Left translation by any `g : C.IsotropyGroup` on `C.chartSet` is continuous. -/
theorem continuous_smul (g : C.IsotropyGroup) :
    Continuous (fun x : C.chartSet ↦ g • x) :=
  (C.contMDiff_smul g).continuous

/-- Continuity of each isotropy element's action on `C.chartSet`, derived from `contMDiff_smul`.
-/
instance continuousConstSMul : ContinuousConstSMul C.IsotropyGroup C.chartSet :=
  ⟨C.continuous_smul⟩

/-- The canonical orbit quotient map `p : X_U → X_U / G_U`. -/
@[expose] def quotientMap :
    C(C.chartSet, Quotient (MulAction.orbitRel C.IsotropyGroup C.chartSet)) where
  toFun := Quotient.mk''
  continuous_toFun := continuous_quotient_mk'

/-- Evaluating `C.quotientMap` at `x` yields the orbit class `⟦x⟧`. -/
@[simp, grind =]
theorem quotientMap_apply (x : C.chartSet) :
    C.quotientMap x = Quotient.mk'' x :=
  rfl

/-- The induced continuous map `overline(Γ_U) : X_U / G_U → X` embedding the orbit space onto
`C.targetSet`. -/
@[expose] def inducedMap :
    C(Quotient (MulAction.orbitRel C.IsotropyGroup C.chartSet), X) where
  toFun q := (C.quotientHomeomorph q).1
  continuous_toFun := continuous_subtype_val.comp C.quotientHomeomorph.continuous

/-- Evaluating `C.inducedMap` at `q` yields `(C.quotientHomeomorph q).1`. -/
@[simp, grind =]
theorem inducedMap_apply (q : Quotient (MulAction.orbitRel C.IsotropyGroup C.chartSet)) :
    C.inducedMap q = (C.quotientHomeomorph q).1 :=
  rfl

/-- The chart projection map `Γ_U = overline(Γ_U) ∘ p : X_U → X`. -/
@[expose] def proj : C(C.chartSet, X) :=
  C.inducedMap.comp C.quotientMap

/-- Explicit definition of `C.proj`. -/
theorem proj_def : C.proj = C.inducedMap.comp C.quotientMap :=
  rfl

/-- Evaluating `C.proj` at `x` yields `(C.quotientHomeomorph ⟦x⟧).1`. -/
@[simp, grind =]
theorem proj_apply (x : C.chartSet) :
    C.proj x = (C.quotientHomeomorph (Quotient.mk'' x)).1 :=
  rfl

/-- `C.proj` is invariant under the action of `C.IsotropyGroup`. -/
theorem proj_smul (g : C.IsotropyGroup) (x : C.chartSet) :
    C.proj (g • x) = C.proj x := by
  simp only [proj_apply]
  congr 2
  exact @Quotient.sound' _ (MulAction.orbitRel C.IsotropyGroup C.chartSet) (g • x) x ⟨g, rfl⟩

/-- Every value of `C.proj` lies in `C.targetSet`. -/
theorem proj_mem_targetSet (x : C.chartSet) : C.proj x ∈ C.targetSet :=
  (C.quotientHomeomorph (Quotient.mk'' x)).2

/-- The image of `C.proj` is `C.targetSet`. -/
@[simp]
theorem range_proj : Set.range C.proj = C.targetSet := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact C.proj_mem_targetSet x
  · intro hy
    obtain ⟨x, hx⟩ := Quotient.exists_rep (C.quotientHomeomorph.symm ⟨y, hy⟩)
    refine ⟨x, ?_⟩
    simp [proj_apply, hx]

/-- The orbit quotient map `C.quotientMap` is an open map because `C.IsotropyGroup` acts by
homeomorphisms. -/
theorem isOpenMap_quotientMap : IsOpenMap C.quotientMap := by
  intro U hU
  rw [isOpen_coinduced, isOpen_iff_mem_nhds]
  intro x hx
  rcases hx with ⟨y, hyU, hyx⟩
  obtain ⟨g, hy⟩ := Quotient.exact' hyx
  have hgx : g • x = y := hy
  have hopen : IsOpen ((fun (z : C.chartSet) ↦ g⁻¹ • z) '' U) :=
    (Homeomorph.smul g⁻¹).isOpenMap U hU
  have hxmem : x ∈ (fun (z : C.chartSet) ↦ g⁻¹ • z) '' U :=
    ⟨y, hyU, by dsimp only; rw [← hgx, inv_smul_smul]⟩
  refine Filter.mem_of_superset (hopen.mem_nhds hxmem) ?_
  rintro _ ⟨z, hzU, rfl⟩
  exact ⟨z, hzU, (@Quotient.sound' _ (MulAction.orbitRel C.IsotropyGroup C.chartSet) (g⁻¹ • z) z
    ⟨g⁻¹, rfl⟩).symm⟩

/-- The chart projection `C.proj : C.chartSet → X` is an open map. -/
theorem isOpenMap_proj : IsOpenMap C.proj :=
  (C.isOpen_targetSet.isOpenEmbedding_subtypeVal.isOpenMap).comp
    (C.quotientHomeomorph.isOpenMap.comp C.isOpenMap_quotientMap)

/-- The corestriction of `C.proj` to `C.targetSet` is a topological quotient map. -/
theorem isQuotientMap_proj_codRestrict :
    IsQuotientMap (fun (x : C.chartSet) ↦ (⟨C.proj x, C.proj_mem_targetSet x⟩ : C.targetSet)) := by
  have hcomp :
      (fun (x : C.chartSet) ↦ (⟨C.proj x, C.proj_mem_targetSet x⟩ : C.targetSet)) =
        C.quotientHomeomorph ∘ C.quotientMap := by
    ext x
    rfl
  rw [hcomp]
  exact C.quotientHomeomorph.isQuotientMap.comp isQuotientMap_quotient_mk'

end OrbifoldChart

end ChartDef

/-! ### 2. Orbifold Chart Embeddings, Deck Transformations, and Stabilizers -/

section ChartEmbeddingDef

universe u v₁ v₂ v₃

variable {X : Type u} [TopologicalSpace X] {dim₁ dim₂ dim₃ : ℕ}

/-- An embedding `f : X_U → X_{U'}` from orbifold chart `C₁` into orbifold chart `C₂` on `X`: a
real-analytic (`C^⊤`) strongly equivariant topological embedding and immersion satisfying
`Γ_{U'} ∘ f = Γ_U` and inducing isomorphisms on point stabilizers. -/
structure OrbifoldChartEmbedding (C₁ : OrbifoldChart.{u, v₁} X dim₁)
    (C₂ : OrbifoldChart.{u, v₂} X dim₂) where
  /-- Underlying map `X_U → X_{U'}`. -/
  toFun : C₁.chartSet → C₂.chartSet
  /-- Real-analyticity (`C^⊤`) between the open Euclidean chart domains. -/
  contMDiff :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₂)) ⊤
      (fun (x : C₁.chartOpens) ↦ (⟨(toFun x).1, (toFun x).2⟩ : C₂.chartOpens))
  /-- Nondegenerate differential (smooth immersion): `mfderiv` is injective at every point of
  `C₁.chartOpens`. -/
  mfderiv_injective : ∀ x : C₁.chartOpens,
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁))
      𝓘(ℝ, EuclideanSpace ℝ (Fin dim₂))
      (fun (y : C₁.chartOpens) ↦ (⟨(toFun y).1, (toFun y).2⟩ : C₂.chartOpens)) x)
  /-- Topological embedding condition (`IsInducing` and `Injective`). -/
  isEmbedding : IsEmbedding toFun
  /-- Compatibility with the chart projections: `Γ_{U'}(f(x)) = Γ_U(x)`. -/
  proj_apply : ∀ x : C₁.chartSet, C₂.proj (toFun x) = C₁.proj x
  /-- Strong group-equivariance: existence of an injective isotropy homomorphism `φ : G₁ →* G₂`
  intertwining the chart actions `f(g • x) = φ(g) • f(x)` and surjecting onto point stabilizers
  of `f(x)` in `G₂`. -/
  equivariant : ∃ φ : C₁.IsotropyGroup →* C₂.IsotropyGroup,
    Function.Injective φ ∧
    (∀ (g : C₁.IsotropyGroup) (x : C₁.chartSet), toFun (g • x) = φ g • toFun x) ∧
    (∀ (h : C₂.IsotropyGroup) (x : C₁.chartSet), h • toFun x = toFun x →
      ∃ g : C₁.IsotropyGroup, φ g = h)

namespace OrbifoldChartEmbedding

variable {C₁ : OrbifoldChart.{u, v₁} X dim₁} {C₂ : OrbifoldChart.{u, v₂} X dim₂}
  {C₃ : OrbifoldChart.{u, v₃} X dim₃}

instance instFunLike :
    FunLike (OrbifoldChartEmbedding C₁ C₂) C₁.chartSet C₂.chartSet where
  coe := OrbifoldChartEmbedding.toFun
  coe_injective | ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, rfl => rfl

/-- Two orbifold chart embeddings are equal when their underlying functions agree pointwise. -/
@[ext]
theorem ext {f g : OrbifoldChartEmbedding C₁ C₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The underlying continuous map of an orbifold chart embedding. -/
@[expose] def toContinuousMap (f : OrbifoldChartEmbedding C₁ C₂) :
    C(C₁.chartSet, C₂.chartSet) where
  toFun := f
  continuous_toFun := f.isEmbedding.continuous

/-- Evaluating `f.toContinuousMap` at `x` yields `f x`. -/
@[simp, grind =]
theorem toContinuousMap_apply (f : OrbifoldChartEmbedding C₁ C₂) (x : C₁.chartSet) :
    f.toContinuousMap x = f x :=
  rfl

/-- Projection compatibility at the level of continuous maps: `Γ_{U'} ∘ f = Γ_U`. -/
@[simp]
theorem proj_comp (f : OrbifoldChartEmbedding C₁ C₂) :
    C₂.proj.comp f.toContinuousMap = C₁.proj :=
  ContinuousMap.ext f.proj_apply

/-- An orbifold chart embedding is injective. -/
theorem injective (f : OrbifoldChartEmbedding C₁ C₂) : Function.Injective f :=
  f.isEmbedding.injective

/-- An orbifold chart embedding restricts to a homeomorphism onto its image `f(X_U)`. -/
noncomputable def toHomeomorphRange (f : OrbifoldChartEmbedding C₁ C₂) :
    C₁.chartSet ≃ₜ Set.range f :=
  f.isEmbedding.toHomeomorph

/-- Evaluating `f.toHomeomorphRange` at `x` yields `f x`. -/
@[simp, grind =]
theorem toHomeomorphRange_apply (f : OrbifoldChartEmbedding C₁ C₂) (x : C₁.chartSet) :
    (f.toHomeomorphRange x : C₂.chartSet) = f x := by
  rfl

/-- Applying `f` to `f.toHomeomorphRange.symm y` recovers `y.1`. -/
@[simp]
theorem apply_toHomeomorphRange_symm (f : OrbifoldChartEmbedding C₁ C₂) (y : Set.range f) :
    f (f.toHomeomorphRange.symm y) = y.1 :=
  (f.toHomeomorphRange_apply (f.toHomeomorphRange.symm y)).symm.trans
    (congrArg Subtype.val (f.toHomeomorphRange.apply_symm_apply y))

/-- The identity orbifold chart embedding on `C₁`. -/
@[expose] def id (C₁ : OrbifoldChart.{u, v₁} X dim₁) : OrbifoldChartEmbedding C₁ C₁ where
  toFun x := x
  contMDiff := contMDiff_id
  mfderiv_injective x := by
    change Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁))
      𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) (_root_.id : C₁.chartOpens → C₁.chartOpens) x)
    rw [mfderiv_id]
    exact fun _ _ h ↦ h
  isEmbedding := IsEmbedding.id
  proj_apply _ := rfl
  equivariant := ⟨MonoidHom.id _, Function.injective_id, fun _ _ ↦ rfl, fun h _ _ ↦ ⟨h, rfl⟩⟩

/-- Evaluating `OrbifoldChartEmbedding.id` at `x` yields `x`. -/
@[simp, grind =]
theorem id_apply (C₁ : OrbifoldChart.{u, v₁} X dim₁) (x : C₁.chartSet) :
    OrbifoldChartEmbedding.id C₁ x = x :=
  rfl

/-- Composition of two orbifold chart embeddings. -/
@[expose] def comp (g : OrbifoldChartEmbedding C₂ C₃) (f : OrbifoldChartEmbedding C₁ C₂) :
    OrbifoldChartEmbedding C₁ C₃ where
  toFun := g ∘ f
  contMDiff := g.contMDiff.comp f.contMDiff
  mfderiv_injective x := by
    let f_op : C₁.chartOpens → C₂.chartOpens := fun y ↦ ⟨(f y).1, (f y).2⟩
    let g_op : C₂.chartOpens → C₃.chartOpens := fun z ↦ ⟨(g z).1, (g z).2⟩
    have hf_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁))
        𝓘(ℝ, EuclideanSpace ℝ (Fin dim₂)) f_op x :=
      (f.contMDiff x).mdifferentiableAt (by simp)
    have hg_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₂))
        𝓘(ℝ, EuclideanSpace ℝ (Fin dim₃)) g_op (f_op x) :=
      (g.contMDiff (f_op x)).mdifferentiableAt (by simp)
    change Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₃))
        (g_op ∘ f_op) x)
    rw [mfderiv_comp x hg_diff hf_diff]
    exact (g.mfderiv_injective (f_op x)).comp (f.mfderiv_injective x)
  isEmbedding := g.isEmbedding.comp f.isEmbedding
  proj_apply x := (g.proj_apply (f x)).trans (f.proj_apply x)
  equivariant := by
    obtain ⟨φ₁, hφ₁inj, hφ₁, hφ₁stab⟩ := f.equivariant
    obtain ⟨φ₂, hφ₂inj, hφ₂, hφ₂stab⟩ := g.equivariant
    refine ⟨φ₂.comp φ₁, hφ₂inj.comp hφ₁inj, fun h x ↦ ?_, fun h x hh ↦ ?_⟩
    · change g.toFun (f.toFun (h • x)) = φ₂ (φ₁ h) • g.toFun (f.toFun x)
      rw [hφ₁, hφ₂]
    · obtain ⟨k, rfl⟩ := hφ₂stab h (f x) hh
      have hkf : k • f x = f x := g.injective ((hφ₂ k (f x)).trans hh)
      obtain ⟨a, rfl⟩ := hφ₁stab k x hkf
      exact ⟨a, rfl⟩

/-- Evaluating `(g.comp f)` at `x` yields `g (f x)`. -/
@[simp, grind =]
theorem comp_apply (g : OrbifoldChartEmbedding C₂ C₃) (f : OrbifoldChartEmbedding C₁ C₂)
    (x : C₁.chartSet) : (g.comp f) x = g (f x) :=
  rfl

/-- Left identity law for orbifold chart embedding composition. -/
@[simp]
theorem id_comp (f : OrbifoldChartEmbedding C₁ C₂) :
    (OrbifoldChartEmbedding.id C₂).comp f = f := by
  ext x
  rfl

/-- Right identity law for orbifold chart embedding composition. -/
@[simp]
theorem comp_id (f : OrbifoldChartEmbedding C₁ C₂) :
    f.comp (OrbifoldChartEmbedding.id C₁) = f := by
  ext x
  rfl

/-- Associativity of orbifold chart embedding composition. -/
@[simp]
theorem comp_assoc {dim₄ : ℕ} {C₄ : OrbifoldChart X dim₄}
    (h : OrbifoldChartEmbedding C₃ C₄) (g : OrbifoldChartEmbedding C₂ C₃)
    (f : OrbifoldChartEmbedding C₁ C₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext x
  rfl

/-- Every isotropy group element `g : C.IsotropyGroup` induces a deck-transformation self-embedding
`x ↦ g • x` in `OrbifoldChartEmbedding C C`. -/
@[expose] def smul (C : OrbifoldChart.{u, v₁} X dim₁) (g : C.IsotropyGroup) :
    OrbifoldChartEmbedding C C where
  toFun x := g • x
  contMDiff := C.contMDiff_smul g
  mfderiv_injective x := by
    let Lg : C.chartOpens → C.chartOpens := fun y ↦
      ⟨(g • (⟨y.1, y.2⟩ : C.chartSet)).1, (g • (⟨y.1, y.2⟩ : C.chartSet)).2⟩
    let Lginv : C.chartOpens → C.chartOpens := fun y ↦
      ⟨(g⁻¹ • (⟨y.1, y.2⟩ : C.chartSet)).1, (g⁻¹ • (⟨y.1, y.2⟩ : C.chartSet)).2⟩
    have hcomp : Lginv ∘ Lg = _root_.id := funext fun y ↦ Subtype.ext <| by
      change (g⁻¹ • (g • (⟨y.1, y.2⟩ : C.chartSet))).1 = y.1
      rw [inv_smul_smul]
    have hg_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁))
        𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) Lg x :=
      (C.contMDiff_smul g x).mdifferentiableAt (by simp)
    have hginv_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁))
        𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) Lginv (Lg x) :=
      (C.contMDiff_smul g⁻¹ (Lg x)).mdifferentiableAt (by simp)
    have hid :
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁))
          Lginv (Lg x)).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁))
            Lg x) =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) x) := by
      rw [← mfderiv_comp x hginv_diff hg_diff, hcomp, mfderiv_id]
    intro v w hvw
    have hvw' := congrArg
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁))
        Lginv (Lg x)) hvw
    change ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁))
          Lginv (Lg x)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁))
          Lg x)) v =
      ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁))
          Lginv (Lg x)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁))
          Lg x)) w at hvw'
    rwa [hid] at hvw'
  isEmbedding := (Homeomorph.smul g).isEmbedding
  proj_apply x := C.proj_smul g x
  equivariant := by
    refine ⟨MulAut.conj g, (MulAut.conj g).injective, fun h x ↦ ?_, fun h _ _ ↦ ?_⟩
    · change g • (h • x) = (g * h * g⁻¹) • (g • x)
      rw [mul_smul, mul_smul, inv_smul_smul]
    · refine ⟨g⁻¹ * h * g, ?_⟩
      change g * (g⁻¹ * h * g) * g⁻¹ = h
      group

/-- Evaluating `OrbifoldChartEmbedding.smul C g` at `x` yields `g • x`. -/
@[simp, grind =]
theorem smul_apply (C : OrbifoldChart.{u, v₁} X dim₁) (g : C.IsotropyGroup) (x : C.chartSet) :
    OrbifoldChartEmbedding.smul C g x = g • x :=
  rfl

/-- Acting by `1` gives the identity orbifold chart embedding. -/
@[simp]
theorem smul_one (C : OrbifoldChart.{u, v₁} X dim₁) :
    OrbifoldChartEmbedding.smul C 1 = OrbifoldChartEmbedding.id C := by
  ext x
  simp [one_smul]

/-- Deck-transformation embeddings respect group multiplication. -/
@[simp]
theorem smul_mul (C : OrbifoldChart.{u, v₁} X dim₁) (g₁ g₂ : C.IsotropyGroup) :
    OrbifoldChartEmbedding.smul C (g₁ * g₂) =
      (OrbifoldChartEmbedding.smul C g₁).comp (OrbifoldChartEmbedding.smul C g₂) := by
  ext x
  simp [mul_smul]

/-- If `f` is equivariant along `φ` with stabilizer surjectivity and `h • f x = f y` for some
`x, y : C₁.chartSet`, then `h = φ g` for some `g : C₁.IsotropyGroup` sending `x` to `y`. -/
theorem equivariant_mem_range (f : OrbifoldChartEmbedding C₁ C₂)
    {φ : C₁.IsotropyGroup →* C₂.IsotropyGroup}
    (hφ_act : ∀ (g : C₁.IsotropyGroup) (x : C₁.chartSet), f (g • x) = φ g • f x)
    (hφ_stab : ∀ (h : C₂.IsotropyGroup) (x : C₁.chartSet), h • f x = f x →
      ∃ g : C₁.IsotropyGroup, φ g = h)
    {h : C₂.IsotropyGroup} {x y : C₁.chartSet} (hxy : h • f x = f y) :
    ∃ g : C₁.IsotropyGroup, φ g = h ∧ g • x = y := by
  have hproj : C₁.proj x = C₁.proj y := by
    rw [← f.proj_apply x, ← f.proj_apply y]
    exact (C₂.proj_smul h (f x)).symm.trans (congrArg C₂.proj hxy)
  have hq : Quotient.mk'' x = Quotient.mk'' y :=
    C₁.quotientHomeomorph.injective (Subtype.ext hproj)
  obtain ⟨a', ha'⟩ := Quotient.exact' hq
  let a : C₁.IsotropyGroup := a'⁻¹
  have hax : a • x = y := by
    dsimp only [a]
    rw [← ha', inv_smul_smul]
  have hfix : ((φ a)⁻¹ * h) • f x = f x := by
    rw [mul_smul, hxy, ← hax, hφ_act, inv_smul_smul]
  obtain ⟨b, hb⟩ := hφ_stab ((φ a)⁻¹ * h) x hfix
  refine ⟨a * b, ?_, ?_⟩
  · rw [map_mul, hb, mul_inv_cancel_left]
  · refine f.injective ?_
    rw [hφ_act, map_mul, hb, mul_inv_cancel_left, hxy]

/-- Every equivariance homomorphism `φ` witnessing `f.equivariant` restricts to a group
isomorphism between point stabilizers `MulAction.stabilizer C₁.IsotropyGroup x` and
`MulAction.stabilizer C₂.IsotropyGroup (f x)`. -/
noncomputable def stabilizerMulEquiv (f : OrbifoldChartEmbedding C₁ C₂)
    {φ : C₁.IsotropyGroup →* C₂.IsotropyGroup}
    (hφ_inj : Function.Injective φ)
    (hφ_act : ∀ (g : C₁.IsotropyGroup) (x : C₁.chartSet), f (g • x) = φ g • f x)
    (hφ_stab : ∀ (h : C₂.IsotropyGroup) (x : C₁.chartSet), h • f x = f x →
      ∃ g : C₁.IsotropyGroup, φ g = h)
    (x : C₁.chartSet) :
    MulAction.stabilizer C₁.IsotropyGroup x ≃*
      MulAction.stabilizer C₂.IsotropyGroup (f x) :=
  let res : MulAction.stabilizer C₁.IsotropyGroup x →*
      MulAction.stabilizer C₂.IsotropyGroup (f x) :=
    { toFun g := ⟨φ g.1, by
        change φ g.1 • f x = f x
        rw [← hφ_act, g.2]⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' g₁ g₂ := Subtype.ext (map_mul φ g₁.1 g₂.1) }
  MulEquiv.ofBijective res
    ⟨fun _ _ h ↦ Subtype.ext (hφ_inj (congrArg Subtype.val h)),
     fun h ↦ by
       obtain ⟨g, hg⟩ := hφ_stab h.1 x h.2
       have hgx : g • x = x := f.injective ((hφ_act g x).trans (hg.symm ▸ h.2))
       exact ⟨⟨g, hgx⟩, Subtype.ext hg⟩⟩

/-- Evaluating `f.stabilizerMulEquiv` at `g` applies `φ` to `g.1`. -/
@[simp, grind =]
theorem stabilizerMulEquiv_apply (f : OrbifoldChartEmbedding C₁ C₂)
    {φ : C₁.IsotropyGroup →* C₂.IsotropyGroup}
    (hφ_inj : Function.Injective φ)
    (hφ_act : ∀ (g : C₁.IsotropyGroup) (x : C₁.chartSet), f (g • x) = φ g • f x)
    (hφ_stab : ∀ (h : C₂.IsotropyGroup) (x : C₁.chartSet), h • f x = f x →
      ∃ g : C₁.IsotropyGroup, φ g = h)
    (x : C₁.chartSet) (g : MulAction.stabilizer C₁.IsotropyGroup x) :
    (f.stabilizerMulEquiv hφ_inj hφ_act hφ_stab x g : C₂.IsotropyGroup) = φ g.1 := by
  rfl

/-- Applying `φ` to `(f.stabilizerMulEquiv hφ_inj hφ_act hφ_stab x).symm h` recovers `h.1`. -/
@[simp, grind =]
theorem stabilizerMulEquiv_symm_apply (f : OrbifoldChartEmbedding C₁ C₂)
    {φ : C₁.IsotropyGroup →* C₂.IsotropyGroup}
    (hφ_inj : Function.Injective φ)
    (hφ_act : ∀ (g : C₁.IsotropyGroup) (x : C₁.chartSet), f (g • x) = φ g • f x)
    (hφ_stab : ∀ (h : C₂.IsotropyGroup) (x : C₁.chartSet), h • f x = f x →
      ∃ g : C₁.IsotropyGroup, φ g = h)
    (x : C₁.chartSet) (h : MulAction.stabilizer C₂.IsotropyGroup (f x)) :
    φ ((f.stabilizerMulEquiv hφ_inj hφ_act hφ_stab x).symm h).1 = h.1 :=
  (stabilizerMulEquiv_apply f hφ_inj hφ_act hφ_stab x
    ((f.stabilizerMulEquiv hφ_inj hφ_act hφ_stab x).symm h)).symm.trans
    (congrArg Subtype.val ((f.stabilizerMulEquiv hφ_inj hφ_act hφ_stab x).apply_symm_apply h))

/-- An equal-dimension orbifold chart embedding is a real-analytic (`C^⊤`) local diffeomorphism
between the open Euclidean chart domains. -/
theorem isLocalDiffeomorph {C₁' : OrbifoldChart.{u, v₁} X dim₁}
    {C₂' : OrbifoldChart.{u, v₂} X dim₁} (f : OrbifoldChartEmbedding C₁' C₂') :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) ⊤
      (fun (x : C₁'.chartOpens) ↦ (⟨(f x).1, (f x).2⟩ : C₂'.chartOpens)) := by
  rw [isLocalDiffeomorph_iff]
  intro x
  have hIx : ModelWithCorners.IsInteriorPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin dim₁)) x := by
    rw [ModelWithCorners.isInteriorPoint_iff]
    simp [(chartAt _ x).open_target.interior_eq]
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv f.contMDiff.contMDiffOn
    isOpen_univ (Set.mem_univ x) hIx (by simp) (f.mfderiv_injective x) rfl

/-- An equal-dimension orbifold chart embedding is an open embedding `C₁.chartSet → C₂.chartSet`.
-/
theorem isOpenEmbedding {C₁' : OrbifoldChart.{u, v₁} X dim₁}
    {C₂' : OrbifoldChart.{u, v₂} X dim₁} (f : OrbifoldChartEmbedding C₁' C₂') :
    IsOpenEmbedding f :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap f.isEmbedding.continuous f.injective
    f.isLocalDiffeomorph.isOpenMap

/-- The range of an equal-dimension orbifold chart embedding is open in `C₂.chartSet`. -/
theorem isOpen_range {C₁' : OrbifoldChart.{u, v₁} X dim₁}
    {C₂' : OrbifoldChart.{u, v₂} X dim₁} (f : OrbifoldChartEmbedding C₁' C₂') :
    IsOpen (Set.range f) :=
  f.isOpenEmbedding.isOpen_range

end OrbifoldChartEmbedding

end ChartEmbeddingDef

/-! ### 3. Canonical Euclidean Manifold Charts and Subset Embeddings -/

section EuclideanCharts

/-- Any open subset `U ⊆ ℝ^dim` defines a canonical manifold-type orbifold chart on `ℝ^dim` with
trivial isotropy group `PUnit`. -/
@[expose] def OrbifoldChart.ofOpenEuclidean {dim : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin dim))) (hU : IsOpen U) :
    OrbifoldChart (EuclideanSpace ℝ (Fin dim)) dim where
  chartSet := U
  isOpen_chartSet := hU
  IsotropyGroup := PUnit
  groupInst := inferInstance
  finiteGroup := inferInstance
  mulAction :=
    { smul _ x := x
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  faithfulSMul := ⟨fun {a b} _ ↦ Subsingleton.elim (α := PUnit) a b⟩
  contMDiff_smul _ := contMDiff_id
  targetSet := U
  isOpen_targetSet := hU
  quotientHomeomorph :=
    { toFun := Quotient.lift (fun x : U ↦ x) fun _ _ ⟨_, h⟩ ↦ h.symm
      invFun := Quotient.mk''
      left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
      right_inv _ := rfl
      continuous_toFun := continuous_id.quotient_lift _
      continuous_invFun := continuous_quotient_mk' }

/-- Evaluating the projection of `OrbifoldChart.ofOpenEuclidean` yields the subtype inclusion. -/
@[simp]
theorem OrbifoldChart.ofOpenEuclidean_proj_apply {dim : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin dim))} (hU : IsOpen U) (x : U) :
    (OrbifoldChart.ofOpenEuclidean U hU).proj x = x.1 :=
  rfl

/-- An inclusion `U ⊆ V` of open subsets of `ℝ^dim` induces an orbifold chart embedding between
the corresponding Euclidean orbifold charts. -/
@[expose] def OrbifoldChartEmbedding.ofOpenSubset {dim : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin dim))} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) :
    OrbifoldChartEmbedding (OrbifoldChart.ofOpenEuclidean U hU)
      (OrbifoldChart.ofOpenEuclidean V hV) where
  toFun x := ⟨x.1, hUV x.2⟩
  contMDiff := by
    let Uo : Opens (EuclideanSpace ℝ (Fin dim)) := ⟨U, hU⟩
    let Vo : Opens (EuclideanSpace ℝ (Fin dim)) := ⟨V, hV⟩
    change ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ⊤
      (fun (x : Uo) ↦ (⟨x.1, hUV x.2⟩ : Vo))
    exact (TauCeti.ContMDiff.subtypeVal_comp_iff Vo _).mp contMDiff_subtype_val
  mfderiv_injective x := by
    intro v w hvw
    have hsub : (OrbifoldChart.ofOpenEuclidean U hU).chartOpens ≤
        (OrbifoldChart.ofOpenEuclidean V hV).chartOpens := hUV
    have h1 := TauCeti.Manifold.mfderiv_inclusion_apply hsub x v
    have h2 := TauCeti.Manifold.mfderiv_inclusion_apply hsub x w
    change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
        (TopologicalSpace.Opens.inclusion hsub) x v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
        (TopologicalSpace.Opens.inclusion hsub) x w at hvw
    rw [h1, h2] at hvw
    exact hvw
  isEmbedding := IsEmbedding.inclusion hUV
  proj_apply _ := rfl
  equivariant := by
    refine ⟨1, ?_, fun g _ ↦ ?_, fun h _ _ ↦ ⟨PUnit.unit, Subsingleton.elim (α := PUnit) _ _⟩⟩
    · intro a b _
      change PUnit at a b
      exact Subsingleton.elim a b
    · change PUnit at g
      cases g
      rfl

end EuclideanCharts

end PaperLib.Geometry
