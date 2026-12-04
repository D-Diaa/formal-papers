module

public import PaperLib.Geometry.LieGroupoidCourant.LieGroupoids
public import PaperLib.Geometry.LieGroupoidCourant.LieVBGroupoids
public import PaperLib.Geometry.Manifold.LieAlgebroid.Morphism
public import PaperLib.Geometry.Manifold.LieGroupoid.Algebroid
public import TauCeti.Geometry.Manifold.Distribution.VectorBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import TauCeti.Geometry.Manifold.Distribution.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Differentiation Functor from Smooth Lie Groupoids to Smooth Lie Algebroids

This module develops the differentiation functor `Lie(G)` from smooth Lie groupoids
(`_root_.LieGroupoid`) to `TauCeti.LieAlgebroid` over finite-dimensional boundaryless smooth real
manifolds under standard Lean axioms:

1. **Source-kernel bundle and right-invariant vector fields**:
   the vertical source-kernel subbundle `LieGroupoid.SrcKer` of `G.src`, its unit pullback
   `G.LieFiber` identified linearly with `G.algebroidFiber` (`lieFiberEquivAlgebroidFiber`) and
   with the tangent VB-groupoid core (`lieFiberCoreEquiv`), and right-invariant smooth extensions
   `G.rightInvariantSection` of smooth sections of `G.LieFiber`.
2. **Bracket closure and `G.toLieAlgebroid`**:
   naturality of the manifold Lie bracket under groupoid tangent multiplication
   (`mulTangent_mlieBracket`), closure of right-invariant extensions
   (`rightInvariantSection_bracket`), the smooth anchor `G.lieAnchor` matching `G.anchorMap`
   (`lieAnchor_eq_anchorMap`), and assembly of the canonical Lie algebroid `G.toLieAlgebroid`.
3. **Functoriality and canonical identifications**:
   functoriality `Morphism.toLieAlgebroidHom` and `Φ.mapHom`-relatedness
   (`Morphism.mfderiv_mapHom_rightInvariantSection`) on base-preserving Lie groupoid morphisms
   (`toLieAlgebroidHom_id`, `toLieAlgebroidHom_comp`), canonical isomorphism between
   `(LieGroupoid.pair IM M).toLieAlgebroid` and `TauCeti.LieAlgebroid.tangent IM M`
   (`pairToTangentHom`, `tangentToPairHom`), and delooping identifications for `ofLieGroup` and
   `realAddGroupoid` over `Fin 0 → ℝ`.
-/

public section

noncomputable section

open Bundle CategoryTheory Filter Function Manifold Set VectorField
open scoped ContDiff Manifold Topology

section TangentBundleHelpers

variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]

private theorem tangentBundle_ext {x₁ x₂ : N} {u₁ : TangentSpace IN x₁} {u₂ : TangentSpace IN x₂}
    (hx : x₁ = x₂) (hu : u₁ = tangentSpaceCast IN x₂ x₁ u₂) :
    (⟨x₁, u₁⟩ : TangentBundle IN N) = ⟨x₂, u₂⟩ := by
  subst hx; exact congrArg (TotalSpace.mk' EN x₁) hu

private theorem tangentBundle_eq_iff {x₁ x₂ : N} {u₁ : TangentSpace IN x₁}
    {u₂ : TangentSpace IN x₂} :
    (⟨x₁, u₁⟩ : TangentBundle IN N) = ⟨x₂, u₂⟩ ↔
      x₁ = x₂ ∧ u₁ = tangentSpaceCast IN x₂ x₁ u₂ :=
  ⟨fun h ↦ by cases h; exact ⟨rfl, rfl⟩, fun ⟨hx, hu⟩ ↦ tangentBundle_ext hx hu⟩

private theorem tangentSpaceCast_symm_apply {y₁ y₂ : N} (h : y₁ = y₂) (v : TangentSpace IN y₁) :
    tangentSpaceCast IN y₂ y₁ (tangentSpaceCast IN y₁ y₂ v) = v := by
  subst h; rfl

private theorem tangentSpaceCast_eq_cast {x y : N} (h : x = y) (v : TangentSpace IN x) :
    tangentSpaceCast IN x y v = h ▸ v := by
  subst h; rfl

private theorem tangentBundle_snd_eq {x : N} {u v : TangentSpace IN x}
    (h : (⟨x, u⟩ : TangentBundle IN N) = ⟨x, v⟩) : u = v := by
  cases h; rfl

end TangentBundleHelpers

namespace LieGroupoid

universe u v v₁ v₂ v₃ w z z₁ z₂ z₃

/-! ### 1. Differentiation functor `Lie(G)` from smooth Lie groupoids to Lie algebroids -/

/-- Model fiber `ℝ^{\dim G₀ - \dim M}` of the vertical source-kernel bundle and Lie algebroid of a
Lie groupoid modelled on `(EG, EM)`. -/
abbrev LieModelFiber (EG EM : Type*) [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] : Type _ :=
  Fin (Module.finrank ℝ EG - Module.finrank ℝ EM) → ℝ

section Differentiation

variable {EM HM : Type u} {EG HG : Type v} {M : Type w} {G₀ : Type z}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [TopologicalSpace G₀] [ChartedSpace HG G₀] [IsManifold IG ∞ G₀]
  (G : LieGroupoid IM IG M G₀)

/-- Vertical tangent fiber `ker(ds_g)` of the source submersion `G.src` at `g : G₀`. -/
@[expose] def SrcKer (g : G₀) : Type _ := ↥(mfderiv IG IM G.src g).ker

/-- Additive group structure on `G.SrcKer g`. -/
instance instAddCommGroupSrcKer (g : G₀) : AddCommGroup (G.SrcKer g) :=
  Submodule.addCommGroup _

/-- Real module structure on `G.SrcKer g`. -/
instance instModuleSrcKer (g : G₀) : Module ℝ (G.SrcKer g) :=
  Submodule.module _

/-- Subspace topology on `G.SrcKer g`. -/
instance instTopologicalSpaceSrcKer (g : G₀) : TopologicalSpace (G.SrcKer g) :=
  instTopologicalSpaceSubtype

/-- Topological additive group structure on `G.SrcKer g`. -/
instance instIsTopologicalAddGroupSrcKer (g : G₀) : IsTopologicalAddGroup (G.SrcKer g) :=
  Submodule.isTopologicalAddGroup _

/-- Continuous scalar multiplication on `G.SrcKer g`. -/
instance instContinuousSMulSrcKer (g : G₀) : ContinuousSMul ℝ (G.SrcKer g) :=
  inferInstanceAs (ContinuousSMul ℝ ↥(mfderiv IG IM G.src g).ker)

/-- Subbundle topology on the total space of `G.SrcKer`. -/
instance instTopologicalSpaceTotalSpaceSrcKer :
    TopologicalSpace (TotalSpace (LieModelFiber EG EM) G.SrcKer) :=
  TauCeti.subbundleTopology EG (F' := LieModelFiber EG EM) (fun g ↦ (mfderiv IG IM G.src g).ker)

omit [IM.Boundaryless] [IG.Boundaryless] in
/-- Smooth distribution witness for the vertical source-kernel distribution `g ↦ ker(ds_g)`. -/
theorem isContMDiffDistribution_srcKer :
    TauCeti.IsContMDiffDistribution IG ∞ (Module.finrank ℝ EG - Module.finrank ℝ EM)
      (fun g ↦ (mfderiv IG IM G.src g).ker) :=
  G.isSubmersion_src.isContMDiffDistribution_ker_mfderiv (by simp)

/-- Fiber bundle structure on the vertical source-kernel bundle `G.SrcKer`. -/
instance instFiberBundleSrcKer : FiberBundle (LieModelFiber EG EM) G.SrcKer :=
  G.isContMDiffDistribution_srcKer.hasLocalContMDiffSubbundleFrames.fiberBundle

/-- Real vector bundle structure on `G.SrcKer`. -/
instance instVectorBundleSrcKer : VectorBundle ℝ (LieModelFiber EG EM) G.SrcKer :=
  G.isContMDiffDistribution_srcKer.hasLocalContMDiffSubbundleFrames.vectorBundle

/-- Smooth vector bundle structure on `G.SrcKer`. -/
instance instContMDiffVectorBundleSrcKer :
    ContMDiffVectorBundle ∞ (LieModelFiber EG EM) G.SrcKer IG := by
  have : IsManifold IG (∞ + 1) G₀ := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ EG (TangentSpace IG : G₀ → Type _) IG :=
    TangentBundle.contMDiffVectorBundle (I := IG) (M := G₀) (n := ∞)
  exact G.isContMDiffDistribution_srcKer.hasLocalContMDiffSubbundleFrames.contMDiffVectorBundle

/-- Bundled smooth unit map `M → G₀` of a Lie groupoid. -/
abbrev unitContMDiffMap : C^∞⟮IM, M; IG, G₀⟯ := ⟨G.unit, G.contMDiff_unit⟩

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EG] [IM.Boundaryless] [IG.Boundaryless] in
@[simp] theorem unitContMDiffMap_apply (x : M) : G.unitContMDiffMap x = G.unit x := by rfl

/-- Fiber bundle `A = u^*(\ker ds)` of the Lie algebroid `Lie(G)` over `M`, defined as the smooth
pullback of `G.SrcKer` along `G.unitContMDiffMap`. -/
abbrev LieFiber : M → Type _ := (G.unitContMDiffMap : M → G₀) *ᵖ G.SrcKer

/-- Canonical `ℝ`-linear equivalence identifying `G.LieFiber x` with the core of
`G.tangentVBGroupoid` at `x`. -/
def lieFiberCoreEquiv (x : M) :
    let _ := G.toCategoryGroupoid
    G.LieFiber x ≃ₗ[ℝ] G.tangentVBGroupoid.toVBGroupoid.core x :=
  (G.tangentCoreEquiv x).symm

@[simp] theorem lieFiberCoreEquiv_coe (x : M) (v : G.LieFiber x) :
    let _ := G.toCategoryGroupoid
    ((G.lieFiberCoreEquiv x v : G.tangentVBGroupoid.toVBGroupoid.core x) :
      TangentSpace IG (G.unit x)) = Subtype.val v :=
  G.tangentCoreEquiv_symm_coe x v

@[simp] theorem lieFiberCoreEquiv_symm_coe (x : M)
    (c : let _ := G.toCategoryGroupoid; G.tangentVBGroupoid.toVBGroupoid.core x) :
    Subtype.val ((G.lieFiberCoreEquiv x).symm c) = c.1 :=
  G.tangentCoreEquiv_coe x c

/-- Canonical `ℝ`-linear equivalence identifying `G.LieFiber x` with the standard Lie algebroid
fiber `G.algebroidFiber x`. -/
def lieFiberEquivAlgebroidFiber (x : M) : G.LieFiber x ≃ₗ[ℝ] G.algebroidFiber x where
  toFun v := ⟨v.1, v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EG] [IM.Boundaryless] [IG.Boundaryless] in
@[simp] theorem lieFiberEquivAlgebroidFiber_coe (x : M) (v : G.LieFiber x) :
    (G.lieFiberEquivAlgebroidFiber x v : TangentSpace IG (G.unit x)) = Subtype.val v := by
  rfl

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EG] [IM.Boundaryless] [IG.Boundaryless] in
@[simp] theorem lieFiberEquivAlgebroidFiber_symm_coe (x : M) (v : G.algebroidFiber x) :
    Subtype.val ((G.lieFiberEquivAlgebroidFiber x).symm v) = v.1 := by
  rfl

omit [IM.Boundaryless] [IG.Boundaryless] in
/-- A map into `TotalSpace (LieModelFiber EG EM) G.SrcKer` is smooth if and only if its ambient
inclusion into `TangentBundle IG G₀` is smooth. -/
private theorem contMDiff_srcKer_iff {EZ HZ Z : Type*}
    [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
    {IZ : ModelWithCorners ℝ EZ HZ} [TopologicalSpace Z] [ChartedSpace HZ Z]
    {b : Z → G₀} {w : ∀ z, G.SrcKer (b z)} :
    ContMDiff IZ (IG.prod 𝓘(ℝ, LieModelFiber EG EM)) ∞
        (fun z ↦ (⟨b z, w z⟩ : TotalSpace (LieModelFiber EG EM) G.SrcKer)) ↔
      ContMDiff IZ IG.tangent ∞
        (fun z ↦ (⟨b z, Subtype.val (w z)⟩ : TangentBundle IG G₀)) := by
  have : IsManifold IG (∞ + 1) G₀ := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ EG (TangentSpace IG : G₀ → Type _) IG :=
    TangentBundle.contMDiffVectorBundle (I := IG) (M := G₀) (n := ∞)
  have hframes := G.isContMDiffDistribution_srcKer.hasLocalContMDiffSubbundleFrames
  have hinc : ContMDiff (IG.prod 𝓘(ℝ, LieModelFiber EG EM)) IG.tangent ∞
      (fun v : TotalSpace (LieModelFiber EG EM) G.SrcKer ↦
        (⟨v.proj, Subtype.val v.2⟩ : TangentBundle IG G₀)) :=
    hframes.contMDiff_totalSpace_inclusion
  refine ⟨fun h ↦ hinc.comp h, fun h z ↦ ?_⟩
  exact hframes.contMDiffAt_totalSpace_mk le_rfl (w := fun z ↦ Subtype.val (w z)) (h z)
    (fun z ↦ Subtype.prop (w z))

omit [IM.Boundaryless] [IG.Boundaryless] in
/-- A section `s : ∀ x : M, G.LieFiber x` is smooth if and only if
`x ↦ ⟨G.unit x, Subtype.val (s x)⟩` is smooth into `TangentBundle IG G₀`. -/
theorem contMDiff_lieFiber_section_iff {s : ∀ x : M, G.LieFiber x} :
    ContMDiff IM (IM.prod 𝓘(ℝ, LieModelFiber EG EM)) ∞
        (fun x ↦ (⟨x, s x⟩ : TotalSpace (LieModelFiber EG EM) G.LieFiber)) ↔
      ContMDiff IM IG.tangent ∞
        (fun x ↦ (⟨G.unit x, Subtype.val (s x)⟩ : TangentBundle IG G₀)) := by
  rw [Bundle.Pullback.contMDiff_iff G.unitContMDiffMap G.contMDiff_unit]
  exact (and_iff_right contMDiff_id).trans G.contMDiff_srcKer_iff

/-- Smooth right-invariant `G.src`-vertical vector field `s^R` on `G₀` extending a smooth section
`s` of `G.LieFiber`. -/
def rightInvariantSection (s : Cₛ^∞⟮IM; LieModelFiber EG EM, G.LieFiber⟯) :
    Cₛ^∞⟮IG; EG, (TangentSpace IG : G₀ → Type _)⟯ where
  toFun := G.rightInvariantVectorField (fun x ↦ Subtype.val (s x)) (fun x ↦ Subtype.prop (s x))
  contMDiff_toFun := G.contMDiff_rightInvariantVectorField _ _
    (G.contMDiff_lieFiber_section_iff.mp s.contMDiff)

/-- Definitional formula for `G.rightInvariantSection` in terms of `G.rightInvariantVectorField`. -/
theorem rightInvariantSection_def (s : Cₛ^∞⟮IM; LieModelFiber EG EM, G.LieFiber⟯) :
    ⇑(G.rightInvariantSection s) =
      G.rightInvariantVectorField (fun x ↦ Subtype.val (s x)) (fun x ↦ Subtype.prop (s x)) := by
  rfl

@[grind =] theorem rightInvariantSection_apply
    (s : Cₛ^∞⟮IM; LieModelFiber EG EM, G.LieFiber⟯) (g : G₀) :
    G.rightInvariantSection s g =
      G.rightInvariantVectorField (fun x ↦ Subtype.val (s x)) (fun x ↦ Subtype.prop (s x)) g := by
  rfl

@[simp, grind =] theorem rightInvariantSection_unit
    (s : Cₛ^∞⟮IM; LieModelFiber EG EM, G.LieFiber⟯) (x : M) :
    G.rightInvariantSection s (G.unit x) = Subtype.val (s x) :=
  G.rightInvariantVectorField_unit _ _ x

@[simp, grind =] theorem mfderiv_src_rightInvariantSection
    (s : Cₛ^∞⟮IM; LieModelFiber EG EM, G.LieFiber⟯) (g : G₀) :
    mfderiv IG IM G.src g (G.rightInvariantSection s g) = 0 :=
  G.mfderiv_src_rightInvariantVectorField _ _ g

@[simp, grind =] theorem mfderiv_tgt_rightInvariantSection
    (s : Cₛ^∞⟮IM; LieModelFiber EG EM, G.LieFiber⟯) (g : G₀) :
    mfderiv IG IM G.tgt g (G.rightInvariantSection s g) =
      tangentSpaceCast IM (G.tgt (G.unit (G.tgt g))) (G.tgt g)
        (mfderiv IG IM G.tgt (G.unit (G.tgt g)) (Subtype.val (s (G.tgt g)))) :=
  G.mfderiv_tgt_rightInvariantVectorField _ _ g

@[simp] theorem rightInvariantSection_zero :
    G.rightInvariantSection 0 = 0 :=
  ContMDiffSection.ext fun g ↦ G.rightInvariantVectorField_zero g

@[simp] theorem rightInvariantSection_add
    (s t : Cₛ^∞⟮IM; LieModelFiber EG EM, G.LieFiber⟯) :
    G.rightInvariantSection (s + t) = G.rightInvariantSection s + G.rightInvariantSection t :=
  ContMDiffSection.ext fun g ↦ G.rightInvariantVectorField_add _ _ _ _ g

@[simp] theorem rightInvariantSection_smul (r : ℝ)
    (s : Cₛ^∞⟮IM; LieModelFiber EG EM, G.LieFiber⟯) :
    G.rightInvariantSection (r • s) = r • G.rightInvariantSection s :=
  ContMDiffSection.ext fun g ↦ G.rightInvariantVectorField_smul r _ _ g

/-- Scaling a section of `G.LieFiber` by `f : C^∞(M)` multiplies its right-invariant extension by
`f ∘ G.tgt`. -/
theorem rightInvariantSection_smul_contMDiffMap (f : C^∞⟮IM, M; ℝ⟯)
    (s : Cₛ^∞⟮IM; LieModelFiber EG EM, G.LieFiber⟯) (g : G₀) :
    G.rightInvariantSection (f • s) g = f (G.tgt g) • G.rightInvariantSection s g := by
  rw [rightInvariantSection_apply, rightInvariantSection_apply]
  let p : G.ComposablePairs := ⟨(G.unit (G.tgt g), g), G.src_unit (G.tgt g)⟩
  have heq₁ : G.rightInvariantVectorField (fun x ↦ Subtype.val ((f • s) x))
      (fun x ↦ Subtype.prop ((f • s) x)) g =
      tangentSpaceCast IG (G.mul p.pair.1 p.pair.2) g
        (G.mulTangent p
          ⟨(Subtype.val ((f • s) (G.tgt g)), 0),
            G.ker_src_zero_mem_composableTangent p ⟨_, Subtype.prop ((f • s) (G.tgt g))⟩⟩) :=
    G.rightInvariantVectorField_def _ _ g
  have heq₂ : G.rightInvariantVectorField (fun x ↦ Subtype.val (s x))
      (fun x ↦ Subtype.prop (s x)) g =
      tangentSpaceCast IG (G.mul p.pair.1 p.pair.2) g
        (G.mulTangent p
          ⟨(Subtype.val (s (G.tgt g)), 0),
            G.ker_src_zero_mem_composableTangent p ⟨_, Subtype.prop (s (G.tgt g))⟩⟩) :=
    G.rightInvariantVectorField_def _ _ g
  rw [heq₁, heq₂]
  have hsmul : Subtype.val ((f • s) (G.tgt g)) = f (G.tgt g) • Subtype.val (s (G.tgt g)) :=
    congrArg Subtype.val (ContMDiffSection.smul_apply f s (G.tgt g))
  have hsub : (⟨(Subtype.val ((f • s) (G.tgt g)), 0),
        G.ker_src_zero_mem_composableTangent p ⟨_, Subtype.prop ((f • s) (G.tgt g))⟩⟩ :
        G.composableTangentSubmodule p) =
      f (G.tgt g) • ⟨(Subtype.val (s (G.tgt g)), 0),
        G.ker_src_zero_mem_composableTangent p ⟨_, Subtype.prop (s (G.tgt g))⟩⟩ :=
    Subtype.ext (Prod.ext hsmul (smul_zero _).symm)
  rw [hsub, map_smul, map_smul]

/-! #### Composable-pair lift and multiplication-relatedness of `mlieBracket` -/

/-- Two smooth vector fields `U, V` on `G₀` whose values at every composable pair lie in
`G.composableTangentSubmodule` lift via `(G.composableTangentEquiv p).symm` to a smooth vector
field on `G.ComposablePairs`. -/
private theorem contMDiff_composableLift
    {U V : ∀ g : G₀, TangentSpace IG g}
    (hU : ContMDiff IG IG.tangent ∞ (T% U)) (hV : ContMDiff IG IG.tangent ∞ (T% V))
    (hmem : ∀ p : G.ComposablePairs, (U p.pair.1, V p.pair.2) ∈ G.composableTangentSubmodule p) :
    ContMDiff (composableModel EG EM) (composableModel EG EM).tangent ∞
      (T% (fun p : G.ComposablePairs ↦
        (G.composableTangentEquiv p).symm ⟨(U p.pair.1, V p.pair.2), hmem p⟩)) := by
  set W : G.ComposablePairs → TangentBundle (composableModel EG EM) G.ComposablePairs :=
    T% (fun p : G.ComposablePairs ↦
      (G.composableTangentEquiv p).symm ⟨(U p.pair.1, V p.pair.2), hmem p⟩)
  have hPW : ContMDiff (composableModel EG EM) (tgComposableModel EG EM) ∞
      (G.tangentComposableDiffeomorph ∘ W) := by
    rw [G.isSmoothEmbedding_coe_tgComposablePairs.contMDiff_iff_comp]
    have heq : (TGComposablePairs.pair : G.TGComposablePairs → _) ∘
        G.tangentComposableDiffeomorph ∘ W =
        fun p : G.ComposablePairs ↦ (T% U p.pair.1, T% V p.pair.2) := by
      ext p : 1
      rw [Function.comp_apply, Function.comp_apply, G.tangentComposableDiffeomorph_apply]
      refine Prod.ext ?_ ?_
      · rw [G.tangentComposableToTG_pair_fst]
        exact TotalSpace.mk_inj.mpr
          (G.mfderiv_fst_composableTangentEquiv_symm p ⟨(U p.pair.1, V p.pair.2), hmem p⟩)
      · rw [G.tangentComposableToTG_pair_snd]
        exact TotalSpace.mk_inj.mpr
          (G.mfderiv_snd_composableTangentEquiv_symm p ⟨(U p.pair.1, V p.pair.2), hmem p⟩)
    rw [heq]
    exact (hU.comp G.contMDiff_fst_composablePairs).prodMk
      (hV.comp G.contMDiff_snd_composablePairs)
  exact (G.tangentComposableDiffeomorph.symm.contMDiff.comp hPW).congr fun p ↦
    (G.tangentComposableDiffeomorph.symm_apply_apply (W p)).symm

/-- **Naturality of `mlieBracket` under groupoid tangent multiplication**: if `(U₁, V₁, Z₁)` and
`(U₂, V₂, Z₂)` are multiplication-related triples of smooth vector fields on `G₀`, then so is
`([U₁, U₂], [V₁, V₂], [Z₁, Z₂])`. -/
theorem mulTangent_mlieBracket
    {U₁ V₁ Z₁ U₂ V₂ Z₂ : ∀ g : G₀, TangentSpace IG g}
    (hU₁ : ContMDiff IG IG.tangent ∞ (T% U₁)) (hV₁ : ContMDiff IG IG.tangent ∞ (T% V₁))
    (hZ₁ : ContMDiff IG IG.tangent ∞ (T% Z₁))
    (hU₂ : ContMDiff IG IG.tangent ∞ (T% U₂)) (hV₂ : ContMDiff IG IG.tangent ∞ (T% V₂))
    (hZ₂ : ContMDiff IG IG.tangent ∞ (T% Z₂))
    (hmem₁ : ∀ p : G.ComposablePairs,
      (U₁ p.pair.1, V₁ p.pair.2) ∈ G.composableTangentSubmodule p)
    (hmem₂ : ∀ p : G.ComposablePairs,
      (U₂ p.pair.1, V₂ p.pair.2) ∈ G.composableTangentSubmodule p)
    (hmul₁ : ∀ p : G.ComposablePairs,
      G.mulTangent p ⟨(U₁ p.pair.1, V₁ p.pair.2), hmem₁ p⟩ = Z₁ (G.mul p.pair.1 p.pair.2))
    (hmul₂ : ∀ p : G.ComposablePairs,
      G.mulTangent p ⟨(U₂ p.pair.1, V₂ p.pair.2), hmem₂ p⟩ = Z₂ (G.mul p.pair.1 p.pair.2))
    (p : G.ComposablePairs) :
    ∃ hmem : (mlieBracket IG U₁ U₂ p.pair.1, mlieBracket IG V₁ V₂ p.pair.2) ∈
        G.composableTangentSubmodule p,
      G.mulTangent p ⟨(mlieBracket IG U₁ U₂ p.pair.1, mlieBracket IG V₁ V₂ p.pair.2), hmem⟩ =
        mlieBracket IG Z₁ Z₂ (G.mul p.pair.1 p.pair.2) := by
  have : IsManifold IG (minSmoothness ℝ 2) G₀ := .of_le (n := ∞) (by simp)
  have : IsManifold (composableModel EG EM) (minSmoothness ℝ 2) G.ComposablePairs :=
    .of_le (n := ∞) (by simp)
  let W₁ : ∀ q : G.ComposablePairs, TangentSpace (composableModel EG EM) q :=
    fun q ↦ (G.composableTangentEquiv q).symm ⟨(U₁ q.pair.1, V₁ q.pair.2), hmem₁ q⟩
  let W₂ : ∀ q : G.ComposablePairs, TangentSpace (composableModel EG EM) q :=
    fun q ↦ (G.composableTangentEquiv q).symm ⟨(U₂ q.pair.1, V₂ q.pair.2), hmem₂ q⟩
  have hW₁ := G.contMDiff_composableLift hU₁ hV₁ hmem₁
  have hW₂ := G.contMDiff_composableLift hU₂ hV₂ hmem₂
  let ξ := mlieBracket (composableModel EG EM) W₁ W₂ p
  have hfst : mlieBracket IG U₁ U₂ p.pair.1 = (G.composableTangentEquiv p ξ).1.1 := by
    rw [G.composableTangentEquiv_fst]
    exact (TauCeti.mfderiv_mlieBracket_of_eventually_related
      G.contMDiff_fst_composablePairs.contMDiffAt (by simp)
      (hW₁.mdifferentiableAt (by simp)) (hW₂.mdifferentiableAt (by simp))
      (hU₁.mdifferentiableAt (by simp)) (hU₂.mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun q ↦ G.mfderiv_fst_composableTangentEquiv_symm q _)
      (Filter.Eventually.of_forall fun q ↦ G.mfderiv_fst_composableTangentEquiv_symm q _)).symm
  have hsnd : mlieBracket IG V₁ V₂ p.pair.2 = (G.composableTangentEquiv p ξ).1.2 := by
    rw [G.composableTangentEquiv_snd]
    exact (TauCeti.mfderiv_mlieBracket_of_eventually_related
      G.contMDiff_snd_composablePairs.contMDiffAt (by simp)
      (hW₁.mdifferentiableAt (by simp)) (hW₂.mdifferentiableAt (by simp))
      (hV₁.mdifferentiableAt (by simp)) (hV₂.mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun q ↦ G.mfderiv_snd_composableTangentEquiv_symm q _)
      (Filter.Eventually.of_forall fun q ↦ G.mfderiv_snd_composableTangentEquiv_symm q _)).symm
  have hpair : (mlieBracket IG U₁ U₂ p.pair.1, mlieBracket IG V₁ V₂ p.pair.2) =
      (G.composableTangentEquiv p ξ).1 := Prod.ext hfst hsnd
  have hmem : (mlieBracket IG U₁ U₂ p.pair.1, mlieBracket IG V₁ V₂ p.pair.2) ∈
      G.composableTangentSubmodule p := hpair ▸ (G.composableTangentEquiv p ξ).2
  refine ⟨hmem, ?_⟩
  rw [show (⟨(mlieBracket IG U₁ U₂ p.pair.1, mlieBracket IG V₁ V₂ p.pair.2), hmem⟩ :
      G.composableTangentSubmodule p) = G.composableTangentEquiv p ξ from Subtype.ext hpair,
    G.mulTangent_composableTangentEquiv]
  refine TauCeti.mfderiv_mlieBracket_of_eventually_related
    G.contMDiff_mul_composablePairs.contMDiffAt (by simp)
    (hW₁.mdifferentiableAt (by simp)) (hW₂.mdifferentiableAt (by simp))
    (hZ₁.mdifferentiableAt (by simp)) (hZ₂.mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall fun q ↦ ?_) (Filter.Eventually.of_forall fun q ↦ ?_)
  · rw [← G.mulTangent_composableTangentEquiv, LinearEquiv.apply_symm_apply]; exact hmul₁ q
  · rw [← G.mulTangent_composableTangentEquiv, LinearEquiv.apply_symm_apply]; exact hmul₂ q

omit [IM.Boundaryless] [IG.Boundaryless] in
/-- The Lie bracket of two `G.src`-vertical smooth vector fields on `G₀` is again
`G.src`-vertical. -/
theorem mfderiv_src_mlieBracket_eq_zero
    {U V : ∀ g : G₀, TangentSpace IG g}
    (hU : ContMDiff IG IG.tangent ∞ (T% U)) (hV : ContMDiff IG IG.tangent ∞ (T% V))
    (hU_ker : ∀ g : G₀, mfderiv IG IM G.src g (U g) = 0)
    (hV_ker : ∀ g : G₀, mfderiv IG IM G.src g (V g) = 0) (g : G₀) :
    mfderiv IG IM G.src g (mlieBracket IG U V g) = 0 := by
  have : IsManifold IG (minSmoothness ℝ 2) G₀ := .of_le (n := ∞) (by simp)
  have : IsManifold IM (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have hz : ContMDiff IM IM.tangent ∞ (T% (0 : ∀ x : M, TangentSpace IM x)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace IM)
  rw [TauCeti.mfderiv_mlieBracket_of_eventually_related
    G.contMDiff_src.contMDiffAt (by simp)
    (hU.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp))
    (hz.mdifferentiableAt (by simp)) (hz.mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall hU_ker) (Filter.Eventually.of_forall hV_ker)]
  simp

/-- Smooth section `[s, t]` of `G.LieFiber` obtained by restricting the Lie bracket of
right-invariant extensions `s^R` and `t^R` along `G.unit`. -/
def lieSectionBracket (s t : Cₛ^∞⟮IM; LieModelFiber EG EM, G.LieFiber⟯) :
    Cₛ^∞⟮IM; LieModelFiber EG EM, G.LieFiber⟯ where
  toFun x := ⟨mlieBracket IG (G.rightInvariantSection s) (G.rightInvariantSection t) (G.unit x),
    G.mfderiv_src_mlieBracket_eq_zero (G.rightInvariantSection s).contMDiff
      (G.rightInvariantSection t).contMDiff (G.mfderiv_src_rightInvariantSection s)
      (G.mfderiv_src_rightInvariantSection t) (G.unit x)⟩
  contMDiff_toFun := G.contMDiff_lieFiber_section_iff.mpr <|
    (contMDiff_mlieBracket (G.rightInvariantSection s).contMDiff
      (G.rightInvariantSection t).contMDiff).comp G.contMDiff_unit

@[simp, grind =] theorem lieSectionBracket_coe
    (s t : Cₛ^∞⟮IM; LieModelFiber EG EM, G.LieFiber⟯) (x : M) :
    Subtype.val (G.lieSectionBracket s t x) =
      mlieBracket IG (G.rightInvariantSection s) (G.rightInvariantSection t) (G.unit x) := by
  rfl

/-- **Bracket closure of smooth right-invariant vector fields**: the Lie bracket on `G₀` of the
right-invariant extensions of `s` and `t` equals the right-invariant extension of
`G.lieSectionBracket s t`. -/
@[simp] theorem rightInvariantSection_lieSectionBracket
    (s t : Cₛ^∞⟮IM; LieModelFiber EG EM, G.LieFiber⟯) :
    G.rightInvariantSection (G.lieSectionBracket s t) =
      { toFun := mlieBracket IG (G.rightInvariantSection s) (G.rightInvariantSection t)
        contMDiff_toFun := contMDiff_mlieBracket (G.rightInvariantSection s).contMDiff
          (G.rightInvariantSection t).contMDiff } := by
  ext g : 1
  have hriv := G.rightInvariantVectorField_def
    (fun x ↦ Subtype.val (G.lieSectionBracket s t x))
    (fun x ↦ Subtype.prop (G.lieSectionBracket s t x)) g
  change G.rightInvariantVectorField
    (fun x ↦ Subtype.val (G.lieSectionBracket s t x))
    (fun x ↦ Subtype.prop (G.lieSectionBracket s t x)) g = _
  rw [hriv]
  let p : G.ComposablePairs := ⟨(G.unit (G.tgt g), g), G.src_unit (G.tgt g)⟩
  have hz : ContMDiff IG IG.tangent ∞ (T% (0 : ∀ h : G₀, TangentSpace IG h)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace IG)
  obtain ⟨hmem, hmul⟩ := G.mulTangent_mlieBracket
    (G.rightInvariantSection s).contMDiff hz (G.rightInvariantSection s).contMDiff
    (G.rightInvariantSection t).contMDiff hz (G.rightInvariantSection t).contMDiff
    (fun q ↦ G.ker_src_zero_mem_composableTangent q
      ⟨_, G.mfderiv_src_rightInvariantSection s q.pair.1⟩)
    (fun q ↦ G.ker_src_zero_mem_composableTangent q
      ⟨_, G.mfderiv_src_rightInvariantSection t q.pair.1⟩)
    (G.mulTangent_rightInvariantVectorField_zero _ _)
    (G.mulTangent_rightInvariantVectorField_zero _ _) p
  have hsub : (⟨(Subtype.val (G.lieSectionBracket s t (G.tgt g)), 0),
      G.ker_src_zero_mem_composableTangent p (G.lieSectionBracket s t (G.tgt g))⟩ :
      G.composableTangentSubmodule p) =
      ⟨(mlieBracket IG (G.rightInvariantSection s) (G.rightInvariantSection t) p.pair.1,
        mlieBracket IG 0 0 p.pair.2), hmem⟩ :=
    Subtype.ext (Prod.ext rfl (by simp))
  rw [hsub, hmul]
  have hum : G.mul p.pair.1 p.pair.2 = g := G.mul_unit_left g
  generalize G.mul p.pair.1 p.pair.2 = y at hum ⊢; subst hum; rfl

/-! #### Smooth anchor and `TauCeti.LieAlgebroid` assembly (`G.toLieAlgebroid`) -/

/-- Smooth anchor bundle morphism `G.LieFiber → TM` induced by `mfderiv G.tgt` along `G.unit`. -/
def lieAnchor : Cₛ^∞⟮IM; LieModelFiber EG EM →L[ℝ] EM,
    fun x ↦ G.LieFiber x →L[ℝ] TangentSpace IM x⟯ where
  toFun x :=
    (tangentSpaceCast IM (G.tgt (G.unit x)) x).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (mfderiv IG IM G.tgt (G.unit x)).comp (Submodule.subtypeL _)
  contMDiff_toFun := by
    rw [TauCeti.contMDiff_hom_bundle_iff]
    have hlift : ContMDiff (IM.prod 𝓘(ℝ, LieModelFiber EG EM)) IG.tangent ∞
        (fun p : TotalSpace (LieModelFiber EG EM) G.LieFiber ↦
          (⟨G.unit p.proj, Subtype.val p.2⟩ : TangentBundle IG G₀)) :=
      (G.contMDiff_srcKer_iff
          (b := fun p : TotalSpace (LieModelFiber EG EM) G.LieFiber ↦ G.unit p.proj)
          (w := fun p : TotalSpace (LieModelFiber EG EM) G.LieFiber ↦ p.2)).mp
        (Bundle.Pullback.contMDiff_lift G.unitContMDiffMap G.contMDiff_unit)
    refine ((G.contMDiff_tgt.contMDiff_tangentMap le_rfl).comp hlift).congr fun p ↦ ?_
    exact tangentBundle_ext (IN := IM) (G.tgt_unit p.proj).symm
      (tangentSpaceCast_symm_apply (IN := IM) (G.tgt_unit p.proj) _).symm

omit [IM.Boundaryless] [IG.Boundaryless] in
@[simp, grind =] theorem lieAnchor_apply (x : M) (v : G.LieFiber x) :
    G.lieAnchor x v =
      tangentSpaceCast IM (G.tgt (G.unit x)) x
        (mfderiv IG IM G.tgt (G.unit x) (Subtype.val v)) := by
  rfl

omit [IM.Boundaryless] [IG.Boundaryless] in
/-- Under `lieFiberEquivAlgebroidFiber`, `G.lieAnchor` coincides with `G.anchorMap`. -/
theorem lieAnchor_eq_anchorMap (x : M) (v : G.LieFiber x) :
    G.lieAnchor x v = G.anchorMap x (G.lieFiberEquivAlgebroidFiber x v) := by
  rw [lieAnchor_apply, anchorMap_def, lieFiberEquivAlgebroidFiber_coe]
  exact tangentSpaceCast_eq_cast (G.tgt_unit x) _

/-- Canonical smooth Lie algebroid `Lie(G)` associated with a smooth Lie groupoid `G`. -/
def toLieAlgebroid : TauCeti.LieAlgebroid IM (LieModelFiber EG EM) G.LieFiber where
  anchor := G.lieAnchor
  bracket := LinearMap.mk₂ ℝ G.lieSectionBracket
    (fun s₁ s₂ t ↦ ContMDiffSection.ext fun x ↦ Subtype.ext <| by
      rw [lieSectionBracket_coe, rightInvariantSection_add]
      exact mlieBracket_add_left
        ((G.rightInvariantSection s₁).contMDiff.mdifferentiableAt (by simp))
        ((G.rightInvariantSection s₂).contMDiff.mdifferentiableAt (by simp)))
    (fun c s t ↦ ContMDiffSection.ext fun x ↦ Subtype.ext <| by
      rw [lieSectionBracket_coe, rightInvariantSection_smul]
      exact mlieBracket_const_smul_left
        ((G.rightInvariantSection s).contMDiff.mdifferentiableAt (by simp)))
    (fun s t₁ t₂ ↦ ContMDiffSection.ext fun x ↦ Subtype.ext <| by
      rw [lieSectionBracket_coe, rightInvariantSection_add]
      exact mlieBracket_add_right
        ((G.rightInvariantSection t₁).contMDiff.mdifferentiableAt (by simp))
        ((G.rightInvariantSection t₂).contMDiff.mdifferentiableAt (by simp)))
    (fun c s t ↦ ContMDiffSection.ext fun x ↦ Subtype.ext <| by
      rw [lieSectionBracket_coe, rightInvariantSection_smul]
      exact mlieBracket_const_smul_right
        ((G.rightInvariantSection t).contMDiff.mdifferentiableAt (by simp)))
  bracket_self s := ContMDiffSection.ext fun x ↦ Subtype.ext <| by
    rw [LinearMap.mk₂_apply, lieSectionBracket_coe]
    exact congrFun (mlieBracket_self (I := IG) (V := ⇑(G.rightInvariantSection s))) (G.unit x)
  bracket_bracket a b c := ContMDiffSection.ext fun x ↦ Subtype.ext <| by
    have : IsManifold IG (minSmoothness ℝ 3) G₀ := .of_le (n := ∞) (by simp)
    change Subtype.val (G.lieSectionBracket a (G.lieSectionBracket b c) x) =
      Subtype.val (G.lieSectionBracket (G.lieSectionBracket a b) c x) +
        Subtype.val (G.lieSectionBracket b (G.lieSectionBracket a c) x)
    rw [lieSectionBracket_coe, lieSectionBracket_coe, lieSectionBracket_coe,
      rightInvariantSection_lieSectionBracket, rightInvariantSection_lieSectionBracket,
      rightInvariantSection_lieSectionBracket]
    exact leibniz_identity_mlieBracket_apply (I := IG)
      (((G.rightInvariantSection a).contMDiff.of_le (by simp)).contMDiffAt)
      (((G.rightInvariantSection b).contMDiff.of_le (by simp)).contMDiffAt)
      (((G.rightInvariantSection c).contMDiff.of_le (by simp)).contMDiffAt)
  bracket_smul_apply a b f x := Subtype.ext <| by
    change Subtype.val (G.lieSectionBracket a (f • b) x) =
      f x • Subtype.val (G.lieSectionBracket a b x) +
        mvfderiv IM f x (G.lieAnchor x (a x)) • Subtype.val (b x)
    rw [lieSectionBracket_coe, lieSectionBracket_coe, lieAnchor_apply]
    have hsmul : ⇑(G.rightInvariantSection (f • b)) =
        (⇑f ∘ G.tgt) • ⇑(G.rightInvariantSection b) :=
      funext (G.rightInvariantSection_smul_contMDiffMap f b)
    rw [hsmul, mlieBracket_smul_right
      ((f.contMDiff.comp G.contMDiff_tgt).mdifferentiableAt (by simp))
      ((G.rightInvariantSection b).contMDiff.mdifferentiableAt (by simp))]
    simp only [Function.comp_apply, G.tgt_unit x, G.rightInvariantSection_unit]
    rw [mvfderiv_comp_apply (G.unit x) (f.contMDiff.mdifferentiableAt (by simp))
      (G.contMDiff_tgt.mdifferentiableAt (by simp)) (Subtype.val (a x))]
    have hcast : mvfderiv IM f (G.tgt (G.unit x))
        (mfderiv IG IM G.tgt (G.unit x) (Subtype.val (a x))) =
        mvfderiv IM f x (tangentSpaceCast IM (G.tgt (G.unit x)) x
          (mfderiv IG IM G.tgt (G.unit x) (Subtype.val (a x)))) := by
      set w := mfderiv IG IM G.tgt (G.unit x) (Subtype.val (a x)); clear_value w
      have htu : G.tgt (G.unit x) = x := G.tgt_unit x
      generalize G.tgt (G.unit x) = y at w htu ⊢; subst htu; rfl
    rw [hcast, add_comm]

@[simp, grind =] theorem toLieAlgebroid_anchor_apply (x : M) (v : G.LieFiber x) :
    G.toLieAlgebroid.anchor x v =
      tangentSpaceCast IM (G.tgt (G.unit x)) x
        (mfderiv IG IM G.tgt (G.unit x) (Subtype.val v)) := by
  rfl

@[simp, grind =] theorem toLieAlgebroid_bracket_coe
    (s t : Cₛ^∞⟮IM; LieModelFiber EG EM, G.LieFiber⟯) (x : M) :
    Subtype.val (G.toLieAlgebroid.bracket s t x) =
      mlieBracket IG (G.rightInvariantSection s) (G.rightInvariantSection t) (G.unit x) := by
  rfl

/-- Right-invariant extension intertwines the Lie algebroid bracket of `G.toLieAlgebroid` with the
ambient manifold Lie bracket on `G₀`. -/
theorem rightInvariantSection_bracket
    (s t : Cₛ^∞⟮IM; LieModelFiber EG EM, G.LieFiber⟯) (g : G₀) :
    G.rightInvariantSection (G.toLieAlgebroid.bracket s t) g =
      mlieBracket IG (G.rightInvariantSection s) (G.rightInvariantSection t) g :=
  congrFun (congrArg DFunLike.coe (G.rightInvariantSection_lieSectionBracket s t)) g

end Differentiation

/-! #### Functoriality on base-preserving Lie groupoid morphisms -/

namespace Morphism

section Functoriality

variable {EM HM : Type u} {EG₁ HG₁ : Type v₁} {EG₂ HG₂ : Type v₂} {EG₃ HG₃ : Type v₃}
  {M : Type w} {G₀₁ : Type z₁} {G₀₂ : Type z₂} {G₀₃ : Type z₃}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [FiniteDimensional ℝ EG₁] [TopologicalSpace HG₁]
  [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [FiniteDimensional ℝ EG₂] [TopologicalSpace HG₂]
  [NormedAddCommGroup EG₃] [NormedSpace ℝ EG₃] [FiniteDimensional ℝ EG₃] [TopologicalSpace HG₃]
  {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {IG₁ : ModelWithCorners ℝ EG₁ HG₁} [IG₁.Boundaryless]
  {IG₂ : ModelWithCorners ℝ EG₂ HG₂} [IG₂.Boundaryless]
  {IG₃ : ModelWithCorners ℝ EG₃ HG₃} [IG₃.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [TopologicalSpace G₀₁] [ChartedSpace HG₁ G₀₁] [IsManifold IG₁ ∞ G₀₁]
  [TopologicalSpace G₀₂] [ChartedSpace HG₂ G₀₂] [IsManifold IG₂ ∞ G₀₂]
  [TopologicalSpace G₀₃] [ChartedSpace HG₃ G₀₃] [IsManifold IG₃ ∞ G₀₃]
  {G₁ : LieGroupoid IM IG₁ M G₀₁} {G₂ : LieGroupoid IM IG₂ M G₀₂}
  {G₃ : LieGroupoid IM IG₃ M G₀₃}

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EG₁] [FiniteDimensional ℝ EG₂]
  [IM.Boundaryless] [IG₁.Boundaryless] [IG₂.Boundaryless] in
private theorem mfderiv_src_cast_unit (Φ : G₁.Morphism G₂) (hBase : Φ.mapObj = _root_.id)
    (x : M) (v : G₁.LieFiber x) :
    mfderiv IG₂ IM G₂.src (G₂.unit x)
      (tangentSpaceCast IG₂ (Φ.mapHom (G₁.unit x)) (G₂.unit x)
        (mfderiv IG₁ IG₂ Φ.mapHom (G₁.unit x) (Subtype.val v))) = 0 := by
  have hu : Φ.mapHom (G₁.unit x) = G₂.unit x := by simp [Φ.map_unit, hBase]
  have hcomp : G₂.src ∘ Φ.mapHom = G₁.src := funext fun h ↦ by simp [Φ.map_src, hBase]
  have h0 : mfderiv IG₂ IM G₂.src (Φ.mapHom (G₁.unit x))
      (mfderiv IG₁ IG₂ Φ.mapHom (G₁.unit x) (Subtype.val v)) = 0 :=
    (mfderiv_comp_apply (G₁.unit x) (G₂.contMDiff_src.mdifferentiableAt (by simp))
      (Φ.contMDiff_mapHom.mdifferentiableAt (by simp)) (Subtype.val v)).symm.trans
      (by rw [hcomp]; exact Subtype.prop v)
  revert h0; generalize hq : Φ.mapHom (G₁.unit x) = y
  rw [hq] at hu; subst hu; exact _root_.id

/-- Fiberwise linear map `G₁.LieFiber x →L[ℝ] G₂.LieFiber x` induced by a base-preserving Lie
groupoid morphism `Φ : G₁.Morphism G₂`. -/
def lieFiberMap (Φ : G₁.Morphism G₂) (hBase : Φ.mapObj = _root_.id) (x : M) :
    G₁.LieFiber x →L[ℝ] G₂.LieFiber x :=
  let castCLM :=
    (tangentSpaceCast IG₂ (Φ.mapHom (G₁.unit x)) (G₂.unit x)).toContinuousLinearEquiv
  ContinuousLinearMap.codRestrict
    (castCLM.toContinuousLinearMap ∘L (mfderiv IG₁ IG₂ Φ.mapHom (G₁.unit x)).comp
      (Submodule.subtypeL (mfderiv IG₁ IM G₁.src (G₁.unit x)).ker))
    (mfderiv IG₂ IM G₂.src (G₂.unit x)).ker
    (mfderiv_src_cast_unit Φ hBase x)

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EG₁] [IM.Boundaryless] [IG₁.Boundaryless]
  [IG₂.Boundaryless] in
@[simp, grind =] theorem lieFiberMap_coe (Φ : G₁.Morphism G₂) (hBase : Φ.mapObj = _root_.id)
    (x : M) (v : G₁.LieFiber x) :
    Subtype.val (Φ.lieFiberMap hBase x v) =
      tangentSpaceCast IG₂ (Φ.mapHom (G₁.unit x)) (G₂.unit x)
        (mfderiv IG₁ IG₂ Φ.mapHom (G₁.unit x) (Subtype.val v)) := by
  rfl

private def lieFiberBundleHom (Φ : G₁.Morphism G₂) (hBase : Φ.mapObj = _root_.id) :
    Cₛ^∞⟮IM; LieModelFiber EG₁ EM →L[ℝ] LieModelFiber EG₂ EM,
      fun x ↦ G₁.LieFiber x →L[ℝ] G₂.LieFiber x⟯ where
  toFun := Φ.lieFiberMap hBase
  contMDiff_toFun := by
    rw [TauCeti.contMDiff_hom_bundle_iff]
    have hlift₁ : ContMDiff (IM.prod 𝓘(ℝ, LieModelFiber EG₁ EM)) IG₁.tangent ∞
        (fun p : TotalSpace (LieModelFiber EG₁ EM) G₁.LieFiber ↦
          (⟨G₁.unit p.proj, Subtype.val p.2⟩ : TangentBundle IG₁ G₀₁)) :=
      (G₁.contMDiff_srcKer_iff
          (b := fun p : TotalSpace (LieModelFiber EG₁ EM) G₁.LieFiber ↦ G₁.unit p.proj)
          (w := fun p : TotalSpace (LieModelFiber EG₁ EM) G₁.LieFiber ↦ p.2)).mp
        (Bundle.Pullback.contMDiff_lift G₁.unitContMDiffMap G₁.contMDiff_unit)
    rw [Bundle.Pullback.contMDiff_iff G₂.unitContMDiffMap G₂.contMDiff_unit]
    refine ⟨contMDiff_proj _, G₂.contMDiff_srcKer_iff.mpr ?_⟩
    refine ((Φ.contMDiff_mapHom.contMDiff_tangentMap le_rfl).comp hlift₁).congr
      (fun (p : TotalSpace (LieModelFiber EG₁ EM) G₁.LieFiber) ↦ ?_)
    have hu : Φ.mapHom (G₁.unit p.proj) = G₂.unit p.proj := by simp [Φ.map_unit, hBase]
    exact tangentBundle_ext (IN := IG₂) hu.symm (tangentSpaceCast_symm_apply (IN := IG₂) hu _).symm

/-- Right-invariant extensions of `s` and `Φ_* s` are `Φ.mapHom`-related everywhere on `G₀₁`. -/
theorem mfderiv_mapHom_rightInvariantSection (Φ : G₁.Morphism G₂)
    (hBase : Φ.mapObj = _root_.id)
    (s : Cₛ^∞⟮IM; LieModelFiber EG₁ EM, G₁.LieFiber⟯)
    (s₂ : Cₛ^∞⟮IM; LieModelFiber EG₂ EM, G₂.LieFiber⟯)
    (hs : ∀ x : M, s₂ x = Φ.lieFiberMap hBase x (s x)) (g : G₀₁) :
    mfderiv IG₁ IG₂ Φ.mapHom g (G₁.rightInvariantSection s g) =
      G₂.rightInvariantSection s₂ (Φ.mapHom g) := by
  have htgt : G₂.tgt (Φ.mapHom g) = G₁.tgt g := by simp [Φ.map_tgt, hBase]
  let p₁ : G₁.ComposablePairs := ⟨(G₁.unit (G₁.tgt g), g), G₁.src_unit (G₁.tgt g)⟩
  let q₂ : G₂.ComposablePairs :=
    ⟨(G₂.unit (G₂.tgt (Φ.mapHom g)), Φ.mapHom g), G₂.src_unit (G₂.tgt (Φ.mapHom g))⟩
  let Φ_comp : G₁.ComposablePairs → G₂.ComposablePairs := fun q ↦
    ⟨(Φ.mapHom q.pair.1, Φ.mapHom q.pair.2), by rw [Φ.map_src, Φ.map_tgt, q.composable]⟩
  have hΦ_comp : ContMDiff (composableModel EG₁ EM) (composableModel EG₂ EM) ∞ Φ_comp :=
    G₂.contMDiff_mk_composablePairs (Φ.contMDiff_mapHom.comp G₁.contMDiff_fst_composablePairs)
      (Φ.contMDiff_mapHom.comp G₁.contMDiff_snd_composablePairs) _
  let uw₁ : G₁.composableTangentSubmodule p₁ :=
    ⟨(Subtype.val (s (G₁.tgt g)), 0), G₁.ker_src_zero_mem_composableTangent p₁ (s (G₁.tgt g))⟩
  let uw₂ : G₂.composableTangentSubmodule q₂ :=
    ⟨(Subtype.val (s₂ (G₂.tgt (Φ.mapHom g))), 0),
      G₂.ker_src_zero_mem_composableTangent q₂ (s₂ (G₂.tgt (Φ.mapHom g)))⟩
  let ξ₁ := (G₁.composableTangentEquiv p₁).symm uw₁
  have htot₁ : (⟨g, G₁.rightInvariantSection s g⟩ : TangentBundle IG₁ G₀₁) =
      _root_.tangentMap (composableModel EG₁ EM) IG₁
        (fun q : G₁.ComposablePairs ↦ G₁.mul q.pair.1 q.pair.2) ⟨p₁, ξ₁⟩ := by
    refine (tangentBundle_ext (IN := IG₁) (G₁.mul_unit_left g).symm
      (G₁.rightInvariantVectorField_def _ _ g)).trans ?_
    change (⟨G₁.mul p₁.pair.1 p₁.pair.2, G₁.mulTangent p₁ uw₁⟩ : TangentBundle IG₁ G₀₁) =
      ⟨G₁.mul p₁.pair.1 p₁.pair.2,
        mfderiv (composableModel EG₁ EM) IG₁
          (fun q : G₁.ComposablePairs ↦ G₁.mul q.pair.1 q.pair.2) p₁ ξ₁⟩
    rw [← G₁.mulTangent_composableTangentEquiv, LinearEquiv.apply_symm_apply]
  have htot₂ : (⟨Φ.mapHom g, G₂.rightInvariantSection s₂ (Φ.mapHom g)⟩ :
      TangentBundle IG₂ G₀₂) =
      _root_.tangentMap (composableModel EG₂ EM) IG₂
        (fun q : G₂.ComposablePairs ↦ G₂.mul q.pair.1 q.pair.2)
        ⟨q₂, (G₂.composableTangentEquiv q₂).symm uw₂⟩ := by
    refine (tangentBundle_ext (IN := IG₂) (G₂.mul_unit_left (Φ.mapHom g)).symm
      (G₂.rightInvariantVectorField_def _ _ (Φ.mapHom g))).trans ?_
    change (⟨G₂.mul q₂.pair.1 q₂.pair.2, G₂.mulTangent q₂ uw₂⟩ : TangentBundle IG₂ G₀₂) =
      ⟨G₂.mul q₂.pair.1 q₂.pair.2,
        mfderiv (composableModel EG₂ EM) IG₂
          (fun q : G₂.ComposablePairs ↦ G₂.mul q.pair.1 q.pair.2) q₂
          ((G₂.composableTangentEquiv q₂).symm uw₂)⟩
    rw [← G₂.mulTangent_composableTangentEquiv, LinearEquiv.apply_symm_apply]
  apply TotalSpace.mk_inj.mp
  change _root_.tangentMap IG₁ IG₂ Φ.mapHom ⟨g, G₁.rightInvariantSection s g⟩ =
    ⟨Φ.mapHom g, G₂.rightInvariantSection s₂ (Φ.mapHom g)⟩
  rw [htot₁, htot₂]
  have hchain : _root_.tangentMap IG₁ IG₂ Φ.mapHom
      (_root_.tangentMap (composableModel EG₁ EM) IG₁
        (fun q : G₁.ComposablePairs ↦ G₁.mul q.pair.1 q.pair.2) ⟨p₁, ξ₁⟩) =
      _root_.tangentMap (composableModel EG₂ EM) IG₂
        (fun q : G₂.ComposablePairs ↦ G₂.mul q.pair.1 q.pair.2)
        (_root_.tangentMap (composableModel EG₁ EM) (composableModel EG₂ EM) Φ_comp ⟨p₁, ξ₁⟩) := by
    refine (congrFun (tangentMap_comp (Φ.contMDiff_mapHom.mdifferentiable (by simp))
      (G₁.contMDiff_mul_composablePairs.mdifferentiable (by simp))) ⟨p₁, ξ₁⟩).symm.trans ?_
    rw [show Φ.mapHom ∘ (fun q : G₁.ComposablePairs ↦ G₁.mul q.pair.1 q.pair.2) =
        (fun q : G₂.ComposablePairs ↦ G₂.mul q.pair.1 q.pair.2) ∘ Φ_comp from
      funext fun q ↦ Φ.map_mul q.composable]
    exact congrFun (tangentMap_comp (G₂.contMDiff_mul_composablePairs.mdifferentiable (by simp))
      (hΦ_comp.mdifferentiable (by simp))) ⟨p₁, ξ₁⟩
  rw [hchain]
  let z₁ : TangentBundle (composableModel EG₂ EM) G₂.ComposablePairs :=
    _root_.tangentMap (composableModel EG₁ EM) (composableModel EG₂ EM) Φ_comp ⟨p₁, ξ₁⟩
  have hu : Φ.mapHom p₁.pair.1 = G₂.unit (G₂.tgt (Φ.mapHom g)) := by
    change Φ.mapHom (G₁.unit (G₁.tgt g)) = _; rw [Φ.map_unit, hBase, _root_.id_eq, htgt]
  have hfst₁ : _root_.tangentMap (composableModel EG₂ EM) IG₂
      (fun q : G₂.ComposablePairs ↦ q.pair.1) z₁ =
      ⟨Φ.mapHom p₁.pair.1,
        mfderiv IG₁ IG₂ Φ.mapHom p₁.pair.1 (Subtype.val (s (G₁.tgt g)))⟩ := by
    rw [← Function.comp_apply (f := _root_.tangentMap _ _ _) (g := _root_.tangentMap _ _ _),
      ← tangentMap_comp (G₂.contMDiff_fst_composablePairs.mdifferentiable (by simp))
        (hΦ_comp.mdifferentiable (by simp)),
      show (fun q : G₂.ComposablePairs ↦ q.pair.1) ∘ Φ_comp =
        Φ.mapHom ∘ (fun q : G₁.ComposablePairs ↦ q.pair.1) from rfl,
      tangentMap_comp (Φ.contMDiff_mapHom.mdifferentiable (by simp))
        (G₁.contMDiff_fst_composablePairs.mdifferentiable (by simp)), Function.comp_apply]
    exact TotalSpace.mk_inj.mpr (by
      change mfderiv IG₁ IG₂ Φ.mapHom p₁.pair.1
        (mfderiv _ IG₁ (fun q : G₁.ComposablePairs ↦ q.pair.1) p₁ ξ₁) = _
      rw [G₁.mfderiv_fst_composableTangentEquiv_symm p₁ uw₁])
  have hfst₂ : _root_.tangentMap (composableModel EG₂ EM) IG₂
      (fun q : G₂.ComposablePairs ↦ q.pair.1)
      ⟨q₂, (G₂.composableTangentEquiv q₂).symm uw₂⟩ =
      ⟨q₂.pair.1, Subtype.val (s₂ (G₂.tgt (Φ.mapHom g)))⟩ :=
    TotalSpace.mk_inj.mpr (G₂.mfderiv_fst_composableTangentEquiv_symm q₂ uw₂)
  have hfst : _root_.tangentMap (composableModel EG₂ EM) IG₂
      (fun q : G₂.ComposablePairs ↦ q.pair.1) z₁ =
      _root_.tangentMap (composableModel EG₂ EM) IG₂
        (fun q : G₂.ComposablePairs ↦ q.pair.1)
        ⟨q₂, (G₂.composableTangentEquiv q₂).symm uw₂⟩ := by
    refine hfst₁.trans (Eq.trans ?_ hfst₂.symm)
    refine tangentBundle_ext (IN := IG₂) hu ?_
    rw [hs (G₂.tgt (Φ.mapHom g)), lieFiberMap_coe]
    revert hu; generalize hy₂ : G₂.tgt (Φ.mapHom g) = y₂
    rw [hy₂] at htgt; subst htgt; exact fun _ ↦ rfl
  have hsnd₁ : _root_.tangentMap (composableModel EG₂ EM) IG₂
      (fun q : G₂.ComposablePairs ↦ q.pair.2) z₁ = ⟨Φ.mapHom g, 0⟩ := by
    rw [← Function.comp_apply (f := _root_.tangentMap _ _ _) (g := _root_.tangentMap _ _ _),
      ← tangentMap_comp (G₂.contMDiff_snd_composablePairs.mdifferentiable (by simp))
        (hΦ_comp.mdifferentiable (by simp)),
      show (fun q : G₂.ComposablePairs ↦ q.pair.2) ∘ Φ_comp =
        Φ.mapHom ∘ (fun q : G₁.ComposablePairs ↦ q.pair.2) from rfl,
      tangentMap_comp (Φ.contMDiff_mapHom.mdifferentiable (by simp))
        (G₁.contMDiff_snd_composablePairs.mdifferentiable (by simp)), Function.comp_apply]
    exact TotalSpace.mk_inj.mpr (by
      change mfderiv IG₁ IG₂ Φ.mapHom p₁.pair.2
        (mfderiv _ IG₁ (fun q : G₁.ComposablePairs ↦ q.pair.2) p₁ ξ₁) = 0
      rw [G₁.mfderiv_snd_composableTangentEquiv_symm p₁ uw₁, map_zero])
  have hsnd₂ : _root_.tangentMap (composableModel EG₂ EM) IG₂
      (fun q : G₂.ComposablePairs ↦ q.pair.2)
      ⟨q₂, (G₂.composableTangentEquiv q₂).symm uw₂⟩ = ⟨Φ.mapHom g, 0⟩ :=
    TotalSpace.mk_inj.mpr (G₂.mfderiv_snd_composableTangentEquiv_symm q₂ uw₂)
  have hsnd : _root_.tangentMap (composableModel EG₂ EM) IG₂
      (fun q : G₂.ComposablePairs ↦ q.pair.2) z₁ =
      _root_.tangentMap (composableModel EG₂ EM) IG₂
        (fun q : G₂.ComposablePairs ↦ q.pair.2)
        ⟨q₂, (G₂.composableTangentEquiv q₂).symm uw₂⟩ :=
    hsnd₁.trans hsnd₂.symm
  have hzeq : z₁ = ⟨q₂, (G₂.composableTangentEquiv q₂).symm uw₂⟩ := by
    rcases hz₁_eq : z₁ with ⟨r₁, η₁⟩
    have hp : r₁ = q₂ := ComposablePairs.ext (Prod.ext
      ((congrArg TotalSpace.proj (hz₁_eq ▸ hfst₁)).trans hu)
      (congrArg TotalSpace.proj (hz₁_eq ▸ hsnd₁)))
    subst hp
    refine TotalSpace.mk_inj.mpr ((G₂.composableTangentEquiv q₂).injective
      (Subtype.ext (Prod.ext ?_ ?_)))
    · rw [G₂.composableTangentEquiv_fst, G₂.composableTangentEquiv_fst]
      exact TotalSpace.mk_inj.mp (hz₁_eq ▸ hfst)
    · rw [G₂.composableTangentEquiv_snd, G₂.composableTangentEquiv_snd]
      exact TotalSpace.mk_inj.mp (hz₁_eq ▸ hsnd)
  exact congrArg (_root_.tangentMap (composableModel EG₂ EM) IG₂
    (fun q : G₂.ComposablePairs ↦ G₂.mul q.pair.1 q.pair.2)) hzeq

/-- Induced Lie algebroid morphism `G₁.toLieAlgebroid → G₂.toLieAlgebroid` associated with a
base-preserving Lie groupoid morphism `Φ : G₁.Morphism G₂` (`Φ.mapObj = id`). -/
def toLieAlgebroidHom (Φ : G₁.Morphism G₂) (hBase : Φ.mapObj = _root_.id) :
    G₁.toLieAlgebroid.Hom G₂.toLieAlgebroid where
  toBundleHom := lieFiberBundleHom Φ hBase
  anchor_comp x v := by
    simp only [lieFiberBundleHom, ContMDiffSection.coeFn_mk, toLieAlgebroid_anchor_apply]
    have hu : Φ.mapHom (G₁.unit x) = G₂.unit x := by simp [Φ.map_unit, hBase]
    have htgt : G₂.tgt ∘ Φ.mapHom = G₁.tgt := funext fun g ↦ by simp [Φ.map_tgt, hBase]
    refine tangentBundle_snd_eq ?_
    have h₁ : (⟨x, tangentSpaceCast IM (G₂.tgt (G₂.unit x)) x (mfderiv IG₂ IM G₂.tgt
          (G₂.unit x) (Subtype.val (Φ.lieFiberMap hBase x v)))⟩ : TangentBundle IM M) =
          _root_.tangentMap IG₂ IM G₂.tgt
            (_root_.tangentMap IG₁ IG₂ Φ.mapHom ⟨G₁.unit x, Subtype.val v⟩) :=
        (tangentBundle_ext (IN := IM) (G₂.tgt_unit x).symm rfl).trans
          (congrArg (_root_.tangentMap IG₂ IM G₂.tgt) (tangentBundle_ext (IN := IG₂) hu.symm
            (tangentSpaceCast_symm_apply (IN := IG₂) hu _).symm))
    have h₂ : (⟨x, tangentSpaceCast IM (G₁.tgt (G₁.unit x)) x (mfderiv IG₁ IM G₁.tgt
          (G₁.unit x) (Subtype.val v))⟩ : TangentBundle IM M) =
          _root_.tangentMap IG₁ IM G₁.tgt ⟨G₁.unit x, Subtype.val v⟩ :=
        tangentBundle_ext (IN := IM) (G₁.tgt_unit x).symm rfl
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [← htgt]
    exact (congrFun (tangentMap_comp (G₂.contMDiff_tgt.mdifferentiable (by simp))
      (Φ.contMDiff_mapHom.mdifferentiable (by simp))) ⟨G₁.unit x, Subtype.val v⟩).symm
  map_bracket_apply a b x := Subtype.ext <| by
    have : IsManifold IG₁ (minSmoothness ℝ 2) G₀₁ := .of_le (n := ∞) (by simp)
    have : IsManifold IG₂ (minSmoothness ℝ 2) G₀₂ := .of_le (n := ∞) (by simp)
    let a₂ : Cₛ^∞⟮IM; LieModelFiber EG₂ EM, G₂.LieFiber⟯ :=
      ⟨fun y ↦ Φ.lieFiberMap hBase y (a y),
        (lieFiberBundleHom Φ hBase).contMDiff.clm_bundle_apply a.contMDiff⟩
    let b₂ : Cₛ^∞⟮IM; LieModelFiber EG₂ EM, G₂.LieFiber⟯ :=
      ⟨fun y ↦ Φ.lieFiberMap hBase y (b y),
        (lieFiberBundleHom Φ hBase).contMDiff.clm_bundle_apply b.contMDiff⟩
    change Subtype.val (Φ.lieFiberMap hBase x (G₁.toLieAlgebroid.bracket a b x)) =
      Subtype.val (G₂.toLieAlgebroid.bracket a₂ b₂ x)
    rw [lieFiberMap_coe, toLieAlgebroid_bracket_coe, toLieAlgebroid_bracket_coe,
      TauCeti.mfderiv_mlieBracket_of_eventually_related (y := G₁.unit x)
        Φ.contMDiff_mapHom.contMDiffAt (by simp)
        ((G₁.rightInvariantSection a).contMDiff.mdifferentiableAt (by simp))
        ((G₁.rightInvariantSection b).contMDiff.mdifferentiableAt (by simp))
        ((G₂.rightInvariantSection a₂).contMDiff.mdifferentiableAt (by simp))
        ((G₂.rightInvariantSection b₂).contMDiff.mdifferentiableAt (by simp))
        (Filter.Eventually.of_forall
          (mfderiv_mapHom_rightInvariantSection Φ hBase a a₂ (fun _ ↦ rfl)))
        (Filter.Eventually.of_forall
          (mfderiv_mapHom_rightInvariantSection Φ hBase b b₂ (fun _ ↦ rfl)))]
    have hu : Φ.mapHom (G₁.unit x) = G₂.unit x := by simp [Φ.map_unit, hBase]
    let f : ∀ z : G₀₂, TangentSpace IG₂ z :=
      mlieBracket IG₂ (G₂.rightInvariantSection a₂) (G₂.rightInvariantSection b₂)
    change tangentSpaceCast IG₂ (Φ.mapHom (G₁.unit x)) (G₂.unit x)
        (f (Φ.mapHom (G₁.unit x))) = f (G₂.unit x)
    generalize hq : Φ.mapHom (G₁.unit x) = y
    rw [hq] at hu; subst hu; rfl

@[simp] theorem toLieAlgebroidHom_toBundleHom_coe (Φ : G₁.Morphism G₂)
    (hBase : Φ.mapObj = _root_.id) (x : M) (v : G₁.LieFiber x) :
    Subtype.val ((Φ.toLieAlgebroidHom hBase).toBundleHom x v) =
      tangentSpaceCast IG₂ (Φ.mapHom (G₁.unit x)) (G₂.unit x)
        (mfderiv IG₁ IG₂ Φ.mapHom (G₁.unit x) (Subtype.val v)) := by
  rfl

/-- Differentiation preserves identity morphisms: `(Morphism.id G₁).toLieAlgebroidHom` is the
identity Lie algebroid morphism. -/
@[simp] theorem toLieAlgebroidHom_id
    (hId : (Morphism.id G₁).mapObj = _root_.id := funext (Morphism.id_mapObj G₁)) :
    (Morphism.id G₁).toLieAlgebroidHom hId =
      TauCeti.LieAlgebroid.Hom.id G₁.toLieAlgebroid := by
  ext x v; apply Subtype.ext
  rw [toLieAlgebroidHom_toBundleHom_coe, TauCeti.LieAlgebroid.Hom.id_toBundleHom_apply]
  have hid : (Morphism.id G₁).mapHom = _root_.id := funext (Morphism.id_mapHom G₁)
  have hu : (Morphism.id G₁).mapHom (G₁.unit x) = G₁.unit x := Morphism.id_mapHom G₁ (G₁.unit x)
  refine (tangentSpaceCast_eq_cast hu _).trans ?_
  revert hu; rw [hid]; intro hu
  rw [mfderiv_id]; rfl

/-- Differentiation preserves composition of base-preserving Lie groupoid morphisms. -/
theorem toLieAlgebroidHom_comp (Ψ : G₂.Morphism G₃) (Φ : G₁.Morphism G₂)
    (hΨ : Ψ.mapObj = _root_.id) (hΦ : Φ.mapObj = _root_.id)
    (hComp : (Ψ.comp Φ).mapObj = _root_.id := by simp [Morphism.comp_mapObj, hΨ, hΦ]) :
    (Ψ.comp Φ).toLieAlgebroidHom hComp =
      (Ψ.toLieAlgebroidHom hΨ).comp (Φ.toLieAlgebroidHom hΦ) := by
  ext x v; apply Subtype.ext
  rw [toLieAlgebroidHom_toBundleHom_coe, TauCeti.LieAlgebroid.Hom.comp_toBundleHom_apply,
    toLieAlgebroidHom_toBundleHom_coe, toLieAlgebroidHom_toBundleHom_coe]
  refine tangentBundle_snd_eq ?_
  have hu₁ : Φ.mapHom (G₁.unit x) = G₂.unit x := by simp [Φ.map_unit, hΦ]
  have hu₂ : Ψ.mapHom (G₂.unit x) = G₃.unit x := by simp [Ψ.map_unit, hΨ]
  have hu₁₂ : (Ψ.comp Φ).mapHom (G₁.unit x) = G₃.unit x := by
    simp [Morphism.comp_mapHom, hu₁, hu₂]
  have hcomp : (Ψ.comp Φ).mapHom = Ψ.mapHom ∘ Φ.mapHom := funext (Morphism.comp_mapHom Ψ Φ)
  have hL : (⟨G₃.unit x, tangentSpaceCast IG₃ ((Ψ.comp Φ).mapHom (G₁.unit x)) (G₃.unit x)
      (mfderiv IG₁ IG₃ (Ψ.comp Φ).mapHom (G₁.unit x) (Subtype.val v))⟩ :
      TangentBundle IG₃ G₀₃) =
      _root_.tangentMap IG₁ IG₃ (Ψ.comp Φ).mapHom ⟨G₁.unit x, Subtype.val v⟩ :=
    tangentBundle_ext (IN := IG₃) hu₁₂.symm
      (tangentSpaceCast_symm_apply (IN := IG₃) hu₁₂ _).symm
  have hM : (⟨G₂.unit x, tangentSpaceCast IG₂ (Φ.mapHom (G₁.unit x)) (G₂.unit x)
      (mfderiv IG₁ IG₂ Φ.mapHom (G₁.unit x) (Subtype.val v))⟩ : TangentBundle IG₂ G₀₂) =
      _root_.tangentMap IG₁ IG₂ Φ.mapHom ⟨G₁.unit x, Subtype.val v⟩ :=
    tangentBundle_ext (IN := IG₂) hu₁.symm
      (tangentSpaceCast_symm_apply (IN := IG₂) hu₁ _).symm
  have hR : (⟨G₃.unit x, tangentSpaceCast IG₃ (Ψ.mapHom (G₂.unit x)) (G₃.unit x)
      (mfderiv IG₂ IG₃ Ψ.mapHom (G₂.unit x)
        (tangentSpaceCast IG₂ (Φ.mapHom (G₁.unit x)) (G₂.unit x)
          (mfderiv IG₁ IG₂ Φ.mapHom (G₁.unit x) (Subtype.val v))))⟩ :
      TangentBundle IG₃ G₀₃) =
      _root_.tangentMap IG₂ IG₃ Ψ.mapHom ⟨G₂.unit x, _⟩ :=
    tangentBundle_ext (IN := IG₃) hu₂.symm
      (tangentSpaceCast_symm_apply (IN := IG₃) hu₂ _).symm
  refine hL.trans ?_
  rw [hcomp]
  exact (congrFun (tangentMap_comp (Ψ.contMDiff_mapHom.mdifferentiable (by simp))
    (Φ.contMDiff_mapHom.mdifferentiable (by simp))) ⟨G₁.unit x, Subtype.val v⟩).trans
    ((congrArg (_root_.tangentMap IG₂ IG₃ Ψ.mapHom) hM.symm).trans hR.symm)

end Functoriality

end Morphism

/-! #### Canonical identifications: Pair groupoid `≃ TM` and delooping of Lie groups -/

section CanonicalIdentifications

variable {EM HM : Type u}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) [IM.Boundaryless]
  (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- Canonical Lie algebroid morphism `(LieGroupoid.pair IM M).toLieAlgebroid →
TauCeti.LieAlgebroid.tangent IM M` induced by the target projection `Prod.snd`. -/
def pairToTangentHom :
    (pair IM M).toLieAlgebroid.Hom (TauCeti.LieAlgebroid.tangent IM M) where
  toBundleHom := (pair IM M).toLieAlgebroid.anchor
  anchor_comp x _ := TauCeti.LieAlgebroid.tangent_anchor_apply x _
  map_bracket_apply a b x := by
    have : IsManifold (IM.prod IM) (minSmoothness ℝ 2) (M × M) := .of_le (n := ∞) (by simp)
    have : IsManifold IM (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
    rw [TauCeti.LieAlgebroid.tangent_bracket_apply, toLieAlgebroid_anchor_apply,
      toLieAlgebroid_bracket_coe]
    have haF : ⇑((pair IM M).toLieAlgebroid.anchorField a) =
        fun y ↦ (pair IM M).toLieAlgebroid.anchor y (a y) :=
      funext ((pair IM M).toLieAlgebroid.anchorField_apply a)
    have hbF : ⇑((pair IM M).toLieAlgebroid.anchorField b) =
        fun y ↦ (pair IM M).toLieAlgebroid.anchor y (b y) :=
      funext ((pair IM M).toLieAlgebroid.anchorField_apply b)
    change mfderiv (IM.prod IM) IM (pair IM M).tgt ((pair IM M).unit x)
        (mlieBracket (IM.prod IM) ((pair IM M).rightInvariantSection a)
          ((pair IM M).rightInvariantSection b) ((pair IM M).unit x)) =
      mlieBracket IM (fun y ↦ (pair IM M).toLieAlgebroid.anchor y (a y))
        (fun y ↦ (pair IM M).toLieAlgebroid.anchor y (b y)) x
    rw [← haF, ← hbF]
    exact TauCeti.mfderiv_mlieBracket_of_eventually_related
      (pair IM M).contMDiff_tgt.contMDiffAt (by simp)
      (((pair IM M).rightInvariantSection a).contMDiff.mdifferentiableAt (by simp))
      (((pair IM M).rightInvariantSection b).contMDiff.mdifferentiableAt (by simp))
      (((pair IM M).toLieAlgebroid.anchorField a).contMDiff.mdifferentiableAt (by simp))
      (((pair IM M).toLieAlgebroid.anchorField b).contMDiff.mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun p ↦
        ((pair IM M).mfderiv_tgt_rightInvariantSection a p).trans
          (((pair IM M).toLieAlgebroid.anchorField_apply a _).symm))
      (Filter.Eventually.of_forall fun p ↦
        ((pair IM M).mfderiv_tgt_rightInvariantSection b p).trans
          (((pair IM M).toLieAlgebroid.anchorField_apply b _).symm))

@[simp] theorem pairToTangentHom_toBundleHom_apply (x : M) (v : (pair IM M).LieFiber x) :
    (pairToTangentHom IM M).toBundleHom x v =
      mfderiv (IM.prod IM) IM Prod.snd (x, x) (Subtype.val v) :=
  tangentSpaceCast_eq_cast rfl _

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] in
private theorem mfderiv_snd_inr_pair (x y : M) (v : TangentSpace IM y) :
    mfderiv (IM.prod IM) IM Prod.snd (x, y)
      (mfderiv IM (IM.prod IM) (fun z ↦ (x, z)) y v) = v := by
  have hinr : ContMDiff IM (IM.prod IM) ∞ (fun z ↦ (x, z)) :=
    (contMDiff_const (I := IM) (M := M) (E' := EM) (H' := HM) (I' := IM) (M' := M) (n := ∞)
      (c := x)).prodMk (contMDiff_id (I := IM) (M := M) (n := ∞))
  exact (mfderiv_comp_apply y
    ((contMDiff_snd (I := IM) (J := IM) (M := M) (N := M) (n := ∞)).mdifferentiableAt (by simp))
    (hinr.mdifferentiableAt (by simp)) v).symm.trans
    (by change mfderiv IM IM _root_.id y v = v; rw [mfderiv_id]; rfl)

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M] in
private theorem mfderiv_fst_inr_pair (x y : M) (v : TangentSpace IM y) :
    mfderiv (IM.prod IM) IM Prod.fst (x, y)
      (mfderiv IM (IM.prod IM) (fun z ↦ (x, z)) y v) = 0 := by
  have hinr : ContMDiff IM (IM.prod IM) ∞ (fun z ↦ (x, z)) :=
    (contMDiff_const (I := IM) (M := M) (E' := EM) (H' := HM) (I' := IM) (M' := M) (n := ∞)
      (c := x)).prodMk (contMDiff_id (I := IM) (M := M) (n := ∞))
  exact (mfderiv_comp_apply y
    ((contMDiff_fst (I := IM) (J := IM) (M := M) (N := M) (n := ∞)).mdifferentiableAt (by simp))
    (hinr.mdifferentiableAt (by simp)) v).symm.trans
    (by change mfderiv IM IM (fun _ : M ↦ x) y v = 0; rw [mfderiv_const]; rfl)

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] in
private theorem mfderiv_fst_inr_pair_cast (x : M) (v : TangentSpace IM x) :
    mfderiv (IM.prod IM) IM (pair IM M).src ((pair IM M).unit x)
      (tangentSpaceCast (IM.prod IM) (x, x) ((pair IM M).unit x)
        (mfderiv IM (IM.prod IM) (fun y ↦ (x, y)) x v)) = 0 := by
  have h0 := mfderiv_fst_inr_pair IM M x x v
  have hu : ((pair IM M).unit x : M × M) = (x, x) := pair_unit IM M x
  change mfderiv (IM.prod IM) IM Prod.fst ((pair IM M).unit x)
    (tangentSpaceCast (IM.prod IM) (x, x) ((pair IM M).unit x)
      (mfderiv IM (IM.prod IM) (fun y ↦ (x, y)) x v)) = 0
  generalize hp : ((pair IM M).unit x : M × M) = q
  rw [hp] at hu; subst hu; exact h0

private def tangentToPairBundleMap :
    Cₛ^∞⟮IM; EM →L[ℝ] LieModelFiber (EM × EM) EM,
      fun x : M ↦ TangentSpace IM x →L[ℝ] (pair IM M).LieFiber x⟯ where
  toFun x := ContinuousLinearMap.codRestrict
    (((tangentSpaceCast (IM.prod IM) (x, x) ((pair IM M).unit x)).toContinuousLinearEquiv
      : TangentSpace (IM.prod IM) (x, x) →L[ℝ] TangentSpace (IM.prod IM) ((pair IM M).unit x)) ∘L
      mfderiv IM (IM.prod IM) (fun y ↦ (x, y)) x)
    (mfderiv (IM.prod IM) IM (pair IM M).src ((pair IM M).unit x)).ker
    (fun v ↦ LinearMap.mem_ker.mpr (mfderiv_fst_inr_pair_cast IM M x v))
  contMDiff_toFun := by
    refine (TauCeti.contMDiff_hom_bundle_iff (IB := IM)
      (E₁ := TangentSpace IM) (E₂ := (pair IM M).LieFiber) (n := ∞) _).mpr ?_
    rw [Bundle.Pullback.contMDiff_iff (pair IM M).unitContMDiffMap (pair IM M).contMDiff_unit]
    refine ⟨contMDiff_proj _, (pair IM M).contMDiff_srcKer_iff.mpr ?_⟩
    let Eprod : TangentBundle (IM.prod IM) (M × M) ≃ₘ^∞⟮(IM.prod IM).tangent,
        IM.tangent.prod IM.tangent⟯ TangentBundle IM M × TangentBundle IM M :=
      { toEquiv := equivTangentBundleProd IM M IM M
        contMDiff_toFun := contMDiff_equivTangentBundleProd
        contMDiff_invFun := contMDiff_equivTangentBundleProd_symm }
    have hE : ContMDiff IM.tangent (IM.tangent.prod IM.tangent) ∞
        (fun p : TangentBundle IM M ↦ ((⟨p.proj, 0⟩ : TangentBundle IM M), p)) :=
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace IM)).comp
        (Bundle.contMDiff_proj (TangentSpace IM))).prodMk contMDiff_id
    refine (Eprod.symm.contMDiff.comp hE).congr fun p ↦ ?_
    refine (tangentBundle_ext (IN := IM.prod IM) (pair_unit IM M p.proj) rfl).trans
      (Eprod.injective ?_)
    refine Eq.trans ?_ (Eprod.apply_symm_apply (⟨p.proj, 0⟩, p)).symm
    change equivTangentBundleProd IM M IM M
        (_root_.tangentMap IM (IM.prod IM) (fun y ↦ (p.proj, y)) p) =
      ((⟨p.proj, 0⟩ : TangentBundle IM M), p)
    rw [equivTangentBundleProd_eq_tangentMap_prod_tangentMap]
    exact Prod.ext
      (TotalSpace.mk_inj.mpr (mfderiv_fst_inr_pair IM M p.proj p.proj p.2))
      (TotalSpace.mk_inj.mpr (mfderiv_snd_inr_pair IM M p.proj p.proj p.2))

omit [IM.Boundaryless] in
@[simp] private theorem tangentToPairBundleMap_coe (x : M) (v : TangentSpace IM x) :
    Subtype.val (tangentToPairBundleMap IM M x v) =
      tangentSpaceCast (IM.prod IM) (x, x) ((pair IM M).unit x)
        (mfderiv IM (IM.prod IM) (fun y ↦ (x, y)) x v) := by
  rfl

omit [IM.Boundaryless] in
private theorem tangentToPairBundleMap_unit_eq (x : M) (v : TangentSpace IM x) :
    (⟨(pair IM M).unit x, Subtype.val (tangentToPairBundleMap IM M x v)⟩ :
        TangentBundle (IM.prod IM) (M × M)) =
      ⟨(x, x), mfderiv IM (IM.prod IM) (fun y ↦ (x, y)) x v⟩ :=
  tangentBundle_ext (IN := IM.prod IM) (pair_unit IM M x) rfl

private theorem rightInvariantSection_tangentToPair
    (X : Cₛ^∞⟮IM; EM, (TangentSpace IM : M → Type _)⟯) (p : M × M) :
    (pair IM M).rightInvariantSection
        ⟨fun y ↦ tangentToPairBundleMap IM M y (X y),
          (tangentToPairBundleMap IM M).contMDiff.clm_bundle_apply X.contMDiff⟩ p =
      mfderiv IM (IM.prod IM) (fun y ↦ (p.1, y)) p.2 (X p.2) := by
  let sX : Cₛ^∞⟮IM; LieModelFiber (EM × EM) EM, (pair IM M).LieFiber⟯ :=
    ⟨fun y ↦ tangentToPairBundleMap IM M y (X y),
      (tangentToPairBundleMap IM M).contMDiff.clm_bundle_apply X.contMDiff⟩
  apply TotalSpace.mk_inj.mp; apply (equivTangentBundleProd IM M IM M).injective
  rw [equivTangentBundleProd_eq_tangentMap_prod_tangentMap]; dsimp only
  have ht : (⟨p.2, (pair IM M).toLieAlgebroid.anchor p.2 (sX p.2)⟩ : TangentBundle IM M) =
      ⟨p.2, X p.2⟩ := by
    have h₁ : (⟨p.2, (pair IM M).toLieAlgebroid.anchor p.2 (sX p.2)⟩ : TangentBundle IM M) =
        _root_.tangentMap (IM.prod IM) IM (pair IM M).tgt
          ⟨(pair IM M).unit p.2, Subtype.val (sX p.2)⟩ :=
      tangentBundle_ext (IN := IM) ((pair IM M).tgt_unit p.2).symm rfl
    rw [h₁]
    change _root_.tangentMap (IM.prod IM) IM Prod.snd
      ⟨(pair IM M).unit p.2, Subtype.val (tangentToPairBundleMap IM M p.2 (X p.2))⟩ =
      ⟨p.2, X p.2⟩
    rw [tangentToPairBundleMap_unit_eq IM M p.2 (X p.2)]
    exact TotalSpace.mk_inj.mpr (mfderiv_snd_inr_pair IM M p.2 p.2 (X p.2))
  have ht₂ : (⟨p.2, (pair IM M).toLieAlgebroid.anchor p.2 (sX p.2)⟩ : TangentBundle IM M) =
      ⟨p.2, mfderiv (IM.prod IM) IM (pair IM M).tgt ((pair IM M).unit p.2)
        (Subtype.val (sX p.2))⟩ :=
    tangentBundle_ext (IN := IM) ((pair IM M).tgt_unit p.2).symm rfl
  have hsnd_val : mfderiv (IM.prod IM) IM (pair IM M).tgt ((pair IM M).unit p.2)
      (Subtype.val (sX p.2)) = X p.2 :=
    tangentBundle_snd_eq ((ht₂.symm.trans ht).trans
      (tangentBundle_ext (IN := IM) ((pair IM M).tgt_unit p.2) rfl))
  have hsnd_pair : (⟨(pair IM M).tgt p,
        mfderiv (IM.prod IM) IM (pair IM M).tgt p ((pair IM M).rightInvariantSection sX p)⟩ :
        TangentBundle IM M) =
      ⟨p.2, X p.2⟩ := by
    refine (tangentBundle_ext (IN := IM) rfl
      ((pair IM M).mfderiv_tgt_rightInvariantSection sX p)).trans ?_
    change (⟨p.2, tangentSpaceCast IM ((pair IM M).tgt ((pair IM M).unit p.2)) p.2
      (mfderiv (IM.prod IM) IM (pair IM M).tgt ((pair IM M).unit p.2)
        (Subtype.val (sX p.2)))⟩ : TangentBundle IM M) = ⟨p.2, X p.2⟩
    have htu : (pair IM M).tgt ((pair IM M).unit p.2) = p.2 := (pair IM M).tgt_unit p.2
    rw [hsnd_val]
    exact tangentBundle_ext (IN := IM) rfl
      (by generalize (pair IM M).tgt ((pair IM M).unit p.2) = q at htu ⊢; subst htu; rfl)
  exact Prod.ext
    (TotalSpace.mk_inj.mpr (((pair IM M).mfderiv_src_rightInvariantSection sX p).trans
      (mfderiv_fst_inr_pair IM M p.1 p.2 (X p.2)).symm))
    (TotalSpace.mk_inj.mpr ((tangentBundle_snd_eq hsnd_pair).trans
      (mfderiv_snd_inr_pair IM M p.1 p.2 (X p.2)).symm))

/-- Inverse Lie algebroid morphism `TauCeti.LieAlgebroid.tangent IM M →
(LieGroupoid.pair IM M).toLieAlgebroid` embedding `T_x M` into `ker(d fst)_{(x, x)}`. -/
def tangentToPairHom :
    (TauCeti.LieAlgebroid.tangent IM M).Hom (pair IM M).toLieAlgebroid where
  toBundleHom := tangentToPairBundleMap IM M
  anchor_comp x v := by
    rw [TauCeti.LieAlgebroid.tangent_anchor_apply, toLieAlgebroid_anchor_apply]
    refine tangentBundle_snd_eq ?_
    have h₁ : (⟨x, tangentSpaceCast IM ((pair IM M).tgt ((pair IM M).unit x)) x
        (mfderiv (IM.prod IM) IM (pair IM M).tgt ((pair IM M).unit x)
          (Subtype.val (tangentToPairBundleMap IM M x v)))⟩ : TangentBundle IM M) =
        _root_.tangentMap (IM.prod IM) IM (pair IM M).tgt
          ⟨(pair IM M).unit x, Subtype.val (tangentToPairBundleMap IM M x v)⟩ :=
      tangentBundle_ext (IN := IM) ((pair IM M).tgt_unit x).symm rfl
    rw [h₁]
    change _root_.tangentMap (IM.prod IM) IM Prod.snd
      ⟨(pair IM M).unit x, Subtype.val (tangentToPairBundleMap IM M x v)⟩ = ⟨x, v⟩
    rw [tangentToPairBundleMap_unit_eq IM M x v]
    exact TotalSpace.mk_inj.mpr (mfderiv_snd_inr_pair IM M x x v)
  map_bracket_apply X Y x := Subtype.ext <| by
    have : IsManifold (IM.prod IM) (minSmoothness ℝ 2) (M × M) := .of_le (n := ∞) (by simp)
    have : IsManifold IM (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
    let sX : Cₛ^∞⟮IM; LieModelFiber (EM × EM) EM, (pair IM M).LieFiber⟯ :=
      ⟨fun y ↦ tangentToPairBundleMap IM M y (X y),
        (tangentToPairBundleMap IM M).contMDiff.clm_bundle_apply X.contMDiff⟩
    let sY : Cₛ^∞⟮IM; LieModelFiber (EM × EM) EM, (pair IM M).LieFiber⟯ :=
      ⟨fun y ↦ tangentToPairBundleMap IM M y (Y y),
        (tangentToPairBundleMap IM M).contMDiff.clm_bundle_apply Y.contMDiff⟩
    rw [TauCeti.LieAlgebroid.tangent_bracket_apply, toLieAlgebroid_bracket_coe]
    have htot₁ : (⟨(pair IM M).unit x, Subtype.val (tangentToPairBundleMap IM M x
        (mlieBracket IM X Y x))⟩ : TangentBundle (IM.prod IM) (M × M)) =
        ⟨(x, x), mfderiv IM (IM.prod IM) (fun y ↦ (x, y)) x (mlieBracket IM X Y x)⟩ :=
      tangentToPairBundleMap_unit_eq IM M x (mlieBracket IM X Y x)
    have htot₂ : (⟨(pair IM M).unit x, mlieBracket (IM.prod IM)
        ((pair IM M).rightInvariantSection sX) ((pair IM M).rightInvariantSection sY)
        ((pair IM M).unit x)⟩ : TangentBundle (IM.prod IM) (M × M)) =
        ⟨(x, x), mlieBracket (IM.prod IM) ((pair IM M).rightInvariantSection sX)
          ((pair IM M).rightInvariantSection sY) (x, x)⟩ := by
      have hu : (pair IM M).unit x = (x, x) := pair_unit IM M x
      generalize (pair IM M).unit x = q at hu ⊢; subst hu; rfl
    refine tangentBundle_snd_eq ?_
    refine htot₁.trans (Eq.trans ?_ htot₂.symm)
    apply (equivTangentBundleProd IM M IM M).injective
    rw [equivTangentBundleProd_eq_tangentMap_prod_tangentMap]; dsimp only
    refine Prod.ext (TotalSpace.mk_inj.mpr ?_) (TotalSpace.mk_inj.mpr ?_)
    · exact (mfderiv_fst_inr_pair IM M x x (mlieBracket IM X Y x)).trans
        ((pair IM M).mfderiv_src_mlieBracket_eq_zero
          ((pair IM M).rightInvariantSection sX).contMDiff
          ((pair IM M).rightInvariantSection sY).contMDiff
          ((pair IM M).mfderiv_src_rightInvariantSection sX)
          ((pair IM M).mfderiv_src_rightInvariantSection sY) (x, x)).symm
    · have hR : mfderiv (IM.prod IM) IM Prod.snd (x, x)
          (mlieBracket (IM.prod IM) ((pair IM M).rightInvariantSection sX)
            ((pair IM M).rightInvariantSection sY) (x, x)) = mlieBracket IM X Y x :=
        TauCeti.mfderiv_mlieBracket_of_eventually_related
          (contMDiff_snd (I := IM) (J := IM) (M := M) (N := M) (n := ∞)).contMDiffAt (by simp)
          (((pair IM M).rightInvariantSection sX).contMDiff.mdifferentiableAt (by simp))
          (((pair IM M).rightInvariantSection sY).contMDiff.mdifferentiableAt (by simp))
          (X.contMDiff.mdifferentiableAt (by simp)) (Y.contMDiff.mdifferentiableAt (by simp))
          (Filter.Eventually.of_forall fun p ↦ by
            rw [rightInvariantSection_tangentToPair]; exact mfderiv_snd_inr_pair IM M p.1 p.2 _)
          (Filter.Eventually.of_forall fun p ↦ by
            rw [rightInvariantSection_tangentToPair]; exact mfderiv_snd_inr_pair IM M p.1 p.2 _)
      exact (mfderiv_snd_inr_pair IM M x x (mlieBracket IM X Y x)).trans hR.symm

@[simp] theorem tangentToPairHom_toBundleHom_coe (x : M) (v : TangentSpace IM x) :
    Subtype.val ((tangentToPairHom IM M).toBundleHom x v) =
      mfderiv IM (IM.prod IM) (fun y ↦ (x, y)) x v :=
  tangentSpaceCast_eq_cast rfl _

/-- `pairToTangentHom` is a left inverse to `tangentToPairHom`. -/
@[simp] theorem pairToTangentHom_comp_tangentToPairHom :
    (pairToTangentHom IM M).comp (tangentToPairHom IM M) =
      TauCeti.LieAlgebroid.Hom.id (TauCeti.LieAlgebroid.tangent IM M) := by
  ext x v
  rw [TauCeti.LieAlgebroid.Hom.comp_toBundleHom_apply,
    TauCeti.LieAlgebroid.Hom.id_toBundleHom_apply]
  exact ((tangentToPairHom IM M).anchor_comp x v).trans
    (TauCeti.LieAlgebroid.tangent_anchor_apply x v)

/-- `tangentToPairHom` is a left inverse to `pairToTangentHom`: the Lie algebroid of the pair
groupoid `M × M ⇉ M` is canonically isomorphic to `TM`. -/
@[simp] theorem tangentToPairHom_comp_pairToTangentHom :
    (tangentToPairHom IM M).comp (pairToTangentHom IM M) =
      TauCeti.LieAlgebroid.Hom.id (pair IM M).toLieAlgebroid := by
  ext x v; apply Subtype.ext
  rw [TauCeti.LieAlgebroid.Hom.comp_toBundleHom_apply,
    TauCeti.LieAlgebroid.Hom.id_toBundleHom_apply]
  apply TotalSpace.mk_inj.mp; apply (equivTangentBundleProd IM M IM M).injective
  rw [equivTangentBundleProd_eq_tangentMap_prod_tangentMap]; dsimp only
  refine Prod.ext (TotalSpace.mk_inj.mpr ?_) (TotalSpace.mk_inj.mpr ?_)
  · exact (Subtype.prop ((tangentToPairHom IM M).toBundleHom x
      ((pairToTangentHom IM M).toBundleHom x v))).trans (Subtype.prop v).symm
  · exact ((tangentToPairHom IM M).anchor_comp x ((pairToTangentHom IM M).toBundleHom x v)).trans
      (TauCeti.LieAlgebroid.tangent_anchor_apply x _)

end CanonicalIdentifications

/-! #### Delooping Lie groupoid `ofLieGroup` and `realAddGroupoid` -/

section Delooping

variable {EG HG : Type v}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ EG HG) [IG.Boundaryless]
  (H : Type z) [Group H] [TopologicalSpace H] [ChartedSpace HG H] [LieGroup IG ∞ H]

private theorem eq_zero_tangent_zero {x : Fin 0 → ℝ}
    (v : TangentSpace 𝓘(ℝ, Fin 0 → ℝ) x) : v = 0 :=
  funext fun i ↦ Fin.elim0 i

/-- Over `Fin 0 → ℝ`, the anchor of `(ofLieGroup IG H).toLieAlgebroid` vanishes identically. -/
@[simp] theorem ofLieGroup_toLieAlgebroid_anchor :
    (ofLieGroup IG H).toLieAlgebroid.anchor = 0 :=
  ContMDiffSection.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ eq_zero_tangent_zero _

/-- Canonical `ℝ`-linear equivalence identifying the fiber of `(ofLieGroup IG H).LieFiber` at
`0 : Fin 0 → ℝ` with `TangentSpace IG (1 : H)`. -/
def ofLieGroupLieFiberEquiv :
    (ofLieGroup IG H).LieFiber (0 : Fin 0 → ℝ) ≃ₗ[ℝ] TangentSpace IG (1 : H) where
  toFun v := Subtype.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v, eq_zero_tangent_zero _⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] in
@[simp] theorem ofLieGroupLieFiberEquiv_apply
    (v : (ofLieGroup IG H).LieFiber (0 : Fin 0 → ℝ)) :
    ofLieGroupLieFiberEquiv IG H v = Subtype.val v := by
  rfl

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] in
@[simp] theorem ofLieGroupLieFiberEquiv_symm_coe (v : TangentSpace IG (1 : H)) :
    Subtype.val ((ofLieGroupLieFiberEquiv IG H).symm v) = v := by
  rfl

/-- Smooth sections of `(ofLieGroup IG H).LieFiber` over `Fin 0 → ℝ` identify `ℝ`-linearly with
the identity tangent space `TangentSpace IG (1 : H)`. -/
def ofLieGroupSectionsEquiv :
    Cₛ^∞⟮𝓘(ℝ, Fin 0 → ℝ); LieModelFiber EG (Fin 0 → ℝ), (ofLieGroup IG H).LieFiber⟯ ≃ₗ[ℝ]
      TangentSpace IG (1 : H) where
  toFun s := ofLieGroupLieFiberEquiv IG H (s 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    { toFun := fun _ ↦ (ofLieGroupLieFiberEquiv IG H).symm v
      contMDiff_toFun := (ofLieGroup IG H).contMDiff_lieFiber_section_iff.mpr <|
        (contMDiff_const (c := (⟨(1 : H), v⟩ : TangentBundle IG H))).congr fun _ ↦ rfl }
  left_inv s := ContMDiffSection.ext fun u ↦ by rw [Subsingleton.elim u 0]; exact Subtype.ext rfl
  right_inv _ := rfl

omit [IG.Boundaryless] in
@[simp] theorem ofLieGroupSectionsEquiv_apply
    (s : Cₛ^∞⟮𝓘(ℝ, Fin 0 → ℝ); LieModelFiber EG (Fin 0 → ℝ), (ofLieGroup IG H).LieFiber⟯) :
    ofLieGroupSectionsEquiv IG H s = Subtype.val (s 0) := by
  rfl

omit [IG.Boundaryless] in
@[simp] theorem ofLieGroupSectionsEquiv_symm_apply (v : TangentSpace IG (1 : H))
    (u : Fin 0 → ℝ) :
    Subtype.val ((ofLieGroupSectionsEquiv IG H).symm v u) = v := by
  rfl

/-- Non-vacuity witness: the Lie algebroid fiber of `realAddGroupoid` (`ℝ ⇉ (Fin 0 → ℝ)`) is
nontrivial while its anchor is identically zero. -/
theorem nontrivial_realAddGroupoid_lieFiber :
    Nontrivial (realAddGroupoid.LieFiber (0 : Fin 0 → ℝ)) ∧
      realAddGroupoid.toLieAlgebroid.anchor = 0 := by
  have hfin : 0 < Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) (realAddGroupoid.unit 0)) := by
    change 0 < Module.finrank ℝ ℝ; rw [Module.finrank_self]; exact Nat.zero_lt_one
  have : Nontrivial (TangentSpace 𝓘(ℝ, ℝ) (realAddGroupoid.unit 0)) :=
    Module.nontrivial_of_finrank_pos hfin
  obtain ⟨u, v, huv⟩ := exists_pair_ne (TangentSpace 𝓘(ℝ, ℝ) (realAddGroupoid.unit 0))
  exact ⟨⟨⟨u, eq_zero_tangent_zero _⟩, ⟨v, eq_zero_tangent_zero _⟩,
    fun h ↦ huv (congrArg Subtype.val h)⟩,
    ContMDiffSection.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ eq_zero_tangent_zero _⟩

end Delooping

end LieGroupoid

end
