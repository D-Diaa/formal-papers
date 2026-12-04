module

public import PaperLib.AlgebraicTopology.SimplicialObject.PiZero
public import PaperLib.AlgebraicTopology.SimplicialSpace.Basic

import TauCeti.AlgebraicTopology.SimplicialSet.RealizationPiZero
import TauCeti.Topology.PathComponent

/-!
# Fat Realization Comparison, Totally Disconnected Quotients, and Path Components

Forgetting degeneracies along `SemiSimplexCategory.toSimplexCategory` restricts any simplicial
space `X : SimplicialObject TopCat.{u}` to `toSemiSimplicial.obj X` and forms Segal's fat
realization `TauCeti.fatRealization (toSemiSimplicial.obj X)`. This module constructs the
surjective quotient comparison morphism `fatToGeometricRealization X`, proves that it is injective
iff `X _⦋0⦌` is empty, establishes universal agreement of thin realization, fat realization, and
`piZero TopCat` on morphisms into totally disconnected spaces, derives connectedness permanence
among `X _⦋0⦌`, `fatRealization`, and `geometricRealization`, and identifies `SSet.π₀ K` with
`ZerothHomotopy` of both the fat and thin realizations of `SSet.toSimplicialTop.obj K`.

## Main declarations

- `CategoryTheory.SimplicialObject.toSemiSimplicial`, `simplicialFatRealizationFunctor`,
  `fatVertex`, `fatToGeometricRealization`, `fatToGeometricRealizationNatTrans`,
  `isQuotientMap_fatToGeometricRealization`, `injective_fatToGeometricRealization_iff_isEmpty`.
- `CategoryTheory.SimplicialObject.geometricRealizationHomTotallyDisconnectedEquiv`,
  `fatRealizationHomTotallyDisconnectedEquiv`, `fatToGeometricRealizationPrecompEquiv`,
  `piZeroHomEquivGeometricRealizationHom`, `piZeroHomEquivFatRealizationHom`.
- `CategoryTheory.SimplicialObject.nonempty_fatRealization_iff`,
  `nonempty_geometricRealization_iff`, `preconnectedSpace_fatRealization_iff_geometricRealization`,
  `connectedSpace_fatRealization_iff_geometricRealization`, `connectedSpace_fatRealization_of_zero`,
  `connectedSpace_geometricRealization_of_zero`, `pathConnectedSpace_fatRealization_of_zero`,
  `pathConnectedSpace_geometricRealization_of_zero`.
- `SSet.π₀EquivZerothHomotopyFatRealization`,
  `SSet.π₀EquivZerothHomotopyGeometricRealization`,
  `SSet.bijective_zerothHomotopy_fatToGeometricRealization_toSimplicialTop`.
-/

public noncomputable section

open CategoryTheory Convexity Limits Opposite Set Topology
open scoped Simplicial

universe v u

namespace SemiSimplexCategory

/-- `SemiSimplexCategory.toTop.obj ⦋0⦌ₛ` has a unique point, inherited from `Δ^0_top`. -/
scoped instance instUniqueToTopZero : Unique (toTop.{u}.obj ⦋0⦌ₛ) :=
  inferInstanceAs (Unique (SimplexCategory.toTop.{u}.obj ⦋0⦌))

end SemiSimplexCategory

namespace CategoryTheory.SimplicialObject
section SemiSimplicialRestriction

variable {C : Type u} [Category.{v} C]

/-- Semi-simplicial forgetful functor `SimplicialObject C ⥤ (SemiSimplexCategoryᵒᵖ ⥤ C)`. -/
@[expose] def toSemiSimplicial : SimplicialObject C ⥤ (SemiSimplexCategoryᵒᵖ ⥤ C) :=
  (Functor.whiskeringLeft _ _ _).obj SemiSimplexCategory.toSimplexCategory.op

/-- Definitional formula for `CategoryTheory.SimplicialObject.toSemiSimplicial`. -/
theorem toSemiSimplicial_def : toSemiSimplicial (C := C) =
    (Functor.whiskeringLeft _ _ _).obj SemiSimplexCategory.toSimplexCategory.op := rfl

/-- Object evaluation of `toSemiSimplicial.obj X` at `n` is
`X.obj (op (toSimplexCategory.obj n.unop))`. -/
@[simp, grind =] theorem toSemiSimplicial_obj (X : SimplicialObject C)
    (n : SemiSimplexCategoryᵒᵖ) : (toSemiSimplicial.obj X).obj n =
      X.obj (op (SemiSimplexCategory.toSimplexCategory.obj n.unop)) := rfl

/-- Morphism action of `toSemiSimplicial.obj X` restricts `X.map` along `toSimplexCategory`. -/
@[simp, grind =] theorem toSemiSimplicial_obj_map (X : SimplicialObject C)
    {m n : SemiSimplexCategoryᵒᵖ} (f : m ⟶ n) : (toSemiSimplicial.obj X).map f =
      X.map (SemiSimplexCategory.toSimplexCategory.map f.unop).op := rfl

/-- Component of `toSemiSimplicial.map φ` at `n` is
`φ.app (op (toSimplexCategory.obj n.unop))`. -/
@[simp, grind =] theorem toSemiSimplicial_map_app {X Y : SimplicialObject C} (φ : X ⟶ Y)
    (n : SemiSimplexCategoryᵒᵖ) : (toSemiSimplicial.map φ).app n =
      φ.app (op (SemiSimplexCategory.toSimplexCategory.obj n.unop)) := rfl
end SemiSimplicialRestriction
section FatComparison

/-- Fat realization functor `SimplicialObject TopCat.{u} ⥤ TopCat.{u}` via `toSemiSimplicial`. -/
@[expose] def simplicialFatRealizationFunctor : SimplicialObject TopCat.{u} ⥤ TopCat.{u} :=
  toSemiSimplicial ⋙ TauCeti.fatRealizationFunctor.{u}

/-- Definitional formula for `CategoryTheory.SimplicialObject.simplicialFatRealizationFunctor`. -/
theorem simplicialFatRealizationFunctor_def : simplicialFatRealizationFunctor.{u} =
    toSemiSimplicial ⋙ TauCeti.fatRealizationFunctor.{u} := rfl

/-- Object evaluation of `simplicialFatRealizationFunctor` is
`TauCeti.fatRealization (toSemiSimplicial.obj X)`. -/
@[simp, grind =] theorem simplicialFatRealizationFunctor_obj (X : SimplicialObject TopCat.{u}) :
    simplicialFatRealizationFunctor.{u}.obj X =
      TauCeti.fatRealization (toSemiSimplicial.obj X) := rfl

/-- Morphism evaluation of `simplicialFatRealizationFunctor` is
`TauCeti.fatRealization.map (toSemiSimplicial.map φ)`. -/
@[simp, grind =] theorem simplicialFatRealizationFunctor_map {X Y : SimplicialObject TopCat.{u}}
    (φ : X ⟶ Y) : simplicialFatRealizationFunctor.{u}.map φ =
      TauCeti.fatRealization.map (toSemiSimplicial.map φ) := rfl

/-- Vertex inclusion `X _⦋0⦌ ⟶ TauCeti.fatRealization (toSemiSimplicial.obj X)` sending
`x ↦ TauCeti.fatRealization.ι (toSemiSimplicial.obj X) ⦋0⦌ₛ (x, default)`. -/
@[expose] def fatVertex (X : SimplicialObject TopCat.{u}) :
    X _⦋0⦌ ⟶ TauCeti.fatRealization (toSemiSimplicial.obj X) :=
  TopCat.ofHom <| (TauCeti.fatRealization.ι (toSemiSimplicial.obj X) ⦋0⦌ₛ).comp
    ((ContinuousMap.id (X _⦋0⦌)).prodMk
      (ContinuousMap.const _ (default : SimplexCategory.toTop.{u}.obj ⦋0⦌)))

/-- Definitional formula for `CategoryTheory.SimplicialObject.fatVertex`. -/
theorem fatVertex_def (X : SimplicialObject TopCat.{u}) :
    fatVertex X = TopCat.ofHom ((TauCeti.fatRealization.ι (toSemiSimplicial.obj X) ⦋0⦌ₛ).comp
      ((ContinuousMap.id (X _⦋0⦌)).prodMk
        (ContinuousMap.const _ (default : SimplexCategory.toTop.{u}.obj ⦋0⦌)))) := rfl

/-- Evaluation of `fatVertex X` at `x` is `TauCeti.fatRealization.ι _ ⦋0⦌ₛ (x, default)`. -/
@[simp, grind =] theorem fatVertex_apply (X : SimplicialObject TopCat.{u}) (x : X _⦋0⦌) :
    fatVertex X x =
      TauCeti.fatRealization.ι (toSemiSimplicial.obj X) ⦋0⦌ₛ
        (x, (default : SimplexCategory.toTop.{u}.obj ⦋0⦌)) := rfl

/-- Naturality of `fatVertex` with respect to `TauCeti.fatRealization.map`. -/
@[reassoc (attr := simp)] theorem fatVertex_comp_map {X Y : SimplicialObject TopCat.{u}}
    (φ : X ⟶ Y) : fatVertex X ≫ TauCeti.fatRealization.map (toSemiSimplicial.map φ) =
      φ.app (op ⦋0⦌) ≫ fatVertex Y := by
  ext x
  exact TauCeti.fatRealization.map_ι (toSemiSimplicial.map φ) ⦋0⦌ₛ x
    (default : SimplexCategory.toTop.{u}.obj ⦋0⦌)

/-- Applying `fatVertex X` to `X.δ i e` equals `TauCeti.fatRealization.ι` in degree `⦋1⦌ₛ`
at the `i`-th vertex of `Δ^1_top`. -/
theorem fatVertex_δ_eq_ι (X : SimplicialObject TopCat.{u}) (e : X _⦋1⦌) (i : Fin 2) :
    fatVertex X (X.δ i e) = TauCeti.fatRealization.ι (toSemiSimplicial.obj X) ⦋1⦌ₛ
        (e, SimplexCategory.toTop.map (SimplexCategory.δ i) default) :=
  TauCeti.fatRealization.ι_map (toSemiSimplicial.obj X)
    (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb i)) e
    (default : SimplexCategory.toTop.{u}.obj ⦋0⦌)

/-- Canonical fat-to-thin comparison morphism
`TauCeti.fatRealization (toSemiSimplicial.obj X) ⟶ geometricRealization X`. -/
def fatToGeometricRealization (X : SimplicialObject TopCat.{u}) :
    TauCeti.fatRealization (toSemiSimplicial.obj X) ⟶ geometricRealization X :=
  TopCat.ofHom <| TauCeti.fatRealization.desc
    (fun n ↦ geometricRealization.ι X (SemiSimplexCategory.toSimplexCategory.obj n))
    fun _ _ f x t ↦
      geometricRealization.ι_map X (SemiSimplexCategory.toSimplexCategory.map f) x t

/-- Action of `fatToGeometricRealization X` on a characteristic image `fatRealization.ι _ n`. -/
@[simp, grind =] theorem fatToGeometricRealization_ι (X : SimplicialObject TopCat.{u})
    (n : SemiSimplexCategory) (x : X.obj (op (SemiSimplexCategory.toSimplexCategory.obj n)))
    (t : SemiSimplexCategory.toTop.{u}.obj n) :
    fatToGeometricRealization X
        (dsimp% TauCeti.fatRealization.ι (toSemiSimplicial.obj X) n (x, t)) =
      geometricRealization.ι X (SemiSimplexCategory.toSimplexCategory.obj n) (x, t) :=
  TauCeti.fatRealization.desc_ι (X := toSemiSimplicial.obj X) _ _ n (x, t)

/-- `fatToGeometricRealization X` carries `fatVertex X` to `geometricRealization.vertex X`. -/
@[reassoc (attr := simp)] theorem fatVertex_comp_fatToGeometricRealization
    (X : SimplicialObject TopCat.{u}) :
    fatVertex X ≫ fatToGeometricRealization X = geometricRealization.vertex X := by
  ext x
  exact fatToGeometricRealization_ι X ⦋0⦌ₛ x (default : SimplexCategory.toTop.{u}.obj ⦋0⦌)

/-- Naturality of `fatToGeometricRealization` with respect to morphisms `φ : X ⟶ Y`. -/
@[reassoc (attr := simp)] theorem fatRealization_map_comp_fatToGeometricRealization
    {X Y : SimplicialObject TopCat.{u}} (φ : X ⟶ Y) :
    TauCeti.fatRealization.map (toSemiSimplicial.map φ) ≫ fatToGeometricRealization Y =
      fatToGeometricRealization X ≫ geometricRealization.map φ := by
  ext n x t
  exact (congrArg (fatToGeometricRealization Y)
    (TauCeti.fatRealization.map_ι (toSemiSimplicial.map φ) n x t)).trans <|
    (fatToGeometricRealization_ι Y n _ t).trans <|
    (geometricRealization.map_ι φ _ x t).symm.trans
      (congrArg (geometricRealization.map φ) (fatToGeometricRealization_ι X n x t).symm)

/-- Bundled fat-to-thin comparison natural transformation
`simplicialFatRealizationFunctor.{u} ⟶ geometricRealizationFunctor.{u}`. -/
@[expose] def fatToGeometricRealizationNatTrans :
    simplicialFatRealizationFunctor.{u} ⟶ geometricRealizationFunctor.{u} where
  app := fatToGeometricRealization
  naturality _ _ φ := fatRealization_map_comp_fatToGeometricRealization φ

/-- Definitional formula for `CategoryTheory.SimplicialObject.fatToGeometricRealizationNatTrans`. -/
theorem fatToGeometricRealizationNatTrans_def : fatToGeometricRealizationNatTrans.{u} =
    { app := fatToGeometricRealization
      naturality := fun _ _ φ ↦ fatRealization_map_comp_fatToGeometricRealization φ } := rfl

/-- Component `app X` of `fatToGeometricRealizationNatTrans` is `fatToGeometricRealization X`. -/
@[simp, grind =] theorem fatToGeometricRealizationNatTrans_app (X : SimplicialObject TopCat.{u}) :
    fatToGeometricRealizationNatTrans.{u}.app X = fatToGeometricRealization X := rfl

/-- `fatToGeometricRealization X` intertwines thin and fat augmentations. -/
@[reassoc (attr := simp)] theorem fatToGeometricRealization_comp_augment
    {X : SimplicialObject TopCat.{u}} {Z : TopCat.{u}} (ε : X ⟶ (Functor.const _).obj Z) :
    fatToGeometricRealization X ≫ geometricRealization.augment ε =
      TauCeti.fatRealization.augment (toSemiSimplicial.map ε) := by
  ext n x t
  exact (congrArg (geometricRealization.augment ε) (fatToGeometricRealization_ι X n x t)).trans
    ((geometricRealization.augment_ι ε _ _ t).trans
      (TauCeti.fatRealization.augment_ι (X := toSemiSimplicial.obj X)
        (toSemiSimplicial.map ε) n x t).symm)

/-- Restricting a fat augmentation along `fatVertex X` recovers `ε.app (op ⦋0⦌)`. -/
@[reassoc (attr := simp)] theorem fatVertex_comp_augment {X : SimplicialObject TopCat.{u}}
    {Z : TopCat.{u}} (ε : X ⟶ (Functor.const _).obj Z) :
    fatVertex X ≫ TauCeti.fatRealization.augment (toSemiSimplicial.map ε) =
      ε.app (op ⦋0⦌) := by
  rw [← fatToGeometricRealization_comp_augment, ← Category.assoc,
    fatVertex_comp_fatToGeometricRealization, geometricRealization.vertex_comp_augment]

/-- Compatibility of `fatToGeometricRealization` with parameter-continuous homotopies. -/
theorem fatToGeometricRealization_homotopy_apply {X Y : SimplicialObject TopCat.{u}}
    (φ : unitInterval → (X ⟶ Y)) (hφ : ∀ k : SimplexCategory,
      Continuous fun p : unitInterval × X.obj (op k) ↦ (φ p.1).app (op k) p.2)
    (s : unitInterval) (p : TauCeti.fatRealization (toSemiSimplicial.obj X)) :
    fatToGeometricRealization Y (TauCeti.fatRealization.homotopy
        (fun s' ↦ toSemiSimplicial.map (φ s'))
        (fun n ↦ hφ (SemiSimplexCategory.toSimplexCategory.obj n)) (s, p)) =
      geometricRealization.homotopy φ hφ (s, fatToGeometricRealization X p) := by
  obtain ⟨n, x, t, rfl⟩ := TauCeti.fatRealization.ι_jointly_surjective _ p
  exact (congrArg (fatToGeometricRealization Y)
    (TauCeti.fatRealization.homotopy_apply_ι (X := toSemiSimplicial.obj X)
      (Y := toSemiSimplicial.obj Y) (fun s' ↦ toSemiSimplicial.map (φ s'))
      (fun m ↦ hφ (SemiSimplexCategory.toSimplexCategory.obj m)) s n x t)).trans <|
    (fatToGeometricRealization_ι Y n _ t).trans <|
    (geometricRealization.homotopy_apply_ι φ hφ s _ x t).symm.trans
      (congrArg (fun q ↦ geometricRealization.homotopy φ hφ (s, q))
        (fatToGeometricRealization_ι X n x t).symm)

/-- `fatToGeometricRealization X` is surjective for every simplicial space `X`. -/
theorem fatToGeometricRealization_surjective (X : SimplicialObject TopCat.{u}) :
    Function.Surjective (fatToGeometricRealization X) := fun p ↦ by
  obtain ⟨k, x, t, rfl⟩ := geometricRealization.ι_jointly_surjective X p
  induction k using SimplexCategory.rec with | _ n =>
  exact ⟨TauCeti.fatRealization.ι (toSemiSimplicial.obj X) ⦋n⦌ₛ (x, t),
    fatToGeometricRealization_ι X ⦋n⦌ₛ x t⟩

/-- `fatToGeometricRealization X` is a topological quotient map for every simplicial space `X`. -/
theorem isQuotientMap_fatToGeometricRealization (X : SimplicialObject TopCat.{u}) :
    Topology.IsQuotientMap (fatToGeometricRealization X) := by
  let j : (Σ k : SimplexCategory, X.obj (op k) × SimplexCategory.toTop.{u}.obj k) →
      TauCeti.fatRealization (toSemiSimplicial.obj X) :=
    fun p ↦ TauCeti.fatRealization.ι (toSemiSimplicial.obj X) ⟨p.1.len⟩ p.2
  have hj : Continuous j := continuous_sigma fun k ↦ by
    induction k using SimplexCategory.rec with | _ n =>
    exact (TauCeti.fatRealization.ι (toSemiSimplicial.obj X) ⦋n⦌ₛ).continuous
  have hcomp : fatToGeometricRealization X ∘ j =
      fun p ↦ geometricRealization.ι X p.1 p.2 := by
    funext ⟨k, x, t⟩; induction k using SimplexCategory.rec with | _ n =>
    exact fatToGeometricRealization_ι X ⦋n⦌ₛ x t
  exact IsQuotientMap.of_comp hj (fatToGeometricRealization X).hom.continuous
    (hcomp.symm ▸ geometricRealization.isQuotientMap_sigma X)

private def simplexSkew (m : ℕ) : C(StdSimplex ℝ (Fin (m + 1)), ℝ) where
  toFun w := ∑ a : Fin (m + 1), ∑ b ∈ Finset.Ioi a,
    w.weights a * w.weights b * (w.weights b - w.weights a)
  continuous_toFun := by fun_prop

private theorem simplexSkew_map {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1))
    (w : StdSimplex ℝ (Fin (m + 1))) :
    simplexSkew n (StdSimplex.map f w) = simplexSkew m w := by
  change (∑ a : Fin (n + 1), ∑ b ∈ Finset.Ioi a,
      (StdSimplex.map f w).weights a * (StdSimplex.map f w).weights b *
        ((StdSimplex.map f w).weights b - (StdSimplex.map f w).weights a)) =
    ∑ a : Fin (m + 1), ∑ b ∈ Finset.Ioi a,
      w.weights a * w.weights b * (w.weights b - w.weights a)
  have h1 (i : Fin (n + 1)) (hi : i ∉ Set.range f) : (StdSimplex.map f w).weights i = 0 :=
    Finsupp.mapDomain_of_notMem_range w.weights i hi
  have h2 (k : Fin (m + 1)) : (StdSimplex.map f w).weights (f k) = w.weights k :=
    Finsupp.mapDomain_apply_of_injective f.injective w.weights k
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f.toEmbedding))]
  · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    change (∑ b ∈ Finset.Ioi (f a),
        (StdSimplex.map f w).weights (f a) * (StdSimplex.map f w).weights b *
          ((StdSimplex.map f w).weights b - (StdSimplex.map f w).weights (f a))) = _
    rw [← Finset.sum_subset (s₁ := (Finset.Ioi a).map f.toEmbedding) (s₂ := Finset.Ioi (f a))]
    · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      change (StdSimplex.map f w).weights (f a) * (StdSimplex.map f w).weights (f b) *
          ((StdSimplex.map f w).weights (f b) - (StdSimplex.map f w).weights (f a)) = _
      rw [h2 a, h2 b]
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨b, hb, rfl⟩
      exact Finset.mem_Ioi.mpr (f.strictMono (Finset.mem_Ioi.mp hb))
    · intro x hx hx'
      by_cases hxr : x ∈ Set.range f
      · obtain ⟨b, rfl⟩ := hxr
        exact (hx' (Finset.mem_map.mpr ⟨b, Finset.mem_Ioi.mpr
          (f.lt_iff_lt.mp (Finset.mem_Ioi.mp hx)), rfl⟩)).elim
      · rw [h1 x hxr]; ring
  · intro x _ hx'
    have hxr : x ∉ Set.range f := fun ⟨a, ha⟩ ↦
      hx' (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩)
    exact Finset.sum_eq_zero fun b _ ↦ by rw [h1 x hxr]; ring

private def fatSkewInvariant (X : SimplicialObject TopCat.{u}) :
    C(TauCeti.fatRealization (toSemiSimplicial.obj X), ℝ) :=
  TauCeti.fatRealization.desc
    (fun n ↦ (simplexSkew n.len).comp
      ((ContinuousMap.mk ULift.down continuous_uliftDown).comp ContinuousMap.snd))
    fun _ _ f _ t ↦ by
      cases t with | up w => exact (simplexSkew_map (SemiSimplexCategory.homEquiv f) w).symm

/-- `fatToGeometricRealization X` is injective if and only if `X _⦋0⦌` is empty. -/
theorem injective_fatToGeometricRealization_iff_isEmpty (X : SimplicialObject TopCat.{u}) :
    Function.Injective (fatToGeometricRealization X) ↔ IsEmpty (X _⦋0⦌) := by
  refine ⟨fun hinj ↦ ⟨fun x₀ ↦ ?_⟩, fun hEmpty p₁ _ _ ↦ ?_⟩
  · let w₁ : StdSimplex ℝ (Fin 2) := StdSimplex.duple 0 1 (s := 1 / 3) (t := 2 / 3)
      (by norm_num) (by norm_num) (by norm_num)
    let w₂ : StdSimplex ℝ (Fin 2) := StdSimplex.duple 0 1 (s := 2 / 3) (t := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num)
    let x₁ : (toSemiSimplicial.obj X).obj (op ⦋1⦌ₛ) := X.σ 0 x₀
    let t₁ : SemiSimplexCategory.toTop.{u}.obj ⦋1⦌ₛ := ULift.up w₁
    let t₂ : SemiSimplexCategory.toTop.{u}.obj ⦋1⦌ₛ := ULift.up w₂
    let p₁ := TauCeti.fatRealization.ι (toSemiSimplicial.obj X) ⦋1⦌ₛ (x₁, t₁)
    let p₂ := TauCeti.fatRealization.ι (toSemiSimplicial.obj X) ⦋1⦌ₛ (x₁, t₂)
    have hσ (t : SemiSimplexCategory.toTop.{u}.obj ⦋1⦌ₛ) :
        fatToGeometricRealization X (TauCeti.fatRealization.ι (toSemiSimplicial.obj X) ⦋1⦌ₛ
          (x₁, t)) = geometricRealization.vertex X x₀ :=
      (fatToGeometricRealization_ι X ⦋1⦌ₛ x₁ t).trans <|
        (geometricRealization.ι_map X (SimplexCategory.σ 0) x₀ _).trans
          (congrArg (geometricRealization.ι X ⦋0⦌ ∘ Prod.mk x₀) (Subsingleton.elim _ _))
    have hq : fatToGeometricRealization X p₁ = fatToGeometricRealization X p₂ :=
      (hσ t₁).trans (hσ t₂).symm
    have hskew : fatSkewInvariant X p₁ ≠ fatSkewInvariant X p₂ := by
      dsimp only [p₁, p₂, t₁, t₂]
      rw [fatSkewInvariant, TauCeti.fatRealization.desc_ι, TauCeti.fatRealization.desc_ι]
      have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
      have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
      change (∑ a : Fin 2, ∑ b ∈ Finset.Ioi a,
          w₁.weights a * w₁.weights b * (w₁.weights b - w₁.weights a)) ≠
        ∑ a : Fin 2, ∑ b ∈ Finset.Ioi a,
          w₂.weights a * w₂.weights b * (w₂.weights b - w₂.weights a)
      simp [Fin.sum_univ_two, hIoi0, hIoi1, w₁, w₂]; norm_num
    exact hskew (congrArg (fatSkewInvariant X) (hinj hq))
  · obtain ⟨n, x, _, rfl⟩ :=
      TauCeti.fatRealization.ι_jointly_surjective (toSemiSimplicial.obj X) p₁
    exact False.elim (hEmpty.false
      (X.map (SimplexCategory.const ⦋0⦌ (SemiSimplexCategory.toSimplexCategory.obj n) 0).op x))

/-- On the constant simplicial space over `ℝ`, `fatToGeometricRealization` is not injective. -/
theorem not_injective_fatToGeometricRealization_const_real :
    ¬ Function.Injective (fatToGeometricRealization ((Functor.const _).obj (TopCat.of ℝ))) :=
  (injective_fatToGeometricRealization_iff_isEmpty _).not.mpr (not_isEmpty_of_nonempty (α := ℝ))
end FatComparison
section TotallyDisconnectedAndConnectedness

private def semiInitialVertex (n : SemiSimplexCategory) : ⦋0⦌ₛ ⟶ n :=
  SemiSimplexCategory.homEquiv.symm
    (OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ (0 : Fin (n.len + 1))) fun a b h ↦
      False.elim (lt_irrefl a ((Subsingleton.elim (α := Fin 1) a b) ▸ h)))

private theorem toSimplexCategory_map_semiInitialVertex (n : SemiSimplexCategory) :
    SemiSimplexCategory.toSimplexCategory.map (semiInitialVertex n) =
      SimplexCategory.const ⦋0⦌ (SemiSimplexCategory.toSimplexCategory.obj n) 0 := by
  ext i; fin_cases i; rfl

private theorem fatVertex_map_initial (X : SimplicialObject TopCat.{u}) (n : SemiSimplexCategory)
    (x : (toSemiSimplicial.obj X).obj (op n)) :
    fatVertex X ((toSemiSimplicial.obj X).map (semiInitialVertex n).op x) =
      TauCeti.fatRealization.ι (toSemiSimplicial.obj X) n
        (x, SemiSimplexCategory.toTop.map (semiInitialVertex n)
          (default : SimplexCategory.toTop.{u}.obj ⦋0⦌)) :=
  TauCeti.fatRealization.ι_map (toSemiSimplicial.obj X) (semiInitialVertex n) x
    (default : SimplexCategory.toTop.{u}.obj ⦋0⦌)

private theorem slice_eq_of_totallyDisconnected {A P Q S : Type*} [TopologicalSpace A]
    [TopologicalSpace P] [PreconnectedSpace P] [TopologicalSpace Q] [TopologicalSpace S]
    [TotallyDisconnectedSpace S] (h : C(Q, S)) (ι : C(A × P, Q)) (a : A) (t₁ t₂ : P) :
    h (ι (a, t₁)) = h (ι (a, t₂)) :=
  TotallyDisconnectedSpace.eq_of_continuous (fun t ↦ h (ι (a, t)))
    (h.continuous.comp (ι.continuous.comp (continuous_const.prodMk continuous_id))) t₁ t₂

private theorem fatVertex_comp_δ_eq_of_totallyDisconnected (X : SimplicialObject TopCat.{u})
    {S : TopCat.{u}} [TotallyDisconnectedSpace S]
    (h : TauCeti.fatRealization (toSemiSimplicial.obj X) ⟶ S) :
    X.δ 1 ≫ fatVertex X ≫ h = X.δ 0 ≫ fatVertex X ≫ h := by
  ext e
  have : PreconnectedSpace (SemiSimplexCategory.toTop.{u}.obj ⦋1⦌ₛ) :=
    inferInstanceAs (PreconnectedSpace (SimplexCategory.toTop.{u}.obj ⦋1⦌))
  exact (congrArg h (fatVertex_δ_eq_ι X e 1)).trans <|
    (slice_eq_of_totallyDisconnected h.hom
      (TauCeti.fatRealization.ι (toSemiSimplicial.obj X) ⦋1⦌ₛ) e _ _).trans
      (congrArg h (fatVertex_δ_eq_ι X e 0)).symm

private theorem vertex_comp_δ_eq_of_totallyDisconnected (X : SimplicialObject TopCat.{u})
    {S : TopCat.{u}} [TotallyDisconnectedSpace S] (g : geometricRealization X ⟶ S) :
    X.δ 1 ≫ geometricRealization.vertex X ≫ g =
      X.δ 0 ≫ geometricRealization.vertex X ≫ g := by
  simpa only [← fatVertex_comp_fatToGeometricRealization, Category.assoc] using
    fatVertex_comp_δ_eq_of_totallyDisconnected X (fatToGeometricRealization X ≫ g)

/-- Morphisms from `geometricRealization X` into a totally disconnected space `S` correspond
bijectively to morphisms `f : X _⦋0⦌ ⟶ S` satisfying `X.δ 1 ≫ f = X.δ 0 ≫ f`. -/
def geometricRealizationHomTotallyDisconnectedEquiv (X : SimplicialObject TopCat.{u})
    (S : TopCat.{u}) [TotallyDisconnectedSpace S] :
    (geometricRealization X ⟶ S) ≃ {f : X _⦋0⦌ ⟶ S // X.δ 1 ≫ f = X.δ 0 ≫ f} where
  toFun g := ⟨geometricRealization.vertex X ≫ g, vertex_comp_δ_eq_of_totallyDisconnected X g⟩
  invFun f := geometricRealization.augment (X.augmentOfδEq f.1 f.2).hom
  left_inv g := by
    ext k x t
    let ε : X ⟶ (Functor.const _).obj S := (X.augmentOfδEq (geometricRealization.vertex X ≫ g)
      (vertex_comp_δ_eq_of_totallyDisconnected X g)).hom
    change geometricRealization.augment ε (geometricRealization.ι X k (x, t)) = _
    rw [geometricRealization.augment_ι]
    change g (geometricRealization.vertex X (X.map (SimplexCategory.const ⦋0⦌ k 0).op x)) = _
    rw [geometricRealization.vertex_apply, geometricRealization.ι_map]
    exact slice_eq_of_totallyDisconnected g.hom (geometricRealization.ι X k) x _ t
  right_inv f := Subtype.ext <|
    (geometricRealization.vertex_comp_augment ((X.augmentOfδEq f.1 f.2).hom :
      X ⟶ (Functor.const _).obj S)).trans (X.augmentOfδEq_hom_app_zero f.1 f.2)

/-- Underlying morphism of `geometricRealizationHomTotallyDisconnectedEquiv X S g` is
`geometricRealization.vertex X ≫ g`. -/
@[simp, grind =] theorem geometricRealizationHomTotallyDisconnectedEquiv_apply_coe
    (X : SimplicialObject TopCat.{u}) (S : TopCat.{u}) [TotallyDisconnectedSpace S]
    (g : geometricRealization X ⟶ S) :
    (geometricRealizationHomTotallyDisconnectedEquiv X S g : X _⦋0⦌ ⟶ S) =
      geometricRealization.vertex X ≫ g := by
  rw [geometricRealizationHomTotallyDisconnectedEquiv]; rfl

/-- Inverse of `geometricRealizationHomTotallyDisconnectedEquiv X S` acts by
`geometricRealization.augment` on the canonical augmentation `X.augmentOfδEq f.1 f.2`. -/
@[simp, grind =] theorem geometricRealizationHomTotallyDisconnectedEquiv_symm_apply
    (X : SimplicialObject TopCat.{u}) (S : TopCat.{u}) [TotallyDisconnectedSpace S]
    (f : {f : X _⦋0⦌ ⟶ S // X.δ 1 ≫ f = X.δ 0 ≫ f}) :
    (geometricRealizationHomTotallyDisconnectedEquiv X S).symm f =
      geometricRealization.augment ((X.augmentOfδEq f.1 f.2).hom :
        X ⟶ (Functor.const _).obj S) := by
  rw [geometricRealizationHomTotallyDisconnectedEquiv]; rfl

/-- Morphisms from `TauCeti.fatRealization (toSemiSimplicial.obj X)` into a totally disconnected
space `S` correspond bijectively to `f : X _⦋0⦌ ⟶ S` with `X.δ 1 ≫ f = X.δ 0 ≫ f`. -/
def fatRealizationHomTotallyDisconnectedEquiv (X : SimplicialObject TopCat.{u})
    (S : TopCat.{u}) [TotallyDisconnectedSpace S] :
    (TauCeti.fatRealization (toSemiSimplicial.obj X) ⟶ S) ≃
      {f : X _⦋0⦌ ⟶ S // X.δ 1 ≫ f = X.δ 0 ≫ f} where
  toFun h := ⟨fatVertex X ≫ h, fatVertex_comp_δ_eq_of_totallyDisconnected X h⟩
  invFun f := fatToGeometricRealization X ≫
    geometricRealization.augment ((X.augmentOfδEq f.1 f.2).hom : X ⟶ (Functor.const _).obj S)
  left_inv h := by
    ext n x t
    have : PreconnectedSpace (SemiSimplexCategory.toTop.{u}.obj n) :=
      inferInstanceAs (PreconnectedSpace
        (SimplexCategory.toTop.{u}.obj (SemiSimplexCategory.toSimplexCategory.obj n)))
    let ιₙ := TauCeti.fatRealization.ι (toSemiSimplicial.obj X) n
    let ε : X ⟶ (Functor.const _).obj S := (X.augmentOfδEq (fatVertex X ≫ h)
      (fatVertex_comp_δ_eq_of_totallyDisconnected X h)).hom
    have h1 : (fatToGeometricRealization X ≫ geometricRealization.augment ε) (ιₙ (x, t)) =
        ε.app (op (SemiSimplexCategory.toSimplexCategory.obj n)) x :=
      (congrArg (geometricRealization.augment ε) (fatToGeometricRealization_ι X n x t)).trans
        (geometricRealization.augment_ι ε _ _ t)
    have h2 : ε.app (op (SemiSimplexCategory.toSimplexCategory.obj n)) x =
        h (fatVertex X ((toSemiSimplicial.obj X).map (semiInitialVertex n).op x)) := by
      change (X.map (SimplexCategory.const ⦋0⦌
        (SemiSimplexCategory.toSimplexCategory.obj n) 0).op ≫ fatVertex X ≫ h) x = _
      rw [← toSimplexCategory_map_semiInitialVertex n]; rfl
    exact h1.trans (h2.trans ((congrArg h (fatVertex_map_initial X n x)).trans
      (slice_eq_of_totallyDisconnected h.hom ιₙ x _ t)))
  right_inv f := Subtype.ext <| by
    let ε : X ⟶ (Functor.const _).obj S := (X.augmentOfδEq f.1 f.2).hom
    exact (Category.assoc _ _ _).symm.trans
      ((fatVertex_comp_fatToGeometricRealization_assoc X _).trans
      ((geometricRealization.vertex_comp_augment ε).trans (X.augmentOfδEq_hom_app_zero f.1 f.2)))

/-- Underlying morphism of `fatRealizationHomTotallyDisconnectedEquiv X S h` is
`fatVertex X ≫ h`. -/
@[simp, grind =] theorem fatRealizationHomTotallyDisconnectedEquiv_apply_coe
    (X : SimplicialObject TopCat.{u}) (S : TopCat.{u}) [TotallyDisconnectedSpace S]
    (h : TauCeti.fatRealization (toSemiSimplicial.obj X) ⟶ S) :
    (fatRealizationHomTotallyDisconnectedEquiv X S h : X _⦋0⦌ ⟶ S) = fatVertex X ≫ h := by
  rw [fatRealizationHomTotallyDisconnectedEquiv]; rfl

/-- Inverse of `fatRealizationHomTotallyDisconnectedEquiv X S` acts via `fatToGeometricRealization`
followed by `geometricRealization.augment`. -/
@[simp, grind =] theorem fatRealizationHomTotallyDisconnectedEquiv_symm_apply
    (X : SimplicialObject TopCat.{u}) (S : TopCat.{u}) [TotallyDisconnectedSpace S]
    (f : {f : X _⦋0⦌ ⟶ S // X.δ 1 ≫ f = X.δ 0 ≫ f}) :
    (fatRealizationHomTotallyDisconnectedEquiv X S).symm f =
      fatToGeometricRealization X ≫ geometricRealization.augment
        ((X.augmentOfδEq f.1 f.2).hom : X ⟶ (Functor.const _).obj S) := by
  rw [fatRealizationHomTotallyDisconnectedEquiv]; rfl

/-- Precomposing with `fatToGeometricRealization X` is a bijection on morphisms into any totally
disconnected space `S`. -/
@[expose] def fatToGeometricRealizationPrecompEquiv (X : SimplicialObject TopCat.{u})
    (S : TopCat.{u}) [TotallyDisconnectedSpace S] :
    (geometricRealization X ⟶ S) ≃ (TauCeti.fatRealization (toSemiSimplicial.obj X) ⟶ S) :=
  (geometricRealizationHomTotallyDisconnectedEquiv X S).trans
    (fatRealizationHomTotallyDisconnectedEquiv X S).symm

/-- `fatToGeometricRealizationPrecompEquiv X S` sends `g` to `fatToGeometricRealization X ≫ g`. -/
@[simp, grind =] theorem fatToGeometricRealizationPrecompEquiv_apply
    (X : SimplicialObject TopCat.{u}) (S : TopCat.{u}) [TotallyDisconnectedSpace S]
    (g : geometricRealization X ⟶ S) :
    fatToGeometricRealizationPrecompEquiv X S g = fatToGeometricRealization X ≫ g := by
  refine ((fatRealizationHomTotallyDisconnectedEquiv_symm_apply X S _).trans ?_).trans
    (congrArg (fatToGeometricRealization X ≫ ·)
      ((geometricRealizationHomTotallyDisconnectedEquiv_symm_apply X S _).symm.trans
        ((geometricRealizationHomTotallyDisconnectedEquiv X S).symm_apply_apply g)))
  rfl

/-- Precomposing `(fatToGeometricRealizationPrecompEquiv X S).symm h` with
`geometricRealization.vertex X` recovers `fatVertex X ≫ h`. -/
@[simp, grind =] theorem fatToGeometricRealizationPrecompEquiv_symm_comp_vertex
    (X : SimplicialObject TopCat.{u}) (S : TopCat.{u}) [TotallyDisconnectedSpace S]
    (h : TauCeti.fatRealization (toSemiSimplicial.obj X) ⟶ S) :
    geometricRealization.vertex X ≫ (fatToGeometricRealizationPrecompEquiv X S).symm h =
      fatVertex X ≫ h := by
  have h1 := congrArg Subtype.val
    ((geometricRealizationHomTotallyDisconnectedEquiv X S).apply_symm_apply
      (fatRealizationHomTotallyDisconnectedEquiv X S h))
  rwa [geometricRealizationHomTotallyDisconnectedEquiv_apply_coe,
    fatRealizationHomTotallyDisconnectedEquiv_apply_coe] at h1

/-- Morphisms from `(piZero TopCat.{u}).obj X` into a totally disconnected space `S` correspond
bijectively to morphisms from `geometricRealization X` into `S`. -/
@[expose] def piZeroHomEquivGeometricRealizationHom (X : SimplicialObject TopCat.{u})
    (S : TopCat.{u}) [TotallyDisconnectedSpace S] :
    ((piZero TopCat.{u}).obj X ⟶ S) ≃ (geometricRealization X ⟶ S) :=
  ((piZeroHomEquiv X S).trans (homConstEquiv X S)).trans
    (geometricRealizationHomTotallyDisconnectedEquiv X S).symm

/-- Precomposing `piZeroHomEquivGeometricRealizationHom X S u` with
`geometricRealization.vertex X` equals `X.toPiZero ≫ u`. -/
@[simp] theorem vertex_comp_piZeroHomEquivGeometricRealizationHom
    (X : SimplicialObject TopCat.{u}) (S : TopCat.{u}) [TotallyDisconnectedSpace S]
    (u : (piZero TopCat.{u}).obj X ⟶ S) :
    geometricRealization.vertex X ≫ piZeroHomEquivGeometricRealizationHom X S u =
      X.toPiZero ≫ u := by
  have h1 := congrArg Subtype.val
    ((geometricRealizationHomTotallyDisconnectedEquiv X S).apply_symm_apply
      (homConstEquiv X S (piZeroHomEquiv X S u)))
  rw [geometricRealizationHomTotallyDisconnectedEquiv_apply_coe] at h1
  exact h1.trans (by simp [SimplexCategory.const_eq_id])

/-- Precomposing `(piZeroHomEquivGeometricRealizationHom X S).symm g` with `X.toPiZero` equals
`geometricRealization.vertex X ≫ g`. -/
@[simp] theorem toPiZero_comp_piZeroHomEquivGeometricRealizationHom_symm
    (X : SimplicialObject TopCat.{u}) (S : TopCat.{u}) [TotallyDisconnectedSpace S]
    (g : geometricRealization X ⟶ S) :
    X.toPiZero ≫ (piZeroHomEquivGeometricRealizationHom X S).symm g =
      geometricRealization.vertex X ≫ g := by
  change X.toPiZero ≫ (piZeroHomEquiv X S).symm ((homConstEquiv X S).symm
    (geometricRealizationHomTotallyDisconnectedEquiv X S g)) = _
  rw [toPiZero_piZeroHomEquiv_symm, homConstEquiv_symm_apply_app_op_mk_zero,
    geometricRealizationHomTotallyDisconnectedEquiv_apply_coe]

/-- Morphisms from `(piZero TopCat.{u}).obj X` into a totally disconnected space `S` correspond
bijectively to morphisms from `TauCeti.fatRealization (toSemiSimplicial.obj X)` into `S`. -/
@[expose] def piZeroHomEquivFatRealizationHom (X : SimplicialObject TopCat.{u}) (S : TopCat.{u})
    [TotallyDisconnectedSpace S] :
    ((piZero TopCat.{u}).obj X ⟶ S) ≃ (TauCeti.fatRealization (toSemiSimplicial.obj X) ⟶ S) :=
  (piZeroHomEquivGeometricRealizationHom X S).trans (fatToGeometricRealizationPrecompEquiv X S)

/-- `piZeroHomEquivFatRealizationHom X S u` factors as
`fatToGeometricRealization X ≫ piZeroHomEquivGeometricRealizationHom X S u`. -/
@[simp] theorem piZeroHomEquivFatRealizationHom_apply (X : SimplicialObject TopCat.{u})
    (S : TopCat.{u}) [TotallyDisconnectedSpace S] (u : (piZero TopCat.{u}).obj X ⟶ S) :
    piZeroHomEquivFatRealizationHom X S u =
      fatToGeometricRealization X ≫ piZeroHomEquivGeometricRealizationHom X S u :=
  fatToGeometricRealizationPrecompEquiv_apply X S _

/-- Precomposing `piZeroHomEquivFatRealizationHom X S u` with `fatVertex X` recovers
`X.toPiZero ≫ u`. -/
theorem fatVertex_comp_piZeroHomEquivFatRealizationHom
    (X : SimplicialObject TopCat.{u}) (S : TopCat.{u}) [TotallyDisconnectedSpace S]
    (u : (piZero TopCat.{u}).obj X ⟶ S) :
    fatVertex X ≫ piZeroHomEquivFatRealizationHom X S u = X.toPiZero ≫ u := by
  rw [piZeroHomEquivFatRealizationHom_apply, ← Category.assoc,
    fatVertex_comp_fatToGeometricRealization, vertex_comp_piZeroHomEquivGeometricRealizationHom]

/-- `TauCeti.fatRealization (toSemiSimplicial.obj X)` is nonempty iff `X _⦋0⦌` is nonempty. -/
@[simp, grind =] theorem nonempty_fatRealization_iff (X : SimplicialObject TopCat.{u}) :
    Nonempty (TauCeti.fatRealization (toSemiSimplicial.obj X)) ↔ Nonempty (X _⦋0⦌) := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨x₀⟩ ↦ ⟨fatVertex X x₀⟩⟩
  obtain ⟨n, x, _, rfl⟩ :=
    TauCeti.fatRealization.ι_jointly_surjective (toSemiSimplicial.obj X) p
  exact ⟨(toSemiSimplicial.obj X).map (semiInitialVertex n).op x⟩

/-- `geometricRealization X` is nonempty iff `X _⦋0⦌` is nonempty. -/
@[simp, grind =] theorem nonempty_geometricRealization_iff (X : SimplicialObject TopCat.{u}) :
    Nonempty (geometricRealization X) ↔ Nonempty (X _⦋0⦌) := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨x₀⟩ ↦ ⟨geometricRealization.vertex X x₀⟩⟩
  obtain ⟨k, x, _, rfl⟩ := geometricRealization.ι_jointly_surjective X p
  exact ⟨X.map (SimplexCategory.const ⦋0⦌ k 0).op x⟩

/-- `TauCeti.fatRealization (toSemiSimplicial.obj X)` is preconnected iff `geometricRealization X`
is preconnected. -/
theorem preconnectedSpace_fatRealization_iff_geometricRealization
    (X : SimplicialObject TopCat.{u}) :
    PreconnectedSpace (TauCeti.fatRealization (toSemiSimplicial.obj X)) ↔
      PreconnectedSpace (geometricRealization X) := by
  refine ⟨fun hFat ↦ DenseRange.preconnectedSpace
    (fatToGeometricRealization_surjective X).denseRange
    (fatToGeometricRealization X).hom.continuous, fun hThin ↦ ?_⟩
  refine preconnectedSpace_of_forall_constant fun f hf p₁ p₂ ↦ ?_
  let B : TopCat.{u} := TopCat.of (ULift.{u} Bool)
  let h : TauCeti.fatRealization (toSemiSimplicial.obj X) ⟶ B :=
    TopCat.ofHom ⟨fun p ↦ ULift.up (f p), continuous_uliftUp.comp hf⟩
  obtain ⟨g, hg⟩ := (fatToGeometricRealizationPrecompEquiv X B).surjective h
  have hp : h p₁ = h p₂ := by
    have : PreconnectedSpace (geometricRealization X) := hThin
    rw [← hg, fatToGeometricRealizationPrecompEquiv_apply]
    exact g.hom.continuous.isConst_of_preconnectedSpace _ _
  exact congrArg ULift.down hp

/-- `TauCeti.fatRealization (toSemiSimplicial.obj X)` is connected iff `geometricRealization X` is
connected. -/
theorem connectedSpace_fatRealization_iff_geometricRealization
    (X : SimplicialObject TopCat.{u}) :
    ConnectedSpace (TauCeti.fatRealization (toSemiSimplicial.obj X)) ↔
      ConnectedSpace (geometricRealization X) := by
  rw [connectedSpace_iff_clopen, connectedSpace_iff_clopen,
    ← preconnectedSpace_iff_clopen, ← preconnectedSpace_iff_clopen,
    preconnectedSpace_fatRealization_iff_geometricRealization,
    nonempty_fatRealization_iff, nonempty_geometricRealization_iff]

/-- Every point of `TauCeti.fatRealization (toSemiSimplicial.obj X)` is joined by a continuous path
to a point in the image of `fatVertex X`. -/
theorem exists_joined_fatVertex (X : SimplicialObject TopCat.{u})
    (p : TauCeti.fatRealization (toSemiSimplicial.obj X)) :
    ∃ x₀ : X _⦋0⦌, Joined (fatVertex X x₀) p := by
  obtain ⟨n, x, t, rfl⟩ := TauCeti.fatRealization.ι_jointly_surjective _ p
  have : PathConnectedSpace (SemiSimplexCategory.toTop.{u}.obj n) :=
    inferInstanceAs (PathConnectedSpace (SimplexCategory.toTop.{u}.obj _))
  exact ⟨(toSemiSimplicial.obj X).map (semiInitialVertex n).op x,
    fatVertex_map_initial X n x ▸ (PathConnectedSpace.joined _ t).map
      ((TauCeti.fatRealization.ι (toSemiSimplicial.obj X) n).continuous.comp
        (continuous_const.prodMk continuous_id))⟩

/-- If `X _⦋0⦌` is connected, then `TauCeti.fatRealization (toSemiSimplicial.obj X)` is
connected. -/
theorem connectedSpace_fatRealization_of_zero (X : SimplicialObject TopCat.{u})
    [ConnectedSpace (X _⦋0⦌)] :
    ConnectedSpace (TauCeti.fatRealization (toSemiSimplicial.obj X)) := by
  obtain ⟨x₀⟩ : Nonempty (X _⦋0⦌) := inferInstance
  rw [connectedSpace_iff_connectedComponent]
  refine ⟨fatVertex X x₀, Set.eq_univ_of_forall fun p ↦ ?_⟩
  obtain ⟨x₁, hjoin⟩ := exists_joined_fatVertex X p
  have hx : fatVertex X x₁ ∈ connectedComponent (fatVertex X x₀) :=
    (isPreconnected_range (fatVertex X).hom.continuous).subset_connectedComponent
      ⟨x₀, rfl⟩ ⟨x₁, rfl⟩
  exact connectedComponent_eq hx ▸ pathComponent_subset_component _ hjoin

/-- If `X _⦋0⦌` is connected, then `geometricRealization X` is connected. -/
theorem connectedSpace_geometricRealization_of_zero (X : SimplicialObject TopCat.{u})
    [ConnectedSpace (X _⦋0⦌)] : ConnectedSpace (geometricRealization X) :=
  (connectedSpace_fatRealization_iff_geometricRealization X).mp
    (connectedSpace_fatRealization_of_zero X)

/-- If `X _⦋0⦌` is path-connected, then `TauCeti.fatRealization (toSemiSimplicial.obj X)` is
path-connected. -/
theorem pathConnectedSpace_fatRealization_of_zero (X : SimplicialObject TopCat.{u})
    [PathConnectedSpace (X _⦋0⦌)] :
    PathConnectedSpace (TauCeti.fatRealization (toSemiSimplicial.obj X)) where
  nonempty := (nonempty_fatRealization_iff X).mpr inferInstance
  joined p₁ p₂ := by
    obtain ⟨x₁, hj₁⟩ := exists_joined_fatVertex X p₁
    obtain ⟨x₂, hj₂⟩ := exists_joined_fatVertex X p₂
    exact hj₁.symm.trans (((PathConnectedSpace.joined x₁ x₂).map
      (fatVertex X).hom.continuous).trans hj₂)

/-- If `X _⦋0⦌` is path-connected, then `geometricRealization X` is path-connected. -/
theorem pathConnectedSpace_geometricRealization_of_zero (X : SimplicialObject TopCat.{u})
    [PathConnectedSpace (X _⦋0⦌)] : PathConnectedSpace (geometricRealization X) := by
  have : PathConnectedSpace (TauCeti.fatRealization (toSemiSimplicial.obj X)) :=
    pathConnectedSpace_fatRealization_of_zero X
  exact (fatToGeometricRealization_surjective X).pathConnectedSpace
    (fatToGeometricRealization X).hom.continuous
end TotallyDisconnectedAndConnectedness

end CategoryTheory.SimplicialObject

namespace SSet

open CategoryTheory.SimplicialObject

private theorem joined_fatVertex_of_edge (K : SSet.{u}) {x y : K _⦋0⦌} (e : K.Edge x y) :
    Joined (fatVertex (SSet.toSimplicialTop.obj K) (x : (SSet.toSimplicialTop.obj K) _⦋0⦌))
      (fatVertex (SSet.toSimplicialTop.obj K) (y : (SSet.toSimplicialTop.obj K) _⦋0⦌)) := by
  let X := SSet.toSimplicialTop.obj K
  let e' : X _⦋1⦌ := e.edge
  have : PathConnectedSpace (SemiSimplexCategory.toTop.{u}.obj ⦋1⦌ₛ) :=
    inferInstanceAs (PathConnectedSpace (SimplexCategory.toTop.{u}.obj ⦋1⦌))
  have hsrc : X.δ 1 e' = (x : X _⦋0⦌) := e.src_eq
  have htgt : X.δ 0 e' = (y : X _⦋0⦌) := e.tgt_eq
  rw [← hsrc, ← htgt, fatVertex_δ_eq_ι X e' 1, fatVertex_δ_eq_ι X e' 0]
  exact (PathConnectedSpace.joined
    (SimplexCategory.toTop.map (SimplexCategory.δ 1) default :
      SemiSimplexCategory.toTop.{u}.obj ⦋1⦌ₛ)
    (SimplexCategory.toTop.map (SimplexCategory.δ 0) default)).map
    ((TauCeti.fatRealization.ι (toSemiSimplicial.obj X) ⦋1⦌ₛ).continuous.comp
      (continuous_const.prodMk continuous_id))

/-- Canonical bijection between `K.π₀` and `ZerothHomotopy` of the thin geometric realization
`SimplicialObject.geometricRealization (SSet.toSimplicialTop.obj K)`. -/
def π₀EquivZerothHomotopyGeometricRealization (K : SSet.{u}) :
    K.π₀ ≃
      ZerothHomotopy (SimplicialObject.geometricRealization (SSet.toSimplicialTop.obj K)) :=
  (SSet.π₀EquivZerothHomotopy K).trans
    (TopCat.homeoOfIso (SSet.geometricRealizationIso K)).symm.zerothHomotopyCongr

/-- `π₀EquivZerothHomotopyGeometricRealization K` sends `SSet.π₀.mk x` to the path component of
`geometricRealization.vertex (SSet.toSimplicialTop.obj K) x`. -/
@[simp, grind =]
theorem π₀EquivZerothHomotopyGeometricRealization_mk (K : SSet.{u}) (x : K _⦋0⦌) :
    π₀EquivZerothHomotopyGeometricRealization K (SSet.π₀.mk x) =
      dsimp% ZerothHomotopy.mk (geometricRealization.vertex (SSet.toSimplicialTop.obj K) x) := by
  rw [π₀EquivZerothHomotopyGeometricRealization, Equiv.trans_apply, π₀EquivZerothHomotopy_mk,
    Homeomorph.zerothHomotopyCongr_mk]
  change ZerothHomotopy.mk ((SSet.geometricRealizationIso K).inv (toTopPoint x)) = _
  have hp : toTopPoint x = toTopObjMk (X := K) x default := by
    let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
    have h0 : toTopPoint v₀ = toTopObjMk v₀ default :=
      (SimplexCategory.toTopHomeo ⦋0⦌).injective (Subsingleton.elim _ _)
    have hx : (yonedaEquiv.symm x).app (op ⦋0⦌) v₀ = x := by
      rw [yonedaEquiv_symm_app_objEquiv_symm, op_id, K.map_id, types_id_apply]
    rw [← hx, ← toTop_map_toTopPoint, ← toTop_map_toTopObjMk, h0]
  rw [hp, SSet.geometricRealizationIso_inv_toTopObjMk]
  exact congrArg (fun t ↦ ZerothHomotopy.mk
    (geometricRealization.ι (SSet.toSimplicialTop.obj K) ⦋0⦌ (x, t))) (Subsingleton.elim _ _)

/-- Canonical bijection between `K.π₀` and `ZerothHomotopy` of the fat realization
`TauCeti.fatRealization (SimplicialObject.toSemiSimplicial.obj (SSet.toSimplicialTop.obj K))`. -/
def π₀EquivZerothHomotopyFatRealization (K : SSet.{u}) :
    K.π₀ ≃ ZerothHomotopy (TauCeti.fatRealization
      (SimplicialObject.toSemiSimplicial.obj (SSet.toSimplicialTop.obj K))) where
  toFun := SSet.π₀.lift
    (fun x ↦ ZerothHomotopy.mk (fatVertex (SSet.toSimplicialTop.obj K) x))
    fun _ _ e ↦ ZerothHomotopy.sound (joined_fatVertex_of_edge K e).somePath
  invFun := ZerothHomotopy.lift
    (fun p ↦ (π₀EquivZerothHomotopyGeometricRealization K).symm
      (ZerothHomotopy.mk (fatToGeometricRealization (SSet.toSimplicialTop.obj K) p)))
    fun _ _ γ ↦ congrArg (π₀EquivZerothHomotopyGeometricRealization K).symm
      (ZerothHomotopy.sound
        (γ.map (fatToGeometricRealization (SSet.toSimplicialTop.obj K)).hom.continuous))
  left_inv c := by
    induction c using SSet.π₀.rec with | mk x =>
    exact (π₀EquivZerothHomotopyGeometricRealization K).symm_apply_eq.mpr <|
      (congrArg ZerothHomotopy.mk
        (congr($(fatVertex_comp_fatToGeometricRealization (SSet.toSimplicialTop.obj K))
          (x : (SSet.toSimplicialTop.obj K) _⦋0⦌)))).trans
        (π₀EquivZerothHomotopyGeometricRealization_mk K x).symm
  right_inv z := by
    obtain ⟨p, rfl⟩ := ZerothHomotopy.mk_surjective z
    obtain ⟨x₀, hj⟩ := exists_joined_fatVertex (SSet.toSimplicialTop.obj K) p
    rw [← ZerothHomotopy.sound hj.somePath]
    have hsymm : (π₀EquivZerothHomotopyGeometricRealization K).symm
        (ZerothHomotopy.mk (fatToGeometricRealization (SSet.toSimplicialTop.obj K)
          (fatVertex (SSet.toSimplicialTop.obj K) x₀))) = SSet.π₀.mk (x₀ : K _⦋0⦌) :=
      (π₀EquivZerothHomotopyGeometricRealization K).symm_apply_eq.mpr <|
        (congrArg ZerothHomotopy.mk
          (congr($(fatVertex_comp_fatToGeometricRealization
            (SSet.toSimplicialTop.obj K)) x₀))).trans
          (π₀EquivZerothHomotopyGeometricRealization_mk K x₀).symm
    exact congrArg (SSet.π₀.lift _ _) hsymm

/-- `π₀EquivZerothHomotopyFatRealization K` sends `SSet.π₀.mk x` to the path component of
`fatVertex (SSet.toSimplicialTop.obj K) x`. -/
@[simp, grind =] theorem π₀EquivZerothHomotopyFatRealization_mk (K : SSet.{u}) (x : K _⦋0⦌) :
    π₀EquivZerothHomotopyFatRealization K (SSet.π₀.mk x) =
      dsimp% ZerothHomotopy.mk (fatVertex (SSet.toSimplicialTop.obj K) x) := by
  rw [π₀EquivZerothHomotopyFatRealization]; rfl

/-- The map on `ZerothHomotopy` induced by
`fatToGeometricRealization (SSet.toSimplicialTop.obj K)` is bijective for every `K : SSet.{u}`. -/
theorem bijective_zerothHomotopy_fatToGeometricRealization_toSimplicialTop (K : SSet.{u}) :
    Function.Bijective
      (ZerothHomotopy.lift
        (ZerothHomotopy.mk ∘ fatToGeometricRealization (SSet.toSimplicialTop.obj K))
        fun _ _ γ ↦ ZerothHomotopy.sound
          (γ.map (fatToGeometricRealization (SSet.toSimplicialTop.obj K)).hom.continuous)) := by
  refine (Function.Bijective.of_comp_iff _
    (π₀EquivZerothHomotopyFatRealization K).bijective).mp ?_
  have hcomp : (ZerothHomotopy.lift
      (ZerothHomotopy.mk ∘ fatToGeometricRealization (SSet.toSimplicialTop.obj K))
      fun _ _ γ ↦ ZerothHomotopy.sound
        (γ.map (fatToGeometricRealization (SSet.toSimplicialTop.obj K)).hom.continuous)) ∘
      π₀EquivZerothHomotopyFatRealization K =
      π₀EquivZerothHomotopyGeometricRealization K := by
    funext c; induction c using SSet.π₀.rec with | mk x =>
    exact (congrArg ZerothHomotopy.mk
      (congr($(fatVertex_comp_fatToGeometricRealization (SSet.toSimplicialTop.obj K))
        (x : (SSet.toSimplicialTop.obj K) _⦋0⦌)))).trans
      (π₀EquivZerothHomotopyGeometricRealization_mk K x).symm
  exact hcomp.symm ▸ (π₀EquivZerothHomotopyGeometricRealization K).bijective

/-- For `Δ[1]`, the fat realization of `SSet.toSimplicialTop.obj Δ[1]` is path-connected even
though its `0`-simplex space is a discrete `2`-point space. -/
theorem pathConnectedSpace_fatRealization_stdSimplex_one :
    PathConnectedSpace
      (TauCeti.fatRealization
        (SimplicialObject.toSemiSimplicial.obj (SSet.toSimplicialTop.obj (Δ[1] : SSet.{0})))) := by
  rw [pathConnectedSpace_iff_zerothHomotopy]
  have hne : Nonempty ((SSet.toSimplicialTop.obj (Δ[1] : SSet.{0})) _⦋0⦌) :=
    ⟨stdSimplex.obj₀Equiv.symm 0⟩
  let e : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.edge 1 0 1 (Fin.zero_le _)
  have he1 : (Δ[1] : SSet.{0}).δ 1 e = stdSimplex.obj₀Equiv.symm 0 := by ext j; fin_cases j; rfl
  have he0 : (Δ[1] : SSet.{0}).δ 0 e = stdSimplex.obj₀Equiv.symm 1 := by ext j; fin_cases j; rfl
  have h0 (x : (Δ[1] : SSet.{0}) _⦋0⦌) :
      SSet.π₀.mk x = SSet.π₀.mk (stdSimplex.obj₀Equiv.symm 0) := by
    obtain ⟨ix, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases ix
    · rfl
    · exact ((congrArg SSet.π₀.mk he1).symm.trans
        ((SSet.π₀.sound (SSet.Edge.mk e)).trans (congrArg SSet.π₀.mk he0))).symm
  have : Subsingleton (Δ[1] : SSet.{0}).π₀ := ⟨fun a b ↦ by
    induction a using SSet.π₀.rec with | mk x =>
    induction b using SSet.π₀.rec with | mk y => exact (h0 x).trans (h0 y).symm⟩
  exact ⟨⟨ZerothHomotopy.mk (fatVertex _ hne.some)⟩,
    (π₀EquivZerothHomotopyFatRealization (Δ[1] : SSet.{0})).symm.subsingleton⟩

/-- For `(Functor.const _).obj Bool`, the fat realization of `SSet.toSimplicialTop` is not
preconnected. -/
theorem not_preconnectedSpace_fatRealization_const_bool :
    ¬ PreconnectedSpace (TauCeti.fatRealization (SimplicialObject.toSemiSimplicial.obj
        (SSet.toSimplicialTop.obj ((Functor.const SimplexCategoryᵒᵖ).obj Bool)))) := by
  intro hPre
  let X := SSet.toSimplicialTop.obj ((Functor.const SimplexCategoryᵒᵖ).obj Bool)
  have : PreconnectedSpace (geometricRealization X) :=
    (preconnectedSpace_fatRealization_iff_geometricRealization X).mp hPre
  let g : geometricRealization X ⟶ TopCat.of Bool :=
    (geometricRealizationHomTotallyDisconnectedEquiv X (TopCat.of Bool)).symm ⟨𝟙 _, rfl⟩
  have hv : geometricRealization.vertex X ≫ g = 𝟙 (TopCat.of Bool) := by
    have h1 := congrArg Subtype.val
      ((geometricRealizationHomTotallyDisconnectedEquiv X (TopCat.of Bool)).apply_symm_apply
        ⟨𝟙 _, rfl⟩)
    rwa [geometricRealizationHomTotallyDisconnectedEquiv_apply_coe] at h1
  have hconst : g (geometricRealization.vertex X (false : X _⦋0⦌)) =
      g (geometricRealization.vertex X (true : X _⦋0⦌)) :=
    g.hom.continuous.isConst_of_preconnectedSpace _ _
  exact Bool.false_ne_true ((congr($hv (false : X _⦋0⦌))).symm.trans
    (hconst.trans (congr($hv (true : X _⦋0⦌)))))

/-- For `(Functor.const _).obj Bool`, the fat realization of `SSet.toSimplicialTop` has `2` path
components. -/
theorem card_zerothHomotopy_fatRealization_const_bool :
    Nat.card (ZerothHomotopy (TauCeti.fatRealization (SimplicialObject.toSemiSimplicial.obj
      (SSet.toSimplicialTop.obj ((Functor.const SimplexCategoryᵒᵖ).obj Bool))))) = 2 := by
  let K : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool
  let eBool : Bool ≃ K.π₀ := ⟨fun b ↦ SSet.π₀.mk (X := K) b,
    SSet.π₀.lift id fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq, fun _ ↦ rfl,
    fun c ↦ by induction c using SSet.π₀.rec with | mk b => rfl⟩
  rw [← Nat.card_congr (eBool.trans (π₀EquivZerothHomotopyFatRealization K))]; simp

/-- Existential positive witness: a nontrivial discrete simplicial space
(`SSet.toSimplicialTop.obj Δ[1]`) whose `0`-simplex space is `Nontrivial` and whose fat
realization is path-connected. -/
theorem exists_nontrivial_pathConnected_fatRealization :
    ∃ X : SimplicialObject TopCat.{0},
      Nontrivial (X _⦋0⦌) ∧ PathConnectedSpace (TauCeti.fatRealization (toSemiSimplicial.obj X)) :=
  ⟨SSet.toSimplicialTop.obj (Δ[1] : SSet.{0}),
    stdSimplex.obj₀Equiv.nontrivial,
    pathConnectedSpace_fatRealization_stdSimplex_one⟩

/-- Existential negative witness: a nontrivial discrete simplicial space whose `0`-simplex space is
`Nontrivial`, whose fat realization fails to be preconnected, and whose comparison map
`fatToGeometricRealization` is not injective. -/
theorem exists_nontrivial_not_preconnected_fatRealization :
    ∃ X : SimplicialObject TopCat.{0},
      Nontrivial (X _⦋0⦌) ∧
        ¬ PreconnectedSpace (TauCeti.fatRealization (toSemiSimplicial.obj X)) ∧
        ¬ Function.Injective (fatToGeometricRealization X) :=
  ⟨SSet.toSimplicialTop.obj ((Functor.const SimplexCategoryᵒᵖ).obj Bool),
    inferInstanceAs (Nontrivial Bool),
    not_preconnectedSpace_fatRealization_const_bool,
    (injective_fatToGeometricRealization_iff_isEmpty _).not.mpr
      (not_isEmpty_of_nonempty (α := Bool))⟩

end SSet
