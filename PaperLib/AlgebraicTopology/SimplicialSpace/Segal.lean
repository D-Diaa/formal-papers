module

public import PaperLib.AlgebraicTopology.SimplicialObject.Segal
public import PaperLib.Topology.CategoryTheory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.SingularSet
public import TauCeti.AlgebraicTopology.SimplicialObject.Bisimplicial
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

import PaperLib.AlgebraicTopology.SimplexCategory.ActiveInert
import TauCeti.AlgebraicTopology.SimplicialSet.RealizationPiZero
import TauCeti.Topology.Homotopy.HomotopyGroup.Product
import TauCeti.Topology.Homotopy.HomotopyGroup.TotallyDisconnected
import TauCeti.Topology.PathComponent

/-!
# Segal Fiber Products, Weak Segal Spaces, and Singular Bisimplicial Nerves

Segal comparison morphisms, weak Segal spaces, topological-nerve Segality, and singular
bisimplicial sets for simplicial spaces `SimplicialObject TopCat.{u}`:

1. **Products and discrete spaces**: `ContinuousMap.IsWeakHomotopyEquivalence.prodMap` proves binary
   product closure (`prodSimplicialSpace`, `prodSimplicialSpaceFst`, `prodSimplicialSpaceSnd`,
   `isWeakHomotopyEquivalence_prod_map_app`), and
   `ContinuousMap.isWeakHomotopyEquivalence_iff_bijective_of_discrete` characterizes discrete maps.
2. **Segal fiber products and weak Segal spaces (`segalFiberProd`, `segalMap`, `IsWeakSegal`)**:
   `X.segalMap p q : X _⦋p + q⦌ ⟶ X.segalFiberProd p q` equates `X.IsSegal` with levelwise
   isomorphisms (`isSegal_iff_forall_isIso_segalMap`) and defines `X.IsWeakSegal`, with boundary
   isomorphisms (`isWeakSegal_iff_pos`), `instIsWeakSegalOfIsSegal`, closure under isomorphisms,
   `opFunctor`, and binary products, and `exists_pullback_map_not_isWeakHomotopyEquivalence`.
3. **Topological nerves and singular bisimplicial functors**:
   `ComposableArrows.oneHomeomorphOfIsTopologicalCategory` makes `TauCeti.topologicalNerve C` strict
   `1`-Segal and weak Segal; `singularBisimplicial` (and `singularDiag`) preserves limits and
   `IsSegal` and induces `π₀` bijections; `K ⋙ TopCat.discrete` is weak (or strict) Segal iff
   `K.IsSegal`, with `[Nontrivial]` witnesses on `TauCeti.topologicalNerve ℝ` and `Λ[2, 1]`.

## Main declarations

* `ContinuousMap.IsWeakHomotopyEquivalence.prodMap`,
  `ContinuousMap.isWeakHomotopyEquivalence_iff_bijective_of_discrete`
* `CategoryTheory.SimplicialObject.prodSimplicialSpace`, `prodSimplicialSpaceFst`,
  `prodSimplicialSpaceSnd`, `segalFiberProd`, `segalMap`, `IsWeakSegal`,
  `isSegal_iff_forall_isIso_segalMap`, `isWeakSegal_iff_pos`, `instIsWeakSegalOfIsSegal`,
  `segalFiberProdMap`, `segalFiberProdOpIso`, `instIsWeakSegalProd`,
  `exists_pullback_map_not_isWeakHomotopyEquivalence`, `singularBisimplicial`, `singularDiag`,
  `isSegal_comp_discrete_iff`, `isWeakSegal_comp_discrete_iff`,
  `not_discreteTopology_topologicalNerve_real_zero`, `not_surjective_σ_zero_topologicalNerve_real`
* `CategoryTheory.ComposableArrows.oneHomeomorphOfIsTopologicalCategory`,
  `TauCeti.instIsSegalTopologicalNerve`, `TauCeti.isWeakSegal_topologicalNerve`
-/

public section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial Topology

namespace ContinuousMap

/-- Binary Cartesian products preserve weak homotopy equivalences of topological spaces. -/
theorem IsWeakHomotopyEquivalence.prodMap {A A' B B' : Type*}
    [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B] [TopologicalSpace B']
    {f : C(A, A')} {g : C(B, B')}
    (hf : f.IsWeakHomotopyEquivalence) (hg : g.IsWeakHomotopyEquivalence) :
    (f.prodMap g).IsWeakHomotopyEquivalence where
  exists_joined := fun ⟨a', b'⟩ ↦
    let ⟨a, ha⟩ := hf.exists_joined a'; let ⟨b, hb⟩ := hg.exists_joined b'
    ⟨(a, b), ha.prod hb⟩
  bijective n := fun ⟨a, b⟩ ↦ by
    have hcomm : ⇑(HomotopyGroup.prodEquiv (f a) (g b)) ∘
          HomotopyGroup.map (N := Fin n) (f.prodMap g) rfl =
        _root_.Prod.map (HomotopyGroup.map (N := Fin n) f rfl)
          (HomotopyGroup.map (N := Fin n) g rfl) ∘
          ⇑(HomotopyGroup.prodEquiv a b) := funext fun z ↦
      Prod.ext
        (by rw [Function.comp_apply, HomotopyGroup.prodEquiv_apply (f a) (g b), Function.comp_apply,
              _root_.Prod.map_fst, HomotopyGroup.prodEquiv_apply a b]
            exact (HomotopyGroup.map_comp_apply _ rfl _ rfl z).trans ((HomotopyGroup.map_congr
              (f₁ := ContinuousMap.fst.comp (f.prodMap g)) (f₂ := f.comp ContinuousMap.fst)
              rfl _ _ z).trans (HomotopyGroup.map_comp_apply f rfl ContinuousMap.fst rfl z).symm))
        (by rw [Function.comp_apply, HomotopyGroup.prodEquiv_apply (f a) (g b), Function.comp_apply,
              _root_.Prod.map_snd, HomotopyGroup.prodEquiv_apply a b]
            exact (HomotopyGroup.map_comp_apply _ rfl _ rfl z).trans ((HomotopyGroup.map_congr
              (f₁ := ContinuousMap.snd.comp (f.prodMap g)) (f₂ := g.comp ContinuousMap.snd)
              rfl _ _ z).trans (HomotopyGroup.map_comp_apply g rfl ContinuousMap.snd rfl z).symm))
    exact ((HomotopyGroup.prodEquiv (f a) (g b)).bijective.of_comp_iff' _).mp
      (hcomm ▸ ((hf.bijective n a).prodMap (hg.bijective n b)).comp
        (HomotopyGroup.prodEquiv a b).bijective)

/-- A continuous map between discrete spaces is a weak homotopy equivalence iff it is bijective. -/
theorem isWeakHomotopyEquivalence_iff_bijective_of_discrete {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology A] [DiscreteTopology B]
    (f : C(A, B)) : f.IsWeakHomotopyEquivalence ↔ Function.Bijective f := by
  refine ⟨fun hf ↦ ⟨fun a₁ a₂ hab ↦
      (hf.joined_iff.mp (hab ▸ Joined.refl (f a₁))).eq_of_totallyDisconnectedSpace, fun b ↦ ?_⟩,
    fun ⟨hinj, hsurj⟩ ↦ isWeakHomotopyEquivalence_of_totallyDisconnectedSpace f
      (fun b ↦ let ⟨a, ha⟩ := hsurj b; ⟨a, ha ▸ Joined.refl (f a)⟩)
      (fun _ _ h ↦ hinj h.eq_of_totallyDisconnectedSpace)
      (fun _ _ ↦ inferInstance)⟩
  obtain ⟨a, ha⟩ := hf.exists_joined b
  exact ⟨a, ha.eq_of_totallyDisconnectedSpace⟩

end ContinuousMap

namespace CategoryTheory.SimplicialObject

open _root_.SimplicialObject (opFunctor opObjIso opFunctor_obj_map opFunctorCompOpFunctorIso)

/-- Explicit levelwise Cartesian product `⦋n⦌ ↦ TopCat.of (X.obj n × Y.obj n)`. -/
@[expose] def prodSimplicialSpace (X Y : SimplicialObject TopCat.{u}) :
    SimplicialObject TopCat.{u} where
  obj n := TopCat.of (X.obj n × Y.obj n)
  map f := TopCat.ofHom ((X.map f).hom.prodMap (Y.map f).hom)
  map_id n := ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ ↦
    Prod.ext (ConcreteCategory.congr_hom (X.map_id n) x) (ConcreteCategory.congr_hom (Y.map_id n) y)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ ↦
    Prod.ext (ConcreteCategory.congr_hom (X.map_comp f g) x)
      (ConcreteCategory.congr_hom (Y.map_comp f g) y)

/-- Object evaluation of `prodSimplicialSpace X Y` at `n` is `TopCat.of (X.obj n × Y.obj n)`. -/
@[grind =] theorem prodSimplicialSpace_obj (X Y : SimplicialObject TopCat.{u})
    (n : SimplexCategoryᵒᵖ) :
    (prodSimplicialSpace X Y).obj n = TopCat.of (X.obj n × Y.obj n) := rfl

/-- Morphism action of `prodSimplicialSpace X Y` acts componentwise as `(X.map f, Y.map f)`. -/
@[simp, grind =] theorem prodSimplicialSpace_map_apply (X Y : SimplicialObject TopCat.{u})
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (z : (prodSimplicialSpace X Y).obj n) :
    (prodSimplicialSpace X Y).map f z = (X.map f z.1, Y.map f z.2) := rfl

/-- First projection `prodSimplicialSpace X Y ⟶ X` of a levelwise product of simplicial spaces. -/
@[expose] def prodSimplicialSpaceFst (X Y : SimplicialObject TopCat.{u}) :
    prodSimplicialSpace X Y ⟶ X where
  app _ := TopCat.ofHom ⟨_root_.Prod.fst, continuous_fst⟩

/-- Component evaluation of `prodSimplicialSpaceFst X Y` returns `z.1`. -/
@[simp, grind =] theorem prodSimplicialSpaceFst_app_apply (X Y : SimplicialObject TopCat.{u})
    (n : SimplexCategoryᵒᵖ) (z : (prodSimplicialSpace X Y).obj n) :
    (prodSimplicialSpaceFst X Y).app n z = z.1 := rfl

/-- Second projection `prodSimplicialSpace X Y ⟶ Y` of a levelwise product of simplicial spaces. -/
@[expose] def prodSimplicialSpaceSnd (X Y : SimplicialObject TopCat.{u}) :
    prodSimplicialSpace X Y ⟶ Y where
  app _ := TopCat.ofHom ⟨_root_.Prod.snd, continuous_snd⟩

/-- Component evaluation of `prodSimplicialSpaceSnd X Y` returns `z.2`. -/
@[simp, grind =] theorem prodSimplicialSpaceSnd_app_apply (X Y : SimplicialObject TopCat.{u})
    (n : SimplexCategoryᵒᵖ) (z : (prodSimplicialSpace X Y).obj n) :
    (prodSimplicialSpaceSnd X Y).app n z = z.2 := rfl

/-- Levelwise product of two morphisms `Φ : X ⟶ Y` and `Ψ : X' ⟶ Y'` of simplicial spaces. -/
@[expose] def prodSimplicialSpaceMap {X X' Y Y' : SimplicialObject TopCat.{u}}
    (Φ : X ⟶ Y) (Ψ : X' ⟶ Y') : prodSimplicialSpace X X' ⟶ prodSimplicialSpace Y Y' where
  app n := TopCat.ofHom ((Φ.app n).hom.prodMap (Ψ.app n).hom)
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ ↦
    Prod.ext (ConcreteCategory.congr_hom (Φ.naturality φ) x)
      (ConcreteCategory.congr_hom (Ψ.naturality φ) y)

/-- Component evaluation of `prodSimplicialSpaceMap Φ Ψ` acts componentwise on `(z.1, z.2)`. -/
@[simp, grind =] theorem prodSimplicialSpaceMap_app_apply {X X' Y Y' : SimplicialObject TopCat.{u}}
    (Φ : X ⟶ Y) (Ψ : X' ⟶ Y') (n : SimplexCategoryᵒᵖ)
    (z : (prodSimplicialSpace X X').obj n) :
    (prodSimplicialSpaceMap Φ Ψ).app n z = (Φ.app n z.1, Ψ.app n z.2) := rfl

private def prodSimplicialSpaceIsLimit (X Y : SimplicialObject TopCat.{u}) :
    Limits.IsLimit
      (Limits.BinaryFan.mk (prodSimplicialSpaceFst X Y) (prodSimplicialSpaceSnd X Y)) :=
  Limits.BinaryFan.IsLimit.mk _
    (fun f g ↦ { app n := TopCat.ofHom ⟨fun z ↦ (f.app n z, g.app n z),
                    (f.app n).hom.continuous.prodMk (g.app n).hom.continuous⟩
                 naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun z ↦
                   Prod.ext (ConcreteCategory.congr_hom (f.naturality φ) z)
                     (ConcreteCategory.congr_hom (g.naturality φ) z) })
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ h₁ h₂ ↦ NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) z)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) z)))

/-- Canonical isomorphism between `X ⨯ Y` and `prodSimplicialSpace X Y`. -/
noncomputable def prodSimplicialSpaceIso (X Y : SimplicialObject TopCat.{u}) :
    X ⨯ Y ≅ prodSimplicialSpace X Y :=
  Limits.IsLimit.conePointUniqueUpToIso (Limits.limit.isLimit _) (prodSimplicialSpaceIsLimit X Y)

/-- Levelwise weak homotopy equivalences are closed under `prodSimplicialSpaceMap`. -/
theorem isWeakHomotopyEquivalence_prodSimplicialSpaceMap_app
    {X X' Y Y' : SimplicialObject TopCat.{u}} {Φ : X ⟶ Y} {Ψ : X' ⟶ Y'}
    (hΦ : ∀ n : ℕ, (Φ.app (op ⦋n⦌)).hom.IsWeakHomotopyEquivalence)
    (hΨ : ∀ n : ℕ, (Ψ.app (op ⦋n⦌)).hom.IsWeakHomotopyEquivalence) (n : ℕ) :
    ((prodSimplicialSpaceMap Φ Ψ).app (op ⦋n⦌)).hom.IsWeakHomotopyEquivalence :=
  (hΦ n).prodMap (hΨ n)

/-- Levelwise weak homotopy equivalences are closed under `Limits.prod.map Φ Ψ`. -/
theorem isWeakHomotopyEquivalence_prod_map_app
    {X X' Y Y' : SimplicialObject TopCat.{u}} {Φ : X ⟶ Y} {Ψ : X' ⟶ Y'}
    (hΦ : ∀ n : ℕ, (Φ.app (op ⦋n⦌)).hom.IsWeakHomotopyEquivalence)
    (hΨ : ∀ n : ℕ, (Ψ.app (op ⦋n⦌)).hom.IsWeakHomotopyEquivalence) (n : ℕ) :
    ((Limits.prod.map Φ Ψ).app (op ⦋n⦌)).hom.IsWeakHomotopyEquivalence := by
  have hfst (A B : SimplicialObject TopCat.{u}) :
      (prodSimplicialSpaceIso A B).hom ≫ prodSimplicialSpaceFst A B = Limits.prod.fst :=
    Limits.IsLimit.conePointUniqueUpToIso_hom_comp (Limits.limit.isLimit _)
      (prodSimplicialSpaceIsLimit A B) ⟨WalkingPair.left⟩
  have hsnd (A B : SimplicialObject TopCat.{u}) :
      (prodSimplicialSpaceIso A B).hom ≫ prodSimplicialSpaceSnd A B = Limits.prod.snd :=
    Limits.IsLimit.conePointUniqueUpToIso_hom_comp (Limits.limit.isLimit _)
      (prodSimplicialSpaceIsLimit A B) ⟨WalkingPair.right⟩
  have hnat : Limits.prod.map Φ Ψ ≫ (prodSimplicialSpaceIso Y Y').hom =
      (prodSimplicialSpaceIso X X').hom ≫ prodSimplicialSpaceMap Φ Ψ := by
    refine (prodSimplicialSpaceIsLimit Y Y').hom_ext fun j ↦ ?_; rcases j with ⟨⟨⟩⟩
    · change (Limits.prod.map Φ Ψ ≫ (prodSimplicialSpaceIso Y Y').hom) ≫
          prodSimplicialSpaceFst Y Y' =
        ((prodSimplicialSpaceIso X X').hom ≫ prodSimplicialSpaceMap Φ Ψ) ≫
          prodSimplicialSpaceFst Y Y'
      rw [Category.assoc, hfst, Limits.prod.map_fst, Category.assoc,
        show prodSimplicialSpaceMap Φ Ψ ≫ prodSimplicialSpaceFst Y Y' =
          prodSimplicialSpaceFst X X' ≫ Φ from rfl, ← Category.assoc, hfst]
    · change (Limits.prod.map Φ Ψ ≫ (prodSimplicialSpaceIso Y Y').hom) ≫
          prodSimplicialSpaceSnd Y Y' =
        ((prodSimplicialSpaceIso X X').hom ≫ prodSimplicialSpaceMap Φ Ψ) ≫
          prodSimplicialSpaceSnd Y Y'
      rw [Category.assoc, hsnd, Limits.prod.map_snd, Category.assoc,
        show prodSimplicialSpaceMap Φ Ψ ≫ prodSimplicialSpaceSnd Y Y' =
          prodSimplicialSpaceSnd X X' ≫ Ψ from rfl, ← Category.assoc, hsnd]
  let iX : (X ⨯ X') _⦋n⦌ ⟶ (prodSimplicialSpace X X') _⦋n⦌ :=
    (prodSimplicialSpaceIso X X').hom.app (op ⦋n⦌)
  let iY : (Y ⨯ Y') _⦋n⦌ ⟶ (prodSimplicialSpace Y Y') _⦋n⦌ :=
    (prodSimplicialSpaceIso Y Y').hom.app (op ⦋n⦌)
  have heX : iX.hom.IsWeakHomotopyEquivalence :=
    (TauCeti.TopCat.mem_weakEquivalences_iff _).mp
      (TauCeti.TopCat.weakEquivalences.of_isIso ((prodSimplicialSpaceIso X X').app (op ⦋n⦌)).hom)
  have heY : iY.hom.IsWeakHomotopyEquivalence :=
    (TauCeti.TopCat.mem_weakEquivalences_iff _).mp
      (TauCeti.TopCat.weakEquivalences.of_isIso ((prodSimplicialSpaceIso Y Y').app (op ⦋n⦌)).hom)
  have hcomm : iY.hom.comp ((Limits.prod.map Φ Ψ).app (op ⦋n⦌)).hom =
      ((prodSimplicialSpaceMap Φ Ψ).app (op ⦋n⦌)).hom.comp iX.hom :=
    congrArg TopCat.Hom.hom (NatTrans.congr_app hnat (op ⦋n⦌))
  refine heY.of_postcomp ?_; rw [hcomm]; exact ((hΦ n).prodMap (hΨ n)).comp heX

/-- Concrete fiber product `{(u, v) ∈ X _⦋p⦌ × X _⦋q⦌ | ℓ_p(u) = r_q(v)}` of `X`. -/
@[expose] def segalFiberProd (X : SimplicialObject TopCat.{u}) (p q : ℕ) : TopCat.{u} :=
  TopCat.of { z : X _⦋p⦌ × X _⦋q⦌ // X.finalVertexMap p z.1 = X.initialVertexMap q z.2 }

/-- Definitional formula for `CategoryTheory.SimplicialObject.segalFiberProd`. -/
theorem segalFiberProd_def (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    X.segalFiberProd p q = TopCat.of
      { z : X _⦋p⦌ × X _⦋q⦌ // X.finalVertexMap p z.1 = X.initialVertexMap q z.2 } := rfl

/-- First projection `X.segalFiberProd p q ⟶ X _⦋p⦌`. -/
@[expose] def segalFiberProdFst (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    X.segalFiberProd p q ⟶ X _⦋p⦌ :=
  TopCat.ofHom ⟨fun z ↦ z.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- Definitional formula for `CategoryTheory.SimplicialObject.segalFiberProdFst`. -/
theorem segalFiberProdFst_def (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    X.segalFiberProdFst p q =
      TopCat.ofHom ⟨fun z ↦ z.1.1, continuous_fst.comp continuous_subtype_val⟩ := rfl

/-- Evaluation of `X.segalFiberProdFst p q` returns the first coordinate `z.1.1`. -/
@[simp, grind =] theorem segalFiberProdFst_apply (X : SimplicialObject TopCat.{u}) (p q : ℕ)
    (z : X.segalFiberProd p q) : X.segalFiberProdFst p q z = z.1.1 := rfl

/-- Second projection `X.segalFiberProd p q ⟶ X _⦋q⦌`. -/
@[expose] def segalFiberProdSnd (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    X.segalFiberProd p q ⟶ X _⦋q⦌ :=
  TopCat.ofHom ⟨fun z ↦ z.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- Definitional formula for `CategoryTheory.SimplicialObject.segalFiberProdSnd`. -/
theorem segalFiberProdSnd_def (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    X.segalFiberProdSnd p q =
      TopCat.ofHom ⟨fun z ↦ z.1.2, continuous_snd.comp continuous_subtype_val⟩ := rfl

/-- Evaluation of `X.segalFiberProdSnd p q` returns the second coordinate `z.1.2`. -/
@[simp, grind =] theorem segalFiberProdSnd_apply (X : SimplicialObject TopCat.{u}) (p q : ℕ)
    (z : X.segalFiberProd p q) : X.segalFiberProdSnd p q z = z.1.2 := rfl

/-- `X.segalFiberProd p q` is a pullback in `TopCat.{u}` over `finalVertexMap` and
`initialVertexMap`. -/
theorem isPullback_segalFiberProd (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    IsPullback (X.segalFiberProdFst p q) (X.segalFiberProdSnd p q)
      (X.finalVertexMap p) (X.initialVertexMap q) :=
  IsPullback.of_isLimit (TopCat.pullbackConeIsLimit (X.finalVertexMap p) (X.initialVertexMap q))

/-- Canonical isomorphism `Limits.pullback (X.finalVertexMap p) (X.initialVertexMap q) ≅
X.segalFiberProd p q`. -/
noncomputable def pullbackIsoSegalFiberProd (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    Limits.pullback (X.finalVertexMap p) (X.initialVertexMap q) ≅ X.segalFiberProd p q :=
  TopCat.pullbackIsoProdSubtype (X.finalVertexMap p) (X.initialVertexMap q)

/-- Composing `(X.pullbackIsoSegalFiberProd p q).inv` with `pullback.fst` gives
`X.segalFiberProdFst p q`. -/
@[reassoc (attr := simp)] theorem pullbackIsoSegalFiberProd_inv_fst
    (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    (X.pullbackIsoSegalFiberProd p q).inv ≫ Limits.pullback.fst _ _ = X.segalFiberProdFst p q :=
  TopCat.pullbackIsoProdSubtype_inv_fst (X.finalVertexMap p) (X.initialVertexMap q)

/-- Composing `(X.pullbackIsoSegalFiberProd p q).inv` with `pullback.snd` gives
`X.segalFiberProdSnd p q`. -/
@[reassoc (attr := simp)] theorem pullbackIsoSegalFiberProd_inv_snd
    (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    (X.pullbackIsoSegalFiberProd p q).inv ≫ Limits.pullback.snd _ _ = X.segalFiberProdSnd p q :=
  TopCat.pullbackIsoProdSubtype_inv_snd (X.finalVertexMap p) (X.initialVertexMap q)

/-- The `(p, q)` Segal comparison morphism `X _⦋p + q⦌ ⟶ X.segalFiberProd p q`. -/
@[expose] def segalMap (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    X _⦋p + q⦌ ⟶ X.segalFiberProd p q :=
  TopCat.ofHom ⟨fun x ↦ ⟨(X.frontSubintervalMap p q x, X.backSubintervalMap p q x),
      ConcreteCategory.congr_hom (X.segalCommSq p q).w x⟩,
    ((X.frontSubintervalMap p q).hom.continuous.prodMk
      (X.backSubintervalMap p q).hom.continuous).subtype_mk _⟩

/-- Definitional formula for `CategoryTheory.SimplicialObject.segalMap`. -/
theorem segalMap_def (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    X.segalMap p q = TopCat.ofHom ⟨fun x ↦ ⟨(X.frontSubintervalMap p q x,
      X.backSubintervalMap p q x), ConcreteCategory.congr_hom (X.segalCommSq p q).w x⟩,
      ((X.frontSubintervalMap p q).hom.continuous.prodMk
        (X.backSubintervalMap p q).hom.continuous).subtype_mk _⟩ := rfl

/-- Underlying pair of `X.segalMap p q x` is `(frontSubintervalMap, backSubintervalMap)`. -/
@[simp, grind =] theorem segalMap_apply_coe (X : SimplicialObject TopCat.{u}) (p q : ℕ)
    (x : X _⦋p + q⦌) :
    Subtype.val (X.segalMap p q x) = (X.frontSubintervalMap p q x, X.backSubintervalMap p q x) :=
  rfl

/-- Composing `X.segalMap p q` with `segalFiberProdFst p q` gives `frontSubintervalMap p q`. -/
@[reassoc (attr := simp)] theorem segalMap_comp_fst (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    X.segalMap p q ≫ X.segalFiberProdFst p q = X.frontSubintervalMap p q := rfl

/-- Composing `X.segalMap p q` with `segalFiberProdSnd p q` gives `backSubintervalMap p q`. -/
@[reassoc (attr := simp)] theorem segalMap_comp_snd (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    X.segalMap p q ≫ X.segalFiberProdSnd p q = X.backSubintervalMap p q := rfl

private theorem isPullback_segal_iff_isIso_segalMap (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    IsPullback (X.frontSubintervalMap p q) (X.backSubintervalMap p q)
        (X.finalVertexMap p) (X.initialVertexMap q) ↔ IsIso (X.segalMap p q) := by
  have hpb := X.isPullback_segalFiberProd p q
  exact ⟨fun h ↦ ⟨⟨h.lift (X.segalFiberProdFst p q) (X.segalFiberProdSnd p q) hpb.w,
      h.hom_ext (by simp) (by simp), hpb.hom_ext (by simp) (by simp)⟩⟩,
    fun _ ↦ hpb.of_iso' (asIso (X.segalMap p q)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)⟩

/-- `X` is strict `1`-Segal iff `X.segalMap p q` is an isomorphism for all `p, q : ℕ`. -/
theorem isSegal_iff_forall_isIso_segalMap (X : SimplicialObject TopCat.{u}) :
    X.IsSegal ↔ ∀ p q : ℕ, IsIso (X.segalMap p q) := by
  rw [isSegal_iff]
  exact forall_congr' fun p ↦ forall_congr' fun q ↦ X.isPullback_segal_iff_isIso_segalMap p q

/-- For every simplicial space `X` and `q : ℕ`, `X.segalMap 0 q` is an isomorphism. -/
instance isIso_segalMap_zero_left (X : SimplicialObject TopCat.{u}) (q : ℕ) :
    IsIso (X.segalMap 0 q) :=
  (X.isPullback_segal_iff_isIso_segalMap 0 q).mp (isPullback_segal_zero_left X q)

/-- For every simplicial space `X` and `p : ℕ`, `X.segalMap p 0` is an isomorphism. -/
instance isIso_segalMap_zero_right (X : SimplicialObject TopCat.{u}) (p : ℕ) :
    IsIso (X.segalMap p 0) :=
  (X.isPullback_segal_iff_isIso_segalMap p 0).mp (isPullback_segal_zero_right X p)

/-- A simplicial space `X` is *weak Segal* if every `X.segalMap p q` is a weak homotopy
equivalence. -/
class IsWeakSegal (X : SimplicialObject TopCat.{u}) : Prop where
  /-- Every `(p, q)` Segal comparison morphism of `X` is a weak homotopy equivalence. -/
  isWeakHomotopyEquivalence_segalMap (p q : ℕ) : (X.segalMap p q).hom.IsWeakHomotopyEquivalence

/-- Characterization of `X.IsWeakSegal` as `IsWeakHomotopyEquivalence` of every `X.segalMap p q`. -/
@[simp, grind =] theorem isWeakSegal_iff (X : SimplicialObject TopCat.{u}) :
    X.IsWeakSegal ↔ ∀ p q : ℕ, (X.segalMap p q).hom.IsWeakHomotopyEquivalence :=
  ⟨fun h ↦ h.isWeakHomotopyEquivalence_segalMap, fun h ↦ ⟨h⟩⟩

/-- `X` is weak Segal iff `X.segalMap (p + 1) (q + 1)` is a weak homotopy equivalence for all
`p, q`. -/
theorem isWeakSegal_iff_pos (X : SimplicialObject TopCat.{u}) :
    X.IsWeakSegal ↔
      ∀ p q : ℕ, (X.segalMap (p + 1) (q + 1)).hom.IsWeakHomotopyEquivalence := by
  rw [isWeakSegal_iff]; refine ⟨fun h p q ↦ h (p + 1) (q + 1), fun h p q ↦ ?_⟩
  cases p with
  | zero =>
    exact (TauCeti.TopCat.mem_weakEquivalences_iff _).mp
      (TauCeti.TopCat.weakEquivalences.of_isIso (X.segalMap 0 q))
  | succ p => cases q with
    | zero =>
      exact (TauCeti.TopCat.mem_weakEquivalences_iff _).mp
        (TauCeti.TopCat.weakEquivalences.of_isIso (X.segalMap (p + 1) 0))
    | succ q => exact h p q

/-- Every strict `1`-Segal simplicial space is a weak Segal space. -/
instance instIsWeakSegalOfIsSegal (X : SimplicialObject TopCat.{u}) [X.IsSegal] :
    X.IsWeakSegal where
  isWeakHomotopyEquivalence_segalMap p q := by
    have : IsIso (X.segalMap p q) := (isSegal_iff_forall_isIso_segalMap X).mp ‹_› p q
    exact (TauCeti.TopCat.mem_weakEquivalences_iff _).mp
      (TauCeti.TopCat.weakEquivalences.of_isIso (X.segalMap p q))

/-- Every constant simplicial space `(SimplicialObject.const TopCat.{u}).obj A` is weak Segal. -/
theorem isWeakSegal_const (A : TopCat.{u}) :
    IsWeakSegal ((SimplicialObject.const TopCat.{u}).obj A) := inferInstance

/-- The Čech nerve `f.cechNerve` of any morphism `f : Arrow TopCat.{u}` is weak Segal. -/
theorem isWeakSegal_cechNerve (f : Arrow TopCat.{u}) : IsWeakSegal f.cechNerve := inferInstance

/-- The Čech nerve `cechNerveTerminalFrom A` of any space `A : TopCat.{u}` is weak Segal. -/
theorem isWeakSegal_cechNerveTerminalFrom (A : TopCat.{u}) :
    IsWeakSegal (cechNerveTerminalFrom A) := inferInstance

/-- Functorial action of a simplicial-space morphism `φ : X ⟶ Y` on `segalFiberProd`. -/
@[expose] def segalFiberProdMap {X Y : SimplicialObject TopCat.{u}} (φ : X ⟶ Y) (p q : ℕ) :
    X.segalFiberProd p q ⟶ Y.segalFiberProd p q :=
  TopCat.ofHom ⟨fun z ↦ ⟨(φ.app (op ⦋p⦌) z.1.1, φ.app (op ⦋q⦌) z.1.2),
      (ConcreteCategory.congr_hom (app_comp_finalVertexMap φ p) z.1.1).trans
        ((congrArg (φ.app (op ⦋0⦌)) z.2).trans
          (ConcreteCategory.congr_hom (app_comp_initialVertexMap φ q) z.1.2).symm)⟩,
    (((φ.app (op ⦋p⦌)).hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((φ.app (op ⦋q⦌)).hom.continuous.comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

/-- Underlying pair of `segalFiberProdMap φ p q z` is `(φ.app _ z.1.1, φ.app _ z.1.2)`. -/
@[simp, grind =] theorem segalFiberProdMap_apply_coe {X Y : SimplicialObject TopCat.{u}}
    (φ : X ⟶ Y) (p q : ℕ) (z : X.segalFiberProd p q) :
    Subtype.val (segalFiberProdMap φ p q z) =
      (φ.app (op ⦋p⦌) z.1.1, φ.app (op ⦋q⦌) z.1.2) := rfl

/-- Identity law for `segalFiberProdMap`. -/
@[simp, grind =] theorem segalFiberProdMap_id (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    segalFiberProdMap (𝟙 X) p q = 𝟙 (X.segalFiberProd p q) := rfl

/-- Composition law for `segalFiberProdMap`. -/
@[simp, grind =] theorem segalFiberProdMap_comp {X Y Z : SimplicialObject TopCat.{u}}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) (p q : ℕ) :
    segalFiberProdMap (φ ≫ ψ) p q = segalFiberProdMap φ p q ≫ segalFiberProdMap ψ p q := rfl

/-- Naturality of `segalMap p q` with respect to a morphism `φ : X ⟶ Y`. -/
@[reassoc (attr := simp)] theorem app_comp_segalMap {X Y : SimplicialObject TopCat.{u}}
    (φ : X ⟶ Y) (p q : ℕ) :
    φ.app (op ⦋p + q⦌) ≫ Y.segalMap p q = X.segalMap p q ≫ segalFiberProdMap φ p q := by
  ext x
  exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom (app_comp_frontSubintervalMap φ p q) x)
    (ConcreteCategory.congr_hom (app_comp_backSubintervalMap φ p q) x))

/-- Weak Segal spaces are invariant under isomorphisms of simplicial spaces. -/
theorem IsWeakSegal.of_iso {X Y : SimplicialObject TopCat.{u}} [X.IsWeakSegal] (e : X ≅ Y) :
    Y.IsWeakSegal where
  isWeakHomotopyEquivalence_segalMap p q := by
    let eFP : X.segalFiberProd p q ≅ Y.segalFiberProd p q :=
      { hom := segalFiberProdMap e.hom p q, inv := segalFiberProdMap e.inv p q
        hom_inv_id := by rw [← segalFiberProdMap_comp, e.hom_inv_id, segalFiberProdMap_id]
        inv_hom_id := by rw [← segalFiberProdMap_comp, e.inv_hom_id, segalFiberProdMap_id] }
    have he₁ : (e.hom.app (op ⦋p + q⦌)).hom.IsWeakHomotopyEquivalence :=
      (TauCeti.TopCat.mem_weakEquivalences_iff _).mp
        (TauCeti.TopCat.weakEquivalences.of_isIso (e.app (op ⦋p + q⦌)).hom)
    have : IsIso eFP.hom := eFP.isIso_hom
    have he₂ : (segalFiberProdMap e.hom p q).hom.IsWeakHomotopyEquivalence :=
      (TauCeti.TopCat.mem_weakEquivalences_iff _).mp
        (TauCeti.TopCat.weakEquivalences.of_isIso eFP.hom)
    have hcomm : (Y.segalMap p q).hom.comp (e.hom.app (op ⦋p + q⦌)).hom =
        (segalFiberProdMap e.hom p q).hom.comp (X.segalMap p q).hom :=
      congrArg TopCat.Hom.hom (app_comp_segalMap e.hom p q)
    refine he₁.of_precomp ?_; rw [hcomm]
    exact he₂.comp (IsWeakSegal.isWeakHomotopyEquivalence_segalMap p q)

/-- Isomorphic simplicial spaces satisfy `IsWeakSegal` simultaneously. -/
theorem isWeakSegal_iff_of_iso {X Y : SimplicialObject TopCat.{u}} (e : X ≅ Y) :
    X.IsWeakSegal ↔ Y.IsWeakSegal :=
  ⟨fun _ ↦ IsWeakSegal.of_iso e, fun _ ↦ IsWeakSegal.of_iso e.symm⟩

private theorem opFunctor_obj_map_subinterval_top (X : SimplicialObject TopCat.{u}) {n n' : ℕ}
    (j l j' : ℕ) (hjl : j + l ≤ n) (hn : n' = n) (hj' : n - (j + l) = j') :
    ((opFunctor.obj X).map (SimplexCategory.subinterval j l hjl).op :
        (opFunctor.obj X) _⦋n⦌ ⟶ (opFunctor.obj X) _⦋l⦌) ≫ opObjIso.hom =
      opObjIso.hom ≫ X.map (CategoryTheory.eqToHom (congrArg SimplexCategory.mk hn)).op ≫
        (X.map (SimplexCategory.subinterval j' l (by omega)).op : X _⦋n'⦌ ⟶ X _⦋l⦌) := by
  subst hn
  have hsub := (SimplexCategory.rev_map_subinterval j l hjl).trans
    ((SimplexCategory.subinterval_eq_iff _ (by omega)).mpr hj')
  rw [opFunctor_obj_map, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    eqToHom_refl, op_id, X.map_id, Category.id_comp]
  exact congrArg (fun g : ⦋l⦌ ⟶ ⦋n'⦌ ↦
    opObjIso.hom ≫ (X.map g.op : X _⦋n'⦌ ⟶ X _⦋l⦌)) hsub

/-- Orientation reversal swaps factors, identifying `(opFunctor.obj X).segalFiberProd p q` with
`X.segalFiberProd q p`. -/
noncomputable def segalFiberProdOpIso (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    (opFunctor.obj X).segalFiberProd p q ≅ X.segalFiberProd q p :=
  have hfin (r : ℕ) : (opFunctor.obj X).finalVertexMap r ≫ opObjIso.hom =
      opObjIso.hom ≫ X.initialVertexMap r := by
    simpa [finalVertexMap_def, initialVertexMap_def] using
      opFunctor_obj_map_subinterval_top X r 0 0 le_rfl rfl (by omega)
  have hinit (r : ℕ) : (opFunctor.obj X).initialVertexMap r ≫ opObjIso.hom =
      opObjIso.hom ≫ X.finalVertexMap r := by
    simpa [initialVertexMap_def, finalVertexMap_def] using
      opFunctor_obj_map_subinterval_top X 0 0 r (Nat.zero_le r) rfl (by omega)
  { hom := (X.isPullback_segalFiberProd q p).flip.lift
      ((opFunctor.obj X).segalFiberProdFst p q ≫ opObjIso.hom)
      ((opFunctor.obj X).segalFiberProdSnd p q ≫ opObjIso.hom)
      (by rw [Category.assoc, ← hfin, ((opFunctor.obj X).isPullback_segalFiberProd p q).w_assoc,
            hinit, Category.assoc])
    inv := ((opFunctor.obj X).isPullback_segalFiberProd p q).lift
      (X.segalFiberProdSnd q p ≫ opObjIso.inv) (X.segalFiberProdFst q p ≫ opObjIso.inv)
      (by rw [← cancel_mono (opObjIso (X := X) (n := op ⦋0⦌)).hom]
          simp only [Category.assoc, hfin, hinit, Iso.inv_hom_id_assoc]
          exact (X.isPullback_segalFiberProd q p).flip.w)
    hom_inv_id := ((opFunctor.obj X).isPullback_segalFiberProd p q).hom_ext
      (by simp [IsPullback.lift_fst_assoc]) (by simp [IsPullback.lift_snd_assoc])
    inv_hom_id := (X.isPullback_segalFiberProd q p).flip.hom_ext
      (by simp [IsPullback.lift_fst_assoc]) (by simp [IsPullback.lift_snd_assoc]) }

namespace IsWeakSegal

/-- Orientation reversal `opFunctor` preserves weak Segal spaces. -/
instance opFunctor_obj (X : SimplicialObject TopCat.{u}) [X.IsWeakSegal] :
    (opFunctor.obj X).IsWeakSegal where
  isWeakHomotopyEquivalence_segalMap p q := by
    have hfst : (segalFiberProdOpIso X p q).hom ≫ X.segalFiberProdFst q p =
        (opFunctor.obj X).segalFiberProdSnd p q ≫ opObjIso.hom := IsPullback.lift_snd _ _ _ _
    have hsnd : (segalFiberProdOpIso X p q).hom ≫ X.segalFiberProdSnd q p =
        (opFunctor.obj X).segalFiberProdFst p q ≫ opObjIso.hom := IsPullback.lift_fst _ _ _ _
    have hnat : (opFunctor.obj X).segalMap p q ≫ (segalFiberProdOpIso X p q).hom =
        opObjIso.hom ≫
          X.map (CategoryTheory.eqToHom (congrArg SimplexCategory.mk (Nat.add_comm q p))).op ≫
          X.segalMap q p := by
      refine (X.isPullback_segalFiberProd q p).hom_ext ?_ ?_
      · rw [Category.assoc, hfst, segalMap_comp_snd_assoc,
          Category.assoc, Category.assoc, segalMap_comp_fst]
        simpa [backSubintervalMap_def, frontSubintervalMap_def, Category.assoc] using
          opFunctor_obj_map_subinterval_top X p q 0 le_rfl (Nat.add_comm q p) (by omega)
      · rw [Category.assoc, hsnd, segalMap_comp_fst_assoc,
          Category.assoc, Category.assoc, segalMap_comp_snd]
        simpa [frontSubintervalMap_def, backSubintervalMap_def, Category.assoc] using
          opFunctor_obj_map_subinterval_top X 0 p q (by omega) (Nat.add_comm q p) (by omega)
    let uIso : ⦋q + p⦌ ≅ ⦋p + q⦌ :=
      CategoryTheory.eqToIso (congrArg SimplexCategory.mk (Nat.add_comm q p))
    let e₁ : (opFunctor.obj X) _⦋p + q⦌ ≅ X _⦋q + p⦌ := opObjIso ≪≫ X.mapIso uIso.op
    have he₁ := (TauCeti.TopCat.mem_weakEquivalences_iff _).mp
      (TauCeti.TopCat.weakEquivalences.of_isIso e₁.hom)
    have he₂ := (TauCeti.TopCat.mem_weakEquivalences_iff _).mp
      (TauCeti.TopCat.weakEquivalences.of_isIso (segalFiberProdOpIso X p q).hom)
    have hcomm : (segalFiberProdOpIso X p q).hom.hom.comp ((opFunctor.obj X).segalMap p q).hom =
        (X.segalMap q p).hom.comp e₁.hom.hom := congrArg TopCat.Hom.hom hnat
    refine he₂.of_postcomp ?_; rw [hcomm]
    exact (IsWeakSegal.isWeakHomotopyEquivalence_segalMap (X := X) q p).comp he₁

end IsWeakSegal

/-- A simplicial space `X` is weak Segal iff its opposite `opFunctor.obj X` is weak Segal. -/
theorem isWeakSegal_opFunctor_obj_iff (X : SimplicialObject TopCat.{u}) :
    (opFunctor.obj X).IsWeakSegal ↔ X.IsWeakSegal :=
  ⟨fun _ ↦ @IsWeakSegal.of_iso (opFunctor.obj (opFunctor.obj X)) X
    (IsWeakSegal.opFunctor_obj (opFunctor.obj X)) (opFunctorCompOpFunctorIso.app X),
    fun _ ↦ inferInstance⟩

/-- Explicit levelwise products `prodSimplicialSpace X Y` preserve weak Segal spaces. -/
instance instIsWeakSegalProdSimplicialSpace (X Y : SimplicialObject TopCat.{u})
    [X.IsWeakSegal] [Y.IsWeakSegal] : (prodSimplicialSpace X Y).IsWeakSegal where
  isWeakHomotopyEquivalence_segalMap p q := by
    let e : (prodSimplicialSpace X Y).segalFiberProd p q ≅
        TopCat.of (X.segalFiberProd p q × Y.segalFiberProd p q) :=
      { hom := TopCat.ofHom ⟨fun z ↦ (segalFiberProdMap (prodSimplicialSpaceFst X Y) p q z,
            segalFiberProdMap (prodSimplicialSpaceSnd X Y) p q z),
          ((segalFiberProdMap (prodSimplicialSpaceFst X Y) p q).hom.continuous.prodMk
            (segalFiberProdMap (prodSimplicialSpaceSnd X Y) p q).hom.continuous)⟩
        inv := TopCat.ofHom ⟨fun w ↦
            let z₁ : (prodSimplicialSpace X Y) _⦋p⦌ := (w.1.1.1, w.2.1.1)
            let z₂ : (prodSimplicialSpace X Y) _⦋q⦌ := (w.1.1.2, w.2.1.2)
            ⟨(z₁, z₂), by
              rw [finalVertexMap_def, initialVertexMap_def, prodSimplicialSpace_map_apply,
                prodSimplicialSpace_map_apply, ← finalVertexMap_def, ← finalVertexMap_def,
                ← initialVertexMap_def, ← initialVertexMap_def]
              exact Prod.ext w.1.2 w.2.2⟩,
          (((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
              (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
            ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk
              (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _⟩ }
    have : IsIso e.hom := e.isIso_hom
    have he : e.hom.hom.IsWeakHomotopyEquivalence :=
      (TauCeti.TopCat.mem_weakEquivalences_iff _).mp
        (TauCeti.TopCat.weakEquivalences.of_isIso e.hom)
    let prodSegal : (prodSimplicialSpace X Y) _⦋p + q⦌ ⟶
        TopCat.of (X.segalFiberProd p q × Y.segalFiberProd p q) :=
      TopCat.ofHom ((X.segalMap p q).hom.prodMap (Y.segalMap p q).hom)
    have hprod : prodSegal.hom.IsWeakHomotopyEquivalence :=
      (IsWeakSegal.isWeakHomotopyEquivalence_segalMap (X := X) p q).prodMap
        (IsWeakSegal.isWeakHomotopyEquivalence_segalMap (X := Y) p q)
    have hmor : (prodSimplicialSpace X Y).segalMap p q ≫ e.hom = prodSegal := by
      refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      have hf : (prodSimplicialSpace X Y).frontSubintervalMap p q z =
          (X.frontSubintervalMap p q z.1, Y.frontSubintervalMap p q z.2) := by
        rw [frontSubintervalMap_def, prodSimplicialSpace_map_apply,
          ← frontSubintervalMap_def, ← frontSubintervalMap_def]
      have hb : (prodSimplicialSpace X Y).backSubintervalMap p q z =
          (X.backSubintervalMap p q z.1, Y.backSubintervalMap p q z.2) := by
        rw [backSubintervalMap_def, prodSimplicialSpace_map_apply,
          ← backSubintervalMap_def, ← backSubintervalMap_def]
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change ((prodSimplicialSpaceFst X Y).app (op ⦋p⦌)
            ((prodSimplicialSpace X Y).frontSubintervalMap p q z),
          (prodSimplicialSpaceFst X Y).app (op ⦋q⦌)
            ((prodSimplicialSpace X Y).backSubintervalMap p q z)) = _
        rw [hf, hb]; rfl
      · change ((prodSimplicialSpaceSnd X Y).app (op ⦋p⦌)
            ((prodSimplicialSpace X Y).frontSubintervalMap p q z),
          (prodSimplicialSpaceSnd X Y).app (op ⦋q⦌)
            ((prodSimplicialSpace X Y).backSubintervalMap p q z)) = _
        rw [hf, hb]; rfl
    have hcomm : e.hom.hom.comp ((prodSimplicialSpace X Y).segalMap p q).hom = prodSegal.hom :=
      congrArg TopCat.Hom.hom hmor
    refine he.of_postcomp ?_; rw [hcomm]; exact hprod

/-- Weak Segal spaces are closed under categorical binary products `X ⨯ Y`. -/
instance instIsWeakSegalProd (X Y : SimplicialObject TopCat.{u})
    [X.IsWeakSegal] [Y.IsWeakSegal] : (X ⨯ Y).IsWeakSegal :=
  IsWeakSegal.of_iso (prodSimplicialSpaceIso X Y).symm

/-- Ordinary pullbacks in `TopCat` need not preserve weak homotopy equivalences: `{1} ↪ [0, 1]`
pulled back along `{0} ↪ [0, 1]` vs `𝟙 [0, 1]` yields `∅ → {1}`. -/
theorem exists_pullback_map_not_isWeakHomotopyEquivalence :
    ∃ (X X' Y Z : TopCat.{0}) (f : X ⟶ Z) (f' : X' ⟶ Z) (g : Y ⟶ Z) (i : X ⟶ X')
      (hi : f = i ≫ f'), i.hom.IsWeakHomotopyEquivalence ∧
      ¬ (Limits.pullback.map f g f' g i (𝟙 Y) (𝟙 Z) (by rw [Category.comp_id, hi])
          (by rw [Category.comp_id, Category.id_comp])).hom.IsWeakHomotopyEquivalence := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let X : TopCat.{0} := TopCat.of ({(0 : unitInterval)} : Set unitInterval)
  let Y : TopCat.{0} := TopCat.of ({(1 : unitInterval)} : Set unitInterval)
  let f : X ⟶ TopCat.of unitInterval := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let g : Y ⟶ TopCat.of unitInterval := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨X, TopCat.of unitInterval, Y, TopCat.of unitInterval, f, 𝟙 _, g, f, rfl,
    ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace f.hom, fun h ↦ ?_⟩
  obtain ⟨p, _⟩ := h.exists_joined
    ((TopCat.pullbackIsoProdSubtype (𝟙 _) g).inv ⟨(1, ⟨1, rfl⟩), rfl⟩)
  have hp : f (Limits.pullback.fst f g p) = g (Limits.pullback.snd f g p) :=
    ConcreteCategory.congr_hom Limits.pullback.condition p
  exact zero_ne_one (congrArg Subtype.val
    ((Limits.pullback.fst f g p).2.symm.trans (hp.trans (Limits.pullback.snd f g p).2)))

end CategoryTheory.SimplicialObject

namespace CategoryTheory.ComposableArrows

private theorem mk₁_totalArrow_zero_one {C : Type u} [Category.{v} C] (a : Quiver.Total C) :
    (mk₁ a.hom).totalArrow 0 1 (Fin.zero_le _) = a := by
  rcases a with ⟨x, y, f⟩; rw [totalArrow_def]; exact Quiver.Total.ext rfl rfl (by simp)

/-- In any topological category `C`, `ComposableArrows C 1` is homeomorphic to `Quiver.Total C`. -/
def oneHomeomorphOfIsTopologicalCategory (C : Type u) [Category.{v} C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] :
    ComposableArrows C 1 ≃ₜ Quiver.Total C :=
  Homeomorph.mk
    ⟨fun F ↦ F.totalArrow 0 1 (Fin.zero_le _), fun a ↦ mk₁ a.hom,
      fun F ↦ ext_succ_of_totalArrow
        (ext₀ (show (mk₁ (F.totalArrow 0 1 (Fin.zero_le _)).hom).obj 1 = F.obj 1 from
          totalArrow_right F 0 1 (Fin.zero_le _)))
        (mk₁_totalArrow_zero_one (F.totalArrow 0 1 (Fin.zero_le _))), mk₁_totalArrow_zero_one⟩
    (continuous_totalArrow 0 1 (Fin.zero_le _))
    (continuous_iff.mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact (IsTopologicalCategory.continuous_unit.comp
          IsTopologicalCategory.continuous_source).congr fun ⟨_, _, f⟩ ↦
          (totalArrow_self (mk₁ f) 0).symm
      · exact continuous_id.congr fun a ↦ (mk₁_totalArrow_zero_one a).symm
      · exact absurd (Fin.le_def.mp hij) (Nat.not_succ_le_zero 0)
      · exact (IsTopologicalCategory.continuous_unit.comp
          IsTopologicalCategory.continuous_target).congr fun ⟨_, _, f⟩ ↦
          (totalArrow_self (mk₁ f) 1).symm)

/-- Forward evaluation of `oneHomeomorphOfIsTopologicalCategory C` extracts `F.totalArrow 0 1`. -/
@[simp, grind =] theorem oneHomeomorphOfIsTopologicalCategory_apply {C : Type u} [Category.{v} C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C]
    (F : ComposableArrows C 1) :
    oneHomeomorphOfIsTopologicalCategory C F = F.totalArrow 0 1 (Fin.zero_le _) := by rfl

/-- Inverse evaluation of `oneHomeomorphOfIsTopologicalCategory C` builds `mk₁ a.hom`. -/
@[simp, grind =] theorem oneHomeomorphOfIsTopologicalCategory_symm_apply {C : Type u}
    [Category.{v} C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
    [IsTopologicalCategory C] (a : Quiver.Total C) :
    (oneHomeomorphOfIsTopologicalCategory C).symm a = mk₁ a.hom := by rfl

end CategoryTheory.ComposableArrows

namespace TauCeti

/-- For any topological category `C`, `TauCeti.topologicalNerve C` is strict `1`-Segal. -/
instance instIsSegalTopologicalNerve (C : Type u) [Category.{v} C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] :
    SimplicialObject.IsSegal (topologicalNerve C) := by
  have hidx {m : ℕ} (F : ComposableArrows C m) {i₁ j₁ i₂ j₂ : Fin (m + 1)}
      (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂) (hi : i₁ = i₂) (hj : j₁ = j₂) :
      F.totalArrow i₁ j₁ h₁ = F.totalArrow i₂ j₂ h₂ := by subst hi hj; rfl
  have hval {n m : ℕ} (h : n = m) (i : Fin (n + 1)) :
      (((CategoryTheory.eqToHom (congrArg SimplexCategory.mk h) :
        ⦋n⦌ ⟶ ⦋m⦌).toOrderHom i) : ℕ) = (i : ℕ) := by subst h; rfl
  rw [SimplicialObject.isSegal_iff_forall_isPullback_one_succ]; intro q
  let X : SimplicialObject TopCat.{max u v} := topologicalNerve C
  let Z : TopCat.{max u v} := TopCat.of (ULift.{v} C)
  let e₀ : ComposableArrows C 0 ≃ₜ ULift.{v} C :=
    (ComposableArrows.zeroHomeomorphOfIsTopologicalCategory C).trans Homeomorph.ulift.symm
  let P : TopCat.{max u v} := TopCat.of {p : Quiver.Total C × ComposableArrows C (q + 1) //
    ULift.up.{v} p.1.right = ULift.up.{v} p.2.left}
  let tgt : TopCat.of (Quiver.Total C) ⟶ Z := TopCat.ofHom ⟨ULift.up ∘ Quiver.Total.right,
    Homeomorph.ulift.symm.continuous.comp IsTopologicalCategory.continuous_target⟩
  let initQ : X _⦋q + 1⦌ ⟶ Z := TopCat.ofHom ⟨ULift.up ∘ ComposableArrows.left,
    Homeomorph.ulift.symm.continuous.comp
      (ComposableArrows.continuous_obj IsTopologicalCategory.continuous_source 0)⟩
  have hpbP : IsPullback (TopCat.pullbackFst tgt initQ) (TopCat.pullbackSnd tgt initQ) tgt initQ :=
    IsPullback.of_isLimit (TopCat.pullbackConeIsLimit tgt initQ)
  let hnq : (q + 1) + 1 = 1 + (q + 1) := Nat.add_comm (q + 1) 1
  let uHom : ⦋(q + 1) + 1⦌ ⟶ ⦋1 + (q + 1)⦌ :=
    CategoryTheory.eqToHom (congrArg SimplexCategory.mk hnq)
  let hSub : {p : Quiver.Total C × ComposableArrows C (q + 1) // p.1.right = p.2.left} ≃ₜ P :=
    ⟨⟨fun p ↦ ⟨p.1, congrArg ULift.up p.2⟩, fun p ↦ ⟨p.1, ULift.up.inj p.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩,
      continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩
  let eTop : X _⦋1 + (q + 1)⦌ ≅ P :=
    X.mapIso (CategoryTheory.eqToIso (congrArg SimplexCategory.mk hnq)).op ≪≫ TopCat.isoOfHomeo
      ((ComposableArrows.precompHomeomorphOfIsTopologicalCategory C (q + 1)).trans hSub)
  let e₁ : X _⦋1⦌ ≅ TopCat.of (Quiver.Total C) :=
    TopCat.isoOfHomeo (ComposableArrows.oneHomeomorphOfIsTopologicalCategory C)
  have hmap {n m : ℕ} (g : ⦋n⦌ ⟶ ⦋m⦌) (F : ComposableArrows C m)
      (i j : Fin (n + 1)) (hij : i ≤ j) :
      (F.whiskerLeft (SimplexCategory.toCat.map g).toFunctor).totalArrow i j hij =
        F.totalArrow (g.toOrderHom i) (g.toOrderHom j) (g.toOrderHom.monotone hij) :=
    F.totalArrow_whiskerLeft (SimplexCategory.toCat.map g).toFunctor i j hij
  refine hpbP.of_iso' eTop e₁ (Iso.refl _) (TopCat.isoOfHomeo e₀) ?_ ?_ ?_ ?_
  · refine ConcreteCategory.hom_ext _ _ fun (F : ComposableArrows C (1 + (q + 1))) ↦ ?_
    let G := F.whiskerLeft (SimplexCategory.toCat.map uHom).toFunctor
    have h₁ := congrArg _root_.Prod.fst
      (ComposableArrows.precompHomeomorphOfIsTopologicalCategory_apply (C := C) (q + 1) G)
    let sub01 := SimplexCategory.subinterval (n := 1 + (q + 1)) 0 1 (by omega)
    have hrhs : (X.frontSubintervalMap 1 (q + 1) ≫ e₁.hom) F =
        (F.whiskerLeft (SimplexCategory.toCat.map sub01).toFunctor).totalArrow 0 1
          (Fin.zero_le _) := by
      rw [SimplicialObject.frontSubintervalMap_def]
      exact ComposableArrows.oneHomeomorphOfIsTopologicalCategory_apply _
    refine h₁.trans ((hmap uHom F 0 1 (Fin.zero_le _)).trans
      ((hidx F _ _ (Fin.ext ?_) (Fin.ext ?_)).trans
        ((hmap sub01 F 0 1 (Fin.zero_le _)).symm.trans hrhs.symm)))
    · exact (hval hnq 0).trans (by rw [SimplexCategory.val_subinterval_toOrderHom_apply]; rfl)
    · exact (hval hnq 1).trans (by rw [SimplexCategory.val_subinterval_toOrderHom_apply]; rfl)
  · refine ConcreteCategory.hom_ext _ _ fun (F : ComposableArrows C (1 + (q + 1))) ↦ ?_
    let G := F.whiskerLeft (SimplexCategory.toCat.map uHom).toFunctor
    have h₁ := congrArg _root_.Prod.snd
      (ComposableArrows.precompHomeomorphOfIsTopologicalCategory_apply (C := C) (q + 1) G)
    have hrhs : (X.backSubintervalMap 1 (q + 1) ≫ (Iso.refl (X _⦋q + 1⦌)).hom) F =
        F.whiskerLeft (SimplexCategory.toCat.map
          (SimplexCategory.subinterval 1 (q + 1) le_rfl)).toFunctor := by
      rw [Iso.refl_hom, Category.comp_id, SimplicialObject.backSubintervalMap_def]; rfl
    refine h₁.trans ((ComposableArrows.ext_of_totalArrow fun i j hij ↦ ?_).trans hrhs.symm)
    refine (G.totalArrow_whiskerLeft (Fin.succFunctor _) i j hij).trans
      ((hmap uHom F i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)).trans
        ((hidx F _ _ (Fin.ext ?_) (Fin.ext ?_)).trans
          (hmap (SimplexCategory.subinterval 1 (q + 1) le_rfl) F i j hij).symm))
    · rw [hval hnq, SimplexCategory.val_subinterval_toOrderHom_apply, Fin.val_succ, Nat.add_comm]
    · rw [hval hnq, SimplexCategory.val_subinterval_toOrderHom_apply, Fin.val_succ, Nat.add_comm]
  · refine ConcreteCategory.hom_ext _ _ fun (F : ComposableArrows C 1) ↦ ?_
    have hlhs : ((e₁.hom ≫ tgt) F : ULift.{v} C) = ULift.up.{v} (F.obj 1) := by
      change ULift.up.{v} (ComposableArrows.oneHomeomorphOfIsTopologicalCategory C F).right = _
      rw [ComposableArrows.oneHomeomorphOfIsTopologicalCategory_apply,
        ComposableArrows.totalArrow_right]
    rw [SimplicialObject.finalVertexMap_def]
    exact hlhs.trans (congrArg ULift.up
      (ComposableArrows.zeroHomeomorphOfIsTopologicalCategory_apply
        ((topologicalNerve C).map (SimplexCategory.subinterval 1 0 le_rfl).op F))).symm
  · refine ConcreteCategory.hom_ext _ _ fun (F : ComposableArrows C (q + 1)) ↦ ?_
    rw [SimplicialObject.initialVertexMap_def]
    exact (congrArg ULift.up (ComposableArrows.zeroHomeomorphOfIsTopologicalCategory_apply
      ((topologicalNerve C).map (SimplexCategory.subinterval 0 0 (Nat.zero_le _)).op F))).symm

/-- For any topological category `C`, `TauCeti.topologicalNerve C` is a weak Segal space. -/
theorem isWeakSegal_topologicalNerve (C : Type u) [Category.{v} C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] :
    SimplicialObject.IsWeakSegal (topologicalNerve C) :=
  SimplicialObject.instIsWeakSegalOfIsSegal (topologicalNerve C)

end TauCeti

namespace CategoryTheory.SimplicialObject

/-- Levelwise singular simplicial-set functor `X ↦ X ⋙ TopCat.toSSet`. -/
@[expose] noncomputable def singularBisimplicial :
    SimplicialObject TopCat.{u} ⥤ SimplicialObject SSet.{u} :=
  (SimplicialObject.whiskering TopCat.{u} SSet.{u}).obj TopCat.toSSet.{u}

/-- Definitional formula for `CategoryTheory.SimplicialObject.singularBisimplicial`. -/
theorem singularBisimplicial_def :
    singularBisimplicial.{u} =
      (SimplicialObject.whiskering TopCat.{u} SSet.{u}).obj TopCat.toSSet.{u} := rfl

/-- Object evaluation of `singularBisimplicial.obj X` is `X ⋙ TopCat.toSSet.{u}`. -/
@[simp, grind =] theorem singularBisimplicial_obj (X : SimplicialObject TopCat.{u}) :
    singularBisimplicial.obj X = X ⋙ TopCat.toSSet.{u} := rfl

/-- Morphism evaluation of `singularBisimplicial.map φ` is
`Functor.whiskerRight φ TopCat.toSSet`. -/
@[simp, grind =] theorem singularBisimplicial_map {X Y : SimplicialObject TopCat.{u}}
    (φ : X ⟶ Y) :
    singularBisimplicial.map φ = Functor.whiskerRight φ TopCat.toSSet.{u} := rfl

/-- Diagonal singular simplicial set functor `SimplicialObject TopCat.{u} ⥤ SSet.{u}`. -/
@[expose] noncomputable def singularDiag : SimplicialObject TopCat.{u} ⥤ SSet.{u} :=
  singularBisimplicial.{u} ⋙ SimplicialObject.diag (Type u)

/-- Definitional formula for `CategoryTheory.SimplicialObject.singularDiag`. -/
theorem singularDiag_def :
    singularDiag.{u} = singularBisimplicial.{u} ⋙ SimplicialObject.diag (Type u) := rfl

/-- Level-`n` simplices of `singularDiag.obj X` are `(TopCat.toSSet.obj (X.obj n)).obj n`. -/
@[simp, grind =] theorem singularDiag_obj_obj (X : SimplicialObject TopCat.{u})
    (n : SimplexCategoryᵒᵖ) :
    (singularDiag.obj X).obj n = (TopCat.toSSet.obj (X.obj n)).obj n := rfl

/-- `singularBisimplicial` preserves all small limits. -/
noncomputable instance instPreservesLimitsSingularBisimplicial :
    PreservesLimits singularBisimplicial.{u} :=
  inferInstanceAs (PreservesLimits
    ((SimplicialObject.whiskering TopCat.{u} SSet.{u}).obj TopCat.toSSet.{u}))

/-- `TopCat.toSSet` carries `X.segalFiberProd p q` to a pullback of
`(singularBisimplicial.obj X).finalVertexMap p` and `initialVertexMap q` in `SSet.{u}`. -/
theorem isPullback_toSSet_segalFiberProd (X : SimplicialObject TopCat.{u}) (p q : ℕ) :
    IsPullback (TopCat.toSSet.map (X.segalFiberProdFst p q))
      (TopCat.toSSet.map (X.segalFiberProdSnd p q))
      ((singularBisimplicial.obj X).finalVertexMap p)
      ((singularBisimplicial.obj X).initialVertexMap q) := by
  simpa only [singularBisimplicial_obj, finalVertexMap_def, initialVertexMap_def,
    Functor.comp_map] using (X.isPullback_segalFiberProd p q).map TopCat.toSSet

/-- `singularBisimplicial` preserves strict `1`-Segal objects from `TopCat` to `SSet`. -/
instance instIsSegalSingularBisimplicialObj (X : SimplicialObject TopCat.{u}) [X.IsSegal] :
    (singularBisimplicial.obj X).IsSegal where
  isPullback p q := by
    simpa only [singularBisimplicial_obj, frontSubintervalMap_def, backSubintervalMap_def,
      finalVertexMap_def, initialVertexMap_def, Functor.comp_map] using
      (IsSegal.isPullback (X := X) p q).map TopCat.toSSet

/-- For weak Segal `X`, `TopCat.toSSet.map (X.segalMap p q)` is bijective on `SSet.π₀`. -/
theorem bijective_mapπ₀_toSSet_segalMap (X : SimplicialObject TopCat.{u}) [X.IsWeakSegal]
    (p q : ℕ) :
    Function.Bijective (SSet.mapπ₀ (TopCat.toSSet.map (X.segalMap p q))) :=
  SSet.bijective_mapπ₀_toSSet_map (X.segalMap p q)
    (IsWeakSegal.isWeakHomotopyEquivalence_segalMap p q)

private theorem discreteTopology_segalFiberProd_comp_discrete (K : SSet.{u}) (p q : ℕ) :
    DiscreteTopology (segalFiberProd (K ⋙ TopCat.discrete.{u}) p q) := by
  let X : SimplicialObject TopCat.{u} := K ⋙ TopCat.discrete.{u}
  have : DiscreteTopology (X _⦋p⦌) := inferInstanceAs (DiscreteTopology (TopCat.discrete.obj _))
  have : DiscreteTopology (X _⦋q⦌) := inferInstanceAs (DiscreteTopology (TopCat.discrete.obj _))
  exact inferInstanceAs
    (DiscreteTopology
      { z : X _⦋p⦌ × X _⦋q⦌ // X.finalVertexMap p z.1 = X.initialVertexMap q z.2 })

private theorem bijective_segalMap_comp_discrete_iff_isPullback (K : SSet.{u}) (p q : ℕ) :
    Function.Bijective (segalMap (K ⋙ TopCat.discrete.{u}) p q) ↔
      IsPullback (K.frontSubintervalMap p q) (K.backSubintervalMap p q)
        (K.finalVertexMap p) (K.initialVertexMap q) := by
  let X : SimplicialObject TopCat.{u} := K ⋙ TopCat.discrete.{u}; rw [Types.isPullback_iff]
  have hfront (x : K _⦋p + q⦌) : (X.frontSubintervalMap p q x : K _⦋p⦌) =
      K.frontSubintervalMap p q x := by rw [frontSubintervalMap_def, frontSubintervalMap_def]; rfl
  have hback (x : K _⦋p + q⦌) : (X.backSubintervalMap p q x : K _⦋q⦌) =
      K.backSubintervalMap p q x := by rw [backSubintervalMap_def, backSubintervalMap_def]; rfl
  have hfin (x : K _⦋p⦌) : (X.finalVertexMap p x : K _⦋0⦌) =
      K.finalVertexMap p x := by rw [finalVertexMap_def, finalVertexMap_def]; rfl
  have hinit (x : K _⦋q⦌) : (X.initialVertexMap q x : K _⦋0⦌) =
      K.initialVertexMap q x := by rw [initialVertexMap_def, initialVertexMap_def]; rfl
  refine ⟨fun hbij ↦ ⟨(K.segalCommSq p q).w,
      fun x₁ y₁ ⟨hf, hb⟩ ↦ hbij.1 ?_, fun x₂ x₃ hx ↦ ?_⟩,
    fun ⟨_, hinj, hsurj⟩ ↦
      ⟨fun x₁ y₁ hxy ↦ hinj x₁ y₁ ?_, fun ⟨⟨x₂, x₃⟩, hx⟩ ↦ ?_⟩⟩
  · exact Subtype.ext (Prod.ext ((hfront x₁).trans (hf.trans (hfront y₁).symm))
      ((hback x₁).trans (hb.trans (hback y₁).symm)))
  · obtain ⟨x₁, hx₁⟩ :=
      hbij.2 ⟨(x₂, x₃), (hfin x₂).trans (hx.trans (hinit x₃).symm)⟩
    exact ⟨x₁, (hfront x₁).symm.trans (congrArg (fun z ↦ z.1.1) hx₁),
      (hback x₁).symm.trans (congrArg (fun z ↦ z.1.2) hx₁)⟩
  · exact ⟨(hfront x₁).symm.trans ((congrArg (fun z ↦ z.1.1) hxy).trans (hfront y₁)),
      (hback x₁).symm.trans ((congrArg (fun z ↦ z.1.2) hxy).trans (hback y₁))⟩
  · obtain ⟨x₁, h₁, h₂⟩ :=
      hsurj x₂ x₃ ((hfin x₂).symm.trans (hx.trans (hinit x₃)))
    exact ⟨x₁, Subtype.ext (Prod.ext ((hfront x₁).trans h₁) ((hback x₁).trans h₂))⟩

/-- `K ⋙ TopCat.discrete` is strict `1`-Segal in `TopCat` iff `K : SSet.{u}` is `1`-Segal. -/
theorem isSegal_comp_discrete_iff (K : SSet.{u}) :
    IsSegal (K ⋙ TopCat.discrete.{u}) ↔ K.IsSegal := by
  let X : SimplicialObject TopCat.{u} := K ⋙ TopCat.discrete.{u}
  change X.IsSegal ↔ K.IsSegal; rw [isSegal_iff_forall_isIso_segalMap, isSegal_iff]
  refine forall_congr' fun p ↦ forall_congr' fun q ↦ ?_
  rw [← bijective_segalMap_comp_discrete_iff_isPullback K p q]
  let A : TopCat.{u} := X _⦋p + q⦌; let B : TopCat.{u} := X.segalFiberProd p q
  have : DiscreteTopology A := inferInstanceAs (DiscreteTopology (TopCat.discrete.obj _))
  have : DiscreteTopology B := discreteTopology_segalFiberProd_comp_discrete K p q
  refine ⟨fun _ ↦ (TopCat.homeoOfIso (asIso (X.segalMap p q))).bijective, fun hbij ↦ ?_⟩
  let e : A ≃ B := Equiv.ofBijective (X.segalMap p q) hbij
  exact ⟨⟨TopCat.ofHom (X := B) (Y := A) ⟨e.symm, continuous_of_discreteTopology⟩,
    ConcreteCategory.hom_ext _ _ fun x ↦ e.left_inv x,
    ConcreteCategory.hom_ext _ _ fun y ↦ e.right_inv y⟩⟩

/-- Every `1`-Segal simplicial set `K` yields a strict `1`-Segal discrete simplicial space. -/
instance instIsSegalCompDiscrete (K : SSet.{u}) [K.IsSegal] :
    IsSegal (K ⋙ TopCat.discrete.{u}) := (isSegal_comp_discrete_iff K).mpr ‹_›

/-- `K ⋙ TopCat.discrete` is a weak Segal space iff `K : SSet.{u}` is strict `1`-Segal. -/
theorem isWeakSegal_comp_discrete_iff (K : SSet.{u}) :
    IsWeakSegal (K ⋙ TopCat.discrete.{u}) ↔ K.IsSegal := by
  let X : SimplicialObject TopCat.{u} := K ⋙ TopCat.discrete.{u}
  change X.IsWeakSegal ↔ K.IsSegal; rw [isWeakSegal_iff, isSegal_iff]
  refine forall_congr' fun p ↦ forall_congr' fun q ↦ ?_
  let A : TopCat.{u} := X _⦋p + q⦌; let B : TopCat.{u} := X.segalFiberProd p q
  have : DiscreteTopology A := inferInstanceAs (DiscreteTopology (TopCat.discrete.obj _))
  have : DiscreteTopology B := discreteTopology_segalFiberProd_comp_discrete K p q
  exact (ContinuousMap.isWeakHomotopyEquivalence_iff_bijective_of_discrete
      (A := A) (B := B) (X.segalMap p q).hom).trans
    (bijective_segalMap_comp_discrete_iff_isPullback K p q)

/-- The `0`-simplex space `(TauCeti.topologicalNerve ℝ) _⦋0⦌` (homeomorphic to `ℝ`) is not
discrete. -/
theorem not_discreteTopology_topologicalNerve_real_zero :
    ¬ DiscreteTopology ((TauCeti.topologicalNerve ℝ) _⦋0⦌) := fun h ↦ by
  have : DiscreteTopology (ComposableArrows ℝ 0) := h
  have : DiscreteTopology ℝ :=
    (ComposableArrows.zeroHomeomorphOfIsTopologicalCategory ℝ).symm.isEmbedding.discreteTopology
  exact not_isOpen_singleton (0 : ℝ) (isOpen_discrete _)

/-- The degeneracy `SimplicialObject.σ (TauCeti.topologicalNerve ℝ) (n := 0) 0` is not surjective
(witnessed by `0 ≤ 1`). -/
theorem not_surjective_σ_zero_topologicalNerve_real :
    ¬ Function.Surjective (SimplicialObject.σ (TauCeti.topologicalNerve ℝ) (n := 0) 0) := by
  intro h
  let X : SimplicialObject TopCat.{0} := TauCeti.topologicalNerve ℝ
  obtain ⟨F, hF⟩ := h (ComposableArrows.mk₁ (homOfLE (zero_le_one : (0 : ℝ) ≤ 1)))
  have h0 : ((X.σ (n := 0) 0 F) : ComposableArrows ℝ 1).obj 0 =
      (F : ComposableArrows ℝ 0).obj 0 := rfl
  have h1 : ((X.σ (n := 0) 0 F) : ComposableArrows ℝ 1).obj 1 =
      (F : ComposableArrows ℝ 0).obj 0 := rfl
  rw [hF] at h0 h1
  exact zero_ne_one (h0.trans h1.symm)

/-- Non-vacuity witness: `TauCeti.topologicalNerve ℝ` is strict `1`-Segal and weak Segal with
nontrivial, non-discrete `0`-simplices and non-surjective `σ 0`. -/
theorem exists_nontrivial_nonDiscrete_nonConstant_isSegal_and_isWeakSegal :
    ∃ X : SimplicialObject TopCat.{0},
      Nontrivial (X _⦋0⦌) ∧ ¬ DiscreteTopology (X _⦋0⦌) ∧
        ¬ Function.Surjective (X.σ (n := 0) 0) ∧ X.IsSegal ∧ X.IsWeakSegal :=
  ⟨TauCeti.topologicalNerve ℝ,
    (ComposableArrows.zeroHomeomorphOfIsTopologicalCategory ℝ).toEquiv.nontrivial,
    not_discreteTopology_topologicalNerve_real_zero,
    not_surjective_σ_zero_topologicalNerve_real, inferInstance, inferInstance⟩

/-- Discrete `Λ[2, 1]` has nontrivial `0`-simplices and fails `IsWeakSegal`. -/
theorem not_isWeakSegal_horn_two_one_comp_discrete :
    Nontrivial (((Λ[2, 1] : SSet.{u}) ⋙ TopCat.discrete.{u}).obj (op ⦋0⦌)) ∧
      ¬ IsWeakSegal ((Λ[2, 1] : SSet.{u}) ⋙ TopCat.discrete.{u}) :=
  ⟨inferInstanceAs (Nontrivial ((Λ[2, 1] : SSet.{u}) _⦋0⦌)),
    fun h ↦ SSet.not_isSegal_horn_two_one ((isWeakSegal_comp_discrete_iff _).mp h)⟩

/-- Existential negative witness with `Nontrivial (X _⦋0⦌)` and `¬ X.IsWeakSegal`. -/
theorem exists_nontrivial_not_isWeakSegal :
    ∃ X : SimplicialObject TopCat.{u}, Nontrivial (X _⦋0⦌) ∧ ¬ X.IsWeakSegal :=
  ⟨_, not_isWeakSegal_horn_two_one_comp_discrete.1,
    not_isWeakSegal_horn_two_one_comp_discrete.2⟩

end CategoryTheory.SimplicialObject
