module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Realization
public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.Basic
public import PaperLib.AlgebraicTopology.SimplicialSet.OrderComplexNerve

import Mathlib.Order.Hom.Basic
import PaperLib.AlgebraicTopology.SimplicialSet.RealizationCW
import PaperLib.Topology.Homotopy.CofiberGluing
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
import TauCeti.Topology.Homotopy.Contractible

/-!
# Quillen's Poset Fiber Theorem and Order Complex Homotopy Theory

This module develops the homotopy theory of order complexes of partially ordered sets: poset
fibers and order duality, monotone-comparison prism homotopies and Galois connections, barycentric
subdivision of simplicial complexes and precomplexes, and Quillen's Poset Fiber Theorem A for
finite targets (with positive non-vacuity and negative sharpness witnesses).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `LowerFiber`, `UpperFiber`, `lowerFiberIncl`, `upperFiberIncl`: lower and upper fibers of
  `f : P →o Q` and their canonical inclusions into `P`.
- `lowerFiberEquivCostructuredArrow`, `upperFiberEquivStructuredArrow`: identifications of poset
  fibers with costructured and structured arrow categories.
- `orderComplexIsoHomeomorph`, `orderComplexDualHomeomorph`: homeomorphisms `|Δ(P)| ≃ₜ |Δ(Q)|`
  and `|Δ(Pᵒᵈ)| ≃ₜ |Δ(P)|`.
- `monotonePrismOrderHom`, `monotoneComparisonHomotopy`: prism monotone map and realization
  homotopy induced by `f ≤ g`.
- `galoisConnectionHomotopyEquiv`, `closureOperatorHomotopyEquiv`, `interiorOperatorHomotopyEquiv`:
  homotopy equivalences from Galois connections, closure operators, and interior operators.
- `barycentricSubdivisionOrderComplexHomeomorph`, `subcomplexOrderComplexHomeomorph`:
  homeomorphisms `|Δ(Face K)| ≃ₜ |K|` and `|Δ(Face L)| ≃ₜ L.Realization`.
- `quillenPosetFiberHomotopyEquiv`, `quillenPosetUpperFiberHomotopyEquiv`: explicit homotopy
  equivalences `|Δ(P)| ≃ₕ |Δ(Q)|` in Quillen's Poset Fiber Theorem A.

## Main results

- `monotoneComparison_homotopic`: `f ≤ g` implies `|Δ(f)|` and `|Δ(g)|` are homotopic.
- `contractibleSpace_orderComplex_of_conical`, `contractibleSpace_orderComplex_of_conical_ge`:
  conical contractibility of order complexes (with greatest, least, top, and bottom cases).
- `homotopic_maxOrderHom_barycentricSubdivision`: `|Δ(maxOrderHom P)|` is homotopic to the
  barycentric subdivision homeomorphism.
- `contractibleSpace_iff_of_lowerFiber_contractible`,
  `contractibleSpace_iff_of_upperFiber_contractible`: Quillen's Poset Fiber Theorem A.
- `finTwoProdHomotopyEquivFinTwo`, `not_homotopyEquiv_discretePosetTwo_finOne`: positive
  non-vacuity and negative sharpness witnesses.

## References

- D. Quillen, *Higher algebraic K-theory: I*, LNM 341, Springer, 1973, pp. 85–147,
  `doi:10.1007/bfb0067053`.
- D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math.
  28 (1978), no. 2, 101–128, `doi:10.1016/0001-8708(78)90058-0`.
- A. Björner, *Posets, Regular CW Complexes and Bruhat Order*, European J. Combin. 5 (1984),
  no. 1, 7–16, `doi:10.1016/s0195-6698(84)80012-8`.
- D. Kozlov, *Combinatorial Algebraic Topology*, Springer-Verlag, Berlin, 2008,
  `doi:10.1007/978-3-540-71962-5`.
-/

public section

noncomputable section

open CategoryTheory ContinuousMap TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex
open scoped MonoidalCategory Simplicial

namespace PaperLib.AlgebraicTopology.PosetFiberHomotopy

universe u v

/-! ### 1. Poset Fibers, Order Isomorphisms, and Dual Order Complexes -/

section PosetFibers

variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

/-- The lower fiber `f⁻¹(Q_{≤ q}) = {p ∈ P | f p ≤ q}` of a monotone map `f : P →o Q` at `q : Q`,
equipped with the induced order from `P`. -/
abbrev LowerFiber (f : P →o Q) (q : Q) : Type u :=
  {p : P // f p ≤ q}

/-- The upper fiber `f⁻¹(Q_{≥ q}) = {p ∈ P | q ≤ f p}` of a monotone map `f : P →o Q` at `q : Q`,
equipped with the induced order from `P`. -/
abbrev UpperFiber (f : P →o Q) (q : Q) : Type u :=
  {p : P // q ≤ f p}

/-- The canonical monotone inclusion `LowerFiber f q →o P`. -/
def lowerFiberIncl (f : P →o Q) (q : Q) : LowerFiber f q →o P := ⟨Subtype.val, fun _ _ h ↦ h⟩

/-- The canonical monotone inclusion `UpperFiber f q →o P`. -/
def upperFiberIncl (f : P →o Q) (q : Q) : UpperFiber f q →o P := ⟨Subtype.val, fun _ _ h ↦ h⟩

theorem lowerFiberIncl_def (f : P →o Q) (q : Q) :
    (lowerFiberIncl f q : LowerFiber f q → P) = Subtype.val := by rfl

theorem upperFiberIncl_def (f : P →o Q) (q : Q) :
    (upperFiberIncl f q : UpperFiber f q → P) = Subtype.val := by rfl

@[simp, grind =]
theorem lowerFiberIncl_apply (f : P →o Q) (q : Q) (p : LowerFiber f q) :
    lowerFiberIncl f q p = p.1 := by rfl

@[simp, grind =]
theorem upperFiberIncl_apply (f : P →o Q) (q : Q) (p : UpperFiber f q) :
    upperFiberIncl f q p = p.1 := by rfl

/-- The lower fiber of `f.dual` at `toDual q` is order-isomorphic to `(UpperFiber f q)ᵒᵈ`. -/
def lowerFiberDualIsoUpperFiber (f : P →o Q) (q : Q) :
    LowerFiber f.dual (OrderDual.toDual q) ≃o (UpperFiber f q)ᵒᵈ where
  toFun p := OrderDual.toDual ⟨OrderDual.ofDual p.1, p.2⟩
  invFun p := ⟨OrderDual.toDual (OrderDual.ofDual p).1, (OrderDual.ofDual p).2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

/-- The upper fiber of `f.dual` at `toDual q` is order-isomorphic to `(LowerFiber f q)ᵒᵈ`. -/
def upperFiberDualIsoLowerFiber (f : P →o Q) (q : Q) :
    UpperFiber f.dual (OrderDual.toDual q) ≃o (LowerFiber f q)ᵒᵈ where
  toFun p := OrderDual.toDual ⟨OrderDual.ofDual p.1, p.2⟩
  invFun p := ⟨OrderDual.toDual (OrderDual.ofDual p).1, (OrderDual.ofDual p).2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem lowerFiberDualIsoUpperFiber_apply (f : P →o Q) (q : Q)
    (p : LowerFiber f.dual (OrderDual.toDual q)) :
    (OrderDual.ofDual (lowerFiberDualIsoUpperFiber f q p)).1 = OrderDual.ofDual p.1 := by rfl

@[simp, grind =]
theorem upperFiberDualIsoLowerFiber_apply (f : P →o Q) (q : Q)
    (p : UpperFiber f.dual (OrderDual.toDual q)) :
    (OrderDual.ofDual (upperFiberDualIsoLowerFiber f q p)).1 = OrderDual.ofDual p.1 := by rfl

end PosetFibers

section OrderComplexEquiv

/-- An order isomorphism `e : P ≃o Q` induces a homeomorphism `|Δ(P)| ≃ₜ |Δ(Q)|`. -/
def orderComplexIsoHomeomorph {P : Type u} {Q : Type v} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    Realization (orderComplex P) ≃ₜ Realization (orderComplex Q) := by
  classical
  refine PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
    (orderComplexMap e.toOrderEmbedding.toOrderHom)
    (orderComplexMap e.symm.toOrderEmbedding.toOrderHom) ?_ ?_
  · rw [← orderComplexMap_comp, show e.symm.toOrderEmbedding.toOrderHom.comp
      e.toOrderEmbedding.toOrderHom = OrderHom.id from OrderHom.ext _ _ (funext e.symm_apply_apply),
      orderComplexMap_id]
  · rw [← orderComplexMap_comp, show e.toOrderEmbedding.toOrderHom.comp
      e.symm.toOrderEmbedding.toOrderHom = OrderHom.id from
        OrderHom.ext _ _ (funext e.apply_symm_apply), orderComplexMap_id]

@[simp, grind =]
theorem orderComplexIsoHomeomorph_val {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (x : Realization (orderComplex P)) :
    (orderComplexIsoHomeomorph e x : Q →₀ ℝ) = Finsupp.mapDomain e x.1 := by
  classical
  dsimp only [orderComplexIsoHomeomorph]
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]; rfl

@[simp, grind =]
theorem orderComplexIsoHomeomorph_symm_val {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (y : Realization (orderComplex Q)) :
    ((orderComplexIsoHomeomorph e).symm y : P →₀ ℝ) = Finsupp.mapDomain e.symm y.1 := by
  classical
  dsimp only [orderComplexIsoHomeomorph]
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_symm_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]; rfl

@[simp, grind =]
theorem orderComplexIsoHomeomorph_vertex {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (e : P ≃o Q) (p : P) :
    orderComplexIsoHomeomorph e (vertex (orderComplex P) p) = vertex (orderComplex Q) (e p) := by
  apply Subtype.ext
  rw [orderComplexIsoHomeomorph_val, vertex_val, vertex_val, Finsupp.mapDomain_single]

private theorem mem_orderComplex_image_dual {P Q : Type u} [Preorder P] [Preorder Q]
    (e : P → Q) (hrev : ∀ a b : P, a ≤ b → e b ≤ e a) {σ : Finset P} (hσ : σ ∈ orderComplex P)
    [DecidableEq Q] : σ.image e ∈ orderComplex Q := by
  rw [mem_orderComplex_iff'] at hσ ⊢
  refine ⟨hσ.1.image _, fun p hp q hq ↦ ?_⟩
  rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hq with ⟨b, hb, rfl⟩
  exact (hσ.2 b hb a ha).imp (hrev _ _) (hrev _ _)

/-- Reversing the order preserves chains and yields the forward simplicial map
`Δ(Pᵒᵈ) → Δ(P)` induced by `OrderDual.ofDual`. -/
def orderComplexDualMap (P : Type u) [Preorder P] [DecidableEq P] :
    PreAbstractSimplicialComplex.SimplicialMap
      (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex where
  toFun := OrderDual.ofDual
  map_face' _ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hσ ⊢
    exact mem_orderComplex_image_dual OrderDual.ofDual (fun _ _ h ↦ h) hσ

/-- The inverse simplicial map `Δ(P) → Δ(Pᵒᵈ)` induced by `OrderDual.toDual`. -/
def orderComplexDualInvMap (P : Type u) [Preorder P] [DecidableEq P] :
    PreAbstractSimplicialComplex.SimplicialMap
      (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex where
  toFun := OrderDual.toDual
  map_face' _ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] at hσ ⊢
    exact mem_orderComplex_image_dual OrderDual.toDual (fun _ _ h ↦ h) hσ

@[simp, grind =]
theorem orderComplexDualMap_apply (P : Type u) [Preorder P] [DecidableEq P] (p : Pᵒᵈ) :
    orderComplexDualMap P p = OrderDual.ofDual p := by rfl

@[simp, grind =]
theorem orderComplexDualInvMap_apply (P : Type u) [Preorder P] [DecidableEq P] (p : P) :
    orderComplexDualInvMap P p = OrderDual.toDual p := by rfl

private theorem mem_orderComplex_map_dual {P Q : Type u} [Preorder P] [Preorder Q]
    (e : P ↪ Q) (hrev : ∀ a b : P, a ≤ b → e b ≤ e a) {σ : Finset P}
    (hσ : σ ∈ orderComplex P) : σ.map e ∈ orderComplex Q := by
  rw [mem_orderComplex_iff'] at hσ ⊢
  refine ⟨hσ.1.map, fun p hp q hq ↦ ?_⟩
  rcases Finset.mem_map.mp hp with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hq with ⟨b, hb, rfl⟩
  exact (hσ.2 b hb a ha).imp (hrev _ _) (hrev _ _)

/-- Reversing the order preserves chains and yields a canonical face-poset isomorphism
`Face (orderComplex Pᵒᵈ) ≃o Face (orderComplex P)`. -/
def orderComplexDualEquiv (P : Type u) [Preorder P] :
    TauCeti.SetLike.Face (orderComplex Pᵒᵈ) ≃o TauCeti.SetLike.Face (orderComplex P) where
  toFun σ := ⟨σ.1.map OrderDual.ofDual.toEmbedding,
    mem_orderComplex_map_dual OrderDual.ofDual.toEmbedding (fun _ _ h ↦ h) σ.2⟩
  invFun σ := ⟨σ.1.map OrderDual.toDual.toEmbedding,
    mem_orderComplex_map_dual OrderDual.toDual.toEmbedding (fun _ _ h ↦ h) σ.2⟩
  left_inv σ := Subtype.ext (by ext x; simp)
  right_inv σ := Subtype.ext (by ext x; simp)
  map_rel_iff' := Finset.map_subset_map

@[simp, grind =]
theorem orderComplexDualEquiv_apply_val (P : Type u) [Preorder P]
    (σ : TauCeti.SetLike.Face (orderComplex Pᵒᵈ)) :
    (orderComplexDualEquiv P σ : Finset P) = σ.1.map OrderDual.ofDual.toEmbedding := by rfl

@[simp, grind =]
theorem orderComplexDualEquiv_symm_apply_val (P : Type u) [Preorder P]
    (σ : TauCeti.SetLike.Face (orderComplex P)) :
    ((orderComplexDualEquiv P).symm σ : Finset Pᵒᵈ) =
      σ.1.map OrderDual.toDual.toEmbedding := by rfl

private theorem simplicialMap_comp_eq_id {α : Type u} {β : Type v}
    [DecidableEq α] [DecidableEq β]
    {A : PreAbstractSimplicialComplex α} {B : PreAbstractSimplicialComplex β}
    (g : B.SimplicialMap A) (f : A.SimplicialMap B) (h : ∀ x, g (f x) = x) :
    g.comp f = PreAbstractSimplicialComplex.SimplicialMap.id A :=
  PreAbstractSimplicialComplex.SimplicialMap.ext (funext fun x ↦ by
    change (g.comp f) x = PreAbstractSimplicialComplex.SimplicialMap.id A x
    rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      PreAbstractSimplicialComplex.SimplicialMap.id_apply]; exact h x)

/-- The canonical homeomorphism `|Δ(Pᵒᵈ)| ≃ₜ |Δ(P)|` induced by `OrderDual.ofDual`. -/
def orderComplexDualHomeomorph (P : Type u) [Preorder P] :
    Realization (orderComplex Pᵒᵈ) ≃ₜ Realization (orderComplex P) := by
  classical
  exact PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
    (orderComplexDualMap P) (orderComplexDualInvMap P)
    (simplicialMap_comp_eq_id _ _ fun _ ↦ rfl)
    (simplicialMap_comp_eq_id _ _ fun _ ↦ rfl)

@[simp, grind =]
theorem orderComplexDualHomeomorph_val (P : Type u) [Preorder P]
    (x : Realization (orderComplex Pᵒᵈ)) :
    (orderComplexDualHomeomorph P x : P →₀ ℝ) = Finsupp.mapDomain OrderDual.ofDual x.1 := by
  classical
  dsimp only [orderComplexDualHomeomorph]
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]; rfl

@[simp, grind =]
theorem orderComplexDualHomeomorph_symm_val (P : Type u) [Preorder P]
    (x : Realization (orderComplex P)) :
    ((orderComplexDualHomeomorph P).symm x : Pᵒᵈ →₀ ℝ) =
      Finsupp.mapDomain OrderDual.toDual x.1 := by
  classical
  dsimp only [orderComplexDualHomeomorph]
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_symm_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]; rfl

@[simp, grind =]
theorem orderComplexDualHomeomorph_vertex (P : Type u) [Preorder P] (p : Pᵒᵈ) :
    orderComplexDualHomeomorph P (vertex (orderComplex Pᵒᵈ) p) =
      vertex (orderComplex P) (OrderDual.ofDual p) := by
  apply Subtype.ext
  rw [orderComplexDualHomeomorph_val, vertex_val, vertex_val, Finsupp.mapDomain_single]

/-- Naturality of `orderComplexDualHomeomorph` with respect to dualized monotone maps
`f.dual : Pᵒᵈ →o Qᵒᵈ`. -/
theorem orderComplexDualHomeomorph_naturality {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] [DecidableEq Q] (f : P →o Q)
    (x : Realization (orderComplex Pᵒᵈ)) :
    orderComplexDualHomeomorph Q ((orderComplexMap f.dual).realizationMap x) =
      (orderComplexMap f).realizationMap (orderComplexDualHomeomorph P x) := by
  apply Subtype.ext
  rw [orderComplexDualHomeomorph_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    orderComplexDualHomeomorph_val, coe_orderComplexMap, coe_orderComplexMap,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl

end OrderComplexEquiv

section FiberCategoryEquiv

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- Categorical equivalence between the lower fiber `LowerFiber f q` (viewed as a thin category)
and the costructured arrow category `CostructuredArrow f.monotone.functor q`. -/
@[expose] def lowerFiberEquivCostructuredArrow (f : P →o Q) (q : Q) :
    LowerFiber f q ≌ CategoryTheory.CostructuredArrow f.monotone.functor q where
  functor := {
    obj p := CostructuredArrow.mk (homOfLE p.2)
    map h := CostructuredArrow.homMk (homOfLE (leOfHom h)) (Subsingleton.elim _ _)
    map_id _ := by ext; apply Subsingleton.elim
    map_comp _ _ := by ext; apply Subsingleton.elim }
  inverse := {
    obj X := ⟨X.left, leOfHom X.hom⟩
    map g := homOfLE (leOfHom g.left)
    map_id _ := Subsingleton.elim _ _
    map_comp _ _ := Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents (fun p ↦ Iso.refl p) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun X ↦ CostructuredArrow.isoMk (Iso.refl X.left) (Subsingleton.elim _ _))
    (fun _ ↦ by ext; apply Subsingleton.elim)
  functor_unitIso_comp _ := by ext; apply Subsingleton.elim

@[simp, grind =]
theorem lowerFiberEquivCostructuredArrow_functor_obj (f : P →o Q) (q : Q) (p : LowerFiber f q) :
    ((lowerFiberEquivCostructuredArrow f q).functor.obj p).left = p.1 := by rfl

@[simp, grind =]
theorem lowerFiberEquivCostructuredArrow_inverse_obj (f : P →o Q) (q : Q)
    (X : CostructuredArrow f.monotone.functor q) :
    ((lowerFiberEquivCostructuredArrow f q).inverse.obj X).1 = X.left := by rfl

/-- Object map of `(lowerFiberEquivCostructuredArrow f q).functor`. -/
theorem lowerFiberEquivCostructuredArrow_functor_obj_eq (f : P →o Q) (q : Q) (p : LowerFiber f q) :
    (lowerFiberEquivCostructuredArrow f q).functor.obj p = CostructuredArrow.mk (homOfLE p.2) := rfl

/-- Object map of `(lowerFiberEquivCostructuredArrow f q).inverse`. -/
theorem lowerFiberEquivCostructuredArrow_inverse_obj_eq (f : P →o Q) (q : Q)
    (X : CostructuredArrow f.monotone.functor q) :
    (lowerFiberEquivCostructuredArrow f q).inverse.obj X = ⟨X.left, leOfHom X.hom⟩ := rfl

/-- Categorical equivalence between the upper fiber `UpperFiber f q` (viewed as a thin category)
and the structured arrow category `StructuredArrow q f.monotone.functor`. -/
@[expose] def upperFiberEquivStructuredArrow (f : P →o Q) (q : Q) :
    UpperFiber f q ≌ CategoryTheory.StructuredArrow q f.monotone.functor where
  functor := {
    obj p := StructuredArrow.mk (homOfLE p.2)
    map h := StructuredArrow.homMk (homOfLE (leOfHom h)) (Subsingleton.elim _ _)
    map_id _ := by ext; apply Subsingleton.elim
    map_comp _ _ := by ext; apply Subsingleton.elim }
  inverse := {
    obj X := ⟨X.right, leOfHom X.hom⟩
    map g := homOfLE (leOfHom g.right)
    map_id _ := Subsingleton.elim _ _
    map_comp _ _ := Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents (fun p ↦ Iso.refl p) (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun X ↦ StructuredArrow.isoMk (Iso.refl X.right) (Subsingleton.elim _ _))
    (fun _ ↦ by ext; apply Subsingleton.elim)
  functor_unitIso_comp _ := by ext; apply Subsingleton.elim

@[simp, grind =]
theorem upperFiberEquivStructuredArrow_functor_obj (f : P →o Q) (q : Q) (p : UpperFiber f q) :
    ((upperFiberEquivStructuredArrow f q).functor.obj p).right = p.1 := by rfl

@[simp, grind =]
theorem upperFiberEquivStructuredArrow_inverse_obj (f : P →o Q) (q : Q)
    (X : StructuredArrow q f.monotone.functor) :
    ((upperFiberEquivStructuredArrow f q).inverse.obj X).1 = X.right := by rfl

/-- Object map of `(upperFiberEquivStructuredArrow f q).functor`. -/
theorem upperFiberEquivStructuredArrow_functor_obj_eq (f : P →o Q) (q : Q) (p : UpperFiber f q) :
    (upperFiberEquivStructuredArrow f q).functor.obj p = StructuredArrow.mk (homOfLE p.2) := rfl

/-- Object map of `(upperFiberEquivStructuredArrow f q).inverse`. -/
theorem upperFiberEquivStructuredArrow_inverse_obj_eq (f : P →o Q) (q : Q)
    (X : StructuredArrow q f.monotone.functor) :
    (upperFiberEquivStructuredArrow f q).inverse.obj X = ⟨X.right, leOfHom X.hom⟩ := rfl

end FiberCategoryEquiv

/-! ### 2. Monotone-Comparison Prism Homotopies and Galois Connections -/

section PrismHomotopy

/-- Given comparable monotone maps `f ≤ g : P →o Q`, the prism order homomorphism
`P × Fin 2 →o Q` sending `(p, 0) ↦ f p` and `(p, 1) ↦ g p`. -/
def monotonePrismOrderHom {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    {f g : P →o Q} (hfg : f ≤ g) : P × Fin 2 →o Q where
  toFun x := if x.2 = 0 then f x.1 else g x.1
  monotone' := by
    rintro ⟨p₁, i₁⟩ ⟨p₂, i₂⟩ ⟨hp, hi⟩
    fin_cases i₁ <;> fin_cases i₂
    · simpa using f.monotone hp
    · simpa using (f.monotone hp).trans (hfg p₂)
    · simp at hi
    · simpa using g.monotone hp

theorem monotonePrismOrderHom_def {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    {f g : P →o Q} (hfg : f ≤ g) :
    (monotonePrismOrderHom hfg : P × Fin 2 → Q) =
      fun x ↦ if x.2 = 0 then f x.1 else g x.1 := by rfl

@[simp, grind =]
theorem monotonePrismOrderHom_zero {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    {f g : P →o Q} (hfg : f ≤ g) (p : P) : monotonePrismOrderHom hfg (p, 0) = f p := by
  simp [monotonePrismOrderHom_def]

@[simp, grind =]
theorem monotonePrismOrderHom_one {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    {f g : P →o Q} (hfg : f ≤ g) (p : P) : monotonePrismOrderHom hfg (p, 1) = g p := by
  simp [monotonePrismOrderHom_def]

private def nervePrismMap {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    {f g : P →o Q} (hfg : f ≤ g) :
    CategoryTheory.nerve P ⊗ (Δ[1] : SSet.{u}) ⟶ CategoryTheory.nerve Q where
  app _ := ↾fun p ↦
    ({ toFun := fun i ↦ monotonePrismOrderHom hfg (p.1.obj i, SSet.stdSimplex.asOrderHom p.2 i)
       monotone' := fun _ _ hij ↦ (monotonePrismOrderHom hfg).monotone
         ⟨leOfHom (p.1.map (homOfLE hij)), (SSet.stdSimplex.asOrderHom p.2).monotone hij⟩ } :
      _ →o Q).monotone.functor
  naturality := fun ⟨Δ₁⟩ ⟨Δ₂⟩ _ ↦ by
    induction Δ₁ using SimplexCategory.rec with | _ _ =>
    induction Δ₂ using SimplexCategory.rec with | _ _ =>
    ext _ : 3; exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _

private def nerveHomotopyOfLe {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    {f g : P →o Q} (hfg : f ≤ g) :
    SSet.Homotopy (nerveMap f.monotone.functor) (nerveMap g.monotone.functor) :=
  SSet.Homotopy.mk' (nervePrismMap hfg)
    (by
      ext ⟨⟨_⟩⟩ σ : 4
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _)
    (by
      ext ⟨⟨_⟩⟩ σ : 4
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _)

/-- A pointwise comparison `f ≤ g` of monotone maps between posets induces an explicit homotopy
between the realized order-complex maps `(orderComplexMap f).realizationMap` and
`(orderComplexMap g).realizationMap`. -/
def monotoneComparisonHomotopy {P Q : Type u} [PartialOrder P] [PartialOrder Q] [DecidableEq Q]
    {f g : P →o Q} (hfg : f ≤ g) :
    (orderComplexMap f).realizationMap.Homotopy (orderComplexMap g).realizationMap :=
  let H := (nerveHomotopyOfLe hfg).toTop
  let eP := CategoryTheory.nerve.toTopOrderComplexHomeomorph P
  let eQ := CategoryTheory.nerve.toTopOrderComplexHomeomorph Q
  { toFun := fun tx ↦ eQ (H (tx.1, eP.symm tx.2))
    continuous_toFun := eQ.continuous.comp
      (H.continuous.comp (continuous_fst.prodMk (eP.symm.continuous.comp continuous_snd)))
    map_zero_left := fun x ↦ by
      dsimp only; rw [H.apply_zero,
        CategoryTheory.nerve.toTopOrderComplexHomeomorph_naturality f (eP.symm x),
        eP.apply_symm_apply]
    map_one_left := fun x ↦ by
      dsimp only; rw [H.apply_one,
        CategoryTheory.nerve.toTopOrderComplexHomeomorph_naturality g (eP.symm x),
        eP.apply_symm_apply] }

/-- At `t = 0`, `monotoneComparisonHomotopy hfg` evaluates to
`(orderComplexMap f).realizationMap`. -/
theorem monotoneComparisonHomotopy_apply_zero {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [DecidableEq Q] {f g : P →o Q} (hfg : f ≤ g) (x : Realization (orderComplex P)) :
    monotoneComparisonHomotopy hfg (0, x) = (orderComplexMap f).realizationMap x :=
  ContinuousMap.Homotopy.apply_zero _ x

/-- At `t = 1`, `monotoneComparisonHomotopy hfg` evaluates to
`(orderComplexMap g).realizationMap`. -/
theorem monotoneComparisonHomotopy_apply_one {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [DecidableEq Q] {f g : P →o Q} (hfg : f ≤ g) (x : Realization (orderComplex P)) :
    monotoneComparisonHomotopy hfg (1, x) = (orderComplexMap g).realizationMap x :=
  ContinuousMap.Homotopy.apply_one _ x

/-- Comparable monotone maps `f ≤ g : P →o Q` induce homotopic maps on realized order complexes. -/
theorem monotoneComparison_homotopic {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [DecidableEq Q] {f g : P →o Q} (hfg : f ≤ g) :
    (orderComplexMap f).realizationMap.Homotopic (orderComplexMap g).realizationMap :=
  ⟨monotoneComparisonHomotopy hfg⟩

/-- A Galois connection `l ⊣ u` between posets induces an explicit homotopy equivalence
`|Δ(P)| ≃ₕ |Δ(Q)|` with forward map `|Δ(l)|` and inverse map `|Δ(u)|`. -/
def galoisConnectionHomotopyEquiv {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [DecidableEq P] [DecidableEq Q] {l : P →o Q} {u : Q →o P} (h : GaloisConnection l u) :
    Realization (orderComplex P) ≃ₕ Realization (orderComplex Q) where
  toFun := (orderComplexMap l).realizationMap
  invFun := (orderComplexMap u).realizationMap
  left_inv := by
    rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp, ← orderComplexMap_comp,
      ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id, ← orderComplexMap_id]
    exact (monotoneComparison_homotopic (f := OrderHom.id) (g := u.comp l) h.le_u_l).symm
  right_inv := by
    rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp, ← orderComplexMap_comp,
      ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id, ← orderComplexMap_id]
    exact monotoneComparison_homotopic (f := l.comp u) (g := OrderHom.id) h.l_u_le

@[simp, grind =]
theorem galoisConnectionHomotopyEquiv_toFun {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [DecidableEq P] [DecidableEq Q] {l : P →o Q} {u : Q →o P} (h : GaloisConnection l u) :
    (galoisConnectionHomotopyEquiv h).toFun = (orderComplexMap l).realizationMap := by rfl

@[simp, grind =]
theorem galoisConnectionHomotopyEquiv_invFun {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [DecidableEq P] [DecidableEq Q] {l : P →o Q} {u : Q →o P} (h : GaloisConnection l u) :
    (galoisConnectionHomotopyEquiv h).invFun = (orderComplexMap u).realizationMap := by rfl

/-- Pointwise evaluation of `galoisConnectionHomotopyEquiv h`. -/
theorem galoisConnectionHomotopyEquiv_apply {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [DecidableEq P] [DecidableEq Q] {l : P →o Q} {u : Q →o P} (h : GaloisConnection l u)
    (x : Realization (orderComplex P)) :
    galoisConnectionHomotopyEquiv h x = (orderComplexMap l).realizationMap x := by
  dsimp only [galoisConnectionHomotopyEquiv]

/-- An idempotent extensive monotone map (closure operator) `c : P →o P` induces a homotopy
equivalence `|Δ(P)| ≃ₕ |Δ({p : P // c p = p})|`. -/
def closureOperatorHomotopyEquiv {P : Type u} [PartialOrder P] [DecidableEq P]
    (c : P →o P) (hle : ∀ p, p ≤ c p) (hidem : ∀ p, c (c p) = c p) :
    Realization (orderComplex P) ≃ₕ Realization (orderComplex {p : P // c p = p}) :=
  galoisConnectionHomotopyEquiv
    (l := ⟨fun p ↦ ⟨c p, hidem p⟩, fun _ _ h ↦ c.monotone h⟩)
    (u := ⟨Subtype.val, fun _ _ h ↦ h⟩) fun p q ↦ by
      change c p ≤ q.1 ↔ p ≤ q.1
      exact ⟨(hle p).trans, fun hpq ↦ by simpa only [q.2] using c.monotone hpq⟩

/-- The forward continuous map of `closureOperatorHomotopyEquiv c hle hidem`. -/
@[simp, grind =]
theorem closureOperatorHomotopyEquiv_toFun {P : Type u} [PartialOrder P] [DecidableEq P]
    (c : P →o P) (hle : ∀ p, p ≤ c p) (hidem : ∀ p, c (c p) = c p) :
    (closureOperatorHomotopyEquiv c hle hidem).toFun =
      (orderComplexMap ⟨fun p ↦ ⟨c p, hidem p⟩, fun _ _ h ↦ c.monotone h⟩).realizationMap := by
  dsimp only [closureOperatorHomotopyEquiv]; exact galoisConnectionHomotopyEquiv_toFun _

@[simp, grind =]
theorem closureOperatorHomotopyEquiv_invFun {P : Type u} [PartialOrder P] [DecidableEq P]
    (c : P →o P) (hle : ∀ p, p ≤ c p) (hidem : ∀ p, c (c p) = c p) :
    (closureOperatorHomotopyEquiv c hle hidem).invFun =
      (orderComplexMap ⟨Subtype.val, fun _ _ h ↦ h⟩).realizationMap := by rfl

/-- Pointwise evaluation of `closureOperatorHomotopyEquiv c hle hidem`. -/
theorem closureOperatorHomotopyEquiv_apply {P : Type u} [PartialOrder P] [DecidableEq P]
    (c : P →o P) (hle : ∀ p, p ≤ c p) (hidem : ∀ p, c (c p) = c p)
    (x : Realization (orderComplex P)) :
    closureOperatorHomotopyEquiv c hle hidem x =
      (orderComplexMap ⟨fun p ↦ ⟨c p, hidem p⟩, fun _ _ h ↦ c.monotone h⟩).realizationMap x :=
  DFunLike.congr_fun (closureOperatorHomotopyEquiv_toFun c hle hidem) x

/-- An idempotent contractive monotone map (interior operator) `c : P →o P` induces a homotopy
equivalence `|Δ(P)| ≃ₕ |Δ({p : P // c p = p})|`. -/
def interiorOperatorHomotopyEquiv {P : Type u} [PartialOrder P] [DecidableEq P]
    (c : P →o P) (hle : ∀ p, c p ≤ p) (hidem : ∀ p, c (c p) = c p) :
    Realization (orderComplex P) ≃ₕ Realization (orderComplex {p : P // c p = p}) :=
  (galoisConnectionHomotopyEquiv
    (l := ⟨Subtype.val, fun _ _ h ↦ h⟩)
    (u := ⟨fun p ↦ ⟨c p, hidem p⟩, fun _ _ h ↦ c.monotone h⟩) fun q p ↦ by
      change q.1 ≤ p ↔ q.1 ≤ c p
      exact ⟨fun hqp ↦ by simpa only [q.2] using c.monotone hqp, (·.trans (hle p))⟩).symm

/-- The forward continuous map of `interiorOperatorHomotopyEquiv c hle hidem`. -/
@[simp, grind =]
theorem interiorOperatorHomotopyEquiv_toFun {P : Type u} [PartialOrder P] [DecidableEq P]
    (c : P →o P) (hle : ∀ p, c p ≤ p) (hidem : ∀ p, c (c p) = c p) :
    (interiorOperatorHomotopyEquiv c hle hidem).toFun =
      (orderComplexMap ⟨fun p ↦ ⟨c p, hidem p⟩, fun _ _ h ↦ c.monotone h⟩).realizationMap := by
  dsimp only [interiorOperatorHomotopyEquiv, ContinuousMap.HomotopyEquiv.symm]
  exact galoisConnectionHomotopyEquiv_invFun _

@[simp, grind =]
theorem interiorOperatorHomotopyEquiv_invFun {P : Type u} [PartialOrder P] [DecidableEq P]
    (c : P →o P) (hle : ∀ p, c p ≤ p) (hidem : ∀ p, c (c p) = c p) :
    (interiorOperatorHomotopyEquiv c hle hidem).invFun =
      (orderComplexMap ⟨Subtype.val, fun _ _ h ↦ h⟩).realizationMap := by
  dsimp only [interiorOperatorHomotopyEquiv, ContinuousMap.HomotopyEquiv.symm]
  exact galoisConnectionHomotopyEquiv_toFun _

/-- Pointwise evaluation of `interiorOperatorHomotopyEquiv c hle hidem`. -/
theorem interiorOperatorHomotopyEquiv_apply {P : Type u} [PartialOrder P] [DecidableEq P]
    (c : P →o P) (hle : ∀ p, c p ≤ p) (hidem : ∀ p, c (c p) = c p)
    (x : Realization (orderComplex P)) :
    interiorOperatorHomotopyEquiv c hle hidem x =
      (orderComplexMap ⟨fun p ↦ ⟨c p, hidem p⟩, fun _ _ h ↦ c.monotone h⟩).realizationMap x :=
  DFunLike.congr_fun (interiorOperatorHomotopyEquiv_toFun c hle hidem) x

private theorem orderComplexMap_const_realizationMap {P Q : Type u} [PartialOrder P]
    [PartialOrder Q] [DecidableEq Q] (q₀ : Q) :
    (orderComplexMap (OrderHom.const P q₀)).realizationMap =
      ContinuousMap.const (Realization (orderComplex P)) (vertex (orderComplex Q) q₀) := by
  ext x q; rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]
  change (Finsupp.mapDomain (fun _ : P ↦ q₀) x.1) q = (vertex (orderComplex Q) q₀ : Q →₀ ℝ) q
  rw [vertex_val, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.single_apply]
  simp only [Finsupp.single_apply]; split_ifs with h
  · simpa [Finsupp.sum] using Realization.sum_eq_one (orderComplex P) x
  · simp [Finsupp.sum]

/-- A poset admitting a conical contraction `p ≤ c p ≥ p₀` has a contractible order complex. -/
theorem contractibleSpace_orderComplex_of_conical {P : Type u} [PartialOrder P]
    (c : P →o P) (p₀ : P) (hle : ∀ p, p ≤ c p) (hp₀ : ∀ p, p₀ ≤ c p) :
    ContractibleSpace (Realization (orderComplex P)) := by
  classical
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨vertex (orderComplex P) p₀, ?_⟩
  rw [← orderComplexMap_const_realizationMap (P := P) p₀,
    ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id, ← orderComplexMap_id]
  exact (monotoneComparison_homotopic hle).trans (monotoneComparison_homotopic hp₀).symm

/-- Dual conical contraction: a poset admitting `p ≥ c p ≤ p₀` has a contractible order complex. -/
theorem contractibleSpace_orderComplex_of_conical_ge {P : Type u} [PartialOrder P]
    (c : P →o P) (p₀ : P) (hle : ∀ p, c p ≤ p) (hp₀ : ∀ p, c p ≤ p₀) :
    ContractibleSpace (Realization (orderComplex P)) := by
  classical
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨vertex (orderComplex P) p₀, ?_⟩
  rw [← orderComplexMap_const_realizationMap (P := P) p₀,
    ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id, ← orderComplexMap_id]
  exact (monotoneComparison_homotopic hle).symm.trans (monotoneComparison_homotopic hp₀)

/-- Any poset with a greatest element has a contractible order complex. -/
theorem contractibleSpace_orderComplex_of_isGreatest {P : Type u} [PartialOrder P]
    {p₀ : P} (hp₀ : ∀ p : P, p ≤ p₀) : ContractibleSpace (Realization (orderComplex P)) :=
  contractibleSpace_orderComplex_of_conical (OrderHom.const P p₀) p₀ hp₀ (fun _ ↦ le_rfl)

/-- Any poset with a least element has a contractible order complex. -/
theorem contractibleSpace_orderComplex_of_isLeast {P : Type u} [PartialOrder P]
    {p₀ : P} (hp₀ : ∀ p : P, p₀ ≤ p) : ContractibleSpace (Realization (orderComplex P)) :=
  contractibleSpace_orderComplex_of_conical_ge (OrderHom.const P p₀) p₀ hp₀ (fun _ ↦ le_rfl)

/-- Any poset with a top element has a contractible order complex. -/
theorem contractibleSpace_orderComplex_of_orderTop (P : Type u) [PartialOrder P] [OrderTop P] :
    ContractibleSpace (Realization (orderComplex P)) :=
  contractibleSpace_orderComplex_of_isGreatest (fun _ ↦ le_top)

/-- Any poset with a bottom element has a contractible order complex. -/
theorem contractibleSpace_orderComplex_of_orderBot (P : Type u) [PartialOrder P] [OrderBot P] :
    ContractibleSpace (Realization (orderComplex P)) :=
  contractibleSpace_orderComplex_of_isLeast (fun _ ↦ bot_le)

end PrismHomotopy

/-! ### 3. Barycentric Subdivision and Subcomplex Order Complexes -/

section BarycentricSubdivision

/-- The canonical homeomorphism `|Δ(Face K)| ≃ₜ |K|` identifying the order complex of the face
poset of an abstract simplicial complex `K` with its geometric realization. -/
def barycentricSubdivisionOrderComplexHomeomorph {α : Type u} (K : AbstractSimplicialComplex α) :
    Realization (orderComplex (TauCeti.SetLike.Face K)) ≃ₜ Realization K :=
  barycentricSubdivisionRealizationHomeomorph K

@[simp, grind =]
theorem barycentricSubdivisionOrderComplexHomeomorph_apply {α : Type u}
    (K : AbstractSimplicialComplex α) (x : Realization (orderComplex (TauCeti.SetLike.Face K))) :
    barycentricSubdivisionOrderComplexHomeomorph K x = barycentricSubdivisionRealizationMap K x :=
  barycentricSubdivisionRealizationHomeomorph_apply K x

/-- Under `barycentricSubdivisionOrderComplexHomeomorph K`, the vertex corresponding to a face `σ`
maps to the barycenter of `σ`. -/
theorem barycentricSubdivisionOrderComplexHomeomorph_vertex {α : Type u}
    (K : AbstractSimplicialComplex α) (σ : TauCeti.SetLike.Face K) :
    (barycentricSubdivisionOrderComplexHomeomorph K
      (vertex (orderComplex (TauCeti.SetLike.Face K)) σ) : α →₀ ℝ) = faceBarycenter K σ := by
  rw [barycentricSubdivisionOrderComplexHomeomorph_apply]
  exact barycentricSubdivisionRealizationMap_vertex K σ

/-- On the order complex of a poset `P`, the realized `maxOrderHom` map is homotopic to the
barycentric subdivision homeomorphism `|Δ(Face (orderComplex P))| ≃ₜ |Δ(P)|`. -/
theorem homotopic_maxOrderHom_barycentricSubdivision {P : Type u} [PartialOrder P] [DecidableEq P] :
    ContinuousMap.Homotopic
      (orderComplexMap (CategoryTheory.nerve.maxOrderHom P)).realizationMap
      (ContinuousMap.ofClass (barycentricSubdivisionOrderComplexHomeomorph (orderComplex P))) := by
  dsimp only [barycentricSubdivisionOrderComplexHomeomorph]
  exact CategoryTheory.nerve.homotopic_orderComplexMap_maxOrderHom_barycentricSubdivision P

private def faceInclTop {α : Type u} (L : PreAbstractSimplicialComplex α) :
    TauCeti.SetLike.Face L →o TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex α) :=
  ⟨fun σ ↦ ⟨σ.1, (L.isRelLowerSet_faces σ.2).1⟩, fun _ _ h ↦ h⟩

private theorem faceInclTop_injective {α : Type u} (L : PreAbstractSimplicialComplex α) :
    Function.Injective (faceInclTop L) := fun _ _ h ↦
  Subtype.ext (congrArg (fun x : TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex α) ↦ x.1) h)

private theorem support_barycentricSubdivisionRealizationMap_eq_biUnion {α : Type u}
    [DecidableEq α] (K : AbstractSimplicialComplex α)
    (y : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)) :
    (barycentricSubdivisionRealizationMap K y : α →₀ ℝ).support =
      y.1.support.biUnion (fun σ ↦ σ.1) := by
  ext v; simp only [Finsupp.mem_support_iff, Finset.mem_biUnion]
  rw [barycentricSubdivisionRealizationMap_val, barycentricSubdivisionLinearMap_apply]
  constructor
  · intro hne; by_contra hall; push Not at hall
    exact hne (Finset.sum_eq_zero fun σ hσ ↦ by simp [hall σ (Finsupp.mem_support_iff.mp hσ)])
  · rintro ⟨σ, hσ, hvσ⟩
    have hσ' : σ ∈ y.1.support := Finsupp.mem_support_iff.mpr hσ
    refine ne_of_gt (Finset.sum_pos' (fun τ _ ↦ ?_) ⟨σ, hσ', ?_⟩)
    · split_ifs
      · exact mul_nonneg (Realization.nonneg _ y τ) (inv_nonneg.mpr (Nat.cast_nonneg _))
      · simp
    · have hcard : (0 : ℝ) < (σ.1.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (K.isRelLowerSet_faces σ.2).1)
      simp [hvσ, mul_pos (Realization.pos_of_mem_support _ y hσ') (inv_pos.mpr hcard)]

private theorem mem_support_barycentricSubdivision_top_iff {α : Type u}
    (L : PreAbstractSimplicialComplex α)
    (y : Realization (orderComplex (TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex α)))) :
    (barycentricSubdivisionOrderComplexHomeomorph (⊤ : AbstractSimplicialComplex α) y :
        α →₀ ℝ).support ∈ L ↔
      ∀ σ ∈ y.1.support, σ.1 ∈ L := by
  classical
  rw [barycentricSubdivisionOrderComplexHomeomorph_apply]
  have hsupp := support_barycentricSubdivisionRealizationMap_eq_biUnion
    (⊤ : AbstractSimplicialComplex α) y
  have hmem := (mem_orderComplex_iff').mp (AbstractSimplicialComplex.support_mem
    (orderComplex (TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex α))) y)
  constructor
  · intro hL σ hσ; rw [hsupp] at hL
    exact (L.isRelLowerSet_faces hL).2 (Finset.subset_biUnion_of_mem (fun τ ↦ τ.1) hσ)
      ((⊤ : AbstractSimplicialComplex α).isRelLowerSet_faces σ.2).1
  · intro hall
    obtain ⟨σ₀, hσ₀, hmax⟩ := Finset.exists_max_image y.1.support (fun τ ↦ τ.1.card) hmem.1
    have hEq : y.1.support.biUnion (fun τ ↦ τ.1) = σ₀.1 := by
      refine Finset.Subset.antisymm (fun v hv ↦ ?_) (Finset.subset_biUnion_of_mem (fun τ ↦ τ.1) hσ₀)
      rcases Finset.mem_biUnion.mp hv with ⟨τ, hτ, hvτ⟩
      rcases hmem.2 τ hτ σ₀ hσ₀ with hle | hle
      · exact hle hvτ
      · exact (Finset.eq_of_subset_of_card_le hle (hmax τ hτ)) ▸ hvτ
    rw [hsupp.trans hEq]; exact hall σ₀ hσ₀

private theorem isClosedEmbedding_orderComplexMap_faceInclTop {α : Type u} [DecidableEq α]
    (L : PreAbstractSimplicialComplex α) :
    Topology.IsClosedEmbedding (orderComplexMap (faceInclTop L)).realizationMap := by
  let φ := (orderComplexMap (faceInclTop L)).realizationMap
  have hinj : Function.Injective φ :=
    (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_injective_iff _).mpr (by
      rw [coe_orderComplexMap]; exact faceInclTop_injective L)
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap φ.continuous hinj ?_
  intro C hC; rw [AbstractSimplicialComplex.isClosed_iff_faceInclusion]; intro ρ
  let ρ' : Finset (TauCeti.SetLike.Face L) :=
    ρ.1.preimage (faceInclTop L) (faceInclTop_injective L).injOn
  by_cases hne : ρ'.Nonempty
  · have hρ'mem : ρ' ∈ orderComplex (TauCeti.SetLike.Face L) := by
      rw [mem_orderComplex_iff']; have hρ := (mem_orderComplex_iff').mp ρ.2
      exact ⟨hne, fun a ha b hb ↦ hρ.2 _ (Finset.mem_preimage.mp ha) _ (Finset.mem_preimage.mp hb)⟩
    let fρ' : TauCeti.SetLike.Face (orderComplex (TauCeti.SetLike.Face L)) := ⟨ρ', hρ'mem⟩
    have himg_sub : ρ'.image (faceInclTop L) ⊆ ρ.1 := fun τ hτ ↦ by
      rcases Finset.mem_image.mp hτ with ⟨σ, hσ, rfl⟩; exact Finset.mem_preimage.mp hσ
    let j : StandardSimplex fρ'.1 → StandardSimplex ρ.1 := fun u ↦
      ⟨(StandardSimplex.map u (faceInclTop L)).1, convexHull_mono (by
        simp only [Finset.coe_image]
        exact Set.image_mono (by
          simpa only [Finset.coe_image] using Finset.coe_subset.mpr himg_sub))
        (StandardSimplex.map u _).2⟩
    have hjcont : Continuous j := continuous_induced_rng.mpr
      ((continuous_induced_dom :
        Continuous (fun x : StandardSimplex (fρ'.1.image (faceInclTop L)) ↦
          (x.1 : TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex α) → ℝ))).comp
        (StandardSimplex.continuous_map (σ := fρ'.1) (faceInclTop L)))
    have hpre : faceInclusion _ ρ ⁻¹' (φ '' C) =
        j '' (faceInclusion (orderComplex (TauCeti.SetLike.Face L)) fρ' ⁻¹' C) := by
      ext u; constructor
      · rintro ⟨x, hxC, hφx⟩
        have hval : Finsupp.mapDomain (faceInclTop L) x.1 = u.1 := by
          have := congrArg Subtype.val hφx
          rwa [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
            coe_orderComplexMap, faceInclusion_val] at this
        have hsupp : x.1.support ⊆ ρ' := fun σ hσ ↦ by
          rw [Finset.mem_preimage]; refine StandardSimplex.support_subset u ?_
          rw [← hval, Finsupp.mem_support_iff,
            Finsupp.mapDomain_apply_of_injective (faceInclTop_injective L)]
          exact Finsupp.mem_support_iff.mp hσ
        let u₀ : StandardSimplex fρ'.1 := ⟨x.1, by
          simp only [Finset.coe_image]
          exact AbstractSimplicialComplex.mem_standardSimplex_iff.mpr
            ⟨Realization.nonneg _ x, Realization.sum_eq_one _ x, hsupp⟩⟩
        refine ⟨u₀, ?_, Subtype.ext ((StandardSimplex.map_val u₀ _).trans hval)⟩
        change faceInclusion _ fρ' u₀ ∈ C
        rwa [show faceInclusion _ fρ' u₀ = x from Subtype.ext (faceInclusion_val _ fρ' u₀)]
      · rintro ⟨u₀, hu₀, rfl⟩
        refine ⟨faceInclusion _ fρ' u₀, hu₀, Subtype.ext ?_⟩
        rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
          coe_orderComplexMap, faceInclusion_val, faceInclusion_val]
        exact (StandardSimplex.map_val u₀ (faceInclTop L)).symm
    rw [hpre]
    exact (((hC.preimage (continuous_faceInclusion _ fρ')).isCompact).image hjcont).isClosed
  · have hempty : faceInclusion _ ρ ⁻¹' (φ '' C) = ∅ := by
      ext u; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]
      intro x _ hφx
      have hval : Finsupp.mapDomain (faceInclTop L) x.1 = u.1 := by
        have := congrArg Subtype.val hφx
        rwa [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
          coe_orderComplexMap, faceInclusion_val] at this
      obtain ⟨σ, hσ⟩ := ((orderComplex (TauCeti.SetLike.Face L)).isRelLowerSet_faces
        (AbstractSimplicialComplex.support_mem _ x)).1
      refine hne ⟨σ, Finset.mem_preimage.mpr (StandardSimplex.support_subset u ?_)⟩
      rw [← hval, Finsupp.mem_support_iff,
        Finsupp.mapDomain_apply_of_injective (faceInclTop_injective L)]
      exact Finsupp.mem_support_iff.mp hσ
    rw [hempty]; exact isClosed_empty

private theorem range_orderComplexMap_faceInclTop {α : Type u} [DecidableEq α]
    (L : PreAbstractSimplicialComplex α) :
    Set.range (orderComplexMap (faceInclTop L)).realizationMap =
      Set.ofPred fun y :
          Realization (orderComplex (TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex α))) ↦
        ∀ σ ∈ y.1.support, σ.1 ∈ L := by
  ext y; constructor
  · rintro ⟨x, rfl⟩ τ hτ
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap,
      Finsupp.mem_support_iff] at hτ
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hτ)) with
      ⟨σ, _, rfl⟩
    exact σ.2
  · intro hall
    let f : TauCeti.SetLike.Face L →₀ ℝ :=
      Finsupp.comapDomain (faceInclTop L) y.1 (faceInclTop_injective L).injOn
    have hmap : Finsupp.mapDomain (faceInclTop L) f = y.1 := by
      ext τ; by_cases hτ : τ ∈ y.1.support
      · have heq : τ = faceInclTop L ⟨τ.1, hall τ hτ⟩ := Subtype.ext rfl
        rw [heq, Finsupp.mapDomain_apply_of_injective (faceInclTop_injective L)]
        exact Finsupp.comapDomain_apply _ _ _ _
      · rw [Finsupp.notMem_support_iff.mp hτ]
        by_cases hrange : ∃ σ : TauCeti.SetLike.Face L, faceInclTop L σ = τ
        · rcases hrange with ⟨σ, rfl⟩
          rw [Finsupp.mapDomain_apply_of_injective (faceInclTop_injective L),
            Finsupp.comapDomain_apply]
          exact Finsupp.notMem_support_iff.mp hτ
        · exact Finsupp.mapDomain_of_notMem_range _ _ hrange
    have hf_supp : f.support ∈ orderComplex (TauCeti.SetLike.Face L) := by
      rw [mem_orderComplex_iff']
      have hy := (mem_orderComplex_iff').mp (AbstractSimplicialComplex.support_mem _ y)
      refine ⟨?_, fun a ha b hb ↦ hy.2 (faceInclTop L a) ?_ (faceInclTop L b) ?_⟩
      · rcases hy.1 with ⟨τ, hτ⟩
        exact ⟨⟨τ.1, hall τ hτ⟩, by
          rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
          exact Finsupp.mem_support_iff.mp hτ⟩
      · rw [Finsupp.mem_support_iff] at ha ⊢; rwa [Finsupp.comapDomain_apply] at ha
      · rw [Finsupp.mem_support_iff] at hb ⊢; rwa [Finsupp.comapDomain_apply] at hb
    have hf_mem : f ∈ (standardGeometricComplex (orderComplex (TauCeti.SetLike.Face L))).space := by
      rw [AbstractSimplicialComplex.mem_realization_iff]; refine ⟨f.support, hf_supp, ?_⟩
      simp only [Finset.coe_image]; rw [AbstractSimplicialComplex.mem_standardSimplex_iff]
      refine ⟨fun σ ↦ Realization.nonneg _ y (faceInclTop L σ), ?_, Finset.Subset.refl _⟩
      have hsum : (Finsupp.mapDomain (faceInclTop L) f).sum (fun _ r ↦ r) =
          f.sum (fun _ r ↦ r) := Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [← hsum, hmap]; exact Realization.sum_eq_one _ y
    refine ⟨⟨f, hf_mem⟩, Subtype.ext ?_⟩
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]
    exact hmap

/-- Canonical homeomorphism `|Δ(Face L)| ≃ₜ L.Realization` identifying the order complex of the
face poset of any pre-abstract simplicial complex `L` with its geometric realization. -/
def subcomplexOrderComplexHomeomorph {α : Type u} (L : PreAbstractSimplicialComplex α) :
    Realization (orderComplex (TauCeti.SetLike.Face L)) ≃ₜ L.Realization :=
  let _ : DecidableEq α := Classical.decEq α
  let eEmb := (isClosedEmbedding_orderComplexMap_faceInclTop L).isEmbedding.toHomeomorph
  let eSet :
      Set.range (orderComplexMap (faceInclTop L)).realizationMap ≃ₜ
        {y : Realization (orderComplex (TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex α))) //
          ∀ σ ∈ y.1.support, σ.1 ∈ L} :=
    Homeomorph.setCongr (range_orderComplexMap_faceInclTop L)
  let eTop :
      {y : Realization (orderComplex (TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex α))) //
        ∀ σ ∈ y.1.support, σ.1 ∈ L} ≃ₜ L.Realization :=
    { toFun := fun y ↦
        ⟨barycentricSubdivisionOrderComplexHomeomorph (⊤ : AbstractSimplicialComplex α) y.1,
          (mem_support_barycentricSubdivision_top_iff L y.1).mpr y.2⟩
      invFun := fun z ↦
        ⟨(barycentricSubdivisionOrderComplexHomeomorph (⊤ : AbstractSimplicialComplex α)).symm z.1,
          (mem_support_barycentricSubdivision_top_iff L _).mp (by
            rw [(barycentricSubdivisionOrderComplexHomeomorph _).apply_symm_apply]; exact z.2)⟩
      left_inv := fun y ↦ Subtype.ext
        ((barycentricSubdivisionOrderComplexHomeomorph _).symm_apply_apply y.1)
      right_inv := fun z ↦ Subtype.ext
        ((barycentricSubdivisionOrderComplexHomeomorph _).apply_symm_apply z.1)
      continuous_toFun :=
        ((barycentricSubdivisionOrderComplexHomeomorph _).continuous.comp
          continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((barycentricSubdivisionOrderComplexHomeomorph _).symm.continuous.comp
          continuous_subtype_val).subtype_mk _ }
  (eEmb.trans eSet).trans eTop

@[simp, grind =]
theorem subcomplexOrderComplexHomeomorph_vertex {α : Type u}
    (L : PreAbstractSimplicialComplex α) (σ : TauCeti.SetLike.Face L) :
    ((subcomplexOrderComplexHomeomorph L
      (vertex (orderComplex (TauCeti.SetLike.Face L)) σ) :
      Realization (⊤ : AbstractSimplicialComplex α)) : α →₀ ℝ) =
      faceBarycenter (⊤ : AbstractSimplicialComplex α) ⟨σ.1, (L.isRelLowerSet_faces σ.2).1⟩ := by
  let _ : DecidableEq α := Classical.decEq α
  dsimp only [subcomplexOrderComplexHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
    Topology.IsEmbedding.toHomeomorph]
  change (barycentricSubdivisionOrderComplexHomeomorph (⊤ : AbstractSimplicialComplex α)
    ((orderComplexMap (faceInclTop L)).realizationMap
      (vertex (orderComplex (TauCeti.SetLike.Face L)) σ)) : α →₀ ℝ) = _
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex, orderComplexMap_apply,
    barycentricSubdivisionOrderComplexHomeomorph_vertex]; rfl

/-- Pointwise evaluation of `subcomplexOrderComplexHomeomorph L` on `α →₀ ℝ` coordinates. -/
theorem subcomplexOrderComplexHomeomorph_apply {α : Type u}
    (L : PreAbstractSimplicialComplex α) (x : Realization (orderComplex (TauCeti.SetLike.Face L))) :
    ((subcomplexOrderComplexHomeomorph L x :
        Realization (⊤ : AbstractSimplicialComplex α)) : α →₀ ℝ) =
      barycentricSubdivisionLinearMap (⊤ : AbstractSimplicialComplex α)
        (Finsupp.mapDomain (fun σ : TauCeti.SetLike.Face L ↦
          (⟨σ.1, (L.isRelLowerSet_faces σ.2).1⟩ :
            TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex α))) x.1) := by
  let _ : DecidableEq α := Classical.decEq α
  dsimp only [subcomplexOrderComplexHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
    Topology.IsEmbedding.toHomeomorph]
  change (barycentricSubdivisionOrderComplexHomeomorph (⊤ : AbstractSimplicialComplex α)
    ((orderComplexMap (faceInclTop L)).realizationMap x) : α →₀ ℝ) = _
  rw [barycentricSubdivisionOrderComplexHomeomorph_apply]
  exact (barycentricSubdivisionRealizationMap_val (⊤ : AbstractSimplicialComplex α) _).trans
    (congrArg _ (by
      rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]; rfl))

end BarycentricSubdivision

/-! ### 4. Quillen's Poset Fiber Theorem A (Inductive Cofiber-Gluing Proof) -/

section QuillenPosetFiberTheorem

private def homotopyEquivOfHomotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) {f : C(X, Y)} (h : e.toFun.Homotopic f) : X ≃ₕ Y where
  toFun := f; invFun := e.invFun
  left_inv := ((ContinuousMap.Homotopic.refl e.invFun).comp h.symm).trans e.left_inv
  right_inv := (h.symm.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv

private def homotopyEquivOfContractible {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace X] [ContractibleSpace Y] (f : C(X, Y)) : X ≃ₕ Y :=
  let e : X ≃ₕ Y := Classical.choice (ContractibleSpace.hequiv X Y)
  homotopyEquivOfHomotopic e (ContinuousMap.homotopic_of_contractibleSpace e.toFun f)

private theorem nerve_simplex_ext {P : Type u} [PartialOrder P] {n : ℕ}
    {c₁ c₂ : (CategoryTheory.nerve P) _⦋n⦌} (h : ∀ i, c₁.obj i = c₂.obj i) : c₁ = c₂ :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ Subsingleton.elim _ _

private theorem mono_nerveMap_of_injective {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) (hf : Function.Injective f) :
    Mono (nerveMap f.monotone.functor) := by
  have : ∀ Δ : SimplexCategoryᵒᵖ, Mono ((nerveMap f.monotone.functor).app Δ) := fun Δ ↦ by
    rw [CategoryTheory.mono_iff_injective]; intro c₁ c₂ h
    exact nerve_simplex_ext fun i ↦
      hf (congrArg (fun F : ComposableArrows Q Δ.unop.len ↦ F.obj i) h)
  exact NatTrans.mono_of_mono_app _

private def liftNerveSimplex {P : Type u} [PartialOrder P] {S : Set P} {n : ℕ}
    (c : (CategoryTheory.nerve P) _⦋n⦌) (hS : ∀ i : Fin (n + 1), c.obj i ∈ S) :
    (CategoryTheory.nerve S) _⦋n⦌ where
  obj i := ⟨c.obj i, hS i⟩; map hij := homOfLE (leOfHom (c.map hij))
  map_id _ := Subsingleton.elim _ _; map_comp _ _ := Subsingleton.elim _ _

private theorem isPushout_nerve_of_chain_cover {P : Type u} [PartialOrder P]
    (S₁ S₂ : Set P) (hcov : ∀ (n : ℕ) (c : (CategoryTheory.nerve P) _⦋n⦌),
      (∀ i, c.obj i ∈ S₁) ∨ (∀ i, c.obj i ∈ S₂)) :
    let i₁₂ : (S₁ ∩ S₂ : Set P) →o S₁ := ⟨fun x ↦ ⟨x.1, x.2.1⟩, fun _ _ h ↦ h⟩
    let i₂₁ : (S₁ ∩ S₂ : Set P) →o S₂ := ⟨fun x ↦ ⟨x.1, x.2.2⟩, fun _ _ h ↦ h⟩
    let j₁ : S₁ →o P := ⟨Subtype.val, fun _ _ h ↦ h⟩
    let j₂ : S₂ →o P := ⟨Subtype.val, fun _ _ h ↦ h⟩
    IsPushout (nerveMap i₁₂.monotone.functor) (nerveMap i₂₁.monotone.functor)
      (nerveMap j₁.monotone.functor) (nerveMap j₂.monotone.functor) := by
  classical
  let i₁₂ : (S₁ ∩ S₂ : Set P) →o S₁ := ⟨fun x ↦ ⟨x.1, x.2.1⟩, fun _ _ h ↦ h⟩
  let i₂₁ : (S₁ ∩ S₂ : Set P) →o S₂ := ⟨fun x ↦ ⟨x.1, x.2.2⟩, fun _ _ h ↦ h⟩
  let j₁ : S₁ →o P := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let j₂ : S₂ →o P := ⟨Subtype.val, fun _ _ h ↦ h⟩
  have hcomm : nerveMap i₁₂.monotone.functor ≫ nerveMap j₁.monotone.functor =
      nerveMap i₂₁.monotone.functor ≫ nerveMap j₂.monotone.functor := by
    ext ⟨⟨_⟩⟩ c : 4; exact nerve_simplex_ext fun _ ↦ rfl
  have hcompat : ∀ (s : Limits.PushoutCocone (nerveMap i₁₂.monotone.functor)
      (nerveMap i₂₁.monotone.functor)) (Δ : SimplexCategoryᵒᵖ) (c : (CategoryTheory.nerve P).obj Δ)
      (h₁ : ∀ i, c.obj i ∈ S₁) (h₂ : ∀ i, c.obj i ∈ S₂),
      s.inl.app Δ (liftNerveSimplex c h₁) = s.inr.app Δ (liftNerveSimplex c h₂) := by
    intro s Δ c h₁ h₂
    let c₁₂ : (CategoryTheory.nerve (S₁ ∩ S₂ : Set P)).obj Δ :=
      liftNerveSimplex c (fun i ↦ ⟨h₁ i, h₂ i⟩)
    rw [show liftNerveSimplex c h₁ = (nerveMap i₁₂.monotone.functor).app Δ c₁₂ from
        nerve_simplex_ext fun _ ↦ rfl,
      show liftNerveSimplex c h₂ = (nerveMap i₂₁.monotone.functor).app Δ c₁₂ from
        nerve_simplex_ext fun _ ↦ rfl]
    exact congrFun (congrArg (fun η ↦ η.app Δ) s.condition) c₁₂
  refine ⟨⟨hcomm⟩, ⟨Limits.PushoutCocone.IsColimit.mk _ (fun s ↦
    { app := fun Δ ↦ ↾fun c ↦
        if h₁ : ∀ i, c.obj i ∈ S₁ then s.inl.app Δ (liftNerveSimplex c h₁)
        else s.inr.app Δ (liftNerveSimplex c ((hcov Δ.unop.len c).resolve_left h₁))
      naturality := fun Δ₁ Δ₂ θ ↦ by
        ext c
        change (if h₁ : ∀ i, ((CategoryTheory.nerve P).map θ c).obj i ∈ S₁ then _ else _) =
          s.pt.map θ (if h₁ : ∀ i, c.obj i ∈ S₁ then _ else _)
        by_cases h₁ : ∀ i, c.obj i ∈ S₁
        · have h₁' : ∀ i, ((CategoryTheory.nerve P).map θ c).obj i ∈ S₁ :=
            fun i ↦ h₁ (θ.unop.toOrderHom i)
          rw [dite_eq_left h₁, dite_eq_left h₁']
          have hnat := CategoryTheory.NatTrans.naturality_apply s.inl θ (liftNerveSimplex c h₁)
          rwa [show (CategoryTheory.nerve S₁).map θ (liftNerveSimplex c h₁) =
            liftNerveSimplex ((CategoryTheory.nerve P).map θ c) h₁' from
              nerve_simplex_ext fun _ ↦ rfl] at hnat
        · have h₂ := (hcov Δ₁.unop.len c).resolve_left h₁
          have h₂' : ∀ i, ((CategoryTheory.nerve P).map θ c).obj i ∈ S₂ :=
            fun i ↦ h₂ (θ.unop.toOrderHom i)
          have hnat := CategoryTheory.NatTrans.naturality_apply s.inr θ (liftNerveSimplex c h₂)
          rw [show (CategoryTheory.nerve S₂).map θ (liftNerveSimplex c h₂) =
            liftNerveSimplex ((CategoryTheory.nerve P).map θ c) h₂' from
              nerve_simplex_ext fun _ ↦ rfl] at hnat
          rw [dite_eq_right h₁]
          by_cases h₁' : ∀ i, ((CategoryTheory.nerve P).map θ c).obj i ∈ S₁
          · rw [dite_eq_left h₁']
            change s.inl.app Δ₂ (liftNerveSimplex ((CategoryTheory.nerve P).map θ c) h₁') = _
            rw [hcompat s Δ₂ _ h₁' h₂']; exact hnat
          · rw [dite_eq_right h₁']; exact hnat }) ?_ ?_ ?_⟩⟩
  · intro s; ext Δ c
    have h₁ : ∀ i, ((nerveMap j₁.monotone.functor).app Δ c).obj i ∈ S₁ := fun i ↦ (c.obj i).2
    change (if h : ∀ i, ((nerveMap j₁.monotone.functor).app Δ c).obj i ∈ S₁ then _ else _) = _
    rw [dite_eq_left h₁]; exact congrArg (s.inl.app Δ) (nerve_simplex_ext fun _ ↦ rfl)
  · intro s; ext Δ c
    have h₂ : ∀ i, ((nerveMap j₂.monotone.functor).app Δ c).obj i ∈ S₂ := fun i ↦ (c.obj i).2
    change (if h : ∀ i, ((nerveMap j₂.monotone.functor).app Δ c).obj i ∈ S₁ then _ else _) = _
    by_cases h₁ : ∀ i, ((nerveMap j₂.monotone.functor).app Δ c).obj i ∈ S₁
    · rw [dite_eq_left h₁]
      change s.inl.app Δ (liftNerveSimplex ((nerveMap j₂.monotone.functor).app Δ c) h₁) = _
      rw [hcompat s Δ _ h₁ h₂]; exact congrArg (s.inr.app Δ) (nerve_simplex_ext fun _ ↦ rfl)
    · rw [dite_eq_right h₁]; exact congrArg (s.inr.app Δ) (nerve_simplex_ext fun _ ↦ rfl)
  · intro s m hm₁ hm₂; ext Δ c
    change m.app Δ c = if h₁ : ∀ i, c.obj i ∈ S₁ then _ else _
    by_cases h₁ : ∀ i, c.obj i ∈ S₁
    · rw [dite_eq_left h₁, ← hm₁]
      simp [show (nerveMap j₁.monotone.functor).app Δ (liftNerveSimplex c h₁) = c from
        nerve_simplex_ext fun _ ↦ rfl]
    · have h₂ := (hcov Δ.unop.len c).resolve_left h₁
      rw [dite_eq_right h₁, ← hm₂]
      simp [show (nerveMap j₂.monotone.functor).app Δ (liftNerveSimplex c h₂) = c from
        nerve_simplex_ext fun _ ↦ rfl]

private def homotopyPushoutCast {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] {f₁ f₂ : C(A, X)} {g₁ g₂ : C(A, Y)} (hf : f₁ = f₂) (hg : g₁ = g₂) :
    HomotopyPushout f₁ g₁ ≃ₕ HomotopyPushout f₂ g₂ := by
  subst hf; subst hg; exact ContinuousMap.HomotopyEquiv.refl _

private theorem homotopyPushoutCast_inl {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] {f₁ f₂ : C(A, X)} {g₁ g₂ : C(A, Y)} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (x : X) : homotopyPushoutCast hf hg (.inl f₁ g₁ x) = .inl f₂ g₂ x := by subst hf hg; rfl

private theorem homotopyPushoutCast_inr {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] {f₁ f₂ : C(A, X)} {g₁ g₂ : C(A, Y)} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (y : Y) : homotopyPushoutCast hf hg (.inr f₁ g₁ y) = .inr f₂ g₂ y := by subst hf hg; rfl

private theorem homotopyPushoutCast_mkCyl {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] {f₁ f₂ : C(A, X)} {g₁ g₂ : C(A, Y)} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (p : unitInterval × A) :
    homotopyPushoutCast hf hg (.mkCyl f₁ g₁ p) = .mkCyl f₂ g₂ p := by subst hf hg; rfl

private def pushoutGluingHomotopyEquiv {A X Y Z A' X' Y' Z' : TopCat.{u}}
    {i : A ⟶ X} {g : A ⟶ Y} {j : X ⟶ Z} {k : Y ⟶ Z}
    {i' : A' ⟶ X'} {g' : A' ⟶ Y'} {j' : X' ⟶ Z'} {k' : Y' ⟶ Z'}
    (hZ : IsPushout i g j k) (hZ' : IsPushout i' g' j' k')
    (hi : Topology.IsEmbedding i) (hiHEP : TauCeti.HasHomotopyExtensionProperty (Set.range i))
    (hi' : Topology.IsEmbedding i') (hi'HEP : TauCeti.HasHomotopyExtensionProperty (Set.range i'))
    (eu : A ≃ₕ A') (ev : X ≃ₕ X') (ew : Y ≃ₕ Y') (φ : Z ⟶ Z')
    (hi_comm : ev.toFun.comp i.hom = i'.hom.comp eu.toFun)
    (hg_comm : ew.toFun.comp g.hom = g'.hom.comp eu.toFun)
    (hj_comm : φ.hom.comp j.hom = j'.hom.comp ev.toFun)
    (hk_comm : φ.hom.comp k.hom = k'.hom.comp ew.toFun) : Z ≃ₕ Z' :=
  let hpZ := HomotopyPushout.homotopyEquivPushoutOfLeft hZ hi hiHEP
  let hpZ' := HomotopyPushout.homotopyEquivPushoutOfLeft hZ' hi' hi'HEP
  let eL := HomotopyPushout.homotopyEquivLeft i.hom g.hom ev
  let eR := ((HomotopyPushout.symmHomeomorph (ev.toFun.comp i.hom) g.hom).toHomotopyEquiv.trans
    (HomotopyPushout.homotopyEquivLeft g.hom (ev.toFun.comp i.hom) ew)).trans
    (HomotopyPushout.symmHomeomorph (ew.toFun.comp g.hom) (ev.toFun.comp i.hom)).toHomotopyEquiv
  let eHP := ((eL.trans eR).trans (homotopyPushoutCast hi_comm hg_comm)).trans
    (HomotopyPushout.homotopyEquivMid i'.hom g'.hom eu)
  have hsq : hpZ'.toFun.comp eHP.toFun = φ.hom.comp hpZ.toFun := ContinuousMap.ext fun p ↦ by
    induction p using HomotopyPushout.ind with
    | left x =>
      change hpZ' (HomotopyPushout.homotopyEquivMid i'.hom g'.hom eu (homotopyPushoutCast
        hi_comm hg_comm (HomotopyPushout.symmHomeomorph _ _ (HomotopyPushout.homotopyEquivLeft _ _
          ew (HomotopyPushout.symmHomeomorph _ _ (eL (HomotopyPushout.inl _ _ x))))))) = φ (hpZ _)
      rw [HomotopyPushout.homotopyEquivLeft_inl, HomotopyPushout.symmHomeomorph_inl,
        HomotopyPushout.homotopyEquivLeft_inr, HomotopyPushout.symmHomeomorph_inr,
        homotopyPushoutCast_inl, HomotopyPushout.homotopyEquivMid_inl,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun,
        HomotopyPushout.toPushout_inl, HomotopyPushout.toPushout_inl]
      exact (DFunLike.congr_fun hj_comm x).symm
    | right y =>
      change hpZ' (HomotopyPushout.homotopyEquivMid i'.hom g'.hom eu (homotopyPushoutCast
        hi_comm hg_comm (HomotopyPushout.symmHomeomorph _ _ (HomotopyPushout.homotopyEquivLeft _ _
          ew (HomotopyPushout.symmHomeomorph _ _ (eL (HomotopyPushout.inr _ _ y))))))) = φ (hpZ _)
      rw [HomotopyPushout.homotopyEquivLeft_inr, HomotopyPushout.symmHomeomorph_inr,
        HomotopyPushout.homotopyEquivLeft_inl, HomotopyPushout.symmHomeomorph_inl,
        homotopyPushoutCast_inr, HomotopyPushout.homotopyEquivMid_inr,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun,
        HomotopyPushout.toPushout_inr, HomotopyPushout.toPushout_inr]
      exact (DFunLike.congr_fun hk_comm y).symm
    | cyl q =>
      change hpZ' (HomotopyPushout.homotopyEquivMid i'.hom g'.hom eu
        (homotopyPushoutCast hi_comm hg_comm (HomotopyPushout.symmHomeomorph _ _
          (HomotopyPushout.homotopyEquivLeft _ _ ew
            (HomotopyPushout.symmHomeomorph _ _ (eL (HomotopyPushout.mkCyl _ _ q))))))) = φ (hpZ _)
      rw [HomotopyPushout.homotopyEquivLeft_mkCyl, HomotopyPushout.symmHomeomorph_mkCyl,
        HomotopyPushout.homotopyEquivLeft_mkCyl, HomotopyPushout.symmHomeomorph_mkCyl,
        homotopyPushoutCast_mkCyl, HomotopyPushout.homotopyEquivMid_mkCyl,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun,
        HomotopyPushout.homotopyEquivPushoutOfLeft_toFun,
        HomotopyPushout.toPushout_mkCyl, HomotopyPushout.toPushout_mkCyl]
      have h2 : ev (i q.2) = i' (eu q.2) := DFunLike.congr_fun hi_comm q.2
      have h3 : φ (j (i q.2)) = j' (ev (i q.2)) := DFunLike.congr_fun hj_comm (i q.2)
      rw [h3, h2]
  let eTotal : Z ≃ₕ Z' := (hpZ.symm.trans eHP).trans hpZ'
  have hhom : eTotal.toFun.Homotopic φ.hom := by
    have hEq : eTotal.toFun = (φ.hom.comp hpZ.toFun).comp hpZ.invFun := by
      change (hpZ'.toFun.comp eHP.toFun).comp hpZ.invFun = _; rw [hsq]
    rw [hEq, ContinuousMap.comp_assoc]
    simpa only [ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl φ.hom).comp hpZ.right_inv
  homotopyEquivOfHomotopic eTotal hhom

private theorem nerveMap_toTop_comp_eq {A B C D : Type u}
    [PartialOrder A] [PartialOrder B] [PartialOrder C] [PartialOrder D]
    {a : A →o B} {b : B →o D} {c : A →o C} {d : C →o D} (h : ∀ x : A, b (a x) = d (c x)) :
    (SSet.toTop.map (nerveMap b.monotone.functor)).hom.comp
        (SSet.toTop.map (nerveMap a.monotone.functor)).hom =
      (SSet.toTop.map (nerveMap d.monotone.functor)).hom.comp
        (SSet.toTop.map (nerveMap c.monotone.functor)).hom := by
  have hsset : nerveMap a.monotone.functor ≫ nerveMap b.monotone.functor =
      nerveMap c.monotone.functor ≫ nerveMap d.monotone.functor := by
    ext ⟨⟨_⟩⟩ s : 4; exact nerve_simplex_ext fun i ↦ h (s.obj i)
  simpa [Functor.map_comp] using congrArg (fun η ↦ (SSet.toTop.map η).hom) hsset

private theorem card_subtype_lt_of_not_mem {Q : Type u} [Finite Q]
    (S : Set Q) {m : Q} (hm : m ∉ S) : Nat.card S < Nat.card Q := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsub : Finset.univ.filter (fun q : Q ↦ q ∈ S) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    exact ⟨Finset.filter_subset _ _,
      fun hEq ↦ hm (Finset.mem_filter.mp (hEq ▸ Finset.mem_univ m)).2⟩
  simpa [Fintype.card_subtype] using Finset.card_lt_card hsub

private theorem nerve_chain_cover_of_maximal {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (f : P →o Q) {m : Q} (hm : ∀ q : Q, m ≤ q → q = m) (k : ℕ)
    (c : (CategoryTheory.nerve P) _⦋k⦌) :
    (∀ i, f (c.obj i) ≠ m) ∨ (∀ i, f (c.obj i) ≤ m) := by
  by_cases hlast : f (c.obj (Fin.last k)) = m
  · exact Or.inr fun i ↦
      (f.monotone (leOfHom (c.map (homOfLE (Fin.le_last i))))).trans_eq hlast
  · exact Or.inl fun i hi ↦
      hlast (hm _ (hi ▸ f.monotone (leOfHom (c.map (homOfLE (Fin.le_last i))))))

/-- Inductive core of Quillen's Poset Fiber Theorem A on `|nerve P| ≃ₕ |nerve Q|` by strong
induction on `Nat.card Q`. -/
private theorem exists_nerveHomotopyEquiv_of_lowerFiber_contractible :
    ∀ (n : ℕ) {P Q : Type u} [PartialOrder P] [PartialOrder Q] [Finite Q]
      (_ : Nat.card Q = n) (f : P →o Q)
      (_ : ∀ q : Q, ContractibleSpace (Realization (orderComplex (LowerFiber f q)))),
      ∃ e : SSet.toTop.obj (CategoryTheory.nerve P) ≃ₕ SSet.toTop.obj (CategoryTheory.nerve Q),
        e.toFun = (SSet.toTop.map (nerveMap f.monotone.functor)).hom := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P Q _ _ _ hcard f hf
    by_cases hne : Nonempty Q
    · have : Fintype Q := Fintype.ofFinite Q
      obtain ⟨m, hm⟩ := Finset.exists_maximal (Finset.univ_nonempty_iff.mpr hne)
      have hm_max : ∀ q : Q, m ≤ q → q = m := fun q hmq ↦
        (hm.2 (Finset.mem_univ q) hmq).antisymm hmq
      let Q₁ : Set Q := Set.ofPred fun q ↦ q ≠ m; let Q₂ : Set Q := Set.ofPred fun q ↦ q ≤ m
      let P₁ : Set P := Set.ofPred fun p ↦ f p ≠ m; let P₂ : Set P := Set.ofPred fun p ↦ f p ≤ m
      let f₁₂ : (P₁ ∩ P₂ : Set P) →o (Q₁ ∩ Q₂ : Set Q) :=
        ⟨fun p ↦ ⟨f p.1, p.2⟩, fun _ _ h ↦ f.monotone h⟩
      let f₁ : P₁ →o Q₁ := ⟨fun p ↦ ⟨f p.1, p.2⟩, fun _ _ h ↦ f.monotone h⟩
      let f₂ : P₂ →o Q₂ := ⟨fun p ↦ ⟨f p.1, p.2⟩, fun _ _ h ↦ f.monotone h⟩
      have hf₁ : ∀ q : Q₁,
          ContractibleSpace (Realization (orderComplex (LowerFiber f₁ q))) := fun q ↦ by
        have := hf q.1
        exact (orderComplexIsoHomeomorph (⟨⟨fun p ↦ ⟨p.1.1, p.2⟩,
          fun p ↦ ⟨⟨p.1, fun hm' ↦ q.2 (hm_max q.1 (hm' ▸ p.2))⟩, p.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩ : LowerFiber f₁ q ≃o LowerFiber f q.1)
          ).toHomotopyEquiv.contractibleSpace
      have hf₁₂ : ∀ q : (Q₁ ∩ Q₂ : Set Q),
          ContractibleSpace (Realization (orderComplex (LowerFiber f₁₂ q))) := fun q ↦ by
        have := hf q.1
        exact (orderComplexIsoHomeomorph (⟨⟨fun p ↦ ⟨p.1.1, p.2⟩,
          fun p ↦ ⟨⟨p.1, ⟨fun hm' ↦ q.2.1 (hm_max q.1 (hm' ▸ p.2)), p.2.trans q.2.2⟩⟩, p.2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩ : LowerFiber f₁₂ q ≃o LowerFiber f q.1)
          ).toHomotopyEquiv.contractibleSpace
      obtain ⟨eu, heu⟩ := ih (Nat.card (Q₁ ∩ Q₂ : Set Q))
        (hcard ▸ card_subtype_lt_of_not_mem (Q₁ ∩ Q₂) fun h ↦ h.1 rfl) rfl f₁₂ hf₁₂
      obtain ⟨ev, hev⟩ := ih (Nat.card Q₁)
        (hcard ▸ card_subtype_lt_of_not_mem Q₁ fun h ↦ h rfl) rfl f₁ hf₁
      have hP₂ : ContractibleSpace (SSet.toTop.obj (CategoryTheory.nerve P₂)) := by
        have := hf m
        have : ContractibleSpace (Realization (orderComplex P₂)) := (orderComplexIsoHomeomorph
          (⟨⟨fun p ↦ ⟨p.1, p.2⟩, fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩ :
            P₂ ≃o LowerFiber f m)).toHomotopyEquiv.contractibleSpace
        exact (CategoryTheory.nerve.toTopOrderComplexHomeomorph P₂).toHomotopyEquiv
          |>.contractibleSpace
      have hQ₂ : ContractibleSpace (SSet.toTop.obj (CategoryTheory.nerve Q₂)) := by
        have := contractibleSpace_orderComplex_of_isGreatest (P := Q₂) (p₀ := ⟨m, le_rfl⟩) (·.2)
        exact (CategoryTheory.nerve.toTopOrderComplexHomeomorph Q₂).toHomotopyEquiv
          |>.contractibleSpace
      let ew : SSet.toTop.obj (CategoryTheory.nerve P₂) ≃ₕ
          SSet.toTop.obj (CategoryTheory.nerve Q₂) :=
        homotopyEquivOfContractible (SSet.toTop.map (nerveMap f₂.monotone.functor)).hom
      have hew : ew.toFun = (SSet.toTop.map (nerveMap f₂.monotone.functor)).hom := rfl
      have hPushP := (isPushout_nerve_of_chain_cover P₁ P₂
        (nerve_chain_cover_of_maximal f hm_max)).map SSet.toTop
      have hPushQ := (isPushout_nerve_of_chain_cover Q₁ Q₂
        (nerve_chain_cover_of_maximal OrderHom.id hm_max)).map SSet.toTop
      have : Mono (nerveMap (⟨fun x : (P₁ ∩ P₂ : Set P) ↦ (⟨x.1, x.2.1⟩ : P₁),
          fun _ _ h ↦ h⟩ : (P₁ ∩ P₂ : Set P) →o P₁).monotone.functor) :=
        mono_nerveMap_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg (fun x : P₁ ↦ x.1) h))
      have : Mono (nerveMap (⟨fun x : (Q₁ ∩ Q₂ : Set Q) ↦ (⟨x.1, x.2.1⟩ : Q₁),
          fun _ _ h ↦ h⟩ : (Q₁ ∩ Q₂ : Set Q) →o Q₁).monotone.functor) :=
        mono_nerveMap_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg (fun x : Q₁ ↦ x.1) h))
      refine ⟨pushoutGluingHomotopyEquiv hPushP hPushQ
        (SSet.isClosedEmbedding_toTop_map_of_mono _).isEmbedding
        (SSet.hasHomotopyExtensionProperty_range_toTop_map_of_mono _)
        (SSet.isClosedEmbedding_toTop_map_of_mono _).isEmbedding
        (SSet.hasHomotopyExtensionProperty_range_toTop_map_of_mono _)
        eu ev ew (SSet.toTop.map (nerveMap f.monotone.functor))
        (by rw [hev, heu]; exact nerveMap_toTop_comp_eq fun _ ↦ rfl)
        (by rw [hew, heu]; exact nerveMap_toTop_comp_eq fun _ ↦ rfl)
        (by rw [hev]; exact nerveMap_toTop_comp_eq fun _ ↦ rfl)
        (by rw [hew]; exact nerveMap_toTop_comp_eq fun _ ↦ rfl), rfl⟩
    · have hQempty : IsEmpty Q := not_nonempty_iff.mp hne
      have hPempty : IsEmpty P := ⟨fun p ↦ hQempty.false (f p)⟩
      have hEmptyTop (R : Type u) [PartialOrder R] [IsEmpty R] :
          IsEmpty (SSet.toTop.obj (CategoryTheory.nerve R)) := ⟨fun z ↦
        let ⟨r, _⟩ := ((orderComplex R).isRelLowerSet_faces (AbstractSimplicialComplex.support_mem
          _ (CategoryTheory.nerve.toTopOrderComplexHomeomorph R z))).1; IsEmpty.false r⟩
      have hRQ := hEmptyTop Q; have hRP := hEmptyTop P
      refine ⟨{ toFun := (SSet.toTop.map (nerveMap f.monotone.functor)).hom
                invFun := ⟨fun z ↦ hRQ.elim z, continuous_of_discreteTopology⟩
                left_inv := ⟨⟨⟨fun tx ↦ hRP.elim tx.2, continuous_of_discreteTopology⟩,
                  fun x ↦ hRP.elim x, fun x ↦ hRP.elim x⟩⟩
                right_inv := ⟨⟨⟨fun tx ↦ hRQ.elim tx.2, continuous_of_discreteTopology⟩,
                  fun x ↦ hRQ.elim x, fun x ↦ hRQ.elim x⟩⟩ }, rfl⟩

/-- **Quillen's Poset Fiber Theorem A** (lower-fiber form):
if `Q` is finite and every lower fiber `f⁻¹(Q_{≤ q})` of a monotone map `f : P →o Q` has a
contractible order complex, then `(orderComplexMap f).realizationMap` is an explicit homotopy
equivalence `|Δ(P)| ≃ₕ |Δ(Q)|`. -/
def quillenPosetFiberHomotopyEquiv {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [Finite Q] [DecidableEq Q] (f : P →o Q)
    (hf : ∀ q : Q, ContractibleSpace (Realization (orderComplex (LowerFiber f q)))) :
    Realization (orderComplex P) ≃ₕ Realization (orderComplex Q) :=
  let eP := CategoryTheory.nerve.toTopOrderComplexHomeomorph P
  let eQ := CategoryTheory.nerve.toTopOrderComplexHomeomorph Q
  let hN := exists_nerveHomotopyEquiv_of_lowerFiber_contractible (Nat.card Q) rfl f hf
  let e0 := (eP.symm.toHomotopyEquiv.trans (Classical.choose hN)).trans eQ.toHomotopyEquiv
  have htoFun : e0.toFun = (orderComplexMap f).realizationMap := ContinuousMap.ext fun x ↦ by
    change eQ (Classical.choose hN (eP.symm x)) = (orderComplexMap f).realizationMap x
    rw [DFunLike.congr_fun (Classical.choose_spec hN) (eP.symm x)]
    change eQ (SSet.toTop.map (nerveMap f.monotone.functor) (eP.symm x)) = _
    rw [CategoryTheory.nerve.toTopOrderComplexHomeomorph_naturality f (eP.symm x),
      eP.apply_symm_apply]
  ⟨(orderComplexMap f).realizationMap, e0.invFun, htoFun ▸ e0.left_inv, htoFun ▸ e0.right_inv⟩

/-- The forward map of `quillenPosetFiberHomotopyEquiv f hf` is
`(orderComplexMap f).realizationMap`. -/
@[simp, grind =]
theorem quillenPosetFiberHomotopyEquiv_toFun {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [Finite Q] [DecidableEq Q] (f : P →o Q)
    (hf : ∀ q : Q, ContractibleSpace (Realization (orderComplex (LowerFiber f q)))) :
    (quillenPosetFiberHomotopyEquiv f hf).toFun = (orderComplexMap f).realizationMap := by rfl

/-- Pointwise evaluation of `quillenPosetFiberHomotopyEquiv f hf`. -/
theorem quillenPosetFiberHomotopyEquiv_apply {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [Finite Q] [DecidableEq Q] (f : P →o Q)
    (hf : ∀ q : Q, ContractibleSpace (Realization (orderComplex (LowerFiber f q))))
    (x : Realization (orderComplex P)) :
    quillenPosetFiberHomotopyEquiv f hf x = (orderComplexMap f).realizationMap x := by rfl

/-- **Quillen's Poset Fiber Theorem A** (upper-fiber form):
if `Q` is finite and every upper fiber `f⁻¹(Q_{≥ q})` of a monotone map `f : P →o Q` has a
contractible order complex, then `(orderComplexMap f).realizationMap` is an explicit homotopy
equivalence `|Δ(P)| ≃ₕ |Δ(Q)|`. -/
def quillenPosetUpperFiberHomotopyEquiv {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [Finite Q] [DecidableEq Q] (f : P →o Q)
    (hf : ∀ q : Q, ContractibleSpace (Realization (orderComplex (UpperFiber f q)))) :
    Realization (orderComplex P) ≃ₕ Realization (orderComplex Q) :=
  have hfDual : ∀ q : Qᵒᵈ,
      ContractibleSpace (Realization (orderComplex (LowerFiber f.dual q))) := fun q ↦ by
    have := hf (OrderDual.ofDual q)
    exact ((orderComplexIsoHomeomorph (lowerFiberDualIsoUpperFiber f (OrderDual.ofDual q))).trans
      (orderComplexDualHomeomorph
        (UpperFiber f (OrderDual.ofDual q)))).toHomotopyEquiv.contractibleSpace
  let eDual := quillenPosetFiberHomotopyEquiv f.dual hfDual
  let eP := orderComplexDualHomeomorph P; let eQ := orderComplexDualHomeomorph Q
  let e0 := (eP.symm.toHomotopyEquiv.trans eDual).trans eQ.toHomotopyEquiv
  have htoFun : e0.toFun = (orderComplexMap f).realizationMap := ContinuousMap.ext fun x ↦ by
    change eQ (eDual (eP.symm x)) = (orderComplexMap f).realizationMap x
    rw [quillenPosetFiberHomotopyEquiv_apply,
      orderComplexDualHomeomorph_naturality f (eP.symm x), eP.apply_symm_apply]
  ⟨(orderComplexMap f).realizationMap, e0.invFun, htoFun ▸ e0.left_inv, htoFun ▸ e0.right_inv⟩

/-- The forward map of `quillenPosetUpperFiberHomotopyEquiv f hf` is
`(orderComplexMap f).realizationMap`. -/
@[simp, grind =]
theorem quillenPosetUpperFiberHomotopyEquiv_toFun {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [Finite Q] [DecidableEq Q] (f : P →o Q)
    (hf : ∀ q : Q, ContractibleSpace (Realization (orderComplex (UpperFiber f q)))) :
    (quillenPosetUpperFiberHomotopyEquiv f hf).toFun = (orderComplexMap f).realizationMap := by rfl

/-- Pointwise evaluation of `quillenPosetUpperFiberHomotopyEquiv f hf`. -/
theorem quillenPosetUpperFiberHomotopyEquiv_apply {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [Finite Q] [DecidableEq Q] (f : P →o Q)
    (hf : ∀ q : Q, ContractibleSpace (Realization (orderComplex (UpperFiber f q))))
    (x : Realization (orderComplex P)) :
    quillenPosetUpperFiberHomotopyEquiv f hf x = (orderComplexMap f).realizationMap x := by rfl

/-- If `Q` is finite and every lower fiber of `f : P →o Q` has a contractible order complex, then
`|Δ(P)|` is contractible if and only if `|Δ(Q)|` is contractible. -/
theorem contractibleSpace_iff_of_lowerFiber_contractible
    {P Q : Type u} [PartialOrder P] [PartialOrder Q] [Finite Q] (f : P →o Q)
    (hf : ∀ q : Q, ContractibleSpace (Realization (orderComplex (LowerFiber f q)))) :
    ContractibleSpace (Realization (orderComplex P)) ↔
      ContractibleSpace (Realization (orderComplex Q)) := by
  classical
  exact ⟨fun _ ↦ (quillenPosetFiberHomotopyEquiv f hf).symm.contractibleSpace,
    fun _ ↦ (quillenPosetFiberHomotopyEquiv f hf).contractibleSpace⟩

/-- If `Q` is finite, `|Δ(Q)|` is contractible, and every lower fiber of `f : P →o Q` has a
contractible order complex, then `|Δ(P)|` is contractible. -/
theorem contractibleSpace_of_lowerFiber_contractible
    {P Q : Type u} [PartialOrder P] [PartialOrder Q] [Finite Q] (f : P →o Q)
    (hf : ∀ q : Q, ContractibleSpace (Realization (orderComplex (LowerFiber f q))))
    [ContractibleSpace (Realization (orderComplex Q))] :
    ContractibleSpace (Realization (orderComplex P)) :=
  (contractibleSpace_iff_of_lowerFiber_contractible f hf).mpr inferInstance

/-- If `Q` is finite and every upper fiber of `f : P →o Q` has a contractible order complex, then
`|Δ(P)|` is contractible if and only if `|Δ(Q)|` is contractible. -/
theorem contractibleSpace_iff_of_upperFiber_contractible
    {P Q : Type u} [PartialOrder P] [PartialOrder Q] [Finite Q] (f : P →o Q)
    (hf : ∀ q : Q, ContractibleSpace (Realization (orderComplex (UpperFiber f q)))) :
    ContractibleSpace (Realization (orderComplex P)) ↔
      ContractibleSpace (Realization (orderComplex Q)) := by
  classical
  exact ⟨fun _ ↦ (quillenPosetUpperFiberHomotopyEquiv f hf).symm.contractibleSpace,
    fun _ ↦ (quillenPosetUpperFiberHomotopyEquiv f hf).contractibleSpace⟩

/-- If `Q` is finite, `|Δ(Q)|` is contractible, and every upper fiber of `f : P →o Q` has a
contractible order complex, then `|Δ(P)|` is contractible. -/
theorem contractibleSpace_of_upperFiber_contractible
    {P Q : Type u} [PartialOrder P] [PartialOrder Q] [Finite Q] (f : P →o Q)
    (hf : ∀ q : Q, ContractibleSpace (Realization (orderComplex (UpperFiber f q))))
    [ContractibleSpace (Realization (orderComplex Q))] :
    ContractibleSpace (Realization (orderComplex P)) :=
  (contractibleSpace_iff_of_upperFiber_contractible f hf).mpr inferInstance

end QuillenPosetFiberTheorem

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- First projection `Fin 2 × Fin 2 →o Fin 2`, used as a positive non-vacuity witness for
Quillen's poset fiber theorem. -/
def fstFinTwoOrderHom : Fin 2 × Fin 2 →o Fin 2 := ⟨Prod.fst, fun _ _ h ↦ h.1⟩

@[simp, grind =]
theorem fstFinTwoOrderHom_apply (x : Fin 2 × Fin 2) : fstFinTwoOrderHom x = x.1 := by
  dsimp only [fstFinTwoOrderHom]; rfl

/-- Every lower fiber of `Prod.fst : Fin 2 × Fin 2 →o Fin 2` has a greatest element `(q, 1)` and
is therefore contractible. -/
theorem contractibleSpace_lowerFiber_fstFinTwo (q : Fin 2) :
    ContractibleSpace (Realization (orderComplex (LowerFiber fstFinTwoOrderHom q))) :=
  contractibleSpace_orderComplex_of_isGreatest (p₀ := ⟨(q, 1), le_rfl⟩) fun p ↦
    ⟨p.2, Fin.le_last p.1.2⟩

/-- Positive non-vacuity witness: `Prod.fst : Fin 2 × Fin 2 →o Fin 2` satisfies the hypotheses of
`quillenPosetFiberHomotopyEquiv` and yields an explicit homotopy equivalence
`|Δ(Fin 2 × Fin 2)| ≃ₕ |Δ(Fin 2)|`. -/
def finTwoProdHomotopyEquivFinTwo :
    Realization (orderComplex (Fin 2 × Fin 2)) ≃ₕ Realization (orderComplex (Fin 2)) :=
  quillenPosetFiberHomotopyEquiv fstFinTwoOrderHom contractibleSpace_lowerFiber_fstFinTwo

/-- The forward continuous map of `finTwoProdHomotopyEquivFinTwo`. -/
@[simp, grind =]
theorem finTwoProdHomotopyEquivFinTwo_toFun :
    finTwoProdHomotopyEquivFinTwo.toFun = (orderComplexMap fstFinTwoOrderHom).realizationMap :=
  quillenPosetFiberHomotopyEquiv_toFun _ _

/-- Pointwise evaluation of `finTwoProdHomotopyEquivFinTwo`. -/
theorem finTwoProdHomotopyEquivFinTwo_apply (x : Realization (orderComplex (Fin 2 × Fin 2))) :
    finTwoProdHomotopyEquivFinTwo x = (orderComplexMap fstFinTwoOrderHom).realizationMap x :=
  quillenPosetFiberHomotopyEquiv_apply _ _ x

/-- The discrete two-element poset (elements `0` and `1` with `x ≤ y ↔ x = y`), used as a
negative sharpness witness for the fiber-contractibility hypothesis. -/
structure DiscretePosetTwo where
  /-- The underlying index in `Fin 2`. -/
  val : Fin 2
  deriving DecidableEq

instance instPartialOrderDiscretePosetTwo : PartialOrder DiscretePosetTwo where
  le x y := x = y; le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂; le_antisymm _ _ h _ := h

@[simp, grind =]
theorem discretePosetTwo_le_iff (x y : DiscretePosetTwo) : x ≤ y ↔ x = y := Iff.rfl

/-- Constant monotone map from `DiscretePosetTwo` to the one-element poset `Fin 1`. -/
def discretePosetTwoConstFinOne : DiscretePosetTwo →o Fin 1 :=
  OrderHom.const DiscretePosetTwo 0

/-- Evaluation of `discretePosetTwoConstFinOne`. -/
@[simp, grind =]
theorem discretePosetTwoConstFinOne_apply (x : DiscretePosetTwo) :
    discretePosetTwoConstFinOne x = 0 := by
  dsimp only [discretePosetTwoConstFinOne]; rfl

private def discretePosetTwoToBotMap :
    PreAbstractSimplicialComplex.SimplicialMap
      (orderComplex DiscretePosetTwo).toPreAbstractSimplicialComplex
      (⊥ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex where
  toFun := DiscretePosetTwo.val
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff'] at hσ
    rcases hσ.1 with ⟨p, hp⟩
    have hσeq : σ = {p} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hp, fun q hq ↦ by rcases hσ.2 q hq p hp with h | h <;> exact h ▸ rfl⟩
    subst hσeq; rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_bot]
    exact ⟨p.val, by simp⟩

private def botToDiscretePosetTwoMap :
    PreAbstractSimplicialComplex.SimplicialMap
      (⊥ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex
      (orderComplex DiscretePosetTwo).toPreAbstractSimplicialComplex where
  toFun := DiscretePosetTwo.mk
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_bot] at hσ
    rcases hσ with ⟨v, rfl⟩
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff']; simp

private def discretePosetTwoOrderComplexHomeomorphBot :
    Realization (orderComplex DiscretePosetTwo) ≃ₜ
      Realization (⊥ : AbstractSimplicialComplex (Fin 2)) :=
  PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
    discretePosetTwoToBotMap botToDiscretePosetTwoMap
    (simplicialMap_comp_eq_id _ _ fun _ ↦ rfl) (simplicialMap_comp_eq_id _ _ fun _ ↦ rfl)

/-- The order complex of the discrete two-element poset is not contractible (it is homeomorphic
to the two-point discrete space `|⊥|`). -/
theorem not_contractibleSpace_orderComplex_discretePosetTwo :
    ¬ ContractibleSpace (Realization (orderComplex DiscretePosetTwo)) := by
  intro _
  have : ContractibleSpace (Realization (⊥ : AbstractSimplicialComplex (Fin 2))) :=
    discretePosetTwoOrderComplexHomeomorphBot.symm.toHomotopyEquiv.contractibleSpace
  have h01 : vertex (⊥ : AbstractSimplicialComplex (Fin 2)) 0 =
      vertex (⊥ : AbstractSimplicialComplex (Fin 2)) 1 :=
    Continuous.isConst_of_preconnectedSpace (continuous_id :
      Continuous (id : Realization (⊥ : AbstractSimplicialComplex (Fin 2)) → _)) _ _
  exact absurd (vertex_injective _ h01) (by decide)

/-- The lower fiber of `DiscretePosetTwo →o Fin 1` over `0` is order-isomorphic to
`DiscretePosetTwo` and therefore fails to be contractible. -/
theorem not_contractibleSpace_lowerFiber_discretePosetTwo :
    ¬ ContractibleSpace
      (Realization (orderComplex (LowerFiber discretePosetTwoConstFinOne 0))) := by
  intro _
  exact not_contractibleSpace_orderComplex_discretePosetTwo
    (orderComplexIsoHomeomorph (⟨⟨Subtype.val, fun x ↦ ⟨x, le_rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Iff.rfl⟩ : LowerFiber discretePosetTwoConstFinOne 0 ≃o
        DiscretePosetTwo)).symm.toHomotopyEquiv.contractibleSpace

/-- Negative sharpness witness: without contractibility of the fibers, `DiscretePosetTwo →o Fin 1`
does not induce a homotopy equivalence `|Δ(DiscretePosetTwo)| ≃ₕ |Δ(Fin 1)|`. -/
theorem not_homotopyEquiv_discretePosetTwo_finOne :
    ¬ Nonempty
      (Realization (orderComplex DiscretePosetTwo) ≃ₕ Realization (orderComplex (Fin 1))) := by
  rintro ⟨e⟩
  have : ContractibleSpace (Realization (orderComplex (Fin 1))) :=
    contractibleSpace_orderComplex_of_orderTop (Fin 1)
  exact not_contractibleSpace_orderComplex_discretePosetTwo e.contractibleSpace

end Witnesses

end PaperLib.AlgebraicTopology.PosetFiberHomotopy

end
