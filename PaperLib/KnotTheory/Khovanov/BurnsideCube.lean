module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.Basic.Finite.Prod
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.Data.Finsupp.Basic
public import TauCeti.Algebra.Homology.Cube.Basic
public import TauCeti.CategoryTheory.Functor.OfCubeEdges

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The Burnside `2`-Category, Burnside Cube Functors, and Canonical Span Composition

This module develops the Burnside `(2, 1)`-category of finite sets and finite correspondence
spans, Boolean cube Burnside functors with `3`-cube hexagon coherence, contravariant free-module
cochain linearization, and canonical bubble-sorted span composition isomorphisms along strict
inclusions in the Boolean cube, working under standard Lean axioms.

## Main definitions

- `PaperLib.KhovanovHomotopy.BurnsideTwoCat`: objects of the Burnside `(2, 1)`-category.
- `PaperLib.KhovanovHomotopy.BurnsideSpan`, `PaperLib.KhovanovHomotopy.BurnsideSpanHom`: finite
  correspondence spans (`1`-morphisms) and leg-commuting apex maps (`2`-morphisms).
- `PaperLib.KhovanovHomotopy.burnsideSpanIsoOfEquiv`,
  `PaperLib.KhovanovHomotopy.burnsideSpanEquivOfIso`: equivalence between span `2`-isomorphisms
  and leg-preserving apex bijections.
- `PaperLib.KhovanovHomotopy.BurnsideSpan.cochainMap`: contravariant `ℤ`-linear cochain transpose
  of a finite correspondence span.
- `PaperLib.KhovanovHomotopy.CubePoset`, `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor`:
  opposite Boolean cube poset and unitary Burnside cube functors.
- `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.IsThreeCubeCoherent`: `3`-dimensional cube
  hexagon coherence predicate.
- `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.cochainCube`,
  `PaperLib.KhovanovHomotopy.cellularCochains`: linearized cochain cube and shifted signed cellular
  cochain complex.
- `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.spanOfStrict`,
  `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.consSpanIso`,
  `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.compSpanIso`: canonical composite spans along
  strict inclusions and bubble-sort `2`-isomorphisms.

## Main results

- `PaperLib.KhovanovHomotopy.BurnsideSpan.cochainMap_eq_of_iso`,
  `PaperLib.KhovanovHomotopy.BurnsideSpan.cochainMap_id`,
  `PaperLib.KhovanovHomotopy.BurnsideSpan.cochainMap_comp`: `2`-isomorphism invariance and
  contravariant functoriality of span cochain linearization.
- `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.isThreeCubeCoherent_of_lt_three`: automatic
  `3`-cube hexagon coherence for `n < 3`.
- `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.spanOfStrict_covBy`,
  `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.spanOfStrict_eq_cons_of_min'`,
  `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.consSpanIso_of_eq_min'`,
  `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.consSpanIso_of_card_two`,
  `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.consSpanIso_of_card_ge_three`,
  `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.compSpanIso_of_card_one`,
  `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.compSpanIso_of_card_ge_two`: agreement of
  canonical composite spans with covering edges and recursive unfolding equations.

## References

* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category and products*,
  Geom. Topol. 24 (2020), doi:10.2140/gt.2020.24.623.
* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. 27 (2014),
  983–1042.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Finset HomologicalComplex

namespace PaperLib.KhovanovHomotopy

/-! ### 1. The Burnside `2`-Category `BurnsideTwoCat` and Cochain Linearization -/

/-- Object of the Burnside `2`-category: a small finite set. -/
structure BurnsideTwoCat : Type 1 where
  /-- Underlying finite carrier type. -/
  carrier : Type
  /-- Finiteness of `carrier`. -/
  [finite : Finite carrier]

attribute [instance] BurnsideTwoCat.finite

/-- A `1`-morphism in `BurnsideTwoCat`: a finite correspondence span `X ← apex → Y`. -/
structure BurnsideSpan (X Y : BurnsideTwoCat) : Type 1 where
  /-- Finite apex type of the correspondence. -/
  apex : Type
  /-- Finiteness of `apex`. -/
  [finite : Finite apex]
  /-- Left (source) leg `apex → X.carrier`. -/
  src : apex → X.carrier
  /-- Right (target) leg `apex → Y.carrier`. -/
  tgt : apex → Y.carrier

attribute [instance] BurnsideSpan.finite

/-- A `2`-morphism between finite spans `P, Q : BurnsideSpan X Y` commuting with source and target
projections; isomorphisms in `BurnsideSpan X Y` are exact span bijections. -/
@[ext]
structure BurnsideSpanHom {X Y : BurnsideTwoCat} (P Q : BurnsideSpan X Y) : Type where
  /-- Underlying map on span apices. -/
  map : P.apex → Q.apex
  /-- Compatibility with source projections. -/
  comm_src : ∀ a : P.apex, Q.src (map a) = P.src a
  /-- Compatibility with target projections. -/
  comm_tgt : ∀ a : P.apex, Q.tgt (map a) = P.tgt a

@[instance_reducible]
instance instCategoryStructBurnsideTwoCat : CategoryStruct.{1} BurnsideTwoCat where
  Hom := BurnsideSpan
  id X := { apex := X.carrier, src := id, tgt := id }
  comp P Q :=
    { apex := { pq : P.apex × Q.apex // P.tgt pq.1 = Q.src pq.2 }
      src := fun pq ↦ P.src pq.1.1
      tgt := fun pq ↦ Q.tgt pq.1.2 }

@[instance_reducible]
instance instCategoryBurnsideSpan (X Y : BurnsideTwoCat) : Category.{0} (X ⟶ Y) where
  Hom := BurnsideSpanHom
  id _ := ⟨id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  comp f g :=
    { map := g.map ∘ f.map
      comm_src := fun a ↦ (g.comm_src (f.map a)).trans (f.comm_src a)
      comm_tgt := fun a ↦ (g.comm_tgt (f.map a)).trans (f.comm_tgt a) }

/-- Pointwise extensionality for `2`-morphisms in `BurnsideTwoCat`. -/
@[ext]
lemma burnsideSpan_hom_ext {X Y : BurnsideTwoCat} {P Q : X ⟶ Y} {f g : P ⟶ Q}
    (h : ∀ a, f.map a = g.map a) : f = g :=
  BurnsideSpanHom.ext (funext h)

/-- Construct an isomorphism `P ≅ Q` in `X ⟶ Y` from a leg-preserving equivalence
`P.apex ≃ Q.apex`. -/
@[expose]
def burnsideSpanIsoOfEquiv {X Y : BurnsideTwoCat} {P Q : X ⟶ Y} (e : P.apex ≃ Q.apex)
    (hs : ∀ a, Q.src (e a) = P.src a) (ht : ∀ a, Q.tgt (e a) = P.tgt a) : P ≅ Q where
  hom := ⟨e, hs, ht⟩
  inv :=
    { map := e.symm
      comm_src := fun b ↦ by simpa using (hs (e.symm b)).symm
      comm_tgt := fun b ↦ by simpa using (ht (e.symm b)).symm }
  hom_inv_id := burnsideSpan_hom_ext fun a ↦ e.symm_apply_apply a
  inv_hom_id := burnsideSpan_hom_ext fun b ↦ e.apply_symm_apply b

/-- Extract the underlying apex equivalence `P.apex ≃ Q.apex` from a span `2`-isomorphism
`P ≅ Q`. -/
@[expose]
def burnsideSpanEquivOfIso {X Y : BurnsideTwoCat} {P Q : X ⟶ Y} (α : P ≅ Q) :
    P.apex ≃ Q.apex where
  toFun := α.hom.map
  invFun := α.inv.map
  left_inv a := congrFun (congrArg BurnsideSpanHom.map α.hom_inv_id) a
  right_inv b := congrFun (congrArg BurnsideSpanHom.map α.inv_hom_id) b

@[instance_reducible]
instance instBicategoryBurnsideTwoCat : Bicategory.{0, 1} BurnsideTwoCat where
  homCategory := instCategoryBurnsideSpan
  whiskerLeft _ _ _ β :=
    { map := fun pq ↦ ⟨(pq.1.1, β.map pq.1.2), pq.2.trans (β.comm_src pq.1.2).symm⟩
      comm_src := fun _ ↦ rfl
      comm_tgt := fun pq ↦ β.comm_tgt pq.1.2 }
  whiskerRight α _ :=
    { map := fun pq ↦ ⟨(α.map pq.1.1, pq.1.2), (α.comm_tgt pq.1.1).trans pq.2⟩
      comm_src := fun pq ↦ α.comm_src pq.1.1
      comm_tgt := fun _ ↦ rfl }
  associator _ _ _ :=
    burnsideSpanIsoOfEquiv
      { toFun := fun x ↦ ⟨(x.1.1.1.1, ⟨(x.1.1.1.2, x.1.2), x.2⟩), x.1.1.2⟩
        invFun := fun y ↦ ⟨(⟨(y.1.1, y.1.2.1.1), y.2⟩, y.1.2.1.2), y.1.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  leftUnitor P :=
    burnsideSpanIsoOfEquiv
      { toFun := fun x ↦ x.1.2
        invFun := fun a ↦ ⟨(P.src a, a), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext h.symm rfl)
        right_inv := fun _ ↦ rfl }
      (fun x ↦ x.2.symm) (fun _ ↦ rfl)
  rightUnitor P :=
    burnsideSpanIsoOfEquiv
      { toFun := fun x ↦ x.1.1
        invFun := fun a ↦ ⟨(a, P.tgt a), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h)
        right_inv := fun _ ↦ rfl }
      (fun _ ↦ rfl) (fun x ↦ x.2)
  whiskerLeft_id := by intros; ext; rfl
  whiskerLeft_comp := by intros; ext; rfl
  id_whiskerLeft {_ _ _ _} η := burnsideSpan_hom_ext fun pq ↦
    Subtype.ext (Prod.ext (pq.2.trans (η.comm_src pq.1.2).symm) rfl)
  comp_whiskerLeft := by intros; ext; rfl
  id_whiskerRight := by intros; ext; rfl
  comp_whiskerRight := by intros; ext; rfl
  whiskerRight_id {_ _ _ _} η := burnsideSpan_hom_ext fun pq ↦
    Subtype.ext (Prod.ext rfl (pq.2.symm.trans (η.comm_tgt pq.1.1).symm))
  whiskerRight_comp := by intros; ext; rfl
  whisker_assoc := by intros; ext; rfl
  whisker_exchange := by intros; ext; rfl
  pentagon := by intros; ext; rfl
  triangle := by intros; ext; rfl

/-- Contravariant cochain linearization `(Y →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ)` of a span `P : X ⟶ Y`, sending
`[y]` to `∑_{a : tgt a = y} [src a]`. -/
def BurnsideSpan.cochainMap {X Y : BurnsideTwoCat} (P : X ⟶ Y) :
    (Y.carrier →₀ ℤ) →ₗ[ℤ] (X.carrier →₀ ℤ) := by
  classical
  let _ : Fintype P.apex := Fintype.ofFinite P.apex
  exact Finsupp.lsum ℤ fun y ↦
    LinearMap.smulRight (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
      (∑ a : P.apex, if P.tgt a = y then Finsupp.single (P.src a) (1 : ℤ) else 0)

lemma BurnsideSpan.cochainMap_single_one {X Y : BurnsideTwoCat} (P : X ⟶ Y) (y : Y.carrier)
    [Fintype P.apex] [DecidableEq Y.carrier] :
    P.cochainMap (Finsupp.single y 1) =
      ∑ a : P.apex, if P.tgt a = y then Finsupp.single (P.src a) (1 : ℤ) else 0 := by
  classical
  unfold BurnsideSpan.cochainMap
  simp only [Finsupp.lsum_single, LinearMap.coe_smulRight, LinearMap.id_apply, one_smul]
  rw [Subsingleton.elim (Fintype.ofFinite P.apex) ‹Fintype P.apex›]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : P.tgt a = y <;> simp [h]

/-- `2`-isomorphic spans in `BurnsideTwoCat` induce the exact same `ℤ`-linear cochain map. -/
theorem BurnsideSpan.cochainMap_eq_of_iso {X Y : BurnsideTwoCat} {P Q : X ⟶ Y} (α : P ≅ Q) :
    P.cochainMap = Q.cochainMap := by
  classical
  let _ : Fintype P.apex := Fintype.ofFinite P.apex
  let _ : Fintype Q.apex := Fintype.ofFinite Q.apex
  refine Finsupp.lhom_ext' fun y ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, cochainMap_single_one]
  refine Fintype.sum_equiv (burnsideSpanEquivOfIso α) _ _ fun a ↦ ?_
  have hs := α.hom.comm_src a
  have ht := α.hom.comm_tgt a
  change (if P.tgt a = y then Finsupp.single (P.src a) 1 else 0) =
    if Q.tgt (α.hom.map a) = y then Finsupp.single (Q.src (α.hom.map a)) 1 else 0
  rw [hs, ht]

/-- Identity spans linearize to the identity `ℤ`-linear map. -/
@[simp]
theorem BurnsideSpan.cochainMap_id (X : BurnsideTwoCat) :
    (𝟙 X : X ⟶ X).cochainMap = LinearMap.id := by
  classical
  let _ : Fintype X.carrier := Fintype.ofFinite X.carrier
  let _ : Fintype (𝟙 X : X ⟶ X).apex := ‹Fintype X.carrier›
  refine Finsupp.lhom_ext' fun y ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, cochainMap_single_one, LinearMap.id_apply]
  change (∑ a : X.carrier, if a = y then Finsupp.single a 1 else 0) = Finsupp.single y 1
  simp

/-- Fiber-product composition of spans linearizes contravariantly:
`(P ≫ Q).cochainMap = P.cochainMap.comp Q.cochainMap`. -/
theorem BurnsideSpan.cochainMap_comp {X Y Z : BurnsideTwoCat} (P : X ⟶ Y) (Q : Y ⟶ Z) :
    (P ≫ Q).cochainMap = P.cochainMap.comp Q.cochainMap := by
  classical
  let _ : Fintype P.apex := Fintype.ofFinite P.apex
  let _ : Fintype Q.apex := Fintype.ofFinite Q.apex
  let _ : Fintype (P ≫ Q).apex := Fintype.ofFinite (P ≫ Q).apex
  refine Finsupp.lhom_ext' fun z ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, cochainMap_single_one, map_sum]
  have hstep (b : Q.apex) :
      P.cochainMap (if Q.tgt b = z then Finsupp.single (Q.src b) 1 else 0) =
        ∑ a : P.apex,
          if P.tgt a = Q.src b ∧ Q.tgt b = z then Finsupp.single (P.src a) (1 : ℤ) else 0 := by
    split_ifs with hbz
    · rw [cochainMap_single_one]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [hbz]
    · rw [map_zero]
      exact (Finset.sum_eq_zero fun a _ ↦ by simp [hbz]).symm
  simp_rw [hstep]
  rw [Finset.sum_comm]
  have hsub :
      (∑ pq : (P ≫ Q).apex,
        if (P ≫ Q).tgt pq = z then Finsupp.single ((P ≫ Q).src pq) (1 : ℤ) else 0) =
      ∑ pq : P.apex × Q.apex,
        if P.tgt pq.1 = Q.src pq.2 then
          if Q.tgt pq.2 = z then Finsupp.single (P.src pq.1) (1 : ℤ) else 0
        else 0 := by
    trans ∑ pq ∈ Finset.univ.filter (fun pq : P.apex × Q.apex ↦ P.tgt pq.1 = Q.src pq.2),
        if Q.tgt pq.2 = z then Finsupp.single (P.src pq.1) (1 : ℤ) else 0
    · exact Finset.sum_bij (fun (pq : (P ≫ Q).apex) _ ↦ pq.1)
        (fun pq _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, pq.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun pq hpq ↦ ⟨⟨pq, (Finset.mem_filter.1 hpq).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    · rw [Finset.sum_filter]
  rw [hsub, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    by_cases h1 : P.tgt a = Q.src b <;> simp [h1]

/-! ### 2. `CubePoset`, `BurnsideCubeFunctor`, `IsThreeCubeCoherent`, and `cellularCochains` -/

/-- Opposite Boolean cube poset `(2̲^n)ᵒᵖ = (Finset (Fin n))ᵒᵖ`, ordered from larger height `T` to
smaller height `S` (`S ⊆ T`) following Lipshitz–Sarkar (2014, §2.1). -/
abbrev CubePoset (n : ℕ) : Type := OrderDual (Finset (Fin n))

/-- Presentation of a unitary Burnside cube functor `F : CubePoset n → BurnsideTwoCat` via vertex
finite sets, covering-edge correspondence spans (`S ⋖ T`), and symmetric `2`-dimensional square
span bijections (Lawson–Lipshitz–Sarkar 2020, Prop. 4.4). -/
structure BurnsideCubeFunctor (n : ℕ) : Type 1 where
  /-- Finite set `F(u)` assigned to each cube vertex `u : CubePoset n`. -/
  obj : CubePoset n → BurnsideTwoCat
  /-- Correspondence span `F(T) ⟶ F(S)` along each covering edge `h : S ⋖ T`. -/
  edgeSpan : ∀ {S T : Finset (Fin n)}, S ⋖ T →
    (obj (OrderDual.toDual T) ⟶ obj (OrderDual.toDual S))
  /-- Square `2`-isomorphism `F_{T₁, U} ≫ F_{S, T₁} ≅ F_{T₂, U} ≫ F_{S, T₂}` on every `2`-face. -/
  faceIso : ∀ {S T₁ T₂ U : Finset (Fin n)} (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U)
    (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U),
    edgeSpan h₁' ≫ edgeSpan h₁ ≅ edgeSpan h₂' ≫ edgeSpan h₂
  /-- Reflexivity on degenerate `2`-faces. -/
  faceIso_refl : ∀ {S T U : Finset (Fin n)} (h : S ⋖ T) (h' : T ⋖ U),
    faceIso h h' h h' = Iso.refl _
  /-- Symmetry on transposed `2`-faces. -/
  faceIso_symm : ∀ {S T₁ T₂ U : Finset (Fin n)} (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U)
    (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U),
    (faceIso h₁ h₁' h₂ h₂').symm = faceIso h₂ h₂' h₁ h₁'

/-- `3`-dimensional cube hexagon coherence for `F : BurnsideCubeFunctor n`: on every embedded
`3`-subcube from `S` to `W` through `T₁, T₂, T₃` and `U₁₂, U₁₃, U₂₃`, the two length-`3` pasting
routes of `faceIso` around the six square faces agree in `BurnsideTwoCat`. -/
@[expose]
def BurnsideCubeFunctor.IsThreeCubeCoherent {n : ℕ} (F : BurnsideCubeFunctor n) : Prop :=
  ∀ {S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W : Finset (Fin n)}
    (h₁ : S ⋖ T₁) (h₂ : S ⋖ T₂) (h₃ : S ⋖ T₃)
    (h₁₂ : T₁ ⋖ U₁₂) (h₂₁ : T₂ ⋖ U₁₂)
    (h₁₃ : T₁ ⋖ U₁₃) (h₃₁ : T₃ ⋖ U₁₃)
    (h₂₃ : T₂ ⋖ U₂₃) (h₃₂ : T₃ ⋖ U₂₃)
    (h₁₂₃ : U₁₂ ⋖ W) (h₁₃₂ : U₁₃ ⋖ W) (h₂₃₁ : U₂₃ ⋖ W),
    (whiskerRightIso (F.faceIso h₁₂ h₁₂₃ h₁₃ h₁₃₂) (F.edgeSpan h₁) ≪≫
      α_ (F.edgeSpan h₁₃₂) (F.edgeSpan h₁₃) (F.edgeSpan h₁) ≪≫
      whiskerLeftIso (F.edgeSpan h₁₃₂) (F.faceIso h₁ h₁₃ h₃ h₃₁) ≪≫
      (α_ (F.edgeSpan h₁₃₂) (F.edgeSpan h₃₁) (F.edgeSpan h₃)).symm ≪≫
      whiskerRightIso (F.faceIso h₃₁ h₁₃₂ h₃₂ h₂₃₁) (F.edgeSpan h₃)) =
    (α_ (F.edgeSpan h₁₂₃) (F.edgeSpan h₁₂) (F.edgeSpan h₁) ≪≫
      whiskerLeftIso (F.edgeSpan h₁₂₃) (F.faceIso h₁ h₁₂ h₂ h₂₁) ≪≫
      (α_ (F.edgeSpan h₁₂₃) (F.edgeSpan h₂₁) (F.edgeSpan h₂)).symm ≪≫
      whiskerRightIso (F.faceIso h₂₁ h₁₂₃ h₂₃ h₂₃₁) (F.edgeSpan h₂) ≪≫
      α_ (F.edgeSpan h₂₃₁) (F.edgeSpan h₂₃) (F.edgeSpan h₂) ≪≫
      whiskerLeftIso (F.edgeSpan h₂₃₁) (F.faceIso h₂ h₂₃ h₃ h₃₂) ≪≫
      (α_ (F.edgeSpan h₂₃₁) (F.edgeSpan h₃₂) (F.edgeSpan h₃)).symm)

/-- Any Burnside cube functor on `n < 3` crossings satisfies `3`-cube hexagon coherence since
`Fin n` admits no `3`-step strict chain of subsets. -/
theorem BurnsideCubeFunctor.isThreeCubeCoherent_of_lt_three {n : ℕ} (hn : n < 3)
    (F : BurnsideCubeFunctor n) : F.IsThreeCubeCoherent := by
  intro S T₁ _ _ U₁₂ _ _ W h₁ _ _ h₁₂ _ _ _ _ _ h₁₂₃ _ _
  have c1 := Finset.card_lt_card h₁.lt
  have c2 := Finset.card_lt_card h₁₂.lt
  have c3 := Finset.card_lt_card h₁₂₃.lt
  have c4 := Finset.card_le_univ W
  rw [Fintype.card_fin] at c4
  omega

/-- Commutative cube `Finset (Fin n) ⥤ ModuleCat.{0} ℤ` obtained by applying contravariant free
cochain linearization to `F : BurnsideCubeFunctor n`. -/
@[expose] def BurnsideCubeFunctor.cochainCube {n : ℕ} (F : BurnsideCubeFunctor n) :
    Finset (Fin n) ⥤ ModuleCat.{0} ℤ :=
  Functor.ofCubeEdges
    (X := fun S ↦ ModuleCat.of ℤ ((F.obj (OrderDual.toDual S)).carrier →₀ ℤ))
    (fun _ _ h ↦ ModuleCat.ofHom (F.edgeSpan h).cochainMap)
    (fun _ _ _ _ h₁ h₁' h₂ h₂' ↦ by
      have hcomp₁ := (F.edgeSpan h₁').cochainMap_comp (F.edgeSpan h₁)
      have hcomp₂ := (F.edgeSpan h₂').cochainMap_comp (F.edgeSpan h₂)
      have hiso := BurnsideSpan.cochainMap_eq_of_iso (F.faceIso h₁ h₁' h₂ h₂')
      exact ModuleCat.hom_ext (hcomp₁.symm.trans (hiso.trans hcomp₂)))

/-- Shifted signed cellular cochain complex `C^*(F)[-shift]` in `CochainComplex (ModuleCat.{0} ℤ) ℤ`
associated to `F : BurnsideCubeFunctor n` and negative-crossing shift `shift : ℕ`. -/
@[expose] def cellularCochains {n : ℕ} (F : BurnsideCubeFunctor n) (shift : ℕ) :
    CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  ((ComplexShape.embeddingUp'Add (1 : ℤ) (shift : ℤ)).restrictionFunctor
    (ModuleCat.{0} ℤ)).obj ((CategoryTheory.cubeComplexFunctor (ModuleCat.{0} ℤ) (Fin n)).obj
      F.cochainCube)

/-! ### 3. Canonical Composite Spans and Bubble-Sort `2`-Isomorphisms -/

/-- Erasing an element `a ∈ T` yields a covering edge `T.erase a ⋖ T` in `Finset (Fin n)`. -/
lemma erase_covBy_of_mem {n : ℕ} {T : Finset (Fin n)} {a : Fin n} (ha : a ∈ T) :
    T.erase a ⋖ T := by
  have h1 : T.erase a ⊂ T := Finset.erase_ssubset ha
  refine ⟨h1, fun U hU₁ hU₂ ↦ ?_⟩
  have hcard : #(T.erase a) < #U ∧ #U < #T :=
    ⟨Finset.card_lt_card hU₁, Finset.card_lt_card hU₂⟩
  have heq : #(T.erase a) + 1 = #T := by
    rw [Finset.card_erase_add_one ha]
  omega

private lemma covBy_of_ssubset_card_sdiff_eq_one {n : ℕ} {S T : Finset (Fin n)}
    (h : S ⊂ T) (hd : #(T \ S) = 1) : S ⋖ T := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hd
  have haT : a ∈ T := by
    have : a ∈ T \ S := by rw [ha]; simp
    exact (Finset.mem_sdiff.mp this).1
  have hSeq : S = T.erase a := by
    ext x
    constructor
    · intro hx
      refine Finset.mem_erase.mpr ⟨?_, h.subset hx⟩
      intro hxa
      subst hxa
      have : x ∈ T \ S := by rw [ha]; simp
      exact (Finset.mem_sdiff.mp this).2 hx
    · intro hx
      have hxT := (Finset.mem_erase.mp hx).2
      have hxne := (Finset.mem_erase.mp hx).1
      by_contra hxS
      have : x ∈ T \ S := Finset.mem_sdiff.mpr ⟨hxT, hxS⟩
      rw [ha, Finset.mem_singleton] at this
      exact hxne this
  rw [hSeq]
  exact erase_covBy_of_mem haT

private lemma sdiff_erase_eq_erase_sdiff {n : ℕ} {S T : Finset (Fin n)} {a : Fin n}
    (_haS : a ∉ S) : (T.erase a) \ S = (T \ S).erase a := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_erase]
  tauto

private lemma ssubset_erase_of_mem_sdiff {n : ℕ} {S T : Finset (Fin n)} {a : Fin n}
    (h : S ⊂ T) (ha : a ∈ T \ S) (hcard : 2 ≤ #(T \ S)) : S ⊂ T.erase a := by
  have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
  have hsub : S ⊆ T.erase a := Finset.subset_erase.mpr ⟨h.subset, haS⟩
  have hne : ((T.erase a) \ S).Nonempty := by
    rw [sdiff_erase_eq_erase_sdiff haS, ← Finset.card_pos, Finset.card_erase_of_mem ha]
    omega
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
    rw [heq, Finset.sdiff_self] at hne
    exact Finset.not_nonempty_empty hne⟩

private lemma card_sdiff_erase_of_mem_sdiff {n : ℕ} {S T : Finset (Fin n)} {a : Fin n}
    (ha : a ∈ T \ S) : #((T.erase a) \ S) = #(T \ S) - 1 := by
  rw [sdiff_erase_eq_erase_sdiff (Finset.mem_sdiff.mp ha).2, Finset.card_erase_of_mem ha]

/-- Structural auxiliary recursion defining the canonical composite span `F(T) ⟶ F(S)` for
`S ⊂ T` by removing elements of `T \ S` in increasing order of `Fin n`. -/
def BurnsideCubeFunctor.spanOfStrictAux {n : ℕ} (F : BurnsideCubeFunctor n) :
    (d : ℕ) → ∀ {S T : Finset (Fin n)}, S ⊂ T → #(T \ S) = d →
      (F.obj (OrderDual.toDual T) ⟶ F.obj (OrderDual.toDual S))
  | 0, _, _, h, hd =>
    absurd hd (Finset.card_ne_zero.mpr (Finset.sdiff_nonempty.mpr h.not_subset))
  | 1, _, _, h, hd => F.edgeSpan (covBy_of_ssubset_card_sdiff_eq_one h hd)
  | d + 2, S, T, h, hd =>
    let hne : (T \ S).Nonempty := Finset.sdiff_nonempty.mpr h.not_subset
    let a := (T \ S).min' hne
    let ha : a ∈ T \ S := Finset.min'_mem _ hne
    F.edgeSpan (erase_covBy_of_mem (Finset.mem_sdiff.mp ha).1) ≫
      F.spanOfStrictAux (d + 1) (ssubset_erase_of_mem_sdiff h ha (by omega))
        (by rw [card_sdiff_erase_of_mem_sdiff ha, hd]; rfl)

/-- Canonical composite correspondence span `F(T) ⟶ F(S)` for any strict inclusion `S ⊂ T` in
`Finset (Fin n)`, obtained by composing `F.edgeSpan` along the minimum-element removal path. -/
def BurnsideCubeFunctor.spanOfStrict {n : ℕ} (F : BurnsideCubeFunctor n)
    {S T : Finset (Fin n)} (h : S ⊂ T) :
    F.obj (OrderDual.toDual T) ⟶ F.obj (OrderDual.toDual S) :=
  F.spanOfStrictAux #(T \ S) h rfl

lemma BurnsideCubeFunctor.spanOfStrictAux_eq_spanOfStrict {n : ℕ} (F : BurnsideCubeFunctor n)
    {d : ℕ} {S T : Finset (Fin n)} (h : S ⊂ T) (hd : #(T \ S) = d) :
    F.spanOfStrictAux d h hd = F.spanOfStrict h := by
  subst hd; rfl

/-- On any covering edge `h : S ⋖ T`, `F.spanOfStrict h.lt` coincides with `F.edgeSpan h`. -/
theorem BurnsideCubeFunctor.spanOfStrict_covBy {n : ℕ} (F : BurnsideCubeFunctor n)
    {S T : Finset (Fin n)} (h : S ⋖ T) :
    F.spanOfStrict h.lt = F.edgeSpan h := by
  have hd : #(T \ S) = 1 := by
    rw [Finset.card_sdiff_of_subset h.le]
    have hlt : #S < #T := Finset.card_lt_card h.lt
    have hle : #T ≤ #S + 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.mpr h.lt.not_subset
      have haT := (Finset.mem_sdiff.mp ha).1
      have h1 : S ⊂ T.erase a := ssubset_erase_of_mem_sdiff h.lt ha (by
        rw [Finset.card_sdiff_of_subset h.le]; omega)
      have h2 : T.erase a ⊂ T := Finset.erase_ssubset haT
      exact h.2 h1 h2
    omega
  rw [← F.spanOfStrictAux_eq_spanOfStrict h.lt hd]
  rfl

private lemma min'_erase_of_ne {n : ℕ} {A : Finset (Fin n)} {a : Fin n}
    (hne : A.Nonempty) (_ha : a ∈ A) (hne' : (A.erase a).Nonempty) (hneq : a ≠ A.min' hne) :
    (A.erase a).min' hne' = A.min' hne := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨hneq.symm, Finset.min'_mem A hne⟩)
  · exact Finset.min'_le _ _ (Finset.mem_of_mem_erase (Finset.min'_mem (A.erase a) hne'))

/-- Unfolding of `F.spanOfStrict hST` along the minimum element of `T \ S` when `#(T \ S) ≥ 2`. -/
theorem BurnsideCubeFunctor.spanOfStrict_eq_cons_of_min' {n : ℕ} (F : BurnsideCubeFunctor n)
    {S T : Finset (Fin n)} (hST : S ⊂ T) (hcard : 2 ≤ #(T \ S))
    {b : Fin n} (hb : b = (T \ S).min' (Finset.sdiff_nonempty.mpr hST.not_subset))
    (hbT : b ∈ T) (hSb : S ⊂ T.erase b) :
    F.spanOfStrict hST = F.edgeSpan (erase_covBy_of_mem hbT) ≫ F.spanOfStrict hSb := by
  obtain ⟨d, hd⟩ : ∃ d, #(T \ S) = d + 2 := ⟨#(T \ S) - 2, by omega⟩
  rw [← F.spanOfStrictAux_eq_spanOfStrict hST hd]
  subst hb
  change F.edgeSpan (erase_covBy_of_mem hbT) ≫ F.spanOfStrictAux (d + 1) hSb _ = _
  rw [F.spanOfStrictAux_eq_spanOfStrict]

private lemma BurnsideCubeFunctor.edgeSpan_comp_spanOfStrict_congr_mid {n : ℕ}
    (F : BurnsideCubeFunctor n) {S M₁ M₂ T : Finset (Fin n)} (hM : M₁ = M₂)
    (h₁ : M₁ ⋖ T) (h₂ : M₂ ⋖ T) (hS₁ : S ⊂ M₁) (hS₂ : S ⊂ M₂) :
    F.edgeSpan h₁ ≫ F.spanOfStrict hS₁ = F.edgeSpan h₂ ≫ F.spanOfStrict hS₂ := by
  subst hM; rfl

/-- Auxiliary structural recursion inserting a leading edge `T.erase a ⋖ T` into `F.spanOfStrict`
via bubble-sort `F.faceIso` swaps. -/
def BurnsideCubeFunctor.consSpanIsoAux {n : ℕ} (F : BurnsideCubeFunctor n) :
    (d : ℕ) → ∀ {S T : Finset (Fin n)} {a : Fin n} (ha : a ∈ T)
      (hS : S ⊂ T.erase a) (_ : #(T \ S) = d),
      F.edgeSpan (erase_covBy_of_mem ha) ≫ F.spanOfStrict hS ≅
        F.spanOfStrict (hS.trans (Finset.erase_ssubset ha))
  | 0, _, _, _, ha, hS, hd => by
    exfalso
    exact Finset.card_ne_zero.mpr
      (Finset.sdiff_nonempty.mpr (hS.trans (Finset.erase_ssubset ha)).not_subset) hd
  | 1, S, T, a, ha, hS, hd => by
    exfalso
    have haS : a ∉ S := fun h ↦ (Finset.notMem_erase a T) (hS.subset h)
    have h1 : 0 < #((T.erase a) \ S) :=
      Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hS.not_subset)
    have h2 : #((T.erase a) \ S) = #(T \ S) - 1 :=
      card_sdiff_erase_of_mem_sdiff (Finset.mem_sdiff.mpr ⟨ha, haS⟩)
    omega
  | d + 2, S, T, a, ha, hS, hd => by
    have hST : S ⊂ T := hS.trans (Finset.erase_ssubset ha)
    have hne : (T \ S).Nonempty := Finset.sdiff_nonempty.mpr hST.not_subset
    generalize hb_eq : (T \ S).min' hne = b
    have hb : b ∈ T \ S := hb_eq ▸ Finset.min'_mem _ hne
    have hbT : b ∈ T := (Finset.mem_sdiff.mp hb).1
    have haS : a ∉ S := fun h ↦ (Finset.notMem_erase a T) (hS.subset h)
    have ha_sdiff : a ∈ T \ S := Finset.mem_sdiff.mpr ⟨ha, haS⟩
    have hSb : S ⊂ T.erase b := ssubset_erase_of_mem_sdiff hST hb (by omega)
    have hRHS : F.spanOfStrict hST =
        F.edgeSpan (erase_covBy_of_mem hbT) ≫ F.spanOfStrict hSb :=
      F.spanOfStrict_eq_cons_of_min' hST (by omega) hb_eq.symm hbT hSb
    by_cases hab : a = b
    · refine eqToIso ?_
      subst hab
      exact hRHS.symm
    · have hba : b ≠ a := Ne.symm hab
      have hb_in_Ta : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hba, hbT⟩
      have ha_in_Tb : a ∈ T.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
      have hcard_Ta : #((T.erase a) \ S) = d + 1 := by
        rw [card_sdiff_erase_of_mem_sdiff ha_sdiff, hd]; rfl
      have hcard_Tb : #((T.erase b) \ S) = d + 1 := by
        rw [card_sdiff_erase_of_mem_sdiff hb, hd]; rfl
      cases d with
      | zero =>
        have hcov_a : S ⋖ T.erase a := covBy_of_ssubset_card_sdiff_eq_one hS hcard_Ta
        have hcov_b : S ⋖ T.erase b := covBy_of_ssubset_card_sdiff_eq_one hSb hcard_Tb
        have h1 : F.spanOfStrict hS = F.edgeSpan hcov_a := F.spanOfStrict_covBy hcov_a
        have h2 : F.spanOfStrict hSb = F.edgeSpan hcov_b := F.spanOfStrict_covBy hcov_b
        exact eqToIso (by rw [h1]) ≪≫
          F.faceIso hcov_a (erase_covBy_of_mem ha) hcov_b (erase_covBy_of_mem hbT) ≪≫
          eqToIso (by rw [← h2, ← hRHS])
      | succ d' =>
        have hne_Ta : ((T.erase a) \ S).Nonempty := Finset.sdiff_nonempty.mpr hS.not_subset
        have hmin_Ta : b = ((T.erase a) \ S).min' hne_Ta := by
          have heq : (T.erase a) \ S = (T \ S).erase a := sdiff_erase_eq_erase_sdiff haS
          have hne' : ((T \ S).erase a).Nonempty := heq ▸ hne_Ta
          have hmin1 := min'_erase_of_ne hne ha_sdiff hne' (hb_eq.symm ▸ hab)
          rw [hb_eq] at hmin1
          exact (by convert hmin1 using 1; congr 1 : ((T.erase a) \ S).min' hne_Ta = b).symm
        have hSab : S ⊂ (T.erase a).erase b := by
          refine ssubset_erase_of_mem_sdiff hS ?_ (by omega)
          exact Finset.mem_sdiff.mpr ⟨hb_in_Ta, (Finset.mem_sdiff.mp hb).2⟩
        have hComm : (T.erase a).erase b = (T.erase b).erase a := Finset.erase_right_comm
        have hSab' : S ⊂ (T.erase b).erase a := hComm ▸ hSab
        have hLHS : F.spanOfStrict hS =
            F.edgeSpan (erase_covBy_of_mem hb_in_Ta) ≫ F.spanOfStrict hSab :=
          F.spanOfStrict_eq_cons_of_min' hS (by omega) hmin_Ta hb_in_Ta hSab
        have hcov1 : (T.erase b).erase a ⋖ T.erase a := hComm ▸ erase_covBy_of_mem hb_in_Ta
        have hcov2 : (T.erase b).erase a ⋖ T.erase b := erase_covBy_of_mem ha_in_Tb
        have hFace := F.faceIso hcov1 (erase_covBy_of_mem ha) hcov2 (erase_covBy_of_mem hbT)
        have hRec := F.consSpanIsoAux (d' + 2) ha_in_Tb hSab' hcard_Tb
        have hMid' : F.edgeSpan (erase_covBy_of_mem hb_in_Ta) ≫ F.spanOfStrict hSab =
            F.edgeSpan hcov1 ≫ F.spanOfStrict hSab' :=
          F.edgeSpan_comp_spanOfStrict_congr_mid hComm _ _ _ _
        exact eqToIso (by rw [hLHS, hMid']) ≪≫
          (α_ _ _ _).symm ≪≫
          whiskerRightIso hFace (F.spanOfStrict hSab') ≪≫
          α_ _ _ _ ≪≫
          whiskerLeftIso (F.edgeSpan (erase_covBy_of_mem hbT)) hRec ≪≫
          eqToIso hRHS.symm

/-- Canonical span isomorphism inserting a leading covering edge `T.erase a ⋖ T` into
`F.spanOfStrict`. -/
def BurnsideCubeFunctor.consSpanIso {n : ℕ} (F : BurnsideCubeFunctor n)
    {S T : Finset (Fin n)} {a : Fin n} (ha : a ∈ T) (hS : S ⊂ T.erase a) :
    F.edgeSpan (erase_covBy_of_mem ha) ≫ F.spanOfStrict hS ≅
      F.spanOfStrict (hS.trans (Finset.erase_ssubset ha)) :=
  F.consSpanIsoAux #(T \ S) ha hS rfl

private lemma BurnsideCubeFunctor.consSpanIsoAux_eq_consSpanIso {n : ℕ}
    (F : BurnsideCubeFunctor n) {d : ℕ} {S T : Finset (Fin n)} {a : Fin n} (ha : a ∈ T)
    (hS : S ⊂ T.erase a) (hd : #(T \ S) = d) :
    F.consSpanIsoAux d ha hS hd = F.consSpanIso ha hS := by
  subst hd; rfl

/-- Unfolding of `F.consSpanIso ha hS` when the removed element `a` is `(T \ S).min'`. -/
theorem BurnsideCubeFunctor.consSpanIso_of_eq_min' {n : ℕ} (F : BurnsideCubeFunctor n)
    {S T : Finset (Fin n)} {a : Fin n} (ha : a ∈ T) (hS : S ⊂ T.erase a)
    (hab : a = (T \ S).min' (Finset.sdiff_nonempty.mpr
      (hS.trans (Finset.erase_ssubset ha)).not_subset))
    (hRHS : F.spanOfStrict (hS.trans (Finset.erase_ssubset ha)) =
      F.edgeSpan (erase_covBy_of_mem ha) ≫ F.spanOfStrict hS) :
    F.consSpanIso ha hS = eqToIso hRHS.symm := by
  have haS : a ∉ S := fun h ↦ (Finset.notMem_erase a T) (hS.subset h)
  have hpos : 0 < #((T.erase a) \ S) :=
    Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hS.not_subset)
  have hcard : #((T.erase a) \ S) = #(T \ S) - 1 :=
    card_sdiff_erase_of_mem_sdiff (Finset.mem_sdiff.mpr ⟨ha, haS⟩)
  obtain ⟨d, hd⟩ : ∃ d, #(T \ S) = d + 2 := ⟨#(T \ S) - 2, by omega⟩
  rw [← F.consSpanIsoAux_eq_consSpanIso ha hS hd, BurnsideCubeFunctor.consSpanIsoAux]
  simp only [hab, ↓reduceDIte]

/-- Base-case unfolding of `F.consSpanIso ha hS` when `#(T \ S) = 2` and `a ≠ (T \ S).min'`. -/
theorem BurnsideCubeFunctor.consSpanIso_of_card_two {n : ℕ} (F : BurnsideCubeFunctor n)
    {S T : Finset (Fin n)} {a b : Fin n} (ha : a ∈ T) (hS : S ⊂ T.erase a)
    (hd : #(T \ S) = 2)
    (hb : b = (T \ S).min' (Finset.sdiff_nonempty.mpr
      (hS.trans (Finset.erase_ssubset ha)).not_subset))
    (hab : a ≠ b) (hbT : b ∈ T) (hSb : S ⊂ T.erase b)
    (hcov_a : S ⋖ T.erase a) (hcov_b : S ⋖ T.erase b)
    (hRHS : F.spanOfStrict (hS.trans (Finset.erase_ssubset ha)) =
      F.edgeSpan (erase_covBy_of_mem hbT) ≫ F.spanOfStrict hSb) :
    F.consSpanIso ha hS =
      eqToIso (by rw [F.spanOfStrict_covBy hcov_a]) ≪≫
        F.faceIso hcov_a (erase_covBy_of_mem ha) hcov_b (erase_covBy_of_mem hbT) ≪≫
        eqToIso (by rw [← F.spanOfStrict_covBy hcov_b, ← hRHS]) := by
  rw [← F.consSpanIsoAux_eq_consSpanIso ha hS hd]
  subst hb
  rw [BurnsideCubeFunctor.consSpanIsoAux]
  simp only [hab, ↓reduceDIte]
  rfl

/-- Recursive unfolding of `F.consSpanIso ha hS` when `#(T \ S) ≥ 3` and `a ≠ (T \ S).min'`. -/
theorem BurnsideCubeFunctor.consSpanIso_of_card_ge_three {n : ℕ} (F : BurnsideCubeFunctor n)
    {S T : Finset (Fin n)} {a b : Fin n} (ha : a ∈ T) (hS : S ⊂ T.erase a)
    (hcard : 3 ≤ #(T \ S))
    (hb : b = (T \ S).min' (Finset.sdiff_nonempty.mpr
      (hS.trans (Finset.erase_ssubset ha)).not_subset))
    (hab : a ≠ b) (hbT : b ∈ T) (hSb : S ⊂ T.erase b)
    (hb_in_Ta : b ∈ T.erase a) (ha_in_Tb : a ∈ T.erase b)
    (hSab : S ⊂ (T.erase a).erase b) (hSab' : S ⊂ (T.erase b).erase a)
    (hcov1 : (T.erase b).erase a ⋖ T.erase a) (hcov2 : (T.erase b).erase a ⋖ T.erase b)
    (hLHS : F.spanOfStrict hS =
      F.edgeSpan (erase_covBy_of_mem hb_in_Ta) ≫ F.spanOfStrict hSab)
    (hMid' : F.edgeSpan (erase_covBy_of_mem hb_in_Ta) ≫ F.spanOfStrict hSab =
      F.edgeSpan hcov1 ≫ F.spanOfStrict hSab')
    (hRHS : F.spanOfStrict (hS.trans (Finset.erase_ssubset ha)) =
      F.edgeSpan (erase_covBy_of_mem hbT) ≫ F.spanOfStrict hSb) :
    F.consSpanIso ha hS =
      eqToIso (by rw [hLHS, hMid']) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (F.faceIso hcov1 (erase_covBy_of_mem ha) hcov2 (erase_covBy_of_mem hbT))
          (F.spanOfStrict hSab') ≪≫
        α_ _ _ _ ≪≫
        whiskerLeftIso (F.edgeSpan (erase_covBy_of_mem hbT)) (F.consSpanIso ha_in_Tb hSab') ≪≫
        eqToIso hRHS.symm := by
  obtain ⟨d', hd⟩ : ∃ d', #(T \ S) = d' + 3 := ⟨#(T \ S) - 3, by omega⟩
  rw [← F.consSpanIsoAux_eq_consSpanIso ha hS hd]
  subst hb
  rw [BurnsideCubeFunctor.consSpanIsoAux]
  simp only [hab, ↓reduceDIte, Nat.casesAuxOn]
  rw [F.consSpanIsoAux_eq_consSpanIso]

/-- Auxiliary structural recursion defining the canonical span composition isomorphism
`F.spanOfStrict hMT ≫ F.spanOfStrict hSM ≅ F.spanOfStrict (hSM.trans hMT)`. -/
def BurnsideCubeFunctor.compSpanIsoAux {n : ℕ} (F : BurnsideCubeFunctor n) :
    (d : ℕ) → ∀ {S M T : Finset (Fin n)} (hSM : S ⊂ M) (hMT : M ⊂ T) (_ : #(T \ M) = d),
      F.spanOfStrict hMT ≫ F.spanOfStrict hSM ≅ F.spanOfStrict (hSM.trans hMT)
  | 0, _, _, _, _, hMT, hd =>
    absurd hd (Finset.card_ne_zero.mpr (Finset.sdiff_nonempty.mpr hMT.not_subset))
  | 1, S, M, T, hSM, hMT, hd => by
    have hne : (T \ M).Nonempty := Finset.sdiff_nonempty.mpr hMT.not_subset
    generalize ha_eq : (T \ M).min' hne = a
    have ha : a ∈ T \ M := ha_eq ▸ Finset.min'_mem _ hne
    have haT : a ∈ T := (Finset.mem_sdiff.mp ha).1
    have hMeq : M = T.erase a := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hd
      have hax : a = x := by
        have := ha
        rw [hx, Finset.mem_singleton] at this
        exact this
      ext y
      constructor
      · intro hy
        refine Finset.mem_erase.mpr ⟨?_, hMT.subset hy⟩
        intro hya; subst hya
        exact (Finset.mem_sdiff.mp ha).2 hy
      · intro hy
        have hyT := (Finset.mem_erase.mp hy).2
        have hyne := (Finset.mem_erase.mp hy).1
        by_contra hyM
        have : y ∈ T \ M := Finset.mem_sdiff.mpr ⟨hyT, hyM⟩
        rw [hx, Finset.mem_singleton] at this
        exact hyne (this.trans hax.symm)
    have hSM' : S ⊂ T.erase a := hMeq ▸ hSM
    have hcov : M ⋖ T := covBy_of_ssubset_card_sdiff_eq_one hMT hd
    have hspan : F.spanOfStrict hMT ≫ F.spanOfStrict hSM =
        F.edgeSpan (erase_covBy_of_mem haT) ≫ F.spanOfStrict hSM' := by
      rw [F.spanOfStrict_covBy hcov]
      exact F.edgeSpan_comp_spanOfStrict_congr_mid hMeq _ _ _ _
    exact eqToIso hspan ≪≫ F.consSpanIso haT hSM'
  | d + 2, S, M, T, hSM, hMT, hd => by
    have hne : (T \ M).Nonempty := Finset.sdiff_nonempty.mpr hMT.not_subset
    generalize ha_eq : (T \ M).min' hne = a
    have ha : a ∈ T \ M := ha_eq ▸ Finset.min'_mem _ hne
    have haT : a ∈ T := (Finset.mem_sdiff.mp ha).1
    have hMT' : M ⊂ T.erase a := ssubset_erase_of_mem_sdiff hMT ha (by omega)
    have hcard' : #((T.erase a) \ M) = d + 1 := by
      rw [card_sdiff_erase_of_mem_sdiff ha, hd]; rfl
    have hsplit : F.spanOfStrict hMT =
        F.edgeSpan (erase_covBy_of_mem haT) ≫ F.spanOfStrict hMT' :=
      F.spanOfStrict_eq_cons_of_min' hMT (by omega) ha_eq.symm haT hMT'
    exact eqToIso (by rw [hsplit]) ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso (F.edgeSpan (erase_covBy_of_mem haT))
        (F.compSpanIsoAux (d + 1) hSM hMT' hcard') ≪≫
      F.consSpanIso haT (hSM.trans hMT')

/-- Canonical span composition isomorphism `F.spanOfStrict hMT ≫ F.spanOfStrict hSM ≅
F.spanOfStrict (hSM.trans hMT)` assembled from `F.faceIso`. -/
def BurnsideCubeFunctor.compSpanIso {n : ℕ} (F : BurnsideCubeFunctor n)
    {S M T : Finset (Fin n)} (hSM : S ⊂ M) (hMT : M ⊂ T) :
    F.spanOfStrict hMT ≫ F.spanOfStrict hSM ≅ F.spanOfStrict (hSM.trans hMT) :=
  F.compSpanIsoAux #(T \ M) hSM hMT rfl

private lemma BurnsideCubeFunctor.compSpanIsoAux_eq_compSpanIso {n : ℕ}
    (F : BurnsideCubeFunctor n) {d : ℕ} {S M T : Finset (Fin n)} (hSM : S ⊂ M) (hMT : M ⊂ T)
    (hd : #(T \ M) = d) :
    F.compSpanIsoAux d hSM hMT hd = F.compSpanIso hSM hMT := by
  subst hd; rfl

/-- Base-case unfolding of `F.compSpanIso hSM hMT` when `#(T \ M) = 1`. -/
theorem BurnsideCubeFunctor.compSpanIso_of_card_one {n : ℕ} (F : BurnsideCubeFunctor n)
    {S M T : Finset (Fin n)} {a : Fin n} (hSM : S ⊂ M) (hMT : M ⊂ T) (hd : #(T \ M) = 1)
    (haT : a ∈ T) (hMeq : M = T.erase a) (hSM' : S ⊂ T.erase a)
    (hspan : F.spanOfStrict hMT ≫ F.spanOfStrict hSM =
      F.edgeSpan (erase_covBy_of_mem haT) ≫ F.spanOfStrict hSM') :
    F.compSpanIso hSM hMT = eqToIso hspan ≪≫ F.consSpanIso haT hSM' := by
  have ha_min : a = (T \ M).min' (Finset.sdiff_nonempty.mpr hMT.not_subset) := by
    have hmem := Finset.min'_mem _ (Finset.sdiff_nonempty.mpr hMT.not_subset)
    by_contra hne
    have hm_in : (T \ M).min' _ ∈ T.erase a :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, (Finset.mem_sdiff.mp hmem).1⟩
    rw [← hMeq] at hm_in
    exact (Finset.mem_sdiff.mp hmem).2 hm_in
  rw [← F.compSpanIsoAux_eq_compSpanIso hSM hMT hd]
  subst ha_min
  rw [BurnsideCubeFunctor.compSpanIsoAux]

/-- Recursive unfolding of `F.compSpanIso hSM hMT` when `#(T \ M) ≥ 2`. -/
theorem BurnsideCubeFunctor.compSpanIso_of_card_ge_two {n : ℕ} (F : BurnsideCubeFunctor n)
    {S M T : Finset (Fin n)} {a : Fin n} (hSM : S ⊂ M) (hMT : M ⊂ T) (hcard : 2 ≤ #(T \ M))
    (ha : a = (T \ M).min' (Finset.sdiff_nonempty.mpr hMT.not_subset))
    (haT : a ∈ T) (hMT' : M ⊂ T.erase a)
    (hsplit : F.spanOfStrict hMT =
      F.edgeSpan (erase_covBy_of_mem haT) ≫ F.spanOfStrict hMT') :
    F.compSpanIso hSM hMT =
      eqToIso (by rw [hsplit]) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (F.edgeSpan (erase_covBy_of_mem haT)) (F.compSpanIso hSM hMT') ≪≫
        F.consSpanIso haT (hSM.trans hMT') := by
  obtain ⟨d, hd⟩ : ∃ d, #(T \ M) = d + 2 := ⟨#(T \ M) - 2, by omega⟩
  rw [← F.compSpanIsoAux_eq_compSpanIso hSM hMT hd]
  subst ha
  rw [BurnsideCubeFunctor.compSpanIsoAux, F.compSpanIsoAux_eq_compSpanIso]

end PaperLib.KhovanovHomotopy

end
