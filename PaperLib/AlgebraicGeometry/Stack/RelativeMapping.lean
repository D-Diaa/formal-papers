/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Limits.ArrowCorrespondence.CospanMapping
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Relative Mapping Spaces, Pushout-to-Pullback Duality, and Mapping Prestacks

This module develops (proved unconditionally under standard Lean axioms):

1. **Relative mapping spaces in `Type`**: for `i : Y → Z` and `f : N → M`, the fiber product
   `(Y, Z)^{N, M} = Y^N ×_{Z^N} Z^M` (`PaperLib.AlgebraicGeometry.RelativeMappingSpace`), its
   global-lift map `ofGlobalLift`, contravariant source pullback `pullSpace`, covariant target
   pushforward `mapTarget`, identity/empty/coproduct equivalences, and a concrete nontrivial
   witness over `Bool`.
2. **Pushout-to-pullback mapping equivalences in `Type v`**: evaluation equivalence
   `(Bool → Y) ≃ Y × Y` (`boolMappingEquiv`), pushout-to-pullback mapping equivalence
   `(P → Y) ≃ (A → Y) ×_{(S → Y)} (B → Y)` (`pushoutMappingEquiv`), and the induced pullback square
   `isPullback_mapping_of_isPushout`.
3. **Functor-category mapping prestacks (`C ⥤ Type v`) and `ArrowCorrespondence` bridge**:
   mapping and relative mapping prestacks `mappingPrestack`, `relativeMappingPrestack`, pointwise
   products/diagonals/pullbacks, natural isomorphisms for identities, coproducts, `ULift Bool`, and
   pushout squares, and the contravariant arrow-correspondence bridge carrying pushout squares to
   pullback squares and restricted arrow cospans to restricted arrow correspondence spans both in
   `Type v` and in `C ⥤ Type v`.

## Main definitions

- `PaperLib.AlgebraicGeometry.RelativeMappingSpace`, `PaperLib.AlgebraicGeometry.ofGlobalLift`,
  `PaperLib.AlgebraicGeometry.pullSpace`, `PaperLib.AlgebraicGeometry.mapTarget`,
  `PaperLib.AlgebraicGeometry.equivOfIdTarget`, `PaperLib.AlgebraicGeometry.equivOfIdSpace`,
  `PaperLib.AlgebraicGeometry.equivOfIsEmpty`, `PaperLib.AlgebraicGeometry.sumEquivProd`,
  `PaperLib.AlgebraicGeometry.sigmaEquivPi`.
- `PaperLib.AlgebraicGeometry.boolMappingEquiv`, `PaperLib.AlgebraicGeometry.pushoutMappingEquiv`.
- `PaperLib.AlgebraicGeometry.mappingPrestack`,
  `PaperLib.AlgebraicGeometry.relativeMappingPrestack`,
  `PaperLib.AlgebraicGeometry.relativeMappingPrestackLift`,
  `PaperLib.AlgebraicGeometry.mappingPrestackPull`,
  `PaperLib.AlgebraicGeometry.relativeMappingPrestackPull`,
  `PaperLib.AlgebraicGeometry.prestackProd`, `PaperLib.AlgebraicGeometry.prestackDiag`,
  `PaperLib.AlgebraicGeometry.prestackPullback`, `PaperLib.AlgebraicGeometry.mappingPrestackConst`,
  `PaperLib.AlgebraicGeometry.relativeMappingPrestackIdTargetIso`,
  `PaperLib.AlgebraicGeometry.relativeMappingPrestackIdSpaceIso`,
  `PaperLib.AlgebraicGeometry.mappingPrestackSumIso`,
  `PaperLib.AlgebraicGeometry.relativeMappingPrestackSumIso`,
  `PaperLib.AlgebraicGeometry.mappingPrestackBoolIso`,
  `PaperLib.AlgebraicGeometry.mappingPrestackPushoutIso`.
- `PaperLib.AlgebraicGeometry.cMapTypeObj`, `PaperLib.AlgebraicGeometry.cMapTypeHom`,
  `PaperLib.AlgebraicGeometry.cMapTypeCorrSpan`, `PaperLib.AlgebraicGeometry.cMapPrestackObj`,
  `PaperLib.AlgebraicGeometry.cMapPrestackHom`, `PaperLib.AlgebraicGeometry.cMapPrestackCorrSpan`.

## Main results

- `PaperLib.AlgebraicGeometry.pullSpace_ofGlobalLift`,
  `PaperLib.AlgebraicGeometry.mapTarget_ofGlobalLift`,
  `PaperLib.AlgebraicGeometry.sumEquivProd_ofGlobalLift`,
  `PaperLib.AlgebraicGeometry.nontrivial_relativeMappingSpace_bool`.
- `PaperLib.AlgebraicGeometry.isPullback_mapping_of_isPushout`.
- `PaperLib.AlgebraicGeometry.mappingPrestackPull_comp_lift`,
  `PaperLib.AlgebraicGeometry.isPullback_cMapTypeHom_of_isPushout`,
  `PaperLib.AlgebraicGeometry.isRestricted_cMapTypeCorrSpan`,
  `PaperLib.AlgebraicGeometry.isPullback_cMapPrestackHom_of_isPushout`,
  `PaperLib.AlgebraicGeometry.isRestricted_cMapPrestackCorrSpan`.

## References

- M. C. Olsson, *Hom-stacks and restriction of scalars*, Duke Math. J. 134 (2006), 139–164,
  DOI `10.1215/s0012-7094-06-13414-2`.
- M. Olsson, *Algebraic Spaces and Stacks*, AMS Colloquium Publications 62, 2016,
  DOI `10.1090/coll/062`.
- D. Gaitsgory and N. Rozenblyum, *A Study in Derived Algebraic Geometry*, Vol. I,
  AMS Mathematical Surveys and Monographs 221, 2017, DOI `10.1090/surv/221.1`.
- J. Hall and D. Rydh, *Coherent Tannaka duality and algebraicity of Hom-stacks*,
  Algebra & Number Theory 13 (2019), 1633–1675, DOI `10.2140/ant.2019.13.1633`.
- D. Halpern-Leistner and A. Preygel, *Mapping stacks and categorical notions of properness*,
  Compos. Math. 159 (2023), 530–589, DOI `10.1112/s0010437x22007667`.
- S. Mac Lane, *Categories for the Working Mathematician*, Springer, 1971,
  DOI `10.1007/978-1-4612-9839-7`.
-/

public section

universe v

namespace PaperLib.AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits ConcreteCategory

/-! ### 1. Relative Mapping Spaces in `Type` -/

section RelativeMappingTypes

/-- Relative mapping space $(Y, Z)^{N, M} = Y^N \times_{Z^N} Z^M$ of pairs $(N \to Y, M \to Z)$
commuting with $i : Y \to Z$ and $f : N \to M$. -/
@[ext]
structure RelativeMappingSpace {N M Y Z : Type*} (i : Y → Z) (f : N → M) where
  /-- Boundary map $N \to Y$. -/
  boundaryMap : N → Y
  /-- Ambient map $M \to Z$. -/
  ambientMap : M → Z
  /-- Compatibility $i \circ \mathrm{boundaryMap} = \mathrm{ambientMap} \circ f$. -/
  comm : ∀ x : N, i (boundaryMap x) = ambientMap (f x)

variable {N N' M M' Y Y' Z Z' : Type*}

/-- Canonical lift $Y^M \to (Y, Z)^{N, M}$ sending $\gamma$ to $(\gamma \circ f, i \circ \gamma)$.
-/
@[expose, simps]
def ofGlobalLift (i : Y → Z) (f : N → M) (γ : M → Y) : RelativeMappingSpace i f :=
  ⟨fun x ↦ γ (f x), fun y ↦ i (γ y), fun _ ↦ rfl⟩

/-- Contravariant pullback on relative mapping spaces along $f' \circ u = v \circ f$. -/
@[expose, simps]
def pullSpace {i : Y → Z} {f : N → M} {f' : N' → M'} (u : N → N') (v : M → M')
    (h : ∀ x, f' (u x) = v (f x)) (p : RelativeMappingSpace i f') : RelativeMappingSpace i f :=
  ⟨fun x ↦ p.boundaryMap (u x), fun y ↦ p.ambientMap (v y), fun x ↦ by rw [p.comm (u x), h x]⟩

/-- Pulling back a global lift along a source square agrees with precomposing the lift. -/
@[simp, grind =]
lemma pullSpace_ofGlobalLift {i : Y → Z} {f : N → M} {f' : N' → M'}
    (u : N → N') (v : M → M') (h : ∀ x, f' (u x) = v (f x)) (γ : M' → Y) :
    pullSpace u v h (ofGlobalLift i f' γ) = ofGlobalLift i f (γ ∘ v) :=
  RelativeMappingSpace.ext (funext fun x ↦ congrArg γ (h x)) rfl

/-- Covariant pushforward on relative mapping spaces along $j \circ g = h \circ i$. -/
@[expose, simps]
def mapTarget {i : Y → Z} {j : Y' → Z'} {f : N → M} (g : Y → Y') (h : Z → Z')
    (hsq : ∀ y, j (g y) = h (i y)) (p : RelativeMappingSpace i f) : RelativeMappingSpace j f :=
  ⟨fun x ↦ g (p.boundaryMap x), fun y ↦ h (p.ambientMap y), fun x ↦ by rw [hsq, p.comm]⟩

/-- Pushing forward a global lift along a target square agrees with postcomposing the lift. -/
@[simp, grind =]
lemma mapTarget_ofGlobalLift {i : Y → Z} {j : Y' → Z'} {f : N → M}
    (g : Y → Y') (h : Z → Z') (hsq : ∀ y, j (g y) = h (i y)) (γ : M → Y) :
    mapTarget g h hsq (ofGlobalLift i f γ) = ofGlobalLift j f (g ∘ γ) :=
  RelativeMappingSpace.ext rfl (funext fun y ↦ (hsq (γ y)).symm)

/-- For `id : Z → Z`, $(Z, Z)^{N, M} \simeq Z^M$ with inverse `ofGlobalLift id f`. -/
@[expose, simps]
def equivOfIdTarget (f : N → M) : RelativeMappingSpace (id : Z → Z) f ≃ (M → Z) :=
  ⟨fun p ↦ p.ambientMap, ofGlobalLift id f,
    fun p ↦ RelativeMappingSpace.ext (funext fun x ↦ (p.comm x).symm) rfl, fun _ ↦ rfl⟩

/-- For `id : M → M`, $(Y, Z)^{M, M} \simeq Y^M$ with inverse `ofGlobalLift i id`. -/
@[expose, simps]
def equivOfIdSpace (i : Y → Z) : RelativeMappingSpace i (id : M → M) ≃ (M → Y) :=
  ⟨fun p ↦ p.boundaryMap, ofGlobalLift i id,
    fun p ↦ RelativeMappingSpace.ext rfl (funext fun x ↦ p.comm x), fun _ ↦ rfl⟩

/-- When the boundary source $N$ is empty, $(Y, Z)^{\emptyset, M} \simeq Z^M$. -/
@[expose, simps]
def equivOfIsEmpty [IsEmpty N] (i : Y → Z) (f : N → M) :
    RelativeMappingSpace i f ≃ (M → Z) :=
  ⟨fun p ↦ p.ambientMap, fun γ ↦ ⟨IsEmpty.elim ‹_›, γ, fun x ↦ IsEmpty.elim ‹_› x⟩,
    fun _ ↦ RelativeMappingSpace.ext (funext fun x ↦ IsEmpty.elim ‹_› x) rfl, fun _ ↦ rfl⟩

/-- Disjoint unions of source pairs map to binary products of relative mapping spaces. -/
@[expose, simps]
def sumEquivProd {N₁ N₂ M₁ M₂ : Type*} (i : Y → Z) (f₁ : N₁ → M₁) (f₂ : N₂ → M₂) :
    RelativeMappingSpace i (Sum.map f₁ f₂) ≃
      RelativeMappingSpace i f₁ × RelativeMappingSpace i f₂ where
  toFun p :=
    (⟨p.boundaryMap ∘ Sum.inl, p.ambientMap ∘ Sum.inl, fun x ↦ p.comm (.inl x)⟩,
     ⟨p.boundaryMap ∘ Sum.inr, p.ambientMap ∘ Sum.inr, fun x ↦ p.comm (.inr x)⟩)
  invFun q :=
    ⟨Sum.elim q.fst.boundaryMap q.snd.boundaryMap, Sum.elim q.fst.ambientMap q.snd.ambientMap,
      fun x ↦ by cases x with | inl x₁ => exact q.fst.comm x₁ | inr x₂ => exact q.snd.comm x₂⟩
  left_inv _ := by ext x <;> cases x <;> rfl
  right_inv _ := Prod.ext (RelativeMappingSpace.ext rfl rfl) (RelativeMappingSpace.ext rfl rfl)

/-- `sumEquivProd` intertwines `ofGlobalLift` with restriction to the two summands. -/
@[simp, grind =]
lemma sumEquivProd_ofGlobalLift {N₁ N₂ M₁ M₂ : Type*} (i : Y → Z)
    (f₁ : N₁ → M₁) (f₂ : N₂ → M₂) (γ : M₁ ⊕ M₂ → Y) :
    sumEquivProd i f₁ f₂ (ofGlobalLift i (Sum.map f₁ f₂) γ) =
      (ofGlobalLift i f₁ (γ ∘ Sum.inl), ofGlobalLift i f₂ (γ ∘ Sum.inr)) := rfl

/-- Indexed coproducts of source pairs map to dependent products of relative mapping spaces. -/
@[expose, simps]
def sigmaEquivPi {ι : Type*} {N M : ι → Type*} (i : Y → Z) (f : ∀ c, N c → M c) :
    RelativeMappingSpace i (Sigma.map id f) ≃ ∀ c, RelativeMappingSpace i (f c) where
  toFun p c :=
    ⟨fun x ↦ p.boundaryMap ⟨c, x⟩, fun y ↦ p.ambientMap ⟨c, y⟩, fun x ↦ p.comm ⟨c, x⟩⟩
  invFun q :=
    ⟨fun ⟨c, x⟩ ↦ (q c).boundaryMap x, fun ⟨c, y⟩ ↦ (q c).ambientMap y,
      fun ⟨c, x⟩ ↦ (q c).comm x⟩
  left_inv _ := by ext ⟨c, x⟩ <;> rfl
  right_inv _ := funext fun _ ↦ RelativeMappingSpace.ext rfl rfl

/-- Concrete `[Nontrivial]` witness for `RelativeMappingSpace` over `Bool`. -/
theorem nontrivial_relativeMappingSpace_bool :
    Nontrivial (RelativeMappingSpace (id : Bool → Bool) (id : Bool → Bool)) :=
  ⟨⟨ofGlobalLift id id (fun _ ↦ false), ofGlobalLift id id (fun _ ↦ true),
    fun h ↦ Bool.false_ne_true (congrFun (congrArg RelativeMappingSpace.boundaryMap h) false)⟩⟩

end RelativeMappingTypes

/-! ### 2. Pushout-to-Pullback Mapping Equivalences in `Type v` -/

section PushoutMappingTypes

/-- Mapping space out of `Bool`: `(Bool → Y) ≃ Y × Y`. -/
@[expose, simps]
def boolMappingEquiv (Y : Type v) : (Bool → Y) ≃ Y × Y where
  toFun γ := (γ false, γ true)
  invFun p b := match b with | false => p.fst | true => p.snd
  left_inv _ := funext fun b ↦ by cases b <;> rfl
  right_inv _ := rfl

/-- Any pushout square in `Type v` induces a canonical equivalence from maps out of the pushout
to the pullback of mapping sets along the two legs. -/
@[expose, simps apply]
noncomputable def pushoutMappingEquiv {S A B P : Type v}
    {f : S ⟶ A} {g : S ⟶ B} {inl : A ⟶ P} {inr : B ⟶ P}
    (hP : IsPushout f g inl inr) (Y : Type v) :
    (P → Y) ≃ Types.PullbackObj (↾fun (α : A → Y) (s : S) ↦ α (f s))
      (↾fun (β : B → Y) (s : S) ↦ β (g s)) where
  toFun γ :=
    ⟨(fun a ↦ γ (inl a), fun b ↦ γ (inr b)),
      funext fun s ↦ congrArg γ (ConcreteCategory.congr_hom hP.w s)⟩
  invFun p x :=
    hP.desc (↾p.val.fst) (↾p.val.snd)
      (ConcreteCategory.hom_ext _ _ fun s ↦ congrFun p.property s) x
  left_inv γ := funext fun x ↦ ConcreteCategory.congr_hom
    (hP.hom_ext
      (hP.inl_desc (↾fun a ↦ γ (inl a)) (↾fun b ↦ γ (inr b))
        (ConcreteCategory.hom_ext _ _ fun s ↦ congrArg γ (ConcreteCategory.congr_hom hP.w s)))
      (hP.inr_desc (↾fun a ↦ γ (inl a)) (↾fun b ↦ γ (inr b))
        (ConcreteCategory.hom_ext _ _ fun s ↦ congrArg γ (ConcreteCategory.congr_hom hP.w s))) :
      hP.desc (↾fun a ↦ γ (inl a)) (↾fun b ↦ γ (inr b))
        (ConcreteCategory.hom_ext _ _ fun s ↦ congrArg γ (ConcreteCategory.congr_hom hP.w s)) =
        (↾γ : P ⟶ Y)) x
  right_inv p := Subtype.ext <| Prod.ext
    (funext fun a ↦ ConcreteCategory.congr_hom
      (hP.inl_desc (↾p.val.fst) (↾p.val.snd)
        (ConcreteCategory.hom_ext _ _ fun s ↦ congrFun p.property s)) a)
    (funext fun b ↦ ConcreteCategory.congr_hom
      (hP.inr_desc (↾p.val.fst) (↾p.val.snd)
        (ConcreteCategory.hom_ext _ _ fun s ↦ congrFun p.property s)) b)

/-- A pushout square in `Type v` maps contravariantly under `(- → Y)` to a pullback square in
`Type v`. -/
theorem isPullback_mapping_of_isPushout {S A B P : Type v}
    {f : S ⟶ A} {g : S ⟶ B} {inl : A ⟶ P} {inr : B ⟶ P}
    (hP : IsPushout f g inl inr) (Y : Type v) :
    IsPullback (↾fun (γ : P → Y) (a : A) ↦ γ (inl a))
      (↾fun (γ : P → Y) (b : B) ↦ γ (inr b))
      (↾fun (α : A → Y) (s : S) ↦ α (f s))
      (↾fun (β : B → Y) (s : S) ↦ β (g s)) := by
  refine IsPullback.mk'
    (ConcreteCategory.hom_ext _ _ fun γ ↦ funext fun s ↦
      congrArg γ (ConcreteCategory.congr_hom hP.w s))
    (fun T φ φ' h₁ h₂ ↦ ConcreteCategory.hom_ext _ _ fun t ↦ funext fun x ↦
      ConcreteCategory.congr_hom
        (hP.hom_ext
          (ConcreteCategory.hom_ext _ _ fun a ↦ congrFun (ConcreteCategory.congr_hom h₁ t) a)
          (ConcreteCategory.hom_ext _ _ fun b ↦ congrFun (ConcreteCategory.congr_hom h₂ t) b) :
          (↾φ t : P ⟶ Y) = ↾φ' t) x)
    (fun T x y hxy ↦ ?_)
  have hcompat (t : T) : f ≫ (↾x t : A ⟶ Y) = g ≫ (↾y t : B ⟶ Y) :=
    ConcreteCategory.hom_ext _ _ fun s ↦ congrFun (ConcreteCategory.congr_hom hxy t) s
  refine ⟨↾fun t z ↦ hP.desc (↾x t) (↾y t) (hcompat t) z, ?_, ?_⟩
  · exact ConcreteCategory.hom_ext _ _ fun t ↦ funext fun a ↦
      ConcreteCategory.congr_hom (hP.inl_desc (↾x t) (↾y t) (hcompat t)) a
  · exact ConcreteCategory.hom_ext _ _ fun t ↦ funext fun b ↦
      ConcreteCategory.congr_hom (hP.inr_desc (↾x t) (↾y t) (hcompat t)) b

end PushoutMappingTypes

/-! ### 3. Functor-Category Mapping Prestacks and `ArrowCorrespondence` Bridge -/

section PrestackMapping

variable {C : Type*} [Category* C] {N N' M M' : Type v} {Y Z : C ⥤ Type v}

/-- Mapping prestack $Y^M : \mathcal{C} \to \mathrm{Type}\,v$ sending $R$ to $M \to Y(R)$. -/
@[expose, simps]
def mappingPrestack (M : Type v) (Y : C ⥤ Type v) : C ⥤ Type v where
  obj R := M → Y.obj R
  map φ := ↾fun γ m ↦ Y.map φ (γ m)

/-- Relative mapping prestack $(Y, Z)^{N, M}$ sending $R$ to
`RelativeMappingSpace (i.app R) f`. -/
@[expose, simps]
def relativeMappingPrestack (i : Y ⟶ Z) (f : N → M) : C ⥤ Type v where
  obj R := RelativeMappingSpace (i.app R) f
  map φ := ↾mapTarget (Y.map φ) (Z.map φ) (fun y ↦ ConcreteCategory.congr_hom (i.naturality φ) y)
  map_id R := ConcreteCategory.hom_ext _ _ fun p ↦ RelativeMappingSpace.ext
    (funext fun x ↦ ConcreteCategory.congr_hom (Y.map_id R) (p.boundaryMap x))
    (funext fun y ↦ ConcreteCategory.congr_hom (Z.map_id R) (p.ambientMap y))
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun p ↦ RelativeMappingSpace.ext
    (funext fun x ↦ ConcreteCategory.congr_hom (Y.map_comp φ ψ) (p.boundaryMap x))
    (funext fun y ↦ ConcreteCategory.congr_hom (Z.map_comp φ ψ) (p.ambientMap y))

/-- Canonical global-lift morphism $Y^M \to (Y, Z)^{N, M}$ of mapping prestacks. -/
@[expose, simps]
def relativeMappingPrestackLift (i : Y ⟶ Z) (f : N → M) :
    mappingPrestack M Y ⟶ relativeMappingPrestack i f where
  app R := ↾ofGlobalLift (i.app R) f
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun γ ↦ by
    apply RelativeMappingSpace.ext
    · rfl
    · funext y; exact ConcreteCategory.congr_hom (i.naturality φ) (γ y)

/-- Contravariant pullback $Y^{M'} \to Y^M$ of mapping prestacks along $v : M \to M'$. -/
@[expose, simps]
def mappingPrestackPull (v : M → M') (Y : C ⥤ Type v) :
    mappingPrestack M' Y ⟶ mappingPrestack M Y where
  app _ := ↾fun γ m ↦ γ (v m)

/-- Contravariant pullback $(Y, Z)^{N', M'} \to (Y, Z)^{N, M}$ along $f' \circ u = v \circ f$. -/
@[expose, simps]
def relativeMappingPrestackPull (i : Y ⟶ Z) {f : N → M} {f' : N' → M'} (u : N → N')
    (v : M → M') (h : ∀ x, f' (u x) = v (f x)) :
    relativeMappingPrestack i f' ⟶ relativeMappingPrestack i f where
  app _ := ↾pullSpace u v h

/-- Global lifts are natural with respect to contravariant source pullback. -/
@[reassoc]
theorem mappingPrestackPull_comp_lift (i : Y ⟶ Z) {f : N → M} {f' : N' → M'}
    (u : N → N') (v : M → M') (h : ∀ x, f' (u x) = v (f x)) :
    mappingPrestackPull v Y ≫ relativeMappingPrestackLift i f =
      relativeMappingPrestackLift i f' ≫ relativeMappingPrestackPull i u v h :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun γ ↦
    (pullSpace_ofGlobalLift u v h γ).symm)

/-- Pointwise binary product $Y_1 \times Y_2$ of prestacks. -/
@[expose, simps]
def prestackProd (Y₁ Y₂ : C ⥤ Type v) : C ⥤ Type v where
  obj R := Y₁.obj R × Y₂.obj R
  map φ := ↾fun p ↦ (Y₁.map φ p.fst, Y₂.map φ p.snd)

/-- Diagonal morphism $\Delta_Y : Y \to Y \times Y$ of a prestack. -/
@[expose, simps]
def prestackDiag (Y : C ⥤ Type v) : Y ⟶ prestackProd Y Y where
  app _ := ↾fun y ↦ (y, y)

/-- Pointwise explicit fiber product $X_1 \times_Z X_2$ of prestacks. -/
@[expose, simps]
def prestackPullback {X₁ X₂ Z : C ⥤ Type v} (f : X₁ ⟶ Z) (g : X₂ ⟶ Z) : C ⥤ Type v where
  obj R := Types.PullbackObj (f.app R) (g.app R)
  map φ := ↾fun p ↦ ⟨(X₁.map φ p.val.fst, X₂.map φ p.val.snd),
    (ConcreteCategory.congr_hom (f.naturality φ) p.val.fst).trans
      ((congrArg (Z.map φ) p.property).trans
        (ConcreteCategory.congr_hom (g.naturality φ) p.val.snd).symm)⟩

/-- Constant-map morphism $Y \to Y^M$ of prestacks. -/
@[expose, simps]
def mappingPrestackConst (M : Type v) (Y : C ⥤ Type v) : Y ⟶ mappingPrestack M Y where
  app _ := ↾fun y _ ↦ y

/-- Natural isomorphism $(Z, Z)^{N, M} \cong Z^M$ for the identity target morphism. -/
@[expose, simps!]
def relativeMappingPrestackIdTargetIso (Z : C ⥤ Type v) (f : N → M) :
    relativeMappingPrestack (𝟙 Z) f ≅ mappingPrestack M Z :=
  NatIso.ofComponents (fun _ ↦ (equivOfIdTarget f).toIso) fun _ ↦ rfl

/-- Natural isomorphism $(Y, Z)^{M, M} \cong Y^M$ for the identity source map. -/
@[expose, simps!]
def relativeMappingPrestackIdSpaceIso (i : Y ⟶ Z) :
    relativeMappingPrestack i (id : M → M) ≅ mappingPrestack M Y :=
  NatIso.ofComponents (fun R ↦ (equivOfIdSpace (i.app R)).toIso) fun _ ↦ rfl

/-- Natural isomorphism $Y^{M_1 \sqcup M_2} \cong Y^{M_1} \times Y^{M_2}$. -/
@[expose, simps!]
def mappingPrestackSumIso {M₁ M₂ : Type v} (Y : C ⥤ Type v) :
    mappingPrestack (M₁ ⊕ M₂) Y ≅ prestackProd (mappingPrestack M₁ Y) (mappingPrestack M₂ Y) :=
  NatIso.ofComponents (fun R ↦ (Equiv.sumArrowEquivProdArrow M₁ M₂ (Y.obj R)).toIso) fun _ ↦ rfl

/-- Natural isomorphism
$(Y, Z)^{N_1 \sqcup N_2, M_1 \sqcup M_2} \cong (Y, Z)^{N_1, M_1} \times (Y, Z)^{N_2, M_2}$. -/
@[expose, simps!]
def relativeMappingPrestackSumIso {N₁ N₂ M₁ M₂ : Type v} (i : Y ⟶ Z)
    (f₁ : N₁ → M₁) (f₂ : N₂ → M₂) :
    relativeMappingPrestack i (Sum.map f₁ f₂) ≅
      prestackProd (relativeMappingPrestack i f₁) (relativeMappingPrestack i f₂) :=
  NatIso.ofComponents (fun R ↦ (sumEquivProd (i.app R) f₁ f₂).toIso) fun _ ↦ rfl

/-- Natural isomorphism $Y^{\mathrm{ULift}(\mathbf{2})} \cong Y \times Y$ of prestacks. -/
@[expose, simps!]
def mappingPrestackBoolIso (Y : C ⥤ Type v) :
    mappingPrestack (ULift.{v} Bool) Y ≅ prestackProd Y Y :=
  NatIso.ofComponents
    (fun R ↦ ((Equiv.arrowCongr Equiv.ulift (Equiv.refl (Y.obj R))).trans
      (boolMappingEquiv (Y.obj R))).toIso)
    fun _ ↦ rfl

/-- Natural isomorphism $Y^P \cong Y^A \times_{Y^S} Y^B$ induced by a pushout square in `Type v`. -/
@[expose, simps!]
noncomputable def mappingPrestackPushoutIso {S A B P : Type v}
    {f : S ⟶ A} {g : S ⟶ B} {inl : A ⟶ P} {inr : B ⟶ P}
    (hP : IsPushout f g inl inr) (Y : C ⥤ Type v) :
    mappingPrestack P Y ≅
      prestackPullback (mappingPrestackPull f Y) (mappingPrestackPull g Y) :=
  NatIso.ofComponents (fun R ↦ (pushoutMappingEquiv hP (Y.obj R)).toIso) fun _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

end PrestackMapping

section ArrowCorrespondenceTypes

/-- Relative mapping comparison arrow $Y^M \to (Y, Z)^{N, M}$ in `Arrow (Type v)`. -/
@[expose]
def cMapTypeObj {Y Z : Type v} (i : Y → Z) (f : Arrow (Type v)) : Arrow (Type v) :=
  Arrow.mk (↾ofGlobalLift i f.hom)

/-- Contravariant morphism `cMapTypeObj i g ⟶ cMapTypeObj i f` induced by `α : f ⟶ g`. -/
@[expose, simps!]
def cMapTypeHom {Y Z : Type v} (i : Y → Z) {f g : Arrow (Type v)} (α : f ⟶ g) :
    cMapTypeObj i g ⟶ cMapTypeObj i f :=
  Arrow.homMk (↾fun γ m ↦ γ (α.right m))
    (↾pullSpace α.left α.right (fun x ↦ ConcreteCategory.congr_hom α.w x))
    (ConcreteCategory.hom_ext _ _ fun γ ↦
      (pullSpace_ofGlobalLift α.left α.right (fun x ↦ ConcreteCategory.congr_hom α.w x) γ).symm)

/-- Arrow correspondence span in `Arrow (Type v)` induced by an arrow cospan `K`. -/
@[expose, simps]
def cMapTypeCorrSpan {Y Z : Type v} (i : Y → Z) {f g : Arrow (Type v)}
    (K : Arrow.Cospan f g) : Arrow.CorrSpan (cMapTypeObj i f) (cMapTypeObj i g) :=
  ⟨cMapTypeObj i K.apex, cMapTypeHom i K.leftLeg, cMapTypeHom i K.rightLeg⟩

/-- If `α : f ⟶ h` is a pushout square in `Type v`, `cMapTypeHom i α` is a pullback square. -/
theorem isPullback_cMapTypeHom_of_isPushout {Y Z : Type v} (i : Y → Z)
    {f h : Arrow (Type v)} {α : f ⟶ h} (hα : IsPushout f.hom α.left α.right h.hom) :
    IsPullback (cMapTypeObj i h).hom (cMapTypeHom i α).left
      (cMapTypeHom i α).right (cMapTypeObj i f).hom := by
  refine IsPullback.mk' (Arrow.w (cMapTypeHom i α)).symm
    (fun T φ φ' h₁ h₂ ↦ ?_) (fun T x y hxy ↦ ?_)
  · refine ConcreteCategory.hom_ext _ _ fun t ↦ funext fun z ↦ ConcreteCategory.congr_hom
      (hα.hom_ext
        (ConcreteCategory.hom_ext _ _ fun m ↦ congrFun (ConcreteCategory.congr_hom h₂ t) m)
        (ConcreteCategory.hom_ext _ _ fun n ↦
          congrFun (congrArg RelativeMappingSpace.boundaryMap
            (ConcreteCategory.congr_hom h₁ t)) n) : (↾φ t : h.right ⟶ Y) = ↾φ' t) z
  · have hcompat (t : T) :
        f.hom ≫ (↾y t : f.right ⟶ Y) = α.left ≫ (↾(x t).boundaryMap : h.left ⟶ Y) :=
      ConcreteCategory.hom_ext _ _ fun n ↦
        (congrFun (congrArg RelativeMappingSpace.boundaryMap
          (ConcreteCategory.congr_hom hxy t)) n).symm
    let desc (t : T) : h.right ⟶ Y := hα.desc (↾y t) (↾(x t).boundaryMap) (hcompat t)
    refine ⟨↾fun t z ↦ desc t z, ?_, ?_⟩
    · refine ConcreteCategory.hom_ext _ _ fun t ↦ RelativeMappingSpace.ext
        (funext fun n ↦ ConcreteCategory.congr_hom
          (hα.inr_desc (↾y t) (↾(x t).boundaryMap) (hcompat t)) n)
        (funext fun z ↦ ConcreteCategory.congr_hom (hα.hom_ext
          (ConcreteCategory.hom_ext _ _ fun m ↦ by
            have h1 := ConcreteCategory.congr_hom
              (hα.inl_desc (↾y t) (↾(x t).boundaryMap) (hcompat t)) m
            have h2 := congrFun (congrArg RelativeMappingSpace.ambientMap
              (ConcreteCategory.congr_hom hxy t)) m
            exact (congrArg i h1).trans h2.symm)
          (ConcreteCategory.hom_ext _ _ fun n ↦
            (congrArg i (ConcreteCategory.congr_hom
              (hα.inr_desc (↾y t) (↾(x t).boundaryMap) (hcompat t)) n)).trans
              ((x t).comm n)) :
          (↾fun w ↦ i (desc t w) : h.right ⟶ Z) = ↾(x t).ambientMap) z)
    · exact ConcreteCategory.hom_ext _ _ fun t ↦ funext fun m ↦
        ConcreteCategory.congr_hom (hα.inl_desc (↾y t) (↾(x t).boundaryMap) (hcompat t)) m

/-- Contravariant relative mapping in `Type v` sends restricted cospans to restricted spans. -/
theorem isRestricted_cMapTypeCorrSpan {Y Z : Type v} (i : Y → Z) {f g : Arrow (Type v)}
    {K : Arrow.Cospan f g} (hK : K.IsRestricted) : (cMapTypeCorrSpan i K).IsRestricted := by
  rw [Arrow.CorrSpan.isRestricted_iff, Arrow.CorrSpan.isPullbackLeft_iff]
  refine ⟨isPullback_cMapTypeHom_of_isPushout i hK.isPushoutLeft, ?_⟩
  have hIso : IsIso K.rightLeg.right := hK.isIso_rightLeg_right
  exact ⟨⟨↾fun γ m ↦ γ (inv K.rightLeg.right m),
    ConcreteCategory.hom_ext _ _ fun γ ↦ funext fun m ↦
      congrArg γ (ConcreteCategory.congr_hom (IsIso.inv_hom_id K.rightLeg.right) m),
    ConcreteCategory.hom_ext _ _ fun γ ↦ funext fun m ↦
      congrArg γ (ConcreteCategory.congr_hom (IsIso.hom_inv_id K.rightLeg.right) m)⟩⟩

end ArrowCorrespondenceTypes

section ArrowCorrespondencePrestacks

variable {C : Type*} [Category* C] {Y Z : C ⥤ Type v}

/-- Relative mapping comparison arrow $Y^M \to (Y, Z)^{N, M}$ in `Arrow (C ⥤ Type v)`. -/
@[expose]
def cMapPrestackObj (i : Y ⟶ Z) (f : Arrow (Type v)) : Arrow (C ⥤ Type v) :=
  Arrow.mk (relativeMappingPrestackLift i f.hom)

/-- Contravariant morphism `cMapPrestackObj i g ⟶ cMapPrestackObj i f` induced by `α : f ⟶ g`. -/
@[expose, simps!]
def cMapPrestackHom (i : Y ⟶ Z) {f g : Arrow (Type v)} (α : f ⟶ g) :
    cMapPrestackObj i g ⟶ cMapPrestackObj i f :=
  Arrow.homMk (mappingPrestackPull α.right Y)
    (relativeMappingPrestackPull i α.left α.right (fun x ↦ ConcreteCategory.congr_hom α.w x))
    (mappingPrestackPull_comp_lift i α.left α.right (fun x ↦ ConcreteCategory.congr_hom α.w x))

/-- Arrow correspondence span in `Arrow (C ⥤ Type v)` induced by `K`. -/
@[expose, simps]
def cMapPrestackCorrSpan (i : Y ⟶ Z) {f g : Arrow (Type v)} (K : Arrow.Cospan f g) :
    Arrow.CorrSpan (cMapPrestackObj i f) (cMapPrestackObj i g) :=
  ⟨cMapPrestackObj i K.apex, cMapPrestackHom i K.leftLeg, cMapPrestackHom i K.rightLeg⟩

/-- If `α : f ⟶ h` is a pushout square in `Type v`, `cMapPrestackHom i α` is a pullback square
in `C ⥤ Type v`. -/
theorem isPullback_cMapPrestackHom_of_isPushout (i : Y ⟶ Z)
    {f h : Arrow (Type v)} {α : f ⟶ h} (hα : IsPushout f.hom α.left α.right h.hom) :
    IsPullback (cMapPrestackObj i h).hom (cMapPrestackHom i α).left
      (cMapPrestackHom i α).right (cMapPrestackObj i f).hom := by
  have hpb (R : C) := isPullback_cMapTypeHom_of_isPushout (i.app R) hα
  refine IsPullback.mk' (Arrow.w (cMapPrestackHom i α)).symm
    (fun T φ φ' h₁ h₂ ↦ NatTrans.ext (funext fun R ↦
      (hpb R).hom_ext (congrArg (fun η ↦ η.app R) h₁) (congrArg (fun η ↦ η.app R) h₂)))
    (fun T x y hxy ↦ ?_)
  let zApp (R : C) : T.obj R ⟶ (cMapPrestackObj i h).left.obj R :=
    (hpb R).lift (x.app R) (y.app R) (congrArg (fun η ↦ η.app R) hxy)
  have hfst (R : C) : zApp R ≫ (cMapTypeObj (i.app R) h).hom = x.app R :=
    (hpb R).lift_fst (x.app R) (y.app R) (congrArg (fun η ↦ η.app R) hxy)
  have hsnd (R : C) : zApp R ≫ (cMapTypeHom (i.app R) α).left = y.app R :=
    (hpb R).lift_snd (x.app R) (y.app R) (congrArg (fun η ↦ η.app R) hxy)
  refine ⟨⟨zApp, fun {R S} φ ↦ (hpb S).hom_ext
    (ConcreteCategory.hom_ext _ _ fun t ↦ (ConcreteCategory.congr_hom (hfst S) (T.map φ t)).trans
      ((ConcreteCategory.congr_hom (x.naturality φ) t).trans
        ((congrArg ((relativeMappingPrestack i h.hom).map φ)
          (ConcreteCategory.congr_hom (hfst R) t).symm).trans
          (ConcreteCategory.congr_hom
            ((relativeMappingPrestackLift i h.hom).naturality φ) (zApp R t)).symm)))
    (ConcreteCategory.hom_ext _ _ fun t ↦ (ConcreteCategory.congr_hom (hsnd S) (T.map φ t)).trans
      ((ConcreteCategory.congr_hom (y.naturality φ) t).trans
        ((congrArg ((mappingPrestack f.right Y).map φ)
          (ConcreteCategory.congr_hom (hsnd R) t).symm).trans
          (ConcreteCategory.congr_hom
            ((mappingPrestackPull α.right Y).naturality φ) (zApp R t)).symm)))⟩,
    NatTrans.ext (funext fun R ↦ hfst R), NatTrans.ext (funext fun R ↦ hsnd R)⟩

/-- Contravariant relative mapping of prestacks sends restricted cospans to restricted
correspondence spans. -/
theorem isRestricted_cMapPrestackCorrSpan (i : Y ⟶ Z) {f g : Arrow (Type v)}
    {K : Arrow.Cospan f g} (hK : K.IsRestricted) : (cMapPrestackCorrSpan i K).IsRestricted := by
  rw [Arrow.CorrSpan.isRestricted_iff, Arrow.CorrSpan.isPullbackLeft_iff]
  refine ⟨isPullback_cMapPrestackHom_of_isPushout i hK.isPushoutLeft, ?_⟩
  have hIso : IsIso K.rightLeg.right := hK.isIso_rightLeg_right
  exact ⟨⟨mappingPrestackPull (inv K.rightLeg.right) Y,
    NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun γ ↦ funext fun m ↦
      congrArg γ (ConcreteCategory.congr_hom (IsIso.inv_hom_id K.rightLeg.right) m)),
    NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun γ ↦ funext fun m ↦
      congrArg γ (ConcreteCategory.congr_hom (IsIso.hom_inv_id K.rightLeg.right) m))⟩⟩

end ArrowCorrespondencePrestacks

end PaperLib.AlgebraicGeometry
