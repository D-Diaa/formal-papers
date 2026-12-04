/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.NominalProp

/-!
# Canonical Nominal PROPs of Finite Atom Sets

This module constructs the canonical nominal PROPs whose morphisms between finite atom sets
`X, Y : Finset A` are total functions, injective functions, surjective functions, partial
functions, and binary relations, together with disjoint-union combinators, canonical inclusion
morphisms of nominal PROPs, simultaneous substitution lemmas, and non-degeneracy witnesses.
All proofs use only standard Lean axioms.

## Main definitions

* `CategoryTheory.NPropObj.finsetUnionEquivSum`: canonical bijection
  `↥(X₁ ∪ X₂) ≃ ↥X₁ ⊕ ↥X₂` for disjoint finite atom sets.
* `CategoryTheory.NPropObj.finsetDisjointUnionFun`,
  `CategoryTheory.NPropObj.finsetDisjointUnionPFun`,
  `CategoryTheory.NPropObj.finsetDisjointUnionRel`: disjoint-union parallel product combinators
  for functions, partial functions, and binary relations on finite atom sets, together with
  `CategoryTheory.NPropObj.pfunComp` and `CategoryTheory.NPropObj.relComp`.
* `CategoryTheory.NPropObj.funNProp`, `CategoryTheory.NPropObj.injNProp`,
  `CategoryTheory.NPropObj.surjNProp`, `CategoryTheory.NPropObj.pfunNProp`,
  `CategoryTheory.NPropObj.relNProp`: canonical nominal PROPs of total functions, injections,
  surjections, partial functions, and relations over an atom type `A`.
* `CategoryTheory.NPropObj.bijToInjNProp`, `CategoryTheory.NPropObj.bijToSurjNProp`,
  `CategoryTheory.NPropObj.injToFunNProp`, `CategoryTheory.NPropObj.surjToFunNProp`,
  `CategoryTheory.NPropObj.funToPFunNProp`, `CategoryTheory.NPropObj.pfunToRelNProp`:
  canonical inclusion morphisms of nominal PROPs.

## Main results

* `CategoryTheory.NPropObj.finsetDisjointUnionFun_comp`,
  `CategoryTheory.NPropObj.finsetDisjointUnionFun_comm`,
  `CategoryTheory.NPropObj.finsetDisjointUnionFun_assoc`,
  `CategoryTheory.NPropObj.finsetDisjointUnionFun_injective`,
  `CategoryTheory.NPropObj.finsetDisjointUnionFun_surjective`: monoidal and preservation
  laws for disjoint-union products of total functions.
* `CategoryTheory.NPropObj.finsetDisjointUnionPFun_comp` and
  `CategoryTheory.NPropObj.finsetDisjointUnionRel_comp`: interchange laws for partial functions
  and binary relations.
* `CategoryTheory.NPropObj.bijToInj_comp_injToFun_eq_bijToSurj_comp_surjToFun`:
  commutativity of the canonical inclusion diamond from `bijNProp` into `funNProp`.
* `CategoryTheory.NPropObj.funNProp_delta_comp`,
  `CategoryTheory.NPropObj.funNProp_tensor_delta_apply_left`,
  `CategoryTheory.NPropObj.funNProp_tensor_delta_apply_right`,
  `CategoryTheory.NPropObj.funNProp_arrowCarrier_supp`: simultaneous singleton substitutions
  and finite support characterization in `funNProp`.
* `CategoryTheory.NPropObj.funNProp_nonempty_hom_empty_singleton`,
  `CategoryTheory.NPropObj.bijNProp_isEmpty_hom_empty_singleton`,
  `CategoryTheory.NPropObj.surjNProp_isEmpty_hom_empty_singleton`,
  `CategoryTheory.NPropObj.pfunNProp_nonempty_hom_singleton_empty`,
  `CategoryTheory.NPropObj.relNProp_nonempty_hom_singleton_empty`: separation witnesses
  distinguishing the canonical skeletons.

## References

* M. Bojańczyk, B. Klin, and S. Lasota, *Automata theory in nominal sets*,
  Logical Methods in Computer Science **10** (2014), no. 3:4,
  doi:10.2168/lmcs-10(3:4)2014.
* Y. Lafont, *Towards an algebraic theory of Boolean circuits*,
  J. Pure Appl. Algebra **184** (2003), 257–310, doi:10.1016/S0022-4049(03)00069-0.
* M. J. Gabbay and A. M. Pitts, *A new approach to abstract syntax involving binders*,
  Proc. 14th IEEE Symposium on Logic in Computer Science (1999), 214–224,
  doi:10.1109/LICS.1999.782617.
* S. Mac Lane, *Categories for the Working Mathematician*, Springer, 1971,
  doi:10.1007/978-1-4612-9839-7.
* B. Fong and D. I. Spivak, *An Invitation to Applied Category Theory*,
  Cambridge University Press, 2019.
-/

universe u

namespace CategoryTheory.NPropObj

open PaperLib
open scoped PaperLib.Nominal

public section

section Combinators

variable {A : Type u} [DecidableEq A]

/-! ### Disjoint-union sum equivalence and transport helpers -/

/-- Canonical bijection `↥(X₁ ∪ X₂) ≃ ↥X₁ ⊕ ↥X₂` for disjoint finite atom sets `X₁` and `X₂`. -/
@[expose]
def finsetUnionEquivSum {X₁ X₂ : Finset A} (hX : Disjoint X₁ X₂) :
    ↥(X₁ ∪ X₂) ≃ ↥X₁ ⊕ ↥X₂ where
  toFun x :=
    if hx : x.1 ∈ X₁ then Sum.inl ⟨x.1, hx⟩
    else Sum.inr ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩
  invFun
    | Sum.inl x₁ => ⟨x₁.1, Finset.mem_union_left X₂ x₁.2⟩
    | Sum.inr x₂ => ⟨x₂.1, Finset.mem_union_right X₁ x₂.2⟩
  left_inv x := by ext; dsimp only; split_ifs <;> rfl
  right_inv
    | Sum.inl x₁ => by simp [x₁.2]
    | Sum.inr x₂ => by simp [Finset.disjoint_right.mp hX x₂.2]

/-- Action of `finsetUnionEquivSum` on an element of the left summand `X₁`. -/
@[simp]
theorem finsetUnionEquivSum_apply_left {X₁ X₂ : Finset A} (hX : Disjoint X₁ X₂)
    {x : ↥(X₁ ∪ X₂)} (hx : x.1 ∈ X₁) : finsetUnionEquivSum hX x = Sum.inl ⟨x.1, hx⟩ := by
  simp [finsetUnionEquivSum, hx]

/-- Action of `finsetUnionEquivSum` on an element of the right summand `X₂`. -/
@[simp]
theorem finsetUnionEquivSum_apply_right {X₁ X₂ : Finset A} (hX : Disjoint X₁ X₂)
    {x : ↥(X₁ ∪ X₂)} (hx : x.1 ∈ X₂) : finsetUnionEquivSum hX x = Sum.inr ⟨x.1, hx⟩ := by
  simp [finsetUnionEquivSum, Finset.disjoint_right.mp hX hx]

/-- Inverse of `finsetUnionEquivSum` on `Sum.inl`. -/
@[simp]
theorem finsetUnionEquivSum_symm_inl {X₁ X₂ : Finset A} (hX : Disjoint X₁ X₂) (x₁ : ↥X₁) :
    (finsetUnionEquivSum hX).symm (Sum.inl x₁) = ⟨x₁.1, Finset.mem_union_left X₂ x₁.2⟩ := rfl

/-- Inverse of `finsetUnionEquivSum` on `Sum.inr`. -/
@[simp]
theorem finsetUnionEquivSum_symm_inr {X₁ X₂ : Finset A} (hX : Disjoint X₁ X₂) (x₂ : ↥X₂) :
    (finsetUnionEquivSum hX).symm (Sum.inr x₂) = ⟨x₂.1, Finset.mem_union_right X₁ x₂.2⟩ := rfl

omit [DecidableEq A] in
private theorem castMor_fun_eq {X X' Y Y' : Finset A} (hX : X = X') (hY : Y = Y')
    (f : ↥X → ↥Y) (f' : ↥X' → ↥Y')
    (h : ∀ (a : A) (ha : a ∈ X) (ha' : a ∈ X'), (f ⟨a, ha⟩).1 = (f' ⟨a, ha'⟩).1) :
    castMor (Hom := fun S T : Finset A ↦ ↥S → ↥T) hX hY f = f' := by
  subst hX; subst hY; funext ⟨a, ha⟩; exact Subtype.ext (h a ha ha)

omit [DecidableEq A] in
private theorem castMor_inj_eq {X X' Y Y' : Finset A} (hX : X = X') (hY : Y = Y')
    (f : { g : ↥X → ↥Y // Function.Injective g })
    (f' : { g : ↥X' → ↥Y' // Function.Injective g })
    (h : castMor (Hom := fun S T : Finset A ↦ ↥S → ↥T) hX hY f.1 = f'.1) :
    castMor (Hom := fun S T : Finset A ↦ { g : ↥S → ↥T // Function.Injective g }) hX hY f = f' := by
  subst hX; subst hY; exact Subtype.ext h

omit [DecidableEq A] in
private theorem castMor_surj_eq {X X' Y Y' : Finset A} (hX : X = X') (hY : Y = Y')
    (f : { g : ↥X → ↥Y // Function.Surjective g })
    (f' : { g : ↥X' → ↥Y' // Function.Surjective g })
    (h : castMor (Hom := fun S T : Finset A ↦ ↥S → ↥T) hX hY f.1 = f'.1) :
    castMor (Hom := fun S T : Finset A ↦ { g : ↥S → ↥T // Function.Surjective g })
      hX hY f = f' := by
  subst hX; subst hY; exact Subtype.ext h

omit [DecidableEq A] in
private theorem castMor_pfun_eq {X X' Y Y' : Finset A} (hX : X = X') (hY : Y = Y')
    (f : ↥X → Option ↥Y) (f' : ↥X' → Option ↥Y')
    (h : ∀ (a : A) (ha : a ∈ X) (ha' : a ∈ X'),
      (f ⟨a, ha⟩).map Subtype.val = (f' ⟨a, ha'⟩).map Subtype.val) :
    castMor (Hom := fun S T : Finset A ↦ ↥S → Option ↥T) hX hY f = f' := by
  subst hX; subst hY; rw [castMor_rfl]; funext ⟨a, ha⟩
  have hval := h a ha ha
  rcases hf : f ⟨a, ha⟩ with _ | y <;> rcases hf' : f' ⟨a, ha⟩ with _ | y' <;>
    rw [hf, hf'] at hval
  · simp at hval
  · simp at hval
  · exact congrArg Option.some (Subtype.ext (Option.some.inj hval))

omit [DecidableEq A] in
private theorem castMor_rel_eq {X X' Y Y' : Finset A} (hX : X = X') (hY : Y = Y')
    (R : ↥X → ↥Y → Prop) (R' : ↥X' → ↥Y' → Prop)
    (h : ∀ (a : A) (ha : a ∈ X) (ha' : a ∈ X') (b : A) (hb : b ∈ Y) (hb' : b ∈ Y'),
      R ⟨a, ha⟩ ⟨b, hb⟩ ↔ R' ⟨a, ha'⟩ ⟨b, hb'⟩) :
    castMor (Hom := fun S T : Finset A ↦ ↥S → ↥T → Prop) hX hY R = R' := by
  subst hX; subst hY; funext ⟨a, ha⟩ ⟨b, hb⟩; exact propext (h a ha ha b hb hb)

/-! ### Disjoint-union combinator for total functions -/

/-- Disjoint-union parallel product of functions `f₁ : ↥X₁ → ↥Y₁` and `f₂ : ↥X₂ → ↥Y₂` on
disjoint finite atom sets. -/
@[expose]
def finsetDisjointUnionFun {X₁ Y₁ X₂ Y₂ : Finset A} (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (f₁ : ↥X₁ → ↥Y₁) (f₂ : ↥X₂ → ↥Y₂) : ↥(X₁ ∪ X₂) → ↥(Y₁ ∪ Y₂) :=
  fun x ↦ (finsetUnionEquivSum hY).symm (Sum.map f₁ f₂ (finsetUnionEquivSum hX x))

/-- Definitional unfolding of `finsetDisjointUnionFun`. -/
theorem finsetDisjointUnionFun_def {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (f₁ : ↥X₁ → ↥Y₁) (f₂ : ↥X₂ → ↥Y₂) :
    finsetDisjointUnionFun hX hY f₁ f₂ =
      fun x ↦ (finsetUnionEquivSum hY).symm (Sum.map f₁ f₂ (finsetUnionEquivSum hX x)) := rfl

/-- Evaluation of `finsetDisjointUnionFun` on the left summand `X₁`. -/
@[simp]
theorem finsetDisjointUnionFun_apply_left {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (f₁ : ↥X₁ → ↥Y₁) (f₂ : ↥X₂ → ↥Y₂)
    {x : ↥(X₁ ∪ X₂)} (hx : x.1 ∈ X₁) :
    finsetDisjointUnionFun hX hY f₁ f₂ x =
      ⟨(f₁ ⟨x.1, hx⟩).1, Finset.mem_union_left Y₂ (f₁ ⟨x.1, hx⟩).2⟩ := by
  simp [finsetDisjointUnionFun, hx]

/-- Evaluation of `finsetDisjointUnionFun` on the right summand `X₂`. -/
@[simp]
theorem finsetDisjointUnionFun_apply_right {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (f₁ : ↥X₁ → ↥Y₁) (f₂ : ↥X₂ → ↥Y₂)
    {x : ↥(X₁ ∪ X₂)} (hx : x.1 ∈ X₂) :
    finsetDisjointUnionFun hX hY f₁ f₂ x =
      ⟨(f₂ ⟨x.1, hx⟩).1, Finset.mem_union_right Y₁ (f₂ ⟨x.1, hx⟩).2⟩ := by
  simp [finsetDisjointUnionFun, hx]

/-- Disjoint union of identity functions is the identity function on the union. -/
@[simp]
theorem finsetDisjointUnionFun_id {X₁ X₂ : Finset A} (hX : Disjoint X₁ X₂) :
    finsetDisjointUnionFun hX hX _root_.id _root_.id = _root_.id := by
  funext x; simp [finsetDisjointUnionFun]

/-- Composition distributes over `finsetDisjointUnionFun`. -/
theorem finsetDisjointUnionFun_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (hZ : Disjoint Z₁ Z₂)
    (f₁ : ↥X₁ → ↥Y₁) (g₁ : ↥Y₁ → ↥Z₁) (f₂ : ↥X₂ → ↥Y₂) (g₂ : ↥Y₂ → ↥Z₂) :
    finsetDisjointUnionFun hY hZ g₁ g₂ ∘ finsetDisjointUnionFun hX hY f₁ f₂ =
      finsetDisjointUnionFun hX hZ (g₁ ∘ f₁) (g₂ ∘ f₂) := by
  funext x
  simp only [Function.comp_apply, finsetDisjointUnionFun, Equiv.apply_symm_apply, Sum.map_map]

/-- Left unit law for `finsetDisjointUnionFun` with the empty atom set. -/
theorem finsetDisjointUnionFun_empty_left {X Y : Finset A} (f : ↥X → ↥Y) :
    castMor (Hom := fun S T : Finset A ↦ ↥S → ↥T)
      (Finset.empty_union X) (Finset.empty_union Y)
      (finsetDisjointUnionFun (Finset.disjoint_empty_left X) (Finset.disjoint_empty_left Y)
        _root_.id f) = f := by
  refine castMor_fun_eq (Finset.empty_union X) (Finset.empty_union Y) _ f fun a _ ha' ↦ ?_
  simp [ha']

/-- Symmetry law for `finsetDisjointUnionFun`. -/
theorem finsetDisjointUnionFun_comm {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (f₁ : ↥X₁ → ↥Y₁) (f₂ : ↥X₂ → ↥Y₂) :
    castMor (Hom := fun S T : Finset A ↦ ↥S → ↥T)
      (Finset.union_comm X₁ X₂) (Finset.union_comm Y₁ Y₂)
      (finsetDisjointUnionFun hX hY f₁ f₂) =
    finsetDisjointUnionFun hX.symm hY.symm f₂ f₁ := by
  refine castMor_fun_eq (Finset.union_comm X₁ X₂) (Finset.union_comm Y₁ Y₂) _ _ fun a ha _ ↦ ?_
  rcases Finset.mem_union.mp ha with ha | ha <;> simp [ha]

/-- Strict associativity law for `finsetDisjointUnionFun`. -/
theorem finsetDisjointUnionFun_assoc {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Finset A}
    (hX₁₂ : Disjoint X₁ X₂) (hX₁₂_₃ : Disjoint (X₁ ∪ X₂) X₃)
    (hX₂₃ : Disjoint X₂ X₃) (hX₁_₂₃ : Disjoint X₁ (X₂ ∪ X₃))
    (hY₁₂ : Disjoint Y₁ Y₂) (hY₁₂_₃ : Disjoint (Y₁ ∪ Y₂) Y₃)
    (hY₂₃ : Disjoint Y₂ Y₃) (hY₁_₂₃ : Disjoint Y₁ (Y₂ ∪ Y₃))
    (f : ↥X₁ → ↥Y₁) (g : ↥X₂ → ↥Y₂) (h : ↥X₃ → ↥Y₃) :
    castMor (Hom := fun S T : Finset A ↦ ↥S → ↥T)
      (Finset.union_assoc X₁ X₂ X₃) (Finset.union_assoc Y₁ Y₂ Y₃)
      (finsetDisjointUnionFun hX₁₂_₃ hY₁₂_₃ (finsetDisjointUnionFun hX₁₂ hY₁₂ f g) h) =
    finsetDisjointUnionFun hX₁_₂₃ hY₁_₂₃ f (finsetDisjointUnionFun hX₂₃ hY₂₃ g h) := by
  refine castMor_fun_eq (Finset.union_assoc X₁ X₂ X₃) (Finset.union_assoc Y₁ Y₂ Y₃) _ _
    fun a ha _ ↦ ?_
  rcases Finset.mem_union.mp ha with ha₁₂ | ha₃
  · rcases Finset.mem_union.mp ha₁₂ with ha₁ | ha₂
    · simp [ha₁, ha₁₂]
    · simp [ha₂, ha₁₂, Finset.mem_union_left X₃ ha₂]
  · simp [ha₃, Finset.mem_union_right X₂ ha₃]

/-- `finsetDisjointUnionFun` agrees with the underlying function of `finsetDisjointUnionEquiv`. -/
theorem finsetDisjointUnionFun_equiv {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (e₁ : ↥X₁ ≃ ↥Y₁) (e₂ : ↥X₂ ≃ ↥Y₂) :
    finsetDisjointUnionFun hX hY e₁ e₂ = ⇑(finsetDisjointUnionEquiv hX hY e₁ e₂) := by
  funext x; rcases Finset.mem_union.mp x.2 with hx | hx <;> simp [hx]

/-- Disjoint union of injective functions is injective. -/
theorem finsetDisjointUnionFun_injective {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) {f₁ : ↥X₁ → ↥Y₁} {f₂ : ↥X₂ → ↥Y₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    Function.Injective (finsetDisjointUnionFun hX hY f₁ f₂) :=
  (finsetUnionEquivSum hY).symm.injective.comp
    ((Sum.map_injective.mpr ⟨hf₁, hf₂⟩).comp (finsetUnionEquivSum hX).injective)

/-- Disjoint union of surjective functions is surjective. -/
theorem finsetDisjointUnionFun_surjective {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) {f₁ : ↥X₁ → ↥Y₁} {f₂ : ↥X₂ → ↥Y₂}
    (hf₁ : Function.Surjective f₁) (hf₂ : Function.Surjective f₂) :
    Function.Surjective (finsetDisjointUnionFun hX hY f₁ f₂) :=
  (finsetUnionEquivSum hY).symm.surjective.comp
    ((Sum.map_surjective.mpr ⟨hf₁, hf₂⟩).comp (finsetUnionEquivSum hX).surjective)

/-! ### Disjoint-union combinator for partial functions -/

omit [DecidableEq A] in
/-- Diagrammatic Kleisli composition of partial functions `↥X → Option ↥Y` and
`↥Y → Option ↥Z`. -/
@[expose]
def pfunComp {X Y Z : Finset A} (f : ↥X → Option ↥Y) (g : ↥Y → Option ↥Z) : ↥X → Option ↥Z :=
  fun x ↦ (f x).bind g

omit [DecidableEq A] in
/-- Definitional unfolding of `pfunComp`. -/
theorem pfunComp_def {X Y Z : Finset A} (f : ↥X → Option ↥Y) (g : ↥Y → Option ↥Z) :
    pfunComp f g = fun x ↦ (f x).bind g := rfl

omit [DecidableEq A] in
/-- Pointwise evaluation of `pfunComp`. -/
@[simp]
theorem pfunComp_apply {X Y Z : Finset A} (f : ↥X → Option ↥Y) (g : ↥Y → Option ↥Z) (x : ↥X) :
    pfunComp f g x = (f x).bind g := rfl

/-- Disjoint-union parallel product of partial functions on disjoint finite atom sets. -/
@[expose]
def finsetDisjointUnionPFun {X₁ Y₁ X₂ Y₂ : Finset A} (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (f₁ : ↥X₁ → Option ↥Y₁) (f₂ : ↥X₂ → Option ↥Y₂) : ↥(X₁ ∪ X₂) → Option ↥(Y₁ ∪ Y₂) :=
  fun x ↦
    match finsetUnionEquivSum hX x with
    | Sum.inl x₁ => (f₁ x₁).map fun y₁ ↦ (finsetUnionEquivSum hY).symm (Sum.inl y₁)
    | Sum.inr x₂ => (f₂ x₂).map fun y₂ ↦ (finsetUnionEquivSum hY).symm (Sum.inr y₂)

/-- Definitional unfolding of `finsetDisjointUnionPFun`. -/
theorem finsetDisjointUnionPFun_def {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (f₁ : ↥X₁ → Option ↥Y₁) (f₂ : ↥X₂ → Option ↥Y₂) :
    finsetDisjointUnionPFun hX hY f₁ f₂ =
      fun x ↦
        match finsetUnionEquivSum hX x with
        | Sum.inl x₁ => (f₁ x₁).map fun y₁ ↦ (finsetUnionEquivSum hY).symm (Sum.inl y₁)
        | Sum.inr x₂ => (f₂ x₂).map fun y₂ ↦ (finsetUnionEquivSum hY).symm (Sum.inr y₂) := rfl

/-- Evaluation of `finsetDisjointUnionPFun` on the left summand `X₁`. -/
@[simp]
theorem finsetDisjointUnionPFun_apply_left {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (f₁ : ↥X₁ → Option ↥Y₁) (f₂ : ↥X₂ → Option ↥Y₂)
    {x : ↥(X₁ ∪ X₂)} (hx : x.1 ∈ X₁) :
    finsetDisjointUnionPFun hX hY f₁ f₂ x =
      (f₁ ⟨x.1, hx⟩).map fun y₁ ↦ ⟨y₁.1, Finset.mem_union_left Y₂ y₁.2⟩ := by
  simp [finsetDisjointUnionPFun, hx]

/-- Evaluation of `finsetDisjointUnionPFun` on the right summand `X₂`. -/
@[simp]
theorem finsetDisjointUnionPFun_apply_right {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (f₁ : ↥X₁ → Option ↥Y₁) (f₂ : ↥X₂ → Option ↥Y₂)
    {x : ↥(X₁ ∪ X₂)} (hx : x.1 ∈ X₂) :
    finsetDisjointUnionPFun hX hY f₁ f₂ x =
      (f₂ ⟨x.1, hx⟩).map fun y₂ ↦ ⟨y₂.1, Finset.mem_union_right Y₁ y₂.2⟩ := by
  simp [finsetDisjointUnionPFun, hx]

/-- Disjoint union of identity partial functions `Option.some` is `Option.some`. -/
@[simp]
theorem finsetDisjointUnionPFun_some {X₁ X₂ : Finset A} (hX : Disjoint X₁ X₂) :
    finsetDisjointUnionPFun hX hX Option.some Option.some = Option.some := by
  funext x; rcases Finset.mem_union.mp x.2 with hx | hx <;> simp [hx]

/-- Kleisli composition distributes over `finsetDisjointUnionPFun`. -/
theorem finsetDisjointUnionPFun_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (hZ : Disjoint Z₁ Z₂)
    (f₁ : ↥X₁ → Option ↥Y₁) (g₁ : ↥Y₁ → Option ↥Z₁)
    (f₂ : ↥X₂ → Option ↥Y₂) (g₂ : ↥Y₂ → Option ↥Z₂) :
    pfunComp (finsetDisjointUnionPFun hX hY f₁ f₂) (finsetDisjointUnionPFun hY hZ g₁ g₂) =
      finsetDisjointUnionPFun hX hZ (pfunComp f₁ g₁) (pfunComp f₂ g₂) := by
  funext x
  rcases Finset.mem_union.mp x.2 with hx₁ | hx₂
  · simp only [pfunComp_apply, finsetDisjointUnionPFun_apply_left hX hY f₁ f₂ hx₁,
      finsetDisjointUnionPFun_apply_left hX hZ _ _ hx₁]
    cases hf : f₁ ⟨x.1, hx₁⟩ with
    | none => rfl
    | some y₁ => simp [y₁.2]
  · simp only [pfunComp_apply, finsetDisjointUnionPFun_apply_right hX hY f₁ f₂ hx₂,
      finsetDisjointUnionPFun_apply_right hX hZ _ _ hx₂]
    cases hf : f₂ ⟨x.1, hx₂⟩ with
    | none => rfl
    | some y₂ => simp [y₂.2]

/-! ### Disjoint-union combinator for binary relations -/

omit [DecidableEq A] in
/-- Diagrammatic relational composition of `R : ↥X → ↥Y → Prop` and `S : ↥Y → ↥Z → Prop`. -/
@[expose]
def relComp {X Y Z : Finset A} (R : ↥X → ↥Y → Prop) (S : ↥Y → ↥Z → Prop) : ↥X → ↥Z → Prop :=
  fun x z ↦ ∃ y : ↥Y, R x y ∧ S y z

omit [DecidableEq A] in
/-- Definitional unfolding of `relComp`. -/
theorem relComp_def {X Y Z : Finset A} (R : ↥X → ↥Y → Prop) (S : ↥Y → ↥Z → Prop) :
    relComp R S = fun x z ↦ ∃ y : ↥Y, R x y ∧ S y z := rfl

omit [DecidableEq A] in
/-- Pointwise characterization of `relComp`. -/
@[simp]
theorem relComp_apply {X Y Z : Finset A} (R : ↥X → ↥Y → Prop) (S : ↥Y → ↥Z → Prop)
    (x : ↥X) (z : ↥Z) : relComp R S x z ↔ ∃ y : ↥Y, R x y ∧ S y z := Iff.rfl

/-- Disjoint-union parallel product of binary relations on disjoint finite atom sets. -/
@[expose]
def finsetDisjointUnionRel {X₁ Y₁ X₂ Y₂ : Finset A} (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (R₁ : ↥X₁ → ↥Y₁ → Prop) (R₂ : ↥X₂ → ↥Y₂ → Prop) : ↥(X₁ ∪ X₂) → ↥(Y₁ ∪ Y₂) → Prop :=
  fun x y ↦
    match finsetUnionEquivSum hX x, finsetUnionEquivSum hY y with
    | Sum.inl x₁, Sum.inl y₁ => R₁ x₁ y₁
    | Sum.inr x₂, Sum.inr y₂ => R₂ x₂ y₂
    | _, _ => False

/-- Definitional unfolding of `finsetDisjointUnionRel`. -/
theorem finsetDisjointUnionRel_def {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (R₁ : ↥X₁ → ↥Y₁ → Prop) (R₂ : ↥X₂ → ↥Y₂ → Prop) :
    finsetDisjointUnionRel hX hY R₁ R₂ =
      fun x y ↦
        match finsetUnionEquivSum hX x, finsetUnionEquivSum hY y with
        | Sum.inl x₁, Sum.inl y₁ => R₁ x₁ y₁
        | Sum.inr x₂, Sum.inr y₂ => R₂ x₂ y₂
        | _, _ => False := rfl

/-- Evaluation of `finsetDisjointUnionRel` when both arguments lie in the left summands. -/
@[simp]
theorem finsetDisjointUnionRel_apply_left_left {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (R₁ : ↥X₁ → ↥Y₁ → Prop) (R₂ : ↥X₂ → ↥Y₂ → Prop)
    {x : ↥(X₁ ∪ X₂)} {y : ↥(Y₁ ∪ Y₂)} (hx : x.1 ∈ X₁) (hy : y.1 ∈ Y₁) :
    finsetDisjointUnionRel hX hY R₁ R₂ x y ↔ R₁ ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
  simp [finsetDisjointUnionRel, hx, hy]

/-- Evaluation of `finsetDisjointUnionRel` when both arguments lie in the right summands. -/
@[simp]
theorem finsetDisjointUnionRel_apply_right_right {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (R₁ : ↥X₁ → ↥Y₁ → Prop) (R₂ : ↥X₂ → ↥Y₂ → Prop)
    {x : ↥(X₁ ∪ X₂)} {y : ↥(Y₁ ∪ Y₂)} (hx : x.1 ∈ X₂) (hy : y.1 ∈ Y₂) :
    finsetDisjointUnionRel hX hY R₁ R₂ x y ↔ R₂ ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
  simp [finsetDisjointUnionRel, hx, hy]

/-- `finsetDisjointUnionRel` never relates a left-summand atom to a right-summand atom. -/
@[simp]
theorem finsetDisjointUnionRel_apply_left_right {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (R₁ : ↥X₁ → ↥Y₁ → Prop) (R₂ : ↥X₂ → ↥Y₂ → Prop)
    {x : ↥(X₁ ∪ X₂)} {y : ↥(Y₁ ∪ Y₂)} (hx : x.1 ∈ X₁) (hy : y.1 ∈ Y₂) :
    ¬ finsetDisjointUnionRel hX hY R₁ R₂ x y := by
  simp [finsetDisjointUnionRel, hx, hy]

/-- `finsetDisjointUnionRel` never relates a right-summand atom to a left-summand atom. -/
@[simp]
theorem finsetDisjointUnionRel_apply_right_left {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (R₁ : ↥X₁ → ↥Y₁ → Prop) (R₂ : ↥X₂ → ↥Y₂ → Prop)
    {x : ↥(X₁ ∪ X₂)} {y : ↥(Y₁ ∪ Y₂)} (hx : x.1 ∈ X₂) (hy : y.1 ∈ Y₁) :
    ¬ finsetDisjointUnionRel hX hY R₁ R₂ x y := by
  simp [finsetDisjointUnionRel, hx, hy]

/-- Disjoint union of equality relations is the equality relation on the union. -/
@[simp]
theorem finsetDisjointUnionRel_eq {X₁ X₂ : Finset A} (hX : Disjoint X₁ X₂) :
    finsetDisjointUnionRel hX hX Eq Eq = Eq := by
  funext x y; apply propext
  rcases Finset.mem_union.mp x.2 with hx₁ | hx₂ <;> rcases Finset.mem_union.mp y.2 with hy₁ | hy₂
  · rw [finsetDisjointUnionRel_apply_left_left hX hX Eq Eq hx₁ hy₁, Subtype.mk.injEq,
      Subtype.ext_iff]
  · have hne : x ≠ y := fun hxy ↦ Finset.disjoint_left.mp hX hx₁ (hxy ▸ hy₂)
    simp [hx₁, hy₂, hne]
  · have hne : x ≠ y := fun hxy ↦ Finset.disjoint_left.mp hX hy₁ (hxy.symm ▸ hx₂)
    simp [hx₂, hy₁, hne]
  · rw [finsetDisjointUnionRel_apply_right_right hX hX Eq Eq hx₂ hy₂, Subtype.mk.injEq,
      Subtype.ext_iff]

private theorem finsetDisjointUnionRel_iff_aux {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (R₁ : ↥X₁ → ↥Y₁ → Prop) (R₂ : ↥X₂ → ↥Y₂ → Prop)
    (x : ↥(X₁ ∪ X₂)) (y : ↥(Y₁ ∪ Y₂)) :
    finsetDisjointUnionRel hX hY R₁ R₂ x y ↔
      (∃ (hx : x.1 ∈ X₁) (hy : y.1 ∈ Y₁), R₁ ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
      (∃ (hx : x.1 ∈ X₂) (hy : y.1 ∈ Y₂), R₂ ⟨x.1, hx⟩ ⟨y.1, hy⟩) := by
  constructor
  · intro h
    rcases Finset.mem_union.mp x.2 with hx | hx <;> rcases Finset.mem_union.mp y.2 with hy | hy
    · exact Or.inl ⟨hx, hy, (finsetDisjointUnionRel_apply_left_left hX hY R₁ R₂ hx hy).mp h⟩
    · exact absurd h (finsetDisjointUnionRel_apply_left_right hX hY R₁ R₂ hx hy)
    · exact absurd h (finsetDisjointUnionRel_apply_right_left hX hY R₁ R₂ hx hy)
    · exact Or.inr ⟨hx, hy, (finsetDisjointUnionRel_apply_right_right hX hY R₁ R₂ hx hy).mp h⟩
  · rintro (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩)
    · exact (finsetDisjointUnionRel_apply_left_left hX hY R₁ R₂ hx hy).mpr h
    · exact (finsetDisjointUnionRel_apply_right_right hX hY R₁ R₂ hx hy).mpr h

/-- Relational composition distributes over `finsetDisjointUnionRel`. -/
theorem finsetDisjointUnionRel_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (hZ : Disjoint Z₁ Z₂)
    (R₁ : ↥X₁ → ↥Y₁ → Prop) (S₁ : ↥Y₁ → ↥Z₁ → Prop)
    (R₂ : ↥X₂ → ↥Y₂ → Prop) (S₂ : ↥Y₂ → ↥Z₂ → Prop) :
    relComp (finsetDisjointUnionRel hX hY R₁ R₂) (finsetDisjointUnionRel hY hZ S₁ S₂) =
      finsetDisjointUnionRel hX hZ (relComp R₁ S₁) (relComp R₂ S₂) := by
  funext x z; apply propext
  simp only [relComp_apply, finsetDisjointUnionRel_iff_aux]
  constructor
  · rintro ⟨y, ⟨hx, hy, hxy⟩ | ⟨hx, hy, hxy⟩, ⟨hy', hz, hyz⟩ | ⟨hy', hz, hyz⟩⟩
    · exact Or.inl ⟨hx, hz, ⟨y.1, hy⟩, hxy, hyz⟩
    · exact absurd hy' (Finset.disjoint_left.mp hY hy)
    · exact absurd hy (Finset.disjoint_left.mp hY hy')
    · exact Or.inr ⟨hx, hz, ⟨y.1, hy⟩, hxy, hyz⟩
  · rintro (⟨hx, hz, y₁, hxy, hyz⟩ | ⟨hx, hz, y₂, hxy, hyz⟩)
    · exact ⟨⟨y₁.1, Finset.mem_union_left Y₂ y₁.2⟩,
        Or.inl ⟨hx, y₁.2, hxy⟩, Or.inl ⟨y₁.2, hz, hyz⟩⟩
    · exact ⟨⟨y₂.1, Finset.mem_union_right Y₁ y₂.2⟩,
        Or.inr ⟨hx, y₂.2, hxy⟩, Or.inr ⟨y₂.2, hz, hyz⟩⟩

end Combinators

/-! ### Canonical nominal PROPs of finite atom sets -/

/-- The canonical nominal PROP of all functions `↥X → ↥Y` between finite atom sets. -/
@[expose]
def funNProp (A : Type u) [DecidableEq A] : NPropObj.{u, u} A where
  Hom X Y := ↥X → ↥Y
  id _ := _root_.id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  tensor hX hY f₁ f₂ := finsetDisjointUnionFun hX hY f₁ f₂
  tensor_id hX := finsetDisjointUnionFun_id hX
  interchange hX hY hZ f₁ g₁ f₂ g₂ := (finsetDisjointUnionFun_comp hX hY hZ f₁ g₁ f₂ g₂).symm
  tensor_empty_left f := finsetDisjointUnionFun_empty_left f
  tensor_comm hX hY f g := finsetDisjointUnionFun_comm hX hY f g
  tensor_assoc hX₁₂ hX₁₂_₃ hX₂₃ hX₁_₂₃ hY₁₂ hY₁₂_₃ hY₂₃ hY₁_₂₃ f g h :=
    finsetDisjointUnionFun_assoc hX₁₂ hX₁₂_₃ hX₂₃ hX₁_₂₃ hY₁₂ hY₁₂_₃ hY₂₃ hY₁_₂₃ f g h
  rename e := ⇑e
  rename_refl _ := rfl
  rename_trans _ _ := rfl
  rename_tensor hX hY e₁ e₂ := finsetDisjointUnionFun_equiv hX hY e₁ e₂

/-- Hom-set unfolding for `funNProp A`. -/
theorem funNProp_hom (A : Type u) [DecidableEq A] (X Y : Finset A) :
    (funNProp A).Hom X Y = (↥X → ↥Y) := rfl

/-- Identity unfolding for `funNProp A`. -/
@[simp]
theorem funNProp_id (A : Type u) [DecidableEq A] (X : Finset A) :
    (funNProp A).id X = _root_.id := rfl

/-- Composition unfolding for `funNProp A`. -/
@[simp]
theorem funNProp_comp (A : Type u) [DecidableEq A] {X Y Z : Finset A}
    (f : (funNProp A).Hom X Y) (g : (funNProp A).Hom Y Z) : (funNProp A).comp f g = g ∘ f := rfl

/-- Tensor unfolding for `funNProp A`. -/
@[simp]
theorem funNProp_tensor (A : Type u) [DecidableEq A] {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (f₁ : (funNProp A).Hom X₁ Y₁) (f₂ : (funNProp A).Hom X₂ Y₂) :
    (funNProp A).tensor hX hY f₁ f₂ = finsetDisjointUnionFun hX hY f₁ f₂ := rfl

/-- Renaming unfolding for `funNProp A`. -/
@[simp]
theorem funNProp_rename (A : Type u) [DecidableEq A] {X Y : Finset A} (e : ↥X ≃ ↥Y) :
    (funNProp A).rename e = ⇑e := rfl

/-- Singleton renaming unfolding for `funNProp A`. -/
@[simp]
theorem funNProp_delta (A : Type u) [DecidableEq A] (a b : A) :
    (funNProp A).delta a b = ⇑(singletonEquiv a b) := rfl

/-- The canonical nominal PROP of injective functions between finite atom sets. -/
@[expose]
def injNProp (A : Type u) [DecidableEq A] : NPropObj.{u, u} A where
  Hom X Y := { f : ↥X → ↥Y // Function.Injective f }
  id _ := ⟨_root_.id, Function.injective_id⟩
  comp f g := ⟨g.1 ∘ f.1, g.2.comp f.2⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  comp_assoc _ _ _ := Subtype.ext rfl
  tensor hX hY f₁ f₂ :=
    ⟨finsetDisjointUnionFun hX hY f₁.1 f₂.1, finsetDisjointUnionFun_injective hX hY f₁.2 f₂.2⟩
  tensor_id hX := Subtype.ext (finsetDisjointUnionFun_id hX)
  interchange hX hY hZ f₁ g₁ f₂ g₂ :=
    Subtype.ext (finsetDisjointUnionFun_comp hX hY hZ f₁.1 g₁.1 f₂.1 g₂.1).symm
  tensor_empty_left f := by exact castMor_inj_eq _ _ _ _ (finsetDisjointUnionFun_empty_left f.1)
  tensor_comm hX hY f g := by
    exact castMor_inj_eq _ _ _ _ (finsetDisjointUnionFun_comm hX hY f.1 g.1)
  tensor_assoc hX₁₂ hX₁₂_₃ hX₂₃ hX₁_₂₃ hY₁₂ hY₁₂_₃ hY₂₃ hY₁_₂₃ f g h := by
    exact castMor_inj_eq _ _ _ _
      (finsetDisjointUnionFun_assoc hX₁₂ hX₁₂_₃ hX₂₃ hX₁_₂₃ hY₁₂ hY₁₂_₃ hY₂₃ hY₁_₂₃ f.1 g.1 h.1)
  rename e := ⟨⇑e, e.injective⟩
  rename_refl _ := Subtype.ext rfl
  rename_trans _ _ := Subtype.ext rfl
  rename_tensor hX hY e₁ e₂ := Subtype.ext (finsetDisjointUnionFun_equiv hX hY e₁ e₂)

/-- Hom-set unfolding for `injNProp A`. -/
theorem injNProp_hom (A : Type u) [DecidableEq A] (X Y : Finset A) :
    (injNProp A).Hom X Y = { f : ↥X → ↥Y // Function.Injective f } := rfl

/-- Underlying function of an identity morphism in `injNProp A`. -/
@[simp]
theorem injNProp_id_val (A : Type u) [DecidableEq A] (X : Finset A) :
    ((injNProp A).id X).1 = _root_.id := rfl

/-- Underlying function of a composite morphism in `injNProp A`. -/
@[simp]
theorem injNProp_comp_val (A : Type u) [DecidableEq A] {X Y Z : Finset A}
    (f : (injNProp A).Hom X Y) (g : (injNProp A).Hom Y Z) :
    ((injNProp A).comp f g).1 = g.1 ∘ f.1 := rfl

/-- Underlying function of a tensor product in `injNProp A`. -/
@[simp]
theorem injNProp_tensor_val (A : Type u) [DecidableEq A] {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (f₁ : (injNProp A).Hom X₁ Y₁) (f₂ : (injNProp A).Hom X₂ Y₂) :
    ((injNProp A).tensor hX hY f₁ f₂).1 = finsetDisjointUnionFun hX hY f₁.1 f₂.1 := rfl

/-- Underlying function of a renaming morphism in `injNProp A`. -/
@[simp]
theorem injNProp_rename_val (A : Type u) [DecidableEq A] {X Y : Finset A} (e : ↥X ≃ ↥Y) :
    ((injNProp A).rename e).1 = ⇑e := rfl

/-- The canonical nominal PROP of surjective functions between finite atom sets. -/
@[expose]
def surjNProp (A : Type u) [DecidableEq A] : NPropObj.{u, u} A where
  Hom X Y := { f : ↥X → ↥Y // Function.Surjective f }
  id _ := ⟨_root_.id, Function.surjective_id⟩
  comp f g := ⟨g.1 ∘ f.1, g.2.comp f.2⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  comp_assoc _ _ _ := Subtype.ext rfl
  tensor hX hY f₁ f₂ :=
    ⟨finsetDisjointUnionFun hX hY f₁.1 f₂.1, finsetDisjointUnionFun_surjective hX hY f₁.2 f₂.2⟩
  tensor_id hX := Subtype.ext (finsetDisjointUnionFun_id hX)
  interchange hX hY hZ f₁ g₁ f₂ g₂ :=
    Subtype.ext (finsetDisjointUnionFun_comp hX hY hZ f₁.1 g₁.1 f₂.1 g₂.1).symm
  tensor_empty_left f := by exact castMor_surj_eq _ _ _ _ (finsetDisjointUnionFun_empty_left f.1)
  tensor_comm hX hY f g := by
    exact castMor_surj_eq _ _ _ _ (finsetDisjointUnionFun_comm hX hY f.1 g.1)
  tensor_assoc hX₁₂ hX₁₂_₃ hX₂₃ hX₁_₂₃ hY₁₂ hY₁₂_₃ hY₂₃ hY₁_₂₃ f g h := by
    exact castMor_surj_eq _ _ _ _
      (finsetDisjointUnionFun_assoc hX₁₂ hX₁₂_₃ hX₂₃ hX₁_₂₃ hY₁₂ hY₁₂_₃ hY₂₃ hY₁_₂₃ f.1 g.1 h.1)
  rename e := ⟨⇑e, e.surjective⟩
  rename_refl _ := Subtype.ext rfl
  rename_trans _ _ := Subtype.ext rfl
  rename_tensor hX hY e₁ e₂ := Subtype.ext (finsetDisjointUnionFun_equiv hX hY e₁ e₂)

/-- Hom-set unfolding for `surjNProp A`. -/
theorem surjNProp_hom (A : Type u) [DecidableEq A] (X Y : Finset A) :
    (surjNProp A).Hom X Y = { f : ↥X → ↥Y // Function.Surjective f } := rfl

/-- Underlying function of an identity morphism in `surjNProp A`. -/
@[simp]
theorem surjNProp_id_val (A : Type u) [DecidableEq A] (X : Finset A) :
    ((surjNProp A).id X).1 = _root_.id := rfl

/-- Underlying function of a composite morphism in `surjNProp A`. -/
@[simp]
theorem surjNProp_comp_val (A : Type u) [DecidableEq A] {X Y Z : Finset A}
    (f : (surjNProp A).Hom X Y) (g : (surjNProp A).Hom Y Z) :
    ((surjNProp A).comp f g).1 = g.1 ∘ f.1 := rfl

/-- Underlying function of a tensor product in `surjNProp A`. -/
@[simp]
theorem surjNProp_tensor_val (A : Type u) [DecidableEq A] {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (f₁ : (surjNProp A).Hom X₁ Y₁) (f₂ : (surjNProp A).Hom X₂ Y₂) :
    ((surjNProp A).tensor hX hY f₁ f₂).1 = finsetDisjointUnionFun hX hY f₁.1 f₂.1 := rfl

/-- Underlying function of a renaming morphism in `surjNProp A`. -/
@[simp]
theorem surjNProp_rename_val (A : Type u) [DecidableEq A] {X Y : Finset A} (e : ↥X ≃ ↥Y) :
    ((surjNProp A).rename e).1 = ⇑e := rfl

/-- The canonical nominal PROP of partial functions `↥X → Option ↥Y` between finite atom sets. -/
@[expose]
def pfunNProp (A : Type u) [DecidableEq A] : NPropObj.{u, u} A where
  Hom X Y := ↥X → Option ↥Y
  id _ := Option.some
  comp f g := pfunComp f g
  id_comp _ := rfl
  comp_id f := by funext x; dsimp only [pfunComp]; cases f x <;> rfl
  comp_assoc f g h := by funext x; exact Option.bind_assoc (f x) g h
  tensor hX hY f₁ f₂ := finsetDisjointUnionPFun hX hY f₁ f₂
  tensor_id hX := finsetDisjointUnionPFun_some hX
  interchange hX hY hZ f₁ g₁ f₂ g₂ := (finsetDisjointUnionPFun_comp hX hY hZ f₁ g₁ f₂ g₂).symm
  tensor_empty_left {X Y} f := by
    refine castMor_pfun_eq (Finset.empty_union X) (Finset.empty_union Y) _ f fun a _ ha' ↦ ?_
    simp [ha', Option.map_map]
  tensor_comm {X₁ Y₁ X₂ Y₂} hX hY f g := by
    refine castMor_pfun_eq (Finset.union_comm X₁ X₂) (Finset.union_comm Y₁ Y₂) _ _ fun a ha _ ↦ ?_
    rcases Finset.mem_union.mp ha with ha | ha <;> simp [ha, Option.map_map]
  tensor_assoc {X₁ Y₁ X₂ Y₂ X₃ Y₃} hX₁₂ hX₁₂_₃ hX₂₃ hX₁_₂₃ hY₁₂ hY₁₂_₃ hY₂₃ hY₁_₂₃ f g h := by
    refine castMor_pfun_eq (Finset.union_assoc X₁ X₂ X₃) (Finset.union_assoc Y₁ Y₂ Y₃) _ _
      fun a ha _ ↦ ?_
    rcases Finset.mem_union.mp ha with ha₁₂ | ha₃
    · rcases Finset.mem_union.mp ha₁₂ with ha₁ | ha₂
      · simp [ha₁, ha₁₂, Option.map_map]
      · simp [ha₂, ha₁₂, Finset.mem_union_left X₃ ha₂, Option.map_map]
    · simp [ha₃, Finset.mem_union_right X₂ ha₃, Option.map_map]
  rename e := fun x ↦ Option.some (e x)
  rename_refl _ := rfl
  rename_trans _ _ := rfl
  rename_tensor {X₁ Y₁ X₂ Y₂} hX hY e₁ e₂ := by
    funext x; rcases Finset.mem_union.mp x.2 with hx | hx <;> simp [hx]

/-- Hom-set unfolding for `pfunNProp A`. -/
theorem pfunNProp_hom (A : Type u) [DecidableEq A] (X Y : Finset A) :
    (pfunNProp A).Hom X Y = (↥X → Option ↥Y) := rfl

/-- Identity unfolding for `pfunNProp A`. -/
@[simp]
theorem pfunNProp_id (A : Type u) [DecidableEq A] (X : Finset A) :
    (pfunNProp A).id X = Option.some := rfl

/-- Composition unfolding for `pfunNProp A`. -/
@[simp]
theorem pfunNProp_comp (A : Type u) [DecidableEq A] {X Y Z : Finset A}
    (f : (pfunNProp A).Hom X Y) (g : (pfunNProp A).Hom Y Z) :
    (pfunNProp A).comp f g = pfunComp f g := rfl

/-- Tensor unfolding for `pfunNProp A`. -/
@[simp]
theorem pfunNProp_tensor (A : Type u) [DecidableEq A] {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (f₁ : (pfunNProp A).Hom X₁ Y₁) (f₂ : (pfunNProp A).Hom X₂ Y₂) :
    (pfunNProp A).tensor hX hY f₁ f₂ = finsetDisjointUnionPFun hX hY f₁ f₂ := rfl

/-- Renaming unfolding for `pfunNProp A`. -/
@[simp]
theorem pfunNProp_rename (A : Type u) [DecidableEq A] {X Y : Finset A} (e : ↥X ≃ ↥Y) :
    (pfunNProp A).rename e = fun x ↦ Option.some (e x) := rfl

/-- The canonical nominal PROP of binary relations `↥X → ↥Y → Prop` between finite atom sets. -/
@[expose]
def relNProp (A : Type u) [DecidableEq A] : NPropObj.{u, u} A where
  Hom X Y := ↥X → ↥Y → Prop
  id _ := Eq
  comp R S := relComp R S
  id_comp R := by
    funext x y; exact propext ⟨fun ⟨_, h, hR⟩ ↦ h ▸ hR, fun hR ↦ ⟨x, rfl, hR⟩⟩
  comp_id R := by
    funext x y; exact propext ⟨fun ⟨_, hR, h⟩ ↦ h ▸ hR, fun hR ↦ ⟨y, hR, rfl⟩⟩
  comp_assoc R S T := by
    funext x w
    exact propext
      ⟨fun ⟨z, ⟨y, hR, hS⟩, hT⟩ ↦ ⟨y, hR, z, hS, hT⟩,
       fun ⟨y, hR, z, hS, hT⟩ ↦ ⟨z, ⟨y, hR, hS⟩, hT⟩⟩
  tensor hX hY R₁ R₂ := finsetDisjointUnionRel hX hY R₁ R₂
  tensor_id hX := finsetDisjointUnionRel_eq hX
  interchange hX hY hZ R₁ S₁ R₂ S₂ := (finsetDisjointUnionRel_comp hX hY hZ R₁ S₁ R₂ S₂).symm
  tensor_empty_left {X Y} R := by
    refine castMor_rel_eq (Finset.empty_union X) (Finset.empty_union Y) _ R fun a _ ha' b _ hb' ↦ ?_
    simp [ha', hb']
  tensor_comm {X₁ Y₁ X₂ Y₂} hX hY R S := by
    refine castMor_rel_eq (Finset.union_comm X₁ X₂) (Finset.union_comm Y₁ Y₂) _ _
      fun a ha _ b hb _ ↦ ?_
    rcases Finset.mem_union.mp ha with ha | ha <;>
      rcases Finset.mem_union.mp hb with hb | hb <;> simp [ha, hb]
  tensor_assoc {X₁ Y₁ X₂ Y₂ X₃ Y₃} hX₁₂ hX₁₂_₃ hX₂₃ hX₁_₂₃ hY₁₂ hY₁₂_₃ hY₂₃ hY₁_₂₃ R S T := by
    refine castMor_rel_eq (Finset.union_assoc X₁ X₂ X₃) (Finset.union_assoc Y₁ Y₂ Y₃) _ _
      fun a ha _ b hb _ ↦ ?_
    simp only [finsetDisjointUnionRel_iff_aux]
    constructor
    · rintro (⟨ha₁₂, hb₁₂, ⟨ha₁, hb₁, hR⟩ | ⟨ha₂, hb₂, hS⟩⟩ | ⟨ha₃, hb₃, hT⟩)
      · exact Or.inl ⟨ha₁, hb₁, hR⟩
      · exact Or.inr ⟨Finset.mem_union_left X₃ ha₂, Finset.mem_union_left Y₃ hb₂,
          Or.inl ⟨ha₂, hb₂, hS⟩⟩
      · exact Or.inr ⟨Finset.mem_union_right X₂ ha₃, Finset.mem_union_right Y₂ hb₃,
          Or.inr ⟨ha₃, hb₃, hT⟩⟩
    · rintro (⟨ha₁, hb₁, hR⟩ | ⟨ha₂₃, hb₂₃, ⟨ha₂, hb₂, hS⟩ | ⟨ha₃, hb₃, hT⟩⟩)
      · exact Or.inl ⟨Finset.mem_union_left X₂ ha₁, Finset.mem_union_left Y₂ hb₁,
          Or.inl ⟨ha₁, hb₁, hR⟩⟩
      · exact Or.inl ⟨Finset.mem_union_right X₁ ha₂, Finset.mem_union_right Y₁ hb₂,
          Or.inr ⟨ha₂, hb₂, hS⟩⟩
      · exact Or.inr ⟨ha₃, hb₃, hT⟩
  rename e := fun x y ↦ e x = y
  rename_refl _ := rfl
  rename_trans e₁ e₂ := by
    funext x z
    exact propext ⟨fun ⟨y, h₁, h₂⟩ ↦ by dsimp at h₁ h₂; subst h₁; exact h₂, fun h ↦ ⟨e₁ x, rfl, h⟩⟩
  rename_tensor {X₁ Y₁ X₂ Y₂} hX hY e₁ e₂ := by
    funext x y; apply propext
    rcases Finset.mem_union.mp x.2 with hx₁ | hx₂ <;> rcases Finset.mem_union.mp y.2 with hy₁ | hy₂
    · rw [finsetDisjointUnionRel_apply_left_left hX hY _ _ hx₁ hy₁,
        finsetDisjointUnionEquiv_apply_left hX hY e₁ e₂ hx₁, Subtype.ext_iff, Subtype.ext_iff]
    · rw [finsetDisjointUnionEquiv_apply_left hX hY e₁ e₂ hx₁]
      simp only [finsetDisjointUnionRel_apply_left_right hX hY _ _ hx₁ hy₂, false_iff]
      intro hxy
      exact Finset.disjoint_left.mp hY (e₁ ⟨x.1, hx₁⟩).2 (congrArg Subtype.val hxy ▸ hy₂)
    · rw [finsetDisjointUnionEquiv_apply_right hX hY e₁ e₂ hx₂]
      simp only [finsetDisjointUnionRel_apply_right_left hX hY _ _ hx₂ hy₁, false_iff]
      intro hxy
      exact Finset.disjoint_left.mp hY hy₁ (congrArg Subtype.val hxy ▸ (e₂ ⟨x.1, hx₂⟩).2)
    · rw [finsetDisjointUnionRel_apply_right_right hX hY _ _ hx₂ hy₂,
        finsetDisjointUnionEquiv_apply_right hX hY e₁ e₂ hx₂, Subtype.ext_iff, Subtype.ext_iff]

/-- Hom-set unfolding for `relNProp A`. -/
theorem relNProp_hom (A : Type u) [DecidableEq A] (X Y : Finset A) :
    (relNProp A).Hom X Y = (↥X → ↥Y → Prop) := rfl

/-- Identity unfolding for `relNProp A`. -/
@[simp]
theorem relNProp_id (A : Type u) [DecidableEq A] (X : Finset A) : (relNProp A).id X = Eq := rfl

/-- Composition unfolding for `relNProp A`. -/
@[simp]
theorem relNProp_comp (A : Type u) [DecidableEq A] {X Y Z : Finset A}
    (R : (relNProp A).Hom X Y) (S : (relNProp A).Hom Y Z) :
    (relNProp A).comp R S = relComp R S := rfl

/-- Tensor unfolding for `relNProp A`. -/
@[simp]
theorem relNProp_tensor (A : Type u) [DecidableEq A] {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (R₁ : (relNProp A).Hom X₁ Y₁) (R₂ : (relNProp A).Hom X₂ Y₂) :
    (relNProp A).tensor hX hY R₁ R₂ = finsetDisjointUnionRel hX hY R₁ R₂ := rfl

/-- Renaming unfolding for `relNProp A`. -/
@[simp]
theorem relNProp_rename (A : Type u) [DecidableEq A] {X Y : Finset A} (e : ↥X ≃ ↥Y) :
    (relNProp A).rename e = fun x y ↦ e x = y := rfl

/-! ### Canonical inclusion morphisms of nominal PROPs -/

/-- Canonical inclusion of finite bijections into finite injections. -/
@[expose]
def bijToInjNProp (A : Type u) [DecidableEq A] : NPropHom (bijNProp A) (injNProp A) where
  map {X Y} e := let e' : ↥X ≃ ↥Y := e; ⟨⇑e', e'.injective⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl
  map_tensor hX hY e₁ e₂ := Subtype.ext (finsetDisjointUnionFun_equiv hX hY e₁ e₂).symm
  map_rename _ := Subtype.ext rfl

/-- Evaluation of `bijToInjNProp`. -/
@[simp]
theorem bijToInjNProp_map (A : Type u) [DecidableEq A] {X Y : Finset A} (e : ↥X ≃ ↥Y) :
    ((bijToInjNProp A).map e).1 = ⇑e := rfl

/-- Canonical inclusion of finite bijections into finite surjections. -/
@[expose]
def bijToSurjNProp (A : Type u) [DecidableEq A] : NPropHom (bijNProp A) (surjNProp A) where
  map {X Y} e := let e' : ↥X ≃ ↥Y := e; ⟨⇑e', e'.surjective⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl
  map_tensor hX hY e₁ e₂ := Subtype.ext (finsetDisjointUnionFun_equiv hX hY e₁ e₂).symm
  map_rename _ := Subtype.ext rfl

/-- Evaluation of `bijToSurjNProp`. -/
@[simp]
theorem bijToSurjNProp_map (A : Type u) [DecidableEq A] {X Y : Finset A} (e : ↥X ≃ ↥Y) :
    ((bijToSurjNProp A).map e).1 = ⇑e := rfl

/-- Canonical inclusion of finite injections into all finite functions. -/
@[expose]
def injToFunNProp (A : Type u) [DecidableEq A] : NPropHom (injNProp A) (funNProp A) where
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl
  map_tensor _ _ _ _ := rfl
  map_rename _ := rfl

/-- Evaluation of `injToFunNProp`. -/
@[simp]
theorem injToFunNProp_map (A : Type u) [DecidableEq A] {X Y : Finset A}
    (f : (injNProp A).Hom X Y) : (injToFunNProp A).map f = f.1 := rfl

/-- Canonical inclusion of finite surjections into all finite functions. -/
@[expose]
def surjToFunNProp (A : Type u) [DecidableEq A] : NPropHom (surjNProp A) (funNProp A) where
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl
  map_tensor _ _ _ _ := rfl
  map_rename _ := rfl

/-- Evaluation of `surjToFunNProp`. -/
@[simp]
theorem surjToFunNProp_map (A : Type u) [DecidableEq A] {X Y : Finset A}
    (f : (surjNProp A).Hom X Y) : (surjToFunNProp A).map f = f.1 := rfl

/-- The inclusion diamond from bijections through injections and surjections into total functions
commutes. -/
theorem bijToInj_comp_injToFun_eq_bijToSurj_comp_surjToFun (A : Type u) [DecidableEq A] :
    NPropHom.comp (bijToInjNProp A) (injToFunNProp A) =
      NPropHom.comp (bijToSurjNProp A) (surjToFunNProp A) := by
  ext X Y e; rfl

/-- Canonical inclusion of total functions into partial functions via `Option.some`. -/
@[expose]
def funToPFunNProp (A : Type u) [DecidableEq A] : NPropHom (funNProp A) (pfunNProp A) where
  map f := fun x ↦ Option.some (f x)
  map_id _ := rfl
  map_comp _ _ := rfl
  map_tensor {X₁ Y₁ X₂ Y₂} hX hY f₁ f₂ := by
    let f₁' : ↥X₁ → ↥Y₁ := f₁
    let f₂' : ↥X₂ → ↥Y₂ := f₂
    change (fun x ↦ Option.some (finsetDisjointUnionFun hX hY f₁' f₂' x)) =
      finsetDisjointUnionPFun hX hY (fun x ↦ Option.some (f₁' x)) (fun x ↦ Option.some (f₂' x))
    funext x; rcases Finset.mem_union.mp x.2 with hx | hx <;> simp [hx]
  map_rename _ := rfl

/-- Evaluation of `funToPFunNProp`. -/
@[simp]
theorem funToPFunNProp_map (A : Type u) [DecidableEq A] {X Y : Finset A}
    (f : (funNProp A).Hom X Y) : (funToPFunNProp A).map f = fun x ↦ Option.some (f x) := rfl

/-- Canonical inclusion of partial functions into binary relations via graph relation
`f x = Option.some y`. -/
@[expose]
def pfunToRelNProp (A : Type u) [DecidableEq A] : NPropHom (pfunNProp A) (relNProp A) where
  map f := fun x y ↦ f x = Option.some y
  map_id _ := by funext x y; exact Option.some.injEq x y
  map_comp {X Y Z} f g := by
    let f' : ↥X → Option ↥Y := f
    let g' : ↥Y → Option ↥Z := g
    change (fun x z ↦ pfunComp f' g' x = Option.some z) =
      relComp (fun x y ↦ f' x = Option.some y) (fun y z ↦ g' y = Option.some z)
    funext x z; apply propext
    simp only [pfunComp_apply, relComp_apply]
    cases hf : f' x with
    | none => simp
    | some y => exact ⟨fun hg ↦ ⟨y, rfl, hg⟩, fun ⟨y', hy', hg⟩ ↦ by cases hy'; exact hg⟩
  map_tensor {X₁ Y₁ X₂ Y₂} hX hY f₁ f₂ := by
    let f₁' : ↥X₁ → Option ↥Y₁ := f₁
    let f₂' : ↥X₂ → Option ↥Y₂ := f₂
    change (fun x y ↦ finsetDisjointUnionPFun hX hY f₁' f₂' x = Option.some y) =
      finsetDisjointUnionRel hX hY (fun x y ↦ f₁' x = Option.some y)
        (fun x y ↦ f₂' x = Option.some y)
    funext x y; apply propext
    rcases Finset.mem_union.mp x.2 with hx₁ | hx₂ <;> rcases Finset.mem_union.mp y.2 with hy₁ | hy₂
    · rw [finsetDisjointUnionPFun_apply_left hX hY f₁' f₂' hx₁,
        finsetDisjointUnionRel_apply_left_left hX hY _ _ hx₁ hy₁]
      cases hf : f₁' ⟨x.1, hx₁⟩ with
      | none => simp
      | some y₁ => simp [Subtype.ext_iff]
    · rw [finsetDisjointUnionPFun_apply_left hX hY f₁' f₂' hx₁]
      simp only [finsetDisjointUnionRel_apply_left_right hX hY _ _ hx₁ hy₂, iff_false]
      cases hf : f₁' ⟨x.1, hx₁⟩ with
      | none => simp
      | some y₁ =>
          intro h
          exact Finset.disjoint_left.mp hY y₁.2 (congrArg Subtype.val (Option.some.inj h) ▸ hy₂)
    · rw [finsetDisjointUnionPFun_apply_right hX hY f₁' f₂' hx₂]
      simp only [finsetDisjointUnionRel_apply_right_left hX hY _ _ hx₂ hy₁, iff_false]
      cases hf : f₂' ⟨x.1, hx₂⟩ with
      | none => simp
      | some y₂ =>
          intro h
          exact Finset.disjoint_left.mp hY hy₁ (congrArg Subtype.val (Option.some.inj h) ▸ y₂.2)
    · rw [finsetDisjointUnionPFun_apply_right hX hY f₁' f₂' hx₂,
        finsetDisjointUnionRel_apply_right_right hX hY _ _ hx₂ hy₂]
      cases hf : f₂' ⟨x.1, hx₂⟩ with
      | none => simp
      | some y₂ => simp [Subtype.ext_iff]
  map_rename e := by funext x y; exact Option.some.injEq (e x) y

/-- Evaluation of `pfunToRelNProp`. -/
@[simp]
theorem pfunToRelNProp_map (A : Type u) [DecidableEq A] {X Y : Finset A}
    (f : (pfunNProp A).Hom X Y) : (pfunToRelNProp A).map f = fun x y ↦ f x = Option.some y := rfl

/-! ### Simultaneous substitution lemmas and non-degeneracy witnesses -/

section SubstitutionAndWitnesses

variable {A : Type u} [DecidableEq A]

/-- Sequential composition of singleton atom renamings in `funNProp A`. -/
theorem funNProp_delta_comp (a b c : A) :
    (funNProp A).comp ((funNProp A).delta a b) ((funNProp A).delta b c) =
      (funNProp A).delta a c :=
  (funNProp A).delta_comp_delta a b c

/-- Evaluation of the parallel substitution `[a ↦ b] ⊎ [c ↦ d]` in `funNProp A` at `a`. -/
theorem funNProp_tensor_delta_apply_left {a b c d : A} (hac : a ≠ c) (hbd : b ≠ d) :
    ((funNProp A).tensor (Finset.disjoint_singleton.mpr hac)
        (Finset.disjoint_singleton.mpr hbd)
        ((funNProp A).delta a b) ((funNProp A).delta c d)
        ⟨a, Finset.mem_union_left {c} (Finset.mem_singleton_self a)⟩).1 = b := by
  rw [funNProp_tensor, funNProp_delta, funNProp_delta,
    finsetDisjointUnionFun_apply_left _ _ _ _ (Finset.mem_singleton_self a)]
  rfl

/-- Evaluation of the parallel substitution `[a ↦ b] ⊎ [c ↦ d]` in `funNProp A` at `c`. -/
theorem funNProp_tensor_delta_apply_right {a b c d : A} (hac : a ≠ c) (hbd : b ≠ d) :
    ((funNProp A).tensor (Finset.disjoint_singleton.mpr hac)
        (Finset.disjoint_singleton.mpr hbd)
        ((funNProp A).delta a b) ((funNProp A).delta c d)
        ⟨c, Finset.mem_union_right {a} (Finset.mem_singleton_self c)⟩).1 = d := by
  rw [funNProp_tensor, funNProp_delta, funNProp_delta,
    finsetDisjointUnionFun_apply_right _ _ _ _ (Finset.mem_singleton_self c)]
  rfl

/-- Over an infinite atom type `A`, the least finite support of any bundled arrow `⟨X, Y, f⟩` in
`funNProp A` is `(X ∪ Y : Set A)`. -/
theorem funNProp_arrowCarrier_supp [Infinite A] (X Y : Finset A) (f : (funNProp A).Hom X Y) :
    Nominal.supp A (⟨X, Y, f⟩ : ArrowCarrier (funNProp A)) = (X ∪ Y : Set A) :=
  (supp_arrowCarrier (funNProp A) ⟨X, Y, f⟩).trans (Finset.coe_union X Y)

/-- The unique empty function witnesses `Nonempty ((funNProp A).Hom ∅ {a})`. -/
theorem funNProp_nonempty_hom_empty_singleton (a : A) : Nonempty ((funNProp A).Hom ∅ {a}) :=
  ⟨fun x ↦ (Finset.notMem_empty x.1 x.2).elim⟩

/-- The unique empty injection witnesses `Nonempty ((injNProp A).Hom ∅ {a})`. -/
theorem injNProp_nonempty_hom_empty_singleton (a : A) : Nonempty ((injNProp A).Hom ∅ {a}) :=
  ⟨⟨fun x ↦ (Finset.notMem_empty x.1 x.2).elim,
    fun x _ _ ↦ (Finset.notMem_empty x.1 x.2).elim⟩⟩

/-- No total function maps `{a}` into `∅` in `funNProp A`. -/
theorem funNProp_isEmpty_hom_singleton_empty (a : A) : IsEmpty ((funNProp A).Hom {a} ∅) :=
  ⟨fun f ↦ Finset.notMem_empty (f ⟨a, Finset.mem_singleton_self a⟩).1
    (f ⟨a, Finset.mem_singleton_self a⟩).2⟩

/-- No bijection exists from `∅` to `{a}` in `bijNProp A`, distinguishing `bijNProp` from
`injNProp` and `funNProp`. -/
theorem bijNProp_isEmpty_hom_empty_singleton (a : A) : IsEmpty ((bijNProp A).Hom ∅ {a}) :=
  ⟨fun e ↦ Finset.notMem_empty ((e : ↥(∅ : Finset A) ≃ ↥({a} : Finset A)).symm
      ⟨a, Finset.mem_singleton_self a⟩).1
    ((e : ↥(∅ : Finset A) ≃ ↥({a} : Finset A)).symm ⟨a, Finset.mem_singleton_self a⟩).2⟩

/-- No surjection exists from `∅` to `{a}` in `surjNProp A`, distinguishing `surjNProp` from
`funNProp`. -/
theorem surjNProp_isEmpty_hom_empty_singleton (a : A) : IsEmpty ((surjNProp A).Hom ∅ {a}) :=
  ⟨fun f ↦ by
    rcases f.2 ⟨a, Finset.mem_singleton_self a⟩ with ⟨x, _⟩
    exact Finset.notMem_empty x.1 x.2⟩

/-- The nowhere-defined partial function witnesses `Nonempty ((pfunNProp A).Hom {a} ∅)`,
distinguishing `pfunNProp` from `funNProp`. -/
theorem pfunNProp_nonempty_hom_singleton_empty (a : A) : Nonempty ((pfunNProp A).Hom {a} ∅) :=
  ⟨fun _ ↦ Option.none⟩

/-- The empty relation witnesses `Nonempty ((relNProp A).Hom {a} ∅)`. -/
theorem relNProp_nonempty_hom_singleton_empty (a : A) : Nonempty ((relNProp A).Hom {a} ∅) :=
  ⟨fun _ _ ↦ False⟩

end SubstitutionAndWitnesses

end

end CategoryTheory.NPropObj
