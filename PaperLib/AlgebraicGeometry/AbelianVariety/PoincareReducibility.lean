/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MultiplicationDegree

import PaperLib.AlgebraicGeometry.AbelianVariety.PoincareReducibilityProof.AlgClosedRetraction
import PaperLib.AlgebraicGeometry.AbelianVariety.PoincareReducibilityProof.FieldDescent
import PaperLib.AlgebraicGeometry.AbelianVariety.PoincareReducibilityProof.ImageComplement
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
import TauCeti.AlgebraicGeometry.IdealSheaf.Section

/-!
# The Poincaré Complete Reducibility Theorem for Abelian Varieties

Every abelian subvariety `ι : B ⟶ A` of an abelian variety `A` over a field `K` admits a
complementary abelian subvariety `j : C ⟶ A` such that the addition homomorphism
`(prod.fst B C ≫ ι) * (prod.snd B C ≫ j) : B.prod C ⟶ A` is an isogeny. By induction on the
dimension `Module.finrank K A.TangentSpace`, it follows that every abelian variety over `K` is
isogenous to a finite product of simple abelian varieties, with tangent dimensions summing to the
dimension of `A`, and that every abelian subvariety admits an up-to-isogeny quotient and
retraction.

This module is organized into three parts:
1. **Product infrastructure and strict dimension drop**: canonical product isomorphisms
   (`prodTrivialLeftIso`, `prodTrivialRightIso`, `prodCommIso`, `prodAssocIso`, `prodCongrIso`),
   closed immersions `prod.isClosedImmersion_inl` and `prod.isClosedImmersion_inr`, stability of
   isogenies and `AreIsogenous` under binary products (`IsIsogeny.prod_left`,
   `IsIsogeny.prod_right`, `AreIsogenous.prod`), finite list products `prodList` with additive
   dimension formulas and associativity (`prodListAppendIso`), the complement predicate
   `HasIsogenyComplement`, strict dimension drop for proper closed abelian subvarieties
   (`finrank_tangentSpace_lt_of_isClosedImmersion_not_isIso`), and the existence of a simple
   abelian subvariety inside every positive-dimensional abelian variety
   (`exists_simple_subvariety_of_dim_ne_zero`).
2. **Poincaré complete reducibility and consequences**: `poincare_complete_reducibility`
   (Poincaré 1884; Weil 1948; Mumford 1970, *Abelian Varieties*, Ch. IV §19 Thm. 1), proved under
   standard Lean axioms by combining transverse slice construction, function-field point trace, and
   Weil
   rational-map extension over `AlgebraicClosure K` (`AlgClosedRetraction`), inseparable-power and
   Galois trace descent to `K` (`FieldDescent`), and scheme-theoretic image complements
   (`ImageComplement`), together with splitting/quotient constructions
   (`HasIsogenyComplement.exists_isogeny_quotient`,
   `exists_isogeny_prod_of_not_isSimple_of_complements`,
   `exists_simple_prodList_areIsogenous_of_complements`) and the bundled theorem
   `poincare_complete_reducibility_consequences` (simple factor decomposition, dimension additivity,
   `IsogenyCategory K` splitting, and up-to-isogeny quotients and retractions).
3. **Base-case witnesses and hypothesis-sharpness counterexamples**: direct proofs of
   `HasIsogenyComplement` for zero-dimensional subvarieties, elliptic curves
   (`W.toAbelianVariety`), and product factor inclusions `prod.inl A B`, together with
   counterexamples showing that dropping `IsClosedImmersion` (the zero endomorphism `1 : E ⟶ E`
   on an elliptic curve) or replacing abelian varieties up to isogeny by finite abelian groups
   (the order-`2` subgroup `{0, 2}` of `ZMod 4`) causes the conclusion to fail.

## Main declarations

* `PaperLib.AlgebraicGeometry.AbelianVariety.prod.isClosedImmersion_inl`,
  `prod.isClosedImmersion_inr`, `prodTrivialLeftIso`, `prodTrivialRightIso`, `prodCommIso`,
  `prodAssocIso`, `prodCongrIso`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.IsIsogeny.prod_left`, `IsIsogeny.prod_right`,
  `AreIsogenous.prod`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.prodList`, `prodList_nil`, `prodList_cons`,
  `dim_prodList`, `finrank_tangentSpace_prodList`, `prodListAppendIso`,
  `AreIsogenous.prodList_append`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.HasIsogenyComplement`, `hasIsogenyComplement_iff`,
  `HasIsogenyComplement.exists_complement_dim_add`, `HasIsogenyComplement.exists_isogeny_quotient`,
  `finrank_tangentSpace_lt_of_isClosedImmersion_not_isIso`,
  `exists_simple_subvariety_of_dim_ne_zero`,
  `exists_isogeny_prod_of_not_isSimple_of_complements`,
  `exists_simple_prodList_areIsogenous_of_complements`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.poincare_complete_reducibility`,
  `poincare_complete_reducibility_consequences`.
* Base-case and sharpness witnesses (under standard Lean axioms):
  `hasIsogenyComplement_of_dim_eq_zero`,
  `hasIsogenyComplement_of_isIso`, `hasIsogenyComplement_of_isSimple`,
  `hasIsogenyComplement_toAbelianVariety`, `hasIsogenyComplement_prod_inl`,
  `not_hasIsogenyComplement_one_of_dim_ne_zero`, `not_hasIsogenyComplement_one_toAbelianVariety`,
  `not_exists_direct_complement_two_zmod_four`.

## References

* H. Poincaré, *Sur la réduction des intégrales abéliennes*, Bull. Soc. Math. France **12** (1884),
  124–143 (`10.24033/bsmf.279`).
* A. Weil, *Variétés abéliennes et courbes algébriques*, Hermann, Paris, 1948.
* D. Mumford, *Abelian Varieties*, Tata Inst. Fund. Res. Stud. Math. **5**, Oxford University
  Press, 1970, Ch. IV, §19, Theorem 1.
* J. S. Milne, *Abelian Varieties*, in *Arithmetic Geometry*, Springer, 1986, §12, Proposition 12.1
  (`10.1007/978-1-4613-8655-1_5`).
* S. Lang, *Abelian Varieties*, Springer, 1983 (`10.1007/978-1-4419-8534-7`).
* C. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Springer, 2004, §5.3
  (`10.1007/978-3-662-06307-1`).
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

noncomputable section

/-! ### Section 1: Finite products, subvariety complements, and strict dimension drop -/

section ProductInfrastructure

variable {K : Type u} [Field K]

namespace prod

/-- The first factor inclusion `prod.inl A B : A ⟶ A.prod B` is a closed immersion of underlying
schemes, since it is a section of the projection `prod.fst A B`. -/
theorem isClosedImmersion_inl (A B : AbelianVariety K) :
    IsClosedImmersion (Hom.toSchemeHom (AbelianVariety.prod.inl A B)) := by
  have hsec : Hom.toSchemeHom (AbelianVariety.prod.inl A B) ≫
      Hom.toSchemeHom (AbelianVariety.prod.fst A B) = 𝟙 A.toScheme := by
    rw [← Hom.toSchemeHom_comp, AbelianVariety.prod.inl_fst, Hom.toSchemeHom_id]
  exact (Hom.toSchemeHom (AbelianVariety.prod.inl A B)).isClosedImmersion_of_comp_eq_id hsec

/-- The second factor inclusion `prod.inr A B : B ⟶ A.prod B` is a closed immersion of underlying
schemes, since it is a section of the projection `prod.snd A B`. -/
theorem isClosedImmersion_inr (A B : AbelianVariety K) :
    IsClosedImmersion (Hom.toSchemeHom (AbelianVariety.prod.inr A B)) := by
  have hsec : Hom.toSchemeHom (AbelianVariety.prod.inr A B) ≫
      Hom.toSchemeHom (AbelianVariety.prod.snd A B) = 𝟙 B.toScheme := by
    rw [← Hom.toSchemeHom_comp, AbelianVariety.prod.inr_snd, Hom.toSchemeHom_id]
  exact (Hom.toSchemeHom (AbelianVariety.prod.inr A B)).isClosedImmersion_of_comp_eq_id hsec

end prod

/-- Canonical isomorphism `(trivial K).prod A ≅ A` projecting onto the second factor. -/
def prodTrivialLeftIso (A : AbelianVariety K) : (trivial K).prod A ≅ A where
  hom := AbelianVariety.prod.snd (trivial K) A
  inv := AbelianVariety.prod.inr (trivial K) A
  hom_inv_id := by
    apply AbelianVariety.prod.hom_ext
    · exact Subsingleton.elim _ _
    · rw [Category.assoc, AbelianVariety.prod.inr_snd, Category.comp_id, Category.id_comp]
  inv_hom_id := AbelianVariety.prod.inr_snd (trivial K) A

@[simp, grind =]
theorem prodTrivialLeftIso_hom (A : AbelianVariety K) :
    (prodTrivialLeftIso A).hom = AbelianVariety.prod.snd (trivial K) A := by
  rw [prodTrivialLeftIso]

@[simp, grind =]
theorem prodTrivialLeftIso_inv (A : AbelianVariety K) :
    (prodTrivialLeftIso A).inv = AbelianVariety.prod.inr (trivial K) A := by
  rw [prodTrivialLeftIso]

/-- Canonical isomorphism `A.prod (trivial K) ≅ A` projecting onto the first factor. -/
def prodTrivialRightIso (A : AbelianVariety K) : A.prod (trivial K) ≅ A where
  hom := AbelianVariety.prod.fst A (trivial K)
  inv := AbelianVariety.prod.inl A (trivial K)
  hom_inv_id := by
    apply AbelianVariety.prod.hom_ext
    · rw [Category.assoc, AbelianVariety.prod.inl_fst, Category.comp_id, Category.id_comp]
    · exact Subsingleton.elim _ _
  inv_hom_id := AbelianVariety.prod.inl_fst A (trivial K)

@[simp, grind =]
theorem prodTrivialRightIso_hom (A : AbelianVariety K) :
    (prodTrivialRightIso A).hom = AbelianVariety.prod.fst A (trivial K) := by
  rw [prodTrivialRightIso]

@[simp, grind =]
theorem prodTrivialRightIso_inv (A : AbelianVariety K) :
    (prodTrivialRightIso A).inv = AbelianVariety.prod.inl A (trivial K) := by
  rw [prodTrivialRightIso]

/-- Canonical symmetry isomorphism `A.prod B ≅ B.prod A` swapping the two factors. -/
def prodCommIso (A B : AbelianVariety K) : A.prod B ≅ B.prod A where
  hom := AbelianVariety.prod.lift (AbelianVariety.prod.snd A B) (AbelianVariety.prod.fst A B)
  inv := AbelianVariety.prod.lift (AbelianVariety.prod.snd B A) (AbelianVariety.prod.fst B A)
  hom_inv_id := by
    apply AbelianVariety.prod.hom_ext <;> simp
  inv_hom_id := by
    apply AbelianVariety.prod.hom_ext <;> simp

@[simp, grind =]
theorem prodCommIso_hom (A B : AbelianVariety K) :
    (prodCommIso A B).hom =
      AbelianVariety.prod.lift (AbelianVariety.prod.snd A B) (AbelianVariety.prod.fst A B) := by
  rw [prodCommIso]

@[simp, grind =]
theorem prodCommIso_inv (A B : AbelianVariety K) :
    (prodCommIso A B).inv =
      AbelianVariety.prod.lift (AbelianVariety.prod.snd B A) (AbelianVariety.prod.fst B A) := by
  rw [prodCommIso]

/-- Canonical associativity isomorphism `(A.prod B).prod C ≅ A.prod (B.prod C)`. -/
def prodAssocIso (A B C : AbelianVariety K) : (A.prod B).prod C ≅ A.prod (B.prod C) where
  hom := AbelianVariety.prod.lift
    (AbelianVariety.prod.fst (A.prod B) C ≫ AbelianVariety.prod.fst A B)
    (AbelianVariety.prod.lift
      (AbelianVariety.prod.fst (A.prod B) C ≫ AbelianVariety.prod.snd A B)
      (AbelianVariety.prod.snd (A.prod B) C))
  inv := AbelianVariety.prod.lift
    (AbelianVariety.prod.lift
      (AbelianVariety.prod.fst A (B.prod C))
      (AbelianVariety.prod.snd A (B.prod C) ≫ AbelianVariety.prod.fst B C))
    (AbelianVariety.prod.snd A (B.prod C) ≫ AbelianVariety.prod.snd B C)
  hom_inv_id := by
    apply AbelianVariety.prod.hom_ext
    · apply AbelianVariety.prod.hom_ext <;> simp [← Category.assoc]
    · simp [← Category.assoc]
  inv_hom_id := by
    apply AbelianVariety.prod.hom_ext
    · simp [← Category.assoc]
    · apply AbelianVariety.prod.hom_ext <;> simp [← Category.assoc]

@[simp, grind =]
theorem prodAssocIso_hom (A B C : AbelianVariety K) :
    (prodAssocIso A B C).hom =
      AbelianVariety.prod.lift
        (AbelianVariety.prod.fst (A.prod B) C ≫ AbelianVariety.prod.fst A B)
        (AbelianVariety.prod.lift
          (AbelianVariety.prod.fst (A.prod B) C ≫ AbelianVariety.prod.snd A B)
          (AbelianVariety.prod.snd (A.prod B) C)) := by
  rw [prodAssocIso]

@[simp, grind =]
theorem prodAssocIso_inv (A B C : AbelianVariety K) :
    (prodAssocIso A B C).inv =
      AbelianVariety.prod.lift
        (AbelianVariety.prod.lift
          (AbelianVariety.prod.fst A (B.prod C))
          (AbelianVariety.prod.snd A (B.prod C) ≫ AbelianVariety.prod.fst B C))
        (AbelianVariety.prod.snd A (B.prod C) ≫ AbelianVariety.prod.snd B C) := by
  rw [prodAssocIso]

/-- Congruence isomorphism `A₁.prod A₂ ≅ B₁.prod B₂` induced by isomorphisms `A₁ ≅ B₁` and
`A₂ ≅ B₂`. -/
def prodCongrIso {A₁ A₂ B₁ B₂ : AbelianVariety K} (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) :
    A₁.prod A₂ ≅ B₁.prod B₂ where
  hom := prod.map e₁.hom e₂.hom
  inv := prod.map e₁.inv e₂.inv
  hom_inv_id := by rw [prod.map_comp, e₁.hom_inv_id, e₂.hom_inv_id, prod.map_id]
  inv_hom_id := by rw [prod.map_comp, e₁.inv_hom_id, e₂.inv_hom_id, prod.map_id]

@[simp, grind =]
theorem prodCongrIso_hom {A₁ A₂ B₁ B₂ : AbelianVariety K} (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) :
    (prodCongrIso e₁ e₂).hom = prod.map e₁.hom e₂.hom := by
  rw [prodCongrIso]

@[simp, grind =]
theorem prodCongrIso_inv {A₁ A₂ B₁ B₂ : AbelianVariety K} (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) :
    (prodCongrIso e₁ e₂).inv = prod.map e₁.inv e₂.inv := by
  rw [prodCongrIso]

/-- Taking the product of an isogeny on the left with the identity on `C` yields an isogeny. -/
theorem IsIsogeny.prod_left {A B : AbelianVariety K} {f : A ⟶ B} (hf : IsIsogeny f)
    (C : AbelianVariety K) : IsIsogeny (prod.map f (𝟙 C)) :=
  prodMap_isIsogeny hf (isIsogeny_id C)

/-- Taking the product of the identity on `A` with an isogeny on the right yields an isogeny. -/
theorem IsIsogeny.prod_right (A : AbelianVariety K) {B C : AbelianVariety K} {g : B ⟶ C}
    (hg : IsIsogeny g) : IsIsogeny (prod.map (𝟙 A) g) :=
  prodMap_isIsogeny (isIsogeny_id A) hg

/-- Binary products preserve the isogeny relation `AreIsogenous`. -/
theorem AreIsogenous.prod {A₁ A₂ B₁ B₂ : AbelianVariety K}
    (h₁ : AreIsogenous A₁ B₁) (h₂ : AreIsogenous A₂ B₂) :
    AreIsogenous (A₁.prod A₂) (B₁.prod B₂) := by
  rw [areIsogenous_iff] at h₁ h₂ ⊢
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨prod.map f g, prodMap_isIsogeny hf hg⟩

/-- The finite right-associated product of a list of abelian varieties over `K`, sending `[]` to
`trivial K` and `A :: L` to `A.prod (prodList L)`. -/
@[expose]
def prodList : List (AbelianVariety K) → AbelianVariety K
  | [] => trivial K
  | A :: L => A.prod (prodList L)

@[simp, grind =]
theorem prodList_nil : prodList ([] : List (AbelianVariety K)) = trivial K := by
  rw [prodList]

@[simp, grind =]
theorem prodList_cons (A : AbelianVariety K) (L : List (AbelianVariety K)) :
    prodList (A :: L) = A.prod (prodList L) := by
  rw [prodList]

/-- The topological Krull dimension of `prodList L` equals the sum of the dimensions of its
factors. -/
theorem dim_prodList (L : List (AbelianVariety K)) :
    (prodList L).dim = (L.map (fun A ↦ A.dim)).sum := by
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [prodList_cons, dim_prod, ih, List.map_cons, List.sum_cons]

private lemma finrank_tangentSpace_trivial_eq :
    Module.finrank K (trivial K).TangentSpace = 0 := by
  have h : (Module.finrank K (trivial K).TangentSpace : WithBot ℕ∞) = (0 : WithBot ℕ∞) := by
    rw [finrank_tangentSpace_eq_dim, dim_trivial]
  exact_mod_cast h

/-- The tangent space dimension of `prodList L` equals the sum of the tangent space dimensions of
its factors. -/
theorem finrank_tangentSpace_prodList (L : List (AbelianVariety K)) :
    Module.finrank K (prodList L).TangentSpace =
      (L.map (fun A ↦ Module.finrank K A.TangentSpace)).sum := by
  induction L with
  | nil =>
    rw [prodList_nil, finrank_tangentSpace_trivial_eq, List.map_nil, List.sum_nil]
  | cons A L ih =>
    rw [prodList_cons, finrank_tangentSpace_prod, ih, List.map_cons, List.sum_cons]

/-- Canonical isomorphism `prodList (L₁ ++ L₂) ≅ (prodList L₁).prod (prodList L₂)` splitting a
concatenated list product into a binary product. -/
def prodListAppendIso :
    ∀ (L₁ L₂ : List (AbelianVariety K)), prodList (L₁ ++ L₂) ≅ (prodList L₁).prod (prodList L₂)
  | [], L₂ => (prodTrivialLeftIso (prodList L₂)).symm
  | A :: L₁, L₂ =>
    (prodCongrIso (Iso.refl A) (prodListAppendIso L₁ L₂)).trans
      (prodAssocIso A (prodList L₁) (prodList L₂)).symm

@[simp, grind =]
theorem prodListAppendIso_nil (L₂ : List (AbelianVariety K)) :
    prodListAppendIso [] L₂ = (prodTrivialLeftIso (prodList L₂)).symm := by
  rw [prodListAppendIso]

@[simp, grind =]
theorem prodListAppendIso_cons (A : AbelianVariety K) (L₁ L₂ : List (AbelianVariety K)) :
    prodListAppendIso (A :: L₁) L₂ =
      (prodCongrIso (Iso.refl A) (prodListAppendIso L₁ L₂)).trans
        (prodAssocIso A (prodList L₁) (prodList L₂)).symm := by
  rw [prodListAppendIso]
  rfl

/-- Concatenation of list products respects `AreIsogenous`: if `prodList L₁` is isogenous to `B`
and `prodList L₂` is isogenous to `C`, then `prodList (L₁ ++ L₂)` is isogenous to `B.prod C`. -/
theorem AreIsogenous.prodList_append {L₁ L₂ : List (AbelianVariety K)} {B C : AbelianVariety K}
    (h₁ : AreIsogenous (prodList L₁) B) (h₂ : AreIsogenous (prodList L₂) C) :
    AreIsogenous (prodList (L₁ ++ L₂)) (B.prod C) :=
  (AreIsogenous.of_iso (prodListAppendIso L₁ L₂)).trans (h₁.prod h₂)

end ProductInfrastructure

section SubvarietyComplementAndDimensionDrop

variable {K : Type u} [Field K]

/-- An abelian subvariety `ι : B ⟶ A` **admits an isogeny complement** if there exists an abelian
variety `C` and a closed immersion homomorphism `j : C ⟶ A` such that the addition homomorphism
`(prod.fst B C ≫ ι) * (prod.snd B C ≫ j) : B.prod C ⟶ A` is an isogeny. -/
def HasIsogenyComplement {A B : AbelianVariety K} (ι : B ⟶ A) : Prop :=
  ∃ (C : AbelianVariety K) (j : C ⟶ A),
    IsClosedImmersion (Hom.toSchemeHom j) ∧
      IsIsogeny ((AbelianVariety.prod.fst B C ≫ ι) * (AbelianVariety.prod.snd B C ≫ j))

/-- Characterization of `HasIsogenyComplement ι` in terms of an addition isogeny `B × C ⟶ A`. -/
@[grind =]
theorem hasIsogenyComplement_iff {A B : AbelianVariety K} (ι : B ⟶ A) :
    HasIsogenyComplement ι ↔
      ∃ (C : AbelianVariety K) (j : C ⟶ A),
        IsClosedImmersion (Hom.toSchemeHom j) ∧
          IsIsogeny ((AbelianVariety.prod.fst B C ≫ ι) * (AbelianVariety.prod.snd B C ≫ j)) :=
  Iff.rfl

/-- An isogeny complement of `ι : B ⟶ A` yields a complementary abelian subvariety `j : C ⟶ A`
whose tangent dimension sums with that of `B` to `Module.finrank K A.TangentSpace`, together with
an isogeny `B.prod C ⟶ A` and an isomorphism `(toIsogenyCategory K).obj (B.prod C) ≅
(toIsogenyCategory K).obj A`. -/
theorem HasIsogenyComplement.exists_complement_dim_add {A B : AbelianVariety K} {ι : B ⟶ A}
    (h : HasIsogenyComplement ι) :
    ∃ (C : AbelianVariety K) (j : C ⟶ A),
      IsClosedImmersion (Hom.toSchemeHom j) ∧
      Module.finrank K B.TangentSpace + Module.finrank K C.TangentSpace =
        Module.finrank K A.TangentSpace ∧
      AreIsogenous (B.prod C) A ∧
      Nonempty ((toIsogenyCategory K).obj (B.prod C) ≅ (toIsogenyCategory K).obj A) := by
  obtain ⟨C, j, hj, hφ⟩ := h
  have hfin : Module.finrank K B.TangentSpace + Module.finrank K C.TangentSpace =
      Module.finrank K A.TangentSpace := by
    rw [← finrank_tangentSpace_prod B C]
    exact IsIsogeny.finrank_tangentSpace_eq hφ
  have hisog : AreIsogenous (B.prod C) A :=
    (areIsogenous_iff (B.prod C) A).mpr
      ⟨(AbelianVariety.prod.fst B C ≫ ι) * (AbelianVariety.prod.snd B C ≫ j), hφ⟩
  exact ⟨C, j, hj, hfin, hisog, hisog.nonempty_isogenyCategory_iso⟩

/-- A homomorphism of abelian varieties whose underlying scheme morphism is an isomorphism is itself
an isomorphism in `AbelianVariety K`. -/
private lemma isIso_of_isIso_toSchemeHom {A B : AbelianVariety K} (f : A ⟶ B)
    [IsIso (Hom.toSchemeHom f)] : IsIso f := by
  let gOver : B.toOver ⟶ A.toOver :=
    Over.homMk (inv (Hom.toSchemeHom f)) (by
      rw [IsIso.inv_comp_eq, Hom.toSchemeHom_comp_hom])
  have hfgOver : Hom.toOverHom f ≫ gOver = 𝟙 A.toOver :=
    Over.OverMorphism.ext (IsIso.hom_inv_id (Hom.toSchemeHom f))
  have hgfOver : gOver ≫ Hom.toOverHom f = 𝟙 B.toOver :=
    Over.OverMorphism.ext (IsIso.inv_hom_id (Hom.toSchemeHom f))
  have hgOne : MonObj.one ≫ gOver = MonObj.one := by
    rw [← Hom.one_hom f, Category.assoc, hfgOver, Category.comp_id]
  let g : B ⟶ A := (Hom.equivPointed B A).symm ⟨gOver, hgOne⟩
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply Hom.toOverHom_injective
    rw [Hom.toOverHom_comp, Hom.toOverHom_id, Hom.toOverHom_equivPointed_symm_apply]
    exact hfgOver
  · apply Hom.toOverHom_injective
    rw [Hom.toOverHom_comp, Hom.toOverHom_id, Hom.toOverHom_equivPointed_symm_apply]
    exact hgfOver

/-- **Strict dimension drop for proper abelian subvarieties:** if `ι : B ⟶ A` is a closed
immersion of abelian varieties that is not an isomorphism, then
`Module.finrank K B.TangentSpace < Module.finrank K A.TangentSpace`. -/
theorem finrank_tangentSpace_lt_of_isClosedImmersion_not_isIso {A B : AbelianVariety K}
    (ι : B ⟶ A) (hι : IsClosedImmersion (Hom.toSchemeHom ι)) (hnot : ¬ IsIso ι) :
    Module.finrank K B.TangentSpace < Module.finrank K A.TangentSpace := by
  have hle_dim : B.dim ≤ A.dim :=
    hι.isClosedEmbedding.isInducing.topologicalKrullDim_le
  rw [← finrank_tangentSpace_eq_dim B, ← finrank_tangentSpace_eq_dim A] at hle_dim
  have hle : Module.finrank K B.TangentSpace ≤ Module.finrank K A.TangentSpace := by
    exact_mod_cast hle_dim
  refine lt_of_le_of_ne hle fun heq ↦ hnot ?_
  have hdim_eq : topologicalKrullDim B.toScheme = topologicalKrullDim A.toScheme := by
    change B.dim = A.dim
    rw [← finrank_tangentSpace_eq_dim B, ← finrank_tangentSpace_eq_dim A, heq]
  have hfin_dim : topologicalKrullDim A.toScheme ≠ ⊤ := dim_ne_top A
  have : IsClosedImmersion (Hom.toSchemeHom ι) := hι
  have : Surjective (Hom.toSchemeHom ι) :=
    surjective_of_isFinite_of_topologicalKrullDim_eq (Hom.toSchemeHom ι) hfin_dim hdim_eq
  have : IsIso (Hom.toSchemeHom ι) :=
    isIso_of_isClosedImmersion_of_surjective (Hom.toSchemeHom ι)
  exact isIso_of_isIso_toSchemeHom ι

/-- **Under standard Lean axioms, existence of simple subvarieties:** every positive-dimensional
abelian variety `A`
over a field `K` contains a simple abelian subvariety `ι : S ⟶ A`, proved by strong induction on
`Module.finrank K A.TangentSpace`. -/
theorem exists_simple_subvariety_of_dim_ne_zero {A : AbelianVariety K} (hA : A.dim ≠ 0) :
    ∃ (S : AbelianVariety K) (ι : S ⟶ A),
      IsSimple S ∧ IsClosedImmersion (Hom.toSchemeHom ι) := by
  suffices hmain : ∀ n (X : AbelianVariety K),
      Module.finrank K X.TangentSpace = n → X.dim ≠ 0 →
      ∃ (S : AbelianVariety K) (ι : S ⟶ X),
        IsSimple S ∧ IsClosedImmersion (Hom.toSchemeHom ι) from
    hmain (Module.finrank K A.TangentSpace) A rfl hA
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X hn hX
    by_cases hSimple : IsSimple X
    · refine ⟨X, 𝟙 X, hSimple, ?_⟩
      rw [Hom.toSchemeHom_id]
      infer_instance
    · rw [isSimple_iff] at hSimple
      push Not at hSimple
      obtain ⟨B, f, hf, hB0, hnotIso⟩ := hSimple hX
      have hlt : Module.finrank K B.TangentSpace < n := by
        rw [← hn]
        exact finrank_tangentSpace_lt_of_isClosedImmersion_not_isIso f hf hnotIso
      obtain ⟨S, g, hS, hg⟩ := ih (Module.finrank K B.TangentSpace) hlt B rfl hB0
      refine ⟨S, g ≫ f, hS, ?_⟩
      rw [Hom.toSchemeHom_comp]
      have : IsClosedImmersion (Hom.toSchemeHom g) := hg
      have : IsClosedImmersion (Hom.toSchemeHom f) := hf
      infer_instance

end SubvarietyComplementAndDimensionDrop

/-! ### Section 2: The Poincaré complete reducibility theorem -/

section PoincareReducibility

/-- **The Poincaré complete reducibility theorem** (Poincaré 1884; Weil 1948, *Variétés Abéliennes
et Courbes Algébriques*; Mumford 1970, *Abelian Varieties*, Ch. IV §19 Thm. 1): every abelian
subvariety `ι : B ⟶ A` of an abelian variety `A` over a field `K` admits a complementary abelian
subvariety `j : C ⟶ A` such that `(prod.fst B C ≫ ι) * (prod.snd B C ≫ j) : B.prod C ⟶ A` is an
isogeny. -/
theorem poincare_complete_reducibility {K : Type u} [Field K]
    {A B : AbelianVariety K} (ι : B ⟶ A)
    (hι : IsClosedImmersion (Hom.toSchemeHom ι)) :
    HasIsogenyComplement ι := by
  have hci_bar : IsClosedImmersion (Hom.toSchemeHom (Hom.baseChange ι (AlgebraicClosure K))) :=
    isClosedImmersion_baseChange (AlgebraicClosure K) ι hι
  obtain ⟨r_bar, m, hm, hr_bar⟩ :=
    exists_retraction_of_isAlgClosed (Hom.baseChange ι (AlgebraicClosure K)) hci_bar
  obtain ⟨r, M, hM, hιr⟩ := exists_retraction_of_algebraicClosure ι hm r_bar hr_bar
  exact exists_isogenyComplement_of_comp_eq_mulBy ι hι r hM hιr

private lemma mulBy_comp_natural {K : Type u} [Field K] {A B : AbelianVariety K}
    (f : A ⟶ B) (n : ℤ) : mulBy A n ≫ f = f ≫ mulBy B n := by
  rw [mulBy_eq_zpow, mulBy_eq_zpow, Hom.zpow_comp, Hom.comp_zpow, Category.id_comp,
    Category.comp_id]

/-- **Under standard Lean axioms, isogeny quotient and splitting retraction from an isogeny
complement:** whenever
`ι : B ⟶ A` admits an isogeny complement (`HasIsogenyComplement ι`), there exist a complementary
abelian subvariety `j : C ⟶ A`, an isogeny quotient `π : A ⟶ C`, an up-to-isogeny retraction
`r : A ⟶ B`, and a positive integer `d > 0` satisfying `ι ≫ π = 1`, `j ≫ r = 1`,
`j ≫ π = mulBy C d`, `ι ≫ r = mulBy B d`, `(r ≫ ι) * (π ≫ j) = mulBy A d`, and
`Module.finrank K B.TangentSpace + Module.finrank K C.TangentSpace =
Module.finrank K A.TangentSpace`. -/
theorem HasIsogenyComplement.exists_isogeny_quotient {K : Type u} [Field K]
    {A B : AbelianVariety K} {ι : B ⟶ A} (h : HasIsogenyComplement ι) :
    ∃ (C : AbelianVariety K) (π : A ⟶ C) (r : A ⟶ B) (j : C ⟶ A) (d : ℕ),
      0 < d ∧
      IsClosedImmersion (Hom.toSchemeHom j) ∧
      ι ≫ π = 1 ∧
      j ≫ r = 1 ∧
      j ≫ π = mulBy C d ∧
      ι ≫ r = mulBy B d ∧
      (r ≫ ι) * (π ≫ j) = mulBy A d ∧
      Module.finrank K B.TangentSpace + Module.finrank K C.TangentSpace =
        Module.finrank K A.TangentSpace := by
  obtain ⟨C, j, hj, hφ⟩ := h
  set φ : B.prod C ⟶ A := (AbelianVariety.prod.fst B C ≫ ι) * (AbelianVariety.prod.snd B C ≫ j)
  let π : A ⟶ C := IsIsogeny.dual hφ ≫ AbelianVariety.prod.snd B C
  let r : A ⟶ B := IsIsogeny.dual hφ ≫ AbelianVariety.prod.fst B C
  have hinl : AbelianVariety.prod.inl B C ≫ φ = ι := by
    simp only [φ, Hom.comp_mul, ← Category.assoc, AbelianVariety.prod.inl_fst,
      AbelianVariety.prod.inl_snd, Category.id_comp, Hom.one_comp, mul_one]
  have hinr : AbelianVariety.prod.inr B C ≫ φ = j := by
    simp only [φ, Hom.comp_mul, ← Category.assoc, AbelianVariety.prod.inr_fst,
      AbelianVariety.prod.inr_snd, Category.id_comp, Hom.one_comp, one_mul]
  refine ⟨C, π, r, j, degree φ, IsIsogeny.degree_pos hφ, hj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      ι ≫ π =
          (AbelianVariety.prod.inl B C ≫ φ) ≫
            IsIsogeny.dual hφ ≫ AbelianVariety.prod.snd B C := by
        rw [hinl]
      _ = AbelianVariety.prod.inl B C ≫ (φ ≫ IsIsogeny.dual hφ) ≫ AbelianVariety.prod.snd B C := by
        simp only [Category.assoc]
      _ = AbelianVariety.prod.inl B C ≫
            mulBy (B.prod C) (degree φ) ≫ AbelianVariety.prod.snd B C := by
        rw [IsIsogeny.comp_dual]
      _ = AbelianVariety.prod.inl B C ≫ AbelianVariety.prod.snd B C ≫ mulBy C (degree φ) := by
        rw [mulBy_comp_natural (AbelianVariety.prod.snd B C)]
      _ = 1 := by rw [← Category.assoc, AbelianVariety.prod.inl_snd, Hom.one_comp]
  · calc
      j ≫ r =
          (AbelianVariety.prod.inr B C ≫ φ) ≫
            IsIsogeny.dual hφ ≫ AbelianVariety.prod.fst B C := by
        rw [hinr]
      _ = AbelianVariety.prod.inr B C ≫ (φ ≫ IsIsogeny.dual hφ) ≫ AbelianVariety.prod.fst B C := by
        simp only [Category.assoc]
      _ = AbelianVariety.prod.inr B C ≫
            mulBy (B.prod C) (degree φ) ≫ AbelianVariety.prod.fst B C := by
        rw [IsIsogeny.comp_dual]
      _ = AbelianVariety.prod.inr B C ≫ AbelianVariety.prod.fst B C ≫ mulBy B (degree φ) := by
        rw [mulBy_comp_natural (AbelianVariety.prod.fst B C)]
      _ = 1 := by rw [← Category.assoc, AbelianVariety.prod.inr_fst, Hom.one_comp]
  · calc
      j ≫ π =
          (AbelianVariety.prod.inr B C ≫ φ) ≫
            IsIsogeny.dual hφ ≫ AbelianVariety.prod.snd B C := by
        rw [hinr]
      _ = AbelianVariety.prod.inr B C ≫ (φ ≫ IsIsogeny.dual hφ) ≫ AbelianVariety.prod.snd B C := by
        simp only [Category.assoc]
      _ = AbelianVariety.prod.inr B C ≫
            mulBy (B.prod C) (degree φ) ≫ AbelianVariety.prod.snd B C := by
        rw [IsIsogeny.comp_dual]
      _ = AbelianVariety.prod.inr B C ≫ AbelianVariety.prod.snd B C ≫ mulBy C (degree φ) := by
        rw [mulBy_comp_natural (AbelianVariety.prod.snd B C)]
      _ = mulBy C (degree φ) := by
        rw [← Category.assoc, AbelianVariety.prod.inr_snd, Category.id_comp]
  · calc
      ι ≫ r =
          (AbelianVariety.prod.inl B C ≫ φ) ≫
            IsIsogeny.dual hφ ≫ AbelianVariety.prod.fst B C := by
        rw [hinl]
      _ = AbelianVariety.prod.inl B C ≫ (φ ≫ IsIsogeny.dual hφ) ≫ AbelianVariety.prod.fst B C := by
        simp only [Category.assoc]
      _ = AbelianVariety.prod.inl B C ≫
            mulBy (B.prod C) (degree φ) ≫ AbelianVariety.prod.fst B C := by
        rw [IsIsogeny.comp_dual]
      _ = AbelianVariety.prod.inl B C ≫ AbelianVariety.prod.fst B C ≫ mulBy B (degree φ) := by
        rw [mulBy_comp_natural (AbelianVariety.prod.fst B C)]
      _ = mulBy B (degree φ) := by
        rw [← Category.assoc, AbelianVariety.prod.inl_fst, Category.id_comp]
  · calc
      (r ≫ ι) * (π ≫ j) =
          (IsIsogeny.dual hφ ≫ AbelianVariety.prod.fst B C ≫ ι) *
            (IsIsogeny.dual hφ ≫ AbelianVariety.prod.snd B C ≫ j) := by
        simp only [r, π, Category.assoc]
      _ = IsIsogeny.dual hφ ≫ φ := by rw [← Hom.comp_mul]
      _ = mulBy A (degree φ) := IsIsogeny.dual_comp hφ
  · rw [← finrank_tangentSpace_prod B C]
    exact IsIsogeny.finrank_tangentSpace_eq hφ

/-- Under standard Lean axioms, binary splitting of a non-simple positive-dimensional abelian
variety from the
existence of isogeny complements for its closed abelian subvarieties. -/
theorem exists_isogeny_prod_of_not_isSimple_of_complements {K : Type u} [Field K]
    (hP : ∀ {X Y : AbelianVariety K} (ι : Y ⟶ X),
      IsClosedImmersion (Hom.toSchemeHom ι) → HasIsogenyComplement ι)
    {A : AbelianVariety K} (hA : A.dim ≠ 0) (hns : ¬ IsSimple A) :
    ∃ (B C : AbelianVariety K),
      B.dim ≠ 0 ∧ C.dim ≠ 0 ∧
      Module.finrank K B.TangentSpace < Module.finrank K A.TangentSpace ∧
      Module.finrank K C.TangentSpace < Module.finrank K A.TangentSpace ∧
      AreIsogenous (B.prod C) A := by
  rw [isSimple_iff] at hns
  push Not at hns
  obtain ⟨B, ι, hι, hB0, hnotIso⟩ := hns hA
  obtain ⟨C, _, _, hsum, hisog, _⟩ := (hP ι hι).exists_complement_dim_add
  have hltB : Module.finrank K B.TangentSpace < Module.finrank K A.TangentSpace :=
    finrank_tangentSpace_lt_of_isClosedImmersion_not_isIso ι hι hnotIso
  have hposB : 0 < Module.finrank K B.TangentSpace :=
    Nat.pos_of_ne_zero fun h0 ↦ hB0 (by rw [← finrank_tangentSpace_eq_dim B, h0]; rfl)
  have hposC : 0 < Module.finrank K C.TangentSpace := by omega
  have hltC : Module.finrank K C.TangentSpace < Module.finrank K A.TangentSpace := by omega
  have hC0 : C.dim ≠ 0 := by
    intro h0
    have h0' : (Module.finrank K C.TangentSpace : WithBot ℕ∞) = (0 : WithBot ℕ∞) := by
      rw [finrank_tangentSpace_eq_dim C, h0]
    have hnat : Module.finrank K C.TangentSpace = 0 := by exact_mod_cast h0'
    omega
  exact ⟨B, C, hB0, hC0, hltB, hltC, hisog⟩

/-- Under standard Lean axioms, simple-factor list decomposition (with additive tangent dimension
sum,
`IsogenyCategory K` isomorphism, and nonemptiness when `A.dim ≠ 0`) proved by strong induction on
`Module.finrank K A.TangentSpace` from existence of isogeny complements. -/
theorem exists_simple_prodList_areIsogenous_of_complements {K : Type u} [Field K]
    (hP : ∀ {X Y : AbelianVariety K} (ι : Y ⟶ X),
      IsClosedImmersion (Hom.toSchemeHom ι) → HasIsogenyComplement ι)
    (A : AbelianVariety K) :
    ∃ L : List (AbelianVariety K),
      (∀ S ∈ L, IsSimple S) ∧
      AreIsogenous (prodList L) A ∧
      (L.map (fun S ↦ Module.finrank K S.TangentSpace)).sum =
        Module.finrank K A.TangentSpace ∧
      Nonempty ((toIsogenyCategory K).obj (prodList L) ≅ (toIsogenyCategory K).obj A) ∧
      (A.dim ≠ 0 → L ≠ []) := by
  have hbasic : ∃ L : List (AbelianVariety K),
      (∀ S ∈ L, IsSimple S) ∧ AreIsogenous (prodList L) A := by
    suffices hmain : ∀ n (X : AbelianVariety K),
        Module.finrank K X.TangentSpace = n →
        ∃ L : List (AbelianVariety K),
          (∀ S ∈ L, IsSimple S) ∧ AreIsogenous (prodList L) X from
      hmain (Module.finrank K A.TangentSpace) A rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro X hn
      by_cases hX0 : X.dim = 0
      · refine ⟨[], by simp, ?_⟩
        rw [prodList_nil]
        exact AreIsogenous.of_iso ((isZeroTrivial K).iso ((isZero_iff_dim_eq_zero X).mpr hX0))
      · by_cases hSimple : IsSimple X
        · refine ⟨[X], fun S hS ↦ ?_, ?_⟩
          · simp only [List.mem_singleton] at hS
            rwa [hS]
          · rw [prodList_cons, prodList_nil]
            exact AreIsogenous.of_iso (prodTrivialRightIso X)
        · obtain ⟨B, C, _, _, hltB, hltC, hBC⟩ :=
            exists_isogeny_prod_of_not_isSimple_of_complements hP hX0 hSimple
          obtain ⟨L₁, hL₁, hisog₁⟩ := ih (Module.finrank K B.TangentSpace) (hn ▸ hltB) B rfl
          obtain ⟨L₂, hL₂, hisog₂⟩ := ih (Module.finrank K C.TangentSpace) (hn ▸ hltC) C rfl
          refine ⟨L₁ ++ L₂, fun S hS ↦ ?_, (hisog₁.prodList_append hisog₂).trans hBC⟩
          rcases List.mem_append.mp hS with h1 | h2
          · exact hL₁ S h1
          · exact hL₂ S h2
  obtain ⟨L, hL, hisog⟩ := hbasic
  obtain ⟨f, hf⟩ := (areIsogenous_iff (prodList L) A).mp hisog
  refine ⟨L, hL, hisog, ?_, hisog.nonempty_isogenyCategory_iso, ?_⟩
  · rw [← finrank_tangentSpace_prodList L]
    exact IsIsogeny.finrank_tangentSpace_eq hf
  · intro hA hnil
    subst hnil
    have hdim : A.dim = 0 := by
      rw [← hisog.dim_eq, prodList_nil, dim_trivial]
    exact hA hdim

/-- Bundled consequences of `poincare_complete_reducibility` for every abelian variety `A` over an
arbitrary field `K`:
1. binary splitting of any non-simple positive-dimensional `A` into two strictly smaller-dimensional
   positive-dimensional factors;
2. Poincaré's simple-factor decomposition `prodList L` isogenous to `A`, with tangent dimensions
   summing to `Module.finrank K A.TangentSpace`, isomorphic to `A` in `IsogenyCategory K`, and
   nonempty whenever `A.dim ≠ 0`;
3. up-to-isogeny quotient `π : A ⟶ C` and retraction `r : A ⟶ B` for every closed abelian
   subvariety `ι : B ⟶ A`. -/
theorem poincare_complete_reducibility_consequences {K : Type u} [Field K]
    (A : AbelianVariety K) :
    (A.dim ≠ 0 → ¬ IsSimple A →
      ∃ (B C : AbelianVariety K),
        B.dim ≠ 0 ∧ C.dim ≠ 0 ∧
        Module.finrank K B.TangentSpace < Module.finrank K A.TangentSpace ∧
        Module.finrank K C.TangentSpace < Module.finrank K A.TangentSpace ∧
        AreIsogenous (B.prod C) A) ∧
    (∃ L : List (AbelianVariety K),
      (∀ S ∈ L, IsSimple S) ∧
      AreIsogenous (prodList L) A ∧
      (L.map (fun S ↦ Module.finrank K S.TangentSpace)).sum =
        Module.finrank K A.TangentSpace ∧
      Nonempty ((toIsogenyCategory K).obj (prodList L) ≅ (toIsogenyCategory K).obj A) ∧
      (A.dim ≠ 0 → L ≠ [])) ∧
    (∀ {B : AbelianVariety K} (ι : B ⟶ A), IsClosedImmersion (Hom.toSchemeHom ι) →
      ∃ (C : AbelianVariety K) (π : A ⟶ C) (r : A ⟶ B) (j : C ⟶ A) (d : ℕ),
        0 < d ∧
        IsClosedImmersion (Hom.toSchemeHom j) ∧
        ι ≫ π = 1 ∧
        j ≫ r = 1 ∧
        j ≫ π = mulBy C d ∧
        ι ≫ r = mulBy B d ∧
        (r ≫ ι) * (π ≫ j) = mulBy A d ∧
        Module.finrank K B.TangentSpace + Module.finrank K C.TangentSpace =
          Module.finrank K A.TangentSpace) :=
  ⟨fun hA hns ↦
    exists_isogeny_prod_of_not_isSimple_of_complements poincare_complete_reducibility hA hns,
   exists_simple_prodList_areIsogenous_of_complements poincare_complete_reducibility A,
   fun ι hι ↦ (poincare_complete_reducibility ι hι).exists_isogeny_quotient⟩

end PoincareReducibility

/-! ### Section 3: Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness
counterexamples -/

section BaseCasesAndSharpness

variable {K : Type u} [Field K]

/-- **Under standard Lean axioms, zero-dimensional base case:** every homomorphism `ι : B ⟶ A`
from a
zero-dimensional abelian variety `B` admits the full ambient variety `𝟙 A : A ⟶ A` as an isogeny
complement. -/
theorem hasIsogenyComplement_of_dim_eq_zero {A B : AbelianVariety K} (ι : B ⟶ A)
    (hB : B.dim = 0) : HasIsogenyComplement ι := by
  have hZero : IsZero B := (isZero_iff_dim_eq_zero B).mpr hB
  refine ⟨A, 𝟙 A, by rw [Hom.toSchemeHom_id]; infer_instance, ?_⟩
  have hι : ι = 1 := hZero.eq_of_src ι 1
  have hφ :
      (AbelianVariety.prod.fst B A ≫ ι) * (AbelianVariety.prod.snd B A ≫ 𝟙 A) =
        AbelianVariety.prod.snd B A := by
    rw [hι, Hom.comp_one, Category.comp_id, one_mul]
  rw [hφ]
  let e : B.prod A ≅ A :=
    { hom := AbelianVariety.prod.snd B A
      inv := AbelianVariety.prod.inr B A
      hom_inv_id := by
        apply AbelianVariety.prod.hom_ext
        · exact hZero.eq_of_tgt _ _
        · rw [Category.assoc, AbelianVariety.prod.inr_snd, Category.comp_id, Category.id_comp]
      inv_hom_id := AbelianVariety.prod.inr_snd B A }
  have : IsIso e.hom := e.isIso_hom
  exact isIsogeny_of_isIso e.hom

/-- **Under standard Lean axioms, isomorphism base case:** every isomorphism `ι : B ⟶ A` of
abelian varieties admits
the trivial abelian subvariety `fromTrivial A : trivial K ⟶ A` as an isogeny complement. -/
theorem hasIsogenyComplement_of_isIso {A B : AbelianVariety K} (ι : B ⟶ A) [IsIso ι] :
    HasIsogenyComplement ι := by
  have hci : IsClosedImmersion (Hom.toSchemeHom (fromTrivial A)) := by
    have hzero : IsClosedImmersion A.zeroSection :=
      isClosedImmersion_of_comp_eq_id A.toOver.hom A.zeroSection A.zeroSection_comp_toOver_hom
    have heq : Hom.toSchemeHom (fromTrivial A) =
        eqToHom (trivial_toScheme K) ≫ A.zeroSection := by
      rw [← toSchemeHom_fromTrivial A, ← Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
    rw [heq]
    infer_instance
  refine ⟨trivial K, fromTrivial A, hci, ?_⟩
  have hφ :
      (AbelianVariety.prod.fst B (trivial K) ≫ ι) *
          (AbelianVariety.prod.snd B (trivial K) ≫ fromTrivial A) =
        (prodTrivialRightIso B).hom ≫ ι := by
    have h1 : fromTrivial A = 1 := Subsingleton.elim _ _
    rw [h1, Hom.comp_one, mul_one, prodTrivialRightIso_hom]
  rw [hφ]
  exact (isIsogeny_of_isIso (prodTrivialRightIso B).hom).comp (isIsogeny_of_isIso ι)

/-- **Under standard Lean axioms, simple-variety base case:** every abelian subvariety `ι : B ⟶ A`
of a simple
abelian variety `A` admits an isogeny complement. -/
theorem hasIsogenyComplement_of_isSimple {A B : AbelianVariety K} (hA : IsSimple A)
    (ι : B ⟶ A) (hι : IsClosedImmersion (Hom.toSchemeHom ι)) :
    HasIsogenyComplement ι := by
  rcases (isSimple_iff A).mp hA |>.2 B ι hι with h0 | hiso
  · exact hasIsogenyComplement_of_dim_eq_zero ι h0
  · exact hasIsogenyComplement_of_isIso ι

/-- **Under standard Lean axioms, elliptic-curve base case:** over any field `K`, every abelian
subvariety
`ι : B ⟶ W.toAbelianVariety` of an elliptic curve `W.toAbelianVariety` admits an isogeny
complement. -/
theorem hasIsogenyComplement_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic]
    {B : AbelianVariety K} (ι : B ⟶ W.toAbelianVariety)
    (hι : IsClosedImmersion (Hom.toSchemeHom ι)) :
    HasIsogenyComplement ι :=
  hasIsogenyComplement_of_isSimple (isSimple_toAbelianVariety W) ι hι

/-- **Under standard Lean axioms, product-factor base case:** for arbitrary abelian varieties `A`
and `B` over `K`,
the first factor inclusion `prod.inl A B : A ⟶ A.prod B` admits `prod.inr A B : B ⟶ A.prod B`
as an isogeny complement, with addition homomorphism equal to `𝟙 (A.prod B)`. -/
theorem hasIsogenyComplement_prod_inl (A B : AbelianVariety K) :
    HasIsogenyComplement (AbelianVariety.prod.inl A B) := by
  refine ⟨B, AbelianVariety.prod.inr A B,
    PaperLib.AlgebraicGeometry.AbelianVariety.prod.isClosedImmersion_inr A B, ?_⟩
  have htot :
      (AbelianVariety.prod.fst A B ≫ AbelianVariety.prod.inl A B) *
          (AbelianVariety.prod.snd A B ≫ AbelianVariety.prod.inr A B) =
        𝟙 (A.prod B) := by
    apply AbelianVariety.prod.hom_ext <;> simp
  rw [htot]
  exact isIsogeny_id (A.prod B)

/-- **Sharpness (under standard Lean axioms) counterexample (necessity of `IsClosedImmersion`):** on
any
positive-dimensional abelian variety `A` over `K`, the zero endomorphism `1 : A ⟶ A` is neither a
closed immersion nor admits an isogeny complement. -/
theorem not_hasIsogenyComplement_one_of_dim_ne_zero {A : AbelianVariety K} (hA : A.dim ≠ 0) :
    ¬ IsClosedImmersion (Hom.toSchemeHom (1 : A ⟶ A)) ∧
      ¬ HasIsogenyComplement (1 : A ⟶ A) := by
  constructor
  · intro hci
    have hinj : Function.Injective (Hom.toSchemeHom (1 : A ⟶ A)) :=
      hci.isClosedEmbedding.injective
    have hsub : Subsingleton A.toScheme := by
      refine ⟨fun x y ↦ hinj ?_⟩
      simp only [Hom.toSchemeHom_one, Scheme.Hom.comp_apply]
      congr 1
      exact Subsingleton.elim _ _
    have hdim0 : A.dim = 0 := by
      rw [dim_def, topologicalKrullDim_eq_zero_iff_subsingleton]
      exact hsub
    exact hA hdim0
  · rintro ⟨C, j, _, hφ⟩
    have hfin : Module.finrank K A.TangentSpace + Module.finrank K C.TangentSpace =
        Module.finrank K A.TangentSpace := by
      rw [← finrank_tangentSpace_prod A C]
      exact IsIsogeny.finrank_tangentSpace_eq hφ
    have hCfin : Module.finrank K C.TangentSpace = 0 := by omega
    have hCdim : C.dim = 0 := by rw [← finrank_tangentSpace_eq_dim C, hCfin]; rfl
    have hCzero : IsZero C := (isZero_iff_dim_eq_zero C).mpr hCdim
    have hj1 : j = 1 := hCzero.eq_of_src j 1
    have hφ1 :
        (AbelianVariety.prod.fst A C ≫ (1 : A ⟶ A)) *
            (AbelianVariety.prod.snd A C ≫ j) =
          (1 : A.prod C ⟶ A) := by
      rw [hj1, Hom.comp_one, Hom.comp_one, mul_one]
    rw [hφ1] at hφ
    have hsurj : Surjective ((A.prod C).toOver.hom ≫ A.zeroSection) := by
      simpa only [Hom.toSchemeHom_one] using hφ.surjective
    have hzero : Surjective A.zeroSection :=
      Surjective.of_comp (A.prod C).toOver.hom A.zeroSection
    exact hA ((surjective_zeroSection_iff A).mp hzero)

/-- **Under standard Lean axioms, elliptic-curve sharpness counterexample (necessity of
`IsClosedImmersion`):** on
any elliptic curve `W.toAbelianVariety` over any field `K`, the zero endomorphism `1` is not a
closed immersion and admits no isogeny complement. -/
theorem not_hasIsogenyComplement_one_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] :
    ¬ IsClosedImmersion (Hom.toSchemeHom (1 : W.toAbelianVariety ⟶ W.toAbelianVariety)) ∧
      ¬ HasIsogenyComplement (1 : W.toAbelianVariety ⟶ W.toAbelianVariety) :=
  not_hasIsogenyComplement_one_of_dim_ne_zero (by rw [W.dim_toAbelianVariety]; exact one_ne_zero)

/-- **Sharpness (under standard Lean axioms) counterexample (necessity of abelian-variety / isogeny
structure):** in
the finite abelian group `ZMod 4`, the order-`2` subgroup `AddSubgroup.zmultiples (2 : ZMod 4)`
admits no direct complement subgroup `H : AddSubgroup (ZMod 4)` whose addition map
`(x, y) ↦ S.subtype x + H.subtype y` from `S × H` to `ZMod 4` is bijective. -/
theorem not_exists_direct_complement_two_zmod_four :
    let S : AddSubgroup (ZMod 4) := AddSubgroup.zmultiples (2 : ZMod 4)
    ¬ ∃ H : AddSubgroup (ZMod 4),
      Function.Bijective (fun p : S × H ↦ S.subtype p.1 + H.subtype p.2) := by
  intro S
  rintro ⟨H, hinj, hsurj⟩
  obtain ⟨⟨⟨s, hs⟩, ⟨h, hh⟩⟩, hsum⟩ := hsurj (1 : ZMod 4)
  dsimp only [AddSubgroup.coe_subtype] at hsum
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hs
  have h2s : (2 : ℕ) • (k • (2 : ZMod 4)) = 0 := by
    rw [smul_comm]
    have h4 : (2 : ℕ) • (2 : ZMod 4) = 0 := by decide
    rw [h4, smul_zero]
  have h2sum : (2 : ℕ) • (k • (2 : ZMod 4) + h) = (2 : ℕ) • (1 : ZMod 4) :=
    congrArg ((2 : ℕ) • ·) hsum
  rw [smul_add, h2s, zero_add] at h2sum
  have h2H : (2 : ZMod 4) ∈ H := by
    have h2eq : (2 : ℕ) • h = (2 : ZMod 4) := by
      simpa using h2sum
    rw [← h2eq]
    exact H.nsmul_mem hh 2
  have h2S : (2 : ZMod 4) ∈ S := AddSubgroup.mem_zmultiples (2 : ZMod 4)
  have heq : (⟨⟨2, h2S⟩, ⟨0, H.zero_mem⟩⟩ : S × H) = ⟨⟨0, S.zero_mem⟩, ⟨2, h2H⟩⟩ := by
    apply hinj
    simp
  have h20 : (2 : ZMod 4) = 0 := congrArg (fun p : S × H ↦ (p.1 : ZMod 4)) heq
  exact absurd h20 (by decide)

end BaseCasesAndSharpness

end

end PaperLib.AlgebraicGeometry.AbelianVariety

end
