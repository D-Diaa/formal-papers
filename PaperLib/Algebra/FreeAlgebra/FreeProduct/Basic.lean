/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import CslibFrontier.Foundations.LinearAlgebra.FreeAlgebra
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.Adjoin.Basic

import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Free Products of Associative Algebras with Free Algebras

Given a commutative semiring `K`, a unital associative `K`-algebra `A`, and an arbitrary type
`X` of indeterminates, this module constructs the free product (categorical coproduct in the
category of unital associative `K`-algebras)

`FreeProduct K A X` ($A *_K K\langle X \rangle$),

also known as the generalized polynomial algebra $A\langle X \rangle_K$, as the `K`-algebra
quotient of `FreeAlgebra K (A ⊕ X)` by the defining relations identifying `Sum.inl` with the
unital `K`-algebra operations of `A`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.FreeAlgebra.FreeProduct.Rel`: defining `K`-algebra relation on
  `FreeAlgebra K (A ⊕ X)`.
* `PaperLib.FreeAlgebra.FreeProduct`: the free product $A *_K K\langle X \rangle$, equipped with
  canonical `Semiring`, `Algebra K`, and (when `K` is a `CommRing` and `A` is a `Ring`)
  compatible `Ring` instances.
* `PaperLib.FreeAlgebra.FreeProduct.mkAlgHom`, `PaperLib.FreeAlgebra.FreeProduct.iotaA`,
  `PaperLib.FreeAlgebra.FreeProduct.X`, `PaperLib.FreeAlgebra.FreeProduct.iotaX`: quotient map,
  canonical factor homomorphisms, and formal indeterminates.
* `PaperLib.FreeAlgebra.FreeProduct.lift`, `PaperLib.FreeAlgebra.FreeProduct.coprod`,
  `PaperLib.FreeAlgebra.FreeProduct.liftEquiv`, `PaperLib.FreeAlgebra.FreeProduct.coprodEquiv`:
  universal lifting homomorphisms and bundled coproduct bijections.
* `PaperLib.FreeAlgebra.FreeProduct.eval`, `PaperLib.FreeAlgebra.FreeProduct.subst`,
  `PaperLib.FreeAlgebra.FreeProduct.map`, `PaperLib.FreeAlgebra.FreeProduct.congr`,
  `PaperLib.FreeAlgebra.FreeProduct.isEmptyEquiv`,
  `PaperLib.FreeAlgebra.FreeProduct.baseRingEquiv`,
  `PaperLib.FreeAlgebra.FreeProduct.sumEquiv`: evaluation, substitution, bifunctoriality, and
  canonical collapse and associativity isomorphisms.

## Main results

* `PaperLib.FreeAlgebra.FreeProduct.hom_ext`, `PaperLib.FreeAlgebra.FreeProduct.hom_ext'`:
  homomorphism extensionality on `iotaA` and `X` (or `iotaX`).
* `PaperLib.FreeAlgebra.FreeProduct.induction_on`,
  `PaperLib.FreeAlgebra.FreeProduct.adjoin_iotaA_X_eq_top`: structural induction and algebra
  generation.
* `PaperLib.FreeAlgebra.FreeProduct.iotaA_injective`,
  `PaperLib.FreeAlgebra.FreeProduct.nontrivial_iff`,
  `PaperLib.FreeAlgebra.FreeProduct.iotaX_eq_zero_iff`,
  `PaperLib.FreeAlgebra.FreeProduct.iotaX_injective_iff`,
  `PaperLib.FreeAlgebra.FreeProduct.X_injective`,
  `PaperLib.FreeAlgebra.FreeProduct.X_ne_iotaA`: unconditional embedding of `A`, exact kernel and
  injectivity criterion for `iotaX`, and faithfulness and disjointness of indeterminates.

## References

* P. M. Cohn, *Free Rings and Their Relations*, 2nd ed., Academic Press, 1985, Chapters 0 and 2,
  ISBN 0-12-179152-1.
* P. M. Cohn, *Skew Fields: Theory of General Division Rings*, Cambridge University Press, 1995,
  Chapter 2, doi:10.1017/CBO9781139087193.
* G. M. Bergman, *Modules over coproducts of rings*, Trans. Amer. Math. Soc. 200 (1974), 1–32,
  doi:10.1090/S0002-9947-1974-0357502-5.
-/

public section

namespace PaperLib.FreeAlgebra

universe u v w u₁ v₁ u₂ v₂ u₃ v₃

namespace FreeProduct

/-- Defining `K`-algebra relation on `FreeAlgebra K (A ⊕ X)` imposing that
`a ↦ FreeAlgebra.ι K (Sum.inl a)` preserves the `K`-algebra structure map, addition, and
multiplication of `A`. -/
inductive Rel (K : Type u) (A : Type v) (X : Type w)
    [CommSemiring K] [Semiring A] [Algebra K A] :
    FreeAlgebra K (A ⊕ X) → FreeAlgebra K (A ⊕ X) → Prop
  | /-- Identification of the scalar structure maps. -/
    algebraMap (k : K) :
      Rel K A X (FreeAlgebra.ι K (Sum.inl (algebraMap K A k)))
        (algebraMap K (FreeAlgebra K (A ⊕ X)) k)
  | /-- Preservation of addition in `A`. -/
    add (a b : A) :
      Rel K A X (FreeAlgebra.ι K (Sum.inl (a + b)))
        (FreeAlgebra.ι K (Sum.inl a) + FreeAlgebra.ι K (Sum.inl b))
  | /-- Preservation of multiplication in `A`. -/
    mul (a b : A) :
      Rel K A X (FreeAlgebra.ι K (Sum.inl (a * b)))
        (FreeAlgebra.ι K (Sum.inl a) * FreeAlgebra.ι K (Sum.inl b))

end FreeProduct

/-- The free product $A *_K K\langle X \rangle$ (generalized polynomial algebra
$A\langle X \rangle_K$) of a unital associative `K`-algebra `A` and the free associative
`K`-algebra on `X`, realized as the `K`-algebra quotient `RingQuot (FreeProduct.Rel K A X)` of
`FreeAlgebra K (A ⊕ X)`. -/
@[expose]
def FreeProduct (K : Type u) (A : Type v) (X : Type w)
    [CommSemiring K] [Semiring A] [Algebra K A] : Type (max u v w) :=
  RingQuot (FreeProduct.Rel K A X)

namespace FreeProduct

/-! ### Construction and Canonical Homomorphisms -/

section Construction

variable (K : Type u) (A : Type v) (ι : Type w)
variable [CommSemiring K] [Semiring A] [Algebra K A]

/-- Unital associative semiring structure on `FreeProduct K A ι`. -/
instance instSemiring : Semiring (FreeProduct K A ι) :=
  inferInstanceAs (Semiring (RingQuot (Rel K A ι)))

/-- Canonical `K`-algebra structure on `FreeProduct K A ι`. -/
instance instAlgebra : Algebra K (FreeProduct K A ι) :=
  inferInstanceAs (Algebra K (RingQuot (Rel K A ι)))

/-- `FreeProduct K A ι` is inhabited by `0`. -/
instance instInhabited : Inhabited (FreeProduct K A ι) :=
  ⟨0⟩

/-- Quotient `K`-algebra homomorphism `FreeAlgebra K (A ⊕ ι) →ₐ[K] FreeProduct K A ι`. -/
def mkAlgHom : FreeAlgebra K (A ⊕ ι) →ₐ[K] FreeProduct K A ι :=
  RingQuot.mkAlgHom K (Rel K A ι)

/-- The quotient homomorphism `mkAlgHom K A ι` is surjective. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom K A ι) :=
  RingQuot.mkAlgHom_surjective K (Rel K A ι)

/-- The canonical factor `K`-algebra homomorphism `iotaA K A ι : A →ₐ[K] FreeProduct K A ι`. -/
def iotaA : A →ₐ[K] FreeProduct K A ι where
  toFun a := mkAlgHom K A ι (_root_.FreeAlgebra.ι K (Sum.inl a))
  map_one' := by
    rw [← map_one (algebraMap K A)]
    exact (RingQuot.mkAlgHom_rel K (Rel.algebraMap (K := K) (A := A) (X := ι) 1)).trans
      (map_one _)
  map_mul' a b :=
    (RingQuot.mkAlgHom_rel K (Rel.mul (K := K) (A := A) (X := ι) a b)).trans (map_mul _ _ _)
  map_zero' := by
    rw [← map_zero (algebraMap K A)]
    exact (RingQuot.mkAlgHom_rel K (Rel.algebraMap (K := K) (A := A) (X := ι) 0)).trans
      (map_zero _)
  map_add' a b :=
    (RingQuot.mkAlgHom_rel K (Rel.add (K := K) (A := A) (X := ι) a b)).trans (map_add _ _ _)
  commutes' k :=
    (RingQuot.mkAlgHom_rel K (Rel.algebraMap (K := K) (A := A) (X := ι) k)).trans
      ((mkAlgHom K A ι).commutes k)

variable {ι} in
/-- The formal indeterminate `X K A x` in `FreeProduct K A ι` corresponding to `x : ι`. -/
def X (x : ι) : FreeProduct K A ι :=
  mkAlgHom K A ι (_root_.FreeAlgebra.ι K (Sum.inr x))

/-- The canonical factor `K`-algebra homomorphism
`iotaX K A ι : FreeAlgebra K ι →ₐ[K] FreeProduct K A ι` sending `FreeAlgebra.ι K x` to
`X K A x`. -/
noncomputable def iotaX : _root_.FreeAlgebra K ι →ₐ[K] FreeProduct K A ι :=
  _root_.FreeAlgebra.lift K (X K A)

@[simp]
theorem iotaX_ι (x : ι) : iotaX K A ι (_root_.FreeAlgebra.ι K x) = X K A x :=
  _root_.FreeAlgebra.lift_ι_apply (X K A) x

/-- `iotaX K A ι` sends a word monomial in `FreeAlgebra K ι` to the corresponding product of
indeterminates `X K A`. -/
theorem iotaX_lift_ι (w : FreeMonoid ι) :
    iotaX K A ι (FreeMonoid.lift (_root_.FreeAlgebra.ι K) w) = FreeMonoid.lift (X K A) w := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of x => simp
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [map_mul, map_mul, ih₁, ih₂, map_mul]

/-- `iotaX K A ι` sends a product of generator letters `(l.map (FreeAlgebra.ι K)).prod` to
`(l.map (X K A)).prod`. -/
theorem iotaX_listProd (l : List ι) :
    iotaX K A ι (l.map (_root_.FreeAlgebra.ι K)).prod = (l.map (X K A)).prod := by
  simpa [FreeMonoid.lift_ofList] using iotaX_lift_ι K A ι (FreeMonoid.ofList l)

/-- Compatibility of `iotaA` with the `K`-algebra structure map. -/
theorem iotaA_algebraMap (k : K) :
    iotaA K A ι (algebraMap K A k) = algebraMap K (FreeProduct K A ι) k :=
  (iotaA K A ι).commutes k

/-- Both canonical factor homomorphisms `iotaA` and `iotaX` agree on `K`. -/
theorem iotaA_algebraMap_eq_iotaX (k : K) :
    iotaA K A ι (algebraMap K A k) =
      iotaX K A ι (algebraMap K (_root_.FreeAlgebra K ι) k) := by
  rw [(iotaA K A ι).commutes k, (iotaX K A ι).commutes k]

/-- Every scalar `algebraMap K (FreeProduct K A ι) k` commutes with all elements of
`FreeProduct K A ι`. -/
theorem commute_algebraMap (k : K) (p : FreeProduct K A ι) :
    Commute (algebraMap K (FreeProduct K A ι) k) p :=
  Algebra.commutes k p

end Construction

section Ring

variable (K : Type u) (A : Type v) (ι : Type w)
variable [CommRing K] [Ring A] [Algebra K A]

/-- Compatible unital associative ring structure on `FreeProduct K A ι` when `K` is a commutative
ring and `A` is a ring. -/
instance instRing : Ring (FreeProduct K A ι) :=
  inferInstanceAs (Ring (RingQuot (Rel K A ι)))

end Ring

/-! ### Universal Coproduct Property and Structural Induction -/

section Universal

variable {K : Type u} {A : Type v} {ι : Type w} {B : Type u₁} {C : Type v₁}
variable [CommSemiring K] [Semiring A] [Algebra K A]
variable [Semiring B] [Algebra K B] [Semiring C] [Algebra K C]

/-- Pointwise homomorphism extensionality for `FreeProduct K A ι`: two `K`-algebra
homomorphisms out of `FreeProduct K A ι` are equal if they agree on `iotaA K A ι a` for all
`a : A` and on `X K A x` for all `x : ι`. -/
@[ext]
theorem hom_ext' {h₁ h₂ : FreeProduct K A ι →ₐ[K] B}
    (hA : ∀ a : A, h₁ (iotaA K A ι a) = h₂ (iotaA K A ι a))
    (hX : ∀ x : ι, h₁ (X K A x) = h₂ (X K A x)) : h₁ = h₂ := by
  have hmk : h₁.comp (mkAlgHom K A ι) = h₂.comp (mkAlgHom K A ι) := by
    apply _root_.FreeAlgebra.hom_ext
    ext z
    rcases z with a | x
    · exact hA a
    · exact hX x
  ext p
  obtain ⟨q, rfl⟩ := mkAlgHom_surjective K A ι p
  exact AlgHom.congr_fun hmk q

/-- Homomorphism extensionality for `FreeProduct K A ι` in terms of `iotaA` and `iotaX`. -/
theorem hom_ext {h₁ h₂ : FreeProduct K A ι →ₐ[K] B}
    (hA : h₁.comp (iotaA K A ι) = h₂.comp (iotaA K A ι))
    (hX : h₁.comp (iotaX K A ι) = h₂.comp (iotaX K A ι)) : h₁ = h₂ := by
  refine hom_ext' (fun a ↦ AlgHom.congr_fun hA a) (fun x ↦ ?_)
  simpa only [AlgHom.comp_apply, iotaX_ι] using
    AlgHom.congr_fun hX (_root_.FreeAlgebra.ι K x)

/-- Characterization of equality of `K`-algebra homomorphisms out of `FreeProduct K A ι` via
agreement on `iotaA` and `iotaX`. -/
theorem hom_ext_iff (h₁ h₂ : FreeProduct K A ι →ₐ[K] B) :
    h₁ = h₂ ↔
      h₁.comp (iotaA K A ι) = h₂.comp (iotaA K A ι) ∧
        h₁.comp (iotaX K A ι) = h₂.comp (iotaX K A ι) :=
  ⟨fun h ↦ ⟨by rw [h], by rw [h]⟩, fun ⟨hA, hX⟩ ↦ hom_ext hA hX⟩

/-- Characterization of equality of `K`-algebra homomorphisms out of `FreeProduct K A ι` via
pointwise agreement on `iotaA` and `X`. -/
theorem hom_ext_iff_apply (h₁ h₂ : FreeProduct K A ι →ₐ[K] B) :
    h₁ = h₂ ↔
      (∀ a : A, h₁ (iotaA K A ι a) = h₂ (iotaA K A ι a)) ∧
        (∀ x : ι, h₁ (X K A x) = h₂ (X K A x)) :=
  ⟨fun h ↦ ⟨fun a ↦ by rw [h], fun x ↦ by rw [h]⟩, fun ⟨hA, hX⟩ ↦ hom_ext' hA hX⟩

private theorem liftPre_respects_rel (f : A →ₐ[K] B) (v : ι → B) :
    ∀ ⦃p q : _root_.FreeAlgebra K (A ⊕ ι)⦄, Rel K A ι p q →
      (_root_.FreeAlgebra.lift K (Sum.elim f v)) p =
        (_root_.FreeAlgebra.lift K (Sum.elim f v)) q := by
  rintro _ _ (⟨k⟩ | ⟨a, b⟩ | ⟨a, b⟩) <;>
    simp [map_add, map_mul, AlgHom.commutes]

/-- Generalized polynomial universal property: given a `K`-algebra homomorphism `f : A →ₐ[K] B`
and a map `v : ι → B`, `lift f v` is the unique `K`-algebra homomorphism
`FreeProduct K A ι →ₐ[K] B` extending `f` along `iotaA` and `v` along `X`. -/
noncomputable def lift (f : A →ₐ[K] B) (v : ι → B) : FreeProduct K A ι →ₐ[K] B :=
  RingQuot.liftAlgHom K ⟨_root_.FreeAlgebra.lift K (Sum.elim f v), liftPre_respects_rel f v⟩

@[simp]
theorem lift_iotaA (f : A →ₐ[K] B) (v : ι → B) (a : A) :
    lift f v (iotaA K A ι a) = f a :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans
    ((_root_.FreeAlgebra.lift_ι_apply _ (Sum.inl a)).trans rfl)

@[simp]
theorem lift_comp_iotaA (f : A →ₐ[K] B) (v : ι → B) :
    (lift f v).comp (iotaA K A ι) = f :=
  AlgHom.ext (lift_iotaA f v)

@[simp]
theorem lift_X (f : A →ₐ[K] B) (v : ι → B) (x : ι) :
    lift f v (X K A x) = v x :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans
    ((_root_.FreeAlgebra.lift_ι_apply _ (Sum.inr x)).trans rfl)

/-- Uniqueness characterization of `FreeProduct.lift`. -/
theorem lift_unique {f : A →ₐ[K] B} {v : ι → B} {Φ : FreeProduct K A ι →ₐ[K] B} :
    Φ = lift f v ↔ Φ.comp (iotaA K A ι) = f ∧ ∀ x : ι, Φ (X K A x) = v x :=
  ⟨fun h ↦ ⟨by rw [h, lift_comp_iotaA], fun x ↦ by rw [h, lift_X]⟩,
    fun ⟨hA, hX⟩ ↦ hom_ext' (fun a ↦ (AlgHom.congr_fun hA a).trans (lift_iotaA f v a).symm)
      (fun x ↦ (hX x).trans (lift_X f v x).symm)⟩

/-- Categorical coproduct universal property: given `K`-algebra homomorphisms `f : A →ₐ[K] B`
and `g : FreeAlgebra K ι →ₐ[K] B`, `coprod f g` is the unique `K`-algebra homomorphism
`FreeProduct K A ι →ₐ[K] B` satisfying `(coprod f g).comp (iotaA K A ι) = f` and
`(coprod f g).comp (iotaX K A ι) = g`. -/
noncomputable def coprod (f : A →ₐ[K] B) (g : _root_.FreeAlgebra K ι →ₐ[K] B) :
    FreeProduct K A ι →ₐ[K] B :=
  lift f (g ∘ _root_.FreeAlgebra.ι K)

/-- Explicit formula for `coprod` in terms of `lift`. -/
theorem coprod_eq_lift (f : A →ₐ[K] B) (g : _root_.FreeAlgebra K ι →ₐ[K] B) :
    coprod f g = lift f (g ∘ _root_.FreeAlgebra.ι K) := by
  rfl

@[simp]
theorem coprod_iotaA (f : A →ₐ[K] B) (g : _root_.FreeAlgebra K ι →ₐ[K] B) (a : A) :
    coprod f g (iotaA K A ι a) = f a :=
  lift_iotaA f (g ∘ _root_.FreeAlgebra.ι K) a

@[simp]
theorem coprod_comp_iotaA (f : A →ₐ[K] B) (g : _root_.FreeAlgebra K ι →ₐ[K] B) :
    (coprod f g).comp (iotaA K A ι) = f :=
  lift_comp_iotaA f (g ∘ _root_.FreeAlgebra.ι K)

@[simp]
theorem coprod_X (f : A →ₐ[K] B) (g : _root_.FreeAlgebra K ι →ₐ[K] B) (x : ι) :
    coprod f g (X K A x) = g (_root_.FreeAlgebra.ι K x) :=
  lift_X f (g ∘ _root_.FreeAlgebra.ι K) x

@[simp]
theorem coprod_comp_iotaX (f : A →ₐ[K] B) (g : _root_.FreeAlgebra K ι →ₐ[K] B) :
    (coprod f g).comp (iotaX K A ι) = g := by
  apply _root_.FreeAlgebra.hom_ext
  funext x
  simp only [Function.comp_apply, AlgHom.comp_apply, iotaX_ι, coprod_X]

@[simp]
theorem coprod_iotaX (f : A →ₐ[K] B) (g : _root_.FreeAlgebra K ι →ₐ[K] B)
    (p : _root_.FreeAlgebra K ι) :
    coprod f g (iotaX K A ι p) = g p :=
  AlgHom.congr_fun (coprod_comp_iotaX f g) p

/-- Uniqueness characterization of `FreeProduct.coprod`. -/
theorem coprod_unique {f : A →ₐ[K] B} {g : _root_.FreeAlgebra K ι →ₐ[K] B}
    {Ψ : FreeProduct K A ι →ₐ[K] B} :
    Ψ = coprod f g ↔ Ψ.comp (iotaA K A ι) = f ∧ Ψ.comp (iotaX K A ι) = g :=
  ⟨fun h ↦ ⟨by rw [h, coprod_comp_iotaA], by rw [h, coprod_comp_iotaX]⟩,
    fun ⟨hA, hX⟩ ↦ hom_ext (hA.trans (coprod_comp_iotaA f g).symm)
      (hX.trans (coprod_comp_iotaX f g).symm)⟩

/-- Naturality of `FreeProduct.lift` with respect to post-composition. -/
@[simp]
theorem comp_lift (h : B →ₐ[K] C) (f : A →ₐ[K] B) (v : ι → B) :
    h.comp (lift f v) = lift (h.comp f) (h ∘ v) := by
  ext x <;> simp

/-- Naturality of `FreeProduct.coprod` with respect to post-composition. -/
@[simp]
theorem comp_coprod (h : B →ₐ[K] C) (f : A →ₐ[K] B) (g : _root_.FreeAlgebra K ι →ₐ[K] B) :
    h.comp (coprod f g) = coprod (h.comp f) (h.comp g) := by
  ext x <;> simp

/-- Universal $\eta$-law for `FreeProduct.coprod`. -/
@[simp]
theorem coprod_comp_iotaA_iotaX (Φ : FreeProduct K A ι →ₐ[K] B) :
    coprod (Φ.comp (iotaA K A ι)) (Φ.comp (iotaX K A ι)) = Φ :=
  hom_ext (coprod_comp_iotaA _ _) (coprod_comp_iotaX _ _)

/-- Universal $\eta$-law for `FreeProduct.lift`. -/
@[simp]
theorem lift_comp_iotaA_X (Φ : FreeProduct K A ι →ₐ[K] B) :
    lift (Φ.comp (iotaA K A ι)) (fun x ↦ Φ (X K A x)) = Φ := by
  ext x <;> simp

/-- Coproduct identity law `coprod (iotaA K A ι) (iotaX K A ι) = AlgHom.id K _`. -/
@[simp]
theorem coprod_iotaA_iotaX :
    coprod (iotaA K A ι) (iotaX K A ι) = AlgHom.id K (FreeProduct K A ι) :=
  coprod_comp_iotaA_iotaX (AlgHom.id K (FreeProduct K A ι))

/-- Bundled coproduct equivalence
`((A →ₐ[K] B) × (FreeAlgebra K ι →ₐ[K] B)) ≃ (FreeProduct K A ι →ₐ[K] B)`. -/
noncomputable def coprodEquiv :
    ((A →ₐ[K] B) × (_root_.FreeAlgebra K ι →ₐ[K] B)) ≃ (FreeProduct K A ι →ₐ[K] B) where
  toFun p := coprod p.fst p.snd
  invFun Φ := (Φ.comp (iotaA K A ι), Φ.comp (iotaX K A ι))
  left_inv p := Prod.ext (coprod_comp_iotaA p.fst p.snd) (coprod_comp_iotaX p.fst p.snd)
  right_inv := coprod_comp_iotaA_iotaX

@[simp]
theorem coprodEquiv_apply (p : (A →ₐ[K] B) × (_root_.FreeAlgebra K ι →ₐ[K] B)) :
    coprodEquiv p = coprod p.fst p.snd := by
  rfl

@[simp]
theorem coprodEquiv_symm_apply (Φ : FreeProduct K A ι →ₐ[K] B) :
    coprodEquiv.symm Φ = (Φ.comp (iotaA K A ι), Φ.comp (iotaX K A ι)) := by
  rfl

/-- Bundled generalized polynomial equivalence
`((A →ₐ[K] B) × (ι → B)) ≃ (FreeProduct K A ι →ₐ[K] B)`. -/
noncomputable def liftEquiv :
    ((A →ₐ[K] B) × (ι → B)) ≃ (FreeProduct K A ι →ₐ[K] B) where
  toFun p := lift p.fst p.snd
  invFun Φ := (Φ.comp (iotaA K A ι), fun x ↦ Φ (X K A x))
  left_inv p := Prod.ext (lift_comp_iotaA p.fst p.snd) (funext (lift_X p.fst p.snd))
  right_inv := lift_comp_iotaA_X

@[simp]
theorem liftEquiv_apply (p : (A →ₐ[K] B) × (ι → B)) :
    liftEquiv p = lift p.fst p.snd := by
  rfl

@[simp]
theorem liftEquiv_symm_apply (Φ : FreeProduct K A ι →ₐ[K] B) :
    liftEquiv.symm Φ = (Φ.comp (iotaA K A ι), fun x ↦ Φ (X K A x)) := by
  rfl

/-- Structural induction principle on `FreeProduct K A ι`: any predicate holding on every
`iotaA K A ι a` (`a : A`) and every `X K A x` (`x : ι`) and closed under addition and
multiplication holds on all of `FreeProduct K A ι`. -/
@[elab_as_elim]
theorem induction_on {motive : FreeProduct K A ι → Prop} (p : FreeProduct K A ι)
    (iotaA : ∀ a : A, motive (iotaA K A ι a))
    (X : ∀ x : ι, motive (X K A x))
    (add : ∀ p q : FreeProduct K A ι, motive p → motive q → motive (p + q))
    (mul : ∀ p q : FreeProduct K A ι, motive p → motive q → motive (p * q)) :
    motive p := by
  obtain ⟨q, rfl⟩ := mkAlgHom_surjective K A ι p
  induction q using _root_.FreeAlgebra.induction with
  | grade0 k =>
    rw [(mkAlgHom K A ι).commutes k, ← (FreeProduct.iotaA K A ι).commutes k]
    exact iotaA (algebraMap K A k)
  | grade1 z =>
    rcases z with a | x
    · exact iotaA a
    · exact X x
  | mul a b ha hb =>
    rw [map_mul]
    exact mul _ _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact add _ _ ha hb

/-- `FreeProduct K A ι` is generated as a `K`-subalgebra by the images of `iotaA` and `X`. -/
@[simp]
theorem adjoin_iotaA_X_eq_top :
    Algebra.adjoin K (Set.range (iotaA K A ι) ∪ Set.range (X K A : ι → FreeProduct K A ι)) =
      ⊤ := by
  suffices h : ∀ p : FreeProduct K A ι,
      p ∈ Algebra.adjoin K (Set.range (iotaA K A ι) ∪ Set.range (X K A : ι → FreeProduct K A ι))
    from eq_top_iff.mpr fun p _ ↦ h p
  intro p
  induction p using FreeProduct.induction_on with
  | iotaA a => exact Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)
  | X x => exact Algebra.subset_adjoin (Or.inr ⟨x, rfl⟩)
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul p q hp hq => exact Subalgebra.mul_mem _ hp hq

/-- `FreeProduct K A ι` is generated as a subsemiring by the images of `iotaA` and `X`. -/
@[simp]
theorem subsemiringClosure_iotaA_X_eq_top :
    Subsemiring.closure
        (Set.range (iotaA K A ι) ∪ Set.range (X K A : ι → FreeProduct K A ι)) =
      ⊤ := by
  suffices h : ∀ p : FreeProduct K A ι,
      p ∈ Subsemiring.closure
        (Set.range (iotaA K A ι) ∪ Set.range (X K A : ι → FreeProduct K A ι))
    from eq_top_iff.mpr fun p _ ↦ h p
  intro p
  induction p using FreeProduct.induction_on with
  | iotaA a => exact Subsemiring.subset_closure (Or.inl ⟨a, rfl⟩)
  | X x => exact Subsemiring.subset_closure (Or.inr ⟨x, rfl⟩)
  | add p q hp hq => exact Subsemiring.add_mem _ hp hq
  | mul p q hp hq => exact Subsemiring.mul_mem _ hp hq

end Universal

section SubringClosure

variable {K : Type u} {A : Type v} {ι : Type w}
variable [CommRing K] [Ring A] [Algebra K A]

/-- When `K` is a commutative ring and `A` is a ring, `FreeProduct K A ι` is generated as a
subring by the images of `iotaA` and `X`. -/
@[simp]
theorem subringClosure_iotaA_X_eq_top :
    Subring.closure
        (Set.range (iotaA K A ι) ∪ Set.range (X K A : ι → FreeProduct K A ι)) =
      ⊤ := by
  suffices h : ∀ p : FreeProduct K A ι,
      p ∈ Subring.closure
        (Set.range (iotaA K A ι) ∪ Set.range (X K A : ι → FreeProduct K A ι))
    from eq_top_iff.mpr fun p _ ↦ h p
  intro p
  induction p using FreeProduct.induction_on with
  | iotaA a => exact Subring.subset_closure (Or.inl ⟨a, rfl⟩)
  | X x => exact Subring.subset_closure (Or.inr ⟨x, rfl⟩)
  | add p q hp hq => exact Subring.add_mem _ hp hq
  | mul p q hp hq => exact Subring.mul_mem _ hp hq

end SubringClosure

/-! ### Evaluation Maps, Substitution, Embeddings, and Functoriality -/

/-- Canonical evaluation `K`-algebra homomorphism `FreeProduct K A ι →ₐ[K] A` at an assignment
`u : ι → A`. -/
noncomputable def eval (K : Type u) {A : Type v} {ι : Type w}
    [CommSemiring K] [Semiring A] [Algebra K A] (u : ι → A) : FreeProduct K A ι →ₐ[K] A :=
  lift (AlgHom.id K A) u

section EvalAndSubst

variable {K : Type u} {A : Type v} {ι : Type w} {κ : Type u₁} {μ : Type v₁} {B : Type u₂}
variable [CommSemiring K] [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]

@[simp]
theorem eval_iotaA (u : ι → A) (a : A) : eval K u (iotaA K A ι a) = a :=
  lift_iotaA (AlgHom.id K A) u a

@[simp]
theorem eval_comp_iotaA (u : ι → A) : (eval K u).comp (iotaA K A ι) = AlgHom.id K A :=
  lift_comp_iotaA (AlgHom.id K A) u

@[simp]
theorem eval_X (u : ι → A) (x : ι) : eval K u (X K A x) = u x :=
  lift_X (AlgHom.id K A) u x

/-- Composition of `eval K u` with `iotaX K A ι` recovers `FreeAlgebra.lift K u`. -/
@[simp]
theorem eval_comp_iotaX (u : ι → A) :
    (eval K u).comp (iotaX K A ι) = _root_.FreeAlgebra.lift K u := by
  apply _root_.FreeAlgebra.hom_ext
  funext x
  simp only [Function.comp_apply, AlgHom.comp_apply, iotaX_ι, eval_X,
    _root_.FreeAlgebra.lift_ι_apply]

/-- Pointwise evaluation of `eval K u (iotaX K A ι p)`. -/
@[simp]
theorem eval_iotaX (u : ι → A) (p : _root_.FreeAlgebra K ι) :
    eval K u (iotaX K A ι p) = _root_.FreeAlgebra.lift K u p :=
  AlgHom.congr_fun (eval_comp_iotaX u) p

/-- Polynomial substitution `K`-algebra homomorphism
`FreeProduct K A ι →ₐ[K] FreeProduct K A κ` along `σ : ι → FreeProduct K A κ`. -/
noncomputable def subst (σ : ι → FreeProduct K A κ) :
    FreeProduct K A ι →ₐ[K] FreeProduct K A κ :=
  lift (iotaA K A κ) σ

@[simp]
theorem subst_iotaA (σ : ι → FreeProduct K A κ) (a : A) :
    subst σ (iotaA K A ι a) = iotaA K A κ a :=
  lift_iotaA (iotaA K A κ) σ a

@[simp]
theorem subst_comp_iotaA (σ : ι → FreeProduct K A κ) :
    (subst σ).comp (iotaA K A ι) = iotaA K A κ :=
  lift_comp_iotaA (iotaA K A κ) σ

@[simp]
theorem subst_X (σ : ι → FreeProduct K A κ) (x : ι) :
    subst σ (X K A x) = σ x :=
  lift_X (iotaA K A κ) σ x

/-- Substituting the indeterminates `X K A` themselves yields the identity homomorphism. -/
@[simp]
theorem subst_X_self :
    subst (X K A : ι → FreeProduct K A ι) = AlgHom.id K (FreeProduct K A ι) := by
  ext x <;> simp

/-- Composition of `lift` with `subst`. -/
@[simp]
theorem lift_comp_subst (f : A →ₐ[K] B) (v : κ → B) (σ : ι → FreeProduct K A κ) :
    (lift f v).comp (subst σ) = lift f (lift f v ∘ σ) := by
  ext x <;> simp

/-- Composition of two polynomial substitutions. -/
@[simp]
theorem subst_comp (τ : κ → FreeProduct K A μ) (σ : ι → FreeProduct K A κ) :
    (subst τ).comp (subst σ) = subst (subst τ ∘ σ) :=
  lift_comp_subst (iotaA K A μ) τ σ

/-- Chain rule for evaluating a substituted polynomial (bundled form). -/
@[simp]
theorem eval_comp_subst (u : κ → A) (σ : ι → FreeProduct K A κ) :
    (eval K u).comp (subst σ) = eval K (eval K u ∘ σ) :=
  lift_comp_subst (AlgHom.id K A) u σ

/-- Chain rule for evaluating a substituted polynomial (pointwise form). -/
@[simp]
theorem eval_subst (u : κ → A) (σ : ι → FreeProduct K A κ) (p : FreeProduct K A ι) :
    eval K u (subst σ p) = eval K (eval K u ∘ σ) p :=
  AlgHom.congr_fun (eval_comp_subst u σ) p

end EvalAndSubst

section Embeddings

variable {K : Type u} {A : Type v} {ι : Type w}
variable [CommSemiring K] [Semiring A] [Algebra K A]

/-- Every evaluation map `eval K u` is a left inverse to `iotaA K A ι`. -/
theorem iotaA_leftInverse (u : ι → A) :
    Function.LeftInverse (eval K u) (iotaA K A ι) :=
  eval_iotaA u

/-- The canonical factor map `iotaA K A ι : A →ₐ[K] FreeProduct K A ι` is unconditionally
injective. -/
theorem iotaA_injective : Function.Injective (iotaA K A ι) :=
  (iotaA_leftInverse (fun _ : ι ↦ (0 : A))).injective

@[simp]
theorem iotaA_inj {a₁ a₂ : A} : iotaA K A ι a₁ = iotaA K A ι a₂ ↔ a₁ = a₂ :=
  (iotaA_injective (K := K) (A := A) (ι := ι)).eq_iff

/-- `FreeProduct K A ι` is a subsingleton whenever `A` is a subsingleton. -/
instance instSubsingleton [Subsingleton A] : Subsingleton (FreeProduct K A ι) :=
  subsingleton_of_zero_eq_one <| by
    rw [← map_zero (iotaA K A ι), ← map_one (iotaA K A ι), Subsingleton.elim (0 : A) 1]

/-- `FreeProduct K A ι` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivial [Nontrivial A] : Nontrivial (FreeProduct K A ι) :=
  (iotaA_injective (K := K) (A := A) (ι := ι)).nontrivial

/-- `FreeProduct K A ι` is nontrivial if and only if `A` is nontrivial. -/
theorem nontrivial_iff : Nontrivial (FreeProduct K A ι) ↔ Nontrivial A := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  contrapose! h
  infer_instance

end Embeddings

private noncomputable def lmulFinsupp (K : Type u) (A : Type v) (ι : Type w)
    [CommSemiring K] [Semiring A] [Algebra K A] :
    A →ₐ[K] Module.End K (FreeMonoid ι →₀ A) where
  toFun a := Finsupp.mapRange.linearMap (Algebra.lmul K A a)
  map_one' := by
    ext f w
    simp
  map_mul' a₁ a₂ := by
    ext f w
    simp [mul_assoc]
  map_zero' := by
    ext f w
    simp
  map_add' a₁ a₂ := by
    ext f w
    simp
  commutes' k := by
    ext f w
    simp [Algebra.smul_def]

private noncomputable def shiftEnd (K : Type u) (A : Type v) {ι : Type w}
    [CommSemiring K] [Semiring A] [Algebra K A] (x : ι) :
    Module.End K (FreeMonoid ι →₀ A) :=
  Finsupp.lmapDomain A K (fun w ↦ FreeMonoid.of x * w)

section Embeddings

variable {K : Type u} {A : Type v} {ι : Type w}
variable [CommSemiring K] [Semiring A] [Algebra K A]

private theorem shiftEnd_single (x : ι) (w : FreeMonoid ι) (a : A) :
    shiftEnd K A x (Finsupp.single w a) = Finsupp.single (FreeMonoid.of x * w) a := by
  simp [shiftEnd, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private theorem shiftEnd_lift_single_mul (w₁ w₂ : FreeMonoid ι) :
    lift (lmulFinsupp K A ι) (shiftEnd K A)
        (iotaX K A ι (FreeMonoid.lift (_root_.FreeAlgebra.ι K) w₁))
        (Finsupp.single w₂ (1 : A)) =
      Finsupp.single (w₁ * w₂) (1 : A) := by
  induction w₁ using FreeMonoid.inductionOn generalizing w₂ with
  | one => simp
  | of x => simp [shiftEnd_single]
  | mul u v ihu ihv =>
    rw [map_mul, map_mul, map_mul]
    change (lift (lmulFinsupp K A ι) (shiftEnd K A)
      (iotaX K A ι (FreeMonoid.lift (_root_.FreeAlgebra.ι K) u)))
      ((lift (lmulFinsupp K A ι) (shiftEnd K A)
        (iotaX K A ι (FreeMonoid.lift (_root_.FreeAlgebra.ι K) v)))
        (Finsupp.single w₂ (1 : A))) = Finsupp.single ((u * v) * w₂) (1 : A)
    rw [ihv, ihu, mul_assoc]

private theorem shiftEnd_lift_single (w : FreeMonoid ι) :
    lift (lmulFinsupp K A ι) (shiftEnd K A)
        (iotaX K A ι (FreeMonoid.lift (_root_.FreeAlgebra.ι K) w))
        (Finsupp.single (1 : FreeMonoid ι) (1 : A)) =
      Finsupp.single w (1 : A) := by
  simpa using shiftEnd_lift_single_mul (K := K) (A := A) w 1

private theorem shiftEnd_lift_iotaX (p : _root_.FreeAlgebra K ι) (w : FreeMonoid ι) :
    lift (lmulFinsupp K A ι) (shiftEnd K A) (iotaX K A ι p)
        (Finsupp.single (1 : FreeMonoid ι) (1 : A)) w =
      algebraMap K A (_root_.FreeAlgebra.coeff w p) := by
  classical
  let Φ : FreeProduct K A ι →ₐ[K] Module.End K (FreeMonoid ι →₀ A) :=
    lift (lmulFinsupp K A ι) (shiftEnd K A)
  let L₁ : _root_.FreeAlgebra K ι →ₗ[K] A :=
    { toFun := fun q ↦ Φ (iotaX K A ι q) (Finsupp.single (1 : FreeMonoid ι) (1 : A)) w
      map_add' := fun q₁ q₂ ↦ by simp
      map_smul' := fun k q ↦ by
        simp [Algebra.smul_def] }
  let L₂ : _root_.FreeAlgebra K ι →ₗ[K] A :=
    (Algebra.linearMap K A).comp (_root_.FreeAlgebra.coeff w)
  have hL : L₁ = L₂ := by
    apply (_root_.FreeAlgebra.basisFreeMonoid K ι).ext
    intro u
    simp only [L₁, L₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      Algebra.linearMap_apply, _root_.FreeAlgebra.basisFreeMonoid_apply]
    rw [shiftEnd_lift_single, _root_.FreeAlgebra.coeff_lift_ι]
    by_cases hu : u = w
    · subst hu
      simp
    · simp [hu]
  exact LinearMap.congr_fun hL p

/-- Exact kernel characterization of `iotaX`: an element `p : FreeAlgebra K ι` maps to `0` under
`iotaX K A ι` if and only if every coefficient of `p` lies in the kernel of `algebraMap K A`. -/
theorem iotaX_eq_zero_iff (p : _root_.FreeAlgebra K ι) :
    iotaX K A ι p = 0 ↔ ∀ w : FreeMonoid ι, algebraMap K A (_root_.FreeAlgebra.coeff w p) = 0 := by
  classical
  constructor
  · intro hp w
    have h0 := shiftEnd_lift_iotaX (K := K) (A := A) (ι := ι) p w
    rw [hp, map_zero, LinearMap.zero_apply, Finsupp.zero_apply] at h0
    exact h0.symm
  · intro h
    have hp :
        Finsupp.linearCombination K (_root_.FreeAlgebra.basisFreeMonoid K ι)
            ((_root_.FreeAlgebra.basisFreeMonoid K ι).repr p) = p :=
      (_root_.FreeAlgebra.basisFreeMonoid K ι).linearCombination_repr p
    conv_lhs => rw [← hp, Finsupp.linearCombination_apply, map_finsuppSum]
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [map_smul, Algebra.smul_def, ← iotaA_algebraMap (K := K) (A := A) (ι := ι)]
    have hrepr : (_root_.FreeAlgebra.basisFreeMonoid K ι).repr p w =
        _root_.FreeAlgebra.coeff w p := by
      rw [_root_.FreeAlgebra.coeff_def]
      rfl
    rw [hrepr, h w, map_zero, zero_mul]

/-- The canonical factor homomorphism `iotaX K A ι : FreeAlgebra K ι →ₐ[K] FreeProduct K A ι`
is injective if and only if the structure map `algebraMap K A : K →+* A` is injective. -/
theorem iotaX_injective_iff :
    Function.Injective (iotaX K A ι) ↔ Function.Injective (algebraMap K A) := by
  constructor
  · intro hinj k₁ k₂ hk
    have h12 :
        iotaX K A ι (algebraMap K (_root_.FreeAlgebra K ι) k₁) =
          iotaX K A ι (algebraMap K (_root_.FreeAlgebra K ι) k₂) := by
      rw [← iotaA_algebraMap_eq_iotaX, ← iotaA_algebraMap_eq_iotaX, hk]
    have heq := hinj h12
    have hcoeff := congrArg (_root_.FreeAlgebra.coeff (R := K) (X := ι) 1) heq
    simpa [_root_.FreeAlgebra.coeff_algebraMap] using hcoeff
  · intro hinj p₁ p₂ hp
    apply _root_.FreeAlgebra.ext_coeff
    intro w
    apply hinj
    have h1 := shiftEnd_lift_iotaX (K := K) (A := A) (ι := ι) p₁ w
    have h2 := shiftEnd_lift_iotaX (K := K) (A := A) (ι := ι) p₂ w
    rw [hp] at h1
    exact h1.symm.trans h2

/-- Over a nontrivial `K`-algebra `A`, the indeterminate map `X K A : ι → FreeProduct K A ι` is
injective. -/
theorem X_injective [Nontrivial A] :
    Function.Injective (X K A : ι → FreeProduct K A ι) := by
  classical
  intro x y hxy
  by_contra hne
  let d : ι → A := fun z ↦ if z = x then 1 else 0
  have h1 : eval K d (X K A x) = 1 := by simp [d]
  have h0 : eval K d (X K A y) = 0 := by simp [d, Ne.symm hne]
  rw [hxy, h0] at h1
  exact zero_ne_one h1

@[simp]
theorem X_inj [Nontrivial A] {x y : ι} : X K A x = X K A y ↔ x = y :=
  (X_injective (K := K) (A := A) (ι := ι)).eq_iff

/-- Over a nontrivial `K`-algebra `A`, no indeterminate `X K A x` equals any scalar
`iotaA K A ι a`. -/
@[simp]
theorem X_ne_iotaA [Nontrivial A] (x : ι) (a : A) : X K A x ≠ iotaA K A ι a := by
  intro h
  have h0 : a = 0 := by
    have := congrArg (eval K (fun _ : ι ↦ (0 : A))) h
    simpa using this.symm
  have h1 : a = 1 := by
    have := congrArg (eval K (fun _ : ι ↦ (1 : A))) h
    simpa using this.symm
  exact zero_ne_one (h0.symm.trans h1)

@[simp]
theorem iotaA_ne_X [Nontrivial A] (a : A) (x : ι) : iotaA K A ι a ≠ X K A x :=
  (X_ne_iotaA x a).symm

@[simp]
theorem X_ne_zero [Nontrivial A] (x : ι) : X K A x ≠ 0 := by
  simpa only [map_zero] using X_ne_iotaA (K := K) (A := A) (ι := ι) x 0

@[simp]
theorem X_ne_one [Nontrivial A] (x : ι) : X K A x ≠ 1 := by
  simpa only [map_one] using X_ne_iotaA (K := K) (A := A) (ι := ι) x 1

end Embeddings

section Functoriality

variable {K : Type u} {A : Type v₁} {ι : Type w} {B : Type v₂} {κ : Type u₁}
variable {C : Type v₃} {μ : Type u₂}
variable [CommSemiring K] [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]
variable [Semiring C] [Algebra K C]

/-- Bifunctorial pushforward `FreeProduct K A ι →ₐ[K] FreeProduct K B κ` induced by a
`K`-algebra homomorphism `f : A →ₐ[K] B` and a map `g : ι → κ`. -/
noncomputable def map (f : A →ₐ[K] B) (g : ι → κ) :
    FreeProduct K A ι →ₐ[K] FreeProduct K B κ :=
  lift ((iotaA K B κ).comp f) (fun x ↦ X K B (g x))

@[simp]
theorem map_iotaA (f : A →ₐ[K] B) (g : ι → κ) (a : A) :
    map f g (iotaA K A ι a) = iotaA K B κ (f a) :=
  lift_iotaA ((iotaA K B κ).comp f) (fun x ↦ X K B (g x)) a

@[simp]
theorem map_comp_iotaA (f : A →ₐ[K] B) (g : ι → κ) :
    (map f g).comp (iotaA K A ι) = (iotaA K B κ).comp f :=
  lift_comp_iotaA ((iotaA K B κ).comp f) (fun x ↦ X K B (g x))

@[simp]
theorem map_X (f : A →ₐ[K] B) (g : ι → κ) (x : ι) :
    map f g (X K A x) = X K B (g x) :=
  lift_X ((iotaA K B κ).comp f) (fun x ↦ X K B (g x)) x

/-- `FreeProduct.map` preserves identity morphisms. -/
@[simp]
theorem map_id :
    map (AlgHom.id K A) (id : ι → ι) = AlgHom.id K (FreeProduct K A ι) := by
  ext x <;> simp

/-- `FreeProduct.map` preserves composition. -/
@[simp]
theorem map_comp (f₂ : B →ₐ[K] C) (f₁ : A →ₐ[K] B) (g₂ : κ → μ) (g₁ : ι → κ) :
    (map f₂ g₂).comp (map f₁ g₁) = map (f₂.comp f₁) (g₂ ∘ g₁) := by
  ext x <;> simp

/-- Pointwise functoriality of `FreeProduct.map`. -/
@[simp]
theorem map_map (f₂ : B →ₐ[K] C) (f₁ : A →ₐ[K] B) (g₂ : κ → μ) (g₁ : ι → κ)
    (p : FreeProduct K A ι) :
    map f₂ g₂ (map f₁ g₁ p) = map (f₂.comp f₁) (g₂ ∘ g₁) p :=
  AlgHom.congr_fun (map_comp f₂ f₁ g₂ g₁) p

/-- Congruence `K`-algebra isomorphism `FreeProduct K A ι ≃ₐ[K] FreeProduct K B κ` induced by
`eA : A ≃ₐ[K] B` and `eX : ι ≃ κ`. -/
noncomputable def congr (eA : A ≃ₐ[K] B) (eX : ι ≃ κ) :
    FreeProduct K A ι ≃ₐ[K] FreeProduct K B κ :=
  AlgEquiv.ofAlgHom (map eA.toAlgHom eX) (map eA.symm.toAlgHom eX.symm)
    (by ext x <;> simp) (by ext x <;> simp)

@[simp]
theorem congr_apply (eA : A ≃ₐ[K] B) (eX : ι ≃ κ) (p : FreeProduct K A ι) :
    congr eA eX p = map eA.toAlgHom eX p := by
  rfl

@[simp]
theorem congr_symm_apply (eA : A ≃ₐ[K] B) (eX : ι ≃ κ) (q : FreeProduct K B κ) :
    (congr eA eX).symm q = map eA.symm.toAlgHom eX.symm q := by
  rfl

end Functoriality

section CollapseLaws

variable (K : Type u) (A : Type v) (ι : Type w) (κ : Type u₁)
variable [CommSemiring K] [Semiring A] [Algebra K A]

/-- Empty-variable collapse: when `ι` is empty, `eval K isEmptyElim` gives a canonical
`K`-algebra isomorphism `FreeProduct K A ι ≃ₐ[K] A` with inverse `iotaA K A ι`. -/
noncomputable def isEmptyEquiv [IsEmpty ι] : FreeProduct K A ι ≃ₐ[K] A :=
  AlgEquiv.ofAlgHom (eval K isEmptyElim) (iotaA K A ι)
    (eval_comp_iotaA isEmptyElim)
    (hom_ext' (fun a ↦ by simp) fun x ↦ isEmptyElim x)

@[simp]
theorem isEmptyEquiv_apply [IsEmpty ι] (p : FreeProduct K A ι) :
    isEmptyEquiv K A ι p = eval K isEmptyElim p := by
  rfl

@[simp]
theorem isEmptyEquiv_symm_apply [IsEmpty ι] (a : A) :
    (isEmptyEquiv K A ι).symm a = iotaA K A ι a := by
  rfl

/-- Base-ring collapse: `iotaX K K ι` gives a canonical `K`-algebra isomorphism
`FreeAlgebra K ι ≃ₐ[K] FreeProduct K K ι` with inverse
`lift (Algebra.ofId K (FreeAlgebra K ι)) (FreeAlgebra.ι K)`. -/
noncomputable def baseRingEquiv :
    _root_.FreeAlgebra K ι ≃ₐ[K] FreeProduct K K ι :=
  AlgEquiv.ofAlgHom (iotaX K K ι)
    (lift (Algebra.ofId K (_root_.FreeAlgebra K ι)) (_root_.FreeAlgebra.ι K))
    (hom_ext' (fun k ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, lift_iotaA, Algebra.ofId_apply]
      exact (iotaA_algebraMap_eq_iotaX K K ι k).symm)
      fun x ↦ by simp)
    (by
      apply _root_.FreeAlgebra.hom_ext
      ext x
      simp)

@[simp]
theorem baseRingEquiv_apply (p : _root_.FreeAlgebra K ι) :
    baseRingEquiv K ι p = iotaX K K ι p := by
  rfl

@[simp]
theorem baseRingEquiv_symm_apply (p : FreeProduct K K ι) :
    (baseRingEquiv K ι).symm p =
      lift (Algebra.ofId K (_root_.FreeAlgebra K ι)) (_root_.FreeAlgebra.ι K) p := by
  rfl

/-- Iterated free product isomorphism:
`FreeProduct K A (ι ⊕ κ) ≃ₐ[K] FreeProduct K (FreeProduct K A ι) κ`. -/
noncomputable def sumEquiv :
    FreeProduct K A (ι ⊕ κ) ≃ₐ[K] FreeProduct K (FreeProduct K A ι) κ :=
  AlgEquiv.ofAlgHom
    (lift ((iotaA K (FreeProduct K A ι) κ).comp (iotaA K A ι))
      (Sum.elim (fun x ↦ iotaA K (FreeProduct K A ι) κ (X K A x))
        (X K (FreeProduct K A ι))))
    (lift (lift (iotaA K A (ι ⊕ κ)) (fun x ↦ X K A (Sum.inl x)))
      (fun y ↦ X K A (Sum.inr y)))
    (hom_ext'
      (fun p ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, lift_iotaA]
        induction p using FreeProduct.induction_on with
        | iotaA a => simp
        | X x => simp
        | add _ _ hp hq => simp [hp, hq]
        | mul _ _ hp hq => simp [hp, hq])
      (fun y ↦ by simp))
    (hom_ext' (fun a ↦ by simp) fun z ↦ by rcases z with x | y <;> simp)

@[simp]
theorem sumEquiv_iotaA (a : A) :
    sumEquiv K A ι κ (iotaA K A (ι ⊕ κ) a) =
      iotaA K (FreeProduct K A ι) κ (iotaA K A ι a) := by
  simp [sumEquiv]

@[simp]
theorem sumEquiv_X_inl (x : ι) :
    sumEquiv K A ι κ (X K A (Sum.inl x)) =
      iotaA K (FreeProduct K A ι) κ (X K A x) := by
  simp [sumEquiv]

@[simp]
theorem sumEquiv_X_inr (y : κ) :
    sumEquiv K A ι κ (X K A (Sum.inr y)) = X K (FreeProduct K A ι) y := by
  simp [sumEquiv]

@[simp]
theorem sumEquiv_symm_iotaA_iotaA (a : A) :
    (sumEquiv K A ι κ).symm (iotaA K (FreeProduct K A ι) κ (iotaA K A ι a)) =
      iotaA K A (ι ⊕ κ) a := by
  simp [sumEquiv]

@[simp]
theorem sumEquiv_symm_iotaA_X (x : ι) :
    (sumEquiv K A ι κ).symm (iotaA K (FreeProduct K A ι) κ (X K A x)) =
      X K A (Sum.inl x) := by
  simp [sumEquiv]

@[simp]
theorem sumEquiv_symm_X (y : κ) :
    (sumEquiv K A ι κ).symm (X K (FreeProduct K A ι) y) = X K A (Sum.inr y) := by
  simp [sumEquiv]

end CollapseLaws

/-! ### Non-Vacuity Example -/

example : (X ℤ (ℤ × ℤ) true : FreeProduct ℤ (ℤ × ℤ) Bool) ≠ X ℤ (ℤ × ℤ) false := by
  intro h
  exact Bool.false_ne_true (X_injective h).symm

end FreeProduct

end PaperLib.FreeAlgebra
