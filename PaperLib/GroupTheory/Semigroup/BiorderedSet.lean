module

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin

/-!
# Biordered Sets of Idempotents, Partial Algebra Products, and Morphisms

The biordered set structure $(E(S), \larr, \rarr)$ on the idempotents `Semigroup.IdempotentPoset S`
of an arbitrary semigroup $S$, Nambooripad's basic pairs and partial product, direct products,
commutative specializations, and biordered set morphisms, embeddings, and isomorphisms.

## Main declarations

- `Semigroup.BiorderL`, `Semigroup.BiorderR`,
  `Semigroup.IdempotentPoset.le_iff_biorderL_and_biorderR`,
  `Semigroup.IsBasicPair`, `Semigroup.IsBasicPair.isIdempotentElem_mul`,
  `Semigroup.IsBasicPair.mul_eq_or_eq_or_eq_or_eq`: biorder pre-orders $\larr$ and $\rarr$, basic
  pairs, and idempotency of basic products.
- `Semigroup.BiorderAlgebra`, `Semigroup.IdempotentPoset.instBiorderAlgebra`,
  `Semigroup.Prod.instBiorderAlgebra`: partial-algebra interface for biordered sets, the partial
  product on `IdempotentPoset S`, and direct products.
- `Semigroup.biorderL_iff_biorderR_of_comm`, `Semigroup.biorderL_iff_le_of_comm`,
  `Semigroup.isBasicPair_iff_le_or_le_of_comm`, `Semigroup.isIdempotentElem_mul_of_comm`:
  specializations to commutative semigroups.
- `Semigroup.BiorderHom`, `Semigroup.BiorderEmbedding`, `Semigroup.BiorderEquiv`,
  `Semigroup.BiorderEquiv.prodUniqueLeft`, `Semigroup.IdempotentPoset.mapBiorderHom`,
  `Semigroup.IdempotentPoset.mapBiorderEquiv`: morphisms, embeddings, and isomorphisms of biordered
  sets.
- `Semigroup.exists_nontrivial_isBasicPair_and_not_isBasicPair`,
  `Semigroup.exists_nontrivial_commMonoid_not_isBasicPair`,
  `Semigroup.exists_nontrivial_biorderEquiv_prodUniqueLeft`: `[Nontrivial]` separation and
  equivalence witnesses on $M_2(\mathbb{Z})$ and $\mathbb{Z} \times \mathbb{Z}$.
-/

@[expose] public section

namespace Semigroup

/-! ### 1. Biorder Pre-orders and Basic Pairs on `IdempotentPoset S` -/

section BiorderPreorders
variable {S : Type*} [Semigroup S]

/-- The left biorder pre-order $e \larr f$ on idempotents of $S$, defined by $e = e f$. -/
def BiorderL (e f : IdempotentPoset S) : Prop := e.val = e.val * f.val

/-- Definitional unfolding of `Semigroup.BiorderL`. -/
lemma biorderL_def (e f : IdempotentPoset S) : BiorderL e f = (e.val = e.val * f.val) := rfl

/-- Simp characterization of `Semigroup.BiorderL`. -/
@[simp, grind =] theorem biorderL_iff {e f : IdempotentPoset S} :
    BiorderL e f ↔ e.val = e.val * f.val := Iff.rfl

/-- Reflexivity of `Semigroup.BiorderL`. -/
@[refl] theorem BiorderL.refl (e : IdempotentPoset S) : BiorderL e e := e.isIdempotent.eq.symm

/-- Transitivity of `Semigroup.BiorderL`. -/
theorem BiorderL.trans {e f g : IdempotentPoset S} (hef : BiorderL e f) (hfg : BiorderL f g) :
    BiorderL e g := by
  rw [biorderL_iff] at hef hfg ⊢
  calc
    e.val = e.val * f.val := hef
    _ = e.val * (f.val * g.val) := by rw [← hfg]
    _ = (e.val * f.val) * g.val := (mul_assoc _ _ _).symm
    _ = e.val * g.val := by rw [← hef]

/-- Multiplicative absorption $e f = e$ from `BiorderL e f`. -/
theorem BiorderL.mul_eq_left {e f : IdempotentPoset S} (h : BiorderL e f) :
    e.val * f.val = e.val := h.symm

/-- On `IdempotentPoset S`, `BiorderL e f` agrees with Green's left quasi-order
$e \le_{\mathcal{L}} f$. -/
theorem biorderL_iff_greenLLE {e f : IdempotentPoset S} : BiorderL e f ↔ GreenLLE e.val f.val :=
  ⟨fun h ↦ h.symm ▸ greenLLE_mul_left e.val f.val,
    fun h ↦ (f.isIdempotent.mul_eq_left_of_greenLLE h).symm⟩

/-- The right biorder pre-order $e \rarr f$ on idempotents of $S$, defined by $e = f e$. -/
def BiorderR (e f : IdempotentPoset S) : Prop := e.val = f.val * e.val

/-- Definitional unfolding of `Semigroup.BiorderR`. -/
lemma biorderR_def (e f : IdempotentPoset S) : BiorderR e f = (e.val = f.val * e.val) := rfl

/-- Simp characterization of `Semigroup.BiorderR`. -/
@[simp, grind =] theorem biorderR_iff {e f : IdempotentPoset S} :
    BiorderR e f ↔ e.val = f.val * e.val := Iff.rfl

/-- Reflexivity of `Semigroup.BiorderR`. -/
@[refl] theorem BiorderR.refl (e : IdempotentPoset S) : BiorderR e e := e.isIdempotent.eq.symm

/-- Transitivity of `Semigroup.BiorderR`. -/
theorem BiorderR.trans {e f g : IdempotentPoset S} (hef : BiorderR e f) (hfg : BiorderR f g) :
    BiorderR e g := by
  rw [biorderR_iff] at hef hfg ⊢
  calc
    e.val = f.val * e.val := hef
    _ = (g.val * f.val) * e.val := by rw [← hfg]
    _ = g.val * (f.val * e.val) := mul_assoc _ _ _
    _ = g.val * e.val := by rw [← hef]

/-- Multiplicative absorption $f e = e$ from `BiorderR e f`. -/
theorem BiorderR.mul_eq_right {e f : IdempotentPoset S} (h : BiorderR e f) :
    f.val * e.val = e.val := h.symm

/-- On `IdempotentPoset S`, `BiorderR e f` agrees with Green's right quasi-order
$e \le_{\mathcal{R}} f$. -/
theorem biorderR_iff_greenRLE {e f : IdempotentPoset S} : BiorderR e f ↔ GreenRLE e.val f.val :=
  ⟨fun h ↦ h.symm ▸ greenRLE_mul_right f.val e.val,
    fun h ↦ (f.isIdempotent.mul_eq_right_of_greenRLE h).symm⟩

/-- The Rees partial order on `IdempotentPoset S` is the intersection of `BiorderL` and
`BiorderR`. -/
theorem IdempotentPoset.le_iff_biorderL_and_biorderR {e f : IdempotentPoset S} :
    e ≤ f ↔ BiorderL e f ∧ BiorderR e f := by
  rw [IdempotentPoset.le_iff, biorderL_iff, biorderR_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩

/-- A pair $(e, f)$ of idempotents is *basic* if $e \larr f$, $e \rarr f$, $f \larr e$, or
$f \rarr e$. -/
def IsBasicPair (e f : IdempotentPoset S) : Prop :=
  BiorderL e f ∨ BiorderR e f ∨ BiorderL f e ∨ BiorderR f e

/-- Definitional unfolding of `Semigroup.IsBasicPair`. -/
lemma isBasicPair_def (e f : IdempotentPoset S) :
    IsBasicPair e f = (BiorderL e f ∨ BiorderR e f ∨ BiorderL f e ∨ BiorderR f e) := rfl

/-- Simp characterization of `Semigroup.IsBasicPair`. -/
@[simp, grind =] theorem isBasicPair_iff {e f : IdempotentPoset S} :
    IsBasicPair e f ↔ BiorderL e f ∨ BiorderR e f ∨ BiorderL f e ∨ BiorderR f e := Iff.rfl

/-- Symmetry of `Semigroup.IsBasicPair`. -/
@[symm] theorem IsBasicPair.symm {e f : IdempotentPoset S} (h : IsBasicPair e f) :
    IsBasicPair f e := by
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h2))
  · exact Or.inl h3
  · exact Or.inr (Or.inl h4)

/-- Reflexivity of `Semigroup.IsBasicPair`. -/
@[refl] theorem IsBasicPair.refl (e : IdempotentPoset S) : IsBasicPair e e :=
  Or.inl (BiorderL.refl e)

/-- `BiorderL e f` implies `IsBasicPair e f`. -/
theorem BiorderL.isBasicPair {e f : IdempotentPoset S} (h : BiorderL e f) : IsBasicPair e f :=
  Or.inl h

/-- `BiorderR e f` implies `IsBasicPair e f`. -/
theorem BiorderR.isBasicPair {e f : IdempotentPoset S} (h : BiorderR e f) : IsBasicPair e f :=
  Or.inr (Or.inl h)

/-- Any pair comparable in the Rees order is a basic pair. -/
theorem IsBasicPair.of_le {e f : IdempotentPoset S} (h : e ≤ f) : IsBasicPair e f :=
  (IdempotentPoset.le_iff_biorderL_and_biorderR.mp h).1.isBasicPair

/-- If $e \larr f$, then $e f$ is idempotent. -/
theorem BiorderL.isIdempotentElem_mul_left {e f : IdempotentPoset S} (h : BiorderL e f) :
    IsIdempotentElem (e.val * f.val) :=
  h.mul_eq_left.symm ▸ e.isIdempotent

/-- If $e \larr f$, then $f e$ is idempotent. -/
theorem BiorderL.isIdempotentElem_mul_right {e f : IdempotentPoset S} (h : BiorderL e f) :
    IsIdempotentElem (f.val * e.val) := by
  change (f.val * e.val) * (f.val * e.val) = f.val * e.val
  calc
    (f.val * e.val) * (f.val * e.val) = f.val * ((e.val * f.val) * e.val) := by
      simp only [mul_assoc]
    _ = f.val * (e.val * e.val) := by rw [h.mul_eq_left]
    _ = f.val * e.val := by rw [e.isIdempotent.eq]

/-- If $e \rarr f$, then $e f$ is idempotent. -/
theorem BiorderR.isIdempotentElem_mul_left {e f : IdempotentPoset S} (h : BiorderR e f) :
    IsIdempotentElem (e.val * f.val) := by
  change (e.val * f.val) * (e.val * f.val) = e.val * f.val
  calc
    (e.val * f.val) * (e.val * f.val) = e.val * ((f.val * e.val) * f.val) := by
      simp only [mul_assoc]
    _ = e.val * (e.val * f.val) := by rw [h.mul_eq_right]
    _ = (e.val * e.val) * f.val := (mul_assoc _ _ _).symm
    _ = e.val * f.val := by rw [e.isIdempotent.eq]

/-- If $e \rarr f$, then $f e$ is idempotent. -/
theorem BiorderR.isIdempotentElem_mul_right {e f : IdempotentPoset S} (h : BiorderR e f) :
    IsIdempotentElem (f.val * e.val) :=
  h.mul_eq_right.symm ▸ e.isIdempotent

/-- For any basic pair $(e, f)$ of idempotents, the product $e f$ is idempotent. -/
theorem IsBasicPair.isIdempotentElem_mul {e f : IdempotentPoset S} (h : IsBasicPair e f) :
    IsIdempotentElem (e.val * f.val) := by
  rcases h with h | h | h | h
  · exact h.isIdempotentElem_mul_left
  · exact h.isIdempotentElem_mul_left
  · exact h.isIdempotentElem_mul_right
  · exact h.isIdempotentElem_mul_right

/-- For any basic pair $(e, f)$ of idempotents, the swapped product $f e$ is also idempotent. -/
theorem IsBasicPair.isIdempotentElem_mul_comm {e f : IdempotentPoset S} (h : IsBasicPair e f) :
    IsIdempotentElem (f.val * e.val) :=
  h.symm.isIdempotentElem_mul

/-- For any basic pair $(e, f)$, at least one of $e f$ and $f e$ equals $e$ or $f$. -/
theorem IsBasicPair.mul_eq_or_eq_or_eq_or_eq {e f : IdempotentPoset S} (h : IsBasicPair e f) :
    e.val * f.val = e.val ∨ f.val * e.val = e.val ∨
      e.val * f.val = f.val ∨ f.val * e.val = f.val := by
  rcases h with h | h | h | h
  · exact Or.inl h.mul_eq_left
  · exact Or.inr (Or.inl h.mul_eq_right)
  · exact Or.inr (Or.inr (Or.inr h.mul_eq_left))
  · exact Or.inr (Or.inr (Or.inl h.mul_eq_right))

end BiorderPreorders

/-! ### 2. Partial Algebra Interface, Direct Products, and Commutative Specialization -/

/-- A *biorder partial algebra* on a type $E$ equips $E$ with a partial binary product
`biorderMul? : E → E → Option E`. -/
class BiorderAlgebra (E : Type*) where
  /-- The partial binary product on $E$. -/
  biorderMul? : E → E → Option E

export BiorderAlgebra (biorderMul?)

namespace IdempotentPoset
section BiorderAlgebraInstance
variable {S : Type*} [Semigroup S]

/-- The biordered set partial product on `IdempotentPoset S`, defined on basic pairs as the
semigroup product and `none` elsewhere. -/
noncomputable instance instBiorderAlgebra : BiorderAlgebra (IdempotentPoset S) where
  biorderMul? e f :=
    have := Classical.propDecidable (IsBasicPair e f)
    if h : IsBasicPair e f then some ⟨e.val * f.val, h.isIdempotentElem_mul⟩ else none

/-- Characterization of defined products `biorderMul? e f = some g` in `IdempotentPoset S`. -/
@[simp, grind =] theorem biorderMul?_eq_some_iff {e f g : IdempotentPoset S} :
    biorderMul? e f = some g ↔ IsBasicPair e f ∧ g.val = e.val * f.val := by
  classical
  change (if h : IsBasicPair e f then some ⟨e.val * f.val, h.isIdempotentElem_mul⟩ else none) =
      some g ↔ _
  split_ifs with h
  · simp only [Option.some.injEq, h, true_and]
    exact ⟨fun hEq ↦ congrArg IdempotentPoset.val hEq.symm,
      fun hVal ↦ IdempotentPoset.ext hVal.symm⟩
  · simp only [h, false_and]

/-- Definedness of `biorderMul? e f` in `IdempotentPoset S` is equivalent to `IsBasicPair e f`. -/
@[simp, grind =] theorem isSome_biorderMul?_iff {e f : IdempotentPoset S} :
    (biorderMul? e f).isSome ↔ IsBasicPair e f := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨g, hg⟩ ↦ (biorderMul?_eq_some_iff.mp hg).1,
    fun h ↦ ⟨⟨e.val * f.val, h.isIdempotentElem_mul⟩,
      biorderMul?_eq_some_iff.mpr ⟨h, rfl⟩⟩⟩

/-- Undefinedness of `biorderMul? e f` in `IdempotentPoset S` is equivalent to
`¬ IsBasicPair e f`. -/
@[simp, grind =] theorem biorderMul?_eq_none_iff {e f : IdempotentPoset S} :
    biorderMul? e f = none ↔ ¬ IsBasicPair e f := by
  rw [← Option.not_isSome_iff_eq_none, isSome_biorderMul?_iff]

/-- Every idempotent satisfies `biorderMul? e e = some e`. -/
@[simp] theorem biorderMul?_self (e : IdempotentPoset S) : biorderMul? e e = some e :=
  biorderMul?_eq_some_iff.mpr ⟨IsBasicPair.refl e, e.isIdempotent.eq.symm⟩

/-- When $e \larr f$, `biorderMul? e f = some e`. -/
theorem biorderMul?_of_biorderL {e f : IdempotentPoset S} (h : BiorderL e f) :
    biorderMul? e f = some e :=
  biorderMul?_eq_some_iff.mpr ⟨h.isBasicPair, h⟩

/-- When $e \rarr f$, `biorderMul? f e = some e`. -/
theorem biorderMul?_of_biorderR {e f : IdempotentPoset S} (h : BiorderR e f) :
    biorderMul? f e = some e :=
  biorderMul?_eq_some_iff.mpr ⟨h.isBasicPair.symm, h⟩

end BiorderAlgebraInstance
end IdempotentPoset

section ProdBiorderAlgebra

/-- Direct product of two biorder partial algebras: `(e₁, f₁)(e₂, f₂)` is defined iff both
coordinate products are defined, in which case it equals `(e₁ e₂, f₁ f₂)`. -/
instance Prod.instBiorderAlgebra {E₁ E₂ : Type*} [BiorderAlgebra E₁] [BiorderAlgebra E₂] :
    BiorderAlgebra (E₁ × E₂) where
  biorderMul? p q :=
    (biorderMul? p.1 q.1).bind fun x ↦ (biorderMul? p.2 q.2).map fun y ↦ (x, y)

/-- Characterization of `biorderMul? p q = some r` in a product biorder partial algebra. -/
@[simp, grind =] theorem Prod.biorderMul?_eq_some_iff {E₁ E₂ : Type*} [BiorderAlgebra E₁]
    [BiorderAlgebra E₂] {p q r : E₁ × E₂} :
    biorderMul? p q = some r ↔ biorderMul? p.1 q.1 = some r.1 ∧ biorderMul? p.2 q.2 = some r.2 := by
  change (biorderMul? p.1 q.1).bind (fun x ↦ (biorderMul? p.2 q.2).map fun y ↦ (x, y)) =
      some r ↔ _
  cases h1 : biorderMul? p.1 q.1 with
  | none => simp only [Option.bind_none, reduceCtorEq, false_and]
  | some x =>
    cases h2 : biorderMul? p.2 q.2 with
    | none => simp only [Option.bind_some, Option.map_none, reduceCtorEq, and_false]
    | some y =>
      simp only [Option.bind_some, Option.map_some, Option.some.injEq]
      exact ⟨fun hxy ↦ ⟨congrArg _root_.Prod.fst hxy, congrArg _root_.Prod.snd hxy⟩,
        fun ⟨hx, hy⟩ ↦ _root_.Prod.ext hx hy⟩

/-- Definedness of `biorderMul? p q` in a product biorder partial algebra. -/
@[simp, grind =] theorem Prod.isSome_biorderMul?_iff {E₁ E₂ : Type*} [BiorderAlgebra E₁]
    [BiorderAlgebra E₂] {p q : E₁ × E₂} :
    (biorderMul? p q).isSome ↔ (biorderMul? p.1 q.1).isSome ∧ (biorderMul? p.2 q.2).isSome := by
  change ((biorderMul? p.1 q.1).bind
      (fun x ↦ (biorderMul? p.2 q.2).map fun y ↦ (x, y))).isSome ↔ _
  cases biorderMul? p.1 q.1 <;> cases biorderMul? p.2 q.2 <;>
    simp only [Option.bind_none, Option.bind_some, Option.map_none, Option.map_some,
      Option.isSome_none, Option.isSome_some, Bool.false_eq_true, and_self, and_false, false_and]

/-- Undefinedness of `biorderMul? p q` in a product biorder partial algebra. -/
@[simp, grind =] theorem Prod.biorderMul?_eq_none_iff {E₁ E₂ : Type*} [BiorderAlgebra E₁]
    [BiorderAlgebra E₂] {p q : E₁ × E₂} :
    biorderMul? p q = none ↔ biorderMul? p.1 q.1 = none ∨ biorderMul? p.2 q.2 = none := by
  change (biorderMul? p.1 q.1).bind (fun x ↦ (biorderMul? p.2 q.2).map fun y ↦ (x, y)) =
      none ↔ _
  cases biorderMul? p.1 q.1 <;> cases biorderMul? p.2 q.2 <;>
    simp only [Option.bind_none, Option.bind_some, Option.map_none, Option.map_some,
      reduceCtorEq, or_self, or_true, true_or]

end ProdBiorderAlgebra

section CommutativeSpecialization
variable {M : Type*} [CommSemigroup M]

/-- In a commutative semigroup, the left and right biorder pre-orders coincide. -/
theorem biorderL_iff_biorderR_of_comm {e f : IdempotentPoset M} :
    BiorderL e f ↔ BiorderR e f := by
  rw [biorderL_iff, biorderR_iff, mul_comm]

/-- In a commutative semigroup, `BiorderL` coincides with the Rees partial order. -/
theorem biorderL_iff_le_of_comm {e f : IdempotentPoset M} : BiorderL e f ↔ e ≤ f :=
  ⟨fun h ↦ IdempotentPoset.le_iff_biorderL_and_biorderR.mpr
      ⟨h, biorderL_iff_biorderR_of_comm.mp h⟩,
    fun h ↦ (IdempotentPoset.le_iff_biorderL_and_biorderR.mp h).1⟩

/-- In a commutative semigroup, `BiorderR` coincides with the Rees partial order. -/
theorem biorderR_iff_le_of_comm {e f : IdempotentPoset M} : BiorderR e f ↔ e ≤ f :=
  biorderL_iff_biorderR_of_comm.symm.trans biorderL_iff_le_of_comm

/-- In a commutative semigroup, a pair $(e, f)$ of idempotents is basic iff $e \le f$ or
$f \le e$. -/
theorem isBasicPair_iff_le_or_le_of_comm {e f : IdempotentPoset M} :
    IsBasicPair e f ↔ e ≤ f ∨ f ≤ e := by
  simp only [isBasicPair_iff, biorderL_iff_le_of_comm, biorderR_iff_le_of_comm]
  exact ⟨fun h ↦ by rcases h with h | h | h | h <;> first | exact Or.inl h | exact Or.inr h,
    fun h ↦ by rcases h with h | h <;> first | exact Or.inl h | exact Or.inr (Or.inr (Or.inl h))⟩

/-- In a commutative semigroup, the product of any two idempotents is idempotent. -/
theorem isIdempotentElem_mul_of_comm (e f : IdempotentPoset M) :
    IsIdempotentElem (e.val * f.val) :=
  e.isIdempotent.mul f.isIdempotent

end CommutativeSpecialization

/-! ### 3. Biordered Set Morphisms, Embeddings, and Isomorphisms -/

/-- A morphism of biorder partial algebras $\phi : E_1 \to E_2$ preserving all defined products. -/
structure BiorderHom (E₁ E₂ : Type*) [BiorderAlgebra E₁] [BiorderAlgebra E₂] where
  /-- The underlying map of sets. -/
  toFun : E₁ → E₂
  /-- Preservation of defined biorder products. -/
  map_biorderMul?' : ∀ {a b c : E₁}, biorderMul? a b = some c →
    biorderMul? (toFun a) (toFun b) = some (toFun c)

namespace BiorderHom
section API
variable {E₁ E₂ E₃ : Type*} [BiorderAlgebra E₁] [BiorderAlgebra E₂] [BiorderAlgebra E₃]

/-- `FunLike` instance for `BiorderHom`. -/
@[macro_inline]
instance instFunLike : FunLike (BiorderHom E₁ E₂) E₁ E₂ where
  coe := BiorderHom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `BiorderHom`. -/
@[ext] theorem ext {f g : BiorderHom E₁ E₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Evaluation of `BiorderHom.mk`. -/
@[simp] theorem coe_mk (f : E₁ → E₂) (hf) : (mk f hf : E₁ → E₂) = f := rfl

/-- A biorder morphism preserves defined biorder products. -/
theorem map_biorderMul? (f : BiorderHom E₁ E₂) {a b c : E₁} (h : biorderMul? a b = some c) :
    biorderMul? (f a) (f b) = some (f c) := f.map_biorderMul?' h

/-- A biorder morphism preserves product definedness. -/
theorem isSome_biorderMul? (f : BiorderHom E₁ E₂) {a b : E₁} (h : (biorderMul? a b).isSome) :
    (biorderMul? (f a) (f b)).isSome := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨f c, f.map_biorderMul? hc⟩

/-- The identity biorder morphism on $E_1$. -/
def id (E : Type*) [BiorderAlgebra E] : BiorderHom E E where
  toFun := _root_.id
  map_biorderMul?' h := h

/-- Evaluation of `BiorderHom.id`. -/
@[simp] theorem id_apply (E : Type*) [BiorderAlgebra E] (x : E) : id E x = x := rfl

/-- Composition of biorder morphisms. -/
def comp (g : BiorderHom E₂ E₃) (f : BiorderHom E₁ E₂) : BiorderHom E₁ E₃ where
  toFun := g ∘ f
  map_biorderMul?' h := g.map_biorderMul?' (f.map_biorderMul?' h)

/-- Evaluation of `BiorderHom.comp`. -/
@[simp] theorem comp_apply (g : BiorderHom E₂ E₃) (f : BiorderHom E₁ E₂) (x : E₁) :
    g.comp f x = g (f x) := rfl

/-- Left identity law for `BiorderHom.comp`. -/
@[simp] theorem id_comp (f : BiorderHom E₁ E₂) : (id E₂).comp f = f := rfl

/-- Right identity law for `BiorderHom.comp`. -/
@[simp] theorem comp_id (f : BiorderHom E₁ E₂) : f.comp (id E₁) = f := rfl

/-- Associativity of `BiorderHom.comp`. -/
theorem comp_assoc {E₄ : Type*} [BiorderAlgebra E₄] (h : BiorderHom E₃ E₄)
    (g : BiorderHom E₂ E₃) (f : BiorderHom E₁ E₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end API
end BiorderHom

/-- An injective morphism of biorder partial algebras. -/
structure BiorderEmbedding (E₁ E₂ : Type*) [BiorderAlgebra E₁] [BiorderAlgebra E₂]
    extends BiorderHom E₁ E₂ where
  /-- Injectivity of the underlying map. -/
  injective' : Function.Injective toFun

namespace BiorderEmbedding
section API
variable {E₁ E₂ E₃ : Type*} [BiorderAlgebra E₁] [BiorderAlgebra E₂] [BiorderAlgebra E₃]

/-- `FunLike` instance for `BiorderEmbedding`. -/
@[macro_inline]
instance instFunLike : FunLike (BiorderEmbedding E₁ E₂) E₁ E₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `EmbeddingLike` instance for `BiorderEmbedding`. -/
instance instEmbeddingLike : EmbeddingLike (BiorderEmbedding E₁ E₂) E₁ E₂ where
  injective' f := f.injective'

/-- Extensionality for `BiorderEmbedding`. -/
@[ext] theorem ext {f g : BiorderEmbedding E₁ E₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion to the underlying `BiorderHom`. -/
@[simp] theorem coe_toBiorderHom (f : BiorderEmbedding E₁ E₂) :
    (f.toBiorderHom : E₁ → E₂) = f := rfl

/-- A `BiorderEmbedding` is injective. -/
theorem injective (f : BiorderEmbedding E₁ E₂) : Function.Injective f := f.injective'

/-- A biorder embedding preserves defined biorder products. -/
theorem map_biorderMul? (f : BiorderEmbedding E₁ E₂) {a b c : E₁} (h : biorderMul? a b = some c) :
    biorderMul? (f a) (f b) = some (f c) := f.map_biorderMul?' h

/-- The identity biorder embedding on $E$. -/
def id (E : Type*) [BiorderAlgebra E] : BiorderEmbedding E E where
  toBiorderHom := BiorderHom.id E
  injective' := Function.injective_id

/-- Evaluation of `BiorderEmbedding.id`. -/
@[simp] theorem id_apply (E : Type*) [BiorderAlgebra E] (x : E) : id E x = x := rfl

/-- Composition of biorder embeddings. -/
def comp (g : BiorderEmbedding E₂ E₃) (f : BiorderEmbedding E₁ E₂) : BiorderEmbedding E₁ E₃ where
  toBiorderHom := g.toBiorderHom.comp f.toBiorderHom
  injective' := g.injective'.comp f.injective'

/-- Evaluation of `BiorderEmbedding.comp`. -/
@[simp] theorem comp_apply (g : BiorderEmbedding E₂ E₃) (f : BiorderEmbedding E₁ E₂) (x : E₁) :
    g.comp f x = g (f x) := rfl

/-- Left identity law for `BiorderEmbedding.comp`. -/
@[simp] theorem id_comp (f : BiorderEmbedding E₁ E₂) : (id E₂).comp f = f := rfl

/-- Right identity law for `BiorderEmbedding.comp`. -/
@[simp] theorem comp_id (f : BiorderEmbedding E₁ E₂) : f.comp (id E₁) = f := rfl

/-- Associativity of `BiorderEmbedding.comp`. -/
theorem comp_assoc {E₄ : Type*} [BiorderAlgebra E₄] (h : BiorderEmbedding E₃ E₄)
    (g : BiorderEmbedding E₂ E₃) (f : BiorderEmbedding E₁ E₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end API
end BiorderEmbedding

/-- An isomorphism of biorder partial algebras: a bijection whose forward and inverse maps are both
biorder morphisms. -/
structure BiorderEquiv (E₁ E₂ : Type*) [BiorderAlgebra E₁] [BiorderAlgebra E₂]
    extends E₁ ≃ E₂ where
  /-- Forward preservation of defined biorder products. -/
  map_biorderMul?' : ∀ {a b c : E₁}, biorderMul? a b = some c →
    biorderMul? (toFun a) (toFun b) = some (toFun c)
  /-- Inverse preservation of defined biorder products. -/
  symm_map_biorderMul?' : ∀ {a b c : E₂}, biorderMul? a b = some c →
    biorderMul? (invFun a) (invFun b) = some (invFun c)

namespace BiorderEquiv
section API
variable {E₁ E₂ E₃ : Type*} [BiorderAlgebra E₁] [BiorderAlgebra E₂] [BiorderAlgebra E₃]

/-- `EquivLike` instance for `BiorderEquiv`. -/
@[macro_inline]
instance instEquivLike : EquivLike (BiorderEquiv E₁ E₂) E₁ E₂ where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h₁ h₂ := by
    cases f; cases g; congr; exact EquivLike.coe_injective' _ _ h₁ h₂

/-- Extensionality for `BiorderEquiv`. -/
@[ext] theorem ext {f g : BiorderEquiv E₁ E₂} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Coercion of a `BiorderEquiv` to `Equiv`. -/
@[simp] theorem coe_toEquiv (e : BiorderEquiv E₁ E₂) : (e.toEquiv : E₁ → E₂) = e := rfl

/-- Inverse of a `BiorderEquiv`. -/
def symm (e : BiorderEquiv E₁ E₂) : BiorderEquiv E₂ E₁ where
  toEquiv := e.toEquiv.symm
  map_biorderMul?' := e.symm_map_biorderMul?'
  symm_map_biorderMul?' := e.map_biorderMul?'

/-- Left inverse cancellation for `BiorderEquiv`. -/
@[simp] theorem symm_apply_apply (e : BiorderEquiv E₁ E₂) (x : E₁) : e.symm (e x) = x :=
  e.left_inv x

/-- Right inverse cancellation for `BiorderEquiv`. -/
@[simp] theorem apply_symm_apply (e : BiorderEquiv E₁ E₂) (y : E₂) : e (e.symm y) = y :=
  e.right_inv y

/-- Double inverse of `BiorderEquiv`. -/
@[simp] theorem symm_symm (e : BiorderEquiv E₁ E₂) : e.symm.symm = e := rfl

/-- The identity biorder isomorphism on $E$. -/
def refl (E : Type*) [BiorderAlgebra E] : BiorderEquiv E E where
  toEquiv := Equiv.refl E
  map_biorderMul?' h := h
  symm_map_biorderMul?' h := h

/-- Evaluation of `BiorderEquiv.refl`. -/
@[simp] theorem refl_apply (E : Type*) [BiorderAlgebra E] (x : E) : refl E x = x := rfl

/-- Inverse of `BiorderEquiv.refl`. -/
@[simp] theorem symm_refl (E : Type*) [BiorderAlgebra E] : (refl E).symm = refl E := rfl

/-- Composition of biorder isomorphisms. -/
def trans (e₁ : BiorderEquiv E₁ E₂) (e₂ : BiorderEquiv E₂ E₃) : BiorderEquiv E₁ E₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_biorderMul?' h := e₂.map_biorderMul?' (e₁.map_biorderMul?' h)
  symm_map_biorderMul?' h := e₁.symm_map_biorderMul?' (e₂.symm_map_biorderMul?' h)

/-- Evaluation of `BiorderEquiv.trans`. -/
@[simp] theorem trans_apply (e₁ : BiorderEquiv E₁ E₂) (e₂ : BiorderEquiv E₂ E₃) (x : E₁) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Forgetful map from `BiorderEquiv` to `BiorderHom`. -/
def toBiorderHom (e : BiorderEquiv E₁ E₂) : BiorderHom E₁ E₂ where
  toFun := e
  map_biorderMul?' := e.map_biorderMul?'

/-- Coercion to `BiorderHom`. -/
@[simp] theorem coe_toBiorderHom (e : BiorderEquiv E₁ E₂) : (e.toBiorderHom : E₁ → E₂) = e := rfl

/-- Forgetful map from `BiorderEquiv` to `BiorderEmbedding`. -/
def toBiorderEmbedding (e : BiorderEquiv E₁ E₂) : BiorderEmbedding E₁ E₂ where
  toBiorderHom := e.toBiorderHom
  injective' := e.toEquiv.injective

/-- Coercion to `BiorderEmbedding`. -/
@[simp] theorem coe_toBiorderEmbedding (e : BiorderEquiv E₁ E₂) :
    (e.toBiorderEmbedding : E₁ → E₂) = e := rfl

/-- A biorder isomorphism commutes with `biorderMul?` via `Option.map`. -/
theorem biorderMul?_map_eq (e : BiorderEquiv E₁ E₂) (a b : E₁) :
    biorderMul? (e a) (e b) = (biorderMul? a b).map e := by
  cases h : biorderMul? a b with
  | some c => exact (e.map_biorderMul?' h).trans rfl
  | none =>
    cases h' : biorderMul? (e a) (e b) with
    | none => rfl
    | some d =>
      have hd := e.symm_map_biorderMul?' h'
      change biorderMul? (e.symm (e a)) (e.symm (e b)) = some (e.symm d) at hd
      rw [e.symm_apply_apply, e.symm_apply_apply, h] at hd
      simp only [reduceCtorEq] at hd

/-- A biorder isomorphism preserves and reflects definedness of `biorderMul?`. -/
@[simp] theorem isSome_biorderMul?_map_iff (e : BiorderEquiv E₁ E₂) (a b : E₁) :
    (biorderMul? (e a) (e b)).isSome ↔ (biorderMul? a b).isSome := by
  rw [biorderMul?_map_eq, Option.isSome_map]

/-- A biorder isomorphism preserves and reflects `biorderMul? a b = some c`. -/
@[simp] theorem biorderMul?_map_iff (e : BiorderEquiv E₁ E₂) {a b c : E₁} :
    biorderMul? (e a) (e b) = some (e c) ↔ biorderMul? a b = some c := by
  rw [biorderMul?_map_eq]
  cases biorderMul? a b with
  | none => simp only [Option.map_none, reduceCtorEq]
  | some x =>
    simp only [Option.map_some, Option.some.injEq]
    exact e.toEquiv.injective.eq_iff

/-- When `IdempotentPoset M` has a unique element (e.g. a unipotent monoid or group), the second
projection `IdempotentPoset M × E ≃ E` is an isomorphism of biordered sets. -/
def prodUniqueLeft {M E : Type*} [Semigroup M] [Unique (IdempotentPoset M)] [BiorderAlgebra E] :
    BiorderEquiv (IdempotentPoset M × E) E where
  toFun p := p.2
  invFun y := (default, y)
  left_inv _ := _root_.Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_biorderMul?' h := (Prod.biorderMul?_eq_some_iff.mp h).2
  symm_map_biorderMul?' h :=
    Prod.biorderMul?_eq_some_iff.mpr ⟨IdempotentPoset.biorderMul?_self default, h⟩

/-- Forward evaluation of `BiorderEquiv.prodUniqueLeft`. -/
@[simp] theorem prodUniqueLeft_apply {M E : Type*} [Semigroup M] [Unique (IdempotentPoset M)]
    [BiorderAlgebra E] (p : IdempotentPoset M × E) : prodUniqueLeft (M := M) p = p.2 := rfl

/-- Inverse evaluation of `BiorderEquiv.prodUniqueLeft`. -/
@[simp] theorem prodUniqueLeft_symm_apply {M E : Type*} [Semigroup M] [Unique (IdempotentPoset M)]
    [BiorderAlgebra E] (y : E) : (prodUniqueLeft (M := M)).symm y = (default, y) := rfl

end API
end BiorderEquiv

section SemigroupFunctoriality

/-- Any semigroup homomorphism $f : S \to_n^* T$ induces a `BiorderHom` between idempotent sets. -/
noncomputable def IdempotentPoset.mapBiorderHom {S T : Type*} [Semigroup S] [Semigroup T]
    (f : S →ₙ* T) : BiorderHom (IdempotentPoset S) (IdempotentPoset T) where
  toFun e := ⟨f e.val, e.isIdempotent.map f⟩
  map_biorderMul?' {a b c} h := by
    obtain ⟨hab, hc⟩ := IdempotentPoset.biorderMul?_eq_some_iff.mp h
    refine IdempotentPoset.biorderMul?_eq_some_iff.mpr ⟨?_, ?_⟩
    · rcases hab with hL | hR | hL | hR
      · exact Or.inl (by change f a.val = f a.val * f b.val; rw [← map_mul, ← hL])
      · exact Or.inr (Or.inl (by change f a.val = f b.val * f a.val; rw [← map_mul, ← hR]))
      · exact Or.inr (Or.inr (Or.inl
          (by change f b.val = f b.val * f a.val; rw [← map_mul, ← hL])))
      · exact Or.inr (Or.inr (Or.inr
          (by change f b.val = f a.val * f b.val; rw [← map_mul, ← hR])))
    · change f c.val = f a.val * f b.val
      rw [← map_mul, hc]

/-- Evaluation of `IdempotentPoset.mapBiorderHom`. -/
@[simp] theorem IdempotentPoset.mapBiorderHom_apply_val {S T : Type*} [Semigroup S] [Semigroup T]
    (f : S →ₙ* T) (e : IdempotentPoset S) : (IdempotentPoset.mapBiorderHom f e).val = f e.val :=
  rfl

/-- Any multiplicative equivalence $e : S \simeq^* T$ induces a `BiorderEquiv` between idempotent
sets. -/
noncomputable def IdempotentPoset.mapBiorderEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) : BiorderEquiv (IdempotentPoset S) (IdempotentPoset T) where
  toFun x := ⟨e x.val, x.isIdempotent.map e.toMulHom⟩
  invFun y := ⟨e.symm y.val, y.isIdempotent.map e.symm.toMulHom⟩
  left_inv x := IdempotentPoset.ext (e.symm_apply_apply x.val)
  right_inv y := IdempotentPoset.ext (e.apply_symm_apply y.val)
  map_biorderMul?' h := (IdempotentPoset.mapBiorderHom e.toMulHom).map_biorderMul?' h
  symm_map_biorderMul?' h := (IdempotentPoset.mapBiorderHom e.symm.toMulHom).map_biorderMul?' h

/-- Evaluation of `IdempotentPoset.mapBiorderEquiv`. -/
@[simp] theorem IdempotentPoset.mapBiorderEquiv_apply_val {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (x : IdempotentPoset S) : (IdempotentPoset.mapBiorderEquiv e x).val = e x.val :=
  rfl

/-- In any group $G$, `IdempotentPoset G` has a unique element (`1`). -/
@[instance_reducible]
def IdempotentPoset.uniqueOfGroup (G : Type*) [Group G] : Unique (IdempotentPoset G) where
  default := ⟨1, IsIdempotentElem.one⟩
  uniq e := IdempotentPoset.ext (mul_left_cancel (e.isIdempotent.eq.trans (mul_one e.val).symm))

end SemigroupFunctoriality

/-! ### 4. `[Nontrivial]` Positive and Negative Witnesses -/

section NontrivialWitnesses

/-- The matrix idempotent $\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ in $M_2(\mathbb{Z})$. -/
def matIdem00 : IdempotentPoset (Matrix (Fin 2) (Fin 2) ℤ) :=
  ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0, by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

/-- The matrix idempotent $\begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ in $M_2(\mathbb{Z})$. -/
def matIdem01 : IdempotentPoset (Matrix (Fin 2) (Fin 2) ℤ) :=
  ⟨Matrix.of fun i _ ↦ if i = 0 then 1 else 0, by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

/-- The matrix idempotent $\begin{pmatrix} 0 & 0 \\ 1 & 1 \end{pmatrix}$ in $M_2(\mathbb{Z})$. -/
def matIdem10 : IdempotentPoset (Matrix (Fin 2) (Fin 2) ℤ) :=
  ⟨Matrix.of fun i _ ↦ if i = 1 then 1 else 0, by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

/-- In $M_2(\mathbb{Z})$, `matIdem00` and `matIdem01` satisfy `BiorderR matIdem00 matIdem01`. -/
theorem biorderR_matIdem00_matIdem01 : BiorderR matIdem00 matIdem01 := by
  rw [biorderR_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matIdem00, matIdem01, Matrix.mul_apply]

/-- In $M_2(\mathbb{Z})$, `(matIdem00, matIdem01)` is a basic pair with `biorderMul?` defined. -/
theorem isBasicPair_matIdem00_matIdem01 : IsBasicPair matIdem00 matIdem01 :=
  biorderR_matIdem00_matIdem01.isBasicPair

/-- In $M_2(\mathbb{Z})$, `biorderMul? matIdem00 matIdem01 = some matIdem01`. -/
theorem biorderMul?_matIdem00_matIdem01 :
    biorderMul? matIdem00 matIdem01 = some matIdem01 := by
  refine IdempotentPoset.biorderMul?_eq_some_iff.mpr ⟨isBasicPair_matIdem00_matIdem01, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matIdem00, matIdem01, Matrix.mul_apply]

/-- In $M_2(\mathbb{Z})$, `(matIdem00, matIdem10)` is NOT a basic pair. -/
theorem not_isBasicPair_matIdem00_matIdem10 : ¬ IsBasicPair matIdem00 matIdem10 := by
  rw [isBasicPair_iff, biorderL_iff, biorderR_iff, biorderL_iff, biorderR_iff]
  rintro (h | h | h | h)
  · have h00 := congrArg (fun M ↦ M 0 0) h
    simp [matIdem00, matIdem10, Matrix.mul_apply] at h00
  · have h00 := congrArg (fun M ↦ M 0 0) h
    simp [matIdem00, matIdem10, Matrix.mul_apply] at h00
  · have h11 := congrArg (fun M ↦ M 1 1) h
    simp [matIdem00, matIdem10, Matrix.mul_apply] at h11
  · have h11 := congrArg (fun M ↦ M 1 1) h
    simp [matIdem00, matIdem10, Matrix.mul_apply] at h11

/-- In $M_2(\mathbb{Z})$, `biorderMul? matIdem00 matIdem10 = none`. -/
theorem biorderMul?_matIdem00_matIdem10 :
    biorderMul? matIdem00 matIdem10 = none :=
  IdempotentPoset.biorderMul?_eq_none_iff.mpr not_isBasicPair_matIdem00_matIdem10

/-- Positive and negative `[Nontrivial]` separation witness for `IsBasicPair` and `biorderMul?` on
$M_2(\mathbb{Z})$. -/
theorem exists_nontrivial_isBasicPair_and_not_isBasicPair :
    ∃ (S : Type) (_ : Semigroup S) (_ : Nontrivial S) (e f g : IdempotentPoset S),
      e ≠ f ∧ IsBasicPair e f ∧ (biorderMul? e f).isSome ∧
        ¬ IsBasicPair e g ∧ biorderMul? e g = none :=
  ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance, matIdem00, matIdem01, matIdem10,
    fun h ↦ by
      have h01 := congrArg (fun x : IdempotentPoset (Matrix (Fin 2) (Fin 2) ℤ) ↦ x.val 0 1) h
      simp [matIdem00, matIdem01] at h01,
    isBasicPair_matIdem00_matIdem01,
    IdempotentPoset.isSome_biorderMul?_iff.mpr isBasicPair_matIdem00_matIdem01,
    not_isBasicPair_matIdem00_matIdem10, biorderMul?_matIdem00_matIdem10⟩

/-- In the commutative monoid $\mathbb{Z} \times \mathbb{Z}$, the orthogonal idempotents $(1, 0)$
and $(0, 1)$ do not form a basic pair. -/
theorem exists_nontrivial_commMonoid_not_isBasicPair :
    ∃ (M : Type) (_ : CommMonoid M) (_ : Nontrivial M) (e f : IdempotentPoset M),
      ¬ IsBasicPair e f ∧ biorderMul? e f = none := by
  let e : IdempotentPoset (ℤ × ℤ) :=
    ⟨(1, 0), _root_.Prod.ext (one_mul 1) (zero_mul 0)⟩
  let f : IdempotentPoset (ℤ × ℤ) :=
    ⟨(0, 1), _root_.Prod.ext (zero_mul 0) (one_mul 1)⟩
  have hnot : ¬ IsBasicPair e f := by
    rw [isBasicPair_iff_le_or_le_of_comm, IdempotentPoset.le_iff, IdempotentPoset.le_iff]
    rintro (⟨h1, _⟩ | ⟨h2, _⟩)
    · have hfst := congrArg _root_.Prod.fst h1
      dsimp only [e, f] at hfst
      simp only [_root_.Prod.fst_mul, mul_zero] at hfst
      exact zero_ne_one hfst
    · have hsnd := congrArg _root_.Prod.snd h2
      dsimp only [e, f] at hsnd
      simp only [_root_.Prod.snd_mul, mul_zero] at hsnd
      exact zero_ne_one hsnd
  exact ⟨ℤ × ℤ, inferInstance, inferInstance, e, f, hnot,
    IdempotentPoset.biorderMul?_eq_none_iff.mpr hnot⟩

/-- Non-vacuity witness for `BiorderEquiv.prodUniqueLeft` on the nontrivial biordered set
`IdempotentPoset (Multiplicative ℤ) × IdempotentPoset (Matrix (Fin 2) (Fin 2) ℤ)`. -/
theorem exists_nontrivial_biorderEquiv_prodUniqueLeft :
    ∃ (M : Type) (_ : Semigroup M) (_ : Unique (IdempotentPoset M))
      (S : Type) (_ : Semigroup S) (_ : Nontrivial (IdempotentPoset S)),
      Nonempty (BiorderEquiv (IdempotentPoset M × IdempotentPoset S) (IdempotentPoset S)) :=
  have hne : matIdem00 ≠ matIdem01 := fun h ↦ by
    have h01 := congrArg (fun x : IdempotentPoset (Matrix (Fin 2) (Fin 2) ℤ) ↦ x.val 0 1) h
    simp [matIdem00, matIdem01] at h01
  ⟨Multiplicative ℤ, inferInstance, IdempotentPoset.uniqueOfGroup (Multiplicative ℤ),
    Matrix (Fin 2) (Fin 2) ℤ, inferInstance, ⟨⟨matIdem00, matIdem01, hne⟩⟩,
    ⟨@BiorderEquiv.prodUniqueLeft (Multiplicative ℤ)
      (IdempotentPoset (Matrix (Fin 2) (Fin 2) ℤ)) _
      (IdempotentPoset.uniqueOfGroup (Multiplicative ℤ)) _⟩⟩

end NontrivialWitnesses

end Semigroup
