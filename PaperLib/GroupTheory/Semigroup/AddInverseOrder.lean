/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.CliffordNormal
public import PaperLib.GroupTheory.Semigroup.WreathProduct

/-!
# Additive Inverse Semigroup Order, Endomorphisms, and Semidirect Products

This module develops bundled semigroup and additive semigroup endomorphism monoids, the natural
partial order and Vagner–Preston uniqueness API for additive inverse semigroups (extending
`PaperLib.GroupTheory.Semigroup.CliffordNormal`), the single-idempotent group characterization,
and Preston's characterization of when a semigroup semidirect product
`Semigroup.SemidirectProduct` (from `PaperLib.GroupTheory.Semigroup.WreathProduct`) is an
inverse semigroup. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Semigroup.End`, `AddSemigroup.End`, `MulAut.toSemigroupEnd`, `AddAut.toAddSemigroupEnd`,
  `AddAut.toEnd`: bundled semigroup and additive semigroup endomorphism monoids and canonical
  automorphism embeddings.
* `AddSemigroup.IsAddSemigroupInverse`, `Prod.instAddInverseSemigroup`: additive semigroup
  inverses and componentwise product structure for additive inverse semigroups.
* `AddInverseSemigroup.NaturalLE`, `AddInverseSemigroup.addGroupOfSubsingletonIdempotents`:
  natural partial order on additive inverse semigroups and the additive group structure induced by
  a unique idempotent.
* `Semigroup.SemidirectProduct.ofEndHom`, `Semigroup.SemidirectProduct.toInverseSemigroup`:
  semidirect products from bundled endomorphism actions and inverse semigroup structure under
  bijective actions.

## Main results

* `AddInverseSemigroup.isAddSemigroupInverse_iff_eq_neg`,
  `AddInverseSemigroup.existsUnique_isAddSemigroupInverse`,
  `AddInverseSemigroup.conj_mem_idempotents`, `AddInverseSemigroup.idempotent_add_eq_add_conj`,
  `AddInverseSemigroup.map_neg_of_addHomClass`, `AddInverseSemigroup.map_sub`: Vagner–Preston
  uniqueness and structural identities for additive inverse semigroups.
* `AddInverseSemigroup.naturalLE_tfae`, `AddInverseSemigroup.naturalLE_idempotents_iff`:
  four-way characterization and idempotent order criterion for `AddInverseSemigroup.NaturalLE`.
* `Semigroup.hasUniqueInverses_semidirectProduct_iff`: Preston's characterization of inverse
  semigroup semidirect products.

## References

* J. M. Howie, *Fundamentals of Semigroup Theory* (1995), London Mathematical Society Monographs,
  New Series 12, Oxford University Press, Chapter 5, ISBN 0-19-851194-9,
  doi:10.1093/oso/9780198511946.001.0001.
* M. V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries* (1998), World Scientific,
  Chapters 1–3, ISBN 981-02-3316-7, doi:10.1142/3645.
* M. Petrich, *Inverse Semigroups* (1984), John Wiley & Sons, New York, Chapters I–III,
  ISBN 0-471-87545-7.

## Tags

inverse semigroup, additive inverse semigroup, natural partial order, semidirect product
-/

public section

/-! ### 1. Semigroup and Additive Semigroup Endomorphisms -/

section Endomorphisms

namespace Semigroup

/-- The monoid of endomorphisms of a multiplicative magma or semigroup `S`, with multiplication
given by composition `(f * g) x = f (g x)`. -/
structure End (S : Type*) [Mul S] where
  /-- The underlying multiplicative homomorphism `S →ₙ* S`. -/
  toMulHom : S →ₙ* S

namespace End
variable {S : Type*} [Mul S]

instance instFunLike : FunLike (End S) S S where
  coe f := f.toMulHom
  coe_injective f g h := by
    cases f; cases g; congr 1; exact DFunLike.coe_injective h

instance instMulHomClass : MulHomClass (End S) S S where
  map_mul f := f.toMulHom.map_mul

/-- Extensionality for semigroup endomorphisms via pointwise equality. -/
@[ext] theorem ext {f g : End S} (h : ∀ x : S, f x = g x) : f = g := DFunLike.ext _ _ h

/-- Coercing `f.toMulHom` to a function agrees with coercing `f`. -/
@[simp, grind =] theorem coe_toMulHom (f : End S) : (f.toMulHom : S → S) = f := rfl

/-- Coercing `End.mk f` to a function agrees with `f`. -/
@[simp, grind =] theorem coe_mk (f : S →ₙ* S) : (({ toMulHom := f } : End S) : S → S) = f := rfl

instance instMonoid : Monoid (End S) where
  one := ⟨MulHom.id S⟩
  mul f g := ⟨f.toMulHom.comp g.toMulHom⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl

instance instInhabited : Inhabited (End S) := ⟨1⟩

/-- Definitional formula for `1 : Semigroup.End S`. -/
theorem one_def : (1 : End S) = ⟨MulHom.id S⟩ := rfl

/-- Definitional formula for multiplication in `Semigroup.End S`. -/
theorem mul_def (f g : End S) : f * g = ⟨f.toMulHom.comp g.toMulHom⟩ := rfl

/-- Evaluation of the identity semigroup endomorphism. -/
@[simp, grind =] theorem one_apply (x : S) : (1 : End S) x = x := rfl

/-- Evaluation of a product in `Semigroup.End S` is function composition. -/
@[simp, grind =] theorem mul_apply (f g : End S) (x : S) : (f * g) x = f (g x) := rfl

/-- Coercion of `f ^ n` in `Semigroup.End S` to `S → S` is `f^[n]`. -/
@[simp, grind =] theorem coe_pow (f : End S) (n : ℕ) : ((f ^ n : End S) : S → S) = f^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x; rw [pow_succ', Function.iterate_succ_apply']; exact congrArg f (congrFun ih x)

end End

end Semigroup

namespace AddSemigroup

/-- The monoid of endomorphisms of an additive magma or semigroup `S`, with multiplication
given by composition `(f * g) x = f (g x)`. -/
structure End (S : Type*) [Add S] where
  /-- The underlying additive homomorphism `AddHom S S`. -/
  toAddHom : AddHom S S

namespace End
variable {S : Type*} [Add S]

instance instFunLike : FunLike (End S) S S where
  coe f := f.toAddHom
  coe_injective f g h := by
    cases f; cases g; congr 1; exact DFunLike.coe_injective h

instance instAddHomClass : AddHomClass (End S) S S where
  map_add f := f.toAddHom.map_add

/-- Extensionality for additive semigroup endomorphisms via pointwise equality. -/
@[ext] theorem ext {f g : End S} (h : ∀ x : S, f x = g x) : f = g := DFunLike.ext _ _ h

/-- Coercing `f.toAddHom` to a function agrees with coercing `f`. -/
@[simp, grind =] theorem coe_toAddHom (f : End S) : (f.toAddHom : S → S) = f := rfl

/-- Coercing `End.mk f` to a function agrees with `f`. -/
@[simp, grind =] theorem coe_mk (f : AddHom S S) :
    (({ toAddHom := f } : End S) : S → S) = f := rfl

instance instMonoid : Monoid (End S) where
  one := ⟨AddHom.id S⟩
  mul f g := ⟨f.toAddHom.comp g.toAddHom⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl

instance instInhabited : Inhabited (End S) := ⟨1⟩

/-- Definitional formula for `1 : AddSemigroup.End S`. -/
theorem one_def : (1 : End S) = ⟨AddHom.id S⟩ := rfl

/-- Definitional formula for multiplication in `AddSemigroup.End S`. -/
theorem mul_def (f g : End S) : f * g = ⟨f.toAddHom.comp g.toAddHom⟩ := rfl

/-- Evaluation of the identity additive semigroup endomorphism. -/
@[simp, grind =] theorem one_apply (x : S) : (1 : End S) x = x := rfl

/-- Evaluation of a product in `AddSemigroup.End S` is function composition. -/
@[simp, grind =] theorem mul_apply (f g : End S) (x : S) : (f * g) x = f (g x) := rfl

/-- Coercion of `f ^ n` in `AddSemigroup.End S` to `S → S` is `f^[n]`. -/
@[simp, grind =] theorem coe_pow (f : End S) (n : ℕ) : ((f ^ n : End S) : S → S) = f^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x; rw [pow_succ', Function.iterate_succ_apply']; exact congrArg f (congrFun ih x)

end End

end AddSemigroup

namespace MulAut

/-- Canonical monoid homomorphism embedding `MulAut S` into `Semigroup.End S`. -/
def toSemigroupEnd (S : Type*) [Mul S] : MulAut S →* Semigroup.End S where
  toFun e := ⟨e.toMulHom⟩
  map_one' := Semigroup.End.ext fun _ ↦ rfl
  map_mul' _ _ := Semigroup.End.ext fun _ ↦ rfl

/-- Definitional formula for `MulAut.toSemigroupEnd S`. -/
theorem toSemigroupEnd_def (S : Type*) [Mul S] :
    toSemigroupEnd S = MonoidHom.mk ⟨fun e ↦ ⟨e.toMulHom⟩, Semigroup.End.ext fun _ ↦ rfl⟩
      (fun _ _ ↦ Semigroup.End.ext fun _ ↦ rfl) := by rfl

/-- Evaluating `MulAut.toSemigroupEnd S e` at `x` returns `e x`. -/
@[simp, grind =] theorem toSemigroupEnd_apply {S : Type*} [Mul S] (e : MulAut S) (x : S) :
    toSemigroupEnd S e x = e x := by rfl

/-- Underlying `MulHom` of `MulAut.toSemigroupEnd S e` is `e.toMulHom`. -/
theorem toSemigroupEnd_toMulHom {S : Type*} [Mul S] (e : MulAut S) :
    (toSemigroupEnd S e).toMulHom = e.toMulHom := by rfl

end MulAut

namespace AddAut

/-- Canonical additive monoid homomorphism embedding `AddAut S` into
`Additive (AddSemigroup.End S)`. -/
def toAddSemigroupEnd (S : Type*) [Add S] : AddAut S →+ Additive (AddSemigroup.End S) where
  toFun e := Additive.ofMul ⟨e.toAddHom⟩
  map_zero' := Additive.ext (AddSemigroup.End.ext fun _ ↦ rfl)
  map_add' _ _ := Additive.ext (AddSemigroup.End.ext fun _ ↦ rfl)

/-- Definitional formula for `AddAut.toAddSemigroupEnd S`. -/
theorem toAddSemigroupEnd_def (S : Type*) [Add S] :
    toAddSemigroupEnd S =
      AddMonoidHom.mk ⟨fun e ↦ Additive.ofMul ⟨e.toAddHom⟩,
        Additive.ext (AddSemigroup.End.ext fun _ ↦ rfl)⟩
        (fun _ _ ↦ Additive.ext (AddSemigroup.End.ext fun _ ↦ rfl)) := by rfl

/-- Evaluating `AddAut.toAddSemigroupEnd S e` at `x` returns `e x`. -/
@[simp, grind =] theorem toAddSemigroupEnd_apply {S : Type*} [Add S] (e : AddAut S) (x : S) :
    toAddSemigroupEnd S e x = e x := by rfl

/-- Canonical monoid homomorphism embedding `Multiplicative (AddAut S)` into
`AddSemigroup.End S`. -/
def toEnd (S : Type*) [Add S] : Multiplicative (AddAut S) →* AddSemigroup.End S where
  toFun e := ⟨e.toAdd.toAddHom⟩
  map_one' := AddSemigroup.End.ext fun _ ↦ rfl
  map_mul' _ _ := AddSemigroup.End.ext fun _ ↦ rfl

/-- Definitional formula for `AddAut.toEnd S`. -/
theorem toEnd_def (S : Type*) [Add S] :
    toEnd S = MonoidHom.mk ⟨fun e ↦ ⟨e.toAdd.toAddHom⟩, AddSemigroup.End.ext fun _ ↦ rfl⟩
      (fun _ _ ↦ AddSemigroup.End.ext fun _ ↦ rfl) := by rfl

/-- Evaluating `AddAut.toEnd S e` at `x` returns `e.toAdd x`. -/
@[simp, grind =] theorem toEnd_apply {S : Type*} [Add S] (e : Multiplicative (AddAut S))
    (x : S) : toEnd S e x = e.toAdd x := by rfl

end AddAut

end Endomorphisms

/-! ### 2. Additive Inverse Semigroup Order, Uniqueness, Product, and Group Characterization -/

section AddInverseOrder

namespace AddSemigroup

/-- Elements `s, t` of an additive semigroup are *additive semigroup inverses* if
`s + t + s = s` and `t + s + t = t`. -/
def IsAddSemigroupInverse {S : Type*} [AddSemigroup S] (s t : S) : Prop :=
  s + t + s = s ∧ t + s + t = t

/-- Definitional formula for `AddSemigroup.IsAddSemigroupInverse s t`. -/
lemma isAddSemigroupInverse_def {S : Type*} [AddSemigroup S] (s t : S) :
    IsAddSemigroupInverse s t = (s + t + s = s ∧ t + s + t = t) := by rfl

/-- Characterization of `AddSemigroup.IsAddSemigroupInverse s t`. -/
@[simp, grind =] theorem isAddSemigroupInverse_iff {S : Type*} [AddSemigroup S] {s t : S} :
    IsAddSemigroupInverse s t ↔ s + t + s = s ∧ t + s + t = t := by rfl

namespace IsAddSemigroupInverse
variable {S : Type*} [AddSemigroup S] {s t : S}

/-- Symmetry of the additive semigroup inverse relation. -/
lemma symm (h : IsAddSemigroupInverse s t) : IsAddSemigroupInverse t s :=
  ⟨(isAddSemigroupInverse_iff.mp h).2, (isAddSemigroupInverse_iff.mp h).1⟩

/-- If `s` and `t` are additive semigroup inverses, then `s + t` is additively idempotent. -/
lemma add_right_idempotent (h : IsAddSemigroupInverse s t) : (s + t) + (s + t) = s + t := by
  rw [← add_assoc, (isAddSemigroupInverse_iff.mp h).1]

/-- If `s` and `t` are additive semigroup inverses, then `t + s` is additively idempotent. -/
lemma add_left_idempotent (h : IsAddSemigroupInverse s t) : (t + s) + (t + s) = t + s := by
  rw [← add_assoc, (isAddSemigroupInverse_iff.mp h).2]

/-- Additive homomorphisms preserve `AddSemigroup.IsAddSemigroupInverse`. -/
lemma map {T F : Type*} [AddSemigroup T] [FunLike F S T] [AddHomClass F S T]
    (h : IsAddSemigroupInverse s t) (f : F) : IsAddSemigroupInverse (f s) (f t) :=
  isAddSemigroupInverse_iff.mpr
    ⟨by rw [← map_add, ← map_add, (isAddSemigroupInverse_iff.mp h).1],
      by rw [← map_add, ← map_add, (isAddSemigroupInverse_iff.mp h).2]⟩

end IsAddSemigroupInverse

/-- Bridge between `AddSemigroup.IsAddSemigroupInverse` on `Additive S` and
`IsSemigroupInverse` on `S`. -/
theorem isAddSemigroupInverse_ofMul_iff {S : Type*} [Semigroup S] {s t : S} :
    IsAddSemigroupInverse (Additive.ofMul s) (Additive.ofMul t) ↔
      IsSemigroupInverse s t := by rfl

end AddSemigroup

namespace Semigroup

/-- Bridge between `IsSemigroupInverse` on `Multiplicative S` and
`AddSemigroup.IsAddSemigroupInverse` on `S`. -/
theorem isSemigroupInverse_ofAdd_iff {S : Type*} [AddSemigroup S] {s t : S} :
    IsSemigroupInverse (Multiplicative.ofAdd s) (Multiplicative.ofAdd t) ↔
      AddSemigroup.IsAddSemigroupInverse s t := by rfl

end Semigroup

namespace Prod

/-- Product of two additive inverse semigroups using componentwise `Add`, `Neg`, and `Sub`. -/
instance instAddInverseSemigroup {S T : Type*}
    [AddInverseSemigroup S] [AddInverseSemigroup T] : AddInverseSemigroup (S × T) where
  sub_eq_add_neg a b :=
    Prod.ext (AddInverseSemigroup.sub_eq_add_neg a.1 b.1)
      (AddInverseSemigroup.sub_eq_add_neg a.2 b.2)
  neg_neg a := Prod.ext (AddInverseSemigroup.neg_neg a.1) (AddInverseSemigroup.neg_neg a.2)
  neg_add_rev a b :=
    Prod.ext (AddInverseSemigroup.neg_add_rev a.1 b.1)
      (AddInverseSemigroup.neg_add_rev a.2 b.2)
  add_neg_add_self a :=
    Prod.ext (AddInverseSemigroup.add_neg_add_self a.1)
      (AddInverseSemigroup.add_neg_add_self a.2)
  add_comm_of_idempotent he hf :=
    Prod.ext
      (AddInverseSemigroup.add_comm_of_idempotent (congrArg Prod.fst he) (congrArg Prod.fst hf))
      (AddInverseSemigroup.add_comm_of_idempotent (congrArg Prod.snd he) (congrArg Prod.snd hf))

end Prod

namespace AddInverseSemigroup

section UniquenessAndAPI
variable {S : Type*} [AddInverseSemigroup S]

/-- In an additive inverse semigroup, `-a` is an additive semigroup inverse of `a`. -/
theorem isAddSemigroupInverse_neg (a : S) : AddSemigroup.IsAddSemigroupInverse a (-a) :=
  AddSemigroup.isAddSemigroupInverse_iff.mpr
    ⟨AddInverseSemigroup.add_neg_add_self a, AddInverseSemigroup.neg_add_add_self a⟩

/-- In an additive inverse semigroup, `a + -a` is an additive idempotent. -/
theorem add_neg_self_mem_idempotents (a : S) : a + -a ∈ idempotents S :=
  (isAddSemigroupInverse_neg a).add_right_idempotent

private lemma neg_eq_self_of_mem_idem {e : S} (he : e ∈ idempotents S) : -e = e :=
  congrArg Multiplicative.toAdd (InverseSemigroup.star_eq_self_of_mem_idempotents
    (S := Multiplicative S) (InverseSemigroup.mem_idempotents_iff.mpr
      (mem_idempotents_iff (S := S).mp he)))

/-- Vagner–Preston uniqueness of inverses: `t` is an additive semigroup inverse of `s` iff
`t = -s`. -/
theorem isAddSemigroupInverse_iff_eq_neg (s t : S) :
    AddSemigroup.IsAddSemigroupInverse s t ↔ t = -s := by
  rw [← Semigroup.isSemigroupInverse_ofAdd_iff,
    InverseSemigroup.isSemigroupInverse_iff_eq_star
      (Multiplicative.ofAdd s) (Multiplicative.ofAdd t),
    Multiplicative.star_ofAdd, Multiplicative.ofAdd.injective.eq_iff]

/-- Every element of an additive inverse semigroup has a unique additive semigroup inverse. -/
theorem existsUnique_isAddSemigroupInverse (s : S) :
    ∃! t : S, AddSemigroup.IsAddSemigroupInverse s t :=
  ⟨-s, isAddSemigroupInverse_neg s, fun _ ht ↦ (isAddSemigroupInverse_iff_eq_neg s _).mp ht⟩

/-- Conjugating an additive idempotent `e` by `d` gives an additive idempotent `-d + e + d`. -/
theorem conj_mem_idempotents (d : S) {e : S} (he : e ∈ idempotents S) :
    -d + e + d ∈ idempotents S :=
  (mem_idempotents_iff (S := S)).mpr <| InverseSemigroup.mem_idempotents_iff.mp <|
    InverseSemigroup.conj_mem_idempotents (Multiplicative.ofAdd d)
      (InverseSemigroup.mem_idempotents_iff.mpr (mem_idempotents_iff (S := S).mp he))

/-- Moving an additive idempotent `e` past `d`: `e + d = d + (-d + e + d)`. -/
theorem idempotent_add_eq_add_conj (d : S) {e : S} (he : e ∈ idempotents S) :
    e + d = d + (-d + e + d) :=
  congrArg Multiplicative.toAdd (InverseSemigroup.idempotent_mul_eq_mul_conj
    (Multiplicative.ofAdd d) (InverseSemigroup.mem_idempotents_iff.mpr
      (mem_idempotents_iff (S := S).mp he)))

/-- Any `AddHomClass` homomorphism between additive inverse semigroups preserves negation. -/
theorem map_neg_of_addHomClass {T F : Type*} [AddInverseSemigroup T] [FunLike F S T]
    [AddHomClass F S T] (f : F) (x : S) : f (-x) = -f x :=
  (isAddSemigroupInverse_iff_eq_neg (f x) (f (-x))).mp ((isAddSemigroupInverse_neg x).map f)

/-- Any additive homomorphism between additive inverse semigroups preserves subtraction. -/
theorem map_sub {T F : Type*} [AddInverseSemigroup T] [FunLike F S T] [AddHomClass F S T]
    (f : F) (x y : S) : f (x - y) = f x - f y := by
  rw [AddInverseSemigroup.sub_eq_add_neg, AddInverseSemigroup.sub_eq_add_neg, map_add,
    map_neg_of_addHomClass]

end UniquenessAndAPI

section NaturalOrder
variable {S : Type*} [AddInverseSemigroup S]

/-- The *natural partial order* on an additive inverse semigroup `S`, defined by
`a ≤ b ↔ a = b - a + a`. -/
def NaturalLE (a b : S) : Prop := a = b - a + a

/-- Definitional formula for `AddInverseSemigroup.NaturalLE`. -/
lemma naturalLE_def (a b : S) : NaturalLE a b = (a = b - a + a) := by rfl

/-- Characterization of `AddInverseSemigroup.NaturalLE`. -/
@[simp, grind =] theorem naturalLE_iff {a b : S} : NaturalLE a b ↔ a = b - a + a := by rfl

/-- Bridge between `AddInverseSemigroup.NaturalLE` on `S` and `InverseSemigroup.NaturalLE` on
`Multiplicative S`. -/
theorem naturalLE_iff_multiplicative {a b : S} :
    NaturalLE a b ↔
      InverseSemigroup.NaturalLE (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) := by
  simp only [naturalLE_iff, AddInverseSemigroup.sub_eq_add_neg, InverseSemigroup.naturalLE_iff]
  rfl

/-- Four-way characterization of the natural partial order on an additive inverse semigroup. -/
theorem naturalLE_tfae (a b : S) :
    [NaturalLE a b, ∃ e ∈ idempotents S, a = e + b, a = a - a + b,
      ∃ f ∈ idempotents S, a = b + f].TFAE := by
  have ht := InverseSemigroup.naturalLE_tfae (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
  have h1 := naturalLE_iff_multiplicative (a := a) (b := b)
  have h2 : (∃ e ∈ idempotents S, a = e + b) ↔
      ∃ e ∈ InverseSemigroup.idempotents (Multiplicative S),
        Multiplicative.ofAdd a = e * Multiplicative.ofAdd b := by
    simp only [mem_idempotents_iff, InverseSemigroup.mem_idempotents_iff]; rfl
  have h3 : (a = a - a + b) ↔ Multiplicative.ofAdd a =
      Multiplicative.ofAdd a * star (Multiplicative.ofAdd a) * Multiplicative.ofAdd b := by
    simp only [AddInverseSemigroup.sub_eq_add_neg]; rfl
  have h4 : (∃ f ∈ idempotents S, a = b + f) ↔
      ∃ f ∈ InverseSemigroup.idempotents (Multiplicative S),
        Multiplicative.ofAdd a = Multiplicative.ofAdd b * f := by
    simp only [mem_idempotents_iff, InverseSemigroup.mem_idempotents_iff]; rfl
  tfae_have 1 ↔ 2 := h1.trans ((ht.out 1 2).trans h2.symm)
  tfae_have 1 ↔ 3 := h1.trans ((ht.out 1 3).trans h3.symm)
  tfae_have 1 ↔ 4 := h1.trans ((ht.out 1 4).trans h4.symm)
  tfae_finish

/-- Reflexivity of `AddInverseSemigroup.NaturalLE`. -/
@[refl] theorem NaturalLE.refl (a : S) : NaturalLE a a :=
  naturalLE_iff_multiplicative.mpr (InverseSemigroup.NaturalLE.refl _)

/-- Antisymmetry of `AddInverseSemigroup.NaturalLE`. -/
theorem NaturalLE.antisymm {a b : S} (hab : NaturalLE a b) (hba : NaturalLE b a) : a = b :=
  congrArg Multiplicative.toAdd (InverseSemigroup.NaturalLE.antisymm
    (naturalLE_iff_multiplicative.mp hab) (naturalLE_iff_multiplicative.mp hba))

/-- Transitivity of `AddInverseSemigroup.NaturalLE`. -/
theorem NaturalLE.trans {a b c : S} (hab : NaturalLE a b) (hbc : NaturalLE b c) :
    NaturalLE a c :=
  naturalLE_iff_multiplicative.mpr (InverseSemigroup.NaturalLE.trans
    (naturalLE_iff_multiplicative.mp hab) (naturalLE_iff_multiplicative.mp hbc))

/-- Addition in an additive inverse semigroup is monotone under `NaturalLE`. -/
theorem NaturalLE.add_mono {a₁ b₁ a₂ b₂ : S} (h₁ : NaturalLE a₁ b₁) (h₂ : NaturalLE a₂ b₂) :
    NaturalLE (a₁ + a₂) (b₁ + b₂) :=
  naturalLE_iff_multiplicative.mpr (InverseSemigroup.NaturalLE.mul_mono
    (naturalLE_iff_multiplicative.mp h₁) (naturalLE_iff_multiplicative.mp h₂))

/-- Negation in an additive inverse semigroup preserves `NaturalLE`. -/
theorem NaturalLE.neg_mono {a b : S} (hab : NaturalLE a b) : NaturalLE (-a) (-b) :=
  naturalLE_iff_multiplicative.mpr
    (InverseSemigroup.NaturalLE.star_mono (naturalLE_iff_multiplicative.mp hab))

/-- On additive idempotents, `NaturalLE e₁ e₂` is equivalent to `e₁ = e₁ + e₂`. -/
theorem naturalLE_idempotents_iff {e₁ e₂ : S} (he₁ : e₁ ∈ idempotents S)
    (he₂ : e₂ ∈ idempotents S) : NaturalLE e₁ e₂ ↔ e₁ = e₁ + e₂ := by
  have ht : NaturalLE e₁ e₂ ↔ ∃ f ∈ idempotents S, e₁ = e₂ + f :=
    (naturalLE_tfae e₁ e₂).out 1 4
  refine ⟨fun h ↦ ?_, fun h ↦ ht.mpr ⟨e₁, he₁, h.trans
    (AddInverseSemigroup.add_comm_of_idempotent
      (mem_idempotents_iff.mp he₁) (mem_idempotents_iff.mp he₂))⟩⟩
  rw [naturalLE_iff, AddInverseSemigroup.sub_eq_add_neg, neg_eq_self_of_mem_idem he₁] at h
  rw [add_assoc, mem_idempotents_iff.mp he₁] at h
  exact h.trans (AddInverseSemigroup.add_comm_of_idempotent
    (mem_idempotents_iff.mp he₂) (mem_idempotents_iff.mp he₁))

end NaturalOrder

/-- A nonempty additive inverse semigroup with at most one additive idempotent forms an `AddGroup`
whose `AddSemigroup`, `Neg`, and `Sub` fields match the `AddInverseSemigroup` operations. -/
@[expose, instance_reducible]
noncomputable def addGroupOfSubsingletonIdempotents {S : Type*} [AddInverseSemigroup S]
    [hNe : Nonempty S] (hSub : ∀ ⦃e f : S⦄, e + e = e → f + f = f → e = f) : AddGroup S :=
  let a₀ : S := Classical.choice hNe
  let e₀ : S := a₀ + -a₀
  have he₀ : e₀ + e₀ = e₀ := mem_idempotents_iff.mp (add_neg_self_mem_idempotents a₀)
  have hadd_neg : ∀ x : S, x + -x = e₀ :=
    fun x ↦ hSub (mem_idempotents_iff.mp (add_neg_self_mem_idempotents x)) he₀
  have hneg_add : ∀ x : S, -x + x = e₀ :=
    fun x ↦ hSub (isAddSemigroupInverse_neg x).add_left_idempotent he₀
  let _ : Zero S := ⟨e₀⟩
  let _ : AddMonoid S :=
    { toAddSemigroup := inferInstance, zero := e₀,
      zero_add := fun x ↦ by
        change e₀ + x = x; rw [← hadd_neg x, AddInverseSemigroup.add_neg_add_self]
      add_zero := fun x ↦ by
        change x + e₀ = x; rw [← hneg_add x, ← add_assoc, AddInverseSemigroup.add_neg_add_self]
      nsmul := nsmulRec }
  { neg := Neg.neg, sub := Sub.sub, sub_eq_add_neg := AddInverseSemigroup.sub_eq_add_neg,
    zsmul := zsmulRec, neg_add_cancel := hneg_add }

end AddInverseSemigroup

end AddInverseOrder

/-! ### 3. Preston's Characterization of Inverse Semidirect Products -/

section PrestonSemidirect

namespace Semigroup

namespace SemidirectProduct

/-- Convenience abbreviation forming a `Semigroup.SemidirectProduct` from a bundled action
homomorphism `γ : S →ₙ* Semigroup.End N`. -/
abbrev ofEndHom {N S : Type*} [Semigroup N] [Semigroup S] (γ : S →ₙ* Semigroup.End N) :
    Type _ :=
  SemidirectProduct N S (fun s ↦ (γ s).toMulHom)
    (fun a b n ↦ by change (γ (a * b)) n = (γ a * γ b) n; rw [map_mul])

private lemma idempotent_map_eq_id_of_bijective {N : Type*} (f : N → N)
    (hf : Function.Bijective f) (hff : ∀ x, f (f x) = f x) (x : N) : f x = x := by
  obtain ⟨a, rfl⟩ := hf.surjective x
  exact hff a

private lemma bijective_action_id_of_idempotent {N S : Type*} [Semigroup N] [Semigroup S]
    (φ : S → N →ₙ* N) (hφ : ∀ a b : S, ∀ n : N, φ (a * b) n = φ a (φ b n))
    (hBij : ∀ u : S, Function.Bijective (φ u)) {e : S} (he : e * e = e) (x : N) :
    φ e x = x :=
  idempotent_map_eq_id_of_bijective (φ e) (hBij e) (fun z ↦ by rw [← hφ e e z, he]) x

section InverseSemigroup
variable {N S : Type*} [InverseSemigroup N] [InverseSemigroup S]

/-- Constructive `InverseSemigroup` structure on `Semigroup.SemidirectProduct N S φ hφ` when `N`
and `S` are inverse semigroups and every `φ u` is bijective. -/
@[expose, instance_reducible]
def toInverseSemigroup (φ : S → N →ₙ* N)
    (hφ : ∀ a b : S, ∀ n : N, φ (a * b) n = φ a (φ b n))
    (hBij : ∀ u : S, Function.Bijective (φ u)) :
    InverseSemigroup (SemidirectProduct N S φ hφ) where
  star x := ⟨φ (star x.right) (star x.left), star x.right⟩
  star_involutive x := SemidirectProduct.ext (by
    change φ (star (star x.right)) (star (φ (star x.right) (star x.left))) = x.left
    have hmap := InverseSemigroup.map_star (φ (star x.right)) (star x.left)
    rw [star_star, ← hmap, star_star, ← hφ x.right (star x.right) x.left]
    exact bijective_action_id_of_idempotent φ hφ hBij
      (InverseSemigroup.mul_star_self_mem_idempotents x.right) x.left) (star_star x.right)
  star_mul x y := SemidirectProduct.ext (by
    change φ (star (x.right * y.right)) (star (x.left * φ x.right y.left)) =
      φ (star y.right) (star y.left) * φ (star y.right) (φ (star x.right) (star x.left))
    have hmap := InverseSemigroup.map_star (φ x.right) y.left
    rw [star_mul, star_mul, hφ (star y.right) (star x.right), ← hmap,
      map_mul (φ (star x.right)), ← map_mul (φ (star y.right))]
    have h_id : φ (star x.right) (φ x.right (star y.left)) = star y.left := by
      rw [← hφ (star x.right) x.right (star y.left)]
      exact bijective_action_id_of_idempotent φ hφ hBij
        (InverseSemigroup.star_mul_self_mem_idempotents x.right) (star y.left)
    rw [h_id]) (star_mul x.right y.right)
  mul_star_mul_self x := SemidirectProduct.ext (by
    change x.left * φ x.right (φ (star x.right) (star x.left)) *
      φ (x.right * star x.right) x.left = x.left
    have h1 : φ x.right (φ (star x.right) (star x.left)) = star x.left := by
      rw [← hφ x.right (star x.right) (star x.left)]
      exact bijective_action_id_of_idempotent φ hφ hBij
        (InverseSemigroup.mul_star_self_mem_idempotents x.right) (star x.left)
    have h2 : φ (x.right * star x.right) x.left = x.left :=
      bijective_action_id_of_idempotent φ hφ hBij
        (InverseSemigroup.mul_star_self_mem_idempotents x.right) x.left
    rw [h1, h2, InverseSemigroup.mul_star_mul_self])
    (InverseSemigroup.mul_star_mul_self x.right)
  comm_of_idempotent {e f} he hf := by
    have he2 : e.right * e.right = e.right := congrArg right he
    have hf2 : f.right * f.right = f.right := congrArg right hf
    have he1 : e.left * e.left = e.left := by
      simpa only [mul_left, bijective_action_id_of_idempotent φ hφ hBij he2]
        using congrArg left he
    have hf1 : f.left * f.left = f.left := by
      simpa only [mul_left, bijective_action_id_of_idempotent φ hφ hBij hf2]
        using congrArg left hf
    exact SemidirectProduct.ext
      (by simp only [mul_left, bijective_action_id_of_idempotent φ hφ hBij he2,
            bijective_action_id_of_idempotent φ hφ hBij hf2]
          exact InverseSemigroup.comm_of_idempotent he1 hf1)
      (by simp only [mul_right]; exact InverseSemigroup.comm_of_idempotent he2 hf2)

/-- Left coordinate of `star x` under `Semigroup.SemidirectProduct.toInverseSemigroup`. -/
theorem star_left (φ : S → N →ₙ* N)
    (hφ : ∀ a b : S, ∀ n : N, φ (a * b) n = φ a (φ b n))
    (hBij : ∀ u : S, Function.Bijective (φ u)) (x : SemidirectProduct N S φ hφ) :
    (@Star.star _ (toInverseSemigroup φ hφ hBij).toStar x).left =
      φ (star x.right) (star x.left) := rfl

/-- Right coordinate of `star x` under `Semigroup.SemidirectProduct.toInverseSemigroup`. -/
theorem star_right (φ : S → N →ₙ* N)
    (hφ : ∀ a b : S, ∀ n : N, φ (a * b) n = φ a (φ b n))
    (hBij : ∀ u : S, Function.Bijective (φ u)) (x : SemidirectProduct N S φ hφ) :
    (@Star.star _ (toInverseSemigroup φ hφ hBij).toStar x).right = star x.right := rfl

end InverseSemigroup

end SemidirectProduct

private lemma hasUniqueInverses_of_surjective {M N : Type*} [Semigroup M] [Semigroup N]
    (ψ : M →ₙ* N) (hSurj : Function.Surjective ψ) (hM : HasUniqueInverses M) :
    HasUniqueInverses N := by
  have hRegM := (hasUniqueInverses_iff_isRegular_and_comm.mp hM).1
  have hCommM := (hasUniqueInverses_iff_isRegular_and_comm.mp hM).2
  rw [hasUniqueInverses_iff_isRegular_and_comm]
  refine ⟨fun b ↦ ?_, fun e₁ e₂ he₁ he₂ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := hSurj b
    obtain ⟨c, hc⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp (hRegM a)
    exact isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mpr ⟨ψ c, hc.map ψ⟩
  · have liftIdem : ∀ {e : N}, IsIdempotentElem e → ∃ f : M, IsIdempotentElem f ∧ ψ f = e :=
      fun {e} he ↦ by
        obtain ⟨x, hx⟩ := hSurj e
        obtain ⟨y, hy⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp (hRegM (x * x))
        refine ⟨x * y * x, ?_, ?_⟩
        · change (x * y * x) * (x * y * x) = x * y * x
          calc (x * y * x) * (x * y * x) = x * (y * (x * x) * y) * x := by simp only [mul_assoc]
            _ = x * y * x := by rw [(isSemigroupInverse_iff.mp hy).2]
        · calc ψ (x * y * x) = (e * e) * ψ y * (e * e) := by rw [map_mul, map_mul, hx, he.eq]
            _ = ψ ((x * x) * y * (x * x)) := by simp only [map_mul, hx, mul_assoc]
            _ = e := by rw [(isSemigroupInverse_iff.mp hy).1, map_mul, hx, he.eq]
    obtain ⟨f₁, hf₁, rfl⟩ := liftIdem he₁; obtain ⟨f₂, hf₂, rfl⟩ := liftIdem he₂
    rw [← map_mul, ← map_mul, hCommM hf₁ hf₂]

private lemma map_eq_id_of_hasUniqueInverses {N S : Type*} [Semigroup N] [Semigroup S]
    (φ : S → N →ₙ* N) (hφ : ∀ a b : S, ∀ n : N, φ (a * b) n = φ a (φ b n))
    (hProd : HasUniqueInverses (SemidirectProduct N S φ hφ))
    (hS : HasUniqueInverses S) {e : S} (he : e * e = e) (x : N) : φ e x = x := by
  obtain ⟨⟨y, v⟩, hInv, -⟩ := hProd ⟨x, e⟩
  have hv : v = e := (hS e).unique
    ⟨congrArg SemidirectProduct.right hInv.1, congrArg SemidirectProduct.right hInv.2⟩
    ⟨by rw [he, he], by rw [he, he]⟩
  rcases hv with rfl
  have hInv1 := congrArg SemidirectProduct.left hInv.1
  have hIdem : ∀ z : N, φ v (φ v z) = φ v z := fun z ↦ by rw [← hφ v v z, he]
  have hAlt : IsSemigroupInverse (⟨y, v⟩ : SemidirectProduct N S φ hφ) ⟨φ v x, v⟩ := by
    refine ⟨SemidirectProduct.ext ?_ (by simp only [SemidirectProduct.mul_right, he]),
      SemidirectProduct.ext ?_ (by simp only [SemidirectProduct.mul_right, he])⟩
    · change (y * φ v (φ v x)) * φ (v * v) y = y
      rw [hIdem x]
      exact congrArg SemidirectProduct.left hInv.2
    · change (φ v x * φ v y) * φ (v * v) (φ v x) = φ v x
      rw [he, ← hIdem y, ← map_mul (φ v), ← map_mul (φ v)]
      exact congrArg (φ v) (by simpa only [SemidirectProduct.mul_left,
        SemidirectProduct.mul_right, he] using hInv1)
  exact congrArg SemidirectProduct.left ((hProd ⟨y, v⟩).unique hAlt hInv.symm)

/-- **Preston's characterization**: for nonempty semigroups `N` and `S` and an action
`φ : S → N →ₙ* N` satisfying `φ (a * b) n = φ a (φ b n)`, the semidirect product
`SemidirectProduct N S φ hφ` has unique semigroup inverses if and only if both `N` and `S` have
unique semigroup inverses and every `φ u` is bijective. -/
theorem hasUniqueInverses_semidirectProduct_iff {N S : Type*} [Semigroup N] [Semigroup S]
    [hNeN : Nonempty N] [hNeS : Nonempty S] (φ : S → N →ₙ* N)
    (hφ : ∀ a b : S, ∀ n : N, φ (a * b) n = φ a (φ b n)) :
    HasUniqueInverses (SemidirectProduct N S φ hφ) ↔
      HasUniqueInverses N ∧ HasUniqueInverses S ∧ ∀ u : S, Function.Bijective (φ u) := by
  refine ⟨fun hProd ↦ ?_, fun ⟨hN, hS, hBij⟩ ↦ ?_⟩
  · -- Step 1: Project to `S` to deduce `HasUniqueInverses S`.
    have hn₀ : N := Classical.choice hNeN
    let rightHom : SemidirectProduct N S φ hφ →ₙ* S := ⟨SemidirectProduct.right, fun _ _ ↦ rfl⟩
    have hS := hasUniqueInverses_of_surjective rightHom (fun u ↦ ⟨⟨hn₀, u⟩, rfl⟩) hProd
    -- Step 2: Show idempotents of `S` act trivially on `N`, hence every `φ u` is bijective.
    have hId : ∀ {e : S}, e * e = e → ∀ x : N, φ e x = x :=
      fun {e} he x ↦ map_eq_id_of_hasUniqueInverses φ hφ hProd hS he x
    have hBij : ∀ u : S, Function.Bijective (φ u) := fun u ↦ by
      obtain ⟨v, hv, -⟩ := hS u
      refine Function.bijective_iff_has_inverse.mpr ⟨φ v, fun x ↦ ?_, fun x ↦ ?_⟩
      · rw [← hφ v u x]; exact hId hv.mul_left_idempotent x
      · rw [← hφ u v x]; exact hId hv.mul_right_idempotent x
    -- Step 3: Embed `N` along an idempotent slice `n ↦ (n, e)` to deduce `HasUniqueInverses N`.
    have hN : HasUniqueInverses N := fun a ↦ by
      obtain ⟨s₀⟩ := hNeS; obtain ⟨s₀', hs₀', -⟩ := hS s₀
      let e : S := s₀ * s₀'; have he : e * e = e := hs₀'.mul_right_idempotent
      let incl : N →ₙ* SemidirectProduct N S φ hφ :=
        ⟨fun n ↦ ⟨n, e⟩, fun x y ↦ SemidirectProduct.ext (by simp [hId he]) he.symm⟩
      obtain ⟨⟨b, v⟩, hb, -⟩ := hProd ⟨a, e⟩
      have hv : v = e := (hS e).unique
        ⟨congrArg SemidirectProduct.right hb.1, congrArg SemidirectProduct.right hb.2⟩
        ⟨by rw [he, he], by rw [he, he]⟩
      rcases hv with rfl
      refine ⟨b, ⟨?_, ?_⟩, fun b' hb' ↦ ?_⟩
      · simpa only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, he, hId he]
          using congrArg SemidirectProduct.left hb.1
      · simpa only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, he, hId he]
          using congrArg SemidirectProduct.left hb.2
      · exact congrArg SemidirectProduct.left ((hProd ⟨a, e⟩).unique (hb'.map incl) hb)
    exact ⟨hN, hS, hBij⟩
  · -- Step 4: Construct the inverse semigroup structure from `(hN, hS, hBij)`.
    let _ := hN.toInverseSemigroup; let _ := hS.toInverseSemigroup
    let _ := SemidirectProduct.toInverseSemigroup φ hφ hBij
    exact InverseSemigroup.hasUniqueInverses _

end Semigroup

end PrestonSemidirect

/-! ### 4. Concrete Witnesses and Non-Vacuity Examples -/

section ConcreteWitnesses

namespace AddInverseSemigroup

private lemma not_naturalLE_of_single_eq {p q : InverseSemigroup.PartialPerm ℕ} {i j : ℕ}
    (hij : i ≠ j) (hp : p.toPEquiv = PEquiv.single i i) (hq : q.toPEquiv = PEquiv.single j j)
    (hp_idem : Additive.ofMul p ∈ idempotents (Additive (InverseSemigroup.PartialPerm ℕ)))
    (hq_idem : Additive.ofMul q ∈ idempotents (Additive (InverseSemigroup.PartialPerm ℕ))) :
    ¬ NaturalLE (Additive.ofMul p) (Additive.ofMul q) := fun h ↦ by
  rw [naturalLE_idempotents_iff hp_idem hq_idem] at h
  have hi := congrArg (fun x : Additive (InverseSemigroup.PartialPerm ℕ) ↦ x.toMul.toPEquiv i) h
  have hmem : i ∈ (p.toPEquiv.trans q.toPEquiv) i := by
    change i ∈ (Additive.ofMul p + Additive.ofMul q).toMul.toPEquiv i
    rw [← hi]; change i ∈ p.toPEquiv i; rw [hp]; exact PEquiv.mem_single i i
  rw [hp, hq, PEquiv.mem_trans] at hmem
  obtain ⟨k, hk1, hk2⟩ := hmem
  simp only [PEquiv.mem_single_iff] at hk1 hk2
  exact hij (hk1.2.symm.trans hk2.1)

/-- Nontrivial witness for `AddInverseSemigroup.NaturalLE` on
`Additive (InverseSemigroup.PartialPerm ℕ)`: there exist strictly ordered elements `a < b` as well
as two incomparable idempotents. -/
theorem exists_nontrivial_naturalLE_witness :
    Nontrivial (Additive (InverseSemigroup.PartialPerm ℕ)) ∧
      (∃ a b : Additive (InverseSemigroup.PartialPerm ℕ),
        a ≠ b ∧ NaturalLE a b ∧ ¬ NaturalLE b a) ∧
      (∃ e₁ e₂ : Additive (InverseSemigroup.PartialPerm ℕ),
        e₁ ∈ idempotents _ ∧ e₂ ∈ idempotents _ ∧ ¬ NaturalLE e₁ e₂ ∧ ¬ NaturalLE e₂ e₁) := by
  let a : Additive (InverseSemigroup.PartialPerm ℕ) :=
    Additive.ofMul InverseSemigroup.PartialPerm.id0
  let b : Additive (InverseSemigroup.PartialPerm ℕ) :=
    Additive.ofMul ⟨PEquiv.refl ℕ⟩
  let e₂ : Additive (InverseSemigroup.PartialPerm ℕ) :=
    Additive.ofMul InverseSemigroup.PartialPerm.id1
  have hab_ne : a ≠ b := fun h ↦ by
    have h1 := congrArg (fun x : Additive (InverseSemigroup.PartialPerm ℕ) ↦
      x.toMul.toPEquiv 1) h
    change InverseSemigroup.PartialPerm.id0.toPEquiv 1 = (PEquiv.refl ℕ) 1 at h1
    rw [InverseSemigroup.PartialPerm.toPEquiv_id0] at h1
    simp [PEquiv.single] at h1
  have ha_idem : a ∈ idempotents (Additive (InverseSemigroup.PartialPerm ℕ)) :=
    Additive.ext InverseSemigroup.PartialPerm.id0_mem_idempotents
  have he₂_idem : e₂ ∈ idempotents (Additive (InverseSemigroup.PartialPerm ℕ)) :=
    Additive.ext InverseSemigroup.PartialPerm.id1_mem_idempotents
  have hb_idem : b ∈ idempotents (Additive (InverseSemigroup.PartialPerm ℕ)) :=
    Additive.ext (InverseSemigroup.PartialPerm.ext (PEquiv.refl_trans _))
  have hab : NaturalLE a b := by
    rw [naturalLE_idempotents_iff ha_idem hb_idem]
    exact Additive.ext (InverseSemigroup.PartialPerm.ext (PEquiv.trans_refl _).symm)
  have hba : ¬ NaturalLE b a := fun h ↦ hab_ne (NaturalLE.antisymm hab h)
  have hae₂ : ¬ NaturalLE a e₂ := not_naturalLE_of_single_eq (by decide)
    InverseSemigroup.PartialPerm.toPEquiv_id0 InverseSemigroup.PartialPerm.toPEquiv_id1
    ha_idem he₂_idem
  have he₂a : ¬ NaturalLE e₂ a := not_naturalLE_of_single_eq (by decide)
    InverseSemigroup.PartialPerm.toPEquiv_id1 InverseSemigroup.PartialPerm.toPEquiv_id0
    he₂_idem ha_idem
  exact ⟨⟨⟨a, b, hab_ne⟩⟩, ⟨a, b, hab_ne, hab, hba⟩, ⟨a, e₂, ha_idem, he₂_idem, hae₂, he₂a⟩⟩

end AddInverseSemigroup

namespace Semigroup.SemidirectProduct

private lemma partialPerm_conj_cancel (σ τ : Equiv.Perm ℕ) (h : σ.trans τ = Equiv.refl ℕ)
    (p : InverseSemigroup.PartialPerm ℕ) :
    (⟨σ.toPEquiv⟩ : InverseSemigroup.PartialPerm ℕ) * (⟨τ.toPEquiv⟩ * p * ⟨σ.toPEquiv⟩) *
      ⟨τ.toPEquiv⟩ = p := by
  apply InverseSemigroup.PartialPerm.ext
  simp only [InverseSemigroup.PartialPerm.toPEquiv_mul, ← PEquiv.trans_assoc,
    ← Equiv.toPEquiv_trans, h, Equiv.toPEquiv_refl, PEquiv.refl_trans]
  rw [PEquiv.trans_assoc, ← Equiv.toPEquiv_trans, h, Equiv.toPEquiv_refl, PEquiv.trans_refl]

private def permConjAut (σ : Equiv.Perm ℕ) : MulAut (InverseSemigroup.PartialPerm ℕ) where
  toFun p := ⟨σ.symm.toPEquiv⟩ * p * ⟨σ.toPEquiv⟩
  invFun p := ⟨σ.toPEquiv⟩ * p * ⟨σ.symm.toPEquiv⟩
  left_inv p := partialPerm_conj_cancel σ σ.symm (Equiv.self_trans_symm σ) p
  right_inv p := partialPerm_conj_cancel σ.symm σ (Equiv.symm_trans_self σ) p
  map_mul' p q := by
    apply InverseSemigroup.PartialPerm.ext
    simp only [InverseSemigroup.PartialPerm.toPEquiv_mul, PEquiv.trans_assoc]
    congr 1; rw [← PEquiv.trans_assoc σ.toPEquiv, ← Equiv.toPEquiv_trans,
      Equiv.self_trans_symm, Equiv.toPEquiv_refl, PEquiv.refl_trans]

/-- There exists a nontrivial, non-group `InverseSemigroup` semidirect product of `PartialPerm ℕ`
by `GroupAsInverseSemigroup (Equiv.Perm ℕ)` with a nontrivial action. -/
theorem exists_nontrivial_nonGroup_inverseSemigroup :
    ∃ (φ : GroupAsInverseSemigroup (Equiv.Perm ℕ) →
        InverseSemigroup.PartialPerm ℕ →ₙ* InverseSemigroup.PartialPerm ℕ)
      (hφ : ∀ a b n, φ (a * b) n = φ a (φ b n)),
      Nontrivial (SemidirectProduct (InverseSemigroup.PartialPerm ℕ)
        (GroupAsInverseSemigroup (Equiv.Perm ℕ)) φ hφ) ∧
      HasUniqueInverses (SemidirectProduct (InverseSemigroup.PartialPerm ℕ)
        (GroupAsInverseSemigroup (Equiv.Perm ℕ)) φ hφ) ∧
      (∃ u x, φ u x ≠ x) ∧
      ∃ e₁ e₂ : SemidirectProduct (InverseSemigroup.PartialPerm ℕ)
          (GroupAsInverseSemigroup (Equiv.Perm ℕ)) φ hφ,
        e₁ * e₁ = e₁ ∧ e₂ * e₂ = e₂ ∧ e₁ ≠ e₂ := by
  let φ : GroupAsInverseSemigroup (Equiv.Perm ℕ) →
      InverseSemigroup.PartialPerm ℕ →ₙ* InverseSemigroup.PartialPerm ℕ :=
    fun σ ↦ (permConjAut σ.val).toMulHom
  have hφ : ∀ a b n, φ (a * b) n = φ a (φ b n) := fun σ τ p ↦ by
    apply InverseSemigroup.PartialPerm.ext
    change ((σ.val * τ.val).symm.toPEquiv.trans p.toPEquiv).trans (σ.val * τ.val).toPEquiv =
      (σ.val.symm.toPEquiv.trans
        ((τ.val.symm.toPEquiv.trans p.toPEquiv).trans τ.val.toPEquiv)).trans σ.val.toPEquiv
    rw [show (σ.val * τ.val).symm = σ.val.symm.trans τ.val.symm from rfl,
      show σ.val * τ.val = τ.val.trans σ.val from rfl, Equiv.toPEquiv_trans, Equiv.toPEquiv_trans]
    simp only [PEquiv.trans_assoc]
  let P := SemidirectProduct (InverseSemigroup.PartialPerm ℕ)
    (GroupAsInverseSemigroup (Equiv.Perm ℕ)) φ hφ
  let e₁ : P := ⟨InverseSemigroup.PartialPerm.id0, ⟨1⟩⟩
  let e₂ : P := ⟨InverseSemigroup.PartialPerm.id1, ⟨1⟩⟩
  have he_ne : e₁ ≠ e₂ := fun h ↦
    InverseSemigroup.PartialPerm.id0_ne_id1 (congrArg SemidirectProduct.left h)
  have hid : ∀ p : InverseSemigroup.PartialPerm ℕ,
      permConjAut (1 : Equiv.Perm ℕ) p = p := fun p ↦ by
    apply InverseSemigroup.PartialPerm.ext
    change ((Equiv.refl ℕ).toPEquiv.trans p.toPEquiv).trans (Equiv.refl ℕ).toPEquiv = p.toPEquiv
    rw [Equiv.toPEquiv_refl, PEquiv.refl_trans, PEquiv.trans_refl]
  have he₁ : e₁ * e₁ = e₁ := SemidirectProduct.ext (by
    change _ * permConjAut 1 _ = _; rw [hid]
    exact InverseSemigroup.PartialPerm.id0_mem_idempotents) rfl
  have he₂ : e₂ * e₂ = e₂ := SemidirectProduct.ext (by
    change _ * permConjAut 1 _ = _; rw [hid]
    exact InverseSemigroup.PartialPerm.id1_mem_idempotents) rfl
  have hact : φ ⟨Equiv.swap 0 1⟩ InverseSemigroup.PartialPerm.id0 ≠
      InverseSemigroup.PartialPerm.id0 := fun h ↦ by
    have h0 := congrArg (fun p : InverseSemigroup.PartialPerm ℕ ↦ p.toPEquiv 1) h
    have hmem : (1 : ℕ) ∈ (φ ⟨Equiv.swap 0 1⟩ InverseSemigroup.PartialPerm.id0).toPEquiv 1 := by
      change (1 : ℕ) ∈ (((Equiv.swap (0 : ℕ) 1).symm.toPEquiv.trans
        InverseSemigroup.PartialPerm.id0.toPEquiv).trans (Equiv.swap (0 : ℕ) 1).toPEquiv) 1
      refine (PEquiv.mem_trans _ _ _ _).mpr ⟨0, (PEquiv.mem_trans _ _ _ _).mpr ⟨0, ?_, ?_⟩, ?_⟩
      · simp [Equiv.toPEquiv_apply]
      · rw [InverseSemigroup.PartialPerm.toPEquiv_id0]; exact PEquiv.mem_single 0 0
      · simp [Equiv.toPEquiv_apply]
    rw [h0, InverseSemigroup.PartialPerm.toPEquiv_id0] at hmem; simp [PEquiv.single] at hmem
  have hBij : ∀ u : GroupAsInverseSemigroup (Equiv.Perm ℕ), Function.Bijective (φ u) :=
    fun u ↦ (permConjAut u.val).bijective
  let _ := toInverseSemigroup φ hφ hBij
  exact ⟨φ, hφ, ⟨⟨e₁, e₂, he_ne⟩⟩, InverseSemigroup.hasUniqueInverses P,
    ⟨⟨Equiv.swap 0 1⟩, InverseSemigroup.PartialPerm.id0, hact⟩, e₁, e₂, he₁, he₂, he_ne⟩

/-- Counterexample showing bijectivity of `φ u` is essential in Preston's characterization:
both factors `Multiplicative ℤ` have unique inverses, yet the semidirect product by the constant
identity endomorphism does not. -/
theorem exists_nonInverse_of_inverse_factors :
    ∃ (φ : Multiplicative ℤ → Multiplicative ℤ →ₙ* Multiplicative ℤ)
      (hφ : ∀ a b n, φ (a * b) n = φ a (φ b n)),
      HasUniqueInverses (Multiplicative ℤ) ∧
      (∃ u, ¬ Function.Bijective (φ u)) ∧
      ¬ HasUniqueInverses (SemidirectProduct (Multiplicative ℤ) (Multiplicative ℤ) φ hφ) := by
  let φ : Multiplicative ℤ → Multiplicative ℤ →ₙ* Multiplicative ℤ :=
    fun _ ↦ ⟨fun _ ↦ 1, fun _ _ ↦ (mul_one (1 : Multiplicative ℤ)).symm⟩
  have hφ : ∀ a b n, φ (a * b) n = φ a (φ b n) := fun _ _ _ ↦ rfl
  have hnb : ¬ Function.Bijective (φ (1 : Multiplicative ℤ)) := fun h ↦ by
    have hinj : φ (1 : Multiplicative ℤ) (Multiplicative.ofAdd 0) =
        φ (1 : Multiplicative ℤ) (Multiplicative.ofAdd 1) := rfl
    exact absurd (congrArg Multiplicative.toAdd (h.injective hinj)) (by decide)
  exact ⟨φ, hφ, Group.hasUniqueInverses (Multiplicative ℤ), ⟨1, hnb⟩, fun hProd ↦
    hnb (((hasUniqueInverses_semidirectProduct_iff φ hφ).mp hProd).2.2 1)⟩

end Semigroup.SemidirectProduct

end ConcreteWitnesses
