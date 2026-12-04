/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Hyperstructure.Hyperideal
public import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
public import PaperLib.Algebra.Hyperstructure.RegularRelation
public import Mathlib.Algebra.Ring.PUnit

/-!
# Regular Relations, Normal Hyperideals, and Fundamental Rings

This module develops regular and strongly regular equivalence relations, normal hyperideals, the
Koskas--Vougiouklis--Krasner fundamental relation $\gamma^*$, and the fundamental commutative ring
`FundamentalRing R = R / γ*` on Krasner hyperrings:

1. **Regular and strongly regular relations (`Hyperop.IsRegularRel`, `Hyperop.IsStronglyRegularRel`,
   `StronglyRegularRel`)**: setwise extensions `Hyperop.RelSetBar` ($\bar{\theta}$) and
   `Hyperop.RelSetBarBar` ($\bar{\bar{\theta}}$), strong regularity implying regularity on
   total hyperoperations, bundled `StronglyRegularRel R` with `FunLike` coercion, complete lattice
   `CompleteLattice (StronglyRegularRel R)`, equivalence classes `StronglyRegularRel.equivClass`,
   and zero hyperideal `StronglyRegularRel.zeroHyperideal` ($\rho(0)$).
2. **Normal hyperideals and fundamental relation $\gamma^*$ (`Hyperideal.IsNormal`, `gammaStarRel`,
   `gammaStar`, `gammaStarZero`)**: normal hyperideals `(x + I) + {-x} ⊆ I`, equivalence with
   `x + (-x) ⊆ I` (`Hyperideal.isNormal_iff_hadd_neg_subset`), order isomorphism
   `StronglyRegularRel.orderIsoNormalHyperideal`, finite-chain relation `gammaStarRel`,
   single-hypersum characterization `gammaStar_iff_exists_haddList`, minimality `gammaStar_le`
   (`gammaStar R = ⊥`), and normality criterion `Hyperideal.isNormal_iff_gammaStarZero_le`.
3. **Quotient rings and `FundamentalRing R`**: quotient rings `StronglyRegularRel.Quotient ρ`
   and good homomorphism `StronglyRegularRel.mkHom ρ`, fundamental commutative ring
   `FundamentalRing R`, functoriality `FundamentalRing.map`, and concrete evaluations on
   `DiscreteHyper ℤ` (`FundamentalRing (DiscreteHyper ℤ) ≃+* ℤ`, `gammaStarZero = ⊥`) and
   `ℚ / ℚˣ` (`gammaStarZero = ⊤`, `FundamentalRing ≃+* PUnit`).

## Main definitions

- `Hyperop.IsRingRegularRel`, `Hyperop.IsRingStronglyRegularRel`: regular and strongly regular
  equivalence relations on hyperring-like structures `(H, hop, mul)`.
- `StronglyRegularRel`, `StronglyRegularRel.setoid`, `StronglyRegularRel.equivClass`,
  `StronglyRegularRel.zeroHyperideal`: bundled strongly regular equivalence relations on
  non-unital Krasner hyperrings, equivalence classes, and zero hyperideal $\rho(0)$.
- `Hyperideal.IsNormal`, `StronglyRegularRel.ofNormalHyperideal`,
  `StronglyRegularRel.orderIsoNormalHyperideal`: normal hyperideals and their order isomorphism
  with strongly regular equivalence relations.
- `gammaStarRel`, `gammaStar`, `gammaStarZero`: fundamental chain relation $\gamma^*$, its
  bundled strongly regular relation, and fundamental hyperideal $\gamma^*(0)$.
- `StronglyRegularRel.Quotient`, `StronglyRegularRel.mk`, `StronglyRegularRel.mkHom`,
  `FundamentalRing`, `FundamentalRing.mk`, `FundamentalRing.mkHom`, `FundamentalRing.map`:
  quotient rings modulo strongly regular relations and the functorial fundamental commutative ring.

## Main results

- `Hyperop.IsRingRegularRel.isRegularRel`, `Hyperop.IsRingStronglyRegularRel.isStronglyRegularRel`,
  `Hyperop.IsRingStronglyRegularRel.isRingRegularRel`: regularity transfer laws.
- `StronglyRegularRel.instCompleteLattice`, `StronglyRegularRel.zeroHyperideal_isNormal`,
  `Hyperideal.isNormal_iff_hadd_neg_subset`, `Hyperideal.quotientRel_iff_haddLeft_eq`:
  complete lattice on strongly regular relations and normality criteria.
- `gammaStarRel_iff_exists_haddList`, `gammaStar_iff_exists_haddList`, `gammaStar_le`,
  `gammaStar_eq_bot`, `gammaStar_map`, `Hyperideal.isNormal_iff_gammaStarZero_le`:
  single-hypersum characterization, minimality, functorial preservation, and $\gamma^*(0)$
  normality criterion.
- `StronglyRegularRel.instRingQuotient`, `StronglyRegularRel.instCommRingQuotient`,
  `StronglyRegularRel.ker_mkHom`, `FundamentalRing.instCommRing`, `FundamentalRing.map_id`,
  `FundamentalRing.map_comp`: quotient and fundamental ring structures and functoriality laws.
- `DiscreteHyper.gammaStar_iff_eq`, `DiscreteHyper.gammaStarZero_eq_bot`,
  `DiscreteHyper.hyperideal_isNormal`, `DiscreteHyper.fundamentalRingEquiv`,
  `gammaStarZero_krasnerQuotientRatTop`, `fundamentalRingKrasnerQuotientRatTopEquivPUnit`,
  `exists_fundamentalRing_discrete_and_multivalued`: discrete and multivalued realizations.

## References

- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Advances in Mathematics,
  vol. 5, Springer, 2003, `doi:10.1007/978-1-4757-3714-1`.
- B. Davvaz, *Polygroup Theory and Related Systems*, World Scientific, 2012,
  `doi:10.1142/8593`.
- S. Mirvakili and B. Davvaz, *Applications of the α*-relation to Krasner hyperrings*,
  Journal of Algebra **362** (2012), 145–156, `doi:10.1016/j.jalgebra.2012.04.011`.
- T. Vougiouklis, *$H_v$-groups defined on the same set*, Discrete Mathematics **155** (1996),
  no. 1–3, 259–265, `doi:10.1016/0012-365x(94)00390-5`.

## Tags

hyperstructure, Krasner hyperring, strongly regular relation, normal hyperideal, fundamental ring
-/

public section

universe u v w

/-! ### Section 1: Regular and Strongly Regular Relations -/

namespace Hyperop
section Relations
variable {H : Type*}

/-- Regular equivalence relation on a hyperring-like structure `(H, hop, mul)` with respect to
`Hyperop.RelSetBar` on `hop` and congruence on `mul`. -/
@[expose] def IsRingRegularRel (hop : H → H → Set H) (mul : H → H → H) (r : H → H → Prop) :
    Prop :=
  Equivalence r ∧
    ∀ ⦃a b c d : H⦄, r a b → r c d → RelSetBar r (hop a c) (hop b d) ∧ r (mul a c) (mul b d)

/-- Definitional unfolding of `Hyperop.IsRingRegularRel`. -/
lemma isRingRegularRel_def (hop : H → H → Set H) (mul : H → H → H) (r : H → H → Prop) :
    IsRingRegularRel hop mul r =
      (Equivalence r ∧
        ∀ ⦃a b c d : H⦄, r a b → r c d →
          RelSetBar r (hop a c) (hop b d) ∧ r (mul a c) (mul b d)) := rfl

/-- Unfolding equivalence for `Hyperop.IsRingRegularRel`. -/
lemma isRingRegularRel_iff {hop : H → H → Set H} {mul : H → H → H} {r : H → H → Prop} :
    IsRingRegularRel hop mul r ↔
      Equivalence r ∧
        ∀ ⦃a b c d : H⦄, r a b → r c d →
          RelSetBar r (hop a c) (hop b d) ∧ r (mul a c) (mul b d) := Iff.rfl

/-- Every hyperring-regular equivalence relation is regular for the underlying hyperoperation
`hop` in the sense of `Hyperop.IsRegularRel`. -/
theorem IsRingRegularRel.isRegularRel {hop : H → H → Set H} {mul : H → H → H}
    {r : H → H → Prop} (hr : IsRingRegularRel hop mul r) : IsRegularRel hop r :=
  fun _ _ x hab ↦ ⟨(hr.2 hab (hr.1.refl x)).1, (hr.2 (hr.1.refl x) hab).1⟩

/-- Strongly regular equivalence relation on a hyperring-like structure `(H, hop, mul)` with
respect to `Hyperop.RelSetBarBar` on `hop` and congruence on `mul`. -/
@[expose] def IsRingStronglyRegularRel (hop : H → H → Set H) (mul : H → H → H)
    (r : H → H → Prop) : Prop :=
  Equivalence r ∧
    ∀ ⦃a b c d : H⦄, r a b → r c d →
      RelSetBarBar r (hop a c) (hop b d) ∧ r (mul a c) (mul b d)

/-- Definitional unfolding of `Hyperop.IsRingStronglyRegularRel`. -/
lemma isRingStronglyRegularRel_def (hop : H → H → Set H) (mul : H → H → H) (r : H → H → Prop) :
    IsRingStronglyRegularRel hop mul r =
      (Equivalence r ∧
        ∀ ⦃a b c d : H⦄, r a b → r c d →
          RelSetBarBar r (hop a c) (hop b d) ∧ r (mul a c) (mul b d)) := rfl

/-- Unfolding equivalence for `Hyperop.IsRingStronglyRegularRel`. -/
lemma isRingStronglyRegularRel_iff {hop : H → H → Set H} {mul : H → H → H} {r : H → H → Prop} :
    IsRingStronglyRegularRel hop mul r ↔
      Equivalence r ∧
        ∀ ⦃a b c d : H⦄, r a b → r c d →
          RelSetBarBar r (hop a c) (hop b d) ∧ r (mul a c) (mul b d) := Iff.rfl

/-- Every hyperring-strongly-regular equivalence relation is strongly regular for the underlying
hyperoperation `hop` in the sense of `Hyperop.IsStronglyRegularRel`. -/
theorem IsRingStronglyRegularRel.isStronglyRegularRel {hop : H → H → Set H} {mul : H → H → H}
    {r : H → H → Prop} (hs : IsRingStronglyRegularRel hop mul r) : IsStronglyRegularRel hop r :=
  fun _ _ x hab ↦ ⟨(hs.2 hab (hs.1.refl x)).1, (hs.2 (hs.1.refl x) hab).1⟩

/-- Every strongly regular equivalence relation on `(H, hop, mul)` with total `hop` is regular. -/
theorem IsRingStronglyRegularRel.isRingRegularRel {hop : H → H → Set H} {mul : H → H → H}
    {r : H → H → Prop} (ht : IsTotal hop) (hs : IsRingStronglyRegularRel hop mul r) :
    IsRingRegularRel hop mul r :=
  ⟨hs.1, fun {a b c d} hab hcd ↦
    let ⟨hd, hm⟩ := hs.2 hab hcd; ⟨hd.toRelSetBar (ht a c) (ht b d), hm⟩⟩

end Relations
end Hyperop

/-- Bundled strongly regular equivalence relation on a non-unital Krasner hyperring `R`. -/
@[expose] def StronglyRegularRel (R : Type u) [NonUnitalKrasnerHyperring R] : Type u :=
  { r : R → R → Prop // Hyperop.IsRingStronglyRegularRel HyperAdd.hadd (· * ·) r }

namespace PaperLib
namespace StronglyRegularRel
section NonUnital
variable {R : Type u} [NonUnitalKrasnerHyperring R]

/-- Constructs a bundled `StronglyRegularRel R` from a binary relation and a proof of strong
regularity. -/
@[expose] def ofRel (r : R → R → Prop)
    (h : Hyperop.IsRingStronglyRegularRel HyperAdd.hadd (· * ·) r) : StronglyRegularRel R :=
  ⟨r, h⟩

/-- Underlying binary relation on `R`. -/
@[expose] def r (ρ : StronglyRegularRel R) : R → R → Prop := ρ.1

/-- Proof that `PaperLib.StronglyRegularRel.r ρ` is an equivalence relation strongly compatible
with `+` and `*`. -/
theorem isStronglyRegular (ρ : StronglyRegularRel R) :
    Hyperop.IsRingStronglyRegularRel HyperAdd.hadd (· * ·) (r ρ) := ρ.2

end NonUnital
end StronglyRegularRel
end PaperLib

namespace StronglyRegularRel
section NonUnital
variable {R : Type u} [NonUnitalKrasnerHyperring R] {ρ σ : StronglyRegularRel R} {x y z : R}

/-- `FunLike` coercion from `StronglyRegularRel R` to `R → R → Prop`. -/
instance instFunLike : FunLike (StronglyRegularRel R) R (R → Prop) where
  coe ρ := PaperLib.StronglyRegularRel.r ρ
  coe_injective _ _ h := Subtype.ext h

/-- The underlying relation `PaperLib.StronglyRegularRel.r ρ` coincides with its `FunLike`
coercion. -/
@[simp] theorem rel_eq_coe (ρ : StronglyRegularRel R) :
    PaperLib.StronglyRegularRel.r ρ = ρ := rfl

/-- Evaluation of `PaperLib.StronglyRegularRel.ofRel r h` at `(x, y)`. -/
@[simp, grind =] theorem ofRel_apply (r : R → R → Prop)
    (h : Hyperop.IsRingStronglyRegularRel HyperAdd.hadd (· * ·) r) (x y : R) :
    (PaperLib.StronglyRegularRel.ofRel r h) x y ↔ r x y := Iff.rfl

/-- Extensionality for strongly regular relations. -/
@[ext] theorem ext (h : ∀ x y : R, ρ x y ↔ σ x y) : ρ = σ :=
  DFunLike.ext _ _ fun x ↦ funext fun y ↦ propext (h x y)

/-- Underlying `Setoid R` of a strongly regular relation. -/
@[expose] def setoid (ρ : StronglyRegularRel R) : Setoid R :=
  ⟨ρ, (PaperLib.StronglyRegularRel.isStronglyRegular ρ).1⟩

/-- Reflexivity of `ρ : StronglyRegularRel R`. -/
protected theorem refl (ρ : StronglyRegularRel R) (x : R) : ρ x x :=
  (PaperLib.StronglyRegularRel.isStronglyRegular ρ).1.refl x

/-- Symmetry of `ρ : StronglyRegularRel R`. -/
protected theorem symm (ρ : StronglyRegularRel R) (h : ρ x y) : ρ y x :=
  (PaperLib.StronglyRegularRel.isStronglyRegular ρ).1.symm h

/-- Transitivity of `ρ : StronglyRegularRel R`. -/
protected theorem trans (ρ : StronglyRegularRel R) (h₁ : ρ x y) (h₂ : ρ y z) : ρ x z :=
  (PaperLib.StronglyRegularRel.isStronglyRegular ρ).1.trans h₁ h₂

/-- Strong additive compatibility of `ρ : StronglyRegularRel R`. -/
theorem hadd_strong (ρ : StronglyRegularRel R) {a b c d : R} (hab : ρ a b) (hcd : ρ c d) :
    Hyperop.RelSetBarBar ρ (HyperAdd.hadd a c) (HyperAdd.hadd b d) :=
  ((PaperLib.StronglyRegularRel.isStronglyRegular ρ).2 hab hcd).1

/-- Multiplicative compatibility of `ρ : StronglyRegularRel R`. -/
theorem mul_reg (ρ : StronglyRegularRel R) {a b c d : R} (hab : ρ a b) (hcd : ρ c d) :
    ρ (a * c) (b * d) :=
  ((PaperLib.StronglyRegularRel.isStronglyRegular ρ).2 hab hcd).2

/-- Every strongly regular relation on `R` is hyperring-regular. -/
theorem isRegularRel (ρ : StronglyRegularRel R) :
    Hyperop.IsRingRegularRel HyperAdd.hadd (· * ·) ρ :=
  (PaperLib.StronglyRegularRel.isStronglyRegular ρ).isRingRegularRel Polygroup.hadd_nonempty

/-- Unary negation compatibility of `ρ : StronglyRegularRel R`. -/
theorem neg_reg (ρ : StronglyRegularRel R) (hxy : ρ x y) : ρ (-x) (-y) := by
  obtain ⟨w, hw⟩ := Polygroup.hadd_nonempty x (-y)
  have hw0 : ρ w 0 := ρ.hadd_strong hxy (ρ.refl (-y)) w hw 0 (Polygroup.zero_mem_hadd_neg y)
  have hyx : ρ (-y) (-x) :=
    ρ.hadd_strong (ρ.refl (-x)) hw0 (-y) (Polygroup.mem_hadd_rev hw).2 (-x) (by simp)
  exact ρ.symm hyx

/-- Partial order on `StronglyRegularRel R` by relation implication (`ρ ≤ σ`). -/
instance instPartialOrder : PartialOrder (StronglyRegularRel R) where
  le ρ σ := ∀ ⦃x y : R⦄, ρ x y → σ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

/-- Definitional characterization of `ρ ≤ σ` as pointwise implication. -/
theorem le_def : ρ ≤ σ ↔ ∀ ⦃x y : R⦄, ρ x y → σ x y := Iff.rfl

/-- Arbitrary infimum of strongly regular relations. -/
instance instInfSet : InfSet (StronglyRegularRel R) where
  sInf S := PaperLib.StronglyRegularRel.ofRel (fun x y ↦ ∀ ρ ∈ S, ρ x y)
    ⟨⟨fun x ρ _ ↦ ρ.refl x, fun h ρ hρ ↦ ρ.symm (h ρ hρ),
        fun h₁ h₂ ρ hρ ↦ ρ.trans (h₁ ρ hρ) (h₂ ρ hρ)⟩,
      fun {_ _ _ _} hab hcd ↦
        ⟨fun u hu v hv ρ hρ ↦ ρ.hadd_strong (hab ρ hρ) (hcd ρ hρ) u hu v hv,
         fun ρ hρ ↦ ρ.mul_reg (hab ρ hρ) (hcd ρ hρ)⟩⟩

/-- Evaluation of an arbitrary infimum `sInf S` at a pair `(x, y)`. -/
@[simp] theorem sInf_apply (S : Set (StronglyRegularRel R)) (x y : R) :
    (sInf S) x y ↔ ∀ ρ ∈ S, ρ x y := Iff.rfl

/-- Complete lattice structure on `StronglyRegularRel R`. -/
instance instCompleteLattice : CompleteLattice (StronglyRegularRel R) :=
  { completeLatticeOfInf (StronglyRegularRel R) fun _ ↦
      ⟨fun _ hρ _ _ h ↦ h _ hρ, fun _ hM _ _ h _ hρ ↦ hM hρ h⟩ with
    top := PaperLib.StronglyRegularRel.ofRel (fun _ _ ↦ True)
      ⟨⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩,
        fun {_ _ _ _} _ _ ↦ ⟨fun _ _ _ _ ↦ trivial, trivial⟩⟩
    le_top := fun _ _ _ _ ↦ trivial
    inf := fun ρ σ ↦ PaperLib.StronglyRegularRel.ofRel (fun x y ↦ ρ x y ∧ σ x y)
      ⟨⟨fun x ↦ ⟨ρ.refl x, σ.refl x⟩,
          fun h ↦ ⟨ρ.symm h.1, σ.symm h.2⟩,
          fun h₁ h₂ ↦ ⟨ρ.trans h₁.1 h₂.1, σ.trans h₁.2 h₂.2⟩⟩,
        fun {_ _ _ _} hab hcd ↦
          ⟨fun u hu v hv ↦ ⟨ρ.hadd_strong hab.1 hcd.1 u hu v hv,
              σ.hadd_strong hab.2 hcd.2 u hu v hv⟩,
           ⟨ρ.mul_reg hab.1 hcd.1, σ.mul_reg hab.2 hcd.2⟩⟩⟩
    inf_le_left := fun _ _ _ _ h ↦ h.1
    inf_le_right := fun _ _ _ _ h ↦ h.2
    le_inf := fun _ _ _ h₁ h₂ _ _ h ↦ ⟨h₁ h, h₂ h⟩ }

/-- Evaluation of the universal strongly regular relation `⊤`. -/
@[simp] theorem top_apply (x y : R) : (⊤ : StronglyRegularRel R) x y ↔ True := Iff.rfl

/-- Evaluation of the meet `ρ ⊓ σ` of two strongly regular relations. -/
@[simp] theorem inf_apply (ρ σ : StronglyRegularRel R) (x y : R) :
    (ρ ⊓ σ) x y ↔ ρ x y ∧ σ x y := Iff.rfl

/-- The `ρ`-equivalence class `{y : R | ρ x y}` of an element `x : R`. -/
@[expose] def equivClass (ρ : StronglyRegularRel R) (x : R) : Set R := {y : R | ρ x y}

/-- Definitional unfolding of `StronglyRegularRel.equivClass`. -/
lemma equivClass_def (ρ : StronglyRegularRel R) (x : R) : ρ.equivClass x = {y : R | ρ x y} := rfl

/-- Membership characterization for `StronglyRegularRel.equivClass`. -/
@[simp, grind =] theorem mem_equivClass : y ∈ ρ.equivClass x ↔ ρ x y := Iff.rfl

/-- Every element belongs to its own `ρ`-equivalence class. -/
theorem self_mem_equivClass (ρ : StronglyRegularRel R) (x : R) : x ∈ ρ.equivClass x :=
  ρ.refl x

/-- The zero equivalence class `ρ(0) = {y : R | ρ 0 y}` as a two-sided hyperideal of `R`. -/
@[expose] def zeroHyperideal (ρ : StronglyRegularRel R) : Hyperideal R where
  carrier := ρ.equivClass 0
  zero_mem' := ρ.refl 0
  hadd_subset' {a b} ha hb z hz := ρ.hadd_strong ha hb 0 (by simp) z hz
  neg_mem' {a} ha := by change ρ 0 (-a); rw [← Polygroup.neg_zero]; exact ρ.neg_reg ha
  mul_left_mem' r {a} ha := by
    change ρ 0 (r * a); simpa only [mul_zero] using ρ.mul_reg (ρ.refl r) ha
  mul_right_mem' {a} r ha := by
    change ρ 0 (a * r); simpa only [zero_mul] using ρ.mul_reg ha (ρ.refl r)

/-- Underlying carrier of `ρ.zeroHyperideal` equals `ρ.equivClass 0`. -/
@[simp] theorem coe_zeroHyperideal (ρ : StronglyRegularRel R) :
    (ρ.zeroHyperideal : Set R) = ρ.equivClass 0 := rfl

/-- Membership characterization for `StronglyRegularRel.zeroHyperideal`. -/
@[simp, grind =] theorem mem_zeroHyperideal : x ∈ ρ.zeroHyperideal ↔ ρ 0 x := Iff.rfl

/-- Passing to the zero hyperideal is monotone with respect to relation inclusion. -/
theorem zeroHyperideal_mono (h : ρ ≤ σ) : ρ.zeroHyperideal ≤ σ.zeroHyperideal :=
  fun _ hx ↦ h hx

end NonUnital
end StronglyRegularRel

/-! ### Section 2: Normal Hyperideals and Fundamental Relation `γ*` -/

namespace Hyperideal
section Normal
variable {R : Type u} [NonUnitalKrasnerHyperring R] {I : Hyperideal R}

/-- A two-sided hyperideal `I` of `R` is normal if `(x + I) + {-x} ⊆ I` for every `x : R`. -/
@[expose] def IsNormal (I : Hyperideal R) : Prop :=
  ∀ x : R, haddSet (haddLeft x (I : Set R)) {(-x)} ⊆ (I : Set R)

/-- Definitional unfolding of `Hyperideal.IsNormal`. -/
lemma isNormal_def (I : Hyperideal R) :
    I.IsNormal = ∀ x : R, haddSet (haddLeft x (I : Set R)) {(-x)} ⊆ (I : Set R) := rfl

/-- Characterization of `Hyperideal.IsNormal`. -/
lemma isNormal_iff :
    I.IsNormal ↔ ∀ x : R, haddSet (haddLeft x (I : Set R)) {(-x)} ⊆ (I : Set R) := Iff.rfl

/-- A two-sided hyperideal `I` is normal if and only if `x + (-x) ⊆ I` for all `x : R`. -/
theorem isNormal_iff_hadd_neg_subset :
    I.IsNormal ↔ ∀ x : R, HyperAdd.hadd x (-x) ⊆ (I : Set R) := by
  constructor
  · intro hI x z hz
    have hx : x ∈ haddLeft x (I : Set R) := mem_haddLeft_iff.mpr ⟨0, I.zero_mem, by simp⟩
    exact hI x (mem_haddSet_iff.mpr ⟨x, hx, -x, Set.mem_singleton (-x), hz⟩)
  · intro h x z hz
    rw [← haddSet_singleton_left, AddMartyHypergroup.haddSet_assoc,
      AddCanonicalHypergroup.haddSet_comm (I : Set R) {-x}, ← AddMartyHypergroup.haddSet_assoc,
      haddSet_singleton_singleton] at hz
    exact I.haddSet_subset (h x) Set.Subset.rfl hz

/-- Coset congruence `I.toAddSubhypergroup.quotientRel x y` is equivalent to `x + I = y + I`. -/
theorem quotientRel_iff_haddLeft_eq {x y : R} :
    I.toAddSubhypergroup.quotientRel x y ↔ haddLeft x (I : Set R) = haddLeft y (I : Set R) := by
  rw [AddSubhypergroup.quotientRel_iff_mem_haddRight]
  constructor
  · intro hxy
    have hsub : ∀ {a b : R}, a ∈ haddRight (I : Set R) b →
        haddLeft a (I : Set R) ⊆ haddLeft b (I : Set R) := by
      intro a b hab
      rw [← haddSet_singleton_left, ← haddSet_singleton_left]
      have ha : {a} ⊆ haddSet (I : Set R) {b} :=
        Set.singleton_subset_iff.mpr (haddSet_singleton_right (I : Set R) b ▸ hab)
      calc haddSet {a} (I : Set R)
          ⊆ haddSet (haddSet (I : Set R) {b}) (I : Set R) := haddSet_mono ha Set.Subset.rfl
        _ = haddSet (haddSet {b} (I : Set R)) (I : Set R) := by
            rw [AddCanonicalHypergroup.haddSet_comm (I : Set R) {b}]
        _ = haddSet {b} (haddSet (I : Set R) (I : Set R)) :=
            AddMartyHypergroup.haddSet_assoc _ _ _
        _ ⊆ haddSet {b} (I : Set R) :=
            haddSet_mono Set.Subset.rfl (I.haddSet_subset Set.Subset.rfl Set.Subset.rfl)
    have hyx : y ∈ haddRight (I : Set R) x :=
      AddSubhypergroup.quotientRel_iff_mem_haddRight.mp
        (I.toAddSubhypergroup.quotientRel.symm
          (AddSubhypergroup.quotientRel_iff_mem_haddRight.mpr hxy))
    exact Set.Subset.antisymm (hsub hxy) (hsub hyx)
  · intro heq
    have hx : x ∈ haddLeft x (I : Set R) := mem_haddLeft_iff.mpr ⟨0, I.zero_mem, by simp⟩
    rw [heq] at hx
    rcases mem_haddLeft_iff.mp hx with ⟨i, hi, hxi⟩
    exact mem_haddRight_iff.mpr ⟨i, hi, AddCanonicalHypergroup.hadd_comm y i ▸ hxi⟩

end Normal
end Hyperideal

namespace StronglyRegularRel
section NormalCorrespondence
variable {R : Type u} [NonUnitalKrasnerHyperring R]

/-- The zero hyperideal `ρ.zeroHyperideal` of any strongly regular relation is normal. -/
theorem zeroHyperideal_isNormal (ρ : StronglyRegularRel R) : ρ.zeroHyperideal.IsNormal :=
  Hyperideal.isNormal_iff_hadd_neg_subset.mpr fun x z hz ↦
    ρ.hadd_strong (ρ.refl x) (ρ.refl (-x)) 0 (Polygroup.zero_mem_hadd_neg x) z hz

/-- Every normal hyperideal `I` induces a strongly regular relation via coset congruence. -/
@[expose] def ofNormalHyperideal (I : Hyperideal R) (hI : I.IsNormal) : StronglyRegularRel R :=
  PaperLib.StronglyRegularRel.ofRel I.toAddSubhypergroup.quotientRel
    ⟨I.toAddSubhypergroup.quotientRel.iseqv, fun {a b c d} hab hcd ↦ by
      refine ⟨fun u hu v hv ↦ ?_, Hyperideal.quotientRel_mul hab hcd⟩
      rw [AddSubhypergroup.quotientRel_iff_mem_haddRight, ← haddSet_singleton_right] at hab hcd
      have hu' : u ∈ haddSet (haddSet (I : Set R) {b}) (haddSet (I : Set R) {d}) := by
        rw [← haddSet_singleton_singleton] at hu
        exact haddSet_mono (Set.singleton_subset_iff.mpr hab) (Set.singleton_subset_iff.mpr hcd) hu
      rw [AddCanonicalHypergroup.haddSet_haddSet_comm, haddSet_singleton_singleton] at hu'
      rcases mem_haddSet_iff.mp (haddSet_mono (I.haddSet_subset Set.Subset.rfl Set.Subset.rfl)
        Set.Subset.rfl hu') with ⟨i, hi, w, hw, huw⟩
      have huw_rel : I.toAddSubhypergroup.quotientRel u w :=
        AddSubhypergroup.quotientRel_iff_mem_haddRight.mpr (mem_haddRight_iff.mpr ⟨i, hi, huw⟩)
      have hnv : -v ∈ HyperAdd.hadd (-b) (-d) := by
        rw [← AddCanonicalHypergroup.image_neg_hadd]; exact ⟨v, hv, rfl⟩
      obtain ⟨t, ht⟩ := Polygroup.hadd_nonempty w (-v)
      have ht_set : t ∈ haddSet (HyperAdd.hadd b d) (HyperAdd.hadd (-b) (-d)) :=
        mem_haddSet_iff.mpr ⟨w, hw, -v, hnv, ht⟩
      rw [← haddSet_singleton_singleton b d, ← haddSet_singleton_singleton (-b) (-d),
        AddCanonicalHypergroup.haddSet_haddSet_comm, haddSet_singleton_singleton,
        haddSet_singleton_singleton] at ht_set
      have hnorm := Hyperideal.isNormal_iff_hadd_neg_subset.mp hI
      have htI : t ∈ (I : Set R) := I.haddSet_subset (hnorm b) (hnorm d) ht_set
      exact I.toAddSubhypergroup.quotientRel.trans huw_rel
        (AddSubhypergroup.quotientRel_iff.mpr ⟨t, ht, htI⟩)⟩

/-- Characterization of `ofNormalHyperideal I hI` as coset congruence modulo `I`. -/
@[simp, grind =] theorem ofNormalHyperideal_apply (I : Hyperideal R) (hI : I.IsNormal) (x y : R) :
    ofNormalHyperideal I hI x y ↔ I.toAddSubhypergroup.quotientRel x y := Iff.rfl

/-- Recovering a normal hyperideal as the zero class of `ofNormalHyperideal I hI`. -/
@[simp] theorem zeroHyperideal_ofNormalHyperideal (I : Hyperideal R) (hI : I.IsNormal) :
    (ofNormalHyperideal I hI).zeroHyperideal = I := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_zeroHyperideal, ofNormalHyperideal_apply, AddSubhypergroup.quotientRel_iff_mem_haddRight,
    mem_haddRight_iff]
  simp only [Polygroup.zero_mem_hadd_iff, SetLike.mem_coe]
  exact ⟨fun ⟨a, ha, hxa⟩ ↦ hxa ▸ I.neg_mem ha, fun hx ↦ ⟨-x, I.neg_mem hx, (neg_neg x).symm⟩⟩

/-- Recovering a strongly regular relation from its zero hyperideal. -/
@[simp] theorem ofNormalHyperideal_zeroHyperideal (ρ : StronglyRegularRel R) :
    ofNormalHyperideal ρ.zeroHyperideal ρ.zeroHyperideal_isNormal = ρ := by
  ext x y
  rw [ofNormalHyperideal_apply]
  constructor
  · intro h
    rcases AddSubhypergroup.quotientRel_iff.mp h with ⟨a, ha, ha0⟩
    have hx : x ∈ HyperAdd.hadd a y := by
      simpa only [neg_neg] using (Polygroup.mem_hadd_rev ha).1
    exact ρ.symm (ρ.hadd_strong (mem_zeroHyperideal.mp ha0) (ρ.refl y) y (by simp) x hx)
  · intro hxy
    obtain ⟨a, ha⟩ := Polygroup.hadd_nonempty x (-y)
    have ha0 : ρ a 0 :=
      ρ.hadd_strong hxy (ρ.refl (-y)) a ha 0 (Polygroup.zero_mem_hadd_neg y)
    exact AddSubhypergroup.quotientRel_iff.mpr ⟨a, ha, ρ.symm ha0⟩

/-- Order isomorphism between strongly regular relations on `R` and normal hyperideals of `R`. -/
@[expose] def orderIsoNormalHyperideal :
    StronglyRegularRel R ≃o {I : Hyperideal R // I.IsNormal} where
  toFun ρ := ⟨ρ.zeroHyperideal, ρ.zeroHyperideal_isNormal⟩
  invFun I := ofNormalHyperideal I.1 I.2
  left_inv ρ := ofNormalHyperideal_zeroHyperideal ρ
  right_inv I := Subtype.ext (zeroHyperideal_ofNormalHyperideal I.1 I.2)
  map_rel_iff' {ρ σ} := by
    refine ⟨fun h x y hxy ↦ ?_, fun h ↦ zeroHyperideal_mono h⟩
    have h' : ofNormalHyperideal ρ.zeroHyperideal ρ.zeroHyperideal_isNormal ≤
        ofNormalHyperideal σ.zeroHyperideal σ.zeroHyperideal_isNormal := by
      intro a b hab
      rw [ofNormalHyperideal_apply, AddSubhypergroup.quotientRel_iff_mem_haddRight] at hab ⊢
      exact haddRight_mono h hab
    rw [ofNormalHyperideal_zeroHyperideal, ofNormalHyperideal_zeroHyperideal] at h'
    exact h' hxy

end NormalCorrespondence
end StronglyRegularRel

/-- Fundamental chain relation `γ*` on a non-unital Krasner hyperring `R`. -/
@[expose] def gammaStarRel (R : Type u) [NonUnitalKrasnerHyperring R] (a b : R) : Prop :=
  ∃ (n : ℕ) (z : Fin (n + 1) → R),
    z 0 = a ∧ z (Fin.last n) = b ∧
      ∀ i : Fin n, ∃ l : List R, z i.castSucc ∈ haddList l ∧ z i.succ ∈ haddList l

/-- Definitional unfolding of `gammaStarRel`. -/
lemma gammaStarRel_def (R : Type u) [NonUnitalKrasnerHyperring R] (a b : R) :
    gammaStarRel R a b =
      ∃ (n : ℕ) (z : Fin (n + 1) → R),
        z 0 = a ∧ z (Fin.last n) = b ∧
          ∀ i : Fin n, ∃ l : List R,
            z i.castSucc ∈ haddList l ∧ z i.succ ∈ haddList l := rfl

/-- Transitivity of lying in a common finite hypersum `haddList l`. -/
lemma exists_haddList_trans {R : Type u} [NonUnitalKrasnerHyperring R] {a b c : R}
    (h₁ : ∃ l : List R, a ∈ haddList l ∧ b ∈ haddList l)
    (h₂ : ∃ l : List R, b ∈ haddList l ∧ c ∈ haddList l) :
    ∃ l : List R, a ∈ haddList l ∧ c ∈ haddList l := by
  rcases h₁ with ⟨l₁, ha, hb₁⟩; rcases h₂ with ⟨l₂, hb₂, hc⟩
  have hnb : -b ∈ haddList (l₂.map (- ·)) :=
    AddCanonicalHypergroup.image_neg_haddList l₂ ▸ ⟨b, hb₂, rfl⟩
  refine ⟨l₁ ++ (l₂.map (- ·) ++ l₂), ?_, ?_⟩
  · have h0 : (0 : R) ∈ haddList (l₂.map (- ·) ++ l₂) := by
      rw [Polygroup.haddList_append]
      exact mem_haddSet_iff.mpr ⟨-b, hnb, b, hb₂, Polygroup.zero_mem_neg_hadd b⟩
    rw [Polygroup.haddList_append]
    exact mem_haddSet_iff.mpr ⟨a, ha, 0, h0, by simp⟩
  · have h0 : (0 : R) ∈ haddList (l₁ ++ l₂.map (- ·)) := by
      rw [Polygroup.haddList_append]
      exact mem_haddSet_iff.mpr ⟨b, hb₁, -b, hnb, Polygroup.zero_mem_hadd_neg b⟩
    rw [← List.append_assoc, Polygroup.haddList_append]
    exact mem_haddSet_iff.mpr ⟨0, h0, c, hc, by simp⟩

/-- `gammaStarRel R a b` holds iff `a` and `b` lie in a common finite hypersum `haddList l`. -/
theorem gammaStarRel_iff_exists_haddList {R : Type u} [NonUnitalKrasnerHyperring R] {a b : R} :
    gammaStarRel R a b ↔ ∃ l : List R, a ∈ haddList l ∧ b ∈ haddList l := by
  constructor
  · rintro ⟨n, z, rfl, rfl, hstep⟩
    induction n with
    | zero => exact ⟨[z 0], by simp, by simp⟩
    | succ n ih =>
      exact exists_haddList_trans (ih (fun i ↦ z i.castSucc) (fun i ↦ hstep i.castSucc))
        (hstep (Fin.last n))
  · rintro ⟨l, ha, hb⟩
    refine ⟨1, fun i : Fin 2 ↦ if i = 0 then a else b, rfl, rfl, fun i ↦ ?_⟩
    rcases i with ⟨_ | _, hi⟩
    · exact ⟨l, ha, hb⟩
    · omega

/-- The fundamental strongly regular relation `γ*` on a non-unital Krasner hyperring `R`. -/
@[expose] def gammaStar (R : Type u) [NonUnitalKrasnerHyperring R] : StronglyRegularRel R :=
  PaperLib.StronglyRegularRel.ofRel (gammaStarRel R)
    ⟨⟨fun a ↦ gammaStarRel_iff_exists_haddList.mpr ⟨[a], by simp, by simp⟩,
        fun h ↦ let ⟨l, ha, hb⟩ := gammaStarRel_iff_exists_haddList.mp h
          gammaStarRel_iff_exists_haddList.mpr ⟨l, hb, ha⟩,
        fun h₁ h₂ ↦ gammaStarRel_iff_exists_haddList.mpr
          (exists_haddList_trans (gammaStarRel_iff_exists_haddList.mp h₁)
            (gammaStarRel_iff_exists_haddList.mp h₂))⟩,
      fun {a b c d} hab hcd ↦ by
        obtain ⟨l₁, ha, hb⟩ := gammaStarRel_iff_exists_haddList.mp hab
        obtain ⟨l₂, hc, hd⟩ := gammaStarRel_iff_exists_haddList.mp hcd
        refine ⟨fun u hu v hv ↦ gammaStarRel_iff_exists_haddList.mpr ⟨l₁ ++ l₂, ?_, ?_⟩, ?_⟩
        · rw [Polygroup.haddList_append]; exact mem_haddSet_iff.mpr ⟨a, ha, c, hc, hu⟩
        · rw [Polygroup.haddList_append]; exact mem_haddSet_iff.mpr ⟨b, hb, d, hd, hv⟩
        · have h₁ : ∃ l : List R, a * c ∈ haddList l ∧ b * c ∈ haddList l :=
            ⟨l₁.map (· * c),
              NonUnitalKrasnerHyperring.image_mul_right_haddList l₁ c ▸ ⟨a, ha, rfl⟩,
              NonUnitalKrasnerHyperring.image_mul_right_haddList l₁ c ▸ ⟨b, hb, rfl⟩⟩
          have h₂ : ∃ l : List R, b * c ∈ haddList l ∧ b * d ∈ haddList l :=
            ⟨l₂.map (b * ·),
              NonUnitalKrasnerHyperring.image_mul_left_haddList b l₂ ▸ ⟨c, hc, rfl⟩,
              NonUnitalKrasnerHyperring.image_mul_left_haddList b l₂ ▸ ⟨d, hd, rfl⟩⟩
          exact gammaStarRel_iff_exists_haddList.mpr (exists_haddList_trans h₁ h₂)⟩

/-- Definitional characterization of `gammaStar` via `gammaStarRel`. -/
lemma gammaStar_def (R : Type u) [NonUnitalKrasnerHyperring R] (a b : R) :
    gammaStar R a b ↔ gammaStarRel R a b := Iff.rfl

/-- `gammaStar R a b` holds iff `a` and `b` lie in a common finite hypersum `haddList l`. -/
theorem gammaStar_iff_exists_haddList {R : Type u} [NonUnitalKrasnerHyperring R] {a b : R} :
    gammaStar R a b ↔ ∃ l : List R, a ∈ haddList l ∧ b ∈ haddList l :=
  gammaStarRel_iff_exists_haddList

/-- Any two elements of the same finite hypersum `haddList l` are `ρ`-related. -/
theorem StronglyRegularRel.rel_of_mem_haddList {R : Type u} [NonUnitalKrasnerHyperring R]
    (ρ : StronglyRegularRel R) {l : List R} {x y : R}
    (hx : x ∈ haddList l) (hy : y ∈ haddList l) : ρ x y := by
  induction l generalizing x y with
  | nil =>
    rw [haddList_nil, Set.mem_singleton_iff] at hx hy; subst hx; subst hy; exact ρ.refl 0
  | cons w ws ih =>
    rw [Polygroup.haddList_cons, mem_haddLeft_iff] at hx hy
    rcases hx with ⟨x', hx', hxw⟩; rcases hy with ⟨y', hy', hyw⟩
    exact ρ.hadd_strong (ρ.refl w) (ih hx' hy') x hxw y hyw

/-- `gammaStar R` is the smallest strongly regular relation on `R`. -/
theorem gammaStar_le {R : Type u} [NonUnitalKrasnerHyperring R] (ρ : StronglyRegularRel R) :
    gammaStar R ≤ ρ := fun _ _ h ↦
  let ⟨_, ha, hb⟩ := gammaStar_iff_exists_haddList.mp h
  ρ.rel_of_mem_haddList ha hb

/-- `gammaStar R` is the bottom element `⊥` in `StronglyRegularRel R`. -/
@[simp] theorem gammaStar_eq_bot (R : Type u) [NonUnitalKrasnerHyperring R] :
    gammaStar R = ⊥ :=
  le_antisymm (gammaStar_le ⊥) bot_le

/-- Good Krasner homomorphisms preserve the fundamental relation `gammaStar`. -/
theorem gammaStar_map {R : Type u} {S : Type v}
    [NonUnitalKrasnerHyperring R] [NonUnitalKrasnerHyperring S]
    (φ : KrasnerHom R S) {a b : R} (h : gammaStar R a b) : gammaStar S (φ a) (φ b) := by
  obtain ⟨l, ha, hb⟩ := gammaStar_iff_exists_haddList.mp h
  exact gammaStar_iff_exists_haddList.mpr
    ⟨l.map φ, φ.image_haddList l ▸ ⟨a, ha, rfl⟩, φ.image_haddList l ▸ ⟨b, hb, rfl⟩⟩

/-- The fundamental hyperideal `γ*(0) = {x : R | γ* 0 x}` of a non-unital Krasner hyperring. -/
@[expose] def gammaStarZero (R : Type u) [NonUnitalKrasnerHyperring R] : Hyperideal R :=
  (gammaStar R).zeroHyperideal

/-- Definitional unfolding of `gammaStarZero`. -/
lemma gammaStarZero_def (R : Type u) [NonUnitalKrasnerHyperring R] :
    gammaStarZero R = (gammaStar R).zeroHyperideal := rfl

/-- Membership characterization for `gammaStarZero`. -/
@[simp, grind =] theorem mem_gammaStarZero_iff {R : Type u} [NonUnitalKrasnerHyperring R]
    {x : R} : x ∈ gammaStarZero R ↔ gammaStar R 0 x := Iff.rfl

/-- An element lies in `gammaStarZero R` iff it lies in a finite hypersum containing `0`. -/
theorem mem_gammaStarZero_iff_exists_haddList {R : Type u} [NonUnitalKrasnerHyperring R]
    {x : R} : x ∈ gammaStarZero R ↔ ∃ l : List R, (0 : R) ∈ haddList l ∧ x ∈ haddList l :=
  gammaStar_iff_exists_haddList

/-- A two-sided hyperideal `I` is normal if and only if `gammaStarZero R ≤ I`. -/
theorem Hyperideal.isNormal_iff_gammaStarZero_le {R : Type u} [NonUnitalKrasnerHyperring R]
    {I : Hyperideal R} : I.IsNormal ↔ gammaStarZero R ≤ I := by
  constructor
  · intro hI
    calc gammaStarZero R
        = (gammaStar R).zeroHyperideal := rfl
      _ ≤ (StronglyRegularRel.ofNormalHyperideal I hI).zeroHyperideal :=
          StronglyRegularRel.zeroHyperideal_mono
            (gammaStar_le (StronglyRegularRel.ofNormalHyperideal I hI))
      _ = I := StronglyRegularRel.zeroHyperideal_ofNormalHyperideal I hI
  · intro hle
    refine Hyperideal.isNormal_iff_hadd_neg_subset.mpr fun x z hz ↦ hle ?_
    have hlist : haddList [x, -x] = HyperAdd.hadd x (-x) := by
      rw [Polygroup.haddList_cons, haddList_singleton, haddLeft_singleton]
    exact mem_gammaStarZero_iff_exists_haddList.mpr
      ⟨[x, -x], hlist ▸ Polygroup.zero_mem_hadd_neg x, hlist ▸ hz⟩

/-! ### Section 3: Quotient Rings and `FundamentalRing R` -/

namespace StronglyRegularRel
section QuotientRing
variable {R : Type u} [NonUnitalKrasnerHyperring R]

/-- Quotient carrier `R / ρ` of a non-unital Krasner hyperring by a strongly regular relation. -/
@[expose] def Quotient (ρ : StronglyRegularRel R) : Type u := _root_.Quotient ρ.setoid

/-- Canonical quotient projection `R → StronglyRegularRel.Quotient ρ`. -/
@[expose] def mk (ρ : StronglyRegularRel R) (x : R) : StronglyRegularRel.Quotient ρ :=
  _root_.Quotient.mk ρ.setoid x

/-- Definitional unfolding of `StronglyRegularRel.mk`. -/
lemma mk_def (ρ : StronglyRegularRel R) (x : R) :
    mk ρ x = _root_.Quotient.mk ρ.setoid x := rfl

/-- Eliminator for unary predicates on `StronglyRegularRel.Quotient ρ`. -/
@[elab_as_elim] protected theorem ind {ρ : StronglyRegularRel R}
    {P : StronglyRegularRel.Quotient ρ → Prop} (h : ∀ x : R, P (mk ρ x))
    (q : StronglyRegularRel.Quotient ρ) : P q := _root_.Quotient.ind h q

/-- Eliminator for binary predicates on `StronglyRegularRel.Quotient ρ`. -/
@[elab_as_elim] protected theorem ind₂ {ρ : StronglyRegularRel R}
    {P : StronglyRegularRel.Quotient ρ → StronglyRegularRel.Quotient ρ → Prop}
    (h : ∀ x y : R, P (mk ρ x) (mk ρ y)) (q₁ q₂ : StronglyRegularRel.Quotient ρ) : P q₁ q₂ :=
  _root_.Quotient.ind₂ h q₁ q₂

/-- Surjectivity of `StronglyRegularRel.mk ρ`. -/
theorem mk_surjective (ρ : StronglyRegularRel R) : Function.Surjective (mk ρ) :=
  _root_.Quotient.mk_surjective

/-- Two representatives define the same quotient class iff they are `ρ`-related. -/
@[simp, grind =] theorem mk_eq_mk_iff {ρ : StronglyRegularRel R} {x y : R} :
    mk ρ x = mk ρ y ↔ ρ x y := _root_.Quotient.eq

/-- Zero element `[0]_ρ` in `StronglyRegularRel.Quotient ρ`. -/
instance instZeroQuotient (ρ : StronglyRegularRel R) :
    Zero (StronglyRegularRel.Quotient ρ) :=
  ⟨mk ρ 0⟩

/-- Projection sends `0` to `0`. -/
@[simp] theorem mk_zero (ρ : StronglyRegularRel R) : mk ρ 0 = 0 := rfl

/-- Negation on `StronglyRegularRel.Quotient ρ`, given by `-[x]_ρ = [-x]_ρ`. -/
instance instNegQuotient (ρ : StronglyRegularRel R) :
    Neg (StronglyRegularRel.Quotient ρ) where
  neg := _root_.Quotient.map (- ·) fun _ _ h ↦ ρ.neg_reg h

/-- Projection commutes with negation. -/
@[simp] theorem mk_neg (ρ : StronglyRegularRel R) (x : R) : mk ρ (-x) = -mk ρ x := rfl

/-- Single-valued addition on `StronglyRegularRel.Quotient ρ`. -/
noncomputable instance instAddQuotient (ρ : StronglyRegularRel R) :
    Add (StronglyRegularRel.Quotient ρ) where
  add := _root_.Quotient.lift₂ (fun x y : R ↦ mk ρ (Polygroup.hadd_nonempty x y).choose)
    fun _ _ _ _ hab hcd ↦ _root_.Quotient.sound
      (ρ.hadd_strong hab hcd _ (Polygroup.hadd_nonempty _ _).choose_spec _
        (Polygroup.hadd_nonempty _ _).choose_spec)

/-- Addition of two quotient classes `mk ρ x + mk ρ y` equals `mk ρ z` for any `z ∈ x + y`. -/
theorem mk_add_eq_mk_of_mem (ρ : StronglyRegularRel R) {x y z : R}
    (hz : z ∈ HyperAdd.hadd x y) : mk ρ x + mk ρ y = mk ρ z :=
  _root_.Quotient.sound
    (ρ.hadd_strong (ρ.refl x) (ρ.refl y) _ (Polygroup.hadd_nonempty x y).choose_spec z hz)

/-- Multiplication on `StronglyRegularRel.Quotient ρ`, given by `[x]_ρ * [y]_ρ = [x * y]_ρ`. -/
instance instMulQuotient (ρ : StronglyRegularRel R) :
    Mul (StronglyRegularRel.Quotient ρ) where
  mul := _root_.Quotient.map₂ (· * ·) fun _ _ hx _ _ hy ↦ ρ.mul_reg hx hy

/-- Projection commutes with multiplication. -/
@[simp] theorem mk_mul (ρ : StronglyRegularRel R) (x y : R) :
    mk ρ (x * y) = mk ρ x * mk ρ y := rfl

/-- Canonical surjective good Krasner homomorphism into `DiscreteHyper (Quotient ρ)`. -/
@[expose] def mkHom (ρ : StronglyRegularRel R) :
    KrasnerHom R (DiscreteHyper (StronglyRegularRel.Quotient ρ)) where
  toFun x := ⟨mk ρ x⟩
  map_zero' := rfl
  image_hadd' x y := by
    ext w; simp only [Set.mem_image, DiscreteHyper.hadd_def, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact congrArg DiscreteHyper.mk (mk_add_eq_mk_of_mem ρ hz).symm
    · rintro rfl; obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty x y
      exact ⟨z, hz, congrArg DiscreteHyper.mk (mk_add_eq_mk_of_mem ρ hz).symm⟩
  map_mul' _ _ := rfl

/-- Evaluation of `StronglyRegularRel.mkHom ρ` at `x`. -/
@[simp, grind =] theorem mkHom_apply (ρ : StronglyRegularRel R) (x : R) :
    mkHom ρ x = ⟨mk ρ x⟩ := rfl

end QuotientRing

section UnitalQuotientRing
variable {R : Type u} [KrasnerHyperring R]

/-- Multiplicative identity `[1]_ρ` in `StronglyRegularRel.Quotient ρ`. -/
instance instOneQuotient (ρ : StronglyRegularRel R) :
    One (StronglyRegularRel.Quotient ρ) :=
  ⟨mk ρ 1⟩

/-- Projection sends `1` to `1`. -/
@[simp] theorem mk_one (ρ : StronglyRegularRel R) : mk ρ 1 = 1 := rfl

/-- The canonical homomorphism `StronglyRegularRel.mkHom ρ` preserves `1`. -/
@[simp] theorem mkHom_one (ρ : StronglyRegularRel R) : mkHom ρ 1 = 1 := rfl

/-- Associative unital `Ring` structure on `StronglyRegularRel.Quotient ρ`. -/
noncomputable instance instRingQuotient (ρ : StronglyRegularRel R) :
    Ring (StronglyRegularRel.Quotient ρ) where
  add_assoc := StronglyRegularRel.ind₂ fun a b ↦ StronglyRegularRel.ind fun c ↦ by
    obtain ⟨u, hu⟩ := Polygroup.hadd_nonempty a b
    obtain ⟨w, hw⟩ := Polygroup.hadd_nonempty u c
    have hw' : w ∈ haddLeft a (HyperAdd.hadd b c) := by
      rw [← Polygroup.hadd_assoc]; exact mem_haddRight_iff.mpr ⟨u, hu, hw⟩
    obtain ⟨v, hv, hwv⟩ := mem_haddLeft_iff.mp hw'
    rw [mk_add_eq_mk_of_mem ρ hu, mk_add_eq_mk_of_mem ρ hw,
      mk_add_eq_mk_of_mem ρ hv, mk_add_eq_mk_of_mem ρ hwv]
  zero_add := StronglyRegularRel.ind fun a ↦ mk_add_eq_mk_of_mem ρ (by simp)
  add_zero := StronglyRegularRel.ind fun a ↦ mk_add_eq_mk_of_mem ρ (by simp)
  nsmul := nsmulRec
  add_comm := StronglyRegularRel.ind₂ fun a b ↦ by
    obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty a b
    have hz' : z ∈ HyperAdd.hadd b a := AddCanonicalHypergroup.hadd_comm a b ▸ hz
    rw [mk_add_eq_mk_of_mem ρ hz, mk_add_eq_mk_of_mem ρ hz']
  zsmul := zsmulRec
  neg_add_cancel := StronglyRegularRel.ind fun a ↦
    mk_add_eq_mk_of_mem ρ (Polygroup.zero_mem_neg_hadd a)
  mul_assoc := StronglyRegularRel.ind₂ fun a b ↦ StronglyRegularRel.ind fun c ↦
    congrArg (mk ρ) (mul_assoc a b c)
  one_mul := StronglyRegularRel.ind fun a ↦ congrArg (mk ρ) (one_mul a)
  mul_one := StronglyRegularRel.ind fun a ↦ congrArg (mk ρ) (mul_one a)
  zero_mul := StronglyRegularRel.ind fun a ↦ congrArg (mk ρ) (zero_mul a)
  mul_zero := StronglyRegularRel.ind fun a ↦ congrArg (mk ρ) (mul_zero a)
  left_distrib := StronglyRegularRel.ind₂ fun a b ↦ StronglyRegularRel.ind fun c ↦ by
    obtain ⟨w, hw⟩ := Polygroup.hadd_nonempty b c
    have haw : a * w ∈ HyperAdd.hadd (a * b) (a * c) :=
      NonUnitalKrasnerHyperring.mul_hadd a b c ▸ ⟨w, hw, rfl⟩
    rw [mk_add_eq_mk_of_mem ρ hw, ← mk_mul, ← mk_mul, ← mk_mul, mk_add_eq_mk_of_mem ρ haw]
  right_distrib := StronglyRegularRel.ind₂ fun a b ↦ StronglyRegularRel.ind fun c ↦ by
    obtain ⟨w, hw⟩ := Polygroup.hadd_nonempty a b
    have hwc : w * c ∈ HyperAdd.hadd (a * c) (b * c) :=
      NonUnitalKrasnerHyperring.hadd_mul a b c ▸ ⟨w, hw, rfl⟩
    rw [mk_add_eq_mk_of_mem ρ hw, ← mk_mul, ← mk_mul, ← mk_mul, mk_add_eq_mk_of_mem ρ hwc]

/-- Kernel of `StronglyRegularRel.mkHom ρ` equals the zero hyperideal `ρ.zeroHyperideal`. -/
@[simp] theorem ker_mkHom (ρ : StronglyRegularRel R) :
    Hyperideal.ker (mkHom ρ) = ρ.zeroHyperideal := by
  refine SetLike.ext fun x ↦ ?_
  simp only [Hyperideal.mem_ker, mem_zeroHyperideal]
  change (⟨mk ρ x⟩ : DiscreteHyper (StronglyRegularRel.Quotient ρ)) = ⟨mk ρ 0⟩ ↔ ρ 0 x
  rw [DiscreteHyper.ext_iff, mk_eq_mk_iff]
  exact ⟨fun h ↦ ρ.symm h, fun h ↦ ρ.symm h⟩

end UnitalQuotientRing

section CommQuotientRing
variable {R : Type u} [CommKrasnerHyperring R]

/-- Canonical `CommRing` structure on `StronglyRegularRel.Quotient ρ`. -/
noncomputable instance instCommRingQuotient (ρ : StronglyRegularRel R) :
    CommRing (StronglyRegularRel.Quotient ρ) :=
  { instRingQuotient ρ with
    mul_comm := StronglyRegularRel.ind₂ fun a b ↦ congrArg (mk ρ) (mul_comm a b) }

end CommQuotientRing
end StronglyRegularRel

/-- The fundamental commutative ring `R / γ*` of a commutative Krasner hyperring `R`. -/
@[expose] def FundamentalRing (R : Type u) [CommKrasnerHyperring R] : Type u :=
  StronglyRegularRel.Quotient (gammaStar R)

namespace FundamentalRing
section Basic
variable {R : Type u} [CommKrasnerHyperring R]

/-- Canonical `CommRing` structure on `FundamentalRing R`. -/
noncomputable instance instCommRing : CommRing (FundamentalRing R) :=
  StronglyRegularRel.instCommRingQuotient (gammaStar R)

/-- Canonical quotient map `R → FundamentalRing R`. -/
@[expose] def mk (x : R) : FundamentalRing R := StronglyRegularRel.mk (gammaStar R) x

/-- Definitional unfolding of `FundamentalRing.mk`. -/
lemma mk_def (x : R) : mk x = StronglyRegularRel.mk (gammaStar R) x := rfl

/-- Eliminator for unary predicates on `FundamentalRing R`. -/
@[elab_as_elim] protected theorem ind {P : FundamentalRing R → Prop}
    (h : ∀ x : R, P (mk x)) (q : FundamentalRing R) : P q :=
  StronglyRegularRel.ind h q

/-- Eliminator for binary predicates on `FundamentalRing R`. -/
@[elab_as_elim] protected theorem ind₂ {P : FundamentalRing R → FundamentalRing R → Prop}
    (h : ∀ x y : R, P (mk x) (mk y)) (q₁ q₂ : FundamentalRing R) : P q₁ q₂ :=
  StronglyRegularRel.ind₂ h q₁ q₂

/-- Surjectivity of `FundamentalRing.mk`. -/
theorem mk_surjective : Function.Surjective (mk (R := R)) :=
  StronglyRegularRel.mk_surjective (gammaStar R)

/-- Two representatives have equal image in `FundamentalRing R` iff `gammaStar R x y`. -/
@[simp, grind =] theorem mk_eq_mk_iff {x y : R} : mk x = mk y ↔ gammaStar R x y :=
  StronglyRegularRel.mk_eq_mk_iff

/-- Projection `FundamentalRing.mk` sends `0` to `0`. -/
@[simp] theorem mk_zero : mk (0 : R) = 0 := rfl

/-- Projection `FundamentalRing.mk` sends `1` to `1`. -/
@[simp] theorem mk_one : mk (1 : R) = 1 := rfl

/-- Projection `FundamentalRing.mk` commutes with negation. -/
@[simp] theorem mk_neg (x : R) : mk (-x) = -mk x := rfl

/-- Projection `FundamentalRing.mk` commutes with multiplication. -/
@[simp] theorem mk_mul (x y : R) : mk (x * y) = mk x * mk y := rfl

/-- Addition in `FundamentalRing R` satisfies `mk x + mk y = mk z` for every `z ∈ x + y`. -/
theorem mk_add_eq_mk_of_mem {x y z : R} (hz : z ∈ HyperAdd.hadd x y) :
    mk x + mk y = mk z :=
  StronglyRegularRel.mk_add_eq_mk_of_mem (gammaStar R) hz

/-- Canonical surjective good Krasner homomorphism `R → DiscreteHyper (FundamentalRing R)`. -/
@[expose] def mkHom : KrasnerHom R (DiscreteHyper (FundamentalRing R)) :=
  StronglyRegularRel.mkHom (gammaStar R)

/-- The canonical homomorphism `FundamentalRing.mkHom` preserves `1`. -/
@[simp] theorem mkHom_one : mkHom (1 : R) = 1 := rfl

end Basic

section Functoriality

/-- Functorial ring homomorphism `FundamentalRing R →+* FundamentalRing S` induced by a unital
good Krasner homomorphism `φ : KrasnerHom R S`. -/
@[expose] def map {R : Type u} {S : Type v} [CommKrasnerHyperring R] [CommKrasnerHyperring S]
    (φ : KrasnerHom R S) (hf1 : φ 1 = 1) : FundamentalRing R →+* FundamentalRing S where
  toFun := _root_.Quotient.lift (fun x ↦ mk (φ x)) fun _ _ hxy ↦
    mk_eq_mk_iff.mpr (gammaStar_map φ hxy)
  map_one' := by change mk (φ 1) = mk 1; rw [hf1]
  map_mul' := FundamentalRing.ind₂ fun x y ↦ by
    change mk (φ (x * y)) = mk (φ x) * mk (φ y); rw [φ.map_mul, mk_mul]
  map_zero' := by change mk (φ 0) = mk 0; rw [φ.map_zero]
  map_add' q₁ q₂ := by
    let f : FundamentalRing R → FundamentalRing S :=
      _root_.Quotient.lift (fun x ↦ mk (φ x)) fun _ _ hxy ↦ mk_eq_mk_iff.mpr (gammaStar_map φ hxy)
    have hf : ∀ x : R, f (mk x) = mk (φ x) := fun _ ↦ rfl
    change f (q₁ + q₂) = f q₁ + f q₂
    refine FundamentalRing.ind₂ (fun x y ↦ ?_) q₁ q₂
    obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty x y
    have hφz : φ z ∈ HyperAdd.hadd (φ x) (φ y) := φ.image_hadd x y ▸ ⟨z, hz, rfl⟩
    rw [mk_add_eq_mk_of_mem hz, hf, hf, hf, mk_add_eq_mk_of_mem hφz]

/-- Action of `FundamentalRing.map φ hf1` on a quotient class `mk x`. -/
@[simp, grind =] theorem map_mk {R : Type u} {S : Type v} [CommKrasnerHyperring R]
    [CommKrasnerHyperring S] (φ : KrasnerHom R S) (hf1 : φ 1 = 1) (x : R) :
    FundamentalRing.map φ hf1 (mk x) = mk (φ x) := rfl

/-- `FundamentalRing.map` preserves identity homomorphisms. -/
@[simp] theorem map_id (R : Type u) [CommKrasnerHyperring R] :
    FundamentalRing.map (KrasnerHom.id R) rfl = RingHom.id (FundamentalRing R) := by
  ext q; refine FundamentalRing.ind (fun _ ↦ rfl) q

/-- `FundamentalRing.map` respects composition of unital good Krasner homomorphisms. -/
theorem map_comp {R : Type u} {S : Type v} {T : Type w}
    [CommKrasnerHyperring R] [CommKrasnerHyperring S] [CommKrasnerHyperring T]
    (ψ : KrasnerHom S T) (hg1 : ψ 1 = 1) (φ : KrasnerHom R S) (hf1 : φ 1 = 1) :
    FundamentalRing.map (ψ.comp φ) (by simp [hf1, hg1]) =
      (FundamentalRing.map ψ hg1).comp (FundamentalRing.map φ hf1) := by
  ext q; refine FundamentalRing.ind (fun _ ↦ rfl) q

end Functoriality
end FundamentalRing

namespace DiscreteHyper
section Fundamental
variable {R : Type u}

private lemma list_eq_map_mk_val :
    ∀ l : List (DiscreteHyper R), l = (l.map DiscreteHyper.val).map DiscreteHyper.mk
  | [] => rfl
  | a :: as => by rw [List.map_cons, List.map_cons]; exact congrArg (a :: ·) (list_eq_map_mk_val as)

/-- In any discrete non-unital Krasner hyperring `DiscreteHyper R`, `gammaStar` reduces to
equality. -/
theorem gammaStar_iff_eq [NonUnitalRing R] {x y : DiscreteHyper R} :
    gammaStar (DiscreteHyper R) x y ↔ x = y := by
  rw [gammaStar_iff_exists_haddList]
  refine ⟨fun ⟨l, hx, hy⟩ ↦ ?_, fun h ↦ h ▸ ⟨[x], by simp, by simp⟩⟩
  rw [list_eq_map_mk_val l, DiscreteHyper.haddList_eq, Set.mem_singleton_iff] at hx hy
  exact hx.trans hy.symm

/-- The fundamental hyperideal of `DiscreteHyper R` is `⊥`. -/
@[simp] theorem gammaStarZero_eq_bot [NonUnitalRing R] :
    gammaStarZero (DiscreteHyper R) = ⊥ := by
  refine SetLike.ext fun x ↦ ?_
  rw [mem_gammaStarZero_iff, gammaStar_iff_eq, Hyperideal.mem_bot, eq_comm]

/-- Every two-sided hyperideal of `DiscreteHyper R` is normal. -/
theorem hyperideal_isNormal [NonUnitalRing R] (I : Hyperideal (DiscreteHyper R)) :
    I.IsNormal :=
  Hyperideal.isNormal_iff_gammaStarZero_le.mpr (gammaStarZero_eq_bot (R := R) ▸ bot_le)

/-- For any commutative ring `R`, `FundamentalRing (DiscreteHyper R)` is canonically
ring-isomorphic to `R`. -/
@[expose] def fundamentalRingEquiv (R : Type u) [CommRing R] :
    FundamentalRing (DiscreteHyper R) ≃+* R where
  toFun := _root_.Quotient.lift DiscreteHyper.val fun _ _ h ↦
    congrArg DiscreteHyper.val (gammaStar_iff_eq.mp h)
  invFun r := FundamentalRing.mk ⟨r⟩
  left_inv := FundamentalRing.ind fun _ ↦ rfl
  right_inv _ := rfl
  map_mul' := FundamentalRing.ind₂ fun _ _ ↦ rfl
  map_add' q₁ q₂ := by
    let f : FundamentalRing (DiscreteHyper R) → R :=
      _root_.Quotient.lift DiscreteHyper.val fun _ _ h ↦
        congrArg DiscreteHyper.val (gammaStar_iff_eq.mp h)
    have hf : ∀ x : DiscreteHyper R, f (FundamentalRing.mk x) = x.val := fun _ ↦ rfl
    change f (q₁ + q₂) = f q₁ + f q₂
    refine FundamentalRing.ind₂ (fun ⟨a⟩ ⟨b⟩ ↦ ?_) q₁ q₂
    rw [FundamentalRing.mk_add_eq_mk_of_mem (z := ⟨a + b⟩) (by simp), hf, hf, hf]

/-- Forward action of `DiscreteHyper.fundamentalRingEquiv R` on `FundamentalRing.mk x`. -/
@[simp] theorem fundamentalRingEquiv_mk [CommRing R] (x : DiscreteHyper R) :
    fundamentalRingEquiv R (FundamentalRing.mk x) = x.val := rfl

/-- Inverse action of `DiscreteHyper.fundamentalRingEquiv R` on `r : R`. -/
@[simp] theorem fundamentalRingEquiv_symm_apply [CommRing R] (r : R) :
    (fundamentalRingEquiv R).symm r = FundamentalRing.mk ⟨r⟩ := rfl

end Fundamental
end DiscreteHyper

/-- On Krasner's rational quotient hyperfield `ℚ / ℚˣ`, `1 ∈ gammaStarZero`. -/
theorem one_mem_gammaStarZero_krasnerQuotientRatTop :
    (1 : KrasnerQuotient (⊤ : Subgroup ℚˣ)) ∈
      gammaStarZero (KrasnerQuotient (⊤ : Subgroup ℚˣ)) := by
  have h11 : haddList [(1 : KrasnerQuotient (⊤ : Subgroup ℚˣ)), 1] = {0, 1} := by
    rw [Polygroup.haddList_cons, haddList_singleton, haddLeft_singleton,
      krasnerQuotientRatTop_hadd_one_one]
  exact mem_gammaStarZero_iff_exists_haddList.mpr
    ⟨[1, 1], h11 ▸ Set.mem_insert 0 {1}, h11 ▸ Set.mem_insert_of_mem 0 (Set.mem_singleton 1)⟩

/-- On Krasner's rational quotient hyperfield `ℚ / ℚˣ`, `gammaStarZero` is `⊤`. -/
@[simp] theorem gammaStarZero_krasnerQuotientRatTop :
    gammaStarZero (KrasnerQuotient (⊤ : Subgroup ℚˣ)) = ⊤ :=
  Hyperideal.eq_top_iff_one_mem.mpr one_mem_gammaStarZero_krasnerQuotientRatTop

/-- The fundamental ring of `ℚ / ℚˣ` is a subsingleton (trivial ring). -/
instance subsingleton_fundamentalRing_krasnerQuotientRatTop :
    Subsingleton (FundamentalRing (KrasnerQuotient (⊤ : Subgroup ℚˣ))) where
  allEq := FundamentalRing.ind₂ fun x y ↦ by
    have hx : gammaStar (KrasnerQuotient (⊤ : Subgroup ℚˣ)) 0 x := by
      rw [← mem_gammaStarZero_iff, gammaStarZero_krasnerQuotientRatTop]; trivial
    have hy : gammaStar (KrasnerQuotient (⊤ : Subgroup ℚˣ)) 0 y := by
      rw [← mem_gammaStarZero_iff, gammaStarZero_krasnerQuotientRatTop]; trivial
    exact FundamentalRing.mk_eq_mk_iff.mpr ((gammaStar _).trans ((gammaStar _).symm hx) hy)

/-- The fundamental ring of `ℚ / ℚˣ` is ring-isomorphic to the trivial ring `PUnit`. -/
@[expose] noncomputable def fundamentalRingKrasnerQuotientRatTopEquivPUnit :
    FundamentalRing (KrasnerQuotient (⊤ : Subgroup ℚˣ)) ≃+* PUnit where
  toFun _ := PUnit.unit
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Concrete nontrivial witnesses contrasting discrete and multivalued Krasner hyperrings:
`DiscreteHyper ℤ` has `gammaStarZero = ⊥` and `FundamentalRing (DiscreteHyper ℤ) ≃+* ℤ`, whereas
the multivalued Krasner hyperfield `ℚ / ℚˣ` has `gammaStarZero = ⊤` and trivial fundamental ring. -/
theorem exists_fundamentalRing_discrete_and_multivalued :
    (∃ (R : Type) (_ : CommKrasnerHyperring R), Nontrivial R ∧
        gammaStarZero R = ⊥ ∧ Nonempty (FundamentalRing R ≃+* ℤ)) ∧
      (∃ (K : Type) (_ : KrasnerHyperfield K), Nontrivial K ∧
        (∃ x y : K, (HyperAdd.hadd x y).Nontrivial) ∧
        gammaStarZero K = ⊤ ∧ Nonempty (FundamentalRing K ≃+* PUnit)) :=
  ⟨⟨DiscreteHyper ℤ, inferInstance, inferInstance, DiscreteHyper.gammaStarZero_eq_bot,
      ⟨DiscreteHyper.fundamentalRingEquiv ℤ⟩⟩,
    ⟨KrasnerQuotient (⊤ : Subgroup ℚˣ), inferInstance, inferInstance,
      ⟨1, 1, nontrivial_krasnerQuotientRatTop_hadd_one_one⟩,
      gammaStarZero_krasnerQuotientRatTop,
      ⟨fundamentalRingKrasnerQuotientRatTopEquivPUnit⟩⟩⟩

end
