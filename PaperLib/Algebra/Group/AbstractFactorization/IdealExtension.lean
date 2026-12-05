module

public import PaperLib.Algebra.Group.AbstractFactorization.Defs

import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.Basic.Finite.Sum

/-!
# Trivial Ideal Extensions of Semigroups and Monoids

This module develops the external trivial ideal extension
`PaperLib.Semigroup.TrivialIdealExtension H K` ($H \oslash K$) of a semigroup $K$ by a
semigroup $H$, its algebraic properties (semigroup, commutativity, monoid identity, unit
characterization, and unit-group isomorphism), the internal trivial ideal extension characterization
`PaperLib.Monoid.IsTrivialIdealExtOfNonUnits` and its canonical `MulEquiv` decomposition, sharp
unit-cancellativity criteria for `PaperLib.Semigroup.TrivialIdealExtension`, and concrete separating
witnesses.

## Main definitions

- `PaperLib.Semigroup.TrivialIdealExtension`, `PaperLib.Semigroup.TrivialIdealExtension.inl`,
  `PaperLib.Semigroup.TrivialIdealExtension.inr`,
  `PaperLib.Semigroup.TrivialIdealExtension.equivSum`,
  `PaperLib.Semigroup.TrivialIdealExtension.elim`,
  `PaperLib.Semigroup.TrivialIdealExtension.inlMulHom`,
  `PaperLib.Semigroup.TrivialIdealExtension.inlMonoidHom`,
  `PaperLib.Semigroup.TrivialIdealExtension.inrMulHom`,
  `PaperLib.Semigroup.TrivialIdealExtension.mulEquivLeftOfIsEmpty`,
  `PaperLib.Semigroup.TrivialIdealExtension.unitsMulEquiv`: external trivial ideal extension
  $H \oslash K$, embeddings, algebraic structure, and unit group isomorphism.
- `PaperLib.Monoid.IsTrivialIdealExtOfNonUnits`,
  `PaperLib.Monoid.IsTrivialIdealExtOfNonUnits.mulEquiv`: internal trivial ideal extension
  characterization and canonical multiplicative isomorphism.
- `PaperLib.Semigroup.PNatLeftZero`: concrete non-cancellative idempotent-free semigroup
  on $\mathbb{N}_+ \times \mathrm{Fin}\, 2$.

## Main results

- `PaperLib.Semigroup.TrivialIdealExtension.isComm_iff`,
  `PaperLib.Semigroup.TrivialIdealExtension.exists_identity_iff`,
  `PaperLib.Semigroup.TrivialIdealExtension.isUnit_inl_iff`,
  `PaperLib.Semigroup.TrivialIdealExtension.not_isUnit_inr`,
  `PaperLib.Semigroup.TrivialIdealExtension.isUnit_iff`: algebraic structure and unit
  characterization of $H \oslash K$.
- `PaperLib.Monoid.isTrivialIdealExtOfNonUnits_iff_exists_mulEquiv`,
  `PaperLib.Monoid.isTrivialIdealExtOfNonUnits_trivialIdealExtension`,
  `PaperLib.Monoid.isTrivialIdealExtOfNonUnits_congr`,
  `PaperLib.Monoid.isTrivialIdealExtOfNonUnits_op_iff`: internal characterization and invariance.
- `PaperLib.Monoid.isUnitCancellative_trivialIdealExtension_iff`,
  `PaperLib.Monoid.isUnitCancellative_trivialIdealExtension_of_group`,
  `PaperLib.Monoid.isUnitCancellative_trivialIdealExtension_of_cancel_no_idempotent`,
  `PaperLib.Monoid.not_isCancelMul_trivialIdealExtension`: sharp unit-cancellativity criteria.
- `PaperLib.Semigroup.PNatLeftZero.not_isCancelMul`,
  `PaperLib.Monoid.not_isUnitCancellative_zmod2_nat`,
  `PaperLib.Monoid.isUnitCancellative_zmod2_pnat_not_cancel`,
  `PaperLib.Monoid.not_isUnitCancellative_zmod2_pnatExt`,
  `PaperLib.Monoid.isUnitCancellative_multiplicative_nat_empty`: concrete separating witnesses.

## References

* [A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups*][clifford_preston_1964]
  (1964), American Mathematical Society.
* [A. Geroldinger and F. Halter-Koch, *Non-Unique Factorizations*][geroldinger_halterkoch_2006]
  (2006), Chapman & Hall/CRC, doi:10.1201/9781420003208.
* [S. Tringali, *An abstract factorization theorem and some applications*][tringali_2022] (2022),
  Journal of Algebra 602, 352–380, doi:10.1016/j.jalgebra.2022.03.023.
-/

public section

namespace PaperLib

/-! ### 1. External Trivial Ideal Extension `PaperLib.Semigroup.TrivialIdealExtension` -/

namespace Semigroup

/-- The *trivial ideal extension* $H \oslash K$ of a semigroup $K$ by a semigroup $H$, defined on
the disjoint union `H ⊕ K` by keeping the operations of $H$ and $K$ and setting
$h \cdot k = k \cdot h = k$ for all $h \in H$ and $k \in K$. -/
@[expose] def TrivialIdealExtension (H K : Type*) : Type _ := H ⊕ K

namespace TrivialIdealExtension

section BasicAPI

variable {H K : Type*}

/-- Canonical embedding of the upper component $H$ into
`PaperLib.Semigroup.TrivialIdealExtension H K`. -/
def inl (h : H) : TrivialIdealExtension H K := Sum.inl h

/-- Canonical embedding of the ideal component $K$ into
`PaperLib.Semigroup.TrivialIdealExtension H K`. -/
def inr (k : K) : TrivialIdealExtension H K := Sum.inr k

variable (H K) in
/-- Canonical equivalence between `PaperLib.Semigroup.TrivialIdealExtension H K` and `H ⊕ K`. -/
def equivSum : TrivialIdealExtension H K ≃ H ⊕ K := Equiv.refl _

@[simp, grind =] theorem equivSum_inl (h : H) : equivSum H K (inl h) = Sum.inl h := by rfl

@[simp, grind =] theorem equivSum_inr (k : K) : equivSum H K (inr k) = Sum.inr k := by rfl

@[simp, grind =] theorem equivSum_symm_inl (h : H) :
    (equivSum H K).symm (Sum.inl h) = inl h := by rfl

@[simp, grind =] theorem equivSum_symm_inr (k : K) :
    (equivSum H K).symm (Sum.inr k) = inr k := by rfl

/-- Eliminator on `PaperLib.Semigroup.TrivialIdealExtension H K` matching `Sum.elim`. -/
def elim {α : Sort*} (f : H → α) (g : K → α) : TrivialIdealExtension H K → α := Sum.elim f g

@[simp, grind =] theorem elim_inl {α : Sort*} (f : H → α) (g : K → α) (h : H) :
    elim f g (inl h) = f h := by rfl

@[simp, grind =] theorem elim_inr {α : Sort*} (f : H → α) (g : K → α) (k : K) :
    elim f g (inr k) = g k := by rfl

/-- Case-analysis eliminator for `PaperLib.Semigroup.TrivialIdealExtension H K`. -/
@[elab_as_elim, cases_eliminator]
private def casesOn {motive : TrivialIdealExtension H K → Sort*}
    (x : TrivialIdealExtension H K) (inl : ∀ h : H, motive (inl h))
    (inr : ∀ k : K, motive (inr k)) : motive x := Sum.casesOn x inl inr

/-- Induction eliminator for `PaperLib.Semigroup.TrivialIdealExtension H K`. -/
@[elab_as_elim, induction_eliminator]
private def rec {motive : TrivialIdealExtension H K → Sort*}
    (inl : ∀ h : H, motive (inl h)) (inr : ∀ k : K, motive (inr k)) :
    ∀ x : TrivialIdealExtension H K, motive x := Sum.rec inl inr

/-- The upper embedding `PaperLib.Semigroup.TrivialIdealExtension.inl` is injective. -/
theorem inl_injective : Function.Injective (inl (H := H) (K := K)) := by exact Sum.inl_injective

/-- The ideal embedding `PaperLib.Semigroup.TrivialIdealExtension.inr` is injective. -/
theorem inr_injective : Function.Injective (inr (H := H) (K := K)) := by exact Sum.inr_injective

@[simp, grind =] theorem inl_inj {h₁ h₂ : H} :
    (inl h₁ : TrivialIdealExtension H K) = inl h₂ ↔ h₁ = h₂ := inl_injective.eq_iff

@[simp, grind =] theorem inr_inj {k₁ k₂ : K} :
    (inr k₁ : TrivialIdealExtension H K) = inr k₂ ↔ k₁ = k₂ := inr_injective.eq_iff

@[simp] theorem inl_ne_inr (h : H) (k : K) :
    (inl h : TrivialIdealExtension H K) ≠ inr k := by exact Sum.inl_ne_inr

@[simp] theorem inr_ne_inl (k : K) (h : H) :
    (inr k : TrivialIdealExtension H K) ≠ inl h := by exact Sum.inr_ne_inl

/-- Every element of `PaperLib.Semigroup.TrivialIdealExtension H K` is either `inl h` or `inr k`.
-/
theorem eq_inl_or_inr (x : TrivialIdealExtension H K) :
    (∃ h : H, x = inl h) ∨ (∃ k : K, x = inr k) := by
  cases x with | inl h => exact Or.inl ⟨h, rfl⟩ | inr k => exact Or.inr ⟨k, rfl⟩

/-- Decidable equality on `PaperLib.Semigroup.TrivialIdealExtension H K`. -/
instance instDecidableEq [DecidableEq H] [DecidableEq K] :
    DecidableEq (TrivialIdealExtension H K) := inferInstanceAs (DecidableEq (H ⊕ K))

/-- Finiteness of `PaperLib.Semigroup.TrivialIdealExtension H K` when both factors are finite. -/
instance instFinite [Finite H] [Finite K] : Finite (TrivialIdealExtension H K) :=
  inferInstanceAs (Finite (H ⊕ K))

/-- `Fintype` instance on `PaperLib.Semigroup.TrivialIdealExtension H K`. -/
instance instFintype [Fintype H] [Fintype K] : Fintype (TrivialIdealExtension H K) :=
  inferInstanceAs (Fintype (H ⊕ K))

/-- `PaperLib.Semigroup.TrivialIdealExtension H K` is nontrivial when both $H$ and $K$ are
nonempty. -/
instance instNontrivial [Nonempty H] [Nonempty K] : Nontrivial (TrivialIdealExtension H K) :=
  inferInstanceAs (Nontrivial (H ⊕ K))
end BasicAPI

section AlgebraicInstances
/-- Multiplication on `PaperLib.Semigroup.TrivialIdealExtension H K`: extends the multiplications
on $H$ and $K$ with $h \cdot k = k \cdot h = k$ for $h \in H$ and $k \in K$. -/
instance instMul {H K : Type*} [Mul H] [Mul K] : Mul (TrivialIdealExtension H K) where
  mul := Sum.elim (fun h₁ ↦ Sum.elim (fun h₂ ↦ inl (h₁ * h₂)) inr)
    (fun k₁ ↦ Sum.elim (fun _ ↦ inr k₁) (fun k₂ ↦ inr (k₁ * k₂)))

@[simp, grind =] theorem inl_mul_inl {H K : Type*} [Mul H] [Mul K] (h₁ h₂ : H) :
    (inl h₁ : TrivialIdealExtension H K) * inl h₂ = inl (h₁ * h₂) := by rfl

@[simp, grind =] theorem inl_mul_inr {H K : Type*} [Mul H] [Mul K] (h : H) (k : K) :
    (inl h : TrivialIdealExtension H K) * inr k = inr k := by rfl

@[simp, grind =] theorem inr_mul_inl {H K : Type*} [Mul H] [Mul K] (k : K) (h : H) :
    (inr k : TrivialIdealExtension H K) * inl h = inr k := by rfl

@[simp, grind =] theorem inr_mul_inr {H K : Type*} [Mul H] [Mul K] (k₁ k₂ : K) :
    (inr k₁ : TrivialIdealExtension H K) * inr k₂ = inr (k₁ * k₂) := by rfl

/-- Semigroup structure on `PaperLib.Semigroup.TrivialIdealExtension H K`. -/
instance instSemigroup {H K : Type*} [Semigroup H] [Semigroup K] :
    Semigroup (TrivialIdealExtension H K) where
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [mul_assoc]

/-- Commutative semigroup structure on `PaperLib.Semigroup.TrivialIdealExtension H K`. -/
instance instCommSemigroup {H K : Type*} [CommSemigroup H] [CommSemigroup K] :
    CommSemigroup (TrivialIdealExtension H K) where
  mul_comm a b := by cases a <;> cases b <;> simp [mul_comm]

/-- Identity element $1 = \mathrm{inl}\, 1_H$ on `PaperLib.Semigroup.TrivialIdealExtension H K`. -/
instance instOne {H K : Type*} [One H] : One (TrivialIdealExtension H K) := ⟨inl 1⟩

@[simp, grind =_] theorem one_eq_inl {H K : Type*} [One H] :
    (1 : TrivialIdealExtension H K) = inl 1 := by rfl

/-- `MulOneClass` structure on `PaperLib.Semigroup.TrivialIdealExtension H K`. -/
instance instMulOneClass {H K : Type*} [MulOneClass H] [Mul K] :
    MulOneClass (TrivialIdealExtension H K) where
  one_mul a := by cases a <;> simp
  mul_one a := by cases a <;> simp

/-- Monoid structure on `PaperLib.Semigroup.TrivialIdealExtension H K` for monoid $H$ and
semigroup $K$. -/
instance instMonoid {H K : Type*} [Monoid H] [Semigroup K] :
    Monoid (TrivialIdealExtension H K) where
  one_mul a := by cases a <;> simp
  mul_one a := by cases a <;> simp

/-- Commutative monoid structure on `PaperLib.Semigroup.TrivialIdealExtension H K`. -/
instance instCommMonoid {H K : Type*} [CommMonoid H] [CommSemigroup K] :
    CommMonoid (TrivialIdealExtension H K) where
  mul_comm a b := by cases a <;> cases b <;> simp [mul_comm]
end AlgebraicInstances

section Homomorphisms
/-- Canonical semigroup embedding $H \to_{\mathrm{n}*} H \oslash K$. -/
def inlMulHom {H K : Type*} [Mul H] [Mul K] : H →ₙ* TrivialIdealExtension H K where
  toFun := inl; map_mul' _ _ := rfl

@[simp, grind =] theorem inlMulHom_apply {H K : Type*} [Mul H] [Mul K] (h : H) :
    (inlMulHom (H := H) (K := K)) h = inl h := by rfl

/-- Canonical monoid embedding $H \to^* H \oslash K$. -/
def inlMonoidHom {H K : Type*} [MulOneClass H] [Mul K] : H →* TrivialIdealExtension H K where
  toFun := inl; map_one' := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem inlMonoidHom_apply {H K : Type*} [MulOneClass H] [Mul K] (h : H) :
    (inlMonoidHom (H := H) (K := K)) h = inl h := by rfl

/-- Canonical semigroup embedding $K \to_{\mathrm{n}*} H \oslash K$. -/
def inrMulHom {H K : Type*} [Mul H] [Mul K] : K →ₙ* TrivialIdealExtension H K where
  toFun := inr; map_mul' _ _ := rfl

@[simp, grind =] theorem inrMulHom_apply {H K : Type*} [Mul H] [Mul K] (k : K) :
    (inrMulHom (H := H) (K := K)) k = inr k := by rfl

/-- When $K$ is empty, `PaperLib.Semigroup.TrivialIdealExtension H K` is multiplicatively
isomorphic to $H$. -/
def mulEquivLeftOfIsEmpty {H K : Type*} [Mul H] [Mul K] [IsEmpty K] :
    TrivialIdealExtension H K ≃* H where
  toFun := elim id (fun k ↦ IsEmpty.elim ‹IsEmpty K› k)
  invFun := inl
  left_inv x := by cases x with | inl _ => rfl | inr k => exact IsEmpty.elim ‹IsEmpty K› k
  right_inv _ := rfl
  map_mul' x y := by
    cases x with
    | inl _ => cases y with | inl _ => rfl | inr k => exact IsEmpty.elim ‹IsEmpty K› k
    | inr k => exact IsEmpty.elim ‹IsEmpty K› k

@[simp, grind =] theorem mulEquivLeftOfIsEmpty_inl {H K : Type*} [Mul H] [Mul K] [IsEmpty K]
    (h : H) : mulEquivLeftOfIsEmpty (K := K) (inl h) = h := by rfl

@[simp, grind =] theorem mulEquivLeftOfIsEmpty_symm_apply {H K : Type*} [Mul H] [Mul K] [IsEmpty K]
    (h : H) : (mulEquivLeftOfIsEmpty (H := H) (K := K)).symm h = inl h := by rfl
end Homomorphisms

section StructureTheorems
/-- `PaperLib.Semigroup.TrivialIdealExtension H K` is commutative if and only if both $H$ and $K$
are commutative. -/
theorem isComm_iff {H K : Type*} [Semigroup H] [Semigroup K] :
    (∀ x y : TrivialIdealExtension H K, x * y = y * x) ↔
      (∀ a b : H, a * b = b * a) ∧ (∀ a b : K, a * b = b * a) := by
  refine ⟨fun h ↦ ⟨fun a b ↦ inl_injective (K := K)
      (by simpa only [inl_mul_inl] using h (inl a) (inl b)),
      fun a b ↦ inr_injective (H := H)
      (by simpa only [inr_mul_inr] using h (inr a) (inr b))⟩, fun ⟨hH, hK⟩ x y ↦ ?_⟩
  cases x <;> cases y <;> simp [hH _, hK _]

/-- When $H$ is nonempty, `PaperLib.Semigroup.TrivialIdealExtension H K` admits a two-sided
identity element if and only if $H$ admits a two-sided identity element. -/
theorem exists_identity_iff {H K : Type*} [Semigroup H] [Semigroup K] [Nonempty H] :
    (∃ e : TrivialIdealExtension H K, ∀ x, e * x = x ∧ x * e = x) ↔
      ∃ e : H, ∀ h : H, e * h = h ∧ h * e = h := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ⟨inl e, fun x ↦ ?_⟩⟩
  · cases e with
    | inl e₀ =>
      exact ⟨e₀, fun h ↦ ⟨inl_injective (K := K) (by simpa only [inl_mul_inl] using (he (inl h)).1),
        inl_injective (K := K) (by simpa only [inl_mul_inl] using (he (inl h)).2)⟩⟩
    | inr k =>
      obtain ⟨h⟩ := ‹Nonempty H›
      exact False.elim (inr_ne_inl k h (by simpa only [inr_mul_inl] using (he (inl h)).1))
  · cases x with
    | inl h =>
      exact ⟨(inl_mul_inl e h).trans (congrArg inl (he h).1),
        (inl_mul_inl h e).trans (congrArg inl (he h).2)⟩
    | inr _ => exact ⟨by simp, by simp⟩

/-- No element of the ideal component $K$ is a unit in
`PaperLib.Semigroup.TrivialIdealExtension H K`. -/
@[simp] theorem not_isUnit_inr {H K : Type*} [Monoid H] [Semigroup K] (k : K) :
    ¬ IsUnit (inr k : TrivialIdealExtension H K) := by
  rintro ⟨u, hu⟩
  have h1 : (inr k : TrivialIdealExtension H K) * u⁻¹.1 = 1 := hu ▸ u.mul_inv
  cases hinv : (u⁻¹ : (TrivialIdealExtension H K)ˣ).1 with
  | inl _ => rw [hinv, inr_mul_inl, one_eq_inl] at h1; exact inr_ne_inl k 1 h1
  | inr k' => rw [hinv, inr_mul_inr, one_eq_inl] at h1; exact inr_ne_inl (k * k') 1 h1

/-- An element `inl h` is a unit in `PaperLib.Semigroup.TrivialIdealExtension H K` if and only if
$h$ is a unit in $H$. -/
@[simp, grind =] theorem isUnit_inl_iff {H K : Type*} [Monoid H] [Semigroup K] {h : H} :
    IsUnit (inl h : TrivialIdealExtension H K) ↔ IsUnit h := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hu ↦ by simpa using hu.map (inlMonoidHom (H := H) (K := K))⟩
  have hmul : (inl h : TrivialIdealExtension H K) * u⁻¹.1 = 1 := hu ▸ u.mul_inv
  have hmul' : (u⁻¹ : (TrivialIdealExtension H K)ˣ).1 * inl h = 1 := hu ▸ u.inv_mul
  cases hinv : (u⁻¹ : (TrivialIdealExtension H K)ˣ).1 with
  | inr k => rw [hinv, inl_mul_inr, one_eq_inl] at hmul; exact False.elim (inr_ne_inl k 1 hmul)
  | inl h' =>
    rw [hinv, inl_mul_inl, one_eq_inl, inl_inj] at hmul hmul'
    exact ⟨⟨h, h', hmul, hmul'⟩, rfl⟩

/-- An element of `PaperLib.Semigroup.TrivialIdealExtension H K` is a unit if and only if it is
`inl h` for some unit $h \in H$. -/
theorem isUnit_iff {H K : Type*} [Monoid H] [Semigroup K] {x : TrivialIdealExtension H K} :
    IsUnit x ↔ ∃ h : H, IsUnit h ∧ x = inl h := by
  cases x <;> simp only [isUnit_inl_iff, not_isUnit_inr, inl_inj, inr_ne_inl, and_false,
    exists_eq_right', exists_false]

/-- Canonical isomorphism `(TrivialIdealExtension H K)ˣ ≃* Hˣ` induced by
`PaperLib.Semigroup.TrivialIdealExtension.inlMonoidHom`. -/
def unitsMulEquiv {H K : Type*} [Monoid H] [Semigroup K] :
    (TrivialIdealExtension H K)ˣ ≃* Hˣ :=
  have h_inl : ∀ w : (TrivialIdealExtension H K)ˣ,
      inl (elim id (fun _ ↦ (1 : H)) (w : TrivialIdealExtension H K)) =
        (w : TrivialIdealExtension H K) := fun w ↦ by
    cases hw : (w : TrivialIdealExtension H K) with
    | inl h => rfl
    | inr k => exact False.elim (not_isUnit_inr k (hw ▸ w.isUnit))
  let toFun : (TrivialIdealExtension H K)ˣ → Hˣ := fun u ↦
    { val := elim id (fun _ ↦ 1) (u : TrivialIdealExtension H K)
      inv := elim id (fun _ ↦ 1) ((u⁻¹ : (TrivialIdealExtension H K)ˣ) :
        TrivialIdealExtension H K)
      val_inv := inl_injective (K := K) (by
        change inl (_ * _) = inl 1; rw [← inl_mul_inl, h_inl u, h_inl u⁻¹, Units.mul_inv,
          one_eq_inl])
      inv_val := inl_injective (K := K) (by
        change inl (_ * _) = inl 1; rw [← inl_mul_inl, h_inl u⁻¹, h_inl u, Units.inv_mul,
          one_eq_inl]) }
  { toFun := toFun
    invFun := fun v ↦ Units.map (inlMonoidHom (H := H) (K := K)) v
    left_inv := fun u ↦ Units.ext (by simpa using h_inl u)
    right_inv := fun _ ↦ Units.ext (by rfl)
    map_mul' := fun u v ↦ Units.ext (inl_injective (K := K) (by
      rw [Units.val_mul]; change inl _ = inl (_ * _)
      rw [← inl_mul_inl, h_inl (u * v), h_inl u, h_inl v, Units.val_mul])) }

@[simp, grind =] theorem unitsMulEquiv_apply {H K : Type*} [Monoid H] [Semigroup K]
    (u : (TrivialIdealExtension H K)ˣ) :
    ((unitsMulEquiv u : Hˣ) : H) =
      elim id (fun _ ↦ 1) (u : TrivialIdealExtension H K) := by rfl

@[simp, grind =] theorem unitsMulEquiv_symm_apply {H K : Type*} [Monoid H] [Semigroup K]
    (v : Hˣ) :
    (unitsMulEquiv (H := H) (K := K)).symm v = Units.map inlMonoidHom v := by rfl

@[simp, grind =] theorem unitsMulEquiv_map_inl {H K : Type*} [Monoid H] [Semigroup K]
    (v : Hˣ) : unitsMulEquiv (K := K) (Units.map inlMonoidHom v) = v := Units.ext (by rfl)

/-- Applying `inl` to `unitsMulEquiv u` recovers `(u : TrivialIdealExtension H K)`. -/
theorem inl_coe_unitsMulEquiv {H K : Type*} [Monoid H] [Semigroup K]
    (u : (TrivialIdealExtension H K)ˣ) :
    inl ((unitsMulEquiv u : Hˣ) : H) = (u : TrivialIdealExtension H K) := by
  cases hu : (u : TrivialIdealExtension H K) with
  | inl h => rw [unitsMulEquiv_apply, hu, elim_inl]; rfl
  | inr k => exact False.elim (not_isUnit_inr k (hu ▸ u.isUnit))
end StructureTheorems

end TrivialIdealExtension

end Semigroup

/-! ### 2. Internal Trivial Ideal Extension Characterization -/

namespace Monoid

section InternalCharacterization

open PaperLib.Semigroup (TrivialIdealExtension)

/-- A monoid $M$ is internally the *trivial ideal extension of its non-units by its units* if
its non-units form a subsemigroup and every unit acts trivially on both sides on every non-unit. -/
def IsTrivialIdealExtOfNonUnits (M : Type*) [Monoid M] : Prop :=
  IsNonUnitsSubsemigroup M ∧ ∀ u y : M, IsUnit u → ¬ IsUnit y → u * y = y ∧ y * u = y

/-- Definitional unfolding of `PaperLib.Monoid.IsTrivialIdealExtOfNonUnits`. -/
lemma isTrivialIdealExtOfNonUnits_def (M : Type*) [Monoid M] :
    IsTrivialIdealExtOfNonUnits M =
      (IsNonUnitsSubsemigroup M ∧ ∀ u y : M, IsUnit u → ¬ IsUnit y → u * y = y ∧ y * u = y) := by
  rfl

/-- Characterization of `PaperLib.Monoid.IsTrivialIdealExtOfNonUnits`. -/
@[grind =] theorem isTrivialIdealExtOfNonUnits_iff {M : Type*} [Monoid M] :
    IsTrivialIdealExtOfNonUnits M ↔
      IsNonUnitsSubsemigroup M ∧ ∀ u y : M, IsUnit u → ¬ IsUnit y → u * y = y ∧ y * u = y :=
  Iff.rfl

/-- Canonical multiplicative isomorphism
`M ≃* PaperLib.Semigroup.TrivialIdealExtension Mˣ (nonUnitsSubsemigroup M hsub)` for a monoid
satisfying `PaperLib.Monoid.IsTrivialIdealExtOfNonUnits M`. -/
noncomputable def IsTrivialIdealExtOfNonUnits.mulEquiv {M : Type*} [Monoid M]
    (h : IsTrivialIdealExtOfNonUnits M) :
    M ≃* TrivialIdealExtension Mˣ
      (nonUnitsSubsemigroup M (isTrivialIdealExtOfNonUnits_iff.mp h).1) := by
  classical
  have hsub : IsNonUnitsSubsemigroup M := (isTrivialIdealExtOfNonUnits_iff.mp h).1
  let e : M ≃ TrivialIdealExtension Mˣ (nonUnitsSubsemigroup M hsub) :=
    { toFun := fun x ↦ if hx : IsUnit x then TrivialIdealExtension.inl hx.unit
        else TrivialIdealExtension.inr ⟨x, (mem_nonUnitsSubsemigroup hsub).mpr hx⟩
      invFun := TrivialIdealExtension.elim Units.val Subtype.val
      left_inv := fun x ↦ by dsimp; split_ifs with hx <;> first | exact hx.unit_spec | rfl
      right_inv := fun z ↦ by
        cases z with
        | inl u => dsimp; split_ifs with hu
                   · exact congrArg TrivialIdealExtension.inl (Units.ext hu.unit_spec)
                   · exact False.elim (hu u.isUnit)
        | inr y => dsimp; split_ifs with hy
                   · exact False.elim ((mem_nonUnitsSubsemigroup hsub).mp y.2 hy)
                   · rfl }
  have hinv_mul : ∀ a b : TrivialIdealExtension Mˣ (nonUnitsSubsemigroup M hsub),
      e.symm (a * b) = e.symm a * e.symm b := fun a b ↦ by
    cases a with
    | inl u => cases b with
      | inl _ => simp [e]
      | inr y =>
        simp only [e, Equiv.coe_fn_symm_mk, TrivialIdealExtension.inl_mul_inr,
          TrivialIdealExtension.elim_inr, TrivialIdealExtension.elim_inl]
        exact ((isTrivialIdealExtOfNonUnits_iff.mp h).2 u y u.isUnit
          ((mem_nonUnitsSubsemigroup hsub).mp y.2)).1.symm
    | inr x => cases b with
      | inl v =>
        simp only [e, Equiv.coe_fn_symm_mk, TrivialIdealExtension.inr_mul_inl,
          TrivialIdealExtension.elim_inr, TrivialIdealExtension.elim_inl]
        exact ((isTrivialIdealExtOfNonUnits_iff.mp h).2 v x v.isUnit
          ((mem_nonUnitsSubsemigroup hsub).mp x.2)).2.symm
      | inr _ => simp [e]
  exact
    { toEquiv := e
      map_mul' := fun x y ↦ by
        change e (x * y) = e x * e y
        nth_rw 1 [← e.symm_apply_apply x, ← e.symm_apply_apply y]
        rw [← hinv_mul, e.apply_symm_apply] }

@[simp, grind =] theorem IsTrivialIdealExtOfNonUnits.mulEquiv_coe_unit {M : Type*} [Monoid M]
    (h : IsTrivialIdealExtOfNonUnits M) (u : Mˣ) :
    h.mulEquiv (u : M) = TrivialIdealExtension.inl u :=
  (h.mulEquiv.eq_symm_apply).mp (by rfl)

@[simp, grind =] theorem IsTrivialIdealExtOfNonUnits.mulEquiv_coe_nonUnit {M : Type*} [Monoid M]
    (h : IsTrivialIdealExtOfNonUnits M)
    (y : nonUnitsSubsemigroup M (isTrivialIdealExtOfNonUnits_iff.mp h).1) :
    h.mulEquiv (y : M) = TrivialIdealExtension.inr y :=
  (h.mulEquiv.eq_symm_apply).mp (by rfl)

/-- Evaluation of `IsTrivialIdealExtOfNonUnits.mulEquiv` on an arbitrary unit of $M$. -/
theorem IsTrivialIdealExtOfNonUnits.mulEquiv_of_isUnit {M : Type*} [Monoid M]
    (h : IsTrivialIdealExtOfNonUnits M) {x : M} (hx : IsUnit x) :
    h.mulEquiv x = TrivialIdealExtension.inl hx.unit := by
  simpa only [IsUnit.unit_spec] using h.mulEquiv_coe_unit hx.unit

/-- Evaluation of `IsTrivialIdealExtOfNonUnits.mulEquiv` on an arbitrary non-unit of $M$. -/
theorem IsTrivialIdealExtOfNonUnits.mulEquiv_of_not_isUnit {M : Type*} [Monoid M]
    (h : IsTrivialIdealExtOfNonUnits M) {x : M} (hx : ¬ IsUnit x) :
    h.mulEquiv x = TrivialIdealExtension.inr
      ⟨x, (mem_nonUnitsSubsemigroup (isTrivialIdealExtOfNonUnits_iff.mp h).1).mpr hx⟩ :=
  h.mulEquiv_coe_nonUnit
    ⟨x, (mem_nonUnitsSubsemigroup (isTrivialIdealExtOfNonUnits_iff.mp h).1).mpr hx⟩

@[simp, grind =] theorem IsTrivialIdealExtOfNonUnits.mulEquiv_symm_apply {M : Type*} [Monoid M]
    (h : IsTrivialIdealExtOfNonUnits M)
    (z : TrivialIdealExtension Mˣ
      (nonUnitsSubsemigroup M (isTrivialIdealExtOfNonUnits_iff.mp h).1)) :
    (h.mulEquiv).symm z = TrivialIdealExtension.elim Units.val Subtype.val z := by rfl

/-- Inverse evaluation of `IsTrivialIdealExtOfNonUnits.mulEquiv` on `inl u`. -/
theorem IsTrivialIdealExtOfNonUnits.mulEquiv_symm_inl {M : Type*} [Monoid M]
    (h : IsTrivialIdealExtOfNonUnits M) (u : Mˣ) :
    (h.mulEquiv).symm (TrivialIdealExtension.inl u) = (u : M) := by rfl

/-- Inverse evaluation of `IsTrivialIdealExtOfNonUnits.mulEquiv` on `inr y`. -/
theorem IsTrivialIdealExtOfNonUnits.mulEquiv_symm_inr {M : Type*} [Monoid M]
    (h : IsTrivialIdealExtOfNonUnits M)
    (y : nonUnitsSubsemigroup M (isTrivialIdealExtOfNonUnits_iff.mp h).1) :
    (h.mulEquiv).symm (TrivialIdealExtension.inr y) = (y : M) := by rfl

/-- A monoid $M$ satisfies `PaperLib.Monoid.IsTrivialIdealExtOfNonUnits M` if and only if its
non-units form a subsemigroup and the canonical map $M^\times \oslash (M \setminus M^\times) \to M$
is a monoid isomorphism. -/
theorem isTrivialIdealExtOfNonUnits_iff_exists_mulEquiv {M : Type*} [Monoid M] :
    IsTrivialIdealExtOfNonUnits M ↔
      ∃ hsub : IsNonUnitsSubsemigroup M,
        ∃ e : TrivialIdealExtension Mˣ (nonUnitsSubsemigroup M hsub) ≃* M,
          (∀ u : Mˣ, e (TrivialIdealExtension.inl u) = u) ∧
            ∀ y : nonUnitsSubsemigroup M hsub, e (TrivialIdealExtension.inr y) = y := by
  refine ⟨fun h ↦ ⟨(isTrivialIdealExtOfNonUnits_iff.mp h).1, h.mulEquiv.symm,
    h.mulEquiv_symm_inl, h.mulEquiv_symm_inr⟩, ?_⟩
  rintro ⟨hsub, e, heu, hey⟩
  refine isTrivialIdealExtOfNonUnits_iff.mpr ⟨hsub, fun u y hu hy ↦ ?_⟩
  obtain ⟨u', rfl⟩ := hu
  let y' : nonUnitsSubsemigroup M hsub := ⟨y, (mem_nonUnitsSubsemigroup hsub).mpr hy⟩
  refine ⟨?_, ?_⟩
  · change (u' : M) * (y' : M) = (y' : M)
    rw [← heu u', ← hey y', ← map_mul, TrivialIdealExtension.inl_mul_inr, hey y']
  · change (y' : M) * (u' : M) = (y' : M)
    rw [← hey y', ← heu u', ← map_mul, TrivialIdealExtension.inr_mul_inl, hey y']

/-- For any group $G$ and semigroup $K$, `PaperLib.Semigroup.TrivialIdealExtension G K` satisfies
`PaperLib.Monoid.IsTrivialIdealExtOfNonUnits`. -/
theorem isTrivialIdealExtOfNonUnits_trivialIdealExtension {G K : Type*} [Group G] [Semigroup K] :
    IsTrivialIdealExtOfNonUnits (TrivialIdealExtension G K) := by
  rw [isTrivialIdealExtOfNonUnits_iff, isNonUnitsSubsemigroup_iff]
  refine ⟨fun x y hx hy ↦ ?_, fun u y hu hy ↦ ?_⟩
  · cases x with
    | inl g => exact False.elim (hx (TrivialIdealExtension.isUnit_inl_iff.mpr (Group.isUnit g)))
    | inr _ => cases y with
      | inl g => exact False.elim (hy (TrivialIdealExtension.isUnit_inl_iff.mpr (Group.isUnit g)))
      | inr _ =>
        rw [TrivialIdealExtension.inr_mul_inr]
        exact TrivialIdealExtension.not_isUnit_inr _
  · cases u with
    | inr k => exact False.elim (TrivialIdealExtension.not_isUnit_inr k hu)
    | inl _ => cases y with
      | inl g' => exact False.elim (hy (TrivialIdealExtension.isUnit_inl_iff.mpr (Group.isUnit g')))
      | inr _ => exact ⟨by simp, by simp⟩

/-- Multiplicative equivalences preserve `PaperLib.Monoid.IsNonUnitsSubsemigroup`. -/
theorem isNonUnitsSubsemigroup_congr {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) :
    IsNonUnitsSubsemigroup M ↔ IsNonUnitsSubsemigroup N := by
  rw [isNonUnitsSubsemigroup_iff, isNonUnitsSubsemigroup_iff]
  simp only [e.surjective.forall, ← map_mul, MulEquiv.isUnit_map]

/-- Multiplicative equivalences preserve `PaperLib.Monoid.IsTrivialIdealExtOfNonUnits`. -/
theorem isTrivialIdealExtOfNonUnits_congr {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) :
    IsTrivialIdealExtOfNonUnits M ↔ IsTrivialIdealExtOfNonUnits N := by
  rw [isTrivialIdealExtOfNonUnits_iff, isTrivialIdealExtOfNonUnits_iff,
    isNonUnitsSubsemigroup_congr e]
  refine and_congr_right fun _ ↦ ?_
  simp only [e.surjective.forall, MulEquiv.isUnit_map, ← map_mul, e.injective.eq_iff]

/-- Passing to `MulOpposite` preserves `PaperLib.Monoid.IsNonUnitsSubsemigroup`. -/
theorem isNonUnitsSubsemigroup_op_iff {M : Type*} [Monoid M] :
    IsNonUnitsSubsemigroup Mᵐᵒᵖ ↔ IsNonUnitsSubsemigroup M := by
  rw [isNonUnitsSubsemigroup_iff, isNonUnitsSubsemigroup_iff]
  simp only [MulOpposite.op_surjective.forall, ← MulOpposite.op_mul, isUnit_op]
  exact ⟨fun h x y hx hy ↦ h y x hy hx, fun h x y hx hy ↦ h y x hy hx⟩

/-- Passing to `MulOpposite` preserves `PaperLib.Monoid.IsTrivialIdealExtOfNonUnits`. -/
theorem isTrivialIdealExtOfNonUnits_op_iff {M : Type*} [Monoid M] :
    IsTrivialIdealExtOfNonUnits Mᵐᵒᵖ ↔ IsTrivialIdealExtOfNonUnits M := by
  rw [isTrivialIdealExtOfNonUnits_iff, isTrivialIdealExtOfNonUnits_iff,
    isNonUnitsSubsemigroup_op_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [MulOpposite.op_surjective.forall, isUnit_op, ← MulOpposite.op_mul,
    MulOpposite.op_injective.eq_iff]
  exact ⟨fun h u y hu hy ↦ (h u y hu hy).symm, fun h u y hu hy ↦ (h u y hu hy).symm⟩

end InternalCharacterization

/-! ### 3. Unit-Cancellativity of `PaperLib.Semigroup.TrivialIdealExtension` -/

section UnitCancellativity

open PaperLib.Semigroup (TrivialIdealExtension)

/-- Sharp characterization of unit-cancellativity for
`PaperLib.Semigroup.TrivialIdealExtension H K` when $K$ is nonempty: $H \oslash K$ is
unit-cancellative if and only if $H$ is a group (every element of $H$ is a unit) and
$x y \neq x \neq y x$ for all $x, y \in K$. -/
theorem isUnitCancellative_trivialIdealExtension_iff {H K : Type*} [Monoid H] [Semigroup K]
    [Nonempty K] :
    IsUnitCancellative (TrivialIdealExtension H K) ↔
      (∀ h : H, IsUnit h) ∧ (∀ x y : K, x * y ≠ x ∧ y * x ≠ x) := by
  rw [isUnitCancellative_iff]
  refine ⟨fun huc ↦ ⟨fun h ↦ ?_, fun x y ↦ ?_⟩, fun ⟨hH, hK⟩ a b hb ↦ ?_⟩
  · by_contra hnh
    obtain ⟨k⟩ := ‹Nonempty K›
    exact (huc (TrivialIdealExtension.inr k) (TrivialIdealExtension.inl h)
      (mt TrivialIdealExtension.isUnit_inl_iff.mp hnh)).1 (by simp)
  · have hpair := huc (TrivialIdealExtension.inr x) (TrivialIdealExtension.inr y)
      (TrivialIdealExtension.not_isUnit_inr y)
    exact ⟨fun hxy ↦ hpair.1
        ((TrivialIdealExtension.inr_mul_inr x y).trans (congrArg TrivialIdealExtension.inr hxy)),
      fun hyx ↦ hpair.2
        ((TrivialIdealExtension.inr_mul_inr y x).trans (congrArg TrivialIdealExtension.inr hyx))⟩
  · cases b with
    | inl h => exact False.elim (hb (TrivialIdealExtension.isUnit_inl_iff.mpr (hH h)))
    | inr y => cases a with
      | inl h =>
        exact ⟨by simp, by simp⟩
      | inr x =>
        exact ⟨fun h ↦ (hK x y).1 (by simpa using h), fun h ↦ (hK x y).2 (by simpa using h)⟩

/-- For a group $H$ and an arbitrary (possibly empty) semigroup $K$,
`PaperLib.Semigroup.TrivialIdealExtension H K` is unit-cancellative if and only if
$x y \neq x \neq y x$ for all $x, y \in K$. -/
theorem isUnitCancellative_trivialIdealExtension_iff_of_group {H K : Type*} [Group H]
    [Semigroup K] :
    IsUnitCancellative (TrivialIdealExtension H K) ↔ ∀ x y : K, x * y ≠ x ∧ y * x ≠ x := by
  by_cases hne : Nonempty K
  · rw [isUnitCancellative_trivialIdealExtension_iff]
    exact and_iff_right fun h ↦ Group.isUnit h
  · rw [not_nonempty_iff] at hne
    refine ⟨fun _ x ↦ IsEmpty.elim hne x, fun _ ↦ ?_⟩
    rw [isUnitCancellative_iff]
    intro _ b hb
    cases b with
    | inl h => exact False.elim (hb (TrivialIdealExtension.isUnit_inl_iff.mpr (Group.isUnit h)))
    | inr k => exact IsEmpty.elim hne k

/-- Unconditional unit-cancellativity criterion when $H$ is a group and $K$ satisfies
$x y \neq x \neq y x$ for all $x, y \in K$. -/
theorem isUnitCancellative_trivialIdealExtension_of_group {H K : Type*} [Group H] [Semigroup K]
    (hK : ∀ x y : K, x * y ≠ x ∧ y * x ≠ x) :
    IsUnitCancellative (TrivialIdealExtension H K) :=
  isUnitCancellative_trivialIdealExtension_iff_of_group.mpr hK

/-- When $K$ is empty, unit-cancellativity of `PaperLib.Semigroup.TrivialIdealExtension H K`
reduces to unit-cancellativity of $H$. -/
theorem isUnitCancellative_trivialIdealExtension_of_isEmpty {H K : Type*} [Monoid H] [Semigroup K]
    [IsEmpty K] :
    IsUnitCancellative (TrivialIdealExtension H K) ↔ IsUnitCancellative H :=
  isUnitCancellative_congr TrivialIdealExtension.mulEquivLeftOfIsEmpty

/-- If $H$ is a group and $K$ is an idempotent-free cancellative semigroup, then
`PaperLib.Semigroup.TrivialIdealExtension H K` is unit-cancellative. -/
theorem isUnitCancellative_trivialIdealExtension_of_cancel_no_idempotent {H K : Type*} [Group H]
    [Semigroup K] [IsCancelMul K] (hK : ∀ k : K, ¬ IsIdempotentElem k) :
    IsUnitCancellative (TrivialIdealExtension H K) := by
  refine isUnitCancellative_trivialIdealExtension_of_group fun x y ↦ ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩
  · exact hK y (mul_left_cancel (a := x) ((mul_assoc x y y).symm.trans (congrArg (· * y) hxy)))
  · exact hK y (mul_right_cancel (b := x) ((mul_assoc y y x).trans (congrArg (y * ·) hyx)))

/-- Whenever $H$ is nontrivial and $K$ is nonempty, `PaperLib.Semigroup.TrivialIdealExtension H K`
is not cancellative. -/
theorem not_isCancelMul_trivialIdealExtension {H K : Type*} [Mul H] [Mul K] [Nontrivial H]
    [Nonempty K] : ¬ IsCancelMul (TrivialIdealExtension H K) := by
  intro hc
  obtain ⟨h₁, h₂, hne⟩ := exists_pair_ne H; obtain ⟨k⟩ := ‹Nonempty K›
  have heq : (TrivialIdealExtension.inl h₁ : TrivialIdealExtension H K) *
      TrivialIdealExtension.inr k =
      TrivialIdealExtension.inl h₂ * TrivialIdealExtension.inr k := by simp
  exact hne (TrivialIdealExtension.inl_injective (mul_right_cancel heq))
end UnitCancellativity
end Monoid

/-! ### 4. Concrete Separating Witnesses -/

namespace Semigroup

/-- Concrete non-cancellative idempotent-free semigroup on $\mathbb{N}_+ \times \mathrm{Fin}\, 2$
with multiplication $(a, i) \cdot (b, j) = (a + b, i)$. -/
@[ext] structure PNatLeftZero where
  /-- Positive natural first coordinate with additive multiplication. -/
  fst : ℕ+
  /-- Binary tag second coordinate with left-zero multiplication. -/
  snd : Fin 2
  deriving DecidableEq

namespace PNatLeftZero

/-- Semigroup structure on `PaperLib.Semigroup.PNatLeftZero` with
$(a, i) \cdot (b, j) = (a + b, i)$. -/
instance instSemigroup : Semigroup PNatLeftZero where
  mul x y := ⟨x.fst + y.fst, x.snd⟩
  mul_assoc x y z := PNatLeftZero.ext (add_assoc x.fst y.fst z.fst) rfl

@[simp, grind =] theorem fst_mul (x y : PNatLeftZero) : (x * y).fst = x.fst + y.fst := by rfl

@[simp, grind =] theorem snd_mul (x y : PNatLeftZero) : (x * y).snd = x.snd := by rfl

/-- `PaperLib.Semigroup.PNatLeftZero` is nonempty. -/
instance instNonempty : Nonempty PNatLeftZero := ⟨⟨1, 0⟩⟩

/-- In `PaperLib.Semigroup.PNatLeftZero`, $x y \neq x$ and $y x \neq x$ hold unconditionally. -/
theorem mul_ne_left_and_right (x y : PNatLeftZero) : x * y ≠ x ∧ y * x ≠ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hf : ((x.fst + y.fst : ℕ+) : ℕ) = (x.fst : ℕ) := congrArg (fun z ↦ (z.fst : ℕ)) h
    have hy := y.fst.pos; rw [PNat.add_coe] at hf; omega
  · have hf : ((y.fst + x.fst : ℕ+) : ℕ) = (x.fst : ℕ) := congrArg (fun z ↦ (z.fst : ℕ)) h
    have hy := y.fst.pos; rw [PNat.add_coe] at hf; omega

/-- No element of `PaperLib.Semigroup.PNatLeftZero` is idempotent. -/
theorem not_isIdempotentElem (x : PNatLeftZero) : ¬ IsIdempotentElem x :=
  fun h ↦ (mul_ne_left_and_right x x).1 h.eq

/-- `PaperLib.Semigroup.PNatLeftZero` is not cancellative. -/
theorem not_isCancelMul : ¬ IsCancelMul PNatLeftZero := fun _ ↦
  absurd (congrArg snd
    (mul_left_cancel (a := (⟨1, 0⟩ : PNatLeftZero)) (b := ⟨1, 0⟩) (c := ⟨1, 1⟩) (by rfl)))
    (by decide)
end PNatLeftZero
end Semigroup

namespace Monoid
section SeparatingWitnesses
open PaperLib.Semigroup (TrivialIdealExtension PNatLeftZero)

private lemma not_isIdempotentElem_multiplicative_pnat (k : Multiplicative ℕ+) :
    ¬ IsIdempotentElem k := fun hk ↦ by
  have hadd : ((Multiplicative.toAdd k : ℕ+) : ℕ) + ((Multiplicative.toAdd k : ℕ+) : ℕ) =
      ((Multiplicative.toAdd k : ℕ+) : ℕ) := by
    simpa only [IsIdempotentElem, toAdd_mul, PNat.add_coe] using
      congrArg (fun z : Multiplicative ℕ+ ↦ ((Multiplicative.toAdd z : ℕ+) : ℕ)) hk.eq
  have hk_pos := (Multiplicative.toAdd k).pos; omega

/-- Separating witness: `Multiplicative (ZMod 2)` is a group and `Multiplicative ℕ` is a
cancellative semigroup, yet `PaperLib.Semigroup.TrivialIdealExtension (Multiplicative (ZMod 2))
(Multiplicative ℕ)` is not unit-cancellative (because `0 : ℕ` yields an idempotent). -/
theorem not_isUnitCancellative_zmod2_nat :
    ¬ IsUnitCancellative (TrivialIdealExtension (Multiplicative (ZMod 2)) (Multiplicative ℕ)) := by
  rw [isUnitCancellative_trivialIdealExtension_iff]; exact fun ⟨_, hK⟩ ↦ (hK 1 1).1 (mul_one 1)

/-- Separating witness: `PaperLib.Semigroup.PNatLeftZero` is not cancellative, yet
`PaperLib.Semigroup.TrivialIdealExtension (Multiplicative (ZMod 2))
PaperLib.Semigroup.PNatLeftZero` is unit-cancellative. -/
private theorem isUnitCancellative_not_cancel_witness :
    IsUnitCancellative (TrivialIdealExtension (Multiplicative (ZMod 2)) PNatLeftZero) ∧
      ¬ IsCancelMul PNatLeftZero :=
  ⟨isUnitCancellative_trivialIdealExtension_of_group PNatLeftZero.mul_ne_left_and_right,
    PNatLeftZero.not_isCancelMul⟩

/-- Concrete unit-cancellative, non-cancellative monoid:
`PaperLib.Semigroup.TrivialIdealExtension (Multiplicative (ZMod 2)) (Multiplicative ℕ+)` is
unit-cancellative and not cancellative. -/
theorem isUnitCancellative_zmod2_pnat_not_cancel :
    IsUnitCancellative (TrivialIdealExtension (Multiplicative (ZMod 2)) (Multiplicative ℕ+)) ∧
      ¬ IsCancelMul (TrivialIdealExtension (Multiplicative (ZMod 2)) (Multiplicative ℕ+)) := by
  have hcancel : IsCancelMul (Multiplicative ℕ+) := ⟨⟩
  exact ⟨isUnitCancellative_trivialIdealExtension_of_cancel_no_idempotent
    not_isIdempotentElem_multiplicative_pnat, not_isCancelMul_trivialIdealExtension⟩

/-- Separating witness:
`PaperLib.Semigroup.TrivialIdealExtension (Multiplicative ℕ+) (Multiplicative ℕ+)` is
idempotent-free, yet extending `Multiplicative (ZMod 2)` by it is not unit-cancellative. -/
theorem not_isUnitCancellative_zmod2_pnatExt :
    (∀ k : TrivialIdealExtension (Multiplicative ℕ+) (Multiplicative ℕ+),
      ¬ IsIdempotentElem k) ∧
    ¬ IsUnitCancellative (TrivialIdealExtension (Multiplicative (ZMod 2))
      (TrivialIdealExtension (Multiplicative ℕ+) (Multiplicative ℕ+))) := by
  refine ⟨fun k hk ↦ ?_, fun huc ↦ (isUnitCancellative_trivialIdealExtension_iff.mp huc).2
    (TrivialIdealExtension.inr (Multiplicative.ofAdd 1))
    (TrivialIdealExtension.inl (Multiplicative.ofAdd 1)) |>.2 (by simp)⟩
  cases k with
  | inl a =>
    exact not_isIdempotentElem_multiplicative_pnat a (TrivialIdealExtension.inl_injective hk.eq)
  | inr b =>
    exact not_isIdempotentElem_multiplicative_pnat b (TrivialIdealExtension.inr_injective hk.eq)

/-- Sharpness witness for nonempty ideal component: `PaperLib.Semigroup.TrivialIdealExtension
(Multiplicative ℕ) PEmpty.{1}` is unit-cancellative even though `Multiplicative ℕ` is not a group.
-/
theorem isUnitCancellative_multiplicative_nat_empty :
    IsUnitCancellative (TrivialIdealExtension (Multiplicative ℕ) PEmpty.{1}) ∧
      ¬ ∀ h : Multiplicative ℕ, IsUnit h := by
  refine ⟨isUnitCancellative_trivialIdealExtension_of_isEmpty.mpr
    isAcyclic_multiplicative_nat.isUnitCancellative, fun h ↦ Nat.one_ne_zero ?_⟩
  simpa only [toAdd_ofAdd, toAdd_one] using
    congrArg Multiplicative.toAdd (isReduced_iff_forall_isUnit.mp isReduced_multiplicative_nat
      (Multiplicative.ofAdd (1 : ℕ)) (h _))

end SeparatingWitnesses

end Monoid

end PaperLib
