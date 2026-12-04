module

public import PaperLib.Algebra.MonoidFactorization.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial

import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.NNRat.Lemmas
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.HahnSeries.Map

/-!
# Semidomains, Monoid GCD Sets, and Laurent Extensions

Foundational algebra of *semidomains* (commutative semirings embeddable into integral domains),
monoid greatest-common-divisor sets, additive atoms versus multiplicative units in pointed
additively atomic semidomains, and support, unit, divisor-closedness, and additive atomicity
theorems for Laurent polynomials, Laurent series, and multivariable Laurent polynomial algebras.

## Main declarations

- `CommSemiring.IsSemidomain`, `CommSemiring.isSemidomain_iff_exists_injective_ringHom`,
  `CommSemiring.isSemidomain_iff_cancelAdd_nontrivial_mul_add`,
  `CommSemiring.IsSemidomain.of_injective`, `CommSemiring.IsSemidomain.of_injective_semidomain`,
  `CommSemiring.IsSemidomain.isCancelAdd`, `CommSemiring.IsSemidomain.nontrivial`,
  `CommSemiring.IsSemidomain.noZeroDivisors`, `CommSemiring.IsSemidomain.isCancelMulZero`,
  `CommSemiring.IsSemidomain.isDomain`.
- `AddMonoidAlgebra.finIntSuccRingEquiv`, `AddMonoidAlgebra.finIntSuccRingEquiv_single`,
  `AddMonoidAlgebra.finIntSuccRingEquiv_symm_C_mul_T`,
  `AddMonoidAlgebra.finIntSuccRingEquiv_symm_single`,
  `AddMonoidAlgebra.coeff_finIntSuccRingEquiv`,
  `AddMonoidAlgebra.coeff_finIntSuccRingEquiv_symm`.
- `CommSemiring.instIsSemidomainSubsemiring`, `CommSemiring.instIsSemidomainNat`,
  `CommSemiring.instIsSemidomainNNRat`, `CommSemiring.instIsSemidomainLaurentSeries`,
  `CommSemiring.instIsSemidomainLaurentPolynomial`,
  `CommSemiring.instIsSemidomainAddMonoidAlgebraFinInt`.
- `CommSemiring.gcdSet`, `CommSemiring.gcdSet_def`, `CommSemiring.mem_gcdSet_iff`,
  `CommSemiring.one_mem_gcdSet_iff`, `CommSemiring.one_mem_gcdSet_of_exists_isUnit`.
- `CommSemiring.isUnit_subset_addAtomSet`, `CommSemiring.addAtomSet_eq_units_iff_subset`,
  `CommSemiring.exists_unit_add_of_addAtomSet_eq_units`, `CommSemiring.addAtomSet_nat_eq_units`.
- `LaurentPolynomial.subsingleton_addUnits`, `LaurentSeries.subsingleton_addUnits`,
  `LaurentPolynomial.support_add_eq_union`, `LaurentPolynomial.support_mul_eq_add`,
  `LaurentSeries.support_add_eq_union`, `LaurentSeries.support_mul_eq_add`,
  `LaurentPolynomial.isUnit_iff_exists_unit_mul_T`, `LaurentSeries.isUnit_iff_exists_single`,
  `LaurentPolynomial.toLaurentSeries_divisorClosed`,
  `LaurentPolynomial.irreducible_toLaurentSeries`,
  `LaurentPolynomial.addIrreducible_iff_of_subsingleton_addUnits`,
  `LaurentPolynomial.isAtomicAddMonoid_of_isAtomicAddMonoid`,
  `LaurentPolynomial.addAtomSet_eq_units`.
-/

public section

universe u v

open scoped NNRat Pointwise

/-! ### Semidomains and Characterizations -/

namespace CommSemiring

section Semidomain

private def diffRel {S : Type u} [CommSemiring S] (x y : S × S) : Prop :=
  x.1 + y.2 = y.1 + x.2

private def diffSetoid {S : Type u} [CommSemiring S] [IsCancelAdd S] : Setoid (S × S) where
  r := diffRel
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun {x y z} hxy hyz ↦ by
        dsimp only [diffRel] at hxy hyz ⊢
        apply add_right_cancel (b := y.2)
        calc
          x.1 + z.2 + y.2 = (x.1 + y.2) + z.2 := by ac_rfl
          _ = (y.1 + x.2) + z.2 := by rw [hxy]
          _ = (y.1 + z.2) + x.2 := by ac_rfl
          _ = (z.1 + y.2) + x.2 := by rw [hyz]
          _ = z.1 + x.2 + y.2 := by ac_rfl }

private def DiffRing (S : Type u) [CommSemiring S] [IsCancelAdd S] : Type u :=
  Quotient (diffSetoid (S := S))

private def diffMk {S : Type u} [CommSemiring S] [IsCancelAdd S] (x : S × S) : DiffRing S :=
  Quotient.mk (diffSetoid (S := S)) x

private local instance instDiffRingZero {S : Type u} [CommSemiring S] [IsCancelAdd S] :
    Zero (DiffRing S) :=
  ⟨diffMk (0, 0)⟩

private local instance instDiffRingAdd {S : Type u} [CommSemiring S] [IsCancelAdd S] :
    Add (DiffRing S) :=
  ⟨Quotient.lift₂ (fun x y ↦ diffMk (x.1 + y.1, x.2 + y.2)) fun x₁ y₁ x₂ y₂ hx hy ↦
    Quotient.sound (by
      change (x₁.1 + y₁.1) + (x₂.2 + y₂.2) = (x₂.1 + y₂.1) + (x₁.2 + y₁.2)
      change x₁.1 + x₂.2 = x₂.1 + x₁.2 at hx
      change y₁.1 + y₂.2 = y₂.1 + y₁.2 at hy
      calc
        (x₁.1 + y₁.1) + (x₂.2 + y₂.2) = (x₁.1 + x₂.2) + (y₁.1 + y₂.2) := by ac_rfl
        _ = (x₂.1 + x₁.2) + (y₂.1 + y₁.2) := by rw [hx, hy]
        _ = (x₂.1 + y₂.1) + (x₁.2 + y₁.2) := by ac_rfl)⟩

private local instance instDiffRingNeg {S : Type u} [CommSemiring S] [IsCancelAdd S] :
    Neg (DiffRing S) :=
  ⟨Quotient.lift (fun x ↦ diffMk (x.2, x.1)) fun x y h ↦
    Quotient.sound (by
      change x.2 + y.1 = y.2 + x.1
      change x.1 + y.2 = y.1 + x.2 at h
      rw [add_comm x.2 y.1, ← h, add_comm])⟩

private def diffMul {S : Type u} [CommSemiring S] [IsCancelAdd S] :
    DiffRing S → DiffRing S → DiffRing S :=
  Quotient.lift₂
    (fun x y ↦ diffMk (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1))
    fun x₁ y₁ x₂ y₂ hx hy ↦ Quotient.sound <| (diffSetoid (S := S)).trans
      (show diffRel (x₁.1 * y₁.1 + x₁.2 * y₁.2, x₁.1 * y₁.2 + x₁.2 * y₁.1)
          (x₂.1 * y₁.1 + x₂.2 * y₁.2, x₂.1 * y₁.2 + x₂.2 * y₁.1) by
        dsimp only [diffRel] at hx ⊢
        calc
          x₁.1 * y₁.1 + x₁.2 * y₁.2 + (x₂.1 * y₁.2 + x₂.2 * y₁.1)
              = (x₁.1 + x₂.2) * y₁.1 + (x₂.1 + x₁.2) * y₁.2 := by ring
          _ = (x₂.1 + x₁.2) * y₁.1 + (x₁.1 + x₂.2) * y₁.2 := by rw [hx]
          _ = x₂.1 * y₁.1 + x₂.2 * y₁.2 + (x₁.1 * y₁.2 + x₁.2 * y₁.1) := by ring)
      (show diffRel (x₂.1 * y₁.1 + x₂.2 * y₁.2, x₂.1 * y₁.2 + x₂.2 * y₁.1)
          (x₂.1 * y₂.1 + x₂.2 * y₂.2, x₂.1 * y₂.2 + x₂.2 * y₂.1) by
        dsimp only [diffRel] at hy ⊢
        calc
          x₂.1 * y₁.1 + x₂.2 * y₁.2 + (x₂.1 * y₂.2 + x₂.2 * y₂.1)
              = x₂.1 * (y₁.1 + y₂.2) + x₂.2 * (y₂.1 + y₁.2) := by ring
          _ = x₂.1 * (y₂.1 + y₁.2) + x₂.2 * (y₁.1 + y₂.2) := by rw [hy]
          _ = x₂.1 * y₂.1 + x₂.2 * y₂.2 + (x₂.1 * y₁.2 + x₂.2 * y₁.1) := by ring)

private local instance instDiffRingCommRing {S : Type u} [CommSemiring S] [IsCancelAdd S] :
    CommRing (DiffRing S) where
  mul := diffMul
  one := diffMk (1, 0)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦
    Quotient.sound (by change _ + _ = _ + _; ring)
  zero_add a := Quotient.inductionOn a fun _ ↦
    Quotient.sound (by change _ + _ = _ + _; ring)
  add_zero a := Quotient.inductionOn a fun _ ↦
    Quotient.sound (by change _ + _ = _ + _; ring)
  add_comm a b := Quotient.inductionOn₂ a b fun _ _ ↦
    Quotient.sound (by change _ + _ = _ + _; ring)
  neg_add_cancel a := Quotient.inductionOn a fun _ ↦
    Quotient.sound (by change _ + _ = _ + _; ring)
  left_distrib a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦
    Quotient.sound (by change _ + _ = _ + _; ring)
  right_distrib a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦
    Quotient.sound (by change _ + _ = _ + _; ring)
  zero_mul a := Quotient.inductionOn a fun _ ↦
    Quotient.sound (by change _ + _ = _ + _; ring)
  mul_zero a := Quotient.inductionOn a fun _ ↦
    Quotient.sound (by change _ + _ = _ + _; ring)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦
    Quotient.sound (by change _ + _ = _ + _; ring)
  one_mul a := Quotient.inductionOn a fun _ ↦
    Quotient.sound (by change _ + _ = _ + _; ring)
  mul_one a := Quotient.inductionOn a fun _ ↦
    Quotient.sound (by change _ + _ = _ + _; ring)
  mul_comm a b := Quotient.inductionOn₂ a b fun _ _ ↦
    Quotient.sound (by change _ + _ = _ + _; ring)

private def diffEmbed {S : Type u} [CommSemiring S] [IsCancelAdd S] : S →+* DiffRing S where
  toFun s := diffMk (s, 0)
  map_one' := rfl
  map_mul' _ _ := Quotient.sound (by change _ + _ = _ + _; ring)
  map_zero' := rfl
  map_add' _ _ := Quotient.sound (by change _ + _ = _ + _; ring)

private lemma diffEmbed_injective {S : Type u} [CommSemiring S] [IsCancelAdd S] :
    Function.Injective (diffEmbed (S := S)) := fun _ _ h ↦ by
  have hrel : _ + (0 : S) = _ + 0 := Quotient.exact (s := diffSetoid (S := S)) h
  simpa only [add_zero] using hrel

private lemma intrinsic_of_injective {S : Type u} {R : Type v} [CommSemiring S] [CommRing R]
    [IsDomain R] (f : S →+* R) (hf : Function.Injective f) :
    IsCancelAdd S ∧ Nontrivial S ∧
      ∀ a b c d : S, a * c + b * d = a * d + b * c → a = b ∨ c = d := by
  refine ⟨?_, ?_, fun a b c d h ↦ ?_⟩
  · have : IsLeftCancelAdd S :=
      ⟨fun _ _ _ h ↦ hf (add_left_cancel (by simpa only [map_add] using congrArg f h))⟩
    have : IsRightCancelAdd S :=
      ⟨fun _ _ _ h ↦ hf (add_right_cancel (by simpa only [map_add] using congrArg f h))⟩
    exact {}
  · exact nontrivial_of_ne (0 : S) 1 fun h01 ↦ zero_ne_one (α := R)
      (by simpa only [map_zero, map_one] using congrArg f h01)
  · have hf' : f a * f c + f b * f d = f a * f d + f b * f c := by
      simpa only [map_add, map_mul] using congrArg f h
    have hR : (f a - f b) * (f c - f d) = 0 := by linear_combination hf'
    exact (mul_eq_zero.mp hR).elim
      (fun hab ↦ Or.inl (hf (sub_eq_zero.mp hab)))
      (fun hcd ↦ Or.inr (hf (sub_eq_zero.mp hcd)))

/-- A commutative semiring `S` is a *semidomain* if it is isomorphic as a semiring to a
subsemiring of an integral domain. -/
class IsSemidomain (S : Type u) [CommSemiring S] : Prop where
  /-- Every semidomain is isomorphic to a subsemiring of an integral domain. -/
  exists_subsemiring :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (T : Subsemiring R), Nonempty (S ≃+* T)

/-- A commutative semiring is a semidomain if and only if it admits an injective ring homomorphism
into an integral domain in the same universe. -/
theorem isSemidomain_iff_exists_injective_ringHom {S : Type u} [CommSemiring S] :
    IsSemidomain S ↔
      ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (f : S →+* R), Function.Injective f := by
  constructor
  · rintro ⟨R, hR, hD, T, ⟨e⟩⟩
    exact ⟨R, hR, hD, T.subtype.comp e.toRingHom, Subtype.val_injective.comp e.injective⟩
  · rintro ⟨R, hR, hD, f, hf⟩
    exact ⟨⟨R, hR, hD, f.rangeS, ⟨RingEquiv.ofBijective f.rangeSRestrict
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeSRestrict_surjective⟩⟩⟩⟩

/-- Intrinsic characterization of semidomains: a commutative semiring `S` is a semidomain if and
only if it is additively cancellative, nontrivial, and satisfies
`a * c + b * d = a * d + b * c → a = b ∨ c = d`. -/
theorem isSemidomain_iff_cancelAdd_nontrivial_mul_add {S : Type u} [CommSemiring S] :
    IsSemidomain S ↔
      IsCancelAdd S ∧ Nontrivial S ∧
        ∀ a b c d : S, a * c + b * d = a * d + b * c → a = b ∨ c = d := by
  rw [isSemidomain_iff_exists_injective_ringHom]
  constructor
  · rintro ⟨_, _, _, f, hf⟩; exact intrinsic_of_injective f hf
  · rintro ⟨hcancel, hnt, hmul⟩
    have hntD : Nontrivial (DiffRing S) :=
      nontrivial_of_ne (0 : DiffRing S) 1 fun h01 ↦ zero_ne_one (α := S) <| by
        have hrel : (0 : S) + 0 = 1 + 0 := Quotient.exact (s := diffSetoid (S := S)) h01
        simpa only [add_zero] using hrel
    have hnzdD : NoZeroDivisors (DiffRing S) := ⟨fun {x y} hxy ↦ by
      induction x using Quotient.inductionOn with
      | h p =>
        induction y using Quotient.inductionOn with
        | h q =>
          have hrel : (p.1 * q.1 + p.2 * q.2) + 0 = 0 + (p.1 * q.2 + p.2 * q.1) :=
            Quotient.exact (s := diffSetoid (S := S)) hxy
          rw [add_zero, zero_add] at hrel
          rcases hmul p.1 p.2 q.1 q.2 hrel with hp | hq
          · exact Or.inl (Quotient.sound
              (by change p.1 + 0 = 0 + p.2; rw [hp, add_zero, zero_add]))
          · exact Or.inr (Quotient.sound
              (by change q.1 + 0 = 0 + q.2; rw [hq, add_zero, zero_add]))⟩
    exact ⟨DiffRing S, inferInstance, NoZeroDivisors.to_isDomain (DiffRing S),
      diffEmbed (S := S), diffEmbed_injective (S := S)⟩

/-- Any commutative semiring admitting an injective ring homomorphism into an integral domain (in
an arbitrary universe) is a semidomain. -/
theorem IsSemidomain.of_injective {S : Type u} {R : Type v} [CommSemiring S] [CommRing R]
    [IsDomain R] (f : S →+* R) (hf : Function.Injective f) : IsSemidomain S :=
  isSemidomain_iff_cancelAdd_nontrivial_mul_add.mpr (intrinsic_of_injective f hf)

/-- Any commutative semiring admitting an injective ring homomorphism into a semidomain (in an
arbitrary universe) is itself a semidomain. -/
theorem IsSemidomain.of_injective_semidomain {S : Type u} {T : Type v} [CommSemiring S]
    [CommSemiring T] [IsSemidomain T] (f : S →+* T) (hf : Function.Injective f) :
    IsSemidomain S := by
  obtain ⟨_, _, _, g, hg⟩ := isSemidomain_iff_exists_injective_ringHom.mp ‹IsSemidomain T›
  exact IsSemidomain.of_injective (g.comp f) (hg.comp hf)

/-- Every semidomain is additively cancellative. -/
theorem IsSemidomain.isCancelAdd (S : Type u) [CommSemiring S] [IsSemidomain S] :
    IsCancelAdd S :=
  (isSemidomain_iff_cancelAdd_nontrivial_mul_add.mp ‹IsSemidomain S›).1

/-- Every semidomain is nontrivial. -/
theorem IsSemidomain.nontrivial (S : Type u) [CommSemiring S] [IsSemidomain S] :
    Nontrivial S :=
  (isSemidomain_iff_cancelAdd_nontrivial_mul_add.mp ‹IsSemidomain S›).2.1

/-- Every semidomain has no nonzero zero divisors. -/
theorem IsSemidomain.noZeroDivisors (S : Type u) [CommSemiring S] [IsSemidomain S] :
    NoZeroDivisors S :=
  ⟨fun hab ↦ (isSemidomain_iff_cancelAdd_nontrivial_mul_add.mp ‹IsSemidomain S›).2.2 _ 0 _ 0
    (by simpa only [mul_zero, zero_mul, add_zero] using hab)⟩

/-- Every semidomain has multiplicative cancellation by nonzero elements. -/
theorem IsSemidomain.isCancelMulZero (S : Type u) [CommSemiring S] [IsSemidomain S] :
    IsCancelMulZero S := by
  have hmul := (isSemidomain_iff_cancelAdd_nontrivial_mul_add.mp ‹IsSemidomain S›).2.2
  have : IsLeftCancelMulZero S :=
    ⟨fun ha _ _ h ↦ (hmul _ 0 _ _ (by simpa only [zero_mul, add_zero] using h)).resolve_left ha⟩
  have : IsRightCancelMulZero S :=
    ⟨fun hb _ _ h ↦
      (hmul _ _ _ 0 (by simpa only [mul_zero, add_zero, zero_add] using h)).resolve_right hb⟩
  exact {}

/-- Every semidomain is an integral domain in the semiring sense (`IsDomain`). -/
theorem IsSemidomain.isDomain (S : Type u) [CommSemiring S] [IsSemidomain S] :
    IsDomain S := by
  have := IsSemidomain.isCancelMulZero S
  have := IsSemidomain.nontrivial S
  exact {}

/-- Every subsemiring of an integral domain is a semidomain. -/
instance instIsSemidomainSubsemiring {R : Type u} [CommRing R] [IsDomain R] (T : Subsemiring R) :
    IsSemidomain T :=
  IsSemidomain.of_injective T.subtype Subtype.val_injective

/-- The natural numbers form a semidomain. -/
instance instIsSemidomainNat : IsSemidomain ℕ :=
  IsSemidomain.of_injective (Nat.castRingHom ℤ) Nat.cast_injective

/-- The nonnegative rationals form a semidomain. -/
instance instIsSemidomainNNRat : IsSemidomain ℚ≥0 :=
  IsSemidomain.of_injective (NNRat.castHom ℚ) NNRat.coe_injective

/-- Formal Laurent series over a semidomain form a semidomain. -/
instance instIsSemidomainLaurentSeries {S : Type u} [CommSemiring S] [IsSemidomain S] :
    IsSemidomain (LaurentSeries S) := by
  obtain ⟨R, _, _, f, hf⟩ := isSemidomain_iff_exists_injective_ringHom.mp ‹IsSemidomain S›
  exact IsSemidomain.of_injective (HahnSeries.mapRingHom f : LaurentSeries S →+* LaurentSeries R)
    (HahnSeries.mapRingHom_injective hf)

/-- Laurent polynomials over a semidomain form a semidomain. -/
instance instIsSemidomainLaurentPolynomial {S : Type u} [CommSemiring S] [IsSemidomain S] :
    IsSemidomain (LaurentPolynomial S) :=
  IsSemidomain.of_injective_semidomain
    (LaurentPolynomial.toLaurentSeries (R := S))
    (LaurentPolynomial.toLaurentSeries_injective (R := S))

end Semidomain

end CommSemiring

/-! ### Multivariable Laurent Polynomial Peeling Equivalence -/

namespace AddMonoidAlgebra

section FinIntSucc

private def finIntSuccAddEquiv (k : ℕ) : (Fin (k + 1) → ℤ) ≃+ ℤ × (Fin k → ℤ) where
  toFun v := (v 0, fun i ↦ v i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv v := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by ext <;> simp
  map_add' _ _ := rfl

/-- The canonical ring isomorphism peeling off the leading coordinate of a `(k + 1)`-variable
Laurent polynomial algebra `AddMonoidAlgebra S (Fin (k + 1) → ℤ)` as a univariate Laurent
polynomial algebra over `AddMonoidAlgebra S (Fin k → ℤ)`. -/
noncomputable def finIntSuccRingEquiv (S : Type u) [CommSemiring S] (k : ℕ) :
    AddMonoidAlgebra S (Fin (k + 1) → ℤ) ≃+*
      LaurentPolynomial (AddMonoidAlgebra S (Fin k → ℤ)) :=
  (AddMonoidAlgebra.mapDomainRingEquiv S (finIntSuccAddEquiv k)).trans
    AddMonoidAlgebra.curryRingEquiv

/-- Evaluation of `finIntSuccRingEquiv` on a monomial `single v s`. -/
@[simp]
theorem finIntSuccRingEquiv_single (S : Type u) [CommSemiring S] (k : ℕ)
    (v : Fin (k + 1) → ℤ) (s : S) :
    finIntSuccRingEquiv S k (single v s) =
      LaurentPolynomial.C (single (fun i : Fin k ↦ v i.succ) s) * LaurentPolynomial.T (v 0) := by
  change AddMonoidAlgebra.curryRingEquiv
      (AddMonoidAlgebra.mapDomainRingEquiv S (finIntSuccAddEquiv k) (single v s)) = _
  rw [AddMonoidAlgebra.mapDomainRingEquiv_single, AddMonoidAlgebra.curryRingEquiv_single]
  exact LaurentPolynomial.single_eq_C_mul_T _ _

/-- Evaluation of `(finIntSuccRingEquiv S k).symm` on `C (single w s) * T n`. -/
@[simp]
theorem finIntSuccRingEquiv_symm_C_mul_T (S : Type u) [CommSemiring S] (k : ℕ)
    (n : ℤ) (w : Fin k → ℤ) (s : S) :
    (finIntSuccRingEquiv S k).symm (LaurentPolynomial.C (single w s) * LaurentPolynomial.T n) =
      single (Fin.cons n w) s := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  change (AddMonoidAlgebra.mapDomainRingEquiv S (finIntSuccAddEquiv k)).symm
      (AddMonoidAlgebra.curryRingEquiv.symm (single n (single w s))) = _
  rw [AddMonoidAlgebra.curryRingEquiv_symm_single, AddMonoidAlgebra.symm_mapDomainRingEquiv,
    AddMonoidAlgebra.mapDomainRingEquiv_single]
  rfl

/-- Evaluation of `(finIntSuccRingEquiv S k).symm` on nested `single` monomials. -/
theorem finIntSuccRingEquiv_symm_single (S : Type u) [CommSemiring S] (k : ℕ)
    (n : ℤ) (w : Fin k → ℤ) (s : S) :
    (finIntSuccRingEquiv S k).symm (single n (single w s)) = single (Fin.cons n w) s := by
  rw [LaurentPolynomial.single_eq_C_mul_T, finIntSuccRingEquiv_symm_C_mul_T]

/-- Coefficient formula for `finIntSuccRingEquiv`. -/
theorem coeff_finIntSuccRingEquiv (S : Type u) [CommSemiring S] (k : ℕ)
    (f : AddMonoidAlgebra S (Fin (k + 1) → ℤ)) (n : ℤ) (w : Fin k → ℤ) :
    ((finIntSuccRingEquiv S k f).coeff n).coeff w = f.coeff (Fin.cons n w) := by
  refine Finsupp.induction_linear
    (motive := fun x ↦ ((finIntSuccRingEquiv S k (ofCoeff x)).coeff n).coeff w = x (Fin.cons n w))
    f.coeff ?_ ?_ ?_
  · change ((finIntSuccRingEquiv S k 0).coeff n).coeff w = 0
    simp
  · intro x y hx hy
    change ((finIntSuccRingEquiv S k (ofCoeff x + ofCoeff y)).coeff n).coeff w = _
    simp [map_add, hx, hy]
  · intro v s
    change ((finIntSuccRingEquiv S k (single v s)).coeff n).coeff w = Finsupp.single v s _
    rw [finIntSuccRingEquiv_single, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hv : v = Fin.cons n w
    · subst hv; simp [AddMonoidAlgebra.coeff_single]
    · by_cases h0 : v 0 = n
      · subst h0
        have hw : (fun i : Fin k ↦ v i.succ) ≠ w := fun h ↦ hv <| by
          ext i; refine Fin.cases (by simp) (fun j ↦ ?_) i
          simpa only [Fin.cons_succ] using congrFun h j
        simp [AddMonoidAlgebra.coeff_single, hw, Ne.symm hv]
      · simp [h0, Ne.symm hv]

/-- Coefficient formula for `(finIntSuccRingEquiv S k).symm`. -/
theorem coeff_finIntSuccRingEquiv_symm (S : Type u) [CommSemiring S] (k : ℕ)
    (g : LaurentPolynomial (AddMonoidAlgebra S (Fin k → ℤ))) (v : Fin (k + 1) → ℤ) :
    ((finIntSuccRingEquiv S k).symm g).coeff v =
      (g.coeff (v 0)).coeff (fun i : Fin k ↦ v i.succ) := by
  have hv : Fin.cons (v 0) (fun i : Fin k ↦ v i.succ) = v := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp
  have h := coeff_finIntSuccRingEquiv S k ((finIntSuccRingEquiv S k).symm g) (v 0)
    (fun i : Fin k ↦ v i.succ)
  rw [RingEquiv.apply_symm_apply, hv] at h
  exact h.symm

end FinIntSucc

end AddMonoidAlgebra

namespace CommSemiring

/-- Multivariable Laurent polynomial algebras `AddMonoidAlgebra S (Fin k → ℤ)` over a semidomain
form a semidomain. -/
instance instIsSemidomainAddMonoidAlgebraFinInt {S : Type u} [CommSemiring S] [IsSemidomain S]
    (k : ℕ) : IsSemidomain (AddMonoidAlgebra S (Fin k → ℤ)) := by
  induction k with
  | zero =>
    exact IsSemidomain.of_injective_semidomain
      (AddMonoidAlgebra.uniqueRingEquiv (R := S) (Fin 0 → ℤ)).toRingHom
      (AddMonoidAlgebra.uniqueRingEquiv (R := S) (Fin 0 → ℤ)).injective
  | succ k ih =>
    have : IsSemidomain (AddMonoidAlgebra S (Fin k → ℤ)) := ih
    exact IsSemidomain.of_injective_semidomain
      (AddMonoidAlgebra.finIntSuccRingEquiv S k).toRingHom
      (AddMonoidAlgebra.finIntSuccRingEquiv S k).injective

/-! ### Monoid GCD Sets -/

section GcdSet

/-- The set of greatest common divisors of a subset `B` of a commutative semiring `S` in the
multiplicative monoid `S \ {0}`. -/
def gcdSet {S : Type u} [CommSemiring S] (B : Set S) : Set S :=
  {d : S | d ≠ 0 ∧ (∀ b ∈ B, d ∣ b) ∧ ∀ c : S, c ≠ 0 → (∀ b ∈ B, c ∣ b) → c ∣ d}

/-- Definitional unfolding of `CommSemiring.gcdSet`. -/
lemma gcdSet_def {S : Type u} [CommSemiring S] (B : Set S) :
    gcdSet B =
      {d : S | d ≠ 0 ∧ (∀ b ∈ B, d ∣ b) ∧ ∀ c : S, c ≠ 0 → (∀ b ∈ B, c ∣ b) → c ∣ d} :=
  Set.ext fun _ ↦ Iff.rfl

/-- Membership criterion for `CommSemiring.gcdSet`. -/
lemma mem_gcdSet_iff {S : Type u} [CommSemiring S] {B : Set S} {d : S} :
    d ∈ gcdSet B ↔ d ≠ 0 ∧ (∀ b ∈ B, d ∣ b) ∧ ∀ c : S, c ≠ 0 → (∀ b ∈ B, c ∣ b) → c ∣ d :=
  Iff.rfl

/-- In a semidomain, `1` belongs to `gcdSet B` for a subset `B` containing a nonzero element if
and only if every common divisor of `B` is a unit. -/
theorem one_mem_gcdSet_iff {S : Type u} [CommSemiring S] [IsSemidomain S] {B : Set S}
    (hB : ∃ b ∈ B, b ≠ 0) :
    (1 : S) ∈ gcdSet B ↔ ∀ c : S, (∀ b ∈ B, c ∣ b) → IsUnit c := by
  have := IsSemidomain.nontrivial S
  rw [mem_gcdSet_iff]
  refine ⟨fun h c hc ↦ ?_, fun h ↦
    ⟨one_ne_zero, fun _ _ ↦ one_dvd _, fun c _ hc ↦ isUnit_iff_dvd_one.mp (h c hc)⟩⟩
  obtain ⟨b, hbB, hb0⟩ := hB
  exact isUnit_iff_dvd_one.mpr (h.2.2 c (fun h0 ↦ hb0 (zero_dvd_iff.mp (h0 ▸ hc b hbB))) hc)

/-- If `B` contains a multiplicative unit of a semidomain `S`, then `1 ∈ gcdSet B`. -/
theorem one_mem_gcdSet_of_exists_isUnit {S : Type u} [CommSemiring S] [IsSemidomain S]
    {B : Set S} {u : S} (huB : u ∈ B) (hu : IsUnit u) : (1 : S) ∈ gcdSet B := by
  have := IsSemidomain.nontrivial S
  exact (one_mem_gcdSet_iff ⟨u, huB, hu.ne_zero⟩).mpr fun _ hc ↦ isUnit_of_dvd_unit (hc u huB) hu

end GcdSet

/-! ### Additive Atoms vs Multiplicative Units -/

section AddAtoms

private lemma toReduced_injective_of_subsingleton_addUnits {M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] {x y : M}
    (h : AddCommMonoid.toReduced x = AddCommMonoid.toReduced y) : x = y := by
  obtain ⟨w, hw⟩ := AddCommMonoid.toReduced_eq_iff.mp h
  rwa [AddUnits.eq_zero w, AddUnits.val_zero, add_zero] at hw

/-- In a pointed additively atomic semidomain, every multiplicative unit is an additive atom. -/
theorem isUnit_subset_addAtomSet {S : Type u} [CommSemiring S] [IsSemidomain S]
    [Subsingleton (AddUnits S)] [PaperLib.IsAtomicAddMonoid S] {u : S} (hu : IsUnit u) :
    AddIrreducible u := by
  have := IsSemidomain.nontrivial S
  have := IsSemidomain.noZeroDivisors S
  by_contra hnu
  rw [PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits] at hnu
  push Not at hnu
  obtain ⟨a, b, huab, ha0, hb0⟩ := hnu hu.ne_zero
  let v : S := ((hu.unit⁻¹ : Sˣ) : S)
  have hvu : v * u = 1 := by
    change ((hu.unit⁻¹ : Sˣ) : S) * (hu.unit : S) = 1
    exact_mod_cast Units.inv_mul hu.unit
  have hv0 : v ≠ 0 := (hu.unit⁻¹ : Sˣ).ne_zero
  have h1 : (1 : S) = v * a + v * b := by rw [← mul_add, ← huab, hvu]
  have hno_atom : ∀ x : S, ¬ AddIrreducible x := fun x hx ↦ by
    have hsplit : x = x * (v * a) + x * (v * b) := by rw [← mul_add, ← h1, mul_one]
    rcases (PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits.mp hx).2 _ _
        hsplit with hxa | hxb
    · exact (mul_eq_zero.mp hxa).elim hx.ne_zero (mul_ne_zero hv0 ha0)
    · exact (mul_eq_zero.mp hxb).elim hx.ne_zero (mul_ne_zero hv0 hb0)
  have h1_nu : ¬ IsAddUnit (1 : S) := by rw [isAddUnit_iff_eq_zero]; exact one_ne_zero
  obtain ⟨z, hz⟩ := PaperLib.IsAtomicAddMonoid.exists_factorization (1 : S) h1_nu
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [PaperLib.AddCommMonoid.mem_addFactorizationsOf_iff, map_zero, eq_comm,
      AddCommMonoid.toReduced_eq_zero_iff] at hz
    exact h1_nu hz
  obtain ⟨a₀, _⟩ := Finsupp.support_nonempty_iff.mpr hz0
  obtain ⟨x, hx⟩ := AddCommMonoid.toReduced_surjective a₀.1
  exact hno_atom x (PaperLib.AddCommMonoid.addIrreducible_toReduced_iff.mp (hx ▸ a₀.2))

/-- In a pointed additively atomic semidomain, the set of additive atoms equals the set of
multiplicative units if and only if every additive atom is a multiplicative unit. -/
theorem addAtomSet_eq_units_iff_subset {S : Type u} [CommSemiring S] [IsSemidomain S]
    [Subsingleton (AddUnits S)] [PaperLib.IsAtomicAddMonoid S] :
    PaperLib.AddCommMonoid.addAtomSet S = {u : S | IsUnit u} ↔
      ∀ a : S, AddIrreducible a → IsUnit a :=
  ⟨fun h a ha ↦ (Set.ext_iff.mp h a).mp (PaperLib.AddCommMonoid.mem_addAtomSet_iff.mpr ha),
    fun h ↦ Set.ext fun a ↦
      ⟨fun ha ↦ h a (PaperLib.AddCommMonoid.mem_addAtomSet_iff.mp ha),
       fun ha ↦ PaperLib.AddCommMonoid.mem_addAtomSet_iff.mpr (isUnit_subset_addAtomSet ha)⟩⟩

/-- In a pointed additively atomic semidomain whose additive atoms coincide with its
multiplicative units, every nonzero element splits as `u + v` with `u` a unit, and `v ≠ 0`
whenever the element is not itself a unit. -/
theorem exists_unit_add_of_addAtomSet_eq_units {S : Type u} [CommSemiring S]
    [Subsingleton (AddUnits S)] [PaperLib.IsAtomicAddMonoid S]
    (hA : PaperLib.AddCommMonoid.addAtomSet S = {u : S | IsUnit u}) {s : S} (hs : s ≠ 0) :
    ∃ u v : S, IsUnit u ∧ s = u + v ∧ (¬ IsUnit s → v ≠ 0) := by
  have hs_nu : ¬ IsAddUnit s := by rwa [isAddUnit_iff_eq_zero]
  obtain ⟨z, hz⟩ := PaperLib.IsAtomicAddMonoid.exists_factorization s hs_nu
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [PaperLib.AddCommMonoid.mem_addFactorizationsOf_iff, map_zero, eq_comm,
      AddCommMonoid.toReduced_eq_zero_iff] at hz
    exact hs_nu hz
  obtain ⟨a, ha_supp⟩ := Finsupp.support_nonempty_iff.mpr hz0
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp ha_supp)
  obtain ⟨u, hu⟩ := AddCommMonoid.toReduced_surjective a.1
  have hu_unit : IsUnit u := (Set.ext_iff.mp hA u).mp <|
    PaperLib.AddCommMonoid.mem_addAtomSet_iff.mpr
      (PaperLib.AddCommMonoid.addIrreducible_toReduced_iff.mp (hu ▸ a.2))
  let z' : PaperLib.AddCommMonoid.AddFactorization S := Finsupp.single a k + z.erase a
  have hz_eq : z = Finsupp.single a 1 + z' := by
    ext b
    by_cases hba : b = a
    · subst hba; simp [z', hk, add_comm]
    · simp [z', Finsupp.single_eq_of_ne hba, Finsupp.erase_ne hba]
  obtain ⟨v, hv⟩ := AddCommMonoid.toReduced_surjective
    (PaperLib.AddCommMonoid.addFactorizationMap S z')
  have hsuv : s = u + v := toReduced_injective_of_subsingleton_addUnits <| by
    rw [PaperLib.AddCommMonoid.mem_addFactorizationsOf_iff] at hz
    rw [← hz, hz_eq, map_add, PaperLib.AddCommMonoid.addFactorizationMap_single, one_nsmul,
      ← hu, ← hv, map_add]
  exact ⟨u, v, hu_unit, hsuv, fun hns hv0 ↦ hns (by rwa [hsuv, hv0, add_zero])⟩

/-- The additive atoms of `ℕ` are precisely its multiplicative units (namely `{1}`). -/
theorem addAtomSet_nat_eq_units :
    PaperLib.AddCommMonoid.addAtomSet ℕ = {u : ℕ | IsUnit u} := by
  ext n
  simp only [PaperLib.AddCommMonoid.mem_addAtomSet_iff, Set.mem_ofPred_eq, Nat.isUnit_iff,
    PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits]
  refine ⟨fun ⟨hn0, hsplit⟩ ↦ ?_, fun hn ↦ hn ▸ ⟨one_ne_zero, fun _ _ _ ↦ by omega⟩⟩
  rcases hsplit 1 (n - 1) (by omega) with h1 | h2 <;> omega

end AddAtoms

end CommSemiring

/-! ### Pointed Support, Units, Divisor-Closedness, and Atomicity for Laurent Extensions -/

section PointedHelpers

private lemma add_eq_zero_iff_of_subsingleton_addUnits {M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] {a b : M} : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun hab ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, add_zero]⟩
  have ha0 : a = 0 := isAddUnit_iff_eq_zero.mp ⟨⟨a, b, hab, add_comm a b ▸ hab⟩, rfl⟩
  exact ⟨ha0, by rwa [ha0, zero_add] at hab⟩

private lemma sum_eq_zero_iff_of_subsingleton_addUnits {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] {s : Finset ι} {f : ι → M} :
    ∑ i ∈ s, f i = 0 ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_eq_zero_iff_of_subsingleton_addUnits, ih]; simp

end PointedHelpers

namespace LaurentSeries

/-- If a semiring `S` is additively pointed, then so is `LaurentSeries S`. -/
theorem subsingleton_addUnits {S : Type u} [Semiring S] [Subsingleton (AddUnits S)] :
    Subsingleton (AddUnits (LaurentSeries S)) := by
  have h0 : ∀ u : AddUnits (LaurentSeries S), u = 0 := fun u ↦ by
    apply AddUnits.ext; ext n
    have hsum := congrArg (fun f : LaurentSeries S ↦ f.coeff n) u.val_neg
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero] at hsum
    exact (add_eq_zero_iff_of_subsingleton_addUnits.mp hsum).1
  exact Subsingleton.intro fun u v ↦ (h0 u).trans (h0 v).symm

/-- Over an additively pointed semiring, the support of a sum of Laurent series is the union of
their supports. -/
theorem support_add_eq_union {S : Type u} [Semiring S] [Subsingleton (AddUnits S)]
    (f g : LaurentSeries S) :
    (f + g).support = f.support ∪ g.support := by
  ext n
  simp only [HahnSeries.mem_support, HahnSeries.coeff_add, Set.mem_union, ne_eq,
    add_eq_zero_iff_of_subsingleton_addUnits, not_and_or]

/-- Over an additively pointed semidomain, the support of a product of Laurent series is the
Minkowski sum of their supports. -/
theorem support_mul_eq_add {S : Type u} [CommSemiring S] [CommSemiring.IsSemidomain S]
    [Subsingleton (AddUnits S)] (f g : LaurentSeries S) :
    (f * g).support = f.support + g.support := by
  have := CommSemiring.IsSemidomain.noZeroDivisors S
  refine Set.Subset.antisymm HahnSeries.support_mul_subset fun k hk ↦ ?_
  obtain ⟨i, hi, j, hj, rfl⟩ := Set.mem_add.mp hk
  rw [HahnSeries.mem_support, HahnSeries.coeff_mul]
  intro hsum
  have hmem := (Finset.mem_antidiagonal (hs := f.isPWO_support) (ht := g.isPWO_support)
    (a := i + j) (x := (i, j))).mpr ⟨hi, hj, rfl⟩
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_subsingleton_addUnits.mp hsum) (i, j) hmem)).elim hi hj

/-- Over an additively pointed semidomain, the multiplicative units of `LaurentSeries S` are
precisely the monomials `HahnSeries.single k (u : S)` with `u : Sˣ` and `k : ℤ`. -/
theorem isUnit_iff_exists_single {S : Type u} [CommSemiring S] [CommSemiring.IsSemidomain S]
    [Subsingleton (AddUnits S)] {f : LaurentSeries S} :
    IsUnit f ↔ ∃ (u : Sˣ) (k : ℤ), f = HahnSeries.single k (u : S) := by
  have := CommSemiring.IsSemidomain.nontrivial S
  constructor
  · rintro ⟨⟨f, g, hfg, _⟩, rfl⟩
    have hsupp : f.support + g.support = {0} := by
      rw [← support_mul_eq_add, hfg, HahnSeries.support_one]
    obtain ⟨k, hk, l, hl, hkl⟩ := Set.mem_add.mp (hsupp.symm ▸ Set.mem_singleton (0 : ℤ))
    have hf_eq : f = HahnSeries.single k (f.coeff k) := by
      ext n; by_cases hnk : n = k
      · subst hnk; simp
      · have hn0 : f.coeff n = 0 := by_contra fun hne ↦ by
          have : n + l = 0 := Set.mem_singleton_iff.mp (hsupp ▸ Set.add_mem_add hne hl)
          omega
        simp [hn0, hnk]
    have hg_eq : g = HahnSeries.single l (g.coeff l) := by
      ext m; by_cases hml : m = l
      · subst hml; simp
      · have hm0 : g.coeff m = 0 := by_contra fun hne ↦ by
          have : k + m = 0 := Set.mem_singleton_iff.mp (hsupp ▸ Set.add_mem_add hk hne)
          omega
        simp [hm0, hml]
    have hmul_coeff : f.coeff k * g.coeff l = 1 := by
      have h1 : HahnSeries.single (k + l) (f.coeff k * g.coeff l) = (1 : LaurentSeries S) := by
        rw [← HahnSeries.single_mul_single, ← hf_eq, ← hg_eq, hfg]
      have hc := congrArg (fun p : LaurentSeries S ↦ p.coeff 0) h1
      simpa only [hkl, HahnSeries.coeff_single_same, HahnSeries.coeff_one, ↓reduceIte] using hc
    have hu : IsUnit (f.coeff k) := isUnit_iff_exists_inv.mpr ⟨g.coeff l, hmul_coeff⟩
    exact ⟨hu.unit, k, by simpa only [IsUnit.unit_spec] using hf_eq⟩
  · rintro ⟨u, k, rfl⟩
    refine ⟨⟨HahnSeries.single k (u : S), HahnSeries.single (-k) ((u⁻¹ : Sˣ) : S), ?_, ?_⟩, rfl⟩
    · rw [HahnSeries.single_mul_single, add_neg_cancel, Units.mul_inv]; rfl
    · rw [HahnSeries.single_mul_single, neg_add_cancel, Units.inv_mul]; rfl

end LaurentSeries

namespace LaurentPolynomial

private lemma coeff_C_mul_T_same {S : Type u} [Semiring S] (a : S) (k : ℤ) :
    (C a * T k).coeff k = a := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

/-- If a semiring `S` is additively pointed, then so is `LaurentPolynomial S`. -/
theorem subsingleton_addUnits {S : Type u} [Semiring S] [Subsingleton (AddUnits S)] :
    Subsingleton (AddUnits (LaurentPolynomial S)) := by
  have h0 : ∀ u : AddUnits (LaurentPolynomial S), u = 0 := fun u ↦ by
    apply AddUnits.ext; ext n
    have hsum := congrArg (fun f : LaurentPolynomial S ↦ f.coeff n) u.val_neg
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply, Pi.zero_apply] at hsum
    exact (add_eq_zero_iff_of_subsingleton_addUnits.mp hsum).1
  exact Subsingleton.intro fun u v ↦ (h0 u).trans (h0 v).symm

/-- Over an additively pointed semiring, the support of a sum of Laurent polynomials is the union
of their supports. -/
theorem support_add_eq_union {S : Type u} [Semiring S] [Subsingleton (AddUnits S)]
    (f g : LaurentPolynomial S) :
    (f + g).coeff.support = f.coeff.support ∪ g.coeff.support := by
  ext n
  simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
    Pi.add_apply, Finset.mem_union, ne_eq, add_eq_zero_iff_of_subsingleton_addUnits, not_and_or]

/-- Over an additively pointed semidomain, the support of a product of Laurent polynomials is the
Minkowski sum of their supports. -/
theorem support_mul_eq_add {S : Type u} [CommSemiring S] [CommSemiring.IsSemidomain S]
    [Subsingleton (AddUnits S)] (f g : LaurentPolynomial S) :
    (f * g).coeff.support = f.coeff.support + g.coeff.support := by
  apply Finset.coe_injective
  rw [Finset.coe_add, ← support_toLaurentSeries, ← support_toLaurentSeries,
    ← support_toLaurentSeries, map_mul]
  exact LaurentSeries.support_mul_eq_add (toLaurentSeries f) (toLaurentSeries g)

private lemma coeff_mul_extremal {S : Type u} [CommSemiring S] (f g : LaurentPolynomial S)
    {k₁ k₂ : ℤ} (hk₁ : k₁ ∈ f.coeff.support) (hk₂ : k₂ ∈ g.coeff.support)
    (huniq : ∀ a ∈ f.coeff.support, ∀ b ∈ g.coeff.support, a + b = k₁ + k₂ → a = k₁ ∧ b = k₂) :
    (f * g).coeff (k₁ + k₂) = f.coeff k₁ * g.coeff k₂ := by
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single k₁]
  · rw [Finsupp.sum, Finset.sum_eq_single k₂]
    · simp
    · intro b hb hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (huniq k₁ hk₁ b hb h).2 hne
    · intro hnot; exact absurd hk₂ hnot
  · intro a ha hne
    rw [Finsupp.sum, Finset.sum_eq_zero]
    exact fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd (huniq a ha b hb h).1 hne
  · intro hnot; exact absurd hk₁ hnot

/-- Over any semidomain `S`, the multiplicative units of `LaurentPolynomial S` are precisely the
monomials `C (u : S) * T k` with `u : Sˣ` and `k : ℤ`. -/
theorem isUnit_iff_exists_unit_mul_T {S : Type u} [CommSemiring S] [CommSemiring.IsSemidomain S]
    {f : LaurentPolynomial S} :
    IsUnit f ↔ ∃ (u : Sˣ) (k : ℤ), f = C (u : S) * T k := by
  have := CommSemiring.IsSemidomain.nontrivial S
  have := CommSemiring.IsSemidomain.noZeroDivisors S
  constructor
  · rintro ⟨⟨f, g, hfg, _⟩, rfl⟩
    have hf0 : f ≠ 0 := fun h ↦ zero_ne_one (by rw [h, zero_mul] at hfg; exact hfg)
    have hg0 : g ≠ 0 := fun h ↦ zero_ne_one (by rw [h, mul_zero] at hfg; exact hfg)
    have hsf := Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_injective.ne hf0)
    have hsg := Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_injective.ne hg0)
    set M₁ := f.coeff.support.max' hsf; set M₂ := g.coeff.support.max' hsg
    set m₁ := f.coeff.support.min' hsf; set m₂ := g.coeff.support.min' hsg
    have hM_coeff : (f * g).coeff (M₁ + M₂) = f.coeff M₁ * g.coeff M₂ :=
      coeff_mul_extremal f g (Finset.max'_mem _ hsf) (Finset.max'_mem _ hsg) fun a ha b hb h ↦ by
        have := Finset.le_max' _ _ ha; have := Finset.le_max' _ _ hb; omega
    have hm_coeff : (f * g).coeff (m₁ + m₂) = f.coeff m₁ * g.coeff m₂ :=
      coeff_mul_extremal f g (Finset.min'_mem _ hsf) (Finset.min'_mem _ hsg) fun a ha b hb h ↦ by
        have := Finset.min'_le _ _ ha; have := Finset.min'_le _ _ hb; omega
    have hM_zero : M₁ + M₂ = 0 := by
      have hne : (f * g).coeff (M₁ + M₂) ≠ 0 :=
        hM_coeff ▸ mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsf))
          (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsg))
      have hmem : M₁ + M₂ ∈ (1 : LaurentPolynomial S).coeff.support :=
        hfg ▸ Finsupp.mem_support_iff.mpr hne
      simpa only [AddMonoidAlgebra.support_coeff_one, Finset.mem_zero] using hmem
    have hm_zero : m₁ + m₂ = 0 := by
      have hne : (f * g).coeff (m₁ + m₂) ≠ 0 :=
        hm_coeff ▸ mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsf))
          (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsg))
      have hmem : m₁ + m₂ ∈ (1 : LaurentPolynomial S).coeff.support :=
        hfg ▸ Finsupp.mem_support_iff.mpr hne
      simpa only [AddMonoidAlgebra.support_coeff_one, Finset.mem_zero] using hmem
    have hle1 : m₁ ≤ M₁ := Finset.min'_le _ _ (Finset.max'_mem _ hsf)
    have hle2 : m₂ ≤ M₂ := Finset.min'_le _ _ (Finset.max'_mem _ hsg)
    have hf_eq : f = C (f.coeff M₁) * T M₁ := by
      rw [← single_eq_C_mul_T]; ext n
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hn : M₁ = n
      · subst hn; simp
      · have hn0 : f.coeff n = 0 := by_contra fun hne ↦ by
          have hmem := Finsupp.mem_support_iff.mpr hne
          have := Finset.min'_le _ _ hmem; have := Finset.le_max' _ _ hmem
          exact hn (by omega)
        simp [hn, hn0]
    have hmul_one : f.coeff M₁ * g.coeff M₂ = 1 := by
      rw [hfg, hM_zero, AddMonoidAlgebra.coeff_one_zero] at hM_coeff; exact hM_coeff.symm
    have hu : IsUnit (f.coeff M₁) := isUnit_iff_exists_inv.mpr ⟨g.coeff M₂, hmul_one⟩
    exact ⟨hu.unit, M₁, by simpa only [IsUnit.unit_spec] using hf_eq⟩
  · rintro ⟨u, k, rfl⟩
    refine ⟨⟨C (u : S) * T k, C ((u⁻¹ : Sˣ) : S) * T (-k), ?_, ?_⟩, rfl⟩
    · rw [mul_mul_mul_comm, ← map_mul, Units.mul_inv, map_one, ← T_add, add_neg_cancel, T_zero,
        mul_one]
    · rw [mul_mul_mul_comm, ← map_mul, Units.inv_mul, map_one, ← T_add, neg_add_cancel, T_zero,
        mul_one]

/-- Over an additively pointed semidomain, the image of `LaurentPolynomial S` inside
`LaurentSeries S` is divisor-closed on nonzero elements. -/
theorem toLaurentSeries_divisorClosed {S : Type u} [CommSemiring S] [CommSemiring.IsSemidomain S]
    [Subsingleton (AddUnits S)] {f : LaurentPolynomial S} (hf : f ≠ 0) {g h : LaurentSeries S}
    (hgh : toLaurentSeries f = g * h) :
    g ∈ Set.range (toLaurentSeries (R := S)) ∧ h ∈ Set.range (toLaurentSeries (R := S)) := by
  have htf : toLaurentSeries f ≠ 0 :=
    fun h0 ↦ hf (toLaurentSeries_injective (h0.trans (map_zero _).symm))
  have hg0 : g ≠ 0 := fun h0 ↦ htf (by rw [h0, zero_mul] at hgh; exact hgh)
  have hh0 : h ≠ 0 := fun h0 ↦ htf (by rw [h0, mul_zero] at hgh; exact hgh)
  obtain ⟨i, hi⟩ := HahnSeries.support_nonempty_iff.mpr hg0
  obtain ⟨j, hj⟩ := HahnSeries.support_nonempty_iff.mpr hh0
  have hfin : (g.support + h.support).Finite := by
    rw [← LaurentSeries.support_mul_eq_add, ← hgh, support_toLaurentSeries]
    exact f.coeff.support.finite_toSet
  rw [mem_range_toLaurentSeries_iff, mem_range_toLaurentSeries_iff]
  refine ⟨(hfin.subset ?_).of_finite_image (add_left_injective j).injOn,
    (hfin.subset ?_).of_finite_image (add_right_injective i).injOn⟩
  · rintro _ ⟨x, hx, rfl⟩; exact Set.add_mem_add hx hj
  · rintro _ ⟨y, hy, rfl⟩; exact Set.add_mem_add hi hy

/-- Over an additively pointed semidomain, every irreducible Laurent polynomial remains
irreducible in the Laurent series semiring. -/
theorem irreducible_toLaurentSeries {S : Type u} [CommSemiring S] [CommSemiring.IsSemidomain S]
    [Subsingleton (AddUnits S)] {f : LaurentPolynomial S} (hf : Irreducible f) :
    Irreducible (toLaurentSeries f) := by
  refine ⟨fun hunit ↦ ?_, fun g h hgh ↦ ?_⟩
  · obtain ⟨u, k, huk⟩ := LaurentSeries.isUnit_iff_exists_single.mp hunit
    have hEq : toLaurentSeries f = toLaurentSeries (C (u : S) * T k) := by
      rw [← single_eq_C_mul_T, toLaurentSeries_single, huk]
    exact hf.not_isUnit (isUnit_iff_exists_unit_mul_T.mpr ⟨u, k, toLaurentSeries_injective hEq⟩)
  · have hf0 : f ≠ 0 := fun h0 ↦
      hf.not_isUnit ((hf.isUnit_or_isUnit (by rw [h0, zero_mul])).elim id id)
    obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := toLaurentSeries_divisorClosed hf0 hgh
    have hpq : f = p * q := toLaurentSeries_injective (by rw [hgh, map_mul])
    exact (hf.isUnit_or_isUnit hpq).elim
      (fun hp ↦ Or.inl (hp.map toLaurentSeries))
      (fun hq ↦ Or.inr (hq.map toLaurentSeries))

/-- Over an additively pointed commutative semiring `S`, the additive atoms of
`LaurentPolynomial S` are precisely the monomials `C a * T k` with `a` an additive atom of `S`. -/
theorem addIrreducible_iff_of_subsingleton_addUnits {S : Type u} [CommSemiring S]
    [Subsingleton (AddUnits S)] {f : LaurentPolynomial S} :
    AddIrreducible f ↔ ∃ (a : S) (k : ℤ), AddIrreducible a ∧ f = C a * T k := by
  have : Subsingleton (AddUnits (LaurentPolynomial S)) := subsingleton_addUnits
  rw [PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits]
  constructor
  · rintro ⟨hf0, hsplit⟩
    obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr (AddMonoidAlgebra.coeff_injective.ne hf0)
    have hfk : f.coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk
    let g : LaurentPolynomial S := AddMonoidAlgebra.ofCoeff (f.coeff.erase k)
    have hfg : f = C (f.coeff k) * T k + g := by
      rw [← single_eq_C_mul_T]
      exact AddMonoidAlgebra.coeff_injective (Finsupp.single_add_erase k f.coeff).symm
    rcases hsplit (C (f.coeff k) * T k) g hfg with hc0 | hg0
    · have h0 : f.coeff k = 0 := by
        simpa only [coeff_C_mul_T_same, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
          Pi.zero_apply] using congrArg (fun p : LaurentPolynomial S ↦ p.coeff k) hc0
      exact absurd h0 hfk
    · rw [hg0, add_zero] at hfg
      refine ⟨f.coeff k, k,
        PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits.mpr
          ⟨hfk, fun a b hab ↦ ?_⟩, hfg⟩
      rcases hsplit (C a * T k) (C b * T k) (by rw [hfg, hab, map_add, add_mul]) with ha0 | hb0
      · left
        simpa only [coeff_C_mul_T_same, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
          Pi.zero_apply] using congrArg (fun p : LaurentPolynomial S ↦ p.coeff k) ha0
      · right
        simpa only [coeff_C_mul_T_same, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
          Pi.zero_apply] using congrArg (fun p : LaurentPolynomial S ↦ p.coeff k) hb0
  · rintro ⟨a, k, ha, rfl⟩
    have ha' := PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits.mp ha
    refine ⟨fun h0 ↦ ha'.1 (by
      simpa only [coeff_C_mul_T_same, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply] using congrArg (fun p : LaurentPolynomial S ↦ p.coeff k) h0),
      fun g h hgh ↦ ?_⟩
    have hsupp : g.coeff.support ∪ h.coeff.support = {k} := by
      rw [← support_add_eq_union, ← hgh, support_coeff_C_mul_T_of_ne_zero ha'.1 k]
    have hgk : a = g.coeff k + h.coeff k := by
      simpa only [coeff_C_mul_T_same, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
        using congrArg (fun p : LaurentPolynomial S ↦ p.coeff k) hgh
    rcases ha'.2 (g.coeff k) (h.coeff k) hgk with hg0 | hh0
    · left; ext n; by_cases hn : n = k
      · subst hn; exact hg0
      · exact by_contra fun hne ↦ hn <| Finset.mem_singleton.mp <|
          hsupp ▸ Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hne)
    · right; ext n; by_cases hn : n = k
      · subst hn; exact hh0
      · exact by_contra fun hne ↦ hn <| Finset.mem_singleton.mp <|
          hsupp ▸ Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hne)

private lemma addFactorizationsOf_C_mul_T_nonempty {S : Type u} [CommSemiring S]
    [Subsingleton (AddUnits S)] (k : ℤ) (z : PaperLib.AddCommMonoid.AddFactorization S) :
    ∀ x : S, PaperLib.AddCommMonoid.addFactorizationMap S z = AddCommMonoid.toReduced x →
      (PaperLib.AddCommMonoid.addFactorizationsOf (C x * T k)).Nonempty := by
  refine z.induction ?_ ?_
  · intro x hx
    rw [map_zero, eq_comm, AddCommMonoid.toReduced_eq_zero_iff, isAddUnit_iff_eq_zero] at hx
    rw [hx, map_zero, zero_mul, PaperLib.addFactorizationsOf_zero]
    exact Set.singleton_nonempty 0
  · intro a n w _ _ ih x hx
    obtain ⟨r, hr⟩ := AddCommMonoid.toReduced_surjective a.1
    obtain ⟨y, hy⟩ :=
      AddCommMonoid.toReduced_surjective (PaperLib.AddCommMonoid.addFactorizationMap S w)
    have hmon_irr : AddIrreducible (C r * T k) :=
      addIrreducible_iff_of_subsingleton_addUnits.mpr
        ⟨r, k, PaperLib.AddCommMonoid.addIrreducible_toReduced_iff.mp (hr ▸ a.2), rfl⟩
    have hx_eq : x = n • r + y := by
      have hred : AddCommMonoid.toReduced x = AddCommMonoid.toReduced (n • r + y) := by
        rw [← hx, map_add, PaperLib.AddCommMonoid.addFactorizationMap_single,
          ← hr, ← hy, map_add, map_nsmul]
      obtain ⟨u, hu⟩ := AddCommMonoid.toReduced_eq_iff.mp hred
      rwa [AddUnits.eq_zero u, AddUnits.val_zero, add_zero] at hu
    obtain ⟨zw, hzw⟩ := ih y hy.symm
    let za : PaperLib.AddCommMonoid.AddFactorization (LaurentPolynomial S) :=
      Finsupp.single ⟨AddCommMonoid.toReduced (C r * T k),
        PaperLib.AddCommMonoid.addIrreducible_toReduced_iff.mpr hmon_irr⟩ n
    have hza : za ∈ PaperLib.AddCommMonoid.addFactorizationsOf (n • (C r * T k)) := by
      rw [PaperLib.AddCommMonoid.mem_addFactorizationsOf_iff,
        PaperLib.AddCommMonoid.addFactorizationMap_single, map_nsmul]
    rw [hx_eq, map_add, add_mul, map_nsmul, smul_mul_assoc]
    exact ⟨za + zw, PaperLib.add_mem_addFactorizationsOf_add hza hzw⟩

/-- If a pointed commutative semiring `S` is additively atomic, then so is `LaurentPolynomial S`. -/
theorem isAtomicAddMonoid_of_isAtomicAddMonoid {S : Type u} [CommSemiring S]
    [Subsingleton (AddUnits S)] [PaperLib.IsAtomicAddMonoid S] :
    PaperLib.IsAtomicAddMonoid (LaurentPolynomial S) := by
  have hall : ∀ f : LaurentPolynomial S,
      (PaperLib.AddCommMonoid.addFactorizationsOf f).Nonempty := by
    intro f
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨zp, hzp⟩ := hp; obtain ⟨zq, hzq⟩ := hq
      exact ⟨zp + zq, PaperLib.add_mem_addFactorizationsOf_add hzp hzq⟩
    | C_mul_T k a =>
      obtain ⟨z, hz⟩ := PaperLib.IsAtomicAddMonoid.addFactorizationsOf_nonempty a
      exact addFactorizationsOf_C_mul_T_nonempty k z a
        (PaperLib.AddCommMonoid.mem_addFactorizationsOf_iff.mp hz)
  exact ⟨fun f _ ↦ hall f⟩

/-- If a pointed semidomain `S` has additive atoms coinciding with its multiplicative units, then
the same holds for `LaurentPolynomial S`. -/
theorem addAtomSet_eq_units {S : Type u} [CommSemiring S] [CommSemiring.IsSemidomain S]
    [Subsingleton (AddUnits S)] (hA : PaperLib.AddCommMonoid.addAtomSet S = {u : S | IsUnit u}) :
    PaperLib.AddCommMonoid.addAtomSet (LaurentPolynomial S) =
      {u : LaurentPolynomial S | IsUnit u} := by
  ext f
  rw [PaperLib.AddCommMonoid.mem_addAtomSet_iff, Set.mem_ofPred_eq,
    addIrreducible_iff_of_subsingleton_addUnits, isUnit_iff_exists_unit_mul_T]
  refine ⟨fun ⟨a, k, ha, hf⟩ ↦ ?_, fun ⟨u, k, hf⟩ ↦ ?_⟩
  · have hua : IsUnit a :=
      (Set.ext_iff.mp hA a).mp (PaperLib.AddCommMonoid.mem_addAtomSet_iff.mpr ha)
    exact ⟨hua.unit, k, by simpa only [IsUnit.unit_spec] using hf⟩
  · have hua : AddIrreducible (u : S) :=
      PaperLib.AddCommMonoid.mem_addAtomSet_iff.mp ((Set.ext_iff.mp hA (u : S)).mpr u.isUnit)
    exact ⟨(u : S), k, hua, hf⟩

end LaurentPolynomial
