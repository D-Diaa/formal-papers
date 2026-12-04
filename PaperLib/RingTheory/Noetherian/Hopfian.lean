module

public import PaperLib.GroupTheory.Quotient.Hopfian
public import Mathlib.RingTheory.FiniteType

/-!
# Hopfian Rings and Vasconcelos's Surjective Endomorphism Theorem

A semiring `R` is *Hopfian* (`PaperLib.Ring.IsHopfian R`) if every surjective ring endomorphism
`R →+* R` is injective (hence a ring automorphism), and an `R`-algebra `A` over a commutative
semiring `R` is a *Hopfian `R`-algebra* (`PaperLib.Algebra.IsHopfian R A`) if every surjective
`R`-algebra endomorphism `A →ₐ[R] A` is injective (hence an `R`-algebra automorphism). These ring-
and algebra-endomorphism notions complement the group- and additive-group-endomorphism classes
`Group.IsHopfian` and `AddGroup.IsHopfian` in `PaperLib.GroupTheory.Quotient.Hopfian`.

This module develops the general theory of Hopfian rings and algebras, permanence properties across
equivalences and scalar towers, the implication from additive-group Hopficity to ring Hopficity,
iterated endomorphism kernels, and Vasconcelos's surjective endomorphism theorem:

* **Definitions and bundled automorphism constructors**: `PaperLib.Ring.IsHopfian`,
  `PaperLib.Algebra.IsHopfian`, `PaperLib.RingEquiv.ofSurjectiveEndomorphism`, and
  `PaperLib.AlgEquiv.ofSurjectiveEndomorphism`.
* **Equivalence invariance, additive-group bridge, module-finite algebras, and left Noetherian
  rings**: invariance across `RingEquiv` and `AlgEquiv`, implication from additive-group Hopficity
  to ring Hopficity (`PaperLib.Ring.IsHopfian.of_addGroupIsHopfian`), comparison between
  `PaperLib.Ring.IsHopfian R` and `PaperLib.Algebra.IsHopfian ℕ R` /
  `PaperLib.Algebra.IsHopfian ℤ R`, automatic Hopfianness of finite semirings
  (`PaperLib.Ring.IsHopfian.of_finite`), module-finite (possibly noncommutative) algebras over
  commutative rings via Orzech's theorem (`PaperLib.Algebra.IsHopfian.of_module_finite`), iterated
  endomorphism kernel monotonicity and stabilization injectivity
  (`PaperLib.RingHom.ker_pow_le_succ`, `PaperLib.RingHom.ker_pow_mono`,
  `PaperLib.RingHom.injective_of_surjective_of_ker_pow_eq`), and left Noetherian (not necessarily
  commutative) rings (`PaperLib.Ring.IsHopfian.of_isNoetherianRing`).
* **Vasconcelos's theorem and mutual-epimorphism rigidity**: every commutative finite-type
  `R`-algebra `A` over an arbitrary commutative ring `R` (without any Noetherian hypothesis on `R`)
  is a Hopfian `R`-algebra (`PaperLib.Algebra.FiniteType.isHopfian`), proved via reduction to a
  finitely generated (hence Noetherian) subring `R₀ ≤ R` and finite-type subalgebra `A₀` over `R₀`.
  As a consequence, mutually surjective `R`-algebra homomorphisms `f : A →ₐ[R] B` and
  `g : B →ₐ[R] A` with `Algebra.FiniteType R A` are automatically `R`-algebra isomorphisms
  (`PaperLib.AlgHom.bijective_of_surjective_of_surjective`,
  `PaperLib.AlgEquiv.ofMutualSurjective`).
* **Polynomial shift counterexamples and separation witnesses**: the univariate coefficient
  left-shift additive endomorphism `PaperLib.Polynomial.divXAddMonoidHom R` (`p ↦ p.divX`) on
  `Polynomial R` is surjective and non-injective over any nontrivial semiring `R`, showing
  `¬ AddGroup.IsHopfian (Polynomial R)` for any nontrivial ring `R` and witnessing strict
  separation between `PaperLib.Ring.IsHopfian` and `AddGroup.IsHopfian` on `Polynomial ℤ`
  (`PaperLib.Polynomial.ring_isHopfian_and_not_addGroup_isHopfian_int`). The multivariate
  left-shift `R`-algebra endomorphism `PaperLib.MvPolynomial.shiftLeftAlgHom R` (`X 0 ↦ 0`,
  `X (n + 1) ↦ X n`) on `MvPolynomial ℕ R` is surjective and non-injective over any nontrivial
  commutative semiring `R`, refuting `PaperLib.Algebra.IsHopfian R (MvPolynomial ℕ R)` and
  `PaperLib.Ring.IsHopfian (MvPolynomial ℕ R)`. On `R := MvPolynomial ℕ ℤ` and
  `A := Polynomial (MvPolynomial ℕ ℤ)`, `A` is nontrivial, finite-type and Hopfian as an
  `R`-algebra, yet neither `R` nor `A` is Noetherian and `A` is not Hopfian as an abstract ring.

## Main declarations

* `PaperLib.Ring.IsHopfian`, `PaperLib.Ring.isHopfian_iff`,
  `PaperLib.Ring.IsHopfian.bijective_of_surjective`,
  `PaperLib.Ring.isHopfian_iff_forall_bijective`,
  `PaperLib.RingEquiv.ofSurjectiveEndomorphism`.
* `PaperLib.Algebra.IsHopfian`, `PaperLib.Algebra.isHopfian_iff`,
  `PaperLib.Algebra.IsHopfian.bijective_of_surjective`,
  `PaperLib.Algebra.isHopfian_iff_forall_bijective`,
  `PaperLib.AlgEquiv.ofSurjectiveEndomorphism`.
* `PaperLib.Ring.IsHopfian.of_ringEquiv`, `PaperLib.Ring.isHopfian_congr`,
  `PaperLib.Algebra.IsHopfian.of_algEquiv`, `PaperLib.Algebra.isHopfian_congr`,
  `PaperLib.Ring.IsHopfian.of_addGroupIsHopfian`,
  `PaperLib.Algebra.IsHopfian.of_ringIsHopfian`, `PaperLib.Ring.isHopfian_iff_algebra_nat`,
  `PaperLib.Ring.isHopfian_iff_algebra_int`.
* `PaperLib.Ring.IsHopfian.of_finite`, `PaperLib.Algebra.IsHopfian.of_module_finite`,
  `PaperLib.RingHom.ker_pow_le_succ`, `PaperLib.RingHom.ker_pow_mono`,
  `PaperLib.RingHom.injective_of_surjective_of_ker_pow_eq`,
  `PaperLib.Ring.IsHopfian.of_isNoetherianRing`.
* `PaperLib.Algebra.FiniteType.isHopfian`,
  `PaperLib.AlgHom.bijective_of_surjective_endomorphism`,
  `PaperLib.AlgHom.bijective_of_surjective_of_surjective`,
  `PaperLib.AlgEquiv.ofMutualSurjective`.
* `PaperLib.Polynomial.divXAddMonoidHom`, `PaperLib.Polynomial.divXAddMonoidHom_surjective`,
  `PaperLib.Polynomial.not_injective_divXAddMonoidHom`,
  `PaperLib.Polynomial.not_addGroup_isHopfian`,
  `PaperLib.Polynomial.ring_isHopfian_and_not_addGroup_isHopfian_int`.
* `PaperLib.MvPolynomial.shiftLeftAlgHom`, `PaperLib.MvPolynomial.shiftLeftAlgHom_surjective`,
  `PaperLib.MvPolynomial.not_injective_shiftLeftAlgHom`,
  `PaperLib.MvPolynomial.not_algebra_isHopfian_nat`,
  `PaperLib.MvPolynomial.not_ring_isHopfian_nat`,
  `PaperLib.MvPolynomial.polynomial_mvPolynomial_nat_int_separation`.

## References

* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  DOI `10.1017/cbo9781139171762`.
* Wolmer V. Vasconcelos, *On Finitely Generated Flat Modules*, Transactions of the American
  Mathematical Society, 1969, DOI `10.1090/s0002-9947-1969-0238839-5`.
-/

public section

namespace PaperLib

/-! ### Hopfian semirings, rings, and algebras -/

namespace Ring

/-- A semiring `R` is *Hopfian* if every surjective ring endomorphism `f : R →+* R` is injective
(and therefore bijective). -/
class IsHopfian (R : Type*) [Semiring R] : Prop where
  /-- Every surjective ring endomorphism of `R` is injective. -/
  injective_of_surjective : ∀ ⦃f : R →+* R⦄, Function.Surjective f → Function.Injective f

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- A semiring `R` satisfies `PaperLib.Ring.IsHopfian R` if and only if every surjective ring
endomorphism `f : R →+* R` is injective. -/
@[grind =]
theorem isHopfian_iff :
    Ring.IsHopfian R ↔ ∀ ⦃f : R →+* R⦄, Function.Surjective f → Function.Injective f :=
  ⟨fun h ↦ h.injective_of_surjective, fun h ↦ ⟨h⟩⟩

/-- Every surjective ring endomorphism of a Hopfian semiring is bijective. -/
theorem IsHopfian.bijective_of_surjective [Ring.IsHopfian R] {f : R →+* R}
    (hf : Function.Surjective f) : Function.Bijective f :=
  ⟨Ring.IsHopfian.injective_of_surjective hf, hf⟩

/-- A semiring `R` is Hopfian if and only if every surjective ring endomorphism of `R` is
bijective. -/
theorem isHopfian_iff_forall_bijective :
    Ring.IsHopfian R ↔ ∀ ⦃f : R →+* R⦄, Function.Surjective f → Function.Bijective f :=
  ⟨fun _ _ hf ↦ IsHopfian.bijective_of_surjective hf, fun h ↦ ⟨fun _ hf ↦ (h hf).1⟩⟩

/-- Transfer the Hopfian property across a ring isomorphism `R ≃+* S`. -/
theorem IsHopfian.of_ringEquiv [Ring.IsHopfian R] (e : R ≃+* S) : Ring.IsHopfian S := by
  refine ⟨fun g hg ↦ ?_⟩
  let g' : R →+* R := e.symm.toRingHom.comp (g.comp e.toRingHom)
  have hg'_surj : Function.Surjective g' :=
    e.symm.surjective.comp (hg.comp e.surjective)
  have hg'_inj : Function.Injective g' := Ring.IsHopfian.injective_of_surjective hg'_surj
  intro x y hxy
  have h : g' (e.symm x) = g' (e.symm y) := by
    simp [g', hxy]
  simpa using congrArg e (hg'_inj h)

/-- Ring-isomorphic semirings satisfy `PaperLib.Ring.IsHopfian` simultaneously. -/
theorem isHopfian_congr (e : R ≃+* S) : Ring.IsHopfian R ↔ Ring.IsHopfian S :=
  ⟨fun _ ↦ IsHopfian.of_ringEquiv e, fun _ ↦ IsHopfian.of_ringEquiv e.symm⟩

namespace IsHopfian

/-- Every finite semiring is Hopfian. -/
instance of_finite [Finite R] : Ring.IsHopfian R where
  injective_of_surjective _ hf := Finite.injective_iff_surjective.mpr hf

end IsHopfian

end Semiring

end Ring

namespace RingEquiv

section Semiring

variable {R : Type*} [Semiring R] [Ring.IsHopfian R]

/-- Promote a surjective ring endomorphism of a Hopfian semiring `R` to a ring automorphism
`R ≃+* R`. -/
noncomputable def ofSurjectiveEndomorphism (f : R →+* R) (hf : Function.Surjective f) : R ≃+* R :=
  RingEquiv.ofBijective f (Ring.IsHopfian.bijective_of_surjective hf)

/-- Applying `PaperLib.RingEquiv.ofSurjectiveEndomorphism f hf` to `x` evaluates to `f x`. -/
@[simp, grind =]
theorem ofSurjectiveEndomorphism_apply (f : R →+* R) (hf : Function.Surjective f) (x : R) :
    ofSurjectiveEndomorphism f hf x = f x := by
  rfl

/-- Coercing `PaperLib.RingEquiv.ofSurjectiveEndomorphism f hf` to a `RingHom` recovers `f`. -/
@[simp, grind =]
theorem ofSurjectiveEndomorphism_toRingHom (f : R →+* R) (hf : Function.Surjective f) :
    (ofSurjectiveEndomorphism f hf : R →+* R) = f := by
  ext x
  rfl

end Semiring

end RingEquiv

namespace Algebra

/-- An `R`-algebra `A` over a commutative semiring `R` is *Hopfian* if every surjective `R`-algebra
endomorphism `f : A →ₐ[R] A` is injective (and therefore bijective). -/
class IsHopfian (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : Prop where
  /-- Every surjective `R`-algebra endomorphism of `A` is injective. -/
  injective_of_surjective : ∀ ⦃f : A →ₐ[R] A⦄, Function.Surjective f → Function.Injective f

section Semiring

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]

/-- An `R`-algebra `A` satisfies `PaperLib.Algebra.IsHopfian R A` if and only if every surjective
`R`-algebra endomorphism `f : A →ₐ[R] A` is injective. -/
@[grind =]
theorem isHopfian_iff :
    Algebra.IsHopfian R A ↔ ∀ ⦃f : A →ₐ[R] A⦄, Function.Surjective f → Function.Injective f :=
  ⟨fun h ↦ h.injective_of_surjective, fun h ↦ ⟨h⟩⟩

/-- Every surjective `R`-algebra endomorphism of a Hopfian `R`-algebra is bijective. -/
theorem IsHopfian.bijective_of_surjective [Algebra.IsHopfian R A] {f : A →ₐ[R] A}
    (hf : Function.Surjective f) : Function.Bijective f :=
  ⟨Algebra.IsHopfian.injective_of_surjective hf, hf⟩

/-- An `R`-algebra `A` is Hopfian if and only if every surjective `R`-algebra endomorphism of `A`
is bijective. -/
theorem isHopfian_iff_forall_bijective :
    Algebra.IsHopfian R A ↔ ∀ ⦃f : A →ₐ[R] A⦄, Function.Surjective f → Function.Bijective f :=
  ⟨fun _ _ hf ↦ IsHopfian.bijective_of_surjective hf, fun h ↦ ⟨fun _ hf ↦ (h hf).1⟩⟩

/-- Transfer the Hopfian `R`-algebra property across an `R`-algebra isomorphism `A ≃ₐ[R] B`. -/
theorem IsHopfian.of_algEquiv [Algebra.IsHopfian R A] (e : A ≃ₐ[R] B) : Algebra.IsHopfian R B := by
  refine ⟨fun g hg ↦ ?_⟩
  let g' : A →ₐ[R] A := e.symm.toAlgHom.comp (g.comp e.toAlgHom)
  have hg'_surj : Function.Surjective g' :=
    e.symm.surjective.comp (hg.comp e.surjective)
  have hg'_inj : Function.Injective g' := Algebra.IsHopfian.injective_of_surjective hg'_surj
  intro x y hxy
  have h : g' (e.symm x) = g' (e.symm y) := by
    simp [g', hxy]
  simpa using congrArg e (hg'_inj h)

/-- Isomorphic `R`-algebras satisfy `PaperLib.Algebra.IsHopfian R` simultaneously. -/
theorem isHopfian_congr (e : A ≃ₐ[R] B) : Algebra.IsHopfian R A ↔ Algebra.IsHopfian R B :=
  ⟨fun _ ↦ IsHopfian.of_algEquiv e, fun _ ↦ IsHopfian.of_algEquiv e.symm⟩

namespace IsHopfian

/-- Any `R`-algebra whose underlying semiring is Hopfian is a Hopfian `R`-algebra. -/
instance of_ringIsHopfian [Ring.IsHopfian A] : Algebra.IsHopfian R A where
  injective_of_surjective f hf := Ring.IsHopfian.injective_of_surjective (f := f.toRingHom) hf

end IsHopfian

end Semiring

end Algebra

namespace AlgEquiv

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Algebra.IsHopfian R A]

/-- Promote a surjective `R`-algebra endomorphism of a Hopfian `R`-algebra `A` to an `R`-algebra
automorphism `A ≃ₐ[R] A`. -/
noncomputable def ofSurjectiveEndomorphism (f : A →ₐ[R] A) (hf : Function.Surjective f) :
    A ≃ₐ[R] A :=
  AlgEquiv.ofBijective f (Algebra.IsHopfian.bijective_of_surjective hf)

/-- Applying `PaperLib.AlgEquiv.ofSurjectiveEndomorphism f hf` to `a` evaluates to `f a`. -/
@[simp, grind =]
theorem ofSurjectiveEndomorphism_apply (f : A →ₐ[R] A) (hf : Function.Surjective f) (a : A) :
    ofSurjectiveEndomorphism f hf a = f a := by
  rfl

/-- Coercing `PaperLib.AlgEquiv.ofSurjectiveEndomorphism f hf` to an `AlgHom` recovers `f`. -/
@[simp, grind =]
theorem ofSurjectiveEndomorphism_toAlgHom (f : A →ₐ[R] A) (hf : Function.Surjective f) :
    (ofSurjectiveEndomorphism f hf : A →ₐ[R] A) = f := by
  rfl

end Semiring

end AlgEquiv

/-! ### Prime-semiring / prime-ring bridges, module-finite algebras, and left Noetherian rings -/

namespace Ring

/-- Every unital ring whose underlying additive group is Hopfian (`AddGroup.IsHopfian`) is a
Hopfian ring (`PaperLib.Ring.IsHopfian`). -/
theorem IsHopfian.of_addGroupIsHopfian {R : Type*} [Ring R] [AddGroup.IsHopfian R] :
    Ring.IsHopfian R where
  injective_of_surjective f hf :=
    AddGroup.IsHopfian.injective_of_surjective (φ := f.toAddMonoidHom) hf

/-- A semiring `R` is Hopfian if and only if `R` is a Hopfian `ℕ`-algebra. -/
theorem isHopfian_iff_algebra_nat {R : Type*} [Semiring R] :
    Ring.IsHopfian R ↔ Algebra.IsHopfian ℕ R :=
  ⟨fun _ ↦ inferInstance,
    fun h ↦ ⟨fun f hf ↦ h.injective_of_surjective (f := f.toNatAlgHom) hf⟩⟩

/-- A ring `R` is Hopfian if and only if `R` is a Hopfian `ℤ`-algebra. -/
theorem isHopfian_iff_algebra_int {R : Type*} [Ring R] :
    Ring.IsHopfian R ↔ Algebra.IsHopfian ℤ R :=
  ⟨fun _ ↦ inferInstance,
    fun h ↦ ⟨fun f hf ↦ h.injective_of_surjective (f := f.toIntAlgHom) hf⟩⟩

end Ring

namespace Algebra.IsHopfian

/-- Every module-finite (not necessarily commutative) `R`-algebra `A` over a commutative ring `R`
is a Hopfian `R`-algebra, by Orzech's surjective endomorphism theorem for finitely generated
modules over commutative rings. -/
instance of_module_finite {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Module.Finite R A] : Algebra.IsHopfian R A where
  injective_of_surjective f hf :=
    OrzechProperty.injective_of_surjective_endomorphism f.toLinearMap hf

end Algebra.IsHopfian

namespace RingHom

section Semiring

variable {R : Type*} [Semiring R]

/-- The kernels of the iterated powers `f ^ n` of a ring endomorphism `f : R →+* R` form an
ascending chain: `ker (f ^ n) ≤ ker (f ^ (n + 1))`. -/
theorem ker_pow_le_succ (f : R →+* R) (n : ℕ) :
    RingHom.ker (f ^ n) ≤ RingHom.ker (f ^ (n + 1)) := by
  intro x hx
  rw [RingHom.mem_ker, RingHom.coe_pow, Function.iterate_succ_apply']
  rw [RingHom.mem_ker, RingHom.coe_pow] at hx
  rw [hx, map_zero]

/-- The assignment `n ↦ ker (f ^ n)` is monotone for any ring endomorphism `f : R →+* R`. -/
theorem ker_pow_mono (f : R →+* R) : Monotone (fun n : ℕ ↦ RingHom.ker (f ^ n)) :=
  monotone_nat_of_le_succ (ker_pow_le_succ f)

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- If `f : R →+* R` is a surjective ring endomorphism of a (not necessarily commutative) ring `R`
whose iterated kernels stabilize at step `n` (`ker (f ^ n) = ker (f ^ (n + 1))`), then `f` is
injective. -/
theorem injective_of_surjective_of_ker_pow_eq (f : R →+* R) (hf : Function.Surjective f) {n : ℕ}
    (hker : RingHom.ker (f ^ n) = RingHom.ker (f ^ (n + 1))) :
    Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [RingHom.mem_ker] at hx
  obtain ⟨y, rfl⟩ := hf.iterate n x
  have hy1 : y ∈ RingHom.ker (f ^ (n + 1)) := by
    rw [RingHom.mem_ker, RingHom.coe_pow, Function.iterate_succ_apply']
    exact hx
  have hy0 : y ∈ RingHom.ker (f ^ n) := hker ▸ hy1
  rwa [RingHom.mem_ker, RingHom.coe_pow] at hy0

end Ring

end RingHom

namespace Ring.IsHopfian

/-- **Left Noetherian Hopfian Theorem**: every left Noetherian ring `R` (not necessarily
commutative) is Hopfian. Indeed, for any surjective ring endomorphism `f : R →+* R`, the ascending
chain of left ideals `ker (f ^ n)` in `R` stabilizes, forcing `f` to be injective. -/
instance of_isNoetherianRing {R : Type*} [Ring R] [IsNoetherianRing R] :
    Ring.IsHopfian R where
  injective_of_surjective f hf := by
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance
      ⟨fun k ↦ RingHom.ker (f ^ k), RingHom.ker_pow_mono f⟩
    exact RingHom.injective_of_surjective_of_ker_pow_eq f hf (hn (n + 1) (Nat.le_succ n))

end Ring.IsHopfian

/-! ### Vasconcelos's surjective endomorphism theorem and mutual-epimorphism rigidity -/

namespace Algebra.FiniteType

/-- **Vasconcelos's Surjective Endomorphism Theorem**: every commutative finite-type `R`-algebra
`A` over an arbitrary commutative ring `R` (with no Noetherian assumption on `R`) is a Hopfian
`R`-algebra. -/
instance isHopfian {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] : Algebra.IsHopfian R A where
  injective_of_surjective f hf := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨m, p, hp⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := A)).mp ‹_›
    let a : Fin m → A := fun i ↦ p (MvPolynomial.X i)
    obtain ⟨P₀, hP₀⟩ := hp x
    choose b hb using fun i ↦ hf (a i)
    choose Q hQ using fun i ↦ hp (b i)
    choose H hH using fun i ↦ hp (f (a i))
    let S : Set R :=
      (P₀.coeffs : Set R) ∪ (⋃ i, ((Q i).coeffs : Set R)) ∪ (⋃ i, ((H i).coeffs : Set R))
    have hS : S.Finite :=
      (P₀.coeffs.finite_toSet.union
        (Set.finite_iUnion fun i ↦ (Q i).coeffs.finite_toSet)).union
        (Set.finite_iUnion fun i ↦ (H i).coeffs.finite_toSet)
    let R₀ : Subring R := Subring.closure S
    have hNoethR₀ : IsNoetherianRing R₀ := is_noetherian_subring_closure S hS
    let A₀ : Subalgebra R₀ A := Algebra.adjoin R₀ (Set.range a)
    have hFTA₀ : Algebra.FiniteType R₀ A₀ :=
      Algebra.FiniteType.adjoin_of_finite (Set.finite_range a)
    have hNoethA₀ : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing R₀ A₀
    have hp_eq : ∀ P : MvPolynomial (Fin m) R, p P = MvPolynomial.aeval a P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C r => simp
      | add P₁ P₂ h₁ h₂ => simp [h₁, h₂]
      | mul_X P₁ i h₁ => simp [h₁, a]
    have hmemA₀ : ∀ P : MvPolynomial (Fin m) R, (P.coeffs : Set R) ⊆ S → p P ∈ A₀ := by
      intro P hP
      rw [hp_eq P, MvPolynomial.as_sum P, map_sum]
      refine Subalgebra.sum_mem A₀ fun d _ ↦ ?_
      rw [MvPolynomial.aeval_monomial]
      by_cases hc : P.coeff d = 0
      · simp [hc]
      · have hcS : P.coeff d ∈ S := hP (MvPolynomial.coeff_mem_coeffs d hc)
        let c₀ : R₀ := ⟨P.coeff d, Subring.subset_closure hcS⟩
        have hsmul : algebraMap R A (P.coeff d) = algebraMap R₀ A c₀ := rfl
        rw [hsmul, ← Algebra.smul_def]
        refine Subalgebra.smul_mem A₀ ?_ c₀
        rw [Finsupp.prod]
        exact Subalgebra.prod_mem A₀ fun i _ ↦
          Subalgebra.pow_mem A₀ (Algebra.subset_adjoin (Set.mem_range_self i)) _
    have hxA₀ : x ∈ A₀ :=
      hP₀ ▸ hmemA₀ P₀ (Set.subset_union_left.trans Set.subset_union_left)
    have hbA₀ : ∀ i, b i ∈ A₀ := fun i ↦
      hQ i ▸ hmemA₀ (Q i)
        ((Set.subset_iUnion (fun j ↦ ((Q j).coeffs : Set R)) i).trans
          (Set.subset_union_right.trans Set.subset_union_left))
    have hfaA₀ : ∀ i, f (a i) ∈ A₀ := fun i ↦
      hH i ▸ hmemA₀ (H i)
        ((Set.subset_iUnion (fun j ↦ ((H j).coeffs : Set R)) i).trans Set.subset_union_right)
    have hf_maps : ∀ y ∈ A₀, f y ∈ A₀ := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem _ hz =>
        rcases hz with ⟨i, rfl⟩
        exact hfaA₀ i
      | algebraMap r =>
        change f (algebraMap R A r.1) ∈ A₀
        rw [f.commutes]
        exact A₀.algebraMap_mem r
      | add _ _ _ _ h₁ h₂ =>
        rw [map_add]
        exact A₀.add_mem h₁ h₂
      | mul _ _ _ _ h₁ h₂ =>
        rw [map_mul]
        exact A₀.mul_mem h₁ h₂
    let f₀ : A₀ →+* A₀ :=
      { toFun := fun y ↦ ⟨f y.1, hf_maps y.1 y.2⟩
        map_one' := Subtype.ext (map_one f)
        map_mul' := fun y₁ y₂ ↦ Subtype.ext (map_mul f y₁.1 y₂.1)
        map_zero' := Subtype.ext (map_zero f)
        map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add f y₁.1 y₂.1) }
    have hf₀_surj : Function.Surjective f₀ := by
      rintro ⟨y, hy⟩
      induction hy using Algebra.adjoin_induction with
      | mem _ hw =>
        rcases hw with ⟨i, rfl⟩
        exact ⟨⟨b i, hbA₀ i⟩, Subtype.ext (hb i)⟩
      | algebraMap r =>
        refine ⟨algebraMap R₀ A₀ r, Subtype.ext ?_⟩
        change f (algebraMap R A r.1) = algebraMap R A r.1
        exact f.commutes r.1
      | add _ _ _ _ h₁ h₂ =>
        rcases h₁ with ⟨z₁, hz₁⟩
        rcases h₂ with ⟨z₂, hz₂⟩
        refine ⟨z₁ + z₂, ?_⟩
        rw [f₀.map_add, hz₁, hz₂]
        rfl
      | mul _ _ _ _ h₁ h₂ =>
        rcases h₁ with ⟨z₁, hz₁⟩
        rcases h₂ with ⟨z₂, hz₂⟩
        refine ⟨z₁ * z₂, ?_⟩
        rw [f₀.map_mul, hz₁, hz₂]
        rfl
    have hf₀_inj : Function.Injective f₀ := Ring.IsHopfian.injective_of_surjective hf₀_surj
    have hx₀ : f₀ ⟨x, hxA₀⟩ = f₀ 0 := Subtype.ext ((hx : f x = 0).trans (map_zero f).symm)
    exact congrArg Subtype.val (hf₀_inj hx₀)

end Algebra.FiniteType

namespace AlgHom

/-- Every surjective `R`-algebra endomorphism of a commutative finite-type `R`-algebra over a
commutative ring `R` is bijective. -/
theorem bijective_of_surjective_endomorphism {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (f : A →ₐ[R] A) (hf : Function.Surjective f) :
    Function.Bijective f :=
  Algebra.IsHopfian.bijective_of_surjective hf

/-- **Mutual-Epimorphism Rigidity**: if `A` and `B` are commutative `R`-algebras over a commutative
ring `R` with `Algebra.FiniteType R A`, and `f : A →ₐ[R] B` and `g : B →ₐ[R] A` are both
surjective, then both `f` and `g` are bijective. -/
theorem bijective_of_surjective_of_surjective {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [Algebra.FiniteType R A]
    {f : A →ₐ[R] B} {g : B →ₐ[R] A} (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Bijective f ∧ Function.Bijective g := by
  have hB : Algebra.FiniteType R B := Algebra.FiniteType.of_surjective f hf
  have hgf : Function.Bijective (g.comp f) :=
    bijective_of_surjective_endomorphism (g.comp f) (hg.comp hf)
  have hfg : Function.Bijective (f.comp g) :=
    bijective_of_surjective_endomorphism (f.comp g) (hf.comp hg)
  exact ⟨⟨Function.Injective.of_comp (f := g) hgf.1, hf⟩,
    ⟨Function.Injective.of_comp (f := f) hfg.1, hg⟩⟩

end AlgHom

namespace AlgEquiv

/-- Construct an `R`-algebra isomorphism `A ≃ₐ[R] B` from a pair of mutually surjective `R`-algebra
homomorphisms `f : A →ₐ[R] B` and `g : B →ₐ[R] A` when `A` is of finite type over a commutative
ring `R`. -/
noncomputable def ofMutualSurjective {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.FiniteType R A]
    (f : A →ₐ[R] B) (g : B →ₐ[R] A) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    A ≃ₐ[R] B :=
  AlgEquiv.ofBijective f (AlgHom.bijective_of_surjective_of_surjective hf hg).1

/-- Applying `PaperLib.AlgEquiv.ofMutualSurjective f g hf hg` to `a` evaluates to `f a`. -/
@[simp, grind =]
theorem ofMutualSurjective_apply {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.FiniteType R A]
    (f : A →ₐ[R] B) (g : B →ₐ[R] A) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (a : A) : ofMutualSurjective f g hf hg a = f a := by
  rfl

/-- Coercing `PaperLib.AlgEquiv.ofMutualSurjective f g hf hg` to an `AlgHom` recovers `f`. -/
@[simp, grind =]
theorem ofMutualSurjective_toAlgHom {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.FiniteType R A]
    (f : A →ₐ[R] B) (g : B →ₐ[R] A) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    (ofMutualSurjective f g hf hg : A →ₐ[R] B) = f := by
  rfl

end AlgEquiv

/-! ### Sharpness and separation witnesses on polynomial rings and algebras -/

namespace Polynomial

section Semiring

variable (R : Type*) [Semiring R]

/-- The univariate coefficient left-shift additive endomorphism `p ↦ p.divX` on `Polynomial R`,
sending `∑ aₙ Xⁿ ↦ ∑ aₙ₊₁ Xⁿ`. -/
noncomputable def divXAddMonoidHom : Polynomial R →+ Polynomial R where
  toFun := Polynomial.divX
  map_zero' := Polynomial.divX_zero
  map_add' _ _ := Polynomial.divX_add

/-- Explicit unfolding equation for `PaperLib.Polynomial.divXAddMonoidHom`. -/
theorem divXAddMonoidHom_def :
    divXAddMonoidHom R =
      { toFun := Polynomial.divX
        map_zero' := Polynomial.divX_zero
        map_add' := fun _ _ ↦ Polynomial.divX_add } := by
  rfl

/-- Applying `PaperLib.Polynomial.divXAddMonoidHom R` to `p` yields `p.divX`. -/
@[simp, grind =]
theorem divXAddMonoidHom_apply (p : Polynomial R) :
    divXAddMonoidHom R p = p.divX := by
  rfl

/-- The `n`-th coefficient of `PaperLib.Polynomial.divXAddMonoidHom R p` is `p.coeff (n + 1)`. -/
@[grind =]
theorem coeff_divXAddMonoidHom (p : Polynomial R) (n : ℕ) :
    (divXAddMonoidHom R p).coeff n = p.coeff (n + 1) :=
  Polynomial.coeff_divX

/-- For every semiring `R`, the univariate coefficient left-shift
`PaperLib.Polynomial.divXAddMonoidHom R` is surjective, with explicit right inverse `p ↦ p * X`. -/
theorem divXAddMonoidHom_surjective : Function.Surjective (divXAddMonoidHom R) := by
  intro p
  refine ⟨p * Polynomial.X, ?_⟩
  ext n
  simp

/-- Over any nontrivial semiring `R`, `PaperLib.Polynomial.divXAddMonoidHom R` is not injective
because `1 ≠ 0` lies in its kernel. -/
theorem not_injective_divXAddMonoidHom [Nontrivial R] :
    ¬ Function.Injective (divXAddMonoidHom R) := by
  intro hinj
  have h1 : divXAddMonoidHom R 1 = divXAddMonoidHom R 0 := by simp
  exact one_ne_zero (hinj h1)

end Semiring

section Ring

/-- Over any nontrivial ring `R`, the univariate polynomial ring `Polynomial R` is not Hopfian as
an additive group (`¬ AddGroup.IsHopfian (Polynomial R)`). -/
theorem not_addGroup_isHopfian (R : Type*) [Ring R] [Nontrivial R] :
    ¬ AddGroup.IsHopfian (Polynomial R) :=
  fun h ↦ not_injective_divXAddMonoidHom R
    (h.injective_of_surjective (divXAddMonoidHom_surjective R))

/-- **Strict separation witness** between `PaperLib.Ring.IsHopfian` and `AddGroup.IsHopfian`:
`Polynomial ℤ` is a Noetherian ring and hence Hopfian as a ring, whereas its underlying additive
group is not Hopfian. -/
theorem ring_isHopfian_and_not_addGroup_isHopfian_int :
    Ring.IsHopfian (Polynomial ℤ) ∧ ¬ AddGroup.IsHopfian (Polynomial ℤ) :=
  ⟨inferInstance, not_addGroup_isHopfian ℤ⟩

end Ring

end Polynomial

namespace MvPolynomial

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- The left-shift `R`-algebra endomorphism on `MvPolynomial ℕ R` sending `X 0 ↦ 0` and
`X (n + 1) ↦ X n`. -/
noncomputable def shiftLeftAlgHom : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
  MvPolynomial.aeval fun n ↦ match n with
    | 0 => 0
    | n + 1 => MvPolynomial.X n

/-- Explicit unfolding equation for `PaperLib.MvPolynomial.shiftLeftAlgHom`. -/
theorem shiftLeftAlgHom_def :
    shiftLeftAlgHom R = MvPolynomial.aeval (fun n ↦ match n with
      | 0 => 0
      | n + 1 => MvPolynomial.X n) := by
  rfl

/-- `PaperLib.MvPolynomial.shiftLeftAlgHom R` maps the variable `X 0` to `0`. -/
@[simp, grind =]
theorem shiftLeftAlgHom_X_zero : shiftLeftAlgHom R (MvPolynomial.X 0) = 0 := by
  simp [shiftLeftAlgHom]

/-- `PaperLib.MvPolynomial.shiftLeftAlgHom R` shifts `X (n + 1)` down to `X n`. -/
@[simp, grind =]
theorem shiftLeftAlgHom_X_succ (n : ℕ) :
    shiftLeftAlgHom R (MvPolynomial.X (n + 1)) = MvPolynomial.X n := by
  simp [shiftLeftAlgHom]

/-- `PaperLib.MvPolynomial.shiftLeftAlgHom R` fixes scalar constants `MvPolynomial.C r`. -/
theorem shiftLeftAlgHom_C (r : R) : shiftLeftAlgHom R (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [shiftLeftAlgHom]

/-- The left-shift `R`-algebra endomorphism `PaperLib.MvPolynomial.shiftLeftAlgHom R` is surjective
for every commutative semiring `R`, with explicit right inverse `MvPolynomial.rename Nat.succ`. -/
theorem shiftLeftAlgHom_surjective : Function.Surjective (shiftLeftAlgHom R) := by
  intro p
  refine ⟨MvPolynomial.rename Nat.succ p, ?_⟩
  rw [← AlgHom.comp_apply, shiftLeftAlgHom, MvPolynomial.aeval_comp_rename]
  have hfun : (fun n : ℕ ↦ match n with
      | 0 => (0 : MvPolynomial ℕ R)
      | m + 1 => MvPolynomial.X m) ∘ Nat.succ = MvPolynomial.X := by
    ext n
    rfl
  rw [hfun, MvPolynomial.aeval_X_left]
  rfl

/-- Over any nontrivial commutative semiring `R`, `PaperLib.MvPolynomial.shiftLeftAlgHom R` is not
injective because `X 0 ≠ 0` lies in its kernel. -/
theorem not_injective_shiftLeftAlgHom [Nontrivial R] :
    ¬ Function.Injective (shiftLeftAlgHom R) := by
  intro hinj
  have h0 : shiftLeftAlgHom R (MvPolynomial.X 0) = shiftLeftAlgHom R 0 := by simp
  exact MvPolynomial.X_ne_zero 0 (hinj h0)

/-- Over any nontrivial commutative semiring `R`, the countably infinite polynomial algebra
`MvPolynomial ℕ R` is not a Hopfian `R`-algebra (showing that the finite-type hypothesis in
Vasconcelos's theorem cannot be dropped). -/
theorem not_algebra_isHopfian_nat [Nontrivial R] : ¬ Algebra.IsHopfian R (MvPolynomial ℕ R) :=
  fun h ↦ not_injective_shiftLeftAlgHom R
    (h.injective_of_surjective (shiftLeftAlgHom_surjective R))

/-- Over any nontrivial commutative semiring `R`, `MvPolynomial ℕ R` is not Hopfian as a semiring.
-/
theorem not_ring_isHopfian_nat [Nontrivial R] : ¬ Ring.IsHopfian (MvPolynomial ℕ R) :=
  fun _ ↦ not_algebra_isHopfian_nat R inferInstance

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring `R`, `MvPolynomial ℕ R` is not a Noetherian ring. -/
theorem not_isNoetherianRing_nat : ¬ IsNoetherianRing (MvPolynomial ℕ R) :=
  fun _ ↦ not_ring_isHopfian_nat R inferInstance

/-- Over any nontrivial commutative ring `R`, the univariate polynomial ring
`Polynomial (MvPolynomial ℕ R)` is not a Noetherian ring. -/
theorem not_isNoetherianRing_polynomial_nat :
    ¬ IsNoetherianRing (Polynomial (MvPolynomial ℕ R)) := by
  intro hNoeth
  have : IsNoetherianRing (MvPolynomial ℕ R) :=
    isNoetherianRing_of_surjective
      (Polynomial (MvPolynomial ℕ R)) (MvPolynomial ℕ R)
      (Polynomial.evalRingHom 0)
      (fun p ↦ ⟨Polynomial.C p, Polynomial.eval_C⟩)
  exact not_isNoetherianRing_nat R this

/-- Over any nontrivial commutative ring `R`, `Polynomial (MvPolynomial ℕ R)` is not Hopfian as an
abstract ring (even though it is finite-type and Hopfian as an `MvPolynomial ℕ R`-algebra). -/
theorem not_ring_isHopfian_polynomial_nat :
    ¬ Ring.IsHopfian (Polynomial (MvPolynomial ℕ R)) := by
  intro hHopf
  let g : MvPolynomial ℕ R →+* MvPolynomial ℕ R := (shiftLeftAlgHom R).toRingHom
  let F : Polynomial (MvPolynomial ℕ R) →+* Polynomial (MvPolynomial ℕ R) :=
    Polynomial.mapRingHom g
  have hF_surj : Function.Surjective F :=
    Polynomial.map_surjective g (shiftLeftAlgHom_surjective R)
  have hF_inj : Function.Injective F := hHopf.injective_of_surjective hF_surj
  have hC : F (Polynomial.C (MvPolynomial.X 0)) = F 0 := by
    simp [F, g]
  exact MvPolynomial.X_ne_zero 0 (Polynomial.C_eq_zero.mp (hF_inj hC))

/-- **Three-way separation witness** on `R := MvPolynomial ℕ ℤ` and
`A := Polynomial (MvPolynomial ℕ ℤ)`: `A` is nontrivial, finite-type over `R`, and a Hopfian
`R`-algebra by Vasconcelos's theorem, whereas neither `R` nor `A` is Noetherian and `A` fails to be
Hopfian as an abstract ring (showing that `PaperLib.Algebra.IsHopfian R A` neither requires
`IsNoetherianRing R`/`IsNoetherianRing A` nor implies `PaperLib.Ring.IsHopfian A`). -/
theorem polynomial_mvPolynomial_nat_int_separation :
    Nontrivial (Polynomial (MvPolynomial ℕ ℤ)) ∧
      Algebra.FiniteType (MvPolynomial ℕ ℤ) (Polynomial (MvPolynomial ℕ ℤ)) ∧
      Algebra.IsHopfian (MvPolynomial ℕ ℤ) (Polynomial (MvPolynomial ℕ ℤ)) ∧
      ¬ IsNoetherianRing (MvPolynomial ℕ ℤ) ∧
      ¬ IsNoetherianRing (Polynomial (MvPolynomial ℕ ℤ)) ∧
      ¬ Ring.IsHopfian (Polynomial (MvPolynomial ℕ ℤ)) :=
  ⟨inferInstance, inferInstance, inferInstance,
    not_isNoetherianRing_nat ℤ,
    not_isNoetherianRing_polynomial_nat ℤ,
    not_ring_isHopfian_polynomial_nat ℤ⟩

end CommRing

end MvPolynomial

end PaperLib

end
