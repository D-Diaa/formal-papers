module

public import PaperLib.RingTheory.AlgebraTower.GenerationRank
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization

/-!
# Laurent Evaluation Ranges, Unit-Inverse Subalgebras, and Transcendental Laurent Presentations

Given a commutative semiring `R`, an associative unital `R`-algebra `A` (not assumed commutative),
and a unit `u : Aˣ`, `TauCeti.laurentEval u : R[T;T⁻¹] →ₐ[R] A` evaluates Laurent polynomials at
`u` by sending `T ↦ u` and `T⁻¹ ↦ u⁻¹`. This module identifies the range of `TauCeti.laurentEval u`
with the two-generator subalgebra `Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)}`, equips that
subalgebra with canonical commutative algebra instances free of typeclass diamonds, establishes the
noncommutative additive submodule splitting `R⟨x, y⟩ = R⟨x⟩ + R⟨y⟩` for any two-sided inverse pair
`x * y = 1`, `y * x = 1` together with the universal generation-rank bound `≤ 2` and homomorphism
transport, and proves that over a commutative ring `R` a transcendental unit `u : Aˣ` induces a
canonical `R`-algebra isomorphism `R[T;T⁻¹] ≃ₐ[R] R⟨u, u⁻¹⟩`, universal unit-evaluation maps into
arbitrary associative `R`-algebras, and transfer of `IsDomain` and `UniqueFactorizationMonoid`
structures.

## Main declarations

* `LaurentPolynomial.adjoin_T_inv_eq_top`: the Laurent polynomial algebra `R[T;T⁻¹]` is generated
  over `R` by `{T 1, T (-1)}`.
* `LaurentPolynomial.range_laurentEval`, `Algebra.adjoin_unit_inv_eq_range_laurentEval`,
  `Units.zpow_mem_adjoin_unit_inv`, `LaurentPolynomial.laurentEval_mem_adjoin_unit_inv`,
  `Algebra.mem_adjoin_unit_inv_iff_exists_laurentEval`: the range
  of `TauCeti.laurentEval u` equals `Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)}`, giving `ℤ`-power
  closure and Laurent polynomial surjectivity onto `R⟨u, u⁻¹⟩`.
* `Algebra.instIsMulCommutativeAdjoinUnitInv`, `Algebra.instCommSemiringAdjoinUnitInv`,
  `Algebra.instCommRingAdjoinUnitInv`: canonical commutative algebra instances on
  `↥(Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)})` for associative `A`.
* `Algebra.toSubmodule_adjoin_pair_eq_sup_of_mul_eq_one`,
  `Units.toSubmodule_adjoin_unit_inv_eq_sup`, `Algebra.genRank_adjoin_pair_le_two`,
  `AlgHom.map_adjoin_unit_inv`: noncommutative additive
  splitting `R⟨x, y⟩ = R⟨x⟩ ⊔ R⟨y⟩` as `R`-submodules for two-sided inverses, generation-rank bound
  `≤ 2`, and transport of `R⟨u, u⁻¹⟩` along `R`-algebra homomorphisms.
* `LaurentPolynomial.laurentEval_injective_of_transcendental`,
  `LaurentPolynomial.algEquivAdjoinUnitInv`:
  injectivity of `TauCeti.laurentEval u` for a transcendental unit `u : Aˣ` (without commutativity
  of `A`) and the canonical `R`-algebra isomorphism `R[T;T⁻¹] ≃ₐ[R] R⟨u, u⁻¹⟩`.
* `Algebra.adjoin.evalUnitOfTranscendental`, `Algebra.adjoin.evalUnitOfTranscendental_unique`,
  `Algebra.adjoin.algHomUnitEquivOfTranscendental`: universal `R`-algebra homomorphism
  `R⟨u, u⁻¹⟩ →ₐ[R] B` sending `u ↦ v` for any unit `v : Bˣ` in an arbitrary `R`-algebra `B`, and
  the natural equivalence `(R⟨u, u⁻¹⟩ →ₐ[R] B) ≃ Bˣ`.
* `Transcendental.isDomain_adjoin_unit_inv`,
  `Transcendental.uniqueFactorizationMonoid_adjoin_unit_inv`,
  `Transcendental.inv_notMem_adjoin_singleton`: transfer of `IsDomain` and
  `UniqueFactorizationMonoid` from `R` to `R⟨u, u⁻¹⟩`, non-membership `u⁻¹ ∉ R⟨u⟩` over nontrivial
  `R`, and concrete examples `LaurentPolynomial.transcendental_genericUnit`,
  `Matrix.diagonalGenericUnit`, and `Matrix.transcendental_diagonalGenericUnit` in
  `Matrix (Fin 2) (Fin 2) ℚ[T;T⁻¹]`.
-/

public section

open scoped LaurentPolynomial

/-! ### 1. Laurent evaluation range, commutativity, additive splitting, and map transport -/

namespace LaurentPolynomial

/-- The Laurent polynomial algebra `R[T;T⁻¹]` over any commutative semiring `R` is generated as an
`R`-algebra by `T 1` and `T (-1)`. -/
@[simp]
theorem adjoin_T_inv_eq_top {R : Type*} [CommSemiring R] :
    Algebra.adjoin R ({LaurentPolynomial.T 1, LaurentPolynomial.T (-1)} : Set R[T;T⁻¹]) = ⊤ := by
  refine eq_top_iff.mpr fun p hp ↦ ?_
  clear hp
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact add_mem hp hq
  | C_mul_T n r =>
    rw [LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def]
    refine Subalgebra.smul_mem _ ?_ r
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [LaurentPolynomial.T_add]
      exact mul_mem ih (Algebra.subset_adjoin (by simp))
    | pred k ih =>
      rw [sub_eq_add_neg, LaurentPolynomial.T_add]
      exact mul_mem ih (Algebra.subset_adjoin (by simp))

/-- The range of `TauCeti.laurentEval u : R[T;T⁻¹] →ₐ[R] A` at a unit `u : Aˣ` of an associative
`R`-algebra `A` equals the subalgebra `Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)}`. -/
@[simp]
theorem range_laurentEval {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (u : Aˣ) :
    (TauCeti.laurentEval (R := R) u).range =
      Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A) := by
  rw [← Algebra.map_top, ← LaurentPolynomial.adjoin_T_inv_eq_top, AlgHom.map_adjoin]
  congr 1
  simp

end LaurentPolynomial

namespace Algebra

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- The `R`-subalgebra generated by a unit `u : Aˣ` and its inverse `u⁻¹` equals the range of
`TauCeti.laurentEval u`. -/
theorem adjoin_unit_inv_eq_range_laurentEval (u : Aˣ) :
    Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A) =
      (TauCeti.laurentEval (R := R) u).range :=
  (LaurentPolynomial.range_laurentEval u).symm

/-- An element `a : A` belongs to `Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)}` if and only if it
is of the form `TauCeti.laurentEval u p` for some Laurent polynomial `p : R[T;T⁻¹]`. -/
theorem mem_adjoin_unit_inv_iff_exists_laurentEval (u : Aˣ) {a : A} :
    a ∈ Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A) ↔
      ∃ p : R[T;T⁻¹], TauCeti.laurentEval u p = a := by
  rw [adjoin_unit_inv_eq_range_laurentEval, AlgHom.mem_range]

/-- Multiplication in `Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)}` is commutative, even when the
ambient algebra `A` is noncommutative. -/
instance instIsMulCommutativeAdjoinUnitInv (u : Aˣ) :
    IsMulCommutative (Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)) :=
  Algebra.isMulCommutative_adjoin R <| by
    rintro a (rfl | rfl) b (rfl | rfl) _
    · rfl
    · exact Commute.units_inv_right rfl
    · exact Commute.units_inv_left rfl
    · rfl

/-- The subalgebra `Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)}` generated by a unit and its
inverse in an associative `R`-algebra `A` is a commutative semiring. -/
instance instCommSemiringAdjoinUnitInv (u : Aˣ) :
    CommSemiring ↥(Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)) where
  mul_comm a b := Subtype.ext (setLike_mul_comm a.2 b.2)

/-- **Noncommutative additive decomposition of two-sided inverse subalgebras**: for any two elements
`x, y : A` satisfying `x * y = 1` and `y * x = 1` in an associative `R`-algebra `A` (not assumed
commutative), the underlying `R`-submodule of `Algebra.adjoin R {x, y}` equals the sum of the
monogenic `R`-subalgebras `Algebra.adjoin R {x}` and `Algebra.adjoin R {y}`. -/
theorem toSubmodule_adjoin_pair_eq_sup_of_mul_eq_one {x y : A} (hx : x * y = 1) (hy : y * x = 1) :
    Subalgebra.toSubmodule (Algebra.adjoin R ({x, y} : Set A)) =
      Subalgebra.toSubmodule (Algebra.adjoin R ({x} : Set A)) ⊔
        Subalgebra.toSubmodule (Algebra.adjoin R ({y} : Set A)) := by
  let u : Aˣ := ⟨x, y, hx, hy⟩
  have heq : Algebra.adjoin R ({x, y} : Set A) = (TauCeti.laurentEval (R := R) u).range :=
    (LaurentPolynomial.range_laurentEval (R := R) u).symm
  refine le_antisymm ?_ (sup_le (Algebra.adjoin_mono (by simp)) (Algebra.adjoin_mono (by simp)))
  rintro a (ha : a ∈ Algebra.adjoin R ({x, y} : Set A))
  rw [heq, AlgHom.mem_range] at ha
  obtain ⟨p, rfl⟩ := ha
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | C_mul_T n r =>
    rw [LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def, map_smul, TauCeti.laurentEval_T]
    refine Submodule.smul_mem _ r ?_
    rcases le_total 0 n with hn | hn
    · lift n to ℕ using hn
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact Submodule.mem_sup_left (pow_mem (Algebra.self_mem_adjoin_singleton R x) n)
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hn
      rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      exact Submodule.mem_sup_right (pow_mem (Algebra.self_mem_adjoin_singleton R y) k)

/-- Any two-generator subalgebra `Algebra.adjoin R {x, y}` has algebra generation rank at most `2`
over `R`. -/
theorem genRank_adjoin_pair_le_two (x y : A) :
    PaperLib.Algebra.genRank R ↥(Algebra.adjoin R ({x, y} : Set A)) ≤ 2 := by
  classical
  let ux : ↥(Algebra.adjoin R ({x, y} : Set A)) := ⟨x, Algebra.subset_adjoin (by simp)⟩
  let uy : ↥(Algebra.adjoin R ({x, y} : Set A)) := ⟨y, Algebra.subset_adjoin (by simp)⟩
  refine (PaperLib.Algebra.genRank_le_finset_card_of_adjoin_eq_top (s := {ux, uy}) ?_).trans
    (Nat.cast_le.mpr Finset.card_le_two)
  rw [Finset.coe_insert, Finset.coe_singleton]
  refine top_unique fun ⟨a, ha⟩ htop ↦ ?_
  clear htop
  induction ha using Algebra.adjoin_induction with
  | mem w hw =>
    rcases hw with rfl | rfl
    · exact Algebra.subset_adjoin (Or.inl rfl)
    · exact Algebra.subset_adjoin (Or.inr rfl)
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | add _ _ _ _ iha ihb => exact add_mem iha ihb
  | mul _ _ _ _ iha ihb => exact mul_mem iha ihb

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Over a commutative ring `R`, the subalgebra `Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)}` of a
ring `R`-algebra `A` is a commutative ring. -/
instance instCommRingAdjoinUnitInv (u : Aˣ) :
    CommRing ↥(Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)) where

end Ring

end Algebra

namespace LaurentPolynomial

/-- Every Laurent evaluation `TauCeti.laurentEval u p` lies in the subalgebra
`Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)}`. -/
@[simp]
theorem laurentEval_mem_adjoin_unit_inv {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (u : Aˣ) (p : R[T;T⁻¹]) :
    TauCeti.laurentEval u p ∈ Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A) := by
  rw [Algebra.adjoin_unit_inv_eq_range_laurentEval]
  exact AlgHom.mem_range_self _ p

end LaurentPolynomial

namespace Units

/-- Every integer power `u ^ n` (`n : ℤ`) of a unit `u : Aˣ` belongs to the subalgebra generated by
`u` and `u⁻¹`. -/
@[simp]
theorem zpow_mem_adjoin_unit_inv {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (u : Aˣ) (n : ℤ) :
    ((u ^ n : Aˣ) : A) ∈ Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A) := by
  rw [Algebra.adjoin_unit_inv_eq_range_laurentEval, AlgHom.mem_range]
  exact ⟨LaurentPolynomial.T n, TauCeti.laurentEval_T u n⟩

/-- For any unit `u : Aˣ` in an associative `R`-algebra `A`, the underlying `R`-submodule of
`Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)}` splits as the sum of `Algebra.adjoin R {(u : A)}` and
`Algebra.adjoin R {((u⁻¹ : Aˣ) : A)}`. -/
theorem toSubmodule_adjoin_unit_inv_eq_sup {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (u : Aˣ) :
    Subalgebra.toSubmodule (Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)) =
      Subalgebra.toSubmodule (Algebra.adjoin R ({(u : A)} : Set A)) ⊔
        Subalgebra.toSubmodule (Algebra.adjoin R ({((u⁻¹ : Aˣ) : A)} : Set A)) :=
  Algebra.toSubmodule_adjoin_pair_eq_sup_of_mul_eq_one u.mul_inv u.inv_mul

end Units

namespace AlgHom

/-- Pushing forward `Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)}` along an `R`-algebra homomorphism
`f : A →ₐ[R] B` yields `Algebra.adjoin R {(Units.map f u : B), (((Units.map f u)⁻¹ : Bˣ) : B)}`. -/
theorem map_adjoin_unit_inv {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (u : Aˣ) :
    (Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)).map f =
      Algebra.adjoin R
        ({(Units.map (f : A →* B) u : B), (((Units.map (f : A →* B) u)⁻¹ : Bˣ) : B)} : Set B) := by
  rw [Algebra.adjoin_unit_inv_eq_range_laurentEval, Algebra.adjoin_unit_inv_eq_range_laurentEval,
    ← AlgHom.range_comp, TauCeti.comp_laurentEval]

end AlgHom

/-! ### 2. Transcendental Laurent isomorphism, universal unit evaluation, and UFD transfer -/

section Transcendental

namespace LaurentPolynomial

private lemma laurentEval_toLaurent_eq_aeval {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (u : Aˣ) (p : Polynomial R) :
    TauCeti.laurentEval u (Polynomial.toLaurent p) = Polynomial.aeval (u : A) p := by
  rw [← Polynomial.toLaurentAlg_apply, ← AlgHom.comp_apply]
  congr 1
  ext
  simp

/-- If `u : Aˣ` is a unit of an associative ring `R`-algebra `A` (not assumed commutative) that is
transcendental over a commutative ring `R`, then `TauCeti.laurentEval u : R[T;T⁻¹] →ₐ[R] A` is
injective. -/
theorem laurentEval_injective_of_transcendental {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {u : Aˣ} (hu : Transcendental R (u : A)) :
    Function.Injective (TauCeti.laurentEval (R := R) u) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨m, g, hg⟩ := LaurentPolynomial.exists_T_pow f
  have heval : Polynomial.aeval (u : A) g = 0 := by
    rw [← laurentEval_toLaurent_eq_aeval, hg, map_mul, hf, zero_mul]
  have hg0 : g = 0 := (transcendental_iff_injective.mp hu) (by simpa using heval)
  have hfT : f * LaurentPolynomial.T m = 0 := by simpa [hg0] using hg.symm
  have hf0 := congrArg (· * LaurentPolynomial.T (-(m : ℤ))) hfT
  simpa [LaurentPolynomial.mul_T_assoc] using hf0

section AlgEquiv

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

variable (R) in
/-- Given a unit `u : Aˣ` in a ring `R`-algebra `A` that is transcendental over `R`, the canonical
`R`-algebra isomorphism `R[T;T⁻¹] ≃ₐ[R] ↥(Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)})` obtained
by corestricting `TauCeti.laurentEval u`. -/
noncomputable def algEquivAdjoinUnitInv (u : Aˣ) (hu : Transcendental R (u : A)) :
    R[T;T⁻¹] ≃ₐ[R] ↥(Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)) :=
  AlgEquiv.ofBijective
    ((TauCeti.laurentEval (R := R) u).codRestrict
      (Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A))
      (laurentEval_mem_adjoin_unit_inv u))
    ⟨(AlgHom.injective_codRestrict _ _ _).mpr
        (laurentEval_injective_of_transcendental hu),
      fun ⟨a, ha⟩ ↦ by
        obtain ⟨p, rfl⟩ := (Algebra.mem_adjoin_unit_inv_iff_exists_laurentEval u).mp ha
        exact ⟨p, rfl⟩⟩

/-- Evaluating `LaurentPolynomial.algEquivAdjoinUnitInv R u hu` at `p : R[T;T⁻¹]` returns
`TauCeti.laurentEval u p` bundled as an element of
`Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)}`. -/
theorem algEquivAdjoinUnitInv_def (u : Aˣ) (hu : Transcendental R (u : A)) (p : R[T;T⁻¹]) :
    algEquivAdjoinUnitInv R u hu p =
      ⟨TauCeti.laurentEval u p, laurentEval_mem_adjoin_unit_inv u p⟩ := by
  rfl

/-- Coercing `LaurentPolynomial.algEquivAdjoinUnitInv R u hu p` to `A` yields
`TauCeti.laurentEval u p`. -/
@[simp, grind =]
theorem coe_algEquivAdjoinUnitInv_apply (u : Aˣ) (hu : Transcendental R (u : A)) (p : R[T;T⁻¹]) :
    (algEquivAdjoinUnitInv R u hu p : A) = TauCeti.laurentEval u p := by
  rfl

/-- Evaluating `LaurentPolynomial.algEquivAdjoinUnitInv R u hu` at the Laurent monomial `T n`
(`n : ℤ`) yields `u ^ n`. -/
@[simp, grind =]
theorem algEquivAdjoinUnitInv_T (u : Aˣ) (hu : Transcendental R (u : A)) (n : ℤ) :
    algEquivAdjoinUnitInv R u hu (LaurentPolynomial.T n) =
      ⟨((u ^ n : Aˣ) : A), Units.zpow_mem_adjoin_unit_inv u n⟩ :=
  Subtype.ext (TauCeti.laurentEval_T u n)

/-- Evaluating `LaurentPolynomial.algEquivAdjoinUnitInv R u hu` at `T 1` yields `u`. -/
@[grind =]
theorem algEquivAdjoinUnitInv_T_one (u : Aˣ) (hu : Transcendental R (u : A)) :
    algEquivAdjoinUnitInv R u hu (LaurentPolynomial.T 1) =
      ⟨(u : A), Algebra.subset_adjoin (Or.inl rfl)⟩ :=
  Subtype.ext (TauCeti.laurentEval_T_one u)

/-- Evaluating `LaurentPolynomial.algEquivAdjoinUnitInv R u hu` at `T (-1)` yields `u⁻¹`. -/
@[grind =]
theorem algEquivAdjoinUnitInv_T_neg_one (u : Aˣ) (hu : Transcendental R (u : A)) :
    algEquivAdjoinUnitInv R u hu (LaurentPolynomial.T (-1)) =
      ⟨((u⁻¹ : Aˣ) : A), Algebra.subset_adjoin (Or.inr rfl)⟩ :=
  Subtype.ext (by simp)

/-- The inverse of `LaurentPolynomial.algEquivAdjoinUnitInv R u hu` sends
`TauCeti.laurentEval u p` back to `p`. -/
@[simp, grind =]
theorem algEquivAdjoinUnitInv_symm_laurentEval (u : Aˣ) (hu : Transcendental R (u : A))
    (p : R[T;T⁻¹]) :
    (algEquivAdjoinUnitInv R u hu).symm
        ⟨TauCeti.laurentEval u p, laurentEval_mem_adjoin_unit_inv u p⟩ = p :=
  (algEquivAdjoinUnitInv R u hu).symm_apply_apply p

/-- The inverse of `LaurentPolynomial.algEquivAdjoinUnitInv R u hu` sends the generator `u` to
`LaurentPolynomial.T 1`. -/
@[simp, grind =]
theorem algEquivAdjoinUnitInv_symm_unit (u : Aˣ) (hu : Transcendental R (u : A)) :
    (algEquivAdjoinUnitInv R u hu).symm ⟨(u : A), Algebra.subset_adjoin (Or.inl rfl)⟩ =
      LaurentPolynomial.T 1 :=
  (algEquivAdjoinUnitInv R u hu).injective (by simp)

/-- The inverse of `LaurentPolynomial.algEquivAdjoinUnitInv R u hu` sends the generator `u⁻¹` to
`LaurentPolynomial.T (-1)`. -/
@[simp, grind =]
theorem algEquivAdjoinUnitInv_symm_inv (u : Aˣ) (hu : Transcendental R (u : A)) :
    (algEquivAdjoinUnitInv R u hu).symm ⟨((u⁻¹ : Aˣ) : A), Algebra.subset_adjoin (Or.inr rfl)⟩ =
      LaurentPolynomial.T (-1) :=
  (algEquivAdjoinUnitInv R u hu).injective (by simp)

/-- The inverse of `LaurentPolynomial.algEquivAdjoinUnitInv R u hu` sends `u ^ n` (`n : ℤ`) to
`LaurentPolynomial.T n`. -/
@[simp, grind =]
theorem algEquivAdjoinUnitInv_symm_zpow (u : Aˣ) (hu : Transcendental R (u : A)) (n : ℤ) :
    (algEquivAdjoinUnitInv R u hu).symm
        ⟨((u ^ n : Aˣ) : A), Units.zpow_mem_adjoin_unit_inv u n⟩ =
      LaurentPolynomial.T n :=
  (algEquivAdjoinUnitInv R u hu).injective (by simp)

end AlgEquiv

end LaurentPolynomial

namespace Algebra.adjoin

section UniversalEval

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Semiring B] [Algebra R B]

/-- **Universal unit evaluation on a transcendental unit-inverse subalgebra**: if `u : Aˣ` is
transcendental over `R`, then for any associative `R`-algebra `B` (not assumed commutative) and any
unit `v : Bˣ`, there is a canonical `R`-algebra homomorphism
`↥(Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)}) →ₐ[R] B` sending `u ↦ v` and `u⁻¹ ↦ v⁻¹`. -/
noncomputable def evalUnitOfTranscendental {u : Aˣ} (hu : Transcendental R (u : A)) (v : Bˣ) :
    ↥(Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)) →ₐ[R] B :=
  (TauCeti.laurentEval (R := R) v).comp (LaurentPolynomial.algEquivAdjoinUnitInv R u hu).symm

/-- Definitional unfolding of `Algebra.adjoin.evalUnitOfTranscendental` as `TauCeti.laurentEval v`
composed with `(LaurentPolynomial.algEquivAdjoinUnitInv R u hu).symm`. -/
theorem evalUnitOfTranscendental_def {u : Aˣ} (hu : Transcendental R (u : A)) (v : Bˣ) :
    evalUnitOfTranscendental hu v =
      (TauCeti.laurentEval (R := R) v).comp
        (LaurentPolynomial.algEquivAdjoinUnitInv R u hu).symm.toAlgHom := by
  rfl

/-- Evaluating `Algebra.adjoin.evalUnitOfTranscendental hu v` on `TauCeti.laurentEval u p` yields
`TauCeti.laurentEval v p`. -/
@[simp, grind =]
theorem evalUnitOfTranscendental_laurentEval {u : Aˣ} (hu : Transcendental R (u : A)) (v : Bˣ)
    (p : R[T;T⁻¹]) :
    evalUnitOfTranscendental hu v
        ⟨TauCeti.laurentEval u p, LaurentPolynomial.laurentEval_mem_adjoin_unit_inv u p⟩ =
      TauCeti.laurentEval v p := by
  simp [evalUnitOfTranscendental]

/-- Evaluating `Algebra.adjoin.evalUnitOfTranscendental hu v` at the generator `u` yields `v`. -/
@[simp, grind =]
theorem evalUnitOfTranscendental_unit {u : Aˣ} (hu : Transcendental R (u : A)) (v : Bˣ) :
    evalUnitOfTranscendental hu v ⟨(u : A), Algebra.subset_adjoin (Or.inl rfl)⟩ = (v : B) := by
  simp [evalUnitOfTranscendental]

/-- Evaluating `Algebra.adjoin.evalUnitOfTranscendental hu v` at the generator `u⁻¹` yields
`v⁻¹`. -/
@[simp, grind =]
theorem evalUnitOfTranscendental_inv {u : Aˣ} (hu : Transcendental R (u : A)) (v : Bˣ) :
    evalUnitOfTranscendental hu v ⟨((u⁻¹ : Aˣ) : A), Algebra.subset_adjoin (Or.inr rfl)⟩ =
      ((v⁻¹ : Bˣ) : B) := by
  simp [evalUnitOfTranscendental]

/-- Evaluating `Algebra.adjoin.evalUnitOfTranscendental hu v` at `u ^ n` (`n : ℤ`) yields
`v ^ n`. -/
@[simp, grind =]
theorem evalUnitOfTranscendental_zpow {u : Aˣ} (hu : Transcendental R (u : A)) (v : Bˣ) (n : ℤ) :
    evalUnitOfTranscendental hu v ⟨((u ^ n : Aˣ) : A), Units.zpow_mem_adjoin_unit_inv u n⟩ =
      ((v ^ n : Bˣ) : B) := by
  simp [evalUnitOfTranscendental]

/-- **Uniqueness of universal unit evaluation**: an `R`-algebra homomorphism out of
`↥(Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)})` is uniquely determined by sending `u` to `v`. -/
theorem evalUnitOfTranscendental_unique {u : Aˣ} (hu : Transcendental R (u : A)) (v : Bˣ)
    (φ : ↥(Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)) →ₐ[R] B)
    (hφ : φ ⟨(u : A), Algebra.subset_adjoin (Or.inl rfl)⟩ = (v : B)) :
    φ = evalUnitOfTranscendental hu v := by
  have hcomp : φ.comp (LaurentPolynomial.algEquivAdjoinUnitInv R u hu).toAlgHom =
      TauCeti.laurentEval v :=
    TauCeti.laurentEval_unique v _ (by simpa using hφ)
  ext x
  have hx := DFunLike.congr_fun hcomp ((LaurentPolynomial.algEquivAdjoinUnitInv R u hu).symm x)
  simpa [evalUnitOfTranscendental] using hx

/-- **Universal bijection between `R`-algebra homomorphisms out of `R⟨u, u⁻¹⟩` and target units**:
for a transcendental unit `u : Aˣ` over `R` and any associative `R`-algebra `B`, evaluation at `u`
identifies `(↥(Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)}) →ₐ[R] B)` with `Bˣ`. -/
noncomputable def algHomUnitEquivOfTranscendental {u : Aˣ} (hu : Transcendental R (u : A)) :
    (↥(Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)) →ₐ[R] B) ≃ Bˣ where
  toFun φ :=
    { val := φ ⟨(u : A), Algebra.subset_adjoin (Or.inl rfl)⟩
      inv := φ ⟨((u⁻¹ : Aˣ) : A), Algebra.subset_adjoin (Or.inr rfl)⟩
      val_inv := by rw [← map_mul]; exact (congrArg φ (Subtype.ext u.mul_inv)).trans (map_one φ)
      inv_val := by rw [← map_mul]; exact (congrArg φ (Subtype.ext u.inv_mul)).trans (map_one φ) }
  invFun := evalUnitOfTranscendental hu
  left_inv φ := (evalUnitOfTranscendental_unique hu _ φ rfl).symm
  right_inv v := Units.ext (evalUnitOfTranscendental_unit hu v)

/-- Definitional unfolding of `Algebra.adjoin.algHomUnitEquivOfTranscendental hu φ` as the unit
with value `φ u` and inverse `φ u⁻¹`. -/
theorem algHomUnitEquivOfTranscendental_def {u : Aˣ} (hu : Transcendental R (u : A))
    (φ : ↥(Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)) →ₐ[R] B) :
    algHomUnitEquivOfTranscendental hu φ =
      { val := φ ⟨(u : A), Algebra.subset_adjoin (Or.inl rfl)⟩
        inv := φ ⟨((u⁻¹ : Aˣ) : A), Algebra.subset_adjoin (Or.inr rfl)⟩
        val_inv := by rw [← map_mul]; exact (congrArg φ (Subtype.ext u.mul_inv)).trans (map_one φ)
        inv_val := by
          rw [← map_mul]; exact (congrArg φ (Subtype.ext u.inv_mul)).trans (map_one φ) } := by
  rfl

/-- The underlying element of the unit `Algebra.adjoin.algHomUnitEquivOfTranscendental hu φ` is
`φ u`. -/
@[simp, grind =]
theorem algHomUnitEquivOfTranscendental_apply {u : Aˣ} (hu : Transcendental R (u : A))
    (φ : ↥(Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)) →ₐ[R] B) :
    ((algHomUnitEquivOfTranscendental hu φ : Bˣ) : B) =
      φ ⟨(u : A), Algebra.subset_adjoin (Or.inl rfl)⟩ := by
  rfl

/-- The underlying element of the inverse unit `(algHomUnitEquivOfTranscendental hu φ)⁻¹` is
`φ u⁻¹`. -/
@[simp, grind =]
theorem algHomUnitEquivOfTranscendental_apply_inv {u : Aˣ} (hu : Transcendental R (u : A))
    (φ : ↥(Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)) →ₐ[R] B) :
    (((algHomUnitEquivOfTranscendental hu φ)⁻¹ : Bˣ) : B) =
      φ ⟨((u⁻¹ : Aˣ) : A), Algebra.subset_adjoin (Or.inr rfl)⟩ := by
  rfl

/-- The inverse of `Algebra.adjoin.algHomUnitEquivOfTranscendental hu` sends a unit `v : Bˣ` to
`Algebra.adjoin.evalUnitOfTranscendental hu v`. -/
@[simp, grind =]
theorem algHomUnitEquivOfTranscendental_symm_apply {u : Aˣ} (hu : Transcendental R (u : A))
    (v : Bˣ) :
    (algHomUnitEquivOfTranscendental (B := B) hu).symm v = evalUnitOfTranscendental hu v := by
  rfl

/-- Evaluating `Algebra.adjoin.evalUnitOfTranscendental hu` at `u` itself recovers the ambient
subalgebra inclusion. -/
@[simp]
theorem evalUnitOfTranscendental_self {u : Aˣ} (hu : Transcendental R (u : A)) :
    evalUnitOfTranscendental hu u =
      (Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)).val :=
  (evalUnitOfTranscendental_unique hu u _ rfl).symm

/-- Post-composing `Algebra.adjoin.evalUnitOfTranscendental hu v` with an `R`-algebra homomorphism
`g : B →ₐ[R] C` equals universal evaluation at `Units.map g v`. -/
@[simp]
theorem comp_evalUnitOfTranscendental {C : Type*} [Semiring C] [Algebra R C]
    {u : Aˣ} (hu : Transcendental R (u : A)) (g : B →ₐ[R] C) (v : Bˣ) :
    g.comp (evalUnitOfTranscendental hu v) =
      evalUnitOfTranscendental hu (Units.map (g : B →* C) v) :=
  evalUnitOfTranscendental_unique hu _ _ (by simp)

/-- Naturality of `Algebra.adjoin.algHomUnitEquivOfTranscendental` under post-composition by an
`R`-algebra homomorphism `g : B →ₐ[R] C`. -/
@[simp]
theorem algHomUnitEquivOfTranscendental_comp {C : Type*} [Semiring C] [Algebra R C]
    {u : Aˣ} (hu : Transcendental R (u : A)) (g : B →ₐ[R] C)
    (φ : ↥(Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)) →ₐ[R] B) :
    algHomUnitEquivOfTranscendental hu (g.comp φ) =
      Units.map (g : B →* C) (algHomUnitEquivOfTranscendental hu φ) := by
  ext
  simp

end UniversalEval

end Algebra.adjoin

namespace Transcendental

section DomainAndUFD

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- If `R` is an integral domain and `u : Aˣ` is transcendental over `R` in an associative ring
`R`-algebra `A` (not assumed commutative or domain-valued), then
`↥(Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)})` is an integral domain. -/
theorem isDomain_adjoin_unit_inv [IsDomain R] {u : Aˣ} (hu : Transcendental R (u : A)) :
    IsDomain ↥(Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)) :=
  (LaurentPolynomial.algEquivAdjoinUnitInv R u hu).symm.toRingEquiv.isDomain R[T;T⁻¹]

/-- If `R` is a commutative ring with `UniqueFactorizationMonoid R` and `u : Aˣ` is transcendental
over `R` in an associative ring `R`-algebra `A`, then
`↥(Algebra.adjoin R {(u : A), ((u⁻¹ : Aˣ) : A)})` is a `UniqueFactorizationMonoid`. -/
theorem uniqueFactorizationMonoid_adjoin_unit_inv [UniqueFactorizationMonoid R] {u : Aˣ}
    (hu : Transcendental R (u : A)) :
    UniqueFactorizationMonoid ↥(Algebra.adjoin R ({(u : A), ((u⁻¹ : Aˣ) : A)} : Set A)) := by
  have hufd : UniqueFactorizationMonoid R[T;T⁻¹] :=
    UniqueFactorizationMonoid.of_isLocalization
      (Submonoid.powers (Polynomial.X : Polynomial R)) R[T;T⁻¹]
  exact (LaurentPolynomial.algEquivAdjoinUnitInv R u hu).toMulEquiv.uniqueFactorizationMonoid hufd

/-- If `R` is a nontrivial commutative ring and `u : Aˣ` is transcendental over `R`, then `u⁻¹`
does not belong to the monogenic subalgebra `Algebra.adjoin R {(u : A)}`. -/
theorem inv_notMem_adjoin_singleton [Nontrivial R] {u : Aˣ} (hu : Transcendental R (u : A)) :
    ((u⁻¹ : Aˣ) : A) ∉ Algebra.adjoin R ({(u : A)} : Set A) := by
  intro hmem
  obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval R (u : A) hmem
  have heq : TauCeti.laurentEval u (Polynomial.toLaurent p) =
      TauCeti.laurentEval (R := R) u (LaurentPolynomial.T (-1)) := by
    rw [LaurentPolynomial.laurentEval_toLaurent_eq_aeval, hp,
      TauCeti.laurentEval_T, zpow_neg_one]
  have hpT : Polynomial.toLaurent p = LaurentPolynomial.T (-1) :=
    LaurentPolynomial.laurentEval_injective_of_transcendental hu heq
  have hcoeff := congrArg (fun f : R[T;T⁻¹] ↦ f.coeff (-1)) hpT
  have h0 : (Polynomial.toLaurent p).coeff (-1) = 0 := by
    rw [← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent]
    simp
  rw [h0, LaurentPolynomial.T_apply, ite_eq_left rfl] at hcoeff
  exact zero_ne_one hcoeff

end DomainAndUFD

end Transcendental

/-! ### 3. Concrete examples -/

namespace LaurentPolynomial

/-- Over any commutative ring `R`, the generic unit `LaurentPolynomial.genericUnit R` in `R[T;T⁻¹]`
is transcendental over `R`. -/
theorem transcendental_genericUnit (R : Type*) [CommRing R] :
    Transcendental R (LaurentPolynomial.genericUnit R : R[T;T⁻¹]) := by
  rw [transcendental_iff_injective, injective_iff_map_eq_zero]
  intro p hp
  have heq : (Polynomial.toLaurentAlg : Polynomial R →ₐ[R] R[T;T⁻¹]) =
      Polynomial.aeval (LaurentPolynomial.genericUnit R : R[T;T⁻¹]) := by
    ext
    simp
  have htoL : Polynomial.toLaurent p = 0 := by
    rw [← Polynomial.toLaurentAlg_apply, heq, hp]
  exact Polynomial.toLaurent_eq_zero.mp htoL

end LaurentPolynomial

namespace Matrix

/-- Concrete unit `diag(T, T)` in the noncommutative `2 × 2` matrix ring
`Matrix (Fin 2) (Fin 2) ℚ[T;T⁻¹]`. -/
noncomputable def diagonalGenericUnit : (Matrix (Fin 2) (Fin 2) ℚ[T;T⁻¹])ˣ :=
  Units.map (Matrix.scalar (Fin 2) : ℚ[T;T⁻¹] →+* Matrix (Fin 2) (Fin 2) ℚ[T;T⁻¹]).toMonoidHom
    (LaurentPolynomial.genericUnit ℚ)

/-- Definitional unfolding of `Matrix.diagonalGenericUnit` as the scalar matrix image of
`LaurentPolynomial.genericUnit ℚ`. -/
theorem diagonalGenericUnit_def :
    diagonalGenericUnit =
      Units.map (Matrix.scalar (Fin 2) : ℚ[T;T⁻¹] →+* Matrix (Fin 2) (Fin 2) ℚ[T;T⁻¹]).toMonoidHom
        (LaurentPolynomial.genericUnit ℚ) := by
  rfl

/-- The underlying matrix of `Matrix.diagonalGenericUnit` is `diag(T, T)`. -/
@[simp, grind =]
theorem coe_diagonalGenericUnit :
    (diagonalGenericUnit : Matrix (Fin 2) (Fin 2) ℚ[T;T⁻¹]) =
      Matrix.diagonal fun _ : Fin 2 ↦ LaurentPolynomial.T 1 := by
  simp [diagonalGenericUnit]

/-- The inverse of `Matrix.diagonalGenericUnit` has matrix `diag(T⁻¹, T⁻¹)`. -/
@[grind =]
theorem coe_diagonalGenericUnit_inv :
    ((diagonalGenericUnit⁻¹ : (Matrix (Fin 2) (Fin 2) ℚ[T;T⁻¹])ˣ) :
        Matrix (Fin 2) (Fin 2) ℚ[T;T⁻¹]) =
      Matrix.diagonal fun _ : Fin 2 ↦ LaurentPolynomial.T (-1) := by
  rw [diagonalGenericUnit, ← map_inv]
  simp

/-- `Matrix.diagonalGenericUnit` is transcendental over `ℚ` inside the noncommutative algebra
`Matrix (Fin 2) (Fin 2) ℚ[T;T⁻¹]`, so its generated unit-inverse subalgebra is a nontrivial
commutative unique factorization domain with `diagonalGenericUnit⁻¹ ∉ ℚ[diagonalGenericUnit]`. -/
theorem transcendental_diagonalGenericUnit :
    Transcendental ℚ (diagonalGenericUnit : Matrix (Fin 2) (Fin 2) ℚ[T;T⁻¹]) := by
  rw [transcendental_iff_injective, injective_iff_map_eq_zero]
  intro p hp
  let scAlg : ℚ[T;T⁻¹] →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ[T;T⁻¹] :=
    (Matrix.diagonalAlgHom ℚ (n := Fin 2) (α := ℚ[T;T⁻¹])).comp
      (Pi.constAlgHom ℚ (Fin 2) ℚ[T;T⁻¹])
  have hd : scAlg (LaurentPolynomial.T 1) =
      (diagonalGenericUnit : Matrix (Fin 2) (Fin 2) ℚ[T;T⁻¹]) := by
    simp [scAlg]
  have hmap : scAlg (Polynomial.aeval (LaurentPolynomial.T 1 : ℚ[T;T⁻¹]) p) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, hd, hp]
  have hhom : Polynomial.aeval (LaurentPolynomial.T 1 : ℚ[T;T⁻¹]) p = 0 := by
    simpa [scAlg] using congrArg (fun M ↦ M 0 0) hmap
  exact (transcendental_iff_injective.mp (LaurentPolynomial.transcendental_genericUnit ℚ))
    (by simpa using hhom)

end Matrix

end Transcendental

end
