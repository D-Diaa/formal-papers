module

public import PaperLib.Algebra.PolynomialIdentity.StandardIdentity
public import PaperLib.Algebra.PolynomialIdentity.AmitsurLevitzki
public import PaperLib.Algebra.PolynomialIdentity.Kaplansky

import Mathlib.RingTheory.Flat.Basic

/-!
# Standard Identities, the Amitsur--Levitzki Theorem, and Kaplansky's PI Theorem

This module provides a self-contained `PaperLib.RingTheory.PolynomialIdentity` foundation for
polynomial identity (`PI`) ring theory, uniting the alternating standard polynomial calculus, the
Amitsur--Levitzki matrix identity with staircase minimality, and Kaplansky's structure theorems
for primitive, simple, and division `PI`-algebras over canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers, derived under standard Lean axioms. Concrete `ℤ` and `ℚ` matrix examples
illustrate strict `2n` minimality and Kaplansky's bounds.

## Main definitions

- `standardPolynomial`: the degree-`d` alternating standard polynomial evaluation $S_d$ in an
  associative ring.
- `freeStandardPolynomial`: the universal degree-`d` standard polynomial
  $S_d \in R\langle X_0, \dots, X_{d-1} \rangle$.
- `IsPIAlgebra`, `SatisfiesPolynomial`: canonical predicates for polynomial-identity algebras and
  polynomial satisfaction.

## Main results

- **Standard polynomial calculus**: `isPIAlgebra_iff`, `satisfiesPolynomial_iff`,
  `standardPolynomial_succ`, `standardPolynomial_comp_perm`, `standardPolynomial_eq_zero_of_eq`,
  `standardPolynomial_eq_zero_of_finrank_lt`, `standardPolynomial_even_of_commute`,
  `unop_standardPolynomial_op`, and `exteriorAlgebra_triple_commutator_zero`.
- **Amitsur--Levitzki theorem**: `amitsurLevitzki_matrix_vanishes_twoN`,
  `amitsurLevitzki_matrix_vanishes_of_le`, `amitsurLevitzki_fintype_matrix_vanishes`,
  `amitsurLevitzki_injective_matrix_subalgebra`, `amitsurLevitzki_end_free_module`, and
  `amitsurLevitzki_satisfiesFreePoly`.
- **Strict `2n` minimality**: `standardPolynomial_staircase_nonvanishing`,
  `amitsurLevitzki_minimal_degree`, `amitsurLevitzki_iff_two_mul_le`,
  `multilinear_identity_degree_lower_bound`, and `polynomial_identity_degree_lower_bound`.
- **Kaplansky's structure theorems**: `kaplansky_primitivePI_matrix_divisionRing`,
  `kaplansky_primitivePI_simpleArtinian_finiteCenter`, `kaplansky_primitivePI_of_isPI`,
  `simplePI_finiteCenter_matrix_embedding`, `divisionPI_finiteCenter`, and `end_finsupp_not_isPI`.

## References

- A. S. Amitsur and J. Levitzki, *Minimal Identities for Algebras*, Proc. Amer. Math. Soc. 1
  (1950), 449--463, DOI: 10.1090/s0002-9939-1950-0036751-9.
- I. Kaplansky, *Rings with a polynomial identity*, Bull. Amer. Math. Soc. 54 (1948), 575--580,
  DOI: 10.1090/s0002-9904-1948-09049-8.
- L. H. Rowen, *Polynomial Identities in Ring Theory*, Academic Press, 1980,
  DOI: 10.1016/s0079-8169(08)x6032-5.
- A. Giambruno and M. Zaicev, *Polynomial Identities and Asymptotic Methods*, Mathematical Surveys
  and Monographs, vol. 122, American Mathematical Society, 2005, DOI: 10.1090/surv/122.
- V. Drensky, *Free Algebras and PI-Algebras*, Springer, 2000.
- T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics,
  vol. 131, Springer, 2001, DOI: 10.1007/978-1-4419-8616-0.

## Tags

polynomial identity, standard polynomial, Amitsur--Levitzki theorem, Kaplansky theorem,
matrix algebra, primitive ring
-/

public section

universe u

namespace PaperLib.RingTheory.PolynomialIdentity

open scoped TensorProduct

/-! ### 1. Canonical Carriers, Standard Polynomial API, and Exterior Algebra Identities -/

/-- Transparent alias for the degree-`d` standard alternating polynomial evaluation
$S_d(x_0, \dots, x_{d-1}) = \sum_{\sigma \in \mathfrak{S}_d} \mathrm{sgn}(\sigma)\,
x_{\sigma(0)} \cdots x_{\sigma(d-1)}$ in an associative ring `A`. -/
public abbrev standardPolynomial {A : Type*} [Ring A] (d : ℕ) (x : Fin d → A) : A :=
  Algebra.standardIdentity d x

/-- Transparent alias for the universal degree-`d` standard alternating polynomial
$S_d \in R\langle X_0, \dots, X_{d-1} \rangle$ over a commutative ring `R`. -/
public abbrev freeStandardPolynomial (R : Type*) [CommRing R] (d : ℕ) :
    FreeAlgebra R (Fin d) :=
  FreeAlgebra.standardPoly R d

/-- Transparent alias for the polynomial-identity (`PI`) algebra predicate `Algebra.IsPI`. -/
public abbrev IsPIAlgebra := Algebra.IsPI

/-- Transparent alias for the polynomial-satisfaction predicate `Algebra.SatisfiesPoly`. -/
public abbrev SatisfiesPolynomial := Algebra.SatisfiesPoly

/-- Characterization of `IsPIAlgebra R A` via existence of a unit-coefficient identity in
`FreeAlgebra R ℕ`. -/
theorem isPIAlgebra_iff {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] :
    IsPIAlgebra R A ↔ ∃ f : FreeAlgebra R ℕ, f.HasUnitWordCoeff ∧ SatisfiesPolynomial R A f :=
  Algebra.isPI_iff

/-- Over a field `K`, `IsPIAlgebra K A` holds if and only if `A` satisfies a nonzero polynomial in
`FreeAlgebra K ℕ`. -/
theorem isPIAlgebra_iff_exists_ne_zero {K A : Type*} [Field K] [Semiring A] [Algebra K A] :
    IsPIAlgebra K A ↔ ∃ f : FreeAlgebra K ℕ, f ≠ 0 ∧ SatisfiesPolynomial K A f :=
  Algebra.isPI_iff_exists_ne_zero

/-- Definitional expansion of `SatisfiesPolynomial`. -/
theorem satisfiesPolynomial_def {R X A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (f : FreeAlgebra R X) :
    SatisfiesPolynomial R A f = ∀ v : X → A, FreeAlgebra.lift R v f = 0 :=
  rfl

/-- Equivalence characterizing `SatisfiesPolynomial` as universal vanishing under
`FreeAlgebra.lift`. -/
theorem satisfiesPolynomial_iff {R X A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {f : FreeAlgebra R X} :
    SatisfiesPolynomial R A f ↔ ∀ v : X → A, FreeAlgebra.lift R v f = 0 :=
  Algebra.satisfiesPoly_iff

/-- Definitional expansion of `freeStandardPolynomial`. -/
theorem freeStandardPolynomial_def (R : Type*) [CommRing R] (d : ℕ) :
    freeStandardPolynomial R d =
      ∑ σ : Equiv.Perm (Fin d),
        Equiv.Perm.sign σ • (List.ofFn fun i : Fin d ↦ FreeAlgebra.ι R (σ i)).prod :=
  FreeAlgebra.standardPoly_def R d

/-- The degree-`0` universal standard polynomial equals `1`. -/
theorem freeStandardPolynomial_zero (R : Type*) [CommRing R] :
    freeStandardPolynomial R 0 = 1 := by
  simp [freeStandardPolynomial_def]

/-- The degree-`1` universal standard polynomial equals the generator `FreeAlgebra.ι R 0`. -/
theorem freeStandardPolynomial_one (R : Type*) [CommRing R] :
    freeStandardPolynomial R 1 = FreeAlgebra.ι R 0 := by
  simp [freeStandardPolynomial_def]

/-- The degree-`2` universal standard polynomial equals the commutator polynomial
`FreeAlgebra.commutatorPoly R`. -/
theorem freeStandardPolynomial_two (R : Type*) [CommRing R] :
    freeStandardPolynomial R 2 = FreeAlgebra.commutatorPoly R := by
  rw [freeStandardPolynomial_def, FreeAlgebra.commutatorPoly_def]
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : σ 0 = 0
    · left; ext i; fin_cases i
      · simp [h0]
      · have hne : σ 1 ≠ 0 := by simpa [h0] using σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        have h1 : (σ 1).1 = 1 := by
          have : (σ 1).1 ≠ 0 := fun h ↦ hne (Fin.ext h)
          omega
        simpa using h1
    · right; ext i; fin_cases i
      · have h0' : (σ 0).1 = 1 := by
          have : (σ 0).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
          omega
        simpa using h0'
      · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        have h0' : (σ 0).1 = 1 := by
          have : (σ 0).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
          omega
        have h1' : (σ 1).1 = 0 := by
          have : (σ 1).1 ≠ 1 := fun h ↦ hne (Fin.ext (by omega))
          omega
        simpa using h1'
  rw [hcard, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  simp [List.ofFn_succ, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
    sub_eq_add_neg, mul_one]

/-- Every universal standard polynomial `freeStandardPolynomial R d` has a unit word coefficient. -/
theorem freeStandardPolynomial_hasUnitWordCoeff (R : Type*) [CommRing R] (d : ℕ) :
    (freeStandardPolynomial R d).HasUnitWordCoeff :=
  PaperLib.FreeAlgebra.hasUnitWordCoeff_standardPoly R d

/-- Lifting `freeStandardPolynomial R d` along `x : Fin d → A` evaluates to
`standardPolynomial d x`. -/
theorem freeStandardPolynomial_lift {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (d : ℕ) (x : Fin d → A) :
    FreeAlgebra.lift R x (freeStandardPolynomial R d) = standardPolynomial d x :=
  FreeAlgebra.lift_standardPoly R d x

/-- Definitional expansion of `standardPolynomial`. -/
theorem standardPolynomial_def {A : Type*} [Ring A] (d : ℕ) (x : Fin d → A) :
    standardPolynomial d x =
      ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • (List.ofFn fun i : Fin d ↦ x (σ i)).prod :=
  Algebra.standardIdentity_def d x

/-- The degree-`0` standard polynomial evaluates to `1` on the empty tuple. -/
theorem standardPolynomial_zero {A : Type*} [Ring A] (x : Fin 0 → A) :
    standardPolynomial 0 x = 1 :=
  Algebra.standardIdentity_zero x

/-- The degree-`1` standard polynomial evaluates to `x 0`. -/
theorem standardPolynomial_one {A : Type*} [Ring A] (x : Fin 1 → A) :
    standardPolynomial 1 x = x 0 :=
  Algebra.standardIdentity_one x

/-- The degree-`2` standard polynomial evaluates to the commutator `x 0 * x 1 - x 1 * x 0`. -/
theorem standardPolynomial_two {A : Type*} [Ring A] (x : Fin 2 → A) :
    standardPolynomial 2 x = x 0 * x 1 - x 1 * x 0 :=
  Algebra.standardIdentity_two x

/-- The degree-`2` standard polynomial equals the additive commutator `⁅x 0, x 1⁆`. -/
theorem standardPolynomial_two_eq_lie {A : Type*} [Ring A] (x : Fin 2 → A) :
    standardPolynomial 2 x = ⁅x 0, x 1⁆ :=
  Algebra.standardIdentity_two_eq_lie x

/-- First-factor Laplace expansion for `standardPolynomial`. -/
theorem standardPolynomial_succ {A : Type*} [Ring A] (d : ℕ) (x : Fin (d + 1) → A) :
    standardPolynomial (d + 1) x =
      ∑ k : Fin (d + 1), (-1 : ℤ) ^ (k : ℕ) • (x k * standardPolynomial d (k.removeNth x)) :=
  Algebra.standardIdentity_succ d x

/-- Ring homomorphisms preserve `standardPolynomial`. -/
theorem ringHom_map_standardPolynomial {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (d : ℕ)
    (x : Fin d → A) :
    f (standardPolynomial d x) = standardPolynomial d (f ∘ x) :=
  f.map_standardIdentity d x

/-- Algebra homomorphisms preserve `standardPolynomial`. -/
theorem algHom_map_standardPolynomial {R A B : Type*} [CommSemiring R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (d : ℕ) (x : Fin d → A) :
    f (standardPolynomial d x) = standardPolynomial d (f ∘ x) :=
  f.map_standardIdentity d x

/-- Permutation skew-symmetry of `standardPolynomial`. -/
theorem standardPolynomial_comp_perm {A : Type*} [Ring A] {d : ℕ} (τ : Equiv.Perm (Fin d))
    (x : Fin d → A) :
    standardPolynomial d (x ∘ τ) = Equiv.Perm.sign τ • standardPolynomial d x :=
  Algebra.standardIdentity_comp_perm τ x

/-- Characteristic-free alternation: repeating two distinct coordinates forces `standardPolynomial`
to vanish. -/
theorem standardPolynomial_eq_zero_of_eq {A : Type*} [Ring A] {d : ℕ} {x : Fin d → A}
    {i j : Fin d} (hij : i ≠ j) (h : x i = x j) :
    standardPolynomial d x = 0 :=
  Algebra.standardIdentity_eq_zero_of_eq hij h

/-- Any non-injective tuple causes `standardPolynomial` to vanish. -/
theorem standardPolynomial_eq_zero_of_not_injective {A : Type*} [Ring A] {d : ℕ} {x : Fin d → A}
    (h : ¬ Function.Injective x) :
    standardPolynomial d x = 0 :=
  Algebra.standardIdentity_eq_zero_of_not_injective h

/-- Any finite free `R`-algebra of rank strictly less than `d` satisfies `S_d = 0`. -/
theorem standardPolynomial_eq_zero_of_finrank_lt (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Module.Free R A] [Module.Finite R A] {d : ℕ} (hd : Module.finrank R A < d)
    (x : Fin d → A) :
    standardPolynomial d x = 0 :=
  Algebra.standardIdentity_eq_zero_of_finrank_lt R hd x

/-- Even-degree `standardPolynomial` vanishes whenever one entry commutes with all entries of the
tuple. -/
theorem standardPolynomial_even_of_commute {A : Type*} [Ring A] {d : ℕ} (hd : Even d)
    {x : Fin d → A} (i : Fin d) (hcomm : ∀ j, Commute (x i) (x j)) :
    standardPolynomial d x = 0 :=
  Algebra.standardIdentity_even_of_commute hd i hcomm

/-- Even-degree `standardPolynomial` vanishes whenever one entry lies in the center of `A`. -/
theorem standardPolynomial_even_of_mem_center {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] {d : ℕ} (hd : Even d) {x : Fin d → A} {i : Fin d}
    (hi : x i ∈ Subalgebra.center R A) :
    standardPolynomial d x = 0 :=
  Algebra.standardIdentity_even_of_mem_center hd hi

/-- Upward degree monotonicity: vanishing of `S_d` on `A` implies vanishing of `S_m` for every
`m ≥ d`. -/
theorem standardPolynomial_eq_zero_of_le {A : Type*} [Ring A] {d m : ℕ} (hdm : d ≤ m)
    (h : ∀ y : Fin d → A, standardPolynomial d y = 0) (x : Fin m → A) :
    standardPolynomial m x = 0 :=
  Algebra.standardIdentity_eq_zero_of_le hdm h x

/-- Opposite-ring parity for `standardPolynomial`. -/
@[scoped simp]
theorem unop_standardPolynomial_op {A : Type*} [Ring A] (d : ℕ) (x : Fin d → A) :
    MulOpposite.unop (standardPolynomial d (MulOpposite.op ∘ x)) =
      (-1 : ℤ) ^ (d * (d - 1) / 2) • standardPolynomial d x :=
  Algebra.unop_standardIdentity_op d x

/-- Evaluating `standardPolynomial d` (`1 ≤ d`) on the zero tuple gives `0`. -/
theorem standardPolynomial_zero_tuple {A : Type*} [Ring A] {d : ℕ} (hd : 1 ≤ d) :
    standardPolynomial d (0 : Fin d → A) = 0 := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hupd : (0 : Fin d → A) = Function.update (0 : Fin d → A) i₀ 0 := by
    ext i; simp
  rw [hupd]
  exact Algebra.standardIdentity_update_zero (0 : Fin d → A) i₀

/-- Evaluating `standardPolynomial d` (`2 ≤ d`) on any constant tuple gives `0`. -/
theorem standardPolynomial_const {A : Type*} [Ring A] {d : ℕ} (hd : 2 ≤ d) (a : A) :
    standardPolynomial d (fun _ : Fin d ↦ a) = 0 :=
  standardPolynomial_eq_zero_of_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff]) rfl

/-- Every commutative ring satisfies `S_d = 0` for all `d ≥ 2`. -/
theorem standardPolynomial_eq_zero_of_commRing {R : Type*} [CommRing R] {d : ℕ} (hd : 2 ≤ d)
    (x : Fin d → R) :
    standardPolynomial d x = 0 :=
  Algebra.standardIdentity_eq_zero_of_commRing hd x

/-- In any exterior algebra `ExteriorAlgebra R M`, products of two degree-one generators lie in the
center. -/
theorem exteriorAlgebra_ι_mul_ι_mem_center {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (m₁ m₂ : M) :
    ExteriorAlgebra.ι R m₁ * ExteriorAlgebra.ι R m₂ ∈
      Subalgebra.center R (ExteriorAlgebra R M) :=
  ExteriorAlgebra.ι_mul_ι_mem_center m₁ m₂

/-- Every additive commutator in `ExteriorAlgebra R M` lies in the center. -/
theorem exteriorAlgebra_lie_mem_center {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : ExteriorAlgebra R M) :
    ⁅x, y⁆ ∈ Subalgebra.center R (ExteriorAlgebra R M) :=
  ExteriorAlgebra.lie_mem_center x y

/-- **Krakowski--Regev triple-commutator identity**: `⁅⁅x, y⁆, z⁆ = 0` holds identically in
every exterior algebra `ExteriorAlgebra R M`. -/
theorem exteriorAlgebra_triple_commutator_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (x y z : ExteriorAlgebra R M) :
    ⁅⁅x, y⁆, z⁆ = 0 :=
  ExteriorAlgebra.lie_lie_eq_zero x y z

/-- Evaluating `standardPolynomial d` on the standard basis generators of
`ExteriorAlgebra R (Fin d → R)` multiplies their ordered product by `d!`. -/
theorem exteriorAlgebra_standardPolynomial_ι_single (R : Type*) [CommRing R] (d : ℕ) :
    standardPolynomial d (fun i : Fin d ↦ ExteriorAlgebra.ι R (Pi.single i (1 : R))) =
      (d.factorial : R) •
        (List.ofFn fun i : Fin d ↦ ExteriorAlgebra.ι R (Pi.single i (1 : R))).prod :=
  ExteriorAlgebra.standardIdentity_ι_single d

/-- In characteristic zero, the infinite-rank exterior algebra `ExteriorAlgebra R (ℕ →₀ R)` fails
to satisfy `S_d = 0` for every degree `d`, despite satisfying `⁅⁅x, y⁆, z⁆ = 0`. -/
theorem exteriorAlgebra_exists_standardPolynomial_ne_zero (R : Type*) [CommRing R] [CharZero R]
    (d : ℕ) :
    ∃ x : Fin d → ExteriorAlgebra R (ℕ →₀ R), standardPolynomial d x ≠ 0 :=
  ExteriorAlgebra.exists_standardIdentity_ne_zero d

/-! ### 2. The Amitsur--Levitzki Theorem and Matrix Subalgebra Corollaries -/

/-- **Amitsur--Levitzki theorem**: for every commutative ring `R` and every `n : ℕ`,
`Matrix (Fin n) (Fin n) R` satisfies the standard alternating identity `S_{2n} = 0`. -/
theorem amitsurLevitzki_matrix_vanishes_twoN (R : Type*) [CommRing R] (n : ℕ)
    (M : Fin (2 * n) → Matrix (Fin n) (Fin n) R) :
    standardPolynomial (2 * n) M = 0 :=
  PaperLib.Matrix.standardIdentity_two_mul R n M

/-- Upward monotonicity of Amitsur--Levitzki: `Matrix (Fin n) (Fin n) R` satisfies `S_m = 0` for
every `m ≥ 2 * n`. -/
theorem amitsurLevitzki_matrix_vanishes_of_le (R : Type*) [CommRing R] {n m : ℕ} (hm : 2 * n ≤ m)
    (M : Fin m → Matrix (Fin n) (Fin n) R) :
    standardPolynomial m M = 0 :=
  PaperLib.Matrix.standardIdentity_eq_zero_of_two_mul_le R hm M

/-- **Amitsur--Levitzki theorem for finite index types**: `Matrix ι ι R` satisfies
`S_{2 * card ι} = 0` for any `[Fintype ι] [DecidableEq ι]`. -/
theorem amitsurLevitzki_fintype_matrix_vanishes (R : Type*) {ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (M : Fin (2 * Fintype.card ι) → Matrix ι ι R) :
    standardPolynomial (2 * Fintype.card ι) M = 0 :=
  PaperLib.Matrix.standardIdentity_two_mul_of_fintype R M

/-- `Matrix (Fin n) (Fin n) R` satisfies the universal standard polynomial
`freeStandardPolynomial R (2 * n)`. -/
theorem amitsurLevitzki_satisfiesFreePoly (R : Type*) [CommRing R] (n : ℕ) :
    SatisfiesPolynomial R (Matrix (Fin n) (Fin n) R) (freeStandardPolynomial R (2 * n)) :=
  PaperLib.Matrix.satisfiesPoly_standardPoly_two_mul R n

/-- Every matrix ring `Matrix (Fin n) (Fin n) R` over a commutative ring `R` is a `PI`-algebra. -/
theorem amitsurLevitzki_matrix_isPI (R : Type*) [CommRing R] (n : ℕ) :
    IsPIAlgebra R (Matrix (Fin n) (Fin n) R) :=
  PaperLib.Matrix.instIsPI R n

/-- Any ring admitting an injective ring homomorphism into `Matrix (Fin n) (Fin n) S` over a
commutative ring `S` satisfies `S_{2n} = 0`. -/
theorem amitsurLevitzki_ringHom_injective_matrix {S A : Type*} [CommRing S] [Ring A] {n : ℕ}
    (φ : A →+* Matrix (Fin n) (Fin n) S) (hφ : Function.Injective φ) (x : Fin (2 * n) → A) :
    standardPolynomial (2 * n) x = 0 := by
  apply hφ
  rw [map_zero, ringHom_map_standardPolynomial]
  exact amitsurLevitzki_matrix_vanishes_twoN S n (φ ∘ x)

/-- Any `R`-algebra admitting an injective `R`-algebra homomorphism into `Matrix (Fin n) (Fin n) S`
for a commutative `R`-algebra `S` satisfies `S_{2n} = 0`, satisfies
`freeStandardPolynomial R (2 * n)`, and is a `PI`-algebra over `R`. -/
theorem amitsurLevitzki_injective_matrix_subalgebra {R S A : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Ring A] [Algebra R A] {n : ℕ} (φ : A →ₐ[R] Matrix (Fin n) (Fin n) S)
    (hφ : Function.Injective φ) :
    (∀ x : Fin (2 * n) → A, standardPolynomial (2 * n) x = 0) ∧
      SatisfiesPolynomial R A (freeStandardPolynomial R (2 * n)) ∧
      IsPIAlgebra R A :=
  ⟨PaperLib.Algebra.standardIdentity_two_mul_of_injective_matrix φ hφ,
   PaperLib.Algebra.satisfiesPoly_standardPoly_two_mul_of_injective_matrix φ hφ,
   PaperLib.Algebra.isPI_of_injective_matrix φ hφ⟩

/-- Every `R`-subalgebra of `Matrix (Fin n) (Fin n) S` satisfies `S_{2n} = 0` and is `PI`. -/
theorem amitsurLevitzki_subalgebra_matrix {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (T : Subalgebra R (Matrix (Fin n) (Fin n) S)) :
    (∀ x : Fin (2 * n) → T, standardPolynomial (2 * n) x = 0) ∧
      SatisfiesPolynomial R T (freeStandardPolynomial R (2 * n)) ∧
      IsPIAlgebra R T :=
  amitsurLevitzki_injective_matrix_subalgebra T.val Subtype.val_injective

/-- The endomorphism algebra `Module.End R M` of any finite free `R`-module of rank `n` satisfies
`S_{2n} = 0`, satisfies `freeStandardPolynomial R (2 * n)`, and is a `PI`-algebra. -/
theorem amitsurLevitzki_end_free_module {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] :
    (∀ x : Fin (2 * Module.finrank R M) → Module.End R M,
      standardPolynomial (2 * Module.finrank R M) x = 0) ∧
      SatisfiesPolynomial R (Module.End R M)
        (freeStandardPolynomial R (2 * Module.finrank R M)) ∧
      IsPIAlgebra R (Module.End R M) := by
  refine ⟨PaperLib.Module.End.standardIdentity_two_mul_of_free, fun x ↦ ?_,
    PaperLib.Module.End.isPI_of_free⟩
  rw [freeStandardPolynomial_lift]
  exact PaperLib.Module.End.standardIdentity_two_mul_of_free x

/-! ### 3. Staircase Lower Bounds and Strict Minimality of `2n` -/

/-- Exact staircase evaluation: for `1 ≤ d < 2 * n`,
`standardPolynomial d (Matrix.staircaseSeq R hd)` equals $E_{0, \lfloor d/2 \rfloor}$. -/
theorem standardPolynomial_staircaseSeq (R : Type*) [Ring R] {n d : ℕ} (hd₁ : 1 ≤ d)
    (hd : d < 2 * n) :
    standardPolynomial d (Matrix.staircaseSeq R hd) =
      Matrix.single ⟨0, by omega⟩ ⟨d / 2, by omega⟩ 1 :=
  Matrix.standardIdentity_staircaseSeq R hd₁ hd

/-- **Staircase nonvanishing**: over any nontrivial ring `R`, for `1 ≤ d < 2 * n`, evaluating
`standardPolynomial d` on `Matrix.staircaseSeq R hd` produces $E_{0, \lfloor d/2 \rfloor}$ and is
nonzero. -/
theorem standardPolynomial_staircase_nonvanishing (R : Type*) [Ring R] [Nontrivial R] {n d : ℕ}
    (hd₁ : 1 ≤ d) (hd : d < 2 * n) :
    standardPolynomial d (Matrix.staircaseSeq R hd) =
        Matrix.single ⟨0, by omega⟩ ⟨d / 2, by omega⟩ 1 ∧
      standardPolynomial d (Matrix.staircaseSeq R hd) ≠ 0 := by
  refine ⟨standardPolynomial_staircaseSeq R hd₁ hd, fun hzero ↦ ?_⟩
  rw [standardPolynomial_staircaseSeq R hd₁ hd] at hzero
  have hentry := congrArg (fun A : Matrix (Fin n) (Fin n) R ↦
    A ⟨0, by omega⟩ ⟨d / 2, by omega⟩) hzero
  simp only [Matrix.single_apply_same, Matrix.zero_apply] at hentry
  exact one_ne_zero hentry

/-- Over any nontrivial ring `R`, `Matrix (Fin n) (Fin n) R` does not satisfy `S_d = 0` for any
`1 ≤ d < 2 * n`. -/
theorem exists_standardPolynomial_ne_zero_of_lt_two_mul (R : Type*) [Ring R] [Nontrivial R]
    {n d : ℕ} (hd₁ : 1 ≤ d) (hd : d < 2 * n) :
    ∃ M : Fin d → Matrix (Fin n) (Fin n) R, standardPolynomial d M ≠ 0 :=
  ⟨Matrix.staircaseSeq R hd, (standardPolynomial_staircase_nonvanishing R hd₁ hd).2⟩

/-- **Exact degree threshold** for standard identities on matrices: over a nontrivial commutative
ring `R`, `Matrix (Fin n) (Fin n) R` satisfies `S_d = 0` (`1 ≤ d`) if and only if `2 * n ≤ d`. -/
theorem amitsurLevitzki_iff_two_mul_le (R : Type*) [CommRing R] [Nontrivial R] {n d : ℕ}
    (hd : 1 ≤ d) :
    (∀ M : Fin d → Matrix (Fin n) (Fin n) R, standardPolynomial d M = 0) ↔ 2 * n ≤ d :=
  PaperLib.Matrix.forall_standardIdentity_eq_zero_iff_two_mul_le R hd

/-- Equivalence between `SatisfiesPolynomial` for `freeStandardPolynomial R d` on
`Matrix (Fin n) (Fin n) R` and `2 * n ≤ d` (`1 ≤ d`). -/
theorem satisfiesFreePoly_iff_two_mul_le (R : Type*) [CommRing R] [Nontrivial R] {n d : ℕ}
    (hd : 1 ≤ d) :
    SatisfiesPolynomial R (Matrix (Fin n) (Fin n) R) (freeStandardPolynomial R d) ↔ 2 * n ≤ d :=
  PaperLib.Matrix.satisfiesPoly_standardPoly_iff_two_mul_le R hd

/-- **Strict minimality of `2n`**: over a nontrivial commutative ring `R` and for `n ≥ 1`, `2 * n`
is the least positive degree `d` such that `Matrix (Fin n) (Fin n) R` satisfies
`freeStandardPolynomial R d`. -/
theorem amitsurLevitzki_minimal_degree (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 1 ≤ n) :
    IsLeast
      {d : ℕ | 1 ≤ d ∧
        SatisfiesPolynomial R (Matrix (Fin n) (Fin n) R) (freeStandardPolynomial R d)}
      (2 * n) :=
  PaperLib.Matrix.isLeast_standardPoly_degree R hn

/-- `2 * n` is the least positive integer `d` such that `standardPolynomial d` vanishes identically
on `Matrix (Fin n) (Fin n) R` (`1 ≤ n`, `[Nontrivial R]`). -/
theorem amitsurLevitzki_minimal_standard_degree (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 1 ≤ n) :
    IsLeast
      {d : ℕ | 1 ≤ d ∧ ∀ M : Fin d → Matrix (Fin n) (Fin n) R, standardPolynomial d M = 0}
      (2 * n) := by
  refine ⟨⟨by omega, amitsurLevitzki_matrix_vanishes_twoN R n⟩, ?_⟩
  rintro d ⟨hd₁, hvan⟩
  exact (amitsurLevitzki_iff_two_mul_le R hd₁).mp hvan

/-- **Multilinear identity degree lower bound**: any multilinear polynomial
`FreeAlgebra.multilinearPoly R c` of degree `d ≥ 1` with at least one nonzero coefficient
satisfied by `Matrix (Fin n) (Fin n) R` must have `2 * n ≤ d`. -/
theorem multilinear_identity_degree_lower_bound {R : Type*} [CommSemiring R] {n d : ℕ}
    (hd₁ : 1 ≤ d) {c : Equiv.Perm (Fin d) → R}
    (hsat : SatisfiesPolynomial R (Matrix (Fin n) (Fin n) R) (FreeAlgebra.multilinearPoly R c))
    (hc : ∃ τ : Equiv.Perm (Fin d), c τ ≠ 0) :
    2 * n ≤ d := by
  obtain ⟨τ, hτ⟩ := hc
  by_contra hlt
  push Not at hlt
  have hzero := Matrix.multilinear_eq_zero_imp_coeff_eq_zero hd₁ hlt
    (fun M ↦ by simpa [FreeAlgebra.lift_multilinearPoly] using hsat M) τ
  exact hτ hzero

/-- **General polynomial identity degree lower bound**: over any field `K` and for `1 ≤ n`, every
nonzero polynomial `f : FreeAlgebra K X` satisfied by `Matrix (Fin n) (Fin n) K` has total degree
at least `2 * n`. -/
theorem polynomial_identity_degree_lower_bound {K X : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {f : FreeAlgebra K X} (hf : f ≠ 0)
    (hsat : SatisfiesPolynomial K (Matrix (Fin n) (Fin n) K) f) :
    2 * n ≤ f.totalDegree := by
  have _ : Nontrivial (Matrix (Fin n) (Fin n) K) := by
    let i₀ : Fin n := ⟨0, hn⟩
    exact ⟨⟨0, Matrix.single i₀ i₀ 1, fun h ↦ by
      have := congrArg (fun A : Matrix (Fin n) (Fin n) K ↦ A i₀ i₀) h
      simp at this⟩⟩
  obtain ⟨⟨c, hc1, hsat_c⟩, _, hnt⟩ :=
    Algebra.exists_multilinear_satisfiesPoly_of_ne_zero hf le_rfl hsat
  have hm₁ : 1 ≤ f.totalDegree := (hnt inferInstance).1
  exact multilinear_identity_degree_lower_bound hm₁ hsat_c ⟨1, by rw [hc1]; exact one_ne_zero⟩

-- Concrete `3 × 3` minimality example over `ℤ`: `Matrix (Fin 3) (Fin 3) ℤ` satisfies
-- `freeStandardPolynomial ℤ 6` and fails `freeStandardPolynomial ℤ 5`.
example :
    SatisfiesPolynomial ℤ (Matrix (Fin 3) (Fin 3) ℤ) (freeStandardPolynomial ℤ 6) ∧
      ¬ SatisfiesPolynomial ℤ (Matrix (Fin 3) (Fin 3) ℤ) (freeStandardPolynomial ℤ 5) :=
  ⟨PaperLib.Matrix.satisfiesPoly_standardPoly_two_mul ℤ 3,
   fun h ↦ by
     have hle := (PaperLib.Matrix.satisfiesPoly_standardPoly_iff_two_mul_le
       ℤ (n := 3) (d := 5) (by decide)).mp h
     omega⟩

/-! ### 4. Kaplansky's Structure Theorems for Primitive, Simple, and Division PI-Algebras -/

private noncomputable def centerOfFieldRingHom {K A : Type*} [Field K] [Ring A] [Algebra K A] :
    K →+* Subring.center A where
  toFun k := ⟨algebraMap K A k, Subring.mem_center_iff.mpr fun a ↦ (Algebra.commutes k a).symm⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private theorem centerMap_ne_zero {K X A : Type*} [Field K] [Ring A] [Algebra K A] [Nontrivial A]
    {f : FreeAlgebra K X} (hf : f ≠ 0) :
    FreeAlgebra.mapRingHom (centerOfFieldRingHom (K := K) (A := A)) f ≠ 0 := by
  intro hzero
  apply hf
  rw [FreeAlgebra.ext_iff]
  intro w
  have hw : FreeAlgebra.wordCoeff
      (FreeAlgebra.mapRingHom (centerOfFieldRingHom (K := K) (A := A)) f) w = 0 := by
    rw [hzero, FreeAlgebra.wordCoeff_zero]
  rw [FreeAlgebra.wordCoeff_mapRingHom, ← map_zero (centerOfFieldRingHom (K := K) (A := A))] at hw
  simpa using (centerOfFieldRingHom (K := K) (A := A)).injective hw

private theorem centerMap_totalDegree_le {K X A : Type*} [Field K] [Ring A] [Algebra K A]
    {f : FreeAlgebra K X} {deg : ℕ} (hd : f.totalDegree ≤ deg) :
    (FreeAlgebra.mapRingHom (centerOfFieldRingHom (K := K) (A := A)) f).totalDegree ≤ deg := by
  rw [FreeAlgebra.totalDegree_le_iff]
  intro w hw
  rw [FreeAlgebra.wordCoeff_mapRingHom] at hw
  have hfw : FreeAlgebra.wordCoeff f w ≠ 0 := fun h0 ↦ hw (by rw [h0, map_zero])
  exact FreeAlgebra.totalDegree_le_iff.mp hd w hfw

private theorem lift_centerMap_eq {K X A : Type*} [Field K] [Ring A] [Algebra K A]
    (v : X → A) (f : FreeAlgebra K X) :
    FreeAlgebra.lift (Subring.center A) v
        (FreeAlgebra.mapRingHom (centerOfFieldRingHom (K := K) (A := A)) f) =
      FreeAlgebra.lift K v f := by
  induction f using FreeAlgebra.induction with
  | grade0 k =>
    rw [FreeAlgebra.mapRingHom_algebraMap, AlgHom.commutes, AlgHom.commutes]; rfl
  | grade1 x =>
    rw [FreeAlgebra.mapRingHom_ι]; simp
  | mul a b iha ihb =>
    rw [map_mul, map_mul, map_mul, iha, ihb]
  | add a b iha ihb =>
    rw [map_add, map_add, map_add, iha, ihb]

private theorem centerMap_satisfiesPoly {K X A : Type*} [Field K] [Ring A] [Algebra K A]
    {f : FreeAlgebra K X} (hsat : SatisfiesPolynomial K A f) :
    SatisfiesPolynomial (Subring.center A) A
      (FreeAlgebra.mapRingHom (centerOfFieldRingHom (K := K) (A := A)) f) := fun v ↦ by
  rw [lift_centerMap_eq, hsat v]

private noncomputable def embeddingFromSplitting {Z A F : Type*} [Field Z] [Ring A]
    [Algebra Z A] [Field F] [Algebra Z F] {m : ℕ}
    (eSplit : F ⊗[Z] A ≃ₐ[F] Matrix (Fin m) (Fin m) F) :
    {φ : A →ₐ[Z] Matrix (Fin m) (Fin m) F // Function.Injective φ} :=
  ⟨(eSplit.toAlgHom.restrictScalars Z).comp Algebra.TensorProduct.includeRight,
    eSplit.injective.comp
      (Algebra.TensorProduct.includeRight_injective (algebraMap Z F).injective)⟩

private noncomputable def restrictEmbeddingToField {K Z A F : Type*} [Field K]
    [Field Z] [Ring A] [Algebra K A] [Algebra Z A] [Field F] [Algebra Z F]
    (ιKZ : K →+* Z) (hZA : ∀ k : K, algebraMap Z A (ιKZ k) = algebraMap K A k)
    {m : ℕ} (φZ : A →ₐ[Z] Matrix (Fin m) (Fin m) F) (hφZ : Function.Injective φZ) :
    let _ : Algebra K F := ((algebraMap Z F).comp ιKZ).toAlgebra
    {φ : A →ₐ[K] Matrix (Fin m) (Fin m) F // Function.Injective φ} :=
  let _ : Algebra K F := ((algebraMap Z F).comp ιKZ).toAlgebra
  ⟨{ toRingHom := φZ.toRingHom
     commutes' := fun k ↦ by
       change φZ (algebraMap K A k) =
         algebraMap F (Matrix (Fin m) (Fin m) F) (algebraMap Z F (ιKZ k))
       rw [← hZA k, φZ.commutes]
       ext i j
       simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply] },
   hφZ⟩

/-- **Kaplansky's theorem (Wedderburn matrix-over-division-ring form)**: every left primitive
`K`-algebra satisfying a nonzero polynomial identity of total degree `≤ deg` is simple Artinian and
`K`-isomorphic to `Matrix (Fin m) (Fin m) D` for a division `K`-algebra `D` with `1 ≤ m` and
`2 * m ≤ deg`. -/
theorem kaplansky_primitivePI_matrix_divisionRing {K X : Type*} {A : Type u} [Field K] [Ring A]
    [Algebra K A] [IsLeftPrimitiveRing A] {deg : ℕ} {f : FreeAlgebra K X} (hf : f ≠ 0)
    (hd : f.totalDegree ≤ deg) (hsat : SatisfiesPolynomial K A f) :
    IsSimpleRing A ∧ IsArtinianRing A ∧
      ∃ (m : ℕ) (D : Type u) (_ : DivisionRing D) (_ : Algebra K D),
        1 ≤ m ∧ 2 * m ≤ deg ∧ Nonempty (A ≃ₐ[K] Matrix (Fin m) (Fin m) D) :=
  IsLeftPrimitiveRing.exists_algEquiv_matrix_divisionRing_of_satisfiesPoly hf hd hsat

/-- **Kaplansky's structure theorem for primitive `PI`-algebras**: any left primitive `K`-algebra
`A` satisfying a nonzero polynomial identity `f : FreeAlgebra K X` of total degree `≤ deg` is simple
Artinian, has center `Z = Subring.center A` a field, is finite-dimensional over `Z` of square
dimension `m ^ 2` with `1 ≤ m` and `2 * m ≤ deg`, splits over an algebraically closed extension
`F` of `Z` (`F ⊗[Z] A ≃ₐ[F] Matrix (Fin m) (Fin m) F`), and embeds `K`-algebraically into
`Matrix (Fin m) (Fin m) F`. -/
theorem kaplansky_primitivePI_simpleArtinian_finiteCenter {K X : Type*} {A : Type u} [Field K]
    [Ring A] [Algebra K A] [IsLeftPrimitiveRing A] {deg : ℕ} {f : FreeAlgebra K X}
    (hf : f ≠ 0) (hd : f.totalDegree ≤ deg) (hsat : SatisfiesPolynomial K A f) :
    IsSimpleRing A ∧
      IsArtinianRing A ∧
      IsField (Subring.center A) ∧
      Module.Finite (Subring.center A) A ∧
      ∃ (m : ℕ) (F : Type u) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra K F)
        (_ : Algebra (Subring.center A) F) (φ : A →ₐ[K] Matrix (Fin m) (Fin m) F),
        1 ≤ m ∧
        2 * m ≤ deg ∧
        Module.finrank (Subring.center A) A = m ^ 2 ∧
        Function.Injective φ ∧
        Nonempty (F ⊗[Subring.center A] A ≃ₐ[F] Matrix (Fin m) (Fin m) F) := by
  obtain ⟨hSimple, hArt, _⟩ :=
    IsLeftPrimitiveRing.exists_algEquiv_matrix_divisionRing_of_satisfiesPoly hf hd hsat
  let Z := Subring.center A
  have hZ_field : IsField Z := IsSimpleRing.isField_center A
  let _ : Field Z := hZ_field.toField
  have _ : Algebra.IsCentral Z A :=
    ⟨fun x hx ↦ ⟨⟨x, Subring.mem_center_iff.mpr fun g ↦
      Subalgebra.mem_center_iff.mp hx g⟩, rfl⟩⟩
  have hZ_ne : FreeAlgebra.mapRingHom (centerOfFieldRingHom (K := K) (A := A)) f ≠ 0 :=
    centerMap_ne_zero hf
  have hZ_deg :
      (FreeAlgebra.mapRingHom (centerOfFieldRingHom (K := K) (A := A)) f).totalDegree ≤ deg :=
    centerMap_totalDegree_le hd
  have hZ_sat :
      SatisfiesPolynomial Z A (FreeAlgebra.mapRingHom (centerOfFieldRingHom (K := K) (A := A)) f) :=
    centerMap_satisfiesPoly hsat
  obtain ⟨hfin, hm_pos, hsq, h2m, ⟨eSplit⟩⟩ :=
    IsSimpleRing.finiteDimensional_center_of_satisfiesPoly hZ_ne hZ_deg hZ_sat
  let m : ℕ := TauCeti.Algebra.deg Z A
  let F := AlgebraicClosure Z
  obtain ⟨φZ, hφZ⟩ := embeddingFromSplitting (Z := Z) (A := A) (F := F) eSplit
  let _ : Algebra K F := ((algebraMap Z F).comp (centerOfFieldRingHom (K := K) (A := A))).toAlgebra
  obtain ⟨φK, hφK⟩ := restrictEmbeddingToField (centerOfFieldRingHom (K := K) (A := A))
    (fun _ ↦ rfl) φZ hφZ
  exact ⟨hSimple, hArt, hZ_field, hfin, m, F, inferInstance, inferInstance, inferInstance,
    inferInstance, φK, hm_pos, h2m, hsq, hφK, ⟨eSplit⟩⟩

/-- **Kaplansky's theorem from `IsPIAlgebra`**: any left primitive `K`-algebra `A` satisfying
`IsPIAlgebra K A` is simple Artinian, finite-dimensional over its center field `Z`, and embeds into
`Matrix (Fin m) (Fin m) F` over an algebraically closed extension `F` of `Z`. -/
theorem kaplansky_primitivePI_of_isPI {K : Type*} {A : Type u} [Field K] [Ring A] [Algebra K A]
    [IsLeftPrimitiveRing A] [IsPIAlgebra K A] :
    IsSimpleRing A ∧
      IsArtinianRing A ∧
      IsField (Subring.center A) ∧
      Module.Finite (Subring.center A) A ∧
      ∃ (m : ℕ) (F : Type u) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra K F)
        (_ : Algebra (Subring.center A) F) (φ : A →ₐ[K] Matrix (Fin m) (Fin m) F),
        1 ≤ m ∧
        Module.finrank (Subring.center A) A = m ^ 2 ∧
        Function.Injective φ ∧
        Nonempty (F ⊗[Subring.center A] A ≃ₐ[F] Matrix (Fin m) (Fin m) F) := by
  obtain ⟨f, hf_ne, hsat⟩ := Algebra.isPI_iff_exists_ne_zero.mp (inferInstance : IsPIAlgebra K A)
  obtain ⟨hSimple, hArt, hZ, hfin, m, F, hF, hAlg, hKF, hZF, φ, hm, _, hsq, hφ, hSplit⟩ :=
    kaplansky_primitivePI_simpleArtinian_finiteCenter hf_ne le_rfl hsat
  exact ⟨hSimple, hArt, hZ, hfin, m, F, hF, hAlg, hKF, hZF, φ, hm, hsq, hφ, hSplit⟩

/-- **Kaplansky's structure theorem for simple `PI`-rings**: any simple ring `A` satisfying a
nonzero polynomial identity over its center `Z = Subring.center A` of total degree `≤ deg` is
finite-dimensional over `Z` of square dimension `(TauCeti.Algebra.deg Z A) ^ 2` with
`2 * TauCeti.Algebra.deg Z A ≤ deg`, splits over `AlgebraicClosure Z`, and admits an injective
`Z`-algebra embedding into `Matrix (Fin (TauCeti.Algebra.deg Z A)) (Fin (TauCeti.Algebra.deg Z A))
(AlgebraicClosure Z)`. -/
theorem simplePI_finiteCenter_matrix_embedding {X : Type*} {A : Type u} [Ring A] [IsSimpleRing A]
    {deg : ℕ} {f : FreeAlgebra (Subring.center A) X} (hf : f ≠ 0) (hd : f.totalDegree ≤ deg)
    (hsat : SatisfiesPolynomial (Subring.center A) A f) :
    let _ : Field (Subring.center A) := (IsSimpleRing.isField_center A).toField
    have _ : Algebra.IsCentral (Subring.center A) A :=
      ⟨fun x hx ↦ ⟨⟨x, Subring.mem_center_iff.mpr fun g ↦
        Subalgebra.mem_center_iff.mp hx g⟩, rfl⟩⟩
    FiniteDimensional (Subring.center A) A ∧
      1 ≤ TauCeti.Algebra.deg (Subring.center A) A ∧
      Module.finrank (Subring.center A) A = TauCeti.Algebra.deg (Subring.center A) A ^ 2 ∧
      2 * TauCeti.Algebra.deg (Subring.center A) A ≤ deg ∧
      Nonempty (AlgebraicClosure (Subring.center A) ⊗[Subring.center A] A ≃ₐ[
        AlgebraicClosure (Subring.center A)]
          Matrix (Fin (TauCeti.Algebra.deg (Subring.center A) A))
            (Fin (TauCeti.Algebra.deg (Subring.center A) A))
            (AlgebraicClosure (Subring.center A))) ∧
      ∃ φ : A →ₐ[Subring.center A]
        Matrix (Fin (TauCeti.Algebra.deg (Subring.center A) A))
          (Fin (TauCeti.Algebra.deg (Subring.center A) A))
          (AlgebraicClosure (Subring.center A)),
        Function.Injective φ := by
  let Z := Subring.center A
  let _ : Field Z := (IsSimpleRing.isField_center A).toField
  have _ : Algebra.IsCentral Z A :=
    ⟨fun x hx ↦ ⟨⟨x, Subring.mem_center_iff.mpr fun g ↦
      Subalgebra.mem_center_iff.mp hx g⟩, rfl⟩⟩
  obtain ⟨hfin, hm_pos, hsq, h2m, ⟨eSplit⟩⟩ :=
    IsSimpleRing.finiteDimensional_center_of_satisfiesPoly hf hd hsat
  obtain ⟨φ, hφ⟩ :=
    embeddingFromSplitting (Z := Z) (A := A) (F := AlgebraicClosure Z) eSplit
  exact ⟨hfin, hm_pos, hsq, h2m, ⟨eSplit⟩, ⟨φ, hφ⟩⟩

/-- Simple `PI`-algebra over a field `K`: finite-dimensionality over `Subring.center A` and
matrix embedding over `AlgebraicClosure (Subring.center A)` with `2 * m ≤ deg`. -/
theorem simplePI_overField_finiteCenter_matrix_embedding {K X : Type*} {A : Type u} [Field K]
    [Ring A] [Algebra K A] [IsSimpleRing A] {deg : ℕ} {f : FreeAlgebra K X} (hf : f ≠ 0)
    (hd : f.totalDegree ≤ deg) (hsat : SatisfiesPolynomial K A f) :
    IsField (Subring.center A) ∧
      Module.Finite (Subring.center A) A ∧
      ∃ (m : ℕ) (F : Type u) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra K F)
        (_ : Algebra (Subring.center A) F) (φ : A →ₐ[K] Matrix (Fin m) (Fin m) F),
        1 ≤ m ∧
        2 * m ≤ deg ∧
        Module.finrank (Subring.center A) A = m ^ 2 ∧
        Function.Injective φ ∧
        Nonempty (F ⊗[Subring.center A] A ≃ₐ[F] Matrix (Fin m) (Fin m) F) := by
  obtain ⟨_, _, hZ, hfin, rest⟩ :=
    kaplansky_primitivePI_simpleArtinian_finiteCenter hf hd hsat
  exact ⟨hZ, hfin, rest⟩

/-- **Kaplansky's theorem for central division `PI`-algebras**: any central division `K`-algebra
`D` satisfying a nonzero polynomial identity `f : FreeAlgebra K X` of total degree `≤ deg` is
finite-dimensional over `K` of square dimension `TauCeti.Algebra.deg K D ^ 2` with
`2 * TauCeti.Algebra.deg K D ≤ deg`, splits over `AlgebraicClosure K`, and admits an injective
`K`-algebra embedding into `Matrix (Fin (TauCeti.Algebra.deg K D)) (Fin (TauCeti.Algebra.deg K D))
(AlgebraicClosure K)`. -/
theorem divisionPI_finiteCenter {K X : Type*} {D : Type u} [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] {deg : ℕ} {f : FreeAlgebra K X} (hf : f ≠ 0)
    (hd : f.totalDegree ≤ deg) (hsat : SatisfiesPolynomial K D f) :
    FiniteDimensional K D ∧
      1 ≤ TauCeti.Algebra.deg K D ∧
      Module.finrank K D = TauCeti.Algebra.deg K D ^ 2 ∧
      2 * TauCeti.Algebra.deg K D ≤ deg ∧
      Nonempty (AlgebraicClosure K ⊗[K] D ≃ₐ[AlgebraicClosure K]
        Matrix (Fin (TauCeti.Algebra.deg K D)) (Fin (TauCeti.Algebra.deg K D))
          (AlgebraicClosure K)) ∧
      ∃ φ : D →ₐ[K]
        Matrix (Fin (TauCeti.Algebra.deg K D)) (Fin (TauCeti.Algebra.deg K D))
          (AlgebraicClosure K),
        Function.Injective φ := by
  obtain ⟨hfin, hm_pos, hsq, h2m, ⟨eSplit⟩⟩ :=
    DivisionRing.finiteDimensional_center_of_satisfiesPoly hf hd hsat
  obtain ⟨φ, hφ⟩ := embeddingFromSplitting (Z := K) (A := D) (F := AlgebraicClosure K) eSplit
  exact ⟨hfin, hm_pos, hsq, h2m, ⟨eSplit⟩, ⟨φ, hφ⟩⟩

-- Positive `[Nontrivial]` example uniting Amitsur--Levitzki and Kaplansky's theorem:
-- `Matrix (Fin 2) (Fin 2) ℚ` is nontrivial, simple Artinian of `ℚ`-dimension `4`, satisfies
-- `freeStandardPolynomial ℚ 4`, and satisfies no nonzero polynomial identity of total degree `≤ 3`.
example :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsSimpleRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsArtinianRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 4 ∧
      SatisfiesPolynomial ℚ (Matrix (Fin 2) (Fin 2) ℚ) (freeStandardPolynomial ℚ 4) ∧
      ∀ f : FreeAlgebra ℚ ℕ, f ≠ 0 → f.totalDegree ≤ 3 →
        ¬ SatisfiesPolynomial ℚ (Matrix (Fin 2) (Fin 2) ℚ) f := by
  obtain ⟨hnt, hsimple, hdim, hsat, hno⟩ := Matrix.satisfiesPoly_fin_two_rat_kaplansky_witness
  exact ⟨hnt, hsimple, inferInstance, hdim, hsat, hno⟩

/-- Infinite-dimensional separation witness over any field `K`: `Module.End K (ℕ →₀ K)` is
nontrivial and left primitive, yet is **not** a `PI`-algebra. -/
theorem end_finsupp_not_isPI (K : Type*) [Field K] :
    Nontrivial (Module.End K (ℕ →₀ K)) ∧
      IsLeftPrimitiveRing (Module.End K (ℕ →₀ K)) ∧
      ¬ IsPIAlgebra K (Module.End K (ℕ →₀ K)) := by
  have _ : Nontrivial (ℕ →₀ K) :=
    ⟨⟨0, Finsupp.single (0 : ℕ) (1 : K), fun h ↦ by
      have h0 := congrArg (fun g : ℕ →₀ K ↦ g 0) h
      simp at h0⟩⟩
  have hinf : ¬ Module.Finite K (ℕ →₀ K) := by
    intro hfin
    let n : ℕ := Module.finrank K (ℕ →₀ K) + 1
    let v : Fin n → (ℕ →₀ K) := fun i ↦ Finsupp.basisSingleOne i.1
    have hli : LinearIndependent K v :=
      (Finsupp.basisSingleOne (R := K) (ι := ℕ)).linearIndependent.comp Fin.val Fin.val_injective
    have hcard := hli.fintype_card_le_finrank
    simp [n] at hcard
  obtain ⟨hprim, hnot_simple⟩ := Module.End.not_isSimpleRing_of_not_finite K (ℕ →₀ K) hinf
  have hnt_end : Nontrivial (Module.End K (ℕ →₀ K)) :=
    ⟨⟨0, 1, fun h ↦ by
      obtain ⟨x, hx⟩ := exists_ne (0 : ℕ →₀ K)
      have h0 := congrArg (fun f : Module.End K (ℕ →₀ K) ↦ f x) h
      simp at h0
      exact hx h0.symm⟩⟩
  refine ⟨hnt_end, hprim, fun hPI ↦ ?_⟩
  obtain ⟨f, hf_ne, hsat⟩ := Algebra.isPI_iff_exists_ne_zero.mp hPI
  have hsat' : @Algebra.SatisfiesPoly K ℕ (Module.End K (ℕ →₀ K)) _ Ring.toSemiring _ f := by
    convert hsat
  obtain ⟨hsimple, _, _⟩ :=
    IsLeftPrimitiveRing.exists_algEquiv_matrix_divisionRing_of_satisfiesPoly
      (A := Module.End K (ℕ →₀ K)) hf_ne le_rfl hsat'
  exact hnot_simple hsimple

end PaperLib.RingTheory.PolynomialIdentity
