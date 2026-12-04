module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Tactic

/-!
# Effective Cartier Divisor Structure and Proper CM Disjointness of Special Cycles

This module formalizes the algebraic Effective Cartier Divisor Calculus for Kudla-Rapoport
special cycles on unitary Shimura varieties of signature `(n - 1, 1)` and their generic-fiber
disjointness from big complex-multiplication zero-cycles over concrete commutative rings, integral
domains, polynomial deformation rings, finite lattices, fraction fields, and modular residue rings.

1. **Concrete effective Cartier divisors via regular principal ideals**:
   Regular elements `IsRegElem` (injective left multiplication), principal effective Cartier
   generator witnesses `IsCartierGen`, and effective Cartier ideals `IsEffCartier`, together with
   multiplicative monoid closure, left and right factor regularity, finite-product regularity,
   uniqueness of regular generators up to units over arbitrary commutative rings, properness
   criteria, ideal-monoid cancellation, and root-multiplicity additivity along finite products.
2. **Hermitian and quadratic norm shells and nondegenerate Gram matrices**:
   Concrete matrix quadratic-Hermitian forms `hermNormForm`, finite special-homomorphism shells
   `specialShell`, orthogonal block-sum norm additivity and shell convolution, dual-lattice norm
   identities under explicit `IsUnit H.det` guards, and strict nonvanishing `x ≠ 0` of every
   homomorphism in a positive-norm shell `0 < m`.
3. **Kudla-Rapoport special cycles as effective Cartier divisors for `m > 0`**:
   Affine Kodaira-Spencer jet polynomials `localKrPoly`, local branch ideals `localKrIdeal`, and
   composite special-cycle generators `krCyclePoly` and ideals `krCycleIdeal` over `Polynomial R`,
   establishing that `krCycleIdeal` is a canonical effective Cartier divisor whenever `0 < m` and
   nonzero vectors pair nontrivially with the deformation jet, while decomposing multiplicatively
   across disjoint shells.
4. **Generic-fiber disjointness from big CM zero-cycles and characteristic-`p` concentration**:
   Norm representation `RepresentsNorm`, positive-definite reflex norms `reflexNorm`, CM locus
   evaluation `cmPullback`, surviving generic-fiber CM homomorphisms `cmSpecialLocus`, and integral
   CM intersection ideals `cmBaseIdeal`. Whenever `m` is unrepresented by `reflexNorm`, the generic
   CM locus is empty, `cmBaseIdeal` is an Artinian effective Cartier ideal on the integral base,
   its extension to the fraction field `K` is the unit ideal `⊤`, and primes `p` dividing a local
   CM obstruction cut out a nontrivial mod-`p` intersection in `ZMod p`.
5. **Explicit quadratic non-representation, closed ground realizations, and sharpness**:
   Gaussian (`x₀² + x₁²`), Eisenstein (`x₀² + 3 x₁²`), and indefinite (`x₀² - x₁²`) Gram matrices,
   modulo-`4` and modulo-`3` non-representation theorems, closed ground evaluations over `ℤ`, `ℚ`,
   `Polynomial ℤ`, `Polynomial ℚ`, `ZMod 3`, `ZMod 5`, `ZMod 6`, and `ZMod 7`, and six sharpness
   theorems witnessing the necessity of `0 < m`, unrepresented norms, generic-fiber inversion,
   integral-domain regularity, and positive definiteness.

## Main declarations

* Cartier divisor monoid calculus: `IsRegElem`, `IsCartierGen`, `IsEffCartier`, `isRegElem_mul`,
  `isRegElem_right_of_mul`, `isRegElem_prod`, `unit_eq_of_isCartierGen`, `isEffCartier_mul`,
  `isEffCartier_prod`, `isEffCartier_mul_cancel`, `rootMult_prod_of_isRegElem`.
* Norm shells and Kudla-Rapoport Cartier divisors: `hermNormForm`, `specialShell`, `localKrPoly`,
  `localKrIdeal`, `krCyclePoly`, `krCycleIdeal`, `ne_zero_of_hermNormForm_pos`,
  `mem_specialShell_fromBlocks`, `isEffCartier_krCycleIdeal`, `krCycleIdeal_union`.
* CM disjointness and characteristic-`p` concentration: `RepresentsNorm`, `reflexNorm`,
  `cmPullback`, `cmSpecialLocus`, `cmBaseIdeal`, `cmSpecialLocus_eq_empty`,
  `isEffCartier_cmBaseIdeal`, `cmPullback_generic_disjoint`, `cmBaseIdeal_modP_eq_bot`.
* Ground realizations and sharpness: `gaussGram`, `eisenGram`, `indefGram`, `stdLatticeBox`,
  `not_representsNorm_gauss_mod4`, `not_representsNorm_eisen_mod3`,
  `sharp_zero_norm_not_cartier`, `sharp_represented_intersects_cm`,
  `sharp_special_fiber_intersects`, `sharp_zero_divisor_not_cartier`,
  `sharp_indef_represents_three`, `sharp_pos_def_no_neg`.

## Literature references

* S. S. Kudla and M. Rapoport (2014), *Special cycles on unitary Shimura varieties II: Global
  theory*, J. Reine Angew. Math. **697**, 91-157, Proposition 2.22.
* J. Bruinier, B. Howard, S. Kudla, M. Rapoport, and T. Yang (2020), *Modularity of generating
  series of divisors on unitary Shimura varieties*, Asterisque **421**, Soc. Math. France,
  Section 2.4, Proposition 2.4.1.
-/

@[expose] public section

namespace AlgebraicGeometry.ArakelovGeometry.CartierSpecialDv

/-! ### Effective Cartier Divisors via Regular Principal Ideals -/

/-- An element `f` of a commutative ring `A` is regular (a non-zero-divisor) if left
multiplication by `f` is injective on `A`. -/
def IsRegElem {A : Type*} [CommRing A] (f : A) : Prop :=
  ∀ a b : A, f * a = f * b → a = b

/-- An element `f : A` is an effective Cartier generator of an ideal `I` of `A` if `f` is regular
and generates `I` as a principal ideal. -/
def IsCartierGen {A : Type*} [CommRing A] (I : Ideal A) (f : A) : Prop :=
  IsRegElem f ∧ I = Ideal.span {f}

/-- An ideal `I` of a commutative ring `A` is a principal effective Cartier ideal if it admits at
least one regular principal generator. -/
def IsEffCartier {A : Type*} [CommRing A] (I : Ideal A) : Prop :=
  ∃ f : A, IsCartierGen I f

/-- Regularity of `f` is equivalent to triviality of the right annihilator of `f`. -/
theorem isRegElem_iff_mul_eq_zero {A : Type*} [CommRing A] (f : A) :
    IsRegElem f ↔ ∀ a : A, f * a = 0 → a = 0 := by
  constructor
  · intro hf a hfa
    apply hf a 0
    rw [mul_zero]
    exact hfa
  · intro hzero a b hab
    have hsub : f * (a - b) = 0 := by
      rw [mul_sub, hab, sub_self]
    exact sub_eq_zero.mp (hzero (a - b) hsub)

/-- The multiplicative identity `1` is regular in every commutative ring. -/
@[scoped simp]
theorem isRegElem_one (A : Type*) [CommRing A] : IsRegElem (1 : A) := by
  intro a b hab
  simpa only [one_mul] using hab

/-- Every multiplicative unit in a commutative ring is a regular element. -/
theorem isRegElem_of_isUnit {A : Type*} [CommRing A] {u : A} (hu : IsUnit u) :
    IsRegElem u := by
  rcases hu with ⟨v, rfl⟩
  intro a b hab
  have hmul : (↑v⁻¹ : A) * ((v : A) * a) = (↑v⁻¹ : A) * ((v : A) * b) :=
    congrArg ((↑v⁻¹ : A) * ·) hab
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using hmul

/-- Regular elements are closed under binary multiplication. -/
theorem isRegElem_mul {A : Type*} [CommRing A] {f g : A}
    (hf : IsRegElem f) (hg : IsRegElem g) : IsRegElem (f * g) := by
  intro a b hab
  apply hg
  apply hf
  simpa only [mul_assoc] using hab

/-- If a product `f * g` is regular, then its right factor `g` is regular. -/
theorem isRegElem_right_of_mul {A : Type*} [CommRing A] {f g : A}
    (hfg : IsRegElem (f * g)) : IsRegElem g := by
  intro a b hab
  apply hfg
  calc
    f * g * a = f * (g * a) := mul_assoc f g a
    _ = f * (g * b) := congrArg (f * ·) hab
    _ = f * g * b := (mul_assoc f g b).symm

/-- If a product `f * g` is regular in a commutative ring, then its left factor `f` is regular. -/
theorem isRegElem_left_of_mul {A : Type*} [CommRing A] {f g : A}
    (hfg : IsRegElem (f * g)) : IsRegElem f := by
  apply isRegElem_right_of_mul (f := g)
  rwa [mul_comm]

/-- Powers of a regular element remain regular for every natural exponent. -/
theorem isRegElem_pow {A : Type*} [CommRing A] {f : A}
    (hf : IsRegElem f) (n : ℕ) : IsRegElem (f ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact isRegElem_one A
  | succ k ih =>
    rw [pow_succ]
    exact isRegElem_mul ih hf

/-- Finite products of regular elements indexed by a `Finset` are regular. -/
theorem isRegElem_prod {ι A : Type*} [CommRing A] (S : Finset ι) (φ : ι → A)
    (hφ : ∀ x ∈ S, IsRegElem (φ x)) : IsRegElem (∏ x ∈ S, φ x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact isRegElem_one A
  | @insert x T hx ih =>
    rw [Finset.prod_insert hx]
    have hx_reg : IsRegElem (φ x) := hφ x (Finset.mem_insert_self x T)
    have hT_reg : IsRegElem (∏ y ∈ T, φ y) :=
      ih (fun y hy ↦ hφ y (Finset.mem_insert_of_mem hy))
    exact isRegElem_mul hx_reg hT_reg

/-- In an integral domain, every nonzero element is regular. -/
theorem isRegElem_of_ne_zero {A : Type*} [CommRing A] [IsDomain A] {f : A}
    (hf : f ≠ 0) : IsRegElem f := by
  intro a b hab
  exact mul_left_cancel₀ hf hab

/-- Over a nontrivial commutative ring, every regular element is nonzero. -/
theorem isRegElem_ne_zero {A : Type*} [CommRing A] [Nontrivial A] {f : A}
    (hf : IsRegElem f) : f ≠ 0 := by
  intro hzero
  have h10 : (1 : A) = 0 := by
    apply hf
    rw [hzero, zero_mul, zero_mul]
  exact one_ne_zero h10

/-- In an integral domain, regularity is equivalent to nonvanishing. -/
theorem isRegElem_iff_ne_zero {A : Type*} [CommRing A] [IsDomain A] (f : A) :
    IsRegElem f ↔ f ≠ 0 :=
  ⟨isRegElem_ne_zero, isRegElem_of_ne_zero⟩

/-- `1` is a canonical effective Cartier generator of the unit ideal `⊤`. -/
@[scoped simp]
theorem isCartierGen_top_one (A : Type*) [CommRing A] :
    IsCartierGen (⊤ : Ideal A) 1 :=
  ⟨isRegElem_one A, Ideal.span_singleton_one.symm⟩

/-- Every regular element `f` is an effective Cartier generator of `Ideal.span {f}`. -/
theorem isCartierGen_span {A : Type*} [CommRing A] {f : A}
    (hf : IsRegElem f) : IsCartierGen (Ideal.span {f}) f :=
  ⟨hf, rfl⟩

/-- Every unit `u` is an effective Cartier generator of the unit ideal `⊤`. -/
theorem isCartierGen_of_isUnit {A : Type*} [CommRing A] {u : A}
    (hu : IsUnit u) : IsCartierGen (⊤ : Ideal A) u :=
  ⟨isRegElem_of_isUnit hu, (Ideal.span_singleton_eq_top.mpr hu).symm⟩

/-- Effective Cartier generators multiply along ideal products via `span {f} * span {g} =
span {f * g}`. -/
theorem isCartierGen_mul {A : Type*} [CommRing A] {I J : Ideal A} {f g : A}
    (hI : IsCartierGen I f) (hJ : IsCartierGen J g) :
    IsCartierGen (I * J) (f * g) ∧
      Ideal.span ({f} : Set A) * Ideal.span ({g} : Set A) = Ideal.span ({f * g} : Set A) := by
  have hspan :
      Ideal.span ({f} : Set A) * Ideal.span ({g} : Set A) = Ideal.span ({f * g} : Set A) :=
    Ideal.span_singleton_mul_span_singleton f g
  refine ⟨⟨isRegElem_mul hI.1 hJ.1, ?_⟩, hspan⟩
  rw [hI.2, hJ.2, hspan]

/-- Powers of an effective Cartier generator generate the corresponding power of the ideal. -/
theorem isCartierGen_pow {A : Type*} [CommRing A] {I : Ideal A} {f : A}
    (hI : IsCartierGen I f) (n : ℕ) : IsCartierGen (I ^ n) (f ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    exact isCartierGen_top_one A
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (isCartierGen_mul ih hI).1

/-- Finite products of effective Cartier generators generate the finite product of ideals. -/
theorem isCartierGen_prod {ι A : Type*} [CommRing A] (S : Finset ι)
    (ℐ : ι → Ideal A) (φ : ι → A)
    (hS : ∀ x ∈ S, IsCartierGen (ℐ x) (φ x)) :
    IsCartierGen (∏ x ∈ S, ℐ x) (∏ x ∈ S, φ x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top]
    exact isCartierGen_top_one A
  | @insert x T hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hx_gen : IsCartierGen (ℐ x) (φ x) := hS x (Finset.mem_insert_self x T)
    have hT_gen : IsCartierGen (∏ y ∈ T, ℐ y) (∏ y ∈ T, φ y) :=
      ih (fun y hy ↦ hS y (Finset.mem_insert_of_mem hy))
    exact (isCartierGen_mul hx_gen hT_gen).1

/-- Scaling an effective Cartier generator by a unit yields another effective Cartier generator of
the same ideal. -/
theorem isCartierGen_unit_mul {A : Type*} [CommRing A] {I : Ideal A} {f : A}
    (hI : IsCartierGen I f) (u : Aˣ) : IsCartierGen I ((u : A) * f) := by
  refine ⟨isRegElem_mul (isRegElem_of_isUnit u.isUnit) hI.1, ?_⟩
  rw [hI.2]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    refine ⟨(↑u⁻¹ : A), ?_⟩
    calc
      f = (u : A) * (↑u⁻¹ : A) * f := by simp only [Units.mul_inv, one_mul]
      _ = (u : A) * f * (↑u⁻¹ : A) := by ring
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨(u : A), mul_comm (u : A) f⟩

/-- Any two regular generators of the same principal ideal over an arbitrary commutative ring
differ by a multiplicative unit `u : Aˣ`. -/
theorem unit_eq_of_isCartierGen {A : Type*} [CommRing A] {I : Ideal A} {f g : A}
    (hf : IsCartierGen I f) (hg : IsCartierGen I g) :
    ∃ u : Aˣ, g = (u : A) * f := by
  have hspan : Ideal.span ({f} : Set A) = Ideal.span ({g} : Set A) := by
    rw [← hf.2, hg.2]
  have hg_mem : g ∈ Ideal.span ({f} : Set A) := by
    rw [hspan]
    exact Ideal.subset_span (Set.mem_singleton g)
  have hf_mem : f ∈ Ideal.span ({g} : Set A) := by
    rw [← hspan]
    exact Ideal.subset_span (Set.mem_singleton f)
  rcases Ideal.mem_span_singleton.mp hg_mem with ⟨a, rfl⟩
  rcases Ideal.mem_span_singleton.mp hf_mem with ⟨b, hgb⟩
  have hab : a * b = 1 := by
    apply hf.1 (a * b) 1
    calc
      f * (a * b) = f * a * b := (mul_assoc f a b).symm
      _ = f := hgb.symm
      _ = f * 1 := (mul_one f).symm
  have hba : b * a = 1 := by
    rw [mul_comm, hab]
  refine ⟨⟨a, b, hab, hba⟩, ?_⟩
  exact mul_comm f a

/-- An effective Cartier ideal is proper (`I ≠ ⊤`) if and only if its regular generator is a
non-unit, equivalently `Ideal.span {f} ≠ ⊤ ↔ ¬ IsUnit f`. -/
theorem isCartierGen_ne_top_iff {A : Type*} [CommRing A] {I : Ideal A} {f : A}
    (hI : IsCartierGen I f) :
    I ≠ ⊤ ↔ ¬ IsUnit f := by
  rw [hI.2, Ne, Ideal.span_singleton_eq_top]

/-- The unit ideal `⊤` is an effective Cartier ideal in every commutative ring. -/
@[scoped simp]
theorem isEffCartier_top (A : Type*) [CommRing A] : IsEffCartier (⊤ : Ideal A) :=
  ⟨1, isCartierGen_top_one A⟩

/-- Every ideal admitting an effective Cartier generator is an effective Cartier ideal. -/
theorem isEffCartier_of_gen {A : Type*} [CommRing A] {I : Ideal A} {f : A}
    (hI : IsCartierGen I f) : IsEffCartier I :=
  ⟨f, hI⟩

/-- Effective Cartier ideals are closed under binary ideal multiplication `I * J`. -/
theorem isEffCartier_mul {A : Type*} [CommRing A] {I J : Ideal A}
    (hI : IsEffCartier I) (hJ : IsEffCartier J) : IsEffCartier (I * J) := by
  rcases hI with ⟨f, hf⟩
  rcases hJ with ⟨g, hg⟩
  exact ⟨f * g, (isCartierGen_mul hf hg).1⟩

/-- Effective Cartier ideals are closed under natural powers `I ^ n`. -/
theorem isEffCartier_pow {A : Type*} [CommRing A] {I : Ideal A}
    (hI : IsEffCartier I) (n : ℕ) : IsEffCartier (I ^ n) := by
  rcases hI with ⟨f, hf⟩
  exact ⟨f ^ n, isCartierGen_pow hf n⟩

/-- Finite products of effective Cartier ideals indexed by a `Finset` are effective Cartier
ideals. -/
theorem isEffCartier_prod {ι A : Type*} [CommRing A] (S : Finset ι)
    (ℐ : ι → Ideal A) (hS : ∀ x ∈ S, IsEffCartier (ℐ x)) :
    IsEffCartier (∏ x ∈ S, ℐ x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top]
    exact isEffCartier_top A
  | @insert x T hx ih =>
    rw [Finset.prod_insert hx]
    exact isEffCartier_mul (hS x (Finset.mem_insert_self x T))
      (ih (fun y hy ↦ hS y (Finset.mem_insert_of_mem hy)))

private theorem exists_mul_mem_of_span_mul {A : Type*} [CommRing A] (f : A) (J : Ideal A)
    {z : A} (hz : z ∈ Ideal.span ({f} : Set A) * J) :
    ∃ y ∈ J, z = f * y := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro m hm n hn
    rcases Ideal.mem_span_singleton.mp hm with ⟨r, rfl⟩
    refine ⟨r * n, J.mul_mem_left r hn, ?_⟩
    ring
  · intro x y hx hy
    rcases hx with ⟨y₁, hy₁, rfl⟩
    rcases hy with ⟨y₂, hy₂, rfl⟩
    exact ⟨y₁ + y₂, J.add_mem hy₁ hy₂, (mul_add f y₁ y₂).symm⟩

/-- Effective Cartier ideals are cancellative in the multiplicative monoid of ideals of `A`. -/
theorem isEffCartier_mul_cancel {A : Type*} [CommRing A] {I J₁ J₂ : Ideal A}
    (hI : IsEffCartier I) (heq : I * J₁ = I * J₂) : J₁ = J₂ := by
  rcases hI with ⟨f, hf_reg, rfl⟩
  ext x
  constructor
  · intro hx
    have hfx : f * x ∈ Ideal.span ({f} : Set A) * J₂ := by
      rw [← heq]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton f)) hx
    rcases exists_mul_mem_of_span_mul f J₂ hfx with ⟨y, hy, hfy⟩
    have hxy : x = y := hf_reg x y hfy
    rwa [hxy]
  · intro hx
    have hfx : f * x ∈ Ideal.span ({f} : Set A) * J₁ := by
      rw [heq]
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton f)) hx
    rcases exists_mul_mem_of_span_mul f J₁ hfx with ⟨y, hy, hfy⟩
    have hxy : x = y := hf_reg x y hfy
    rwa [hxy]

/-- Along any finite product of regular polynomials over an integral domain `R`, root multiplicity
at every point `a : R` is additive. -/
theorem rootMult_prod_of_isRegElem {ι R : Type*} [CommRing R] [IsDomain R]
    (S : Finset ι) (φ : ι → Polynomial R) (a : R)
    (hφ : ∀ x ∈ S, IsRegElem (φ x)) :
    Polynomial.rootMultiplicity a (∏ x ∈ S, φ x) =
      ∑ x ∈ S, Polynomial.rootMultiplicity a (φ x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← Polynomial.C_1, Polynomial.rootMultiplicity_C]
  | @insert x T hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx_reg : IsRegElem (φ x) := hφ x (Finset.mem_insert_self x T)
    have hT_reg : IsRegElem (∏ y ∈ T, φ y) :=
      isRegElem_prod T φ (fun y hy ↦ hφ y (Finset.mem_insert_of_mem hy))
    have hprod_ne : φ x * (∏ y ∈ T, φ y) ≠ 0 :=
      isRegElem_ne_zero (isRegElem_mul hx_reg hT_reg)
    rw [Polynomial.rootMultiplicity_mul hprod_ne]
    rw [ih (fun y hy ↦ hφ y (Finset.mem_insert_of_mem hy))]

/-! ### Hermitian and Quadratic Norm Shells and Nondegenerate Gram Matrices -/

/-- Concrete matrix quadratic-Hermitian norm form `xᵀ H x = dotProduct x (H.mulVec x)` associated
to a Gram matrix `H : Matrix ι ι R`. -/
def hermNormForm {ι R : Type*} [Fintype ι] [CommRing R]
    (H : Matrix ι ι R) (x : ι → R) : R :=
  dotProduct x (H.mulVec x)

/-- Finite shell of special homomorphisms in a candidate set `S` whose quadratic-Hermitian norm
with respect to `H` equals `m`. -/
def specialShell {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    (H : Matrix ι ι R) (m : R) (S : Finset (ι → R)) : Finset (ι → R) :=
  S.filter (fun x ↦ hermNormForm H x = m)

/-- The zero vector has vanishing `hermNormForm` for every Gram matrix `H`. -/
@[scoped simp]
theorem hermNormForm_zero {ι R : Type*} [Fintype ι] [CommRing R]
    (H : Matrix ι ι R) : hermNormForm H 0 = 0 := by
  simp only [hermNormForm, Matrix.mulVec_zero, dotProduct_zero]

/-- `hermNormForm` is even under negation `x ↦ -x`. -/
theorem hermNormForm_neg {ι R : Type*} [Fintype ι] [CommRing R]
    (H : Matrix ι ι R) (x : ι → R) :
    hermNormForm H (-x) = hermNormForm H x := by
  simp only [hermNormForm, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- `hermNormForm` scales quadratically by `c * c` under scalar multiplication `c • x`. -/
theorem hermNormForm_smul {ι R : Type*} [Fintype ι] [CommRing R]
    (H : Matrix ι ι R) (c : R) (x : ι → R) :
    hermNormForm H (c • x) = c * c * hermNormForm H x := by
  simp only [hermNormForm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- On a diagonal Gram matrix `Matrix.diagonal w`, `hermNormForm` expands as the weighted sum of
squares `∑ i, w i * (x i * x i)`. -/
theorem hermNormForm_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (w : ι → R) (x : ι → R) :
    hermNormForm (Matrix.diagonal w) x = ∑ i : ι, w i * (x i * x i) := by
  simp only [hermNormForm, dotProduct]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Matrix.mulVec_diagonal]
  ring

/-- Orthogonal block-diagonal direct sums `Matrix.fromBlocks H₁ 0 0 H₂` decompose `hermNormForm`
additively on `Sum.elim x₁ x₂`. -/
theorem hermNormForm_fromBlocks {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [CommRing R]
    (H₁ : Matrix ι₁ ι₁ R) (H₂ : Matrix ι₂ ι₂ R) (x₁ : ι₁ → R) (x₂ : ι₂ → R) :
    hermNormForm (Matrix.fromBlocks H₁ 0 0 H₂) (Sum.elim x₁ x₂) =
      hermNormForm H₁ x₁ + hermNormForm H₂ x₂ := by
  simp only [hermNormForm, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- `hermNormForm` commutes with every ring homomorphism `f : R →+* S`. -/
theorem hermNormForm_map {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]
    (f : R →+* S) (H : Matrix ι ι R) (x : ι → R) :
    hermNormForm (H.map f) (f ∘ x) = f (hermNormForm H x) := by
  simp only [hermNormForm, dotProduct, Matrix.mulVec, Function.comp_apply, Matrix.map_apply,
    map_sum, map_mul]

/-- When `H` has invertible determinant (`IsUnit H.det`), left multiplication by `H` via `mulVec`
is injective and `H.det` is a regular element of `R`. -/
theorem mulVec_inj_of_isUnit_det {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {H : Matrix ι ι R} (hdet : IsUnit H.det) :
    Function.Injective H.mulVec ∧ IsRegElem H.det := by
  refine ⟨?_, isRegElem_of_isUnit hdet⟩
  intro x y hxy
  have hinv : (H⁻¹ * H).mulVec x = (H⁻¹ * H).mulVec y := by
    simp only [← Matrix.mulVec_mulVec, hxy]
  rwa [Matrix.nonsing_inv_mul H hdet, Matrix.one_mulVec, Matrix.one_mulVec] at hinv

/-- When `H` has unit determinant (`IsUnit H.det`), evaluating `hermNormForm H` on `H⁻¹.mulVec y`
yields the dual Gram norm `hermNormForm (Matrix.transpose H⁻¹) y`. -/
theorem hermNormForm_inv_mulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (H : Matrix ι ι R) (hdet : IsUnit H.det) (y : ι → R) :
    hermNormForm H (H⁻¹.mulVec y) = hermNormForm (Matrix.transpose H⁻¹) y := by
  have hcancel : H.mulVec (H⁻¹.mulVec y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]
  calc
    hermNormForm H (H⁻¹.mulVec y) = dotProduct (H⁻¹.mulVec y) y := by
      rw [hermNormForm, hcancel]
    _ = dotProduct y ((Matrix.transpose H⁻¹).mulVec y) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    _ = hermNormForm (Matrix.transpose H⁻¹) y := rfl

/-- Positivity of `m` (`0 < m`) forces every homomorphism `x` of norm `m` to be nonzero. -/
theorem ne_zero_of_hermNormForm_pos {ι R : Type*} [Fintype ι] [CommRing R] [Preorder R]
    {H : Matrix ι ι R} {m : R} {x : ι → R}
    (hm : 0 < m) (hx : hermNormForm H x = m) : x ≠ 0 := by
  intro hx0
  rw [hx0, hermNormForm_zero] at hx
  exact (ne_of_gt hm) hx.symm

/-- Membership in `specialShell H m S` is membership in `S` together with `hermNormForm H x = m`. -/
@[scoped simp]
theorem mem_specialShell {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    {H : Matrix ι ι R} {m : R} {S : Finset (ι → R)} {x : ι → R} :
    x ∈ specialShell H m S ↔ x ∈ S ∧ hermNormForm H x = m :=
  Finset.mem_filter

/-- The special shell of the empty candidate set `∅` is empty. -/
@[scoped simp]
theorem specialShell_empty {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    (H : Matrix ι ι R) (m : R) : specialShell H m ∅ = ∅ :=
  Finset.filter_empty _

/-- `specialShell` distributes over finite unions of candidate sets. -/
theorem specialShell_union {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    [DecidableEq (ι → R)] (H : Matrix ι ι R) (m : R) (S₁ S₂ : Finset (ι → R)) :
    specialShell H m (S₁ ∪ S₂) = specialShell H m S₁ ∪ specialShell H m S₂ :=
  Finset.filter_union _ S₁ S₂

/-- Special shells of distinct norms `m₁ ≠ m₂` are disjoint. -/
theorem specialShell_disjoint_of_ne {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    (H : Matrix ι ι R) {m₁ m₂ : R} (hne : m₁ ≠ m₂) (S : Finset (ι → R)) :
    Disjoint (specialShell H m₁ S) (specialShell H m₂ S) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_specialShell] at hx₁ hx₂
  exact hne (hx₁.2.symm.trans hx₂.2)

/-- Every vector in `specialShell H m S` for `0 < m` is strictly nonzero (`x ≠ 0`). -/
theorem ne_zero_of_mem_specialShell {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    [Preorder R] {H : Matrix ι ι R} {m : R} {S : Finset (ι → R)} {x : ι → R}
    (hm : 0 < m) (hx : x ∈ specialShell H m S) : x ≠ 0 :=
  ne_zero_of_hermNormForm_pos hm (mem_specialShell.mp hx).2

/-- Orthogonal direct-sum convolution of special shells: `Sum.elim x₁ x₂` lies in the `m`-shell of
`Matrix.fromBlocks H₁ 0 0 H₂` on the product shell iff its components lie in `m₁`- and `m₂`-shells
with `m₁ + m₂ = m`. -/
theorem mem_specialShell_fromBlocks {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂]
    [CommRing R] [DecidableEq R] [DecidableEq (ι₁ ⊕ ι₂ → R)]
    (H₁ : Matrix ι₁ ι₁ R) (H₂ : Matrix ι₂ ι₂ R)
    (S₁ : Finset (ι₁ → R)) (S₂ : Finset (ι₂ → R)) (m : R)
    (x₁ : ι₁ → R) (x₂ : ι₂ → R) :
    Sum.elim x₁ x₂ ∈
        specialShell (Matrix.fromBlocks H₁ 0 0 H₂) m
          ((S₁ ×ˢ S₂).image (fun p ↦ Sum.elim p.1 p.2)) ↔
      ∃ m₁ m₂ : R,
        m₁ + m₂ = m ∧ x₁ ∈ specialShell H₁ m₁ S₁ ∧ x₂ ∈ specialShell H₂ m₂ S₂ := by
  rw [mem_specialShell, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨y₁, y₂⟩, hy_mem, hy_eq⟩, hnorm⟩
    have hx₁ : y₁ = x₁ := by
      funext i
      simpa only [Sum.elim_inl] using congrFun hy_eq (Sum.inl i)
    have hx₂ : y₂ = x₂ := by
      funext j
      simpa only [Sum.elim_inr] using congrFun hy_eq (Sum.inr j)
    rw [hx₁, hx₂, Finset.mem_product] at hy_mem
    rw [hermNormForm_fromBlocks] at hnorm
    exact ⟨hermNormForm H₁ x₁, hermNormForm H₂ x₂, hnorm,
      mem_specialShell.mpr ⟨hy_mem.1, rfl⟩,
      mem_specialShell.mpr ⟨hy_mem.2, rfl⟩⟩
  · rintro ⟨m₁, m₂, rfl, hx₁, hx₂⟩
    rw [mem_specialShell] at hx₁ hx₂
    refine ⟨⟨(x₁, x₂), Finset.mem_product.mpr ⟨hx₁.1, hx₂.1⟩, rfl⟩, ?_⟩
    rw [hermNormForm_fromBlocks, hx₁.2, hx₂.2]

/-! ### Kudla-Rapoport Special Cycle Divisors for `m > 0` (KR Prop. 2.22) -/

/-- Local affine deformation obstruction polynomial `C (dotProduct c x) * X + C (dotProduct d x)`
in `Polynomial R` cutting out the deformation locus of a special homomorphism `x` with linear
Kodaira-Spencer jet `c` and constant CM Hodge obstruction `d`. -/
noncomputable def localKrPoly {ι R : Type*} [Fintype ι] [CommRing R]
    (c d x : ι → R) : Polynomial R :=
  Polynomial.C (dotProduct c x) * Polynomial.X + Polynomial.C (dotProduct d x)

/-- Principal ideal in `Polynomial R` generated by the branch equation `localKrPoly c d x`. -/
noncomputable def localKrIdeal {ι R : Type*} [Fintype ι] [CommRing R]
    (c d x : ι → R) : Ideal (Polynomial R) :=
  Ideal.span {localKrPoly c d x}

/-- Composite Kudla-Rapoport cycle equation `∏ x ∈ specialShell H m S, localKrPoly c d x` in
`Polynomial R`. -/
noncomputable def krCyclePoly {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    (c d : ι → R) (H : Matrix ι ι R) (m : R) (S : Finset (ι → R)) : Polynomial R :=
  ∏ x ∈ specialShell H m S, localKrPoly c d x

/-- Composite Kudla-Rapoport special cycle ideal `Ideal.span {krCyclePoly c d H m S}` in the
smooth deformation coordinate ring `Polynomial R`. -/
noncomputable def krCycleIdeal {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    (c d : ι → R) (H : Matrix ι ι R) (m : R) (S : Finset (ι → R)) : Ideal (Polynomial R) :=
  Ideal.span {krCyclePoly c d H m S}

/-- At the zero homomorphism `x = 0`, the local obstruction polynomial vanishes identically. -/
@[scoped simp]
theorem localKrPoly_zero {ι R : Type*} [Fintype ι] [CommRing R] (c d : ι → R) :
    localKrPoly c d 0 = 0 := by
  simp only [localKrPoly, dotProduct_zero, map_zero, zero_mul, add_zero]

/-- Negating the homomorphism `x` negates `localKrPoly c d x`. -/
theorem localKrPoly_neg {ι R : Type*} [Fintype ι] [CommRing R] (c d x : ι → R) :
    localKrPoly c d (-x) = -localKrPoly c d x := by
  simp only [localKrPoly, dotProduct_neg, map_neg, neg_mul]
  ring

/-- The linear `X`-coefficient (`coeff 1`) of `localKrPoly c d x` is `dotProduct c x`, and its
constant coefficient (`coeff 0`) is `dotProduct d x`. -/
theorem localKrPoly_coeffs {ι R : Type*} [Fintype ι] [CommRing R] (c d x : ι → R) :
    (localKrPoly c d x).coeff 1 = dotProduct c x ∧
      (localKrPoly c d x).coeff 0 = dotProduct d x := by
  constructor
  · simp only [localKrPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      mul_one, Polynomial.coeff_C_of_ne_zero one_ne_zero, add_zero]
  · simp only [localKrPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
      mul_zero, Polynomial.coeff_C_zero, zero_add]

/-- Whenever `dotProduct c x ≠ 0`, the local deformation equation `localKrPoly c d x` is nonzero. -/
theorem localKrPoly_ne_zero {ι R : Type*} [Fintype ι] [CommRing R] {c d x : ι → R}
    (hc : dotProduct c x ≠ 0) : localKrPoly c d x ≠ 0 := by
  intro hzero
  have h1 : (localKrPoly c d x).coeff 1 = 0 := by
    rw [hzero, Polynomial.coeff_zero]
  rw [(localKrPoly_coeffs c d x).1] at h1
  exact hc h1

/-- Over an integral domain `R`, a nonzero Kodaira-Spencer jet pairing `dotProduct c x ≠ 0` forces
`localKrPoly c d x` to be a regular element of `Polynomial R`. -/
theorem isRegElem_localKrPoly {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    {c d x : ι → R} (hc : dotProduct c x ≠ 0) :
    IsRegElem (localKrPoly c d x) :=
  isRegElem_of_ne_zero (localKrPoly_ne_zero hc)

/-- At `x = 0`, the local branch ideal `localKrIdeal c d 0` degenerates to the zero ideal `⊥`. -/
@[scoped simp]
theorem localKrIdeal_zero {ι R : Type*} [Fintype ι] [CommRing R] (c d : ι → R) :
    localKrIdeal c d 0 = ⊥ := by
  simp only [localKrIdeal, localKrPoly_zero, Ideal.span_singleton_eq_bot]

/-- Opposite homomorphisms `x` and `-x` define the exact same local branch ideal `localKrIdeal`. -/
theorem localKrIdeal_neg {ι R : Type*} [Fintype ι] [CommRing R] (c d x : ι → R) :
    localKrIdeal c d (-x) = localKrIdeal c d x := by
  simp only [localKrIdeal, localKrPoly_neg, Ideal.span_singleton_neg]

/-- Over an integral domain `R`, `localKrPoly c d x` is an effective Cartier generator of
`localKrIdeal c d x` whenever `dotProduct c x ≠ 0`. -/
theorem isCartierGen_localKrIdeal {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    {c d x : ι → R} (hc : dotProduct c x ≠ 0) :
    IsCartierGen (localKrIdeal c d x) (localKrPoly c d x) :=
  isCartierGen_span (isRegElem_localKrPoly hc)

/-- Over an integral domain `R`, each local branch ideal `localKrIdeal c d x` with
`dotProduct c x ≠ 0` is an effective Cartier ideal. -/
theorem isEffCartier_localKrIdeal {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    {c d x : ι → R} (hc : dotProduct c x ≠ 0) :
    IsEffCartier (localKrIdeal c d x) :=
  ⟨localKrPoly c d x, isCartierGen_localKrIdeal hc⟩

/-- On the empty candidate set `∅`, the composite cycle polynomial `krCyclePoly` equals `1`. -/
@[scoped simp]
theorem krCyclePoly_empty {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    (c d : ι → R) (H : Matrix ι ι R) (m : R) :
    krCyclePoly c d H m ∅ = 1 := by
  simp only [krCyclePoly, specialShell_empty, Finset.prod_empty]

/-- Disjoint unions of candidate sets multiply composite cycle polynomials `krCyclePoly`. -/
theorem krCyclePoly_union {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    [DecidableEq (ι → R)] (c d : ι → R) (H : Matrix ι ι R) (m : R)
    {S₁ S₂ : Finset (ι → R)} (hdisj : Disjoint S₁ S₂) :
    krCyclePoly c d H m (S₁ ∪ S₂) =
      krCyclePoly c d H m S₁ * krCyclePoly c d H m S₂ := by
  simp only [krCyclePoly, specialShell_union]
  exact Finset.prod_union (Finset.disjoint_filter_filter hdisj)

/-- For `0 < m` over an integral domain `R`, if every nonzero vector in `S` pairs nontrivially
with `c`, then the composite cycle polynomial `krCyclePoly c d H m S` is regular. -/
theorem isRegElem_krCyclePoly {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    [DecidableEq R] [Preorder R] (c d : ι → R) (H : Matrix ι ι R) {m : R}
    (S : Finset (ι → R)) (hm : 0 < m)
    (hjet : ∀ x ∈ S, x ≠ 0 → dotProduct c x ≠ 0) :
    IsRegElem (krCyclePoly c d H m S) := by
  apply isRegElem_prod
  intro x hx
  have hx_mem : x ∈ S := (mem_specialShell.mp hx).1
  have hx_ne : x ≠ 0 := ne_zero_of_mem_specialShell hm hx
  exact isRegElem_localKrPoly (hjet x hx_mem hx_ne)

/-- On the empty candidate set `∅`, `krCycleIdeal` is the unit Cartier divisor `⊤`. -/
@[scoped simp]
theorem krCycleIdeal_empty {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    (c d : ι → R) (H : Matrix ι ι R) (m : R) :
    krCycleIdeal c d H m ∅ = ⊤ := by
  simp only [krCycleIdeal, krCyclePoly_empty, Ideal.span_singleton_one]

/-- Whenever `specialShell H m S = ∅`, `krCycleIdeal c d H m S` equals the unit ideal `⊤`. -/
theorem krCycleIdeal_eq_top_of_empty {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    (c d : ι → R) (H : Matrix ι ι R) (m : R) {S : Finset (ι → R)}
    (hempty : specialShell H m S = ∅) :
    krCycleIdeal c d H m S = ⊤ := by
  simp only [krCycleIdeal, krCyclePoly, hempty, Finset.prod_empty, Ideal.span_singleton_one]

/-- `krCycleIdeal` factors in the ideal monoid of `Polynomial R` as the product of the single-branch
ideals `localKrIdeal c d x` over `x ∈ specialShell H m S`. -/
theorem krCycleIdeal_eq_prod {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    (c d : ι → R) (H : Matrix ι ι R) (m : R) (S : Finset (ι → R)) :
    krCycleIdeal c d H m S = ∏ x ∈ specialShell H m S, localKrIdeal c d x := by
  classical
  simp only [krCycleIdeal, krCyclePoly, localKrIdeal]
  induction (specialShell H m S) using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.span_singleton_one, Ideal.one_eq_top]
  | @insert x T hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, ← ih,
      Ideal.span_singleton_mul_span_singleton]

/-- Disjoint unions of candidate sets multiply Kudla-Rapoport cycle ideals:
`krCycleIdeal (S₁ ∪ S₂) = krCycleIdeal S₁ * krCycleIdeal S₂`. -/
theorem krCycleIdeal_union {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    [DecidableEq (ι → R)] (c d : ι → R) (H : Matrix ι ι R) (m : R)
    {S₁ S₂ : Finset (ι → R)} (hdisj : Disjoint S₁ S₂) :
    krCycleIdeal c d H m (S₁ ∪ S₂) =
      krCycleIdeal c d H m S₁ * krCycleIdeal c d H m S₂ := by
  simp only [krCycleIdeal, krCyclePoly_union c d H m hdisj,
    Ideal.span_singleton_mul_span_singleton]

/-- **Kudla-Rapoport Proposition 2.22 (Generator Form)**: for `0 < m` over an integral domain `R`,
`krCyclePoly c d H m S` is a canonical effective Cartier generator of `krCycleIdeal c d H m S`. -/
theorem isCartierGen_krCycleIdeal {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    [DecidableEq R] [Preorder R] (c d : ι → R) (H : Matrix ι ι R) {m : R}
    (S : Finset (ι → R)) (hm : 0 < m)
    (hjet : ∀ x ∈ S, x ≠ 0 → dotProduct c x ≠ 0) :
    IsCartierGen (krCycleIdeal c d H m S) (krCyclePoly c d H m S) :=
  ⟨isRegElem_krCyclePoly c d H S hm hjet, rfl⟩

/-- **Kudla-Rapoport Proposition 2.22 (Effective Cartier Divisor Theorem)**: for `0 < m` over an
integral domain `R`, whenever nonzero vectors in `S` have nonvanishing Kodaira-Spencer jet pairing
`dotProduct c x ≠ 0`, the composite cycle ideal `krCycleIdeal c d H m S` is an effective Cartier
divisor (`IsEffCartier`). -/
theorem isEffCartier_krCycleIdeal {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    [DecidableEq R] [Preorder R] (c d : ι → R) (H : Matrix ι ι R) {m : R}
    (S : Finset (ι → R)) (hm : 0 < m)
    (hjet : ∀ x ∈ S, x ≠ 0 → dotProduct c x ≠ 0) :
    IsEffCartier (krCycleIdeal c d H m S) :=
  ⟨krCyclePoly c d H m S, isCartierGen_krCycleIdeal c d H S hm hjet⟩

/-- Whenever `specialShell H m S` contains a vector `x₀` with `dotProduct c x₀ ≠ 0` over an
integral domain `R`, the Kudla-Rapoport cycle ideal `krCycleIdeal c d H m S` is a proper non-unit
ideal (`≠ ⊤`). -/
theorem krCycleIdeal_ne_top {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    [DecidableEq R] (c d : ι → R) (H : Matrix ι ι R) (m : R)
    {S : Finset (ι → R)} {x₀ : ι → R}
    (hx₀ : x₀ ∈ specialShell H m S) (hc₀ : dotProduct c x₀ ≠ 0) :
    krCycleIdeal c d H m S ≠ ⊤ := by
  classical
  rw [krCycleIdeal, Ne, Ideal.span_singleton_eq_top]
  intro hunit
  have hdvd : localKrPoly c d x₀ ∣ krCyclePoly c d H m S :=
    Finset.dvd_prod_of_mem _ hx₀
  have hunit₀ : IsUnit (localKrPoly c d x₀) := isUnit_of_dvd_unit hdvd hunit
  rcases Polynomial.isUnit_iff.mp hunit₀ with ⟨r, _, hr_eq⟩
  have h1 : (localKrPoly c d x₀).coeff 1 = 0 := by
    rw [← hr_eq, Polynomial.coeff_C_of_ne_zero one_ne_zero]
  rw [(localKrPoly_coeffs c d x₀).1] at h1
  exact hc₀ h1

/-- Divisor order additivity for `krCyclePoly`: for `0 < m` over an integral domain `R`, the root
multiplicity of `krCyclePoly c d H m S` at any point `a : R` is the sum of the branch root
multiplicities across `specialShell H m S`. -/
theorem rootMult_krCyclePoly {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    [DecidableEq R] [Preorder R] (c d : ι → R) (H : Matrix ι ι R) {m : R}
    (S : Finset (ι → R)) (a : R) (hm : 0 < m)
    (hjet : ∀ x ∈ S, x ≠ 0 → dotProduct c x ≠ 0) :
    Polynomial.rootMultiplicity a (krCyclePoly c d H m S) =
      ∑ x ∈ specialShell H m S, Polynomial.rootMultiplicity a (localKrPoly c d x) := by
  apply rootMult_prod_of_isRegElem
  intro x hx
  exact isRegElem_localKrPoly
    (hjet x (mem_specialShell.mp hx).1 (ne_zero_of_mem_specialShell hm hx))

/-! ### BHKRY Prop. 2.4.1 Generic-Fiber Disjointness from Big CM `0`-Cycles -/

/-- Predicate asserting that `m : R` is represented by a norm function `normFn : α → R`. -/
def RepresentsNorm {α R : Type*} (normFn : α → R) (m : R) : Prop :=
  ∃ v : α, normFn v = m

/-- Positive-definite reflex Hermitian norm on a CM reflex module modeled by Gram matrix `HΦ`. -/
def reflexNorm {κ R : Type*} [Fintype κ] [CommRing R]
    (HΦ : Matrix κ κ R) (v : κ → R) : R :=
  hermNormForm HΦ v

/-- Specialization ring homomorphism `Polynomial R →+* K` evaluating the deformation coordinate
`X` at `0` along the CM point and extending scalars via `algebraMap R K`. -/
noncomputable def cmPullback (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] :
    Polynomial R →+* K :=
  Polynomial.eval₂RingHom (algebraMap R K) 0

/-- Subset of special homomorphisms in `specialShell H m S` whose CM Hodge obstruction
`dotProduct d x` vanishes, cutting out special homomorphisms that lift to the generic CM fiber. -/
def cmSpecialLocus {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    (d : ι → R) (H : Matrix ι ι R) (m : R) (S : Finset (ι → R)) : Finset (ι → R) :=
  (specialShell H m S).filter (fun x ↦ dotProduct d x = 0)

/-- Integral arithmetic intersection ideal on the CM base `Spec R` generated by the product of CM
Hodge obstructions `∏ x ∈ specialShell H m S, dotProduct d x`. -/
def cmBaseIdeal {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    (d : ι → R) (H : Matrix ι ι R) (m : R) (S : Finset (ι → R)) : Ideal R :=
  Ideal.span {∏ x ∈ specialShell H m S, dotProduct d x}

/-- Every explicit evaluation `normFn v = m` witnesses `RepresentsNorm normFn m`. -/
theorem representsNorm_of_eq {α R : Type*} {normFn : α → R} {v : α} {m : R}
    (hv : normFn v = m) : RepresentsNorm normFn m :=
  ⟨v, hv⟩

/-- Every matrix quadratic-Hermitian form represents `0` via the zero vector. -/
theorem representsNorm_zero {ι R : Type*} [Fintype ι] [CommRing R]
    (H : Matrix ι ι R) : RepresentsNorm (hermNormForm H) 0 :=
  ⟨0, hermNormForm_zero H⟩

/-- If `hermNormForm H` represents `m`, then it represents `c * c * m` for every scalar `c : R`. -/
theorem representsNorm_smul_sq {ι R : Type*} [Fintype ι] [CommRing R]
    {H : Matrix ι ι R} {m : R} (hm : RepresentsNorm (hermNormForm H) m) (c : R) :
    RepresentsNorm (hermNormForm H) (c * c * m) := by
  rcases hm with ⟨v, rfl⟩
  exact ⟨c • v, hermNormForm_smul H c v⟩

/-- Orthogonal block sums represent sums of represented norms `m₁ + m₂`. -/
theorem representsNorm_fromBlocks {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [CommRing R]
    {H₁ : Matrix ι₁ ι₁ R} {H₂ : Matrix ι₂ ι₂ R} {m₁ m₂ : R}
    (h₁ : RepresentsNorm (hermNormForm H₁) m₁)
    (h₂ : RepresentsNorm (hermNormForm H₂) m₂) :
    RepresentsNorm (hermNormForm (Matrix.fromBlocks H₁ 0 0 H₂)) (m₁ + m₂) := by
  rcases h₁ with ⟨x₁, rfl⟩
  rcases h₂ with ⟨x₂, rfl⟩
  exact ⟨Sum.elim x₁ x₂, hermNormForm_fromBlocks H₁ H₂ x₁ x₂⟩

/-- `reflexNorm HΦ` vanishes on `0`. -/
@[scoped simp]
theorem reflexNorm_zero {κ R : Type*} [Fintype κ] [CommRing R]
    (HΦ : Matrix κ κ R) : reflexNorm HΦ 0 = 0 :=
  hermNormForm_zero HΦ

/-- `reflexNorm HΦ` is invariant under negation `v ↦ -v`. -/
theorem reflexNorm_neg {κ R : Type*} [Fintype κ] [CommRing R]
    (HΦ : Matrix κ κ R) (v : κ → R) :
    reflexNorm HΦ (-v) = reflexNorm HΦ v :=
  hermNormForm_neg HΦ v

/-- `reflexNorm HΦ` scales by `c * c` under scalar multiplication `c • v`. -/
theorem reflexNorm_smul {κ R : Type*} [Fintype κ] [CommRing R]
    (HΦ : Matrix κ κ R) (c : R) (v : κ → R) :
    reflexNorm HΦ (c • v) = c * c * reflexNorm HΦ v :=
  hermNormForm_smul HΦ c v

/-- For any diagonal Gram matrix with nonnegative weights `0 ≤ w i` over a strict ordered
commutative ring, `reflexNorm (Matrix.diagonal w) v` is nonnegative for all `v`. -/
theorem reflexNorm_diagonal_nonneg {κ R : Type*} [Fintype κ] [DecidableEq κ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {w : κ → R} (hw : ∀ i : κ, 0 ≤ w i) (v : κ → R) :
    0 ≤ reflexNorm (Matrix.diagonal w) v := by
  rw [reflexNorm, hermNormForm_diagonal]
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (hw i) (mul_self_nonneg (v i))

/-- Positive-semidefinite diagonal reflex forms never represent negative scalars `m < 0`. -/
theorem not_representsNorm_of_neg {κ R : Type*} [Fintype κ] [DecidableEq κ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {w : κ → R} (hw : ∀ i : κ, 0 ≤ w i) {m : R} (hm : m < 0) :
    ¬ RepresentsNorm (reflexNorm (Matrix.diagonal w)) m := by
  rintro ⟨v, rfl⟩
  exact not_le_of_gt hm (reflexNorm_diagonal_nonneg hw v)

/-- `cmPullback` maps constant polynomials `C r` via `algebraMap R K`. -/
@[scoped simp]
theorem cmPullback_C (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] (r : R) :
    cmPullback R K (Polynomial.C r) = algebraMap R K r :=
  Polynomial.eval₂_C (algebraMap R K) 0

/-- `cmPullback` annihilates the deformation parameter `X`. -/
@[scoped simp]
theorem cmPullback_X (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] :
    cmPullback R K Polynomial.X = 0 :=
  Polynomial.eval₂_X (algebraMap R K) 0

/-- Evaluating `localKrPoly c d x` via `cmPullback` isolates `dotProduct d x`. -/
theorem cmPullback_localKrPoly (R K : Type*) {ι : Type*} [Fintype ι]
    [CommRing R] [CommRing K] [Algebra R K] (c d x : ι → R) :
    cmPullback R K (localKrPoly c d x) = algebraMap R K (dotProduct d x) := by
  simp only [localKrPoly, map_add, map_mul, cmPullback_C, cmPullback_X, mul_zero, zero_add]

/-- Evaluating the composite polynomial `krCyclePoly c d H m S` along `cmPullback` yields the image
in `K` of the product of CM obstructions `∏ x ∈ specialShell H m S, dotProduct d x`. -/
theorem cmPullback_krCyclePoly (R K : Type*) {ι : Type*} [Fintype ι]
    [CommRing R] [DecidableEq R] [CommRing K] [Algebra R K]
    (c d : ι → R) (H : Matrix ι ι R) (m : R) (S : Finset (ι → R)) :
    cmPullback R K (krCyclePoly c d H m S) =
      algebraMap R K (∏ x ∈ specialShell H m S, dotProduct d x) := by
  simp only [krCyclePoly, map_prod, cmPullback_localKrPoly]

/-- Membership in `cmSpecialLocus` is membership in `specialShell H m S` with vanishing CM
obstruction `dotProduct d x = 0`. -/
@[scoped simp]
theorem mem_cmSpecialLocus {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    {d : ι → R} {H : Matrix ι ι R} {m : R} {S : Finset (ι → R)} {x : ι → R} :
    x ∈ cmSpecialLocus d H m S ↔ x ∈ specialShell H m S ∧ dotProduct d x = 0 :=
  Finset.mem_filter

/-- On the empty candidate set `∅`, `cmSpecialLocus` is empty. -/
@[scoped simp]
theorem cmSpecialLocus_empty {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    (d : ι → R) (H : Matrix ι ι R) (m : R) :
    cmSpecialLocus d H m ∅ = ∅ := by
  simp only [cmSpecialLocus, specialShell_empty, Finset.filter_empty]

/-- `cmSpecialLocus d H m S` is always a subset of `specialShell H m S`. -/
theorem cmSpecialLocus_subset {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    (d : ι → R) (H : Matrix ι ι R) (m : R) (S : Finset (ι → R)) :
    cmSpecialLocus d H m S ⊆ specialShell H m S :=
  Finset.filter_subset _ _

private theorem cm_obstruction_ne_zero {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommRing R] [DecidableEq R] {d : ι → R} {H : Matrix ι ι R} {HΦ : Matrix κ κ R}
    {lift : (ι → R) → (κ → R)} {m : R} {S : Finset (ι → R)}
    (hiso : ∀ x ∈ S, dotProduct d x = 0 → reflexNorm HΦ (lift x) = hermNormForm H x)
    (hunrep : ¬ RepresentsNorm (reflexNorm HΦ) m)
    {x : ι → R} (hx : x ∈ specialShell H m S) :
    dotProduct d x ≠ 0 := by
  intro hd0
  rcases mem_specialShell.mp hx with ⟨hxS, hxnorm⟩
  have href : reflexNorm HΦ (lift x) = m := (hiso x hxS hd0).trans hxnorm
  exact hunrep ⟨lift x, href⟩

/-- **BHKRY Proposition 2.4.1 (Part i: Empty Generic-Fiber CM Special Locus)**: if every special
homomorphism on `Y_{CM}` (`dotProduct d x = 0`) factors isometrically through the reflex space
`HΦ` and `m` is not represented by `reflexNorm HΦ`, then `cmSpecialLocus d H m S = ∅`. -/
theorem cmSpecialLocus_eq_empty {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommRing R] [DecidableEq R] (d : ι → R) (H : Matrix ι ι R) (HΦ : Matrix κ κ R)
    (lift : (ι → R) → (κ → R)) {m : R} (S : Finset (ι → R))
    (hiso : ∀ x ∈ S, dotProduct d x = 0 → reflexNorm HΦ (lift x) = hermNormForm H x)
    (hunrep : ¬ RepresentsNorm (reflexNorm HΦ) m) :
    cmSpecialLocus d H m S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases mem_cmSpecialLocus.mp hx with ⟨hxshell, hd0⟩
  exact cm_obstruction_ne_zero hiso hunrep hxshell hd0

/-- On the empty candidate set `∅`, the integral CM base ideal `cmBaseIdeal` is `⊤`. -/
@[scoped simp]
theorem cmBaseIdeal_empty {ι R : Type*} [Fintype ι] [CommRing R] [DecidableEq R]
    (d : ι → R) (H : Matrix ι ι R) (m : R) :
    cmBaseIdeal d H m ∅ = ⊤ := by
  simp only [cmBaseIdeal, specialShell_empty, Finset.prod_empty, Ideal.span_singleton_one]

/-- Pushing `krCycleIdeal c d H m S` forward along `cmPullback R K` coincides with extending the
integral CM base ideal `cmBaseIdeal d H m S` along `algebraMap R K`. -/
theorem map_cmPullback_krCycleIdeal (R K : Type*) {ι : Type*} [Fintype ι]
    [CommRing R] [DecidableEq R] [CommRing K] [Algebra R K]
    (c d : ι → R) (H : Matrix ι ι R) (m : R) (S : Finset (ι → R)) :
    Ideal.map (cmPullback R K) (krCycleIdeal c d H m S) =
      Ideal.map (algebraMap R K) (cmBaseIdeal d H m S) := by
  simp only [krCycleIdeal, cmBaseIdeal, Ideal.map_span, Set.image_singleton,
    cmPullback_krCyclePoly]

/-- **BHKRY Proposition 2.4.1 (Integral Effective Cartier `0`-Cycle Form)**: over an integral
domain `R`, if `¬ RepresentsNorm (reflexNorm HΦ) m`, then the CM intersection ideal
`cmBaseIdeal d H m S` is itself an effective Cartier ideal (`IsEffCartier`) on `Spec R`. -/
theorem isEffCartier_cmBaseIdeal {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommRing R] [IsDomain R] [DecidableEq R]
    (d : ι → R) (H : Matrix ι ι R) (HΦ : Matrix κ κ R)
    (lift : (ι → R) → (κ → R)) {m : R} (S : Finset (ι → R))
    (hiso : ∀ x ∈ S, dotProduct d x = 0 → reflexNorm HΦ (lift x) = hermNormForm H x)
    (hunrep : ¬ RepresentsNorm (reflexNorm HΦ) m) :
    IsEffCartier (cmBaseIdeal d H m S) := by
  refine ⟨∏ x ∈ specialShell H m S, dotProduct d x, ?_, rfl⟩
  apply isRegElem_prod
  intro x hx
  exact isRegElem_of_ne_zero (cm_obstruction_ne_zero hiso hunrep hx)

/-- Extending `cmBaseIdeal d H m S` to the fraction field `K` of an integral domain `R` produces
the unit ideal `⊤ : Ideal K` whenever `¬ RepresentsNorm (reflexNorm HΦ) m`. -/
theorem cmBaseIdeal_generic_top (R K : Type*) {ι κ : Type*} [Fintype ι] [Fintype κ]
    [CommRing R] [IsDomain R] [DecidableEq R] [Field K] [Algebra R K] [IsFractionRing R K]
    (d : ι → R) (H : Matrix ι ι R) (HΦ : Matrix κ κ R)
    (lift : (ι → R) → (κ → R)) {m : R} (S : Finset (ι → R))
    (hiso : ∀ x ∈ S, dotProduct d x = 0 → reflexNorm HΦ (lift x) = hermNormForm H x)
    (hunrep : ¬ RepresentsNorm (reflexNorm HΦ) m) :
    Ideal.map (algebraMap R K) (cmBaseIdeal d H m S) = ⊤ := by
  rw [cmBaseIdeal, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
  have hprod_reg : IsRegElem (∏ x ∈ specialShell H m S, dotProduct d x) := by
    apply isRegElem_prod
    intro x hx
    exact isRegElem_of_ne_zero (cm_obstruction_ne_zero hiso hunrep hx)
  have hprod_ne : (∏ x ∈ specialShell H m S, dotProduct d x) ≠ 0 :=
    isRegElem_ne_zero hprod_reg
  have hmap_ne : algebraMap R K (∏ x ∈ specialShell H m S, dotProduct d x) ≠ 0 := by
    intro hzero
    rw [← map_zero (algebraMap R K)] at hzero
    exact hprod_ne (IsFractionRing.injective R K hzero)
  exact Ne.isUnit hmap_ne

/-- **BHKRY Proposition 2.4.1 (Part ii: Strict Generic-Fiber Disjointness)**: over the fraction
field `K` of an integral domain `R`, if `¬ RepresentsNorm (reflexNorm HΦ) m`, then the generic-fiber
CM pullback ideal `Ideal.map (cmPullback R K) (krCycleIdeal c d H m S)` equals `⊤ : Ideal K`. -/
theorem cmPullback_generic_disjoint (R K : Type*) {ι κ : Type*} [Fintype ι] [Fintype κ]
    [CommRing R] [IsDomain R] [DecidableEq R] [Field K] [Algebra R K] [IsFractionRing R K]
    (c d : ι → R) (H : Matrix ι ι R) (HΦ : Matrix κ κ R)
    (lift : (ι → R) → (κ → R)) {m : R} (S : Finset (ι → R))
    (hiso : ∀ x ∈ S, dotProduct d x = 0 → reflexNorm HΦ (lift x) = hermNormForm H x)
    (hunrep : ¬ RepresentsNorm (reflexNorm HΦ) m) :
    Ideal.map (cmPullback R K) (krCycleIdeal c d H m S) = ⊤ := by
  rw [map_cmPullback_krCycleIdeal]
  exact cmBaseIdeal_generic_top R K d H HΦ lift S hiso hunrep

/-- Over any characteristic-zero generic field `K` (`[Field K] [CharZero K]`), a nonzero integral
CM obstruction product `∏ dotProduct d x ≠ 0` becomes invertible (`(a : K) * (a : K)⁻¹ = 1`),
forcing `Ideal.map (cmPullback ℤ K) (krCycleIdeal c d H m S) = ⊤`. -/
theorem cmPullback_charZero_disjoint (K : Type*) [Field K] [CharZero K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (c d : ι → ℤ)
    (H : Matrix ι ι ℤ) (HΦ : Matrix κ κ ℤ)
    (lift : (ι → ℤ) → (κ → ℤ)) {m : ℤ} (S : Finset (ι → ℤ))
    (hiso : ∀ x ∈ S, dotProduct d x = 0 → reflexNorm HΦ (lift x) = hermNormForm H x)
    (hunrep : ¬ RepresentsNorm (reflexNorm HΦ) m) :
    Ideal.map (cmPullback ℤ K) (krCycleIdeal c d H m S) = ⊤ := by
  rw [map_cmPullback_krCycleIdeal, cmBaseIdeal, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_eq_top]
  have hprod_reg : IsRegElem (∏ x ∈ specialShell H m S, dotProduct d x) := by
    apply isRegElem_prod
    intro x hx
    exact isRegElem_of_ne_zero (cm_obstruction_ne_zero hiso hunrep hx)
  have hcast_ne : ((∏ x ∈ specialShell H m S, dotProduct d x : ℤ) : K) ≠ 0 :=
    Int.cast_ne_zero.mpr (isRegElem_ne_zero hprod_reg)
  have hinv :
      ((∏ x ∈ specialShell H m S, dotProduct d x : ℤ) : K) *
        ((∏ x ∈ specialShell H m S, dotProduct d x : ℤ) : K)⁻¹ = 1 :=
    mul_inv_cancel₀ hcast_ne
  have hinv' :
      ((∏ x ∈ specialShell H m S, dotProduct d x : ℤ) : K)⁻¹ *
        ((∏ x ∈ specialShell H m S, dotProduct d x : ℤ) : K) = 1 :=
    inv_mul_cancel₀ hcast_ne
  rw [Algebra.algebraMap_eq_smul_one, zsmul_one]
  exact ⟨⟨_, _, hinv, hinv'⟩, rfl⟩

/-- **Characteristic-`p` Concentration**: if `(p : ℤ)` divides the CM obstruction `dotProduct d x₀`
of a special homomorphism `x₀ ∈ specialShell H m S`, then reducing `cmBaseIdeal d H m S` modulo `p`
cuts out the zero ideal `⊥ : Ideal (ZMod p)` (which is proper whenever `2 ≤ p`). -/
theorem cmBaseIdeal_modP_eq_bot {ι : Type*} [Fintype ι] (p : ℕ) (d : ι → ℤ)
    (H : Matrix ι ι ℤ) (m : ℤ) {S : Finset (ι → ℤ)} {x₀ : ι → ℤ}
    (hx₀ : x₀ ∈ specialShell H m S) (hdvd : (p : ℤ) ∣ dotProduct d x₀) :
    Ideal.map (Int.castRingHom (ZMod p)) (cmBaseIdeal d H m S) = ⊥ := by
  classical
  rw [cmBaseIdeal, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_bot]
  have hdvd_prod : (p : ℤ) ∣ ∏ x ∈ specialShell H m S, dotProduct d x :=
    dvd_trans hdvd (Finset.dvd_prod_of_mem _ hx₀)
  rw [Int.coe_castRingHom]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_prod

/-! ### Explicit Quadratic Non-Representation, Ground Realizations, and Sharpness -/

/-- Positive-definite Gaussian Gram matrix `diag(1, 1)` on `Fin 2 → ℤ` representing `x₀² + x₁²`. -/
def gaussGram : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.diagonal ![1, 1]

/-- Positive-definite Eisenstein-type Gram matrix `diag(1, 3)` on `Fin 2 → ℤ` representing
`x₀² + 3 x₁²`. -/
def eisenGram : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.diagonal ![1, 3]

/-- Indefinite signature `(1, 1)` Gram matrix `diag(1, -1)` on `Fin 2 → ℤ` representing
`x₀² - x₁²`. -/
def indefGram : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.diagonal ![1, -1]

/-- Closed finite lattice test box in `Fin 2 → ℤ` for explicit ground-shell evaluations. -/
def stdLatticeBox : Finset (Fin 2 → ℤ) :=
  {0, ![1, 0], ![0, 1], ![1, 1], ![2, 0], ![2, 1], ![1, 2]}

/-- `reflexNorm gaussGram x` evaluates to `x 0 ^ 2 + x 1 ^ 2`. -/
theorem gaussGram_norm_eq (x : Fin 2 → ℤ) :
    reflexNorm gaussGram x = x 0 ^ 2 + x 1 ^ 2 := by
  rw [reflexNorm, gaussGram, hermNormForm_diagonal, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `gaussGram` is unimodular with determinant `1`. -/
theorem gaussGram_det_isUnit : gaussGram.det = 1 ∧ IsUnit gaussGram.det := by
  have hdet : gaussGram.det = 1 := by
    rw [gaussGram, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  exact ⟨hdet, hdet.symm ▸ isUnit_one⟩

private theorem sq_add_sq_zmod4 : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ 3 := by
  decide

/-- The Gaussian reflex norm `x₀² + x₁²` never represents integers `m ≡ 3 (mod 4)`. -/
theorem not_representsNorm_gauss_mod4 {m : ℤ} (hm : m % 4 = 3) :
    ¬ RepresentsNorm (reflexNorm gaussGram) m := by
  rintro ⟨x, hx⟩
  rw [gaussGram_norm_eq] at hx
  have hm_decomp : m = 3 + 4 * (m / 4) := by
    omega
  have hcast : ((x 0 ^ 2 + x 1 ^ 2 : ℤ) : ZMod 4) = ((3 + 4 * (m / 4) : ℤ) : ZMod 4) :=
    congrArg Int.cast (hx.trans hm_decomp)
  push_cast at hcast
  have hfour : (4 : ZMod 4) = 0 := by
    decide
  rw [hfour, zero_mul, add_zero] at hcast
  exact sq_add_sq_zmod4 (x 0 : ZMod 4) (x 1 : ZMod 4) hcast

/-- Infinitely many strictly positive integers `4 k + 3` are unrepresented by `gaussGram`. -/
theorem infinite_unrep_gauss (k : ℕ) :
    0 < (4 * (k : ℤ) + 3) ∧
      ¬ RepresentsNorm (reflexNorm gaussGram) (4 * (k : ℤ) + 3) := by
  refine ⟨by omega, not_representsNorm_gauss_mod4 ?_⟩
  omega

/-- Closed ground non-representation: `3` is not represented by `gaussGram` (`x₀² + x₁² ≠ 3`). -/
theorem gauss_three_unrepresented : ¬ RepresentsNorm (reflexNorm gaussGram) 3 :=
  not_representsNorm_gauss_mod4 (by norm_num)

/-- Closed ground representation: `5 = 2² + 1²` is represented by `gaussGram` at `![2, 1]`. -/
theorem representsNorm_gauss_five : RepresentsNorm (reflexNorm gaussGram) 5 := by
  refine ⟨![2, 1], ?_⟩
  rw [gaussGram_norm_eq]
  norm_num

/-- Modulo `5`, the Gaussian Gram matrix becomes isotropic at `![2, 1]` (`2² + 1² ≡ 0 (mod 5)`). -/
theorem gauss_mod5_isotropic :
    hermNormForm (gaussGram.map (Int.castRingHom (ZMod 5))) ![2, 1] = 0 := by
  have hvec : (![2, 1] : Fin 2 → ZMod 5) = Int.castRingHom (ZMod 5) ∘ (![2, 1] : Fin 2 → ℤ) := by
    funext i
    fin_cases i
    · rfl
    · rfl
  rw [hvec, hermNormForm_map, ← reflexNorm, gaussGram_norm_eq]
  decide

/-- `reflexNorm eisenGram x` evaluates to `x 0 ^ 2 + 3 * x 1 ^ 2`. -/
theorem eisenGram_norm_eq (x : Fin 2 → ℤ) :
    reflexNorm eisenGram x = x 0 ^ 2 + 3 * x 1 ^ 2 := by
  rw [reflexNorm, eisenGram, hermNormForm_diagonal, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `eisenGram` has determinant `3`, which is non-unit over `ℤ` (ramified at `p = 3`). -/
theorem eisenGram_det_ramified : eisenGram.det = 3 ∧ ¬ IsUnit eisenGram.det := by
  have hdet : eisenGram.det = 3 := by
    rw [eisenGram, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  refine ⟨hdet, ?_⟩
  rw [hdet, Int.isUnit_iff]
  omega

private theorem sq_ne_two_zmod3 : ∀ a : ZMod 3, a ^ 2 ≠ 2 := by
  decide

/-- The form `x₀² + 3 x₁²` never represents integers `m ≡ 2 (mod 3)`. -/
theorem not_representsNorm_eisen_mod3 {m : ℤ} (hm : m % 3 = 2) :
    ¬ RepresentsNorm (reflexNorm eisenGram) m := by
  rintro ⟨x, hx⟩
  rw [eisenGram_norm_eq] at hx
  have hm_decomp : m = 2 + 3 * (m / 3) := by
    omega
  have hcast :
      ((x 0 ^ 2 + 3 * x 1 ^ 2 : ℤ) : ZMod 3) = ((2 + 3 * (m / 3) : ℤ) : ZMod 3) :=
    congrArg Int.cast (hx.trans hm_decomp)
  push_cast at hcast
  have hthree : (3 : ZMod 3) = 0 := by
    decide
  simp only [hthree, zero_mul, add_zero] at hcast
  exact sq_ne_two_zmod3 (x 0 : ZMod 3) hcast

/-- Infinitely many strictly positive integers `3 k + 2` are unrepresented by `eisenGram`. -/
theorem infinite_unrep_eisen (k : ℕ) :
    0 < (3 * (k : ℤ) + 2) ∧
      ¬ RepresentsNorm (reflexNorm eisenGram) (3 * (k : ℤ) + 2) := by
  refine ⟨by omega, not_representsNorm_eisen_mod3 ?_⟩
  omega

/-- Closed ground non-representation: `2` is not represented by `eisenGram`
(`x₀² + 3 x₁² ≠ 2`). -/
theorem eisen_two_unrepresented : ¬ RepresentsNorm (reflexNorm eisenGram) 2 :=
  not_representsNorm_eisen_mod3 (by norm_num)

/-- Closed ground representation: `7 = 2² + 3 · 1²` is represented by `eisenGram` at `![2, 1]`. -/
theorem representsNorm_eisen_seven : RepresentsNorm (reflexNorm eisenGram) 7 := by
  refine ⟨![2, 1], ?_⟩
  rw [eisenGram_norm_eq]
  norm_num

/-- Modulo `7`, `eisenGram` becomes isotropic at `![2, 1]` (`2² + 3 · 1² ≡ 0 (mod 7)`). -/
theorem eisen_mod7_isotropic :
    hermNormForm (eisenGram.map (Int.castRingHom (ZMod 7))) ![2, 1] = 0 := by
  have hvec : (![2, 1] : Fin 2 → ZMod 7) = Int.castRingHom (ZMod 7) ∘ (![2, 1] : Fin 2 → ℤ) := by
    funext i
    fin_cases i
    · rfl
    · rfl
  rw [hvec, hermNormForm_map, ← reflexNorm, eisenGram_norm_eq]
  decide

/-- `hermNormForm indefGram x` evaluates to the signature `(1, 1)` form `x 0 ^ 2 - x 1 ^ 2`. -/
theorem indefGram_norm_eq (x : Fin 2 → ℤ) :
    hermNormForm indefGram x = x 0 ^ 2 - x 1 ^ 2 := by
  rw [indefGram, hermNormForm_diagonal, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `indefGram` is unimodular over `ℤ` with determinant `-1`. -/
theorem indefGram_det_isUnit : indefGram.det = -1 ∧ IsUnit indefGram.det := by
  have hdet : indefGram.det = -1 := by
    rw [indefGram, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  refine ⟨hdet, ?_⟩
  rw [hdet, Int.isUnit_iff]
  exact Or.inr rfl

/-- The indefinite signature `(1, 1)` form `indefGram` represents every odd integer `2 k + 1` via
`![k + 1, k]`. -/
theorem representsNorm_indef_odd (k : ℤ) :
    RepresentsNorm (hermNormForm indefGram) (2 * k + 1) := by
  refine ⟨![k + 1, k], ?_⟩
  rw [indefGram_norm_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Both `0` and `![2, 1]` belong to the finite test shell `stdLatticeBox`. -/
theorem mem_stdLatticeBox_anchors :
    (0 : Fin 2 → ℤ) ∈ stdLatticeBox ∧ (![2, 1] : Fin 2 → ℤ) ∈ stdLatticeBox := by
  simp only [stdLatticeBox, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  exact ⟨trivial, trivial⟩

/-- On `stdLatticeBox`, the norm-`3` special shell of `indefGram` is the singleton `{![2, 1]}`. -/
theorem specialShell_indef_three :
    specialShell indefGram 3 stdLatticeBox = {![2, 1]} := by
  ext x
  rw [mem_specialShell, Finset.mem_singleton]
  constructor
  · rintro ⟨hx_mem, hx_norm⟩
    rw [indefGram_norm_eq] at hx_norm
    simp only [stdLatticeBox, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at hx_norm
    · norm_num at hx_norm
    · norm_num at hx_norm
    · norm_num at hx_norm
    · norm_num at hx_norm
    · rfl
    · norm_num at hx_norm
  · rintro rfl
    refine ⟨mem_stdLatticeBox_anchors.2, ?_⟩
    rw [indefGram_norm_eq]
    norm_num

/-- Closed ground realization over `Polynomial ℤ`: at `m = 3 > 0`, `krCycleIdeal` for `indefGram`
on `stdLatticeBox` with jet `![1, 2]` and CM obstruction `![1, 1]` is a proper effective Cartier
divisor (`IsEffCartier` and `≠ ⊤`). -/
theorem krCycleIdeal_indef_three :
    IsEffCartier (krCycleIdeal ![1, 2] ![1, 1] indefGram 3 stdLatticeBox) ∧
      krCycleIdeal ![1, 2] ![1, 1] indefGram 3 stdLatticeBox ≠ ⊤ := by
  have hjet21 : dotProduct (![1, 2] : Fin 2 → ℤ) ![2, 1] ≠ 0 := by
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hmem21 : (![2, 1] : Fin 2 → ℤ) ∈ specialShell indefGram 3 stdLatticeBox := by
    rw [specialShell_indef_three]
    exact Finset.mem_singleton_self _
  refine ⟨?_, krCycleIdeal_ne_top ![1, 2] ![1, 1] indefGram 3 hmem21 hjet21⟩
  rw [krCycleIdeal, krCyclePoly, specialShell_indef_three, Finset.prod_singleton]
  exact isEffCartier_localKrIdeal hjet21

/-- Closed ground BHKRY generic-fiber disjointness over `ℚ`: at `m = 3` (unrepresented by
`gaussGram`), the generic-fiber CM pullback of `krCycleIdeal ![1, 2] ![1, 1] indefGram 3
stdLatticeBox` in `ℚ` is the unit ideal `⊤ : Ideal ℚ`. -/
theorem cmDisjoint_indef_three_rat :
    Ideal.map (cmPullback ℤ ℚ)
      (krCycleIdeal ![1, 2] ![1, 1] indefGram 3 stdLatticeBox) = (⊤ : Ideal ℚ) := by
  rw [map_cmPullback_krCycleIdeal, cmBaseIdeal, specialShell_indef_three, Finset.prod_singleton,
    Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
  have hd21 : dotProduct (![1, 1] : Fin 2 → ℤ) ![2, 1] = 3 := by
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [hd21]
  exact Ne.isUnit (by norm_num : (algebraMap ℤ ℚ 3) ≠ 0)

/-- **Sharpness 1 (`m = 0` Degeneracy)**: at norm `m = 0`, the zero homomorphism `0` survives in
`specialShell` with vanishing equation `0 : Polynomial ℚ`, so `𝒵(0)` fails both `IsRegElem` and
`IsEffCartier`. -/
theorem sharp_zero_norm_not_cartier :
    ¬ IsRegElem
        (krCyclePoly (![1, 2] : Fin 2 → ℚ) ![0, 0]
          (gaussGram.map (Int.castRingHom ℚ)) 0 {0}) ∧
      ¬ IsEffCartier
          (krCycleIdeal (![1, 2] : Fin 2 → ℚ) ![0, 0]
            (gaussGram.map (Int.castRingHom ℚ)) 0 {0}) := by
  have hshell :
      specialShell (gaussGram.map (Int.castRingHom ℚ)) 0 ({0} : Finset (Fin 2 → ℚ)) = {0} := by
    ext x
    simp only [mem_specialShell, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hx.symm ▸ hermNormForm_zero _⟩⟩
  have hpoly :
      krCyclePoly (![1, 2] : Fin 2 → ℚ) ![0, 0]
        (gaussGram.map (Int.castRingHom ℚ)) 0 {0} = 0 := by
    rw [krCyclePoly, hshell, Finset.prod_singleton, localKrPoly_zero]
  refine ⟨?_, ?_⟩
  · rw [hpoly]
    intro hreg
    exact isRegElem_ne_zero hreg rfl
  · rintro ⟨f, hf_reg, hf_span⟩
    rw [krCycleIdeal, hpoly, Ideal.span_singleton_zero] at hf_span
    have hf0 : f = 0 := by
      have hmem : f ∈ (⊥ : Ideal (Polynomial ℚ)) := by
        rw [hf_span]
        exact Ideal.subset_span (Set.mem_singleton f)
      exact Ideal.mem_bot.mp hmem
    exact isRegElem_ne_zero hf_reg hf0

/-- **Sharpness 2 (Represented Norm Intersects Generic CM Locus)**: when `m = 5` is represented by
`gaussGram` at `![2, 1]` with vanishing CM obstruction `dotProduct ![1, -2] ![2, 1] = 0`,
`cmSpecialLocus` is nonempty and generic-fiber disjointness fails (`Ideal.map ... ≠ ⊤`). -/
theorem sharp_represented_intersects_cm :
    (cmSpecialLocus ![1, -2] gaussGram 5 stdLatticeBox).Nonempty ∧
      Ideal.map (cmPullback ℤ ℚ)
        (krCycleIdeal ![1, 2] ![1, -2] gaussGram 5 stdLatticeBox) ≠ (⊤ : Ideal ℚ) := by
  have h21_shell : (![2, 1] : Fin 2 → ℤ) ∈ specialShell gaussGram 5 stdLatticeBox := by
    rw [mem_specialShell]
    refine ⟨mem_stdLatticeBox_anchors.2, ?_⟩
    rw [← reflexNorm, gaussGram_norm_eq]
    norm_num
  have hd0 : dotProduct (![1, -2] : Fin 2 → ℤ) ![2, 1] = 0 := by
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨⟨![2, 1], mem_cmSpecialLocus.mpr ⟨h21_shell, hd0⟩⟩, ?_⟩
  rw [map_cmPullback_krCycleIdeal, cmBaseIdeal]
  have hprod0 : (∏ x ∈ specialShell gaussGram 5 stdLatticeBox, dotProduct ![1, -2] x) = 0 :=
    Finset.prod_eq_zero h21_shell hd0
  rw [hprod0, Ideal.span_singleton_zero, Ideal.map_bot]
  exact bot_ne_top

/-- **Sharpness 3 (Special Fiber Mod-`p` Intersection)**: at `m = 3`, even though `gaussGram` does
not represent `3` and the generic-fiber CM pullback in `ℚ` is `⊤`, the mod-`3` special fiber
pullback in `ZMod 3` is `⊥ ≠ ⊤`. -/
theorem sharp_special_fiber_intersects :
    Ideal.map (cmPullback ℤ ℚ)
        (krCycleIdeal ![1, 2] ![1, 1] indefGram 3 stdLatticeBox) = (⊤ : Ideal ℚ) ∧
      Ideal.map (Int.castRingHom (ZMod 3))
        (cmBaseIdeal ![1, 1] indefGram 3 stdLatticeBox) ≠ (⊤ : Ideal (ZMod 3)) := by
  refine ⟨cmDisjoint_indef_three_rat, ?_⟩
  have h21 : (![2, 1] : Fin 2 → ℤ) ∈ specialShell indefGram 3 stdLatticeBox := by
    rw [specialShell_indef_three]
    exact Finset.mem_singleton_self _
  have hdvd : (3 : ℤ) ∣ dotProduct (![1, 1] : Fin 2 → ℤ) ![2, 1] := by
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [cmBaseIdeal_modP_eq_bot 3 ![1, 1] indefGram 3 h21 hdvd]
  have hnt : Nontrivial (ZMod 3) := by
    infer_instance
  exact bot_ne_top

/-- **Sharpness 4 (Zero-Divisor Failure in Non-Domains)**: in `ZMod 6`, `(2 : ZMod 6) * 3 = 0` with
`3 ≠ 0`, so `(2 : ZMod 6)` fails `IsRegElem` and `Ideal.span {(2 : ZMod 6)}` fails `IsEffCartier`
under every possible choice of generator. -/
theorem sharp_zero_divisor_not_cartier :
    ¬ IsRegElem (2 : ZMod 6) ∧ ¬ IsEffCartier (Ideal.span {(2 : ZMod 6)}) := by
  have hmul0 : (2 : ZMod 6) * 3 = 0 := by
    decide
  have h3ne : (3 : ZMod 6) ≠ 0 := by
    decide
  refine ⟨?_, ?_⟩
  · intro hreg
    exact h3ne ((isRegElem_iff_mul_eq_zero (2 : ZMod 6)).mp hreg 3 hmul0)
  · rintro ⟨f, hf_reg, hf_span⟩
    have hf_mem : f ∈ Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6)) := by
      rw [hf_span]
      exact Ideal.subset_span (Set.mem_singleton f)
    rcases Ideal.mem_span_singleton.mp hf_mem with ⟨r, rfl⟩
    have hf3 : (2 : ZMod 6) * r * 3 = 0 := by
      calc
        (2 : ZMod 6) * r * 3 = r * ((2 : ZMod 6) * 3) := by ring
        _ = r * 0 := by rw [hmul0]
        _ = 0 := mul_zero r
    exact h3ne ((isRegElem_iff_mul_eq_zero ((2 : ZMod 6) * r)).mp hf_reg 3 hf3)

/-- **Sharpness 5 (Indefinite vs Positive-Definite Parity Contrast)**: indefinite signature `(1, 1)`
`indefGram` (`x₀² - x₁²`) represents `3 = 2² - 1²`, whereas positive-definite `gaussGram`
(`x₀² + x₁²`) fails to represent `3`. -/
theorem sharp_indef_represents_three :
    RepresentsNorm (hermNormForm indefGram) 3 ∧
      ¬ RepresentsNorm (reflexNorm gaussGram) 3 :=
  ⟨by simpa only [ (by norm_num : (2 : ℤ) * 1 + 1 = 3) ] using representsNorm_indef_odd 1,
    gauss_three_unrepresented⟩

/-- **Sharpness 6 (Negative Norms Represented by Indefinite Forms Only)**: `indefGram` represents
`-3 = 1² - 2²`, whereas positive-definite `gaussGram` and `eisenGram` never represent `-3`. -/
theorem sharp_pos_def_no_neg :
    RepresentsNorm (hermNormForm indefGram) (-3) ∧
      ¬ RepresentsNorm (reflexNorm gaussGram) (-3) ∧
      ¬ RepresentsNorm (reflexNorm eisenGram) (-3) := by
  have hindef : RepresentsNorm (hermNormForm indefGram) (-3) := by
    refine ⟨![1, 2], ?_⟩
    rw [indefGram_norm_eq]
    norm_num
  have hw_gauss : ∀ i : Fin 2, 0 ≤ (![1, 1] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · norm_num
    · norm_num
  have hw_eisen : ∀ i : Fin 2, 0 ≤ (![1, 3] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · norm_num
    · norm_num
  exact ⟨hindef,
    not_representsNorm_of_neg hw_gauss (by norm_num),
    not_representsNorm_of_neg hw_eisen (by norm_num)⟩

end AlgebraicGeometry.ArakelovGeometry.CartierSpecialDv
