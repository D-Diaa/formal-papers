module

public import PaperLib.Analysis.TotalPositivity.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Coefficientwise Partial Orders on Polynomial, Power Series, and Laurent Rings

This module equips additive monoid algebras `AddMonoidAlgebra R G`, univariate polynomials `R[X]`,
multivariate polynomials `MvPolynomial σ R`, univariate formal power series `R⟦X⟧`, univariate
Laurent polynomials `R[T;T⁻¹]`, and multivariate Laurent polynomials `AddMonoidAlgebra R (σ →₀ ℤ)`
with their canonical **coefficientwise partial order**, under which two elements satisfy `p ≤ q`
if and only if every coefficient of `p` is at most the corresponding coefficient of `q`.

When the base semiring `R` satisfies `IsOrderedRing R`, each of these rings becomes an
`IsOrderedRing` under the coefficientwise order. Crucially, unlike a linear order or a
square-positive order, squares need not be nonnegative in the coefficientwise order: for example,
`(1 - X) ^ 2 = 1 - 2 X + X ^ 2` fails `0 ≤ (1 - X) ^ 2` in `ℤ[X]`.

To avoid colliding with any other partial orders on these types, all `PartialOrder` and
`IsOrderedRing` instances are registered exclusively in the scope `CoeffwiseOrder`
(activated via `open scoped CoeffwiseOrder`).

We also establish:
* monotonicity and nonnegativity of polynomial evaluation (`Polynomial.eval`, `Polynomial.aeval`,
  `Polynomial.evalRingHom`, `MvPolynomial.eval`, `MvPolynomial.aeval`, `MvPolynomial.eval₂Hom`)
  and coefficient-ring maps (`Polynomial.map`, `MvPolynomial.map`);
* order-preserving and order-reflecting embeddings `Polynomial.toLaurent : R[X] →+* R[T;T⁻¹]`,
  `MvPolynomial.toMvLaurent : MvPolynomial σ R →+* AddMonoidAlgebra R (σ →₀ ℤ)`, and the canonical
  coercion `R[X] → R⟦X⟧`, together with nonnegativity of inverse monomials in Laurent rings;
* ring-homomorphism transfer (both forward via nonnegativity-preserving maps and backward via
  nonnegativity-reflecting maps) for `Matrix.IsTotallyNonnegOfOrder`, `Matrix.IsTotallyNonnegRect`,
  and `Matrix.IsTotallyNonneg`;
* concrete non-degenerate witnesses illustrating both failure of square-positivity and
  nonnegativity of explicit squares in `ℤ[X]` and `MvPolynomial (Fin 2) ℤ`.

All proofs use only standard Lean axioms.
-/

public section

open scoped Polynomial LaurentPolynomial PowerSeries

/-! ### 1. Additive monoid algebras `AddMonoidAlgebra R G` -/

namespace AddMonoidAlgebra

section PartialOrder

variable {R G : Type*} [Semiring R] [PartialOrder R]

/-- The coefficientwise partial order on `AddMonoidAlgebra R G`:
`p ≤ q` holds iff `p.coeff g ≤ q.coeff g` for every `g : G`.
Registered exclusively in the `CoeffwiseOrder` scope. -/
@[expose, instance_reducible]
def coeffwisePartialOrder : PartialOrder (AddMonoidAlgebra R G) where
  le p q := ∀ g, p.coeff g ≤ q.coeff g
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ g := le_trans (h₁ g) (h₂ g)
  le_antisymm _ _ h₁ h₂ :=
    AddMonoidAlgebra.ext (Finsupp.ext fun g ↦ le_antisymm (h₁ g) (h₂ g))

scoped[CoeffwiseOrder] attribute [instance] AddMonoidAlgebra.coeffwisePartialOrder

/-- Definitional unfolding of `AddMonoidAlgebra.coeffwisePartialOrder`. -/
theorem coeffwisePartialOrder_def :
    (coeffwisePartialOrder : PartialOrder (AddMonoidAlgebra R G)) =
      { le := fun p q ↦ ∀ g, p.coeff g ≤ q.coeff g
        le_refl := fun _ _ ↦ le_rfl
        le_trans := fun _ _ _ h₁ h₂ g ↦ le_trans (h₁ g) (h₂ g)
        le_antisymm := fun _ _ h₁ h₂ ↦
          AddMonoidAlgebra.ext (Finsupp.ext fun g ↦ le_antisymm (h₁ g) (h₂ g)) } :=
  rfl

/-- Explicit characterization of `≤` for `AddMonoidAlgebra.coeffwisePartialOrder`. -/
theorem coeffwisePartialOrder_le_iff {p q : AddMonoidAlgebra R G} :
    (let _ := coeffwisePartialOrder (R := R) (G := G); p ≤ q) ↔
      ∀ g, p.coeff g ≤ q.coeff g :=
  Iff.rfl

section Scoped

open scoped CoeffwiseOrder

/-- Coefficientwise characterization of `≤` on `AddMonoidAlgebra R G`. -/
theorem le_iff_coeff_le {p q : AddMonoidAlgebra R G} :
    p ≤ q ↔ ∀ g, p.coeff g ≤ q.coeff g :=
  Iff.rfl

/-- Coefficientwise characterization of `0 ≤ p` on `AddMonoidAlgebra R G`. -/
theorem nonneg_iff_coeff_nonneg {p : AddMonoidAlgebra R G} :
    0 ≤ p ↔ ∀ g, 0 ≤ p.coeff g := by
  simp [le_iff_coeff_le]

/-- A single monomial `AddMonoidAlgebra.single g r` is coefficientwise nonnegative iff `0 ≤ r`. -/
theorem single_nonneg_iff {g : G} {r : R} :
    0 ≤ (AddMonoidAlgebra.single g r : AddMonoidAlgebra R G) ↔ 0 ≤ r := by
  classical
  rw [nonneg_iff_coeff_nonneg]
  constructor
  · intro h
    simpa using h g
  · intro hr g'
    by_cases hgg' : g = g'
    · subst hgg'
      simpa using hr
    · simp [hgg']

/-- A single monomial with nonnegative coefficient is coefficientwise nonnegative. -/
theorem single_nonneg {g : G} {r : R} (hr : 0 ≤ r) :
    0 ≤ (AddMonoidAlgebra.single g r : AddMonoidAlgebra R G) :=
  single_nonneg_iff.mpr hr

end Scoped

end PartialOrder

section OrderedRing

open scoped CoeffwiseOrder

/-- Under the coefficientwise partial order, `AddMonoidAlgebra R G` over an ordered semiring `R`
and additive monoid `G` is an `IsOrderedRing`. Registered in `CoeffwiseOrder`. -/
theorem coeffwiseIsOrderedRing {R G : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [AddMonoid G] : IsOrderedRing (AddMonoidAlgebra R G) where
  add_le_add_left _ _ h c g := by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_le_add_left (h g) (c.coeff g)
  zero_le_one := by
    rw [AddMonoidAlgebra.one_def, single_nonneg_iff]
    exact zero_le_one
  mul_le_mul_of_nonneg_left a ha b c hbc m := by
    classical
    simp only [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    set S : Finset G := b.coeff.support ∪ c.coeff.support
    have hb :
        ∀ m₁,
          ∑ m₂ ∈ b.coeff.support, (if m₁ + m₂ = m then a.coeff m₁ * b.coeff m₂ else 0) =
          ∑ m₂ ∈ S, (if m₁ + m₂ = m then a.coeff m₁ * b.coeff m₂ else 0) := fun m₁ ↦
      Finset.sum_subset Finset.subset_union_left fun m₂ _ hm₂ ↦ by
        simp [Finsupp.notMem_support_iff.mp hm₂]
    have hc :
        ∀ m₁,
          ∑ m₂ ∈ c.coeff.support, (if m₁ + m₂ = m then a.coeff m₁ * c.coeff m₂ else 0) =
          ∑ m₂ ∈ S, (if m₁ + m₂ = m then a.coeff m₁ * c.coeff m₂ else 0) := fun m₁ ↦
      Finset.sum_subset Finset.subset_union_right fun m₂ _ hm₂ ↦ by
        simp [Finsupp.notMem_support_iff.mp hm₂]
    simp_rw [hb, hc]
    refine Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hbc m₂) (nonneg_iff_coeff_nonneg.mp ha m₁)
    · exact le_rfl
  mul_le_mul_of_nonneg_right a ha b c hbc m := by
    classical
    simp only [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    set S : Finset G := b.coeff.support ∪ c.coeff.support
    have hb :
        ∑ m₁ ∈ b.coeff.support,
          ∑ m₂ ∈ a.coeff.support, (if m₁ + m₂ = m then b.coeff m₁ * a.coeff m₂ else 0) =
        ∑ m₁ ∈ S,
          ∑ m₂ ∈ a.coeff.support, (if m₁ + m₂ = m then b.coeff m₁ * a.coeff m₂ else 0) :=
      Finset.sum_subset Finset.subset_union_left fun m₁ _ hm₁ ↦ by
        simp [Finsupp.notMem_support_iff.mp hm₁]
    have hc :
        ∑ m₁ ∈ c.coeff.support,
          ∑ m₂ ∈ a.coeff.support, (if m₁ + m₂ = m then c.coeff m₁ * a.coeff m₂ else 0) =
        ∑ m₁ ∈ S,
          ∑ m₂ ∈ a.coeff.support, (if m₁ + m₂ = m then c.coeff m₁ * a.coeff m₂ else 0) :=
      Finset.sum_subset Finset.subset_union_right fun m₁ _ hm₁ ↦ by
        simp [Finsupp.notMem_support_iff.mp hm₁]
    rw [hb, hc]
    refine Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hbc m₁) (nonneg_iff_coeff_nonneg.mp ha m₂)
    · exact le_rfl

scoped[CoeffwiseOrder] attribute [instance] AddMonoidAlgebra.coeffwiseIsOrderedRing

/-- Pushing forward along any map of exponent sets preserves coefficientwise nonnegativity
when addition is monotone. -/
theorem mapDomain_nonneg {R G H : Type*} [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]
    {f : G → H} {p : AddMonoidAlgebra R G} (hp : 0 ≤ p) :
    0 ≤ p.mapDomain f := by
  classical
  rw [nonneg_iff_coeff_nonneg] at hp ⊢
  intro h
  rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun g _ ↦ by
    rw [Finsupp.single_apply]
    split_ifs
    · exact hp g
    · exact le_rfl

/-- Pushing forward along an injective map of exponent sets both preserves and reflects
coefficientwise nonnegativity. -/
theorem mapDomain_nonneg_iff {R G H : Type*} [Semiring R] [PartialOrder R]
    {f : G → H} (hf : Function.Injective f) {p : AddMonoidAlgebra R G} :
    0 ≤ p.mapDomain f ↔ 0 ≤ p := by
  classical
  rw [nonneg_iff_coeff_nonneg, nonneg_iff_coeff_nonneg]
  constructor
  · intro h g
    have hg := h (f g)
    rw [AddMonoidAlgebra.coeff_mapDomain,
      Finsupp.mapDomain_apply' Set.univ p.coeff (Set.subset_univ _) hf.injOn (Set.mem_univ g)] at hg
    exact hg
  · intro hp h
    by_cases hex : ∃ g, f g = h
    · rcases hex with ⟨g, rfl⟩
      rw [AddMonoidAlgebra.coeff_mapDomain,
        Finsupp.mapDomain_apply' Set.univ p.coeff (Set.subset_univ _) hf.injOn (Set.mem_univ g)]
      exact hp g
    · rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_of_notMem_range]
      exact hex

end OrderedRing

end AddMonoidAlgebra

/-! ### 2. Univariate polynomials `Polynomial R` -/

namespace Polynomial

section PartialOrder

variable {R : Type*} [Semiring R] [PartialOrder R]

/-- The coefficientwise partial order on univariate polynomials `R[X]`:
`p ≤ q` holds iff `p.coeff n ≤ q.coeff n` for all `n : ℕ`.
Registered exclusively in the `CoeffwiseOrder` scope. -/
@[expose, instance_reducible]
def coeffwisePartialOrder : PartialOrder R[X] where
  le p q := ∀ n, p.coeff n ≤ q.coeff n
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ n := le_trans (h₁ n) (h₂ n)
  le_antisymm _ _ h₁ h₂ := AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ le_antisymm (h₁ n) (h₂ n)

scoped[CoeffwiseOrder] attribute [instance] Polynomial.coeffwisePartialOrder

/-- Definitional unfolding of `Polynomial.coeffwisePartialOrder`. -/
theorem coeffwisePartialOrder_def :
    (coeffwisePartialOrder : PartialOrder R[X]) =
      { le := fun p q ↦ ∀ n, p.coeff n ≤ q.coeff n
        le_refl := fun _ _ ↦ le_rfl
        le_trans := fun _ _ _ h₁ h₂ n ↦ le_trans (h₁ n) (h₂ n)
        le_antisymm := fun _ _ h₁ h₂ ↦
          AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ le_antisymm (h₁ n) (h₂ n) } :=
  rfl

/-- Explicit characterization of `≤` for `Polynomial.coeffwisePartialOrder`. -/
theorem coeffwisePartialOrder_le_iff {p q : R[X]} :
    (let _ := coeffwisePartialOrder (R := R); p ≤ q) ↔ ∀ n, p.coeff n ≤ q.coeff n :=
  Iff.rfl

section Scoped

open scoped CoeffwiseOrder

/-- Coefficientwise characterization of `≤` on `R[X]`. -/
theorem le_iff_coeff_le {p q : R[X]} :
    p ≤ q ↔ ∀ n, p.coeff n ≤ q.coeff n :=
  Iff.rfl

/-- Coefficientwise characterization of `0 ≤ p` on `R[X]`. -/
theorem nonneg_iff_coeff_nonneg {p : R[X]} :
    0 ≤ p ↔ ∀ n, 0 ≤ p.coeff n := by
  simp [le_iff_coeff_le]

/-- A constant polynomial `C r` is coefficientwise nonnegative iff `0 ≤ r`. -/
theorem C_nonneg_iff {r : R} :
    0 ≤ (Polynomial.C r : R[X]) ↔ 0 ≤ r := by
  rw [nonneg_iff_coeff_nonneg]
  constructor
  · intro h
    simpa using h 0
  · intro hr n
    cases n with
    | zero => simpa using hr
    | succ k => simp

/-- A monomial `monomial n r` is coefficientwise nonnegative iff `0 ≤ r`. -/
theorem monomial_nonneg_iff {n : ℕ} {r : R} :
    0 ≤ (Polynomial.monomial n r : R[X]) ↔ 0 ≤ r := by
  rw [nonneg_iff_coeff_nonneg]
  constructor
  · intro h
    simpa using h n
  · intro hr k
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs
    · exact hr
    · exact le_rfl

/-- The indeterminate `X : R[X]` is coefficientwise nonnegative whenever `0 ≤ (1 : R)`. -/
theorem X_nonneg [ZeroLEOneClass R] : 0 ≤ (Polynomial.X : R[X]) := by
  rw [nonneg_iff_coeff_nonneg]
  intro n
  rw [Polynomial.coeff_X]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- Every power `X ^ n : R[X]` is coefficientwise nonnegative whenever `0 ≤ (1 : R)`. -/
theorem X_pow_nonneg [ZeroLEOneClass R] (n : ℕ) : 0 ≤ (Polynomial.X : R[X]) ^ n := by
  rw [nonneg_iff_coeff_nonneg]
  intro k
  rw [Polynomial.coeff_X_pow]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- Mapping a coefficientwise nonnegative polynomial by a nonnegativity-preserving ring
homomorphism produces a coefficientwise nonnegative polynomial. -/
theorem map_nonneg_of_nonneg {S : Type*} [Semiring S] [PartialOrder S] {f : R →+* S}
    (hf : ∀ r, 0 ≤ r → 0 ≤ f r) {p : R[X]} (hp : 0 ≤ p) : 0 ≤ p.map f := by
  rw [nonneg_iff_coeff_nonneg] at hp ⊢
  intro n
  rw [Polynomial.coeff_map]
  exact hf _ (hp n)

/-- Embedding `R[X]` into `R[T;T⁻¹]` via `Polynomial.toLaurent` preserves and reflects
coefficientwise nonnegativity. -/
theorem toLaurent_nonneg_iff {p : R[X]} :
    0 ≤ p.toLaurent ↔ 0 ≤ p := by
  rw [Polynomial.toLaurent_apply]
  exact AddMonoidAlgebra.mapDomain_nonneg_iff Nat.cast_injective

/-- Embedding a coefficientwise nonnegative polynomial into `R[T;T⁻¹]` yields a
coefficientwise nonnegative Laurent polynomial. -/
theorem toLaurent_nonneg {p : R[X]} (hp : 0 ≤ p) : 0 ≤ p.toLaurent :=
  toLaurent_nonneg_iff.mpr hp

end Scoped

end PartialOrder

section OrderedRing

open scoped CoeffwiseOrder

/-- Under the coefficientwise partial order, `R[X]` over an ordered semiring `R` is an
`IsOrderedRing`. Registered in `CoeffwiseOrder`. -/
theorem coeffwiseIsOrderedRing {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] :
    IsOrderedRing R[X] where
  add_le_add_left _ _ h c n := by
    simp only [Polynomial.coeff_add]
    exact add_le_add_left (h n) (c.coeff n)
  zero_le_one := by
    rw [nonneg_iff_coeff_nonneg]
    intro n
    rw [Polynomial.coeff_one]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  mul_le_mul_of_nonneg_left a ha b c hbc n := by
    simp only [Polynomial.coeff_mul]
    exact Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (hbc x.2) (nonneg_iff_coeff_nonneg.mp ha x.1)
  mul_le_mul_of_nonneg_right a ha b c hbc n := by
    simp only [Polynomial.coeff_mul]
    exact Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_right (hbc x.1) (nonneg_iff_coeff_nonneg.mp ha x.2)

scoped[CoeffwiseOrder] attribute [instance] Polynomial.coeffwiseIsOrderedRing

/-- Evaluation at a nonnegative point `x : R` is monotone with respect to the coefficientwise
order on `R[X]`. -/
theorem eval_mono_of_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {p q : R[X]} (hpq : p ≤ q) {x : R} (hx : 0 ≤ x) :
    p.eval x ≤ q.eval x := by
  let N : ℕ := max p.natDegree q.natDegree + 1
  have hpN : p.natDegree < N := Nat.lt_succ_of_le (le_max_left _ _)
  have hqN : q.natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  rw [Polynomial.eval_eq_sum_range' hpN, Polynomial.eval_eq_sum_range' hqN]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hpq i) (pow_nonneg hx i)

/-- Evaluating a coefficientwise nonnegative polynomial at a nonnegative point yields a
nonnegative element. -/
theorem eval_nonneg_of_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {p : R[X]} (hp : 0 ≤ p) {x : R} (hx : 0 ≤ x) :
    0 ≤ p.eval x := by
  simpa using eval_mono_of_nonneg hp hx

/-- Evaluating a coefficientwise nonnegative polynomial via `Polynomial.eval₂` along a
nonnegativity-preserving ring homomorphism at a nonnegative point yields a nonnegative element. -/
theorem eval₂_nonneg_of_nonneg {R S : Type*} [Semiring R] [PartialOrder R]
    [Semiring S] [PartialOrder S] [IsOrderedRing S] {f : R →+* S}
    (hf : ∀ r, 0 ≤ r → 0 ≤ f r) {p : R[X]} (hp : 0 ≤ p) {x : S} (hx : 0 ≤ x) :
    0 ≤ p.eval₂ f x := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hf _ (nonneg_iff_coeff_nonneg.mp hp i)) (pow_nonneg hx i)

/-- Algebra evaluation `Polynomial.aeval` of a coefficientwise nonnegative polynomial at a
nonnegative element yields a nonnegative element whenever `algebraMap R A` preserves `0 ≤ ·`. -/
theorem aeval_nonneg_of_nonneg {R A : Type*} [CommSemiring R] [PartialOrder R]
    [Semiring A] [PartialOrder A] [IsOrderedRing A] [Algebra R A]
    (hAlg : ∀ r : R, 0 ≤ r → 0 ≤ algebraMap R A r) {p : R[X]} (hp : 0 ≤ p)
    {x : A} (hx : 0 ≤ x) :
    0 ≤ Polynomial.aeval x p := by
  rw [Polynomial.aeval_def]
  exact eval₂_nonneg_of_nonneg hAlg hp hx

/-- For a nonnegative `x : R`, `Polynomial.evalRingHom x` maps coefficientwise nonnegative
polynomials to nonnegative elements of `R`. -/
theorem evalRingHom_maps_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {x : R} (hx : 0 ≤ x) {p : R[X]} (hp : 0 ≤ p) :
    0 ≤ Polynomial.evalRingHom x p :=
  eval_nonneg_of_nonneg hp hx

end OrderedRing

end Polynomial

/-! ### 3. Multivariate polynomials `MvPolynomial σ R` and multivariate Laurent embeddings -/

namespace MvPolynomial

section PartialOrder

variable {σ R : Type*} [CommSemiring R] [PartialOrder R]

/-- The coefficientwise partial order on `MvPolynomial σ R`, coinciding definitionally with
`AddMonoidAlgebra.coeffwisePartialOrder`. Registered exclusively in `CoeffwiseOrder`. -/
@[expose, instance_reducible]
def coeffwisePartialOrder : PartialOrder (MvPolynomial σ R) :=
  AddMonoidAlgebra.coeffwisePartialOrder

scoped[CoeffwiseOrder] attribute [instance] MvPolynomial.coeffwisePartialOrder

/-- Definitional unfolding of `MvPolynomial.coeffwisePartialOrder`. -/
theorem coeffwisePartialOrder_def :
    (coeffwisePartialOrder : PartialOrder (MvPolynomial σ R)) =
      AddMonoidAlgebra.coeffwisePartialOrder :=
  rfl

/-- Explicit characterization of `≤` for `MvPolynomial.coeffwisePartialOrder`. -/
theorem coeffwisePartialOrder_le_iff {p q : MvPolynomial σ R} :
    (let _ := coeffwisePartialOrder (σ := σ) (R := R); p ≤ q) ↔
      ∀ m, p.coeff m ≤ q.coeff m :=
  Iff.rfl

section Scoped

open scoped CoeffwiseOrder

/-- Coefficientwise characterization of `≤` on `MvPolynomial σ R`. -/
theorem le_iff_coeff_le {p q : MvPolynomial σ R} :
    p ≤ q ↔ ∀ m, p.coeff m ≤ q.coeff m :=
  Iff.rfl

/-- Coefficientwise characterization of `0 ≤ p` on `MvPolynomial σ R`. -/
theorem nonneg_iff_coeff_nonneg {p : MvPolynomial σ R} :
    0 ≤ p ↔ ∀ m, 0 ≤ p.coeff m :=
  AddMonoidAlgebra.nonneg_iff_coeff_nonneg

/-- A constant multivariate polynomial `C r` is coefficientwise nonnegative iff `0 ≤ r`. -/
theorem C_nonneg_iff {r : R} :
    0 ≤ (MvPolynomial.C r : MvPolynomial σ R) ↔ 0 ≤ r :=
  AddMonoidAlgebra.single_nonneg_iff

/-- A monomial `MvPolynomial.monomial m r` is coefficientwise nonnegative iff `0 ≤ r`. -/
theorem monomial_nonneg_iff {m : σ →₀ ℕ} {r : R} :
    0 ≤ MvPolynomial.monomial m r ↔ 0 ≤ r :=
  AddMonoidAlgebra.single_nonneg_iff

/-- A monomial with nonnegative coefficient is coefficientwise nonnegative. -/
theorem monomial_nonneg {m : σ →₀ ℕ} {r : R} (hr : 0 ≤ r) :
    0 ≤ MvPolynomial.monomial m r :=
  monomial_nonneg_iff.mpr hr

/-- Each variable `MvPolynomial.X i` is coefficientwise nonnegative whenever `0 ≤ (1 : R)`. -/
theorem X_nonneg [ZeroLEOneClass R] (i : σ) :
    0 ≤ (MvPolynomial.X i : MvPolynomial σ R) :=
  monomial_nonneg zero_le_one

/-- Mapping a coefficientwise nonnegative multivariate polynomial along a nonnegativity-preserving
ring homomorphism produces a coefficientwise nonnegative multivariate polynomial. -/
theorem map_nonneg_of_nonneg {S : Type*} [CommSemiring S] [PartialOrder S] {f : R →+* S}
    (hf : ∀ r, 0 ≤ r → 0 ≤ f r) {p : MvPolynomial σ R} (hp : 0 ≤ p) :
    0 ≤ MvPolynomial.map f p := by
  rw [nonneg_iff_coeff_nonneg] at hp ⊢
  intro m
  rw [MvPolynomial.coeff_map]
  exact hf _ (hp m)

end Scoped

end PartialOrder

section OrderedRing

open scoped CoeffwiseOrder

/-- Under the coefficientwise partial order, `MvPolynomial σ R` over an ordered commutative
semiring `R` is an `IsOrderedRing`. Registered in `CoeffwiseOrder`. -/
theorem coeffwiseIsOrderedRing {σ R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R] :
    IsOrderedRing (MvPolynomial σ R) :=
  AddMonoidAlgebra.coeffwiseIsOrderedRing

scoped[CoeffwiseOrder] attribute [instance] MvPolynomial.coeffwiseIsOrderedRing

/-- Evaluating a coefficientwise nonnegative multivariate polynomial via `MvPolynomial.eval₂Hom`
at nonnegative values along a nonnegativity-preserving ring homomorphism yields a nonnegative
element. -/
theorem eval₂Hom_maps_nonneg {σ R S : Type*} [CommSemiring R] [PartialOrder R]
    [CommSemiring S] [PartialOrder S] [IsOrderedRing S] {f : R →+* S}
    (hf : ∀ r, 0 ≤ r → 0 ≤ f r) {x : σ → S} (hx : ∀ i, 0 ≤ x i)
    {p : MvPolynomial σ R} (hp : 0 ≤ p) :
    0 ≤ MvPolynomial.eval₂Hom f x p := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  exact Finset.sum_nonneg fun d _ ↦
    mul_nonneg (hf _ (nonneg_iff_coeff_nonneg.mp hp d))
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) (d i))

/-- Evaluating a coefficientwise nonnegative multivariate polynomial at nonnegative coordinates
yields a nonnegative element. -/
theorem eval_nonneg_of_nonneg {σ R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {x : σ → R} (hx : ∀ i, 0 ≤ x i) {p : MvPolynomial σ R} (hp : 0 ≤ p) :
    0 ≤ MvPolynomial.eval x p := by
  exact eval₂Hom_maps_nonneg (f := RingHom.id R) (fun _ hr ↦ hr) hx hp

/-- Algebra evaluation `MvPolynomial.aeval` of a coefficientwise nonnegative multivariate
polynomial at nonnegative coordinates yields a nonnegative element whenever `algebraMap R S`
preserves `0 ≤ ·`. -/
theorem aeval_nonneg_of_nonneg {σ R S : Type*} [CommSemiring R] [PartialOrder R]
    [CommSemiring S] [PartialOrder S] [IsOrderedRing S] [Algebra R S]
    (hAlg : ∀ r : R, 0 ≤ r → 0 ≤ algebraMap R S r) {x : σ → S} (hx : ∀ i, 0 ≤ x i)
    {p : MvPolynomial σ R} (hp : 0 ≤ p) :
    0 ≤ MvPolynomial.aeval x p := by
  rw [MvPolynomial.aeval_def]
  exact eval₂Hom_maps_nonneg hAlg hx hp

end OrderedRing

section MvLaurent

/-- The canonical additive monoid embedding `(σ →₀ ℕ) →+ (σ →₀ ℤ)` casting each exponent
coordinate from `ℕ` to `ℤ`. -/
private noncomputable def natToIntExponentHom (σ : Type*) : (σ →₀ ℕ) →+ (σ →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom Int.ofNatHom.toAddMonoidHom

private theorem natToIntExponentHom_injective (σ : Type*) :
    Function.Injective (natToIntExponentHom σ) := by
  intro m₁ m₂ h
  ext i
  exact Nat.cast_injective (DFunLike.congr_fun h i)

/-- The canonical ring homomorphism embedding multivariate polynomials `MvPolynomial σ R` into
multivariate Laurent polynomials `AddMonoidAlgebra R (σ →₀ ℤ)` by casting exponent vectors via
`Finsupp.mapRange Int.ofNat rfl`. -/
noncomputable def toMvLaurent {σ R : Type*} [CommSemiring R] :
    MvPolynomial σ R →+* AddMonoidAlgebra R (σ →₀ ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom R (natToIntExponentHom σ)

/-- Unapplied definitional characterization of `MvPolynomial.toMvLaurent`. -/
theorem toMvLaurent_def {σ R : Type*} [CommSemiring R] :
    (toMvLaurent : MvPolynomial σ R →+* AddMonoidAlgebra R (σ →₀ ℤ)) =
      AddMonoidAlgebra.mapDomainRingHom R
        (Finsupp.mapRange.addMonoidHom Int.ofNatHom.toAddMonoidHom) := by
  rfl

/-- Applying `MvPolynomial.toMvLaurent` maps exponents via `Finsupp.mapRange Int.ofNat rfl`. -/
theorem toMvLaurent_apply {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) :
    p.toMvLaurent = p.mapDomain (Finsupp.mapRange Int.ofNat rfl) := by
  change p.mapDomain (natToIntExponentHom σ) = p.mapDomain (Finsupp.mapRange Int.ofNat rfl)
  congr 1

/-- Image of a monomial under `MvPolynomial.toMvLaurent`. -/
@[simp]
theorem toMvLaurent_monomial {σ R : Type*} [CommSemiring R] (m : σ →₀ ℕ) (r : R) :
    (MvPolynomial.monomial m r).toMvLaurent =
      AddMonoidAlgebra.single (m.mapRange Int.ofNat rfl) r := by
  rw [toMvLaurent_apply]
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single m r) = _
  simp

/-- Image of a constant polynomial under `MvPolynomial.toMvLaurent`. -/
@[simp]
theorem toMvLaurent_C {σ R : Type*} [CommSemiring R] (r : R) :
    (MvPolynomial.C r : MvPolynomial σ R).toMvLaurent =
      AddMonoidAlgebra.single (0 : σ →₀ ℤ) r := by
  rw [MvPolynomial.C_apply, toMvLaurent_monomial, Finsupp.mapRange_zero]

/-- Image of a variable `X i` under `MvPolynomial.toMvLaurent`. -/
@[simp]
theorem toMvLaurent_X {σ R : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).toMvLaurent =
      AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) 1 := by
  rw [MvPolynomial.X, toMvLaurent_monomial, Finsupp.mapRange_single]
  rfl

/-- `MvPolynomial.toMvLaurent` is injective. -/
theorem toMvLaurent_injective {σ R : Type*} [CommSemiring R] :
    Function.Injective (toMvLaurent (σ := σ) (R := R)) := by
  intro p q hpq
  have hdom :
      p.coeff.mapDomain (natToIntExponentHom σ) = q.coeff.mapDomain (natToIntExponentHom σ) := by
    have hcoeff := congrArg AddMonoidAlgebra.coeff hpq
    simpa [toMvLaurent, AddMonoidAlgebra.mapDomainRingHom] using hcoeff
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
  have h := DFunLike.congr_fun hdom (natToIntExponentHom σ m)
  rw [Finsupp.mapDomain_apply' Set.univ p.coeff (Set.subset_univ _)
        (natToIntExponentHom_injective σ).injOn (Set.mem_univ m),
      Finsupp.mapDomain_apply' Set.univ q.coeff (Set.subset_univ _)
        (natToIntExponentHom_injective σ).injOn (Set.mem_univ m)] at h
  exact h

/-- Right multiplication of `(X i).toMvLaurent` by `single (Finsupp.single i (-1)) 1` equals `1`. -/
theorem toMvLaurent_X_mul_inv {σ R : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).toMvLaurent *
      AddMonoidAlgebra.single (Finsupp.single i (-1 : ℤ)) (1 : R) = 1 := by
  rw [toMvLaurent_X, AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add]
  simp [AddMonoidAlgebra.one_def]

/-- Left multiplication of `(X i).toMvLaurent` by `single (Finsupp.single i (-1)) 1` equals `1`. -/
theorem inv_mul_toMvLaurent_X {σ R : Type*} [CommSemiring R] (i : σ) :
    AddMonoidAlgebra.single (Finsupp.single i (-1 : ℤ)) (1 : R) *
      (MvPolynomial.X i : MvPolynomial σ R).toMvLaurent = 1 := by
  rw [toMvLaurent_X, AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add]
  simp [AddMonoidAlgebra.one_def]

/-- Every variable `(X i).toMvLaurent` is a unit in `AddMonoidAlgebra R (σ →₀ ℤ)`. -/
theorem isUnit_toMvLaurent_X {σ R : Type*} [CommSemiring R] (i : σ) :
    IsUnit ((MvPolynomial.X i : MvPolynomial σ R).toMvLaurent) :=
  ⟨⟨(MvPolynomial.X i).toMvLaurent, AddMonoidAlgebra.single (Finsupp.single i (-1 : ℤ)) 1,
    toMvLaurent_X_mul_inv i, inv_mul_toMvLaurent_X i⟩, rfl⟩

section ScopedMvLaurent

open scoped CoeffwiseOrder

/-- `MvPolynomial.toMvLaurent` preserves and reflects coefficientwise nonnegativity. -/
theorem toMvLaurent_nonneg_iff {σ R : Type*} [CommSemiring R] [PartialOrder R]
    {p : MvPolynomial σ R} :
    0 ≤ p.toMvLaurent ↔ 0 ≤ p :=
  AddMonoidAlgebra.mapDomain_nonneg_iff (natToIntExponentHom_injective σ)

/-- `MvPolynomial.toMvLaurent` preserves coefficientwise nonnegativity. -/
theorem toMvLaurent_nonneg {σ R : Type*} [CommSemiring R] [PartialOrder R]
    {p : MvPolynomial σ R} (hp : 0 ≤ p) :
    0 ≤ p.toMvLaurent :=
  toMvLaurent_nonneg_iff.mpr hp

/-- Each inverse variable `single (Finsupp.single i (-1)) 1` is coefficientwise nonnegative
whenever `0 ≤ (1 : R)`. -/
theorem single_neg_one_nonneg {σ R : Type*} [Semiring R] [PartialOrder R] [ZeroLEOneClass R]
    (i : σ) :
    0 ≤ (AddMonoidAlgebra.single (Finsupp.single i (-1 : ℤ)) (1 : R) :
      AddMonoidAlgebra R (σ →₀ ℤ)) :=
  AddMonoidAlgebra.single_nonneg zero_le_one

/-- Each variable `(X i).toMvLaurent` is a unit in `AddMonoidAlgebra R (σ →₀ ℤ)` whose inverse is
`single (Finsupp.single i (-1)) 1` and is coefficientwise nonnegative. -/
theorem exists_nonneg_inv_toMvLaurent_X {σ R : Type*} [CommSemiring R] [PartialOrder R]
    [ZeroLEOneClass R] (i : σ) :
    ∃ u : (AddMonoidAlgebra R (σ →₀ ℤ))ˣ,
      (u : AddMonoidAlgebra R (σ →₀ ℤ)) = (MvPolynomial.X i : MvPolynomial σ R).toMvLaurent ∧
      (↑u⁻¹ : AddMonoidAlgebra R (σ →₀ ℤ)) =
        AddMonoidAlgebra.single (Finsupp.single i (-1 : ℤ)) (1 : R) ∧
      0 ≤ (↑u⁻¹ : AddMonoidAlgebra R (σ →₀ ℤ)) :=
  ⟨⟨(MvPolynomial.X i).toMvLaurent, AddMonoidAlgebra.single (Finsupp.single i (-1 : ℤ)) 1,
      toMvLaurent_X_mul_inv i, inv_mul_toMvLaurent_X i⟩,
    rfl, rfl, single_neg_one_nonneg i⟩

end ScopedMvLaurent

end MvLaurent

end MvPolynomial

/-! ### 4. Univariate Laurent polynomials `LaurentPolynomial R` -/

namespace LaurentPolynomial

section Scoped

open scoped CoeffwiseOrder

variable {R : Type*} [Semiring R] [PartialOrder R]

/-- Coefficientwise characterization of `≤` on `R[T;T⁻¹]`. -/
theorem le_iff_coeff_le {p q : R[T;T⁻¹]} :
    p ≤ q ↔ ∀ n : ℤ, p.coeff n ≤ q.coeff n :=
  AddMonoidAlgebra.le_iff_coeff_le

/-- Coefficientwise characterization of `0 ≤ p` on `R[T;T⁻¹]`. -/
theorem nonneg_iff_coeff_nonneg {p : R[T;T⁻¹]} :
    0 ≤ p ↔ ∀ n : ℤ, 0 ≤ p.coeff n :=
  AddMonoidAlgebra.nonneg_iff_coeff_nonneg

/-- A constant Laurent polynomial `C r` is coefficientwise nonnegative iff `0 ≤ r`. -/
theorem C_nonneg_iff {r : R} :
    0 ≤ (LaurentPolynomial.C r : R[T;T⁻¹]) ↔ 0 ≤ r :=
  AddMonoidAlgebra.single_nonneg_iff

/-- Every Laurent monomial `T n` (in particular `T (-1)`) is coefficientwise nonnegative
whenever `0 ≤ (1 : R)`. -/
theorem T_nonneg [ZeroLEOneClass R] (n : ℤ) :
    0 ≤ (LaurentPolynomial.T n : R[T;T⁻¹]) :=
  AddMonoidAlgebra.single_nonneg zero_le_one

end Scoped

end LaurentPolynomial

/-! ### 5. Formal power series `PowerSeries R` -/

namespace PowerSeries

section PartialOrder

variable {R : Type*} [Semiring R] [PartialOrder R]

/-- The coefficientwise partial order on formal power series `R⟦X⟧`:
`f ≤ g` holds iff `PowerSeries.coeff n f ≤ PowerSeries.coeff n g` for all `n : ℕ`.
Registered exclusively in the `CoeffwiseOrder` scope. -/
@[expose, instance_reducible]
def coeffwisePartialOrder : PartialOrder R⟦X⟧ where
  le f g := ∀ n, PowerSeries.coeff n f ≤ PowerSeries.coeff n g
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ n := le_trans (h₁ n) (h₂ n)
  le_antisymm _ _ h₁ h₂ := PowerSeries.ext fun n ↦ le_antisymm (h₁ n) (h₂ n)

scoped[CoeffwiseOrder] attribute [instance] PowerSeries.coeffwisePartialOrder

/-- Definitional unfolding of `PowerSeries.coeffwisePartialOrder`. -/
theorem coeffwisePartialOrder_def :
    (coeffwisePartialOrder : PartialOrder R⟦X⟧) =
      { le := fun f g ↦ ∀ n, PowerSeries.coeff n f ≤ PowerSeries.coeff n g
        le_refl := fun _ _ ↦ le_rfl
        le_trans := fun _ _ _ h₁ h₂ n ↦ le_trans (h₁ n) (h₂ n)
        le_antisymm := fun _ _ h₁ h₂ ↦ PowerSeries.ext fun n ↦ le_antisymm (h₁ n) (h₂ n) } :=
  rfl

/-- Explicit characterization of `≤` for `PowerSeries.coeffwisePartialOrder`. -/
theorem coeffwisePartialOrder_le_iff {f g : R⟦X⟧} :
    (let _ := coeffwisePartialOrder (R := R); f ≤ g) ↔
      ∀ n, PowerSeries.coeff n f ≤ PowerSeries.coeff n g :=
  Iff.rfl

section Scoped

open scoped CoeffwiseOrder

/-- Coefficientwise characterization of `≤` on `R⟦X⟧`. -/
theorem le_iff_coeff_le {f g : R⟦X⟧} :
    f ≤ g ↔ ∀ n, PowerSeries.coeff n f ≤ PowerSeries.coeff n g :=
  Iff.rfl

/-- Coefficientwise characterization of `0 ≤ f` on `R⟦X⟧`. -/
theorem nonneg_iff_coeff_nonneg {f : R⟦X⟧} :
    0 ≤ f ↔ ∀ n, 0 ≤ PowerSeries.coeff n f := by
  simp [le_iff_coeff_le]

/-- A constant power series `C r` is coefficientwise nonnegative iff `0 ≤ r`. -/
theorem C_nonneg_iff {r : R} :
    0 ≤ (PowerSeries.C r : R⟦X⟧) ↔ 0 ≤ r := by
  rw [nonneg_iff_coeff_nonneg]
  constructor
  · intro h
    simpa using h 0
  · intro hr n
    cases n with
    | zero => simpa using hr
    | succ k => simp

/-- The indeterminate `X : R⟦X⟧` is coefficientwise nonnegative whenever `0 ≤ (1 : R)`. -/
theorem X_nonneg [ZeroLEOneClass R] : 0 ≤ (PowerSeries.X : R⟦X⟧) := by
  rw [nonneg_iff_coeff_nonneg]
  intro n
  rw [PowerSeries.coeff_X]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- The canonical inclusion `R[X] → R⟦X⟧` preserves and reflects coefficientwise order. -/
theorem coe_poly_le_iff {p q : R[X]} :
    (p : R⟦X⟧) ≤ (q : R⟦X⟧) ↔ p ≤ q := by
  simp [PowerSeries.le_iff_coeff_le, Polynomial.le_iff_coeff_le]

/-- The canonical inclusion `R[X] → R⟦X⟧` preserves and reflects coefficientwise nonnegativity. -/
theorem coe_poly_nonneg_iff {p : R[X]} :
    0 ≤ (p : R⟦X⟧) ↔ 0 ≤ p := by
  simp [PowerSeries.nonneg_iff_coeff_nonneg, Polynomial.nonneg_iff_coeff_nonneg]

end Scoped

end PartialOrder

section OrderedRing

open scoped CoeffwiseOrder

/-- Under the coefficientwise partial order, `R⟦X⟧` over an ordered semiring `R` is an
`IsOrderedRing`. Registered in `CoeffwiseOrder`. -/
theorem coeffwiseIsOrderedRing {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] :
    IsOrderedRing R⟦X⟧ where
  add_le_add_left _ _ h c n := by
    simp only [map_add]
    exact add_le_add_left (h n) (PowerSeries.coeff n c)
  zero_le_one := by
    rw [nonneg_iff_coeff_nonneg]
    intro n
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  mul_le_mul_of_nonneg_left a ha b c hbc n := by
    simp only [PowerSeries.coeff_mul]
    exact Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (hbc x.2) (nonneg_iff_coeff_nonneg.mp ha x.1)
  mul_le_mul_of_nonneg_right a ha b c hbc n := by
    simp only [PowerSeries.coeff_mul]
    exact Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_right (hbc x.1) (nonneg_iff_coeff_nonneg.mp ha x.2)

scoped[CoeffwiseOrder] attribute [instance] PowerSeries.coeffwiseIsOrderedRing

end OrderedRing

end PowerSeries

/-! ### 6. Ring-homomorphism transfer for total nonnegativity -/

namespace Matrix

section RingHomTransfer

variable {ι κ R S : Type*} [PartialOrder ι] [PartialOrder κ]
  [CommRing R] [PartialOrder R] [CommRing S] [PartialOrder S]

/-- A ring homomorphism preserving `0 ≤ ·` preserves total nonnegativity of order `r`. -/
theorem IsTotallyNonnegOfOrder.map_ringHom {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNonnegOfOrder r) {f : R →+* S} (hf : ∀ x, 0 ≤ x → 0 ≤ f x) :
    (A.map f).IsTotallyNonnegOfOrder r := by
  intro k hk rows cols hrows hcols
  rw [Matrix.submatrix_map]
  change 0 ≤ (f.mapMatrix (A.submatrix rows cols)).det
  rw [← RingHom.map_det]
  exact hf _ (hA hk hrows hcols)

/-- A ring homomorphism preserving `0 ≤ ·` preserves rectangular total nonnegativity. -/
theorem IsTotallyNonnegRect.map_ringHom {A : Matrix ι κ R}
    (hA : A.IsTotallyNonnegRect) {f : R →+* S} (hf : ∀ x, 0 ≤ x → 0 ≤ f x) :
    (A.map f).IsTotallyNonnegRect := by
  intro k rows cols hrows hcols
  rw [Matrix.submatrix_map]
  change 0 ≤ (f.mapMatrix (A.submatrix rows cols)).det
  rw [← RingHom.map_det]
  exact hf _ (hA hrows hcols)

/-- A ring homomorphism preserving `0 ≤ ·` preserves square total nonnegativity. -/
theorem IsTotallyNonneg.map_ringHom {A : Matrix ι ι R}
    (hA : A.IsTotallyNonneg) {f : R →+* S} (hf : ∀ x, 0 ≤ x → 0 ≤ f x) :
    (A.map f).IsTotallyNonneg :=
  (isTotallyNonnegRect_iff_isTotallyNonneg _).mp <|
    ((isTotallyNonnegRect_iff_isTotallyNonneg _).mpr hA).map_ringHom hf

/-- A ring homomorphism reflecting `0 ≤ ·` reflects total nonnegativity of order `r`. -/
theorem isTotallyNonnegOfOrder_of_map_ringHom {r : ℕ} {A : Matrix ι κ R}
    {f : R →+* S} (hf : ∀ x, 0 ≤ f x → 0 ≤ x)
    (hAf : (A.map f).IsTotallyNonnegOfOrder r) :
    A.IsTotallyNonnegOfOrder r := by
  intro k hk rows cols hrows hcols
  apply hf
  rw [RingHom.map_det]
  change 0 ≤ ((A.submatrix rows cols).map f).det
  rw [← Matrix.submatrix_map]
  exact hAf hk hrows hcols

/-- A ring homomorphism reflecting `0 ≤ ·` reflects rectangular total nonnegativity. -/
theorem isTotallyNonnegRect_of_map_ringHom {A : Matrix ι κ R}
    {f : R →+* S} (hf : ∀ x, 0 ≤ f x → 0 ≤ x)
    (hAf : (A.map f).IsTotallyNonnegRect) :
    A.IsTotallyNonnegRect := by
  intro k rows cols hrows hcols
  apply hf
  rw [RingHom.map_det]
  change 0 ≤ ((A.submatrix rows cols).map f).det
  rw [← Matrix.submatrix_map]
  exact hAf hrows hcols

/-- A ring homomorphism reflecting `0 ≤ ·` reflects square total nonnegativity. -/
theorem isTotallyNonneg_of_map_ringHom {A : Matrix ι ι R}
    {f : R →+* S} (hf : ∀ x, 0 ≤ f x → 0 ≤ x)
    (hAf : (A.map f).IsTotallyNonneg) :
    A.IsTotallyNonneg :=
  (isTotallyNonnegRect_iff_isTotallyNonneg _).mp <|
    isTotallyNonnegRect_of_map_ringHom hf
      ((isTotallyNonnegRect_iff_isTotallyNonneg _).mpr hAf)

end RingHomTransfer

end Matrix

/-! ### 7. Non-degenerate witnesses -/

section Witnesses

open scoped CoeffwiseOrder

/-- Squares need not be coefficientwise nonnegative: `(1 - X) ^ 2` in `ℤ[X]` has degree-`1`
coefficient `-2 < 0`. -/
theorem Polynomial.not_zero_le_one_sub_X_sq :
    ¬ (0 ≤ ((1 - Polynomial.X : ℤ[X]) ^ 2)) := by
  intro h
  have h1 : 0 ≤ (((1 - Polynomial.X : ℤ[X]) ^ 2).coeff 1) :=
    Polynomial.nonneg_iff_coeff_nonneg.mp h 1
  have hcoeff : (((1 - Polynomial.X : ℤ[X]) ^ 2).coeff 1) = -2 := by
    rw [sq, sub_mul, mul_sub, mul_sub]
    simp [Polynomial.coeff_X, Polynomial.coeff_one]
  omega

/-- Concrete non-degenerate positive square witness in `ℤ[X]`: `0 ≤ (1 + X) ^ 2`. -/
theorem Polynomial.zero_le_one_add_X_sq :
    0 ≤ ((1 + Polynomial.X : ℤ[X]) ^ 2) :=
  pow_nonneg (add_nonneg zero_le_one Polynomial.X_nonneg) 2

/-- Concrete non-degenerate positive square witness in `MvPolynomial (Fin 2) ℤ`:
`0 ≤ (X 0 + X 1) ^ 2`. -/
theorem MvPolynomial.zero_le_X0_add_X1_sq :
    0 ≤ ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^ 2) :=
  pow_nonneg (add_nonneg (MvPolynomial.X_nonneg 0) (MvPolynomial.X_nonneg 1)) 2

end Witnesses

end
