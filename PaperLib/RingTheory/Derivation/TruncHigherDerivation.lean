module

public import PaperLib.RingTheory.Etale.HigherDerivation

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Truncated Hasse–Schmidt Higher Derivations and Monogenic Newton Extension

This module develops truncated Hasse–Schmidt higher derivations of order `< q`
(`Algebra.TruncHigherDerivation`) over commutative algebras: truncation from full higher
derivations, quotient descent, isomorphism transport, bijection with truncated Taylor homomorphisms
into `A[X] ⧸ (X ^ q)`, idempotent and prime-power carry properties, and constructive Newton
extension along separable monogenic quotients `AdjoinRoot G`.

## Main declarations

* `Polynomial.hasseHigherDerivation`, `Polynomial.isNormalized_hasseHigherDerivation`,
  `Polynomial.isIterative_hasseHigherDerivation`
* `Algebra.TruncHigherDerivation`, `Algebra.TruncHigherDerivation.IsNormalized`,
  `Algebra.TruncHigherDerivation.IsIterative`, `Algebra.TruncHigherDerivation.constSubalgebra`
* `Algebra.HigherDerivation.toTrunc`, `Algebra.HigherDerivation.isIterative_toTrunc_iff`,
  `Algebra.HigherDerivation.IsIterative.toTrunc_prime_pow`
* `Algebra.TruncHigherDerivation.transferAlgEquiv`, `Algebra.TruncHigherDerivation.quotient`,
  `Algebra.TruncHigherDerivation.taylorAlgHom`, `Algebra.TruncHigherDerivation.ofTruncPolyAlgHom`
* `Algebra.TruncHigherDerivation.IsNormalized.apply_eq_zero_of_isIdempotentElem`,
  `Algebra.TruncHigherDerivation.IsNormalized.apply_pow_char_pow_eq_zero`
* `Algebra.TruncHigherDerivation.extendAdjoinRoot`,
  `Algebra.TruncHigherDerivation.extendAdjoinRoot_root_rec`,
  `Algebra.TruncHigherDerivation.extendAdjoinRoot_one_root`,
  `Algebra.TruncHigherDerivation.eq_extendAdjoinRoot`,
  `Algebra.TruncHigherDerivation.IsIterative.extendAdjoinRoot`
-/

public section
open scoped Polynomial

namespace Polynomial

section HasseHigherDerivation

variable (R : Type*) [CommSemiring R]

/-- The univariate polynomial Hasse–Schmidt higher `R`-derivation `(Polynomial.hasseDeriv n)` on
`R[X]`. -/
noncomputable def hasseHigherDerivation : Algebra.HigherDerivation R R[X] where
  toFun := Polynomial.hasseDeriv
  map_one' n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Polynomial.hasseDeriv_zero]
    · rw [ite_eq_right hn]; exact @Polynomial.hasseDeriv_apply_one R _ n (Nat.pos_of_ne_zero hn)
  leibniz' n f g := @Polynomial.hasseDeriv_mul R _ n f g

@[simp, grind =] theorem hasseHigherDerivation_apply (n : ℕ) (f : R[X]) :
    hasseHigherDerivation R n f = Polynomial.hasseDeriv n f := by rfl

/-- `Polynomial.hasseHigherDerivation R` is normalized (`D 0 = id`). -/
theorem isNormalized_hasseHigherDerivation : (hasseHigherDerivation R).IsNormalized :=
  Polynomial.hasseDeriv_zero

/-- `Polynomial.hasseHigherDerivation R` is iterative. -/
theorem isIterative_hasseHigherDerivation : (hasseHigherDerivation R).IsIterative := fun i j f ↦ by
  simpa using LinearMap.congr_fun (Polynomial.hasseDeriv_comp i j) f

end HasseHigherDerivation

end Polynomial

namespace Algebra

/-! ### 1. Truncated Higher Derivations, Normalization, Iterativity, and Constants -/

/-- A truncated Hasse–Schmidt higher `R`-derivation of order `< q` on a commutative `R`-algebra `A`
is a sequence of `R`-linear endomorphisms `D i : A →ₗ[R] A` vanishing for `i ≥ q`, mapping `1` to
`δ_{i, 0}` for `i < q`, and satisfying the Leibniz rule for `i < q`. -/
structure TruncHigherDerivation (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
    (q : ℕ) where
  /-- Underlying `ℕ`-indexed family of `R`-linear endomorphisms of `A`. -/
  toFun : ℕ → (A →ₗ[R] A)
  /-- Vanishing of components of order `≥ q`. -/
  map_eq_zero_of_le' : ∀ ⦃i : ℕ⦄, q ≤ i → toFun i = 0
  /-- Action on `1` below `q`: `D 0 1 = 1` (if `0 < q`) and `D i 1 = 0` for `0 < i < q`. -/
  map_one' : ∀ ⦃i : ℕ⦄, i < q → toFun i 1 = if i = 0 then 1 else 0
  /-- Truncated Hasse–Schmidt Leibniz rule for `i < q`. -/
  leibniz' : ∀ ⦃i : ℕ⦄, i < q → ∀ a b : A,
    toFun i (a * b) = ∑ j ∈ Finset.range (i + 1), toFun j a * toFun (i - j) b

namespace TruncHigherDerivation

section Semiring

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
  [Algebra R A] [Algebra R B] {q : ℕ}

/-- Coercion of a truncated higher derivation to its `ℕ`-indexed family of `R`-linear maps. -/
instance instCoeFun : CoeFun (TruncHigherDerivation R A q) (fun _ ↦ ℕ → (A →ₗ[R] A)) :=
  ⟨TruncHigherDerivation.toFun⟩

@[simp] theorem mk_apply (f : ℕ → (A →ₗ[R] A)) (hle h₁ hm) (i : ℕ) :
    (⟨f, hle, h₁, hm⟩ : TruncHigherDerivation R A q) i = f i := by rfl

/-- Equality of truncated higher derivations from equality of linear maps below `q`. -/
theorem ext_linearMap {D₁ D₂ : TruncHigherDerivation R A q} (h : ∀ i < q, D₁ i = D₂ i) :
    D₁ = D₂ := by
  cases D₁ with | mk f₁ hle₁ _ _ => cases D₂ with | mk f₂ hle₂ _ _ =>
  congr; ext i a; by_cases hi : i < q
  · exact LinearMap.congr_fun (h i hi) a
  · rw [hle₁ (not_lt.mp hi), hle₂ (not_lt.mp hi)]

@[ext] theorem ext {D₁ D₂ : TruncHigherDerivation R A q} (h : ∀ i < q, ∀ a : A, D₁ i a = D₂ i a) :
    D₁ = D₂ := ext_linearMap fun i hi ↦ LinearMap.ext (h i hi)

theorem apply_of_le (D : TruncHigherDerivation R A q) {i : ℕ} (hi : q ≤ i) : D i = 0 :=
  D.map_eq_zero_of_le' hi

theorem apply_eq_zero_of_le (D : TruncHigherDerivation R A q) {i : ℕ} (hi : q ≤ i) (a : A) :
    D i a = 0 := by rw [D.apply_of_le hi, LinearMap.zero_apply]

theorem apply_one_of_lt (D : TruncHigherDerivation R A q) {i : ℕ} (hi : i < q) :
    D i 1 = if i = 0 then 1 else 0 := D.map_one' hi

theorem apply_zero_one (D : TruncHigherDerivation R A q) (hq : 0 < q) : D 0 1 = 1 := by
  simpa using D.apply_one_of_lt hq

theorem apply_one (D : TruncHigherDerivation R A q) {i : ℕ} (hi0 : 0 < i) : D i 1 = 0 := by
  by_cases hiq : i < q
  · simpa [hi0.ne'] using D.apply_one_of_lt hiq
  · exact D.apply_eq_zero_of_le (not_lt.mp hiq) 1

@[simp, grind =] theorem apply_succ_one (D : TruncHigherDerivation R A q) (n : ℕ) :
    D (n + 1) 1 = 0 := D.apply_one (Nat.succ_pos n)

theorem apply_algebraMap_of_pos (D : TruncHigherDerivation R A q) {i : ℕ} (hi0 : 0 < i) (r : R) :
    D i (algebraMap R A r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, D.apply_one hi0, smul_zero]

@[simp, grind =] theorem apply_succ_algebraMap (D : TruncHigherDerivation R A q) (n : ℕ) (r : R) :
    D (n + 1) (algebraMap R A r) = 0 := D.apply_algebraMap_of_pos (Nat.succ_pos n) r

theorem apply_mul (D : TruncHigherDerivation R A q) {i : ℕ} (hi : i < q) (a b : A) :
    D i (a * b) = ∑ j ∈ Finset.range (i + 1), D j a * D (i - j) b := D.leibniz' hi a b

theorem apply_mul_antidiagonal (D : TruncHigherDerivation R A q) {i : ℕ} (hi : i < q) (a b : A) :
    D i (a * b) = ∑ jk ∈ Finset.antidiagonal i, D jk.1 a * D jk.2 b := by
  rw [D.apply_mul hi,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ D j a * D k b) i]

theorem apply_zero_mul (D : TruncHigherDerivation R A q) (a b : A) :
    D 0 (a * b) = D 0 a * D 0 b := by
  by_cases hq : 0 < q
  · simpa using D.apply_mul hq a b
  · obtain rfl : q = 0 := by omega
    simp [D.apply_eq_zero_of_le (le_refl 0)]

/-- A truncated higher derivation `D` of order `< q` is *normalized* if `D 0 = LinearMap.id`
whenever `0 < q`. -/
@[expose] def IsNormalized (D : TruncHigherDerivation R A q) : Prop :=
  0 < q → D 0 = LinearMap.id

theorem isNormalized_iff (D : TruncHigherDerivation R A q) :
    D.IsNormalized ↔ (0 < q → D 0 = LinearMap.id) := Iff.rfl

theorem IsNormalized.apply_zero {D : TruncHigherDerivation R A q} (hN : D.IsNormalized)
    (hq : 0 < q) (a : A) : D 0 a = a := by rw [hN hq, LinearMap.id_apply]

theorem IsNormalized.apply_algebraMap {D : TruncHigherDerivation R A q} (_hN : D.IsNormalized)
    {i : ℕ} (hi : 0 < i) (r : R) : D i (algebraMap R A r) = 0 := D.apply_algebraMap_of_pos hi r

theorem IsNormalized.apply_one_mul {D : TruncHigherDerivation R A q} (hN : D.IsNormalized)
    (hq : 1 < q) (a b : A) : D 1 (a * b) = a * D 1 b + b * D 1 a := by
  rw [D.apply_mul hq, Finset.sum_range_succ, Finset.sum_range_one]
  simp [hN.apply_zero (by omega), mul_comm]

/-- When `1 < q`, `D 1` of a normalized truncated higher derivation is an ordinary
`R`-derivation. -/
def IsNormalized.toDerivation {D : TruncHigherDerivation R A q} (hN : D.IsNormalized)
    (hq : 1 < q) : Derivation R A A where
  toLinearMap := D 1
  map_one_eq_zero' := D.apply_succ_one 0
  leibniz' a b := by rw [hN.apply_one_mul hq a b, smul_eq_mul, smul_eq_mul]

@[simp, grind =] theorem IsNormalized.toDerivation_apply {D : TruncHigherDerivation R A q}
    (hN : D.IsNormalized) (hq : 1 < q) (a : A) : hN.toDerivation hq a = D 1 a := by rfl

/-- A truncated higher derivation `D` of order `< q` is *iterative* if for all `i, j < q`,
`D i (D j a) = (i + j).choose i • D (i + j) a` when `i + j < q` and `0` when `q ≤ i + j`. -/
@[expose] def IsIterative (D : TruncHigherDerivation R A q) : Prop :=
  ∀ ⦃i j : ℕ⦄, i < q → j < q → ∀ a : A,
    D i (D j a) = if i + j < q then (i + j).choose i • D (i + j) a else 0

theorem isIterative_iff (D : TruncHigherDerivation R A q) :
    D.IsIterative ↔ ∀ ⦃i j : ℕ⦄, i < q → j < q → ∀ a : A,
      D i (D j a) = if i + j < q then (i + j).choose i • D (i + j) a else 0 := Iff.rfl

theorem IsIterative.apply_apply_eq {D : TruncHigherDerivation R A q} (hI : D.IsIterative)
    (i j : ℕ) (a : A) : D i (D j a) = (i + j).choose i • D (i + j) a := by
  by_cases hi : i < q <;> by_cases hj : j < q
  · rw [hI hi hj a]; split_ifs with hij
    · rfl
    · rw [D.apply_eq_zero_of_le (not_lt.mp hij), smul_zero]
  · rw [D.apply_eq_zero_of_le (not_lt.mp hj), map_zero, D.apply_eq_zero_of_le (by omega), smul_zero]
  · rw [D.apply_eq_zero_of_le (not_lt.mp hi), D.apply_eq_zero_of_le (by omega), smul_zero]
  · rw [D.apply_eq_zero_of_le (not_lt.mp hj), map_zero, D.apply_eq_zero_of_le (by omega), smul_zero]

theorem IsIterative.apply_apply_of_le_add {D : TruncHigherDerivation R A q} (hI : D.IsIterative)
    {i j : ℕ} (hij : q ≤ i + j) (a : A) : D i (D j a) = 0 := by
  rw [hI.apply_apply_eq, D.apply_eq_zero_of_le hij, smul_zero]

/-- Equivalence between truncated iterativity on `i, j < q` and the unconditional binomial rule for
all `i, j : ℕ`. -/
theorem isIterative_iff_forall (D : TruncHigherDerivation R A q) :
    D.IsIterative ↔ ∀ (i j : ℕ) (a : A), D i (D j a) = (i + j).choose i • D (i + j) a := by
  refine ⟨fun hI ↦ hI.apply_apply_eq, fun h i j _ _ a ↦ ?_⟩
  rw [h i j a]; split_ifs with hij
  · rfl
  · rw [D.apply_eq_zero_of_le (not_lt.mp hij), smul_zero]

/-- The `R`-subalgebra of differential constants `{a : A | ∀ i, 0 < i → i < q → D i a = 0}`. -/
@[expose] def constSubalgebra (D : TruncHigherDerivation R A q) : Subalgebra R A where
  carrier := {a : A | ∀ i, 0 < i → i < q → D i a = 0}
  mul_mem' {a b} ha hb i hi0 hiq := by
    rw [D.apply_mul hiq]; refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [Nat.sub_zero, hb i hi0 hiq, mul_zero]
    · rw [ha j (Nat.pos_of_ne_zero hj0) (by omega), zero_mul]
  one_mem' i hi0 _ := D.apply_one hi0
  add_mem' {a b} ha hb i hi0 hiq := by rw [map_add, ha i hi0 hiq, hb i hi0 hiq, add_zero]
  zero_mem' i _ _ := map_zero (D i)
  algebraMap_mem' r i hi0 _ := D.apply_algebraMap_of_pos hi0 r

theorem mem_constSubalgebra_iff (D : TruncHigherDerivation R A q) {a : A} :
    a ∈ D.constSubalgebra ↔ ∀ i, 0 < i → i < q → D i a = 0 := Iff.rfl

theorem mem_constSubalgebra_iff_forall_pos (D : TruncHigherDerivation R A q) {a : A} :
    a ∈ D.constSubalgebra ↔ ∀ i, 0 < i → D i a = 0 := by
  rw [mem_constSubalgebra_iff]; refine ⟨fun h i hi0 ↦ ?_, fun h i hi0 _ ↦ h i hi0⟩
  by_cases hiq : i < q
  · exact h i hi0 hiq
  · exact D.apply_eq_zero_of_le (not_lt.mp hiq) a

/-- A normalized truncated higher derivation is `D.constSubalgebra`-linear in every degree `i`. -/
theorem IsNormalized.apply_mul_of_mem_constSubalgebra {D : TruncHigherDerivation R A q}
    (hN : D.IsNormalized) {c : A} (hc : c ∈ D.constSubalgebra) (i : ℕ) (a : A) :
    D i (c * a) = c * D i a := by
  by_cases hiq : i < q
  · rw [D.apply_mul hiq, Finset.sum_range_succ']
    have htail : ∑ j ∈ Finset.range i, D (j + 1) c * D (i - (j + 1)) a = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hc (j + 1) (Nat.succ_pos j) (by have := Finset.mem_range.mp hj; omega), zero_mul]
    rw [htail, zero_add, Nat.sub_zero, hN.apply_zero (by omega)]
  · rw [D.apply_eq_zero_of_le (not_lt.mp hiq), D.apply_eq_zero_of_le (not_lt.mp hiq), mul_zero]

/-! ### 2. Transport along Algebra Isomorphisms -/

/-- Transport of a truncated higher `R`-derivation across an `R`-algebra isomorphism
`e : A ≃ₐ[R] B`, given by `i ↦ e ∘ D i ∘ e.symm`. -/
def transferAlgEquiv (e : A ≃ₐ[R] B) (D : TruncHigherDerivation R A q) :
    TruncHigherDerivation R B q where
  toFun i := if i < q then e.toLinearMap.comp ((D i).comp e.symm.toLinearMap) else 0
  map_eq_zero_of_le' i hi := by simp [not_lt.mpr hi]
  map_one' i hi := by
    simp only [hi, ↓reduceIte, LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply,
      map_one, D.apply_one_of_lt hi]; split_ifs <;> simp
  leibniz' i hi b₁ b₂ := by
    simp only [hi, ↓reduceIte, LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply,
      map_mul, D.apply_mul hi, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    simp [show j < q by omega, show i - j < q by omega]

@[simp, grind =] theorem transferAlgEquiv_apply (e : A ≃ₐ[R] B) (D : TruncHigherDerivation R A q)
    (i : ℕ) (b : B) : transferAlgEquiv e D i b = e (D i (e.symm b)) := by
  change (if i < q then e.toLinearMap.comp ((D i).comp e.symm.toLinearMap) else 0) b = _
  split_ifs with hi
  · rfl
  · rw [LinearMap.zero_apply, D.apply_eq_zero_of_le (not_lt.mp hi), map_zero]

@[grind =] theorem transferAlgEquiv_apply_algEquiv (e : A ≃ₐ[R] B)
    (D : TruncHigherDerivation R A q) (i : ℕ) (a : A) :
    transferAlgEquiv e D i (e a) = e (D i a) := by simp

theorem IsNormalized.transferAlgEquiv {D : TruncHigherDerivation R A q} (hN : D.IsNormalized)
    (e : A ≃ₐ[R] B) : (TruncHigherDerivation.transferAlgEquiv e D).IsNormalized := by
  intro hq; ext b; simp [hN.apply_zero hq]

theorem IsIterative.transferAlgEquiv {D : TruncHigherDerivation R A q} (hI : D.IsIterative)
    (e : A ≃ₐ[R] B) : (TruncHigherDerivation.transferAlgEquiv e D).IsIterative := by
  rw [isIterative_iff_forall]; intro i j b; simp [hI.apply_apply_eq]

end Semiring

end TruncHigherDerivation

/-! ### 3. Truncation of Full Higher Derivations -/

namespace HigherDerivation

section ToTrunc

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Truncation of a full Hasse–Schmidt higher `R`-derivation `D` to order `< q`, sending
`i ↦ if i < q then D i else 0`. -/
def toTrunc (D : HigherDerivation R A) (q : ℕ) : TruncHigherDerivation R A q where
  toFun i := if i < q then D i else 0
  map_eq_zero_of_le' i hi := by simp [not_lt.mpr hi]
  map_one' i hi := by simp [hi, D.apply_one]
  leibniz' i hi a b := by
    simp only [hi, ↓reduceIte, D.apply_mul_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    simp [show j < q by omega, show i - j < q by omega]

theorem toTrunc_apply (D : HigherDerivation R A) (q i : ℕ) (a : A) :
    D.toTrunc q i a = if i < q then D i a else 0 := by
  change (if i < q then D i else 0) a = _; split_ifs <;> rfl

theorem toTrunc_apply_of_lt (D : HigherDerivation R A) {q i : ℕ} (hi : i < q) (a : A) :
    D.toTrunc q i a = D i a := by rw [toTrunc_apply, ite_eq_left hi]

theorem toTrunc_apply_of_le (D : HigherDerivation R A) {q i : ℕ} (hi : q ≤ i) (a : A) :
    D.toTrunc q i a = 0 := (D.toTrunc q).apply_eq_zero_of_le hi a

theorem IsNormalized.toTrunc {D : HigherDerivation R A} (hN : D.IsNormalized) (q : ℕ) :
    (D.toTrunc q).IsNormalized := by
  intro hq; ext a; simp [toTrunc_apply_of_lt D hq, hN.apply_zero]

/-- `D.toTrunc q` is iterative iff `D` satisfies `IsTruncatedIterative q`. -/
theorem isIterative_toTrunc_iff (D : HigherDerivation R A) (q : ℕ) :
    (D.toTrunc q).IsIterative ↔ D.IsTruncatedIterative q := by
  rw [TruncHigherDerivation.isIterative_iff, isTruncatedIterative_iff]
  refine forall₄_congr fun i j hi hj ↦ forall_congr' fun a ↦ ?_
  rw [toTrunc_apply_of_lt D hi, toTrunc_apply_of_lt D hj]; split_ifs with hij
  · rw [toTrunc_apply_of_lt D hij]
  · rfl

theorem IsTruncatedIterative.toTrunc {D : HigherDerivation R A} {q : ℕ}
    (hI : D.IsTruncatedIterative q) : (D.toTrunc q).IsIterative :=
  (isIterative_toTrunc_iff D q).mpr hI

/-- In prime characteristic `p`, truncating any iterative higher derivation to order `p ^ e` yields
an iterative truncated higher derivation. -/
theorem IsIterative.toTrunc_prime_pow {D : HigherDerivation R A} (hIt : D.IsIterative) {p : ℕ}
    [Fact p.Prime] [CharP A p] (e : ℕ) : (D.toTrunc (p ^ e)).IsIterative :=
  (hIt.isTruncatedIterative_prime_pow e).toTrunc

end ToTrunc

end HigherDerivation

/-! ### 4. Quotient Descent, Truncated Taylor Homomorphisms, and Ring Properties -/

namespace TruncHigherDerivation

section QuotientAndTaylor

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {q : ℕ}

private def quotientLinearMap (I : Ideal A) (f : A →ₗ[R] A) (hf : ∀ x ∈ I, f x ∈ I) :
    (A ⧸ I) →ₗ[R] (A ⧸ I) where
  toFun x := Quotient.liftOn' x (fun a ↦ Ideal.Quotient.mk I (f a)) fun a b hab ↦ by
    rw [Submodule.quotientRel_def] at hab; rw [Ideal.Quotient.eq, ← map_sub]; exact hf (a - b) hab
  map_add' x y := Quotient.inductionOn₂' x y fun a b ↦ by
    change Ideal.Quotient.mk I (f (a + b)) = Ideal.Quotient.mk I (f a) + Ideal.Quotient.mk I (f b)
    rw [map_add, map_add]
  map_smul' r x := Quotient.inductionOn' x fun a ↦ by
    change Ideal.Quotient.mk I (f (r • a)) = r • Ideal.Quotient.mk I (f a); rw [map_smul]; rfl

/-- Descent of `D : TruncHigherDerivation R A q` to `A ⧸ I` when `I` is invariant under `D i` for
all `i < q`. -/
def quotient (D : TruncHigherDerivation R A q) (I : Ideal A)
    (hI : ∀ i < q, ∀ x ∈ I, D i x ∈ I) : TruncHigherDerivation R (A ⧸ I) q where
  toFun i := if hi : i < q then quotientLinearMap I (D i) (hI i hi) else 0
  map_eq_zero_of_le' i hi := dite_eq_right (not_lt.mpr hi)
  map_one' i hi := by
    rw [dite_eq_left hi]; change Ideal.Quotient.mk I (D i 1) = if i = 0 then 1 else 0
    rw [D.apply_one_of_lt hi]; split_ifs <;> simp
  leibniz' i hi x y := Quotient.inductionOn₂' x y fun a b ↦ by
    rw [dite_eq_left hi]; change Ideal.Quotient.mk I (D i (a * b)) = _
    rw [D.apply_mul hi, map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [map_mul, dite_eq_left (by omega : j < q), dite_eq_left (by omega : i - j < q)]; rfl

@[simp, grind =] theorem quotient_mk (D : TruncHigherDerivation R A q) (I : Ideal A)
    (hI : ∀ i < q, ∀ x ∈ I, D i x ∈ I) (i : ℕ) (a : A) :
    D.quotient I hI i (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (D i a) := by
  change (if hi : i < q then quotientLinearMap I (D i) (hI i hi) else 0) (Ideal.Quotient.mk I a) = _
  split_ifs with hi
  · rfl
  · rw [LinearMap.zero_apply, D.apply_eq_zero_of_le (not_lt.mp hi), map_zero]

theorem IsNormalized.quotient {D : TruncHigherDerivation R A q} (hN : D.IsNormalized)
    (I : Ideal A) (hI : ∀ i < q, ∀ x ∈ I, D i x ∈ I) : (D.quotient I hI).IsNormalized := by
  intro hq; ext x; refine Quotient.inductionOn' x fun a ↦ ?_
  change D.quotient I hI 0 (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I a
  rw [quotient_mk, hN.apply_zero hq]

theorem IsIterative.quotient {D : TruncHigherDerivation R A q} (hIt : D.IsIterative)
    (I : Ideal A) (hI : ∀ i < q, ∀ x ∈ I, D i x ∈ I) : (D.quotient I hI).IsIterative := by
  rw [isIterative_iff_forall]; intro i j x; refine Quotient.inductionOn' x fun a ↦ ?_
  change D.quotient I hI i (D.quotient I hI j (Ideal.Quotient.mk I a)) =
    (i + j).choose i • D.quotient I hI (i + j) (Ideal.Quotient.mk I a)
  rw [quotient_mk, quotient_mk, quotient_mk, hIt.apply_apply_eq, map_nsmul]

/-- Membership in `(X ^ n)` in `S[X]` is vanishing of coefficients of degree `< n`. -/
theorem mem_span_X_pow_iff {S : Type*} [CommRing S] :
    ∀ {n : ℕ} {f : S[X]}, f ∈ Ideal.span {(Polynomial.X : S[X]) ^ n} ↔ ∀ i < n, f.coeff i = 0
  | 0, _ => by
    rw [pow_zero, Ideal.span_singleton_one]
    exact ⟨fun _ _ hi ↦ by omega, fun _ ↦ Submodule.mem_top⟩
  | n + 1, f => by
    refine ⟨fun hf i hi ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
      rw [Polynomial.coeff_X_pow_mul', ite_eq_right (not_le_of_gt hi)]
    · obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr (h 0 (Nat.zero_lt_succ n))
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp (mem_span_X_pow_iff.mpr fun i hi ↦ by
        simpa [Polynomial.coeff_X_mul] using h (i + 1) (Nat.add_lt_add_right hi 1))
      exact Ideal.mem_span_singleton.mpr ⟨w, by rw [pow_succ', mul_assoc]⟩

/-- Well-defined `i`-th coefficient linear map `(A[X] ⧸ (X ^ q)) →ₗ[R] A` for `i < q` (`0` for
`i ≥ q`). -/
noncomputable def truncPolyCoeff (q i : ℕ) :
    (A[X] ⧸ Ideal.span {(Polynomial.X : A[X]) ^ q}) →ₗ[R] A :=
  if hi : i < q then
    { toFun := fun z ↦ Quotient.liftOn' z (fun p ↦ p.coeff i) fun p₁ p₂ hp ↦ by
        rw [Submodule.quotientRel_def] at hp
        exact sub_eq_zero.mp (Polynomial.coeff_sub p₁ p₂ i ▸ (mem_span_X_pow_iff.mp hp) i hi)
      map_add' := fun x y ↦ Quotient.inductionOn₂' x y fun p₁ p₂ ↦ Polynomial.coeff_add p₁ p₂ i
      map_smul' := fun r x ↦
        Quotient.inductionOn' x fun p ↦ AddMonoidAlgebra.coeff_smul_apply r p i }
  else 0

@[simp, grind =] theorem truncPolyCoeff_mk (q i : ℕ) (p : A[X]) :
    truncPolyCoeff (R := R) q i (Ideal.Quotient.mk _ p) = if i < q then p.coeff i else 0 := by
  dsimp [truncPolyCoeff]; split_ifs <;> rfl

theorem coeff_sum_range_C_mul_X_pow {S : Type*} [CommSemiring S] (c : ℕ → S) {q i : ℕ}
    (hi : i < q) :
    (∑ j ∈ Finset.range q, Polynomial.C (c j) * Polynomial.X ^ j).coeff i = c i := by
  simp only [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, hi,
    ↓reduceIte]

/-- The truncated Taylor `R`-algebra homomorphism `A →ₐ[R] A[X] ⧸ Ideal.span {X ^ q}` sending `a`
to `mk (∑ i ∈ Finset.range q, C (D i a) * X ^ i)`. -/
noncomputable def taylorAlgHom (D : TruncHigherDerivation R A q) :
    A →ₐ[R] A[X] ⧸ Ideal.span {(Polynomial.X : A[X]) ^ q} where
  toFun a := Ideal.Quotient.mk _ (∑ i ∈ Finset.range q, Polynomial.C (D i a) * Polynomial.X ^ i)
  map_one' := by
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ 1
    rw [Ideal.Quotient.eq, mem_span_X_pow_iff]; intro i hi
    rw [Polynomial.coeff_sub, coeff_sum_range_C_mul_X_pow _ hi, D.apply_one_of_lt hi,
      Polynomial.coeff_one, sub_self]
  map_mul' a b := by
    rw [← map_mul, Ideal.Quotient.eq, mem_span_X_pow_iff]; intro i hi
    rw [Polynomial.coeff_sub, coeff_sum_range_C_mul_X_pow _ hi, D.apply_mul_antidiagonal hi,
      Polynomial.coeff_mul]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun jk hjk ↦ ?_)
    rw [Finset.mem_antidiagonal] at hjk
    rw [coeff_sum_range_C_mul_X_pow _ (by omega), coeff_sum_range_C_mul_X_pow _ (by omega)]
  map_zero' := by simp
  map_add' a b := by
    rw [← map_add]; congr 1; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, map_add, add_mul]
  commutes' r := by
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ (Polynomial.C (algebraMap R A r))
    rw [Ideal.Quotient.eq, mem_span_X_pow_iff]; intro i hi
    rw [Polynomial.coeff_sub, coeff_sum_range_C_mul_X_pow _ hi]
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [Polynomial.coeff_C_zero, Algebra.algebraMap_eq_smul_one, map_smul, D.apply_zero_one hi,
        sub_self]
    · rw [D.apply_algebraMap_of_pos (Nat.pos_of_ne_zero hi0), Polynomial.coeff_C_of_ne_zero hi0,
        sub_self]

theorem taylorAlgHom_def (D : TruncHigherDerivation R A q) (a : A) :
    D.taylorAlgHom a =
      Ideal.Quotient.mk _ (∑ i ∈ Finset.range q, Polynomial.C (D i a) * Polynomial.X ^ i) := by rfl

@[simp, grind =] theorem truncPolyCoeff_taylorAlgHom (D : TruncHigherDerivation R A q) (i : ℕ)
    (a : A) : truncPolyCoeff (R := R) q i (D.taylorAlgHom a) = D i a := by
  rw [taylorAlgHom_def, truncPolyCoeff_mk]; split_ifs with hi
  · exact coeff_sum_range_C_mul_X_pow (fun j ↦ D j a) hi
  · exact (D.apply_eq_zero_of_le (not_lt.mp hi) a).symm

/-- Construct a `TruncHigherDerivation R A q` from an `R`-algebra homomorphism
`Φ : A →ₐ[R] A[X] ⧸ Ideal.span {X ^ q}` by extracting coefficients of order `< q`. -/
noncomputable def ofTruncPolyAlgHom
    (Φ : A →ₐ[R] A[X] ⧸ Ideal.span {(Polynomial.X : A[X]) ^ q}) :
    TruncHigherDerivation R A q where
  toFun i := (truncPolyCoeff (R := R) q i).comp Φ.toLinearMap
  map_eq_zero_of_le' i hi := by
    ext a; obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (Φ a); simp [← hp, not_lt.mpr hi]
  map_one' i hi := by
    change truncPolyCoeff (R := R) q i (Φ 1) = _; rw [map_one]
    change truncPolyCoeff (R := R) q i (Ideal.Quotient.mk _ 1) = _
    rw [truncPolyCoeff_mk, ite_eq_left hi, Polynomial.coeff_one]
  leibniz' i hi a b := by
    change truncPolyCoeff (R := R) q i (Φ (a * b)) = _
    obtain ⟨pa, hpa⟩ := Ideal.Quotient.mk_surjective (Φ a)
    obtain ⟨pb, hpb⟩ := Ideal.Quotient.mk_surjective (Φ b)
    rw [map_mul, ← hpa, ← hpb, ← map_mul, truncPolyCoeff_mk, ite_eq_left hi, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ pa.coeff j * pb.coeff k) i]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    change pa.coeff j * pb.coeff (i - j) =
      truncPolyCoeff (R := R) q j (Φ a) * truncPolyCoeff (R := R) q (i - j) (Φ b)
    rw [← hpa, ← hpb, truncPolyCoeff_mk, ite_eq_left (by omega), truncPolyCoeff_mk,
      ite_eq_left (by omega)]

@[simp, grind =] theorem ofTruncPolyAlgHom_apply
    (Φ : A →ₐ[R] A[X] ⧸ Ideal.span {(Polynomial.X : A[X]) ^ q}) (i : ℕ) (a : A) :
    ofTruncPolyAlgHom Φ i a = truncPolyCoeff (R := R) q i (Φ a) := by rfl

@[simp, grind =] theorem ofTruncPolyAlgHom_taylorAlgHom (D : TruncHigherDerivation R A q) :
    ofTruncPolyAlgHom D.taylorAlgHom = D := by ext i _ a; simp

@[simp, grind =] theorem taylorAlgHom_ofTruncPolyAlgHom
    (Φ : A →ₐ[R] A[X] ⧸ Ideal.span {(Polynomial.X : A[X]) ^ q}) :
    (ofTruncPolyAlgHom Φ).taylorAlgHom = Φ := by
  ext a; obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (Φ a)
  rw [taylorAlgHom_def, ← hp, Ideal.Quotient.eq, mem_span_X_pow_iff]; intro i hi
  rw [Polynomial.coeff_sub, coeff_sum_range_C_mul_X_pow _ hi, ofTruncPolyAlgHom_apply, ← hp,
    truncPolyCoeff_mk, ite_eq_left hi, sub_self]

theorem isNormalized_ofTruncPolyAlgHom_iff
    (Φ : A →ₐ[R] A[X] ⧸ Ideal.span {(Polynomial.X : A[X]) ^ q}) :
    (ofTruncPolyAlgHom Φ).IsNormalized ↔
      (0 < q → ∀ a : A, truncPolyCoeff (R := R) q 0 (Φ a) = a) := by
  rw [isNormalized_iff]; refine imp_congr_right fun _ ↦ ?_; rw [LinearMap.ext_iff]; rfl

/-- For any normalized truncated higher derivation `D` on a commutative ring `A` and any idempotent
`e : A`, `D i e = 0` for all `i > 0`. -/
theorem IsNormalized.apply_eq_zero_of_isIdempotentElem {D : TruncHigherDerivation R A q}
    (hN : D.IsNormalized) {e : A} (he : IsIdempotentElem e) {i : ℕ} (hi : 0 < i) :
    D i e = 0 := by
  by_cases hiq : i < q
  · induction i using Nat.strong_induction_on with
    | ind n ih =>
      have hmul := D.apply_mul hiq e e; rw [he.eq] at hmul
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hmul
      have hmid : ∑ k ∈ Finset.range m, D (k + 1) e * D (m + 1 - (k + 1)) e = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [ih (k + 1) (by have := Finset.mem_range.mp hk; omega) (Nat.succ_pos k) (by
            have := Finset.mem_range.mp hk; omega), zero_mul]
      simp only [Nat.sub_zero, Nat.sub_self, hN.apply_zero (by omega), hmid] at hmul
      have hinv : (1 - 2 * e) * (1 - 2 * e) = 1 := by linear_combination 4 * he.eq
      have hkill : (1 - 2 * e) * D (m + 1) e = 0 := by linear_combination hmul
      calc D (m + 1) e = (1 - 2 * e) * ((1 - 2 * e) * D (m + 1) e) := by
            rw [← mul_assoc, hinv, one_mul]
        _ = 0 := by rw [hkill, mul_zero]
  · exact D.apply_eq_zero_of_le (not_lt.mp hiq) e

theorem IsNormalized.apply_isIdempotentElem_mul {D : TruncHigherDerivation R A q}
    (hN : D.IsNormalized) {e : A} (he : IsIdempotentElem e) (i : ℕ) (a : A) :
    D i (e * a) = e * D i a :=
  hN.apply_mul_of_mem_constSubalgebra
    (fun _ hk0 _ ↦ hN.apply_eq_zero_of_isIdempotentElem he hk0) i a

theorem add_pow_prime_pow_of_natCast_eq_zero {S : Type*} [CommRing S] {p : ℕ}
    (hp : p.Prime) (hp0 : (p : S) = 0) (x y : S) :
    ∀ e : ℕ, (x + y) ^ (p ^ e) = x ^ (p ^ e) + y ^ (p ^ e)
  | 0 => by simp
  | e + 1 => by
    have hstep : ∀ u v : S, (u + v) ^ p = u ^ p + v ^ p := fun u v ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      rw [Commute.add_pow (Commute.all u v), Finset.sum_range_succ, Finset.sum_range_succ']
      have hmid : ∑ k ∈ Finset.range m,
          u ^ (k + 1) * v ^ (m + 1 - (k + 1)) * ((m + 1).choose (k + 1) : S) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rcases hp.dvd_choose_self (Nat.succ_pos k).ne'
            (by have := Finset.mem_range.mp hk; omega) with ⟨d, hd⟩
          rw [hd, Nat.cast_mul, hp0, zero_mul, mul_zero]
      simp only [Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, mul_one, Nat.choose_zero_right,
        Nat.choose_self, Nat.cast_one, hmid, zero_add]
      rw [add_comm]
    rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_prime_pow_of_natCast_eq_zero hp hp0 x y e,
      hstep]

/-- In prime characteristic `p`, any normalized truncated higher derivation `D` satisfies
`D i (a ^ p ^ e) = 0` for all `0 < i < p ^ e`. -/
theorem IsNormalized.apply_pow_char_pow_eq_zero {D : TruncHigherDerivation R A q}
    (hN : D.IsNormalized) {p : ℕ} [Fact p.Prime] [CharP A p] (a : A) (e : ℕ) {i : ℕ}
    (hi0 : 0 < i) (hipe : i < p ^ e) : D i (a ^ p ^ e) = 0 := by
  by_cases hiq : i < q
  · have hq : 0 < q := by omega
    let g : A[X] := ∑ k ∈ Finset.range (q - 1), Polynomial.C (D (k + 1) a) * Polynomial.X ^ k
    have hsplit : ∑ j ∈ Finset.range q, Polynomial.C (D j a) * Polynomial.X ^ j =
        Polynomial.C a + Polynomial.X * g := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
      rw [Finset.sum_range_succ', hN.apply_zero hq, pow_zero, mul_one, add_comm (Polynomial.C a)]
      congr 1; simp only [g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
    have hpA : (p : A[X]) = 0 := by rw [← Polynomial.C_eq_natCast, CharP.cast_eq_zero, map_zero]
    have hhom : D.taylorAlgHom (a ^ p ^ e) =
        Ideal.Quotient.mk _ (Polynomial.C (a ^ p ^ e) + Polynomial.X ^ (p ^ e) * g ^ (p ^ e)) := by
      rw [map_pow, taylorAlgHom_def, hsplit, ← map_pow,
        add_pow_prime_pow_of_natCast_eq_zero (Fact.out : p.Prime) hpA, ← map_pow, mul_pow]
    have hc := congr_arg (truncPolyCoeff (R := R) q i) hhom
    rw [truncPolyCoeff_taylorAlgHom, truncPolyCoeff_mk, ite_eq_left hiq, Polynomial.coeff_add,
      Polynomial.coeff_C_of_ne_zero hi0.ne', zero_add, Polynomial.coeff_X_pow_mul',
      ite_eq_right (not_le_of_gt hipe)] at hc
    exact hc
  · exact D.apply_eq_zero_of_le (not_lt.mp hiq) (a ^ p ^ e)

theorem IsNormalized.mem_span_pow_char_pow {p e : ℕ} [Fact p.Prime] [CharP A p]
    {D : TruncHigherDerivation R A (p ^ e)} (hN : D.IsNormalized) (y : A) {i : ℕ}
    (_hi : i < p ^ e) {x : A} (hx : x ∈ Ideal.span {y ^ p ^ e}) :
    D i x ∈ Ideal.span {y ^ p ^ e} := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [hN.apply_mul_of_mem_constSubalgebra fun _ hk0 hkq ↦ hN.apply_pow_char_pow_eq_zero y e hk0 hkq]
  exact Ideal.mem_span_singleton.mpr ⟨D i b, rfl⟩

end QuotientAndTaylor

/-! ### 5. Constructive Newton Extension on `AdjoinRoot` -/

section AdjoinRootExtension

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {q : ℕ}

/-- Coefficientwise pushforward `(S[X] ⧸ (X ^ n)) →ₐ[R] (T[X] ⧸ (X ^ n))` along `f : S →ₐ[R] T`. -/
noncomputable def mapTruncPoly {S T : Type*} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (n : ℕ) :
    (S[X] ⧸ Ideal.span {(Polynomial.X : S[X]) ^ n}) →ₐ[R]
      (T[X] ⧸ Ideal.span {(Polynomial.X : T[X]) ^ n}) :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : S[X]) ^ n})
    ((Ideal.Quotient.mkₐ R (Ideal.span {(Polynomial.X : T[X]) ^ n})).comp (Polynomial.mapAlgHom f))
    fun _ hp ↦ by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Polynomial.coe_mapAlgHom,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨g.map f, rfl⟩

@[simp, grind =] theorem mapTruncPoly_mk {S T : Type*} [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] (f : S →ₐ[R] T) (n : ℕ) (p : S[X]) :
    mapTruncPoly f n (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (p.map f.toRingHom) := by rfl

private lemma map_eval_eq_eval_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (p : S[X]) (x : S) : f (p.eval x) = (p.map f).eval (f x) := by
  rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]

private lemma poly_coeff_eval_add_C_mul_X_pow {B : Type*} [CommRing B] (P : B[X][X])
    (s : B[X]) (d : B) (n : ℕ) :
    (∀ k ≤ n, (P.eval (s + Polynomial.C d * Polynomial.X ^ (n + 1))).coeff k =
      (P.eval s).coeff k) ∧
    (P.eval (s + Polynomial.C d * Polynomial.X ^ (n + 1))).coeff (n + 1) =
      (P.eval s).coeff (n + 1) +
        (P.map (Polynomial.evalRingHom (0 : B))).derivative.eval (s.coeff 0) * d := by
  let y : B[X] := Polynomial.C d * Polynomial.X ^ (n + 1)
  obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add P s y
  have hsq : ∀ k ≤ n + 1, (c * y ^ 2).coeff k = 0 := fun k hk ↦ by
    rw [show c * y ^ 2 = Polynomial.X ^ (n + 2) * (c * Polynomial.C (d ^ 2) * Polynomial.X ^ n) by
      dsimp [y]; rw [mul_pow, ← map_pow, ← pow_mul]; ring,
      Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)]
  have hlin : P.derivative.eval s * y =
      Polynomial.X ^ (n + 1) * (P.derivative.eval s * Polynomial.C d) := by dsimp [y]; ring
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hkc := congr_arg (fun f : B[X] ↦ f.coeff k) hc.symm
    rw [Polynomial.coeff_add, Polynomial.coeff_add, hsq k (by omega), zero_add, hlin,
      Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), zero_add] at hkc; exact hkc
  · have hkc := congr_arg (fun f : B[X] ↦ f.coeff (n + 1)) hc.symm
    rw [Polynomial.coeff_add, Polynomial.coeff_add, hsq (n + 1) (le_refl _), zero_add, hlin,
      Polynomial.coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self, Polynomial.coeff_mul_C,
      Polynomial.coeff_zero_eq_eval_zero] at hkc
    have hder : (P.derivative.eval s).eval 0 =
        (P.map (Polynomial.evalRingHom (0 : B))).derivative.eval (s.coeff 0) := by
      rw [← Polynomial.coe_evalRingHom (0 : B),
        map_eval_eq_eval_map (Polynomial.evalRingHom (0 : B)), ← Polynomial.derivative_map,
        Polynomial.coe_evalRingHom, Polynomial.coeff_zero_eq_eval_zero]
    rw [hkc, hder]; ring

private noncomputable def polyNewtonStep {B : Type*} [CommRing B] (P : B[X][X]) (s₀ u : B) :
    ℕ → B[X]
  | 0 => Polynomial.C s₀
  | n + 1 =>
    let prev := polyNewtonStep P s₀ u n
    prev + Polynomial.C (-(u * (P.eval prev).coeff (n + 1))) * Polynomial.X ^ (n + 1)

private lemma coeff_zero_polyNewtonStep {B : Type*} [CommRing B] (P : B[X][X]) (s₀ u : B) :
    ∀ n : ℕ, (polyNewtonStep P s₀ u n).coeff 0 = s₀
  | 0 => Polynomial.coeff_C_zero
  | n + 1 => by
    rw [polyNewtonStep, Polynomial.coeff_add, mul_comm (Polynomial.C _),
      Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), add_zero]
    exact coeff_zero_polyNewtonStep P s₀ u n

private lemma coeff_polyNewtonStep_gt_eq_zero {B : Type*} [CommRing B] (P : B[X][X]) (s₀ u : B) :
    ∀ {n k : ℕ}, n < k → (polyNewtonStep P s₀ u n).coeff k = 0
  | 0, _, hk => Polynomial.coeff_C_of_ne_zero (by omega)
  | n + 1, _, hk => by
    rw [polyNewtonStep, Polynomial.coeff_add, coeff_polyNewtonStep_gt_eq_zero P s₀ u (by omega),
      zero_add, mul_comm (Polynomial.C _), Polynomial.coeff_X_pow_mul', ite_eq_left (by omega),
      Polynomial.coeff_C_of_ne_zero (by omega)]

private lemma coeff_polyNewtonStep_eq {B : Type*} [CommRing B] (P : B[X][X]) (s₀ u : B)
    {k n : ℕ} (hkn : k ≤ n) :
    (polyNewtonStep P s₀ u n).coeff k = (polyNewtonStep P s₀ u k).coeff k := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ _ _ ih =>
    rw [← ih, polyNewtonStep, Polynomial.coeff_add, mul_comm (Polynomial.C _),
      Polynomial.coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

private lemma eq_sum_range_polyNewtonStep {B : Type*} [CommRing B] (P : B[X][X]) (s₀ u : B)
    (n : ℕ) :
    polyNewtonStep P s₀ u n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((polyNewtonStep P s₀ u n).coeff k) * Polynomial.X ^ k := by
  ext m; by_cases hm : m < n + 1
  · rw [coeff_sum_range_C_mul_X_pow _ hm]
  · rw [coeff_polyNewtonStep_gt_eq_zero P s₀ u (by omega)]
    simp only [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, hm,
      ↓reduceIte]

private lemma coeff_eval_polyNewtonStep {B : Type*} [CommRing B] (P : B[X][X]) (s₀ u : B)
    (h0 : (P.eval (Polynomial.C s₀)).coeff 0 = 0)
    (hu : (P.map (Polynomial.evalRingHom (0 : B))).derivative.eval s₀ * u = 1) :
    ∀ n k : ℕ, k ≤ n → (P.eval (polyNewtonStep P s₀ u n)).coeff k = 0
  | 0, 0, _ => h0
  | n + 1, k, hk => by
    have ⟨hlt, hsucc⟩ := poly_coeff_eval_add_C_mul_X_pow P (polyNewtonStep P s₀ u n)
      (-(u * (P.eval (polyNewtonStep P s₀ u n)).coeff (n + 1))) n
    by_cases hkn : k ≤ n
    · rw [polyNewtonStep, hlt k hkn]; exact coeff_eval_polyNewtonStep P s₀ u h0 hu n k hkn
    · obtain rfl : k = n + 1 := by omega
      rw [polyNewtonStep, hsucc, coeff_zero_polyNewtonStep]
      linear_combination -(P.eval (polyNewtonStep P s₀ u n)).coeff (n + 1) * hu

private lemma eval₂_of_root_eq {G : A[X]} (p : A[X]) :
    p.eval₂ (AdjoinRoot.of G) (AdjoinRoot.root G) = AdjoinRoot.mk G p := by
  rw [← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

private noncomputable def adjoinRootCoeffLiftAlgHom (D : TruncHigherDerivation R A q) (G : A[X]) :
    A →ₐ[R] (AdjoinRoot G)[X] ⧸ Ideal.span {(Polynomial.X : (AdjoinRoot G)[X]) ^ q} :=
  (mapTruncPoly (IsScalarTower.toAlgHom R A (AdjoinRoot G)) q).comp D.taylorAlgHom

private noncomputable def adjoinRootLiftPoly (D : TruncHigherDerivation R A q) (G : A[X]) :
    (AdjoinRoot G)[X][X] :=
  G.sum fun m c ↦ Polynomial.C (∑ j ∈ Finset.range q,
    Polynomial.C (AdjoinRoot.of G (D j c)) * Polynomial.X ^ j) * Polynomial.X ^ m

private lemma coeff_adjoinRootLiftPoly (D : TruncHigherDerivation R A q) (G : A[X]) (m : ℕ) :
    (adjoinRootLiftPoly D G).coeff m = ∑ j ∈ Finset.range q,
      Polynomial.C (AdjoinRoot.of G (D j (G.coeff m))) * Polynomial.X ^ j := by
  dsimp [adjoinRootLiftPoly, Polynomial.sum]
  simp only [Polynomial.C_mul_X_pow_eq_monomial (R := (AdjoinRoot G)[X]),
    Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Polynomial.mem_support_iff]
  split_ifs with hm
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hm]; simp

private lemma map_mk_adjoinRootLiftPoly (D : TruncHigherDerivation R A q) (G : A[X]) :
    (adjoinRootLiftPoly D G).map
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : (AdjoinRoot G)[X]) ^ q})) =
      G.map (adjoinRootCoeffLiftAlgHom D G).toRingHom := by
  ext m; rw [Polynomial.coeff_map, Polynomial.coeff_map, coeff_adjoinRootLiftPoly]
  simp [adjoinRootCoeffLiftAlgHom, taylorAlgHom_def, mapTruncPoly_mk, AdjoinRoot.algebraMap_eq]

private lemma map_evalZero_adjoinRootLiftPoly (D : TruncHigherDerivation R A q)
    (hN : D.IsNormalized) (hq : 0 < q) (G : A[X]) :
    (adjoinRootLiftPoly D G).map (Polynomial.evalRingHom (0 : AdjoinRoot G)) =
      G.map (AdjoinRoot.of G) := by
  ext m; rw [Polynomial.coeff_map, Polynomial.coeff_map, coeff_adjoinRootLiftPoly,
    Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero,
    coeff_sum_range_C_mul_X_pow _ hq, hN.apply_zero hq]

private lemma eq_of_eval_eq_zero_of_isNilpotent_sub {S : Type*} [CommRing S] (P : S[X])
    {s₁ s₂ : S} (he₁ : P.eval s₁ = 0) (he₂ : P.eval s₂ = 0)
    (hu : IsUnit (P.derivative.eval s₂)) (hnil : IsNilpotent (s₁ - s₂)) : s₁ = s₂ := by
  obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add P s₂ (s₁ - s₂)
  rw [add_sub_cancel, he₁, he₂, add_zero] at hc; obtain ⟨v, hv⟩ := hu.exists_left_inv
  have hstep : s₁ - s₂ = (-v * c) * (s₁ - s₂) ^ 2 := by
    have hlin : P.derivative.eval s₂ * (s₁ - s₂) = -(c * (s₁ - s₂) ^ 2) := by linear_combination hc
    calc s₁ - s₂ = v * (P.derivative.eval s₂ * (s₁ - s₂)) := by rw [← mul_assoc, hv, one_mul]
      _ = (-v * c) * (s₁ - s₂) ^ 2 := by rw [hlin]; ring
  have hpow : ∀ k : ℕ, s₁ - s₂ = (-v * c) ^ k * (s₁ - s₂) ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc s₁ - s₂ = (-v * c) ^ k * (s₁ - s₂) ^ (k + 1) := ih
        _ = (-v * c) ^ k * ((s₁ - s₂) ^ k * (s₁ - s₂)) := by rw [pow_succ]
        _ = (-v * c) ^ k * ((s₁ - s₂) ^ k * ((-v * c) * (s₁ - s₂) ^ 2)) :=
            congr_arg (fun t ↦ (-v * c) ^ k * ((s₁ - s₂) ^ k * t)) hstep
        _ = (-v * c) ^ (k + 1) * (s₁ - s₂) ^ (k + 2) := by ring
  obtain ⟨N, hN⟩ := hnil; exact sub_eq_zero.mp (by rw [hpow N, pow_succ, hN, zero_mul, mul_zero])

private lemma adjoinRootNewtonEvalZero (D : TruncHigherDerivation R A q) (hN : D.IsNormalized)
    (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) :
    G.eval₂ (↑(adjoinRootCoeffLiftAlgHom D G) :
        A →+* ((AdjoinRoot G)[X] ⧸ Ideal.span {(Polynomial.X : (AdjoinRoot G)[X]) ^ q}))
      (Ideal.Quotient.mk _ (polyNewtonStep (adjoinRootLiftPoly D G)
        (AdjoinRoot.root G) ↑(hu.unit⁻¹) (q - 1))) = 0 := by
  change G.eval₂ (adjoinRootCoeffLiftAlgHom D G).toRingHom _ = 0
  by_cases hq : 0 < q
  · rw [← Polynomial.eval_map, ← map_mk_adjoinRootLiftPoly,
      ← map_eval_eq_eval_map (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
      mem_span_X_pow_iff]; intro k hk
    have h0 : ((adjoinRootLiftPoly D G).eval (Polynomial.C (AdjoinRoot.root G))).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom (0 : AdjoinRoot G),
        map_eval_eq_eval_map (Polynomial.evalRingHom (0 : AdjoinRoot G)),
        map_evalZero_adjoinRootLiftPoly D hN hq G, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_map]; exact AdjoinRoot.eval₂_root G
    have hu1 : ((adjoinRootLiftPoly D G).map
        (Polynomial.evalRingHom (0 : AdjoinRoot G))).derivative.eval
        (AdjoinRoot.root G) * ↑(hu.unit⁻¹) = 1 := by
      rw [map_evalZero_adjoinRootLiftPoly D hN hq G, Polynomial.derivative_map,
        Polynomial.eval_map, eval₂_of_root_eq]; exact hu.mul_val_inv
    exact coeff_eval_polyNewtonStep _ _ _ h0 hu1 (q - 1) k (by omega)
  · obtain rfl : q = 0 := by omega
    rw [← Polynomial.eval_map, ← map_mk_adjoinRootLiftPoly,
      ← map_eval_eq_eval_map (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, pow_zero]; exact one_dvd _

private noncomputable def adjoinRootTaylorAlgHom (D : TruncHigherDerivation R A q)
    (hN : D.IsNormalized) (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) :
    AdjoinRoot G →ₐ[R] (AdjoinRoot G)[X] ⧸ Ideal.span {(Polynomial.X : (AdjoinRoot G)[X]) ^ q} :=
  AdjoinRoot.liftAlgHom G (adjoinRootCoeffLiftAlgHom D G)
    (Ideal.Quotient.mk _ (polyNewtonStep (adjoinRootLiftPoly D G)
      (AdjoinRoot.root G) ↑(hu.unit⁻¹) (q - 1))) (adjoinRootNewtonEvalZero D hN G hu)

/-- Constructive Newton extension of a normalized truncated higher `R`-derivation `D` from `A` to
`AdjoinRoot G`, assuming `AdjoinRoot.mk G G.derivative` is a unit in `AdjoinRoot G`. -/
noncomputable def extendAdjoinRoot (D : TruncHigherDerivation R A q) (hN : D.IsNormalized)
    (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) :
    TruncHigherDerivation R (AdjoinRoot G) q :=
  ofTruncPolyAlgHom (adjoinRootTaylorAlgHom D hN G hu)

/-- Evaluation at `X = 0` on `S[X] ⧸ (X ^ n)` when `0 < n`. -/
noncomputable def truncPolyEvalZero {S : Type*} [CommRing S] {n : ℕ} (hn : 0 < n) :
    (S[X] ⧸ Ideal.span {(Polynomial.X : S[X]) ^ n}) →+* S :=
  Ideal.Quotient.lift _ (Polynomial.evalRingHom 0) fun _ hf ↦ by
    have hc := (mem_span_X_pow_iff.mp hf) 0 hn; rwa [Polynomial.coeff_zero_eq_eval_zero] at hc

@[simp, grind =] theorem truncPolyEvalZero_mk {S : Type*} [CommRing S] {n : ℕ}
    (hn : 0 < n) (p : S[X]) :
    truncPolyEvalZero hn (Ideal.Quotient.mk _ p) = p.coeff 0 := by
  change (Polynomial.evalRingHom 0) p = p.coeff 0
  rw [Polynomial.coe_evalRingHom, Polynomial.coeff_zero_eq_eval_zero]

theorem truncPolyEvalZero_eq_truncPolyCoeff {S : Type*} [CommRing S] [Algebra R S] {n : ℕ}
    (hn : 0 < n) (x : S[X] ⧸ Ideal.span {(Polynomial.X : S[X]) ^ n}) :
    truncPolyEvalZero hn x = truncPolyCoeff (R := R) n 0 x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [truncPolyEvalZero_mk, truncPolyCoeff_mk, ite_eq_left hn]

private lemma isNilpotent_of_truncPolyEvalZero {S : Type*} [CommRing S] {n : ℕ} (hn : 0 < n)
    {x : S[X] ⧸ Ideal.span {(Polynomial.X : S[X]) ^ n}}
    (hx : IsNilpotent (truncPolyEvalZero hn x)) : IsNilpotent x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [truncPolyEvalZero_mk] at hx
  obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.mpr (by simp : (p - Polynomial.C (p.coeff 0)).coeff 0 = 0)
  have hz : IsNilpotent (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : S[X]) ^ n}) Polynomial.X) :=
    ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl⟩
  have hmk : (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : S[X]) ^ n}) p) =
      Ideal.Quotient.mk _ (Polynomial.C (p.coeff 0)) +
        Ideal.Quotient.mk _ Polynomial.X * Ideal.Quotient.mk _ g := by
    conv_lhs => rw [show p = Polynomial.C (p.coeff 0) + Polynomial.X * g by linear_combination hg]
    rw [map_add, map_mul]
  rw [hmk]; exact Commute.isNilpotent_add (Commute.all _ _)
    (hx.map ((Ideal.Quotient.mk _).comp Polynomial.C))
    (Commute.isNilpotent_mul_right (Commute.all _ _) hz)

private lemma adjoinRoot_ringHom_eq_of_nilpotent_ker {G : A[X]}
    (hu : IsUnit (AdjoinRoot.mk G G.derivative)) {S : Type*} [CommRing S]
    (π : S →+* AdjoinRoot G) (ι : AdjoinRoot G →+* S) (hπι : π.comp ι = RingHom.id _)
    (hnil : ∀ s : S, π s = 0 → IsNilpotent s) (φ₁ φ₂ : AdjoinRoot G →+* S)
    (hA : φ₁.comp (AdjoinRoot.of G) = φ₂.comp (AdjoinRoot.of G))
    (hπA : π.comp (φ₁.comp (AdjoinRoot.of G)) = AdjoinRoot.of G)
    (hπ₁ : π (φ₁ (AdjoinRoot.root G)) = AdjoinRoot.root G)
    (hπ₂ : π (φ₂ (AdjoinRoot.root G)) = AdjoinRoot.root G) : φ₁ = φ₂ := by
  let P : S[X] := G.map (φ₁.comp (AdjoinRoot.of G))
  have he₁ : P.eval (φ₁ (AdjoinRoot.root G)) = 0 := by
    have h0 := congr_arg φ₁ (AdjoinRoot.eval₂_root G)
    rwa [Polynomial.hom_eval₂, map_zero, ← Polynomial.eval_map] at h0
  have he₂ : P.eval (φ₂ (AdjoinRoot.root G)) = 0 := by
    have h0 := congr_arg φ₂ (AdjoinRoot.eval₂_root G)
    rwa [Polynomial.hom_eval₂, map_zero, ← hA, ← Polynomial.eval_map] at h0
  have hunit : IsUnit (P.derivative.eval (φ₂ (AdjoinRoot.root G))) := by
    let y := P.derivative.eval (φ₂ (AdjoinRoot.root G))
    let u₀ := ι (AdjoinRoot.mk G G.derivative)
    have hdiff : π (y - u₀) = 0 := by
      rw [map_sub, show π u₀ = AdjoinRoot.mk G G.derivative from RingHom.congr_fun hπι _]; dsimp [y]
      rw [map_eval_eq_eval_map π P.derivative, ← Polynomial.derivative_map, Polynomial.map_map,
        hπA, hπ₂, Polynomial.derivative_map, Polynomial.eval_map, eval₂_of_root_eq, sub_self]
    rw [show P.derivative.eval (φ₂ (AdjoinRoot.root G)) = u₀ + (y - u₀) by dsimp [y]; ring]
    exact (hnil _ hdiff).isUnit_add_left_of_commute (hu.map ι) (Commute.all _ _)
  exact AdjoinRoot.ringHom_ext hA (eq_of_eval_eq_zero_of_isNilpotent_sub P he₁ he₂ hunit
    (hnil _ (by rw [map_sub, hπ₁, hπ₂, sub_self])))

theorem extendAdjoinRoot_isNormalized (D : TruncHigherDerivation R A q) (hN : D.IsNormalized)
    (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) :
    (D.extendAdjoinRoot hN G hu).IsNormalized := by
  rw [extendAdjoinRoot, isNormalized_ofTruncPolyAlgHom_iff]; intro hq
  have hring : (truncPolyEvalZero hq).comp (adjoinRootTaylorAlgHom D hN G hu).toRingHom =
      RingHom.id (AdjoinRoot G) := by
    apply AdjoinRoot.ringHom_ext
    · ext a; change truncPolyEvalZero hq (adjoinRootTaylorAlgHom D hN G hu (AdjoinRoot.of G a)) = _
      rw [adjoinRootTaylorAlgHom, AdjoinRoot.liftAlgHom_of]; dsimp [adjoinRootCoeffLiftAlgHom]
      rw [taylorAlgHom_def, mapTruncPoly_mk, truncPolyEvalZero_mk]
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IsScalarTower.coe_toAlgHom',
        AdjoinRoot.algebraMap_eq]
      rw [coeff_sum_range_C_mul_X_pow (fun j ↦ AdjoinRoot.of G (D j a)) hq, hN.apply_zero hq]
    · change truncPolyEvalZero hq (adjoinRootTaylorAlgHom D hN G hu (AdjoinRoot.root G)) = _
      rw [adjoinRootTaylorAlgHom, AdjoinRoot.liftAlgHom_root, truncPolyEvalZero_mk,
        coeff_zero_polyNewtonStep]; rfl
  intro b; rw [← truncPolyEvalZero_eq_truncPolyCoeff (R := R) hq]
  exact RingHom.congr_fun hring b

@[simp, grind =] theorem extendAdjoinRoot_of (D : TruncHigherDerivation R A q)
    (hN : D.IsNormalized) (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) (i : ℕ)
    (a : A) :
    D.extendAdjoinRoot hN G hu i (AdjoinRoot.of G a) = AdjoinRoot.of G (D i a) := by
  rw [extendAdjoinRoot, ofTruncPolyAlgHom_apply, adjoinRootTaylorAlgHom, AdjoinRoot.liftAlgHom_of]
  dsimp [adjoinRootCoeffLiftAlgHom]; rw [taylorAlgHom_def, mapTruncPoly_mk, truncPolyCoeff_mk]
  split_ifs with hi
  · simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IsScalarTower.coe_toAlgHom',
      AdjoinRoot.algebraMap_eq]
    exact coeff_sum_range_C_mul_X_pow (fun j ↦ AdjoinRoot.of G (D j a)) hi
  · rw [D.apply_eq_zero_of_le (not_lt.mp hi), map_zero]

/-- Under `taylorAlgHom`, `AdjoinRoot.root G` annihilates `G` mapped along
`taylorAlgHom ∘ of G`. -/
theorem eval_map_taylorAlgHom_extendAdjoinRoot_root (D : TruncHigherDerivation R A q)
    (hN : D.IsNormalized) (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) :
    (G.map ((D.extendAdjoinRoot hN G hu).taylorAlgHom.toRingHom.comp (AdjoinRoot.of G))).eval
      ((D.extendAdjoinRoot hN G hu).taylorAlgHom (AdjoinRoot.root G)) = 0 := by
  have h0 := congr_arg (D.extendAdjoinRoot hN G hu).taylorAlgHom.toRingHom (AdjoinRoot.eval₂_root G)
  rwa [Polynomial.hom_eval₂, map_zero, ← Polynomial.eval_map] at h0

/-- Explicit Newton recurrence for `extendAdjoinRoot` on `AdjoinRoot.root G` in degree `0 < i < q`:
`G'(t) * E i t + [X ^ i] G^#(s_{< i}(X)) = 0`. -/
theorem extendAdjoinRoot_root_rec (D : TruncHigherDerivation R A q) (hN : D.IsNormalized)
    (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) {i : ℕ} (hi0 : 0 < i) (hiq : i < q) :
    AdjoinRoot.mk G G.derivative * D.extendAdjoinRoot hN G hu i (AdjoinRoot.root G) +
      ((G.sum fun m c ↦ Polynomial.C (∑ j ∈ Finset.range q,
        Polynomial.C (AdjoinRoot.of G (D j c)) * Polynomial.X ^ j) * Polynomial.X ^ m).eval
        (∑ k ∈ Finset.range i,
          Polynomial.C (D.extendAdjoinRoot hN G hu k (AdjoinRoot.root G)) *
            Polynomial.X ^ k)).coeff i = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
  let P := adjoinRootLiftPoly D G; let E := D.extendAdjoinRoot hN G hu
  have hEk : ∀ k < q, E k (AdjoinRoot.root G) =
      (polyNewtonStep P (AdjoinRoot.root G) ↑(hu.unit⁻¹) (q - 1)).coeff k := fun k hk ↦ by
    change truncPolyCoeff (R := R) q k (adjoinRootTaylorAlgHom D hN G hu (AdjoinRoot.root G)) = _
    rw [adjoinRootTaylorAlgHom, AdjoinRoot.liftAlgHom_root, truncPolyCoeff_mk, ite_eq_left hk]
  have hs_eq : ∑ k ∈ Finset.range (n + 1), Polynomial.C (E k (AdjoinRoot.root G)) *
        Polynomial.X ^ k = polyNewtonStep P (AdjoinRoot.root G) ↑(hu.unit⁻¹) n := by
    rw [eq_sum_range_polyNewtonStep P (AdjoinRoot.root G) ↑(hu.unit⁻¹) n]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rw [hEk k (by omega), coeff_polyNewtonStep_eq P _ _ (by omega : k ≤ q - 1),
      ← coeff_polyNewtonStep_eq P _ _ (by omega : k ≤ n)]
  have hEn1 : E (n + 1) (AdjoinRoot.root G) =
      -(↑(hu.unit⁻¹) * (P.eval (polyNewtonStep P (AdjoinRoot.root G) ↑(hu.unit⁻¹) n)).coeff
        (n + 1)) := by
    rw [hEk (n + 1) hiq, coeff_polyNewtonStep_eq P _ _ (by omega : n + 1 ≤ q - 1), polyNewtonStep,
      Polynomial.coeff_add, coeff_polyNewtonStep_gt_eq_zero P _ _ (Nat.lt_succ_self n), zero_add,
      mul_comm (Polynomial.C _), Polynomial.coeff_X_pow_mul', ite_eq_left (le_refl _), Nat.sub_self,
      Polynomial.coeff_C_zero]
  change AdjoinRoot.mk G G.derivative * E (n + 1) (AdjoinRoot.root G) +
    (P.eval (∑ k ∈ Finset.range (n + 1),
      Polynomial.C (E k (AdjoinRoot.root G)) * Polynomial.X ^ k)).coeff (n + 1) = 0
  rw [hs_eq, hEn1]
  linear_combination -(P.eval (polyNewtonStep P (AdjoinRoot.root G) ↑(hu.unit⁻¹) n)).coeff (n + 1) *
    hu.mul_val_inv

/-- Explicit degree-1 formula on `AdjoinRoot.root G` when `1 < q`:
`G'(t) * E 1 t + ∑_m (D 1 c_m) * t ^ m = 0`. -/
theorem extendAdjoinRoot_one_root (D : TruncHigherDerivation R A q) (hN : D.IsNormalized)
    (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) (hq : 1 < q) :
    AdjoinRoot.mk G G.derivative * D.extendAdjoinRoot hN G hu 1 (AdjoinRoot.root G) +
      G.sum (fun m c ↦ AdjoinRoot.of G (D 1 c) * AdjoinRoot.root G ^ m) = 0 := by
  have hEN := extendAdjoinRoot_isNormalized D hN G hu
  have hrec := extendAdjoinRoot_root_rec D hN G hu Nat.one_pos hq
  rw [Finset.sum_range_one, pow_zero, mul_one, hEN.apply_zero (by omega)] at hrec
  suffices hcoeff : ((adjoinRootLiftPoly D G).eval (Polynomial.C (AdjoinRoot.root G))).coeff 1 =
      G.sum (fun m c ↦ AdjoinRoot.of G (D 1 c) * AdjoinRoot.root G ^ m) by exact hcoeff ▸ hrec
  dsimp [adjoinRootLiftPoly, Polynomial.sum]
  rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
    ← Polynomial.C_pow, Polynomial.coeff_mul_C, coeff_sum_range_C_mul_X_pow _ hq]

/-- Uniqueness of normalized truncated higher derivations on `AdjoinRoot G` extending `D`. -/
theorem eq_extendAdjoinRoot (D : TruncHigherDerivation R A q) (hN : D.IsNormalized)
    (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative))
    (D' : TruncHigherDerivation R (AdjoinRoot G) q) (hN' : D'.IsNormalized)
    (hA : ∀ i < q, ∀ a : A, D' i (AdjoinRoot.of G a) = AdjoinRoot.of G (D i a)) :
    D' = D.extendAdjoinRoot hN G hu := by
  by_cases hq : 0 < q
  · let E := D.extendAdjoinRoot hN G hu; have hEN := extendAdjoinRoot_isNormalized D hN G hu
    have hcomp : D'.taylorAlgHom.toRingHom.comp (AdjoinRoot.of G) =
        E.taylorAlgHom.toRingHom.comp (AdjoinRoot.of G) := by
      ext a; change D'.taylorAlgHom (AdjoinRoot.of G a) = E.taylorAlgHom (AdjoinRoot.of G a)
      rw [taylorAlgHom_def, taylorAlgHom_def]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hA j (Finset.mem_range.mp hj) a, extendAdjoinRoot_of]
    have hhom_ring := adjoinRoot_ringHom_eq_of_nilpotent_ker hu (truncPolyEvalZero hq)
      ((Ideal.Quotient.mk _).comp Polynomial.C) (RingHom.ext fun _ ↦ by simp [truncPolyEvalZero_mk])
      (fun s hs ↦ isNilpotent_of_truncPolyEvalZero hq (hs ▸ IsNilpotent.zero))
      D'.taylorAlgHom.toRingHom E.taylorAlgHom.toRingHom hcomp
      (by ext a; rw [RingHom.comp_apply, hcomp, RingHom.comp_apply,
        truncPolyEvalZero_eq_truncPolyCoeff (R := R) hq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        truncPolyCoeff_taylorAlgHom, extendAdjoinRoot_of, hN.apply_zero hq])
      (by rw [truncPolyEvalZero_eq_truncPolyCoeff (R := R) hq, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, truncPolyCoeff_taylorAlgHom, hN'.apply_zero hq])
      (by rw [truncPolyEvalZero_eq_truncPolyCoeff (R := R) hq, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, truncPolyCoeff_taylorAlgHom, hEN.apply_zero hq])
    rw [← ofTruncPolyAlgHom_taylorAlgHom D', AlgHom.ext (RingHom.congr_fun hhom_ring),
      ofTruncPolyAlgHom_taylorAlgHom]
  · ext i hi; omega

private noncomputable def truncPolyComul {S : Type*} [CommRing S] {p e : ℕ}
    (hp : p.Prime) (hpS : (p : S) = 0) :
    (S[X] ⧸ Ideal.span {(Polynomial.X : S[X]) ^ (p ^ e)}) →+*
      ((S[X] ⧸ Ideal.span {(Polynomial.X : S[X]) ^ (p ^ e)})[X] ⧸
        Ideal.span {(Polynomial.X : (S[X] ⧸ Ideal.span {(Polynomial.X : S[X]) ^ (p ^ e)})[X]) ^
          (p ^ e)}) :=
  let I₁ : Ideal S[X] := Ideal.span {(Polynomial.X : S[X]) ^ (p ^ e)}
  let Q₁ := S[X] ⧸ I₁; let I₂ : Ideal Q₁[X] := Ideal.span {(Polynomial.X : Q₁[X]) ^ (p ^ e)}
  let proj₂ : S[X][X] →+* Q₁[X] ⧸ I₂ :=
    (Ideal.Quotient.mk I₂).comp (Polynomial.mapRingHom (Ideal.Quotient.mk I₁))
  Ideal.Quotient.lift I₁ (proj₂.comp (Algebra.polyComulAlgHom (R := S) (A := S)).toRingHom)
    fun _ hf ↦ by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
      have hpQ₂ : (p : Q₁[X] ⧸ I₂) = 0 := by
        rw [← map_natCast (proj₂.comp (Polynomial.C.comp Polynomial.C)), hpS, map_zero]
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow,
        Algebra.polyComulAlgHom_X, map_mul, map_pow, map_add,
        add_pow_prime_pow_of_natCast_eq_zero hp hpQ₂]
      have hz : proj₂ (Polynomial.C Polynomial.X) ^ (p ^ e) = 0 := by
        dsimp [proj₂]; rw [Polynomial.map_C, ← map_pow, ← Polynomial.C_pow, ← map_pow,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),
          map_zero, map_zero]
      have hw : proj₂ Polynomial.X ^ (p ^ e) = 0 := by
        dsimp [proj₂]; rw [Polynomial.map_X, ← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [hz, hw, add_zero, zero_mul]

private lemma truncPolyCoeff_truncPolyComul {S : Type*} [CommRing S] [Algebra R S] {p e : ℕ}
    (hp : p.Prime) (hpS : (p : S) = 0) (f : S[X]) {i j : ℕ} (hi : i < p ^ e) (hj : j < p ^ e) :
    truncPolyCoeff (R := R) (p ^ e) i (truncPolyCoeff (R := R) (p ^ e) j
        (truncPolyComul (S := S) (e := e) hp hpS (Ideal.Quotient.mk _ f))) =
      (i + j).choose i • f.coeff (i + j) := by
  have hmk : truncPolyComul (S := S) (e := e) hp hpS (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ ((Algebra.polyComulAlgHom (R := S) (A := S) f).map
        (Ideal.Quotient.mk _)) := rfl
  rw [hmk, truncPolyCoeff_mk, ite_eq_left hj, Polynomial.coeff_map, truncPolyCoeff_mk,
    ite_eq_left hi, Algebra.coeff_coeff_polyComulAlgHom]

private lemma truncPoly_ext {S : Type*} [CommRing S] [Algebra R S] {n : ℕ}
    {x y : S[X] ⧸ Ideal.span {(Polynomial.X : S[X]) ^ n}}
    (h : ∀ i < n, truncPolyCoeff (R := R) n i x = truncPolyCoeff (R := R) n i y) : x = y := by
  obtain ⟨px, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨py, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.eq, mem_span_X_pow_iff]; intro i hi; have hc := h i hi
  rwa [truncPolyCoeff_mk, ite_eq_left hi, truncPolyCoeff_mk, ite_eq_left hi, ← sub_eq_zero,
    ← Polynomial.coeff_sub] at hc

/-- In prime characteristic `p`, `extendAdjoinRoot` of order `q = p ^ e` preserves iterativity. -/
theorem IsIterative.extendAdjoinRoot {p e : ℕ} [Fact p.Prime] [CharP A p]
    {D : TruncHigherDerivation R A (p ^ e)} (hN : D.IsNormalized) (hIt : D.IsIterative)
    (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) :
    (D.extendAdjoinRoot hN G hu).IsIterative := by
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  let E := D.extendAdjoinRoot hN G hu; have hEN := extendAdjoinRoot_isNormalized D hN G hu
  have hpB : (p : AdjoinRoot G) = 0 := by
    rw [← map_natCast (AdjoinRoot.of G), CharP.cast_eq_zero A p, map_zero]
  let Q₁ := (AdjoinRoot G)[X] ⧸ Ideal.span {(Polynomial.X : (AdjoinRoot G)[X]) ^ (p ^ e)}
  let Q₂ := Q₁[X] ⧸ Ideal.span {(Polynomial.X : Q₁[X]) ^ (p ^ e)}
  let ψ₁ : AdjoinRoot G →+* Q₂ :=
    (mapTruncPoly E.taylorAlgHom (p ^ e)).toRingHom.comp E.taylorAlgHom.toRingHom
  let ψ₂ : AdjoinRoot G →+* Q₂ :=
    (truncPolyComul (S := AdjoinRoot G) (e := e) Fact.out hpB).comp E.taylorAlgHom.toRingHom
  have hcoeff_ψ₁ : ∀ (b : AdjoinRoot G) {i j : ℕ}, i < p ^ e → j < p ^ e →
      truncPolyCoeff (R := R) (p ^ e) i (truncPolyCoeff (R := R) (p ^ e) j (ψ₁ b)) =
        E i (E j b) := fun b i j _ hj ↦ by
    dsimp [ψ₁]; rw [taylorAlgHom_def, mapTruncPoly_mk, truncPolyCoeff_mk, ite_eq_left hj,
      Polynomial.map_sum]
    have hinner : (∑ k ∈ Finset.range (p ^ e),
        (Polynomial.C (E k b) * Polynomial.X ^ k).map E.taylorAlgHom.toRingHom).coeff j =
        E.taylorAlgHom (E j b) := by
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      exact coeff_sum_range_C_mul_X_pow (fun k ↦ E.taylorAlgHom (E k b)) hj
    rw [hinner, truncPolyCoeff_taylorAlgHom]
  have hcoeff_ψ₂ : ∀ (b : AdjoinRoot G) {i j : ℕ}, i < p ^ e → j < p ^ e →
      truncPolyCoeff (R := R) (p ^ e) i (truncPolyCoeff (R := R) (p ^ e) j (ψ₂ b)) =
        if i + j < p ^ e then (i + j).choose i • E (i + j) b else 0 := fun b i j hi hj ↦ by
    dsimp [ψ₂]; rw [taylorAlgHom_def, truncPolyCoeff_truncPolyComul (R := R) Fact.out hpB _ hi hj]
    split_ifs with hij
    · rw [coeff_sum_range_C_mul_X_pow _ hij]
    · simp only [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, hij,
        ↓reduceIte, smul_zero]
  have hψA : ψ₁.comp (AdjoinRoot.of G) = ψ₂.comp (AdjoinRoot.of G) := by
    ext a; refine truncPoly_ext (R := R) fun j hj ↦ truncPoly_ext (R := R) fun i hi ↦ ?_
    simp only [RingHom.comp_apply]
    rw [hcoeff_ψ₁ _ hi hj, hcoeff_ψ₂ _ hi hj, extendAdjoinRoot_of, extendAdjoinRoot_of, hIt hi hj a]
    split_ifs with hij
    · rw [map_nsmul]; exact congr_arg _ (extendAdjoinRoot_of D hN G hu _ _).symm
    · rw [map_zero]
  let cc : Q₂ →+* AdjoinRoot G := (truncPolyEvalZero hq).comp (truncPolyEvalZero hq)
  have hcc_eq : ∀ u : Q₂,
      cc u = truncPolyCoeff (R := R) (p ^ e) 0 (truncPolyCoeff (R := R) (p ^ e) 0 u) := fun u ↦ by
    rw [RingHom.comp_apply, truncPolyEvalZero_eq_truncPolyCoeff (R := R) hq,
      truncPolyEvalZero_eq_truncPolyCoeff (R := R) hq]
  let ιQ₂ : AdjoinRoot G →+* Q₂ :=
    ((Ideal.Quotient.mk _).comp (Polynomial.mapRingHom (Ideal.Quotient.mk _))).comp
      (Polynomial.C.comp Polynomial.C)
  have hψ_eq : ψ₁ = ψ₂ := adjoinRoot_ringHom_eq_of_nilpotent_ker hu cc ιQ₂
    (RingHom.ext fun b ↦ by
      change truncPolyEvalZero hq (truncPolyEvalZero hq
        (Ideal.Quotient.mk _ ((Polynomial.C (Polynomial.C b)).map (Ideal.Quotient.mk _)))) = b
      rw [Polynomial.map_C, truncPolyEvalZero_mk, Polynomial.coeff_C_zero, truncPolyEvalZero_mk,
        Polynomial.coeff_C_zero])
    (fun s hs ↦ isNilpotent_of_truncPolyEvalZero hq
      (isNilpotent_of_truncPolyEvalZero hq (hs ▸ IsNilpotent.zero)))
    ψ₁ ψ₂ hψA
    (RingHom.ext fun a ↦ by
      change cc (ψ₁ (AdjoinRoot.of G a)) = AdjoinRoot.of G a
      rw [hcc_eq, hcoeff_ψ₁ _ hq hq, hEN.apply_zero hq, hEN.apply_zero hq])
    (by rw [hcc_eq, hcoeff_ψ₁ _ hq hq, hEN.apply_zero hq, hEN.apply_zero hq])
    (by rw [hcc_eq, hcoeff_ψ₂ _ hq hq, ite_eq_left hq, Nat.add_zero, Nat.choose_zero_right,
      one_smul, hEN.apply_zero hq])
  intro i j hi hj b
  have hc := congr_arg
    (fun u : Q₂ ↦ truncPolyCoeff (R := R) (p ^ e) i (truncPolyCoeff (R := R) (p ^ e) j u))
    (RingHom.congr_fun hψ_eq b)
  rwa [hcoeff_ψ₁ b hi hj, hcoeff_ψ₂ b hi hj] at hc

end AdjoinRootExtension

end TruncHigherDerivation
end Algebra
