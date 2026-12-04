module

public import PaperLib.Algebra.Polynomial.BivariateShift
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Cyclotomic Generating Functions, Quotient Divisibility, and Positivity Conjectures

This module develops the theory of cyclotomic generating functions (CGFs) in `ℤ[X]` following
Billey and Swanson, including their four-way equivalence (`Polynomial.isCyclotomicGenFun_tfae`),
the multiset divisor inclusion criterion and explicit cyclotomic quotient formula for products of
`(1 - X ^ c)` (`Polynomial.prod_one_sub_X_pow_dvd_iff_multiset_divisors_le` and
`Polynomial.prod_one_sub_X_pow_div_eq_prod_cyclotomic`), and canonical `Prop` formulations of three
open coefficient-positivity conjectures: Stanton's fake Gaussian polynomial conjecture, the
Gatzweiler–Krattenthaler Gaussian `q`-binomial ratio conjecture (together with its reduced ordered
interval formulation), and the Stanton–Gatzweiler–Krattenthaler conjecture.

## Main declarations

* `Polynomial.IsCyclotomicGenFun`, `Polynomial.isCyclotomicGenFun_def`,
  `Polynomial.isCyclotomicGenFun_iff`, `Polynomial.IsCyclotomicGenFun.ne_zero`,
  `Polynomial.IsCyclotomicGenFun.hasNonnegCoeffs`, `Polynomial.IsCyclotomicGenFun.mul`,
  `Polynomial.IsCyclotomicGenFun.pow`, `Polynomial.isCyclotomicGenFun_prod`,
  `Polynomial.isCyclotomicGenFun_one`, `Polynomial.isCyclotomicGenFun_C`,
  `Polynomial.isCyclotomicGenFun_X`, `Polynomial.isCyclotomicGenFun_X_pow`,
  `Polynomial.hasNonnegCoeffs_polyQInt`, `Polynomial.isCyclotomicGenFun_polyQInt`,
  `Polynomial.hasNonnegCoeffs_polyQBinom`, `Polynomial.isCyclotomicGenFun_polyQBinom`:
  definition, basic API, multiplicative closure, and positive polynomial witnesses.
* `Polynomial.isCyclotomicGenFun_tfae`: equivalence between being a cyclotomic generating function,
  a `q`-integer ratio representation, vanishing only at `0` and roots of unity over `ℂ`, and a
  cyclotomic factorization `C α * X ^ β * ∏ Φ_d(X)` in `ℤ[X]`.
* `Polynomial.prod_one_sub_X_pow_dvd_iff_multiset_divisors_le`,
  `Polynomial.prod_one_sub_X_pow_div_eq_prod_cyclotomic`: multiset divisor inclusion
  characterization and explicit cyclotomic quotient formula for products of `1 - X ^ c`.
* `Polynomial.stantonNumPoly`, `Polynomial.stantonDenPoly`,
  `Polynomial.StantonFakeGaussianConjecture`, `Polynomial.GatzweilerKrattenthalerRatioConjecture`,
  `Polynomial.gatzweilerKrattenthalerRatioConjecture_iff_ordered`,
  `Polynomial.StantonGatzweilerKrattenthalerConjecture`: canonical conjecture statements and
  ordered ratio equivalence.
* `Polynomial.isNonneg_stanton_zero`, `Polynomial.isNonneg_stanton_const_one`,
  `Polynomial.not_isCyclotomicGenFun_zero`, `Polynomial.not_isCyclotomicGenFun_C_neg_one`,
  `Polynomial.not_isCyclotomicGenFun_X_add_two`,
  `Polynomial.not_isCyclotomicGenFun_polyQInt_zero`,
  `Polynomial.not_isCyclotomicGenFun_polyQBinom_of_lt`,
  `Polynomial.not_hasNonnegCoeffs_cyclotomic_six`,
  `Polynomial.not_prod_one_sub_X_pow_dvd_two_three`: base-case positivity, joint satisfiability,
  and sharpness witnesses.
-/

public section

open scoped ArithmeticFunction.Moebius

namespace Polynomial

section DefinitionAndAPI

/-- A nonzero polynomial `f : ℤ[X]` with nonnegative coefficients is a **cyclotomic generating
function** if it can be written as `α * X ^ β * ∏ i, (1 - X ^ a i) / ∏ i, (1 - X ^ b i)` in
`ℚ(X)` for some `α > 0`, `β : ℕ`, `n : ℕ`, and positive-integer tuples `a b : Fin n → ℕ`,
expressed in cleared-denominator form over `ℤ[X]`. -/
def IsCyclotomicGenFun (f : ℤ[X]) : Prop :=
  f ≠ 0 ∧ f.HasNonnegCoeffs ∧
    ∃ (α β n : ℕ) (a b : Fin n → ℕ),
      0 < α ∧ (∀ i, 0 < a i ∧ 0 < b i) ∧
        f * ∏ i, (1 - X ^ b i) = C (α : ℤ) * X ^ β * ∏ i, (1 - X ^ a i)

/-- Unfolding characterization of `Polynomial.IsCyclotomicGenFun`. -/
@[simp, grind =]
theorem isCyclotomicGenFun_iff (f : ℤ[X]) :
    f.IsCyclotomicGenFun ↔
      f ≠ 0 ∧ f.HasNonnegCoeffs ∧
        ∃ (α β n : ℕ) (a b : Fin n → ℕ),
          0 < α ∧ (∀ i, 0 < a i ∧ 0 < b i) ∧
            f * ∏ i, (1 - X ^ b i) = C (α : ℤ) * X ^ β * ∏ i, (1 - X ^ a i) :=
  Iff.rfl

/-- Unapplied unfolding equation for `Polynomial.IsCyclotomicGenFun`. -/
theorem isCyclotomicGenFun_def :
    IsCyclotomicGenFun = fun f : ℤ[X] ↦
      f ≠ 0 ∧ f.HasNonnegCoeffs ∧
        ∃ (α β n : ℕ) (a b : Fin n → ℕ),
          0 < α ∧ (∀ i, 0 < a i ∧ 0 < b i) ∧
            f * ∏ i, (1 - X ^ b i) = C (α : ℤ) * X ^ β * ∏ i, (1 - X ^ a i) := by
  funext f
  exact propext (isCyclotomicGenFun_iff f)

/-- Every cyclotomic generating function is nonzero. -/
theorem IsCyclotomicGenFun.ne_zero {f : ℤ[X]} (hf : f.IsCyclotomicGenFun) : f ≠ 0 :=
  hf.1

/-- Every cyclotomic generating function has nonnegative coefficients. -/
theorem IsCyclotomicGenFun.hasNonnegCoeffs {f : ℤ[X]} (hf : f.IsCyclotomicGenFun) :
    f.HasNonnegCoeffs :=
  hf.2.1

/-- The product of two cyclotomic generating functions is a cyclotomic generating function. -/
theorem IsCyclotomicGenFun.mul {f g : ℤ[X]}
    (hf : f.IsCyclotomicGenFun) (hg : g.IsCyclotomicGenFun) :
    (f * g).IsCyclotomicGenFun := by
  rcases hf with ⟨hf0, hfnn, α₁, β₁, n₁, a₁, b₁, hα₁, hab₁, hfeq⟩
  rcases hg with ⟨hg0, hgnn, α₂, β₂, n₂, a₂, b₂, hα₂, hab₂, hgeq⟩
  refine ⟨mul_ne_zero hf0 hg0, hfnn.mul hgnn,
    α₁ * α₂, β₁ + β₂, n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂,
    Nat.mul_pos hα₁ hα₂, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left j => simpa using hab₁ j
    | right j => simpa using hab₂ j
  · have hprodB :
        ∏ i : Fin (n₁ + n₂), (1 - (X : ℤ[X]) ^ Fin.append b₁ b₂ i) =
          (∏ i : Fin n₁, (1 - (X : ℤ[X]) ^ b₁ i)) * ∏ j : Fin n₂, (1 - (X : ℤ[X]) ^ b₂ j) := by
      rw [Fin.prod_univ_add]
      congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by simp
    have hprodA :
        ∏ i : Fin (n₁ + n₂), (1 - (X : ℤ[X]) ^ Fin.append a₁ a₂ i) =
          (∏ i : Fin n₁, (1 - (X : ℤ[X]) ^ a₁ i)) * ∏ j : Fin n₂, (1 - (X : ℤ[X]) ^ a₂ j) := by
      rw [Fin.prod_univ_add]
      congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by simp
    calc
      (f * g) * ∏ i : Fin (n₁ + n₂), (1 - X ^ Fin.append b₁ b₂ i)
        = (f * ∏ i : Fin n₁, (1 - X ^ b₁ i)) * (g * ∏ j : Fin n₂, (1 - X ^ b₂ j)) := by
          rw [hprodB]
          ring
      _ = (C (α₁ : ℤ) * X ^ β₁ * ∏ i : Fin n₁, (1 - X ^ a₁ i)) *
            (C (α₂ : ℤ) * X ^ β₂ * ∏ j : Fin n₂, (1 - X ^ a₂ j)) := by
          rw [hfeq, hgeq]
      _ = C ((α₁ * α₂ : ℕ) : ℤ) * X ^ (β₁ + β₂) *
            ∏ i : Fin (n₁ + n₂), (1 - X ^ Fin.append a₁ a₂ i) := by
          rw [hprodA, Nat.cast_mul, map_mul, pow_add]
          ring

/-- The constant polynomial `1 : ℤ[X]` is a cyclotomic generating function. -/
theorem isCyclotomicGenFun_one : (1 : ℤ[X]).IsCyclotomicGenFun :=
  ⟨one_ne_zero, hasNonnegCoeffs_one, 1, 0, 0, Fin.elim0, Fin.elim0,
    Nat.one_pos, fun i ↦ i.elim0, by simp⟩

/-- Any natural-number power of a cyclotomic generating function is a cyclotomic generating
function. -/
theorem IsCyclotomicGenFun.pow {f : ℤ[X]} (hf : f.IsCyclotomicGenFun) (k : ℕ) :
    (f ^ k).IsCyclotomicGenFun := by
  induction k with
  | zero => simpa using isCyclotomicGenFun_one
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hf

/-- Any finite product of cyclotomic generating functions is a cyclotomic generating function. -/
theorem isCyclotomicGenFun_prod {ι : Type*} {s : Finset ι} {f : ι → ℤ[X]}
    (hf : ∀ i ∈ s, (f i).IsCyclotomicGenFun) :
    (∏ i ∈ s, f i).IsCyclotomicGenFun := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isCyclotomicGenFun_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any positive integer constant polynomial `C (α : ℤ)` is a cyclotomic generating function. -/
theorem isCyclotomicGenFun_C {α : ℕ} (hα : 0 < α) :
    (C (α : ℤ)).IsCyclotomicGenFun :=
  ⟨C_ne_zero.mpr (Int.natCast_ne_zero.mpr hα.ne'),
    hasNonnegCoeffs_C (Int.natCast_nonneg α),
    α, 0, 0, Fin.elim0, Fin.elim0, hα, fun i ↦ i.elim0, by simp⟩

/-- Every monomial `X ^ k : ℤ[X]` is a cyclotomic generating function. -/
theorem isCyclotomicGenFun_X_pow (k : ℕ) :
    ((X : ℤ[X]) ^ k).IsCyclotomicGenFun :=
  ⟨pow_ne_zero k X_ne_zero, hasNonnegCoeffs_X_pow k,
    1, k, 0, Fin.elim0, Fin.elim0, Nat.one_pos, fun i ↦ i.elim0, by simp⟩

/-- The indeterminate `X : ℤ[X]` is a cyclotomic generating function. -/
theorem isCyclotomicGenFun_X : (X : ℤ[X]).IsCyclotomicGenFun := by
  simpa using isCyclotomicGenFun_X_pow 1

/-- Every polynomial `q`-integer `QAnalogue.polyQInt ℤ m` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_polyQInt (m : ℕ) :
    (QAnalogue.polyQInt ℤ m).HasNonnegCoeffs := by
  rw [QAnalogue.polyQInt_def, QAnalogue.qInt_def]
  exact HasNonnegCoeffs.sum (Finset.range m) fun i _ ↦ hasNonnegCoeffs_X_pow i

/-- For every `m > 0`, the polynomial `q`-integer `QAnalogue.polyQInt ℤ m` is a cyclotomic
generating function. -/
theorem isCyclotomicGenFun_polyQInt {m : ℕ} (hm : 0 < m) :
    (QAnalogue.polyQInt ℤ m).IsCyclotomicGenFun := by
  refine ⟨(QAnalogue.monic_polyQInt ℤ hm).ne_zero, hasNonnegCoeffs_polyQInt m,
    1, 0, 1, fun _ ↦ m, fun _ ↦ 1, Nat.one_pos, fun _ ↦ ⟨hm, Nat.one_pos⟩, ?_⟩
  have hmul : (1 - (X : ℤ[X])) * QAnalogue.polyQInt ℤ m = 1 - X ^ m := by
    rw [QAnalogue.polyQInt_def]
    exact QAnalogue.one_sub_mul_qInt X m
  simpa [mul_comm] using hmul

/-- Every Gaussian `q`-binomial polynomial `QAnalogue.polyQBinom ℤ n k` has nonnegative
coefficients. -/
theorem hasNonnegCoeffs_polyQBinom (n k : ℕ) :
    (QAnalogue.polyQBinom ℤ n k).HasNonnegCoeffs := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [QAnalogue.polyQBinom_zero_right]
      exact hasNonnegCoeffs_one
    | succ k =>
      rw [QAnalogue.polyQBinom_zero_left_succ]
      exact hasNonnegCoeffs_zero
  | succ n ih =>
    cases k with
    | zero =>
      rw [QAnalogue.polyQBinom_zero_right]
      exact hasNonnegCoeffs_one
    | succ k =>
      rw [QAnalogue.polyQBinom_succ_succ]
      exact ((hasNonnegCoeffs_X_pow (k + 1)).mul (ih (k + 1))).add (ih k)

private lemma polyQPochhammer_eq_prod_univ (d : ℕ) :
    QAnalogue.polyQPochhammer ℤ d = ∏ i : Fin d, (1 - (X : ℤ[X]) ^ (i.1 + 1)) := by
  rw [QAnalogue.polyQPochhammer_def, QAnalogue.qPochhammer_self_eq_prod_range,
    Fin.prod_univ_eq_prod_range (fun i ↦ 1 - (X : ℤ[X]) ^ (i + 1)) d]

private lemma polyQPochhammer_eq_prod_Icc (d : ℕ) :
    QAnalogue.polyQPochhammer ℤ d = ∏ i ∈ Finset.Icc 1 d, (1 - (X : ℤ[X]) ^ i) := by
  rw [QAnalogue.polyQPochhammer_def, QAnalogue.qPochhammer_self_eq_prod_Icc]

private lemma polyQBinom_mul_polyQPochhammer {n k : ℕ} (hk : k ≤ n) :
    QAnalogue.polyQBinom ℤ n k *
        (QAnalogue.polyQPochhammer ℤ k * QAnalogue.polyQPochhammer ℤ (n - k)) =
      QAnalogue.polyQPochhammer ℤ n := by
  have hfac :
      QAnalogue.polyQBinom ℤ n k *
          (QAnalogue.polyQFactorial ℤ k * QAnalogue.polyQFactorial ℤ (n - k)) =
        QAnalogue.polyQFactorial ℤ n := by
    simpa [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def] using
      QAnalogue.qBinom_mul_qFactorial (X : ℤ[X]) hk
  have hpow : (1 - (X : ℤ[X])) ^ k * (1 - X) ^ (n - k) = (1 - X) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  calc
    QAnalogue.polyQBinom ℤ n k *
        (QAnalogue.polyQPochhammer ℤ k * QAnalogue.polyQPochhammer ℤ (n - k))
      = QAnalogue.polyQBinom ℤ n k *
          (((1 - (X : ℤ[X])) ^ k * QAnalogue.polyQFactorial ℤ k) *
            ((1 - X) ^ (n - k) * QAnalogue.polyQFactorial ℤ (n - k))) := by
        simp only [QAnalogue.polyQPochhammer_def,
          QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial, QAnalogue.polyQFactorial_def]
    _ = ((1 - X) ^ k * (1 - X) ^ (n - k)) *
          (QAnalogue.polyQBinom ℤ n k *
            (QAnalogue.polyQFactorial ℤ k * QAnalogue.polyQFactorial ℤ (n - k))) := by
        ring
    _ = (1 - X) ^ n * QAnalogue.polyQFactorial ℤ n := by rw [hpow, hfac]
    _ = QAnalogue.polyQPochhammer ℤ n := by
        simp only [QAnalogue.polyQPochhammer_def,
          QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial, QAnalogue.polyQFactorial_def]

private lemma polyQBinom_ne_zero {n k : ℕ} (hk : k ≤ n) :
    QAnalogue.polyQBinom ℤ n k ≠ 0 := by
  intro h0
  have hev : (QAnalogue.polyQBinom ℤ n k).eval 1 = 0 := by simp [h0]
  rw [QAnalogue.polyQBinom_eval_one] at hev
  have hpos : 0 < Nat.choose n k := Nat.choose_pos hk
  omega

/-- For `k ≤ n`, the Gaussian `q`-binomial polynomial `QAnalogue.polyQBinom ℤ n k` is a
cyclotomic generating function. -/
theorem isCyclotomicGenFun_polyQBinom {n k : ℕ} (hk : k ≤ n) :
    (QAnalogue.polyQBinom ℤ n k).IsCyclotomicGenFun := by
  let a : Fin (k + (n - k)) → ℕ := fun i ↦ i.1 + 1
  let b : Fin (k + (n - k)) → ℕ :=
    Fin.append (fun i : Fin k ↦ i.1 + 1) (fun j : Fin (n - k) ↦ j.1 + 1)
  refine ⟨polyQBinom_ne_zero hk, hasNonnegCoeffs_polyQBinom n k,
    1, 0, k + (n - k), a, b, Nat.one_pos, ?_, ?_⟩
  · intro i
    refine ⟨Nat.succ_pos _, ?_⟩
    induction i using Fin.addCases with
    | left j => simp [b]
    | right j => simp [b]
  · have hprodB :
        ∏ i : Fin (k + (n - k)), (1 - (X : ℤ[X]) ^ b i) =
          QAnalogue.polyQPochhammer ℤ k * QAnalogue.polyQPochhammer ℤ (n - k) := by
      rw [Fin.prod_univ_add, polyQPochhammer_eq_prod_univ, polyQPochhammer_eq_prod_univ]
      congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by simp [b]
    have hprodA :
        ∏ i : Fin (k + (n - k)), (1 - (X : ℤ[X]) ^ a i) =
          QAnalogue.polyQPochhammer ℤ n := by
      rw [polyQPochhammer_eq_prod_univ,
        Fin.prod_univ_eq_prod_range (fun i ↦ 1 - (X : ℤ[X]) ^ (i + 1)) (k + (n - k)),
        Fin.prod_univ_eq_prod_range (fun i ↦ 1 - (X : ℤ[X]) ^ (i + 1)) n,
        Nat.add_sub_of_le hk]
    simpa [hprodB, hprodA] using polyQBinom_mul_polyQPochhammer hk

end DefinitionAndAPI

section TFAECharacterization

private lemma one_sub_X_ne_zero : (1 - (X : ℤ[X])) ≠ 0 := by
  intro h0
  have h1 := congrArg (eval 0) h0
  simp at h1

private lemma one_sub_X_pow_ne_zero (c : ℕ) (hc : 0 < c) : (1 - (X : ℤ[X]) ^ c) ≠ 0 := by
  intro h0
  have h1 := congrArg (eval 0) h0
  simp [hc.ne'] at h1

private lemma prod_one_sub_X_pow_eq {n : ℕ} (c : Fin n → ℕ) :
    ∏ i : Fin n, (1 - (X : ℤ[X]) ^ c i) =
      (1 - X) ^ n * ∏ i : Fin n, QAnalogue.polyQInt ℤ (c i) := by
  have hmul : ∀ i : Fin n, 1 - (X : ℤ[X]) ^ c i = (1 - X) * QAnalogue.polyQInt ℤ (c i) := by
    intro i
    rw [QAnalogue.polyQInt_def, QAnalogue.one_sub_mul_qInt]
  calc
    ∏ i : Fin n, (1 - (X : ℤ[X]) ^ c i)
      = ∏ i : Fin n, ((1 - X) * QAnalogue.polyQInt ℤ (c i)) := by
        refine Finset.prod_congr rfl fun i _ ↦ hmul i
    _ = (∏ _i : Fin n, (1 - X)) * ∏ i : Fin n, QAnalogue.polyQInt ℤ (c i) :=
        Finset.prod_mul_distrib
    _ = (1 - X) ^ n * ∏ i : Fin n, QAnalogue.polyQInt ℤ (c i) := by
        simp

private lemma leadingCoeff_pos_of_hasNonnegCoeffs {f : ℤ[X]}
    (hf0 : f ≠ 0) (hf_nonneg : f.HasNonnegCoeffs) :
    0 < f.leadingCoeff := by
  have hle : 0 ≤ f.leadingCoeff := hf_nonneg f.natDegree
  exact lt_of_le_of_ne hle (leadingCoeff_ne_zero.mpr hf0).symm

private lemma exists_X_pow_mul_coeff_zero_ne_zero (f : ℤ[X]) (hf0 : f ≠ 0) :
    ∃ (β : ℕ) (h : ℤ[X]),
      h ≠ 0 ∧ h.coeff 0 ≠ 0 ∧ h.leadingCoeff = f.leadingCoeff ∧ f = X ^ β * h := by
  induction hdeg : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hc0 : f.coeff 0 = 0
    · obtain ⟨f₁, rfl⟩ := X_dvd_iff.mpr hc0
      have hf₁0 : f₁ ≠ 0 := right_ne_zero_of_mul hf0
      have hf₁_deg : f₁.natDegree < n := by
        rw [← hdeg, natDegree_mul X_ne_zero hf₁0, natDegree_X]
        omega
      obtain ⟨β, h, hh0, hhc0, hhlead, hf₁eq⟩ := ih f₁.natDegree hf₁_deg f₁ hf₁0 rfl
      refine ⟨β + 1, h, hh0, hhc0, ?_, ?_⟩
      · rw [hhlead, leadingCoeff_mul, leadingCoeff_X, one_mul]
      · rw [hf₁eq, pow_succ']
        ring
    · exact ⟨0, f, hf0, hc0, rfl, by simp⟩

private lemma exists_eq_C_mul_prod_cyclotomic_of_roots
    (h : ℤ[X]) (hh0 : h ≠ 0) (hhc0 : h.coeff 0 ≠ 0) (hhlead : 0 < h.leadingCoeff)
    (hroots : ∀ z : ℂ, h.aeval z = 0 → ∃ d : ℕ, 0 < d ∧ z ^ d = 1) :
    ∃ (α : ℕ) (ds : Multiset ℕ),
      0 < α ∧ (∀ d ∈ ds, 0 < d) ∧
        h = C (α : ℤ) * (ds.map fun d ↦ cyclotomic d ℤ).prod := by
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · have hC : h = C h.leadingCoeff := by
        rw [leadingCoeff, hn]
        exact eq_C_of_natDegree_eq_zero hn
      refine ⟨h.leadingCoeff.toNat, 0, by omega, by simp, ?_⟩
      rw [Multiset.map_zero, Multiset.prod_zero, mul_one, Int.toNat_of_nonneg hhlead.le]
      exact hC
    · have hdegC : 0 < (h.map (Int.castRingHom ℂ)).degree := by
        rw [degree_map_eq_of_injective Int.cast_injective, degree_eq_natDegree hh0, hn]
        exact_mod_cast hnpos
      obtain ⟨z, hz_root⟩ := Complex.exists_root hdegC
      have hz_aeval : h.aeval z = 0 := by
        simpa [IsRoot.def, aeval_def, eval₂_eq_eval_map] using hz_root
      obtain ⟨d₀, hd₀pos, hzd₀⟩ := hroots z hz_aeval
      obtain ⟨d, hdpos, hprim⟩ := IsPrimitiveRoot.exists_pos hzd₀ hd₀pos.ne'
      have hmin : cyclotomic d ℚ = minpoly ℚ z := cyclotomic_eq_minpoly_rat hprim hdpos
      have hzq : (h.map (algebraMap ℤ ℚ)).aeval z = 0 := by
        rw [aeval_map_algebraMap, hz_aeval]
      have hdvd_rat : (cyclotomic d ℤ).map (algebraMap ℤ ℚ) ∣ h.map (algebraMap ℤ ℚ) := by
        rw [show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl, map_cyclotomic_int, hmin]
        exact minpoly.dvd ℚ z hzq
      have hdvd_int : cyclotomic d ℤ ∣ h :=
        (cyclotomic.isPrimitive d ℤ).dvd_of_fraction_map_dvd_fraction_map hdvd_rat
      obtain ⟨Q, hQeq⟩ := hdvd_int
      have hQ0 : Q ≠ 0 := by
        intro h0
        apply hh0
        rw [hQeq, h0, mul_zero]
      have hQc0 : Q.coeff 0 ≠ 0 := by
        intro h0
        apply hhc0
        rw [hQeq, mul_coeff_zero, h0, mul_zero]
      have hQlead : 0 < Q.leadingCoeff := by
        have hlead : h.leadingCoeff = (cyclotomic d ℤ).leadingCoeff * Q.leadingCoeff := by
          rw [hQeq, leadingCoeff_mul]
        rw [(cyclotomic.monic d ℤ).leadingCoeff, one_mul] at hlead
        exact hlead ▸ hhlead
      have hQroots : ∀ w : ℂ, Q.aeval w = 0 → ∃ d' : ℕ, 0 < d' ∧ w ^ d' = 1 := by
        intro w hw
        apply hroots w
        rw [hQeq, map_mul, hw, mul_zero]
      have hcyc_deg : 0 < (cyclotomic d ℤ).natDegree := by
        rw [natDegree_cyclotomic]
        exact Nat.totient_pos.mpr hdpos
      have hQdeg : Q.natDegree < n := by
        rw [← hn, hQeq, natDegree_mul (cyclotomic_ne_zero d ℤ) hQ0]
        omega
      obtain ⟨α, ds, hα, hds, hQprod⟩ := ih Q.natDegree hQdeg Q hQ0 hQc0 hQlead hQroots rfl
      refine ⟨α, d ::ₘ ds, hα, ?_, ?_⟩
      · intro e he
        rcases Multiset.mem_cons.mp he with rfl | he_ds
        · exact hdpos
        · exact hds e he_ds
      · rw [hQeq, hQprod, Multiset.map_cons, Multiset.prod_cons]
        ring

private lemma eval_one_pos_of_hasNonnegCoeffs {f : ℤ[X]}
    (hf0 : f ≠ 0) (hf_nonneg : f.HasNonnegCoeffs) :
    0 < f.eval 1 := by
  rw [eval_eq_sum_range]
  have hterm : 0 < f.coeff f.natDegree * (1 : ℤ) ^ f.natDegree := by
    rw [one_pow, mul_one]
    exact leadingCoeff_pos_of_hasNonnegCoeffs hf0 hf_nonneg
  have hle : f.coeff f.natDegree * (1 : ℤ) ^ f.natDegree ≤
      ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * (1 : ℤ) ^ i := by
    refine Finset.single_le_sum (f := fun i ↦ f.coeff i * (1 : ℤ) ^ i)
      (fun i _ ↦ ?_) (Finset.mem_range.mpr (Nat.lt_add_one f.natDegree))
    rw [one_pow, mul_one]
    exact hf_nonneg i
  linarith

private lemma sum_moebius_divisors_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    ∑ e ∈ d.divisors, μ e = 0 := by
  have hd1 : d ≠ 1 := by omega
  have hmul := congrArg (fun φ : ArithmeticFunction ℤ ↦ φ d) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hd1] at hmul
  exact hmul

private lemma cyclotomic_mul_prod_one_sub_eq {d : ℕ} (hd : 2 ≤ d) :
    ∃ (n : ℕ) (a b : Fin n → ℕ),
      (∀ i, 0 < a i ∧ 0 < b i) ∧
        cyclotomic d ℤ * ∏ i, (1 - (X : ℤ[X]) ^ b i) = ∏ i, (1 - (X : ℤ[X]) ^ a i) := by
  classical
  have hd_pos : 0 < d := by omega
  let P : Finset ℕ := d.divisors.filter (fun e ↦ μ e = 1)
  let N : Finset ℕ := d.divisors.filter (fun e ↦ μ e = -1)
  have hsum_split : (P.card : ℤ) - (N.card : ℤ) = ∑ e ∈ d.divisors, μ e := by
    have h1 : (P.card : ℤ) = ∑ e ∈ d.divisors, if μ e = 1 then μ e else 0 := by
      rw [← Finset.sum_filter (p := fun e ↦ μ e = 1), Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.mem_filter] at he
      simp [he.2]
    have h2 : (N.card : ℤ) = ∑ e ∈ d.divisors, if μ e = -1 then -μ e else 0 := by
      rw [← Finset.sum_filter (p := fun e ↦ μ e = -1), Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.mem_filter] at he
      simp [he.2]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases ArithmeticFunction.moebius_eq_or e with h0 | hp | hn
    · simp [h0]
    · simp [hp]
    · simp [hn]
  have hcard : P.card = N.card := by
    have h0 := sum_moebius_divisors_eq_zero hd
    omega
  let k : ℕ := P.card
  let eP : {e : ℕ // e ∈ P} ≃ Fin k := P.equivFinOfCardEq rfl
  let eN : {e : ℕ // e ∈ N} ≃ Fin k := N.equivFinOfCardEq hcard.symm
  let g : ℕ → RatFunc ℤ := fun e ↦ algebraMap ℤ[X] (RatFunc ℤ) (X ^ (d / e) - 1)
  have hg_ne : ∀ e ∈ d.divisors, g e ≠ 0 := by
    intro e he
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    have he_dvd : e ∣ d := Nat.dvd_of_mem_divisors he
    have he_le : e ≤ d := Nat.le_of_dvd hd_pos he_dvd
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have hde_pos : 0 < d / e := Nat.div_pos he_le he_pos
    exact (monic_X_pow_sub_C (1 : ℤ) hde_pos.ne').ne_zero
  have hcyc_rf :
      algebraMap ℤ[X] (RatFunc ℤ) (cyclotomic d ℤ) =
        ∏ e ∈ d.divisors, g e ^ μ e := by
    rw [cyclotomic_eq_prod_X_pow_sub_one_pow_moebius,
      Nat.prod_divisorsAntidiagonal fun x y ↦ algebraMap ℤ[X] (RatFunc ℤ) (X ^ y - 1) ^ μ x]
  have hprod_split :
      (∏ e ∈ d.divisors, g e ^ μ e) * (∏ e ∈ N, g e) = ∏ e ∈ P, g e := by
    have hsplit :
        ∏ e ∈ d.divisors, g e ^ μ e = (∏ e ∈ P, g e) * (∏ e ∈ N, g e)⁻¹ := by
      have hdisj : Disjoint P N := by
        rw [Finset.disjoint_left]
        intro e heP heN
        rw [Finset.mem_filter] at heP heN
        omega
      have hsub : P ∪ N ⊆ d.divisors :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.prod_sdiff hsub, Finset.prod_union hdisj]
      have hrem : ∏ e ∈ d.divisors \ (P ∪ N), g e ^ μ e = 1 := by
        refine Finset.prod_eq_one fun e he ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at he
        rcases ArithmeticFunction.moebius_eq_or e with h0 | hp | hn
        · simp [h0]
        · exact absurd ⟨he.1, hp⟩ (fun h ↦ he.2 (Or.inl h))
        · exact absurd ⟨he.1, hn⟩ (fun h ↦ he.2 (Or.inr h))
      have hP : ∏ e ∈ P, g e ^ μ e = ∏ e ∈ P, g e := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        rw [Finset.mem_filter] at he
        simp [he.2]
      have hN : ∏ e ∈ N, g e ^ μ e = (∏ e ∈ N, g e)⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun e he ↦ ?_
        rw [Finset.mem_filter] at he
        simp [he.2]
      rw [hrem, one_mul, hP, hN]
    have hN_ne : (∏ e ∈ N, g e) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun e he ↦ hg_ne e (Finset.filter_subset _ _ he)
    rw [hsplit, mul_assoc, inv_mul_cancel₀ hN_ne, mul_one]
  have hpoly_rf :
      algebraMap ℤ[X] (RatFunc ℤ) (cyclotomic d ℤ * ∏ e ∈ N, (X ^ (d / e) - 1)) =
        algebraMap ℤ[X] (RatFunc ℤ) (∏ e ∈ P, (X ^ (d / e) - 1)) := by
    simpa [g, map_mul, map_prod] using
      congrArg (· * ∏ e ∈ N, g e) hcyc_rf |>.trans hprod_split
  have hpoly :
      cyclotomic d ℤ * ∏ e ∈ N, (X ^ (d / e) - 1) = ∏ e ∈ P, (X ^ (d / e) - 1) :=
    IsFractionRing.injective ℤ[X] (RatFunc ℤ) hpoly_rf
  have hflipN :
      ∏ e ∈ N, ((X : ℤ[X]) ^ (d / e) - 1) =
        (-1 : ℤ[X]) ^ k * ∏ e ∈ N, (1 - X ^ (d / e)) := by
    calc
      ∏ e ∈ N, ((X : ℤ[X]) ^ (d / e) - 1)
        = ∏ e ∈ N, ((-1 : ℤ[X]) * (1 - X ^ (d / e))) := by
          refine Finset.prod_congr rfl fun e _ ↦ by ring
      _ = (-1 : ℤ[X]) ^ N.card * ∏ e ∈ N, (1 - X ^ (d / e)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = (-1 : ℤ[X]) ^ k * ∏ e ∈ N, (1 - X ^ (d / e)) := by rw [← hcard]
  have hflipP :
      ∏ e ∈ P, ((X : ℤ[X]) ^ (d / e) - 1) =
        (-1 : ℤ[X]) ^ k * ∏ e ∈ P, (1 - X ^ (d / e)) := by
    calc
      ∏ e ∈ P, ((X : ℤ[X]) ^ (d / e) - 1)
        = ∏ e ∈ P, ((-1 : ℤ[X]) * (1 - X ^ (d / e))) := by
          refine Finset.prod_congr rfl fun e _ ↦ by ring
      _ = (-1 : ℤ[X]) ^ P.card * ∏ e ∈ P, (1 - X ^ (d / e)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [hflipN, hflipP] at hpoly
  have hsign_ne : (-1 : ℤ[X]) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)
  have hfinset :
      cyclotomic d ℤ * ∏ e ∈ N, (1 - (X : ℤ[X]) ^ (d / e)) =
        ∏ e ∈ P, (1 - (X : ℤ[X]) ^ (d / e)) := by
    apply mul_left_cancel₀ hsign_ne
    calc
      (-1 : ℤ[X]) ^ k * (cyclotomic d ℤ * ∏ e ∈ N, (1 - X ^ (d / e)))
        = cyclotomic d ℤ * ((-1 : ℤ[X]) ^ k * ∏ e ∈ N, (1 - X ^ (d / e))) := by ring
      _ = (-1 : ℤ[X]) ^ k * ∏ e ∈ P, (1 - X ^ (d / e)) := hpoly
  let a : Fin k → ℕ := fun i ↦ d / (eP.symm i).1
  let b : Fin k → ℕ := fun i ↦ d / (eN.symm i).1
  refine ⟨k, a, b, ?_, ?_⟩
  · intro i
    have ha_mem : (eP.symm i).1 ∈ d.divisors := Finset.filter_subset _ _ (eP.symm i).2
    have hb_mem : (eN.symm i).1 ∈ d.divisors := Finset.filter_subset _ _ (eN.symm i).2
    exact ⟨Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_divisors ha_mem))
        (Nat.pos_of_mem_divisors ha_mem),
      Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_divisors hb_mem))
        (Nat.pos_of_mem_divisors hb_mem)⟩
  · have hPeq : ∏ i : Fin k, (1 - (X : ℤ[X]) ^ a i) = ∏ e ∈ P, (1 - X ^ (d / e)) := by
      rw [← P.prod_coe_sort (fun e ↦ (1 - (X : ℤ[X]) ^ (d / e)))]
      exact Fintype.prod_equiv eP.symm (fun i ↦ 1 - (X : ℤ[X]) ^ a i)
        (fun e ↦ 1 - (X : ℤ[X]) ^ (d / e.1)) fun _ ↦ rfl
    have hNeq : ∏ i : Fin k, (1 - (X : ℤ[X]) ^ b i) = ∏ e ∈ N, (1 - X ^ (d / e)) := by
      rw [← N.prod_coe_sort (fun e ↦ (1 - (X : ℤ[X]) ^ (d / e)))]
      exact Fintype.prod_equiv eN.symm (fun i ↦ 1 - (X : ℤ[X]) ^ b i)
        (fun e ↦ 1 - (X : ℤ[X]) ^ (d / e.1)) fun _ ↦ rfl
    rw [hPeq, hNeq]
    exact hfinset

private lemma prod_cyclotomic_mul_prod_one_sub_eq (ds : Multiset ℕ)
    (hds : ∀ d ∈ ds, 2 ≤ d) :
    ∃ (n : ℕ) (a b : Fin n → ℕ),
      (∀ i, 0 < a i ∧ 0 < b i) ∧
        (ds.map fun d ↦ cyclotomic d ℤ).prod * ∏ i, (1 - (X : ℤ[X]) ^ b i) =
          ∏ i, (1 - (X : ℤ[X]) ^ a i) := by
  induction ds using Multiset.induction_on with
  | empty =>
    exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | cons d ds ih =>
    have hd : 2 ≤ d := hds d (Multiset.mem_cons_self d ds)
    have hds' : ∀ e ∈ ds, 2 ≤ e := fun e he ↦ hds e (Multiset.mem_cons_of_mem he)
    obtain ⟨n₁, a₁, b₁, hab₁, h1⟩ := cyclotomic_mul_prod_one_sub_eq hd
    obtain ⟨n₂, a₂, b₂, hab₂, h2⟩ := ih hds'
    refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_, ?_⟩
    · intro i
      induction i using Fin.addCases with
      | left j => simpa using hab₁ j
      | right j => simpa using hab₂ j
    · have hprodB :
          ∏ i : Fin (n₁ + n₂), (1 - (X : ℤ[X]) ^ Fin.append b₁ b₂ i) =
            (∏ i : Fin n₁, (1 - X ^ b₁ i)) * ∏ j : Fin n₂, (1 - X ^ b₂ j) := by
        rw [Fin.prod_univ_add]
        congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by simp
      have hprodA :
          ∏ i : Fin (n₁ + n₂), (1 - (X : ℤ[X]) ^ Fin.append a₁ a₂ i) =
            (∏ i : Fin n₁, (1 - X ^ a₁ i)) * ∏ j : Fin n₂, (1 - X ^ a₂ j) := by
        rw [Fin.prod_univ_add]
        congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ by simp
      rw [Multiset.map_cons, Multiset.prod_cons, hprodB, hprodA]
      calc
        cyclotomic d ℤ * (ds.map fun d ↦ cyclotomic d ℤ).prod *
            ((∏ i : Fin n₁, (1 - X ^ b₁ i)) * ∏ j : Fin n₂, (1 - X ^ b₂ j))
          = (cyclotomic d ℤ * ∏ i : Fin n₁, (1 - X ^ b₁ i)) *
              ((ds.map fun d ↦ cyclotomic d ℤ).prod * ∏ j : Fin n₂, (1 - X ^ b₂ j)) := by ring
        _ = (∏ i : Fin n₁, (1 - X ^ a₁ i)) * ∏ j : Fin n₂, (1 - X ^ a₂ j) := by rw [h1, h2]

/-- **Billey–Swanson characterization of cyclotomic generating functions**: for a nonzero
polynomial `f : ℤ[X]` with nonnegative coefficients, the following are equivalent:
1. `f` is a cyclotomic generating function;
2. `f` admits a ratio representation in polynomial `q`-integers `QAnalogue.polyQInt ℤ`;
3. every complex root of `f` is either `0` or a root of unity;
4. `f = C (α : ℤ) * X ^ β * ∏ d ∈ ds, cyclotomic d ℤ` for some `α > 0`, `β : ℕ`, and finite
   multiset `ds` of positive integers. -/
theorem isCyclotomicGenFun_tfae {f : ℤ[X]} (hf0 : f ≠ 0) (hf_nonneg : f.HasNonnegCoeffs) :
    List.TFAE
      [ f.IsCyclotomicGenFun,
        ∃ (α β n : ℕ) (a b : Fin n → ℕ),
          0 < α ∧ (∀ i, 0 < a i ∧ 0 < b i) ∧
          f * ∏ i, QAnalogue.polyQInt ℤ (b i) =
            C (α : ℤ) * X ^ β * ∏ i, QAnalogue.polyQInt ℤ (a i),
        ∀ z : ℂ, f.aeval z = 0 → z = 0 ∨ ∃ d : ℕ, 0 < d ∧ z ^ d = 1,
        ∃ (α β : ℕ) (ds : Multiset ℕ),
          0 < α ∧ (∀ d ∈ ds, 0 < d) ∧
          f = C (α : ℤ) * X ^ β * (ds.map fun d ↦ cyclotomic d ℤ).prod ] := by
  have h12 :
      f.IsCyclotomicGenFun →
        ∃ (α β n : ℕ) (a b : Fin n → ℕ),
          0 < α ∧ (∀ i, 0 < a i ∧ 0 < b i) ∧
            f * ∏ i, QAnalogue.polyQInt ℤ (b i) =
              C (α : ℤ) * X ^ β * ∏ i, QAnalogue.polyQInt ℤ (a i) := by
    rintro ⟨-, -, α, β, n, a, b, hα, hab, heq⟩
    refine ⟨α, β, n, a, b, hα, hab, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero n one_sub_X_ne_zero)
    calc
      (1 - (X : ℤ[X])) ^ n * (f * ∏ i, QAnalogue.polyQInt ℤ (b i))
        = f * ((1 - X) ^ n * ∏ i, QAnalogue.polyQInt ℤ (b i)) := by ring
      _ = f * ∏ i, (1 - X ^ b i) := by rw [prod_one_sub_X_pow_eq]
      _ = C (α : ℤ) * X ^ β * ∏ i, (1 - X ^ a i) := heq
      _ = (1 - X) ^ n * (C (α : ℤ) * X ^ β * ∏ i, QAnalogue.polyQInt ℤ (a i)) := by
          rw [prod_one_sub_X_pow_eq]; ring
  have h21 :
      (∃ (α β n : ℕ) (a b : Fin n → ℕ),
          0 < α ∧ (∀ i, 0 < a i ∧ 0 < b i) ∧
            f * ∏ i, QAnalogue.polyQInt ℤ (b i) =
              C (α : ℤ) * X ^ β * ∏ i, QAnalogue.polyQInt ℤ (a i)) →
        f.IsCyclotomicGenFun := by
    rintro ⟨α, β, n, a, b, hα, hab, heq⟩
    refine ⟨hf0, hf_nonneg, α, β, n, a, b, hα, hab, ?_⟩
    rw [prod_one_sub_X_pow_eq, prod_one_sub_X_pow_eq]
    calc
      f * ((1 - X) ^ n * ∏ i, QAnalogue.polyQInt ℤ (b i))
        = (1 - X) ^ n * (f * ∏ i, QAnalogue.polyQInt ℤ (b i)) := by ring
      _ = (1 - X) ^ n * (C (α : ℤ) * X ^ β * ∏ i, QAnalogue.polyQInt ℤ (a i)) := by rw [heq]
      _ = C (α : ℤ) * X ^ β * ((1 - X) ^ n * ∏ i, QAnalogue.polyQInt ℤ (a i)) := by ring
  have h13 :
      f.IsCyclotomicGenFun →
        ∀ z : ℂ, f.aeval z = 0 → z = 0 ∨ ∃ d : ℕ, 0 < d ∧ z ^ d = 1 := by
    rintro ⟨-, -, α, β, n, a, b, hα, hab, heq⟩ z hz
    have hev := congrArg (aeval z) heq
    simp only [map_mul, hz, map_prod, aeval_sub, map_one, map_pow, aeval_X, zero_mul,
      map_natCast, zero_eq_mul, mul_eq_zero, Nat.cast_eq_zero, pow_eq_zero_iff', ne_eq] at hev
    rcases hev with (hα0 | ⟨rfl, -⟩) | hprod
    · exact absurd hα0 hα.ne'
    · exact Or.inl rfl
    · rw [Finset.prod_eq_zero_iff] at hprod
      rcases hprod with ⟨i, -, hi⟩
      exact Or.inr ⟨a i, (hab i).1, (sub_eq_zero.mp hi).symm⟩
  have h34 :
      (∀ z : ℂ, f.aeval z = 0 → z = 0 ∨ ∃ d : ℕ, 0 < d ∧ z ^ d = 1) →
        ∃ (α β : ℕ) (ds : Multiset ℕ),
          0 < α ∧ (∀ d ∈ ds, 0 < d) ∧
            f = C (α : ℤ) * X ^ β * (ds.map fun d ↦ cyclotomic d ℤ).prod := by
    intro hroots
    obtain ⟨β, h, hh0, hhc0, hhlead, hfeq⟩ := exists_X_pow_mul_coeff_zero_ne_zero f hf0
    have hlead_pos : 0 < h.leadingCoeff := by
      rw [hhlead]
      exact leadingCoeff_pos_of_hasNonnegCoeffs hf0 hf_nonneg
    have hhroots : ∀ z : ℂ, h.aeval z = 0 → ∃ d : ℕ, 0 < d ∧ z ^ d = 1 := by
      intro z hz
      have hfz : f.aeval z = 0 := by
        rw [hfeq, map_mul, hz, mul_zero]
      rcases hroots z hfz with rfl | ⟨d, hdpos, hzd⟩
      · exfalso
        have hc0 : (h.coeff 0 : ℂ) = 0 := by simpa [aeval_def, eval₂_at_zero] using hz
        exact hhc0 (Int.cast_eq_zero.mp hc0)
      · exact ⟨d, hdpos, hzd⟩
    obtain ⟨α, ds, hα, hds, hheq⟩ :=
      exists_eq_C_mul_prod_cyclotomic_of_roots h hh0 hhc0 hlead_pos hhroots
    refine ⟨α, β, ds, hα, hds, ?_⟩
    rw [hfeq, hheq]
    ring
  have h41 :
      (∃ (α β : ℕ) (ds : Multiset ℕ),
          0 < α ∧ (∀ d ∈ ds, 0 < d) ∧
            f = C (α : ℤ) * X ^ β * (ds.map fun d ↦ cyclotomic d ℤ).prod) →
        f.IsCyclotomicGenFun := by
    rintro ⟨α, β, ds, hα, hds, hfeq⟩
    have h1_not_mem : 1 ∉ ds := by
      intro h1
      have hdvd : X - 1 ∣ f := by
        rw [hfeq, ← cyclotomic_one ℤ]
        exact dvd_mul_of_dvd_right (Multiset.dvd_prod (Multiset.mem_map.mpr ⟨1, h1, rfl⟩)) _
      have hev : f.eval 1 = 0 := by
        obtain ⟨Q, hQ⟩ := hdvd
        simp [hQ]
      have hpos := eval_one_pos_of_hasNonnegCoeffs hf0 hf_nonneg
      omega
    have hds2 : ∀ d ∈ ds, 2 ≤ d := by
      intro d hd
      have hdpos := hds d hd
      have hdne1 : d ≠ 1 := fun h1 ↦ h1_not_mem (h1 ▸ hd)
      omega
    obtain ⟨n, a, b, hab, hprod⟩ := prod_cyclotomic_mul_prod_one_sub_eq ds hds2
    refine ⟨hf0, hf_nonneg, α, β, n, a, b, hα, hab, ?_⟩
    calc
      f * ∏ i, (1 - X ^ b i)
        = C (α : ℤ) * X ^ β *
            ((ds.map fun d ↦ cyclotomic d ℤ).prod * ∏ i, (1 - X ^ b i)) := by
          rw [hfeq]; ring
      _ = C (α : ℤ) * X ^ β * ∏ i, (1 - X ^ a i) := by rw [hprod]
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := h21
  tfae_have 1 → 3 := h13
  tfae_have 3 → 4 := h34
  tfae_have 4 → 1 := h41
  tfae_finish

end TFAECharacterization

section MultisetDivisorInclusion

private lemma prod_one_sub_X_pow_eq_neg_one_pow_mul_prod_cyclotomic {m : ℕ} {a : Fin m → ℕ}
    (ha : ∀ i, 0 < a i) :
    ∏ i : Fin m, (1 - (X : ℤ[X]) ^ a i) =
      (-1 : ℤ[X]) ^ m *
        ((∑ i : Fin m, (a i).divisors.val).map fun d ↦ cyclotomic d ℤ).prod := by
  have hsingle : ∀ i : Fin m,
      (1 - (X : ℤ[X]) ^ a i) =
        (-1 : ℤ[X]) * ((a i).divisors.val.map fun d ↦ cyclotomic d ℤ).prod := by
    intro i
    have hprod := prod_cyclotomic_eq_X_pow_sub_one (ha i) ℤ
    rw [Finset.prod_eq_multiset_prod] at hprod
    rw [hprod]
    ring
  calc
    ∏ i : Fin m, (1 - (X : ℤ[X]) ^ a i)
      = ∏ i : Fin m, ((-1 : ℤ[X]) * ((a i).divisors.val.map fun d ↦ cyclotomic d ℤ).prod) := by
        refine Finset.prod_congr rfl fun i _ ↦ hsingle i
    _ = (-1 : ℤ[X]) ^ m *
          ∏ i : Fin m, ((a i).divisors.val.map fun d ↦ cyclotomic d ℤ).prod := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    _ = (-1 : ℤ[X]) ^ m *
          ((∑ i : Fin m, (a i).divisors.val).map fun d ↦ cyclotomic d ℤ).prod := by
        congr 1
        have hsum : ∀ s : Finset (Fin m),
            ∏ i ∈ s, ((a i).divisors.val.map fun d ↦ cyclotomic d ℤ).prod =
              ((∑ i ∈ s, (a i).divisors.val).map fun d ↦ cyclotomic d ℤ).prod := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert i s hi ih =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi, Multiset.map_add, Multiset.prod_add,
              ih]
        exact hsum Finset.univ

private lemma prod_cyclotomic_dvd_prod_cyclotomic_iff
    {M₁ M₂ : Multiset ℕ} (hM₁ : ∀ d ∈ M₁, 0 < d) (hM₂ : ∀ d ∈ M₂, 0 < d) :
    (M₁.map fun d ↦ cyclotomic d ℤ).prod ∣ (M₂.map fun d ↦ cyclotomic d ℤ).prod ↔
      M₁ ≤ M₂ := by
  refine ⟨fun hdvd ↦ ?_, fun hle ↦ ?_⟩
  · have hrat : (M₁.map fun d ↦ cyclotomic d ℚ).prod ∣ (M₂.map fun d ↦ cyclotomic d ℚ).prod := by
      simpa [Polynomial.map_multiset_prod, map_cyclotomic_int] using
        Polynomial.map_dvd (Int.castRingHom ℚ) hdvd
    clear hdvd
    induction M₁ using Multiset.induction_on generalizing M₂ with
    | empty => exact Multiset.zero_le _
    | cons d M₁' ih =>
      have hd : 0 < d := hM₁ d (Multiset.mem_cons_self d M₁')
      have hM₁' : ∀ e ∈ M₁', 0 < e := fun e he ↦ hM₁ e (Multiset.mem_cons_of_mem he)
      rw [Multiset.map_cons, Multiset.prod_cons] at hrat
      have hd_dvd : cyclotomic d ℚ ∣ (M₂.map fun e ↦ cyclotomic e ℚ).prod :=
        dvd_trans (dvd_mul_right _ _) hrat
      have hirr : Irreducible (cyclotomic d ℚ) := cyclotomic.irreducible_rat hd
      have hex_dvd :
          ∀ S : Multiset ℚ[X], cyclotomic d ℚ ∣ S.prod → ∃ q ∈ S, cyclotomic d ℚ ∣ q := by
        intro S
        induction S using Multiset.induction_on with
        | empty =>
          intro h0
          rw [Multiset.prod_zero] at h0
          exact absurd (isUnit_of_dvd_one h0) hirr.not_isUnit
        | cons a s ih_s =>
          intro hcons
          rw [Multiset.prod_cons] at hcons
          rcases (Prime.dvd_mul hirr.prime).mp hcons with hda | hds
          · exact ⟨a, Multiset.mem_cons_self a s, hda⟩
          · obtain ⟨q, hq, hdq⟩ := ih_s hds
            exact ⟨q, Multiset.mem_cons_of_mem hq, hdq⟩
      obtain ⟨q, hq_mem, hd_dvd_q⟩ := hex_dvd _ hd_dvd
      obtain ⟨e, he_mem, rfl⟩ := Multiset.mem_map.mp hq_mem
      have he : 0 < e := hM₂ e he_mem
      have hde : d = e := by
        by_contra hne
        have hcop := cyclotomic.isCoprime_rat hne
        exact hirr.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hd_dvd_q)
      subst hde
      have hd_mem : d ∈ M₂ := he_mem
      have hrat' :
          (M₁'.map fun e ↦ cyclotomic e ℚ).prod ∣
            ((M₂.erase d).map fun e ↦ cyclotomic e ℚ).prod := by
        have hM₂_eq :
            (M₂.map fun e ↦ cyclotomic e ℚ).prod =
              cyclotomic d ℚ * ((M₂.erase d).map fun e ↦ cyclotomic e ℚ).prod := by
          conv_lhs => rw [← Multiset.cons_erase hd_mem, Multiset.map_cons, Multiset.prod_cons]
        rw [hM₂_eq] at hrat
        exact (mul_dvd_mul_iff_left (cyclotomic_ne_zero d ℚ)).mp hrat
      have hle' : M₁' ≤ M₂.erase d :=
        ih hM₁' (fun x hx ↦ hM₂ x (Multiset.mem_of_mem_erase hx)) hrat'
      simpa [Multiset.cons_erase hd_mem] using Multiset.cons_le_cons d hle'
  · exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)

/-- **Multiset divisor inclusion criterion (Billey–Swanson)**: for tuples of positive integers
`a : Fin m → ℕ` and `b : Fin n → ℕ`, the product `∏ j, (1 - X ^ b j)` divides
`∏ i, (1 - X ^ a i)` in `ℤ[X]` if and only if the multiset sum of divisor sets of `b` is
contained in the multiset sum of divisor sets of `a`. -/
theorem prod_one_sub_X_pow_dvd_iff_multiset_divisors_le
    {m n : ℕ} {a : Fin m → ℕ} {b : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    (∏ j : Fin n, (1 - (X : ℤ[X]) ^ b j)) ∣ (∏ i : Fin m, (1 - (X : ℤ[X]) ^ a i)) ↔
      (∑ j : Fin n, (b j).divisors.val) ≤ (∑ i : Fin m, (a i).divisors.val) := by
  rw [prod_one_sub_X_pow_eq_neg_one_pow_mul_prod_cyclotomic ha,
    prod_one_sub_X_pow_eq_neg_one_pow_mul_prod_cyclotomic hb]
  have huA : IsUnit ((-1 : ℤ[X]) ^ m) := isUnit_one.neg.pow m
  have huB : IsUnit ((-1 : ℤ[X]) ^ n) := isUnit_one.neg.pow n
  rw [huB.mul_left_dvd, huA.dvd_mul_left]
  refine prod_cyclotomic_dvd_prod_cyclotomic_iff ?_ ?_
  · intro d hd
    rw [Multiset.mem_sum] at hd
    obtain ⟨j, -, hj⟩ := hd
    exact Nat.pos_of_mem_divisors (Finset.mem_def.mpr hj)
  · intro d hd
    rw [Multiset.mem_sum] at hd
    obtain ⟨i, -, hi⟩ := hd
    exact Nat.pos_of_mem_divisors (Finset.mem_def.mpr hi)

/-- Explicit cyclotomic quotient formula for a divisibility
`∏ j, (1 - X ^ b j) ∣ ∏ i, (1 - X ^ a i)` in `ℤ[X]`: when `n ≤ m`, the quotient equals
`(-1) ^ (m - n)` times the product of `cyclotomic d ℤ` over the multiset difference of divisor
multisets. -/
theorem prod_one_sub_X_pow_div_eq_prod_cyclotomic
    {m n : ℕ} (hmn : n ≤ m) {a : Fin m → ℕ} {b : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hdvd : (∏ j : Fin n, (1 - (X : ℤ[X]) ^ b j)) ∣
      (∏ i : Fin m, (1 - (X : ℤ[X]) ^ a i))) :
    ∃ Q : ℤ[X],
      Q * (∏ j : Fin n, (1 - X ^ b j)) = (∏ i : Fin m, (1 - X ^ a i)) ∧
        Q = (-1 : ℤ) ^ (m - n) *
          (((∑ i : Fin m, (a i).divisors.val) -
            (∑ j : Fin n, (b j).divisors.val)).map fun d ↦ cyclotomic d ℤ).prod := by
  have hle := (prod_one_sub_X_pow_dvd_iff_multiset_divisors_le ha hb).mp hdvd
  let MA : Multiset ℕ := ∑ i : Fin m, (a i).divisors.val
  let MB : Multiset ℕ := ∑ j : Fin n, (b j).divisors.val
  refine ⟨(-1 : ℤ) ^ (m - n) * ((MA - MB).map fun d ↦ cyclotomic d ℤ).prod, ?_, rfl⟩
  rw [prod_one_sub_X_pow_eq_neg_one_pow_mul_prod_cyclotomic ha,
    prod_one_sub_X_pow_eq_neg_one_pow_mul_prod_cyclotomic hb]
  have hcast : ((-1 : ℤ) ^ (m - n) : ℤ[X]) = (-1 : ℤ[X]) ^ (m - n) := by push_cast; rfl
  have hsub : ((MA - MB).map fun d ↦ cyclotomic d ℤ).prod *
      (MB.map fun d ↦ cyclotomic d ℤ).prod =
      (MA.map fun d ↦ cyclotomic d ℤ).prod := by
    rw [← Multiset.prod_add, ← Multiset.map_add, Multiset.sub_add_cancel hle]
  calc
    ((-1 : ℤ) ^ (m - n) : ℤ[X]) * ((MA - MB).map fun d ↦ cyclotomic d ℤ).prod *
        ((-1 : ℤ[X]) ^ n * (MB.map fun d ↦ cyclotomic d ℤ).prod)
      = ((-1 : ℤ[X]) ^ (m - n) * (-1 : ℤ[X]) ^ n) *
          (((MA - MB).map fun d ↦ cyclotomic d ℤ).prod *
            (MB.map fun d ↦ cyclotomic d ℤ).prod) := by
          rw [hcast]; ring
    _ = (-1 : ℤ[X]) ^ m * (MA.map fun d ↦ cyclotomic d ℤ).prod := by
          rw [← pow_add, Nat.sub_add_cancel hmn, hsub]

end MultisetDivisorInclusion

section Conjectures

/-- Numerator polynomial `∏ i : Fin n, (1 - X ^ (m + (i + 1))) ^ a i` appearing in Stanton's fake
Gaussian polynomial conjecture and the Stanton–Gatzweiler–Krattenthaler conjecture. -/
@[expose] noncomputable def stantonNumPoly (m n : ℕ) (a : Fin n → ℕ) : ℤ[X] :=
  ∏ i : Fin n, (1 - X ^ (m + (i.1 + 1))) ^ a i

/-- Unapplied unfolding equation for `Polynomial.stantonNumPoly`. -/
theorem stantonNumPoly_def :
    stantonNumPoly = fun m n a ↦ ∏ i : Fin n, (1 - (X : ℤ[X]) ^ (m + (i.1 + 1))) ^ a i :=
  rfl

/-- Evaluates `Polynomial.stantonNumPoly` as a product over `Fin n`. -/
@[simp, grind =]
theorem stantonNumPoly_apply (m n : ℕ) (a : Fin n → ℕ) :
    stantonNumPoly m n a = ∏ i : Fin n, (1 - X ^ (m + (i.1 + 1))) ^ a i :=
  rfl

/-- Denominator polynomial `∏ i : Fin n, (1 - X ^ (i + 1)) ^ a i` appearing in Stanton's fake
Gaussian polynomial conjecture and the Stanton–Gatzweiler–Krattenthaler conjecture. -/
@[expose] noncomputable def stantonDenPoly (n : ℕ) (a : Fin n → ℕ) : ℤ[X] :=
  ∏ i : Fin n, (1 - X ^ (i.1 + 1)) ^ a i

/-- Unapplied unfolding equation for `Polynomial.stantonDenPoly`. -/
theorem stantonDenPoly_def :
    stantonDenPoly = fun n a ↦ ∏ i : Fin n, (1 - (X : ℤ[X]) ^ (i.1 + 1)) ^ a i :=
  rfl

/-- Evaluates `Polynomial.stantonDenPoly` as a product over `Fin n`. -/
@[simp, grind =]
theorem stantonDenPoly_apply (n : ℕ) (a : Fin n → ℕ) :
    stantonDenPoly n a = ∏ i : Fin n, (1 - X ^ (i.1 + 1)) ^ a i :=
  rfl

/-- At `m = 0`, `Polynomial.stantonNumPoly` coincides with `Polynomial.stantonDenPoly`. -/
theorem stantonNumPoly_zero_left (n : ℕ) (a : Fin n → ℕ) :
    stantonNumPoly 0 n a = stantonDenPoly n a := by
  simp [stantonNumPoly_apply, stantonDenPoly_apply]

/-- Every `Polynomial.stantonNumPoly m n a` is nonzero. -/
theorem stantonNumPoly_ne_zero (m n : ℕ) (a : Fin n → ℕ) :
    stantonNumPoly m n a ≠ 0 := by
  rw [stantonNumPoly_apply, Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (one_sub_X_pow_ne_zero _ (by omega))

/-- Every `Polynomial.stantonDenPoly n a` is nonzero. -/
theorem stantonDenPoly_ne_zero (n : ℕ) (a : Fin n → ℕ) :
    stantonDenPoly n a ≠ 0 := by
  rw [stantonDenPoly_apply, Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (one_sub_X_pow_ne_zero _ (Nat.succ_pos _))

/-- **Stanton's fake Gaussian polynomial conjecture**: if a symmetric exponent tuple
`a : Fin n → ℕ` (`a i = a i.rev`) makes `stantonDenPoly n a` divide `stantonNumPoly m n a` for
all `m : ℕ`, then every quotient `stantonNumPoly m n a / stantonDenPoly n a` has nonnegative
coefficients. -/
def StantonFakeGaussianConjecture : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℕ),
    (∀ i : Fin n, a i = a i.rev) →
    (∀ m : ℕ, stantonDenPoly n a ∣ stantonNumPoly m n a) →
    ∀ m : ℕ, ∃ Q : ℤ[X], Q * stantonDenPoly n a = stantonNumPoly m n a ∧ Q.HasNonnegCoeffs

/-- Unfolding characterization of `Polynomial.StantonFakeGaussianConjecture`. -/
theorem stantonFakeGaussianConjecture_def :
    StantonFakeGaussianConjecture ↔
      ∀ (n : ℕ) (a : Fin n → ℕ),
        (∀ i : Fin n, a i = a i.rev) →
        (∀ m : ℕ, stantonDenPoly n a ∣ stantonNumPoly m n a) →
        ∀ m : ℕ, ∃ Q : ℤ[X], Q * stantonDenPoly n a = stantonNumPoly m n a ∧ Q.HasNonnegCoeffs :=
  Iff.rfl

/-- **Gatzweiler–Krattenthaler `q`-binomial ratio conjecture**: whenever one Gaussian
`q`-binomial polynomial `QAnalogue.polyQBinom ℤ n l` divides another `QAnalogue.polyQBinom ℤ n k`
in `ℤ[X]` (for `k, l ≤ n`), the quotient polynomial has nonnegative coefficients. -/
def GatzweilerKrattenthalerRatioConjecture : Prop :=
  ∀ (n k l : ℕ), k ≤ n → l ≤ n →
    QAnalogue.polyQBinom ℤ n l ∣ QAnalogue.polyQBinom ℤ n k →
    ∃ Q : ℤ[X], Q * QAnalogue.polyQBinom ℤ n l = QAnalogue.polyQBinom ℤ n k ∧ Q.HasNonnegCoeffs

/-- Unfolding characterization of `Polynomial.GatzweilerKrattenthalerRatioConjecture`. -/
theorem gatzweilerKrattenthalerRatioConjecture_def :
    GatzweilerKrattenthalerRatioConjecture ↔
      ∀ (n k l : ℕ), k ≤ n → l ≤ n →
        QAnalogue.polyQBinom ℤ n l ∣ QAnalogue.polyQBinom ℤ n k →
        ∃ Q : ℤ[X],
          Q * QAnalogue.polyQBinom ℤ n l = QAnalogue.polyQBinom ℤ n k ∧ Q.HasNonnegCoeffs :=
  Iff.rfl

private lemma choose_lt_choose_succ_of_two_mul_succ_le {n r : ℕ} (hr : 2 * (r + 1) ≤ n) :
    Nat.choose n r < Nat.choose n (r + 1) := by
  have hrn : r ≤ n := by omega
  have hpos : 0 < Nat.choose n r := Nat.choose_pos hrn
  have heq := Nat.choose_succ_right_eq n r
  have hlt : r + 1 < n - r := by omega
  have hmul : n.choose r * (r + 1) < n.choose r * (n - r) := Nat.mul_lt_mul_of_pos_left hlt hpos
  rw [← heq] at hmul
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma choose_lt_choose_of_lt_of_two_mul_le {n r s : ℕ} (hrs : r < s) (hs : 2 * s ≤ n) :
    Nat.choose n r < Nat.choose n s := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hrs) with hlt | rfl
    · exact (ih hlt (by omega)).trans (choose_lt_choose_succ_of_two_mul_succ_le hs)
    · exact choose_lt_choose_succ_of_two_mul_succ_le hs

private lemma le_of_choose_le_of_two_mul_le {n r s : ℕ}
    (hr : 2 * r ≤ n) (hch : Nat.choose n r ≤ Nat.choose n s) :
    r ≤ s := by
  by_contra! hlt
  exact hch.not_gt (choose_lt_choose_of_lt_of_two_mul_le hlt hr)

private lemma prod_Icc_one_split (a b : ℕ) (hab : a ≤ b) :
    ∏ i ∈ Finset.Icc 1 b, (1 - (X : ℤ[X]) ^ i) =
      (∏ i ∈ Finset.Icc 1 a, (1 - (X : ℤ[X]) ^ i)) *
        ∏ i ∈ Finset.Icc (a + 1) b, (1 - (X : ℤ[X]) ^ i) := by
  have hunion : Finset.Icc 1 a ∪ Finset.Icc (a + 1) b = Finset.Icc 1 b := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Icc] at hi1 hi2
    omega
  rw [← hunion, Finset.prod_union hdisj]

private lemma prod_Icc_one_sub_X_pow_ne_zero {a b : ℕ} (ha : 1 ≤ a) :
    (∏ i ∈ Finset.Icc a b, (1 - (X : ℤ[X]) ^ i)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  exact one_sub_X_pow_ne_zero i (by omega)

private lemma polyQBinom_mul_prod_Icc_eq {n k l : ℕ}
    (hlk : l ≤ k) (hkn : k ≤ n) :
    QAnalogue.polyQBinom ℤ n k * ∏ i ∈ Finset.Icc (l + 1) k, (1 - (X : ℤ[X]) ^ i) =
      QAnalogue.polyQBinom ℤ n l * ∏ i ∈ Finset.Icc (n - k + 1) (n - l), (1 - (X : ℤ[X]) ^ i) := by
  have hln : l ≤ n := hlk.trans hkn
  have hnk_nl : n - k ≤ n - l := Nat.sub_le_sub_left hlk n
  have hcancel_ne :
      (∏ i ∈ Finset.Icc 1 l, (1 - (X : ℤ[X]) ^ i)) *
          ∏ i ∈ Finset.Icc 1 (n - k), (1 - (X : ℤ[X]) ^ i) ≠ 0 :=
    mul_ne_zero (prod_Icc_one_sub_X_pow_ne_zero Nat.one_pos)
      (prod_Icc_one_sub_X_pow_ne_zero Nat.one_pos)
  apply mul_right_cancel₀ hcancel_ne
  have hk_poch := polyQBinom_mul_polyQPochhammer hkn
  have hl_poch := polyQBinom_mul_polyQPochhammer hln
  simp only [polyQPochhammer_eq_prod_Icc] at hk_poch hl_poch
  calc
    QAnalogue.polyQBinom ℤ n k * (∏ i ∈ Finset.Icc (l + 1) k, (1 - X ^ i)) *
        ((∏ i ∈ Finset.Icc 1 l, (1 - X ^ i)) *
          ∏ i ∈ Finset.Icc 1 (n - k), (1 - X ^ i))
      = QAnalogue.polyQBinom ℤ n k *
          (((∏ i ∈ Finset.Icc 1 l, (1 - X ^ i)) *
              ∏ i ∈ Finset.Icc (l + 1) k, (1 - X ^ i)) *
            ∏ i ∈ Finset.Icc 1 (n - k), (1 - X ^ i)) := by ring
    _ = ∏ i ∈ Finset.Icc 1 n, (1 - X ^ i) := by
          rw [← prod_Icc_one_split l k hlk, hk_poch]
    _ = QAnalogue.polyQBinom ℤ n l *
          ((∏ i ∈ Finset.Icc 1 l, (1 - X ^ i)) *
            ((∏ i ∈ Finset.Icc 1 (n - k), (1 - X ^ i)) *
              ∏ i ∈ Finset.Icc (n - k + 1) (n - l), (1 - X ^ i))) := by
          rw [← prod_Icc_one_split (n - k) (n - l) hnk_nl, hl_poch]
    _ = QAnalogue.polyQBinom ℤ n l * (∏ i ∈ Finset.Icc (n - k + 1) (n - l), (1 - X ^ i)) *
          ((∏ i ∈ Finset.Icc 1 l, (1 - X ^ i)) *
            ∏ i ∈ Finset.Icc 1 (n - k), (1 - X ^ i)) := by ring

/-- Equivalence between `GatzweilerKrattenthalerRatioConjecture` and its ordered `q`-pochhammer
interval formulation for `1 ≤ l < k ≤ n / 2`. -/
theorem gatzweilerKrattenthalerRatioConjecture_iff_ordered :
    GatzweilerKrattenthalerRatioConjecture ↔
      ∀ n k l : ℕ, 1 ≤ l → l < k → 2 * k ≤ n →
        (∏ i ∈ Finset.Icc (l + 1) k, (1 - (X : ℤ[X]) ^ i)) ∣
          (∏ i ∈ Finset.Icc (n - k + 1) (n - l), (1 - (X : ℤ[X]) ^ i)) →
        ∃ Q : ℤ[X],
          Q * (∏ i ∈ Finset.Icc (l + 1) k, (1 - X ^ i)) =
            ∏ i ∈ Finset.Icc (n - k + 1) (n - l), (1 - X ^ i) ∧ Q.HasNonnegCoeffs := by
  have heq_mul : ∀ {n k l : ℕ} (hlk : l ≤ k) (hkn : k ≤ n) (Q : ℤ[X]),
      Q * QAnalogue.polyQBinom ℤ n l = QAnalogue.polyQBinom ℤ n k ↔
        Q * (∏ i ∈ Finset.Icc (l + 1) k, (1 - X ^ i)) =
          ∏ i ∈ Finset.Icc (n - k + 1) (n - l), (1 - X ^ i) := by
    intro n k l hlk hkn Q
    have hkey := polyQBinom_mul_prod_Icc_eq hlk hkn
    have hbl_ne : QAnalogue.polyQBinom ℤ n l ≠ 0 := polyQBinom_ne_zero (hlk.trans hkn)
    have hIcc_ne : (∏ i ∈ Finset.Icc (l + 1) k, (1 - (X : ℤ[X]) ^ i)) ≠ 0 :=
      prod_Icc_one_sub_X_pow_ne_zero (Nat.succ_pos l)
    constructor
    · intro hQ
      apply mul_right_cancel₀ hbl_ne
      calc
        Q * (∏ i ∈ Finset.Icc (l + 1) k, (1 - X ^ i)) * QAnalogue.polyQBinom ℤ n l
          = (Q * QAnalogue.polyQBinom ℤ n l) * ∏ i ∈ Finset.Icc (l + 1) k, (1 - X ^ i) := by ring
        _ = QAnalogue.polyQBinom ℤ n k * ∏ i ∈ Finset.Icc (l + 1) k, (1 - X ^ i) := by rw [hQ]
        _ = (∏ i ∈ Finset.Icc (n - k + 1) (n - l), (1 - X ^ i)) *
              QAnalogue.polyQBinom ℤ n l := by rw [hkey]; ring
    · intro hQ
      apply mul_right_cancel₀ hIcc_ne
      calc
        Q * QAnalogue.polyQBinom ℤ n l * ∏ i ∈ Finset.Icc (l + 1) k, (1 - X ^ i)
          = (Q * ∏ i ∈ Finset.Icc (l + 1) k, (1 - X ^ i)) * QAnalogue.polyQBinom ℤ n l := by ring
        _ = (∏ i ∈ Finset.Icc (n - k + 1) (n - l), (1 - X ^ i)) *
              QAnalogue.polyQBinom ℤ n l := by rw [hQ]
        _ = QAnalogue.polyQBinom ℤ n k * ∏ i ∈ Finset.Icc (l + 1) k, (1 - X ^ i) := by
            rw [mul_comm, ← hkey]
  have heq_dvd : ∀ {n k l : ℕ} (hlk : l ≤ k) (hkn : k ≤ n),
      QAnalogue.polyQBinom ℤ n l ∣ QAnalogue.polyQBinom ℤ n k ↔
        (∏ i ∈ Finset.Icc (l + 1) k, (1 - (X : ℤ[X]) ^ i)) ∣
          (∏ i ∈ Finset.Icc (n - k + 1) (n - l), (1 - (X : ℤ[X]) ^ i)) := by
    intro n k l hlk hkn
    constructor
    · rintro ⟨Q, hQ⟩
      exact ⟨Q, by rw [mul_comm, ← (heq_mul hlk hkn Q).mp (by rw [hQ, mul_comm])]⟩
    · rintro ⟨Q, hQ⟩
      exact ⟨Q, by rw [mul_comm, ← (heq_mul hlk hkn Q).mpr (by rw [hQ, mul_comm])]⟩
  constructor
  · intro hGK n k l _ hlk hk2n hdvd
    have hkn : k ≤ n := by omega
    have hln : l ≤ n := by omega
    obtain ⟨Q, hQeq, hQnn⟩ := hGK n k l hkn hln ((heq_dvd hlk.le hkn).mpr hdvd)
    exact ⟨Q, (heq_mul hlk.le hkn Q).mp hQeq, hQnn⟩
  · intro hord n k l hk hl hdvd
    let k' : ℕ := min k (n - k)
    let l' : ℕ := min l (n - l)
    have hk'_eq : QAnalogue.polyQBinom ℤ n k' = QAnalogue.polyQBinom ℤ n k := by
      rcases le_total k (n - k) with hle | hle
      · simp [k', min_eq_left hle]
      · simp only [k', min_eq_right hle]
        simpa [QAnalogue.polyQBinom_def] using QAnalogue.qBinom_sub_self (X : ℤ[X]) hk
    have hl'_eq : QAnalogue.polyQBinom ℤ n l' = QAnalogue.polyQBinom ℤ n l := by
      rcases le_total l (n - l) with hle | hle
      · simp [l', min_eq_left hle]
      · simp only [l', min_eq_right hle]
        simpa [QAnalogue.polyQBinom_def] using QAnalogue.qBinom_sub_self (X : ℤ[X]) hl
    have hk'2 : 2 * k' ≤ n := by omega
    have hl'2 : 2 * l' ≤ n := by omega
    have hk'n : k' ≤ n := by omega
    have hl'n : l' ≤ n := by omega
    rw [← hk'_eq, ← hl'_eq] at hdvd ⊢
    have hch_dvd : (Nat.choose n l' : ℤ) ∣ (Nat.choose n k' : ℤ) := by
      obtain ⟨R, hR⟩ := hdvd
      refine ⟨R.eval 1, ?_⟩
      have hev := congrArg (eval 1) hR
      simpa [QAnalogue.polyQBinom_eval_one] using hev
    have hch_nat_dvd : Nat.choose n l' ∣ Nat.choose n k' := Int.natCast_dvd_natCast.mp hch_dvd
    have hch_le : Nat.choose n l' ≤ Nat.choose n k' :=
      Nat.le_of_dvd (Nat.choose_pos hk'n) hch_nat_dvd
    have hl'k' : l' ≤ k' := le_of_choose_le_of_two_mul_le hl'2 hch_le
    rcases Nat.eq_zero_or_pos l' with hl'0 | hl'pos
    · exact ⟨QAnalogue.polyQBinom ℤ n k', by simp [hl'0], hasNonnegCoeffs_polyQBinom n k'⟩
    · rcases eq_or_lt_of_le hl'k' with hl'k'_eq | hl'lt
      · exact ⟨1, by rw [hl'k'_eq, one_mul], hasNonnegCoeffs_one⟩
      · obtain ⟨Q, hQeq, hQnn⟩ :=
          hord n k' l' hl'pos hl'lt hk'2 ((heq_dvd hl'k' hk'n).mp hdvd)
        exact ⟨Q, (heq_mul hl'k' hk'n Q).mpr hQeq, hQnn⟩

/-- **Stanton–Gatzweiler–Krattenthaler conjecture**: for `0 < n ≤ m` and any exponent tuple
`a : Fin n → ℕ` such that `stantonDenPoly n a` divides `stantonNumPoly m n a` in `ℤ[X]`, the
quotient polynomial has nonnegative coefficients. -/
def StantonGatzweilerKrattenthalerConjecture : Prop :=
  ∀ (m n : ℕ) (a : Fin n → ℕ),
    0 < n → n ≤ m →
    stantonDenPoly n a ∣ stantonNumPoly m n a →
    ∃ Q : ℤ[X], Q * stantonDenPoly n a = stantonNumPoly m n a ∧ Q.HasNonnegCoeffs

/-- Unfolding characterization of `Polynomial.StantonGatzweilerKrattenthalerConjecture`. -/
theorem stantonGatzweilerKrattenthalerConjecture_def :
    StantonGatzweilerKrattenthalerConjecture ↔
      ∀ (m n : ℕ) (a : Fin n → ℕ),
        0 < n → n ≤ m →
        stantonDenPoly n a ∣ stantonNumPoly m n a →
        ∃ Q : ℤ[X], Q * stantonDenPoly n a = stantonNumPoly m n a ∧ Q.HasNonnegCoeffs :=
  Iff.rfl

end Conjectures

section Witnesses

/-- At `m = 0`, the Stanton quotient is `1`, which has nonnegative coefficients unconditionally. -/
theorem isNonneg_stanton_zero (n : ℕ) (a : Fin n → ℕ) :
    ∃ Q : ℤ[X], Q * stantonDenPoly n a = stantonNumPoly 0 n a ∧ Q.HasNonnegCoeffs :=
  ⟨1, by rw [one_mul, stantonNumPoly_zero_left], hasNonnegCoeffs_one⟩

/-- For the symmetric all-ones exponent tuple `a = fun _ ↦ 1`, the Stanton quotient equals the
Gaussian `q`-binomial polynomial `QAnalogue.polyQBinom ℤ (m + n) n`, witnessing joint
non-vacuity of `StantonFakeGaussianConjecture` and `StantonGatzweilerKrattenthalerConjecture`. -/
theorem isNonneg_stanton_const_one (m n : ℕ) :
    ∃ Q : ℤ[X],
      Q * stantonDenPoly n (fun _ ↦ 1) = stantonNumPoly m n (fun _ ↦ 1) ∧
        Q.HasNonnegCoeffs := by
  refine ⟨QAnalogue.polyQBinom ℤ (m + n) n, ?_, hasNonnegCoeffs_polyQBinom (m + n) n⟩
  have hm_poch := polyQBinom_mul_polyQPochhammer (n := m + n) (k := n) (Nat.le_add_left n m)
  have hsub : m + n - n = m := Nat.add_sub_cancel m n
  rw [hsub] at hm_poch
  simp only [polyQPochhammer_eq_prod_Icc] at hm_poch
  have hden : stantonDenPoly n (fun _ ↦ 1) = ∏ i ∈ Finset.Icc 1 n, (1 - (X : ℤ[X]) ^ i) := by
    rw [stantonDenPoly_apply]
    simp only [pow_one]
    rw [Fin.prod_univ_eq_prod_range (fun k ↦ 1 - (X : ℤ[X]) ^ (k + 1)) n]
    refine Finset.prod_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ hk
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  have hnum :
      stantonNumPoly m n (fun _ ↦ 1) = ∏ i ∈ Finset.Icc (m + 1) (m + n), (1 - (X : ℤ[X]) ^ i) := by
    rw [stantonNumPoly_apply]
    simp only [pow_one]
    rw [Fin.prod_univ_eq_prod_range (fun k ↦ 1 - (X : ℤ[X]) ^ (m + (k + 1))) n]
    refine Finset.prod_bij (fun k _ ↦ m + (k + 1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ hk
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - m - 1, Finset.mem_range.mpr (by omega), by omega⟩
  have hcancel : (∏ i ∈ Finset.Icc 1 m, (1 - (X : ℤ[X]) ^ i)) ≠ 0 :=
    prod_Icc_one_sub_X_pow_ne_zero Nat.one_pos
  apply mul_right_cancel₀ hcancel
  rw [hden, hnum]
  calc
    QAnalogue.polyQBinom ℤ (m + n) n * (∏ i ∈ Finset.Icc 1 n, (1 - X ^ i)) *
        ∏ i ∈ Finset.Icc 1 m, (1 - X ^ i)
      = QAnalogue.polyQBinom ℤ (m + n) n *
          ((∏ i ∈ Finset.Icc 1 n, (1 - X ^ i)) * ∏ i ∈ Finset.Icc 1 m, (1 - X ^ i)) := by ring
    _ = ∏ i ∈ Finset.Icc 1 (m + n), (1 - X ^ i) := hm_poch
    _ = (∏ i ∈ Finset.Icc 1 m, (1 - X ^ i)) * ∏ i ∈ Finset.Icc (m + 1) (m + n), (1 - X ^ i) :=
        prod_Icc_one_split m (m + n) (Nat.le_add_right m n)
    _ = (∏ i ∈ Finset.Icc (m + 1) (m + n), (1 - X ^ i)) *
          ∏ i ∈ Finset.Icc 1 m, (1 - X ^ i) := by ring

/-- Negative witness: `0` is not a cyclotomic generating function. -/
theorem not_isCyclotomicGenFun_zero : ¬ (0 : ℤ[X]).IsCyclotomicGenFun := by
  intro h
  exact h.ne_zero rfl

/-- Negative witness: `C (-1) : ℤ[X]` is not a cyclotomic generating function. -/
theorem not_isCyclotomicGenFun_C_neg_one : ¬ (C (-1 : ℤ)).IsCyclotomicGenFun := by
  intro h
  exact not_hasNonnegCoeffs_C_neg_one h.hasNonnegCoeffs

/-- Negative witness: `X + 2 : ℤ[X]` is nonzero with nonnegative coefficients, yet is not a
cyclotomic generating function because its root `-2 : ℂ` is neither `0` nor a root of unity. -/
theorem not_isCyclotomicGenFun_X_add_two : ¬ (X + 2 : ℤ[X]).IsCyclotomicGenFun := by
  intro h
  have hne : (X + 2 : ℤ[X]) ≠ 0 := by
    intro h0
    have h0' := congrArg (eval 0) h0
    simp at h0'
  have hnn : (X + 2 : ℤ[X]).HasNonnegCoeffs := by
    rw [show (2 : ℤ[X]) = C (2 : ℤ) from by simp]
    exact hasNonnegCoeffs_X.add (hasNonnegCoeffs_C (by norm_num))
  have hroots := ((isCyclotomicGenFun_tfae hne hnn).out 1 3).mp h
  have hroot : (X + 2 : ℤ[X]).aeval (-2 : ℂ) = 0 := by
    simp only [map_add, aeval_X, map_ofNat]
    norm_num
  rcases hroots (-2 : ℂ) hroot with hz | ⟨d, hd, hpow⟩
  · norm_num at hz
  · have hnorm : ‖(-2 : ℂ)‖ ^ d = 1 := by rw [← norm_pow, hpow, norm_one]
    have hgt : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) hd.ne'
    simp at hnorm
    linarith

/-- Sharpness witness for `0 < m` in `isCyclotomicGenFun_polyQInt`: `polyQInt ℤ 0 = 0` is not a
cyclotomic generating function. -/
theorem not_isCyclotomicGenFun_polyQInt_zero :
    ¬ (QAnalogue.polyQInt ℤ 0).IsCyclotomicGenFun := by
  rw [QAnalogue.polyQInt_zero]
  exact not_isCyclotomicGenFun_zero

/-- Sharpness witness for `k ≤ n` in `isCyclotomicGenFun_polyQBinom`: for `n < k`,
`polyQBinom ℤ n k = 0` is not a cyclotomic generating function. -/
theorem not_isCyclotomicGenFun_polyQBinom_of_lt {n k : ℕ} (h : n < k) :
    ¬ (QAnalogue.polyQBinom ℤ n k).IsCyclotomicGenFun := by
  rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_eq_zero_of_lt _ h]
  exact not_isCyclotomicGenFun_zero

/-- Negative witness: `cyclotomic 6 ℤ = X ^ 2 - X + 1` has a negative coefficient `-1` at `X`,
showing why `f.HasNonnegCoeffs` cannot be dropped in `isCyclotomicGenFun_tfae`. -/
theorem not_hasNonnegCoeffs_cyclotomic_six : ¬ (cyclotomic 6 ℤ).HasNonnegCoeffs := by
  intro h
  have hmul : (X + 1) * cyclotomic 6 ℤ = X ^ 3 + 1 := by
    have hp : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
    have h6 := prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 6) ℤ
    have h3 := prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 3) ℤ
    have hp3 : (3 : ℕ).divisors = {1, 3} := by decide
    rw [hp3] at h3
    rw [hp] at h6
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert,
      Finset.prod_singleton] at h6 h3
    rw [cyclotomic_one] at h3
    rw [cyclotomic_one, cyclotomic_two] at h6
    have hcancel : (X ^ 3 - (1 : ℤ[X])) ≠ 0 :=
      (monic_X_pow_sub_C (1 : ℤ) (by decide : 3 ≠ 0)).ne_zero
    apply mul_left_cancel₀ hcancel
    calc
      (X ^ 3 - 1) * ((X + 1) * cyclotomic 6 ℤ)
        = ((X - 1) * cyclotomic 3 ℤ) * ((X + 1) * cyclotomic 6 ℤ) := by rw [h3]
      _ = (X - 1) * ((X + 1) * (cyclotomic 3 ℤ * cyclotomic 6 ℤ)) := by ring
      _ = X ^ 6 - 1 := h6
      _ = (X ^ 3 - 1) * (X ^ 3 + 1) := by ring
  have hc1 : ((X + 1) * cyclotomic 6 ℤ).coeff 1 =
      (cyclotomic 6 ℤ).coeff 0 + (cyclotomic 6 ℤ).coeff 1 := by
    rw [add_mul, one_mul, coeff_add, coeff_X_mul]
  have hrhs : ((X ^ 3 + 1 : ℤ[X])).coeff 1 = 0 := by simp [coeff_X_pow, coeff_one]
  have hc0 : (cyclotomic 6 ℤ).coeff 0 = 1 := cyclotomic_coeff_zero ℤ (by decide)
  have h1 := congrArg (fun p : ℤ[X] ↦ p.coeff 1) hmul
  rw [hc1, hrhs, hc0] at h1
  have hnonneg := h 1
  omega

/-- Negative witness for `prod_one_sub_X_pow_dvd_iff_multiset_divisors_le`: `1 - X ^ 2` does not
divide `1 - X ^ 3` in `ℤ[X]`. -/
theorem not_prod_one_sub_X_pow_dvd_two_three :
    ¬ ((1 - (X : ℤ[X]) ^ 2) ∣ (1 - (X : ℤ[X]) ^ 3)) := by
  intro hdvd
  have hfin : (∏ _j : Fin 1, (1 - (X : ℤ[X]) ^ (![2] _j))) ∣
      (∏ _i : Fin 1, (1 - (X : ℤ[X]) ^ (![3] _i))) := by
    simpa using hdvd
  have hle := (prod_one_sub_X_pow_dvd_iff_multiset_divisors_le
    (fun i ↦ by simp [Fin.eq_zero i]) (fun j ↦ by simp [Fin.eq_zero j])).mp hfin
  have h2mem : 2 ∈ (∑ j : Fin 1, (![2] j).divisors.val) := by
    simp [Nat.mem_divisors]
  have h2mem3 : 2 ∈ (∑ i : Fin 1, (![3] i).divisors.val) := Multiset.mem_of_le hle h2mem
  simp [Nat.mem_divisors] at h2mem3

end Witnesses

end Polynomial
