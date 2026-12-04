/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.WeylAlgebra.QWeylAlgebra.Basic

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Automorphism Group and Domain Structure of the Quantized Weyl Algebra

This module develops diagonal torus automorphisms, total degree, domain and unit classification,
and the Alev–Dumas / Suárez-Alvarez–Vivas Theorem B automorphism classification for the rank-$1$
quantized Weyl algebra `PaperLib.QWeylAlgebra k q 1 0` ($D X = q X D + 1$):

1. **Diagonal torus automorphisms**: `PaperLib.QWeylAlgebra.diagAlgEquiv` ($X \mapsto \mu X$,
   $D \mapsto \mu^{-1} D$), `PaperLib.QWeylAlgebra.diagAutHom`, injectivity over any commutative
   semiring, and the scaling equivalence `PaperLib.QWeylAlgebra.exists_diag_algEquiv_iff`.
2. **PBW total degree, domain property, and units**: `PaperLib.QWeylAlgebra.totDeg` on
   `PaperLib.QWeylAlgebra k q h s`, degree additivity `totDeg_mul_of_le_one`,
   `noZeroDivisors_of_le_one`, `isDomain_of_le_one`, and scalar unit classification
   `isUnit_iff_of_le_one` for $s \le 1$, $q \neq 0$ over any integral domain.
3. **Automorphism classification away from $q^2 = 1$**: using the commutator element
   `normalCommutator` ($D X - X D = (q - 1) X D + 1$) and the abelianization homomorphism to
   Laurent polynomials, `PaperLib.QWeylAlgebra.aut_eq_diag_of_sq_ne_one` and
   `PaperLib.QWeylAlgebra.autMulEquivOfSqNeOne` establish `kˣ ≃* (QWeylAlgebra k q 1 0 ≃ₐ[k] ...)`
   over any field `K` with $q \neq 0$ and $q^2 \neq 1$, together with `ℚ`-witnesses at $q = 2$,
   $q = 1$, $q = -1$, and $q = 0$.

## Main definitions

* `PaperLib.QWeylAlgebra.diagAlgEquiv`, `PaperLib.QWeylAlgebra.diagAutHom`
* `PaperLib.QWeylAlgebra.totDeg`, `PaperLib.QWeylAlgebra.normalCommutator`,
  `PaperLib.QWeylAlgebra.autMulEquivOfSqNeOne`

## Main results

* `PaperLib.QWeylAlgebra.diagAutHom_injective`, `PaperLib.QWeylAlgebra.exists_diag_algEquiv_iff`
* `PaperLib.QWeylAlgebra.totDeg_eq_zero_iff`, `PaperLib.QWeylAlgebra.totDeg_mul_le_of_le_one`,
  `PaperLib.QWeylAlgebra.noZeroDivisors_of_le_one`, `PaperLib.QWeylAlgebra.isDomain_of_le_one`,
  `PaperLib.QWeylAlgebra.totDeg_mul_of_le_one`, `PaperLib.QWeylAlgebra.isUnit_iff_of_le_one`
* `PaperLib.QWeylAlgebra.aut_eq_diag_of_sq_ne_one`
* `PaperLib.QWeylAlgebra.ratTwo_aut_eq_diag`, `PaperLib.QWeylAlgebra.ratOne_shift_not_diag`,
  `PaperLib.QWeylAlgebra.ratNegOne_swap_not_diag`, `PaperLib.QWeylAlgebra.ratZero_conj_not_diag`

## References

* Mariano Suárez-Alvarez and Quimey Vivas, *Automorphisms and isomorphisms of quantum generalized
  Weyl algebras*, J. Algebra **424** (2015), 540–552, `doi:10.1016/j.jalgebra.2014.08.045`.
* Ken R. Goodearl and Robert B. Warfield, *An Introduction to Noncommutative Noetherian Rings*,
  Cambridge University Press, 2004, `doi:10.1017/cbo9780511841699`.
* Christian Kassel, *Quantum Groups*, Springer, 1995, `doi:10.1007/978-1-4612-0783-2`.
-/

public section

namespace PaperLib.QWeylAlgebra

/-! ### 1. Diagonal torus automorphisms -/

section DiagonalAutomorphisms

variable {k : Type*} [CommSemiring k]

private lemma pbwCoeff_X_apply (q h : k) (s i j : ℕ) :
    pbwCoeff (X k q h s) i j = if i = 1 ∧ j = 0 then 1 else 0 := by
  have h1 : X k q h s = X k q h s ^ 1 * D k q h s ^ 0 := by simp
  rw [h1, pbwCoeff_X_pow_mul_D_pow]

private lemma pbwCoeff_D_apply (q h : k) (s i j : ℕ) :
    pbwCoeff (D k q h s) i j = if i = 0 ∧ j = 1 then 1 else 0 := by
  have h1 : D k q h s = X k q h s ^ 0 * D k q h s ^ 1 := by simp
  rw [h1, pbwCoeff_X_pow_mul_D_pow]

private lemma pbwCoeff_algebraMap_apply (q h : k) (s : ℕ) (c : k) (i j : ℕ) :
    pbwCoeff (algebraMap k (QWeylAlgebra k q h s) c) i j = if i = 0 ∧ j = 0 then c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, pbwCoeff_smul, pbwCoeff_one]
  split_ifs <;> simp

private lemma isQWeylPair_diag (q : k) (μ : kˣ) :
    IsQWeylPair q 1 0 ((μ : k) • X k q 1 0) ((↑μ⁻¹ : k) • D k q 1 0) := by
  rw [isQWeylPair_iff, smul_mul_smul_comm, smul_mul_smul_comm, D_mul_X, Units.inv_mul, one_smul,
    mul_comm (μ : k) (↑μ⁻¹ : k), Units.inv_mul, one_smul]
  simp only [pow_zero, one_smul]

variable (k) in
private noncomputable def diagAlgHom (q : k) (μ : kˣ) :
    QWeylAlgebra k q 1 0 →ₐ[k] QWeylAlgebra k q 1 0 :=
  lift k q 1 0 ⟨((μ : k) • X k q 1 0, (↑μ⁻¹ : k) • D k q 1 0), isQWeylPair_diag q μ⟩

private lemma diagAlgHom_X (q : k) (μ : kˣ) :
    diagAlgHom k q μ (X k q 1 0) = (μ : k) • X k q 1 0 :=
  lift_X _

private lemma diagAlgHom_D (q : k) (μ : kˣ) :
    diagAlgHom k q μ (D k q 1 0) = (↑μ⁻¹ : k) • D k q 1 0 :=
  lift_D _

private lemma diagAlgHom_one (q : k) :
    diagAlgHom k q (1 : kˣ) = AlgHom.id k (QWeylAlgebra k q 1 0) := by
  refine algHom_ext ?_ ?_ <;> simp [diagAlgHom_X, diagAlgHom_D]

private lemma diagAlgHom_comp (q : k) (μ ν : kˣ) :
    (diagAlgHom k q μ).comp (diagAlgHom k q ν) = diagAlgHom k q (μ * ν) := by
  refine algHom_ext ?_ ?_
  · simp [diagAlgHom_X, smul_smul, mul_comm (ν : k)]
  · simp [diagAlgHom_D, smul_smul, mul_inv_rev]

variable (k) in
/-- Diagonal torus automorphism of `QWeylAlgebra k q 1 0` sending `X ↦ μ • X` and
`D ↦ μ⁻¹ • D`. -/
noncomputable def diagAlgEquiv (q : k) (μ : kˣ) :
    QWeylAlgebra k q 1 0 ≃ₐ[k] QWeylAlgebra k q 1 0 :=
  AlgEquiv.ofAlgHom (diagAlgHom k q μ) (diagAlgHom k q μ⁻¹)
    ((diagAlgHom_comp q μ μ⁻¹).trans (by rw [mul_inv_cancel, diagAlgHom_one]))
    ((diagAlgHom_comp q μ⁻¹ μ).trans (by rw [inv_mul_cancel, diagAlgHom_one]))

@[simp] theorem diagAlgEquiv_X (q : k) (μ : kˣ) :
    diagAlgEquiv k q μ (X k q 1 0) = (μ : k) • X k q 1 0 :=
  diagAlgHom_X q μ

@[simp] theorem diagAlgEquiv_D (q : k) (μ : kˣ) :
    diagAlgEquiv k q μ (D k q 1 0) = (↑μ⁻¹ : k) • D k q 1 0 :=
  diagAlgHom_D q μ

@[simp] theorem diagAlgEquiv_symm (q : k) (μ : kˣ) :
    (diagAlgEquiv k q μ).symm = diagAlgEquiv k q μ⁻¹ := by
  rfl

@[simp] theorem diagAlgEquiv_one (q : k) :
    diagAlgEquiv k q (1 : kˣ) = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective (diagAlgHom_one q)

/-- Multiplicativity of `diagAlgEquiv k q` in the unit parameter. -/
theorem diagAlgEquiv_mul (q : k) (μ ν : kˣ) :
    diagAlgEquiv k q μ * diagAlgEquiv k q ν = diagAlgEquiv k q (μ * ν) :=
  AlgEquiv.coe_toAlgHom_injective (diagAlgHom_comp q μ ν)

variable (k) in
/-- Group homomorphism embedding `kˣ` into `Aut_k(QWeylAlgebra k q 1 0)` via diagonal
rescaling `X ↦ μ • X`, `D ↦ μ⁻¹ • D`. -/
noncomputable def diagAutHom (q : k) :
    kˣ →* (QWeylAlgebra k q 1 0 ≃ₐ[k] QWeylAlgebra k q 1 0) where
  toFun := diagAlgEquiv k q
  map_one' := diagAlgEquiv_one q
  map_mul' μ ν := (diagAlgEquiv_mul q μ ν).symm

@[simp] theorem diagAutHom_apply (q : k) (μ : kˣ) :
    diagAutHom k q μ = diagAlgEquiv k q μ := by
  rfl

variable (k) in
/-- Injectivity of `diagAutHom k q` over any commutative semiring. -/
theorem diagAutHom_injective (q : k) :
    Function.Injective (diagAutHom k q) := fun μ ν h ↦ Units.ext <| by
  have hx := congrArg (fun u ↦ pbwCoeff u 1 0) (AlgEquiv.congr_fun h (X k q 1 0))
  simp only [diagAutHom_apply, diagAlgEquiv_X, pbwCoeff_smul, pbwCoeff_X_apply, and_self,
    ↓reduceIte, mul_one] at hx
  exact hx

variable (k) in
/-- A diagonal scaling `X ↦ μ₁ • X`, `D ↦ μ₂ • D` extends to a `k`-algebra automorphism of
`QWeylAlgebra k q 1 0` iff `μ₁ = μ₂⁻¹`. -/
theorem exists_diag_algEquiv_iff (q : k) (μ₁ μ₂ : kˣ) :
    (∃ ρ : QWeylAlgebra k q 1 0 ≃ₐ[k] QWeylAlgebra k q 1 0,
        ρ (X k q 1 0) = (μ₁ : k) • X k q 1 0 ∧ ρ (D k q 1 0) = (μ₂ : k) • D k q 1 0) ↔
      μ₁ = μ₂⁻¹ := by
  refine ⟨fun ⟨ρ, hX, hD⟩ ↦ ?_, fun h ↦ ⟨diagAlgEquiv k q μ₁, diagAlgEquiv_X q μ₁, by
    rw [diagAlgEquiv_D, h, inv_inv]⟩⟩
  have hrel := congrArg ρ (D_mul_X (k := k) (q := q) (h := 1) (s := 0))
  simp only [pow_zero, one_smul, map_mul, map_add, map_smul, map_one, hX, hD,
    smul_mul_smul_comm] at hrel
  rw [D_mul_X, pow_zero, one_smul, smul_add, smul_smul] at hrel
  have hc := congrArg (fun u ↦ pbwCoeff u 0 0) hrel
  have hXD : pbwCoeff (X k q 1 0 * D k q 1 0) 0 0 = 0 := by simp
  simp only [pbwCoeff_add, pbwCoeff_smul, pbwCoeff_one, hXD, and_self, ↓reduceIte, mul_zero,
    mul_one, zero_add] at hc
  exact eq_inv_of_mul_eq_one_right (Units.ext hc)

end DiagonalAutomorphisms

/-! ### 2. PBW total degree, domain property, and unit group -/

section TotDegAndDomain

section CommSemiringTotDeg

variable {k : Type*} [CommSemiring k]

/-- Total degree of an element of `QWeylAlgebra k q h s`, defined as the maximum of `i + j`
over the nonzero PBW coordinates of $X^i D^j$ (and `0` for `0`). -/
noncomputable def totDeg {q h : k} {s : ℕ} (u : QWeylAlgebra k q h s) : ℕ :=
  let c := (pbwLinearEquiv k q h s).symm u
  c.support.sup fun j ↦ (c.coeff j).support.sup fun i ↦ i + j

/-- Definitional unfolding of `QWeylAlgebra.totDeg`. -/
theorem totDeg_def {q h : k} {s : ℕ} (u : QWeylAlgebra k q h s) :
    totDeg u =
      ((pbwLinearEquiv k q h s).symm u).support.sup fun j ↦
        (((pbwLinearEquiv k q h s).symm u).coeff j).support.sup fun i ↦ i + j := by
  rfl

@[simp] theorem totDeg_zero (q h : k) (s : ℕ) : totDeg (0 : QWeylAlgebra k q h s) = 0 := by
  simp [totDeg_def]

/-- Every nonzero PBW coordinate index `(i, j)` of `u` satisfies `i + j ≤ totDeg u`. -/
theorem le_totDeg_of_pbwCoeff_ne_zero {q h : k} {s : ℕ} {u : QWeylAlgebra k q h s} {i j : ℕ}
    (hij : pbwCoeff u i j ≠ 0) : i + j ≤ totDeg u := by
  rw [pbwCoeff_def] at hij
  have hi : i ∈ (((pbwLinearEquiv k q h s).symm u).coeff j).support :=
    Polynomial.mem_support_iff.mpr hij
  have hcj : ((pbwLinearEquiv k q h s).symm u).coeff j ≠ 0 :=
    fun h0 ↦ hij (by rw [h0, Polynomial.coeff_zero])
  have hj : j ∈ ((pbwLinearEquiv k q h s).symm u).support :=
    Polynomial.mem_support_iff.mpr hcj
  exact le_trans (Finset.le_sup (f := fun r ↦ r + j) hi)
    (Finset.le_sup (f := fun b ↦ (((pbwLinearEquiv k q h s).symm u).coeff b).support.sup
      (fun r ↦ r + b)) hj)

private lemma totDeg_le_iff {q h : k} {s : ℕ} {u : QWeylAlgebra k q h s} {n : ℕ} :
    totDeg u ≤ n ↔ ∀ i j : ℕ, n < i + j → pbwCoeff u i j = 0 := by
  refine ⟨fun hle i j hlt ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra hne
    have := le_totDeg_of_pbwCoeff_ne_zero hne
    omega
  · rw [totDeg_def]
    refine Finset.sup_le fun j _ ↦ Finset.sup_le fun i hi ↦ ?_
    by_contra! hlt
    exact Polynomial.mem_support_iff.mp hi (by rw [← pbwCoeff_def]; exact h0 i j hlt)

@[simp] theorem totDeg_one (q h : k) (s : ℕ) : totDeg (1 : QWeylAlgebra k q h s) = 0 := by
  refine le_antisymm (totDeg_le_iff.mpr fun i j hij ↦ ?_) (Nat.zero_le _)
  rw [pbwCoeff_one]
  split_ifs with h00
  · omega
  · rfl

@[simp] theorem totDeg_X [Nontrivial k] (q h : k) (s : ℕ) : totDeg (X k q h s) = 1 := by
  refine le_antisymm (totDeg_le_iff.mpr fun i j hij ↦ ?_)
    (le_totDeg_of_pbwCoeff_ne_zero (i := 1) (j := 0) (by simp [pbwCoeff_X_apply]))
  rw [pbwCoeff_X_apply]
  split_ifs with h10
  · omega
  · rfl

@[simp] theorem totDeg_D [Nontrivial k] (q h : k) (s : ℕ) : totDeg (D k q h s) = 1 := by
  refine le_antisymm (totDeg_le_iff.mpr fun i j hij ↦ ?_)
    (le_totDeg_of_pbwCoeff_ne_zero (i := 0) (j := 1) (by simp [pbwCoeff_D_apply]))
  rw [pbwCoeff_D_apply]
  split_ifs with h01
  · omega
  · rfl

/-- An element of `QWeylAlgebra k q h s` has total degree `0` iff it is scalar. -/
theorem totDeg_eq_zero_iff {q h : k} {s : ℕ} (u : QWeylAlgebra k q h s) :
    totDeg u = 0 ↔ ∃ c : k, u = algebraMap k (QWeylAlgebra k q h s) c := by
  refine ⟨fun h0 ↦ ⟨pbwCoeff u 0 0, pbwCoeff_ext fun i j ↦ ?_⟩, ?_⟩
  · rw [pbwCoeff_algebraMap_apply]
    split_ifs with h00
    · rw [h00.1, h00.2]
    · exact totDeg_le_iff.mp h0.le i j (by omega)
  · rintro ⟨c, rfl⟩
    refine le_antisymm (totDeg_le_iff.mpr fun i j hij ↦ ?_) (Nat.zero_le _)
    rw [pbwCoeff_algebraMap_apply]
    split_ifs with h00
    · omega
    · rfl

private lemma pbwCoeff_D_pow_mul_X_pow {q h : k} {s : ℕ} (hs : s ≤ 1) (r j : ℕ) :
    (∀ a b : ℕ, r + j < a + b → pbwCoeff (D k q h s ^ j * X k q h s ^ r) a b = 0) ∧
      pbwCoeff (D k q h s ^ j * X k q h s ^ r) r j = q ^ (j * r) ∧
      (∀ a b : ℕ, a + b = r + j → (a, b) ≠ (r, j) →
        pbwCoeff (D k q h s ^ j * X k q h s ^ r) a b = 0) := by
  induction j with
  | zero =>
    refine ⟨fun a b hab ↦ ?_, ?_, fun a b _ hne ↦ ?_⟩
    · have : ¬ (a = r ∧ b = 0) := fun ⟨rfl, rfl⟩ ↦ by omega
      simpa [this] using pbwCoeff_X_pow_mul_D_pow (k := k) (q := q) (h := h) (s := s) r 0 a b
    · rw [pow_zero, one_mul, ← mul_one (X k q h s ^ r), ← pow_zero (D k q h s),
        pbwCoeff_X_pow_mul_D_pow]
      simp
    · have : ¬ (a = r ∧ b = 0) := fun ⟨ha, hb⟩ ↦ hne (Prod.ext ha hb)
      simpa [this] using pbwCoeff_X_pow_mul_D_pow (k := k) (q := q) (h := h) (s := s) r 0 a b
  | succ j ih =>
    obtain ⟨ih_gt, ih_lead, ih_ne⟩ := ih
    have hrw : D k q h s ^ (j + 1) * X k q h s ^ r =
        D k q h s * (D k q h s ^ j * X k q h s ^ r) := by
      rw [pow_succ', mul_assoc]
    have hlow : ∀ a b : ℕ, r + j + 1 ≤ a + b →
        (if s ≤ a then
          h * QAnalogue.qInt q (a - s + 1) * pbwCoeff (D k q h s ^ j * X k q h s ^ r) (a - s + 1) b
        else 0) = 0 := fun a b hab ↦ by
      split_ifs with hsa
      · rw [ih_gt (a - s + 1) b (by omega), mul_zero]
      · rfl
    refine ⟨fun a b hab ↦ ?_, ?_, fun a b hab hne ↦ ?_⟩
    · rw [hrw, pbwCoeff_D_mul, hlow a b (by omega), add_zero]
      rcases b with _ | b
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [ih_gt a b (by omega), mul_zero]
    · rw [hrw, pbwCoeff_D_mul, hlow r (j + 1) (by omega), add_zero]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        ih_lead]
      rw [Nat.add_mul, one_mul, pow_add, mul_comm (q ^ r)]
    · rw [hrw, pbwCoeff_D_mul, hlow a b (by omega), add_zero]
      rcases b with _ | b
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hne' : (a, b) ≠ (r, j) := fun h ↦ hne (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
        rw [ih_ne a b (by omega) hne', mul_zero]

private lemma pbwCoeff_monomial_mul_monomial {q h : k} {s : ℕ} (hs : s ≤ 1) (i j r l : ℕ) :
    (∀ a b : ℕ, (i + j) + (r + l) < a + b →
      pbwCoeff ((X k q h s ^ i * D k q h s ^ j) * (X k q h s ^ r * D k q h s ^ l)) a b = 0) ∧
    pbwCoeff ((X k q h s ^ i * D k q h s ^ j) * (X k q h s ^ r * D k q h s ^ l))
      (i + r) (j + l) = q ^ (j * r) ∧
    (∀ a b : ℕ, a + b = (i + j) + (r + l) → (a, b) ≠ (i + r, j + l) →
      pbwCoeff ((X k q h s ^ i * D k q h s ^ j) * (X k q h s ^ r * D k q h s ^ l)) a b = 0) := by
  have hassoc : (X k q h s ^ i * D k q h s ^ j) * (X k q h s ^ r * D k q h s ^ l) =
      (X k q h s ^ i * (D k q h s ^ j * X k q h s ^ r)) * D k q h s ^ l := by
    simp only [mul_assoc]
  obtain ⟨hgt, hlead, hne⟩ := pbwCoeff_D_pow_mul_X_pow (q := q) (h := h) hs r j
  have hshift : ∀ a b : ℕ, pbwCoeff ((X k q h s ^ i * (D k q h s ^ j * X k q h s ^ r)) *
      D k q h s ^ l) a b =
      if i ≤ a ∧ l ≤ b then pbwCoeff (D k q h s ^ j * X k q h s ^ r) (a - i) (b - l) else 0 := by
    intro a b
    by_cases ha : i ≤ a <;> by_cases hb : l ≤ b
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
      simp only [ha, hb, and_self, ↓reduceIte, Nat.add_sub_cancel, pbwCoeff_mul_D_pow_add,
        pbwCoeff_X_pow_mul_add]
    · have hblt : b < l := Nat.lt_of_not_le hb
      have hnot : ¬ (i ≤ a ∧ l ≤ b) := fun h ↦ hb h.2
      simp only [hnot, ↓reduceIte, pbwCoeff_mul_D_pow_of_lt _ a hblt]
    · have halt : a < i := Nat.lt_of_not_le ha
      have hnot : ¬ (i ≤ a ∧ l ≤ b) := fun h ↦ ha h.1
      simp only [hnot, ↓reduceIte]
      rcases lt_or_ge b l with hblt | hble
      · exact pbwCoeff_mul_D_pow_of_lt _ a hblt
      · obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hble
        rw [pbwCoeff_mul_D_pow_add, pbwCoeff_X_pow_mul_of_lt _ halt b']
    · have hblt : b < l := Nat.lt_of_not_le hb
      have hnot : ¬ (i ≤ a ∧ l ≤ b) := fun h ↦ hb h.2
      simp only [hnot, ↓reduceIte, pbwCoeff_mul_D_pow_of_lt _ a hblt]
  refine ⟨fun a b hab ↦ ?_, ?_, fun a b hab hneq ↦ ?_⟩
  · rw [hassoc, hshift]
    split_ifs with hle
    · exact hgt _ _ (by omega)
    · rfl
  · rw [hassoc, hshift]
    simp only [Nat.le_add_right i r, Nat.le_add_left l j, and_self, ↓reduceIte,
      Nat.add_sub_cancel_left, Nat.add_sub_cancel, hlead]
  · rw [hassoc, hshift]
    split_ifs with hle
    · have hp : (a - i, b - l) ≠ (r, j) := fun hpq ↦
        hneq (Prod.ext (by have := congrArg Prod.fst hpq; omega)
          (by have := congrArg Prod.snd hpq; omega))
      exact hne _ _ (by omega) hp
    · rfl

private lemma pbwCoeff_mul_eq_sum {q h : k} {s : ℕ} (u v : QWeylAlgebra k q h s) (a b : ℕ) :
    pbwCoeff (u * v) a b =
      ∑ j ∈ ((pbwLinearEquiv k q h s).symm u).support,
        ∑ i ∈ (((pbwLinearEquiv k q h s).symm u).coeff j).support,
          ∑ l ∈ ((pbwLinearEquiv k q h s).symm v).support,
            ∑ r ∈ (((pbwLinearEquiv k q h s).symm v).coeff l).support,
              pbwCoeff u i j * pbwCoeff v r l *
                pbwCoeff ((X k q h s ^ i * D k q h s ^ j) *
                  (X k q h s ^ r * D k q h s ^ l)) a b := by
  conv_lhs => rw [eq_sum_pbwCoeff u, eq_sum_pbwCoeff v]
  rw [Finset.sum_mul, pbwCoeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul, pbwCoeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, pbwCoeff_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum, pbwCoeff_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_mul_smul_comm, pbwCoeff_smul, mul_assoc]

/-- Subadditivity of `totDeg` under multiplication in `QWeylAlgebra k q h s` when `s ≤ 1`. -/
theorem totDeg_mul_le_of_le_one {q h : k} {s : ℕ} (hs : s ≤ 1) (u v : QWeylAlgebra k q h s) :
    totDeg (u * v) ≤ totDeg u + totDeg v := by
  refine totDeg_le_iff.mpr fun a b hab ↦ ?_
  rw [pbwCoeff_mul_eq_sum]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i hi ↦
    Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun r hr ↦ ?_
  have hui : pbwCoeff u i j ≠ 0 := by rw [pbwCoeff_def]; exact Polynomial.mem_support_iff.mp hi
  have hvr : pbwCoeff v r l ≠ 0 := by rw [pbwCoeff_def]; exact Polynomial.mem_support_iff.mp hr
  have hle_u := le_totDeg_of_pbwCoeff_ne_zero hui
  have hle_v := le_totDeg_of_pbwCoeff_ne_zero hvr
  rw [(pbwCoeff_monomial_mul_monomial hs i j r l).1 a b (by omega), mul_zero]

private lemma exists_grlex_max {q h : k} {s : ℕ} {u : QWeylAlgebra k q h s} (hu : u ≠ 0) :
    ∃ i₀ j₀ : ℕ, i₀ + j₀ = totDeg u ∧ pbwCoeff u i₀ j₀ ≠ 0 ∧
      ∀ i j : ℕ, pbwCoeff u i j ≠ 0 → i + j ≤ i₀ + j₀ ∧ (i + j = i₀ + j₀ → j ≤ j₀) := by
  classical
  let c := (pbwLinearEquiv k q h s).symm u
  let S : Finset (ℕ × ℕ) := c.support.biUnion fun j ↦ (c.coeff j).support.image fun i ↦ (i, j)
  have hS_mem : ∀ p : ℕ × ℕ, p ∈ S ↔ pbwCoeff u p.1 p.2 ≠ 0 := fun ⟨i, j⟩ ↦ by
    simp only [S, Finset.mem_biUnion, Finset.mem_image, Polynomial.mem_support_iff, Prod.mk.injEq,
      pbwCoeff_def, c]
    refine ⟨?_, fun h ↦ ⟨j, fun h0 ↦ h (by rw [h0, Polynomial.coeff_zero]), i, h, rfl, rfl⟩⟩
    rintro ⟨j', _, i', hi', rfl, rfl⟩; exact hi'
  have hS : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    apply hu
    refine pbwCoeff_ext fun i j ↦ ?_
    by_contra hne
    rw [pbwCoeff_zero] at hne
    have hm : (i, j) ∈ S := (hS_mem (i, j)).mpr hne
    simp [h0] at hm
  obtain ⟨p₁, hp₁S, hp₁deg⟩ := Finset.exists_mem_eq_sup S hS fun p ↦ p.1 + p.2
  have hsup_eq : S.sup (fun p ↦ p.1 + p.2) = totDeg u := by
    refine le_antisymm (Finset.sup_le fun p hp ↦
      le_totDeg_of_pbwCoeff_ne_zero ((hS_mem p).mp hp)) (totDeg_le_iff.mpr fun i j hlt ↦ ?_)
    by_contra hne
    have hle := Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 + p.2) ((hS_mem (i, j)).mpr hne)
    dsimp only at hle
    omega
  let S' := S.filter fun p ↦ p.1 + p.2 = totDeg u
  have hS' : S'.Nonempty := ⟨p₁, Finset.mem_filter.mpr ⟨hp₁S, by rw [← hp₁deg, hsup_eq]⟩⟩
  obtain ⟨⟨i₀, j₀⟩, hp₀S', hp₀max⟩ := Finset.exists_max_image S' Prod.snd hS'
  rcases Finset.mem_filter.mp hp₀S' with ⟨hp₀S, hp₀deg⟩
  refine ⟨i₀, j₀, hp₀deg, (hS_mem (i₀, j₀)).mp hp₀S, fun i j hij ↦ ?_⟩
  have hle := le_totDeg_of_pbwCoeff_ne_zero hij
  refine ⟨hp₀deg ▸ hle, fun heq ↦ ?_⟩
  exact hp₀max (i, j) (Finset.mem_filter.mpr ⟨(hS_mem (i, j)).mpr hij, heq.trans hp₀deg⟩)

end CommSemiringTotDeg

section DomainTotDeg

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
private lemma exists_leading_coeff_mul_of_le_one {q h : R} {s : ℕ} (hs : s ≤ 1)
    {u v : QWeylAlgebra R q h s} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ i₀ j₀ r₀ l₀ : ℕ,
      i₀ + j₀ = totDeg u ∧
      r₀ + l₀ = totDeg v ∧
      pbwCoeff u i₀ j₀ ≠ 0 ∧
      pbwCoeff v r₀ l₀ ≠ 0 ∧
      pbwCoeff (u * v) (i₀ + r₀) (j₀ + l₀) =
        pbwCoeff u i₀ j₀ * pbwCoeff v r₀ l₀ * q ^ (j₀ * r₀) := by
  classical
  obtain ⟨i₀, j₀, hi₀j₀, hu₀, hmax_u⟩ := exists_grlex_max hu
  obtain ⟨r₀, l₀, hr₀l₀, hv₀, hmax_v⟩ := exists_grlex_max hv
  have hcu_j₀ : j₀ ∈ ((pbwLinearEquiv R q h s).symm u).support :=
    Polynomial.mem_support_iff.mpr fun h0 ↦ hu₀ (by rw [pbwCoeff_def, h0, Polynomial.coeff_zero])
  have hcu_i₀ : i₀ ∈ (((pbwLinearEquiv R q h s).symm u).coeff j₀).support :=
    Polynomial.mem_support_iff.mpr (by rw [← pbwCoeff_def]; exact hu₀)
  have hcv_l₀ : l₀ ∈ ((pbwLinearEquiv R q h s).symm v).support :=
    Polynomial.mem_support_iff.mpr fun h0 ↦ hv₀ (by rw [pbwCoeff_def, h0, Polynomial.coeff_zero])
  have hcv_r₀ : r₀ ∈ (((pbwLinearEquiv R q h s).symm v).coeff l₀).support :=
    Polynomial.mem_support_iff.mpr (by rw [← pbwCoeff_def]; exact hv₀)
  refine ⟨i₀, j₀, r₀, l₀, hi₀j₀, hr₀l₀, hu₀, hv₀, ?_⟩
  rw [pbwCoeff_mul_eq_sum]
  have hvan : ∀ j i l r : ℕ,
      j ∈ ((pbwLinearEquiv R q h s).symm u).support →
      i ∈ (((pbwLinearEquiv R q h s).symm u).coeff j).support →
      l ∈ ((pbwLinearEquiv R q h s).symm v).support →
      r ∈ (((pbwLinearEquiv R q h s).symm v).coeff l).support →
      (j ≠ j₀ ∨ i ≠ i₀ ∨ l ≠ l₀ ∨ r ≠ r₀) →
      pbwCoeff ((X R q h s ^ i * D R q h s ^ j) * (X R q h s ^ r * D R q h s ^ l))
        (i₀ + r₀) (j₀ + l₀) = 0 := by
    intro j i l r _ hi _ hr hneq
    have hui : pbwCoeff u i j ≠ 0 := by rw [pbwCoeff_def]; exact Polynomial.mem_support_iff.mp hi
    have hvr : pbwCoeff v r l ≠ 0 := by rw [pbwCoeff_def]; exact Polynomial.mem_support_iff.mp hr
    have hu_le := hmax_u i j hui
    have hv_le := hmax_v r l hvr
    rcases lt_or_eq_of_le (Nat.add_le_add hu_le.1 hv_le.1) with hlt | heq
    · exact (pbwCoeff_monomial_mul_monomial hs i j r l).1 (i₀ + r₀) (j₀ + l₀) (by omega)
    · have hij_eq : i + j = i₀ + j₀ := by omega
      have hrl_eq : r + l = r₀ + l₀ := by omega
      have hj_le : j ≤ j₀ := hu_le.2 hij_eq
      have hl_le : l ≤ l₀ := hv_le.2 hrl_eq
      refine (pbwCoeff_monomial_mul_monomial hs i j r l).2.2 (i₀ + r₀) (j₀ + l₀) (by omega) ?_
      intro hp
      rcases Prod.mk.inj hp with ⟨hir, _⟩
      have hj_eq : j = j₀ := by omega
      have hl_eq : l = l₀ := by omega
      have hi_eq : i = i₀ := by omega
      have hr_eq : r = r₀ := by omega
      rcases hneq with h1 | h2 | h3 | h4 <;> contradiction
  rw [Finset.sum_eq_single j₀]
  · rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single l₀]
      · rw [Finset.sum_eq_single r₀]
        · rw [(pbwCoeff_monomial_mul_monomial hs i₀ j₀ r₀ l₀).2.1]
        · intro r hr hne
          rw [hvan j₀ i₀ l₀ r hcu_j₀ hcu_i₀ hcv_l₀ hr (Or.inr (Or.inr (Or.inr hne))), mul_zero]
        · intro hr; exact absurd hcv_r₀ hr
      · intro l hl hne
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [hvan j₀ i₀ l r hcu_j₀ hcu_i₀ hl hr (Or.inr (Or.inr (Or.inl hne))), mul_zero]
      · intro hl; exact absurd hcv_l₀ hl
    · intro i hi hne
      refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun r hr ↦ ?_
      rw [hvan j₀ i l r hcu_j₀ hi hl hr (Or.inr (Or.inl hne)), mul_zero]
    · intro hi; exact absurd hcu_i₀ hi
  · intro j hj hne
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun l hl ↦
      Finset.sum_eq_zero fun r hr ↦ ?_
    rw [hvan j i l r hj hi hl hr (Or.inl hne), mul_zero]
  · intro hj; exact absurd hcu_j₀ hj

/-- Over an integral domain `R` with `q ≠ 0` and `s ≤ 1`, `QWeylAlgebra R q h s` has no zero
divisors. -/
theorem noZeroDivisors_of_le_one {q h : R} {s : ℕ} (hq : q ≠ 0) (hs : s ≤ 1) :
    NoZeroDivisors (QWeylAlgebra R q h s) where
  eq_zero_or_eq_zero_of_mul_eq_zero {u v} huv := by
    by_contra hpair
    push Not at hpair
    obtain ⟨i₀, j₀, r₀, l₀, _, _, hu₀, hv₀, hlead⟩ :=
      exists_leading_coeff_mul_of_le_one hs hpair.1 hpair.2
    have hz : pbwCoeff (u * v) (i₀ + r₀) (j₀ + l₀) = 0 := by rw [huv, pbwCoeff_zero]
    rw [hz] at hlead
    exact mul_ne_zero (mul_ne_zero hu₀ hv₀) (pow_ne_zero _ hq) hlead.symm

/-- Over an integral domain `R` with `q ≠ 0` and `s ≤ 1`, `QWeylAlgebra R q h s` is a domain. -/
theorem isDomain_of_le_one {q h : R} {s : ℕ} (hq : q ≠ 0) (hs : s ≤ 1) :
    IsDomain (QWeylAlgebra R q h s) :=
  let _ : NoZeroDivisors (QWeylAlgebra R q h s) := noZeroDivisors_of_le_one hq hs
  NoZeroDivisors.to_isDomain _

/-- Additivity of `totDeg` for nonzero elements of `QWeylAlgebra R q h s` when `q ≠ 0` and
`s ≤ 1`. -/
theorem totDeg_mul_of_le_one {q h : R} {s : ℕ} (hq : q ≠ 0) (hs : s ≤ 1)
    {u v : QWeylAlgebra R q h s} (hu : u ≠ 0) (hv : v ≠ 0) :
    totDeg (u * v) = totDeg u + totDeg v := by
  refine le_antisymm (totDeg_mul_le_of_le_one hs u v) ?_
  obtain ⟨i₀, j₀, r₀, l₀, hi₀j₀, hr₀l₀, hu₀, hv₀, hlead⟩ :=
    exists_leading_coeff_mul_of_le_one hs hu hv
  have hne : pbwCoeff (u * v) (i₀ + r₀) (j₀ + l₀) ≠ 0 := by
    rw [hlead]
    exact mul_ne_zero (mul_ne_zero hu₀ hv₀) (pow_ne_zero _ hq)
  have hle := le_totDeg_of_pbwCoeff_ne_zero hne
  omega

/-- Over an integral domain `R` with `q ≠ 0` and `s ≤ 1`, the units of `QWeylAlgebra R q h s` are
precisely the scalar units. -/
theorem isUnit_iff_of_le_one {q h : R} {s : ℕ} (hq : q ≠ 0) (hs : s ≤ 1)
    (u : QWeylAlgebra R q h s) :
    IsUnit u ↔ ∃ c : Rˣ, u = algebraMap R (QWeylAlgebra R q h s) (c : R) := by
  refine ⟨?_, fun ⟨c, hc⟩ ↦ hc ▸ c.isUnit.map (algebraMap R (QWeylAlgebra R q h s))⟩
  rintro ⟨w, rfl⟩
  have hw : (w : QWeylAlgebra R q h s) ≠ 0 := fun h0 ↦
    one_ne_zero (by simpa [h0] using w.mul_inv : (1 : QWeylAlgebra R q h s) = 0)
  have hwinv : ((w⁻¹ : (QWeylAlgebra R q h s)ˣ) : QWeylAlgebra R q h s) ≠ 0 := fun h0 ↦
    one_ne_zero (by simpa [h0] using w.inv_mul : (1 : QWeylAlgebra R q h s) = 0)
  have hdeg : totDeg (w : QWeylAlgebra R q h s) +
      totDeg ((w⁻¹ : (QWeylAlgebra R q h s)ˣ) : QWeylAlgebra R q h s) = 0 := by
    rw [← totDeg_mul_of_le_one hq hs hw hwinv, Units.mul_inv, totDeg_one]
  have hdw : totDeg (w : QWeylAlgebra R q h s) = 0 := by omega
  have hdinv : totDeg ((w⁻¹ : (QWeylAlgebra R q h s)ˣ) : QWeylAlgebra R q h s) = 0 := by omega
  obtain ⟨c, hc⟩ := (totDeg_eq_zero_iff _).mp hdw
  obtain ⟨d, hd⟩ := (totDeg_eq_zero_iff _).mp hdinv
  have hcd : c * d = 1 := by
    have hmul : algebraMap R (QWeylAlgebra R q h s) (c * d) = 1 := by
      rw [map_mul, ← hc, ← hd, Units.mul_inv]
    have h00 := congrArg (fun z ↦ pbwCoeff z 0 0) hmul
    rw [pbwCoeff_algebraMap_apply, pbwCoeff_one] at h00
    simpa using h00
  exact ⟨⟨c, d, hcd, mul_comm c d ▸ hcd⟩, hc⟩

end DomainTotDeg

end TotDegAndDomain

/-! ### 3. Automorphism classification away from `q ^ 2 = 1` -/

section Classification

private lemma pbwCoeff_neg {R : Type*} [CommRing R] {q h : R} {s : ℕ}
    (u : QWeylAlgebra R q h s) (i j : ℕ) : pbwCoeff (-u) i j = -pbwCoeff u i j := by
  rw [← neg_one_smul R u, pbwCoeff_smul, neg_one_mul]

private lemma pbwCoeff_sub {R : Type*} [CommRing R] {q h : R} {s : ℕ}
    (u v : QWeylAlgebra R q h s) (i j : ℕ) :
    pbwCoeff (u - v) i j = pbwCoeff u i j - pbwCoeff v i j := by
  rw [sub_eq_add_neg, pbwCoeff_add, pbwCoeff_neg, ← sub_eq_add_neg]

variable (R : Type*) [CommRing R]

/-- The canonical commutator normal element `D * X - X * D` in `QWeylAlgebra R q 1 0`. -/
def normalCommutator (q : R) : QWeylAlgebra R q 1 0 :=
  D R q 1 0 * X R q 1 0 - X R q 1 0 * D R q 1 0

/-- Definitional unfolding of `QWeylAlgebra.normalCommutator`. -/
theorem normalCommutator_def (q : R) :
    normalCommutator R q = D R q 1 0 * X R q 1 0 - X R q 1 0 * D R q 1 0 := by
  rfl

variable {R}

/-- Explicit PBW formula `normalCommutator R q = (q - 1) • (X * D) + 1`. -/
theorem normalCommutator_eq (q : R) :
    normalCommutator R q = (q - 1) • (X R q 1 0 * D R q 1 0) + 1 := by
  rw [normalCommutator_def, D_mul_X, pow_zero, one_smul, sub_smul, one_smul]
  abel

private lemma normalCommutator_mul_X (q : R) :
    normalCommutator R q * X R q 1 0 = q • (X R q 1 0 * normalCommutator R q) := by
  rw [normalCommutator_eq, add_mul, one_mul, smul_mul_assoc, mul_assoc, D_mul_X, pow_zero,
    one_smul, mul_add, mul_smul_comm, smul_add, smul_smul, mul_one]
  rw [mul_add, mul_one, mul_smul_comm, smul_add, smul_smul, mul_comm q (q - 1)]
  rw [add_assoc, show (q - 1) • X R q 1 0 + X R q 1 0 = q • X R q 1 0 by
    nth_rw 2 [← one_smul R (X R q 1 0)]
    rw [← add_smul, sub_add_cancel]]

section FieldClassification

variable {K : Type*} [Field K]

private noncomputable def abLaurentHom {q : K} (hq1 : q ≠ 1) :
    QWeylAlgebra K q 1 0 →ₐ[K] LaurentPolynomial K :=
  let d₀ : LaurentPolynomial K := LaurentPolynomial.C (1 - q)⁻¹ * LaurentPolynomial.T (-1)
  lift K q 1 0 ⟨(LaurentPolynomial.T 1, d₀), by
    dsimp only [d₀]
    rw [isQWeylPair_iff, pow_zero, one_smul, Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap]
    rw [mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, mul_one,
      mul_left_comm (LaurentPolynomial.T 1), ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, mul_one,
      ← map_one (LaurentPolynomial.C : K →+* LaurentPolynomial K),
      ← map_mul, ← map_add]
    congr 1
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    calc (1 - q)⁻¹ = (q + (1 - q)) * (1 - q)⁻¹ := by rw [add_sub_cancel, one_mul]
      _ = q * (1 - q)⁻¹ + 1 := by rw [add_mul, mul_inv_cancel₀ h1q]⟩

private lemma abLaurentHom_X {q : K} (hq1 : q ≠ 1) :
    abLaurentHom hq1 (X K q 1 0) = LaurentPolynomial.T 1 :=
  lift_X _

private lemma abLaurentHom_D {q : K} (hq1 : q ≠ 1) :
    abLaurentHom hq1 (D K q 1 0) = LaurentPolynomial.C (1 - q)⁻¹ * LaurentPolynomial.T (-1) :=
  lift_D _

private lemma abLaurentHom_normalCommutator {q : K} (hq1 : q ≠ 1) :
    abLaurentHom hq1 (normalCommutator K q) = 0 := by
  rw [normalCommutator_def, map_sub, map_mul, map_mul, mul_comm, sub_self]

private noncomputable def laurentBasisElem (q : K) (k : ℤ) : QWeylAlgebra K q 1 0 :=
  if 0 ≤ k then X K q 1 0 ^ k.toNat else (1 - q) ^ (-k).toNat • D K q 1 0 ^ (-k).toNat

private lemma abLaurentHom_laurentBasisElem {q : K} (hq1 : q ≠ 1) (k : ℤ) :
    abLaurentHom hq1 (laurentBasisElem q k) = LaurentPolynomial.T k := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  unfold laurentBasisElem
  split_ifs with hk
  · rw [map_pow, abLaurentHom_X, LaurentPolynomial.T_pow, mul_one, Int.toNat_of_nonneg hk]
  · rw [map_smul, map_pow, abLaurentHom_D, mul_pow, ← map_pow, LaurentPolynomial.T_pow,
      LaurentPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_pow, mul_inv_cancel₀
      (pow_ne_zero _ h1q), map_one, one_mul]
    congr 1
    omega

private lemma X_pow_mul_normalCommutator {q : K} (hq0 : q ≠ 0) (i : ℕ) :
    X K q 1 0 ^ i * normalCommutator K q =
      (q⁻¹ ^ i) • (normalCommutator K q * X K q 1 0 ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : X K q 1 0 * normalCommutator K q = q⁻¹ • (normalCommutator K q * X K q 1 0) := by
      rw [normalCommutator_mul_X, smul_smul, inv_mul_cancel₀ hq0, one_smul]
    rw [pow_succ, mul_assoc, h1, mul_smul_comm, ← mul_assoc (X K q 1 0 ^ i), ih, smul_mul_assoc,
      smul_smul, ← pow_succ', mul_assoc]

private lemma exists_normalCommutator_mul_pbwMonomial {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (m i j : ℕ) (hm : min i j ≤ m) :
    ∃ (v : QWeylAlgebra K q 1 0) (c : K),
      X K q 1 0 ^ i * D K q 1 0 ^ j =
        normalCommutator K q * v + c • laurentBasisElem q ((i : ℤ) - j) := by
  induction m generalizing i j with
  | zero =>
    have hmin : min i j = 0 := Nat.le_zero.mp hm
    rcases Nat.min_eq_zero_iff.mp hmin with rfl | rfl
    · refine ⟨0, (1 - q)⁻¹ ^ j, ?_⟩
      rw [mul_zero, zero_add, pow_zero, one_mul, laurentBasisElem]
      rcases j with _ | j
      · simp
      · have hneg : ¬ (0 ≤ ((0 : ℕ) : ℤ) - ↑(j + 1)) := by omega
        simp only [hneg, ↓reduceIte, smul_smul,
          show (-(((0 : ℕ) : ℤ) - ↑(j + 1))).toNat = j + 1 by omega, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hq1.symm)), one_smul]
    · refine ⟨0, 1, ?_⟩
      have hpos : (0 : ℤ) ≤ (i : ℤ) - (0 : ℕ) := by omega
      rw [mul_zero, zero_add, pow_zero, mul_one, laurentBasisElem]
      simp only [hpos, ↓reduceIte, one_smul]
      simp
  | succ m ih =>
    rcases i with _ | i
    · exact ih 0 j (by simp)
    · rcases j with _ | j
      · exact ih (i + 1) 0 (by simp)
      · obtain ⟨v', c', hv'⟩ := ih i j (by omega)
        have hqsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
        have hXD : X K q 1 0 * D K q 1 0 =
            (q - 1)⁻¹ • (normalCommutator K q - 1) := by
          rw [normalCommutator_eq, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hqsub,
            one_smul]
        have hXΩD : X K q 1 0 ^ i * (normalCommutator K q - 1) * D K q 1 0 ^ j =
            normalCommutator K q * (q⁻¹ ^ i • (X K q 1 0 ^ i * D K q 1 0 ^ j)) -
              X K q 1 0 ^ i * D K q 1 0 ^ j := by
          rw [mul_sub, mul_one, sub_mul, X_pow_mul_normalCommutator hq0, smul_mul_assoc,
            mul_smul_comm, mul_assoc]
        refine ⟨(q - 1)⁻¹ • (q⁻¹ ^ i • (X K q 1 0 ^ i * D K q 1 0 ^ j)) - (q - 1)⁻¹ • v',
          -(q - 1)⁻¹ * c', ?_⟩
        calc
          X K q 1 0 ^ (i + 1) * D K q 1 0 ^ (j + 1)
            = (X K q 1 0 ^ i * X K q 1 0) * (D K q 1 0 * D K q 1 0 ^ j) := by
              rw [pow_succ, pow_succ']
          _ = X K q 1 0 ^ i * (X K q 1 0 * D K q 1 0) * D K q 1 0 ^ j := by simp only [mul_assoc]
          _ = (q - 1)⁻¹ • (X K q 1 0 ^ i * (normalCommutator K q - 1) * D K q 1 0 ^ j) := by
              rw [hXD, mul_smul_comm, smul_mul_assoc]
          _ = (q - 1)⁻¹ • (normalCommutator K q * (q⁻¹ ^ i • (X K q 1 0 ^ i * D K q 1 0 ^ j)) -
                (normalCommutator K q * v' + c' • laurentBasisElem q ((i : ℤ) - j))) := by
              rw [hXΩD, hv']
          _ = normalCommutator K q *
                ((q - 1)⁻¹ • (q⁻¹ ^ i • (X K q 1 0 ^ i * D K q 1 0 ^ j)) - (q - 1)⁻¹ • v') +
                (-(q - 1)⁻¹ * c') • laurentBasisElem q (((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) := by
              have hexp : (((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ)) = (i : ℤ) - j := by omega
              rw [hexp]
              simp only [smul_sub, smul_add, mul_sub, mul_smul_comm, smul_smul, neg_smul, neg_mul]
              abel

private lemma mem_leftIdeal_normalCommutator_of_abLaurentHom_eq_zero {q : K} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) {u : QWeylAlgebra K q 1 0} (hu : abLaurentHom hq1 u = 0) :
    ∃ v : QWeylAlgebra K q 1 0, u = normalCommutator K q * v := by
  classical
  let c := (pbwLinearEquiv K q 1 0).symm u
  let decomp (i j : ℕ) : QWeylAlgebra K q 1 0 × K :=
    let p := exists_normalCommutator_mul_pbwMonomial hq0 hq1 (min i j) i j le_rfl
    (p.choose, p.choose_spec.choose)
  have hdecomp (i j : ℕ) : X K q 1 0 ^ i * D K q 1 0 ^ j =
      normalCommutator K q * (decomp i j).1 +
        (decomp i j).2 • laurentBasisElem q ((i : ℤ) - j) :=
    (exists_normalCommutator_mul_pbwMonomial hq0 hq1 (min i j) i j le_rfl).choose_spec.choose_spec
  let v : QWeylAlgebra K q 1 0 :=
    ∑ j ∈ c.support, ∑ i ∈ (c.coeff j).support, pbwCoeff u i j • (decomp i j).1
  let f : ℤ →₀ K :=
    ∑ j ∈ c.support, ∑ i ∈ (c.coeff j).support,
      Finsupp.single ((i : ℤ) - j) (pbwCoeff u i j * (decomp i j).2)
  have hu_eq : u = normalCommutator K q * v + f.sum (fun k r ↦ r • laurentBasisElem q k) := by
    conv_lhs => rw [eq_sum_pbwCoeff u]
    have hsum_Ω : normalCommutator K q * v =
        ∑ j ∈ c.support, ∑ i ∈ (c.coeff j).support,
          normalCommutator K q * (pbwCoeff u i j • (decomp i j).1) := by
      simp only [v, Finset.mul_sum]
    have hlin : (f.sum fun k r ↦ r • laurentBasisElem q k) =
        ∑ j ∈ c.support, ∑ i ∈ (c.coeff j).support,
          (pbwCoeff u i j * (decomp i j).2) • laurentBasisElem q ((i : ℤ) - j) := by
      let L : (ℤ →₀ K) →+ QWeylAlgebra K q 1 0 :=
        { toFun := fun g ↦ g.sum fun k r ↦ r • laurentBasisElem q k
          map_zero' := by simp
          map_add' := fun g₁ g₂ ↦ Finsupp.sum_add_index (fun _ _ ↦ zero_smul _ _)
            (fun _ _ _ _ ↦ add_smul _ _ _) }
      change L f = _
      simp only [f, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      change Finsupp.sum (Finsupp.single ((i : ℤ) - j) (pbwCoeff u i j * (decomp i j).2))
        (fun k r ↦ r • laurentBasisElem q k) = _
      exact Finsupp.sum_single_index (zero_smul K _)
    rw [hsum_Ω, hlin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdecomp i j, smul_add, mul_smul_comm, smul_smul]
  have hf_zero : f = 0 := by
    ext k
    have hmap := congrArg (fun p : LaurentPolynomial K ↦ p.coeff k)
      (by rw [← hu, hu_eq, map_add, map_mul, abLaurentHom_normalCommutator hq1, zero_mul,
        zero_add] : abLaurentHom hq1 (f.sum fun m r ↦ r • laurentBasisElem q m) = 0)
    have hcoeff_sum : (abLaurentHom hq1 (f.sum fun m r ↦ r • laurentBasisElem q m)).coeff k =
        f k := by
      change (abLaurentHom hq1 (∑ m ∈ f.support, f m • laurentBasisElem q m)).coeff k = f k
      simp only [map_sum, map_smul, abLaurentHom_laurentBasisElem hq1,
        LaurentPolynomial.smul_eq_C_mul]
      have hlin_coeff : ∀ g : Finset ℤ, ∀ hfn : ℤ → LaurentPolynomial K,
          (∑ m ∈ g, hfn m).coeff k = ∑ m ∈ g, (hfn m).coeff k := fun g hfn ↦ by
        rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [hlin_coeff]
      simp only [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_ite_eq']
      split_ifs with hk
      · rfl
      · exact (Finsupp.notMem_support_iff.mp hk).symm
    simpa [hcoeff_sum] using hmap
  refine ⟨v, ?_⟩
  rw [hu_eq, hf_zero, Finsupp.sum_zero_index, add_zero]

private lemma normalCommutator_ne_zero {q : K} (hq1 : q ≠ 1) :
    normalCommutator K q ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hq1 <| by
  have hc := congrArg (fun u ↦ pbwCoeff u 1 1) h0
  rw [normalCommutator_eq, pbwCoeff_add, pbwCoeff_smul, pbwCoeff_one, pbwCoeff_zero] at hc
  have h11 : pbwCoeff (X K q 1 0 * D K q 1 0) 1 1 = 1 := by
    simpa using pbwCoeff_X_pow_mul_D_pow (k := K) (q := q) (h := 1) (s := 0) 1 1 1 1
  simpa [h11] using hc

private lemma one_le_totDeg_of_aut {q : K} (ρ : QWeylAlgebra K q 1 0 ≃ₐ[K] QWeylAlgebra K q 1 0)
    {w : QWeylAlgebra K q 1 0} (hw : totDeg w = 1) : 1 ≤ totDeg (ρ w) := by
  by_contra hlt
  obtain ⟨c, hc⟩ := (totDeg_eq_zero_iff (ρ w)).mp (by omega)
  have hw0 : totDeg w = 0 := (totDeg_eq_zero_iff w).mpr
    ⟨c, ρ.injective (by rw [hc, ρ.commutes])⟩
  omega

/-- **Alev–Dumas / Suárez-Alvarez–Vivas Theorem B**: over a field `K` with `q ≠ 0` and
`q ^ 2 ≠ 1`, every `K`-algebra automorphism of `QWeylAlgebra K q 1 0` is diagonal. -/
theorem aut_eq_diag_of_sq_ne_one {q : K} (hq0 : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (ρ : QWeylAlgebra K q 1 0 ≃ₐ[K] QWeylAlgebra K q 1 0) :
    ∃ μ : Kˣ, ρ = diagAlgEquiv K q μ := by
  have hq1 : q ≠ 1 := fun h1 ↦ hq2 (by simp [h1])
  have hqsub1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hρΩ0 : abLaurentHom hq1 (ρ (normalCommutator K q)) = 0 := by
    rw [normalCommutator_def, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul,
      mul_comm ((abLaurentHom hq1) (ρ (D K q 1 0))), sub_self]
  have hρsΩ0 : abLaurentHom hq1 (ρ.symm (normalCommutator K q)) = 0 := by
    rw [normalCommutator_def, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul,
      mul_comm ((abLaurentHom hq1) (ρ.symm (D K q 1 0))), sub_self]
  obtain ⟨v, hv⟩ := mem_leftIdeal_normalCommutator_of_abLaurentHom_eq_zero hq0 hq1 hρΩ0
  obtain ⟨w, hw⟩ := mem_leftIdeal_normalCommutator_of_abLaurentHom_eq_zero hq0 hq1 hρsΩ0
  have hΩ_eq : normalCommutator K q * 1 = normalCommutator K q * (v * ρ w) := by
    calc normalCommutator K q * 1 = ρ (ρ.symm (normalCommutator K q)) := by simp
      _ = ρ (normalCommutator K q * w) := by rw [hw]
      _ = (normalCommutator K q * v) * ρ w := by rw [map_mul, hv]
      _ = normalCommutator K q * (v * ρ w) := by rw [mul_assoc]
  have _ : IsDomain (QWeylAlgebra K q 1 0) := isDomain_of_le_one hq0 (Nat.zero_le 1)
  have hprod1 : v * ρ w = 1 := mul_left_cancel₀ (normalCommutator_ne_zero hq1) hΩ_eq.symm
  have hρw_ne : ρ w ≠ 0 := fun h0 ↦
    one_ne_zero (α := QWeylAlgebra K q 1 0) (by simpa [h0] using hprod1.symm)
  have hprod2 : ρ w * v = 1 := sub_eq_zero.mp <| (mul_eq_zero.mp <| by
    rw [sub_mul, one_mul, mul_assoc, hprod1, mul_one, sub_self]).resolve_right hρw_ne
  have hv_unit : IsUnit v := ⟨⟨v, ρ w, hprod1, hprod2⟩, rfl⟩
  obtain ⟨α, rfl⟩ := (isUnit_iff_of_le_one hq0 (Nat.zero_le 1) v).mp hv_unit
  rw [← Algebra.commutes, ← Algebra.smul_def] at hv
  have hρXD : (q - 1) • (ρ (X K q 1 0) * ρ (D K q 1 0)) =
      (α : K) • normalCommutator K q - 1 := by
    calc (q - 1) • (ρ (X K q 1 0) * ρ (D K q 1 0))
        = ρ ((q - 1) • (X K q 1 0 * D K q 1 0) + 1) - 1 := by
          rw [map_add, map_smul, map_mul, map_one, add_sub_cancel_right]
      _ = (α : K) • normalCommutator K q - 1 := by rw [← normalCommutator_eq, hv]
  have hdeg_prod : totDeg (ρ (X K q 1 0) * ρ (D K q 1 0)) = 2 := by
    have hle : totDeg ((q - 1) • (ρ (X K q 1 0) * ρ (D K q 1 0))) ≤ 2 := by
      rw [hρXD, normalCommutator_eq, smul_add, smul_smul]
      refine totDeg_le_iff.mpr fun i j hij ↦ ?_
      rw [pbwCoeff_sub, pbwCoeff_add, pbwCoeff_smul, pbwCoeff_smul, pbwCoeff_one]
      have h11 : pbwCoeff (X K q 1 0 * D K q 1 0) i j = 0 := by
        simpa [show ¬ (i = 1 ∧ j = 1) by omega] using
          pbwCoeff_X_pow_mul_D_pow (k := K) (q := q) (h := 1) (s := 0) 1 1 i j
      have h00 : ¬ (i = 0 ∧ j = 0) := by omega
      simp only [h11, mul_zero, h00, ↓reduceIte, add_zero, sub_zero]
    have h11_ne : pbwCoeff (ρ (X K q 1 0) * ρ (D K q 1 0)) 1 1 ≠ 0 := by
      have hc := congrArg (fun u ↦ pbwCoeff u 1 1) hρXD
      rw [pbwCoeff_smul, pbwCoeff_sub, pbwCoeff_smul, normalCommutator_eq, pbwCoeff_add,
        pbwCoeff_smul, pbwCoeff_one] at hc
      have h11 : pbwCoeff (X K q 1 0 * D K q 1 0) 1 1 = 1 := by
        simpa using pbwCoeff_X_pow_mul_D_pow (k := K) (q := q) (h := 1) (s := 0) 1 1 1 1
      simp only [h11, mul_one, Nat.one_ne_zero, and_self, ↓reduceIte, add_zero, sub_zero] at hc
      intro h0
      rw [h0, mul_zero] at hc
      exact mul_ne_zero α.ne_zero hqsub1 hc.symm
    have hge : 2 ≤ totDeg (ρ (X K q 1 0) * ρ (D K q 1 0)) :=
      le_totDeg_of_pbwCoeff_ne_zero h11_ne
    have hle' : totDeg (ρ (X K q 1 0) * ρ (D K q 1 0)) ≤ 2 := by
      refine totDeg_le_iff.mpr fun i j hij ↦ ?_
      have h0 := totDeg_le_iff.mp hle i j hij
      rw [pbwCoeff_smul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hqsub1
    omega
  have hX_ne : ρ (X K q 1 0) ≠ 0 := fun h0 ↦ by
    have := ρ.injective (h0.trans (map_zero ρ).symm)
    have h1 := totDeg_X (k := K) q 1 0
    rw [this, totDeg_zero] at h1
    omega
  have hD_ne : ρ (D K q 1 0) ≠ 0 := fun h0 ↦ by
    have := ρ.injective (h0.trans (map_zero ρ).symm)
    have h1 := totDeg_D (k := K) q 1 0
    rw [this, totDeg_zero] at h1
    omega
  have hdX : 1 ≤ totDeg (ρ (X K q 1 0)) := one_le_totDeg_of_aut ρ (totDeg_X q 1 0)
  have hdD : 1 ≤ totDeg (ρ (D K q 1 0)) := one_le_totDeg_of_aut ρ (totDeg_D q 1 0)
  rw [totDeg_mul_of_le_one hq0 (Nat.zero_le 1) hX_ne hD_ne] at hdeg_prod
  have hdX_eq : totDeg (ρ (X K q 1 0)) = 1 := by omega
  have hdD_eq : totDeg (ρ (D K q 1 0)) = 1 := by omega
  let a₀ := pbwCoeff (ρ (X K q 1 0)) 0 0
  let a₁ := pbwCoeff (ρ (X K q 1 0)) 1 0
  let a₂ := pbwCoeff (ρ (X K q 1 0)) 0 1
  let b₀ := pbwCoeff (ρ (D K q 1 0)) 0 0
  let b₁ := pbwCoeff (ρ (D K q 1 0)) 1 0
  let b₂ := pbwCoeff (ρ (D K q 1 0)) 0 1
  have ha_exp : ρ (X K q 1 0) = a₀ • 1 + a₁ • X K q 1 0 + a₂ • D K q 1 0 := by
    have hexp := eq_sum_range_pbwCoeff (M := 1) (N := 1) (u := ρ (X K q 1 0)) fun i j hij ↦
      totDeg_le_iff.mp hdX_eq.le i j (by omega)
    have ha11 : pbwCoeff (ρ (X K q 1 0)) 1 1 = 0 :=
      totDeg_le_iff.mp hdX_eq.le 1 1 (by omega)
    rw [hexp, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
      Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, mul_one, one_mul, ha11, zero_smul, add_zero]
    abel
  have hb_exp : ρ (D K q 1 0) = b₀ • 1 + b₁ • X K q 1 0 + b₂ • D K q 1 0 := by
    have hexp := eq_sum_range_pbwCoeff (M := 1) (N := 1) (u := ρ (D K q 1 0)) fun i j hij ↦
      totDeg_le_iff.mp hdD_eq.le i j (by omega)
    have hb11 : pbwCoeff (ρ (D K q 1 0)) 1 1 = 0 :=
      totDeg_le_iff.mp hdD_eq.le 1 1 (by omega)
    rw [hexp, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
      Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, mul_one, one_mul, hb11, zero_smul, add_zero]
    abel
  have hrel := congrArg ρ (D_mul_X (k := K) (q := q) (h := 1) (s := 0))
  rw [pow_zero, one_smul, map_mul, map_add, map_smul, map_mul, map_one, ha_exp, hb_exp] at hrel
  have hc_sub : ((b₀ • (1 : QWeylAlgebra K q 1 0) + b₁ • X K q 1 0 + b₂ • D K q 1 0) *
      (a₀ • 1 + a₁ • X K q 1 0 + a₂ • D K q 1 0)) -
      (q • ((a₀ • 1 + a₁ • X K q 1 0 + a₂ • D K q 1 0) *
        (b₀ • 1 + b₁ • X K q 1 0 + b₂ • D K q 1 0)) + 1) = 0 := sub_eq_zero.mpr hrel
  have hexpand :
      ((b₀ • (1 : QWeylAlgebra K q 1 0) + b₁ • X K q 1 0 + b₂ • D K q 1 0) *
        (a₀ • 1 + a₁ • X K q 1 0 + a₂ • D K q 1 0)) -
        (q • ((a₀ • 1 + a₁ • X K q 1 0 + a₂ • D K q 1 0) *
          (b₀ • 1 + b₁ • X K q 1 0 + b₂ • D K q 1 0)) + 1) =
      ((1 - q) * a₀ * b₀ + b₂ * a₁ - q * a₂ * b₁ - 1) • (X K q 1 0 ^ 0 * D K q 1 0 ^ 0) +
        ((1 - q) * (a₁ * b₀ + a₀ * b₁)) • (X K q 1 0 ^ 1 * D K q 1 0 ^ 0) +
        ((1 - q) * (a₀ * b₂ + a₂ * b₀)) • (X K q 1 0 ^ 0 * D K q 1 0 ^ 1) +
        ((1 - q) * a₁ * b₁) • (X K q 1 0 ^ 2 * D K q 1 0 ^ 0) +
        ((1 - q) * a₂ * b₂) • (X K q 1 0 ^ 0 * D K q 1 0 ^ 2) +
        ((1 - q ^ 2) * a₂ * b₁) • (X K q 1 0 ^ 1 * D K q 1 0 ^ 1) := by
    have hd_mul_x : D K q 1 0 * X K q 1 0 = q • (X K q 1 0 * D K q 1 0) + 1 := by
      simpa using D_mul_X (k := K) (q := q) (h := 1) (s := 0)
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hd_mul_x,
      smul_add, smul_smul, pow_zero, pow_one, sq]
    module
  rw [hexpand] at hc_sub
  have hc20 := congrArg (fun u ↦ pbwCoeff u 2 0) hc_sub
  have hc02 := congrArg (fun u ↦ pbwCoeff u 0 2) hc_sub
  have hc11 := congrArg (fun u ↦ pbwCoeff u 1 1) hc_sub
  have hc10 := congrArg (fun u ↦ pbwCoeff u 1 0) hc_sub
  have hc01 := congrArg (fun u ↦ pbwCoeff u 0 1) hc_sub
  have hc00 := congrArg (fun u ↦ pbwCoeff u 0 0) hc_sub
  simp only [pbwCoeff_add, pbwCoeff_smul, pbwCoeff_X_pow_mul_D_pow, pbwCoeff_zero] at hc20 hc02 hc11
  simp only [pbwCoeff_add, pbwCoeff_smul, pbwCoeff_X_pow_mul_D_pow, pbwCoeff_zero] at hc10 hc01 hc00
  norm_num at hc20 hc02 hc11 hc10 hc01 hc00
  have hq1' : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hq2' : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr hq2.symm
  simp only [hq1', hq2', false_or] at hc20 hc02 hc11 hc10 hc01
  have ha1b1 : a₁ * b₁ = 0 := mul_eq_zero.mpr hc20
  have ha2b2 : a₂ * b₂ = 0 := mul_eq_zero.mpr hc02
  have ha2b1 : a₂ * b₁ = 0 := mul_eq_zero.mpr hc11
  have hb1_zero : b₁ = 0 := by
    by_contra hb1
    have ha1 : a₁ = 0 := (mul_eq_zero.mp ha1b1).resolve_right hb1
    have ha2 : a₂ = 0 := (mul_eq_zero.mp ha2b1).resolve_right hb1
    have hcX : ρ (X K q 1 0) = algebraMap K _ a₀ := by
      rw [ha_exp, ha1, ha2, zero_smul, zero_smul, add_zero, add_zero,
        Algebra.algebraMap_eq_smul_one]
    have hdeg0 : totDeg (ρ (X K q 1 0)) = 0 := (totDeg_eq_zero_iff _).mpr ⟨a₀, hcX⟩
    omega
  have ha2_zero : a₂ = 0 := by
    by_contra ha2
    have hb2 : b₂ = 0 := (mul_eq_zero.mp ha2b2).resolve_left ha2
    have hcD : ρ (D K q 1 0) = algebraMap K _ b₀ := by
      rw [hb_exp, hb1_zero, hb2, zero_smul, zero_smul, add_zero, add_zero,
        Algebra.algebraMap_eq_smul_one]
    have hdeg0 : totDeg (ρ (D K q 1 0)) = 0 := (totDeg_eq_zero_iff _).mpr ⟨b₀, hcD⟩
    omega
  have ha1_ne : a₁ ≠ 0 := fun ha1 ↦ by
    have hcX : ρ (X K q 1 0) = algebraMap K _ a₀ := by
      rw [ha_exp, ha1, ha2_zero, zero_smul, zero_smul, add_zero, add_zero,
        Algebra.algebraMap_eq_smul_one]
    have hdeg0 : totDeg (ρ (X K q 1 0)) = 0 := (totDeg_eq_zero_iff _).mpr ⟨a₀, hcX⟩
    omega
  have hb2_ne : b₂ ≠ 0 := fun hb2 ↦ by
    have hcD : ρ (D K q 1 0) = algebraMap K _ b₀ := by
      rw [hb_exp, hb1_zero, hb2, zero_smul, zero_smul, add_zero, add_zero,
        Algebra.algebraMap_eq_smul_one]
    have hdeg0 : totDeg (ρ (D K q 1 0)) = 0 := (totDeg_eq_zero_iff _).mpr ⟨b₀, hcD⟩
    omega
  rw [hb1_zero, mul_zero, add_zero] at hc10
  rw [ha2_zero, zero_mul, add_zero] at hc01
  have hb0_zero : b₀ = 0 := (mul_eq_zero.mp hc10).resolve_left ha1_ne
  have ha0_zero : a₀ = 0 := (mul_eq_zero.mp hc01).resolve_right hb2_ne
  have hba1 : b₂ * a₁ = 1 := by
    rw [ha0_zero, hb0_zero, ha2_zero, hb1_zero] at hc00
    simpa [sub_eq_zero] using hc00
  let μ : Kˣ := ⟨a₁, b₂, mul_comm b₂ a₁ ▸ hba1, hba1⟩
  refine ⟨μ, algEquiv_ext ?_ ?_⟩
  · rw [ha_exp, ha0_zero, ha2_zero, zero_smul, zero_smul, zero_add, add_zero, diagAlgEquiv_X]
  · rw [hb_exp, hb0_zero, hb1_zero, zero_smul, zero_smul, zero_add, zero_add, diagAlgEquiv_D]
    congr 1

variable (K) in
/-- **Alev–Dumas / Suárez-Alvarez–Vivas Theorem B**: group isomorphism
`Kˣ ≃* (QWeylAlgebra K q 1 0 ≃ₐ[K] QWeylAlgebra K q 1 0)` for any field `K` with `q ≠ 0` and
`q ^ 2 ≠ 1`. -/
noncomputable def autMulEquivOfSqNeOne {q : K} (hq0 : q ≠ 0) (hq2 : q ^ 2 ≠ 1) :
    Kˣ ≃* (QWeylAlgebra K q 1 0 ≃ₐ[K] QWeylAlgebra K q 1 0) :=
  MulEquiv.ofBijective (diagAutHom K q)
    ⟨diagAutHom_injective K q, fun ρ ↦ by
      obtain ⟨μ, rfl⟩ := aut_eq_diag_of_sq_ne_one hq0 hq2 ρ
      exact ⟨μ, rfl⟩⟩

@[simp] theorem autMulEquivOfSqNeOne_apply {q : K} (hq0 : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (μ : Kˣ) :
    autMulEquivOfSqNeOne K hq0 hq2 μ = diagAlgEquiv K q μ := by
  rfl

@[simp] theorem autMulEquivOfSqNeOne_symm_apply {q : K} (hq0 : q ≠ 0) (hq2 : q ^ 2 ≠ 1)
    (μ : Kˣ) :
    (autMulEquivOfSqNeOne K hq0 hq2).symm (diagAlgEquiv K q μ) = μ :=
  (autMulEquivOfSqNeOne K hq0 hq2).symm_apply_apply μ

end FieldClassification

end Classification

/-! ### 4. Rational witnesses and sharpness at `q = 2`, `q = 1`, `q = -1`, and `q = 0` -/

section Witnesses

/-- Over `ℚ` at `q = 2`, every `ℚ`-algebra automorphism of `QWeylAlgebra ℚ 2 1 0` is diagonal. -/
theorem ratTwo_aut_eq_diag (ρ : QWeylAlgebra ℚ 2 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ 2 1 0) :
    ∃ μ : ℚˣ, ρ = diagAlgEquiv ℚ 2 μ :=
  aut_eq_diag_of_sq_ne_one (by norm_num) (by norm_num) ρ

/-- Sharpness at `q = 1` over `ℚ`: the shift `X ↦ X + 1`, `D ↦ D` is a non-diagonal
automorphism of `QWeylAlgebra ℚ 1 1 0` failing to commute with `diagAlgEquiv ℚ 1 2`. -/
theorem ratOne_shift_not_diag :
    ∃ ρ : QWeylAlgebra ℚ 1 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ 1 1 0,
      (∀ μ : ℚˣ, ρ ≠ diagAlgEquiv ℚ 1 μ) ∧
        ∃ σ : QWeylAlgebra ℚ 1 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ 1 1 0, ρ * σ ≠ σ * ρ := by
  have hp : IsQWeylPair (1 : ℚ) 1 0 (X ℚ 1 1 0 + 1) (D ℚ 1 1 0) := by
    rw [isQWeylPair_iff, mul_add, mul_one, add_mul, one_mul, pow_zero, one_smul, D_mul_X,
      pow_zero, one_smul, one_smul]
    abel
  have hpm : IsQWeylPair (1 : ℚ) 1 0 (X ℚ 1 1 0 - 1) (D ℚ 1 1 0) := by
    rw [isQWeylPair_iff, mul_sub, mul_one, sub_mul, one_mul, pow_zero, one_smul, D_mul_X,
      pow_zero, one_smul, one_smul]
    abel
  let f : QWeylAlgebra ℚ 1 1 0 →ₐ[ℚ] QWeylAlgebra ℚ 1 1 0 :=
    lift ℚ 1 1 0 ⟨(X ℚ 1 1 0 + 1, D ℚ 1 1 0), hp⟩
  let g : QWeylAlgebra ℚ 1 1 0 →ₐ[ℚ] QWeylAlgebra ℚ 1 1 0 :=
    lift ℚ 1 1 0 ⟨(X ℚ 1 1 0 - 1, D ℚ 1 1 0), hpm⟩
  let ρ : QWeylAlgebra ℚ 1 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ 1 1 0 := AlgEquiv.ofAlgHom f g
    (algHom_ext (by simp [f, g]) (by simp [f, g]))
    (algHom_ext (by simp [f, g]) (by simp [f, g]))
  let σ : QWeylAlgebra ℚ 1 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ 1 1 0 :=
    diagAlgEquiv ℚ 1 (Units.mk0 2 (by norm_num))
  refine ⟨ρ, fun μ h ↦ ?_, σ, fun hcomm ↦ ?_⟩
  · have h00 := congrArg (fun τ : QWeylAlgebra ℚ 1 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ 1 1 0 ↦
      pbwCoeff (τ (X ℚ 1 1 0)) 0 0) h
    have hρX : ρ (X ℚ 1 1 0) = X ℚ 1 1 0 + 1 := lift_X _
    rw [hρX, diagAlgEquiv_X, pbwCoeff_add, pbwCoeff_X_apply, pbwCoeff_one, pbwCoeff_smul,
      pbwCoeff_X_apply] at h00
    norm_num at h00
  · have h00 := congrArg (fun τ : QWeylAlgebra ℚ 1 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ 1 1 0 ↦
      pbwCoeff (τ (X ℚ 1 1 0)) 0 0) hcomm
    have hρX : ρ (X ℚ 1 1 0) = X ℚ 1 1 0 + 1 := lift_X _
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, diagAlgEquiv_X, map_smul, hρX, map_add,
      diagAlgEquiv_X, map_one] at h00
    simp only [pbwCoeff_smul, pbwCoeff_add, pbwCoeff_X_apply, pbwCoeff_one] at h00
    norm_num at h00

/-- Sharpness at `q = -1` over `ℚ`: the swap `X ↔ D` is a non-diagonal automorphism of
`QWeylAlgebra ℚ (-1) 1 0` failing to commute with `diagAlgEquiv ℚ (-1) 2`. -/
theorem ratNegOne_swap_not_diag :
    ∃ ρ : QWeylAlgebra ℚ (-1) 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ (-1) 1 0,
      (∀ μ : ℚˣ, ρ ≠ diagAlgEquiv ℚ (-1) μ) ∧
        ∃ σ : QWeylAlgebra ℚ (-1) 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ (-1) 1 0, ρ * σ ≠ σ * ρ := by
  have hp : IsQWeylPair (-1 : ℚ) 1 0 (D ℚ (-1) 1 0) (X ℚ (-1) 1 0) := by
    rw [isQWeylPair_iff]
    have h := D_mul_X (k := ℚ) (q := (-1 : ℚ)) (h := 1) (s := 0)
    rw [pow_zero, one_smul, neg_one_smul] at h ⊢
    calc X ℚ (-1) 1 0 * D ℚ (-1) 1 0
        = X ℚ (-1) 1 0 * D ℚ (-1) 1 0 + (D ℚ (-1) 1 0 * X ℚ (-1) 1 0 -
            D ℚ (-1) 1 0 * X ℚ (-1) 1 0) := by abel
      _ = -(D ℚ (-1) 1 0 * X ℚ (-1) 1 0) + 1 := by rw [h]; abel
  let f : QWeylAlgebra ℚ (-1) 1 0 →ₐ[ℚ] QWeylAlgebra ℚ (-1) 1 0 :=
    lift ℚ (-1) 1 0 ⟨(D ℚ (-1) 1 0, X ℚ (-1) 1 0), hp⟩
  let ρ : QWeylAlgebra ℚ (-1) 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ (-1) 1 0 := AlgEquiv.ofAlgHom f f
    (algHom_ext (by simp [f]) (by simp [f]))
    (algHom_ext (by simp [f]) (by simp [f]))
  let σ : QWeylAlgebra ℚ (-1) 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ (-1) 1 0 :=
    diagAlgEquiv ℚ (-1) (Units.mk0 2 (by norm_num))
  refine ⟨ρ, fun μ h ↦ ?_, σ, fun hcomm ↦ ?_⟩
  · have h01 := congrArg (fun τ : QWeylAlgebra ℚ (-1) 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ (-1) 1 0 ↦
      pbwCoeff (τ (X ℚ (-1) 1 0)) 0 1) h
    have hρX : ρ (X ℚ (-1) 1 0) = D ℚ (-1) 1 0 := lift_X _
    rw [hρX, diagAlgEquiv_X, pbwCoeff_D_apply, pbwCoeff_smul, pbwCoeff_X_apply] at h01
    norm_num at h01
  · have h01 := congrArg (fun τ : QWeylAlgebra ℚ (-1) 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ (-1) 1 0 ↦
      pbwCoeff (τ (X ℚ (-1) 1 0)) 0 1) hcomm
    have hρX : ρ (X ℚ (-1) 1 0) = D ℚ (-1) 1 0 := lift_X _
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, diagAlgEquiv_X, map_smul, hρX,
      diagAlgEquiv_D] at h01
    simp only [pbwCoeff_smul, pbwCoeff_D_apply, Units.val_inv_eq_inv_val] at h01
    norm_num at h01

/-- Sharpness at `q = 0` over `ℚ`: inner conjugation by `1 + X * (1 - X * D)` is a non-diagonal
automorphism of `QWeylAlgebra ℚ 0 1 0` failing to commute with `diagAlgEquiv ℚ 0 2`. -/
theorem ratZero_conj_not_diag :
    ∃ ρ : QWeylAlgebra ℚ 0 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ 0 1 0,
      (∀ μ : ℚˣ, ρ ≠ diagAlgEquiv ℚ 0 μ) ∧
        ∃ σ : QWeylAlgebra ℚ 0 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ 0 1 0, ρ * σ ≠ σ * ρ := by
  let X₀ := X ℚ 0 1 0
  let D₀ := D ℚ 0 1 0
  have hDX : D₀ * X₀ = 1 := by
    simpa [X₀, D₀] using D_mul_X (k := ℚ) (q := 0) (h := 1) (s := 0)
  have heX : (1 - X₀ * D₀) * X₀ = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hDX, mul_one, sub_self]
  let n : QWeylAlgebra ℚ 0 1 0 := X₀ * (1 - X₀ * D₀)
  have hnX : n * X₀ = 0 := by rw [mul_assoc, heX, mul_zero]
  have hn2 : n * n = 0 := by rw [← mul_assoc n X₀, hnX, zero_mul]
  have hlr : (1 + n) * (1 - n) = 1 := by
    rw [mul_sub, mul_one, add_mul, one_mul, hn2, add_zero, add_sub_cancel_right]
  have hrl : (1 - n) * (1 + n) = 1 := by
    rw [mul_add, mul_one, sub_mul, one_mul, hn2, sub_zero, sub_add_cancel]
  let fwd : QWeylAlgebra ℚ 0 1 0 →ₐ[ℚ] QWeylAlgebra ℚ 0 1 0 :=
    { toFun := fun a ↦ (1 + n) * a * (1 - n)
      map_one' := by rw [mul_one, hlr]
      map_mul' := fun a b ↦ by
        calc (1 + n) * (a * b) * (1 - n)
            = (1 + n) * a * 1 * b * (1 - n) := by simp only [mul_one, mul_assoc]
          _ = (1 + n) * a * ((1 - n) * (1 + n)) * b * (1 - n) := by rw [hrl]
          _ = ((1 + n) * a * (1 - n)) * ((1 + n) * b * (1 - n)) := by simp only [mul_assoc]
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [mul_add, add_mul]
      commutes' := fun r ↦ by
        rw [(Algebra.commutes r (1 + n)).symm, mul_assoc, hlr, mul_one] }
  let bwd : QWeylAlgebra ℚ 0 1 0 →ₐ[ℚ] QWeylAlgebra ℚ 0 1 0 :=
    { toFun := fun a ↦ (1 - n) * a * (1 + n)
      map_one' := by rw [mul_one, hrl]
      map_mul' := fun a b ↦ by
        calc (1 - n) * (a * b) * (1 + n)
            = (1 - n) * a * 1 * b * (1 + n) := by simp only [mul_one, mul_assoc]
          _ = (1 - n) * a * ((1 + n) * (1 - n)) * b * (1 + n) := by rw [hlr]
          _ = ((1 - n) * a * (1 + n)) * ((1 - n) * b * (1 + n)) := by simp only [mul_assoc]
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [mul_add (1 - n) a b, add_mul]
      commutes' := fun r ↦ by
        rw [(Algebra.commutes r (1 - n)).symm, mul_assoc, hrl, mul_one] }
  let ρ : QWeylAlgebra ℚ 0 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ 0 1 0 := AlgEquiv.ofAlgHom fwd bwd
    (algHom_ext (by
      change (1 + n) * ((1 - n) * X₀ * (1 + n)) * (1 - n) = X₀
      calc (1 + n) * ((1 - n) * X₀ * (1 + n)) * (1 - n)
          = ((1 + n) * (1 - n)) * X₀ * ((1 + n) * (1 - n)) := by simp only [mul_assoc]
        _ = X₀ := by rw [hlr, one_mul, mul_one])
      (by
      change (1 + n) * ((1 - n) * D₀ * (1 + n)) * (1 - n) = D₀
      calc (1 + n) * ((1 - n) * D₀ * (1 + n)) * (1 - n)
          = ((1 + n) * (1 - n)) * D₀ * ((1 + n) * (1 - n)) := by simp only [mul_assoc]
        _ = D₀ := by rw [hlr, one_mul, mul_one]))
    (algHom_ext (by
      change (1 - n) * ((1 + n) * X₀ * (1 - n)) * (1 + n) = X₀
      calc (1 - n) * ((1 + n) * X₀ * (1 - n)) * (1 + n)
          = ((1 - n) * (1 + n)) * X₀ * ((1 - n) * (1 + n)) := by simp only [mul_assoc]
        _ = X₀ := by rw [hrl, one_mul, mul_one])
      (by
      change (1 - n) * ((1 + n) * D₀ * (1 - n)) * (1 + n) = D₀
      calc (1 - n) * ((1 + n) * D₀ * (1 - n)) * (1 + n)
          = ((1 - n) * (1 + n)) * D₀ * ((1 - n) * (1 + n)) := by simp only [mul_assoc]
        _ = D₀ := by rw [hrl, one_mul, mul_one]))
  have hρX : ρ X₀ = X₀ - X₀ ^ 2 + X₀ ^ 3 * D₀ := by
    change (1 + n) * X₀ * (1 - n) = _
    rw [add_mul, one_mul, hnX, add_zero, mul_sub, mul_one]
    have hXn : X₀ * n = X₀ ^ 2 - X₀ ^ 3 * D₀ := by
      dsimp only [n]
      rw [mul_sub, mul_one, mul_sub, ← pow_two, ← mul_assoc X₀ X₀, ← pow_two, ← mul_assoc,
        ← pow_succ]
    rw [hXn]
    abel
  let σ : QWeylAlgebra ℚ 0 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ 0 1 0 :=
    diagAlgEquiv ℚ 0 (Units.mk0 2 (by norm_num))
  refine ⟨ρ, fun μ h ↦ ?_, σ, fun hcomm ↦ ?_⟩
  · have h20 := congrArg (fun τ : QWeylAlgebra ℚ 0 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ 0 1 0 ↦
      pbwCoeff (τ X₀) 2 0) h
    rw [hρX, diagAlgEquiv_X, pbwCoeff_add, pbwCoeff_sub, pbwCoeff_smul, pbwCoeff_X_apply] at h20
    rw [show X₀ ^ 2 = X₀ ^ 2 * D₀ ^ 0 by simp, show X₀ ^ 3 * D₀ = X₀ ^ 3 * D₀ ^ 1 by simp] at h20
    rw [pbwCoeff_X_pow_mul_D_pow, pbwCoeff_X_pow_mul_D_pow] at h20
    norm_num at h20
  · have h20 := congrArg (fun τ : QWeylAlgebra ℚ 0 1 0 ≃ₐ[ℚ] QWeylAlgebra ℚ 0 1 0 ↦
      pbwCoeff (τ X₀) 2 0) hcomm
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, diagAlgEquiv_X, map_smul, hρX, map_add, map_sub,
      map_pow, map_mul, map_pow, diagAlgEquiv_X, diagAlgEquiv_D, smul_pow, smul_pow,
      smul_mul_smul_comm] at h20
    rw [show X₀ ^ 2 = X₀ ^ 2 * D₀ ^ 0 by simp, show X₀ ^ 3 * D₀ = X₀ ^ 3 * D₀ ^ 1 by simp] at h20
    simp only [X₀, D₀, pbwCoeff_smul, pbwCoeff_add, pbwCoeff_sub, pbwCoeff_X_apply,
      pbwCoeff_X_pow_mul_D_pow] at h20
    norm_num at h20

end Witnesses

end PaperLib.QWeylAlgebra
