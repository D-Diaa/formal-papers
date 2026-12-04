module

public import PaperLib.LinearAlgebra.Matrix.CommutingNormalForm.Defs
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.LinearAlgebra.Matrix.CommutingNormalForm.SimultaneousComplex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Binomial
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Primary Real Matrix Algebras and Real Simultaneous Block-Triangular Normal Form

This module establishes the residue-field dichotomy (`ℝ` versus `ℂ`) and internal complex
structure construction for primary commutative real endomorphism algebras, and proves the real
simultaneous block-triangular normal form theorem for pairwise commuting families and commutative
submonoids of real square matrices into `PaperLib.Matrix.ayadiMarzouguiRealSubring η₁ η₂`. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.Matrix.exists_real_or_complex_decomp_of_isPrimaryRealSubalgebra`: residue-field
  dichotomy (`ℝ` versus `ℂ`) and construction of an algebra-internal complex structure
  `J ^ 2 = -1` in a primary commutative real endomorphism algebra.
* `PaperLib.Matrix.toMatrix_complex_basis_eq_complexToRealBlockHom`: block realification identity
  showing that the real matrix of a `ℂ`-linear endomorphism in the real basis `(w_i, I • w_i)`
  equals `PaperLib.Matrix.complexToRealBlockHom m (LinearMap.toMatrix w w f)`.
* `PaperLib.Matrix.exists_basis_ayadiMarzouguiRealSubring`,
  `PaperLib.Matrix.simultaneous_ayadiMarzouguiRealSubring`,
  `PaperLib.Matrix.simultaneous_ayadiMarzouguiRealSubring_submonoid`: simultaneous conjugation of
  any commuting family or commutative submonoid over `ℝ` into
  `PaperLib.Matrix.ayadiMarzouguiRealSubring η₁ η₂`.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, DOI `10.1017/cbo9781139020411`.
* F. R. Gantmacher, *The Theory of Matrices*, Chelsea Publishing Company, 1959 (repr. 1984).
* S. Roman, *Advanced Linear Algebra*, Springer, 2007, DOI `10.1007/978-0-387-72831-5`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open Polynomial

/-! ### 1. Primary real endomorphism algebras and internal complex structures -/

section PrimaryRealSubalgebra

private lemma irreducible_natDegree_eq_one_or_two {q : ℝ[X]} (hq : Irreducible q) :
    q.natDegree = 1 ∨ q.natDegree = 2 := by
  have hpos : 0 < q.natDegree := hq.natDegree_pos
  have hle : q.natDegree ≤ 2 := hq.natDegree_le_two
  omega

private lemma exists_sq_add_one_nilpotent_of_irreducible_deg_two {V : Type*}
    [AddCommGroup V] [Module ℝ V] {a₀ : Module.End ℝ V} {q₀ : ℝ[X]} {k₀ : ℕ}
    (hq_irr : Irreducible q₀) (hq_mon : q₀.Monic) (hq_deg : q₀.natDegree = 2)
    (hmin : minpoly ℝ a₀ = q₀ ^ k₀) :
    ∃ (α β : ℝ), β ≠ 0 ∧ ((β⁻¹ • (a₀ - α • 1)) ^ 2 + 1) ^ k₀ = 0 := by
  let b : ℝ := q₀.coeff 1
  let c : ℝ := q₀.coeff 0
  have hq_eq : q₀ = X ^ 2 + C b * X + C c := by
    ext n
    rcases Nat.lt_trichotomy n 2 with hlt | rfl | hgt
    · interval_cases n <;> simp [b, c, coeff_X]
    · simp only [coeff_add, coeff_X_pow, ↓reduceIte, coeff_C_mul, coeff_X,
        show (1 : ℕ) ≠ 2 by omega, mul_zero, coeff_C, show (2 : ℕ) ≠ 0 by omega, add_zero]
      exact hq_deg ▸ hq_mon.coeff_natDegree
    · rw [coeff_eq_zero_of_natDegree_lt (hq_deg ▸ hgt)]
      have h1n : 1 ≠ n := by omega
      have hn0 : n ≠ 0 := by omega
      simp [coeff_X, coeff_C, Nat.ne_of_gt hgt, h1n, hn0]
  have hdisc : b ^ 2 < 4 * c := by
    by_contra! hle
    let Δ := Real.sqrt (b ^ 2 - 4 * c)
    have hΔ : Δ ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt (sub_nonneg.mpr hle)
    let r : ℝ := (-b + Δ) / 2
    have hroot : q₀.eval r = 0 := by
      rw [hq_eq]
      simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
      have : r ^ 2 + b * r + c = ((2 * r + b) ^ 2 - (b ^ 2 - 4 * c)) / 4 := by ring
      rw [this, show 2 * r + b = Δ by dsimp [r]; ring, hΔ, sub_self, zero_div]
    have hdvd : X - C r ∣ q₀ := dvd_iff_isRoot.mpr hroot
    obtain ⟨s, hs⟩ := hdvd
    rcases hq_irr.isUnit_or_isUnit hs with hu | hu
    · exact not_isUnit_X_sub_C r hu
    · have hdeg_s := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdeg := congrArg natDegree hs
      rw [hq_deg, natDegree_mul (X_sub_C_ne_zero r) hu.ne_zero, natDegree_X_sub_C,
        hdeg_s] at hdeg
      omega
  let β : ℝ := Real.sqrt ((4 * c - b ^ 2) / 4)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by linarith)
  have hβ_sq : β ^ 2 = (4 * c - b ^ 2) / 4 := Real.sq_sqrt (by linarith)
  let α : ℝ := -b / 2
  refine ⟨α, β, hβ_pos.ne', ?_⟩
  have haev_q₀ : aeval a₀ q₀ = (β ^ 2) • ((β⁻¹ • (a₀ - α • 1)) ^ 2 + 1) := by
    have hu_sq : (a₀ - α • (1 : Module.End ℝ V)) ^ 2 =
        a₀ ^ 2 - (2 * α) • a₀ + (α ^ 2) • 1 := by
      calc
        (a₀ - α • (1 : Module.End ℝ V)) ^ 2 =
            (a₀ - α • 1) * (a₀ - α • 1) := sq _
        _ = a₀ * a₀ - a₀ * (α • 1) - ((α • 1) * a₀ - (α • 1) * (α • 1)) := by
            rw [sub_mul, mul_sub, mul_sub]
        _ = a₀ ^ 2 - (2 * α) • a₀ + (α ^ 2) • 1 := by
            rw [← sq, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
              smul_smul, ← sq, two_mul, add_smul]
            abel
    have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ_pos.ne'
    calc
      aeval a₀ q₀ = a₀ ^ 2 + b • a₀ + c • 1 := by
        rw [hq_eq]
        simp [Algebra.algebraMap_eq_smul_one]
      _ = (β ^ 2) • ((β⁻¹ • (a₀ - α • 1)) ^ 2 + 1) := by
        rw [_root_.smul_pow, hu_sq, smul_add, smul_smul, smul_add, smul_sub, smul_smul, smul_smul]
        have hβ_cancel : β ^ 2 * β⁻¹ ^ 2 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hβ_pos.ne', one_pow]
        have ha2_eq : (β ^ 2 * β⁻¹ ^ 2) • (a₀ ^ 2) = a₀ ^ 2 := by
          rw [hβ_cancel, one_smul]
        have hb_eq : -((β ^ 2 * β⁻¹ ^ 2) * (2 * α)) • a₀ = b • a₀ := by
          congr 1
          dsimp [α]
          field_simp [hβ2]
        have hc_eq : ((β ^ 2 * β⁻¹ ^ 2) * α ^ 2) • (1 : Module.End ℝ V) + (β ^ 2) • 1 = c • 1 := by
          rw [← add_smul]
          congr 1
          dsimp [α]
          field_simp [hβ2]
          linarith [hβ_sq]
        rw [ha2_eq, sub_eq_add_neg, ← neg_smul, hb_eq, add_assoc, add_assoc, hc_eq, ← add_assoc]
  have haev_pow : aeval a₀ (q₀ ^ k₀) = 0 := by
    rw [← hmin]
    exact minpoly.aeval ℝ a₀
  rw [map_pow, haev_q₀, _root_.smul_pow] at haev_pow
  have hres := congrArg (fun x : Module.End ℝ V ↦ ((β ^ 2) ^ k₀)⁻¹ • x) haev_pow
  simpa [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero 2 hβ_pos.ne'))] using hres

private lemma descPochhammer_smeval_neg_one (j : ℕ) :
    (descPochhammer ℤ j).smeval (-1 : ℝ) = (-1 : ℝ) ^ j * (j.factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right, mul_comm, smeval_mul, ih, smeval_sub, smeval_X,
      smeval_natCast, pow_one, pow_zero, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

private lemma exists_sq_eq_neg_one_of_nilpotent_sq_add_one {R : Type*} [Ring R] [Algebra ℝ R]
    {b₀ : R} {k : ℕ} (hk : ((b₀ ^ 2 + 1) ^ k) = 0) :
    ∃ p : ℝ[X], (b₀ * aeval (1 + b₀ ^ 2) p) ^ 2 = -1 := by
  let c : ℕ → ℝ := fun j ↦ Ring.choose (-1 / 2 : ℝ) j
  let h : ℝ[X] := ∑ j ∈ Finset.range k, C (c j * (-1 : ℝ) ^ j) * X ^ j
  refine ⟨h, ?_⟩
  let U : R := 1 + b₀ ^ 2
  have hUk : U ^ k = 0 := by simpa [U, add_comm] using hk
  have h_chu : ∀ j : ℕ, ∑ ij ∈ Finset.antidiagonal j, c ij.1 * c ij.2 = (-1 : ℝ) ^ j := by
    intro j
    have hsum : Ring.choose ((-1 / 2 : ℝ) + (-1 / 2 : ℝ)) j =
        ∑ ij ∈ Finset.antidiagonal j, c ij.1 * c ij.2 := by
      rw [Ring.choose_eq_smul, Ring.descPochhammer_smeval_add j (Commute.all _ _),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      simp only [c, Ring.choose_eq_smul, smul_eq_mul]
      have hle_fst : ij.1 ≤ j :=
        (Nat.le_add_right ij.1 ij.2).trans_eq (Finset.mem_antidiagonal.mp hij)
      have hfac := Nat.choose_mul_factorial_mul_factorial hle_fst
      have hsub : j - ij.1 = ij.2 :=
        tsub_eq_of_eq_add_rev (Finset.mem_antidiagonal.mp hij).symm
      rw [hsub] at hfac
      have hfac_cast : (j.factorial : ℝ) = (Nat.choose j ij.1 : ℝ) *
          (ij.1.factorial : ℝ) * (ij.2.factorial : ℝ) := by
        exact_mod_cast hfac.symm
      have hf1 : (ij.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (ij.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hch : (Nat.choose j ij.1 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hle_fst).ne'
      rw [hfac_cast]
      field_simp [hf1, hf2, hch]
    rw [← hsum, show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by ring, Ring.choose_eq_smul,
      descPochhammer_smeval_neg_one, smul_eq_mul, mul_left_comm,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), mul_one]
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]) (n : ℕ),
      (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := fun _ _ _ ↦ by simp
  have hh_coeff : ∀ j < k, h.coeff j = (-1 : ℝ) ^ j * c j := by
    intro j hj
    dsimp only [h]
    rw [hsum_coeff, Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, mul_comm]
    · intro i _ hij
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hij.symm, reduceIte, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hj) hmem
  have hh2_coeff : ∀ j < k, (h ^ 2).coeff j = 1 := by
    intro j hj
    rw [sq, coeff_mul]
    calc
      ∑ ij ∈ Finset.antidiagonal j, h.coeff ij.1 * h.coeff ij.2
        = ∑ ij ∈ Finset.antidiagonal j, (-1 : ℝ) ^ j * (c ij.1 * c ij.2) := by
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          have hij_eq : ij.1 + ij.2 = j := Finset.mem_antidiagonal.mp hij
          rw [hh_coeff ij.1 (by omega), hh_coeff ij.2 (by omega), ← hij_eq, pow_add]
          ring
      _ = (-1 : ℝ) ^ j * ∑ ij ∈ Finset.antidiagonal j, c ij.1 * c ij.2 := by
          rw [← Finset.mul_sum]
      _ = (-1 : ℝ) ^ j * (-1 : ℝ) ^ j := by rw [h_chu j]
      _ = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hdvd : X ^ k ∣ (1 - X) * h ^ 2 - 1 := by
    rw [X_pow_dvd_iff]
    intro j hj
    cases j with
    | zero =>
      simp [hh2_coeff 0 hj]
    | succ m =>
      rw [sub_mul, one_mul, coeff_sub, coeff_sub, coeff_X_mul, coeff_one]
      simp [hh2_coeff (m + 1) hj, hh2_coeff m (by omega)]
  obtain ⟨R_poly, hR⟩ := hdvd
  have hpoly_eq : (1 - X) * h ^ 2 = 1 + X ^ k * R_poly := sub_eq_iff_eq_add'.mp hR
  have haev_poly := congrArg (aeval U) hpoly_eq
  simp only [map_mul, map_sub, map_one, aeval_X, map_pow, map_add, hUk, zero_mul, add_zero]
    at haev_poly
  have hcomm_bh : Commute b₀ (aeval U h) := by
    have hcomm_bU : Commute b₀ U := by
      dsimp [U]
      exact (Commute.one_right b₀).add_right (Commute.pow_right (Commute.refl b₀) 2)
    induction h using Polynomial.induction_on' with
    | add p q ihp ihq => simp [ihp.add_right ihq]
    | monomial n r =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one]
      exact ((Commute.one_right b₀).smul_right r).mul_right (Commute.pow_right hcomm_bU n)
  calc
    (b₀ * aeval U h) ^ 2 = (b₀ * aeval U h) * (b₀ * aeval U h) := sq _
    _ = b₀ * (aeval U h * b₀) * aeval U h := by simp only [mul_assoc]
    _ = b₀ * (b₀ * aeval U h) * aeval U h := by rw [hcomm_bh.symm.eq]
    _ = b₀ ^ 2 * (aeval U h) ^ 2 := by simp only [sq, mul_assoc]
    _ = -(1 - U) * (aeval U h) ^ 2 := by
        have hb2 : b₀ ^ 2 = -(1 - U) := by dsimp [U]; abel
        rw [hb2]
    _ = -((1 - U) * (aeval U h) ^ 2) := by rw [neg_mul]
    _ = -1 := by rw [haev_poly]

/-- **Residue-Field Dichotomy in Primary Real Matrix Algebras**: if `V` is a nontrivial
finite-dimensional real vector space and `A ≤ Module.End ℝ V` is a commutative `ℝ`-subalgebra in
which the minimal polynomial of every element is a power of a single monic irreducible polynomial in
`ℝ[X]`, then either every `a ∈ A` decomposes as `α • 1 + nilpotent` (`[A/N : ℝ] = 1`), or there
exists `J ∈ A` with `J ^ 2 = -1`, `Even (Module.finrank ℝ V)`, and every `a ∈ A` decomposes as
`α • 1 + β • J + nilpotent` (`[A/N : ℝ] = 2`). -/
theorem exists_real_or_complex_decomp_of_isPrimaryRealSubalgebra {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    (A : Subalgebra ℝ (Module.End ℝ V))
    (hcomm : ∀ a ∈ A, ∀ b ∈ A, Commute a b)
    (hprim : ∀ a ∈ A, ∃ (q : ℝ[X]) (k : ℕ), Irreducible q ∧ q.Monic ∧ minpoly ℝ a = q ^ k) :
    (∀ a ∈ A, ∃ α : ℝ, IsNilpotent (a - α • 1)) ∨
      (∃ J ∈ A, J ^ 2 = -1 ∧ Even (Module.finrank ℝ V) ∧
        ∀ a ∈ A, ∃ α β : ℝ, IsNilpotent (a - (α • 1 + β • J))) := by
  by_cases hdeg1 : ∀ a ∈ A, ∀ q : ℝ[X], Irreducible q → q.Monic →
      (∃ k : ℕ, minpoly ℝ a = q ^ k) → q.natDegree = 1
  · left
    intro a ha
    obtain ⟨q, k, hq_irr, hq_mon, hmin⟩ := hprim a ha
    have hq1 : q.natDegree = 1 := hdeg1 a ha q hq_irr hq_mon ⟨k, hmin⟩
    have hq_eq : q = X - C (-q.coeff 0) := by
      have h := Polynomial.eq_X_add_C_of_natDegree_le_one hq1.le
      have hc1 : q.coeff 1 = 1 := by rw [← hq1]; exact hq_mon.coeff_natDegree
      rw [hc1, map_one, one_mul] at h
      conv_lhs => rw [h]
      rw [C_neg, sub_neg_eq_add]
    refine ⟨-q.coeff 0, ⟨k, ?_⟩⟩
    have haev := minpoly.aeval ℝ a
    rw [hmin, hq_eq, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at haev
    exact haev
  · right
    push Not at hdeg1
    obtain ⟨a₀, ha₀, q₀, hq₀_irr, hq₀_mon, ⟨k₀, hmin₀⟩, hq₀_ne1⟩ := hdeg1
    have hq₀_deg2 : q₀.natDegree = 2 :=
      (irreducible_natDegree_eq_one_or_two hq₀_irr).resolve_left hq₀_ne1
    obtain ⟨α₀, β₀, _hβ₀_ne, hnil₀⟩ :=
      exists_sq_add_one_nilpotent_of_irreducible_deg_two hq₀_irr hq₀_mon hq₀_deg2 hmin₀
    let b₀ : Module.End ℝ V := β₀⁻¹ • (a₀ - α₀ • 1)
    have hb₀_mem : b₀ ∈ A := A.smul_mem (A.sub_mem ha₀ (A.smul_mem A.one_mem α₀)) β₀⁻¹
    obtain ⟨pJ, hpJ⟩ := exists_sq_eq_neg_one_of_nilpotent_sq_add_one hnil₀
    let J : Module.End ℝ V := b₀ * aeval (1 + b₀ ^ 2) pJ
    have hU_mem : 1 + b₀ ^ 2 ∈ A := A.add_mem A.one_mem (A.pow_mem hb₀_mem 2)
    have haev_mem : ∀ p : ℝ[X], aeval (1 + b₀ ^ 2) p ∈ A := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add]
        exact A.add_mem hp hq
      | monomial n r =>
        rw [aeval_monomial, Algebra.algebraMap_eq_smul_one]
        exact A.smul_mem (A.pow_mem hU_mem n) r
    have hJ_mem : J ∈ A := A.mul_mem hb₀_mem (haev_mem pJ)
    let modC : Module ℂ V := Module.compHom V (Complex.liftAux J hpJ).toRingHom
    have htower : @IsScalarTower ℝ ℂ V _ modC.toDistribMulAction.toSMul _ := by
      refine @IsScalarTower.mk ℝ ℂ V _ modC.toDistribMulAction.toSMul _ fun r z v ↦ ?_
      change Complex.liftAux J hpJ (r • z) v = r • (Complex.liftAux J hpJ z v)
      rw [map_smul, LinearMap.smul_apply]
    have heven : Even (Module.finrank ℝ V) := by
      have hfr := @TauCeti.finrank_real_eq_two_mul_finrank_complex V _ _ modC htower
      exact ⟨@Module.finrank ℂ V _ _ modC, by omega⟩
    refine ⟨J, hJ_mem, hpJ, heven, fun a ha ↦ ?_⟩
    obtain ⟨q, k, hq_irr, hq_mon, hmin⟩ := hprim a ha
    rcases irreducible_natDegree_eq_one_or_two hq_irr with hq1 | hq2
    · have hq_eq : q = X - C (-q.coeff 0) := by
        have h := Polynomial.eq_X_add_C_of_natDegree_le_one hq1.le
        have hc1 : q.coeff 1 = 1 := by rw [← hq1]; exact hq_mon.coeff_natDegree
        rw [hc1, map_one, one_mul] at h
        conv_lhs => rw [h]
        rw [C_neg, sub_neg_eq_add]
      refine ⟨-q.coeff 0, 0, ⟨k, ?_⟩⟩
      have haev := minpoly.aeval ℝ a
      rw [hmin, hq_eq, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at haev
      simpa using haev
    · obtain ⟨α, γ, hγ_ne, hnil_w⟩ :=
        exists_sq_add_one_nilpotent_of_irreducible_deg_two hq_irr hq_mon hq2 hmin
      let w : Module.End ℝ V := γ⁻¹ • (a - α • 1)
      have hw_mem : w ∈ A := A.smul_mem (A.sub_mem ha (A.smul_mem A.one_mem α)) γ⁻¹
      have hcomm_wJ : Commute w J := hcomm w hw_mem J hJ_mem
      have hprod_nil : IsNilpotent ((w - J) * (w + J)) := by
        have hfac : (w - J) * (w + J) = w ^ 2 + 1 := by
          calc
            (w - J) * (w + J) = w * w + w * J - J * w - J * J := by noncomm_ring
            _ = w ^ 2 + J * w - J * w - (-1) := by rw [← sq, ← sq, hcomm_wJ.eq, hpJ]
            _ = w ^ 2 + 1 := by abel
        rw [hfac]
        exact ⟨k, hnil_w⟩
      have hnot_both_unit : ¬ IsUnit (w - J) ∨ ¬ IsUnit (w + J) := by
        by_contra! hboth
        exact hprod_nil.not_isUnit (hboth.1.mul hboth.2)
      have hnil_of_not_unit : ∀ x ∈ A, ¬ IsUnit x → IsNilpotent x := by
        intro x hx hnu
        rw [Module.End.isUnit_iff, Function.Bijective,
          and_iff_left_of_imp LinearMap.injective_iff_surjective.mp, ← LinearMap.ker_eq_bot] at hnu
        obtain ⟨v, hv_ker, hv0⟩ := (Submodule.ne_bot_iff _).mp hnu
        obtain ⟨qx, kx, hqx_irr, hqx_mon, hminx⟩ := hprim x hx
        have hcoeff0 : (minpoly ℝ x).coeff 0 = 0 := by
          have haev_v : aeval x (minpoly ℝ x) v = 0 := by
            rw [minpoly.aeval ℝ x, LinearMap.zero_apply]
          have haev_c0 : ∀ p : ℝ[X], aeval x p v = p.coeff 0 • v := by
            intro p
            induction p using Polynomial.induction_on' with
            | add p q ihp ihq => simp [ihp, ihq, add_smul]
            | monomial n c =>
              cases n with
              | zero => simp [Algebra.algebraMap_eq_smul_one]
              | succ n =>
                simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, pow_succ,
                  mul_apply_eq_comp, LinearMap.mem_ker.mp hv_ker, map_zero]
                simp
          rw [haev_c0] at haev_v
          exact (smul_eq_zero.mp haev_v).resolve_right hv0
        have hdvd_X : X ∣ minpoly ℝ x := X_dvd_iff.mpr hcoeff0
        have hdvd_qx : X ∣ qx := Polynomial.irreducible_X.prime.dvd_of_dvd_pow (hminx ▸ hdvd_X)
        have hqx_eq_X : qx = X := by
          obtain ⟨u, hu⟩ := hdvd_qx
          have hu_unit : IsUnit u := by
            rcases hqx_irr.isUnit_or_isUnit hu with hX | hu'
            · exact absurd hX not_isUnit_X
            · exact hu'
          have hdeg_u := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
          have hu_eq1 : u = 1 := by
            have hc := congrArg leadingCoeff hu
            rw [hqx_mon.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X,
              one_mul] at hc
            rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_u] at hc ⊢
            simp only [leadingCoeff_C] at hc
            rw [← hc, map_one]
          rw [hu, hu_eq1, mul_one]
        refine ⟨kx, ?_⟩
        have haev := minpoly.aeval ℝ x
        rw [hminx, hqx_eq_X, map_pow, aeval_X] at haev
        exact haev
      rcases hnot_both_unit with hnu1 | hnu2
      · have hnil1 := hnil_of_not_unit (w - J) (A.sub_mem hw_mem hJ_mem) hnu1
        refine ⟨α, γ, ?_⟩
        have heq : a - (α • 1 + γ • J) = γ • (w - J) := by
          dsimp [w]
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hγ_ne, one_smul, sub_sub]
        rw [heq]
        exact hnil1.smul γ
      · have hnil2 := hnil_of_not_unit (w + J) (A.add_mem hw_mem hJ_mem) hnu2
        refine ⟨α, -γ, ?_⟩
        have heq : a - (α • 1 + (-γ) • J) = γ • (w + J) := by
          dsimp [w]
          rw [smul_add, smul_smul, mul_inv_cancel₀ hγ_ne, one_smul, neg_smul, ← sub_eq_add_neg]
          abel
        rw [heq]
        exact hnil2.smul γ

end PrimaryRealSubalgebra

/-! ### 2. Real simultaneous block-triangular normal form -/

section RealNormalForm

private lemma exists_pow_mul_not_dvd {p q : ℝ[X]} (hq : 0 < q.natDegree) (hp : p ≠ 0) :
    ∃ (k : ℕ) (r : ℝ[X]), p = q ^ k * r ∧ ¬ q ∣ r := by
  suffices h : ∀ (d : ℕ) (p : ℝ[X]), p.natDegree = d → p ≠ 0 →
      ∃ (k : ℕ) (r : ℝ[X]), p = q ^ k * r ∧ ¬ q ∣ r from h p.natDegree p rfl hp
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hd hp0
    by_cases hdvd : q ∣ p
    · obtain ⟨p', rfl⟩ := hdvd
      have hq0 : q ≠ 0 := fun hq0 ↦ by simp [hq0] at hq
      have hp'0 : p' ≠ 0 := right_ne_zero_of_mul hp0
      have hdeg_lt : p'.natDegree < d := by
        rw [← hd, natDegree_mul hq0 hp'0]
        omega
      obtain ⟨k, r, hr_eq, hr_ndvd⟩ := ih p'.natDegree hdeg_lt p' rfl hp'0
      refine ⟨k + 1, r, ?_, hr_ndvd⟩
      rw [hr_eq, pow_succ', mul_assoc]
    · exact ⟨0, p, by simp, hdvd⟩

private lemma isPrimaryRealSubalgebra_of_not_split {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    (A : Subalgebra ℝ (Module.End ℝ V))
    (hnsplit : ∀ a₀ ∈ A, ∀ p₁ p₂ : ℝ[X],
      IsCoprime p₁ p₂ → aeval a₀ (p₁ * p₂) = 0 → aeval a₀ p₁ = 0 ∨ aeval a₀ p₂ = 0) :
    ∀ a ∈ A, ∃ (q : ℝ[X]) (k : ℕ), Irreducible q ∧ q.Monic ∧ minpoly ℝ a = q ^ k := by
  intro a ha
  let μ : ℝ[X] := minpoly ℝ a
  have hint : IsIntegral ℝ a := Algebra.IsIntegral.isIntegral a
  have hμ_ne : μ ≠ 0 := minpoly.ne_zero hint
  have hμ_mon : μ.Monic := minpoly.monic hint
  have hμ_pos : 0 < μ.natDegree := minpoly.natDegree_pos hint
  have hμ_nu : ¬ IsUnit μ := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨q₀, hq₀_irr, hq₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hμ_nu hμ_ne
  let c : ℝ := q₀.leadingCoeff⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hq₀_irr.ne_zero)
  let q : ℝ[X] := C c * q₀
  have hq_mon : q.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hq₀_irr.ne_zero)]
  have hq_irr : Irreducible q := by
    have hu : IsUnit (C c) := isUnit_C.mpr (Ne.isUnit hc_ne)
    let u : ℝ[X]ˣ := hu.unit
    refine (Associated.irreducible_iff ⟨u⁻¹, ?_⟩).mpr hq₀_irr
    have hspec : (u : ℝ[X]) = C c := hu.unit_spec
    dsimp [q]
    rw [mul_right_comm, ← hspec, Units.mul_inv, one_mul]
  have hq_dvd : q ∣ μ := dvd_trans (C_mul_dvd hc_ne |>.mpr dvd_rfl) hq₀_dvd
  obtain ⟨k, r, hμ_eq, hr_ndvd⟩ := exists_pow_mul_not_dvd hq_irr.natDegree_pos hμ_ne
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq0 : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk_eq0, pow_zero, one_mul] at hμ_eq
    exact hr_ndvd (hμ_eq ▸ hq_dvd)
  have hcop : IsCoprime (q ^ k) r :=
    (hq_irr.coprime_iff_not_dvd.mpr hr_ndvd).pow_left
  have haev_mul : aeval a (q ^ k * r) = 0 := by
    rw [← hμ_eq]
    exact minpoly.aeval ℝ a
  have hr_ne0 : r ≠ 0 := fun hr0 ↦ hμ_ne (by simp [hμ_eq, hr0])
  have hr_deg0 : r.natDegree = 0 := by
    by_contra hr_pos
    have hdeg_sum : (minpoly ℝ a).natDegree = (q ^ k).natDegree + r.natDegree := by
      change μ.natDegree = (q ^ k).natDegree + r.natDegree
      rw [hμ_eq, natDegree_mul (pow_ne_zero _ hq_irr.ne_zero) hr_ne0]
    have hqk_pos : 0 < (q ^ k).natDegree := by
      rw [natDegree_pow]
      exact Nat.mul_pos hk_pos hq_irr.natDegree_pos
    have hqk_ne : aeval a (q ^ k) ≠ 0 := fun h0 ↦ by
      have hd := minpoly.dvd ℝ a h0
      have hle := natDegree_le_of_dvd hd (pow_ne_zero _ hq_irr.ne_zero)
      omega
    have hr_ne : aeval a r ≠ 0 := fun h0 ↦ by
      have hd := minpoly.dvd ℝ a h0
      have hle := natDegree_le_of_dvd hd hr_ne0
      omega
    rcases hnsplit a ha (q ^ k) r hcop haev_mul with h1 | h2
    · exact hqk_ne h1
    · exact hr_ne h2
  have hr_eq1 : r = 1 := by
    have hrC := Polynomial.eq_C_of_natDegree_eq_zero hr_deg0
    have hlc := congrArg leadingCoeff hμ_eq
    rw [hμ_mon.leadingCoeff, leadingCoeff_mul, (hq_mon.pow k).leadingCoeff, one_mul, hrC,
      leadingCoeff_C] at hlc
    rw [hrC, ← hlc, map_one]
  refine ⟨q, k, hq_irr, hq_mon, ?_⟩
  dsimp only [μ] at hμ_eq
  rw [hμ_eq, hr_eq1, mul_one]

/-- For a compatible `ℂ`-vector space `V` and a `ℂ`-basis `w : Module.Basis (Fin m) ℂ V`, the
real matrix of `f.restrictScalars ℝ` in the induced `ℝ`-basis `(w_i, I • w_i)` equals
`PaperLib.Matrix.complexToRealBlockHom m (LinearMap.toMatrix w w f)`. -/
theorem toMatrix_complex_basis_eq_complexToRealBlockHom {V : Type*}
    [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
    {m : ℕ} (w : Module.Basis (Fin m) ℂ V) (f : Module.End ℂ V) :
    let b : Module.Basis (Fin (2 * m)) ℝ V :=
      (Complex.basisOneI.smulTower w).reindex
        ((Equiv.prodComm (Fin 2) (Fin m)).trans (twoMulEquiv m))
    LinearMap.toMatrix b b (f.restrictScalars ℝ) =
      complexToRealBlockHom m (LinearMap.toMatrix w w f) := by
  intro b
  ext r s
  obtain ⟨⟨i, a⟩, rfl⟩ := (twoMulEquiv m).surjective r
  obtain ⟨⟨j, c⟩, rfl⟩ := (twoMulEquiv m).surjective s
  rw [LinearMap.toMatrix_apply, complexToRealBlockHom_apply]
  have hb_apply (idx : Fin m) (d : Fin 2) :
      b (twoMulEquiv m (idx, d)) = Complex.basisOneI d • w idx := by
    change ((Complex.basisOneI.smulTower w).reindex
      ((Equiv.prodComm (Fin 2) (Fin m)).trans (twoMulEquiv m)))
      (((Equiv.prodComm (Fin 2) (Fin m)).trans (twoMulEquiv m)) (d, idx)) = _
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.smulTower_apply]
  have hrepr_apply (v : V) (idx : Fin m) (d : Fin 2) :
      b.repr v (twoMulEquiv m (idx, d)) = Complex.basisOneI.repr (w.repr v idx) d := by
    have hidx : ((Equiv.prodComm (Fin 2) (Fin m)).trans (twoMulEquiv m)).symm
        (twoMulEquiv m (idx, d)) = (d, idx) := by
      rw [Equiv.symm_trans_apply, Equiv.symm_apply_apply]
      rfl
    simp only [b, Module.Basis.repr_reindex_apply, hidx, Module.Basis.smulTower_repr]
  rw [hrepr_apply, hb_apply]
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue]
    have h1 : Complex.basisOneI (0 : Fin 2) = 1 := by simp
    rw [h1, one_smul]
    change Complex.basisOneI.repr (w.repr (f (w j)) i) a =
      rotMat (LinearMap.toMatrix w w f i j).re (LinearMap.toMatrix w w f i j).im a 0
    rw [← LinearMap.toMatrix_apply]
    fin_cases a <;> simp [rotMat_apply]
  · simp only [Fin.mk_one, Fin.isValue]
    have hI : Complex.basisOneI (1 : Fin 2) = Complex.I := by simp
    rw [hI]
    change Complex.basisOneI.repr (w.repr (f (Complex.I • w j)) i) a =
      rotMat (LinearMap.toMatrix w w f i j).re (LinearMap.toMatrix w w f i j).im a 1
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, ← LinearMap.toMatrix_apply]
    fin_cases a <;> simp [rotMat_apply]

private noncomputable def realBasisOfComplex {V : Type*}
    [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
    {m : ℕ} (w : Module.Basis (Fin m) ℂ V) : Module.Basis (Fin (2 * m)) ℝ V :=
  (Complex.basisOneI.smulTower w).reindex
    ((Equiv.prodComm (Fin 2) (Fin m)).trans (twoMulEquiv m))

private lemma exists_real_basis_ayadiMarzouguiRealSubring_of_complex {W : Type*}
    [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    {n : ℕ} (hn : Module.finrank ℝ W = n) (hn_pos : 0 < n)
    (G : Set (Module.End ℝ W)) (hG_comm : ∀ f ∈ G, ∀ g ∈ G, Commute f g)
    (hG_smul_I : ∀ f ∈ G, ∀ v : W, f (Complex.I • v) = Complex.I • f v)
    (hG_complex : ∀ f ∈ G, ∃ α β : ℝ,
      IsNilpotent (f - (α • (1 : Module.End ℝ W) +
        β • (LinearMap.lsmul ℂ W Complex.I).restrictScalars ℝ))) :
    ∃ (η₁ η₂ : List ℕ) (_hη : η₁.sum + 2 * η₂.sum = n)
      (b : Module.Basis (Fin (η₁.sum + 2 * η₂.sum)) ℝ W),
      (∀ m ∈ η₁, 0 < m) ∧ (∀ m ∈ η₂, 0 < m) ∧
      ∀ f ∈ G, LinearMap.toMatrix b b f ∈ ayadiMarzouguiRealSubring η₁ η₂ := by
  have : FiniteDimensional ℂ W := Module.Finite.of_restrictScalars_finite ℝ ℂ W
  let m : ℕ := Module.finrank ℂ W
  have hm_dim : 2 * m = n := by
    have hfr : Module.finrank ℝ W = 2 * Module.finrank ℂ W :=
      TauCeti.finrank_real_eq_two_mul_finrank_complex
    omega
  have hm_pos : 0 < m := by omega
  let liftC : ∀ f ∈ G, Module.End ℂ W := fun f hf ↦
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun z v ↦ by
        simp only [RingHom.id_apply]
        have hdecomp : ∀ w : W, z • w = z.re • w + z.im • (Complex.I • w) := fun w ↦ by
          conv_lhs => rw [← Complex.re_add_im z]
          rw [add_smul, mul_smul]
          exact congrArg₂ (· + ·) (algebraMap_smul ℂ z.re w)
            (algebraMap_smul ℂ z.im (Complex.I • w))
        rw [hdecomp v, f.map_add, f.map_smul, f.map_smul, hG_smul_I f hf v, ← hdecomp (f v)] }
  let z_of : ∀ f ∈ G, ℂ := fun f hf ↦
    ⟨Classical.choose (hG_complex f hf),
     Classical.choose (Classical.choose_spec (hG_complex f hf))⟩
  have hz_nil : ∀ (f : Module.End ℝ W) (hf : f ∈ G),
      IsNilpotent (liftC f hf - z_of f hf • (1 : Module.End ℂ W)) := by
    intro f hf
    obtain ⟨N, hN⟩ := Classical.choose_spec (Classical.choose_spec (hG_complex f hf))
    refine ⟨N, ?_⟩
    ext v
    have hdiff : ∀ v : W, (liftC f hf - z_of f hf • (1 : Module.End ℂ W)) v =
        (f - (Classical.choose (hG_complex f hf) • (1 : Module.End ℝ W) +
          Classical.choose (Classical.choose_spec (hG_complex f hf)) •
            (LinearMap.lsmul ℂ W Complex.I).restrictScalars ℝ)) v := by
      intro v
      change f v - z_of f hf • v = f v -
        (Classical.choose (hG_complex f hf) • v +
          Classical.choose (Classical.choose_spec (hG_complex f hf)) • (Complex.I • v))
      congr 1
      rw [← Complex.re_add_im (z_of f hf), add_smul, mul_smul]
      exact congrArg₂ (· + ·) (algebraMap_smul ℂ (z_of f hf).re v)
        (algebraMap_smul ℂ (z_of f hf).im (Complex.I • v))
    have hpow : ∀ r : ℕ, ((liftC f hf - z_of f hf • (1 : Module.End ℂ W)) ^ r) v =
        ((f - (Classical.choose (hG_complex f hf) • (1 : Module.End ℝ W) +
          Classical.choose (Classical.choose_spec (hG_complex f hf)) •
            (LinearMap.lsmul ℂ W Complex.I).restrictScalars ℝ)) ^ r) v := by
      intro r
      induction r with
      | zero => rfl
      | succ r ihr =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        exact (congrArg (liftC f hf - z_of f hf • (1 : Module.End ℂ W)) ihr).trans (hdiff _)
    rw [hpow, hN, LinearMap.zero_apply]
    rfl
  let G_nilC : Set (Module.End ℂ W) :=
    {g | ∃ f ∈ G, ∃ hf : f ∈ G, liftC f hf - z_of f hf • (1 : Module.End ℂ W) = g}
  have hG_nilC_comm : ∀ g₁ ∈ G_nilC, ∀ g₂ ∈ G_nilC, Commute g₁ g₂ := by
    rintro _ ⟨f₁, hf₁, _, rfl⟩ _ ⟨f₂, hf₂, _, rfl⟩
    have h12 : Commute (liftC f₁ hf₁) (liftC f₂ hf₂) := by
      ext v
      exact LinearMap.congr_fun (hG_comm f₁ hf₁ f₂ hf₂) v
    exact (h12.sub_right ((Commute.one_right (liftC f₁ hf₁)).smul_right _)).sub_left
      (((Commute.one_left (liftC f₂ hf₂)).smul_left _).sub_right
        (((Commute.one_left (1 : Module.End ℂ W)).smul_left _).smul_right _))
  have hG_nilC_nil : ∀ g ∈ G_nilC, IsNilpotent g := by
    rintro _ ⟨f, hf, _, rfl⟩
    exact hz_nil f hf
  obtain ⟨w₀, hw₀⟩ :=
    exists_basis_strictlyLowerTriangular_of_commute_of_isNilpotent
      G_nilC hG_nilC_comm hG_nilC_nil
  let η₁ : List ℕ := []
  let η₂ : List ℕ := [m]
  have hη : η₁.sum + 2 * η₂.sum = n := by simp [η₁, η₂, hm_dim]
  let b_raw : Module.Basis (Fin (2 * m)) ℝ W := realBasisOfComplex w₀
  let b : Module.Basis (Fin (η₁.sum + 2 * η₂.sum)) ℝ W :=
    b_raw.reindex (finCongr (hm_dim.trans hη.symm))
  refine ⟨η₁, η₂, hη, b, ?_, fun k hk ↦ ?_, fun f hf ↦ ?_⟩
  · intro _ hm; simp [η₁] at hm
  · simp only [η₂, List.mem_singleton] at hk
    exact hk ▸ hm_pos
  · have hC_mem :
        LinearMap.toMatrix w₀ w₀ (liftC f hf) ∈ constDiagLowerTriangularSubring m ℂ := by
      rw [mem_constDiagLowerTriangularSubring]
      have hnil_mat : ∀ i j : Fin m, i ≤ j →
          LinearMap.toMatrix w₀ w₀ (liftC f hf - z_of f hf • (1 : Module.End ℂ W)) i j = 0 :=
        hw₀ (liftC f hf - z_of f hf • (1 : Module.End ℂ W)) ⟨f, hf, hf, rfl⟩
      have hdecomp : LinearMap.toMatrix w₀ w₀ (liftC f hf) =
          LinearMap.toMatrix w₀ w₀ (liftC f hf - z_of f hf • (1 : Module.End ℂ W)) +
            z_of f hf • (1 : Matrix (Fin m) (Fin m) ℂ) := by
        rw [map_sub, map_smul, LinearMap.toMatrix_one, sub_add_cancel]
      refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
      · rw [hdecomp, _root_.Matrix.add_apply, _root_.Matrix.smul_apply, smul_eq_mul,
          hnil_mat i j hij.le, _root_.Matrix.one_apply_ne hij.ne, mul_zero, add_zero]
      · rw [hdecomp, _root_.Matrix.add_apply, _root_.Matrix.add_apply,
          _root_.Matrix.smul_apply, _root_.Matrix.smul_apply,
          smul_eq_mul, smul_eq_mul, hnil_mat i i le_rfl, hnil_mat j j le_rfl,
          _root_.Matrix.one_apply_eq, _root_.Matrix.one_apply_eq]
    have hR_raw : LinearMap.toMatrix b_raw b_raw f ∈ realComplexBlockSubring m := by
      have hres : (liftC f hf).restrictScalars ℝ = f := by
        ext v; rfl
      dsimp only [b_raw, realBasisOfComplex]
      rw [← hres, toMatrix_complex_basis_eq_complexToRealBlockHom w₀ (liftC f hf)]
      exact mem_realComplexBlockSubring.mpr ⟨_, hC_mem, rfl⟩
    let blk : ∀ j : Fin η₂.length,
        Matrix (Fin (2 * η₂[j])) (Fin (2 * η₂[j])) ℝ := fun _ ↦
      reindex (finCongr (by simp [η₂])) (finCongr (by simp [η₂]))
        (LinearMap.toMatrix b_raw b_raw f)
    refine mem_ayadiMarzouguiRealSubring.mpr
      ⟨fun i ↦ Fin.elim0 i, blk, fun i ↦ Fin.elim0 i, fun j ↦ ?_, ?_⟩
    · rcases j with ⟨_ | j, hj_lt⟩
      swap
      · simp [η₂] at hj_lt
      exact hR_raw
    · ext r s
      have hr_ge : η₁.sum ≤ r.1 := by simp [η₁]
      have hs_ge : η₁.sum ≤ s.1 := by simp [η₁]
      have hr_lt : r.1 - η₁.sum < 2 * η₂.sum := by have := r.isLt; omega
      have hs_lt : s.1 - η₁.sum < 2 * η₂.sum := by have := s.isLt; omega
      have hr_eq : r = Fin.natAdd η₁.sum ⟨r.1 - η₁.sum, hr_lt⟩ := Fin.ext (by simp [η₁])
      have hs_eq : s = Fin.natAdd η₁.sum ⟨s.1 - η₁.sum, hs_lt⟩ := Fin.ext (by simp [η₁])
      rw [hr_eq, hs_eq]
      simp only [ayadiMarzouguiRealHom_def, reindex_apply, submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂]
      obtain ⟨⟨j, u⟩, hj⟩ := (realBlockDiagIndexEquiv η₂).surjective ⟨r.1 - η₁.sum, hr_lt⟩
      obtain ⟨⟨j', v⟩, hj'⟩ := (realBlockDiagIndexEquiv η₂).surjective ⟨s.1 - η₁.sum, hs_lt⟩
      rcases j with ⟨_ | j, hj_lt⟩
      swap
      · simp [η₂] at hj_lt
      rcases j' with ⟨_ | j', hj'_lt⟩
      swap
      · simp [η₂] at hj'_lt
      rw [← hj, ← hj', (realBlockDiagIndexEquiv η₂).symm_apply_apply,
        (realBlockDiagIndexEquiv η₂).symm_apply_apply, blockDiagonal'_apply_eq]
      simp only [blk, b, reindex_apply, submatrix_apply, LinearMap.toMatrix_apply,
        Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply]
      have hi_eq : (finCongr (hm_dim.trans hη.symm)).symm
          (Fin.natAdd η₁.sum ((realBlockDiagIndexEquiv η₂) ⟨⟨0, hj_lt⟩, u⟩)) =
          (finCongr (by simp [η₂])).symm u := by
        apply Fin.ext
        change η₁.sum + ((realBlockDiagIndexEquiv η₂) ⟨⟨0, hj_lt⟩, u⟩).1 = u.1
        simp [η₁, realBlockDiagIndexEquiv_def, finSigmaFinEquiv_apply]
      have hj_eq : (finCongr (hm_dim.trans hη.symm)).symm
          (Fin.natAdd η₁.sum ((realBlockDiagIndexEquiv η₂) ⟨⟨0, hj'_lt⟩, v⟩)) =
          (finCongr (by simp [η₂])).symm v := by
        apply Fin.ext
        change η₁.sum + ((realBlockDiagIndexEquiv η₂) ⟨⟨0, hj'_lt⟩, v⟩).1 = v.1
        simp [η₁, realBlockDiagIndexEquiv_def, finSigmaFinEquiv_apply]
      rw [hi_eq, hj_eq]

/-- Any pairwise commuting family of endomorphisms of a finite-dimensional real vector space
admits an `ℝ`-basis in which every endomorphism belongs to
`PaperLib.Matrix.ayadiMarzouguiRealSubring η₁ η₂`. -/
theorem exists_basis_ayadiMarzouguiRealSubring {V : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (F : Set (Module.End ℝ V)) (hcomm : ∀ f ∈ F, ∀ g ∈ F, Commute f g) :
    ∃ (η₁ η₂ : List ℕ) (_hη : η₁.sum + 2 * η₂.sum = Module.finrank ℝ V)
      (b : Module.Basis (Fin (η₁.sum + 2 * η₂.sum)) ℝ V),
      (∀ m ∈ η₁, 0 < m) ∧ (∀ m ∈ η₂, 0 < m) ∧
      ∀ f ∈ F, LinearMap.toMatrix b b f ∈ ayadiMarzouguiRealSubring η₁ η₂ := by
  classical
  suffices h : ∀ (n : ℕ) (W : Type _) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W],
      Module.finrank ℝ W = n →
      ∀ (G : Set (Module.End ℝ W)), (∀ f ∈ G, ∀ g ∈ G, Commute f g) →
      ∃ (η₁ η₂ : List ℕ) (_hη : η₁.sum + 2 * η₂.sum = n)
        (b : Module.Basis (Fin (η₁.sum + 2 * η₂.sum)) ℝ W),
        (∀ m ∈ η₁, 0 < m) ∧ (∀ m ∈ η₂, 0 < m) ∧
        ∀ f ∈ G, LinearMap.toMatrix b b f ∈ ayadiMarzouguiRealSubring η₁ η₂ by
    exact h (Module.finrank ℝ V) V rfl F hcomm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ hn G hG_comm
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : Subsingleton W := Module.finrank_zero_iff.mp hn
      have : IsEmpty (Fin ([].sum + 2 * [].sum)) := ⟨fun i ↦ by have := i.isLt; simp at this⟩
      let e0 : PEmpty.{1} ≃ Fin ([].sum + 2 * [].sum) := Equiv.equivOfIsEmpty PEmpty.{1} _
      refine ⟨[], [], rfl, (Module.Basis.empty W).reindex e0, ?_, ?_, fun f _ ↦ ?_⟩
      · intro _ hm; cases hm
      · intro _ hm; cases hm
      · refine mem_ayadiMarzouguiRealSubring.mpr ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j,
          fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, ?_⟩
        ext i; exact Fin.elim0 i
    · have : Nontrivial W := Module.finrank_pos_iff.mp (hn ▸ hn_pos)
      let A : Subalgebra ℝ (Module.End ℝ W) := Algebra.adjoin ℝ G
      have hA_comm : ∀ a ∈ A, ∀ b ∈ A, Commute a b := by
        intro a ha b hb
        have h1 : ∀ x ∈ A, ∀ g ∈ G, Commute x g := by
          intro x hx g hg
          refine Algebra.adjoin_induction (fun y hy ↦ hG_comm y hy g hg)
            (fun r ↦ Algebra.commute_algebraMap_left r g)
            (fun u v _ _ ihu ihv ↦ ihu.add_left ihv)
            (fun u v _ _ ihu ihv ↦ ihu.mul_left ihv) hx
        refine Algebra.adjoin_induction (fun y hy ↦ h1 a ha y hy)
          (fun r ↦ Algebra.commute_algebraMap_right r a)
          (fun u v _ _ ihu ihv ↦ ihu.add_right ihv)
          (fun u v _ _ ihu ihv ↦ ihu.mul_right ihv) hb
      by_cases hsplit : ∃ a₀ ∈ A, ∃ p₁ p₂ : ℝ[X],
          IsCoprime p₁ p₂ ∧ aeval a₀ (p₁ * p₂) = 0 ∧ aeval a₀ p₁ ≠ 0 ∧ aeval a₀ p₂ ≠ 0
      · obtain ⟨a₀, ha₀, p₁, p₂, hp, hkill, hp₁, hp₂⟩ := hsplit
        obtain ⟨hcompl, hne₁, _, hne₂, _, hinv₁, hinv₂⟩ :=
          isCompl_ker_aeval_of_isCoprime_of_commute (A : Set _) hA_comm ha₀ hp hkill hp₁ hp₂
        let W₁ := LinearMap.ker (aeval a₀ p₁)
        let W₂ := LinearMap.ker (aeval a₀ p₂)
        have hdim_sum : Module.finrank ℝ W₁ + Module.finrank ℝ W₂ = n := by
          rw [Submodule.finrank_add_eq_of_isCompl hcompl, hn]
        have hdim₁_pos : 0 < Module.finrank ℝ W₁ :=
          Nat.pos_of_ne_zero fun h0 ↦ hne₁ (Submodule.finrank_eq_zero.mp h0)
        have hdim₂_pos : 0 < Module.finrank ℝ W₂ :=
          Nat.pos_of_ne_zero fun h0 ↦ hne₂ (Submodule.finrank_eq_zero.mp h0)
        have hG_inv₁ : ∀ f ∈ G, ∀ x ∈ W₁, f x ∈ W₁ := fun f hf ↦
          hinv₁ f (Algebra.subset_adjoin hf)
        have hG_inv₂ : ∀ f ∈ G, ∀ x ∈ W₂, f x ∈ W₂ := fun f hf ↦
          hinv₂ f (Algebra.subset_adjoin hf)
        let G₁ : Set (Module.End ℝ W₁) := {g | ∃ f ∈ G, ∃ h : ∀ x ∈ W₁, f x ∈ W₁, f.restrict h = g}
        let G₂ : Set (Module.End ℝ W₂) := {g | ∃ f ∈ G, ∃ h : ∀ x ∈ W₂, f x ∈ W₂, f.restrict h = g}
        have hG₁_comm : ∀ g₁ ∈ G₁, ∀ g₂ ∈ G₁, Commute g₁ g₂ := by
          rintro _ ⟨f₁, hf₁, h₁, rfl⟩ _ ⟨f₂, hf₂, h₂, rfl⟩
          refine LinearMap.ext fun x ↦ Subtype.ext ?_
          exact LinearMap.congr_fun (hG_comm f₁ hf₁ f₂ hf₂) x.1
        have hG₂_comm : ∀ g₁ ∈ G₂, ∀ g₂ ∈ G₂, Commute g₁ g₂ := by
          rintro _ ⟨f₁, hf₁, h₁, rfl⟩ _ ⟨f₂, hf₂, h₂, rfl⟩
          refine LinearMap.ext fun x ↦ Subtype.ext ?_
          exact LinearMap.congr_fun (hG_comm f₁ hf₁ f₂ hf₂) x.1
        obtain ⟨η₁₁, η₂₁, hη₁, b₁, hpos₁₁, hpos₂₁, hb₁⟩ :=
          ih (Module.finrank ℝ W₁) (by omega) W₁ rfl G₁ hG₁_comm
        obtain ⟨η₁₂, η₂₂, hη₂, b₂, hpos₁₂, hpos₂₂, hb₂⟩ :=
          ih (Module.finrank ℝ W₂) (by omega) W₂ rfl G₂ hG₂_comm
        let eV : (W₁ × W₂) ≃ₗ[ℝ] W := Submodule.prodEquivOfIsCompl W₁ W₂ hcompl
        let eIdx := realAppendEquiv η₁₁ η₂₁ η₁₂ η₂₂
        let b : Module.Basis (Fin ((η₁₁ ++ η₁₂).sum + 2 * (η₂₁ ++ η₂₂).sum)) ℝ W :=
          ((b₁.prod b₂).map eV).reindex eIdx
        have hsum_eq : (η₁₁ ++ η₁₂).sum + 2 * (η₂₁ ++ η₂₂).sum = n := by
          rw [List.sum_append, List.sum_append]
          omega
        refine ⟨η₁₁ ++ η₁₂, η₂₁ ++ η₂₂, hsum_eq, b, ?_, ?_, fun f hf ↦ ?_⟩
        · intro m hm
          rcases List.mem_append.mp hm with hm₁ | hm₂
          · exact hpos₁₁ m hm₁
          · exact hpos₁₂ m hm₂
        · intro m hm
          rcases List.mem_append.mp hm with hm₁ | hm₂
          · exact hpos₂₁ m hm₁
          · exact hpos₂₂ m hm₂
        · have hfb := toMatrix_compl_basis_eq_fromBlocks hcompl b₁ b₂ f
            (hG_inv₁ f hf) (hG_inv₂ f hf)
          have hmat : LinearMap.toMatrix b b f =
              reindex eIdx eIdx
                (fromBlocks (LinearMap.toMatrix b₁ b₁ (f.restrict (hG_inv₁ f hf))) 0 0
                  (LinearMap.toMatrix b₂ b₂ (f.restrict (hG_inv₂ f hf)))) := by
            have hre : LinearMap.toMatrix b b f =
                reindex eIdx eIdx
                  (LinearMap.toMatrix ((b₁.prod b₂).map eV) ((b₁.prod b₂).map eV) f) := by
              ext i j
              simp only [b, LinearMap.toMatrix_apply, Module.Basis.reindex_apply,
                Module.Basis.repr_reindex_apply, reindex_apply, submatrix_apply]
            rw [hre, hfb]
          rw [hmat]
          exact ayadiMarzouguiRealHom_append η₁₁ η₂₁ η₁₂ η₂₂ _
            (hb₁ _ ⟨f, hf, hG_inv₁ f hf, rfl⟩) _ (hb₂ _ ⟨f, hf, hG_inv₂ f hf, rfl⟩)
      · push Not at hsplit
        have hprim : ∀ a ∈ A, ∃ (q : ℝ[X]) (k : ℕ), Irreducible q ∧ q.Monic ∧ minpoly ℝ a = q ^ k :=
          isPrimaryRealSubalgebra_of_not_split A fun a₀ ha₀ p₁ p₂ hp hkill ↦ by
            by_contra! hne
            exact hne.2 (hsplit a₀ ha₀ p₁ p₂ hp hkill hne.1)
        rcases exists_real_or_complex_decomp_of_isPrimaryRealSubalgebra A hA_comm hprim with
          hreal | ⟨J, hJ_mem, hJ_sq, _, hcomplex⟩
        · let α_of : ∀ f ∈ G, ℝ := fun f hf ↦ Classical.choose (hreal f (Algebra.subset_adjoin hf))
          have hα_nil : ∀ (f : Module.End ℝ W) (hf : f ∈ G), IsNilpotent (f - α_of f hf • 1) :=
            fun f hf ↦ Classical.choose_spec (hreal f (Algebra.subset_adjoin hf))
          let G_nil : Set (Module.End ℝ W) := {g | ∃ f ∈ G, ∃ hf : f ∈ G, f - α_of f hf • 1 = g}
          have hG_nil_comm : ∀ g₁ ∈ G_nil, ∀ g₂ ∈ G_nil, Commute g₁ g₂ := by
            rintro _ ⟨f₁, hf₁, _, rfl⟩ _ ⟨f₂, hf₂, _, rfl⟩
            exact ((hG_comm f₁ hf₁ f₂ hf₂).sub_right ((Commute.one_right f₁).smul_right _)).sub_left
              (((Commute.one_left f₂).smul_left _).sub_right
                (((Commute.one_left (1 : Module.End ℝ W)).smul_left _).smul_right _))
          have hG_nil_nil : ∀ g ∈ G_nil, IsNilpotent g := by
            rintro _ ⟨f, hf, _, rfl⟩
            exact hα_nil f hf
          obtain ⟨b₀, hb₀⟩ :=
            exists_basis_strictlyLowerTriangular_of_commute_of_isNilpotent
              G_nil hG_nil_comm hG_nil_nil
          let η₁ : List ℕ := [n]
          let η₂ : List ℕ := []
          have hη : η₁.sum + 2 * η₂.sum = n := by simp [η₁, η₂]
          let b : Module.Basis (Fin (η₁.sum + 2 * η₂.sum)) ℝ W :=
            b₀.reindex (finCongr (hn.trans hη.symm))
          refine ⟨η₁, η₂, hη, b, ?_, ?_, fun f hf ↦ ?_⟩
          · intro m hm
            simp only [η₁, List.mem_singleton] at hm
            exact hm ▸ hn_pos
          · intro _ hm; simp [η₂] at hm
          · let M_nil := LinearMap.toMatrix b₀ b₀ (f - α_of f hf • 1)
            have hM_nil : ∀ i j : Fin (Module.finrank ℝ W), i ≤ j → M_nil i j = 0 :=
              hb₀ _ ⟨f, hf, hf, rfl⟩
            have hM_f : LinearMap.toMatrix b₀ b₀ f = M_nil + α_of f hf • (1 : Matrix _ _ ℝ) := by
              dsimp [M_nil]
              rw [map_sub, map_smul, LinearMap.toMatrix_one, sub_add_cancel]
            let blk : ∀ i : Fin η₁.length, Matrix (Fin η₁[i]) (Fin η₁[i]) ℝ := fun _ ↦
              reindex (finCongr (hn.trans (by simp [η₁])))
                (finCongr (hn.trans (by simp [η₁]))) (LinearMap.toMatrix b₀ b₀ f)
            refine mem_ayadiMarzouguiRealSubring.mpr
              ⟨blk, fun j ↦ Fin.elim0 j, fun i ↦ ?_, fun j ↦ Fin.elim0 j, ?_⟩
            · rw [mem_constDiagLowerTriangularSubring]
              refine ⟨fun r s hrs ↦ ?_, fun r s ↦ ?_⟩
              · simp only [blk, reindex_apply, submatrix_apply, hM_f, _root_.Matrix.add_apply,
                  _root_.Matrix.smul_apply, smul_eq_mul]
                rw [hM_nil _ _ hrs.le, _root_.Matrix.one_apply_ne (by simpa using hrs.ne),
                  mul_zero, add_zero]
              · simp only [blk, reindex_apply, submatrix_apply, hM_f, _root_.Matrix.add_apply,
                  _root_.Matrix.smul_apply, smul_eq_mul]
                rw [hM_nil _ _ le_rfl, hM_nil _ _ le_rfl, _root_.Matrix.one_apply_eq,
                  _root_.Matrix.one_apply_eq]
            · ext r s
              have hr_lt : r.1 < η₁.sum := by have := r.isLt; simp [η₂] at this; omega
              have hs_lt : s.1 < η₁.sum := by have := s.isLt; simp [η₂] at this; omega
              have hr_eq : r = Fin.castAdd (2 * η₂.sum) ⟨r.1, hr_lt⟩ := Fin.ext rfl
              have hs_eq : s = Fin.castAdd (2 * η₂.sum) ⟨s.1, hs_lt⟩ := Fin.ext rfl
              rw [hr_eq, hs_eq]
              simp only [ayadiMarzouguiRealHom_def, reindex_apply, submatrix_apply,
                finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁]
              obtain ⟨⟨i, u⟩, hi⟩ := (blockDiagIndexEquiv η₁).surjective ⟨r.1, hr_lt⟩
              obtain ⟨⟨i', v⟩, hj⟩ := (blockDiagIndexEquiv η₁).surjective ⟨s.1, hs_lt⟩
              rcases i with ⟨_ | i, hi_lt⟩
              swap
              · simp [η₁] at hi_lt
              rcases i' with ⟨_ | i', hi'_lt⟩
              swap
              · simp [η₁] at hi'_lt
              rw [← hi, ← hj, blockDiagListHom_apply_eq]
              simp only [blk, b, reindex_apply, submatrix_apply, LinearMap.toMatrix_apply,
                Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply]
              have hi_eq : (finCongr (hn.trans hη.symm)).symm
                  (Fin.castAdd (2 * η₂.sum) ((blockDiagIndexEquiv η₁) ⟨⟨0, hi_lt⟩, u⟩)) =
                  (finCongr (hn.trans (by simp [η₁]))).symm u := by
                ext; simp [blockDiagIndexEquiv_def, finSigmaFinEquiv_apply]
              have hj_eq : (finCongr (hn.trans hη.symm)).symm
                  (Fin.castAdd (2 * η₂.sum) ((blockDiagIndexEquiv η₁) ⟨⟨0, hi'_lt⟩, v⟩)) =
                  (finCongr (hn.trans (by simp [η₁]))).symm v := by
                ext; simp [blockDiagIndexEquiv_def, finSigmaFinEquiv_apply]
              rw [hi_eq, hj_eq]
        · have hJ_mul : J * J = -1 := by rwa [← sq]
          let modC : Module ℂ W := Module.compHom W (Complex.liftAux J hJ_mul).toRingHom
          have htower : @IsScalarTower ℝ ℂ W _ modC.toDistribMulAction.toSMul _ := by
            refine @IsScalarTower.mk ℝ ℂ W _ modC.toDistribMulAction.toSMul _ fun r z v ↦ ?_
            change Complex.liftAux J hJ_mul (r • z) v = r • (Complex.liftAux J hJ_mul z v)
            rw [map_smul, LinearMap.smul_apply]
          refine @exists_real_basis_ayadiMarzouguiRealSubring_of_complex W _ _ modC htower _
            n hn hn_pos G hG_comm
            (fun f hf v ↦ by
              change f (Complex.liftAux J hJ_mul Complex.I v) =
                Complex.liftAux J hJ_mul Complex.I (f v)
              simp only [Complex.liftAux_apply, Complex.I_re, Complex.I_im, one_smul, map_zero,
                zero_add]
              have hc := LinearMap.congr_fun (hA_comm f (Algebra.subset_adjoin hf) J hJ_mem) v
              simpa only [mul_apply_eq_comp] using hc)
            (fun f hf ↦ by
              obtain ⟨α, β, hnil⟩ := hcomplex f (Algebra.subset_adjoin hf)
              refine ⟨α, β, ?_⟩
              let _ : Module ℂ W := modC
              have hJ_eq : (LinearMap.lsmul ℂ W Complex.I).restrictScalars ℝ = J := by
                ext v
                change Complex.liftAux J hJ_mul Complex.I v = J v
                simp [Complex.liftAux_apply]
              rwa [hJ_eq])

/-- **Real Simultaneous Block-Triangular Normal Form**: for any pairwise commuting family `F`
of real `n × n` matrices, there exist lists `η₁, η₂` of positive integers with
`η₁.sum + 2 * η₂.sum = n` and `P : GL (Fin n) ℝ` conjugating every `A ∈ F` into
`PaperLib.Matrix.ayadiMarzouguiRealSubring η₁ η₂`. -/
theorem simultaneous_ayadiMarzouguiRealSubring (n : ℕ) (F : Set (Matrix (Fin n) (Fin n) ℝ))
    (hcomm : ∀ A ∈ F, ∀ B ∈ F, A * B = B * A) :
    ∃ (η₁ η₂ : List ℕ) (hη : η₁.sum + 2 * η₂.sum = n) (P : GL (Fin n) ℝ),
      (∀ m ∈ η₁, 0 < m) ∧ (∀ m ∈ η₂, 0 < m) ∧
      ∀ A ∈ F,
        reindex (finCongr hη.symm) (finCongr hη.symm)
          (((P⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * A *
            (P : Matrix (Fin n) (Fin n) ℝ)) ∈
            ayadiMarzouguiRealSubring η₁ η₂ := by
  let F_end : Set (Module.End ℝ (Fin n → ℝ)) := {f | ∃ A ∈ F, A.mulVecLin = f}
  have hF_comm : ∀ f ∈ F_end, ∀ g ∈ F_end, Commute f g := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    refine LinearMap.ext fun v ↦ ?_
    ext i
    change (A.mulVec (B.mulVec v)) i = (B.mulVec (A.mulVec v)) i
    rw [_root_.Matrix.mulVec_mulVec, hcomm A hA B hB, ← _root_.Matrix.mulVec_mulVec]
  obtain ⟨η₁, η₂, hη_dim, b, hpos₁, hpos₂, hb⟩ :=
    exists_basis_ayadiMarzouguiRealSubring F_end hF_comm
  have hη : η₁.sum + 2 * η₂.sum = n :=
    hη_dim.trans ((Module.finrank_pi ℝ).trans (Fintype.card_fin n))
  let e := Pi.basisFun ℝ (Fin n)
  let b' : Module.Basis (Fin n) ℝ (Fin n → ℝ) := b.reindex (finCongr hη)
  let P : GL (Fin n) ℝ :=
    ⟨e.toMatrix b', b'.toMatrix e, Module.Basis.toMatrix_mul_toMatrix_flip e b',
      Module.Basis.toMatrix_mul_toMatrix_flip b' e⟩
  refine ⟨η₁, η₂, hη, P, hpos₁, hpos₂, fun A hA ↦ ?_⟩
  have hconj :
      (((P⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * A * (P : Matrix (Fin n) (Fin n) ℝ)) =
        LinearMap.toMatrix b' b' A.mulVecLin := by
    change b'.toMatrix e * A * e.toMatrix b' = LinearMap.toMatrix b' b' A.mulVecLin
    have hAe : A * e.toMatrix b' = LinearMap.toMatrix b' e A.mulVecLin := by
      ext r j
      simp only [_root_.Matrix.mul_apply, Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply, e,
        _root_.Matrix.mulVecLin_apply]
      rfl
    rw [mul_assoc, hAe]
    ext i j
    simp only [_root_.Matrix.mul_apply, Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    calc
      ∑ k, b'.repr (e k) i * e.repr (A.mulVecLin (b' j)) k
          = (∑ k, e.repr (A.mulVecLin (b' j)) k • b'.repr (e k)) i := by
            simp [Finset.sum_apply, mul_comm]
      _ = b'.repr (∑ k, e.repr (A.mulVecLin (b' j)) k • e k) i := by
            rw [map_sum]; simp [map_smul]
      _ = b'.repr (A.mulVecLin (b' j)) i := by rw [e.sum_repr]
  have hreind : reindex (finCongr hη.symm) (finCongr hη.symm)
      (LinearMap.toMatrix b' b' A.mulVecLin) = LinearMap.toMatrix b b A.mulVecLin := by
    ext i j
    simp [b', LinearMap.toMatrix_apply]
  rw [hconj, hreind]
  exact hb A.mulVecLin ⟨A, hA, rfl⟩

/-- Specialization of `PaperLib.Matrix.simultaneous_ayadiMarzouguiRealSubring` to any commutative
submonoid `G ≤ Matrix (Fin n) (Fin n) ℝ`. -/
theorem simultaneous_ayadiMarzouguiRealSubring_submonoid (n : ℕ)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℝ))
    (hcomm : ∀ A ∈ G, ∀ B ∈ G, A * B = B * A) :
    ∃ (η₁ η₂ : List ℕ) (hη : η₁.sum + 2 * η₂.sum = n) (P : GL (Fin n) ℝ),
      (∀ m ∈ η₁, 0 < m) ∧ (∀ m ∈ η₂, 0 < m) ∧
      ∀ A ∈ G,
        reindex (finCongr hη.symm) (finCongr hη.symm)
          (((P⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * A *
            (P : Matrix (Fin n) (Fin n) ℝ)) ∈
            ayadiMarzouguiRealSubring η₁ η₂ :=
  simultaneous_ayadiMarzouguiRealSubring n (G : Set (Matrix (Fin n) (Fin n) ℝ)) hcomm

/-- Concrete positive and separation witness over `ℝ`: the `90°` planar rotation matrix
`rotMat 0 1` lies directly in `PaperLib.Matrix.ayadiMarzouguiRealSubring [] [1]` (with `P = 1`),
whereas it cannot be conjugated over `ℝ` into `PaperLib.Matrix.ayadiMarzouguiRealSubring η₁ []`
for any `η₁`. -/
private theorem simultaneous_ayadiMarzouguiRealSubring_rotation_witness :
    let R : Matrix (Fin 2) (Fin 2) ℝ := rotMat 0 1
    let hsum : ([].sum + 2 * [1].sum : ℕ) = 2 := rfl
    reindex (finCongr hsum.symm) (finCongr hsum.symm) R ∈
        ayadiMarzouguiRealSubring [] [1] ∧
      ∀ (η₁ : List ℕ) (hη₁ : η₁.sum + 2 * [].sum = 2) (P : GL (Fin 2) ℝ),
        reindex (finCongr hη₁.symm) (finCongr hη₁.symm)
          (((P⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * R *
            (P : Matrix (Fin 2) (Fin 2) ℝ)) ∉
            ayadiMarzouguiRealSubring η₁ [] := by
  intro R hsum
  refine ⟨?_, fun η₁ hη₁ P hmem ↦ ?_⟩
  · let blk : ∀ j : Fin ([1] : List ℕ).length,
        Matrix (Fin (2 * ([1] : List ℕ)[j])) (Fin (2 * ([1] : List ℕ)[j])) ℝ := fun _ ↦
      reindex (finCongr (by simp)) (finCongr (by simp)) R
    refine mem_ayadiMarzouguiRealSubring.mpr
      ⟨fun i ↦ Fin.elim0 i, blk, fun i ↦ Fin.elim0 i, fun j ↦ ?_, ?_⟩
    · fin_cases j
      refine mem_realComplexBlockSubring.mpr
        ⟨_root_.Matrix.of fun _ _ ↦ Complex.I,
          mem_constDiagLowerTriangularSubring.mpr
            ⟨fun a b hab ↦ by fin_cases a; fin_cases b; simp at hab,
              fun a b ↦ by fin_cases a; fin_cases b; rfl⟩, ?_⟩
      ext a b
      obtain ⟨⟨u, p⟩, rfl⟩ := (twoMulEquiv _).surjective a
      obtain ⟨⟨v, q⟩, rfl⟩ := (twoMulEquiv _).surjective b
      fin_cases u; fin_cases v
      rw [complexToRealBlockHom_apply]
      have h00 : twoMulEquiv 1 (0, 0) = 0 := Fin.ext rfl
      have h01 : twoMulEquiv 1 (0, 1) = 1 := Fin.ext rfl
      fin_cases p <;> fin_cases q <;>
        simp [blk, R, rotMat_apply, h00, h01]
    · ext r s
      have hr_eq : r = Fin.natAdd [].sum ⟨r.1, by have := r.isLt; simp at this ⊢; omega⟩ :=
        Fin.ext (by simp)
      have hs_eq : s = Fin.natAdd [].sum ⟨s.1, by have := s.isLt; simp at this ⊢; omega⟩ :=
        Fin.ext (by simp)
      rw [hr_eq, hs_eq]
      simp only [ayadiMarzouguiRealHom_def, reindex_apply, submatrix_apply,
        finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂]
      obtain ⟨⟨j, u⟩, hj⟩ := (realBlockDiagIndexEquiv [1]).surjective
        ⟨r.1, by have := r.isLt; simp at this ⊢; omega⟩
      obtain ⟨⟨j', v⟩, hj'⟩ := (realBlockDiagIndexEquiv [1]).surjective
        ⟨s.1, by have := s.isLt; simp at this ⊢; omega⟩
      fin_cases j; fin_cases j'
      rw [← hj, ← hj', (realBlockDiagIndexEquiv [1]).symm_apply_apply,
        (realBlockDiagIndexEquiv [1]).symm_apply_apply, blockDiagonal'_apply_eq]
      simp only [blk, reindex_apply, submatrix_apply]
      congr 1 <;> ext
      · fin_cases u <;> rfl
      · fin_cases v <;> rfl
  · obtain ⟨blocks₁, blocks₂, hblocks₁, _, heq⟩ := mem_ayadiMarzouguiRealSubring.mp hmem
    let B := (((P⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * R *
      (P : Matrix (Fin 2) (Fin 2) ℝ))
    have hR_sq : R ^ 2 = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [R, sq, rotMat_apply, _root_.Matrix.mul_apply, Fin.sum_univ_two])
    have hB_sq : B ^ 2 = -1 := by
      calc
        B ^ 2 = (↑P⁻¹ * R * ↑P) * (↑P⁻¹ * R * ↑P) := sq _
        _ = ↑P⁻¹ * R * (↑P * ↑P⁻¹) * R * ↑P := by simp only [_root_.Matrix.mul_assoc]
        _ = ↑P⁻¹ * (R * R) * ↑P := by
            have hPP : ((P : Matrix (Fin 2) (Fin 2) ℝ) * ((P⁻¹ : GL (Fin 2) ℝ) :
                Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
            rw [hPP, _root_.Matrix.mul_one]
            simp only [_root_.Matrix.mul_assoc]
        _ = ↑P⁻¹ * (-1) * ↑P := by rw [← sq, hR_sq]
        _ = -(↑P⁻¹ * ↑P) := by simp
        _ = -1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hB_reind_sq : (reindex (finCongr hη₁.symm) (finCongr hη₁.symm) B) ^ 2 = -1 := by
      change (reindexRingEquiv ℝ (finCongr hη₁.symm) B) ^ 2 = -1
      rw [← map_pow, hB_sq, map_neg, map_one]
    rw [← heq] at hB_reind_sq
    have hsum1 : η₁.sum = 2 := by simp at hη₁; omega
    let idx0 : Fin (η₁.sum + 2 * [].sum) := ⟨0, by omega⟩
    obtain ⟨⟨i₀, u₀⟩, hi₀⟩ := (blockDiagIndexEquiv η₁).surjective ⟨0, by omega⟩
    have hidx0_eq : idx0 = Fin.castAdd (2 * [].sum) (blockDiagIndexEquiv η₁ ⟨i₀, u₀⟩) := by
      ext; exact (congrArg Fin.val hi₀).symm
    have hsq_entry := congr($hB_reind_sq idx0 idx0)
    rw [hidx0_eq] at hsq_entry
    have hdiag_sq : (ayadiMarzouguiRealHom η₁ [] (blocks₁, fun j ↦ Fin.elim0 j) ^ 2)
        (Fin.castAdd (2 * [].sum) (blockDiagIndexEquiv η₁ ⟨i₀, u₀⟩))
        (Fin.castAdd (2 * [].sum) (blockDiagIndexEquiv η₁ ⟨i₀, u₀⟩)) =
        (blocks₁ i₀ u₀ u₀) ^ 2 := by
      rw [sq, _root_.Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      have hr0 : ∑ y : Fin (2 * [].sum),
          ayadiMarzouguiRealHom η₁ [] (blocks₁, fun j ↦ Fin.elim0 j)
            (Fin.castAdd (2 * [].sum) (blockDiagIndexEquiv η₁ ⟨i₀, u₀⟩))
            (finSumFinEquiv (Sum.inr y)) *
          ayadiMarzouguiRealHom η₁ [] (blocks₁, fun j ↦ Fin.elim0 j)
            (finSumFinEquiv (Sum.inr y))
            (Fin.castAdd (2 * [].sum) (blockDiagIndexEquiv η₁ ⟨i₀, u₀⟩)) = 0 :=
        Finset.sum_eq_zero fun y _ ↦
          Fin.elim0 (⟨y.1, by have := y.isLt; simp at this⟩ : Fin 0)
      rw [hr0, add_zero, ← (blockDiagIndexEquiv η₁).sum_comp, Fintype.sum_sigma,
        Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single u₀]
        · simp only [ayadiMarzouguiRealHom_def, reindex_apply, submatrix_apply,
            finSumFinEquiv_apply_left, finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁,
            blockDiagListHom_apply_eq, sq]
        · intro v _ hvu
          simp only [ayadiMarzouguiRealHom_def, reindex_apply, submatrix_apply,
            finSumFinEquiv_apply_left, finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁,
            blockDiagListHom_apply_eq]
          have hblk := mem_constDiagLowerTriangularSubring.mp (hblocks₁ i₀)
          rcases lt_trichotomy u₀ v with huv | rfl | hvu'
          · rw [hblk.1 u₀ v huv, zero_mul]
          · exact absurd rfl hvu
          · rw [hblk.1 v u₀ hvu', mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        simp only [ayadiMarzouguiRealHom_def, reindex_apply, submatrix_apply,
          finSumFinEquiv_apply_left, finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁]
        rw [blockDiagListHom_apply_ne _ _ _ _ hi'.symm, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hpos_sq : 0 ≤ (blocks₁ i₀ u₀ u₀) ^ 2 := sq_nonneg _
    have hneg1 : (blocks₁ i₀ u₀ u₀) ^ 2 = -1 := by
      have hsub : blocks₂ = fun j : Fin ([] : List ℕ).length ↦ Fin.elim0 j :=
        funext fun j ↦ Fin.elim0 j
      rw [hsub] at hsq_entry
      exact hdiag_sq.symm.trans
        (hsq_entry.trans (by rw [_root_.Matrix.neg_apply, _root_.Matrix.one_apply_eq]))
    linarith

end RealNormalForm

end PaperLib.Matrix
