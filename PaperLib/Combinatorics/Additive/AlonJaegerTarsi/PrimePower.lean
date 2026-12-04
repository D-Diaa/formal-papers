/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Additive.AlonJaegerTarsi.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

import PaperLib.Combinatorics.LasonNullstellensatz
import Mathlib.Algebra.Field.ULift
import Mathlib.FieldTheory.Finite.Basic

/-!
# Polynomial Method, Proper Prime Powers, and Prime-Field Reduction for Alon–Jaeger–Tarsi

This module applies Lasoń's Generalized Combinatorial Nullstellensatz to establish the
polynomial-method cases of the Alon–Jaeger–Tarsi conjecture: the dimension-bounded theorem when
`(n + 2 : ℕ∞) ≤ ENat.card F`, unconditional resolution over every infinite field and in dimensions
`n ≤ 2` when `4 ≤ ENat.card F`, the characteristic-`p` monomial–determinant identity for the
product of `(p - 1)`-st powers of row linear forms, the 1989 Alon–Tarsi theorem for all proper
prime-power finite fields (`Nat.card F = p ^ k` with `2 ≤ k`), and the exact reduction of
`PaperLib.Matrix.AlonJaegerTarsiConjecture` to prime fields `ZMod p` for primes `p > 3` (alongside
its universe-polymorphic equivalence across all fields).

## Main definitions

* `PaperLib.Matrix.charPDetPolynomial`: for an `n × n` matrix `M` over a commutative semiring `R`
  and `p : ℕ`, the polynomial `∏ i, (∑ j, C (M i j) * X j) ^ (p - 1)` in `MvPolynomial (Fin n) R`.

## Main results

* `PaperLib.Matrix.hasNowhereZeroImage_of_enatCard_ge`,
  `PaperLib.Matrix.alonJaegerTarsiPropertyInDim_of_enatCard_ge`: dimension-bounded
  Alon–Jaeger–Tarsi theorem establishing nowhere-zero matrix images whenever
  `(n + 2 : ℕ∞) ≤ ENat.card F`.
* `PaperLib.Matrix.alonJaegerTarsiPropertyInDim_of_infinite`,
  `PaperLib.Matrix.alonJaegerTarsiProperty_of_infinite`,
  `PaperLib.Matrix.alonJaegerTarsiPropertyInDim_of_le_two`: unconditional Alon–Jaeger–Tarsi
  property over every infinite field in all dimensions and over every field with `4 ≤ ENat.card F`
  in dimensions `n ≤ 2`.
* `PaperLib.Matrix.charPDetPolynomial_def`, `PaperLib.Matrix.eval_charPDetPolynomial`,
  `PaperLib.Matrix.coeff_charPDetPolynomial_eq_det_pow`: definitional unfolding, evaluation formula,
  and the `[X₀^{p-1} ⋯ X_{n-1}^{p-1}]` coefficient identity `= M.det ^ (p - 1)` over any
  commutative ring of prime characteristic `p`.
* `PaperLib.Matrix.alonJaegerTarsiProperty_of_natCard_eq_prime_pow`,
  `PaperLib.Matrix.alonJaegerTarsiProperty_of_card_eq_prime_pow`: the Alon–Tarsi theorem (1989)
  establishing `PaperLib.Matrix.AlonJaegerTarsiProperty F` for every finite field of proper
  prime-power order `p ^ k` (`k ≥ 2`).
* `PaperLib.Matrix.alonJaegerTarsiConjecture_iff_forall_prime`,
  `PaperLib.Matrix.alonJaegerTarsiConjecture_iff_forall_field`: exact equivalence of
  `PaperLib.Matrix.AlonJaegerTarsiConjecture` with
  `PaperLib.Matrix.AlonJaegerTarsiProperty (ZMod p)` for all primes `p > 3`, and
  universe-polymorphic equivalence across all fields `F : Type u` with `4 ≤ ENat.card F`.

## References

* N. Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput. **8** (1999), 7–29.
  DOI: `10.1017/s0963548398003411`.
* N. Alon and M. Tarsi, *A nowhere-zero point in linear mappings*, Combinatorica **9** (1989),
  393–395. DOI: `10.1007/bf02125351`.
* N. Alon and M. Tarsi, *Colorings and orientations of graphs*, Combinatorica **12** (1992),
  125–134. DOI: `10.1007/bf01204715`.
* M. Lasoń, *A Generalization of Combinatorial Nullstellensatz*, Electron. J. Combin. **17**
  (2010). DOI: `10.37236/481`.
* S. Jukna, *Extremal Combinatorics*, Springer, 2011. DOI: `10.1007/978-3-642-17364-6`.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006.
  DOI: `10.1017/cbo9780511755149`.
-/

public section

open scoped Finset

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Dimension-Bounded Alon–Jaeger–Tarsi Theorem -/

private lemma totalDegree_linearForm_le {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j).totalDegree ≤ 1 := by
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
  calc (MvPolynomial.C (M i j) * MvPolynomial.X j).totalDegree
      ≤ (MvPolynomial.C (M i j) : MvPolynomial (Fin n) R).totalDegree +
          (MvPolynomial.X j : MvPolynomial (Fin n) R).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + 1 := by
        rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.X]
        refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
        rw [Finsupp.sum_single_index rfl]
        rfl
    _ = 1 := zero_add 1

private lemma exists_finset_nonzero_card_eq {F : Type*} [Field F] {n : ℕ}
    (hcard : (n + 2 : ℕ∞) ≤ ENat.card F) :
    ∃ S : Finset F, #S = n + 1 ∧ ∀ a ∈ S, a ≠ 0 := by
  classical
  by_cases hfin : Finite F
  · let : Fintype F := Fintype.ofFinite F
    rw [ENat.card_eq_coe_fintype_card] at hcard
    have hnat : n + 2 ≤ Fintype.card F := by exact_mod_cast hcard
    have herase : n + 1 ≤ #((Finset.univ : Finset F).erase 0) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq herase
    exact ⟨S, hS_card, fun a ha ↦ Finset.ne_of_mem_erase (hS_sub ha)⟩
  · have : Infinite F := not_finite_iff_infinite.mp hfin
    obtain ⟨T, hT_card⟩ := Infinite.exists_subset_card_eq F (n + 2)
    have herase : n + 1 ≤ #(T.erase 0) := by
      by_cases h0 : (0 : F) ∈ T
      · rw [Finset.card_erase_of_mem h0, hT_card]
        omega
      · rw [Finset.erase_eq_of_notMem h0, hT_card]
        omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq herase
    exact ⟨S, hS_card, fun a ha ↦ Finset.ne_of_mem_erase (hS_sub ha)⟩

/-- **Dimension-bounded Alon–Jaeger–Tarsi theorem**: if `M` is a nonsingular `n × n` matrix over a
field `F` satisfying `(n + 2 : ℕ∞) ≤ ENat.card F`, then `M` admits a nowhere-zero image. -/
theorem hasNowhereZeroImage_of_enatCard_ge {F : Type*} [Field F] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) F} (hM : M.det ≠ 0) (hcard : (n + 2 : ℕ∞) ≤ ENat.card F) :
    HasNowhereZeroImage M := by
  let P : MvPolynomial (Fin n) F :=
    ∏ i : Fin n, ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j
  have heval : ∀ x : Fin n → F, MvPolynomial.eval x P = ∏ i : Fin n, M.mulVec x i := by
    intro x
    simp [P, mulVec, dotProduct, map_prod, map_sum]
  have hP_ne : P ≠ 0 := by
    let v : Fin n → F := M⁻¹.mulVec (fun _ ↦ 1)
    have hMv : M.mulVec v = fun _ ↦ 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv M hM.isUnit, one_mulVec]
    intro hP0
    have hv : MvPolynomial.eval v P = 1 := by
      rw [heval, hMv]
      simp
    rw [hP0, map_zero] at hv
    exact zero_ne_one hv
  have hP_deg : P.totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ
      (fun i : Fin n ↦ ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j)).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ totalDegree_linearForm_le M i).trans ?_
    simp
  obtain ⟨t, ht_mem, ht_sup⟩ :=
    Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.mpr hP_ne) Finsupp.degree
  have ht_deg : P.totalDegree = t.degree := ht_sup
  have ht_max : P.IsMaximalMonomial t :=
    MvPolynomial.isMaximalMonomial_of_totalDegree_eq (MvPolynomial.mem_support_iff.mp ht_mem) ht_deg
  obtain ⟨S, hS_card, hS_nz⟩ := exists_finset_nonzero_card_eq hcard
  have ht_lt : ∀ j : Fin n, t j < #S := by
    intro j
    have htj : t j ≤ P.totalDegree :=
      (MvPolynomial.monomial_le_degreeOf j ht_mem).trans (MvPolynomial.degreeOf_le_totalDegree P j)
    omega
  obtain ⟨x, hxS, hx_eval⟩ :=
    MvPolynomial.exists_eval_ne_zero_of_isMaximalMonomial ht_max (fun _ ↦ S) ht_lt
  rw [heval] at hx_eval
  exact hasNowhereZeroImage_iff.mpr ⟨x, fun j ↦ hS_nz (x j) (hxS j),
    fun i hi ↦ hx_eval (Finset.prod_eq_zero (Finset.mem_univ i) hi)⟩

/-- Every field `F` satisfying `(n + 2 : ℕ∞) ≤ ENat.card F` has the Alon–Jaeger–Tarsi property in
dimension `n`. -/
theorem alonJaegerTarsiPropertyInDim_of_enatCard_ge {F : Type*} [Field F] {n : ℕ}
    (hcard : (n + 2 : ℕ∞) ≤ ENat.card F) :
    AlonJaegerTarsiPropertyInDim F n :=
  alonJaegerTarsiPropertyInDim_iff.mpr fun _ hM ↦ hasNowhereZeroImage_of_enatCard_ge hM hcard

/-! ### Infinite Fields and Dimension at Most Two -/

/-- Every infinite field satisfies the Alon–Jaeger–Tarsi property in every dimension `n`. -/
theorem alonJaegerTarsiPropertyInDim_of_infinite (F : Type*) [Field F] [Infinite F] (n : ℕ) :
    AlonJaegerTarsiPropertyInDim F n :=
  alonJaegerTarsiPropertyInDim_of_enatCard_ge (by simp [ENat.card_eq_top_of_infinite])

/-- Every infinite field satisfies the global Alon–Jaeger–Tarsi property across all dimensions. -/
theorem alonJaegerTarsiProperty_of_infinite (F : Type*) [Field F] [Infinite F] :
    AlonJaegerTarsiProperty F :=
  alonJaegerTarsiProperty_iff.mpr (alonJaegerTarsiPropertyInDim_of_infinite F)

/-- Every field `F` with `4 ≤ ENat.card F` satisfies the Alon–Jaeger–Tarsi property in dimensions
`n ≤ 2`. -/
theorem alonJaegerTarsiPropertyInDim_of_le_two {F : Type*} [Field F]
    (hcard : 4 ≤ ENat.card F) {n : ℕ} (hn : n ≤ 2) :
    AlonJaegerTarsiPropertyInDim F n := by
  refine alonJaegerTarsiPropertyInDim_of_enatCard_ge (le_trans ?_ hcard)
  exact_mod_cast Nat.add_le_add_right hn 2

/-! ### Characteristic-`p` Monomial–Determinant Identity -/

/-- For an `n × n` matrix `M` over a commutative semiring `R` and a natural number `p`, the
multivariate polynomial `∏ i : Fin n, (∑ j : Fin n, C (M i j) * X j) ^ (p - 1)` in `n` variables
given by the product of the `(p - 1)`-st powers of the row linear forms of `M`. -/
noncomputable def charPDetPolynomial {n : ℕ} {R : Type*} [CommSemiring R] (p : ℕ)
    (M : Matrix (Fin n) (Fin n) R) : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, (∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j) ^ (p - 1)

lemma charPDetPolynomial_def {n : ℕ} {R : Type*} [CommSemiring R] (p : ℕ)
    (M : Matrix (Fin n) (Fin n) R) :
    charPDetPolynomial p M =
      ∏ i : Fin n, (∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j) ^ (p - 1) :=
  (rfl)

@[simp, grind =]
theorem eval_charPDetPolynomial {n : ℕ} {R : Type*} [CommSemiring R] (p : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    MvPolynomial.eval x (charPDetPolynomial p M) = ∏ i : Fin n, (M.mulVec x i) ^ (p - 1) := by
  simp [charPDetPolynomial_def, mulVec, dotProduct, map_prod, map_pow, map_sum]

private lemma map_charPDetPolynomial {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    MvPolynomial.map φ (charPDetPolynomial p M) = charPDetPolynomial p (M.map φ) := by
  simp [charPDetPolynomial_def, map_prod, map_pow, map_sum]

private lemma totalDegree_charPDetPolynomial_le {n : ℕ} {R : Type*} [CommSemiring R] (p : ℕ)
    (M : Matrix (Fin n) (Fin n) R) :
    (charPDetPolynomial p M).totalDegree ≤ n * (p - 1) := by
  rw [charPDetPolynomial_def]
  refine (MvPolynomial.totalDegree_finsetProd Finset.univ
    (fun i : Fin n ↦ (∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j) ^ (p - 1))).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left (p - 1) (totalDegree_linearForm_le M i))).trans ?_
  simp

private lemma sum_zmod_pow_sub_one {p : ℕ} [Fact p.Prime] :
    ∑ a : ZMod p, a ^ (p - 1) = -1 := by
  have hp : p.Prime := Fact.out
  classical
  have hsum : ∑ a : ZMod p, a ^ (p - 1) = ∑ a ∈ (Finset.univ : Finset (ZMod p)).erase 0, 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
      zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), zero_add]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    exact ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase ha)
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
    ZMod.card, nsmul_one, Nat.cast_sub hp.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]

private lemma degree_finsupp_eq_sum {n : ℕ} (u : Fin n →₀ ℕ) :
    u.degree = ∑ j : Fin n, u j := by
  change u.sum (fun _ k ↦ k) = ∑ j : Fin n, u j
  exact Finsupp.sum_fintype u (fun _ k ↦ k) (fun _ ↦ rfl)

private lemma sum_eval_charPDetPolynomial_zmod_eq_coeff {p : ℕ} [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    ∑ x : Fin n → ZMod p, MvPolynomial.eval x (charPDetPolynomial p A) =
      (charPDetPolynomial p A).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin n ↦ p - 1) *
        (-1 : ZMod p) ^ n := by
  let P := charPDetPolynomial p A
  let t : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ : Fin n ↦ p - 1
  have hexpand : ∑ x : Fin n → ZMod p, MvPolynomial.eval x P =
      ∑ u ∈ P.support, P.coeff u * ∏ j : Fin n, ∑ a : ZMod p, a ^ u j := by
    simp_rw [MvPolynomial.eval_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, Fintype.prod_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact Finset.prod_subset (Finset.subset_univ u.support) fun j _ hj ↦ by
      rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
  have hterm_zero : ∀ u ∈ P.support, u ≠ t →
      P.coeff u * ∏ j : Fin n, ∑ a : ZMod p, a ^ u j = 0 := by
    intro u hu hut
    suffices ∃ j : Fin n, u j < p - 1 by
      obtain ⟨j, hj⟩ := this
      have hzero : ∑ a : ZMod p, a ^ u j = 0 :=
        FiniteField.sum_pow_lt_card_sub_one (ZMod p) (u j) (by simpa [ZMod.card] using hj)
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero, mul_zero]
    by_contra! hge
    have hdeg_le : ∑ j : Fin n, u j ≤ n * (p - 1) := by
      calc ∑ j : Fin n, u j
          = u.degree := (degree_finsupp_eq_sum u).symm
        _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hu
        _ ≤ n * (p - 1) := totalDegree_charPDetPolynomial_le p A
    have hsum_eq : ∑ j : Fin n, u j = ∑ _j : Fin n, (p - 1) := by
      have hsum_ge : ∑ _j : Fin n, (p - 1) ≤ ∑ j : Fin n, u j :=
        Finset.sum_le_sum fun j _ ↦ hge j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_ge ⊢
      omega
    have heq : ∀ j ∈ (Finset.univ : Finset (Fin n)), p - 1 = u j :=
      (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hge j).mp hsum_eq.symm
    refine hut (DFunLike.ext u t fun j ↦ ?_)
    simpa [t] using (heq j (Finset.mem_univ j)).symm
  rw [hexpand]
  by_cases ht : t ∈ P.support
  · rw [Finset.sum_eq_single t (fun u hu hut ↦ hterm_zero u hu hut)
      (fun hnot ↦ absurd ht hnot)]
    simp [P, t, sum_zmod_pow_sub_one]
  · rw [MvPolynomial.notMem_support_iff.mp ht, zero_mul]
    exact Finset.sum_eq_zero fun u hu ↦ hterm_zero u hu (fun h ↦ ht (h ▸ hu))

private lemma sum_eval_charPDetPolynomial_zmod_eq_det {p : ℕ} [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    ∑ x : Fin n → ZMod p, MvPolynomial.eval x (charPDetPolynomial p A) =
      A.det ^ (p - 1) * (-1 : ZMod p) ^ n := by
  have hp : p.Prime := Fact.out
  simp_rw [eval_charPDetPolynomial]
  by_cases hAdet : A.det = 0
  · rw [hAdet, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), zero_mul]
    obtain ⟨w, hw_ne, hAw⟩ := exists_mulVec_eq_zero_iff.mpr hAdet
    obtain ⟨j₀, hwj₀⟩ := Function.ne_iff.mp hw_ne
    let τ : {x : Fin n → ZMod p // x j₀ = 0} × ZMod p ≃ (Fin n → ZMod p) :=
      { toFun := fun p ↦ p.1.1 + p.2 • w
        invFun := fun x ↦
          (⟨x - (x j₀ * (w j₀)⁻¹) • w, by simp [mul_assoc, inv_mul_cancel₀ hwj₀]⟩,
            x j₀ * (w j₀)⁻¹)
        left_inv := fun ⟨⟨x, hx⟩, c⟩ ↦ by
          ext j
          · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx, zero_add]
            rw [mul_assoc c (w j₀) (w j₀)⁻¹, mul_inv_cancel₀ hwj₀, mul_one, add_sub_cancel_right]
          · simp [hx, mul_assoc, mul_inv_cancel₀ hwj₀]
        right_inv := fun x ↦ by simp }
    rw [← τ.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x₀ _ ↦ ?_
    have hconst : ∀ c : ZMod p, A.mulVec (τ (x₀, c)) = A.mulVec x₀.1 := by
      intro c
      simp [τ, mulVec_add, mulVec_smul, hAw]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · have hAunit : IsUnit A.det := Ne.isUnit hAdet
    rw [ZMod.pow_card_sub_one_eq_one hAdet, one_mul]
    let e : (Fin n → ZMod p) ≃ (Fin n → ZMod p) :=
      { toFun := A.mulVec
        invFun := A⁻¹.mulVec
        left_inv := fun x ↦ by rw [mulVec_mulVec, nonsing_inv_mul A hAunit, one_mulVec]
        right_inv := fun y ↦ by rw [mulVec_mulVec, mul_nonsing_inv A hAunit, one_mulVec] }
    have hbij : ∑ x : Fin n → ZMod p, ∏ i : Fin n, (A.mulVec x i) ^ (p - 1) =
        ∑ y : Fin n → ZMod p, ∏ i : Fin n, y i ^ (p - 1) :=
      e.sum_comp (fun y : Fin n → ZMod p ↦ ∏ i : Fin n, y i ^ (p - 1))
    rw [hbij, ← Fintype.prod_sum (fun (_ : Fin n) (b : ZMod p) ↦ b ^ (p - 1))]
    simp [sum_zmod_pow_sub_one]

private lemma coeff_charPDetPolynomial_zmod {p : ℕ} [Fact p.Prime] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (ZMod p)) :
    (charPDetPolynomial p A).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin n ↦ p - 1) =
      A.det ^ (p - 1) := by
  have heq := (sum_eval_charPDetPolynomial_zmod_eq_coeff A).symm.trans
    (sum_eval_charPDetPolynomial_zmod_eq_det A)
  have hsign : (-1 : ZMod p) ^ n * (-1 : ZMod p) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc (charPDetPolynomial p A).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin n ↦ p - 1)
      = (charPDetPolynomial p A).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin n ↦ p - 1) *
          ((-1 : ZMod p) ^ n * (-1 : ZMod p) ^ n) := by rw [hsign, mul_one]
    _ = A.det ^ (p - 1) * ((-1 : ZMod p) ^ n * (-1 : ZMod p) ^ n) := by
        rw [← mul_assoc, heq, mul_assoc]
    _ = A.det ^ (p - 1) := by rw [hsign, mul_one]

private lemma coeff_degreeOf_mul_le {σ τ K : Type*} [CommSemiring K]
    {A B : MvPolynomial σ (MvPolynomial τ K)} {q : τ} {a b : ℕ}
    (hA : ∀ u, (A.coeff u).degreeOf q ≤ a) (hB : ∀ u, (B.coeff u).degreeOf q ≤ b)
    (w : σ →₀ ℕ) :
    ((A * B).coeff w).degreeOf q ≤ a + b := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine (MvPolynomial.degreeOf_sum_le q _ _).trans (Finset.sup_le fun uv _ ↦ ?_)
  exact (MvPolynomial.degreeOf_mul_le q _ _).trans (add_le_add (hA uv.1) (hB uv.2))

private lemma coeff_degreeOf_pow_le {σ τ K : Type*} [CommSemiring K]
    {A : MvPolynomial σ (MvPolynomial τ K)} {q : τ} {a : ℕ}
    (hA : ∀ u, (A.coeff u).degreeOf q ≤ a) (m : ℕ) (w : σ →₀ ℕ) :
    ((A ^ m).coeff w).degreeOf q ≤ m * a := by
  induction m generalizing w with
  | zero =>
    classical
    rw [pow_zero, MvPolynomial.coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ', Nat.succ_mul, add_comm (m * a) a]
    exact coeff_degreeOf_mul_le hA ih w

private lemma coeff_degreeOf_prod_le {ι σ τ K : Type*} [CommSemiring K]
    (s : Finset ι) (F : ι → MvPolynomial σ (MvPolynomial τ K)) (q : τ) (d : ι → ℕ)
    (hF : ∀ i ∈ s, ∀ u, ((F i).coeff u).degreeOf q ≤ d i) (w : σ →₀ ℕ) :
    ((∏ i ∈ s, F i).coeff w).degreeOf q ≤ ∑ i ∈ s, d i := by
  induction s using Finset.cons_induction generalizing w with
  | empty =>
    classical
    rw [Finset.prod_empty, Finset.sum_empty, MvPolynomial.coeff_one]
    split_ifs <;> simp
  | cons i s his ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact coeff_degreeOf_mul_le (hF i (Finset.mem_cons_self i s))
      (fun u ↦ ih (fun j hj ↦ hF j (Finset.mem_cons_of_mem hj)) u) w

private lemma degreeOf_neg_eq {σ K : Type*} [CommRing K] (q : σ) (f : MvPolynomial σ K) :
    (-f).degreeOf q = f.degreeOf q := by
  have hsupp : (-f).support = f.support := by
    ext m
    simp
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup, hsupp]

private lemma degreeOf_coeff_generic_charPDetPolynomial_le {n p : ℕ} [Fact p.Prime]
    (q : Fin n × Fin n) (w : Fin n →₀ ℕ) :
    ((charPDetPolynomial p (Matrix.of fun i j : Fin n ↦
        (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) (ZMod p)))).coeff w).degreeOf q ≤
      p - 1 := by
  have hlin : ∀ (i : Fin n) (u : Fin n →₀ ℕ),
      ((∑ j : Fin n,
        MvPolynomial.C (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) (ZMod p)) *
          MvPolynomial.X j).coeff u).degreeOf q ≤
        if i = q.1 then 1 else 0 := by
    intro i u
    rw [MvPolynomial.coeff_sum]
    refine (MvPolynomial.degreeOf_sum_le q _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs with hju hiq
    · rw [mul_one]
      classical
      rw [MvPolynomial.degreeOf_X]
      split_ifs <;> omega
    · rw [mul_one, MvPolynomial.degreeOf_X_of_ne]
      intro hpair
      exact hiq (congrArg Prod.fst hpair).symm
    · simp
    · simp
  have hprod := coeff_degreeOf_prod_le Finset.univ
    (fun i : Fin n ↦
      (∑ j : Fin n,
        MvPolynomial.C (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) (ZMod p)) *
          MvPolynomial.X j) ^ (p - 1))
    q (fun i : Fin n ↦ (p - 1) * (if i = q.1 then 1 else 0))
    (fun i _ u ↦ coeff_degreeOf_pow_le (hlin i) (p - 1) u) w
  simpa [charPDetPolynomial_def] using hprod

private lemma degreeOf_det_generic_le {n : ℕ} {K : Type*} [CommRing K] [Nontrivial K]
    (q : Fin n × Fin n) :
    ((Matrix.of fun i j : Fin n ↦
      (MvPolynomial.X (i, j) : MvPolynomial (Fin n × Fin n) K)).det).degreeOf q ≤ 1 := by
  rw [det_apply]
  refine (MvPolynomial.degreeOf_sum_le q _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  have hunit : ∀ (u : ℤˣ) (f : MvPolynomial (Fin n × Fin n) K),
      (u • f).degreeOf q = f.degreeOf q := by
    intro u f
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simpa using degreeOf_neg_eq q f
  rw [hunit]
  calc (∏ i : Fin n,
          (MvPolynomial.X (σ i, i) : MvPolynomial (Fin n × Fin n) K)).degreeOf q
      ≤ ∑ i : Fin n,
          (MvPolynomial.X (σ i, i) : MvPolynomial (Fin n × Fin n) K).degreeOf q :=
        MvPolynomial.degreeOf_prod_le q _ _
    _ ≤ ∑ i : Fin n, (if i = σ.symm q.1 then 1 else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hiq
        · classical
          rw [MvPolynomial.degreeOf_X]
          split_ifs <;> omega
        · rw [MvPolynomial.degreeOf_X_of_ne]
          intro hpair
          have hfst : σ i = q.1 := (congrArg Prod.fst hpair).symm
          exact hiq (by simpa using congrArg σ.symm hfst)
    _ = 1 := by simp

private lemma mvPolynomial_eq_zero_of_eval_zero_univ {σ K : Type*} [Finite σ] [Field K]
    [Fintype K] {P : MvPolynomial σ K} (hdeg : ∀ i : σ, P.degreeOf i < Fintype.card K)
    (heval : ∀ a : σ → K, MvPolynomial.eval a P = 0) :
    P = 0 := by
  by_contra hP
  obtain ⟨w, hw_mem, hw_sup⟩ :=
    Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.mpr hP) Finsupp.degree
  have hw_max : P.IsMaximalMonomial w :=
    MvPolynomial.isMaximalMonomial_of_totalDegree_eq
      (MvPolynomial.mem_support_iff.mp hw_mem) hw_sup
  refine MvPolynomial.not_isMaximalMonomial_of_eval_eq_zero (fun _ ↦ Finset.univ) (fun i ↦ ?_)
    (fun a _ ↦ heval a) hw_max
  rw [Finset.card_univ]
  exact (MvPolynomial.monomial_le_degreeOf i hw_mem).trans_lt (hdeg i)

/-- **Characteristic-`p` monomial–determinant identity**: over any commutative ring `R` of prime
characteristic `p`, for every `n × n` matrix `M` over `R`, the coefficient of
`∏ j : Fin n, X j ^ (p - 1)` in `PaperLib.Matrix.charPDetPolynomial p M` equals
`M.det ^ (p - 1)`. -/
theorem coeff_charPDetPolynomial_eq_det_pow {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    [CharP R p] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (charPDetPolynomial p M).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin n ↦ p - 1) =
      M.det ^ (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let S₀ := MvPolynomial (Fin n × Fin n) (ZMod p)
  let U : Matrix (Fin n) (Fin n) S₀ := Matrix.of fun i j ↦ MvPolynomial.X (i, j)
  let t : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ : Fin n ↦ p - 1
  let Δ : S₀ := (charPDetPolynomial p U).coeff t - U.det ^ (p - 1)
  have hΔ_deg : ∀ q : Fin n × Fin n, Δ.degreeOf q < Fintype.card (ZMod p) := by
    intro q
    have hsub : Δ.degreeOf q ≤
        max (((charPDetPolynomial p U).coeff t).degreeOf q) ((U.det ^ (p - 1)).degreeOf q) := by
      have hΔ_eq : Δ = (charPDetPolynomial p U).coeff t + -(U.det ^ (p - 1)) :=
        sub_eq_add_neg _ _
      rw [hΔ_eq, ← degreeOf_neg_eq q (U.det ^ (p - 1))]
      exact MvPolynomial.degreeOf_add_le q ((charPDetPolynomial p U).coeff t) (-(U.det ^ (p - 1)))
    have hdet_pow : (U.det ^ (p - 1)).degreeOf q ≤ p - 1 := by
      calc (U.det ^ (p - 1)).degreeOf q
          ≤ (p - 1) * U.det.degreeOf q := MvPolynomial.degreeOf_pow_le q U.det (p - 1)
        _ ≤ (p - 1) * 1 := Nat.mul_le_mul_left (p - 1) (degreeOf_det_generic_le q)
        _ = p - 1 := mul_one (p - 1)
    have hle : Δ.degreeOf q ≤ p - 1 :=
      hsub.trans (max_le (degreeOf_coeff_generic_charPDetPolynomial_le q t) hdet_pow)
    rw [ZMod.card]
    exact lt_of_le_of_lt hle (Nat.sub_lt hp.pos Nat.one_pos)
  have hΔ_eval : ∀ a : Fin n × Fin n → ZMod p, MvPolynomial.eval a Δ = 0 := by
    intro a
    let A : Matrix (Fin n) (Fin n) (ZMod p) := U.map (MvPolynomial.eval a)
    have hcoeff : MvPolynomial.eval a ((charPDetPolynomial p U).coeff t) =
        (charPDetPolynomial p A).coeff t := by
      rw [← MvPolynomial.coeff_map, map_charPDetPolynomial]
    have hdet : MvPolynomial.eval a U.det = A.det := by
      simpa [A, RingHom.mapMatrix_apply] using (MvPolynomial.eval a).map_det U
    change MvPolynomial.eval a ((charPDetPolynomial p U).coeff t - U.det ^ (p - 1)) = 0
    rw [map_sub, map_pow, hcoeff, hdet, coeff_charPDetPolynomial_zmod A, sub_self]
  have hΔ_zero : Δ = 0 := mvPolynomial_eq_zero_of_eval_zero_univ hΔ_deg hΔ_eval
  have hU_eq : (charPDetPolynomial p U).coeff t = U.det ^ (p - 1) := sub_eq_zero.mp hΔ_zero
  let Ψ : MvPolynomial (Fin n × Fin n) (ZMod p) →+* R :=
    MvPolynomial.eval₂Hom (ZMod.castHom dvd_rfl R) (fun q ↦ M q.1 q.2)
  have hU_map : U.map Ψ = M := by
    ext i j
    simp [U, Ψ]
  have hΨ := congrArg Ψ hU_eq
  have hΨ_lhs : Ψ ((charPDetPolynomial p U).coeff t) = (charPDetPolynomial p M).coeff t := by
    rw [← MvPolynomial.coeff_map, map_charPDetPolynomial, hU_map]
  have hΨ_rhs : Ψ (U.det ^ (p - 1)) = M.det ^ (p - 1) := by
    rw [map_pow]
    have hdet_map : Ψ U.det = (U.map Ψ).det := by
      simpa [RingHom.mapMatrix_apply] using Ψ.map_det U
    rw [hdet_map, hU_map]
  rwa [hΨ_lhs, hΨ_rhs] at hΨ

/-! ### Alon–Tarsi Theorem for Proper Prime Powers -/

/-- **Alon–Tarsi theorem for proper prime-power fields** (`Fintype` cardinality form): every finite
field `F` of cardinality `Fintype.card F = p ^ k` with `p` prime and `2 ≤ k` satisfies the global
Alon–Jaeger–Tarsi property across all dimensions. -/
theorem alonJaegerTarsiProperty_of_card_eq_prime_pow {F : Type*} [Field F] [Fintype F]
    {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hcard : Fintype.card F = p ^ k) :
    AlonJaegerTarsiProperty F := by
  obtain ⟨q, hq_char, m, hq_prime, hq_card⟩ := FiniteField.card' F
  have hpq : p = q := by
    have hdvd_pow : p ∣ q ^ (m : ℕ) := by
      rw [← hq_card, hcard]
      exact dvd_pow_self p (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp (hp.dvd_of_dvd_pow hdvd_pow)
  subst hpq
  rw [alonJaegerTarsiProperty_iff]
  intro n
  rw [alonJaegerTarsiPropertyInDim_iff]
  intro M hM
  let t : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ : Fin n ↦ p - 1
  have ht_coeff : (charPDetPolynomial p M).coeff t ≠ 0 := by
    rw [coeff_charPDetPolynomial_eq_det_pow hp M]
    exact pow_ne_zero (p - 1) hM
  have ht_deg_val : t.degree = n * (p - 1) := by
    rw [degree_finsupp_eq_sum]
    simp [t]
  have hdeg_eq : (charPDetPolynomial p M).totalDegree = t.degree := by
    refine le_antisymm ?_ (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr ht_coeff))
    rw [ht_deg_val]
    exact totalDegree_charPDetPolynomial_le p M
  classical
  let S : Finset F := Finset.univ.erase 0
  have ht_lt : ∀ j : Fin n, t j < #S := by
    intro j
    have hp2 : 2 ≤ p := hp.two_le
    have hpow : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    have hlt_pow : p < p ^ 2 := by nlinarith
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
    have htj : t j = p - 1 := by simp [t]
    omega
  obtain ⟨x, hxS, heval⟩ :=
    MvPolynomial.exists_eval_ne_zero_of_totalDegree_eq ht_coeff hdeg_eq (fun _ ↦ S) ht_lt
  rw [eval_charPDetPolynomial] at heval
  refine hasNowhereZeroImage_iff.mpr ⟨x, fun j ↦ Finset.ne_of_mem_erase (hxS j), fun i hi ↦ ?_⟩
  refine heval (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
  rw [hi, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)]

/-- **Alon–Tarsi theorem for proper prime-power fields** (`Nat.card` form): every field `F` of
cardinality `Nat.card F = p ^ k` with `p` prime and `2 ≤ k` satisfies the global Alon–Jaeger–Tarsi
property across all dimensions. -/
theorem alonJaegerTarsiProperty_of_natCard_eq_prime_pow {F : Type*} [Field F]
    {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hcard : Nat.card F = p ^ k) :
    AlonJaegerTarsiProperty F := by
  have hfin : Finite F := (Nat.card_pos_iff.mp (hcard ▸ pow_pos hp.pos k)).2
  let : Fintype F := Fintype.ofFinite F
  exact alonJaegerTarsiProperty_of_card_eq_prime_pow hp hk
    (Fintype.card_eq_nat_card.trans hcard)

/-! ### Prime-Field Reduction and Universe-Polymorphic Equivalence -/

private theorem alonJaegerTarsiProperty_of_forall_prime {F : Type*} [Field F]
    (hprime : ∀ (p : ℕ) [Fact p.Prime], 3 < p → AlonJaegerTarsiProperty (ZMod p))
    (hcard : 4 ≤ ENat.card F) :
    AlonJaegerTarsiProperty F := by
  by_cases hfin : Finite F
  · let : Fintype F := Fintype.ofFinite F
    rw [ENat.card_eq_coe_fintype_card] at hcard
    have hnat : 4 ≤ Fintype.card F := by exact_mod_cast hcard
    obtain ⟨p, _, k, hp, hk_card⟩ := FiniteField.card' F
    by_cases hk2 : 2 ≤ (k : ℕ)
    · exact alonJaegerTarsiProperty_of_card_eq_prime_pow hp hk2 hk_card
    · have hk1 : (k : ℕ) = 1 := by
        have hk_pos : 0 < (k : ℕ) := k.pos
        omega
      have hcard_p : Fintype.card F = p := by simpa [hk1] using hk_card
      have hp3 : 3 < p := by omega
      have : Fact p.Prime := ⟨hp⟩
      let φ : ZMod p ≃+* F := ZMod.ringEquivOfPrime F hp hcard_p
      exact (alonJaegerTarsiProperty_congr φ).mp (hprime p hp3)
  · have : Infinite F := not_finite_iff_infinite.mp hfin
    exact alonJaegerTarsiProperty_of_infinite F

/-- **Prime-field reduction of the Alon–Jaeger–Tarsi conjecture**: the global conjecture holds for
all fields `F` with `4 ≤ ENat.card F` if and only if `ZMod p` satisfies the Alon–Jaeger–Tarsi
property for every prime `p > 3`. -/
theorem alonJaegerTarsiConjecture_iff_forall_prime :
    AlonJaegerTarsiConjecture ↔
      ∀ (p : ℕ) [Fact p.Prime], 3 < p → AlonJaegerTarsiProperty (ZMod p) := by
  rw [alonJaegerTarsiConjecture_iff]
  refine ⟨fun h p _ hp3 ↦ ?_,
    fun hprime F _ hcard ↦ alonJaegerTarsiProperty_of_forall_prime hprime hcard⟩
  refine h (ZMod p) ?_
  rw [ENat.card_eq_coe_fintype_card, ZMod.card]
  exact_mod_cast (by omega : 4 ≤ p)

section UniversePolymorphic

universe u

/-- Universe-polymorphic characterization of `PaperLib.Matrix.AlonJaegerTarsiConjecture`: the
conjecture defined over `Type` is equivalent to `PaperLib.Matrix.AlonJaegerTarsiProperty F` holding
for all fields `F : Type u` with `4 ≤ ENat.card F` in any universe `u`. -/
theorem alonJaegerTarsiConjecture_iff_forall_field :
    AlonJaegerTarsiConjecture ↔
      ∀ (F : Type u) [Field F], 4 ≤ ENat.card F → AlonJaegerTarsiProperty F := by
  rw [alonJaegerTarsiConjecture_iff_forall_prime]
  refine ⟨fun hprime F _ hcard ↦ alonJaegerTarsiProperty_of_forall_prime hprime hcard,
    fun h p _ hp3 ↦ ?_⟩
  have hcard : 4 ≤ ENat.card (ULift.{u} (ZMod p)) := by
    rw [ENat.card_congr Equiv.ulift, ENat.card_eq_coe_fintype_card, ZMod.card]
    exact_mod_cast (by omega : 4 ≤ p)
  exact (alonJaegerTarsiProperty_congr ULift.ringEquiv).mp (h (ULift.{u} (ZMod p)) hcard)

end UniversePolymorphic

end PaperLib.Matrix
