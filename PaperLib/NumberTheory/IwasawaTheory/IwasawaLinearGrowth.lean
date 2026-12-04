module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Linear Exponent Growth in Cyclotomic `ℤ_p`-Towers with Vanishing `μ`-Invariant

This module develops the `p`-adic operator and sublattice-index theory underlying the
Iwasawa-Washington asymptotic class-exponent formula `e_n = λ n + ν` (for `n ≥ n_0`) and the
explicit all-layer linear upper bound `e_n ≤ λ n + C_0` (for every `n ≥ 0`) across `μ = 0`
cyclotomic `ℤ_p`-towers at odd primes `p ≥ 3`:

* `omegaPoly`, `nuStepPoly`, `nuTowerPoly` and `omegaOp`, `nuStepOp`, `nuTowerOp`: distinguished
  cyclotomic polynomials in `ℤ_[p][X]` and endomorphisms on `Module.End ℤ_[p] L`.
* `IsTopologicallyNilpotent`, `IsUnitMultiple`: mod-`p` nilpotency and Washington's unit-times-`p`
  stabilization mechanism (Washington, *GTM 83*, Lemmas 13.14-13.15).
* `HasLinearGrowth`, `HasUniformBound`: asymptotic linear growth and uniform all-layer bounds
  (Iwasawa, *Bull. AMS* 65 (1959) and *Ann. of Math.* 98 (1973), Thm. 11; Washington, Thm. 13.13).
* `ElementaryTower`, `IsDistinguishedTower`, `towerSubmodule`, `eisensteinThreeTower`,
  `ramifiedFiveTower`, `evenObstructionMat`: concrete realizations (`ν > 0` and `ν < 0`) and
  sharpness obstructions (`μ > 0` exponential growth and `p = 2` base-step jump).
-/

@[expose] public section

open Polynomial
open scoped BigOperators Pointwise

namespace NumberTheory.IwasawaTheory.IwasawaLinearGrowth

/-! ### Section 1: Distinguished Cyclotomic Layer and Step Polynomials over `ℤ_[p][X]` -/

private theorem eval_finset_sum_aux {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X])
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private theorem coeff_finset_sum_aux {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- The `n`-th cyclotomic `ℤ_p`-tower layer polynomial `ω_n(X) = (1 + X)^{p^n} - 1` over `ℤ_[p]`. -/
noncomputable def omegaPoly (p n : ℕ) [Fact p.Prime] : ℤ_[p][X] := (1 + X) ^ (p ^ n) - 1

/-- The `m`-th cyclotomic step polynomial `ν_m(X) = ∑_{j=0}^{p-1} (1 + X)^{j p^m}` over `ℤ_[p]`. -/
noncomputable def nuStepPoly (p m : ℕ) [Fact p.Prime] : ℤ_[p][X] :=
  ∑ j ∈ Finset.range p, (1 + X) ^ (j * p ^ m)

/-- Multi-step polynomial `ν_{n_0, n}(X) = ∏_{m = n_0}^{n - 1} ν_m(X)` over `ℤ_[p]`. -/
noncomputable def nuTowerPoly (p n₀ n : ℕ) [Fact p.Prime] : ℤ_[p][X] :=
  ∏ m ∈ Finset.Ico n₀ n, nuStepPoly p m

/-- At base layer `n = 0`, `ω_0(X) = X`. -/
@[scoped simp]
theorem omegaPoly_zero (p : ℕ) [Fact p.Prime] : omegaPoly p 0 = X := by
  unfold omegaPoly
  rw [pow_zero, pow_one, add_sub_cancel_left]

/-- Constant-term evaluation `ω_n(0) = 0`. -/
@[scoped simp]
theorem eval_zero_omegaPoly (p n : ℕ) [Fact p.Prime] : (omegaPoly p n).eval 0 = 0 := by
  unfold omegaPoly
  simp

/-- Constant-term evaluation `ν_m(0) = p` in `ℤ_[p]`. -/
@[scoped simp]
theorem eval_zero_nuStepPoly (p m : ℕ) [Fact p.Prime] :
    (nuStepPoly p m).eval 0 = (p : ℤ_[p]) := by
  unfold nuStepPoly
  rw [eval_finset_sum_aux]
  have hterm : ∀ j ∈ Finset.range p, ((1 + (X : ℤ_[p][X])) ^ (j * p ^ m)).eval 0 = 1 :=
    fun _ _ ↦ by simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_one]

private theorem nuTowerPoly_of_le (p : ℕ) [Fact p.Prime] {n₀ n : ℕ} (h : n ≤ n₀) :
    nuTowerPoly p n₀ n = 1 := by
  unfold nuTowerPoly
  rw [Finset.Ico_eq_empty (by omega), Finset.prod_empty]

private theorem nuTowerPoly_succ (p : ℕ) [Fact p.Prime] {n₀ m : ℕ} (hm : n₀ ≤ m) :
    nuTowerPoly p n₀ (m + 1) = nuTowerPoly p n₀ m * nuStepPoly p m := by
  unfold nuTowerPoly
  exact Finset.prod_Ico_succ_top hm (fun k ↦ nuStepPoly p k)

private theorem sub_one_mul_geom_sum {R : Type*} [CommRing R] (u : R) (k : ℕ) :
    (u - 1) * (∑ j ∈ Finset.range k, u ^ j) = u ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Multiplicative telescoping `ω_{m + 1}(X) = ω_m(X) * ν_m(X)` in `ℤ_[p][X]`. -/
theorem omegaPoly_succ_eq_mul (p m : ℕ) [Fact p.Prime] :
    omegaPoly p (m + 1) = omegaPoly p m * nuStepPoly p m := by
  unfold omegaPoly nuStepPoly
  have hsum : (∑ j ∈ Finset.range p, ((1 : ℤ_[p][X]) + X) ^ (j * p ^ m)) =
      ∑ j ∈ Finset.range p, (((1 : ℤ_[p][X]) + X) ^ (p ^ m)) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Nat.mul_comm, pow_mul]
  rw [hsum, sub_one_mul_geom_sum, ← pow_mul, ← pow_succ]

/-- Multi-step factorization `ω_n(X) = ω_{n_0}(X) * ν_{n_0, n}(X)` for all `n_0 ≤ n`. -/
theorem omegaPoly_eq_mul_nuTowerPoly (p : ℕ) [Fact p.Prime] {n₀ n : ℕ} (hn : n₀ ≤ n) :
    omegaPoly p n = omegaPoly p n₀ * nuTowerPoly p n₀ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => rw [Nat.add_zero, nuTowerPoly_of_le p le_rfl, mul_one]
  | succ k ih =>
    have hle : n₀ ≤ n₀ + k := Nat.le_add_right n₀ k
    rw [← Nat.add_assoc, omegaPoly_succ_eq_mul, ih hle, nuTowerPoly_succ p hle, mul_assoc]

private theorem coeff_one_add_X_pow {R : Type*} [CommRing R] (d i : ℕ) :
    ((1 + (X : R[X])) ^ d).coeff i = (Nat.choose d i : R) := by
  rw [add_comm (1 : R[X]) X, add_pow]
  simp only [one_pow, mul_one]
  rw [coeff_finset_sum_aux]
  have hterm : ∀ m ∈ Finset.range (d + 1), ((X : R[X]) ^ m * (Nat.choose d m : R[X])).coeff i =
      if m = i then (Nat.choose d m : R) else 0 := fun m _ ↦ by
    rw [mul_comm, ← C_eq_natCast, coeff_C_mul, coeff_X_pow]
    by_cases hmi : m = i
    · subst hmi
      simp
    · simp [hmi, Ne.symm hmi]
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_ite_eq' (Finset.range (d + 1)) i (fun m ↦ (Nat.choose d m : R))]
  by_cases hi : i < d + 1
  · simp [Finset.mem_range.mpr hi]
  · simp [Finset.mem_range, hi, Nat.choose_eq_zero_of_lt (show d < i by omega)]

private theorem monic_and_natDegree_of_coeff {R : Type*} [CommRing R] [Nontrivial R]
    {P : R[X]} {d : ℕ} (hd : P.coeff d = 1) (hgt : ∀ i : ℕ, d < i → P.coeff i = 0) :
    P.Monic ∧ P.natDegree = d := by
  have hdeg : P.natDegree = d :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt)
      (Polynomial.le_natDegree_of_ne_zero (hd ▸ one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hd], hdeg⟩

private theorem omegaPoly_monic_and_deg (p n : ℕ) [Fact p.Prime] :
    (omegaPoly p n).Monic ∧ (omegaPoly p n).natDegree = p ^ n := by
  have hp_pos : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  refine monic_and_natDegree_of_coeff (d := p ^ n) ?_ fun i hi ↦ ?_
  · unfold omegaPoly
    rw [coeff_sub, coeff_one_add_X_pow, Nat.choose_self, Nat.cast_one, coeff_one]
    simp only [show p ^ n ≠ 0 by omega, ↓reduceIte, sub_zero]
  · unfold omegaPoly
    rw [coeff_sub, coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, coeff_one]
    simp only [show i ≠ 0 by omega, ↓reduceIte, sub_self]

/-- Every cyclotomic layer polynomial `ω_n(X)` is monic over `ℤ_[p]`. -/
theorem monic_omegaPoly (p n : ℕ) [Fact p.Prime] : (omegaPoly p n).Monic :=
  (omegaPoly_monic_and_deg p n).1

/-- Exact degree `(ω_n(X)).natDegree = p^n` over `ℤ_[p]`. -/
@[scoped simp]
theorem natDegree_omegaPoly (p n : ℕ) [Fact p.Prime] : (omegaPoly p n).natDegree = p ^ n :=
  (omegaPoly_monic_and_deg p n).2

private theorem nuStepPoly_monic_and_deg (p m : ℕ) [Fact p.Prime] (hp : 2 ≤ p) :
    (nuStepPoly p m).Monic ∧ (nuStepPoly p m).natDegree = (p - 1) * p ^ m := by
  have hpm_pos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  refine monic_and_natDegree_of_coeff (d := (p - 1) * p ^ m) ?_ fun i hi ↦ ?_
  · unfold nuStepPoly
    rw [coeff_finset_sum_aux]
    have hterm : ∀ j ∈ Finset.range p,
        (((1 : ℤ_[p][X]) + X) ^ (j * p ^ m)).coeff ((p - 1) * p ^ m) =
          if j = p - 1 then 1 else 0 := fun j hj ↦ by
      rw [coeff_one_add_X_pow]
      have hj_lt : j < p := Finset.mem_range.mp hj
      split_ifs with hjeq
      · subst hjeq
        rw [Nat.choose_self, Nat.cast_one]
      · rw [Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hpm_pos),
          Nat.cast_zero]
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_ite_eq' (Finset.range p) (p - 1) (fun _ ↦ (1 : ℤ_[p]))]
    simp [Finset.mem_range.mpr (by omega : p - 1 < p)]
  · unfold nuStepPoly
    rw [coeff_finset_sum_aux]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < p := Finset.mem_range.mp hj
    rw [coeff_one_add_X_pow,
      Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right (p ^ m) (by omega)) hi),
      Nat.cast_zero]

/-- Every cyclotomic step polynomial `ν_m(X)` is monic over `ℤ_[p]`. -/
theorem monic_nuStepPoly (p m : ℕ) [Fact p.Prime] (hp : 2 ≤ p) : (nuStepPoly p m).Monic :=
  (nuStepPoly_monic_and_deg p m hp).1

/-- Exact degree `(ν_m(X)).natDegree = (p - 1) * p^m` for `2 ≤ p`. -/
theorem natDegree_nuStepPoly (p m : ℕ) [Fact p.Prime] (hp : 2 ≤ p) :
    (nuStepPoly p m).natDegree = (p - 1) * p ^ m :=
  (nuStepPoly_monic_and_deg p m hp).2

/-- Frobenius congruence modulo `p` over `ZMod p`: reducing `ω_n(X)` gives `X^{p^n}`. -/
@[scoped simp]
theorem map_toZMod_omegaPoly (p n : ℕ) [Fact p.Prime] :
    (omegaPoly p n).map (PadicInt.toZMod (p := p)) = X ^ (p ^ n) := by
  unfold omegaPoly
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_X, add_pow_char_pow, one_pow, add_sub_cancel_left]

/-- Frobenius congruence modulo the maximal ideal of `ℤ_[p]` into `ResidueField ℤ_[p]`. -/
@[scoped simp]
theorem map_residue_omegaPoly (p n : ℕ) [Fact p.Prime] :
    (omegaPoly p n).map (IsLocalRing.residue ℤ_[p]) = X ^ (p ^ n) := by
  apply Polynomial.map_injective (PadicInt.residueField (p := p)).toRingHom
    (RingEquiv.injective _)
  rw [Polynomial.map_map, ← PadicInt.toZMod_eq_residueField_comp_residue,
    map_toZMod_omegaPoly, Polynomial.map_pow, Polynomial.map_X]

/-- Weierstrass divisibility of `ω_n(X)`: coefficients below degree `p^n` are divisible by `p`. -/
theorem dvd_coeff_omegaPoly_of_lt (p n : ℕ) [Fact p.Prime] {k : ℕ} (hk : k < p ^ n) :
    (p : ℤ_[p]) ∣ (omegaPoly p n).coeff k := by
  have hmap := congr_arg (fun P : (ZMod p)[X] ↦ P.coeff k) (map_toZMod_omegaPoly p n)
  rw [Polynomial.coeff_map, Polynomial.coeff_X_pow] at hmap
  simp only [show k ≠ p ^ n by omega, ↓reduceIte] at hmap
  have hker : (omegaPoly p n).coeff k ∈ RingHom.ker (PadicInt.toZMod (p := p)) := hmap
  rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker

/-- Prime divisibility of binomial coefficients `p ∣ Nat.choose (p^n) k` for `1 ≤ k < p^n`. -/
theorem dvd_choose_pow_of_lt (p n : ℕ) [Fact p.Prime] {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < p ^ n) :
    p ∣ Nat.choose (p ^ n) k := by
  have hdvd : (p : ℤ_[p]) ∣ (omegaPoly p n).coeff k := dvd_coeff_omegaPoly_of_lt p n hk2
  have hcoeff : (omegaPoly p n).coeff k = (Nat.choose (p ^ n) k : ℤ_[p]) := by
    unfold omegaPoly
    rw [coeff_sub, coeff_one_add_X_pow, coeff_one]
    simp only [show k ≠ 0 by omega, ↓reduceIte, sub_zero]
  rw [hcoeff] at hdvd
  exact (PadicInt.norm_natCast_lt_one_iff (p := p)).mp ((PadicInt.norm_lt_one_iff_dvd _).mpr hdvd)

/-- Exact polynomial expansion `ν_m(X) = ∑_{k=0}^{p-1} Nat.choose p (k + 1) * ω_m(X)^k`. -/
theorem nuStepPoly_eq_sum_omegaPoly_pow (p m : ℕ) [Fact p.Prime] :
    nuStepPoly p m =
      ∑ k ∈ Finset.range p, (Nat.choose p (k + 1) : ℤ_[p][X]) * (omegaPoly p m) ^ k := by
  apply mul_left_cancel₀ (monic_omegaPoly p m).ne_zero
  rw [← omegaPoly_succ_eq_mul]
  have h1 : (1 : ℤ_[p][X]) + omegaPoly p m = (1 + X) ^ (p ^ m) := by
    unfold omegaPoly
    ring
  have hlhs : omegaPoly p (m + 1) = (omegaPoly p m + 1) ^ p - 1 := by
    nth_rw 1 [omegaPoly]
    rw [pow_succ, pow_mul, ← h1, add_comm]
  rw [hlhs, add_pow]
  simp only [one_pow, mul_one]
  rw [Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    add_sub_cancel_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ]
  ring

/-! ### Section 2: Washington's Mod-`p` Nilpotency and Unit-Times-`p` Stabilization (`p ≥ 3`) -/

/-- The `n`-th cyclotomic layer operator `ω_n(T) = (1 + T)^{p^n} - 1` on a `ℤ_[p]`-module `L`. -/
noncomputable def omegaOp (p n : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (T : Module.End ℤ_[p] L) : Module.End ℤ_[p] L := Polynomial.aeval T (omegaPoly p n)

/-- The `m`-th cyclotomic step operator `ν_m(T) = ∑_{j=0}^{p-1} (1 + T)^{j p^m}` on `L`. -/
noncomputable def nuStepOp (p m : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (T : Module.End ℤ_[p] L) : Module.End ℤ_[p] L := Polynomial.aeval T (nuStepPoly p m)

/-- The multi-step transition operator `ν_{n_0, n}(T) = ∏_{m = n_0}^{n - 1} ν_m(T)` on `L`. -/
noncomputable def nuTowerOp (p n₀ n : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L]
    [Module ℤ_[p] L] (T : Module.End ℤ_[p] L) : Module.End ℤ_[p] L :=
  Polynomial.aeval T (nuTowerPoly p n₀ n)

/-- Mod-`p` topological nilpotency `T^d ∈ p • End(L)` of degree bound `d` (vanishing `μ`). -/
def IsTopologicallyNilpotent (p d : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L]
    [Module ℤ_[p] L] (T : Module.End ℤ_[p] L) : Prop :=
  ∃ S : Module.End ℤ_[p] L, T ^ d = (p : ℤ_[p]) • S

/-- Washington's unit-times-`p` condition `F = p • (1 + p • B)` with `1 + p • B` invertible. -/
def IsUnitMultiple (p : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (F : Module.End ℤ_[p] L) : Prop :=
  ∃ B : Module.End ℤ_[p] L, IsUnit (1 + (p : ℤ_[p]) • B) ∧ F = (p : ℤ_[p]) • (1 + (p : ℤ_[p]) • B)

/-- At layer `n = 0`, `ω_0(T) = T`. -/
@[scoped simp]
theorem omegaOp_zero (p : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (T : Module.End ℤ_[p] L) : omegaOp p 0 T = T := by
  unfold omegaOp
  rw [omegaPoly_zero, Polynomial.aeval_X]

/-- Explicit operator formula `ω_n(T) = (1 + T)^{p^n} - 1`. -/
theorem omegaOp_eq_pow_sub_one (p n : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L]
    [Module ℤ_[p] L] (T : Module.End ℤ_[p] L) : omegaOp p n T = (1 + T) ^ (p ^ n) - 1 := by
  unfold omegaOp omegaPoly
  rw [map_sub, map_pow, map_add, map_one, Polynomial.aeval_X]

/-- Explicit operator sum `ν_m(T) = ∑_{j=0}^{p-1} (1 + T)^{j p^m}`. -/
theorem nuStepOp_eq_sum (p m : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (T : Module.End ℤ_[p] L) : nuStepOp p m T = ∑ j ∈ Finset.range p, (1 + T) ^ (j * p ^ m) := by
  unfold nuStepOp nuStepPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_pow, map_add, map_one, Polynomial.aeval_X]

/-- Multiplicative telescoping of layer operators `ω_{m + 1}(T) = ω_m(T) * ν_m(T)`. -/
theorem omegaOp_succ_eq_mul (p m : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (T : Module.End ℤ_[p] L) : omegaOp p (m + 1) T = omegaOp p m T * nuStepOp p m T := by
  unfold omegaOp nuStepOp
  rw [← map_mul, ← omegaPoly_succ_eq_mul]

private theorem nuTowerOp_of_le (p : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (T : Module.End ℤ_[p] L) {n₀ n : ℕ} (h : n ≤ n₀) : nuTowerOp p n₀ n T = 1 := by
  unfold nuTowerOp
  rw [nuTowerPoly_of_le p h, map_one]

private theorem nuTowerOp_succ (p : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (T : Module.End ℤ_[p] L) {n₀ m : ℕ} (hm : n₀ ≤ m) :
    nuTowerOp p n₀ (m + 1) T = nuTowerOp p n₀ m T * nuStepOp p m T := by
  unfold nuTowerOp nuStepOp
  rw [← map_mul, ← nuTowerPoly_succ p hm]

/-- Multi-step factorization `ω_n(T) = ω_{n_0}(T) * ν_{n_0, n}(T)` for `n_0 ≤ n`. -/
theorem omegaOp_eq_mul_nuTowerOp (p : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L]
    [Module ℤ_[p] L] (T : Module.End ℤ_[p] L) {n₀ n : ℕ} (hn : n₀ ≤ n) :
    omegaOp p n T = omegaOp p n₀ T * nuTowerOp p n₀ n T := by
  unfold omegaOp nuTowerOp
  rw [← map_mul, ← omegaPoly_eq_mul_nuTowerPoly p hn]

/-- Image submodules `range(ω_n(T))` form a descending chain as `n` increases. -/
theorem range_omegaOp_le_of_le (p : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    (T : Module.End ℤ_[p] L) {m n : ℕ} (h : m ≤ n) :
    LinearMap.range (omegaOp p n T) ≤ LinearMap.range (omegaOp p m T) := by
  rintro y ⟨x, rfl⟩
  rw [omegaOp_eq_mul_nuTowerOp p T h]
  exact ⟨nuTowerOp p m n T x, rfl⟩

/-- Once `d ≤ p^m`, mod-`p` nilpotency `T^d ∈ p • End(L)` forces `ω_m(T) ∈ p • End(L)`. -/
theorem exists_omegaOp_eq_p_smul (p d m : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L]
    [Module ℤ_[p] L] {T : Module.End ℤ_[p] L} (ht : IsTopologicallyNilpotent p d T)
    (hd : d ≤ p ^ m) : ∃ W : Module.End ℤ_[p] L, omegaOp p m T = (p : ℤ_[p]) • W := by
  rcases ht with ⟨S, hS⟩
  have hexp : omegaOp p m T =
      (∑ k ∈ Finset.range (p ^ m), ((omegaPoly p m).coeff k) • T ^ k) + T ^ (p ^ m) := by
    unfold omegaOp
    conv_lhs => rw [(omegaPoly p m).as_sum_range_C_mul_X_pow]
    rw [natDegree_omegaPoly, map_sum]
    have hterm : ∀ k ∈ Finset.range (p ^ m + 1),
        (Polynomial.aeval T) (C ((omegaPoly p m).coeff k) * X ^ k) =
          ((omegaPoly p m).coeff k) • T ^ k := fun k _ ↦ by
      rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul]
    have hlead : (omegaPoly p m).coeff (p ^ m) = 1 := by
      have hm := monic_omegaPoly p m
      rwa [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_omegaPoly] at hm
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ, hlead, one_smul]
  let qcoeff : ℕ → ℤ_[p] := fun k ↦
    if k = 0 then 0 else ((Nat.choose (p ^ m) k / p : ℕ) : ℤ_[p])
  have hsum : (∑ k ∈ Finset.range (p ^ m), ((omegaPoly p m).coeff k) • T ^ k) =
      (p : ℤ_[p]) • ∑ k ∈ Finset.range (p ^ m), (qcoeff k) • T ^ k := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < p ^ m := Finset.mem_range.mp hk
    rw [smul_smul]
    congr 1
    unfold omegaPoly qcoeff
    rw [coeff_sub, coeff_one_add_X_pow, coeff_one]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte, sub_zero]
      exact_mod_cast (Nat.mul_div_cancel' (dvd_choose_pow_of_lt p m (by omega) hk_lt)).symm
  have htop : T ^ (p ^ m) = (p : ℤ_[p]) • (S * T ^ (p ^ m - d)) := by
    conv_lhs => rw [(Nat.add_sub_of_le hd).symm]
    rw [pow_add, hS, smul_mul_assoc]
  exact ⟨(∑ k ∈ Finset.range (p ^ m), (qcoeff k) • T ^ k) + S * T ^ (p ^ m - d),
    by rw [hexp, hsum, htop, smul_add]⟩

/-- For every odd prime `p ≥ 3`, if `ω_m(T) = p • W`, then `ν_m(T) = p • (1 + p • B)` in
`Module.End ℤ_[p] L`. -/
theorem exists_nuStepOp_eq_p_smul_one_add (p m : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) {L : Type*}
    [AddCommGroup L] [Module ℤ_[p] L] {T W : Module.End ℤ_[p] L}
    (hW : omegaOp p m T = (p : ℤ_[p]) • W) :
    ∃ B : Module.End ℤ_[p] L, nuStepOp p m T = (p : ℤ_[p]) • (1 + (p : ℤ_[p]) • B) := by
  have hexp : nuStepOp p m T =
      ∑ k ∈ Finset.range p, (Nat.choose p (k + 1) : ℤ_[p]) • (omegaOp p m T) ^ k := by
    unfold nuStepOp
    rw [nuStepPoly_eq_sum_omegaPoly_pow, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_natCast, map_pow, Nat.cast_smul_eq_nsmul ℤ_[p], ← nsmul_eq_mul]
    rfl
  rw [hW, congr_arg Finset.range (show p = (p - 2) + 1 + 1 by omega),
    Finset.sum_range_succ', pow_zero, Nat.choose_one_right, Finset.sum_range_succ] at hexp
  have hmid : (∑ j ∈ Finset.range (p - 2),
        (Nat.choose p (j + 1 + 1) : ℤ_[p]) • ((p : ℤ_[p]) • W) ^ (j + 1)) =
      (p : ℤ_[p]) • ((p : ℤ_[p]) • ∑ j ∈ Finset.range (p - 2),
        (((Nat.choose p (j + 2) / p : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ j) • W ^ (j + 1)) := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < p - 2 := Finset.mem_range.mp hj
    have hdvd : p ∣ Nat.choose p (j + 2) := by
      have hdvd1 := dvd_choose_pow_of_lt p 1 (k := j + 2) (by omega)
        (lt_of_lt_of_eq (by omega) (pow_one p).symm)
      rwa [pow_one] at hdvd1
    have hcast : (p : ℤ_[p]) * ((Nat.choose p (j + 2) / p : ℕ) : ℤ_[p]) =
        (Nat.choose p (j + 2) : ℤ_[p]) := by exact_mod_cast Nat.mul_div_cancel' hdvd
    rw [smul_pow, pow_succ', smul_smul, smul_smul, smul_smul]
    congr 1
    rw [← hcast]
    ring
  have hlast : (Nat.choose p ((p - 2) + 1 + 1) : ℤ_[p]) • ((p : ℤ_[p]) • W) ^ ((p - 2) + 1) =
      (p : ℤ_[p]) • ((p : ℤ_[p]) • (((p : ℤ_[p]) ^ (p - 3)) • W ^ (p - 1))) := by
    rw [show (p - 2) + 1 + 1 = p by omega, Nat.choose_self, Nat.cast_one, one_smul, smul_pow,
      show (p - 2) + 1 = p - 1 by omega]
    have hpow : (p : ℤ_[p]) ^ (p - 1) = (p : ℤ_[p]) * ((p : ℤ_[p]) * (p : ℤ_[p]) ^ (p - 3)) := by
      rw [show p - 1 = (p - 3) + 1 + 1 by omega, pow_succ, pow_succ]
      ring
    rw [hpow, smul_smul, smul_smul, mul_assoc]
  refine ⟨(∑ j ∈ Finset.range (p - 2),
      (((Nat.choose p (j + 2) / p : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ j) • W ^ (j + 1)) +
    ((p : ℤ_[p]) ^ (p - 3)) • W ^ (p - 1), ?_⟩
  rw [hexp, hmid, hlast]
  simp only [smul_add]
  abel

/-- Over the local ring `ℤ_[p]`, any square matrix congruent to `1` modulo `p` is invertible. -/
theorem isUnit_one_add_p_smul_matrix (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℤ_[p]) : IsUnit ((1 : Matrix ι ι ℤ_[p]) + (p : ℤ_[p]) • B) := by
  have hmap : (PadicInt.toZMod (p := p)).mapMatrix ((1 : Matrix ι ι ℤ_[p]) + (p : ℤ_[p]) • B) =
      (1 : Matrix ι ι (ZMod p)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hdet_mod :
      PadicInt.toZMod (p := p) (Matrix.det ((1 : Matrix ι ι ℤ_[p]) + (p : ℤ_[p]) • B)) = 1 := by
    rw [RingHom.map_det, hmap, Matrix.det_one]
  refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
  by_contra hnot
  have hdvd : (p : ℤ_[p]) ∣ Matrix.det ((1 : Matrix ι ι ℤ_[p]) + (p : ℤ_[p]) • B) :=
    (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hnot)
  have hker : Matrix.det ((1 : Matrix ι ι ℤ_[p]) + (p : ℤ_[p]) • B) ∈
      RingHom.ker (PadicInt.toZMod (p := p)) := by
    rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  rw [RingHom.mem_ker, hdet_mod] at hker
  exact one_ne_zero hker

/-- On any finite free `ℤ_[p]`-module `L`, `1 + p • B` is a `ℤ_[p]`-linear automorphism of `L`. -/
theorem isUnit_one_add_p_smul_end (p : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L]
    [Module ℤ_[p] L] [Module.Free ℤ_[p] L] [Module.Finite ℤ_[p] L] (B : Module.End ℤ_[p] L) :
    IsUnit ((1 : Module.End ℤ_[p] L) + (p : ℤ_[p]) • B) := by
  classical
  let e := LinearMap.toMatrixAlgEquiv (Module.Free.chooseBasis ℤ_[p] L)
  have hu : IsUnit (e ((1 : Module.End ℤ_[p] L) + (p : ℤ_[p]) • B)) := by
    rw [map_add, map_one, map_smul]
    exact isUnit_one_add_p_smul_matrix p (e B)
  simpa using e.symm.toRingEquiv.toRingHom.isUnit_map hu

/-- Washington's unit-times-`p` theorem (Lemma 13.15) for `p ≥ 3` and `d ≤ p^m`. -/
theorem isUnitMultiple_nuStepOp_of_le (p d m : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) {L : Type*}
    [AddCommGroup L] [Module ℤ_[p] L] [Module.Free ℤ_[p] L] [Module.Finite ℤ_[p] L]
    {T : Module.End ℤ_[p] L} (ht : IsTopologicallyNilpotent p d T) (hd : d ≤ p ^ m) :
    IsUnitMultiple p (nuStepOp p m T) := by
  rcases exists_omegaOp_eq_p_smul p d m ht hd with ⟨W, hW⟩
  rcases exists_nuStepOp_eq_p_smul_one_add p m hp3 hW with ⟨B, hB⟩
  exact ⟨B, isUnit_one_add_p_smul_end p B, hB⟩

/-- Right-composing any endomorphism `G` with `IsUnitMultiple p F` scales `range G` by `p`. -/
theorem range_mul_of_isUnitMultiple (p : ℕ) [Fact p.Prime] {L : Type*} [AddCommGroup L]
    [Module ℤ_[p] L] (G : Module.End ℤ_[p] L) {F : Module.End ℤ_[p] L}
    (hF : IsUnitMultiple p F) : LinearMap.range (G * F) = (p : ℤ_[p]) • LinearMap.range G := by
  rcases hF with ⟨B, ⟨u, hu⟩, rfl⟩
  ext y
  rw [Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨G ((1 + (p : ℤ_[p]) • B) x),
      ⟨(1 + (p : ℤ_[p]) • B) x, rfl⟩, by simpa using hx⟩,
    fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨(u⁻¹ : (Module.End ℤ_[p] L)ˣ).val x, ?_⟩⟩
  have hux : ((1 : Module.End ℤ_[p] L) + (p : ℤ_[p]) • B)
      ((u⁻¹ : (Module.End ℤ_[p] L)ˣ).val x) = x := by
    rw [← hu]
    exact LinearMap.congr_fun (Units.mul_inv u) x
  change G ((p : ℤ_[p]) • (((1 : Module.End ℤ_[p] L) + (p : ℤ_[p]) • B)
    ((u⁻¹ : (Module.End ℤ_[p] L)ˣ).val x))) = y
  rw [hux, map_smul, hy]

/-- Washington range stabilization: for `p ≥ 3` and `d ≤ p^m`,
`LinearMap.range (ω_{m+1}(T)) = p • LinearMap.range (ω_m(T))`. -/
theorem range_omegaOp_succ_eq_p_smul (p d m : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) {L : Type*}
    [AddCommGroup L] [Module ℤ_[p] L] [Module.Free ℤ_[p] L] [Module.Finite ℤ_[p] L]
    {T : Module.End ℤ_[p] L} (ht : IsTopologicallyNilpotent p d T) (hd : d ≤ p ^ m) :
    LinearMap.range (omegaOp p (m + 1) T) = (p : ℤ_[p]) • LinearMap.range (omegaOp p m T) := by
  rw [omegaOp_succ_eq_mul]
  exact range_mul_of_isUnitMultiple p (omegaOp p m T)
    (isUnitMultiple_nuStepOp_of_le p d m hp3 ht hd)

/-- Multi-step range stabilization: for `p ≥ 3`, `d ≤ p^{n_0}`, and `n_0 ≤ n`,
`LinearMap.range (ω_n(T)) = (p^{n - n_0}) • LinearMap.range (ω_{n_0}(T))`. -/
theorem range_omegaOp_eq_p_pow_smul (p d : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) {L : Type*}
    [AddCommGroup L] [Module ℤ_[p] L] [Module.Free ℤ_[p] L] [Module.Finite ℤ_[p] L]
    {T : Module.End ℤ_[p] L} (ht : IsTopologicallyNilpotent p d T) {n₀ n : ℕ}
    (hd : d ≤ p ^ n₀) (hn : n₀ ≤ n) :
    LinearMap.range (omegaOp p n T) =
      ((p : ℤ_[p]) ^ (n - n₀)) • LinearMap.range (omegaOp p n₀ T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => rw [Nat.add_zero, Nat.sub_self, pow_zero, one_smul]
  | succ k ih =>
    have hle : n₀ ≤ n₀ + k := Nat.le_add_right n₀ k
    have hd_k : d ≤ p ^ (n₀ + k) := le_trans hd (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hle)
    rw [← Nat.add_assoc, range_omegaOp_succ_eq_p_smul p d (n₀ + k) hp3 ht hd_k, ih hle,
      show n₀ + k + 1 - n₀ = (n₀ + k - n₀) + 1 by omega, pow_succ', mul_smul]

/-! ### Section 3: Sublattice `p`-Scaling and Iwasawa-Washington Layer Growth Laws -/

private noncomputable def quotientProdSubmoduleEquiv {R G : Type*} [Ring R] [AddCommGroup G]
    [Module R G] (M : Submodule R G) : (G ⧸ M) × ↥M ≃ G where
  toFun qh := Quotient.out qh.1 + qh.2.1
  invFun g :=
    ⟨Submodule.Quotient.mk g,
      ⟨g - Quotient.out (Submodule.Quotient.mk (p := M) g), by
        rw [← Submodule.Quotient.mk_eq_zero M, Submodule.Quotient.mk_sub,
          show Submodule.Quotient.mk (p := M) (Quotient.out (Submodule.Quotient.mk (p := M) g)) =
            Submodule.Quotient.mk (p := M) g from Quotient.out_eq _,
          sub_self]⟩⟩
  left_inv := by
    rintro ⟨q, ⟨m, hm⟩⟩
    have hmk : Submodule.Quotient.mk (p := M) (Quotient.out q + m) = q := by
      rw [Submodule.Quotient.mk_add, show Submodule.Quotient.mk (p := M) (Quotient.out q) = q from
        Quotient.out_eq q, (Submodule.Quotient.mk_eq_zero M).mpr hm, add_zero]
    ext
    · exact hmk
    · dsimp only
      rw [hmk]
      abel
  right_inv g := by
    dsimp only
    abel

private theorem natCard_eq_quotient_mul {R G : Type*} [Ring R] [AddCommGroup G] [Module R G]
    (M : Submodule R G) : Nat.card G = Nat.card (G ⧸ M) * Nat.card ↥M := by
  rw [← Nat.card_congr (quotientProdSubmoduleEquiv M), Nat.card_prod]

private theorem quotient_p_smul_top_card (p d : ℕ) [Fact p.Prime] :
    Finite ((Fin d → ℤ_[p]) ⧸ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] (Fin d → ℤ_[p])))) ∧
      Nat.card ((Fin d → ℤ_[p]) ⧸ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] (Fin d → ℤ_[p])))) =
        p ^ d := by
  let pV : Submodule ℤ_[p] (Fin d → ℤ_[p]) := (p : ℤ_[p]) • ⊤
  let π : (Fin d → ℤ_[p]) →+ (Fin d → ZMod p) :=
    { toFun := fun v i ↦ PadicInt.toZMod (p := p) (v i)
      map_zero' := funext fun _ ↦ map_zero _
      map_add' := fun u v ↦ funext fun i ↦ map_add _ (u i) (v i) }
  have hsurj : Function.Surjective π := fun w ↦ by
    choose v hv using fun i ↦ ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (w i)
    exact ⟨v, funext hv⟩
  have hker : π.ker = pV.toAddSubgroup := by
    ext v
    rw [AddMonoidHom.mem_ker, funext_iff, Submodule.mem_toAddSubgroup,
      Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨fun hv ↦ ?_, fun ⟨u, _, hvu⟩ i ↦ ?_⟩
    · have hdvd : ∀ i, (p : ℤ_[p]) ∣ v i := fun i ↦ by
        have hmem : v i ∈ RingHom.ker (PadicInt.toZMod (p := p)) := hv i
        rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
      choose u hu using hdvd
      exact ⟨u, Submodule.mem_top, funext fun i ↦ (hu i).symm⟩
    · subst hvu
      change PadicInt.toZMod (p := p) ((p : ℤ_[p]) * u i) = 0
      simp
  have heq : ((Fin d → ℤ_[p]) ⧸ pV) ≃+ (Fin d → ZMod p) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj)
  refine ⟨Finite.of_equiv (Fin d → ZMod p) heq.symm.toEquiv, ?_⟩
  rw [Nat.card_congr heq.toEquiv, Nat.card_pi]
  simp

private theorem quotient_p_smul_aux (p d : ℕ) [Fact p.Prime]
    (K : Submodule ℤ_[p] (Fin d → ℤ_[p])) [Finite ((Fin d → ℤ_[p]) ⧸ K)] :
    Finite ((Fin d → ℤ_[p]) ⧸ ((p : ℤ_[p]) • K)) ∧
      Nat.card ((Fin d → ℤ_[p]) ⧸ ((p : ℤ_[p]) • K)) =
        p ^ d * Nat.card ((Fin d → ℤ_[p]) ⧸ K) := by
  let pV : Submodule ℤ_[p] (Fin d → ℤ_[p]) := (p : ℤ_[p]) • ⊤
  let pK : Submodule ℤ_[p] (Fin d → ℤ_[p]) := (p : ℤ_[p]) • K
  let M : Submodule ℤ_[p] ((Fin d → ℤ_[p]) ⧸ pK) := pV.map pK.mkQ
  let φ : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] (Fin d → ℤ_[p]) ⧸ pK :=
    pK.mkQ.comp (DistribSMul.toLinearMap ℤ_[p] (Fin d → ℤ_[p]) (p : ℤ_[p]))
  have hker : LinearMap.ker φ = K := by
    ext v
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (p := pK) ((p : ℤ_[p]) • v) = 0 ↔ v ∈ K
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨fun ⟨w, hw, heq⟩ ↦ ?_, fun hv ↦ ⟨v, hv, rfl⟩⟩
    have hvw : w = v := funext fun i ↦ mul_left_cancel₀
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (congr_fun heq i)
    rwa [← hvw]
  have hrange : LinearMap.range φ = M := by
    ext q
    simp only [φ, M, pV, LinearMap.mem_range, LinearMap.comp_apply, DistribSMul.toLinearMap_apply,
      Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨(p : ℤ_[p]) • v, ⟨v, rfl⟩, hv⟩, fun ⟨_, ⟨v, rfl⟩, hv⟩ ↦ ⟨v, hv⟩⟩
  have hequivM : ((Fin d → ℤ_[p]) ⧸ K) ≃ₗ[ℤ_[p]] ↥M :=
    (Submodule.quotEquivOfEq K (LinearMap.ker φ) hker.symm).trans
      ((LinearMap.quotKerEquivRange φ).trans (LinearEquiv.ofEq _ _ hrange))
  have hle : pK ≤ pV := fun x hx ↦ by
    rw [Submodule.mem_smul_pointwise_iff_exists] at hx ⊢
    rcases hx with ⟨k, _, rfl⟩
    exact ⟨k, Submodule.mem_top, rfl⟩
  have hequivQ : (((Fin d → ℤ_[p]) ⧸ pK) ⧸ M) ≃ₗ[ℤ_[p]] ((Fin d → ℤ_[p]) ⧸ pV) :=
    Submodule.quotientQuotientEquivQuotient pK pV hle
  have htop := quotient_p_smul_top_card p d
  have hfinM : Finite ↥M := Finite.of_equiv ((Fin d → ℤ_[p]) ⧸ K) hequivM.toEquiv
  have hfinQ : Finite (((Fin d → ℤ_[p]) ⧸ pK) ⧸ M) := by
    have := htop.1
    exact Finite.of_equiv ((Fin d → ℤ_[p]) ⧸ pV) hequivQ.symm.toEquiv
  refine ⟨Finite.of_equiv ((((Fin d → ℤ_[p]) ⧸ pK) ⧸ M) × ↥M) (quotientProdSubmoduleEquiv M), ?_⟩
  rw [natCard_eq_quotient_mul M, Nat.card_congr hequivQ.toEquiv, htop.2,
    Nat.card_congr hequivM.symm.toEquiv]

/-- If `K ≤ (Fin d → ℤ_[p])` has finite quotient, then `p • K` also has finite quotient. -/
theorem finite_quotient_p_smul (p d : ℕ) [Fact p.Prime]
    (K : Submodule ℤ_[p] (Fin d → ℤ_[p])) [Finite ((Fin d → ℤ_[p]) ⧸ K)] :
    Finite ((Fin d → ℤ_[p]) ⧸ ((p : ℤ_[p]) • K)) := (quotient_p_smul_aux p d K).1

/-- Exact sublattice `p`-scaling index formula `|L / (p • K)| = p^d |L / K|`. -/
theorem natCard_quotient_p_smul (p d : ℕ) [Fact p.Prime]
    (K : Submodule ℤ_[p] (Fin d → ℤ_[p])) [Finite ((Fin d → ℤ_[p]) ⧸ K)] :
    Nat.card ((Fin d → ℤ_[p]) ⧸ ((p : ℤ_[p]) • K)) =
      p ^ d * Nat.card ((Fin d → ℤ_[p]) ⧸ K) := (quotient_p_smul_aux p d K).2

/-- Exact `p`-adic valuation step `padicValNat p |L / (p • K)| = padicValNat p |L / K| + d`. -/
theorem padicValNat_quotient_p_smul (p d : ℕ) [Fact p.Prime]
    (K : Submodule ℤ_[p] (Fin d → ℤ_[p])) [Finite ((Fin d → ℤ_[p]) ⧸ K)] :
    padicValNat p (Nat.card ((Fin d → ℤ_[p]) ⧸ ((p : ℤ_[p]) • K))) =
      padicValNat p (Nat.card ((Fin d → ℤ_[p]) ⧸ K)) + d := by
  rw [natCard_quotient_p_smul p d K, Nat.padicValNat_def, Nat.padicValNat_def,
    multiplicity_base_pow_mul (Fact.out : p.Prime).one_lt Nat.card_pos.ne' d]

/-- Iterated `p^k`-scaling preserves finiteness and multiplies quotient cardinality by `p^{d k}`. -/
theorem natCard_quotient_p_pow_smul (p d k : ℕ) [Fact p.Prime]
    (K : Submodule ℤ_[p] (Fin d → ℤ_[p])) [Finite ((Fin d → ℤ_[p]) ⧸ K)] :
    Finite ((Fin d → ℤ_[p]) ⧸ (((p : ℤ_[p]) ^ k) • K)) ∧
      Nat.card ((Fin d → ℤ_[p]) ⧸ (((p : ℤ_[p]) ^ k) • K)) =
        p ^ (d * k) * Nat.card ((Fin d → ℤ_[p]) ⧸ K) := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul, Nat.mul_zero, pow_zero, one_mul]
    exact ⟨inferInstance, rfl⟩
  | succ k ih =>
    have hfin_k : Finite ((Fin d → ℤ_[p]) ⧸ (((p : ℤ_[p]) ^ k) • K)) := ih.1
    rw [pow_succ', mul_smul]
    refine ⟨finite_quotient_p_smul p d (((p : ℤ_[p]) ^ k) • K), ?_⟩
    rw [natCard_quotient_p_smul p d (((p : ℤ_[p]) ^ k) • K), ih.2, ← mul_assoc, ← pow_add,
      show d + d * k = d * (k + 1) by ring]

/-- Every finite `ℤ_[p]`-module has `p`-power cardinality `p ^ padicValNat p (Nat.card Q)`. -/
theorem natCard_eq_pow_padicValNat_of_module (p : ℕ) [Fact p.Prime] (Q : Type*) [AddCommGroup Q]
    [Module ℤ_[p] Q] [Finite Q] : Nat.card Q = p ^ padicValNat p (Nat.card Q) := by
  have hpos : 0 < Nat.card Q := Nat.card_pos
  have hp_prime : p.Prime := Fact.out
  have hdecomp := Nat.divMaxPow_mul_pow_padicValNat p (Nat.card Q)
  suffices hm1 : (Nat.card Q).divMaxPow p = 1 by
    rw [hm1, one_mul] at hdecomp
    exact hdecomp.symm
  by_contra hm_ne
  have hm_pos : 0 < (Nat.card Q).divMaxPow p := by
    by_contra hm0
    rw [show (Nat.card Q).divMaxPow p = 0 by omega, zero_mul] at hdecomp
    omega
  let q := ((Nat.card Q).divMaxPow p).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_m : q ∣ (Nat.card Q).divMaxPow p := Nat.minFac_dvd _
  have hq_dvd_card : q ∣ Nat.card Q := hdecomp ▸ dvd_mul_of_dvd_left hq_dvd_m _
  have hp_cop_q : p.Coprime q := hp_prime.coprime_iff_not_dvd.mpr fun hpq ↦
    Nat.not_dvd_divMaxPow hp_prime.one_lt hpos.ne' (dvd_trans hpq hq_dvd_m)
  have hfinQ : Fintype Q := Fintype.ofFinite Q
  have hq_fact : Fact q.Prime := ⟨hq_prime⟩
  rw [Nat.card_eq_fintype_card] at hq_dvd_card
  rcases exists_prime_addOrderOf_dvd_card q hq_dvd_card with ⟨x, hx⟩
  have hqx_zero : (q : ℤ_[p]) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul ℤ_[p] q x, ← hx]
    exact addOrderOf_nsmul_eq_zero x
  rcases PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hp_cop_q) with ⟨u, hu⟩
  have hx_zero : x = 0 := by
    calc
      x = ((u⁻¹ : ℤ_[p]ˣ).val * u.val) • x := by rw [Units.inv_mul, one_smul]
      _ = (u⁻¹ : ℤ_[p]ˣ).val • ((q : ℤ_[p]) • x) := by rw [mul_smul, hu]
      _ = 0 := by rw [hqx_zero, smul_zero]
  rw [hx_zero, addOrderOf_zero] at hx
  have hq_ge : 2 ≤ q := hq_prime.two_le
  omega

/-- Submodule inclusion monotonicity for quotient finiteness, cardinality divisibility, and
`p`-adic valuation. -/
theorem quotient_card_dvd_and_padicValNat_le (p : ℕ) [Fact p.Prime] {R G : Type*} [Ring R]
    [AddCommGroup G] [Module R G] {K₁ K₂ : Submodule R G} (hle : K₁ ≤ K₂) [Finite (G ⧸ K₁)] :
    Finite (G ⧸ K₂) ∧ Nat.card (G ⧸ K₂) ∣ Nat.card (G ⧸ K₁) ∧
      padicValNat p (Nat.card (G ⧸ K₂)) ≤ padicValNat p (Nat.card (G ⧸ K₁)) := by
  let f := Submodule.factor hle
  have hsurj : Function.Surjective f := Submodule.factor_surjective hle
  have hfin₂ : Finite (G ⧸ K₂) := Finite.of_surjective f hsurj
  have hcard : Nat.card (G ⧸ K₁) = Nat.card (G ⧸ K₂) * Nat.card ↥(LinearMap.ker f) := by
    rw [natCard_eq_quotient_mul (LinearMap.ker f),
      Nat.card_congr (LinearMap.quotKerEquivOfSurjective f hsurj).toEquiv]
  have hdvd : Nat.card (G ⧸ K₂) ∣ Nat.card (G ⧸ K₁) := ⟨Nat.card ↥(LinearMap.ker f), hcard⟩
  have hp_ne1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  refine ⟨hfin₂, hdvd, ?_⟩
  rw [Nat.padicValNat_def, Nat.padicValNat_def,
    ← Nat.pow_dvd_iff_le_multiplicity hp_ne1 Nat.card_pos.ne']
  exact dvd_trans ((Nat.pow_dvd_iff_le_multiplicity hp_ne1 Nat.card_pos.ne').mpr le_rfl) hdvd

/-- Nonvanishing determinant guarantees finiteness of `(Fin d → ℤ_[p]) ⧸ range(toLin' M)`. -/
theorem finite_quotient_range_of_det_ne_zero (p d : ℕ) [Fact p.Prime]
    {M : Matrix (Fin d) (Fin d) ℤ_[p]} (hdet : Matrix.det M ≠ 0) :
    Finite ((Fin d → ℤ_[p]) ⧸ LinearMap.range (Matrix.toLin' M)) := by
  let k := (Matrix.det M).valuation
  let u := PadicInt.unitCoeff hdet
  have hspec : Matrix.det M = u.val * (p : ℤ_[p]) ^ k := PadicInt.unitCoeff_spec hdet
  have hle : ((p : ℤ_[p]) ^ k) • (⊤ : Submodule ℤ_[p] (Fin d → ℤ_[p])) ≤
      LinearMap.range (Matrix.toLin' M) := fun w hw ↦ by
    rw [Submodule.mem_smul_pointwise_iff_exists] at hw
    rcases hw with ⟨v, _, rfl⟩
    refine ⟨(u⁻¹ : ℤ_[p]ˣ).val • Matrix.toLin' M.adjugate v, ?_⟩
    rw [map_smul, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, Matrix.mul_adjugate, map_smul,
      Matrix.toLin'_one, LinearMap.smul_apply, LinearMap.id_apply, hspec, smul_smul, ← mul_assoc,
      Units.inv_mul, one_mul]
  have hfin_pk :
      Finite ((Fin d → ℤ_[p]) ⧸ (((p : ℤ_[p]) ^ k) • (⊤ : Submodule ℤ_[p] (Fin d → ℤ_[p])))) :=
    (natCard_quotient_p_pow_smul p d k ⊤).1
  exact (quotient_card_dvd_and_padicValNat_le p hle).1

/-- Exact Iwasawa-Washington linear growth `(e n : ℤ) = lam * n + nu` for all `n ≥ n_0`. -/
def HasLinearGrowth (lam n₀ : ℕ) (nu : ℤ) (e : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → ((e n : ℕ) : ℤ) = (lam : ℤ) * (n : ℤ) + nu

/-- Uniform non-asymptotic linear upper bound `e n ≤ lam * n + c_0` across every layer `n ≥ 0`. -/
def HasUniformBound (lam c₀ : ℕ) (e : ℕ → ℕ) : Prop := ∀ n : ℕ, e n ≤ lam * n + c₀

/-- Uniqueness of BOTH the slope `lam` and the integer intercept `nu` in `HasLinearGrowth`. -/
theorem hasLinearGrowth_unique {lam₁ lam₂ n₀ : ℕ} {nu₁ nu₂ : ℤ} {e : ℕ → ℕ}
    (h₁ : HasLinearGrowth lam₁ n₀ nu₁ e) (h₂ : HasLinearGrowth lam₂ n₀ nu₂ e) :
    lam₁ = lam₂ ∧ nu₁ = nu₂ := by
  have heq₀ : (lam₁ : ℤ) * (n₀ : ℤ) + nu₁ = (lam₂ : ℤ) * (n₀ : ℤ) + nu₂ := by
    rw [← h₁ n₀ le_rfl, ← h₂ n₀ le_rfl]
  have heq₁ : (lam₁ : ℤ) * ((n₀ + 1 : ℕ) : ℤ) + nu₁ =
      (lam₂ : ℤ) * ((n₀ + 1 : ℕ) : ℤ) + nu₂ := by
    rw [← h₁ (n₀ + 1) (Nat.le_add_right n₀ 1), ← h₂ (n₀ + 1) (Nat.le_add_right n₀ 1)]
  push_cast at heq₁
  have hlam : lam₁ = lam₂ := by exact_mod_cast (show (lam₁ : ℤ) = (lam₂ : ℤ) by linarith)
  subst hlam
  exact ⟨rfl, by linarith⟩

/-- Iwasawa-Washington theorem for stabilized `p`-Sylow layer families `|A_{n+1}| = p^d |A_n|`
(`n ≥ n_0`): exact `ℕ` shift formula and `ℤ` linear formula `(e_n : ℤ) = d n + ν` above `n_0`. -/
theorem stabilized_tower_linear_growth (p d n₀ : ℕ) [Fact p.Prime] (A : ℕ → Type*)
    [∀ n, AddCommGroup (A n)] [∀ n, Finite (A n)]
    (hstep : ∀ n : ℕ, n₀ ≤ n → Nat.card (A (n + 1)) = p ^ d * Nat.card (A n)) :
    (∀ n : ℕ, (hn : n₀ ≤ n) →
      padicValNat p (Nat.card (A n)) = padicValNat p (Nat.card (A n₀)) + d * (n - n₀)) ∧
    HasLinearGrowth d n₀ ((padicValNat p (Nat.card (A n₀)) : ℤ) - (d : ℤ) * (n₀ : ℤ))
      (fun n ↦ padicValNat p (Nat.card (A n))) := by
  have hshift : ∀ n : ℕ, n₀ ≤ n →
      padicValNat p (Nat.card (A n)) = padicValNat p (Nat.card (A n₀)) + d * (n - n₀) := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => rw [Nat.add_zero, Nat.sub_self, Nat.mul_zero, add_zero]
    | succ k ih =>
      have hle : n₀ ≤ n₀ + k := Nat.le_add_right n₀ k
      rw [← Nat.add_assoc, hstep (n₀ + k) hle, Nat.padicValNat_def,
        multiplicity_base_pow_mul (Fact.out : p.Prime).one_lt Nat.card_pos.ne' d,
        ← Nat.padicValNat_def, ih hle, show n₀ + k + 1 - n₀ = (n₀ + k - n₀) + 1 by omega]
      ring
  refine ⟨hshift, fun n hn ↦ ?_⟩
  dsimp only
  rw [hshift n hn]
  push_cast
  rw [Nat.cast_sub hn]
  ring

/-- Explicit non-asymptotic all-layer linear upper bound `e_n ≤ d n + C_0` and
`|A_n| ≤ p^{d n + C_0}` for EVERY `n : ℕ` (`n ≥ 0`) on any stabilized `ℤ_[p]`-module tower. -/
theorem stabilized_tower_uniform_bound (p d n₀ : ℕ) [Fact p.Prime] (A : ℕ → Type*)
    [∀ n, AddCommGroup (A n)] [∀ n, Module ℤ_[p] (A n)] [∀ n, Finite (A n)]
    (hstep : ∀ n : ℕ, n₀ ≤ n → Nat.card (A (n + 1)) = p ^ d * Nat.card (A n)) :
    HasUniformBound d
      (Finset.sup (Finset.range (n₀ + 1)) (fun k ↦ padicValNat p (Nat.card (A k))))
      (fun n ↦ padicValNat p (Nat.card (A n))) ∧
    ∀ n : ℕ, Nat.card (A n) ≤ p ^ (d * n +
      Finset.sup (Finset.range (n₀ + 1)) (fun k ↦ padicValNat p (Nat.card (A k)))) := by
  let C₀ := Finset.sup (Finset.range (n₀ + 1)) (fun k ↦ padicValNat p (Nat.card (A k)))
  have hub : HasUniformBound d C₀ (fun n ↦ padicValNat p (Nat.card (A n))) := fun n ↦ by
    dsimp only
    by_cases h : n ≤ n₀
    · have hsup : padicValNat p (Nat.card (A n)) ≤ C₀ :=
        Finset.le_sup (f := fun k ↦ padicValNat p (Nat.card (A k)))
          (Finset.mem_range.mpr (by omega))
      omega
    · have hshift := (stabilized_tower_linear_growth p d n₀ A hstep).1 n (by omega)
      have hsup₀ : padicValNat p (Nat.card (A n₀)) ≤ C₀ :=
        Finset.le_sup (f := fun k ↦ padicValNat p (Nat.card (A k)))
          (Finset.mem_range.mpr (by omega))
      have hsub : d * (n - n₀) ≤ d * n := Nat.mul_le_mul_left d (Nat.sub_le n n₀)
      omega
  refine ⟨hub, fun n ↦ ?_⟩
  rw [natCard_eq_pow_padicValNat_of_module p (A n)]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hub n)

/-- Finiteness at stabilization layer `n_0` propagates to EVERY layer `n : ℕ` (`n < n_0` and
`n ≥ n_0`) of `(Fin d → ℤ_[p]) ⧸ range(ω_n(T))`. -/
theorem finite_quotient_omegaOp_all_layers (p d : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    {T : Module.End ℤ_[p] (Fin d → ℤ_[p])} (ht : IsTopologicallyNilpotent p d T) {n₀ : ℕ}
    (hd : d ≤ p ^ n₀) [Finite ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n₀ T))] (n : ℕ) :
    Finite ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n T)) := by
  by_cases h : n ≤ n₀
  · exact (quotient_card_dvd_and_padicValNat_le p (range_omegaOp_le_of_le p T h)).1
  · rw [range_omegaOp_eq_p_pow_smul p d hp3 ht hd (by omega)]
    exact (natCard_quotient_p_pow_smul p d (n - n₀) (LinearMap.range (omegaOp p n₀ T))).1

/-- Exact `ℕ` shift formula and `ℤ` linear formula for `(Fin d → ℤ_[p]) ⧸ range(ω_n(T))` above
`n_0` (`3 ≤ p`, `d ≤ p^{n_0}`). -/
theorem omegaOp_layer_linear_growth (p d : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    {T : Module.End ℤ_[p] (Fin d → ℤ_[p])} (ht : IsTopologicallyNilpotent p d T) {n₀ : ℕ}
    (hd : d ≤ p ^ n₀) [Finite ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n₀ T))] :
    (∀ n : ℕ, (hn : n₀ ≤ n) →
      padicValNat p (Nat.card ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n T))) =
        padicValNat p (Nat.card ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n₀ T))) +
          d * (n - n₀)) ∧
    HasLinearGrowth d n₀
      ((padicValNat p (Nat.card ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n₀ T))) : ℤ) -
        (d : ℤ) * (n₀ : ℤ))
      (fun n ↦ padicValNat p (Nat.card ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n T)))) := by
  have hfin : ∀ n, Finite ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n T)) :=
    finite_quotient_omegaOp_all_layers p d hp3 ht hd
  refine stabilized_tower_linear_growth p d n₀
    (fun n ↦ (Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n T)) fun n hn ↦ ?_
  have hd_n : d ≤ p ^ n := le_trans hd (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn)
  rw [range_omegaOp_succ_eq_p_smul p d n hp3 ht hd_n]
  exact natCard_quotient_p_smul p d (LinearMap.range (omegaOp p n T))

/-- Explicit non-asymptotic uniform linear upper bound across ALL layers `n : ℕ` (`n ≥ 0`) for
`(Fin d → ℤ_[p]) ⧸ range(ω_n(T))`. -/
theorem omegaOp_layer_uniform_bound (p d : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    {T : Module.End ℤ_[p] (Fin d → ℤ_[p])} (ht : IsTopologicallyNilpotent p d T) {n₀ : ℕ}
    (hd : d ≤ p ^ n₀) [Finite ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n₀ T))] :
    HasUniformBound d
      (padicValNat p (Nat.card ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n₀ T))))
      (fun n ↦ padicValNat p (Nat.card ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n T)))) ∧
    ∀ n : ℕ, Nat.card ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n T)) ≤ p ^ (d * n +
      padicValNat p (Nat.card ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n₀ T)))) := by
  let Q n := (Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n T)
  have hub : HasUniformBound d (padicValNat p (Nat.card (Q n₀)))
      (fun n ↦ padicValNat p (Nat.card (Q n))) := fun n ↦ by
    dsimp only [Q]
    by_cases h : n ≤ n₀
    · have hle := (quotient_card_dvd_and_padicValNat_le p (range_omegaOp_le_of_le p T h)).2.2
      omega
    · have hshift := (omegaOp_layer_linear_growth p d hp3 ht hd).1 n (by omega)
      have hsub : d * (n - n₀) ≤ d * n := Nat.mul_le_mul_left d (Nat.sub_le n n₀)
      omega
  refine ⟨hub, fun n ↦ ?_⟩
  have hfin : Finite (Q n) := finite_quotient_omegaOp_all_layers p d hp3 ht hd n
  rw [natCard_eq_pow_padicValNat_of_module p (Q n)]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hub n)

/-- Tower-uniform pseudo-isomorphism bridge: bounded kernel exponent `≤ c_1` across
`f_n : A_n →ₗ[ℤ_[p]] (Fin d → ℤ_[p]) ⧸ range(ω_n(T))` yields an all-layer linear bound
`e_n ≤ d n + (C_0 + c_1)` for EVERY `n : ℕ`. -/
theorem pseudoIso_layer_uniform_bound (p d c₁ : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    {T : Module.End ℤ_[p] (Fin d → ℤ_[p])} (ht : IsTopologicallyNilpotent p d T) {n₀ : ℕ}
    (hd : d ≤ p ^ n₀) [Finite ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n₀ T))]
    (A : ℕ → Type*) [∀ n, AddCommGroup (A n)] [∀ n, Module ℤ_[p] (A n)] [∀ n, Finite (A n)]
    (f : ∀ n : ℕ, A n →ₗ[ℤ_[p]] ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n T)))
    (hker : ∀ n : ℕ, padicValNat p (Nat.card ↥(LinearMap.ker (f n))) ≤ c₁) :
    HasUniformBound d
      (padicValNat p (Nat.card ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n₀ T))) + c₁)
      (fun n ↦ padicValNat p (Nat.card (A n))) ∧
    ∀ n : ℕ, Nat.card (A n) ≤ p ^ (d * n +
      (padicValNat p (Nat.card ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n₀ T))) + c₁)) := by
  let C₀ := padicValNat p (Nat.card ((Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n₀ T)))
  have hubQ := (omegaOp_layer_uniform_bound p d hp3 ht hd).1
  have hub : HasUniformBound d (C₀ + c₁) (fun n ↦ padicValNat p (Nat.card (A n))) := fun n ↦ by
    dsimp only
    let Qn := (Fin d → ℤ_[p]) ⧸ LinearMap.range (omegaOp p n T)
    have hfinQn : Finite Qn := finite_quotient_omegaOp_all_layers p d hp3 ht hd n
    have hfinCoker : Finite (Qn ⧸ LinearMap.range (f n)) :=
      Finite.of_surjective _ (Submodule.mkQ_surjective _)
    have hcardA : Nat.card (A n) =
        Nat.card ↥(LinearMap.range (f n)) * Nat.card ↥(LinearMap.ker (f n)) := by
      rw [natCard_eq_quotient_mul (LinearMap.ker (f n)),
        Nat.card_congr (LinearMap.quotKerEquivRange (f n)).toEquiv]
    have hcardQ : Nat.card Qn =
        Nat.card (Qn ⧸ LinearMap.range (f n)) * Nat.card ↥(LinearMap.range (f n)) :=
      natCard_eq_quotient_mul (LinearMap.range (f n))
    have hrng_le :
        padicValNat p (Nat.card ↥(LinearMap.range (f n))) ≤ padicValNat p (Nat.card Qn) := by
      rw [natCard_eq_pow_padicValNat_of_module p ↥(LinearMap.range (f n)),
        natCard_eq_pow_padicValNat_of_module p Qn] at hcardQ
      exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp
        (hcardQ ▸ Nat.le_mul_of_pos_left _ Nat.card_pos)
    have hvalA : padicValNat p (Nat.card (A n)) =
        padicValNat p (Nat.card ↥(LinearMap.range (f n))) +
          padicValNat p (Nat.card ↥(LinearMap.ker (f n))) := by
      rw [natCard_eq_pow_padicValNat_of_module p ↥(LinearMap.range (f n)),
        natCard_eq_pow_padicValNat_of_module p ↥(LinearMap.ker (f n)), ← pow_add] at hcardA
      rw [hcardA, Nat.padicValNat_def, multiplicity_base_pow (Fact.out : p.Prime).one_lt]
    have hQn_le : padicValNat p (Nat.card Qn) ≤ d * n + C₀ := hubQ n
    have hk_le : padicValNat p (Nat.card ↥(LinearMap.ker (f n))) ≤ c₁ := hker n
    omega
  refine ⟨hub, fun n ↦ ?_⟩
  rw [natCard_eq_pow_padicValNat_of_module p (A n)]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hub n)

/-! ### Section 4: Concrete Elementary Towers, Ground Realizations, and Sharpness -/

/-- Scoped primality witness for `p = 2`. -/
scoped instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Scoped primality witness for `p = 3`. -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Scoped primality witness for `p = 5`. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩

private theorem mat2_eq_of_entries {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

/-- Concrete matrix data specifying a Washington ramified elementary `ℤ_[p]`-tower of rank `d`. -/
structure ElementaryTower (p d : ℕ) [Fact p.Prime] where
  /-- Matrix of the Iwasawa operator `T = γ - 1` on `Fin d → ℤ_[p]`. -/
  opMat : Matrix (Fin d) (Fin d) ℤ_[p]
  /-- Explicit quotient matrix witnessing `opMat^d = p • nilpotentQuot`. -/
  nilpotentQuot : Matrix (Fin d) (Fin d) ℤ_[p]
  /-- Nonsingular matrix cutting out the ramified base sublattice `Y ≤ (Fin d → ℤ_[p])`. -/
  baseLatMat : Matrix (Fin d) (Fin d) ℤ_[p]
  /-- Stabilization layer index `n_0`. -/
  threshold : ℕ

/-- Admissibility predicate for a distinguished `μ = 0` odd-prime `ElementaryTower`. -/
def IsDistinguishedTower {p d : ℕ} [Fact p.Prime] (E : ElementaryTower p d) : Prop :=
  3 ≤ p ∧ d ≤ p ^ E.threshold ∧ E.opMat ^ d = (p : ℤ_[p]) • E.nilpotentQuot ∧
    Matrix.det E.baseLatMat ≠ 0

/-- The `n`-th Washington ramified sublattice `ν_{n_0, n}(T)(Y) ≤ (Fin d → ℤ_[p])`. -/
noncomputable def towerSubmodule {p d : ℕ} [Fact p.Prime] (E : ElementaryTower p d) (n : ℕ) :
    Submodule ℤ_[p] (Fin d → ℤ_[p]) :=
  LinearMap.range
    ((Matrix.toLin' E.baseLatMat).comp (nuTowerOp p E.threshold n (Matrix.toLin' E.opMat)))

/-- Below or at `E.threshold`, `towerSubmodule E n` coincides with the base sublattice `Y`. -/
theorem towerSubmodule_of_le {p d : ℕ} [Fact p.Prime] (E : ElementaryTower p d) {n : ℕ}
    (h : n ≤ E.threshold) :
    towerSubmodule E n = LinearMap.range (Matrix.toLin' E.baseLatMat) := by
  unfold towerSubmodule
  rw [nuTowerOp_of_le p (Matrix.toLin' E.opMat) h, Module.End.one_eq_id, LinearMap.comp_id]

/-- Above `E.threshold`, each step scales `towerSubmodule E m` by `p`. -/
theorem towerSubmodule_succ_eq_p_smul {p d : ℕ} [Fact p.Prime] {E : ElementaryTower p d}
    (hE : IsDistinguishedTower E) {m : ℕ} (hm : E.threshold ≤ m) :
    towerSubmodule E (m + 1) = (p : ℤ_[p]) • towerSubmodule E m := by
  rcases hE with ⟨hp3, hd_pow, hop_pow, _⟩
  have ht : IsTopologicallyNilpotent p d (Matrix.toLin' E.opMat) := by
    refine ⟨Matrix.toLin' E.nilpotentQuot, ?_⟩
    change (Matrix.toLinAlgEquiv' E.opMat) ^ d =
      (p : ℤ_[p]) • Matrix.toLinAlgEquiv' E.nilpotentQuot
    rw [← map_pow, hop_pow, map_smul]
  unfold towerSubmodule
  rw [nuTowerOp_succ p (Matrix.toLin' E.opMat) hm]
  have hd_m : d ≤ p ^ m := le_trans hd_pow (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hm)
  change LinearMap.range (((Matrix.toLin' E.baseLatMat).comp
      (nuTowerOp p E.threshold m (Matrix.toLin' E.opMat))) *
    nuStepOp p m (Matrix.toLin' E.opMat)) = _
  exact range_mul_of_isUnitMultiple p _ (isUnitMultiple_nuStepOp_of_le p d m hp3 ht hd_m)

/-- Finiteness of `(Fin d → ℤ_[p]) ⧸ towerSubmodule E n` across all layers `n : ℕ`. -/
theorem finite_quotient_towerSubmodule {p d : ℕ} [Fact p.Prime] {E : ElementaryTower p d}
    (hE : IsDistinguishedTower E) (n : ℕ) :
    Finite ((Fin d → ℤ_[p]) ⧸ towerSubmodule E n) := by
  have hfin_base : Finite ((Fin d → ℤ_[p]) ⧸ LinearMap.range (Matrix.toLin' E.baseLatMat)) :=
    finite_quotient_range_of_det_ne_zero p d hE.2.2.2
  rcases le_or_gt n E.threshold with h | h
  · exact towerSubmodule_of_le E h ▸ hfin_base
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
    clear h
    induction k with
    | zero =>
      rw [Nat.add_zero, towerSubmodule_of_le E le_rfl]
      exact hfin_base
    | succ k ih =>
      have hfin_k : Finite ((Fin d → ℤ_[p]) ⧸ towerSubmodule E (E.threshold + k)) := ih
      rw [← Nat.add_assoc, towerSubmodule_succ_eq_p_smul hE (Nat.le_add_right _ _)]
      exact finite_quotient_p_smul p d (towerSubmodule E (E.threshold + k))

/-- Every distinguished `ElementaryTower` satisfies both `HasLinearGrowth` and `HasUniformBound`. -/
theorem distinguished_tower_growth {p d : ℕ} [Fact p.Prime] {E : ElementaryTower p d}
    (hE : IsDistinguishedTower E) [∀ n, Finite ((Fin d → ℤ_[p]) ⧸ towerSubmodule E n)] :
    HasLinearGrowth d E.threshold
      ((padicValNat p
          (Nat.card ((Fin d → ℤ_[p]) ⧸ LinearMap.range (Matrix.toLin' E.baseLatMat))) : ℤ) -
        (d : ℤ) * (E.threshold : ℤ))
      (fun n ↦ padicValNat p (Nat.card ((Fin d → ℤ_[p]) ⧸ towerSubmodule E n))) ∧
    HasUniformBound d
      (padicValNat p (Nat.card ((Fin d → ℤ_[p]) ⧸ LinearMap.range (Matrix.toLin' E.baseLatMat))))
      (fun n ↦ padicValNat p (Nat.card ((Fin d → ℤ_[p]) ⧸ towerSubmodule E n))) := by
  have hcard_step : ∀ n : ℕ, E.threshold ≤ n →
      Nat.card ((Fin d → ℤ_[p]) ⧸ towerSubmodule E (n + 1)) =
        p ^ d * Nat.card ((Fin d → ℤ_[p]) ⧸ towerSubmodule E n) := fun n hn ↦ by
    rw [towerSubmodule_succ_eq_p_smul hE hn]
    exact natCard_quotient_p_smul p d (towerSubmodule E n)
  have hst := stabilized_tower_linear_growth p d E.threshold
    (fun n ↦ (Fin d → ℤ_[p]) ⧸ towerSubmodule E n) hcard_step
  have hlin := hst.2
  rw [towerSubmodule_of_le E le_rfl] at hlin
  refine ⟨hlin, fun n ↦ ?_⟩
  dsimp only
  by_cases h : n ≤ E.threshold
  · rw [towerSubmodule_of_le E h]
    omega
  · have hsh := hst.1 n (by omega)
    rw [towerSubmodule_of_le E le_rfl] at hsh
    have hsub : d * (n - E.threshold) ≤ d * n := Nat.mul_le_mul_left d (Nat.sub_le n E.threshold)
    omega

/-- Rank-`2` companion matrix over `ℤ_[3]` of the Eisenstein polynomial `X^2 + 3`. -/
noncomputable def eisensteinThreeMat : Matrix (Fin 2) (Fin 2) ℤ_[3] :=
  Matrix.of ![![0, (-3 : ℤ_[3])], ![1, 0]]

/-- Concrete rank-`2` `ElementaryTower` over `ℤ_[3]` with positive `ν`-invariant (`ν = 1`). -/
noncomputable def eisensteinThreeTower : ElementaryTower 3 2 where
  opMat := eisensteinThreeMat
  nilpotentQuot := -1
  baseLatMat := ((3 : ℕ) : ℤ_[3]) • eisensteinThreeMat
  threshold := 1

/-- Rank-`3` companion matrix over `ℤ_[5]` of the Eisenstein polynomial `X^3 + 5`. -/
noncomputable def ramifiedFiveMat : Matrix (Fin 3) (Fin 3) ℤ_[5] :=
  Matrix.of ![![0, 0, (-5 : ℤ_[5])], ![1, 0, 0], ![0, 1, 0]]

/-- Concrete rank-`3` `ElementaryTower` over `ℤ_[5]` with negative `ν`-invariant (`ν = -2`). -/
noncomputable def ramifiedFiveTower : ElementaryTower 5 3 where
  opMat := ramifiedFiveMat
  nilpotentQuot := -1
  baseLatMat := ramifiedFiveMat
  threshold := 1

/-- Non-scalar symmetric `2 × 2` operator matrix over `ℤ_[2]` exhibiting the even-prime `m = 0`
stabilization obstruction. -/
noncomputable def evenObstructionMat : Matrix (Fin 2) (Fin 2) ℤ_[2] :=
  Matrix.of ![![(2 : ℤ_[2]), (4 : ℤ_[2])], ![(4 : ℤ_[2]), (6 : ℤ_[2])]]

/-- Ground polynomial evaluation producer on `omegaPoly`, `nuStepPoly`, and `nuTowerPoly`. -/
theorem ground_cyclotomic_poly_values :
    omegaPoly 3 0 = X ∧ (nuStepPoly 3 0).eval 0 = (3 : ℤ_[3]) ∧ nuTowerPoly 5 1 1 = 1 :=
  ⟨omegaPoly_zero 3, eval_zero_nuStepPoly 3 0, nuTowerPoly_of_le 5 le_rfl⟩

private theorem sq_eisensteinThreeMat :
    eisensteinThreeMat ^ 2 = ((3 : ℕ) : ℤ_[3]) • (-1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) :=
  mat2_eq_of_entries (by simp [eisensteinThreeMat, sq, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [eisensteinThreeMat, sq, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [eisensteinThreeMat, sq, Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [eisensteinThreeMat, sq, Matrix.mul_apply, Fin.sum_univ_two])

private theorem sq_toLin_eisensteinThree :
    (Matrix.toLin' eisensteinThreeMat) ^ 2 = ((3 : ℕ) : ℤ_[3]) • (-1) := by
  have h : (Matrix.toLinAlgEquiv' eisensteinThreeMat) ^ 2 =
      ((3 : ℕ) : ℤ_[3]) • Matrix.toLinAlgEquiv' (-1 : Matrix (Fin 2) (Fin 2) ℤ_[3]) := by
    rw [← map_pow, sq_eisensteinThreeMat, map_smul]
  rwa [map_neg, map_one] at h

/-- Pure `: Prop` ground producer: `eisensteinThreeMat` is topologically nilpotent modulo `3`. -/
theorem isTopologicallyNilpotent_eisensteinThree :
    IsTopologicallyNilpotent 3 2 (Matrix.toLin' eisensteinThreeMat) :=
  ⟨-1, sq_toLin_eisensteinThree⟩

/-- Pure `: Prop` ground producer: `nuStepOp 3 1` on `eisensteinThreeMat` satisfies
`IsUnitMultiple 3`. -/
theorem isUnitMultiple_eisensteinThree_stepOne :
    IsUnitMultiple 3 (nuStepOp 3 1 (Matrix.toLin' eisensteinThreeMat)) :=
  isUnitMultiple_nuStepOp_of_le 3 2 1 (by omega) isTopologicallyNilpotent_eisensteinThree (by omega)

/-- Pure `: Prop` ground producer: `eisensteinThreeTower` is a distinguished rank-`2` tower. -/
theorem isDistinguishedTower_eisensteinThree : IsDistinguishedTower eisensteinThreeTower := by
  refine ⟨by omega, by norm_num [eisensteinThreeTower], sq_eisensteinThreeMat, ?_⟩
  rw [show eisensteinThreeTower.baseLatMat = ((3 : ℕ) : ℤ_[3]) • eisensteinThreeMat from rfl,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  norm_num [eisensteinThreeMat]

/-- Pure `: Prop` ground producer: `ramifiedFiveTower` is a distinguished rank-`3` tower. -/
theorem isDistinguishedTower_ramifiedFive : IsDistinguishedTower ramifiedFiveTower := by
  refine ⟨by omega, by norm_num [ramifiedFiveTower], ?_, ?_⟩
  · ext i j
    fin_cases i
    · fin_cases j
      · simp [ramifiedFiveTower, ramifiedFiveMat, pow_three, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [ramifiedFiveTower, ramifiedFiveMat, pow_three, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [ramifiedFiveTower, ramifiedFiveMat, pow_three, Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · simp [ramifiedFiveTower, ramifiedFiveMat, pow_three, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [ramifiedFiveTower, ramifiedFiveMat, pow_three, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [ramifiedFiveTower, ramifiedFiveMat, pow_three, Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases j
      · simp [ramifiedFiveTower, ramifiedFiveMat, pow_three, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [ramifiedFiveTower, ramifiedFiveMat, pow_three, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [ramifiedFiveTower, ramifiedFiveMat, pow_three, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.det_fin_three]
    norm_num [ramifiedFiveTower, ramifiedFiveMat]

private theorem natCard_quotient_first_coord_dvd (p d : ℕ) [Fact p.Prime] [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℤ_[p]}
    (hmem_iff : ∀ v : Fin d → ℤ_[p], v ∈ LinearMap.range (Matrix.toLin' M) ↔ (p : ℤ_[p]) ∣ v 0) :
    Nat.card ((Fin d → ℤ_[p]) ⧸ LinearMap.range (Matrix.toLin' M)) = p := by
  let K := LinearMap.range (Matrix.toLin' M)
  let π : (Fin d → ℤ_[p]) →+ ZMod p :=
    { toFun := fun v ↦ PadicInt.toZMod (p := p) (v 0)
      map_zero' := map_zero _
      map_add' := fun u v ↦ map_add _ (u 0) (v 0) }
  have hsurj : Function.Surjective π := fun z ↦ by
    rcases ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) z with ⟨a, ha⟩
    refine ⟨fun i ↦ if i = 0 then a else 0, ?_⟩
    change PadicInt.toZMod (p := p) (if (0 : Fin d) = 0 then a else 0) = z
    simpa using ha
  have hker : π.ker = K.toAddSubgroup := by
    ext v
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, hmem_iff]
    change v 0 ∈ RingHom.ker (PadicInt.toZMod (p := p)) ↔ (p : ℤ_[p]) ∣ v 0
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have heq : ((Fin d → ℤ_[p]) ⧸ K) ≃+ ZMod p :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj)
  rw [Nat.card_congr heq.toEquiv, Nat.card_zmod]

private theorem natCard_quotient_eisensteinThreeMat :
    Nat.card ((Fin 2 → ℤ_[3]) ⧸ LinearMap.range (Matrix.toLin' eisensteinThreeMat)) = 3 := by
  refine natCard_quotient_first_coord_dvd 3 2 fun v ↦ ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨-x 1, by
      simp [eisensteinThreeMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  · rintro ⟨c, hc⟩
    refine ⟨![v 1, -c], funext fun i ↦ ?_⟩
    fin_cases i
    · simp [eisensteinThreeMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, hc]
    · simp [eisensteinThreeMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem natCard_quotient_ramifiedFiveMat :
    Nat.card ((Fin 3 → ℤ_[5]) ⧸ LinearMap.range (Matrix.toLin' ramifiedFiveMat)) = 5 := by
  refine natCard_quotient_first_coord_dvd 5 3 fun v ↦ ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨-x 2, by
      simp [ramifiedFiveMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
  · rintro ⟨c, hc⟩
    refine ⟨![v 1, v 2, -c], funext fun i ↦ ?_⟩
    fin_cases i
    · simp [ramifiedFiveMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc]
    · simp [ramifiedFiveMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [ramifiedFiveMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem padicValNat_eisensteinThreeTower_base :
    padicValNat 3 (Nat.card
      ((Fin 2 → ℤ_[3]) ⧸ LinearMap.range (Matrix.toLin' eisensteinThreeTower.baseLatMat))) = 3 := by
  have hrng : LinearMap.range (Matrix.toLin' eisensteinThreeTower.baseLatMat) =
      ((3 : ℕ) : ℤ_[3]) • LinearMap.range (Matrix.toLin' eisensteinThreeMat) := by
    change LinearMap.range (Matrix.toLin' (((3 : ℕ) : ℤ_[3]) • eisensteinThreeMat)) = _
    rw [map_smul]
    ext y
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨Matrix.toLin' eisensteinThreeMat x, ⟨x, rfl⟩, hx⟩,
      fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩
  have hdet : Matrix.det eisensteinThreeMat ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [eisensteinThreeMat]
  have hfin : Finite ((Fin 2 → ℤ_[3]) ⧸ LinearMap.range (Matrix.toLin' eisensteinThreeMat)) :=
    finite_quotient_range_of_det_ne_zero 3 2 hdet
  rw [hrng, natCard_quotient_p_smul 3 2 (LinearMap.range (Matrix.toLin' eisensteinThreeMat)),
    natCard_quotient_eisensteinThreeMat, show (3 ^ 2 * 3 : ℕ) = 3 ^ 3 by norm_num,
    Nat.padicValNat_def, multiplicity_base_pow (by omega) 3]

/-- Scoped finiteness instance for `eisensteinThreeTower` layer quotients. -/
scoped instance instFiniteEisensteinThreeTower (n : ℕ) :
    Finite ((Fin 2 → ℤ_[3]) ⧸ towerSubmodule eisensteinThreeTower n) :=
  finite_quotient_towerSubmodule isDistinguishedTower_eisensteinThree n

/-- Scoped finiteness instance for `ramifiedFiveTower` layer quotients. -/
scoped instance instFiniteRamifiedFiveTower (n : ℕ) :
    Finite ((Fin 3 → ℤ_[5]) ⧸ towerSubmodule ramifiedFiveTower n) :=
  finite_quotient_towerSubmodule isDistinguishedTower_ramifiedFive n

/-- Pure `: Prop` ground producer: `eisensteinThreeTower` satisfies `HasLinearGrowth 2 1 1`
(positive `ν = 1`). -/
theorem hasLinearGrowth_eisensteinThreeTower :
    HasLinearGrowth 2 1 1 fun n ↦
      padicValNat 3 (Nat.card ((Fin 2 → ℤ_[3]) ⧸ towerSubmodule eisensteinThreeTower n)) := by
  have hlin := (distinguished_tower_growth isDistinguishedTower_eisensteinThree).1
  rw [show eisensteinThreeTower.threshold = 1 from rfl, padicValNat_eisensteinThreeTower_base]
    at hlin
  norm_num at hlin
  exact hlin

/-- Pure `: Prop` ground producer: `eisensteinThreeTower` obeys `HasUniformBound 2 3`. -/
theorem hasUniformBound_eisensteinThreeTower :
    HasUniformBound 2 3 fun n ↦
      padicValNat 3 (Nat.card ((Fin 2 → ℤ_[3]) ⧸ towerSubmodule eisensteinThreeTower n)) := by
  have hub := (distinguished_tower_growth isDistinguishedTower_eisensteinThree).2
  rwa [padicValNat_eisensteinThreeTower_base] at hub

/-- Exact ground layer valuations `e_0 = 1, e_1 = 4, e_2 = 6` (`ν = 2 > 0` with pre-stabilization
jump `e_1 - e_0 = 3 ≠ 2`) for `(Fin 2 → ℤ_[3]) ⧸ range(ω_n(eisensteinThreeMat))`. -/
theorem eisensteinThree_omegaOp_exponents :
    padicValNat 3 (Nat.card
      ((Fin 2 → ℤ_[3]) ⧸ LinearMap.range (omegaOp 3 0 (Matrix.toLin' eisensteinThreeMat)))) = 1 ∧
    padicValNat 3 (Nat.card
      ((Fin 2 → ℤ_[3]) ⧸ LinearMap.range (omegaOp 3 1 (Matrix.toLin' eisensteinThreeMat)))) = 4 ∧
    padicValNat 3 (Nat.card ((Fin 2 → ℤ_[3]) ⧸
      LinearMap.range (omegaOp 3 2 (Matrix.toLin' eisensteinThreeMat)))) = 6 := by
  let T := Matrix.toLin' eisensteinThreeMat
  let Q n := (Fin 2 → ℤ_[3]) ⧸ LinearMap.range (omegaOp 3 n T)
  have he0 : padicValNat 3 (Nat.card (Q 0)) = 1 := by
    dsimp only [Q]
    rw [omegaOp_zero, natCard_quotient_eisensteinThreeMat, Nat.padicValNat_def,
      Nat.multiplicity_self (by omega)]
  have hop1 :
      omegaOp 3 1 T = -((((3 : ℕ) : ℤ_[3]) ^ 2) • (1 : Module.End ℤ_[3] (Fin 2 → ℤ_[3]))) := by
    rw [omegaOp_eq_pow_sub_one, pow_one]
    have hexp3 : (1 + T) ^ 3 - 1 = 3 • T + 3 • (T ^ 2) + (T ^ 2) * T := by
      rw [pow_three, sq]
      noncomm_ring
    rw [hexp3, sq_toLin_eisensteinThree]
    have hmulT : (((3 : ℕ) : ℤ_[3]) • (-1 : Module.End ℤ_[3] (Fin 2 → ℤ_[3]))) * T = -(3 • T) :=
      LinearMap.ext fun x ↦ by simp [Nat.cast_ofNat, ofNat_smul_eq_nsmul]
    have hsmul1 : 3 • (((3 : ℕ) : ℤ_[3]) • (-1 : Module.End ℤ_[3] (Fin 2 → ℤ_[3]))) =
        -((((3 : ℕ) : ℤ_[3]) ^ 2) • 1) := by
      rw [← ofNat_smul_eq_nsmul ℤ_[3] 3, smul_smul, smul_neg]
      congr 2
      norm_num
    rw [hmulT, hsmul1]
    abel
  have hrng1 : LinearMap.range (omegaOp 3 1 T) =
      (((3 : ℕ) : ℤ_[3]) ^ 2) • (⊤ : Submodule ℤ_[3] (Fin 2 → ℤ_[3])) := by
    rw [hop1]
    ext y
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨-x, Submodule.mem_top, ?_⟩, fun ⟨z, _, hz⟩ ↦ ⟨-z, ?_⟩⟩
    · simp [← hx]
    · simpa using hz
  have hfin1 : Finite (Q 1) := by
    change Finite ((Fin 2 → ℤ_[3]) ⧸ LinearMap.range (omegaOp 3 1 T))
    rw [hrng1]
    exact (natCard_quotient_p_pow_smul 3 2 2 ⊤).1
  have he1 : padicValNat 3 (Nat.card (Q 1)) = 4 := by
    change padicValNat 3 (Nat.card ((Fin 2 → ℤ_[3]) ⧸ LinearMap.range (omegaOp 3 1 T))) = 4
    rw [hrng1, (natCard_quotient_p_pow_smul 3 2 2 ⊤).2,
      show Nat.card ((Fin 2 → ℤ_[3]) ⧸ (⊤ : Submodule ℤ_[3] (Fin 2 → ℤ_[3]))) = 1 from
        Nat.card_unique,
      mul_one, Nat.padicValNat_def, multiplicity_base_pow (by omega)]
  have he2 : padicValNat 3 (Nat.card (Q 2)) = 6 := by
    rw [(omegaOp_layer_linear_growth 3 2 (by omega) isTopologicallyNilpotent_eisensteinThree
      (n₀ := 1) (by omega)).1 2 (by omega), he1]
  exact ⟨he0, he1, he2⟩

/-- Pure `: Prop` ground producer: `ramifiedFiveTower` (`d = 3, p = 5`) satisfies
`HasLinearGrowth 3 1 (-2)` with strictly NEGATIVE `ν = -2 : ℤ`. -/
theorem hasLinearGrowth_ramifiedFiveTower :
    HasLinearGrowth 3 1 (-2) fun n ↦
      padicValNat 5 (Nat.card ((Fin 3 → ℤ_[5]) ⧸ towerSubmodule ramifiedFiveTower n)) := by
  have hlin := (distinguished_tower_growth isDistinguishedTower_ramifiedFive).1
  have hval : padicValNat 5 (Nat.card
      ((Fin 3 → ℤ_[5]) ⧸ LinearMap.range (Matrix.toLin' ramifiedFiveTower.baseLatMat))) = 1 := by
    change padicValNat 5
      (Nat.card ((Fin 3 → ℤ_[5]) ⧸ LinearMap.range (Matrix.toLin' ramifiedFiveMat))) = 1
    rw [natCard_quotient_ramifiedFiveMat, Nat.padicValNat_def, Nat.multiplicity_self (by omega)]
  rw [show ramifiedFiveTower.threshold = 1 from rfl, hval] at hlin
  norm_num at hlin
  exact hlin

/-- Exact ground layer valuations `e_0 = 1, e_1 = 1, e_2 = 4` (`ν = -2 < 0`) and trivial step
producer `nuTowerOp 5 1 1` on `ramifiedFiveTower`. -/
theorem ramifiedFiveTower_exponents :
    nuTowerOp 5 1 1 (Matrix.toLin' ramifiedFiveMat) = 1 ∧
    padicValNat 5 (Nat.card ((Fin 3 → ℤ_[5]) ⧸ towerSubmodule ramifiedFiveTower 0)) = 1 ∧
    padicValNat 5 (Nat.card ((Fin 3 → ℤ_[5]) ⧸ towerSubmodule ramifiedFiveTower 1)) = 1 ∧
    padicValNat 5 (Nat.card ((Fin 3 → ℤ_[5]) ⧸ towerSubmodule ramifiedFiveTower 2)) = 4 := by
  have hval1 : padicValNat 5
      (Nat.card ((Fin 3 → ℤ_[5]) ⧸ LinearMap.range (Matrix.toLin' ramifiedFiveMat))) = 1 := by
    rw [natCard_quotient_ramifiedFiveMat, Nat.padicValNat_def, Nat.multiplicity_self (by omega)]
  refine ⟨nuTowerOp_of_le 5 _ le_rfl, ?_, ?_, ?_⟩
  · rw [towerSubmodule_of_le ramifiedFiveTower (by simp [ramifiedFiveTower])]
    exact hval1
  · rw [towerSubmodule_of_le ramifiedFiveTower (by simp [ramifiedFiveTower])]
    exact hval1
  · have hZ := hasLinearGrowth_ramifiedFiveTower 2 (by omega)
    dsimp only at hZ
    omega

private theorem sq_lt_three_pow (n : ℕ) : n ^ 2 < 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rcases m with _ | _ | k
    · norm_num
    · norm_num
    · zify at ih ⊢
      have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
      rw [show (3 : ℤ) ^ ((k : ℕ) + 1 + 1 + 1) = 3 * (3 : ℤ) ^ ((k : ℕ) + 1 + 1) by ring]
      nlinarith

/-- Sharpness of `μ = 0`: on the `μ > 0` elementary torsion layer `Fin (p^n) → ZMod (p^μ)` (`3 ≤ p`,
`1 ≤ μ`), the `p`-adic exponent equals `μ * p^n` and violates EVERY linear bound `lam * n + c_0`. -/
theorem mu_pos_exponential_growth_obstruction (p mu : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (hmu : 1 ≤ mu) :
    (∀ n : ℕ, padicValNat p (Nat.card (Fin (p ^ n) → ZMod (p ^ mu))) = mu * p ^ n) ∧
    ∀ lam c₀ : ℕ, ¬ HasUniformBound lam c₀ fun n ↦
      padicValNat p (Nat.card (Fin (p ^ n) → ZMod (p ^ mu))) := by
  have hexp : ∀ n : ℕ, padicValNat p (Nat.card (Fin (p ^ n) → ZMod (p ^ mu))) = mu * p ^ n := by
    intro n
    rw [Nat.card_pi]
    simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    rw [Nat.padicValNat_def, multiplicity_base_pow (Fact.out : p.Prime).one_lt]
  refine ⟨hexp, fun lam c₀ hub ↦ ?_⟩
  let N := lam + c₀ + 1
  have hbound : mu * p ^ N ≤ lam * N + c₀ := hexp N ▸ hub N
  have h1 : lam * N + c₀ < N ^ 2 := by
    dsimp only [N]
    nlinarith
  have h2 : N ^ 2 < mu * p ^ N := lt_of_lt_of_le (sq_lt_three_pow N)
    (le_trans (Nat.pow_le_pow_left hp3 N) (Nat.le_mul_of_pos_left (p ^ N) hmu))
  omega

/-- Pure `: Prop` ground producer refuting linear boundedness on `Fin (3^n) → ZMod 3`. -/
theorem not_hasUniformBound_muPosThree :
    ¬ HasUniformBound 2 5 (fun n ↦ padicValNat 3 (Nat.card (Fin (3 ^ n) → ZMod 3))) :=
  (mu_pos_exponential_growth_obstruction 3 1 (by omega) le_rfl).2 2 5

/-- Ground determinant evaluation `det(evenObstructionMat) = -4` over `ℤ_[2]`. -/
theorem det_evenObstructionMat : Matrix.det evenObstructionMat = (-4 : ℤ_[2]) := by
  rw [Matrix.det_fin_two]
  norm_num [evenObstructionMat]

/-- Pure `: Prop` ground producer: `evenObstructionMat` is topologically nilpotent modulo `2`. -/
theorem isTopologicallyNilpotent_evenObstruction :
    IsTopologicallyNilpotent 2 2 (Matrix.toLin' evenObstructionMat) := by
  let Q : Matrix (Fin 2) (Fin 2) ℤ_[2] :=
    Matrix.of ![![(10 : ℤ_[2]), (16 : ℤ_[2])], ![(16 : ℤ_[2]), (26 : ℤ_[2])]]
  refine ⟨Matrix.toLin' Q, ?_⟩
  have hsq : evenObstructionMat ^ 2 = ((2 : ℕ) : ℤ_[2]) • Q :=
    mat2_eq_of_entries (by norm_num [evenObstructionMat, Q, sq, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [evenObstructionMat, Q, sq, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [evenObstructionMat, Q, sq, Matrix.mul_apply, Fin.sum_univ_two])
      (by norm_num [evenObstructionMat, Q, sq, Matrix.mul_apply, Fin.sum_univ_two])
  change (Matrix.toLinAlgEquiv' evenObstructionMat) ^ 2 =
    ((2 : ℕ) : ℤ_[2]) • Matrix.toLinAlgEquiv' Q
  rw [← map_pow, hsq, map_smul]

/-- Even-prime `m = 0` threshold obstruction (`p = 2, d = 2`): `evenObstructionMat` fails
`IsUnitMultiple 2` at `m = 0` (jumping the `2`-adic exponent by `4 = 2 d` instead of `2 = d`). -/
theorem not_isUnitMultiple_evenObstruction_stepZero :
    ¬ IsUnitMultiple 2 (nuStepOp 2 0 (Matrix.toLin' evenObstructionMat)) := by
  rintro ⟨B, hU, hF⟩
  let e := (Matrix.toLinAlgEquiv' (R := ℤ_[2]) (n := Fin 2)).symm
  have hdet_unit : IsUnit (Matrix.det (e (1 + ((2 : ℕ) : ℤ_[2]) • B))) :=
    (Matrix.isUnit_iff_isUnit_det _).mp (e.toRingEquiv.toRingHom.isUnit_map hU)
  have hnu_mat : e (nuStepOp 2 0 (Matrix.toLin' evenObstructionMat)) =
      (2 : Matrix (Fin 2) (Fin 2) ℤ_[2]) + evenObstructionMat := by
    rw [nuStepOp_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.zero_mul, pow_zero, Nat.one_mul, pow_one]
    have hmap1 : e 1 = 1 := map_one e
    have hmapT : e (Matrix.toLin' evenObstructionMat) = evenObstructionMat :=
      AlgEquiv.symm_apply_apply
        (Matrix.toLinAlgEquiv' (R := ℤ_[2]) (n := Fin 2)) evenObstructionMat
    rw [map_add, map_add, hmap1, hmapT, ← add_assoc, one_add_one_eq_two]
  have heq_det : (16 : ℤ_[2]) = (4 : ℤ_[2]) * Matrix.det (e (1 + ((2 : ℕ) : ℤ_[2]) • B)) := by
    have hlhs : Matrix.det ((2 : Matrix (Fin 2) (Fin 2) ℤ_[2]) + evenObstructionMat) = 16 := by
      rw [Matrix.det_fin_two]
      simp [evenObstructionMat, Matrix.ofNat_apply]
      norm_num
    rw [← hlhs, ← hnu_mat, hF, map_smul, Matrix.det_smul, Fintype.card_fin]
    norm_num
  have hdet_eq4 : Matrix.det (e (1 + ((2 : ℕ) : ℤ_[2]) • B)) = (4 : ℤ_[2]) :=
    mul_left_cancel₀ (by norm_num : (4 : ℤ_[2]) ≠ 0) (by linear_combination -heq_det)
  rw [hdet_eq4] at hdet_unit
  have hlt : ‖(4 : ℤ_[2])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr ⟨2, by norm_num⟩
  have hnorm1 : ‖(4 : ℤ_[2])‖ = 1 := PadicInt.isUnit_iff.mp hdet_unit
  linarith

end NumberTheory.IwasawaTheory.IwasawaLinearGrowth
