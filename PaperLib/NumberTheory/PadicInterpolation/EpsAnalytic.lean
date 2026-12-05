/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.MahlerBasis
public import TauCeti.Analysis.Normed.Operator.RingOpNorm.Banach
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.NumberTheory.Padics.Distribution.LocallyAnalytic
import TauCeti.NumberTheory.Padics.Distribution.Amice.Mahler
import TauCeti.NumberTheory.Padics.MahlerBasis.Product
import TauCeti.NumberTheory.Padics.MahlerBasis.Translation

/-!
# `ε`-Analytic Functions on `ℤ_[p]` and Mahler Operator Polynomials

This module develops Mahler operator polynomials `ContinuousLinearMap.mahlerPoly`, the
`ε`-analytic predicate `PadicInt.IsEpsAnalytic`, Amice's equivalence with locally analytic
functions, and the ultrametric Banach `R`-algebra `PadicInt.EpsAnalytic p ε R`.

## Main declarations

* `ContinuousLinearMap.mahlerPoly`: Mahler operator polynomials `f_k(T)`, product identity
  `mahlerPoly_comp_mahlerPoly`, and shift formulas `mahlerPoly_add_algebraMap` and
  `mahlerPoly_sub_intCast`.
* `PadicInt.idContinuousMap`, `PadicInt.IsEpsAnalytic`: canonical inclusion `ℤ_[p] → R` and the
  `ε`-analytic decay predicate on `C(ℤ_[p], E)`.
* `PadicInt.isLocallyAnalytic_iff_exists_isEpsAnalytic`: Amice equivalence with locally analytic
  functions.
* `PadicInt.EpsAnalytic`: ultrametric Banach `R`-algebra of `ε`-analytic functions with Mahler
  basis `mahlerBasis`, coordinate `idFun`, polynomial embedding `ofPolynomial`, restriction `mono`,
  dilation `compMul`, and `ε = 0` identification `ofContinuousMapZero` / `toContinuousMapZero`.
* Nontrivial witnesses on `ℚ_[p]` (`isEpsAnalytic_idContinuousMap_padic`,
  `exists_not_isEpsAnalytic_padic`).

## Source correspondence

* `\label{def:mahler-op-poly}`: `ContinuousLinearMap.mahlerPoly`
* `\label{lem:mahler-poly-shift}`: `ContinuousLinearMap.mahlerPoly_sub_intCast`,
  `ContinuousLinearMap.norm_mahlerPoly_sub_intCast_le`
* `\label{def:eps-analytic}`: `PadicInt.IsEpsAnalytic`, `PadicInt.EpsAnalytic`
* `\label{thm:amice-eps-analytic}`: `PadicInt.isLocallyAnalytic_iff_exists_isEpsAnalytic`
-/

@[expose] public section

open Filter Topology Finset
open scoped ZeroAtInfty

/-! ### Section 1: Mahler operator polynomials -/

section MahlerPolynomials

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
private noncomputable def mahlerPolynomial (k : ℕ) : Polynomial ℚ_[p] :=
  Polynomial.C ((k.factorial : ℚ_[p])⁻¹) * descPochhammer ℚ_[p] k

private lemma eval_mahlerPolynomial_coe (k : ℕ) (x : ℤ_[p]) :
    (mahlerPolynomial p k).eval (x : ℚ_[p]) = (mahler k x : ℚ_[p]) := by
  have hk : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  apply mul_left_cancel₀ hk
  have h1 : (k.factorial : ℤ_[p]) * mahler k x = (descPochhammer ℤ_[p] k).eval x := by
    simpa [nsmul_eq_mul] using DFunLike.congr_fun (TauCeti.factorial_smul_mahler (p := p) k) x
  have h2 : (descPochhammer ℚ_[p] k).eval (x : ℚ_[p]) =
      PadicInt.Coe.ringHom ((descPochhammer ℤ_[p] k).eval x) := by
    rw [← descPochhammer_map (PadicInt.Coe.ringHom (p := p)) k]
    exact Polynomial.eval_map_apply (PadicInt.Coe.ringHom (p := p)) x
  rw [mahlerPolynomial, Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc,
    mul_inv_cancel₀ hk, one_mul, h2, ← h1, map_mul, map_natCast]
  rfl

private lemma mahler_add_eq_sum (k : ℕ) (x z : ℤ_[p]) :
    mahler k (x + z) = ∑ i ∈ Finset.range (k + 1), mahler (k - i) z * mahler i x := by
  have heq : (mahler k).comp ⟨fun y : ℤ_[p] ↦ y + z, continuous_id.add continuous_const⟩ =
      ∑ i ∈ Finset.range (k + 1), PadicInt.mahlerTerm (mahler (k - i) z) i := by
    apply (PadicInt.mahlerEquiv ℤ_[p]).injective
    refine ZeroAtInftyContinuousMap.ext fun n ↦ ?_
    have h1 : (mahler k : C(ℤ_[p], ℤ_[p])) =
        (PadicInt.mahlerEquiv (p := p) ℤ_[p]).symm (ZeroAtInftyContinuousMap.single k 1) := by
      simp
    rw [h1, ← PadicInt.mahlerEquiv_symm_mahlerTranslate (S := ℤ_[p]) z,
      LinearIsometryEquiv.apply_symm_apply, PadicInt.mahlerTranslate_single_apply,
      map_sum, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
    have hcongr : ∀ i ∈ Finset.range (k + 1),
        PadicInt.mahlerEquiv ℤ_[p] (PadicInt.mahlerTerm (p := p) (mahler (k - i) z) i) n =
          if n = i then mahler (k - i) z else 0 := fun i _ ↦ by
      rw [PadicInt.mahlerEquiv_mahlerTerm, ZeroAtInftyContinuousMap.single_apply]
    rw [Finset.sum_congr rfl hcongr,
      Finset.sum_ite_eq (Finset.range (k + 1)) n (fun i ↦ mahler (k - i) z)]
    simp [Finset.mem_range]
  simpa [PadicInt.mahlerTerm_apply, mul_comm] using DFunLike.congr_fun heq x

private lemma mahler_mul_eq_sum (m n : ℕ) (x : ℤ_[p]) :
    mahler m x * mahler n x = ∑ k ∈ Finset.range (m + n + 1),
      ((k.choose m * m.choose (m + n - k) : ℕ) : ℤ_[p]) * mahler k x := by
  have hsingle (a r : ℕ) :
      PadicInt.mahlerEquiv ℤ_[p] (mahler a) r = if r = a then 1 else 0 := by
    rw [← PadicInt.mahlerTerm_one, PadicInt.mahlerEquiv_mahlerTerm,
      ZeroAtInftyContinuousMap.single_apply]
  have heq : (mahler m : C(ℤ_[p], ℤ_[p])) * mahler n = ∑ k ∈ Finset.range (m + n + 1),
      PadicInt.mahlerTerm ((k.choose m * m.choose (m + n - k) : ℕ) : ℤ_[p]) k := by
    apply (PadicInt.mahlerEquiv ℤ_[p]).injective
    refine ZeroAtInftyContinuousMap.ext fun k ↦ ?_
    rw [ContinuousMap.mahlerEquiv_mul_apply, map_sum, ZeroAtInftyContinuousMap.coe_sum,
      Finset.sum_apply]
    have hrhs : ∑ i ∈ Finset.range (m + n + 1), PadicInt.mahlerEquiv ℤ_[p]
        (PadicInt.mahlerTerm (p := p) ((i.choose m * m.choose (m + n - i) : ℕ) : ℤ_[p]) i) k =
          if k ≤ m + n then ((k.choose m * m.choose (m + n - k) : ℕ) : ℤ_[p]) else 0 := by
      have hcongr : ∀ i ∈ Finset.range (m + n + 1), PadicInt.mahlerEquiv ℤ_[p]
          (PadicInt.mahlerTerm (p := p) ((i.choose m * m.choose (m + n - i) : ℕ) : ℤ_[p]) i) k =
            if k = i then ((i.choose m * m.choose (m + n - i) : ℕ) : ℤ_[p]) else 0 := fun i _ ↦ by
        rw [PadicInt.mahlerEquiv_mahlerTerm, ZeroAtInftyContinuousMap.single_apply]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq (Finset.range (m + n + 1)) k
        (fun i ↦ ((i.choose m * m.choose (m + n - i) : ℕ) : ℤ_[p]))]
      simp [Finset.mem_range]
    rw [hrhs]
    simp only [hsingle]
    by_cases hkm : m ≤ k
    · rw [Finset.sum_eq_single m (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
      simp only [↓reduceIte, one_mul]
      by_cases hkmn : k ≤ m + n
      · rw [ite_eq_left hkmn]
        by_cases hkn : n ≤ k
        · rw [Finset.sum_eq_single (m + n - k) (fun j _ hj ↦ ?_)
            (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
          · have h1 : k - m + (m + n - k) = n := by omega
            simp [h1]
          · have h1 : k - m + j ≠ n := by omega
            simp [h1]
        · rw [Nat.choose_eq_zero_of_lt (by omega : m < m + n - k), mul_zero, Nat.cast_zero]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have h1 : k - m + j ≠ n := by omega
          simp [h1]
      · rw [ite_eq_right hkmn]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have h1 : k - m + j ≠ n := by omega
        simp [h1]
    · rw [Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [Finset.mem_range] at hi
        have him : i ≠ m := by omega
        simp [him]]
      by_cases hkmn : k ≤ m + n
      · rw [ite_eq_left hkmn, Nat.choose_eq_zero_of_lt (by omega : k < m), zero_mul, Nat.cast_zero]
      · rw [ite_eq_right hkmn]
  simpa [PadicInt.mahlerTerm_apply, mul_comm] using DFunLike.congr_fun heq x

private lemma polynomial_eq_of_eval_natCast {P Q : Polynomial ℚ_[p]}
    (h : ∀ n : ℕ, P.eval (n : ℚ_[p]) = Q.eval (n : ℚ_[p])) : P = Q := by
  refine Polynomial.eq_of_infinite_eval_eq P Q <|
    (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro _ ⟨n, rfl⟩
  exact h n

private lemma mahlerPolynomial_mul (m n : ℕ) :
    mahlerPolynomial p m * mahlerPolynomial p n = ∑ k ∈ Finset.range (m + n + 1),
      (k.choose m * m.choose (m + n - k)) • mahlerPolynomial p k := by
  refine polynomial_eq_of_eval_natCast fun l ↦ ?_
  change Polynomial.evalRingHom (l : ℚ_[p]) _ = Polynomial.evalRingHom (l : ℚ_[p]) _
  rw [map_mul, map_sum]
  simp only [map_nsmul, Polynomial.coe_evalRingHom, ← PadicInt.coe_natCast,
    eval_mahlerPolynomial_coe]
  simpa [nsmul_eq_mul, map_mul, map_sum, map_natCast] using
    congrArg (PadicInt.Coe.ringHom (p := p)) (mahler_mul_eq_sum (p := p) m n (l : ℤ_[p]))

private lemma mahlerPolynomial_comp_add (k : ℕ) (z : ℤ_[p]) :
    (mahlerPolynomial p k).comp (Polynomial.X + Polynomial.C (z : ℚ_[p])) =
      ∑ i ∈ Finset.range (k + 1),
        Polynomial.C (mahler (k - i) z : ℚ_[p]) * mahlerPolynomial p i := by
  refine polynomial_eq_of_eval_natCast fun l ↦ ?_
  change Polynomial.evalRingHom (l : ℚ_[p]) _ = Polynomial.evalRingHom (l : ℚ_[p]) _
  rw [map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul, ← PadicInt.coe_natCast,
    ← PadicInt.coe_add, eval_mahlerPolynomial_coe]
  simpa [map_sum, map_mul] using
    congrArg (PadicInt.Coe.ringHom (p := p)) (mahler_add_eq_sum (p := p) k (l : ℤ_[p]) z)

namespace ContinuousLinearMap

section Basic

variable {R V : Type*} [CommRing R] [Algebra ℚ_[p] R]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [Module R V] [ContinuousConstSMul R V]

variable (p) in
/-- The `k`-th Mahler operator polynomial `T (T - 1) ⋯ (T - k + 1) / k!`
(`\label{def:mahler-op-poly}`). -/
noncomputable def mahlerPoly (T : V →L[R] V) (k : ℕ) : V →L[R] V :=
  algebraMap ℚ_[p] R ((k.factorial : ℚ_[p])⁻¹) • Polynomial.aeval T (descPochhammer R k)

theorem mahlerPoly_def (T : V →L[R] V) (k : ℕ) :
    mahlerPoly p T k =
      algebraMap ℚ_[p] R ((k.factorial : ℚ_[p])⁻¹) •
        Polynomial.aeval T (descPochhammer R k) := rfl

private lemma mahlerPoly_eq_aeval_map (T : V →L[R] V) (k : ℕ) :
    mahlerPoly p T k = Polynomial.aeval T ((mahlerPolynomial p k).map (algebraMap ℚ_[p] R)) := by
  rw [mahlerPoly_def, mahlerPolynomial, Polynomial.map_mul, Polynomial.map_C, descPochhammer_map,
    map_mul, Polynomial.aeval_C, Algebra.smul_def]

@[simp]
theorem mahlerPoly_zero (T : V →L[R] V) : mahlerPoly p T 0 = ContinuousLinearMap.id R V := by
  simp [mahlerPoly_def, one_def]

@[simp]
theorem mahlerPoly_one (T : V →L[R] V) : mahlerPoly p T 1 = T := by
  simp [mahlerPoly_def]

/-- `k! • mahlerPoly p T k` equals the evaluation of `descPochhammer R k` at `T`. -/
theorem factorial_smul_mahlerPoly (T : V →L[R] V) (k : ℕ) :
    k.factorial • mahlerPoly p T k = Polynomial.aeval T (descPochhammer R k) := by
  have hk : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [mahlerPoly_def, ← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℚ_[p] R),
    ← map_mul, mul_inv_cancel₀ hk, map_one, one_smul]

/-- Step recurrence `f_{k+1}(T) = (k + 1)⁻¹ • f_k(T) ∘ (T - k • id)`. -/
theorem mahlerPoly_succ (T : V →L[R] V) (k : ℕ) :
    mahlerPoly p T (k + 1) = algebraMap ℚ_[p] R (((k + 1 : ℕ) : ℚ_[p])⁻¹) •
      (mahlerPoly p T k).comp (T - (k : R) • ContinuousLinearMap.id R V) := by
  have hkcast : (k : V →L[R] V) = (k : R) • ContinuousLinearMap.id R V := by
    ext v; simp [Nat.cast_smul_eq_nsmul]
  rw [mahlerPoly_def, mahlerPoly_def, Nat.factorial_succ, Nat.cast_mul, mul_inv, map_mul,
    descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X, map_natCast, hkcast,
    mul_def, smul_comp, smul_smul, mul_comm]

/-- `T` commutes with `mahlerPoly p T k`. -/
theorem commute_mahlerPoly (T : V →L[R] V) (k : ℕ) : Commute T (mahlerPoly p T k) := by
  rw [mahlerPoly_eq_aeval_map]
  conv_lhs => rw [← Polynomial.aeval_X (R := R) T]
  exact (Commute.all (Polynomial.X : Polynomial R) _).map (Polynomial.aeval T).toRingHom

/-- Any two Mahler operator polynomials in `T` commute. -/
theorem commute_mahlerPoly_mahlerPoly (T : V →L[R] V) (m n : ℕ) :
    Commute (mahlerPoly p T m) (mahlerPoly p T n) := by
  rw [mahlerPoly_eq_aeval_map, mahlerPoly_eq_aeval_map]
  exact (Commute.all ((mahlerPolynomial p m).map (algebraMap ℚ_[p] R)) _).map
    (Polynomial.aeval T).toRingHom

/-- Fundamental operator identity `T ∘ f_k(T) = (k + 1) • f_{k+1}(T) + k • f_k(T)`. -/
theorem comp_mahlerPoly_eq (T : V →L[R] V) (k : ℕ) :
    T.comp (mahlerPoly p T k) = (k + 1) • mahlerPoly p T (k + 1) + k • mahlerPoly p T k := by
  have hk1 : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [mahlerPoly_succ, ← Nat.cast_smul_eq_nsmul R (k + 1), smul_smul,
    ← map_natCast (algebraMap ℚ_[p] R), ← map_mul, mul_inv_cancel₀ hk1, map_one, one_smul,
    comp_sub, comp_smul, comp_id, ← Nat.cast_smul_eq_nsmul R k, sub_add_cancel]
  exact (commute_mahlerPoly (p := p) T k).eq

/-- Exact product identity for Mahler operator polynomials, matching `mahler m * mahler n`. -/
theorem mahlerPoly_comp_mahlerPoly (T : V →L[R] V) (m n : ℕ) :
    (mahlerPoly p T m).comp (mahlerPoly p T n) = ∑ k ∈ Finset.range (m + n + 1),
      (k.choose m * m.choose (m + n - k)) • mahlerPoly p T k := by
  rw [← mul_def, mahlerPoly_eq_aeval_map, mahlerPoly_eq_aeval_map, ← map_mul, ← Polynomial.map_mul,
    mahlerPolynomial_mul, Polynomial.map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change Polynomial.aeval T (Polynomial.mapRingHom (algebraMap ℚ_[p] R) _) = _
  rw [map_nsmul, map_nsmul, Polynomial.coe_mapRingHom, ← mahlerPoly_eq_aeval_map]

/-- General `ℤ_[p]`-shift formula: `f_k(T + z • 1) = ∑ i ≤ k, mahler (k - i) z • f_i(T)`. -/
theorem mahlerPoly_add_algebraMap [Algebra ℤ_[p] R] [IsScalarTower ℤ_[p] ℚ_[p] R]
    (T : V →L[R] V) (z : ℤ_[p]) (k : ℕ) :
    mahlerPoly p (T + algebraMap ℤ_[p] R z • ContinuousLinearMap.id R V) k =
      ∑ i ∈ Finset.range (k + 1), algebraMap ℤ_[p] R (mahler (k - i) z) • mahlerPoly p T i := by
  have hcomp : Polynomial.aeval (T + algebraMap ℤ_[p] R z • ContinuousLinearMap.id R V)
      ((mahlerPolynomial p k).map (algebraMap ℚ_[p] R)) = Polynomial.aeval T
        (((mahlerPolynomial p k).comp
          (Polynomial.X + Polynomial.C (z : ℚ_[p]))).map (algebraMap ℚ_[p] R)) := by
    rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
      Polynomial.aeval_comp]
    congr 2
    rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one (R := R) (A := V →L[R] V), one_def,
      IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] R, PadicInt.algebraMap_apply]
  rw [mahlerPoly_eq_aeval_map, hcomp, mahlerPolynomial_comp_add, Polynomial.map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, map_mul, Polynomial.aeval_C, ← Algebra.smul_def,
    ← mahlerPoly_eq_aeval_map, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] R,
    PadicInt.algebraMap_apply]

/-- Integer shift formula (`\label{lem:mahler-poly-shift}`):
`f_k(T - t • 1) = ∑ i ∈ range (k + 1), mahler (k - i) (-t) • f_i(T)`. -/
theorem mahlerPoly_sub_intCast [Algebra ℤ_[p] R] [IsScalarTower ℤ_[p] ℚ_[p] R]
    (T : V →L[R] V) (t : ℤ) (k : ℕ) :
    mahlerPoly p (T - (t : R) • ContinuousLinearMap.id R V) k =
      ∑ i ∈ Finset.range (k + 1),
        algebraMap ℤ_[p] R (mahler (k - i) (-t : ℤ_[p])) • mahlerPoly p T i := by
  rw [show T - (t : R) • ContinuousLinearMap.id R V =
      T + algebraMap ℤ_[p] R (-t : ℤ_[p]) • ContinuousLinearMap.id R V by
    rw [map_neg, map_intCast, neg_smul, sub_eq_add_neg]]
  exact mahlerPoly_add_algebraMap T (-t : ℤ_[p]) k

end Basic

section Norm

open scoped TauCeti.RingOpNorm

variable {R V : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [NormedAlgebra ℚ_[p] R]
  [IsScalarTower ℤ_[p] ℚ_[p] R] [TauCeti.NormedRing.IsTate R]
  [NormedAddCommGroup V] [Module R V] [IsBoundedSMul R V] [IsUltrametricDist V]

/-- Ultrametric weighted norm preservation under any `ℤ_[p]`-shift `T ↦ T + z • 1`. -/
theorem norm_mahlerPoly_add_algebraMap_le {T : V →L[R] V} {ε C : ℝ} {k : ℕ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hT : ∀ i ≤ k, (p : ℝ) ^ (-(i : ℝ) * ε) * ‖mahlerPoly p T i‖ ≤ C) (z : ℤ_[p]) :
    (p : ℝ) ^ (-(k : ℝ) * ε) *
      ‖mahlerPoly p (T + algebraMap ℤ_[p] R z • ContinuousLinearMap.id R V) k‖ ≤ C := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hwk : 0 < (p : ℝ) ^ (-(k : ℝ) * ε) := Real.rpow_pos_of_pos hp0 _
  rw [mahlerPoly_add_algebraMap, ← le_div_iff₀' hwk]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hC hwk.le) fun i hi ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  rw [le_div_iff₀' hwk]
  have hcoeff : ‖algebraMap ℤ_[p] R (mahler (k - i) z)‖ ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] R, PadicInt.algebraMap_apply,
      ← TauCeti.padicIntAlgebraMap_apply]
    exact TauCeti.norm_padicIntAlgebraMap_le_one _
  have hwle : (p : ℝ) ^ (-(k : ℝ) * ε) ≤ (p : ℝ) ^ (-(i : ℝ) * ε) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by
      have : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hi
      nlinarith)
  calc (p : ℝ) ^ (-(k : ℝ) * ε) *
        ‖algebraMap ℤ_[p] R (mahler (k - i) z) • mahlerPoly p T i‖
      ≤ (p : ℝ) ^ (-(k : ℝ) * ε) * (1 * ‖mahlerPoly p T i‖) :=
        mul_le_mul_of_nonneg_left ((ringOpNorm_smul_le _ _).trans
          (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))) hwk.le
    _ ≤ (p : ℝ) ^ (-(i : ℝ) * ε) * ‖mahlerPoly p T i‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hwle (norm_nonneg _)
    _ ≤ C := hT i hi

/-- Ultrametric weighted norm preservation under integer shifts `T ↦ T - t • 1`
(`\label{lem:mahler-poly-shift}`). -/
theorem norm_mahlerPoly_sub_intCast_le {T : V →L[R] V} {ε C : ℝ} {k : ℕ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hT : ∀ i ≤ k, (p : ℝ) ^ (-(i : ℝ) * ε) * ‖mahlerPoly p T i‖ ≤ C) (t : ℤ) :
    (p : ℝ) ^ (-(k : ℝ) * ε) *
      ‖mahlerPoly p (T - (t : R) • ContinuousLinearMap.id R V) k‖ ≤ C := by
  rw [show T - (t : R) • ContinuousLinearMap.id R V =
      T + algebraMap ℤ_[p] R (-t : ℤ_[p]) • ContinuousLinearMap.id R V by
    rw [map_neg, map_intCast, neg_smul, sub_eq_add_neg]]
  exact norm_mahlerPoly_add_algebraMap_le hε hC hT (-t : ℤ_[p])

end Norm

end ContinuousLinearMap

end MahlerPolynomials

/-! ### Section 2: `ε`-analytic functions and the Banach algebra `PadicInt.EpsAnalytic` -/

namespace PadicInt

section IdContinuousMap

variable {p : ℕ} [Fact p.Prime] {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R]
  [IsBoundedSMul ℤ_[p] R]

variable (p R) in
/-- The structural inclusion `ℤ_[p] → R` as a continuous map `C(ℤ_[p], R)`. -/
noncomputable def idContinuousMap : C(ℤ_[p], R) := mahlerTerm (1 : R) 1

theorem idContinuousMap_def : idContinuousMap p R = mahlerTerm (1 : R) 1 := rfl

@[simp]
theorem idContinuousMap_apply (x : ℤ_[p]) : idContinuousMap p R x = algebraMap ℤ_[p] R x := by
  simp [idContinuousMap, mahlerTerm_apply, mahler_apply, Algebra.smul_def]

@[simp]
theorem mahlerEquiv_idContinuousMap [IsUltrametricDist R] [CompleteSpace R] :
    mahlerEquiv R (idContinuousMap p R) = ZeroAtInftyContinuousMap.single 1 (1 : R) := by
  simp [idContinuousMap]

end IdContinuousMap

section IsEpsAnalytic

variable {p : ℕ} [hp : Fact p.Prime]

private lemma weight_rpow_le_of_le {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) (k : ℕ) :
    (p : ℝ) ^ ((k : ℝ) * ε₁) ≤ (p : ℝ) ^ ((k : ℝ) * ε₂) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k))

section Module

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]

variable (p) in
/-- A continuous function `f : C(ℤ_[p], E)` is `ε`-analytic (`\label{def:eps-analytic}`) if its
Mahler coefficients satisfy `p ^ (k * ε) * ‖a_k‖ → 0` as `k → ∞`. -/
def IsEpsAnalytic (ε : ℝ) (f : C(ℤ_[p], E)) : Prop :=
  Tendsto (fun k : ℕ ↦ (p : ℝ) ^ ((k : ℝ) * ε) * ‖mahlerEquiv E f k‖) atTop (𝓝 0)

theorem isEpsAnalytic_iff (ε : ℝ) (f : C(ℤ_[p], E)) :
    IsEpsAnalytic p ε f ↔
      Tendsto (fun k : ℕ ↦ (p : ℝ) ^ ((k : ℝ) * ε) * ‖mahlerEquiv E f k‖) atTop (𝓝 0) :=
  Iff.rfl

@[simp]
theorem isEpsAnalytic_zero (ε : ℝ) : IsEpsAnalytic p ε (0 : C(ℤ_[p], E)) := by
  simp [IsEpsAnalytic]

/-- Pointwise sums of `ε`-analytic functions are `ε`-analytic. -/
theorem IsEpsAnalytic.add {ε : ℝ} {f g : C(ℤ_[p], E)}
    (hf : IsEpsAnalytic p ε f) (hg : IsEpsAnalytic p ε g) : IsEpsAnalytic p ε (f + g) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
    (by simpa using Filter.Tendsto.add hf hg)
  rw [map_add, FunLike.coe_add, Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_pos_of_pos hp0 _).le

/-- Negations of `ε`-analytic functions are `ε`-analytic. -/
theorem IsEpsAnalytic.neg {ε : ℝ} {f : C(ℤ_[p], E)} (hf : IsEpsAnalytic p ε f) :
    IsEpsAnalytic p ε (-f) := by simpa [IsEpsAnalytic] using hf

/-- Pointwise differences of `ε`-analytic functions are `ε`-analytic. -/
theorem IsEpsAnalytic.sub {ε : ℝ} {f g : C(ℤ_[p], E)}
    (hf : IsEpsAnalytic p ε f) (hg : IsEpsAnalytic p ε g) : IsEpsAnalytic p ε (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Bounded scalar multiples of `ε`-analytic functions are `ε`-analytic. -/
theorem IsEpsAnalytic.smul {S : Type*} [SeminormedRing S] [Module S E] [IsBoundedSMul S E]
    {ε : ℝ} {f : C(ℤ_[p], E)} (c : S) (hf : IsEpsAnalytic p ε f) : IsEpsAnalytic p ε (c • f) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) (by simpa using hf.const_mul ‖c‖)
  rw [mahlerEquiv_smul, FunLike.coe_smul, Pi.smul_apply]
  have h1 := mul_le_mul_of_nonneg_left (norm_smul_le c (mahlerEquiv E f k))
    (Real.rpow_pos_of_pos hp0 ((k : ℝ) * ε)).le
  linarith

/-- Monotonicity of `IsEpsAnalytic` in the analyticity radius parameter `ε`. -/
theorem IsEpsAnalytic.mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) {f : C(ℤ_[p], E)}
    (hf : IsEpsAnalytic p ε₂ f) : IsEpsAnalytic p ε₁ f :=
  squeeze_zero (fun _ ↦ by positivity)
    (fun k ↦ mul_le_mul_of_nonneg_right (weight_rpow_le_of_le h k) (norm_nonneg _)) hf

/-- Every continuous function `ℤ_[p] → E` is `ε`-analytic for `ε ≤ 0`. -/
theorem isEpsAnalytic_of_nonpos {ε : ℝ} (hε : ε ≤ 0) (f : C(ℤ_[p], E)) : IsEpsAnalytic p ε f :=
  (show IsEpsAnalytic p 0 f by
    simpa [IsEpsAnalytic, mahlerEquiv_apply] using
      tendsto_zero_iff_norm_tendsto_zero.mp (fwdDiff_tendsto_zero f)).mono hε

/-- Single Mahler basis terms `mahlerTerm a n` are `ε`-analytic for every `ε : ℝ`. -/
theorem isEpsAnalytic_mahlerTerm (ε : ℝ) (a : E) (n : ℕ) : IsEpsAnalytic p ε (mahlerTerm a n) :=
  tendsto_atTop_of_eventually_const (i₀ := n + 1) fun k hk ↦ by
    have hne : k ≠ n := by omega
    simp [mahlerEquiv_mahlerTerm, ZeroAtInftyContinuousMap.single_apply, hne]

/-- Constant functions `ℤ_[p] → E` are `ε`-analytic for every `ε : ℝ`. -/
theorem isEpsAnalytic_const (ε : ℝ) (a : E) :
    IsEpsAnalytic p ε (ContinuousMap.const ℤ_[p] a) := by
  have h : ContinuousMap.const ℤ_[p] a = mahlerTerm a 0 := by
    ext; simp [mahlerTerm_apply, mahler_apply]
  exact h ▸ isEpsAnalytic_mahlerTerm ε a 0

end Module

section Ring

variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]

@[simp]
theorem isEpsAnalytic_one (ε : ℝ) : IsEpsAnalytic p ε (1 : C(ℤ_[p], R)) :=
  isEpsAnalytic_const ε 1

/-- The structural inclusion `idContinuousMap p R` is `ε`-analytic for every `ε : ℝ`. -/
theorem isEpsAnalytic_idContinuousMap (ε : ℝ) : IsEpsAnalytic p ε (idContinuousMap p R) :=
  isEpsAnalytic_mahlerTerm ε (1 : R) 1

private lemma weight_mul_norm_mahlerEquiv_mul_le {ε : ℝ} (hε : 0 ≤ ε)
    (f g : C(ℤ_[p], R)) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i ≤ n, ∀ j ≤ i,
      ((p : ℝ) ^ ((i : ℝ) * ε) * ‖mahlerEquiv R f i‖) *
        ((p : ℝ) ^ (((n - i + j : ℕ) : ℝ) * ε) * ‖mahlerEquiv R g (n - i + j)‖) ≤ B) :
    (p : ℝ) ^ ((n : ℝ) * ε) * ‖mahlerEquiv R (f * g) n‖ ≤ B := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hwn : 0 < (p : ℝ) ^ ((n : ℝ) * ε) := Real.rpow_pos_of_pos hp0 _
  rw [ContinuousMap.mahlerEquiv_mul_apply, ← le_div_iff₀' hwn]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hB hwn.le) fun i hi ↦ ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hB hwn.le) fun j hj ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi hj
  rw [le_div_iff₀' hwn]
  have hnat : (n : ℝ) ≤ (i : ℝ) + ((n - i + j : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ i + (n - i + j))
  have hwmul : (p : ℝ) ^ ((n : ℝ) * ε) ≤
      (p : ℝ) ^ ((i : ℝ) * ε) * (p : ℝ) ^ (((n - i + j : ℕ) : ℝ) * ε) := by
    rw [← Real.rpow_add hp0, ← add_mul]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (mul_le_mul_of_nonneg_right hnat hε)
  calc (p : ℝ) ^ ((n : ℝ) * ε) *
        ‖(n.choose i * i.choose j) • (mahlerEquiv R f i * mahlerEquiv R g (n - i + j))‖
      ≤ ((p : ℝ) ^ ((i : ℝ) * ε) * (p : ℝ) ^ (((n - i + j : ℕ) : ℝ) * ε)) *
        (‖mahlerEquiv R f i‖ * ‖mahlerEquiv R g (n - i + j)‖) :=
        mul_le_mul hwmul ((IsUltrametricDist.norm_nsmul_le _ _).trans (norm_mul_le _ _))
          (norm_nonneg _) (by positivity)
    _ = ((p : ℝ) ^ ((i : ℝ) * ε) * ‖mahlerEquiv R f i‖) *
        ((p : ℝ) ^ (((n - i + j : ℕ) : ℝ) * ε) * ‖mahlerEquiv R g (n - i + j)‖) := by ring
    _ ≤ B := hbound i hi j hj

/-- Pointwise products of `ε`-analytic functions are `ε`-analytic. -/
theorem IsEpsAnalytic.mul {ε : ℝ} {f g : C(ℤ_[p], R)}
    (hf : IsEpsAnalytic p ε f) (hg : IsEpsAnalytic p ε g) : IsEpsAnalytic p ε (f * g) := by
  by_cases hε : 0 ≤ ε
  · have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    obtain ⟨Mu, hMu⟩ := hf.bddAbove_range
    obtain ⟨Mv, hMv⟩ := hg.bddAbove_range
    set M : ℝ := max (max Mu Mv) 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have huM (k : ℕ) : (p : ℝ) ^ ((k : ℝ) * ε) * ‖mahlerEquiv R f k‖ ≤ M :=
      (hMu ⟨k, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hvM (k : ℕ) : (p : ℝ) ^ ((k : ℝ) * ε) * ‖mahlerEquiv R g k‖ ≤ M :=
      (hMv ⟨k, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    rw [isEpsAnalytic_iff, Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hf) (δ / (2 * M)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hg) (δ / (2 * M)) (by positivity)
    refine ⟨2 * max N₁ N₂, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    refine (weight_mul_norm_mahlerEquiv_mul_le hε f g n (by positivity) (B := δ / 2)
      fun i hi j hj ↦ ?_).trans_lt (half_lt_self hδ)
    by_cases hiN : max N₁ N₂ ≤ i
    · have hui := hN₁ i ((le_max_left _ _).trans hiN)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hui
      calc _ ≤ (δ / (2 * M)) * M := mul_le_mul hui.le (hvM _) (by positivity) (by positivity)
        _ = δ / 2 := by field_simp
    · have hge : max N₁ N₂ ≤ n - i + j := by omega
      have hvj := hN₂ (n - i + j) ((le_max_right _ _).trans hge)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hvj
      calc _ ≤ M * (δ / (2 * M)) := mul_le_mul (huM _) hvj.le (by positivity) hMpos.le
        _ = δ / 2 := by field_simp
  · exact isEpsAnalytic_of_nonpos (le_of_not_ge hε) (f * g)

end Ring

section AmiceEquivalence

variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]

/-- **Amice equivalence (`\label{thm:amice-eps-analytic}`)**: a continuous function `ℤ_[p] → R`
is locally analytic iff it is `ε`-analytic for some `ε > 0`. -/
theorem isLocallyAnalytic_iff_exists_isEpsAnalytic {f : C(ℤ_[p], R)} :
    f ∈ Set.range (TauCeti.LocallyAnalytic.eval (p := p) (E := R) R) ↔
      ∃ ε : ℝ, 0 < ε ∧ IsEpsAnalytic p ε f := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  rw [TauCeti.LocallyAnalytic.range_eval, Set.mem_iUnion,
    TauCeti.AnalyticStage.exists_mem_range_eval_iff]
  constructor
  · rintro ⟨C, ρ, hρ0, hρ1, hC⟩
    set r : ℝ := max ρ (1 / 2)
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hr1 : r < 1 := max_lt hρ1 (by norm_num)
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
    set ε : ℝ := -Real.log r / (2 * Real.log (p : ℝ))
    have hε : 0 < ε := div_pos (neg_pos.mpr hlogr) (by positivity)
    set q : ℝ := (p : ℝ) ^ ε * r
    have hq1 : q < 1 := by
      have hpe : (p : ℝ) ^ ε = Real.exp (-Real.log r / 2) := by
        rw [Real.rpow_def_of_pos hp0]; congr 1; simp only [ε]; field_simp
      rw [show q = Real.exp (-Real.log r / 2) * Real.exp (Real.log r) by
        rw [← hpe, Real.exp_log hr0], ← Real.exp_add, Real.exp_lt_one_iff]
      linarith
    have hlim : Tendsto (fun k : ℕ ↦ max C 0 * q ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq1).const_mul (max C 0)
    refine ⟨ε, hε, squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) hlim⟩
    have hpow : (p : ℝ) ^ ((k : ℝ) * ε) = ((p : ℝ) ^ ε) ^ k := by
      rw [mul_comm, Real.rpow_mul hp0.le, Real.rpow_natCast]
    calc (p : ℝ) ^ ((k : ℝ) * ε) * ‖mahlerEquiv R f k‖
        ≤ ((p : ℝ) ^ ε) ^ k * (max C 0 * r ^ k) := by
          rw [hpow]
          exact mul_le_mul_of_nonneg_left ((hC k).trans <|
            mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hρ0 (le_max_left _ _) k)
              (pow_nonneg hρ0 k) (le_max_right _ _)) (by positivity)
      _ = max C 0 * q ^ k := by rw [mul_pow]; ring
  · rintro ⟨ε, hε, hf⟩
    obtain ⟨C, hC⟩ := hf.bddAbove_range
    refine ⟨C, (p : ℝ) ^ (-ε), (Real.rpow_pos_of_pos hp0 _).le,
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hε), fun n ↦ ?_⟩
    have hinv : ((p : ℝ) ^ (-ε)) ^ n = ((p : ℝ) ^ ((n : ℝ) * ε))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_neg hp0.le]; congr 1; ring
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀' (Real.rpow_pos_of_pos hp0 _)]
    exact hC ⟨n, rfl⟩

end AmiceEquivalence

end IsEpsAnalytic

/-! #### The bundled Banach algebra `PadicInt.EpsAnalytic p ε R` -/

/-- The `R`-algebra of `ε`-analytic functions `ℤ_[p] → R` (`\label{def:eps-analytic}`), carrying
the weighted Mahler norm `‖f‖ = ⨆ k : ℕ, p ^ (k * ε) * ‖mahlerEquiv R f k‖`. -/
@[ext]
structure EpsAnalytic (p : ℕ) [Fact p.Prime] (ε : ℝ) (R : Type*)
    [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
    [IsUltrametricDist R] [CompleteSpace R] where
  /-- The underlying continuous function `ℤ_[p] → R`. -/
  toContinuousMap : C(ℤ_[p], R)
  /-- Proof that the Mahler coefficients decay at rate `p ^ (-k * ε)`. -/
  isEpsAnalytic : IsEpsAnalytic p ε toContinuousMap

namespace EpsAnalytic

variable {p : ℕ} [hp : Fact p.Prime] {ε : ℝ}
variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]

/-- The `k`-th Mahler coefficient of an `ε`-analytic function. -/
noncomputable def mahlerCoeff (f : EpsAnalytic p ε R) (k : ℕ) : R :=
  mahlerEquiv R f.toContinuousMap k

theorem mahlerCoeff_def (f : EpsAnalytic p ε R) (k : ℕ) :
    f.mahlerCoeff k = mahlerEquiv R f.toContinuousMap k := rfl

theorem ext_mahlerCoeff {f g : EpsAnalytic p ε R} (h : ∀ k, f.mahlerCoeff k = g.mahlerCoeff k) :
    f = g :=
  EpsAnalytic.ext <| (mahlerEquiv R).injective (ZeroAtInftyContinuousMap.ext h)

/-! #### Algebraic structure and ultrametric Banach norm -/

noncomputable instance instZero : Zero (EpsAnalytic p ε R) := ⟨⟨0, isEpsAnalytic_zero ε⟩⟩

noncomputable instance instOne : One (EpsAnalytic p ε R) := ⟨⟨1, isEpsAnalytic_one ε⟩⟩

noncomputable instance instAdd : Add (EpsAnalytic p ε R) :=
  ⟨fun f g ↦ ⟨f.toContinuousMap + g.toContinuousMap, f.isEpsAnalytic.add g.isEpsAnalytic⟩⟩

noncomputable instance instNeg : Neg (EpsAnalytic p ε R) :=
  ⟨fun f ↦ ⟨-f.toContinuousMap, f.isEpsAnalytic.neg⟩⟩

noncomputable instance instSub : Sub (EpsAnalytic p ε R) :=
  ⟨fun f g ↦ ⟨f.toContinuousMap - g.toContinuousMap, f.isEpsAnalytic.sub g.isEpsAnalytic⟩⟩

noncomputable instance instMul : Mul (EpsAnalytic p ε R) :=
  ⟨fun f g ↦ ⟨f.toContinuousMap * g.toContinuousMap, f.isEpsAnalytic.mul g.isEpsAnalytic⟩⟩

noncomputable instance instPowNat : Pow (EpsAnalytic p ε R) ℕ :=
  ⟨fun f n ↦ ⟨f.toContinuousMap ^ n, by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact ih.mul f.isEpsAnalytic⟩⟩

noncomputable instance instNatCast : NatCast (EpsAnalytic p ε R) :=
  ⟨fun n ↦ ⟨ContinuousMap.const ℤ_[p] (n : R), isEpsAnalytic_const ε (n : R)⟩⟩

noncomputable instance instIntCast : IntCast (EpsAnalytic p ε R) :=
  ⟨fun z ↦ ⟨ContinuousMap.const ℤ_[p] (z : R), isEpsAnalytic_const ε (z : R)⟩⟩

noncomputable instance instSMulNat : SMul ℕ (EpsAnalytic p ε R) :=
  ⟨fun n f ↦ ⟨n • f.toContinuousMap, by
    have h : n • f.toContinuousMap = ContinuousMap.const ℤ_[p] (n : R) * f.toContinuousMap := by
      ext x; simp [nsmul_eq_mul]
    rw [h]
    exact (isEpsAnalytic_const ε (n : R)).mul f.isEpsAnalytic⟩⟩

noncomputable instance instSMulInt : SMul ℤ (EpsAnalytic p ε R) :=
  ⟨fun z f ↦ ⟨z • f.toContinuousMap, by
    have h : z • f.toContinuousMap = ContinuousMap.const ℤ_[p] (z : R) * f.toContinuousMap := by
      ext x; simp [zsmul_eq_mul]
    rw [h]
    exact (isEpsAnalytic_const ε (z : R)).mul f.isEpsAnalytic⟩⟩

noncomputable instance instSMul {S : Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    SMul S (EpsAnalytic p ε R) :=
  ⟨fun c f ↦ ⟨c • f.toContinuousMap, f.isEpsAnalytic.smul c⟩⟩

@[simp] theorem toContinuousMap_zero : (0 : EpsAnalytic p ε R).toContinuousMap = 0 := rfl

@[simp] theorem toContinuousMap_one : (1 : EpsAnalytic p ε R).toContinuousMap = 1 := rfl

@[simp] theorem toContinuousMap_add (f g : EpsAnalytic p ε R) :
    (f + g).toContinuousMap = f.toContinuousMap + g.toContinuousMap := rfl

@[simp] theorem toContinuousMap_neg (f : EpsAnalytic p ε R) :
    (-f).toContinuousMap = -f.toContinuousMap := rfl

@[simp] theorem toContinuousMap_sub (f g : EpsAnalytic p ε R) :
    (f - g).toContinuousMap = f.toContinuousMap - g.toContinuousMap := rfl

@[simp] theorem toContinuousMap_mul (f g : EpsAnalytic p ε R) :
    (f * g).toContinuousMap = f.toContinuousMap * g.toContinuousMap := rfl

@[simp] theorem toContinuousMap_pow (f : EpsAnalytic p ε R) (n : ℕ) :
    (f ^ n).toContinuousMap = f.toContinuousMap ^ n := rfl

@[simp] theorem toContinuousMap_natCast (n : ℕ) :
    (n : EpsAnalytic p ε R).toContinuousMap = n := rfl

@[simp] theorem toContinuousMap_intCast (z : ℤ) :
    (z : EpsAnalytic p ε R).toContinuousMap = z := rfl

@[simp] theorem toContinuousMap_nsmul (n : ℕ) (f : EpsAnalytic p ε R) :
    (n • f).toContinuousMap = n • f.toContinuousMap := rfl

@[simp] theorem toContinuousMap_zsmul (z : ℤ) (f : EpsAnalytic p ε R) :
    (z • f).toContinuousMap = z • f.toContinuousMap := rfl

@[simp] theorem toContinuousMap_smul {S : Type*} [SeminormedRing S] [Module S R]
    [IsBoundedSMul S R] (c : S) (f : EpsAnalytic p ε R) :
    (c • f).toContinuousMap = c • f.toContinuousMap := rfl

theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap (p := p) (ε := ε) (R := R)) :=
  fun _ _ ↦ EpsAnalytic.ext

noncomputable instance instCommRing : CommRing (EpsAnalytic p ε R) :=
  toContinuousMap_injective.commRing toContinuousMap
    toContinuousMap_zero toContinuousMap_one toContinuousMap_add toContinuousMap_mul
    toContinuousMap_neg toContinuousMap_sub
    toContinuousMap_nsmul toContinuousMap_zsmul toContinuousMap_pow
    toContinuousMap_natCast toContinuousMap_intCast

/-- Additive monoid homomorphism forgetting the `ε`-analytic decay proof. -/
noncomputable def toContinuousMapAddMonoidHom : EpsAnalytic p ε R →+ C(ℤ_[p], R) where
  toFun := toContinuousMap
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem toContinuousMapAddMonoidHom_apply (f : EpsAnalytic p ε R) :
    toContinuousMapAddMonoidHom f = f.toContinuousMap := rfl

noncomputable instance instModule {S : Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    Module S (EpsAnalytic p ε R) :=
  toContinuousMap_injective.module S toContinuousMapAddMonoidHom toContinuousMap_smul

noncomputable instance instAlgebra {S : Type*} [SeminormedCommRing S] [Algebra S R]
    [IsBoundedSMul S R] : Algebra S (EpsAnalytic p ε R) where
  algebraMap :=
    { toFun s := ⟨ContinuousMap.const ℤ_[p] (algebraMap S R s), isEpsAnalytic_const ε _⟩
      map_one' := by ext x; simp
      map_mul' _ _ := by ext x; simp
      map_zero' := by ext x; simp
      map_add' _ _ := by ext x; simp }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := by ext x; simp [Algebra.smul_def]

@[simp]
theorem toContinuousMap_algebraMap {S : Type*} [SeminormedCommRing S] [Algebra S R]
    [IsBoundedSMul S R] (s : S) :
    (algebraMap S (EpsAnalytic p ε R) s).toContinuousMap =
      ContinuousMap.const ℤ_[p] (algebraMap S R s) := rfl

@[simp]
theorem toContinuousMap_sum {ι : Type*} (s : Finset ι) (f : ι → EpsAnalytic p ε R) :
    (∑ i ∈ s, f i).toContinuousMap = ∑ i ∈ s, (f i).toContinuousMap :=
  map_sum toContinuousMapAddMonoidHom f s

@[simp]
theorem mahlerCoeff_zero (k : ℕ) : (0 : EpsAnalytic p ε R).mahlerCoeff k = 0 := by
  simp [mahlerCoeff_def]

@[simp]
theorem mahlerCoeff_add (f g : EpsAnalytic p ε R) (k : ℕ) :
    (f + g).mahlerCoeff k = f.mahlerCoeff k + g.mahlerCoeff k := by simp [mahlerCoeff_def]

@[simp]
theorem mahlerCoeff_neg (f : EpsAnalytic p ε R) (k : ℕ) :
    (-f).mahlerCoeff k = -f.mahlerCoeff k := by simp [mahlerCoeff_def]

@[simp]
theorem mahlerCoeff_sub (f g : EpsAnalytic p ε R) (k : ℕ) :
    (f - g).mahlerCoeff k = f.mahlerCoeff k - g.mahlerCoeff k := by simp [mahlerCoeff_def]

@[simp]
theorem mahlerCoeff_smul {S : Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R]
    (c : S) (f : EpsAnalytic p ε R) (k : ℕ) : (c • f).mahlerCoeff k = c • f.mahlerCoeff k := by
  simp [mahlerCoeff_def, mahlerEquiv_smul]

@[simp]
theorem mahlerCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → EpsAnalytic p ε R) (k : ℕ) :
    (∑ i ∈ s, f i).mahlerCoeff k = ∑ i ∈ s, (f i).mahlerCoeff k := by
  simp [mahlerCoeff_def, map_sum]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (EpsAnalytic p ε R) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun f := ⨆ k : ℕ, (p : ℝ) ^ ((k : ℝ) * ε) * ‖f.mahlerCoeff k‖
      map_zero' := le_antisymm
        (ciSup_le fun _ ↦ by rw [mahlerCoeff_zero, norm_zero, mul_zero])
        (by
          have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
          have hb : BddAbove (Set.range fun k : ℕ ↦
              (p : ℝ) ^ ((k : ℝ) * ε) * ‖(0 : EpsAnalytic p ε R).mahlerCoeff k‖) :=
            (0 : EpsAnalytic p ε R).isEpsAnalytic.bddAbove_range
          exact (mul_nonneg (Real.rpow_pos_of_pos hp0 _).le (norm_nonneg _)).trans (le_ciSup hb 0))
      add_le' f g := by
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
        have hbf : BddAbove (Set.range fun k : ℕ ↦ (p : ℝ) ^ ((k : ℝ) * ε) * ‖f.mahlerCoeff k‖) :=
          f.isEpsAnalytic.bddAbove_range
        have hbg : BddAbove (Set.range fun k : ℕ ↦ (p : ℝ) ^ ((k : ℝ) * ε) * ‖g.mahlerCoeff k‖) :=
          g.isEpsAnalytic.bddAbove_range
        refine ciSup_le fun k ↦ ?_
        rw [mahlerCoeff_add]
        calc (p : ℝ) ^ ((k : ℝ) * ε) * ‖f.mahlerCoeff k + g.mahlerCoeff k‖
            ≤ (p : ℝ) ^ ((k : ℝ) * ε) * ‖f.mahlerCoeff k‖ +
              (p : ℝ) ^ ((k : ℝ) * ε) * ‖g.mahlerCoeff k‖ := by
              rw [← mul_add]
              exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_pos_of_pos hp0 _).le
          _ ≤ (⨆ j : ℕ, (p : ℝ) ^ ((j : ℝ) * ε) * ‖f.mahlerCoeff j‖) +
              (⨆ j : ℕ, (p : ℝ) ^ ((j : ℝ) * ε) * ‖g.mahlerCoeff j‖) :=
              add_le_add (le_ciSup hbf k) (le_ciSup hbg k)
      neg' f := by simp
      eq_zero_of_map_eq_zero' f hf := by
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
        have hbf : BddAbove (Set.range fun k : ℕ ↦ (p : ℝ) ^ ((k : ℝ) * ε) * ‖f.mahlerCoeff k‖) :=
          f.isEpsAnalytic.bddAbove_range
        refine ext_mahlerCoeff fun k ↦ ?_
        rw [mahlerCoeff_zero]
        exact norm_le_zero_iff.mp <| nonpos_of_mul_nonpos_right
          ((le_ciSup hbf k).trans_eq hf) (Real.rpow_pos_of_pos hp0 _) }

theorem norm_def (f : EpsAnalytic p ε R) :
    ‖f‖ = ⨆ k : ℕ, (p : ℝ) ^ ((k : ℝ) * ε) * ‖f.mahlerCoeff k‖ := rfl

theorem weight_mul_norm_mahlerCoeff_le (f : EpsAnalytic p ε R) (k : ℕ) :
    (p : ℝ) ^ ((k : ℝ) * ε) * ‖f.mahlerCoeff k‖ ≤ ‖f‖ :=
  le_ciSup (show BddAbove (Set.range fun j : ℕ ↦ (p : ℝ) ^ ((j : ℝ) * ε) * ‖f.mahlerCoeff j‖)
    from f.isEpsAnalytic.bddAbove_range) k

theorem norm_le_iff {f : EpsAnalytic p ε R} {C : ℝ} :
    ‖f‖ ≤ C ↔ 0 ≤ C ∧ ∀ k : ℕ, (p : ℝ) ^ ((k : ℝ) * ε) * ‖f.mahlerCoeff k‖ ≤ C :=
  ⟨fun h ↦ ⟨(norm_nonneg f).trans h, fun k ↦ (weight_mul_norm_mahlerCoeff_le f k).trans h⟩,
    fun ⟨_, h⟩ ↦ ciSup_le h⟩

instance instIsUltrametricDist : IsUltrametricDist (EpsAnalytic p ε R) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g ↦ by
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    refine norm_le_iff.mpr ⟨le_max_of_le_left (norm_nonneg f), fun k ↦ ?_⟩
    rw [mahlerCoeff_add]
    calc (p : ℝ) ^ ((k : ℝ) * ε) * ‖f.mahlerCoeff k + g.mahlerCoeff k‖
        ≤ max ((p : ℝ) ^ ((k : ℝ) * ε) * ‖f.mahlerCoeff k‖)
            ((p : ℝ) ^ ((k : ℝ) * ε) * ‖g.mahlerCoeff k‖) := by
          rw [← mul_max_of_nonneg _ _ (Real.rpow_pos_of_pos hp0 _).le]
          exact mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _)
            (Real.rpow_pos_of_pos hp0 _).le
      _ ≤ max ‖f‖ ‖g‖ :=
          max_le_max (weight_mul_norm_mahlerCoeff_le f k) (weight_mul_norm_mahlerCoeff_le g k)

instance instIsBoundedSMul {S : Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    IsBoundedSMul S (EpsAnalytic p ε R) :=
  IsBoundedSMul.of_norm_smul_le fun c f ↦ by
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    refine norm_le_iff.mpr ⟨mul_nonneg (norm_nonneg c) (norm_nonneg f), fun k ↦ ?_⟩
    rw [mahlerCoeff_smul]
    calc (p : ℝ) ^ ((k : ℝ) * ε) * ‖c • f.mahlerCoeff k‖
        ≤ ‖c‖ * ((p : ℝ) ^ ((k : ℝ) * ε) * ‖f.mahlerCoeff k‖) := by
          have h1 := mul_le_mul_of_nonneg_left (norm_smul_le c (f.mahlerCoeff k))
            (Real.rpow_pos_of_pos hp0 ((k : ℝ) * ε)).le
          linarith
      _ ≤ ‖c‖ * ‖f‖ :=
          mul_le_mul_of_nonneg_left (weight_mul_norm_mahlerCoeff_le f k) (norm_nonneg c)

/-- For `0 ≤ ε`, the `ε`-analytic norm is submultiplicative. -/
theorem norm_mul_le' (hε : 0 ≤ ε) (f g : EpsAnalytic p ε R) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ :=
  norm_le_iff.mpr ⟨mul_nonneg (norm_nonneg f) (norm_nonneg g), fun n ↦
    weight_mul_norm_mahlerEquiv_mul_le hε f.toContinuousMap g.toContinuousMap n
      (mul_nonneg (norm_nonneg f) (norm_nonneg g)) fun i _ j _ ↦
        mul_le_mul (weight_mul_norm_mahlerCoeff_le f i)
          (weight_mul_norm_mahlerCoeff_le g (n - i + j)) (by positivity) (norm_nonneg f)⟩

/-- For `0 ≤ ε`, the `ε`-analytic norm dominates the uniform sup norm on `C(ℤ_[p], R)`. -/
theorem norm_toContinuousMap_le (hε : 0 ≤ ε) (f : EpsAnalytic p ε R) :
    ‖f.toContinuousMap‖ ≤ ‖f‖ := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  rw [← (mahlerEquiv R).norm_map, ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)]
  intro k
  have h1 : ‖f.mahlerCoeff k‖ ≤ (p : ℝ) ^ ((k : ℝ) * ε) * ‖f.mahlerCoeff k‖ := by
    simpa using mul_le_mul_of_nonneg_right
      (Real.one_le_rpow hp1 (mul_nonneg (Nat.cast_nonneg k) hε))
      (norm_nonneg (f.mahlerCoeff k))
  exact h1.trans (weight_mul_norm_mahlerCoeff_le f k)

noncomputable instance instNormedCommRing [hε : Fact (0 ≤ ε)] :
    NormedCommRing (EpsAnalytic p ε R) :=
  { instNormedAddCommGroup, instCommRing with norm_mul_le := norm_mul_le' hε.out }

noncomputable instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 R] :
    NormedSpace 𝕜 (EpsAnalytic p ε R) where
  norm_smul_le := norm_smul_le

noncomputable instance instNormedAlgebra [Fact (0 ≤ ε)] {𝕜 : Type*} [NormedField 𝕜]
    [NormedAlgebra 𝕜 R] : NormedAlgebra 𝕜 (EpsAnalytic p ε R) :=
  { instNormedSpace, instAlgebra with }

/-- For `0 ≤ ε`, `PadicInt.EpsAnalytic p ε R` is complete. -/
theorem completeSpace_of_nonneg (hε : 0 ≤ ε) : CompleteSpace (EpsAnalytic p ε R) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoeff_cauchy (k : ℕ) : CauchySeq fun m ↦ (u m).mahlerCoeff k := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro δ hδ
    have hwk : 0 < (p : ℝ) ^ ((k : ℝ) * ε) := Real.rpow_pos_of_pos hp0 _
    obtain ⟨N, hN⟩ := hu ((p : ℝ) ^ ((k : ℝ) * ε) * δ) (mul_pos hwk hδ)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := (weight_mul_norm_mahlerCoeff_le (u m - u n) k).trans_lt
      (by simpa [dist_eq_norm] using hN m hm n hn)
    simpa [dist_eq_norm, mahlerCoeff_sub] using lt_of_mul_lt_mul_left hlt hwk.le
  choose a ha using fun k ↦ cauchySeq_tendsto_of_complete (hcoeff_cauchy k)
  have htail : ∀ δ > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k : ℕ,
      (p : ℝ) ^ ((k : ℝ) * ε) * ‖(u m).mahlerCoeff k - a k‖ ≤ δ := fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu δ hδ
    refine ⟨N, fun m hm k ↦ le_of_tendsto (((tendsto_const_nhds.sub (ha k)).norm).const_mul _)
      (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)⟩
    simpa [mahlerCoeff_sub] using (weight_mul_norm_mahlerCoeff_le (u m - u n) k).trans
      (by simpa [dist_eq_norm] using (hN m hm n hn).le)
  have ha_decay : Tendsto (fun k : ℕ ↦ (p : ℝ) ^ ((k : ℝ) * ε) * ‖a k‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := htail (δ / 2) (half_pos hδ)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (u N).isEpsAnalytic) (δ / 2) (half_pos hδ)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have h1 : (p : ℝ) ^ ((k : ℝ) * ε) * ‖a k - (u N).mahlerCoeff k‖ ≤ δ / 2 := by
      simpa [norm_sub_rev] using hN N le_rfl k
    have h2 : (p : ℝ) ^ ((k : ℝ) * ε) * ‖(u N).mahlerCoeff k‖ < δ / 2 := by
      have h := hK k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have h3 : ‖a k‖ ≤ max ‖a k - (u N).mahlerCoeff k‖ ‖(u N).mahlerCoeff k‖ := by
      simpa using
        IsUltrametricDist.norm_add_le_max (a k - (u N).mahlerCoeff k) ((u N).mahlerCoeff k)
    calc (p : ℝ) ^ ((k : ℝ) * ε) * ‖a k‖
        ≤ max ((p : ℝ) ^ ((k : ℝ) * ε) * ‖a k - (u N).mahlerCoeff k‖)
            ((p : ℝ) ^ ((k : ℝ) * ε) * ‖(u N).mahlerCoeff k‖) := by
          rw [← mul_max_of_nonneg _ _ (Real.rpow_pos_of_pos hp0 _).le]
          exact mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos hp0 _).le
      _ ≤ δ / 2 := max_le h1 h2.le
      _ < δ := half_lt_self hδ
  have ha_zero : Tendsto a atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      simpa using mul_le_mul_of_nonneg_right
        (Real.one_le_rpow hp1 (mul_nonneg (Nat.cast_nonneg k) hε)) (norm_nonneg (a k))) ha_decay
  let f₀ : C(ℤ_[p], R) := (mahlerEquiv R).symm
    (ZeroAtInftyContinuousMap.mkOfDiscrete a (by rwa [Nat.cofinite_eq_atTop]))
  have hf₀ (k : ℕ) : mahlerEquiv R f₀ k = a k := by simp [f₀]
  refine ⟨⟨f₀, by simpa [IsEpsAnalytic, hf₀] using ha_decay⟩,
    Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (δ / 2) (half_pos hδ)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [dist_eq_norm]
  refine (norm_le_iff.mpr ⟨(half_pos hδ).le, fun k ↦ ?_⟩).trans_lt (half_lt_self hδ)
  simpa [mahlerCoeff_sub, mahlerCoeff_def, hf₀] using hN m hm k

instance instCompleteSpace [hε : Fact (0 ≤ ε)] : CompleteSpace (EpsAnalytic p ε R) :=
  completeSpace_of_nonneg hε.out

/-! #### Canonical elements, polynomial density, monotonicity, and dilation -/

variable (p ε R) in
/-- The `k`-th Mahler basis element `x ↦ algebraMap ℤ_[p] R (mahler k x)` in `EpsAnalytic p ε R`. -/
noncomputable def mahlerBasis (k : ℕ) : EpsAnalytic p ε R :=
  ⟨mahlerTerm (1 : R) k, isEpsAnalytic_mahlerTerm ε (1 : R) k⟩

theorem mahlerBasis_def (k : ℕ) :
    (mahlerBasis p ε R k).toContinuousMap = mahlerTerm (1 : R) k := rfl

@[simp]
theorem toContinuousMap_mahlerBasis (k : ℕ) :
    (mahlerBasis p ε R k).toContinuousMap = mahlerTerm (1 : R) k := rfl

@[simp]
theorem mahlerCoeff_mahlerBasis (k n : ℕ) :
    (mahlerBasis p ε R k).mahlerCoeff n = if n = k then 1 else 0 := by
  simp [mahlerCoeff_def, mahlerEquiv_mahlerTerm, ZeroAtInftyContinuousMap.single_apply]

@[simp]
theorem mahlerBasis_zero : mahlerBasis p ε R 0 = 1 := by
  ext x; simp [mahlerTerm_apply, mahler_apply]

theorem norm_mahlerBasis (k : ℕ) : ‖mahlerBasis p ε R k‖ = (p : ℝ) ^ ((k : ℝ) * ε) * ‖(1 : R)‖ := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  refine le_antisymm (norm_le_iff.mpr ⟨by positivity, fun n ↦ ?_⟩)
    (by simpa using weight_mul_norm_mahlerCoeff_le (mahlerBasis p ε R k) k)
  rw [mahlerCoeff_mahlerBasis]
  split_ifs with h
  · subst h; exact le_rfl
  · simp only [norm_zero, mul_zero]; positivity

@[simp]
theorem norm_mahlerBasis_of_normOneClass [NormOneClass R] (k : ℕ) :
    ‖mahlerBasis p ε R k‖ = (p : ℝ) ^ ((k : ℝ) * ε) := by
  rw [norm_mahlerBasis, norm_one, mul_one]

theorem mahlerBasis_mul_mahlerBasis (m n : ℕ) :
    mahlerBasis p ε R m * mahlerBasis p ε R n = ∑ k ∈ Finset.range (m + n + 1),
      (k.choose m * m.choose (m + n - k)) • mahlerBasis p ε R k := by
  ext x
  simp only [toContinuousMap_mul, ContinuousMap.mul_apply, toContinuousMap_mahlerBasis,
    mahlerTerm_apply, toContinuousMap_sum, ContinuousMap.coe_sum, Finset.sum_apply,
    Algebra.smul_def, mul_one]
  simpa [toContinuousMap_nsmul, ContinuousMap.smul_apply, nsmul_eq_mul, map_mul, map_sum,
    map_natCast] using congrArg (algebraMap ℤ_[p] R) (mahler_mul_eq_sum (p := p) m n x)

variable (p ε R) in
/-- The coordinate function `x ↦ algebraMap ℤ_[p] R x` in `EpsAnalytic p ε R`. -/
noncomputable def idFun : EpsAnalytic p ε R := mahlerBasis p ε R 1

theorem idFun_def : idFun p ε R = mahlerBasis p ε R 1 := rfl

@[simp] theorem toContinuousMap_idFun : (idFun p ε R).toContinuousMap = idContinuousMap p R := rfl

@[simp] theorem mahlerCoeff_idFun (n : ℕ) :
    (idFun p ε R).mahlerCoeff n = if n = 1 then 1 else 0 := mahlerCoeff_mahlerBasis 1 n

variable (p ε R) in
/-- The canonical `R`-algebra homomorphism `R[X] →ₐ[R] EpsAnalytic p ε R` sending `X` to `idFun`. -/
noncomputable def ofPolynomial : Polynomial R →ₐ[R] EpsAnalytic p ε R :=
  Polynomial.aeval (idFun p ε R)

theorem ofPolynomial_def : ofPolynomial p ε R = Polynomial.aeval (idFun p ε R) := rfl

@[simp] theorem ofPolynomial_X : ofPolynomial p ε R Polynomial.X = idFun p ε R :=
  Polynomial.aeval_X _

@[simp] theorem ofPolynomial_C (r : R) :
    ofPolynomial p ε R (Polynomial.C r) = algebraMap R (EpsAnalytic p ε R) r :=
  Polynomial.aeval_C _ _

theorem factorial_smul_mahlerBasis (k : ℕ) :
    k.factorial • mahlerBasis p ε R k = ofPolynomial p ε R (descPochhammer R k) := by
  have heval (P : Polynomial R) (x : ℤ_[p]) :
      (ofPolynomial p ε R P).toContinuousMap x = P.eval (algebraMap ℤ_[p] R x) := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp [map_add, hP, hQ]
    | monomial n a =>
      simp [ofPolynomial_def, Polynomial.aeval_monomial, Polynomial.eval_monomial,
        Algebra.algebraMap_eq_smul_one]
  ext x
  rw [heval, toContinuousMap_nsmul, ContinuousMap.smul_apply, toContinuousMap_mahlerBasis,
    mahlerTerm_apply, nsmul_eq_mul, Algebra.smul_def, mul_one]
  have h1 : (k.factorial : ℤ_[p]) * mahler k x = (descPochhammer ℤ_[p] k).eval x := by
    simpa [nsmul_eq_mul] using DFunLike.congr_fun (TauCeti.factorial_smul_mahler (p := p) k) x
  have h2 := congrArg (algebraMap ℤ_[p] R) h1
  rw [map_mul, map_natCast] at h2
  rw [h2, ← descPochhammer_map (algebraMap ℤ_[p] R) k, Polynomial.eval_map_apply]

theorem mahlerBasis_mem_range_ofPolynomial [Algebra ℚ_[p] R]
    (k : ℕ) : mahlerBasis p ε R k ∈ Set.range (ofPolynomial p ε R) := by
  refine ⟨Polynomial.C (algebraMap ℚ_[p] R ((k.factorial : ℚ_[p])⁻¹)) * descPochhammer R k, ?_⟩
  have hk : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [map_mul, ofPolynomial_C, ← factorial_smul_mahlerBasis, ← Algebra.smul_def,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℚ_[p] R), ← map_mul,
    inv_mul_cancel₀ hk, map_one, one_smul]

/-- Unconditional Mahler expansion in `EpsAnalytic p ε R`. -/
theorem hasSum_mahlerBasis (f : EpsAnalytic p ε R) :
    HasSum (fun k : ℕ ↦ f.mahlerCoeff k • mahlerBasis p ε R k) f := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp f.isEpsAnalytic) (δ / 2) (half_pos hδ)
  refine ⟨Finset.range N, fun s hs ↦ ?_⟩
  rw [dist_eq_norm]
  refine (norm_le_iff.mpr ⟨(half_pos hδ).le, fun n ↦ ?_⟩).trans_lt (half_lt_self hδ)
  rw [mahlerCoeff_sub, mahlerCoeff_sum]
  have hsum_eq : ∑ k ∈ s, (f.mahlerCoeff k • mahlerBasis p ε R k).mahlerCoeff n =
      if n ∈ s then f.mahlerCoeff n else 0 := by
    have hcongr : ∀ k ∈ s, (f.mahlerCoeff k • mahlerBasis p ε R k).mahlerCoeff n =
        if n = k then f.mahlerCoeff k else 0 := fun k _ ↦ by
      rw [mahlerCoeff_smul, mahlerCoeff_mahlerBasis, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq s n (fun k ↦ f.mahlerCoeff k)]
  rw [hsum_eq]
  by_cases hn : n ∈ s
  · rw [ite_eq_left hn, sub_self, norm_zero, mul_zero]
    exact (half_pos hδ).le
  · rw [ite_eq_right hn, zero_sub, norm_neg]
    have hlt := hN n (by by_contra h; exact hn (hs (Finset.mem_range.mpr (not_le.mp h))))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hlt.le

/-- Finite Mahler partial sums converge to `f` in the `ε`-analytic norm. -/
theorem tendsto_mahlerPartialSum (f : EpsAnalytic p ε R) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f.mahlerCoeff k • mahlerBasis p ε R k)
      atTop (𝓝 f) :=
  (hasSum_mahlerBasis f).tendsto_sum_nat

/-- Polynomial functions are dense in `EpsAnalytic p ε R` over any `ℚ_[p]`-algebra `R`. -/
theorem denseRange_ofPolynomial [Algebra ℚ_[p] R] :
    DenseRange (ofPolynomial p ε R) := fun f ↦
  mem_closure_of_tendsto (tendsto_mahlerPartialSum f) <| Eventually.of_forall fun _ ↦
    Subalgebra.sum_mem (ofPolynomial p ε R).range fun k _ ↦ by
      obtain ⟨P, hP⟩ := mahlerBasis_mem_range_ofPolynomial (p := p) (ε := ε) (R := R) k
      refine ⟨Polynomial.C (f.mahlerCoeff k) * P, ?_⟩
      change ofPolynomial p ε R (Polynomial.C (f.mahlerCoeff k) * P) = _
      rw [map_mul, ofPolynomial_C, hP, Algebra.smul_def]

theorem continuousLinearMap_ext_mahlerBasis {M : Type*} [AddCommMonoid M] [Module R M]
    [TopologicalSpace M] [T2Space M] {φ ψ : EpsAnalytic p ε R →L[R] M}
    (h : ∀ k, φ (mahlerBasis p ε R k) = ψ (mahlerBasis p ε R k)) : φ = ψ := by
  ext f
  have h1 := (hasSum_mahlerBasis f).mapL φ
  have h2 := (hasSum_mahlerBasis f).mapL ψ
  simp only [map_smul, h] at h1 h2
  exact h1.unique h2

/-- Inclusion `EpsAnalytic p ε₂ R →A[R] EpsAnalytic p ε₁ R` for `ε₁ ≤ ε₂`. -/
noncomputable def mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    EpsAnalytic p ε₂ R →A[R] EpsAnalytic p ε₁ R where
  toFun f := ⟨f.toContinuousMap, f.isEpsAnalytic.mono h⟩
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl
  cont := by
    let g : EpsAnalytic p ε₂ R →+ EpsAnalytic p ε₁ R :=
      { toFun f := ⟨f.toContinuousMap, f.isEpsAnalytic.mono h⟩
        map_zero' := rfl
        map_add' _ _ := rfl }
    refine AddMonoidHomClass.continuous_of_bound g 1 fun f ↦ ?_
    rw [one_mul, norm_le_iff]
    exact ⟨norm_nonneg f, fun k ↦
      (mul_le_mul_of_nonneg_right (weight_rpow_le_of_le h k) (norm_nonneg _)).trans
        (weight_mul_norm_mahlerCoeff_le f k)⟩

@[simp] theorem toContinuousMap_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) (f : EpsAnalytic p ε₂ R) :
    (mono h f).toContinuousMap = f.toContinuousMap := rfl

@[simp] theorem mahlerCoeff_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) (f : EpsAnalytic p ε₂ R) (k : ℕ) :
    (mono h f).mahlerCoeff k = f.mahlerCoeff k := rfl

@[simp] theorem mono_mahlerBasis {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) (k : ℕ) :
    mono h (mahlerBasis p ε₂ R k) = mahlerBasis p ε₁ R k := rfl

@[simp] theorem mono_idFun {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    mono h (idFun p ε₂ R) = idFun p ε₁ R := rfl

theorem norm_mono_le {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) (f : EpsAnalytic p ε₂ R) : ‖mono h f‖ ≤ ‖f‖ :=
  norm_le_iff.mpr ⟨norm_nonneg f, fun k ↦
    (mul_le_mul_of_nonneg_right (weight_rpow_le_of_le h k) (norm_nonneg _)).trans
      (weight_mul_norm_mahlerCoeff_le f k)⟩

/-! #### Dilation endomorphism `compMul c` -/

private lemma mahlerEquiv_mahler_comp_mul_eq_zero_of_lt (c : ℤ_[p]) {n k : ℕ} (h : n < k) :
    mahlerEquiv ℤ_[p]
      ((mahler n).comp ⟨fun x : ℤ_[p] ↦ c * x, continuous_const.mul continuous_id⟩) k = 0 := by
  let ψ : ℤ_[p] → ℤ_[p] := fun z ↦
    mahlerEquiv ℤ_[p]
      ((mahler n).comp ⟨fun x : ℤ_[p] ↦ z * x, continuous_const.mul continuous_id⟩) k
  have hcont : Continuous ψ := by
    have hf : ψ = fun z ↦ ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℤ) ^ (k - j) * k.choose j) • mahler n (z * (j : ℤ_[p])) := by
      ext z; simp [ψ, mahlerEquiv_apply, fwdDiff_iter_eq_sum_shift]
    rw [hf]; fun_prop
  have hnat (m : ℕ) : ψ (m : ℤ_[p]) = 0 := by
    have hmul : (mahler n).comp
        ⟨fun x : ℤ_[p] ↦ (m : ℤ_[p]) * x, continuous_const.mul continuous_id⟩ =
        ∑ i ∈ Finset.range (n + 1), mahlerTerm (p := p) ((PowerSeries.coeff n
          (((1 + PowerSeries.X) ^ m - 1) ^ i : PowerSeries ℤ) : ℤ) : ℤ_[p]) i := by
      ext x
      have hx := mahler_natCast_mul (p := p) m n x
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.coe_sum,
        Finset.sum_apply, mahlerTerm_apply, smul_eq_mul, mul_comm (mahler _ x)]
      exact congrArg Subtype.val hx
    change mahlerEquiv ℤ_[p] ((mahler n).comp _) k = 0
    rw [hmul, map_sum, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hki : k ≠ i := by omega
    simp [mahlerEquiv_mahlerTerm, ZeroAtInftyContinuousMap.single_apply, hki]
  exact congrFun (denseRange_natCast.equalizer hcont continuous_const (funext hnat)) c

private lemma mahlerEquiv_comp_mul_eq_tsum (c : ℤ_[p]) (f : C(ℤ_[p], R)) (k : ℕ) :
    mahlerEquiv R (f.comp ⟨fun x : ℤ_[p] ↦ c * x, continuous_const.mul continuous_id⟩) k =
      ∑' n : ℕ, (mahlerEquiv ℤ_[p]
        ((mahler n).comp ⟨fun x : ℤ_[p] ↦ c * x, continuous_const.mul continuous_id⟩) k) •
        mahlerEquiv R f n := by
  let L : C(ℤ_[p], R) →ₗ[R] R :=
    { toFun g := mahlerEquiv R
        (g.comp ⟨fun x : ℤ_[p] ↦ c * x, continuous_const.mul continuous_id⟩) k
      map_add' g₁ g₂ := by
        have h : (g₁ + g₂).comp ⟨fun x ↦ c * x, continuous_const.mul continuous_id⟩ =
            g₁.comp ⟨fun x ↦ c * x, continuous_const.mul continuous_id⟩ +
            g₂.comp ⟨fun x ↦ c * x, continuous_const.mul continuous_id⟩ := by ext; rfl
        rw [h, map_add]; rfl
      map_smul' r g := by
        have h : (r • g).comp ⟨fun x ↦ c * x, continuous_const.mul continuous_id⟩ =
            r • g.comp ⟨fun x ↦ c * x, continuous_const.mul continuous_id⟩ := by ext; rfl
        rw [h, mahlerEquiv_smul]; rfl }
  let μ : C(ℤ_[p], R) →L[R] R := LinearMap.mkContinuous L 1 fun g ↦ by
    rw [one_mul]
    exact (IsUltrametricDist.norm_fwdDiff_iter_apply_le 1 _ 0 k).trans
      ((ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x ↦ g.norm_coe_le_norm (c * x))
  change μ f = _
  rw [← ((hasSum_mahler f).mapL μ).tsum_eq]
  congr 1; ext n
  have hterm : (mahlerTerm (mahlerEquiv R f n) n).comp
      ⟨fun x ↦ c * x, continuous_const.mul continuous_id⟩ =
      mahlerEquiv R f n • ((mahler n).comp ⟨fun x ↦ c * x, continuous_const.mul continuous_id⟩ •
        (1 : C(ℤ_[p], R))) := by ext x; simp [mahlerTerm_apply, Algebra.smul_def, mul_comm]
  change mahlerEquiv R ((mahlerTerm (mahlerEquiv R f n) n).comp _) k = _
  rw [hterm, mahlerEquiv_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Algebra.smul_def, mul_comm]
  congr 1
  simp only [mahlerEquiv_apply, fwdDiff_iter_eq_sum_shift, zero_add, ContinuousMap.smul_apply',
    ContinuousMap.one_apply, map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Algebra.smul_def]

private lemma weight_mul_norm_mahlerEquiv_comp_mul_le (hε : 0 ≤ ε) (c : ℤ_[p])
    (f : EpsAnalytic p ε R) (k : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ n ≥ k, (p : ℝ) ^ ((n : ℝ) * ε) * ‖f.mahlerCoeff n‖ ≤ B) :
    (p : ℝ) ^ ((k : ℝ) * ε) * ‖mahlerEquiv R
      (f.toContinuousMap.comp
        ⟨fun x : ℤ_[p] ↦ c * x, continuous_const.mul continuous_id⟩) k‖ ≤ B := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hwk : 0 < (p : ℝ) ^ ((k : ℝ) * ε) := Real.rpow_pos_of_pos hp0 _
  rw [mahlerEquiv_comp_mul_eq_tsum, ← le_div_iff₀' hwk]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg hB hwk.le) fun n ↦ ?_
  rw [le_div_iff₀' hwk]
  by_cases hnk : n < k
  · rw [mahlerEquiv_mahler_comp_mul_eq_zero_of_lt c hnk, zero_smul, norm_zero, mul_zero]; exact hB
  · have hkn : k ≤ n := not_lt.mp hnk
    calc (p : ℝ) ^ ((k : ℝ) * ε) *
          ‖(mahlerEquiv ℤ_[p] ((mahler n).comp
            ⟨fun x ↦ c * x, continuous_const.mul continuous_id⟩) k) • f.mahlerCoeff n‖
        ≤ (p : ℝ) ^ ((k : ℝ) * ε) * ‖f.mahlerCoeff n‖ :=
          mul_le_mul_of_nonneg_left ((norm_smul_le _ _).trans <| by
            simpa using mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)) hwk.le
      _ ≤ (p : ℝ) ^ ((n : ℝ) * ε) * ‖f.mahlerCoeff n‖ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp1
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) hε)) (norm_nonneg _)
      _ ≤ B := hbound n hkn

theorem isEpsAnalytic_comp_mul (hε : 0 ≤ ε) (c : ℤ_[p]) (f : EpsAnalytic p ε R) :
    IsEpsAnalytic p ε
      (f.toContinuousMap.comp ⟨fun x : ℤ_[p] ↦ c * x, continuous_const.mul continuous_id⟩) := by
  rw [isEpsAnalytic_iff, Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp f.isEpsAnalytic) (δ / 2) (half_pos hδ)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine (weight_mul_norm_mahlerEquiv_comp_mul_le hε c f k (half_pos hδ).le fun n hkn ↦ ?_).trans_lt
    (half_lt_self hδ)
  have hlt := hN n (hk.trans hkn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  exact hlt.le

/-- Dilation endomorphism `f ↦ (x ↦ f (c * x))` on `EpsAnalytic p ε R` for `0 ≤ ε`, `c : ℤ_[p]`. -/
noncomputable def compMul (hε : 0 ≤ ε) (c : ℤ_[p]) :
    EpsAnalytic p ε R →A[R] EpsAnalytic p ε R where
  toFun f := ⟨f.toContinuousMap.comp ⟨fun x : ℤ_[p] ↦ c * x, continuous_const.mul continuous_id⟩,
    isEpsAnalytic_comp_mul hε c f⟩
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl
  map_zero' := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  commutes' _ := by ext x; rfl
  cont := by
    let g : EpsAnalytic p ε R →+ EpsAnalytic p ε R :=
      { toFun f := ⟨f.toContinuousMap.comp
          ⟨fun x : ℤ_[p] ↦ c * x, continuous_const.mul continuous_id⟩,
          isEpsAnalytic_comp_mul hε c f⟩
        map_zero' := by ext; rfl
        map_add' _ _ := by ext; rfl }
    refine AddMonoidHomClass.continuous_of_bound g 1 fun f ↦ ?_
    rw [one_mul, norm_le_iff]
    exact ⟨norm_nonneg f, fun k ↦ weight_mul_norm_mahlerEquiv_comp_mul_le hε c f k (norm_nonneg f)
      fun n _ ↦ weight_mul_norm_mahlerCoeff_le f n⟩

@[simp]
theorem toContinuousMap_compMul (hε : 0 ≤ ε) (c : ℤ_[p]) (f : EpsAnalytic p ε R) (x : ℤ_[p]) :
    (compMul hε c f).toContinuousMap x = f.toContinuousMap (c * x) := rfl

theorem norm_compMul_le (hε : 0 ≤ ε) (c : ℤ_[p]) (f : EpsAnalytic p ε R) :
    ‖compMul hε c f‖ ≤ ‖f‖ :=
  norm_le_iff.mpr ⟨norm_nonneg f, fun k ↦
    weight_mul_norm_mahlerEquiv_comp_mul_le hε c f k (norm_nonneg f)
      fun n _ ↦ weight_mul_norm_mahlerCoeff_le f n⟩

@[simp]
theorem compMul_idFun (hε : 0 ≤ ε) (c : ℤ_[p]) :
    compMul hε c (idFun p ε R) = algebraMap ℤ_[p] R c • idFun p ε R := by
  ext x; simp [Algebra.smul_def]

/-! #### Equivalence between `EpsAnalytic p 0 R` and `C(ℤ_[p], R)` -/

variable (p R) in
/-- Continuous `R`-algebra isomorphism `C(ℤ_[p], R) →A[R] EpsAnalytic p 0 R`. -/
noncomputable def ofContinuousMapZero : C(ℤ_[p], R) →A[R] EpsAnalytic p 0 R where
  toFun f := ⟨f, isEpsAnalytic_of_nonpos le_rfl f⟩
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl
  cont := by
    let g : C(ℤ_[p], R) →+ EpsAnalytic p 0 R :=
      { toFun f := ⟨f, isEpsAnalytic_of_nonpos le_rfl f⟩
        map_zero' := rfl
        map_add' _ _ := rfl }
    refine AddMonoidHomClass.continuous_of_bound g 1 fun f ↦ ?_
    rw [one_mul, norm_le_iff]
    refine ⟨norm_nonneg f, fun k ↦ ?_⟩
    change (p : ℝ) ^ ((k : ℝ) * 0) * ‖mahlerEquiv R f k‖ ≤ ‖f‖
    rw [mul_zero, Real.rpow_zero, one_mul]
    exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (mahlerEquiv R f) k).trans_eq
      ((mahlerEquiv R).norm_map f)

variable (p R) in
/-- Continuous `R`-algebra isomorphism `EpsAnalytic p 0 R →A[R] C(ℤ_[p], R)`. -/
noncomputable def toContinuousMapZero : EpsAnalytic p 0 R →A[R] C(ℤ_[p], R) where
  toFun f := f.toContinuousMap
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl
  cont := by
    let g : EpsAnalytic p 0 R →+ C(ℤ_[p], R) :=
      { toFun f := f.toContinuousMap
        map_zero' := rfl
        map_add' _ _ := rfl }
    refine AddMonoidHomClass.continuous_of_bound g 1 fun f ↦ ?_
    rw [one_mul]
    exact norm_toContinuousMap_le le_rfl f

@[simp]
theorem toContinuousMap_ofContinuousMapZero (f : C(ℤ_[p], R)) :
    (ofContinuousMapZero p R f).toContinuousMap = f := rfl

@[simp]
theorem mahlerCoeff_ofContinuousMapZero (f : C(ℤ_[p], R)) (k : ℕ) :
    (ofContinuousMapZero p R f).mahlerCoeff k = mahlerEquiv R f k := rfl

@[simp]
theorem toContinuousMapZero_apply (f : EpsAnalytic p 0 R) :
    toContinuousMapZero p R f = f.toContinuousMap := rfl

@[simp]
theorem toContinuousMapZero_ofContinuousMapZero (f : C(ℤ_[p], R)) :
    toContinuousMapZero p R (ofContinuousMapZero p R f) = f := rfl

theorem ofContinuousMapZero_toContinuousMapZero (f : EpsAnalytic p 0 R) :
    ofContinuousMapZero p R (toContinuousMapZero p R f) = f := rfl

@[simp]
theorem ofContinuousMapZero_idContinuousMap :
    ofContinuousMapZero p R (idContinuousMap p R) = idFun p 0 R := rfl

@[simp]
theorem toContinuousMapZero_idFun :
    toContinuousMapZero p R (idFun p 0 R) = idContinuousMap p R := rfl

end EpsAnalytic

/-! ### Section 3: Nontrivial positive and negative witnesses on `ℚ_[p]` -/

section PadicWitnesses

variable (p : ℕ) [hp : Fact p.Prime]

/-- Positive witness for `IsEpsAnalytic` on `ℚ_[p]`. -/
theorem isEpsAnalytic_idContinuousMap_padic (ε : ℝ) :
    IsEpsAnalytic p ε (idContinuousMap p ℚ_[p]) :=
  isEpsAnalytic_idContinuousMap ε

/-- Negative witness for `IsEpsAnalytic` on `ℚ_[p]`: for every `ε > 0`, there exists a
continuous function `ℤ_[p] → ℚ_[p]` that is not `ε`-analytic. -/
theorem exists_not_isEpsAnalytic_padic {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(ℤ_[p], ℚ_[p]), ¬ IsEpsAnalytic p ε f := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  let a : ℕ → ℚ_[p] := fun k ↦ (p : ℚ_[p]) ^ (Nat.sqrt k)
  have ha_zero : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm (k : ℕ) : ‖a k‖ = ((p : ℝ)⁻¹) ^ (Nat.sqrt k) := by simp [a]
    simp_rw [hnorm]
    have hsqrt : Tendsto Nat.sqrt atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨b * b, fun k hk ↦ (Nat.sqrt_eq b).symm.trans_le (Nat.sqrt_le_sqrt hk)⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0.le)
      (inv_lt_one_of_one_lt₀ hp1)).comp hsqrt
  refine ⟨(mahlerEquiv ℚ_[p]).symm
    (ZeroAtInftyContinuousMap.mkOfDiscrete a (by rwa [Nat.cofinite_eq_atTop])), fun h ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) 1 zero_lt_one
  obtain ⟨m, hm⟩ := exists_nat_gt (max (N : ℝ) (1 / ε))
  have hmN : N ≤ m * m :=
    (Nat.le_of_lt (Nat.cast_lt.mp ((le_max_left _ _).trans_lt hm))).trans (Nat.le_mul_self m)
  have hmε : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hm)
  have hlt := hN (m * m) hmN
  rw [LinearIsometryEquiv.apply_symm_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
    Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have hval : (p : ℝ) ^ (((m * m : ℕ) : ℝ) * ε) * ‖a (m * m)‖ =
      (p : ℝ) ^ ((m : ℝ) * ((m : ℝ) * ε - 1)) := by
    simp only [a, Nat.sqrt_eq, norm_pow, Padic.norm_p, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg hp0.le, ← Real.rpow_add hp0, Nat.cast_mul]
    congr 1; ring
  rw [hval] at hlt
  have hge := Real.one_le_rpow hp1.le
    (mul_nonneg (Nat.cast_nonneg m) (by linarith : 0 ≤ (m : ℝ) * ε - 1))
  linarith

end PadicWitnesses

end PadicInt
