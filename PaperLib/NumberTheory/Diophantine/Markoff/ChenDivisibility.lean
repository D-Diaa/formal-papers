/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Diophantine.Markoff.ModularGraph

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Chen's Divisibility Theorem for Modular Markoff Components

Unconditional proof under standard Lean axioms of Chen's `p`-divisibility theorem for connected
components of modular Markoff solution graphs
`PaperLib.NumberTheory.Diophantine.genMarkoffGraph` over `ZMod p` (from
`PaperLib.NumberTheory.Diophantine.Markoff.ModularGraph`), following D. E. Martin's elementary
`SL(2, ZMod p)` commutator-cocycle argument (Proc. Amer. Math. Soc. 2023).

## Main results

* `PaperLib.NumberTheory.Diophantine.chen_dvd_card_connectedComponent_markoff`:
  for every prime `p ≠ 2, 3`, every connected component of `genMarkoffGraph (3 : ZMod p) 0` has
  cardinality divisible by `p`.
* `PaperLib.NumberTheory.Diophantine.dvd_card_connectedComponent_markoff_of_ne_three`:
  extension to all primes `p ≠ 3` (combining `p = 2` via
  `two_dvd_card_connectedComponent_zmod_two`).
* `PaperLib.NumberTheory.Diophantine.dvd_card_connectedComponent_genMarkoffGraph_zero`:
  scaling transfer to `genMarkoffGraph A 0` for all `A ≠ 0` over `ZMod p` when `p ≠ 3`.

## Implementation notes

All results are proved unconditionally under standard Lean axioms.

## References

* W. Y. Chen (2024), *Nonabelian level structures, Nielsen equivalence, and Markoff triples*,
  Ann. of Math. (2) **199**, no. 1, 301–443, DOI: 10.4007/annals.2024.199.1.5.
* D. E. Martin (2023), *A new proof of Chen's theorem for Markoff graphs*, Proc. Amer. Math. Soc.
-/

section MartinChenProof

open Matrix PaperLib.NumberTheory.Diophantine
open scoped MatrixGroups

private abbrev M2 (R : Type*) := Matrix (Fin 2) (Fin 2) R

private def mat2 {R : Type*} (a b c d : R) : M2 R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))

private lemma zmod_three_ne_zero {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 :=
  fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)))

private lemma zmod_four_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (4 : ZMod p) ≠ 0 := by
  have h2 := zmod_two_ne_zero hp2
  rw [show (4 : ZMod p) = 2 * 2 by norm_num]
  exact mul_ne_zero h2 h2

private lemma sl_coe_mul_inv {R : Type*} [CommRing R] (A : SL(2, R)) :
    A.1 * (A⁻¹ : SL(2, R)).1 = 1 := by
  change ((A * A⁻¹ : SL(2, R)) : M2 R) = 1
  rw [mul_inv_cancel, SpecialLinearGroup.coe_one]

private lemma sl_coe_inv_mul {R : Type*} [CommRing R] (A : SL(2, R)) :
    (A⁻¹ : SL(2, R)).1 * A.1 = 1 := by
  change ((A⁻¹ * A : SL(2, R)) : M2 R) = 1
  rw [inv_mul_cancel, SpecialLinearGroup.coe_one]

private lemma sl2_add_inv {R : Type*} [CommRing R] (A : SL(2, R)) :
    A.1 + (A⁻¹ : SL(2, R)).1 = A.1.trace • (1 : M2 R) := by
  ext i j
  change A.1 i j + ((A⁻¹ : SL(2, R)) : M2 R) i j = _
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp
  · simp only [Fin.mk_one, Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_fin_one,
      Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    ring

private lemma sl2_inv_eq {R : Type*} [CommRing R] (A : SL(2, R)) :
    (A⁻¹ : SL(2, R)).1 = A.1.trace • (1 : M2 R) - A.1 :=
  eq_sub_of_add_eq' (sl2_add_inv A)

private lemma sl2_sq {R : Type*} [CommRing R] (A : SL(2, R)) :
    A.1 * A.1 = A.1.trace • A.1 - 1 := by
  have h := congrArg (· * A.1) (sl2_add_inv A)
  rw [add_mul, sl_coe_inv_mul, Matrix.smul_mul, one_mul] at h
  exact eq_sub_of_add_eq h

private lemma mat2_mul_rev {R : Type*} [CommRing R] (A B : M2 R) :
    B * A = ((A * B).trace - A.trace * B.trace) • 1 + B.trace • A + A.trace • B - A * B := by
  ext i j
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma sl2_trace_comm {R : Type*} [CommRing R] (A B : SL(2, R)) :
    (A * B * A⁻¹ * B⁻¹).1.trace =
      A.1.trace ^ 2 + B.1.trace ^ 2 + (A * B).1.trace ^ 2 -
        A.1.trace * B.1.trace * (A * B).1.trace - 2 := by
  change (A.1 * B.1 * (A⁻¹ : SL(2, R)).1 * (B⁻¹ : SL(2, R)).1).trace = _
  rw [sl2_inv_eq A, sl2_inv_eq B]
  set M : M2 R := A.1
  set N : M2 R := B.1
  set X : R := M.trace
  set Y : R := N.trace
  set Z : R := (M * N).trace
  have hM2 : M * M = X • M - 1 := sl2_sq A
  have hN2 : N * N = Y • N - 1 := sl2_sq B
  have hMN2 : (M * N) * (M * N) = Z • (M * N) - 1 := sl2_sq (A * B)
  have hMNN : M * N * N = Y • (M * N) - M := by
    rw [Matrix.mul_assoc, hN2, mul_sub, mul_smul_comm, mul_one]
  have hMNN_tr : (M * N * N).trace = Y * Z - X := by
    rw [hMNN, trace_sub, trace_smul, smul_eq_mul]
  have hMNM_tr : (M * N * M).trace = X * Z - Y := by
    rw [trace_mul_cycle, hM2, sub_mul, smul_mul_assoc, one_mul,
      trace_sub, trace_smul, smul_eq_mul]
  have hMN2_tr : ((M * N) * (M * N)).trace = Z ^ 2 - 2 := by
    rw [hMN2, trace_sub, trace_smul, trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
    change Z * Z - 2 = Z ^ 2 - 2
    ring
  have hexp : M * N * (X • (1 : M2 R) - M) * (Y • (1 : M2 R) - N) =
      (X * Y) • (M * N) - X • (M * N * N) - Y • (M * N * M) + (M * N) * (M * N) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, Matrix.mul_assoc,
      smul_sub, smul_smul]
    rw [mul_comm Y X]
    abel
  rw [hexp, trace_add, trace_sub, trace_sub, trace_smul, trace_smul, trace_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, hMNN_tr, hMNM_tr, hMN2_tr]
  change X * Y * Z - X * (Y * Z - X) - Y * (X * Z - Y) + (Z ^ 2 - 2) =
    X ^ 2 + Y ^ 2 + Z ^ 2 - X * Y * Z - 2
  ring

private def markoffC0 (p : ℕ) : SL(2, ZMod p) :=
  ⟨mat2 (-1) 1 0 (-1), by simp [mat2, Matrix.det_fin_two]⟩

private def markoffU (p : ℕ) (t : ZMod p) : SL(2, ZMod p) :=
  ⟨mat2 1 t 0 1, by simp [mat2, Matrix.det_fin_two]⟩

private lemma markoffU_zero (p : ℕ) : markoffU p 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [markoffU, mat2]

private lemma markoffU_add (p : ℕ) (t₁ t₂ : ZMod p) :
    markoffU p (t₁ + t₂) = markoffU p t₁ * markoffU p t₂ := by
  ext i j
  change (markoffU p (t₁ + t₂)).1 i j = ((markoffU p t₁).1 * (markoffU p t₂).1) i j
  fin_cases i <;> fin_cases j <;>
    simp [markoffU, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma markoffU_inv (p : ℕ) (t : ZMod p) : (markoffU p t)⁻¹ = markoffU p (-t) := by
  rw [inv_eq_iff_mul_eq_one, ← markoffU_add, add_neg_cancel, markoffU_zero]

private lemma markoffU_comm_C0 (p : ℕ) (t : ZMod p) :
    markoffU p t * markoffC0 p = markoffC0 p * markoffU p t := by
  ext i j
  change ((markoffU p t).1 * (markoffC0 p).1) i j = ((markoffC0 p).1 * (markoffU p t).1) i j
  fin_cases i <;> fin_cases j <;>
    simp [markoffU, markoffC0, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma markoffC0_conj_eq_markoffU {p : ℕ} (M : SL(2, ZMod p)) :
    markoffC0 p * M * (markoffC0 p)⁻¹ = (markoffU p 1)⁻¹ * M * markoffU p 1 := by
  have hC : (markoffC0 p).1 = -((markoffU p 1)⁻¹).1 := by
    rw [markoffU_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp [markoffC0, markoffU, mat2]
  have hCi : ((markoffC0 p)⁻¹).1 = -(markoffU p 1).1 := by
    rw [sl2_inv_eq]
    have htr : (markoffC0 p).1.trace = -2 := by
      simp [markoffC0, mat2, Matrix.trace_fin_two]; ring
    rw [htr]; ext i j; fin_cases i <;> fin_cases j <;> simp [markoffC0, markoffU, mat2] <;> ring
  apply Subtype.ext
  change (markoffC0 p).1 * M.1 * ((markoffC0 p)⁻¹).1 =
    ((markoffU p 1)⁻¹).1 * M.1 * (markoffU p 1).1
  simp only [hC, hCi, neg_mul, mul_neg, neg_neg]

private abbrev MarkoffV (p : ℕ) := genMarkoffSetNonzero (1 : ZMod p) 0

private def commFiber (p : ℕ) : Type :=
  { w : SL(2, ZMod p) × SL(2, ZMod p) // w.1 * w.2 * w.1⁻¹ * w.2⁻¹ = markoffC0 p }

private def piF {p : ℕ} [Fact p.Prime] (w : commFiber p) : MarkoffV p :=
  ⟨![w.1.1.1.trace, w.1.2.1.trace, (w.1.1 * w.1.2).1.trace], by
    refine ⟨mem_genMarkoffSet_iff.mpr ?_, fun h0 ↦ ?_⟩
    · have htr := sl2_trace_comm w.1.1 w.1.2
      rw [w.2] at htr
      have hC : (markoffC0 p).1.trace = -2 := by
        simp [markoffC0, mat2, Matrix.trace_fin_two]; ring
      rw [hC] at htr
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, add_zero]
      linear_combination -htr
    · have hX : w.1.1.1.trace = 0 := by simpa using congrFun h0 0
      have hY : w.1.2.1.trace = 0 := by simpa using congrFun h0 1
      have hZ : (w.1.1 * w.1.2).1.trace = 0 := by simpa using congrFun h0 2
      have hAi : (w.1.1⁻¹).1 = -w.1.1.1 := by
        rw [sl2_inv_eq, hX, zero_smul, zero_sub]
      have hBi : (w.1.2⁻¹).1 = -w.1.2.1 := by
        rw [sl2_inv_eq, hY, zero_smul, zero_sub]
      have hA2 : w.1.1.1 * w.1.1.1 = -1 := by rw [sl2_sq, hX, zero_smul, zero_sub]
      have hB2 : w.1.2.1 * w.1.2.1 = -1 := by rw [sl2_sq, hY, zero_smul, zero_sub]
      have hBA : w.1.2.1 * w.1.1.1 = -(w.1.1.1 * w.1.2.1) := by
        have h := mat2_mul_rev w.1.1.1 w.1.2.1
        rw [show (w.1.1.1 * w.1.2.1).trace = 0 from hZ, hX, hY] at h
        simpa using h
      have hK : (w.1.1 * w.1.2 * w.1.1⁻¹ * w.1.2⁻¹).1 = -1 := by
        change w.1.1.1 * w.1.2.1 * (w.1.1⁻¹).1 * (w.1.2⁻¹).1 = -1
        simp only [hAi, hBi, mul_neg, neg_mul, neg_neg]
        rw [Matrix.mul_assoc w.1.1.1 w.1.2.1 w.1.1.1, hBA]
        simp only [mul_neg, neg_mul]
        rw [← Matrix.mul_assoc w.1.1.1 w.1.1.1 w.1.2.1, hA2]
        simp only [neg_mul, one_mul, neg_neg]
        exact hB2
      rw [w.2] at hK
      have h01 := congrFun (congrFun hK 0) 1
      simp [markoffC0, mat2] at h01⟩

private def uVRaw {p : ℕ} (x : Fin 3 → ZMod p) : Fin 3 → ZMod p :=
  ![x 1, x 0, x 0 * x 1 - x 2]

private def sigmaV : Equiv.Perm (Fin 3) :=
  ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

private lemma uVRaw_step {p : ℕ} (x : Fin 3 → ZMod p) :
    IsGenMarkoffStep 1 x (genMarkoffVieta 1 2 x) ∧
      IsGenMarkoffStep 1 (genMarkoffVieta 1 2 x) (uVRaw x) := by
  refine ⟨Or.inr (Or.inr ⟨2, rfl⟩), Or.inl ⟨Equiv.swap 0 1, ?_⟩⟩
  ext i
  fin_cases i
  · simp [uVRaw, genMarkoffVieta_apply_of_ne]
  · simp [uVRaw, genMarkoffVieta_apply_of_ne]
  · change x 0 * x 1 - x 2 = genMarkoffVieta 1 2 x 2
    simp [genMarkoffVieta_apply_self]

private def uV {p : ℕ} (x : MarkoffV p) : MarkoffV p :=
  ⟨uVRaw x.1,
    (uVRaw_step x.1).2.mem_genMarkoffSetNonzero_iff.mpr
      ((uVRaw_step x.1).1.mem_genMarkoffSetNonzero_iff.mpr x.2)⟩

private def vV {p : ℕ} (x : MarkoffV p) : MarkoffV p :=
  ⟨![x.1 2, x.1 0, x.1 1], by
    have hstep : IsGenMarkoffStep 1 x.1 (x.1 ∘ sigmaV) := Or.inl ⟨sigmaV, rfl⟩
    have heq : x.1 ∘ sigmaV = ![x.1 2, x.1 0, x.1 1] := by
      ext i; fin_cases i <;> rfl
    exact heq ▸ hstep.mem_genMarkoffSetNonzero_iff.mpr x.2⟩

private def vVInv {p : ℕ} (x : MarkoffV p) : MarkoffV p :=
  ⟨![x.1 1, x.1 2, x.1 0], by
    have hstep : IsGenMarkoffStep 1 x.1 (x.1 ∘ sigmaV.symm) := Or.inl ⟨sigmaV.symm, rfl⟩
    have heq : x.1 ∘ sigmaV.symm = ![x.1 1, x.1 2, x.1 0] := by
      ext i; fin_cases i <;> rfl
    exact heq ▸ hstep.mem_genMarkoffSetNonzero_iff.mpr x.2⟩

private def lV {p : ℕ} (x : MarkoffV p) : MarkoffV p := uV (vVInv x)

private lemma uV_uV {p : ℕ} (x : MarkoffV p) : uV (uV x) = x := by
  refine Subtype.ext (funext fun i ↦ ?_)
  fin_cases i <;> simp [uV, uVRaw]
  ring

private lemma vV_vVInv {p : ℕ} (x : MarkoffV p) : vV (vVInv x) = x := by
  refine Subtype.ext (funext fun i ↦ ?_)
  fin_cases i <;> simp [vV, vVInv]

private lemma vVInv_vV {p : ℕ} (x : MarkoffV p) : vVInv (vV x) = x := by
  refine Subtype.ext (funext fun i ↦ ?_)
  fin_cases i <;> simp [vV, vVInv]

private lemma vV_cube {p : ℕ} (x : MarkoffV p) : vV (vV (vV x)) = x := by
  refine Subtype.ext (funext fun i ↦ ?_)
  fin_cases i <;> simp [vV]

private lemma lV_injective {p : ℕ} : Function.Injective (@lV p) := fun x y h ↦ by
  have h1 := congrArg uV h
  rw [lV, lV, uV_uV, uV_uV] at h1
  simpa [vV_vVInv] using congrArg vV h1

private lemma uV_reachable {p : ℕ} (x : MarkoffV p) :
    (genMarkoffGraph (1 : ZMod p) 0).Reachable x (uV x) := by
  let y : MarkoffV p := ⟨genMarkoffVieta 1 2 x.1,
    (uVRaw_step x.1).1.mem_genMarkoffSetNonzero_iff.mpr x.2⟩
  exact (reachable_genMarkoffGraph_of_step (uVRaw_step x.1).1 (v := y)).trans
    (reachable_genMarkoffGraph_of_step (uVRaw_step x.1).2 (u := y) (v := uV x))

private lemma vV_reachable {p : ℕ} (x : MarkoffV p) :
    (genMarkoffGraph (1 : ZMod p) 0).Reachable x (vV x) := by
  refine reachable_genMarkoffGraph_of_step (Or.inl ⟨sigmaV, ?_⟩)
  ext i; fin_cases i <;> rfl

private lemma vVInv_reachable {p : ℕ} (x : MarkoffV p) :
    (genMarkoffGraph (1 : ZMod p) 0).Reachable x (vVInv x) := by
  refine reachable_genMarkoffGraph_of_step (Or.inl ⟨sigmaV.symm, ?_⟩)
  ext i; fin_cases i <;> rfl

private lemma lV_reachable {p : ℕ} (x : MarkoffV p) :
    (genMarkoffGraph (1 : ZMod p) 0).Reachable x (lV x) :=
  (vVInv_reachable x).trans (uV_reachable (vVInv x))

private def shiftF {p : ℕ} (t : ZMod p) (w : commFiber p) : commFiber p :=
  ⟨((markoffU p t)⁻¹ * w.1.1 * markoffU p t, (markoffU p t)⁻¹ * w.1.2 * markoffU p t), by
    have hcomm := markoffU_comm_C0 p t
    calc (markoffU p t)⁻¹ * w.1.1 * markoffU p t *
          ((markoffU p t)⁻¹ * w.1.2 * markoffU p t) *
          ((markoffU p t)⁻¹ * w.1.1 * markoffU p t)⁻¹ *
          ((markoffU p t)⁻¹ * w.1.2 * markoffU p t)⁻¹
        = (markoffU p t)⁻¹ * (w.1.1 * w.1.2 * w.1.1⁻¹ * w.1.2⁻¹) * markoffU p t := by
          simp only [_root_.mul_inv_rev, inv_inv]; group
      _ = (markoffU p t)⁻¹ * markoffC0 p * markoffU p t := by rw [w.2]
      _ = (markoffU p t)⁻¹ * (markoffU p t * markoffC0 p) := by rw [mul_assoc, hcomm]
      _ = markoffC0 p := by group⟩

private lemma shiftF_zero {p : ℕ} (w : commFiber p) : shiftF 0 w = w := by
  apply Subtype.ext; apply Prod.ext <;> simp [shiftF, markoffU_zero]

private lemma shiftF_add {p : ℕ} (t₁ t₂ : ZMod p) (w : commFiber p) :
    shiftF (t₁ + t₂) w = shiftF t₁ (shiftF t₂ w) := by
  rw [add_comm t₁ t₂]
  apply Subtype.ext; apply Prod.ext <;>
    · simp only [shiftF, markoffU_add, _root_.mul_inv_rev]
      group

private def uF {p : ℕ} (w : commFiber p) : commFiber p :=
  ⟨(w.1.1 * w.1.2 * w.1.1⁻¹, w.1.1⁻¹), by
    calc w.1.1 * w.1.2 * w.1.1⁻¹ * w.1.1⁻¹ * (w.1.1 * w.1.2 * w.1.1⁻¹)⁻¹ * w.1.1⁻¹⁻¹
        = w.1.1 * w.1.2 * w.1.1⁻¹ * w.1.2⁻¹ := by
          simp only [_root_.mul_inv_rev, inv_inv]; group
      _ = markoffC0 p := w.2⟩

private def vF {p : ℕ} (w : commFiber p) : commFiber p :=
  ⟨(w.1.1 * w.1.2, w.1.1⁻¹), by
    calc w.1.1 * w.1.2 * w.1.1⁻¹ * (w.1.1 * w.1.2)⁻¹ * w.1.1⁻¹⁻¹
        = w.1.1 * w.1.2 * w.1.1⁻¹ * w.1.2⁻¹ := by
          simp only [_root_.mul_inv_rev, inv_inv]; group
      _ = markoffC0 p := w.2⟩

private def vFInv {p : ℕ} (w : commFiber p) : commFiber p :=
  ⟨(w.1.2⁻¹, w.1.2 * w.1.1), by
    calc w.1.2⁻¹ * (w.1.2 * w.1.1) * w.1.2⁻¹⁻¹ * (w.1.2 * w.1.1)⁻¹
        = w.1.1 * w.1.2 * w.1.1⁻¹ * w.1.2⁻¹ := by
          simp only [_root_.mul_inv_rev, inv_inv]; group
      _ = markoffC0 p := w.2⟩

private def lF {p : ℕ} (w : commFiber p) : commFiber p :=
  ⟨(w.1.1 * w.1.2, w.1.2), by
    calc w.1.1 * w.1.2 * w.1.2 * (w.1.1 * w.1.2)⁻¹ * w.1.2⁻¹
        = w.1.1 * w.1.2 * w.1.1⁻¹ * w.1.2⁻¹ := by
          simp only [_root_.mul_inv_rev]; group
      _ = markoffC0 p := w.2⟩

private lemma lF_eq_uF_vFInv {p : ℕ} (w : commFiber p) : lF w = uF (vFInv w) := by
  apply Subtype.ext; apply Prod.ext
  · simp [lF, uF, vFInv]
  · simp [lF, uF, vFInv]

private lemma vF_vFInv {p : ℕ} (w : commFiber p) : vF (vFInv w) = w := by
  apply Subtype.ext; apply Prod.ext <;> simp [vF, vFInv]

private lemma uF_uF_eq_vF_cube {p : ℕ} (w : commFiber p) :
    uF (uF w) = vF (vF (vF w)) := by
  apply Subtype.ext; apply Prod.ext <;> simp [uF, vF, _root_.mul_inv_rev, mul_assoc]

private lemma uF_four_eq_shiftF_one {p : ℕ} (w : commFiber p) :
    (uF^[4]) w = shiftF 1 w := by
  have h2 : (uF (uF (uF (uF w)))).1 =
      (markoffC0 p * w.1.1 * (markoffC0 p)⁻¹, markoffC0 p * w.1.2 * (markoffC0 p)⁻¹) := by
    apply Prod.ext
    · simp only [uF, _root_.mul_inv_rev, inv_inv, mul_assoc, ← w.2]; group
    · simp only [uF, _root_.mul_inv_rev, inv_inv, mul_assoc, ← w.2]; group
  change uF (uF (uF (uF w))) = shiftF 1 w
  apply Subtype.ext
  rw [h2]
  apply Prod.ext
  · exact markoffC0_conj_eq_markoffU w.1.1
  · exact markoffC0_conj_eq_markoffU w.1.2

private lemma lF_iterate {p : ℕ} (k : ℕ) (w : commFiber p) :
    ((lF^[k]) w).1 = (w.1.1 * w.1.2 ^ k, w.1.2) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (((lF^[k]) w).1.1 * ((lF^[k]) w).1.2, ((lF^[k]) w).1.2) =
      (w.1.1 * w.1.2 ^ (k + 1), w.1.2)
    rw [ih, pow_succ, mul_assoc]

private lemma uF_shiftF {p : ℕ} (t : ZMod p) (w : commFiber p) :
    uF (shiftF t w) = shiftF t (uF w) := by
  apply Subtype.ext; apply Prod.ext
  · simp only [uF, shiftF, _root_.mul_inv_rev, inv_inv]; group
  · simp only [uF, shiftF, _root_.mul_inv_rev, inv_inv]; group

private lemma vF_shiftF {p : ℕ} (t : ZMod p) (w : commFiber p) :
    vF (shiftF t w) = shiftF t (vF w) := by
  apply Subtype.ext; apply Prod.ext
  · simp only [vF, shiftF, _root_.mul_inv_rev, inv_inv]; group
  · simp only [vF, shiftF, _root_.mul_inv_rev, inv_inv]; group

private lemma vFInv_shiftF {p : ℕ} (t : ZMod p) (w : commFiber p) :
    vFInv (shiftF t w) = shiftF t (vFInv w) := by
  apply Subtype.ext; apply Prod.ext
  · simp only [vFInv, shiftF, _root_.mul_inv_rev, inv_inv]; group
  · simp only [vFInv, shiftF, _root_.mul_inv_rev, inv_inv]; group

private lemma lF_shiftF {p : ℕ} (t : ZMod p) (w : commFiber p) :
    lF (shiftF t w) = shiftF t (lF w) := by
  apply Subtype.ext; apply Prod.ext
  · simp only [lF, shiftF]; group
  · rfl

private lemma piF_shiftF {p : ℕ} [Fact p.Prime] (t : ZMod p) (w : commFiber p) :
    piF (shiftF t w) = piF w := by
  apply Subtype.ext; ext i
  have htr : ∀ M : SL(2, ZMod p),
      ((markoffU p t)⁻¹ * M * markoffU p t).1.trace = M.1.trace := fun M ↦ by
    change (((markoffU p t)⁻¹).1 * M.1 * (markoffU p t).1).trace = M.1.trace
    rw [trace_mul_cycle, sl_coe_mul_inv, one_mul]
  fin_cases i
  · exact htr w.1.1
  · exact htr w.1.2
  · have hmul : (markoffU p t)⁻¹ * w.1.1 * markoffU p t *
        ((markoffU p t)⁻¹ * w.1.2 * markoffU p t) =
        (markoffU p t)⁻¹ * (w.1.1 * w.1.2) * markoffU p t := by group
    change ((markoffU p t)⁻¹ * w.1.1 * markoffU p t *
      ((markoffU p t)⁻¹ * w.1.2 * markoffU p t)).1.trace = (w.1.1 * w.1.2).1.trace
    rw [hmul, htr]

private lemma piF_uF {p : ℕ} [Fact p.Prime] (w : commFiber p) :
    piF (uF w) = uV (piF w) := by
  apply Subtype.ext; ext i
  have hAinv : (w.1.1⁻¹).1.trace = w.1.1.1.trace := by
    rw [sl2_inv_eq, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    change w.1.1.1.trace * (2 : ZMod p) - w.1.1.1.trace = w.1.1.1.trace; ring
  fin_cases i
  · change (w.1.1 * w.1.2 * w.1.1⁻¹).1.trace = w.1.2.1.trace
    change (w.1.1.1 * w.1.2.1 * (w.1.1⁻¹).1).trace = w.1.2.1.trace
    rw [trace_mul_cycle, sl_coe_inv_mul, one_mul]
  · exact hAinv
  · change ((w.1.1 * w.1.2 * w.1.1⁻¹) * w.1.1⁻¹).1.trace =
      w.1.1.1.trace * w.1.2.1.trace - (w.1.1 * w.1.2).1.trace
    change (w.1.1.1 * w.1.2.1 * (w.1.1⁻¹).1 * (w.1.1⁻¹).1).trace = _
    rw [Matrix.mul_assoc (w.1.1.1 * w.1.2.1), trace_mul_cycle,
      Matrix.mul_assoc (w.1.1⁻¹).1 (w.1.1⁻¹).1 w.1.1.1, sl_coe_inv_mul, mul_one,
      sl2_inv_eq, sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, smul_eq_mul]
    rfl

private lemma piF_vF {p : ℕ} [Fact p.Prime] (w : commFiber p) :
    piF (vF w) = vV (piF w) := by
  apply Subtype.ext; ext i
  have hAinv : (w.1.1⁻¹).1.trace = w.1.1.1.trace := by
    rw [sl2_inv_eq, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    change w.1.1.1.trace * (2 : ZMod p) - w.1.1.1.trace = w.1.1.1.trace; ring
  fin_cases i
  · rfl
  · exact hAinv
  · change ((w.1.1 * w.1.2) * w.1.1⁻¹).1.trace = w.1.2.1.trace
    change (w.1.1.1 * w.1.2.1 * (w.1.1⁻¹).1).trace = w.1.2.1.trace
    rw [trace_mul_cycle, sl_coe_inv_mul, one_mul]

private lemma piF_vFInv {p : ℕ} [Fact p.Prime] (w : commFiber p) :
    piF (vFInv w) = vVInv (piF w) := by
  have h := congrArg vVInv (piF_vF (vFInv w))
  rw [vF_vFInv, vVInv_vV] at h
  exact h.symm

private lemma piF_lF {p : ℕ} [Fact p.Prime] (w : commFiber p) :
    piF (lF w) = lV (piF w) := by
  rw [lF_eq_uF_vFInv, piF_uF, piF_vFInv]; rfl

private lemma eq_zero_of_conj_eq_self {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A B : SL(2, ZMod p)} (hK : A * B * A⁻¹ * B⁻¹ = markoffC0 p) {t : ZMod p}
    (hB : (markoffU p t)⁻¹ * B * markoffU p t = B) : t = 0 := by
  by_contra ht
  have hcomm : (markoffU p t).1 * B.1 = B.1 * (markoffU p t).1 := by
    have h1 := congrArg (fun M : SL(2, ZMod p) ↦ (markoffU p t * M).1) hB
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, SpecialLinearGroup.coe_mul] using h1.symm
  have h10 : B.1 1 0 = 0 := by
    have e00 := congrFun (congrFun hcomm 0) 0
    simp only [markoffU, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, one_mul] at e00
    exact mul_left_cancel₀ ht (by rw [mul_zero]; linear_combination e00)
  have hdiag : B.1 1 1 = B.1 0 0 := by
    have e01 := congrFun (congrFun hcomm 0) 1
    simp only [markoffU, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, one_mul] at e01
    exact mul_left_cancel₀ ht (by linear_combination e01)
  set eps : ZMod p := B.1 0 0
  have heps_sq : eps ^ 2 = 1 := by
    have hdet := B.det_coe
    rw [Matrix.det_fin_two, h10, hdiag, mul_zero, sub_zero, ← sq] at hdet
    exact hdet
  have heps : eps ≠ 0 := fun h ↦ by simp [h] at heps_sq
  have hconj : A * B * A⁻¹ = markoffC0 p * B := by
    calc A * B * A⁻¹ = (A * B * A⁻¹ * B⁻¹) * B := by group
      _ = markoffC0 p * B := by rw [hK]
  have htr_eq := congrArg (fun M : SL(2, ZMod p) ↦ M.1.trace) hconj
  have htrL : (A * B * A⁻¹).1.trace = 2 * eps := by
    change (A.1 * B.1 * (A⁻¹).1).trace = 2 * eps
    rw [trace_mul_cycle, sl_coe_inv_mul, one_mul, Matrix.trace_fin_two, hdiag]
    ring
  have htrR : (markoffC0 p * B).1.trace = -(2 * eps) := by
    change ((markoffC0 p).1 * B.1).trace = -(2 * eps)
    rw [Matrix.trace_fin_two]
    simp only [markoffC0, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, h10, hdiag, mul_zero, add_zero, neg_mul, one_mul]
    ring
  rw [htrL, htrR] at htr_eq
  have h4 : (4 : ZMod p) * eps = 0 := by linear_combination htr_eq
  exact mul_ne_zero (zmod_four_ne_zero hp2) heps h4

private def gramMat {R : Type*} [CommRing R] (X Y Z : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![
    ![2, X, Y, Z],
    ![X, X ^ 2 - 2, Z, X * Z - Y],
    ![Y, Z, Y ^ 2 - 2, Y * Z - X],
    ![Z, X * Z - Y, Y * Z - X, Z ^ 2 - 2]]

private lemma gramMat_det {R : Type*} [CommRing R] (X Y Z : R) :
    (gramMat X Y Z).det = -((X ^ 2 + Y ^ 2 + Z ^ 2 - X * Y * Z - 4) ^ 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [gramMat, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, Fin.isValue, Matrix.det_fin_three, Fin.succAbove]
  norm_num
  ring

private def basisVec {R : Type*} [CommRing R] (A B : SL(2, R)) : Fin 4 → M2 R :=
  ![1, A.1, B.1, A.1 * B.1]

private def basisMulCoeff {R : Type*} [CommRing R] (X Y Z : R) (i j : Fin 4) : Fin 4 → R :=
  match i, j with
  | 0, 0 => ![1, 0, 0, 0]
  | 0, 1 => ![0, 1, 0, 0]
  | 0, 2 => ![0, 0, 1, 0]
  | 0, 3 => ![0, 0, 0, 1]
  | 1, 0 => ![0, 1, 0, 0]
  | 1, 1 => ![-1, X, 0, 0]
  | 1, 2 => ![0, 0, 0, 1]
  | 1, 3 => ![0, 0, -1, X]
  | 2, 0 => ![0, 0, 1, 0]
  | 2, 1 => ![Z - X * Y, Y, X, -1]
  | 2, 2 => ![-1, 0, Y, 0]
  | 2, 3 => ![-X, 1, Z, 0]
  | 3, 0 => ![0, 0, 0, 1]
  | 3, 1 => ![-Y, Z, 1, 0]
  | 3, 2 => ![0, -1, 0, Y]
  | 3, 3 => ![-1, 0, 0, Z]

private lemma basisVec_mul {R : Type*} [CommRing R] (A B : SL(2, R)) (i j : Fin 4) :
    basisVec A B i * basisVec A B j =
      ∑ k : Fin 4, basisMulCoeff A.1.trace B.1.trace (A * B).1.trace i j k • basisVec A B k := by
  set X : R := A.1.trace
  set Y : R := B.1.trace
  set Z : R := (A * B).1.trace
  have hA2 : A.1 * A.1 = X • A.1 - 1 := sl2_sq A
  have hB2 : B.1 * B.1 = Y • B.1 - 1 := sl2_sq B
  have hAB2 : (A.1 * B.1) * (A.1 * B.1) = Z • (A.1 * B.1) - 1 := sl2_sq (A * B)
  have hBA : B.1 * A.1 = (Z - X * Y) • 1 + Y • A.1 + X • B.1 - A.1 * B.1 := by
    exact mat2_mul_rev A.1 B.1
  have hAAB : A.1 * (A.1 * B.1) = X • (A.1 * B.1) - B.1 := by
    rw [← Matrix.mul_assoc, hA2, sub_mul, smul_mul_assoc, one_mul]
  have hBAB : B.1 * (A.1 * B.1) = -X • 1 + A.1 + Z • B.1 := by
    calc B.1 * (A.1 * B.1) = (B.1 * A.1) * B.1 := by rw [Matrix.mul_assoc]
      _ = (Z - X * Y) • B.1 + Y • (A.1 * B.1) + X • (B.1 * B.1) - A.1 * (B.1 * B.1) := by
        rw [hBA]; simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, Matrix.mul_assoc]
      _ = (Z - X * Y) • B.1 + Y • (A.1 * B.1) + X • (Y • B.1 - 1) - A.1 * (Y • B.1 - 1) := by
        rw [hB2]
      _ = -X • 1 + A.1 + Z • B.1 := by
        simp only [mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul]
        module
  have hABA : (A.1 * B.1) * A.1 = -Y • 1 + Z • A.1 + B.1 := by
    calc (A.1 * B.1) * A.1 = A.1 * (B.1 * A.1) := by rw [Matrix.mul_assoc]
      _ = (Z - X * Y) • A.1 + Y • (A.1 * A.1) + X • (A.1 * B.1) - A.1 * (A.1 * B.1) := by
        rw [hBA]; simp only [mul_sub, mul_add, mul_smul_comm, mul_one]
      _ = (Z - X * Y) • A.1 + Y • (X • A.1 - 1) + X • (A.1 * B.1) -
          (X • (A.1 * B.1) - B.1) := by rw [hA2, hAAB]
      _ = -Y • 1 + Z • A.1 + B.1 := by
        simp only [smul_sub, smul_smul]
        module
  have hABB : (A.1 * B.1) * B.1 = Y • (A.1 * B.1) - A.1 := by
    rw [Matrix.mul_assoc, hB2, mul_sub, mul_smul_comm, mul_one]
  fin_cases i <;> fin_cases j <;>
    simp [basisVec, basisMulCoeff, Fin.sum_univ_four, hA2, hB2, hAB2, hBA, hAAB, hBAB, hABA, hABB,
      sub_eq_add_neg, add_assoc] <;> module

private lemma basisVec_trace_mul {R : Type*} [CommRing R] (A B : SL(2, R)) (i j : Fin 4) :
    (basisVec A B i * basisVec A B j).trace =
      gramMat A.1.trace B.1.trace (A * B).1.trace i j := by
  rw [basisVec_mul]
  simp only [Fin.sum_univ_four, basisVec]
  have ht0 : (1 : M2 R).trace = 2 := by simp [trace_one]
  have ht3 : (A.1 * B.1).trace = (A * B).1.trace := rfl
  fin_cases i <;> fin_cases j <;>
    simp [basisMulCoeff, gramMat, ht0, ht3]
  all_goals ring

private lemma basisVec_linearIndependent {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A B : SL(2, ZMod p)}
    (hsol : A.1.trace ^ 2 + B.1.trace ^ 2 + (A * B).1.trace ^ 2 -
      A.1.trace * B.1.trace * (A * B).1.trace = 0) :
    LinearIndependent (ZMod p) (basisVec A B) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set G := gramMat A.1.trace B.1.trace (A * B).1.trace
  have hGmul : G *ᵥ c = 0 := by
    ext i
    have htr := congrArg (fun M : M2 (ZMod p) ↦ (basisVec A B i * M).trace) hc
    rw [mul_zero, trace_zero, Finset.mul_sum] at htr
    simp only [mul_smul_comm, trace_sum, trace_smul, smul_eq_mul, basisVec_trace_mul] at htr
    simpa [G, Matrix.mulVec, dotProduct, mul_comm] using htr
  have hGdet : G.det ≠ 0 := by
    rw [gramMat_det, hsol, zero_sub]
    intro hd
    rw [neg_eq_zero, show (-4 : ZMod p) ^ 2 = 4 * 4 by ring] at hd
    exact mul_ne_zero (zmod_four_ne_zero hp2) (zmod_four_ne_zero hp2) hd
  have hc0 := congrArg (G⁻¹ *ᵥ ·) hGmul
  rw [mulVec_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hGdet.isUnit, one_mulVec] at hc0
  exact funext_iff.mp hc0

private lemma fiber_algHom {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {A B A' B' : SL(2, ZMod p)}
    (hsol : A.1.trace ^ 2 + B.1.trace ^ 2 + (A * B).1.trace ^ 2 -
      A.1.trace * B.1.trace * (A * B).1.trace = 0)
    (hX : A'.1.trace = A.1.trace) (hY : B'.1.trace = B.1.trace)
    (hZ : (A' * B').1.trace = (A * B).1.trace) :
    ∃ Φ : M2 (ZMod p) →ₐ[ZMod p] M2 (ZMod p),
      Function.Injective Φ ∧ Φ A.1 = A'.1 ∧ Φ B.1 = B'.1 := by
  have hli : LinearIndependent (ZMod p) (basisVec A B) := basisVec_linearIndependent hp2 hsol
  have hli' : LinearIndependent (ZMod p) (basisVec A' B') :=
    basisVec_linearIndependent hp2 (by rwa [hX, hY, hZ])
  have hcard : Fintype.card (Fin 4) = Module.finrank (ZMod p) (M2 (ZMod p)) := by
    rw [Module.finrank_matrix, Fintype.card_fin]
    norm_num
  let b : Module.Basis (Fin 4) (ZMod p) (M2 (ZMod p)) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb_eq : ∀ i, b i = basisVec A B i := fun i ↦ by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  let φ : M2 (ZMod p) →ₗ[ZMod p] M2 (ZMod p) := b.constr (ZMod p) (basisVec A' B')
  have hφ_apply : ∀ i, φ (basisVec A B i) = basisVec A' B' i := fun i ↦ by
    rw [← hb_eq i, b.constr_basis]
  have hφ_one : φ 1 = 1 := hφ_apply 0
  have hφ_mul_basis : ∀ i j : Fin 4, φ (b i * b j) = φ (b i) * φ (b j) := fun i j ↦ by
    rw [hb_eq i, hb_eq j, basisVec_mul, map_sum]
    simp_rw [map_smul, hφ_apply]
    rw [basisVec_mul, hX, hY, hZ]
  have hφ_mul : ∀ M N : M2 (ZMod p), φ (M * N) = φ M * φ N := fun M N ↦ by
    let L₁ : M2 (ZMod p) →ₗ[ZMod p] M2 (ZMod p) :=
      { toFun := fun M ↦ φ (M * N)
        map_add' := fun x y ↦ by rw [add_mul, map_add]
        map_smul' := fun r x ↦ by simp }
    let R₁ : M2 (ZMod p) →ₗ[ZMod p] M2 (ZMod p) :=
      { toFun := fun M ↦ φ M * φ N
        map_add' := fun x y ↦ by rw [map_add, add_mul]
        map_smul' := fun r x ↦ by simp }
    change L₁ M = R₁ M
    suffices h : L₁ = R₁ from congrArg (· M) h
    refine b.ext fun i ↦ ?_
    let L₂ : M2 (ZMod p) →ₗ[ZMod p] M2 (ZMod p) :=
      { toFun := fun N ↦ φ (b i * N)
        map_add' := fun x y ↦ by rw [mul_add, map_add]
        map_smul' := fun r x ↦ by simp }
    let R₂ : M2 (ZMod p) →ₗ[ZMod p] M2 (ZMod p) :=
      { toFun := fun N ↦ φ (b i) * φ N
        map_add' := fun x y ↦ by rw [map_add, mul_add]
        map_smul' := fun r x ↦ by simp }
    change L₂ N = R₂ N
    suffices h2 : L₂ = R₂ from congrArg (· N) h2
    exact b.ext (hφ_mul_basis i)
  let Φ : M2 (ZMod p) →ₐ[ZMod p] M2 (ZMod p) :=
    { toFun := φ
      map_one' := hφ_one
      map_mul' := hφ_mul
      map_zero' := map_zero φ
      map_add' := map_add φ
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hφ_one] }
  refine ⟨Φ, ?_, hφ_apply 1, hφ_apply 2⟩
  intro x y hxy
  have hsub : φ (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hxy
  have hzero : x - y = 0 := by
    rw [← b.sum_repr (x - y), map_sum] at hsub
    simp_rw [map_smul, hb_eq, hφ_apply] at hsub
    have hcoeff := (Fintype.linearIndependent_iff.mp hli') _ hsub
    rw [← b.sum_repr (x - y)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hcoeff i, zero_smul]
  exact sub_eq_zero.mp hzero

private lemma skolem_noether_mat2 {K : Type*} [Field K] (Φ : M2 K →ₐ[K] M2 K)
    (hinj : Function.Injective Φ) :
    ∃ P : M2 K, P.det ≠ 0 ∧ ∀ M : M2 K, Φ M * P = P * M := by
  classical
  have mulVec_e0 : ∀ (M : M2 K) i, (M *ᵥ ![1, 0]) i = M i 0 := fun M i ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have mulVec_e1 : ∀ (M : M2 K) i, (M *ᵥ ![0, 1]) i = M i 1 := fun M i ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let E00 : M2 K := mat2 1 0 0 0
  let E01 : M2 K := mat2 0 1 0 0
  let E10 : M2 K := mat2 0 0 1 0
  let E11 : M2 K := mat2 0 0 0 1
  have hQ11_ne : Φ E11 ≠ 0 := fun h ↦ by
    have heq := hinj (h.trans (map_zero Φ).symm)
    have e11 := congrFun (congrFun heq 1) 1
    simp [E11, mat2] at e11
  let w : Fin 2 → K := if Φ E11 *ᵥ ![1, 0] ≠ 0 then ![1, 0] else ![0, 1]
  have hw : Φ E11 *ᵥ w ≠ 0 := by
    dsimp only [w]; split_ifs with h0
    · exact h0
    · intro h1
      have hm : Φ E11 = 0 := by
        ext i j; fin_cases j
        · exact (mulVec_e0 (Φ E11) i).symm.trans (by rw [not_not.mp h0, Pi.zero_apply]; rfl)
        · exact (mulVec_e1 (Φ E11) i).symm.trans (by rw [h1, Pi.zero_apply]; rfl)
      exact hQ11_ne hm
  set v2 : Fin 2 → K := Φ E11 *ᵥ w
  set v1 : Fin 2 → K := Φ E01 *ᵥ v2
  have hv2_ne : v2 ≠ 0 := hw
  have hE11_11 : E11 * E11 = E11 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E11, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hE00_01 : E00 * E01 = E01 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, mat2, Matrix.mul_apply]
  have hE00_11 : E00 * E11 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E00, E11, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hE01_01 : E01 * E01 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E01, mat2, Matrix.mul_apply]
  have hE10_01 : E10 * E01 = E11 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E10, E01, E11, mat2, Matrix.mul_apply]
  have hE10_11 : E10 * E11 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E10, E11, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  have hE11_01 : E11 * E01 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E11, E01, mat2, Matrix.mul_apply]
  have hv1_00 : Φ E00 *ᵥ v1 = v1 := by
    rw [show v1 = Φ E01 *ᵥ v2 from rfl, Matrix.mulVec_mulVec, ← map_mul, hE00_01]
  have hv2_00 : Φ E00 *ᵥ v2 = 0 := by
    rw [show v2 = Φ E11 *ᵥ w from rfl, Matrix.mulVec_mulVec, ← map_mul, hE00_11, map_zero,
      zero_mulVec]
  have hv1_01 : Φ E01 *ᵥ v1 = 0 := by
    rw [show v1 = Φ E01 *ᵥ v2 from rfl, Matrix.mulVec_mulVec, ← map_mul, hE01_01, map_zero,
      zero_mulVec]
  have hv1_10 : Φ E10 *ᵥ v1 = v2 := by
    rw [show v1 = Φ E01 *ᵥ v2 from rfl, Matrix.mulVec_mulVec, ← map_mul, hE10_01,
      show v2 = Φ E11 *ᵥ w from rfl, Matrix.mulVec_mulVec, ← map_mul, hE11_11]
  have hv2_10 : Φ E10 *ᵥ v2 = 0 := by
    rw [show v2 = Φ E11 *ᵥ w from rfl, Matrix.mulVec_mulVec, ← map_mul, hE10_11, map_zero,
      zero_mulVec]
  have hv1_11 : Φ E11 *ᵥ v1 = 0 := by
    rw [show v1 = Φ E01 *ᵥ v2 from rfl, Matrix.mulVec_mulVec, ← map_mul, hE11_01, map_zero,
      zero_mulVec]
  have hv2_11 : Φ E11 *ᵥ v2 = v2 := by
    rw [show v2 = Φ E11 *ᵥ w from rfl, Matrix.mulVec_mulVec, ← map_mul, hE11_11]
  let P : M2 K := mat2 (v1 0) (v2 0) (v1 1) (v2 1)
  have hP0 : P *ᵥ ![1, 0] = v1 := by
    ext i; rw [mulVec_e0]; fin_cases i <;> simp [P, mat2]
  have hP1 : P *ᵥ ![0, 1] = v2 := by
    ext i; rw [mulVec_e1]; fin_cases i <;> simp [P, mat2]
  have hdet : P.det ≠ 0 := by
    intro hd
    rw [Matrix.det_fin_two] at hd
    simp only [P, mat2, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero] at hd
    have hrel0 : v2 1 • v1 - v1 1 • v2 = 0 := by
      ext i; fin_cases i
      · simp [smul_eq_mul]; linear_combination hd
      · simp [smul_eq_mul]; ring
    have hrel1 : v2 0 • v1 - v1 0 • v2 = 0 := by
      ext i; fin_cases i
      · simp [smul_eq_mul]; ring
      · simp [smul_eq_mul]; linear_combination -hd
    have hv1_kill0 : v2 1 • v1 = 0 := by
      have h := congrArg (Φ E00 *ᵥ ·) hrel0
      simpa [mulVec_sub, mulVec_smul, hv1_00, hv2_00] using h
    have hv1_kill1 : v2 0 • v1 = 0 := by
      have h := congrArg (Φ E00 *ᵥ ·) hrel1
      simpa [mulVec_sub, mulVec_smul, hv1_00, hv2_00] using h
    have hv1_zero : v1 = 0 := by
      by_cases h0 : v2 0 = 0
      · have h1 : v2 1 ≠ 0 := fun h1 ↦ hv2_ne (by ext i; fin_cases i <;> assumption)
        exact (smul_eq_zero.mp hv1_kill0).resolve_left h1
      · exact (smul_eq_zero.mp hv1_kill1).resolve_left h0
    have hv2_zero : v2 = 0 := by rw [← hv1_10, hv1_zero, mulVec_zero]
    exact hv2_ne hv2_zero
  have eq_of_mulVec_basis : ∀ A B : M2 K,
      A *ᵥ ![1, 0] = B *ᵥ ![1, 0] → A *ᵥ ![0, 1] = B *ᵥ ![0, 1] → A = B := by
    intro A B h0 h1; ext i j; fin_cases j
    · exact (mulVec_e0 A i).symm.trans ((congrFun h0 i).trans (mulVec_e0 B i))
    · exact (mulVec_e1 A i).symm.trans ((congrFun h1 i).trans (mulVec_e1 B i))
  have hE00_0 : E00 *ᵥ ![1, 0] = ![1, 0] := by
    ext i; rw [mulVec_e0]; fin_cases i <;> simp [E00, mat2]
  have hE00_1 : E00 *ᵥ ![0, 1] = 0 := by ext i; rw [mulVec_e1]; fin_cases i <;> simp [E00, mat2]
  have hE01_0 : E01 *ᵥ ![1, 0] = 0 := by ext i; rw [mulVec_e0]; fin_cases i <;> simp [E01, mat2]
  have hE01_1 : E01 *ᵥ ![0, 1] = ![1, 0] := by
    ext i; rw [mulVec_e1]; fin_cases i <;> simp [E01, mat2]
  have hE10_0 : E10 *ᵥ ![1, 0] = ![0, 1] := by
    ext i; rw [mulVec_e0]; fin_cases i <;> simp [E10, mat2]
  have hE10_1 : E10 *ᵥ ![0, 1] = 0 := by ext i; rw [mulVec_e1]; fin_cases i <;> simp [E10, mat2]
  have hE11_0 : E11 *ᵥ ![1, 0] = 0 := by ext i; rw [mulVec_e0]; fin_cases i <;> simp [E11, mat2]
  have hE11_1 : E11 *ᵥ ![0, 1] = ![0, 1] := by
    ext i; rw [mulVec_e1]; fin_cases i <;> simp [E11, mat2]
  have hbasis_00 : Φ E00 * P = P * E00 := eq_of_mulVec_basis _ _
    (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP0, hE00_0, hP0, hv1_00])
    (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP1, hE00_1, mulVec_zero, hv2_00])
  have hbasis_01 : Φ E01 * P = P * E01 := eq_of_mulVec_basis _ _
    (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP0, hE01_0, mulVec_zero, hv1_01])
    (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP1, hE01_1, hP0])
  have hbasis_10 : Φ E10 * P = P * E10 := eq_of_mulVec_basis _ _
    (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP0, hE10_0, hP1, hv1_10])
    (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP1, hE10_1, mulVec_zero, hv2_10])
  have hbasis_11 : Φ E11 * P = P * E11 := eq_of_mulVec_basis _ _
    (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP0, hE11_0, mulVec_zero, hv1_11])
    (by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP1, hE11_1, hP1, hv2_11])
  refine ⟨P, hdet, fun M ↦ ?_⟩
  have hM : M = M 0 0 • E00 + M 0 1 • E01 + M 1 0 • E10 + M 1 1 • E11 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, E10, E11, mat2]
  rw [hM]
  simp only [map_add, map_smul, add_mul, smul_mul_assoc, mul_add, mul_smul_comm]
  rw [hbasis_00, hbasis_01, hbasis_10, hbasis_11]

private lemma centralizer_markoffC0 {p : ℕ} [Fact p.Prime] {P : M2 (ZMod p)} (hdet : P.det ≠ 0)
    (hcomm : P * (markoffC0 p).1 = (markoffC0 p).1 * P) :
    ∃ t : ZMod p, P = P 0 0 • (markoffU p t).1 ∧ P 0 0 ≠ 0 := by
  have h10 : P 1 0 = 0 := by
    have e00 := congrFun (congrFun hcomm 0) 0
    simp only [markoffC0, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, mul_neg, mul_one, mul_zero, add_zero, neg_mul] at e00
    exact sub_eq_zero.mp (by linear_combination -e00)
  have hdiag : P 1 1 = P 0 0 := by
    have e01 := congrFun (congrFun hcomm 0) 1
    simp only [markoffC0, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_neg, neg_mul] at e01
    linear_combination -e01
  have hp00 : P 0 0 ≠ 0 := fun h0 ↦ hdet <| by
    rw [Matrix.det_fin_two, h0, h10, zero_mul, mul_zero, sub_zero]
  refine ⟨P 0 1 / P 0 0, ?_, hp00⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [markoffU, mat2, h10, hdiag, mul_div_cancel₀ _ hp00]

private lemma shiftF_transitive_of_piF_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {w w' : commFiber p} (hpi : piF w' = piF w) :
    ∃ t : ZMod p, shiftF t w = w' := by
  have hsol : w.1.1.1.trace ^ 2 + w.1.2.1.trace ^ 2 + (w.1.1 * w.1.2).1.trace ^ 2 -
      w.1.1.1.trace * w.1.2.1.trace * (w.1.1 * w.1.2).1.trace = 0 := by
    have htr := sl2_trace_comm w.1.1 w.1.2
    rw [w.2] at htr
    have hC : (markoffC0 p).1.trace = -2 := by
      simp [markoffC0, mat2, Matrix.trace_fin_two]; ring
    rw [hC] at htr
    linear_combination -htr
  have hX : w'.1.1.1.trace = w.1.1.1.trace := congrFun (congrArg Subtype.val hpi) 0
  have hY : w'.1.2.1.trace = w.1.2.1.trace := congrFun (congrArg Subtype.val hpi) 1
  have hZ : (w'.1.1 * w'.1.2).1.trace = (w.1.1 * w.1.2).1.trace :=
    congrFun (congrArg Subtype.val hpi) 2
  obtain ⟨Φ, hinj, hA, hB⟩ := fiber_algHom hp2 hsol hX hY hZ
  obtain ⟨P, hdet, hΦ⟩ := skolem_noether_mat2 Φ hinj
  have hA' : w'.1.1.1 * P = P * w.1.1.1 := by rw [← hA]; exact hΦ w.1.1.1
  have hB' : w'.1.2.1 * P = P * w.1.2.1 := by rw [← hB]; exact hΦ w.1.2.1
  have hAi' : (w'.1.1⁻¹).1 * P = P * (w.1.1⁻¹).1 := by
    calc (w'.1.1⁻¹).1 * P = (w'.1.1⁻¹).1 * (P * w.1.1.1) * (w.1.1⁻¹).1 := by
          rw [Matrix.mul_assoc ((w'.1.1⁻¹).1), Matrix.mul_assoc P, sl_coe_mul_inv, mul_one]
      _ = ((w'.1.1⁻¹).1 * (w'.1.1.1 * P)) * (w.1.1⁻¹).1 := by rw [hA']
      _ = P * (w.1.1⁻¹).1 := by
          rw [← Matrix.mul_assoc (w'.1.1⁻¹).1, sl_coe_inv_mul, one_mul]
  have hBi' : (w'.1.2⁻¹).1 * P = P * (w.1.2⁻¹).1 := by
    calc (w'.1.2⁻¹).1 * P = (w'.1.2⁻¹).1 * (P * w.1.2.1) * (w.1.2⁻¹).1 := by
          rw [Matrix.mul_assoc ((w'.1.2⁻¹).1), Matrix.mul_assoc P, sl_coe_mul_inv, mul_one]
      _ = ((w'.1.2⁻¹).1 * (w'.1.2.1 * P)) * (w.1.2⁻¹).1 := by rw [hB']
      _ = P * (w.1.2⁻¹).1 := by
          rw [← Matrix.mul_assoc (w'.1.2⁻¹).1, sl_coe_inv_mul, one_mul]
  have hC0 : (markoffC0 p).1 * P = P * (markoffC0 p).1 := by
    calc (markoffC0 p).1 * P = (w'.1.1 * w'.1.2 * w'.1.1⁻¹ * w'.1.2⁻¹).1 * P := by rw [w'.2]
      _ = w'.1.1.1 * w'.1.2.1 * (w'.1.1⁻¹).1 * ((w'.1.2⁻¹).1 * P) := by
          change w'.1.1.1 * w'.1.2.1 * (w'.1.1⁻¹).1 * (w'.1.2⁻¹).1 * P = _; simp [Matrix.mul_assoc]
      _ = w'.1.1.1 * w'.1.2.1 * ((w'.1.1⁻¹).1 * P) * (w.1.2⁻¹).1 := by
          rw [hBi']; simp only [Matrix.mul_assoc]
      _ = w'.1.1.1 * (w'.1.2.1 * P) * (w.1.1⁻¹).1 * (w.1.2⁻¹).1 := by
          rw [hAi']; simp only [Matrix.mul_assoc]
      _ = (w'.1.1.1 * P) * w.1.2.1 * (w.1.1⁻¹).1 * (w.1.2⁻¹).1 := by
          rw [hB']; simp only [Matrix.mul_assoc]
      _ = P * (w.1.1 * w.1.2 * w.1.1⁻¹ * w.1.2⁻¹).1 := by
          rw [hA']; change _ = P * (w.1.1.1 * w.1.2.1 * (w.1.1⁻¹).1 * (w.1.2⁻¹).1)
          simp only [Matrix.mul_assoc]
      _ = P * (markoffC0 p).1 := by rw [w.2]
  obtain ⟨t, hP_eq, hc0⟩ := centralizer_markoffC0 hdet hC0.symm
  have hconj_eq : ∀ {M M' : SL(2, ZMod p)},
      M'.1 * P = P * M.1 → (markoffU p (-t))⁻¹ * M * markoffU p (-t) = M' := by
    intro M M' hM
    have hmul : P 0 0 • (M'.1 * (markoffU p t).1) = P 0 0 • ((markoffU p t).1 * M.1) := by
      have hM' := hM
      rw [hP_eq] at hM'
      simpa only [mul_smul_comm, smul_mul_assoc] using hM'
    have hmul' := smul_right_injective (M2 (ZMod p)) hc0 hmul
    apply Subtype.ext
    change (((markoffU p (-t))⁻¹).1 * M.1 * (markoffU p (-t)).1) = M'.1
    rw [markoffU_inv, neg_neg, ← hmul', Matrix.mul_assoc, ← markoffU_inv, sl_coe_mul_inv, mul_one]
  exact ⟨-t, Subtype.ext (Prod.ext (hconj_eq hA') (hconj_eq hB'))⟩

private lemma shiftF_injective_t {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (w : commFiber p) :
    Function.Injective (fun t : ZMod p ↦ shiftF t w) := by
  intro t₁ t₂ h
  have h1 := congrArg (shiftF (-t₂)) h
  rw [← shiftF_add, ← shiftF_add, neg_add_cancel, shiftF_zero] at h1
  have hB : (markoffU p (-t₂ + t₁))⁻¹ * w.1.2 * markoffU p (-t₂ + t₁) = w.1.2 :=
    congrArg (fun u : commFiber p ↦ u.1.2) h1
  have ht : -t₂ + t₁ = 0 := eq_zero_of_conj_eq_self hp2 w.2 hB
  linear_combination ht

private lemma conjSL2_det {K : Type*} [Field K] {Q : M2 K} (hdet : Q.det ≠ 0) (M : SL(2, K)) :
    (Q⁻¹ * M.1 * Q).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, M.det_coe, mul_one,
    Ring.inverse_eq_inv', inv_mul_cancel₀ hdet]

private noncomputable def conjSL2Hom {K : Type*} [Field K] {Q : M2 K} (hdet : Q.det ≠ 0) :
    SL(2, K) →* SL(2, K) where
  toFun M := ⟨Q⁻¹ * M.1 * Q, conjSL2_det hdet M⟩
  map_one' := by
    apply Subtype.ext
    change Q⁻¹ * (1 : M2 K) * Q = 1
    rw [mul_one, Matrix.nonsing_inv_mul Q hdet.isUnit]
  map_mul' M₁ M₂ := by
    apply Subtype.ext
    change Q⁻¹ * (M₁.1 * M₂.1) * Q = (Q⁻¹ * M₁.1 * Q) * (Q⁻¹ * M₂.1 * Q)
    calc Q⁻¹ * (M₁.1 * M₂.1) * Q
        = Q⁻¹ * (M₁.1 * 1 * M₂.1) * Q := by rw [mul_one]
      _ = Q⁻¹ * (M₁.1 * (Q * Q⁻¹) * M₂.1) * Q := by rw [Matrix.mul_nonsing_inv Q hdet.isUnit]
      _ = (Q⁻¹ * M₁.1 * Q) * (Q⁻¹ * M₂.1 * Q) := by simp only [Matrix.mul_assoc]

private lemma conjSL2Hom_trace {K : Type*} [Field K] {Q : M2 K} (hdet : Q.det ≠ 0)
    (M : SL(2, K)) : (conjSL2Hom hdet M).1.trace = M.1.trace := by
  change (Q⁻¹ * M.1 * Q).trace = M.1.trace
  rw [trace_mul_cycle, Matrix.mul_nonsing_inv Q hdet.isUnit, one_mul]

private lemma piF_surjective {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : MarkoffV p) :
    ∃ w : commFiber p, piF w = x := by
  set X : ZMod p := x.1 0
  set Y : ZMod p := x.1 1
  set Z : ZMod p := x.1 2
  have hx : X ^ 2 + Y ^ 2 + Z ^ 2 - X * Y * Z = 0 := by
    have h0 := mem_genMarkoffSet_iff.mp x.2.1
    linear_combination h0
  have hx_ne : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0 := by
    by_contra! h
    apply x.2.2
    ext i; fin_cases i <;> simp [X, Y, Z, h]
  let A₀ : SL(2, ZMod p) := ⟨mat2 X (-1) 1 0, by simp [mat2, Matrix.det_fin_two]⟩
  have hA₀_tr : A₀.1.trace = X := by simp [A₀, mat2, Matrix.trace_fin_two]
  let B0mat (a b : ZMod p) : M2 (ZMod p) := mat2 a b (X * a + b - Z) (Y - a)
  have hdet_id : ∀ a b : ZMod p,
      4 * (1 - (B0mat a b).det) =
        (2 * a + X * b - Y) ^ 2 -
          ((X ^ 2 - 4) * b ^ 2 + (4 * Z - 2 * X * Y) * b + (Y ^ 2 - 4)) := by
    intro a b
    simp only [B0mat, mat2, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    ring
  have hex_ab : ∃ a b : ZMod p, (B0mat a b).det = 1 := by
    have h4ne : (4 : ZMod p) ≠ 0 := zmod_four_ne_zero hp2
    have h2ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero hp2
    by_cases hX4 : X ^ 2 = 4
    · have hquad : (4 * Z - 2 * X * Y) ^ 2 = -64 := by
        have hid : (4 * Z - 2 * X * Y) ^ 2 + 64 =
            16 * (X ^ 2 + Y ^ 2 + Z ^ 2 - X * Y * Z) + 4 * (X ^ 2 - 4) * (Y ^ 2 - 4) := by ring
        rw [hx, hX4] at hid
        linear_combination hid
      have hlin_ne : 4 * Z - 2 * X * Y ≠ 0 := by
        intro h0
        rw [h0, zero_pow two_ne_zero, eq_comm, neg_eq_zero,
          show (64 : ZMod p) = 4 * (4 * 4) by norm_num] at hquad
        exact mul_ne_zero h4ne (mul_ne_zero h4ne h4ne) hquad
      set b : ZMod p := (1 - (Y ^ 2 - 4)) / (4 * Z - 2 * X * Y)
      set a : ZMod p := (Y - X * b + 1) / 2
      refine ⟨a, b, ?_⟩
      apply (sub_eq_zero.mp · |>.symm)
      apply mul_left_cancel₀ h4ne
      rw [mul_zero, hdet_id]
      have ha2 : 2 * a + X * b - Y = 1 := by dsimp [a]; field_simp [h2ne]; ring
      have hb_lin : (4 * Z - 2 * X * Y) * b = 1 - (Y ^ 2 - 4) :=
        mul_div_cancel₀ _ hlin_ne
      rw [ha2, hX4, sub_self, zero_mul, zero_add, hb_lin]
      ring
    · have hX4_sub : X ^ 2 - 4 ≠ 0 := sub_ne_zero.mpr hX4
      have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp2
      set n : ℕ := (p + 1) / 2
      have hn_lt : n ≤ p := by omega
      let f : Fin n → ZMod p := fun i ↦ (X ^ 2 - 4) * ((i : ℕ) : ZMod p) ^ 2
      let g : Fin n → ZMod p := fun i ↦ ((i : ℕ) : ZMod p) ^ 2 + 16
      have hval_inj : ∀ i j : Fin n,
          ((i : ℕ) : ZMod p) ^ 2 = ((j : ℕ) : ZMod p) ^ 2 → i = j := by
        intro i j hij
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hij with h | h
        · apply Fin.ext
          have hi := congrArg ZMod.val h
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hi
          exact hi
        · have hsum0 : ((i.1 + j.1 : ℕ) : ZMod p) = 0 := by
            push_cast; linear_combination h
          have hdvd : p ∣ i.1 + j.1 := (ZMod.natCast_eq_zero_iff (i.1 + j.1) p).mp hsum0
          have hlt_p : i.1 + j.1 < p := by omega
          have hz : i.1 + j.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt_p
          exact Fin.ext (by omega)
      have hf_inj : Function.Injective f := fun i j hij ↦
        hval_inj i j (mul_left_cancel₀ hX4_sub hij)
      have hg_inj : Function.Injective g := fun i j hij ↦
        hval_inj i j (by linear_combination hij)
      set S₁ : Finset (ZMod p) := Finset.univ.image f
      set S₂ : Finset (ZMod p) := Finset.univ.image g
      have hS₁ : S₁.card = n := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      have hS₂ : S₂.card = n := by rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
      have hnd : ¬ Disjoint S₁ S₂ := by
        intro hdisj
        have hle := Finset.card_le_univ (S₁ ∪ S₂)
        rw [Finset.card_union_of_disjoint hdisj, hS₁, hS₂, ZMod.card] at hle
        omega
      obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnd
      obtain ⟨ci, -, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨wi, -, hwg⟩ := Finset.mem_image.mp hz2
      set c : ZMod p := ((ci : ℕ) : ZMod p)
      set w : ZMod p := ((wi : ℕ) : ZMod p)
      have hcw : (X ^ 2 - 4) * c ^ 2 = w ^ 2 + 16 := hwg.symm
      set b : ZMod p := (w - (2 * Z - X * Y)) / (X ^ 2 - 4)
      set a : ZMod p := (Y - X * b + c) / 2
      refine ⟨a, b, ?_⟩
      apply (sub_eq_zero.mp · |>.symm)
      apply mul_left_cancel₀ (mul_ne_zero hX4_sub h4ne)
      rw [mul_zero, mul_assoc, hdet_id]
      have ha2 : 2 * a + X * b - Y = c := by dsimp [a]; field_simp [h2ne]; ring
      have hb_lin : (X ^ 2 - 4) * b + (2 * Z - X * Y) = w := by
        dsimp [b]; rw [mul_div_cancel₀ _ hX4_sub]; ring
      have hid : (X ^ 2 - 4) * (c ^ 2 - ((X ^ 2 - 4) * b ^ 2 + (4 * Z - 2 * X * Y) * b +
          (Y ^ 2 - 4))) =
          (X ^ 2 - 4) * c ^ 2 - (((X ^ 2 - 4) * b + (2 * Z - X * Y)) ^ 2 + 16) +
            4 * (X ^ 2 + Y ^ 2 + Z ^ 2 - X * Y * Z) := by ring
      rw [ha2, hid, hb_lin, hcw, hx, sub_self, mul_zero, add_zero]
  obtain ⟨a, b, hbdet⟩ := hex_ab
  let B₀ : SL(2, ZMod p) := ⟨B0mat a b, hbdet⟩
  have hB₀_tr : B₀.1.trace = Y := by
    simp [B₀, B0mat, mat2, Matrix.trace_fin_two]
  have hAB₀_tr : (A₀ * B₀).1.trace = Z := by
    change (A₀.1 * B₀.1).trace = Z
    rw [Matrix.trace_fin_two]
    simp only [A₀, B₀, B0mat, mat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  set K₀ : SL(2, ZMod p) := A₀ * B₀ * A₀⁻¹ * B₀⁻¹
  have hK₀_tr : K₀.1.trace = -2 := by
    rw [sl2_trace_comm A₀ B₀, hA₀_tr, hB₀_tr, hAB₀_tr, hx, zero_sub]
  set N : M2 (ZMod p) := K₀.1 + 1
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hKneg : K₀.1 = -1 := eq_neg_of_add_eq_zero_left hN0
    have hmul_rev : B₀.1 * A₀.1 + A₀.1 * B₀.1 = 0 := by
      have h1 : K₀.1 * (B₀.1 * A₀.1) = (-1 : M2 (ZMod p)) * (B₀.1 * A₀.1) :=
        congrArg (· * (B₀.1 * A₀.1)) hKneg
      have hL : K₀.1 * (B₀.1 * A₀.1) = A₀.1 * B₀.1 := by
        have hgp : K₀ * (B₀ * A₀) = A₀ * B₀ := by
          dsimp only [K₀]
          calc A₀ * B₀ * A₀⁻¹ * B₀⁻¹ * (B₀ * A₀)
              = A₀ * B₀ * A₀⁻¹ * (B₀⁻¹ * B₀ * A₀) := by simp only [mul_assoc]
            _ = A₀ * B₀ * A₀⁻¹ * A₀ := by rw [inv_mul_cancel, one_mul]
            _ = A₀ * B₀ * (A₀⁻¹ * A₀) := by simp only [mul_assoc]
            _ = A₀ * B₀ := by rw [inv_mul_cancel, mul_one]
        simpa [SpecialLinearGroup.coe_mul] using congrArg (fun M : SL(2, ZMod p) ↦ M.1) hgp
      rw [hL, neg_one_mul] at h1
      rw [h1, add_neg_cancel]
    have hcomb := mat2_mul_rev A₀.1 B₀.1
    have hAB₀_tr' : (A₀.1 * B₀.1).trace = Z := hAB₀_tr
    rw [hA₀_tr, hB₀_tr, hAB₀_tr'] at hcomb
    have hzero : (Z - X * Y) • (1 : M2 (ZMod p)) + Y • A₀.1 + X • B₀.1 = 0 := by
      calc (Z - X * Y) • (1 : M2 (ZMod p)) + Y • A₀.1 + X • B₀.1
          = B₀.1 * A₀.1 + A₀.1 * B₀.1 := by rw [hcomb, sub_add_cancel]
        _ = 0 := hmul_rev
    have hlin : (Z - X * Y) • basisVec A₀ B₀ 0 + Y • basisVec A₀ B₀ 1 +
        X • basisVec A₀ B₀ 2 + (0 : ZMod p) • basisVec A₀ B₀ 3 = 0 := by
      simpa only [basisVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul,
        add_zero] using hzero
    have hli := Fintype.linearIndependent_iff.mp
      (@basisVec_linearIndependent p _ hp2 A₀ B₀ (by rw [hA₀_tr, hB₀_tr, hAB₀_tr]; exact hx))
    have hcoeff : ∀ i : Fin 4,
        ![Z - X * Y, Y, X, 0] i = 0 := hli ![Z - X * Y, Y, X, 0] (by
      simpa [Fin.sum_univ_four] using hlin)
    have hY0 : Y = 0 := hcoeff 1
    have hX0 : X = 0 := hcoeff 2
    have hZ0 : Z = 0 := by
      have hc0 := hcoeff 0
      simp only [Matrix.cons_val_zero, hX0, hY0, mul_zero, sub_zero] at hc0
      exact hc0
    rcases hx_ne with h | h | h <;> contradiction
  have hNN : N * N = 0 := by
    have hK2 : K₀.1 * K₀.1 = (-2 : ZMod p) • K₀.1 - 1 := by
      have h := sl2_sq K₀; rwa [hK₀_tr] at h
    calc N * N = K₀.1 * K₀.1 + K₀.1 + K₀.1 + 1 := by
          dsimp [N]; simp only [add_mul, mul_add, mul_one, one_mul, add_assoc]
      _ = (-2 : ZMod p) • K₀.1 - 1 + K₀.1 + K₀.1 + 1 := by rw [hK2]
      _ = 0 := by
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.zero_apply]; ring
  have hoff_ne : N 0 1 ≠ 0 ∨ N 1 0 ≠ 0 := by
    by_contra h
    push Not at h
    have h00 : N 0 0 = 0 := by
      have e00 := congrFun (congrFun hNN 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h.1, h.2, mul_zero, add_zero,
        Matrix.zero_apply] at e00
      exact mul_self_eq_zero.mp e00
    have h11 : N 1 1 = 0 := by
      have e11 := congrFun (congrFun hNN 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h.1, h.2, mul_zero, zero_add,
        Matrix.zero_apply] at e11
      exact mul_self_eq_zero.mp e11
    apply hN_ne; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h.1, h.2, h11]
  have hQex : ∃ Q : M2 (ZMod p), Q.det ≠ 0 ∧ K₀.1 * Q = Q * (markoffC0 p).1 := by
    have from_NQ : ∀ Q : M2 (ZMod p), N * Q = Q * ((markoffC0 p).1 + 1) →
        K₀.1 * Q = Q * (markoffC0 p).1 := fun Q hNQ ↦ add_right_cancel (b := Q) (by
      simpa only [N, add_mul, mul_add, one_mul, mul_one] using hNQ)
    by_cases h01 : N 0 1 ≠ 0
    · refine ⟨mat2 (N 0 1) 0 (N 1 1) 1, by simpa [mat2, Matrix.det_fin_two] using h01,
        from_NQ _ ?_⟩
      ext i j; fin_cases i <;> fin_cases j
      · simpa [mat2, Matrix.mul_apply, Fin.sum_univ_two, markoffC0] using
          congrFun (congrFun hNN 0) 1
      · simp [mat2, Matrix.mul_apply, Fin.sum_univ_two, markoffC0]
      · simpa [mat2, Matrix.mul_apply, Fin.sum_univ_two, markoffC0] using
          congrFun (congrFun hNN 1) 1
      · simp [mat2, Matrix.mul_apply, markoffC0]
    · have h10 : N 1 0 ≠ 0 := hoff_ne.resolve_left h01
      refine ⟨mat2 (N 0 0) 1 (N 1 0) 0,
        by simpa [mat2, Matrix.det_fin_two, neg_eq_zero] using h10, from_NQ _ ?_⟩
      ext i j; fin_cases i <;> fin_cases j
      · simpa [mat2, Matrix.mul_apply, Fin.sum_univ_two, markoffC0] using
          congrFun (congrFun hNN 0) 0
      · simp [mat2, Matrix.mul_apply, Fin.sum_univ_two, markoffC0]
      · simpa [mat2, Matrix.mul_apply, Fin.sum_univ_two, markoffC0] using
          congrFun (congrFun hNN 1) 0
      · simp [mat2, Matrix.mul_apply, markoffC0]
  obtain ⟨Q, hQdet, hKQ⟩ := hQex
  let Φ := conjSL2Hom hQdet
  refine ⟨⟨(Φ A₀, Φ B₀), ?_⟩, ?_⟩
  · rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    apply Subtype.ext
    change Q⁻¹ * K₀.1 * Q = (markoffC0 p).1
    rw [Matrix.mul_assoc Q⁻¹, hKQ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQdet.isUnit,
      one_mul]
  · apply Subtype.ext; ext i; fin_cases i
    · exact (conjSL2Hom_trace hQdet A₀).trans hA₀_tr
    · exact (conjSL2Hom_trace hQdet B₀).trans hB₀_tr
    · change (Φ A₀ * Φ B₀).1.trace = Z
      rw [← map_mul]; exact (conjSL2Hom_trace hQdet (A₀ * B₀)).trans hAB₀_tr

private lemma sum_eq_zero_of_orbit_sum_zero {α R : Type*} [AddCommMonoid R]
    {f : α → α} (hf : Function.Injective f) (g : α → R) :
    ∀ n : ℕ, ∀ D : Finset α, D.card = n → (∀ x ∈ D, f x ∈ D) →
      (∀ y ∈ D, ∀ w : ℕ, 0 < w → (f^[w]) y = y → (∀ k, 0 < k → k < w → (f^[k]) y ≠ y) →
        ∑ i ∈ Finset.range w, g ((f^[i]) y) = 0) →
      ∑ x ∈ D, g x = 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hcard hD horb
    by_cases hne : D.Nonempty
    · obtain ⟨y, hy⟩ := hne
      have hiter_mem : ∀ k : ℕ, (f^[k]) y ∈ D := fun k ↦ by
        induction k with
        | zero => exact hy
        | succ k hk => rw [Function.iterate_succ_apply']; exact hD _ hk
      have hnot_inj : ¬ Function.Injective (fun i : Fin (n + 1) ↦ (⟨(f^[i.1]) y,
          hiter_mem i.1⟩ : D)) := by
        intro hinj
        have hle := Fintype.card_le_of_injective _ hinj
        rw [Fintype.card_fin, Fintype.card_coe, hcard] at hle
        omega
      obtain ⟨i, j, hij, hne_ij⟩ := Function.not_injective_iff.mp hnot_inj
      have heq_iter : (f^[i.1]) y = (f^[j.1]) y := congrArg Subtype.val hij
      have hex_per : ∃ w : ℕ, 0 < w ∧ (f^[w]) y = y := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hlt
        · refine ⟨j.1 - i.1, Nat.sub_pos_of_lt hlt, (hf.iterate i.1) ?_⟩
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq_iter]
        · refine ⟨i.1 - j.1, Nat.sub_pos_of_lt hlt, (hf.iterate j.1) ?_⟩
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq_iter.symm]
      let w : ℕ := Nat.find hex_per
      have hw_pos : 0 < w := (Nat.find_spec hex_per).1
      have hw_fix : (f^[w]) y = y := (Nat.find_spec hex_per).2
      have hw_min : ∀ k, 0 < k → k < w → (f^[k]) y ≠ y := fun k hkpos hklt h ↦
        Nat.find_min hex_per hklt ⟨hkpos, h⟩
      let O : Finset α := (Finset.range w).image (fun k ↦ (f^[k]) y)
      have hO_sub : O ⊆ D := fun z hz ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
        exact hiter_mem k
      have hO_nonempty : O.Nonempty :=
        ⟨y, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hw_pos, rfl⟩⟩
      have hO_inj : ∀ k₁ ∈ Finset.range w, ∀ k₂ ∈ Finset.range w,
          (f^[k₁]) y = (f^[k₂]) y → k₁ = k₂ := by
        intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_range] at hk₁ hk₂
        wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
        · exact (this k₂ hk₂ k₁ hk₁ heq.symm (le_of_not_ge hle)).symm
        by_contra hne_k
        have hpos : 0 < k₂ - k₁ := Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne_k)
        have hlt : k₂ - k₁ < w := by omega
        apply hw_min (k₂ - k₁) hpos hlt
        apply hf.iterate k₁
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hle, heq]
      have hO_sum : ∑ x ∈ O, g x = 0 := by
        rw [Finset.sum_image hO_inj]
        exact horb y hy w hw_pos hw_fix hw_min
      have hD'_closed : ∀ x ∈ D \ O, f x ∈ D \ O := by
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hD x hx.1, fun hfx ↦ hx.2 ?_⟩
        obtain ⟨k, hk, hfx_eq⟩ := Finset.mem_image.mp hfx
        rw [Finset.mem_range] at hk
        cases k with
        | zero =>
          simp only [Function.iterate_zero, id_eq] at hfx_eq
          have heq_prev : f x = f ((f^[w - 1]) y) := by
            rw [← Function.iterate_succ_apply' f (w - 1) y, Nat.succ_eq_add_one,
              Nat.sub_add_cancel hw_pos, hw_fix, hfx_eq]
          rw [hf heq_prev]
          exact Finset.mem_image.mpr ⟨w - 1, Finset.mem_range.mpr (by omega), rfl⟩
        | succ k =>
          rw [Function.iterate_succ_apply' f k y] at hfx_eq
          rw [← hf hfx_eq]
          exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      have hD'_lt : (D \ O).card < n := by
        have h1 := Finset.card_sdiff_add_card_eq_card hO_sub
        have h2 := Finset.Nonempty.card_pos hO_nonempty
        omega
      have hD'_sum : ∑ x ∈ D \ O, g x = 0 :=
        ih (D \ O).card hD'_lt (D \ O) rfl hD'_closed fun z hz w' hw'p hw'f hw'm ↦
          horb z (Finset.sdiff_subset hz) w' hw'p hw'f hw'm
      rw [← Finset.sdiff_union_of_subset hO_sub, Finset.sum_union disjoint_sdiff_self_left,
        hD'_sum, hO_sum, zero_add]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

private lemma chen_dvd_card_connectedComponent_markoff_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (C : (genMarkoffGraph (1 : ZMod p) (0 : ZMod p)).ConnectedComponent) :
    p ∣ PaperLib.SimpleGraph.ConnectedComponent.card C := by
  classical
  let D : Finset (MarkoffV p) := C.supp.toFinset
  have hD_card : D.card = PaperLib.SimpleGraph.ConnectedComponent.card C := by
    rw [PaperLib.SimpleGraph.ConnectedComponent.card_def, Nat.card_eq_fintype_card,
      Set.toFinset_card]
  suffices hsum_card : (D.card : ZMod p) = 0 by
    rw [← hD_card]
    exact (ZMod.natCast_eq_zero_iff D.card p).mp hsum_card
  let lift : MarkoffV p → commFiber p := fun x ↦ Classical.choose (piF_surjective hp2 x)
  have hlift : ∀ x : MarkoffV p, piF (lift x) = x :=
    fun x ↦ Classical.choose_spec (piF_surjective hp2 x)
  let delta : (commFiber p → commFiber p) → (MarkoffV p → MarkoffV p) → MarkoffV p → ZMod p :=
    fun φF φV x ↦
      if h : piF (φF (lift x)) = piF (lift (φV x)) then
        Classical.choose (shiftF_transitive_of_piF_eq hp2 h)
      else 0
  have hdelta_spec : ∀ {φF : commFiber p → commFiber p} {φV : MarkoffV p → MarkoffV p}
      (_ : ∀ w, piF (φF w) = φV (piF w)) (x : MarkoffV p),
      shiftF (delta φF φV x) (lift (φV x)) = φF (lift x) := by
    intro φF φV hpi x
    have hx : piF (φF (lift x)) = piF (lift (φV x)) := by rw [hpi, hlift, hlift]
    have hd : delta φF φV x = Classical.choose (shiftF_transitive_of_piF_eq hp2 hx) := by
      dsimp only [delta]
      split_ifs
      rfl
    rw [hd]
    exact Classical.choose_spec (shiftF_transitive_of_piF_eq hp2 hx)
  have hdelta_id : ∀ x : MarkoffV p, delta id id x = 0 := fun x ↦ by
    have hspec := hdelta_spec (φF := id) (φV := id) (fun _ ↦ rfl) x
    simp only [id_eq] at hspec
    exact shiftF_injective_t hp2 (lift x) (hspec.trans (shiftF_zero (lift x)).symm)
  have hdelta_shift1 : ∀ x : MarkoffV p, delta (shiftF 1) id x = 1 := fun x ↦ by
    have hspec := hdelta_spec (φF := shiftF 1) (φV := id) (fun w ↦ piF_shiftF 1 w) x
    rw [id_eq] at hspec
    exact shiftF_injective_t hp2 (lift x) hspec
  have hdelta_comp : ∀ {φF₁ φF₂ : commFiber p → commFiber p} {φV₁ φV₂ : MarkoffV p → MarkoffV p},
      (∀ w, piF (φF₁ w) = φV₁ (piF w)) → (∀ w, piF (φF₂ w) = φV₂ (piF w)) →
      (∀ t w, φF₁ (shiftF t w) = shiftF t (φF₁ w)) → ∀ x : MarkoffV p,
      delta (φF₁ ∘ φF₂) (φV₁ ∘ φV₂) x = delta φF₁ φV₁ (φV₂ x) + delta φF₂ φV₂ x := by
    intro φF₁ φF₂ φV₁ φV₂ hpi₁ hpi₂ hsh₁ x
    have hpi12 : ∀ w, piF ((φF₁ ∘ φF₂) w) = (φV₁ ∘ φV₂) (piF w) :=
      fun w ↦ by simp [hpi₁, hpi₂]
    have hlhs := hdelta_spec hpi12 x
    have hrhs : shiftF (delta φF₂ φV₂ x + delta φF₁ φV₁ (φV₂ x)) (lift ((φV₁ ∘ φV₂) x)) =
        (φF₁ ∘ φF₂) (lift x) := by
      simp only [Function.comp_apply, shiftF_add]
      rw [hdelta_spec hpi₁ (φV₂ x), ← hsh₁, hdelta_spec hpi₂ x]
    rw [add_comm]
    exact shiftF_injective_t hp2 (lift ((φV₁ ∘ φV₂) x)) (hlhs.trans hrhs.symm)
  let S : (commFiber p → commFiber p) → (MarkoffV p → MarkoffV p) → ZMod p :=
    fun φF φV ↦ ∑ x ∈ D, delta φF φV x
  have hD_mem : ∀ {x y : MarkoffV p},
      (genMarkoffGraph (1 : ZMod p) (0 : ZMod p)).Reachable x y → x ∈ D → y ∈ D := by
    intro x y hr hx
    rw [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
    exact hx ▸ SimpleGraph.ConnectedComponent.sound hr.symm
  have hS_comp : ∀ {φF₁ φF₂ : commFiber p → commFiber p} {φV₁ φV₂ : MarkoffV p → MarkoffV p},
      (∀ w, piF (φF₁ w) = φV₁ (piF w)) → (∀ w, piF (φF₂ w) = φV₂ (piF w)) →
      (∀ t w, φF₁ (shiftF t w) = shiftF t (φF₁ w)) →
      (∀ x ∈ D, φV₂ x ∈ D) → Function.Injective φV₂ →
      S (φF₁ ∘ φF₂) (φV₁ ∘ φV₂) = S φF₁ φV₁ + S φF₂ φV₂ := by
    intro φF₁ φF₂ φV₁ φV₂ hpi₁ hpi₂ hsh₁ hV₂_bij hV₂_inj
    dsimp only [S]
    simp_rw [hdelta_comp hpi₁ hpi₂ hsh₁]
    rw [Finset.sum_add_distrib]
    congr 1
    have himg : D.image φV₂ = D := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr hV₂_bij)
      (by rw [Finset.card_image_of_injective D hV₂_inj])
    conv_rhs => rw [← himg, Finset.sum_image (fun a _ b _ h ↦ hV₂_inj h)]
  have huV_inj : Function.Injective (@uV p) := fun x y h ↦ by
    have h1 := congrArg uV h; rwa [uV_uV, uV_uV] at h1
  have hvV_inj : Function.Injective (@vV p) := fun x y h ↦ by
    have h1 := congrArg vVInv h; rwa [vVInv_vV, vVInv_vV] at h1
  have hvVInv_inj : Function.Injective (@vVInv p) := fun x y h ↦ by
    have h1 := congrArg vV h; rwa [vV_vVInv, vV_vVInv] at h1
  have huV_mem : ∀ x ∈ D, uV x ∈ D := fun x hx ↦ hD_mem (uV_reachable x) hx
  have hvV_mem : ∀ x ∈ D, vV x ∈ D := fun x hx ↦ hD_mem (vV_reachable x) hx
  have hvVInv_mem : ∀ x ∈ D, vVInv x ∈ D := fun x hx ↦ hD_mem (vVInv_reachable x) hx
  have hlV_mem : ∀ x ∈ D, lV x ∈ D := fun x hx ↦ hD_mem (lV_reachable x) hx
  have hS_id : S id id = 0 := by
    dsimp [S]; exact Finset.sum_eq_zero fun x _ ↦ hdelta_id x
  have hS_shift1 : S (shiftF 1) id = (D.card : ZMod p) := by
    dsimp [S]; simp only [hdelta_shift1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have huV4_id : (uV ∘ uV ∘ uV ∘ uV : MarkoffV p → MarkoffV p) = id := by
    funext x; simp [uV_uV]
  have hS_u4 : S (shiftF 1) id = 4 * S uF uV := by
    have huF4 : (shiftF 1 : commFiber p → commFiber p) = uF ∘ uF ∘ uF ∘ uF := by
      funext w; exact (uF_four_eq_shiftF_one w).symm
    have hpi_u2 : ∀ w : commFiber p, piF ((uF ∘ uF) w) = (uV ∘ uV) (piF w) :=
      fun w ↦ by simp [piF_uF]
    have hpi_u3 : ∀ w : commFiber p, piF ((uF ∘ uF ∘ uF) w) = (uV ∘ uV ∘ uV) (piF w) :=
      fun w ↦ by simp [piF_uF]
    have h1 : S (uF ∘ uF ∘ uF ∘ uF) (uV ∘ uV ∘ uV ∘ uV) =
        S uF uV + S (uF ∘ uF ∘ uF) (uV ∘ uV ∘ uV) :=
      hS_comp piF_uF hpi_u3 uF_shiftF (fun x hx ↦ huV_mem _ (huV_mem _ (huV_mem _ hx)))
        (huV_inj.comp (huV_inj.comp huV_inj))
    have h2 : S (uF ∘ uF ∘ uF) (uV ∘ uV ∘ uV) = S uF uV + S (uF ∘ uF) (uV ∘ uV) :=
      hS_comp piF_uF hpi_u2 uF_shiftF (fun x hx ↦ huV_mem _ (huV_mem _ hx))
        (huV_inj.comp huV_inj)
    have h3 : S (uF ∘ uF) (uV ∘ uV) = S uF uV + S uF uV :=
      hS_comp piF_uF piF_uF uF_shiftF huV_mem huV_inj
    rw [huF4, ← huV4_id, h1, h2, h3]
    ring
  have hS_u2_eq_v3 : 2 * S uF uV = 3 * S vF vV := by
    have hF_eq : (uF ∘ uF : commFiber p → commFiber p) = vF ∘ vF ∘ vF := by
      funext w; exact uF_uF_eq_vF_cube w
    have hV_eq : (uV ∘ uV : MarkoffV p → MarkoffV p) = vV ∘ vV ∘ vV := by
      funext x; simp [uV_uV, vV_cube]
    have hpi_v2 : ∀ w : commFiber p, piF ((vF ∘ vF) w) = (vV ∘ vV) (piF w) :=
      fun w ↦ by simp [piF_vF]
    have hL : S (uF ∘ uF) (uV ∘ uV) = 2 * S uF uV := by
      rw [hS_comp piF_uF piF_uF uF_shiftF huV_mem huV_inj]; ring
    have hR : S (vF ∘ vF ∘ vF) (vV ∘ vV ∘ vV) = 3 * S vF vV := by
      rw [hS_comp piF_vF hpi_v2 vF_shiftF (fun x hx ↦ hvV_mem _ (hvV_mem _ hx))
          (hvV_inj.comp hvV_inj),
        hS_comp piF_vF piF_vF vF_shiftF hvV_mem hvV_inj]
      ring
    rw [← hL, hF_eq, hV_eq, hR]
  have hS_vInv : S vFInv vVInv = -S vF vV := by
    have hF_eq : (vF ∘ vFInv : commFiber p → commFiber p) = id := by funext w; exact vF_vFInv w
    have hV_eq : (vV ∘ vVInv : MarkoffV p → MarkoffV p) = id := by funext x; exact vV_vVInv x
    have h1 := hS_comp piF_vF piF_vFInv vF_shiftF hvVInv_mem hvVInv_inj
    rw [hF_eq, hV_eq, hS_id] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  have hS_l : S lF lV = S uF uV - S vF vV := by
    have hF_eq : (lF : commFiber p → commFiber p) = uF ∘ vFInv := by
      funext w; exact lF_eq_uF_vFInv w
    have hV_eq : (lV : MarkoffV p → MarkoffV p) = uV ∘ vVInv := rfl
    rw [hF_eq, hV_eq, hS_comp piF_uF piF_vFInv uF_shiftF hvVInv_mem hvVInv_inj, hS_vInv,
      sub_eq_add_neg]
  have hS_l_zero : S lF lV = 0 := by
    apply sum_eq_zero_of_orbit_sum_zero (@lV_injective p) (delta lF lV) D.card D rfl hlV_mem
    intro y _ w _ hw_fix _
    set s : ZMod p := ∑ i ∈ Finset.range w, delta lF lV ((lV^[i]) y)
    have hiter_shift : ∀ k : ℕ,
        (lF^[k]) (lift y) = shiftF (∑ i ∈ Finset.range k, delta lF lV ((lV^[i]) y))
          (lift ((lV^[k]) y)) := by
      intro k
      induction k with
      | zero => simp [shiftF_zero]
      | succ k ih =>
        rw [Function.iterate_succ_apply' lF k (lift y), ih, lF_shiftF,
          ← hdelta_spec piF_lF ((lV^[k]) y), ← shiftF_add, ← Finset.sum_range_succ,
          ← Function.iterate_succ_apply' lV k y]
    have hwt := hiter_shift w
    rw [hw_fix] at hwt
    have hB : (markoffU p s)⁻¹ * (lift y).1.2 * markoffU p s = (lift y).1.2 := by
      have h2 := congrArg (fun u : commFiber p ↦ u.1.2) hwt
      have hlit : ((lF^[w]) (lift y)).1.2 = (lift y).1.2 := by
        rw [lF_iterate w (lift y)]
      rw [hlit] at h2
      exact h2.symm
    exact eq_zero_of_conj_eq_self hp2 (lift y).2 hB
  rw [← hS_shift1, hS_u4]
  have hSv : S vF vV = S uF uV := (sub_eq_zero.mp (hS_l.symm.trans hS_l_zero)).symm
  have hSu : S uF uV = 0 := by
    calc S uF uV = 3 * S uF uV - 2 * S uF uV := by ring
      _ = 3 * S vF vV - 2 * S uF uV := by rw [hSv]
      _ = 0 := by rw [← hS_u2_eq_v3, sub_self]
  rw [hSu, mul_zero]

end MartinChenProof

public section

namespace PaperLib.NumberTheory.Diophantine

/-- **Chen's divisibility theorem for modular Markoff components**: for every prime `p > 3`
(`p ≠ 2` and `p ≠ 3`), the cardinality of every connected component of
`genMarkoffGraph (3 : ZMod p) (0 : ZMod p)` is divisible by `p`. Proved unconditionally under
standard Lean axioms via Martin's `SL(2, ZMod p)` commutator-cocycle argument.

References:
* W. Y. Chen (2024), *Nonabelian level structures, Nielsen equivalence, and Markoff triples*,
  Ann. of Math. (2) **199**, no. 1, 301–443, Theorem 1.2.5 / Theorem 5.5.5.
* D. E. Martin (2023), *A new proof of Chen's theorem for Markoff graphs*, Proc. Amer. Math. Soc. -/
theorem chen_dvd_card_connectedComponent_markoff {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (C : (genMarkoffGraph (3 : ZMod p) (0 : ZMod p)).ConnectedComponent) :
    p ∣ PaperLib.SimpleGraph.ConnectedComponent.card C := by
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero hp3
  have φ := genMarkoffGraphIso h3 (one_ne_zero : (1 : ZMod p) ≠ 0) (0 : ZMod p)
  rw [mul_zero] at φ
  rw [← PaperLib.SimpleGraph.ConnectedComponent.card_map_iso φ.symm C]
  exact chen_dvd_card_connectedComponent_markoff_one hp2 _

/-- Extension of Chen's `p`-divisibility theorem to **every** prime `p ≠ 3`, combining
`chen_dvd_card_connectedComponent_markoff` (`p > 3`) with the vertex count `4` at `p = 2`
(`two_dvd_card_connectedComponent_zmod_two`) under standard Lean axioms. -/
theorem dvd_card_connectedComponent_markoff_of_ne_three {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    (C : (genMarkoffGraph (3 : ZMod p) (0 : ZMod p)).ConnectedComponent) :
    p ∣ PaperLib.SimpleGraph.ConnectedComponent.card C := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact two_dvd_card_connectedComponent_zmod_two C
  · exact chen_dvd_card_connectedComponent_markoff hp2 hp3 C

/-- Extension of Chen's `p`-divisibility theorem to `genMarkoffGraph A (0 : ZMod p)` for every
prime `p ≠ 3` and every `A ≠ 0` over `ZMod p`, under standard Lean axioms. -/
theorem dvd_card_connectedComponent_genMarkoffGraph_zero {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    {A : ZMod p} (hA : A ≠ 0)
    (C : (genMarkoffGraph A (0 : ZMod p)).ConnectedComponent) :
    p ∣ PaperLib.SimpleGraph.ConnectedComponent.card C := by
  have h3 : (3 : ZMod p) ≠ 0 := zmod_three_ne_zero hp3
  have φ := genMarkoffGraphIso h3 hA (0 : ZMod p)
  rw [mul_zero] at φ
  rw [← PaperLib.SimpleGraph.ConnectedComponent.card_map_iso φ C]
  exact dvd_card_connectedComponent_markoff_of_ne_three hp3 _

end PaperLib.NumberTheory.Diophantine
