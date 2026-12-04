module

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.InformationTheory.Coding.CyclicAdjoint
public import PaperLib.InformationTheory.Coding.SymplecticCode
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Quasi-Cyclic Codes, Row-Circulant Generators, and Dimension Formulas

Algebraic and generator-matrix theory of quasi-cyclic (QC) linear codes on canonical `TauCeti`
and `PaperLib` carriers, reusing `Matrix.rowCirculant` from
`PaperLib.LinearAlgebra.Matrix.CirculantSpectral` and the quotient-polynomial APIs from
`PaperLib.InformationTheory.Coding.CyclicAdjoint`:

1. Row-circulant bridge lemmas (`Coding.rowCirculant_row_eq_iterate_cyclicShift`,
   `Coding.vecMul_rowCirculant_polyToCodeword`,
   `Coding.range_vecMulLinear_rowCirculant_polyToCodeword`,
   `Coding.generatedBy_rowCirculant_polyToCodeword`) connecting `Matrix.rowCirculant` to
   `TauCeti.cyclicShift` and `Coding.cyclicCodeMod`.
2. Index-`ℓ` quasi-cyclic shifts `Coding.qcShift`, predicate `Coding.IsQuasiCyclicCode`,
   specialization `Coding.isQuasiCyclicCode_one_iff`, block-concatenated and interleaved
   coordinate equivalences (`Coding.qcBlockEquiv`, `Coding.qcInterleavedEquiv`,
   `Coding.qcBlockToInterleavedEquiv`), and blockwise shift conjugation
   `Coding.qcShift_qcInterleavedEquiv`.
3. One-generator and multi-generator QC codes (`Coding.qcOneGenBlockMatrix`,
   `Coding.qcOneGenMatrix`, `Coding.qcOneGenCode`, `Coding.qcOneGenPairCode`,
   `Coding.qcMultiGenCode`, `Coding.qcMultiGenMatrix`), coordinate-transport invariance
   (`Coding.isQuasiCyclicCode_map_qcBlockToInterleaved`,
   `Coding.isQuasiCyclicCode_map_qcMultiGenCode`), and the Aydin–Siap–Ray-Chaudhuri dimension
   formulas (`Coding.finrank_qcOneGenCode_of_isGcd`, `Coding.finrank_qcOneGenCode`,
   `Coding.finrank_qcOneGenPairCode`, `Coding.finrank_qcOneGenCode_mul`,
   `Coding.finrank_qcOneGenPairCode_mul`).
4. Concrete nontrivial positive and negative QC dimension and shift-invariance witnesses over
   `ZMod 2`.

## Main declarations

* `Coding.rowCirculant_row_eq_iterate_cyclicShift`, `Coding.vecMul_rowCirculant_polyToCodeword`,
  `Coding.range_vecMulLinear_rowCirculant_polyToCodeword`,
  `Coding.generatedBy_rowCirculant_polyToCodeword`.
* `Coding.qcShift`, `Coding.IsQuasiCyclicCode`, `Coding.isQuasiCyclicCode_one_iff`,
  `Coding.qcBlockEquiv`, `Coding.qcInterleavedEquiv`, `Coding.qcBlockToInterleavedEquiv`,
  `Coding.qcShift_qcInterleavedEquiv`.
* `Coding.qcOneGenBlockMatrix`, `Coding.qcOneGenMatrix`, `Coding.qcOneGenCode`,
  `Coding.mem_qcOneGenCode_iff`, `Coding.isQuasiCyclicCode_map_qcBlockToInterleaved`,
  `Coding.qcOneGenPairCode`, `Coding.qcOneGenPairCode_eq_map_qcOneGenCode`,
  `Coding.qcOneGenPairCode_eq_range_vecMulLinear`, `Coding.qcOneGenPairCode_eq_generatedBy`.
* `Coding.finrank_qcOneGenCode_of_isGcd`, `Coding.finrank_qcOneGenCode`,
  `Coding.finrank_qcOneGenPairCode`, `Coding.finrank_qcOneGenCode_mul`,
  `Coding.finrank_qcOneGenPairCode_mul`.
* `Coding.qcMultiGenCode`, `Coding.qcMultiGenMatrix`,
  `Coding.range_vecMulLinear_qcMultiGenMatrix`, `Coding.generatedBy_qcMultiGenMatrix`,
  `Coding.isQuasiCyclicCode_map_qcMultiGenCode`.
* `Coding.finrank_qcOneGenCode_zmod_two_witness`, `Coding.isQuasiCyclicCode_zmod_two_witness`.
-/

public section

open Finset Polynomial Matrix Module TauCeti
open PaperLib.Coding

namespace Coding

/-! ### Row-circulant matrix bridge to `TauCeti.cyclicShift` and `Coding.cyclicCodeMod` -/

section RowCirculantSection

private lemma iterate_cyclicShift_apply_val {R : Type*} [Semiring R] {N : ℕ} [NeZero N]
    (v : Fin N → R) (k : ℕ) (x : Fin N) :
    ((TauCeti.cyclicShift R N)^[k] v) x =
      v ⟨(x.1 + (N - 1) * k) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
  induction k generalizing x with
  | zero => simp [Nat.mod_eq_of_lt x.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply', TauCeti.cyclicShift_apply, ih]
    congr 1
    simp only [Fin.ext_iff]
    rw [TauCeti.cyclicShiftPerm_symm_apply_val, Nat.mod_add_mod]
    congr 1
    rw [Nat.mul_succ]; omega

/-- The `i`-th row of `Matrix.rowCirculant v` equals `(TauCeti.cyclicShift R n)^[i.1] v`. -/
theorem rowCirculant_row_eq_iterate_cyclicShift {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R)
    (i : Fin n) : Matrix.rowCirculant v i = (TauCeti.cyclicShift R n)^[i.1] v := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    funext j
    rw [Matrix.rowCirculant_apply, iterate_cyclicShift_apply_val]
    congr 1
    apply add_right_cancel (b := i)
    rw [sub_add_cancel]
    refine Fin.ext ?_
    rw [Fin.val_add, Fin.val_mk, Nat.mod_add_mod]
    have hmul : (m + 1 - 1) * i.1 + i.1 = (m + 1) * i.1 := by
      simp [Nat.add_mul]
    rw [Nat.add_assoc, hmul, Nat.add_comm j.1 ((m + 1) * i.1)]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

private lemma cyclicQuotLinearEquiv_vecMul_rowCirculant {R : Type*} [CommRing R] {n : ℕ}
    [NeZero n] (a : Fin n → R) (p : R[X]) :
    TauCeti.cyclicQuotLinearEquiv R n
        (a ᵥ* Matrix.rowCirculant (polyToCodeword n (p %ₘ (X ^ n - 1)))) =
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set R[X])) (codewordToPoly a * p) := by
  let J : Ideal R[X] := Ideal.span ({X ^ n - 1} : Set R[X])
  let mk := Ideal.Quotient.mk J
  let v₀ := polyToCodeword n (p %ₘ (X ^ n - 1))
  have hv₀_mk : TauCeti.cyclicQuotLinearEquiv R n v₀ = mk p := by
    rw [TauCeti.cyclicQuotLinearEquiv_apply, codewordToPoly_polyToCodeword_modByMonic,
      Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact dvd_modByMonic_sub p (X ^ n - 1)
  have hiter : ∀ k : ℕ, TauCeti.cyclicQuotLinearEquiv R n ((TauCeti.cyclicShift R n)^[k] v₀) =
      mk (X ^ k) * mk p := fun k ↦ by
    induction k with
    | zero => simp [hv₀_mk]
    | succ k ih =>
      rw [Function.iterate_succ_apply', TauCeti.cyclicQuotLinearEquiv_cyclicShift, ih,
        pow_succ', map_mul, mul_assoc]
  have hvec : a ᵥ* Matrix.rowCirculant v₀ =
      ∑ i : Fin n, a i • (TauCeti.cyclicShift R n)^[i.1] v₀ := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      rowCirculant_row_eq_iterate_cyclicShift]
  rw [hvec, map_sum]
  have hpoly : codewordToPoly a = ∑ i : Fin n, C (a i) * X ^ (i : ℕ) := by
    change ∑ i : Fin n, Polynomial.monomial (i : ℕ) (a i) = _
    exact Finset.sum_congr rfl fun i _ ↦ (C_mul_X_pow_eq_monomial).symm
  rw [hpoly, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hiter i.1]
  have hC : mk (C (a i)) = algebraMap R (R[X] ⧸ J) (a i) := rfl
  rw [Algebra.smul_def, ← hC, ← map_mul, ← map_mul, mul_assoc]

/-- Multiplying a coefficient vector `a : Fin n → R` by
`Matrix.rowCirculant (polyToCodeword n (p %ₘ (X ^ n - 1)))` computes
`polyToCodeword n ((codewordToPoly a * p) %ₘ (X ^ n - 1))`. -/
theorem vecMul_rowCirculant_polyToCodeword {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (a : Fin n → R) (p : R[X]) :
    a ᵥ* Matrix.rowCirculant (polyToCodeword n (p %ₘ (X ^ n - 1))) =
      polyToCodeword n ((codewordToPoly a * p) %ₘ (X ^ n - 1)) := by
  apply (TauCeti.cyclicQuotLinearEquiv R n).injective
  rw [cyclicQuotLinearEquiv_vecMul_rowCirculant, TauCeti.cyclicQuotLinearEquiv_apply,
    codewordToPoly_polyToCodeword_modByMonic, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hd := dvd_neg.mpr (dvd_modByMonic_sub (codewordToPoly a * p) (X ^ n - 1))
  rw [neg_sub] at hd
  exact hd

/-- Over any commutative ring `R`, the range of `vecMulLinear` on
`Matrix.rowCirculant (polyToCodeword n (p %ₘ (X ^ n - 1)))` equals `cyclicCodeMod n p`. -/
theorem range_vecMulLinear_rowCirculant_polyToCodeword {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (p : R[X]) :
    LinearMap.range (Matrix.rowCirculant (polyToCodeword n (p %ₘ (X ^ n - 1)))).vecMulLinear =
      cyclicCodeMod n p := by
  ext v
  rw [LinearMap.mem_range, mem_cyclicCodeMod_iff_exists_degree_lt_polyToCodeword]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨codewordToPoly a, degree_codewordToPoly_lt a, ?_⟩
    rw [← ha, Matrix.vecMulLinear_apply, vecMul_rowCirculant_polyToCodeword]
  · rintro ⟨a, ha_deg, rfl⟩
    refine ⟨polyToCodeword n a, ?_⟩
    rw [Matrix.vecMulLinear_apply, vecMul_rowCirculant_polyToCodeword,
      codewordToPoly_polyToCodeword_of_degree_lt ha_deg]

/-- Over a field `F`, `Matrix.generatedBy (Matrix.rowCirculant (polyToCodeword n (p %ₘ (X^n-1))))`
equals `cyclicCodeMod n p`. -/
theorem generatedBy_rowCirculant_polyToCodeword {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (p : F[X]) :
    Matrix.generatedBy (Matrix.rowCirculant (polyToCodeword n (p %ₘ (X ^ n - 1)))) =
      cyclicCodeMod n p := by
  rw [Matrix.generatedBy_def]
  exact range_vecMulLinear_rowCirculant_polyToCodeword p

end RowCirculantSection

/-! ### Quasi-cyclic shifts, block/interleaved equivalences, and QC codes -/

section QuasiCyclicSection

section ShiftAndCoords

/-- The interleaved index-`ℓ` right quasi-cyclic shift on `Fin (ℓ * n) → R`, defined as the
`ℓ`-fold power of `TauCeti.cyclicShift R (ℓ * n)`. -/
def qcShift (R : Type*) [Semiring R] (ℓ n : ℕ) : (Fin (ℓ * n) → R) →ₗ[R] (Fin (ℓ * n) → R) :=
  (TauCeti.cyclicShift R (ℓ * n)) ^ ℓ

/-- Defining equation for `qcShift`. -/
theorem qcShift_def (R : Type*) [Semiring R] (ℓ n : ℕ) :
    qcShift R ℓ n = (TauCeti.cyclicShift R (ℓ * n)) ^ ℓ := by rfl

/-- Applying `qcShift R ℓ n` equals iterating `TauCeti.cyclicShift R (ℓ * n)` `ℓ` times. -/
theorem qcShift_apply_eq_iterate {R : Type*} [Semiring R] (ℓ n : ℕ) (v : Fin (ℓ * n) → R) :
    qcShift R ℓ n v = (TauCeti.cyclicShift R (ℓ * n))^[ℓ] v := by
  rw [qcShift_def, pow_apply_eq_iterate]

/-- A linear code `C : LinearCode R (Fin (ℓ * n))` is **quasi-cyclic** of index `ℓ` if it is
closed under `qcShift R ℓ n`. -/
def IsQuasiCyclicCode {R : Type*} [Semiring R] {ℓ n : ℕ}
    (C : LinearCode R (Fin (ℓ * n))) : Prop :=
  ∀ c ∈ C, qcShift R ℓ n c ∈ C

/-- Unfolding `IsQuasiCyclicCode` to pointwise closure under `qcShift R ℓ n`. -/
@[simp, grind =]
theorem isQuasiCyclicCode_iff {R : Type*} [Semiring R] {ℓ n : ℕ}
    {C : LinearCode R (Fin (ℓ * n))} :
    IsQuasiCyclicCode C ↔ ∀ c ∈ C, qcShift R ℓ n c ∈ C := by rfl

/-- At index `ℓ = 1`, `IsQuasiCyclicCode` coincides with `IsCyclicCode` (modulo `1 * n = n`). -/
theorem isQuasiCyclicCode_one_iff {R : Type*} [Semiring R] {n : ℕ}
    {C : LinearCode R (Fin (1 * n))} :
    IsQuasiCyclicCode C ↔
      IsCyclicCode
        (C.map (LinearEquiv.funCongrLeft R R (finCongr (one_mul n)).symm).toLinearMap) := by
  rw [isQuasiCyclicCode_iff, isCyclicCode_iff]
  have hshift : ∀ c : Fin (1 * n) → R,
      TauCeti.cyclicShift R n (c ∘ (finCongr (one_mul n)).symm) =
        (qcShift R 1 n c) ∘ (finCongr (one_mul n)).symm := fun c ↦ by
    funext i
    rw [qcShift_def, pow_one]
    cases n with
    | zero => exact i.elim0
    | succ m =>
      simp only [Function.comp_apply, TauCeti.cyclicShift_apply]
      congr 1
      refine Fin.ext ?_
      change ((TauCeti.cyclicShiftPerm (m + 1)).symm i).1 =
        ((TauCeti.cyclicShiftPerm (1 * (m + 1))).symm ((finCongr (one_mul (m + 1))).symm i)).1
      rw [TauCeti.cyclicShiftPerm_symm_apply_val, TauCeti.cyclicShiftPerm_symm_apply_val]
      simp [finCongr]
  constructor
  · rintro hC _ ⟨c, hc, rfl⟩
    exact ⟨qcShift R 1 n c, hC c hc, (hshift c).symm⟩
  · rintro hC c hc
    obtain ⟨w, hw, hweq⟩ := hC (c ∘ (finCongr (one_mul n)).symm) ⟨c, hc, rfl⟩
    rw [hshift c] at hweq
    have heq : qcShift R 1 n c = w := funext fun j ↦ by
      have h := congrFun hweq (finCongr (one_mul n) j)
      simpa using h.symm
    exact heq ▸ hw

/-- Block-concatenated coordinate equivalence `Fin (ℓ * n) ≃ Fin ℓ × Fin n` sending
`(j, i) ↦ j * n + i`. -/
def qcBlockEquiv (ℓ n : ℕ) : Fin (ℓ * n) ≃ Fin ℓ × Fin n where
  toFun x :=
    (⟨x.1 / n, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.2 (mul_comm ℓ n))⟩,
      ⟨x.1 % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at x; exact x.elim0)⟩)
  invFun p :=
    ⟨p.1.1 * n + p.2.1, lt_of_lt_of_le
      (show p.1.1 * n + p.2.1 < (p.1.1 + 1) * n by rw [Nat.add_mul, one_mul]; omega)
      (Nat.mul_le_mul_right n p.1.2)⟩
  left_inv x := Fin.ext (by dsimp only; rw [mul_comm (x.1 / n) n, Nat.div_add_mod])
  right_inv p := Prod.ext
    (Fin.ext (by
      have hn : 0 < n := p.2.pos; dsimp only
      rw [mul_comm p.1.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.2, add_zero]))
    (Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.2]))

@[simp, grind =]
theorem qcBlockEquiv_symm_apply_val (ℓ n : ℕ) (p : Fin ℓ × Fin n) :
    ((qcBlockEquiv ℓ n).symm p : ℕ) = p.1.1 * n + p.2.1 := by rfl

@[simp, grind =]
theorem qcBlockEquiv_apply_fst (ℓ n : ℕ) (x : Fin (ℓ * n)) :
    ((qcBlockEquiv ℓ n x).1 : ℕ) = x.1 / n := by rfl

@[simp, grind =]
theorem qcBlockEquiv_apply_snd (ℓ n : ℕ) (x : Fin (ℓ * n)) :
    ((qcBlockEquiv ℓ n x).2 : ℕ) = x.1 % n := by rfl

/-- Interleaved coordinate equivalence `Fin (ℓ * n) ≃ Fin n × Fin ℓ` sending `(i, j) ↦ i * ℓ + j`.
-/
def qcInterleavedEquiv (ℓ n : ℕ) : Fin (ℓ * n) ≃ Fin n × Fin ℓ where
  toFun x :=
    (⟨x.1 / ℓ, Nat.div_lt_of_lt_mul x.2⟩,
      ⟨x.1 % ℓ, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at x; exact x.elim0)⟩)
  invFun p :=
    ⟨p.1.1 * ℓ + p.2.1, lt_of_lt_of_le
      (show p.1.1 * ℓ + p.2.1 < (p.1.1 + 1) * ℓ by rw [Nat.add_mul, one_mul]; omega)
      ((Nat.mul_le_mul_right ℓ p.1.2).trans_eq (mul_comm n ℓ))⟩
  left_inv x := Fin.ext (by dsimp only; rw [mul_comm (x.1 / ℓ) ℓ, Nat.div_add_mod])
  right_inv p := Prod.ext
    (Fin.ext (by
      have hℓ : 0 < ℓ := p.2.pos; dsimp only
      rw [mul_comm p.1.1 ℓ, Nat.mul_add_div hℓ, Nat.div_eq_of_lt p.2.2, add_zero]))
    (Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.2]))

@[simp, grind =]
theorem qcInterleavedEquiv_symm_apply_val (ℓ n : ℕ) (p : Fin n × Fin ℓ) :
    ((qcInterleavedEquiv ℓ n).symm p : ℕ) = p.1.1 * ℓ + p.2.1 := by rfl

@[simp, grind =]
theorem qcInterleavedEquiv_apply_fst (ℓ n : ℕ) (x : Fin (ℓ * n)) :
    ((qcInterleavedEquiv ℓ n x).1 : ℕ) = x.1 / ℓ := by rfl

@[simp, grind =]
theorem qcInterleavedEquiv_apply_snd (ℓ n : ℕ) (x : Fin (ℓ * n)) :
    ((qcInterleavedEquiv ℓ n x).2 : ℕ) = x.1 % ℓ := by rfl

/-- Canonical block-to-interleaved permutation on `Fin (ℓ * n)`. -/
def qcBlockToInterleavedEquiv (ℓ n : ℕ) : Fin (ℓ * n) ≃ Fin (ℓ * n) :=
  (qcBlockEquiv ℓ n).trans ((Equiv.prodComm (Fin ℓ) (Fin n)).trans (qcInterleavedEquiv ℓ n).symm)

@[simp]
theorem qcBlockToInterleavedEquiv_symm_interleaved (ℓ n : ℕ) (i : Fin n) (j : Fin ℓ) :
    (qcBlockToInterleavedEquiv ℓ n).symm ((qcInterleavedEquiv ℓ n).symm (i, j)) =
      (qcBlockEquiv ℓ n).symm (j, i) := by
  simp [qcBlockToInterleavedEquiv]

/-- Under `qcInterleavedEquiv ℓ n`, `qcShift R ℓ n` acts as simultaneous `TauCeti.cyclicShift R n`
on each of the `ℓ` length-`n` blocks. -/
theorem qcShift_qcInterleavedEquiv {R : Type*} [Semiring R] (ℓ n : ℕ) (v : Fin (ℓ * n) → R)
    (i : Fin n) (j : Fin ℓ) :
    qcShift R ℓ n v ((qcInterleavedEquiv ℓ n).symm (i, j)) =
      TauCeti.cyclicShift R n (fun i' ↦ v ((qcInterleavedEquiv ℓ n).symm (i', j))) i := by
  have hℓ : 0 < ℓ := j.pos
  have hn : 0 < n := i.pos
  have : NeZero ℓ := ⟨Nat.ne_of_gt hℓ⟩
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have : NeZero (ℓ * n) := ⟨Nat.mul_ne_zero (NeZero.ne ℓ) (NeZero.ne n)⟩
  rw [qcShift_apply_eq_iterate, iterate_cyclicShift_apply_val, TauCeti.cyclicShift_apply]
  congr 1
  simp only [Fin.ext_iff]
  rw [qcInterleavedEquiv_symm_apply_val, qcInterleavedEquiv_symm_apply_val,
    TauCeti.cyclicShiftPerm_symm_apply_val]
  have hℓn : 1 ≤ ℓ * n := Nat.mul_pos hℓ hn
  have hmul_comm : ℓ * n = n * ℓ := mul_comm ℓ n
  have hℓ_mul : (ℓ * n - 1) * ℓ + ℓ = (ℓ * n) * ℓ := by
    calc (ℓ * n - 1) * ℓ + ℓ = (ℓ * n - 1 + 1) * ℓ := by rw [Nat.add_mul, one_mul]
      _ = (ℓ * n) * ℓ := by rw [Nat.sub_add_cancel hℓn]
  have hn_mul : (n - 1) * ℓ + ℓ = n * ℓ := by
    calc (n - 1) * ℓ + ℓ = (n - 1 + 1) * ℓ := by rw [Nat.add_mul, one_mul]
      _ = n * ℓ := by rw [Nat.sub_add_cancel hn]
  rcases hi : i.1 with _ | i'
  · have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (Nat.sub_lt hn Nat.one_pos)
    have hlt : (n - 1) * ℓ + j.1 < ℓ * n := by
      have : (n - 1) * ℓ + j.1 < n * ℓ := by
        calc (n - 1) * ℓ + j.1 < (n - 1) * ℓ + ℓ := Nat.add_lt_add_left j.2 _
          _ = n * ℓ := hn_mul
      omega
    have heq : (0 * ℓ + j.1) + (ℓ * n - 1) * ℓ =
        ((n - 1) * ℓ + j.1) + (ℓ * n) * (ℓ - 1) := by
      have hsub : (ℓ * n) * (ℓ - 1) + ℓ * n = (ℓ * n) * ℓ := by
        calc (ℓ * n) * (ℓ - 1) + ℓ * n = (ℓ * n) * (ℓ - 1 + 1) := by rw [Nat.mul_add, mul_one]
          _ = (ℓ * n) * ℓ := by rw [Nat.sub_add_cancel hℓ]
      zify [hℓn, hn, hℓ] at hℓ_mul hn_mul hsub ⊢
      linarith
    rw [zero_add, hmod, heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · have hi' : (i' + 1 + (n - 1)) % n = i' := by
      rw [show i' + 1 + (n - 1) = i' + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hlt : i' * ℓ + j.1 < ℓ * n := by
      have h1 : i' * ℓ + j.1 < (i' + 1) * ℓ := by rw [Nat.add_mul, one_mul]; omega
      have h2 : (i' + 1) * ℓ ≤ n * ℓ := Nat.mul_le_mul_right ℓ (by omega)
      omega
    have heq : ((i' + 1) * ℓ + j.1) + (ℓ * n - 1) * ℓ =
        (i' * ℓ + j.1) + (ℓ * n) * ℓ := by
      rw [Nat.add_mul, one_mul]
      zify [hℓn, hn, hℓ] at hℓ_mul hn_mul ⊢
      linarith
    rw [hi', heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

end ShiftAndCoords

noncomputable section OneGenQC

/-- Block-form `n × (Fin ℓ × Fin n)` generator matrix of a 1-generator quasi-cyclic code. -/
def qcOneGenBlockMatrix {R : Type*} [CommRing R] (n ℓ : ℕ) (gen : Fin ℓ → R[X]) :
    Matrix (Fin n) (Fin ℓ × Fin n) R :=
  Matrix.of fun i (j, k) ↦ Matrix.rowCirculant (polyToCodeword n ((gen j) %ₘ (X ^ n - 1))) i k

/-- Defining equation for `qcOneGenBlockMatrix`. -/
theorem qcOneGenBlockMatrix_def {R : Type*} [CommRing R] (n ℓ : ℕ) (gen : Fin ℓ → R[X]) :
    qcOneGenBlockMatrix n ℓ gen =
      Matrix.of fun i (j, k) ↦
        Matrix.rowCirculant (polyToCodeword n ((gen j) %ₘ (X ^ n - 1))) i k := by
  rfl

@[simp, grind =]
theorem qcOneGenBlockMatrix_apply {R : Type*} [CommRing R] (n ℓ : ℕ) (gen : Fin ℓ → R[X])
    (i : Fin n) (j : Fin ℓ) (k : Fin n) :
    qcOneGenBlockMatrix n ℓ gen i (j, k) =
      Matrix.rowCirculant (polyToCodeword n ((gen j) %ₘ (X ^ n - 1))) i k := by rfl

/-- Flattened `n × (ℓ * n)` generator matrix of a 1-generator QC code via `qcBlockEquiv`. -/
def qcOneGenMatrix {R : Type*} [CommRing R] (n ℓ : ℕ) (gen : Fin ℓ → R[X]) :
    Matrix (Fin n) (Fin (ℓ * n)) R :=
  (qcOneGenBlockMatrix n ℓ gen).submatrix id (qcBlockEquiv ℓ n)

/-- Defining equation for `qcOneGenMatrix`. -/
theorem qcOneGenMatrix_def {R : Type*} [CommRing R] (n ℓ : ℕ) (gen : Fin ℓ → R[X]) :
    qcOneGenMatrix n ℓ gen = (qcOneGenBlockMatrix n ℓ gen).submatrix id (qcBlockEquiv ℓ n) := by
  rfl

@[simp, grind =]
theorem qcOneGenMatrix_apply {R : Type*} [CommRing R] (n ℓ : ℕ) (gen : Fin ℓ → R[X])
    (i : Fin n) (x : Fin (ℓ * n)) :
    qcOneGenMatrix n ℓ gen i x =
      qcOneGenBlockMatrix n ℓ gen i (qcBlockEquiv ℓ n x) := by rfl

/-- Block-concatenated 1-generator quasi-cyclic linear code
`qcOneGenCode n ℓ gen ≤ Fin (ℓ * n) → R`, defined as the row space of `qcOneGenMatrix n ℓ gen`.
-/
def qcOneGenCode {R : Type*} [CommRing R] (n ℓ : ℕ) (gen : Fin ℓ → R[X]) :
    LinearCode R (Fin (ℓ * n)) :=
  LinearMap.range (qcOneGenMatrix n ℓ gen).vecMulLinear

/-- Defining equation for `qcOneGenCode`. -/
theorem qcOneGenCode_def {R : Type*} [CommRing R] (n ℓ : ℕ) (gen : Fin ℓ → R[X]) :
    qcOneGenCode n ℓ gen = LinearMap.range (qcOneGenMatrix n ℓ gen).vecMulLinear := by rfl

/-- Over a field `F`, `qcOneGenCode n ℓ gen` equals `Matrix.generatedBy (qcOneGenMatrix n ℓ gen)`.
-/
theorem qcOneGenCode_eq_generatedBy {F : Type*} [Field F] (n ℓ : ℕ) (gen : Fin ℓ → F[X]) :
    qcOneGenCode n ℓ gen = Matrix.generatedBy (qcOneGenMatrix n ℓ gen) := by
  rw [Matrix.generatedBy_def, qcOneGenCode_def]

/-- Evaluating `a ᵥ* qcOneGenMatrix n ℓ gen` at block coordinate `(j, i)`. -/
theorem vecMul_qcOneGenMatrix_apply {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n]
    (gen : Fin ℓ → R[X]) (a : Fin n → R) (j : Fin ℓ) (i : Fin n) :
    (a ᵥ* qcOneGenMatrix n ℓ gen) ((qcBlockEquiv ℓ n).symm (j, i)) =
      polyToCodeword n ((codewordToPoly a * gen j) %ₘ (X ^ n - 1)) i := by
  rw [← vecMul_rowCirculant_polyToCodeword a (gen j)]
  simp only [Matrix.vecMul, dotProduct, qcOneGenMatrix_apply, Equiv.apply_symm_apply,
    qcOneGenBlockMatrix_apply]

/-- Characterization of codewords in `qcOneGenCode n ℓ gen` via a common polynomial
multiplier `a`. -/
theorem mem_qcOneGenCode_iff {R : Type*} [CommRing R] {n ℓ : ℕ} [NeZero n] {gen : Fin ℓ → R[X]}
    {c : Fin (ℓ * n) → R} :
    c ∈ qcOneGenCode n ℓ gen ↔
      ∃ a : R[X], ∀ j : Fin ℓ,
        (fun i : Fin n ↦ c ((qcBlockEquiv ℓ n).symm (j, i))) =
          polyToCodeword n ((a * gen j) %ₘ (X ^ n - 1)) := by
  rw [qcOneGenCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨codewordToPoly a, fun j ↦ funext fun i ↦ ?_⟩
    rw [← ha, Matrix.vecMulLinear_apply, vecMul_qcOneGenMatrix_apply]
  · rintro ⟨a, ha⟩
    refine ⟨polyToCodeword n (a %ₘ (X ^ n - 1)), funext fun x ↦ ?_⟩
    have hx : x = (qcBlockEquiv ℓ n).symm (qcBlockEquiv ℓ n x) :=
      ((qcBlockEquiv ℓ n).symm_apply_apply x).symm
    rw [hx, Matrix.vecMulLinear_apply, vecMul_qcOneGenMatrix_apply,
      codewordToPoly_polyToCodeword_modByMonic, modByMonic_mul_modByMonic_left,
      ← ha (qcBlockEquiv ℓ n x).1]

/-- Transporting `qcOneGenCode n ℓ gen` to interleaved coordinates yields an `IsQuasiCyclicCode`.
-/
theorem isQuasiCyclicCode_map_qcBlockToInterleaved {R : Type*} [CommRing R] (n ℓ : ℕ) [NeZero n]
    (gen : Fin ℓ → R[X]) :
    IsQuasiCyclicCode
      ((qcOneGenCode n ℓ gen).map
        (LinearEquiv.funCongrLeft R R (qcBlockToInterleavedEquiv ℓ n).symm).toLinearMap) := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hc'
  obtain ⟨a, ha⟩ := mem_qcOneGenCode_iff.mp hc
  have hc'_eval : ∀ i : Fin n, ∀ j : Fin ℓ,
      ((LinearEquiv.funCongrLeft R R (qcBlockToInterleavedEquiv ℓ n).symm) c)
        ((qcInterleavedEquiv ℓ n).symm (i, j)) =
      polyToCodeword n ((a * gen j) %ₘ (X ^ n - 1)) i := fun i j ↦ by
    change c ((qcBlockToInterleavedEquiv ℓ n).symm ((qcInterleavedEquiv ℓ n).symm (i, j))) = _
    rw [qcBlockToInterleavedEquiv_symm_interleaved]
    exact congrFun (ha j) i
  have hw : ∃ w ∈ qcOneGenCode n ℓ gen,
      (LinearEquiv.funCongrLeft R R (qcBlockToInterleavedEquiv ℓ n).symm) w =
        qcShift R ℓ n
          ((LinearEquiv.funCongrLeft R R (qcBlockToInterleavedEquiv ℓ n).symm) c) := by
    refine ⟨fun x ↦ polyToCodeword n ((X * a * gen (qcBlockEquiv ℓ n x).1) %ₘ (X ^ n - 1))
        (qcBlockEquiv ℓ n x).2,
      mem_qcOneGenCode_iff.mpr ⟨X * a, fun j ↦ funext fun i ↦ by simp⟩, funext fun x ↦ ?_⟩
    have hx : x = (qcInterleavedEquiv ℓ n).symm (qcInterleavedEquiv ℓ n x) :=
      ((qcInterleavedEquiv ℓ n).symm_apply_apply x).symm
    rw [hx, qcShift_qcInterleavedEquiv]
    change polyToCodeword n ((X * a * gen (qcBlockEquiv ℓ n
        ((qcBlockToInterleavedEquiv ℓ n).symm
          ((qcInterleavedEquiv ℓ n).symm (qcInterleavedEquiv ℓ n x)))).1) %ₘ (X ^ n - 1)) _ = _
    rw [qcBlockToInterleavedEquiv_symm_interleaved]
    simp only [Equiv.apply_symm_apply]
    have hfun : (fun i' : Fin n ↦
          (LinearEquiv.funCongrLeft R R (qcBlockToInterleavedEquiv ℓ n).symm) c
            ((qcInterleavedEquiv ℓ n).symm (i', (qcInterleavedEquiv ℓ n x).2))) =
        polyToCodeword n ((a * gen (qcInterleavedEquiv ℓ n x).2) %ₘ (X ^ n - 1)) :=
      funext fun i' ↦ hc'_eval i' _
    rw [hfun]
    refine congrFun (?_ : polyToCodeword n
        ((X * a * gen (qcInterleavedEquiv ℓ n x).2) %ₘ (X ^ n - 1)) =
      TauCeti.cyclicShift R n
        (polyToCodeword n ((a * gen (qcInterleavedEquiv ℓ n x).2) %ₘ (X ^ n - 1)))) _
    apply (TauCeti.cyclicQuotLinearEquiv R n).injective
    rw [TauCeti.cyclicQuotLinearEquiv_cyclicShift, TauCeti.cyclicQuotLinearEquiv_apply,
      TauCeti.cyclicQuotLinearEquiv_apply, codewordToPoly_polyToCodeword_modByMonic,
      codewordToPoly_polyToCodeword_modByMonic, ← map_mul, Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    have h1 := dvd_modByMonic_sub (X * a * gen (qcInterleavedEquiv ℓ n x).2) (X ^ n - 1)
    have h2 := dvd_modByMonic_sub (a * gen (qcInterleavedEquiv ℓ n x).2) (X ^ n - 1)
    have hsub :
        (X * a * gen (qcInterleavedEquiv ℓ n x).2) %ₘ (X ^ n - 1) -
          X * ((a * gen (qcInterleavedEquiv ℓ n x).2) %ₘ (X ^ n - 1)) =
        ((X * a * gen (qcInterleavedEquiv ℓ n x).2) %ₘ (X ^ n - 1) -
          X * a * gen (qcInterleavedEquiv ℓ n x).2) -
          X * ((a * gen (qcInterleavedEquiv ℓ n x).2) %ₘ (X ^ n - 1) -
            a * gen (qcInterleavedEquiv ℓ n x).2) := by ring
    rw [hsub]
    exact dvd_sub h1 (dvd_mul_of_dvd_right h2 X)
  obtain ⟨w, hw_mem, hweq⟩ := hw
  exact hweq ▸ Submodule.mem_map_of_mem hw_mem

/-- Paired-block 1-generator quasi-cyclic code `qcOneGenPairCode n p₀ p₁ ≤ Fin n ⊕ Fin n → R`. -/
def qcOneGenPairCode {R : Type*} [CommRing R] (n : ℕ) (p₀ p₁ : R[X]) :
    LinearCode R (Fin n ⊕ Fin n) where
  carrier := {x | ∃ a : R[X],
    x = Sum.elim (polyToCodeword n ((a * p₀) %ₘ (X ^ n - 1)))
          (polyToCodeword n ((a * p₁) %ₘ (X ^ n - 1)))}
  zero_mem' := ⟨0, by simp⟩
  add_mem' {u v} hu hv := by
    cases n with
    | zero =>
      refine ⟨0, funext fun i ↦ ?_⟩
      rcases i with i | i <;> exact i.elim0
    | succ m =>
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      refine ⟨a + b, ?_⟩
      change u = _ at ha
      change v = _ at hb
      subst ha; subst hb
      ext (i | i) <;> simp [add_mul, Polynomial.add_modByMonic, map_add]
  smul_mem' c {u} hu := by
    cases n with
    | zero =>
      refine ⟨0, funext fun i ↦ ?_⟩
      rcases i with i | i <;> exact i.elim0
    | succ m =>
      obtain ⟨a, ha⟩ := hu
      refine ⟨C c * a, ?_⟩
      change u = _ at ha
      subst ha
      ext (i | i) <;> simp [← smul_eq_C_mul, Polynomial.smul_modByMonic]

/-- Defining equation for `qcOneGenPairCode`. -/
theorem qcOneGenPairCode_def {R : Type*} [CommRing R] (n : ℕ) (p₀ p₁ : R[X]) :
    (qcOneGenPairCode n p₀ p₁ : Set (Fin n ⊕ Fin n → R)) =
      {x | ∃ a : R[X],
        x = Sum.elim (polyToCodeword n ((a * p₀) %ₘ (X ^ n - 1)))
              (polyToCodeword n ((a * p₁) %ₘ (X ^ n - 1)))} := by rfl

@[simp, grind =]
theorem mem_qcOneGenPairCode {R : Type*} [CommRing R] {n : ℕ} {p₀ p₁ : R[X]}
    {x : Fin n ⊕ Fin n → R} :
    x ∈ qcOneGenPairCode n p₀ p₁ ↔
      ∃ a : R[X],
        x = Sum.elim (polyToCodeword n ((a * p₀) %ₘ (X ^ n - 1)))
              (polyToCodeword n ((a * p₁) %ₘ (X ^ n - 1))) := by rfl

/-- `qcOneGenPairCode n p₀ p₁` is the image of `qcOneGenCode n 2 ![p₀, p₁]` under
`Coding.fin2MulLinearEquivSum R n`. -/
theorem qcOneGenPairCode_eq_map_qcOneGenCode {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (p₀ p₁ : R[X]) :
    qcOneGenPairCode n p₀ p₁ =
      (qcOneGenCode n 2 ![p₀, p₁]).map (fin2MulLinearEquivSum R n).toLinearMap := by
  ext x
  rw [mem_qcOneGenPairCode, Submodule.mem_map_equiv, mem_qcOneGenCode_iff]
  refine exists_congr fun a ↦ ⟨fun hx j ↦ ?_, fun h ↦ ?_⟩
  · fin_cases j
    · funext i
      change ((fin2MulLinearEquivSum R n).symm x) ((qcBlockEquiv 2 n).symm (0, i)) = _
      have hidx : (qcBlockEquiv 2 n).symm (0, i) = (fin2MulEquivSum n).symm (.inl i) :=
        Fin.ext (by simp)
      rw [hidx, fin2MulLinearEquivSum_symm_apply, Equiv.apply_symm_apply, hx]
      simp
    · funext i
      change ((fin2MulLinearEquivSum R n).symm x) ((qcBlockEquiv 2 n).symm (1, i)) = _
      have hidx : (qcBlockEquiv 2 n).symm (1, i) = (fin2MulEquivSum n).symm (.inr i) :=
        Fin.ext (by simp)
      rw [hidx, fin2MulLinearEquivSum_symm_apply, Equiv.apply_symm_apply, hx]
      simp
  · ext (i | i)
    · have hidx : (fin2MulEquivSum n).symm (.inl i) = (qcBlockEquiv 2 n).symm (0, i) :=
        Fin.ext (by simp)
      have h0 := congrFun (h 0) i
      change _ = _ at h0
      rw [← hidx] at h0
      simpa [fin2MulLinearEquivSum_symm_apply] using h0
    · have hidx : (fin2MulEquivSum n).symm (.inr i) = (qcBlockEquiv 2 n).symm (1, i) :=
        Fin.ext (by simp)
      have h1 := congrFun (h 1) i
      change _ = _ at h1
      rw [← hidx] at h1
      simpa [fin2MulLinearEquivSum_symm_apply] using h1

/-- Over any commutative ring `R`, `qcOneGenPairCode n p₀ p₁` is the range of `vecMulLinear` on
`fromCols (Matrix.rowCirculant ...) (Matrix.rowCirculant ...)`. -/
theorem qcOneGenPairCode_eq_range_vecMulLinear {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    (p₀ p₁ : R[X]) :
    qcOneGenPairCode n p₀ p₁ =
      LinearMap.range
        (Matrix.fromCols (Matrix.rowCirculant (polyToCodeword n (p₀ %ₘ (X ^ n - 1))))
          (Matrix.rowCirculant (polyToCodeword n (p₁ %ₘ (X ^ n - 1))))).vecMulLinear := by
  ext x
  rw [mem_qcOneGenPairCode, LinearMap.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨polyToCodeword n (a %ₘ (X ^ n - 1)), ?_⟩
    rw [Matrix.vecMulLinear_apply, Matrix.vecMul_fromCols, vecMul_rowCirculant_polyToCodeword,
      vecMul_rowCirculant_polyToCodeword, codewordToPoly_polyToCodeword_modByMonic,
      modByMonic_mul_modByMonic_left, modByMonic_mul_modByMonic_left]
  · rintro ⟨a, rfl⟩
    refine ⟨codewordToPoly a, ?_⟩
    rw [Matrix.vecMulLinear_apply, Matrix.vecMul_fromCols, vecMul_rowCirculant_polyToCodeword,
      vecMul_rowCirculant_polyToCodeword]

/-- Over a field `F`, `qcOneGenPairCode n p₀ p₁` equals `Matrix.generatedBy` of the block
`n × (Fin n ⊕ Fin n)` row-circulant matrix. -/
theorem qcOneGenPairCode_eq_generatedBy {F : Type*} [Field F] {n : ℕ} [NeZero n] (p₀ p₁ : F[X]) :
    qcOneGenPairCode n p₀ p₁ =
      Matrix.generatedBy
        (Matrix.fromCols (Matrix.rowCirculant (polyToCodeword n (p₀ %ₘ (X ^ n - 1))))
          (Matrix.rowCirculant (polyToCodeword n (p₁ %ₘ (X ^ n - 1))))) := by
  rw [Matrix.generatedBy_def, qcOneGenPairCode_eq_range_vecMulLinear]

section QCFindim

variable {F : Type*} [Field F]

/-- General **Aydin–Siap–Ray-Chaudhuri dimension formula**: for any common divisor `d` of
`X ^ n - 1` and `gen 0, …, gen (ℓ - 1)` having the universal GCD property,
`Module.finrank F (qcOneGenCode n ℓ gen) = n - d.natDegree`. -/
theorem finrank_qcOneGenCode_of_isGcd {n ℓ : ℕ} [NeZero n] (gen : Fin ℓ → F[X]) {d : F[X]}
    (hd_Xn : d ∣ X ^ n - 1) (hd_gen : ∀ j : Fin ℓ, d ∣ gen j)
    (hd_univ : ∀ q : F[X], q ∣ X ^ n - 1 → (∀ j : Fin ℓ, q ∣ gen j) → q ∣ d) :
    Module.finrank F (qcOneGenCode n ℓ gen) = n - d.natDegree := by
  classical
  let Q := F[X] ⧸ Ideal.span ({X ^ n - 1} : Set F[X])
  let J : Ideal F[X] := Ideal.span ({X ^ n - 1} : Set F[X])
  let mk := Ideal.Quotient.mk J
  let e := TauCeti.cyclicQuotLinearEquiv F n
  let φ : Q →ₗ[F] (Fin (ℓ * n) → F) :=
    (qcOneGenMatrix n ℓ gen).vecMulLinear.comp e.symm.toLinearMap
  have hrange : LinearMap.range φ = qcOneGenCode n ℓ gen := by
    rw [qcOneGenCode_def, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  let h : F[X] := (X ^ n - 1) / d
  have hd0 : d ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hd_Xn
  have hmul : d * h = X ^ n - 1 := EuclideanDomain.mul_div_cancel' hd0 hd_Xn
  have hh_Xn : h ∣ X ^ n - 1 := ⟨d, by rw [mul_comm, hmul]⟩
  have hh0 : h ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hh_Xn
  have hker : LinearMap.ker φ = (Ideal.span ({mk h} : Set Q)).restrictScalars F := by
    ext q
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [LinearMap.mem_ker]
    have hker_iff : φ (mk a) = 0 ↔ ∀ j : Fin ℓ, (X ^ n - 1 : F[X]) ∣ a * gen j := by
      change (e.symm (mk a)) ᵥ* qcOneGenMatrix n ℓ gen = 0 ↔ _
      rw [TauCeti.cyclicQuotLinearEquiv_symm_apply_mk]
      constructor
      · intro hv j
        have hcomp : ∀ i : Fin n,
            ((polyToCodeword n (a %ₘ (X ^ n - 1)) ᵥ* qcOneGenMatrix n ℓ gen)
              ((qcBlockEquiv ℓ n).symm (j, i))) = 0 := fun i ↦ congrFun hv _
        simp_rw [vecMul_qcOneGenMatrix_apply, codewordToPoly_polyToCodeword_modByMonic,
          modByMonic_mul_modByMonic_left] at hcomp
        have hzero : polyToCodeword n ((a * gen j) %ₘ (X ^ n - 1)) = 0 := funext hcomp
        have hpoly := congrArg codewordToPoly hzero
        rw [codewordToPoly_polyToCodeword_modByMonic, map_zero,
          modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_one n)] at hpoly
        exact hpoly
      · intro hdvd
        ext x
        have hx : x = (qcBlockEquiv ℓ n).symm (qcBlockEquiv ℓ n x) :=
          ((qcBlockEquiv ℓ n).symm_apply_apply x).symm
        rw [hx, vecMul_qcOneGenMatrix_apply, codewordToPoly_polyToCodeword_modByMonic,
          modByMonic_mul_modByMonic_left,
          (modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_one n)).mpr (hdvd _), map_zero]
        rfl
    have hdvd_iff : (∀ j : Fin ℓ, (X ^ n - 1 : F[X]) ∣ a * gen j) ↔ h ∣ a := by
      constructor
      · intro ha
        let u := EuclideanDomain.gcd a h
        have hu0 : u ≠ 0 := fun h0 ↦
          hh0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right a h))
        obtain ⟨a', ha'⟩ := EuclideanDomain.gcd_dvd_left a h
        obtain ⟨c, hc⟩ := EuclideanDomain.gcd_dvd_right a h
        have hcop : IsCoprime a' c := by
          refine ⟨EuclideanDomain.gcdA a h, EuclideanDomain.gcdB a h, ?_⟩
          apply mul_left_cancel₀ hu0
          calc u * (EuclideanDomain.gcdA a h * a' + EuclideanDomain.gcdB a h * c)
              = (u * a') * EuclideanDomain.gcdA a h +
                  (u * c) * EuclideanDomain.gcdB a h := by ring
            _ = u := by rw [← ha', ← hc, ← EuclideanDomain.gcd_eq_gcd_ab]
            _ = u * 1 := (mul_one u).symm
        have hc_gen : ∀ j : Fin ℓ, d * c ∣ gen j := fun j ↦ by
          obtain ⟨g', hg'⟩ := hd_gen j
          have h1 : d * (u * c) ∣ d * (u * (a' * g')) := by
            have heq1 : d * (u * c) = X ^ n - 1 := by
              have hc_u : h = u * c := hc
              rw [← hc_u, hmul]
            have heq2 : d * (u * (a' * g')) = a * gen j := by
              have ha_u : a = u * a' := ha'
              calc d * (u * (a' * g')) = (u * a') * (d * g') := by ring
                _ = a * gen j := by rw [← ha_u, ← hg']
            rw [heq1, heq2]
            exact ha j
          have h2 : c ∣ a' * g' := by
            obtain ⟨t, ht⟩ := h1
            refine ⟨t, mul_left_cancel₀ hd0 (mul_left_cancel₀ hu0 ?_)⟩
            calc u * (d * (a' * g')) = d * (u * (a' * g')) := by ring
              _ = d * (u * c) * t := ht
              _ = u * (d * (c * t)) := by ring
          have hcg' : c ∣ g' := hcop.symm.dvd_of_dvd_mul_left h2
          obtain ⟨s, hs⟩ := hcg'
          exact ⟨s, by rw [hg', hs]; ring⟩
        have hc_Xn : d * c ∣ X ^ n - 1 := by
          have hc_u : h = u * c := hc
          rw [← hmul, hc_u]
          exact ⟨u, by ring⟩
        have hc1 : IsUnit c := by
          obtain ⟨t, ht⟩ := hd_univ (d * c) hc_Xn hc_gen
          exact isUnit_of_dvd_one ⟨t, mul_left_cancel₀ hd0 (by
            rw [mul_one, ← mul_assoc]; exact ht)⟩
        obtain ⟨uc, huc⟩ := hc1
        refine ⟨(uc⁻¹ : F[X]ˣ) * a', ?_⟩
        calc a = u * a' := ha'
          _ = u * (((uc * uc⁻¹ : F[X]ˣ) : F[X]) * a') := by
              rw [mul_inv_cancel, Units.val_one, one_mul]
          _ = (u * c) * ((uc⁻¹ : F[X]ˣ) * a') := by
              rw [← huc, Units.val_mul]; ring
          _ = h * ((uc⁻¹ : F[X]ˣ) * a') := by rw [← hc]
      · rintro ⟨q, hq⟩ j
        obtain ⟨g', hg'⟩ := hd_gen j
        exact ⟨q * g', by rw [hq, hg', ← hmul]; ring⟩
    have hid_iff : mk a ∈ (Ideal.span ({mk h} : Set Q)).restrictScalars F ↔ h ∣ a := by
      rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨r, hr⟩
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
        rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hr
        obtain ⟨q, hq⟩ := hr
        exact ⟨b + d * q, by
          calc a = h * b + (X ^ n - 1) * q := by rw [← hq]; ring
            _ = h * (b + d * q) := by rw [← hmul]; ring⟩
      · rintro ⟨q, hq⟩
        exact ⟨mk q, by rw [hq, map_mul]⟩
    exact hker_iff.trans (hdvd_iff.trans hid_iff.symm)
  have : Module.Finite F Q := Module.Finite.equiv e.symm.symm
  have hrn := φ.finrank_range_add_finrank_ker
  rw [hrange, hker] at hrn
  have hQ_dim : Module.finrank F Q = n := by
    rw [e.symm.finrank_eq, Module.finrank_fin_fun]
  have hker_dim : Module.finrank F (Ideal.span ({mk h} : Set Q)) = n - h.natDegree :=
    TauCeti.finrank_ideal_span_mk_cyclicQuot hh_Xn
  have hker_dim' : Module.finrank F ((Ideal.span ({mk h} : Set Q)).restrictScalars F) =
      n - h.natDegree := hker_dim
  have hsum : d.natDegree + h.natDegree = n := by
    rw [← natDegree_mul hd0 hh0, hmul, natDegree_X_pow_sub_one]
  rw [hQ_dim, hker_dim'] at hrn
  omega

private lemma foldr_gcd_spec [DecidableEq F] {ℓ : ℕ}
    (gen : Fin ℓ → F[X]) (b : F[X]) :
    (Fin.foldr ℓ (fun j acc ↦ EuclideanDomain.gcd (gen j) acc) b ∣ b) ∧
      (∀ j : Fin ℓ, Fin.foldr ℓ (fun j acc ↦ EuclideanDomain.gcd (gen j) acc) b ∣ gen j) ∧
      (∀ q : F[X], q ∣ b → (∀ j : Fin ℓ, q ∣ gen j) →
        q ∣ Fin.foldr ℓ (fun j acc ↦ EuclideanDomain.gcd (gen j) acc) b) := by
  induction ℓ with
  | zero => exact ⟨dvd_rfl, fun j ↦ j.elim0, fun _ hq _ ↦ hq⟩
  | succ m ih =>
    obtain ⟨hb, hgen, huniv⟩ := ih (gen ∘ Fin.succ)
    rw [Fin.foldr_succ]
    refine ⟨(EuclideanDomain.gcd_dvd_right _ _).trans hb, fun j ↦ ?_, fun q hqb hqgen ↦ ?_⟩
    · refine Fin.cases (EuclideanDomain.gcd_dvd_left _ _) ?_ j
      intro j'; exact (EuclideanDomain.gcd_dvd_right _ _).trans (hgen j')
    · exact EuclideanDomain.dvd_gcd (hqgen 0) (huniv q hqb (fun j' ↦ hqgen j'.succ))

/-- **Aydin–Siap–Ray-Chaudhuri dimension formula** for 1-generator QC codes over a field `F`. -/
theorem finrank_qcOneGenCode {n ℓ : ℕ} [DecidableEq F] [NeZero n] (gen : Fin ℓ → F[X]) :
    Module.finrank F (qcOneGenCode n ℓ gen) =
      n - (Fin.foldr ℓ (fun j acc ↦ EuclideanDomain.gcd (gen j) acc) (X ^ n - 1)).natDegree :=
  have ⟨hd_Xn, hd_gen, hd_univ⟩ := foldr_gcd_spec gen (X ^ n - 1)
  finrank_qcOneGenCode_of_isGcd gen hd_Xn hd_gen hd_univ

/-- **Aydin–Siap–Ray-Chaudhuri dimension formula** for paired 1-generator QC codes
`qcOneGenPairCode n p₀ p₁` over a field `F`. -/
theorem finrank_qcOneGenPairCode {n : ℕ} [DecidableEq F] [NeZero n] (p₀ p₁ : F[X]) :
    Module.finrank F (qcOneGenPairCode n p₀ p₁) =
      n - (EuclideanDomain.gcd p₀ (EuclideanDomain.gcd p₁ (X ^ n - 1))).natDegree := by
  rw [qcOneGenPairCode_eq_map_qcOneGenCode, (fin2MulLinearEquivSum F n).finrank_map_eq,
    finrank_qcOneGenCode]
  rfl

/-- Coprime-multiplier dimension corollary for 1-generator QC codes `j ↦ g * f j`. -/
theorem finrank_qcOneGenCode_mul {n ℓ : ℕ} [DecidableEq F] [NeZero n] {g : F[X]}
    (hg : g ∣ X ^ n - 1) (f : Fin ℓ → F[X])
    (hcop : IsCoprime (Fin.foldr ℓ (fun j acc ↦ EuclideanDomain.gcd (f j) acc) 0)
      ((X ^ n - 1) / g)) :
    Module.finrank F (qcOneGenCode n ℓ (fun j ↦ g * f j)) = n - g.natDegree := by
  refine finrank_qcOneGenCode_of_isGcd (fun j ↦ g * f j) hg (fun j ↦ dvd_mul_right g (f j)) ?_
  intro q hqXn hqgen
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  have hmul : g * ((X ^ n - 1) / g) = X ^ n - 1 := EuclideanDomain.mul_div_cancel' hg0 hg
  have hd_f : ∀ j : Fin ℓ, q ∣ g * f j := hqgen
  let Fgcd := Fin.foldr ℓ (fun j acc ↦ EuclideanDomain.gcd (f j) acc) 0
  have hFgcd_spec := foldr_gcd_spec f 0
  have hq_gcd : q ∣ g * Fgcd := by
    have : ∀ j : Fin ℓ, q / EuclideanDomain.gcd q g ∣ f j := fun j ↦ by
      obtain ⟨r, hr⟩ := hd_f j
      let u := EuclideanDomain.gcd q g
      have hu0 : u ≠ 0 := fun h0 ↦ hg0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right q g))
      obtain ⟨q', hq'⟩ := EuclideanDomain.gcd_dvd_left q g
      obtain ⟨g', hg'⟩ := EuclideanDomain.gcd_dvd_right q g
      have hcop_qg : IsCoprime q' g' := by
        refine ⟨EuclideanDomain.gcdA q g, EuclideanDomain.gcdB q g, ?_⟩
        apply mul_left_cancel₀ hu0
        calc u * (EuclideanDomain.gcdA q g * q' + EuclideanDomain.gcdB q g * g')
            = (u * q') * EuclideanDomain.gcdA q g +
                (u * g') * EuclideanDomain.gcdB q g := by ring
          _ = u := by rw [← hq', ← hg', ← EuclideanDomain.gcd_eq_gcd_ab]
          _ = u * 1 := (mul_one u).symm
      have hq'div : q' ∣ g' * f j := ⟨r, mul_left_cancel₀ hu0 (by
        have hg_u : g = u * g' := hg'
        have hq_u : q = u * q' := hq'
        calc u * (g' * f j) = g * f j := by rw [hg_u, mul_assoc]
          _ = (u * q') * r := by rw [hr, hq_u]
          _ = u * (q' * r) := by ring)⟩
      have hdiv : q' ∣ f j := hcop_qg.dvd_of_dvd_mul_left hq'div
      have hq_div : q / u = q' := by rw [hq', mul_div_cancel_left₀ _ hu0]
      change q / u ∣ f j
      rwa [hq_div]
    have hq'Fgcd : q / EuclideanDomain.gcd q g ∣ Fgcd := hFgcd_spec.2.2 _ (dvd_zero _) this
    obtain ⟨t, ht⟩ := hq'Fgcd
    obtain ⟨g', hg'⟩ := EuclideanDomain.gcd_dvd_right q g
    have hmul_u := EuclideanDomain.mul_div_cancel'
      (fun h0 ↦ hg0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right q g)))
      (EuclideanDomain.gcd_dvd_left q g)
    exact ⟨g' * t, by
      calc g * Fgcd = (EuclideanDomain.gcd q g * g') * (q / EuclideanDomain.gcd q g * t) := by
            rw [← hg', ht]
        _ = (EuclideanDomain.gcd q g * (q / EuclideanDomain.gcd q g)) * (g' * t) := by ring
        _ = q * (g' * t) := by rw [hmul_u]⟩
  have hq_Xn : q ∣ g * ((X ^ n - 1) / g) := by rwa [hmul]
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨a * ((g * Fgcd) / q) + b * ((g * ((X ^ n - 1) / g)) / q), ?_⟩
  by_cases hq0 : q = 0
  · subst hq0; simp only [zero_dvd_iff] at hqXn; exact absurd hqXn (X_pow_sub_one_ne_zero n)
  · have h1 := EuclideanDomain.mul_div_cancel' hq0 hq_gcd
    have h2 := EuclideanDomain.mul_div_cancel' hq0 hq_Xn
    symm
    calc q * (a * (g * Fgcd / q) + b * (g * ((X ^ n - 1) / g) / q))
        = a * (q * (g * Fgcd / q)) + b * (q * (g * ((X ^ n - 1) / g) / q)) := by ring
      _ = a * (g * Fgcd) + b * (g * ((X ^ n - 1) / g)) := by rw [h1, h2]
      _ = g * (a * Fgcd + b * ((X ^ n - 1) / g)) := by ring
      _ = g := by rw [hab, mul_one]

/-- Coprime-multiplier dimension corollary for `qcOneGenPairCode n (g * f₀) (g * f₁)`. -/
theorem finrank_qcOneGenPairCode_mul {n : ℕ} [DecidableEq F] [NeZero n] {g f₀ f₁ : F[X]}
    (hg : g ∣ X ^ n - 1) (hcop : IsCoprime (EuclideanDomain.gcd f₀ f₁) ((X ^ n - 1) / g)) :
    Module.finrank F (qcOneGenPairCode n (g * f₀) (g * f₁)) = n - g.natDegree := by
  rw [qcOneGenPairCode_eq_map_qcOneGenCode, (fin2MulLinearEquivSum F n).finrank_map_eq]
  have hfun : (![g * f₀, g * f₁] : Fin 2 → F[X]) = fun j ↦ g * ![f₀, f₁] j := by
    ext j; fin_cases j <;> rfl
  rw [hfun]
  refine finrank_qcOneGenCode_mul hg ![f₀, f₁] ?_
  simpa [Fin.foldr_succ] using hcop

end QCFindim

end OneGenQC

noncomputable section MultiGenQC

/-- Multi-generator quasi-cyclic linear code `qcMultiGenCode n ℓ h gen ≤ Fin (ℓ * n) → R`, defined
as the join `⨆ r : Fin h, qcOneGenCode n ℓ (gen r)`. -/
def qcMultiGenCode {R : Type*} [CommRing R] (n ℓ h : ℕ) (gen : Fin h → Fin ℓ → R[X]) :
    LinearCode R (Fin (ℓ * n)) :=
  ⨆ r : Fin h, qcOneGenCode n ℓ (gen r)

/-- Defining equation for `qcMultiGenCode`. -/
theorem qcMultiGenCode_def {R : Type*} [CommRing R] (n ℓ h : ℕ) (gen : Fin h → Fin ℓ → R[X]) :
    qcMultiGenCode n ℓ h gen = ⨆ r : Fin h, qcOneGenCode n ℓ (gen r) := by rfl

/-- `(h * n) × (ℓ * n)` generator matrix for `qcMultiGenCode n ℓ h gen`, stacking the matrices
`qcOneGenMatrix n ℓ (gen r)`. -/
def qcMultiGenMatrix {R : Type*} [CommRing R] (n ℓ h : ℕ) (gen : Fin h → Fin ℓ → R[X]) :
    Matrix (Fin h × Fin n) (Fin (ℓ * n)) R :=
  Matrix.of fun (r, i) k ↦ qcOneGenMatrix n ℓ (gen r) i k

@[simp, grind =]
theorem qcMultiGenMatrix_apply {R : Type*} [CommRing R] (n ℓ h : ℕ)
    (gen : Fin h → Fin ℓ → R[X]) (r : Fin h) (i : Fin n) (k : Fin (ℓ * n)) :
    qcMultiGenMatrix n ℓ h gen (r, i) k = qcOneGenMatrix n ℓ (gen r) i k := by rfl

/-- Over any commutative ring `R`, `LinearMap.range (qcMultiGenMatrix n ℓ h gen).vecMulLinear`
equals `qcMultiGenCode n ℓ h gen`. -/
theorem range_vecMulLinear_qcMultiGenMatrix {R : Type*} [CommRing R] (n ℓ h : ℕ)
    (gen : Fin h → Fin ℓ → R[X]) :
    LinearMap.range (qcMultiGenMatrix n ℓ h gen).vecMulLinear = qcMultiGenCode n ℓ h gen := by
  classical
  rw [qcMultiGenCode_def]
  refine le_antisymm ?_ (iSup_le fun r ↦ ?_)
  · rintro _ ⟨A, rfl⟩
    have hsum : A ᵥ* qcMultiGenMatrix n ℓ h gen =
        ∑ r : Fin h, (fun i ↦ A (r, i)) ᵥ* qcOneGenMatrix n ℓ (gen r) := by
      ext k
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Fintype.sum_prod_type,
        qcMultiGenMatrix_apply]
    rw [Matrix.vecMulLinear_apply, hsum]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.mem_iSup_of_mem r ?_
    exact ⟨fun i ↦ A (r, i), rfl⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨fun (r', i) ↦ if r' = r then a i else 0, funext fun k ↦ ?_⟩
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
      qcMultiGenMatrix_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro r' _ hr'; simp [hr']
    · intro hm; exact absurd (Finset.mem_univ r) hm

/-- Over a field `F`,
`Matrix.generatedBy (qcMultiGenMatrix n ℓ h gen) = qcMultiGenCode n ℓ h gen`. -/
theorem generatedBy_qcMultiGenMatrix {F : Type*} [Field F] (n ℓ h : ℕ)
    (gen : Fin h → Fin ℓ → F[X]) :
    Matrix.generatedBy (qcMultiGenMatrix n ℓ h gen) = qcMultiGenCode n ℓ h gen := by
  rw [Matrix.generatedBy_def, range_vecMulLinear_qcMultiGenMatrix]

/-- Transporting `qcMultiGenCode n ℓ h gen` to interleaved coordinates yields an
`IsQuasiCyclicCode`. -/
theorem isQuasiCyclicCode_map_qcMultiGenCode {R : Type*} [CommRing R] (n ℓ h : ℕ) [NeZero n]
    (gen : Fin h → Fin ℓ → R[X]) :
    IsQuasiCyclicCode
      ((qcMultiGenCode n ℓ h gen).map
        (LinearEquiv.funCongrLeft R R (qcBlockToInterleavedEquiv ℓ n).symm).toLinearMap) := by
  rw [qcMultiGenCode_def, Submodule.map_iSup]
  intro c hc
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hc ⊢
  obtain ⟨f, hf, rfl⟩ := hc
  refine ⟨f.mapRange (qcShift R ℓ n) (map_zero _), fun r ↦ ?_, ?_⟩
  · exact isQuasiCyclicCode_map_qcBlockToInterleaved n ℓ (gen r) _ (hf r)
  · rw [Finsupp.sum_mapRange_index (fun _ ↦ rfl), map_finsuppSum]

end MultiGenQC

end QuasiCyclicSection

/-! ### Concrete `[Nontrivial]` positive and negative witnesses over `ZMod 2` -/

section ConcreteWitnesses

private lemma poly_two_eq_zero_zmod_two_qc : (2 : (ZMod 2)[X]) = 0 := by
  rw [← map_ofNat (C : ZMod 2 →+* (ZMod 2)[X]) 2]
  simp [show (2 : ZMod 2) = 0 by decide]

private lemma X_cube_add_X_add_one_dvd_qc :
    (X ^ 3 + X + 1 : (ZMod 2)[X]) ∣ X ^ 7 - 1 := by
  refine ⟨X ^ 4 + X ^ 2 + X + 1, ?_⟩
  have h2 := poly_two_eq_zero_zmod_two_qc
  calc (X ^ 7 - 1 : (ZMod 2)[X])
      = (X ^ 3 + X + 1) * (X ^ 4 + X ^ 2 + X + 1) -
          2 * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by ring
    _ = (X ^ 3 + X + 1) * (X ^ 4 + X ^ 2 + X + 1) := by rw [h2, zero_mul, sub_zero]

/-- Concrete `[14, 4]_2` and `[14, 7]_2` 1-generator QC code dimension witnesses over `ZMod 2`. -/
theorem finrank_qcOneGenCode_zmod_two_witness :
    Module.finrank (ZMod 2)
        (qcOneGenCode 7 2 (![X ^ 3 + X + 1, (X ^ 3 + X + 1) * X] : Fin 2 → (ZMod 2)[X])) = 4 ∧
      Module.finrank (ZMod 2)
        (qcOneGenCode 7 2 (![X ^ 3 + X + 1, X ^ 3 + X ^ 2 + 1] : Fin 2 → (ZMod 2)[X])) = 7 := by
  let p₀ : (ZMod 2)[X] := X ^ 3 + X + 1
  let p₁ : (ZMod 2)[X] := X ^ 3 + X ^ 2 + 1
  have hp₀_dvd : p₀ ∣ X ^ 7 - 1 := X_cube_add_X_add_one_dvd_qc
  have h1 : Module.finrank (ZMod 2) (qcOneGenCode 7 2 ![p₀, p₀ * X]) = 4 := by
    have hdim := finrank_qcOneGenCode_of_isGcd ![p₀, p₀ * X] hp₀_dvd
      (fun j ↦ by fin_cases j <;> simp) (fun q _ hq ↦ hq 0)
    have hdeg_le : p₀.natDegree ≤ 3 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      simp only [p₀, coeff_add, coeff_X_pow, coeff_X, coeff_one]
      have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      have hk3 : k ≠ 3 := by omega
      simp [hk0, hk3, hk1.symm]
    have hdeg_ge : 3 ≤ p₀.natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      simp only [p₀, coeff_add, coeff_X_pow, coeff_X, coeff_one]
      decide
    have hp₀_deg : p₀.natDegree = 3 := le_antisymm hdeg_le hdeg_ge
    rw [hdim, hp₀_deg]
  have h2 : Module.finrank (ZMod 2) (qcOneGenCode 7 2 ![p₀, p₁]) = 7 := by
    have hbez : X * p₀ + (X + 1) * p₁ = 1 := by
      have h20 := poly_two_eq_zero_zmod_two_qc
      calc X * p₀ + (X + 1) * p₁
          = 1 + 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X) := by dsimp only [p₀, p₁]; ring
        _ = 1 := by rw [h20, zero_mul, add_zero]
    have hdim := finrank_qcOneGenCode_of_isGcd (n := 7) ![p₀, p₁] (one_dvd _)
      (fun _ ↦ one_dvd _) fun q _ hq ↦ by
        rw [← hbez]
        exact dvd_add (dvd_mul_of_dvd_right (hq 0) X) (dvd_mul_of_dvd_right (hq 1) (X + 1))
    simpa using hdim
  exact ⟨h1, h2⟩

/-- Positive and negative `IsQuasiCyclicCode` witnesses over `ZMod 2` (`ℓ = 2`). -/
theorem isQuasiCyclicCode_zmod_two_witness :
    IsQuasiCyclicCode
        ((qcOneGenCode 7 2 (![X ^ 3 + X + 1, (X ^ 3 + X + 1) * X] : Fin 2 → (ZMod 2)[X])).map
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
            (qcBlockToInterleavedEquiv 2 7).symm).toLinearMap) ∧
      ¬ IsQuasiCyclicCode (ℓ := 2) (n := 2)
        (Submodule.span (ZMod 2) ({(![1, 0, 0, 0] : Fin (2 * 2) → ZMod 2)} :
          Set (Fin (2 * 2) → ZMod 2))) := by
  refine ⟨isQuasiCyclicCode_map_qcBlockToInterleaved 7 2 _, fun hqc ↦ ?_⟩
  have hmem := hqc ![1, 0, 0, 0] (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 := congrFun ha 2
  have hsh : qcShift (ZMod 2) 2 2 (![1, 0, 0, 0] : Fin (2 * 2) → ZMod 2) 2 = 1 := by
    rw [qcShift_apply_eq_iterate, iterate_cyclicShift_apply_val]
    decide
  rw [hsh, Pi.smul_apply] at h0
  simp at h0

end ConcreteWitnesses

end Coding
