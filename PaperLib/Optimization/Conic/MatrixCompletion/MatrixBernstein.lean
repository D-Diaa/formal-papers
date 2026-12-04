module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import PaperLib.Analysis.Matrix.NuclearNorm
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Golden–Thompson Inequality and Finite-Space Matrix Bernstein Inequality

This module establishes the real Golden–Thompson inequality and the Ahlswede–Winter / Recht
finite-space Matrix Bernstein inequality for independent uniform matrix sums under standard Lean
axioms.

## Main declarations

* `PaperLib.MatrixCompletion.trace_exp_add_le_trace_exp_mul_exp`: the real Golden–Thompson
  inequality `trace (exp (A + B)) ≤ trace (exp A * exp B)` for symmetric matrices `A` and `B`,
  proved from the trace power bound `trace ((X * Y) ^ 2^k) ≤ trace (X ^ 2^k * Y ^ 2^k)` and the
  Lie–Trotter product formula.
* `PaperLib.MatrixCompletion.hermitianDilation`: the symmetric block dilation `[[0, A], [Aᵀ, 0]]`
  of a rectangular real matrix `A`, with operator-norm preservation and trace-exponential bounds.
* `PaperLib.MatrixCompletion.card_l2_opNorm_sum_ge_le`: the Ahlswede–Winter / Recht finite-space
  Matrix Bernstein tail bound for sums of `s` independent uniformly sampled zero-mean matrices.

## References

* S. Golden, "Lower bounds for the Helmholtz function," *Phys. Rev.* **137** (1965), B1127–B1128.
* C. J. Thompson, "Inequality with applications in statistical mechanics," *J. Math. Phys.* **6**
  (1965), 1812–1813.
* R. Ahlswede and A. Winter, "Strong converse for identification via quantum channels," *IEEE
  Trans. Inform. Theory* **48** (2002), no. 3, 569–579.
* B. Recht, "A simpler approach to matrix completion," *J. Mach. Learn. Res.* **12** (2011),
  3413–3430, Theorem 3.2.
-/

public section

namespace PaperLib.MatrixCompletion

open scoped Matrix

/-! ### 1. Elementary Trace Power Inequality and Golden–Thompson Inequality -/

section GoldenThompson

private lemma mul_pow_eq_mul_pow_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) : ∀ m : ℕ, (A * B) ^ (m + 1) = A * (B * A) ^ m * B
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, mul_pow_eq_mul_pow_mul A B m, pow_succ]
    simp only [Matrix.mul_assoc]

private lemma trace_mul_pow_comm {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) : ∀ m : ℕ, ((A * B) ^ m).trace = ((B * A) ^ m).trace
  | 0 => by simp
  | m + 1 => by
    rw [mul_pow_eq_mul_pow_mul A B m, Matrix.trace_mul_comm (A * (B * A) ^ m) B,
      ← Matrix.mul_assoc, ← pow_succ']

private lemma transpose_pow_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : ∀ m : ℕ, (A ^ m)ᵀ = Aᵀ ^ m
  | 0 => by simp
  | m + 1 => by rw [pow_succ, Matrix.transpose_mul, transpose_pow_eq A m, pow_succ']

private lemma trace_transpose_mul_self_nonneg {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) : 0 ≤ (Aᵀ * A).trace := by
  rw [Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A j i)

private lemma abs_trace_transpose_mul_le {n : Type*} [Fintype n]
    (A B : Matrix n n ℝ) :
    |(Aᵀ * B).trace| ≤ Real.sqrt ((Aᵀ * A).trace * (Bᵀ * B).trace) := by
  have htr (X Y : Matrix n n ℝ) :
      (Xᵀ * Y).trace = ∑ p : n × n, X p.2 p.1 * Y p.2 p.1 := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mul_apply]
  have hcs : ((Aᵀ * B).trace) ^ 2 ≤ (Aᵀ * A).trace * (Bᵀ * B).trace := by
    rw [htr A B, htr A A, htr B B]
    simpa only [sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (n × n)))
        (fun p ↦ A p.2 p.1) (fun p ↦ B p.2 p.1)
  have hnn : 0 ≤ (Aᵀ * A).trace * (Bᵀ * B).trace :=
    mul_nonneg (trace_transpose_mul_self_nonneg A) (trace_transpose_mul_self_nonneg B)
  have hsq : ((Aᵀ * B).trace) ^ 2 ≤ (Real.sqrt ((Aᵀ * A).trace * (Bᵀ * B).trace)) ^ 2 := by
    rwa [Real.sq_sqrt hnn]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _))

private lemma trace_pow_two_pow_ind {n : Type*} [Fintype n] [DecidableEq n] :
    ∀ k : ℕ,
      (∀ M : Matrix n n ℝ, |(M ^ (2 ^ (k + 1))).trace| ≤ ((Mᵀ * M) ^ (2 ^ k)).trace) ∧
      (∀ X Y : Matrix n n ℝ, Xᵀ = X → Yᵀ = Y →
        ((X * Y) ^ (2 ^ k)).trace ≤ (X ^ (2 ^ k) * Y ^ (2 ^ k)).trace)
  | 0 => by
    refine ⟨fun M ↦ ?_, fun X Y _ _ ↦ by simp⟩
    have h1 := abs_trace_transpose_mul_le Mᵀ M
    have htr : (M * Mᵀ).trace = (Mᵀ * M).trace := Matrix.trace_mul_comm M Mᵀ
    rw [Matrix.transpose_transpose] at h1
    rw [htr, Real.sqrt_mul_self (trace_transpose_mul_self_nonneg M)] at h1
    simpa [pow_two] using h1
  | k + 1 => by
    obtain ⟨ihP, ihR⟩ := trace_pow_two_pow_ind (n := n) k
    have hR : ∀ X Y : Matrix n n ℝ, Xᵀ = X → Yᵀ = Y →
        ((X * Y) ^ (2 ^ (k + 1))).trace ≤ (X ^ (2 ^ (k + 1)) * Y ^ (2 ^ (k + 1))).trace := by
      intro X Y hX hY
      have h1 := (le_abs_self _).trans (ihP (X * Y))
      have hcomm : (((X * Y)ᵀ * (X * Y)) ^ (2 ^ k)).trace =
          ((X ^ 2 * Y ^ 2) ^ (2 ^ k)).trace := by
        rw [Matrix.transpose_mul, hX, hY, show Y * X * (X * Y) = Y * (X ^ 2 * Y) by
          simp only [sq, Matrix.mul_assoc], trace_mul_pow_comm Y (X ^ 2 * Y)]
        congr 2; simp only [sq, Matrix.mul_assoc]
      have hX2 : (X ^ 2)ᵀ = X ^ 2 := by rw [transpose_pow_eq, hX]
      have hY2 : (Y ^ 2)ᵀ = Y ^ 2 := by rw [transpose_pow_eq, hY]
      have h2 := ihR (X ^ 2) (Y ^ 2) hX2 hY2
      rw [← pow_mul, ← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by ring] at h2
      exact h1.trans (hcomm.trans_le h2)
    refine ⟨fun M ↦ ?_, hR⟩
    have hpow : M ^ (2 ^ (k + 2)) = (M ^ 2) ^ (2 ^ (k + 1)) := by
      rw [← pow_mul]; congr 1; ring
    have h1 : |(M ^ (2 ^ (k + 2))).trace| ≤ (((M ^ 2)ᵀ * (M ^ 2)) ^ (2 ^ k)).trace := by
      rw [hpow]; exact ihP (M ^ 2)
    have hcomm : (((M ^ 2)ᵀ * (M ^ 2)) ^ (2 ^ k)).trace =
        (((Mᵀ * M) * (M * Mᵀ)) ^ (2 ^ k)).trace := by
      rw [transpose_pow_eq, show Mᵀ ^ 2 * M ^ 2 = Mᵀ * (Mᵀ * M * M) by
        simp only [sq, Matrix.mul_assoc], trace_mul_pow_comm Mᵀ (Mᵀ * M * M)]
      congr 2; simp only [Matrix.mul_assoc]
    have h2 : (((Mᵀ * M) * (M * Mᵀ)) ^ (2 ^ k)).trace ≤
        ((Mᵀ * M) ^ (2 ^ k) * (M * Mᵀ) ^ (2 ^ k)).trace :=
      ihR (Mᵀ * M) (M * Mᵀ) (by simp) (by simp)
    let A := (Mᵀ * M) ^ (2 ^ k)
    let B := (M * Mᵀ) ^ (2 ^ k)
    have hAT : Aᵀ = A := by simp [A]
    have hBT : Bᵀ = B := by simp [B]
    have h3 : (A * B).trace ≤ Real.sqrt ((Aᵀ * A).trace * (Bᵀ * B).trace) := by
      simpa only [hAT] using (le_abs_self (Aᵀ * B).trace).trans (abs_trace_transpose_mul_le A B)
    have hAA : Aᵀ * A = (Mᵀ * M) ^ (2 ^ (k + 1)) := by
      rw [hAT]; dsimp [A]; rw [← pow_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring]
    have hBB : Bᵀ * B = (M * Mᵀ) ^ (2 ^ (k + 1)) := by
      rw [hBT]; dsimp [B]; rw [← pow_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring]
    have htr_eq : (Bᵀ * B).trace = (Aᵀ * A).trace := by
      rw [hAA, hBB, trace_mul_pow_comm M Mᵀ]
    have hnn : 0 ≤ (Aᵀ * A).trace := trace_transpose_mul_self_nonneg A
    rw [htr_eq, ← sq, Real.sqrt_sq hnn, hAA] at h3
    exact h1.trans ((hcomm.trans_le h2).trans h3)

private lemma norm_one_le_one_of_normedRing {𝔸 : Type*} [NormedRing 𝔸]
    (h1 : ‖(1 : 𝔸)‖ ≤ 1) :
    ∀ (W : 𝔸) {C : ℝ}, ‖W‖ ≤ C → 1 ≤ C → ∀ m : ℕ, ‖W ^ m‖ ≤ C ^ m
  | _, _, _, _, 0 => by simpa using h1
  | W, _, hW, _, m + 1 =>
      (norm_pow_le' W (Nat.succ_pos m)).trans (pow_le_pow_left₀ (norm_nonneg W) hW _)

private lemma norm_pow_sub_pow_le {𝔸 : Type*} [NormedRing 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1)
    (Z W : 𝔸) {C : ℝ} (hZ : ‖Z‖ ≤ C) (hW : ‖W‖ ≤ C) (hC : 1 ≤ C) :
    ∀ m : ℕ, ‖Z ^ m - W ^ m‖ ≤ (m : ℝ) * C ^ m * ‖Z - W‖
  | 0 => by simp
  | m + 1 => by
    have hdecomp : Z ^ (m + 1) - W ^ (m + 1) = (Z - W) * W ^ m + Z * (Z ^ m - W ^ m) := by
      rw [pow_succ', pow_succ']; noncomm_ring
    have hC0 : 0 ≤ C := by linarith
    have hWm : ‖W ^ m‖ ≤ C ^ m := norm_one_le_one_of_normedRing h1 W hW hC m
    have h1' : ‖(Z - W) * W ^ m‖ ≤ C ^ (m + 1) * ‖Z - W‖ := by
      calc ‖(Z - W) * W ^ m‖ ≤ ‖Z - W‖ * ‖W ^ m‖ := norm_mul_le _ _
        _ ≤ ‖Z - W‖ * C ^ m := mul_le_mul_of_nonneg_left hWm (norm_nonneg _)
        _ ≤ ‖Z - W‖ * C ^ (m + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [pow_succ]; nlinarith [pow_nonneg hC0 m]
        _ = C ^ (m + 1) * ‖Z - W‖ := mul_comm _ _
    have h2 : ‖Z * (Z ^ m - W ^ m)‖ ≤ (m : ℝ) * C ^ (m + 1) * ‖Z - W‖ := by
      calc ‖Z * (Z ^ m - W ^ m)‖ ≤ ‖Z‖ * ‖Z ^ m - W ^ m‖ := norm_mul_le _ _
        _ ≤ C * ((m : ℝ) * C ^ m * ‖Z - W‖) :=
            mul_le_mul hZ (norm_pow_sub_pow_le h1 Z W hZ hW hC m) (norm_nonneg _) hC0
        _ = (m : ℝ) * C ^ (m + 1) * ‖Z - W‖ := by rw [pow_succ]; ring
    rw [hdecomp]
    calc ‖(Z - W) * W ^ m + Z * (Z ^ m - W ^ m)‖
        ≤ ‖(Z - W) * W ^ m‖ + ‖Z * (Z ^ m - W ^ m)‖ := norm_add_le _ _
      _ ≤ C ^ (m + 1) * ‖Z - W‖ + (m : ℝ) * C ^ (m + 1) * ‖Z - W‖ := add_le_add h1' h2
      _ = ((m + 1 : ℕ) : ℝ) * C ^ (m + 1) * ‖Z - W‖ := by push_cast; ring

private lemma hasSum_real_exp_series (r : ℝ) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * r ^ k) (Real.exp r) := by
  have he := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) r
  rw [← Real.exp_eq_exp_ℝ] at he
  refine he.congr_fun fun k ↦ ?_
  rw [NormedSpace.expSeries_apply_eq, smul_eq_mul]

private lemma norm_le_of_hasSum_le {𝔸 : Type*} [NormedAddCommGroup 𝔸]
    {f : ℕ → 𝔸} {g : ℕ → ℝ} {a : 𝔸} {b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hle : ∀ k, ‖f k‖ ≤ g k) : ‖a‖ ≤ b := by
  have hnf : Summable (fun k ↦ ‖f k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hg.summable
  calc ‖a‖ = ‖∑' k, f k‖ := by rw [hf.tsum_eq]
    _ ≤ ∑' k, ‖f k‖ := norm_tsum_le_tsum_norm hnf
    _ ≤ ∑' k, g k := hnf.tsum_le_tsum hle hg.summable
    _ = b := hg.tsum_eq

private lemma norm_exp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (X : 𝔸) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • X ^ k) (NormedSpace.exp X) :=
    (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) X).congr_fun fun k ↦
      (NormedSpace.expSeries_apply_eq X k).symm
  have htail : HasSum (fun k : ℕ ↦ ((k + 2).factorial : ℝ)⁻¹ • X ^ (k + 2))
      (NormedSpace.exp X - 1 - X) := by
    have h1 := (hasSum_nat_add_iff' 2).mpr hsum
    simpa [Finset.sum_range_succ, sub_sub, add_comm] using h1
  have hbound_sum : HasSum (fun k : ℕ ↦ ‖X‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖X‖ ^ k))
      (‖X‖ ^ 2 * Real.exp ‖X‖) :=
    (hasSum_real_exp_series ‖X‖).mul_left (‖X‖ ^ 2)
  refine norm_le_of_hasSum_le htail hbound_sum fun k ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hpow : ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ (k + 2) := norm_pow_le' X (by omega)
  have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hinv : (((k + 2).factorial : ℝ)⁻¹) ≤ (k.factorial : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac
  calc (((k + 2).factorial : ℝ)⁻¹) * ‖X ^ (k + 2)‖
      ≤ (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2) :=
        mul_le_mul hinv hpow (norm_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ‖X‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) := by rw [pow_add]; ring

private lemma norm_exp_le_exp_norm {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (h1 : ‖(1 : 𝔸)‖ ≤ 1) (X : 𝔸) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • X ^ k) (NormedSpace.exp X) :=
    (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) X).congr_fun fun k ↦
      (NormedSpace.expSeries_apply_eq X k).symm
  refine norm_le_of_hasSum_le hsum (hasSum_real_exp_series ‖X‖) fun k ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hpow : ‖X ^ k‖ ≤ ‖X‖ ^ k := by
    cases k with
    | zero => simpa using h1
    | succ j => exact norm_pow_le' X (Nat.succ_pos j)
  exact mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma tendsto_exp_div_pow_two_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (NormedSpace.exp (((2 ^ k : ℝ)⁻¹) • A) *
        NormedSpace.exp (((2 ^ k : ℝ)⁻¹) • B)) ^ (2 ^ k))
      Filter.atTop (nhds (NormedSpace.exp (A + B))) := by
  open scoped Matrix.Norms.Operator in
  have h1_norm : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty n with hemp | hne
    · have h0 : (1 : Matrix n n ℝ) = 0 := by ext i; exact hemp.elim i
      rw [h0, norm_zero]; exact zero_le_one
    · rw [norm_one]
  have htend : Filter.Tendsto
      (fun k : ℕ ↦ ‖(NormedSpace.exp (((2 ^ k : ℝ)⁻¹) • A) *
        NormedSpace.exp (((2 ^ k : ℝ)⁻¹) • B)) ^ (2 ^ k) - NormedSpace.exp (A + B)‖)
      Filter.atTop (nhds 0) := by
    let M : ℝ := ‖A‖ + ‖B‖ + 1
    have hM : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg A, norm_nonneg B]
    have hM0 : 0 ≤ M := by linarith
    let K : ℝ := Real.exp M * (M ^ 2 + (1 + M) * M ^ 2 * Real.exp M +
      M ^ 2 * Real.exp M * (1 + M + M ^ 2 * Real.exp M) + M ^ 2 * Real.exp M)
    have hK0 : 0 ≤ K := by dsimp [K]; positivity
    have hstep (k : ℕ) :
        ‖(NormedSpace.exp (((2 ^ k : ℝ)⁻¹) • A) *
          NormedSpace.exp (((2 ^ k : ℝ)⁻¹) • B)) ^ (2 ^ k) - NormedSpace.exp (A + B)‖ ≤
          K * (2 : ℝ)⁻¹ ^ k := by
      let h : ℝ := (2 ^ k : ℝ)⁻¹
      have hh0 : 0 ≤ h := by dsimp [h]; positivity
      have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      let Z : Matrix n n ℝ := NormedSpace.exp (h • A) * NormedSpace.exp (h • B)
      let W : Matrix n n ℝ := NormedSpace.exp (h • (A + B))
      have hWpow : W ^ (2 ^ k) = NormedSpace.exp (A + B) := by
        have hpow_nat : ∀ m : ℕ, W ^ m = NormedSpace.exp (((m : ℝ) * h) • (A + B)) := by
          intro m; induction m with
          | zero => simp
          | succ j ih =>
            rw [pow_succ, ih, ← Matrix.exp_add_of_commute]
            · congr 1; push_cast; rw [add_mul, one_mul, add_smul]
            · exact ((Commute.refl (A + B)).smul_left _).smul_right _
        rw [hpow_nat (2 ^ k)]
        have hmul : ((2 ^ k : ℕ) : ℝ) * h = 1 := by
          dsimp [h]; push_cast; exact mul_inv_cancel₀ (by positivity)
        rw [hmul, one_smul]
      have hZ_norm : ‖Z‖ ≤ Real.exp (h * M) := by
        calc ‖Z‖
            ≤ ‖NormedSpace.exp (h • A)‖ * ‖NormedSpace.exp (h • B)‖ := norm_mul_le _ _
          _ ≤ Real.exp ‖h • A‖ * Real.exp ‖h • B‖ :=
              mul_le_mul (norm_exp_le_exp_norm h1_norm _) (norm_exp_le_exp_norm h1_norm _)
                (norm_nonneg _) (Real.exp_nonneg _)
          _ = Real.exp (h * (‖A‖ + ‖B‖)) := by
              rw [← Real.exp_add, norm_smul, norm_smul, Real.norm_of_nonneg hh0]; ring_nf
          _ ≤ Real.exp (h * M) := Real.exp_le_exp.mpr (by dsimp [M]; nlinarith)
      have hW_norm : ‖W‖ ≤ Real.exp (h * M) := by
        calc ‖W‖ ≤ Real.exp ‖h • (A + B)‖ := norm_exp_le_exp_norm h1_norm _
          _ ≤ Real.exp (h * (‖A‖ + ‖B‖)) := by
              rw [norm_smul, Real.norm_of_nonneg hh0]
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (norm_add_le A B) hh0)
          _ ≤ Real.exp (h * M) := Real.exp_le_exp.mpr (by dsimp [M]; nlinarith)
      have hC1 : 1 ≤ Real.exp (h * M) := Real.one_le_exp (mul_nonneg hh0 hM0)
      have hCpow : (Real.exp (h * M)) ^ (2 ^ k) = Real.exp M := by
        rw [← Real.exp_nat_mul]
        congr 1; dsimp [h]; push_cast; field_simp
      let RA := NormedSpace.exp (h • A) - 1 - h • A
      let RB := NormedSpace.exp (h • B) - 1 - h • B
      let RAB := NormedSpace.exp (h • (A + B)) - 1 - h • (A + B)
      have hA_le : ‖A‖ ≤ M := by dsimp [M]; linarith [norm_nonneg B]
      have hB_le : ‖B‖ ≤ M := by dsimp [M]; linarith [norm_nonneg A]
      have hAB_le : ‖A + B‖ ≤ M := (norm_add_le A B).trans (by dsimp [M]; linarith)
      have hRA : ‖RA‖ ≤ h ^ 2 * M ^ 2 * Real.exp M := by
        calc ‖RA‖
            ≤ ‖h • A‖ ^ 2 * Real.exp ‖h • A‖ := norm_exp_sub_one_sub_le (h • A)
          _ = h ^ 2 * ‖A‖ ^ 2 * Real.exp (h * ‖A‖) := by
              rw [norm_smul, Real.norm_of_nonneg hh0, mul_pow]
          _ ≤ h ^ 2 * M ^ 2 * Real.exp M :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg A) hA_le 2) (sq_nonneg h))
                (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg A])) (Real.exp_nonneg _)
                (by positivity)
      have hRB : ‖RB‖ ≤ h ^ 2 * M ^ 2 * Real.exp M := by
        calc ‖RB‖
            ≤ ‖h • B‖ ^ 2 * Real.exp ‖h • B‖ := norm_exp_sub_one_sub_le (h • B)
          _ = h ^ 2 * ‖B‖ ^ 2 * Real.exp (h * ‖B‖) := by
              rw [norm_smul, Real.norm_of_nonneg hh0, mul_pow]
          _ ≤ h ^ 2 * M ^ 2 * Real.exp M :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg B) hB_le 2) (sq_nonneg h))
                (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg B])) (Real.exp_nonneg _)
                (by positivity)
      have hRAB : ‖RAB‖ ≤ h ^ 2 * M ^ 2 * Real.exp M := by
        calc ‖RAB‖ ≤ ‖h • (A + B)‖ ^ 2 * Real.exp ‖h • (A + B)‖ :=
              norm_exp_sub_one_sub_le (h • (A + B))
          _ = h ^ 2 * ‖A + B‖ ^ 2 * Real.exp (h * ‖A + B‖) := by
              rw [norm_smul, Real.norm_of_nonneg hh0, mul_pow]
          _ ≤ h ^ 2 * M ^ 2 * Real.exp M :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hAB_le 2) (sq_nonneg h))
                (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg (A + B)])) (Real.exp_nonneg _)
                (by positivity)
      have hZW_eq : Z - W =
          (h • A) * (h • B) + (1 + h • A) * RB + RA * (1 + h • B + RB) - RAB := by
        have heA : NormedSpace.exp (h • A) = 1 + h • A + RA := by dsimp [RA]; abel
        have heB : NormedSpace.exp (h • B) = 1 + h • B + RB := by dsimp [RB]; abel
        have heAB : NormedSpace.exp (h • (A + B)) = 1 + h • (A + B) + RAB := by
          dsimp [RAB]; abel
        dsimp [Z, W]; rw [heA, heB, heAB, smul_add]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
        abel
      have ht1 : ‖(h • A) * (h • B)‖ ≤ h ^ 2 * M ^ 2 := by
        calc ‖(h • A) * (h • B)‖ ≤ ‖h • A‖ * ‖h • B‖ := norm_mul_le _ _
          _ = h ^ 2 * (‖A‖ * ‖B‖) := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hh0]; ring
          _ ≤ h ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left
              (by nlinarith [norm_nonneg A, norm_nonneg B]) (sq_nonneg h)
      have ht2 : ‖(1 + h • A) * RB‖ ≤ h ^ 2 * ((1 + M) * M ^ 2 * Real.exp M) := by
        have h1A : ‖(1 : Matrix n n ℝ) + h • A‖ ≤ 1 + M :=
          (norm_add_le _ _).trans (by
            rw [norm_smul, Real.norm_of_nonneg hh0]; nlinarith [norm_nonneg A])
        calc ‖(1 + h • A) * RB‖ ≤ ‖1 + h • A‖ * ‖RB‖ := norm_mul_le _ _
          _ ≤ (1 + M) * (h ^ 2 * M ^ 2 * Real.exp M) :=
              mul_le_mul h1A hRB (norm_nonneg _) (by positivity)
          _ = h ^ 2 * ((1 + M) * M ^ 2 * Real.exp M) := by ring
      have ht3 : ‖RA * (1 + h • B + RB)‖ ≤
          h ^ 2 * (M ^ 2 * Real.exp M * (1 + M + M ^ 2 * Real.exp M)) := by
        have hsq : h ^ 2 ≤ 1 := by nlinarith
        have hRB1 : ‖RB‖ ≤ M ^ 2 * Real.exp M :=
          hRB.trans (by
            have hnn : 0 ≤ M ^ 2 * Real.exp M := by positivity
            calc h ^ 2 * M ^ 2 * Real.exp M = h ^ 2 * (M ^ 2 * Real.exp M) := by ring
              _ ≤ 1 * (M ^ 2 * Real.exp M) := mul_le_mul_of_nonneg_right hsq hnn
              _ = M ^ 2 * Real.exp M := one_mul _)
        have h1B : ‖(1 : Matrix n n ℝ) + h • B + RB‖ ≤ 1 + M + M ^ 2 * Real.exp M :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans
              (by rw [norm_smul, Real.norm_of_nonneg hh0]; nlinarith [norm_nonneg B])) hRB1)
        calc ‖RA * (1 + h • B + RB)‖ ≤ ‖RA‖ * ‖1 + h • B + RB‖ := norm_mul_le _ _
          _ ≤ (h ^ 2 * M ^ 2 * Real.exp M) * (1 + M + M ^ 2 * Real.exp M) :=
              mul_le_mul hRA h1B (norm_nonneg _) (by positivity)
          _ = h ^ 2 * (M ^ 2 * Real.exp M * (1 + M + M ^ 2 * Real.exp M)) := by ring
      have hZW : ‖Z - W‖ ≤ h ^ 2 * (M ^ 2 + (1 + M) * M ^ 2 * Real.exp M +
          M ^ 2 * Real.exp M * (1 + M + M ^ 2 * Real.exp M) + M ^ 2 * Real.exp M) := by
        rw [hZW_eq]
        have hsub := norm_sub_le
          ((h • A) * (h • B) + (1 + h • A) * RB + RA * (1 + h • B + RB)) RAB
        have ha1 := norm_add_le
          ((h • A) * (h • B) + (1 + h • A) * RB) (RA * (1 + h • B + RB))
        have ha2 := norm_add_le ((h • A) * (h • B)) ((1 + h • A) * RB)
        linarith
      have hmain := norm_pow_sub_pow_le h1_norm Z W hZ_norm hW_norm hC1 (2 ^ k)
      rw [hWpow, hCpow] at hmain
      calc ‖Z ^ (2 ^ k) - NormedSpace.exp (A + B)‖
          ≤ ((2 ^ k : ℕ) : ℝ) * Real.exp M * ‖Z - W‖ := hmain
        _ ≤ ((2 ^ k : ℕ) : ℝ) * Real.exp M * (h ^ 2 * (M ^ 2 + (1 + M) * M ^ 2 * Real.exp M +
              M ^ 2 * Real.exp M * (1 + M + M ^ 2 * Real.exp M) + M ^ 2 * Real.exp M)) :=
            mul_le_mul_of_nonneg_left hZW (by positivity)
        _ = K * (2 : ℝ)⁻¹ ^ k := by
            have h2k : ((2 ^ k : ℕ) : ℝ) * h ^ 2 = (2 : ℝ)⁻¹ ^ k := by
              dsimp [h]; push_cast; rw [inv_pow]
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
              field_simp
              rw [← mul_pow]; norm_num
            calc ((2 ^ k : ℕ) : ℝ) * Real.exp M * (h ^ 2 *
                  (M ^ 2 + (1 + M) * M ^ 2 * Real.exp M +
                    M ^ 2 * Real.exp M * (1 + M + M ^ 2 * Real.exp M) + M ^ 2 * Real.exp M))
                = K * (((2 ^ k : ℕ) : ℝ) * h ^ 2) := by dsimp [K]; ring
              _ = K * (2 : ℝ)⁻¹ ^ k := by rw [h2k]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hstep ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul K
  exact tendsto_iff_norm_sub_tendsto_zero.mpr htend

/-- **Real Golden–Thompson inequality** (Golden 1965; Thompson 1965): for any real symmetric
(`IsHermitian`) matrices `A, B : Matrix n n ℝ`,
`trace (exp (A + B)) ≤ trace (exp A * exp B)`. -/
theorem trace_exp_add_le_trace_exp_mul_exp {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (NormedSpace.exp (A + B)).trace ≤ (NormedSpace.exp A * NormedSpace.exp B).trace := by
  have htr_cont : Continuous (Matrix.trace : Matrix n n ℝ → ℝ) := by
    have hsum : ∀ s : Finset n, Continuous fun M : Matrix n n ℝ ↦ ∑ i ∈ s, M i i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t ha ih =>
        have ha_cont : Continuous fun M : Matrix n n ℝ ↦ M a a :=
          (continuous_apply a).comp (continuous_apply a)
        exact (ha_cont.add ih).congr fun M ↦ by
          simp only [Pi.add_apply, Finset.sum_insert ha]
    exact hsum Finset.univ
  have hlim : Filter.Tendsto
      (fun k : ℕ ↦ ((NormedSpace.exp (((2 ^ k : ℝ)⁻¹) • A) *
        NormedSpace.exp (((2 ^ k : ℝ)⁻¹) • B)) ^ (2 ^ k)).trace)
      Filter.atTop (nhds (NormedSpace.exp (A + B)).trace) :=
    (htr_cont.tendsto _).comp (tendsto_exp_div_pow_two_pow A B)
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ?_)
  let X := NormedSpace.exp (((2 ^ k : ℝ)⁻¹) • A)
  let Y := NormedSpace.exp (((2 ^ k : ℝ)⁻¹) • B)
  have hXT : Xᵀ = X := by
    change (NormedSpace.exp (((2 ^ k : ℝ)⁻¹) • A))ᴴ = _
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial, hA.eq]
  have hYT : Yᵀ = Y := by
    change (NormedSpace.exp (((2 ^ k : ℝ)⁻¹) • B))ᴴ = _
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial, hB.eq]
  have hpow_eq (M : Matrix n n ℝ) : (NormedSpace.exp (((2 ^ k : ℝ)⁻¹) • M)) ^ (2 ^ k) =
      NormedSpace.exp M := by
    have hpow_nat : ∀ m : ℕ, (NormedSpace.exp (((2 ^ k : ℝ)⁻¹) • M)) ^ m =
        NormedSpace.exp (((m : ℝ) * (2 ^ k : ℝ)⁻¹) • M) := by
      intro m; induction m with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, ih, ← Matrix.exp_add_of_commute]
        · congr 1; push_cast; rw [add_mul, one_mul, add_smul]
        · exact ((Commute.refl M).smul_left _).smul_right _
    rw [hpow_nat (2 ^ k)]
    have hmul : ((2 ^ k : ℕ) : ℝ) * (2 ^ k : ℝ)⁻¹ = 1 := by
      push_cast; exact mul_inv_cancel₀ (by positivity)
    rw [hmul, one_smul]
  have hle := (trace_pow_two_pow_ind (n := n) k).2 X Y hXT hYT
  rwa [hpow_eq A, hpow_eq B] at hle

end GoldenThompson

/-! ### 2. Spectral Exponential Bounds and Hermitian Dilation -/

section SpectralAndDilation

open scoped Matrix.Norms.L2Operator

private lemma posSemidef_conj_of_posSemidef {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (B : Matrix n n ℝ) :
    (B * A * Bᵀ).PosSemidef := by
  simpa [Matrix.mul_assoc] using hA.mul_mul_conjTranspose_same B

private lemma isHermitian_sum {ι n : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exp_eq_mul_exp_half {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ) :
    NormedSpace.exp K =
      NormedSpace.exp ((1 / 2 : ℝ) • K) * NormedSpace.exp ((1 / 2 : ℝ) • K) := by
  conv_lhs => rw [← one_smul ℝ K, ← add_halves (1 : ℝ), add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl K).smul_left _).smul_right _)

private lemma trace_exp_mul_le_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {K A B : Matrix n n ℝ} (hK : K.IsHermitian) (hAB : (B - A).PosSemidef) :
    (NormedSpace.exp K * A).trace ≤ (NormedSpace.exp K * B).trace := by
  suffices h : 0 ≤ (NormedSpace.exp K * (B - A)).trace by
    rw [Matrix.mul_sub, Matrix.trace_sub] at h; linarith
  let E := NormedSpace.exp ((1 / 2 : ℝ) • K)
  have hET : Eᵀ = E := by
    change (NormedSpace.exp ((1 / 2 : ℝ) • K))ᴴ = _
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial, hK.eq]
  rw [exp_eq_mul_exp_half K, Matrix.mul_assoc, Matrix.trace_mul_comm]
  change 0 ≤ (E * (B - A) * E).trace
  have hpsd : (E * (B - A) * E).PosSemidef := by
    simpa only [hET] using posSemidef_conj_of_posSemidef hAB E
  exact hpsd.trace_nonneg

private lemma isHermitian_spectral_decomp {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ (U : Matrix n n ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  have hU1 : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff' (n := n) (α := ℝ)).mp hA.eigenvectorUnitary.2
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hU2 : U * Uᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff (n := n) (α := ℝ)).mp hA.eigenvectorUnitary.2
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  refine ⟨U, hU1, hU2, ?_⟩
  have hspec := hA.spectral_theorem
  simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hspec

private lemma isUnit_of_mul_transpose_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (h1 : Uᵀ * U = 1) (h2 : U * Uᵀ = 1) :
    ∃ u : (Matrix n n ℝ)ˣ, (u : Matrix n n ℝ) = U ∧
      ((u⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) = Uᵀ :=
  ⟨⟨U, Uᵀ, h2, h1⟩, rfl, rfl⟩

private lemma exp_pi_apply {n : Type*} (v : n → ℝ) (i : n) :
    NormedSpace.exp v i = Real.exp (v i) := by
  rw [NormedSpace.exp_eq_tsum_rat]
  have hs : Summable fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ • v ^ k : n → ℝ) := by
    rw [Pi.summable]
    intro j
    refine (hasSum_real_exp_series (v j)).summable.congr fun k ↦ ?_
    simp [Rat.smul_def]
  have hsum := hs.hasSum.map (Pi.evalAddMonoidHom (fun _ : n ↦ ℝ) i) (continuous_apply i)
  have h' : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (v i) ^ k)
      ((∑' k : ℕ, ((k.factorial : ℚ)⁻¹ • v ^ k : n → ℝ)) i) := by
    refine hsum.congr_fun fun k ↦ ?_
    simp [Rat.smul_def]
  exact h'.unique (hasSum_real_exp_series (v i))

private lemma toEuclideanLin_apply_ofLp {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A.mulVec x.ofLp) i := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma norm_toEuclideanLin_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  simpa [Matrix.l2_opNorm_def] using
    ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).le_opNorm x

private lemma abs_eigenvalues_le_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    |hA.eigenvalues i| ≤ ‖A‖ := by
  let v : EuclideanSpace ℝ n := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have hv_eig : A.toEuclideanLin v = hA.eigenvalues i • v := by
    have h := hA.mulVec_eigenvectorBasis i
    ext j
    simpa [toEuclideanLin_apply_ofLp, v] using congrFun h j
  have hle : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := norm_toEuclideanLin_le A v
  rw [hv_eig, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, mul_one] at hle
  exact hle

private lemma l2_opNorm_le_of_abs_eigenvalues_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (heig : ∀ i : n, |hA.eigenvalues i| ≤ c) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  have hcoeff := hA.eigenvectorBasis.sum_repr' x
  have hnorm_x : ‖x‖ ^ 2 = ∑ i : n, (hA.eigenvectorBasis.repr x i) ^ 2 := by
    have h := hA.eigenvectorBasis.repr.norm_map x
    rw [← h, EuclideanSpace.real_norm_sq_eq]
  have hAx : A.toEuclideanLin x =
      ∑ i : n, (hA.eigenvalues i * hA.eigenvectorBasis.repr x i) • hA.eigenvectorBasis i := by
    conv_lhs => rw [← hcoeff]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ← hA.eigenvectorBasis.repr_apply_apply x i, mul_comm, mul_smul]
    congr 1
    apply PiLp.ext; intro j
    simpa [toEuclideanLin_apply_ofLp] using congrFun (hA.mulVec_eigenvectorBasis i) j
  have hnorm_Ax : ‖A.toEuclideanLin x‖ ^ 2 =
      ∑ i : n, (hA.eigenvalues i * hA.eigenvectorBasis.repr x i) ^ 2 := by
    have hrepr : hA.eigenvectorBasis.repr (A.toEuclideanLin x) =
        WithLp.toLp 2 (fun i : n ↦ hA.eigenvalues i * hA.eigenvectorBasis.repr x i) := by
      rw [hAx, map_sum]
      apply PiLp.ext; intro j
      simp [map_smul, hA.eigenvectorBasis.repr_self, Pi.single_apply]
    rw [← hA.eigenvectorBasis.repr.norm_map, hrepr, EuclideanSpace.real_norm_sq_eq]
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [hnorm_Ax, mul_pow, hnorm_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_pow]
    have h1 : (hA.eigenvalues i) ^ 2 ≤ c ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (heig i) 2
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hge : ‖A.toEuclideanLin x‖ ≤ c * ‖x‖ :=
    (abs_le_of_sq_le_sq' hsq (mul_nonneg hc (norm_nonneg x))).2
  exact hge

private lemma exists_abs_eigenvalues_ge_of_l2_opNorm_ge {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {t : ℝ} (ht : 0 < t) (hnorm : t ≤ ‖A‖) :
    ∃ i : n, t ≤ |hA.eigenvalues i| := by
  by_contra h
  push Not at h
  rcases isEmpty_or_nonempty n with hemp | hne
  · have hA0 : A = 0 := by ext i; exact hemp.elim i
    rw [hA0, norm_zero] at hnorm; linarith
  · let M := Finset.univ.sup' Finset.univ_nonempty (fun i : n ↦ |hA.eigenvalues i|)
    have hM_lt : M < t := by
      rw [Finset.sup'_lt_iff]; exact fun i _ ↦ h i
    have hM_nn : 0 ≤ M := le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i : n ↦ |hA.eigenvalues i|) (Finset.mem_univ (Classical.arbitrary n)))
    have hle : ‖A‖ ≤ M := l2_opNorm_le_of_abs_eigenvalues_le hA hM_nn fun i ↦
      Finset.le_sup' (fun j : n ↦ |hA.eigenvalues j|) (Finset.mem_univ i)
    linarith

private lemma posSemidef_smul_one_sub_of_l2_opNorm_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {c : ℝ} (hle : ‖A‖ ≤ c) :
    (c • (1 : Matrix n n ℝ) - A).PosSemidef := by
  obtain ⟨U, hU1, hU2, hspec⟩ := isHermitian_spectral_decomp hA
  have h1 : c • (1 : Matrix n n ℝ) - A =
      U * Matrix.diagonal (fun i ↦ c - hA.eigenvalues i) * Uᵀ := by
    have hc1 : c • (1 : Matrix n n ℝ) = U * Matrix.diagonal (fun _ ↦ c) * Uᵀ := by
      have hdiag : Matrix.diagonal (fun _ : n ↦ c) = c • (1 : Matrix n n ℝ) := by
        ext i j; simp [Matrix.diagonal, Matrix.one_apply]
      rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU2]
    conv_lhs => rw [hc1, hspec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rw [h1]
  refine posSemidef_conj_of_posSemidef ?_ U
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  simp only [Pi.zero_apply]
  have := (abs_le.mp ((abs_eigenvalues_le_l2_opNorm hA i).trans hle)).2
  linarith

/-- For a real symmetric matrix `X` with spectral norm `‖X‖ ≤ 1`,
`exp X ≤ 1 + X + X ^ 2` in the Loewner order. -/
theorem posSemidef_one_add_add_sq_sub_exp {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsHermitian) (hnorm : ‖X‖ ≤ 1) :
    ((1 : Matrix n n ℝ) + X + X * X - NormedSpace.exp X).PosSemidef := by
  obtain ⟨U, hU1, hU2, hspec⟩ := isHermitian_spectral_decomp hX
  obtain ⟨u, hu, huinv⟩ := isUnit_of_mul_transpose_eq_one hU1 hU2
  have hexp :
      NormedSpace.exp X = U * Matrix.diagonal (fun i ↦ Real.exp (hX.eigenvalues i)) * Uᵀ := by
    conv_lhs => rw [hspec]
    rw [← huinv, ← hu, Matrix.exp_units_conj, Matrix.exp_diagonal, hu, huinv]
    congr 2; congr 1; funext i; exact exp_pi_apply hX.eigenvalues i
  have hsq :
      X * X = U * Matrix.diagonal (fun i ↦ hX.eigenvalues i * hX.eigenvalues i) * Uᵀ := by
    conv_lhs => rw [hspec]
    calc U * Matrix.diagonal hX.eigenvalues * Uᵀ * (U * Matrix.diagonal hX.eigenvalues * Uᵀ)
        = U * Matrix.diagonal hX.eigenvalues * (Uᵀ * U) *
            Matrix.diagonal hX.eigenvalues * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hX.eigenvalues * Matrix.diagonal hX.eigenvalues) * Uᵀ := by
            rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ hX.eigenvalues i * hX.eigenvalues i) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
  have hdiff : (1 : Matrix n n ℝ) + X + X * X - NormedSpace.exp X =
      U * Matrix.diagonal (fun i ↦ 1 + hX.eigenvalues i + hX.eigenvalues i ^ 2 -
        Real.exp (hX.eigenvalues i)) * Uᵀ := by
    have hone : (1 : Matrix n n ℝ) = U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hU2]
    calc (1 : Matrix n n ℝ) + X + X * X - NormedSpace.exp X
        = U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ +
            U * Matrix.diagonal hX.eigenvalues * Uᵀ +
            U * Matrix.diagonal (fun i ↦ hX.eigenvalues i * hX.eigenvalues i) * Uᵀ -
            U * Matrix.diagonal (fun i ↦ Real.exp (hX.eigenvalues i)) * Uᵀ := by
              rw [← hone, ← hspec, ← hsq, ← hexp]
      _ = _ := by
          simp only [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub,
            ← Matrix.diagonal_add, ← Matrix.diagonal_sub]
          congr 2; congr 1; funext i; simp [sq]
  rw [hdiff]
  refine posSemidef_conj_of_posSemidef ?_ U
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  simp only [Pi.zero_apply]
  have habs : |hX.eigenvalues i| ≤ 1 := (abs_eigenvalues_le_l2_opNorm hX i).trans hnorm
  have hrb := Real.exp_bound habs (n := 2) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hrb
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hrb
  have h1 := (abs_le.mp hrb).2
  have hsq_abs : |hX.eigenvalues i| ^ 2 = (hX.eigenvalues i) ^ 2 := sq_abs _
  rw [hsq_abs] at h1
  norm_num at h1
  nlinarith [sq_nonneg (hX.eigenvalues i)]

private lemma trace_exp_eq_sum_exp_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).trace = ∑ i : n, Real.exp (hA.eigenvalues i) := by
  obtain ⟨U, hU1, hU2, hspec⟩ := isHermitian_spectral_decomp hA
  obtain ⟨u, hu, huinv⟩ := isUnit_of_mul_transpose_eq_one hU1 hU2
  conv_lhs => rw [hspec]
  rw [← huinv, ← hu, Matrix.exp_units_conj, Matrix.exp_diagonal,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, huinv, hU1, Matrix.one_mul,
    Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ exp_pi_apply hA.eigenvalues i

/-- Symmetric block dilation `[[0, A], [Aᵀ, 0]]` of a rectangular real matrix `A`. -/
def hermitianDilation {α β : Type*} (A : Matrix α β ℝ) : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  Matrix.fromBlocks 0 A Aᵀ 0

/-- Definitional equation for `hermitianDilation`. -/
theorem hermitianDilation_def {α β : Type*} (A : Matrix α β ℝ) :
    hermitianDilation A = Matrix.fromBlocks 0 A Aᵀ 0 := by
  unfold hermitianDilation; rfl

private lemma isHermitian_hermitianDilation {α β : Type*} (A : Matrix α β ℝ) :
    (hermitianDilation A).IsHermitian := by
  change (Matrix.fromBlocks (0 : Matrix α α ℝ) A Aᵀ (0 : Matrix β β ℝ))ᴴ = _
  rw [Matrix.fromBlocks_conjTranspose]
  simp [hermitianDilation, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma hermitianDilation_add {α β : Type*} (A B : Matrix α β ℝ) :
    hermitianDilation (A + B) = hermitianDilation A + hermitianDilation B := by
  simp [hermitianDilation, Matrix.fromBlocks_add]

private lemma hermitianDilation_smul {α β : Type*} (c : ℝ) (A : Matrix α β ℝ) :
    hermitianDilation (c • A) = c • hermitianDilation A := by
  simp [hermitianDilation, Matrix.fromBlocks_smul]

private lemma hermitianDilation_zero {α β : Type*} :
    hermitianDilation (0 : Matrix α β ℝ) = 0 := by
  simp [hermitianDilation, Matrix.fromBlocks_zero]

private lemma hermitianDilation_sum {ι α β : Type*}
    (s : Finset ι) (f : ι → Matrix α β ℝ) :
    hermitianDilation (∑ k ∈ s, f k) = ∑ k ∈ s, hermitianDilation (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermitianDilation_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hermitianDilation_add, ih]

private lemma hermitianDilation_mul_self {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) :
    hermitianDilation A * hermitianDilation A = Matrix.fromBlocks (A * Aᵀ) 0 0 (Aᵀ * A) := by
  simp [hermitianDilation, Matrix.fromBlocks_multiply]

private lemma l2_opNorm_transpose_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℝ) : ‖Mᵀ‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  have h1 :
      ‖Mᵀ.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ * (‖M‖ * ‖Mᵀ.toEuclideanLin x‖) := by
    rw [← real_inner_self_eq_norm_sq]
    have hadj : inner ℝ (Mᵀ.toEuclideanLin x) (Mᵀ.toEuclideanLin x) =
        inner ℝ x (M.toEuclideanLin (Mᵀ.toEuclideanLin x)) := by
      have h := LinearMap.adjoint_inner_left (Matrix.toEuclideanLin M) (Mᵀ.toEuclideanLin x) x
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial] at h
      exact h
    rw [hadj]
    have hcs := real_inner_le_norm x (M.toEuclideanLin (Mᵀ.toEuclideanLin x))
    have hM := norm_toEuclideanLin_le M (Mᵀ.toEuclideanLin x)
    exact hcs.trans (mul_le_mul_of_nonneg_left hM (norm_nonneg x))
  by_cases h0 : ‖Mᵀ.toEuclideanLin x‖ = 0
  · change ‖Mᵀ.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖
    rw [h0]; exact mul_nonneg (norm_nonneg M) (norm_nonneg x)
  · have hpos : 0 < ‖Mᵀ.toEuclideanLin x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    change ‖Mᵀ.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖
    nlinarith

private lemma l2_opNorm_hermitianDilation {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℝ) :
    ‖hermitianDilation A‖ = ‖A‖ := by
  have hT : ‖Aᵀ‖ = ‖A‖ :=
    le_antisymm (l2_opNorm_transpose_le A) (by simpa using l2_opNorm_transpose_le Aᵀ)
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun z ↦ ?_
    let x : EuclideanSpace ℝ α := WithLp.toLp 2 (fun i ↦ z (Sum.inl i))
    let y : EuclideanSpace ℝ β := WithLp.toLp 2 (fun j ↦ z (Sum.inr j))
    have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    have hDz_sq : ‖(hermitianDilation A).toEuclideanLin z‖ ^ 2 =
        ‖A.toEuclideanLin y‖ ^ 2 + ‖Aᵀ.toEuclideanLin x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hermitianDilation, toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, y]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [hermitianDilation, toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, x]
    have hAy : ‖A.toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖ := norm_toEuclideanLin_le A y
    have hATx : ‖Aᵀ.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
      simpa [hT] using norm_toEuclideanLin_le Aᵀ x
    have hsq : ‖(hermitianDilation A).toEuclideanLin z‖ ^ 2 ≤ (‖A‖ * ‖z‖) ^ 2 := by
      rw [hDz_sq, mul_pow, hz_sq]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hAy 2,
        pow_le_pow_left₀ (norm_nonneg _) hATx 2]
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (norm_nonneg A) (norm_nonneg z))).2
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (hermitianDilation A)) fun y ↦ ?_
    let z : EuclideanSpace ℝ (α ⊕ β) := WithLp.toLp 2 (Sum.elim 0 y)
    have hz_norm : ‖z‖ = ‖y‖ := by
      have hsq : ‖z‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
        simp [z]
      nlinarith [norm_nonneg z, norm_nonneg y]
    have hDz_norm : ‖A.toEuclideanLin y‖ ≤ ‖(hermitianDilation A).toEuclideanLin z‖ := by
      have hsq :
          ‖A.toEuclideanLin y‖ ^ 2 ≤ ‖(hermitianDilation A).toEuclideanLin z‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
        have h1 : ∑ i : α, ((hermitianDilation A).toEuclideanLin z (Sum.inl i)) ^ 2 =
            ∑ i : α, (A.toEuclideanLin y i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp [hermitianDilation, toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct,
              Fintype.sum_sum_type, z]
        rw [h1]
        linarith [Finset.sum_nonneg (s := (Finset.univ : Finset β)) fun j _ ↦
          sq_nonneg ((hermitianDilation A).toEuclideanLin z (Sum.inr j))]
      nlinarith [norm_nonneg (A.toEuclideanLin y),
        norm_nonneg ((hermitianDilation A).toEuclideanLin z)]
    calc ‖A.toEuclideanLin y‖ ≤ ‖(hermitianDilation A).toEuclideanLin z‖ := hDz_norm
      _ ≤ ‖hermitianDilation A‖ * ‖z‖ := norm_toEuclideanLin_le (hermitianDilation A) z
      _ = ‖hermitianDilation A‖ * ‖y‖ := by rw [hz_norm]

private lemma l2_opNorm_fromBlocks_diag_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℝ} {B : Matrix β β ℝ} {v : ℝ}
    (hv : 0 ≤ v) (hA : ‖A‖ ≤ v) (hB : ‖B‖ ≤ v) :
    ‖Matrix.fromBlocks A (0 : Matrix α β ℝ) (0 : Matrix β α ℝ) B‖ ≤ v := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hv fun z ↦ ?_
  let x : EuclideanSpace ℝ α := WithLp.toLp 2 (fun i ↦ z (Sum.inl i))
  let y : EuclideanSpace ℝ β := WithLp.toLp 2 (fun j ↦ z (Sum.inr j))
  have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  have hMz_sq : ‖(Matrix.fromBlocks A 0 0 B).toEuclideanLin z‖ ^ 2 =
      ‖A.toEuclideanLin x‖ ^ 2 + ‖B.toEuclideanLin y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, y]
  have hAx : ‖A.toEuclideanLin x‖ ≤ v * ‖x‖ :=
    (norm_toEuclideanLin_le A x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
  have hBy : ‖B.toEuclideanLin y‖ ≤ v * ‖y‖ :=
    (norm_toEuclideanLin_le B y).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg y))
  have hsq : ‖(Matrix.fromBlocks A 0 0 B).toEuclideanLin z‖ ^ 2 ≤ (v * ‖z‖) ^ 2 := by
    rw [hMz_sq, mul_pow, hz_sq]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hAx 2, pow_le_pow_left₀ (norm_nonneg _) hBy 2]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hv (norm_nonneg z))).2

private lemma trace_exp_neg_hermitianDilation {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (θ : ℝ) (A : Matrix α β ℝ) :
    (NormedSpace.exp (-(θ • hermitianDilation A))).trace =
      (NormedSpace.exp (θ • hermitianDilation A)).trace := by
  let J : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks 1 0 0 (-1)
  have hJJ : J * J = 1 := by simp [J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  let u : (Matrix (α ⊕ β) (α ⊕ β) ℝ)ˣ := ⟨J, J, hJJ, hJJ⟩
  have hconj : -(θ • hermitianDilation A) =
      (u : Matrix (α ⊕ β) (α ⊕ β) ℝ) * (θ • hermitianDilation A) *
        (↑u⁻¹ : Matrix (α ⊕ β) (α ⊕ β) ℝ) := by
    change -(θ • Matrix.fromBlocks 0 A Aᵀ 0) =
      J * (θ • Matrix.fromBlocks 0 A Aᵀ 0) * J
    simp [J, Matrix.fromBlocks_smul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
  rw [hconj, Matrix.exp_units_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  change (J * J * NormedSpace.exp (θ • hermitianDilation A)).trace = _
  rw [hJJ, Matrix.one_mul]

private lemma exp_mul_le_trace_exp_hermitianDilation {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α β ℝ} {θ t : ℝ}
    (hθ : 0 ≤ θ) (ht : 0 < t) (hnorm : t ≤ ‖A‖) :
    Real.exp (θ * t) ≤ (NormedSpace.exp (θ • hermitianDilation A)).trace := by
  let D := hermitianDilation A
  have hD : D.IsHermitian := isHermitian_hermitianDilation A
  have hD_norm : t ≤ ‖D‖ := by rwa [l2_opNorm_hermitianDilation]
  obtain ⟨i, hi⟩ := exists_abs_eigenvalues_ge_of_l2_opNorm_ge hD ht hD_norm
  obtain ⟨U, hU1, hU2, hDspec⟩ := isHermitian_spectral_decomp hD
  obtain ⟨u, hu, huinv⟩ := isUnit_of_mul_transpose_eq_one hU1 hU2
  rcases le_abs'.mp hi with hneg | hpos
  · rw [← trace_exp_neg_hermitianDilation θ A]
    have htr : (NormedSpace.exp (-(θ • D))).trace =
        ∑ j : α ⊕ β, Real.exp (-(θ * hD.eigenvalues j)) := by
      have hneg_spec : -(θ • D) =
          (u : Matrix _ _ ℝ) * Matrix.diagonal (fun j ↦ -(θ * hD.eigenvalues j)) *
            ((u⁻¹ : (Matrix _ _ ℝ)ˣ) : Matrix _ _ ℝ) := by
        rw [hu, huinv]
        conv_lhs => rw [hDspec]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul,
          ← Matrix.neg_mul, ← Matrix.mul_neg, ← Matrix.diagonal_neg]
        congr 2
      rw [hneg_spec, Matrix.exp_units_conj, Matrix.exp_diagonal, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, hu, huinv, hU1, Matrix.one_mul, Matrix.trace_diagonal]
      exact Finset.sum_congr rfl fun j _ ↦ exp_pi_apply (fun k ↦ -(θ * hD.eigenvalues k)) j
    rw [htr]
    calc Real.exp (θ * t) ≤ Real.exp (θ * (-hD.eigenvalues i)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hθ)
      _ = Real.exp (-(θ * hD.eigenvalues i)) := by ring_nf
      _ ≤ ∑ j : α ⊕ β, Real.exp (-(θ * hD.eigenvalues j)) :=
          Finset.single_le_sum (f := fun j ↦ Real.exp (-(θ * hD.eigenvalues j)))
            (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
  · have htr : (NormedSpace.exp (θ • D)).trace =
        ∑ j : α ⊕ β, Real.exp (θ * hD.eigenvalues j) := by
      have hpos_spec : θ • D =
          (u : Matrix _ _ ℝ) * Matrix.diagonal (fun j ↦ θ * hD.eigenvalues j) *
            ((u⁻¹ : (Matrix _ _ ℝ)ˣ) : Matrix _ _ ℝ) := by
        rw [hu, huinv]
        conv_lhs => rw [hDspec]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
        congr 2
      rw [hpos_spec, Matrix.exp_units_conj, Matrix.exp_diagonal, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, hu, huinv, hU1, Matrix.one_mul, Matrix.trace_diagonal]
      exact Finset.sum_congr rfl fun j _ ↦ exp_pi_apply (fun k ↦ θ * hD.eigenvalues k) j
    rw [htr]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpos hθ)).trans
      (Finset.single_le_sum (f := fun j ↦ Real.exp (θ * hD.eigenvalues j))
        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i))

private lemma trace_exp_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : 0 ≤ (NormedSpace.exp A).trace := by
  rw [trace_exp_eq_sum_exp_eigenvalues hA]
  exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le

end SpectralAndDilation

/-! ### 3. Finite-Space Matrix Bernstein Inequality (Ahlswede–Winter / Recht) -/

section MatrixBernstein

open scoped Matrix.Norms.L2Operator

private lemma avg_trace_exp_sum_le {ι α β : Type*} [Fintype ι] [Nonempty ι]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : ι → Matrix α β ℝ) {R v θ : ℝ}
    (hmean : ∑ ω : ι, f ω = 0)
    (hR : 0 < R) (hbound : ∀ ω : ι, ‖f ω‖ ≤ R)
    (hv : 0 ≤ v)
    (hvar₁ : ‖((Fintype.card ι : ℝ)⁻¹) • ∑ ω : ι, f ω * (f ω)ᵀ‖ ≤ v)
    (hvar₂ : ‖((Fintype.card ι : ℝ)⁻¹) • ∑ ω : ι, (f ω)ᵀ * f ω‖ ≤ v)
    (hθ0 : 0 ≤ θ) (hθR : θ ≤ R⁻¹) :
    ∀ s : ℕ,
      (((Fintype.card ι : ℝ) ^ s)⁻¹) *
        ∑ x : Fin s → ι,
          (NormedSpace.exp (θ • ∑ k : Fin s, hermitianDilation (f (x k)))).trace ≤
        ((Fintype.card α + Fintype.card β : ℕ) : ℝ) * Real.exp (θ ^ 2 * (s : ℝ) * v)
  | 0 => by
    simp only [pow_zero, inv_one, one_mul, Finset.univ_eq_empty, Finset.sum_empty, smul_zero,
      NormedSpace.exp_zero, Matrix.trace_one, Fintype.card_sum, Nat.cast_zero, mul_zero, zero_mul,
      Real.exp_zero, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
    exact le_rfl
  | s + 1 => by
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let D : ι → Matrix (α ⊕ β) (α ⊕ β) ℝ := fun ω ↦ hermitianDilation (f ω)
    let Mavg : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
      ((Fintype.card ι : ℝ)⁻¹) • ∑ ω : ι, NormedSpace.exp (θ • D ω)
    have hMavg_le :
        (Real.exp (θ ^ 2 * v) • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) - Mavg).PosSemidef := by
      have hquad (ω : ι) :
          ((1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) + θ • D ω + θ ^ 2 • (D ω * D ω) -
            NormedSpace.exp (θ • D ω)).PosSemidef := by
        have hnorm : ‖θ • D ω‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg hθ0, l2_opNorm_hermitianDilation]
          calc θ * ‖f ω‖
              ≤ R⁻¹ * R := mul_le_mul hθR (hbound ω) (norm_nonneg _) (inv_nonneg.mpr hR.le)
            _ = 1 := inv_mul_cancel₀ hR.ne'
        have hsmul_sq : (θ • D ω) * (θ • D ω) = θ ^ 2 • (D ω * D ω) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
        rw [← hsmul_sq]
        exact posSemidef_one_add_add_sq_sub_exp
          ((isHermitian_hermitianDilation (f ω)).smul (IsSelfAdjoint.all θ)) hnorm
      have hsum_psd := Matrix.posSemidef_sum (Finset.univ : Finset ι) fun ω _ ↦ hquad ω
      have havg_psd := hsum_psd.smul (inv_nonneg.mpr hcard_pos.le)
      have hDsum0 : ∑ ω : ι, D ω = 0 := by
        rw [← hermitianDilation_sum, hmean, hermitianDilation_zero]
      let Vmat : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
        ((Fintype.card ι : ℝ)⁻¹) • ∑ ω : ι, D ω * D ω
      have havg_eq : ((Fintype.card ι : ℝ)⁻¹) •
            ∑ ω : ι, ((1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) + θ • D ω +
              θ ^ 2 • (D ω * D ω) - NormedSpace.exp (θ • D ω)) =
          1 + θ ^ 2 • Vmat - Mavg := by
        have h1card :
            ((Fintype.card ι : ℝ)⁻¹) •
              (Fintype.card ι • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ)) =
              (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard_pos.ne', one_smul]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, ← Finset.smul_sum, hDsum0, smul_zero, add_zero, smul_sub, smul_add,
          h1card, Mavg, Vmat, smul_smul]
        rw [mul_comm (θ ^ 2) ((Fintype.card ι : ℝ)⁻¹)]
      rw [havg_eq] at havg_psd
      have hVmat_eq : Vmat = Matrix.fromBlocks
          (((Fintype.card ι : ℝ)⁻¹) • ∑ ω : ι, f ω * (f ω)ᵀ) 0 0
          (((Fintype.card ι : ℝ)⁻¹) • ∑ ω : ι, (f ω)ᵀ * f ω) := by
        dsimp [Vmat, D]
        simp_rw [hermitianDilation_mul_self]
        ext i j
        cases i <;> cases j <;> simp [Matrix.sum_apply, Matrix.smul_apply]
      have hVmat_herm : Vmat.IsHermitian := by
        dsimp [Vmat]
        refine (isHermitian_sum _ _ fun ω _ ↦ ?_).smul (IsSelfAdjoint.all _)
        have hDω := isHermitian_hermitianDilation (f ω)
        change (D ω * D ω)ᴴ = D ω * D ω
        rw [Matrix.conjTranspose_mul, hDω.eq]
      have hVmat_norm : ‖Vmat‖ ≤ v := by
        rw [hVmat_eq]
        exact l2_opNorm_fromBlocks_diag_le hv hvar₁ hvar₂
      have hv_psd : (v • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) - Vmat).PosSemidef :=
        posSemidef_smul_one_sub_of_l2_opNorm_le hVmat_herm hVmat_norm
      have hexp_psd : ((Real.exp (θ ^ 2 * v) - (1 + θ ^ 2 * v)) •
          (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ)).PosSemidef := by
        have hge : 0 ≤ Real.exp (θ ^ 2 * v) - (1 + θ ^ 2 * v) := by
          linarith [Real.add_one_le_exp (θ ^ 2 * v)]
        exact Matrix.PosSemidef.one.smul hge
      have hcomb := (hexp_psd.add (hv_psd.smul (sq_nonneg θ))).add havg_psd
      have hident :
          (Real.exp (θ ^ 2 * v) - (1 + θ ^ 2 * v)) • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) +
            θ ^ 2 • (v • 1 - Vmat) + (1 + θ ^ 2 • Vmat - Mavg) =
          Real.exp (θ ^ 2 * v) • 1 - Mavg := by
        simp only [smul_sub, sub_smul, add_smul, one_smul, smul_smul]
        abel
      rwa [hident] at hcomb
    have hsplit : ∑ x : Fin (s + 1) → ι,
        (NormedSpace.exp (θ • ∑ k : Fin (s + 1), D (x k))).trace =
        ∑ y : Fin s → ι, ∑ ω : ι,
          (NormedSpace.exp (θ • (∑ k : Fin s, D (y k)) + θ • D ω)).trace := by
      let e : (Fin (s + 1) → ι) ≃ (Fin s → ι) × ι :=
        { toFun := fun x ↦ (fun k ↦ x k.castSucc, x (Fin.last s))
          invFun := fun p ↦ Fin.snoc p.1 p.2
          left_inv := fun x ↦ by
            funext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp [Fin.snoc]
          right_inv := fun ⟨y, ω⟩ ↦ by
            ext k <;> simp [Fin.snoc] }
      rw [Fintype.sum_equiv e _ (fun p ↦
          (NormedSpace.exp (θ • (∑ k : Fin s, D (p.1 k)) + θ • D p.2)).trace) fun x ↦ by
            rw [Fin.sum_univ_castSucc, smul_add]; rfl,
        Fintype.sum_prod_type]
    have hstep_y (y : Fin s → ι) :
        ((Fintype.card ι : ℝ)⁻¹) * ∑ ω : ι,
          (NormedSpace.exp (θ • (∑ k : Fin s, D (y k)) + θ • D ω)).trace ≤
          Real.exp (θ ^ 2 * v) * (NormedSpace.exp (θ • ∑ k : Fin s, D (y k))).trace := by
      let Sy := θ • ∑ k : Fin s, D (y k)
      have hSy : Sy.IsHermitian :=
        (isHermitian_sum _ _ fun k _ ↦ isHermitian_hermitianDilation (f (y k))).smul
          (IsSelfAdjoint.all θ)
      have hgt (ω : ι) : (NormedSpace.exp (Sy + θ • D ω)).trace ≤
          (NormedSpace.exp Sy * NormedSpace.exp (θ • D ω)).trace :=
        trace_exp_add_le_trace_exp_mul_exp hSy
          ((isHermitian_hermitianDilation (f ω)).smul (IsSelfAdjoint.all θ))
      calc ((Fintype.card ι : ℝ)⁻¹) * ∑ ω : ι, (NormedSpace.exp (Sy + θ • D ω)).trace
          ≤ ((Fintype.card ι : ℝ)⁻¹) * ∑ ω : ι,
              (NormedSpace.exp Sy * NormedSpace.exp (θ • D ω)).trace :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hgt ω)
              (inv_nonneg.mpr hcard_pos.le)
        _ = (NormedSpace.exp Sy * Mavg).trace := by
            dsimp [Mavg]
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
        _ ≤ (NormedSpace.exp Sy *
              (Real.exp (θ ^ 2 * v) • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ))).trace :=
            trace_exp_mul_le_of_posSemidef hSy hMavg_le
        _ = Real.exp (θ ^ 2 * v) * (NormedSpace.exp Sy).trace := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have hih := avg_trace_exp_sum_le f hmean hR hbound hv hvar₁ hvar₂ hθ0 hθR s
    calc (((Fintype.card ι : ℝ) ^ (s + 1))⁻¹) *
          ∑ x : Fin (s + 1) → ι, (NormedSpace.exp (θ • ∑ k : Fin (s + 1), D (x k))).trace
        = (((Fintype.card ι : ℝ) ^ s)⁻¹) *
            ∑ y : Fin s → ι, (((Fintype.card ι : ℝ)⁻¹) *
              ∑ ω : ι,
                (NormedSpace.exp (θ • (∑ k : Fin s, D (y k)) + θ • D ω)).trace) := by
          rw [hsplit, pow_succ, mul_inv, ← Finset.mul_sum]; ring
      _ ≤ (((Fintype.card ι : ℝ) ^ s)⁻¹) *
            ∑ y : Fin s → ι, (Real.exp (θ ^ 2 * v) *
              (NormedSpace.exp (θ • ∑ k : Fin s, D (y k))).trace) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ hstep_y y) (by positivity)
      _ = Real.exp (θ ^ 2 * v) * ((((Fintype.card ι : ℝ) ^ s)⁻¹) *
            ∑ y : Fin s → ι, (NormedSpace.exp (θ • ∑ k : Fin s, D (y k))).trace) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ Real.exp (θ ^ 2 * v) *
            (((Fintype.card α + Fintype.card β : ℕ) : ℝ) *
              Real.exp (θ ^ 2 * (s : ℝ) * v)) :=
          mul_le_mul_of_nonneg_left hih (Real.exp_nonneg _)
      _ = ((Fintype.card α + Fintype.card β : ℕ) : ℝ) *
            Real.exp (θ ^ 2 * ((s + 1 : ℕ) : ℝ) * v) := by
          push_cast
          rw [← mul_assoc, mul_comm (Real.exp (θ ^ 2 * v)), mul_assoc, ← Real.exp_add]
          congr 2; ring

/-- **Finite-Space Matrix Bernstein Inequality** (Ahlswede–Winter 2002; Recht 2011, Thm. 3.2):
for `s` i.i.d. uniform draws `x : Fin s → ι` and a zero-mean matrix-valued function
`f : ι → Matrix α β ℝ` with uniform spectral-norm bound `‖f ω‖ ≤ R` (`0 < R`) and
variance bound `max(‖E[f fᵀ]‖, ‖E[fᵀ f]‖) ≤ v` (`0 ≤ v`), for every `t > 0`,
`ℙ(‖∑ k, f (x k)‖ ≥ t) ≤ (|α| + |β|) * exp (-t² / (4 s v + 2 R t))`. -/
theorem card_l2_opNorm_sum_ge_le {ι α β : Type*} [Fintype ι] [Nonempty ι]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : ι → Matrix α β ℝ) (s : ℕ) {R v t : ℝ}
    (hmean : ∑ ω : ι, f ω = 0)
    (hR : 0 < R) (hbound : ∀ ω : ι, ‖f ω‖ ≤ R)
    (hv : 0 ≤ v)
    (hvar₁ : ‖((Fintype.card ι : ℝ)⁻¹) • ∑ ω : ι, f ω * (f ω)ᵀ‖ ≤ v)
    (hvar₂ : ‖((Fintype.card ι : ℝ)⁻¹) • ∑ ω : ι, (f ω)ᵀ * f ω‖ ≤ v)
    (ht : 0 < t) :
    ((Finset.univ.filter fun x : Fin s → ι ↦ t ≤ ‖∑ k : Fin s, f (x k)‖).card : ℝ) /
        ((Fintype.card ι : ℝ) ^ s) ≤
      ((Fintype.card α + Fintype.card β : ℕ) : ℝ) *
        Real.exp (-t ^ 2 / (4 * ((s : ℝ) * v) + 2 * R * t)) := by
  let σ2 : ℝ := (s : ℝ) * v
  have hσ2 : 0 ≤ σ2 := mul_nonneg (Nat.cast_nonneg s) hv
  let θ : ℝ := if 2 * σ2 ≤ R * t then R⁻¹ else t / (2 * σ2)
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]; split_ifs with h
    · exact inv_nonneg.mpr hR.le
    · have hpos : 0 < 2 * σ2 := by nlinarith
      exact div_nonneg ht.le hpos.le
  have hθR : θ ≤ R⁻¹ := by
    dsimp [θ]; split_ifs with h
    · exact le_rfl
    · push Not at h
      have hpos : 0 < 2 * σ2 := by nlinarith
      rw [div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ hR]
      linarith
  let bad : Finset (Fin s → ι) :=
    Finset.univ.filter fun x : Fin s → ι ↦ t ≤ ‖∑ k : Fin s, f (x k)‖
  have hmarkov : Real.exp (θ * t) * ((bad.card : ℝ) / ((Fintype.card ι : ℝ) ^ s)) ≤
      (((Fintype.card ι : ℝ) ^ s)⁻¹) *
        ∑ x : Fin s → ι,
          (NormedSpace.exp (θ • ∑ k : Fin s, hermitianDilation (f (x k)))).trace := by
    rw [div_eq_inv_mul, ← mul_assoc, mul_comm (Real.exp (θ * t)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc Real.exp (θ * t) * (bad.card : ℝ)
        = ∑ _x ∈ bad, Real.exp (θ * t) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ bad,
            (NormedSpace.exp (θ • ∑ k : Fin s, hermitianDilation (f (x k)))).trace := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [← hermitianDilation_sum]
          exact exp_mul_le_trace_exp_hermitianDilation hθ0 ht (Finset.mem_filter.mp hx).2
      _ ≤ ∑ x : Fin s → ι,
            (NormedSpace.exp (θ • ∑ k : Fin s, hermitianDilation (f (x k)))).trace := by
          refine Finset.sum_le_univ_sum_of_nonneg fun x ↦ ?_
          rw [← hermitianDilation_sum]
          exact trace_exp_nonneg ((isHermitian_hermitianDilation _).smul (IsSelfAdjoint.all θ))
  have havg := avg_trace_exp_sum_le f hmean hR hbound hv hvar₁ hvar₂ hθ0 hθR s
  have hprob_θ : (bad.card : ℝ) / ((Fintype.card ι : ℝ) ^ s) ≤
      ((Fintype.card α + Fintype.card β : ℕ) : ℝ) * Real.exp (θ ^ 2 * σ2 - θ * t) := by
    have h1 := hmarkov.trans havg
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(θ * t))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
    refine h2.trans_eq ?_
    rw [← mul_assoc, mul_comm (Real.exp (-(θ * t))), mul_assoc, ← Real.exp_add]
    congr 2; dsimp [σ2]; ring
  have hexp_le : θ ^ 2 * σ2 - θ * t ≤ -t ^ 2 / (4 * σ2 + 2 * R * t) := by
    have hden : 0 < 4 * σ2 + 2 * R * t := by nlinarith
    dsimp [θ]; split_ifs with h
    · have h1 : R⁻¹ ^ 2 * σ2 - R⁻¹ * t ≤ -t / (2 * R) := by
        have hmul : R * (R⁻¹ ^ 2 * σ2 - R⁻¹ * t) ≤ R * (-t / (2 * R)) := by
          field_simp; linarith
        exact le_of_mul_le_mul_left hmul hR
      have h2 : -t / (2 * R) ≤ -t ^ 2 / (4 * σ2 + 2 * R * t) := by
        rw [div_le_div_iff₀ (by positivity) hden]; nlinarith
      exact h1.trans h2
    · push Not at h
      have hσ_pos : 0 < σ2 := by nlinarith
      have h1 : (t / (2 * σ2)) ^ 2 * σ2 - t / (2 * σ2) * t = -t ^ 2 / (4 * σ2) := by
        field_simp; ring
      rw [h1, div_le_div_iff₀ (by positivity) hden]
      have hpos3 : 0 ≤ t ^ 2 * (2 * R * t) := by positivity
      linarith
  exact hprob_θ.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))

end MatrixBernstein

end PaperLib.MatrixCompletion
