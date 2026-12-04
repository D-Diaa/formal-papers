module

public import PaperLib.NumberTheory.FlatExponentialSum.ComplexRIP
public import PaperLib.NumberTheory.FlatExponentialSum.ThinFourierIteration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-!
# Turán Power Sums, Thin Fourier Sets, and Explicit Coherence Bounds

This module formalizes Turán's power-sum maximum `turanPowerMax`, the normalized Vandermonde-type
power matrix `turanMatrix`, and the exact bridge identifying the column mutual coherence of
`turanMatrix N z` on unit-circle tuples with $n^{-1} M_{N - 1}(z)$ together with its complex and
realified Restricted Isometry Property consequences. Combining the dyadic residue iteration with
explicit prime-counting bounds, we establish the single-iteration and two-iteration explicit thin
Fourier residue set constructions modulo primes $N$, as well as the unconditional explicit complex
unit-tuple construction for Turán's problem and its low-coherence RIP matrix corollaries.

## Main declarations

- `FlatExponentialSum.turanPowerMax`, `FlatExponentialSum.turanMatrix`: Turán power-sum maximum and
  normalized power matrix.
- `FlatExponentialSum.isUnitNormCols_turanMatrix`, `FlatExponentialSum.columnCoherence_turanMatrix`,
  `FlatExponentialSum.isComplexRestrictedIsometry_turanMatrix`,
  `FlatExponentialSum.isRestrictedIsometry_realifyRIP_turanMatrix`,
  `FlatExponentialSum.turanPowerMax_residueRoots_eq`: Turán-to-coherence and RIP bridge.
- `FlatExponentialSum.exists_oneIter_thinFourier_set`,
  `FlatExponentialSum.exists_twoIter_thinFourier_set`,
  `FlatExponentialSum.exists_twoIter_thinFourier_set_simple`: explicit one-step and two-step thin
  Fourier residue sets modulo primes.
- `FlatExponentialSum.exists_turan_unitTuple`, `FlatExponentialSum.exists_turan_unitTuple_simple`,
  `FlatExponentialSum.exists_turan_unitTuple_inv_nat`,
  `FlatExponentialSum.exists_turan_coherence_rip_matrix`,
  `FlatExponentialSum.turanPowerSums_witness`: explicit Turán unit tuples and RIP matrices.
-/

@[expose] public section

namespace FlatExponentialSum

open PaperLib.NumberTheory (dyadicPrimes mem_dyadicPrimes_iff dyadicPrimes_nonempty
  card_dyadicPrimes_le card_dyadicPrimes_gt)

/-! ### Turán power-sum maximum, power matrix, and mutual coherence bridge -/

/-- Maximum power-sum magnitude $M_N(z) = \max_{1 \le k \le N} |\sum_{j = 1}^n z_j^k|$ of a tuple
$z \in \mathbb{C}^n$. -/
noncomputable def turanPowerMax {n : ℕ} (N : ℕ) (z : Fin n → ℂ) : ℝ :=
  (Finset.Icc 1 N).fold max 0 fun (k : ℕ) ↦ ‖∑ j : Fin n, (z j) ^ k‖

/-- Definitional unfolding of `turanPowerMax`. -/
theorem turanPowerMax_def {n : ℕ} (N : ℕ) (z : Fin n → ℂ) :
    turanPowerMax N z = (Finset.Icc 1 N).fold max 0 fun (k : ℕ) ↦ ‖∑ j : Fin n, (z j) ^ k‖ := rfl

/-- At horizon $N = 0$, `turanPowerMax 0 z` vanishes. -/
@[simp]
theorem turanPowerMax_zero {n : ℕ} (z : Fin n → ℂ) : turanPowerMax 0 z = 0 := by
  rw [turanPowerMax_def, show Finset.Icc 1 0 = ∅ by decide, Finset.fold_empty]

/-- `turanPowerMax` is always nonnegative. -/
theorem turanPowerMax_nonneg {n : ℕ} (N : ℕ) (z : Fin n → ℂ) : 0 ≤ turanPowerMax N z := by
  classical
  rw [turanPowerMax_def, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- Every power sum of order $1 \le k \le N$ is bounded in norm by `turanPowerMax N z`. -/
theorem norm_sum_pow_le_turanPowerMax {n N k : ℕ} (z : Fin n → ℂ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ‖∑ j : Fin n, (z j) ^ k‖ ≤ turanPowerMax N z := by
  classical
  rw [turanPowerMax_def, Finset.le_fold_max]
  exact Or.inr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkN⟩, le_rfl⟩

/-- Least-upper-bound characterization of `turanPowerMax`. -/
theorem turanPowerMax_le_iff {n N : ℕ} {z : Fin n → ℂ} {B : ℝ} :
    turanPowerMax N z ≤ B ↔
      0 ≤ B ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N → ‖∑ j : Fin n, (z j) ^ k‖ ≤ B := by
  classical
  rw [turanPowerMax_def, Finset.fold_max_le]
  exact ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun k hk1 hkN ↦ h k (Finset.mem_Icc.mpr ⟨hk1, hkN⟩)⟩,
    fun ⟨h0, h⟩ ↦ ⟨h0, fun k hk ↦ h k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2⟩⟩

/-- Monotonicity of `turanPowerMax` in the exponent horizon $N$. -/
theorem turanPowerMax_mono {n N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (z : Fin n → ℂ) :
    turanPowerMax N₁ z ≤ turanPowerMax N₂ z :=
  turanPowerMax_le_iff.mpr ⟨turanPowerMax_nonneg N₂ z,
    fun _ hk1 hkN₁ ↦ norm_sum_pow_le_turanPowerMax z hk1 (hkN₁.trans hN)⟩

/-- Normalized $n \times N$ Vandermonde-type matrix with $(j, k)$-entry $n^{-1/2} z_j^k$ for
$0 \le k < N$. -/
noncomputable def turanMatrix {n : ℕ} (N : ℕ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin N) ℂ :=
  Matrix.of fun (j : Fin n) (k : Fin N) ↦ (1 / Real.sqrt (n : ℝ) : ℂ) * (z j) ^ (k : ℕ)

/-- Definitional unfolding of `turanMatrix`. -/
theorem turanMatrix_def {n : ℕ} (N : ℕ) (z : Fin n → ℂ) :
    turanMatrix N z =
      Matrix.of fun (j : Fin n) (k : Fin N) ↦ (1 / Real.sqrt (n : ℝ) : ℂ) * (z j) ^ (k : ℕ) := rfl

/-- Entry evaluation of `turanMatrix`. -/
@[simp]
theorem turanMatrix_apply {n N : ℕ} (z : Fin n → ℂ) (j : Fin n) (k : Fin N) :
    turanMatrix N z j k = (1 / Real.sqrt (n : ℝ) : ℂ) * (z j) ^ (k : ℕ) := rfl

/-- When $n \ge 1$ and every $z_j$ lies on the unit circle, all columns of `turanMatrix N z` have
unit Euclidean $\ell_2$ norm. -/
theorem isUnitNormCols_turanMatrix {n N : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ}
    (hz : ∀ j : Fin n, ‖z j‖ = 1) : (turanMatrix N z).IsUnitNormCols := by
  rw [Matrix.isUnitNormCols_def]
  intro k
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [Matrix.cvecL2Norm_def, Matrix.cvecL2NormSq_def]
  have hterm : ∀ j : Fin n, ‖turanMatrix N z j k‖ ^ 2 = (n : ℝ)⁻¹ := fun j ↦ by
    rw [turanMatrix_apply, norm_mul, norm_pow, hz j, one_pow, mul_one, norm_div, norm_one,
      Complex.norm_real, Real.norm_of_nonneg hsq_pos.le, div_pow, one_pow,
      Real.sq_sqrt hn_pos.le, one_div]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hn_pos.ne', Real.sqrt_one]

private lemma norm_cvecInner_turanMatrix_of_lt {n N : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ}
    (hz : ∀ j : Fin n, ‖z j‖ = 1) {r s : Fin N} (hlt : (s : ℕ) < (r : ℕ)) :
    ‖Matrix.cvecInner (fun j ↦ turanMatrix N z j r) (fun j ↦ turanMatrix N z j s)‖ =
      (n : ℝ)⁻¹ * ‖∑ j : Fin n, (z j) ^ ((r : ℕ) - (s : ℕ))‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hinner : Matrix.cvecInner (fun j ↦ turanMatrix N z j r) (fun j ↦ turanMatrix N z j s) =
      (((n : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j : Fin n, (z j) ^ ((r : ℕ) - (s : ℕ)) := by
    rw [Matrix.cvecInner_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [turanMatrix_apply, turanMatrix_apply, map_mul, map_div₀, map_one, Complex.conj_ofReal]
    have hpow_split : (z j) ^ (r : ℕ) = (z j) ^ ((r : ℕ) - (s : ℕ)) * (z j) ^ (s : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
    have hunit_mul : (z j) ^ (s : ℕ) * starRingEnd ℂ ((z j) ^ (s : ℕ)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz j]; norm_num
    have hsc : (1 / (Real.sqrt (n : ℝ) : ℂ)) * (1 / (Real.sqrt (n : ℝ) : ℂ)) =
        (((n : ℝ)⁻¹ : ℝ) : ℂ) := by
      have hsqC : (Real.sqrt (n : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hn_pos.le
      rw [div_mul_div_comm, one_mul, hsqC, one_div, Complex.ofReal_inv]
    calc (1 / (Real.sqrt (n : ℝ) : ℂ) * (z j) ^ (r : ℕ)) *
          (1 / (Real.sqrt (n : ℝ) : ℂ) * (starRingEnd ℂ) ((z j) ^ (s : ℕ)))
        = ((1 / (Real.sqrt (n : ℝ) : ℂ)) * (1 / (Real.sqrt (n : ℝ) : ℂ))) *
            ((z j) ^ ((r : ℕ) - (s : ℕ)) *
              ((z j) ^ (s : ℕ) * starRingEnd ℂ ((z j) ^ (s : ℕ)))) := by
          rw [hpow_split]; ring
      _ = (((n : ℝ)⁻¹ : ℝ) : ℂ) * (z j) ^ ((r : ℕ) - (s : ℕ)) := by rw [hsc, hunit_mul, mul_one]
  rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]

/-- For $n \ge 1$, $N \ge 2$, and unit-circle entries $|z_j| = 1$, the mutual coherence of
`turanMatrix N z` equals $n^{-1} M_{N - 1}(z)$. -/
theorem columnCoherence_turanMatrix {n N : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ N) {z : Fin n → ℂ}
    (hz : ∀ j : Fin n, ‖z j‖ = 1) :
    (turanMatrix N z).columnCoherence = (n : ℝ)⁻¹ * turanPowerMax (N - 1) z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine le_antisymm ?_ ?_
  · rw [Matrix.columnCoherence_le_iff, Matrix.isCoherenceBounded_def]
    refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) (turanPowerMax_nonneg _ _), fun r s hrs ↦ ?_⟩
    have hval_ne : (r : ℕ) ≠ (s : ℕ) := fun h ↦ hrs (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · rw [Matrix.norm_cvecInner_comm, norm_cvecInner_turanMatrix_of_lt hn hz hlt]
      exact mul_le_mul_of_nonneg_left
        (norm_sum_pow_le_turanPowerMax z (by omega) (by omega)) (inv_nonneg.mpr hn_pos.le)
    · rw [norm_cvecInner_turanMatrix_of_lt hn hz hgt]
      exact mul_le_mul_of_nonneg_left
        (norm_sum_pow_le_turanPowerMax z (by omega) (by omega)) (inv_nonneg.mpr hn_pos.le)
  · rw [inv_mul_le_iff₀ hn_pos, turanPowerMax_le_iff]
    refine ⟨mul_nonneg hn_pos.le (Matrix.columnCoherence_nonneg _), fun k hk1 hkN1 ↦ ?_⟩
    let r : Fin N := ⟨k, by omega⟩
    let s : Fin N := ⟨0, by omega⟩
    have hrs : r ≠ s := fun h ↦ by have := congr_arg Fin.val h; dsimp [r, s] at this; omega
    have hle := Matrix.norm_cvecInner_col_le_columnCoherence (turanMatrix N z) hrs
    rw [norm_cvecInner_turanMatrix_of_lt hn hz (show (s : ℕ) < (r : ℕ) by dsimp [r, s]; omega),
      show (r : ℕ) - (s : ℕ) = k from rfl] at hle
    exact (inv_mul_le_iff₀ hn_pos).mp hle

/-- Complex Restricted Isometry Property of `turanMatrix N z` at sparsity order $k \ge 1$ with
distortion constant $(k - 1) n^{-1} M_{N - 1}(z)$. -/
theorem isComplexRestrictedIsometry_turanMatrix {n N k : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ N)
    (hk : 1 ≤ k) {z : Fin n → ℂ} (hz : ∀ j : Fin n, ‖z j‖ = 1) :
    (turanMatrix N z).IsComplexRestrictedIsometry k
      (((k : ℝ) - 1) * (n : ℝ)⁻¹ * turanPowerMax (N - 1) z) := by
  have hrip := Matrix.isComplexRestrictedIsometry_of_columnCoherence (k := k) hk
    (isUnitNormCols_turanMatrix hn hz (N := N))
  rw [columnCoherence_turanMatrix hn hN hz, ← mul_assoc] at hrip
  exact hrip

/-- Realified $(2n) \times (2N)$ Restricted Isometry Property of `turanMatrix N z` at sparsity order
$k \ge 1$ with distortion constant $(k - 1) n^{-1} M_{N - 1}(z)$. -/
theorem isRestrictedIsometry_realifyRIP_turanMatrix {n N k : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ N)
    (hk : 1 ≤ k) {z : Fin n → ℂ} (hz : ∀ j : Fin n, ‖z j‖ = 1) :
    ((turanMatrix N z).realifyRIP).IsRestrictedIsometry k
      (((k : ℝ) - 1) * (n : ℝ)⁻¹ * turanPowerMax (N - 1) z) :=
  (isComplexRestrictedIsometry_turanMatrix hn hN hk hz).isRestrictedIsometry_realifyRIP

/-- For $N \ge 2$ and any residue finset $S \subseteq \mathbb{Z}/N\mathbb{Z}$ enumerated by
$e : \mathrm{Fin}\ |S| \simeq S$, the unit roots $z_j = e(e(j) / N)$ satisfy
$M_{N - 1}(z) = |S| \cdot |f_S|$. -/
theorem turanPowerMax_residueRoots_eq {N : ℕ} (hN : 2 ≤ N) (S : Finset (ZMod N))
    (e : Fin S.card ≃ S) :
    turanPowerMax (N - 1) (fun j : Fin S.card ↦ addExp (((e j : ZMod N).val : ℝ) / (N : ℝ))) =
      (S.card : ℝ) * finsetFourierBias N S := by
  rw [turanPowerMax_def, finsetFourierBias_def, multisetFourierBias_def]
  have hIcc : Finset.Icc 1 (N - 1) = Finset.Ico 1 N := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]
  have hsum_eq : ∀ k : ℕ,
      (∑ j : Fin S.card, (addExp (((e j : ZMod N).val : ℝ) / (N : ℝ))) ^ k) =
        (S.val.map fun (s : ZMod N) ↦ addExp ((k : ℝ) * (s.val : ℝ) / (N : ℝ))).sum := fun k ↦ by
    have hpow : ∀ j : Fin S.card,
        (addExp (((e j : ZMod N).val : ℝ) / (N : ℝ))) ^ k =
          addExp ((k : ℝ) * ((e j : ZMod N).val : ℝ) / (N : ℝ)) := fun j ↦ by
      rw [← addExp_nat_mul, mul_div_assoc]
    simp_rw [hpow]
    change (∑ j : Fin S.card, addExp ((k : ℝ) * ((e j : ZMod N).val : ℝ) / (N : ℝ))) =
      ∑ s ∈ S, addExp ((k : ℝ) * (s.val : ℝ) / (N : ℝ))
    exact (Equiv.sum_comp e fun x : S ↦
      addExp ((k : ℝ) * ((x : ZMod N).val : ℝ) / (N : ℝ))).trans
      (Finset.sum_coe_sort S fun s ↦ addExp ((k : ℝ) * (s.val : ℝ) / (N : ℝ)))
  simp_rw [hsum_eq]
  clear e hsum_eq
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.card_empty, Nat.cast_zero, zero_mul]
    classical
    refine le_antisymm ?_ ?_
    · rw [Finset.fold_max_le]; exact ⟨le_rfl, fun _ _ ↦ by simp⟩
    · rw [Finset.le_fold_max]; exact Or.inl le_rfl
  · have hc_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    change _ = (S.card : ℝ) * (1 / (S.card : ℝ) * _)
    rw [← mul_assoc, mul_one_div_cancel hc_ne, one_mul]

/-- For $N \ge 2$ and a nonempty finset $S \subseteq \mathbb{Z}/N\mathbb{Z}$, the normalized power
matrix built from the roots $e(s / N)$ for $s \in S$ has column coherence equal to $|f_S|$. -/
theorem columnCoherence_turanMatrix_residueRoots {N : ℕ} (hN : 2 ≤ N) {S : Finset (ZMod N)}
    (hS : S.Nonempty) (e : Fin S.card ≃ S) :
    (turanMatrix N (fun j : Fin S.card ↦
      addExp (((e j : ZMod N).val : ℝ) / (N : ℝ)))).columnCoherence = finsetFourierBias N S := by
  have hc_pos : 1 ≤ S.card := Finset.card_pos.mpr hS
  have hc_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [columnCoherence_turanMatrix hc_pos hN (fun _ ↦ norm_addExp _),
    turanPowerMax_residueRoots_eq hN S e, inv_mul_cancel_left₀ hc_ne]

/-! ### Elementary exponential and prime-divisor bounds for explicit parameter regimes -/

private lemma exp_two_gt_five : (5 : ℝ) ≤ Real.exp 2 := by
  have h1 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1 / 2 : ℝ)) 4
  rw [← Real.exp_nat_mul] at h1
  norm_num at h1
  linarith

private lemma exp_three_ge_eight : (8 : ℝ) ≤ Real.exp 3 := by
  have h1 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1 : ℝ)) 3
  rw [← Real.exp_nat_mul] at h1
  norm_num at h1
  linarith

private lemma log_five_le_two : Real.log 5 ≤ 2 :=
  (Real.log_le_iff_le_exp (by norm_num)).mpr exp_two_gt_five

private lemma log_seven_le_three : Real.log 7 ≤ 3 :=
  (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [exp_three_ge_eight])

private lemma dyadic_odd_and_ge_three {P : ℝ} (hP : 4 < P) {p : ℕ} (hp : p ∈ dyadicPrimes P) :
    3 ≤ p ∧ Odd p := by
  rcases mem_dyadicPrimes_iff.mp hp with ⟨hp_pr, hp_lo, _⟩
  have h2 : 2 < p := by exact_mod_cast (show (2 : ℝ) < p by linarith)
  exact ⟨by omega, Nat.odd_iff.mpr (hp_pr.eq_two_or_odd.resolve_left (by omega))⟩

private lemma symmIntervalNonzero_shift_props {P : ℝ} (hP : 4 < P) :
    ∀ p ∈ dyadicPrimes P, ∀ s ∈ symmIntervalNonzero p, s ≠ 0 ∧ |(s : ℝ)| < (p : ℝ) / 2 := by
  intro p hp s hs
  refine ⟨ne_zero_of_mem_symmIntervalNonzero hs,
    abs_lt_half_of_mem_symmIntervalFull (dyadic_odd_and_ge_three hP hp).2 ?_⟩
  rw [symmIntervalNonzero_def] at hs
  exact Finset.mem_of_mem_erase hs

private lemma card_dyadic_dvd_le_log {P : ℝ} (hP : 2 < P) {k : ℕ} (hk : 1 ≤ k) :
    (((dyadicPrimes P).filter (· ∣ k)).card : ℝ) ≤ Real.log (k : ℝ) / Real.log (P / 2) := by
  set D := (dyadicPrimes P).filter (· ∣ k)
  have hP2 : 0 < P / 2 := by linarith
  have hprod : (∏ q ∈ D, q) ∣ k ∧ (P / 2) ^ D.card ≤ ((∏ q ∈ D, q : ℕ) : ℝ) := by
    suffices ∀ E : Finset ℕ, E ⊆ D →
        (∏ q ∈ E, q) ∣ k ∧ (P / 2) ^ E.card ≤ ((∏ q ∈ E, q : ℕ) : ℝ) from
      this D Finset.Subset.rfl
    intro E
    induction E using Finset.cons_induction with
    | empty => intro _; exact ⟨one_dvd k, by simp⟩
    | cons q s hqs ih =>
      intro hsub
      rw [Finset.prod_cons, Finset.card_cons, pow_succ', Nat.cast_mul]
      have hqD := hsub (Finset.mem_cons_self q s)
      rcases Finset.mem_filter.mp hqD with ⟨hq_dy, hq_dv⟩
      rcases mem_dyadicPrimes_iff.mp hq_dy with ⟨hq_pr, hq_lo, _⟩
      have hih := ih fun r hr ↦ hsub (Finset.mem_cons_of_mem hr)
      have hcop : Nat.Coprime q (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr ↦ by
        have hr_pr := (mem_dyadicPrimes_iff.mp
          (Finset.mem_filter.mp (hsub (Finset.mem_cons_of_mem hr))).1).1
        exact (Nat.coprime_primes hq_pr hr_pr).mpr fun heq ↦ hqs (heq ▸ hr)
      exact ⟨hcop.mul_dvd_of_dvd_of_dvd hq_dv hih.1,
        mul_le_mul hq_lo.le hih.2 (pow_nonneg hP2.le _) (by positivity)⟩
  have hk_ge : (P / 2) ^ D.card ≤ (k : ℝ) :=
    hprod.2.trans (by exact_mod_cast Nat.le_of_dvd hk hprod.1)
  rw [le_div_iff₀ (Real.log_pos (by linarith)), ← Real.log_pow]
  exact Real.log_le_log (pow_pos hP2 _) hk_ge

/-! ### Single-iteration explicit thin Fourier set -/

/-- Single-iteration explicit thin Fourier residue set: for every sufficiently large prime $N$ and
every $\mu \in [N^{-1/2} (\log N)^2, 1)$, there exists a nonempty subset $T \subseteq
\mathbb{Z}/N\mathbb{Z}$ with $|f_T| \le \mu$ and
$|T| \le C \frac{(\log N)^2}{\mu^2} \frac{1 + \log(1 / \mu)}{\log \log N + \log(1 / \mu)}$. -/
theorem exists_oneIter_thinFourier_set :
    ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (N : ℕ) [Fact N.Prime], N₀ ≤ N →
      ∀ μ : ℝ, (N : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤ μ → μ < 1 →
        ∃ T : Finset (ZMod N), T.Nonempty ∧ finsetFourierBias N T ≤ μ ∧
          (T.card : ℝ) ≤ C * ((Real.log (N : ℝ)) ^ 2 / μ ^ 2) *
            ((1 + Real.log (1 / μ)) / (Real.log (Real.log (N : ℝ)) + Real.log (1 / μ))) := by
  refine ⟨⌈Real.exp 300⌉₊, 600, by norm_num, fun N _ hN₀ μ hμ_lo hμ_hi ↦ ?_⟩
  have hN_pr : N.Prime := Fact.out
  have hexp300 : Real.exp 300 ≤ (N : ℝ) := Nat.ceil_le.mp hN₀
  have hN_gt300 : (300 : ℝ) < (N : ℝ) := lt_of_lt_of_le
    (lt_of_lt_of_le (by norm_num) (Real.add_one_le_exp 300)) hexp300
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  set L₁ : ℝ := Real.log (N : ℝ)
  set L₂ : ℝ := Real.log L₁
  have hL₁_ge : 300 ≤ L₁ := (Real.le_log_iff_exp_le hN_pos).mpr hexp300
  have hL₂_pos : 0 < L₂ := Real.log_pos (by linarith)
  have hrpow_pos : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hN_pos _
  have hμ_pos : 0 < μ := lt_of_lt_of_le (mul_pos hrpow_pos (by positivity)) hμ_lo
  have hinvμ_gt1 : 1 < 1 / μ := (one_lt_div hμ_pos).mpr hμ_hi
  have hlog_invμ_pos : 0 < Real.log (1 / μ) := Real.log_pos hinvμ_gt1
  have hrpow_sq : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (N : ℝ) = 1 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add_one hN_pos.ne']
    norm_num
  have hL₁4_le : L₁ ^ 4 ≤ μ ^ 2 * (N : ℝ) := by
    have hsq : ((N : ℝ) ^ (-(1 / 2 : ℝ)) * L₁ ^ 2) ^ 2 ≤ μ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hμ_lo 2
    have hm := mul_le_mul_of_nonneg_right hsq hN_pos.le
    calc L₁ ^ 4 = (((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (N : ℝ)) * L₁ ^ 4 := by rw [hrpow_sq, one_mul]
      _ = ((N : ℝ) ^ (-(1 / 2 : ℝ)) * L₁ ^ 2) ^ 2 * (N : ℝ) := by ring
      _ ≤ μ ^ 2 * (N : ℝ) := hm
  have hinvμ_le_N : 1 / μ ≤ (N : ℝ) := by
    have hsq_le : (1 / μ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [div_pow, one_pow, div_le_iff₀ (pow_pos hμ_pos 2)]
      have h1 : (1 : ℝ) ≤ L₁ ^ 4 := one_le_pow₀ (by linarith)
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hN_pos.le hsq_le
  set P : ℝ := 15 * L₁ / μ
  set xR : ℝ := 2 + Real.log (1 + 4 / μ) / 2
  set R : ℕ := ⌊xR⌋₊
  have hP_ge : 4500 ≤ P := by
    have h1 : 15 * L₁ ≤ P := by dsimp [P]; rw [le_div_iff₀ hμ_pos]; nlinarith
    linarith
  have hP_pos : 0 < P := by linarith
  have hlog4μ_pos : 0 < Real.log (1 + 4 / μ) :=
    Real.log_pos (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hμ_pos])
  have hR_ge2 : 2 ≤ R := Nat.le_floor (by dsimp [xR]; linarith)
  have hR_lb : 1 + Real.log (1 + 4 / μ) / 2 ≤ (R : ℝ) := by
    have hlt := Nat.sub_one_lt_floor xR; dsimp [R, xR] at hlt ⊢; linarith
  have hR_le_L₁ : (R : ℝ) ≤ (4 / 3 : ℝ) * L₁ := by
    have h1 : 1 + 4 / μ ≤ (N : ℝ) ^ 2 := by rw [show 4 / μ = 4 * (1 / μ) by ring]; nlinarith
    have hlg := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at hlg; push_cast at hlg
    have hfl : (R : ℝ) ≤ xR := Nat.floor_le (by dsimp [xR]; linarith)
    dsimp [xR] at hfl; linarith
  have hRP2_le : (R : ℝ) * P ^ 2 ≤ (N : ℝ) := by
    have hP2 : P ^ 2 ≤ 225 * (N : ℝ) / L₁ ^ 2 := by
      dsimp [P]; rw [div_pow, div_le_div_iff₀ (pow_pos hμ_pos 2) (by positivity)]; nlinarith
    calc (R : ℝ) * P ^ 2 ≤ ((4 / 3 : ℝ) * L₁) * (225 * (N : ℝ) / L₁ ^ 2) :=
          mul_le_mul hR_le_L₁ hP2 (by positivity) (by linarith)
      _ = 300 * (N : ℝ) / L₁ := by
          rw [eq_div_iff (by linarith)]
          calc ((4 / 3 : ℝ) * L₁) * (225 * (N : ℝ) / L₁ ^ 2) * L₁
              = 300 * (N : ℝ) * (L₁ ^ 2 * (L₁ ^ 2)⁻¹) := by simp only [div_eq_mul_inv]; ring
            _ = 300 * (N : ℝ) := by rw [mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ (N : ℝ) := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have hPN : P < (N : ℝ) := by
    have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR_ge2
    nlinarith
  have hsh := symmIntervalNonzero_shift_props (P := P) (by linarith)
  set T : Finset (ZMod N) := iteratedResidueFinset N R P symmIntervalNonzero
  have hTcard_eq : T.card = R * ∑ p ∈ dyadicPrimes P, (symmIntervalNonzero p).card :=
    card_iteratedResidueFinset (by linarith) (by omega) hN_pr hRP2_le hsh
  obtain ⟨p₀, hp₀⟩ := dyadicPrimes_nonempty (P := P) (by linarith)
  have hT_ne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc0 : T.card = 0 := by rw [hemp, Finset.card_empty]
    have hp₀_card : 2 ≤ (symmIntervalNonzero p₀).card := by
      obtain ⟨hp3, hodd⟩ := dyadic_odd_and_ge_three (by linarith) hp₀
      rw [card_symmIntervalNonzero_odd hodd]; omega
    have hsum_pos : 0 < ∑ p ∈ dyadicPrimes P, (symmIntervalNonzero p).card :=
      lt_of_lt_of_le (by omega)
        (Finset.single_le_sum (f := fun p ↦ (symmIntervalNonzero p).card)
          (fun _ _ ↦ Nat.zero_le _) hp₀)
    have hpos : 0 < T.card := by rw [hTcard_eq]; exact Nat.mul_pos (by omega) hsum_pos
    omega
  have hbias_le : finsetFourierBias N T ≤ μ := by
    rw [finsetFourierBias_iteratedResidueFinset_eq (by linarith) (by omega) hN_pr hRP2_le hsh]
    have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
    have hR_cond :
        1 + Real.log (1 + (26 / 100 : ℝ) * P / Real.log (2 * (N : ℝ))) / 2 ≤ (R : ℝ) := by
      have hlogN_le : L₁ ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hN_pos (by linarith)
      have harg : (26 / 100 : ℝ) * P / Real.log (2 * (N : ℝ)) ≤ 4 / μ := by
        dsimp [P]
        rw [div_le_div_iff₀ hlog2N_pos hμ_pos]
        have h1 : (26 / 100 : ℝ) * (15 * L₁ / μ) * μ = (39 / 10 : ℝ) * L₁ := by
          rw [mul_assoc, div_mul_cancel₀ _ hμ_pos.ne']; ring
        rw [h1]; linarith
      exact (add_le_add_right (div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) (by linarith)) (by norm_num)) 1).trans hR_lb
    refine (multisetFourierBias_symmInterval_fifteen_le (by linarith) hN_pr hPN
      (by omega) hR_cond).trans_eq ?_
    rw [div_eq_iff hP_pos.ne']; dsimp [P]; rw [mul_comm μ]
    exact (div_mul_cancel₀ (15 * L₁) hμ_pos.ne').symm
  have hcard_ub : (T.card : ℝ) ≤ 600 * (L₁ ^ 2 / μ ^ 2) *
      ((1 + Real.log (1 / μ)) / (L₂ + Real.log (1 / μ))) := by
    have hsum_le : (∑ p ∈ dyadicPrimes P, (symmIntervalNonzero p).card : ℝ) ≤
        ((dyadicPrimes P).card : ℝ) * P := by
      calc (∑ p ∈ dyadicPrimes P, ((symmIntervalNonzero p).card : ℝ))
          ≤ (dyadicPrimes P).sum (fun _ ↦ P) := Finset.sum_le_sum fun p hp ↦ by
            obtain ⟨hp3, hodd⟩ := dyadic_odd_and_ge_three (by linarith) hp
            rw [card_symmIntervalNonzero_odd hodd]
            have hpP := (mem_dyadicPrimes_iff.mp hp).2.2
            have hp1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Nat.sub_le p 1)
            linarith
        _ = ((dyadicPrimes P).card : ℝ) * P := by rw [Finset.sum_const, nsmul_eq_mul]
    have hR_ub : (R : ℝ) ≤ 3 * (1 + Real.log (1 / μ)) := by
      have h5 : 1 + 4 / μ ≤ 5 * (1 / μ) := by rw [show 4 / μ = 4 * (1 / μ) by ring]; linarith
      have hlg5 : Real.log (1 + 4 / μ) ≤ 2 + Real.log (1 / μ) := by
        have h := Real.log_le_log (by positivity) h5
        rw [Real.log_mul (by norm_num) (by positivity)] at h
        linarith [log_five_le_two]
      have hfl : (R : ℝ) ≤ xR := Nat.floor_le (by dsimp [xR]; linarith)
      dsimp [xR] at hfl; linarith
    have hlogP_ge : L₂ + Real.log (1 / μ) ≤ Real.log P := by
      have hP_eq : P = 15 * L₁ * (1 / μ) := by dsimp [P]; ring
      rw [hP_eq, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by linarith)]
      linarith [Real.log_pos (show (1 : ℝ) < 15 by norm_num)]
    have hV_ub : ((dyadicPrimes P).card : ℝ) ≤ (76 / 100 : ℝ) * P / (L₂ + Real.log (1 / μ)) :=
      (card_dyadicPrimes_le (by linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) (by linarith) hlogP_ge)
    have hT_real : (T.card : ℝ) =
        (R : ℝ) * ∑ p ∈ dyadicPrimes P, ((symmIntervalNonzero p).card : ℝ) := by
      rw [hTcard_eq]; push_cast; rfl
    rw [hT_real]
    calc (R : ℝ) * ∑ p ∈ dyadicPrimes P, ((symmIntervalNonzero p).card : ℝ)
        ≤ (3 * (1 + Real.log (1 / μ))) * (((76 / 100 : ℝ) * P / (L₂ + Real.log (1 / μ))) * P) :=
          mul_le_mul hR_ub (hsum_le.trans (mul_le_mul_of_nonneg_right hV_ub (by linarith)))
            (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by linarith)
      _ = 513 * (L₁ ^ 2 / μ ^ 2) * ((1 + Real.log (1 / μ)) / (L₂ + Real.log (1 / μ))) := by
          dsimp [P]; simp only [div_eq_mul_inv, ← inv_pow]; ring
      _ ≤ 600 * (L₁ ^ 2 / μ ^ 2) * ((1 + Real.log (1 / μ)) / (L₂ + Real.log (1 / μ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (sq_nonneg L₁) (sq_nonneg μ)))
            (div_nonneg (by linarith) (by linarith))
  exact ⟨T, hT_ne, hbias_le, hcard_ub⟩

/-! ### Balanced lifting of residue finsets and two-iteration explicit thin Fourier sets -/

private def zmodBalLift (q : ℕ) (t : ZMod q) : ℤ :=
  if t.val ≤ (q - 1) / 2 then (t.val : ℤ) else (t.val : ℤ) - (q : ℤ)

private lemma intCast_zmodBalLift {q : ℕ} [NeZero q] (t : ZMod q) :
    ((zmodBalLift q t : ℤ) : ZMod q) = t := by
  unfold zmodBalLift
  split_ifs <;> simp

private lemma zmodBalLift_injective (q : ℕ) [NeZero q] : Function.Injective (zmodBalLift q) :=
  fun t₁ t₂ h ↦ by
    have hc := congr_arg (Int.cast : ℤ → ZMod q) h
    rwa [intCast_zmodBalLift, intCast_zmodBalLift] at hc

private lemma zmodBalLift_abs_lt {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (t : ZMod q) :
    |(zmodBalLift q t : ℝ)| < (q : ℝ) / 2 := by
  refine (fun (inst : NeZero q) ↦ ?_) ⟨by omega⟩
  have hlt_q : t.val < q := ZMod.val_lt t
  rcases hq with ⟨k, rfl⟩
  unfold zmodBalLift
  rw [show (2 * k + 1 - 1) / 2 = k by omega]
  split_ifs with hle
  · have h1 : (0 : ℝ) ≤ (t.val : ℝ) := Nat.cast_nonneg _
    have h2 : (t.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    push_cast; rw [abs_of_nonneg h1]; linarith
  · have h1 : (k : ℝ) + 1 ≤ (t.val : ℝ) := by exact_mod_cast (show k + 1 ≤ t.val by omega)
    have h2 : (t.val : ℝ) < 2 * (k : ℝ) + 1 := by exact_mod_cast hlt_q
    push_cast; rw [abs_lt]; constructor <;> linarith

private def zmodBalLiftFinset (q : ℕ) (T : Finset (ZMod q)) : Finset ℤ :=
  if hq : q = 0 then ∅ else T.map ⟨zmodBalLift q, @zmodBalLift_injective q ⟨hq⟩⟩

private lemma zmodBalLiftFinset_props {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q)
    (T : Finset (ZMod q)) (h0 : ∀ t ∈ T, t ≠ 0) :
    (zmodBalLiftFinset q T).card = T.card ∧
      ((zmodBalLiftFinset q T).val.map (Int.cast : ℤ → ZMod q)) = T.val ∧
      ∀ s ∈ zmodBalLiftFinset q T, s ≠ 0 ∧ |(s : ℝ)| < (q : ℝ) / 2 := by
  have inst : NeZero q := ⟨hq.ne_zero⟩
  have hodd : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
  simp only [zmodBalLiftFinset, hq.ne_zero, ↓reduceDIte]
  refine ⟨Finset.card_map _, ?_, fun s hs ↦ ?_⟩
  · rw [Finset.map_val, Multiset.map_map]
    simp [intCast_zmodBalLift]
  · rcases Finset.mem_map.mp hs with ⟨t, ht, rfl⟩
    refine ⟨fun hz0 ↦ h0 t ht ?_, zmodBalLift_abs_lt hodd hq3 t⟩
    have hc := congr_arg (Int.cast : ℤ → ZMod q) hz0
    rwa [Function.Embedding.coeFn_mk, intCast_zmodBalLift, Int.cast_zero] at hc

private lemma large_iterated_log_bounds {N : ℕ} (hN₀ : ⌈Real.exp (Real.exp 100000)⌉₊ ≤ N) :
    let L₁ := Real.log (N : ℝ)
    let L₂ := Real.log L₁
    let L₃ := Real.log L₂
    (2500000000 : ℝ) ≤ L₁ ∧ (100000 : ℝ) ≤ L₂ ∧ (1 : ℝ) ≤ L₃ ∧
      L₂ ^ 2 / 4 ≤ L₁ ∧ 256 * L₁ ^ 5 ≤ (N : ℝ) := by
  intro L₁ L₂ L₃
  have hexpN : Real.exp (Real.exp 100000) ≤ (N : ℝ) := Nat.ceil_le.mp hN₀
  have h50k : (50000 : ℝ) ≤ Real.exp 50000 := by linarith [Real.add_one_le_exp (50000 : ℝ)]
  have hexp100k : (2500000000 : ℝ) ≤ Real.exp 100000 := by
    have hsq := pow_le_pow_left₀ (by norm_num) h50k 2
    rw [← Real.exp_nat_mul] at hsq
    norm_num at hsq
    exact hsq
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hexpN
  have hL₁_exp : Real.exp 100000 ≤ L₁ := (Real.le_log_iff_exp_le hN_pos).mpr hexpN
  have hL₁_big : (2500000000 : ℝ) ≤ L₁ := hexp100k.trans hL₁_exp
  have hL₂_ge : (100000 : ℝ) ≤ L₂ :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hL₁_exp
  have hL₃_ge : (1 : ℝ) ≤ L₃ :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hL₂_sq : L₂ ^ 2 / 4 ≤ L₁ := by
    have h1 : L₂ / 2 ≤ Real.exp (L₂ / 2) := by linarith [Real.add_one_le_exp (L₂ / 2)]
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (L₂ / 2) = L₂ by ring,
      Real.exp_log (by linarith)] at h2
    linarith
  have hL₁_pow : 256 * L₁ ^ 5 ≤ (N : ℝ) := by
    have h1 : L₁ / 6 ≤ Real.exp (L₁ / 6) := by linarith [Real.add_one_le_exp (L₁ / 6)]
    have h2 := pow_le_pow_left₀ (by linarith) h1 6
    rw [← Real.exp_nat_mul, show (6 : ℕ) * (L₁ / 6) = L₁ by ring,
      Real.exp_log hN_pos] at h2
    have hcoef : 256 * L₁ ^ 5 ≤ (L₁ / 6) ^ 6 := by
      rw [div_pow]
      have h6 : (256 : ℝ) * 6 ^ 6 ≤ L₁ := by norm_num; linarith
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ L₁) 5]
    exact hcoef.trans h2
  exact ⟨hL₁_big, hL₂_ge, hL₃_ge, hL₂_sq, hL₁_pow⟩

private lemma twoIter_round0_card_bound {L₁ μ P₁ P₀ : ℝ} {R₀ : ℕ}
    (hL₁ : 100000 ≤ L₁) (hL₂ : 100000 ≤ Real.log L₁) (hL₃ : 1 ≤ Real.log (Real.log L₁))
    (hμ_pos : 0 < μ) (hμ_hi : μ < 1) (hinvμ_L₁ : 1 / μ ≤ L₁)
    (hP₁ : P₁ = (8 / μ) * L₁) (hP₀ : P₀ = (45 / μ) * Real.log P₁)
    (hR₀ : R₀ = ⌊2 + Real.log (1 + 12 / μ) / 2⌋₊) :
    let L₂ := Real.log L₁
    let L₃ := Real.log L₂
    250 ≤ P₁ ∧ 250 ≤ P₀ ∧ 2 ≤ R₀ ∧
      1 + Real.log (1 + 12 / μ) / 2 ≤ (R₀ : ℝ) ∧
      Real.log P₁ ≤ 3 * L₂ ∧ L₃ + Real.log (1 / μ) ≤ Real.log P₀ ∧
      (R₀ : ℝ) ≤ 8 * Real.log (2 / μ) ∧
      (R₀ : ℝ) * (((dyadicPrimes P₁).card : ℝ) * (((dyadicPrimes P₀).card : ℝ) * P₀)) ≤
        300000 * (L₁ * L₂ * Real.log (2 / μ)) / (μ ^ 3 * (L₃ + Real.log (1 / μ))) := by
  intro L₂ L₃
  have hinvμ_gt1 : 1 < 1 / μ := (one_lt_div hμ_pos).mpr hμ_hi
  have hlog_invμ_pos : 0 < Real.log (1 / μ) := Real.log_pos hinvμ_gt1
  have hP₁_gt : 8 * L₁ < P₁ := by
    rw [hP₁, div_mul_eq_mul_div, lt_div_iff₀ hμ_pos]; nlinarith
  have hP₁_250 : 250 ≤ P₁ := by linarith
  have hlogP₁_ge : L₂ ≤ Real.log P₁ := by
    have hL₁_le : L₁ ≤ P₁ := by linarith
    exact Real.log_le_log (by linarith) hL₁_le
  have hlogP₁_le : Real.log P₁ ≤ 3 * L₂ := by
    have hP₁_ub : P₁ ≤ L₁ ^ 3 := by
      rw [hP₁, show (8 / μ) * L₁ = 8 * (1 / μ) * L₁ by ring]
      have h1 : 8 * (1 / μ) * L₁ ≤ 8 * L₁ * L₁ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinvμ_L₁ (by norm_num)) (by linarith)
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ L₁) 2]
    have hlg := Real.log_le_log (by linarith) hP₁_ub
    rw [Real.log_pow] at hlg; push_cast at hlg; exact hlg
  have hP₀_gt : 45 * L₂ < P₀ := by
    rw [hP₀]
    have h1 : 45 < 45 / μ := (lt_div_iff₀ hμ_pos).mpr (by linarith)
    nlinarith
  have hP₀_250 : 250 ≤ P₀ := by linarith
  have hlog12_pos : 0 < Real.log (1 + 12 / μ) :=
    Real.log_pos (by linarith [div_pos (by norm_num : (0 : ℝ) < 12) hμ_pos])
  have hR₀_ge2 : 2 ≤ R₀ := by rw [hR₀]; exact Nat.le_floor (by linarith)
  have hR₀_lb : 1 + Real.log (1 + 12 / μ) / 2 ≤ (R₀ : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (2 + Real.log (1 + 12 / μ) / 2)
    rw [← hR₀] at hlt; linarith
  have hlog2μ_ge : 1 / 2 ≤ Real.log (2 / μ) := by
    have h2 : (2 : ℝ) ≤ 2 / μ := (le_div_iff₀ hμ_pos).mpr (by linarith)
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]
  have hlog2μ_pos : 0 < Real.log (2 / μ) := by linarith
  have hR₀_ub : (R₀ : ℝ) ≤ 8 * Real.log (2 / μ) := by
    have h7 : 1 + 12 / μ ≤ 7 * (2 / μ) := by
      have h2 : 1 ≤ 2 / μ := (one_le_div hμ_pos).mpr (by linarith)
      rw [show 12 / μ = 6 * (2 / μ) by ring]; linarith
    have hlg7 : Real.log (1 + 12 / μ) ≤ 3 + Real.log (2 / μ) := by
      have h := Real.log_le_log (by positivity) h7
      rw [Real.log_mul (by norm_num) (by positivity)] at h
      linarith [log_seven_le_three]
    have hfl : (R₀ : ℝ) ≤ 2 + Real.log (1 + 12 / μ) / 2 := by
      rw [hR₀]; exact Nat.floor_le (by linarith)
    linarith
  have hlogP₀_ge : L₃ + Real.log (1 / μ) ≤ Real.log P₀ := by
    have hge : L₂ * (1 / μ) ≤ P₀ := by
      rw [hP₀, show (45 / μ) * Real.log P₁ = 45 * Real.log P₁ * (1 / μ) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h := Real.log_le_log (by positivity) hge
    rwa [Real.log_mul (by linarith) (by positivity)] at h
  refine ⟨hP₁_250, hP₀_250, hR₀_ge2, hR₀_lb, hlogP₁_le, hlogP₀_ge, hR₀_ub, ?_⟩
  have hV₁ : ((dyadicPrimes P₁).card : ℝ) ≤ (76 / 100 : ℝ) * P₁ / Real.log P₁ :=
    card_dyadicPrimes_le (by linarith)
  have hV₀ : ((dyadicPrimes P₀).card : ℝ) ≤ (76 / 100 : ℝ) * P₀ / (L₃ + Real.log (1 / μ)) :=
    (card_dyadicPrimes_le (by linarith)).trans
      (div_le_div_of_nonneg_left (by positivity) (by linarith) hlogP₀_ge)
  have hlogP₁_pos : 0 < Real.log P₁ := by linarith
  have hden_pos : 0 < L₃ + Real.log (1 / μ) := by linarith
  calc (R₀ : ℝ) * (((dyadicPrimes P₁).card : ℝ) * (((dyadicPrimes P₀).card : ℝ) * P₀))
      ≤ (8 * Real.log (2 / μ)) *
          (((76 / 100 : ℝ) * P₁ / Real.log P₁) *
            (((76 / 100 : ℝ) * P₀ / (L₃ + Real.log (1 / μ))) * P₀)) :=
        mul_le_mul hR₀_ub
          (mul_le_mul hV₁ (mul_le_mul_of_nonneg_right hV₀ (by linarith))
            (by positivity) (by linarith))
          (by positivity) (by positivity)
    _ = (1871424 / 25 : ℝ) * (L₁ * Real.log P₁ * Real.log (2 / μ)) /
          (μ ^ 3 * (L₃ + Real.log (1 / μ))) := by
        rw [hP₀, hP₁, eq_div_iff (mul_ne_zero (pow_ne_zero 3 hμ_pos.ne') hden_pos.ne')]
        calc (8 * Real.log (2 / μ)) *
              ((76 / 100 * (8 / μ * L₁) / Real.log (8 / μ * L₁)) *
                ((76 / 100 * (45 / μ * Real.log (8 / μ * L₁)) / (L₃ + Real.log (1 / μ))) *
                  (45 / μ * Real.log (8 / μ * L₁)))) *
              (μ ^ 3 * (L₃ + Real.log (1 / μ)))
            = (1871424 / 25 : ℝ) * (L₁ * Real.log (8 / μ * L₁) * Real.log (2 / μ)) *
                ((μ * μ⁻¹) ^ 3 *
                  ((Real.log (8 / μ * L₁) * (Real.log (8 / μ * L₁))⁻¹) *
                    ((L₃ + Real.log (1 / μ)) * (L₃ + Real.log (1 / μ))⁻¹))) := by
              simp only [div_eq_mul_inv]; ring
          _ = (1871424 / 25 : ℝ) * (L₁ * Real.log (8 / μ * L₁) * Real.log (2 / μ)) := by
              rw [mul_inv_cancel₀ hμ_pos.ne',
                mul_inv_cancel₀ (by rw [← hP₁]; exact hlogP₁_pos.ne'),
                mul_inv_cancel₀ hden_pos.ne']
              ring
    _ ≤ (1871424 / 25 : ℝ) * (L₁ * (3 * L₂) * Real.log (2 / μ)) /
          (μ ^ 3 * (L₃ + Real.log (1 / μ))) := by
        have hL₁_pos : 0 < L₁ := by linarith
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlogP₁_le hL₁_pos.le) hlog2μ_pos.le) (by norm_num)
    _ ≤ 300000 * (L₁ * L₂ * Real.log (2 / μ)) / (μ ^ 3 * (L₃ + Real.log (1 / μ))) := by
        have hL₁_pos : 0 < L₁ := by linarith
        have hL₂_pos : 0 < L₂ := by linarith
        rw [show (1871424 / 25 : ℝ) * (L₁ * (3 * L₂) * Real.log (2 / μ)) =
          (5614272 / 25 : ℝ) * (L₁ * L₂ * Real.log (2 / μ)) by ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)

private lemma round0_step_params {P₁ P₀ μ : ℝ} {R₀ q : ℕ}
    (hP₁_gt : 2 < P₁) (hμ_pos : 0 < μ) (hP₀ : P₀ = (45 / μ) * Real.log P₁)
    (hR₀_lb : 1 + Real.log (1 + 12 / μ) / 2 ≤ (R₀ : ℝ))
    (hq_dy : q ∈ dyadicPrimes P₁) :
    q.Prime ∧
      1 + Real.log (1 + (26 / 100 : ℝ) * P₀ / Real.log (2 * (q : ℝ))) / 2 ≤ (R₀ : ℝ) ∧
      15 * Real.log (q : ℝ) / P₀ ≤ μ / 3 := by
  rcases mem_dyadicPrimes_iff.mp hq_dy with ⟨hq_pr, hq_lo, hq_hi⟩
  have hlogP₁_pos : 0 < Real.log P₁ := Real.log_pos (by linarith)
  have hP₀_pos : 0 < P₀ := by rw [hP₀]; positivity
  have hlog2q_pos : 0 < Real.log (2 * (q : ℝ)) := Real.log_pos (by linarith)
  have hlogP₁_2q : Real.log P₁ ≤ Real.log (2 * (q : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have harg : (26 / 100 : ℝ) * P₀ / Real.log (2 * (q : ℝ)) ≤ 12 / μ := by
    rw [hP₀, div_le_div_iff₀ hlog2q_pos hμ_pos]
    have h1 : (26 / 100 : ℝ) * ((45 / μ) * Real.log P₁) * μ = (117 / 10 : ℝ) * Real.log P₁ := by
      calc (26 / 100 : ℝ) * ((45 / μ) * Real.log P₁) * μ
          = (117 / 10 : ℝ) * Real.log P₁ * (μ * μ⁻¹) := by simp only [div_eq_mul_inv]; ring
        _ = (117 / 10 : ℝ) * Real.log P₁ := by rw [mul_inv_cancel₀ hμ_pos.ne', mul_one]
    rw [h1]; linarith
  have hR₀_cond :
      1 + Real.log (1 + (26 / 100 : ℝ) * P₀ / Real.log (2 * (q : ℝ))) / 2 ≤ (R₀ : ℝ) :=
    (add_le_add_right (div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (by linarith)) (by norm_num)) 1).trans hR₀_lb
  have h15 : 15 * Real.log (q : ℝ) / P₀ ≤ μ / 3 := by
    calc 15 * Real.log (q : ℝ) / P₀
        ≤ 15 * Real.log P₁ / P₀ :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hq_hi) (by norm_num))
            hP₀_pos.le
      _ = μ / 3 := by
          rw [hP₀, div_eq_iff (mul_ne_zero (div_ne_zero (by norm_num) hμ_pos.ne') hlogP₁_pos.ne')]
          calc 15 * Real.log P₁ = ((μ * μ⁻¹) * 15) * Real.log P₁ := by
                rw [mul_inv_cancel₀ hμ_pos.ne', one_mul]
            _ = μ / 3 * (45 / μ * Real.log P₁) := by simp only [div_eq_mul_inv]; ring
  exact ⟨hq_pr, hR₀_cond, h15⟩

private lemma twoIter_step1_family {P₁ P₀ μ : ℝ} {R₀ q : ℕ}
    (hP₁_250 : 250 ≤ P₁) (hP₀_250 : 250 ≤ P₀) (hR₀_ge2 : 2 ≤ R₀)
    (hμ_pos : 0 < μ) (hP₀ : P₀ = (45 / μ) * Real.log P₁)
    (hR₀_lb : 1 + Real.log (1 + 12 / μ) / 2 ≤ (R₀ : ℝ))
    (hR₀P₀2_le : 2 * (R₀ : ℝ) * P₀ ^ 2 ≤ P₁) (hq_dy : q ∈ dyadicPrimes P₁) :
    let S₁ := zmodBalLiftFinset q (iteratedResidueFinset q R₀ P₀ symmIntervalNonzero)
    S₁.card = R₀ * ∑ p ∈ dyadicPrimes P₀, (symmIntervalNonzero p).card ∧
      (∀ s ∈ S₁, s ≠ 0 ∧ |(s : ℝ)| < (q : ℝ) / 2) ∧
      multisetFourierBias q (S₁.val.map Int.cast) ≤ μ / 3 := by
  intro S₁
  obtain ⟨hq_pr, hR₀_cond, h15⟩ :=
    round0_step_params (by linarith) hμ_pos hP₀ hR₀_lb hq_dy
  have hq_lo := (mem_dyadicPrimes_iff.mp hq_dy).2.1
  obtain ⟨hq3, _⟩ := dyadic_odd_and_ge_three (by linarith) hq_dy
  have hR₀_real : (2 : ℝ) ≤ R₀ := by exact_mod_cast hR₀_ge2
  have hRP_q : (R₀ : ℝ) * P₀ ^ 2 ≤ (q : ℝ) := by linarith
  have hP₀_q : P₀ < (q : ℝ) := by nlinarith
  have hsh0 := symmIntervalNonzero_shift_props (P := P₀) (by linarith)
  set Tq := iteratedResidueFinset q R₀ P₀ symmIntervalNonzero
  have hTq_ne0 : ∀ t ∈ Tq, t ≠ 0 := fun t ht ↦
    ne_zero_of_mem_iteratedResidueFinset (by linarith) (by omega) hq_pr hRP_q
      (fun p hp s hs ↦ (hsh0 p hp s hs).2) ht
  obtain ⟨hc_eq, hval_eq, hmem_nz⟩ := zmodBalLiftFinset_props hq_pr hq3 Tq hTq_ne0
  refine ⟨hc_eq.trans (card_iteratedResidueFinset (by linarith) (by omega) hq_pr hRP_q hsh0),
    hmem_nz, ?_⟩
  rw [show S₁ = zmodBalLiftFinset q Tq from rfl, hval_eq, ← finsetFourierBias_def,
    finsetFourierBias_iteratedResidueFinset_eq (by linarith) (by omega) hq_pr hRP_q hsh0]
  exact (multisetFourierBias_symmInterval_fifteen_le hP₀_250 hq_pr hP₀_q
    (by omega) hR₀_cond).trans h15

private lemma twoIter_scales_valid {N m R₀ : ℕ} {P₁ P₀ : ℝ}
    (hL₁_big : 100000 ≤ Real.log (N : ℝ))
    (hL₂_ge : 100000 ≤ Real.log (Real.log (N : ℝ)))
    (hL₁_pow : 256 * (Real.log (N : ℝ)) ^ 5 ≤ (N : ℝ))
    (hm2 : 2 ≤ m) (hμ_lo : (Real.log (Real.log (N : ℝ))) ^ 4 / Real.log (N : ℝ) ≤ 1 / (m : ℝ))
    (hlogP₁_le : Real.log P₁ ≤ 3 * Real.log (Real.log (N : ℝ)))
    (hP₁ : P₁ = (8 / (1 / (m : ℝ))) * Real.log (N : ℝ))
    (hP₀ : P₀ = (45 / (1 / (m : ℝ))) * Real.log P₁)
    (hR₀ : R₀ = ⌊2 + Real.log (1 + 12 / (1 / (m : ℝ))) / 2⌋₊) :
    2 * (R₀ : ℝ) * P₀ ^ 2 ≤ P₁ ∧ ((4 * m : ℕ) : ℝ) * P₁ ^ 2 ≤ (N : ℝ) := by
  set μ : ℝ := 1 / (m : ℝ)
  set L₁ : ℝ := Real.log (N : ℝ)
  set L₂ : ℝ := Real.log L₁
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hinvμ_L₁4 : 1 / μ ≤ L₁ / L₂ ^ 4 := by
    rw [div_le_div_iff₀ hμ_pos (pow_pos (by linarith) 4), one_mul]
    exact ((div_le_iff₀ (by linarith : 0 < L₁)).mp hμ_lo).trans_eq (mul_comm _ _)
  have hinvμ_L₁ : 1 / μ ≤ L₁ :=
    hinvμ_L₁4.trans (div_le_self (by linarith) (one_le_pow₀ (by linarith)))
  have hlog12_nn : 0 ≤ Real.log (1 + 12 / μ) :=
    Real.log_nonneg (by linarith [div_pos (by norm_num : (0 : ℝ) < 12) hμ_pos])
  have hR₀_L₂ : (R₀ : ℝ) ≤ 2 * L₂ := by
    have h12 : 1 + 12 / μ ≤ L₁ ^ 2 := by rw [show 12 / μ = 12 * (1 / μ) by ring]; nlinarith
    have hlg := Real.log_le_log (by positivity) h12
    rw [Real.log_pow] at hlg; push_cast at hlg
    have hfl : (R₀ : ℝ) ≤ 2 + Real.log (1 + 12 / μ) / 2 := by
      rw [hR₀]; exact Nat.floor_le (by linarith)
    linarith
  have hlogP₁_pos : 0 < Real.log P₁ := Real.log_pos (by
    rw [hP₁]; dsimp [μ]; rw [one_div, div_inv_eq_mul]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith)
  have hsq : P₀ ^ 2 ≤ (18225 / μ ^ 2) * L₂ ^ 2 := by
    have hP₀_ub : P₀ ≤ (135 / μ) * L₂ := by
      rw [hP₀, show (135 / μ) * L₂ = (45 / μ) * (3 * L₂) by ring]
      exact mul_le_mul_of_nonneg_left hlogP₁_le (by positivity)
    exact (pow_le_pow_left₀ (by rw [hP₀]; positivity) hP₀_ub 2).trans_eq (by ring)
  have hL₂3_μ : L₂ ^ 3 / μ ≤ L₁ / L₂ := by
    rw [div_eq_mul_inv, show μ⁻¹ = 1 / μ by ring, le_div_iff₀ (by linarith)]
    have hm := (le_div_iff₀ (pow_pos (by linarith : 0 < L₂) 4)).mp hinvμ_L₁4
    nlinarith
  refine ⟨?_, ?_⟩
  · calc 2 * (R₀ : ℝ) * P₀ ^ 2 ≤ 2 * (2 * L₂) * ((18225 / μ ^ 2) * L₂ ^ 2) :=
          mul_le_mul (by linarith) hsq (by positivity) (by linarith)
      _ = (72900 / μ) * (L₂ ^ 3 / μ) := by ring
      _ ≤ (72900 / μ) * (L₁ / L₂) := mul_le_mul_of_nonneg_left hL₂3_μ (by positivity)
      _ ≤ P₁ := by
          rw [hP₁, div_mul_div_comm, div_le_iff₀ (mul_pos hμ_pos (by linarith))]
          have h1 : (8 / μ) * L₁ * (μ * L₂) = 8 * L₁ * L₂ := by
            calc (8 / μ) * L₁ * (μ * L₂) = 8 * (μ * μ⁻¹) * L₁ * L₂ := by
                  simp only [div_eq_mul_inv]; ring
              _ = 8 * L₁ * L₂ := by rw [mul_inv_cancel₀ hμ_pos.ne']; ring
          rw [h1]; nlinarith
  · have hR₁_eq : ((4 * m : ℕ) : ℝ) = 4 / μ := by
      dsimp [μ]; push_cast; rw [one_div, div_inv_eq_mul]
    calc ((4 * m : ℕ) : ℝ) * P₁ ^ 2 = 256 * (1 / μ) ^ 3 * L₁ ^ 2 := by rw [hR₁_eq, hP₁]; ring
      _ ≤ 256 * L₁ ^ 3 * L₁ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinvμ_L₁ 3) (by norm_num))
            (by positivity)
      _ = 256 * L₁ ^ 5 := by ring
      _ ≤ (N : ℝ) := hL₁_pow

/-- Two-iteration explicit thin Fourier residue set: for sufficiently large primes $N$ and integers
$m \ge 2$ with $\mu = 1 / m \ge (\log \log N)^4 / \log N$, there exists a nonempty subset
$S \subseteq \mathbb{Z}/N\mathbb{Z}$ with $|f_S| \le \mu$ and
$|S| \le C \frac{L_1 L_2 \log(2 / \mu)}{\mu^4 (L_3 + \log(1 / \mu))}$. -/
theorem exists_twoIter_thinFourier_set :
    ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (N : ℕ) [Fact N.Prime], N₀ ≤ N →
      ∀ (m : ℕ), 2 ≤ m →
        let μ : ℝ := 1 / (m : ℝ)
        let L₁ := Real.log (N : ℝ)
        let L₂ := Real.log L₁
        let L₃ := Real.log L₂
        L₂ ^ 4 / L₁ ≤ μ →
          ∃ S : Finset (ZMod N), S.Nonempty ∧ finsetFourierBias N S ≤ μ ∧
            (S.card : ℝ) ≤
              C * (L₁ * L₂ * Real.log (2 / μ)) / (μ ^ 4 * (L₃ + Real.log (1 / μ))) := by
  refine ⟨⌈Real.exp (Real.exp 100000)⌉₊, 1200000, by norm_num, fun N _ hN₀ m hm2 ↦ ?_⟩
  intro μ L₁ L₂ L₃ hμ_lo
  have hN_pr : N.Prime := Fact.out
  obtain ⟨hL₁_big, hL₂_ge, hL₃_ge, _, hL₁_pow⟩ := large_iterated_log_bounds hN₀
  have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hμ_hi : μ < 1 := by dsimp [μ]; rw [div_lt_one (by positivity)]; linarith
  have hinvμ_L₁4 : 1 / μ ≤ L₁ / L₂ ^ 4 := by
    rw [div_le_div_iff₀ hμ_pos (pow_pos (by linarith) 4), one_mul]
    exact ((div_le_iff₀ (by linarith : 0 < L₁)).mp hμ_lo).trans_eq (mul_comm _ _)
  have hinvμ_L₁ : 1 / μ ≤ L₁ :=
    hinvμ_L₁4.trans (div_le_self (by linarith) (one_le_pow₀ (by linarith)))
  set P₁ : ℝ := (8 / μ) * L₁
  set P₀ : ℝ := (45 / μ) * Real.log P₁
  set R₀ : ℕ := ⌊2 + Real.log (1 + 12 / μ) / 2⌋₊
  set R₁ : ℕ := 4 * m
  obtain ⟨hP₁_250, hP₀_250, hR₀_ge2, hR₀_lb, hlogP₁_le, _, _, hcard01⟩ :=
    twoIter_round0_card_bound (by linarith) hL₂_ge hL₃_ge hμ_pos hμ_hi hinvμ_L₁ rfl rfl rfl
  obtain ⟨hR₀P₀2_le, hR₁P₁2_le⟩ :=
    twoIter_scales_valid (by linarith) hL₂_ge hL₁_pow hm2 hμ_lo hlogP₁_le rfl rfl rfl
  set S_card : ℕ := R₀ * ∑ p ∈ dyadicPrimes P₀, (symmIntervalNonzero p).card
  obtain ⟨p₀, hp₀⟩ := dyadicPrimes_nonempty (P := P₀) (by linarith)
  have hScard_ge2 : 2 ≤ S_card := by
    obtain ⟨hp₀3, hodd⟩ := dyadic_odd_and_ge_three (by linarith) hp₀
    have hp₀_c : 2 ≤ (symmIntervalNonzero p₀).card := by
      rw [card_symmIntervalNonzero_odd hodd]; omega
    have hsum : 2 ≤ ∑ p ∈ dyadicPrimes P₀, (symmIntervalNonzero p).card :=
      hp₀_c.trans
        (Finset.single_le_sum (f := fun p ↦ (symmIntervalNonzero p).card)
          (fun _ _ ↦ Nat.zero_le _) hp₀)
    dsimp [S_card]; nlinarith
  set S₁ : ℕ → Finset ℤ := fun q ↦
    zmodBalLiftFinset q (iteratedResidueFinset q R₀ P₀ symmIntervalNonzero)
  have hS₁_props : ∀ q ∈ dyadicPrimes P₁,
      (S₁ q).card = S_card ∧
        (∀ s ∈ S₁ q, s ≠ 0 ∧ |(s : ℝ)| < (q : ℝ) / 2) ∧
        multisetFourierBias q ((S₁ q).val.map Int.cast) ≤ μ / 3 := fun q hq ↦
    twoIter_step1_family hP₁_250 hP₀_250 hR₀_ge2 hμ_pos rfl hR₀_lb hR₀P₀2_le hq
  set S : Finset (ZMod N) := iteratedResidueFinset N R₁ P₁ S₁
  have hP₁_N : P₁ < (N : ℝ) := by
    have hR₁_ge : (8 : ℝ) ≤ R₁ := by dsimp [R₁]; exact_mod_cast (show 8 ≤ 4 * m by omega)
    nlinarith
  have hR₁_pos : 1 ≤ R₁ := by dsimp [R₁]; omega
  have hScard_eq : S.card = R₁ * ∑ q ∈ dyadicPrimes P₁, (S₁ q).card :=
    card_iteratedResidueFinset (by linarith) hR₁_pos hN_pr hR₁P₁2_le
      fun q hq s hs ↦ (hS₁_props q hq).2.1 s hs
  obtain ⟨q₀, hq₀⟩ := dyadicPrimes_nonempty (P := P₁) (by linarith)
  have hS_ne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc0 : S.card = 0 := by rw [hemp, Finset.card_empty]
    have hq₀_pos : 0 < (S₁ q₀).card := by rw [(hS₁_props q₀ hq₀).1]; omega
    have hsum_pos : 0 < ∑ q ∈ dyadicPrimes P₁, (S₁ q).card :=
      lt_of_lt_of_le hq₀_pos
        (Finset.single_le_sum (f := fun q ↦ (S₁ q).card) (fun _ _ ↦ Nat.zero_le _) hq₀)
    have hpos : 0 < S.card := by rw [hScard_eq]; exact Nat.mul_pos hR₁_pos hsum_pos
    omega
  have hR₁_eq : (R₁ : ℝ) = 4 / μ := by
    dsimp [R₁, μ]; push_cast; rw [one_div, div_inv_eq_mul]
  have hS_bias : finsetFourierBias N S ≤ μ := by
    rw [finsetFourierBias_iteratedResidueFinset_eq (by linarith) hR₁_pos hN_pr
      hR₁P₁2_le fun q hq s hs ↦ (hS₁_props q hq).2.1 s hs]
    have hiter := multisetFourierBias_iterated_le (q := N) (R := R₁) (S_card := S_card)
      (P := P₁) (ε := μ / 3) (S := fun q ↦ (S₁ q).val)
      (by linarith) hScard_ge2 hR₁_pos hN_pr hP₁_N
      (fun q hq ↦ (hS₁_props q hq).1)
      (fun q hq s hs ↦ ((hS₁_props q hq).2.1 s hs).2)
      (fun q hq ↦ (hS₁_props q hq).2.2)
    have ht2 : (2 / Real.sqrt 3) / (R₁ : ℝ) ≤ (3 / 10 : ℝ) * μ := by
      have hsq3 : (5 / 3 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
      rw [hR₁_eq, div_div, div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by positivity))]
      have h1 : (3 / 10 : ℝ) * μ * (Real.sqrt 3 * (4 / μ)) = (6 / 5 : ℝ) * Real.sqrt 3 := by
        calc (3 / 10 : ℝ) * μ * (Real.sqrt 3 * (4 / μ))
            = (6 / 5 : ℝ) * Real.sqrt 3 * (μ * μ⁻¹) := by simp only [div_eq_mul_inv]; ring
          _ = (6 / 5 : ℝ) * Real.sqrt 3 := by rw [mul_inv_cancel₀ hμ_pos.ne', mul_one]
      rw [h1]; linarith
    have ht3 : Real.log ((N : ℝ) / 3) / (((dyadicPrimes P₁).card : ℝ) * Real.log (P₁ / 2)) ≤
        (5 / 16 : ℝ) * μ := by
      have hV₁_gt := card_dyadicPrimes_gt hP₁_250
      have hlP₁2 : 0 < Real.log (P₁ / 2) := Real.log_pos (by linarith)
      have hden_gt : 2 * P₁ / 5 < ((dyadicPrimes P₁).card : ℝ) * Real.log (P₁ / 2) := by
        have hm := (div_lt_iff₀ (mul_pos (by norm_num) hlP₁2)).mp hV₁_gt
        linarith
      calc Real.log ((N : ℝ) / 3) / (((dyadicPrimes P₁).card : ℝ) * Real.log (P₁ / 2))
          ≤ L₁ / (2 * P₁ / 5) :=
            div_le_div₀ (by linarith) (Real.log_le_log (by linarith) (by linarith))
              (by linarith) hden_gt.le
        _ = (5 / 16 : ℝ) * μ := by
            rw [div_eq_iff (by linarith)]; dsimp [P₁]
            calc L₁ = (μ * μ⁻¹) * L₁ := by rw [mul_inv_cancel₀ hμ_pos.ne', one_mul]
              _ = 5 / 16 * μ * (2 * (8 / μ * L₁) / 5) := by simp only [div_eq_mul_inv]; ring
    linarith
  have hS_card : (S.card : ℝ) ≤ 1200000 * (L₁ * L₂ * Real.log (2 / μ)) /
      (μ ^ 4 * (L₃ + Real.log (1 / μ))) := by
    have hsum1 : ∑ q ∈ dyadicPrimes P₁, (S₁ q).card = (dyadicPrimes P₁).card * S_card := by
      rw [Finset.sum_congr rfl fun q hq ↦ (hS₁_props q hq).1, Finset.sum_const, smul_eq_mul]
    have hScard_le : (S_card : ℝ) ≤ (R₀ : ℝ) * (((dyadicPrimes P₀).card : ℝ) * P₀) := by
      dsimp [S_card]; push_cast
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (∑ p ∈ dyadicPrimes P₀, ((symmIntervalNonzero p).card : ℝ))
          ≤ (dyadicPrimes P₀).sum (fun _ ↦ P₀) := Finset.sum_le_sum fun p hp ↦ by
            obtain ⟨_, hodd⟩ := dyadic_odd_and_ge_three (by linarith) hp
            rw [card_symmIntervalNonzero_odd hodd]
            have hpP := (mem_dyadicPrimes_iff.mp hp).2.2
            have hp1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Nat.sub_le p 1)
            linarith
        _ = ((dyadicPrimes P₀).card : ℝ) * P₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hS_real : (S.card : ℝ) = (4 / μ) * (((dyadicPrimes P₁).card : ℝ) * (S_card : ℝ)) := by
      rw [hScard_eq, hsum1]; push_cast; rw [hR₁_eq]
    rw [hS_real]
    calc (4 / μ) * (((dyadicPrimes P₁).card : ℝ) * (S_card : ℝ))
        ≤ (4 / μ) * ((R₀ : ℝ) * (((dyadicPrimes P₁).card : ℝ) *
            (((dyadicPrimes P₀).card : ℝ) * P₀))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hm := mul_le_mul_of_nonneg_left hScard_le (Nat.cast_nonneg (dyadicPrimes P₁).card)
          linarith
      _ ≤ (4 / μ) * (300000 * (L₁ * L₂ * Real.log (2 / μ)) /
            (μ ^ 3 * (L₃ + Real.log (1 / μ)))) :=
          mul_le_mul_of_nonneg_left hcard01 (by positivity)
      _ = 1200000 * (L₁ * L₂ * Real.log (2 / μ)) / (μ ^ 4 * (L₃ + Real.log (1 / μ))) := by
          simp only [div_eq_mul_inv, mul_inv_rev]; ring
  exact ⟨S, hS_ne, hS_bias, hS_card⟩

/-- Simplified $O(L_1 L_2 / \mu^4)$ corollary of `exists_twoIter_thinFourier_set`. -/
theorem exists_twoIter_thinFourier_set_simple :
    ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (N : ℕ) [Fact N.Prime], N₀ ≤ N →
      ∀ (m : ℕ), 2 ≤ m →
        let μ : ℝ := 1 / (m : ℝ)
        let L₁ := Real.log (N : ℝ)
        let L₂ := Real.log L₁
        L₂ ^ 4 / L₁ ≤ μ →
          ∃ S : Finset (ZMod N), S.Nonempty ∧ finsetFourierBias N S ≤ μ ∧
            (S.card : ℝ) ≤ C * (L₁ * L₂ / μ ^ 4) := by
  obtain ⟨N₀, C, hC, hmain⟩ := exists_twoIter_thinFourier_set
  refine ⟨max N₀ ⌈Real.exp (Real.exp 100000)⌉₊, C, hC, fun N _ hN m hm2 hμ_lo ↦ ?_⟩
  obtain ⟨S, hS_ne, hbias, hcard⟩ := hmain N (le_of_max_le_left hN) m hm2 hμ_lo
  obtain ⟨_, _, hL₃_ge, _, _⟩ := large_iterated_log_bounds (le_of_max_le_right hN)
  set μ : ℝ := 1 / (m : ℝ)
  set L₁ : ℝ := Real.log (N : ℝ)
  set L₂ : ℝ := Real.log L₁
  set L₃ : ℝ := Real.log L₂
  have hm_pos : (0 : ℝ) < m := by positivity
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hlog2μ_le : Real.log (2 / μ) ≤ L₃ + Real.log (1 / μ) := by
    rw [show 2 / μ = 2 * (1 / μ) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_two_lt_d9]
  have hlog_inv_nn : 0 ≤ Real.log (1 / μ) :=
    Real.log_nonneg (by dsimp [μ]; rw [one_div_one_div]; exact_mod_cast (show 1 ≤ m by omega))
  refine ⟨S, hS_ne, hbias, hcard.trans ?_⟩
  calc C * (L₁ * L₂ * Real.log (2 / μ)) / (μ ^ 4 * (L₃ + Real.log (1 / μ)))
      ≤ C * (L₁ * L₂ * (L₃ + Real.log (1 / μ))) / (μ ^ 4 * (L₃ + Real.log (1 / μ))) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog2μ_le (by positivity)) hC.le) (by positivity)
    _ = (C * (L₁ * L₂) / μ ^ 4) *
          ((L₃ + Real.log (1 / μ)) / (L₃ + Real.log (1 / μ))) := by
        simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ = C * (L₁ * L₂ / μ ^ 4) := by
        rw [div_self (by linarith), mul_one, mul_div_assoc]

/-! ### Explicit Turán unit-tuple construction and low-coherence RIP matrices -/

private lemma turan_bind_powerSum_le {N R₀ k : ℕ} {P₁ P₀ μ : ℝ}
    (hP₁_250 : 250 ≤ P₁) (hP₀_250 : 250 ≤ P₀) (hR₀_ge2 : 2 ≤ R₀)
    (hμ_pos : 0 < μ) (hP₁ : P₁ = (8 / μ) * Real.log (N : ℝ))
    (hP₀ : P₀ = (45 / μ) * Real.log P₁)
    (hR₀_lb : 1 + Real.log (1 + 12 / μ) / 2 ≤ (R₀ : ℝ))
    (h2P₀_P₁ : 2 * P₀ ≤ P₁) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    let Mq : (q : ℕ) → Multiset (ZMod q) := fun q ↦
      iteratedResidueMultiset q R₀ P₀ fun p ↦ (symmIntervalFull p).val
    let Scard : ℕ := R₀ * ∑ p ∈ dyadicPrimes P₀, p
    ‖∑ q ∈ dyadicPrimes P₁,
        ((Mq q).map fun (t : ZMod q) ↦ addExp ((k : ℝ) * (t.val : ℝ) / (q : ℝ))).sum‖ ≤
      μ * (((dyadicPrimes P₁).card * Scard : ℕ) : ℝ) := by
  intro Mq Scard
  have hMq_card : ∀ q : ℕ, (Mq q).card = Scard := fun q ↦ by
    dsimp [Mq, Scard]
    rw [card_iteratedResidueMultiset]
    exact congr_arg _ (Finset.sum_congr rfl fun p hp ↦
      card_symmIntervalFull_odd (dyadic_odd_and_ge_three (by linarith) hp).2)
  set D_dvd := (dyadicPrimes P₁).filter (· ∣ k)
  set D_ndvd := (dyadicPrimes P₁).filter (fun q ↦ ¬ (q ∣ k))
  have hsplit := (Finset.sum_filter_add_sum_filter_not (dyadicPrimes P₁) (· ∣ k)
    fun q ↦ ‖((Mq q).map fun (t : ZMod q) ↦ addExp ((k : ℝ) * (t.val : ℝ) / (q : ℝ))).sum‖).symm
  have hdvd_le : (∑ q ∈ D_dvd,
      ‖((Mq q).map fun (t : ZMod q) ↦ addExp ((k : ℝ) * (t.val : ℝ) / (q : ℝ))).sum‖) ≤
      (5 / 16 : ℝ) * μ * (((dyadicPrimes P₁).card * Scard : ℕ) : ℝ) := by
    have htriv : ∀ q ∈ D_dvd,
        ‖((Mq q).map fun (t : ZMod q) ↦ addExp ((k : ℝ) * (t.val : ℝ) / (q : ℝ))).sum‖ ≤
          (Scard : ℝ) := fun q _ ↦
      (norm_multiset_sum_le _).trans_eq
        (by rw [Multiset.map_map]; simp [norm_addExp, hMq_card q])
    have hd_card : (D_dvd.card : ℝ) ≤ Real.log (N : ℝ) / Real.log (P₁ / 2) :=
      (card_dyadic_dvd_le_log (P := P₁) (by linarith) hk1).trans
        (div_le_div_of_nonneg_right
          (Real.log_le_log (Nat.cast_pos.mpr hk1) (Nat.cast_le.mpr hkN))
          (Real.log_pos (by linarith)).le)
    have hV₁_gt := card_dyadicPrimes_gt hP₁_250
    have hlP₁2 : 0 < Real.log (P₁ / 2) := Real.log_pos (by linarith)
    have hratio :
        Real.log (N : ℝ) / Real.log (P₁ / 2) ≤ (5 / 16 : ℝ) * μ * ((dyadicPrimes P₁).card : ℝ) := by
      have hm := (div_lt_iff₀ (mul_pos (by norm_num) hlP₁2)).mp hV₁_gt
      rw [div_le_iff₀ hlP₁2]
      have hP₁_eq : (5 / 16 : ℝ) * μ * (2 * P₁ / 5) = Real.log (N : ℝ) := by
        rw [hP₁]; field_simp [hμ_pos.ne']; ring
      nlinarith
    calc (∑ q ∈ D_dvd,
          ‖((Mq q).map fun (t : ZMod q) ↦ addExp ((k : ℝ) * (t.val : ℝ) / (q : ℝ))).sum‖)
        ≤ (D_dvd.card : ℝ) * (Scard : ℝ) :=
          (Finset.sum_le_sum htriv).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ ((5 / 16 : ℝ) * μ * ((dyadicPrimes P₁).card : ℝ)) * (Scard : ℝ) :=
          mul_le_mul_of_nonneg_right (hd_card.trans hratio) (by positivity)
      _ = (5 / 16 : ℝ) * μ * (((dyadicPrimes P₁).card * Scard : ℕ) : ℝ) := by push_cast; ring
  have hndvd_le : (∑ q ∈ D_ndvd,
      ‖((Mq q).map fun (t : ZMod q) ↦ addExp ((k : ℝ) * (t.val : ℝ) / (q : ℝ))).sum‖) ≤
      (1 / 3 : ℝ) * μ * (((dyadicPrimes P₁).card * Scard : ℕ) : ℝ) := by
    have hq_bd : ∀ q ∈ D_ndvd,
        ‖((Mq q).map fun (t : ZMod q) ↦ addExp ((k : ℝ) * (t.val : ℝ) / (q : ℝ))).sum‖ ≤
          (μ / 3) * (Scard : ℝ) := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hq_dy, hq_ndv⟩
      obtain ⟨hq_pr, hR₀_cond, h15⟩ :=
        round0_step_params (by linarith) hμ_pos hP₀ hR₀_lb hq_dy
      have hq_lo := (mem_dyadicPrimes_iff.mp hq_dy).2.1
      have hbias_q : multisetFourierBias q (Mq q) ≤ μ / 3 :=
        (multisetFourierBias_symmIntervalFull_fifteen_le hP₀_250 hq_pr (by linarith)
          (by omega) hR₀_cond).trans h15
      exact (norm_sum_map_addExp_le_multisetFourierBias hq_pr.pos (Mq q) hq_ndv).trans
        (by rw [hMq_card q]; exact mul_le_mul_of_nonneg_right hbias_q (by positivity))
    have hnd_V₁ : (D_ndvd.card : ℝ) ≤ ((dyadicPrimes P₁).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    calc (∑ q ∈ D_ndvd,
          ‖((Mq q).map fun (t : ZMod q) ↦ addExp ((k : ℝ) * (t.val : ℝ) / (q : ℝ))).sum‖)
        ≤ (D_ndvd.card : ℝ) * ((μ / 3) * (Scard : ℝ)) :=
          (Finset.sum_le_sum hq_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ ((dyadicPrimes P₁).card : ℝ) * ((μ / 3) * (Scard : ℝ)) :=
          mul_le_mul_of_nonneg_right hnd_V₁ (by positivity)
      _ = (1 / 3 : ℝ) * μ * (((dyadicPrimes P₁).card * Scard : ℕ) : ℝ) := by push_cast; ring
  have htot := ((norm_sum_le _ _).trans_eq hsplit).trans (add_le_add hdvd_le hndvd_le)
  have hnn : (0 : ℝ) ≤ μ * (((dyadicPrimes P₁).card * Scard : ℕ) : ℝ) := by positivity
  linarith

/-- Explicit complex unit-tuple construction for Turán's power-sum problem: for every sufficiently
large integer $N$ and every real $\mu \in [(\log \log N)^3 / \log N, 1)$, there exist a composite
dimension $n \ge 4$ and a tuple $z \in \mathbb{C}^n$ with $|z_j| = 1$, $M_N(z) \le \mu n$, and
$n \le C \frac{L_1 L_2 \log(2 / \mu)}{\mu^3 (L_3 + \log(1 / \mu))}$. -/
theorem exists_turan_unitTuple :
    ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ μ : ℝ,
        let L₁ := Real.log (N : ℝ)
        let L₂ := Real.log L₁
        let L₃ := Real.log L₂
        L₂ ^ 3 / L₁ ≤ μ → μ < 1 →
          ∃ (n : ℕ) (z : Fin n → ℂ),
            4 ≤ n ∧ ¬ Nat.Prime n ∧ (∀ j : Fin n, ‖z j‖ = 1) ∧
              turanPowerMax N z ≤ μ * (n : ℝ) ∧
              (n : ℝ) ≤ C * (L₁ * L₂ * Real.log (2 / μ)) / (μ ^ 3 * (L₃ + Real.log (1 / μ))) := by
  refine ⟨⌈Real.exp (Real.exp 100000)⌉₊, 300000, by norm_num, fun N hN₀ μ ↦ ?_⟩
  intro L₁ L₂ L₃ hμ_lo hμ_hi
  obtain ⟨hL₁_big, hL₂_ge, hL₃_ge, hL₂_sq, _⟩ := large_iterated_log_bounds hN₀
  have hμ_pos : 0 < μ := lt_of_lt_of_le (div_pos (by positivity) (by linarith)) hμ_lo
  have hinvμ_L₁ : 1 / μ ≤ L₁ := by
    rw [div_le_iff₀ hμ_pos]
    have h1 := (div_le_iff₀ (by linarith : 0 < L₁)).mp hμ_lo
    have h2 : (1 : ℝ) ≤ L₂ ^ 3 := one_le_pow₀ (by linarith)
    linarith
  set P₁ : ℝ := (8 / μ) * L₁
  set P₀ : ℝ := (45 / μ) * Real.log P₁
  set R₀ : ℕ := ⌊2 + Real.log (1 + 12 / μ) / 2⌋₊
  obtain ⟨hP₁_250, hP₀_250, hR₀_ge2, hR₀_lb, hlogP₁_le, _, _, hcard01⟩ :=
    twoIter_round0_card_bound (by linarith) hL₂_ge hL₃_ge hμ_pos hμ_hi hinvμ_L₁ rfl rfl rfl
  have h2P₀_P₁ : 2 * P₀ ≤ P₁ := by
    have h1 : 2 * P₀ ≤ (270 / μ) * L₂ := by
      rw [show P₀ = (45 / μ) * Real.log P₁ from rfl,
        show (270 / μ) * L₂ = 2 * ((45 / μ) * (3 * L₂)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogP₁_le (by positivity))
        (by norm_num)
    have h2 : (270 / μ) * L₂ ≤ (8 / μ) * L₁ := by
      rw [show (270 / μ) * L₂ = (1 / μ) * (270 * L₂) by ring,
        show (8 / μ) * L₁ = (1 / μ) * (8 * L₁) by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    exact h1.trans h2
  set Mq : (q : ℕ) → Multiset (ZMod q) := fun q ↦
    iteratedResidueMultiset q R₀ P₀ fun p ↦ (symmIntervalFull p).val
  set sumP₀ : ℕ := ∑ p ∈ dyadicPrimes P₀, p
  set Scard : ℕ := R₀ * sumP₀
  have hMq_card : ∀ q : ℕ, (Mq q).card = Scard := fun q ↦ by
    dsimp [Mq, Scard, sumP₀]
    rw [card_iteratedResidueMultiset]
    exact congr_arg _ (Finset.sum_congr rfl fun p hp ↦
      card_symmIntervalFull_odd (dyadic_odd_and_ge_three (by linarith) hp).2)
  set Zms : Multiset ℂ := (dyadicPrimes P₁).val.bind fun q ↦
    (Mq q).map fun (t : ZMod q) ↦ addExp ((t.val : ℝ) / (q : ℝ))
  set Lz : List ℂ := Quotient.out Zms
  have hLz_coe : (Lz : Multiset ℂ) = Zms := Quotient.out_eq Zms
  set n : ℕ := Lz.length
  set z : Fin n → ℂ := fun j ↦ Lz[j.1]
  have hn_eq : n = (dyadicPrimes P₁).card * Scard := by
    have hc1 : n = Zms.card := by rw [← hLz_coe]; rfl
    rw [hc1]; dsimp [Zms]
    rw [Multiset.card_bind]
    have hmap_c : ∀ q : ℕ, ((Mq q).map fun (t : ZMod q) ↦ addExp ((t.val : ℝ) / (q : ℝ))).card =
        Scard := fun q ↦ (Multiset.card_map _ _).trans (hMq_card q)
    rw [show (Multiset.card ∘ fun q : ℕ ↦
      (Mq q).map fun (t : ZMod q) ↦ addExp ((t.val : ℝ) / (q : ℝ))) = fun _ ↦ Scard from
      funext hmap_c]
    change ((dyadicPrimes P₁).sum fun _ ↦ Scard) = _
    rw [Finset.sum_const, smul_eq_mul]
  obtain ⟨q₀, hq₀⟩ := dyadicPrimes_nonempty (P := P₁) (by linarith)
  obtain ⟨p₀, hp₀⟩ := dyadicPrimes_nonempty (P := P₀) (by linarith)
  have hV₁_ge1 : 1 ≤ (dyadicPrimes P₁).card := Finset.card_pos.mpr ⟨q₀, hq₀⟩
  have hsumP₀_ge3 : 3 ≤ sumP₀ :=
    (dyadic_odd_and_ge_three (by linarith) hp₀).1.trans
      (Finset.single_le_sum (f := fun p : ℕ ↦ p) (fun _ _ ↦ Nat.zero_le _) hp₀)
  have hScard_ge6 : 6 ≤ Scard := by dsimp [Scard]; nlinarith
  have hn_ge4 : 4 ≤ n := by rw [hn_eq]; nlinarith
  have hn_not_prime : ¬ Nat.Prime n := by
    rw [show n = R₀ * ((dyadicPrimes P₁).card * sumP₀) by rw [hn_eq]; dsimp [Scard]; ring]
    exact Nat.not_prime_mul (by omega) (by nlinarith)
  have hz_unit : ∀ j : Fin n, ‖z j‖ = 1 := fun j ↦ by
    have hmem : z j ∈ Zms := by
      rw [← hLz_coe]
      exact Multiset.mem_coe.mpr (List.getElem_mem _)
    rcases Multiset.mem_bind.mp hmem with ⟨q, _, hmq⟩
    rcases Multiset.mem_map.mp hmq with ⟨t, _, heq⟩
    rw [← heq, norm_addExp]
  have hpow_le : turanPowerMax N z ≤ μ * (n : ℝ) := by
    rw [turanPowerMax_le_iff]
    refine ⟨by positivity, fun k hk1 hkN ↦ ?_⟩
    have hsum_z : (∑ j : Fin n, (z j) ^ k) =
        ∑ q ∈ dyadicPrimes P₁,
          ((Mq q).map fun (t : ZMod q) ↦ addExp ((k : ℝ) * (t.val : ℝ) / (q : ℝ))).sum := by
      have h1 : (∑ j : Fin n, (z j) ^ k) = ((Lz : Multiset ℂ).map fun w ↦ w ^ k).sum := by
        dsimp [z, n]
        exact Fin.sum_univ_fun_getElem Lz fun w ↦ w ^ k
      rw [h1, hLz_coe]; dsimp [Zms]
      rw [Multiset.map_bind, Multiset.sum_bind]
      have hq_eq : ∀ q : ℕ,
          (((Mq q).map fun (t : ZMod q) ↦ addExp ((t.val : ℝ) / (q : ℝ))).map fun w ↦ w ^ k).sum =
            ((Mq q).map fun (t : ZMod q) ↦ addExp ((k : ℝ) * (t.val : ℝ) / (q : ℝ))).sum :=
        fun q ↦ by
          rw [Multiset.map_map]
          refine congr_arg Multiset.sum (Multiset.map_congr rfl fun t _ ↦ ?_)
          simp only [Function.comp_def, ← addExp_nat_mul, mul_div_assoc]
      simp_rw [hq_eq]; rfl
    rw [hsum_z, hn_eq]
    exact turan_bind_powerSum_le hP₁_250 hP₀_250 hR₀_ge2 hμ_pos rfl rfl hR₀_lb h2P₀_P₁ hk1 hkN
  have hn_ub : (n : ℝ) ≤ 300000 * (L₁ * L₂ * Real.log (2 / μ)) /
      (μ ^ 3 * (L₃ + Real.log (1 / μ))) := by
    have hsumP₀_le : (sumP₀ : ℝ) ≤ ((dyadicPrimes P₀).card : ℝ) * P₀ := by
      dsimp [sumP₀]; push_cast
      calc (∑ p ∈ dyadicPrimes P₀, (p : ℝ))
          ≤ (dyadicPrimes P₀).sum (fun _ ↦ P₀) :=
            Finset.sum_le_sum fun p hp ↦ (mem_dyadicPrimes_iff.mp hp).2.2
        _ = ((dyadicPrimes P₀).card : ℝ) * P₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hn_le_prod : (n : ℝ) ≤
        (R₀ : ℝ) * (((dyadicPrimes P₁).card : ℝ) * (((dyadicPrimes P₀).card : ℝ) * P₀)) := by
      rw [hn_eq]; dsimp [Scard]; push_cast
      have hm := mul_le_mul_of_nonneg_left hsumP₀_le
        (mul_nonneg (Nat.cast_nonneg (dyadicPrimes P₁).card) (Nat.cast_nonneg R₀))
      linarith
    exact hn_le_prod.trans hcard01
  exact ⟨n, z, hn_ge4, hn_not_prime, hz_unit, hpow_le, hn_ub⟩

/-- Simplified $O(L_1 L_2 / \mu^3)$ corollary of `exists_turan_unitTuple`. -/
theorem exists_turan_unitTuple_simple :
    ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ μ : ℝ,
        let L₁ := Real.log (N : ℝ)
        let L₂ := Real.log L₁
        L₂ ^ 3 / L₁ ≤ μ → μ < 1 →
          ∃ (n : ℕ) (z : Fin n → ℂ),
            4 ≤ n ∧ ¬ Nat.Prime n ∧ (∀ j : Fin n, ‖z j‖ = 1) ∧
              turanPowerMax N z ≤ μ * (n : ℝ) ∧
              (n : ℝ) ≤ C * (L₁ * L₂ / μ ^ 3) := by
  obtain ⟨N₀, C, hC, hmain⟩ := exists_turan_unitTuple
  refine ⟨max N₀ ⌈Real.exp (Real.exp 100000)⌉₊, C, hC, fun N hN μ ↦ ?_⟩
  intro L₁ L₂ hμ_lo hμ_hi
  obtain ⟨n, z, hn4, hnp, hz, hpow, hn_ub⟩ := hmain N (le_of_max_le_left hN) μ hμ_lo hμ_hi
  obtain ⟨_, _, hL₃_ge, _, _⟩ := large_iterated_log_bounds (le_of_max_le_right hN)
  set L₃ : ℝ := Real.log L₂
  have hμ_pos : 0 < μ := lt_of_lt_of_le (div_pos (by positivity) (by
    have := (large_iterated_log_bounds (le_of_max_le_right hN)).1; linarith)) hμ_lo
  have hlog_inv_pos : 0 < Real.log (1 / μ) := Real.log_pos ((one_lt_div hμ_pos).mpr hμ_hi)
  have hlog2μ_le : Real.log (2 / μ) ≤ L₃ + Real.log (1 / μ) := by
    rw [show 2 / μ = 2 * (1 / μ) by ring, Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_two_lt_d9]
  refine ⟨n, z, hn4, hnp, hz, hpow, hn_ub.trans ?_⟩
  calc C * (L₁ * L₂ * Real.log (2 / μ)) / (μ ^ 3 * (L₃ + Real.log (1 / μ)))
      ≤ C * (L₁ * L₂ * (L₃ + Real.log (1 / μ))) / (μ ^ 3 * (L₃ + Real.log (1 / μ))) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog2μ_le (by positivity)) hC.le) (by positivity)
    _ = (C * (L₁ * L₂) / μ ^ 3) *
          ((L₃ + Real.log (1 / μ)) / (L₃ + Real.log (1 / μ))) := by
        simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ = C * (L₁ * L₂ / μ ^ 3) := by
        rw [div_self (by linarith), mul_one, mul_div_assoc]

/-- Reciprocal-integer specialization $\mu = 1 / m$ ($m \ge 2$) of `exists_turan_unitTuple`. -/
theorem exists_turan_unitTuple_inv_nat :
    ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ (m : ℕ), 2 ≤ m →
        let μ : ℝ := 1 / (m : ℝ)
        let L₁ := Real.log (N : ℝ)
        let L₂ := Real.log L₁
        let L₃ := Real.log L₂
        L₂ ^ 3 / L₁ ≤ μ →
          ∃ (n : ℕ) (z : Fin n → ℂ),
            4 ≤ n ∧ ¬ Nat.Prime n ∧ (∀ j : Fin n, ‖z j‖ = 1) ∧
              turanPowerMax N z ≤ μ * (n : ℝ) ∧
              (n : ℝ) ≤ C * (L₁ * L₂ * Real.log (2 / μ)) / (μ ^ 3 * (L₃ + Real.log (1 / μ))) := by
  obtain ⟨N₀, C, hC, hmain⟩ := exists_turan_unitTuple
  refine ⟨N₀, C, hC, fun N hN m hm2 hμ_lo ↦ hmain N hN (1 / (m : ℝ)) hμ_lo ?_⟩
  rw [div_lt_one (by positivity)]
  exact_mod_cast (show 1 < m by omega)

/-- Explicit low-coherence and Complex/Realified RIP sensing matrix construction from Turán unit
tuples: for sufficiently large $N$ and $\mu \in [(\log \log N)^3 / \log N, 1)$, there exist a
composite row count $n \ge 4$ and an $n \times N$ unit-column matrix $\Phi$ with mutual coherence at
most $\mu$, complex and realified RIP of every order $k \ge 1$ with constant $(k - 1) \mu$, and
$n \le C \frac{L_1 L_2 \log(2 / \mu)}{\mu^3 (L_3 + \log(1 / \mu))}$. -/
theorem exists_turan_coherence_rip_matrix :
    ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ μ : ℝ,
        let L₁ := Real.log (N : ℝ)
        let L₂ := Real.log L₁
        let L₃ := Real.log L₂
        L₂ ^ 3 / L₁ ≤ μ → μ < 1 →
          ∃ (n : ℕ) (Φ : Matrix (Fin n) (Fin N) ℂ),
            4 ≤ n ∧ ¬ Nat.Prime n ∧ Φ.IsUnitNormCols ∧ Φ.columnCoherence ≤ μ ∧
              (∀ k : ℕ, 1 ≤ k → Φ.IsComplexRestrictedIsometry k (((k : ℝ) - 1) * μ)) ∧
              (∀ k : ℕ, 1 ≤ k → (Φ.realifyRIP).IsRestrictedIsometry k (((k : ℝ) - 1) * μ)) ∧
              (n : ℝ) ≤ C * (L₁ * L₂ * Real.log (2 / μ)) / (μ ^ 3 * (L₃ + Real.log (1 / μ))) := by
  obtain ⟨N₀, C, hC, hmain⟩ := exists_turan_unitTuple
  refine ⟨max N₀ 2, C, hC, fun N hN μ hμ_lo hμ_hi ↦ ?_⟩
  have hN2 : 2 ≤ N := le_of_max_le_right hN
  obtain ⟨n, z, hn4, hnp, hz, hpow, hn_ub⟩ := hmain N (le_of_max_le_left hN) μ hμ_lo hμ_hi
  set Φ := turanMatrix N z
  have hunit : Φ.IsUnitNormCols := isUnitNormCols_turanMatrix (by omega) hz
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcoh_le : Φ.columnCoherence ≤ μ := by
    rw [columnCoherence_turanMatrix (by omega) hN2 hz, inv_mul_le_iff₀ hn_pos, mul_comm]
    exact (turanPowerMax_mono (by omega : N - 1 ≤ N) z).trans hpow
  have hcrip : ∀ k : ℕ, 1 ≤ k → Φ.IsComplexRestrictedIsometry k (((k : ℝ) - 1) * μ) :=
    fun k hk ↦ Matrix.isComplexRestrictedIsometry_of_isCoherenceBounded hk hunit
      (Matrix.columnCoherence_le_iff.mp hcoh_le)
  exact ⟨n, Φ, hn4, hnp, hunit, hcoh_le, hcrip,
    fun k hk ↦ (hcrip k hk).isRestrictedIsometry_realifyRIP, hn_ub⟩

/-- Concrete witness: the $2 \times 2$ Turán matrix for $z = (1, -1)$ has zero mutual coherence. -/
theorem turanPowerSums_witness : (turanMatrix 2 ![1, -1]).columnCoherence = 0 := by
  have hz : ∀ j : Fin 2, ‖(![1, -1] : Fin 2 → ℂ) j‖ = 1 := fun j ↦ by
    fin_cases j <;> simp
  rw [columnCoherence_turanMatrix (by decide) (by decide) hz, show 2 - 1 = 1 by rfl,
    turanPowerMax_def, show Finset.Icc 1 1 = {1} by decide, Finset.fold_singleton,
    Fin.sum_univ_two]
  simp

end FlatExponentialSum
