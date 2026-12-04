/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.TNConfiguration.Basic

/-!
# Minor Characterization, Recursive Reconstruction, and Witnesses for $T_N$ Configurations

This module establishes the minor characterization and explicit recursive reconstruction of $T_N$
configurations of real $m \times n$ matrices inside `namespace PaperLib.Matrix`, together with
concrete positive and negative witnesses in `Matrix (Fin 2) (Fin 2) ℝ`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Explicit recursive reconstruction**: the weighted prefix matrices
   `PaperLib.Matrix.tnReconPrefix`, base matrix `PaperLib.Matrix.tnReconBase`, cyclic increments
   `PaperLib.Matrix.tnReconStep`, the algebraic $T_N$ recurrence system
   `PaperLib.Matrix.tnRecon_equations`, and the rank-at-most-one bound
   `PaperLib.Matrix.tnReconStep_rank_le_one` under the minor kernel condition.
2. **Minor characterization of $T_N$ configurations**: the full equivalence
   `PaperLib.Matrix.isTNConfig_iff_exists_tnDetMatrix_mulVec_eq_zero` between `Matrix.IsTNConfig X`
   and injectivity of `X` together with existence of `μ > 1` and strictly positive `lam` satisfying
   `tnDetMatrix X μ Z *ᵥ lam = 0` for all ordered $2 \times 2$ minor indices `Z`.
3. **Concrete witnesses**: the explicit diagonal Tartar $T_4$ configuration
   `PaperLib.Matrix.tartarT4` in `Matrix (Fin 2) (Fin 2) ℝ`
   (`PaperLib.Matrix.isTNConfig_tartarT4`) and the non-$T_2$ pair `{I_2, -I_2}`
   (`PaperLib.Matrix.not_isTNConfig_two_id_neg_id`).

## Main definitions

* `PaperLib.Matrix.tnReconPrefix`, `PaperLib.Matrix.tnReconBase`, `PaperLib.Matrix.tnReconStep`
* `PaperLib.Matrix.tartarT4`

## Main results

* `PaperLib.Matrix.tnRecon_equations`, `PaperLib.Matrix.tnReconStep_rank_le_one`
* `PaperLib.Matrix.isTNConfig_iff_exists_tnDetMatrix_mulVec_eq_zero`
* `PaperLib.Matrix.isTNConfig_tartarT4`, `PaperLib.Matrix.not_isTNConfig_two_id_neg_id`

## References

* L. Székelyhidi, *Rank-one convex hulls in $\mathbb{R}^{2 \times 2}$*, Calculus of Variations and
  Partial Differential Equations **22** (2005), 253–281, `doi:10.1007/s00526-004-0272-y`.
* B. Dacorogna, *Direct Methods in the Calculus of Variations*, 2nd ed., Springer, 2008,
  `doi:10.1007/978-0-387-55249-1`.
* C. De Lellis, G. De Philippis, B. Kirchheim, and R. Tione, *Geometric measure theory and
  differential inclusions*, Annales de la Faculté des Sciences de Toulouse Mathématiques (2021),
  `doi:10.5802/afst.1691`, `arXiv:1910.00335`.

## Tags

$T_N$ configuration, Tartar configuration, rank-one convex hull, matrix minors
-/

public section

open _root_.Matrix
open scoped Matrix

namespace PaperLib.Matrix

section Characterization

/-- The reconstructed prefix matrix $P_i = \sum_{j = 0}^{N - 1} t^i_j X_j$. -/
noncomputable def tnReconPrefix {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ) (μ : ℝ)
    (lam : Fin N → ℝ) (i : Fin N) : Matrix (Fin m) (Fin n) ℝ :=
  ∑ j, tnWeight μ lam i j • X j

/-- Unfolding identity for `PaperLib.Matrix.tnReconPrefix`. -/
theorem tnReconPrefix_def {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ) (μ : ℝ)
    (lam : Fin N → ℝ) (i : Fin N) :
    tnReconPrefix X μ lam i = ∑ j, tnWeight μ lam i j • X j := by
  rfl

/-- The reconstructed base matrix $Q = P_0$ (or `0` when `N = 0`). -/
noncomputable def tnReconBase {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ) (μ : ℝ)
    (lam : Fin N → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  if h : 0 < N then tnReconPrefix X μ lam ⟨0, h⟩ else 0

/-- Unfolding identity for `PaperLib.Matrix.tnReconBase`. -/
theorem tnReconBase_def {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ) (μ : ℝ)
    (lam : Fin N → ℝ) :
    tnReconBase X μ lam = if h : 0 < N then tnReconPrefix X μ lam ⟨0, h⟩ else 0 := by
  rfl

/-- The reconstructed increment matrix $D_i = P_{i+1} - P_i$
(cyclically wrapping at $i = N - 1$). -/
noncomputable def tnReconStep {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ) (μ : ℝ)
    (lam : Fin N → ℝ) (i : Fin N) : Matrix (Fin m) (Fin n) ℝ :=
  if h : i.1 + 1 < N then
    tnReconPrefix X μ lam ⟨i.1 + 1, h⟩ - tnReconPrefix X μ lam i
  else
    tnReconPrefix X μ lam ⟨0, Nat.zero_lt_of_lt i.2⟩ - tnReconPrefix X μ lam i

/-- Unfolding identity for `PaperLib.Matrix.tnReconStep`. -/
theorem tnReconStep_def {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ) (μ : ℝ)
    (lam : Fin N → ℝ) (i : Fin N) :
    tnReconStep X μ lam i =
      if h : i.1 + 1 < N then
        tnReconPrefix X μ lam ⟨i.1 + 1, h⟩ - tnReconPrefix X μ lam i
      else
        tnReconPrefix X μ lam ⟨0, Nat.zero_lt_of_lt i.2⟩ - tnReconPrefix X μ lam i := by
  rfl

private lemma fin_filter_lt_succ {N k : ℕ} (hk : k + 1 < N) :
    Finset.univ.filter (· < (⟨k + 1, hk⟩ : Fin N)) =
      insert ⟨k, Nat.lt_of_succ_lt hk⟩
        (Finset.univ.filter (· < (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N))) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
    Fin.ext_iff]
  omega

private lemma tnNormConst_succ_sub {N : ℕ} (μ : ℝ) (lam : Fin N → ℝ) {i : Fin N}
    (h : i.1 + 1 < N) :
    tnNormConst μ lam ⟨i.1 + 1, h⟩ - tnNormConst μ lam i = (μ - 1) * lam i := by
  rw [tnNormConst_def, tnNormConst_def, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · have hlt : i < ⟨i.1 + 1, h⟩ := by simp [Fin.lt_def]
    simp [hlt, sub_mul]
  · intro j _ hji
    have hiff : j < (⟨i.1 + 1, h⟩ : Fin N) ↔ j < i := by simp only [Fin.lt_def]; omega
    simp [hiff]
  · simp

private lemma tnNormConst_succ_eq_tnCoeff_mul {N : ℕ} {μ : ℝ} {lam : Fin N → ℝ}
    (hμ : 1 < μ) (hlam : ∀ j, 0 < lam j) {i : Fin N} (h : i.1 + 1 < N) :
    tnNormConst μ lam ⟨i.1 + 1, h⟩ = tnCoeff μ lam i * ((μ - 1) * lam i) := by
  have hden : (μ - 1) * lam i ≠ 0 := mul_ne_zero (sub_pos.mpr hμ).ne' (hlam i).ne'
  rw [tnCoeff_def, div_mul_cancel₀ _ hden, tnNormConst_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : j < (⟨i.1 + 1, h⟩ : Fin N) ↔ j ≤ i := by simp only [Fin.lt_def, Fin.le_def]; omega
  simp [hiff]

private lemma mul_tnNormConst_zero_eq_tnCoeff_mul {N : ℕ} {μ : ℝ} {lam : Fin N → ℝ}
    (hμ : 1 < μ) (hlam : ∀ j, 0 < lam j) {i : Fin N} (h : ¬ i.1 + 1 < N) :
    μ * tnNormConst μ lam ⟨0, Nat.zero_lt_of_lt i.2⟩ = tnCoeff μ lam i * ((μ - 1) * lam i) := by
  have hden : (μ - 1) * lam i ≠ 0 := mul_ne_zero (sub_pos.mpr hμ).ne' (hlam i).ne'
  rw [tnCoeff_def, div_mul_cancel₀ _ hden, tnNormConst_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnotlt : ¬ j < (⟨0, Nat.zero_lt_of_lt i.2⟩ : Fin N) := by simp [Fin.lt_def]
  have hle : j ≤ i := by simp only [Fin.le_def]; omega
  simp [hnotlt, hle]

private lemma sum_tnReconStep_prefix {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ) (μ : ℝ)
    (lam : Fin N → ℝ) (i : Fin N) :
    tnReconBase X μ lam + ∑ j ∈ Finset.univ.filter (· < i), tnReconStep X μ lam j =
      tnReconPrefix X μ lam i := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.2
  have hbase : tnReconBase X μ lam = tnReconPrefix X μ lam ⟨0, hN⟩ := by
    simp [tnReconBase_def, hN]
  rw [hbase]
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
    have hempty : Finset.univ.filter (· < (⟨0, hk⟩ : Fin N)) = ∅ := by ext j; simp [Fin.lt_def]
    rw [hempty, Finset.sum_empty, add_zero]
  | succ k ih =>
    have hk' : k < N := Nat.lt_of_succ_lt hk
    have hnotmem : (⟨k, hk'⟩ : Fin N) ∉ Finset.univ.filter (· < (⟨k, hk'⟩ : Fin N)) := by simp
    have hstep : tnReconStep X μ lam ⟨k, hk'⟩ =
        tnReconPrefix X μ lam ⟨k + 1, hk⟩ - tnReconPrefix X μ lam ⟨k, hk'⟩ := by
      simp [tnReconStep_def, hk]
    rw [fin_filter_lt_succ hk, Finset.sum_insert hnotmem, hstep]
    have hih := ih hk'
    calc
      tnReconPrefix X μ lam ⟨0, hN⟩ +
          (tnReconPrefix X μ lam ⟨k + 1, hk⟩ - tnReconPrefix X μ lam ⟨k, hk'⟩ +
            ∑ x ∈ Finset.univ.filter (· < (⟨k, hk'⟩ : Fin N)), tnReconStep X μ lam x)
          = (tnReconPrefix X μ lam ⟨0, hN⟩ +
              ∑ x ∈ Finset.univ.filter (· < (⟨k, hk'⟩ : Fin N)), tnReconStep X μ lam x) +
            (tnReconPrefix X μ lam ⟨k + 1, hk⟩ - tnReconPrefix X μ lam ⟨k, hk'⟩) := by abel
      _ = tnReconPrefix X μ lam ⟨k + 1, hk⟩ := by rw [hih]; abel

private lemma fin_univ_eq_insert_last {N : ℕ} (hpos : 0 < N) :
    (Finset.univ : Finset (Fin N)) =
      insert ⟨N - 1, Nat.sub_lt hpos Nat.one_pos⟩
        (Finset.univ.filter (· < (⟨N - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin N))) := by
  ext j
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
    Fin.lt_def]
  exact (iff_true_intro (Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt j.2)).symm).symm

private lemma sum_tnReconStep_eq_zero {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ) (μ : ℝ)
    (lam : Fin N → ℝ) : ∑ i, tnReconStep X μ lam i = 0 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hpos : 0 < N := Nat.pos_of_ne_zero hN
    let last : Fin N := ⟨N - 1, Nat.sub_lt hpos Nat.one_pos⟩
    have huniv : (Finset.univ : Finset (Fin N)) =
        insert last (Finset.univ.filter (· < last)) := fin_univ_eq_insert_last hpos
    have hnotmem : last ∉ Finset.univ.filter (· < last) := by simp
    have hpref := sum_tnReconStep_prefix X μ lam last
    have hbase : tnReconBase X μ lam = tnReconPrefix X μ lam ⟨0, hpos⟩ := by
      simp [tnReconBase_def, hpos]
    rw [hbase] at hpref
    rw [huniv, Finset.sum_insert hnotmem]
    have hlast_not : ¬ last.1 + 1 < N := by change ¬ (N - 1 + 1 < N); omega
    have hlast_step : tnReconStep X μ lam last =
        tnReconPrefix X μ lam ⟨0, hpos⟩ - tnReconPrefix X μ lam last := by
      simp [tnReconStep_def, hlast_not]
    rw [hlast_step, eq_sub_of_add_eq' hpref]
    abel

private lemma tnRecon_step_identity_of_norm {m n : ℕ}
    {Xi Pi Pnext : Matrix (Fin m) (Fin n) ℝ} {c k a b : ℝ} (hc : c ≠ 0)
    (hdiff_P : a • Pnext - b • Pi = c • Xi) (hdiff_s : a - b = c) (ha : a = k * c) :
    Xi = Pi + k • (Pnext - Pi) := by
  have hscaled : c • (Xi - Pi) = c • (k • (Pnext - Pi)) := by
    calc
      c • (Xi - Pi) = c • Xi - c • Pi := smul_sub ..
      _ = (a • Pnext - b • Pi) - (a - b) • Pi := by rw [hdiff_P, hdiff_s]
      _ = a • (Pnext - Pi) := by rw [sub_smul, smul_sub]; abel
      _ = c • (k • (Pnext - Pi)) := by rw [ha, mul_comm k c, mul_smul]
  exact eq_add_of_sub_eq' (smul_right_injective (Matrix (Fin m) (Fin n) ℝ) hc hscaled)

/-- The explicitly reconstructed `Q = tnReconBase`, `D = tnReconStep`, and `k = tnCoeff` satisfy
the $T_N$ coefficient bound `1 < k i`, the closing condition `∑ i, D i = 0`, the prefix identity
`P i = Q + ∑ j < i, D j`, and the equations `X i = Q + ∑ j < i, D j + k i • D i` for any `μ > 1`
and strictly positive `lam`. -/
theorem tnRecon_equations {m n N : ℕ} (X : Fin N → Matrix (Fin m) (Fin n) ℝ) {μ : ℝ}
    {lam : Fin N → ℝ} (hμ : 1 < μ) (hlam : ∀ j, 0 < lam j) :
    (∀ i, 1 < tnCoeff μ lam i) ∧
      (∑ i, tnReconStep X μ lam i = 0) ∧
      (∀ i, tnReconPrefix X μ lam i =
        tnReconBase X μ lam + ∑ j ∈ Finset.univ.filter (· < i), tnReconStep X μ lam j) ∧
      (∀ i, X i = tnReconBase X μ lam +
        (∑ j ∈ Finset.univ.filter (· < i), tnReconStep X μ lam j) +
        tnCoeff μ lam i • tnReconStep X μ lam i) := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  refine ⟨fun i ↦ one_lt_tnCoeff hμ hlam i, sum_tnReconStep_eq_zero X μ lam,
    fun i ↦ (sum_tnReconStep_prefix X μ lam i).symm, fun i ↦ ?_⟩
  rw [sum_tnReconStep_prefix X μ lam i]
  have hden : (μ - 1) * lam i ≠ 0 := mul_ne_zero (sub_pos.mpr hμ).ne' (hlam i).ne'
  have hxi_smul : ∀ r : Fin N,
      tnNormConst μ lam r • tnReconPrefix X μ lam r =
        ∑ j, (if j < r then μ * lam j else lam j) • X j := by
    intro r
    rw [tnReconPrefix_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, tnNormConst_mul_tnWeight hμ0 hlam r j]
  by_cases h : i.1 + 1 < N
  · have hstep : tnReconStep X μ lam i =
        tnReconPrefix X μ lam ⟨i.1 + 1, h⟩ - tnReconPrefix X μ lam i := by
      simp [tnReconStep_def, h]
    rw [hstep]
    have hdiff_P : tnNormConst μ lam ⟨i.1 + 1, h⟩ • tnReconPrefix X μ lam ⟨i.1 + 1, h⟩ -
        tnNormConst μ lam i • tnReconPrefix X μ lam i = ((μ - 1) * lam i) • X i := by
      rw [hxi_smul, hxi_smul, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · have hlt : i < ⟨i.1 + 1, h⟩ := by simp [Fin.lt_def]
        simp [hlt, sub_smul, sub_mul]
      · intro j _ hji
        have hiff : j < (⟨i.1 + 1, h⟩ : Fin N) ↔ j < i := by simp only [Fin.lt_def]; omega
        simp [hiff]
      · simp
    exact tnRecon_step_identity_of_norm hden hdiff_P (tnNormConst_succ_sub μ lam h)
      (tnNormConst_succ_eq_tnCoeff_mul hμ hlam h)
  · have h0 : 0 < N := Nat.zero_lt_of_lt i.2
    have hstep : tnReconStep X μ lam i =
        tnReconPrefix X μ lam ⟨0, h0⟩ - tnReconPrefix X μ lam i := by
      simp [tnReconStep_def, h]
    rw [hstep]
    have hdiff_P : (μ * tnNormConst μ lam ⟨0, h0⟩) • tnReconPrefix X μ lam ⟨0, h0⟩ -
        tnNormConst μ lam i • tnReconPrefix X μ lam i = ((μ - 1) * lam i) • X i := by
      rw [mul_smul, hxi_smul, hxi_smul, Finset.smul_sum, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single i]
      · have hnot0 : ¬ i < (⟨0, h0⟩ : Fin N) := by simp [Fin.lt_def]
        simp [hnot0, smul_smul, sub_smul, sub_mul]
      · intro j _ hji
        have hnot0 : ¬ j < (⟨0, h0⟩ : Fin N) := by simp [Fin.lt_def]
        have hlt : j < i := by
          simp only [Fin.lt_def]
          have hne : j.1 ≠ i.1 := fun heq ↦ hji (Fin.ext heq)
          omega
        simp [hnot0, hlt, smul_smul]
      · simp
    have hdiff_xi : μ * tnNormConst μ lam ⟨0, h0⟩ - tnNormConst μ lam i = (μ - 1) * lam i := by
      rw [tnNormConst_def, tnNormConst_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single i]
      · have hnot0 : ¬ i < (⟨0, h0⟩ : Fin N) := by simp [Fin.lt_def]
        simp [hnot0, sub_mul]
      · intro j _ hji
        have hnot0 : ¬ j < (⟨0, h0⟩ : Fin N) := by simp [Fin.lt_def]
        have hlt : j < i := by
          simp only [Fin.lt_def]
          have hne : j.1 ≠ i.1 := fun heq ↦ hji (Fin.ext heq)
          omega
        simp [hnot0, hlt]
      · simp
    exact tnRecon_step_identity_of_norm hden hdiff_P hdiff_xi
      (mul_tnNormConst_zero_eq_tnCoeff_mul hμ hlam h)

private lemma tnReconStep_weighted_minor_eq {m n N : ℕ} {X : Fin N → Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} {lam : Fin N → ℝ} (hμ : 1 < μ) (hlam : ∀ j, 0 < lam j)
    (hdet : ∀ Z : MinorIndex m n, tnDetMatrix X μ Z *ᵥ lam = 0) (Z : MinorIndex m n)
    (r : Fin N) :
    let k := tnCoeff μ lam
    let v : Fin N → ℝ := fun j ↦ k j * (k j - 1) * lam j * (tnReconStep X μ lam j).minorTwo Z
    (∑ j, if j < r then μ * v j else v j) + k r * ((μ - 1) * v r) = 0 := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  have hμ1 : 0 < μ - 1 := sub_pos.mpr hμ
  have heqs := tnRecon_equations X hμ hlam
  have hzero := (tnDetMatrix_mulVec_eq_zero_iff hμ0 hlam Z).mp (hdet Z)
  set D := tnReconStep X μ lam
  set k := tnCoeff μ lam
  set v : Fin N → ℝ := fun j ↦ k j * (k j - 1) * lam j * (D j).minorTwo Z
  have h1 := sum_tnWeight_mul_minorTwo_sub hμ hlam heqs.2.1 heqs.2.2.2 Z r
  rw [hzero r] at h1
  have h2 : tnNormConst μ lam r *
      ((∑ j, k j * (k j - 1) * tnWeight μ lam r j * (D j).minorTwo Z) +
        k r ^ 2 * (D r).minorTwo Z) = 0 := by rw [← h1, mul_zero]
  have hsumW : tnNormConst μ lam r *
      (∑ j, k j * (k j - 1) * tnWeight μ lam r j * (D j).minorTwo Z) =
      ∑ j, if j < r then μ * v j else v j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htw := tnNormConst_mul_tnWeight hμ0 hlam r j
    by_cases hjr : j < r
    · simp only [hjr, ↓reduceIte] at htw ⊢
      calc
        tnNormConst μ lam r * (k j * (k j - 1) * tnWeight μ lam r j * (D j).minorTwo Z)
            = k j * (k j - 1) * (tnNormConst μ lam r * tnWeight μ lam r j) *
                (D j).minorTwo Z := by ring
        _ = μ * v j := by rw [htw]; simp only [v]; ring
    · simp only [hjr, ↓reduceIte] at htw ⊢
      calc
        tnNormConst μ lam r * (k j * (k j - 1) * tnWeight μ lam r j * (D j).minorTwo Z)
            = k j * (k j - 1) * (tnNormConst μ lam r * tnWeight μ lam r j) *
                (D j).minorTwo Z := by ring
      _ = v j := by rw [htw]
  have hdiag : tnNormConst μ lam r * (k r ^ 2 * (D r).minorTwo Z) =
      k r * ((μ - 1) * v r) := by
    have hsub := tnCoeff_sub_one_eq hμ hlam r
    have hxi_eq : tnNormConst μ lam r = (k r - 1) * ((μ - 1) * lam r) := by
      have hden : (μ - 1) * lam r ≠ 0 := mul_ne_zero hμ1.ne' (hlam r).ne'
      exact ((eq_div_iff hden).mp hsub).symm
    rw [hxi_eq]; simp only [v]; ring
  rw [mul_add, hsumW, hdiag] at h2
  exact h2

/-- Every reconstructed increment `tnReconStep X μ lam i` has rank at most `1` whenever
`A_Z^μ *ᵥ lam = 0` for all `2 × 2` minor indices `Z`. -/
theorem tnReconStep_rank_le_one {m n N : ℕ} {X : Fin N → Matrix (Fin m) (Fin n) ℝ}
    {μ : ℝ} {lam : Fin N → ℝ} (hμ : 1 < μ) (hlam : ∀ j, 0 < lam j)
    (hdet : ∀ Z : MinorIndex m n, tnDetMatrix X μ Z *ᵥ lam = 0) (i : Fin N) :
    (tnReconStep X μ lam i).rank ≤ 1 := by
  rw [rank_le_one_iff_forall_minorTwo_eq_zero]
  intro Z
  set D := tnReconStep X μ lam
  set k := tnCoeff μ lam
  set v : Fin N → ℝ := fun j ↦ k j * (k j - 1) * lam j * (D j).minorTwo Z
  set W : Fin N → ℝ := fun r ↦ ∑ j, if j < r then μ * v j else v j
  -- Step 1: linear recurrence for `W` along `0 ≤ r < N` and cyclic wraparound at `N - 1`.
  have hW_eq : ∀ r : Fin N, W r + k r * ((μ - 1) * v r) = 0 :=
    fun r ↦ tnReconStep_weighted_minor_eq hμ hlam hdet Z r
  have hW_step : ∀ (r : Fin N) (hr : r.1 + 1 < N),
      W ⟨r.1 + 1, hr⟩ = ((k r - 1) / k r) * W r := by
    intro r hr
    have hkr : 0 < k r := zero_lt_one.trans (one_lt_tnCoeff hμ hlam r)
    have hdiff : W ⟨r.1 + 1, hr⟩ - W r = (μ - 1) * v r := by
      simp only [W, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single r]
      · have hlt : r < ⟨r.1 + 1, hr⟩ := by simp [Fin.lt_def]
        simp [hlt, sub_mul]
      · intro j _ hjr
        have hiff : j < (⟨r.1 + 1, hr⟩ : Fin N) ↔ j < r := by simp only [Fin.lt_def]; omega
        simp [hiff]
      · simp
    have hvr : (μ - 1) * v r = -(W r / k r) := by have := hW_eq r; field_simp [hkr.ne']; linarith
    rw [eq_add_of_sub_eq' hdiff, hvr]; field_simp [hkr.ne']; ring
  have hN : 0 < N := Nat.zero_lt_of_lt i.2
  have hW_prod : ∀ r : Fin N,
      W r = (∏ j ∈ Finset.univ.filter (· < r), ((k j - 1) / k j)) * W ⟨0, hN⟩ := by
    intro ⟨r, hr⟩
    induction r with
    | zero =>
      have hempty : Finset.univ.filter (· < (⟨0, hr⟩ : Fin N)) = ∅ := by ext j; simp [Fin.lt_def]
      simp [hempty]
    | succ r ih =>
      have hr' : r < N := Nat.lt_of_succ_lt hr
      have hnotmem : (⟨r, hr'⟩ : Fin N) ∉ Finset.univ.filter (· < (⟨r, hr'⟩ : Fin N)) := by simp
      rw [hW_step ⟨r, hr'⟩ hr, ih hr', fin_filter_lt_succ hr, Finset.prod_insert hnotmem,
        mul_assoc]
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hW_wrap : μ * W ⟨0, hN⟩ = ((k last - 1) / k last) * W last := by
    have hkl : 0 < k last := zero_lt_one.trans (one_lt_tnCoeff hμ hlam last)
    have hdiff : μ * W ⟨0, hN⟩ - W last = (μ - 1) * v last := by
      simp only [W, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single last]
      · have hnot0 : ¬ last < (⟨0, hN⟩ : Fin N) := by simp [Fin.lt_def]
        simp [hnot0, sub_mul]
      · intro j _ hjl
        have hnot0 : ¬ j < (⟨0, hN⟩ : Fin N) := by simp [Fin.lt_def]
        have hlt : j < last := by
          simp only [Fin.lt_def, last]
          have hne : j.1 ≠ N - 1 := fun heq ↦ hjl (Fin.ext heq)
          omega
        simp [hnot0, hlt]
      · simp
    have hvl : (μ - 1) * v last = -(W last / k last) := by
      have := hW_eq last; field_simp [hkl.ne']; linarith
    rw [eq_add_of_sub_eq' hdiff, hvl]; field_simp [hkl.ne']; ring
  -- Step 2: product contraction bound `∏ j, (k j - 1) / k j < 1 < μ` forces `W 0 = 0`.
  have hprod_lt_one : ∏ j : Fin N, ((k j - 1) / k j) < 1 := by
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin N)), (k j - 1) / k j ≤ 1 := by
      intro j _
      have hkj := one_lt_tnCoeff hμ hlam j
      rw [div_le_one (zero_lt_one.trans hkj)]; linarith
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 ≤ (k j - 1) / k j := by
      intro j _
      have hkj := one_lt_tnCoeff hμ hlam j
      exact div_nonneg (sub_nonneg.mpr hkj.le) (zero_lt_one.trans hkj).le
    have hlt0 : (k ⟨0, hN⟩ - 1) / k ⟨0, hN⟩ < 1 := by
      have hk0 := one_lt_tnCoeff hμ hlam ⟨0, hN⟩
      rw [div_lt_one (zero_lt_one.trans hk0)]; linarith
    calc
      ∏ j : Fin N, ((k j - 1) / k j)
          = ((k ⟨0, hN⟩ - 1) / k ⟨0, hN⟩) *
              ∏ j ∈ Finset.univ.erase ⟨0, hN⟩, ((k j - 1) / k j) :=
            (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ _)).symm
      _ ≤ ((k ⟨0, hN⟩ - 1) / k ⟨0, hN⟩) * 1 := by
            gcongr
            · exact hnonneg _ (Finset.mem_univ _)
            · exact Finset.prod_le_one₀ (fun j _ ↦ hnonneg j (Finset.mem_univ j))
                (fun j _ ↦ hle j (Finset.mem_univ j))
      _ < 1 := by simpa using hlt0
  have hprod_split : ((k last - 1) / k last) *
      (∏ j ∈ Finset.univ.filter (· < last), ((k j - 1) / k j)) =
      ∏ j : Fin N, ((k j - 1) / k j) := by
    let g : Fin N → ℝ := fun j ↦ (k j - 1) / k j
    change g last * ∏ j ∈ Finset.univ.filter (· < last), g j = ∏ j : Fin N, g j
    have huniv_l : (Finset.univ : Finset (Fin N)) =
        insert last (Finset.univ.filter (· < last)) := fin_univ_eq_insert_last hN
    rw [← Finset.prod_insert (by simp : last ∉ Finset.univ.filter (· < last)), ← huniv_l]
  have hW0_eq : μ * W ⟨0, hN⟩ = (∏ j : Fin N, ((k j - 1) / k j)) * W ⟨0, hN⟩ := by
    rw [hW_wrap, hW_prod last, ← mul_assoc, hprod_split]
  have hW0 : W ⟨0, hN⟩ = 0 := by
    have hdiff : (μ - ∏ j : Fin N, ((k j - 1) / k j)) * W ⟨0, hN⟩ = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (by linarith)
  -- Step 3: deduce `W i = 0`, hence `(D i).minorTwo Z = 0`.
  have hWi : W i = 0 := by rw [hW_prod i, hW0, mul_zero]
  have hvi := hW_eq i
  rw [hWi, zero_add] at hvi
  have hki := one_lt_tnCoeff hμ hlam i
  have hcoeff_ne : k i * ((μ - 1) * (k i * (k i - 1) * lam i)) ≠ 0 :=
    mul_ne_zero (zero_lt_one.trans hki).ne'
      (mul_ne_zero (sub_pos.mpr hμ).ne'
        (mul_ne_zero (mul_ne_zero (zero_lt_one.trans hki).ne' (sub_pos.mpr hki).ne')
          (hlam i).ne'))
  have hmul0 : k i * ((μ - 1) * (k i * (k i - 1) * lam i)) * (D i).minorTwo Z = 0 := by
    simpa only [v, mul_assoc] using hvi
  exact (mul_eq_zero.mp hmul0).resolve_left hcoeff_ne

private lemma exists_mu_lam_of_tnCoeff {N : ℕ} {k : Fin N → ℝ} (hk : ∀ i, 1 < k i) :
    ∃ (μ : ℝ) (lam : Fin N → ℝ), 1 < μ ∧ (∀ i, 0 < lam i) ∧ ∀ i, tnCoeff μ lam i = k i := by
  by_cases hN : N = 0
  · subst hN
    exact ⟨2, Fin.elim0, by norm_num, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · have hpos : 0 < N := Nat.pos_of_ne_zero hN
    let f : Fin N → ℝ := fun j ↦ k j / (k j - 1)
    have hf_gt_one : ∀ j, 1 < f j := by
      intro j
      have hkj := hk j
      rw [one_lt_div (sub_pos.mpr hkj)]; linarith
    let s : Fin N → ℝ := fun i ↦ ∏ j ∈ Finset.univ.filter (· ≤ i), f j
    let sPrev : Fin N → ℝ := fun i ↦ ∏ j ∈ Finset.univ.filter (· < i), f j
    have hsPrev_pos : ∀ i, 0 < sPrev i := fun i ↦
      Finset.prod_pos fun j _ ↦ zero_lt_one.trans (hf_gt_one j)
    have hs_eq : ∀ i, s i = f i * sPrev i := by
      intro i
      simp only [s, sPrev]
      have hsplit : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
        ext j; simp [le_iff_eq_or_lt]
      rw [hsplit, Finset.prod_insert (by simp)]
    let μ : ℝ := ∏ j : Fin N, f j
    have hμ : 1 < μ := by
      calc
        (1 : ℝ) < f ⟨0, hpos⟩ := hf_gt_one ⟨0, hpos⟩
        _ = f ⟨0, hpos⟩ * 1 := (mul_one _).symm
        _ ≤ f ⟨0, hpos⟩ * ∏ j ∈ Finset.univ.erase ⟨0, hpos⟩, f j := by
              gcongr
              · exact (zero_lt_one.trans (hf_gt_one _)).le
              · exact Finset.one_le_prod₀ fun j _ ↦ (hf_gt_one j).le
        _ = μ := Finset.mul_prod_erase Finset.univ f (Finset.mem_univ _)
    let lam : Fin N → ℝ := fun i ↦ (s i - sPrev i) / (μ - 1)
    have hlam_pos : ∀ i, 0 < lam i := by
      intro i
      refine div_pos ?_ (sub_pos.mpr hμ)
      rw [hs_eq i]
      nlinarith [hf_gt_one i, hsPrev_pos i]
    have hsum_pref : ∀ i : Fin N,
        ∑ j ∈ Finset.univ.filter (· ≤ i), (s j - sPrev j) = s i - 1 := by
      intro ⟨r, hr⟩
      induction r with
      | zero =>
        have hle0 : Finset.univ.filter (· ≤ (⟨0, hr⟩ : Fin N)) = {⟨0, hr⟩} := by
          ext j; simp [Fin.ext_iff, Fin.le_def]
        have hlt0 : Finset.univ.filter (· < (⟨0, hr⟩ : Fin N)) = ∅ := by ext j; simp [Fin.lt_def]
        simp [hle0, sPrev, hlt0]
      | succ r ih =>
        have hr' : r < N := Nat.lt_of_succ_lt hr
        have hsplit : Finset.univ.filter (· ≤ (⟨r + 1, hr⟩ : Fin N)) =
            insert ⟨r + 1, hr⟩ (Finset.univ.filter (· ≤ (⟨r, hr'⟩ : Fin N))) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, Fin.ext_iff]
          omega
        have hnotmem :
            (⟨r + 1, hr⟩ : Fin N) ∉ Finset.univ.filter (· ≤ (⟨r, hr'⟩ : Fin N)) := by simp
        have hprev_eq : sPrev ⟨r + 1, hr⟩ = s ⟨r, hr'⟩ := by
          simp only [sPrev, s, Fin.lt_def, Fin.le_def, Nat.lt_succ_iff]
        rw [hsplit, Finset.sum_insert hnotmem, ih hr', hprev_eq]; ring
    have hsum_all : ∑ j : Fin N, lam j = 1 := by
      let last : Fin N := ⟨N - 1, Nat.sub_lt hpos Nat.one_pos⟩
      have huniv : Finset.univ.filter (· ≤ last) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (Nat.le_sub_one_of_lt j.2)
      have hlast : s last = μ := by simp only [s, huniv, μ]
      calc
        ∑ j : Fin N, lam j = (∑ j ∈ Finset.univ.filter (· ≤ last), (s j - sPrev j)) / (μ - 1) := by
          simp only [lam, ← Finset.sum_div, huniv]
        _ = (μ - 1) / (μ - 1) := by rw [hsum_pref last, hlast]
        _ = 1 := div_self (sub_pos.mpr hμ).ne'
    refine ⟨μ, lam, hμ, hlam_pos, fun i ↦ ?_⟩
    rw [tnCoeff_def]
    have hnum : ∑ j, (if j ≤ i then μ * lam j else lam j) = s i := by
      have hdecomp : ∑ j, (if j ≤ i then μ * lam j else lam j) =
          (μ - 1) * (∑ j ∈ Finset.univ.filter (· ≤ i), lam j) + ∑ j, lam j := by
        rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j ≤ i <;> simp only [hj, ↓reduceIte] <;> ring
      rw [hdecomp, hsum_all]
      have hpref_lam : (μ - 1) * (∑ j ∈ Finset.univ.filter (· ≤ i), lam j) = s i - 1 := by
        simp only [lam, ← Finset.sum_div, hsum_pref i]
        exact mul_div_cancel₀ _ (sub_pos.mpr hμ).ne'
      linarith
    have hden : (μ - 1) * lam i = s i - sPrev i := mul_div_cancel₀ _ (sub_pos.mpr hμ).ne'
    rw [hnum, hden, hs_eq i]
    have hki1 : k i - 1 ≠ 0 := (sub_pos.mpr (hk i)).ne'
    have hsp : sPrev i ≠ 0 := (hsPrev_pos i).ne'
    simp only [f]; field_simp [hki1, hsp]; ring

/-- **Minor characterization of $T_N$ configurations** (Székelyhidi 2005; De Lellis–De
Philippis–Kirchheim–Tione 2021): an ordered $N$-tuple `X : Fin N → Matrix (Fin m) (Fin n) ℝ`
induces a $T_N$ configuration if and only if `X` is injective and there exist `μ > 1` and a
strictly positive vector `lam : Fin N → ℝ` such that `tnDetMatrix X μ Z *ᵥ lam = 0` for every
ordered $2 \times 2$ minor index `Z`. -/
theorem isTNConfig_iff_exists_tnDetMatrix_mulVec_eq_zero {m n N : ℕ}
    (X : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    IsTNConfig X ↔
      Function.Injective X ∧
        ∃ (μ : ℝ) (lam : Fin N → ℝ),
          1 < μ ∧ (∀ i, 0 < lam i) ∧ ∀ Z : MinorIndex m n, tnDetMatrix X μ Z *ᵥ lam = 0 := by
  rw [isTNConfig_def]
  constructor
  · rintro ⟨hinj, Q, D, k, hk, hrank, hsum, hX⟩
    obtain ⟨μ, lam, hμ, hlam, hk_eq⟩ := exists_mu_lam_of_tnCoeff hk
    refine ⟨hinj, μ, lam, hμ, hlam, fun Z ↦ ?_⟩
    rw [tnDetMatrix_mulVec_eq_zero_iff (zero_lt_one.trans hμ) hlam Z]
    intro i
    have hX' : ∀ j, X j = Q + (∑ a ∈ Finset.univ.filter (· < j), D a) + tnCoeff μ lam j • D j :=
      fun j ↦ by rw [hk_eq j]; exact hX j
    rw [sum_tnWeight_mul_minorTwo_sub hμ hlam hsum hX' Z i]
    have hD0 : ∀ j, (D j).minorTwo Z = 0 := fun j ↦
      (rank_le_one_iff_forall_minorTwo_eq_zero (D j)).mp (hrank j) Z
    simp [hD0]
  · rintro ⟨hinj, μ, lam, hμ, hlam, hdet⟩
    have heqs := tnRecon_equations X hμ hlam
    exact ⟨hinj, tnReconBase X μ lam, tnReconStep X μ lam, tnCoeff μ lam,
      heqs.1, fun i ↦ tnReconStep_rank_le_one hμ hlam hdet i, heqs.2.1, heqs.2.2.2⟩

end Characterization

section Witnesses

/-- An explicit Tartar-type $T_4$ configuration in `Matrix (Fin 2) (Fin 2) ℝ`:
`diag(2, 0), diag(1, 2), diag(-1, 1), diag(0, -1)`. -/
def tartarT4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => _root_.Matrix.diagonal ![2, 0]
  | 1 => _root_.Matrix.diagonal ![1, 2]
  | 2 => _root_.Matrix.diagonal ![-1, 1]
  | 3 => _root_.Matrix.diagonal ![0, -1]

@[simp]
theorem tartarT4_zero : tartarT4 0 = _root_.Matrix.diagonal ![2, 0] := by rfl

@[simp]
theorem tartarT4_one : tartarT4 1 = _root_.Matrix.diagonal ![1, 2] := by rfl

@[simp]
theorem tartarT4_two : tartarT4 2 = _root_.Matrix.diagonal ![-1, 1] := by rfl

@[simp]
theorem tartarT4_three : tartarT4 3 = _root_.Matrix.diagonal ![0, -1] := by rfl

private lemma orderEmb_fin_two_eq (e : Fin 2 ↪o Fin 2) (a : Fin 2) : e a = a := by
  have h01 : (e 0).1 < (e 1).1 := e.strictMono (show (0 : Fin 2) < 1 by decide)
  fin_cases a
  · exact Fin.ext (by change (e 0).1 = 0; omega)
  · exact Fin.ext (by change (e 1).1 = 1; omega)

/-- `tartarT4` is a genuine $T_4$ configuration in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isTNConfig_tartarT4 : IsTNConfig tartarT4 := by
  rw [isTNConfig_def]
  let D : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
    | 0 => _root_.Matrix.diagonal ![1, 0] | 1 => _root_.Matrix.diagonal ![0, 1]
    | 2 => _root_.Matrix.diagonal ![-1, 0] | 3 => _root_.Matrix.diagonal ![0, -1]
  refine ⟨?_, 0, D, fun _ ↦ 2, fun _ ↦ by norm_num, ?_, ?_, ?_⟩
  · intro i j hij
    have h00 := congr_fun (congr_fun hij 0) 0
    have h11 := congr_fun (congr_fun hij 1) 1
    fin_cases i <;> fin_cases j <;> simp_all [tartarT4]
  · intro i; rw [rank_le_one_iff_forall_minorTwo_eq_zero]
    intro Z; rw [minorTwo_def, det_fin_two]
    fin_cases i <;> simp [D, submatrixTwo_apply, orderEmb_fin_two_eq Z.1, orderEmb_fin_two_eq Z.2]
  · ext a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four, D]
  · intro i
    ext a b
    simp only [Fin.sum_univ_four, Finset.sum_filter, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply]
    fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [tartarT4, D]

/-- Negative witness: `{I, -I}` in `Matrix (Fin 2) (Fin 2) ℝ` is not a $T_2$ configuration, since
`det(I - (-I)) = 4 ≠ 0` forces `A_Z^μ *ᵥ λ` to have positive entries for `μ > 1`, `λ > 0`. -/
theorem not_isTNConfig_two_id_neg_id :
    ¬ IsTNConfig (fun i : Fin 2 ↦ if i = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else -1) := by
  intro h
  obtain ⟨_, μ, lam, _, hlam, hdet⟩ := (isTNConfig_iff_exists_tnDetMatrix_mulVec_eq_zero _).mp h
  let Z : MinorIndex 2 2 := (RelEmbedding.refl (· ≤ ·), RelEmbedding.refl (· ≤ ·))
  have h0 := congr_fun (hdet Z) 0
  simp only [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply,
    tnDetMatrix_apply] at h0
  have hminor : ((-1 : Matrix (Fin 2) (Fin 2) ℝ) - 1).minorTwo Z = 4 := by
    rw [minorTwo_def, det_fin_two]
    simp only [submatrixTwo_apply, Z, RelEmbedding.refl_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.one_apply_eq, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
      Matrix.one_apply_ne, sub_zero, one_ne_zero]
    norm_num
  have hpos : (0 : ℝ) < 4 * lam 1 := by linarith [hlam 1]
  simp only [show ¬ (0 : Fin 2) < 0 from lt_irrefl _, ↓reduceIte,
    show ¬ (1 : Fin 2) < 0 by decide, show (0 : Fin 2) < 1 by decide, zero_mul, zero_add,
    show (1 : Fin 2) ≠ 0 by decide, hminor] at h0
  linarith

end Witnesses

end PaperLib.Matrix
