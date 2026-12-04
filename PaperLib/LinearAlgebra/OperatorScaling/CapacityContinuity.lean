/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.OperatorScaling.BlowupCapacity
public import PaperLib.LinearAlgebra.OperatorScaling.ScalingStability

/-!
# Quantitative Iteration Bounds and Continuity of Operator Capacity

Quantitative convergence of Sinkhorn--Gurvits operator scaling and polynomial-exponent continuity
of operator capacity on $M_n(\mathbb{C})$:
- `exists_iterNormalizeKraus_dsDist_le`: whenever `operatorCapacity (rightNormalizeKraus A) ≥
  exp(- L_cap)` and `6 * L_cap < t * η` (`η ≤ 1`), some iterate `1 ≤ j ≤ t` satisfies
  `dsDist (iterNormalizeKraus j A) ≤ η`.
- `HasKrausSpectralEnvelope.scalingMatrixExt_inv_bounds`: eigenvalue and spectral-norm bounds
  `[(α ^ t)⁻¹, α ^ t]` on `(scalingMatrixExt A j)⁻¹` for `1 ≤ j ≤ t`.
- `approxFixedPt_perturb_ratio_bounds`: quantitative perturbation transfer of approximate fixed
  points `IsApproxFixedPt` and capacity ratio `1 ± 8 n^2 √η`.
- `operatorCapacity_continuity_of_cap_ge`: parametric quantitative capacity continuity under a
  positive lower bound on `operatorCapacity (rightNormalizeKraus A)`, governed by
  `operatorContinuityParam`.

## Main declarations

- `exists_iterNormalizeKraus_dsDist_le`, `HasKrausSpectralEnvelope.scalingMatrixExt_inv_bounds`,
  `approxFixedPt_perturb_ratio_bounds`, `operatorCapacity_continuity_of_cap_ge`.
-/

@[expose] public section

open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

section IterationConvergenceAndContinuity

/-- **Quantitative Sinkhorn--Gurvits Convergence**: if `T_A(I), T_A^*(I) \succ 0`,
`exp(-L_cap) ≤ operatorCapacity (rightNormalizeKraus A)`, `η ≤ 1`, and `6 * L_cap < t * η`, then
there exists `1 ≤ j ≤ t` with `dsDist (iterNormalizeKraus j A) ≤ η`. -/
theorem exists_iterNormalizeKraus_dsDist_le {ι n : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty n]
    {A : ι → Matrix n n ℂ}
    (h1 : (krausApply A 1).PosDef) (h2 : (krausApply (dualKraus A) 1).PosDef)
    {L_cap η : ℝ}
    (hcap1 : Real.exp (-L_cap) ≤ operatorCapacity (rightNormalizeKraus A))
    (hη_le1 : η ≤ 1)
    {t : ℕ} (ht : 6 * L_cap < (t : ℝ) * η) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ t ∧ dsDist (iterNormalizeKraus j A) ≤ η := by
  by_contra hnone
  push Not at hnone
  have hprog : ∀ k ≤ t,
      Real.exp ((k : ℝ) * (η / 6)) * operatorCapacity (iterNormalizeKraus 1 A) ≤
        operatorCapacity (iterNormalizeKraus (k + 1) A) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ t := Nat.le_of_succ_le hk
      have hprev := ih hk_le
      have hgt : η < dsDist (iterNormalizeKraus (k + 1) A) :=
        hnone (k + 1) (Nat.succ_pos k) hk
      have hmin : η / 6 ≤ min (dsDist (iterNormalizeKraus (k + 1) A)) 1 / 6 := by
        have hm : η ≤ min (dsDist (iterNormalizeKraus (k + 1) A)) 1 := le_min hgt.le hη_le1
        linarith
      have hexp_le : Real.exp (η / 6) ≤
          Real.exp (min (dsDist (iterNormalizeKraus (k + 1) A)) 1 / 6) :=
        Real.exp_le_exp.mpr hmin
      have hstep : Real.exp (η / 6) * operatorCapacity (iterNormalizeKraus (k + 1) A) ≤
          operatorCapacity (iterNormalizeKraus (k + 2) A) := by
        obtain ⟨hk1_pd, hk2_pd, _⟩ := posDef_iterNormalizeKraus h1 h2 (k + 1)
        by_cases hpar : k % 2 = 0
        · have hnpar : ¬ (k + 1) % 2 = 0 := by omega
          have htp : IsTracePreservingKraus (iterNormalizeKraus (k + 1) A) := by
            rw [iterNormalizeKraus_def]; dsimp only []; simp only [hpar, ↓reduceIte]
            exact isTracePreservingKraus_rightNormalize (posDef_iterNormalizeKraus h1 h2 k).2.1
          have hnext : iterNormalizeKraus (k + 2) A =
              leftNormalizeKraus (iterNormalizeKraus (k + 1) A) := by
            change iterNormalizeKraus ((k + 1) + 1) A = _
            rw [iterNormalizeKraus_def]; dsimp only []; simp [hnpar]
          rw [hnext]
          exact (mul_le_mul_of_nonneg_right hexp_le
            (operatorCapacity_nonneg _)).trans (operatorCapacity_progress_leftNormalize htp hk1_pd)
        · have hpar1 : (k + 1) % 2 = 0 := by omega
          have hun : IsUnitalKraus (iterNormalizeKraus (k + 1) A) := by
            rw [iterNormalizeKraus_def]; dsimp only []; simp only [hpar, ↓reduceIte]
            exact isUnitalKraus_leftNormalize (posDef_iterNormalizeKraus h1 h2 k).1
          have hnext : iterNormalizeKraus (k + 2) A =
              rightNormalizeKraus (iterNormalizeKraus (k + 1) A) := by
            change iterNormalizeKraus ((k + 1) + 1) A = _
            rw [iterNormalizeKraus_def]; dsimp only []; simp [hpar1]
          rw [hnext]
          exact (mul_le_mul_of_nonneg_right hexp_le
            (operatorCapacity_nonneg _)).trans
            (operatorCapacity_progress_rightNormalize hun hk2_pd)
      calc Real.exp (((k + 1 : ℕ) : ℝ) * (η / 6)) * operatorCapacity (iterNormalizeKraus 1 A)
          = Real.exp (η / 6) *
              (Real.exp ((k : ℝ) * (η / 6)) * operatorCapacity (iterNormalizeKraus 1 A)) := by
                push_cast; rw [add_mul, one_mul, add_comm, Real.exp_add, mul_assoc]
        _ ≤ Real.exp (η / 6) * operatorCapacity (iterNormalizeKraus (k + 1) A) :=
              mul_le_mul_of_nonneg_left hprev (Real.exp_pos _).le
        _ ≤ operatorCapacity (iterNormalizeKraus (k + 2) A) := hstep
  have h1_eq : iterNormalizeKraus 1 A = rightNormalizeKraus A := by
    rw [iterNormalizeKraus_def]; dsimp only []; rfl
  have hcap_t1_le1 : operatorCapacity (iterNormalizeKraus (t + 1) A) ≤ 1 := by
    apply operatorCapacity_le_one_of_isTracePreserving_or_isUnital
    by_cases hpar : t % 2 = 0
    · left
      rw [iterNormalizeKraus_def]; dsimp only []; simp only [hpar, ↓reduceIte]
      exact isTracePreservingKraus_rightNormalize (posDef_iterNormalizeKraus h1 h2 t).2.1
    · right
      rw [iterNormalizeKraus_def]; dsimp only []; simp only [hpar, ↓reduceIte]
      exact isUnitalKraus_leftNormalize (posDef_iterNormalizeKraus h1 h2 t).1
  have hchain : Real.exp ((t : ℝ) * (η / 6) - L_cap) ≤ 1 := by
    calc Real.exp ((t : ℝ) * (η / 6) - L_cap)
        = Real.exp ((t : ℝ) * (η / 6)) * Real.exp (-L_cap) := by
            rw [sub_eq_add_neg, Real.exp_add]
      _ ≤ Real.exp ((t : ℝ) * (η / 6)) * operatorCapacity (iterNormalizeKraus 1 A) := by
            rw [h1_eq]
            exact mul_le_mul_of_nonneg_left hcap1 (Real.exp_pos _).le
      _ ≤ operatorCapacity (iterNormalizeKraus (t + 1) A) := hprog t le_rfl
      _ ≤ 1 := hcap_t1_le1
  rw [← Real.exp_zero, Real.exp_le_exp] at hchain
  linarith

/-- Spectral-norm and minimum-eigenvalue bounds on `(scalingMatrixExt A j)⁻¹` for `1 ≤ j ≤ t`. -/
theorem HasKrausSpectralEnvelope.scalingMatrixExt_inv_bounds {ι n : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty n]
    {A : ι → Matrix n n ℂ} {α : ℝ} (henv : HasKrausSpectralEnvelope A α)
    {j t : ℕ} (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    ∃ hC : ((scalingMatrixExt A j)⁻¹).PosDef,
      (α ^ t)⁻¹ ≤ hC.isHermitian.minEigenvalue ∧
        ‖(scalingMatrixExt A j)⁻¹‖ ≤ α ^ t := by
  have hα_ge1 : 1 ≤ α := (hasKrausSpectralEnvelope_def A α).mp henv |>.1
  have hαt_ge1 : 1 ≤ α ^ t := one_le_pow₀ hα_ge1
  match j, hj1 with
  | 1, _ =>
    have hext1 : (scalingMatrixExt A 1)⁻¹ = 1 := by
      rw [scalingMatrixExt_def]; dsimp only []; exact inv_one
    rw [hext1]
    have h1_pd : (1 : Matrix n n ℂ).PosDef := PosDef.one
    refine ⟨h1_pd, ?_, ?_⟩
    · have hmin1 : 1 ≤ h1_pd.isHermitian.minEigenvalue := by
        rw [← posSemidef_sub_smul_one_iff_le_minEigenvalue h1_pd.isHermitian]
        have hsub0 : (1 : Matrix n n ℂ) - ((1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) = 0 := by simp
        rw [hsub0]
        exact PosSemidef.zero
      exact (inv_le_one_of_one_le₀ hαt_ge1).trans hmin1
    · exact l2_opNorm_one_le_spectral_norm.trans hαt_ge1
  | r + 2, _ =>
    have hr1_le : r + 1 ≤ t := by omega
    have hext : scalingMatrixExt A (r + 2) = scalingMatrixSeq A r := by
      rw [scalingMatrixExt_def]
    rw [hext]
    obtain ⟨hS, hS_min, hS_max, _⟩ := henv.scalingMatrixSeq_bounds r
    have hpow_le : α ^ (r + 1) ≤ α ^ t := pow_le_pow_right₀ hα_ge1 hr1_le
    have hC : ((scalingMatrixSeq A r)⁻¹).PosDef := posDef_inv_iff.mpr hS
    refine ⟨hC, ?_, ?_⟩
    · rw [hS.minEigenvalue_inv]
      have hmax_pos : 0 < hS.isHermitian.maxEigenvalue :=
        lt_of_lt_of_le hS.minEigenvalue_pos (hS.isHermitian.minEigenvalue_le_eigenvalues
          (Classical.arbitrary n) |>.trans (hS.isHermitian.eigenvalues_le_maxEigenvalue _))
      exact inv_anti₀ hmax_pos (hS_max.trans hpow_le)
    · rw [hS.l2_opNorm_inv]
      have hinv_pos : 0 < (α ^ (r + 1))⁻¹ := by positivity
      calc (hS.isHermitian.minEigenvalue)⁻¹ ≤ ((α ^ (r + 1))⁻¹)⁻¹ :=
            inv_anti₀ hinv_pos hS_min
        _ = α ^ (r + 1) := inv_inv _
        _ ≤ α ^ t := hpow_le

private lemma bernoulli_sub {u : ℝ} (hu1 : u ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    have hku2 : 0 ≤ (k : ℝ) * u ^ 2 := by positivity
    have hid : (1 - (k : ℝ) * u) * (1 - u) = 1 - ((k : ℝ) + 1) * u + (k : ℝ) * u ^ 2 := by ring
    calc 1 - ((k : ℝ) + 1) * u
        ≤ (1 - (k : ℝ) * u) * (1 - u) := by rw [hid]; linarith
      _ ≤ (1 - u) ^ k * (1 - u) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 - u) ^ (k + 1) := (pow_succ _ _).symm

private lemma capacity_ratio_algebra {m : ℕ} (hm_pos : 0 < m)
    {capA capB rA rB η : ℝ}
    (hrB_pos : 0 < rB) (hη_pos : 0 < η)
    (hη_small : 32 * (m : ℝ) ^ 3 * η ≤ 1)
    (hA_lo : (1 - Real.sqrt ((m : ℝ) * η)) ^ m * rA ≤ capA)
    (hA_hi : capA ≤ rA)
    (hB_lo : (1 - Real.sqrt ((m : ℝ) * (2 * η))) ^ m * rB ≤ capB)
    (hB_hi : capB ≤ rB)
    (hr_lo : (1 - η) ^ m ≤ rA / rB)
    (hr_hi : rA / rB ≤ (1 + η) ^ m) :
    0 < capB ∧
      1 - 8 * (m : ℝ) ^ 2 * Real.sqrt η ≤ capA / capB ∧
      capA / capB ≤ 1 + 8 * (m : ℝ) ^ 2 * Real.sqrt η := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
  have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
  have hη_le : η ≤ 1 / 32 := by
    have h1 : 32 * 1 * η ≤ 32 * (m : ℝ) ^ 3 * η :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm3 (by norm_num)) hη_pos.le
    linarith
  obtain ⟨u, hu_eq⟩ : ∃ x : ℝ, x = Real.sqrt ((m : ℝ) * (2 * η)) := ⟨_, rfl⟩
  have hu_nn : 0 ≤ u := hu_eq ▸ Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = (m : ℝ) * (2 * η) := by rw [hu_eq, Real.sq_sqrt (by positivity)]
  have hmu_le : (m : ℝ) * u ≤ 1 / 4 := by
    have hsq : ((m : ℝ) * u) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      calc ((m : ℝ) * u) ^ 2 = (m : ℝ) ^ 2 * u ^ 2 := mul_pow _ _ 2
        _ = 2 * (m : ℝ) ^ 3 * η := by rw [hu_sq]; ring
        _ ≤ 1 / 16 := by linarith
        _ = (1 / 4 : ℝ) ^ 2 := by norm_num
    exact (abs_le_of_sq_le_sq' hsq (by norm_num : (0 : ℝ) ≤ 1 / 4)).2
  have hu_le : u ≤ 1 / 4 := by
    have h1 : 1 * u ≤ (m : ℝ) * u := mul_le_mul_of_nonneg_right hm1 hu_nn
    linarith
  have hη_le_u : η ≤ u := by
    have hm_le3 : (m : ℝ) ≤ (m : ℝ) ^ 3 :=
      (pow_one (m : ℝ)).symm.trans_le (pow_le_pow_right₀ hm1 (by norm_num))
    have h2mη_le1 : (m : ℝ) * (2 * η) ≤ 1 := by
      have h1 : 2 * (m : ℝ) * η ≤ 32 * (m : ℝ) ^ 3 * η := by
        calc 2 * (m : ℝ) * η ≤ 32 * (m : ℝ) * η :=
              mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
          _ ≤ 32 * (m : ℝ) ^ 3 * η :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le3 (by norm_num)) hη_pos.le
      linarith
    have hη_le_2mη : η ≤ (m : ℝ) * (2 * η) := by
      have h1 : 1 * η ≤ (m : ℝ) * η := mul_le_mul_of_nonneg_right hm1 hη_pos.le
      linarith
    have hsq : η ^ 2 ≤ u ^ 2 := by
      rw [hu_sq]
      calc η ^ 2 ≤ ((m : ℝ) * (2 * η)) ^ 2 := pow_le_pow_left₀ hη_pos.le hη_le_2mη 2
        _ = ((m : ℝ) * (2 * η)) * ((m : ℝ) * (2 * η)) := sq _
        _ ≤ ((m : ℝ) * (2 * η)) * 1 := mul_le_mul_of_nonneg_left h2mη_le1 (by positivity)
        _ = (m : ℝ) * (2 * η) := mul_one _
    exact (abs_le_of_sq_le_sq' hsq hu_nn).2
  have hu1_le_u : Real.sqrt ((m : ℝ) * η) ≤ u := by
    rw [hu_eq]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith : η ≤ 2 * η) (by positivity))
  have hbern2 : 1 - ((2 * m : ℕ) : ℝ) * u ≤ (1 - u) ^ (2 * m) :=
    bernoulli_sub (by linarith) (2 * m)
  have hbern2' : 1 - 2 * ((m : ℝ) * u) ≤ (1 - u) ^ (2 * m) := by push_cast at hbern2; linarith
  have hbern1 : 1 - (m : ℝ) * u ≤ (1 - u) ^ m := bernoulli_sub (by linarith) m
  have hpow_pos : 0 < (1 - u) ^ m := lt_of_lt_of_le (by linarith) hbern1
  have hB_lo_u : (1 - u) ^ m * rB ≤ capB := hu_eq ▸ hB_lo
  have hcapB_pos : 0 < capB := lt_of_lt_of_le (mul_pos hpow_pos hrB_pos) hB_lo_u
  have hrA_nn : 0 ≤ rA := by
    have h1 : 0 ≤ (1 - η) ^ m * rB :=
      mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - η) m) hrB_pos.le
    have h2 := mul_le_mul_of_nonneg_right hr_lo hrB_pos.le
    rw [div_mul_cancel₀ _ hrB_pos.ne'] at h2
    exact h1.trans h2
  have hm_mul : (m : ℝ) * u ≤ 2 * (m : ℝ) ^ 2 * Real.sqrt η := by
    have hu_le_2m : u ≤ 2 * (m : ℝ) * Real.sqrt η := by
      have hsq : u ^ 2 ≤ (2 * (m : ℝ) * Real.sqrt η) ^ 2 := by
        rw [hu_sq, mul_pow, mul_pow, Real.sq_sqrt hη_pos.le]
        have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 :=
          (pow_one (m : ℝ)).symm.trans_le (pow_le_pow_right₀ hm1 (by norm_num))
        calc (m : ℝ) * (2 * η) = 2 * (m : ℝ) * η := by ring
          _ ≤ 4 * (m : ℝ) * η := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
          _ ≤ 4 * (m : ℝ) ^ 2 * η :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_sq (by norm_num)) hη_pos.le
          _ = 2 ^ 2 * (m : ℝ) ^ 2 * η := by norm_num
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    calc (m : ℝ) * u ≤ (m : ℝ) * (2 * (m : ℝ) * Real.sqrt η) :=
          mul_le_mul_of_nonneg_left hu_le_2m (by positivity)
      _ = 2 * (m : ℝ) ^ 2 * Real.sqrt η := by ring
  refine ⟨hcapB_pos, ?_, ?_⟩
  · have h1 : (1 - u) ^ m * (1 - u) ^ m ≤ (1 - Real.sqrt ((m : ℝ) * η)) ^ m * (rA / rB) :=
      mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ 1 - u) (by linarith) m)
        ((pow_le_pow_left₀ (by linarith : 0 ≤ 1 - u) (by linarith) m).trans hr_lo)
        (pow_nonneg (by linarith : 0 ≤ 1 - u) m)
        (pow_nonneg (by linarith : 0 ≤ 1 - Real.sqrt ((m : ℝ) * η)) m)
    have hcapA_nn : 0 ≤ capA :=
      (mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - Real.sqrt ((m : ℝ) * η)) m) hrA_nn).trans
        hA_lo
    have h2 : (1 - Real.sqrt ((m : ℝ) * η)) ^ m * (rA / rB) ≤ capA / capB := by
      calc (1 - Real.sqrt ((m : ℝ) * η)) ^ m * (rA / rB)
          = ((1 - Real.sqrt ((m : ℝ) * η)) ^ m * rA) / rB := by ring
        _ ≤ capA / rB := div_le_div_of_nonneg_right hA_lo hrB_pos.le
        _ ≤ capA / capB := div_le_div_of_nonneg_left hcapA_nn hcapB_pos hB_hi
    have h12 := h1.trans h2
    rw [← pow_add, ← two_mul] at h12
    have hnn_term : 0 ≤ (m : ℝ) ^ 2 * Real.sqrt η := by positivity
    linarith
  · have h1pu : 1 + η ≤ (1 - u)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith : 0 < 1 - u)]
      have hprod : (1 + η) * (1 - u) = 1 - (u - η) - η * u := by ring
      rw [hprod]
      linarith [mul_nonneg hη_pos.le hu_nn]
    have hpow_hi : (1 + η) ^ m ≤ ((1 - u) ^ m)⁻¹ :=
      (pow_le_pow_left₀ (by positivity) h1pu m).trans_eq (inv_pow (1 - u) m)
    have hdiv_hi : capA / capB ≤ ((1 - u) ^ (2 * m))⁻¹ := by
      calc capA / capB ≤ rA / capB := div_le_div_of_nonneg_right hA_hi hcapB_pos.le
        _ ≤ rA / ((1 - u) ^ m * rB) :=
            div_le_div_of_nonneg_left hrA_nn (mul_pos hpow_pos hrB_pos) hB_lo_u
        _ = (rA / rB) / (1 - u) ^ m := by ring
        _ ≤ ((1 - u) ^ m)⁻¹ / (1 - u) ^ m :=
            div_le_div_of_nonneg_right (hr_hi.trans hpow_hi) hpow_pos.le
        _ = ((1 - u) ^ (2 * m))⁻¹ := by rw [div_eq_mul_inv, ← mul_inv, ← pow_add, ← two_mul]
    have h1mz_pos : 0 < 1 - 2 * ((m : ℝ) * u) := by linarith
    have hinv_le : ((1 - u) ^ (2 * m))⁻¹ ≤ 1 + 4 * ((m : ℝ) * u) := by
      calc ((1 - u) ^ (2 * m))⁻¹ ≤ (1 - 2 * ((m : ℝ) * u))⁻¹ := inv_anti₀ h1mz_pos hbern2'
        _ ≤ 1 + 4 * ((m : ℝ) * u) := by
            rw [← one_div, div_le_iff₀ h1mz_pos]
            have hid : (1 + 4 * ((m : ℝ) * u)) * (1 - 2 * ((m : ℝ) * u)) =
                1 + 2 * ((m : ℝ) * u) * (1 - 4 * ((m : ℝ) * u)) := by ring
            rw [hid]
            have hnn : 0 ≤ 2 * ((m : ℝ) * u) * (1 - 4 * ((m : ℝ) * u)) :=
              mul_nonneg (by positivity) (by linarith)
            linarith
    linarith

private lemma posDef_inv_sub_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    {Q_A Q_B : Matrix n n ℂ} {bA bB : ℝ}
    (hQA_pd : Q_A.PosDef) (hQB_pd : Q_B.PosDef)
    (hQA_inv : ‖Q_A⁻¹‖ ≤ bA) (hQB_inv : ‖Q_B⁻¹‖ ≤ bB) :
    ‖Q_A⁻¹ - Q_B⁻¹‖ ≤ bA * bB * ‖Q_A - Q_B‖ := by
  have hQA_unit : IsUnit Q_A.det :=
    isUnit_iff_ne_zero.mpr (hQA_pd.posSemidef.posDef_iff_det_ne_zero.mp hQA_pd)
  have hQB_unit : IsUnit Q_B.det :=
    isUnit_iff_ne_zero.mpr (hQB_pd.posSemidef.posDef_iff_det_ne_zero.mp hQB_pd)
  have hinv_diff : Q_A⁻¹ - Q_B⁻¹ = Q_A⁻¹ * (Q_B - Q_A) * Q_B⁻¹ := by
    calc Q_A⁻¹ - Q_B⁻¹
        = Q_A⁻¹ * (Q_B * Q_B⁻¹) - (Q_A⁻¹ * Q_A) * Q_B⁻¹ := by
            rw [mul_nonsing_inv _ hQB_unit, nonsing_inv_mul _ hQA_unit, Matrix.mul_one,
              Matrix.one_mul]
      _ = Q_A⁻¹ * (Q_B - Q_A) * Q_B⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hinv_diff]
  calc ‖Q_A⁻¹ * (Q_B - Q_A) * Q_B⁻¹‖
      ≤ (‖Q_A⁻¹‖ * ‖Q_B - Q_A‖) * ‖Q_B⁻¹‖ :=
        (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (bA * ‖Q_A - Q_B‖) * bB := by
        rw [norm_sub_rev Q_B Q_A]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hQA_inv (norm_nonneg _))
          hQB_inv (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hQA_inv) (norm_nonneg _))
    _ = bA * bB * ‖Q_A - Q_B‖ := by ring

private lemma isApproxFixedPt_perturb_two_mul {ι n : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty ι] [Nonempty n]
    {A' B' : ι → Matrix n n ℂ} {α K_norm R_C η δ : ℝ} {C : Matrix n n ℂ}
    (henv : HasKrausSpectralEnvelope A' α)
    (hK1 : 1 ≤ K_norm) (hAd' : ∀ i, ‖dualKraus A' i‖ ≤ K_norm)
    (hR1 : 1 ≤ R_C) (hC : C.PosDef) (hC_norm : ‖C‖ ≤ R_C)
    (hQA_pd : (krausApply A' C).PosDef) (hQB_pd : (krausApply B' C).PosDef)
    (hQA_inv_norm : ‖(krausApply A' C)⁻¹‖ ≤ α * R_C)
    (hQB_inv_norm : ‖(krausApply B' C)⁻¹‖ ≤ 2 * α * R_C)
    (hΔQ : ‖krausApply A' C - krausApply B' C‖ ≤
      (Fintype.card ι : ℝ) * (3 * K_norm) * R_C * δ)
    (hη_le1 : η ≤ 1) (hfix : IsApproxFixedPt A' η C)
    (hδ_nn : 0 ≤ δ) (hAB : ∀ i, ‖A' i - B' i‖ ≤ δ)
    (hδ_le : 256 * ((Fintype.card ι : ℝ) * (3 * K_norm) * α ^ 3 * R_C ^ 4 *
      (Fintype.card n : ℝ)) ^ 2 * δ ≤ η) :
    IsApproxFixedPt B' (2 * η) C := by
  have hα1 : 1 ≤ α := (hasKrausSpectralEnvelope_def A' α).mp henv |>.1
  have hm1 : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr Fintype.card_pos
  have hm_ne : (Fintype.card n : ℝ) ≠ 0 := by positivity
  have hι1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  obtain ⟨M_mult, hM_def⟩ : ∃ x : ℝ,
      x = (Fintype.card ι : ℝ) * (3 * K_norm) * α ^ 3 * R_C ^ 4 * (Fintype.card n : ℝ) :=
    ⟨_, rfl⟩
  rw [← hM_def] at hδ_le
  have hM1 : 1 ≤ M_mult := by
    rw [hM_def]
    calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hι1
          (show 1 ≤ 3 * K_norm by linarith) zero_le_one (by positivity))
          (one_le_pow₀ hα1) zero_le_one (by positivity))
          (one_le_pow₀ hR1) zero_le_one (by positivity)) hm1 zero_le_one (by positivity)
  have hM_le_sq : M_mult ≤ M_mult ^ 2 :=
    (pow_one M_mult).symm.trans_le (pow_le_pow_right₀ hM1 (by norm_num))
  have hδ_le1 : δ ≤ 1 := by
    have h1 : 1 * δ ≤ 256 * M_mult ^ 2 * δ :=
      mul_le_mul_of_nonneg_right (by have := one_le_pow₀ hM1 (n := 2); linarith) hδ_nn
    linarith
  set Q_A := krausApply A' C
  set Q_B := krausApply B' C
  have hinv_norm : ‖Q_A⁻¹ - Q_B⁻¹‖ ≤ 2 * α ^ 2 * R_C ^ 2 * ‖Q_A - Q_B‖ := by
    calc ‖Q_A⁻¹ - Q_B⁻¹‖ ≤ (α * R_C) * (2 * α * R_C) * ‖Q_A - Q_B‖ :=
          posDef_inv_sub_norm_le hQA_pd hQB_pd hQA_inv_norm hQB_inv_norm
      _ = 2 * α ^ 2 * R_C ^ 2 * ‖Q_A - Q_B‖ := by ring
  set D_A := C * krausApply (dualKraus A') Q_A⁻¹
  set D_B := C * krausApply (dualKraus B') Q_B⁻¹
  have hDA_norm : ‖D_A‖ ≤ α ^ 2 * R_C ^ 2 := by
    calc ‖D_A‖ ≤ ‖C‖ * ‖krausApply (dualKraus A') Q_A⁻¹‖ := l2_opNorm_mul _ _
      _ ≤ R_C * (α * ‖Q_A⁻¹‖) := mul_le_mul hC_norm
          (henv.dual.l2_opNorm_krausApply_le (posDef_inv_iff.mpr hQA_pd).isHermitian)
          (norm_nonneg _) (by positivity)
      _ ≤ R_C * (α * (α * R_C)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQA_inv_norm (by positivity))
            (by positivity)
      _ = α ^ 2 * R_C ^ 2 := by ring
  have hAB_dual : ∀ i, ‖dualKraus A' i - dualKraus B' i‖ ≤ δ := fun i ↦ by
    rw [dualKraus_def, dualKraus_def, ← conjTranspose_sub]
    change ‖star (A' i - B' i)‖ ≤ δ
    rw [norm_star]; exact hAB i
  have hD_diff : ‖D_A - D_B‖ ≤ 4 * M_mult * δ / (Fintype.card n : ℝ) := by
    have hsplit : D_A - D_B = C * (krausApply (dualKraus A') (Q_A⁻¹ - Q_B⁻¹) +
        (krausApply (dualKraus A') Q_B⁻¹ - krausApply (dualKraus B') Q_B⁻¹)) := by
      have hlin : krausApply (dualKraus A') (Q_A⁻¹ - Q_B⁻¹) =
          krausApply (dualKraus A') Q_A⁻¹ - krausApply (dualKraus A') Q_B⁻¹ := by
        simp only [krausApply_def, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
      rw [hlin, sub_add_sub_cancel, ← Matrix.mul_sub]
    have ht1 : ‖krausApply (dualKraus A') (Q_A⁻¹ - Q_B⁻¹)‖ ≤
        2 * (Fintype.card ι : ℝ) * (3 * K_norm) * α ^ 3 * R_C ^ 3 * δ := by
      have hherm : (Q_A⁻¹ - Q_B⁻¹).IsHermitian :=
        (posDef_inv_iff.mpr hQA_pd).isHermitian.sub (posDef_inv_iff.mpr hQB_pd).isHermitian
      calc ‖krausApply (dualKraus A') (Q_A⁻¹ - Q_B⁻¹)‖
          ≤ α * ‖Q_A⁻¹ - Q_B⁻¹‖ := henv.dual.l2_opNorm_krausApply_le hherm
        _ ≤ α * (2 * α ^ 2 * R_C ^ 2 * ((Fintype.card ι : ℝ) * (3 * K_norm) * R_C * δ)) :=
            mul_le_mul_of_nonneg_left
              (hinv_norm.trans (mul_le_mul_of_nonneg_left hΔQ (by positivity))) (by positivity)
        _ = 2 * (Fintype.card ι : ℝ) * (3 * K_norm) * α ^ 3 * R_C ^ 3 * δ := by ring
    have ht2 : ‖krausApply (dualKraus A') Q_B⁻¹ - krausApply (dualKraus B') Q_B⁻¹‖ ≤
        2 * (Fintype.card ι : ℝ) * (3 * K_norm) * α ^ 3 * R_C ^ 3 * δ := by
      have hα_le3 : α ≤ α ^ 3 :=
        (pow_one α).symm.trans_le (pow_le_pow_right₀ hα1 (by norm_num))
      have hR_le3 : R_C ≤ R_C ^ 3 :=
        (pow_one R_C).symm.trans_le (pow_le_pow_right₀ hR1 (by norm_num))
      calc ‖krausApply (dualKraus A') Q_B⁻¹ - krausApply (dualKraus B') Q_B⁻¹‖
          ≤ (Fintype.card ι : ℝ) * (2 * K_norm + δ) * ‖Q_B⁻¹‖ * δ :=
            l2_opNorm_krausApply_sub_le hδ_nn hAd' hAB_dual Q_B⁻¹
        _ ≤ (Fintype.card ι : ℝ) * (3 * K_norm) * (2 * α * R_C) * δ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hQB_inv_norm
              (norm_nonneg _) (by positivity)) hδ_nn
        _ = 2 * ((Fintype.card ι : ℝ) * (3 * K_norm) * α * R_C) * δ := by ring
        _ ≤ 2 * ((Fintype.card ι : ℝ) * (3 * K_norm) * α ^ 3 * R_C ^ 3) * δ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) hδ_nn
            exact mul_le_mul (mul_le_mul_of_nonneg_left hα_le3 (by positivity))
              hR_le3 (by positivity) (by positivity)
        _ = 2 * (Fintype.card ι : ℝ) * (3 * K_norm) * α ^ 3 * R_C ^ 3 * δ := by ring
    rw [hsplit]
    calc ‖C * _‖ ≤ ‖C‖ * ‖_‖ := l2_opNorm_mul _ _
      _ ≤ R_C * (‖krausApply (dualKraus A') (Q_A⁻¹ - Q_B⁻¹)‖ +
            ‖krausApply (dualKraus A') Q_B⁻¹ - krausApply (dualKraus B') Q_B⁻¹‖) :=
          mul_le_mul hC_norm (norm_add_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ R_C * (4 * (Fintype.card ι : ℝ) * (3 * K_norm) * α ^ 3 * R_C ^ 3 * δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * M_mult * δ / (Fintype.card n : ℝ) := by
          rw [hM_def]; field_simp
  have htr_diff := abs_trace_sq_sub_one_sub_le D_A D_B
  have hDB_norm : ‖D_B‖ ≤ ‖D_A‖ + ‖D_A - D_B‖ := by
    calc ‖D_B‖ = ‖D_A - (D_A - D_B)‖ := by congr 1; abel
      _ ≤ ‖D_A‖ + ‖D_A - D_B‖ := norm_sub_le _ _
  have hsum_norm : ‖D_A‖ + ‖D_B‖ + 2 ≤ 5 * M_mult := by
    have hDA_M : α ^ 2 * R_C ^ 2 ≤ M_mult := by
      rw [hM_def]
      calc α ^ 2 * R_C ^ 2 = 1 * 1 * α ^ 2 * R_C ^ 2 * 1 := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hι1
            (show 1 ≤ 3 * K_norm by linarith) zero_le_one (by positivity))
            (pow_le_pow_right₀ hα1 (by norm_num : 2 ≤ 3)) (by positivity) (by positivity))
            (pow_le_pow_right₀ hR1 (by norm_num : 2 ≤ 4)) (by positivity) (by positivity))
            hm1 zero_le_one (by positivity)
    have hdiff_le1 : ‖D_A - D_B‖ ≤ 1 := by
      have h4M : 4 * M_mult * δ ≤ 1 := by
        calc 4 * M_mult * δ ≤ 256 * M_mult ^ 2 * δ :=
              mul_le_mul_of_nonneg_right (by linarith) hδ_nn
          _ ≤ η := hδ_le
          _ ≤ 1 := hη_le1
      calc ‖D_A - D_B‖ ≤ 4 * M_mult * δ / 1 :=
            hD_diff.trans (div_le_div_of_nonneg_left (by positivity) zero_lt_one hm1)
        _ ≤ 1 := by linarith
    linarith
  have htr_le_η : |(((D_A - 1) ^ 2).trace).re - (((D_B - 1) ^ 2).trace).re| ≤ η := by
    calc |(((D_A - 1) ^ 2).trace).re - (((D_B - 1) ^ 2).trace).re|
        ≤ (Fintype.card n : ℝ) * (5 * M_mult) * (4 * M_mult * δ / (Fintype.card n : ℝ)) :=
            htr_diff.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsum_norm (by positivity))
              hD_diff (norm_nonneg _) (by positivity))
      _ = 20 * M_mult ^ 2 * δ := by field_simp; ring
      _ ≤ 256 * M_mult ^ 2 * δ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg M_mult)) hδ_nn
      _ ≤ η := hδ_le
  have hfixA := (isApproxFixedPt_def A' η C).mp hfix |>.2.2
  rw [isApproxFixedPt_def]
  exact ⟨hC, hQB_pd, by linarith [(abs_sub_le_iff.mp htr_le_η).2]⟩

/-- **Approximate Fixed-Point Perturbation Transfer**: if `C` is a well-conditioned `η`-approximate
fixed point of `A'` and `‖A' i - B' i‖ ≤ δ` with `256 * M_mult^2 * δ ≤ η`, then `B'` has positive
capacity and `operatorCapacity A' / operatorCapacity B'` lies in `[1 - 8 n^2 √η, 1 + 8 n^2 √η]`. -/
theorem approxFixedPt_perturb_ratio_bounds {ι n : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty ι] [Nonempty n]
    {A' B' : ι → Matrix n n ℂ} {α K_norm R_C η δ : ℝ} {C : Matrix n n ℂ}
    (henv : HasKrausSpectralEnvelope A' α)
    (hK1 : 1 ≤ K_norm) (hA' : ∀ i, ‖A' i‖ ≤ K_norm) (hAd' : ∀ i, ‖dualKraus A' i‖ ≤ K_norm)
    (hR1 : 1 ≤ R_C) (hC : C.PosDef)
    (hC_min : R_C⁻¹ ≤ hC.isHermitian.minEigenvalue) (hC_norm : ‖C‖ ≤ R_C)
    (hη_pos : 0 < η) (hη_small : 32 * (Fintype.card n : ℝ) ^ 3 * η ≤ 1)
    (hfix : IsApproxFixedPt A' η C)
    (hδ_nn : 0 ≤ δ) (hAB : ∀ i, ‖A' i - B' i‖ ≤ δ)
    (hδ_le : 256 * ((Fintype.card ι : ℝ) * (3 * K_norm) * α ^ 3 * R_C ^ 4 *
      (Fintype.card n : ℝ)) ^ 2 * δ ≤ η) :
    0 < operatorCapacity B' ∧
      1 - 8 * (Fintype.card n : ℝ) ^ 2 * Real.sqrt η ≤
        operatorCapacity A' / operatorCapacity B' ∧
      operatorCapacity A' / operatorCapacity B' ≤
        1 + 8 * (Fintype.card n : ℝ) ^ 2 * Real.sqrt η := by
  have hα1 : 1 ≤ α := (hasKrausSpectralEnvelope_def A' α).mp henv |>.1
  have hm1 : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr Fintype.card_pos
  have hι1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have hη_le1 : η ≤ 1 / 32 := by
    have h1 : 32 * 1 * η ≤ 32 * (Fintype.card n : ℝ) ^ 3 * η :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_le_pow₀ hm1) (by norm_num))
        hη_pos.le
    linarith
  obtain ⟨M_mult, hM_def⟩ : ∃ x : ℝ,
      x = (Fintype.card ι : ℝ) * (3 * K_norm) * α ^ 3 * R_C ^ 4 * (Fintype.card n : ℝ) :=
    ⟨_, rfl⟩
  have hM1 : 1 ≤ M_mult := by
    rw [hM_def]
    calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hι1
          (show 1 ≤ 3 * K_norm by linarith) zero_le_one (by positivity))
          (one_le_pow₀ hα1) zero_le_one (by positivity))
          (one_le_pow₀ hR1) zero_le_one (by positivity)) hm1 zero_le_one (by positivity)
  have hδ_le1 : δ ≤ 1 := by
    have h1 : 1 * δ ≤ 256 * M_mult ^ 2 * δ :=
      mul_le_mul_of_nonneg_right (by have := one_le_pow₀ hM1 (n := 2); linarith) hδ_nn
    linarith [hM_def ▸ hδ_le]
  set Q_A := krausApply A' C
  set Q_B := krausApply B' C
  obtain ⟨hQA_pd, hQA_min_raw, _⟩ := henv.krausApply_eigenvalue_bounds hC
  have hQA_min : (α * R_C)⁻¹ ≤ hQA_pd.isHermitian.minEigenvalue :=
    (mul_inv α R_C).trans_le ((mul_le_mul_of_nonneg_left hC_min (by positivity)).trans hQA_min_raw)
  have hQA_inv_norm : ‖Q_A⁻¹‖ ≤ α * R_C := by
    rw [hQA_pd.l2_opNorm_inv]
    exact (inv_anti₀ (by positivity) hQA_min).trans_eq (inv_inv _)
  have hΔQ : ‖Q_A - Q_B‖ ≤ (Fintype.card ι : ℝ) * (3 * K_norm) * R_C * δ := by
    calc ‖Q_A - Q_B‖ ≤ (Fintype.card ι : ℝ) * (2 * K_norm + δ) * ‖C‖ * δ :=
          l2_opNorm_krausApply_sub_le hδ_nn hA' hAB C
      _ ≤ (Fintype.card ι : ℝ) * (3 * K_norm) * R_C * δ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hC_norm
              (norm_nonneg C) (by positivity)) hδ_nn
  have hΔQ_small : 2 * α * R_C * ‖Q_A - Q_B‖ ≤ η := by
    have hα_le3 : α ≤ α ^ 3 :=
      (pow_one α).symm.trans_le (pow_le_pow_right₀ hα1 (by norm_num))
    have hsub : (Fintype.card ι : ℝ) * (3 * K_norm) * α * R_C ^ 2 ≤ M_mult := by
      rw [hM_def]
      calc (Fintype.card ι : ℝ) * (3 * K_norm) * α * R_C ^ 2
          = (Fintype.card ι : ℝ) * (3 * K_norm) * α * R_C ^ 2 * 1 := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hα_le3 (by positivity))
            (pow_le_pow_right₀ hR1 (by norm_num : 2 ≤ 4)) (by positivity) (by positivity))
            hm1 zero_le_one (by positivity)
    have hM_le_sq : M_mult ≤ M_mult ^ 2 :=
      (pow_one M_mult).symm.trans_le (pow_le_pow_right₀ hM1 (by norm_num))
    have hprod : 2 * α * R_C * ((Fintype.card ι : ℝ) * (3 * K_norm) * R_C) ≤ 256 * M_mult ^ 2 := by
      calc 2 * α * R_C * ((Fintype.card ι : ℝ) * (3 * K_norm) * R_C)
          = 2 * ((Fintype.card ι : ℝ) * (3 * K_norm) * α * R_C ^ 2) := by ring
        _ ≤ 2 * M_mult := mul_le_mul_of_nonneg_left hsub zero_le_two
        _ ≤ 256 * M_mult ^ 2 := by linarith
    calc 2 * α * R_C * ‖Q_A - Q_B‖
        ≤ 2 * α * R_C * ((Fintype.card ι : ℝ) * (3 * K_norm) * R_C * δ) :=
            mul_le_mul_of_nonneg_left hΔQ (by positivity)
      _ = (2 * α * R_C * ((Fintype.card ι : ℝ) * (3 * K_norm) * R_C)) * δ := by ring
      _ ≤ 256 * M_mult ^ 2 * δ := mul_le_mul_of_nonneg_right hprod hδ_nn
      _ ≤ η := hM_def ▸ hδ_le
  have hQB_herm : Q_B.IsHermitian := hC.isHermitian.krausApply B'
  have hQB_min : (2 * α * R_C)⁻¹ ≤ hQB_herm.minEigenvalue := by
    have hadd : Q_B = Q_A + (Q_B - Q_A) := by abel
    have hdiff_herm : (Q_B - Q_A).IsHermitian := hQB_herm.sub hQA_pd.isHermitian
    have hmin_add := minEigenvalue_add_ge_sub_norm hQA_pd.isHermitian hdiff_herm
    have heq_min : (hQA_pd.isHermitian.add hdiff_herm).minEigenvalue = hQB_herm.minEigenvalue := by
      congr 1; exact hadd.symm
    rw [heq_min, norm_sub_rev] at hmin_add
    have hhalf : ‖Q_A - Q_B‖ ≤ (2 * α * R_C)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      linarith
    have hα_ne : α ≠ 0 := by positivity
    have hR_ne : R_C ≠ 0 := by positivity
    have h1 : (α * R_C)⁻¹ - (2 * α * R_C)⁻¹ = (2 * α * R_C)⁻¹ := by field_simp; ring
    linarith
  have hQB_pd : Q_B.PosDef := hQB_herm.posDef_of_minEigenvalue_pos
    (lt_of_lt_of_le (by positivity) hQB_min)
  have hQB_inv_norm : ‖Q_B⁻¹‖ ≤ 2 * α * R_C := by
    rw [hQB_pd.l2_opNorm_inv]
    exact (inv_anti₀ (by positivity) hQB_min).trans_eq (inv_inv _)
  have hdet_bounds := posDef_det_re_div_bounds_of_norm_sub_le hQA_pd hQB_pd
    (show η < 1 by linarith)
    ((mul_le_mul_of_nonneg_right hQB_inv_norm (norm_nonneg _)).trans hΔQ_small)
  have hfixB : IsApproxFixedPt B' (2 * η) C :=
    isApproxFixedPt_perturb_two_mul henv hK1 hAd' hR1 hC hC_norm hQA_pd hQB_pd
      hQA_inv_norm hQB_inv_norm hΔQ (by linarith) hfix hδ_nn hAB hδ_le
  have hbA := operatorCapacity_bounds_of_isApproxFixedPt hfix
  have hbB := operatorCapacity_bounds_of_isApproxFixedPt hfixB
  have h2η_le : 2 * η ≤ 1 / (Fintype.card n : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have hm_le3 : (Fintype.card n : ℝ) ≤ (Fintype.card n : ℝ) ^ 3 :=
      (pow_one (Fintype.card n : ℝ)).symm.trans_le (pow_le_pow_right₀ hm1 (by norm_num))
    have h1 : 2 * η * (Fintype.card n : ℝ) ≤ 32 * (Fintype.card n : ℝ) ^ 3 * η := by
      calc 2 * η * (Fintype.card n : ℝ) = 2 * (Fintype.card n : ℝ) * η := by ring
        _ ≤ 32 * (Fintype.card n : ℝ) * η :=
            mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
        _ ≤ 32 * (Fintype.card n : ℝ) ^ 3 * η :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le3 (by norm_num)) hη_pos.le
    linarith
  have hη_le_inv : η ≤ 1 / (Fintype.card n : ℝ) := by linarith
  have hC_det_pos : 0 < C.det.re := by simpa using (RCLike.pos_iff.mp hC.det_pos).1
  have hQB_det_pos : 0 < Q_B.det.re := by simpa using (RCLike.pos_iff.mp hQB_pd.det_pos).1
  have hr_eq : (Q_A.det.re / C.det.re) / (Q_B.det.re / C.det.re) = Q_A.det.re / Q_B.det.re :=
    div_div_div_cancel_right₀ hC_det_pos.ne' Q_A.det.re Q_B.det.re
  exact capacity_ratio_algebra Fintype.card_pos (div_pos hQB_det_pos hC_det_pos) hη_pos hη_small
    (hbA.2.1 hη_le_inv) hbA.2.2 (hbB.2.1 h2η_le) hbB.2.2
    (hr_eq ▸ hdet_bounds.1) (hr_eq ▸ hdet_bounds.2)

private lemma delta_mult_le_eta_of_exp_bound {ι n : Type*}
    [Fintype ι] [Fintype n] [Nonempty ι] [Nonempty n]
    {α K_norm L_cap δ u : ℝ} {t : ℕ}
    (hα1 : 1 ≤ α) (hK1 : 1 ≤ K_norm) (hL1 : 1 ≤ L_cap)
    (hδ_pos : 0 < δ) (hu_pos : 0 < u) (hu_cube : u ^ 3 = Real.log (1 / δ))
    (hQ₀_le_u : 64 * (Fintype.card n : ℝ) ^ 2 *
      (L_cap + Real.log α + Real.log (Fintype.card ι) + Real.log K_norm +
        (Fintype.card n : ℝ) + 1) ^ 2 ≤ u)
    (ht_le : (t : ℝ) ≤ 7 * L_cap * u ^ 2) :
    256 * ((Fintype.card ι : ℝ) * (3 * K_norm) * α ^ 3 * (α ^ t) ^ 4 *
      (Fintype.card n : ℝ)) ^ 2 * δ ≤ 1 / u ^ 2 := by
  have hm1 : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr Fintype.card_pos
  have hι1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have hlogα_nn : 0 ≤ Real.log α := Real.log_nonneg hα1
  have hlogι_nn : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg hι1
  have hlogK_nn : 0 ≤ Real.log K_norm := Real.log_nonneg hK1
  obtain ⟨S, hS_def⟩ : ∃ x : ℝ,
      x = L_cap + Real.log α + Real.log (Fintype.card ι) + Real.log K_norm +
        (Fintype.card n : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨Q₀, hQ₀_def⟩ : ∃ x : ℝ, x = 64 * (Fintype.card n : ℝ) ^ 2 * S ^ 2 := ⟨_, rfl⟩
  rw [← hS_def] at hQ₀_le_u
  rw [← hQ₀_def] at hQ₀_le_u
  obtain ⟨M_mult, hM_def⟩ : ∃ x : ℝ,
      x = (Fintype.card ι : ℝ) * (3 * K_norm) * α ^ 3 * (α ^ t) ^ 4 * (Fintype.card n : ℝ) :=
    ⟨_, rfl⟩
  have hM_pos : 0 < M_mult := by rw [hM_def]; positivity
  rw [← hM_def]
  have hS_ge2 : 2 ≤ S := by rw [hS_def]; linarith
  have hS_le_sq : S ≤ S ^ 2 :=
    (pow_one S).symm.trans_le (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hS2_ge4 : 4 ≤ S ^ 2 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ S ^ 2 := pow_le_pow_left₀ zero_le_two hS_ge2 2
  have hQ_lb : 64 * S ^ 2 ≤ Q₀ := by
    rw [hQ₀_def]
    calc 64 * S ^ 2 = 64 * 1 * S ^ 2 := by ring
      _ ≤ 64 * (Fintype.card n : ℝ) ^ 2 * S ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (one_le_pow₀ hm1) (by norm_num)) (sq_nonneg S)
  have hu_ge1 : 1 ≤ u := by linarith
  have hu2_ge1 : 1 ≤ u ^ 2 := one_le_pow₀ hu_ge1
  have hu_le_u2 : u ≤ u ^ 2 :=
    (pow_one u).symm.trans_le (pow_le_pow_right₀ hu_ge1 (by norm_num))
  have hlog_bound : Real.log (256 * M_mult ^ 2 * u ^ 2) ≤ Real.log (1 / δ) := by
    have h256 : Real.log 256 ≤ 8 := by
      have h256_eq : (256 : ℝ) = 2 ^ 8 := by norm_num
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h256_eq, Real.log_pow]; norm_num; linarith
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hlogn : Real.log (Fintype.card n) ≤ Fintype.card n := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Fintype.card n)]
    have hlogu2 : Real.log (u ^ 2) ≤ 2 * u ^ 2 := by
      rw [Real.log_pow]
      have hlogu : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
      norm_num; linarith
    have hlogM_raw : Real.log M_mult ≤ 4 * S + 4 * ((t : ℝ) * Real.log α) := by
      have hbase_le : Real.log (Fintype.card ι) + 2 + Real.log K_norm + 3 * Real.log α +
          (Fintype.card n : ℝ) ≤ 4 * S := by rw [hS_def]; linarith
      rw [hM_def, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; linarith
    have h4Lα : 4 * (L_cap * Real.log α) ≤ S ^ 2 := by
      have hsum_le : L_cap + Real.log α ≤ S := by rw [hS_def]; linarith
      have hsq_diff := sq_nonneg (L_cap - Real.log α)
      have hid : (L_cap - Real.log α) ^ 2 =
          (L_cap + Real.log α) ^ 2 - 4 * (L_cap * Real.log α) := by ring
      have h1 : 4 * (L_cap * Real.log α) ≤ (L_cap + Real.log α) ^ 2 := by linarith
      exact h1.trans (pow_le_pow_left₀ (by positivity) hsum_le 2)
    have h4t_logα : 4 * ((t : ℝ) * Real.log α) ≤ 7 * S ^ 2 * u ^ 2 := by
      calc 4 * ((t : ℝ) * Real.log α)
          ≤ 4 * ((7 * L_cap * u ^ 2) * Real.log α) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_le hlogα_nn) (by norm_num)
        _ = 7 * (4 * (L_cap * Real.log α)) * u ^ 2 := by ring
        _ ≤ 7 * S ^ 2 * u ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4Lα (by norm_num))
              (sq_nonneg u)
    have h4S_le : 4 * S ≤ 4 * S ^ 2 * u ^ 2 := by
      calc 4 * S ≤ 4 * S ^ 2 := mul_le_mul_of_nonneg_left hS_le_sq (by norm_num)
        _ = 4 * S ^ 2 * 1 := (mul_one _).symm
        _ ≤ 4 * S ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_left hu2_ge1 (by positivity)
    have h10_le : 10 * u ^ 2 ≤ 10 * S ^ 2 * u ^ 2 := by
      calc 10 * u ^ 2 = 10 * 1 * u ^ 2 := by ring
        _ ≤ 10 * S ^ 2 * u ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith : 1 ≤ S ^ 2) (by norm_num)) (sq_nonneg u)
    have hQu2 : 64 * S ^ 2 * u ^ 2 ≤ Q₀ * u ^ 2 :=
      mul_le_mul_of_nonneg_right hQ_lb (sq_nonneg u)
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    have hlin_Q : Real.log 256 + 2 * Real.log M_mult + Real.log (u ^ 2) ≤ Q₀ * u ^ 2 := by
      have hnn : 0 ≤ S ^ 2 * u ^ 2 := by positivity
      linarith
    calc Real.log 256 + 2 * Real.log M_mult + Real.log (u ^ 2)
        ≤ Q₀ * u ^ 2 := hlin_Q
      _ ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right hQ₀_le_u (sq_nonneg u)
      _ = Real.log (1 / δ) := by rw [← hu_cube]; ring
  have hexp := Real.exp_le_exp.mpr hlog_bound
  rw [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
  have hm := mul_le_mul_of_nonneg_right hexp hδ_pos.le
  rw [one_div_mul_cancel hδ_pos.ne'] at hm
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Explicit polynomial exponent `P(m, d, α, K_norm, L_cap)` governing quantitative continuity of
operator capacity under Kraus perturbations. -/
public noncomputable def operatorContinuityParam (m d : ℕ) (α K_norm L_cap : ℝ) : ℝ :=
  (64 * (m : ℝ) ^ 2 *
    (L_cap + Real.log α + Real.log d + Real.log K_norm + (m : ℝ) + 1) ^ 2) ^ 3

/-- Definitional expansion of `operatorContinuityParam`. -/
theorem operatorContinuityParam_def (m d : ℕ) (α K_norm L_cap : ℝ) :
    operatorContinuityParam m d α K_norm L_cap =
      (64 * (m : ℝ) ^ 2 *
        (L_cap + Real.log α + Real.log d + Real.log K_norm + (m : ℝ) + 1) ^ 2) ^ 3 :=
  rfl

/-- **Parametric Quantitative Continuity of Operator Capacity**: given
`HasKrausSpectralEnvelope A α`, `‖A i‖, ‖(A i)ᴴ‖ ≤ K_norm`, and
`exp(- L_cap) ≤ operatorCapacity (rightNormalizeKraus A)` (`1 ≤ L_cap`), for every `B` with
`‖A i - B i‖ ≤ δ` and `0 < δ ≤ exp(- P)` (`P = operatorContinuityParam |n| |ι| α K_norm L_cap`),
`0 < operatorCapacity B` and `operatorCapacity A / operatorCapacity B` lies in
`[1 - P / (log(1 / δ)) ^ (1 / 3), 1 + P / (log(1 / δ)) ^ (1 / 3)]`. -/
theorem operatorCapacity_continuity_of_cap_ge {ι n : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty ι] [Nonempty n]
    {A B : ι → Matrix n n ℂ} {α K_norm L_cap δ : ℝ}
    (henv : HasKrausSpectralEnvelope A α)
    (hK1 : 1 ≤ K_norm) (hA : ∀ i, ‖A i‖ ≤ K_norm) (hAd : ∀ i, ‖dualKraus A i‖ ≤ K_norm)
    (hL1 : 1 ≤ L_cap)
    (hcap1 : Real.exp (-L_cap) ≤ operatorCapacity (rightNormalizeKraus A))
    (hδ_pos : 0 < δ)
    (hδ_exp : δ ≤ Real.exp (-operatorContinuityParam (Fintype.card n) (Fintype.card ι)
      α K_norm L_cap))
    (hAB : ∀ i, ‖A i - B i‖ ≤ δ) :
    0 < operatorCapacity B ∧
      1 - operatorContinuityParam (Fintype.card n) (Fintype.card ι) α K_norm L_cap /
          (Real.log (1 / δ)) ^ (1 / 3 : ℝ) ≤ operatorCapacity A / operatorCapacity B ∧
      operatorCapacity A / operatorCapacity B ≤
        1 + operatorContinuityParam (Fintype.card n) (Fintype.card ι) α K_norm L_cap /
          (Real.log (1 / δ)) ^ (1 / 3 : ℝ) := by
  have hα1 : 1 ≤ α := (hasKrausSpectralEnvelope_def A α).mp henv |>.1
  have hm1 : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr Fintype.card_pos
  have hι1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have hlogα_nn : 0 ≤ Real.log α := Real.log_nonneg hα1
  have hlogι_nn : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg hι1
  have hlogK_nn : 0 ≤ Real.log K_norm := Real.log_nonneg hK1
  obtain ⟨S, hS_def⟩ : ∃ x : ℝ,
      x = L_cap + Real.log α + Real.log (Fintype.card ι) + Real.log K_norm +
        (Fintype.card n : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨Q₀, hQ₀_def⟩ : ∃ x : ℝ, x = 64 * (Fintype.card n : ℝ) ^ 2 * S ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP_def⟩ : ∃ x : ℝ, x = Q₀ ^ 3 := ⟨_, rfl⟩
  have hparam_eq : operatorContinuityParam (Fintype.card n) (Fintype.card ι) α K_norm L_cap = P :=
    by rw [operatorContinuityParam_def, ← hS_def, ← hQ₀_def, ← hP_def]
  rw [hparam_eq] at hδ_exp ⊢
  have hS_ge1 : 1 ≤ S := by rw [hS_def]; linarith
  have hQ₀_ge64 : 64 ≤ Q₀ := by
    rw [hQ₀_def]
    calc (64 : ℝ) = 64 * 1 * 1 := by ring
      _ ≤ 64 * (Fintype.card n : ℝ) ^ 2 * S ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (one_le_pow₀ hm1) (by norm_num))
            (one_le_pow₀ hS_ge1) zero_le_one (by positivity)
  have hP_pos : 0 < P := by rw [hP_def]; positivity
  have hP_le_log : P ≤ Real.log (1 / δ) := by
    have hinv : Real.exp P ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos]
      have hm := mul_le_mul_of_nonneg_left hδ_exp (Real.exp_pos P).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    rw [← Real.log_exp P]
    exact Real.log_le_log (Real.exp_pos P) hinv
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le hP_pos hP_le_log
  obtain ⟨u, hu_def⟩ : ∃ x : ℝ, x = (Real.log (1 / δ)) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  rw [← hu_def]
  have hu_pos : 0 < u := hu_def ▸ Real.rpow_pos_of_pos hlog_pos _
  have hu_cube : u ^ 3 = Real.log (1 / δ) := by
    rw [hu_def, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hlog_pos.le]; norm_num
  have hQ₀_le_u : Q₀ ≤ u := by
    have hr := Real.rpow_le_rpow (by positivity) hP_le_log (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hlhs : P ^ (1 / 3 : ℝ) = Q₀ := by
      rw [hP_def, ← Real.rpow_natCast Q₀ 3, ← Real.rpow_mul (by positivity)]; norm_num
    rwa [hlhs, ← hu_def] at hr
  obtain ⟨η, hη_def⟩ : ∃ x : ℝ, x = 1 / u ^ 2 := ⟨_, rfl⟩
  have hη_pos : 0 < η := by rw [hη_def]; positivity
  have hη_le1 : η ≤ 1 := by
    rw [hη_def, div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith)
  have hη_small : 32 * (Fintype.card n : ℝ) ^ 3 * η ≤ 1 := by
    rw [hη_def, mul_one_div, div_le_one (by positivity)]
    have h32 : 32 * (Fintype.card n : ℝ) ^ 3 ≤ Q₀ ^ 2 := by
      rw [hQ₀_def]
      have hm_le4 : (Fintype.card n : ℝ) ^ 3 ≤ (Fintype.card n : ℝ) ^ 4 :=
        pow_le_pow_right₀ hm1 (by norm_num)
      calc 32 * (Fintype.card n : ℝ) ^ 3 ≤ 4096 * (Fintype.card n : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ 4096 * (Fintype.card n : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hm_le4 (by norm_num)
        _ = 4096 * (Fintype.card n : ℝ) ^ 4 * 1 := (mul_one _).symm
        _ ≤ 4096 * (Fintype.card n : ℝ) ^ 4 * S ^ 4 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hS_ge1) (by positivity)
        _ = (64 * (Fintype.card n : ℝ) ^ 2 * S ^ 2) ^ 2 := by ring
    exact h32.trans (pow_le_pow_left₀ (by positivity) hQ₀_le_u 2)
  obtain ⟨t, ht_def⟩ : ∃ k : ℕ, k = Nat.floor (6 * L_cap / η) + 1 := ⟨_, rfl⟩
  have ht_gt : 6 * L_cap < (t : ℝ) * η := by
    have hlt : 6 * L_cap / η < (t : ℝ) := by rw [ht_def]; push_cast; exact Nat.lt_floor_add_one _
    rwa [div_lt_iff₀ hη_pos] at hlt
  have ht_le : (t : ℝ) ≤ 7 * L_cap * u ^ 2 := by
    have hfl : (Nat.floor (6 * L_cap / η) : ℝ) ≤ 6 * L_cap / η := Nat.floor_le (by positivity)
    have hdiv_eq : 6 * L_cap / η = 6 * L_cap * u ^ 2 := by rw [hη_def]; field_simp
    have h1_le_Lu2 : 1 ≤ L_cap * u ^ 2 := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ L_cap * u ^ 2 :=
            mul_le_mul hL1 (one_le_pow₀ (by linarith : 1 ≤ u)) zero_le_one (by positivity)
    rw [ht_def]; push_cast; linarith
  have h1_pd := (henv.krausApply_eigenvalue_bounds (PosDef.one (n := n) (R := ℂ))).1
  have h2_pd := (henv.dual.krausApply_eigenvalue_bounds (PosDef.one (n := n) (R := ℂ))).1
  obtain ⟨j, hj1, hjt, hds_le⟩ :=
    exists_iterNormalizeKraus_dsDist_le h1_pd h2_pd hcap1 hη_le1 ht_gt
  obtain ⟨hC_pd, hC_min, hC_norm⟩ := henv.scalingMatrixExt_inv_bounds hj1 hjt
  have hfix_par := isApproxFixedPt_of_dsDist_iterNormalizeKraus_le h1_pd h2_pd hj1 hds_le
  have hQ₀_u_raw : 64 * (Fintype.card n : ℝ) ^ 2 *
      (L_cap + Real.log α + Real.log (Fintype.card ι) + Real.log K_norm +
        (Fintype.card n : ℝ) + 1) ^ 2 ≤ u := by rwa [← hS_def, ← hQ₀_def]
  have hδ_mult : 256 * ((Fintype.card ι : ℝ) * (3 * K_norm) * α ^ 3 * (α ^ t) ^ 4 *
      (Fintype.card n : ℝ)) ^ 2 * δ ≤ η :=
    hη_def ▸ delta_mult_le_eta_of_exp_bound hα1 hK1 hL1 hδ_pos hu_pos hu_cube hQ₀_u_raw ht_le
  have hsqrt_η : Real.sqrt η = 1 / u := by
    rw [hη_def, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hu_pos.le]
  have h8_le_P : 8 * (Fintype.card n : ℝ) ^ 2 ≤ P := by
    have h8_Q : 8 * (Fintype.card n : ℝ) ^ 2 ≤ Q₀ := by
      rw [hQ₀_def]
      calc 8 * (Fintype.card n : ℝ) ^ 2 ≤ 64 * (Fintype.card n : ℝ) ^ 2 * 1 := by
            have : 8 * (Fintype.card n : ℝ) ^ 2 ≤ 64 * (Fintype.card n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            linarith
        _ ≤ 64 * (Fintype.card n : ℝ) ^ 2 * S ^ 2 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hS_ge1) (by positivity)
    have hQ_P : Q₀ ≤ P := by
      rw [hP_def]
      exact (pow_one Q₀).symm.trans_le (pow_le_pow_right₀ (by linarith : 1 ≤ Q₀) (by norm_num))
    exact h8_Q.trans hQ_P
  have herr_le : 8 * (Fintype.card n : ℝ) ^ 2 * Real.sqrt η ≤ P / u := by
    rw [hsqrt_η, mul_one_div]; exact div_le_div_of_nonneg_right h8_le_P hu_pos.le
  by_cases hpar : j % 2 = 0
  · simp only [hpar, ↓reduceIte] at hfix_par
    obtain ⟨hB_pos, hlo, hhi⟩ := approxFixedPt_perturb_ratio_bounds henv hK1 hA hAd
      (one_le_pow₀ hα1) hC_pd hC_min hC_norm hη_pos hη_small hfix_par hδ_pos.le hAB hδ_mult
    exact ⟨hB_pos, by linarith, by linarith⟩
  · simp only [hpar, ↓reduceIte] at hfix_par
    have hAd_dual : ∀ i, ‖dualKraus (dualKraus A) i‖ ≤ K_norm := by
      rw [dualKraus_dualKraus]; exact hA
    have hAB_dual : ∀ i, ‖dualKraus A i - dualKraus B i‖ ≤ δ := fun i ↦ by
      rw [dualKraus_def, dualKraus_def, ← conjTranspose_sub]
      change ‖star (A i - B i)‖ ≤ δ
      rw [norm_star]; exact hAB i
    obtain ⟨hBd_pos, hlo, hhi⟩ := approxFixedPt_perturb_ratio_bounds henv.dual hK1 hAd hAd_dual
      (one_le_pow₀ hα1) hC_pd hC_min hC_norm hη_pos hη_small hfix_par hδ_pos.le hAB_dual hδ_mult
    rw [operatorCapacity_dualKraus, operatorCapacity_dualKraus] at hlo hhi
    rw [operatorCapacity_dualKraus] at hBd_pos
    exact ⟨hBd_pos, by linarith, by linarith⟩

end IterationConvergenceAndContinuity

end Matrix
