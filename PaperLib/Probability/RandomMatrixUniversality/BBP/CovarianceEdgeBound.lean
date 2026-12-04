module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceLocalLaw

import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceNormBound

/-!
# Sharp Upper-Edge No-Eigenvalue Bound for Sample Covariance Matrices

Pure-proof under standard Lean axioms of the sharp `n ^ (-2/3 + ε)` upper-edge no-eigenvalue bound
`P(λ_max(X Xᴴ) > marchenkoPasturUpperEdge (pDim n / n) + n ^ (-2/3 + ε)) ≤ n⁻ᴰ`
for any `IsSampleCovarianceDataEnsemble P pDim X μ` with aspect ratio `pDim n / n ∈ [γMin, γMax]`.

The proof combines:
1. The coarse spectral-norm bound
   `PaperLib.ProbabilityTheory.sampleCovariance_coarse_spectralNorm_bound` to rule out
   `λ_max(X Xᴴ) > marchenkoPasturUpperEdge γMax + 2` with probability `≤ n^(-(D + 1))`.
2. A uniform grid `E_j = a_+(γ_n) + n ^ (-2/3 + ε') + j * δ` covering
   `(a_+(γ_n) + n ^ (-2/3 + ε'), a_+(γMax) + 2]` with spacing
   `δ = n ^ (-1 + ε'/2) / √(a_+(γMax) + 3)` (`O(n)` grid points) and local imaginary part
   `η_j = n ^ (-1 + ε'/2) / √(E_j - a_+(γ_n)) ≥ δ`.
3. At each `w_j = E_j + i η_j`, `im_mpStieltjes_le_outside_edge` and `norm_mpStabilityDenom`
   yield `Im m(w_j) + n^(ε'/4) Ψ(w_j)² / ‖d(w_j)‖ < (2 p η_j)⁻¹`, so
   `sampleCovariance_local_marchenko_pastur_law` together with
   `PaperLib.Matrix.inv_two_mul_im_le_im_trace_of_abs_eigenvalues₀_le` rules out any eigenvalue
   within distance `η_j` of `E_j`.

## Main declarations

* `ProbabilityTheory.sampleCovariance_upperEdge_eigenvalue_bound`:
  `P(λ_max(X Xᴴ) > marchenkoPasturUpperEdge (pDim n / n) + n ^ (-2/3 + ε)) ≤ n⁻ᴰ`.
-/

public section
noncomputable section

open Complex Filter Finset Function Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal

namespace ProbabilityTheory

section UpperEdgeBound

private def edgeImConst (γMin γMax : ℝ) : ℝ :=
  (1 + (Real.sqrt γMin)⁻¹) ^ 2 *
    (2 * (marchenkoPasturUpperEdge γMax + 3) / Real.sqrt (Real.sqrt γMin) +
      2 * Real.sqrt (marchenkoPasturUpperEdge γMax + 4))

private def edgeDenomConst (γMin : ℝ) : ℝ :=
  2 * Real.sqrt (Real.sqrt γMin)

private lemma edgeImConst_nonneg {γMin γMax : ℝ} : 0 ≤ edgeImConst γMin γMax := by
  unfold edgeImConst
  exact mul_nonneg (sq_nonneg _)
    (add_nonneg (div_nonneg (by linarith [one_le_marchenkoPasturUpperEdge γMax])
      (Real.sqrt_nonneg _)) (by positivity))

private lemma edgeDenomConst_pos {γMin : ℝ} (hγMin : 0 < γMin) : 0 < edgeDenomConst γMin := by
  unfold edgeDenomConst; positivity

private lemma mp_edge_grid_estimates {γMin γMax γ E κ : ℝ} {n : ℕ} {ε' : ℝ}
    (hγMin : 0 < γMin) (hγ_lo : γMin ≤ γ)
    (hn1 : 1 ≤ n) (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 6)
    (hκ_eq : κ = E - marchenkoPasturUpperEdge γ)
    (hκ_lo : (n : ℝ) ^ (-(2 : ℝ) / 3 + ε') ≤ κ)
    (hE_hi : E ≤ marchenkoPasturUpperEdge γMax + 3) :
    let η : ℝ := (n : ℝ) ^ (-(1 : ℝ) + ε' / 2) / Real.sqrt κ
    let w : ℂ := (E : ℂ) + (η : ℂ) * I
    0 < η ∧ η ≤ 1 ∧
    edgeDenomConst γMin * Real.sqrt κ ≤ ‖mpStabilityDenom 1 γ w‖ ∧
    (mpStieltjesScaled 1 γ w).im ≤ edgeImConst γMin γMax * (η / Real.sqrt κ) ∧
    mpControl 1 γ n w ≤
      Real.sqrt (edgeImConst γMin γMax) / Real.sqrt ((n : ℝ) * Real.sqrt κ) +
      Real.sqrt κ * (n : ℝ) ^ (-(ε' / 2)) := by
  intro η w
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hγ_pos : 0 < γ := hγMin.trans_le hγ_lo
  have hκ_pos : 0 < κ := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hκ_lo
  have hsqκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  have hη_pos : 0 < η := div_pos (Real.rpow_pos_of_pos hn_pos _) hsqκ_pos
  have hsqκ_lo : (n : ℝ) ^ (-(1 : ℝ) / 3 + ε' / 2) ≤ Real.sqrt κ := by
    have h1 := Real.sqrt_le_sqrt hκ_lo
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le] at h1
    exact h1.trans_eq' (by congr 1; ring)
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]
    rw [div_le_one hsqκ_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)).trans hsqκ_lo
  have hw_im : 0 < w.im := by simp [w, hη_pos]
  have hw_re : w.re = E := by simp [w]
  have hE_ge1 : 1 ≤ E := by linarith [one_le_marchenkoPasturUpperEdge γ]
  have hw_norm1 : 1 ≤ ‖w‖ := by
    have := Complex.re_le_norm w; rw [hw_re] at this; linarith
  have hcd_le : edgeDenomConst γMin * Real.sqrt κ ≤ ‖mpStabilityDenom 1 γ w‖ := by
    rw [norm_mpStabilityDenom zero_lt_one hγ_pos.le hw_im]; simp only [one_pow, one_mul]
    have hgap_edges :
        4 * Real.sqrt γ ≤ marchenkoPasturUpperEdge γ - marchenkoPasturLowerEdge γ := by
      rw [marchenkoPasturUpperEdge_def, marchenkoPasturLowerEdge_def]; ring_nf; linarith
    have h1 : 4 * Real.sqrt γMin ≤ ‖w - (marchenkoPasturLowerEdge γ : ℂ)‖ := by
      have hre := Complex.re_le_norm (w - (marchenkoPasturLowerEdge γ : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re, hw_re] at hre
      have hsq : Real.sqrt γMin ≤ Real.sqrt γ := Real.sqrt_le_sqrt hγ_lo
      linarith
    have h2 : κ ≤ ‖w - (marchenkoPasturUpperEdge γ : ℂ)‖ := by
      have hre := Complex.re_le_norm (w - (marchenkoPasturUpperEdge γ : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re, hw_re] at hre; linarith
    refine Real.le_sqrt_of_sq_le ?_
    have hsq_eq : (edgeDenomConst γMin * Real.sqrt κ) ^ 2 = (4 * Real.sqrt γMin) * κ := by
      unfold edgeDenomConst
      rw [mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hκ_pos.le]; ring
    rw [hsq_eq]
    exact mul_le_mul h1 h2 hκ_pos.le (norm_nonneg _)
  have him_le : (mpStieltjesScaled 1 γ w).im ≤ edgeImConst γMin γMax * (η / Real.sqrt κ) := by
    rw [mpStieltjesScaled_one]
    have hbd := im_mpStieltjes_le_outside_edge hγ_pos hw_im (by rw [hw_re]; linarith)
    rw [hw_re, show w.im = η by simp [w], ← hκ_eq] at hbd
    have hsqγ : Real.sqrt γMin ≤ Real.sqrt γ := Real.sqrt_le_sqrt hγ_lo
    have hinv : (Real.sqrt γ)⁻¹ ≤ (Real.sqrt γMin)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hγMin) hsqγ
    have hf1 : ((1 + (Real.sqrt γ)⁻¹) / ‖w‖) ^ 2 ≤ (1 + (Real.sqrt γMin)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        ((div_le_self (by positivity) hw_norm1).trans (by linarith)) 2
    have hf2 : 2 * E / Real.sqrt (Real.sqrt γ) + 2 * Real.sqrt (E + η) ≤
        2 * (marchenkoPasturUpperEdge γMax + 3) / Real.sqrt (Real.sqrt γMin) +
          2 * Real.sqrt (marchenkoPasturUpperEdge γMax + 4) := by
      have hdiv : 2 * E / Real.sqrt (Real.sqrt γ) ≤
          2 * (marchenkoPasturUpperEdge γMax + 3) / Real.sqrt (Real.sqrt γMin) :=
        (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)).trans
          (div_le_div_of_nonneg_left (by linarith [one_le_marchenkoPasturUpperEdge γMax])
            (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hγMin)) (Real.sqrt_le_sqrt hsqγ))
      exact add_le_add hdiv
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two)
    have hf3 : η / Real.sqrt (κ + η) ≤ η / Real.sqrt κ :=
      div_le_div_of_nonneg_left hη_pos.le hsqκ_pos (Real.sqrt_le_sqrt (by linarith))
    refine hbd.trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hf1 hf2
      (add_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity))
      (sq_nonneg _)) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hf3 edgeImConst_nonneg)
  have hΨ_le : mpControl 1 γ n w ≤
      Real.sqrt (edgeImConst γMin γMax) / Real.sqrt ((n : ℝ) * Real.sqrt κ) +
      Real.sqrt κ * (n : ℝ) ^ (-(ε' / 2)) := by
    rw [mpControl_def, show w.im = η by simp [w]]
    have h1 : (mpStieltjesScaled 1 γ w).im / ((n : ℝ) * η) ≤
        edgeImConst γMin γMax / ((n : ℝ) * Real.sqrt κ) := by
      rw [div_le_div_iff₀ (mul_pos hn_pos hη_pos) (mul_pos hn_pos hsqκ_pos)]
      have hmul := mul_le_mul_of_nonneg_right him_le (mul_pos hn_pos hsqκ_pos).le
      refine hmul.trans_eq ?_; field_simp [hsqκ_pos.ne']
    have h2 : Real.sqrt ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * η)) ≤
        Real.sqrt (edgeImConst γMin γMax) / Real.sqrt ((n : ℝ) * Real.sqrt κ) :=
      (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_div edgeImConst_nonneg _)
    have h3 : ((n : ℝ) * η)⁻¹ = Real.sqrt κ * (n : ℝ) ^ (-(ε' / 2)) := by
      dsimp only [η]
      rw [mul_div_assoc', inv_div, ← Real.rpow_one_add' hn_pos.le (by linarith),
        div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]; congr 2; ring
    linarith
  exact ⟨hη_pos, hη_le1, hcd_le, him_le, hΨ_le⟩

private lemma mp_edge_grid_point_small {γMin γMax E κ ε' : ℝ} {n p : ℕ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hn1 : 1 ≤ n) (hp1 : 1 ≤ p)
    (hγ_lo : γMin ≤ (p : ℝ) / n) (hγ_hi : (p : ℝ) / n ≤ γMax)
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 6)
    (hκ_eq : κ = E - marchenkoPasturUpperEdge ((p : ℝ) / n))
    (hκ_lo : (n : ℝ) ^ (-(2 : ℝ) / 3 + ε') ≤ κ)
    (hE_hi : E ≤ marchenkoPasturUpperEdge γMax + 3)
    (hs1' : (2 * Real.sqrt (edgeImConst γMin γMax) / edgeDenomConst γMin) *
      (n : ℝ) ^ (-(5 * ε' / 8)) ≤ 1)
    (hs2' : (2 / edgeDenomConst γMin) * (n : ℝ) ^ (-(3 * ε' / 8)) ≤ 1)
    (him' : (6 * γMax * edgeImConst γMin γMax) * (n : ℝ) ^ (-(ε' / 2)) ≤ 1)
    (he1' : (24 * γMax * edgeImConst γMin γMax / edgeDenomConst γMin) *
      (n : ℝ) ^ (-(3 * ε' / 4)) ≤ 1)
    (he2' : (24 * γMax / edgeDenomConst γMin) * (n : ℝ) ^ (-(ε' / 4)) ≤ 1) :
    let γ : ℝ := (p : ℝ) / n
    let η : ℝ := (n : ℝ) ^ (-(1 : ℝ) + ε' / 2) / Real.sqrt κ
    let w : ℂ := (E : ℂ) + (η : ℂ) * I
    0 < η ∧ η ≤ 1 ∧
    (n : ℝ) ^ ((ε' / 4) / 2) * mpControl 1 γ n w ≤ ‖mpStabilityDenom 1 γ w‖ ∧
    (mpStieltjesScaled 1 γ w).im +
      (n : ℝ) ^ (ε' / 4) * (mpControl 1 γ n w) ^ 2 / ‖mpStabilityDenom 1 γ w‖ <
      (2 * (p : ℝ) * η)⁻¹ := by
  intro γ η w
  set C_im := edgeImConst γMin γMax
  set c_d := edgeDenomConst γMin
  have hCim_nn : 0 ≤ C_im := edgeImConst_nonneg
  have hcd_pos : 0 < c_d := edgeDenomConst_pos hγMin
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp1
  have hκ_pos : 0 < κ := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hκ_lo
  have hsqκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  obtain ⟨hη_pos, hη_le1, hcd_le, him_le, hΨ_le⟩ :=
    mp_edge_grid_estimates hγMin hγ_lo hn1 hε'_pos hε'_le hκ_eq hκ_lo hE_hi
  have hκ34 : (n : ℝ) ^ (-(1 : ℝ) / 2 + 3 * ε' / 4) ≤ (Real.sqrt κ) ^ ((3 : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hκ_lo
      (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul hn_pos.le] at h1
    have h2 : (Real.sqrt κ) ^ ((3 : ℝ) / 2) = κ ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hκ_pos.le]; congr 1; ring
    rw [h2]; exact h1.trans_eq' (by congr 1; ring)
  have hκ32 : (n : ℝ) ^ (-(1 : ℝ) + 3 * ε' / 2) ≤ κ * Real.sqrt κ := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hκ_lo
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_mul hn_pos.le] at h1
    have h2 : κ * Real.sqrt κ = κ ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hκ_pos.le (by norm_num)]; congr 1; ring
    rw [h2]; exact h1.trans_eq' (by congr 1; ring)
  have hsep : (n : ℝ) ^ ((ε' / 4) / 2) * mpControl 1 γ n w ≤ ‖mpStabilityDenom 1 γ w‖ := by
    have ht1 : (n : ℝ) ^ (ε' / 8) * (Real.sqrt C_im / Real.sqrt ((n : ℝ) * Real.sqrt κ)) ≤
        (c_d / 2) * Real.sqrt κ := by
      have hden : Real.sqrt ((n : ℝ) * Real.sqrt κ) * Real.sqrt κ =
          (n : ℝ) ^ ((1 : ℝ) / 2) * (Real.sqrt κ) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_mul hn_pos.le, Real.sqrt_eq_rpow (n : ℝ), mul_assoc]
        congr 1; rw [Real.sqrt_eq_rpow (Real.sqrt κ), ← Real.rpow_add_one hsqκ_pos.ne']
        congr 1; norm_num
      have hden_ge :
          (n : ℝ) ^ (3 * ε' / 4) ≤ Real.sqrt ((n : ℝ) * Real.sqrt κ) * Real.sqrt κ := by
        rw [hden]
        have h1 := mul_le_mul_of_nonneg_left hκ34 (Real.rpow_nonneg hn_pos.le ((1 : ℝ) / 2))
        rw [← Real.rpow_add hn_pos] at h1
        exact h1.trans_eq' (by congr 1; ring)
      rw [mul_div_assoc', div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hn_pos hsqκ_pos))]
      have hmul1 : (n : ℝ) ^ (ε' / 8) * Real.sqrt C_im =
          (c_d / 2) * ((2 * Real.sqrt C_im / c_d) * (n : ℝ) ^ (-(5 * ε' / 8))) *
            (n : ℝ) ^ (3 * ε' / 4) := by
        rw [show (c_d / 2) * ((2 * Real.sqrt C_im / c_d) * (n : ℝ) ^ (-(5 * ε' / 8))) *
          (n : ℝ) ^ (3 * ε' / 4) =
          ((n : ℝ) ^ (-(5 * ε' / 8)) * (n : ℝ) ^ (3 * ε' / 4)) * Real.sqrt C_im by
            field_simp [hcd_pos.ne'], ← Real.rpow_add hn_pos]; congr 2; ring
      calc (n : ℝ) ^ (ε' / 8) * Real.sqrt C_im
          = (c_d / 2) * ((2 * Real.sqrt C_im / c_d) * (n : ℝ) ^ (-(5 * ε' / 8))) *
              (n : ℝ) ^ (3 * ε' / 4) := hmul1
        _ ≤ (c_d / 2) * 1 * (Real.sqrt ((n : ℝ) * Real.sqrt κ) * Real.sqrt κ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs1' (by positivity)) hden_ge
              (Real.rpow_nonneg hn_pos.le _) (by positivity)
        _ = (c_d / 2) * Real.sqrt κ * Real.sqrt ((n : ℝ) * Real.sqrt κ) := by ring
    have ht2 : (n : ℝ) ^ (ε' / 8) * (Real.sqrt κ * (n : ℝ) ^ (-(ε' / 2))) ≤
        (c_d / 2) * Real.sqrt κ := by
      have h1 : (n : ℝ) ^ (ε' / 8) * (Real.sqrt κ * (n : ℝ) ^ (-(ε' / 2))) =
          (c_d / 2) * ((2 / c_d) * (n : ℝ) ^ (-(3 * ε' / 8))) * Real.sqrt κ := by
        rw [show (c_d / 2) * ((2 / c_d) * (n : ℝ) ^ (-(3 * ε' / 8))) * Real.sqrt κ =
          Real.sqrt κ * (n : ℝ) ^ (-(3 * ε' / 8)) by field_simp [hcd_pos.ne'],
          mul_left_comm, ← Real.rpow_add hn_pos]; congr 2; ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2' (by positivity))
        hsqκ_pos.le).trans_eq (by ring)
    have hmul := mul_le_mul_of_nonneg_left hΨ_le (Real.rpow_nonneg hn_pos.le (ε' / 8))
    rw [show (ε' / 4) / 2 = ε' / 8 by ring]
    rw [mul_add] at hmul
    exact hmul.trans ((add_le_add ht1 ht2).trans (by linarith))
  have h2pη_pos : 0 < 2 * (p : ℝ) * η := by positivity
  have h2pη_le : 2 * (p : ℝ) * η ≤ 2 * γMax * ((n : ℝ) * η) := by
    have hp_le : (p : ℝ) ≤ γMax * n := (div_le_iff₀ hn_pos).mp hγ_hi
    nlinarith
  have him_small : (mpStieltjesScaled 1 γ w).im * (2 * (p : ℝ) * η) ≤ 1 / 3 := by
    have h1 : (mpStieltjesScaled 1 γ w).im * (2 * (p : ℝ) * η) ≤
        (2 * γMax * C_im) * ((n : ℝ) * η ^ 2 / Real.sqrt κ) := by
      calc (mpStieltjesScaled 1 γ w).im * (2 * (p : ℝ) * η)
          ≤ (C_im * (η / Real.sqrt κ)) * (2 * γMax * ((n : ℝ) * η)) :=
            mul_le_mul him_le h2pη_le h2pη_pos.le (by positivity)
        _ = (2 * γMax * C_im) * ((n : ℝ) * η ^ 2 / Real.sqrt κ) := by ring
    have h2 : (n : ℝ) * η ^ 2 / Real.sqrt κ ≤ (n : ℝ) ^ (-(ε' / 2)) := by
      have heq : (n : ℝ) * η ^ 2 / Real.sqrt κ =
          (n : ℝ) ^ (-(1 : ℝ) + ε') / (κ * Real.sqrt κ) := by
        dsimp only [η]
        rw [div_pow, Real.sq_sqrt hκ_pos.le, mul_div_assoc', div_div,
          ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_one_add' hn_pos.le (by linarith)]
        congr 2; ring
      rw [heq, div_le_iff₀ (mul_pos hκ_pos hsqκ_pos)]
      have hmul := mul_le_mul_of_nonneg_left hκ32 (Real.rpow_nonneg hn_pos.le (-(ε' / 2)))
      rw [← Real.rpow_add hn_pos] at hmul
      exact hmul.trans_eq' (by congr 1; ring)
    calc (mpStieltjesScaled 1 γ w).im * (2 * (p : ℝ) * η)
        ≤ (2 * γMax * C_im) * (n : ℝ) ^ (-(ε' / 2)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (1 / 3 : ℝ) * ((6 * γMax * C_im) * (n : ℝ) ^ (-(ε' / 2))) := by ring
      _ ≤ 1 / 3 := by linarith
  have herr_small :
      ((n : ℝ) ^ (ε' / 4) * (mpControl 1 γ n w) ^ 2 / ‖mpStabilityDenom 1 γ w‖) *
        (2 * (p : ℝ) * η) ≤ 1 / 3 := by
    have hΨ_nn : 0 ≤ mpControl 1 γ n w :=
      mpControl_nonneg 1 γ n (by simpa [w] using hη_pos.le)
    have hΨ2 : (mpControl 1 γ n w) ^ 2 ≤
        2 * (C_im / ((n : ℝ) * Real.sqrt κ)) + 2 * (κ * (n : ℝ) ^ (-ε')) := by
      have hsq := pow_le_pow_left₀ hΨ_nn hΨ_le 2
      have hab (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      refine hsq.trans ((hab _ _).trans_eq ?_)
      rw [div_pow, Real.sq_sqrt hCim_nn, Real.sq_sqrt (mul_pos hn_pos hsqκ_pos).le,
        mul_pow, Real.sq_sqrt hκ_pos.le, ← Real.rpow_natCast ((n : ℝ) ^ _),
        ← Real.rpow_mul hn_pos.le]
      congr 4; ring
    have hfac_le : (n : ℝ) ^ (ε' / 4) * (2 * (p : ℝ) * η) / ‖mpStabilityDenom 1 γ w‖ ≤
        (2 * γMax / c_d) * ((n : ℝ) ^ (ε' / 4) * ((n : ℝ) * η) / Real.sqrt κ) := by
      calc (n : ℝ) ^ (ε' / 4) * (2 * (p : ℝ) * η) / ‖mpStabilityDenom 1 γ w‖
          ≤ (n : ℝ) ^ (ε' / 4) * (2 * γMax * ((n : ℝ) * η)) / (c_d * Real.sqrt κ) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left h2pη_le (Real.rpow_nonneg hn_pos.le _))
              (mul_pos hcd_pos hsqκ_pos) hcd_le
        _ = (2 * γMax / c_d) * ((n : ℝ) ^ (ε' / 4) * ((n : ℝ) * η) / Real.sqrt κ) := by ring
    have hmain : ((n : ℝ) ^ (ε' / 4) * (mpControl 1 γ n w) ^ 2 / ‖mpStabilityDenom 1 γ w‖) *
          (2 * (p : ℝ) * η) ≤
        (2 * γMax / c_d) * ((n : ℝ) ^ (ε' / 4) * ((n : ℝ) * η) / Real.sqrt κ) *
          (2 * (C_im / ((n : ℝ) * Real.sqrt κ)) + 2 * (κ * (n : ℝ) ^ (-ε'))) := by
      rw [show ((n : ℝ) ^ (ε' / 4) * (mpControl 1 γ n w) ^ 2 / ‖mpStabilityDenom 1 γ w‖) *
          (2 * (p : ℝ) * η) =
        ((n : ℝ) ^ (ε' / 4) * (2 * (p : ℝ) * η) / ‖mpStabilityDenom 1 γ w‖) *
          (mpControl 1 γ n w) ^ 2 by ring]
      exact mul_le_mul hfac_le hΨ2 (sq_nonneg _) (by positivity)
    have hnη : (n : ℝ) * η = (n : ℝ) ^ (ε' / 2) / Real.sqrt κ := by
      dsimp only [η]; rw [mul_div_assoc', ← Real.rpow_one_add' hn_pos.le (by linarith)]
      congr 2; ring
    have hp1' : (2 * γMax / c_d) * ((n : ℝ) ^ (ε' / 4) * ((n : ℝ) * η) / Real.sqrt κ) *
        (2 * (C_im / ((n : ℝ) * Real.sqrt κ))) ≤ 1 / 6 := by
      have heq : ((n : ℝ) ^ (ε' / 4) * ((n : ℝ) * η) / Real.sqrt κ) *
          (1 / ((n : ℝ) * Real.sqrt κ)) =
          (n : ℝ) ^ (-(1 : ℝ) + 3 * ε' / 4) / (κ * Real.sqrt κ) := by
        rw [hnη]
        have hpow : (n : ℝ) ^ (ε' / 4) * (n : ℝ) ^ (ε' / 2) / (n : ℝ) =
            (n : ℝ) ^ (-(1 : ℝ) + 3 * ε' / 4) := by
          rw [← Real.rpow_add hn_pos, div_eq_mul_inv, ← Real.rpow_neg_one,
            ← Real.rpow_add hn_pos]; congr 1; ring
        rw [← hpow]
        have hsq3 : Real.sqrt κ * Real.sqrt κ * Real.sqrt κ = κ * Real.sqrt κ := by
          rw [Real.mul_self_sqrt hκ_pos.le]
        rw [← hsq3]; field_simp [hn_pos.ne', hsqκ_pos.ne']
      have hbd1 : (n : ℝ) ^ (-(1 : ℝ) + 3 * ε' / 4) / (κ * Real.sqrt κ) ≤
          (n : ℝ) ^ (-(3 * ε' / 4)) := by
        rw [div_le_iff₀ (mul_pos hκ_pos hsqκ_pos)]
        have hmul := mul_le_mul_of_nonneg_left hκ32 (Real.rpow_nonneg hn_pos.le (-(3 * ε' / 4)))
        rw [← Real.rpow_add hn_pos] at hmul
        exact hmul.trans_eq' (by congr 1; ring)
      have hrew : (2 * γMax / c_d) * ((n : ℝ) ^ (ε' / 4) * ((n : ℝ) * η) / Real.sqrt κ) *
          (2 * (C_im / ((n : ℝ) * Real.sqrt κ))) =
          (4 * γMax * C_im / c_d) *
            (((n : ℝ) ^ (ε' / 4) * ((n : ℝ) * η) / Real.sqrt κ) *
              (1 / ((n : ℝ) * Real.sqrt κ))) := by ring
      rw [hrew, heq]
      calc (4 * γMax * C_im / c_d) * ((n : ℝ) ^ (-(1 : ℝ) + 3 * ε' / 4) / (κ * Real.sqrt κ))
          ≤ (4 * γMax * C_im / c_d) * (n : ℝ) ^ (-(3 * ε' / 4)) :=
            mul_le_mul_of_nonneg_left hbd1 (by positivity)
        _ = (1 / 6 : ℝ) * ((24 * γMax * C_im / c_d) * (n : ℝ) ^ (-(3 * ε' / 4))) := by ring
        _ ≤ 1 / 6 := by linarith
    have hp2' : (2 * γMax / c_d) * ((n : ℝ) ^ (ε' / 4) * ((n : ℝ) * η) / Real.sqrt κ) *
        (2 * (κ * (n : ℝ) ^ (-ε'))) ≤ 1 / 6 := by
      have heq : (2 * γMax / c_d) * ((n : ℝ) ^ (ε' / 4) * ((n : ℝ) * η) / Real.sqrt κ) *
          (2 * (κ * (n : ℝ) ^ (-ε'))) =
          (1 / 6 : ℝ) * ((24 * γMax / c_d) * (n : ℝ) ^ (-(ε' / 4))) := by
        rw [hnη]
        have hpow : (n : ℝ) ^ (ε' / 4) * (n : ℝ) ^ (ε' / 2) * (n : ℝ) ^ (-ε') =
            (n : ℝ) ^ (-(ε' / 4)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
        have hsq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ_pos.le
        calc (2 * γMax / c_d) * ((n : ℝ) ^ (ε' / 4) * ((n : ℝ) ^ (ε' / 2) / Real.sqrt κ) /
              Real.sqrt κ) * (2 * (κ * (n : ℝ) ^ (-ε')))
            = (4 * γMax / c_d) * (κ / (Real.sqrt κ * Real.sqrt κ)) *
                ((n : ℝ) ^ (ε' / 4) * (n : ℝ) ^ (ε' / 2) * (n : ℝ) ^ (-ε')) := by ring
          _ = (4 * γMax / c_d) * 1 * (n : ℝ) ^ (-(ε' / 4)) := by
              rw [hsq, div_self hκ_pos.ne', hpow]
          _ = _ := by ring
      rw [heq]; linarith
    rw [mul_add] at hmain; linarith
  have hstrict : (mpStieltjesScaled 1 γ w).im +
      (n : ℝ) ^ (ε' / 4) * (mpControl 1 γ n w) ^ 2 / ‖mpStabilityDenom 1 γ w‖ <
      (2 * (p : ℝ) * η)⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ h2pη_pos, add_mul]; linarith
  exact ⟨hη_pos, hη_le1, hsep, hstrict⟩

/-- **Sharp upper-edge no-eigenvalue bound** for any `IsSampleCovarianceDataEnsemble`:
for every `ε > 0`, `D > 0`, and aspect-ratio bounds `0 < γMin ≤ pDim n / n ≤ γMax`,
`P(λ_max(X Xᴴ) > marchenkoPasturUpperEdge (pDim n / n) + n ^ (-2/3 + ε)) ≤ n⁻ᴰ`
for all sufficiently large `n`. -/
theorem sampleCovariance_upperEdge_eigenvalue_bound {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {pDim : ℕ → ℕ} {X : ∀ n, Ω n → Matrix (Fin (pDim n)) (Fin n) ℂ}
    {γMin γMax ε D : ℝ} {μ : ℕ → ℝ}
    (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hdata : IsSampleCovarianceDataEnsemble P pDim X μ)
    (hγ_bounds : ∀ n ≥ 1, γMin ≤ (pDim n : ℝ) / n ∧ (pDim n : ℝ) / n ≤ γMax)
    (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
      (P n).real {ω : Ω n | ∃ hp : 0 < pDim n,
        marchenkoPasturUpperEdge ((pDim n : ℝ) / n) + (n : ℝ) ^ (-(2 : ℝ) / 3 + ε) <
          (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
            ⟨0, by simpa using hp⟩} ≤ (n : ℝ) ^ (-D) := by
  let ε' : ℝ := min ε (1 / 6)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ 1 / 6 := min_le_right _ _
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  let M : ℝ := marchenkoPasturUpperEdge γMax + 2
  have hM_ge3 : 3 ≤ M := by dsimp only [M]; linarith [one_le_marchenkoPasturUpperEdge γMax]
  let τ : ℝ := min (ε' / 4) (min (1 / 4) ((M + 2)⁻¹))
  have hτ_pos : 0 < τ := lt_min (by linarith) (lt_min (by norm_num) (inv_pos.mpr (by linarith)))
  have hτ_lt1 : τ < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hτ_inv : M + 2 ≤ τ⁻¹ := by
    rw [← inv_inv (M + 2)]
    exact inv_anti₀ hτ_pos ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N_coarse, hNc1, hcoarse⟩ :=
    PaperLib.ProbabilityTheory.sampleCovariance_coarse_spectralNorm_bound
      hγMin hγ_le hdata hγ_bounds (show (0 : ℝ) < 2 by norm_num)
      (show 0 < D + 1 by linarith)
  obtain ⟨N_ll, hNll1, hlaw⟩ := sampleCovariance_local_marchenko_pastur_law
    hγMin hγ_le hdata hγ_bounds ⟨hτ_pos, hτ_lt1⟩ (show 0 < ε' / 4 by linarith)
    (show 0 < D + 2 by linarith)
  obtain ⟨N_dom, _, hN_dom⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := Real.sqrt (M + 1)) (α := ε' / 4) (by linarith)
  obtain ⟨N_s1, _, hN_s1⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 2 * Real.sqrt (edgeImConst γMin γMax) / edgeDenomConst γMin)
    (α := 5 * ε' / 8) (by linarith)
  obtain ⟨N_s2, _, hN_s2⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 2 / edgeDenomConst γMin) (α := 3 * ε' / 8) (by linarith)
  obtain ⟨N_im, _, hN_im⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 6 * γMax * edgeImConst γMin γMax) (α := ε' / 2) (by linarith)
  obtain ⟨N_e1, _, hN_e1⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 24 * γMax * edgeImConst γMin γMax / edgeDenomConst γMin)
    (α := 3 * ε' / 4) (by linarith)
  obtain ⟨N_e2, _, hN_e2⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 24 * γMax / edgeDenomConst γMin) (α := ε' / 4) (by linarith)
  let C_K : ℝ := (M + 1) * Real.sqrt (M + 1) + 2
  obtain ⟨N_sum, _, hN_sum⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := C_K + 1) (α := 1) one_pos
  let N₀ : ℕ := max (max (max N_coarse N_ll) (max N_dom N_s1))
    (max (max N_s2 N_im) (max (max N_e1 N_e2) N_sum))
  have hN₀1 : 1 ≤ N₀ := le_trans hNc1 (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨N₀, hN₀1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans hN₀1 hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hp1 : 1 ≤ pDim n := ((isSampleCovarianceDataEnsemble_def P pDim X μ).mp hdata n hn1).1
  have hp_pos : (0 : ℝ) < pDim n := Nat.cast_pos.mpr hp1
  obtain ⟨hγ_lo, hγ_hi⟩ := hγ_bounds n hn1
  set γ : ℝ := (pDim n : ℝ) / n
  have haU_le : marchenkoPasturUpperEdge γ ≤ marchenkoPasturUpperEdge γMax := by
    rw [marchenkoPasturUpperEdge_def, marchenkoPasturUpperEdge_def]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_sqrt hγ_hi]) 2
  have hn_coarse : N_coarse ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) hn
  have hn_ll : N_ll ≤ n := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_max_left _ _))) hn
  have hdom' : Real.sqrt (M + 1) * (n : ℝ) ^ (-(ε' / 4)) ≤ 1 := hN_dom n
    (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hn)
  have hs1' := hN_s1 n
    (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hn)
  have hs2' := hN_s2 n
    (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn)
  have him' := hN_im n
    (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hn)
  have he1' := hN_e1 n (le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn)
  have he2' := hN_e2 n (le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn)
  have hsum' : (C_K + 1) * (n : ℝ) ^ (-(1 : ℝ)) ≤ 1 := hN_sum n
    (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn)
  let E₀ : ℝ := marchenkoPasturUpperEdge γ + (n : ℝ) ^ (-(2 : ℝ) / 3 + ε')
  have hE₀_le_M : E₀ ≤ M := by
    have hpow1 : (n : ℝ) ^ (-(2 : ℝ) / 3 + ε') ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)
    dsimp only [E₀, M]; linarith
  let δ : ℝ := (n : ℝ) ^ (-(1 : ℝ) + ε' / 2) / Real.sqrt (M + 1)
  have hδ_pos : 0 < δ := div_pos (Real.rpow_pos_of_pos hn_pos _) (Real.sqrt_pos.mpr (by linarith))
  have hδ_le1 : δ ≤ 1 := by
    dsimp only [δ]
    rw [div_le_one (Real.sqrt_pos.mpr (by linarith))]
    exact (Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)).trans
      (Real.one_le_sqrt.mpr (by linarith))
  let K : ℕ := Nat.ceil ((M - E₀) / δ) + 1
  let Egrid : ℕ → ℝ := fun j ↦ E₀ + (j : ℝ) * δ
  let κgrid : ℕ → ℝ := fun j ↦ Egrid j - marchenkoPasturUpperEdge γ
  let ηgrid : ℕ → ℝ := fun j ↦ (n : ℝ) ^ (-(1 : ℝ) + ε' / 2) / Real.sqrt (κgrid j)
  let wgrid : ℕ → ℂ := fun j ↦ (Egrid j : ℂ) + (ηgrid j : ℂ) * I
  have hK_le : (K : ℝ) ≤ C_K * n := by
    have h1 : (K : ℝ) ≤ (M - E₀) / δ + 2 := by
      dsimp only [K]; push_cast
      linarith [Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hE₀_le_M) hδ_pos.le)]
    have h2 : (M - E₀) / δ ≤ (M + 1) * Real.sqrt (M + 1) * n := by
      have hME : M - E₀ ≤ M + 1 := by
        dsimp only [E₀]; linarith [one_le_marchenkoPasturUpperEdge γ,
          Real.rpow_nonneg hn_pos.le (-(2 : ℝ) / 3 + ε')]
      have hinv : ((n : ℝ) ^ (-(1 : ℝ) + ε' / 2))⁻¹ ≤ n := by
        rw [← Real.rpow_neg hn_pos.le]
        exact (Real.rpow_le_rpow_of_exponent_le hn_ge1
          (by linarith : -(-(1 : ℝ) + ε' / 2) ≤ 1)).trans_eq (Real.rpow_one _)
      dsimp only [δ]; rw [div_div_eq_mul_div, div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hME (Real.sqrt_nonneg _)) hinv
        (inv_nonneg.mpr (Real.rpow_nonneg hn_pos.le _)) (by positivity)
    dsimp only [C_K]; nlinarith
  have hgrid_bounds (j : ℕ) (hj : j < K) :
      (n : ℝ) ^ (-(2 : ℝ) / 3 + ε') ≤ κgrid j ∧
      Egrid j ≤ marchenkoPasturUpperEdge γMax + 3 ∧ δ ≤ ηgrid j := by
    have hκ_lo : (n : ℝ) ^ (-(2 : ℝ) / 3 + ε') ≤ κgrid j := by
      dsimp only [κgrid, Egrid, E₀]
      linarith [mul_nonneg (Nat.cast_nonneg j) hδ_pos.le]
    have hE_hi : Egrid j ≤ marchenkoPasturUpperEdge γMax + 3 := by
      have hj_le : (j : ℝ) ≤ (M - E₀) / δ + 1 :=
        (by exact_mod_cast Nat.le_of_lt_succ hj : (j : ℝ) ≤ Nat.ceil ((M - E₀) / δ)).trans
          (Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hE₀_le_M) hδ_pos.le)).le
      have hm := mul_le_mul_of_nonneg_right hj_le hδ_pos.le
      rw [add_mul, div_mul_cancel₀ _ hδ_pos.ne', one_mul] at hm
      dsimp only [Egrid, M] at *; linarith
    have hκ_hi : κgrid j ≤ M + 1 := by
      dsimp only [κgrid, M]; linarith [one_le_marchenkoPasturUpperEdge γ]
    have hδ_le_η : δ ≤ ηgrid j := by
      dsimp only [δ, ηgrid]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _)
        (Real.sqrt_pos.mpr (lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hκ_lo))
        (Real.sqrt_le_sqrt hκ_hi)
    exact ⟨hκ_lo, hE_hi, hδ_le_η⟩
  have hfail_grid (j : ℕ) (hj : j < K) :
      (P n).real {ω : Ω n |
        (2 * (pDim n : ℝ) * ηgrid j)⁻¹ ≤
          (((pDim n : ℂ)⁻¹) * (sampleCovResolvent (X n ω) (wgrid j)).trace).im} ≤
      (n : ℝ) ^ (-(D + 2)) := by
    obtain ⟨hκ_lo, hE_hi, hδ_le_η⟩ := hgrid_bounds j hj
    obtain ⟨hη_pos, hη_le1, hsep, hstrict⟩ := mp_edge_grid_point_small hγMin hγ_le hn1 hp1
      hγ_lo hγ_hi hε'_pos hε'_le rfl hκ_lo hE_hi hs1' hs2' him' he1' he2'
    have hw_mem : wgrid j ∈ mpSpectralDomain n τ := by
      rw [mpSpectralDomain_def]
      have him : (wgrid j).im = ηgrid j := by simp [wgrid]
      have hre : (wgrid j).re = Egrid j := by simp [wgrid]
      have hκ_pos : 0 < κgrid j := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hκ_lo
      have hE_ge1 : 1 ≤ Egrid j := by
        dsimp only [κgrid] at hκ_pos; linarith [one_le_marchenkoPasturUpperEdge γ]
      have hnl : Egrid j ≤ ‖wgrid j‖ := by rw [← hre]; exact Complex.re_le_norm _
      have hnh : ‖wgrid j‖ ≤ Egrid j + ηgrid j := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I,
          mul_one, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
      have hτ_le_ε4 : τ ≤ ε' / 4 := min_le_left _ _
      have hτ_le_14 : τ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
      refine ⟨by rw [him]; exact hη_pos, by linarith, by dsimp only [M] at hτ_inv; linarith, ?_,
        by rw [him]; linarith⟩
      rw [him]
      have hpow_le : (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ (n : ℝ) ^ (-(1 : ℝ) + ε' / 4) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      have hmul : (n : ℝ) ^ (-(1 : ℝ) + ε' / 4) =
          (Real.sqrt (M + 1) * (n : ℝ) ^ (-(ε' / 4))) * δ := by
        dsimp only [δ]
        have hsq_ne : Real.sqrt (M + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        rw [show (Real.sqrt (M + 1) * (n : ℝ) ^ (-(ε' / 4))) *
            ((n : ℝ) ^ (-(1 : ℝ) + ε' / 2) / Real.sqrt (M + 1)) =
            (n : ℝ) ^ (-(ε' / 4)) * (n : ℝ) ^ (-(1 : ℝ) + ε' / 2) by field_simp [hsq_ne],
          ← Real.rpow_add hn_pos]
        congr 1; ring
      exact hpow_le.trans ((hmul ▸ mul_le_mul_of_nonneg_right hdom' hδ_pos.le).trans
        (by simpa using hδ_le_η))
    have hll := hlaw n hn_ll hw_mem
    refine (measureReal_mono ?_).trans hll
    intro ω hω hGood
    have hdiff := (Complex.abs_im_le_norm _).trans (hGood.2.2.2 hsep)
    rw [Complex.sub_im] at hdiff
    linarith [(abs_le.mp hdiff).2, Set.mem_ofPred.mp hω]
  let Coarse : Set (Ω n) := {ω : Ω n | ∃ hp : 0 < pDim n,
    M < (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
      ⟨0, by simpa using hp⟩}
  have hsub : {ω : Ω n | ∃ hp : 0 < pDim n,
      marchenkoPasturUpperEdge γ + (n : ℝ) ^ (-(2 : ℝ) / 3 + ε) <
        (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
          ⟨0, by simpa using hp⟩} ⊆
      Coarse ∪ ⋃ j ∈ Finset.range K, {ω : Ω n |
        (2 * (pDim n : ℝ) * ηgrid j)⁻¹ ≤
          (((pDim n : ℂ)⁻¹) * (sampleCovResolvent (X n ω) (wgrid j)).trace).im} := by
    intro ω ⟨hp, hgt⟩
    by_cases hC : ω ∈ Coarse
    · exact Or.inl hC
    · refine Or.inr ?_
      set lam := (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
        ⟨0, by simpa using hp⟩
      have hlam_le : lam ≤ M := by
        by_contra hlt; push Not at hlt; exact hC ⟨hp, hlt⟩
      have hlam_gt : E₀ < lam := by
        have hpow_le : (n : ℝ) ^ (-(2 : ℝ) / 3 + ε') ≤ (n : ℝ) ^ (-(2 : ℝ) / 3 + ε) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        dsimp only [E₀]; linarith
      let j : ℕ := Nat.floor ((lam - E₀) / δ)
      have hj_lt : j < K := by
        have h1 : j ≤ Nat.ceil ((M - E₀) / δ) :=
          Nat.floor_le_of_le
            ((div_le_div_of_nonneg_right (by linarith) hδ_pos.le).trans (Nat.le_ceil _))
        omega
      obtain ⟨_, _, hδ_le_η⟩ := hgrid_bounds j hj_lt
      have hηj_pos : 0 < ηgrid j := lt_of_lt_of_le hδ_pos hδ_le_η
      have hclose : |lam - Egrid j| ≤ ηgrid j := by
        have h1 : (j : ℝ) * δ ≤ lam - E₀ :=
          (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg (by linarith) hδ_pos.le))
        have h2 : lam - E₀ < ((j : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one _)
        rw [abs_le]; dsimp only [Egrid]; constructor <;> linarith
      have htr := PaperLib.Matrix.inv_two_mul_im_le_im_trace_of_abs_eigenvalues₀_le
        (X n ω) hp hηj_pos hclose
      have him_eq : (((pDim n : ℂ)⁻¹) * (sampleCovResolvent (X n ω) (wgrid j)).trace).im =
          (pDim n : ℝ)⁻¹ * ((sampleCovResolvent (X n ω) (wgrid j)).trace).im := by
        rw [show ((pDim n : ℂ)⁻¹) = (((pDim n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.im_ofReal_mul]
      refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
      rw [Set.mem_ofPred_eq, him_eq,
        show (2 * (pDim n : ℝ) * ηgrid j)⁻¹ = (pDim n : ℝ)⁻¹ * (2 * ηgrid j)⁻¹ by ring]
      exact mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hp_pos.le)
  have h1 : (P n).real {ω : Ω n | ∃ hp : 0 < pDim n,
        marchenkoPasturUpperEdge γ + (n : ℝ) ^ (-(2 : ℝ) / 3 + ε) <
          (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
            ⟨0, by simpa using hp⟩} ≤
      (P n).real Coarse + ∑ j ∈ Finset.range K, (P n).real {ω : Ω n |
        (2 * (pDim n : ℝ) * ηgrid j)⁻¹ ≤
          (((pDim n : ℂ)⁻¹) * (sampleCovResolvent (X n ω) (wgrid j)).trace).im} :=
    (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_le_sum_of_subset_biUnion (Set.Subset.refl _))))
  have hCoarse_le : (P n).real Coarse ≤ (n : ℝ) ^ (-(D + 1)) := hcoarse n hn_coarse
  have hadd1 : (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D) = (n : ℝ) ^ (-(D + 1)) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hadd2 : (n : ℝ) * (n : ℝ) ^ (-(D + 2)) = (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D) := by
    rw [← Real.rpow_one_add' hn_pos.le (by linarith), ← Real.rpow_add hn_pos]; congr 1; ring
  calc (P n).real {ω : Ω n | ∃ hp : 0 < pDim n,
          marchenkoPasturUpperEdge γ + (n : ℝ) ^ (-(2 : ℝ) / 3 + ε) <
            (Matrix.isHermitian_mul_conjTranspose_self (X n ω)).eigenvalues₀
              ⟨0, by simpa using hp⟩}
      ≤ (n : ℝ) ^ (-(D + 1)) + ∑ _j ∈ Finset.range K, (n : ℝ) ^ (-(D + 2)) :=
        h1.trans (add_le_add hCoarse_le
          (Finset.sum_le_sum fun j hj ↦ hfail_grid j (Finset.mem_range.mp hj)))
    _ = (n : ℝ) ^ (-(D + 1)) + (K : ℝ) * (n : ℝ) ^ (-(D + 2)) := by simp
    _ ≤ (n : ℝ) ^ (-(D + 1)) + (C_K * n) * (n : ℝ) ^ (-(D + 2)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hn_pos.le _))
    _ = ((C_K + 1) * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ (-D) := by
        rw [← hadd1, mul_assoc C_K, hadd2]; ring
    _ ≤ 1 * (n : ℝ) ^ (-D) := mul_le_mul_of_nonneg_right hsum' (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-D) := one_mul _

end UpperEdgeBound

end ProbabilityTheory
