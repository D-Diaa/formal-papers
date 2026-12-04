module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeObsDeriv

/-!
# Deterministic and Good-Resolvent Bounds for Smooth Edge Observables

Applies the product/composition calculus from `EdgeObsDeriv` and the resolvent derivative
bounds from `EdgeGreenDeriv` to obtain:

* `ProbabilityTheory.exists_bound_iteratedDeriv_edgeSmoothObs_det` (`m ≤ 5`, `O(η^{-m})`) and
  `ProbabilityTheory.exists_bound_iteratedDeriv_edgeObsPartial_det` (`m ≤ 2`, `O(η^{-m})`).
* `ProbabilityTheory.exists_bound_edgeSmoothObs_good_diag` (`m = 2, 3` on `IsGoodEdgeResolvent`).
* `ProbabilityTheory.exists_bound_edgeSmoothObs_good_offDiag` (`m = 3, 4, 5` with explicit
  `12/π · Im(G_a - G_b)` leading term and `O(Ψ²)` remainder).
* `ProbabilityTheory.exists_bound_edgeObsPartial_good` (`m = 0, 1, 2` on `IsGoodEdgeResolvent`).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ContDiff Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

section EdgeObservableBounds

private lemma abs_iteratedDeriv_edgeCountSmooth_det {N : ℕ} (x : UpperTri N → ℝ) (p : UpperTri N)
    (a b η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (t : ℝ) :
    ∀ j, 1 ≤ j → j ≤ 5 →
      |iteratedDeriv j (fun s ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s))
        a b η) t| ≤ (48 * η⁻¹) ^ j := by
  intro j hj1 hj5
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hfun : (fun s : ℝ ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s)) a b η) =
      fun s ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p 0) +
        s • Matrix.symmElementary p.1.1 p.1.2) a b η :=
    funext fun s ↦ by rw [symmMatrixOfUpper_update_eq]
  rw [hfun]
  set A := symmMatrixOfUpper N (Function.update x p 0)
  have hA : A.IsHermitian := isHermitian_symmMatrixOfUpper N _
  have hAT : Aᵀ = A := transpose_symmMatrixOfUpper N _
  have hB : (Matrix.symmElementary p.1.1 p.1.2).IsHermitian :=
    Matrix.isHermitian_symmElementary p.1.1 p.1.2
  have hBn : ‖Matrix.symmElementary p.1.1 p.1.2‖ = 1 :=
    Matrix.l2_opNorm_symmElementary_eq_one p.1.1 p.1.2
  have hza : (((a : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
  have hzb : (((b : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
  have him_a : |(((a : ℂ) + (η : ℂ) * I)).im| = η := by simp [abs_of_pos hη]
  have him_b : |(((b : ℂ) + (η : ℂ) * I)).im| = η := by simp [abs_of_pos hη]
  have hRa := Matrix.abs_iteratedDeriv_perturbedResolvent_apply_im_le hA hB hza m t p.1.1 p.1.2
  have hRb := Matrix.abs_iteratedDeriv_perturbedResolvent_apply_im_le hA hB hzb m t p.1.1 p.1.2
  rw [hBn, one_pow, mul_one, him_a] at hRa
  rw [hBn, one_pow, mul_one, him_b] at hRb
  have hfac : (m.factorial : ℝ) ≤ 24 := by
    have hm4 : m ≤ 4 := by omega
    interval_cases m <;> norm_num
  have hηinv : 1 ≤ η⁻¹ := one_le_inv₀ hη |>.mpr hη1
  have hpow48 : (48 : ℝ) ≤ 48 ^ (m + 1) := by
    calc (48 : ℝ) = 48 ^ 1 := (pow_one 48).symm
      _ ≤ 48 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hdiff : |iteratedDeriv m (fun s ↦ (Matrix.perturbedResolvent A
        (Matrix.symmElementary p.1.1 p.1.2) ((a : ℂ) + (η : ℂ) * I) s p.1.1 p.1.2).im) t -
      iteratedDeriv m (fun s ↦ (Matrix.perturbedResolvent A
        (Matrix.symmElementary p.1.1 p.1.2) ((b : ℂ) + (η : ℂ) * I) s p.1.1 p.1.2).im) t| ≤
      48 * η⁻¹ ^ (m + 1) := by
    have htri := abs_sub_le_add_of_abs_le hRa hRb
    have hpos : 0 ≤ η⁻¹ ^ (m + 1) := by positivity
    nlinarith
  have hpi2 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
  have hpi1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  by_cases hp : p.1.1 = p.1.2
  · rw [hp] at hdiff ⊢
    rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_diag hA hη p.1.2 m t, abs_mul,
      abs_of_pos (inv_pos.mpr Real.pi_pos)]
    calc Real.pi⁻¹ * _ ≤ 1 * (48 * η⁻¹ ^ (m + 1)) :=
          mul_le_mul hpi1 hdiff (abs_nonneg _) zero_le_one
      _ = 48 * η⁻¹ ^ (m + 1) := one_mul _
      _ ≤ 48 ^ (m + 1) * η⁻¹ ^ (m + 1) := mul_le_mul_of_nonneg_right hpow48 (by positivity)
      _ = (48 * η⁻¹) ^ (m + 1) := (mul_pow 48 η⁻¹ (m + 1)).symm
  · rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_offDiag hA hAT hη hp m t, abs_mul,
      abs_of_pos (div_pos (by norm_num) Real.pi_pos)]
    calc (2 / Real.pi) * _ ≤ 1 * (48 * η⁻¹ ^ (m + 1)) :=
          mul_le_mul hpi2 hdiff (abs_nonneg _) zero_le_one
      _ = 48 * η⁻¹ ^ (m + 1) := one_mul _
      _ ≤ 48 ^ (m + 1) * η⁻¹ ^ (m + 1) := mul_le_mul_of_nonneg_right hpow48 (by positivity)
      _ = (48 * η⁻¹) ^ (m + 1) := (mul_pow 48 η⁻¹ (m + 1)).symm

private lemma comp_good_three {φ h : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hh : ContDiff ℝ ∞ h)
    {t M Ψ : ℝ} (hM : 1 ≤ M) (hΨ0 : 0 < Ψ) (hΨhi : Ψ ≤ 1 / 16)
    (hφ_bd : ∀ j ≤ 3, |iteratedDeriv j φ (h t)| ≤ M)
    (hh1 : |iteratedDeriv 1 h t| ≤ 20 * Ψ) (hh2 : |iteratedDeriv 2 h t| ≤ 20 * Ψ)
    (hh3 : |iteratedDeriv 3 h t| ≤ 40) :
    |φ (h t)| ≤ 50 * M ∧
    |iteratedDeriv 1 (fun s ↦ φ (h s)) t| ≤ 50 * M * Ψ ∧
    |iteratedDeriv 2 (fun s ↦ φ (h s)) t| ≤ 50 * M * Ψ ∧
    |iteratedDeriv 3 (fun s ↦ φ (h s)) t| ≤ 50 * M := by
  have hM0 : 0 ≤ M := by linarith
  have hφ0 : |φ (h t)| ≤ M := by simpa [iteratedDeriv_zero] using hφ_bd 0 (by omega)
  have hφ1 := hφ_bd 1 (by omega)
  have hφ2 := hφ_bd 2 (by omega)
  have hφ3 := hφ_bd 3 (by omega)
  have h1 : |iteratedDeriv 1 (fun s ↦ φ (h s)) t| ≤ 50 * M * Ψ := by
    rw [jeIteratedDeriv_comp_one hφ hh t, abs_mul]
    nlinarith [mul_le_mul hφ1 hh1 (abs_nonneg _) hM0]
  have h2 : |iteratedDeriv 2 (fun s ↦ φ (h s)) t| ≤ 50 * M * Ψ := by
    rw [jeIteratedDeriv_comp_two hφ hh t]
    have t1 : |iteratedDeriv 2 φ (h t) * iteratedDeriv 1 h t ^ 2| ≤ 400 * M * Ψ ^ 2 := by
      rw [abs_mul, abs_pow]
      have hp := pow_le_pow_left₀ (abs_nonneg _) hh1 2
      have hm := mul_le_mul hφ2 hp (by positivity) hM0
      nlinarith
    have t2 : |iteratedDeriv 1 φ (h t) * iteratedDeriv 2 h t| ≤ 20 * M * Ψ := by
      rw [abs_mul]; nlinarith [mul_le_mul hφ1 hh2 (abs_nonneg _) hM0]
    have htri := abs_add_le (iteratedDeriv 2 φ (h t) * iteratedDeriv 1 h t ^ 2)
      (iteratedDeriv 1 φ (h t) * iteratedDeriv 2 h t)
    have h400 : 400 * Ψ ^ 2 ≤ 25 * Ψ := by nlinarith
    nlinarith
  have h3 : |iteratedDeriv 3 (fun s ↦ φ (h s)) t| ≤ 50 * M := by
    rw [jeIteratedDeriv_comp_three hφ hh t]
    have hΨ2 : Ψ ^ 2 ≤ 1 / 256 := by nlinarith
    have hΨ3 : Ψ ^ 3 ≤ 1 / 4096 := by nlinarith [sq_nonneg Ψ]
    have t1 : |iteratedDeriv 3 φ (h t) * iteratedDeriv 1 h t ^ 3| ≤ 2 * M := by
      rw [abs_mul, abs_pow]
      have hm := mul_le_mul hφ3 (pow_le_pow_left₀ (abs_nonneg _) hh1 3) (by positivity) hM0
      nlinarith
    have t2 : |3 * iteratedDeriv 2 φ (h t) * iteratedDeriv 1 h t * iteratedDeriv 2 h t| ≤
        5 * M := by
      have hm := abs_cmul3_le (c := 3) (by norm_num) hM0 (by positivity) hφ2 hh1 hh2
      have h1200 : 3 * M * (20 * Ψ) * (20 * Ψ) = 1200 * M * Ψ ^ 2 := by ring
      nlinarith
    have t3 : |iteratedDeriv 1 φ (h t) * iteratedDeriv 3 h t| ≤ 40 * M := by
      rw [abs_mul]; nlinarith [mul_le_mul hφ1 hh3 (abs_nonneg _) hM0]
    exact (abs_add3_le t1 t2 t3).trans (by linarith)
  exact ⟨by linarith, h1, h2, h3⟩

/-- Deterministic `O(η^{-m})` bound (`m ≤ 5`) on coordinate derivatives of `edgeSmoothObs`, valid
everywhere on matrix space for `0 < η ≤ 1`. -/
theorem exists_bound_iteratedDeriv_edgeSmoothObs_det (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N : ℕ} (x : UpperTri N → ℝ) (p : UpperTri N)
      (a : Fin k → ℝ) (b η : ℝ), 0 < η → η ≤ 1 → ∀ (t : ℝ) (m : ℕ), m ≤ 5 →
        |iteratedDeriv m (fun s ↦ edgeSmoothObs a b η (Function.update x p s)) t| ≤
          C * η⁻¹ ^ m := by
  obtain ⟨M, hM, hM_bd⟩ := exists_bound_chiCutoff_derivs
  refine ⟨(32 * (52 * M)) ^ k * 48 ^ 5, ?_, fun {N} x p a b η hη hη1 t m hm ↦ ?_⟩
  · have h1 : (1 : ℝ) ≤ (32 * (52 * M)) ^ k := one_le_pow₀ (by linarith)
    nlinarith [show (1 : ℝ) ≤ 48 ^ 5 by norm_num]
  · have hfun : (fun s : ℝ ↦ edgeSmoothObs a b η (Function.update x p s)) =
        fun s ↦ ∏ r : Fin k, chiCutoff r.val
          (edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s)) (a r) b η) :=
      funext fun s ↦ by rw [edgeSmoothObs_def, edgeObs_def]
    rw [hfun]
    have hηinv : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
    have hα : 1 ≤ 48 * η⁻¹ := by linarith
    have hcd : ∀ r ∈ (Finset.univ : Finset (Fin k)), ContDiff ℝ ∞ (fun s : ℝ ↦ chiCutoff r.val
        (edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s)) (a r) b η)) := fun r _ ↦ by
      have heq : (fun s : ℝ ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s))
          (a r) b η) = fun s ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p 0) +
          s • Matrix.symmElementary p.1.1 p.1.2) (a r) b η :=
        funext fun s ↦ by rw [symmMatrixOfUpper_update_eq]
      exact (contDiff_chiCutoff r.val).comp (heq ▸ contDiff_edgeCountSmooth_perturbed
        (isHermitian_symmMatrixOfUpper N _) (Matrix.isHermitian_symmElementary _ _) hη)
    have hbd : ∀ r ∈ (Finset.univ : Finset (Fin k)), ∀ j ≤ 5,
        |iteratedDeriv j (fun s ↦ chiCutoff r.val
          (edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s)) (a r) b η)) t| ≤
        (52 * M) * (48 * η⁻¹) ^ j := fun r _ j hj ↦ by
      have heq : (fun s : ℝ ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s))
          (a r) b η) = fun s ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p 0) +
          s • Matrix.symmElementary p.1.1 p.1.2) (a r) b η :=
        funext fun s ↦ by rw [symmMatrixOfUpper_update_eq]
      exact abs_iteratedDeriv_comp_le_scale (contDiff_chiCutoff r.val)
        (heq ▸ contDiff_edgeCountSmooth_perturbed (isHermitian_symmMatrixOfUpper N _)
          (Matrix.isHermitian_symmElementary _ _) hη) hM hα
        (fun i hi ↦ hM_bd r.val _ i (by omega))
        (abs_iteratedDeriv_edgeCountSmooth_det x p (a r) b η hη hη1 t) j hj
    have hprod := abs_iteratedDeriv_prod_le_scale Finset.univ _ (by positivity) hα hcd hbd m hm
    rw [Finset.card_univ, Fintype.card_fin, mul_pow 48 η⁻¹ m] at hprod
    have h48 : (48 : ℝ) ^ m ≤ 48 ^ 5 := pow_le_pow_right₀ (by norm_num) hm
    have hnn1 : 0 ≤ (32 * (52 * M)) ^ k := by positivity
    have hnn2 : 0 ≤ η⁻¹ ^ m := by positivity
    calc |iteratedDeriv m _ t|
        ≤ (32 * (52 * M)) ^ k * (48 ^ m * η⁻¹ ^ m) := hprod
      _ ≤ (32 * (52 * M)) ^ k * (48 ^ 5 * η⁻¹ ^ m) := by gcongr
      _ = ((32 * (52 * M)) ^ k * 48 ^ 5) * η⁻¹ ^ m := by ring

/-- Deterministic `O(η^{-m})` bound (`m ≤ 2`) on coordinate derivatives of `edgeObsPartial`, valid
everywhere on matrix space for `0 < η ≤ 1`. -/
theorem exists_bound_iteratedDeriv_edgeObsPartial_det (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N : ℕ} (x : UpperTri N → ℝ) (p : UpperTri N) (r : Fin k)
      (a : Fin k → ℝ) (b η : ℝ), 0 < η → η ≤ 1 → ∀ (t : ℝ) (m : ℕ), m ≤ 2 →
        |iteratedDeriv m (fun s ↦ edgeObsPartial k r
          (fun q ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s)) (a q) b η)) t| ≤
          C * η⁻¹ ^ m := by
  obtain ⟨M, hM, hM_bd⟩ := exists_bound_chiCutoff_derivs
  refine ⟨(32 * (52 * M)) ^ k * 48 ^ 5, ?_, fun {N} x p r a b η hη hη1 t m hm ↦ ?_⟩
  · have h1 : (1 : ℝ) ≤ (32 * (52 * M)) ^ k := one_le_pow₀ (by linarith)
    nlinarith [show (1 : ℝ) ≤ 48 ^ 5 by norm_num]
  · let φ : Fin k → ℝ → ℝ := fun q ↦ if q = r then deriv (chiCutoff r.val) else chiCutoff q.val
    have hfun : (fun s : ℝ ↦ edgeObsPartial k r
        (fun q ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s)) (a q) b η)) =
        fun s ↦ ∏ q : Fin k, φ q
          (edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s)) (a q) b η) := by
      funext s
      rw [edgeObsPartial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [φ, ite_true]
      congr 1
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      simp [(Finset.mem_erase.mp hq).1]
    rw [hfun]
    have hηinv : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
    have hα : 1 ≤ 48 * η⁻¹ := by linarith
    have hφ_cd : ∀ q : Fin k, ContDiff ℝ ∞ (φ q) := fun q ↦ by
      dsimp only [φ]
      split_ifs
      · exact (contDiff_infty_iff_deriv.mp (contDiff_chiCutoff r.val)).2
      · exact contDiff_chiCutoff q.val
    have hφ_bd : ∀ (q : Fin k) (u : ℝ) (j : ℕ), j ≤ 5 → |iteratedDeriv j (φ q) u| ≤ M := by
      intro q u j hj
      dsimp only [φ]
      split_ifs
      · rw [← iteratedDeriv_succ']; exact hM_bd r.val u (j + 1) (by omega)
      · exact hM_bd q.val u j (by omega)
    have hh_cd : ∀ q : Fin k, ContDiff ℝ ∞ (fun s : ℝ ↦
        edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s)) (a q) b η) := fun q ↦ by
      have heq : (fun s : ℝ ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s))
          (a q) b η) = fun s ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p 0) +
          s • Matrix.symmElementary p.1.1 p.1.2) (a q) b η :=
        funext fun s ↦ by rw [symmMatrixOfUpper_update_eq]
      exact heq ▸ contDiff_edgeCountSmooth_perturbed (isHermitian_symmMatrixOfUpper N _)
        (Matrix.isHermitian_symmElementary _ _) hη
    have hprod := abs_iteratedDeriv_prod_le_scale Finset.univ
      (fun q s ↦ φ q (edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s)) (a q) b η))
      (by positivity : (0 : ℝ) ≤ 52 * M) hα
      (fun q _ ↦ (hφ_cd q).comp (hh_cd q))
      (fun q _ j hj ↦ abs_iteratedDeriv_comp_le_scale (hφ_cd q) (hh_cd q) hM hα
        (fun i hi ↦ hφ_bd q _ i hi)
        (abs_iteratedDeriv_edgeCountSmooth_det x p (a q) b η hη hη1 t) j hj)
      m (by omega)
    rw [Finset.card_univ, Fintype.card_fin, mul_pow 48 η⁻¹ m] at hprod
    have h48 : (48 : ℝ) ^ m ≤ 48 ^ 5 := pow_le_pow_right₀ (by norm_num) (by omega)
    calc |iteratedDeriv m _ t|
        ≤ (32 * (52 * M)) ^ k * (48 ^ m * η⁻¹ ^ m) := hprod
      _ ≤ (32 * (52 * M)) ^ k * (48 ^ 5 * η⁻¹ ^ m) := by gcongr
      _ = ((32 * (52 * M)) ^ k * 48 ^ 5) * η⁻¹ ^ m := by ring

/-- Sharp `IsGoodEdgeResolvent` bounds on the 2nd (`O(Ψ)`) and 3rd (`O(1)`) diagonal coordinate
derivatives of `edgeSmoothObs`. -/
theorem exists_bound_edgeSmoothObs_good_diag (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N : ℕ} (x : UpperTri N → ℝ) (p : UpperTri N),
      p.1.1 = p.1.2 → ∀ (a : Fin k → ℝ) (b η t Ψ : ℝ),
        0 < η → 0 < Ψ → Ψ ≤ 1 / 16 →
        (∀ r : Fin k, IsGoodEdgeResolvent
          ((symmMatrixOfUpper N (Function.update x p t) -
            ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹) Ψ) →
        IsGoodEdgeResolvent
          ((symmMatrixOfUpper N (Function.update x p t) - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹) Ψ →
        let g : ℝ → ℝ := fun s ↦ edgeSmoothObs a b η (Function.update x p s)
        |iteratedDeriv 2 g t| ≤ C * Ψ ∧ |iteratedDeriv 3 g t| ≤ C := by
  obtain ⟨M, hM, hM_bd⟩ := exists_bound_chiCutoff_derivs
  refine ⟨(8 * (50 * M)) ^ k, one_le_pow₀ (by linarith),
    fun {N} x p hp a b η t Ψ hη hΨ0 hΨhi hga hgb ↦ ?_⟩
  set A := symmMatrixOfUpper N (Function.update x p 0)
  have hA : A.IsHermitian := isHermitian_symmMatrixOfUpper N _
  have hpi1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hpi_pos : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
  have hfun : (fun s : ℝ ↦ edgeSmoothObs a b η (Function.update x p s)) =
      fun s ↦ ∏ r : Fin k, chiCutoff r.val
        (edgeCountSmooth (A + s • Matrix.symmElementary p.1.2 p.1.2) (a r) b η) := by
    funext s
    rw [edgeSmoothObs_def, edgeObs_def]
    congr 1; funext r
    rw [symmMatrixOfUpper_update_eq, hp]
  have hf_bd : ∀ r ∈ (Finset.univ : Finset (Fin k)),
      let f : ℝ → ℝ := fun s ↦ chiCutoff r.val
        (edgeCountSmooth (A + s • Matrix.symmElementary p.1.2 p.1.2) (a r) b η)
      |f t| ≤ 50 * M ∧ |iteratedDeriv 1 f t| ≤ 50 * M * Ψ ∧
      |iteratedDeriv 2 f t| ≤ 50 * M * Ψ ∧ |iteratedDeriv 3 f t| ≤ 50 * M := fun r _ ↦ by
    have hza : (((a r : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
    have hzb : (((b : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
    have hmat_eq : A + t • Matrix.symmElementary p.1.2 p.1.2 =
        symmMatrixOfUpper N (Function.update x p t) := by
      rw [symmMatrixOfUpper_update_eq, hp]
    have hga' : IsGoodEdgeResolvent (Matrix.perturbedResolvent A (Matrix.symmElementary p.1.2 p.1.2)
        ((a r : ℂ) + (η : ℂ) * I) t) Ψ := by
      rw [Matrix.perturbedResolvent_def, hmat_eq]; exact hga r
    have hgb' : IsGoodEdgeResolvent (Matrix.perturbedResolvent A (Matrix.symmElementary p.1.2 p.1.2)
        ((b : ℂ) + (η : ℂ) * I) t) Ψ := by
      rw [Matrix.perturbedResolvent_def, hmat_eq]; exact hgb
    obtain ⟨a0, a1, a2⟩ := abs_iteratedDeriv_perturbedResolvent_diag_good hA hza p.1.2 hΨ0 hga'
    obtain ⟨b0, b1, b2⟩ := abs_iteratedDeriv_perturbedResolvent_diag_good hA hzb p.1.2 hΨ0 hgb'
    have hh1 : |iteratedDeriv 1 (fun s ↦
        edgeCountSmooth (A + s • Matrix.symmElementary p.1.2 p.1.2) (a r) b η) t| ≤ 20 * Ψ := by
      rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_diag hA hη p.1.2 0 t, abs_mul,
        abs_of_pos hpi_pos]
      have hsub := abs_sub_le_add_of_abs_le a0 b0
      exact (mul_le_mul hpi1 hsub (abs_nonneg _) zero_le_one).trans (by linarith)
    have hh2 : |iteratedDeriv 2 (fun s ↦
        edgeCountSmooth (A + s • Matrix.symmElementary p.1.2 p.1.2) (a r) b η) t| ≤ 20 * Ψ := by
      rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_diag hA hη p.1.2 1 t, abs_mul,
        abs_of_pos hpi_pos]
      have hsub := abs_sub_le_add_of_abs_le a1 b1
      exact (mul_le_mul hpi1 hsub (abs_nonneg _) zero_le_one).trans (by linarith)
    have hh3 : |iteratedDeriv 3 (fun s ↦
        edgeCountSmooth (A + s • Matrix.symmElementary p.1.2 p.1.2) (a r) b η) t| ≤ 40 := by
      rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_diag hA hη p.1.2 2 t, abs_mul,
        abs_of_pos hpi_pos]
      have hsub := abs_sub_le_add_of_abs_le a2 b2
      exact (mul_le_mul hpi1 hsub (abs_nonneg _) zero_le_one).trans (by linarith)
    exact comp_good_three (contDiff_chiCutoff r.val)
      (contDiff_edgeCountSmooth_perturbed (a := a r) (b := b) hA
        (Matrix.isHermitian_symmElementary _ _) hη)
      hM hΨ0 hΨhi (fun j hj ↦ hM_bd r.val _ j (by omega)) hh1 hh2 hh3
  have hprod := prod_good_bounds_three (Finset.univ : Finset (Fin k))
    (fun r s ↦ chiCutoff r.val
      (edgeCountSmooth (A + s • Matrix.symmElementary p.1.2 p.1.2) (a r) b η))
    (by linarith : (1 : ℝ) ≤ 50 * M) hΨ0 (by linarith)
    (fun r _ ↦ (contDiff_chiCutoff r.val).comp
      (contDiff_edgeCountSmooth_perturbed (a := a r) (b := b) hA
        (Matrix.isHermitian_symmElementary p.1.2 p.1.2) hη)) hf_bd
  rw [Finset.card_univ, Fintype.card_fin] at hprod
  dsimp only []
  rw [hfun]
  exact ⟨hprod.2.2.1, hprod.2.2.2⟩

/-- Sharp `IsGoodEdgeResolvent` bounds on the 3rd (with explicit `12/π · Im(G_a - G_b)` leading
term and `O(Ψ²)` remainder), 4th (`O(Ψ)`), and 5th (`O(1)`) off-diagonal coordinate derivatives
of `edgeSmoothObs`. -/
theorem exists_bound_edgeSmoothObs_good_offDiag (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N : ℕ} (x : UpperTri N → ℝ) (p : UpperTri N),
      p.1.1 ≠ p.1.2 → ∀ (a : Fin k → ℝ) (b η t Ψ : ℝ),
        0 < η → 0 < Ψ → Ψ ≤ 1 / 16 →
        (∀ r : Fin k, IsGoodEdgeResolvent
          ((symmMatrixOfUpper N (Function.update x p t) -
            ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹) Ψ) →
        IsGoodEdgeResolvent
          ((symmMatrixOfUpper N (Function.update x p t) - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹) Ψ →
        let g : ℝ → ℝ := fun s ↦ edgeSmoothObs a b η (Function.update x p s)
        let M_mat := symmMatrixOfUpper N (Function.update x p t)
        let hvec : Fin k → ℝ := fun q ↦ edgeCountSmooth M_mat (a q) b η
        |iteratedDeriv 3 g t - ∑ r : Fin k, edgeObsPartial k r hvec * ((12 / Real.pi) *
          (((M_mat - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im -
           ((M_mat - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im))| ≤ C * Ψ ^ 2 ∧
        |iteratedDeriv 4 g t| ≤ C * Ψ ∧
        |iteratedDeriv 5 g t| ≤ C := by
  obtain ⟨M, hM, hM_bd⟩ := exists_bound_chiCutoff_derivs
  refine ⟨(32 * (80000 * M)) ^ k, one_le_pow₀ (by linarith),
    fun {N} x p hp a b η t Ψ hη hΨ0 hΨhi hga hgb ↦ ?_⟩
  set A := symmMatrixOfUpper N (Function.update x p 0)
  set M_mat := symmMatrixOfUpper N (Function.update x p t)
  have hA : A.IsHermitian := isHermitian_symmMatrixOfUpper N _
  have hAT : Aᵀ = A := transpose_symmMatrixOfUpper N _
  have hpi2 : 2 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
  have hpi2_pos : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hM0 : 0 ≤ M := by linarith
  have hΨ1 : Ψ ≤ 1 := by linarith
  have hfun : (fun s : ℝ ↦ edgeSmoothObs a b η (Function.update x p s)) =
      fun s ↦ ∏ r : Fin k, chiCutoff r.val
        (edgeCountSmooth (A + s • Matrix.symmElementary p.1.1 p.1.2) (a r) b η) := by
    funext s
    rw [edgeSmoothObs_def, edgeObs_def]
    congr 1; funext r; rw [symmMatrixOfUpper_update_eq]
  let f : Fin k → ℝ → ℝ := fun r s ↦ chiCutoff r.val
    (edgeCountSmooth (A + s • Matrix.symmElementary p.1.1 p.1.2) (a r) b η)
  let L : Fin k → ℝ := fun r ↦
    deriv (chiCutoff r.val) (edgeCountSmooth M_mat (a r) b η) *
      ((12 / Real.pi) *
        (((M_mat - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im -
         ((M_mat - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im))
  have hf_bd : ∀ r ∈ (Finset.univ : Finset (Fin k)),
      |f r t| ≤ 80000 * M ∧ |iteratedDeriv 1 (f r) t| ≤ 80000 * M * Ψ ∧
      |iteratedDeriv 2 (f r) t| ≤ 80000 * M * Ψ ∧ |iteratedDeriv 3 (f r) t| ≤ 80000 * M * Ψ ∧
      |iteratedDeriv 4 (f r) t| ≤ 80000 * M * Ψ ∧ |iteratedDeriv 5 (f r) t| ≤ 80000 * M ∧
      |iteratedDeriv 3 (f r) t - L r| ≤ 80000 * M * Ψ ^ 2 := fun r _ ↦ by
    let h : ℝ → ℝ := fun s ↦ edgeCountSmooth (A + s • Matrix.symmElementary p.1.1 p.1.2) (a r) b η
    have hh_cd : ContDiff ℝ ∞ h :=
      contDiff_edgeCountSmooth_perturbed hA (Matrix.isHermitian_symmElementary _ _) hη
    have hφ_cd : ContDiff ℝ ∞ (chiCutoff r.val) := contDiff_chiCutoff r.val
    have hza : (((a r : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
    have hzb : (((b : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
    have hga' : IsGoodEdgeResolvent (Matrix.perturbedResolvent A (Matrix.symmElementary p.1.1 p.1.2)
        ((a r : ℂ) + (η : ℂ) * I) t) Ψ := by
      rw [Matrix.perturbedResolvent_def, ← symmMatrixOfUpper_update_eq]; exact hga r
    have hgb' : IsGoodEdgeResolvent (Matrix.perturbedResolvent A (Matrix.symmElementary p.1.1 p.1.2)
        ((b : ℂ) + (η : ℂ) * I) t) Ψ := by
      rw [Matrix.perturbedResolvent_def, ← symmMatrixOfUpper_update_eq]; exact hgb
    obtain ⟨a0, a1, a2d, a2, a3, a4⟩ :=
      abs_iteratedDeriv_perturbedResolvent_offDiag_good hA hAT hza hp hΨ0 hΨhi hga'
    obtain ⟨b0, b1, b2d, b2, b3, b4⟩ :=
      abs_iteratedDeriv_perturbedResolvent_offDiag_good hA hAT hzb hp hΨ0 hΨhi hgb'
    have hh1 : |iteratedDeriv 1 h t| ≤ 4 * Ψ := by
      rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_offDiag hA hAT hη hp 0 t, abs_mul,
        abs_of_pos hpi2_pos]
      exact (mul_le_mul hpi2 (abs_sub_le_add_of_abs_le a0 b0) (abs_nonneg _) zero_le_one).trans
        (by linarith)
    have hh2 : |iteratedDeriv 2 h t| ≤ 16 * Ψ := by
      rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_offDiag hA hAT hη hp 1 t, abs_mul,
        abs_of_pos hpi2_pos]
      exact (mul_le_mul hpi2 (abs_sub_le_add_of_abs_le a1 b1) (abs_nonneg _) zero_le_one).trans
        (by linarith)
    have hh3_diff : |iteratedDeriv 3 h t - (12 / Real.pi) *
        (((M_mat - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im -
         ((M_mat - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im)| ≤ 200 * Ψ ^ 2 := by
      rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_offDiag hA hAT hη hp 2 t]
      have hRa_eq : Matrix.perturbedResolvent A (Matrix.symmElementary p.1.1 p.1.2)
          ((a r : ℂ) + (η : ℂ) * I) t = (M_mat - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹ := by
        rw [Matrix.perturbedResolvent_def, ← symmMatrixOfUpper_update_eq]
      have hRb_eq : Matrix.perturbedResolvent A (Matrix.symmElementary p.1.1 p.1.2)
          ((b : ℂ) + (η : ℂ) * I) t = (M_mat - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ := by
        rw [Matrix.perturbedResolvent_def, ← symmMatrixOfUpper_update_eq]
      rw [← hRa_eq, ← hRb_eq]
      set xa := iteratedDeriv 2 (fun s ↦ (Matrix.perturbedResolvent A
        (Matrix.symmElementary p.1.1 p.1.2) ((a r : ℂ) + (η : ℂ) * I) s p.1.1 p.1.2).im) t
      set xb := iteratedDeriv 2 (fun s ↦ (Matrix.perturbedResolvent A
        (Matrix.symmElementary p.1.1 p.1.2) ((b : ℂ) + (η : ℂ) * I) s p.1.1 p.1.2).im) t
      set ya := (Matrix.perturbedResolvent A (Matrix.symmElementary p.1.1 p.1.2)
        ((a r : ℂ) + (η : ℂ) * I) t p.1.1 p.1.2).im
      set yb := (Matrix.perturbedResolvent A (Matrix.symmElementary p.1.1 p.1.2)
        ((b : ℂ) + (η : ℂ) * I) t p.1.1 p.1.2).im
      have hrearr : (2 / Real.pi) * (xa - xb) - (12 / Real.pi) * (ya - yb) =
          (2 / Real.pi) * ((xa - 6 * ya) - (xb - 6 * yb)) := by ring
      rw [hrearr, abs_mul, abs_of_pos hpi2_pos]
      exact (mul_le_mul hpi2 (abs_sub_le_add_of_abs_le a2d b2d) (abs_nonneg _) zero_le_one).trans
        (by linarith)
    have hh3 : |iteratedDeriv 3 h t| ≤ 40 * Ψ := by
      rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_offDiag hA hAT hη hp 2 t, abs_mul,
        abs_of_pos hpi2_pos]
      exact (mul_le_mul hpi2 (abs_sub_le_add_of_abs_le a2 b2) (abs_nonneg _) zero_le_one).trans
        (by linarith)
    have hh4 : |iteratedDeriv 4 h t| ≤ 600 * Ψ := by
      rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_offDiag hA hAT hη hp 3 t, abs_mul,
        abs_of_pos hpi2_pos]
      exact (mul_le_mul hpi2 (abs_sub_le_add_of_abs_le a3 b3) (abs_nonneg _) zero_le_one).trans
        (by linarith)
    have hh5 : |iteratedDeriv 5 h t| ≤ 24576 := by
      rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_offDiag hA hAT hη hp 4 t, abs_mul,
        abs_of_pos hpi2_pos]
      exact (mul_le_mul hpi2 (abs_sub_le_add_of_abs_le a4 b4) (abs_nonneg _) zero_le_one).trans
        (by linarith)
    have hφ0 : |chiCutoff r.val (h t)| ≤ M := by
      simpa [iteratedDeriv_zero] using hM_bd r.val (h t) 0 (by omega)
    have hφ1 := hM_bd r.val (h t) 1 (by omega)
    have hφ2 := hM_bd r.val (h t) 2 (by omega)
    have hφ3 := hM_bd r.val (h t) 3 (by omega)
    have hφ4 := hM_bd r.val (h t) 4 (by omega)
    have hφ5 := hM_bd r.val (h t) 5 (by omega)
    have hMΨ : 0 ≤ M * Ψ := mul_nonneg hM0 hΨ0.le
    have hMΨ2 : 0 ≤ M * Ψ ^ 2 := mul_nonneg hM0 (sq_nonneg Ψ)
    have hΨ2 : Ψ ^ 2 ≤ Ψ := by nlinarith
    have hΨ3 : Ψ ^ 3 ≤ Ψ ^ 2 := by nlinarith [sq_nonneg Ψ]
    have hΨ4 : Ψ ^ 4 ≤ Ψ := by nlinarith [sq_nonneg Ψ]
    have hMΨ2_le : M * Ψ ^ 2 ≤ M * Ψ := mul_le_mul_of_nonneg_left hΨ2 hM0
    have hMΨ3_le : M * Ψ ^ 3 ≤ M * Ψ ^ 2 := mul_le_mul_of_nonneg_left hΨ3 hM0
    have hMΨ4_le : M * Ψ ^ 4 ≤ M * Ψ := mul_le_mul_of_nonneg_left hΨ4 hM0
    have hh1_p : ∀ j : ℕ, |iteratedDeriv 1 h t ^ j| ≤ (4 * Ψ) ^ j := fun j ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hh1 j
    have hh2_p2 : |iteratedDeriv 2 h t ^ 2| ≤ 256 * Ψ ^ 2 := by
      rw [abs_pow]
      calc _ ≤ (16 * Ψ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hh2 2
        _ = 256 * Ψ ^ 2 := by ring
    have hmul : ∀ {x y A B : ℝ}, 0 ≤ A → |x| ≤ A → |y| ≤ B → |x * y| ≤ A * B := fun hA hx hy ↦ by
      rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hA
    have c1 : |iteratedDeriv 1 (f r) t| ≤ 80000 * M * Ψ := by
      dsimp only [f]; rw [jeIteratedDeriv_comp_one hφ_cd hh_cd t]
      have t1 := hmul hM0 hφ1 hh1; linarith
    have c2 : |iteratedDeriv 2 (f r) t| ≤ 80000 * M * Ψ := by
      dsimp only [f]; rw [jeIteratedDeriv_comp_two hφ_cd hh_cd t]
      have t1 : |iteratedDeriv 2 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t ^ 2| ≤
          16 * (M * Ψ ^ 2) := (hmul hM0 hφ2 (hh1_p 2)).trans (le_of_eq (by ring))
      have t2 : |iteratedDeriv 1 (chiCutoff r.val) (h t) * iteratedDeriv 2 h t| ≤
          16 * (M * Ψ) := (hmul hM0 hφ1 hh2).trans (le_of_eq (by ring))
      exact (abs_add_le _ _).trans (by linarith)
    have c3L : |iteratedDeriv 3 (f r) t - L r| ≤ 80000 * M * Ψ ^ 2 := by
      have hht : h t = edgeCountSmooth M_mat (a r) b η := by
        dsimp only [h, M_mat]; rw [symmMatrixOfUpper_update_eq]
      dsimp only [f, L]
      rw [jeIteratedDeriv_comp_three hφ_cd hh_cd t, ← hht, ← iteratedDeriv_one]
      set D := (12 / Real.pi) *
        (((M_mat - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im -
         ((M_mat - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im)
      have hrearr : (iteratedDeriv 3 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t ^ 3 +
          3 * iteratedDeriv 2 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t * iteratedDeriv 2 h t +
          iteratedDeriv 1 (chiCutoff r.val) (h t) * iteratedDeriv 3 h t) -
          iteratedDeriv 1 (chiCutoff r.val) (h t) * D =
          iteratedDeriv 3 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t ^ 3 +
          3 * iteratedDeriv 2 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t * iteratedDeriv 2 h t +
          iteratedDeriv 1 (chiCutoff r.val) (h t) * (iteratedDeriv 3 h t - D) := by ring
      rw [hrearr]
      have t1 : |iteratedDeriv 3 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t ^ 3| ≤
          64 * (M * Ψ ^ 3) := (hmul hM0 hφ3 (hh1_p 3)).trans (le_of_eq (by ring))
      have t2 : |3 * iteratedDeriv 2 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t *
          iteratedDeriv 2 h t| ≤ 192 * (M * Ψ ^ 2) :=
        (abs_cmul3_le (by norm_num) hM0 (by positivity) hφ2 hh1 hh2).trans (le_of_eq (by ring))
      have t3 : |iteratedDeriv 1 (chiCutoff r.val) (h t) * (iteratedDeriv 3 h t - D)| ≤
          200 * (M * Ψ ^ 2) := (hmul hM0 hφ1 hh3_diff).trans (le_of_eq (by ring))
      exact (abs_add3_le t1 t2 t3).trans (by linarith)
    have c3 : |iteratedDeriv 3 (f r) t| ≤ 80000 * M * Ψ := by
      dsimp only [f]; rw [jeIteratedDeriv_comp_three hφ_cd hh_cd t]
      have t1 : |iteratedDeriv 3 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t ^ 3| ≤
          64 * (M * Ψ ^ 3) := (hmul hM0 hφ3 (hh1_p 3)).trans (le_of_eq (by ring))
      have t2 : |3 * iteratedDeriv 2 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t *
          iteratedDeriv 2 h t| ≤ 192 * (M * Ψ ^ 2) :=
        (abs_cmul3_le (by norm_num) hM0 (by positivity) hφ2 hh1 hh2).trans (le_of_eq (by ring))
      have t3 : |iteratedDeriv 1 (chiCutoff r.val) (h t) * iteratedDeriv 3 h t| ≤
          40 * (M * Ψ) := (hmul hM0 hφ1 hh3).trans (le_of_eq (by ring))
      exact (abs_add3_le t1 t2 t3).trans (by linarith)
    have c4 : |iteratedDeriv 4 (f r) t| ≤ 80000 * M * Ψ := by
      dsimp only [f]; rw [jeIteratedDeriv_comp_four hφ_cd hh_cd t]
      have t1 : |iteratedDeriv 4 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t ^ 4| ≤
          256 * (M * Ψ ^ 4) := (hmul hM0 hφ4 (hh1_p 4)).trans (le_of_eq (by ring))
      have t2 : |6 * iteratedDeriv 3 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t ^ 2 *
          iteratedDeriv 2 h t| ≤ 1536 * (M * Ψ ^ 3) :=
        (abs_cmul3_le (by norm_num) hM0 (by positivity) hφ3 (hh1_p 2) hh2).trans
          (le_of_eq (by ring))
      have t3 : |3 * iteratedDeriv 2 (chiCutoff r.val) (h t) * iteratedDeriv 2 h t ^ 2| ≤
          768 * (M * Ψ ^ 2) :=
        (abs_cmul2_le (by norm_num) hM0 hφ2 hh2_p2).trans (le_of_eq (by ring))
      have t4 : |4 * iteratedDeriv 2 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t *
          iteratedDeriv 3 h t| ≤ 640 * (M * Ψ ^ 2) :=
        (abs_cmul3_le (by norm_num) hM0 (by positivity) hφ2 hh1 hh3).trans (le_of_eq (by ring))
      have t5 : |iteratedDeriv 1 (chiCutoff r.val) (h t) * iteratedDeriv 4 h t| ≤
          600 * (M * Ψ) := (hmul hM0 hφ1 hh4).trans (le_of_eq (by ring))
      exact (abs_add5_le t1 t2 t3 t4 t5).trans (by linarith)
    have c5 : |iteratedDeriv 5 (f r) t| ≤ 80000 * M := by
      dsimp only [f]; rw [jeIteratedDeriv_comp_five hφ_cd hh_cd t]
      have hh1_1 : |iteratedDeriv 1 h t| ≤ 4 := hh1.trans (by linarith)
      have hh2_1 : |iteratedDeriv 2 h t| ≤ 16 := hh2.trans (by linarith)
      have hh3_1 : |iteratedDeriv 3 h t| ≤ 40 := hh3.trans (by linarith)
      have hh4_1 : |iteratedDeriv 4 h t| ≤ 600 := hh4.trans (by linarith)
      have hp1 : ∀ j : ℕ, |iteratedDeriv 1 h t ^ j| ≤ 4 ^ j := fun j ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hh1_1 j
      have hp2 : |iteratedDeriv 2 h t ^ 2| ≤ 256 := by
        rw [abs_pow]
        calc _ ≤ (16 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hh2_1 2
          _ = 256 := by norm_num
      have t1 : |iteratedDeriv 5 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t ^ 5| ≤ 1024 * M :=
        (hmul hM0 hφ5 (hp1 5)).trans (le_of_eq (by ring))
      have t2 : |10 * iteratedDeriv 4 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t ^ 3 *
          iteratedDeriv 2 h t| ≤ 10240 * M :=
        (abs_cmul3_le (by norm_num) hM0 (by norm_num) hφ4 (hp1 3) hh2_1).trans (le_of_eq (by ring))
      have t3 : |15 * iteratedDeriv 3 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t *
          iteratedDeriv 2 h t ^ 2| ≤ 15360 * M :=
        (abs_cmul3_le (by norm_num) hM0 (by norm_num) hφ3 hh1_1 hp2).trans (le_of_eq (by ring))
      have t4 : |10 * iteratedDeriv 3 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t ^ 2 *
          iteratedDeriv 3 h t| ≤ 6400 * M :=
        (abs_cmul3_le (by norm_num) hM0 (by norm_num) hφ3 (hp1 2) hh3_1).trans (le_of_eq (by ring))
      have t5 : |10 * iteratedDeriv 2 (chiCutoff r.val) (h t) * iteratedDeriv 2 h t *
          iteratedDeriv 3 h t| ≤ 6400 * M :=
        (abs_cmul3_le (by norm_num) hM0 (by norm_num) hφ2 hh2_1 hh3_1).trans (le_of_eq (by ring))
      have t6 : |5 * iteratedDeriv 2 (chiCutoff r.val) (h t) * iteratedDeriv 1 h t *
          iteratedDeriv 4 h t| ≤ 12000 * M :=
        (abs_cmul3_le (by norm_num) hM0 (by norm_num) hφ2 hh1_1 hh4_1).trans (le_of_eq (by ring))
      have t7 : |iteratedDeriv 1 (chiCutoff r.val) (h t) * iteratedDeriv 5 h t| ≤ 24576 * M :=
        (hmul hM0 hφ1 hh5).trans (le_of_eq (by ring))
      exact (abs_add7_le t1 t2 t3 t4 t5 t6 t7).trans (by linarith)
    exact ⟨by dsimp only [f]; linarith, c1, c2, c3, c4, c5, c3L⟩
  have hprod := prod_good_bounds_five Finset.univ f L (by linarith : (1 : ℝ) ≤ 80000 * M)
    hΨ0 hΨ1 (fun r _ ↦ (contDiff_chiCutoff r.val).comp
      (contDiff_edgeCountSmooth_perturbed hA (Matrix.isHermitian_symmElementary _ _) hη)) hf_bd
  rw [Finset.card_univ, Fintype.card_fin] at hprod
  have hsum_eq : ∑ r : Fin k, L r * ∏ q ∈ Finset.univ.erase r, f q t =
      ∑ r : Fin k, edgeObsPartial k r (fun q ↦ edgeCountSmooth M_mat (a q) b η) *
        ((12 / Real.pi) *
          (((M_mat - ((a r : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im -
           ((M_mat - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹ p.1.1 p.1.2).im)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [edgeObsPartial_def]
    have hpeq : ∏ q ∈ Finset.univ.erase r, f q t =
        ∏ q ∈ Finset.univ.erase r, chiCutoff q.val (edgeCountSmooth M_mat (a q) b η) := by
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      dsimp only [f, M_mat]; rw [symmMatrixOfUpper_update_eq]
    rw [hpeq]; dsimp only [L]; ring
  dsimp only []
  rw [hfun, ← hsum_eq]
  exact ⟨hprod.2.2.2.2.2.2, hprod.2.2.2.2.1, hprod.2.2.2.2.2.1⟩

/-- Sharp `IsGoodEdgeResolvent` bounds (`m = 0, 1, 2`) on `edgeObsPartial` along any coordinate
line `Function.update x p s` (diagonal or off-diagonal). -/
theorem exists_bound_edgeObsPartial_good (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N : ℕ} (x : UpperTri N → ℝ) (p : UpperTri N) (r : Fin k)
      (a : Fin k → ℝ) (b η t Ψ : ℝ),
        0 < η → 0 < Ψ → Ψ ≤ 1 / 16 →
        (∀ q : Fin k, IsGoodEdgeResolvent
          ((symmMatrixOfUpper N (Function.update x p t) -
            ((a q : ℂ) + (η : ℂ) * I) • 1)⁻¹) Ψ) →
        IsGoodEdgeResolvent
          ((symmMatrixOfUpper N (Function.update x p t) - ((b : ℂ) + (η : ℂ) * I) • 1)⁻¹) Ψ →
        let Φ : ℝ → ℝ := fun s ↦ edgeObsPartial k r
          (fun q ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s)) (a q) b η)
        |Φ t| ≤ C ∧ |iteratedDeriv 1 Φ t| ≤ C * Ψ ∧ |iteratedDeriv 2 Φ t| ≤ C * Ψ := by
  obtain ⟨M, hM, hM_bd⟩ := exists_bound_chiCutoff_derivs
  refine ⟨(8 * (50 * M)) ^ k, one_le_pow₀ (by linarith),
    fun {N} x p r a b η t Ψ hη hΨ0 hΨhi hga hgb ↦ ?_⟩
  set A := symmMatrixOfUpper N (Function.update x p 0)
  have hA : A.IsHermitian := isHermitian_symmMatrixOfUpper N _
  have hAT : Aᵀ = A := transpose_symmMatrixOfUpper N _
  have hpi1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hpi_pos : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
  have hpi2 : 2 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
  have hpi2_pos : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
  let φ : Fin k → ℝ → ℝ := fun q ↦ if q = r then deriv (chiCutoff r.val) else chiCutoff q.val
  have hupd : ∀ s : ℝ, symmMatrixOfUpper N (Function.update x p s) =
      A + s • Matrix.symmElementary p.1.1 p.1.2 := fun s ↦ symmMatrixOfUpper_update_eq N x p s
  have hfun : (fun s : ℝ ↦ edgeObsPartial k r
      (fun q ↦ edgeCountSmooth (symmMatrixOfUpper N (Function.update x p s)) (a q) b η)) =
      fun s ↦ ∏ q : Fin k, φ q
        (edgeCountSmooth (A + s • Matrix.symmElementary p.1.1 p.1.2) (a q) b η) := by
    funext s
    rw [edgeObsPartial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    simp only [φ, ite_true, hupd s]
    congr 1
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    simp only [(Finset.mem_erase.mp hq).1, ite_false]
  have hφ_cd : ∀ q : Fin k, ContDiff ℝ ∞ (φ q) := fun q ↦ by
    dsimp only [φ]; split_ifs
    · exact (contDiff_infty_iff_deriv.mp (contDiff_chiCutoff r.val)).2
    · exact contDiff_chiCutoff q.val
  have hφ_bd : ∀ (q : Fin k) (u : ℝ) (j : ℕ), j ≤ 3 → |iteratedDeriv j (φ q) u| ≤ M := by
    intro q u j hj; dsimp only [φ]; split_ifs
    · rw [← iteratedDeriv_succ']; exact hM_bd r.val u (j + 1) (by omega)
    · exact hM_bd q.val u j (by omega)
  have hf_bd : ∀ q ∈ (Finset.univ : Finset (Fin k)),
      let f : ℝ → ℝ := fun s ↦ φ q
        (edgeCountSmooth (A + s • Matrix.symmElementary p.1.1 p.1.2) (a q) b η)
      |f t| ≤ 50 * M ∧ |iteratedDeriv 1 f t| ≤ 50 * M * Ψ ∧
      |iteratedDeriv 2 f t| ≤ 50 * M * Ψ ∧ |iteratedDeriv 3 f t| ≤ 50 * M := fun q _ ↦ by
    have hza : (((a q : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
    have hzb : (((b : ℂ) + (η : ℂ) * I)).im ≠ 0 := by simp [hη.ne']
    have hga' : IsGoodEdgeResolvent (Matrix.perturbedResolvent A (Matrix.symmElementary p.1.1 p.1.2)
        ((a q : ℂ) + (η : ℂ) * I) t) Ψ := by
      rw [Matrix.perturbedResolvent_def, ← symmMatrixOfUpper_update_eq]; exact hga q
    have hgb' : IsGoodEdgeResolvent (Matrix.perturbedResolvent A (Matrix.symmElementary p.1.1 p.1.2)
        ((b : ℂ) + (η : ℂ) * I) t) Ψ := by
      rw [Matrix.perturbedResolvent_def, ← symmMatrixOfUpper_update_eq]; exact hgb
    have hderivs : |iteratedDeriv 1 (fun s ↦
          edgeCountSmooth (A + s • Matrix.symmElementary p.1.1 p.1.2) (a q) b η) t| ≤ 20 * Ψ ∧
        |iteratedDeriv 2 (fun s ↦
          edgeCountSmooth (A + s • Matrix.symmElementary p.1.1 p.1.2) (a q) b η) t| ≤ 20 * Ψ ∧
        |iteratedDeriv 3 (fun s ↦
          edgeCountSmooth (A + s • Matrix.symmElementary p.1.1 p.1.2) (a q) b η) t| ≤ 40 := by
      by_cases hp : p.1.1 = p.1.2
      · rw [hp] at hga' hgb' ⊢
        obtain ⟨a0, a1, a2⟩ := abs_iteratedDeriv_perturbedResolvent_diag_good hA hza p.1.2 hΨ0 hga'
        obtain ⟨b0, b1, b2⟩ := abs_iteratedDeriv_perturbedResolvent_diag_good hA hzb p.1.2 hΨ0 hgb'
        refine ⟨?_, ?_, ?_⟩
        · rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_diag hA hη p.1.2 0 t, abs_mul,
            abs_of_pos hpi_pos]
          exact (mul_le_mul hpi1 (abs_sub_le_add_of_abs_le a0 b0) (abs_nonneg _) zero_le_one).trans
            (by linarith)
        · rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_diag hA hη p.1.2 1 t, abs_mul,
            abs_of_pos hpi_pos]
          exact (mul_le_mul hpi1 (abs_sub_le_add_of_abs_le a1 b1) (abs_nonneg _) zero_le_one).trans
            (by linarith)
        · rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_diag hA hη p.1.2 2 t, abs_mul,
            abs_of_pos hpi_pos]
          exact (mul_le_mul hpi1 (abs_sub_le_add_of_abs_le a2 b2) (abs_nonneg _) zero_le_one).trans
            (by linarith)
      · obtain ⟨a0, a1, _, a2, _, _⟩ :=
          abs_iteratedDeriv_perturbedResolvent_offDiag_good hA hAT hza hp hΨ0 hΨhi hga'
        obtain ⟨b0, b1, _, b2, _, _⟩ :=
          abs_iteratedDeriv_perturbedResolvent_offDiag_good hA hAT hzb hp hΨ0 hΨhi hgb'
        refine ⟨?_, ?_, ?_⟩
        · rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_offDiag hA hAT hη hp 0 t, abs_mul,
            abs_of_pos hpi2_pos]
          exact (mul_le_mul hpi2 (abs_sub_le_add_of_abs_le a0 b0) (abs_nonneg _) zero_le_one).trans
            (by linarith)
        · rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_offDiag hA hAT hη hp 1 t, abs_mul,
            abs_of_pos hpi2_pos]
          exact (mul_le_mul hpi2 (abs_sub_le_add_of_abs_le a1 b1) (abs_nonneg _) zero_le_one).trans
            (by linarith)
        · rw [iteratedDeriv_succ_edgeCountSmooth_symmElementary_offDiag hA hAT hη hp 2 t, abs_mul,
            abs_of_pos hpi2_pos]
          exact (mul_le_mul hpi2 (abs_sub_le_add_of_abs_le a2 b2) (abs_nonneg _) zero_le_one).trans
            (by linarith)
    exact comp_good_three (hφ_cd q)
      (contDiff_edgeCountSmooth_perturbed (a := a q) (b := b) hA
        (Matrix.isHermitian_symmElementary _ _) hη)
      hM hΨ0 hΨhi (fun j hj ↦ hφ_bd q _ j hj) hderivs.1 hderivs.2.1 hderivs.2.2
  have hprod := prod_good_bounds_three Finset.univ
    (fun q s ↦ φ q (edgeCountSmooth (A + s • Matrix.symmElementary p.1.1 p.1.2) (a q) b η))
    (by linarith : (1 : ℝ) ≤ 50 * M) hΨ0 (by linarith)
    (fun q _ ↦ (hφ_cd q).comp
      (contDiff_edgeCountSmooth_perturbed (a := a q) (b := b) hA
        (Matrix.isHermitian_symmElementary _ _) hη)) hf_bd
  rw [Finset.card_univ, Fintype.card_fin] at hprod
  dsimp only []
  have hval := congrFun hfun t
  rw [hval, hfun]
  exact ⟨hprod.1, hprod.2.1, hprod.2.2.1⟩

end EdgeObservableBounds

end ProbabilityTheory
