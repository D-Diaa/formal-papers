module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BulkRigidity
public import PaperLib.Probability.RandomMatrixUniversality.BGG.GapSmoothing
public import PaperLib.Probability.RandomMatrixUniversality.BGG.MomentMatching
public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination

import PaperLib.Probability.RandomMatrixUniversality.GreenComparison
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Lindeberg Coordinate Swap, Vertical Resolvent Bounds, and Bulk Gap Observable

Reusable analytic and probabilistic building blocks for the four-moment Green-function comparison
on bulk eigenvalue gaps:

1. **Bulk gap observable and global regularity**: `bulkGapObservable`, entrywise Lipschitz estimate
   `bulkGapObservable_bound_and_lipschitz`, global continuity and bound for `smoothedGapFunctional`
   on `symMatrixOfUpper`, and the bulk semicircle density lower bound
   `stdSemicircleDensity_bulk_lo`.
2. **Vertical Ward monotonicity and coordinate updates**: `symMatrixOfUpper_update_eq` and
   `norm_resolvent_vertical_drop_le`.
3. **Taylor remainder, sub-Gaussian moments, and truncation shifts**: `abs_sub_taylor_sum_le`,
   `memLp_and_integral_abs_pow_le_of_hasSubgaussianMGF`, and
   `abs_integral_pow_sub_truncCentered_pow_le`.
4. **Fubini single-coordinate Lindeberg swap and telescoping**: `measurePreserving_pi_map_coord`,
   `measurePreserving_update_prod_pi_of_measure`, `single_coord_swap_bound`, and
   `telescoping_pi_swap`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ContDiff Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Bulk gap observable, density lower bound, and regularity of `smoothedGapFunctional` -/

section BulkGapObservable

/-- Rescaled `m`-gap observable evaluated on a Hermitian matrix subtype when `i + 1 + m ≤ N`. -/
def bulkGapObservable {N m : ℕ} (O : (Fin m → ℝ) → ℝ) (i : Fin N) (him : i.val + 1 + m ≤ N)
    (A : {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian}) : ℝ :=
  O (fun q : Fin m ↦
    (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
      (A.2.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
          (Fintype.card_fin N).symm) -
        A.2.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)))

/-- Definitional expansion of `ProbabilityTheory.bulkGapObservable`. -/
theorem bulkGapObservable_def {N m : ℕ} (O : (Fin m → ℝ) → ℝ) (i : Fin N)
    (him : i.val + 1 + m ≤ N) (A : {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian}) :
    bulkGapObservable O i him A =
      O (fun q : Fin m ↦
        (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
          (A.2.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
              (Fintype.card_fin N).symm) -
            A.2.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm))) := (rfl)

/-- Evaluating `bulkGapObservable` on the zero test function vanishes identically. -/
@[simp, grind =]
theorem bulkGapObservable_zero {N m : ℕ} (i : Fin N) (him : i.val + 1 + m ≤ N)
    (A : {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian}) :
    bulkGapObservable (0 : (Fin m → ℝ) → ℝ) i him A = 0 := by
  simp [bulkGapObservable_def]

/-- Continuity of `bulkGapObservable` on the subtype of Hermitian matrices. -/
theorem continuous_bulkGapObservable {N m : ℕ} {O : (Fin m → ℝ) → ℝ} (hO : Continuous O)
    (i : Fin N) (him : i.val + 1 + m ≤ N) :
    Continuous (bulkGapObservable O i him) := by
  have htuple : Continuous (fun A : {M : Matrix (Fin N) (Fin N) ℂ // M.IsHermitian} ↦
      fun q : Fin m ↦ (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
        (A.2.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
            (Fintype.card_fin N).symm) -
          A.2.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm))) := by
    refine continuous_pi fun q ↦ continuous_const.mul ?_
    exact ((continuous_apply _).comp Matrix.continuous_eigenvalues₀).sub
      ((continuous_apply _).comp Matrix.continuous_eigenvalues₀)
  exact hO.comp htuple

/-- Uniform bound and entrywise Lipschitz estimate for `bulkGapObservable`. -/
theorem bulkGapObservable_bound_and_lipschitz {N m : ℕ} {O : (Fin m → ℝ) → ℝ}
    {M_O L_O : ℝ} (hL_O : 0 ≤ L_O)
    (hO_bd : ∀ u, |O u| ≤ M_O) (hO_lip : ∀ u v, |O u - O v| ≤ L_O * ‖u - v‖)
    (i : Fin N) (him : i.val + 1 + m ≤ N) :
    (∀ A, |bulkGapObservable O i him A| ≤ M_O) ∧
    (∀ A B, ∀ ε : ℝ, 0 ≤ ε → (∀ a b, ‖A.1 a b - B.1 a b‖ ≤ ε) →
      |bulkGapObservable O i him A - bulkGapObservable O i him B| ≤
        2 * L_O * (N : ℝ) ^ 2 * ε) := by
  refine ⟨fun A ↦ hO_bd _, fun A B ε hε hentry ↦ ?_⟩
  have hρ_nn : 0 ≤ stdSemicircleDensity (semicircleClassicalLocation N i.rev) :=
    stdSemicircleDensity_nonneg _
  have hρ_le1 : stdSemicircleDensity (semicircleClassicalLocation N i.rev) ≤ 1 := by
    rw [stdSemicircleDensity_def]
    have hsq : Real.sqrt (4 - semicircleClassicalLocation N i.rev ^ 2) ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (semicircleClassicalLocation N i.rev)])
    calc (2 * Real.pi)⁻¹ * Real.sqrt (4 - semicircleClassicalLocation N i.rev ^ 2)
        ≤ (2 * Real.pi)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (Real.pi)⁻¹ := by field_simp [Real.pi_pos.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  refine (hO_lip _ _).trans ?_
  have hnorm_le :
      ‖(fun q : Fin m ↦ (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
          (A.2.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
              (Fintype.card_fin N).symm) -
            A.2.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm))) -
        (fun q : Fin m ↦ (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
          (B.2.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
              (Fintype.card_fin N).symm) -
            B.2.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)))‖ ≤
        2 * (N : ℝ) ^ 2 * ε := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun q ↦ ?_
    simp only [Pi.sub_apply, Real.norm_eq_abs, ← mul_sub]
    have h1 : |A.2.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
          (Fintype.card_fin N).symm) -
        B.2.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
          (Fintype.card_fin N).symm)| ≤ (N : ℝ) * ε := by
      have h := A.2.abs_eigenvalues₀_sub_le_of_entry_le B.2 hentry
        ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast (Fintype.card_fin N).symm)
      exact h.trans_eq (by rw [Fintype.card_fin])
    have h2 : |A.2.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm) -
        B.2.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)| ≤ (N : ℝ) * ε := by
      have h := A.2.abs_eigenvalues₀_sub_le_of_entry_le B.2 hentry
        (i.rev.cast (Fintype.card_fin N).symm)
      exact h.trans_eq (by rw [Fintype.card_fin])
    have hsub_eq :
        (A.2.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
            (Fintype.card_fin N).symm) -
          A.2.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)) -
        (B.2.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
            (Fintype.card_fin N).symm) -
          B.2.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)) =
        (A.2.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
            (Fintype.card_fin N).symm) -
          B.2.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
            (Fintype.card_fin N).symm)) -
        (A.2.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm) -
          B.2.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm)) := by ring
    rw [hsub_eq, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) hρ_nn)]
    have hdiff :
        |(A.2.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
            (Fintype.card_fin N).symm) -
          B.2.eigenvalues₀ ((⟨i.val + (q.val + 1), by omega⟩ : Fin N).rev.cast
            (Fintype.card_fin N).symm)) -
        (A.2.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm) -
          B.2.eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm))| ≤ 2 * (N : ℝ) * ε := by
      calc |(_ - _) - (_ - _)|
          ≤ |_ - _| + |_ - _| := abs_sub _ _
        _ ≤ (N : ℝ) * ε + (N : ℝ) * ε := add_le_add h1 h2
        _ = 2 * (N : ℝ) * ε := by ring
    calc (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) * |_|
        ≤ (N : ℝ) * 1 * (2 * (N : ℝ) * ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hρ_le1 (Nat.cast_nonneg N)) hdiff
            (abs_nonneg _) (by positivity)
      _ = 2 * (N : ℝ) ^ 2 * ε := by ring
  calc L_O * ‖_ - _‖ ≤ L_O * (2 * (N : ℝ) ^ 2 * ε) := mul_le_mul_of_nonneg_left hnorm_le hL_O
    _ = 2 * L_O * (N : ℝ) ^ 2 * ε := by ring

/-- Uniform bulk lower bound on the semicircle density at a classical location `γ_{i.rev}`:
when `κ' * N ≤ i + 1 ≤ (1 - κ') * N`, `stdSemicircleDensity γ ≥ (2 π)⁻¹ √(κ' / 4)`. -/
theorem stdSemicircleDensity_bulk_lo {N : ℕ} (hN : 1 ≤ N) {κ' : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) {i : Fin N}
    (hi_lo : κ' * (N : ℝ) ≤ (i.val + 1 : ℝ))
    (hi_hi : (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ)) :
    (2 * Real.pi)⁻¹ * Real.sqrt (κ' / 4) ≤
      stdSemicircleDensity (semicircleClassicalLocation N i.rev) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set γ := semicircleClassicalLocation N i.rev
  have hmin_ge_i : κ' * (N : ℝ) ≤ (min (i.rev.val + 1) (N - i.rev.val) : ℕ) := by
    have hrev_val : i.rev.val = N - (i.val + 1) := Fin.val_rev i
    have h1 : i.rev.val + 1 = N - i.val := by omega
    have h2 : N - i.rev.val = i.val + 1 := by omega
    rw [h1, h2]
    have hle1 : κ' * (N : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; exact hi_lo
    have hle2 : κ' * (N : ℝ) ≤ ((N - i.val : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; linarith
    rcases le_total (N - i.val) (i.val + 1) with hmin | hmin
    · rw [min_eq_left hmin]; exact hle2
    · rw [min_eq_right hmin]; exact hle1
  have hγ_mem : γ ∈ Ioo (-2 : ℝ) 2 := semicircleClassicalLocation_mem_Ioo N i.rev
  have h4_sub : κ' / 4 ≤ 4 - γ ^ 2 := by
    have hc : 1 / 2 - |cdf (semicircleReal 0 1) γ - 1 / 2| =
        (min (i.rev.val + 1) (N - i.rev.val) - 1 / 2 : ℝ) / (N : ℝ) := by
      dsimp only [γ]
      rw [semicircleClassicalLocation_def]
      have hk_le : (i.rev.val : ℝ) + 1 ≤ N := by exact_mod_cast i.rev.isLt
      have hq := cdf_semicircleQuantile (u := (((N : ℝ) - i.rev.val) - 1 / 2) / (N : ℝ))
        ⟨div_pos (by linarith) hN_pos,
          (div_lt_one hN_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i.rev.val])⟩
      rw [hq]
      rcases le_total (i.rev.val + 1) (N - i.rev.val) with hmin | hmin
      · rw [min_eq_left hmin, Nat.cast_add, Nat.cast_one]
        have hpos : 0 ≤ (((N : ℝ) - i.rev.val) - 1 / 2) / (N : ℝ) - 1 / 2 := by
          rw [sub_nonneg, le_div_iff₀ hN_pos]
          have h2 : ((i.rev.val + 1 : ℕ) : ℝ) ≤ ((N - i.rev.val : ℕ) : ℝ) := by exact_mod_cast hmin
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub i.rev.isLt.le] at h2
          linarith
        rw [abs_of_nonneg hpos]; field_simp [hN_pos.ne']; ring
      · rw [min_eq_right hmin, Nat.cast_sub i.rev.isLt.le]
        have hneg : (((N : ℝ) - i.rev.val) - 1 / 2) / (N : ℝ) - 1 / 2 ≤ 0 := by
          rw [sub_nonpos, div_le_iff₀ hN_pos]
          have h2 : ((N - i.rev.val : ℕ) : ℝ) ≤ ((i.rev.val + 1 : ℕ) : ℝ) := by exact_mod_cast hmin
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub i.rev.isLt.le] at h2
          linarith
        rw [abs_of_nonpos hneg]; field_simp [hN_pos.ne']; ring
    have hdist_edge : κ' / 2 ≤ 2 - |γ| := by
      have h1 : κ' / 2 ≤ (min (i.rev.val + 1) (N - i.rev.val) - 1 / 2 : ℝ) / (N : ℝ) := by
        have hge1 : (1 : ℝ) ≤ (min (i.rev.val + 1) (N - i.rev.val) : ℕ) := by
          have : 1 ≤ min (i.rev.val + 1) (N - i.rev.val) := le_min (Nat.succ_pos _) (by omega)
          exact_mod_cast this
        rw [le_div_iff₀ hN_pos]; linarith
      have hcdf_bd : 1 / 2 - |cdf (semicircleReal 0 1) γ - 1 / 2| ≤ (2 - |γ|) / Real.pi := by
        have hdens (t : ℝ) : stdSemicircleDensity t ≤ (Real.pi)⁻¹ := by
          rw [stdSemicircleDensity_def]
          have hsq : Real.sqrt (4 - t ^ 2) ≤ 2 := by
            rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
          calc (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2)
              ≤ (2 * Real.pi)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = (Real.pi)⁻¹ := by field_simp [Real.pi_pos.ne']
        have hcont : Continuous stdSemicircleDensity := by
          have : stdSemicircleDensity = fun t ↦ (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2) :=
            funext stdSemicircleDensity_def
          rw [this]; fun_prop
        have hint (a b : ℝ) (hab : a ≤ b) :
            cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a ≤ (Real.pi)⁻¹ * (b - a) := by
          have hd := fun t (_ : t ∈ uIcc a b) ↦ hasDerivAt_cdf_semicircleReal_zero_one t
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (hcont.intervalIntegrable a b)
          rw [← hftc]
          calc ∫ t in a..b, stdSemicircleDensity t
              ≤ ∫ _t in a..b, (Real.pi)⁻¹ :=
                intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable a b)
                  intervalIntegrable_const fun t _ ↦ hdens t
            _ = (Real.pi)⁻¹ * (b - a) := by simp [mul_comm]
        have hc0 : cdf (semicircleReal 0 1) (-2) = 0 :=
          cdf_semicircleReal_zero_one_of_le_neg_two le_rfl
        have hc1 : cdf (semicircleReal 0 1) 2 = 1 :=
          cdf_semicircleReal_zero_one_of_two_le le_rfl
        have hlo := hint (-2) γ hγ_mem.1.le
        have hhi := hint γ 2 hγ_mem.2.le
        rw [hc0, sub_zero] at hlo
        rw [hc1] at hhi
        have habs_le : 1 / 2 - |cdf (semicircleReal 0 1) γ - 1 / 2| =
            min (cdf (semicircleReal 0 1) γ) (1 - cdf (semicircleReal 0 1) γ) := by
          rcases le_total (1 / 2 : ℝ) (cdf (semicircleReal 0 1) γ) with h | h
          · rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]; ring
          · rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring
        rw [habs_le]
        rcases le_total 0 γ with hγ0 | hγ0
        · rw [abs_of_nonneg hγ0]
          exact (min_le_right _ _).trans (by simpa [div_eq_inv_mul] using hhi)
        · rw [abs_of_nonpos hγ0]
          exact (min_le_left _ _).trans (by
            have : γ - -2 = 2 - -γ := by ring
            rw [this] at hlo; simpa [div_eq_inv_mul] using hlo)
      have h2 : κ' / 2 ≤ (2 - |γ|) / Real.pi := by linarith
      have hpi := Real.pi_gt_three
      have : (κ' / 2) * Real.pi ≤ 2 - |γ| := (le_div_iff₀ Real.pi_pos).mp h2
      have hκ_pos : 0 < κ' := hκ'.1
      nlinarith
    have hfac : 4 - γ ^ 2 = (2 - |γ|) * (2 + |γ|) := by
      calc 4 - γ ^ 2 = 4 - |γ| ^ 2 := by rw [sq_abs]
        _ = (2 - |γ|) * (2 + |γ|) := by ring
    rw [hfac]; nlinarith [abs_nonneg γ, hκ'.1]
  rw [stdSemicircleDensity_def]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4_sub) (by positivity)

private lemma continuous_smoothedCount_symMatrixOfUpper {N : ℕ} {η : ℝ} (hη : 0 < η) (u : ℝ) :
    Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      bggSmoothCnt (symMatrixOfUpper x) η u) := by
  have hjoint (t : ℝ) : Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      (((symMatrixOfUpper x - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im) := by
    have hz : 0 < ((t : ℂ) + (η : ℂ) * I).im := by simpa using hη
    have htr : Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        ∑ a : Fin N, ((symMatrixOfUpper x - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹ a a).im) :=
      continuous_finsetSum _ fun a _ ↦
        Complex.continuous_im.comp ((continuous_apply a).comp
          ((continuous_apply a).comp (continuous_resolvent_symMatrixOfUpper hz)))
    refine htr.congr fun x ↦ ?_
    simp [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
  have hmeas (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
      AEStronglyMeasurable (fun t : ℝ ↦
        (((symMatrixOfUpper x - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im)
        (volume.restrict (uIoc (-4 : ℝ) u)) := by
    have hcont_t : Continuous (fun t : ℝ ↦
        (((symMatrixOfUpper x - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im) := by
      have hA := isHermitian_symMatrixOfUpper x
      refine Continuous.comp Complex.continuous_im ?_
      have hentry (a : Fin N) : Continuous (fun t : ℝ ↦
          (symMatrixOfUpper x - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹ a a) := by
        rw [continuous_iff_continuousAt]
        intro t₀
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε * η ^ 2, by positivity, fun t ht ↦ ?_⟩
        rw [dist_eq_norm, Real.norm_eq_abs] at ht
        rw [dist_eq_norm]
        have hsub := bgg_norm_res_apply_sub_le hA (z := (t : ℂ) + (η : ℂ) * I)
          (w := (t₀ : ℂ) + (η : ℂ) * I) (by simpa using hη) (by simpa using hη) a a
        have hdiff_z : ‖((t : ℂ) + (η : ℂ) * I) - ((t₀ : ℂ) + (η : ℂ) * I)‖ = |t - t₀| := by
          rw [show ((t : ℂ) + (η : ℂ) * I) - ((t₀ : ℂ) + (η : ℂ) * I) = ((t - t₀ : ℝ) : ℂ) by
            push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
        have hle : ‖(symMatrixOfUpper x - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹ a a -
            (symMatrixOfUpper x - ((t₀ : ℂ) + (η : ℂ) * I) • 1)⁻¹ a a‖ ≤ |t - t₀| / η ^ 2 := by
          rw [hdiff_z] at hsub; simpa [sq] using hsub
        calc ‖_ - _‖ ≤ |t - t₀| / η ^ 2 := hle
          _ < (ε * η ^ 2) / η ^ 2 := div_lt_div_of_pos_right ht (sq_pos_of_pos hη)
          _ = ε := by field_simp [hη.ne']
      exact (continuous_finsetSum _ fun a _ ↦ hentry a).congr fun t ↦ rfl
    exact hcont_t.aestronglyMeasurable
  have hbd (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
      ∀ᵐ (t : ℝ) ∂(volume.restrict (uIoc (-4 : ℝ) u)),
        ‖(((symMatrixOfUpper x - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im‖ ≤ (N : ℝ) / η := by
    refine .of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs]
    have htr : (((symMatrixOfUpper x - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im =
        ∑ a : Fin N, ((symMatrixOfUpper x - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹ a a).im := by
      simp [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
    rw [htr]
    calc |∑ a : Fin N, ((symMatrixOfUpper x - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹ a a).im|
        ≤ ∑ a : Fin N, |((symMatrixOfUpper x - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹ a a).im| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin N, η⁻¹ := Finset.sum_le_sum fun a _ ↦
          (Complex.abs_im_le_norm _).trans (by
            simpa using norm_resolvent_apply_le (isHermitian_symMatrixOfUpper x)
              (z := (t : ℂ) + (η : ℂ) * I) (by simpa using hη) a a)
      _ = (N : ℝ) / η := by simp [div_eq_mul_inv]
  have hint_const : Integrable (fun _ : ℝ ↦ (N : ℝ) / η) (volume.restrict (uIoc (-4 : ℝ) u)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hcont_set : Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      ∫ t in uIoc (-4 : ℝ) u,
        (((symMatrixOfUpper x - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im) :=
    continuous_of_dominated hmeas hbd hint_const (.of_forall fun t ↦ hjoint t)
  have hcont_ii : Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      ∫ t in (-4 : ℝ)..u,
        (((symMatrixOfUpper x - ((t : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im) := by
    by_cases h : -4 ≤ u
    · refine hcont_set.congr fun x ↦ ?_
      rw [intervalIntegral.integral_of_le h, uIoc_of_le h]
    · push Not at h
      refine hcont_set.neg.congr fun x ↦ ?_
      simp only [Pi.neg_apply, intervalIntegral.integral_of_ge h.le, uIoc_of_ge h.le]
  exact (continuous_const.mul hcont_ii).congr fun x ↦ (bggSmoothCnt_def _ _ _).symm

/-- Global continuity of `x ↦ smoothedGapFunctional O i L₀ η (symMatrixOfUpper x)`. -/
theorem continuous_smoothedGapFunctional_symMatrixOfUpper {N m : ℕ} {O : (Fin m → ℝ) → ℝ}
    (hO_cd : ContDiff ℝ ∞ O) (i : Fin N) {L₀ η : ℝ} (hη : 0 < η)
    (hint_mp : Integrable (fun E : Fin (m + 1) → ℝ ↦
      |mixedPartial (m + 1) (gapTestFn N O i L₀) E|) volume) :
    Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      smoothedGapFunctional O i L₀ η (symMatrixOfUpper x)) := by
  set w := mixedPartial (m + 1) (gapTestFn N O i L₀)
  have hw_cont : Continuous w :=
    (contDiff_mixedPartial (m + 1) (contDiff_gapTestFn N hO_cd i L₀)).continuous
  have hmeas (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
      AEStronglyMeasurable (fun E : Fin (m + 1) → ℝ ↦ w E *
        ∏ r : Fin (m + 1),
          smoothStep (bggSmoothCnt (symMatrixOfUpper x) η (E r) - ((i.val + r.val : ℕ) : ℝ)))
        volume :=
    (hw_cont.mul (continuous_finsetProd _ fun r _ ↦
      contDiff_smoothStep.continuous.comp
        (((continuous_smoothedCount (isHermitian_symMatrixOfUpper x) hη).comp
          (continuous_apply r)).sub continuous_const))).aestronglyMeasurable
  have hbd (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
      ∀ᵐ E : Fin (m + 1) → ℝ ∂volume,
        ‖w E * ∏ r : Fin (m + 1),
          smoothStep (bggSmoothCnt (symMatrixOfUpper x) η (E r) - ((i.val + r.val : ℕ) : ℝ))‖ ≤
          |w E| := by
    refine .of_forall fun E ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ by
      rw [abs_of_nonneg (smoothStep_nonneg _)]; exact smoothStep_le_one _).trans_eq
      Finset.prod_const_one
  have hpt_cont : ∀ᵐ E : Fin (m + 1) → ℝ ∂volume,
      Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        w E * ∏ r : Fin (m + 1),
          smoothStep (bggSmoothCnt (symMatrixOfUpper x) η (E r) - ((i.val + r.val : ℕ) : ℝ))) :=
    .of_forall fun E ↦ continuous_const.mul (continuous_finsetProd _ fun r _ ↦
      contDiff_smoothStep.continuous.comp
        ((continuous_smoothedCount_symMatrixOfUpper hη (E r)).sub continuous_const))
  exact (continuous_const.mul
    (continuous_of_dominated hmeas hbd hint_mp hpt_cont)).congr fun x ↦
      (smoothedGapFunctional_def _ _ _ _ _).symm

/-- Global bound `|smoothedGapFunctional O i L₀ η A| ≤ ∫ |mixedPartial (gapTestFn)|`. -/
theorem abs_smoothedGapFunctional_le {N m : ℕ} {O : (Fin m → ℝ) → ℝ}
    (hO_cd : ContDiff ℝ ∞ O) (i : Fin N) {L₀ η : ℝ} (hη : 0 < η)
    (hint_mp : Integrable (fun E : Fin (m + 1) → ℝ ↦
      |mixedPartial (m + 1) (gapTestFn N O i L₀) E|) volume)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    |smoothedGapFunctional O i L₀ η A| ≤
      ∫ E : Fin (m + 1) → ℝ, |mixedPartial (m + 1) (gapTestFn N O i L₀) E| := by
  set w := mixedPartial (m + 1) (gapTestFn N O i L₀)
  rw [smoothedGapFunctional_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hw_cont : Continuous w :=
    (contDiff_mixedPartial (m + 1) (contDiff_gapTestFn N hO_cd i L₀)).continuous
  have hprod_le (E : Fin (m + 1) → ℝ) :
      |∏ r : Fin (m + 1),
        smoothStep (bggSmoothCnt A η (E r) - ((i.val + r.val : ℕ) : ℝ))| ≤ 1 := by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ by
      rw [abs_of_nonneg (smoothStep_nonneg _)]; exact smoothStep_le_one _).trans_eq
      Finset.prod_const_one
  have hint_abs : Integrable (fun E : Fin (m + 1) → ℝ ↦
      |w E * ∏ r : Fin (m + 1),
        smoothStep (bggSmoothCnt A η (E r) - ((i.val + r.val : ℕ) : ℝ))|) volume := by
    refine hint_mp.mono' ((hw_cont.mul (continuous_finsetProd _ fun r _ ↦
      contDiff_smoothStep.continuous.comp
        (((continuous_smoothedCount hA hη).comp (continuous_apply r)).sub
          continuous_const))).abs.aestronglyMeasurable) (.of_forall fun E ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hprod_le E)
  calc |∫ E, w E * ∏ r, smoothStep (bggSmoothCnt A η (E r) - ((i.val + r.val : ℕ) : ℝ))|
      ≤ ∫ E, |w E * ∏ r, smoothStep (bggSmoothCnt A η (E r) - ((i.val + r.val : ℕ) : ℝ))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ E, |w E| := integral_mono hint_abs hint_mp fun E ↦ by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hprod_le E)

end BulkGapObservable

/-! ### 2. Rank-2 resolvent perturbation and vertical Ward monotonicity -/

section ResolventBounds

/-- Updating a single upper-triangular coordinate `e` to `t` adds `t • symmElementary e.1.1 e.1.2`
to the matrix with coordinate `e` zeroed out. -/
theorem symMatrixOfUpper_update_eq {N : ℕ}
    (z : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)
    (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) (t : ℝ) :
    symMatrixOfUpper (Function.update z e t) =
      symMatrixOfUpper (Function.update z e 0) + t • Matrix.symmElementary e.1.1 e.1.2 := by
  ext p q
  rw [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    symMatrixOfUpper_apply_eq_upperIdx, symMatrixOfUpper_apply_eq_upperIdx]
  by_cases h : upperIdx p q = e
  · rw [h, Function.update_self, Function.update_self, Complex.ofReal_zero, zero_add]
    have hpq : (p = e.1.1 ∧ q = e.1.2) ∨ (p = e.1.2 ∧ q = e.1.1) := by
      have hval := congr_arg Subtype.val h
      rw [upperIdx_def] at hval
      split_ifs at hval with hpq'
      · exact Or.inl ⟨congr_arg Prod.fst hval, congr_arg Prod.snd hval⟩
      · exact Or.inr ⟨congr_arg Prod.snd hval, congr_arg Prod.fst hval⟩
    by_cases heq : e.1.1 = e.1.2
    · rw [Matrix.symmElementary_def]; simp only [heq, ↓reduceIte]
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [heq]
    · rw [Matrix.symmElementary_def]; simp only [heq, ↓reduceIte, Matrix.add_apply]
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [heq, Ne.symm heq]
      · simp [heq, Ne.symm heq]
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    have hnot1 : ¬(p = e.1.1 ∧ q = e.1.2) := by
      rintro ⟨rfl, rfl⟩; apply h; ext <;> simp [upperIdx_def, e.2]
    have hnot2 : ¬(p = e.1.2 ∧ q = e.1.1) := by
      rintro ⟨rfl, rfl⟩; apply h; ext
      · by_cases heq : e.1.1 = e.1.2
        · simp [upperIdx_def, heq]
        · have hlt : ¬(e.1.2 ≤ e.1.1) := not_le.mpr (lt_of_le_of_ne e.2 heq)
          simp [upperIdx_def, hlt]
      · by_cases heq : e.1.1 = e.1.2
        · simp [upperIdx_def, heq]
        · have hlt : ¬(e.1.2 ≤ e.1.1) := not_le.mpr (lt_of_le_of_ne e.2 heq)
          simp [upperIdx_def, hlt]
    have hzero : Matrix.symmElementary e.1.1 e.1.2 p q = 0 := by
      rw [Matrix.symmElementary_def]
      split_ifs with heq
      · simp only [Matrix.single_apply, ite_eq_right_iff, one_ne_zero, imp_false]
        rintro ⟨rfl, rfl⟩; exact hnot1 ⟨rfl, heq⟩
      · rw [Matrix.add_apply]
        have h1 : Matrix.single e.1.1 e.1.2 (1 : ℂ) p q = 0 := by
          simp only [Matrix.single_apply, ite_eq_right_iff, one_ne_zero, imp_false]
          rintro ⟨rfl, rfl⟩; exact hnot1 ⟨rfl, rfl⟩
        have h2 : Matrix.single e.1.2 e.1.1 (1 : ℂ) p q = 0 := by
          simp only [Matrix.single_apply, ite_eq_right_iff, one_ne_zero, imp_false]
          rintro ⟨rfl, rfl⟩; exact hnot2 ⟨rfl, rfl⟩
        rw [h1, h2, add_zero]
    rw [hzero, mul_zero, add_zero]

private lemma hasDerivAt_resolvent_im {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (x : ℝ) {y : ℝ} (hy : 0 < y) (p q : Fin N) :
    HasDerivAt (fun s : ℝ ↦ (A - ((x : ℂ) + (s : ℂ) * I) • 1)⁻¹ p q)
      (I * ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ *
        (A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹) p q) y := by
  set G : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s ↦ (A - ((x : ℂ) + (s : ℂ) * I) • 1)⁻¹
  have hcont_G : ContinuousAt G y := by
    refine continuousAt_pi.mpr fun a ↦ continuousAt_pi.mpr fun b ↦ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (y / 2) (ε * (y / 2) ^ 2 / 2), by positivity, fun s hs ↦ ?_⟩
    rw [dist_eq_norm, Real.norm_eq_abs] at hs
    have hs1 : |s - y| < y / 2 := lt_of_lt_of_le hs (min_le_left _ _)
    have hs2 : |s - y| < ε * (y / 2) ^ 2 / 2 := lt_of_lt_of_le hs (min_le_right _ _)
    have hs_pos : y / 2 < s := by linarith [(abs_lt.mp hs1).1]
    have hsub := bgg_norm_res_apply_sub_le hA (z := (x : ℂ) + (s : ℂ) * I)
      (w := (x : ℂ) + (y : ℂ) * I) (by simpa using (by linarith : 0 < s)) (by simpa using hy) a b
    have hdiff_z : ‖((x : ℂ) + (s : ℂ) * I) - ((x : ℂ) + (y : ℂ) * I)‖ = |s - y| := by
      rw [show ((x : ℂ) + (s : ℂ) * I) - ((x : ℂ) + (y : ℂ) * I) = ((s - y : ℝ) : ℂ) * I by
        push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [dist_eq_norm]
    have hprod : (y / 2) ^ 2 ≤ s * y := by nlinarith
    calc ‖G s a b - G y a b‖ ≤ |s - y| / (s * y) := by rw [hdiff_z] at hsub; simpa [G] using hsub
      _ ≤ |s - y| / (y / 2) ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
      _ < (ε * (y / 2) ^ 2 / 2) / (y / 2) ^ 2 := div_lt_div_of_pos_right hs2 (by positivity)
      _ = ε / 2 := by field_simp [hy.ne']
      _ < ε := by linarith
  have hres_diff (s : ℝ) (hs : 0 < s) :
      G s - G y = (((s - y : ℝ) : ℂ) * I) • (G s * G y) := by
    have hus : IsUnit (A - ((x : ℂ) + (s : ℂ) * I) • 1).det :=
      (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hs.ne')).map Matrix.detMonoidHom
    have huy : IsUnit (A - ((x : ℂ) + (y : ℂ) * I) • 1).det :=
      (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hy.ne')).map Matrix.detMonoidHom
    have h1 : (A - ((x : ℂ) + (y : ℂ) * I) • 1) - (A - ((x : ℂ) + (s : ℂ) * I) • 1) =
        (((s - y : ℝ) : ℂ) * I) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
          Complex.ofReal_sub]
        ring
      · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hab,
          mul_zero, sub_zero, sub_self]
    calc G s - G y
        = G s * 1 - 1 * G y := by rw [Matrix.mul_one, Matrix.one_mul]
      _ = G s * ((A - ((x : ℂ) + (y : ℂ) * I) • 1) * G y) -
          (G s * (A - ((x : ℂ) + (s : ℂ) * I) • 1)) * G y := by
            rw [Matrix.mul_nonsing_inv _ huy, Matrix.nonsing_inv_mul _ hus]
      _ = G s * ((A - ((x : ℂ) + (y : ℂ) * I) • 1) -
            (A - ((x : ℂ) + (s : ℂ) * I) • 1)) * G y := by
            rw [← Matrix.mul_assoc (G s), ← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = G s * ((((s - y : ℝ) : ℂ) * I) • 1) * G y := by rw [h1]
      _ = (((s - y : ℝ) : ℂ) * I) • (G s * G y) := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun s : ℝ ↦ I * (G s * G y) p q) (𝓝[≠] y) (𝓝 (I * (G y * G y) p q)) := by
    have hmul : ContinuousAt (fun s : ℝ ↦ I * (G s * G y) p q) y :=
      continuousAt_const.mul ((continuous_apply q).continuousAt.comp
        ((continuous_apply p).continuousAt.comp (hcont_G.mul continuousAt_const)))
    exact hmul.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hnhds : Ioi (0 : ℝ) ∈ 𝓝[≠] y := mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hy)
  filter_upwards [hnhds, self_mem_nhdsWithin] with s hs hne
  have hne' : s - y ≠ 0 := sub_ne_zero.mpr hne
  change I * (G s * G y) p q = slope (fun u : ℝ ↦ G u p q) y s
  rw [slope_def_module, show G s p q - G y p q = (G s - G y) p q from rfl, hres_diff s hs,
    Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv]
  have hne_c : ((s - y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne'
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne_c, one_mul]

private lemma norm_resolvent_sq_apply_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (p q : Fin N) :
    ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) p q‖ ≤
      Real.sqrt (((A - z • 1)⁻¹ p p).im / z.im) * Real.sqrt (((A - z • 1)⁻¹ q q).im / z.im) := by
  set G := (A - z • 1)⁻¹
  calc ‖(G * G) p q‖
      = ‖∑ r : Fin N, G p r * G r q‖ := by rfl
    _ ≤ ∑ r : Fin N, ‖G p r * G r q‖ := norm_sum_le _ _
    _ = ∑ r : Fin N, ‖G p r‖ * ‖G r q‖ := by simp_rw [norm_mul]
    _ ≤ Real.sqrt (∑ r : Fin N, ‖G p r‖ ^ 2) * Real.sqrt (∑ r : Fin N, ‖G r q‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt ((G p p).im / z.im) * Real.sqrt ((G q q).im / z.im) := by
        rw [sum_norm_resolvent_row_sq hA hz p, sum_norm_resolvent_col_sq hA hz q]

private lemma im_resolvent_diag_vertical_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (x : ℝ) {η η_min : ℝ} (hη : 0 < η) (hle : η ≤ η_min) (p : Fin N) :
    η * ((A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ p p).im ≤
      η_min * ((A - ((x : ℂ) + (η_min : ℂ) * I) • 1)⁻¹ p p).im := by
  set f : ℝ → ℝ := fun y ↦ y * ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ p p).im
  have hderiv (y : ℝ) (hy : 0 < y) : HasDerivAt f
      (((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ p p).im +
        y * (((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ *
          (A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹) p p).re) y := by
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_resolvent_im hA x hy p p)
    exact ((hasDerivAt_id y).mul him).congr_deriv (by simp [Complex.mul_im])
  have hmono : MonotoneOn f (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      fun y hy ↦ ?_
    have hy' : 0 < y := interior_subset hy
    rw [(hderiv y hy').deriv]
    have hsq := norm_resolvent_sq_apply_le hA (z := (x : ℂ) + (y : ℂ) * I)
      (by simpa using hy') p p
    have him_nn : 0 ≤ ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ p p).im := by
      have hw := sum_norm_resolvent_row_sq hA (z := (x : ℂ) + (y : ℂ) * I)
        (by simpa using hy') p
      have hw' : ∑ r : Fin N, ‖(A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ p r‖ ^ 2 =
          ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ p p).im / y := by
        simpa using hw
      have hnn : 0 ≤ ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ p p).im / y := by
        rw [← hw']
        exact Finset.sum_nonneg fun r _ ↦ sq_nonneg _
      have hm := mul_nonneg hnn hy'.le
      rwa [div_mul_cancel₀ _ hy'.ne'] at hm
    have hmul_sq : Real.sqrt (((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ p p).im / y) *
        Real.sqrt (((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ p p).im / y) =
        ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ p p).im / y :=
      Real.mul_self_sqrt (div_nonneg him_nn hy'.le)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero] at hsq
    rw [hmul_sq] at hsq
    have hre_ge : -(((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ p p).im / y) ≤
        (((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ *
          (A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹) p p).re := by
      have h1 : |(((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ *
          (A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹) p p).re| ≤
          ((A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹ p p).im / y :=
        (Complex.abs_re_le_norm _).trans hsq
      linarith [(abs_le.mp h1).1]
    have hmul := mul_le_mul_of_nonneg_left hre_ge hy'.le
    rw [mul_neg, mul_div_cancel₀ _ hy'.ne'] at hmul
    linarith
  exact hmono hη (lt_of_lt_of_le hη hle) hle

/-- Vertical Ward descent bound: if `‖G(x + i η_min)‖_max ≤ M` and `0 < η ≤ η_min`, then
`‖G(x + i η)‖_max ≤ 2 (η_min / η) M`. -/
theorem norm_resolvent_vertical_drop_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (x : ℝ) {η η_min M : ℝ} (hη : 0 < η) (hle : η ≤ η_min) (hM : 0 < M)
    (hG : ∀ p q : Fin N, ‖(A - ((x : ℂ) + (η_min : ℂ) * I) • 1)⁻¹ p q‖ ≤ M) :
    ∀ p q : Fin N, ‖(A - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q‖ ≤ 2 * (η_min / η) * M := by
  intro p q
  set G : ℝ → Matrix (Fin N) (Fin N) ℂ := fun y ↦ (A - ((x : ℂ) + (y : ℂ) * I) • 1)⁻¹
  have hη_min_pos : 0 < η_min := lt_of_lt_of_le hη hle
  have hderiv : ∀ y ∈ uIcc η η_min, HasDerivAt (fun s ↦ G s p q) (I * (G y * G y) p q) y := by
    intro y hy
    rw [uIcc_of_le hle] at hy
    exact hasDerivAt_resolvent_im hA x (lt_of_lt_of_le hη hy.1) p q
  have hcont_d : ContinuousOn (fun y : ℝ ↦ I * (G y * G y) p q) (uIcc η η_min) := by
    rw [uIcc_of_le hle]
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hη hy.1
    have hG_cont : ContinuousAt G y := by
      have h1 (a b : Fin N) : ContinuousAt (fun s ↦ G s a b) y :=
        (hasDerivAt_resolvent_im hA x hy_pos a b).continuousAt
      exact continuousAt_pi.mpr fun a ↦ continuousAt_pi.mpr fun b ↦ h1 a b
    exact (continuousAt_const.mul ((continuous_apply q).continuousAt.comp
      ((continuous_apply p).continuousAt.comp (hG_cont.mul hG_cont)))).continuousWithinAt
  have hftc : G η_min p q - G η p q = ∫ y in η..η_min, I * (G y * G y) p q :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_d.intervalIntegrable).symm
  have hbd_deriv (y : ℝ) (hy : y ∈ Icc η η_min) :
      ‖I * (G y * G y) p q‖ ≤ (η_min * M) / y ^ 2 := by
    have hy_pos : 0 < y := lt_of_lt_of_le hη hy.1
    rw [norm_mul, Complex.norm_I, one_mul]
    have hsq := norm_resolvent_sq_apply_le hA (z := (x : ℂ) + (y : ℂ) * I) (by simpa using hy_pos)
      p q
    simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero] at hsq
    have him_le (r : Fin N) : (G y r r).im / y ≤ (η_min * M) / y ^ 2 := by
      have h1 := im_resolvent_diag_vertical_le hA x hy_pos hy.2 r
      have h2 : (G η_min r r).im ≤ M :=
        (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hG r r))
      have h3 : y * (G y r r).im ≤ η_min * M :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hη_min_pos.le)
      rw [div_le_div_iff₀ hy_pos (sq_pos_of_pos hy_pos)]
      nlinarith
    refine hsq.trans ?_
    calc Real.sqrt ((G y p p).im / y) * Real.sqrt ((G y q q).im / y)
        ≤ Real.sqrt ((η_min * M) / y ^ 2) * Real.sqrt ((η_min * M) / y ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (him_le p)) (Real.sqrt_le_sqrt (him_le q))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (η_min * M) / y ^ 2 := Real.mul_self_sqrt (by positivity)
  have hcont_rhs : ContinuousOn (fun y : ℝ ↦ (η_min * M) / y ^ 2) (uIcc η η_min) := by
    rw [uIcc_of_le hle]
    exact continuousOn_const.div (continuousOn_id.pow 2) fun y hy ↦
      (pow_ne_zero 2 (lt_of_lt_of_le hη hy.1).ne')
  have hphi : ∫ y in η..η_min, (η_min * M) / y ^ 2 = (η_min * M) * (η⁻¹ - η_min⁻¹) := by
    have hd : ∀ y ∈ uIcc η η_min,
        HasDerivAt (fun s : ℝ ↦ -(η_min * M) * s⁻¹) ((η_min * M) / y ^ 2) y := fun y hy ↦ by
      rw [uIcc_of_le hle] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le hη hy.1
      have h1 := (hasDerivAt_inv hy_pos.ne').const_mul (-(η_min * M))
      exact h1.congr_deriv (by field_simp [hy_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_rhs.intervalIntegrable]; ring
  have hdiff_le : ‖G η_min p q - G η p q‖ ≤ (η_min / η) * M := by
    calc ‖G η_min p q - G η p q‖
        = ‖∫ y in η..η_min, I * (G y * G y) p q‖ := by rw [hftc]
      _ ≤ ∫ y in η..η_min, ‖I * (G y * G y) p q‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ y in η..η_min, (η_min * M) / y ^ 2 :=
          intervalIntegral.integral_mono_on hle hcont_d.norm.intervalIntegrable
            hcont_rhs.intervalIntegrable hbd_deriv
      _ = (η_min * M) * (η⁻¹ - η_min⁻¹) := hphi
      _ = (η_min / η) * M - M := by field_simp [hη.ne', hη_min_pos.ne']
      _ ≤ (η_min / η) * M := by linarith
  have hratio_ge1 : 1 ≤ η_min / η := (one_le_div hη).mpr hle
  calc ‖G η p q‖ = ‖G η_min p q - (G η_min p q - G η p q)‖ := by ring_nf
    _ ≤ ‖G η_min p q‖ + ‖G η_min p q - G η p q‖ := norm_sub_le _ _
    _ ≤ M + (η_min / η) * M := add_le_add (hG p q) hdiff_le
    _ ≤ (η_min / η) * M + (η_min / η) * M := by nlinarith
    _ = 2 * (η_min / η) * M := by ring

end ResolventBounds

/-! ### 3. Taylor remainder, sub-Gaussian arbitrary moments, and truncation moment shifts -/

section MomentAndTaylor

/-- Order-`n` Taylor remainder bound on `[-R, R]` for a `C^∞` real function. -/
theorem abs_sub_taylor_sum_le :
    ∀ (n : ℕ) {f : ℝ → ℝ} (_hf : ContDiff ℝ ∞ f) {R M : ℝ} (_hR : 0 < R) (_hM : 0 ≤ M),
      (∀ u : ℝ, |u| ≤ R → |iteratedDeriv n f u| ≤ M) →
      ∀ t : ℝ, |t| ≤ R →
        |f t - ∑ j ∈ Finset.range n, (iteratedDeriv j f 0 / (j.factorial : ℝ)) * t ^ j| ≤
          (M / (n.factorial : ℝ)) * |t| ^ n
  | 0, f, _, R, M, _, _, hbd, t, ht => by
      simpa using hbd t ht
  | n + 1, f, hf, R, M, hR, hM, hbd, t, ht => by
      set g : ℝ → ℝ := fun u ↦
        f u - ∑ j ∈ Finset.range (n + 1), (iteratedDeriv j f 0 / (j.factorial : ℝ)) * u ^ j
      have hg0 : g 0 = 0 := by
        dsimp only [g]
        rw [Finset.sum_range_succ', pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
          iteratedDeriv_zero]
        have hsum0 : ∑ k ∈ Finset.range n,
            (iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℝ)) * (0 : ℝ) ^ (k + 1) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
        rw [hsum0, zero_add, sub_self]
      have hg_deriv (u : ℝ) : HasDerivAt g (deriv f u - ∑ j ∈ Finset.range n,
          (iteratedDeriv (j + 1) f 0 / (j.factorial : ℝ)) * u ^ j) u := by
        have hf_d : HasDerivAt f (deriv f u) u :=
          (hf.differentiable (by simp)).differentiableAt.hasDerivAt
        have hsum_d : HasDerivAt (fun s : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
            (iteratedDeriv j f 0 / (j.factorial : ℝ)) * s ^ j)
            (∑ j ∈ Finset.range n, (iteratedDeriv (j + 1) f 0 / (j.factorial : ℝ)) * u ^ j) u := by
          have hrew : (fun s : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
              (iteratedDeriv j f 0 / (j.factorial : ℝ)) * s ^ j) =
              fun s ↦ (∑ k ∈ Finset.range n,
                (iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℝ)) * s ^ (k + 1)) + f 0 := by
            funext s
            rw [Finset.sum_range_succ', pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
              div_one, iteratedDeriv_zero]
          rw [hrew]
          have hd_sum : HasDerivAt (fun s : ℝ ↦ ∑ k ∈ Finset.range n,
              (iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℝ)) * s ^ (k + 1))
              (∑ k ∈ Finset.range n, (iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℝ)) *
                (((k + 1 : ℕ) : ℝ) * u ^ k)) u :=
            (HasDerivAt.sum fun k (_ : k ∈ Finset.range n) ↦
              ((hasDerivAt_pow (k + 1) u).const_mul
                (iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℝ)))).congr_of_eventuallyEq
                  (.of_forall fun s ↦ by simp)
          refine (hd_sum.add_const (f 0)).congr_deriv ?_
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hne]
        exact hf_d.sub hsum_d
      have hderiv_f_cd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
      have hih_bd : ∀ u : ℝ, |u| ≤ R → |iteratedDeriv n (deriv f) u| ≤ M := fun u hu ↦ by
        rw [← iteratedDeriv_succ']; exact hbd u hu
      have hdg_le (u : ℝ) (hu : |u| ≤ R) :
          |deriv f u - ∑ j ∈ Finset.range n,
            (iteratedDeriv (j + 1) f 0 / (j.factorial : ℝ)) * u ^ j| ≤
            (M / (n.factorial : ℝ)) * |u| ^ n := by
        have h := abs_sub_taylor_sum_le n hderiv_f_cd hR hM hih_bd u hu
        simpa only [iteratedDeriv_succ'] using h
      have hcont_dg : Continuous (fun u : ℝ ↦ deriv f u - ∑ j ∈ Finset.range n,
          (iteratedDeriv (j + 1) f 0 / (j.factorial : ℝ)) * u ^ j) :=
        hderiv_f_cd.continuous.sub (continuous_finsetSum _ fun _ _ ↦
          continuous_const.mul (continuous_pow _))
      have hftc : g t = ∫ u in (0 : ℝ)..t, (deriv f u - ∑ j ∈ Finset.range n,
          (iteratedDeriv (j + 1) f 0 / (j.factorial : ℝ)) * u ^ j) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ hg_deriv u) (hcont_dg.intervalIntegrable 0 t)
        rw [hg0, sub_zero] at h; exact h.symm
      have hint_pow (a : ℝ) (_ha : 0 ≤ a) :
          ∫ u in (0 : ℝ)..a, (M / (n.factorial : ℝ)) * u ^ n =
            (M / ((n + 1).factorial : ℝ)) * a ^ (n + 1) := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
          sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hne1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hne2 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne1, hne2]
      change |g t| ≤ (M / ((n + 1).factorial : ℝ)) * |t| ^ (n + 1)
      rw [hftc]
      rcases le_total 0 t with ht0 | ht0
      · have habs_t : |t| = t := abs_of_nonneg ht0
        calc |∫ u in (0 : ℝ)..t, _|
            ≤ ∫ u in (0 : ℝ)..t, |_| :=
              intervalIntegral.abs_integral_le_integral_abs ht0
          _ ≤ ∫ u in (0 : ℝ)..t, (M / (n.factorial : ℝ)) * u ^ n :=
              intervalIntegral.integral_mono_on ht0 (hcont_dg.abs.intervalIntegrable 0 t)
                ((continuous_const.mul (continuous_pow n)).intervalIntegrable 0 t) fun u hu ↦
                  (hdg_le u (by rw [abs_of_nonneg hu.1]; linarith [hu.2, habs_t])).trans_eq
                    (by rw [abs_of_nonneg hu.1])
          _ = (M / ((n + 1).factorial : ℝ)) * |t| ^ (n + 1) := by rw [habs_t]; exact hint_pow t ht0
      · have habs_t : |t| = -t := abs_of_nonpos ht0
        rw [intervalIntegral.integral_symm, abs_neg]
        calc |∫ u in t..(0 : ℝ), _|
            ≤ ∫ u in t..(0 : ℝ), |_| :=
              intervalIntegral.abs_integral_le_integral_abs ht0
          _ ≤ ∫ u in t..(0 : ℝ), (M / (n.factorial : ℝ)) * (-u) ^ n :=
              intervalIntegral.integral_mono_on ht0 (hcont_dg.abs.intervalIntegrable t 0)
                ((continuous_const.mul ((continuous_neg).pow n)).intervalIntegrable t 0)
                fun u hu ↦ by
                  have habs_u : |u| = -u := abs_of_nonpos hu.2
                  exact (hdg_le u (by linarith [hu.1, habs_u, habs_t])).trans_eq (by rw [habs_u])
          _ = ∫ v in (0 : ℝ)..(-t), (M / (n.factorial : ℝ)) * v ^ n := by
              have h := intervalIntegral.integral_comp_neg
                (f := fun v : ℝ ↦ (M / (n.factorial : ℝ)) * v ^ n) (a := t) (b := 0)
              simpa [neg_zero] using h
          _ = (M / ((n + 1).factorial : ℝ)) * |t| ^ (n + 1) := by
              rw [habs_t]; exact hint_pow (-t) (by linarith)

/-- Any sub-Gaussian law with MGF parameter `C_K / N` has finite `k`-th rescaled moment
`∫ |√N y|^k ≤ 2 k! exp(C_K / 2)`. -/
theorem memLp_and_integral_abs_pow_le_of_hasSubgaussianMGF {N k : ℕ} (hN : 1 ≤ N)
    {C_K : ℝ} (hCK : 0 < C_K) {νp : Measure ℝ}
    (hsg : HasSubgaussianMGF id (Real.toNNReal (C_K / (N : ℝ))) νp) :
    MemLp (fun y : ℝ ↦ Real.sqrt N * y) k νp ∧
    ∫ y, |Real.sqrt N * y| ^ k ∂νp ≤ 2 * (k.factorial : ℝ) * Real.exp (C_K / 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpow_le_exp (x : ℝ) : |x| ^ k ≤ (k.factorial : ℝ) * (Real.exp x + Real.exp (-x)) := by
    have h1 : |x| ^ k / (k.factorial : ℝ) ≤ Real.exp |x| :=
      Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k
    have h2 : |x| ^ k ≤ (k.factorial : ℝ) * Real.exp |x| := by
      have hf : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
      exact (div_le_iff₀' hf).mp h1
    have h3 : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
      · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have hint_pos : Integrable (fun y : ℝ ↦ Real.exp (Real.sqrt N * y)) νp :=
    hsg.integrable_exp_mul (Real.sqrt N)
  have hint_neg : Integrable (fun y : ℝ ↦ Real.exp (-(Real.sqrt N * y))) νp := by
    simpa [neg_mul] using hsg.integrable_exp_mul (-Real.sqrt N)
  have hint_dom : Integrable (fun y : ℝ ↦
      (k.factorial : ℝ) * (Real.exp (Real.sqrt N * y) + Real.exp (-(Real.sqrt N * y)))) νp :=
    (hint_pos.add hint_neg).const_mul _
  have hint_abs : Integrable (fun y : ℝ ↦ |Real.sqrt N * y| ^ k) νp :=
    hint_dom.mono' ((continuous_abs.comp (continuous_const.mul continuous_id)).pow k
      |>.aestronglyMeasurable) (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) k)]
        exact hpow_le_exp (Real.sqrt N * y))
  have hmeas_mul : AEStronglyMeasurable (fun y : ℝ ↦ Real.sqrt N * y) νp :=
    (continuous_const.mul continuous_id).aestronglyMeasurable
  have hmem : MemLp (fun y : ℝ ↦ Real.sqrt N * y) k νp := by
    by_cases hk0 : k = 0
    · subst hk0; simpa using memLp_zero_iff_aestronglyMeasurable.mpr hmeas_mul
    · rw [← integrable_norm_rpow_iff (p := (k : ENNReal)) hmeas_mul (by exact_mod_cast hk0)
        (ENNReal.natCast_ne_top k)]
      simpa [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast] using hint_abs
  refine ⟨hmem, ?_⟩
  have hmgf_pos : ∫ y, Real.exp (Real.sqrt N * y) ∂νp ≤ Real.exp (C_K / 2) := by
    have h := hsg.mgf_le (Real.sqrt N)
    rw [mgf] at h
    refine h.trans_eq ?_
    congr 1
    rw [Real.coe_toNNReal _ (by positivity), Real.sq_sqrt hN_pos.le]
    field_simp [hN_pos.ne']
  have hmgf_neg : ∫ y, Real.exp (-(Real.sqrt N * y)) ∂νp ≤ Real.exp (C_K / 2) := by
    have h := hsg.mgf_le (-Real.sqrt N)
    rw [mgf] at h
    have heq : (fun y : ℝ ↦ Real.exp (-(Real.sqrt N * y))) =
        fun y ↦ Real.exp (-Real.sqrt N * id y) := by funext y; simp [neg_mul]
    rw [heq]
    refine h.trans_eq ?_
    congr 1
    rw [Real.coe_toNNReal _ (by positivity), neg_sq, Real.sq_sqrt hN_pos.le]
    field_simp [hN_pos.ne']
  calc ∫ y, |Real.sqrt N * y| ^ k ∂νp
      ≤ ∫ y, (k.factorial : ℝ) *
          (Real.exp (Real.sqrt N * y) + Real.exp (-(Real.sqrt N * y))) ∂νp :=
        integral_mono hint_abs hint_dom fun y ↦ hpow_le_exp _
    _ = (k.factorial : ℝ) * ((∫ y, Real.exp (Real.sqrt N * y) ∂νp) +
          ∫ y, Real.exp (-(Real.sqrt N * y)) ∂νp) := by
        rw [integral_const_mul, integral_add hint_pos hint_neg]
    _ ≤ (k.factorial : ℝ) * (Real.exp (C_K / 2) + Real.exp (C_K / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add hmgf_pos hmgf_neg) (by positivity)
    _ = 2 * (k.factorial : ℝ) * Real.exp (C_K / 2) := by ring

private lemma abs_sub_pow_shift_le {a c : ℝ} (j : ℕ) :
    |(a - c) ^ j - a ^ j| ≤
      |c| * (j : ℝ) * (2 : ℝ) ^ (j - 1) * (|a| ^ (j - 1) + |c| ^ (j - 1)) := by
  have hderiv (u : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ j) ((j : ℝ) * u ^ (j - 1)) u :=
    hasDerivAt_pow j u
  have hmvt : |(a - c) ^ j - a ^ j| ≤
      ((j : ℝ) * (|a| + |c|) ^ (j - 1)) * |(a - c) - a| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s : ℝ ↦ s ^ j)
      (s := Icc (min (a - c) a) (max (a - c) a))
      (fun u _ ↦ (hderiv u).differentiableAt)
      (fun u hu ↦ by
        rw [(hderiv u).deriv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg j),
          abs_pow]
        have hu_le : |u| ≤ |a| + |c| := by
          rw [abs_le]
          have h1 : -(|a| + |c|) ≤ min (a - c) a := le_min
            (by linarith [(abs_le.mp (le_refl |a|)).1, (abs_le.mp (le_refl |c|)).2])
            (by linarith [(abs_le.mp (le_refl |a|)).1, abs_nonneg c])
          have h2 : max (a - c) a ≤ |a| + |c| := max_le
            (by linarith [(abs_le.mp (le_refl |a|)).2, (abs_le.mp (le_refl |c|)).1])
            (by linarith [(abs_le.mp (le_refl |a|)).2, abs_nonneg c])
          exact ⟨h1.trans hu.1, hu.2.trans h2⟩
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu_le (j - 1))
          (Nat.cast_nonneg j))
      (convex_Icc _ _) (⟨min_le_right _ _, le_max_right _ _⟩)
      (⟨min_le_left _ _, le_max_left _ _⟩)
    simpa [Real.norm_eq_abs] using h
  have hsum_pow : (|a| + |c|) ^ (j - 1) ≤ (2 : ℝ) ^ (j - 1) * (|a| ^ (j - 1) + |c| ^ (j - 1)) := by
    have hmax : |a| + |c| ≤ 2 * max |a| |c| := by
      linarith [le_max_left |a| |c|, le_max_right |a| |c|]
    calc (|a| + |c|) ^ (j - 1)
        ≤ (2 * max |a| |c|) ^ (j - 1) :=
          pow_le_pow_left₀ (add_nonneg (abs_nonneg a) (abs_nonneg c)) hmax (j - 1)
      _ = (2 : ℝ) ^ (j - 1) * (max |a| |c|) ^ (j - 1) := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ (j - 1) * (|a| ^ (j - 1) + |c| ^ (j - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total |a| |c| with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg a) (j - 1)]
          · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg c) (j - 1)]
  have hdiff : |(a - c) - a| = |c| := by rw [sub_sub_cancel_left, abs_neg]
  rw [hdiff] at hmvt
  calc |(a - c) ^ j - a ^ j|
      ≤ (j : ℝ) * (|a| + |c|) ^ (j - 1) * |c| := hmvt
    _ ≤ (j : ℝ) * ((2 : ℝ) ^ (j - 1) * (|a| ^ (j - 1) + |c| ^ (j - 1))) * |c| := by gcongr
    _ = |c| * (j : ℝ) * (2 : ℝ) ^ (j - 1) * (|a| ^ (j - 1) + |c| ^ (j - 1)) := by ring

/-- Moment shift under truncation and recentering at scale `K / √N` for `2 ≤ j < k`. -/
theorem abs_integral_pow_sub_truncCentered_pow_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {N k j : ℕ} (hN : 1 ≤ N) (hj : 2 ≤ j) (hjk : j + 1 ≤ k)
    {K M : ℝ} (hK1 : 1 ≤ K) (hM : 0 ≤ M)
    (hmean : ∫ y, y ∂μ = 0)
    (hlp : MemLp (fun y : ℝ ↦ Real.sqrt N * y) k μ)
    (hmom : ∫ y, |Real.sqrt N * y| ^ k ∂μ ≤ M) :
    |∫ y, truncCentered (K / Real.sqrt N) μ y ^ j ∂μ - ∫ y, y ^ j ∂μ| ≤
      (4 ^ j * (j + 1 : ℝ) * (M + 1) ^ j) / K ^ (k - j) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqN_ge1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact_mod_cast hN
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  set R : ℝ := K / Real.sqrt N
  have hR : 0 ≤ R := div_nonneg hK.le hsqN.le
  set c : ℝ := ∫ y, bggTruncR R y ∂μ
  have hc_le : |c| ≤ M / K ^ (k - 1) := by
    have h1 := bgg_abs_int_truncR_le hN (by omega) hK hmean hlp hmom
    refine h1.trans (div_le_div_of_nonneg_left hM (pow_pos hK _) ?_)
    exact le_mul_of_one_le_left (pow_nonneg hK.le _) hsqN_ge1
  have hc_le_M : |c| ≤ M := hc_le.trans (div_le_self hM (one_le_pow₀ hK1))
  have hint_yr (r : ℕ) (hr : r ≤ k) : Integrable (fun y : ℝ ↦ |y| ^ r) μ := by
    have hr_lp : MemLp (fun y : ℝ ↦ Real.sqrt N * y) r μ :=
      hlp.mono_exponent (by exact_mod_cast hr)
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have h := hr_lp.integrable_norm_pow (by exact_mod_cast hr0)
      refine (h.const_mul ((Real.sqrt N) ^ r)⁻¹).mono'
        (continuous_abs.measurable.pow_const r).aestronglyMeasurable (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) r), Real.norm_eq_abs, abs_mul,
        abs_of_pos hsqN, mul_pow, inv_mul_cancel_left₀ (pow_ne_zero r hsqN.ne')]
  have hint_yj : Integrable (fun y : ℝ ↦ y ^ j) μ :=
    (hint_yr j (by omega)).mono' (continuous_pow j).aestronglyMeasurable
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_pow])
  have hint_tr_j : Integrable (fun y : ℝ ↦ bggTruncR R y ^ j) μ :=
    (hint_yr j (by omega)).mono' ((bgg_measurable_truncR R).pow_const j).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (bgg_abs_truncR_le_abs R y) j)
  have hint_tc_j : Integrable (fun y : ℝ ↦ truncCentered R μ y ^ j) μ :=
    Integrable.of_bound ((measurable_truncCentered R μ).pow_const j).aestronglyMeasurable
      ((2 * R) ^ j) (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncCentered_le hR μ y) j)
  have hpart1 : |∫ y, bggTruncR R y ^ j ∂μ - ∫ y, y ^ j ∂μ| ≤ M / K ^ (k - j) := by
    have hmeas_gt : MeasurableSet {y : ℝ | R < |y|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    rw [← integral_sub hint_tr_j hint_yj]
    calc |∫ y, (bggTruncR R y ^ j - y ^ j) ∂μ|
        ≤ ∫ y, |bggTruncR R y ^ j - y ^ j| ∂μ := abs_integral_le_integral_abs
      _ = ∫ y, {y : ℝ | R < |y|}.indicator (fun u ↦ |u| ^ j) y ∂μ :=
          integral_congr_ae (.of_forall fun y ↦ by
            by_cases h : |y| ≤ R
            · have hn : y ∉ {u : ℝ | R < |u|} := by simp [not_lt.mpr h]
              simp [truncReal_of_le h, Set.indicator_of_notMem hn]
            · have hm : y ∈ {u : ℝ | R < |u|} := lt_of_not_ge h
              simp [truncReal_of_gt hm, Set.indicator_of_mem hm, zero_pow (by omega : j ≠ 0),
                abs_pow])
      _ = ∫ y in {y : ℝ | R < |y|}, |y| ^ j ∂μ := integral_indicator hmeas_gt
      _ ≤ M / ((Real.sqrt N) ^ j * K ^ (k - j)) :=
          setIntegral_abs_pow_gt_le hN (by omega) hK hlp hmom
      _ ≤ M / K ^ (k - j) := div_le_div_of_nonneg_left hM (pow_pos hK _)
          (le_mul_of_one_le_left (pow_nonneg hK.le _) (one_le_pow₀ hsqN_ge1))
  have hmom_jm1 : ∫ y, |y| ^ (j - 1) ∂μ ≤ M + 1 := by
    have hint_k : Integrable (fun y : ℝ ↦ |Real.sqrt N * y| ^ k) μ := by
      simpa only [Real.norm_eq_abs] using hlp.integrable_norm_pow'
    calc ∫ y, |y| ^ (j - 1) ∂μ
        ≤ ∫ y, (|Real.sqrt N * y| ^ k + 1) ∂μ := by
          refine integral_mono (hint_yr (j - 1) (by omega))
            (hint_k.add (integrable_const 1)) fun y ↦ ?_
          have hle_s : |y| ≤ |Real.sqrt N * y| := by
            rw [abs_mul, abs_of_pos hsqN]; exact le_mul_of_one_le_left (abs_nonneg y) hsqN_ge1
          rcases le_total |Real.sqrt N * y| 1 with h1 | h1
          · have h2 : |y| ^ (j - 1) ≤ (1 : ℝ) ^ (j - 1) :=
              pow_le_pow_left₀ (abs_nonneg y) (hle_s.trans h1) (j - 1)
            rw [one_pow] at h2
            linarith [pow_nonneg (abs_nonneg (Real.sqrt N * y)) k]
          · have h2 : |y| ^ (j - 1) ≤ |Real.sqrt N * y| ^ (j - 1) :=
              pow_le_pow_left₀ (abs_nonneg y) hle_s (j - 1)
            have h3 : |Real.sqrt N * y| ^ (j - 1) ≤ |Real.sqrt N * y| ^ k :=
              pow_le_pow_right₀ h1 (by omega)
            linarith
      _ = (∫ y, |Real.sqrt N * y| ^ k ∂μ) + 1 := by
          rw [integral_add hint_k (integrable_const 1)]; simp
      _ ≤ M + 1 := by linarith
  have hK_pow : K ^ (k - j) ≤ K ^ (k - 1) := pow_le_pow_right₀ hK1 (by omega)
  have hM_poly : M * ((M + 1) + M ^ (j - 1)) ≤ 2 * (M + 1) ^ j := by
    have h1 : M + 1 ≤ (M + 1) ^ (j - 1) := by
      have : 1 ≤ j - 1 := by omega
      calc M + 1 = (M + 1) ^ 1 := (pow_one _).symm
        _ ≤ (M + 1) ^ (j - 1) := pow_le_pow_right₀ (by linarith) this
    have h2 : M ^ (j - 1) ≤ (M + 1) ^ (j - 1) := pow_le_pow_left₀ hM (by linarith) (j - 1)
    calc M * ((M + 1) + M ^ (j - 1))
        ≤ (M + 1) * (2 * (M + 1) ^ (j - 1)) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      _ = 2 * ((M + 1) ^ 1 * (M + 1) ^ (j - 1)) := by ring
      _ = 2 * (M + 1) ^ j := by rw [← pow_add, show 1 + (j - 1) = j by omega]
  have h2jm1 : (2 : ℝ) ^ (j - 1) * 2 ≤ 4 ^ j := by
    have h1 : (2 : ℝ) ^ (j - 1) * 2 = (2 : ℝ) ^ j := by
      rw [← pow_succ, show j - 1 + 1 = j by omega]
    rw [h1]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have hpart2 : |∫ y, truncCentered R μ y ^ j ∂μ - ∫ y, bggTruncR R y ^ j ∂μ| ≤
      (4 ^ j * (j : ℝ) * (M + 1) ^ j) / K ^ (k - j) := by
    have hdom_t : Integrable (fun y : ℝ ↦
        |c| * (j : ℝ) * (2 : ℝ) ^ (j - 1) * (|y| ^ (j - 1) + |c| ^ (j - 1))) μ :=
      ((hint_yr (j - 1) (by omega)).add (integrable_const _)).const_mul _
    rw [← integral_sub hint_tc_j hint_tr_j]
    calc |∫ y, (truncCentered R μ y ^ j - bggTruncR R y ^ j) ∂μ|
        ≤ ∫ y, |truncCentered R μ y ^ j - bggTruncR R y ^ j| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ y, |c| * (j : ℝ) * (2 : ℝ) ^ (j - 1) * (|y| ^ (j - 1) + |c| ^ (j - 1)) ∂μ := by
          refine integral_mono (hint_tc_j.sub hint_tr_j).abs hdom_t fun y ↦ ?_
          rw [truncCentered_def]
          refine (abs_sub_pow_shift_le j).trans ?_
          exact mul_le_mul_of_nonneg_left
            (add_le_add (pow_le_pow_left₀ (abs_nonneg _) (bgg_abs_truncR_le_abs R y) (j - 1))
              le_rfl)
            (by positivity)
      _ = |c| * (j : ℝ) * (2 : ℝ) ^ (j - 1) * ((∫ y, |y| ^ (j - 1) ∂μ) + |c| ^ (j - 1)) := by
          rw [integral_const_mul, integral_add (hint_yr (j - 1) (by omega)) (integrable_const _),
            integral_const, probReal_univ, one_smul]
      _ ≤ (M / K ^ (k - 1)) * (j : ℝ) * (2 : ℝ) ^ (j - 1) * ((M + 1) + M ^ (j - 1)) := by
          gcongr
      _ ≤ (M / K ^ (k - j)) * (j : ℝ) * (2 : ℝ) ^ (j - 1) * ((M + 1) + M ^ (j - 1)) := by
          gcongr
      _ = ((2 : ℝ) ^ (j - 1) * (j : ℝ) * (M * ((M + 1) + M ^ (j - 1)))) / K ^ (k - j) := by ring
      _ ≤ ((2 : ℝ) ^ (j - 1) * (j : ℝ) * (2 * (M + 1) ^ j)) / K ^ (k - j) := by gcongr
      _ = (((2 : ℝ) ^ (j - 1) * 2) * (j : ℝ) * (M + 1) ^ j) / K ^ (k - j) := by ring
      _ ≤ (4 ^ j * (j : ℝ) * (M + 1) ^ j) / K ^ (k - j) := by gcongr
  have hpart1' : M / K ^ (k - j) ≤ (4 ^ j * (M + 1) ^ j) / K ^ (k - j) := by
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hK.le _)
    have hM1 : M ≤ (M + 1) ^ j := by
      calc M ≤ M + 1 := by linarith
        _ = (M + 1) ^ 1 := (pow_one _).symm
        _ ≤ (M + 1) ^ j := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  have htri : |∫ y, truncCentered R μ y ^ j ∂μ - ∫ y, y ^ j ∂μ| ≤
      |∫ y, truncCentered R μ y ^ j ∂μ - ∫ y, bggTruncR R y ^ j ∂μ| +
      |∫ y, bggTruncR R y ^ j ∂μ - ∫ y, y ^ j ∂μ| := by
    have := abs_add_le (∫ y, truncCentered R μ y ^ j ∂μ - ∫ y, bggTruncR R y ^ j ∂μ)
      (∫ y, bggTruncR R y ^ j ∂μ - ∫ y, y ^ j ∂μ)
    rwa [sub_add_sub_cancel] at this
  calc |∫ y, truncCentered R μ y ^ j ∂μ - ∫ y, y ^ j ∂μ|
      ≤ (4 ^ j * (j : ℝ) * (M + 1) ^ j) / K ^ (k - j) + (4 ^ j * (M + 1) ^ j) / K ^ (k - j) :=
        htri.trans (add_le_add hpart2 (hpart1.trans hpart1'))
    _ = (4 ^ j * (j + 1 : ℝ) * (M + 1) ^ j) / K ^ (k - j) := by ring

end MomentAndTaylor

/-! ### 4. Single-coordinate Fubini swap and telescoping Lindeberg comparison -/

section LindebergSwap

/-- Coordinatewise measurable pushforward of a finite product probability measure. -/
theorem measurePreserving_pi_map_coord {ι : Type*} [Fintype ι]
    (ν : ι → Measure ℝ) [∀ p, IsProbabilityMeasure (ν p)]
    (f : ι → ℝ → ℝ) (hf : ∀ p, Measurable (f p)) :
    MeasurePreserving (fun x : ι → ℝ ↦ fun p ↦ f p (x p))
      (Measure.pi ν) (Measure.pi fun p ↦ (ν p).map (f p)) := by
  have hmeas : Measurable (fun x : ι → ℝ ↦ fun p ↦ f p (x p)) :=
    Measurable.of_eval fun p ↦ (hf p).comp (measurable_pi_apply p)
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : ι → ℝ ↦ fun p ↦ f p (x p)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun p ↦ f p ⁻¹' s p := by
    ext x; simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun p _ ↦ (Measure.map_apply (hf p) (hs p)).symm

/-- Replacing coordinate `e` of `Measure.pi α` by an independent draw from `μ₂` produces
`Measure.pi (Function.update α e μ₂)`. -/
theorem measurePreserving_update_prod_pi_of_measure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Measure ℝ) [∀ p, IsProbabilityMeasure (α p)]
    (e : ι) (μ₂ : Measure ℝ) [IsProbabilityMeasure μ₂] :
    MeasurePreserving (fun q : (ι → ℝ) × ℝ ↦ Function.update q.1 e q.2)
      ((Measure.pi α).prod μ₂) (Measure.pi (Function.update α e μ₂)) := by
  have hmeas : Measurable (fun q : (ι → ℝ) × ℝ ↦ Function.update q.1 e q.2) :=
    Measurable.of_eval fun p ↦ by
      by_cases hp : p = e
      · subst hp; simpa using measurable_snd
      · simp only [Function.update_of_ne hp]; exact (measurable_pi_apply p).comp measurable_fst
  have : ∀ i, IsProbabilityMeasure (Function.update α e μ₂ i) := fun i ↦ by
    by_cases hi : i = e
    · subst hi; simpa using ‹IsProbabilityMeasure μ₂›
    · rw [Function.update_of_ne hi]; infer_instance
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : (ι → ℝ) × ℝ ↦ Function.update q.1 e q.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s e Set.univ)) ×ˢ s e := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun p ↦ ?_, by simpa using h e⟩
      by_cases hp : p = e
      · subst hp; simp
      · simpa [Function.update_of_ne hp] using h p
    · rintro ⟨h1, h2⟩ p
      by_cases hp : p = e
      · subst hp; simpa using h2
      · simpa [Function.update_of_ne hp] using h1 p
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun p ↦ α p (Function.update s e Set.univ p))
      (Finset.mem_univ e),
    ← Finset.mul_prod_erase Finset.univ (fun p ↦ Function.update α e μ₂ p (s p))
      (Finset.mem_univ e)]
  have hrest : ∏ p ∈ Finset.univ.erase e, α p (Function.update s e Set.univ p) =
      ∏ p ∈ Finset.univ.erase e, Function.update α e μ₂ p (s p) :=
    Finset.prod_congr rfl fun p hp ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hp),
        Function.update_of_ne (Finset.ne_of_mem_erase hp)]
  rw [hrest, Function.update_self, Function.update_self, measure_univ, one_mul, mul_comm]

/-- Single-coordinate Lindeberg swap estimate via order-`n` Taylor expansion on a good event `E_e`
and global bound `B_glob` off `E_e`. -/
theorem single_coord_swap_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Measure ℝ) [∀ p, IsProbabilityMeasure (α p)]
    (e : ι) (μ₂ : Measure ℝ) [IsProbabilityMeasure μ₂]
    {F : (ι → ℝ) → ℝ} (hF_cont : Continuous F)
    {B_glob R_bd C_pre M_d : ℝ} (hR_pos : 0 < R_bd) (hC_nn : 0 ≤ C_pre)
    (hM_nn : 0 ≤ M_d) (hF_bd : ∀ x, |F x| ≤ B_glob)
    (hsupp1 : ∀ᵐ t ∂(α e), |t| ≤ R_bd) (hsupp2 : ∀ᵐ t ∂μ₂, |t| ≤ R_bd)
    {E_e : Set (ι → ℝ)} (hEe_meas : MeasurableSet E_e) (n : ℕ)
    (hderiv : ∀ z ∈ E_e,
      ContDiff ℝ ∞ (fun t : ℝ ↦ F (Function.update z e t)) ∧
      ∀ j ≤ n, ∀ t : ℝ, |t| ≤ R_bd →
        |iteratedDeriv j (fun u : ℝ ↦ F (Function.update z e u)) t| ≤ C_pre * M_d ^ j) :
    |∫ x, F x ∂(Measure.pi α) - ∫ x, F x ∂(Measure.pi (Function.update α e μ₂))| ≤
      2 * B_glob * (Measure.pi α).real E_eᶜ +
      C_pre * ((∑ j ∈ Finset.range n,
          (M_d ^ j / (j.factorial : ℝ)) * |∫ t, t ^ j ∂(α e) - ∫ t, t ^ j ∂μ₂|) +
        (M_d ^ n / (n.factorial : ℝ)) *
          ((∫ t, |t| ^ n ∂(α e)) + (∫ t, |t| ^ n ∂μ₂))) := by
  have hupd_cont : Continuous (fun q : (ι → ℝ) × ℝ ↦ Function.update q.1 e q.2) :=
    continuous_pi fun p ↦ by
      by_cases hp : p = e
      · subst hp; simpa using continuous_snd
      · simp only [Function.update_of_ne hp]; exact (continuous_apply p).comp continuous_fst
  have hint_prod1 : Integrable (fun q : (ι → ℝ) × ℝ ↦ F (Function.update q.1 e q.2))
      ((Measure.pi α).prod (α e)) :=
    Integrable.of_bound (hF_cont.comp hupd_cont).aestronglyMeasurable B_glob
      (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hF_bd _)
  have hint_prod2 : Integrable (fun q : (ι → ℝ) × ℝ ↦ F (Function.update q.1 e q.2))
      ((Measure.pi α).prod μ₂) :=
    Integrable.of_bound (hF_cont.comp hupd_cont).aestronglyMeasurable B_glob
      (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hF_bd _)
  have hmp1 : MeasurePreserving (fun q : (ι → ℝ) × ℝ ↦ Function.update q.1 e q.2)
      ((Measure.pi α).prod (α e)) (Measure.pi α) := by
    simpa only [Function.update_eq_self] using measurePreserving_update_prod_pi_of_measure α e (α e)
  have hmp2 := measurePreserving_update_prod_pi_of_measure α e μ₂
  have heq1 : ∫ x, F x ∂(Measure.pi α) =
      ∫ z, (∫ t, F (Function.update z e t) ∂(α e)) ∂(Measure.pi α) := by
    conv_lhs => rw [← hmp1.map_eq]
    rw [integral_map hmp1.measurable.aemeasurable hF_cont.aestronglyMeasurable,
      integral_prod _ hint_prod1]
  have heq2 : ∫ x, F x ∂(Measure.pi (Function.update α e μ₂)) =
      ∫ z, (∫ t, F (Function.update z e t) ∂μ₂) ∂(Measure.pi α) := by
    conv_lhs => rw [← hmp2.map_eq]
    rw [integral_map hmp2.measurable.aemeasurable hF_cont.aestronglyMeasurable,
      integral_prod _ hint_prod2]
  rw [heq1, heq2, ← integral_sub hint_prod1.integral_prod_left hint_prod2.integral_prod_left]
  set Δ : (ι → ℝ) → ℝ := fun z ↦
    (∫ t, F (Function.update z e t) ∂(α e)) - (∫ t, F (Function.update z e t) ∂μ₂)
  set T_err : ℝ := C_pre * ((∑ j ∈ Finset.range n,
      (M_d ^ j / (j.factorial : ℝ)) * |∫ t, t ^ j ∂(α e) - ∫ t, t ^ j ∂μ₂|) +
    (M_d ^ n / (n.factorial : ℝ)) * ((∫ t, |t| ^ n ∂(α e)) + (∫ t, |t| ^ n ∂μ₂)))
  have hT_nn : 0 ≤ T_err := by
    refine mul_nonneg hC_nn (add_nonneg (Finset.sum_nonneg fun j _ ↦ by positivity)
      (mul_nonneg (by positivity) (add_nonneg
        (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) n)
        (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) n))))
  have hbd_int (z : ι → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      |∫ t, F (Function.update z e t) ∂ν| ≤ B_glob := by
    calc |∫ t, F (Function.update z e t) ∂ν|
        ≤ ∫ t, |F (Function.update z e t)| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _t, B_glob ∂ν :=
          integral_mono (Integrable.of_bound
            ((hF_cont.comp (hupd_cont.comp
              (continuous_const.prodMk continuous_id))).abs.aestronglyMeasurable) B_glob
            (.of_forall fun t ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hF_bd _))
            (integrable_const _) fun t ↦ hF_bd _
      _ = B_glob := by simp
  have hpt_bd (z : ι → ℝ) : |Δ z| ≤ E_eᶜ.indicator (fun _ ↦ 2 * B_glob) z + T_err := by
    by_cases hz : z ∈ E_e
    · rw [Set.indicator_of_notMem (by simpa using hz), zero_add]
      obtain ⟨hcd, hdb⟩ := hderiv z hz
      set f : ℝ → ℝ := fun t ↦ F (Function.update z e t)
      set P : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.range n,
        (iteratedDeriv j f 0 / (j.factorial : ℝ)) * t ^ j
      have hint_f (ν : Measure ℝ) [IsProbabilityMeasure ν] : Integrable f ν :=
        Integrable.of_bound hcd.continuous.aestronglyMeasurable B_glob
          (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hF_bd _)
      have hint_pow (ν : Measure ℝ) [IsProbabilityMeasure ν]
          (hsupp : ∀ᵐ t ∂ν, |t| ≤ R_bd) (j : ℕ) : Integrable (fun t : ℝ ↦ t ^ j) ν :=
        Integrable.of_bound (continuous_pow j).aestronglyMeasurable (R_bd ^ j)
          (hsupp.mono fun t ht ↦ by
            rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ht j)
      have hint_abs_pow (ν : Measure ℝ) [IsProbabilityMeasure ν]
          (hsupp : ∀ᵐ t ∂ν, |t| ≤ R_bd) : Integrable (fun t : ℝ ↦ |t| ^ n) ν :=
        Integrable.of_bound (continuous_abs.pow n).aestronglyMeasurable (R_bd ^ n)
          (hsupp.mono fun t ht ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) n)]
            exact pow_le_pow_left₀ (abs_nonneg _) ht n)
      have hint_P_finset (ν : Measure ℝ) [IsProbabilityMeasure ν]
          (hsupp : ∀ᵐ t ∂ν, |t| ≤ R_bd) (s : Finset ℕ) :
          Integrable (fun t : ℝ ↦ ∑ j ∈ s,
            (iteratedDeriv j f 0 / (j.factorial : ℝ)) * t ^ j) ν := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hjs ih =>
            exact (((hint_pow ν hsupp j).const_mul (iteratedDeriv j f 0 / (j.factorial : ℝ))).add
              ih).congr (.of_forall fun t ↦ by simp [Finset.sum_insert hjs])
      have hint_P (ν : Measure ℝ) [IsProbabilityMeasure ν]
          (hsupp : ∀ᵐ t ∂ν, |t| ≤ R_bd) : Integrable P ν :=
        hint_P_finset ν hsupp (Finset.range n)
      have hint_P_eq (ν : Measure ℝ) [IsProbabilityMeasure ν]
          (hsupp : ∀ᵐ t ∂ν, |t| ≤ R_bd) :
          ∫ t, P t ∂ν = ∑ j ∈ Finset.range n,
            (iteratedDeriv j f 0 / (j.factorial : ℝ)) * ∫ t, t ^ j ∂ν := by
        have h : ∀ (s : Finset ℕ),
            ∫ t, (∑ j ∈ s, (iteratedDeriv j f 0 / (j.factorial : ℝ)) * t ^ j) ∂ν =
              ∑ j ∈ s, (iteratedDeriv j f 0 / (j.factorial : ℝ)) * ∫ t, t ^ j ∂ν := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert j s hjs ih =>
              simp_rw [Finset.sum_insert hjs]
              rw [integral_add ((hint_pow ν hsupp j).const_mul _) (hint_P_finset ν hsupp s),
                integral_const_mul, ih]
        exact h (Finset.range n)
      have hrem (ν : Measure ℝ) [IsProbabilityMeasure ν]
          (hsupp : ∀ᵐ t ∂ν, |t| ≤ R_bd) :
          |∫ t, f t ∂ν - ∫ t, P t ∂ν| ≤
            (C_pre * M_d ^ n / (n.factorial : ℝ)) * ∫ t, |t| ^ n ∂ν := by
        rw [← integral_sub (hint_f ν) (hint_P ν hsupp)]
        calc |∫ t, (f t - P t) ∂ν|
            ≤ ∫ t, |f t - P t| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ t, (C_pre * M_d ^ n / (n.factorial : ℝ)) * |t| ^ n ∂ν :=
              integral_mono_ae ((hint_f ν).sub (hint_P ν hsupp)).abs
                ((hint_abs_pow ν hsupp).const_mul _)
                (hsupp.mono fun t ht ↦
                  abs_sub_taylor_sum_le n hcd hR_pos (mul_nonneg hC_nn (pow_nonneg hM_nn n))
                    (hdb n le_rfl) t ht)
          _ = (C_pre * M_d ^ n / (n.factorial : ℝ)) * ∫ t, |t| ^ n ∂ν := integral_const_mul _ _
      have hpoly_diff : |∫ t, P t ∂(α e) - ∫ t, P t ∂μ₂| ≤
          C_pre * ∑ j ∈ Finset.range n,
            (M_d ^ j / (j.factorial : ℝ)) * |∫ t, t ^ j ∂(α e) - ∫ t, t ^ j ∂μ₂| := by
        rw [hint_P_eq (α e) hsupp1, hint_P_eq μ₂ hsupp2, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        calc |∑ j ∈ Finset.range n, _|
            ≤ ∑ j ∈ Finset.range n, |_| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range n, C_pre *
                ((M_d ^ j / (j.factorial : ℝ)) * |∫ t, t ^ j ∂(α e) - ∫ t, t ^ j ∂μ₂|) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              rw [← mul_sub, abs_mul, abs_div, Nat.abs_cast]
              have h0 : |iteratedDeriv j f 0| ≤ C_pre * M_d ^ j :=
                hdb j (le_of_lt (Finset.mem_range.mp hj)) 0 (by simpa using hR_pos.le)
              calc |iteratedDeriv j f 0| / (j.factorial : ℝ) * |_|
                  ≤ (C_pre * M_d ^ j) / (j.factorial : ℝ) * |_| := by gcongr
                _ = C_pre * ((M_d ^ j / (j.factorial : ℝ)) * |_|) := by ring
      have htri : |Δ z| ≤ |∫ t, f t ∂(α e) - ∫ t, P t ∂(α e)| +
          |∫ t, P t ∂(α e) - ∫ t, P t ∂μ₂| + |∫ t, f t ∂μ₂ - ∫ t, P t ∂μ₂| := by
        have h1 : Δ z = (∫ t, f t ∂(α e) - ∫ t, P t ∂(α e)) +
            ((∫ t, P t ∂(α e) - ∫ t, P t ∂μ₂) - (∫ t, f t ∂μ₂ - ∫ t, P t ∂μ₂)) := by
          dsimp only [Δ, f]; ring
        rw [h1]
        have h2 := (abs_add_le (∫ t, f t ∂(α e) - ∫ t, P t ∂(α e))
          ((∫ t, P t ∂(α e) - ∫ t, P t ∂μ₂) - (∫ t, f t ∂μ₂ - ∫ t, P t ∂μ₂))).trans
          (add_le_add le_rfl (abs_sub _ _))
        linarith
      have hr1 := hrem (α e) hsupp1
      have hr2 := hrem μ₂ hsupp2
      refine htri.trans ?_
      have heqT : T_err =
          (C_pre * M_d ^ n / (n.factorial : ℝ)) * ∫ t, |t| ^ n ∂(α e) +
          C_pre * ∑ j ∈ Finset.range n,
            (M_d ^ j / (j.factorial : ℝ)) * |∫ t, t ^ j ∂(α e) - ∫ t, t ^ j ∂μ₂| +
          (C_pre * M_d ^ n / (n.factorial : ℝ)) * ∫ t, |t| ^ n ∂μ₂ := by
        dsimp only [T_err]; ring
      linarith
    · rw [Set.indicator_of_mem (Set.mem_compl hz)]
      calc |Δ z| ≤ |∫ t, F (Function.update z e t) ∂(α e)| +
              |∫ t, F (Function.update z e t) ∂μ₂| := abs_sub _ _
        _ ≤ B_glob + B_glob := add_le_add (hbd_int z (α e)) (hbd_int z μ₂)
        _ ≤ 2 * B_glob + T_err := by linarith
  calc |∫ z, Δ z ∂(Measure.pi α)|
      ≤ ∫ z, |Δ z| ∂(Measure.pi α) := abs_integral_le_integral_abs
    _ ≤ ∫ z, (E_eᶜ.indicator (fun _ ↦ 2 * B_glob) z + T_err) ∂(Measure.pi α) :=
        integral_mono (hint_prod1.integral_prod_left.sub hint_prod2.integral_prod_left).abs
          (((integrable_const _).indicator hEe_meas.compl).add (integrable_const _)) hpt_bd
    _ = 2 * B_glob * (Measure.pi α).real E_eᶜ + T_err := by
        rw [integral_add ((integrable_const _).indicator hEe_meas.compl) (integrable_const _),
          integral_indicator_const _ hEe_meas.compl, smul_eq_mul, mul_comm, integral_const,
          probReal_univ, one_smul]

/-- Coordinate-by-coordinate Lindeberg telescoping bound between two product measures on `ι → ℝ`. -/
theorem telescoping_pi_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν₁ ν₂ : ι → Measure ℝ) (F : (ι → ℝ) → ℝ) :
    let e := Fintype.equivFin ι
    let hyb : ℕ → ι → Measure ℝ := fun r p ↦ if (e p).val < r then ν₂ p else ν₁ p
    |∫ x, F x ∂(Measure.pi ν₁) - ∫ x, F x ∂(Measure.pi ν₂)| ≤
      ∑ r : Fin (Fintype.card ι),
        |∫ x, F x ∂(Measure.pi (hyb r.val)) -
          ∫ x, F x ∂(Measure.pi
            (Function.update (hyb r.val) (e.symm r) (ν₂ (e.symm r))))| := by
  intro e hyb
  have h0 : hyb 0 = ν₁ := by funext p; simp [hyb]
  have hN : hyb (Fintype.card ι) = ν₂ := by
    funext p; simp [hyb, (e p).isLt]
  have hstep (r : Fin (Fintype.card ι)) :
      hyb (r.val + 1) = Function.update (hyb r.val) (e.symm r) (ν₂ (e.symm r)) := by
    funext p
    by_cases hp : p = e.symm r
    · subst hp; simp [hyb]
    · rw [Function.update_of_ne hp]
      have hne : (e p).val ≠ r.val := fun h ↦ hp (e.injective (by
        rw [e.apply_symm_apply]; exact Fin.ext h))
      dsimp only [hyb]
      by_cases hlt : (e p).val < r.val
      · have hlt' : (e p).val < r.val + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬((e p).val < r.val + 1) := by omega
        simp [hlt, hlt']
  have htele : ∫ x, F x ∂(Measure.pi (hyb 0)) - ∫ x, F x ∂(Measure.pi (hyb (Fintype.card ι))) =
      ∑ r ∈ Finset.range (Fintype.card ι),
        (∫ x, F x ∂(Measure.pi (hyb r)) - ∫ x, F x ∂(Measure.pi (hyb (r + 1)))) := by
    have h := Finset.sum_range_sub' (fun r ↦ ∫ x, F x ∂(Measure.pi (hyb r))) (Fintype.card ι)
    exact h.symm
  conv_lhs => rw [← h0, ← hN, htele]
  calc |∑ r ∈ Finset.range (Fintype.card ι), _|
      ≤ ∑ r ∈ Finset.range (Fintype.card ι), |_| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : Fin (Fintype.card ι),
          |∫ x, F x ∂(Measure.pi (hyb r.val)) - ∫ x, F x ∂(Measure.pi (hyb (r.val + 1)))| :=
        (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ r : Fin (Fintype.card ι), _ := Finset.sum_congr rfl fun r _ ↦ by rw [hstep r]

end LindebergSwap

end ProbabilityTheory
