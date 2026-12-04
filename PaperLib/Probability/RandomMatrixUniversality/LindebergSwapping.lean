module

public import PaperLib.Probability.RandomMatrixUniversality.CanonicalWignerModel

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Lindeberg Swapping, Smooth Cutoff Removal, and Truncated Moment Bounds

Modular building blocks for Lindeberg coordinate-swapping comparison of Wigner ensembles:

* Power-threshold helper `exists_nat_const_le_rpow`, truncation exponent identity
  `rpow_trunc_factor`, and Lagrange Taylor integral comparison `taylor_step_integral_sub_le`.
* Smooth `Q`-cutoff observable `cutoffObs` on `Fin N × Fin N → ℝ`, single-coordinate Lindeberg
  swapping `lindeberg_single_step_le_of_obs` / `lindeberg_single_step_le`, smooth cutoff removal
  `cutoff_removal_le`, and full coordinate telescoping `lindeberg_telescope_le_of_obs` /
  `lindeberg_telescope_le_of_targetVar` / `lindeberg_telescope_le`.
* Symmetry-class exact off-diagonal variance target `targetVar`, arbitrary matching off-diagonal
  variance targets (`coord_sq_integral_sum_eq_inv`), row-variance defect bounds
  (`row_variance_defect_base`, `row_variance_defect_base_of_targetVar`), coordinate `L^d` and
  moment-rate extraction, and truncated marginal moment-perturbation bounds `trunc_marginal_bounds`.

## Main declarations

* `PaperLib.ProbabilityTheory.cutoffObs`, `PaperLib.ProbabilityTheory.targetVar`: cutoff-localized
  eigenvalue observable and symmetry-class off-diagonal target coordinate variance.
* `PaperLib.ProbabilityTheory.row_variance_defect_base_of_targetVar`,
  `PaperLib.ProbabilityTheory.coord_sq_integral_sum_eq_inv`: row-variance defect and variance-split
  identity for arbitrary matching off-diagonal target variances.
* `PaperLib.ProbabilityTheory.lindeberg_single_step_le_of_obs`,
  `PaperLib.ProbabilityTheory.lindeberg_telescope_le_of_obs`,
  `PaperLib.ProbabilityTheory.lindeberg_telescope_le`,
  `PaperLib.ProbabilityTheory.lindeberg_telescope_le_of_targetVar`: coordinate-by-coordinate
  Lindeberg comparison between two truncated product-measure Wigner ensembles for general continuous
  bounded observables and `cutoffObs`.
* `PaperLib.ProbabilityTheory.cutoff_removal_le`: probabilistic removal of the `Q`-cutoff factor.
* `PaperLib.ProbabilityTheory.trunc_marginal_bounds`: quantitative truncation moment bounds for
  orders `d ∈ {2, 3, 4}` and `L^3`/`L^5` absolute moments.
-/

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Elementary power-threshold and Taylor comparison lemmas -/

public section

/-- For any positive exponent `α > 0` and constant `C`, `C ≤ N ^ α` for all sufficiently large
natural numbers `N`. -/
theorem exists_nat_const_le_rpow {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ α := by
  let M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  refine ⟨max 1 (Nat.ceil (M ^ α⁻¹) + 1), fun N hN ↦ ?_⟩
  have hN_ge : M ^ α⁻¹ ≤ (N : ℝ) := by
    have h1 : Nat.ceil (M ^ α⁻¹) ≤ N := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hN)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hpow : M ≤ (N : ℝ) ^ α := by
    calc M = (M ^ α⁻¹) ^ α := by
          rw [← Real.rpow_mul hM0.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) hN_ge hα.le
  exact (le_max_left C 1).trans hpow

/-- Algebraic identity combining the truncation scale `τ = N ^ (-1/2 + ε)` and the `p₀`-th moment
factor `N ^ (-p₀ / 2)`. -/
theorem rpow_trunc_factor {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} {r p₀ : ℕ} (hrp : r ≤ p₀) :
    (((N : ℝ) ^ (-(1 : ℝ) / 2 + ε)) ^ (p₀ - r))⁻¹ * (N : ℝ) ^ (-(p₀ : ℝ) / 2) =
      (N : ℝ) ^ (-(r : ℝ) / 2 - ε * ((p₀ - r : ℕ) : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [← Real.rpow_natCast ((N : ℝ) ^ (-(1 : ℝ) / 2 + ε)) (p₀ - r),
    ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
  congr 1
  rw [Nat.cast_sub hrp]
  ring

/-- Taylor comparison of expectations of a `C^{q+1}` function `f` under two centered probability
measures supported a.e. on `[-2τ, 2τ]`. -/
theorem taylor_step_integral_sub_le {q : ℕ} (hq1 : 1 ≤ q) {τ : ℝ} (hτ : 0 < τ)
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_smooth : ∀ t ∈ Set.Icc (-2 * τ) (2 * τ),
      ContDiffAt ℝ ((q + 1 : ℕ) : WithTop ℕ∞) f t)
    {B : ℕ → ℝ} (hB_nn : ∀ d, 0 ≤ B d)
    (hf_bnd : ∀ t ∈ Set.Icc (-2 * τ) (2 * τ), ∀ d ≤ q + 1, |iteratedDeriv d f t| ≤ B d)
    {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hsupp₁ : ∀ᵐ t ∂ν₁, |t| ≤ 2 * τ) (hsupp₂ : ∀ᵐ t ∂ν₂, |t| ≤ 2 * τ)
    (hmean₁ : ∫ t, t ∂ν₁ = 0) (hmean₂ : ∫ t, t ∂ν₂ = 0) :
    |∫ t, f t ∂ν₁ - ∫ t, f t ∂ν₂| ≤
      (∑ d ∈ Finset.Icc 2 q, (B d / (d.factorial : ℝ)) *
        |∫ t, t ^ d ∂ν₁ - ∫ t, t ^ d ∂ν₂|) +
      (B (q + 1) / ((q + 1).factorial : ℝ)) *
        ((∫ t, |t| ^ (q + 1) ∂ν₁) + (∫ t, |t| ^ (q + 1) ∂ν₂)) := by
  let Pq : ℝ → ℝ := fun t ↦ taylorWithinEval f q Set.univ 0 t
  have hPq_eq (t : ℝ) :
      Pq t = ∑ d ∈ Finset.range (q + 1),
        (iteratedDeriv d f 0 / (d.factorial : ℝ)) * t ^ d := by
    simp only [Pq, taylor_within_apply, iteratedDerivWithin_univ, sub_zero, smul_eq_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  have hint_f (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsupp : ∀ᵐ t ∂ν, |t| ≤ 2 * τ) :
      Integrable f ν := by
    refine Integrable.of_bound hf_cont.aestronglyMeasurable (B 0) (hsupp.mono fun t ht ↦ ?_)
    rw [Real.norm_eq_abs]
    have ht' : t ∈ Set.Icc (-2 * τ) (2 * τ) :=
      ⟨by linarith [(abs_le.mp ht).1], (abs_le.mp ht).2⟩
    simpa [iteratedDeriv_zero] using hf_bnd t ht' 0 (Nat.zero_le _)
  have hint_pow (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsupp : ∀ᵐ t ∂ν, |t| ≤ 2 * τ) (d : ℕ) :
      Integrable (fun t : ℝ ↦ t ^ d) ν := by
    refine Integrable.of_bound (continuous_pow d).aestronglyMeasurable ((2 * τ) ^ d)
      (hsupp.mono fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ht d
  have hint_abs_pow (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (hsupp : ∀ᵐ t ∂ν, |t| ≤ 2 * τ) (d : ℕ) :
      Integrable (fun t : ℝ ↦ |t| ^ d) ν := by
    refine Integrable.of_bound
      ((continuous_abs.pow d)).aestronglyMeasurable ((2 * τ) ^ d) (hsupp.mono fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_pow_left₀ (abs_nonneg _) ht d
  have hint_Pq (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsupp : ∀ᵐ t ∂ν, |t| ≤ 2 * τ) :
      Integrable Pq ν := by
    have heq : Pq = fun t ↦ ∑ d ∈ Finset.range (q + 1),
        (iteratedDeriv d f 0 / (d.factorial : ℝ)) * t ^ d := funext hPq_eq
    rw [heq]
    exact integrable_finsetSum _ fun d _ ↦ (hint_pow ν hsupp d).const_mul _
  have hrem_pt (t : ℝ) (ht : |t| ≤ 2 * τ) :
      |f t - Pq t| ≤ (B (q + 1) / ((q + 1).factorial : ℝ)) * |t| ^ (q + 1) := by
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (-2 * τ) (2 * τ) := by
      intro s hs
      rcases abs_le.mp ht with ⟨htl, htr⟩
      have hmin : -2 * τ ≤ min 0 t := le_min (by linarith) (by linarith)
      have hmax : max 0 t ≤ 2 * τ := max_le (by linarith) htr
      exact ⟨hmin.trans hs.1, hs.2.trans hmax⟩
    have htay := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := q) (M := B (q + 1))
      (x₀ := 0) (x := t)
      (fun s hs ↦ by simpa [Nat.cast_add, Nat.cast_one] using hf_smooth s (hsub hs))
      (fun s hs ↦ hf_bnd s (hsub (Set.uIoo_subset_uIcc_self hs)) (q + 1) le_rfl)
    simpa [Pq, sub_zero, mul_div_right_comm] using htay
  have hrem_int (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsupp : ∀ᵐ t ∂ν, |t| ≤ 2 * τ) :
      |∫ t, f t ∂ν - ∫ t, Pq t ∂ν| ≤
        (B (q + 1) / ((q + 1).factorial : ℝ)) * ∫ t, |t| ^ (q + 1) ∂ν := by
    rw [← integral_sub (hint_f ν hsupp) (hint_Pq ν hsupp)]
    refine abs_integral_le_integral_abs.trans ?_
    have hmono := integral_mono_ae ((hint_f ν hsupp).sub (hint_Pq ν hsupp)).abs
      ((hint_abs_pow ν hsupp (q + 1)).const_mul _) (hsupp.mono hrem_pt)
    exact hmono.trans_eq (integral_const_mul _ _)
  have hPq_int (ν : Measure ℝ) [IsProbabilityMeasure ν] (hsupp : ∀ᵐ t ∂ν, |t| ≤ 2 * τ) :
      ∫ t, Pq t ∂ν = ∑ d ∈ Finset.range (q + 1),
        (iteratedDeriv d f 0 / (d.factorial : ℝ)) * ∫ t, t ^ d ∂ν := by
    have heq : Pq = fun t ↦ ∑ d ∈ Finset.range (q + 1),
        (iteratedDeriv d f 0 / (d.factorial : ℝ)) * t ^ d := funext hPq_eq
    rw [heq, integral_finsetSum _ fun d _ ↦ (hint_pow ν hsupp d).const_mul _]
    refine Finset.sum_congr rfl fun d _ ↦ integral_const_mul _ _
  have hpoly_diff : |∫ t, Pq t ∂ν₁ - ∫ t, Pq t ∂ν₂| ≤
      ∑ d ∈ Finset.Icc 2 q, (B d / (d.factorial : ℝ)) * |∫ t, t ^ d ∂ν₁ - ∫ t, t ^ d ∂ν₂| := by
    rw [hPq_int ν₁ hsupp₁, hPq_int ν₂ hsupp₂, ← Finset.sum_sub_distrib]
    have hsub_eq : ∑ d ∈ Finset.range (q + 1),
        ((iteratedDeriv d f 0 / (d.factorial : ℝ)) * (∫ t, t ^ d ∂ν₁) -
          (iteratedDeriv d f 0 / (d.factorial : ℝ)) * (∫ t, t ^ d ∂ν₂)) =
        ∑ d ∈ Finset.Icc 2 q,
          (iteratedDeriv d f 0 / (d.factorial : ℝ)) *
            ((∫ t, t ^ d ∂ν₁) - (∫ t, t ^ d ∂ν₂)) := by
      have hfactor : ∀ d,
          (iteratedDeriv d f 0 / (d.factorial : ℝ)) * (∫ t, t ^ d ∂ν₁) -
            (iteratedDeriv d f 0 / (d.factorial : ℝ)) * (∫ t, t ^ d ∂ν₂) =
          (iteratedDeriv d f 0 / (d.factorial : ℝ)) *
            ((∫ t, t ^ d ∂ν₁) - (∫ t, t ^ d ∂ν₂)) := fun d ↦ by ring
      simp_rw [hfactor]
      symm
      refine Finset.sum_subset (fun d hd ↦ ?_) (fun d hd hnot ↦ ?_)
      · rw [Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega
      · rw [Finset.mem_range] at hd
        rw [Finset.mem_Icc] at hnot
        have hd01 : d = 0 ∨ d = 1 := by omega
        rcases hd01 with rfl | rfl
        · simp [pow_zero, probReal_univ]
        · simp [pow_one, hmean₁, hmean₂]
    rw [hsub_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    rw [Finset.mem_Icc] at hd
    rw [abs_mul, abs_div, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact hf_bnd 0 ⟨by linarith, by linarith⟩ d (by omega)
  have htri1 : |∫ t, f t ∂ν₁ - ∫ t, f t ∂ν₂| ≤
      |∫ t, f t ∂ν₁ - ∫ t, Pq t ∂ν₁| +
        (|∫ t, Pq t ∂ν₁ - ∫ t, Pq t ∂ν₂| + |∫ t, Pq t ∂ν₂ - ∫ t, f t ∂ν₂|) := by
    linarith [abs_sub_le (∫ t, f t ∂ν₁) (∫ t, Pq t ∂ν₁) (∫ t, f t ∂ν₂),
      abs_sub_le (∫ t, Pq t ∂ν₁) (∫ t, Pq t ∂ν₂) (∫ t, f t ∂ν₂)]
  have hrem1 := hrem_int ν₁ hsupp₁
  have hrem2 := hrem_int ν₂ hsupp₂
  rw [abs_sub_comm] at hrem2
  have _ := hq1
  have _ := hB_nn (q + 1)
  nlinarith

/-! ### Cutoff observable, single Lindeberg step, and cutoff removal -/

/-- Smooth `Q`-cutoff localized eigenvalue observable on canonical coordinate space
`Fin N × Fin N → ℝ`. -/
def cutoffObs {N k : ℕ} (idx : Fin k → Fin (Fintype.card (Fin N))) (γ : Fin k → ℝ)
    (G : EuclideanSpace ℝ (Fin k) → ℝ) (B_Q : ℝ) (x : Fin N × Fin N → ℝ) : ℝ :=
  G (WithLp.toLp 2 fun r : Fin k ↦
      (N : ℝ) * ((isHermitian_matrixOfCoords x).eigenvalues₀ (idx r) - γ r)) *
    ∏ r : Fin k, eigenvalueQCutoff (matrixOfCoords x) (isHermitian_matrixOfCoords x) (idx r) B_Q

/-- Definitional expansion of `PaperLib.ProbabilityTheory.cutoffObs`. -/
theorem cutoffObs_def {N k : ℕ} (idx : Fin k → Fin (Fintype.card (Fin N))) (γ : Fin k → ℝ)
    (G : EuclideanSpace ℝ (Fin k) → ℝ) (B_Q : ℝ) (x : Fin N × Fin N → ℝ) :
    cutoffObs idx γ G B_Q x =
      G (WithLp.toLp 2 fun r : Fin k ↦
          (N : ℝ) * ((isHermitian_matrixOfCoords x).eigenvalues₀ (idx r) - γ r)) *
        ∏ r : Fin k,
          eigenvalueQCutoff (matrixOfCoords x) (isHermitian_matrixOfCoords x) (idx r) B_Q := by
  rfl

/-- Continuity of `ProbabilityTheory.matrixOfCoords`. -/
theorem continuous_matrixOfCoords {N : ℕ} :
    Continuous (matrixOfCoords (N := N)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [matrixOfCoords_apply_of_lt _ hij]
    exact (Complex.continuous_ofReal.comp (continuous_apply (i, j))).add
      ((Complex.continuous_ofReal.comp (continuous_apply (j, i))).mul continuous_const)
  · simp_rw [matrixOfCoords_apply_self]
    exact Complex.continuous_ofReal.comp (continuous_apply (i, i))
  · simp_rw [matrixOfCoords_apply_of_gt _ hji]
    exact (Complex.continuous_ofReal.comp (continuous_apply (j, i))).sub
      ((Complex.continuous_ofReal.comp (continuous_apply (i, j))).mul continuous_const)

/-- Continuity of `matrixOfCoords` valued in the subtype of Hermitian matrices. -/
theorem continuous_matrixOfCoords_subtype {N : ℕ} :
    Continuous (fun x : Fin N × Fin N → ℝ ↦
      (⟨matrixOfCoords x, isHermitian_matrixOfCoords x⟩ :
        {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
  continuous_matrixOfCoords.subtype_mk isHermitian_matrixOfCoords

/-- Continuity of `PaperLib.ProbabilityTheory.cutoffObs` for continuous `G` and `B_Q > 0`. -/
theorem continuous_cutoffObs {N k : ℕ} (idx : Fin k → Fin (Fintype.card (Fin N)))
    (γ : Fin k → ℝ) {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : Continuous G)
    {B_Q : ℝ} (hBQ : 0 < B_Q) :
    Continuous (cutoffObs idx γ G B_Q) := by
  unfold cutoffObs
  have htuple : Continuous fun x : Fin N × Fin N → ℝ ↦
      WithLp.toLp 2 fun r : Fin k ↦
        (N : ℝ) * ((isHermitian_matrixOfCoords x).eigenvalues₀ (idx r) - γ r) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ continuous_const.mul
      (((continuous_apply (idx r)).comp
        ((Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℂ)).comp
          continuous_matrixOfCoords_subtype)).sub continuous_const))
  refine (hG.comp htuple).mul (continuous_finsetProd _ fun r _ ↦ ?_)
  exact (continuous_eigenvalueQCutoff (idx r) hBQ).comp continuous_matrixOfCoords_subtype

/-- Uniform supremum bound for `PaperLib.ProbabilityTheory.cutoffObs`. -/
theorem abs_cutoffObs_le {N k : ℕ} (idx : Fin k → Fin (Fintype.card (Fin N)))
    (γ : Fin k → ℝ) {G : EuclideanSpace ℝ (Fin k) → ℝ} {B_G : ℝ}
    (hG0 : ∀ y, |G y| ≤ B_G) (B_Q : ℝ) (x : Fin N × Fin N → ℝ) :
    |cutoffObs idx γ G B_Q x| ≤ B_G := by
  unfold cutoffObs
  rw [abs_mul]
  have hprod_nn : 0 ≤ ∏ r : Fin k,
      eigenvalueQCutoff (matrixOfCoords x) (isHermitian_matrixOfCoords x) (idx r) B_Q :=
    Finset.prod_nonneg fun r _ ↦ eigenvalueQCutoff_nonneg _ _ _ _
  have hprod_le : ∏ r : Fin k,
      eigenvalueQCutoff (matrixOfCoords x) (isHermitian_matrixOfCoords x) (idx r) B_Q ≤ 1 :=
    Finset.prod_le_one₀ (fun r _ ↦ eigenvalueQCutoff_nonneg _ _ _ _)
      (fun r _ ↦ eigenvalueQCutoff_le_one _ _ _ _)
  rw [abs_of_nonneg hprod_nn]
  calc |G _| * ∏ r : Fin k, _
      ≤ |G _| * 1 := mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
    _ = |G _| := mul_one _
    _ ≤ B_G := hG0 _

end

private lemma cutoffObs_congr_matrix {N k : ℕ} (idx : Fin k → Fin (Fintype.card (Fin N)))
    (γ : Fin k → ℝ) (G : EuclideanSpace ℝ (Fin k) → ℝ) (B_Q : ℝ)
    {A B : Matrix (Fin N) (Fin N) ℂ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    G (WithLp.toLp 2 fun r : Fin k ↦ (N : ℝ) * (hA.eigenvalues₀ (idx r) - γ r)) *
        ∏ r : Fin k, eigenvalueQCutoff A hA (idx r) B_Q =
      G (WithLp.toLp 2 fun r : Fin k ↦ (N : ℝ) * (hB.eigenvalues₀ (idx r) - γ r)) *
        ∏ r : Fin k, eigenvalueQCutoff B hB (idx r) B_Q := by
  subst hAB
  rfl

private def updateMeasure {ι : Type*} [DecidableEq ι] (μ₀ : ι → Measure ℝ) (p : ι)
    (ν : Measure ℝ) : ι → Measure ℝ :=
  Function.update μ₀ p ν

private instance {ι : Type*} [DecidableEq ι] (μ₀ : ι → Measure ℝ)
    [∀ q, IsProbabilityMeasure (μ₀ q)] (p : ι) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (q : ι) : IsProbabilityMeasure (updateMeasure μ₀ p ν q) := by
  unfold updateMeasure
  by_cases hqp : q = p
  · subst hqp; simp only [Function.update_self]; infer_instance
  · simp only [Function.update_of_ne hqp]; infer_instance

public section

/-- Single-coordinate Lindeberg swap estimate for an arbitrary continuous bounded observable
`F : (Fin N × Fin N → ℝ) → ℝ` with uniform `(q + 1)`-th order derivative scale `A_N` along
coordinate lines `t ↦ F (Function.update x p t)` on an abstract good event `Good`. -/
theorem lindeberg_single_step_le_of_obs {N q : ℕ} (hq1 : 1 ≤ q)
    {τ B_G C_der A_N p_bad : ℝ} (hτ : 0 < τ) (hBG : 0 ≤ B_G) (hCder : 0 ≤ C_der) (hAN : 0 ≤ A_N)
    {F : (Fin N × Fin N → ℝ) → ℝ} (hF_cont : Continuous F) (hF_bnd : ∀ x, |F x| ≤ B_G)
    {μ₀ : Fin N × Fin N → Measure ℝ} [∀ r, IsProbabilityMeasure (μ₀ r)]
    {p : Fin N × Fin N} (hμ₀p : μ₀ p = Measure.dirac 0)
    (Good : (Fin N × Fin N → ℝ) → Prop)
    (hderiv_p :
      ∀ {x : Fin N × Fin N → ℝ}, x p = 0 → Good x →
        ∀ t ∈ Set.Icc (-2 * τ) (2 * τ),
          ContDiffAt ℝ ((q + 1 : ℕ) : WithTop ℕ∞) (fun s ↦ F (Function.update x p s)) t ∧
            ∀ d : ℕ, d ≤ q + 1 →
              |iteratedDeriv d (fun s ↦ F (Function.update x p s)) t| ≤ C_der * B_G * A_N ^ d)
    {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hsupp₁ : ∀ᵐ t ∂ν₁, |t| ≤ 2 * τ) (hsupp₂ : ∀ᵐ t ∂ν₂, |t| ≤ 2 * τ)
    (hmean₁ : ∫ t, t ∂ν₁ = 0) (hmean₂ : ∫ t, t ∂ν₂ = 0)
    (hbad : (Measure.pi μ₀).real {x | ¬ Good x} ≤ p_bad) :
    |∫ x, F x ∂(Measure.pi (Function.update μ₀ p ν₁)) -
      ∫ x, F x ∂(Measure.pi (Function.update μ₀ p ν₂))| ≤
      2 * B_G * p_bad +
      (∑ d ∈ Finset.Icc 2 q,
        (C_der * B_G * A_N ^ d / (d.factorial : ℝ)) * |∫ t, t ^ d ∂ν₁ - ∫ t, t ^ d ∂ν₂|) +
      (C_der * B_G * A_N ^ (q + 1) / ((q + 1).factorial : ℝ)) *
        ((∫ t, |t| ^ (q + 1) ∂ν₁) + (∫ t, |t| ^ (q + 1) ∂ν₂)) := by
  have hF_int_upd (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      Integrable F (Measure.pi (updateMeasure μ₀ p ν)) :=
    Integrable.of_bound hF_cont.aestronglyMeasurable B_G (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hF_bnd x)
  have hF_prod (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      Integrable (fun z : (Fin N × Fin N → ℝ) × ℝ ↦ F (Function.update z.1 p z.2))
        ((Measure.pi μ₀).prod ν) :=
    (measurePreserving_update_pi μ₀ p ν).integrable_comp_of_integrable (hF_int_upd ν)
  have hF_fubini (ν : Measure ℝ) [IsProbabilityMeasure ν] :
      ∫ x, F x ∂(Measure.pi (Function.update μ₀ p ν)) =
        ∫ x, (∫ t, F (Function.update x p t) ∂ν) ∂(Measure.pi μ₀) := by
    have hmp := measurePreserving_update_pi μ₀ p ν
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF_cont.aestronglyMeasurable]
    exact MeasureTheory.integral_prod _ (hF_prod ν)
  rw [hF_fubini ν₁, hF_fubini ν₂]
  let I₁ : (Fin N × Fin N → ℝ) → ℝ := fun x ↦ ∫ t, F (Function.update x p t) ∂ν₁
  let I₂ : (Fin N × Fin N → ℝ) → ℝ := fun x ↦ ∫ t, F (Function.update x p t) ∂ν₂
  have hI₁_int : Integrable I₁ (Measure.pi μ₀) := (hF_prod ν₁).integral_prod_left
  have hI₂_int : Integrable I₂ (Measure.pi μ₀) := (hF_prod ν₂).integral_prod_left
  have hI_diff_bnd (x : Fin N × Fin N → ℝ) : |I₁ x - I₂ x| ≤ 2 * B_G := by
    have hb (ν : Measure ℝ) [IsProbabilityMeasure ν] : |∫ t, F (Function.update x p t) ∂ν| ≤ B_G :=
      (Real.norm_eq_abs _).symm ▸ (norm_integral_le_of_norm_le_const (C := B_G)
        (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hF_bnd _)).trans_eq (by simp)
    linarith [abs_sub (I₁ x) (I₂ x), hb ν₁, hb ν₂]
  let GoodSet : Set (Fin N × Fin N → ℝ) := {x | Good x}
  let Bad_m : Set (Fin N × Fin N → ℝ) := toMeasurable (Measure.pi μ₀) GoodSetᶜ
  have hBad_meas : MeasurableSet Bad_m := measurableSet_toMeasurable _ _
  have hBad_sub : GoodSetᶜ ⊆ Bad_m := subset_toMeasurable _ _
  have hBad_prob : (Measure.pi μ₀).real Bad_m ≤ p_bad := by
    rw [Measure.real, measure_toMeasurable _, ← Measure.real]; exact hbad
  let B : ℕ → ℝ := fun d ↦ C_der * B_G * A_N ^ d
  have hB_nn : ∀ d, 0 ≤ B d := fun d ↦ by positivity
  let T_err : ℝ :=
    (∑ d ∈ Finset.Icc 2 q, (B d / (d.factorial : ℝ)) * |∫ t, t ^ d ∂ν₁ - ∫ t, t ^ d ∂ν₂|) +
      (B (q + 1) / ((q + 1).factorial : ℝ)) *
        ((∫ t, |t| ^ (q + 1) ∂ν₁) + (∫ t, |t| ^ (q + 1) ∂ν₂))
  have hTerr_nn : 0 ≤ T_err := add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (mul_nonneg (by positivity) (add_nonneg (integral_nonneg fun _ ↦ by positivity)
      (integral_nonneg fun _ ↦ by positivity)))
  have hgood_pt (x : Fin N × Fin N → ℝ) (hxp : x p = 0) (hx : x ∈ GoodSet) :
      |I₁ x - I₂ x| ≤ T_err := by
    have hfx_cont : Continuous (fun t : ℝ ↦ F (Function.update x p t)) :=
      hF_cont.comp (continuous_pi fun r ↦ by
        by_cases hrp : r = p
        · subst hrp; simp only [Function.update_self]; exact continuous_id
        · simp only [Function.update_of_ne hrp]; exact continuous_const)
    have hder := hderiv_p hxp hx
    exact taylor_step_integral_sub_le hq1 hτ hfx_cont
      (fun t ht ↦ (hder t ht).1)
      hB_nn (fun t ht d hd ↦ (hder t ht).2 d hd) hsupp₁ hsupp₂ hmean₁ hmean₂
  have hae_pt : ∀ᵐ x ∂(Measure.pi μ₀),
      |I₁ x - I₂ x| ≤ T_err + Bad_m.indicator (fun _ ↦ 2 * B_G) x := by
    filter_upwards [ae_eval_eq_zero_of_dirac_zero hμ₀p] with x hxp
    by_cases hxm : x ∈ Bad_m
    · simp only [Set.indicator_of_mem hxm]; linarith [hI_diff_bnd x, hTerr_nn]
    · simp only [Set.indicator_of_notMem hxm, add_zero]
      exact hgood_pt x hxp (by by_contra hnot; exact hxm (hBad_sub hnot))
  have hint_rhs : Integrable (fun x ↦ T_err + Bad_m.indicator (fun _ ↦ 2 * B_G) x)
      (Measure.pi μ₀) :=
    (integrable_const _).add ((integrable_const _).indicator hBad_meas)
  rw [← integral_sub hI₁_int hI₂_int]
  refine abs_integral_le_integral_abs.trans <|
    (integral_mono_ae (hI₁_int.sub hI₂_int).abs hint_rhs hae_pt).trans ?_
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hBad_meas),
    integral_const, probReal_univ, one_smul, integral_indicator_const _ hBad_meas, smul_eq_mul]
  have hmul : (Measure.pi μ₀).real Bad_m * (2 * B_G) ≤ 2 * B_G * p_bad := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hBad_prob (by linarith)
  linarith

/-- Single-coordinate Lindeberg swap estimate for `cutoffObs`, combining Fubini via
`measurePreserving_update_pi`, the good-event split via `toMeasurable`, and
`taylor_step_integral_sub_le`. -/
theorem lindeberg_single_step_le {N k q : ℕ} (hq1 : 1 ≤ q)
    {τ B_Q B_G C_der A_N p_bad : ℝ} (hτ : 0 < τ) (hBQ : 0 < B_Q) (hBG : 0 ≤ B_G)
    (hCder : 0 ≤ C_der) (hAN : 0 ≤ A_N)
    (idx : Fin k → Fin (Fintype.card (Fin N))) (γ : Fin k → ℝ)
    {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : Continuous G) (hG0 : ∀ y, |G y| ≤ B_G)
    {μ₀ : Fin N × Fin N → Measure ℝ} [∀ r, IsProbabilityMeasure (μ₀ r)]
    {p : Fin N × Fin N} (hμ₀p : μ₀ p = Measure.dirac 0)
    (Good : Matrix (Fin N) (Fin N) ℂ → Prop)
    (hderiv_p :
      ∀ {H₀ : Matrix (Fin N) (Fin N) ℂ} (hH₀ : H₀.IsHermitian), Good H₀ →
        let f : ℝ → ℝ := fun t ↦
          G (WithLp.toLp 2 fun r : Fin k ↦
              (N : ℝ) * ((isHermitian_add_ofReal_smul hH₀
                (isHermitian_elemMatrix p) t).eigenvalues₀ (idx r) - γ r)) *
            ∏ r : Fin k, eigenvalueQCutoff (H₀ + (t : ℂ) • elemMatrix p)
              (isHermitian_add_ofReal_smul hH₀ (isHermitian_elemMatrix p) t)
              (idx r) B_Q
        ∀ t ∈ Set.Icc (-2 * τ) (2 * τ),
          ContDiffAt ℝ ((q + 1 : ℕ) : WithTop ℕ∞) f t ∧
            ∀ d : ℕ, d ≤ q + 1 →
              |iteratedDeriv d f t| ≤ C_der * B_G * A_N ^ d)
    {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hsupp₁ : ∀ᵐ t ∂ν₁, |t| ≤ 2 * τ) (hsupp₂ : ∀ᵐ t ∂ν₂, |t| ≤ 2 * τ)
    (hmean₁ : ∫ t, t ∂ν₁ = 0) (hmean₂ : ∫ t, t ∂ν₂ = 0)
    (hbad : (Measure.pi μ₀).real {x | ¬ Good (matrixOfCoords x)} ≤ p_bad) :
    |∫ x, cutoffObs idx γ G B_Q x ∂(Measure.pi (Function.update μ₀ p ν₁)) -
      ∫ x, cutoffObs idx γ G B_Q x ∂(Measure.pi (Function.update μ₀ p ν₂))| ≤
      2 * B_G * p_bad +
      (∑ d ∈ Finset.Icc 2 q,
        (C_der * B_G * A_N ^ d / (d.factorial : ℝ)) * |∫ t, t ^ d ∂ν₁ - ∫ t, t ^ d ∂ν₂|) +
      (C_der * B_G * A_N ^ (q + 1) / ((q + 1).factorial : ℝ)) *
        ((∫ t, |t| ^ (q + 1) ∂ν₁) + (∫ t, |t| ^ (q + 1) ∂ν₂)) := by
  refine lindeberg_single_step_le_of_obs hq1 hτ hBG hCder hAN
    (continuous_cutoffObs idx γ hG hBQ) (abs_cutoffObs_le idx γ hG0 _) hμ₀p
    (fun x ↦ Good (matrixOfCoords x)) (fun {x} hxp hGood ↦ ?_)
    hsupp₁ hsupp₂ hmean₁ hmean₂ hbad
  have hfx_eq : (fun s : ℝ ↦ cutoffObs idx γ G B_Q (Function.update x p s)) =
      fun t ↦
        G (WithLp.toLp 2 fun r : Fin k ↦
            (N : ℝ) * ((isHermitian_add_ofReal_smul (isHermitian_matrixOfCoords x)
              (isHermitian_elemMatrix p) t).eigenvalues₀ (idx r) - γ r)) *
          ∏ r : Fin k, eigenvalueQCutoff (matrixOfCoords x + (t : ℂ) • elemMatrix p)
            (isHermitian_add_ofReal_smul (isHermitian_matrixOfCoords x)
              (isHermitian_elemMatrix p) t)
            (idx r) B_Q :=
    funext fun t ↦ cutoffObs_congr_matrix idx γ G B_Q
      (matrixOfCoords_update_of_eq_zero hxp t) _ _
  rw [hfx_eq]
  exact hderiv_p (isHermitian_matrixOfCoords x) hGood

/-- Removal of the `Q`-cutoff product on `Measure.pi μ` using the union bound over the `k`
eigenvalue indices and `toMeasurable`. -/
theorem cutoff_removal_le {N k : ℕ} {B_Q B_G p_Q : ℝ} (hBQ : 0 < B_Q)
    (hBG : 0 ≤ B_G) (idx : Fin k → Fin (Fintype.card (Fin N))) (γ : Fin k → ℝ)
    {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : Continuous G) (hG0 : ∀ y, |G y| ≤ B_G)
    {μ : Fin N × Fin N → Measure ℝ} [∀ p, IsProbabilityMeasure (μ p)]
    (hQ_prob : ∀ α : Fin (Fintype.card (Fin N)),
      (Measure.pi μ).real {x |
        (∃ β : Fin (Fintype.card (Fin N)), β ≠ α ∧
          (isHermitian_matrixOfCoords x).eigenvalues₀ β =
            (isHermitian_matrixOfCoords x).eigenvalues₀ α) ∨
        B_Q < eigenvalueQ (matrixOfCoords x) (isHermitian_matrixOfCoords x) α} ≤
        p_Q) :
    |∫ x, G (WithLp.toLp 2 fun r : Fin k ↦
        (N : ℝ) * ((isHermitian_matrixOfCoords x).eigenvalues₀ (idx r) - γ r)) ∂(Measure.pi μ) -
      ∫ x, cutoffObs idx γ G B_Q x ∂(Measure.pi μ)| ≤
      (k : ℝ) * B_G * p_Q := by
  let g : (Fin N × Fin N → ℝ) → ℝ := fun x ↦
    G (WithLp.toLp 2 fun r : Fin k ↦
      (N : ℝ) * ((isHermitian_matrixOfCoords x).eigenvalues₀ (idx r) - γ r))
  have hg_cont : Continuous g := hG.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦
    continuous_const.mul (((continuous_apply (idx r)).comp
      ((Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℂ)).comp
        continuous_matrixOfCoords_subtype)).sub continuous_const)))
  have hg_int : Integrable g (Measure.pi μ) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable B_G (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hG0 _)
  have hc_int : Integrable (cutoffObs idx γ G B_Q) (Measure.pi μ) :=
    Integrable.of_bound (continuous_cutoffObs idx γ hG hBQ).aestronglyMeasurable B_G
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_cutoffObs_le idx γ hG0 _ x)
  let BadQ (r : Fin k) : Set (Fin N × Fin N → ℝ) :=
    {x | (∃ β : Fin (Fintype.card (Fin N)), β ≠ idx r ∧
        (isHermitian_matrixOfCoords x).eigenvalues₀ β =
          (isHermitian_matrixOfCoords x).eigenvalues₀ (idx r)) ∨
      B_Q < eigenvalueQ (matrixOfCoords x) (isHermitian_matrixOfCoords x) (idx r)}
  let BadAll : Set (Fin N × Fin N → ℝ) := ⋃ r : Fin k, BadQ r
  let Bad_m : Set (Fin N × Fin N → ℝ) := toMeasurable (Measure.pi μ) BadAll
  have hBad_meas : MeasurableSet Bad_m := measurableSet_toMeasurable _ _
  have hBad_sub : BadAll ⊆ Bad_m := subset_toMeasurable _ _
  have hBad_prob : (Measure.pi μ).real Bad_m ≤ (k : ℝ) * p_Q := by
    have hmeq : (Measure.pi μ) Bad_m = (Measure.pi μ) BadAll := measure_toMeasurable _
    rw [Measure.real, hmeq, ← Measure.real]
    calc (Measure.pi μ).real BadAll
        ≤ ∑ r : Fin k, (Measure.pi μ).real (BadQ r) := measureReal_iUnion_fintype_le BadQ
      _ ≤ ∑ _r : Fin k, p_Q := Finset.sum_le_sum fun r _ ↦ hQ_prob (idx r)
      _ = (k : ℝ) * p_Q := by simp
  have hpt (x : Fin N × Fin N → ℝ) :
      |g x - cutoffObs idx γ G B_Q x| ≤ Bad_m.indicator (fun _ ↦ B_G) x := by
    by_cases hxm : x ∈ Bad_m
    · simp only [Set.indicator_of_mem hxm]
      have hprod_nn : 0 ≤ ∏ r : Fin k, eigenvalueQCutoff (matrixOfCoords x)
          (isHermitian_matrixOfCoords x) (idx r) B_Q :=
        Finset.prod_nonneg fun r _ ↦ eigenvalueQCutoff_nonneg _ _ _ _
      have hprod_le : ∏ r : Fin k, eigenvalueQCutoff (matrixOfCoords x)
          (isHermitian_matrixOfCoords x) (idx r) B_Q ≤ 1 :=
        Finset.prod_le_one₀ (fun r _ ↦ eigenvalueQCutoff_nonneg _ _ _ _)
          (fun r _ ↦ eigenvalueQCutoff_le_one _ _ _ _)
      have hfac : g x - cutoffObs idx γ G B_Q x =
          g x * (1 - ∏ r : Fin k, eigenvalueQCutoff (matrixOfCoords x)
            (isHermitian_matrixOfCoords x) (idx r) B_Q) := by
        simp only [cutoffObs, g]; ring
      have h1m : |1 - ∏ r : Fin k, eigenvalueQCutoff (matrixOfCoords x)
          (isHermitian_matrixOfCoords x) (idx r) B_Q| =
          1 - ∏ r : Fin k, eigenvalueQCutoff (matrixOfCoords x)
            (isHermitian_matrixOfCoords x) (idx r) B_Q :=
        abs_of_nonneg (by linarith)
      rw [hfac, abs_mul, h1m]
      calc |g x| * (1 - ∏ r : Fin k, _)
          ≤ |g x| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |g x| := mul_one _
        _ ≤ B_G := hG0 _
    · simp only [Set.indicator_of_notMem hxm]
      have hprod1 : ∏ r : Fin k, eigenvalueQCutoff (matrixOfCoords x)
          (isHermitian_matrixOfCoords x) (idx r) B_Q = 1 := by
        refine Finset.prod_eq_one fun r _ ↦ ?_
        have hnotr : x ∉ BadQ r := fun hr ↦ hxm (hBad_sub (Set.mem_iUnion.mpr ⟨r, hr⟩))
        simp only [BadQ, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hnotr
        exact eigenvalueQCutoff_eq_one_of_le (isHermitian_matrixOfCoords x) hBQ hnotr.1 hnotr.2
      simp [cutoffObs, g, hprod1]
  rw [← integral_sub hg_int hc_int]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (hg_int.sub hc_int).abs ((integrable_const _).indicator hBad_meas)
    hpt).trans ?_
  rw [integral_indicator_const _ hBad_meas, smul_eq_mul]
  calc (Measure.pi μ).real Bad_m * B_G
      ≤ ((k : ℝ) * p_Q) * B_G := mul_le_mul_of_nonneg_right hBad_prob hBG
    _ = (k : ℝ) * B_G * p_Q := by ring

end

/-! ### Hybrid ensembles, variance matching, and coordinate moment bounds -/

private def hybridMeasure {N : ℕ} (ν ν' : Fin N × Fin N → Measure ℝ)
    (s : Finset (Fin N × Fin N)) (q : Fin N × Fin N) : Measure ℝ :=
  if q ∈ s then ν' q else ν q

private instance {N : ℕ} (ν ν' : Fin N × Fin N → Measure ℝ)
    [∀ q, IsProbabilityMeasure (ν q)] [∀ q, IsProbabilityMeasure (ν' q)]
    (s : Finset (Fin N × Fin N)) (q : Fin N × Fin N) :
    IsProbabilityMeasure (hybridMeasure ν ν' s q) := by
  unfold hybridMeasure
  split_ifs <;> infer_instance

private def zeroedHybrid {N : ℕ} (ν ν' : Fin N × Fin N → Measure ℝ)
    (s : Finset (Fin N × Fin N)) (p : Fin N × Fin N) : Fin N × Fin N → Measure ℝ :=
  Function.update (hybridMeasure ν ν' s) p (Measure.dirac 0)

private instance {N : ℕ} (ν ν' : Fin N × Fin N → Measure ℝ)
    [∀ q, IsProbabilityMeasure (ν q)] [∀ q, IsProbabilityMeasure (ν' q)]
    (s : Finset (Fin N × Fin N)) (p q : Fin N × Fin N) :
    IsProbabilityMeasure (zeroedHybrid ν ν' s p q) := by
  unfold zeroedHybrid
  by_cases hqp : q = p
  · subst hqp; simp only [Function.update_self]; infer_instance
  · simp only [Function.update_of_ne hqp]; infer_instance

private lemma zeroedHybrid_self {N : ℕ} (ν ν' : Fin N × Fin N → Measure ℝ)
    (s : Finset (Fin N × Fin N)) (p : Fin N × Fin N) :
    zeroedHybrid ν ν' s p p = Measure.dirac 0 := by
  unfold zeroedHybrid
  exact Function.update_self p _ _

public section

/-- Symmetry-class target variance for off-diagonal canonical coordinate `p`:
`N⁻¹` (`p.1 < p.2`) and `0` (`p.2 < p.1`) for real symmetric (`isReal = true`), and `(2 N)⁻¹`
for both real and imaginary coordinates in the complex Hermitian class (`isReal = false`). -/
def targetVar (isReal : Bool) (N : ℕ) (p : Fin N × Fin N) : ℝ :=
  if isReal then (if p.1 < p.2 then (N : ℝ)⁻¹ else 0) else (2 * (N : ℝ))⁻¹

/-- Real-symmetric branch of `PaperLib.ProbabilityTheory.targetVar`. -/
@[simp]
theorem targetVar_true (N : ℕ) (p : Fin N × Fin N) :
    targetVar true N p = if p.1 < p.2 then (N : ℝ)⁻¹ else 0 := by rfl

/-- Complex-Hermitian branch of `PaperLib.ProbabilityTheory.targetVar`. -/
@[simp]
theorem targetVar_false (N : ℕ) (p : Fin N × Fin N) :
    targetVar false N p = (2 * (N : ℝ))⁻¹ := by rfl

end

private lemma targetVar_nonneg (isReal : Bool) (N : ℕ) (p : Fin N × Fin N) :
    0 ≤ targetVar isReal N p := by
  cases isReal <;> simp only [targetVar_true, targetVar_false]
  · positivity
  · split_ifs <;> positivity

private lemma targetVar_le_inv (isReal : Bool) {N : ℕ} (hN : 1 ≤ N) (p : Fin N × Fin N) :
    targetVar isReal N p ≤ (N : ℝ)⁻¹ := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  cases isReal <;> simp only [targetVar_true, targetVar_false]
  · rw [inv_le_inv₀ (by positivity) hN_pos]; linarith
  · split_ifs
    · exact le_rfl
    · positivity

private lemma targetVar_add_swap (isReal : Bool) {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    targetVar isReal N (i, j) + targetVar isReal N (j, i) = (N : ℝ)⁻¹ := by
  cases isReal <;> simp only [targetVar_true, targetVar_false]
  · ring
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · simp [hgt, not_lt.mpr hgt.le]

private lemma row_variance_defect_zeroedHybrid_of_targetVar {N : ℕ} (hN : 1 ≤ N)
    (v : Fin N × Fin N → ℝ) (hv_nn : ∀ p, 0 ≤ v p)
    (hv_sum : ∀ i j : Fin N, i ≠ j → v (i, j) + v (j, i) = (N : ℝ)⁻¹)
    {ν ν' : Fin N × Fin N → Measure ℝ}
    [∀ q, IsProbabilityMeasure (ν q)] [∀ q, IsProbabilityMeasure (ν' q)]
    {δ_v : ℝ} (hδv_nn : 0 ≤ δ_v) (hδv_le : δ_v ≤ (4 * (N : ℝ) ^ 2)⁻¹)
    (hvar : ∀ q : Fin N × Fin N, q.1 ≠ q.2 → |∫ t, t ^ 2 ∂(ν q) - v q| ≤ δ_v)
    (hvar' : ∀ q : Fin N × Fin N, q.1 ≠ q.2 → |∫ t, t ^ 2 ∂(ν' q) - v q| ≤ δ_v)
    (hint2 : ∀ q : Fin N × Fin N, Integrable (fun t : ℝ ↦ t ^ 2) (ν q))
    (hint2' : ∀ q : Fin N × Fin N, Integrable (fun t : ℝ ↦ t ^ 2) (ν' q))
    (s : Finset (Fin N × Fin N)) (p : Fin N × Fin N) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i,
      |∫ x, ‖matrixOfCoords x i j‖ ^ 2 ∂(Measure.pi (zeroedHybrid ν ν' s p)) - (N : ℝ)⁻¹| ≤
      2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hint_z (q : Fin N × Fin N) :
      Integrable (fun t : ℝ ↦ t ^ 2) (zeroedHybrid ν ν' s p q) := by
    unfold zeroedHybrid
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self]; exact integrable_dirac (by simp)
    · simp only [Function.update_of_ne hqp, hybridMeasure]
      split_ifs
      · exact hint2' q
      · exact hint2 q
  have hvar_h (q : Fin N × Fin N) (hq : q.1 ≠ q.2) :
      |∫ t, t ^ 2 ∂(hybridMeasure ν ν' s q) - v q| ≤ δ_v := by
    unfold hybridMeasure
    split_ifs
    · exact hvar' q hq
    · exact hvar q hq
  have hterm (j : Fin N) (hj : j ∈ Finset.univ.erase i) :
      |∫ x, ‖matrixOfCoords x i j‖ ^ 2 ∂(Measure.pi (zeroedHybrid ν ν' s p)) - (N : ℝ)⁻¹| ≤
        (if (i, j) = p ∨ (j, i) = p then (N : ℝ)⁻¹ else 0) + 2 * δ_v := by
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [integral_norm_sq_matrixOfCoords_pi_of_ne (zeroedHybrid ν ν' s p) hij
      (hint_z (i, j)) (hint_z (j, i)), ← hv_sum i j hij]
    have hsplit : (∫ t, t ^ 2 ∂zeroedHybrid ν ν' s p (i, j)) +
        (∫ t, t ^ 2 ∂zeroedHybrid ν ν' s p (j, i)) -
        (v (i, j) + v (j, i)) =
        ((∫ t, t ^ 2 ∂zeroedHybrid ν ν' s p (i, j)) - v (i, j)) +
        ((∫ t, t ^ 2 ∂zeroedHybrid ν ν' s p (j, i)) - v (j, i)) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    by_cases h1 : (i, j) = p
    · have h2 : (j, i) ≠ p := fun h ↦ hij (congr_arg Prod.fst (h1.trans h.symm))
      simp only [h1, true_or, ↓reduceIte, zeroedHybrid, Function.update_self,
        Function.update_of_ne h2, integral_dirac, zero_pow (by norm_num : 2 ≠ 0), zero_sub,
        abs_neg, abs_of_nonneg (hv_nn p)]
      linarith [hvar_h (j, i) hij.symm, hδv_nn, hv_nn (j, i)]
    · by_cases h2 : (j, i) = p
      · simp only [h2, or_true, ↓reduceIte, zeroedHybrid, Function.update_self,
          Function.update_of_ne h1, integral_dirac, zero_pow (by norm_num : 2 ≠ 0), zero_sub,
          abs_neg, abs_of_nonneg (hv_nn p)]
        linarith [hvar_h (i, j) hij, hδv_nn, hv_nn (i, j)]
      · simp only [h1, h2, or_self, ↓reduceIte, zero_add, zeroedHybrid,
          Function.update_of_ne h1, Function.update_of_ne h2]
        linarith [hvar_h (i, j) hij, hvar_h (j, i) hij.symm]
  have hhit_card : ((Finset.univ.erase i).filter (fun j ↦ (i, j) = p ∨ (j, i) = p)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
    rw [Finset.mem_filter, Finset.mem_erase] at hj₁ hj₂
    rcases hj₁.2 with h1 | h1 <;> rcases hj₂.2 with h2 | h2
    · exact congr_arg Prod.snd (h1.trans h2.symm)
    · exact absurd (congr_arg Prod.fst (h1.trans h2.symm)).symm hj₂.1.1
    · exact absurd (congr_arg Prod.fst (h2.trans h1.symm)).symm hj₁.1.1
    · exact congr_arg Prod.fst (h1.trans h2.symm)
  calc ∑ j ∈ Finset.univ.erase i,
          |∫ x, ‖matrixOfCoords x i j‖ ^ 2 ∂(Measure.pi (zeroedHybrid ν ν' s p)) - (N : ℝ)⁻¹|
      ≤ ∑ j ∈ Finset.univ.erase i,
          ((if (i, j) = p ∨ (j, i) = p then (N : ℝ)⁻¹ else 0) + 2 * δ_v) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.univ.erase i, if (i, j) = p ∨ (j, i) = p then (N : ℝ)⁻¹ else 0) +
          ∑ _j ∈ Finset.univ.erase i, (2 * δ_v) := Finset.sum_add_distrib
    _ ≤ (N : ℝ)⁻¹ + (N : ℝ) * (2 * δ_v) := by
        refine add_le_add ?_ ?_
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hc : (((Finset.univ.erase i).filter
              (fun j ↦ (i, j) = p ∨ (j, i) = p)).card : ℝ) ≤ 1 := by exact_mod_cast hhit_card
          nlinarith [inv_nonneg.mpr hN_pos.le]
        · rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
            exact_mod_cast (Finset.card_erase_le.trans (by simp))
          exact mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ (N : ℝ)⁻¹ + (N : ℝ) * (2 * (4 * (N : ℝ) ^ 2)⁻¹) := by gcongr
    _ = (3 / 2 : ℝ) * (N : ℝ)⁻¹ := by field_simp; ring
    _ ≤ 2 / (N : ℝ) := by
        rw [show (2 : ℝ) / (N : ℝ) = 2 * (N : ℝ)⁻¹ from div_eq_mul_inv _ _]
        gcongr; norm_num

private lemma row_variance_defect_zeroedHybrid {N : ℕ} (hN : 1 ≤ N) (isReal : Bool)
    {ν ν' : Fin N × Fin N → Measure ℝ}
    [∀ q, IsProbabilityMeasure (ν q)] [∀ q, IsProbabilityMeasure (ν' q)]
    {δ_v : ℝ} (hδv_nn : 0 ≤ δ_v) (hδv_le : δ_v ≤ (4 * (N : ℝ) ^ 2)⁻¹)
    (hvar : ∀ q : Fin N × Fin N, q.1 ≠ q.2 →
      |∫ t, t ^ 2 ∂(ν q) - targetVar isReal N q| ≤ δ_v)
    (hvar' : ∀ q : Fin N × Fin N, q.1 ≠ q.2 →
      |∫ t, t ^ 2 ∂(ν' q) - targetVar isReal N q| ≤ δ_v)
    (hint2 : ∀ q : Fin N × Fin N, Integrable (fun t : ℝ ↦ t ^ 2) (ν q))
    (hint2' : ∀ q : Fin N × Fin N, Integrable (fun t : ℝ ↦ t ^ 2) (ν' q))
    (s : Finset (Fin N × Fin N)) (p : Fin N × Fin N) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i,
      |∫ x, ‖matrixOfCoords x i j‖ ^ 2 ∂(Measure.pi (zeroedHybrid ν ν' s p)) - (N : ℝ)⁻¹| ≤
      2 / (N : ℝ) :=
  row_variance_defect_zeroedHybrid_of_targetVar hN (targetVar isReal N)
    (targetVar_nonneg isReal N) (fun _ _ hij ↦ targetVar_add_swap isReal hij)
    hδv_nn hδv_le hvar hvar' hint2 hint2' s p i

public section

/-- Row-variance defect (`c_v = 2`) and off-diagonal lower variance bound `(2 N)⁻¹` for a
product-measure ensemble whose coordinate variances approximate an arbitrary matching variance split
`v : Fin N × Fin N → ℝ` (`0 ≤ v p` and `v (i, j) + v (j, i) = N⁻¹` for `i ≠ j`). -/
theorem row_variance_defect_base_of_targetVar {N : ℕ} (hN : 1 ≤ N)
    (v : Fin N × Fin N → ℝ)
    (hv_sum : ∀ i j : Fin N, i ≠ j → v (i, j) + v (j, i) = (N : ℝ)⁻¹)
    {ν : Fin N × Fin N → Measure ℝ} [∀ q, IsProbabilityMeasure (ν q)]
    {δ_v : ℝ} (hδv_nn : 0 ≤ δ_v) (hδv_le : δ_v ≤ (4 * (N : ℝ) ^ 2)⁻¹)
    (hvar : ∀ q : Fin N × Fin N, q.1 ≠ q.2 → |∫ t, t ^ 2 ∂(ν q) - v q| ≤ δ_v)
    (hint2 : ∀ q : Fin N × Fin N, Integrable (fun t : ℝ ↦ t ^ 2) (ν q)) :
    (∀ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      |∫ x, ‖matrixOfCoords x i j‖ ^ 2 ∂(Measure.pi ν) - (N : ℝ)⁻¹| ≤ 2 / (N : ℝ)) ∧
    (∀ i j : Fin N, i ≠ j → (2 * (N : ℝ))⁻¹ ≤ ∫ x, ‖matrixOfCoords x i j‖ ^ 2 ∂(Measure.pi ν)) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hentry (i j : Fin N) (hij : i ≠ j) :
      |∫ x, ‖matrixOfCoords x i j‖ ^ 2 ∂(Measure.pi ν) - (N : ℝ)⁻¹| ≤ 2 * δ_v := by
    rw [integral_norm_sq_matrixOfCoords_pi_of_ne ν hij (hint2 (i, j)) (hint2 (j, i)),
      ← hv_sum i j hij]
    have hsplit : (∫ t, t ^ 2 ∂ν (i, j)) + (∫ t, t ^ 2 ∂ν (j, i)) -
        (v (i, j) + v (j, i)) =
        ((∫ t, t ^ 2 ∂ν (i, j)) - v (i, j)) +
        ((∫ t, t ^ 2 ∂ν (j, i)) - v (j, i)) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith [hvar (i, j) hij, hvar (j, i) hij.symm])
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · calc ∑ j ∈ Finset.univ.erase i,
            |∫ x, ‖matrixOfCoords x i j‖ ^ 2 ∂(Measure.pi ν) - (N : ℝ)⁻¹|
        ≤ ∑ _j ∈ Finset.univ.erase i, (2 * δ_v) :=
          Finset.sum_le_sum fun j hj ↦ hentry i j (Finset.ne_of_mem_erase hj).symm
      _ = ((Finset.univ.erase i).card : ℝ) * (2 * δ_v) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 * (4 * (N : ℝ) ^ 2)⁻¹) := by
          have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
            exact_mod_cast (Finset.card_erase_le.trans (by simp))
          exact mul_le_mul hcard (by linarith) (by linarith) hN_pos.le
      _ = (2 * (N : ℝ))⁻¹ := by field_simp; ring
      _ ≤ 2 / (N : ℝ) := by
          rw [div_eq_mul_inv, mul_inv]
          have h1 : (2 : ℝ)⁻¹ ≤ 2 := by norm_num
          nlinarith [inv_nonneg.mpr hN_pos.le]
  · have h1 := (abs_le.mp (hentry i j hij)).1
    have h2 : 2 * δ_v ≤ (2 * (N : ℝ))⁻¹ := by
      calc 2 * δ_v ≤ 2 * (4 * (N : ℝ) ^ 2)⁻¹ := by linarith
        _ = (2 * (N : ℝ) ^ 2)⁻¹ := by field_simp; ring
        _ ≤ (2 * (N : ℝ))⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            nlinarith
    have h3 : (N : ℝ)⁻¹ - (2 * (N : ℝ))⁻¹ = (2 * (N : ℝ))⁻¹ := by field_simp; ring
    linarith

/-- Row-variance defect (`c_v = 2`) and off-diagonal lower variance bound `(2 N)⁻¹` for a
product-measure ensemble whose coordinate variances approximate `targetVar`. -/
theorem row_variance_defect_base {N : ℕ} (hN : 1 ≤ N) (isReal : Bool)
    {ν : Fin N × Fin N → Measure ℝ} [∀ q, IsProbabilityMeasure (ν q)]
    {δ_v : ℝ} (hδv_nn : 0 ≤ δ_v) (hδv_le : δ_v ≤ (4 * (N : ℝ) ^ 2)⁻¹)
    (hvar : ∀ q : Fin N × Fin N, q.1 ≠ q.2 →
      |∫ t, t ^ 2 ∂(ν q) - targetVar isReal N q| ≤ δ_v)
    (hint2 : ∀ q : Fin N × Fin N, Integrable (fun t : ℝ ↦ t ^ 2) (ν q)) :
    (∀ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      |∫ x, ‖matrixOfCoords x i j‖ ^ 2 ∂(Measure.pi ν) - (N : ℝ)⁻¹| ≤ 2 / (N : ℝ)) ∧
    (∀ i j : Fin N, i ≠ j → (2 * (N : ℝ))⁻¹ ≤ ∫ x, ‖matrixOfCoords x i j‖ ^ 2 ∂(Measure.pi ν)) :=
  row_variance_defect_base_of_targetVar hN (targetVar isReal N)
    (fun _ _ hij ↦ targetVar_add_swap isReal hij) hδv_nn hδv_le hvar hint2

/-- For any standard Wigner matrix `H`, the sum of second moments of the conjugate-pair canonical
coordinates `(i, j)` and `(j, i)` (`i ≠ j`) equals `N⁻¹`. -/
theorem coord_sq_integral_sum_eq_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ : ℝ} (hW : IsStandardWignerMatrix H P c₂)
    {i j : Fin N} (hij : i ≠ j) :
    (∫ ω, coordsOfMatrix (H ω) (i, j) ^ 2 ∂P) +
      (∫ ω, coordsOfMatrix (H ω) (j, i) ^ 2 ∂P) = (N : ℝ)⁻¹ := by
  have hW_def := (isStandardWignerMatrix_def H P c₂).mp hW
  have hW_aw := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW_def.1
  have hmeas_H := hW_aw.2.2.2.2.1
  have hLp2_H := hW_aw.2.2.2.2.2.2.1
  have hre_im_sum {a b : Fin N} (hab : a < b) :
      (∫ ω, coordsOfMatrix (H ω) (a, b) ^ 2 ∂P) +
        (∫ ω, coordsOfMatrix (H ω) (b, a) ^ 2 ∂P) = (N : ℝ)⁻¹ := by
    have hint_norm : Integrable (fun ω ↦ ‖H ω a b‖ ^ 2) P :=
      (hLp2_H a b).integrable_norm_pow (by norm_num)
    have hint_re : Integrable (fun ω ↦ (H ω a b).re ^ 2) P := by
      refine hint_norm.mono'
        ((Complex.continuous_re.measurable.comp (hmeas_H a b)).pow_const 2).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_abs _).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
    have hint_im : Integrable (fun ω ↦ (H ω a b).im ^ 2) P := by
      refine hint_norm.mono'
        ((Complex.continuous_im.measurable.comp (hmeas_H a b)).pow_const 2).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_abs _).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2)
    simp_rw [coordsOfMatrix_of_le (p := (a, b)) _ hab.le,
      coordsOfMatrix_of_gt (p := (b, a)) _ hab]
    rw [← integral_add hint_re hint_im]
    have hpt : (fun ω ↦ (H ω a b).re ^ 2 + (H ω a b).im ^ 2) = fun ω ↦ ‖H ω a b‖ ^ 2 := by
      ext ω; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hpt]
    exact hW_def.2 a b hab.ne
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hre_im_sum hlt
  · rw [add_comm]
    exact hre_im_sum hgt

/-- Exact off-diagonal canonical coordinate second moment for a standard Wigner matrix in either
the real symmetric (`isReal = true`) or complex Hermitian (`isReal = false`) symmetry class. -/
theorem coord_sq_integral_eq_targetVar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ : ℝ} (hW : IsStandardWignerMatrix H P c₂)
    {isReal : Bool}
    (hsym : (isReal = true ∧ IsRealSymmetricEnsemble H) ∨
      (isReal = false ∧ IsComplexHermitianEnsemble H P))
    {p : Fin N × Fin N} (hp : p.1 ≠ p.2) :
    ∫ ω, coordsOfMatrix (H ω) p ^ 2 ∂P = targetVar isReal N p := by
  have hW_def := (isStandardWignerMatrix_def H P c₂).mp hW
  have hW_aw := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW_def.1
  have hmeas_H := hW_aw.2.2.2.2.1
  have hLp2_H := hW_aw.2.2.2.2.2.2.1
  rcases hsym with ⟨rfl, hreal⟩ | ⟨rfl, hcplx⟩
  · simp only [targetVar_true]
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      have heq : (fun ω ↦ coordsOfMatrix (H ω) p ^ 2) = fun ω ↦ ‖H ω p.1 p.2‖ ^ 2 := by
        ext ω
        rw [coordsOfMatrix_of_le _ hlt.le, Complex.sq_norm, Complex.normSq_apply,
          (isRealSymmetricEnsemble_def _).mp hreal ω p.1 p.2]
        ring
      rw [heq]
      exact hW_def.2 p.1 p.2 hp
    · simp only [not_lt.mpr hgt.le, ↓reduceIte]
      have heq : (fun ω ↦ coordsOfMatrix (H ω) p ^ 2) = fun _ ↦ (0 : ℝ) := by
        ext ω
        rw [coordsOfMatrix_of_gt _ hgt, (isRealSymmetricEnsemble_def _).mp hreal ω p.2 p.1]
        norm_num
      rw [heq, integral_zero]
  · simp only [targetVar_false]
    have hre_im (a b : Fin N) (hab : a < b) :
        ∫ ω, (H ω a b).re ^ 2 ∂P = (2 * (N : ℝ))⁻¹ ∧
        ∫ ω, (H ω a b).im ^ 2 ∂P = (2 * (N : ℝ))⁻¹ := by
      have heq_var := ((isComplexHermitianEnsemble_def _ _).mp hcplx a b hab).2
      have hint_norm : Integrable (fun ω ↦ ‖H ω a b‖ ^ 2) P :=
        (hLp2_H a b).integrable_norm_pow (by norm_num)
      have hint_re : Integrable (fun ω ↦ (H ω a b).re ^ 2) P := by
        refine hint_norm.mono'
          ((Complex.continuous_re.measurable.comp (hmeas_H a b)).pow_const 2).aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (sq_abs _).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
      have hint_im : Integrable (fun ω ↦ (H ω a b).im ^ 2) P := by
        refine hint_norm.mono'
          ((Complex.continuous_im.measurable.comp (hmeas_H a b)).pow_const 2).aestronglyMeasurable
          (.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (sq_abs _).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2)
      have hsum : (∫ ω, (H ω a b).re ^ 2 ∂P) + (∫ ω, (H ω a b).im ^ 2 ∂P) = (N : ℝ)⁻¹ := by
        rw [← integral_add hint_re hint_im]
        have hpt : (fun ω ↦ (H ω a b).re ^ 2 + (H ω a b).im ^ 2) = fun ω ↦ ‖H ω a b‖ ^ 2 := by
          ext ω; rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [hpt]
        exact hW_def.2 a b hab.ne
      have hhalf : (2 * (N : ℝ))⁻¹ + (2 * (N : ℝ))⁻¹ = (N : ℝ)⁻¹ := by ring
      constructor <;> linarith
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · simp_rw [coordsOfMatrix_of_le _ hlt.le]
      exact (hre_im p.1 p.2 hlt).1
    · simp_rw [coordsOfMatrix_of_gt _ hgt]
      exact (hre_im p.2 p.1 hgt).2

/-- Extract `L^d` integrability and `N ^ (-d/2) * M_d` moment bound for canonical coordinates from
rescaled entry moments. -/
theorem coord_memLp_and_integral_abs_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ M_d : ℝ} (hW : IsStandardWignerMatrix H P c₂)
    (hLp : ∀ i j : Fin N, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) d P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ d ∂P ≤ M_d) (p : Fin N × Fin N) :
    MemLp (fun ω ↦ coordsOfMatrix (H ω) p) d P ∧
      ∫ ω, |coordsOfMatrix (H ω) p| ^ d ∂P ≤ (N : ℝ) ^ (-(d : ℝ) / 2) * M_d := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hW_aw := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp ((isStandardWignerMatrix_def _ _ _).mp
    hW).1
  have hmeas_coord : Measurable fun ω ↦ coordsOfMatrix (H ω) p :=
    measurable_coordsOfMatrix_apply hW_aw.2.2.2.2.1 p
  let a : Fin N := if p.1 ≤ p.2 then p.1 else p.2
  let b : Fin N := if p.1 ≤ p.2 then p.2 else p.1
  have hle_entry (ω : Ω) : |coordsOfMatrix (H ω) p| ≤ ‖H ω a b‖ := by
    by_cases h : p.1 ≤ p.2
    · simp only [a, b, h, ↓reduceIte, coordsOfMatrix_of_le _ h]
      exact Complex.abs_re_le_norm _
    · have hlt : p.2 < p.1 := lt_of_not_ge h
      simp only [a, b, h, ↓reduceIte, coordsOfMatrix_of_gt _ hlt]
      exact Complex.abs_im_le_norm _
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hLp_ab : MemLp (fun ω ↦ H ω a b) d P := by
    have h1 := ((hLp a b).1).const_mul (((Real.sqrt N : ℝ) : ℂ)⁻¹)
    have heq : (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ)⁻¹ * (((Real.sqrt N : ℝ) : ℂ) * H ω a b)) =
        fun ω ↦ H ω a b := by
      ext ω
      rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'), one_mul]
    simpa [heq] using h1
  have hLp_coord : MemLp (fun ω ↦ coordsOfMatrix (H ω) p) d P :=
    hLp_ab.norm.mono' hmeas_coord.aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hle_entry ω)
  have hpow_eq : (Real.sqrt N) ^ d = (N : ℝ) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; ring
  have hnorm_sc (ω : Ω) : ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ d =
      (N : ℝ) ^ ((d : ℝ) / 2) * ‖H ω a b‖ ^ d := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt_pos, mul_pow, hpow_eq]
  have hint_norm : Integrable (fun ω ↦ ‖H ω a b‖ ^ d) P :=
    hLp_ab.integrable_norm_pow (by omega)
  have hint_coord : Integrable (fun ω ↦ |coordsOfMatrix (H ω) p| ^ d) P := by
    simpa [Real.norm_eq_abs] using hLp_coord.integrable_norm_pow (by omega)
  have hint_le : ∫ ω, |coordsOfMatrix (H ω) p| ^ d ∂P ≤ ∫ ω, ‖H ω a b‖ ^ d ∂P :=
    integral_mono hint_coord hint_norm fun ω ↦
      pow_le_pow_left₀ (abs_nonneg _) (hle_entry ω) d
  have hsc_le : (N : ℝ) ^ ((d : ℝ) / 2) * ∫ ω, ‖H ω a b‖ ^ d ∂P ≤ M_d := by
    rw [← integral_const_mul]
    simpa only [hnorm_sc] using (hLp a b).2
  refine ⟨hLp_coord, hint_le.trans ?_⟩
  have hpos_rpow : (0 : ℝ) < (N : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hN_pos _
  rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hN_pos.le, inv_mul_eq_div,
    le_div_iff₀ hpos_rpow, mul_comm]
  exact hsc_le

/-- Every canonical coordinate of a standard Wigner matrix has zero mean. -/
theorem coord_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ : ℝ}
    (hW : IsStandardWignerMatrix H P c₂) (p : Fin N × Fin N) :
    ∫ ω, coordsOfMatrix (H ω) p ∂P = 0 := by
  have hW_aw := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp ((isStandardWignerMatrix_def _ _ _).mp
    hW).1
  have hLp2_H := hW_aw.2.2.2.2.2.2.1
  have hmean_H := hW_aw.2.2.2.2.2.2.2.1
  by_cases h : p.1 ≤ p.2
  · simp_rw [coordsOfMatrix_of_le _ h]
    simpa [hmean_H p.1 p.2] using
      Complex.reCLM.integral_comp_comm ((hLp2_H p.1 p.2).integrable one_le_two)
  · have hlt : p.2 < p.1 := lt_of_not_ge h
    simp_rw [coordsOfMatrix_of_gt _ hlt]
    simpa [hmean_H p.2 p.1] using
      Complex.imCLM.integral_comp_comm ((hLp2_H p.2 p.1).integrable one_le_two)

/-- Translate rescaled four-moment matching hypotheses into unscaled canonical coordinate moment
discrepancy bounds. -/
theorem coord_moment_diff_of_rate {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {N : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {H' : Ω' → Matrix (Fin N) (Fin N) ℂ}
    {c₀ C₁ : ℝ}
    (hoff : ∀ i j : Fin N, i < j → ∀ a b : ℕ, a + b ≤ 4 →
      |∫ ω, ((Real.sqrt N * (H ω i j).re) ^ a * (Real.sqrt N * (H ω i j).im) ^ b) ∂P -
        ∫ ω', ((Real.sqrt N * (H' ω' i j).re) ^ a * (Real.sqrt N * (H' ω' i j).im) ^ b) ∂P'| ≤
        C₁ * (N : ℝ) ^ (-(1 : ℝ) / 2 - c₀))
    (hdiag : ∀ i : Fin N, ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
      |∫ ω, (Real.sqrt N * (H ω i i).re) ^ r ∂P -
        ∫ ω', (Real.sqrt N * (H' ω' i i).re) ^ r ∂P'| ≤
        C₁ * (N : ℝ) ^ (-c₀)) :
    (∀ p : Fin N × Fin N, p.1 ≠ p.2 → ∀ r : ℕ, r ≤ 4 →
      |∫ ω, coordsOfMatrix (H ω) p ^ r ∂P - ∫ ω', coordsOfMatrix (H' ω') p ^ r ∂P'| ≤
        C₁ * (N : ℝ) ^ (-(r : ℝ) / 2 - 1 / 2 - c₀)) ∧
    (∀ p : Fin N × Fin N, p.1 = p.2 →
      |∫ ω, coordsOfMatrix (H ω) p ^ 2 ∂P - ∫ ω', coordsOfMatrix (H' ω') p ^ 2 ∂P'| ≤
        C₁ * (N : ℝ) ^ (-1 - c₀)) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hscale (r : ℕ) (f : Ω → ℝ) (g : Ω' → ℝ) {B : ℝ}
      (h : |∫ ω, (Real.sqrt N * f ω) ^ r ∂P - ∫ ω', (Real.sqrt N * g ω') ^ r ∂P'| ≤ B) :
      |∫ ω, f ω ^ r ∂P - ∫ ω', g ω' ^ r ∂P'| ≤ (N : ℝ) ^ (-(r : ℝ) / 2) * B := by
    have hpow : (Real.sqrt N) ^ r = (N : ℝ) ^ ((r : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; ring
    have hpos : (0 : ℝ) < (N : ℝ) ^ ((r : ℝ) / 2) := Real.rpow_pos_of_pos hN_pos _
    have hf : ∫ ω, (Real.sqrt N * f ω) ^ r ∂P = (N : ℝ) ^ ((r : ℝ) / 2) * ∫ ω, f ω ^ r ∂P := by
      simp_rw [mul_pow, hpow]; exact integral_const_mul _ _
    have hg : ∫ ω', (Real.sqrt N * g ω') ^ r ∂P' =
        (N : ℝ) ^ ((r : ℝ) / 2) * ∫ ω', g ω' ^ r ∂P' := by
      simp_rw [mul_pow, hpow]; exact integral_const_mul _ _
    rw [hf, hg, ← mul_sub, abs_mul, abs_of_pos hpos] at h
    rw [show -(r : ℝ) / 2 = -((r : ℝ) / 2) by ring, Real.rpow_neg hN_pos.le, inv_mul_eq_div,
      le_div_iff₀ hpos, mul_comm]
    exact h
  refine ⟨fun p hp r hr ↦ ?_, fun p hp ↦ ?_⟩
  · have hbound : |∫ ω, (Real.sqrt N * coordsOfMatrix (H ω) p) ^ r ∂P -
        ∫ ω', (Real.sqrt N * coordsOfMatrix (H' ω') p) ^ r ∂P'| ≤
        C₁ * (N : ℝ) ^ (-(1 : ℝ) / 2 - c₀) := by
      rcases lt_or_gt_of_ne hp with hlt | hgt
      · simp_rw [coordsOfMatrix_of_le _ hlt.le]
        simpa using hoff p.1 p.2 hlt r 0 (by omega)
      · simp_rw [coordsOfMatrix_of_gt _ hgt]
        simpa using hoff p.2 p.1 hgt 0 r (by omega)
    refine (hscale r _ _ hbound).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hN_pos]
    congr 2; ring
  · rcases p with ⟨i, j⟩
    dsimp only at hp
    subst hp
    have hbound : |∫ ω, (Real.sqrt N * coordsOfMatrix (H ω) (i, i)) ^ 2 ∂P -
        ∫ ω', (Real.sqrt N * coordsOfMatrix (H' ω') (i, i)) ^ 2 ∂P'| ≤
        C₁ * (N : ℝ) ^ (-c₀) := by
      simp_rw [coordsOfMatrix_of_le (p := (i, i)) _ le_rfl]
      exact hdiag i 2 (by omega) le_rfl
    refine (hscale 2 _ _ hbound).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hN_pos]
    congr 2; push_cast; ring

/-- Quantitative moment-perturbation bounds (orders `2, 3, 4`) and absolute-moment bounds
(orders `3, 5`) for truncated-and-recentered coordinates at scale `τ = N ^ (-1/2 + ε)`. -/
theorem trunc_marginal_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N p₀ : ℕ} (hN : 1 ≤ N) (hp₀ : 5 ≤ p₀)
    {ε M_max : ℝ} (hM1 : 1 ≤ M_max)
    (hp₀_eps : ∀ r : ℕ, r ≤ 4 → (8 : ℝ) ≤ ε * ((p₀ - r : ℕ) : ℝ))
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₂ : ℝ} (hW : IsStandardWignerMatrix H P c₂)
    (hLp : ∀ d ∈ ({1, 2, 3, 4, 5, p₀} : Finset ℕ),
      ∀ i j : Fin N, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) d P ∧
        ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ d ∂P ≤ M_max)
    (p : Fin N × Fin N) :
    let τ : ℝ := (N : ℝ) ^ (-(1 : ℝ) / 2 + ε)
    let X : Ω → ℝ := fun ω ↦ coordsOfMatrix (H ω) p
    let X_tr : Ω → ℝ := truncRecenter P X τ
    |∫ ω, X_tr ω ^ 2 ∂P - ∫ ω, X ω ^ 2 ∂P| ≤ 2 * M_max ^ 2 * (N : ℝ) ^ (-9 : ℝ) ∧
    |∫ ω, X_tr ω ^ 3 ∂P - ∫ ω, X ω ^ 3 ∂P| ≤ 6 * M_max ^ 3 * (N : ℝ) ^ (-(19 : ℝ) / 2) ∧
    |∫ ω, X_tr ω ^ 4 ∂P - ∫ ω, X ω ^ 4 ∂P| ≤ 14 * M_max ^ 4 * (N : ℝ) ^ (-10 : ℝ) ∧
    ∫ ω, |X_tr ω| ^ 3 ∂P ≤ 16 * M_max ^ 3 * (N : ℝ) ^ (-(3 : ℝ) / 2) ∧
    ∫ ω, |X_tr ω| ^ 5 ∂P ≤ 64 * M_max ^ 5 * (N : ℝ) ^ (-(5 : ℝ) / 2) := by
  intro τ X X_tr
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hN_pos _
  have hW_aw := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp ((isStandardWignerMatrix_def _ _ _).mp
    hW).1
  have hX_meas : Measurable X := measurable_coordsOfMatrix_apply hW_aw.2.2.2.2.1 p
  have hX_mean : ∫ ω, X ω ∂P = 0 := coord_integral_eq_zero hW p
  have hMom (d : ℕ) (hd1 : 1 ≤ d) (hdmem : d ∈ ({1, 2, 3, 4, 5, p₀} : Finset ℕ)) :
      MemLp X d P ∧ ∫ ω, |X ω| ^ d ∂P ≤ (N : ℝ) ^ (-(d : ℝ) / 2) * M_max :=
    coord_memLp_and_integral_abs_pow_le hN hd1 hW (hLp d hdmem) p
  have hLp1 := hMom 1 le_rfl (by simp)
  have hLp2 := hMom 2 (by omega) (by simp)
  have hLp3 := hMom 3 (by omega) (by simp)
  have hLp5 := hMom 5 (by omega) (by simp)
  have hLpp := hMom p₀ (by omega) (by simp)
  have hLp1_bd : ∫ ω, |X ω| ∂P ≤ (N : ℝ) ^ (-(1 : ℝ) / 2) * M_max := by
    simpa using hLp1.2
  have hLp2_bd : ∫ ω, |X ω| ^ 2 ∂P ≤ (N : ℝ) ^ (-1 : ℝ) * M_max := by
    convert hLp2.2 using 2; norm_num
  have hLp3_bd : ∫ ω, |X ω| ^ 3 ∂P ≤ (N : ℝ) ^ (-(3 : ℝ) / 2) * M_max := by
    convert hLp3.2 using 2
  have hLp5_bd : ∫ ω, |X ω| ^ 5 ∂P ≤ (N : ℝ) ^ (-(5 : ℝ) / 2) * M_max := by
    convert hLp5.2 using 2
  have hTr (r : ℕ) (hr : r ≤ 4) :
      (τ ^ (p₀ - r))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P ≤ M_max * (N : ℝ) ^ (-(r : ℝ) / 2 - 8) := by
    calc (τ ^ (p₀ - r))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P
        ≤ (τ ^ (p₀ - r))⁻¹ * ((N : ℝ) ^ (-(p₀ : ℝ) / 2) * M_max) :=
          mul_le_mul_of_nonneg_left hLpp.2 (by positivity)
      _ = M_max * ((τ ^ (p₀ - r))⁻¹ * (N : ℝ) ^ (-(p₀ : ℝ) / 2)) := by ring
      _ = M_max * (N : ℝ) ^ (-(r : ℝ) / 2 - ε * ((p₀ - r : ℕ) : ℝ)) := by
          rw [rpow_trunc_factor hN (by omega : r ≤ p₀)]
      _ ≤ M_max * (N : ℝ) ^ (-(r : ℝ) / 2 - 8) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [hp₀_eps r hr]))
            (by linarith)
  have hT1 : (τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P ≤ M_max * (N : ℝ) ^ (-(17 : ℝ) / 2) := by
    convert hTr 1 (by omega) using 2; norm_num
  have hT2 : (τ ^ (p₀ - 2))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P ≤ M_max * (N : ℝ) ^ (-9 : ℝ) := by
    convert hTr 2 (by omega) using 2; norm_num
  have hT3 : (τ ^ (p₀ - 3))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P ≤ M_max * (N : ℝ) ^ (-(19 : ℝ) / 2) := by
    convert hTr 3 (by omega) using 2; norm_num
  have hT4 : (τ ^ (p₀ - 4))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P ≤ M_max * (N : ℝ) ^ (-10 : ℝ) := by
    convert hTr 4 le_rfl using 2; norm_num
  have hT1_nn : 0 ≤ (τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  have hM0 : 0 ≤ M_max := by linarith
  have hM_le (a b : ℕ) (hab : a ≤ b) : M_max ^ a ≤ M_max ^ b :=
    pow_le_pow_right₀ hM1 hab
  have hrpow_le (a b : ℝ) (hab : a ≤ b) : (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 hab
  have hT1_sq : ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) ^ 2 ≤ M_max ^ 2 * (N : ℝ) ^ (-17 : ℝ) := by
    refine (pow_le_pow_left₀ hT1_nn hT1 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]
    congr 2; norm_num
  have hT1_cube : ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) ^ 3 ≤
      M_max ^ 3 * (N : ℝ) ^ (-(51 : ℝ) / 2) := by
    refine (pow_le_pow_left₀ hT1_nn hT1 3).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]
    congr 2; norm_num
  have hT1_four : ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) ^ 4 ≤
      M_max ^ 4 * (N : ℝ) ^ (-34 : ℝ) := by
    refine (pow_le_pow_left₀ hT1_nn hT1 4).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]
    congr 2; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h2 := abs_integral_sq_truncRecenter_sub_le hX_meas hX_mean hτ_pos hp₀ hLpp.1
    have ha : (τ ^ (p₀ - 2))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P ≤ M_max ^ 2 * (N : ℝ) ^ (-9 : ℝ) :=
      hT2.trans (mul_le_mul_of_nonneg_right (by simpa using hM_le 1 2 (by omega))
        (Real.rpow_nonneg hN_pos.le _))
    have hb : ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) ^ 2 ≤ M_max ^ 2 * (N : ℝ) ^ (-9 : ℝ) :=
      hT1_sq.trans (mul_le_mul_of_nonneg_left (hrpow_le _ _ (by norm_num)) (by positivity))
    linarith
  · have h3 := abs_integral_cube_truncRecenter_sub_le hX_meas hX_mean hτ_pos hp₀ hLpp.1
    have hprod2 : ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) * (∫ ω, |X ω| ^ 2 ∂P) ≤
        M_max ^ 2 * (N : ℝ) ^ (-(19 : ℝ) / 2) := by
      refine (mul_le_mul hT1 hLp2_bd (integral_nonneg fun _ ↦ by positivity)
        (by positivity)).trans_eq ?_
      calc M_max * (N : ℝ) ^ (-(17 : ℝ) / 2) * ((N : ℝ) ^ (-1 : ℝ) * M_max)
          = M_max ^ 2 * ((N : ℝ) ^ (-(17 : ℝ) / 2) * (N : ℝ) ^ (-1 : ℝ)) := by ring
        _ = M_max ^ 2 * (N : ℝ) ^ (-(19 : ℝ) / 2) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
    have ha : (τ ^ (p₀ - 3))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P ≤ M_max ^ 3 * (N : ℝ) ^ (-(19 : ℝ) / 2) :=
      hT3.trans (mul_le_mul_of_nonneg_right (by simpa using hM_le 1 3 (by omega))
        (Real.rpow_nonneg hN_pos.le _))
    have hb : ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) * (∫ ω, |X ω| ^ 2 ∂P) ≤
        M_max ^ 3 * (N : ℝ) ^ (-(19 : ℝ) / 2) :=
      hprod2.trans (mul_le_mul_of_nonneg_right (hM_le 2 3 (by omega))
        (Real.rpow_nonneg hN_pos.le _))
    have hc : ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) ^ 3 ≤
        M_max ^ 3 * (N : ℝ) ^ (-(19 : ℝ) / 2) :=
      hT1_cube.trans (mul_le_mul_of_nonneg_left (hrpow_le _ _ (by norm_num)) (by positivity))
    linarith
  · have h4 := abs_integral_pow_four_truncRecenter_sub_le hX_meas hX_mean hτ_pos hp₀ hLpp.1
    have hprod3 : ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) * (∫ ω, |X ω| ^ 3 ∂P) ≤
        M_max ^ 2 * (N : ℝ) ^ (-10 : ℝ) := by
      refine (mul_le_mul hT1 hLp3_bd (integral_nonneg fun _ ↦ by positivity)
        (by positivity)).trans_eq ?_
      calc M_max * (N : ℝ) ^ (-(17 : ℝ) / 2) * ((N : ℝ) ^ (-(3 : ℝ) / 2) * M_max)
          = M_max ^ 2 * ((N : ℝ) ^ (-(17 : ℝ) / 2) * (N : ℝ) ^ (-(3 : ℝ) / 2)) := by ring
        _ = M_max ^ 2 * (N : ℝ) ^ (-10 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
    have hprod2 : ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) ^ 2 * (∫ ω, |X ω| ^ 2 ∂P) ≤
        M_max ^ 3 * (N : ℝ) ^ (-18 : ℝ) := by
      refine (mul_le_mul hT1_sq hLp2_bd (integral_nonneg fun _ ↦ by positivity)
        (by positivity)).trans_eq ?_
      calc M_max ^ 2 * (N : ℝ) ^ (-17 : ℝ) * ((N : ℝ) ^ (-1 : ℝ) * M_max)
          = M_max ^ 3 * ((N : ℝ) ^ (-17 : ℝ) * (N : ℝ) ^ (-1 : ℝ)) := by ring
        _ = M_max ^ 3 * (N : ℝ) ^ (-18 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
    have ha : (τ ^ (p₀ - 4))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P ≤ M_max ^ 4 * (N : ℝ) ^ (-10 : ℝ) :=
      hT4.trans (mul_le_mul_of_nonneg_right (by simpa using hM_le 1 4 (by omega))
        (Real.rpow_nonneg hN_pos.le _))
    have hb : ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) * (∫ ω, |X ω| ^ 3 ∂P) ≤
        M_max ^ 4 * (N : ℝ) ^ (-10 : ℝ) :=
      hprod3.trans (mul_le_mul_of_nonneg_right (hM_le 2 4 (by omega))
        (Real.rpow_nonneg hN_pos.le _))
    have hc : ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) ^ 2 * (∫ ω, |X ω| ^ 2 ∂P) ≤
        M_max ^ 4 * (N : ℝ) ^ (-10 : ℝ) :=
      hprod2.trans (mul_le_mul (hM_le 3 4 (by omega)) (hrpow_le _ _ (by norm_num))
        (Real.rpow_nonneg hN_pos.le _) (by positivity))
    have hd : ((τ ^ (p₀ - 1))⁻¹ * ∫ ω, |X ω| ^ p₀ ∂P) ^ 4 ≤
        M_max ^ 4 * (N : ℝ) ^ (-10 : ℝ) :=
      hT1_four.trans (mul_le_mul_of_nonneg_left (hrpow_le _ _ (by norm_num)) (by positivity))
    linarith
  · have h3 := integral_abs_pow_truncRecenter_le hX_meas hτ_pos.le (d := 3) (by omega) hLp3.1
    have h1pow : (∫ ω, |X ω| ∂P) ^ 3 ≤ (N : ℝ) ^ (-(3 : ℝ) / 2) * M_max ^ 3 := by
      refine (pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hLp1_bd 3).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]
      congr 2; norm_num
    have h3m : ∫ ω, |X ω| ^ 3 ∂P ≤ (N : ℝ) ^ (-(3 : ℝ) / 2) * M_max ^ 3 :=
      hLp3_bd.trans (mul_le_mul_of_nonneg_left (by simpa using hM_le 1 3 (by omega))
        (Real.rpow_nonneg hN_pos.le _))
    have h3' : ∫ ω, |X_tr ω| ^ 3 ∂P ≤ 8 * ((∫ ω, |X ω| ^ 3 ∂P) + (∫ ω, |X ω| ∂P) ^ 3) := by
      simpa [X_tr, show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num] using h3
    linarith
  · have h5 := integral_abs_pow_truncRecenter_le hX_meas hτ_pos.le (d := 5) (by omega) hLp5.1
    have h1pow : (∫ ω, |X ω| ∂P) ^ 5 ≤ (N : ℝ) ^ (-(5 : ℝ) / 2) * M_max ^ 5 := by
      refine (pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hLp1_bd 5).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]
      congr 2; norm_num
    have h5m : ∫ ω, |X ω| ^ 5 ∂P ≤ (N : ℝ) ^ (-(5 : ℝ) / 2) * M_max ^ 5 :=
      hLp5_bd.trans (mul_le_mul_of_nonneg_left (by simpa using hM_le 1 5 (by omega))
        (Real.rpow_nonneg hN_pos.le _))
    have h5' : ∫ ω, |X_tr ω| ^ 5 ∂P ≤ 32 * ((∫ ω, |X ω| ^ 5 ∂P) + (∫ ω, |X ω| ∂P) ^ 5) := by
      simpa [X_tr, show (2 : ℝ) ^ (5 : ℕ) = 32 by norm_num] using h5
    linarith

/-- Coordinate-by-coordinate Lindeberg telescoping bound between two product-measure ensembles
`Measure.pi ν` and `Measure.pi ν'` for an arbitrary continuous bounded observable
`F : (Fin N × Fin N → ℝ) → ℝ` with uniform 5th-order derivative scale `A_N` and an arbitrary
matching target variance split `v : Fin N × Fin N → ℝ`. -/
theorem lindeberg_telescope_le_of_obs {N : ℕ} (hN1 : 1 ≤ N)
    (v : Fin N × Fin N → ℝ) (hv_nn : ∀ p, 0 ≤ v p)
    (hv_sum : ∀ i j : Fin N, i ≠ j → v (i, j) + v (j, i) = (N : ℝ)⁻¹)
    {τ B_G C_der A_N p_bad err_diag err_off δ_v : ℝ}
    (hτ : 0 < τ) (hBG : 0 ≤ B_G) (hCder : 0 ≤ C_der) (hAN : 0 ≤ A_N)
    (herr_off_nn : 0 ≤ err_off)
    (hδv_nn : 0 ≤ δ_v) (hδv_le : δ_v ≤ (4 * (N : ℝ) ^ 2)⁻¹) {K : ℝ≥0}
    {F : (Fin N × Fin N → ℝ) → ℝ} (hF_cont : Continuous F) (hF_bnd : ∀ x, |F x| ≤ B_G)
    (Good : (Fin N × Fin N → ℝ) → Prop)
    (hderiv_all :
      ∀ (p : Fin N × Fin N) {x : Fin N × Fin N → ℝ}, x p = 0 → Good x →
        ∀ t ∈ Set.Icc (-2 * τ) (2 * τ),
          ContDiffAt ℝ (5 : WithTop ℕ∞) (fun s ↦ F (Function.update x p s)) t ∧
            ∀ d : ℕ, d ≤ 5 →
              |iteratedDeriv d (fun s ↦ F (Function.update x p s)) t| ≤ C_der * B_G * A_N ^ d)
    (hloc_prob : ∀ {μ : Fin N × Fin N → Measure ℝ} [∀ q, IsProbabilityMeasure (μ q)],
      IsSubgaussianWignerMatrix (matrixOfCoords (N := N)) (Measure.pi μ) K 2 →
      (Measure.pi μ).real {x | ¬ Good x} ≤ p_bad)
    {ν ν' : Fin N × Fin N → Measure ℝ}
    [∀ q, IsProbabilityMeasure (ν q)] [∀ q, IsProbabilityMeasure (ν' q)]
    (hsub : ∀ q, HasSubgaussianMGF (id : ℝ → ℝ) K (ν q))
    (hsub' : ∀ q, HasSubgaussianMGF (id : ℝ → ℝ) K (ν' q))
    (hsupp : ∀ q, ∀ᵐ t ∂(ν q), |t| ≤ 2 * τ) (hsupp' : ∀ q, ∀ᵐ t ∂(ν' q), |t| ≤ 2 * τ)
    (hmean : ∀ q, ∫ t, t ∂(ν q) = 0) (hmean' : ∀ q, ∫ t, t ∂(ν' q) = 0)
    (hvar : ∀ q : Fin N × Fin N, q.1 ≠ q.2 → |∫ t, t ^ 2 ∂(ν q) - v q| ≤ δ_v)
    (hvar' : ∀ q : Fin N × Fin N, q.1 ≠ q.2 → |∫ t, t ^ 2 ∂(ν' q) - v q| ≤ δ_v)
    (hint2 : ∀ q, Integrable (fun t : ℝ ↦ t ^ 2) (ν q))
    (hint2' : ∀ q, Integrable (fun t : ℝ ↦ t ^ 2) (ν' q))
    (hdiag_step : ∀ p : Fin N × Fin N, p.1 = p.2 →
      2 * B_G * p_bad +
        (∑ d ∈ Finset.Icc 2 2,
          (C_der * B_G * A_N ^ d / (d.factorial : ℝ)) *
            |∫ t, t ^ d ∂(ν p) - ∫ t, t ^ d ∂(ν' p)|) +
        (C_der * B_G * A_N ^ 3 / ((3 : ℕ).factorial : ℝ)) *
          ((∫ t, |t| ^ 3 ∂(ν p)) + (∫ t, |t| ^ 3 ∂(ν' p))) ≤ err_diag)
    (hoff_step : ∀ p : Fin N × Fin N, p.1 ≠ p.2 →
      2 * B_G * p_bad +
        (∑ d ∈ Finset.Icc 2 4,
          (C_der * B_G * A_N ^ d / (d.factorial : ℝ)) *
            |∫ t, t ^ d ∂(ν p) - ∫ t, t ^ d ∂(ν' p)|) +
        (C_der * B_G * A_N ^ 5 / ((5 : ℕ).factorial : ℝ)) *
          ((∫ t, |t| ^ 5 ∂(ν p)) + (∫ t, |t| ^ 5 ∂(ν' p))) ≤ err_off) :
    |∫ x, F x ∂(Measure.pi ν) - ∫ x, F x ∂(Measure.pi ν')| ≤
      (N : ℝ) * err_diag + (N : ℝ) ^ 2 * err_off := by
  let stepCost : Fin N × Fin N → ℝ := fun p ↦ if p.1 = p.2 then err_diag else err_off
  have hind (s : Finset (Fin N × Fin N)) :
      |∫ x, F x ∂(Measure.pi (hybridMeasure ν ν' ∅)) -
        ∫ x, F x ∂(Measure.pi (hybridMeasure ν ν' s))| ≤ ∑ p ∈ s, stepCost p := by
    induction s using Finset.induction with
    | empty => simp
    | @insert p s hp ih =>
      have hupd1 : Function.update (zeroedHybrid ν ν' s p) p (ν p) = hybridMeasure ν ν' s := by
        ext q; by_cases hqp : q = p
        · subst hqp; simp [hybridMeasure, hp]
        · simp [zeroedHybrid, Function.update_of_ne hqp]
      have hupd2 : Function.update (zeroedHybrid ν ν' s p) p (ν' p) =
          hybridMeasure ν ν' (insert p s) := by
        ext q; by_cases hqp : q = p
        · subst hqp; simp [hybridMeasure]
        · simp [zeroedHybrid, hybridMeasure, hqp]
      have hsub_z : ∀ q, HasSubgaussianMGF (id : ℝ → ℝ) K (zeroedHybrid ν ν' s p q) := fun q ↦ by
        unfold zeroedHybrid; by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self]; exact hasSubgaussianMGF_id_dirac_zero K
        · simp only [Function.update_of_ne hqp, hybridMeasure]; split_ifs
          · exact hsub' q
          · exact hsub q
      have hbad_z := hloc_prob <|
        isSubgaussianWignerMatrix_matrixOfCoords_pi (zeroedHybrid ν ν' s p) hsub_z
          (row_variance_defect_zeroedHybrid_of_targetVar hN1 v hv_nn hv_sum hδv_nn hδv_le
            hvar hvar' hint2 hint2' s p)
      have hstep : |∫ x, F x ∂(Measure.pi (hybridMeasure ν ν' s)) -
          ∫ x, F x ∂(Measure.pi (hybridMeasure ν ν' (insert p s)))| ≤ stepCost p := by
        rw [← hupd1, ← hupd2]
        by_cases hdiag : p.1 = p.2
        · simp only [stepCost, hdiag, ↓reduceIte]
          refine (lindeberg_single_step_le_of_obs (q := 2) (by omega) hτ hBG hCder hAN
            hF_cont hF_bnd (μ₀ := zeroedHybrid ν ν' s p) (zeroedHybrid_self ν ν' s p) Good
            (fun {x} hxp hx t ht ↦ ?_) (hsupp p) (hsupp' p) (hmean p) (hmean' p) hbad_z).trans
            (hdiag_step p hdiag)
          have hd := hderiv_all p hxp hx t ht
          exact ⟨hd.1.of_le (by norm_num), fun d hd' ↦ hd.2 d (by omega)⟩
        · simp only [stepCost, hdiag, ↓reduceIte]
          exact (lindeberg_single_step_le_of_obs (q := 4) (by omega) hτ hBG hCder hAN
            hF_cont hF_bnd (μ₀ := zeroedHybrid ν ν' s p) (zeroedHybrid_self ν ν' s p) Good
            (hderiv_all p) (hsupp p) (hsupp' p) (hmean p) (hmean' p) hbad_z).trans
            (hoff_step p hdiag)
      rw [Finset.sum_insert hp]
      exact (abs_sub_le _ (∫ x, F x ∂(Measure.pi (hybridMeasure ν ν' s))) _).trans (by linarith)
  have hfull := hind Finset.univ
  rw [show hybridMeasure ν ν' ∅ = ν from funext fun _ ↦ by simp [hybridMeasure],
    show hybridMeasure ν ν' Finset.univ = ν' from funext fun _ ↦ by simp [hybridMeasure]] at hfull
  refine hfull.trans ?_
  rw [Finset.sum_ite]
  have hdiag_card : (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2)).card = N := by
    rw [show Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2) =
        Finset.univ.image (fun i : Fin N ↦ (i, i)) from by ext ⟨i, j⟩; simp [eq_comm],
      Finset.card_image_of_injective _ fun _ _ h ↦ congr_arg Prod.fst h,
      Finset.card_univ, Fintype.card_fin]
  have hoff_card : ((Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1 = p.2)).card : ℝ) ≤
      (N : ℝ) ^ 2 :=
    (by exact_mod_cast Finset.card_filter_le _ _ :
      ((Finset.univ.filter _).card : ℝ) ≤
        ((Finset.univ : Finset (Fin N × Fin N)).card : ℝ)).trans_eq (by simp [sq])
  rw [Finset.sum_const, Finset.sum_const, hdiag_card, nsmul_eq_mul, nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hoff_card herr_off_nn)

/-- Coordinate-by-coordinate Lindeberg telescoping bound between two product-measure ensembles
`Measure.pi ν` and `Measure.pi ν'` on `Fin N × Fin N → ℝ` with an arbitrary matching target
variance split `v : Fin N × Fin N → ℝ` (`0 ≤ v p` and `v (i, j) + v (j, i) = N⁻¹` for `i ≠ j`). -/
theorem lindeberg_telescope_le_of_targetVar {N k : ℕ} (hN1 : 1 ≤ N)
    (v : Fin N × Fin N → ℝ) (hv_nn : ∀ p, 0 ≤ v p)
    (hv_sum : ∀ i j : Fin N, i ≠ j → v (i, j) + v (j, i) = (N : ℝ)⁻¹)
    {τ B_Q B_G C_der A_N p_bad err_diag err_off δ_v : ℝ}
    (hτ : 0 < τ) (hBQ : 0 < B_Q) (hBG : 0 ≤ B_G) (hCder : 0 ≤ C_der) (hAN : 0 ≤ A_N)
    (herr_off_nn : 0 ≤ err_off)
    (hδv_nn : 0 ≤ δ_v) (hδv_le : δ_v ≤ (4 * (N : ℝ) ^ 2)⁻¹) {K : ℝ≥0}
    (idx : Fin k → Fin (Fintype.card (Fin N))) (γ : Fin k → ℝ)
    {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : Continuous G) (hG0 : ∀ y, |G y| ≤ B_G)
    (Good : Matrix (Fin N) (Fin N) ℂ → Prop)
    (hderiv_all :
      ∀ (p : Fin N × Fin N) {H₀ : Matrix (Fin N) (Fin N) ℂ} (hH₀ : H₀.IsHermitian),
        Good H₀ →
        let f : ℝ → ℝ := fun t ↦
          G (WithLp.toLp 2 fun r : Fin k ↦
              (N : ℝ) * ((isHermitian_add_ofReal_smul hH₀
                (isHermitian_elemMatrix p) t).eigenvalues₀ (idx r) - γ r)) *
            ∏ r : Fin k, eigenvalueQCutoff (H₀ + (t : ℂ) • elemMatrix p)
              (isHermitian_add_ofReal_smul hH₀ (isHermitian_elemMatrix p) t)
              (idx r) B_Q
        ∀ t ∈ Set.Icc (-2 * τ) (2 * τ),
          ContDiffAt ℝ (5 : WithTop ℕ∞) f t ∧
            ∀ d : ℕ, d ≤ 5 →
              |iteratedDeriv d f t| ≤ C_der * B_G * A_N ^ d)
    (hloc_prob : ∀ {μ : Fin N × Fin N → Measure ℝ} [∀ q, IsProbabilityMeasure (μ q)],
      IsSubgaussianWignerMatrix (matrixOfCoords (N := N)) (Measure.pi μ) K 2 →
      (Measure.pi μ).real {x | ¬ Good (matrixOfCoords x)} ≤ p_bad)
    {ν ν' : Fin N × Fin N → Measure ℝ}
    [∀ q, IsProbabilityMeasure (ν q)] [∀ q, IsProbabilityMeasure (ν' q)]
    (hsub : ∀ q, HasSubgaussianMGF (id : ℝ → ℝ) K (ν q))
    (hsub' : ∀ q, HasSubgaussianMGF (id : ℝ → ℝ) K (ν' q))
    (hsupp : ∀ q, ∀ᵐ t ∂(ν q), |t| ≤ 2 * τ) (hsupp' : ∀ q, ∀ᵐ t ∂(ν' q), |t| ≤ 2 * τ)
    (hmean : ∀ q, ∫ t, t ∂(ν q) = 0) (hmean' : ∀ q, ∫ t, t ∂(ν' q) = 0)
    (hvar : ∀ q : Fin N × Fin N, q.1 ≠ q.2 → |∫ t, t ^ 2 ∂(ν q) - v q| ≤ δ_v)
    (hvar' : ∀ q : Fin N × Fin N, q.1 ≠ q.2 → |∫ t, t ^ 2 ∂(ν' q) - v q| ≤ δ_v)
    (hint2 : ∀ q, Integrable (fun t : ℝ ↦ t ^ 2) (ν q))
    (hint2' : ∀ q, Integrable (fun t : ℝ ↦ t ^ 2) (ν' q))
    (hdiag_step : ∀ p : Fin N × Fin N, p.1 = p.2 →
      2 * B_G * p_bad +
        (∑ d ∈ Finset.Icc 2 2,
          (C_der * B_G * A_N ^ d / (d.factorial : ℝ)) *
            |∫ t, t ^ d ∂(ν p) - ∫ t, t ^ d ∂(ν' p)|) +
        (C_der * B_G * A_N ^ 3 / ((3 : ℕ).factorial : ℝ)) *
          ((∫ t, |t| ^ 3 ∂(ν p)) + (∫ t, |t| ^ 3 ∂(ν' p))) ≤ err_diag)
    (hoff_step : ∀ p : Fin N × Fin N, p.1 ≠ p.2 →
      2 * B_G * p_bad +
        (∑ d ∈ Finset.Icc 2 4,
          (C_der * B_G * A_N ^ d / (d.factorial : ℝ)) *
            |∫ t, t ^ d ∂(ν p) - ∫ t, t ^ d ∂(ν' p)|) +
        (C_der * B_G * A_N ^ 5 / ((5 : ℕ).factorial : ℝ)) *
          ((∫ t, |t| ^ 5 ∂(ν p)) + (∫ t, |t| ^ 5 ∂(ν' p))) ≤ err_off) :
    |∫ x, cutoffObs idx γ G B_Q x ∂(Measure.pi ν) -
      ∫ x, cutoffObs idx γ G B_Q x ∂(Measure.pi ν')| ≤
      (N : ℝ) * err_diag + (N : ℝ) ^ 2 * err_off := by
  refine lindeberg_telescope_le_of_obs hN1 v hv_nn hv_sum hτ hBG hCder hAN
    herr_off_nn hδv_nn hδv_le (continuous_cutoffObs idx γ hG hBQ)
    (abs_cutoffObs_le idx γ hG0 _) (fun x ↦ Good (matrixOfCoords x))
    (fun p {x} hxp hGood ↦ ?_) hloc_prob hsub hsub' hsupp hsupp'
    hmean hmean' hvar hvar' hint2 hint2' hdiag_step hoff_step
  have hfx_eq : (fun s : ℝ ↦ cutoffObs idx γ G B_Q (Function.update x p s)) =
      fun t ↦
        G (WithLp.toLp 2 fun r : Fin k ↦
            (N : ℝ) * ((isHermitian_add_ofReal_smul (isHermitian_matrixOfCoords x)
              (isHermitian_elemMatrix p) t).eigenvalues₀ (idx r) - γ r)) *
          ∏ r : Fin k, eigenvalueQCutoff (matrixOfCoords x + (t : ℂ) • elemMatrix p)
            (isHermitian_add_ofReal_smul (isHermitian_matrixOfCoords x)
              (isHermitian_elemMatrix p) t)
            (idx r) B_Q :=
    funext fun t ↦ cutoffObs_congr_matrix idx γ G B_Q
      (matrixOfCoords_update_of_eq_zero hxp t) _ _
  rw [hfx_eq]
  exact hderiv_all p (isHermitian_matrixOfCoords x) hGood

/-- Coordinate-by-coordinate Lindeberg telescoping bound between two product-measure ensembles
`Measure.pi ν` and `Measure.pi ν'` on `Fin N × Fin N → ℝ`. -/
theorem lindeberg_telescope_le {N k : ℕ} (hN1 : 1 ≤ N) (isReal : Bool)
    {τ B_Q B_G C_der A_N p_bad err_diag err_off δ_v : ℝ}
    (hτ : 0 < τ) (hBQ : 0 < B_Q) (hBG : 0 ≤ B_G) (hCder : 0 ≤ C_der) (hAN : 0 ≤ A_N)
    (herr_off_nn : 0 ≤ err_off)
    (hδv_nn : 0 ≤ δ_v) (hδv_le : δ_v ≤ (4 * (N : ℝ) ^ 2)⁻¹) {K : ℝ≥0}
    (idx : Fin k → Fin (Fintype.card (Fin N))) (γ : Fin k → ℝ)
    {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : Continuous G) (hG0 : ∀ y, |G y| ≤ B_G)
    (Good : Matrix (Fin N) (Fin N) ℂ → Prop)
    (hderiv_all :
      ∀ (p : Fin N × Fin N) {H₀ : Matrix (Fin N) (Fin N) ℂ} (hH₀ : H₀.IsHermitian),
        Good H₀ →
        let f : ℝ → ℝ := fun t ↦
          G (WithLp.toLp 2 fun r : Fin k ↦
              (N : ℝ) * ((isHermitian_add_ofReal_smul hH₀
                (isHermitian_elemMatrix p) t).eigenvalues₀ (idx r) - γ r)) *
            ∏ r : Fin k, eigenvalueQCutoff (H₀ + (t : ℂ) • elemMatrix p)
              (isHermitian_add_ofReal_smul hH₀ (isHermitian_elemMatrix p) t)
              (idx r) B_Q
        ∀ t ∈ Set.Icc (-2 * τ) (2 * τ),
          ContDiffAt ℝ (5 : WithTop ℕ∞) f t ∧
            ∀ d : ℕ, d ≤ 5 →
              |iteratedDeriv d f t| ≤ C_der * B_G * A_N ^ d)
    (hloc_prob : ∀ {μ : Fin N × Fin N → Measure ℝ} [∀ q, IsProbabilityMeasure (μ q)],
      IsSubgaussianWignerMatrix (matrixOfCoords (N := N)) (Measure.pi μ) K 2 →
      (Measure.pi μ).real {x | ¬ Good (matrixOfCoords x)} ≤ p_bad)
    {ν ν' : Fin N × Fin N → Measure ℝ}
    [∀ q, IsProbabilityMeasure (ν q)] [∀ q, IsProbabilityMeasure (ν' q)]
    (hsub : ∀ q, HasSubgaussianMGF (id : ℝ → ℝ) K (ν q))
    (hsub' : ∀ q, HasSubgaussianMGF (id : ℝ → ℝ) K (ν' q))
    (hsupp : ∀ q, ∀ᵐ t ∂(ν q), |t| ≤ 2 * τ) (hsupp' : ∀ q, ∀ᵐ t ∂(ν' q), |t| ≤ 2 * τ)
    (hmean : ∀ q, ∫ t, t ∂(ν q) = 0) (hmean' : ∀ q, ∫ t, t ∂(ν' q) = 0)
    (hvar : ∀ q : Fin N × Fin N, q.1 ≠ q.2 →
      |∫ t, t ^ 2 ∂(ν q) - targetVar isReal N q| ≤ δ_v)
    (hvar' : ∀ q : Fin N × Fin N, q.1 ≠ q.2 →
      |∫ t, t ^ 2 ∂(ν' q) - targetVar isReal N q| ≤ δ_v)
    (hint2 : ∀ q, Integrable (fun t : ℝ ↦ t ^ 2) (ν q))
    (hint2' : ∀ q, Integrable (fun t : ℝ ↦ t ^ 2) (ν' q))
    (hdiag_step : ∀ p : Fin N × Fin N, p.1 = p.2 →
      2 * B_G * p_bad +
        (∑ d ∈ Finset.Icc 2 2,
          (C_der * B_G * A_N ^ d / (d.factorial : ℝ)) *
            |∫ t, t ^ d ∂(ν p) - ∫ t, t ^ d ∂(ν' p)|) +
        (C_der * B_G * A_N ^ 3 / ((3 : ℕ).factorial : ℝ)) *
          ((∫ t, |t| ^ 3 ∂(ν p)) + (∫ t, |t| ^ 3 ∂(ν' p))) ≤ err_diag)
    (hoff_step : ∀ p : Fin N × Fin N, p.1 ≠ p.2 →
      2 * B_G * p_bad +
        (∑ d ∈ Finset.Icc 2 4,
          (C_der * B_G * A_N ^ d / (d.factorial : ℝ)) *
            |∫ t, t ^ d ∂(ν p) - ∫ t, t ^ d ∂(ν' p)|) +
        (C_der * B_G * A_N ^ 5 / ((5 : ℕ).factorial : ℝ)) *
          ((∫ t, |t| ^ 5 ∂(ν p)) + (∫ t, |t| ^ 5 ∂(ν' p))) ≤ err_off) :
    |∫ x, cutoffObs idx γ G B_Q x ∂(Measure.pi ν) -
      ∫ x, cutoffObs idx γ G B_Q x ∂(Measure.pi ν')| ≤
      (N : ℝ) * err_diag + (N : ℝ) ^ 2 * err_off :=
  lindeberg_telescope_le_of_targetVar hN1 (targetVar isReal N) (targetVar_nonneg isReal N)
    (fun _ _ hij ↦ targetVar_add_swap isReal hij) hτ hBQ hBG hCder hAN herr_off_nn hδv_nn hδv_le
    idx γ hG hG0 Good hderiv_all hloc_prob hsub hsub' hsupp hsupp' hmean hmean' hvar hvar'
    hint2 hint2' hdiag_step hoff_step

end

end PaperLib.ProbabilityTheory
