module

public import PaperLib.Probability.MonteCarlo.Multilevel.Allocation

/-!
# Multi-Level Monte Carlo Complexity and Three-Regime Giles Bounds

This module develops geometric mesh scaling, three-regime finite geometric-sum estimates,
bias-driven finest-level selection, Giles's three-regime computational complexity theorem for
Multi-Level Monte Carlo (MLMC) estimators, measure-theoretic probability-space bridges, and
dyadic mesh realizations across all three complexity regimes:

1. Geometric mesh sizes `ProbabilityTheory.mlmcMeshSize` ($h_\ell = h_0 M^{-\ell}$ for $M > 0$
   and $h_0 > 0$) with real-power scaling and monotonicity lemmas.
2. Geometric-sum bounds over $\ell \in \{0, \dots, L\}$ for $\sum_{\ell=0}^L M^{\theta \ell}$ in
   the three regimes $\theta < 0$, $\theta = 0$, and $\theta > 0$
   (`ProbabilityTheory.sum_rpow_mul_le_of_neg`, `ProbabilityTheory.sum_rpow_mul_of_zero`,
   `ProbabilityTheory.sum_rpow_mul_le_of_pos`), together with bias-driven level-selection
   theorems (`ProbabilityTheory.exists_mlmcLevel_bias_lt`,
   `ProbabilityTheory.exists_mlmcLevel_bias_lt_of_le_one`) handling both the $L = 0$ and
   $L \ge 1$ regimes.
3. Giles's three-regime MLMC complexity theorem
   (`ProbabilityTheory.exists_mlmcOptimalSampleCount_complexity`, together with the split regime
   theorems `ProbabilityTheory.exists_mlmcOptimalSampleCount_complexity_of_gamma_lt_beta`,
   `ProbabilityTheory.exists_mlmcOptimalSampleCount_complexity_of_beta_eq_gamma`, and
   `ProbabilityTheory.exists_mlmcOptimalSampleCount_complexity_of_beta_lt_gamma`) with constant
   $c_4 > 0$ independent of $\varepsilon \in (0, e^{-1})$, and the measure-theoretic
   `ProbabilityTheory.randomMLMCEstimator` bridge
   (`ProbabilityTheory.meanSquaredError_randomMLMCEstimator_lt_of_isAcceptableMLMCMSE`,
   `ProbabilityTheory.exists_randomMLMCEstimator_complexity`, and
   `ProbabilityTheory.exists_randomMLMCEstimator_complexity_lt`).
4. Concrete dyadic mesh realizations
   (`ProbabilityTheory.exists_dyadic_mlmcOptimalSampleCount_complexity`,
   `ProbabilityTheory.exists_dyadic_mlmcComplexity_gamma_lt_beta`,
   `ProbabilityTheory.exists_dyadic_mlmcComplexity_beta_eq_gamma`,
   `ProbabilityTheory.exists_dyadic_mlmcComplexity_beta_lt_gamma`) instantiating all three
   asymptotic complexity regimes.

## Main declarations

- `ProbabilityTheory.mlmcMeshSize`, `ProbabilityTheory.mlmcMeshSize_rpow_eq`,
  `ProbabilityTheory.mlmcMeshSize_antitone`, `ProbabilityTheory.mlmcMeshSize_rpow_antitone`,
  `ProbabilityTheory.mlmcMeshSize_rpow_monotone_of_nonpos`
- `ProbabilityTheory.sum_rpow_mul_le_of_neg`, `ProbabilityTheory.sum_rpow_mul_of_zero`,
  `ProbabilityTheory.sum_rpow_mul_le_of_pos`
- `ProbabilityTheory.exists_mlmcLevel_bias_lt`,
  `ProbabilityTheory.exists_mlmcLevel_bias_lt_of_le_one`
- `ProbabilityTheory.exists_mlmcOptimalSampleCount_complexity_of_gamma_lt_beta`,
  `ProbabilityTheory.exists_mlmcOptimalSampleCount_complexity_of_beta_eq_gamma`,
  `ProbabilityTheory.exists_mlmcOptimalSampleCount_complexity_of_beta_lt_gamma`,
  `ProbabilityTheory.exists_mlmcOptimalSampleCount_complexity`
- `ProbabilityTheory.meanSquaredError_randomMLMCEstimator_lt_of_isAcceptableMLMCMSE`,
  `ProbabilityTheory.exists_randomMLMCEstimator_complexity`,
  `ProbabilityTheory.exists_randomMLMCEstimator_complexity_lt`
- `ProbabilityTheory.exists_dyadic_mlmcOptimalSampleCount_complexity`,
  `ProbabilityTheory.exists_dyadic_mlmcComplexity_gamma_lt_beta`,
  `ProbabilityTheory.exists_dyadic_mlmcComplexity_beta_eq_gamma`,
  `ProbabilityTheory.exists_dyadic_mlmcComplexity_beta_lt_gamma`
-/

public section

namespace ProbabilityTheory

open Finset

section GeometricMeshAndRpow

/-- Geometric mesh step size $h_\ell(h_0, M) = h_0 M^{-\ell}$ at refinement level
$\ell \in \mathbb{N}$ for base step size $h_0 \in \mathbb{R}$ and refinement factor
$M \in \mathbb{R}$. -/
noncomputable def mlmcMeshSize (h₀ M : ℝ) (l : ℕ) : ℝ :=
  h₀ * M⁻¹ ^ l

/-- Definitional expansion of `ProbabilityTheory.mlmcMeshSize`. -/
lemma mlmcMeshSize_def (h₀ M : ℝ) (l : ℕ) :
    mlmcMeshSize h₀ M l = h₀ * M⁻¹ ^ l := by rfl

/-- Definitional evaluation formula for `ProbabilityTheory.mlmcMeshSize`. -/
lemma mlmcMeshSize_apply (h₀ M : ℝ) (l : ℕ) :
    mlmcMeshSize h₀ M l = h₀ * M⁻¹ ^ l := by rfl

/-- At base level $\ell = 0$, `ProbabilityTheory.mlmcMeshSize` equals $h_0$. -/
@[simp]
lemma mlmcMeshSize_zero (h₀ M : ℝ) : mlmcMeshSize h₀ M 0 = h₀ := by
  simp [mlmcMeshSize_apply]

/-- Adjacent-level recurrence $h_{\ell + 1}(h_0, M) = h_\ell(h_0, M) M^{-1}$. -/
@[simp]
lemma mlmcMeshSize_succ (h₀ M : ℝ) (l : ℕ) :
    mlmcMeshSize h₀ M (l + 1) = mlmcMeshSize h₀ M l * M⁻¹ := by
  simp [mlmcMeshSize_apply, pow_succ, mul_assoc]

/-- Strict positivity of `ProbabilityTheory.mlmcMeshSize` for $h_0 > 0$ and $M > 0$. -/
lemma mlmcMeshSize_pos {h₀ M : ℝ} (hh₀ : 0 < h₀) (hM : 0 < M) (l : ℕ) :
    0 < mlmcMeshSize h₀ M l := by
  rw [mlmcMeshSize_apply]
  exact mul_pos hh₀ (pow_pos (inv_pos.mpr hM) l)

/-- Base-step upper bound $h_\ell(h_0, M) \le h_0$ for $h_0 \ge 0$ and $M \ge 1$. -/
lemma mlmcMeshSize_le_base {h₀ M : ℝ} (hh₀ : 0 ≤ h₀) (hM : 1 ≤ M) (l : ℕ) :
    mlmcMeshSize h₀ M l ≤ h₀ := by
  rw [mlmcMeshSize_apply]
  exact mul_le_of_le_one_right hh₀
    (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hM)) (inv_le_one_of_one_le₀ hM))

/-- Antitonicity of `ProbabilityTheory.mlmcMeshSize` in the level $\ell$ for $h_0 \ge 0$ and
$M \ge 1$. -/
lemma mlmcMeshSize_antitone {h₀ M : ℝ} (hh₀ : 0 ≤ h₀) (hM : 1 ≤ M) :
    Antitone (mlmcMeshSize h₀ M) := by
  intro a b hab
  simp only [mlmcMeshSize_apply]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (inv_nonneg.mpr (zero_le_one.trans hM)) (inv_le_one_of_one_le₀ hM) hab) hh₀

private lemma inv_pow_rpow_eq {M : ℝ} (hM : 0 < M) (θ : ℝ) (l : ℕ) :
    (M⁻¹ ^ l) ^ θ = M ^ (-θ * (l : ℝ)) := by
  have hM0 : 0 ≤ M := hM.le
  have h1 : M⁻¹ ^ l = M ^ (-(l : ℝ)) := by
    calc M⁻¹ ^ l
        = (M ^ (-1 : ℝ)) ^ (l : ℝ) := by rw [Real.rpow_neg_one, Real.rpow_natCast]
      _ = M ^ ((-1 : ℝ) * (l : ℝ)) := (Real.rpow_mul hM0 (-1) (l : ℝ)).symm
      _ = M ^ (-(l : ℝ)) := by ring_nf
  rw [h1, ← Real.rpow_mul hM0]; congr 1; ring

/-- Real-power factorization of `ProbabilityTheory.mlmcMeshSize`: for $h_0 \ge 0$ and $M > 0$,
$(h_0 M^{-\ell})^\theta = h_0^\theta M^{-\theta \ell}$. -/
lemma mlmcMeshSize_rpow_eq {h₀ M : ℝ} (hh₀ : 0 ≤ h₀) (hM : 0 < M) (θ : ℝ) (l : ℕ) :
    (mlmcMeshSize h₀ M l) ^ θ = h₀ ^ θ * M ^ (-θ * (l : ℝ)) := by
  rw [mlmcMeshSize_apply, Real.mul_rpow hh₀ (pow_nonneg (inv_nonneg.mpr hM.le) l),
    inv_pow_rpow_eq hM]

/-- For $h_0 > 0$, $M \ge 1$, and $\theta \ge 0$, the powered mesh size
$\ell \mapsto (h_0 M^{-\ell})^\theta$ is antitone. -/
lemma mlmcMeshSize_rpow_antitone {h₀ M : ℝ} (hh₀ : 0 < h₀) (hM : 1 ≤ M) {θ : ℝ} (hθ : 0 ≤ θ) :
    Antitone (fun l ↦ (mlmcMeshSize h₀ M l) ^ θ) := by
  intro a b hab
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  exact Real.rpow_le_rpow (mlmcMeshSize_pos hh₀ hM0 b).le
    (mlmcMeshSize_antitone hh₀.le hM hab) hθ

/-- For $h_0 > 0$, $M \ge 1$, and $\theta \le 0$, the powered mesh size
$\ell \mapsto (h_0 M^{-\ell})^\theta$ is monotone increasing in $\ell$. -/
lemma mlmcMeshSize_rpow_monotone_of_nonpos {h₀ M : ℝ} (hh₀ : 0 < h₀) (hM : 1 ≤ M)
    {θ : ℝ} (hθ : θ ≤ 0) :
    Monotone (fun l ↦ (mlmcMeshSize h₀ M l) ^ θ) := by
  intro a b hab
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  exact Real.rpow_le_rpow_of_nonpos (mlmcMeshSize_pos hh₀ hM0 b)
    (mlmcMeshSize_antitone hh₀.le hM hab) hθ

end GeometricMeshAndRpow

section GeometricSumsAndLevelSelection

private lemma rpow_mul_natCast_eq {M : ℝ} (hM : 0 ≤ M) (θ : ℝ) (l : ℕ) :
    M ^ (θ * (l : ℝ)) = (M ^ θ) ^ l := by
  rw [Real.rpow_mul hM, Real.rpow_natCast]

/-- Geometric sum upper bound in the decaying regime $\theta < 0$: for $M > 1$,
$\sum_{\ell=0}^L M^{\theta \ell} \le \frac{1}{1 - M^\theta}$. -/
theorem sum_rpow_mul_le_of_neg {M : ℝ} (hM : 1 < M) {θ : ℝ} (hθ : θ < 0) (L : ℕ) :
    ∑ l ∈ range (L + 1), M ^ (θ * (l : ℝ)) ≤ 1 / (1 - M ^ θ) := by
  have hM0 : 0 ≤ M := (zero_lt_one.trans hM).le
  have hr_pos : 0 < M ^ θ := Real.rpow_pos_of_pos (zero_lt_one.trans hM) θ
  have hr_lt : M ^ θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hM hθ
  have h_sum : ∑ l ∈ range (L + 1), M ^ (θ * (l : ℝ)) =
      ∑ l ∈ range (L + 1), (M ^ θ) ^ l :=
    sum_congr rfl fun l _ ↦ rpow_mul_natCast_eq hM0 θ l
  rw [h_sum, geom_sum_eq hr_lt.ne (L + 1)]
  have h_eq : ((M ^ θ) ^ (L + 1) - 1) / (M ^ θ - 1) =
      (1 - (M ^ θ) ^ (L + 1)) / (1 - M ^ θ) := by
    have h1 : 1 - M ^ θ ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
    have h2 : M ^ θ - 1 ≠ 0 := sub_ne_zero.mpr hr_lt.ne
    field_simp [h1, h2]; ring
  rw [h_eq]
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hr_lt).le
  linarith [pow_pos hr_pos (L + 1)]

/-- Geometric sum evaluation in the balanced regime $\theta = 0$:
$\sum_{\ell=0}^L M^{0 \cdot \ell} = L + 1$. -/
theorem sum_rpow_mul_of_zero (M : ℝ) (L : ℕ) :
    ∑ l ∈ range (L + 1), M ^ ((0 : ℝ) * (l : ℝ)) = (L + 1 : ℝ) := by
  simp

/-- Geometric sum upper bound in the growing regime $\theta > 0$: for $M > 1$,
$\sum_{\ell=0}^L M^{\theta \ell} \le \frac{M^{\theta L}}{1 - M^{-\theta}}$. -/
theorem sum_rpow_mul_le_of_pos {M : ℝ} (hM : 1 < M) {θ : ℝ} (hθ : 0 < θ) (L : ℕ) :
    ∑ l ∈ range (L + 1), M ^ (θ * (l : ℝ)) ≤ M ^ (θ * (L : ℝ)) / (1 - M ^ (-θ)) := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hr_pos : 0 < M ^ θ := Real.rpow_pos_of_pos hM0 θ
  have hr_gt : 1 < M ^ θ := Real.one_lt_rpow hM hθ
  have h_sum : ∑ l ∈ range (L + 1), M ^ (θ * (l : ℝ)) = ∑ l ∈ range (L + 1), (M ^ θ) ^ l :=
    sum_congr rfl fun l _ ↦ rpow_mul_natCast_eq hM0.le θ l
  rw [h_sum, geom_sum_eq hr_gt.ne' (L + 1), rpow_mul_natCast_eq hM0.le θ L,
    Real.rpow_neg hM0.le]
  have h_den_pos : 0 < 1 - (M ^ θ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr_gt)
  have h_sub_pos : 0 < M ^ θ - 1 := sub_pos.mpr hr_gt
  have h_step := div_le_div_of_nonneg_right (sub_one_lt ((M ^ θ) ^ (L + 1))).le h_sub_pos.le
  refine h_step.trans_eq ?_
  rw [pow_succ]
  field_simp [hr_pos.ne', h_sub_pos.ne', h_den_pos.ne']

private lemma mlmcLevel_prev_rpow_le {c₁ α h₀ M ε : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hε : 0 < ε) {k : ℕ}
    (hk : ε / Real.sqrt 2 ≤ c₁ * (h₀ * M⁻¹ ^ k) ^ α) :
    M ^ (α * (k : ℝ)) ≤ Real.sqrt 2 * c₁ * h₀ ^ α / ε := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hsqrt2 : 0 < Real.sqrt 2 := by positivity
  have h_eq : (h₀ * M⁻¹ ^ k) ^ α = h₀ ^ α * (M ^ (α * (k : ℝ)))⁻¹ := by
    rw [← mlmcMeshSize_apply, mlmcMeshSize_rpow_eq hh₀.le hM0 α k, neg_mul, Real.rpow_neg hM0.le]
  rw [h_eq] at hk
  have hMak_pos : 0 < M ^ (α * (k : ℝ)) := Real.rpow_pos_of_pos hM0 _
  have h1 := (div_le_iff₀ hsqrt2).mp hk
  have h2 : M ^ (α * (k : ℝ)) * ε ≤ Real.sqrt 2 * c₁ * h₀ ^ α := by
    refine (mul_le_mul_of_nonneg_left h1 hMak_pos.le).trans_eq ?_
    field_simp [hMak_pos.ne']
  exact (le_div_iff₀ hε).mpr h2

/-- Bias-driven level selection for any tolerance $\varepsilon > 0$: given $c_1, \alpha, h_0 > 0$
and $M > 1$, there exists a finest level $L \in \mathbb{N}$ such that
$c_1 (h_0 M^{-L})^\alpha < \varepsilon / \sqrt{2}$,
$\bigl(c_1 (h_0 M^{-L})^\alpha\bigr)^2 < \varepsilon^2 / 2$, either $L = 0$ (when
$c_1 h_0^\alpha < \varepsilon / \sqrt{2}$) or $L \ge 1$ with
$\varepsilon / \sqrt{2} \le c_1 (h_0 M^{-(L-1)})^\alpha$, and tight bounds hold for both
$M^{\gamma L}$ (uniformly in $\gamma > 0$) and $L + 1$. -/
theorem exists_mlmcLevel_bias_lt {c₁ α h₀ M ε : ℝ}
    (hc₁ : 0 < c₁) (hα : 0 < α) (hh₀ : 0 < h₀) (hM : 1 < M) (hε : 0 < ε) :
    ∃ L : ℕ,
      c₁ * (h₀ * M⁻¹ ^ L) ^ α < ε / Real.sqrt 2 ∧
      (c₁ * (h₀ * M⁻¹ ^ L) ^ α) ^ 2 < ε ^ 2 / 2 ∧
      ((L = 0 ∧ c₁ * h₀ ^ α < ε / Real.sqrt 2) ∨
        (1 ≤ L ∧ ε / Real.sqrt 2 ≤ c₁ * (h₀ * M⁻¹ ^ (L - 1)) ^ α)) ∧
      (∀ {γ : ℝ}, 0 < γ →
        M ^ (γ * (L : ℝ)) ≤
          max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α) * ε ^ (-(γ / α)))) ∧
      (L + 1 : ℝ) ≤
        max 1 (Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) / (α * Real.log M) + 2) +
          max 0 (-Real.log ε / (α * Real.log M)) := by
  classical
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hMa_gt : 1 < M ^ α := Real.one_lt_rpow hM hα
  have hsqrt2 : 0 < Real.sqrt 2 := by positivity
  have h_ex : ∃ l : ℕ, c₁ * (h₀ * M⁻¹ ^ l) ^ α < ε / Real.sqrt 2 := by
    obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (Real.sqrt 2 * c₁ * h₀ ^ α / ε) hMa_gt
    refine ⟨l, ?_⟩
    have hpow_pos : 0 < (M ^ α) ^ l := pow_pos (zero_lt_one.trans hMa_gt) l
    have hl' : Real.sqrt 2 * c₁ * h₀ ^ α < (M ^ α) ^ l * ε := (div_lt_iff₀ hε).mp hl
    have h_eq : (h₀ * M⁻¹ ^ l) ^ α = h₀ ^ α / (M ^ α) ^ l := by
      rw [← mlmcMeshSize_apply, mlmcMeshSize_rpow_eq hh₀.le hM0 α l]
      have h_neg : -α * (l : ℝ) = -(α * (l : ℝ)) := by ring
      rw [h_neg, Real.rpow_neg hM0.le, rpow_mul_natCast_eq hM0.le α l, div_eq_mul_inv]
    rw [h_eq]
    have h_mul : c₁ * (h₀ ^ α / (M ^ α) ^ l) * Real.sqrt 2 < ε := by
      calc c₁ * (h₀ ^ α / (M ^ α) ^ l) * Real.sqrt 2
          = (Real.sqrt 2 * c₁ * h₀ ^ α) / (M ^ α) ^ l := by ring
        _ < ((M ^ α) ^ l * ε) / (M ^ α) ^ l := div_lt_div_of_pos_right hl' hpow_pos
        _ = ε := mul_div_cancel_left₀ ε hpow_pos.ne'
    exact (lt_div_iff₀ hsqrt2).mpr h_mul
  let L : ℕ := Nat.find h_ex
  have hL_spec : c₁ * (h₀ * M⁻¹ ^ L) ^ α < ε / Real.sqrt 2 := Nat.find_spec h_ex
  have hL_sq : (c₁ * (h₀ * M⁻¹ ^ L) ^ α) ^ 2 < ε ^ 2 / 2 := by
    have h_lhs_nonneg : 0 ≤ c₁ * (h₀ * M⁻¹ ^ L) ^ α := by
      have h_mesh_pos : 0 < h₀ * M⁻¹ ^ L := by
        rw [← mlmcMeshSize_apply]
        exact mlmcMeshSize_pos hh₀ hM0 L
      positivity
    have h_sq_lt : (c₁ * (h₀ * M⁻¹ ^ L) ^ α) ^ 2 < (ε / Real.sqrt 2) ^ 2 :=
      pow_lt_pow_left₀ hL_spec h_lhs_nonneg (by decide : 2 ≠ 0)
    have h_rhs : (ε / Real.sqrt 2) ^ 2 = ε ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    rwa [h_rhs] at h_sq_lt
  have h_prev_case :
      (L = 0 ∧ c₁ * h₀ ^ α < ε / Real.sqrt 2) ∨
        (1 ≤ L ∧ ε / Real.sqrt 2 ≤ c₁ * (h₀ * M⁻¹ ^ (L - 1)) ^ α) := by
    rcases eq_or_ne L 0 with hL0 | hL0
    · refine Or.inl ⟨hL0, ?_⟩
      rw [hL0, pow_zero, mul_one] at hL_spec
      exact hL_spec
    · have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
      exact Or.inr ⟨hL1, le_of_not_gt (Nat.find_min h_ex (Nat.sub_lt hL1 zero_lt_one))⟩
  have h_pow_prev : 1 ≤ L → M ^ (α * ((L - 1 : ℕ) : ℝ)) ≤ Real.sqrt 2 * c₁ * h₀ ^ α / ε :=
    fun hL1 ↦ mlmcLevel_prev_rpow_le hh₀ hM hε
      (le_of_not_gt (Nat.find_min h_ex (Nat.sub_lt hL1 zero_lt_one)))
  refine ⟨L, hL_spec, hL_sq, h_prev_case, ?_, ?_⟩
  · intro γ hγ
    rcases eq_or_ne L 0 with hL0 | hL0
    · simp [hL0]
    · have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
      have hMak_pos : 0 < M ^ (α * ((L - 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hM0 _
      have h_rpow_le := Real.rpow_le_rpow hMak_pos.le (h_pow_prev hL1) (div_pos hγ hα).le
      have h_lhs_eq : (M ^ (α * ((L - 1 : ℕ) : ℝ))) ^ (γ / α) =
          M ^ (γ * ((L - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul hM0.le]; congr 1; field_simp [hα.ne']
      have h_rhs_eq : (Real.sqrt 2 * c₁ * h₀ ^ α / ε) ^ (γ / α) =
          (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α) * ε ^ (-(γ / α)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hε.le),
          Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
      rw [h_lhs_eq, h_rhs_eq] at h_rpow_le
      have hL_cast : (L : ℝ) = 1 + ((L - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show L = 1 + (L - 1) by omega)
      have h_split : M ^ (γ * (L : ℝ)) = M ^ γ * M ^ (γ * ((L - 1 : ℕ) : ℝ)) := by
        rw [hL_cast, mul_add, mul_one, Real.rpow_add hM0]
      have h_bound : M ^ (γ * (L : ℝ)) ≤
          M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α) * ε ^ (-(γ / α)) := by
        rw [h_split, mul_assoc]
        exact mul_le_mul_of_nonneg_left h_rpow_le (Real.rpow_pos_of_pos hM0 γ).le
      exact h_bound.trans (le_max_right _ _)
  · rcases eq_or_ne L 0 with hL0 | hL0
    · simp only [hL0, CharP.cast_eq_zero, zero_add]
      exact (le_max_left _ _).trans (le_add_of_nonneg_right (le_max_left _ _))
    · have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL0
      have hMak_pos : 0 < M ^ (α * ((L - 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hM0 _
      have h_num_pos : 0 < Real.sqrt 2 * c₁ * h₀ ^ α := by positivity
      have h_log_le := Real.log_le_log hMak_pos (h_pow_prev hL1)
      rw [Real.log_rpow hM0, Real.log_div h_num_pos.ne' hε.ne'] at h_log_le
      have hden_pos : 0 < α * Real.log M := mul_pos hα (Real.log_pos hM)
      have h1 : ((L - 1 : ℕ) : ℝ) * (α * Real.log M) ≤
          Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) - Real.log ε := by linarith
      have hk_le : ((L - 1 : ℕ) : ℝ) ≤
          Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) / (α * Real.log M) +
            (-Real.log ε / (α * Real.log M)) := by
        refine ((le_div_iff₀ hden_pos).mpr h1).trans_eq ?_; ring
      have hL_cast : (L + 1 : ℝ) = ((L - 1 : ℕ) : ℝ) + 2 := by
        exact_mod_cast (show L + 1 = (L - 1) + 2 by omega)
      rw [hL_cast]
      have h_add : ((L - 1 : ℕ) : ℝ) + 2 ≤
          (Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) / (α * Real.log M) + 2) +
            (-Real.log ε / (α * Real.log M)) := by linarith
      exact h_add.trans (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Bias-driven level selection when $\varepsilon \in (0, 1]$: produces $L \in \mathbb{N}$
with $c_1 (h_0 M^{-L})^\alpha < \varepsilon / \sqrt{2}$,
$\bigl(c_1 (h_0 M^{-L})^\alpha\bigr)^2 < \varepsilon^2 / 2$, a uniform factor bound
$M^{\gamma L} \le C_\gamma \varepsilon^{-\gamma / \alpha}$ for every $\gamma > 0$, and a
logarithmic level bound $L + 1 \le C_{\log}(-\log \varepsilon)$ whenever
$\varepsilon < e^{-1}$. -/
theorem exists_mlmcLevel_bias_lt_of_le_one {c₁ α h₀ M ε : ℝ}
    (hc₁ : 0 < c₁) (hα : 0 < α) (hh₀ : 0 < h₀) (hM : 1 < M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ L : ℕ,
      c₁ * (h₀ * M⁻¹ ^ L) ^ α < ε / Real.sqrt 2 ∧
      (c₁ * (h₀ * M⁻¹ ^ L) ^ α) ^ 2 < ε ^ 2 / 2 ∧
      (∀ {γ : ℝ}, 0 < γ →
        M ^ (γ * (L : ℝ)) ≤
          max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) * ε ^ (-(γ / α))) ∧
      (ε < Real.exp (-1) →
        (L + 1 : ℝ) ≤
          (max 1 (Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) / (α * Real.log M) + 2) +
            1 / (α * Real.log M)) * (-Real.log ε)) := by
  obtain ⟨L, hL_bias, hL_sq, _, hL_rpow, hL_lin⟩ :=
    exists_mlmcLevel_bias_lt hc₁ hα hh₀ hM hε0
  refine ⟨L, hL_bias, hL_sq, ?_, ?_⟩
  · intro γ hγ
    have h_base : 1 ≤ ε ^ (-(γ / α)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 (neg_nonpos.mpr (div_pos hγ hα).le)
    have h_max_ge : 1 ≤ max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) := le_max_left _ _
    refine (hL_rpow hγ).trans (max_le ?_ ?_)
    · have hmul := mul_le_mul h_max_ge h_base zero_le_one (zero_le_one.trans h_max_ge)
      rwa [one_mul] at hmul
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hε0 _).le
  · intro hε_exp
    have h_neg_log_gt : 1 < -Real.log ε := by
      have h_log_lt : Real.log ε < -1 := (Real.log_lt_iff_lt_exp hε0).mpr hε_exp
      linarith
    have hden_pos : 0 < α * Real.log M := mul_pos hα (Real.log_pos hM)
    have h_max0_eq : max 0 (-Real.log ε / (α * Real.log M)) =
        (1 / (α * Real.log M)) * (-Real.log ε) := by
      rw [max_eq_right (div_nonneg (by linarith) hden_pos.le)]; ring
    have h_const_nn :
        0 ≤ max 1 (Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) / (α * Real.log M) + 2) :=
      zero_le_one.trans (le_max_left _ _)
    have h_mul1 := le_mul_of_one_le_right h_const_nn h_neg_log_gt.le
    calc (L + 1 : ℝ)
      _ ≤ max 1 (Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) / (α * Real.log M) + 2) +
            max 0 (-Real.log ε / (α * Real.log M)) := hL_lin
      _ ≤ max 1 (Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) / (α * Real.log M) + 2) * (-Real.log ε) +
            (1 / (α * Real.log M)) * (-Real.log ε) := by
          rw [h_max0_eq]; exact add_le_add h_mul1 le_rfl
      _ = (max 1 (Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) / (α * Real.log M) + 2) +
            1 / (α * Real.log M)) * (-Real.log ε) := by ring

end GeometricSumsAndLevelSelection

section GilesThreeRegimeComplexity

private lemma sum_cost_le_rpow_neg_div {h₀ M c₁ c₃ α γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₃ : 0 < c₃) (hγ : 0 < γ)
    {C : ℕ → ℝ} (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ))
    {L : ℕ} {ε : ℝ}
    (hL_rpow : M ^ (γ * (L : ℝ)) ≤
      max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) * ε ^ (-(γ / α))) :
    ∑ l ∈ range (L + 1), C l ≤
      (c₃ * h₀ ^ (-γ) * max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) /
        (1 - M ^ (-γ))) * ε ^ (-(γ / α)) := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have h_term : ∀ l ∈ range (L + 1), C l ≤ (c₃ * h₀ ^ (-γ)) * M ^ (γ * (l : ℝ)) := by
    intro l _
    have h_eq : (h₀ * M⁻¹ ^ l) ^ (-γ) = h₀ ^ (-γ) * M ^ (γ * (l : ℝ)) := by
      rw [← mlmcMeshSize_apply, mlmcMeshSize_rpow_eq hh₀.le hM0 (-γ) l, neg_neg]
    calc C l
      _ ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ) := (hC l).2
      _ = (c₃ * h₀ ^ (-γ)) * M ^ (γ * (l : ℝ)) := by rw [h_eq]; ring
  have h_sum_le : ∑ l ∈ range (L + 1), C l ≤
      (c₃ * h₀ ^ (-γ)) * ∑ l ∈ range (L + 1), M ^ (γ * (l : ℝ)) := by
    rw [mul_sum]; exact sum_le_sum h_term
  have h_den_pos : 0 < 1 - M ^ (-γ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hM (by linarith))
  have h_const_nonneg : 0 ≤ c₃ * h₀ ^ (-γ) := mul_nonneg hc₃.le (Real.rpow_pos_of_pos hh₀ _).le
  have h_comb := mul_le_mul_of_nonneg_left (sum_rpow_mul_le_of_pos hM hγ L) h_const_nonneg
  have h_mul := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hL_rpow h_den_pos.le) h_const_nonneg
  refine (h_sum_le.trans (h_comb.trans h_mul)).trans_eq (by ring)

private lemma sum_sqrt_mul_sq_le {h₀ M c₂ c₃ β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    {V C : ℕ → ℝ}
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ))
    (L : ℕ) :
    (∑ l ∈ range (L + 1), Real.sqrt (V l * C l)) ^ 2 ≤
      (c₂ * c₃ * h₀ ^ (β - γ)) *
        (∑ l ∈ range (L + 1), M ^ (((γ - β) / 2) * (l : ℝ))) ^ 2 := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have h_coeff_nonneg : 0 ≤ c₂ * c₃ * h₀ ^ (β - γ) := by positivity
  have h_term : ∀ l ∈ range (L + 1),
      Real.sqrt (V l * C l) ≤
        Real.sqrt (c₂ * c₃ * h₀ ^ (β - γ)) * M ^ (((γ - β) / 2) * (l : ℝ)) := by
    intro l _
    have h_mesh_pos : 0 < h₀ * M⁻¹ ^ l := by
      rw [← mlmcMeshSize_apply]; exact mlmcMeshSize_pos hh₀ hM0 l
    have h_prod : V l * C l ≤ (c₂ * c₃ * h₀ ^ (β - γ)) * M ^ ((γ - β) * (l : ℝ)) := by
      calc V l * C l
        _ ≤ (c₂ * (h₀ * M⁻¹ ^ l) ^ β) * (c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :=
            mul_le_mul (hV l).2 (hC l).2 (hC l).1.le (by positivity)
        _ = (c₂ * c₃) * ((h₀ * M⁻¹ ^ l) ^ β * (h₀ * M⁻¹ ^ l) ^ (-γ)) := by ring
        _ = (c₂ * c₃) * (h₀ * M⁻¹ ^ l) ^ (β - γ) := by
            rw [← Real.rpow_add h_mesh_pos, ← sub_eq_add_neg]
        _ = (c₂ * c₃) * (h₀ ^ (β - γ) * M ^ (-(β - γ) * (l : ℝ))) := by
            rw [← mlmcMeshSize_apply, mlmcMeshSize_rpow_eq hh₀.le hM0 (β - γ) l]
        _ = (c₂ * c₃ * h₀ ^ (β - γ)) * M ^ ((γ - β) * (l : ℝ)) := by
            have h_exp : -(β - γ) * (l : ℝ) = (γ - β) * (l : ℝ) := by ring
            rw [h_exp]; ring
    have h_sqrt_rpow : Real.sqrt (M ^ ((γ - β) * (l : ℝ))) = M ^ (((γ - β) / 2) * (l : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM0.le]; congr 1; ring
    calc Real.sqrt (V l * C l)
      _ ≤ Real.sqrt ((c₂ * c₃ * h₀ ^ (β - γ)) * M ^ ((γ - β) * (l : ℝ))) :=
          Real.sqrt_le_sqrt h_prod
      _ = Real.sqrt (c₂ * c₃ * h₀ ^ (β - γ)) * M ^ (((γ - β) / 2) * (l : ℝ)) := by
          rw [Real.sqrt_mul h_coeff_nonneg _, h_sqrt_rpow]
  have h_sum_le : ∑ l ∈ range (L + 1), Real.sqrt (V l * C l) ≤
      Real.sqrt (c₂ * c₃ * h₀ ^ (β - γ)) *
        ∑ l ∈ range (L + 1), M ^ (((γ - β) / 2) * (l : ℝ)) := by
    rw [mul_sum]; exact sum_le_sum h_term
  have h_sq_le := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) h_sum_le 2
  refine h_sq_le.trans_eq (by rw [mul_pow, Real.sq_sqrt h_coeff_nonneg])

private lemma two_div_sq_eq (ε : ℝ) (hε : 0 < ε) : 2 / ε ^ 2 = 2 * ε ^ (-2 : ℝ) := by
  rw [Real.rpow_neg hε.le, Real.rpow_two, div_eq_mul_inv]

private lemma mlmcLevel_bias_and_acc
    {h₀ M c₁ α : ℝ} (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hα : 0 < α)
    {B V C : ℕ → ℝ} (hB : ∀ l, |B l| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l) (hC : ∀ l, 0 < C l)
    {ε : ℝ} (hε0 : 0 < ε) (hε_exp : ε < Real.exp (-1)) :
    ∃ L : ℕ,
      (B L) ^ 2 < ε ^ 2 / 2 ∧
      IsAcceptableMLMCMSE (L + 1) (mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C) V (B L) (ε ^ 2) ∧
      (∀ {γ : ℝ}, 0 < γ →
        M ^ (γ * (L : ℝ)) ≤
          max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) * ε ^ (-(γ / α))) ∧
      (L + 1 : ℝ) ≤
        (max 1 (Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) / (α * Real.log M) + 2) +
          1 / (α * Real.log M)) * (-Real.log ε) := by
  have hε1 : ε ≤ 1 := (hε_exp.trans (Real.exp_lt_one_iff.mpr (by norm_num))).le
  obtain ⟨L, _, hL_sq, hL_rpow, hL_log⟩ :=
    exists_mlmcLevel_bias_lt_of_le_one hc₁ hα hh₀ hM hε0 hε1
  have h_bias_sq : (B L) ^ 2 < ε ^ 2 / 2 :=
    (sq_abs (B L)) ▸ (pow_le_pow_left₀ (abs_nonneg _) (hB L) 2).trans_lt hL_sq
  have h_acc := isAcceptableMLMCMSE_mlmcOptimalSampleCount_of_bias_sq_lt (Nat.succ_pos L)
    (sq_pos_of_pos hε0) (fun l _ ↦ hV l) (fun l _ ↦ hC l) h_bias_sq
  exact ⟨L, h_bias_sq, h_acc, hL_rpow, hL_log hε_exp⟩

private lemma mlmcTotalCost_combine
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hγ : 0 < γ)
    {V C : ℕ → ℝ}
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ))
    {L : ℕ} {ε T K₁ : ℝ}
    (hL_rpow : M ^ (γ * (L : ℝ)) ≤
      max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) * ε ^ (-(γ / α)))
    (h_term1_bound : (2 / ε ^ 2) * ((c₂ * c₃ * h₀ ^ (β - γ)) *
      (∑ l ∈ range (L + 1), M ^ (((γ - β) / 2) * (l : ℝ))) ^ 2) ≤ K₁ * T)
    (h_rpow_le : ε ^ (-(γ / α)) ≤ T) :
    mlmcTotalCost (L + 1) (fun l ↦ (mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C l : ℝ)) C ≤
      (K₁ + c₃ * h₀ ^ (-γ) * max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) /
        (1 - M ^ (-γ))) * T := by
  have h_cost_raw := mlmcTotalCost_mlmcOptimalSampleCount_le (sq_nonneg ε)
    (fun l _ ↦ (hV l).1.le) (fun l _ ↦ (hC l).1.le) (L := L + 1) (V := V) (C := C)
  have h_term1 := (mul_le_mul_of_nonneg_left (sum_sqrt_mul_sq_le hh₀ hM hc₂ hc₃ hV hC L)
    (by positivity : 0 ≤ 2 / ε ^ 2)).trans h_term1_bound
  have h_den2_pos : 0 < 1 - M ^ (-γ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hM (by linarith))
  have hK₂_nonneg : 0 ≤ c₃ * h₀ ^ (-γ) * max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) /
      (1 - M ^ (-γ)) := by
    have hmax_pos : 0 < max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have h_term2 := (sum_cost_le_rpow_neg_div hh₀ hM hc₃ hγ hC hL_rpow).trans
    (mul_le_mul_of_nonneg_left h_rpow_le hK₂_nonneg)
  calc mlmcTotalCost (L + 1) (fun l ↦ (mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C l : ℝ)) C
    _ ≤ (2 / ε ^ 2) * (∑ l ∈ range (L + 1), Real.sqrt (V l * C l)) ^ 2 +
          ∑ l ∈ range (L + 1), C l := h_cost_raw
    _ ≤ K₁ * T + (c₃ * h₀ ^ (-γ) * max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) /
          (1 - M ^ (-γ))) * T := add_le_add h_term1 h_term2
    _ = (K₁ + c₃ * h₀ ^ (-γ) * max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) /
          (1 - M ^ (-γ))) * T := by ring

private lemma cost_tail_const_pos {h₀ M c₁ c₃ α γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₃ : 0 < c₃) (hγ : 0 < γ) :
    0 < c₃ * h₀ ^ (-γ) * max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) /
      (1 - M ^ (-γ)) := by
  have h_den_pos : 0 < 1 - M ^ (-γ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hM (by linarith))
  have h_max_pos : 0 < max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

private lemma exists_mlmcComplexity_gamma_lt_beta
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hγ : 0 < γ) (hγβ : γ < β) (hγ_le : γ ≤ 2 * α)
    {B V C : ℕ → ℝ}
    (hB : ∀ l, |B l| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        (B L) ^ 2 < ε ^ 2 / 2 ∧
          IsAcceptableMLMCMSE (L + 1) N V (B L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤ c₄ * ε ^ (-2 : ℝ) := by
  have hθ : (γ - β) / 2 < 0 := by linarith
  have h_den1_pos : 0 < 1 - M ^ ((γ - β) / 2) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hM hθ)
  let K₁ : ℝ := 2 * (c₂ * c₃ * h₀ ^ (β - γ)) / (1 - M ^ ((γ - β) / 2)) ^ 2
  let K₂ : ℝ := c₃ * h₀ ^ (-γ) * max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) /
    (1 - M ^ (-γ))
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := cost_tail_const_pos hh₀ hM hc₃ hγ
  refine ⟨K₁ + K₂, add_pos hK₁_pos hK₂_pos, fun ε hε0 hε_exp ↦ ?_⟩
  have hε1 : ε ≤ 1 := (hε_exp.trans (Real.exp_lt_one_iff.mpr (by norm_num))).le
  obtain ⟨L, h_bias_sq, h_acc, hL_rpow, _⟩ :=
    mlmcLevel_bias_and_acc hh₀ hM hc₁ hα hB (fun l ↦ (hV l).1) (fun l ↦ (hC l).1) hε0 hε_exp
  have h_sum_nonneg : 0 ≤ ∑ l ∈ range (L + 1), M ^ (((γ - β) / 2) * (l : ℝ)) :=
    sum_nonneg fun _ _ ↦ (Real.rpow_pos_of_pos (zero_lt_one.trans hM) _).le
  have h_geom_sq : (∑ l ∈ range (L + 1), M ^ (((γ - β) / 2) * (l : ℝ))) ^ 2 ≤
      1 / (1 - M ^ ((γ - β) / 2)) ^ 2 := by
    have h_sq := pow_le_pow_left₀ h_sum_nonneg (sum_rpow_mul_le_of_neg hM hθ L) 2
    rwa [div_pow, one_pow] at h_sq
  have h_term1_bound : (2 / ε ^ 2) * ((c₂ * c₃ * h₀ ^ (β - γ)) *
      (∑ l ∈ range (L + 1), M ^ (((γ - β) / 2) * (l : ℝ))) ^ 2) ≤ K₁ * ε ^ (-2 : ℝ) := by
    have h_coeff_nonneg : 0 ≤ c₂ * c₃ * h₀ ^ (β - γ) := by positivity
    calc (2 / ε ^ 2) * ((c₂ * c₃ * h₀ ^ (β - γ)) *
          (∑ l ∈ range (L + 1), M ^ (((γ - β) / 2) * (l : ℝ))) ^ 2)
      _ ≤ (2 / ε ^ 2) * ((c₂ * c₃ * h₀ ^ (β - γ)) * (1 / (1 - M ^ ((γ - β) / 2)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_geom_sq h_coeff_nonneg)
            (by positivity)
      _ = K₁ * ε ^ (-2 : ℝ) := by
          rw [two_div_sq_eq ε hε0]
          simp only [K₁]
          ring
  have h_exp_le : (-2 : ℝ) ≤ -(γ / α) := by
    have h1 : γ / α ≤ 2 := (div_le_iff₀ hα).mpr hγ_le
    linarith
  have h_rpow_le : ε ^ (-(γ / α)) ≤ ε ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 h_exp_le
  exact ⟨L, h_bias_sq, h_acc, mlmcTotalCost_combine hh₀ hM hc₂ hc₃ hγ hV hC
    (hL_rpow hγ) h_term1_bound h_rpow_le⟩

private lemma exists_mlmcComplexity_beta_eq_gamma
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hγ : 0 < γ) (hβγ : β = γ) (hγ_le : γ ≤ 2 * α)
    {B V C : ℕ → ℝ}
    (hB : ∀ l, |B l| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        (B L) ^ 2 < ε ^ 2 / 2 ∧
          IsAcceptableMLMCMSE (L + 1) N V (B L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * (ε ^ (-2 : ℝ) * (Real.log ε) ^ 2) := by
  have hden_pos : 0 < α * Real.log M := mul_pos hα (Real.log_pos hM)
  let Klog : ℝ := max 1 (Real.log (Real.sqrt 2 * c₁ * h₀ ^ α) / (α * Real.log M) + 2) +
    1 / (α * Real.log M)
  let K₁ : ℝ := 2 * (c₂ * c₃) * Klog ^ 2
  let K₂ : ℝ := c₃ * h₀ ^ (-γ) * max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) /
    (1 - M ^ (-γ))
  have hKlog_pos : 0 < Klog :=
    add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (div_pos zero_lt_one hden_pos).le
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := cost_tail_const_pos hh₀ hM hc₃ hγ
  refine ⟨K₁ + K₂, add_pos hK₁_pos hK₂_pos, fun ε hε0 hε_exp ↦ ?_⟩
  have hε1 : ε ≤ 1 := (hε_exp.trans (Real.exp_lt_one_iff.mpr (by norm_num))).le
  obtain ⟨L, h_bias_sq, h_acc, hL_rpow, hL_log⟩ :=
    mlmcLevel_bias_and_acc hh₀ hM hc₁ hα hB (fun l ↦ (hV l).1) (fun l ↦ (hC l).1) hε0 hε_exp
  have h_zero_sum : ∑ l ∈ range (L + 1), M ^ (((γ - β) / 2) * (l : ℝ)) = (L + 1 : ℝ) := by
    have h0 : (γ - β) / 2 = 0 := by linarith
    rw [h0]; exact sum_rpow_mul_of_zero M L
  have h_log_sq : (L + 1 : ℝ) ^ 2 ≤ Klog ^ 2 * (Real.log ε) ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) hL_log 2).trans_eq ?_; ring
  have h_term1_bound : (2 / ε ^ 2) * ((c₂ * c₃ * h₀ ^ (β - γ)) *
      (∑ l ∈ range (L + 1), M ^ (((γ - β) / 2) * (l : ℝ))) ^ 2) ≤
      K₁ * (ε ^ (-2 : ℝ) * (Real.log ε) ^ 2) := by
    have h_sub_zero : h₀ ^ (β - γ) = 1 := by simp [hβγ]
    rw [h_zero_sum, h_sub_zero, mul_one]
    calc (2 / ε ^ 2) * ((c₂ * c₃) * (L + 1 : ℝ) ^ 2)
      _ ≤ (2 / ε ^ 2) * ((c₂ * c₃) * (Klog ^ 2 * (Real.log ε) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_log_sq (by positivity))
            (by positivity)
      _ = K₁ * (ε ^ (-2 : ℝ) * (Real.log ε) ^ 2) := by
          rw [two_div_sq_eq ε hε0]; simp only [K₁]; ring
  have h_log_lt : Real.log ε < -1 := (Real.log_lt_iff_lt_exp hε0).mpr hε_exp
  have h_one_le_log_sq : 1 ≤ (Real.log ε) ^ 2 := by nlinarith
  have h_exp_le : (-2 : ℝ) ≤ -(γ / α) := by
    have h1 : γ / α ≤ 2 := (div_le_iff₀ hα).mpr hγ_le
    linarith
  have h_rpow_le : ε ^ (-(γ / α)) ≤ ε ^ (-2 : ℝ) * (Real.log ε) ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 h_exp_le).trans
      (le_mul_of_one_le_right (Real.rpow_pos_of_pos hε0 _).le h_one_le_log_sq)
  exact ⟨L, h_bias_sq, h_acc, mlmcTotalCost_combine hh₀ hM hc₂ hc₃ hγ hV hC
    (hL_rpow hγ) h_term1_bound h_rpow_le⟩

private lemma exists_mlmcComplexity_beta_lt_gamma
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hγ : 0 < γ) (hβγ : β < γ) (hβ_le : β ≤ 2 * α)
    {B V C : ℕ → ℝ}
    (hB : ∀ l, |B l| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        (B L) ^ 2 < ε ^ 2 / 2 ∧
          IsAcceptableMLMCMSE (L + 1) N V (B L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * ε ^ (-2 - (γ - β) / α) := by
  have hθ : 0 < (γ - β) / 2 := by linarith
  have hγβ_pos : 0 < γ - β := by linarith
  have h_den1_pos : 0 < 1 - M ^ (-((γ - β) / 2)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hM (by linarith))
  let K_diff : ℝ := max 1 (M ^ (γ - β) * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ ((γ - β) / α))
  let K₁ : ℝ := 2 * (c₂ * c₃ * h₀ ^ (β - γ)) * K_diff / (1 - M ^ (-((γ - β) / 2))) ^ 2
  let K₂ : ℝ := c₃ * h₀ ^ (-γ) * max 1 (M ^ γ * (Real.sqrt 2 * c₁ * h₀ ^ α) ^ (γ / α)) /
    (1 - M ^ (-γ))
  have hKdiff_pos : 0 < K_diff := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := cost_tail_const_pos hh₀ hM hc₃ hγ
  refine ⟨K₁ + K₂, add_pos hK₁_pos hK₂_pos, fun ε hε0 hε_exp ↦ ?_⟩
  have hε1 : ε ≤ 1 := (hε_exp.trans (Real.exp_lt_one_iff.mpr (by norm_num))).le
  obtain ⟨L, h_bias_sq, h_acc, hL_rpow, _⟩ :=
    mlmcLevel_bias_and_acc hh₀ hM hc₁ hα hB (fun l ↦ (hV l).1) (fun l ↦ (hC l).1) hε0 hε_exp
  have h_sum_nonneg : 0 ≤ ∑ l ∈ range (L + 1), M ^ (((γ - β) / 2) * (l : ℝ)) :=
    sum_nonneg fun _ _ ↦ (Real.rpow_pos_of_pos (zero_lt_one.trans hM) _).le
  have hM0 : 0 < M := zero_lt_one.trans hM
  have h_geom_sq : (∑ l ∈ range (L + 1), M ^ (((γ - β) / 2) * (l : ℝ))) ^ 2 ≤
      M ^ ((γ - β) * (L : ℝ)) / (1 - M ^ (-((γ - β) / 2))) ^ 2 := by
    have h_sq := pow_le_pow_left₀ h_sum_nonneg (sum_rpow_mul_le_of_pos hM hθ L) 2
    have h_num_sq : (M ^ (((γ - β) / 2) * (L : ℝ))) ^ 2 = M ^ ((γ - β) * (L : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; congr 1; ring
    rwa [div_pow, h_num_sq] at h_sq
  have h_term1_bound : (2 / ε ^ 2) * ((c₂ * c₃ * h₀ ^ (β - γ)) *
      (∑ l ∈ range (L + 1), M ^ (((γ - β) / 2) * (l : ℝ))) ^ 2) ≤
      K₁ * ε ^ (-2 - (γ - β) / α) := by
    have h_coeff_nonneg : 0 ≤ c₂ * c₃ * h₀ ^ (β - γ) := by positivity
    have h_step1 := mul_le_mul_of_nonneg_left
      (h_geom_sq.trans (div_le_div_of_nonneg_right (hL_rpow hγβ_pos) (sq_nonneg _))) h_coeff_nonneg
    have h_rpow_prod : ε ^ (-2 : ℝ) * ε ^ (-((γ - β) / α)) = ε ^ (-2 - (γ - β) / α) := by
      rw [← Real.rpow_add hε0, ← sub_eq_add_neg]
    calc (2 / ε ^ 2) * ((c₂ * c₃ * h₀ ^ (β - γ)) *
          (∑ l ∈ range (L + 1), M ^ (((γ - β) / 2) * (l : ℝ))) ^ 2)
      _ ≤ (2 / ε ^ 2) * ((c₂ * c₃ * h₀ ^ (β - γ)) *
            ((K_diff * ε ^ (-((γ - β) / α))) / (1 - M ^ (-((γ - β) / 2))) ^ 2)) :=
          mul_le_mul_of_nonneg_left h_step1 (by positivity)
      _ = K₁ * (ε ^ (-2 : ℝ) * ε ^ (-((γ - β) / α))) := by
          rw [two_div_sq_eq ε hε0]; simp only [K₁]; ring
      _ = K₁ * ε ^ (-2 - (γ - β) / α) := by rw [h_rpow_prod]
  have h_exp_le : -2 - (γ - β) / α ≤ -(γ / α) := by
    have h1 : β / α ≤ 2 := (div_le_iff₀ hα).mpr hβ_le
    have h2 : -2 - (γ - β) / α = -(γ / α) + (β / α - 2) := by ring
    linarith
  have h_rpow_le : ε ^ (-(γ / α)) ≤ ε ^ (-2 - (γ - β) / α) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 h_exp_le
  exact ⟨L, h_bias_sq, h_acc, mlmcTotalCost_combine hh₀ hM hc₂ hc₃ hγ hV hC
    (hL_rpow hγ) h_term1_bound h_rpow_le⟩

/-- Giles three-regime MLMC complexity theorem in the variance-dominated regime $\gamma < \beta$:
under geometric bias, variance, and cost bounds with $\gamma \le 2\alpha$, there exists a constant
$c_4 > 0$ independent of $\varepsilon$ such that for all $0 < \varepsilon < e^{-1}$ a finest
level $L \in \mathbb{N}$ achieves $\varepsilon^2$-acceptable MSE with total computational cost
at most $c_4 \varepsilon^{-2}$. -/
theorem exists_mlmcOptimalSampleCount_complexity_of_gamma_lt_beta
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hγ : 0 < γ) (hγβ : γ < β) (hγ_le : γ ≤ 2 * α)
    {B V C : ℕ → ℝ}
    (hB : ∀ l, |B l| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        IsAcceptableMLMCMSE (L + 1) N V (B L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤ c₄ * ε ^ (-2 : ℝ) := by
  obtain ⟨c₄, hc₄, h⟩ := exists_mlmcComplexity_gamma_lt_beta hh₀ hM hc₁ hc₂ hc₃ hα hγ hγβ hγ_le
    hB hV hC
  exact ⟨c₄, hc₄, fun ε hε0 hε1 ↦ by
    obtain ⟨L, _, hacc, hcost⟩ := h ε hε0 hε1
    exact ⟨L, hacc, hcost⟩⟩

/-- Giles three-regime MLMC complexity theorem in the balanced regime $\beta = \gamma$:
under geometric bias, variance, and cost bounds with $\gamma \le 2\alpha$, there exists a constant
$c_4 > 0$ independent of $\varepsilon$ such that for all $0 < \varepsilon < e^{-1}$ a finest
level $L \in \mathbb{N}$ achieves $\varepsilon^2$-acceptable MSE with total computational cost
at most $c_4 \varepsilon^{-2} (\log \varepsilon)^2$. -/
theorem exists_mlmcOptimalSampleCount_complexity_of_beta_eq_gamma
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hγ : 0 < γ) (hβγ : β = γ) (hγ_le : γ ≤ 2 * α)
    {B V C : ℕ → ℝ}
    (hB : ∀ l, |B l| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        IsAcceptableMLMCMSE (L + 1) N V (B L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * (ε ^ (-2 : ℝ) * (Real.log ε) ^ 2) := by
  obtain ⟨c₄, hc₄, h⟩ := exists_mlmcComplexity_beta_eq_gamma hh₀ hM hc₁ hc₂ hc₃ hα hγ hβγ hγ_le
    hB hV hC
  exact ⟨c₄, hc₄, fun ε hε0 hε1 ↦ by
    obtain ⟨L, _, hacc, hcost⟩ := h ε hε0 hε1
    exact ⟨L, hacc, hcost⟩⟩

/-- Giles three-regime MLMC complexity theorem in the cost-dominated regime $\beta < \gamma$:
under geometric bias, variance, and cost bounds with $\beta \le 2\alpha$, there exists a constant
$c_4 > 0$ independent of $\varepsilon$ such that for all $0 < \varepsilon < e^{-1}$ a finest
level $L \in \mathbb{N}$ achieves $\varepsilon^2$-acceptable MSE with total computational cost
at most $c_4 \varepsilon^{-2 - (\gamma - \beta)/\alpha}$. -/
theorem exists_mlmcOptimalSampleCount_complexity_of_beta_lt_gamma
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hβ : 0 < β) (hβγ : β < γ) (hβ_le : β ≤ 2 * α)
    {B V C : ℕ → ℝ}
    (hB : ∀ l, |B l| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        IsAcceptableMLMCMSE (L + 1) N V (B L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * ε ^ (-2 - (γ - β) / α) := by
  obtain ⟨c₄, hc₄, h⟩ := exists_mlmcComplexity_beta_lt_gamma hh₀ hM hc₁ hc₂ hc₃ hα
    (hβ.trans hβγ) hβγ hβ_le hB hV hC
  exact ⟨c₄, hc₄, fun ε hε0 hε1 ↦ by
    obtain ⟨L, _, hacc, hcost⟩ := h ε hε0 hε1
    exact ⟨L, hacc, hcost⟩⟩

private lemma exists_mlmcComplexity_all_regimes
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hmin : min β γ ≤ 2 * α)
    {B V C : ℕ → ℝ}
    (hB : ∀ l, |B l| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        (B L) ^ 2 < ε ^ 2 / 2 ∧
          IsAcceptableMLMCMSE (L + 1) N V (B L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * (if γ < β then ε ^ (-2 : ℝ)
              else if β = γ then ε ^ (-2 : ℝ) * (Real.log ε) ^ 2
              else ε ^ (-2 - (γ - β) / α)) := by
  rcases lt_trichotomy γ β with hγβ | hγβ | hβγ
  · have hγ_le : γ ≤ 2 * α := (min_eq_right hγβ.le) ▸ hmin
    obtain ⟨c₄, hc₄, h⟩ := exists_mlmcComplexity_gamma_lt_beta hh₀ hM hc₁ hc₂ hc₃ hα hγ hγβ hγ_le
      hB hV hC
    refine ⟨c₄, hc₄, fun ε hε0 hε1 ↦ ?_⟩
    obtain ⟨L, hbias, hacc, hcost⟩ := h ε hε0 hε1
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hγβ).elim]
    exact ⟨L, hbias, hacc, hcost⟩
  · have hγ' : 0 < γ := hγβ ▸ hβ
    have hγ_le : γ ≤ 2 * α := (min_eq_right hγβ.le) ▸ hmin
    obtain ⟨c₄, hc₄, h⟩ := exists_mlmcComplexity_beta_eq_gamma hh₀ hM hc₁ hc₂ hc₃ hα hγ'
      hγβ.symm hγ_le hB hV hC
    refine ⟨c₄, hc₄, fun ε hε0 hε1 ↦ ?_⟩
    obtain ⟨L, hbias, hacc, hcost⟩ := h ε hε0 hε1
    have hnot_lt : ¬ γ < β := by linarith
    rw [ite_eq_right_iff.mpr fun hlt ↦ (hnot_lt hlt).elim,
      ite_eq_left_iff.mpr fun hne ↦ (hne hγβ.symm).elim]
    exact ⟨L, hbias, hacc, hcost⟩
  · have hγ' : 0 < γ := hβ.trans hβγ
    have hβ_le : β ≤ 2 * α := (min_eq_left hβγ.le) ▸ hmin
    obtain ⟨c₄, hc₄, h⟩ := exists_mlmcComplexity_beta_lt_gamma hh₀ hM hc₁ hc₂ hc₃ hα hγ' hβγ hβ_le
      hB hV hC
    refine ⟨c₄, hc₄, fun ε hε0 hε1 ↦ ?_⟩
    obtain ⟨L, hbias, hacc, hcost⟩ := h ε hε0 hε1
    have hnot_lt : ¬ γ < β := not_lt.mpr hβγ.le
    rw [ite_eq_right_iff.mpr fun hlt ↦ (hnot_lt hlt).elim,
      ite_eq_right_iff.mpr fun heq ↦ (hβγ.ne heq).elim]
    exact ⟨L, hbias, hacc, hcost⟩

/-- Giles's unified three-regime MLMC complexity theorem: given geometric mesh bounds with
$h_0 > 0$, $M > 1$, $c_1, c_2, c_3 > 0$, $\alpha, \beta, \gamma > 0$, and
$\min(\beta, \gamma) \le 2\alpha$, there exists a constant $c_4 > 0$ independent of $\varepsilon$
such that for every $0 < \varepsilon < e^{-1}$ there exists a finest level $L \in \mathbb{N}$
whose optimal Giles sample allocation `ProbabilityTheory.mlmcOptimalSampleCount` on levels
$0, \dots, L$ attains $\varepsilon^2$-acceptable MLMC MSE and total computational cost bounded
by $c_4 \varepsilon^{-2}$ ($\gamma < \beta$), $c_4 \varepsilon^{-2}(\log \varepsilon)^2$
($\beta = \gamma$), or $c_4 \varepsilon^{-2 - (\gamma - \beta)/\alpha}$ ($\beta < \gamma$). -/
theorem exists_mlmcOptimalSampleCount_complexity
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hmin : min β γ ≤ 2 * α)
    {B V C : ℕ → ℝ}
    (hB : ∀ l, |B l| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        (let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        IsAcceptableMLMCMSE (L + 1) N V (B L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * (if γ < β then ε ^ (-2 : ℝ)
              else if β = γ then ε ^ (-2 : ℝ) * (Real.log ε) ^ 2
              else ε ^ (-2 - (γ - β) / α))) := by
  obtain ⟨c₄, hc₄, h⟩ :=
    exists_mlmcComplexity_all_regimes hh₀ hM hc₁ hc₂ hc₃ hα hβ hγ hmin hB hV hC
  exact ⟨c₄, hc₄, fun ε hε0 hε1 ↦ by
    obtain ⟨L, _, hacc, hcost⟩ := h ε hε0 hε1
    exact ⟨L, hacc, hcost⟩⟩

end GilesThreeRegimeComplexity

section MeasureTheoreticBridge

open MeasureTheory

/-- Strict probability-space MSE bound `< ε` for `ProbabilityTheory.randomMLMCEstimator` derived
from `ProbabilityTheory.IsAcceptableMLMCMSE`. -/
theorem meanSquaredError_randomMLMCEstimator_lt_of_isAcceptableMLMCMSE
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ} (hL : 1 ≤ L) {N : ℕ → ℕ} (hN : ∀ ℓ < L, 0 < N ℓ)
    {Y : ℕ → ℕ → Ω → ℝ} {qHat : ℕ → Ω → ℝ} {Q : Ω → ℝ} {V : ℕ → ℝ} {ε : ℝ}
    (hintQHat : ∀ ℓ < L, Integrable (qHat ℓ) μ) (hintQ : Integrable Q μ)
    (hmem : ∀ ℓ < L, ∀ n < N ℓ, MemLp (Y ℓ n) 2 μ)
    (hindep : (↑((range L).sigma (fun ℓ ↦ range (N ℓ))) : Set (Σ _ : ℕ, ℕ)).Pairwise
      (fun p q ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ ℓ < L, ∀ n < N ℓ, ∫ ω, Y ℓ n ω ∂μ = ∫ ω, mlmcLevelDiff qHat ℓ ω ∂μ)
    (hvar : ∀ ℓ < L, ∀ n < N ℓ, variance (Y ℓ n) μ = V ℓ)
    (hacc : IsAcceptableMLMCMSE L N V (∫ ω, (qHat (L - 1) ω - Q ω) ∂μ) ε) :
    meanSquaredError (randomMLMCEstimator L N Y) (∫ ω, Q ω ∂μ) μ < ε := by
  rw [meanSquaredError_randomMLMCEstimator_eq_mlmcTheoreticalMSE hL hN hintQHat hintQ hmem
    hindep hmean hvar]
  exact (isAcceptableMLMCMSE_def L N V _ ε).mp hacc

/-- Measure-theoretic Giles three-regime MLMC complexity theorem for
`ProbabilityTheory.randomMLMCEstimator` on a probability space: under pairwise independent
$L^2(\mu)$ level samples satisfying unbiased level-difference means and geometric bias, variance,
and cost bounds with $\min(\beta, \gamma) \le 2\alpha$, there exists a constant $c_4 > 0$
independent of $\varepsilon$ such that for all $0 < \varepsilon < e^{-1}$ a finest level
$L \in \mathbb{N}$ achieves MSE $\le \varepsilon^2$ together with the three-regime total cost
bound. -/
theorem exists_randomMLMCEstimator_complexity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hmin : min β γ ≤ 2 * α)
    {Y : ℕ → ℕ → Ω → ℝ} {qHat : ℕ → Ω → ℝ} {Q : Ω → ℝ} {V C : ℕ → ℝ}
    (hintQHat : ∀ l, Integrable (qHat l) μ) (hintQ : Integrable Q μ)
    (hmem : ∀ l n, MemLp (Y l n) 2 μ)
    (hindep : Pairwise (fun p q : Σ _ : ℕ, ℕ ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ l n, ∫ ω, Y l n ω ∂μ = ∫ ω, mlmcLevelDiff qHat l ω ∂μ)
    (hvar : ∀ l n, variance (Y l n) μ = V l)
    (hB : ∀ l, |∫ ω, (qHat l ω - Q ω) ∂μ| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        (let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        meanSquaredError (randomMLMCEstimator (L + 1) N Y) (∫ ω, Q ω ∂μ) μ ≤ ε ^ 2 ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * (if γ < β then ε ^ (-2 : ℝ)
              else if β = γ then ε ^ (-2 : ℝ) * (Real.log ε) ^ 2
              else ε ^ (-2 - (γ - β) / α))) := by
  obtain ⟨c₄, hc₄, h⟩ :=
    exists_mlmcComplexity_all_regimes hh₀ hM hc₁ hc₂ hc₃ hα hβ hγ hmin hB hV hC
  refine ⟨c₄, hc₄, fun ε hε0 hε1 ↦ ?_⟩
  obtain ⟨L, hbias, _, hcost⟩ := h ε hε0 hε1
  refine ⟨L, ?_, hcost⟩
  exact meanSquaredError_randomMLMCEstimator_mlmcOptimalSampleCount_le (Nat.succ_pos L)
    (sq_pos_of_pos hε0) (fun l _ ↦ (hV l).1) (fun l _ ↦ (hC l).1)
    (fun l _ ↦ hintQHat l) hintQ (fun l _ n _ ↦ hmem l n)
    (fun _ _ _ _ hne ↦ hindep hne) (fun l _ n _ ↦ hmean l n)
    (fun l _ n _ ↦ hvar l n) (by simpa using hbias.le)

/-- Strict MSE `< ε^2` variant of `ProbabilityTheory.exists_randomMLMCEstimator_complexity`. -/
theorem exists_randomMLMCEstimator_complexity_lt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h₀ M c₁ c₂ c₃ α β γ : ℝ}
    (hh₀ : 0 < h₀) (hM : 1 < M) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hmin : min β γ ≤ 2 * α)
    {Y : ℕ → ℕ → Ω → ℝ} {qHat : ℕ → Ω → ℝ} {Q : Ω → ℝ} {V C : ℕ → ℝ}
    (hintQHat : ∀ l, Integrable (qHat l) μ) (hintQ : Integrable Q μ)
    (hmem : ∀ l n, MemLp (Y l n) 2 μ)
    (hindep : Pairwise (fun p q : Σ _ : ℕ, ℕ ↦ IndepFun (Y p.1 p.2) (Y q.1 q.2) μ))
    (hmean : ∀ l n, ∫ ω, Y l n ω ∂μ = ∫ ω, mlmcLevelDiff qHat l ω ∂μ)
    (hvar : ∀ l n, variance (Y l n) μ = V l)
    (hB : ∀ l, |∫ ω, (qHat l ω - Q ω) ∂μ| ≤ c₁ * (h₀ * M⁻¹ ^ l) ^ α)
    (hV : ∀ l, 0 < V l ∧ V l ≤ c₂ * (h₀ * M⁻¹ ^ l) ^ β)
    (hC : ∀ l, 0 < C l ∧ C l ≤ c₃ * (h₀ * M⁻¹ ^ l) ^ (-γ)) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        (let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        meanSquaredError (randomMLMCEstimator (L + 1) N Y) (∫ ω, Q ω ∂μ) μ < ε ^ 2 ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * (if γ < β then ε ^ (-2 : ℝ)
              else if β = γ then ε ^ (-2 : ℝ) * (Real.log ε) ^ 2
              else ε ^ (-2 - (γ - β) / α))) := by
  obtain ⟨c₄, hc₄, h⟩ :=
    exists_mlmcOptimalSampleCount_complexity hh₀ hM hc₁ hc₂ hc₃ hα hβ hγ hmin hB hV hC
  refine ⟨c₄, hc₄, fun ε hε0 hε1 ↦ ?_⟩
  obtain ⟨L, hacc, hcost⟩ := h ε hε0 hε1
  refine ⟨L, ?_, hcost⟩
  have hN : ∀ ℓ < L + 1, 0 < mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C ℓ :=
    fun ℓ hℓ ↦ mlmcOptimalSampleCount_pos (Nat.succ_pos L) (sq_pos_of_pos hε0)
      (fun l _ ↦ (hV l).1) (fun l _ ↦ (hC l).1) hℓ
  exact meanSquaredError_randomMLMCEstimator_lt_of_isAcceptableMLMCMSE (Nat.succ_pos L)
    hN (fun l _ ↦ hintQHat l) hintQ (fun l _ n _ ↦ hmem l n)
    (fun _ _ _ _ hne ↦ hindep hne) (fun l _ n _ ↦ hmean l n)
    (fun l _ n _ ↦ hvar l n) (by simpa using hacc)

end MeasureTheoreticBridge

section DyadicRegimeWitnesses

private lemma dyadic_bias_bound (l : ℕ) :
    |mlmcMeshSize 1 2 l| ≤ 1 * (1 * (2 : ℝ)⁻¹ ^ l) ^ (1 : ℝ) := by
  have hpos : 0 < mlmcMeshSize 1 2 l := mlmcMeshSize_pos zero_lt_one zero_lt_two l
  rw [abs_of_pos hpos, mlmcMeshSize_apply, Real.rpow_one, one_mul, one_mul]

private lemma dyadic_var_bound {β : ℝ} (l : ℕ) :
    0 < (mlmcMeshSize 1 2 l) ^ β ∧
      (mlmcMeshSize 1 2 l) ^ β ≤ 1 * (1 * (2 : ℝ)⁻¹ ^ l) ^ β := by
  have hpos : 0 < mlmcMeshSize 1 2 l := mlmcMeshSize_pos zero_lt_one zero_lt_two l
  refine ⟨Real.rpow_pos_of_pos hpos β, ?_⟩
  rw [mlmcMeshSize_apply, one_mul, one_mul]

private lemma dyadic_cost_bound {γ : ℝ} (l : ℕ) :
    0 < (mlmcMeshSize 1 2 l) ^ (-γ) ∧
      (mlmcMeshSize 1 2 l) ^ (-γ) ≤ 1 * (1 * (2 : ℝ)⁻¹ ^ l) ^ (-γ) :=
  dyadic_var_bound l

/-- Unified dyadic mesh specialization ($h_\ell = 2^{-\ell}$, $B_\ell = 2^{-\ell}$,
$V_\ell = 2^{-\beta \ell}$, $C_\ell = 2^{\gamma \ell}$, $\alpha = 1$) of Giles's three-regime
MLMC complexity theorem for any $\beta, \gamma > 0$ with $\min(\beta, \gamma) \le 2$. -/
theorem exists_dyadic_mlmcOptimalSampleCount_complexity {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hmin : min β γ ≤ 2) :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        (let V := fun l ↦ (mlmcMeshSize 1 2 l) ^ β
        let C := fun l ↦ (mlmcMeshSize 1 2 l) ^ (-γ)
        let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        IsAcceptableMLMCMSE (L + 1) N V (mlmcMeshSize 1 2 L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * (if γ < β then ε ^ (-2 : ℝ)
              else if β = γ then ε ^ (-2 : ℝ) * (Real.log ε) ^ 2
              else ε ^ (-2 - (γ - β)))) := by
  have hmin' : min β γ ≤ 2 * (1 : ℝ) := by linarith
  simpa [div_one] using exists_mlmcOptimalSampleCount_complexity
    zero_lt_one one_lt_two zero_lt_one zero_lt_one zero_lt_one zero_lt_one hβ hγ hmin'
    dyadic_bias_bound dyadic_var_bound dyadic_cost_bound

/-- Concrete dyadic mesh realization ($h_\ell = 2^{-\ell}$, $\alpha = 1$, $\beta = 2$,
$\gamma = 1$) in the variance-dominated regime $\gamma < \beta$, attaining
$\varepsilon^2$-acceptable MLMC MSE with total cost bounded by $c_4 \varepsilon^{-2}$ for all
$\varepsilon \in (0, e^{-1})$. -/
theorem exists_dyadic_mlmcComplexity_gamma_lt_beta :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        (let V := fun l ↦ (mlmcMeshSize 1 2 l) ^ (2 : ℝ)
        let C := fun l ↦ (mlmcMeshSize 1 2 l) ^ (-1 : ℝ)
        let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        IsAcceptableMLMCMSE (L + 1) N V (mlmcMeshSize 1 2 L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤ c₄ * ε ^ (-2 : ℝ)) :=
  exists_mlmcOptimalSampleCount_complexity_of_gamma_lt_beta
    zero_lt_one one_lt_two zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one one_lt_two
    (by norm_num) dyadic_bias_bound dyadic_var_bound dyadic_cost_bound

/-- Concrete dyadic mesh realization ($h_\ell = 2^{-\ell}$, $\alpha = 1$, $\beta = 1$,
$\gamma = 1$) in the balanced regime $\beta = \gamma$, attaining $\varepsilon^2$-acceptable
MLMC MSE with total cost bounded by $c_4 \varepsilon^{-2} (\log \varepsilon)^2$ for all
$\varepsilon \in (0, e^{-1})$. -/
theorem exists_dyadic_mlmcComplexity_beta_eq_gamma :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        (let V := fun l ↦ (mlmcMeshSize 1 2 l) ^ (1 : ℝ)
        let C := fun l ↦ (mlmcMeshSize 1 2 l) ^ (-1 : ℝ)
        let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        IsAcceptableMLMCMSE (L + 1) N V (mlmcMeshSize 1 2 L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤
            c₄ * (ε ^ (-2 : ℝ) * (Real.log ε) ^ 2)) :=
  exists_mlmcOptimalSampleCount_complexity_of_beta_eq_gamma
    zero_lt_one one_lt_two zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one rfl
    (by norm_num) dyadic_bias_bound dyadic_var_bound dyadic_cost_bound

/-- Concrete dyadic mesh realization ($h_\ell = 2^{-\ell}$, $\alpha = 1$, $\beta = 1$,
$\gamma = 2$) in the cost-dominated regime $\beta < \gamma$, attaining $\varepsilon^2$-acceptable
MLMC MSE with total cost bounded by $c_4 \varepsilon^{-3}$ for all
$\varepsilon \in (0, e^{-1})$. -/
theorem exists_dyadic_mlmcComplexity_beta_lt_gamma :
    ∃ c₄ > 0, ∀ ε, 0 < ε → ε < Real.exp (-1) →
      ∃ L : ℕ,
        (let V := fun l ↦ (mlmcMeshSize 1 2 l) ^ (1 : ℝ)
        let C := fun l ↦ (mlmcMeshSize 1 2 l) ^ (-2 : ℝ)
        let N := mlmcOptimalSampleCount (L + 1) (ε ^ 2) V C
        IsAcceptableMLMCMSE (L + 1) N V (mlmcMeshSize 1 2 L) (ε ^ 2) ∧
          mlmcTotalCost (L + 1) (fun l ↦ (N l : ℝ)) C ≤ c₄ * ε ^ (-3 : ℝ)) := by
  have hexp : (-2 : ℝ) - ((2 : ℝ) - 1) / 1 = -3 := by norm_num
  rw [← hexp]
  exact exists_mlmcOptimalSampleCount_complexity_of_beta_lt_gamma
    zero_lt_one one_lt_two zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one one_lt_two
    (by norm_num) dyadic_bias_bound dyadic_var_bound dyadic_cost_bound

end DyadicRegimeWitnesses

end ProbabilityTheory
