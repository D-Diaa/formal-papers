module

public import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics

/-!
# Spectral Theory of the 1D Airy Schrödinger Operator

Spectral theory of the one-dimensional Airy Schrödinger operator
$-w''(\zeta) + \kappa |\zeta| w(\zeta) = \mu w(\zeta)$ ($\kappa > 0$, $\zeta \in \mathbb{R}$)
built on `Real.airyAi` and `Real.airySpectralZero` from
`PaperLib.Analysis.SpecialFunctions.AiryAsymptotics`.

## Main declarations

* `Real.airySchrodingerEigenvalue`, `Real.airySchrodingerEigenvalue_pos`,
  `Real.strictMono_airySchrodingerEigenvalue`, `Real.tendsto_airySchrodingerEigenvalue_atTop`,
  `Real.airySchrodingerEigenvalue_dichotomy`: eigenvalues $\kappa^{2/3}\zeta_n$ and boundary
  dichotomy.
* `Real.airyHalfProfile`, `Real.airySchrodingerUnnormEigenfun`, `Real.airySchrodingerNormConst`,
  `Real.airySchrodingerEigenfun`, `Real.airySchrodingerEigenfun_eq_of_nonneg`: half-line profile,
  unnormalized and $L^2(\mathbb{R})$-normalized eigenfunctions.
* `Real.airySchrodingerEigenfun_neg`, `Real.airySchrodingerEigenfun_even_of_odd`,
  `Real.airySchrodingerEigenfun_odd_of_even`, `Real.airySchrodingerEigenfun_zero_of_even`,
  `Real.contDiff_airySchrodingerEigenfun`, `Real.airySchrodingerEigenfun_ode`: exact parity,
  $C^2$ regularity, and Schrödinger ODE.
* `Real.exists_abs_airySchrodingerEigenfun_le_exp_neg`,
  `Real.exists_abs_deriv_airySchrodingerEigenfun_le_exp_neg`,
  `Real.integral_airySchrodingerEigenfun_mul`, `Real.integral_airySchrodingerEigenfun_sq`,
  `Real.integral_deriv_airySchrodingerEigenfun_sq_add`,
  `Real.integral_deriv_airySchrodingerEigenfun_sq_le`: exponential decay, $L^2(\mathbb{R})$-
  orthonormality, and Dirichlet energy.
* `Real.integrable_abs_pow_mul_airySchrodingerEigenfun_mul`,
  `Real.integrable_deriv_airySchrodingerEigenfun_sq`,
  `Real.exists_abs_intervalIntegral_airySchrodingerEigenfun_sub_le`,
  `Real.exists_abs_intervalIntegral_airySchrodingerEigenfun_sub_le_div_pow`: polynomial moments and
  exponential/polynomial tail decay of truncated inner products.
* `Real.airySchrodingerEigenfun_one_one_zero_ne_zero`,
  `Real.airySchrodingerEigenfun_one_two_zero`,
  `Real.deriv_airySchrodingerEigenfun_one_two_zero_ne_zero`: non-vacuity and parity sharpness.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Real

namespace Real

/-! ### 1. Eigenvalues and Scaling -/

/-- The `n`-th eigenvalue `κ ^ (2 / 3) * airySpectralZero n` of `-w'' + κ * |ζ| * w = μ * w`. -/
def airySchrodingerEigenvalue (κ : ℝ) (n : ℕ) : ℝ :=
  κ ^ (2 / 3 : ℝ) * airySpectralZero n

/-- Defining equation for `Real.airySchrodingerEigenvalue`. -/
theorem airySchrodingerEigenvalue_def (κ : ℝ) (n : ℕ) :
    airySchrodingerEigenvalue κ n = κ ^ (2 / 3 : ℝ) * airySpectralZero n :=
  airySchrodingerEigenvalue.eq_1 κ n

@[simp, grind =]
theorem airySchrodingerEigenvalue_zero (κ : ℝ) : airySchrodingerEigenvalue κ 0 = 0 := by
  rw [airySchrodingerEigenvalue_def, airySpectralZero_zero, mul_zero]

@[simp, grind =]
theorem airySchrodingerEigenvalue_one_left (n : ℕ) :
    airySchrodingerEigenvalue 1 n = airySpectralZero n := by
  rw [airySchrodingerEigenvalue_def, one_rpow, one_mul]

/-- Every eigenvalue of the 1D Airy Schrödinger operator with `κ ≥ 0` is nonnegative. -/
theorem airySchrodingerEigenvalue_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    0 ≤ airySchrodingerEigenvalue κ n := by
  rw [airySchrodingerEigenvalue_def]
  have hζ : 0 ≤ airySpectralZero n := by
    cases n with
    | zero => simp
    | succ k => exact (airySpectralZero_pos (by omega)).le
  exact mul_nonneg (rpow_nonneg hκ _) hζ

/-- Every positive-indexed eigenvalue (`n ≥ 1`) with `κ > 0` is strictly positive. -/
theorem airySchrodingerEigenvalue_pos {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    0 < airySchrodingerEigenvalue κ n := by
  rw [airySchrodingerEigenvalue_def]; exact mul_pos (rpow_pos_of_pos hκ _) (airySpectralZero_pos hn)

/-- For `κ > 0`, the eigenvalues `n ↦ airySchrodingerEigenvalue κ n` are strictly increasing. -/
theorem strictMono_airySchrodingerEigenvalue {κ : ℝ} (hκ : 0 < κ) :
    StrictMono (airySchrodingerEigenvalue κ) := fun m n hmn ↦ by
  rw [airySchrodingerEigenvalue_def, airySchrodingerEigenvalue_def]
  exact mul_lt_mul_of_pos_left (strictMono_airySpectralZero hmn) (rpow_pos_of_pos hκ _)

/-- For `κ > 0`, `airySchrodingerEigenvalue κ n → +∞` as `n → ∞`. -/
theorem tendsto_airySchrodingerEigenvalue_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (airySchrodingerEigenvalue κ) atTop atTop := by
  rw [show airySchrodingerEigenvalue κ = _ from funext (airySchrodingerEigenvalue_def κ)]
  exact tendsto_airySpectralZero_atTop.const_mul_atTop (rpow_pos_of_pos hκ (2 / 3 : ℝ))

private lemma rpow_neg_two_thirds_mul_eigenvalue {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    κ ^ (-2 / 3 : ℝ) * airySchrodingerEigenvalue κ n = airySpectralZero n := by
  rw [airySchrodingerEigenvalue_def, ← mul_assoc, ← rpow_add hκ]; norm_num

/-- **Boundary-condition dichotomy for `Real.airySchrodingerEigenvalue`**: for `κ > 0` and `n ≥ 1`,
either `n` is odd with `Ai'(-(κ^(-2/3) * μ_n)) = 0` and `Ai(-(κ^(-2/3) * μ_n)) ≠ 0`, or `n` is
even with `Ai(-(κ^(-2/3) * μ_n)) = 0` and `Ai'(-(κ^(-2/3) * μ_n)) ≠ 0`. -/
theorem airySchrodingerEigenvalue_dichotomy {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    (Odd n ∧ deriv airyAi (-(κ ^ (-2 / 3 : ℝ) * airySchrodingerEigenvalue κ n)) = 0 ∧
        airyAi (-(κ ^ (-2 / 3 : ℝ) * airySchrodingerEigenvalue κ n)) ≠ 0) ∨
      (Even n ∧ airyAi (-(κ ^ (-2 / 3 : ℝ) * airySchrodingerEigenvalue κ n)) = 0 ∧
        deriv airyAi (-(κ ^ (-2 / 3 : ℝ) * airySchrodingerEigenvalue κ n)) ≠ 0) := by
  rw [rpow_neg_two_thirds_mul_eigenvalue hκ n]; exact airySpectralZero_dichotomy hn

/-! ### 2. Half-Line Profile and Unnormalized Eigenfunctions -/

/-- Half-line Airy profile `ζ ↦ Ai(κ^(1/3) * ζ - ζ_n)` for the 1D Airy Schrödinger operator. -/
def airyHalfProfile (κ : ℝ) (n : ℕ) (ζ : ℝ) : ℝ :=
  airyAi (κ ^ (1 / 3 : ℝ) * ζ - airySpectralZero n)

/-- Defining equation for `Real.airyHalfProfile`. -/
theorem airyHalfProfile_def (κ : ℝ) (n : ℕ) (ζ : ℝ) :
    airyHalfProfile κ n ζ = airyAi (κ ^ (1 / 3 : ℝ) * ζ - airySpectralZero n) :=
  airyHalfProfile.eq_1 κ n ζ

/-- Unnormalized eigenfunction of `-w'' + κ * |ζ| * w = μ * w` obtained by extending
`airyHalfProfile κ n` symmetrically (odd `n`) or antisymmetrically (even `n ≥ 2`) across `0`. -/
def airySchrodingerUnnormEigenfun (κ : ℝ) (n : ℕ) (ζ : ℝ) : ℝ :=
  if 0 ≤ ζ then airyHalfProfile κ n ζ
  else if Even n then -airyHalfProfile κ n (-ζ)
  else airyHalfProfile κ n (-ζ)

/-- Defining equation for `Real.airySchrodingerUnnormEigenfun`. -/
theorem airySchrodingerUnnormEigenfun_def (κ : ℝ) (n : ℕ) (ζ : ℝ) :
    airySchrodingerUnnormEigenfun κ n ζ =
      if 0 ≤ ζ then airyHalfProfile κ n ζ
      else if Even n then -airyHalfProfile κ n (-ζ)
      else airyHalfProfile κ n (-ζ) :=
  airySchrodingerUnnormEigenfun.eq_1 κ n ζ

private lemma airyHalfProfile_zero_of_even (κ : ℝ) {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    airyHalfProfile κ n 0 = 0 := by
  rw [airyHalfProfile_def, mul_zero, zero_sub]; exact airyAi_neg_airySpectralZero_of_even hn he

private lemma airySchrodingerUnnormEigenfun_eq_sign (κ : ℝ) (n : ℕ) :
    airySchrodingerUnnormEigenfun κ n = fun ζ ↦
      if 0 ≤ ζ then airyHalfProfile κ n ζ
      else (if Even n then (-1 : ℝ) else 1) * airyHalfProfile κ n (-ζ) := by
  ext ζ; rw [airySchrodingerUnnormEigenfun_def]; split_ifs <;> ring

private lemma abs_airySchrodingerUnnormEigenfun (κ : ℝ) (n : ℕ) (ζ : ℝ) :
    |airySchrodingerUnnormEigenfun κ n ζ| = |airyHalfProfile κ n (|ζ|)| := by
  rw [airySchrodingerUnnormEigenfun_def]
  split_ifs with hζ
  · rw [abs_of_nonneg hζ]
  · rw [abs_of_neg (lt_of_not_ge hζ), abs_neg]
  · rw [abs_of_neg (lt_of_not_ge hζ)]

private lemma airySchrodingerUnnormEigenfun_neg (κ : ℝ) {n : ℕ} (hn : 1 ≤ n) (ζ : ℝ) :
    airySchrodingerUnnormEigenfun κ n (-ζ) =
      (if Even n then -1 else 1) * airySchrodingerUnnormEigenfun κ n ζ := by
  rw [airySchrodingerUnnormEigenfun_def, airySchrodingerUnnormEigenfun_def]
  rcases lt_trichotomy ζ 0 with hlt | rfl | hgt
  · have h1 : 0 ≤ -ζ := by linarith
    have h2 : ¬ 0 ≤ ζ := by linarith
    simp only [h1, h2, ↓reduceIte]; split_ifs <;> ring
  · simp only [neg_zero, le_refl, ↓reduceIte]
    split_ifs with he
    · rw [airyHalfProfile_zero_of_even κ hn he]; ring
    · ring
  · have h1 : ¬ 0 ≤ -ζ := by linarith
    simp only [h1, hgt.le, ↓reduceIte, neg_neg]; split_ifs <;> ring

private lemma differentiable_deriv_airyAi_local : Differentiable ℝ (deriv airyAi) := by
  simpa only [iteratedDeriv_one] using contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)

private lemma hasDerivAt_airyHalfProfile (κ : ℝ) (n : ℕ) (ζ : ℝ) :
    HasDerivAt (airyHalfProfile κ n)
      (κ ^ (1 / 3 : ℝ) * deriv airyAi (κ ^ (1 / 3 : ℝ) * ζ - airySpectralZero n)) ζ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ κ ^ (1 / 3 : ℝ) * t - airySpectralZero n)
      (κ ^ (1 / 3 : ℝ)) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul (κ ^ (1 / 3 : ℝ))).sub_const (airySpectralZero n)
  exact ((differentiable_airyAi _).hasDerivAt.comp ζ hlin).congr_of_eventuallyEq
    (Eventually.of_forall (airyHalfProfile_def κ n)) |>.congr_deriv (by ring)

private lemma hasDerivAt_deriv_airyHalfProfile {κ : ℝ} (hκ : 0 < κ) (n : ℕ) (ζ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ κ ^ (1 / 3 : ℝ) * deriv airyAi (κ ^ (1 / 3 : ℝ) * t - airySpectralZero n))
      ((κ * ζ - airySchrodingerEigenvalue κ n) * airyHalfProfile κ n ζ) ζ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ κ ^ (1 / 3 : ℝ) * t - airySpectralZero n)
      (κ ^ (1 / 3 : ℝ)) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul (κ ^ (1 / 3 : ℝ))).sub_const (airySpectralZero n)
  have hsq : (κ ^ (1 / 3 : ℝ)) ^ 2 = κ ^ (2 / 3 : ℝ) := by
    rw [← rpow_natCast _ 2, ← rpow_mul hκ.le]; norm_num
  have hcu : (κ ^ (1 / 3 : ℝ)) ^ 3 = κ := by
    rw [← rpow_natCast _ 3, ← rpow_mul hκ.le]; norm_num
  refine (((differentiable_deriv_airyAi_local _).hasDerivAt.comp ζ hlin).const_mul
    (κ ^ (1 / 3 : ℝ))).congr_deriv ?_
  rw [deriv_deriv_airyAi, airyHalfProfile_def, airySchrodingerEigenvalue_def]
  linear_combination
    (ζ * airyAi (κ ^ (1 / 3 : ℝ) * ζ - airySpectralZero n)) * hcu -
      (airySpectralZero n * airyAi (κ ^ (1 / 3 : ℝ) * ζ - airySpectralZero n)) * hsq

private lemma hasDerivAt_symm_piecewise {g g' : ℝ → ℝ} {s : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (h0 : s = 1 ∨ g 0 = 0) (hd0 : s = -1 ∨ g' 0 = 0) (ζ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ if 0 ≤ t then g t else s * g (-t))
      (if 0 ≤ ζ then g' ζ else -s * g' (-ζ)) ζ := by
  have hneg : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ s * g (-y)) (-s * g' (-t)) t := fun t ↦
    (((hg (-t)).comp t (hasDerivAt_neg t)).const_mul s).congr_deriv (by ring)
  rcases lt_trichotomy ζ 0 with hlt | rfl | hgt
  · simp only [hlt.not_ge, ↓reduceIte]
    exact (hneg ζ).congr_of_eventuallyEq <| by
      filter_upwards [eventually_lt_nhds hlt] with t ht; simp [ht.not_ge]
  · simp only [le_refl, ↓reduceIte]
    have hval0 : g 0 = s * g 0 := by
      rcases h0 with rfl | h
      · simp
      · simp [h]
    have hder0 : -s * g' (-0) = g' 0 := by
      rw [neg_zero]
      rcases hd0 with rfl | h
      · simp
      · simp [h]
    have h_ici : HasDerivWithinAt (fun t : ℝ ↦ if 0 ≤ t then g t else s * g (-t)) (g' 0)
        (Set.Ici 0) 0 :=
      (hg 0).hasDerivWithinAt.congr (fun x hx ↦ by simp [Set.mem_Ici.mp hx]) (by simp)
    have h_iic : HasDerivWithinAt (fun t : ℝ ↦ if 0 ≤ t then g t else s * g (-t)) (g' 0)
        (Set.Iic 0) 0 :=
      (hder0 ▸ hneg 0).hasDerivWithinAt.congr (fun x hx ↦ by
        rcases (Set.mem_Iic.mp hx).eq_or_lt with rfl | hlt'
        · simp only [le_refl, ↓reduceIte, neg_zero]; exact hval0
        · simp [hlt'.not_ge]) (by simp only [le_refl, ↓reduceIte, neg_zero]; exact hval0)
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ := by ext x; simp
    exact hasDerivWithinAt_univ.mp (hunion ▸ h_iic.union h_ici)
  · simp only [hgt.le, ↓reduceIte]
    exact (hg ζ).congr_of_eventuallyEq <| by
      filter_upwards [eventually_gt_nhds hgt] with t ht; simp [ht.le]

/-- Exact pointwise first derivative of `Real.airySchrodingerUnnormEigenfun` for `n ≥ 1`. -/
theorem hasDerivAt_airySchrodingerUnnormEigenfun (κ : ℝ) {n : ℕ} (hn : 1 ≤ n) (ζ : ℝ) :
    HasDerivAt (airySchrodingerUnnormEigenfun κ n)
      (if 0 ≤ ζ then κ ^ (1 / 3 : ℝ) * deriv airyAi (κ ^ (1 / 3 : ℝ) * ζ - airySpectralZero n)
       else -(if Even n then (-1 : ℝ) else 1) *
         (κ ^ (1 / 3 : ℝ) * deriv airyAi (κ ^ (1 / 3 : ℝ) * (-ζ) - airySpectralZero n))) ζ := by
  rw [airySchrodingerUnnormEigenfun_eq_sign]
  refine hasDerivAt_symm_piecewise (hasDerivAt_airyHalfProfile κ n) ?_ ?_ ζ
  · by_cases he : Even n
    · exact Or.inr (airyHalfProfile_zero_of_even κ hn he)
    · exact Or.inl (by simp [he])
  · by_cases he : Even n
    · exact Or.inl (by simp [he])
    · refine Or.inr ?_
      rw [mul_zero, zero_sub, deriv_airyAi_neg_airySpectralZero_of_odd (Nat.not_even_iff_odd.mp he),
        mul_zero]

/-- Exact pointwise second derivative of `Real.airySchrodingerUnnormEigenfun` for `κ > 0`, `n ≥ 1`.
-/
theorem hasDerivAt_deriv_airySchrodingerUnnormEigenfun {κ : ℝ} (hκ : 0 < κ) {n : ℕ}
    (hn : 1 ≤ n) (ζ : ℝ) :
    HasDerivAt (deriv (airySchrodingerUnnormEigenfun κ n))
      ((κ * |ζ| - airySchrodingerEigenvalue κ n) * airySchrodingerUnnormEigenfun κ n ζ) ζ := by
  rw [show deriv (airySchrodingerUnnormEigenfun κ n) = _ from
    funext fun t ↦ (hasDerivAt_airySchrodingerUnnormEigenfun κ hn t).deriv]
  have h2 := hasDerivAt_symm_piecewise (hasDerivAt_deriv_airyHalfProfile hκ n)
    (s := -(if Even n then (-1 : ℝ) else 1)) ?_ ?_ ζ
  · refine h2.congr_deriv ?_
    rw [airySchrodingerUnnormEigenfun_eq_sign]
    by_cases hζ : 0 ≤ ζ
    · simp [hζ, abs_of_nonneg hζ]
    · simp only [hζ, ↓reduceIte, abs_of_neg (lt_of_not_ge hζ)]; ring
  · by_cases he : Even n
    · exact Or.inl (by simp [he])
    · refine Or.inr ?_
      rw [mul_zero, zero_sub, deriv_airyAi_neg_airySpectralZero_of_odd (Nat.not_even_iff_odd.mp he),
        mul_zero]
  · by_cases he : Even n
    · exact Or.inr (by rw [airyHalfProfile_zero_of_even κ hn he, mul_zero])
    · exact Or.inl (by simp [he])

/-- Every unnormalized eigenfunction (`n ≥ 1`) is continuous on `ℝ`. -/
theorem continuous_airySchrodingerUnnormEigenfun (κ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Continuous (airySchrodingerUnnormEigenfun κ n) :=
  continuous_iff_continuousAt.mpr fun ζ ↦
    (hasDerivAt_airySchrodingerUnnormEigenfun κ hn ζ).continuousAt

/-- The derivative of every unnormalized eigenfunction (`κ > 0`, `n ≥ 1`) is continuous on `ℝ`. -/
theorem continuous_deriv_airySchrodingerUnnormEigenfun {κ : ℝ} (hκ : 0 < κ) {n : ℕ}
    (hn : 1 ≤ n) : Continuous (deriv (airySchrodingerUnnormEigenfun κ n)) :=
  continuous_iff_continuousAt.mpr fun ζ ↦
    (hasDerivAt_deriv_airySchrodingerUnnormEigenfun hκ hn ζ).continuousAt

/-- Unnormalized Airy Schrödinger ODE: `-w''(ζ) + κ * |ζ| * w(ζ) = μ_n(κ) * w(ζ)` on `ℝ`. -/
theorem airySchrodingerUnnormEigenfun_ode {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) (ζ : ℝ) :
    -deriv (deriv (airySchrodingerUnnormEigenfun κ n)) ζ +
        κ * |ζ| * airySchrodingerUnnormEigenfun κ n ζ =
      airySchrodingerEigenvalue κ n * airySchrodingerUnnormEigenfun κ n ζ := by
  rw [(hasDerivAt_deriv_airySchrodingerUnnormEigenfun hκ hn ζ).deriv]; ring

/-! ### 3. Exponential Decay, Integrability, and Normalization Constant -/

private lemma mul_abs_le_exp_neg_two {a b Ca Cb u : ℝ} (hCa : 0 ≤ Ca)
    (ha : |a| ≤ Ca * Real.exp (-1 * u)) (hb : |b| ≤ Cb * Real.exp (-1 * u)) :
    |a * b| ≤ Ca * Cb * Real.exp (-2 * u) := by
  have he : Real.exp (-1 * u) * Real.exp (-1 * u) = Real.exp (-2 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [abs_mul]
  calc |a| * |b| ≤ (Ca * Real.exp (-1 * u)) * (Cb * Real.exp (-1 * u)) :=
        mul_le_mul ha hb (abs_nonneg _) (mul_nonneg hCa (Real.exp_pos _).le)
    _ = Ca * Cb * Real.exp (-2 * u) := by linear_combination Ca * Cb * he

private lemma exists_abs_comp_shift_le_exp_neg {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_decay : ∀ γ' > 0, ∃ C₁ > 0, ∀ u ≥ 0, |F u| ≤ C₁ * Real.exp (-γ' * u))
    {α : ℝ} (hα : 0 < α) (z₀ γ : ℝ) (hγ : 0 < γ) :
    ∃ C > 0, ∀ t ≥ 0, |F (α * t - z₀)| ≤ C * Real.exp (-γ * t) := by
  obtain ⟨C₁, hC₁, hdec⟩ := hF_decay (γ / α) (div_pos hγ hα)
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (z₀ / α)) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
    (hF_cont.comp ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn
  set C₀ : ℝ := max M 1 * Real.exp (γ * (z₀ / α))
  set C₂ : ℝ := C₁ * Real.exp (γ / α * z₀)
  refine ⟨max C₀ C₂, lt_of_lt_of_le (by positivity) (le_max_right C₀ C₂), fun t ht ↦ ?_⟩
  rcases le_or_gt t (z₀ / α) with hle | hgt
  · have hM' : |F (α * t - z₀)| ≤ M := by simpa [Real.norm_eq_abs] using hM t ⟨ht, hle⟩
    have hbound : |F (α * t - z₀)| ≤ max M 1 := hM'.trans (le_max_left M 1)
    have hexp : 1 ≤ Real.exp (γ * (z₀ / α)) * Real.exp (-γ * t) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc |F (α * t - z₀)| ≤ max M 1 * (Real.exp (γ * (z₀ / α)) * Real.exp (-γ * t)) :=
          hbound.trans (by nlinarith [le_max_right M 1])
      _ = C₀ * Real.exp (-γ * t) := by dsimp only [C₀]; ring
      _ ≤ max C₀ C₂ * Real.exp (-γ * t) :=
          mul_le_mul_of_nonneg_right (le_max_left C₀ C₂) (Real.exp_pos _).le
  · have hexp_eq : Real.exp (-(γ / α) * (α * t - z₀)) =
        Real.exp (γ / α * z₀) * Real.exp (-γ * t) := by
      rw [← Real.exp_add]; congr 1; field_simp [hα.ne']; ring
    calc |F (α * t - z₀)| ≤ C₁ * Real.exp (-(γ / α) * (α * t - z₀)) :=
          hdec _ (by linarith [(div_lt_iff₀' hα).mp hgt])
      _ = C₂ * Real.exp (-γ * t) := by rw [hexp_eq]; dsimp only [C₂]; ring
      _ ≤ max C₀ C₂ * Real.exp (-γ * t) :=
          mul_le_mul_of_nonneg_right (le_max_right C₀ C₂) (Real.exp_pos _).le

/-- Arbitrary-rate exponential decay of `Real.airySchrodingerUnnormEigenfun` on `ℝ`. -/
theorem exists_abs_airySchrodingerUnnormEigenfun_le_exp_neg {κ : ℝ} (hκ : 0 < κ) (n : ℕ)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ C > 0, ∀ ζ : ℝ, |airySchrodingerUnnormEigenfun κ n ζ| ≤ C * Real.exp (-γ * |ζ|) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_comp_shift_le_exp_neg continuous_airyAi
    exists_abs_airyAi_le_exp_neg (rpow_pos_of_pos hκ (1 / 3 : ℝ)) (airySpectralZero n) γ hγ
  refine ⟨C, hC, fun ζ ↦ ?_⟩
  rw [abs_airySchrodingerUnnormEigenfun, airyHalfProfile_def]; exact hbound |ζ| (abs_nonneg ζ)

/-- Arbitrary-rate exponential decay of `deriv (Real.airySchrodingerUnnormEigenfun κ n)` on `ℝ`. -/
theorem exists_abs_deriv_airySchrodingerUnnormEigenfun_le_exp_neg {κ : ℝ} (hκ : 0 < κ)
    {n : ℕ} (hn : 1 ≤ n) (γ : ℝ) (hγ : 0 < γ) :
    ∃ C > 0, ∀ ζ : ℝ,
      |deriv (airySchrodingerUnnormEigenfun κ n) ζ| ≤ C * Real.exp (-γ * |ζ|) := by
  have hα : 0 < κ ^ (1 / 3 : ℝ) := rpow_pos_of_pos hκ (1 / 3 : ℝ)
  obtain ⟨C, hC, hbound⟩ := exists_abs_comp_shift_le_exp_neg
    differentiable_deriv_airyAi_local.continuous exists_abs_deriv_airyAi_le_exp_neg
    hα (airySpectralZero n) γ hγ
  refine ⟨κ ^ (1 / 3 : ℝ) * C, mul_pos hα hC, fun ζ ↦ ?_⟩
  rw [(hasDerivAt_airySchrodingerUnnormEigenfun κ hn ζ).deriv]
  have habs :
      |if 0 ≤ ζ then κ ^ (1 / 3 : ℝ) * deriv airyAi (κ ^ (1 / 3 : ℝ) * ζ - airySpectralZero n)
       else -(if Even n then (-1 : ℝ) else 1) *
         (κ ^ (1 / 3 : ℝ) * deriv airyAi (κ ^ (1 / 3 : ℝ) * (-ζ) - airySpectralZero n))| =
      κ ^ (1 / 3 : ℝ) * |deriv airyAi (κ ^ (1 / 3 : ℝ) * |ζ| - airySpectralZero n)| := by
    split_ifs with hζ
    · rw [abs_of_nonneg hζ, abs_mul, abs_of_pos hα]
    · rw [abs_of_neg (lt_of_not_ge hζ), abs_mul, abs_mul, abs_of_pos hα]; simp
    · rw [abs_of_neg (lt_of_not_ge hζ), abs_mul, abs_mul, abs_of_pos hα]; simp
  rw [habs, mul_assoc]; exact mul_le_mul_of_nonneg_left (hbound |ζ| (abs_nonneg ζ)) hα.le

private lemma pow_le_factorial_div_mul_exp {γ : ℝ} (hγ : 0 < γ) (p : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ p ≤ ((p.factorial : ℝ) / γ ^ p) * Real.exp (γ * u) := by
  have hfac := pow_div_factorial_le_exp (γ * u) (mul_nonneg hγ.le hu) p
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos p))] at hfac
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hγ p)]; linarith

private lemma integrable_exp_neg_mul_abs {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun ζ : ℝ ↦ Real.exp (-δ * |ζ|)) := by
  have h_pos : IntegrableOn (fun ζ : ℝ ↦ Real.exp (-δ * |ζ|)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -δ < 0) 0).congr_fun
      (fun ζ hζ ↦ by rw [abs_of_pos hζ]) measurableSet_Ioi
  have h_nonpos : IntegrableOn (fun ζ : ℝ ↦ Real.exp (-δ * |ζ|)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic hδ 0).congr_fun
      (fun ζ hζ ↦ by rw [abs_of_nonpos hζ, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := by ext x; simp
  exact integrableOn_univ.mp (hunion ▸ h_nonpos.union h_pos)

private lemma integrable_abs_pow_mul_exp_neg_abs (p : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun ζ : ℝ ↦ |ζ| ^ p * Real.exp (-γ * |ζ|)) := by
  set δ : ℝ := γ / 2
  have hδ : 0 < δ := half_pos hγ
  refine ((integrable_exp_neg_mul_abs hδ).const_mul ((p.factorial : ℝ) / δ ^ p)).mono'
    (((continuous_abs.pow p).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable)
    (Eventually.of_forall fun ζ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc |ζ| ^ p * Real.exp (-γ * |ζ|)
      ≤ ((p.factorial : ℝ) / δ ^ p) * Real.exp (δ * |ζ|) * Real.exp (-γ * |ζ|) :=
        mul_le_mul_of_nonneg_right (pow_le_factorial_div_mul_exp hδ p (abs_nonneg ζ))
          (Real.exp_pos _).le
    _ = ((p.factorial : ℝ) / δ ^ p) * Real.exp (-δ * |ζ|) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [δ]; ring

private lemma integrable_of_continuous_exp_decay {f : ℝ → ℝ} (hf : Continuous f)
    {C γ : ℝ} (hγ : 0 < γ) (hbound : ∀ ζ : ℝ, |f ζ| ≤ C * Real.exp (-γ * |ζ|)) (p : ℕ) :
    Integrable (fun ζ : ℝ ↦ |ζ| ^ p * f ζ) := by
  refine ((integrable_abs_pow_mul_exp_neg_abs p hγ).const_mul C).mono'
    ((continuous_abs.pow p).mul hf).aestronglyMeasurable (Eventually.of_forall fun ζ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |ζ| ^ p)]
  calc |ζ| ^ p * |f ζ| ≤ |ζ| ^ p * (C * Real.exp (-γ * |ζ|)) :=
        mul_le_mul_of_nonneg_left (hbound ζ) (by positivity)
    _ = C * (|ζ| ^ p * Real.exp (-γ * |ζ|)) := by ring

/-- Strict positivity of the squared `L²(ℝ)` norm of `Real.airySchrodingerUnnormEigenfun` for
`κ > 0` and `n ≥ 1`. -/
theorem integral_airySchrodingerUnnormEigenfun_sq_pos {κ : ℝ} (hκ : 0 < κ) {n : ℕ}
    (hn : 1 ≤ n) : 0 < ∫ ζ : ℝ, (airySchrodingerUnnormEigenfun κ n ζ) ^ 2 := by
  set f : ℝ → ℝ := fun ζ ↦ (airySchrodingerUnnormEigenfun κ n ζ) ^ 2
  have hf_cont : Continuous f := (continuous_airySchrodingerUnnormEigenfun κ hn).pow 2
  obtain ⟨C, hC, hb⟩ := exists_abs_airySchrodingerUnnormEigenfun_le_exp_neg hκ n 1 zero_lt_one
  have hf_int : Integrable f := by
    simpa only [pow_zero, one_mul] using
      integrable_of_continuous_exp_decay (f := f) hf_cont (C := C * C) (γ := 2) zero_lt_two
        (fun ζ ↦ by simpa only [f, pow_two] using mul_abs_le_exp_neg_two hC.le (hb ζ) (hb ζ)) 0
  rw [integral_pos_iff_support_of_nonneg (fun ζ ↦ sq_nonneg _) hf_int]
  have hα : 0 < κ ^ (1 / 3 : ℝ) := rpow_pos_of_pos hκ (1 / 3 : ℝ)
  set ζ₀ : ℝ := airySpectralZero n / κ ^ (1 / 3 : ℝ)
  have hζ₀ : 0 ≤ ζ₀ := div_nonneg (airySpectralZero_pos hn).le hα.le
  have hval : airySchrodingerUnnormEigenfun κ n ζ₀ = airyAi 0 := by
    rw [airySchrodingerUnnormEigenfun_def, airyHalfProfile_def]
    simp only [hζ₀, ↓reduceIte]; dsimp only [ζ₀]; rw [mul_div_cancel₀ _ hα.ne', sub_self]
  exact (isOpen_ne.preimage hf_cont).measure_pos volume ⟨ζ₀, by
    change f ζ₀ ≠ 0
    rw [show f ζ₀ = (airyAi 0) ^ 2 by dsimp only [f]; rw [hval]]
    exact pow_ne_zero 2 (airyAi_pos_of_nonneg le_rfl).ne'⟩

/-- `L²(ℝ)` normalization constant
`(∫ ζ, (airySchrodingerUnnormEigenfun κ n ζ) ^ 2) ^ (-1 / 2)`. -/
def airySchrodingerNormConst (κ : ℝ) (n : ℕ) : ℝ :=
  (∫ ζ : ℝ, (airySchrodingerUnnormEigenfun κ n ζ) ^ 2) ^ (-1 / 2 : ℝ)

/-- Defining equation for `Real.airySchrodingerNormConst`. -/
theorem airySchrodingerNormConst_def (κ : ℝ) (n : ℕ) :
    airySchrodingerNormConst κ n =
      (∫ ζ : ℝ, (airySchrodingerUnnormEigenfun κ n ζ) ^ 2) ^ (-1 / 2 : ℝ) :=
  airySchrodingerNormConst.eq_1 κ n

/-- Positivity of `Real.airySchrodingerNormConst κ n` for `κ > 0` and `n ≥ 1`. -/
theorem airySchrodingerNormConst_pos {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    0 < airySchrodingerNormConst κ n := by
  rw [airySchrodingerNormConst_def]
  exact rpow_pos_of_pos (integral_airySchrodingerUnnormEigenfun_sq_pos hκ hn) _

/-- The `n`-th `L²(ℝ)`-normalized eigenfunction of `-w'' + κ * |ζ| * w = μ * w`. -/
def airySchrodingerEigenfun (κ : ℝ) (n : ℕ) (ζ : ℝ) : ℝ :=
  airySchrodingerNormConst κ n * airySchrodingerUnnormEigenfun κ n ζ

/-- Defining equation for `Real.airySchrodingerEigenfun`. -/
theorem airySchrodingerEigenfun_def (κ : ℝ) (n : ℕ) (ζ : ℝ) :
    airySchrodingerEigenfun κ n ζ =
      airySchrodingerNormConst κ n * airySchrodingerUnnormEigenfun κ n ζ :=
  airySchrodingerEigenfun.eq_1 κ n ζ

/-! ### 4. Normalized Eigenfunction API: Formula, Parity, Regularity, ODE, Decay -/

/-- Explicit half-line Airy formula on `[0, ∞)` for `κ > 0`:
`w_n(ζ) = a_n * Ai(κ^(1/3) * ζ - κ^(-2/3) * μ_n)`. -/
theorem airySchrodingerEigenfun_eq_of_nonneg {κ : ℝ} (hκ : 0 < κ) (n : ℕ) {ζ : ℝ}
    (hζ : 0 ≤ ζ) :
    airySchrodingerEigenfun κ n ζ =
      airySchrodingerNormConst κ n *
        airyAi (κ ^ (1 / 3 : ℝ) * ζ - κ ^ (-2 / 3 : ℝ) * airySchrodingerEigenvalue κ n) := by
  rw [airySchrodingerEigenfun_def, airySchrodingerUnnormEigenfun_def,
    rpow_neg_two_thirds_mul_eigenvalue hκ n]
  simp only [hζ, ↓reduceIte, airyHalfProfile_def]

/-- Exact parity of `Real.airySchrodingerEigenfun` for `n ≥ 1`: even for odd `n`, odd for even
`n`. -/
theorem airySchrodingerEigenfun_neg (κ : ℝ) {n : ℕ} (hn : 1 ≤ n) (ζ : ℝ) :
    airySchrodingerEigenfun κ n (-ζ) =
      (if Even n then -1 else 1) * airySchrodingerEigenfun κ n ζ := by
  rw [airySchrodingerEigenfun_def, airySchrodingerEigenfun_def,
    airySchrodingerUnnormEigenfun_neg κ hn ζ]; ring

/-- Odd-indexed Airy Schrödinger eigenfunctions are even functions on `ℝ`. -/
theorem airySchrodingerEigenfun_even_of_odd (κ : ℝ) {n : ℕ} (hn : Odd n) (ζ : ℝ) :
    airySchrodingerEigenfun κ n (-ζ) = airySchrodingerEigenfun κ n ζ := by
  have h1 : 1 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  simp [airySchrodingerEigenfun_neg κ h1 ζ, Nat.not_even_iff_odd.mpr hn]

/-- Even-indexed (`n ≥ 2`) Airy Schrödinger eigenfunctions are odd functions on `ℝ`. -/
theorem airySchrodingerEigenfun_odd_of_even (κ : ℝ) {n : ℕ} (hn : 1 ≤ n) (he : Even n)
    (ζ : ℝ) : airySchrodingerEigenfun κ n (-ζ) = -airySchrodingerEigenfun κ n ζ := by
  simp [airySchrodingerEigenfun_neg κ hn ζ, he]

/-- Even-indexed (`n ≥ 2`) Airy Schrödinger eigenfunctions vanish at `0`. -/
theorem airySchrodingerEigenfun_zero_of_even (κ : ℝ) {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    airySchrodingerEigenfun κ n 0 = 0 := by
  have h := airySchrodingerEigenfun_odd_of_even κ hn he 0; rw [neg_zero] at h; linarith

/-- Pointwise first derivative of `Real.airySchrodingerEigenfun` for `n ≥ 1`. -/
theorem hasDerivAt_airySchrodingerEigenfun (κ : ℝ) {n : ℕ} (hn : 1 ≤ n) (ζ : ℝ) :
    HasDerivAt (airySchrodingerEigenfun κ n)
      (airySchrodingerNormConst κ n * deriv (airySchrodingerUnnormEigenfun κ n) ζ) ζ := by
  rw [show airySchrodingerEigenfun κ n = _ from funext (airySchrodingerEigenfun_def κ n),
    (hasDerivAt_airySchrodingerUnnormEigenfun κ hn ζ).deriv]
  exact (hasDerivAt_airySchrodingerUnnormEigenfun κ hn ζ).const_mul (airySchrodingerNormConst κ n)

/-- Every normalized eigenfunction (`n ≥ 1`) is continuous on `ℝ`. -/
theorem continuous_airySchrodingerEigenfun (κ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Continuous (airySchrodingerEigenfun κ n) :=
  continuous_iff_continuousAt.mpr fun ζ ↦ (hasDerivAt_airySchrodingerEigenfun κ hn ζ).continuousAt

/-- Pointwise second derivative of `Real.airySchrodingerEigenfun` for `κ > 0`, `n ≥ 1`. -/
theorem hasDerivAt_deriv_airySchrodingerEigenfun {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    (ζ : ℝ) :
    HasDerivAt (deriv (airySchrodingerEigenfun κ n))
      ((κ * |ζ| - airySchrodingerEigenvalue κ n) * airySchrodingerEigenfun κ n ζ) ζ := by
  rw [show deriv (airySchrodingerEigenfun κ n) = _ from
    funext fun t ↦ (hasDerivAt_airySchrodingerEigenfun κ hn t).deriv]
  refine ((hasDerivAt_deriv_airySchrodingerUnnormEigenfun hκ hn ζ).const_mul
    (airySchrodingerNormConst κ n)).congr_deriv ?_
  rw [airySchrodingerEigenfun_def]; ring

/-- The derivative of every normalized eigenfunction (`κ > 0`, `n ≥ 1`) is continuous on `ℝ`. -/
theorem continuous_deriv_airySchrodingerEigenfun {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    Continuous (deriv (airySchrodingerEigenfun κ n)) :=
  continuous_iff_continuousAt.mpr fun ζ ↦
    (hasDerivAt_deriv_airySchrodingerEigenfun hκ hn ζ).continuousAt

/-- Every normalized Airy Schrödinger eigenfunction (`κ > 0`, `n ≥ 1`) is `C²` on `ℝ`. -/
theorem contDiff_airySchrodingerEigenfun {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    ContDiff ℝ 2 (airySchrodingerEigenfun κ n) := by
  change ContDiff ℝ ((1 : ℕ) + 1) (airySchrodingerEigenfun κ n)
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun ζ ↦ (hasDerivAt_airySchrodingerEigenfun κ hn ζ).differentiableAt, by simp, ?_⟩
  rw [Nat.cast_one, contDiff_one_iff_deriv]
  refine ⟨fun ζ ↦ (hasDerivAt_deriv_airySchrodingerEigenfun hκ hn ζ).differentiableAt, ?_⟩
  rw [show deriv (deriv (airySchrodingerEigenfun κ n)) = _ from
    funext fun ζ ↦ (hasDerivAt_deriv_airySchrodingerEigenfun hκ hn ζ).deriv]
  exact ((continuous_const.mul continuous_abs).sub continuous_const).mul
    (continuous_airySchrodingerEigenfun κ hn)

/-- **Exact 1D Airy Schrödinger eigenvalue ODE**: for `κ > 0` and `n ≥ 1`,
`-w_n''(ζ) + κ * |ζ| * w_n(ζ) = μ_n(κ) * w_n(ζ)` for every `ζ : ℝ`. -/
theorem airySchrodingerEigenfun_ode {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) (ζ : ℝ) :
    -deriv (deriv (airySchrodingerEigenfun κ n)) ζ +
        κ * |ζ| * airySchrodingerEigenfun κ n ζ =
      airySchrodingerEigenvalue κ n * airySchrodingerEigenfun κ n ζ := by
  rw [(hasDerivAt_deriv_airySchrodingerEigenfun hκ hn ζ).deriv]; ring

private lemma exists_const_mul_exp_neg {f : ℝ → ℝ} (c γ : ℝ)
    (h : ∃ C > 0, ∀ ζ : ℝ, |f ζ| ≤ C * Real.exp (-γ * |ζ|)) :
    ∃ C > 0, ∀ ζ : ℝ, |c * f ζ| ≤ C * Real.exp (-γ * |ζ|) := by
  obtain ⟨C₀, hC₀, hbound⟩ := h
  refine ⟨(|c| + 1) * C₀, by positivity, fun ζ ↦ ?_⟩
  rw [abs_mul]
  calc |c| * |f ζ| ≤ (|c| + 1) * (C₀ * Real.exp (-γ * |ζ|)) :=
        mul_le_mul (by linarith) (hbound ζ) (abs_nonneg _) (by positivity)
    _ = (|c| + 1) * C₀ * Real.exp (-γ * |ζ|) := by ring

/-- Arbitrary-rate exponential decay of `Real.airySchrodingerEigenfun` on `ℝ`. -/
theorem exists_abs_airySchrodingerEigenfun_le_exp_neg {κ : ℝ} (hκ : 0 < κ) (n : ℕ)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ C > 0, ∀ ζ : ℝ, |airySchrodingerEigenfun κ n ζ| ≤ C * Real.exp (-γ * |ζ|) := by
  simpa only [airySchrodingerEigenfun_def] using exists_const_mul_exp_neg
    (airySchrodingerNormConst κ n) γ (exists_abs_airySchrodingerUnnormEigenfun_le_exp_neg hκ n γ hγ)

/-- Arbitrary-rate exponential decay of `deriv (Real.airySchrodingerEigenfun κ n)` on `ℝ`. -/
theorem exists_abs_deriv_airySchrodingerEigenfun_le_exp_neg {κ : ℝ} (hκ : 0 < κ) {n : ℕ}
    (hn : 1 ≤ n) (γ : ℝ) (hγ : 0 < γ) :
    ∃ C > 0, ∀ ζ : ℝ, |deriv (airySchrodingerEigenfun κ n) ζ| ≤ C * Real.exp (-γ * |ζ|) := by
  have h := exists_const_mul_exp_neg (airySchrodingerNormConst κ n) γ
    (exists_abs_deriv_airySchrodingerUnnormEigenfun_le_exp_neg hκ hn γ hγ)
  simpa only [← (hasDerivAt_airySchrodingerEigenfun κ hn _).deriv] using h

/-! ### 5. Integrability, `L²(ℝ)`-Orthonormality, and Dirichlet Energy -/

/-- Polynomial-weighted integrability of products of normalized Airy Schrödinger eigenfunctions. -/
theorem integrable_abs_pow_mul_airySchrodingerEigenfun_mul {κ : ℝ} (hκ : 0 < κ) (p : ℕ)
    {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    Integrable (fun ζ : ℝ ↦
      |ζ| ^ p * (airySchrodingerEigenfun κ j ζ * airySchrodingerEigenfun κ k ζ)) := by
  obtain ⟨Cj, hCj, hbj⟩ := exists_abs_airySchrodingerEigenfun_le_exp_neg hκ j 1 zero_lt_one
  obtain ⟨Ck, _, hbk⟩ := exists_abs_airySchrodingerEigenfun_le_exp_neg hκ k 1 zero_lt_one
  exact integrable_of_continuous_exp_decay
    (f := fun ζ ↦ airySchrodingerEigenfun κ j ζ * airySchrodingerEigenfun κ k ζ)
    ((continuous_airySchrodingerEigenfun κ hj).mul (continuous_airySchrodingerEigenfun κ hk))
    (C := Cj * Ck) (γ := 2) zero_lt_two (fun ζ ↦ mul_abs_le_exp_neg_two hCj.le (hbj ζ) (hbk ζ)) p

/-- Products of normalized Airy Schrödinger eigenfunctions (`j, k ≥ 1`) are integrable on `ℝ`. -/
theorem integrable_airySchrodingerEigenfun_mul {κ : ℝ} (hκ : 0 < κ) {j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) :
    Integrable (fun ζ : ℝ ↦ airySchrodingerEigenfun κ j ζ * airySchrodingerEigenfun κ k ζ) := by
  simpa only [pow_zero, one_mul] using
    integrable_abs_pow_mul_airySchrodingerEigenfun_mul hκ 0 hj hk

/-- Polynomial-weighted integrability of `(deriv (airySchrodingerEigenfun κ n)) ^ 2`. -/
theorem integrable_abs_pow_mul_deriv_airySchrodingerEigenfun_sq {κ : ℝ} (hκ : 0 < κ) (p : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ζ : ℝ ↦ |ζ| ^ p * (deriv (airySchrodingerEigenfun κ n) ζ) ^ 2) := by
  obtain ⟨C, hC, hb⟩ := exists_abs_deriv_airySchrodingerEigenfun_le_exp_neg hκ hn 1 zero_lt_one
  exact integrable_of_continuous_exp_decay
    (f := fun ζ ↦ (deriv (airySchrodingerEigenfun κ n) ζ) ^ 2)
    ((continuous_deriv_airySchrodingerEigenfun hκ hn).pow 2)
    (C := C * C) (γ := 2) zero_lt_two
    (fun ζ ↦ by simpa only [pow_two] using mul_abs_le_exp_neg_two hC.le (hb ζ) (hb ζ)) p

/-- The squared derivative of every normalized Airy Schrödinger eigenfunction is integrable. -/
theorem integrable_deriv_airySchrodingerEigenfun_sq {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ζ : ℝ ↦ (deriv (airySchrodingerEigenfun κ n) ζ) ^ 2) := by
  simpa only [pow_zero, one_mul] using
    integrable_abs_pow_mul_deriv_airySchrodingerEigenfun_sq hκ 0 hn

private lemma tendsto_zero_of_abs_le_exp_neg {f : ℝ → ℝ} {C γ : ℝ} (hγ : 0 < γ)
    (hb : ∀ ζ : ℝ, |f ζ| ≤ C * Real.exp (-γ * |ζ|)) :
    Tendsto f atTop (nhds 0) ∧ Tendsto f atBot (nhds 0) := by
  have htop : Tendsto (fun ζ : ℝ ↦ C * Real.exp (-γ * ζ)) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).const_mul C
  have hbot : Tendsto (fun ζ : ℝ ↦ C * Real.exp (γ * ζ)) atBot (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hγ)).const_mul C
  refine ⟨squeeze_zero_norm' ?_ htop, squeeze_zero_norm' ?_ hbot⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ζ hζ
    simpa [Real.norm_eq_abs, abs_of_nonneg hζ] using hb ζ
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with ζ hζ
    have h := hb ζ; rw [abs_of_nonpos hζ, mul_neg, neg_mul, neg_neg] at h
    simpa [Real.norm_eq_abs] using h

/-- **`L²(ℝ)`-orthonormality of `Real.airySchrodingerEigenfun`**: for `κ > 0` and `j, k ≥ 1`,
`∫ ζ, w_j(ζ) * w_k(ζ) = if j = k then 1 else 0`. -/
theorem integral_airySchrodingerEigenfun_mul {κ : ℝ} (hκ : 0 < κ) {j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ∫ ζ : ℝ, airySchrodingerEigenfun κ j ζ * airySchrodingerEigenfun κ k ζ =
      if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]
    have hI := integral_airySchrodingerUnnormEigenfun_sq_pos hκ hj
    have hpt : (fun ζ : ℝ ↦ airySchrodingerEigenfun κ j ζ * airySchrodingerEigenfun κ j ζ) =
        fun ζ ↦ (airySchrodingerNormConst κ j) ^ 2 * (airySchrodingerUnnormEigenfun κ j ζ) ^ 2 := by
      ext ζ; rw [airySchrodingerEigenfun_def]; ring
    rw [hpt, integral_const_mul, airySchrodingerNormConst_def, ← rpow_natCast _ 2,
      ← rpow_mul hI.le, show (-1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, rpow_neg_one,
      inv_mul_cancel₀ hI.ne']
  · simp only [hjk, ↓reduceIte]
    set u := airySchrodingerEigenfun κ j
    set v := airySchrodingerEigenfun κ k
    set W : ℝ → ℝ := fun ζ ↦ deriv u ζ * v ζ - u ζ * deriv v ζ
    have hW_deriv : ∀ ζ : ℝ, HasDerivAt W
        ((airySchrodingerEigenvalue κ k - airySchrodingerEigenvalue κ j) * (u ζ * v ζ)) ζ := by
      intro ζ
      refine (((hasDerivAt_deriv_airySchrodingerEigenfun hκ hj ζ).mul
        (hasDerivAt_airySchrodingerEigenfun κ hk ζ)).sub
        ((hasDerivAt_airySchrodingerEigenfun κ hj ζ).mul
          (hasDerivAt_deriv_airySchrodingerEigenfun hκ hk ζ))).congr_deriv ?_
      rw [← (hasDerivAt_airySchrodingerEigenfun κ hj ζ).deriv,
        ← (hasDerivAt_airySchrodingerEigenfun κ hk ζ).deriv]; dsimp only [u, v]; ring
    obtain ⟨Cu, hCu, hbu⟩ := exists_abs_airySchrodingerEigenfun_le_exp_neg hκ j 1 zero_lt_one
    obtain ⟨Cv, _, hbv⟩ := exists_abs_airySchrodingerEigenfun_le_exp_neg hκ k 1 zero_lt_one
    obtain ⟨Cdu, hCdu, hbdu⟩ :=
      exists_abs_deriv_airySchrodingerEigenfun_le_exp_neg hκ hj 1 zero_lt_one
    obtain ⟨Cdv, _, hbdv⟩ :=
      exists_abs_deriv_airySchrodingerEigenfun_le_exp_neg hκ hk 1 zero_lt_one
    have ⟨htop, hbot⟩ := tendsto_zero_of_abs_le_exp_neg (f := W) (C := Cdu * Cv + Cu * Cdv)
      zero_lt_two fun ζ ↦ by
        have h1 := mul_abs_le_exp_neg_two hCdu.le (hbdu ζ) (hbv ζ)
        have h2 := mul_abs_le_exp_neg_two hCu.le (hbu ζ) (hbdv ζ)
        calc |W ζ| ≤ |deriv u ζ * v ζ| + |u ζ * deriv v ζ| := abs_sub _ _
          _ ≤ (Cdu * Cv + Cu * Cdv) * Real.exp (-2 * |ζ|) := by linarith
    have hzero : ∫ ζ : ℝ, (airySchrodingerEigenvalue κ k - airySchrodingerEigenvalue κ j) *
        (u ζ * v ζ) = 0 := by
      simpa using integral_of_hasDerivAt_of_tendsto hW_deriv
        ((integrable_airySchrodingerEigenfun_mul hκ hj hk).const_mul _) hbot htop
    rw [integral_const_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left
      (sub_ne_zero.mpr ((strictMono_airySchrodingerEigenvalue hκ).injective.ne (Ne.symm hjk)))

/-- Every normalized Airy Schrödinger eigenfunction (`κ > 0`, `n ≥ 1`) has unit `L²(ℝ)` norm. -/
theorem integral_airySchrodingerEigenfun_sq {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ζ : ℝ, (airySchrodingerEigenfun κ n ζ) ^ 2 = 1 := by
  simpa only [pow_two, ite_true] using integral_airySchrodingerEigenfun_mul hκ hn hn

/-- **Dirichlet energy identity**: for `κ > 0` and `n ≥ 1`,
`∫ (w_n')² + κ ∫ |ζ| w_n² = airySchrodingerEigenvalue κ n`. -/
theorem integral_deriv_airySchrodingerEigenfun_sq_add {κ : ℝ} (hκ : 0 < κ) {n : ℕ}
    (hn : 1 ≤ n) :
    (∫ ζ : ℝ, (deriv (airySchrodingerEigenfun κ n) ζ) ^ 2) +
        κ * (∫ ζ : ℝ, |ζ| * (airySchrodingerEigenfun κ n ζ) ^ 2) =
      airySchrodingerEigenvalue κ n := by
  set w := airySchrodingerEigenfun κ n
  set F' : ℝ → ℝ := fun ζ ↦
    (deriv w ζ) ^ 2 + κ * (|ζ| * (w ζ) ^ 2) - airySchrodingerEigenvalue κ n * (w ζ) ^ 2
  have hP_deriv : ∀ ζ : ℝ, HasDerivAt (fun t ↦ w t * deriv w t) (F' ζ) ζ := fun ζ ↦ by
    refine ((hasDerivAt_airySchrodingerEigenfun κ hn ζ).mul
      (hasDerivAt_deriv_airySchrodingerEigenfun hκ hn ζ)).congr_deriv ?_
    rw [← (hasDerivAt_airySchrodingerEigenfun κ hn ζ).deriv]; dsimp only [F', w]; ring
  have hint_kin := integrable_deriv_airySchrodingerEigenfun_sq hκ hn
  have hint_pot : Integrable (fun ζ : ℝ ↦ |ζ| * (w ζ) ^ 2) := by
    simpa only [pow_one, pow_two] using
      integrable_abs_pow_mul_airySchrodingerEigenfun_mul hκ 1 hn hn
  have hint_sq : Integrable (fun ζ : ℝ ↦ (w ζ) ^ 2) := by
    simpa only [pow_two] using integrable_airySchrodingerEigenfun_mul hκ hn hn
  have hint_kp : Integrable (fun ζ : ℝ ↦ (deriv w ζ) ^ 2 + κ * (|ζ| * (w ζ) ^ 2)) :=
    hint_kin.add (hint_pot.const_mul κ)
  obtain ⟨Cw, hCw, hbw⟩ := exists_abs_airySchrodingerEigenfun_le_exp_neg hκ n 1 zero_lt_one
  obtain ⟨Cdw, _, hbdw⟩ := exists_abs_deriv_airySchrodingerEigenfun_le_exp_neg hκ hn 1 zero_lt_one
  have ⟨htop, hbot⟩ := tendsto_zero_of_abs_le_exp_neg (f := fun t ↦ w t * deriv w t)
    (C := Cw * Cdw) zero_lt_two fun ζ ↦ mul_abs_le_exp_neg_two hCw.le (hbw ζ) (hbdw ζ)
  have hzero : ∫ ζ : ℝ, F' ζ = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hP_deriv
      (hint_kp.sub (hint_sq.const_mul (airySchrodingerEigenvalue κ n))) hbot htop
  have hsub := integral_sub hint_kp (hint_sq.const_mul (airySchrodingerEigenvalue κ n))
  have hadd := integral_add hint_kin (hint_pot.const_mul κ)
  dsimp only [F'] at hzero
  rw [hsub, hadd, integral_const_mul, integral_const_mul,
    integral_airySchrodingerEigenfun_sq hκ hn, mul_one] at hzero
  linarith

/-- Upper bound on the Dirichlet energy: `∫ (w_n')² ≤ airySchrodingerEigenvalue κ n`. -/
theorem integral_deriv_airySchrodingerEigenfun_sq_le {κ : ℝ} (hκ : 0 < κ) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫ ζ : ℝ, (deriv (airySchrodingerEigenfun κ n) ζ) ^ 2 ≤ airySchrodingerEigenvalue κ n := by
  have hpot : 0 ≤ κ * ∫ ζ : ℝ, |ζ| * (airySchrodingerEigenfun κ n ζ) ^ 2 :=
    mul_nonneg hκ.le (integral_nonneg fun _ ↦ by positivity)
  linarith [integral_deriv_airySchrodingerEigenfun_sq_add hκ hn]

/-! ### 6. Exponential and Polynomial Tail Decay of Truncated Inner Products -/

private lemma abs_intervalIntegral_sub_le_exp_neg {κ : ℝ} (hκ : 0 < κ) {j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) {Cj Ck : ℝ} (hCj : 0 ≤ Cj) (hCk : 0 ≤ Ck)
    (hbj : ∀ ζ : ℝ, |airySchrodingerEigenfun κ j ζ| ≤ Cj * Real.exp (-1 * |ζ|))
    (hbk : ∀ ζ : ℝ, |airySchrodingerEigenfun κ k ζ| ≤ Ck * Real.exp (-1 * |ζ|))
    {L : ℝ} (hL : 0 ≤ L) :
    |((∫ ζ in (-L)..L, airySchrodingerEigenfun κ j ζ * airySchrodingerEigenfun κ k ζ) -
        if j = k then 1 else 0)| ≤
      Cj * Ck * (∫ ζ : ℝ, Real.exp (-1 * |ζ|)) * Real.exp (-1 * L) := by
  set f : ℝ → ℝ := fun ζ ↦ airySchrodingerEigenfun κ j ζ * airySchrodingerEigenfun κ k ζ
  have hf : Integrable f := integrable_airySchrodingerEigenfun_mul hκ hj hk
  have hexp_int : Integrable (fun ζ : ℝ ↦ Real.exp (-1 * |ζ|)) :=
    integrable_exp_neg_mul_abs zero_lt_one
  have hsplit := integral_add_compl measurableSet_Ioc hf (s := Set.Ioc (-L) L)
  have hsub : (∫ ζ in (-L)..L, f ζ) - (if j = k then 1 else 0) =
      -(∫ ζ in (Set.Ioc (-L) L)ᶜ, f ζ) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← integral_airySchrodingerEigenfun_mul hκ hj hk]; linarith
  rw [hsub, abs_neg]
  have hle1 : |∫ ζ in (Set.Ioc (-L) L)ᶜ, f ζ| ≤ ∫ ζ in (Set.Ioc (-L) L)ᶜ, |f ζ| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := f)
  have hle2 : ∫ ζ in (Set.Ioc (-L) L)ᶜ, |f ζ| ≤
      ∫ ζ in (Set.Ioc (-L) L)ᶜ, Cj * Ck * Real.exp (-1 * L) * Real.exp (-1 * |ζ|) := by
    refine setIntegral_mono_on hf.norm.integrableOn
      (hexp_int.const_mul (Cj * Ck * Real.exp (-1 * L))).integrableOn
      measurableSet_Ioc.compl fun ζ hζ ↦ ?_
    have hL_le : L ≤ |ζ| := by
      simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hζ
      rcases hζ with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    dsimp only [f]; rw [abs_mul]
    calc |airySchrodingerEigenfun κ j ζ| * |airySchrodingerEigenfun κ k ζ|
        ≤ (Cj * Real.exp (-1 * |ζ|)) * (Ck * Real.exp (-1 * |ζ|)) :=
          mul_le_mul (hbj ζ) (hbk ζ) (abs_nonneg _) (by positivity)
      _ = Cj * Ck * Real.exp (-1 * |ζ|) * Real.exp (-1 * |ζ|) := by ring
      _ ≤ Cj * Ck * Real.exp (-1 * L) * Real.exp (-1 * |ζ|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (mul_nonneg hCj hCk))
            (Real.exp_pos _).le
  have hle3 : ∫ ζ in (Set.Ioc (-L) L)ᶜ, Cj * Ck * Real.exp (-1 * L) * Real.exp (-1 * |ζ|) ≤
      ∫ ζ : ℝ, Cj * Ck * Real.exp (-1 * L) * Real.exp (-1 * |ζ|) :=
    setIntegral_le_integral (hexp_int.const_mul _) (Eventually.of_forall fun _ ↦ by positivity)
  refine hle1.trans (hle2.trans (hle3.trans_eq ?_))
  rw [integral_const_mul]; ring

/-- **Exponential tail decay of truncated inner products**: for `κ > 0` and any mode cutoff `N`,
there exist `C > 0` and `γ > 0` such that the truncated inner products on `[-L, L]` (`L ≥ 0`)
of modes `j, k ∈ [1, N]` agree with `δ_{jk}` up to `C * exp (-γ * L)`. -/
theorem exists_abs_intervalIntegral_airySchrodingerEigenfun_sub_le {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ∃ C > 0, ∃ γ > 0, ∀ j ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 N, ∀ L ≥ 0,
      |((∫ ζ in (-L)..L, airySchrodingerEigenfun κ j ζ * airySchrodingerEigenfun κ k ζ) -
          if j = k then 1 else 0)| ≤ C * Real.exp (-γ * L) := by
  classical
  choose Cfun hCfun_pos hCfun_le using fun m : ℕ ↦
    exists_abs_airySchrodingerEigenfun_le_exp_neg hκ m 1 zero_lt_one
  set M : ℝ := 1 + ∑ m ∈ Finset.Icc 1 N, Cfun m
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun m _ ↦ (hCfun_pos m).le)
  set I₀ : ℝ := ∫ ζ : ℝ, Real.exp (-1 * |ζ|)
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨M ^ 2 * (I₀ + 1), by positivity, 1, zero_lt_one, fun j hj k hk L hL ↦ ?_⟩
  have hCj : Cfun j ≤ M :=
    (Finset.single_le_sum (fun m _ ↦ (hCfun_pos m).le) hj).trans (by dsimp only [M]; linarith)
  have hCk : Cfun k ≤ M :=
    (Finset.single_le_sum (fun m _ ↦ (hCfun_pos m).le) hk).trans (by dsimp only [M]; linarith)
  have h1 := abs_intervalIntegral_sub_le_exp_neg hκ (Finset.mem_Icc.mp hj).1
    (Finset.mem_Icc.mp hk).1 (hCfun_pos j).le (hCfun_pos k).le (hCfun_le j) (hCfun_le k) hL
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have hmul : Cfun j * Cfun k ≤ M ^ 2 := by
    rw [pow_two]; exact mul_le_mul hCj hCk (hCfun_pos k).le hM_pos.le
  calc Cfun j * Cfun k * I₀ ≤ M ^ 2 * I₀ := mul_le_mul_of_nonneg_right hmul hI₀
    _ ≤ M ^ 2 * (I₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M)

/-- **Polynomial tail decay of truncated inner products**: corollary giving a `C / L ^ p` error
bound on `[-L, L]` (`L ≥ 1`) for every `p : ℕ`. -/
theorem exists_abs_intervalIntegral_airySchrodingerEigenfun_sub_le_div_pow {κ : ℝ} (hκ : 0 < κ)
    (N p : ℕ) :
    ∃ C > 0, ∀ j ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 N, ∀ L ≥ 1,
      |((∫ ζ in (-L)..L, airySchrodingerEigenfun κ j ζ * airySchrodingerEigenfun κ k ζ) -
          if j = k then 1 else 0)| ≤ C / L ^ p := by
  obtain ⟨C₀, hC₀, γ, hγ, hbound⟩ :=
    exists_abs_intervalIntegral_airySchrodingerEigenfun_sub_le hκ N
  refine ⟨C₀ * ((p.factorial : ℝ) / γ ^ p), by positivity, fun j hj k hk L hL ↦ ?_⟩
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hexp : Real.exp (-γ * L) ≤ ((p.factorial : ℝ) / γ ^ p) / L ^ p := by
    rw [show -γ * L = -(γ * L) by ring, Real.exp_neg, le_div_iff₀ (pow_pos hL0 p),
      inv_mul_le_iff₀ (Real.exp_pos _)]
    simpa [mul_comm] using pow_le_factorial_div_mul_exp hγ p hL0.le
  calc |((∫ ζ in (-L)..L, airySchrodingerEigenfun κ j ζ * airySchrodingerEigenfun κ k ζ) -
          if j = k then 1 else 0)|
      ≤ C₀ * Real.exp (-γ * L) := hbound j hj k hk L hL0.le
    _ ≤ C₀ * (((p.factorial : ℝ) / γ ^ p) / L ^ p) := mul_le_mul_of_nonneg_left hexp hC₀.le
    _ = C₀ * ((p.factorial : ℝ) / γ ^ p) / L ^ p := by ring

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: the ground-state eigenfunction (`n = 1`, `κ = 1`) is nonzero at `0`. -/
theorem airySchrodingerEigenfun_one_one_zero_ne_zero :
    airySchrodingerEigenfun 1 1 0 ≠ 0 := by
  rw [airySchrodingerEigenfun_def, airySchrodingerUnnormEigenfun_def, airyHalfProfile_def]
  simp only [le_refl, ↓reduceIte, mul_zero, zero_sub]
  have hAi : airyAi (-airySpectralZero 1) ≠ 0 := by
    rcases airySpectralZero_dichotomy (n := 1) le_rfl with ⟨_, _, hne⟩ | ⟨he, _, _⟩
    · exact hne
    · exact ((Nat.not_even_iff_odd.mpr odd_one) he).elim
  exact mul_ne_zero (airySchrodingerNormConst_pos zero_lt_one le_rfl).ne' hAi

/-- Parity sharpness witness: the first excited eigenfunction (`n = 2`, `κ = 1`) vanishes at `0`. -/
theorem airySchrodingerEigenfun_one_two_zero :
    airySchrodingerEigenfun 1 2 0 = 0 :=
  airySchrodingerEigenfun_zero_of_even 1 (by omega) ⟨1, rfl⟩

/-- Non-degeneracy witness: the first excited eigenfunction (`n = 2`, `κ = 1`) has nonzero
derivative at `0`. -/
theorem deriv_airySchrodingerEigenfun_one_two_zero_ne_zero :
    deriv (airySchrodingerEigenfun 1 2) 0 ≠ 0 := by
  rw [(hasDerivAt_airySchrodingerEigenfun 1 (n := 2) (by omega) 0).deriv,
    (hasDerivAt_airySchrodingerUnnormEigenfun 1 (n := 2) (by omega) 0).deriv]
  simp only [le_refl, ↓reduceIte, one_rpow, one_mul, mul_zero, zero_sub]
  have hderiv : deriv airyAi (-airySpectralZero 2) ≠ 0 := by
    rcases airySpectralZero_dichotomy (n := 2) (by omega) with ⟨ho, _, _⟩ | ⟨_, _, hne⟩
    · exact ((Nat.not_odd_iff_even.mpr ⟨1, rfl⟩) ho).elim
    · exact hne
  exact mul_ne_zero (airySchrodingerNormConst_pos zero_lt_one (by omega)).ne' hderiv

end Real

end
