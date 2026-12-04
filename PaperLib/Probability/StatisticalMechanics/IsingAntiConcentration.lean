module

public import PaperLib.Probability.StatisticalMechanics.DobrushinComparison
public import PaperLib.Probability.StatisticalMechanics.DobrushinPoincare
public import PaperLib.Probability.StatisticalMechanics.IsingGlauber

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Ising Linear-Form Variance Bounds and Chatterjee's Dobrushin Concentration

Linear-form variance upper and lower bounds (anti-concentration variance estimates) for finite
Dobrushin Ising Gibbs laws, together with Chatterjee's exchangeable-pairs MGF and two-sided
subgaussian tail concentration inequalities under Dobrushin's contraction condition.

## Main declarations
* `ProbabilityTheory.l2Inner_sub_heatBathSite_mulVec_le_sq_finSiteOsc`,
  `ProbabilityTheory.finSiteOsc_isingAffine`, `ProbabilityTheory.ising_linear_variance_le`,
  `ProbabilityTheory.ising_linear_variance_ge`, `ProbabilityTheory.dobrushin_mgf_le_of_finSiteOsc`,
  `ProbabilityTheory.dobrushin_tail_le_of_finSiteOsc`, `ProbabilityTheory.ising_affine_mgf_le`,
  `ProbabilityTheory.ising_affine_concentration`,
  `ProbabilityTheory.ising_anti_concentration_fin_two_witness`.
-/

@[expose] public section
open scoped BigOperators Matrix
open Finset
namespace ProbabilityTheory

/-! ### 1. Algebraic, calculus, and single-site conditional-variance helpers -/
section Helpers
private lemma sq_sum_mul_le {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (u v : ι → ℝ) :
    (∑ i, w i * u i * v i) ^ 2 ≤ (∑ i, w i * u i ^ 2) * (∑ i, w i * v i ^ 2) := by
  have h1 (i : ι) : (√(w i) * u i) * (√(w i) * v i) = w i * u i * v i := by
    rw [show (√(w i) * u i) * (√(w i) * v i) = (√(w i) * √(w i)) * u i * v i by ring,
      Real.mul_self_sqrt (hw i)]
  simpa only [h1, mul_pow, Real.sq_sqrt (hw _)] using
    Finset.sum_mul_sq_le_sq_mul_sq univ (fun i ↦ √(w i) * u i) (fun i ↦ √(w i) * v i)

private lemma schur_bilinear_le {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {B : ℝ} (hrow : ∀ i, ∑ j, A i j ≤ B) (hcol : ∀ j, ∑ i, A i j ≤ B) (x : ι → ℝ) :
    ∑ i, ∑ j, x i * A i j * x j ≤ B * ∑ i, x i ^ 2 := by
  have h1 : ∑ i, ∑ j, A i j * x i ^ 2 ≤ B * ∑ i, x i ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun i _ ↦ by
      rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
  have h2 : ∑ i, ∑ j, A i j * x j ^ 2 ≤ B * ∑ j, x j ^ 2 := by
    rw [sum_comm, mul_sum]; exact sum_le_sum fun j _ ↦ by
      rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
  have h3 : 2 * ∑ i, ∑ j, x i * A i j * x j ≤
      (∑ i, ∑ j, A i j * x i ^ 2) + ∑ i, ∑ j, A i j * x j ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by nlinarith [hA i j, sq_nonneg (x i - x j)]
  linarith

private lemma schur_l2_sq_le {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {R : ℝ} (hR : 0 ≤ R) (hrow : ∀ i, ∑ j, A i j ≤ R) (hcol : ∀ j, ∑ i, A i j ≤ R) (x : ι → ℝ) :
    ∑ i, (∑ j, A i j * x j) ^ 2 ≤ R ^ 2 * ∑ j, x j ^ 2 := by
  have hstep (i : ι) : (∑ j, A i j * x j) ^ 2 ≤ R * ∑ j, A i j * x j ^ 2 := by
    have hcs := sq_sum_mul_le (fun j ↦ hA i j) x (fun _ ↦ 1); simp only [mul_one, one_pow] at hcs
    exact hcs.trans <| (mul_le_mul_of_nonneg_left (hrow i)
      (sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (sq_nonneg _))).trans_eq (mul_comm _ _)
  calc ∑ i, (∑ j, A i j * x j) ^ 2 ≤ ∑ i, R * ∑ j, A i j * x j ^ 2 := sum_le_sum fun i _ ↦ hstep i
    _ = R * ∑ j, (∑ i, A i j) * x j ^ 2 := by
          rw [← mul_sum, sum_comm]; congr 1; exact sum_congr rfl fun _ _ ↦ (sum_mul ..).symm
    _ ≤ R * ∑ j, R * x j ^ 2 := mul_le_mul_of_nonneg_left
          (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hR
    _ = R ^ 2 * ∑ j, x j ^ 2 := by rw [← mul_sum]; ring

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact hf0
  · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f f' hpos
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt) fun u _ ↦ hd u
    rw [eq_div_iff (sub_pos.mpr hpos).ne', sub_zero] at hce; nlinarith [hnn c hc.1.le]

private lemma cosh_le_cosh_of_abs_le {x y : ℝ} (hxy : |x| ≤ y) : Real.cosh x ≤ Real.cosh y := by
  rw [show Real.cosh x = Real.cosh |x| by
    rcases le_total 0 x with hx | hx <;> simp [abs_of_nonneg, abs_of_nonpos, hx],
    Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  have ha : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  have hab : Real.exp |x| ≤ Real.exp y := Real.exp_le_exp.mpr hxy
  have hmul : (Real.exp |x| + (Real.exp |x|)⁻¹) * (Real.exp |x| * Real.exp y) ≤
      (Real.exp y + (Real.exp y)⁻¹) * (Real.exp |x| * Real.exp y) := by
    field_simp [(Real.exp_pos |x|).ne', (Real.exp_pos y).ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (by nlinarith : 0 ≤ Real.exp |x| * Real.exp y - 1)]
  nlinarith [mul_pos (Real.exp_pos |x|) (Real.exp_pos y)]

private lemma abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hd (t : ℝ) : HasDerivAt Real.tanh ((Real.cosh t)⁻¹ ^ 2) t := by
    have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
    rw [show Real.sinh / Real.cosh = Real.tanh from
      funext fun u ↦ (Real.tanh_eq_sinh_div_cosh u).symm] at h
    exact h.congr_deriv (by
      field_simp [(Real.cosh_pos t).ne']; linarith [Real.cosh_sq_sub_sinh_sq t])
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt; · simp
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun t ↦ (Real.cosh t)⁻¹ ^ 2) hlt
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) fun t _ ↦ hd t
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hc
  rw [abs_sub_comm, abs_sub_comm x y, show Real.tanh y - Real.tanh x = (Real.cosh c)⁻¹ ^ 2 * (y - x)
    by linarith, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (sub_pos.mpr hlt)]
  exact mul_le_of_le_one_left (sub_pos.mpr hlt).le (by
    nlinarith [inv_le_one_of_one_le₀ (Real.one_le_cosh c), inv_nonneg.mpr (Real.cosh_pos c).le])

private lemma abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ (1 / 2 : ℝ) * |a - b| * (Real.exp a + Real.exp b) := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b, add_comm]; exact this b a (le_of_not_ge hba)
  set x : ℝ := a - b; have hx0 : 0 ≤ x := sub_nonneg.mpr hba
  let η : ℝ → ℝ := fun t ↦ 1 + (t - 1) * Real.exp t
  have hη (t : ℝ) (ht : 0 ≤ t) : 0 ≤ η t :=
    nonneg_of_hasDerivAt_nonneg (f := η) (f' := fun u ↦ u * Real.exp u) (by simp [η])
      (fun u ↦ ((((hasDerivAt_id u).sub_const 1).mul (Real.hasDerivAt_exp u)).const_add 1
        ).congr_deriv (by dsimp; ring)) (fun u hu ↦ mul_nonneg hu (Real.exp_pos u).le) ht
  let ψ : ℝ → ℝ := fun t ↦ (t / 2) * (Real.exp t + 1) - (Real.exp t - 1)
  have hψ : 0 ≤ ψ x := nonneg_of_hasDerivAt_nonneg (f := ψ) (f' := fun u ↦ (1 / 2 : ℝ) * η u)
    (by simp [ψ]) (fun u ↦ ((((hasDerivAt_id u).div_const 2).mul
      ((Real.hasDerivAt_exp u).add_const 1)).sub ((Real.hasDerivAt_exp u).sub_const 1)).congr_deriv
      (by dsimp [η]; ring)) (fun u hu ↦ mul_nonneg (by norm_num) (hη u hu)) hx0
  have hexp : Real.exp b * Real.exp x = Real.exp a := by
    rw [← Real.exp_add]; congr 1; dsimp [x]; ring
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)), abs_of_nonneg hx0]
  dsimp only [ψ] at hψ
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : Real.exp x - 1 ≤ (x / 2) * (Real.exp x + 1))
    (Real.exp_pos b).le]

private lemma sum_heatBathSite_mulVec {I : Type*} {Ξ : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (Ξ i)] [∀ i, DecidableEq (Ξ i)] {μ : (∀ i, Ξ i) → ℝ} (hμ_pos : ∀ z, 0 < μ z)
    (i : I) (φ : (∀ k, Ξ k) → ℝ) : ∑ z, μ z * (heatBathSite μ i *ᵥ φ) z = ∑ z, μ z * φ z := by
  have h1 := l2Inner_mulVec_eq (isReversibleMeasure_heatBathSite μ i) (fun _ ↦ 1) φ
  have hrow (z : ∀ k, Ξ k) : (heatBathSite μ i *ᵥ fun _ ↦ 1) z = 1 := by
    rw [heatBathSite_mulVec]; simp [sum_siteCondDist hμ_pos i z]
  simpa only [l2Inner_def, hrow, one_mul] using h1.symm

/-- On a Boolean product space, the single-site heat-bath conditional variance is bounded by
one quarter of the squared single-site oscillation:
$\langle f, (I - B_i^\mu) f \rangle_\mu \le \frac{1}{4}\,\delta_i(f)^2$. -/
theorem l2Inner_sub_heatBathSite_mulVec_le_sq_finSiteOsc {I : Type*} [Fintype I] [DecidableEq I]
    {μ : (I → Bool) → ℝ} (hμ_prob : IsProbDist μ) (hμ_pos : ∀ z, 0 < μ z)
    (f : (I → Bool) → ℝ) (i : I) :
    l2Inner μ f (f - heatBathSite μ i *ᵥ f) ≤ (1 / 4 : ℝ) * finSiteOsc f i ^ 2 := by
  rw [l2Inner_sub_heatBathSite_mulVec_eq_self μ i f,
    show l2Inner μ (f - heatBathSite μ i *ᵥ f) (f - heatBathSite μ i *ᵥ f) =
      ∑ z, μ z * (f z - (heatBathSite μ i *ᵥ f) z) ^ 2 by simp only [l2Inner_def, Pi.sub_apply, sq],
    ← sum_heatBathSite_mulVec hμ_pos i (fun z ↦ (f z - (heatBathSite μ i *ᵥ f) z) ^ 2)]
  refine (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ_pos z).le).trans_eq
    (by rw [← sum_mul, hμ_prob.sum_eq_one, one_mul])
  rw [heatBathSite_mulVec, Fintype.sum_bool]
  set p := siteCondDist μ i z true; set q := siteCondDist μ i z false
  set x := f (Function.update z i true); set y := f (Function.update z i false)
  have hpq : p + q = 1 := by simpa [Fintype.sum_bool] using sum_siteCondDist hμ_pos i z
  have hm (u : Bool) : (heatBathSite μ i *ᵥ f) (Function.update z i u) = p * x + q * y := by
    rw [heatBathSite_mulVec, Fintype.sum_bool]; simp [p, q, x, y]
  rw [hm true, hm false, show p * (x - (p * x + q * y)) ^ 2 + q * (y - (p * x + q * y)) ^ 2 =
    p * q * (x - y) ^ 2 by rw [show q = 1 - p by linarith]; ring]
  have hxy : |x - y| ≤ finSiteOsc f i := by
    simpa [x, y] using abs_sub_update_le_finSiteOsc f i (Function.update z i true) false
  exact mul_le_mul (by nlinarith [sq_nonneg (p - q), hpq])
    ((sq_abs (x - y)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hxy 2) (sq_nonneg _) (by norm_num)

/-- The single-site oscillation at site $i$ of an affine spin functional
$\sigma \mapsto \sum_{j \in V} a_j\,s(\sigma_j) + b$ equals $2\,|a_i|$. -/
theorem finSiteOsc_isingAffine {V : Type*} [Fintype V] [DecidableEq V] (a : V → ℝ) (b : ℝ) (i : V) :
    finSiteOsc (fun σ : V → Bool ↦ ∑ j : V, a j * isingSpin (σ j) + b) i = 2 * |a i| := by
  let f : (V → Bool) → ℝ := fun σ ↦ ∑ j : V, a j * isingSpin (σ j) + b
  have hdiff (σ : V → Bool) (u : Bool) :
      f σ - f (Function.update σ i u) = a i * (isingSpin (σ i) - isingSpin u) := by
    simp only [f, add_sub_add_right_eq_sub, ← sum_sub_distrib]
    rw [Fintype.sum_eq_single i (fun j hji ↦ by simp [hji]), Function.update_self]; ring
  refine le_antisymm (finSiteOsc_le_of_forall (by positivity) fun σ u ↦ by
    rw [hdiff, abs_mul, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    cases σ i <;> cases u <;> simp <;> norm_num) ?_
  have hlow := abs_sub_update_le_finSiteOsc f i (fun _ ↦ true) false
  rw [hdiff, isingSpin_true, isingSpin_false, show (1 : ℝ) - -1 = 2 by norm_num, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm] at hlow; exact hlow
end Helpers

/-! ### 2. Linear-form variance upper and lower bounds for Dobrushin Ising models -/
section IsingLinearVariance
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma dobrushinMatrix_ising_row_col_le {J : Matrix V V ℝ} (hJ_symm : J.IsSymm)
    (hJ_diag : ∀ i, J i i = 0) (h : V → ℝ) {α : ℝ} (hJ_row : ∀ i, ∑ j, |J i j| ≤ α) :
    (∀ i, ∑ j, dobrushinMatrix (isingGibbsVec 1 J h) i j ≤ α) ∧
      ∀ j, ∑ i, dobrushinMatrix (isingGibbsVec 1 J h) i j ≤ α :=
  ⟨fun i ↦ (sum_le_sum fun j _ ↦ dobrushinMatrix_isingGibbsVec_le hJ_symm (hJ_diag i) h j).trans
      (hJ_row i),
    fun j ↦ (sum_le_sum fun i _ ↦ (dobrushinMatrix_isingGibbsVec_le hJ_symm (hJ_diag i) h j
      ).trans_eq (congrArg abs (hJ_symm.apply j i))).trans (hJ_row j)⟩

private lemma sum_sq_finSiteOsc_isingAffine (a : V → ℝ) (b : ℝ) :
    ∑ i : V, finSiteOsc (fun σ : V → Bool ↦ ∑ j : V, a j * isingSpin (σ j) + b) i ^ 2 =
      4 * ∑ i : V, a i ^ 2 := by
  rw [mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [finSiteOsc_isingAffine, mul_pow, sq_abs]; norm_num

/-- Upper variance bound for linear spin functionals under a Dobrushin Ising Gibbs law:
$\mathrm{Var}_\mu\bigl(\sum_i a_i s(\sigma_i)\bigr) \le (1 - \alpha)^{-1} \sum_i a_i^2$
whenever $J$ is symmetric with zero diagonal and $\sum_j |J_{i, j}| \le \alpha < 1$. -/
theorem ising_linear_variance_le {J : Matrix V V ℝ} (hJ_symm : J.IsSymm)
    (hJ_diag : ∀ i, J i i = 0) (h : V → ℝ) {α : ℝ} (hα : α < 1)
    (hJ_row : ∀ i, ∑ j, |J i j| ≤ α) (a : V → ℝ) :
    ∑ σ : V → Bool, isingGibbsVec 1 J h σ * (∑ i, a i * isingSpin (σ i)) ^ 2 -
        (∑ σ : V → Bool, isingGibbsVec 1 J h σ * (∑ i, a i * isingSpin (σ i))) ^ 2 ≤
      (1 - α)⁻¹ * ∑ i, a i ^ 2 := by
  set μ := isingGibbsVec 1 J h; let f : (V → Bool) → ℝ := fun σ ↦ ∑ i, a i * isingSpin (σ i)
  have hcov := (le_abs_self _).trans <| follmer_covariance_estimate (isProbDist_isingGibbsVec 1 J h)
    (isingGibbsVec_pos 1 J h) hα (dobrushinMatrix_ising_row_col_le hJ_symm hJ_diag h hJ_row).1 f f
  have hosc (i : V) : finSiteOsc f i = 2 * |a i| := by simpa [f] using finSiteOsc_isingAffine a 0 i
  set D := dobrushinResolvent (dobrushinMatrix μ)
  have hquad : (1 / 4 : ℝ) * ∑ i, ∑ k, finSiteOsc f i * D i k * finSiteOsc f k =
      ∑ i, ∑ k, |a i| * D i k * |a k| := by
    simp only [hosc, mul_sum]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have hschur := schur_bilinear_le (dobrushinResolvent_nonneg (dobrushinMatrix_nonneg μ))
    (dobrushinResolvent_ising_row_sum_le hJ_symm hJ_diag h hα hJ_row)
    (dobrushinResolvent_ising_col_sum_le hJ_symm hJ_diag h hα hJ_row) (fun i ↦ |a i|)
  simp only [sq_abs] at hschur
  rw [show ∑ σ, μ σ * f σ ^ 2 - (∑ σ, μ σ * f σ) ^ 2 =
      ∑ σ, μ σ * f σ * f σ - (∑ σ, μ σ * f σ) * (∑ σ, μ σ * f σ) by
    rw [sq]; exact congrArg (· - _) (sum_congr rfl fun _ _ ↦ by ring)]
  linarith

private lemma ising_score_osc_le {J : Matrix V V ℝ} (hJ_symm : J.IsSymm) (h a : V → ℝ) (k : V) :
    finSiteOsc (fun σ : V → Bool ↦
        ∑ i, a i * (isingSpin (σ i) - Real.tanh (isingLocalField J h i σ))) k ≤
      2 * (|a k| + ∑ i, |J k i| * |a i|) := by
  let m := isingLocalField J h; refine finSiteOsc_le_of_forall (by positivity) fun σ u ↦ ?_
  set σ' := Function.update σ k u
  have hsp : |isingSpin (σ k) - isingSpin u| ≤ 2 := by cases σ k <;> cases u <;> simp <;> norm_num
  have hdiff : (∑ i, a i * (isingSpin (σ i) - Real.tanh (m i σ))) -
      (∑ i, a i * (isingSpin (σ' i) - Real.tanh (m i σ'))) =
      a k * (isingSpin (σ k) - isingSpin u) -
        ∑ i, a i * (Real.tanh (m i σ) - Real.tanh (m i σ')) := by
    have hs : ∑ i, a i * (isingSpin (σ i) - isingSpin (σ' i)) =
        a k * (isingSpin (σ k) - isingSpin u) := by
      rw [Fintype.sum_eq_single k (fun i hik ↦ by simp [σ', hik])]; simp [σ']
    rw [← hs, ← sum_sub_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  have h1 : |a k * (isingSpin (σ k) - isingSpin u)| ≤ 2 * |a k| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hsp (abs_nonneg _)
  have h2 : |∑ i, a i * (Real.tanh (m i σ) - Real.tanh (m i σ'))| ≤ 2 * ∑ i, |J k i| * |a i| := by
    rw [mul_sum]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    have hm : m i σ - m i σ' = J i k * (isingSpin (σ k) - isingSpin u) := by
      simp only [m, σ', isingLocalField_def, add_sub_add_right_eq_sub, ← sum_sub_distrib]
      rw [Fintype.sum_eq_single k (fun j hjk ↦ by simp [hjk]), Function.update_self]; ring
    have hth : |Real.tanh (m i σ) - Real.tanh (m i σ')| ≤ 2 * |J k i| := by
      refine (abs_tanh_sub_le _ _).trans ?_; rw [hm, abs_mul, hJ_symm.apply i k, mul_comm]
      exact mul_le_mul_of_nonneg_right hsp (abs_nonneg _)
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hth (abs_nonneg _)).trans_eq (by ring)
  rw [hdiff]; linarith [abs_sub (a k * (isingSpin (σ k) - isingSpin u))
    (∑ i, a i * (Real.tanh (m i σ) - Real.tanh (m i σ')))]

private lemma ising_linear_score_cov {J : Matrix V V ℝ} (hJ_symm : J.IsSymm)
    (hJ_diag : ∀ i, J i i = 0) (h a : V → ℝ) :
    let μ := isingGibbsVec 1 J h
    let f : (V → Bool) → ℝ := fun σ ↦ ∑ i, a i * isingSpin (σ i)
    let g : (V → Bool) → ℝ :=
      fun σ ↦ ∑ i, a i * (isingSpin (σ i) - Real.tanh (isingLocalField J h i σ))
    (∑ σ, μ σ * g σ = 0) ∧
      ∑ σ, μ σ * (f σ - ∑ τ, μ τ * f τ) * g σ =
        ∑ i, a i ^ 2 * ∑ σ, μ σ * (Real.cosh (isingLocalField J h i σ))⁻¹ ^ 2 := by
  intro μ f g; have hμ_pos : ∀ σ, 0 < μ σ := isingGibbsVec_pos 1 J h
  let m := isingLocalField J h
  let r : V → (V → Bool) → ℝ := fun i σ ↦ isingSpin (σ i) - Real.tanh (m i σ)
  have hcond (i : V) (σ : V → Bool) :
      ∑ u, siteCondDist μ i σ u * (isingSpin u - Real.tanh (m i σ)) = 0 := by
    have he : ∑ u, siteCondDist μ i σ u * isingSpin u = Real.tanh (m i σ) :=
      ising_cond_expect_spin_eq_tanh hJ_symm (hJ_diag i) h σ
    simp only [mul_sub, sum_sub_distrib, he, ← sum_mul, sum_siteCondDist hμ_pos i σ,
      one_mul, sub_self]
  have hg_mean : ∑ σ, μ σ * g σ = 0 := by
    rw [show ∑ σ, μ σ * g σ = ∑ i, a i * ∑ σ, μ σ * r i σ by
      simp only [g, mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]
    refine sum_eq_zero fun i _ ↦ ?_; rw [← sum_heatBathSite_mulVec hμ_pos i (r i)]
    simp only [heatBathSite_mulVec, r, m, Function.update_self,
      isingLocalField_update_self (hJ_diag i), hcond i, mul_zero, sum_const_zero]
  refine ⟨hg_mean, ?_⟩
  rw [show ∑ σ, μ σ * (f σ - ∑ τ, μ τ * f τ) * g σ =
        (∑ σ, μ σ * f σ * g σ) - (∑ τ, μ τ * f τ) * ∑ σ, μ σ * g σ by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring,
    hg_mean, mul_zero, sub_zero,
    show ∑ σ, μ σ * f σ * g σ = ∑ i, ∑ j, a j * a i * ∑ σ, μ σ * (isingSpin (σ j) * r i σ) by
      simp only [f, g, mul_sum, sum_mul]; rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_
      rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]
  refine sum_congr rfl fun i _ ↦ ?_; rw [Fintype.sum_eq_single i]
  · rw [← sq, ← sum_heatBathSite_mulVec hμ_pos i (fun σ ↦ isingSpin (σ i) * r i σ)]
    refine congrArg (a i ^ 2 * ·) <| sum_congr rfl fun σ _ ↦ congrArg (μ σ * ·) ?_
    rw [heatBathSite_mulVec]; simp only [r, m, Function.update_self,
      isingLocalField_update_self (hJ_diag i)]
    rw [show ∑ u, siteCondDist μ i σ u * (isingSpin u * (isingSpin u - Real.tanh (m i σ))) =
        (∑ u, siteCondDist μ i σ u * (isingSpin u - Real.tanh (m i σ)) ^ 2) +
          Real.tanh (m i σ) * ∑ u, siteCondDist μ i σ u * (isingSpin u - Real.tanh (m i σ)) by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring,
      hcond i σ, mul_zero, add_zero]
    exact ising_cond_var_spin_eq_sech_sq hJ_symm (hJ_diag i) h σ
  · intro j hji; rw [← sum_heatBathSite_mulVec hμ_pos i (fun σ ↦ isingSpin (σ j) * r i σ)]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun σ _ ↦ mul_eq_zero_of_right _ ?_)
    rw [heatBathSite_mulVec]; simp only [r, m, Function.update_self, Function.update_of_ne hji,
      isingLocalField_update_self (hJ_diag i)]
    rw [show ∑ u, siteCondDist μ i σ u * (isingSpin (σ j) * (isingSpin u - Real.tanh (m i σ))) =
        isingSpin (σ j) * ∑ u, siteCondDist μ i σ u * (isingSpin u - Real.tanh (m i σ)) by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, hcond i σ, mul_zero]

/-- Lower variance bound (anti-concentration variance estimate) for linear spin functionals
under a Dobrushin Ising Gibbs law with bounded external field $|h_i| \le M$:
$\mathrm{Var}_\mu\bigl(\sum_i a_i s(\sigma_i)\bigr) \ge
\frac{1 - \alpha}{(1 + \alpha)^2}\,\cosh(\alpha + M)^{-4}\sum_i a_i^2$. -/
theorem ising_linear_variance_ge {J : Matrix V V ℝ} (hJ_symm : J.IsSymm)
    (hJ_diag : ∀ i, J i i = 0) (h : V → ℝ) {α M : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hJ_row : ∀ i, ∑ j, |J i j| ≤ α) (hh : ∀ i, |h i| ≤ M) (a : V → ℝ) :
    ((1 - α) / (1 + α) ^ 2) * (Real.cosh (α + M))⁻¹ ^ 4 * ∑ i, a i ^ 2 ≤
      ∑ σ : V → Bool, isingGibbsVec 1 J h σ * (∑ i, a i * isingSpin (σ i)) ^ 2 -
        (∑ σ : V → Bool, isingGibbsVec 1 J h σ * (∑ i, a i * isingSpin (σ i))) ^ 2 := by
  have h1α : 0 < 1 + α := by linarith
  set μ := isingGibbsVec 1 J h; have hμ_prob : IsProbDist μ := isProbDist_isingGibbsVec 1 J h
  have hμ_pos : ∀ σ, 0 < μ σ := isingGibbsVec_pos 1 J h
  let f : (V → Bool) → ℝ := fun σ ↦ ∑ i, a i * isingSpin (σ i)
  set mf : ℝ := ∑ σ, μ σ * f σ; let f0 : (V → Bool) → ℝ := fun σ ↦ f σ - mf
  rw [show ∑ σ, μ σ * f σ ^ 2 - mf ^ 2 = ∑ σ, μ σ * f0 σ ^ 2 by
    have : ∑ σ, μ σ * f0 σ ^ 2 = (∑ σ, μ σ * f σ ^ 2) - 2 * mf * (∑ σ, μ σ * f σ) +
        mf ^ 2 * ∑ σ, μ σ := by
      simp only [f0, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [this, hμ_prob.sum_eq_one]; dsimp only [mf]; ring]
  have hvarf_nn : 0 ≤ ∑ σ, μ σ * f0 σ ^ 2 :=
    sum_nonneg fun σ _ ↦ mul_nonneg (hμ_pos σ).le (sq_nonneg _)
  by_cases hV : Nonempty V
  · let g : (V → Bool) → ℝ :=
      fun σ ↦ ∑ i, a i * (isingSpin (σ i) - Real.tanh (isingLocalField J h i σ))
    obtain ⟨hg_mean, hcov_fg⟩ := ising_linear_score_cov hJ_symm hJ_diag h a
    set η : ℝ := (Real.cosh (α + M))⁻¹ ^ 2
    have hcov_ge : η * ∑ i, a i ^ 2 ≤ ∑ σ, μ σ * f0 σ * g σ := by
      rw [hcov_fg, mul_sum]; refine sum_le_sum fun i _ ↦ ?_; rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ((by rw [← sum_mul, hμ_prob.sum_eq_one, one_mul] :
        η = ∑ σ, μ σ * η).trans_le (sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (by
          have hf : |isingLocalField J h i σ| ≤ α + M := by
            rw [isingLocalField_def]
            have : ∑ j, |J i j * isingSpin (σ j)| = ∑ j, |J i j| :=
              sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_isingSpin, mul_one]
            linarith [abs_add_le (∑ j, J i j * isingSpin (σ j)) (h i),
              abs_sum_le_sum_abs (fun j ↦ J i j * isingSpin (σ j)) univ, hh i, hJ_row i]
          exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos _).le)
            (inv_anti₀ (Real.cosh_pos _) (cosh_le_cosh_of_abs_le hf)) 2)
          (hμ_pos σ).le)) (sq_nonneg _)
    have hvar_g_le : (1 - α) * ∑ σ, μ σ * g σ ^ 2 ≤ (1 + α) ^ 2 * ∑ i, a i ^ 2 := by
      let A : Matrix V V ℝ := Matrix.of fun k i ↦ |J k i|
      have hA_col (i : V) : ∑ k, A k i ≤ α := (sum_congr rfl fun k _ ↦
        congrArg abs (hJ_symm.apply i k)).trans_le (hJ_row i)
      have hperron : Matrix.perronRoot (dobrushinMatrix μ) ≤ α := perronRoot_le_of_row_sum_le
        (dobrushinMatrix_nonneg μ) (dobrushinMatrix_ising_row_col_le hJ_symm hJ_diag h hJ_row).1
      have hpoinc := wu_dobrushin_poincare hμ_prob hμ_pos g
      rw [show l2Inner μ g g - l2Inner μ g (fun _ ↦ 1) ^ 2 = ∑ σ, μ σ * g σ ^ 2 by
        rw [show l2Inner μ g (fun _ ↦ 1) = 0 by simpa only [l2Inner_def, mul_one] using hg_mean,
          zero_pow two_ne_zero, sub_zero, l2Inner_def]; exact sum_congr rfl fun _ _ ↦ by ring]
        at hpoinc
      have hdir : ∑ k, l2Inner μ g (g - heatBathSite μ k *ᵥ g) ≤
          ∑ k, (|a k| + ∑ i, A k i * |a i|) ^ 2 := sum_le_sum fun k _ ↦
        (l2Inner_sub_heatBathSite_mulVec_le_sq_finSiteOsc hμ_prob hμ_pos g k).trans <| by
          have := pow_le_pow_left₀ (finSiteOsc_nonneg g k) (ising_score_osc_le hJ_symm h a k) 2
          simp only [A, Matrix.of_apply]; linarith
      have hbil := schur_bilinear_le (A := A) (fun _ _ ↦ abs_nonneg _) hJ_row hA_col (fun i ↦ |a i|)
      have hl2 := schur_l2_sq_le (A := A) (fun _ _ ↦ abs_nonneg _) hα0 hJ_row hA_col (fun i ↦ |a i|)
      simp only [sq_abs] at hbil hl2
      have hsum_sq : ∑ k, (|a k| + ∑ i, A k i * |a i|) ^ 2 = (∑ k, a k ^ 2) +
          2 * (∑ k, ∑ i, |a k| * A k i * |a i|) + ∑ k, (∑ i, A k i * |a i|) ^ 2 := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ ?_
        have hm : ∑ i, |a k| * A k i * |a i| = |a k| * ∑ i, A k i * |a i| := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
        rw [hm]; nlinarith [sq_abs (a k)]
      linarith [mul_le_mul_of_nonneg_right (by linarith : 1 - α ≤ 1 -
        Matrix.perronRoot (dobrushinMatrix μ))
        (sum_nonneg fun σ (_ : σ ∈ univ) ↦ mul_nonneg (hμ_pos σ).le (sq_nonneg (g σ)))]
    set S : ℝ := ∑ i, a i ^ 2
    rcases eq_or_lt_of_le (sum_nonneg fun i (_ : i ∈ univ) ↦ sq_nonneg (a i)) with hS0 | hS_pos
    · rw [show S = 0 from hS0.symm, mul_zero]; exact hvarf_nn
    · have hsq := (pow_le_pow_left₀ (by positivity) hcov_ge 2).trans
        (sq_sum_mul_le (fun σ ↦ (hμ_pos σ).le) f0 g)
      have hmul1 : (1 - α) * (η * S) ^ 2 ≤ (∑ σ, μ σ * f0 σ ^ 2) * ((1 + α) ^ 2 * S) :=
        (by linarith [mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 1 - α)] :
          (1 - α) * (η * S) ^ 2 ≤ (∑ σ, μ σ * f0 σ ^ 2) * ((1 - α) * ∑ σ, μ σ * g σ ^ 2)).trans
          (mul_le_mul_of_nonneg_left hvar_g_le hvarf_nn)
      rw [show (Real.cosh (α + M))⁻¹ ^ 4 = η ^ 2 by dsimp only [η]; ring,
        div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos h1α)]
      exact le_of_mul_le_mul_right (by nlinarith) hS_pos
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp only [Fintype.sum_empty, mul_zero]; exact hvarf_nn
end IsingLinearVariance

/-! ### 3. Chatterjee's exchangeable-pairs MGF and tail bounds under Dobrushin's condition -/
section ChatterjeeDobrushin
private lemma pow_matrix_nonneg {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : ∀ (k : ℕ) (i j : I), 0 ≤ (M ^ k) i j
  | 0, i, j => by by_cases hij : i = j <;> simp [hij]
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun l _ ↦ mul_nonneg (pow_matrix_nonneg hM k i l) (hM l j)

private lemma one_sub_mul_sum_range_pow {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (K : ℕ) : (1 - M) * ∑ k ∈ range K, M ^ k = 1 - M ^ K := by
  induction K with | zero => simp | succ K ih =>
    rw [sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel

private lemma finSiteOsc_pow_heatBathScan_le {I : Type*} {Ξ : I → Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [∀ i, Fintype (Ξ i)] [∀ i, DecidableEq (Ξ i)]
    {μ : (∀ i, Ξ i) → ℝ} (hμ_pos : ∀ z, 0 < μ z) (g : (∀ i, Ξ i) → ℝ) :
    let n : ℝ := (Fintype.card I : ℝ)
    let M : Matrix I I ℝ := (1 - n⁻¹) • (1 : Matrix I I ℝ) + n⁻¹ • (dobrushinMatrix μ)ᵀ
    (∀ i j, 0 ≤ M i j) ∧ ∀ (k : ℕ) (j : I),
      finSiteOsc ((heatBathScan μ ^ k) *ᵥ g) j ≤ ((M ^ k) *ᵥ finSiteOsc g) j := by
  intro n M; have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hM_nn (i j : I) : 0 ≤ M i j := by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
      smul_eq_mul]; split_ifs with hij
    · subst hij; simp only [mul_one, dobrushinMatrix_diag, mul_zero, add_zero]
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos))
    · simp only [mul_zero, zero_add]
      exact mul_nonneg (inv_nonneg.mpr hn_pos.le) (dobrushinMatrix_nonneg μ j i)
  have hstep (h : (∀ i, Ξ i) → ℝ) (j : I) :
      finSiteOsc (heatBathScan μ *ᵥ h) j ≤ (M *ᵥ finSiteOsc h) j := by
    have h1 : finSiteOsc (heatBathScan μ *ᵥ h) j ≤
        n⁻¹ * ∑ i : I, finSiteOsc (heatBathSite μ i *ᵥ h) j := by
      rw [show heatBathScan μ *ᵥ h = n⁻¹ • ∑ i : I, (heatBathSite μ i *ᵥ h) by
          ext z; simp [n, heatBathScan_mulVec],
        finSiteOsc_smul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      exact mul_le_mul_of_nonneg_left (finSiteOsc_sum_le univ _ j) (inv_nonneg.mpr hn_pos.le)
    have h2 : ∑ i : I, finSiteOsc (heatBathSite μ i *ᵥ h) j ≤ ∑ i : I,
        ((if i = j then (0 : ℝ) else finSiteOsc h j) + dobrushinMatrix μ i j * finSiteOsc h i) :=
      sum_le_sum fun i _ ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · simp only [hij, ↓reduceIte]; exact finSiteOsc_heatBathSite_of_ne hμ_pos h (Ne.symm hij)
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hn_pos.le)).trans_eq ?_)
    rw [sum_add_distrib, show ∑ i : I, (if i = j then (0 : ℝ) else finSiteOsc h j) =
      (n - 1) * finSiteOsc h j by
        rw [sum_ite, sum_const_zero, zero_add, show (univ.filter fun i ↦ ¬i = j) = univ.erase j by
          ext; simp, sum_const, card_erase_of_mem (mem_univ j), card_univ, nsmul_eq_mul,
          Nat.cast_sub Fintype.card_pos, Nat.cast_one]]
    simp only [M, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.transpose_apply, smul_eq_mul, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ↓reduceIte, mul_assoc, ← mul_sum]; field_simp [hn_pos.ne']
  refine ⟨hM_nn, fun k ↦ ?_⟩; induction k with
  | zero => intro j; simp
  | succ k ih =>
    intro j; rw [pow_succ' (heatBathScan μ) k, pow_succ' M k, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    exact (hstep ((heatBathScan μ ^ k) *ᵥ g) j).trans <|
      sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (ih l) (hM_nn j l)

private lemma chatterjee_exchangeable_le {ι : Type*} [Fintype ι] {μ : ι → ℝ} {P : Matrix ι ι ℝ}
    (hμ : ∀ z, 0 ≤ μ z) (hP_nn : ∀ z w, 0 ≤ P z w) (hP_rev : IsReversibleMeasure P μ)
    {F : ι → ι → ℝ} (hF_anti : ∀ z w, F w z = -F z w) {g : ι → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    ∑ z, μ z * (∑ w, P z w * F z w) * Real.exp (t * g z) ≤
      (t / 2) * ∑ z, μ z * Real.exp (t * g z) * ∑ w, P z w * |g z - g w| * |F z w| := by
  let e : ι → ℝ := fun z ↦ Real.exp (t * g z)
  let W : ι → ι → ℝ := fun z w ↦ μ z * P z w * |g z - g w| * |F z w|
  have hanti : 2 * ∑ z, μ z * (∑ w, P z w * F z w) * e z =
      ∑ z, ∑ w, μ z * P z w * F z w * (e z - e w) := by
    have hA : ∑ z, μ z * (∑ w, P z w * F z w) * e z = ∑ z, ∑ w, μ z * P z w * F z w * e z :=
      sum_congr rfl fun _ _ ↦ by rw [mul_sum, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    have hB : ∑ z, ∑ w, μ z * P z w * F z w * e w = -(∑ z, ∑ w, μ z * P z w * F z w * e z) := by
      rw [sum_comm, ← sum_neg_distrib]; refine sum_congr rfl fun z _ ↦ ?_
      rw [← sum_neg_distrib]; exact sum_congr rfl fun w _ ↦ by rw [hP_rev z w, hF_anti w z]; ring
    rw [hA]; simp only [mul_sub, sum_sub_distrib]; linarith
  have h1 : ∑ z, ∑ w, μ z * P z w * F z w * (e z - e w) ≤
      ∑ z, ∑ w, (t / 2) * W z w * (e z + e w) := sum_le_sum fun z _ ↦ sum_le_sum fun w _ ↦ by
    have hfe : F z w * (e z - e w) ≤ |F z w| * ((1 / 2 : ℝ) * (t * |g z - g w|) * (e z + e w)) :=
      (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
        (mul_le_mul_of_nonneg_left (abs_exp_sub_exp_le _ _) (abs_nonneg _)).trans_eq
          (by rw [← mul_sub, abs_mul, abs_of_nonneg ht])
    have := mul_le_mul_of_nonneg_left hfe (mul_nonneg (hμ z) (hP_nn z w)); dsimp only [W]; linarith
  have hsym : ∑ z, ∑ w, W z w * e w = ∑ z, ∑ w, W z w * e z := by
    rw [sum_comm]; exact sum_congr rfl fun z _ ↦ sum_congr rfl fun w _ ↦ by
      dsimp only [W]; rw [hP_rev z w, abs_sub_comm (g w), hF_anti w z, abs_neg]
  have h2 : ∑ z, ∑ w, (t / 2) * W z w * (e z + e w) =
      2 * ((t / 2) * ∑ z, μ z * e z * ∑ w, P z w * |g z - g w| * |F z w|) := by
    rw [show ∑ z, ∑ w, (t / 2) * W z w * (e z + e w) =
        (t / 2) * ((∑ z, ∑ w, W z w * e z) + ∑ z, ∑ w, W z w * e w) by
          simp only [mul_add, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring,
      hsym, ← two_mul, mul_left_comm]
    congr 2; exact sum_congr rfl fun _ _ ↦ by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by dsimp only [W]; ring
  linarith

private lemma chatterjee_mgf_deriv_le {I : Type*} {Ξ : I → Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [∀ i, Fintype (Ξ i)]
    {μ : (∀ i, Ξ i) → ℝ} (hμ_prob : IsProbDist μ) (hμ_pos : ∀ z, 0 < μ z)
    {α : ℝ} (hα : α < 1) (hrow : ∀ i, ∑ j, dobrushinMatrix μ i j ≤ α)
    (hcol : ∀ j, ∑ i, dobrushinMatrix μ i j ≤ α)
    {g : (∀ i, Ξ i) → ℝ} (hg_mean : ∑ z, μ z * g z = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∑ z, μ z * g z * Real.exp (t * g z) ≤
      t * ((∑ i, finSiteOsc g i ^ 2) / (2 * (1 - α))) * ∑ z, μ z * Real.exp (t * g z) := by
  classical
  set C := dobrushinMatrix μ; set D := dobrushinResolvent C; set P := heatBathScan μ
  set n : ℝ := (Fintype.card I : ℝ); set δ := finSiteOsc g
  set V : ℝ := (∑ i, δ i ^ 2) / (2 * (1 - α))
  let e : (∀ i, Ξ i) → ℝ := fun z ↦ Real.exp (t * g z); set m : ℝ := ∑ z, μ z * e z
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge : 1 ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hα0 : 0 ≤ α := by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    exact (sum_nonneg fun j _ ↦ dobrushinMatrix_nonneg μ i₀ j).trans (hrow i₀)
  set M : Matrix I I ℝ := (1 - n⁻¹) • (1 : Matrix I I ℝ) + n⁻¹ • Cᵀ
  obtain ⟨hM_nn, hosc_pow⟩ := finSiteOsc_pow_heatBathScan_le hμ_pos g
  set q : ℝ := 1 - (1 - α) / n
  have hq0 : 0 ≤ q := by linarith [(div_le_one hn_pos).mpr (by linarith : 1 - α ≤ n)]
  have hq1 : q < 1 := by linarith [div_pos (by linarith : 0 < 1 - α) hn_pos]
  have hsum_Mk : ∀ k : ℕ, ∑ j, ((M ^ k) *ᵥ δ) j ≤ q ^ k * ∑ j, δ j := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ' M k, ← Matrix.mulVec_mulVec, pow_succ' q k, mul_assoc]
      have hM_col (j : I) : ∑ i, M i j ≤ q := by
        simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
          smul_eq_mul, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
          ↓reduceIte, ← mul_sum]; dsimp only [q]; rw [div_eq_inv_mul]
        linarith [mul_le_mul_of_nonneg_left (hrow j) (inv_nonneg.mpr hn_pos.le)]
      calc ∑ i, (M *ᵥ ((M ^ k) *ᵥ δ)) i = ∑ j, (∑ i, M i j) * ((M ^ k) *ᵥ δ) j := by
              simp only [Matrix.mulVec, dotProduct]; rw [sum_comm]
              exact sum_congr rfl fun _ _ ↦ (sum_mul ..).symm
        _ ≤ q * ∑ j, ((M ^ k) *ᵥ δ) j := by
              rw [mul_sum]; exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hM_col j)
                (sum_nonneg fun l _ ↦ mul_nonneg (pow_matrix_nonneg hM_nn k j l)
                  (finSiteOsc_nonneg g l))
        _ ≤ q * (q ^ k * ∑ j, δ j) := mul_le_mul_of_nonneg_left ih hq0
  have hsum_M_le (K : ℕ) (k i : I) : (∑ s ∈ range K, M ^ s) k i ≤ n * D i k := by
    have hDT_inv : (n • Dᵀ) * (1 - M) = 1 := by
      rw [show 1 - M = n⁻¹ • (1 - Cᵀ) by
          ext a b; simp only [M, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul]; by_cases hab : a = b; · simp [hab]; ring
          · simp [hab],
        smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      simpa only [D, dobrushinResolvent_transpose] using
        dobrushinResolvent_mul_one_sub (C := Cᵀ) (fun a b ↦ dobrushinMatrix_nonneg μ b a) hα hcol
    have hSK : ∑ s ∈ range K, M ^ s = n • Dᵀ - (n • Dᵀ) * M ^ K := by
      rw [← one_mul (∑ s ∈ range K, M ^ s), ← hDT_inv, Matrix.mul_assoc, one_sub_mul_sum_range_pow,
        mul_sub, mul_one]
    have hrem_nn : 0 ≤ ((n • Dᵀ) * M ^ K) k i := sum_nonneg fun l _ ↦ mul_nonneg
      (mul_nonneg hn_pos.le (dobrushinResolvent_nonneg (dobrushinMatrix_nonneg μ) l k))
      (pow_matrix_nonneg hM_nn K l i)
    have he := congrFun (congrFun hSK k) i
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] at he
    linarith
  have hP_stoch : IsStochasticMatrix P := isStochasticMatrix_heatBathScan hμ_pos
  have hP_rev : IsReversibleMeasure P μ := isReversibleMeasure_heatBathScan μ
  have hstat : ∀ k : ℕ, μ ᵥ* P ^ k = μ := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hP_rev.isStationaryMeasure hP_stoch]
  have hbdK (K : ℕ) : ∑ z, μ z * g z * e z ≤ t * V * m + (q ^ K * ∑ j, δ j) * m := by
    let F : (∀ i, Ξ i) → (∀ i, Ξ i) → ℝ :=
      fun z w ↦ ∑ k ∈ range K, (((P ^ k) *ᵥ g) z - ((P ^ k) *ᵥ g) w)
    have hF_anti (z w : ∀ i, Ξ i) : F w z = -F z w := by
      simp only [F, ← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    have hF_tele (z : ∀ i, Ξ i) : ∑ w, P z w * F z w = g z - ((P ^ K) *ᵥ g) z := by
      calc ∑ w, P z w * F z w = ∑ k ∈ range K, (((P ^ k) *ᵥ g) z - ((P ^ (k + 1)) *ᵥ g) z) := by
              simp only [F, mul_sum]; rw [sum_comm]; refine sum_congr rfl fun k _ ↦ ?_
              simp only [mul_sub, sum_sub_distrib, ← sum_mul, hP_stoch.row_sum z, one_mul]
              congr 1; rw [pow_succ' P k, ← Matrix.mulVec_mulVec]; rfl
        _ = g z - ((P ^ K) *ᵥ g) z := by simpa using sum_range_sub' (fun k ↦ ((P ^ k) *ᵥ g) z) K
    have hloc (z : ∀ i, Ξ i) : ∑ w, P z w * |g z - g w| * |F z w| ≤ 2 * V := by
      have hmv := heatBathScan_mulVec μ (fun w ↦ |g z - g w| * |F z w|) z
      simp_rw [heatBathSite_mulVec] at hmv; simp only [Matrix.mulVec, dotProduct] at hmv
      have hF_upd (k : I) (u : Ξ k) : |F z (Function.update z k u)| ≤ n * ∑ i, D i k * δ i := by
        calc |F z (Function.update z k u)| ≤ ∑ s ∈ range K, ((M ^ s) *ᵥ δ) k :=
              (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦
                (abs_sub_update_le_finSiteOsc _ k z u).trans (hosc_pow s k))
          _ = ∑ i, (∑ s ∈ range K, M ^ s) k i * δ i := by
              simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, sum_mul]; exact sum_comm
          _ ≤ n * ∑ i, D i k * δ i := by
              rw [mul_sum]; exact sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right
                (hsum_M_le K k i) (finSiteOsc_nonneg g i)).trans_eq (by ring)
      calc ∑ w, P z w * |g z - g w| * |F z w|
          = n⁻¹ * ∑ k : I, ∑ u : Ξ k, siteCondDist μ k z u *
              (|g z - g (Function.update z k u)| * |F z (Function.update z k u)|) := by
              simpa [P, n, mul_assoc] using hmv
        _ ≤ n⁻¹ * ∑ k : I, ∑ u : Ξ k, siteCondDist μ k z u * (δ k * (n * ∑ i, D i k * δ i)) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ sum_le_sum fun u _ ↦
              mul_le_mul_of_nonneg_left (mul_le_mul (abs_sub_update_le_finSiteOsc g k z u)
                (hF_upd k u) (abs_nonneg _) (finSiteOsc_nonneg g k))
                (siteCondDist_nonneg (fun w ↦ (hμ_pos w).le) k z u)) (inv_nonneg.mpr hn_pos.le)
        _ = ∑ i, ∑ k, δ i * D i k * δ k := by
            simp_rw [← sum_mul, sum_siteCondDist hμ_pos _ z, one_mul,
              show ∀ k : I, δ k * (n * ∑ i, D i k * δ i) = n * (δ k * ∑ i, D i k * δ i) from
                fun _ ↦ by ring,
              ← mul_sum, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, mul_sum]
            rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (1 - α)⁻¹ * ∑ i, δ i ^ 2 := schur_bilinear_le
            (dobrushinResolvent_nonneg (dobrushinMatrix_nonneg μ))
            (dobrushinResolvent_row_sum_le (dobrushinMatrix_nonneg μ) hα hrow)
            (dobrushinResolvent_col_sum_le (dobrushinMatrix_nonneg μ) hα hcol) δ
        _ = 2 * V := by dsimp only [V]; field_simp [(by linarith : 1 - α ≠ 0)]
    have hK_main : ∑ z, μ z * (g z - ((P ^ K) *ᵥ g) z) * e z ≤ t * V * m := by
      have hex := chatterjee_exchangeable_le (fun z ↦ (hμ_pos z).le) hP_stoch.nonneg hP_rev hF_anti
        (g := g) ht
      simp_rw [hF_tele] at hex
      exact hex.trans <| (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_left (hloc z) (mul_nonneg (hμ_pos z).le (Real.exp_pos _).le))
        (by linarith)).trans_eq (by
          dsimp only [m]; rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring)
    have hrem : |∑ z, μ z * ((P ^ K) *ᵥ g) z * e z| ≤ (q ^ K * ∑ j, δ j) * m := by
      have hmeanK : ∑ w, μ w * ((P ^ K) *ᵥ g) w = 0 := by
        simpa only [dotProduct, hstat K, hg_mean] using Matrix.dotProduct_mulVec μ (P ^ K) g
      have hpt (z : ∀ i, Ξ i) : |((P ^ K) *ᵥ g) z| ≤ q ^ K * ∑ j, δ j := by
        rw [show ((P ^ K) *ᵥ g) z = ∑ w, μ w * (((P ^ K) *ᵥ g) z - ((P ^ K) *ᵥ g) w) by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ_prob.sum_eq_one, one_mul, hmeanK,
            sub_zero]]
        refine (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun w _ ↦ ?_).trans_eq
          (by rw [← sum_mul, hμ_prob.sum_eq_one, one_mul])
        rw [abs_mul, abs_of_nonneg (hμ_pos w).le]
        exact mul_le_mul_of_nonneg_left ((abs_sub_le_sum_finSiteOsc _ z w).trans <|
          (sum_le_sum fun j _ ↦ hosc_pow K j).trans (hsum_Mk K)) (hμ_pos w).le
      refine (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun z _ ↦ ?_).trans_eq (mul_sum ..).symm
      rw [abs_mul, abs_mul, abs_of_pos (hμ_pos z), abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_right (hpt z) (mul_nonneg (hμ_pos z).le (Real.exp_pos _).le)
        ).trans_eq' (by ring)
    have hsplit : ∑ z, μ z * g z * e z =
        (∑ z, μ z * (g z - ((P ^ K) *ᵥ g) z) * e z) + ∑ z, μ z * ((P ^ K) *ᵥ g) z * e z := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    linarith [hK_main, (le_abs_self _).trans hrem]
  simpa only [zero_mul, add_zero] using ge_of_tendsto (tendsto_const_nhds.add
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul tendsto_const_nhds).mul
      tendsto_const_nhds)) (Filter.Eventually.of_forall hbdK)

/-- **Chatterjee's Dobrushin MGF inequality**: if a strictly positive probability law $\mu$ on a
finite product space has Dobrushin row and column sums bounded by $\alpha < 1$, then for every
observable $f$ and every $\theta \in \mathbb{R}$,
$\mathbb{E}_\mu[\exp(\theta(f - \mathbb{E}_\mu[f]))] \le
\exp\bigl(\theta^2 \sum_i \delta_i(f)^2 / (4(1 - \alpha))\bigr)$. -/
theorem dobrushin_mgf_le_of_finSiteOsc {I : Type*} {Ξ : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (Ξ i)]
    {μ : (∀ i, Ξ i) → ℝ} (hμ_prob : IsProbDist μ) (hμ_pos : ∀ z, 0 < μ z)
    {α : ℝ} (hα : α < 1) (hrow : ∀ i, ∑ j, dobrushinMatrix μ i j ≤ α)
    (hcol : ∀ j, ∑ i, dobrushinMatrix μ i j ≤ α) (f : (∀ i, Ξ i) → ℝ) (θ : ℝ) :
    ∑ z, μ z * Real.exp (θ * (f z - ∑ w, μ w * f w)) ≤
      Real.exp (θ ^ 2 * (∑ i, finSiteOsc f i ^ 2) / (4 * (1 - α))) := by
  classical
  wlog hθ : 0 ≤ θ generalizing f θ
  · have hosc (i : I) : finSiteOsc (-f) i = finSiteOsc f i := by
      simpa [neg_one_smul] using finSiteOsc_smul (-1 : ℝ) f i
    have hlhs : ∑ z, μ z * Real.exp (-θ * ((-f) z - ∑ w, μ w * (-f) w)) =
        ∑ z, μ z * Real.exp (θ * (f z - ∑ w, μ w * f w)) :=
      sum_congr rfl fun z _ ↦ congrArg (μ z * Real.exp ·) <| by
        simp only [Pi.neg_apply, mul_neg, sum_neg_distrib]; ring
    simpa only [hlhs, hosc, neg_sq] using this (-f) (-θ) (by linarith)
  by_cases hI : Nonempty I
  · let g : (∀ i, Ξ i) → ℝ := fun z ↦ f z - ∑ w, μ w * f w
    have hg_mean : ∑ z, μ z * g z = 0 := by
      simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, hμ_prob.sum_eq_one, one_mul, sub_self]
    have hosc_g (i : I) : finSiteOsc g i = finSiteOsc f i := by
      simp only [finSiteOsc_def, g, sub_sub_sub_cancel_right]
    set V : ℝ := (∑ i, finSiteOsc g i ^ 2) / (2 * (1 - α))
    let m : ℝ → ℝ := fun t ↦ ∑ z, μ z * Real.exp (t * g z)
    let m' : ℝ → ℝ := fun t ↦ ∑ z, μ z * g z * Real.exp (t * g z)
    have hm_d (t : ℝ) : HasDerivAt m (m' t) t := by
      simpa only [m, m', id_eq] using HasDerivAt.fun_sum (u := univ) fun z _ ↦
        (((hasDerivAt_id t).mul_const (g z)).exp.const_mul (μ z)).congr_deriv (by dsimp; ring)
    let ψ : ℝ → ℝ := fun t ↦ 1 - m t * Real.exp (-(V * t ^ 2 / 2))
    have hψ_nn : 0 ≤ ψ θ := nonneg_of_hasDerivAt_nonneg (f := ψ)
      (f' := fun t ↦ (t * V * m t - m' t) * Real.exp (-(V * t ^ 2 / 2)))
      (by simp [ψ, m, hμ_prob.sum_eq_one])
      (fun t ↦ by
        have hexp : HasDerivAt (fun u ↦ Real.exp (-(V * u ^ 2 / 2)))
            (Real.exp (-(V * t ^ 2 / 2)) * (-(V * t))) t :=
          ((((hasDerivAt_pow 2 t).const_mul V).div_const 2).neg.congr_deriv (by ring)).exp
        exact (((hm_d t).mul hexp).const_sub (1 : ℝ)).congr_deriv (by ring))
      (fun t ht ↦ mul_nonneg (sub_nonneg.mpr
        (chatterjee_mgf_deriv_le hμ_prob hμ_pos hα hrow hcol hg_mean ht)) (Real.exp_pos _).le) hθ
    have hfinal := mul_le_mul_of_nonneg_right (by linarith [hψ_nn] :
      m θ * Real.exp (-(V * θ ^ 2 / 2)) ≤ 1) (Real.exp_pos (V * θ ^ 2 / 2)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul,
      show V * θ ^ 2 / 2 = θ ^ 2 * (∑ i, finSiteOsc f i ^ 2) / (4 * (1 - α)) by
        simp only [V, hosc_g]; field_simp [(by linarith : 1 - α ≠ 0)]; ring] at hfinal
    exact hfinal
  · have : IsEmpty I := not_nonempty_iff.mp hI
    simp [show μ default = 1 by simpa using hμ_prob.sum_eq_one]

/-- Two-sided Gaussian tail inequality under Dobrushin's row- and column-sum contraction:
if $\sum_i \delta_i(f)^2 \le S$ with $S > 0$, then for every $u \ge 0$,
$\mu(\{z : |f(z) - \mathbb{E}_\mu[f]| \ge u\}) \le 2\exp\bigl(-(1 - \alpha) u^2 / S\bigr)$. -/
theorem dobrushin_tail_le_of_finSiteOsc {I : Type*} {Ξ : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (Ξ i)]
    {μ : (∀ i, Ξ i) → ℝ} (hμ_prob : IsProbDist μ) (hμ_pos : ∀ z, 0 < μ z)
    {α : ℝ} (hα : α < 1) (hrow : ∀ i, ∑ j, dobrushinMatrix μ i j ≤ α)
    (hcol : ∀ j, ∑ i, dobrushinMatrix μ i j ≤ α) (f : (∀ i, Ξ i) → ℝ)
    {S u : ℝ} (hS_pos : 0 < S) (hS : ∑ i, finSiteOsc f i ^ 2 ≤ S) (hu : 0 ≤ u) :
    ∑ z with u ≤ |f z - ∑ w, μ w * f w|, μ z ≤ 2 * Real.exp (-(1 - α) * u ^ 2 / S) := by
  let g : (∀ i, Ξ i) → ℝ := fun z ↦ f z - ∑ w, μ w * f w
  set θ : ℝ := 2 * (1 - α) * u / S; have hθ0 : 0 ≤ θ := by positivity [sub_pos.mpr hα]
  have hmarkov : Real.exp (θ * u) * ∑ z with u ≤ |g z|, μ z ≤
      (∑ z, μ z * Real.exp (θ * g z)) + ∑ z, μ z * Real.exp ((-θ) * g z) := by
    rw [mul_sum, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun z _ ↦ ?_; split_ifs with hzu
    · rw [← mul_add, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ (hμ_pos z).le
      rcases le_abs.mp hzu with hpos | hneg
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpos hθ0)).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
      · exact (Real.exp_le_exp.mpr (by nlinarith : θ * u ≤ (-θ) * g z)).trans
          (le_add_of_nonneg_left (Real.exp_pos _).le)
    · positivity [hμ_pos z, Real.exp_pos (θ * g z), Real.exp_pos ((-θ) * g z)]
  have h1 := dobrushin_mgf_le_of_finSiteOsc hμ_prob hμ_pos hα hrow hcol f θ
  have h2 := dobrushin_mgf_le_of_finSiteOsc hμ_prob hμ_pos hα hrow hcol f (-θ); rw [neg_sq] at h2
  have hmono : Real.exp (θ ^ 2 * (∑ i, finSiteOsc f i ^ 2) / (4 * (1 - α))) ≤
      Real.exp (θ ^ 2 * S / (4 * (1 - α))) := Real.exp_le_exp.mpr <|
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS (sq_nonneg θ)) (by linarith)
  have hdiv := mul_le_mul_of_nonneg_left (by linarith :
    Real.exp (θ * u) * ∑ z with u ≤ |g z|, μ z ≤ 2 * Real.exp (θ ^ 2 * S / (4 * (1 - α))))
    (Real.exp_pos (-(θ * u))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_left_comm,
    ← Real.exp_add] at hdiv
  exact hdiv.trans_eq <| by
    congr 2; dsimp only [θ]; field_simp [hS_pos.ne', (by linarith : 1 - α ≠ 0)]; ring
end ChatterjeeDobrushin

/-! ### 4. Concentration for affine spin functionals of Dobrushin Ising models -/
section IsingConcentration
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Subgaussian moment-generating-function bound for affine spin functionals
$f(\sigma) = \sum_i a_i s(\sigma_i) + b$ under a Dobrushin Ising Gibbs law:
$\mathbb{E}_\mu[\exp(\theta(f - \mathbb{E}_\mu[f]))] \le
\exp\bigl(\theta^2 (\sum_i a_i^2) / (1 - \alpha)\bigr)$. -/
theorem ising_affine_mgf_le {J : Matrix V V ℝ} (hJ_symm : J.IsSymm)
    (hJ_diag : ∀ i, J i i = 0) (h : V → ℝ) {α : ℝ} (hα : α < 1)
    (hJ_row : ∀ i, ∑ j, |J i j| ≤ α) (a : V → ℝ) (b θ : ℝ) :
    ∑ σ : V → Bool, isingGibbsVec 1 J h σ *
        Real.exp (θ * ((∑ i, a i * isingSpin (σ i) + b) -
          ∑ τ : V → Bool, isingGibbsVec 1 J h τ * (∑ i, a i * isingSpin (τ i) + b))) ≤
      Real.exp (θ ^ 2 * (∑ i, a i ^ 2) / (1 - α)) := by
  obtain ⟨hrow_C, hcol_C⟩ := dobrushinMatrix_ising_row_col_le hJ_symm hJ_diag h hJ_row
  refine (dobrushin_mgf_le_of_finSiteOsc (isProbDist_isingGibbsVec 1 J h) (isingGibbsVec_pos 1 J h)
    hα hrow_C hcol_C (fun σ : V → Bool ↦ ∑ i, a i * isingSpin (σ i) + b) θ).trans_eq ?_
  congr 1; rw [sum_sq_finSiteOsc_isingAffine a b]; field_simp [(by linarith : 1 - α ≠ 0)]

/-- Two-sided Gaussian concentration for affine spin functionals
$f(\sigma) = \sum_i a_i s(\sigma_i) + b$ under a Dobrushin Ising Gibbs law:
for $u \ge 0$ and $\sum_i a_i^2 > 0$,
$\mu(\{\sigma : |f(\sigma) - \mathbb{E}_\mu[f]| \ge u\}) \le
2\exp\bigl(-(1 - \alpha) u^2 / (4 \sum_i a_i^2)\bigr)$. -/
theorem ising_affine_concentration {J : Matrix V V ℝ} (hJ_symm : J.IsSymm)
    (hJ_diag : ∀ i, J i i = 0) (h : V → ℝ) {α : ℝ} (hα : α < 1)
    (hJ_row : ∀ i, ∑ j, |J i j| ≤ α) (a : V → ℝ) (b : ℝ) (ha : 0 < ∑ i, a i ^ 2)
    {u : ℝ} (hu : 0 ≤ u) :
    ∑ σ : V → Bool with u ≤ |(∑ i, a i * isingSpin (σ i) + b) -
        ∑ τ : V → Bool, isingGibbsVec 1 J h τ * (∑ i, a i * isingSpin (τ i) + b)|,
        isingGibbsVec 1 J h σ ≤
      2 * Real.exp (-(1 - α) * u ^ 2 / (4 * ∑ i, a i ^ 2)) := by
  obtain ⟨hrow_C, hcol_C⟩ := dobrushinMatrix_ising_row_col_le hJ_symm hJ_diag h hJ_row
  exact dobrushin_tail_le_of_finSiteOsc (isProbDist_isingGibbsVec 1 J h) (isingGibbsVec_pos 1 J h)
    hα hrow_C hcol_C (fun σ : V → Bool ↦ ∑ i, a i * isingSpin (σ i) + b) (by positivity)
    (le_of_eq (sum_sq_finSiteOsc_isingAffine a b)) hu
end IsingConcentration

/-! ### 5. Concrete interacting `Fin 2` non-vacuity witness -/
section Witnesses
/-- Concrete interacting nonzero-field `Fin 2` Ising witness ($J_{0, 1} = J_{1, 0} = 1 / 4$,
$h \equiv 1 / 4$, $a \equiv 1$) jointly instantiating the linear-form variance lower/upper bounds
and affine MGF/tail concentration inequalities with strictly positive lower variance constant. -/
theorem ising_anti_concentration_fin_two_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1 / 4
    let h : Fin 2 → ℝ := fun _ ↦ 1 / 4
    let μ := isingGibbsVec 1 J h
    let f : (Fin 2 → Bool) → ℝ := fun σ ↦ ∑ i : Fin 2, 1 * isingSpin (σ i)
    0 < (24 / 25 : ℝ) * (Real.cosh (1 / 2))⁻¹ ^ 4 ∧
      (24 / 25 : ℝ) * (Real.cosh (1 / 2))⁻¹ ^ 4 ≤ ∑ σ, μ σ * f σ ^ 2 - (∑ σ, μ σ * f σ) ^ 2 ∧
      ∑ σ, μ σ * f σ ^ 2 - (∑ σ, μ σ * f σ) ^ 2 ≤ 8 / 3 ∧
      ∑ σ, μ σ * Real.exp (1 * (f σ - ∑ τ, μ τ * f τ)) ≤ Real.exp (8 / 3) ∧
      ∑ σ with (2 : ℝ) ≤ |f σ - ∑ τ, μ τ * f τ|, μ σ ≤ 2 * Real.exp (-(3 / 8)) := by
  intro J h μ f
  have hJ_symm : J.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hJ_diag : ∀ i : Fin 2, J i i = 0 := fun i ↦ by simp [J]
  have hJ_row : ∀ i : Fin 2, ∑ j : Fin 2, |J i j| ≤ (1 / 4 : ℝ) := fun i ↦ by
    fin_cases i <;> simp [Fin.sum_univ_two, J]
  have hh : ∀ i : Fin 2, |h i| ≤ (1 / 4 : ℝ) := fun i ↦ by norm_num [h]
  have hsum_a : ∑ _i : Fin 2, (1 : ℝ) ^ 2 = 2 := by norm_num [Fin.sum_univ_two]
  have hlow := ising_linear_variance_ge hJ_symm hJ_diag h (α := 1 / 4) (M := 1 / 4)
    (by norm_num) (by norm_num) hJ_row hh (fun _ ↦ 1)
  have hup := ising_linear_variance_le hJ_symm hJ_diag h (α := 1 / 4)
    (by norm_num) hJ_row (fun _ ↦ 1)
  have hmgf := ising_affine_mgf_le hJ_symm hJ_diag h (α := 1 / 4)
    (by norm_num) hJ_row (fun _ ↦ 1) 0 1
  have htail := ising_affine_concentration hJ_symm hJ_diag h (α := 1 / 4) (by norm_num) hJ_row
    (fun _ ↦ 1) 0 (by rw [hsum_a]; norm_num) (u := 2) (by norm_num)
  simp only [hsum_a, add_zero] at hlow hup hmgf htail
  refine ⟨by positivity [Real.cosh_pos (1 / 2 : ℝ)], hlow.trans_eq' (by norm_num; ring),
    hup.trans_eq (by norm_num), hmgf.trans_eq (by norm_num), htail.trans_eq (by norm_num)⟩
end Witnesses
end ProbabilityTheory
