module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.Concentration

/-!
# Discrete Bayesian Filter Contraction, Softmax Perturbation, and Drift Concentration

Reusable stability and concentration infrastructure for discrete-time Bayesian filters and softmax
parameterizations:
1. **Finite softmax perturbation and score-range bounds**: `IsProbDist` membership, sharp
   $\ell_\infty \to \ell_1$ (`1`-Lipschitz) and `tvDistVec` (`1/2`-Lipschitz) bounds, segment-capped
   coordinatewise and column-sum Lipschitz estimates, and ratio / score-range entrywise bounds.
2. **Discrete channel pushforwards, minimum-overlap contraction, and Bayesian filter stability**:
   `ProbabilityTheory.pushDist`, `ProbabilityTheory.kernelOverlap` (bridged to
   `Matrix.dobrushinCoeff`), Dobrushin contraction, `ProbabilityTheory.bayesPosteriorDist`,
   `ProbabilityTheory.bayesFilterStep`, McDonald–Yüksel expected prior stability, channel
   perturbation, `[0, 1]` measure change, and the combined one-step filter mismatch bound.
3. **Freedman time-average concentration under affine conditional drift**: high-probability upper
   bounds on $\frac{1}{T} \sum_{t=0}^{T-1} X_t$ for adapted $[0, 1]$-valued processes satisfying
   $\mathbb{E}[X_{t+1} \mid \mathcal{F}_t] \le \alpha X_t + c$ ($\alpha \in [0, 1)$, $c \ge 0$).

## Main declarations

* Softmax bounds: `ProbabilityTheory.isProbDist_softmax_univ`, `Finset.sum_abs_softmax_sub_le`,
  `Finset.sum_abs_softmax_sub_le_of_forall_le`, `ProbabilityTheory.tvDistVec_softmax_le`,
  `ProbabilityTheory.tvDistVec_softmax_le_of_forall_le`,
  `Finset.abs_softmax_univ_sub_le_of_forall_le`, `Finset.sum_abs_softmax_col_sub_le`,
  `Finset.softmax_div_softmax`, `Finset.one_div_le_softmax_univ_of_forall_abs_sub_le`,
  `Finset.softmax_univ_le_one_div_of_forall_abs_sub_le`,
  `Finset.one_div_le_softmax_univ_of_forall_abs_le`,
  `Finset.softmax_univ_le_one_div_of_forall_abs_le`.
* Discrete channels & Bayes filter: `ProbabilityTheory.pushDist`,
  `ProbabilityTheory.isProbDist_pushDist`, `ProbabilityTheory.pushDist_comp`,
  `ProbabilityTheory.kernelOverlap`, `ProbabilityTheory.le_kernelOverlap_of_forall_le`,
  `ProbabilityTheory.kernelOverlap_eq_one_sub_sup'_tvDistVec`,
  `ProbabilityTheory.one_sub_kernelOverlap_eq_dobrushinCoeff`,
  `ProbabilityTheory.tvDistVec_pushDist_le`, `ProbabilityTheory.tvDistVec_pushDist_le_sup'`,
  `ProbabilityTheory.tvDistVec_pushDist_le_of_forall_le`,
  `ProbabilityTheory.bayesPosteriorDist`, `ProbabilityTheory.isProbDist_bayesPosteriorDist`,
  `ProbabilityTheory.sum_pushDist_tvDistVec_bayesPosteriorDist_le`,
  `ProbabilityTheory.sum_pushDist_tvDistVec_bayesPosteriorDist_channel_le_sup'`,
  `ProbabilityTheory.sum_pushDist_tvDistVec_bayesPosteriorDist_channel_le`,
  `ProbabilityTheory.sum_mul_le_add_tvDistVec`, `ProbabilityTheory.bayesFilterStep`,
  `ProbabilityTheory.isProbDist_bayesFilterStep`,
  `ProbabilityTheory.sum_pushDist_tvDistVec_bayesFilterStep_le`.
* Drift concentration & witnesses:
  `ProbabilityTheory.measureReal_timeAvg_le_of_condExp_affine_drift`,
  `Finset.not_exists_lt_one_sum_abs_softmax_sub_le_fin2`,
  `ProbabilityTheory.exists_fin2_bayesFilterStep_strict_contraction`,
  `ProbabilityTheory.exists_bool_condExp_affine_drift_concentration`.
-/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Matrix ProbabilityTheory

/-! ### 1. Finite Softmax Perturbation, Ratio, and Score-Range Bounds -/

namespace Finset

section SoftmaxCalculus

variable {X : Type*} [Fintype X]

private lemma hasDerivAt_softmax_univ_seg [Nonempty X] (v Δ : X → ℝ) (x : X) (t : ℝ) :
    HasDerivAt (fun τ ↦ (Finset.univ : Finset X).softmax (fun y ↦ v y + τ * Δ y) x)
      ((Finset.univ : Finset X).softmax (fun y ↦ v y + t * Δ y) x *
        (Δ x - ∑ y : X, (Finset.univ : Finset X).softmax (fun z ↦ v z + t * Δ z) y * Δ y)) t := by
  have hexp : ∀ y : X, HasDerivAt (fun τ ↦ Real.exp (v y + τ * Δ y))
      (Real.exp (v y + t * Δ y) * Δ y) t := fun y ↦ by
    have hlin : HasDerivAt (fun τ ↦ v y + τ * Δ y) (Δ y) t := by
      simpa using ((hasDerivAt_id t).mul_const (Δ y)).const_add (v y)
    exact hlin.exp
  have hZ : HasDerivAt (fun τ ↦ ∑ y : X, Real.exp (v y + τ * Δ y))
      (∑ y : X, Real.exp (v y + t * Δ y) * Δ y) t := by
    have hfnZ : (∑ y : X, fun τ ↦ Real.exp (v y + τ * Δ y)) =
        fun τ ↦ ∑ y : X, Real.exp (v y + τ * Δ y) :=
      funext fun τ ↦ Finset.sum_apply τ Finset.univ _
    rw [← hfnZ]; exact HasDerivAt.sum fun y _ ↦ hexp y
  have hZne : ∑ y : X, Real.exp (v y + t * Δ y) ≠ 0 :=
    (Finset.sum_exp_pos Finset.univ_nonempty (fun y ↦ v y + t * Δ y)).ne'
  have hdiv := (hexp x).div hZ hZne
  have hfn : ((fun τ ↦ Real.exp (v x + τ * Δ x)) / fun τ ↦ ∑ y : X, Real.exp (v y + τ * Δ y)) =
      (fun τ ↦ (Finset.univ : Finset X).softmax (fun y ↦ v y + τ * Δ y) x) :=
    funext fun τ ↦ (Finset.softmax_apply Finset.univ (fun y ↦ v y + τ * Δ y) x).symm
  rw [hfn] at hdiv
  refine hdiv.congr_deriv ?_
  simp only [Finset.softmax_apply]
  have hsum_div : (∑ y : X, (Real.exp (v y + t * Δ y) / ∑ z : X, Real.exp (v z + t * Δ z)) * Δ y) =
      (∑ y : X, Real.exp (v y + t * Δ y) * Δ y) / ∑ z : X, Real.exp (v z + t * Δ z) := by
    simp_rw [div_mul_eq_mul_div]; rw [← Finset.sum_div]
  rw [hsum_div]; field_simp [hZne]

private lemma sum_abs_sub_le_exists_Icc_deriv {ι : Type*} [Fintype ι]
    (g g' : ι → ℝ → ℝ) (hg : ∀ i t, HasDerivAt (g i) (g' i t) t) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, ∑ i : ι, |g i 1 - g i 0| ≤ ∑ i : ι, |g' i c| := by
  let σ : ι → ℝ := fun i ↦ if 0 ≤ g i 1 - g i 0 then 1 else -1
  let F : ℝ → ℝ := fun t ↦ ∑ i : ι, σ i * g i t
  let F' : ℝ → ℝ := fun t ↦ ∑ i : ι, σ i * g' i t
  have hF : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
    have hfnF : (∑ i : ι, fun τ ↦ σ i * g i τ) = F :=
      funext fun τ ↦ Finset.sum_apply τ Finset.univ _
    rw [← hfnF]; exact HasDerivAt.sum fun i _ ↦ (hg i t).const_mul (σ i)
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one
    (fun t _ ↦ (hF t).continuousAt.continuousWithinAt) (fun t _ ↦ hF t)
  refine ⟨c, ⟨hc.1.le, hc.2.le⟩, ?_⟩
  have hFdiff : F 1 - F 0 = ∑ i : ι, |g i 1 - g i 0| := by
    simp only [F, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  rw [sub_zero, div_one, hFdiff] at hc_eq
  calc ∑ i : ι, |g i 1 - g i 0|
      = F' c := hc_eq.symm
    _ ≤ |F' c| := le_abs_self _
    _ ≤ ∑ i : ι, |σ i * g' i c| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |g' i c| := Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_mul, show |σ i| = 1 by dsimp only [σ]; split_ifs <;> norm_num, one_mul]

private lemma sum_softmax_mul_abs_centered_le [Nonempty X] (w Δ : X → ℝ) :
    ∑ x : X, (Finset.univ : Finset X).softmax w x *
        |Δ x - ∑ y : X, (Finset.univ : Finset X).softmax w y * Δ y| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |Δ x|) := by
  set p : X → ℝ := (Finset.univ : Finset X).softmax w
  set μ : ℝ := ∑ y : X, p y * Δ y
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |Δ x|)
  have hp0 : ∀ x, 0 ≤ p x := fun x ↦ Finset.univ.softmax_nonneg w x
  have hpsum : ∑ x : X, p x = 1 := Finset.sum_softmax Finset.univ_nonempty w
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hM0 : 0 ≤ M := (abs_nonneg (Δ x₀)).trans
    (Finset.le_sup' (f := fun x ↦ |Δ x|) (Finset.mem_univ x₀))
  have hLHS0 : 0 ≤ ∑ x : X, p x * |Δ x - μ| :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp0 x) (abs_nonneg _)
  have hcs : (∑ x : X, p x * |Δ x - μ|) ^ 2 ≤ ∑ x : X, p x * (Δ x - μ) ^ 2 := by
    have h1 : ∑ x : X, p x * |Δ x - μ| =
        ∑ x : X, Real.sqrt (p x) * (Real.sqrt (p x) * |Δ x - μ|) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hp0 x)]
    rw [h1]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x ↦ Real.sqrt (p x)) (fun x ↦ Real.sqrt (p x) * |Δ x - μ|)).trans_eq ?_
    have hsq1 : ∑ x : X, Real.sqrt (p x) ^ 2 = 1 := by simp_rw [Real.sq_sqrt (hp0 _)]; exact hpsum
    have hsq2 : ∑ x : X, (Real.sqrt (p x) * |Δ x - μ|) ^ 2 = ∑ x : X, p x * (Δ x - μ) ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ by rw [mul_pow, Real.sq_sqrt (hp0 x), sq_abs]
    rw [hsq1, hsq2, one_mul]
  have hvar : ∑ x : X, p x * (Δ x - μ) ^ 2 = (∑ x : X, p x * Δ x ^ 2) - μ ^ 2 := by
    have hexp : ∀ x : X,
        p x * (Δ x - μ) ^ 2 = p x * Δ x ^ 2 - 2 * μ * (p x * Δ x) + μ ^ 2 * p x := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hpsum]
    change (∑ x : X, p x * Δ x ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = (∑ x : X, p x * Δ x ^ 2) - μ ^ 2
    ring
  have hleM : ∀ x : X, Δ x ^ 2 ≤ M ^ 2 := fun x ↦ sq_abs (Δ x) ▸
    pow_le_pow_left₀ (abs_nonneg _)
      (Finset.le_sup' (f := fun z ↦ |Δ z|) (Finset.mem_univ x)) 2
  have h2nd : ∑ x : X, p x * Δ x ^ 2 ≤ M ^ 2 :=
    (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hleM x) (hp0 x)).trans_eq
      (by rw [← Finset.sum_mul, hpsum, one_mul])
  nlinarith [sq_nonneg μ, sq_nonneg (∑ x : X, p x * |Δ x - μ| - M)]

/-- Sharp $\ell_\infty \to \ell_1$ (`1`-Lipschitz) perturbation bound for `Finset.univ.softmax`:
$\sum_x |\mathrm{softmax}(u)_x - \mathrm{softmax}(v)_x| \le \max_x |u_x - v_x|$. -/
theorem sum_abs_softmax_sub_le [Nonempty X] (u v : X → ℝ) :
    ∑ x : X, |(Finset.univ : Finset X).softmax u x - (Finset.univ : Finset X).softmax v x| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |u x - v x|) := by
  let Δ : X → ℝ := fun y ↦ u y - v y
  let g : X → ℝ → ℝ := fun x t ↦ (Finset.univ : Finset X).softmax (fun y ↦ v y + t * Δ y) x
  let g' : X → ℝ → ℝ := fun x t ↦
    (Finset.univ : Finset X).softmax (fun y ↦ v y + t * Δ y) x *
      (Δ x - ∑ y : X, (Finset.univ : Finset X).softmax (fun z ↦ v z + t * Δ z) y * Δ y)
  obtain ⟨c, _, hc_le⟩ := sum_abs_sub_le_exists_Icc_deriv g g'
    (fun x t ↦ hasDerivAt_softmax_univ_seg v Δ x t)
  have hg1 : ∀ x : X, g x 1 = (Finset.univ : Finset X).softmax u x := fun x ↦ by
    dsimp only [g]; congr 2; ext; simp [Δ]
  have hg0 : ∀ x : X, g x 0 = (Finset.univ : Finset X).softmax v x := fun x ↦ by
    dsimp only [g]; congr 2; ext; simp [Δ]
  simp_rw [hg1, hg0] at hc_le
  refine hc_le.trans ((Finset.sum_congr rfl fun x _ ↦ ?_).trans_le
    (sum_softmax_mul_abs_centered_le (fun y ↦ v y + c * Δ y) Δ))
  dsimp only [g']; rw [abs_mul, abs_of_nonneg (Finset.univ.softmax_nonneg _ x)]

/-- Uniform-bound specialization of `Finset.sum_abs_softmax_sub_le` on any finite type `X`. -/
theorem sum_abs_softmax_sub_le_of_forall_le {u v : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (huv : ∀ x : X, |u x - v x| ≤ C) :
    ∑ x : X, |(Finset.univ : Finset X).softmax u x - (Finset.univ : Finset X).softmax v x| ≤ C := by
  by_cases hX : Nonempty X
  · exact (sum_abs_softmax_sub_le u v).trans (Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ huv x)
  · have : IsEmpty X := not_nonempty_iff.mp hX; simpa using hC

private lemma abs_centered_softmax_le [Nonempty X] {w Δ : X → ℝ} {C : ℝ}
    (hΔ : ∀ y : X, |Δ y| ≤ C) (x : X) :
    |Δ x - ∑ y : X, (Finset.univ : Finset X).softmax w y * Δ y| ≤ 2 * C := by
  have hp0 : ∀ y, 0 ≤ (Finset.univ : Finset X).softmax w y :=
    fun y ↦ Finset.univ.softmax_nonneg w y
  have hmean : |∑ y : X, (Finset.univ : Finset X).softmax w y * Δ y| ≤ C :=
    (Finset.abs_sum_le_sum_abs _ _).trans (((Finset.sum_congr rfl fun y _ ↦ by
        rw [abs_mul, abs_of_nonneg (hp0 y)]).trans_le
      (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hΔ y) (hp0 y))).trans_eq
      (by rw [← Finset.sum_mul, Finset.sum_softmax Finset.univ_nonempty w, one_mul]))
  linarith [abs_sub (Δ x) (∑ y : X, (Finset.univ : Finset X).softmax w y * Δ y), hΔ x]

/-- Coordinatewise softmax Lipschitz bound under a segment probability upper bound `Pmax`. -/
theorem abs_softmax_univ_sub_le_of_forall_le {u v : X → ℝ} {Pmax C : ℝ} {x : X}
    (hP : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Finset.univ : Finset X).softmax (fun y ↦ v y + t * (u y - v y)) x ≤ Pmax)
    (huv : ∀ y : X, |u y - v y| ≤ C) :
    |(Finset.univ : Finset X).softmax u x - (Finset.univ : Finset X).softmax v x| ≤
      2 * Pmax * C := by
  have hX : Nonempty X := ⟨x⟩
  let Δ : X → ℝ := fun y ↦ u y - v y
  let g : ℝ → ℝ := fun t ↦ (Finset.univ : Finset X).softmax (fun y ↦ v y + t * Δ y) x
  let g' : ℝ → ℝ := fun t ↦
    (Finset.univ : Finset X).softmax (fun y ↦ v y + t * Δ y) x *
      (Δ x - ∑ y : X, (Finset.univ : Finset X).softmax (fun z ↦ v z + t * Δ z) y * Δ y)
  have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := hasDerivAt_softmax_univ_seg v Δ x
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun t _ ↦ (hg t).continuousAt.continuousWithinAt) (fun t _ ↦ hg t)
  have hcIcc : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
  have hg1 : g 1 = (Finset.univ : Finset X).softmax u x := by dsimp only [g]; congr 2; ext; simp [Δ]
  have hg0 : g 0 = (Finset.univ : Finset X).softmax v x := by dsimp only [g]; congr 2; ext; simp [Δ]
  rw [sub_zero, div_one, hg1, hg0] at hc_eq
  rw [← hc_eq]; dsimp only [g']; rw [abs_mul, abs_of_nonneg (Finset.univ.softmax_nonneg _ x)]
  exact (mul_le_mul (hP c hcIcc) (abs_centered_softmax_le huv x) (abs_nonneg _)
    ((Finset.univ.softmax_nonneg _ x).trans (hP c hcIcc))).trans_eq (by ring)

/-- Column-sum softmax perturbation bound at a fixed output index `x₀ : X` across `S`. -/
theorem sum_abs_softmax_col_sub_le {S : Type*} [Fintype S] {u v : S → X → ℝ} {x₀ : X} {K C : ℝ}
    (hC : 0 ≤ C)
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ s : S, (Finset.univ : Finset X).softmax (fun x ↦ v s x + t * (u s x - v s x)) x₀ ≤ K)
    (huv : ∀ s x, |u s x - v s x| ≤ C) :
    ∑ s : S, |(Finset.univ : Finset X).softmax (u s) x₀ -
      (Finset.univ : Finset X).softmax (v s) x₀| ≤ 2 * K * C := by
  have hX : Nonempty X := ⟨x₀⟩
  let g : S → ℝ → ℝ := fun s t ↦
    (Finset.univ : Finset X).softmax (fun x ↦ v s x + t * (u s x - v s x)) x₀
  let g' : S → ℝ → ℝ := fun s t ↦
    (Finset.univ : Finset X).softmax (fun x ↦ v s x + t * (u s x - v s x)) x₀ *
      ((u s x₀ - v s x₀) -
        ∑ y : X, (Finset.univ : Finset X).softmax (fun z ↦ v s z + t * (u s z - v s z)) y *
          (u s y - v s y))
  obtain ⟨c, hcIcc, hc_le⟩ := sum_abs_sub_le_exists_Icc_deriv g g'
    (fun s t ↦ hasDerivAt_softmax_univ_seg (v s) (fun x ↦ u s x - v s x) x₀ t)
  have hg1 : ∀ s : S, g s 1 = (Finset.univ : Finset X).softmax (u s) x₀ := fun s ↦ by
    dsimp only [g]; congr 2; ext; simp
  have hg0 : ∀ s : S, g s 0 = (Finset.univ : Finset X).softmax (v s) x₀ := fun s ↦ by
    dsimp only [g]; congr 2; ext; simp
  simp_rw [hg1, hg0] at hc_le
  refine hc_le.trans ?_
  calc ∑ s : S, |g' s c|
      ≤ ∑ s : S, (Finset.univ : Finset X).softmax (fun x ↦ v s x + c * (u s x - v s x)) x₀ *
          (2 * C) := Finset.sum_le_sum fun s _ ↦ by
        dsimp only [g']; rw [abs_mul, abs_of_nonneg (Finset.univ.softmax_nonneg _ x₀)]
        exact mul_le_mul_of_nonneg_left (abs_centered_softmax_le (huv s) x₀)
          (Finset.univ.softmax_nonneg _ x₀)
    _ = (∑ s : S, (Finset.univ : Finset X).softmax (fun x ↦ v s x + c * (u s x - v s x)) x₀) *
          (2 * C) := (Finset.sum_mul _ _ _).symm
    _ ≤ K * (2 * C) := mul_le_mul_of_nonneg_right (hK c hcIcc) (by positivity)
    _ = 2 * K * C := by ring

end SoftmaxCalculus

section SoftmaxRatioAndScoreBounds

/-- Pairwise coordinate ratio `s.softmax u x / s.softmax u y = exp(u x - u y)`. -/
theorem softmax_div_softmax {X : Type*} {s : Finset X} (hs : s.Nonempty) (u : X → ℝ) (x y : X) :
    s.softmax u x / s.softmax u y = Real.exp (u x - u y) := by
  rw [Finset.softmax_apply, Finset.softmax_apply,
    div_div_div_cancel_right₀ (Finset.sum_exp_pos hs u).ne', ← Real.exp_sub]

private lemma inv_softmax_univ_eq_sum_exp_sub {X : Type*} [Fintype X] (u : X → ℝ) (x : X) :
    ((Finset.univ : Finset X).softmax u x)⁻¹ = ∑ y : X, Real.exp (u y - u x) := by
  rw [Finset.softmax_apply, inv_div, Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ ↦ (Real.exp_sub (u y) (u x)).symm

private lemma card_erase_univ_eq_sub_one {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    ((Finset.univ.erase x).card : ℝ) = (Fintype.card X : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨x⟩), Nat.cast_one]

/-- Lower bound on `Finset.univ.softmax u x` when `∀ x y, |u x - u y| ≤ R`. -/
theorem one_div_le_softmax_univ_of_forall_abs_sub_le {X : Type*} [Fintype X] {u : X → ℝ} {R : ℝ}
    (hu : ∀ x y : X, |u x - u y| ≤ R) (x : X) :
    1 / (1 + (Fintype.card X - 1 : ℝ) * Real.exp R) ≤ (Finset.univ : Finset X).softmax u x := by
  classical
  have hX : Nonempty X := ⟨x⟩
  have hpos_sm : 0 < (Finset.univ : Finset X).softmax u x :=
    Finset.softmax_pos Finset.univ_nonempty u x
  have hinv_le : ((Finset.univ : Finset X).softmax u x)⁻¹ ≤
      1 + ((Fintype.card X : ℝ) - 1) * Real.exp R := by
    rw [inv_softmax_univ_eq_sum_exp_sub, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      sub_self, Real.exp_zero, ← card_erase_univ_eq_sub_one x]
    have hsum : ∑ y ∈ Finset.univ.erase x, Real.exp (u y - u x) ≤
        ((Finset.univ.erase x).card : ℝ) * Real.exp R :=
      (Finset.sum_le_sum (g := fun _ ↦ Real.exp R) fun y _ ↦
        Real.exp_le_exp.mpr (abs_le.mp (hu y x)).2).trans_eq (by simp)
    linarith
  simpa only [one_div, inv_inv] using inv_anti₀ (inv_pos.mpr hpos_sm) hinv_le

/-- Upper bound on `Finset.univ.softmax u x` when `∀ x y, |u x - u y| ≤ R`. -/
theorem softmax_univ_le_one_div_of_forall_abs_sub_le {X : Type*} [Fintype X] {u : X → ℝ} {R : ℝ}
    (hu : ∀ x y : X, |u x - u y| ≤ R) (x : X) :
    (Finset.univ : Finset X).softmax u x ≤ 1 / (1 + (Fintype.card X - 1 : ℝ) * Real.exp (-R)) := by
  classical
  have hX : Nonempty X := ⟨x⟩
  have hcard_nonneg : 0 ≤ (Fintype.card X : ℝ) - 1 := by
    rw [← card_erase_univ_eq_sub_one x]; positivity
  have hdenom_pos : 0 < 1 + ((Fintype.card X : ℝ) - 1) * Real.exp (-R) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hcard_nonneg (Real.exp_pos (-R)).le)
  have hle_inv : 1 + ((Fintype.card X : ℝ) - 1) * Real.exp (-R) ≤
      ((Finset.univ : Finset X).softmax u x)⁻¹ := by
    rw [inv_softmax_univ_eq_sum_exp_sub, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      sub_self, Real.exp_zero, ← card_erase_univ_eq_sub_one x]
    have hsum : ((Finset.univ.erase x).card : ℝ) * Real.exp (-R) ≤
        ∑ y ∈ Finset.univ.erase x, Real.exp (u y - u x) :=
      (by simp : ((Finset.univ.erase x).card : ℝ) * Real.exp (-R) =
        ∑ _ ∈ Finset.univ.erase x, Real.exp (-R)).trans_le
        (Finset.sum_le_sum fun y _ ↦ Real.exp_le_exp.mpr (abs_le.mp (hu y x)).1)
    linarith
  simpa only [one_div, inv_inv] using inv_anti₀ hdenom_pos hle_inv

/-- Lower bound on `Finset.univ.softmax u x` when `∀ y, |u y| ≤ C` (`R = 2 * C`). -/
theorem one_div_le_softmax_univ_of_forall_abs_le {X : Type*} [Fintype X] {u : X → ℝ} {C : ℝ}
    (hu : ∀ y : X, |u y| ≤ C) (x : X) :
    1 / (1 + (Fintype.card X - 1 : ℝ) * Real.exp (2 * C)) ≤
      (Finset.univ : Finset X).softmax u x :=
  one_div_le_softmax_univ_of_forall_abs_sub_le
    (fun y z ↦ by linarith [abs_sub (u y) (u z), hu y, hu z]) x

/-- Upper bound on `Finset.univ.softmax u x` when `∀ y, |u y| ≤ C` (`R = 2 * C`). -/
theorem softmax_univ_le_one_div_of_forall_abs_le {X : Type*} [Fintype X] {u : X → ℝ} {C : ℝ}
    (hu : ∀ y : X, |u y| ≤ C) (x : X) :
    (Finset.univ : Finset X).softmax u x ≤
      1 / (1 + (Fintype.card X - 1 : ℝ) * Real.exp (-(2 * C))) :=
  softmax_univ_le_one_div_of_forall_abs_sub_le
    (fun y z ↦ by linarith [abs_sub (u y) (u z), hu y, hu z]) x

end SoftmaxRatioAndScoreBounds

end Finset

namespace ProbabilityTheory

section SoftmaxProbDist

variable {X : Type*} [Fintype X]

/-- On a nonempty finite type `X`, `Finset.univ.softmax u` is a probability distribution. -/
theorem isProbDist_softmax_univ [Nonempty X] (u : X → ℝ) :
    IsProbDist ((Finset.univ : Finset X).softmax u) :=
  isProbDist_iff.mpr ⟨fun x ↦ Finset.univ.softmax_nonneg u x,
    Finset.sum_softmax Finset.univ_nonempty u⟩

/-- Sharp `1/2`-Lipschitz total-variation perturbation bound for `Finset.univ.softmax`. -/
theorem tvDistVec_softmax_le [Nonempty X] (u v : X → ℝ) :
    tvDistVec ((Finset.univ : Finset X).softmax u) ((Finset.univ : Finset X).softmax v) ≤
      (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |u x - v x|) := by
  rw [tvDistVec_apply]
  exact mul_le_mul_of_nonneg_left (Finset.sum_abs_softmax_sub_le u v) (by norm_num)

/-- Uniform-bound specialization of `ProbabilityTheory.tvDistVec_softmax_le` on any finite `X`. -/
theorem tvDistVec_softmax_le_of_forall_le {u v : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (huv : ∀ x : X, |u x - v x| ≤ C) :
    tvDistVec ((Finset.univ : Finset X).softmax u)
      ((Finset.univ : Finset X).softmax v) ≤ C / 2 := by
  rw [tvDistVec_apply]; linarith [Finset.sum_abs_softmax_sub_le_of_forall_le hC huv]

end SoftmaxProbDist

/-! ### 2. Discrete Channel Pushforward, Overlap Contraction, and Bayes Filter Stability -/

section PushDistAndOverlap

/-- Pushforward of `μ : S → ℝ` through a discrete transition kernel `K : S → O → ℝ`. -/
@[expose]
noncomputable def pushDist {S O : Type*} [Fintype S] (K : S → O → ℝ) (μ : S → ℝ) (o : O) : ℝ :=
  ∑ s : S, μ s * K s o

/-- Definitional unfolding of `ProbabilityTheory.pushDist`. -/
theorem pushDist_def {S O : Type*} [Fintype S] (K : S → O → ℝ) (μ : S → ℝ) :
    pushDist K μ = fun o ↦ ∑ s : S, μ s * K s o := rfl

/-- Pointwise evaluation of `ProbabilityTheory.pushDist`. -/
@[simp, grind =]
theorem pushDist_apply {S O : Type*} [Fintype S] (K : S → O → ℝ) (μ : S → ℝ) (o : O) :
    pushDist K μ o = ∑ s : S, μ s * K s o := rfl

/-- Nonnegativity of `pushDist K μ o` under nonnegative weights and kernel entries. -/
theorem pushDist_nonneg {S O : Type*} [Fintype S] {K : S → O → ℝ} {μ : S → ℝ}
    (hμ : ∀ s, 0 ≤ μ s) (hK : ∀ s o, 0 ≤ K s o) (o : O) : 0 ≤ pushDist K μ o :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (hμ s) (hK s o)

/-- Mass preservation of `pushDist` under row-normalized kernels (`∀ s, ∑ o, K s o = 1`). -/
theorem sum_pushDist {S O : Type*} [Fintype S] [Fintype O] {K : S → O → ℝ}
    (hK : ∀ s, ∑ o : O, K s o = 1) (μ : S → ℝ) :
    ∑ o : O, pushDist K μ o = ∑ s : S, μ s := by
  simp_rw [pushDist_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum, hK s, mul_one]

/-- Pushing a probability distribution `μ` through a stochastic kernel `K` yields `IsProbDist`. -/
theorem isProbDist_pushDist {S O : Type*} [Fintype S] [Fintype O] {K : S → O → ℝ} {μ : S → ℝ}
    (hμ : IsProbDist μ) (hK : ∀ s, IsProbDist (K s)) : IsProbDist (pushDist K μ) :=
  isProbDist_iff.mpr ⟨pushDist_nonneg hμ.nonneg (fun s o ↦ (hK s).nonneg o),
    (sum_pushDist (fun s ↦ (hK s).sum_eq_one) μ).trans hμ.sum_eq_one⟩

/-- Chapman–Kolmogorov associativity of `pushDist` under composition of discrete kernels. -/
theorem pushDist_comp {S S' O : Type*} [Fintype S] [Fintype S']
    (K₁ : S → S' → ℝ) (K₂ : S' → O → ℝ) (μ : S → ℝ) :
    pushDist K₂ (pushDist K₁ μ) = pushDist (fun s o ↦ ∑ s' : S', K₁ s s' * K₂ s' o) μ := by
  ext o; simp only [pushDist_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- On a square state space `S`, `pushDist P μ` agrees with `μ ᵥ* P`. -/
theorem pushDist_eq_vecMul {S : Type*} [Fintype S] (P : Matrix S S ℝ) (μ : S → ℝ) :
    pushDist P μ = μ ᵥ* P := rfl

/-- Pairwise minimum-overlap (Doeblin) coefficient of a discrete kernel `K : S → O → ℝ`. -/
@[expose]
noncomputable def kernelOverlap {S O : Type*} [Fintype S] [Nonempty S] [Fintype O]
    (K : S → O → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun ss' : S × S ↦ ∑ o : O, min (K ss'.1 o) (K ss'.2 o))

/-- Definitional unfolding of `ProbabilityTheory.kernelOverlap`. -/
theorem kernelOverlap_def {S O : Type*} [Fintype S] [Nonempty S] [Fintype O] (K : S → O → ℝ) :
    kernelOverlap K = Finset.univ.inf' Finset.univ_nonempty
      (fun ss' : S × S ↦ ∑ o : O, min (K ss'.1 o) (K ss'.2 o)) := rfl

/-- Pairwise upper bound `kernelOverlap K ≤ ∑ o, min (K s o) (K s' o)`. -/
theorem kernelOverlap_le_sum_min {S O : Type*} [Fintype S] [Nonempty S] [Fintype O]
    (K : S → O → ℝ) (s s' : S) : kernelOverlap K ≤ ∑ o : O, min (K s o) (K s' o) :=
  Finset.inf'_le (f := fun ss' : S × S ↦ ∑ o : O, min (K ss'.1 o) (K ss'.2 o))
    (Finset.mem_univ (s, s'))

/-- Nonnegativity of `kernelOverlap K` for entrywise nonnegative kernels. -/
theorem kernelOverlap_nonneg {S O : Type*} [Fintype S] [Nonempty S] [Fintype O] {K : S → O → ℝ}
    (hK : ∀ s o, 0 ≤ K s o) : 0 ≤ kernelOverlap K :=
  Finset.le_inf' Finset.univ_nonempty _ fun ss' _ ↦
    Finset.sum_nonneg fun o _ ↦ le_min (hK ss'.1 o) (hK ss'.2 o)

/-- For any stochastic kernel `K`, `kernelOverlap K ≤ 1`. -/
theorem kernelOverlap_le_one {S O : Type*} [Fintype S] [Nonempty S] [Fintype O] {K : S → O → ℝ}
    (hK : ∀ s, IsProbDist (K s)) : kernelOverlap K ≤ 1 := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  exact (kernelOverlap_le_sum_min K s₀ s₀).trans_eq (by simp [(hK s₀).sum_eq_one])

/-- Uniform entrywise minorization `∀ s o, p_min ≤ K s o` gives `card O * p_min ≤ kernelOverlap K`.
-/
theorem le_kernelOverlap_of_forall_le {S O : Type*} [Fintype S] [Nonempty S] [Fintype O]
    {K : S → O → ℝ} {p_min : ℝ} (hK : ∀ s o, p_min ≤ K s o) :
    (Fintype.card O : ℝ) * p_min ≤ kernelOverlap K :=
  Finset.le_inf' Finset.univ_nonempty _ fun ss' _ ↦
    (by simp [mul_comm] : (Fintype.card O : ℝ) * p_min = ∑ _ : O, p_min).trans_le
      (Finset.sum_le_sum fun o _ ↦ le_min (hK ss'.1 o) (hK ss'.2 o))

private lemma two_mul_min_add_abs_sub (a b : ℝ) : 2 * min a b + |a - b| = a + b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Exact overlap–total-variation duality `∑ o, min (μ o) (ν o) = 1 - tvDistVec μ ν`. -/
theorem sum_min_eq_one_sub_tvDistVec {O : Type*} [Fintype O] {μ ν : O → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    ∑ o : O, min (μ o) (ν o) = 1 - tvDistVec μ ν := by
  have hsum : 2 * ∑ o : O, min (μ o) (ν o) + ∑ o : O, |μ o - ν o| =
      (∑ o : O, μ o) + (∑ o : O, ν o) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ ↦ two_mul_min_add_abs_sub (μ o) (ν o)
  rw [hμ.sum_eq_one, hν.sum_eq_one] at hsum; rw [tvDistVec_apply]; linarith

/-- Exact rowwise total-variation representation of `kernelOverlap` for stochastic kernels. -/
theorem kernelOverlap_eq_one_sub_sup'_tvDistVec {S O : Type*} [Fintype S] [Nonempty S] [Fintype O]
    {K : S → O → ℝ} (hK : ∀ s, IsProbDist (K s)) :
    kernelOverlap K = 1 - Finset.univ.sup' Finset.univ_nonempty
      (fun ss' : S × S ↦ tvDistVec (K ss'.1) (K ss'.2)) := by
  have hcongr : kernelOverlap K = Finset.univ.inf' Finset.univ_nonempty
      (fun ss' : S × S ↦ 1 - tvDistVec (K ss'.1) (K ss'.2)) := by
    rw [kernelOverlap_def]
    exact Finset.inf'_congr Finset.univ_nonempty rfl fun ss' _ ↦
      sum_min_eq_one_sub_tvDistVec (hK ss'.1) (hK ss'.2)
  rw [hcongr]
  obtain ⟨ss₀, _, hss₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := S × S))
    (fun ss' : S × S ↦ tvDistVec (K ss'.1) (K ss'.2))
  exact le_antisymm (hss₀ ▸ Finset.inf'_le
      (f := fun ss' : S × S ↦ 1 - tvDistVec (K ss'.1) (K ss'.2)) (Finset.mem_univ ss₀))
    (Finset.le_inf' Finset.univ_nonempty _ fun ss' _ ↦ sub_le_sub_left
      (Finset.le_sup' (f := fun pq : S × S ↦ tvDistVec (K pq.1) (K pq.2)) (Finset.mem_univ ss')) 1)

/-- Bridge between `kernelOverlap` and `Matrix.dobrushinCoeff`:
`1 - kernelOverlap P = Matrix.dobrushinCoeff P`. -/
theorem one_sub_kernelOverlap_eq_dobrushinCoeff {S : Type*} [Fintype S] [Nonempty S]
    (P : Matrix S S ℝ) : 1 - kernelOverlap P = Matrix.dobrushinCoeff P :=
  (congrArg (1 - ·) (kernelOverlap_def P)).trans (Matrix.dobrushinCoeff_def P).symm

/-- Dobrushin total-variation contraction for discrete channel pushforwards:
`tvDistVec (pushDist K μ) (pushDist K ν) ≤ (1 - kernelOverlap K) * tvDistVec μ ν`. -/
theorem tvDistVec_pushDist_le {S O : Type*} [Fintype S] [Nonempty S] [Fintype O]
    {K : S → O → ℝ} {μ ν : S → ℝ} (hK : ∀ s, IsProbDist (K s))
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    tvDistVec (pushDist K μ) (pushDist K ν) ≤ (1 - kernelOverlap K) * tvDistVec μ ν := by
  set τ : ℝ := tvDistVec μ ν
  by_cases hτ : τ = 0
  · simp [tvDistVec_eq_zero_iff.mp hτ, τ]
  · have hτ_pos : 0 < τ := lt_of_le_of_ne (tvDistVec_nonneg μ ν) (Ne.symm hτ)
    let p : S → ℝ := fun s ↦ max (μ s - ν s) 0
    let q : S → ℝ := fun s ↦ max (ν s - μ s) 0
    have hp0 : ∀ s, 0 ≤ p s := fun _ ↦ le_max_right _ _
    have hq0 : ∀ s, 0 ≤ q s := fun _ ↦ le_max_right _ _
    have hpq_sub : ∀ s, p s - q s = μ s - ν s := fun s ↦ by
      dsimp only [p, q]; rcases le_total (ν s) (μ s) with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_sub, neg_sub]
    have hpq_add : ∀ s, p s + q s = |μ s - ν s| := fun s ↦ by
      dsimp only [p, q]; rcases le_total (ν s) (μ s) with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero,
          abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_add,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    have hsum_sub : ∑ s : S, p s - ∑ s : S, q s = 0 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hpq_sub, Finset.sum_sub_distrib, hμ.sum_eq_one, hν.sum_eq_one, sub_self]
    have hτ_def : τ = (1 / 2 : ℝ) * ∑ s : S, |μ s - ν s| := tvDistVec_apply μ ν
    have hsum_add : ∑ s : S, p s + ∑ s : S, q s = 2 * τ := by
      rw [← Finset.sum_add_distrib]; simp_rw [hpq_add]; linarith
    have hp_sum : ∑ s : S, p s = τ := by linarith
    have hq_sum : ∑ s : S, q s = τ := by linarith
    have hpt_decomp : ∀ o : O, τ * (pushDist K μ o - pushDist K ν o) =
        ∑ s : S, ∑ s' : S, p s * q s' * (K s o - K s' o) := fun o ↦ by
      calc τ * (pushDist K μ o - pushDist K ν o)
          = τ * ∑ s : S, (p s - q s) * K s o := by
              simp only [pushDist_apply, ← Finset.sum_sub_distrib, ← sub_mul, hpq_sub]
        _ = (∑ s' : S, q s') * (∑ s : S, p s * K s o) -
              (∑ s : S, p s) * (∑ s' : S, q s' * K s' o) := by
              simp_rw [sub_mul, Finset.sum_sub_distrib]; rw [hp_sum, hq_sum, mul_sub]
        _ = ∑ s : S, ∑ s' : S, p s * q s' * (K s o - K s' o) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib]
              congr 1
              · rw [Finset.sum_comm, Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ ↦ ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              · rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ ↦ ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrow : ∀ s s' : S, ∑ o : O, |K s o - K s' o| ≤ 2 * (1 - kernelOverlap K) := fun s s' ↦ by
      have hm := kernelOverlap_le_sum_min K s s'
      rw [sum_min_eq_one_sub_tvDistVec (hK s) (hK s'), tvDistVec_apply] at hm; linarith
    have hmain : τ * (2 * tvDistVec (pushDist K μ) (pushDist K ν)) ≤
        τ * (2 * ((1 - kernelOverlap K) * τ)) := by
      have hLHS : τ * (2 * tvDistVec (pushDist K μ) (pushDist K ν)) =
          ∑ o : O, |τ * (pushDist K μ o - pushDist K ν o)| := by
        rw [tvDistVec_apply, show τ * (2 * ((1 / 2 : ℝ) *
            ∑ o : O, |pushDist K μ o - pushDist K ν o|)) =
          τ * ∑ o : O, |pushDist K μ o - pushDist K ν o| by ring, Finset.mul_sum]
        exact Finset.sum_congr rfl fun o _ ↦ by rw [abs_mul, abs_of_pos hτ_pos]
      rw [hLHS]
      calc ∑ o : O, |τ * (pushDist K μ o - pushDist K ν o)|
          = ∑ o : O, |∑ s : S, ∑ s' : S, p s * q s' * (K s o - K s' o)| :=
              Finset.sum_congr rfl fun o _ ↦ by rw [hpt_decomp o]
        _ ≤ ∑ o : O, ∑ s : S, ∑ s' : S, p s * q s' * |K s o - K s' o| :=
              Finset.sum_le_sum fun o _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun s _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun s' _ ↦ by
                    rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 s) (hq0 s'))]))
        _ = ∑ s : S, ∑ s' : S, p s * q s' * ∑ o : O, |K s o - K s' o| := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ s : S, ∑ s' : S, p s * q s' * (2 * (1 - kernelOverlap K)) :=
              Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun s' _ ↦
                mul_le_mul_of_nonneg_left (hrow s s') (mul_nonneg (hp0 s) (hq0 s'))
        _ = (∑ s : S, p s) * (∑ s' : S, q s') * (2 * (1 - kernelOverlap K)) := by
              simp_rw [← Finset.sum_mul, mul_assoc, ← Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul]
        _ = τ * (2 * ((1 - kernelOverlap K) * τ)) := by rw [hp_sum, hq_sum]; ring
    linarith [le_of_mul_le_mul_left hmain hτ_pos]

/-- Weighted rowwise total-variation bound for channel perturbations. -/
theorem tvDistVec_pushDist_le_sum {S O : Type*} [Fintype S] [Fintype O] {μ : S → ℝ}
    (hμ : IsProbDist μ) (K K' : S → O → ℝ) :
    tvDistVec (pushDist K μ) (pushDist K' μ) ≤ ∑ s : S, μ s * tvDistVec (K s) (K' s) := by
  simp only [tvDistVec_apply, pushDist_apply]
  calc (1 / 2 : ℝ) * ∑ o : O, |∑ s : S, μ s * K s o - ∑ s : S, μ s * K' s o|
      ≤ (1 / 2 : ℝ) * ∑ o : O, ∑ s : S, μ s * |K s o - K' s o| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ ↦ by
          rw [← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_nonneg (hμ.nonneg s)])) (by norm_num)
    _ = ∑ s : S, (1 / 2 : ℝ) * (μ s * ∑ o : O, |K s o - K' s o|) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum]
    _ = ∑ s : S, μ s * ((1 / 2 : ℝ) * ∑ o : O, |K s o - K' s o|) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Supremum rowwise total-variation bound for channel perturbations. -/
theorem tvDistVec_pushDist_le_sup' {S O : Type*} [Fintype S] [Fintype O] {μ : S → ℝ}
    (hμ : IsProbDist μ) (K K' : S → O → ℝ) :
    tvDistVec (pushDist K μ) (pushDist K' μ) ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hμ.nonempty)
        (fun s ↦ tvDistVec (K s) (K' s)) := by
  set M := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hμ.nonempty)
    (fun s ↦ tvDistVec (K s) (K' s))
  have hleM : ∀ s : S, tvDistVec (K s) (K' s) ≤ M :=
    fun s ↦ Finset.le_sup' (f := fun s' ↦ tvDistVec (K s') (K' s')) (Finset.mem_univ s)
  calc tvDistVec (pushDist K μ) (pushDist K' μ)
      ≤ ∑ s : S, μ s * tvDistVec (K s) (K' s) := tvDistVec_pushDist_le_sum hμ K K'
    _ ≤ ∑ s : S, μ s * M :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hleM s) (hμ.nonneg s)
    _ = M := by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]

/-- Uniform rowwise total-variation bound for channel perturbations. -/
theorem tvDistVec_pushDist_le_of_forall_le {S O : Type*} [Fintype S] [Fintype O] {μ : S → ℝ}
    (hμ : IsProbDist μ) {K K' : S → O → ℝ} {C : ℝ} (hK : ∀ s, tvDistVec (K s) (K' s) ≤ C) :
    tvDistVec (pushDist K μ) (pushDist K' μ) ≤ C :=
  (tvDistVec_pushDist_le_sup' hμ K K').trans
    (Finset.sup'_le (Finset.univ_nonempty_iff.mpr hμ.nonempty) _ fun s _ ↦ hK s)

end PushDistAndOverlap

section BayesPosteriorAndFilter

/-- Discrete Bayesian posterior distribution on `S` given observation kernel `Φ : S → O → ℝ`,
prior `μ : S → ℝ`, and observation `o : O`, falling back to `μ` when `pushDist Φ μ o = 0`. -/
@[expose]
noncomputable def bayesPosteriorDist {S O : Type*} [Fintype S]
    (Φ : S → O → ℝ) (μ : S → ℝ) (o : O) (s : S) : ℝ :=
  if pushDist Φ μ o = 0 then μ s else (μ s * Φ s o) / pushDist Φ μ o

/-- Definitional unfolding of `ProbabilityTheory.bayesPosteriorDist`. -/
theorem bayesPosteriorDist_def {S O : Type*} [Fintype S]
    (Φ : S → O → ℝ) (μ : S → ℝ) (o : O) :
    bayesPosteriorDist Φ μ o =
      fun s ↦ if pushDist Φ μ o = 0 then μ s else (μ s * Φ s o) / pushDist Φ μ o := rfl

/-- Pointwise evaluation of `ProbabilityTheory.bayesPosteriorDist`. -/
@[simp, grind =]
theorem bayesPosteriorDist_apply {S O : Type*} [Fintype S]
    (Φ : S → O → ℝ) (μ : S → ℝ) (o : O) (s : S) :
    bayesPosteriorDist Φ μ o s =
      if pushDist Φ μ o = 0 then μ s else (μ s * Φ s o) / pushDist Φ μ o := rfl

/-- Evaluation of `bayesPosteriorDist` when `0 < pushDist Φ μ o`. -/
theorem bayesPosteriorDist_of_pushDist_pos {S O : Type*} [Fintype S]
    {Φ : S → O → ℝ} {μ : S → ℝ} {o : O} (hpos : 0 < pushDist Φ μ o) (s : S) :
    bayesPosteriorDist Φ μ o s = (μ s * Φ s o) / pushDist Φ μ o := by
  simp only [bayesPosteriorDist_apply, hpos.ne', ↓reduceIte]

/-- `bayesPosteriorDist Φ μ o` is a probability distribution whenever `IsProbDist μ` and `Φ ≥ 0`. -/
theorem isProbDist_bayesPosteriorDist {S O : Type*} [Fintype S] {Φ : S → O → ℝ} {μ : S → ℝ}
    (hμ : IsProbDist μ) (hΦ : ∀ s o, 0 ≤ Φ s o) (o : O) :
    IsProbDist (bayesPosteriorDist Φ μ o) := by
  by_cases hz : pushDist Φ μ o = 0
  · have heq : bayesPosteriorDist Φ μ o = μ :=
      funext fun s ↦ by simp only [bayesPosteriorDist_apply, hz, ↓reduceIte]
    rwa [heq]
  · have hZpos : 0 < pushDist Φ μ o := lt_of_le_of_ne (pushDist_nonneg hμ.nonneg hΦ o) (Ne.symm hz)
    refine isProbDist_iff.mpr ⟨fun s ↦ ?_, ?_⟩
    · rw [bayesPosteriorDist_of_pushDist_pos hZpos]
      exact div_nonneg (mul_nonneg (hμ.nonneg s) (hΦ s o)) hZpos.le
    · simp_rw [bayesPosteriorDist_of_pushDist_pos hZpos]
      rw [← Finset.sum_div, ← pushDist_apply, div_self hz]

private lemma two_mul_pushDist_tvDistVec_bayesPosteriorDist_le {S O : Type*} [Fintype S]
    {Φ Φ' : S → O → ℝ} {μ ν : S → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν)
    (hΦ : ∀ s o, 0 ≤ Φ s o) (hΦ' : ∀ s o, 0 ≤ Φ' s o) (o : O) :
    2 * (pushDist Φ' ν o * tvDistVec (bayesPosteriorDist Φ μ o) (bayesPosteriorDist Φ' ν o)) ≤
      |pushDist Φ μ o - pushDist Φ' ν o| + ∑ s : S, |μ s * Φ s o - ν s * Φ' s o| := by
  set Z₁ : ℝ := pushDist Φ μ o
  set Z₂ : ℝ := pushDist Φ' ν o
  have hZ₁_nonneg : 0 ≤ Z₁ := pushDist_nonneg hμ.nonneg hΦ o
  have hZ₂_nonneg : 0 ≤ Z₂ := pushDist_nonneg hν.nonneg hΦ' o
  by_cases hZ₂ : Z₂ = 0
  · rw [hZ₂, zero_mul, mul_zero]
    exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · have hZ₂_pos : 0 < Z₂ := lt_of_le_of_ne hZ₂_nonneg (Ne.symm hZ₂)
    by_cases hZ₁ : Z₁ = 0
    · have hLHS : 2 * (Z₂ * tvDistVec (bayesPosteriorDist Φ μ o) (bayesPosteriorDist Φ' ν o)) ≤
          2 * Z₂ := by
        nlinarith [tvDistVec_le_one (isProbDist_bayesPosteriorDist hμ hΦ o)
          (isProbDist_bayesPosteriorDist hν hΦ' o)]
      have hzero_term : ∀ s : S, μ s * Φ s o = 0 := fun s ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun s' _ ↦ mul_nonneg (hμ.nonneg s') (hΦ s' o))).mp
          hZ₁ s (Finset.mem_univ s)
      have hsum_eq : ∑ s : S, |μ s * Φ s o - ν s * Φ' s o| = Z₂ := by
        simp_rw [hzero_term, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg (hν.nonneg _) (hΦ' _ o))]
        exact (pushDist_apply Φ' ν o).symm
      have habs_eq : |Z₁ - Z₂| = Z₂ := by rw [hZ₁, zero_sub, abs_neg, abs_of_nonneg hZ₂_nonneg]
      linarith
    · have hZ₁_pos : 0 < Z₁ := lt_of_le_of_ne hZ₁_nonneg (Ne.symm hZ₁)
      have hLHS : 2 * (Z₂ * tvDistVec (bayesPosteriorDist Φ μ o) (bayesPosteriorDist Φ' ν o)) =
          ∑ s : S, |(Z₂ / Z₁) * (μ s * Φ s o) - ν s * Φ' s o| := by
        rw [tvDistVec_apply, show 2 * (Z₂ * ((1 / 2 : ℝ) *
            ∑ s : S, |bayesPosteriorDist Φ μ o s - bayesPosteriorDist Φ' ν o s|)) =
          Z₂ * ∑ s : S, |bayesPosteriorDist Φ μ o s - bayesPosteriorDist Φ' ν o s| by ring,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [bayesPosteriorDist_of_pushDist_pos hZ₁_pos,
          bayesPosteriorDist_of_pushDist_pos hZ₂_pos]
        conv_lhs => rw [← abs_of_pos hZ₂_pos]
        rw [← abs_mul]
        congr 1
        change Z₂ * (μ s * Φ s o / Z₁ - ν s * Φ' s o / Z₂) =
          (Z₂ / Z₁) * (μ s * Φ s o) - ν s * Φ' s o
        field_simp [hZ₁, hZ₂]
      rw [hLHS]
      calc ∑ s : S, |(Z₂ / Z₁) * (μ s * Φ s o) - ν s * Φ' s o|
          ≤ ∑ s : S, ((|Z₁ - Z₂| / Z₁) * (μ s * Φ s o) + |μ s * Φ s o - ν s * Φ' s o|) :=
            Finset.sum_le_sum fun s _ ↦ by
              have hsplit : (Z₂ / Z₁) * (μ s * Φ s o) - ν s * Φ' s o =
                  ((Z₂ - Z₁) / Z₁) * (μ s * Φ s o) + (μ s * Φ s o - ν s * Φ' s o) := by
                field_simp [hZ₁]; ring
              rw [hsplit]
              exact (abs_add_le _ _).trans (add_le_add (by
                rw [abs_mul, abs_div, abs_sub_comm, abs_of_pos hZ₁_pos,
                  abs_of_nonneg (mul_nonneg (hμ.nonneg s) (hΦ s o))]) le_rfl)
        _ = (|Z₁ - Z₂| / Z₁) * Z₁ + ∑ s : S, |μ s * Φ s o - ν s * Φ' s o| := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
        _ = |Z₁ - Z₂| + ∑ s : S, |μ s * Φ s o - ν s * Φ' s o| := by rw [div_mul_cancel₀ _ hZ₁]

/-- **McDonald–Yüksel Expected Bayes Prior Stability Bound** (McDonald & Yüksel 2024, Lemma 3.2). -/
theorem sum_pushDist_tvDistVec_bayesPosteriorDist_le {S O : Type*} [Fintype S] [Nonempty S]
    [Fintype O] {Φ : S → O → ℝ} {μ ν : S → ℝ}
    (hΦ : ∀ s, IsProbDist (Φ s)) (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    ∑ o : O, pushDist Φ ν o *
        tvDistVec (bayesPosteriorDist Φ μ o) (bayesPosteriorDist Φ ν o) ≤
      (2 - kernelOverlap Φ) * tvDistVec μ ν := by
  have hpt : ∀ o : O, 2 * (pushDist Φ ν o *
      tvDistVec (bayesPosteriorDist Φ μ o) (bayesPosteriorDist Φ ν o)) ≤
      |pushDist Φ μ o - pushDist Φ ν o| + ∑ s : S, |μ s - ν s| * Φ s o := fun o ↦ by
    refine (two_mul_pushDist_tvDistVec_bayesPosteriorDist_le hμ hν
      (fun s o' ↦ (hΦ s).nonneg o') (fun s o' ↦ (hΦ s).nonneg o') o).trans_eq ?_
    congr 1; exact Finset.sum_congr rfl fun s _ ↦ by
      rw [← sub_mul, abs_mul, abs_of_nonneg ((hΦ s).nonneg o)]
  have hsum := Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) ↦ hpt o
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hterm1 : ∑ o : O, |pushDist Φ μ o - pushDist Φ ν o| ≤
      2 * ((1 - kernelOverlap Φ) * tvDistVec μ ν) := by
    have hd := tvDistVec_pushDist_le hΦ hμ hν; rw [tvDistVec_apply] at hd; linarith
  have hterm2 : ∑ o : O, ∑ s : S, |μ s - ν s| * Φ s o = 2 * tvDistVec μ ν := by
    rw [Finset.sum_comm]
    have hinner : ∑ s : S, ∑ o : O, |μ s - ν s| * Φ s o = ∑ s : S, |μ s - ν s| :=
      Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum, (hΦ s).sum_eq_one, mul_one]
    rw [hinner, tvDistVec_apply]; ring
  linarith

/-- Weighted observation-channel perturbation bound for `bayesPosteriorDist`. -/
theorem sum_pushDist_tvDistVec_bayesPosteriorDist_channel_le_sum {S O : Type*} [Fintype S]
    [Fintype O] {b : S → ℝ} {Φ Φ' : S → O → ℝ}
    (hb : IsProbDist b) (hΦ : ∀ s, IsProbDist (Φ s)) (hΦ' : ∀ s, IsProbDist (Φ' s)) :
    ∑ o : O, pushDist Φ' b o *
        tvDistVec (bayesPosteriorDist Φ b o) (bayesPosteriorDist Φ' b o) ≤
      ∑ s : S, b s * ∑ o : O, |Φ s o - Φ' s o| := by
  have hpt : ∀ o : O, 2 * (pushDist Φ' b o *
      tvDistVec (bayesPosteriorDist Φ b o) (bayesPosteriorDist Φ' b o)) ≤
      |pushDist Φ b o - pushDist Φ' b o| + ∑ s : S, b s * |Φ s o - Φ' s o| := fun o ↦ by
    refine (two_mul_pushDist_tvDistVec_bayesPosteriorDist_le hb hb
      (fun s o' ↦ (hΦ s).nonneg o') (fun s o' ↦ (hΦ' s).nonneg o') o).trans_eq ?_
    congr 1; exact Finset.sum_congr rfl fun s _ ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hb.nonneg s)]
  have hsum := Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) ↦ hpt o
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hpush : ∑ o : O, |pushDist Φ b o - pushDist Φ' b o| ≤
      ∑ s : S, b s * ∑ o : O, |Φ s o - Φ' s o| := by
    have htv := tvDistVec_pushDist_le_sum hb Φ Φ'
    simp only [tvDistVec_apply] at htv
    have hmul : ∑ s : S, b s * ((1 / 2 : ℝ) * ∑ o : O, |Φ s o - Φ' s o|) =
        (1 / 2 : ℝ) * ∑ s : S, b s * ∑ o : O, |Φ s o - Φ' s o| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hcomm : ∑ o : O, ∑ s : S, b s * |Φ s o - Φ' s o| =
      ∑ s : S, b s * ∑ o : O, |Φ s o - Φ' s o| := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  linarith

/-- Supremum observation-channel perturbation bound in total variation. -/
theorem sum_pushDist_tvDistVec_bayesPosteriorDist_channel_le_sup' {S O : Type*} [Fintype S]
    [Fintype O] {b : S → ℝ} {Φ Φ' : S → O → ℝ}
    (hb : IsProbDist b) (hΦ : ∀ s, IsProbDist (Φ s)) (hΦ' : ∀ s, IsProbDist (Φ' s)) :
    ∑ o : O, pushDist Φ' b o *
        tvDistVec (bayesPosteriorDist Φ b o) (bayesPosteriorDist Φ' b o) ≤
      2 * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hb.nonempty)
        (fun s ↦ tvDistVec (Φ s) (Φ' s)) := by
  set M := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hb.nonempty)
    (fun s ↦ tvDistVec (Φ s) (Φ' s))
  have hle2M : ∀ s : S, ∑ o : O, |Φ s o - Φ' s o| ≤ 2 * M := fun s ↦ by
    have hs : tvDistVec (Φ s) (Φ' s) ≤ M :=
      Finset.le_sup' (f := fun s' ↦ tvDistVec (Φ s') (Φ' s')) (Finset.mem_univ s)
    rw [tvDistVec_apply] at hs; linarith
  calc ∑ o : O, pushDist Φ' b o *
          tvDistVec (bayesPosteriorDist Φ b o) (bayesPosteriorDist Φ' b o)
      ≤ ∑ s : S, b s * ∑ o : O, |Φ s o - Φ' s o| :=
          sum_pushDist_tvDistVec_bayesPosteriorDist_channel_le_sum hb hΦ hΦ'
    _ ≤ ∑ s : S, b s * (2 * M) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hle2M s) (hb.nonneg s)
    _ = 2 * M := by rw [← Finset.sum_mul, hb.sum_eq_one, one_mul]

/-- Uniform $\ell_1$ observation-channel perturbation bound for `bayesPosteriorDist`. -/
theorem sum_pushDist_tvDistVec_bayesPosteriorDist_channel_le {S O : Type*} [Fintype S]
    [Fintype O] {b : S → ℝ} {Φ Φ' : S → O → ℝ} {ℓ_Φ : ℝ}
    (hb : IsProbDist b) (hΦ : ∀ s, IsProbDist (Φ s)) (hΦ' : ∀ s, IsProbDist (Φ' s))
    (hℓ : ∀ s, ∑ o : O, |Φ s o - Φ' s o| ≤ ℓ_Φ) :
    ∑ o : O, pushDist Φ' b o *
        tvDistVec (bayesPosteriorDist Φ b o) (bayesPosteriorDist Φ' b o) ≤ ℓ_Φ :=
  (sum_pushDist_tvDistVec_bayesPosteriorDist_channel_le_sum hb hΦ hΦ').trans
    ((Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hℓ s) (hb.nonneg s)).trans_eq
      (by rw [← Finset.sum_mul, hb.sum_eq_one, one_mul]))

/-- Change-of-measure bound for `[0, 1]`-valued functions on a finite observation space. -/
theorem sum_mul_le_add_tvDistVec {O : Type*} [Fintype O] {q₁ q₂ f : O → ℝ}
    (hq₁ : IsProbDist q₁) (hq₂ : IsProbDist q₂) (hf0 : ∀ o, 0 ≤ f o) (hf1 : ∀ o, f o ≤ 1) :
    ∑ o : O, q₁ o * f o ≤ ∑ o : O, q₂ o * f o + tvDistVec q₁ q₂ := by
  classical
  let A : Finset O := Finset.univ.filter (fun o ↦ 0 ≤ q₁ o - q₂ o)
  suffices hdiff : ∑ o : O, (q₁ o - q₂ o) * f o ≤ tvDistVec q₁ q₂ by
    simp_rw [sub_mul, Finset.sum_sub_distrib] at hdiff; linarith
  rw [← Finset.sum_add_sum_compl A]
  have hA : ∑ o ∈ A, (q₁ o - q₂ o) * f o ≤ ∑ o ∈ A, (q₁ o - q₂ o) :=
    Finset.sum_le_sum fun o ho ↦ by
      simpa using mul_le_mul_of_nonneg_left (hf1 o) (Finset.mem_filter.mp ho).2
  have hAc : ∑ o ∈ Aᶜ, (q₁ o - q₂ o) * f o ≤ 0 :=
    Finset.sum_nonpos fun o ho ↦ mul_nonpos_of_nonpos_of_nonneg
      (not_le.mp (by simpa [A] using ho)).le (hf0 o)
  have htv : |∑ o ∈ A, (q₁ o - q₂ o)| ≤ tvDistVec q₁ q₂ :=
    abs_sum_sub_le_tvDistVec (hq₁.sum_eq_one.trans hq₂.sum_eq_one.symm) A
  linarith [le_abs_self (∑ o ∈ A, (q₁ o - q₂ o))]

/-- One-step discrete Bayesian filter update (predict-then-update):
`bayesPosteriorDist Φ (pushDist P b) o`. -/
@[expose]
noncomputable def bayesFilterStep {S O : Type*} [Fintype S]
    (P : S → S → ℝ) (Φ : S → O → ℝ) (b : S → ℝ) (o : O) : S → ℝ :=
  bayesPosteriorDist Φ (pushDist P b) o

/-- Definitional unfolding of `ProbabilityTheory.bayesFilterStep`. -/
theorem bayesFilterStep_def {S O : Type*} [Fintype S]
    (P : S → S → ℝ) (Φ : S → O → ℝ) (b : S → ℝ) (o : O) :
    bayesFilterStep P Φ b o = bayesPosteriorDist Φ (pushDist P b) o := rfl

/-- Pointwise evaluation of `ProbabilityTheory.bayesFilterStep`. -/
@[simp, grind =]
theorem bayesFilterStep_apply {S O : Type*} [Fintype S]
    (P : S → S → ℝ) (Φ : S → O → ℝ) (b : S → ℝ) (o : O) (s : S) :
    bayesFilterStep P Φ b o s = bayesPosteriorDist Φ (pushDist P b) o s := rfl

/-- `bayesFilterStep P Φ b o` is a probability distribution whenever `b` is a probability
distribution, `P` is stochastic, and `Φ` is entrywise nonnegative. -/
theorem isProbDist_bayesFilterStep {S O : Type*} [Fintype S]
    {P : S → S → ℝ} {Φ : S → O → ℝ} {b : S → ℝ}
    (hb : IsProbDist b) (hP : ∀ s, IsProbDist (P s)) (hΦ : ∀ s o, 0 ≤ Φ s o) (o : O) :
    IsProbDist (bayesFilterStep P Φ b o) :=
  isProbDist_bayesPosteriorDist (isProbDist_pushDist hb hP) hΦ o

/-- **Combined One-Step Discrete Bayesian Filter Mismatch Bound**: under true observation marginal
`pushDist ΦStar (pushDist PStar bStar)`, expected posterior TV error satisfies
`≤ (1 - κ_P) * (4 - 3 * κ_Φ) * tvDistVec b bStar + ℓ_Φ + (3 - 2 * κ_Φ) * ℓ_P`. -/
theorem sum_pushDist_tvDistVec_bayesFilterStep_le {S O : Type*} [Fintype S] [Nonempty S]
    [Fintype O] {P PStar : S → S → ℝ} {Φ ΦStar : S → O → ℝ} {b bStar : S → ℝ}
    {κ_P κ_Φ ℓ_P ℓ_Φ : ℝ}
    (hb : IsProbDist b) (hbStar : IsProbDist bStar)
    (hP : ∀ s, IsProbDist (P s)) (hPStar : ∀ s, IsProbDist (PStar s))
    (hΦ : ∀ s, IsProbDist (Φ s)) (hΦStar : ∀ s, IsProbDist (ΦStar s))
    (hκP : κ_P ≤ kernelOverlap PStar) (hκΦ : κ_Φ ≤ kernelOverlap ΦStar)
    (hℓP : ∀ s, tvDistVec (P s) (PStar s) ≤ ℓ_P)
    (hℓΦ : ∀ s, ∑ o : O, |Φ s o - ΦStar s o| ≤ ℓ_Φ) :
    ∑ o : O, pushDist ΦStar (pushDist PStar bStar) o *
        tvDistVec (bayesFilterStep P Φ b o) (bayesFilterStep PStar ΦStar bStar o) ≤
      (1 - κ_P) * (4 - 3 * κ_Φ) * tvDistVec b bStar + ℓ_Φ + (3 - 2 * κ_Φ) * ℓ_P := by
  set μ₁ := pushDist P b; set μ₂ := pushDist PStar b; set μ₃ := pushDist PStar bStar
  have hμ₁ := isProbDist_pushDist hb hP
  have hμ₂ := isProbDist_pushDist hb hPStar
  have hμ₃ := isProbDist_pushDist hbStar hPStar
  set q₁ := pushDist ΦStar μ₁; set q₂ := pushDist ΦStar μ₂; set q₃ := pushDist ΦStar μ₃
  have hq₁ := isProbDist_pushDist hμ₁ hΦStar
  have hq₂ := isProbDist_pushDist hμ₂ hΦStar
  have hq₃ := isProbDist_pushDist hμ₃ hΦStar
  have h1_sub_κΦ : 0 ≤ 1 - κ_Φ := sub_nonneg.mpr (hκΦ.trans (kernelOverlap_le_one hΦStar))
  have h2_sub_κΦ : 0 ≤ 2 - κ_Φ := by linarith
  have htv_12 : tvDistVec μ₁ μ₂ ≤ ℓ_P := tvDistVec_pushDist_le_of_forall_le hb hℓP
  have htv_23 : tvDistVec μ₂ μ₃ ≤ (1 - κ_P) * tvDistVec b bStar :=
    (tvDistVec_pushDist_le hPStar hb hbStar).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hκP 1) (tvDistVec_nonneg b bStar))
  have htv_13 : tvDistVec μ₁ μ₃ ≤ ℓ_P + (1 - κ_P) * tvDistVec b bStar :=
    (tvDistVec_triangle μ₁ μ₂ μ₃).trans (add_le_add htv_12 htv_23)
  have hq_31 : tvDistVec q₃ q₁ ≤ (1 - κ_Φ) * (ℓ_P + (1 - κ_P) * tvDistVec b bStar) := by
    rw [tvDistVec_comm]
    exact (tvDistVec_pushDist_le hΦStar hμ₁ hμ₃).trans
      ((mul_le_mul_of_nonneg_right (sub_le_sub_left hκΦ 1) (tvDistVec_nonneg μ₁ μ₃)).trans
        (mul_le_mul_of_nonneg_left htv_13 h1_sub_κΦ))
  have hq_32 : tvDistVec q₃ q₂ ≤ (1 - κ_Φ) * ((1 - κ_P) * tvDistVec b bStar) := by
    rw [tvDistVec_comm]
    exact (tvDistVec_pushDist_le hΦStar hμ₂ hμ₃).trans
      ((mul_le_mul_of_nonneg_right (sub_le_sub_left hκΦ 1) (tvDistVec_nonneg μ₂ μ₃)).trans
        (mul_le_mul_of_nonneg_left htv_23 h1_sub_κΦ))
  let β₁ : O → S → ℝ := bayesPosteriorDist Φ μ₁
  let β₂ : O → S → ℝ := bayesPosteriorDist ΦStar μ₁
  let β₃ : O → S → ℝ := bayesPosteriorDist ΦStar μ₂
  let β₄ : O → S → ℝ := bayesPosteriorDist ΦStar μ₃
  have hβ₁ := isProbDist_bayesPosteriorDist hμ₁ (fun s o ↦ (hΦ s).nonneg o)
  have hβ₂ := isProbDist_bayesPosteriorDist hμ₁ (fun s o ↦ (hΦStar s).nonneg o)
  have hβ₃ := isProbDist_bayesPosteriorDist hμ₂ (fun s o ↦ (hΦStar s).nonneg o)
  have htri : ∑ o : O, q₃ o * tvDistVec (β₁ o) (β₄ o) ≤
      (∑ o : O, q₃ o * tvDistVec (β₁ o) (β₂ o)) +
        (∑ o : O, q₃ o * tvDistVec (β₂ o) (β₃ o)) +
        (∑ o : O, q₃ o * tvDistVec (β₃ o) (β₄ o)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun o _ ↦ ?_
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (by linarith [tvDistVec_triangle (β₁ o) (β₂ o) (β₄ o),
        tvDistVec_triangle (β₂ o) (β₃ o) (β₄ o)]) (hq₃.nonneg o)
  have hI : ∑ o : O, q₃ o * tvDistVec (β₁ o) (β₂ o) ≤
      ℓ_Φ + (1 - κ_Φ) * (ℓ_P + (1 - κ_P) * tvDistVec b bStar) :=
    (sum_mul_le_add_tvDistVec hq₃ hq₁ (fun _ ↦ tvDistVec_nonneg _ _)
      (fun o ↦ tvDistVec_le_one (hβ₁ o) (hβ₂ o))).trans
      (add_le_add (sum_pushDist_tvDistVec_bayesPosteriorDist_channel_le hμ₁ hΦ hΦStar hℓΦ) hq_31)
  have hII : ∑ o : O, q₃ o * tvDistVec (β₂ o) (β₃ o) ≤
      (2 - κ_Φ) * ℓ_P + (1 - κ_Φ) * ((1 - κ_P) * tvDistVec b bStar) :=
    (sum_mul_le_add_tvDistVec hq₃ hq₂ (fun _ ↦ tvDistVec_nonneg _ _)
      (fun o ↦ tvDistVec_le_one (hβ₂ o) (hβ₃ o))).trans (add_le_add
        ((sum_pushDist_tvDistVec_bayesPosteriorDist_le hΦStar hμ₁ hμ₂).trans
          ((mul_le_mul_of_nonneg_right (sub_le_sub_left hκΦ 2) (tvDistVec_nonneg μ₁ μ₂)).trans
            (mul_le_mul_of_nonneg_left htv_12 h2_sub_κΦ))) hq_32)
  have hIII : ∑ o : O, q₃ o * tvDistVec (β₃ o) (β₄ o) ≤
      (2 - κ_Φ) * ((1 - κ_P) * tvDistVec b bStar) :=
    (sum_pushDist_tvDistVec_bayesPosteriorDist_le hΦStar hμ₂ hμ₃).trans
      ((mul_le_mul_of_nonneg_right (sub_le_sub_left hκΦ 2) (tvDistVec_nonneg μ₂ μ₃)).trans
        (mul_le_mul_of_nonneg_left htv_23 h2_sub_κΦ))
  change ∑ o : O, q₃ o * tvDistVec (β₁ o) (β₄ o) ≤ _; linarith

end BayesPosteriorAndFilter

/-! ### 3. Affine-Drift `[0, 1]`-Valued Process Freedman Time-Average Concentration -/

section AffineDriftConcentration

private lemma condExp_sub_sq_le_condExp_of_unitInterval {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m0) {Y : Ω → ℝ}
    (hY_sm : StronglyMeasurable Y) (hY_bdd : ∀ᵐ ω ∂μ, 0 ≤ Y ω ∧ Y ω ≤ 1) :
    (∀ᵐ ω ∂μ, 0 ≤ μ[Y | m] ω ∧ μ[Y | m] ω ≤ 1) ∧
      (μ[fun ω ↦ ‖Y ω - μ[Y | m] ω‖ ^ 2 | m] ≤ᵐ[μ] μ[Y | m]) := by
  have hY_int : Integrable Y μ := Integrable.of_bound hY_sm.aestronglyMeasurable 1
    (by filter_upwards [hY_bdd] with ω h; rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  have hZ0 : 0 ≤ᵐ[μ] μ[Y | m] := condExp_nonneg (by filter_upwards [hY_bdd] with ω h; exact h.1)
  have hZ1 : μ[Y | m] ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) :=
    (condExp_mono hY_int (integrable_const (1 : ℝ))
      (by filter_upwards [hY_bdd] with ω h; exact h.2)).trans_eq
      (EventuallyEq.of_eq (condExp_const hm (1 : ℝ)))
  have hZ_bdd : ∀ᵐ ω ∂μ, 0 ≤ μ[Y | m] ω ∧ μ[Y | m] ω ≤ 1 := by
    filter_upwards [hZ0, hZ1] with ω h0 h1; exact ⟨h0, h1⟩
  refine ⟨hZ_bdd, ?_⟩
  set Z : Ω → ℝ := μ[Y | m]
  have hZ_sm : StronglyMeasurable Z := stronglyMeasurable_condExp.mono hm
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) μ :=
    Integrable.of_bound (hY_sm.pow 2).aestronglyMeasurable 1 (by
      filter_upwards [hY_bdd] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [h.1, h.2])
  have hZ2_int : Integrable (fun ω ↦ Z ω ^ 2) μ :=
    Integrable.of_bound (hZ_sm.pow 2).aestronglyMeasurable 1 (by
      filter_upwards [hZ_bdd] with ω h
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [h.1, h.2])
  have h2ZY_int : Integrable ((fun ω ↦ 2 * Z ω) * Y) μ :=
    Integrable.of_bound (((hZ_sm.const_mul 2).mul hY_sm).aestronglyMeasurable) 2 (by
      filter_upwards [hY_bdd, hZ_bdd] with ω hY hZ
      have h0 : 0 ≤ 2 * Z ω * Y ω := mul_nonneg (mul_nonneg zero_le_two hZ.1) hY.1
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg h0]; nlinarith [hY.1, hY.2, hZ.1, hZ.2])
  have hexpand : (fun ω ↦ ‖Y ω - Z ω‖ ^ 2) =
      ((fun ω ↦ Y ω ^ 2) - ((fun ω ↦ 2 * Z ω) * Y)) + fun ω ↦ Z ω ^ 2 := by
    ext ω; simp only [Real.norm_eq_abs, sq_abs, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
  rw [hexpand]
  have hpull : μ[(fun ω ↦ 2 * Z ω) * Y | m] =ᵐ[μ] fun ω ↦ 2 * Z ω ^ 2 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_condExp.const_mul 2) h2ZY_int hY_int] with ω hω
    simpa only [Pi.mul_apply, sq, mul_assoc] using hω
  have hZ2_eq : μ[fun ω ↦ Z ω ^ 2 | m] = fun ω ↦ Z ω ^ 2 :=
    condExp_of_stronglyMeasurable hm (stronglyMeasurable_condExp.pow 2) hZ2_int
  have hY2_le : μ[fun ω ↦ Y ω ^ 2 | m] ≤ᵐ[μ] Z :=
    condExp_mono hY2_int hY_int (by filter_upwards [hY_bdd] with ω h; nlinarith [h.1, h.2])
  filter_upwards [condExp_add (hY2_int.sub h2ZY_int) hZ2_int m,
    condExp_sub hY2_int h2ZY_int m, hpull, hY2_le] with ω hadd hsub hp hle
  rw [hZ2_eq] at hadd; simp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
  linarith [sq_nonneg (Z ω)]

private lemma timeAvg_le_of_freedman_and_drift {S M V α c T L : ℝ}
    (hS0 : 0 ≤ S) (hα0 : 0 ≤ α) (hα1 : α < 1) (hc : 0 ≤ c) (hT : 0 < T) (hL : 0 < L)
    (hdriftS : (1 - α) * S ≤ T * c + M)
    (hdriftV : V ≤ α * S + T * c)
    (hfreedman :
      let η := 1 / (2 * α / (1 - α) + 2 / 3 + Real.sqrt (2 * T * c / L))
      let θ := 2 * η / (1 + 2 * η / 3)
      θ * M - MeasureTheory.freedmanCumulant 1 θ * V ≤ L) :
    (1 / T) * S ≤
      2 * c / (1 - α) + (2 / (1 - α)) * Real.sqrt (2 * c * L / T) +
        (L / (T * (1 - α))) * (4 / 3 + 2 * α / (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set invEta : ℝ := 2 * α / (1 - α) + 2 / 3 + Real.sqrt (2 * T * c / L)
  have h_term1_0 : 0 ≤ 2 * α / (1 - α) := div_nonneg (by positivity) h1α.le
  have h_sqrt_0 : 0 ≤ Real.sqrt (2 * T * c / L) := Real.sqrt_nonneg _
  have h_invEta_pos : 0 < invEta := by dsimp only [invEta]; linarith
  set η : ℝ := 1 / invEta
  have hη_pos : 0 < η := one_div_pos.mpr h_invEta_pos
  have h_one_div_η : 1 / η = invEta := one_div_one_div invEta
  set θ : ℝ := 2 * η / (1 + 2 * η / 3)
  have hdenom_pos : 0 < 1 + 2 * η / 3 := by positivity
  have hθ_pos : 0 < θ := div_pos (by positivity) hdenom_pos
  have hcum : MeasureTheory.freedmanCumulant 1 θ = θ * η := by
    rw [MeasureTheory.freedmanCumulant_def]; dsimp only [θ]; field_simp [hdenom_pos.ne']; ring
  have hraw : θ * M - MeasureTheory.freedmanCumulant 1 θ * V ≤ L := hfreedman
  rw [hcum] at hraw
  have hMV : M - η * V ≤ (invEta / 2 + 1 / 3) * L := by
    have hdiv : M - η * V ≤ L / θ := (le_div_iff₀ hθ_pos).mpr (by linarith)
    have hLθ : L / θ = (invEta / 2 + 1 / 3) * L := by
      dsimp only [θ]; rw [← h_one_div_η]; field_simp [hη_pos.ne', hdenom_pos.ne']
    rwa [hLθ] at hdiv
  have hM_le : M ≤ η * α * S + η * (T * c) + (invEta / 2 + 1 / 3) * L := by
    nlinarith [hdriftV, hη_pos]
  have hηα : η * α ≤ (1 - α) / 2 := by
    have hle : 2 * α / (1 - α) ≤ 1 / η := by rw [h_one_div_η]; dsimp only [invEta]; linarith
    rw [div_le_div_iff₀ h1α hη_pos] at hle; linarith
  have hLHS_S : ((1 - α) / 2) * S ≤ (1 - α - η * α) * S :=
    mul_le_mul_of_nonneg_right (by linarith) hS0
  have hηTc : η * (T * c) ≤ (1 / 2 : ℝ) * Real.sqrt (2 * T * c * L) := by
    have hmul1 : η * Real.sqrt (2 * T * c / L) ≤ 1 := by
      dsimp only [η]; rw [one_div_mul_eq_div]
      exact div_le_one_of_le₀ (by dsimp only [invEta]; linarith) h_invEta_pos.le
    have hprod : Real.sqrt (2 * T * c / L) * Real.sqrt (2 * T * c * L) = 2 * T * c := by
      have harg : (2 * T * c / L) * (2 * T * c * L) = (2 * T * c) ^ 2 := by field_simp [hL.ne']
      rw [← Real.sqrt_mul (by positivity), harg, Real.sqrt_sq (by positivity)]
    calc η * (T * c)
        = (η * Real.sqrt (2 * T * c / L)) * ((1 / 2 : ℝ) * Real.sqrt (2 * T * c * L)) := by
            rw [show (η * Real.sqrt (2 * T * c / L)) * ((1 / 2 : ℝ) * Real.sqrt (2 * T * c * L)) =
              (η / 2) * (Real.sqrt (2 * T * c / L) * Real.sqrt (2 * T * c * L)) by ring, hprod]
            ring
      _ ≤ 1 * ((1 / 2 : ℝ) * Real.sqrt (2 * T * c * L)) :=
          mul_le_mul_of_nonneg_right hmul1 (by positivity)
      _ = (1 / 2 : ℝ) * Real.sqrt (2 * T * c * L) := one_mul _
  have hlast : (invEta / 2 + 1 / 3) * L =
      L * (2 / 3 + α / (1 - α)) + (1 / 2 : ℝ) * Real.sqrt (2 * T * c * L) := by
    have hsqrtL : Real.sqrt (2 * T * c / L) * L = Real.sqrt (2 * T * c * L) := by
      calc Real.sqrt (2 * T * c / L) * L
          = Real.sqrt (2 * T * c / L) * Real.sqrt (L ^ 2) := by rw [Real.sqrt_sq hL.le]
        _ = Real.sqrt ((2 * T * c / L) * L ^ 2) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (2 * T * c * L) := by congr 1; field_simp [hL.ne']
    dsimp only [invEta]
    calc ((2 * α / (1 - α) + 2 / 3 + Real.sqrt (2 * T * c / L)) / 2 + 1 / 3) * L
        = L * (2 / 3 + α / (1 - α)) + (1 / 2 : ℝ) * (Real.sqrt (2 * T * c / L) * L) := by
            field_simp [h1α.ne']; ring
      _ = L * (2 / 3 + α / (1 - α)) + (1 / 2 : ℝ) * Real.sqrt (2 * T * c * L) := by rw [hsqrtL]
  have hS_bound : ((1 - α) / 2) * S ≤
      T * c + Real.sqrt (2 * T * c * L) + L * (2 / 3 + α / (1 - α)) := by
    linarith [hdriftS, hM_le, hLHS_S, hηTc, hlast]
  have hscaled := mul_le_mul_of_nonneg_left hS_bound (div_pos zero_lt_two (mul_pos hT h1α)).le
  have hsqrtT : Real.sqrt (2 * T * c * L) / T = Real.sqrt (2 * c * L / T) := by
    rw [div_eq_iff hT.ne']
    calc Real.sqrt (2 * T * c * L)
        = Real.sqrt ((2 * c * L / T) * T ^ 2) := by congr 1; field_simp [hT.ne']
      _ = Real.sqrt (2 * c * L / T) * Real.sqrt (T ^ 2) := Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (2 * c * L / T) * T := by rw [Real.sqrt_sq hT.le]
  calc (1 / T) * S
      = (2 / (T * (1 - α))) * (((1 - α) / 2) * S) := by field_simp [hT.ne', h1α.ne']
    _ ≤ (2 / (T * (1 - α))) *
          (T * c + Real.sqrt (2 * T * c * L) + L * (2 / 3 + α / (1 - α))) := hscaled
    _ = 2 * c / (1 - α) + (2 / (1 - α)) * (Real.sqrt (2 * T * c * L) / T) +
          (L / (T * (1 - α))) * (4 / 3 + 2 * α / (1 - α)) := by
          field_simp [hT.ne', h1α.ne']; ring
    _ = 2 * c / (1 - α) + (2 / (1 - α)) * Real.sqrt (2 * c * L / T) +
          (L / (T * (1 - α))) * (4 / 3 + 2 * α / (1 - α)) := by rw [hsqrtT]

/-- **Freedman Time-Average Concentration under Affine Conditional Drift**: high-probability upper
bound on $\frac{1}{T} \sum_{t=0}^{T-1} X_t$ for adapted $[0, 1]$-valued processes satisfying
$X_0 = 0$ a.s.\ and $\mathbb{E}_\mu[X_{t+1} \mid \mathcal{F}_t] \le \alpha X_t + c$ a.s.\ for
$t + 1 < T$ ($\alpha \in [0, 1)$, $c \ge 0$, $T > 0$). -/
theorem measureReal_timeAvg_le_of_condExp_affine_drift {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX_adap : StronglyAdapted ℱ X) (hX0 : X 0 =ᵐ[μ] 0)
    (hX_bdd : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ X t ω ∧ X t ω ≤ 1)
    {α c : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hc : 0 ≤ c)
    {T : ℕ} (hT : 0 < T)
    (hdrift : ∀ t, t + 1 < T → μ[X (t + 1) | ℱ t] ≤ᵐ[μ] fun ω ↦ α * X t ω + c)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 - δ ≤ μ.real {ω | (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, X t ω ≤
      2 * c / (1 - α) + (2 / (1 - α)) * Real.sqrt (2 * c * Real.log (1 / δ) / T) +
        (Real.log (1 / δ) / (T * (1 - α))) * (4 / 3 + 2 * α / (1 - α))} := by
  have hX_sm : ∀ t, StronglyMeasurable (X t) := fun t ↦ (hX_adap t).mono (ℱ.le t)
  have hX_int : ∀ t, Integrable (X t) μ := fun t ↦
    Integrable.of_bound (hX_sm t).aestronglyMeasurable 1 (by
      filter_upwards [hX_bdd t] with ω h; rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  let d : ℕ → Ω → ℝ := fun k ω ↦ X (k + 1) ω - μ[X (k + 1) | ℱ k] ω
  let M : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, d k ω
  have hd_bdd_var : ∀ k, (∀ᵐ ω ∂μ, 0 ≤ μ[X (k + 1) | ℱ k] ω ∧ μ[X (k + 1) | ℱ k] ω ≤ 1) ∧
      (μ[fun ω ↦ ‖d k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] μ[X (k + 1) | ℱ k]) :=
    fun k ↦ condExp_sub_sq_le_condExp_of_unitInterval (ℱ.le k) (hX_sm (k + 1)) (hX_bdd (k + 1))
  have hd_abs_le : ∀ k, ∀ᵐ ω ∂μ, ‖d k ω‖ ≤ 1 := fun k ↦ by
    filter_upwards [hX_bdd (k + 1), (hd_bdd_var k).1] with ω hX hZ
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by dsimp only [d]; linarith [hX.1, hZ.2], by dsimp only [d]; linarith [hX.2, hZ.1]⟩
  have hM_adap : StronglyAdapted ℱ M := fun n ↦ by
    have hfn : M n = ∑ k ∈ Finset.range n, d k := by ext ω; simp [M]
    rw [hfn]; refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact ((hX_adap (k + 1)).mono (ℱ.mono (Nat.succ_le_of_lt hk))).sub
      (stronglyMeasurable_condExp.mono (ℱ.mono hk.le))
  have hM_L2 : ∀ n, MemLp (M n) 2 μ := fun n ↦ by
    refine MemLp.of_bound ((hM_adap n).mono (ℱ.le n)).aestronglyMeasurable n ?_
    filter_upwards [ae_all_iff.mpr fun k : Fin n ↦ hd_abs_le k] with ω hω
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦
      hω ⟨k, Finset.mem_range.mp hk⟩).trans_eq (by simp))
  have hM_int : ∀ n, Integrable (M n) μ := fun n ↦ (hM_L2 n).integrable one_le_two
  have hd_int : ∀ k, Integrable (d k) μ := fun k ↦ (hX_int (k + 1)).sub integrable_condExp
  have hM_succ : ∀ n ω, M (n + 1) ω - M n ω = d n ω := fun n ω ↦ by
    simp only [M, Finset.sum_range_succ, add_sub_cancel_left]
  have hM_super : Supermartingale M ℱ μ := by
    refine (martingale_nat hM_adap hM_int fun n ↦ ?_).supermartingale
    have hfn : M (n + 1) = M n + d n := by ext ω; simp [M, Finset.sum_range_succ]
    rw [hfn]
    have hMn : μ[M n | ℱ n] = M n := condExp_of_stronglyMeasurable (ℱ.le n) (hM_adap n) (hM_int n)
    have hdn : μ[d n | ℱ n] =ᵐ[μ] 0 := by
      have hcondZ : μ[μ[X (n + 1) | ℱ n] | ℱ n] = μ[X (n + 1) | ℱ n] :=
        condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_condExp integrable_condExp
      change μ[X (n + 1) - μ[X (n + 1) | ℱ n] | ℱ n] =ᵐ[μ] 0
      filter_upwards [condExp_sub (hX_int (n + 1)) integrable_condExp (ℱ n)] with ω hsub
      simp only [Pi.zero_apply]; rw [Pi.sub_apply] at hsub; rw [hsub, hcondZ, sub_self]
    filter_upwards [condExp_add (hM_int n) (hd_int n) (ℱ n), hdn] with ω hadd hd0
    rw [hMn] at hadd; simp only [Pi.add_apply, Pi.zero_apply] at hadd hd0; linarith
  have hM0 : M 0 =ᵐ[μ] 0 := ae_of_all _ fun _ ↦ by simp [M]
  have hM_le_one : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ 1 := fun k ↦ by
    filter_upwards [hd_abs_le k] with ω hω
    rw [hM_succ]; exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hω)
  set N : ℕ := T - 1
  have hTN : T = N + 1 := (Nat.succ_pred_eq_of_pos hT).symm
  set L : ℝ := Real.log (1 / δ)
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set invEta : ℝ := 2 * α / (1 - α) + 2 / 3 + Real.sqrt (2 * (T : ℝ) * c / L)
  have h_invEta_pos : 0 < invEta := by
    have : 0 ≤ 2 * α / (1 - α) := div_nonneg (by positivity) h1α.le
    have : 0 ≤ Real.sqrt (2 * (T : ℝ) * c / L) := Real.sqrt_nonneg _
    dsimp only [invEta]; linarith
  set η₀ : ℝ := 1 / invEta
  have hη₀_pos : 0 < η₀ := one_div_pos.mpr h_invEta_pos
  set θ₀ : ℝ := 2 * η₀ / (1 + 2 * η₀ / 3)
  have hdenom0_pos : 0 < 1 + 2 * η₀ / 3 := by positivity
  have hθ₀_pos : 0 < θ₀ := div_pos (by positivity) hdenom0_pos
  have hθ₀_lt3 : θ₀ * 1 < 3 := by rw [mul_one, div_lt_iff₀ hdenom0_pos]; linarith
  have hZ_super : Supermartingale (MeasureTheory.freedmanProcess M ℱ μ 1 θ₀) ℱ μ :=
    hM_super.freedmanProcess hM0 hM_L2 zero_le_one hM_le_one hθ₀_pos.le hθ₀_lt3
  have hZ0_int : ∫ ω, MeasureTheory.freedmanProcess M ℱ μ 1 θ₀ 0 ω ∂μ ≤ 1 :=
    hM_super.integral_freedmanProcess_le_one hM0 hM_L2 zero_le_one hM_le_one hθ₀_pos.le hθ₀_lt3 0
  let B : Set Ω := {ω | ∃ n : ℕ, 1 / δ ≤ MeasureTheory.freedmanProcess M ℱ μ 1 θ₀ n ω}
  have hB_le : μ.real B ≤ δ := by
    simpa only [B, one_div, inv_inv] using hZ_super.measureReal_exists_ge_le_inv
      (fun n ↦ ae_of_all _ (MeasureTheory.freedmanProcess_nonneg M ℱ μ 1 θ₀ n))
      hZ0_int (one_div_pos.mpr hδ.1)
  have hae_path : ∀ᵐ ω ∂μ,
      (0 ≤ ∑ t ∈ Finset.range T, X t ω) ∧
      ((1 - α) * ∑ t ∈ Finset.range T, X t ω ≤ (T : ℝ) * c + M N ω) ∧
      (MeasureTheory.predictableQuadVariation M ℱ μ N ω ≤
        α * (∑ t ∈ Finset.range T, X t ω) + (T : ℝ) * c) := by
    have hae_bddT : ∀ᵐ ω ∂μ, ∀ t : Fin T, 0 ≤ X t ω :=
      ae_all_iff.mpr fun t ↦ by filter_upwards [hX_bdd t] with ω h; exact h.1
    have hae_drift : ∀ᵐ ω ∂μ, ∀ k : Fin N, μ[X (k + 1) | ℱ k] ω ≤ α * X k ω + c :=
      ae_all_iff.mpr fun k ↦ hdrift k (by omega)
    have hae_var : ∀ᵐ ω ∂μ, ∀ k : Fin N,
        μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω ≤ μ[X (k + 1) | ℱ k] ω :=
      ae_all_iff.mpr fun k ↦ by
        have hfn : (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) = fun ω' ↦ ‖d k ω'‖ ^ 2 :=
          funext fun ω' ↦ by rw [hM_succ]
        rw [hfn]; exact (hd_bdd_var k).2
    filter_upwards [hX0, hae_bddT, hae_drift, hae_var] with ω h0 hpos hdr hvr
    set Sω : ℝ := ∑ t ∈ Finset.range T, X t ω
    have hS0 : 0 ≤ Sω := Finset.sum_nonneg fun t ht ↦ hpos ⟨t, Finset.mem_range.mp ht⟩
    have hS_shift : Sω = ∑ k ∈ Finset.range N, X (k + 1) ω := by
      dsimp only [Sω]; rw [hTN, Finset.sum_range_succ', h0, Pi.zero_apply, add_zero]
    have hsum_N_le_S : ∑ k ∈ Finset.range N, X k ω ≤ Sω := by
      have hsplit : Sω = (∑ k ∈ Finset.range N, X k ω) + X N ω := by
        dsimp only [Sω]; rw [hTN, Finset.sum_range_succ]
      linarith [hpos ⟨N, by omega⟩]
    have hsum_cond : ∑ k ∈ Finset.range N, μ[X (k + 1) | ℱ k] ω ≤ α * Sω + (T : ℝ) * c := by
      calc ∑ k ∈ Finset.range N, μ[X (k + 1) | ℱ k] ω
          ≤ ∑ k ∈ Finset.range N, (α * X k ω + c) :=
            Finset.sum_le_sum fun k hk ↦ hdr ⟨k, Finset.mem_range.mp hk⟩
        _ = α * (∑ k ∈ Finset.range N, X k ω) + (N : ℝ) * c := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
                nsmul_eq_mul]
        _ ≤ α * Sω + (T : ℝ) * c := add_le_add (mul_le_mul_of_nonneg_left hsum_N_le_S hα0)
              (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le T 1)) hc)
    refine ⟨hS0, ?_, ?_⟩
    · have htel : Sω = (∑ k ∈ Finset.range N, μ[X (k + 1) | ℱ k] ω) + M N ω := by
        rw [hS_shift]; dsimp only [M, d]; rw [Finset.sum_sub_distrib]; ring
      linarith
    · rw [MeasureTheory.predictableQuadVariation_def]
      exact (Finset.sum_le_sum fun k hk ↦ hvr ⟨k, Finset.mem_range.mp hk⟩).trans hsum_cond
  set G : Set Ω := {ω | (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, X t ω ≤
    2 * c / (1 - α) + (2 / (1 - α)) * Real.sqrt (2 * c * L / T) +
      (L / (T * (1 - α))) * (4 / 3 + 2 * α / (1 - α))}
  let E : Set Ω := {ω |
    (0 ≤ ∑ t ∈ Finset.range T, X t ω) ∧
    ((1 - α) * ∑ t ∈ Finset.range T, X t ω ≤ (T : ℝ) * c + M N ω) ∧
    (MeasureTheory.predictableQuadVariation M ℱ μ N ω ≤
      α * (∑ t ∈ Finset.range T, X t ω) + (T : ℝ) * c)}
  have hsub : E ⊆ G ∪ B := fun ω hE ↦ by
    by_cases hB : ω ∈ B
    · exact Or.inr hB
    · refine Or.inl ?_
      have hZ_le : MeasureTheory.freedmanProcess M ℱ μ 1 θ₀ N ω ≤ 1 / δ :=
        (not_le.mp fun hge ↦ hB ⟨N, hge⟩).le
      rw [MeasureTheory.freedmanProcess_def, ← Real.exp_log (one_div_pos.mpr hδ.1)] at hZ_le
      exact timeAvg_le_of_freedman_and_drift hE.1 hα0 hα1 hc hT_pos hL_pos hE.2.1 hE.2.2
        (Real.exp_le_exp.mp hZ_le)
  have hE_ae : E =ᵐ[μ] Set.univ := by filter_upwards [hae_path] with ω hω; simp [E, hω]
  have hunion : 1 ≤ μ.real G + μ.real B :=
    ((measureReal_congr hE_ae).trans probReal_univ).symm.trans_le
      ((measureReal_mono hsub).trans (measureReal_union_le G B))
  change 1 - δ ≤ μ.real G; linarith

end AffineDriftConcentration

end ProbabilityTheory

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

namespace Finset

/-- Global sharpness of the Lipschitz constant `1` in `Finset.sum_abs_softmax_sub_le` on `Fin 2`. -/
theorem not_exists_lt_one_sum_abs_softmax_sub_le_fin2 :
    ¬ ∃ L < (1 : ℝ), ∀ u v : Fin 2 → ℝ,
      ∑ x : Fin 2, |(Finset.univ : Finset (Fin 2)).softmax u x -
        (Finset.univ : Finset (Fin 2)).softmax v x| ≤
        L * Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |u x - v x|) := by
  rintro ⟨L, hL, hbound⟩
  set δ : ℝ := min (1 / 2) ((1 - max L 0) / 2)
  have hLmax : max L 0 < 1 := max_lt hL zero_lt_one
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_gap : δ ≤ (1 - max L 0) / 2 := min_le_right _ _
  let u : Fin 2 → ℝ := ![δ / 2, -(δ / 2)]
  let v : Fin 2 → ℝ := ![-(δ / 2), δ / 2]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun x : Fin 2 ↦ |u x - v x|) = δ := by
    have h0 : |u 0 - v 0| = δ := by
      simp only [u, v, Matrix.cons_val_zero, sub_neg_eq_add, add_halves, abs_of_pos hδ_pos]
    have h1 : |u 1 - v 1| = δ := by
      simp only [u, v, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show -(δ / 2) - δ / 2 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
      (h0 ▸ Finset.le_sup' (f := fun x : Fin 2 ↦ |u x - v x|) (Finset.mem_univ 0))
    fin_cases i <;> [exact h0.le; exact h1.le]
  have hZ : ∑ y : Fin 2, Real.exp (u y) = Real.exp (δ / 2) + Real.exp (-(δ / 2)) := by
    rw [Fin.sum_univ_two]; rfl
  have hZv : ∑ y : Fin 2, Real.exp (v y) = Real.exp (δ / 2) + Real.exp (-(δ / 2)) := by
    rw [Fin.sum_univ_two]; dsimp [v]; ring
  have hZ_pos : 0 < Real.exp (δ / 2) + Real.exp (-(δ / 2)) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hdiff_pos : 0 < Real.exp (δ / 2) - Real.exp (-(δ / 2)) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hlhs : ∑ x : Fin 2, |(Finset.univ : Finset (Fin 2)).softmax u x -
      (Finset.univ : Finset (Fin 2)).softmax v x| =
      2 * (Real.exp δ - 1) / (Real.exp δ + 1) := by
    rw [Fin.sum_univ_two, Finset.softmax_apply, Finset.softmax_apply,
      Finset.softmax_apply, Finset.softmax_apply, hZ, hZv]
    dsimp only [u, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsub0 : Real.exp (δ / 2) / (Real.exp (δ / 2) + Real.exp (-(δ / 2))) -
        Real.exp (-(δ / 2)) / (Real.exp (δ / 2) + Real.exp (-(δ / 2))) =
        (Real.exp (δ / 2) - Real.exp (-(δ / 2))) /
          (Real.exp (δ / 2) + Real.exp (-(δ / 2))) := (sub_div _ _ _).symm
    have hsub1 : Real.exp (-(δ / 2)) / (Real.exp (δ / 2) + Real.exp (-(δ / 2))) -
        Real.exp (δ / 2) / (Real.exp (δ / 2) + Real.exp (-(δ / 2))) =
        -((Real.exp (δ / 2) - Real.exp (-(δ / 2))) /
          (Real.exp (δ / 2) + Real.exp (-(δ / 2)))) := by ring
    rw [hsub0, hsub1, abs_neg, abs_of_pos (div_pos hdiff_pos hZ_pos)]
    have hmul_exp : Real.exp (δ / 2) * Real.exp (δ / 2) = Real.exp δ := by
      rw [← Real.exp_add, add_halves]
    have hmul_inv : Real.exp (-(δ / 2)) * Real.exp (δ / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp_pos : 0 < Real.exp δ + 1 := add_pos (Real.exp_pos _) zero_lt_one
    rw [← add_div, div_eq_div_iff hZ_pos.ne' hexp_pos.ne', ← hmul_exp, ← hmul_inv]
    ring
  have hexp_ge : δ + 1 ≤ Real.exp δ := Real.add_one_le_exp δ
  have hexp_neg_ge : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have h1_sub_δ_pos : 0 < 1 - δ := by linarith
  have hexp_le : Real.exp δ ≤ 1 / (1 - δ) := by
    rw [le_div_iff₀ h1_sub_δ_pos]
    exact (mul_le_mul_of_nonneg_left hexp_neg_ge (Real.exp_pos δ).le).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hdenom_le : Real.exp δ + 1 ≤ (2 - δ) / (1 - δ) := by
    have h2 : 1 / (1 - δ) + 1 = (2 - δ) / (1 - δ) := by field_simp [h1_sub_δ_pos.ne']; ring
    linarith
  have h2_sub_δ_pos : 0 < 2 - δ := by linarith
  have hlower : 2 * δ * (1 - δ) / (2 - δ) ≤ 2 * (Real.exp δ - 1) / (Real.exp δ + 1) := by
    calc 2 * δ * (1 - δ) / (2 - δ)
        = (2 * δ) / ((2 - δ) / (1 - δ)) := by field_simp [h1_sub_δ_pos.ne', h2_sub_δ_pos.ne']
      _ ≤ (2 * (Real.exp δ - 1)) / (Real.exp δ + 1) :=
          div_le_div₀ (by linarith) (by linarith) (add_pos (Real.exp_pos _) zero_lt_one) hdenom_le
  have hle_L : 2 * (Real.exp δ - 1) / (Real.exp δ + 1) ≤ max L 0 * δ := by
    have hb := hbound u v; rw [hlhs, hsup] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left L 0) hδ_pos.le)
  have hcomb : 2 * (1 - δ) ≤ max L 0 * (2 - δ) := by
    have hmul := (div_le_iff₀ h2_sub_δ_pos).mp (hlower.trans hle_L); nlinarith [hδ_pos]
  nlinarith [le_max_right L 0, hδ_le_gap, hLmax, hδ_pos, hcomb]

end Finset

namespace ProbabilityTheory

/-- Nontrivial `Fin 2` witness for `sum_pushDist_tvDistVec_bayesFilterStep_le` with non-rank-1
channels and strict one-step total-variation contraction (`≤ 5 / 8 < 1`). -/
theorem exists_fin2_bayesFilterStep_strict_contraction :
    ∃ (P Φ : Fin 2 → Fin 2 → ℝ) (b bStar : Fin 2 → ℝ),
      IsProbDist b ∧ IsProbDist bStar ∧
      (∀ s, IsProbDist (P s)) ∧ (∀ s, IsProbDist (Φ s)) ∧
      P 0 ≠ P 1 ∧ Φ 0 ≠ Φ 1 ∧ tvDistVec b bStar = 1 ∧
      ∑ o : Fin 2, pushDist Φ (pushDist P bStar) o *
        tvDistVec (bayesFilterStep P Φ b o) (bayesFilterStep P Φ bStar o) ≤ 5 / 8 := by
  let P : Fin 2 → Fin 2 → ℝ := fun s s' ↦ if s = s' then 5 / 8 else 3 / 8
  let Φ : Fin 2 → Fin 2 → ℝ := fun s o ↦ if s = o then 3 / 4 else 1 / 4
  let b : Fin 2 → ℝ := ![1, 0]
  let bStar : Fin 2 → ℝ := ![0, 1]
  have hb : IsProbDist b := isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [b],
    by rw [Fin.sum_univ_two]; simp [b]⟩
  have hbStar : IsProbDist bStar := isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [bStar],
    by rw [Fin.sum_univ_two]; simp [bStar]⟩
  have hP : ∀ s, IsProbDist (P s) := fun s ↦ isProbDist_iff.mpr
    ⟨fun s' ↦ by dsimp [P]; split_ifs <;> norm_num,
      by fin_cases s <;> rw [Fin.sum_univ_two] <;> simp [P] <;> norm_num⟩
  have hΦ : ∀ s, IsProbDist (Φ s) := fun s ↦ isProbDist_iff.mpr
    ⟨fun o ↦ by dsimp [Φ]; split_ifs <;> norm_num,
      by fin_cases s <;> rw [Fin.sum_univ_two] <;> simp [Φ] <;> norm_num⟩
  have hP_ne : P 0 ≠ P 1 := fun h ↦ by
    have h0 := congr_fun h 0; dsimp only [P] at h0; norm_num at h0
  have hΦ_ne : Φ 0 ≠ Φ 1 := fun h ↦ by
    have h0 := congr_fun h 0; dsimp only [Φ] at h0; norm_num at h0
  have htv_b : tvDistVec b bStar = 1 := by
    rw [tvDistVec_apply, Fin.sum_univ_two]; simp [b, bStar]; norm_num
  have hκP : (3 / 4 : ℝ) ≤ kernelOverlap P := by
    have hle := le_kernelOverlap_of_forall_le (K := P) (p_min := 3 / 8)
      (fun s s' ↦ by dsimp [P]; split_ifs <;> norm_num)
    norm_num at hle; exact hle
  have hκΦ : (1 / 2 : ℝ) ≤ kernelOverlap Φ := by
    have hle := le_kernelOverlap_of_forall_le (K := Φ) (p_min := 1 / 4)
      (fun s o ↦ by dsimp [Φ]; split_ifs <;> norm_num)
    norm_num at hle; exact hle
  refine ⟨P, Φ, b, bStar, hb, hbStar, hP, hΦ, hP_ne, hΦ_ne, htv_b, ?_⟩
  have hmain := sum_pushDist_tvDistVec_bayesFilterStep_le hb hbStar hP hP hΦ hΦ hκP hκΦ
    (ℓ_P := 0) (ℓ_Φ := 0) (fun _ ↦ by simp) (fun _ ↦ by simp)
  rw [htv_b] at hmain; linarith

private def boolStepFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' i j hij := by
    dsimp only; split_ifs with hi hj
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  le' _ _ _ := trivial

/-- Nontrivial fair-coin witness on `Bool` for `measureReal_timeAvg_le_of_condExp_affine_drift`. -/
theorem exists_bool_condExp_affine_drift_concentration :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      StronglyAdapted ℱ X ∧
      X 0 = 0 ∧
      X 1 true ≠ X 1 false ∧
      (∀ t b, 0 ≤ X t b ∧ X t b ≤ 1) ∧
      (∀ t, μ[X (t + 1) | ℱ t] ≤ᵐ[μ] fun b ↦ (1 / 2 : ℝ) * X t b + 1 / 2) ∧
      (1 / 2 : ℝ) ≤ μ.real {b | (1 / 2 : ℝ) * ∑ t ∈ Finset.range 2, X t b ≤
        2 * (1 / 2) / (1 - 1 / 2) +
          (2 / (1 - 1 / 2)) * Real.sqrt (2 * (1 / 2) * Real.log (1 / (1 / 2)) / 2) +
          (Real.log (1 / (1 / 2)) / (2 * (1 - 1 / 2))) *
            (4 / 3 + 2 * (1 / 2) / (1 - 1 / 2))} := by
  let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) := boolStepFiltration
  let X : ℕ → Bool → ℝ := fun t b ↦
    match t with
    | 0 => 0
    | k + 1 => (1 / 2 : ℝ) ^ k * if b then 1 else 0
  have hadp : StronglyAdapted ℱ X := fun t ↦ by
    cases t with
    | zero => exact stronglyMeasurable_const
    | succ k =>
      change StronglyMeasurable[⊤] (X (k + 1))
      let : MeasurableSpace Bool := ⊤
      exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hbdd : ∀ t b, 0 ≤ X t b ∧ X t b ≤ 1 := fun t b ↦ by
    cases t with
    | zero => simp [X]
    | succ k =>
      dsimp only [X]
      cases b with
      | false => simp
      | true =>
        simp only [↓reduceIte, mul_one]
        exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hdrift : ∀ t, μ[X (t + 1) | ℱ t] ≤ᵐ[μ] fun b ↦ (1 / 2 : ℝ) * X t b + 1 / 2 := fun t ↦ by
    cases t with
    | zero =>
      change μ[X 1 | (⊥ : MeasurableSpace Bool)] ≤ᵐ[μ] _
      rw [condExp_bot]
      have hint1 : ∫ b, X 1 b ∂μ = 1 / 2 := by
        dsimp only [μ, X]; rw [integral_bernoulliMeasure]; norm_num
      exact ae_of_all _ fun b ↦ by rw [hint1]; simp [X]
    | succ k =>
      have hcond_eq : μ[X (k + 2) | ℱ (k + 1)] = X (k + 2) :=
        condExp_of_stronglyMeasurable (ℱ.le (k + 1)) (hadp (k + 2))
          (integrable_bernoulliMeasure _ _ _ _)
      rw [hcond_eq]
      exact ae_of_all _ fun b ↦ by
        dsimp only [X]
        have hrec : (1 / 2 : ℝ) ^ (k + 1) * (if b then (1 : ℝ) else 0) =
            (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * if b then 1 else 0) := by ring
        linarith
  refine ⟨μ, ℱ, X, inferInstance, hadp, rfl, by simp [X], hbdd, hdrift, ?_⟩
  have hprob := measureReal_timeAvg_le_of_condExp_affine_drift (μ := μ) hadp
    (ae_of_all _ fun _ ↦ rfl) (fun t ↦ ae_of_all _ (hbdd t))
    (α := 1 / 2) (c := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (T := 2) (by norm_num) (fun t _ ↦ hdrift t) (δ := 1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num [Nat.cast_ofNat] at hprob ⊢
  exact hprob

end ProbabilityTheory
