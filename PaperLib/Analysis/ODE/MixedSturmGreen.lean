module

public import PaperLib.Analysis.ODE.ParametricLinear

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Mixed Neumann–Dirichlet Sturm–Liouville Fundamental Solutions and Green's Kernel

This module constructs the canonical fundamental solutions and symmetric Green's kernel for the
one-dimensional mixed Neumann–Dirichlet Sturm–Liouville differential operator on `[0, 1]`:
$$-u''(t) + \beta(t) u(t) = g(t) \quad (t \in (0, 1)), \qquad u'(0) = 0, \qquad u(1) = 0.$$

## Main declarations

* `ODE.mixedBvpGenMat`, `ODE.mixedBvpFund`: companion matrix and $2 \times 2$ fundamental
  solution matrix for $-u'' + \beta u = 0$ extended constantly outside $[0, 1]$.
* `ODE.mixedBvpEta`, `ODE.mixedBvpZeta`: fundamental solutions $\eta_\beta, \zeta_\beta$ of
  $-u'' + \beta u = 0$ on $[0, 1]$ normalized by $\eta_\beta(0) = 1$, $\eta_\beta'(0) = 0$ and
  $\zeta_\beta(1) = 0$, $\zeta_\beta'(1) = -1$, with regularity `ODE.contDiff_mixedBvpEta`,
  positivity, monotonicity, and Wronskian constancy `ODE.mixedBvpEta_wronskian_mixedBvpZeta`.
* `ODE.mixedBvpGreen`, `ODE.mixedBvpDelta`: the symmetric Green's kernel $G_\beta(t, s)$ and
  positivity constant $\delta_\beta = \zeta_\beta(0)^{-1} \in (0, 1]$, with continuity
  `ODE.continuous_mixedBvpGreen` and `ODE.continuousOn_mixedBvpGreen`, diagonal upper bound
  `ODE.mixedBvpGreen_le_diag`, and lower kernel bound
  `ODE.mixedBvpDelta_mul_diag_le_mixedBvpGreen`.
* `ODE.mixedBvpEta_const_one`, `ODE.mixedBvpZeta_const_one`, `ODE.mixedBvpDelta_const_one`,
  `ODE.mixedBvpGreen_diag_const_one`: explicit closed-form witnesses for $\beta \equiv 1$
  ($\cosh$, $\sinh$).
-/

public section

open Set Filter
open scoped Matrix Matrix.Norms.Operator Topology ContDiff

namespace ODE

/-! ### Fundamental Solutions for $-u'' + \beta u = 0$ on $[0, 1]$ -/

section FundamentalSolutions

/-- Companion matrix `[[0, 1], [q t, 0]]` for the scalar second-order ODE `u'' = q u`. -/
def mixedBvpGenMat (q : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else if i = 1 ∧ j = 0 then q t else 0

/-- Function-level unfolding of `ODE.mixedBvpGenMat`. -/
theorem mixedBvpGenMat_def (q : ℝ → ℝ) :
    mixedBvpGenMat q = fun t ↦
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else if i = 1 ∧ j = 0 then q t else 0 := by
  rfl

/-- Pointwise entry evaluation of `ODE.mixedBvpGenMat`. -/
@[simp, grind =]
theorem mixedBvpGenMat_apply (q : ℝ → ℝ) (t : ℝ) (i j : Fin 2) :
    mixedBvpGenMat q t i j =
      if i = 0 ∧ j = 1 then (1 : ℝ) else if i = 1 ∧ j = 0 then q t else 0 := by rfl

@[simp] private theorem trace_mixedBvpGenMat (q : ℝ → ℝ) (t : ℝ) :
    (mixedBvpGenMat q t).trace = 0 := by
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

private theorem continuous_mixedBvpGenMat {q : ℝ → ℝ} (hq : Continuous q) :
    Continuous (mixedBvpGenMat q) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [continuous_const, hq]

/-- Fundamental `2 × 2` solution matrix of `-u'' + β u = 0` clamped to `[0, 1]`. -/
noncomputable def mixedBvpFund (β : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.dysonSeriesLeft (mixedBvpGenMat (TauCeti.extendIcc 0 1 zero_le_one β)) t

/-- Function-level unfolding of `ODE.mixedBvpFund`. -/
theorem mixedBvpFund_def (β : ℝ → ℝ) :
    mixedBvpFund β =
      TauCeti.dysonSeriesLeft (mixedBvpGenMat (TauCeti.extendIcc 0 1 zero_le_one β)) := by rfl

/-- Pointwise evaluation of `ODE.mixedBvpFund`. -/
@[grind =]
theorem mixedBvpFund_apply (β : ℝ → ℝ) (t : ℝ) :
    mixedBvpFund β t =
      TauCeti.dysonSeriesLeft (mixedBvpGenMat (TauCeti.extendIcc 0 1 zero_le_one β)) t := by rfl

private theorem continuous_mixedBvpFund {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) :
    Continuous (mixedBvpFund β) :=
  TauCeti.continuous_dysonSeriesLeft
    (continuous_mixedBvpGenMat (TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hβ))

private theorem hasDerivAt_mixedBvpFund_entry {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (i j : Fin 2) (t : ℝ) :
    HasDerivAt (fun s ↦ mixedBvpFund β s i j)
      ((mixedBvpGenMat (TauCeti.extendIcc 0 1 zero_le_one β) t * mixedBvpFund β t) i j) t := by
  let evalCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ X i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact evalCLM.hasFDerivAt.comp_hasDerivAt t <| TauCeti.hasDerivAt_dysonSeriesLeft
    (continuous_mixedBvpGenMat (TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hβ)) t

private theorem hasDerivAt_mixedBvpFund_zero_row {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (j : Fin 2) (t : ℝ) : HasDerivAt (fun s ↦ mixedBvpFund β s 0 j) (mixedBvpFund β t 1 j) t := by
  refine (hasDerivAt_mixedBvpFund_entry hβ 0 j t).congr_deriv ?_; simp [Matrix.mul_apply]

private theorem hasDerivAt_mixedBvpFund_one_row {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (j : Fin 2) (t : ℝ) :
    HasDerivAt (fun s ↦ mixedBvpFund β s 1 j)
      (TauCeti.extendIcc 0 1 zero_le_one β t * mixedBvpFund β t 0 j) t := by
  refine (hasDerivAt_mixedBvpFund_entry hβ 1 j t).congr_deriv ?_; simp [Matrix.mul_apply]

private theorem det_mixedBvpFund {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) (t : ℝ) :
    (mixedBvpFund β t).det = 1 := by
  rw [mixedBvpFund, TauCeti.det_dysonSeriesLeft_matrix
    (continuous_mixedBvpGenMat (TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hβ)) t]
  simp

/-- Fundamental solution $\eta_\beta$ of $-u'' + \beta u = 0$ on $[0, 1]$ normalized by the
Neumann initial conditions $\eta_\beta(0) = 1$ and $\eta_\beta'(0) = 0$. -/
noncomputable def mixedBvpEta (β : ℝ → ℝ) (t : ℝ) : ℝ := mixedBvpFund β t 0 0

/-- Function-level unfolding of `ODE.mixedBvpEta`. -/
theorem mixedBvpEta_def (β : ℝ → ℝ) : mixedBvpEta β = fun t ↦ mixedBvpFund β t 0 0 := by rfl

/-- Pointwise evaluation of `ODE.mixedBvpEta`. -/
@[grind =]
theorem mixedBvpEta_apply (β : ℝ → ℝ) (t : ℝ) : mixedBvpEta β t = mixedBvpFund β t 0 0 := by rfl

/-- Fundamental solution $\zeta_\beta$ of $-u'' + \beta u = 0$ on $[0, 1]$ normalized by the
Dirichlet terminal conditions $\zeta_\beta(1) = 0$ and $\zeta_\beta'(1) = -1$. -/
noncomputable def mixedBvpZeta (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  mixedBvpFund β 1 0 1 * mixedBvpFund β t 0 0 - mixedBvpFund β 1 0 0 * mixedBvpFund β t 0 1

/-- Function-level unfolding of `ODE.mixedBvpZeta`. -/
theorem mixedBvpZeta_def (β : ℝ → ℝ) :
    mixedBvpZeta β = fun t ↦
      mixedBvpFund β 1 0 1 * mixedBvpFund β t 0 0 -
        mixedBvpFund β 1 0 0 * mixedBvpFund β t 0 1 := by rfl

/-- Pointwise evaluation of `ODE.mixedBvpZeta`. -/
@[grind =]
theorem mixedBvpZeta_apply (β : ℝ → ℝ) (t : ℝ) :
    mixedBvpZeta β t =
      mixedBvpFund β 1 0 1 * mixedBvpFund β t 0 0 -
        mixedBvpFund β 1 0 0 * mixedBvpFund β t 0 1 := by rfl

/-- Initial value $\eta_\beta(0) = 1$. -/
@[simp] theorem mixedBvpEta_zero (β : ℝ → ℝ) : mixedBvpEta β 0 = 1 := by
  rw [mixedBvpEta_apply, mixedBvpFund, TauCeti.dysonSeriesLeft_zero, Matrix.one_apply_eq]

/-- Terminal value $\zeta_\beta(1) = 0$. -/
@[simp] theorem mixedBvpZeta_one (β : ℝ → ℝ) : mixedBvpZeta β 1 = 0 := by
  rw [mixedBvpZeta_apply]; ring

/-- Global continuity of the fundamental solution $\eta_\beta$ on $\mathbb{R}$. -/
theorem continuous_mixedBvpEta {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) :
    Continuous (mixedBvpEta β) :=
  (continuous_apply 0).comp ((continuous_apply 0).comp (continuous_mixedBvpFund hβ))

/-- Global continuity of the fundamental solution $\zeta_\beta$ on $\mathbb{R}$. -/
theorem continuous_mixedBvpZeta {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) :
    Continuous (mixedBvpZeta β) :=
  (continuous_const.mul (continuous_mixedBvpEta hβ)).sub
    (continuous_const.mul
      ((continuous_apply 1).comp ((continuous_apply 0).comp (continuous_mixedBvpFund hβ))))

/-- First-order differentiability of $\eta_\beta$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_mixedBvpEta {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) (t : ℝ) :
    HasDerivAt (mixedBvpEta β) (mixedBvpFund β t 1 0) t :=
  hasDerivAt_mixedBvpFund_zero_row hβ 0 t

/-- Formula for the first derivative $\eta_\beta'(t)$ in terms of `ODE.mixedBvpFund`. -/
theorem deriv_mixedBvpEta_eq {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) (t : ℝ) :
    deriv (mixedBvpEta β) t = mixedBvpFund β t 1 0 :=
  (hasDerivAt_mixedBvpEta hβ t).deriv

/-- Initial derivative $\eta_\beta'(0) = 0$. -/
@[simp] theorem deriv_mixedBvpEta_zero {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) :
    deriv (mixedBvpEta β) 0 = 0 := by
  rw [deriv_mixedBvpEta_eq hβ, mixedBvpFund, TauCeti.dysonSeriesLeft_zero]; simp

/-- Global second-order ODE satisfied by $\eta_\beta$ with clamped potential on $\mathbb{R}$. -/
theorem hasDerivAt_deriv_mixedBvpEta_extend {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (t : ℝ) :
    HasDerivAt (deriv (mixedBvpEta β))
      (TauCeti.extendIcc 0 1 zero_le_one β t * mixedBvpEta β t) t := by
  rw [show deriv (mixedBvpEta β) = fun s ↦ mixedBvpFund β s 1 0 from
    funext (deriv_mixedBvpEta_eq hβ)]
  exact hasDerivAt_mixedBvpFund_one_row hβ 0 t

/-- Second-order ODE $\eta_\beta''(t) = \beta(t) \eta_\beta(t)$ at every $t \in [0, 1]$. -/
theorem hasDerivAt_deriv_mixedBvpEta {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (deriv (mixedBvpEta β)) (β t * mixedBvpEta β t) t := by
  simpa only [TauCeti.extendIcc_of_mem zero_le_one β ht] using
    hasDerivAt_deriv_mixedBvpEta_extend hβ t

/-- Global $C^2$ regularity of $\eta_\beta$ on $\mathbb{R}$. -/
theorem contDiff_mixedBvpEta {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) :
    ContDiff ℝ 2 (mixedBvpEta β) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_mixedBvpEta hβ t).differentiableAt,
    fun h ↦ absurd h (by decide), ?_⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = 1 from rfl, contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_deriv_mixedBvpEta_extend hβ t).differentiableAt, ?_⟩
  rw [show deriv (deriv (mixedBvpEta β)) =
      fun t ↦ TauCeti.extendIcc 0 1 zero_le_one β t * mixedBvpEta β t from
    funext fun t ↦ (hasDerivAt_deriv_mixedBvpEta_extend hβ t).deriv]
  exact (TauCeti.continuous_extendIcc_of_continuousOn zero_le_one hβ).mul
    (continuous_mixedBvpEta hβ)

/-- First-order differentiability of $\zeta_\beta$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_mixedBvpZeta {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) (t : ℝ) :
    HasDerivAt (mixedBvpZeta β)
      (mixedBvpFund β 1 0 1 * mixedBvpFund β t 1 0 -
        mixedBvpFund β 1 0 0 * mixedBvpFund β t 1 1) t :=
  ((hasDerivAt_mixedBvpFund_zero_row hβ 0 t).const_mul (mixedBvpFund β 1 0 1)).fun_sub
    ((hasDerivAt_mixedBvpFund_zero_row hβ 1 t).const_mul (mixedBvpFund β 1 0 0))

/-- Formula for the first derivative $\zeta_\beta'(t)$ in terms of `ODE.mixedBvpFund`. -/
theorem deriv_mixedBvpZeta_eq {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) (t : ℝ) :
    deriv (mixedBvpZeta β) t =
      mixedBvpFund β 1 0 1 * mixedBvpFund β t 1 0 -
        mixedBvpFund β 1 0 0 * mixedBvpFund β t 1 1 :=
  (hasDerivAt_mixedBvpZeta hβ t).deriv

/-- Terminal derivative $\zeta_\beta'(1) = -1$. -/
@[simp] theorem deriv_mixedBvpZeta_one {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) :
    deriv (mixedBvpZeta β) 1 = -1 := by
  rw [deriv_mixedBvpZeta_eq hβ 1]
  have hdet := det_mixedBvpFund hβ 1
  rw [Matrix.det_fin_two] at hdet; linarith

/-- Global second-order ODE satisfied by $\zeta_\beta$ with clamped potential on $\mathbb{R}$. -/
theorem hasDerivAt_deriv_mixedBvpZeta_extend {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (t : ℝ) :
    HasDerivAt (deriv (mixedBvpZeta β))
      (TauCeti.extendIcc 0 1 zero_le_one β t * mixedBvpZeta β t) t := by
  rw [show deriv (mixedBvpZeta β) = fun s ↦
      mixedBvpFund β 1 0 1 * mixedBvpFund β s 1 0 -
        mixedBvpFund β 1 0 0 * mixedBvpFund β s 1 1 from funext (deriv_mixedBvpZeta_eq hβ)]
  refine (((hasDerivAt_mixedBvpFund_one_row hβ 0 t).const_mul (mixedBvpFund β 1 0 1)).fun_sub
    ((hasDerivAt_mixedBvpFund_one_row hβ 1 t).const_mul (mixedBvpFund β 1 0 0))).congr_deriv ?_
  rw [mixedBvpZeta_apply]; ring

/-- Second-order ODE $\zeta_\beta''(t) = \beta(t) \zeta_\beta(t)$ at every $t \in [0, 1]$. -/
theorem hasDerivAt_deriv_mixedBvpZeta {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (deriv (mixedBvpZeta β)) (β t * mixedBvpZeta β t) t := by
  simpa only [TauCeti.extendIcc_of_mem zero_le_one β ht] using
    hasDerivAt_deriv_mixedBvpZeta_extend hβ t

private theorem nonneg_right_of_pos_Ico {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ s ∈ Ico a b, 0 < f s) : 0 ≤ f b := by
  have hcl : EqOn (fun s ↦ max (-f s) 0) (fun _ ↦ 0) (Icc a b) :=
    EqOn.of_subset_closure (fun s hs ↦ max_eq_right (neg_nonpos.2 (hpos s hs).le))
      (continuous_max.comp_continuousOn (hf.neg.prodMk continuousOn_const))
      continuousOn_const Ico_subset_Icc_self (closure_Ico hab.ne).ge
  exact neg_nonpos.1 (le_trans (le_max_left _ _) (hcl (right_mem_Icc.2 hab.le)).le)

private theorem nonneg_on_Icc_of_secondDeriv_nonneg {g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hg_cont : Continuous g) (hg0 : g 0 = 0) (hg'0 : 0 < deriv g 0)
    (hg'_diff : ∀ r, DifferentiableAt ℝ (deriv g) r)
    (hg'_cont : Continuous (deriv g)) (hg_diff : ∀ r, DifferentiableAt ℝ g r)
    (hode : ∀ r ∈ Icc (0 : ℝ) b, 0 ≤ g r → 0 ≤ deriv (deriv g) r) :
    ∀ r ∈ Icc (0 : ℝ) b, 0 < g r ∨ r = 0 := by
  have hslope : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (deriv g 0)) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope (s := Ioi (0 : ℝ))).1
      ((hg_diff 0).hasDerivAt.hasDerivWithinAt (s := Ioi (0 : ℝ)))
    rwa [Set.sdiff_singleton_eq_self (by simp)] at h
  have hev_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < g r := by
    filter_upwards [hslope.eventually (lt_mem_nhds (half_lt_self hg'0)),
      self_mem_nhdsWithin] with r hr_slope hr_pos
    rw [slope_def_field, hg0, sub_zero, sub_zero] at hr_slope
    have hr_pos' : 0 < r := hr_pos
    have hmul : (deriv g 0 / 2) * r < g r := (lt_div_iff₀ hr_pos').1 hr_slope
    linarith [mul_pos (half_pos hg'0) hr_pos']
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.1 hev_pos
  set r₁ : ℝ := min (δ / 2) (b / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hδ_pos) (half_pos hb)
  have hr₁_lt_δ : r₁ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hgr₁_pos : 0 < g r₁ := hδ_mem
    ⟨Metric.mem_ball.2 (by rw [Real.dist_eq, sub_zero, abs_of_pos hr₁_pos]; exact hr₁_lt_δ),
      hr₁_pos⟩
  suffices h : ∀ r ∈ Icc r₁ b, 0 < g r by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · exact Or.inr rfl
    · by_cases hr_lt : r < r₁
      · exact Or.inl (hδ_mem ⟨Metric.mem_ball.2
          (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_lt.trans hr₁_lt_δ),
          hr_pos⟩)
      · push Not at hr_lt; exact Or.inl (h r ⟨hr_lt, hr.2⟩)
  by_contra! hnot
  obtain ⟨r₂, hr₂, hgr₂⟩ := hnot
  let S : Set ℝ := {r ∈ Icc r₁ b | g r ≤ 0}
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_le hg_cont continuous_const)) fun _ hs ↦ hs.1
  obtain ⟨r₀, hr₀S, hr₀_min⟩ := hS_comp.exists_isMinOn ⟨r₂, hr₂, hgr₂⟩ continuousOn_id
  have hr₁_lt_r₀ : r₁ < r₀ := by
    rcases eq_or_lt_of_le hr₀S.1.1 with heq | hlt
    · rw [← heq] at hr₀S; linarith [hr₀S.2]
    · exact hlt
  have hpos_ico : ∀ r ∈ Ico r₁ r₀, 0 < g r := fun r hr ↦ by
    by_contra! hr_le; exact hr.2.not_ge (hr₀_min ⟨⟨hr.1, hr.2.le.trans hr₀S.1.2⟩, hr_le⟩)
  have hr₀_zero : g r₀ = 0 :=
    le_antisymm hr₀S.2 (nonneg_right_of_pos_Ico hr₁_lt_r₀ hg_cont.continuousOn hpos_ico)
  have hnonneg_prefix : ∀ r ∈ Icc (0 : ℝ) r₀, 0 ≤ g r := fun r hr ↦ by
    by_cases hr_lt : r < r₁
    · rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · simp [hg0]
      · exact (hδ_mem ⟨Metric.mem_ball.2
          (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_lt.trans hr₁_lt_δ),
          hr_pos⟩).le
    · push Not at hr_lt
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · rw [hr₀_zero]
      · exact (hpos_ico r ⟨hr_lt, hlt⟩).le
  have hg'_mono : MonotoneOn (deriv g) (Icc (0 : ℝ) r₀) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 r₀) hg'_cont.continuousOn
      (fun r _ ↦ (hg'_diff r).differentiableWithinAt)
      fun r hr ↦ hode r ⟨(interior_subset hr).1, (interior_subset hr).2.trans hr₀S.1.2⟩
        (hnonneg_prefix r (interior_subset hr))
  have hr₀_pos : 0 < r₀ := hr₁_pos.trans hr₁_lt_r₀
  have hg_mono : MonotoneOn g (Icc (0 : ℝ) r₀) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 r₀) hg_cont.continuousOn
      (fun r _ ↦ (hg_diff r).differentiableWithinAt)
      fun r hr ↦ by
        linarith [hg'0, hg'_mono (left_mem_Icc.2 hr₀_pos.le) (interior_subset hr)
          (interior_subset hr).1]
  have hle_g := hg_mono ⟨hr₁_pos.le, hr₁_lt_r₀.le⟩ (right_mem_Icc.2 hr₀_pos.le) hr₁_lt_r₀.le
  linarith

/-- Strict positivity $\eta_\beta(t) > 0$ on $[0, 1]$ whenever $\beta \ge 0$ is continuous on
$[0, 1]$. -/
theorem mixedBvpEta_pos {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < mixedBvpEta β t := by
  by_contra! hle
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | mixedBvpEta β s ≤ 0}
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_le (continuous_mixedBvpEta hβ) continuous_const)) fun _ hs ↦ hs.1
  obtain ⟨t₀, ht₀S, ht₀_min⟩ := hS_comp.exists_isMinOn ⟨t, ht, hle⟩ continuousOn_id
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀S.1.1 with h0 | hpos
    · have h1 := ht₀S.2; rw [← h0, mixedBvpEta_zero] at h1; linarith
    · exact hpos
  have hpos_ico : ∀ s ∈ Ico (0 : ℝ) t₀, 0 < mixedBvpEta β s := fun s hs ↦ by
    by_contra! hs_le; exact hs.2.not_ge (ht₀_min ⟨⟨hs.1, hs.2.le.trans ht₀S.1.2⟩, hs_le⟩)
  have ht₀_zero : mixedBvpEta β t₀ = 0 :=
    le_antisymm ht₀S.2 (nonneg_right_of_pos_Ico ht₀_pos
      (continuous_mixedBvpEta hβ).continuousOn hpos_ico)
  have hnonneg_prefix : ∀ s ∈ Icc (0 : ℝ) t₀, 0 ≤ mixedBvpEta β s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rw [ht₀_zero]
    · exact (hpos_ico s ⟨hs.1, hlt⟩).le
  have hderiv_mono : MonotoneOn (deriv (mixedBvpEta β)) (Icc (0 : ℝ) t₀) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀)
      (fun s _ ↦ (hasDerivAt_deriv_mixedBvpEta_extend hβ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hasDerivAt_deriv_mixedBvpEta_extend hβ s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨(interior_subset hs).1,
          (interior_subset hs).2.trans ht₀S.1.2⟩
        rw [(hasDerivAt_deriv_mixedBvpEta hβ hs01).deriv]
        exact mul_nonneg (hβ_nonneg s hs01) (hnonneg_prefix s (interior_subset hs))
  have heta_mono : MonotoneOn (mixedBvpEta β) (Icc (0 : ℝ) t₀) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀) (continuous_mixedBvpEta hβ).continuousOn
      (fun s _ ↦ (hasDerivAt_mixedBvpEta hβ s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        linarith [deriv_mixedBvpEta_zero hβ, hderiv_mono (left_mem_Icc.2 ht₀_pos.le)
          (interior_subset hs) (interior_subset hs).1]
  have hge1 := heta_mono (left_mem_Icc.2 ht₀_pos.le) (right_mem_Icc.2 ht₀_pos.le) ht₀_pos.le
  rw [mixedBvpEta_zero] at hge1; linarith

/-- Nonnegativity of $\eta_\beta'(t)$ on $[0, 1]$ when $\beta \ge 0$ is continuous on $[0, 1]$. -/
theorem deriv_mixedBvpEta_nonneg {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ deriv (mixedBvpEta β) t := by
  have hderiv_mono : MonotoneOn (deriv (mixedBvpEta β)) (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ ↦ (hasDerivAt_deriv_mixedBvpEta_extend hβ s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hasDerivAt_deriv_mixedBvpEta_extend hβ s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [(hasDerivAt_deriv_mixedBvpEta hβ (interior_subset hs)).deriv]
        exact mul_nonneg (hβ_nonneg s (interior_subset hs))
          (mixedBvpEta_pos hβ hβ_nonneg (interior_subset hs)).le
  linarith [deriv_mixedBvpEta_zero hβ, hderiv_mono (left_mem_Icc.2 zero_le_one) ht ht.1]

/-- Monotonicity of $\eta_\beta$ on $[0, 1]$ when $\beta \ge 0$ is continuous on $[0, 1]$. -/
theorem monotoneOn_mixedBvpEta {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) :
    MonotoneOn (mixedBvpEta β) (Icc (0 : ℝ) 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (continuous_mixedBvpEta hβ).continuousOn
    (fun s _ ↦ (hasDerivAt_mixedBvpEta hβ s).differentiableAt.differentiableWithinAt)
    fun _ hs ↦ deriv_mixedBvpEta_nonneg hβ hβ_nonneg (interior_subset hs)

/-- Lower bound $\eta_\beta(t) \ge 1$ on $[0, 1]$ when $\beta \ge 0$ is continuous on $[0, 1]$. -/
theorem one_le_mixedBvpEta {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 ≤ mixedBvpEta β t := by
  have h := monotoneOn_mixedBvpEta hβ hβ_nonneg (left_mem_Icc.2 zero_le_one) ht ht.1
  rwa [mixedBvpEta_zero] at h

/-- Strict positivity $\zeta_\beta(t) > 0$ on $[0, 1)$ whenever $\beta \ge 0$ is continuous on
$[0, 1]$. -/
theorem mixedBvpZeta_pos {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    0 < mixedBvpZeta β t := by
  let g : ℝ → ℝ := fun r ↦ mixedBvpZeta β (1 - r)
  have hg_cont : Continuous g :=
    (continuous_mixedBvpZeta hβ).comp (continuous_const.sub continuous_id)
  have hg_deriv (r : ℝ) : HasDerivAt g (-deriv (mixedBvpZeta β) (1 - r)) r := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
      simpa using (hasDerivAt_id' r).const_sub (1 : ℝ)
    refine (((hasDerivAt_mixedBvpZeta hβ (1 - r)).differentiableAt.hasDerivAt).scomp r
      h1).congr_deriv ?_; ring
  have hg_deriv2_extend (r : ℝ) :
      HasDerivAt (deriv g) (TauCeti.extendIcc 0 1 zero_le_one β (1 - r) * g r) r := by
    rw [show deriv g = fun x ↦ -deriv (mixedBvpZeta β) (1 - x) from
      funext fun x ↦ (hg_deriv x).deriv]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
      simpa using (hasDerivAt_id' r).const_sub (1 : ℝ)
    refine (((hasDerivAt_deriv_mixedBvpZeta_extend hβ (1 - r)).scomp r h1).neg).congr_deriv ?_
    dsimp only [g]; ring
  have hg0 : g 0 = 0 := by dsimp [g]; rw [sub_zero, mixedBvpZeta_one]
  have hg'0 : deriv g 0 = 1 := by
    rw [(hg_deriv 0).deriv, sub_zero, deriv_mixedBvpZeta_one hβ, neg_neg]
  have hres := nonneg_on_Icc_of_secondDeriv_nonneg zero_lt_one hg_cont hg0 (by linarith)
    (fun r ↦ (hg_deriv2_extend r).differentiableAt)
    (continuous_iff_continuousAt.2 fun r ↦ (hg_deriv2_extend r).continuousAt)
    (fun r ↦ (hg_deriv r).differentiableAt)
    (fun r hr hgr ↦ by
      have hr1 : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [(hg_deriv2_extend r).deriv, TauCeti.extendIcc_of_mem zero_le_one β hr1]
      exact mul_nonneg (hβ_nonneg (1 - r) hr1) hgr)
    (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rcases hres with hpos | h0
  · simpa [g] using hpos
  · linarith [ht.2]

/-- Nonnegativity $\zeta_\beta(t) \ge 0$ on $[0, 1]$ whenever $\beta \ge 0$ is continuous on
$[0, 1]$. -/
theorem mixedBvpZeta_nonneg {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ mixedBvpZeta β t := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [mixedBvpZeta_one]
  · exact (mixedBvpZeta_pos hβ hβ_nonneg ⟨ht.1, hlt⟩).le

/-- Upper bound $\zeta_\beta'(t) \le -1$ on $[0, 1]$ whenever $\beta \ge 0$ is continuous on
$[0, 1]$. -/
theorem deriv_mixedBvpZeta_le_neg_one {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (mixedBvpZeta β) t ≤ -1 := by
  have hderiv_mono : MonotoneOn (deriv (mixedBvpZeta β)) (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ ↦ (hasDerivAt_deriv_mixedBvpZeta_extend hβ s).continuousAt.continuousWithinAt)
      (fun s _ ↦
        (hasDerivAt_deriv_mixedBvpZeta_extend hβ s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [(hasDerivAt_deriv_mixedBvpZeta hβ (interior_subset hs)).deriv]
        exact mul_nonneg (hβ_nonneg s (interior_subset hs))
          (mixedBvpZeta_nonneg hβ hβ_nonneg (interior_subset hs))
  linarith [deriv_mixedBvpZeta_one hβ, hderiv_mono ht (right_mem_Icc.2 zero_le_one) ht.2]

/-- Strict negativity $\zeta_\beta'(t) < 0$ on $[0, 1]$ whenever $\beta \ge 0$ is continuous on
$[0, 1]$. -/
theorem deriv_mixedBvpZeta_neg {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (mixedBvpZeta β) t < 0 :=
  (deriv_mixedBvpZeta_le_neg_one hβ hβ_nonneg ht).trans_lt (by norm_num)

/-- Antitonicity of $\zeta_\beta$ on $[0, 1]$ whenever $\beta \ge 0$ is continuous on $[0, 1]$. -/
theorem antitoneOn_mixedBvpZeta {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) :
    AntitoneOn (mixedBvpZeta β) (Icc (0 : ℝ) 1) :=
  antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (continuous_mixedBvpZeta hβ).continuousOn
    (fun s _ ↦ (hasDerivAt_mixedBvpZeta hβ s).differentiableAt.differentiableWithinAt)
    fun _ hs ↦ (deriv_mixedBvpZeta_neg hβ hβ_nonneg (interior_subset hs)).le

/-- Lower bound $\zeta_\beta(0) \ge 1$ whenever $\beta \ge 0$ is continuous on $[0, 1]$. -/
theorem one_le_mixedBvpZeta_zero {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) :
    1 ≤ mixedBvpZeta β 0 := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (mixedBvpZeta β)
    (deriv (mixedBvpZeta β)) zero_lt_one (continuous_mixedBvpZeta hβ).continuousOn
    (fun s _ ↦ (hasDerivAt_mixedBvpZeta hβ s).differentiableAt.hasDerivAt)
  have hξ_le := deriv_mixedBvpZeta_le_neg_one hβ hβ_nonneg (Ioo_subset_Icc_self hξ)
  rw [mixedBvpZeta_one, zero_sub, sub_zero, div_one] at hslope; linarith

/-- Global Wronskian identity $\eta_\beta'(t)\zeta_\beta(t) - \eta_\beta(t)\zeta_\beta'(t) =
\eta_\beta(1)$ for every $t \in \mathbb{R}$. -/
theorem mixedBvpEta_wronskian_mixedBvpZeta_univ {β : ℝ → ℝ}
    (hβ : ContinuousOn β (Icc 0 1)) (t : ℝ) :
    deriv (mixedBvpEta β) t * mixedBvpZeta β t - mixedBvpEta β t * deriv (mixedBvpZeta β) t =
      mixedBvpEta β 1 := by
  let W : ℝ → ℝ := fun s ↦
    deriv (mixedBvpEta β) s * mixedBvpZeta β s - mixedBvpEta β s * deriv (mixedBvpZeta β) s
  have hW_deriv (s : ℝ) : HasDerivAt W 0 s := by
    have h1 := (hasDerivAt_deriv_mixedBvpEta_extend hβ s).mul
      ((hasDerivAt_mixedBvpZeta hβ s).differentiableAt.hasDerivAt)
    have h2 := ((hasDerivAt_mixedBvpEta hβ s).differentiableAt.hasDerivAt).mul
      (hasDerivAt_deriv_mixedBvpZeta_extend hβ s)
    refine (h1.fun_sub h2).congr_deriv ?_; ring
  have hW_norm := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hW_deriv s).hasDerivWithinAt (s := univ)) (C := 0)
    (fun _ _ ↦ norm_zero.le) (mem_univ (1 : ℝ)) (mem_univ t)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hW_norm
  dsimp only [W] at hW_norm
  rw [hW_norm, mixedBvpZeta_one, deriv_mixedBvpZeta_one hβ]; ring

/-- Wronskian constancy $\eta_\beta'(t)\zeta_\beta(t) - \eta_\beta(t)\zeta_\beta'(t) =
\eta_\beta(1)$ for every $t \in [0, 1]$. -/
theorem mixedBvpEta_wronskian_mixedBvpZeta {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) {t : ℝ}
    (_ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (mixedBvpEta β) t * mixedBvpZeta β t - mixedBvpEta β t * deriv (mixedBvpZeta β) t =
      mixedBvpEta β 1 :=
  mixedBvpEta_wronskian_mixedBvpZeta_univ hβ t

end FundamentalSolutions

/-! ### Green's Function $G_\beta(t, s)$ and Kernel Estimates -/

section GreenKernel

/-- Green's function $G_\beta(t, s)$ for the mixed Neumann–Dirichlet operator $-u'' + \beta u$ on
$[0, 1]$, defined by $G_\beta(t, s) = \eta_\beta(1)^{-1} \eta_\beta(\min(t, s))
\zeta_\beta(\max(t, s))$. -/
noncomputable def mixedBvpGreen (β : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (mixedBvpEta β 1)⁻¹ *
    if t ≤ s then mixedBvpEta β t * mixedBvpZeta β s else mixedBvpEta β s * mixedBvpZeta β t

/-- Function-level unfolding of `ODE.mixedBvpGreen`. -/
theorem mixedBvpGreen_def (β : ℝ → ℝ) :
    mixedBvpGreen β = fun t s ↦ (mixedBvpEta β 1)⁻¹ *
      if t ≤ s then mixedBvpEta β t * mixedBvpZeta β s else
        mixedBvpEta β s * mixedBvpZeta β t := by rfl

/-- Pointwise evaluation of `ODE.mixedBvpGreen`. -/
@[grind =]
theorem mixedBvpGreen_apply (β : ℝ → ℝ) (t s : ℝ) :
    mixedBvpGreen β t s = (mixedBvpEta β 1)⁻¹ *
      if t ≤ s then mixedBvpEta β t * mixedBvpZeta β s else
        mixedBvpEta β s * mixedBvpZeta β t := by rfl

/-- Positivity constant $\delta_\beta := \zeta_\beta(0)^{-1} \in (0, 1]$ controlling the lower
bound of $G_\beta(t, s)$ in terms of its diagonal values. -/
noncomputable def mixedBvpDelta (β : ℝ → ℝ) : ℝ := (mixedBvpZeta β 0)⁻¹

/-- Definitional unfolding of `ODE.mixedBvpDelta`. -/
theorem mixedBvpDelta_def (β : ℝ → ℝ) : mixedBvpDelta β = (mixedBvpZeta β 0)⁻¹ := by rfl

/-- Evaluation of `ODE.mixedBvpDelta`. -/
@[grind =]
theorem mixedBvpDelta_apply (β : ℝ → ℝ) : mixedBvpDelta β = (mixedBvpZeta β 0)⁻¹ := by rfl

/-- Min-max representation
$G_\beta(t, s) = \eta_\beta(1)^{-1} \eta_\beta(\min(t, s)) \zeta_\beta(\max(t, s))$. -/
theorem mixedBvpGreen_eq_min_max (β : ℝ → ℝ) (t s : ℝ) :
    mixedBvpGreen β t s =
      (mixedBvpEta β 1)⁻¹ * (mixedBvpEta β (min t s) * mixedBvpZeta β (max t s)) := by
  rw [mixedBvpGreen_apply]
  split_ifs with hts
  · rw [min_eq_left hts, max_eq_right hts]
  · have hst : s ≤ t := le_of_not_ge hts
    rw [min_eq_right hst, max_eq_left hst]

/-- Global joint continuity of $(t, s) \mapsto G_\beta(t, s)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_mixedBvpGreen {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) :
    Continuous (mixedBvpGreen β).uncurry := by
  rw [show (mixedBvpGreen β).uncurry = fun p : ℝ × ℝ ↦
      (mixedBvpEta β 1)⁻¹ * (mixedBvpEta β (min p.1 p.2) * mixedBvpZeta β (max p.1 p.2)) from
    funext fun p ↦ mixedBvpGreen_eq_min_max β p.1 p.2]
  exact continuous_const.mul
    (((continuous_mixedBvpEta hβ).comp (continuous_fst.min continuous_snd)).mul
      ((continuous_mixedBvpZeta hβ).comp (continuous_fst.max continuous_snd)))

/-- Strict positivity $\delta_\beta > 0$ when $\beta \ge 0$ is continuous on $[0, 1]$. -/
theorem mixedBvpDelta_pos {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) :
    0 < mixedBvpDelta β :=
  inv_pos.2 (mixedBvpZeta_pos hβ hβ_nonneg ⟨le_rfl, zero_lt_one⟩)

/-- Upper bound $\delta_\beta \le 1$ when $\beta \ge 0$ is continuous on $[0, 1]$. -/
theorem mixedBvpDelta_le_one {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) :
    mixedBvpDelta β ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_mixedBvpZeta_zero hβ hβ_nonneg)

/-- Joint continuity of $(t, s) \mapsto G_\beta(t, s)$ on $[0, 1] \times [0, 1]$. -/
theorem continuousOn_mixedBvpGreen {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1)) :
    ContinuousOn (mixedBvpGreen β).uncurry (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  (continuous_mixedBvpGreen hβ).continuousOn

/-- Symmetry $G_\beta(t, s) = G_\beta(s, t)$ for all $t, s \in \mathbb{R}$. -/
theorem mixedBvpGreen_symm (β : ℝ → ℝ) (t s : ℝ) :
    mixedBvpGreen β t s = mixedBvpGreen β s t := by
  rw [mixedBvpGreen_eq_min_max, mixedBvpGreen_eq_min_max, min_comm, max_comm]

/-- Nonnegativity $G_\beta(t, s) \ge 0$ for all $t, s \in [0, 1]$. -/
theorem mixedBvpGreen_nonneg {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) {t s : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ mixedBvpGreen β t s := by
  have heta1 : 0 < (mixedBvpEta β 1)⁻¹ :=
    inv_pos.2 (mixedBvpEta_pos hβ hβ_nonneg (right_mem_Icc.2 zero_le_one))
  rw [mixedBvpGreen_apply]
  refine mul_nonneg heta1.le ?_
  split_ifs
  · exact mul_nonneg (mixedBvpEta_pos hβ hβ_nonneg ht).le (mixedBvpZeta_nonneg hβ hβ_nonneg hs)
  · exact mul_nonneg (mixedBvpEta_pos hβ hβ_nonneg hs).le (mixedBvpZeta_nonneg hβ hβ_nonneg ht)

/-- Strict positivity $G_\beta(t, s) > 0$ for all $t, s \in [0, 1)$ (in particular on
$(0, 1)^2$). -/
theorem mixedBvpGreen_pos {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) {t s : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (hs : s ∈ Ico (0 : ℝ) 1) :
    0 < mixedBvpGreen β t s := by
  have heta1 : 0 < (mixedBvpEta β 1)⁻¹ :=
    inv_pos.2 (mixedBvpEta_pos hβ hβ_nonneg (right_mem_Icc.2 zero_le_one))
  rw [mixedBvpGreen_apply]
  refine mul_pos heta1 ?_
  split_ifs
  · exact mul_pos (mixedBvpEta_pos hβ hβ_nonneg (Ico_subset_Icc_self ht))
      (mixedBvpZeta_pos hβ hβ_nonneg hs)
  · exact mul_pos (mixedBvpEta_pos hβ hβ_nonneg (Ico_subset_Icc_self hs))
      (mixedBvpZeta_pos hβ hβ_nonneg ht)

/-- Diagonal upper bound $G_\beta(t, s) \le G_\beta(s, s)$ for all $t, s \in [0, 1]$. -/
theorem mixedBvpGreen_le_diag {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) {t s : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    mixedBvpGreen β t s ≤ mixedBvpGreen β s s := by
  have heta1 : 0 < (mixedBvpEta β 1)⁻¹ :=
    inv_pos.2 (mixedBvpEta_pos hβ hβ_nonneg (right_mem_Icc.2 zero_le_one))
  simp only [mixedBvpGreen_apply, le_refl, ↓reduceIte]
  refine mul_le_mul_of_nonneg_left ?_ heta1.le
  split_ifs with hts
  · exact mul_le_mul_of_nonneg_right (monotoneOn_mixedBvpEta hβ hβ_nonneg ht hs hts)
      (mixedBvpZeta_nonneg hβ hβ_nonneg hs)
  · have hst : s ≤ t := le_of_not_ge hts
    exact mul_le_mul_of_nonneg_left (antitoneOn_mixedBvpZeta hβ hβ_nonneg hs ht hst)
      (mixedBvpEta_pos hβ hβ_nonneg hs).le

private theorem mixedBvpDelta_mul_diag_le_of_le {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) {t s : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (hts : t ≤ s) :
    mixedBvpDelta β * mixedBvpGreen β t t * mixedBvpGreen β s s ≤ mixedBvpGreen β t s := by
  have heta1_pos : 0 < mixedBvpEta β 1 :=
    mixedBvpEta_pos hβ hβ_nonneg (right_mem_Icc.2 zero_le_one)
  have hzeta0_pos : 0 < mixedBvpZeta β 0 :=
    mixedBvpZeta_pos hβ hβ_nonneg ⟨le_rfl, zero_lt_one⟩
  have hdelta_zeta : mixedBvpDelta β * mixedBvpZeta β t ≤ 1 := by
    rw [mixedBvpDelta_apply, ← div_eq_inv_mul, div_le_one hzeta0_pos]
    exact antitoneOn_mixedBvpZeta hβ hβ_nonneg (left_mem_Icc.2 zero_le_one) ht ht.1
  have heta_ratio : mixedBvpEta β s / mixedBvpEta β 1 ≤ 1 := by
    rw [div_le_one heta1_pos]
    exact monotoneOn_mixedBvpEta hβ hβ_nonneg hs (right_mem_Icc.2 zero_le_one) hs.2
  have hprod_le :
      (mixedBvpDelta β * mixedBvpZeta β t) * (mixedBvpEta β s / mixedBvpEta β 1) ≤ 1 := by
    calc (mixedBvpDelta β * mixedBvpZeta β t) * (mixedBvpEta β s / mixedBvpEta β 1)
        ≤ 1 * 1 := mul_le_mul hdelta_zeta heta_ratio
          (div_nonneg (mixedBvpEta_pos hβ hβ_nonneg hs).le heta1_pos.le) zero_le_one
      _ = 1 := one_mul 1
  have hid : mixedBvpDelta β * mixedBvpGreen β t t * mixedBvpGreen β s s =
      ((mixedBvpDelta β * mixedBvpZeta β t) * (mixedBvpEta β s / mixedBvpEta β 1)) *
        mixedBvpGreen β t s := by
    simp only [mixedBvpGreen_apply, le_refl, ↓reduceIte, hts]; ring
  rw [hid]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hprod_le (mixedBvpGreen_nonneg hβ hβ_nonneg ht hs)

/-- Kernel lower bound $\delta_\beta G_\beta(t, t) G_\beta(s, s) \le G_\beta(t, s)$ for all
$t, s \in [0, 1]$. -/
theorem mixedBvpDelta_mul_diag_le_mixedBvpGreen {β : ℝ → ℝ} (hβ : ContinuousOn β (Icc 0 1))
    (hβ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ β t) {t s : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    mixedBvpDelta β * mixedBvpGreen β t t * mixedBvpGreen β s s ≤ mixedBvpGreen β t s := by
  rcases le_total t s with hts | hst
  · exact mixedBvpDelta_mul_diag_le_of_le hβ hβ_nonneg ht hs hts
  · rw [mixedBvpGreen_symm β t s]
    calc mixedBvpDelta β * mixedBvpGreen β t t * mixedBvpGreen β s s
        = mixedBvpDelta β * mixedBvpGreen β s s * mixedBvpGreen β t t := by ring
      _ ≤ mixedBvpGreen β s t := mixedBvpDelta_mul_diag_le_of_le hβ hβ_nonneg hs ht hst

end GreenKernel

/-! ### Explicit Closed-Form Witnesses for $\beta \equiv 1$ -/

section ClosedFormWitnesses

private def swapFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 1

private noncomputable def coshSinhMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cosh t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sinh t • swapFinTwo

private theorem coshSinhMat_apply (t : ℝ) (i j : Fin 2) :
    coshSinhMat t i j = if i = j then Real.cosh t else Real.sinh t := by
  fin_cases i <;> fin_cases j <;> simp [coshSinhMat, swapFinTwo]

private theorem coshSinhMat_zero : coshSinhMat 0 = 1 := by simp [coshSinhMat]

private theorem hasDerivAt_coshSinhMat (t : ℝ) :
    HasDerivAt coshSinhMat (mixedBvpGenMat (fun _ ↦ 1) t * coshSinhMat t) t := by
  have hd : HasDerivAt coshSinhMat
      (Real.sinh t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.cosh t • swapFinTwo) t :=
    ((Real.hasDerivAt_cosh t).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
      ((Real.hasDerivAt_sinh t).smul_const swapFinTwo)
  refine hd.congr_deriv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coshSinhMat_apply, swapFinTwo, Matrix.mul_apply, add_comm]

private theorem mixedBvpFund_const_one (t : ℝ) :
    mixedBvpFund (fun _ ↦ 1) t = coshSinhMat t := by
  have h := TauCeti.eq_dysonSeriesLeft_mul
    (continuous_mixedBvpGenMat (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)))
    hasDerivAt_coshSinhMat t
  have hext : TauCeti.extendIcc 0 1 zero_le_one (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 1 :=
    funext fun s ↦ by rw [TauCeti.extendIcc_apply]
  rw [mixedBvpFund, hext, h, coshSinhMat_zero, mul_one]

/-- Closed-form fundamental solution $\eta_1(t) = \cosh t$ for $\beta \equiv 1$. -/
@[simp] theorem mixedBvpEta_const_one (t : ℝ) :
    mixedBvpEta (fun _ ↦ 1) t = Real.cosh t := by
  rw [mixedBvpEta_apply, mixedBvpFund_const_one, coshSinhMat_apply]; simp

/-- Closed-form fundamental solution $\zeta_1(t) = \sinh(1 - t)$ for $\beta \equiv 1$. -/
@[simp] theorem mixedBvpZeta_const_one (t : ℝ) :
    mixedBvpZeta (fun _ ↦ 1) t = Real.sinh (1 - t) := by
  rw [mixedBvpZeta_apply, mixedBvpFund_const_one, mixedBvpFund_const_one,
    coshSinhMat_apply, coshSinhMat_apply, coshSinhMat_apply, coshSinhMat_apply, Real.sinh_sub]
  simp

/-- Closed-form positivity constant $\delta_1 = (\sinh 1)^{-1}$ for $\beta \equiv 1$. -/
@[simp] theorem mixedBvpDelta_const_one :
    mixedBvpDelta (fun _ ↦ 1) = (Real.sinh 1)⁻¹ := by
  rw [mixedBvpDelta_apply, mixedBvpZeta_const_one, sub_zero]

/-- Closed-form diagonal Green's function $G_1(t, t) = \cosh t \sinh(1 - t) / \cosh 1$ for
$\beta \equiv 1$. -/
@[simp] theorem mixedBvpGreen_diag_const_one (t : ℝ) :
    mixedBvpGreen (fun _ ↦ 1) t t = Real.cosh t * Real.sinh (1 - t) / Real.cosh 1 := by
  rw [mixedBvpGreen_apply, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim,
    mixedBvpEta_const_one, mixedBvpEta_const_one, mixedBvpZeta_const_one]; ring

end ClosedFormWitnesses

end ODE

end
