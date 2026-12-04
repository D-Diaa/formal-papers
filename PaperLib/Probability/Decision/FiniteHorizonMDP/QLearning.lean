module

public import PaperLib.Probability.Decision.FiniteHorizonMDP.Basic
public import Mathlib.Probability.Process.Adapted

import PaperLib.Probability.StochasticApproximation.QLearning

/-!
# Asynchronous Finite-Horizon Tabular Q-Learning

Stage-dependent optimal state-action value functions, asynchronous tabular $Q$-learning iterates,
and almost-sure backward-induction convergence for finite-horizon Markov decision processes.

## Main declarations

- `ProbabilityTheory.fhOptQVal`, `ProbabilityTheory.fhOptQVal_def`,
  `ProbabilityTheory.fhOptQVal_of_lt`, `ProbabilityTheory.fhOptQVal_of_le`,
  `ProbabilityTheory.sup'_fhOptQVal_eq_fhOptValue`,
  `ProbabilityTheory.fhActionVal_fhPolicyValue_le_fhOptQVal`: stage-dependent finite-horizon
  optimal $Q$-function $Q_t^*(s, a)$ and its Bellman optimality and policy dominance properties.
- `ProbabilityTheory.fhQLearningIter`, `ProbabilityTheory.fhQLearningIter_def`,
  `ProbabilityTheory.fhQLearningIter_zero`, `ProbabilityTheory.fhQLearningIter_succ`,
  `ProbabilityTheory.fhQLearningIter_of_le`: asynchronous finite-horizon tabular $Q$-learning
  iterates on stage- and state-dependent feasible action sets.
- `ProbabilityTheory.fhQLearning_ae_tendsto`: almost-sure convergence of asynchronous
  finite-horizon tabular $Q$-learning to $Q_t^*(s, a)$ at all epochs $t \le N$ and feasible
  state-action pairs under Robbins--Monro step sizes, proved by backward induction via
  martingale-difference noise convergence and contraction-perturbation damping.
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Stage-Dependent Finite-Horizon Optimal Q-Function -/

section OptQVal

variable {S A : Type*} [Fintype S] (feas : ℕ → S → Finset A)
  (hfeas : ∀ t s, (feas t s).Nonempty) (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ)

/-- Stage-dependent finite-horizon optimal $Q$-function $Q_t^*(s, a)$, defined for $t < N$ by
$Q_t(V_{t+1}^*)(s, a)$ and for $t \ge N$ by the terminal state reward $r_N(s)$. -/
@[expose] def fhOptQVal (rN : S → ℝ) (N : ℕ) (t : ℕ) (s : S) (a : A) : ℝ :=
  if t < N then fhActionVal P r t (fhOptValue feas hfeas P r rN N (t + 1)) s a else rN s

/-- Definitional unfolding of `ProbabilityTheory.fhOptQVal`. -/
lemma fhOptQVal_def (rN : S → ℝ) (N : ℕ) (t : ℕ) (s : S) (a : A) :
    fhOptQVal feas hfeas P r rN N t s a =
      if t < N then fhActionVal P r t (fhOptValue feas hfeas P r rN N (t + 1)) s a else rN s :=
  rfl

/-- At stages $t < N$, `ProbabilityTheory.fhOptQVal` evaluates `fhActionVal` at $V_{t+1}^*$. -/
@[simp, grind =]
lemma fhOptQVal_of_lt (rN : S → ℝ) (N : ℕ) {t : ℕ} (ht : t < N) (s : S) (a : A) :
    fhOptQVal feas hfeas P r rN N t s a =
      fhActionVal P r t (fhOptValue feas hfeas P r rN N (t + 1)) s a :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- At or past the terminal epoch $t \ge N$, `ProbabilityTheory.fhOptQVal` equals $r_N(s)$. -/
@[simp, grind =]
lemma fhOptQVal_of_le (rN : S → ℝ) (N : ℕ) {t : ℕ} (ht : N ≤ t) (s : S) (a : A) :
    fhOptQVal feas hfeas P r rN N t s a = rN s :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

/-- Maximizing `ProbabilityTheory.fhOptQVal` over feasible actions $a \in A_t(s)$ recovers
$V_t^*(s)$ for every stage $t < N$. -/
theorem sup'_fhOptQVal_eq_fhOptValue (rN : S → ℝ) (N : ℕ) {t : ℕ} (ht : t < N) (s : S) :
    (feas t s).sup' (hfeas t s) (fhOptQVal feas hfeas P r rN N t s) =
      fhOptValue feas hfeas P r rN N t s := by
  rw [fhOptValue_step feas hfeas P r rN N ht, fhOptBellmanOp_apply]
  congr 1; ext a; exact fhOptQVal_of_lt feas hfeas P r rN N ht s a

/-- Every feasible policy $\pi$ satisfies $Q_t(V_{t+1}^\pi)(s, a) \le Q_t^*(s, a)$ for $t < N$. -/
theorem fhActionVal_fhPolicyValue_le_fhOptQVal (rN : S → ℝ) (N : ℕ) {π : ℕ → S → A}
    (hπ : IsFhFeasiblePolicy feas N π) {t : ℕ} (ht : t < N) (s : S) (a : A) :
    fhActionVal P r t (fhPolicyValue P r rN N π (t + 1)) s a ≤
      fhOptQVal feas hfeas P r rN N t s a := by
  rw [fhOptQVal_of_lt feas hfeas P r rN N ht s a]
  exact fhActionVal_mono P r t (fhPolicyValue_le_fhOptValue feas hfeas P r rN N hπ (t + 1)) s a

end OptQVal

/-! ### Asynchronous Finite-Horizon Tabular Q-Learning Iterates -/

section IterDefs

variable {S A Ω : Type*} (feas : ℕ → S → Finset A)
  (hfeas : ∀ t s, (feas t s).Nonempty) (rN : S → ℝ) (N : ℕ)
  (Q₀ : ℕ → S → A → ℝ) (α : ℕ → Ω → ℕ → S → A → ℝ)
  (rObs : ℕ → Ω → ℕ → S → A → ℝ) (nextState : ℕ → Ω → ℕ → S → A → S)

/-- Asynchronous finite-horizon tabular $Q$-learning iterate sequence
`k ↦ ω ↦ t ↦ s ↦ a ↦ ℝ`, initialized to `Q₀ t s a` for `t < N` and `rN s` for `N ≤ t`, and
updating each stage `t < N` via `rObs k ω t s a + max_{a' ∈ A_{t+1}(s')} Q_k(t+1, s', a')`. -/
@[expose] def fhQLearningIter : ℕ → Ω → ℕ → S → A → ℝ
  | 0, _, t, s, a => if t < N then Q₀ t s a else rN s
  | k + 1, ω, t, s, a =>
    if t < N then
      let Qk := fhQLearningIter k ω
      let s' := nextState k ω t s a
      (1 - α k ω t s a) * Qk t s a +
        α k ω t s a * (rObs k ω t s a +
          (feas (t + 1) s').sup' (hfeas (t + 1) s') fun a' ↦ Qk (t + 1) s' a')
    else rN s

/-- Structural pattern-matching equation for `ProbabilityTheory.fhQLearningIter`. -/
lemma fhQLearningIter_def (k : ℕ) (ω : Ω) (t : ℕ) (s : S) (a : A) :
    fhQLearningIter feas hfeas rN N Q₀ α rObs nextState k ω t s a =
      match k with
      | 0 => if t < N then Q₀ t s a else rN s
      | j + 1 =>
        if t < N then
          let Qj := fhQLearningIter feas hfeas rN N Q₀ α rObs nextState j ω
          let s' := nextState j ω t s a
          (1 - α j ω t s a) * Qj t s a +
            α j ω t s a * (rObs j ω t s a +
              (feas (t + 1) s').sup' (hfeas (t + 1) s') fun a' ↦ Qj (t + 1) s' a')
        else rN s := by
  cases k <;> rfl

/-- At iteration `0`, `ProbabilityTheory.fhQLearningIter` equals
`if t < N then Q₀ t s a else rN s`. -/
@[simp, grind =]
lemma fhQLearningIter_zero (ω : Ω) (t : ℕ) (s : S) (a : A) :
    fhQLearningIter feas hfeas rN N Q₀ α rObs nextState 0 ω t s a =
      if t < N then Q₀ t s a else rN s := rfl

/-- One-step recursion for `ProbabilityTheory.fhQLearningIter`. -/
@[simp, grind =]
lemma fhQLearningIter_succ (k : ℕ) (ω : Ω) (t : ℕ) (s : S) (a : A) :
    fhQLearningIter feas hfeas rN N Q₀ α rObs nextState (k + 1) ω t s a =
      if t < N then
        let Qk := fhQLearningIter feas hfeas rN N Q₀ α rObs nextState k ω
        let s' := nextState k ω t s a
        (1 - α k ω t s a) * Qk t s a +
          α k ω t s a * (rObs k ω t s a +
            (feas (t + 1) s').sup' (hfeas (t + 1) s') fun a' ↦ Qk (t + 1) s' a')
      else rN s := rfl

/-- At or past the terminal epoch `N ≤ t`, `ProbabilityTheory.fhQLearningIter` equals `rN s`. -/
@[simp, grind =]
lemma fhQLearningIter_of_le (k : ℕ) (ω : Ω) {t : ℕ} (ht : N ≤ t) (s : S) (a : A) :
    fhQLearningIter feas hfeas rN N Q₀ α rObs nextState k ω t s a = rN s := by
  cases k with
  | zero => exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)
  | succ j => exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

end IterDefs

/-! ### Almost-Sure Backward-Induction Convergence -/

section ConvergenceHelpers

private lemma nat_le_backward_ind {P : ℕ → Prop} (N : ℕ)
    (hN : P N) (hstep : ∀ t < N, P (t + 1) → P t) {t : ℕ} (ht : t ≤ N) : P t := by
  suffices h : ∀ d m : ℕ, m ≤ N → N - m = d → P m from h (N - t) t ht rfl
  intro d; induction d with
  | zero =>
    intro m hm h0
    have hEq : m = N := by omega
    subst hEq
    exact hN
  | succ d ih => intro m hm hmd; exact hstep m (by omega) (ih (m + 1) (by omega) (by omega))

private lemma abs_sup'_sub_sup'_le {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f g : α → ℝ) :
    |s.sup' hs f - s.sup' hs g| ≤ s.sup' hs (fun a ↦ |f a - g a|) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · refine sub_le_iff_le_add'.mpr (Finset.sup'_le hs _ fun a ha ↦ ?_)
    have h1 := Finset.le_sup' g ha
    have h2 : |f a - g a| ≤ s.sup' hs (fun b ↦ |f b - g b|) :=
      Finset.le_sup' (fun b ↦ |f b - g b|) ha
    linarith [(abs_sub_le_iff.mp h2).1]
  · refine sub_le_iff_le_add'.mpr (Finset.sup'_le hs _ fun a ha ↦ ?_)
    have h1 := Finset.le_sup' f ha
    have h2 : |f a - g a| ≤ s.sup' hs (fun b ↦ |f b - g b|) :=
      Finset.le_sup' (fun b ↦ |f b - g b|) ha
    linarith [(abs_sub_le_iff.mp h2).2]

private lemma tendsto_sup'_zero {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {u : α → ℕ → ℝ} (hu : ∀ a ∈ s, Tendsto (u a) atTop (𝓝 0)) :
    Tendsto (fun k ↦ s.sup' hs (fun a ↦ u a k)) atTop (𝓝 0) := by
  have hu' : ∀ a ∈ s, ∀ ε > 0, ∃ N, ∀ n ≥ N, |u a n| < ε := fun a ha ↦ by
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_atTop.mp (hu a ha)
  rw [Metric.tendsto_atTop]; intro ε hε
  choose N hN using hu'
  let M : ℕ := s.attach.sup fun x ↦ N x.1 x.2 ε hε
  have hM : ∀ (a : α) (ha : a ∈ s), N a ha ε hε ≤ M := fun a ha ↦
    Finset.le_sup (f := fun x : {x // x ∈ s} ↦ N x.1 x.2 ε hε) (Finset.mem_attach s ⟨a, ha⟩)
  refine ⟨M, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  have hlt : s.sup' hs (fun a ↦ u a k) < ε :=
    (Finset.sup'_lt_iff hs).mpr fun a ha ↦ (abs_lt.mp (hN a ha ε hε k ((hM a ha).trans hk))).2
  obtain ⟨a₀, ha₀⟩ := hs
  exact ⟨((abs_lt.mp (hN a₀ ha₀ ε hε k ((hM a₀ ha₀).trans hk))).1).trans_le
      (Finset.le_sup' (fun a ↦ u a k) ha₀), hlt⟩

private lemma ae_tendsto_asyncLinearNoise_fhBellman {Ω S A : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (feas : ℕ → S → Finset A) (hfeas : ∀ t s, (feas t s).Nonempty)
    (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ) (rN : S → ℝ) (N : ℕ)
    {α : ℕ → Ω → ℕ → S → A → ℝ}
    (hα_meas : ∀ t s a, StronglyAdapted ℱ (fun k ω ↦ α k ω t s a))
    (hα₀ : ∀ k ω t s a, 0 ≤ α k ω t s a) (hα₁ : ∀ k ω t s a, α k ω t s a ≤ 1)
    {rObs : ℕ → Ω → ℕ → S → A → ℝ} {nextState : ℕ → Ω → ℕ → S → A → S}
    (hR_meas : ∀ k t s a, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ rObs k ω t s a))
    (hS'_meas : ∀ k t s a, Measurable[ℱ (k + 1)] (fun ω ↦ nextState k ω t s a))
    {M : ℝ} (hR_bdd : ∀ k ω t s a, |rObs k ω t s a| ≤ M)
    (hR_mean : ∀ k t s a, μ[fun ω ↦ rObs k ω t s a | ℱ k] =ᵐ[μ] fun _ ↦ r t s a)
    (hP_law : ∀ k t s a s',
      μ[Set.indicator {ω | nextState k ω t s a = s'} (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
        fun _ ↦ (P t s a s').toReal)
    (hα_ns : ∀ t < N, ∀ s, ∀ a ∈ feas t s, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ α k ω t s a))
    (hα_sq : ∀ t < N, ∀ s, ∀ a ∈ feas t s, ∀ᵐ ω ∂μ, Summable (fun k ↦ α k ω t s a ^ 2)) :
    ∀ᵐ ω ∂μ, ∀ t < N, ∀ s, ∀ a ∈ feas t s,
      Tendsto (asyncLinearNoise (fun k ↦ α k ω t s a)
        (fun k ↦ rObs k ω t s a +
          fhOptValue feas hfeas P r rN N (t + 1) (nextState k ω t s a) -
          fhOptQVal feas hfeas P r rN N t s a) 0) atTop (𝓝 0) := by
  classical
  have hsingle : ∀ t < N, ∀ s, ∀ a ∈ feas t s, ∀ᵐ ω ∂μ,
      Tendsto (asyncLinearNoise (fun k ↦ α k ω t s a)
        (fun k ↦ rObs k ω t s a +
          fhOptValue feas hfeas P r rN N (t + 1) (nextState k ω t s a) -
          fhOptQVal feas hfeas P r rN N t s a) 0) atTop (𝓝 0) := by
    intro t ht s a ha
    let V : S → ℝ := fhOptValue feas hfeas P r rN N (t + 1)
    let qStar : ℝ := fhOptQVal feas hfeas P r rN N t s a
    let ξ : ℕ → Ω → ℝ := fun k ω ↦ rObs k ω t s a + V (nextState k ω t s a) - qStar
    have hS'_set : ∀ k (s' : S), MeasurableSet[ℱ (k + 1)] {ω | nextState k ω t s a = s'} :=
      fun k s' ↦ hS'_meas k t s a (MeasurableSet.singleton s')
    have hV_comp_eq : ∀ k ω, V (nextState k ω t s a) =
        ∑ s' : S, ({ω' | nextState k ω' t s a = s'}.indicator (fun _ ↦ (1 : ℝ)) ω) * V s' := by
      intro k ω; rw [Finset.sum_eq_single (nextState k ω t s a)]
      · simp
      · intro s' _ hs'; simp [hs'.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hξ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξ k) := fun k ↦ by
      have hV_sm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ V (nextState k ω t s a)) := by
        rw [show (fun ω ↦ V (nextState k ω t s a)) = ∑ s' ∈ Finset.univ, fun ω ↦
            ({ω' | nextState k ω' t s a = s'}.indicator (fun _ ↦ (1 : ℝ)) ω) * V s' by
          ext ω; rw [Finset.sum_apply]; exact hV_comp_eq k ω]
        exact Finset.stronglyMeasurable_sum Finset.univ fun s' _ ↦
          (stronglyMeasurable_const.indicator (hS'_set k s')).mul stronglyMeasurable_const
      exact ((hR_meas k t s a).add hV_sm).sub stronglyMeasurable_const
    let MV : ℝ := ∑ s' : S, |V s'|
    let K : ℝ := max M 0 + MV + |qStar|
    have hK_nn : 0 ≤ K := by
      have : 0 ≤ MV := Finset.sum_nonneg fun s' _ ↦ abs_nonneg _
      have : 0 ≤ max M 0 := le_max_right M 0
      have : 0 ≤ |qStar| := abs_nonneg qStar
      dsimp only [K]; linarith
    have hξ_bdd : ∀ k ω, |ξ k ω| ≤ K := fun k ω ↦ by
      have hV_le : |V (nextState k ω t s a)| ≤ MV :=
        Finset.single_le_sum (fun s' _ ↦ abs_nonneg (V s')) (Finset.mem_univ _)
      have hR_le : |rObs k ω t s a| ≤ max M 0 := (hR_bdd k ω t s a).trans (le_max_left M 0)
      dsimp only [ξ, K]
      calc |rObs k ω t s a + V (nextState k ω t s a) - qStar|
          ≤ |rObs k ω t s a + V (nextState k ω t s a)| + |qStar| := abs_sub _ _
        _ ≤ (|rObs k ω t s a| + |V (nextState k ω t s a)|) + |qStar| :=
            add_le_add_left (abs_add_le _ _) _
        _ ≤ (max M 0 + MV) + |qStar| := by gcongr
    have hξ_int : ∀ k, Integrable (ξ k) μ := fun k ↦
      Integrable.of_bound ((hξ_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable K
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hξ_bdd k ω)
    have hξ_md : IsMartingaleDifference ξ ℱ μ := by
      rw [isMartingaleDifference_iff]
      refine ⟨hξ_meas, hξ_int, fun k ↦ ?_⟩
      let indS' : S → Ω → ℝ := fun s' ↦
        {ω' | nextState k ω' t s a = s'}.indicator (fun _ ↦ (1 : ℝ))
      let f₀ : Ω → ℝ := (fun ω ↦ rObs k ω t s a) - fun _ ↦ r t s a
      let g : S → Ω → ℝ := fun s' ω ↦ (indS' s' ω - (P t s a s').toReal) * V s'
      have hR_int : Integrable (fun ω ↦ rObs k ω t s a) μ :=
        Integrable.of_bound ((hR_meas k t s a).mono (ℱ.le (k + 1))).aestronglyMeasurable M
          (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hR_bdd k ω t s a)
      have hind_int : ∀ s' : S, Integrable (indS' s') μ := fun s' ↦
        (integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ (hS'_set k s'))
      have hf₀_int : Integrable f₀ μ := hR_int.sub (integrable_const _)
      have hg_int : ∀ s' : S, Integrable (g s') μ := fun s' ↦
        ((hind_int s').sub (integrable_const _)).mul_const (V s')
      have hsum_int : Integrable (fun ω ↦ ∑ s' ∈ Finset.univ, g s' ω) μ :=
        integrable_finsetSum Finset.univ fun s' _ ↦ hg_int s'
      have hξ_split : ξ k = f₀ + fun ω ↦ ∑ s' ∈ Finset.univ, g s' ω := by
        ext ω; simp only [ξ, f₀, g, indS', qStar, Pi.add_apply, Pi.sub_apply]
        rw [hV_comp_eq k ω, fhOptQVal_of_lt feas hfeas P r rN N ht s a]
        simp only [fhActionVal_def, V, sub_mul, Finset.sum_sub_distrib]; ring
      have hf₀_ce : μ[f₀ | ℱ k] =ᵐ[μ] 0 := by
        filter_upwards [condExp_sub hR_int (integrable_const (r t s a)) (ℱ k),
          hR_mean k t s a] with ω hsub hmean
        simp only [Pi.sub_apply, Pi.zero_apply] at hsub hmean ⊢
        rw [hsub, condExp_const (ℱ.le k) (r t s a), hmean, sub_self]
      have hg_ce : ∀ s' : S, μ[g s' | ℱ k] =ᵐ[μ] 0 := fun s' ↦ by
        rw [show g s' = V s' • (indS' s' - fun _ ↦ (P t s a s').toReal) from
          funext fun ω ↦ by simp [g, smul_eq_mul, mul_comm]]
        filter_upwards [condExp_smul (V s') (indS' s' - fun _ ↦ (P t s a s').toReal) (ℱ k),
          condExp_sub (hind_int s') (integrable_const (P t s a s').toReal) (ℱ k),
          hP_law k t s a s'] with ω hsm hsub hlaw
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply] at hsm hsub hlaw ⊢
        rw [hsm, hsub, condExp_const (ℱ.le k) (P t s a s').toReal, hlaw, sub_self, smul_zero]
      have hsum_ce : μ[fun ω ↦ ∑ s' ∈ Finset.univ, g s' ω | ℱ k] =ᵐ[μ] 0 := by
        have hlin := condExp_finsetSum (s := Finset.univ) (fun s' _ ↦ hg_int s') (ℱ k)
        rw [show (fun ω ↦ ∑ s' ∈ Finset.univ, g s' ω) = ∑ s' ∈ Finset.univ, g s' by
          ext ω; simp only [Finset.sum_apply]]
        filter_upwards [hlin, ae_all_iff.mpr hg_ce] with ω hlin' hzero
        simp only [Pi.zero_apply] at hzero ⊢
        rw [hlin', Finset.sum_apply]; exact Finset.sum_eq_zero fun s' _ ↦ hzero s'
      rw [hξ_split]
      filter_upwards [condExp_add hf₀_int hsum_int (ℱ k), hf₀_ce, hsum_ce] with ω hadd h1 h2
      simp only [Pi.add_apply, Pi.zero_apply] at hadd h1 h2 ⊢; rw [hadd, h1, h2, add_zero]
    have hξ_L2 : ∀ k, MemLp (ξ k) 2 μ := fun k ↦
      MemLp.of_bound ((hξ_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable K
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hξ_bdd k ω)
    have hcond_sq : ∀ k, μ[fun ω' ↦ ‖ξ k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ K ^ 2 := fun k ↦ by
      simp_rw [Real.norm_eq_abs, sq_abs]
      have hle : (fun ω' ↦ ξ k ω' ^ 2) ≤ᵐ[μ] fun _ ↦ K ^ 2 := ae_of_all _ fun ω' ↦ by
        dsimp only; rw [← sq_abs (ξ k ω')]
        exact pow_le_pow_left₀ (abs_nonneg _) (hξ_bdd k ω') 2
      have hmono := condExp_mono (m := ℱ k) (by simpa only [Real.norm_eq_abs, sq_abs] using
        (hξ_L2 k).integrable_sq) (integrable_const (K ^ 2)) hle
      rwa [condExp_const (ℱ.le k) (K ^ 2)] at hmono
    have hcond_nn : ∀ k, 0 ≤ᵐ[μ] μ[fun ω' ↦ ‖ξ k ω'‖ ^ 2 | ℱ k] := fun k ↦
      condExp_nonneg (ae_of_all _ fun ω' ↦ sq_nonneg ‖ξ k ω'‖)
    filter_upwards [hξ_md.ae_exists_tendsto_weightedNoiseSum_on_event hξ_L2 (hα_meas t s a),
      ae_all_iff.mpr hcond_sq, ae_all_iff.mpr hcond_nn,
      hα_ns t ht s a ha, hα_sq t ht s a ha] with ω hω hsq hnn hns hsq_α
    obtain ⟨L, hL⟩ := hω (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (hnn k))
      (fun k ↦ mul_le_mul_of_nonneg_left (hsq k) (sq_nonneg _)) (hsq_α.mul_right (K ^ 2)))
    exact tendsto_asyncLinearNoise_zero_of_tendsto_sum
      (fun k ↦ ⟨hα₀ k ω t s a, hα₁ k ω t s a⟩) hns
      (hL.congr fun n ↦ by simp only [weightedNoiseSum_def, smul_eq_mul]; rfl) 0
  have hfin : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range N, ∀ s ∈ Finset.univ, ∀ a ∈ feas t s,
      Tendsto (asyncLinearNoise (fun k ↦ α k ω t s a)
        (fun k ↦ rObs k ω t s a +
          fhOptValue feas hfeas P r rN N (t + 1) (nextState k ω t s a) -
          fhOptQVal feas hfeas P r rN N t s a) 0) atTop (𝓝 0) :=
    eventually_all_finset (Finset.range N) |>.mpr fun t ht ↦
      eventually_all_finset Finset.univ |>.mpr fun s _ ↦
        eventually_all_finset (feas t s) |>.mpr fun a ha ↦
          hsingle t (Finset.mem_range.mp ht) s a ha
  filter_upwards [hfin] with ω hω t ht s a ha
  exact hω t (Finset.mem_range.mpr ht) s (Finset.mem_univ s) a ha

private lemma tendsto_fhQLearningIter_of_tendsto_noise {S A Ω : Type*}
    [Fintype S] [Nonempty S]
    (feas : ℕ → S → Finset A) (hfeas : ∀ t s, (feas t s).Nonempty)
    (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ) (rN : S → ℝ) (N : ℕ)
    (Q₀ : ℕ → S → A → ℝ) (α : ℕ → Ω → ℕ → S → A → ℝ)
    (rObs : ℕ → Ω → ℕ → S → A → ℝ) (nextState : ℕ → Ω → ℕ → S → A → S)
    (ω : Ω)
    (hα₀ : ∀ k ω t s a, 0 ≤ α k ω t s a) (hα₁ : ∀ k ω t s a, α k ω t s a ≤ 1)
    (hα_ns : ∀ t < N, ∀ s, ∀ a ∈ feas t s, ¬ Summable (fun k ↦ α k ω t s a))
    (hnoise : ∀ t < N, ∀ s, ∀ a ∈ feas t s,
      Tendsto (asyncLinearNoise (fun k ↦ α k ω t s a)
        (fun k ↦ rObs k ω t s a +
          fhOptValue feas hfeas P r rN N (t + 1) (nextState k ω t s a) -
          fhOptQVal feas hfeas P r rN N t s a) 0) atTop (𝓝 0)) :
    ∀ t ≤ N, ∀ s, ∀ a ∈ feas t s,
      Tendsto (fun k ↦ fhQLearningIter feas hfeas rN N Q₀ α rObs nextState k ω t s a)
        atTop (𝓝 (fhOptQVal feas hfeas P r rN N t s a)) := by
  let Q := fhQLearningIter feas hfeas rN N Q₀ α rObs nextState
  let V := fhOptValue feas hfeas P r rN N
  let Qs := fhOptQVal feas hfeas P r rN N
  refine fun t ht ↦ nat_le_backward_ind
    (P := fun m ↦ ∀ s, ∀ a ∈ feas m s, Tendsto (fun k ↦ Q k ω m s a) atTop (𝓝 (Qs m s a)))
    N ?_ ?_ ht
  · intro s a _; dsimp only [Qs]
    rw [show (fun k ↦ Q k ω N s a) = fun _ ↦ rN s from funext fun k ↦
      fhQLearningIter_of_le feas hfeas rN N Q₀ α rObs nextState k ω le_rfl s a,
      fhOptQVal_of_le feas hfeas P r rN N le_rfl s a]
    exact tendsto_const_nhds
  · intro m hm ih
    let Vk : ℕ → S → ℝ := fun k s' ↦
      (feas (m + 1) s').sup' (hfeas (m + 1) s') (fun a' ↦ Q k ω (m + 1) s' a')
    have hVk_tendsto : ∀ s' : S, Tendsto (fun k ↦ |Vk k s' - V (m + 1) s'|) atTop (𝓝 0) := by
      intro s'
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hm) with hm1 | hm1
      · have hsup_zero : Tendsto (fun k ↦ (feas (m + 1) s').sup' (hfeas (m + 1) s')
            (fun a' ↦ |Q k ω (m + 1) s' a' - Qs (m + 1) s' a'|)) atTop (𝓝 0) :=
          tendsto_sup'_zero (hfeas (m + 1) s') fun a' ha' ↦ by
            have hsub : Tendsto (fun k ↦ Q k ω (m + 1) s' a' - Qs (m + 1) s' a') atTop (𝓝 0) := by
              simpa only [sub_self] using (ih s' a' ha').sub_const (Qs (m + 1) s' a')
            simpa only [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp hsub
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup_zero
          (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
        dsimp only [Vk, V]; rw [← sup'_fhOptQVal_eq_fhOptValue feas hfeas P r rN N hm1 s']
        exact abs_sup'_sub_sup'_le (hfeas (m + 1) s') _ _
      · have hconst : (fun k ↦ |Vk k s' - V (m + 1) s'|) = fun _ ↦ 0 := by
          ext k; dsimp only [Vk, V]
          rw [show (fun a' ↦ Q k ω (m + 1) s' a') = fun _ ↦ rN s' from funext fun a' ↦
              fhQLearningIter_of_le feas hfeas rN N Q₀ α rObs nextState k ω (by omega) s' a',
            Finset.sup'_const, fhOptValue_of_le feas hfeas P r rN N (by omega), sub_self, abs_zero]
        rw [hconst]; exact tendsto_const_nhds
    let δ : ℕ → ℝ := fun k ↦
      Finset.univ.sup' Finset.univ_nonempty (fun s' ↦ |Vk k s' - V (m + 1) s'|)
    have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
      tendsto_sup'_zero Finset.univ_nonempty fun s' _ ↦ hVk_tendsto s'
    intro s a ha
    let ξ : ℕ → ℝ := fun k ↦ rObs k ω m s a + V (m + 1) (nextState k ω m s a) - Qs m s a
    let U : ℕ → ℝ := asyncLinearNoise (fun k ↦ α k ω m s a) ξ 0
    let Z : ℕ → ℝ := fun k ↦ (Q k ω m s a - Qs m s a) - U k
    have hZ_rec : ∀ k, |Z (k + 1)| ≤ (1 - α k ω m s a) * |Z k| + α k ω m s a * δ k + 0 := by
      intro k
      have h1α : 0 ≤ 1 - α k ω m s a := sub_nonneg.mpr (hα₁ k ω m s a)
      have hQ_succ : Q (k + 1) ω m s a = (1 - α k ω m s a) * Q k ω m s a +
          α k ω m s a * (rObs k ω m s a + Vk k (nextState k ω m s a)) := by
        dsimp only [Q, Vk]; rw [fhQLearningIter_succ]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hm h
      have hZ_eq : Z (k + 1) = (1 - α k ω m s a) * Z k +
          α k ω m s a * (Vk k (nextState k ω m s a) - V (m + 1) (nextState k ω m s a)) := by
        dsimp only [Z, U, ξ]; rw [hQ_succ, asyncLinearNoise_succ_of_le _ _ (Nat.zero_le k)]; ring
      have hη_le : |Vk k (nextState k ω m s a) - V (m + 1) (nextState k ω m s a)| ≤ δ k :=
        Finset.le_sup' (fun s' ↦ |Vk k s' - V (m + 1) s'|) (Finset.mem_univ _)
      rw [hZ_eq, add_zero]
      calc |(1 - α k ω m s a) * Z k +
            α k ω m s a * (Vk k (nextState k ω m s a) - V (m + 1) (nextState k ω m s a))|
          ≤ |(1 - α k ω m s a) * Z k| +
              |α k ω m s a * (Vk k (nextState k ω m s a) - V (m + 1) (nextState k ω m s a))| :=
            abs_add_le _ _
        _ = (1 - α k ω m s a) * |Z k| +
              α k ω m s a * |Vk k (nextState k ω m s a) - V (m + 1) (nextState k ω m s a)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1α, abs_of_nonneg (hα₀ k ω m s a)]
        _ ≤ (1 - α k ω m s a) * |Z k| + α k ω m s a * δ k :=
            add_le_add_right (mul_le_mul_of_nonneg_left hη_le (hα₀ k ω m s a)) _
    have hZ_tendsto : Tendsto Z atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_zero_of_contraction_perturbation
        (fun _ ↦ abs_nonneg _) (fun k ↦ hα₀ k ω m s a) (fun _ ↦ le_rfl)
        (hα_ns m hm s a ha) (Eventually.of_forall fun k ↦ hα₁ k ω m s a)
        hδ_tendsto summable_zero (Eventually.of_forall hZ_rec)
    have hdiff_tendsto : Tendsto (fun k ↦ Q k ω m s a - Qs m s a) atTop (𝓝 0) := by
      rw [show (fun k ↦ Q k ω m s a - Qs m s a) = fun k ↦ Z k + U k from
        funext fun k ↦ by dsimp only [Z]; ring]
      simpa only [add_zero] using hZ_tendsto.add (hnoise m hm s a ha)
    simpa only [sub_add_cancel, zero_add] using hdiff_tendsto.add (tendsto_const_nhds (x :=
      Qs m s a))

end ConvergenceHelpers

section Convergence

/-- **Almost-sure convergence of asynchronous finite-horizon tabular $Q$-learning**:
on a finite state space $S$ with nonempty finite feasible action sets `feas t s` ($A_t(s)$) over
horizon $N$, if the step sizes $\alpha_k(t, s, a) \in [0, 1]$ are adapted and satisfy the
Robbins--Monro conditions $\sum_k \alpha_k(t, s, a) = \infty$ and
$\sum_k \alpha_k(t, s, a)^2 < \infty$ almost surely for every $t < N$, $s \in S$, and
$a \in A_t(s)$, and the $\mathcal{F}_{k+1}$-measurable reward and next-state samples
$(r_k, s'_k)$ are uniformly bounded and conditionally unbiased with respect to $(r_t, P_t)$ given
$\mathcal{F}_k$, then almost surely the iterates `fhQLearningIter` converge to `fhOptQVal` at
every epoch $t \le N$, state $s \in S$, and feasible action $a \in A_t(s)$. -/
theorem fhQLearning_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {S A : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (feas : ℕ → S → Finset A) (hfeas : ∀ t s, (feas t s).Nonempty)
    (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ) (rN : S → ℝ) (N : ℕ)
    (Q₀ : ℕ → S → A → ℝ) (α : ℕ → Ω → ℕ → S → A → ℝ)
    (rObs : ℕ → Ω → ℕ → S → A → ℝ) (nextState : ℕ → Ω → ℕ → S → A → S)
    (hα_meas : ∀ t s a, StronglyAdapted ℱ (fun k ω ↦ α k ω t s a))
    (hα₀ : ∀ k ω t s a, 0 ≤ α k ω t s a) (hα₁ : ∀ k ω t s a, α k ω t s a ≤ 1)
    (hR_meas : ∀ k t s a, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ rObs k ω t s a))
    (hS'_meas : ∀ k t s a, Measurable[ℱ (k + 1)] (fun ω ↦ nextState k ω t s a))
    (hR_bdd : ∃ M : ℝ, ∀ k ω t s a, |rObs k ω t s a| ≤ M)
    (hR_mean : ∀ k t s a, μ[fun ω ↦ rObs k ω t s a | ℱ k] =ᵐ[μ] fun _ ↦ r t s a)
    (hP_law : ∀ k t s a s',
      μ[Set.indicator {ω | nextState k ω t s a = s'} (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ]
        fun _ ↦ (P t s a s').toReal)
    (hα_ns : ∀ t < N, ∀ s, ∀ a ∈ feas t s, ∀ᵐ ω ∂μ, ¬ Summable (fun k ↦ α k ω t s a))
    (hα_sq : ∀ t < N, ∀ s, ∀ a ∈ feas t s, ∀ᵐ ω ∂μ, Summable (fun k ↦ α k ω t s a ^ 2)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ N, ∀ s, ∀ a ∈ feas t s,
      Tendsto (fun k ↦ fhQLearningIter feas hfeas rN N Q₀ α rObs nextState k ω t s a)
        atTop (𝓝 (fhOptQVal feas hfeas P r rN N t s a)) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ae_of_all _ fun _ _ _ s ↦ isEmptyElim s
  obtain ⟨M, hM⟩ := hR_bdd
  have hnoise := ae_tendsto_asyncLinearNoise_fhBellman feas hfeas P r rN N
    hα_meas hα₀ hα₁ hR_meas hS'_meas hM hR_mean hP_law hα_ns hα_sq
  have hns_fin : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range N, ∀ s ∈ Finset.univ, ∀ a ∈ feas t s,
      ¬ Summable (fun k ↦ α k ω t s a) :=
    eventually_all_finset (Finset.range N) |>.mpr fun t ht ↦
      eventually_all_finset Finset.univ |>.mpr fun s _ ↦
        eventually_all_finset (feas t s) |>.mpr fun a ha ↦
          hα_ns t (Finset.mem_range.mp ht) s a ha
  filter_upwards [hnoise, hns_fin] with ω hnoise_ω hns_ω
  exact tendsto_fhQLearningIter_of_tendsto_noise feas hfeas P r rN N Q₀ α rObs nextState ω
    hα₀ hα₁ (fun t ht s a ha ↦ hns_ω t (Finset.mem_range.mpr ht) s (Finset.mem_univ s) a ha)
    hnoise_ω

end Convergence

end ProbabilityTheory
