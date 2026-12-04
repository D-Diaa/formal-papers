module

public import PaperLib.Optimization.Control.LQG.GaussianStationaryMoments

/-!
# Expected Cost and Regret Decomposition for Discrete-Time LQG Control

Expected finite-horizon cost and regret decompositions for discrete-time linear-quadratic-Gaussian
(LQG) control with randomized causal output-feedback policies on canonical
`PurifiedRollout` and `GaussianStationaryMoments` carriers under standard Lean axioms:

1. **Orthogonal quadratic decomposition in expectation**:
   `Optimization.expected_quad_eq_filtered_add_trace_of_orthog`.
2. **Expected LQG cost and regret decompositions (moment-bundle & Gaussian-shock versions)**:
   `Optimization.lqgExpectedCost_eq_optimalCost_add_sum_bellmanGap`,
   `Optimization.lqgRegret_eq_sum_bellmanGap`,
   `Optimization.lqgRegret_eq_sum_quad_of_negGain`,
   `Optimization.lqgRegret_nonneg`,
   `Optimization.lqgOptimalCost_le_lqgExpectedCost`,
   `Optimization.lqgRegret_lqgOptimalPolicy_eq_zero`,
   `Optimization.lqgExpectedCost_lqgOptimalPolicy_eq_optimalCost`,
   their Gaussian-shock counterparts (`*_of_gaussian`), the unconditional extended-nonnegative lower
   bound `Optimization.lqgOptimalCost_le_lqgExpectedCostENNReal_of_gaussian`, and the
   state-feedback specializations `Optimization.lqgRegret_stateFeedback_eq_sum_quad` and
   `Optimization.lqgRegret_stateFeedback_eq_sum_quad_of_gaussian`.
3. **Non-degenerate `Fin 2` Gaussian witness**:
   `Optimization.exists_lqgRegret_pos_and_zero_fin_two`.

## Main declarations

- `Optimization.expected_quad_eq_filtered_add_trace_of_orthog`
- `Optimization.lqgExpectedCost_eq_optimalCost_add_sum_bellmanGap`
- `Optimization.lqgRegret_eq_sum_bellmanGap`
- `Optimization.lqgRegret_eq_sum_quad_of_negGain`
- `Optimization.lqgRegret_nonneg`
- `Optimization.lqgOptimalCost_le_lqgExpectedCost`
- `Optimization.lqgRegret_lqgOptimalPolicy_eq_zero`
- `Optimization.lqgExpectedCost_lqgOptimalPolicy_eq_optimalCost`
- `Optimization.lqgExpectedCost_eq_optimalCost_add_sum_bellmanGap_of_gaussian`
- `Optimization.lqgRegret_eq_sum_bellmanGap_of_gaussian`
- `Optimization.lqgRegret_eq_sum_quad_of_negGain_of_gaussian`
- `Optimization.lqgRegret_nonneg_of_gaussian`
- `Optimization.lqgOptimalCost_le_lqgExpectedCost_of_gaussian`
- `Optimization.lqgOptimalCost_le_lqgExpectedCostENNReal_of_gaussian`
- `Optimization.lqgRegret_lqgOptimalPolicy_eq_zero_of_gaussian`
- `Optimization.lqgExpectedCost_lqgOptimalPolicy_eq_optimalCost_of_gaussian`
- `Optimization.lqgRegret_stateFeedback_eq_sum_quad`
- `Optimization.lqgRegret_stateFeedback_eq_sum_quad_of_gaussian`
- `Optimization.exists_lqgRegret_pos_and_zero_fin_two`
-/

public section

open scoped Matrix
open MeasureTheory ProbabilityTheory WithLp

namespace Optimization

section PrivateHelpers

private lemma symm_dotProduct_mulVec_comm {m : Type*} [Fintype m] {M : Matrix m m ℝ}
    (hM : M.IsSymm) (u v : m → ℝ) : v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

private lemma integrable_finset_range_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (T : ℕ) (hf : ∀ t < T, Integrable (f t) μ) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range T, f t ω) μ := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)).add (hf T (Nat.lt_succ_self T))

private lemma integral_finset_range_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (T : ℕ) (hf : ∀ t < T, Integrable (f t) μ) :
    (∫ ω, ∑ t ∈ Finset.range T, f t ω ∂μ) = ∑ t ∈ Finset.range T, ∫ ω, f t ω ∂μ := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp only [Finset.sum_range_succ]
    have h1 := integrable_finset_range_sum μ f T fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)
    rw [integral_add h1 (hf T (Nat.lt_succ_self T)), ih fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)]

private lemma integrable_quadForm_of_memLp_er {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (M : Matrix ι ι ℝ) {f g : Ω → ι → ℝ}
    (hf : ∀ i, MemLp (fun ω ↦ f ω i) 2 μ) (hg : ∀ j, MemLp (fun ω ↦ g ω j) 2 μ) :
    Integrable (fun ω ↦ f ω ⬝ᵥ (M *ᵥ g ω)) μ := by
  rw [show (fun ω ↦ f ω ⬝ᵥ (M *ᵥ g ω)) = fun ω ↦ ∑ i : ι, f ω i * (M *ᵥ g ω) i from
    funext fun _ ↦ by simp [dotProduct]]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hf i).integrable_mul (memLp_mulVec M hg i)

end PrivateHelpers

/-! ### Section 1: Orthogonal quadratic decomposition in expectation -/

section OrthogonalQuadratic

/-- **Expected quadratic form under orthogonal error**: if $x = \hat{x} + \tilde{x}$, $M$ is
symmetric, $\mathbb{E}[\hat{x}^\top M \tilde{x}] = 0$, and
$\mathbb{E}[\tilde{x}^\top M \tilde{x}] = \mathrm{tr}(M \Xi)$, then
$\mathbb{E}[x^\top M x] = \mathbb{E}[\hat{x}^\top M \hat{x}] + \mathrm{tr}(M \Xi)$. -/
theorem expected_quad_eq_filtered_add_trace_of_orthog
    {m : Type*} [Fintype m] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {M Xi : Matrix m m ℝ} (hM : M.IsSymm) (x xhat err : Ω → m → ℝ)
    (hsplit : ∀ ω, x ω = xhat ω + err ω)
    (hxhat : Integrable (fun ω ↦ xhat ω ⬝ᵥ (M *ᵥ xhat ω)) μ)
    (hcross₁ : Integrable (fun ω ↦ xhat ω ⬝ᵥ (M *ᵥ err ω)) μ)
    (hcross₂ : Integrable (fun ω ↦ err ω ⬝ᵥ (M *ᵥ xhat ω)) μ)
    (herrInt : Integrable (fun ω ↦ err ω ⬝ᵥ (M *ᵥ err ω)) μ)
    (horthog : ∫ ω, xhat ω ⬝ᵥ (M *ᵥ err ω) ∂μ = 0)
    (herr : ∫ ω, err ω ⬝ᵥ (M *ᵥ err ω) ∂μ = (M * Xi).trace) :
    ∫ ω, x ω ⬝ᵥ (M *ᵥ x ω) ∂μ = (∫ ω, xhat ω ⬝ᵥ (M *ᵥ xhat ω) ∂μ) + (M * Xi).trace := by
  have hpt : ∀ ω, x ω ⬝ᵥ (M *ᵥ x ω) =
      (xhat ω ⬝ᵥ (M *ᵥ xhat ω) + xhat ω ⬝ᵥ (M *ᵥ err ω)) +
        (err ω ⬝ᵥ (M *ᵥ xhat ω) + err ω ⬝ᵥ (M *ᵥ err ω)) := by
    intro ω
    rw [hsplit ω, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  have hcross₂_eq : ∫ ω, err ω ⬝ᵥ (M *ᵥ xhat ω) ∂μ = 0 := by
    have hfn : (fun ω ↦ err ω ⬝ᵥ (M *ᵥ xhat ω)) = fun ω ↦ xhat ω ⬝ᵥ (M *ᵥ err ω) := by
      funext ω; exact symm_dotProduct_mulVec_comm hM (xhat ω) (err ω)
    rw [hfn, horthog]
  have h1 := integral_add (hxhat.add hcross₁) (hcross₂.add herrInt)
  have h2 := integral_add hxhat hcross₁
  have h3 := integral_add hcross₂ herrInt
  dsimp only [Pi.add_apply] at h1 h2 h3
  simp_rw [hpt]
  linarith

end OrthogonalQuadratic

/-! ### Section 2: Expected cost and regret decompositions -/

section ExpectedCostAndRegret

private lemma expected_filteredTrajectoryCost_eq {nx nu Ω : Type*} [Fintype nx] [Fintype nu]
    [MeasurableSpace Ω] (μ : Measure Ω) (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) {P SigmaNu Xi : Matrix nx nx ℝ} (hP : P.IsSymm)
    (T : ℕ) (x xhat ν : ℕ → Ω → nx → ℝ) (u : ℕ → Ω → nu → ℝ)
    (hdyn : ∀ t ω, xhat (t + 1) ω = A *ᵥ xhat t ω + B *ᵥ u t ω + ν t ω)
    (hmom : IsStationaryLQGMoments μ A B Q R P SigmaNu Xi T x xhat ν u) :
    ∫ ω, lqgTrajectoryCost Q P R T (fun t ↦ xhat t ω) (fun t ↦ u t ω) ∂μ =
      (SigmaNu * P).trace + (T : ℝ) * (SigmaNu * P).trace +
        ∑ t ∈ Finset.range T, ∫ ω, lqrBellmanGap A B Q R P (xhat t ω) (u t ω) ∂μ := by
  have hpt : ∀ ω, lqgTrajectoryCost Q P R T (fun t ↦ xhat t ω) (fun t ↦ u t ω) =
      (xhat 0 ω ⬝ᵥ (P *ᵥ xhat 0 ω) +
        ∑ t ∈ Finset.range T, lqrBellmanGap A B Q R P (xhat t ω) (u t ω)) +
        ∑ t ∈ Finset.range T,
          (2 * ((A *ᵥ xhat t ω + B *ᵥ u t ω) ⬝ᵥ (P *ᵥ ν t ω)) + ν t ω ⬝ᵥ (P *ᵥ ν t ω)) :=
    fun ω ↦ lqgTrajectoryCost_kalmanFilteredState_eq A B Q R hP T
      (fun t ↦ xhat t ω) (fun t ↦ u t ω) (fun t ↦ ν t ω) (fun t ↦ hdyn t ω)
  have hint_gap := integrable_finset_range_sum μ _ T hmom.integrable_bellmanGap
  have hint_innov := integrable_finset_range_sum μ _ T fun t ht ↦
    ((hmom.integrable_crossInnov t ht).const_mul 2).add (hmom.integrable_quadInnov t ht)
  have h1 := integral_add (hmom.integrable_filteredInit.add hint_gap) hint_innov
  have h2 := integral_add hmom.integrable_filteredInit hint_gap
  have h3 := integral_finset_range_sum μ _ T hmom.integrable_bellmanGap
  have h4 := integral_finset_range_sum μ _ T fun t ht ↦
    ((hmom.integrable_crossInnov t ht).const_mul 2).add (hmom.integrable_quadInnov t ht)
  dsimp only [Pi.add_apply] at h1 h2 h4
  have hinnov_sum : (∑ t ∈ Finset.range T, ∫ ω,
      (2 * ((A *ᵥ xhat t ω + B *ᵥ u t ω) ⬝ᵥ (P *ᵥ ν t ω)) + ν t ω ⬝ᵥ (P *ᵥ ν t ω)) ∂μ) =
      (T : ℝ) * (SigmaNu * P).trace := by
    have hterm : ∀ t ∈ Finset.range T, ∫ ω,
        (2 * ((A *ᵥ xhat t ω + B *ᵥ u t ω) ⬝ᵥ (P *ᵥ ν t ω)) + ν t ω ⬝ᵥ (P *ᵥ ν t ω)) ∂μ =
        (SigmaNu * P).trace := by
      intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [integral_add ((hmom.integrable_crossInnov t ht').const_mul 2)
        (hmom.integrable_quadInnov t ht'), integral_const_mul,
        hmom.crossInnov_orthog t ht', hmom.quadInnov_cov t ht']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [hpt]
  rw [h1, h2, hmom.init_filtered_cov, h3, h4, hinnov_sum]
  ring

private lemma expected_trajectoryCost_eq_filtered_add_traces {nx nu Ω : Type*}
    [Fintype nx] [Fintype nu] [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ)
    (P SigmaNu Xi : Matrix nx nx ℝ) (T : ℕ)
    (x xhat ν : ℕ → Ω → nx → ℝ) (u : ℕ → Ω → nu → ℝ)
    (hmom : IsStationaryLQGMoments μ A B Q R P SigmaNu Xi T x xhat ν u) :
    (∫ ω, lqgTrajectoryCost Q P R T (fun t ↦ x t ω) (fun t ↦ u t ω) ∂μ) =
      (∫ ω, lqgTrajectoryCost Q P R T (fun t ↦ xhat t ω) (fun t ↦ u t ω) ∂μ) +
        (T : ℝ) * (Q * Xi).trace + (P * Xi).trace := by
  have hint_ctrl : ∀ t < T, Integrable (fun ω ↦ u t ω ⬝ᵥ (R *ᵥ u t ω)) μ := by
    intro t ht
    have heq : (fun ω ↦ u t ω ⬝ᵥ (R *ᵥ u t ω)) =
        (fun ω ↦ x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) -
          fun ω ↦ x t ω ⬝ᵥ (Q *ᵥ x t ω) := by
      funext ω; dsimp only [Pi.sub_apply]; ring
    rw [heq]
    exact (hmom.integrable_stageCost t ht).sub (hmom.integrable_stateStage t ht)
  have hint_fstage : ∀ t < T,
      Integrable (fun ω ↦ xhat t ω ⬝ᵥ (Q *ᵥ xhat t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) μ := fun t ht ↦
    (hmom.integrable_filteredStage t ht).add (hint_ctrl t ht)
  have h_lhs : (∫ ω, lqgTrajectoryCost Q P R T (fun t ↦ x t ω) (fun t ↦ u t ω) ∂μ) =
      (∑ t ∈ Finset.range T, ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) ∂μ) +
        ∫ ω, x T ω ⬝ᵥ (P *ᵥ x T ω) ∂μ := by
    simp only [lqgTrajectoryCost_apply]
    rw [integral_add (integrable_finset_range_sum μ _ T hmom.integrable_stageCost)
      hmom.integrable_terminalCost,
      integral_finset_range_sum μ _ T hmom.integrable_stageCost]
  have h_rhs :
      (∫ ω, lqgTrajectoryCost Q P R T (fun t ↦ xhat t ω) (fun t ↦ u t ω) ∂μ) =
      (∑ t ∈ Finset.range T, ∫ ω, (xhat t ω ⬝ᵥ (Q *ᵥ xhat t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) ∂μ) +
        ∫ ω, xhat T ω ⬝ᵥ (P *ᵥ xhat T ω) ∂μ := by
    simp only [lqgTrajectoryCost_apply]
    rw [integral_add (integrable_finset_range_sum μ _ T hint_fstage)
      hmom.integrable_filteredTerminal,
      integral_finset_range_sum μ _ T hint_fstage]
  have h_sum_eq :
      (∑ t ∈ Finset.range T, ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) ∂μ) =
      (∑ t ∈ Finset.range T, ∫ ω, (xhat t ω ⬝ᵥ (Q *ᵥ xhat t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) ∂μ) +
        (T : ℝ) * (Q * Xi).trace := by
    have hterm : ∀ t ∈ Finset.range T,
        (∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) ∂μ) =
        (∫ ω, (xhat t ω ⬝ᵥ (Q *ᵥ xhat t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) ∂μ) + (Q * Xi).trace := by
      intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [integral_add (hmom.integrable_stateStage t ht') (hint_ctrl t ht'),
        integral_add (hmom.integrable_filteredStage t ht') (hint_ctrl t ht'),
        hmom.stage_orthog t ht']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [h_lhs, h_rhs, h_sum_eq, hmom.terminal_orthog]
  ring

/-- **Expected LQG cost decomposition**: under stationary Kalman filter second-moment and
orthogonality conditions, the expected finite-horizon LQG cost of any randomized causal policy `π`
equals `lqgOptimalCost S P SigmaNu Q Xi T` plus the sum of expected one-step Bellman suboptimality
gaps along the Kalman filtered trajectory. -/
theorem lqgExpectedCost_eq_optimalCost_add_sum_bellmanGap
    {nx nu ny Ω Ωaux : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny]
    [DecidableEq ny] [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nu nu ℝ) {P S SigmaNu Xi : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hP : P.IsSymm) (hS : S.IsSymm) (hSigmaV : SigmaV.IsSymm)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hSigmaNu : SigmaNu = kalmanInnovStateCov C SigmaV S)
    (hXi : Xi = Matrix.kalmanCovUpdate C S SigmaV) (T : ℕ)
    (π : RandCausalPolicy nu ny Ωaux) (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hmom : IsStationaryLQGClosedLoopMoments μ A B C Q R P S SigmaNu Xi SigmaV T π aux x₀ w v) :
    lqgExpectedCost μ A B C Q P R T π aux x₀ w v =
      lqgOptimalCost S P SigmaNu Q Xi T +
        ∑ t ∈ Finset.range T, ∫ ω, lqrBellmanGap A B Q R P
          (kalmanFilteredState A B C (Matrix.kalmanGain C S SigmaV)
            (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
            (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) t)
          (lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t) ∂μ := by
  have htrace : (SigmaNu * P).trace + (P * Xi).trace = (S * P).trace := by
    have hcov : SigmaNu + Xi = S := by
      rw [hSigmaNu, hXi]
      exact kalmanInnovStateCov_add_kalmanCovUpdate C hS hSigmaV hunit
    rw [Matrix.trace_mul_comm P Xi, ← Matrix.trace_add, ← Matrix.add_mul, hcov]
  rw [lqgExpectedCost_apply, lqgOptimalCost_apply,
    expected_trajectoryCost_eq_filtered_add_traces μ A B Q R P SigmaNu Xi T _ _ _ _ hmom,
    expected_filteredTrajectoryCost_eq μ A B Q R hP T _ _ _ _
      (fun t ω ↦ kalmanFilteredState_succ_eq_add_innov A B C _ _ _ t) hmom]
  linarith [htrace]

/-- **LQG regret as cumulative expected Bellman gap**. -/
theorem lqgRegret_eq_sum_bellmanGap
    {nx nu ny Ω Ωaux : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny]
    [DecidableEq ny] [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nu nu ℝ) {P S SigmaNu Xi : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hP : P.IsSymm) (hS : S.IsSymm) (hSigmaV : SigmaV.IsSymm)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hSigmaNu : SigmaNu = kalmanInnovStateCov C SigmaV S)
    (hXi : Xi = Matrix.kalmanCovUpdate C S SigmaV) (T : ℕ)
    (π : RandCausalPolicy nu ny Ωaux) (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hmom : IsStationaryLQGClosedLoopMoments μ A B C Q R P S SigmaNu Xi SigmaV T π aux x₀ w v) :
    lqgRegret μ A B C Q R P S SigmaNu Xi T π aux x₀ w v =
      ∑ t ∈ Finset.range T, ∫ ω, lqrBellmanGap A B Q R P
        (kalmanFilteredState A B C (Matrix.kalmanGain C S SigmaV)
          (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
          (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) t)
        (lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t) ∂μ := by
  rw [lqgRegret_apply, lqgExpectedCost_eq_optimalCost_add_sum_bellmanGap μ A B C Q R hP hS
    hSigmaV hunit hSigmaNu hXi T π aux x₀ w v hmom, add_sub_cancel_left]

/-- **Quadratic LQG regret decomposition**: along a positive semidefinite DARE solution `P`
(`R.PosDef`), `lqgRegret` equals the cumulative expected quadratic form in $u_t - K \hat{x}_t$
weighted by $R + B^\top P B$, where $K = -K^\star(A, B, R, P)$. -/
theorem lqgRegret_eq_sum_quad_of_negGain
    {nx nu ny Ω Ωaux : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu]
    [Fintype ny] [DecidableEq ny] [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    {R : Matrix nu nu ℝ} {P S SigmaNu Xi : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hdare : Matrix.riccatiStep A B Q R P = P)
    (hS : S.IsSymm) (hSigmaV : SigmaV.IsSymm)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hSigmaNu : SigmaNu = kalmanInnovStateCov C SigmaV S)
    (hXi : Xi = Matrix.kalmanCovUpdate C S SigmaV) (T : ℕ)
    (π : RandCausalPolicy nu ny Ωaux) (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hmom : IsStationaryLQGClosedLoopMoments μ A B C Q R P S SigmaNu Xi SigmaV T π aux x₀ w v) :
    let K := -(Matrix.lqrGain A B R P)
    lqgRegret μ A B C Q R P S SigmaNu Xi T π aux x₀ w v =
      ∑ t ∈ Finset.range T, ∫ ω,
        (lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t -
          K *ᵥ kalmanFilteredState A B C (Matrix.kalmanGain C S SigmaV)
            (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
            (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
            t) ⬝ᵥ
        (Matrix.lqrControlHessian B R P *ᵥ
          (lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t -
            K *ᵥ kalmanFilteredState A B C (Matrix.kalmanGain C S SigmaV)
              (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
              (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
              t))
        ∂μ := by
  dsimp only
  rw [lqgRegret_eq_sum_bellmanGap μ A B C Q R (Matrix.isHermitian_iff_isSymm.mp hP.1)
    hS hSigmaV hunit hSigmaNu hXi T π aux x₀ w v hmom]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1; funext ω
  exact lqrBellmanGap_eq_quad_of_negGain A B Q hR hP hdare _ _

/-- **Nonnegativity of LQG regret** along a positive semidefinite DARE solution (`R.PosDef`). -/
theorem lqgRegret_nonneg
    {nx nu ny Ω Ωaux : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu]
    [Fintype ny] [DecidableEq ny] [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    {R : Matrix nu nu ℝ} {P S SigmaNu Xi : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hdare : Matrix.riccatiStep A B Q R P = P)
    (hS : S.IsSymm) (hSigmaV : SigmaV.IsSymm)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hSigmaNu : SigmaNu = kalmanInnovStateCov C SigmaV S)
    (hXi : Xi = Matrix.kalmanCovUpdate C S SigmaV) (T : ℕ)
    (π : RandCausalPolicy nu ny Ωaux) (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hmom : IsStationaryLQGClosedLoopMoments μ A B C Q R P S SigmaNu Xi SigmaV T π aux x₀ w v) :
    0 ≤ lqgRegret μ A B C Q R P S SigmaNu Xi T π aux x₀ w v := by
  rw [lqgRegret_eq_sum_bellmanGap μ A B C Q R (Matrix.isHermitian_iff_isSymm.mp hP.1)
    hS hSigmaV hunit hSigmaNu hXi T π aux x₀ w v hmom]
  refine Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦ ?_
  exact lqrBellmanGap_nonneg_of_dare A B Q hR hP hdare _ _

/-- **Lower bound on expected LQG cost**: `lqgOptimalCost S P SigmaNu Q Xi T` lower-bounds
`lqgExpectedCost μ A B C Q P R T π aux x₀ w v` for every causal policy `π` under stationary
second moments. -/
theorem lqgOptimalCost_le_lqgExpectedCost
    {nx nu ny Ω Ωaux : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu]
    [Fintype ny] [DecidableEq ny] [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    {R : Matrix nu nu ℝ} {P S SigmaNu Xi : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hdare : Matrix.riccatiStep A B Q R P = P)
    (hS : S.IsSymm) (hSigmaV : SigmaV.IsSymm)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hSigmaNu : SigmaNu = kalmanInnovStateCov C SigmaV S)
    (hXi : Xi = Matrix.kalmanCovUpdate C S SigmaV) (T : ℕ)
    (π : RandCausalPolicy nu ny Ωaux) (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ)
    (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hmom : IsStationaryLQGClosedLoopMoments μ A B C Q R P S SigmaNu Xi SigmaV T π aux x₀ w v) :
    lqgOptimalCost S P SigmaNu Q Xi T ≤ lqgExpectedCost μ A B C Q P R T π aux x₀ w v := by
  have hreg := lqgRegret_nonneg μ A B C Q hR hP hdare hS hSigmaV hunit hSigmaNu hXi
    T π aux x₀ w v hmom
  rw [lqgRegret_apply] at hreg
  linarith

/-- **Zero regret of `lqgOptimalPolicy`** along a positive semidefinite DARE solution `P`
under stationary second moments. -/
theorem lqgRegret_lqgOptimalPolicy_eq_zero
    {nx nu ny Ω Ωaux : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu]
    [Fintype ny] [DecidableEq ny] [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    {R : Matrix nu nu ℝ} {P S SigmaNu Xi : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hdare : Matrix.riccatiStep A B Q R P = P)
    (hS : S.IsSymm) (hSigmaV : SigmaV.IsSymm)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hSigmaNu : SigmaNu = kalmanInnovStateCov C SigmaV S)
    (hXi : Xi = Matrix.kalmanCovUpdate C S SigmaV) (T : ℕ)
    (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hmom : IsStationaryLQGClosedLoopMoments μ A B C Q R P S SigmaNu Xi SigmaV T
      (lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) R P) aux x₀ w v) :
    lqgRegret μ A B C Q R P S SigmaNu Xi T
      (lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) R P) aux x₀ w v = 0 := by
  rw [lqgRegret_eq_sum_bellmanGap μ A B C Q R (Matrix.isHermitian_iff_isSymm.mp hP.1)
    hS hSigmaV hunit hSigmaNu hXi T _ aux x₀ w v hmom]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hzero : (fun ω ↦ lqrBellmanGap A B Q R P
      (kalmanFilteredState A B C (Matrix.kalmanGain C S SigmaV)
        (fun s ↦ lqgOutput A B C (lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) R P)
          (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
        (fun s ↦ lqgControl A B C (lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) R P)
          (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) t)
      (lqgControl A B C (lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) R P)
        (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t)) = 0 := by
    funext ω
    exact lqrBellmanGap_lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) Q
      hR hP hdare (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t
  rw [hzero]
  exact integral_zero Ω ℝ

/-- **Attainment of `lqgOptimalCost` by `lqgOptimalPolicy`** under stationary second moments. -/
theorem lqgExpectedCost_lqgOptimalPolicy_eq_optimalCost
    {nx nu ny Ω Ωaux : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu]
    [Fintype ny] [DecidableEq ny] [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    {R : Matrix nu nu ℝ} {P S SigmaNu Xi : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hdare : Matrix.riccatiStep A B Q R P = P)
    (hS : S.IsSymm) (hSigmaV : SigmaV.IsSymm)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hSigmaNu : SigmaNu = kalmanInnovStateCov C SigmaV S)
    (hXi : Xi = Matrix.kalmanCovUpdate C S SigmaV) (T : ℕ)
    (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hmom : IsStationaryLQGClosedLoopMoments μ A B C Q R P S SigmaNu Xi SigmaV T
      (lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) R P) aux x₀ w v) :
    lqgExpectedCost μ A B C Q P R T
        (lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) R P) aux x₀ w v =
      lqgOptimalCost S P SigmaNu Q Xi T := by
  have hreg := lqgRegret_lqgOptimalPolicy_eq_zero μ A B C Q hR hP hdare hS hSigmaV hunit
    hSigmaNu hXi T aux x₀ w v hmom
  rw [lqgRegret_apply] at hreg
  linarith

end ExpectedCostAndRegret

section GaussianShockRegret

variable {nx nu ny Ω Ωaux : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny]
  [DecidableEq ny] [MeasurableSpace Ω] [MeasurableSpace Ωaux]

/-- **Expected LQG cost decomposition from Gaussian shocks**: derives all stationary second
moments directly from `IsGaussianLQGShocks`, the stationary filter DARE, and finite
`lqgExpectedCostENNReal`. -/
theorem lqgExpectedCost_eq_optimalCost_add_sum_bellmanGap_of_gaussian
    (μ : Measure Ω) (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) {P S SigmaW : Matrix nx nx ℝ}
    {SigmaV : Matrix ny ny ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    (T : ℕ) (π : RandCausalPolicy nu ny Ωaux)
    (hπ : ∀ t, Measurable (Function.uncurry (π t)))
    (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v)
    (hfin : lqgExpectedCostENNReal μ A B C Q P R T π aux x₀ w v ≠ ⊤) :
    lqgExpectedCost μ A B C Q P R T π aux x₀ w v =
      lqgOptimalCost S P (kalmanInnovStateCov C SigmaV S) Q
        (Matrix.kalmanCovUpdate C S SigmaV) T +
        ∑ t ∈ Finset.range T, ∫ ω, lqrBellmanGap A B Q R P
          (kalmanFilteredState A B C (Matrix.kalmanGain C S SigmaV)
            (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
            (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) t)
          (lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t) ∂μ :=
  lqgExpectedCost_eq_optimalCost_add_sum_bellmanGap μ A B C Q R
    (Matrix.isHermitian_iff_isSymm.mp hP.1) (Matrix.isHermitian_iff_isSymm.mp hS.1)
    (Matrix.isHermitian_iff_isSymm.mp hSigmaV.1) hunit rfl rfl T π aux x₀ w v
    (isStationaryLQGClosedLoopMoments_of_gaussian μ A B C Q R hQ hR hP hS hSigmaW hSigmaV
      hunit hS_dare T π hπ aux x₀ w v hshocks hfin)

/-- **Cumulative expected Bellman-gap regret decomposition from Gaussian shocks**. -/
theorem lqgRegret_eq_sum_bellmanGap_of_gaussian
    (μ : Measure Ω) (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) {P S SigmaW : Matrix nx nx ℝ}
    {SigmaV : Matrix ny ny ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    (T : ℕ) (π : RandCausalPolicy nu ny Ωaux)
    (hπ : ∀ t, Measurable (Function.uncurry (π t)))
    (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v)
    (hfin : lqgExpectedCostENNReal μ A B C Q P R T π aux x₀ w v ≠ ⊤) :
    lqgRegret μ A B C Q R P S (kalmanInnovStateCov C SigmaV S)
        (Matrix.kalmanCovUpdate C S SigmaV) T π aux x₀ w v =
      ∑ t ∈ Finset.range T, ∫ ω, lqrBellmanGap A B Q R P
        (kalmanFilteredState A B C (Matrix.kalmanGain C S SigmaV)
          (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
          (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) t)
        (lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t) ∂μ :=
  lqgRegret_eq_sum_bellmanGap μ A B C Q R
    (Matrix.isHermitian_iff_isSymm.mp hP.1) (Matrix.isHermitian_iff_isSymm.mp hS.1)
    (Matrix.isHermitian_iff_isSymm.mp hSigmaV.1) hunit rfl rfl T π aux x₀ w v
    (isStationaryLQGClosedLoopMoments_of_gaussian μ A B C Q R hQ hR hP hS hSigmaW hSigmaV
      hunit hS_dare T π hπ aux x₀ w v hshocks hfin)

/-- **Quadratic LQG regret decomposition from Gaussian shocks**: derives the quadratic form
regret identity directly from `IsGaussianLQGShocks`, control/filter DAREs, measurability of `π`,
and finite `lqgExpectedCostENNReal`. -/
theorem lqgRegret_eq_sum_quad_of_negGain_of_gaussian
    [DecidableEq nu] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    {R : Matrix nu nu ℝ} {P S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P)
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    (T : ℕ) (π : RandCausalPolicy nu ny Ωaux)
    (hπ : ∀ t, Measurable (Function.uncurry (π t)))
    (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v)
    (hfin : lqgExpectedCostENNReal μ A B C Q P R T π aux x₀ w v ≠ ⊤) :
    let K := -(Matrix.lqrGain A B R P)
    lqgRegret μ A B C Q R P S (kalmanInnovStateCov C SigmaV S)
        (Matrix.kalmanCovUpdate C S SigmaV) T π aux x₀ w v =
      ∑ t ∈ Finset.range T, ∫ ω,
        (lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t -
          K *ᵥ kalmanFilteredState A B C (Matrix.kalmanGain C S SigmaV)
            (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
            (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
            t) ⬝ᵥ
        (Matrix.lqrControlHessian B R P *ᵥ
          (lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t -
            K *ᵥ kalmanFilteredState A B C (Matrix.kalmanGain C S SigmaV)
              (fun s ↦ lqgOutput A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
              (fun s ↦ lqgControl A B C π (aux ω) (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
              t))
        ∂μ :=
  lqgRegret_eq_sum_quad_of_negGain μ A B C Q hR hP hdare
    (Matrix.isHermitian_iff_isSymm.mp hS.1) (Matrix.isHermitian_iff_isSymm.mp hSigmaV.1)
    hunit rfl rfl T π aux x₀ w v
    (isStationaryLQGClosedLoopMoments_of_gaussian μ A B C Q R hQ hR hP hS hSigmaW hSigmaV
      hunit hS_dare T π hπ aux x₀ w v hshocks hfin)

/-- **Nonnegativity of LQG regret from Gaussian shocks**. -/
theorem lqgRegret_nonneg_of_gaussian
    [DecidableEq nu] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    {R : Matrix nu nu ℝ} {P S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P)
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    (T : ℕ) (π : RandCausalPolicy nu ny Ωaux)
    (hπ : ∀ t, Measurable (Function.uncurry (π t)))
    (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v)
    (hfin : lqgExpectedCostENNReal μ A B C Q P R T π aux x₀ w v ≠ ⊤) :
    0 ≤ lqgRegret μ A B C Q R P S (kalmanInnovStateCov C SigmaV S)
      (Matrix.kalmanCovUpdate C S SigmaV) T π aux x₀ w v :=
  lqgRegret_nonneg μ A B C Q hR hP hdare
    (Matrix.isHermitian_iff_isSymm.mp hS.1) (Matrix.isHermitian_iff_isSymm.mp hSigmaV.1)
    hunit rfl rfl T π aux x₀ w v
    (isStationaryLQGClosedLoopMoments_of_gaussian μ A B C Q R hQ hR hP hS hSigmaW hSigmaV
      hunit hS_dare T π hπ aux x₀ w v hshocks hfin)

/-- **Real-valued lower bound on expected LQG cost from Gaussian shocks** (for finite-cost
policies). -/
theorem lqgOptimalCost_le_lqgExpectedCost_of_gaussian
    [DecidableEq nu] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    {R : Matrix nu nu ℝ} {P S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P)
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    (T : ℕ) (π : RandCausalPolicy nu ny Ωaux)
    (hπ : ∀ t, Measurable (Function.uncurry (π t)))
    (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v)
    (hfin : lqgExpectedCostENNReal μ A B C Q P R T π aux x₀ w v ≠ ⊤) :
    lqgOptimalCost S P (kalmanInnovStateCov C SigmaV S) Q (Matrix.kalmanCovUpdate C S SigmaV) T ≤
      lqgExpectedCost μ A B C Q P R T π aux x₀ w v :=
  lqgOptimalCost_le_lqgExpectedCost μ A B C Q hR hP hdare
    (Matrix.isHermitian_iff_isSymm.mp hS.1) (Matrix.isHermitian_iff_isSymm.mp hSigmaV.1)
    hunit rfl rfl T π aux x₀ w v
    (isStationaryLQGClosedLoopMoments_of_gaussian μ A B C Q R hQ hR hP hS hSigmaW hSigmaV
      hunit hS_dare T π hπ aux x₀ w v hshocks hfin)

/-- **Unconditional `ENNReal` lower bound on expected LQG cost** for every measurable randomized
causal policy `π` driven by Gaussian LQG shocks (without any a priori integrability or moment
hypothesis). -/
theorem lqgOptimalCost_le_lqgExpectedCostENNReal_of_gaussian
    [DecidableEq nu] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    {R : Matrix nu nu ℝ} {P S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P)
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    (T : ℕ) (π : RandCausalPolicy nu ny Ωaux)
    (hπ : ∀ t, Measurable (Function.uncurry (π t)))
    (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) :
    ENNReal.ofReal (lqgOptimalCost S P (kalmanInnovStateCov C SigmaV S) Q
        (Matrix.kalmanCovUpdate C S SigmaV) T) ≤
      lqgExpectedCostENNReal μ A B C Q P R T π aux x₀ w v := by
  by_cases hfin : lqgExpectedCostENNReal μ A B C Q P R T π aux x₀ w v = ⊤
  · rw [hfin]; exact le_top
  · have hint := integrable_lqgTrajectoryCost_of_lqgExpectedCostENNReal_ne_top A B C T hπ
      hshocks.measurable_aux hshocks.measurable_x₀ hshocks.measurable_w hshocks.measurable_v
      hQ.posSemidef hP hR.posSemidef hfin
    rw [lqgExpectedCostENNReal_eq_ofReal A B C T π aux x₀ w v hQ.posSemidef hP hR.posSemidef hint]
    exact ENNReal.ofReal_le_ofReal (lqgOptimalCost_le_lqgExpectedCost_of_gaussian μ A B C Q hQ hR
      hP hdare hS hSigmaW hSigmaV hunit hS_dare T π hπ aux x₀ w v hshocks hfin)

/-- **Unconditional zero regret of `lqgOptimalPolicy`** from Gaussian LQG shocks (deriving both
finiteness and stationary second moments automatically). -/
theorem lqgRegret_lqgOptimalPolicy_eq_zero_of_gaussian
    [DecidableEq nu] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    {R : Matrix nu nu ℝ} {P S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P)
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    (T : ℕ) (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) :
    lqgRegret μ A B C Q R P S (kalmanInnovStateCov C SigmaV S)
      (Matrix.kalmanCovUpdate C S SigmaV) T
      (lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) R P) aux x₀ w v = 0 := by
  have hfin := lqgExpectedCostENNReal_lqgOptimalPolicy_ne_top A B C (Matrix.kalmanGain C S SigmaV)
    P hQ.posSemidef hP hR.posSemidef hS hSigmaW hSigmaV T hshocks
  have hmom := isStationaryLQGClosedLoopMoments_of_gaussian μ A B C Q R hQ hR hP hS hSigmaW
    hSigmaV hunit hS_dare T (lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) R P)
    (fun t ↦ measurable_lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) R P t)
    aux x₀ w v hshocks hfin
  exact lqgRegret_lqgOptimalPolicy_eq_zero μ A B C Q hR hP hdare
    (Matrix.isHermitian_iff_isSymm.mp hS.1) (Matrix.isHermitian_iff_isSymm.mp hSigmaV.1)
    hunit rfl rfl T aux x₀ w v hmom

/-- **Unconditional optimality attainment** $V_T^{\pi^\star}(\theta) = V_T^\star(\theta)$ from
Gaussian LQG shocks. -/
theorem lqgExpectedCost_lqgOptimalPolicy_eq_optimalCost_of_gaussian
    [DecidableEq nu] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (C : Matrix ny nx ℝ) (Q : Matrix nx nx ℝ)
    {R : Matrix nu nu ℝ} {P S SigmaW : Matrix nx nx ℝ} {SigmaV : Matrix ny ny ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P)
    (hS : S.PosSemidef) (hSigmaW : SigmaW.PosSemidef) (hSigmaV : SigmaV.PosSemidef)
    (hunit : IsUnit (Matrix.kalmanInnovationCov C S SigmaV))
    (hS_dare : Matrix.kalmanCovStep A C SigmaW SigmaV S = S)
    (T : ℕ) (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → ny → ℝ)
    (hshocks : IsGaussianLQGShocks μ S SigmaW SigmaV aux x₀ w v) :
    lqgExpectedCost μ A B C Q P R T
        (lqgOptimalPolicy A B C (Matrix.kalmanGain C S SigmaV) R P) aux x₀ w v =
      lqgOptimalCost S P (kalmanInnovStateCov C SigmaV S) Q
        (Matrix.kalmanCovUpdate C S SigmaV) T := by
  have hreg := lqgRegret_lqgOptimalPolicy_eq_zero_of_gaussian μ A B C Q hQ hR hP hdare
    hS hSigmaW hSigmaV hunit hS_dare T aux x₀ w v hshocks
  rw [lqgRegret_apply] at hreg
  linarith

end GaussianShockRegret

/-! ### Section 3: Full-state observation specialization -/

section StateFeedbackRegret

/-- **State-feedback quadratic regret specialization**: when $n_y = n_x$, $C = I$,
$\Sigma_v = 0$, $S = \Sigma_\nu = \Sigma_w > 0$, $\Xi = 0$, and $v \equiv 0$, LQG regret reduces
to the cumulative expected quadratic form in $u_t - K x_t$. -/
theorem lqgRegret_stateFeedback_eq_sum_quad
    {nx nu Ω Ωaux : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (Q : Matrix nx nx ℝ) {R : Matrix nu nu ℝ}
    {P SigmaW : Matrix nx nx ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hdare : Matrix.riccatiStep A B Q R P = P)
    (hSigmaW : SigmaW.PosDef)
    (T : ℕ) (π : RandCausalPolicy nu nx Ωaux) (aux : Ω → Ωaux)
    (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ)
    (hmom : IsStationaryLQGMoments μ A B Q R P SigmaW 0 T
      (fun t ω ↦ lqgState A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω) 0 t)
      (fun t ω ↦ lqgState A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω) 0 t)
      w
      (fun t ω ↦ lqgControl A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω) 0 t)) :
    let K := -(Matrix.lqrGain A B R P)
    lqgRegret μ A B (1 : Matrix nx nx ℝ) Q R P SigmaW SigmaW 0 T π aux x₀ w 0 =
      ∑ t ∈ Finset.range T, ∫ ω,
        (lqgControl A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω) 0 t -
          K *ᵥ lqgState A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω) 0 t) ⬝ᵥ
        (Matrix.lqrControlHessian B R P *ᵥ
          (lqgControl A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω) 0 t -
            K *ᵥ lqgState A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω) 0 t)) ∂μ := by
  have hunit : IsUnit (Matrix.kalmanInnovationCov (1 : Matrix nx nx ℝ) SigmaW 0) := by
    rw [kalmanInnovationCov_one_zero]
    exact hSigmaW.isUnit
  have hxhat : (fun t ω ↦ kalmanFilteredState A B (1 : Matrix nx nx ℝ)
      (Matrix.kalmanGain 1 SigmaW 0)
      (fun s ↦ lqgOutput A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω)
        (fun r ↦ (0 : ℕ → Ω → nx → ℝ) r ω) s)
      (fun s ↦ lqgControl A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω)
        (fun r ↦ (0 : ℕ → Ω → nx → ℝ) r ω) s) t) =
      fun t ω ↦ lqgState A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω) 0 t := by
    funext t ω
    rw [kalmanGain_one_zero hSigmaW]
    exact kalmanFilteredState_lqg_one_one A B π (aux ω) (x₀ ω) (fun r ↦ w r ω) t
  have hν : (fun t ω ↦ kalmanInnovationNoise A B (1 : Matrix nx nx ℝ)
      (Matrix.kalmanGain 1 SigmaW 0)
      (fun s ↦ lqgOutput A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω)
        (fun r ↦ (0 : ℕ → Ω → nx → ℝ) r ω) s)
      (fun s ↦ lqgControl A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω)
        (fun r ↦ (0 : ℕ → Ω → nx → ℝ) r ω) s) t) = w := by
    funext t ω
    rw [kalmanGain_one_zero hSigmaW]
    exact kalmanInnovationNoise_lqg_one_one A B π (aux ω) (x₀ ω) (fun r ↦ w r ω) t
  have hmom' : IsStationaryLQGClosedLoopMoments μ A B (1 : Matrix nx nx ℝ) Q R P SigmaW
      SigmaW 0 0 T π aux x₀ w 0 := by
    rw [isStationaryLQGClosedLoopMoments_def, hxhat, hν]
    exact hmom
  have hmain := lqgRegret_eq_sum_quad_of_negGain μ A B (1 : Matrix nx nx ℝ) Q
    (SigmaV := (0 : Matrix nx nx ℝ)) hR hP hdare
    (Matrix.isHermitian_iff_isSymm.mp hSigmaW.1) Matrix.isSymm_zero hunit
    (kalmanInnovStateCov_one_zero hSigmaW).symm
    (kalmanCovUpdate_one_zero hSigmaW).symm
    T π aux x₀ w (v := (0 : ℕ → Ω → nx → ℝ)) hmom'
  dsimp only at hmain ⊢
  rw [hmain]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1; funext ω
  rw [congrFun (congrFun hxhat t) ω]
  rfl

/-- **Gaussian-shock state-feedback quadratic regret specialization**: derives the state-feedback
quadratic regret formula directly from `IsGaussianLQGShocks` without any moment assumption. -/
theorem lqgRegret_stateFeedback_eq_sum_quad_of_gaussian
    {nx nu Ω Ωaux : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [DecidableEq nu]
    [MeasurableSpace Ω] [MeasurableSpace Ωaux] (μ : Measure Ω)
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (Q : Matrix nx nx ℝ) {R : Matrix nu nu ℝ}
    {P SigmaW : Matrix nx nx ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P)
    (hSigmaW : SigmaW.PosDef)
    (T : ℕ) (π : RandCausalPolicy nu nx Ωaux)
    (hπ : ∀ t, Measurable (Function.uncurry (π t)))
    (aux : Ω → Ωaux) (x₀ : Ω → nx → ℝ) (w : ℕ → Ω → nx → ℝ)
    (hshocks : IsGaussianLQGShocks μ SigmaW SigmaW (0 : Matrix nx nx ℝ) aux x₀ w
      (0 : ℕ → Ω → nx → ℝ))
    (hfin : lqgExpectedCostENNReal μ A B 1 Q P R T π aux x₀ w 0 ≠ ⊤) :
    let K := -(Matrix.lqrGain A B R P)
    lqgRegret μ A B (1 : Matrix nx nx ℝ) Q R P SigmaW SigmaW 0 T π aux x₀ w 0 =
      ∑ t ∈ Finset.range T, ∫ ω,
        (lqgControl A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω) 0 t -
          K *ᵥ lqgState A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω) 0 t) ⬝ᵥ
        (Matrix.lqrControlHessian B R P *ᵥ
          (lqgControl A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω) 0 t -
            K *ᵥ lqgState A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω) 0 t)) ∂μ := by
  have hunit : IsUnit (Matrix.kalmanInnovationCov (1 : Matrix nx nx ℝ) SigmaW 0) := by
    rw [kalmanInnovationCov_one_zero]
    exact hSigmaW.isUnit
  have hS_dare : Matrix.kalmanCovStep A 1 SigmaW 0 SigmaW = SigmaW :=
    kalmanCovStep_one_zero A hSigmaW
  have hmom := isStationaryLQGClosedLoopMoments_of_gaussian μ A B 1 Q R hQ hR hP
    hSigmaW.posSemidef hSigmaW.posSemidef Matrix.PosSemidef.zero hunit hS_dare T π hπ
    aux x₀ w 0 hshocks hfin
  rw [kalmanInnovStateCov_one_zero hSigmaW, kalmanCovUpdate_one_zero hSigmaW] at hmom
  have hmain := lqgRegret_eq_sum_quad_of_negGain μ A B (1 : Matrix nx nx ℝ) Q
    (SigmaV := (0 : Matrix nx nx ℝ)) hR hP hdare
    (Matrix.isHermitian_iff_isSymm.mp hSigmaW.1) Matrix.isSymm_zero hunit
    (kalmanInnovStateCov_one_zero hSigmaW).symm
    (kalmanCovUpdate_one_zero hSigmaW).symm
    T π aux x₀ w (v := (0 : ℕ → Ω → nx → ℝ)) hmom
  have hxhat : (fun t ω ↦ kalmanFilteredState A B (1 : Matrix nx nx ℝ)
      (Matrix.kalmanGain 1 SigmaW 0)
      (fun s ↦ lqgOutput A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω)
        (fun r ↦ (0 : ℕ → Ω → nx → ℝ) r ω) s)
      (fun s ↦ lqgControl A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω)
        (fun r ↦ (0 : ℕ → Ω → nx → ℝ) r ω) s) t) =
      fun t ω ↦ lqgState A B 1 π (aux ω) (x₀ ω) (fun r ↦ w r ω) 0 t := by
    funext t ω
    rw [kalmanGain_one_zero hSigmaW]
    exact kalmanFilteredState_lqg_one_one A B π (aux ω) (x₀ ω) (fun r ↦ w r ω) t
  dsimp only at hmain ⊢
  rw [hmain]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1; funext ω
  rw [congrFun (congrFun hxhat t) ω]
  rfl

end StateFeedbackRegret

/-! ### Section 4: Concrete `Fin 2` non-diagonal Gaussian zero and positive regret witnesses -/

section FinTwoWitnesses

/-- **Zero and strictly positive regret witnesses on a non-diagonal `Fin 2` Gaussian space**:
on the genuine non-diagonal `[Nontrivial]` Gaussian probability space `(Ω, μ)` from
`exists_gaussianLQG_moments_fin_two_witness` (`S, P, Q, SigmaW, SigmaV ≻ 0`), `lqgOptimalPolicy`
achieves zero regret while a constant nonzero policy incurs strictly positive regret. -/
theorem exists_lqgRegret_pos_and_zero_fin_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (A B C Q R P S SigmaW SigmaV SigmaNu Xi : Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : Ω → Fin 2 → ℝ) (w v : ℕ → Ω → Fin 2 → ℝ)
      (πZero πPos : RandCausalPolicy (Fin 2) (Fin 2) Unit),
      S 0 1 ≠ 0 ∧ P 0 1 ≠ 0 ∧ Q 0 1 ≠ 0 ∧
      Q.PosDef ∧ R.PosDef ∧ P.PosDef ∧ S.PosDef ∧ SigmaW.PosDef ∧ SigmaV.PosDef ∧
      Matrix.IsStabilizingDARE A B Q R P ∧
      Matrix.IsStabilizingKalmanDARE A C SigmaW SigmaV S ∧
      (Matrix.kalmanInnovationCov C S SigmaV).PosDef ∧
      IsGaussianLQGShocks μ S SigmaW SigmaV (fun _ ↦ ()) x₀ w v ∧
      lqgRegret μ A B C Q R P S SigmaNu Xi 1 πZero (fun _ ↦ ()) x₀ w v = 0 ∧
      0 < lqgRegret μ A B C Q R P S SigmaNu Xi 1 πPos (fun _ ↦ ()) x₀ w v := by
  obtain ⟨Ω, mΩ, hNontriv, μ, hμ, A, B, C, Q, R, P, S, SigmaW, SigmaV, x₀, w, v,
    hS01, hP01, hQ01, _, _, hQ, hR, hP, hS, hSigmaW, hSigmaV,
    hCDARE, hFDARE, hM_pos, hshocks, _⟩ := exists_gaussianLQG_moments_fin_two_witness
  have hP_pos := hP
  have hCDARE' := Matrix.isStabilizingDARE_iff.mp hCDARE
  have hFDARE' := Matrix.isStabilizingKalmanDARE_iff.mp hFDARE
  let SigmaNu := kalmanInnovStateCov C SigmaV S
  let Xi := Matrix.kalmanCovUpdate C S SigmaV
  let πZero := lqgOptimalPolicy (Ωaux := Unit) A B C (Matrix.kalmanGain C S SigmaV) R P
  let c : Fin 2 → ℝ := fun _ ↦ 1
  let πPos : RandCausalPolicy (Fin 2) (Fin 2) Unit := fun _ _ _ ↦ c
  have hx₀ := (moments_of_hasLaw_multivariateGaussian hS.posSemidef (m := 0)
    (by simpa only [toLp_zero] using hshocks.hasLaw_x₀)).1
  have hw := fun k ↦ (moments_of_hasLaw_multivariateGaussian hSigmaW.posSemidef (m := 0)
    (by simpa only [toLp_zero] using hshocks.hasLaw_w k)).1
  have hv0 := (moments_of_hasLaw_multivariateGaussian hSigmaV.posSemidef (m := 0)
    (by simpa only [toLp_zero] using hshocks.hasLaw_v 0)).1
  have hx₀_0 := (moments_of_hasLaw_multivariateGaussian hS.posSemidef (m := 0)
    (by simpa only [toLp_zero] using hshocks.hasLaw_x₀)).2.1
  have hv0_0 := (moments_of_hasLaw_multivariateGaussian hSigmaV.posSemidef (m := 0)
    (by simpa only [toLp_zero] using hshocks.hasLaw_v 0)).2.1
  have hm_pos_u : ∀ t, MemLp (fun ω ↦ lqgControl A B C πPos () (x₀ ω)
      (fun r ↦ w r ω) (fun r ↦ v r ω) t) 2 μ := by
    intro t; rw [show (fun ω ↦ lqgControl A B C πPos () (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t)
      = fun _ ↦ c from funext fun ω ↦ by rw [lqgControl_eq]]
    exact memLp_const c
  have hx_pos_m : ∀ t i, MemLp (fun ω ↦ lqgState A B C πPos () (x₀ ω)
      (fun r ↦ w r ω) (fun r ↦ v r ω) t i) 2 μ := by
    intro t
    induction t with
    | zero => intro i; simpa only [lqgState_zero] using hx₀ i
    | succ t ih =>
      intro i
      simp only [lqgState_succ, Pi.add_apply]
      have hu_m : ∀ j, MemLp (fun ω ↦ lqgControl A B C πPos () (x₀ ω)
          (fun r ↦ w r ω) (fun r ↦ v r ω) t j) 2 μ := fun j ↦ by
        rw [show (fun ω ↦ lqgControl A B C πPos () (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t j) =
            fun _ ↦ c j from funext fun ω ↦ by rw [lqgControl_eq]]
        exact memLp_const (c j)
      exact ((memLp_mulVec A ih i).add (memLp_mulVec B hu_m i)).add (hw t i)
  have hu_pos_m : ∀ t j, MemLp (fun ω ↦ lqgControl A B C πPos () (x₀ ω)
      (fun r ↦ w r ω) (fun r ↦ v r ω) t j) 2 μ := fun t j ↦ by
    rw [show (fun ω ↦ lqgControl A B C πPos () (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) t j) =
        fun _ ↦ c j from funext fun ω ↦ by rw [lqgControl_eq]]
    exact memLp_const (c j)
  have hint_pos : Integrable (fun ω ↦ lqgTrajectoryCost Q P R 1
      (lqgState A B C πPos () (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω))
      (lqgControl A B C πPos () (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω))) μ := by
    simp only [lqgTrajectoryCost_apply, Finset.range_one, Finset.sum_singleton]
    exact ((integrable_quadForm_of_memLp_er Q (hx_pos_m 0) (hx_pos_m 0)).add
      (integrable_quadForm_of_memLp_er R (hu_pos_m 0) (hu_pos_m 0))).add
      (integrable_quadForm_of_memLp_er P (hx_pos_m 1) (hx_pos_m 1))
  have hfin_pos : lqgExpectedCostENNReal μ A B C Q P R 1 πPos (fun _ ↦ ()) x₀ w v ≠ ⊤ := by
    rw [lqgExpectedCostENNReal_eq_ofReal A B C 1 πPos (fun _ ↦ ()) x₀ w v
      hQ.posSemidef hP.posSemidef hR.posSemidef hint_pos]
    exact ENNReal.ofReal_ne_top
  refine ⟨Ω, mΩ, hNontriv, μ, hμ, A, B, C, Q, R, P, S, SigmaW, SigmaV, SigmaNu, Xi,
    x₀, w, v, πZero, πPos, hS01, hP01, hQ01, hQ, hR, hP_pos, hS, hSigmaW, hSigmaV,
    hCDARE, hFDARE, hM_pos, hshocks, ?_, ?_⟩
  · exact lqgRegret_lqgOptimalPolicy_eq_zero_of_gaussian μ A B C Q hQ hR hP.posSemidef
      hCDARE'.2.1 hS.posSemidef hSigmaW.posSemidef hSigmaV.posSemidef hM_pos.isUnit hFDARE'.2.1
      1 (fun _ ↦ ()) x₀ w v hshocks
  · rw [lqgRegret_eq_sum_quad_of_negGain_of_gaussian μ A B C Q hQ hR hP.posSemidef hCDARE'.2.1
      hS.posSemidef hSigmaW.posSemidef hSigmaV.posSemidef hM_pos.isUnit hFDARE'.2.1 1 πPos
      (fun _ ↦ measurable_const) (fun _ ↦ ()) x₀ w v hshocks hfin_pos]
    rw [Finset.sum_range_one]
    let F := Matrix.kalmanGain C S SigmaV
    let K := -(Matrix.lqrGain A B R P)
    let H := Matrix.lqrControlHessian B R P
    let xhat0 : Ω → Fin 2 → ℝ := fun ω ↦ F *ᵥ (C *ᵥ x₀ ω + v 0 ω)
    have hH_pos : H.PosDef := Matrix.posDef_lqrControlHessian B hR hP.posSemidef
    have hH_symm : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH_pos.posSemidef.1
    have hxhat0_m : ∀ i, MemLp (fun ω ↦ xhat0 ω i) 2 μ := fun i ↦
      memLp_mulVec F (fun j ↦ (memLp_mulVec C hx₀ j).add (hv0 j)) i
    have hxhat0_0 : vecMean μ xhat0 = 0 := by
      simp only [xhat0]
      rw [vecMean_mulVec F (X := fun ω ↦ C *ᵥ x₀ ω + v 0 ω)
        (fun j ↦ ((memLp_mulVec C hx₀ j).add (hv0 j)).integrable (by simp)),
        vecMean_add (fun j ↦ (memLp_mulVec C hx₀ j).integrable (by simp))
          (fun j ↦ (hv0 j).integrable (by simp)),
        vecMean_mulVec C (fun i ↦ (hx₀ i).integrable (by simp)), hx₀_0, hv0_0]
      simp
    have hKx_m : ∀ j, MemLp (fun ω ↦ (K *ᵥ xhat0 ω) j) 2 μ := memLp_mulVec K hxhat0_m
    have hc_ne : c ≠ 0 := fun h ↦ by simpa [c] using congr_fun h 0
    have hcc_pos : 0 < c ⬝ᵥ (H *ᵥ c) := hH_pos.dotProduct_mulVec_pos hc_ne
    have hcross_int : Integrable (fun ω ↦ c ⬝ᵥ (H *ᵥ (K *ᵥ xhat0 ω))) μ :=
      integrable_quadForm_of_memLp_er H (fun _ ↦ memLp_const _) hKx_m
    have hcross_0 : ∫ ω, c ⬝ᵥ (H *ᵥ (K *ᵥ xhat0 ω)) ∂μ = 0 := by
      have hlin : (fun ω ↦ c ⬝ᵥ (H *ᵥ (K *ᵥ xhat0 ω))) =
          fun ω ↦ ∑ i, (H *ᵥ c) i * (K *ᵥ xhat0 ω) i := funext fun ω ↦ by
        rw [symm_dotProduct_mulVec_comm hH_symm, dotProduct_comm]; rfl
      rw [hlin, integral_finsetSum Finset.univ (f := fun i ω ↦ (H *ᵥ c) i * (K *ᵥ xhat0 ω) i)
        fun i _ ↦ ((hKx_m i).integrable (by simp)).const_mul _]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : ∫ ω, (K *ᵥ xhat0 ω) i ∂μ = 0 := by
        have hmi := congr_fun (vecMean_mulVec K (fun j ↦ (hxhat0_m j).integrable (by simp))) i
        simpa [vecMean_apply, hxhat0_0, Matrix.mulVec_zero] using hmi
      rw [integral_const_mul, hi, mul_zero]
    have hquad_int : Integrable (fun ω ↦ (K *ᵥ xhat0 ω) ⬝ᵥ (H *ᵥ (K *ᵥ xhat0 ω))) μ :=
      integrable_quadForm_of_memLp_er H hKx_m hKx_m
    have hfn_eq : (fun ω ↦
        (lqgControl A B C πPos () (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) 0 -
          K *ᵥ kalmanFilteredState A B C F
            (fun s ↦ lqgOutput A B C πPos () (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
            (fun s ↦ lqgControl A B C πPos () (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) 0) ⬝ᵥ
        (H *ᵥ
          (lqgControl A B C πPos () (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) 0 -
            K *ᵥ kalmanFilteredState A B C F
              (fun s ↦ lqgOutput A B C πPos () (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
              (fun s ↦ lqgControl A B C πPos () (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
              0))) =
        fun ω ↦ (c ⬝ᵥ (H *ᵥ c) - 2 * (c ⬝ᵥ (H *ᵥ (K *ᵥ xhat0 ω)))) +
          (K *ᵥ xhat0 ω) ⬝ᵥ (H *ᵥ (K *ᵥ xhat0 ω)) := by
      funext ω
      have hu0 : lqgControl A B C πPos () (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) 0 = c := by
        rw [lqgControl_eq]
      have hxh0 : kalmanFilteredState A B C F
          (fun s ↦ lqgOutput A B C πPos () (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s)
          (fun s ↦ lqgControl A B C πPos () (x₀ ω) (fun r ↦ w r ω) (fun r ↦ v r ω) s) 0 =
          xhat0 ω := by
        simp only [kalmanFilteredState_zero, lqgOutput_zero, xhat0]
      rw [hu0, hxh0, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        symm_dotProduct_mulVec_comm hH_symm c (K *ᵥ xhat0 ω)]
      ring
    rw [hfn_eq,
      integral_add (f := fun ω ↦ c ⬝ᵥ (H *ᵥ c) - 2 * (c ⬝ᵥ (H *ᵥ (K *ᵥ xhat0 ω))))
        (g := fun ω ↦ (K *ᵥ xhat0 ω) ⬝ᵥ (H *ᵥ (K *ᵥ xhat0 ω)))
        ((integrable_const _).sub (hcross_int.const_mul 2)) hquad_int,
      integral_sub (f := fun _ ↦ c ⬝ᵥ (H *ᵥ c))
        (g := fun ω ↦ 2 * (c ⬝ᵥ (H *ᵥ (K *ᵥ xhat0 ω))))
        (integrable_const _) (hcross_int.const_mul 2),
      integral_const_mul, hcross_0, integral_const, probReal_univ, one_smul]
    have hnn : 0 ≤ ∫ ω, (K *ᵥ xhat0 ω) ⬝ᵥ (H *ᵥ (K *ᵥ xhat0 ω)) ∂μ :=
      integral_nonneg fun ω ↦ by
        simpa only [Pi.zero_apply, star_trivial] using
          hH_pos.posSemidef.dotProduct_mulVec_nonneg (K *ᵥ xhat0 ω)
    linarith

end FinTwoWitnesses

end Optimization
