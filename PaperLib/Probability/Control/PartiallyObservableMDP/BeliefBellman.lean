module

public import PaperLib.Probability.Control.PartiallyObservableMDP.Basic

/-!
# Belief-Space Bellman Contraction, Concavity, Sondik PWLC, and PBVI

Formalizes discounted dynamic programming on `Convexity.StdSimplex ℝ S` for finite-state,
finite-action, finite-observation POMDPs: belief cost and Bellman optimality contraction with
unique Banach fixed point, stationary belief policy evaluation and greedy optimality, concavity
preservation, $\alpha$-vector PWLC and Sondik's theorem, PBVI exactness and error bounds, and
concrete `Bool` witnesses.

## Main declarations

- `PaperLib.ProbabilityTheory.pomdpBeliefCost`, `PaperLib.ProbabilityTheory.pomdpBellmanQ`,
  `PaperLib.ProbabilityTheory.pomdpBellmanOp`, `PaperLib.ProbabilityTheory.pomdpOptimalValue`:
  belief Bellman operators, Banach contraction, and value-iteration convergence.
- `PaperLib.ProbabilityTheory.pomdpPolicyBellmanOp`,
  `PaperLib.ProbabilityTheory.pomdpPolicyValue`,
  `PaperLib.ProbabilityTheory.pomdpOptimalValue_le_pomdpPolicyValue`,
  `PaperLib.ProbabilityTheory.pomdpGreedyPolicy`,
  `PaperLib.ProbabilityTheory.pomdpPolicyValue_pomdpGreedyPolicy_eq`: policy evaluation and greedy
  optimum.
- `PaperLib.ProbabilityTheory.IsBeliefConcave`, `PaperLib.ProbabilityTheory.alphaEval`,
  `PaperLib.ProbabilityTheory.alphaEvalBCF`, `PaperLib.ProbabilityTheory.alphaBackupVec`,
  `PaperLib.ProbabilityTheory.alphaBackup`,
  `PaperLib.ProbabilityTheory.pomdpBellmanOp_alphaEvalBCF_eq`,
  `PaperLib.ProbabilityTheory.exactAlphaSet`: concavity, $\alpha$-vectors, and Sondik's theorem.
- `PaperLib.ProbabilityTheory.pbviSelectAlpha`, `PaperLib.ProbabilityTheory.pbviAlphaBackup`,
  `PaperLib.ProbabilityTheory.pbviAlphaSet`,
  `PaperLib.ProbabilityTheory.alphaEval_pbviAlphaBackup_eq_of_mem`,
  `PaperLib.ProbabilityTheory.alphaEval_pbviAlphaBackup_sub_pomdpBellmanOp_le`,
  `PaperLib.ProbabilityTheory.norm_alphaEvalBCF_pbviAlphaSet_sub_pomdpOptimalValue_le`,
  `PaperLib.ProbabilityTheory.exists_not_isBeliefConcave_bool`: PBVI bounds and `Bool` witness.

## References

- G. E. Monahan, *State of the Art—A Survey of Partially Observable Markov Decision Processes:
  Theory, Models, and Algorithms*, Management Science (1982), DOI `10.1287/mnsc.28.1.1`.
- M. Hauskrecht, *Value-Function Approximations for Partially Observable Markov Decision
  Processes*, Journal of Artificial Intelligence Research (2000), DOI `10.1613/jair.678`.
- M. T. J. Spaan and N. Vlassis, *Perseus: Randomized Point-based Value Iteration for POMDPs*,
  Journal of Artificial Intelligence Research 24 (2005), 195–220, DOI `10.1613/jair.1659`.
- J. Pineau, G. Gordon, and S. Thrun, *Anytime Point-Based Approximations for Large POMDPs*,
  Journal of Artificial Intelligence Research 27 (2006), 335–380, DOI `10.1613/jair.2078`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  DOI `10.1515/9781400873173`.
- M. L. Puterman, *Markov Decision Processes*, Wiley (1994), DOI `10.1002/9780470316887`.
- O. Hernández-Lerma and J. B. Lasserre, *Discrete-Time Markov Control Processes*, Springer (1996),
  DOI `10.1007/978-1-4612-0729-0`.
-/

public section

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

open Convexity Filter Topology
open scoped BigOperators BoundedContinuousFunction NNReal

section BeliefCostAndBellmanOp

variable {S A O : Type*} [Fintype S]

/-- Expected stage cost $C(b, a) = \sum_{s \in S} b(s)\,c(s, a)$. -/
noncomputable def pomdpBeliefCost (c : S → A → ℝ) (b : StdSimplex ℝ S) (a : A) : ℝ :=
  ∑ s : S, b.weights s * c s a

lemma pomdpBeliefCost_def (c : S → A → ℝ) (b : StdSimplex ℝ S) :
    pomdpBeliefCost c b = fun a ↦ ∑ s : S, b.weights s * c s a := by rfl

@[simp, grind =] lemma pomdpBeliefCost_apply (c : S → A → ℝ) (b : StdSimplex ℝ S) (a : A) :
    pomdpBeliefCost c b a = ∑ s : S, b.weights s * c s a := by rfl

/-- Continuity of $b \mapsto C(b, a)$ on `Convexity.StdSimplex ℝ S`. -/
theorem continuous_pomdpBeliefCost (c : S → A → ℝ) (a : A) :
    Continuous (fun b : StdSimplex ℝ S ↦ pomdpBeliefCost c b a) :=
  continuous_finsetSum _ fun s _ ↦ (StdSimplex.continuous_weights_apply ℝ s).mul continuous_const

/-- Linearity of `PaperLib.ProbabilityTheory.pomdpBeliefCost` under simplex convex mixtures. -/
theorem pomdpBeliefCost_stdSimplexMix (c : S → A → ℝ) (b₁ b₂ : StdSimplex ℝ S) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a : A) :
    pomdpBeliefCost c (stdSimplexMix b₁ b₂ t ht0 ht1) a =
      (1 - t) * pomdpBeliefCost c b₁ a + t * pomdpBeliefCost c b₂ a := by
  simp only [pomdpBeliefCost_apply, stdSimplexMix_weights_apply, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]

private lemma abs_pomdpBeliefCost_le {c : S → A → ℝ} {cMax : ℝ} (hc : ∀ s a, |c s a| ≤ cMax)
    (b : StdSimplex ℝ S) (a : A) : |pomdpBeliefCost c b a| ≤ cMax := by
  calc |pomdpBeliefCost c b a| ≤ ∑ s : S, |b.weights s * c s a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : S, b.weights s * cMax := Finset.sum_le_sum fun s _ ↦ by
        rw [abs_mul, abs_of_nonneg (b.weights_nonneg s)]
        exact mul_le_mul_of_nonneg_left (hc s a) (b.weights_nonneg s)
    _ = cMax := by rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
section BellmanQAndOp
variable [Fintype O] (K : S → A → PMF (S × O)) (c : S → A → ℝ)

/-- Discounted state-action Bellman value $Q_V(b, a) = C(b, a) + \beta\,(\mathcal{P}_a V)(b)$. -/
noncomputable def pomdpBellmanQ (β : ℝ) (V : StdSimplex ℝ S →ᵇ ℝ) (b : StdSimplex ℝ S)
    (a : A) : ℝ := pomdpBeliefCost c b a + β * pomdpBeliefStep K a V b

lemma pomdpBellmanQ_def (β : ℝ) (V : StdSimplex ℝ S →ᵇ ℝ) (b : StdSimplex ℝ S) :
    pomdpBellmanQ K c β V b = fun a ↦ pomdpBeliefCost c b a + β * pomdpBeliefStep K a V b := by rfl

@[simp, grind =]
lemma pomdpBellmanQ_apply (β : ℝ) (V : StdSimplex ℝ S →ᵇ ℝ) (b : StdSimplex ℝ S) (a : A) :
    pomdpBellmanQ K c β V b a = pomdpBeliefCost c b a + β * pomdpBeliefStep K a V b := by rfl

/-- Continuity of $b \mapsto Q_V(b, a)$ on `Convexity.StdSimplex ℝ S`. -/
theorem continuous_pomdpBellmanQ (β : ℝ) (V : StdSimplex ℝ S →ᵇ ℝ) (a : A) :
    Continuous (fun b : StdSimplex ℝ S ↦ pomdpBellmanQ K c β V b a) :=
  (continuous_pomdpBeliefCost c a).add
    (continuous_const.mul (continuous_pomdpBeliefStep K a V.toContinuousMap))

private lemma pomdpBellmanQ_add_const (β : ℝ) (V : StdSimplex ℝ S →ᵇ ℝ) (r : ℝ)
    (b : StdSimplex ℝ S) (a : A) :
    pomdpBellmanQ K c β (V + BoundedContinuousFunction.const (StdSimplex ℝ S) r) b a =
      pomdpBellmanQ K c β V b a + β * r := by
  have hstep : pomdpBeliefStep K a
      (fun b' ↦ (V + BoundedContinuousFunction.const (StdSimplex ℝ S) r) b') b =
      pomdpBeliefStep K a V b + r := by
    simpa only [add_apply, BoundedContinuousFunction.const_apply] using
      pomdpBeliefStep_add_const K a V r b
  change pomdpBeliefCost c b a + β * pomdpBeliefStep K a _ b = _
  rw [hstep, pomdpBellmanQ_apply]; ring

variable [Fintype A] [Nonempty A]

/-- Minimization belief Bellman optimality operator $(\mathcal{T} V)(b) = \min_a Q_V(b, a)$. -/
noncomputable def pomdpBellmanOp (β : ℝ) (V : StdSimplex ℝ S →ᵇ ℝ) : StdSimplex ℝ S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun b ↦ Finset.univ.inf' Finset.univ_nonempty (fun a ↦ pomdpBellmanQ K c β V b a),
      Continuous.finset_inf'_apply Finset.univ_nonempty fun a _ ↦
        continuous_pomdpBellmanQ K c β V a⟩

lemma pomdpBellmanOp_def (β : ℝ) (V : StdSimplex ℝ S →ᵇ ℝ) :
    pomdpBellmanOp K c β V = BoundedContinuousFunction.mkOfCompact
      ⟨fun b ↦ Finset.univ.inf' Finset.univ_nonempty (fun a ↦ pomdpBellmanQ K c β V b a),
        Continuous.finset_inf'_apply Finset.univ_nonempty fun a _ ↦
          continuous_pomdpBellmanQ K c β V a⟩ := by rfl

@[simp, grind =]
lemma pomdpBellmanOp_apply (β : ℝ) (V : StdSimplex ℝ S →ᵇ ℝ) (b : StdSimplex ℝ S) :
    pomdpBellmanOp K c β V b =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ pomdpBellmanQ K c β V b a) := by rfl

lemma pomdpBellmanOp_le_pomdpBellmanQ (β : ℝ) (V : StdSimplex ℝ S →ᵇ ℝ) (b : StdSimplex ℝ S)
    (a : A) : pomdpBellmanOp K c β V b ≤ pomdpBellmanQ K c β V b a :=
  Finset.inf'_le _ (Finset.mem_univ a)

lemma exists_action_pomdpBellmanQ_eq (β : ℝ) (V : StdSimplex ℝ S →ᵇ ℝ) (b : StdSimplex ℝ S) :
    ∃ a : A, pomdpBellmanQ K c β V b a = pomdpBellmanOp K c β V b :=
  let ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (pomdpBellmanQ K c β V b ·)
  ⟨a, ha.symm⟩

/-- Pointwise monotonicity of `PaperLib.ProbabilityTheory.pomdpBellmanOp` when $0 \le \beta$. -/
theorem pomdpBellmanOp_mono {β : ℝ} (hβ₀ : 0 ≤ β) {U V : StdSimplex ℝ S →ᵇ ℝ} (hUV : U ≤ V) :
    pomdpBellmanOp K c β U ≤ pomdpBellmanOp K c β V := fun b ↦ by
  change pomdpBellmanOp K c β U b ≤ pomdpBellmanOp K c β V b
  rw [pomdpBellmanOp_apply, pomdpBellmanOp_apply]
  exact Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ Finset.inf'_le_of_le _ (Finset.mem_univ a)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pomdpBeliefStep_mono K a hUV b) hβ₀))

/-- Constant-shift equivariance
$\mathcal{T}(V + r\mathbf{1}) = \mathcal{T} V + \beta r\mathbf{1}$. -/
theorem pomdpBellmanOp_add_const (β : ℝ) (V : StdSimplex ℝ S →ᵇ ℝ) (r : ℝ) :
    pomdpBellmanOp K c β (V + BoundedContinuousFunction.const (StdSimplex ℝ S) r) =
      pomdpBellmanOp K c β V + BoundedContinuousFunction.const (StdSimplex ℝ S) (β * r) := by
  ext b; rw [add_apply, BoundedContinuousFunction.const_apply]; dsimp only
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha⟩ := exists_action_pomdpBellmanQ_eq K c β V b
    exact (pomdpBellmanOp_le_pomdpBellmanQ K c β _ b a).trans_eq
      (by rw [pomdpBellmanQ_add_const, ha])
  · rw [pomdpBellmanOp_apply]; refine Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_
    rw [pomdpBellmanQ_add_const]
    exact add_le_add (pomdpBellmanOp_le_pomdpBellmanQ K c β V b a) le_rfl

/-- Supremum-norm $\beta$-Lipschitz bound
$\|\mathcal{T} U - \mathcal{T} V\|_\infty \le \beta\,\|U - V\|_\infty$ for $0 \le \beta$. -/
theorem norm_pomdpBellmanOp_sub_le {β : ℝ} (hβ₀ : 0 ≤ β) (U V : StdSimplex ℝ S →ᵇ ℝ) :
    ‖pomdpBellmanOp K c β U - pomdpBellmanOp K c β V‖ ≤ β * ‖U - V‖ := by
  rw [BoundedContinuousFunction.norm_le (mul_nonneg hβ₀ (norm_nonneg _))]; intro b
  have hsub : ∀ F G : StdSimplex ℝ S →ᵇ ℝ,
      pomdpBellmanOp K c β F b - pomdpBellmanOp K c β G b ≤ β * ‖F - G‖ := fun F G ↦ by
    have hle : F ≤ G + BoundedContinuousFunction.const (StdSimplex ℝ S) ‖F - G‖ := fun b' ↦ by
      change F b' ≤ (G + BoundedContinuousFunction.const (StdSimplex ℝ S) ‖F - G‖) b'
      rw [add_apply, BoundedContinuousFunction.const_apply, ← sub_le_iff_le_add']
      exact (le_abs_self _).trans ((F - G).norm_coe_le_norm b')
    have hmono : pomdpBellmanOp K c β F b ≤
        (pomdpBellmanOp K c β G +
          BoundedContinuousFunction.const (StdSimplex ℝ S) (β * ‖F - G‖)) b := by
      rw [← pomdpBellmanOp_add_const]; exact pomdpBellmanOp_mono K c hβ₀ hle b
    rw [add_apply, BoundedContinuousFunction.const_apply] at hmono; linarith
  rw [sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨hsub U V, by simpa only [norm_sub_rev] using hsub V U⟩

/-- Banach contraction property of `PaperLib.ProbabilityTheory.pomdpBellmanOp` for
$0 \le \beta < 1$. -/
theorem contractingWith_pomdpBellmanOp {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith ⟨β, hβ₀⟩ (pomdpBellmanOp K c β) :=
  ⟨hβ₁, LipschitzWith.of_dist_le_mul fun U V ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_pomdpBellmanOp_sub_le K c hβ₀ U V⟩

/-- Optimal infinite-horizon discounted POMDP belief value function $V^\ast$ ($0 \le \beta < 1$,
and $0$ outside $[0, 1)$). -/
noncomputable def pomdpOptimalValue (β : ℝ) : StdSimplex ℝ S →ᵇ ℝ := by
  classical
  exact if h : 0 ≤ β ∧ β < 1 then
    (contractingWith_pomdpBellmanOp K c h.1 h.2).fixedPoint (pomdpBellmanOp K c β) else 0

lemma pomdpOptimalValue_eq_fixedPoint {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    pomdpOptimalValue K c β =
      (contractingWith_pomdpBellmanOp K c hβ₀ hβ₁).fixedPoint (pomdpBellmanOp K c β) :=
  dite_eq_left ⟨hβ₀, hβ₁⟩

lemma pomdpOptimalValue_of_not (β : ℝ) (h : ¬ (0 ≤ β ∧ β < 1)) : pomdpOptimalValue K c β = 0 :=
  dite_eq_right h

/-- POMDP belief Bellman optimality equation
$\mathcal{T} V^\ast = V^\ast$ for $0 \le \beta < 1$. -/
theorem pomdpBellmanOp_pomdpOptimalValue {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    pomdpBellmanOp K c β (pomdpOptimalValue K c β) = pomdpOptimalValue K c β :=
  (pomdpOptimalValue_eq_fixedPoint K c hβ₀ hβ₁).symm ▸
    (contractingWith_pomdpBellmanOp K c hβ₀ hβ₁).fixedPoint_isFixedPt

/-- Uniqueness of fixed points of `PaperLib.ProbabilityTheory.pomdpBellmanOp` for
$0 \le \beta < 1$. -/
theorem pomdpOptimalValue_unique {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {V : StdSimplex ℝ S →ᵇ ℝ} (hV : pomdpBellmanOp K c β V = V) : V = pomdpOptimalValue K c β :=
  (pomdpOptimalValue_eq_fixedPoint K c hβ₀ hβ₁).symm ▸
    (contractingWith_pomdpBellmanOp K c hβ₀ hβ₁).fixedPoint_unique hV

/-- A priori value-iteration bound:
$\|\mathcal{T}^n V_0 - V^\ast\|_\infty \le \frac{\beta^n}{1-\beta}\|\mathcal{T} V_0 - V_0\|_\infty$.
-/
theorem norm_iterate_pomdpBellmanOp_sub_le {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (V₀ : StdSimplex ℝ S →ᵇ ℝ) (n : ℕ) :
    ‖(pomdpBellmanOp K c β)^[n] V₀ - pomdpOptimalValue K c β‖ ≤
      β ^ n / (1 - β) * ‖pomdpBellmanOp K c β V₀ - V₀‖ := by
  rw [pomdpOptimalValue_eq_fixedPoint K c hβ₀ hβ₁]
  have h := (contractingWith_pomdpBellmanOp K c hβ₀ hβ₁).apriori_dist_iterate_fixedPoint_le V₀ n
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev V₀] at h
  change _ ≤ ‖pomdpBellmanOp K c β V₀ - V₀‖ * β ^ n / (1 - β) at h; exact h.trans_eq (by ring)

/-- Uniform convergence $\mathcal{T}^n V_0 \to V^\ast$ in $\Delta_S \to_b \mathbb{R}$. -/
theorem tendsto_iterate_pomdpBellmanOp {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (V₀ : StdSimplex ℝ S →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ (pomdpBellmanOp K c β)^[n] V₀) atTop (𝓝 (pomdpOptimalValue K c β)) :=
  (pomdpOptimalValue_eq_fixedPoint K c hβ₀ hβ₁).symm ▸
    (contractingWith_pomdpBellmanOp K c hβ₀ hβ₁).tendsto_iterate_fixedPoint V₀
end BellmanQAndOp
end BeliefCostAndBellmanOp
section BeliefPolicyEvaluation

private lemma exists_nonneg_cost_bound {S A : Type*} [Finite S] [Finite A] (c : S → A → ℝ) :
    ∃ cMax : ℝ, 0 ≤ cMax ∧ ∀ s a, |c s a| ≤ cMax :=
  let ⟨cMax, hcMax⟩ := (Set.finite_range fun p : S × A ↦ |c p.1 p.2|).bddAbove
  ⟨max cMax 0, le_max_right _ _, fun s a ↦ (hcMax ⟨(s, a), rfl⟩).trans (le_max_left _ _)⟩

variable {S A O : Type*} [Fintype S] [Fintype O] (K : S → A → PMF (S × O)) (c : S → A → ℝ)

/-- Stationary belief policy evaluation operator
$(\mathcal{T}^\mu V)(b) = C(b, \mu(b)) + \beta\,(\mathcal{P}_{\mu(b)} V)(b)$. -/
noncomputable def pomdpPolicyBellmanOp (β : ℝ) (μ : StdSimplex ℝ S → A) (V : StdSimplex ℝ S → ℝ)
    (b : StdSimplex ℝ S) : ℝ := pomdpBeliefCost c b (μ b) + β * pomdpBeliefStep K (μ b) V b

lemma pomdpPolicyBellmanOp_def (β : ℝ) (μ : StdSimplex ℝ S → A) (V : StdSimplex ℝ S → ℝ) :
    pomdpPolicyBellmanOp K c β μ V =
      fun b ↦ pomdpBeliefCost c b (μ b) + β * pomdpBeliefStep K (μ b) V b := by rfl

@[simp, grind =] lemma pomdpPolicyBellmanOp_apply (β : ℝ) (μ : StdSimplex ℝ S → A)
    (V : StdSimplex ℝ S → ℝ) (b : StdSimplex ℝ S) : pomdpPolicyBellmanOp K c β μ V b =
      pomdpBeliefCost c b (μ b) + β * pomdpBeliefStep K (μ b) V b := by rfl

lemma pomdpPolicyBellmanOp_eq_policyEvalOp (β : ℝ) (μ : StdSimplex ℝ S → A) :
    pomdpPolicyBellmanOp K c β μ =
      policyEvalOp (pomdpBeliefExpectationOp K) (pomdpBeliefCost c) β μ := by
  funext V b
  rw [pomdpPolicyBellmanOp_apply, policyEvalOp_apply, pomdpBeliefExpectationOp_apply]

lemma pomdpBellmanOp_le_pomdpPolicyBellmanOp [Fintype A] [Nonempty A] (β : ℝ)
    (μ : StdSimplex ℝ S → A) (V : StdSimplex ℝ S →ᵇ ℝ) (b : StdSimplex ℝ S) :
    pomdpBellmanOp K c β V b ≤ pomdpPolicyBellmanOp K c β μ V b :=
  pomdpBellmanOp_le_pomdpBellmanQ K c β V b (μ b)

/-- Uniqueness of bounded-difference fixed points of
`PaperLib.ProbabilityTheory.pomdpPolicyBellmanOp`. -/
theorem eq_of_pomdpPolicyBellmanOp_fixedPt {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (μ : StdSimplex ℝ S → A) {V₁ V₂ : StdSimplex ℝ S → ℝ}
    (hV₁ : pomdpPolicyBellmanOp K c β μ V₁ = V₁) (hV₂ : pomdpPolicyBellmanOp K c β μ V₂ = V₂)
    {M : ℝ} (hM : ∀ b, |V₁ b - V₂ b| ≤ M) : V₁ = V₂ := by
  rw [pomdpPolicyBellmanOp_eq_policyEvalOp] at hV₁ hV₂
  exact eq_of_policyEvalOp_fixedPt
    (isMarkovExpectationOp_pomdpBeliefExpectationOp K) hβ₀ hβ₁ hV₁ hV₂ hM

private lemma abs_pomdpPolicyBellmanOp_sub_le {β : ℝ} (hβ₀ : 0 ≤ β) (μ : StdSimplex ℝ S → A)
    {U V : StdSimplex ℝ S → ℝ} {M : ℝ} (hUV : ∀ b, |U b - V b| ≤ M) (b : StdSimplex ℝ S) :
    |pomdpPolicyBellmanOp K c β μ U b - pomdpPolicyBellmanOp K c β μ V b| ≤ β * M := by
  rw [show pomdpPolicyBellmanOp K c β μ U b - pomdpPolicyBellmanOp K c β μ V b =
      β * (pomdpBeliefExpectationOp K (μ b) U b - pomdpBeliefExpectationOp K (μ b) V b) by
    simp only [pomdpPolicyBellmanOp_apply, pomdpBeliefExpectationOp_apply]; ring,
    abs_mul, abs_of_nonneg hβ₀]
  exact mul_le_mul_of_nonneg_left
    ((isMarkovExpectationOp_pomdpBeliefExpectationOp K (μ b)).abs_sub_apply_le hUV b) hβ₀

/-- Stationary belief policy value function $V^\mu : \Delta_S \to \mathbb{R}$ ($0 \le \beta < 1$,
and $0$ outside $[0, 1)$). -/
noncomputable def pomdpPolicyValue (β : ℝ) (μ : StdSimplex ℝ S → A) (b : StdSimplex ℝ S) : ℝ :=
  if 0 ≤ β ∧ β < 1 then
    limUnder atTop (fun n : ℕ ↦ (pomdpPolicyBellmanOp K c β μ)^[n] 0 b) else 0

lemma pomdpPolicyValue_def (β : ℝ) (μ : StdSimplex ℝ S → A) (b : StdSimplex ℝ S) :
    pomdpPolicyValue K c β μ b = if 0 ≤ β ∧ β < 1 then
      limUnder atTop (fun n : ℕ ↦ (pomdpPolicyBellmanOp K c β μ)^[n] 0 b) else 0 := by rfl

/-- Pointwise convergence $(\mathcal{T}^\mu)^n 0(b) \to V^\mu(b)$ for finite $A$ and
$0 \le \beta < 1$. -/
theorem tendsto_iterate_pomdpPolicyBellmanOp [Finite A] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (μ : StdSimplex ℝ S → A) (b : StdSimplex ℝ S) :
    Tendsto (fun n : ℕ ↦ (pomdpPolicyBellmanOp K c β μ)^[n] 0 b) atTop
      (𝓝 (pomdpPolicyValue K c β μ b)) := by
  obtain ⟨cMax, _, hc⟩ := exists_nonneg_cost_bound c
  have hstep : ∀ n : ℕ, ∀ b' : StdSimplex ℝ S, |(pomdpPolicyBellmanOp K c β μ)^[n + 1] 0 b' -
      (pomdpPolicyBellmanOp K c β μ)^[n] 0 b'| ≤ cMax * β ^ n := fun n ↦
    Nat.rec (fun b' ↦ by
        simpa [pomdpPolicyBellmanOp_apply] using abs_pomdpBeliefCost_le hc b' (μ b'))
      (fun k ih b' ↦ by
        nth_rw 1 [Function.iterate_succ_apply']; nth_rw 2 [Function.iterate_succ_apply']
        exact (abs_pomdpPolicyBellmanOp_sub_le K c hβ₀ μ ih b').trans_eq
          (by rw [pow_succ']; ring)) n
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f := fun n ↦ (pomdpPolicyBellmanOp K c β μ)^[n] 0 b)
      β cMax hβ₁ fun n ↦ by rw [Real.dist_eq, abs_sub_comm]; exact hstep n b)
  rw [pomdpPolicyValue_def, ite_eq_left ⟨hβ₀, hβ₁⟩, hL.limUnder_eq]; exact hL

/-- Uniform boundedness of `PaperLib.ProbabilityTheory.pomdpPolicyValue` ($0 \le \beta < 1$). -/
theorem abs_pomdpPolicyValue_le [Finite A] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (μ : StdSimplex ℝ S → A) : ∃ M : ℝ, ∀ b : StdSimplex ℝ S, |pomdpPolicyValue K c β μ b| ≤ M := by
  obtain ⟨cMax, hcMax0, hc⟩ := exists_nonneg_cost_bound c; have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  refine ⟨cMax / (1 - β), fun b ↦ le_of_tendsto
    (tendsto_iterate_pomdpPolicyBellmanOp K c hβ₀ hβ₁ μ b).abs (Eventually.of_forall fun n ↦ ?_)⟩
  induction n generalizing b with
  | zero => simpa using div_nonneg hcMax0 h1β.le
  | succ n ih =>
    rw [Function.iterate_succ_apply', pomdpPolicyBellmanOp_apply, ← pomdpBeliefExpectationOp_apply]
    have hstep := (isMarkovExpectationOp_pomdpBeliefExpectationOp K (μ b)).abs_apply_le ih b
    have hid : cMax + β * (cMax / (1 - β)) = cMax / (1 - β) := by field_simp [h1β.ne']; ring
    refine ((abs_add_le _ _).trans (add_le_add (abs_pomdpBeliefCost_le hc b (μ b)) ?_)).trans_eq hid
    rw [abs_mul, abs_of_nonneg hβ₀]; exact mul_le_mul_of_nonneg_left hstep hβ₀

/-- Policy evaluation fixed-point equation $\mathcal{T}^\mu V^\mu = V^\mu$ ($0 \le \beta < 1$). -/
theorem pomdpPolicyBellmanOp_pomdpPolicyValue [Finite A] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (μ : StdSimplex ℝ S → A) :
    pomdpPolicyBellmanOp K c β μ (pomdpPolicyValue K c β μ) = pomdpPolicyValue K c β μ := by
  ext b
  have hlhs : Tendsto (fun n : ℕ ↦ pomdpPolicyBellmanOp K c β μ
      ((pomdpPolicyBellmanOp K c β μ)^[n] 0) b) atTop (𝓝 (pomdpPolicyValue K c β μ b)) :=
    ((tendsto_iterate_pomdpPolicyBellmanOp K c hβ₀ hβ₁ μ b).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by rw [Function.comp_apply, Function.iterate_succ_apply']
  have hrhs : Tendsto (fun n : ℕ ↦ pomdpPolicyBellmanOp K c β μ
      ((pomdpPolicyBellmanOp K c β μ)^[n] 0) b) atTop
      (𝓝 (pomdpPolicyBellmanOp K c β μ (pomdpPolicyValue K c β μ) b)) := by
    simp only [pomdpPolicyBellmanOp_apply, pomdpBeliefStep_apply]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_finsetSum _ fun o _ ↦
      tendsto_const_nhds.mul
        (tendsto_iterate_pomdpPolicyBellmanOp K c hβ₀ hβ₁ μ (pomdpBayesUpdate K b (μ b) o))))
  exact tendsto_nhds_unique hrhs hlhs

/-- Uniqueness of bounded fixed points of `PaperLib.ProbabilityTheory.pomdpPolicyBellmanOp`. -/
theorem pomdpPolicyValue_unique [Finite A] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (μ : StdSimplex ℝ S → A) {V : StdSimplex ℝ S → ℝ} (hV : pomdpPolicyBellmanOp K c β μ V = V)
    {M : ℝ} (hM : ∀ b, |V b| ≤ M) : V = pomdpPolicyValue K c β μ :=
  let ⟨Mμ, hMμ⟩ := abs_pomdpPolicyValue_le K c hβ₀ hβ₁ μ
  eq_of_pomdpPolicyBellmanOp_fixedPt K c hβ₀ hβ₁ μ hV
    (pomdpPolicyBellmanOp_pomdpPolicyValue K c hβ₀ hβ₁ μ) (M := M + Mμ) fun b ↦
      (abs_sub _ _).trans (add_le_add (hM b) (hMμ b))

section ComparisonAndGreedy
variable [Fintype A] [Nonempty A]

/-- Superharmonic comparison against any bounded policy fixed point. -/
theorem pomdpOptimalValue_le_of_pomdpPolicyBellmanOp_fixedPt {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (μ : StdSimplex ℝ S → A) {V : StdSimplex ℝ S → ℝ} (hV : pomdpPolicyBellmanOp K c β μ V = V)
    {M : ℝ} (hM : ∀ b, |V b| ≤ M) (b : StdSimplex ℝ S) : pomdpOptimalValue K c β b ≤ V b := by
  let Vstar := pomdpOptimalValue K c β
  have hfp := pomdpBellmanOp_pomdpOptimalValue K c hβ₀ hβ₁
  refine le_of_sub_le_mul_markovExpectationOp
    (IsMarkovExpectationOp.policyTransitionOp (isMarkovExpectationOp_pomdpBeliefExpectationOp K) μ)
    hβ₀ hβ₁ (fun b' ↦ ?_) (M := ‖Vstar‖ + max M 0) (fun b' ↦ ?_) b
  · have hVst : Vstar b' ≤ pomdpPolicyBellmanOp K c β μ Vstar b' :=
      (congr_arg (fun f : StdSimplex ℝ S →ᵇ ℝ ↦ f b') hfp).symm ▸
        pomdpBellmanOp_le_pomdpPolicyBellmanOp K c β μ Vstar b'
    have hVb := congr_fun hV b'
    simp only [pomdpPolicyBellmanOp_apply, ← pomdpBeliefExpectationOp_apply] at hVst hVb
    simp only [policyTransitionOp_apply, map_sub, Pi.sub_apply]
    linarith [mul_sub β (pomdpBeliefExpectationOp K (μ b') Vstar b')
      (pomdpBeliefExpectationOp K (μ b') V b')]
  · exact ((le_abs_self _).trans (abs_sub _ _)).trans
      (add_le_add (Vstar.norm_coe_le_norm b') ((hM b').trans (le_max_left M 0)))

/-- Policy comparison theorem: $V^\ast(b) \le V^\mu(b)$ for every stationary policy $\mu$. -/
theorem pomdpOptimalValue_le_pomdpPolicyValue {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (μ : StdSimplex ℝ S → A) (b : StdSimplex ℝ S) :
    pomdpOptimalValue K c β b ≤ pomdpPolicyValue K c β μ b :=
  let ⟨_, hM⟩ := abs_pomdpPolicyValue_le K c hβ₀ hβ₁ μ
  pomdpOptimalValue_le_of_pomdpPolicyBellmanOp_fixedPt K c hβ₀ hβ₁ μ
    (pomdpPolicyBellmanOp_pomdpPolicyValue K c hβ₀ hβ₁ μ) hM b

/-- Greedy action selector $\mu_V(b) \in \arg\min_{a \in A} Q_V(b, a)$. -/
noncomputable def pomdpGreedyPolicy (β : ℝ) (V : StdSimplex ℝ S →ᵇ ℝ) (b : StdSimplex ℝ S) : A :=
  Classical.choose (exists_action_pomdpBellmanQ_eq K c β V b)

lemma pomdpGreedyPolicy_spec (β : ℝ) (V : StdSimplex ℝ S →ᵇ ℝ) (b : StdSimplex ℝ S) :
    pomdpBellmanQ K c β V b (pomdpGreedyPolicy K c β V b) = pomdpBellmanOp K c β V b :=
  Classical.choose_spec (exists_action_pomdpBellmanQ_eq K c β V b)

/-- Any policy attaining $Q_{V^\ast}(b, \mu(b)) = V^\ast(b)$ achieves $V^\mu = V^\ast$. -/
theorem pomdpPolicyValue_eq_pomdpOptimalValue_of_greedy {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {μ : StdSimplex ℝ S → A} (hgreedy : ∀ b : StdSimplex ℝ S,
      pomdpBellmanQ K c β (pomdpOptimalValue K c β) b (μ b) = pomdpOptimalValue K c β b)
    (b : StdSimplex ℝ S) : pomdpPolicyValue K c β μ b = pomdpOptimalValue K c β b :=
  (congr_fun (pomdpPolicyValue_unique K c hβ₀ hβ₁ μ (funext hgreedy)
    (M := ‖pomdpOptimalValue K c β‖) fun b' ↦ (pomdpOptimalValue K c β).norm_coe_le_norm b')
    b).symm

/-- Optimality of the greedy belief policy induced by $V^\ast$:
$V^{\mu_{V^\ast}}(b) = V^\ast(b)$ for every $b \in \Delta_S$ when $0 \le \beta < 1$. -/
theorem pomdpPolicyValue_pomdpGreedyPolicy_eq {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (b : StdSimplex ℝ S) :
    pomdpPolicyValue K c β (pomdpGreedyPolicy K c β (pomdpOptimalValue K c β)) b =
      pomdpOptimalValue K c β b :=
  pomdpPolicyValue_eq_pomdpOptimalValue_of_greedy K c hβ₀ hβ₁
    (fun b' ↦ by rw [pomdpGreedyPolicy_spec, pomdpBellmanOp_pomdpOptimalValue K c hβ₀ hβ₁]) b

end ComparisonAndGreedy
end BeliefPolicyEvaluation
section BeliefConcavity

/-- Belief-concavity on `Convexity.StdSimplex ℝ S`:
$(1 - t)V(b_1) + t V(b_2) \le V((1 - t)b_1 + t b_2)$ for $b_1, b_2 \in \Delta_S$, $t \in [0, 1]$. -/
def IsBeliefConcave {S : Type*} (V : StdSimplex ℝ S → ℝ) : Prop :=
  ∀ (b₁ b₂ : StdSimplex ℝ S) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
    (1 - t) * V b₁ + t * V b₂ ≤ V (stdSimplexMix b₁ b₂ t ht0 ht1)

lemma isBeliefConcave_def {S : Type*} (V : StdSimplex ℝ S → ℝ) :
    IsBeliefConcave V = ∀ (b₁ b₂ : StdSimplex ℝ S) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      (1 - t) * V b₁ + t * V b₂ ≤ V (stdSimplexMix b₁ b₂ t ht0 ht1) := by rfl

@[grind =] lemma isBeliefConcave_iff {S : Type*} {V : StdSimplex ℝ S → ℝ} :
    IsBeliefConcave V ↔ ∀ (b₁ b₂ : StdSimplex ℝ S) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      (1 - t) * V b₁ + t * V b₂ ≤ V (stdSimplexMix b₁ b₂ t ht0 ht1) := by rfl

lemma isBeliefConcave_const {S : Type*} (r : ℝ) :
    IsBeliefConcave (fun _ : StdSimplex ℝ S ↦ r) := fun _ _ _ _ _ ↦ by linarith

/-- The finite pointwise minimum of belief-concave functions is belief-concave. -/
theorem IsBeliefConcave.inf' {S ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {f : ι → StdSimplex ℝ S → ℝ} (hf : ∀ i ∈ I, IsBeliefConcave (f i)) :
    IsBeliefConcave (fun b ↦ I.inf' hI (fun i ↦ f i b)) := fun b₁ b₂ t ht0 ht1 ↦
  Finset.le_inf' hI _ fun i hi ↦ (add_le_add (mul_le_mul_of_nonneg_left
    (Finset.inf'_le (f · b₁) hi) (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left (Finset.inf'_le (f · b₂) hi) ht0)).trans (hf i hi b₁ b₂ t ht0 ht1)

private lemma isBeliefConcave_pomdpBeliefStep {S A O : Type*} [Fintype S] [Fintype O]
    (K : S → A → PMF (S × O)) (a : A) {V : StdSimplex ℝ S → ℝ} (hV : IsBeliefConcave V) :
    IsBeliefConcave (fun b ↦ pomdpBeliefStep K a V b) := by
  intro b₁ b₂ t ht0 ht1; let b := stdSimplexMix b₁ b₂ t ht0 ht1
  simp only [pomdpBeliefStep_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun o _ ↦ ?_
  set p := pomdpObsProb K b a o; set p₁ := pomdpObsProb K b₁ a o; set p₂ := pomdpObsProb K b₂ a o
  have hp_mix : p = (1 - t) * p₁ + t * p₂ := pomdpObsProb_stdSimplexMix K b₁ b₂ ht0 ht1 a o
  rcases (pomdpObsProb_nonneg K b a o).lt_or_eq with hpos | hzero
  · set θ := t * p₂ / p
    have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg ht0 (pomdpObsProb_nonneg K b₂ a o)) hpos.le
    have hθ1 : θ ≤ 1 := div_le_one_of_le₀
      (mul_pomdpObsProb_le_pomdpObsProb_stdSimplexMix K b₁ b₂ ht0 ht1 a o) hpos.le
    have hconc := mul_le_mul_of_nonneg_left
      (hV (pomdpBayesUpdate K b₁ a o) (pomdpBayesUpdate K b₂ a o) θ hθ0 hθ1) hpos.le
    rw [← pomdpBayesUpdate_stdSimplexMix K b₁ b₂ ht0 ht1 a o hpos] at hconc
    have hpθ : p * θ = t * p₂ := mul_div_cancel₀ _ hpos.ne'
    have hp1θ : p * (1 - θ) = (1 - t) * p₁ := by
      dsimp [θ]; rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne', hp_mix]; ring
    calc (1 - t) * (p₁ * V (pomdpBayesUpdate K b₁ a o)) + t * (p₂ * V (pomdpBayesUpdate K b₂ a o))
        = (p * (1 - θ)) * V (pomdpBayesUpdate K b₁ a o) +
            (p * θ) * V (pomdpBayesUpdate K b₂ a o) := by rw [hp1θ, hpθ, mul_assoc, mul_assoc]
      _ = p * ((1 - θ) * V (pomdpBayesUpdate K b₁ a o) +
            θ * V (pomdpBayesUpdate K b₂ a o)) := by ring
      _ ≤ p * V (pomdpBayesUpdate K b a o) := hconc
  · have ha0 : 0 ≤ (1 - t) * p₁ := mul_nonneg (sub_nonneg.mpr ht1) (pomdpObsProb_nonneg K b₁ a o)
    have hb0 : 0 ≤ t * p₂ := mul_nonneg ht0 (pomdpObsProb_nonneg K b₂ a o)
    rw [show (1 - t) * (p₁ * V (pomdpBayesUpdate K b₁ a o)) +
        t * (p₂ * V (pomdpBayesUpdate K b₂ a o)) = 0 by
      rw [← mul_assoc, ← mul_assoc, show (1 - t) * p₁ = 0 by linarith,
        show t * p₂ = 0 by linarith, zero_mul, zero_mul, add_zero]]
    change 0 ≤ pomdpObsProb K b a o * V (pomdpBayesUpdate K b a o); rw [← hzero, zero_mul]
section BellmanConcavity
variable {S A O : Type*} [Fintype S] [Fintype A] [Nonempty A] [Fintype O]
  (K : S → A → PMF (S × O)) (c : S → A → ℝ)

/-- Preservation of belief-concavity under `PaperLib.ProbabilityTheory.pomdpBellmanOp`
($0 \le \beta$). -/
theorem isBeliefConcave_pomdpBellmanOp {β : ℝ} (hβ₀ : 0 ≤ β) {V : StdSimplex ℝ S →ᵇ ℝ}
    (hV : IsBeliefConcave (V : StdSimplex ℝ S → ℝ)) :
    IsBeliefConcave (pomdpBellmanOp K c β V : StdSimplex ℝ S → ℝ) :=
  IsBeliefConcave.inf' Finset.univ_nonempty fun a _ b₁ b₂ t ht0 ht1 ↦ by
    have hcost := pomdpBeliefCost_stdSimplexMix c b₁ b₂ ht0 ht1 a
    have hstep := mul_le_mul_of_nonneg_left
      (isBeliefConcave_pomdpBeliefStep K a hV b₁ b₂ t ht0 ht1) hβ₀
    simp only [pomdpBellmanQ_apply]; linarith

/-- Preservation of belief-concavity along iterates $\mathcal{T}^n V_0$ when $0 \le \beta$. -/
theorem isBeliefConcave_iterate_pomdpBellmanOp {β : ℝ} (hβ₀ : 0 ≤ β) {V₀ : StdSimplex ℝ S →ᵇ ℝ}
    (hV₀ : IsBeliefConcave (V₀ : StdSimplex ℝ S → ℝ)) (n : ℕ) :
    IsBeliefConcave ((pomdpBellmanOp K c β)^[n] V₀ : StdSimplex ℝ S → ℝ) :=
  Nat.rec hV₀ (fun _ ih ↦ by
    rw [Function.iterate_succ_apply']; exact isBeliefConcave_pomdpBellmanOp K c hβ₀ ih) n

/-- Belief-concavity of `PaperLib.ProbabilityTheory.pomdpOptimalValue` when $0 \le \beta < 1$. -/
theorem isBeliefConcave_pomdpOptimalValue {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    IsBeliefConcave (pomdpOptimalValue K c β : StdSimplex ℝ S → ℝ) := fun b₁ b₂ t ht0 ht1 ↦ by
  have hpt : ∀ b : StdSimplex ℝ S, Tendsto (fun n : ℕ ↦ ((pomdpBellmanOp K c β)^[n] 0) b)
      atTop (𝓝 (pomdpOptimalValue K c β b)) := fun b ↦
    ((BoundedContinuousFunction.evalCLM ℝ b).continuous.tendsto _).comp
      (tendsto_iterate_pomdpBellmanOp K c hβ₀ hβ₁ 0)
  exact le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := 1 - t).mul (hpt b₁)).add
      (tendsto_const_nhds (x := t).mul (hpt b₂)))
    (hpt (stdSimplexMix b₁ b₂ t ht0 ht1))
    (Eventually.of_forall fun n ↦ isBeliefConcave_iterate_pomdpBellmanOp K c hβ₀
      (isBeliefConcave_const 0) n b₁ b₂ t ht0 ht1)

end BellmanConcavity
end BeliefConcavity
section AlphaVectorsAndSondik
variable {S A O : Type*} [Fintype S]

/-- Piecewise-linear concave value function
$V_\Gamma(b) = \min_{\alpha \in \Gamma} \sum_{s \in S} b(s)\,\alpha(s)$. -/
noncomputable def alphaEval (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty) (b : StdSimplex ℝ S) : ℝ :=
  Γ.inf' hΓ (fun α ↦ ∑ s : S, b.weights s * α s)

lemma alphaEval_def (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty) (b : StdSimplex ℝ S) :
    alphaEval Γ hΓ b = Γ.inf' hΓ (fun α ↦ ∑ s : S, b.weights s * α s) := by rfl

@[simp, grind =]
lemma alphaEval_apply (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty) (b : StdSimplex ℝ S) :
    alphaEval Γ hΓ b = Γ.inf' hΓ (fun α ↦ ∑ s : S, b.weights s * α s) := by rfl

lemma alphaEval_le {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) {α : S → ℝ} (hα : α ∈ Γ)
    (b : StdSimplex ℝ S) : alphaEval Γ hΓ b ≤ ∑ s : S, b.weights s * α s := Finset.inf'_le _ hα

lemma exists_mem_alphaEval_eq (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty) (b : StdSimplex ℝ S) :
    ∃ α ∈ Γ, alphaEval Γ hΓ b = ∑ s : S, b.weights s * α s :=
  Finset.exists_mem_eq_inf' hΓ (fun α ↦ ∑ s : S, b.weights s * α s)

lemma alphaEval_mono_subset {Γ₁ Γ₂ : Finset (S → ℝ)} (hΓ₁ : Γ₁.Nonempty) (hΓ₂ : Γ₂.Nonempty)
    (hsub : Γ₁ ⊆ Γ₂) (b : StdSimplex ℝ S) : alphaEval Γ₂ hΓ₂ b ≤ alphaEval Γ₁ hΓ₁ b :=
  Finset.le_inf' hΓ₁ _ fun _ hα ↦ alphaEval_le hΓ₂ (hsub hα) b

lemma alphaEval_singleton_zero (b : StdSimplex ℝ S) :
    alphaEval ({0} : Finset (S → ℝ)) (Finset.singleton_nonempty 0) b = 0 := by simp

/-- Continuity of $b \mapsto V_\Gamma(b)$ on `Convexity.StdSimplex ℝ S`. -/
theorem continuous_alphaEval (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty) :
    Continuous (alphaEval Γ hΓ) :=
  Continuous.finset_inf'_apply hΓ fun _ _ ↦ continuous_finsetSum _ fun s _ ↦
    (StdSimplex.continuous_weights_apply ℝ s).mul continuous_const

/-- Bounded continuous $\alpha$-vector value function $V_\Gamma \in \Delta_S \to_b \mathbb{R}$. -/
noncomputable def alphaEvalBCF (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty) : StdSimplex ℝ S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨alphaEval Γ hΓ, continuous_alphaEval Γ hΓ⟩

lemma alphaEvalBCF_def (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty) : alphaEvalBCF Γ hΓ =
    BoundedContinuousFunction.mkOfCompact ⟨alphaEval Γ hΓ, continuous_alphaEval Γ hΓ⟩ := by rfl

@[simp, grind =] lemma alphaEvalBCF_apply (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty)
    (b : StdSimplex ℝ S) : alphaEvalBCF Γ hΓ b = alphaEval Γ hΓ b := by rfl

@[simp] lemma alphaEvalBCF_singleton_zero : alphaEvalBCF ({0} : Finset (S → ℝ))
    (Finset.singleton_nonempty 0) = (0 : StdSimplex ℝ S →ᵇ ℝ) := by ext b; simp

/-- Belief-concavity of $V_\Gamma$ for every finite nonempty $\Gamma \subseteq \mathbb{R}^S$. -/
theorem isBeliefConcave_alphaEval (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty) :
    IsBeliefConcave (alphaEval Γ hΓ) :=
  IsBeliefConcave.inf' hΓ fun _ _ _ _ _ _ _ ↦ by
    simp only [stdSimplexMix_weights_apply, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]; exact le_rfl

section SondikBackup
variable [Fintype O] (K : S → A → PMF (S × O)) (c : S → A → ℝ)

/-- Backed-up $\alpha$-vector
$g_{a, f}(s) = c(s, a) + \beta \sum_{o \in O} \sum_{s' \in S} K(s', o \mid s, a)\,f(o)(s')$. -/
noncomputable def alphaBackupVec (β : ℝ) (a : A) (f : O → (S → ℝ)) (s : S) : ℝ :=
  c s a + β * ∑ o : O, ∑ s' : S, (K s a (s', o)).toReal * f o s'

lemma alphaBackupVec_def (β : ℝ) (a : A) (f : O → (S → ℝ)) : alphaBackupVec K c β a f =
    fun s ↦ c s a + β * ∑ o : O, ∑ s' : S, (K s a (s', o)).toReal * f o s' := by rfl

@[simp, grind =] lemma alphaBackupVec_apply (β : ℝ) (a : A) (f : O → (S → ℝ)) (s : S) :
    alphaBackupVec K c β a f s =
      c s a + β * ∑ o : O, ∑ s' : S, (K s a (s', o)).toReal * f o s' := by rfl

private lemma sum_weights_mul_alphaBackupVec (β : ℝ) (b : StdSimplex ℝ S) (a : A)
    (f : O → (S → ℝ)) : ∑ s : S, b.weights s * alphaBackupVec K c β a f s = pomdpBeliefCost c b a +
      β * ∑ o : O, pomdpObsProb K b a o *
        ∑ s' : S, (pomdpBayesUpdate K b a o).weights s' * f o s' := by
  calc ∑ s : S, b.weights s * alphaBackupVec K c β a f s
      = pomdpBeliefCost c b a +
          β * ∑ o : O, ∑ s' : S, (∑ s : S, b.weights s * (K s a (s', o)).toReal) * f o s' := by
        simp only [alphaBackupVec_apply, mul_add, Finset.sum_add_distrib, pomdpBeliefCost_apply,
          Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [Finset.sum_comm]; simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    _ = _ := by
        congr 2; refine Finset.sum_congr rfl fun o _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [← mul_assoc, pomdpObsProb_mul_pomdpBayesUpdate_weights, pomdpUnnormBelief_apply]

private lemma abs_alphaBackupVec_le {β cMax M : ℝ} (hβ₀ : 0 ≤ β) (hc : ∀ s a, |c s a| ≤ cMax)
    (a : A) {f : O → (S → ℝ)} (hf : ∀ o s', |f o s'| ≤ M) (s : S) :
    |alphaBackupVec K c β a f s| ≤ cMax + β * M := by
  have hsum_K : ∑ o : O, ∑ s' : S, (K s a (s', o)).toReal = 1 := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun p : S × O ↦ (K s a p).toReal)]
    simpa only [PMF.toProbDist_apply] using (K s a).isProbDist_toProbDist.sum_eq_one
  have htail : |∑ o : O, ∑ s' : S, (K s a (s', o)).toReal * f o s'| ≤ M := by
    calc |∑ o : O, ∑ s' : S, (K s a (s', o)).toReal * f o s'|
        ≤ ∑ o : O, ∑ s' : S, |(K s a (s', o)).toReal * f o s'| := (Finset.abs_sum_le_sum_abs _ _
          ).trans (Finset.sum_le_sum fun o _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ o : O, ∑ s' : S, (K s a (s', o)).toReal * M := Finset.sum_le_sum fun o _ ↦
          Finset.sum_le_sum fun s' _ ↦ by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hf o s') ENNReal.toReal_nonneg
      _ = M := by simp_rw [← Finset.sum_mul]; rw [hsum_K, one_mul]
  rw [alphaBackupVec_apply]; refine (abs_add_le _ _).trans (add_le_add (hc s a) ?_)
  rw [abs_mul, abs_of_nonneg hβ₀]; exact mul_le_mul_of_nonneg_left htail hβ₀
variable [Fintype A]

/-- Sondik exact $\alpha$-vector backup set
$\mathrm{Backup}(\Gamma) = \{g_{a, f} : a \in A, f \in \Gamma^O\}$. -/
noncomputable def alphaBackup (β : ℝ) (Γ : Finset (S → ℝ)) : Finset (S → ℝ) := by
  classical
  exact (Finset.univ ×ˢ Fintype.piFinset fun _ : O ↦ Γ).image
    fun p : A × (O → S → ℝ) ↦ alphaBackupVec K c β p.1 p.2

lemma alphaBackup_def (β : ℝ) (Γ : Finset (S → ℝ)) : alphaBackup K c β Γ = by
    classical
    exact (Finset.univ ×ˢ Fintype.piFinset fun _ : O ↦ Γ).image
      fun p : A × (O → S → ℝ) ↦ alphaBackupVec K c β p.1 p.2 := by rfl

@[grind =]
lemma mem_alphaBackup_iff (β : ℝ) (Γ : Finset (S → ℝ)) {α : S → ℝ} : α ∈ alphaBackup K c β Γ ↔
    ∃ a : A, ∃ f : O → (S → ℝ), (∀ o : O, f o ∈ Γ) ∧ alphaBackupVec K c β a f = α := by
  classical
  rw [alphaBackup_def, Finset.mem_image]
  exact ⟨fun ⟨⟨a, f⟩, h, e⟩ ↦ ⟨a, f, (Finset.mem_product.mp h).2 |> Fintype.mem_piFinset.mp, e⟩,
    fun ⟨a, f, hf, e⟩ ↦ ⟨(a, f), Finset.mem_product.mpr
      ⟨Finset.mem_univ a, Fintype.mem_piFinset.mpr hf⟩, e⟩⟩

private lemma abs_mem_alphaBackup_le {β cMax M : ℝ} (hβ₀ : 0 ≤ β) (hc : ∀ s a, |c s a| ≤ cMax)
    {Γ : Finset (S → ℝ)} (hM : ∀ α ∈ Γ, ∀ s, |α s| ≤ M) {α : S → ℝ}
    (hα : α ∈ alphaBackup K c β Γ) (s : S) : |α s| ≤ cMax + β * M :=
  let ⟨a, f, hf, e⟩ := (mem_alphaBackup_iff K c β Γ).mp hα
  e ▸ abs_alphaBackupVec_le K c hβ₀ hc a (fun o s' ↦ hM (f o) (hf o) s') s

/-- Finite-horizon exact Sondik $\alpha$-vector sequence $\Gamma_0 = \{0\}$,
$\Gamma_{n+1} = \mathrm{Backup}(\Gamma_n)$. -/
noncomputable def exactAlphaSet (β : ℝ) : ℕ → Finset (S → ℝ)
  | 0 => {0}
  | n + 1 => alphaBackup K c β (exactAlphaSet β n)

@[simp, grind =] lemma exactAlphaSet_zero (β : ℝ) : exactAlphaSet K c β 0 = {0} := by rfl

@[simp, grind =] lemma exactAlphaSet_succ (β : ℝ) (n : ℕ) :
    exactAlphaSet K c β (n + 1) = alphaBackup K c β (exactAlphaSet K c β n) := by rfl

variable [Nonempty A]

/-- Nonemptiness of `PaperLib.ProbabilityTheory.alphaBackup` when $\Gamma$ and $A$ are nonempty. -/
lemma alphaBackup_nonempty (β : ℝ) {Γ : Finset (S → ℝ)} (hΓ : Γ.Nonempty) :
    (alphaBackup K c β Γ).Nonempty :=
  let ⟨a⟩ := ‹Nonempty A›; let ⟨α₀, hα₀⟩ := hΓ
  ⟨alphaBackupVec K c β a (fun _ ↦ α₀),
    (mem_alphaBackup_iff K c β Γ).mpr ⟨a, fun _ ↦ α₀, fun _ ↦ hα₀, rfl⟩⟩

/-- Sondik's piecewise-linear concavity theorem: for $0 \le \beta$ and finite nonempty
$\Gamma \subseteq \mathbb{R}^S$, $(\mathcal{T} V_\Gamma)(b) = V_{\mathrm{Backup}(\Gamma)}(b)$. -/
theorem pomdpBellmanOp_alphaEvalBCF_eq {β : ℝ} (hβ₀ : 0 ≤ β) (Γ : Finset (S → ℝ))
    (hΓ : Γ.Nonempty) (b : StdSimplex ℝ S) : pomdpBellmanOp K c β (alphaEvalBCF Γ hΓ) b =
      alphaEval (alphaBackup K c β Γ) (alphaBackup_nonempty K c β hΓ) b := by
  refine le_antisymm ?_ ?_
  · rw [alphaEval_apply]; refine Finset.le_inf' (alphaBackup_nonempty K c β hΓ) _ fun α hα ↦ ?_
    obtain ⟨a, f, hf, rfl⟩ := (mem_alphaBackup_iff K c β Γ).mp hα
    refine (pomdpBellmanOp_le_pomdpBellmanQ K c β (alphaEvalBCF Γ hΓ) b a).trans ?_
    rw [pomdpBellmanQ_apply, pomdpBeliefStep_apply, sum_weights_mul_alphaBackupVec]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ ↦
      mul_le_mul_of_nonneg_left (alphaEval_le hΓ (hf o) _) (pomdpObsProb_nonneg K b a o)) hβ₀)
  · rw [pomdpBellmanOp_apply]; refine Finset.le_inf' Finset.univ_nonempty _ fun a _ ↦ ?_
    choose f hf_mem hf_eq using fun o : O ↦ exists_mem_alphaEval_eq Γ hΓ (pomdpBayesUpdate K b a o)
    refine (alphaEval_le (alphaBackup_nonempty K c β hΓ)
      ((mem_alphaBackup_iff K c β Γ).mpr ⟨a, f, hf_mem, rfl⟩) b).trans_eq ?_
    rw [sum_weights_mul_alphaBackupVec, pomdpBellmanQ_apply, pomdpBeliefStep_apply]
    congr 2; exact Finset.sum_congr rfl fun o _ ↦ by rw [alphaEvalBCF_apply, hf_eq o]

lemma exactAlphaSet_nonempty (β : ℝ) (n : ℕ) : (exactAlphaSet K c β n).Nonempty :=
  Nat.rec (Finset.singleton_nonempty 0) (fun _ ih ↦ alphaBackup_nonempty K c β ih) n

/-- Finite-horizon Sondik PWLC representation: $(\mathcal{T}^n 0)(b) = V_{\Gamma_n}(b)$ for
$0 \le \beta$. -/
theorem iterate_pomdpBellmanOp_zero_eq_alphaEval {β : ℝ} (hβ₀ : 0 ≤ β) (n : ℕ)
    (b : StdSimplex ℝ S) : ((pomdpBellmanOp K c β)^[n] 0) b =
      alphaEval (exactAlphaSet K c β n) (exactAlphaSet_nonempty K c β n) b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      show (pomdpBellmanOp K c β)^[n] 0 = alphaEvalBCF (exactAlphaSet K c β n)
        (exactAlphaSet_nonempty K c β n) from BoundedContinuousFunction.ext ih,
      pomdpBellmanOp_alphaEvalBCF_eq K c hβ₀]; rfl

end SondikBackup
end AlphaVectorsAndSondik
section PointBasedValueIteration
private lemma nonempty_univ_of_stdSimplex {S : Type*} [Fintype S] (b : StdSimplex ℝ S) :
    (Finset.univ : Finset S).Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := b.total_of_fintype; simp [h] at h1
variable {S A O : Type*} [Fintype S] [Fintype A] [Nonempty A] [Fintype O]
  (K : S → A → PMF (S × O)) (c : S → A → ℝ)

/-- Point-based backup selector at belief $b \in \Delta_S$ returning an $\alpha$-vector in
$\mathrm{Backup}(\Gamma)$ attaining $V_{\mathrm{Backup}(\Gamma)}(b)$. -/
noncomputable def pbviSelectAlpha (β : ℝ) (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty)
    (b : StdSimplex ℝ S) : S → ℝ :=
  Classical.choose
    (exists_mem_alphaEval_eq (alphaBackup K c β Γ) (alphaBackup_nonempty K c β hΓ) b)

lemma pbviSelectAlpha_mem (β : ℝ) (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty) (b : StdSimplex ℝ S) :
    pbviSelectAlpha K c β Γ hΓ b ∈ alphaBackup K c β Γ :=
  (Classical.choose_spec
    (exists_mem_alphaEval_eq (alphaBackup K c β Γ) (alphaBackup_nonempty K c β hΓ) b)).1

lemma pbviSelectAlpha_dot_eq (β : ℝ) (Γ : Finset (S → ℝ)) (hΓ : Γ.Nonempty)
    (b : StdSimplex ℝ S) : ∑ s : S, b.weights s * pbviSelectAlpha K c β Γ hΓ b s =
      alphaEval (alphaBackup K c β Γ) (alphaBackup_nonempty K c β hΓ) b :=
  (Classical.choose_spec
    (exists_mem_alphaEval_eq (alphaBackup K c β Γ) (alphaBackup_nonempty K c β hΓ) b)).2.symm

/-- Point-based value iteration (PBVI) backup set $\mathrm{PBVI}(\Gamma, B)$. -/
noncomputable def pbviAlphaBackup (β : ℝ) (B : Finset (StdSimplex ℝ S)) (Γ : Finset (S → ℝ)) :
    Finset (S → ℝ) := by
  classical
  exact if hΓ : Γ.Nonempty then B.image (pbviSelectAlpha K c β Γ hΓ) else ∅

lemma pbviAlphaBackup_def (β : ℝ) (B : Finset (StdSimplex ℝ S)) (Γ : Finset (S → ℝ)) :
    pbviAlphaBackup K c β B Γ = by
      classical
      exact if hΓ : Γ.Nonempty then B.image (pbviSelectAlpha K c β Γ hΓ) else ∅ := by rfl

@[grind =] lemma mem_pbviAlphaBackup_iff (β : ℝ) (B : Finset (StdSimplex ℝ S))
    (Γ : Finset (S → ℝ)) {α : S → ℝ} : α ∈ pbviAlphaBackup K c β B Γ ↔
      ∃ hΓ : Γ.Nonempty, ∃ b ∈ B, pbviSelectAlpha K c β Γ hΓ b = α := by
  classical
  rw [pbviAlphaBackup_def]; split_ifs with hΓ
  · rw [Finset.mem_image]; exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨hΓ, b, hb, h⟩, fun ⟨_, b, hb, h⟩ ↦ ⟨b, hb, h⟩⟩
  · simp [hΓ]

lemma pbviAlphaBackup_subset_alphaBackup (β : ℝ) (B : Finset (StdSimplex ℝ S))
    (Γ : Finset (S → ℝ)) : pbviAlphaBackup K c β B Γ ⊆ alphaBackup K c β Γ := fun _ hα ↦
  let ⟨hΓ, b, _, e⟩ := (mem_pbviAlphaBackup_iff K c β B Γ).mp hα
  e ▸ pbviSelectAlpha_mem K c β Γ hΓ b

/-- Nonemptiness of `PaperLib.ProbabilityTheory.pbviAlphaBackup` when $B$ and $\Gamma$ are
nonempty. -/
lemma pbviAlphaBackup_nonempty (β : ℝ) {B : Finset (StdSimplex ℝ S)} {Γ : Finset (S → ℝ)}
    (hB : B.Nonempty) (hΓ : Γ.Nonempty) : (pbviAlphaBackup K c β B Γ).Nonempty :=
  let ⟨b, hb⟩ := hB
  ⟨pbviSelectAlpha K c β Γ hΓ b, (mem_pbviAlphaBackup_iff K c β B Γ).mpr ⟨hΓ, b, hb, rfl⟩⟩

/-- Iterated PBVI $\alpha$-vector sequence $\Gamma_0^{\mathrm{PBVI}} = \{0\}$,
$\Gamma_{n+1}^{\mathrm{PBVI}} = \mathrm{PBVI}(\Gamma_n^{\mathrm{PBVI}}, B)$. -/
noncomputable def pbviAlphaSet (β : ℝ) (B : Finset (StdSimplex ℝ S)) : ℕ → Finset (S → ℝ)
  | 0 => {0}
  | n + 1 => pbviAlphaBackup K c β B (pbviAlphaSet β B n)

@[simp, grind =]
lemma pbviAlphaSet_zero (β : ℝ) (B : Finset (StdSimplex ℝ S)) :
    pbviAlphaSet K c β B 0 = {0} := by rfl

@[simp, grind =] lemma pbviAlphaSet_succ (β : ℝ) (B : Finset (StdSimplex ℝ S)) (n : ℕ) :
    pbviAlphaSet K c β B (n + 1) = pbviAlphaBackup K c β B (pbviAlphaSet K c β B n) := by rfl

lemma pbviAlphaSet_nonempty (β : ℝ) {B : Finset (StdSimplex ℝ S)} (hB : B.Nonempty) (n : ℕ) :
    (pbviAlphaSet K c β B n).Nonempty :=
  Nat.rec (Finset.singleton_nonempty 0) (fun _ ih ↦ pbviAlphaBackup_nonempty K c β hB ih) n

/-- Global upper dominance $(\mathcal{T} V_\Gamma)(b) \le V_{\mathrm{PBVI}(\Gamma, B)}(b)$. -/
theorem pomdpBellmanOp_le_alphaEval_pbviAlphaBackup {β : ℝ} (hβ₀ : 0 ≤ β)
    {B : Finset (StdSimplex ℝ S)} {Γ : Finset (S → ℝ)} (hB : B.Nonempty) (hΓ : Γ.Nonempty)
    (b : StdSimplex ℝ S) : pomdpBellmanOp K c β (alphaEvalBCF Γ hΓ) b ≤
      alphaEval (pbviAlphaBackup K c β B Γ) (pbviAlphaBackup_nonempty K c β hB hΓ) b := by
  rw [pomdpBellmanOp_alphaEvalBCF_eq K c hβ₀]
  exact alphaEval_mono_subset (pbviAlphaBackup_nonempty K c β hB hΓ)
    (alphaBackup_nonempty K c β hΓ) (pbviAlphaBackup_subset_alphaBackup K c β B Γ) b

/-- PBVI exactness at every sample belief $b \in B$:
$V_{\mathrm{PBVI}(\Gamma, B)}(b) = (\mathcal{T} V_\Gamma)(b)$. -/
theorem alphaEval_pbviAlphaBackup_eq_of_mem {β : ℝ} (hβ₀ : 0 ≤ β)
    {B : Finset (StdSimplex ℝ S)} {Γ : Finset (S → ℝ)} (hB : B.Nonempty) (hΓ : Γ.Nonempty)
    {b : StdSimplex ℝ S} (hb : b ∈ B) :
    alphaEval (pbviAlphaBackup K c β B Γ) (pbviAlphaBackup_nonempty K c β hB hΓ) b =
      pomdpBellmanOp K c β (alphaEvalBCF Γ hΓ) b :=
  le_antisymm ((alphaEval_le (pbviAlphaBackup_nonempty K c β hB hΓ)
      ((mem_pbviAlphaBackup_iff K c β B Γ).mpr ⟨hΓ, b, hb, rfl⟩) b).trans_eq
      (by rw [pbviSelectAlpha_dot_eq, pomdpBellmanOp_alphaEvalBCF_eq K c hβ₀]))
    (pomdpBellmanOp_le_alphaEval_pbviAlphaBackup K c hβ₀ hB hΓ b)

/-- Finite-horizon upper bound $(\mathcal{T}^n 0)(b) \le V^{\mathrm{PBVI}}_n(b)$. -/
theorem iterate_pomdpBellmanOp_zero_le_pbvi {β : ℝ} (hβ₀ : 0 ≤ β)
    {B : Finset (StdSimplex ℝ S)} (hB : B.Nonempty) (n : ℕ) (b : StdSimplex ℝ S) :
    ((pomdpBellmanOp K c β)^[n] 0) b ≤
      alphaEval (pbviAlphaSet K c β B n) (pbviAlphaSet_nonempty K c β hB n) b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (pomdpBellmanOp_mono K c hβ₀ ih b).trans
      (pomdpBellmanOp_le_alphaEval_pbviAlphaBackup K c hβ₀ hB
        (pbviAlphaSet_nonempty K c β hB n) b)

/-- Upper-bound invariance of PBVI:
$V^\ast \le V_\Gamma \implies V^\ast \le V_{\mathrm{PBVI}(\Gamma, B)}$. -/
theorem pomdpOptimalValue_le_alphaEval_pbviAlphaBackup {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {B : Finset (StdSimplex ℝ S)} {Γ : Finset (S → ℝ)} (hB : B.Nonempty) (hΓ : Γ.Nonempty)
    (hup : ∀ b : StdSimplex ℝ S, pomdpOptimalValue K c β b ≤ alphaEvalBCF Γ hΓ b)
    (b : StdSimplex ℝ S) : pomdpOptimalValue K c β b ≤
      alphaEval (pbviAlphaBackup K c β B Γ) (pbviAlphaBackup_nonempty K c β hB hΓ) b :=
  ((congr_arg (fun f : StdSimplex ℝ S →ᵇ ℝ ↦ f b)
    (pomdpBellmanOp_pomdpOptimalValue K c hβ₀ hβ₁)).symm.le.trans
    (pomdpBellmanOp_mono K c hβ₀ hup b)).trans
    (pomdpBellmanOp_le_alphaEval_pbviAlphaBackup K c hβ₀ hB hΓ b)

/-- One-step PBVI $\ell^1$-covering error bound:
$V_{\mathrm{PBVI}(\Gamma, B)}(b) - (\mathcal{T} V_\Gamma)(b) \le 2(c_{\max}+\beta M)\varepsilon$. -/
theorem alphaEval_pbviAlphaBackup_sub_pomdpBellmanOp_le {β cMax M ε : ℝ} (hβ₀ : 0 ≤ β)
    (hc : ∀ s a, |c s a| ≤ cMax) {B : Finset (StdSimplex ℝ S)} {Γ : Finset (S → ℝ)}
    (hB : B.Nonempty) (hΓ : Γ.Nonempty) (hM : ∀ α ∈ Γ, ∀ s, |α s| ≤ M)
    (hε : ∀ b : StdSimplex ℝ S, ∃ b' ∈ B, (∑ s : S, |b.weights s - b'.weights s|) ≤ ε)
    (b : StdSimplex ℝ S) : alphaEval (pbviAlphaBackup K c β B Γ)
        (pbviAlphaBackup_nonempty K c β hB hΓ) b - pomdpBellmanOp K c β (alphaEvalBCF Γ hΓ) b ≤
      2 * (cMax + β * M) * ε := by
  obtain ⟨b', hb', hdist⟩ := hε b
  obtain ⟨αStar, hαStar_mem, hαStar_eq⟩ :=
    exists_mem_alphaEval_eq (alphaBackup K c β Γ) (alphaBackup_nonempty K c β hΓ) b
  let α' := pbviSelectAlpha K c β Γ hΓ b'
  have hbound_Star := abs_mem_alphaBackup_le K c hβ₀ hc hM hαStar_mem
  have hbound_p := abs_mem_alphaBackup_le K c hβ₀ hc hM (pbviSelectAlpha_mem K c β Γ hΓ b')
  obtain ⟨s₀, _⟩ := nonempty_univ_of_stdSimplex b
  have hCM0 : 0 ≤ cMax + β * M := (abs_nonneg _).trans (hbound_Star s₀)
  have hle1 := alphaEval_le (pbviAlphaBackup_nonempty K c β hB hΓ)
    ((mem_pbviAlphaBackup_iff K c β B Γ).mpr ⟨hΓ, b', hb', rfl⟩) b
  have hle2 : ∑ s : S, b'.weights s * α' s ≤ ∑ s : S, b'.weights s * αStar s :=
    (pbviSelectAlpha_dot_eq K c β Γ hΓ b').le.trans
      (alphaEval_le (alphaBackup_nonempty K c β hΓ) hαStar_mem b')
  calc alphaEval (pbviAlphaBackup K c β B Γ) (pbviAlphaBackup_nonempty K c β hB hΓ) b -
        pomdpBellmanOp K c β (alphaEvalBCF Γ hΓ) b
      ≤ ((∑ s : S, b.weights s * α' s) - (∑ s : S, b'.weights s * α' s)) +
          ((∑ s : S, b'.weights s * αStar s) - (∑ s : S, b.weights s * αStar s)) := by
        rw [pomdpBellmanOp_alphaEvalBCF_eq K c hβ₀, hαStar_eq]; linarith
    _ = ∑ s : S, (b.weights s - b'.weights s) * (α' s - αStar s) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ ≤ ∑ s : S, |b.weights s - b'.weights s| * (2 * (cMax + β * M)) := Finset.sum_le_sum fun s _ ↦
        (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (by linarith [hbound_p s, hbound_Star s])) (abs_nonneg _)))
    _ ≤ 2 * (cMax + β * M) * ε := by
        rw [← Finset.sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hdist (by positivity)

private lemma abs_mem_pbviAlphaSet_le {β cMax : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hc : ∀ s a, |c s a| ≤ cMax) (hcMax0 : 0 ≤ cMax) (B : Finset (StdSimplex ℝ S)) (n : ℕ) :
    ∀ α ∈ pbviAlphaSet K c β B n, ∀ s : S, |α s| ≤ cMax / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  induction n with
  | zero => intro α hα s; simp only [pbviAlphaSet_zero, Finset.mem_singleton] at hα; subst hα
            simpa only [Pi.zero_apply, abs_zero] using div_nonneg hcMax0 h1β.le
  | succ n ih =>
    intro α hα s
    have hid : cMax + β * (cMax / (1 - β)) = cMax / (1 - β) := by field_simp [h1β.ne']; ring
    exact (abs_mem_alphaBackup_le K c hβ₀ hc ih
      (pbviAlphaBackup_subset_alphaBackup K c β B _ hα) s).trans_eq hid

/-- Pineau--Gordon--Thrun global PBVI approximation bound:
$\|V_n^{\mathrm{PBVI}} - V^\ast\|_\infty \le \beta^n \|0 - V^\ast\|_\infty +
\frac{2\,c_{\max}\,\varepsilon}{(1 - \beta)^2}$. -/
theorem norm_alphaEvalBCF_pbviAlphaSet_sub_pomdpOptimalValue_le {β cMax ε : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (hc : ∀ s a, |c s a| ≤ cMax) {B : Finset (StdSimplex ℝ S)} (hB : B.Nonempty)
    (hε : ∀ b : StdSimplex ℝ S, ∃ b' ∈ B, (∑ s : S, |b.weights s - b'.weights s|) ≤ ε)
    (n : ℕ) : ‖alphaEvalBCF (pbviAlphaSet K c β B n) (pbviAlphaSet_nonempty K c β hB n) -
        pomdpOptimalValue K c β‖ ≤ β ^ n * ‖(0 : StdSimplex ℝ S →ᵇ ℝ) - pomdpOptimalValue K c β‖ +
        2 * cMax * ε / (1 - β) ^ 2 := by
  have ⟨b₀, _⟩ := hB; obtain ⟨b₀', _, hdist₀⟩ := hε b₀
  have hε0 : 0 ≤ ε := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans hdist₀
  obtain ⟨s₀, _⟩ := nonempty_univ_of_stdSimplex b₀; obtain ⟨a₀⟩ := ‹Nonempty A›
  have hcMax0 : 0 ≤ cMax := (abs_nonneg _).trans (hc s₀ a₀); have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  let Vstar := pomdpOptimalValue K c β; let δ : ℝ := 2 * cMax * ε / (1 - β)
  have hδ0 : 0 ≤ δ := by positivity
  have hVfp : pomdpBellmanOp K c β Vstar = Vstar := pomdpBellmanOp_pomdpOptimalValue K c hβ₀ hβ₁
  have hrec : ∀ k : ℕ, ‖alphaEvalBCF (pbviAlphaSet K c β B k)
      (pbviAlphaSet_nonempty K c β hB k) - Vstar‖ ≤
      β ^ k * ‖(0 : StdSimplex ℝ S →ᵇ ℝ) - Vstar‖ + δ / (1 - β) := fun k ↦ by
    induction k with
    | zero => simp only [pbviAlphaSet_zero, alphaEvalBCF_singleton_zero, pow_zero, one_mul]
              linarith [div_nonneg hδ0 h1β.le]
    | succ k ih =>
      let Vk := alphaEvalBCF (pbviAlphaSet K c β B k) (pbviAlphaSet_nonempty K c β hB k)
      let Vk1 := alphaEvalBCF (pbviAlphaSet K c β B (k + 1))
        (pbviAlphaSet_nonempty K c β hB (k + 1))
      have hVk1_T : ‖Vk1 - pomdpBellmanOp K c β Vk‖ ≤ δ := by
        rw [BoundedContinuousFunction.norm_le hδ0]; intro b
        have hnn : 0 ≤ Vk1 b - pomdpBellmanOp K c β Vk b := sub_nonneg.mpr
          (pomdpBellmanOp_le_alphaEval_pbviAlphaBackup K c hβ₀ hB
            (pbviAlphaSet_nonempty K c β hB k) b)
        rw [sub_apply, Real.norm_eq_abs, abs_of_nonneg hnn]
        exact (alphaEval_pbviAlphaBackup_sub_pomdpBellmanOp_le K c hβ₀ hc hB
          (pbviAlphaSet_nonempty K c β hB k)
          (abs_mem_pbviAlphaSet_le K c hβ₀ hβ₁ hc hcMax0 B k) hε b).trans_eq
          (by dsimp [δ]; field_simp [h1β.ne']; ring)
      have hT_contr : ‖pomdpBellmanOp K c β Vk - Vstar‖ ≤ β * ‖Vk - Vstar‖ := by
        nth_rw 1 [← hVfp]; exact norm_pomdpBellmanOp_sub_le K c hβ₀ Vk Vstar
      have hid : β * (δ / (1 - β)) + δ = δ / (1 - β) := by field_simp [h1β.ne']; ring
      calc ‖Vk1 - Vstar‖
          ≤ ‖Vk1 - pomdpBellmanOp K c β Vk‖ + ‖pomdpBellmanOp K c β Vk - Vstar‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ β * ‖Vk - Vstar‖ + δ := by linarith
        _ ≤ β * (β ^ k * ‖(0 : StdSimplex ℝ S →ᵇ ℝ) - Vstar‖ + δ / (1 - β)) + δ :=
            add_le_add (mul_le_mul_of_nonneg_left ih hβ₀) le_rfl
        _ = β ^ (k + 1) * ‖(0 : StdSimplex ℝ S →ᵇ ℝ) - Vstar‖ + (β * (δ / (1 - β)) + δ) := by
            rw [pow_succ']; ring
        _ = β ^ (k + 1) * ‖(0 : StdSimplex ℝ S →ᵇ ℝ) - Vstar‖ + δ / (1 - β) := by rw [hid]
  exact (hrec n).trans_eq (by dsimp [δ]; rw [div_div, sq])
end PointBasedValueIteration
section BoolWitnesses

/-- Positive PBVI and concavity witness on `Bool` via
`PaperLib.ProbabilityTheory.binarySymmetricChannelKernel` ($p = 1/4$), stage cost
$c(\mathrm{true}, ()) = 1$, $c(\mathrm{false}, ()) = 0$, $\beta = 1/2$, and
$B = \{\mathrm{barycenter}\}$: `pomdpOptimalValue` is belief-concave and non-constant, PBVI
matches the exact backup on $B$, and the Pineau--Gordon--Thrun bound holds with $c_{\max} = 1$,
$\varepsilon = 1$. -/
private theorem binarySymmetricChannel_pbvi_witness :
    let K : Bool → Unit → PMF (Bool × Bool) :=
      binarySymmetricChannelKernel (1 / 4) (by norm_num) (by norm_num)
    let c : Bool → Unit → ℝ := fun s _ ↦ if s then 1 else 0
    let B : Finset (StdSimplex ℝ Bool) := {StdSimplex.barycenter}
    let Vstar := pomdpOptimalValue K c (1 / 2)
    IsBeliefConcave (Vstar : StdSimplex ℝ Bool → ℝ) ∧
      Vstar (StdSimplex.single false) < Vstar (StdSimplex.single true) ∧
      (∀ (Γ : Finset (Bool → ℝ)) (hΓ : Γ.Nonempty),
        alphaEval (pbviAlphaBackup K c (1 / 2) B Γ)
            (pbviAlphaBackup_nonempty K c (1 / 2) (Finset.singleton_nonempty _) hΓ)
            StdSimplex.barycenter =
          pomdpBellmanOp K c (1 / 2) (alphaEvalBCF Γ hΓ) StdSimplex.barycenter) ∧
      (∀ n : ℕ, ‖alphaEvalBCF (pbviAlphaSet K c (1 / 2) B n)
            (pbviAlphaSet_nonempty K c (1 / 2) (Finset.singleton_nonempty _) n) - Vstar‖ ≤
          (1 / 2 : ℝ) ^ n * ‖(0 : StdSimplex ℝ Bool →ᵇ ℝ) - Vstar‖ + 8) := by
  intro K c B Vstar
  have hβ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hβ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hB : B.Nonempty := Finset.singleton_nonempty _
  have hc : ∀ s a, |c s a| ≤ (1 : ℝ) := fun s _ ↦ by cases s <;> norm_num [c]
  have hε : ∀ b : StdSimplex ℝ Bool,
      ∃ b' ∈ B, (∑ s : Bool, |b.weights s - b'.weights s|) ≤ (1 : ℝ) := fun b ↦
    ⟨StdSimplex.barycenter, Finset.mem_singleton_self _,
      (Finset.sum_le_sum (g := fun _ ↦ (1 / 2 : ℝ)) fun s _ ↦ by
        rw [StdSimplex.weights_barycenter_apply, Fintype.card_bool, abs_sub_le_iff]
        have h0 := b.weights_nonneg s; have h1 := b.weights_apply_le_one s
        constructor <;> linarith).trans_eq (by simp)⟩
  have hVstar_nonneg : ∀ b : StdSimplex ℝ Bool, 0 ≤ Vstar b := fun b ↦ by
    have h0_le : (0 : StdSimplex ℝ Bool →ᵇ ℝ) ≤ pomdpBellmanOp K c (1 / 2) 0 := fun b' ↦ by
      change (0 : ℝ) ≤ pomdpBellmanOp K c (1 / 2) 0 b'
      simp only [pomdpBellmanOp_apply, Finset.le_inf'_iff, Finset.mem_univ, pomdpBellmanQ_apply,
        pomdpBeliefCost_apply, Fintype.sum_bool]
      intro a
      rw [show pomdpBeliefStep K a (0 : StdSimplex ℝ Bool →ᵇ ℝ) b' = 0 by
        simpa only [FunLike.coe_zero] using pomdpBeliefStep_zero K a b']; simp [c]
    exact ge_of_tendsto (((BoundedContinuousFunction.evalCLM ℝ b).continuous.tendsto _).comp
      (tendsto_iterate_pomdpBellmanOp K c hβ₀ hβ₁ 0)) (Eventually.of_forall fun n ↦
        (Nat.rec (motive := fun k ↦
            (0 : StdSimplex ℝ Bool →ᵇ ℝ) ≤ (pomdpBellmanOp K c (1 / 2))^[k] 0)
          le_rfl (fun _ ih ↦ by
            rw [Function.iterate_succ_apply']
            exact h0_le.trans (pomdpBellmanOp_mono K c hβ₀ ih)) n) b)
  have hupd_false : ∀ o : Bool, pomdpBayesUpdate K (StdSimplex.single false) () o =
      StdSimplex.single false := fun o ↦ by
    rcases (pomdpObsProb_nonneg K (StdSimplex.single false) () o).lt_or_eq with hpos | hzero
    · have hu_t : pomdpUnnormBelief K (StdSimplex.single false) () o true = 0 := by
        simp [pomdpUnnormBelief_apply, StdSimplex.weights_single, K]
      ext s'; cases s'
      · have htot := (pomdpBayesUpdate K (StdSimplex.single false) () o).total_of_fintype
        rw [Fintype.sum_bool, pomdpBayesUpdate_weights_of_pos _ _ _ _ hpos true, hu_t, zero_div,
          zero_add] at htot; simp [StdSimplex.weights_single, htot]
      · rw [pomdpBayesUpdate_weights_of_pos _ _ _ _ hpos true, hu_t, zero_div]
        simp [StdSimplex.weights_single]
    · exact pomdpBayesUpdate_of_zero K (StdSimplex.single false) () o hzero.symm
  have hVstar_false : Vstar (StdSimplex.single false) = 0 := by
    have hfp := congr_arg (fun f : StdSimplex ℝ Bool →ᵇ ℝ ↦ f (StdSimplex.single false))
      (pomdpBellmanOp_pomdpOptimalValue K c hβ₀ hβ₁)
    simp only [pomdpBellmanOp_apply, Finset.univ_unique, Finset.inf'_singleton, pomdpBellmanQ_apply,
      show pomdpBeliefCost c (StdSimplex.single false) () = 0 by simp [pomdpBeliefCost_apply, c],
      zero_add] at hfp
    change (1 / 2 : ℝ) * pomdpBeliefStep K () Vstar (StdSimplex.single false) = _ at hfp
    rw [show pomdpBeliefStep K () Vstar (StdSimplex.single false) = Vstar (StdSimplex.single false)
      by simp only [pomdpBeliefStep_apply, hupd_false, ← Finset.sum_mul, sum_pomdpObsProb_eq_one,
        one_mul]] at hfp
    linarith
  have hVstar_true : 1 ≤ Vstar (StdSimplex.single true) := by
    have hfp := congr_arg (fun f : StdSimplex ℝ Bool →ᵇ ℝ ↦ f (StdSimplex.single true))
      (pomdpBellmanOp_pomdpOptimalValue K c hβ₀ hβ₁)
    have hstep_nn : 0 ≤ pomdpBeliefStep K () Vstar (StdSimplex.single true) := by
      rw [pomdpBeliefStep_apply]
      exact Finset.sum_nonneg fun o _ ↦ mul_nonneg (pomdpObsProb_nonneg _ _ _ _) (hVstar_nonneg _)
    simp only [pomdpBellmanOp_apply, Finset.univ_unique, Finset.inf'_singleton, pomdpBellmanQ_apply,
      show pomdpBeliefCost c (StdSimplex.single true) () = 1 by simp [pomdpBeliefCost_apply, c]
      ] at hfp
    change 1 + (1 / 2 : ℝ) * pomdpBeliefStep K () Vstar (StdSimplex.single true) = _ at hfp
    linarith
  refine ⟨isBeliefConcave_pomdpOptimalValue K c hβ₀ hβ₁, by linarith,
    fun Γ hΓ ↦ alphaEval_pbviAlphaBackup_eq_of_mem K c hβ₀ hB hΓ (Finset.mem_singleton_self _),
    fun n ↦ ?_⟩
  dsimp only [Vstar]; simpa only [mul_one] using
    (norm_alphaEvalBCF_pbviAlphaSet_sub_pomdpOptimalValue_le K c hβ₀ hβ₁ hc hB hε n).trans_eq
      (by norm_num)

/-- Negative non-concavity witness on `Bool`: $b \mapsto b(\mathrm{true})^2$ is continuous on
`Convexity.StdSimplex ℝ Bool` and fails `PaperLib.ProbabilityTheory.IsBeliefConcave`. -/
theorem exists_not_isBeliefConcave_bool :
    ∃ V : StdSimplex ℝ Bool → ℝ, Continuous V ∧ ¬ IsBeliefConcave V := by
  refine ⟨fun b ↦ (b.weights true) ^ 2, (StdSimplex.continuous_weights_apply ℝ true).pow 2,
    fun hconc ↦ ?_⟩
  have h01 := hconc (StdSimplex.single false) (StdSimplex.single true) (1 / 2)
    (by norm_num) (by norm_num)
  simp [StdSimplex.weights_single] at h01; norm_num at h01
end BoolWitnesses
end PaperLib.ProbabilityTheory
