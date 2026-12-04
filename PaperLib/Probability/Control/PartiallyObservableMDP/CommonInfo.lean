module

public import PaperLib.Probability.Control.PartiallyObservableMDP.BeliefBellman

/-!
# Common Information Reduction for Decentralized POMDP Teams

Formalizes the common-information reduction for cooperative decentralized stochastic control teams
with partial history sharing:

1. **Decentralized and coordinator policies**:
   `PaperLib.ProbabilityTheory.CausalDecentralizedPolicy` (agents select actions from common
   observation histories `Fin t → O` and local private states `P i`),
   `PaperLib.ProbabilityTheory.CausalCoordPolicy` (centralized coordinator maps common observation
   histories to prescription tuples `∀ i, P i → A i`), their canonical currying equivalence
   `PaperLib.ProbabilityTheory.causalDecentralizedPolicyEquivCoord`, and one-step policy shifts
   `.shift`.
2. **Coordinator POMDP lifting and pathwise trajectory semantics**:
   `PaperLib.ProbabilityTheory.coordPomdpKernel` and `PaperLib.ProbabilityTheory.coordPomdpCost`
   lifting team kernels and stage costs to prescriptions;
   `PaperLib.ProbabilityTheory.teamHistoryPMF`, `PaperLib.ProbabilityTheory.teamStepCost`,
   `PaperLib.ProbabilityTheory.teamFiniteCost` ($J_T(\pi; b_0)$), and
   `PaperLib.ProbabilityTheory.teamInfiniteCost` ($J_\infty(\pi; b_0)$) alongside recursive Bayes
   filtering (`PaperLib.ProbabilityTheory.coordBeliefHistory`,
   `PaperLib.ProbabilityTheory.coordHistProb`, `PaperLib.ProbabilityTheory.coordBeliefEval`).
3. **Common-information equivalence theorem**: pathwise Bayes factorization
   `PaperLib.ProbabilityTheory.toReal_teamHistoryPMF_eq_mul_coordBeliefHistory`, equality of
   decentralized and coordinator Bayes evaluations
   `PaperLib.ProbabilityTheory.teamFiniteCost_eq_coordBeliefEval`, finite- and infinite-horizon
   Bellman lower bounds
   (`PaperLib.ProbabilityTheory.iterate_pomdpBellmanOp_zero_le_teamFiniteCost`,
   `PaperLib.ProbabilityTheory.pomdpOptimalValue_le_teamInfiniteCost`), Markov-belief policy
   evaluation `PaperLib.ProbabilityTheory.teamInfiniteCost_ofMarkovBelief_eq_pomdpPolicyValue`,
   attainment by the greedy belief-Markov coordinator policy
   `PaperLib.ProbabilityTheory.teamInfiniteCost_greedyTeamPolicy_eq`, and
   `PaperLib.ProbabilityTheory.pomdpOptimalValue_eq_sInf_teamInfiniteCost`.
4. **Boolean multi-agent witnesses**: explicit 2-agent private-state team witnesses verifying
   strict improvement of the greedy coordinator policy over a state-blind policy and strict gap
   for a non-optimal policy.

## Main declarations

- `PaperLib.ProbabilityTheory.CausalDecentralizedPolicy`,
  `PaperLib.ProbabilityTheory.CausalCoordPolicy`,
  `PaperLib.ProbabilityTheory.causalDecentralizedPolicyEquivCoord`: decentralized and coordinator
  policies.
- `PaperLib.ProbabilityTheory.coordPomdpKernel`, `PaperLib.ProbabilityTheory.coordPomdpCost`:
  coordinator POMDP kernel and stage cost.
- `PaperLib.ProbabilityTheory.teamHistoryPMF`, `PaperLib.ProbabilityTheory.teamStepCost`,
  `PaperLib.ProbabilityTheory.teamFiniteCost`, `PaperLib.ProbabilityTheory.teamInfiniteCost`:
  pathwise decentralized trajectory distributions and finite/infinite-horizon expected discounted
  costs.
- `PaperLib.ProbabilityTheory.coordBeliefHistory`, `PaperLib.ProbabilityTheory.coordHistProb`,
  `PaperLib.ProbabilityTheory.coordBeliefEval`: recursive Bayes belief propagation and evaluation.
- `PaperLib.ProbabilityTheory.toReal_teamHistoryPMF_eq_mul_coordBeliefHistory`,
  `PaperLib.ProbabilityTheory.teamFiniteCost_eq_coordBeliefEval`,
  `PaperLib.ProbabilityTheory.iterate_pomdpBellmanOp_zero_le_teamFiniteCost`,
  `PaperLib.ProbabilityTheory.pomdpOptimalValue_le_teamInfiniteCost`,
  `PaperLib.ProbabilityTheory.teamInfiniteCost_greedyTeamPolicy_eq`,
  `PaperLib.ProbabilityTheory.pomdpOptimalValue_eq_sInf_teamInfiniteCost`: common-information
  reduction theorems.
- `PaperLib.ProbabilityTheory.exists_strictly_better_teamInfiniteCost_bool`,
  `PaperLib.ProbabilityTheory.exists_pomdpOptimalValue_lt_teamInfiniteCost_bool`: two-agent `Bool`
  team witnesses.

## References

- A. Nayyar, A. Mahajan, and D. Teneketzis, *Decentralized Stochastic Control with Partial History
  Sharing: A Common Information Approach*, IEEE Transactions on Automatic Control 58(7) (2013),
  1644–1658, DOI `10.1109/tac.2013.2239000`.
- K. J. Åström, *Optimal control of Markov processes with incomplete state information*, Journal of
  Mathematical Analysis and Applications (1965), DOI `10.1016/0022-247x(65)90154-x`.
- M. L. Puterman, *Markov Decision Processes*, Wiley (1994), DOI `10.1002/9780470316887`.
- O. Hernández-Lerma and J. B. Lasserre, *Discrete-Time Markov Control Processes*, Springer (1996),
  DOI `10.1007/978-1-4612-0729-0`.
- O. Hernández-Lerma and J. B. Lasserre, *Further Topics on Discrete-Time Markov Control
  Processes*, Springer (1999), DOI `10.1007/978-1-4612-0561-6`.
-/

public section

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

open Convexity Filter Topology
open scoped BigOperators BoundedContinuousFunction NNReal

section TeamPoliciesAndReduction

/-- Causal decentralized team policy $\pi = (\pi^i)_{i \in I}$ assigning to each agent $i$, period
$t$, common observation history $h_t : \mathrm{Fin}\,t \to O$, and private state $p^i \in P_i$ an
action $\pi^i(t, h_t, p^i) \in A_i$. -/
@[ext]
structure CausalDecentralizedPolicy (I : Type*) (P A : I → Type*) (O : Type*) where
  /-- Action selected by agent `i` at period `t` from common history `h` and private state `p`. -/
  act : ∀ (i : I) (t : ℕ), (Fin t → O) → P i → A i

/-- One-step history shift of a causal decentralized policy after initial public observation
$o_0 \in O$. -/
@[expose, simps]
def CausalDecentralizedPolicy.shift {I : Type*} {P A : I → Type*} {O : Type*}
    (π : CausalDecentralizedPolicy I P A O) (o₀ : O) : CausalDecentralizedPolicy I P A O where
  act i t h p := π.act i (t + 1) (Fin.cons o₀ h) p

/-- Definitional formula for `PaperLib.ProbabilityTheory.CausalDecentralizedPolicy.shift`. -/
lemma CausalDecentralizedPolicy.shift_def {I : Type*} {P A : I → Type*} {O : Type*}
    (π : CausalDecentralizedPolicy I P A O) (o₀ : O) :
    π.shift o₀ = ⟨fun i t h p ↦ π.act i (t + 1) (Fin.cons o₀ h) p⟩ := by rfl

/-- Causal coordinator policy mapping period $t$ and common observation history $h_t$ to a
coordinator prescription tuple $\gamma \in \prod_{i \in I} (P_i \to A_i)$. -/
@[ext]
structure CausalCoordPolicy {I : Type*} (P A : I → Type*) (O : Type*) where
  /-- Prescription tuple chosen by the coordinator at time `t` from common history `h`. -/
  prescribe : ∀ t : ℕ, (Fin t → O) → (∀ i : I, P i → A i)

/-- One-step history shift of a causal coordinator policy after initial public observation
$o_0 \in O$. -/
@[expose, simps]
def CausalCoordPolicy.shift {I : Type*} {P A : I → Type*} {O : Type*}
    (g : CausalCoordPolicy P A O) (o₀ : O) : CausalCoordPolicy P A O where
  prescribe t h := g.prescribe (t + 1) (Fin.cons o₀ h)

/-- Definitional formula for `PaperLib.ProbabilityTheory.CausalCoordPolicy.shift`. -/
lemma CausalCoordPolicy.shift_def {I : Type*} {P A : I → Type*} {O : Type*}
    (g : CausalCoordPolicy P A O) (o₀ : O) :
    g.shift o₀ = ⟨fun t h ↦ g.prescribe (t + 1) (Fin.cons o₀ h)⟩ := by rfl

/-- Canonical currying bijection $\pi \mapsto g_\pi$ between causal decentralized team policies
and causal coordinator policies. -/
def causalDecentralizedPolicyEquivCoord (I : Type*) (P A : I → Type*) (O : Type*) :
    CausalDecentralizedPolicy I P A O ≃ CausalCoordPolicy P A O where
  toFun π := ⟨fun t h i p ↦ π.act i t h p⟩
  invFun g := ⟨fun i t h p ↦ g.prescribe t h i p⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unfolding formula for `PaperLib.ProbabilityTheory.causalDecentralizedPolicyEquivCoord`. -/
lemma causalDecentralizedPolicyEquivCoord_def (I : Type*) (P A : I → Type*) (O : Type*) :
    causalDecentralizedPolicyEquivCoord I P A O =
      { toFun := fun π ↦ ⟨fun t h i p ↦ π.act i t h p⟩
        invFun := fun g ↦ ⟨fun i t h p ↦ g.prescribe t h i p⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := by rfl

/-- Forward evaluation of `PaperLib.ProbabilityTheory.causalDecentralizedPolicyEquivCoord`. -/
@[simp, grind =]
lemma causalDecentralizedPolicyEquivCoord_apply {I : Type*} {P A : I → Type*} {O : Type*}
    (π : CausalDecentralizedPolicy I P A O) (t : ℕ) (h : Fin t → O) (i : I) (p : P i) :
    (causalDecentralizedPolicyEquivCoord I P A O π).prescribe t h i p = π.act i t h p := by rfl

/-- Inverse evaluation of `PaperLib.ProbabilityTheory.causalDecentralizedPolicyEquivCoord`. -/
@[simp, grind =]
lemma causalDecentralizedPolicyEquivCoord_symm_apply {I : Type*} {P A : I → Type*} {O : Type*}
    (g : CausalCoordPolicy P A O) (i : I) (t : ℕ) (h : Fin t → O) (p : P i) :
    ((causalDecentralizedPolicyEquivCoord I P A O).symm g).act i t h p =
      g.prescribe t h i p := by rfl

/-- Shifting a causal decentralized policy commutes with the currying equivalence. -/
@[simp, grind =]
lemma causalDecentralizedPolicyEquivCoord_shift {I : Type*} {P A : I → Type*} {O : Type*}
    (π : CausalDecentralizedPolicy I P A O) (o₀ : O) :
    causalDecentralizedPolicyEquivCoord I P A O (π.shift o₀) =
      (causalDecentralizedPolicyEquivCoord I P A O π).shift o₀ := by rfl

/-- Induced coordinator POMDP transition-observation kernel
$K_{\mathrm{coord}}((x, p), \gamma) = K_{\mathrm{team}}((x, p), (\gamma^i(p^i))_{i \in I})$. -/
noncomputable def coordPomdpKernel {I X : Type*} {P A : I → Type*} {O : Type*}
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (s : X × (∀ i : I, P i)) (γ : ∀ i : I, P i → A i) : PMF ((X × (∀ i : I, P i)) × O) :=
  Kteam s fun i ↦ γ i (s.2 i)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.coordPomdpKernel`. -/
lemma coordPomdpKernel_def {I X : Type*} {P A : I → Type*} {O : Type*}
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O)) :
    coordPomdpKernel Kteam = fun s γ ↦ Kteam s fun i ↦ γ i (s.2 i) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.coordPomdpKernel`. -/
@[simp, grind =]
lemma coordPomdpKernel_apply {I X : Type*} {P A : I → Type*} {O : Type*}
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (s : X × (∀ i : I, P i)) (γ : ∀ i : I, P i → A i) :
    coordPomdpKernel Kteam s γ = Kteam s fun i ↦ γ i (s.2 i) := by rfl

/-- Induced coordinator POMDP stage cost
$c_{\mathrm{coord}}((x, p), \gamma) = c_{\mathrm{team}}((x, p), (\gamma^i(p^i))_{i \in I})$. -/
def coordPomdpCost {I X : Type*} {P A : I → Type*}
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ)
    (s : X × (∀ i : I, P i)) (γ : ∀ i : I, P i → A i) : ℝ :=
  cteam s fun i ↦ γ i (s.2 i)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.coordPomdpCost`. -/
lemma coordPomdpCost_def {I X : Type*} {P A : I → Type*}
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) :
    coordPomdpCost cteam = fun s γ ↦ cteam s fun i ↦ γ i (s.2 i) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.coordPomdpCost`. -/
@[simp, grind =]
lemma coordPomdpCost_apply {I X : Type*} {P A : I → Type*}
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ)
    (s : X × (∀ i : I, P i)) (γ : ∀ i : I, P i → A i) :
    coordPomdpCost cteam s γ = cteam s fun i ↦ γ i (s.2 i) := by rfl

end TeamPoliciesAndReduction

section PathwiseRolloutAndBayes

private lemma fin_cons_init_tail {O : Type*} {t : ℕ} (h : Fin (t + 2) → O) :
    Fin.cons (h 0) (Fin.init (Fin.tail h)) = Fin.init h := by
  ext j
  refine Fin.cases ?_ ?_ j
  · rfl
  · intro k
    simp [Fin.init, Fin.tail, Fin.castSucc_succ]

private lemma fin_tail_last {O : Type*} {t : ℕ} (h : Fin (t + 2) → O) :
    Fin.tail h (Fin.last t) = h (Fin.last (t + 1)) := by rfl

private lemma fin_init_zero {O : Type*} {t : ℕ} (h : Fin (t + 2) → O) :
    Fin.init h 0 = h 0 := by rfl

private lemma fin_snoc_init_tail_eq_iff {O : Type*} {t : ℕ} (h₀ : Fin t → O) (o : O)
    (h : Fin (t + 1) → O) :
    Fin.snoc h₀ o = h ↔ h₀ = Fin.init h ∧ o = h (Fin.last t) := by
  constructor
  · intro heq
    subst heq
    refine ⟨?_, ?_⟩
    · ext i
      simp [Fin.init, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  · rintro ⟨rfl, rfl⟩
    exact Fin.snoc_init_self h

private lemma fin_elim0_eq {O : Type*} (h : Fin 0 → O) : h = Fin.elim0 :=
  Subsingleton.elim h Fin.elim0

private lemma sum_toReal_pmf_eq_one {α : Type*} [Fintype α] (P : PMF α) :
    ∑ a : α, (P a).toReal = 1 := by
  simpa only [PMF.toProbDist_apply] using P.isProbDist_toProbDist.sum_eq_one

section Rollout

variable {I X : Type*} {P A : I → Type*} {O : Type*}
  [Fintype I] [DecidableEq I] [Fintype X] [∀ i, Fintype (P i)]

/-- Pathwise joint distribution of `(h_t, s_t) : (Fin t → O) × (X × (∀ i, P i))` after `t`
periods under decentralized team kernel `Kteam`, causal policy `π`, and initial prior `b₀`. -/
noncomputable def teamHistoryPMF
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) :
    ∀ t : ℕ, PMF ((Fin t → O) × (X × (∀ i : I, P i)))
  | 0 => (isProbDist_weights b₀).toPMF.map fun s ↦ (Fin.elim0, s)
  | t + 1 => (teamHistoryPMF Kteam π b₀ t).bind fun p ↦
      (Kteam p.2 fun i ↦ π.act i t p.1 (p.2.2 i)).map fun q ↦ (Fin.snoc p.1 q.2, q.1)

/-- Base case `t = 0` of `PaperLib.ProbabilityTheory.teamHistoryPMF`. -/
lemma teamHistoryPMF_zero
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) :
    teamHistoryPMF Kteam π b₀ 0 = (isProbDist_weights b₀).toPMF.map fun s ↦ (Fin.elim0, s) := by
  rfl

/-- Inductive step `t + 1` of `PaperLib.ProbabilityTheory.teamHistoryPMF`. -/
lemma teamHistoryPMF_succ
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (t : ℕ) :
    teamHistoryPMF Kteam π b₀ (t + 1) = (teamHistoryPMF Kteam π b₀ t).bind fun p ↦
      (Kteam p.2 fun i ↦ π.act i t p.1 (p.2.2 i)).map fun q ↦ (Fin.snoc p.1 q.2, q.1) := by rfl

/-- Real-valued pointwise evaluation of `PaperLib.ProbabilityTheory.teamHistoryPMF` at
period `0`. -/
@[simp, grind =]
lemma toReal_teamHistoryPMF_zero
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i)))
    (p : (Fin 0 → O) × (X × (∀ i : I, P i))) :
    (teamHistoryPMF Kteam π b₀ 0 p).toReal = b₀.weights p.2 := by
  classical
  have hp : p = (Fin.elim0, p.2) := Prod.ext (fin_elim0_eq p.1) rfl
  rw [teamHistoryPMF_zero, PMF.map_apply, tsum_eq_single p.2]
  · rw [ite_eq_left hp]
    exact (isProbDist_weights b₀).toReal_toPMF_apply p.2
  · intro s hs
    have hne : p ≠ (Fin.elim0, s) := fun h ↦ hs (congrArg Prod.snd h).symm
    simp [hne]

/-- Real-valued transition recursion for `PaperLib.ProbabilityTheory.teamHistoryPMF` at
period `t + 1`. -/
lemma toReal_teamHistoryPMF_succ_apply
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i)))
    (t : ℕ) (h : Fin (t + 1) → O) (s' : X × (∀ i : I, P i)) :
    (teamHistoryPMF Kteam π b₀ (t + 1) (h, s')).toReal =
      ∑ s : X × (∀ i : I, P i), (teamHistoryPMF Kteam π b₀ t (Fin.init h, s)).toReal *
        (coordPomdpKernel Kteam s (fun i ↦ π.act i t (Fin.init h))
          (s', h (Fin.last t))).toReal := by
  classical
  rw [teamHistoryPMF_succ, PMF.bind_apply]
  have hmap : ∀ p : (Fin t → O) × (X × (∀ i : I, P i)),
      ((Kteam p.2 fun i ↦ π.act i t p.1 (p.2.2 i)).map fun q ↦ (Fin.snoc p.1 q.2, q.1)) (h, s') =
        if p.1 = Fin.init h then
          coordPomdpKernel Kteam p.2 (fun i ↦ π.act i t (Fin.init h)) (s', h (Fin.last t))
        else 0 := fun ⟨h₀, s⟩ ↦ by
    rw [PMF.map_apply]
    by_cases hh : h₀ = Fin.init h
    · subst hh
      rw [tsum_eq_single (s', h (Fin.last t))]
      · simp [coordPomdpKernel_apply, Fin.snoc_init_self]
      · intro q hq
        have hne : (h, s') ≠ (Fin.snoc (Fin.init h) q.2, q.1) := fun heq ↦ hq <| by
          have hsnd := (congrArg Prod.snd heq).symm
          have hfst := ((fin_snoc_init_tail_eq_iff (Fin.init h) q.2 h).mp
            (congrArg Prod.fst heq).symm).2
          exact Prod.ext hsnd hfst
        simp [hne]
    · simp only [hh, ↓reduceIte]
      refine tsum_eq_zero_iff.mpr fun q ↦ ?_
      have hne : (h, s') ≠ (Fin.snoc h₀ q.2, q.1) := fun heq ↦ hh <| by
        have hf := congrArg Prod.fst heq
        exact ((fin_snoc_init_tail_eq_iff h₀ q.2 h).mp hf.symm).1
      simp [hne]
  simp_rw [hmap]
  have hsum : (∑' p : (Fin t → O) × (X × (∀ i : I, P i)),
      teamHistoryPMF Kteam π b₀ t p *
        if p.1 = Fin.init h then
          coordPomdpKernel Kteam p.2 (fun i ↦ π.act i t (Fin.init h)) (s', h (Fin.last t))
        else 0) =
      ∑ s : X × (∀ i : I, P i), teamHistoryPMF Kteam π b₀ t (Fin.init h, s) *
        coordPomdpKernel Kteam s (fun i ↦ π.act i t (Fin.init h)) (s', h (Fin.last t)) := by
    rw [tsum_prod', tsum_eq_single (Fin.init h)]
    · simp [tsum_fintype]
    · intro h₀ hh₀
      simp [hh₀]
  rw [hsum, ENNReal.toReal_sum fun s _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact Finset.sum_congr rfl fun s _ ↦ ENNReal.toReal_mul

/-- One-step time-0 Bayes disintegration of `PaperLib.ProbabilityTheory.teamHistoryPMF`:
conditioning period `t + 1` on the initial public observation `h 0` yields the observation
likelihood $\mathbb{P}(h_0 \mid b_0, g_\pi(0, \varnothing))$ times the period-`t` trajectory mass
under the shifted policy `π.shift (h 0)` from the Bayes-updated belief
$\tau(b_0, g_\pi(0, \varnothing), h_0)$. -/
theorem toReal_teamHistoryPMF_succ_cons
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) :
    ∀ (t : ℕ) (h : Fin (t + 1) → O) (s : X × (∀ i : I, P i)),
      (teamHistoryPMF Kteam π b₀ (t + 1) (h, s)).toReal =
        pomdpObsProb (coordPomdpKernel Kteam) b₀ (fun i ↦ π.act i 0 Fin.elim0) (h 0) *
          (teamHistoryPMF Kteam (π.shift (h 0))
            (pomdpBayesUpdate (coordPomdpKernel Kteam) b₀
              (fun i ↦ π.act i 0 Fin.elim0) (h 0)) t (Fin.tail h, s)).toReal
  | 0, h, s => by
    rw [toReal_teamHistoryPMF_succ_apply, toReal_teamHistoryPMF_zero,
      pomdpObsProb_mul_pomdpBayesUpdate_weights, pomdpUnnormBelief_apply]
    refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
    have h0 : Fin.init h = Fin.elim0 := fin_elim0_eq (Fin.init h)
    rw [toReal_teamHistoryPMF_zero, h0]
    rfl
  | t + 1, h, s' => by
    rw [toReal_teamHistoryPMF_succ_apply]
    have hinit : ∀ s : X × (∀ i : I, P i),
        (teamHistoryPMF Kteam π b₀ (t + 1) (Fin.init h, s)).toReal =
          pomdpObsProb (coordPomdpKernel Kteam) b₀ (fun i ↦ π.act i 0 Fin.elim0) (h 0) *
            (teamHistoryPMF Kteam (π.shift (h 0))
              (pomdpBayesUpdate (coordPomdpKernel Kteam) b₀
                (fun i ↦ π.act i 0 Fin.elim0) (h 0)) t
              (Fin.init (Fin.tail h), s)).toReal := fun s ↦ by
      rw [toReal_teamHistoryPMF_succ_cons Kteam π b₀ t (Fin.init h) s, fin_init_zero]
      rfl
    simp_rw [hinit, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [toReal_teamHistoryPMF_succ_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    have hact : (fun i ↦ (π.shift (h 0)).act i t (Fin.init (Fin.tail h))) =
        fun i ↦ π.act i (t + 1) (Fin.init h) := by
      ext i p
      rw [CausalDecentralizedPolicy.shift_act, fin_cons_init_tail]
    rw [hact, fin_tail_last]

/-- Recursive Bayes belief state propagated along common observation history `h : Fin t → O`
under causal coordinator policy `g : CausalCoordPolicy P A O`. -/
noncomputable def coordBeliefHistory
    (Kcoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → PMF ((X × (∀ i : I, P i)) × O))
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (g : CausalCoordPolicy P A O) :
    ∀ t : ℕ, (Fin t → O) → StdSimplex ℝ (X × (∀ i : I, P i))
  | 0, _ => b₀
  | t + 1, h => pomdpBayesUpdate Kcoord (coordBeliefHistory Kcoord b₀ g t (Fin.init h))
      (g.prescribe t (Fin.init h)) (h (Fin.last t))

/-- Base case `t = 0` of `PaperLib.ProbabilityTheory.coordBeliefHistory`. -/
@[simp, grind =]
lemma coordBeliefHistory_zero
    (Kcoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → PMF ((X × (∀ i : I, P i)) × O))
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (g : CausalCoordPolicy P A O) (h : Fin 0 → O) :
    coordBeliefHistory Kcoord b₀ g 0 h = b₀ := by rfl

/-- Inductive step `t + 1` of `PaperLib.ProbabilityTheory.coordBeliefHistory`. -/
@[simp, grind =]
lemma coordBeliefHistory_succ
    (Kcoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → PMF ((X × (∀ i : I, P i)) × O))
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (g : CausalCoordPolicy P A O)
    (t : ℕ) (h : Fin (t + 1) → O) :
    coordBeliefHistory Kcoord b₀ g (t + 1) h =
      pomdpBayesUpdate Kcoord (coordBeliefHistory Kcoord b₀ g t (Fin.init h))
        (g.prescribe t (Fin.init h)) (h (Fin.last t)) := by rfl

/-- Recursive common observation-history probability $\mathbb{P}(h_t \mid b_0, g)$ along
`h : Fin t → O`. -/
noncomputable def coordHistProb
    (Kcoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → PMF ((X × (∀ i : I, P i)) × O))
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (g : CausalCoordPolicy P A O) :
    ∀ t : ℕ, (Fin t → O) → ℝ
  | 0, _ => 1
  | t + 1, h => coordHistProb Kcoord b₀ g t (Fin.init h) *
      pomdpObsProb Kcoord (coordBeliefHistory Kcoord b₀ g t (Fin.init h))
        (g.prescribe t (Fin.init h)) (h (Fin.last t))

/-- Base case `t = 0` of `PaperLib.ProbabilityTheory.coordHistProb`. -/
@[simp, grind =]
lemma coordHistProb_zero
    (Kcoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → PMF ((X × (∀ i : I, P i)) × O))
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (g : CausalCoordPolicy P A O) (h : Fin 0 → O) :
    coordHistProb Kcoord b₀ g 0 h = 1 := by rfl

/-- Inductive step `t + 1` of `PaperLib.ProbabilityTheory.coordHistProb`. -/
@[simp, grind =]
lemma coordHistProb_succ
    (Kcoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → PMF ((X × (∀ i : I, P i)) × O))
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (g : CausalCoordPolicy P A O)
    (t : ℕ) (h : Fin (t + 1) → O) :
    coordHistProb Kcoord b₀ g (t + 1) h =
      coordHistProb Kcoord b₀ g t (Fin.init h) *
        pomdpObsProb Kcoord (coordBeliefHistory Kcoord b₀ g t (Fin.init h))
          (g.prescribe t (Fin.init h)) (h (Fin.last t)) := by rfl

/-- Pathwise Bayes factorization: at every period `t`, the joint trajectory law of `(h_t, s_t)`
under decentralized policy `π` factors into the history probability under `g_π` and the
Bayes-filtered belief weights `coordBeliefHistory`. -/
theorem toReal_teamHistoryPMF_eq_mul_coordBeliefHistory
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) :
    ∀ (t : ℕ) (h : Fin t → O) (s : X × (∀ i : I, P i)),
      (teamHistoryPMF Kteam π b₀ t (h, s)).toReal =
        coordHistProb (coordPomdpKernel Kteam) b₀ (causalDecentralizedPolicyEquivCoord I P A O π)
            t h *
          (coordBeliefHistory (coordPomdpKernel Kteam) b₀
            (causalDecentralizedPolicyEquivCoord I P A O π) t h).weights s
  | 0, h, s => by simp
  | t + 1, h, s' => by
    let g := causalDecentralizedPolicyEquivCoord I P A O π
    rw [toReal_teamHistoryPMF_succ_apply]
    simp_rw [toReal_teamHistoryPMF_eq_mul_coordBeliefHistory Kteam π b₀ t (Fin.init h),
      mul_assoc, ← Finset.mul_sum]
    have hact : (fun i ↦ π.act i t (Fin.init h)) = g.prescribe t (Fin.init h) := by rfl
    rw [hact, ← pomdpUnnormBelief_apply (coordPomdpKernel Kteam)
      (coordBeliefHistory (coordPomdpKernel Kteam) b₀ g t (Fin.init h))
      (g.prescribe t (Fin.init h)) (h (Fin.last t)) s',
      ← pomdpObsProb_mul_pomdpBayesUpdate_weights]
    simp [g, mul_assoc]

end Rollout

private lemma exists_team_cost_bound {I X : Type*} {P A : I → Type*}
    [Finite I] [Finite X] [∀ i, Finite (P i)] [∀ i, Finite (A i)]
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) :
    ∃ cMax : ℝ, 0 ≤ cMax ∧ ∀ s a, |cteam s a| ≤ cMax :=
  let ⟨cMax, hcMax⟩ := (Set.finite_range fun p : (X × (∀ i : I, P i)) × (∀ i : I, A i) ↦
    |cteam p.1 p.2|).bddAbove
  ⟨max cMax 0, le_max_right _ _, fun s a ↦ (hcMax ⟨(s, a), rfl⟩).trans (le_max_left _ _)⟩

section CostsAndEquivalence

variable {I X : Type*} {P A : I → Type*} {O : Type*}
  [Fintype I] [DecidableEq I] [Fintype X] [∀ i, Fintype (P i)] [Fintype O]

/-- Period-`t` expected team stage cost $\mathbb{E}_\pi[c_{\mathrm{team}}(s_t, a_t)]$ under
decentralized policy `π` and initial prior `b₀`. -/
noncomputable def teamStepCost
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ)
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i)))
    (t : ℕ) : ℝ :=
  ∑ p : (Fin t → O) × (X × (∀ i : I, P i)),
    (teamHistoryPMF Kteam π b₀ t p).toReal * cteam p.2 fun i ↦ π.act i t p.1 (p.2.2 i)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.teamStepCost`. -/
lemma teamStepCost_def
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ)
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (t : ℕ) :
    teamStepCost Kteam cteam π b₀ t = ∑ p : (Fin t → O) × (X × (∀ i : I, P i)),
      (teamHistoryPMF Kteam π b₀ t p).toReal * cteam p.2 fun i ↦ π.act i t p.1 (p.2.2 i) := by
  rfl

/-- Finite-horizon expected discounted team cost $J_T(\pi; b_0) = \sum_{t=0}^{T-1} \beta^t
\mathbb{E}_\pi[c_{\mathrm{team}}(s_t, a_t)]$. -/
noncomputable def teamFiniteCost
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) (β : ℝ)
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i)))
    (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, β ^ t * teamStepCost Kteam cteam π b₀ t

/-- Base case `T = 0` of `PaperLib.ProbabilityTheory.teamFiniteCost`. -/
@[simp, grind =]
lemma teamFiniteCost_zero
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) (β : ℝ)
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) :
    teamFiniteCost Kteam cteam β π b₀ 0 = 0 := by
  simp [teamFiniteCost]

/-- Infinite-horizon expected discounted team cost $J_\infty(\pi; b_0) = \sum_{t=0}^\infty \beta^t
\mathbb{E}_\pi[c_{\mathrm{team}}(s_t, a_t)]$. -/
noncomputable def teamInfiniteCost
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) (β : ℝ)
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) : ℝ :=
  ∑' t : ℕ, β ^ t * teamStepCost Kteam cteam π b₀ t

/-- Unfolding formula for `PaperLib.ProbabilityTheory.teamInfiniteCost`. -/
lemma teamInfiniteCost_def
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) (β : ℝ)
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) :
    teamInfiniteCost Kteam cteam β π b₀ =
      ∑' t : ℕ, β ^ t * teamStepCost Kteam cteam π b₀ t := by rfl

/-- Recursive Bayes belief-MDP evaluation of a causal coordinator policy `g` over horizon `T`
starting from initial belief `b`. -/
noncomputable def coordBeliefEval
    (Kcoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → PMF ((X × (∀ i : I, P i)) × O))
    (ccoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → ℝ) (β : ℝ)
    (g : CausalCoordPolicy P A O) (b : StdSimplex ℝ (X × (∀ i : I, P i))) : ℕ → ℝ
  | 0 => 0
  | T + 1 => pomdpBeliefCost ccoord b (g.prescribe 0 Fin.elim0) +
      β * ∑ o : O, pomdpObsProb Kcoord b (g.prescribe 0 Fin.elim0) o *
        coordBeliefEval Kcoord ccoord β (g.shift o)
          (pomdpBayesUpdate Kcoord b (g.prescribe 0 Fin.elim0) o) T

/-- Base case `T = 0` of `PaperLib.ProbabilityTheory.coordBeliefEval`. -/
@[simp, grind =]
lemma coordBeliefEval_zero
    (Kcoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → PMF ((X × (∀ i : I, P i)) × O))
    (ccoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → ℝ) (β : ℝ)
    (g : CausalCoordPolicy P A O) (b : StdSimplex ℝ (X × (∀ i : I, P i))) :
    coordBeliefEval Kcoord ccoord β g b 0 = 0 := by rfl

/-- Inductive step `T + 1` of `PaperLib.ProbabilityTheory.coordBeliefEval`. -/
@[simp, grind =]
lemma coordBeliefEval_succ
    (Kcoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → PMF ((X × (∀ i : I, P i)) × O))
    (ccoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → ℝ) (β : ℝ)
    (g : CausalCoordPolicy P A O) (b : StdSimplex ℝ (X × (∀ i : I, P i))) (T : ℕ) :
    coordBeliefEval Kcoord ccoord β g b (T + 1) =
      pomdpBeliefCost ccoord b (g.prescribe 0 Fin.elim0) +
        β * ∑ o : O, pomdpObsProb Kcoord b (g.prescribe 0 Fin.elim0) o *
          coordBeliefEval Kcoord ccoord β (g.shift o)
            (pomdpBayesUpdate Kcoord b (g.prescribe 0 Fin.elim0) o) T := by rfl

/-- Period-0 team stage cost equals the coordinator belief cost `pomdpBeliefCost` at `b₀`. -/
@[simp]
lemma teamStepCost_zero
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ)
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) :
    teamStepCost Kteam cteam π b₀ 0 =
      pomdpBeliefCost (coordPomdpCost cteam) b₀ (fun i ↦ π.act i 0 Fin.elim0) := by
  rw [teamStepCost_def, Fintype.sum_prod_type]
  simp [fin_elim0_eq, pomdpBeliefCost_apply, coordPomdpCost_apply]

/-- Bayes belief-space expression for the period-`t` team stage cost in terms of
`coordHistProb` and `coordBeliefHistory`. -/
theorem teamStepCost_eq_sum_coordBeliefHistory
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ)
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (t : ℕ) :
    teamStepCost Kteam cteam π b₀ t = ∑ h : Fin t → O,
      coordHistProb (coordPomdpKernel Kteam) b₀ (causalDecentralizedPolicyEquivCoord I P A O π)
          t h *
        pomdpBeliefCost (coordPomdpCost cteam)
          (coordBeliefHistory (coordPomdpKernel Kteam) b₀
            (causalDecentralizedPolicyEquivCoord I P A O π) t h)
          ((causalDecentralizedPolicyEquivCoord I P A O π).prescribe t h) := by
  rw [teamStepCost_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [pomdpBeliefCost_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [toReal_teamHistoryPMF_eq_mul_coordBeliefHistory, mul_assoc]
  rfl

/-- One-step shift law for `PaperLib.ProbabilityTheory.teamStepCost`: conditioning period `t + 1`
on the initial public observation `o₀` shifts `π` by `o₀` and updates `b₀` by Bayes rule. -/
theorem teamStepCost_succ
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ)
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (t : ℕ) :
    teamStepCost Kteam cteam π b₀ (t + 1) = ∑ o₀ : O,
      pomdpObsProb (coordPomdpKernel Kteam) b₀ (fun i ↦ π.act i 0 Fin.elim0) o₀ *
        teamStepCost Kteam cteam (π.shift o₀)
          (pomdpBayesUpdate (coordPomdpKernel Kteam) b₀ (fun i ↦ π.act i 0 Fin.elim0) o₀) t := by
  rw [teamStepCost_def, Fintype.sum_prod_type]
  rw [← (Fin.consEquiv (fun _ : Fin (t + 1) ↦ O)).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o₀ _ ↦ ?_
  rw [teamStepCost_def, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Fin.consEquiv_apply]
  rw [toReal_teamHistoryPMF_succ_cons]
  simp only [Fin.cons_zero, Fin.tail_cons, CausalDecentralizedPolicy.shift_act]
  ring

/-- One-step Bellman recursion for the finite-horizon decentralized team cost
$J_{T+1}(\pi; b_0)$. -/
theorem teamFiniteCost_succ
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) (β : ℝ)
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (T : ℕ) :
    teamFiniteCost Kteam cteam β π b₀ (T + 1) =
      pomdpBeliefCost (coordPomdpCost cteam) b₀ (fun i ↦ π.act i 0 Fin.elim0) +
        β * ∑ o₀ : O, pomdpObsProb (coordPomdpKernel Kteam) b₀ (fun i ↦ π.act i 0 Fin.elim0) o₀ *
          teamFiniteCost Kteam cteam β (π.shift o₀)
            (pomdpBayesUpdate (coordPomdpKernel Kteam) b₀ (fun i ↦ π.act i 0 Fin.elim0) o₀)
            T := by
  calc
    teamFiniteCost Kteam cteam β π b₀ (T + 1)
        = (∑ t ∈ Finset.range T, β ^ (t + 1) * teamStepCost Kteam cteam π b₀ (t + 1)) +
            β ^ 0 * teamStepCost Kteam cteam π b₀ 0 := by
          rw [teamFiniteCost, Finset.sum_range_succ']
      _ = pomdpBeliefCost (coordPomdpCost cteam) b₀ (fun i ↦ π.act i 0 Fin.elim0) +
            ∑ t ∈ Finset.range T, ∑ o₀ : O,
              β * (pomdpObsProb (coordPomdpKernel Kteam) b₀ (fun i ↦ π.act i 0 Fin.elim0) o₀ *
                (β ^ t * teamStepCost Kteam cteam (π.shift o₀)
                  (pomdpBayesUpdate (coordPomdpKernel Kteam) b₀
                    (fun i ↦ π.act i 0 Fin.elim0) o₀) t)) := by
          rw [pow_zero, one_mul, teamStepCost_zero, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [teamStepCost_succ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun o₀ _ ↦ ?_
          rw [pow_succ']
          ring
      _ = pomdpBeliefCost (coordPomdpCost cteam) b₀ (fun i ↦ π.act i 0 Fin.elim0) +
            β * ∑ o₀ : O,
              pomdpObsProb (coordPomdpKernel Kteam) b₀ (fun i ↦ π.act i 0 Fin.elim0) o₀ *
                teamFiniteCost Kteam cteam β (π.shift o₀)
                  (pomdpBayesUpdate (coordPomdpKernel Kteam) b₀
                    (fun i ↦ π.act i 0 Fin.elim0) o₀) T := by
          congr 1
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun o₀ _ ↦ ?_
          rw [teamFiniteCost, Finset.mul_sum, Finset.mul_sum]

/-- **Common-information equivalence (finite horizon)**: $J_T(\pi; b_0)$ equals the recursive
Bayes belief-MDP evaluation of the curried coordinator policy $g_\pi$. -/
theorem teamFiniteCost_eq_coordBeliefEval
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) (β : ℝ) :
    ∀ (T : ℕ) (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))),
      teamFiniteCost Kteam cteam β π b₀ T =
        coordBeliefEval (coordPomdpKernel Kteam) (coordPomdpCost cteam) β
          (causalDecentralizedPolicyEquivCoord I P A O π) b₀ T
  | 0, _, _ => by simp
  | T + 1, π, b₀ => by
    rw [teamFiniteCost_succ, coordBeliefEval_succ]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun o₀ _ ↦ ?_
    congr 1
    rw [teamFiniteCost_eq_coordBeliefEval Kteam cteam β T (π.shift o₀) _,
      causalDecentralizedPolicyEquivCoord_shift]
    rfl

private lemma abs_teamStepCost_le
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    {cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ} {cMax : ℝ}
    (hc : ∀ s a, |cteam s a| ≤ cMax) (π : CausalDecentralizedPolicy I P A O)
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (t : ℕ) :
    |teamStepCost Kteam cteam π b₀ t| ≤ cMax := by
  rw [teamStepCost_def]
  calc |∑ p : (Fin t → O) × (X × (∀ i : I, P i)),
        (teamHistoryPMF Kteam π b₀ t p).toReal * cteam p.2 fun i ↦ π.act i t p.1 (p.2.2 i)|
      ≤ ∑ p : (Fin t → O) × (X × (∀ i : I, P i)),
        |(teamHistoryPMF Kteam π b₀ t p).toReal * cteam p.2 fun i ↦ π.act i t p.1 (p.2.2 i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : (Fin t → O) × (X × (∀ i : I, P i)),
        (teamHistoryPMF Kteam π b₀ t p).toReal * cMax := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hc _ _) ENNReal.toReal_nonneg
    _ = cMax := by
        rw [← Finset.sum_mul, sum_toReal_pmf_eq_one, one_mul]

/-- Summability of the infinite-horizon discounted team cost series when `A i` are finite and
`0 ≤ β < 1`. -/
theorem summable_teamInfiniteCost
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) [∀ i, Finite (A i)]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (π : CausalDecentralizedPolicy I P A O)
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) :
    Summable fun t : ℕ ↦ β ^ t * teamStepCost Kteam cteam π b₀ t := by
  obtain ⟨cMax, _, hc⟩ := exists_team_cost_bound cteam
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_right cMax) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hβ₀]
  exact mul_le_mul_of_nonneg_left (abs_teamStepCost_le Kteam hc π b₀ t) (pow_nonneg hβ₀ t)

/-- Finite-horizon discounted team costs $J_T(\pi; b_0)$ converge to $J_\infty(\pi; b_0)$ as
$T \to \infty$ when `0 ≤ β < 1`. -/
theorem tendsto_teamFiniteCost
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) [∀ i, Finite (A i)]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (π : CausalDecentralizedPolicy I P A O)
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) :
    Tendsto (fun T : ℕ ↦ teamFiniteCost Kteam cteam β π b₀ T) atTop
      (𝓝 (teamInfiniteCost Kteam cteam β π b₀)) :=
  (summable_teamInfiniteCost Kteam cteam hβ₀ hβ₁ π b₀).hasSum.tendsto_sum_nat

section MarkovBeliefPolicies

/-- Filtered belief propagated recursively along observation history `h : Fin t → O` under a
stationary belief-Markov prescription rule `μ : Δ_{S_team} → (∀ i, P i → A i)`. -/
noncomputable def markovBeliefHistory
    (Kcoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → PMF ((X × (∀ i : I, P i)) × O))
    (μ : StdSimplex ℝ (X × (∀ i : I, P i)) → (∀ i : I, P i → A i))
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) :
    ∀ t : ℕ, (Fin t → O) → StdSimplex ℝ (X × (∀ i : I, P i))
  | 0, _ => b₀
  | t + 1, h =>
      let b' := markovBeliefHistory Kcoord μ b₀ t (Fin.init h)
      pomdpBayesUpdate Kcoord b' (μ b') (h (Fin.last t))

omit [Fintype O] in
/-- Base case `t = 0` of `PaperLib.ProbabilityTheory.markovBeliefHistory`. -/
@[simp, grind =]
lemma markovBeliefHistory_zero
    (Kcoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → PMF ((X × (∀ i : I, P i)) × O))
    (μ : StdSimplex ℝ (X × (∀ i : I, P i)) → (∀ i : I, P i → A i))
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (h : Fin 0 → O) :
    markovBeliefHistory Kcoord μ b₀ 0 h = b₀ := by rfl

omit [Fintype O] in
/-- Inductive step `t + 1` of `PaperLib.ProbabilityTheory.markovBeliefHistory`. -/
@[simp, grind =]
lemma markovBeliefHistory_succ
    (Kcoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → PMF ((X × (∀ i : I, P i)) × O))
    (μ : StdSimplex ℝ (X × (∀ i : I, P i)) → (∀ i : I, P i → A i))
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (t : ℕ) (h : Fin (t + 1) → O) :
    markovBeliefHistory Kcoord μ b₀ (t + 1) h =
      pomdpBayesUpdate Kcoord (markovBeliefHistory Kcoord μ b₀ t (Fin.init h))
        (μ (markovBeliefHistory Kcoord μ b₀ t (Fin.init h))) (h (Fin.last t)) := by rfl

omit [Fintype O] in
private lemma markovBeliefHistory_cons
    (Kcoord : (X × (∀ i : I, P i)) → (∀ i : I, P i → A i) → PMF ((X × (∀ i : I, P i)) × O))
    (μ : StdSimplex ℝ (X × (∀ i : I, P i)) → (∀ i : I, P i → A i))
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (o₀ : O) :
    ∀ (t : ℕ) (h : Fin t → O),
      markovBeliefHistory Kcoord μ b₀ (t + 1) (Fin.cons o₀ h) =
        markovBeliefHistory Kcoord μ (pomdpBayesUpdate Kcoord b₀ (μ b₀) o₀) t h
  | 0, h => by
    have h0 : Fin.init (Fin.cons (α := fun _ ↦ O) o₀ h) = Fin.elim0 := fin_elim0_eq _
    rw [markovBeliefHistory_succ, h0, markovBeliefHistory_zero, markovBeliefHistory_zero,
      Fin.last_zero, Fin.cons_zero]
  | t + 1, h => by
    have hinit : Fin.init (Fin.cons (α := fun _ ↦ O) o₀ h) =
        Fin.cons (α := fun _ ↦ O) o₀ (Fin.init h) := by
      ext j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k; rfl
    have hlast : Fin.cons (α := fun _ ↦ O) o₀ h (Fin.last (t + 1)) = h (Fin.last t) := by rfl
    change pomdpBayesUpdate Kcoord
        (markovBeliefHistory Kcoord μ b₀ (t + 1) (Fin.init (Fin.cons (α := fun _ ↦ O) o₀ h)))
        (μ (markovBeliefHistory Kcoord μ b₀ (t + 1) (Fin.init (Fin.cons (α := fun _ ↦ O) o₀ h))))
        ((Fin.cons (α := fun _ ↦ O) o₀ h) (Fin.last (t + 1))) =
      pomdpBayesUpdate Kcoord
        (markovBeliefHistory Kcoord μ (pomdpBayesUpdate Kcoord b₀ (μ b₀) o₀) t (Fin.init h))
        (μ (markovBeliefHistory Kcoord μ (pomdpBayesUpdate Kcoord b₀ (μ b₀) o₀) t (Fin.init h)))
        (h (Fin.last t))
    rw [hinit, hlast, markovBeliefHistory_cons Kcoord μ b₀ o₀ t (Fin.init h)]

/-- Causal decentralized team policy induced by a stationary belief-Markov coordinator rule `μ`
started from initial prior `b₀`. -/
noncomputable def CausalDecentralizedPolicy.ofMarkovBelief
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (μ : StdSimplex ℝ (X × (∀ i : I, P i)) → (∀ i : I, P i → A i))
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) : CausalDecentralizedPolicy I P A O where
  act i t h p := μ (markovBeliefHistory (coordPomdpKernel Kteam) μ b₀ t h) i p

omit [Fintype O] in
/-- Unfolding formula for `PaperLib.ProbabilityTheory.CausalDecentralizedPolicy.ofMarkovBelief`. -/
@[simp, grind =]
lemma CausalDecentralizedPolicy.ofMarkovBelief_act
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (μ : StdSimplex ℝ (X × (∀ i : I, P i)) → (∀ i : I, P i → A i))
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (i : I) (t : ℕ) (h : Fin t → O) (p : P i) :
    (CausalDecentralizedPolicy.ofMarkovBelief Kteam μ b₀).act i t h p =
      μ (markovBeliefHistory (coordPomdpKernel Kteam) μ b₀ t h) i p := by rfl

omit [Fintype O] in
/-- Shifting a belief-Markov decentralized policy by `o₀` equals restarting it at the
Bayes-updated prior `τ(b₀, μ(b₀), o₀)`. -/
@[simp, grind =]
lemma CausalDecentralizedPolicy.ofMarkovBelief_shift
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (μ : StdSimplex ℝ (X × (∀ i : I, P i)) → (∀ i : I, P i → A i))
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) (o₀ : O) :
    (CausalDecentralizedPolicy.ofMarkovBelief Kteam μ b₀).shift o₀ =
      CausalDecentralizedPolicy.ofMarkovBelief Kteam μ
        (pomdpBayesUpdate (coordPomdpKernel Kteam) b₀ (μ b₀) o₀) := by
  ext i t h p
  simp only [CausalDecentralizedPolicy.shift_act, CausalDecentralizedPolicy.ofMarkovBelief_act,
    markovBeliefHistory_cons]

/-- Exact equality between finite-horizon decentralized team cost of a stationary belief-Markov
policy `μ` and iterated policy evaluation `(T^μ)^T 0 (b₀)`. -/
theorem teamFiniteCost_ofMarkovBelief_eq_iterate
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) (β : ℝ)
    (μ : StdSimplex ℝ (X × (∀ i : I, P i)) → (∀ i : I, P i → A i)) :
    ∀ (T : ℕ) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))),
      teamFiniteCost Kteam cteam β (CausalDecentralizedPolicy.ofMarkovBelief Kteam μ b₀) b₀ T =
        ((pomdpPolicyBellmanOp (coordPomdpKernel Kteam) (coordPomdpCost cteam) β μ)^[T] 0) b₀
  | 0, _ => by simp
  | T + 1, b₀ => by
    rw [teamFiniteCost_succ, Function.iterate_succ_apply', pomdpPolicyBellmanOp_apply,
      pomdpBeliefStep_apply]
    have hact : (fun i ↦ (CausalDecentralizedPolicy.ofMarkovBelief Kteam μ b₀).act i 0 Fin.elim0) =
        μ b₀ := by
      ext i p; simp
    rw [hact]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun o₀ _ ↦ ?_
    rw [CausalDecentralizedPolicy.ofMarkovBelief_shift,
      teamFiniteCost_ofMarkovBelief_eq_iterate Kteam cteam β μ T _]

/-- Infinite-horizon decentralized team cost of a stationary belief-Markov policy `μ` equals
the coordinator policy value `pomdpPolicyValue` for `0 ≤ β < 1`. -/
theorem teamInfiniteCost_ofMarkovBelief_eq_pomdpPolicyValue
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) [∀ i, Finite (A i)]
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (μ : StdSimplex ℝ (X × (∀ i : I, P i)) → (∀ i : I, P i → A i))
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) :
    teamInfiniteCost Kteam cteam β (CausalDecentralizedPolicy.ofMarkovBelief Kteam μ b₀) b₀ =
      pomdpPolicyValue (coordPomdpKernel Kteam) (coordPomdpCost cteam) β μ b₀ := by
  have h1 := tendsto_teamFiniteCost Kteam cteam hβ₀ hβ₁
    (CausalDecentralizedPolicy.ofMarkovBelief Kteam μ b₀) b₀
  have h2 := (tendsto_iterate_pomdpPolicyBellmanOp (coordPomdpKernel Kteam)
    (coordPomdpCost cteam) hβ₀ hβ₁ μ b₀).congr
    fun T ↦ (teamFiniteCost_ofMarkovBelief_eq_iterate Kteam cteam β μ T b₀).symm
  exact tendsto_nhds_unique h1 h2

end MarkovBeliefPolicies

section CoordinatorOptimality

variable [∀ i, DecidableEq (P i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Finite-horizon Bellman lower bound: $(\mathcal{T}_{\mathrm{coord}}^T 0)(b_0) \le
J_T(\pi; b_0)$ for every causal decentralized policy `π` and `0 ≤ β`. -/
theorem iterate_pomdpBellmanOp_zero_le_teamFiniteCost
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) :
    ∀ (T : ℕ) (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))),
      ((pomdpBellmanOp (coordPomdpKernel Kteam) (coordPomdpCost cteam) β)^[T] 0) b₀ ≤
        teamFiniteCost Kteam cteam β π b₀ T
  | 0, _, _ => by simp
  | T + 1, π, b₀ => by
    rw [Function.iterate_succ_apply', teamFiniteCost_succ]
    refine (pomdpBellmanOp_le_pomdpBellmanQ (coordPomdpKernel Kteam) (coordPomdpCost cteam) β
      ((pomdpBellmanOp (coordPomdpKernel Kteam) (coordPomdpCost cteam) β)^[T] 0) b₀
      (fun i ↦ π.act i 0 Fin.elim0)).trans ?_
    rw [pomdpBellmanQ_apply, pomdpBeliefStep_apply]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o₀ _ ↦
      mul_le_mul_of_nonneg_left (iterate_pomdpBellmanOp_zero_le_teamFiniteCost Kteam cteam hβ₀ T
        (π.shift o₀) _) (pomdpObsProb_nonneg _ _ _ _)) hβ₀)

/-- Infinite-horizon Bellman lower bound: $V_{\mathrm{coord}}^\ast(b_0) \le J_\infty(\pi; b_0)$
for every causal decentralized policy `π` when `0 ≤ β < 1`. -/
theorem pomdpOptimalValue_le_teamInfiniteCost
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (π : CausalDecentralizedPolicy I P A O) (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) :
    pomdpOptimalValue (coordPomdpKernel Kteam) (coordPomdpCost cteam) β b₀ ≤
      teamInfiniteCost Kteam cteam β π b₀ := by
  have hL : Tendsto (fun T : ℕ ↦
      ((pomdpBellmanOp (coordPomdpKernel Kteam) (coordPomdpCost cteam) β)^[T] 0) b₀) atTop
      (𝓝 (pomdpOptimalValue (coordPomdpKernel Kteam) (coordPomdpCost cteam) β b₀)) :=
    ((BoundedContinuousFunction.evalCLM ℝ b₀).continuous.tendsto _).comp
      (tendsto_iterate_pomdpBellmanOp (coordPomdpKernel Kteam) (coordPomdpCost cteam) hβ₀ hβ₁ 0)
  exact le_of_tendsto_of_tendsto hL (tendsto_teamFiniteCost Kteam cteam hβ₀ hβ₁ π b₀)
    (Eventually.of_forall fun T ↦
      iterate_pomdpBellmanOp_zero_le_teamFiniteCost Kteam cteam hβ₀ T π b₀)

/-- Greedy optimal decentralized team policy induced by $V_{\mathrm{coord}}^\ast$. -/
noncomputable def greedyTeamPolicy
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) (β : ℝ)
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) : CausalDecentralizedPolicy I P A O :=
  CausalDecentralizedPolicy.ofMarkovBelief Kteam
    (pomdpGreedyPolicy (coordPomdpKernel Kteam) (coordPomdpCost cteam) β
      (pomdpOptimalValue (coordPomdpKernel Kteam) (coordPomdpCost cteam) β))
    b₀

/-- Unfolding formula for `PaperLib.ProbabilityTheory.greedyTeamPolicy`. -/
lemma greedyTeamPolicy_def
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) (β : ℝ)
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) :
    greedyTeamPolicy Kteam cteam β b₀ =
      CausalDecentralizedPolicy.ofMarkovBelief Kteam
        (pomdpGreedyPolicy (coordPomdpKernel Kteam) (coordPomdpCost cteam) β
          (pomdpOptimalValue (coordPomdpKernel Kteam) (coordPomdpCost cteam) β))
        b₀ := by rfl

/-- Attainment: for `0 ≤ β < 1`, the greedy decentralized team policy achieves
$J_\infty(\pi^\ast; b_0) = V_{\mathrm{coord}}^\ast(b_0)$. -/
theorem teamInfiniteCost_greedyTeamPolicy_eq
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) :
    teamInfiniteCost Kteam cteam β (greedyTeamPolicy Kteam cteam β b₀) b₀ =
      pomdpOptimalValue (coordPomdpKernel Kteam) (coordPomdpCost cteam) β b₀ := by
  rw [greedyTeamPolicy_def, teamInfiniteCost_ofMarkovBelief_eq_pomdpPolicyValue Kteam cteam hβ₀ hβ₁,
    pomdpPolicyValue_pomdpGreedyPolicy_eq _ _ hβ₀ hβ₁]

/-- **Common-information optimality equivalence (infinite horizon)**: for `0 ≤ β < 1`, the
optimal coordinator POMDP value equals the infimum of $J_\infty(\pi; b_0)$ over all causal
decentralized team policies `π`. -/
theorem pomdpOptimalValue_eq_sInf_teamInfiniteCost
    (Kteam : X × (∀ i : I, P i) → (∀ i : I, A i) → PMF ((X × (∀ i : I, P i)) × O))
    (cteam : X × (∀ i : I, P i) → (∀ i : I, A i) → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (b₀ : StdSimplex ℝ (X × (∀ i : I, P i))) :
    pomdpOptimalValue (coordPomdpKernel Kteam) (coordPomdpCost cteam) β b₀ =
      sInf (Set.range fun π : CausalDecentralizedPolicy I P A O ↦
        teamInfiniteCost Kteam cteam β π b₀) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨greedyTeamPolicy Kteam cteam β b₀, rfl⟩⟩ ?_
    rintro _ ⟨π, rfl⟩
    exact pomdpOptimalValue_le_teamInfiniteCost Kteam cteam hβ₀ hβ₁ π b₀
  · refine csInf_le ⟨pomdpOptimalValue (coordPomdpKernel Kteam) (coordPomdpCost cteam) β b₀, ?_⟩ ?_
    · rintro _ ⟨π, rfl⟩
      exact pomdpOptimalValue_le_teamInfiniteCost Kteam cteam hβ₀ hβ₁ π b₀
    · exact ⟨greedyTeamPolicy Kteam cteam β b₀,
        teamInfiniteCost_greedyTeamPolicy_eq Kteam cteam hβ₀ hβ₁ b₀⟩

end CoordinatorOptimality

end CostsAndEquivalence

end PathwiseRolloutAndBayes

section BoolTeamWitnesses

private noncomputable def twoAgentBoolKernel :
    (Bool × (Fin 2 → Bool)) → (Fin 2 → Bool) → PMF ((Bool × (Fin 2 → Bool)) × Bool) :=
  fun _ _ ↦ PMF.pure ((true, fun _ ↦ true), true)

private def twoAgentBoolCost : (Bool × (Fin 2 → Bool)) → (Fin 2 → Bool) → ℝ :=
  fun s a ↦ if a 0 = s.1 ∧ a 1 = s.2 1 then 0 else 1

private lemma twoAgentBool_teamHistoryPMF_succ_eq_zero
    (π : CausalDecentralizedPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool) Bool)
    (b₀ : StdSimplex ℝ (Bool × (Fin 2 → Bool))) (t : ℕ) (h : Fin (t + 1) → Bool)
    {s : Bool × (Fin 2 → Bool)} (hs : s ≠ (true, fun _ ↦ true)) :
    teamHistoryPMF twoAgentBoolKernel π b₀ (t + 1) (h, s) = 0 := by
  rw [teamHistoryPMF_succ, PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun p ↦ ?_
  have hzmap : ((twoAgentBoolKernel p.2 fun i ↦ π.act i t p.1 (p.2.2 i)).map
      fun q ↦ (Fin.snoc p.1 q.2, q.1)) (h, s) = 0 := by
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun q ↦ ?_
    by_cases hq : q = ((true, fun _ ↦ true), true)
    · subst hq
      have hne : (h, s) ≠ (Fin.snoc p.1 true, (true, fun _ ↦ true)) :=
        fun heq ↦ hs (congrArg Prod.snd heq)
      simp [hne]
    · simp [twoAgentBoolKernel, PMF.pure_apply, hq]
  rw [hzmap, mul_zero]

private lemma twoAgentBool_good_inf_le :
    let b₀ : StdSimplex ℝ (Bool × (Fin 2 → Bool)) := StdSimplex.barycenter
    let μGood : StdSimplex ℝ (Bool × (Fin 2 → Bool)) → (Fin 2 → Bool → Bool) :=
      fun _ i p ↦ if i = 0 then true else p
    let πGood := CausalDecentralizedPolicy.ofMarkovBelief twoAgentBoolKernel μGood b₀
    teamInfiniteCost twoAgentBoolKernel twoAgentBoolCost (1 / 2) πGood b₀ ≤ 1 / 2 := by
  intro b₀ μGood πGood
  have hgood0 : teamStepCost twoAgentBoolKernel twoAgentBoolCost πGood b₀ 0 ≤ 1 / 2 := by
    rw [teamStepCost_zero, pomdpBeliefCost_apply]
    have hb : ∀ s : Bool × (Fin 2 → Bool), b₀.weights s = 1 / 8 := fun s ↦ by
      rw [StdSimplex.weights_barycenter_apply, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      norm_num
    have hc : ∀ s : Bool × (Fin 2 → Bool),
        coordPomdpCost twoAgentBoolCost s (fun i ↦ πGood.act i 0 Fin.elim0) =
          if s.1 then 0 else 1 := fun s ↦ by
      cases hs1 : s.1 <;> simp [coordPomdpCost, twoAgentBoolCost, πGood, μGood, hs1]
    simp_rw [hb, hc, ← Finset.mul_sum]
    have hsum : (∑ s : Bool × (Fin 2 → Bool), if s.1 then (0 : ℝ) else 1) = 4 := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [Fintype.card_bool]
    rw [hsum]
    norm_num
  have hgood_succ : ∀ t : ℕ,
      teamStepCost twoAgentBoolKernel twoAgentBoolCost πGood b₀ (t + 1) = 0 := fun t ↦ by
    rw [teamStepCost_def, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : s = (true, fun _ ↦ true)
    · subst hs
      have hcost0 : twoAgentBoolCost (true, fun _ ↦ true)
          (fun i ↦ πGood.act i (t + 1) h true) = 0 := by
        simp [πGood, μGood, twoAgentBoolCost]
      rw [hcost0, mul_zero]
    · rw [twoAgentBool_teamHistoryPMF_succ_eq_zero πGood b₀ t h hs, ENNReal.toReal_zero, zero_mul]
  rw [teamInfiniteCost_def]
  refine (tsum_eq_single 0 fun t ht ↦ ?_).trans_le (by simpa using hgood0)
  rcases Nat.exists_eq_succ_of_ne_zero ht with ⟨k, rfl⟩
  rw [hgood_succ k, mul_zero]

private lemma twoAgentBool_const_stepCost_succ (t : ℕ) :
    let b₀ : StdSimplex ℝ (Bool × (Fin 2 → Bool)) := StdSimplex.barycenter
    let πConst : CausalDecentralizedPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool) Bool :=
      ⟨fun _ _ _ _ ↦ false⟩
    teamStepCost twoAgentBoolKernel twoAgentBoolCost πConst b₀ (t + 1) = 1 := by
  intro b₀ πConst
  rw [teamStepCost_def, Fintype.sum_prod_type]
  have hcost_one : ∀ (h : Fin (t + 1) → Bool) (s : Bool × (Fin 2 → Bool)),
      (teamHistoryPMF twoAgentBoolKernel πConst b₀ (t + 1) (h, s)).toReal *
        twoAgentBoolCost s (fun i ↦ πConst.act i (t + 1) h (s.2 i)) =
        (teamHistoryPMF twoAgentBoolKernel πConst b₀ (t + 1) (h, s)).toReal := fun h s ↦ by
    by_cases hs : s = (true, fun _ ↦ true)
    · subst hs
      have hc1 : twoAgentBoolCost (true, fun _ ↦ true)
          (fun i ↦ πConst.act i (t + 1) h true) = 1 := by
        simp [πConst, twoAgentBoolCost]
      rw [hc1, mul_one]
    · rw [twoAgentBool_teamHistoryPMF_succ_eq_zero πConst b₀ t h hs, ENNReal.toReal_zero, zero_mul]
  calc ∑ h : Fin (t + 1) → Bool, ∑ s : Bool × (Fin 2 → Bool),
        (teamHistoryPMF twoAgentBoolKernel πConst b₀ (t + 1) (h, s)).toReal *
          twoAgentBoolCost s (fun i ↦ πConst.act i (t + 1) h (s.2 i))
      = ∑ h : Fin (t + 1) → Bool, ∑ s : Bool × (Fin 2 → Bool),
          (teamHistoryPMF twoAgentBoolKernel πConst b₀ (t + 1) (h, s)).toReal := by
        refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun s _ ↦ hcost_one h s
    _ = ∑ p : (Fin (t + 1) → Bool) × (Bool × (Fin 2 → Bool)),
          (teamHistoryPMF twoAgentBoolKernel πConst b₀ (t + 1) p).toReal :=
        (Fintype.sum_prod_type fun p : (Fin (t + 1) → Bool) × (Bool × (Fin 2 → Bool)) ↦
          (teamHistoryPMF twoAgentBoolKernel πConst b₀ (t + 1) p).toReal).symm
    _ = 1 := sum_toReal_pmf_eq_one _

private lemma twoAgentBool_greedy_lt_const :
    let b₀ : StdSimplex ℝ (Bool × (Fin 2 → Bool)) := StdSimplex.barycenter
    let πConst : CausalDecentralizedPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool) Bool :=
      ⟨fun _ _ _ _ ↦ false⟩
    teamInfiniteCost twoAgentBoolKernel twoAgentBoolCost (1 / 2)
        (greedyTeamPolicy twoAgentBoolKernel twoAgentBoolCost (1 / 2) b₀) b₀ <
      teamInfiniteCost twoAgentBoolKernel twoAgentBoolCost (1 / 2) πConst b₀ := by
  intro b₀ πConst
  have hβ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hβ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let μGood : StdSimplex ℝ (Bool × (Fin 2 → Bool)) → (Fin 2 → Bool → Bool) :=
    fun _ i p ↦ if i = 0 then true else p
  let πGood := CausalDecentralizedPolicy.ofMarkovBelief twoAgentBoolKernel μGood b₀
  have hgreedy_le : teamInfiniteCost twoAgentBoolKernel twoAgentBoolCost (1 / 2)
      (greedyTeamPolicy twoAgentBoolKernel twoAgentBoolCost (1 / 2) b₀) b₀ ≤ 1 / 2 := by
    rw [teamInfiniteCost_greedyTeamPolicy_eq twoAgentBoolKernel twoAgentBoolCost hβ₀ hβ₁ b₀]
    exact (pomdpOptimalValue_le_teamInfiniteCost twoAgentBoolKernel twoAgentBoolCost hβ₀ hβ₁
      πGood b₀).trans twoAgentBool_good_inf_le
  have hsum : Summable fun t : ℕ ↦ (1 / 2 : ℝ) ^ t *
      teamStepCost twoAgentBoolKernel twoAgentBoolCost πConst b₀ t :=
    summable_teamInfiniteCost twoAgentBoolKernel twoAgentBoolCost hβ₀ hβ₁ πConst b₀
  have hnn : ∀ t : ℕ, 0 ≤ (1 / 2 : ℝ) ^ t *
      teamStepCost twoAgentBoolKernel twoAgentBoolCost πConst b₀ t := fun t ↦ by
    refine mul_nonneg (by positivity) ?_
    rw [teamStepCost_def]
    refine Finset.sum_nonneg fun p _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    dsimp [twoAgentBoolCost]
    split_ifs <;> norm_num
  have h02 : ∑ t ∈ Finset.range 3, (1 / 2 : ℝ) ^ t *
      teamStepCost twoAgentBoolKernel twoAgentBoolCost πConst b₀ t ≤
      teamInfiniteCost twoAgentBoolKernel twoAgentBoolCost (1 / 2) πConst b₀ :=
    hsum.sum_le_tsum (Finset.range 3) (fun t _ ↦ hnn t)
  have hstep0_ge : 0 ≤ teamStepCost twoAgentBoolKernel twoAgentBoolCost πConst b₀ 0 := by
    rw [teamStepCost_zero, pomdpBeliefCost_apply]
    refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (b₀.weights_nonneg s) ?_
    dsimp [coordPomdpCost, twoAgentBoolCost]
    split_ifs <;> norm_num
  have hstep1 := twoAgentBool_const_stepCost_succ 0
  have hstep2 := twoAgentBool_const_stepCost_succ 1
  have hsum3 : (3 / 4 : ℝ) ≤ ∑ t ∈ Finset.range 3, (1 / 2 : ℝ) ^ t *
      teamStepCost twoAgentBoolKernel twoAgentBoolCost πConst b₀ t := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, one_mul, pow_one, hstep1, hstep2]
    have hpow2 : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
    rw [mul_one, mul_one, hpow2]
    calc
      (3 / 4 : ℝ) = (0 + 1 / 2) + 1 / 4 := by norm_num
      _ ≤ (teamStepCost twoAgentBoolKernel twoAgentBoolCost πConst b₀ 0 + 1 / 2) + 1 / 4 :=
        add_le_add (add_le_add hstep0_ge le_rfl) le_rfl
  exact lt_of_le_of_lt hgreedy_le (lt_of_lt_of_le (by norm_num) (hsum3.trans h02))

/-- Positive multi-agent team witness on `Bool`: there exist a two-agent team kernel, cost,
prior belief, and discount factor `1 / 2` for which the greedy belief-Markov coordinator policy
achieves strictly lower infinite-horizon cost than the constant `false` decentralized policy. -/
theorem exists_strictly_better_teamInfiniteCost_bool :
    ∃ (Kteam : (Bool × (Fin 2 → Bool)) → (Fin 2 → Bool) → PMF ((Bool × (Fin 2 → Bool)) × Bool))
      (cteam : (Bool × (Fin 2 → Bool)) → (Fin 2 → Bool) → ℝ)
      (b₀ : StdSimplex ℝ (Bool × (Fin 2 → Bool)))
      (π : CausalDecentralizedPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool) Bool),
      teamInfiniteCost Kteam cteam (1 / 2) (greedyTeamPolicy Kteam cteam (1 / 2) b₀) b₀ <
        teamInfiniteCost Kteam cteam (1 / 2) π b₀ :=
  ⟨twoAgentBoolKernel, twoAgentBoolCost, StdSimplex.barycenter, ⟨fun _ _ _ _ ↦ false⟩,
    twoAgentBool_greedy_lt_const⟩

/-- Negative multi-agent team witness on `Bool`: there exist a two-agent team kernel, cost,
prior belief, and suboptimal decentralized policy whose infinite-horizon cost strictly exceeds
`pomdpOptimalValue`. -/
theorem exists_pomdpOptimalValue_lt_teamInfiniteCost_bool :
    ∃ (Kteam : (Bool × (Fin 2 → Bool)) → (Fin 2 → Bool) → PMF ((Bool × (Fin 2 → Bool)) × Bool))
      (cteam : (Bool × (Fin 2 → Bool)) → (Fin 2 → Bool) → ℝ)
      (b₀ : StdSimplex ℝ (Bool × (Fin 2 → Bool)))
      (π : CausalDecentralizedPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool) Bool),
      pomdpOptimalValue (coordPomdpKernel Kteam) (coordPomdpCost cteam) (1 / 2) b₀ <
        teamInfiniteCost Kteam cteam (1 / 2) π b₀ := by
  refine ⟨twoAgentBoolKernel, twoAgentBoolCost, StdSimplex.barycenter, ⟨fun _ _ _ _ ↦ false⟩, ?_⟩
  rw [← teamInfiniteCost_greedyTeamPolicy_eq twoAgentBoolKernel twoAgentBoolCost
    (by norm_num) (by norm_num) StdSimplex.barycenter]
  exact twoAgentBool_greedy_lt_const

end BoolTeamWitnesses

end PaperLib.ProbabilityTheory
