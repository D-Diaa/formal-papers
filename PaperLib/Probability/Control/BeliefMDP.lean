module

public import PaperLib.Probability.Control.CountableBellman
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Partially Observable Markov Decision Processes and Belief MDPs

This module develops discounted partially observable Markov decision processes (POMDPs) with
transition-observation kernel $K : X \to A \to \mathrm{PMF}(X \times Z)$ and stage cost
$c : X \to A \to \mathbb{R}$ by reducing history-dependent causal POMDP control to the
countable-state belief Markov decision process on $\mathrm{PMF}\,X$ from
`PaperLib.Probability.Control.CountableBellman`:

1. **Bayesian filtering & belief-MDP kernel**: observation marginal kernel `pomdpObsKernel`,
   Bayesian posterior belief update `pomdpBeliefUpdate`, exact disintegration identities
   (`pomdpObsKernel_mul_pomdpBeliefUpdate`, `pomdpBeliefUpdate_eq_of_mul_eq`,
   `pomdpObsKernel_toReal_mul_pomdpBeliefUpdate`), expected belief cost
   `pomdpExpectedBeliefCost`, and belief-state MDP transition kernel `pomdpBeliefMdpKernel`.
2. **Causal POMDP strategies & trajectory laws**: history-dependent randomized causal POMDP
   strategies `CausalPomdpStrategy` (`.ofDeterministic`, `.ofStationaryBelief`), belief trace
   `pomdpBeliefTrace`, joint latent-state and history trajectory law `pomdpTrajLaw`, observable
   history marginal `pomdpHistLaw`, stage and discounted expected costs (`pomdpStageCost`,
   `pomdpDiscountedCost`), and uniform cost bounds and summability (`abs_pomdpStageCost_le`,
   `summable_pomdpDiscountedCost`, `abs_pomdpDiscountedCost_le`).
3. **Sufficiency of beliefs & POMDP Bellman optimality**: exact trajectory-law factorization
   `pomdpTrajLaw_eq_histLaw_mul_beliefTrace`, stage-cost belief reduction
   `pomdpStageCost_eq_beliefCost`, trajectory-cost equivalence for stationary belief policies
   `pomdpDiscountedCost_ofStationaryBelief_eq`, global optimality lower bound
   `pomdpBeliefOptimalValue_le_discountedCost`, greedy stationary belief optimality
   `pomdpDiscountedCost_greedyBeliefRule_eq`, and global infimum characterization
   `pomdpBeliefOptimalValue_eq_sInf_discountedCost`.
4. **Reachable belief subspace & two-state witness**: inductive reachable belief subspace
   `ReachablePomdpBelief`, trace invariance `pomdpBeliefTrace_reachable`, countability for
   countable action/observation spaces `countable_subtype_reachablePomdpBelief`, restricted
   belief kernel `reachablePomdpBeliefMdpKernel`, bisimulation invariance of $V^*$ and $Q^*$
   (`pomdpBeliefOptimalValue_reachable_eq`, `pomdpBeliefOptimalQValue_reachable_eq`), and an
   explicit two-state `Bool` witness `exists_nontrivial_pomdp_belief`.

## Main declarations

* `ProbabilityTheory.pomdpObsKernel`, `ProbabilityTheory.pomdpBeliefUpdate`,
  `ProbabilityTheory.pomdpObsKernel_mul_pomdpBeliefUpdate`,
  `ProbabilityTheory.pomdpBeliefUpdate_eq_of_mul_eq`,
  `ProbabilityTheory.pomdpObsKernel_toReal_mul_pomdpBeliefUpdate`,
  `ProbabilityTheory.pomdpExpectedBeliefCost`, `ProbabilityTheory.abs_pomdpExpectedBeliefCost_le`,
  `ProbabilityTheory.pomdpBeliefMdpKernel`: Bayesian observation marginal, posterior belief update,
  disintegration identities, belief stage cost, and belief MDP kernel.
* `ProbabilityTheory.CausalPomdpStrategy`, `ProbabilityTheory.CausalPomdpStrategy.ofDeterministic`,
  `ProbabilityTheory.CausalPomdpStrategy.ofStationaryBelief`, `ProbabilityTheory.pomdpBeliefTrace`,
  `ProbabilityTheory.pomdpTrajLaw`, `ProbabilityTheory.pomdpHistLaw`,
  `ProbabilityTheory.pomdpStageCost`, `ProbabilityTheory.pomdpDiscountedCost`,
  `ProbabilityTheory.abs_pomdpStageCost_le`, `ProbabilityTheory.summable_pomdpDiscountedCost`,
  `ProbabilityTheory.abs_pomdpDiscountedCost_le`: causal POMDP strategies, belief filtering trace,
  trajectory and history laws, and discounted expected cost.
* `ProbabilityTheory.pomdpTrajLaw_eq_histLaw_mul_beliefTrace`,
  `ProbabilityTheory.pomdpStageCost_eq_beliefCost`,
  `ProbabilityTheory.pomdpDiscountedCost_ofStationaryBelief_eq`,
  `ProbabilityTheory.pomdpBeliefOptimalValue_le_discountedCost`,
  `ProbabilityTheory.pomdpDiscountedCost_greedyBeliefRule_eq`,
  `ProbabilityTheory.pomdpBeliefOptimalValue_eq_sInf_discountedCost`: belief sufficiency and
  Bellman optimality of stationary greedy belief policies over all causal POMDP strategies.
* `ProbabilityTheory.ReachablePomdpBelief`, `ProbabilityTheory.pomdpBeliefTrace_reachable`,
  `ProbabilityTheory.countable_subtype_reachablePomdpBelief`,
  `ProbabilityTheory.reachablePomdpBeliefMdpKernel`,
  `ProbabilityTheory.pomdpBeliefOptimalValue_reachable_eq`,
  `ProbabilityTheory.pomdpBeliefOptimalQValue_reachable_eq`,
  `ProbabilityTheory.exists_nontrivial_pomdp_belief`: reachable belief subspace countability,
  bisimulation invariance, and concrete two-state `Bool` POMDP witness.
-/

@[expose] public section

open Filter Finset Function Topology
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

section BeliefPmfHelpers

private lemma tsum_pmf_toReal_eq_one {α : Type*} (p : PMF α) :
    ∑' a : α, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

private lemma summable_pmf_mul_of_bdd {α : Type*} (p : PMF α) {f : α → ℝ} {M : ℝ}
    (hf : ∀ a, |f a| ≤ M) :
    Summable fun a : α ↦ (p a).toReal * f a := by
  refine Summable.of_norm_bounded
    ((ENNReal.summable_toReal p.tsum_coe_ne_top).mul_right M) fun a ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg

private lemma abs_tsum_pmf_mul_le {α : Type*} (p : PMF α) {f : α → ℝ} {M : ℝ}
    (hf : ∀ a, |f a| ≤ M) :
    |∑' a : α, (p a).toReal * f a| ≤ M := by
  obtain ⟨a₀, _⟩ := p.support_nonempty
  have hM : 0 ≤ M := (abs_nonneg (f a₀)).trans (hf a₀)
  calc
    |∑' a : α, (p a).toReal * f a|
        ≤ ∑' a : α, ‖(p a).toReal * f a‖ :=
          norm_tsum_le_tsum_norm (summable_pmf_mul_of_bdd p hf).norm
    _ = ∑' a : α, (p a).toReal * |f a| :=
      tsum_congr fun a ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑' a : α, (p a).toReal * M :=
      Summable.tsum_le_tsum
        (fun a ↦ mul_le_mul_of_nonneg_left (hf a) ENNReal.toReal_nonneg)
        (summable_pmf_mul_of_bdd p fun a ↦ by rw [abs_abs]; exact hf a)
        ((ENNReal.summable_toReal p.tsum_coe_ne_top).mul_right M)
    _ = M := by rw [tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]

private lemma tsum_pmf_bind_mul {α β : Type*} (p : PMF α) (q : α → PMF β) {f : β → ℝ} {M : ℝ}
    (hf : ∀ b, |f b| ≤ M) :
    ∑' b : β, ((p.bind q) b).toReal * f b =
      ∑' a : α, (p a).toReal * ∑' b : β, (q a b).toReal * f b := by
  obtain ⟨b₀, _⟩ := (p.bind q).support_nonempty
  have hM : 0 ≤ M := (abs_nonneg (f b₀)).trans (hf b₀)
  have hG : Summable fun ab : α × β ↦ (p ab.1).toReal * (q ab.1 ab.2).toReal * M := by
    rw [summable_prod_of_nonneg fun ab ↦ by positivity]
    refine ⟨fun a ↦ ((ENNReal.summable_toReal (q a).tsum_coe_ne_top).mul_left
      ((p a).toReal)).mul_right M, ?_⟩
    have hsimp : (fun a ↦ ∑' b : β, (p a).toReal * (q a b).toReal * M) =
        fun a ↦ (p a).toReal * M := by
      ext a
      rw [tsum_mul_right, tsum_mul_left, tsum_pmf_toReal_eq_one, mul_one]
    rw [hsimp]
    exact (ENNReal.summable_toReal p.tsum_coe_ne_top).mul_right M
  have hF : Summable (Function.uncurry fun a b ↦ (p a).toReal * (q a b).toReal * f b) := by
    refine Summable.of_norm_bounded hG fun ab ↦ ?_
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hf ab.2)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hbind : ∀ b : β, ((p.bind q) b).toReal * f b =
      ∑' a : α, (p a).toReal * (q a b).toReal * f b := fun b ↦ by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq
      (fun a ↦ ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b)), ← tsum_mul_right]
    exact tsum_congr fun a ↦ by rw [ENNReal.toReal_mul]
  simp_rw [hbind]
  rw [hF.tsum_comm]
  exact tsum_congr fun a ↦ by simp_rw [mul_assoc, tsum_mul_left]

private lemma tsum_pmf_map_mul {α β : Type*} (p : PMF α) (g : α → β) {f : β → ℝ} {M : ℝ}
    (hf : ∀ b, |f b| ≤ M) :
    ∑' b : β, ((p.map g) b).toReal * f b = ∑' a : α, (p a).toReal * f (g a) := by
  rw [← PMF.bind_pure_comp, tsum_pmf_bind_mul p (PMF.pure ∘ g) hf]
  refine tsum_congr fun a ↦ ?_
  congr 1
  rw [tsum_eq_single (g a)]
  · simp
  · intro b hb
    simp [PMF.pure_apply, hb]

private lemma tsum_pmf_map_mul_of_finite {α β : Type*} [Finite α] (p : PMF α) (g : α → β)
    (f : β → ℝ) :
    ∑' b : β, ((p.map g) b).toReal * f b = ∑' a : α, (p a).toReal * f (g a) := by
  classical
  have hfin : Fintype α := Fintype.ofFinite α
  let M : ℝ := ∑ a : α, |f (g a)|
  have hf : ∀ b : β, |if b ∈ Finset.univ.image g then f b else 0| ≤ M := fun b ↦ by
    split_ifs with hb
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (f (g x))) (Finset.mem_univ a)
    · simpa using Finset.sum_nonneg fun x _ ↦ abs_nonneg (f (g x))
  have hsupp : ∀ b : β, ((p.map g) b).toReal * f b =
      ((p.map g) b).toReal * (if b ∈ Finset.univ.image g then f b else 0) := fun b ↦ by
    by_cases hb : b ∈ Finset.univ.image g
    · simp [hb]
    · have hzero : (p.map g) b = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro a
        simp [show b ≠ g a from fun h ↦ hb (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))]
      simp [hb, hzero]
  simp_rw [hsupp]
  rw [tsum_pmf_map_mul p g hf]
  refine tsum_congr fun a ↦ ?_
  simp [Finset.mem_image_of_mem g (Finset.mem_univ a)]

private lemma tsum_pmf_map_mul_ennreal {α β : Type*} (p : PMF α) (g : α → β) (F : β → ℝ≥0∞) :
    ∑' b : β, (p.map g) b * F b = ∑' a : α, p a * F (g a) := by
  classical
  have hmap : ∀ b : β, (p.map g) b * F b = ∑' a : α, (if b = g a then p a else 0) * F b :=
    fun b ↦ by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  simp_rw [hmap]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [tsum_eq_single (g a)]
  · simp
  · intro b hb
    simp [hb]

end BeliefPmfHelpers

section BeliefFiltering

/-- Observation marginal kernel $O(\cdot \mid \pi, a) \in \mathrm{PMF}\,Z$ obtained by
marginalizing the joint next-state and observation law $(\pi \mathbin{\gg\!=} K(\cdot, a))$ onto
$Z$. -/
noncomputable def pomdpObsKernel {X A Z : Type*} (K : X → A → PMF (X × Z)) (π : PMF X)
    (a : A) : PMF Z :=
  π.bind fun x ↦ (K x a).map Prod.snd

/-- Definitional formula for `pomdpObsKernel K π a`. -/
lemma pomdpObsKernel_def {X A Z : Type*} (K : X → A → PMF (X × Z)) (π : PMF X) (a : A) :
    pomdpObsKernel K π a = π.bind fun x ↦ (K x a).map Prod.snd :=
  rfl

/-- Pointwise evaluation of `pomdpObsKernel K π a` at observation `z`. -/
@[simp, grind =]
lemma pomdpObsKernel_apply {X A Z : Type*} (K : X → A → PMF (X × Z)) (π : PMF X) (a : A)
    (z : Z) :
    pomdpObsKernel K π a z = ∑' x : X, π x * ∑' x' : X, K x a (x', z) := by
  rw [pomdpObsKernel_def, PMF.bind_apply]
  exact tsum_congr fun x ↦ by rw [PMF.map_snd_apply]

/-- Bayesian posterior belief update $\tau(\pi, a, z) \in \mathrm{PMF}\,X$ given prior belief
$\pi$, action $a$, and observation $z$: returns the normalized posterior
$(\pi \mathbin{\gg\!=} K(\cdot, a))(\cdot, z) / O(z \mid \pi, a)$ whenever $O(z \mid \pi, a) \ne 0$,
and falls back to the predictive next-state marginal $(\pi \mathbin{\gg\!=} K(\cdot, a))_X$ on
zero-probability observations. -/
noncomputable def pomdpBeliefUpdate {X A Z : Type*} (K : X → A → PMF (X × Z)) (π : PMF X)
    (a : A) (z : Z) : PMF X := by
  classical
  have hsum : (∑' x' : X, (π.bind fun x ↦ K x a) (x', z)) = pomdpObsKernel K π a z := by
    rw [pomdpObsKernel_def, ← PMF.map_bind, PMF.map_snd_apply]
  by_cases h : pomdpObsKernel K π a z = 0
  · exact π.bind fun x ↦ (K x a).map Prod.fst
  · refine PMF.normalize (fun x' ↦ (π.bind fun x ↦ K x a) (x', z)) ?_ ?_
    · rwa [hsum]
    · rw [hsum]
      exact (pomdpObsKernel K π a).apply_ne_top z

/-- Definitional formula for `pomdpBeliefUpdate K π a z`. -/
lemma pomdpBeliefUpdate_def {X A Z : Type*} (K : X → A → PMF (X × Z)) (π : PMF X)
    (a : A) (z : Z) :
    pomdpBeliefUpdate K π a z = by
      classical
      have hsum : (∑' x' : X, (π.bind fun x ↦ K x a) (x', z)) = pomdpObsKernel K π a z := by
        rw [pomdpObsKernel_def, ← PMF.map_bind, PMF.map_snd_apply]
      by_cases h : pomdpObsKernel K π a z = 0
      · exact π.bind fun x ↦ (K x a).map Prod.fst
      · refine PMF.normalize (fun x' ↦ (π.bind fun x ↦ K x a) (x', z)) ?_ ?_
        · rwa [hsum]
        · rw [hsum]
          exact (pomdpObsKernel K π a).apply_ne_top z :=
  rfl

/-- Pointwise evaluation of `pomdpBeliefUpdate K π a z` at latent state `x'`. -/
@[simp, grind =]
lemma pomdpBeliefUpdate_apply {X A Z : Type*} (K : X → A → PMF (X × Z)) (π : PMF X)
    (a : A) (z : Z) (x' : X) :
    pomdpBeliefUpdate K π a z x' =
      if ∑' x : X, π x * ∑' x'' : X, K x a (x'', z) = 0 then
        ∑' x : X, π x * ∑' z' : Z, K x a (x', z')
      else
        (∑' x : X, π x * K x a (x', z)) / ∑' x : X, π x * ∑' x'' : X, K x a (x'', z) := by
  classical
  rw [pomdpBeliefUpdate_def]
  split_ifs with h h1 h2
  · rw [PMF.bind_apply]
    exact tsum_congr fun x ↦ by rw [PMF.map_fst_apply]
  · rw [← pomdpObsKernel_apply] at h1
    exact absurd h h1
  · rw [← pomdpObsKernel_apply] at h2
    exact absurd h2 h
  · have hsum : (∑' x'' : X, (π.bind fun x ↦ K x a) (x'', z)) = pomdpObsKernel K π a z := by
      rw [pomdpObsKernel_def, ← PMF.map_bind, PMF.map_snd_apply]
    rw [PMF.normalize_apply, hsum, div_eq_mul_inv, PMF.bind_apply, pomdpObsKernel_apply]

/-- Pointwise evaluation of `pomdpBeliefUpdate K π a z` expressed directly in terms of
`pomdpObsKernel` and `PMF.bind`. -/
lemma pomdpBeliefUpdate_apply_eq_ite {X A Z : Type*} (K : X → A → PMF (X × Z)) (π : PMF X)
    (a : A) (z : Z) (x' : X) :
    pomdpBeliefUpdate K π a z x' =
      if pomdpObsKernel K π a z = 0 then
        (π.bind fun x ↦ (K x a).map Prod.fst) x'
      else
        (π.bind fun x ↦ K x a) (x', z) / pomdpObsKernel K π a z := by
  simp only [pomdpBeliefUpdate_apply, pomdpObsKernel_apply, PMF.bind_apply, PMF.map_fst_apply]

/-- Exact Bayesian disintegration in `ℝ≥0∞`: for every prior $\pi$, action $a$, observation $z$,
and next state $x'$,
$O(z \mid \pi, a)\,\tau(\pi, a, z)(x') = (\pi \mathbin{\gg\!=} K(\cdot, a))(x', z)$. -/
theorem pomdpObsKernel_mul_pomdpBeliefUpdate {X A Z : Type*} (K : X → A → PMF (X × Z))
    (π : PMF X) (a : A) (z : Z) (x' : X) :
    pomdpObsKernel K π a z * pomdpBeliefUpdate K π a z x' =
      (π.bind fun x ↦ K x a) (x', z) := by
  rw [pomdpBeliefUpdate_apply_eq_ite]
  split_ifs with hz
  · rw [hz, zero_mul]
    have hsum : ∑' x'' : X, (π.bind fun x ↦ K x a) (x'', z) = 0 := by
      rw [← PMF.map_snd_apply, PMF.map_bind, ← pomdpObsKernel_def]
      exact hz
    exact (tsum_eq_zero_iff.mp hsum x').symm
  · exact ENNReal.mul_div_cancel hz ((pomdpObsKernel K π a).apply_ne_top z)

/-- Uniqueness of the Bayesian posterior belief on positive-probability observations: if
$O(z \mid \pi, a) \ne 0$ and $q \in \mathrm{PMF}\,X$ satisfies
$O(z \mid \pi, a)\,q(x') = (\pi \mathbin{\gg\!=} K(\cdot, a))(x', z)$ for all $x'$, then
$q = \tau(\pi, a, z)$. -/
theorem pomdpBeliefUpdate_eq_of_mul_eq {X A Z : Type*} (K : X → A → PMF (X × Z))
    (π : PMF X) (a : A) (z : Z) (hz : pomdpObsKernel K π a z ≠ 0) (q : PMF X)
    (hq : ∀ x', pomdpObsKernel K π a z * q x' = (π.bind fun x ↦ K x a) (x', z)) :
    q = pomdpBeliefUpdate K π a z := by
  ext x'
  have h1 := hq x'
  rw [← pomdpObsKernel_mul_pomdpBeliefUpdate] at h1
  exact (ENNReal.mul_right_inj hz ((pomdpObsKernel K π a).apply_ne_top z)).mp h1

/-- Exact Bayesian disintegration in `ℝ`: for every prior $\pi$, action $a$, observation $z$, and
next state $x'$,
$\mathrm{toReal}(O(z \mid \pi, a))\,\mathrm{toReal}(\tau(\pi, a, z)(x')) =
\mathrm{toReal}((\pi \mathbin{\gg\!=} K(\cdot, a))(x', z))$. -/
theorem pomdpObsKernel_toReal_mul_pomdpBeliefUpdate {X A Z : Type*}
    (K : X → A → PMF (X × Z)) (π : PMF X) (a : A) (z : Z) (x' : X) :
    (pomdpObsKernel K π a z).toReal * (pomdpBeliefUpdate K π a z x').toReal =
      ((π.bind fun x ↦ K x a) (x', z)).toReal := by
  rw [← ENNReal.toReal_mul, pomdpObsKernel_mul_pomdpBeliefUpdate]

/-- Expected stage cost on belief space:
$\bar{c}(\pi, a) = \sum_{x \in X} \pi(x)\,c(x, a)$. -/
noncomputable def pomdpExpectedBeliefCost {X A : Type*} (c : X → A → ℝ) (π : PMF X) (a : A) : ℝ :=
  ∑' x : X, (π x).toReal * c x a

/-- Definitional formula for `pomdpExpectedBeliefCost c π a`. -/
lemma pomdpExpectedBeliefCost_def {X A : Type*} (c : X → A → ℝ) (π : PMF X) (a : A) :
    pomdpExpectedBeliefCost c π a = ∑' x : X, (π x).toReal * c x a :=
  rfl

/-- Pointwise evaluation of `pomdpExpectedBeliefCost c π a`. -/
lemma pomdpExpectedBeliefCost_apply {X A : Type*} (c : X → A → ℝ) (π : PMF X) (a : A) :
    pomdpExpectedBeliefCost c π a = ∑' x : X, (π x).toReal * c x a :=
  rfl

/-- Uniform bound on expected belief stage cost: if $|c(x, a)| \le L$ everywhere, then
$|\bar{c}(\pi, a)| \le L$. -/
theorem abs_pomdpExpectedBeliefCost_le {X A : Type*} {c : X → A → ℝ} {L : ℝ}
    (hc : ∀ x a, |c x a| ≤ L) (π : PMF X) (a : A) :
    |pomdpExpectedBeliefCost c π a| ≤ L :=
  abs_tsum_pmf_mul_le π fun x ↦ hc x a

/-- Belief-space MDP transition kernel $\bar{P}(\cdot \mid \pi, a)$ on `PMF X` given by
pushing forward the observation marginal $O(\cdot \mid \pi, a)$ along the Bayesian update
map $z \mapsto \tau(\pi, a, z)$. -/
noncomputable def pomdpBeliefMdpKernel {X A Z : Type*} (K : X → A → PMF (X × Z))
    (π : PMF X) (a : A) : PMF (PMF X) :=
  (pomdpObsKernel K π a).map (pomdpBeliefUpdate K π a)

/-- Definitional formula for `pomdpBeliefMdpKernel K π a`. -/
lemma pomdpBeliefMdpKernel_def {X A Z : Type*} (K : X → A → PMF (X × Z)) (π : PMF X) (a : A) :
    pomdpBeliefMdpKernel K π a = (pomdpObsKernel K π a).map (pomdpBeliefUpdate K π a) :=
  rfl

/-- Pointwise evaluation of `pomdpBeliefMdpKernel K π a`. -/
lemma pomdpBeliefMdpKernel_apply {X A Z : Type*} (K : X → A → PMF (X × Z)) (π : PMF X)
    (a : A) :
    pomdpBeliefMdpKernel K π a = (pomdpObsKernel K π a).map (pomdpBeliefUpdate K π a) :=
  rfl

end BeliefFiltering

section PomdpStrategies

/-- History-dependent randomized causal POMDP strategy: at stage $t \in \mathbb{N}$, maps the
observed action-observation history $h : \mathrm{Fin}\,t \to A \times Z$ to an action
distribution in `PMF A`. -/
def CausalPomdpStrategy (A Z : Type*) : Type _ :=
  (t : ℕ) → (Fin t → A × Z) → PMF A

/-- Embed a deterministic history-dependent POMDP policy
$d_t : (\mathrm{Fin}\,t \to A \times Z) \to A$ into `CausalPomdpStrategy A Z`. -/
noncomputable def CausalPomdpStrategy.ofDeterministic {A Z : Type*}
    (d : ∀ t : ℕ, (Fin t → A × Z) → A) : CausalPomdpStrategy A Z :=
  fun t h ↦ PMF.pure (d t h)

/-- Definitional formula for `CausalPomdpStrategy.ofDeterministic d`. -/
lemma CausalPomdpStrategy.ofDeterministic_def {A Z : Type*}
    (d : ∀ t : ℕ, (Fin t → A × Z) → A) :
    CausalPomdpStrategy.ofDeterministic d = fun t h ↦ PMF.pure (d t h) :=
  rfl

/-- Pointwise evaluation of `CausalPomdpStrategy.ofDeterministic d`. -/
@[simp, grind =]
lemma CausalPomdpStrategy.ofDeterministic_apply {A Z : Type*}
    (d : ∀ t : ℕ, (Fin t → A × Z) → A) (t : ℕ) (h : Fin t → A × Z) :
    CausalPomdpStrategy.ofDeterministic d t h = PMF.pure (d t h) :=
  rfl

/-- Recursive Bayesian filtering trace $b_t(h) \in \mathrm{PMF}\,X$ along an action-observation
history $h : \mathrm{Fin}\,t \to A \times Z$, initialized at $b_0(\cdot) = \pi_0$. -/
noncomputable def pomdpBeliefTrace {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X) :
    ∀ t : ℕ, (Fin t → A × Z) → PMF X
  | 0, _ => π₀
  | t + 1, h =>
    pomdpBeliefUpdate K (pomdpBeliefTrace K π₀ t (Fin.init h))
      (h (Fin.last t)).1 (h (Fin.last t)).2

/-- Base case $t = 0$ of `pomdpBeliefTrace`. -/
@[simp, grind =]
lemma pomdpBeliefTrace_zero {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (h : Fin 0 → A × Z) :
    pomdpBeliefTrace K π₀ 0 h = π₀ :=
  rfl

/-- Inductive step $t + 1$ of `pomdpBeliefTrace`. -/
lemma pomdpBeliefTrace_succ {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (t : ℕ) (h : Fin (t + 1) → A × Z) :
    pomdpBeliefTrace K π₀ (t + 1) h =
      pomdpBeliefUpdate K (pomdpBeliefTrace K π₀ t (Fin.init h))
        (h (Fin.last t)).1 (h (Fin.last t)).2 :=
  rfl

/-- Recursive step of `pomdpBeliefTrace` on an appended history `Fin.snoc h (a, z)`. -/
@[simp, grind =]
lemma pomdpBeliefTrace_snoc {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (t : ℕ) (h : Fin t → A × Z) (a : A) (z : Z) :
    pomdpBeliefTrace K π₀ (t + 1) (Fin.snoc h (a, z)) =
      pomdpBeliefUpdate K (pomdpBeliefTrace K π₀ t h) a z := by
  simp [pomdpBeliefTrace]

/-- Embed a stationary deterministic belief-space policy $d : \mathrm{PMF}\,X \to A$ into
`CausalPomdpStrategy A Z` by evaluating $d$ at the filtered belief `pomdpBeliefTrace K π₀ t h`. -/
noncomputable def CausalPomdpStrategy.ofStationaryBelief {X A Z : Type*}
    (K : X → A → PMF (X × Z)) (π₀ : PMF X) (d : PMF X → A) : CausalPomdpStrategy A Z :=
  fun t h ↦ PMF.pure (d (pomdpBeliefTrace K π₀ t h))

/-- Definitional formula for `CausalPomdpStrategy.ofStationaryBelief K π₀ d`. -/
lemma CausalPomdpStrategy.ofStationaryBelief_def {X A Z : Type*}
    (K : X → A → PMF (X × Z)) (π₀ : PMF X) (d : PMF X → A) :
    CausalPomdpStrategy.ofStationaryBelief K π₀ d =
      fun t h ↦ PMF.pure (d (pomdpBeliefTrace K π₀ t h)) :=
  rfl

/-- Pointwise evaluation of `CausalPomdpStrategy.ofStationaryBelief K π₀ d`. -/
@[simp, grind =]
lemma CausalPomdpStrategy.ofStationaryBelief_apply {X A Z : Type*}
    (K : X → A → PMF (X × Z)) (π₀ : PMF X) (d : PMF X → A) (t : ℕ) (h : Fin t → A × Z) :
    CausalPomdpStrategy.ofStationaryBelief K π₀ d t h =
      PMF.pure (d (pomdpBeliefTrace K π₀ t h)) :=
  rfl

/-- Joint distribution
$\mathbb{P}^{\pi_0, \sigma}_t \in \mathrm{PMF}(X \times (\mathrm{Fin}\,t \to A \times Z))$
of the current latent state $x_t$ and observable action-observation history
$h_t = (a_0, z_0, \dots, a_{t-1}, z_{t-1})$ under initial belief $\pi_0$ and strategy $\sigma$. -/
noncomputable def pomdpTrajLaw {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (σ : CausalPomdpStrategy A Z) : ∀ t : ℕ, PMF (X × (Fin t → A × Z))
  | 0 => π₀.map fun x ↦ (x, Fin.elim0)
  | t + 1 =>
    (pomdpTrajLaw K π₀ σ t).bind fun xh ↦
      (σ t xh.2).bind fun a ↦
        (K xh.1 a).map fun xz ↦ (xz.1, (Fin.snoc xh.2 (a, xz.2) : Fin (t + 1) → A × Z))

/-- Base case $t = 0$ of `pomdpTrajLaw`. -/
@[simp, grind =]
lemma pomdpTrajLaw_zero {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (σ : CausalPomdpStrategy A Z) :
    pomdpTrajLaw K π₀ σ 0 = π₀.map fun x ↦ (x, Fin.elim0) :=
  rfl

/-- Inductive step $t + 1$ of `pomdpTrajLaw`. -/
@[simp, grind =]
lemma pomdpTrajLaw_succ {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (σ : CausalPomdpStrategy A Z) (t : ℕ) :
    pomdpTrajLaw K π₀ σ (t + 1) =
      (pomdpTrajLaw K π₀ σ t).bind fun xh ↦
        (σ t xh.2).bind fun a ↦
          (K xh.1 a).map fun xz ↦ (xz.1, (Fin.snoc xh.2 (a, xz.2) : Fin (t + 1) → A × Z)) :=
  rfl

/-- Marginal distribution
$\mathbb{H}^{\pi_0, \sigma}_t \in \mathrm{PMF}(\mathrm{Fin}\,t \to A \times Z)$
of the observable action-observation history at stage $t$. -/
noncomputable def pomdpHistLaw {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (σ : CausalPomdpStrategy A Z) (t : ℕ) : PMF (Fin t → A × Z) :=
  (pomdpTrajLaw K π₀ σ t).map Prod.snd

/-- Definitional formula for `pomdpHistLaw K π₀ σ t`. -/
lemma pomdpHistLaw_def {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (σ : CausalPomdpStrategy A Z) (t : ℕ) :
    pomdpHistLaw K π₀ σ t = (pomdpTrajLaw K π₀ σ t).map Prod.snd :=
  rfl

/-- Pointwise evaluation of `pomdpHistLaw K π₀ σ t` as the latent-state marginal of
`pomdpTrajLaw`. -/
@[simp, grind =]
lemma pomdpHistLaw_apply {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (σ : CausalPomdpStrategy A Z) (t : ℕ) (h : Fin t → A × Z) :
    pomdpHistLaw K π₀ σ t h = ∑' x : X, pomdpTrajLaw K π₀ σ t (x, h) := by
  rw [pomdpHistLaw_def, PMF.map_snd_apply]

/-- Expected stage-$t$ cost under initial belief $\pi_0$, transition-observation kernel $K$,
stage cost $c$, and causal POMDP strategy $\sigma$. -/
noncomputable def pomdpStageCost {X A Z : Type*} [Fintype A]
    (K : X → A → PMF (X × Z)) (c : X → A → ℝ) (π₀ : PMF X)
    (σ : CausalPomdpStrategy A Z) (t : ℕ) : ℝ :=
  ∑' xh : X × (Fin t → A × Z),
    (pomdpTrajLaw K π₀ σ t xh).toReal * ∑ a : A, (σ t xh.2 a).toReal * c xh.1 a

/-- Definitional formula for `pomdpStageCost`. -/
lemma pomdpStageCost_def {X A Z : Type*} [Fintype A]
    (K : X → A → PMF (X × Z)) (c : X → A → ℝ) (π₀ : PMF X)
    (σ : CausalPomdpStrategy A Z) (t : ℕ) :
    pomdpStageCost K c π₀ σ t =
      ∑' xh : X × (Fin t → A × Z),
        (pomdpTrajLaw K π₀ σ t xh).toReal * ∑ a : A, (σ t xh.2 a).toReal * c xh.1 a :=
  rfl

/-- Pointwise evaluation of `pomdpStageCost`. -/
lemma pomdpStageCost_apply {X A Z : Type*} [Fintype A]
    (K : X → A → PMF (X × Z)) (c : X → A → ℝ) (π₀ : PMF X)
    (σ : CausalPomdpStrategy A Z) (t : ℕ) :
    pomdpStageCost K c π₀ σ t =
      ∑' xh : X × (Fin t → A × Z),
        (pomdpTrajLaw K π₀ σ t xh).toReal * ∑ a : A, (σ t xh.2 a).toReal * c xh.1 a :=
  rfl

/-- Infinite-horizon $\beta$-discounted expected cost of causal POMDP strategy $\sigma$ starting
from initial belief $\pi_0$. -/
noncomputable def pomdpDiscountedCost {X A Z : Type*} [Fintype A]
    (K : X → A → PMF (X × Z)) (c : X → A → ℝ) (π₀ : PMF X) (β : ℝ)
    (σ : CausalPomdpStrategy A Z) : ℝ :=
  ∑' t : ℕ, β ^ t * pomdpStageCost K c π₀ σ t

/-- Definitional formula for `pomdpDiscountedCost`. -/
lemma pomdpDiscountedCost_def {X A Z : Type*} [Fintype A]
    (K : X → A → PMF (X × Z)) (c : X → A → ℝ) (π₀ : PMF X) (β : ℝ)
    (σ : CausalPomdpStrategy A Z) :
    pomdpDiscountedCost K c π₀ β σ = ∑' t : ℕ, β ^ t * pomdpStageCost K c π₀ σ t :=
  rfl

/-- Pointwise evaluation of `pomdpDiscountedCost`. -/
lemma pomdpDiscountedCost_apply {X A Z : Type*} [Fintype A]
    (K : X → A → PMF (X × Z)) (c : X → A → ℝ) (π₀ : PMF X) (β : ℝ)
    (σ : CausalPomdpStrategy A Z) :
    pomdpDiscountedCost K c π₀ β σ = ∑' t : ℕ, β ^ t * pomdpStageCost K c π₀ σ t :=
  rfl

/-- Uniform POMDP stage-cost bound: if $|c(x, a)| \le L$ everywhere, then every stage cost
satisfies $|\mathrm{pomdpStageCost}(t)| \le L$. -/
theorem abs_pomdpStageCost_le {X A Z : Type*} [Fintype A]
    (K : X → A → PMF (X × Z)) {c : X → A → ℝ} {L : ℝ} (hc : ∀ x a, |c x a| ≤ L)
    (π₀ : PMF X) (σ : CausalPomdpStrategy A Z) (t : ℕ) :
    |pomdpStageCost K c π₀ σ t| ≤ L := by
  rw [pomdpStageCost_apply]
  refine abs_tsum_pmf_mul_le (pomdpTrajLaw K π₀ σ t) fun xh ↦ ?_
  calc
    |∑ a : A, (σ t xh.2 a).toReal * c xh.1 a|
        ≤ ∑ a : A, |(σ t xh.2 a).toReal * c xh.1 a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : A, (σ t xh.2 a).toReal * |c xh.1 a| :=
      Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ a : A, (σ t xh.2 a).toReal * L :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hc _ _) ENNReal.toReal_nonneg
    _ = L := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Absolute summability of the infinite-horizon discounted POMDP cost series for $0 \le \beta < 1$
and uniformly bounded stage costs. -/
theorem summable_pomdpDiscountedCost {X A Z : Type*} [Fintype A]
    (K : X → A → PMF (X × Z)) {c : X → A → ℝ} (hL : ∃ L, ∀ x a, |c x a| ≤ L)
    (π₀ : PMF X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (σ : CausalPomdpStrategy A Z) :
    Summable fun t : ℕ ↦ β ^ t * pomdpStageCost K c π₀ σ t := by
  obtain ⟨L, hc⟩ := hL
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_right L) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t)]
  exact mul_le_mul_of_nonneg_left (abs_pomdpStageCost_le K hc π₀ σ t) (pow_nonneg hβ₀ t)

/-- Uniform discounted POMDP cost bound $|J^\sigma(\pi_0)| \le L / (1 - \beta)$. -/
theorem abs_pomdpDiscountedCost_le {X A Z : Type*} [Fintype A]
    (K : X → A → PMF (X × Z)) {c : X → A → ℝ} {L : ℝ} (hc : ∀ x a, |c x a| ≤ L)
    (π₀ : PMF X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (σ : CausalPomdpStrategy A Z) :
    |pomdpDiscountedCost K c π₀ β σ| ≤ L / (1 - β) := by
  have hsum := summable_pomdpDiscountedCost K ⟨L, hc⟩ π₀ hβ₀ hβ₁ σ
  calc
    |pomdpDiscountedCost K c π₀ β σ|
        ≤ ∑' t : ℕ, ‖β ^ t * pomdpStageCost K c π₀ σ t‖ :=
          norm_tsum_le_tsum_norm hsum.norm
    _ = ∑' t : ℕ, β ^ t * |pomdpStageCost K c π₀ σ t| :=
      tsum_congr fun t ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t)]
    _ ≤ ∑' t : ℕ, β ^ t * L :=
      Summable.tsum_le_tsum
        (fun t ↦ mul_le_mul_of_nonneg_left (abs_pomdpStageCost_le K hc π₀ σ t)
          (pow_nonneg hβ₀ t))
        (hsum.norm.congr fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t)])
        ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_right L)
    _ = L / (1 - β) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hβ₀ hβ₁, div_eq_mul_inv, mul_comm]

end PomdpStrategies

section BeliefSufficiencyAndOptimality

private lemma pomdpTrajLaw_zero_apply {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (σ : CausalPomdpStrategy A Z) (x : X) (h : Fin 0 → A × Z) :
    pomdpTrajLaw K π₀ σ 0 (x, h) = π₀ x := by
  rw [pomdpTrajLaw_zero, PMF.map_apply, tsum_eq_single x]
  · simp [Subsingleton.elim h Fin.elim0]
  · intro x' hx'
    simp [hx'.symm]

private lemma pomdpHistLaw_zero_apply {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (σ : CausalPomdpStrategy A Z) (h : Fin 0 → A × Z) :
    pomdpHistLaw K π₀ σ 0 h = 1 := by
  rw [pomdpHistLaw_apply]
  simp_rw [pomdpTrajLaw_zero_apply]
  exact π₀.tsum_coe

private lemma pomdpTrajLaw_snoc_apply {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (σ : CausalPomdpStrategy A Z) (t : ℕ) (x' : X) (h : Fin t → A × Z) (a : A) (z : Z) :
    pomdpTrajLaw K π₀ σ (t + 1) (x', Fin.snoc h (a, z)) =
      ∑' x : X, pomdpTrajLaw K π₀ σ t (x, h) * σ t h a * K x a (x', z) := by
  rw [pomdpTrajLaw_succ, PMF.bind_apply, tsum_prod', tsum_comm, tsum_eq_single h]
  · refine tsum_congr fun x ↦ ?_
    rw [mul_assoc]
    congr 1
    rw [PMF.bind_apply, tsum_eq_single a]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single (x', z)]
      · simp
      · rintro ⟨x₁, z₁⟩ hne
        have hne' : ¬ ((x', Fin.snoc h (a, z)) =
            (x₁, (Fin.snoc h (a, z₁) : Fin (t + 1) → A × Z))) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨rfl, hsnoc⟩
          exact hne (congrArg (Prod.mk x') (Prod.mk.inj (Fin.snoc_injective2 hsnoc).2).2.symm)
        simp [hne']
    · intro a' ha'
      have hzero : ((K x a').map fun xz ↦
          (xz.1, (Fin.snoc h (a', xz.2) : Fin (t + 1) → A × Z)))
          (x', Fin.snoc h (a, z)) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        rintro ⟨x₁, z₁⟩
        have hne : ¬ ((x', Fin.snoc h (a, z)) =
            (x₁, (Fin.snoc h (a', z₁) : Fin (t + 1) → A × Z))) := by
          intro heq
          exact ha' (Prod.mk.inj (Fin.snoc_injective2 (Prod.mk.inj heq).2).2).1.symm
        simp [hne]
      simp [hzero]
  · intro h₀ hh₀
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    have hzero : ((σ t h₀).bind fun a' ↦
        (K x a').map fun xz ↦ (xz.1, (Fin.snoc h₀ (a', xz.2) : Fin (t + 1) → A × Z)))
        (x', Fin.snoc h (a, z)) = 0 := by
      rw [PMF.bind_apply, tsum_eq_zero_iff]
      intro a'
      have hmap0 : ((K x a').map fun xz ↦
          (xz.1, (Fin.snoc h₀ (a', xz.2) : Fin (t + 1) → A × Z)))
          (x', Fin.snoc h (a, z)) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        rintro ⟨x₁, z₁⟩
        have hne : ¬ ((x', Fin.snoc h (a, z)) =
            (x₁, (Fin.snoc h₀ (a', z₁) : Fin (t + 1) → A × Z))) := by
          intro heq
          exact hh₀ (Fin.snoc_injective2 (Prod.mk.inj heq).2).1.symm
        simp [hne]
      simp [hmap0]
    simp [hzero]

private lemma pomdpTrajLaw_snoc_step {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (σ : CausalPomdpStrategy A Z) (t : ℕ) (h : Fin t → A × Z) (a : A) (z : Z)
    (ih : ∀ x, pomdpTrajLaw K π₀ σ t (x, h) =
      pomdpHistLaw K π₀ σ t h * pomdpBeliefTrace K π₀ t h x) (y : X) :
    pomdpTrajLaw K π₀ σ (t + 1) (y, Fin.snoc h (a, z)) =
      (pomdpHistLaw K π₀ σ t h * σ t h a *
        pomdpObsKernel K (pomdpBeliefTrace K π₀ t h) a z) *
      pomdpBeliefTrace K π₀ (t + 1) (Fin.snoc h (a, z)) y := by
  rw [pomdpTrajLaw_snoc_apply]
  have hrew : (fun x : X ↦ pomdpTrajLaw K π₀ σ t (x, h) * σ t h a * K x a (y, z)) =
      fun x : X ↦ (pomdpHistLaw K π₀ σ t h * σ t h a) *
        (pomdpBeliefTrace K π₀ t h x * K x a (y, z)) := by
    ext x; rw [ih x]; ring
  rw [hrew, ENNReal.tsum_mul_left, ← PMF.bind_apply (pomdpBeliefTrace K π₀ t h) (fun x ↦ K x a),
    ← pomdpObsKernel_mul_pomdpBeliefUpdate, ← pomdpBeliefTrace_snoc K π₀ t h a z]
  ring

/-- Exact trajectory-law disintegration into observable history marginal and Bayesian belief trace:
$\mathbb{P}^{\pi_0, \sigma}_t(x, h) = \mathbb{H}^{\pi_0, \sigma}_t(h)\,b_t(h)(x)$. -/
theorem pomdpTrajLaw_eq_histLaw_mul_beliefTrace {X A Z : Type*}
    (K : X → A → PMF (X × Z)) (π₀ : PMF X) (σ : CausalPomdpStrategy A Z) :
    ∀ (t : ℕ) (x : X) (h : Fin t → A × Z),
      pomdpTrajLaw K π₀ σ t (x, h) =
        pomdpHistLaw K π₀ σ t h * pomdpBeliefTrace K π₀ t h x
  | 0, x, h => by
    rw [pomdpTrajLaw_zero_apply, pomdpHistLaw_zero_apply, pomdpBeliefTrace_zero, one_mul]
  | t + 1, x', h' => by
    have ih := pomdpTrajLaw_eq_histLaw_mul_beliefTrace K π₀ σ t
    rw [← Fin.snoc_init_self h']
    set h := Fin.init h'
    set a := (h' (Fin.last t)).1
    set z := (h' (Fin.last t)).2
    have hstep := pomdpTrajLaw_snoc_step K π₀ σ t h a z (fun x ↦ ih x h)
    have hhist : pomdpHistLaw K π₀ σ (t + 1) (Fin.snoc h (a, z)) =
        pomdpHistLaw K π₀ σ t h * σ t h a *
          pomdpObsKernel K (pomdpBeliefTrace K π₀ t h) a z := by
      rw [pomdpHistLaw_apply]
      simp_rw [hstep]
      rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    rw [hstep x', hhist]

private lemma pomdpHistLaw_snoc {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (σ : CausalPomdpStrategy A Z) (t : ℕ) (h : Fin t → A × Z) (a : A) (z : Z) :
    pomdpHistLaw K π₀ σ (t + 1) (Fin.snoc h (a, z)) =
      pomdpHistLaw K π₀ σ t h * σ t h a * pomdpObsKernel K (pomdpBeliefTrace K π₀ t h) a z := by
  have hstep := pomdpTrajLaw_snoc_step K π₀ σ t h a z
    (fun x ↦ pomdpTrajLaw_eq_histLaw_mul_beliefTrace K π₀ σ t x h)
  rw [pomdpHistLaw_apply]
  simp_rw [hstep]
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- Stage-cost sufficiency of the filtered belief trace:
$C_t(\pi_0, \sigma) =
\sum_{h} \mathbb{H}^{\pi_0, \sigma}_t(h) \sum_{a \in A} \sigma_t(h)(a)\,\bar{c}(b_t(h), a)$. -/
theorem pomdpStageCost_eq_beliefCost {X A Z : Type*} [Finite X] [Fintype A] [Finite Z]
    (K : X → A → PMF (X × Z)) (c : X → A → ℝ) (π₀ : PMF X)
    (σ : CausalPomdpStrategy A Z) (t : ℕ) :
    pomdpStageCost K c π₀ σ t =
      ∑' h : Fin t → A × Z,
        (pomdpHistLaw K π₀ σ t h).toReal *
          ∑ a : A, (σ t h a).toReal * pomdpExpectedBeliefCost c (pomdpBeliefTrace K π₀ t h) a := by
  have hx : Fintype X := Fintype.ofFinite X
  have hz : Fintype Z := Fintype.ofFinite Z
  rw [pomdpStageCost_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  calc
    ∑ x : X, (pomdpTrajLaw K π₀ σ t (x, h)).toReal * ∑ a : A, (σ t h a).toReal * c x a
        = ∑ x : X, ((pomdpHistLaw K π₀ σ t h).toReal * (pomdpBeliefTrace K π₀ t h x).toReal) *
            ∑ a : A, (σ t h a).toReal * c x a := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [pomdpTrajLaw_eq_histLaw_mul_beliefTrace, ENNReal.toReal_mul]
    _ = (pomdpHistLaw K π₀ σ t h).toReal *
          ∑ x : X, (pomdpBeliefTrace K π₀ t h x).toReal * ∑ a : A, (σ t h a).toReal * c x a := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (pomdpHistLaw K π₀ σ t h).toReal *
          ∑ a : A, (σ t h a).toReal * ∑ x : X, (pomdpBeliefTrace K π₀ t h x).toReal * c x a := by
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (pomdpHistLaw K π₀ σ t h).toReal *
          ∑ a : A, (σ t h a).toReal * pomdpExpectedBeliefCost c (pomdpBeliefTrace K π₀ t h) a := by
          congr 1
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [pomdpExpectedBeliefCost_apply, tsum_fintype]

private noncomputable def pomdpBeliefTraj {X A Z : Type*} (K : X → A → PMF (X × Z))
    (π₀ : PMF X) : ∀ t : ℕ, (Fin t → A × Z) → (Fin (t + 1) → PMF X)
  | 0, _ => fun _ ↦ π₀
  | t + 1, h =>
    Fin.snoc (pomdpBeliefTraj K π₀ t (Fin.init h)) (pomdpBeliefTrace K π₀ (t + 1) h)

private lemma pomdpBeliefTraj_last {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X) :
    ∀ (t : ℕ) (h : Fin t → A × Z), pomdpBeliefTraj K π₀ t h (Fin.last t) = pomdpBeliefTrace K π₀ t h
  | 0, _ => rfl
  | t + 1, h => by simp [pomdpBeliefTraj]

private lemma pomdpBeliefTraj_snoc {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (t : ℕ) (h : Fin t → A × Z) (a : A) (z : Z) :
    pomdpBeliefTraj K π₀ (t + 1) (Fin.snoc h (a, z)) =
      Fin.snoc (pomdpBeliefTraj K π₀ t h)
        (pomdpBeliefUpdate K (pomdpBeliefTrace K π₀ t h) a z) := by
  simp [pomdpBeliefTraj]

private lemma map_pomdpHistLaw_beliefTraj {X A Z : Type*} (K : X → A → PMF (X × Z))
    (π₀ : PMF X) (d : PMF X → A) :
    ∀ t : ℕ,
      (pomdpHistLaw K π₀ (CausalPomdpStrategy.ofStationaryBelief K π₀ d) t).map
          (pomdpBeliefTraj K π₀ t) =
        countableMdpTrajLaw (PMF.pure π₀) (pomdpBeliefMdpKernel K)
          (RandCausalMdpStrategy.ofStationary d) t
  | 0 => by
    ext btraj
    rw [PMF.map_apply, countableMdpTrajLaw_zero, PMF.pure_map, PMF.pure_apply,
      tsum_eq_single (Fin.elim0 : Fin 0 → A × Z)]
    · rw [pomdpHistLaw_zero_apply]
      rfl
    · intro h₀ hh₀
      exact absurd (Subsingleton.elim h₀ Fin.elim0) hh₀
  | t + 1 => by
    classical
    have ih := map_pomdpHistLaw_beliefTraj K π₀ d t
    let σ := CausalPomdpStrategy.ofStationaryBelief K π₀ d
    let σ_mdp := RandCausalMdpStrategy.ofStationary d
    let e : (Fin t → A × Z) × (A × Z) ≃ (Fin (t + 1) → A × Z) :=
      (Equiv.prodComm (Fin t → A × Z) (A × Z)).trans
        (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ A × Z))
    ext btraj
    rw [PMF.map_apply, ← e.tsum_eq, tsum_prod']
    have hlhs : ∀ h : Fin t → A × Z,
        (∑' az : A × Z,
          if btraj = pomdpBeliefTraj K π₀ (t + 1) (e (h, az)) then
            pomdpHistLaw K π₀ σ (t + 1) (e (h, az)) else 0) =
        pomdpHistLaw K π₀ σ t h *
          ∑' z : Z,
            if btraj = Fin.snoc (pomdpBeliefTraj K π₀ t h)
                (pomdpBeliefUpdate K (pomdpBeliefTrace K π₀ t h)
                  (d (pomdpBeliefTrace K π₀ t h)) z)
            then pomdpObsKernel K (pomdpBeliefTrace K π₀ t h)
              (d (pomdpBeliefTrace K π₀ t h)) z else 0 := fun h ↦ by
      rw [tsum_prod', tsum_eq_single (d (pomdpBeliefTrace K π₀ t h))]
      · rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun z ↦ ?_
        have he_eq : e (h, (d (pomdpBeliefTrace K π₀ t h), z)) =
            Fin.snoc h (d (pomdpBeliefTrace K π₀ t h), z) := rfl
        rw [he_eq, pomdpBeliefTraj_snoc, pomdpHistLaw_snoc]
        have hpure : σ t h (d (pomdpBeliefTrace K π₀ t h)) = 1 := by
          dsimp only [σ]
          rw [CausalPomdpStrategy.ofStationaryBelief_apply, PMF.pure_apply_self]
        rw [hpure, mul_one]
        split_ifs <;> simp
      · intro a ha
        refine tsum_eq_zero_iff.mpr fun z ↦ ?_
        have he_eq : e (h, (a, z)) = Fin.snoc h (a, z) := rfl
        rw [he_eq, pomdpHistLaw_snoc]
        have hpure : σ t h a = 0 := by
          dsimp only [σ]
          rw [CausalPomdpStrategy.ofStationaryBelief_apply, PMF.pure_apply_of_ne _ _ ha]
        rw [hpure, mul_zero, zero_mul]
        split_ifs <;> rfl
    refine Eq.trans (tsum_congr fun h ↦
      (tsum_congr fun az ↦ by congr! 1).trans (hlhs h)) ?_
    rw [countableMdpTrajLaw_succ, PMF.bind_apply, ← ih]
    have hrhs : ∀ prev : Fin (t + 1) → PMF X,
        ((σ_mdp t prev).bind fun a ↦
          (pomdpBeliefMdpKernel K (prev (Fin.last t)) a).map
            (fun π' ↦ (Fin.snoc prev π' : Fin (t + 2) → PMF X))) btraj =
        ∑' z : Z,
          if btraj = Fin.snoc prev
              (pomdpBeliefUpdate K (prev (Fin.last t)) (d (prev (Fin.last t))) z)
          then pomdpObsKernel K (prev (Fin.last t)) (d (prev (Fin.last t))) z
          else 0 := fun prev ↦ by
      dsimp only [σ_mdp]
      rw [PMF.bind_apply, tsum_eq_single (d (prev (Fin.last t)))]
      · rw [RandCausalMdpStrategy.ofStationary_apply, PMF.pure_apply_self, one_mul,
          pomdpBeliefMdpKernel_apply, PMF.map_comp, PMF.map_apply]
        refine tsum_congr fun z ↦ ?_
        simp only [Function.comp_apply]
        congr! 1
      · intro a ha
        rw [RandCausalMdpStrategy.ofStationary_apply, PMF.pure_apply_of_ne _ _ ha, zero_mul]
    refine Eq.trans ?_ (tsum_congr fun prev ↦
      congrArg ((PMF.map (pomdpBeliefTraj K π₀ t)
        (pomdpHistLaw K π₀ (CausalPomdpStrategy.ofStationaryBelief K π₀ d) t)) prev * ·)
        (hrhs prev)).symm
    rw [tsum_pmf_map_mul_ennreal]
    exact tsum_congr fun h ↦ by rw [pomdpBeliefTraj_last]

private lemma pomdpStageCost_ofStationaryBelief_eq {X A Z : Type*} [Finite X] [Fintype A] [Finite Z]
    (K : X → A → PMF (X × Z)) (c : X → A → ℝ) (π₀ : PMF X) (d : PMF X → A) (t : ℕ) :
    pomdpStageCost K c π₀ (CausalPomdpStrategy.ofStationaryBelief K π₀ d) t =
      countableMdpStageCost (PMF.pure π₀) (pomdpBeliefMdpKernel K)
        (pomdpExpectedBeliefCost c) (RandCausalMdpStrategy.ofStationary d) t := by
  rw [pomdpStageCost_eq_beliefCost, countableMdpStageCost_apply,
    ← map_pomdpHistLaw_beliefTraj K π₀ d t]
  have hlhs : ∀ h : Fin t → A × Z,
      (∑ a : A, (CausalPomdpStrategy.ofStationaryBelief K π₀ d t h a).toReal *
        pomdpExpectedBeliefCost c (pomdpBeliefTrace K π₀ t h) a) =
        pomdpExpectedBeliefCost c (pomdpBeliefTraj K π₀ t h (Fin.last t))
          (d (pomdpBeliefTraj K π₀ t h (Fin.last t))) := fun h ↦ by
    rw [Finset.sum_eq_single (d (pomdpBeliefTrace K π₀ t h))]
    · rw [CausalPomdpStrategy.ofStationaryBelief_apply, PMF.pure_apply_self, ENNReal.toReal_one,
        one_mul, pomdpBeliefTraj_last]
    · intro a _ ha
      rw [CausalPomdpStrategy.ofStationaryBelief_apply, PMF.pure_apply_of_ne _ _ ha,
        ENNReal.toReal_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hrhs : ∀ btraj : Fin (t + 1) → PMF X,
      (∑ a : A, (RandCausalMdpStrategy.ofStationary d t btraj a).toReal *
        pomdpExpectedBeliefCost c (btraj (Fin.last t)) a) =
        pomdpExpectedBeliefCost c (btraj (Fin.last t)) (d (btraj (Fin.last t))) := fun btraj ↦ by
    rw [Finset.sum_eq_single (d (btraj (Fin.last t)))]
    · rw [RandCausalMdpStrategy.ofStationary_apply, PMF.pure_apply_self, ENNReal.toReal_one,
        one_mul]
    · intro a _ ha
      rw [RandCausalMdpStrategy.ofStationary_apply, PMF.pure_apply_of_ne _ _ ha,
        ENNReal.toReal_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hlhs, hrhs]
  exact (tsum_pmf_map_mul_of_finite
    (pomdpHistLaw K π₀ (CausalPomdpStrategy.ofStationaryBelief K π₀ d) t)
    (pomdpBeliefTraj K π₀ t)
    fun btraj ↦ pomdpExpectedBeliefCost c (btraj (Fin.last t)) (d (btraj (Fin.last t)))).symm

/-- Exact discounted cost equivalence between a stationary belief-based POMDP policy and the
corresponding stationary policy in the belief MDP. -/
theorem pomdpDiscountedCost_ofStationaryBelief_eq {X A Z : Type*}
    [Finite X] [Fintype A] [Finite Z]
    (K : X → A → PMF (X × Z)) (c : X → A → ℝ) (π₀ : PMF X) (β : ℝ) (d : PMF X → A) :
    pomdpDiscountedCost K c π₀ β (CausalPomdpStrategy.ofStationaryBelief K π₀ d) =
      countableMdpDiscountedCost (PMF.pure π₀) (pomdpBeliefMdpKernel K)
        (pomdpExpectedBeliefCost c) β (RandCausalMdpStrategy.ofStationary d) := by
  rw [pomdpDiscountedCost_apply, countableMdpDiscountedCost_apply]
  exact tsum_congr fun t ↦ by rw [pomdpStageCost_ofStationaryBelief_eq]

private noncomputable def pomdpTerminalValue {X A Z : Type*} (K : X → A → PMF (X × Z))
    (π₀ : PMF X) (σ : CausalPomdpStrategy A Z) (V : PMF X → ℝ) (N : ℕ) : ℝ :=
  ∑' h : Fin N → A × Z, (pomdpHistLaw K π₀ σ N h).toReal * V (pomdpBeliefTrace K π₀ N h)

private lemma pomdpTerminalValue_zero {X A Z : Type*} (K : X → A → PMF (X × Z))
    (π₀ : PMF X) (σ : CausalPomdpStrategy A Z) (V : PMF X → ℝ) :
    pomdpTerminalValue K π₀ σ V 0 = V π₀ := by
  rw [pomdpTerminalValue, tsum_eq_single (Fin.elim0 : Fin 0 → A × Z)]
  · rw [pomdpHistLaw_zero_apply, pomdpBeliefTrace_zero, ENNReal.toReal_one, one_mul]
  · intro h₀ hh₀
    exact absurd (Subsingleton.elim h₀ Fin.elim0) hh₀

private lemma pomdpTerminalValue_succ {X A Z : Type*} [Fintype A] [Finite Z]
    (K : X → A → PMF (X × Z)) (π₀ : PMF X) (σ : CausalPomdpStrategy A Z)
    {V : PMF X → ℝ} {M : ℝ} (hV : ∀ π, |V π| ≤ M) (N : ℕ) :
    pomdpTerminalValue K π₀ σ V (N + 1) =
      ∑' h : Fin N → A × Z, (pomdpHistLaw K π₀ σ N h).toReal *
        ∑ a : A, (σ N h a).toReal *
          ∑' π' : PMF X, (pomdpBeliefMdpKernel K (pomdpBeliefTrace K π₀ N h) a π').toReal *
            V π' := by
  have hz : Fintype Z := Fintype.ofFinite Z
  let e : (Fin N → A × Z) × (A × Z) ≃ (Fin (N + 1) → A × Z) :=
    (Equiv.prodComm (Fin N → A × Z) (A × Z)).trans
      (Fin.snocEquiv (fun _ : Fin (N + 1) ↦ A × Z))
  rw [pomdpTerminalValue, ← e.tsum_eq, tsum_fintype, Fintype.sum_prod_type,
    ← tsum_eq_sum (L := SummationFilter.unconditional _) (s := Finset.univ)
      fun x hx ↦ absurd (Finset.mem_univ x) hx]
  refine tsum_congr fun h ↦ ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← tsum_eq_sum (L := SummationFilter.unconditional _) (s := Finset.univ)
    fun z hz ↦ absurd (Finset.mem_univ z) hz]
  have hz_rew : (∑' z : Z,
      (pomdpHistLaw K π₀ σ (N + 1) (Fin.snoc h (a, z))).toReal *
        V (pomdpBeliefTrace K π₀ (N + 1) (Fin.snoc h (a, z)))) =
      (pomdpHistLaw K π₀ σ N h).toReal * ((σ N h a).toReal *
        ∑' z : Z, (pomdpObsKernel K (pomdpBeliefTrace K π₀ N h) a z).toReal *
          V (pomdpBeliefUpdate K (pomdpBeliefTrace K π₀ N h) a z)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun z ↦ ?_
    rw [pomdpHistLaw_snoc, pomdpBeliefTrace_snoc, ENNReal.toReal_mul, ENNReal.toReal_mul]
    ring
  have he_eq : ∀ z, e (h, (a, z)) = Fin.snoc h (a, z) := fun _ ↦ rfl
  simp_rw [he_eq]
  rw [hz_rew]
  congr 2
  rw [pomdpBeliefMdpKernel_apply]
  exact (tsum_pmf_map_mul (pomdpObsKernel K (pomdpBeliefTrace K π₀ N h) a)
    (pomdpBeliefUpdate K (pomdpBeliefTrace K π₀ N h) a) hV).symm

private lemma pomdp_bellman_step_rel {X A Z : Type*} [Finite X] [Fintype A] [Nonempty A]
    [Finite Z] (K : X → A → PMF (X × Z)) {c : X → A → ℝ} {L : ℝ}
    (hc : ∀ x a, |c x a| ≤ L) (π₀ : PMF X) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (σ : CausalPomdpStrategy A Z) (N : ℕ) :
    pomdpTerminalValue K π₀ σ
        (countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β) N ≤
      pomdpStageCost K c π₀ σ N +
        β * pomdpTerminalValue K π₀ σ
          (countableMdpOptimalValue (pomdpBeliefMdpKernel K)
            (pomdpExpectedBeliefCost c) β) (N + 1) := by
  have hx : Fintype X := Fintype.ofFinite X
  have hz : Fintype Z := Fintype.ofFinite Z
  have hL_bel : ∀ π a, |pomdpExpectedBeliefCost c π a| ≤ L :=
    fun π a ↦ abs_pomdpExpectedBeliefCost_le hc π a
  have hV : ∀ π,
      |countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β π| ≤
      L / (1 - β) := fun π ↦
    abs_countableMdpOptimalValue_le (pomdpBeliefMdpKernel K)
      (pomdpExpectedBeliefCost c) hβ₀ hβ₁ hL_bel π
  have hterm := pomdpTerminalValue_succ K π₀ σ hV N
  rw [pomdpStageCost_eq_beliefCost, hterm, pomdpTerminalValue]
  simp_rw [tsum_fintype]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  have hbell : countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β
        (pomdpBeliefTrace K π₀ N h) ≤
      (∑ a : A, (σ N h a).toReal * pomdpExpectedBeliefCost c (pomdpBeliefTrace K π₀ N h) a) +
        β * ∑ a : A, (σ N h a).toReal *
          ∑' π' : PMF X, (pomdpBeliefMdpKernel K (pomdpBeliefTrace K π₀ N h) a π').toReal *
            countableMdpOptimalValue (pomdpBeliefMdpKernel K)
              (pomdpExpectedBeliefCost c) β π' := by
    calc
      countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β
          (pomdpBeliefTrace K π₀ N h)
          = ∑ a : A, (σ N h a).toReal *
              countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β
                (pomdpBeliefTrace K π₀ N h) := by
            rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ ≤ ∑ a : A, (σ N h a).toReal *
            (pomdpExpectedBeliefCost c (pomdpBeliefTrace K π₀ N h) a +
              β * ∑' π' : PMF X,
                (pomdpBeliefMdpKernel K (pomdpBeliefTrace K π₀ N h) a π').toReal *
                  countableMdpOptimalValue (pomdpBeliefMdpKernel K)
                    (pomdpExpectedBeliefCost c) β π') := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hfp := congr_fun (countableMdpBellmanOp_optimalValue (pomdpBeliefMdpKernel K)
            (pomdpExpectedBeliefCost c) hβ₀ hβ₁ ⟨L, hL_bel⟩) (pomdpBeliefTrace K π₀ N h)
          rw [← hfp, countableMdpBellmanOp_apply]
          exact Finset.inf'_le _ (Finset.mem_univ a)
      _ = (∑ a : A, (σ N h a).toReal * pomdpExpectedBeliefCost c (pomdpBeliefTrace K π₀ N h) a) +
            β * ∑ a : A, (σ N h a).toReal *
              ∑' π' : PMF X,
                (pomdpBeliefMdpKernel K (pomdpBeliefTrace K π₀ N h) a π').toReal *
                  countableMdpOptimalValue (pomdpBeliefMdpKernel K)
                    (pomdpExpectedBeliefCost c) β π' := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun a _ ↦ by ring
  calc
    (pomdpHistLaw K π₀ σ N h).toReal *
        countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β
          (pomdpBeliefTrace K π₀ N h)
        ≤ (pomdpHistLaw K π₀ σ N h).toReal *
            ((∑ a : A, (σ N h a).toReal * pomdpExpectedBeliefCost c (pomdpBeliefTrace K π₀ N h) a) +
              β * ∑ a : A, (σ N h a).toReal *
                ∑' π' : PMF X,
                  (pomdpBeliefMdpKernel K (pomdpBeliefTrace K π₀ N h) a π').toReal *
                    countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β
                      π') :=
          mul_le_mul_of_nonneg_left hbell ENNReal.toReal_nonneg
    _ = (pomdpHistLaw K π₀ σ N h).toReal *
            (∑ a : A, (σ N h a).toReal * pomdpExpectedBeliefCost c (pomdpBeliefTrace K π₀ N h) a) +
          β * ((pomdpHistLaw K π₀ σ N h).toReal *
            ∑ a : A, (σ N h a).toReal *
              ∑' π' : PMF X,
                (pomdpBeliefMdpKernel K (pomdpBeliefTrace K π₀ N h) a π').toReal *
                  countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β
                    π') := by
          ring

/-- Global Bellman optimality lower bound over all history-dependent randomized causal POMDP
strategies: for every initial belief $\pi_0$ and every causal POMDP strategy $\sigma$,
$V^*(\pi_0) \le J^\sigma(\pi_0)$. -/
theorem pomdpBeliefOptimalValue_le_discountedCost {X A Z : Type*}
    [Finite X] [Fintype A] [Nonempty A] [Finite Z]
    (K : X → A → PMF (X × Z)) (c : X → A → ℝ) (π₀ : PMF X)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL : ∃ L, ∀ x a, |c x a| ≤ L)
    (σ : CausalPomdpStrategy A Z) :
    countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β π₀ ≤
      pomdpDiscountedCost K c π₀ β σ := by
  obtain ⟨L, hc⟩ := hL
  have hL_bel : ∀ π a, |pomdpExpectedBeliefCost c π a| ≤ L :=
    fun π a ↦ abs_pomdpExpectedBeliefCost_le hc π a
  let Vstar := countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β
  have hV : ∀ π, |Vstar π| ≤ L / (1 - β) := fun π ↦
    abs_countableMdpOptimalValue_le (pomdpBeliefMdpKernel K)
      (pomdpExpectedBeliefCost c) hβ₀ hβ₁ hL_bel π
  have hfin : ∀ N : ℕ, Vstar π₀ ≤
      (∑ t ∈ Finset.range N, β ^ t * pomdpStageCost K c π₀ σ t) +
        β ^ N * pomdpTerminalValue K π₀ σ Vstar N := fun N ↦ by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, zero_add, one_mul]
      exact (pomdpTerminalValue_zero K π₀ σ Vstar).ge
    | succ N ih =>
      have hstep := pomdp_bellman_step_rel K hc π₀ hβ₀ hβ₁ σ N
      have hmul := mul_le_mul_of_nonneg_left hstep (pow_nonneg hβ₀ N)
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have hrem : Tendsto
      (fun N : ℕ ↦ β ^ N * pomdpTerminalValue K π₀ σ Vstar N) atTop (𝓝 0) := by
    have hL₀ : 0 ≤ L := (abs_nonneg (pomdpExpectedBeliefCost c π₀ (Classical.arbitrary A))).trans
      (hL_bel π₀ _)
    have hpow : Tendsto (fun N : ℕ ↦ β ^ N * (L / (1 - β))) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀ hβ₁).mul_const (L / (1 - β))
    refine squeeze_zero_norm (fun N ↦ ?_) hpow
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ N)]
    exact mul_le_mul_of_nonneg_left
      (abs_tsum_pmf_mul_le (pomdpHistLaw K π₀ σ N) fun h ↦ hV (pomdpBeliefTrace K π₀ N h))
      (pow_nonneg hβ₀ N)
  have hsum := (summable_pomdpDiscountedCost K ⟨L, hc⟩ π₀ hβ₀ hβ₁ σ).hasSum
  exact ge_of_tendsto (by simpa only [pomdpDiscountedCost_apply, add_zero] using
    hsum.tendsto_sum_nat.add hrem) (Eventually.of_forall hfin)

/-- Global optimality of the greedy stationary belief policy: the stationary belief-space
strategy induced by
`countableMdpGreedyRule (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β` attains
exact Bellman optimality $J^{\pi^*}(\pi_0) = V^*(\pi_0)$. -/
theorem pomdpDiscountedCost_greedyBeliefRule_eq {X A Z : Type*}
    [Finite X] [Fintype A] [Nonempty A] [Finite Z]
    (K : X → A → PMF (X × Z)) (c : X → A → ℝ) (π₀ : PMF X)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL : ∃ L, ∀ x a, |c x a| ≤ L) :
    pomdpDiscountedCost K c π₀ β
        (CausalPomdpStrategy.ofStationaryBelief K π₀
          (countableMdpGreedyRule (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β)) =
      countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β π₀ := by
  obtain ⟨L, hc⟩ := hL
  have hL_bel : ∃ L', ∀ π a, |pomdpExpectedBeliefCost c π a| ≤ L' :=
    ⟨L, fun π a ↦ abs_pomdpExpectedBeliefCost_le hc π a⟩
  rw [pomdpDiscountedCost_ofStationaryBelief_eq]
  exact countableMdpDiscountedCost_ofStationary_greedyRule
    (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) hβ₀ hβ₁ hL_bel π₀

/-- Global infimum characterization of POMDP optimality over all history-dependent randomized
causal POMDP strategies:
$V^*(\pi_0) = \inf_{\sigma \in \mathrm{CausalPomdpStrategy}} J^\sigma(\pi_0)$. -/
theorem pomdpBeliefOptimalValue_eq_sInf_discountedCost {X A Z : Type*}
    [Finite X] [Fintype A] [Nonempty A] [Finite Z]
    (K : X → A → PMF (X × Z)) (c : X → A → ℝ) (π₀ : PMF X)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL : ∃ L, ∀ x a, |c x a| ≤ L) :
    countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β π₀ =
      sInf (Set.range fun σ : CausalPomdpStrategy A Z ↦
        pomdpDiscountedCost K c π₀ β σ) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨fun _ _ ↦ PMF.pure (Classical.arbitrary A), rfl⟩⟩ ?_
    rintro _ ⟨σ, rfl⟩
    exact pomdpBeliefOptimalValue_le_discountedCost K c π₀ hβ₀ hβ₁ hL σ
  · rw [← pomdpDiscountedCost_greedyBeliefRule_eq K c π₀ hβ₀ hβ₁ hL]
    exact csInf_le
      ⟨countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β π₀, by
        rintro _ ⟨σ, rfl⟩
        exact pomdpBeliefOptimalValue_le_discountedCost K c π₀ hβ₀ hβ₁ hL σ⟩
      ⟨_, rfl⟩

end BeliefSufficiencyAndOptimality

section ReachableBeliefSubspace

/-- Inductive reachable belief subspace from initial belief $\pi_0$ under sequences of
action-observation Bayesian updates `pomdpBeliefUpdate K`. -/
inductive ReachablePomdpBelief {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X) :
    PMF X → Prop
  | base : ReachablePomdpBelief K π₀ π₀
  | step {π : PMF X} : ReachablePomdpBelief K π₀ π → ∀ (a : A) (z : Z),
      ReachablePomdpBelief K π₀ (pomdpBeliefUpdate K π a z)

/-- Every filtered belief along any finite action-observation history
$h : \mathrm{Fin}\,t \to A \times Z$ belongs to `ReachablePomdpBelief K π₀`. -/
theorem pomdpBeliefTrace_reachable {X A Z : Type*} (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (t : ℕ) (h : Fin t → A × Z) :
    ReachablePomdpBelief K π₀ (pomdpBeliefTrace K π₀ t h) := by
  induction t with
  | zero => exact ReachablePomdpBelief.base
  | succ t ih => exact ReachablePomdpBelief.step (ih (Fin.init h)) _ _

/-- Countability of the reachable belief subspace `{π : PMF X // ReachablePomdpBelief K π₀ π}`
whenever the action space `A` and observation space `Z` are countable. -/
instance countable_subtype_reachablePomdpBelief {X A Z : Type*}
    (K : X → A → PMF (X × Z)) (π₀ : PMF X) [Countable A] [Countable Z] :
    Countable {π : PMF X // ReachablePomdpBelief K π₀ π} := by
  let eval : (Σ t : ℕ, Fin t → A × Z) → {π : PMF X // ReachablePomdpBelief K π₀ π} :=
    fun ⟨t, h⟩ ↦ ⟨pomdpBeliefTrace K π₀ t h, pomdpBeliefTrace_reachable K π₀ t h⟩
  have hsurj : Function.Surjective eval := by
    rintro ⟨π, hπ⟩
    induction hπ with
    | base => exact ⟨⟨0, Fin.elim0⟩, rfl⟩
    | step _ a z ih =>
      obtain ⟨⟨t, h⟩, ht⟩ := ih
      have hval : pomdpBeliefTrace K π₀ t h = _ := congrArg Subtype.val ht
      refine ⟨⟨t + 1, Fin.snoc h (a, z)⟩, Subtype.ext ?_⟩
      change pomdpBeliefTrace K π₀ (t + 1) (Fin.snoc h (a, z)) = _
      rw [pomdpBeliefTrace_snoc, hval]
  exact hsurj.countable

/-- Belief-space MDP transition kernel restricted to the reachable belief subspace
`{π : PMF X // ReachablePomdpBelief K π₀ π}`. -/
noncomputable def reachablePomdpBeliefMdpKernel {X A Z : Type*}
    (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (π : {π : PMF X // ReachablePomdpBelief K π₀ π}) (a : A) :
    PMF {π' : PMF X // ReachablePomdpBelief K π₀ π'} :=
  (pomdpObsKernel K π.1 a).map fun z ↦
    ⟨pomdpBeliefUpdate K π.1 a z, ReachablePomdpBelief.step π.2 a z⟩

/-- Definitional formula for `reachablePomdpBeliefMdpKernel`. -/
lemma reachablePomdpBeliefMdpKernel_def {X A Z : Type*}
    (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (π : {π : PMF X // ReachablePomdpBelief K π₀ π}) (a : A) :
    reachablePomdpBeliefMdpKernel K π₀ π a =
      (pomdpObsKernel K π.1 a).map fun z ↦
        ⟨pomdpBeliefUpdate K π.1 a z, ReachablePomdpBelief.step π.2 a z⟩ :=
  rfl

/-- Pointwise evaluation of `reachablePomdpBeliefMdpKernel`. -/
@[simp, grind =]
lemma reachablePomdpBeliefMdpKernel_apply {X A Z : Type*}
    (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (π : {π : PMF X // ReachablePomdpBelief K π₀ π}) (a : A) :
    reachablePomdpBeliefMdpKernel K π₀ π a =
      (pomdpObsKernel K π.1 a).map fun z ↦
        ⟨pomdpBeliefUpdate K π.1 a z, ReachablePomdpBelief.step π.2 a z⟩ :=
  rfl

/-- Pushing forward `reachablePomdpBeliefMdpKernel K π₀ π a` along `Subtype.val` recovers
`pomdpBeliefMdpKernel K π.1 a`. -/
lemma map_val_reachablePomdpBeliefMdpKernel {X A Z : Type*}
    (K : X → A → PMF (X × Z)) (π₀ : PMF X)
    (π : {π : PMF X // ReachablePomdpBelief K π₀ π}) (a : A) :
    (reachablePomdpBeliefMdpKernel K π₀ π a).map Subtype.val =
      pomdpBeliefMdpKernel K π.1 a := by
  rw [reachablePomdpBeliefMdpKernel_apply, PMF.map_comp, pomdpBeliefMdpKernel_apply]
  rfl

/-- Exact agreement of the optimal state-value function $V^*$ between the reachable belief
subspace `{π : PMF X // ReachablePomdpBelief K π₀ π}` and the ambient belief space `PMF X`. -/
theorem pomdpBeliefOptimalValue_reachable_eq {X A Z : Type*} [Fintype A] [Nonempty A]
    (K : X → A → PMF (X × Z)) (c : X → A → ℝ) (π₀ : PMF X)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL : ∃ L, ∀ x a, |c x a| ≤ L)
    (π : {π : PMF X // ReachablePomdpBelief K π₀ π}) :
    countableMdpOptimalValue (reachablePomdpBeliefMdpKernel K π₀)
        (fun π' a ↦ pomdpExpectedBeliefCost c π'.1 a) β π =
      countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) β π.1 := by
  obtain ⟨L, hc⟩ := hL
  exact countableMdpOptimalValue_eq_of_bisim Subtype.val
    (reachablePomdpBeliefMdpKernel K π₀) (fun π' a ↦ pomdpExpectedBeliefCost c π'.1 a)
    (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) hβ₀ hβ₁
    ⟨L, abs_pomdpExpectedBeliefCost_le hc⟩
    (fun _ _ ↦ rfl) (map_val_reachablePomdpBeliefMdpKernel K π₀) π

/-- Exact agreement of the optimal state-action $Q$-value function $Q^*$ between the reachable
belief subspace `{π : PMF X // ReachablePomdpBelief K π₀ π}` and the ambient belief space `PMF X`.
-/
theorem pomdpBeliefOptimalQValue_reachable_eq {X A Z : Type*} [Fintype A] [Nonempty A]
    (K : X → A → PMF (X × Z)) (c : X → A → ℝ) (π₀ : PMF X)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hL : ∃ L, ∀ x a, |c x a| ≤ L)
    (π : {π : PMF X // ReachablePomdpBelief K π₀ π}) (a : A) :
    countableMdpOptimalQValue (reachablePomdpBeliefMdpKernel K π₀)
        (fun π' a' ↦ pomdpExpectedBeliefCost c π'.1 a') β (π, a) =
      countableMdpOptimalQValue (pomdpBeliefMdpKernel K)
        (pomdpExpectedBeliefCost c) β (π.1, a) := by
  obtain ⟨L, hc⟩ := hL
  exact countableMdpOptimalQValue_eq_of_bisim Subtype.val
    (reachablePomdpBeliefMdpKernel K π₀) (fun π' a' ↦ pomdpExpectedBeliefCost c π'.1 a')
    (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) hβ₀ hβ₁
    ⟨L, abs_pomdpExpectedBeliefCost_le hc⟩
    (fun _ _ ↦ rfl) (map_val_reachablePomdpBeliefMdpKernel K π₀) π a

end ReachableBeliefSubspace

section BeliefMdpWitness

private noncomputable def witnessBoolPmf (pFalse pTrue : ℝ≥0∞) (h : pFalse + pTrue = 1) :
    PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then pTrue else pFalse)
    (by rw [Fintype.sum_bool, add_comm]; exact h)

@[simp] private lemma witnessBoolPmf_false (pFalse pTrue : ℝ≥0∞) (h : pFalse + pTrue = 1) :
    witnessBoolPmf pFalse pTrue h false = pFalse := rfl

@[simp] private lemma witnessBoolPmf_true (pFalse pTrue : ℝ≥0∞) (h : pFalse + pTrue = 1) :
    witnessBoolPmf pFalse pTrue h true = pTrue := rfl

private noncomputable def ennRat (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private lemma ennRat_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ennRat a + ennRat b = ennRat (a + b) := (ENNReal.ofReal_add ha hb).symm

private lemma ennRat_half_mul (q : ℝ) (hq : 0 ≤ q) :
    ennRat (1 / 2) * ennRat q = ennRat (q / 2) := by
  have _ := hq; rw [ennRat, ennRat, ennRat, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

private lemma ennRat_toReal (q : ℝ) (hq : 0 ≤ q) : (ennRat q).toReal = q := ENNReal.toReal_ofReal hq

private lemma ennRat_one : ennRat 1 = 1 := ENNReal.ofReal_one

private noncomputable def witnessLowBelief : PMF Bool :=
  witnessBoolPmf (ennRat (3 / 4)) (ennRat (1 / 4))
    (by rw [ennRat_add (3 / 4) (1 / 4) (by norm_num) (by norm_num)]; norm_num [ennRat_one])

private noncomputable def witnessHighBelief : PMF Bool :=
  witnessBoolPmf (ennRat (1 / 4)) (ennRat (3 / 4))
    (by rw [ennRat_add (1 / 4) (3 / 4) (by norm_num) (by norm_num)]; norm_num [ennRat_one])

private noncomputable def witnessResetPairPMF : PMF (Bool × Bool) :=
  PMF.ofFintype (fun xz : Bool × Bool ↦
    match xz.1, xz.2 with
    | false, false => ennRat (3 / 8)
    | false, true => ennRat (1 / 8)
    | true, false => ennRat (1 / 8)
    | true, true => ennRat (3 / 8)) (by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    rw [ennRat_add (3 / 8) (1 / 8) (by norm_num) (by norm_num),
      ennRat_add (1 / 8) (3 / 8) (by norm_num) (by norm_num),
      ennRat_add _ _ (by norm_num) (by norm_num)]
    norm_num [ennRat_one])

private noncomputable def witnessPomdpKernel : Bool → Bool → PMF (Bool × Bool)
  | _, false => witnessResetPairPMF
  | false, true =>
      PMF.ofFintype (fun xz : Bool × Bool ↦ if xz.1 then 0 else ennRat (1 / 2)) (by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
        rw [ennRat_add (1 / 2) (1 / 2) (by norm_num) (by norm_num)]; norm_num [ennRat_one])
  | true, true =>
      PMF.ofFintype (fun xz : Bool × Bool ↦ if xz.1 then ennRat (1 / 2) else 0) (by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [ennRat_add (1 / 2) (1 / 2) (by norm_num) (by norm_num)]; norm_num [ennRat_one])

private def witnessPomdpCost : Bool → Bool → ℝ
  | _, false => 1
  | false, true => 0
  | true, true => 3

private lemma tsum_bool_ennreal (f : Bool → ℝ≥0∞) : (∑' b : Bool, f b) = f false + f true := by
  rw [tsum_fintype, Fintype.sum_bool, add_comm]

private lemma tsum_bool_real (f : Bool → ℝ) : (∑' b : Bool, f b) = f false + f true := by
  rw [tsum_fintype, Fintype.sum_bool, add_comm]

private lemma inf'_bool_real (f : Bool → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f false) (f true) := by
  refine le_antisymm ?_ ?_
  · exact le_min (Finset.inf'_le _ (Finset.mem_univ false))
      (Finset.inf'_le _ (Finset.mem_univ true))
  · refine Finset.le_inf' _ _ fun b _ ↦ ?_
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _

private lemma witnessObsKernel_eq (π : PMF Bool) (a z : Bool) :
    pomdpObsKernel witnessPomdpKernel π a z = ennRat (1 / 2) := by
  have hsum : π false + π true = 1 := by rw [← tsum_bool_ennreal, π.tsum_coe]
  rw [pomdpObsKernel_apply, tsum_bool_ennreal, tsum_bool_ennreal, tsum_bool_ennreal]
  cases a <;> cases z <;>
    simp only [witnessPomdpKernel, witnessResetPairPMF, PMF.ofFintype_apply,
      Bool.false_eq_true, ↓reduceIte, add_zero, zero_add,
      ennRat_add (3 / 8) (1 / 8) (by norm_num) (by norm_num),
      ennRat_add (1 / 8) (3 / 8) (by norm_num) (by norm_num)] <;>
    norm_num <;> rw [← add_mul, hsum, one_mul]

private lemma witnessBeliefUpdate_false_false (π : PMF Bool) :
    pomdpBeliefUpdate witnessPomdpKernel π false false = witnessLowBelief := by
  have hsum : π false + π true = 1 := by rw [← tsum_bool_ennreal, π.tsum_coe]
  refine (pomdpBeliefUpdate_eq_of_mul_eq witnessPomdpKernel π false false
    (by rw [witnessObsKernel_eq]; norm_num [ennRat]) _ fun x' ↦ ?_).symm
  rw [witnessObsKernel_eq, PMF.bind_apply, tsum_bool_ennreal]
  cases x' <;>
    simp only [witnessPomdpKernel, witnessResetPairPMF, witnessLowBelief,
      witnessBoolPmf_false, witnessBoolPmf_true, PMF.ofFintype_apply,
      ennRat_half_mul (3 / 4) (by norm_num), ennRat_half_mul (1 / 4) (by norm_num)] <;>
    norm_num <;> rw [← add_mul, hsum, one_mul]

private lemma witnessBeliefUpdate_false_true (π : PMF Bool) :
    pomdpBeliefUpdate witnessPomdpKernel π false true = witnessHighBelief := by
  have hsum : π false + π true = 1 := by rw [← tsum_bool_ennreal, π.tsum_coe]
  refine (pomdpBeliefUpdate_eq_of_mul_eq witnessPomdpKernel π false true
    (by rw [witnessObsKernel_eq]; norm_num [ennRat]) _ fun x' ↦ ?_).symm
  rw [witnessObsKernel_eq, PMF.bind_apply, tsum_bool_ennreal]
  cases x' <;>
    simp only [witnessPomdpKernel, witnessResetPairPMF, witnessHighBelief,
      witnessBoolPmf_false, witnessBoolPmf_true, PMF.ofFintype_apply,
      ennRat_half_mul (1 / 4) (by norm_num), ennRat_half_mul (3 / 4) (by norm_num)] <;>
    norm_num <;> rw [← add_mul, hsum, one_mul]

private lemma witnessBeliefUpdate_true (π : PMF Bool) (z : Bool) :
    pomdpBeliefUpdate witnessPomdpKernel π true z = π := by
  refine (pomdpBeliefUpdate_eq_of_mul_eq witnessPomdpKernel π true z
    (by rw [witnessObsKernel_eq]; norm_num [ennRat]) π fun x' ↦ ?_).symm
  rw [witnessObsKernel_eq, PMF.bind_apply, tsum_bool_ennreal]
  cases z <;> cases x' <;>
    simp only [witnessPomdpKernel, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte,
      zero_mul, add_zero, zero_add, mul_comm]

/-- Concrete two-state POMDP witness on `Bool` demonstrating nontrivial Bayesian belief filtering
across three distinct non-Dirac reachable beliefs, strict value inferiority of partial observation
relative to full latent-state observation ($\frac{2}{3} < \frac{11}{6}$), and exact closed-form
Bellman optimality on `Bool` attained by the greedy stationary belief policy. -/
theorem exists_nontrivial_pomdp_belief :
    ∃ (K : Bool → Bool → PMF (Bool × Bool)) (c : Bool → Bool → ℝ) (π₀ : PMF Bool),
      let π_low := pomdpBeliefUpdate K π₀ false false
      let π_high := pomdpBeliefUpdate K π₀ false true
      let P_full : Bool → Bool → PMF Bool := fun x a ↦ (K x a).map Prod.fst
      (∀ x a, |c x a| ≤ 3) ∧
      pomdpObsKernel K π₀ false false = 1 / 2 ∧
      pomdpObsKernel K π₀ false true = 1 / 2 ∧
      π_low ≠ π_high ∧ π_low ≠ π₀ ∧ π_high ≠ π₀ ∧
      (∑ x : Bool, (π₀ x).toReal * countableMdpOptimalValue P_full c (1 / 2) x) <
        countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) (1 / 2) π₀ ∧
      countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) (1 / 2) π₀ =
        11 / 6 ∧
      countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) (1 / 2) π_low =
        3 / 2 ∧
      countableMdpOptimalValue (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) (1 / 2) π_high =
        11 / 6 ∧
      pomdpDiscountedCost K c π₀ (1 / 2)
          (CausalPomdpStrategy.ofStationaryBelief K π₀
            (countableMdpGreedyRule (pomdpBeliefMdpKernel K) (pomdpExpectedBeliefCost c) (1 / 2))) =
        11 / 6 ∧
      sInf (Set.range fun σ : CausalPomdpStrategy Bool Bool ↦
        pomdpDiscountedCost K c π₀ (1 / 2) σ) = 11 / 6 := by
  let π₀ : PMF Bool := witnessBoolPmf (ennRat (1 / 2)) (ennRat (1 / 2))
    (by rw [ennRat_add (1 / 2) (1 / 2) (by norm_num) (by norm_num)]; norm_num [ennRat_one])
  have hc_bdd : ∀ x a, |witnessPomdpCost x a| ≤ 3 := fun x a ↦ by
    cases x <;> cases a <;> norm_num [witnessPomdpCost]
  have hupdate_low : pomdpBeliefUpdate witnessPomdpKernel π₀ false false = witnessLowBelief :=
    witnessBeliefUpdate_false_false π₀
  have hupdate_high : pomdpBeliefUpdate witnessPomdpKernel π₀ false true = witnessHighBelief :=
    witnessBeliefUpdate_false_true π₀
  have hne1 : witnessLowBelief ≠ witnessHighBelief := fun h ↦ by
    have h0 := congrArg (fun p : PMF Bool ↦ (p false).toReal) h
    simp only [witnessLowBelief, witnessHighBelief, witnessBoolPmf_false,
      ennRat_toReal (3 / 4) (by norm_num), ennRat_toReal (1 / 4) (by norm_num)] at h0
    norm_num at h0
  have hne2 : witnessLowBelief ≠ π₀ := fun h ↦ by
    have h0 := congrArg (fun p : PMF Bool ↦ (p false).toReal) h
    simp only [witnessLowBelief, π₀, witnessBoolPmf_false,
      ennRat_toReal (3 / 4) (by norm_num), ennRat_toReal (1 / 2) (by norm_num)] at h0
    norm_num at h0
  have hne3 : witnessHighBelief ≠ π₀ := fun h ↦ by
    have h0 := congrArg (fun p : PMF Bool ↦ (p false).toReal) h
    simp only [witnessHighBelief, π₀, witnessBoolPmf_false,
      ennRat_toReal (1 / 4) (by norm_num), ennRat_toReal (1 / 2) (by norm_num)] at h0
    norm_num at h0
  let V_bel : PMF Bool → ℝ := fun π ↦ min (6 * (π true).toReal) (11 / 6)
  have hV_bel_bdd : ∃ M, ∀ π, |V_bel π| ≤ M := ⟨11 / 6, fun π ↦ by
    have h0 : 0 ≤ (π true).toReal := ENNReal.toReal_nonneg
    rw [abs_of_nonneg (le_min (by linarith) (by norm_num))]; exact min_le_right _ _⟩
  have hv_low : V_bel witnessLowBelief = 3 / 2 := by
    simp only [V_bel, witnessLowBelief, witnessBoolPmf_true,
      ennRat_toReal (1 / 4) (by norm_num)]; norm_num
  have hv_high : V_bel witnessHighBelief = 11 / 6 := by
    simp only [V_bel, witnessHighBelief, witnessBoolPmf_true,
      ennRat_toReal (3 / 4) (by norm_num)]; norm_num
  have hV_bel_fp : countableMdpBellmanOp (pomdpBeliefMdpKernel witnessPomdpKernel)
      (pomdpExpectedBeliefCost witnessPomdpCost) (1 / 2) V_bel = V_bel := by
    ext π; rw [countableMdpBellmanOp_apply, inf'_bool_real]
    have hsum_real : (π false).toReal + (π true).toReal = 1 := by
      rw [← tsum_bool_real (fun b ↦ (π b).toReal), tsum_pmf_toReal_eq_one]
    have hcost_f : pomdpExpectedBeliefCost witnessPomdpCost π false = 1 := by
      rw [pomdpExpectedBeliefCost_apply, tsum_bool_real]; simpa [witnessPomdpCost] using hsum_real
    have hcost_t : pomdpExpectedBeliefCost witnessPomdpCost π true = 3 * (π true).toReal := by
      rw [pomdpExpectedBeliefCost_apply, tsum_bool_real]; simp [witnessPomdpCost, mul_comm]
    have hexp_f : (∑' π' : PMF Bool,
        (pomdpBeliefMdpKernel witnessPomdpKernel π false π').toReal * V_bel π') = 5 / 3 := by
      rw [pomdpBeliefMdpKernel_apply,
        tsum_pmf_map_mul (pomdpObsKernel witnessPomdpKernel π false)
          (pomdpBeliefUpdate witnessPomdpKernel π false) hV_bel_bdd.choose_spec,
        tsum_bool_real, witnessObsKernel_eq, witnessObsKernel_eq,
        witnessBeliefUpdate_false_false, witnessBeliefUpdate_false_true, hv_low, hv_high,
        ennRat_toReal (1 / 2) (by norm_num)]; norm_num
    have hexp_t : (∑' π' : PMF Bool,
        (pomdpBeliefMdpKernel witnessPomdpKernel π true π').toReal * V_bel π') = V_bel π := by
      rw [pomdpBeliefMdpKernel_apply,
        tsum_pmf_map_mul (pomdpObsKernel witnessPomdpKernel π true)
          (pomdpBeliefUpdate witnessPomdpKernel π true) hV_bel_bdd.choose_spec,
        tsum_bool_real, witnessObsKernel_eq, witnessObsKernel_eq,
        witnessBeliefUpdate_true, witnessBeliefUpdate_true,
        ennRat_toReal (1 / 2) (by norm_num)]; ring
    rw [hcost_f, hcost_t, hexp_f, hexp_t]; dsimp only [V_bel]
    have h1 : 1 + 1 / 2 * (5 / 3 : ℝ) = 11 / 6 := by norm_num
    rw [h1]
    rcases le_total (6 * (π true).toReal) (11 / 6) with hp | hp
    · simp only [min_eq_left hp]; rw [min_eq_right (by linarith)]; ring
    · simp only [min_eq_right hp]; exact min_eq_left (by linarith)
  have hV_bel_eq : ∀ π : PMF Bool,
      countableMdpOptimalValue (pomdpBeliefMdpKernel witnessPomdpKernel)
        (pomdpExpectedBeliefCost witnessPomdpCost) (1 / 2) π = V_bel π := fun π ↦
    (congr_fun (eq_countableMdpOptimalValue_of_fixedPt
      (pomdpBeliefMdpKernel witnessPomdpKernel) (pomdpExpectedBeliefCost witnessPomdpCost)
      (by norm_num) (by norm_num)
      ⟨3, fun π' a ↦ abs_pomdpExpectedBeliefCost_le hc_bdd π' a⟩ hV_bel_bdd hV_bel_fp) π).symm
  let P_full : Bool → Bool → PMF Bool := fun x a ↦ (witnessPomdpKernel x a).map Prod.fst
  let V_full : Bool → ℝ := fun x ↦ if x then 4 / 3 else 0
  have hV_full_bdd : ∃ M, ∀ x, |V_full x| ≤ M := ⟨4 / 3, fun x ↦ by cases x <;> norm_num [V_full]⟩
  have hV_full_fp : countableMdpBellmanOp P_full witnessPomdpCost (1 / 2) V_full = V_full := by
    ext x; rw [countableMdpBellmanOp_apply, inf'_bool_real, tsum_bool_real, tsum_bool_real]
    have hmap : ∀ y a z : Bool, (P_full y a z).toReal =
        (witnessPomdpKernel y a (z, false) + witnessPomdpKernel y a (z, true)).toReal :=
      fun y a z ↦ by
        dsimp only [P_full]; rw [PMF.map_fst_apply_fintype, Fintype.sum_bool, add_comm]
    rw [hmap x false false, hmap x false true, hmap x true false, hmap x true true]
    cases x <;>
      simp only [witnessPomdpKernel, witnessResetPairPMF, witnessPomdpCost, V_full,
        PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] <;>
      rw [ennRat_add (3 / 8) (1 / 8) (by norm_num) (by norm_num),
        ennRat_add (1 / 8) (3 / 8) (by norm_num) (by norm_num),
        ennRat_add (1 / 2) (1 / 2) (by norm_num) (by norm_num)] <;>
      norm_num
    · rw [ennRat_toReal (1 / 2) (by norm_num)]; norm_num
    · rw [ennRat_toReal (1 / 2) (by norm_num), ennRat_one, ENNReal.toReal_one]; norm_num
  have hV_full_eq : ∀ x : Bool,
      countableMdpOptimalValue P_full witnessPomdpCost (1 / 2) x = V_full x := fun x ↦
    (congr_fun (eq_countableMdpOptimalValue_of_fixedPt P_full witnessPomdpCost
      (by norm_num) (by norm_num) ⟨3, hc_bdd⟩ hV_full_bdd hV_full_fp) x).symm
  refine ⟨witnessPomdpKernel, witnessPomdpCost, π₀, hc_bdd,
    by rw [witnessObsKernel_eq]; simp [ennRat], by rw [witnessObsKernel_eq]; simp [ennRat],
    by simpa only [hupdate_low, hupdate_high] using hne1,
    by simpa only [hupdate_low] using hne2, by simpa only [hupdate_high] using hne3,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_bool, hV_full_eq false, hV_full_eq true, hV_bel_eq π₀]
    simp only [π₀, V_full, V_bel, witnessBoolPmf_false, witnessBoolPmf_true,
      Bool.false_eq_true, ↓reduceIte, ennRat_toReal (1 / 2) (by norm_num)]; norm_num
  · rw [hV_bel_eq π₀]
    simp only [π₀, V_bel, witnessBoolPmf_true, ennRat_toReal (1 / 2) (by norm_num)]; norm_num
  · rw [hupdate_low, hV_bel_eq witnessLowBelief, hv_low]
  · rw [hupdate_high, hV_bel_eq witnessHighBelief, hv_high]
  · rw [pomdpDiscountedCost_greedyBeliefRule_eq witnessPomdpKernel witnessPomdpCost π₀
      (by norm_num) (by norm_num) ⟨3, hc_bdd⟩, hV_bel_eq π₀]
    simp only [π₀, V_bel, witnessBoolPmf_true, ennRat_toReal (1 / 2) (by norm_num)]; norm_num
  · rw [← pomdpBeliefOptimalValue_eq_sInf_discountedCost witnessPomdpKernel witnessPomdpCost π₀
      (by norm_num) (by norm_num) ⟨3, hc_bdd⟩, hV_bel_eq π₀]
    simp only [π₀, V_bel, witnessBoolPmf_true, ennRat_toReal (1 / 2) (by norm_num)]; norm_num
end BeliefMdpWitness
end ProbabilityTheory
end
