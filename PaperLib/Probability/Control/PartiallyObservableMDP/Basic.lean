module

public import PaperLib.Probability.Control.FellerBellman
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# POMDP Bayes Filtering, Belief Convex Mixtures, and Feller Continuity

This module formalizes the foundational belief-space Bayes filtering machinery for finite-state
partially observable Markov decision processes (POMDPs):

1. **Joint and factored kernels**: `PaperLib.ProbabilityTheory.pomdpKernelOfFactor` constructs a
   joint transition-observation kernel $K : S \times A \to \mathrm{PMF}(S \times O)$ from a state
   transition kernel $T : S \times A \to \mathrm{PMF}(S)$ and observation emission kernel
   $Z : A \times S \to \mathrm{PMF}(O)$.
2. **Unnormalized belief, observation likelihood, and Bayes filter**:
   `PaperLib.ProbabilityTheory.pomdpUnnormBelief` ($\tilde{b}_{a, o}$),
   `PaperLib.ProbabilityTheory.pomdpObsProb` ($\mathbb{P}(o \mid b, a)$) with its induced `PMF`
   `PaperLib.ProbabilityTheory.pomdpObsPMF`, and `PaperLib.ProbabilityTheory.pomdpBayesUpdate`
   ($\tau(b, a, o)$) returning a point of `Convexity.StdSimplex ℝ S` together with the unconditional
   product identity `PaperLib.ProbabilityTheory.pomdpObsProb_mul_pomdpBayesUpdate_weights` and
   total-expectation disintegration
   `PaperLib.ProbabilityTheory.sum_pomdpObsProb_mul_sum_pomdpBayesUpdate`.
3. **Convex mixtures on the simplex**: `PaperLib.ProbabilityTheory.stdSimplexMix` forms the convex
   combination $(1 - t) b_1 + t b_2$ in `Convexity.StdSimplex ℝ S` via `Convexity.convexCombPair`,
   together with affine mixing of observation probabilities
   (`PaperLib.ProbabilityTheory.pomdpObsProb_stdSimplexMix`) and Bayes posterior convex
   decomposition (`PaperLib.ProbabilityTheory.pomdpBayesUpdate_stdSimplexMix`).
4. **Belief transition operator, Feller continuity, and Markov expectation bridge**:
   `PaperLib.ProbabilityTheory.pomdpBeliefStep` ($\mathcal{P}_a V$), continuity of unnormalized
   beliefs, observation probabilities, positive-likelihood Bayes updates, and belief steps
   (`PaperLib.ProbabilityTheory.continuous_pomdpUnnormBelief`,
   `PaperLib.ProbabilityTheory.continuous_pomdpObsProb`,
   `PaperLib.ProbabilityTheory.continuousAt_pomdpBayesUpdate_of_pos`,
   `PaperLib.ProbabilityTheory.continuous_pomdpBeliefStep`), the bounded-continuous Feller operator
   `PaperLib.ProbabilityTheory.pomdpBeliefStepBCF` (`IsFellerMarkovOp`, $1$-Lipschitz), and the
   linear Markov expectation operator `PaperLib.ProbabilityTheory.pomdpBeliefExpectationOp`
   (`IsMarkovExpectationOp`).
5. **Boolean channel witnesses**: `PaperLib.ProbabilityTheory.binarySymmetricChannelKernel` with
   crossover probability $p \in [0, 1]$, exact $(3/4, 1/4)$ posterior update at $p = 1/4$,
   `PaperLib.ProbabilityTheory.exists_pomdpBayesUpdate_ne_prior_bool`, and the negative
   simplex-membership witness `PaperLib.ProbabilityTheory.exists_not_mem_range_weights_bool`.

## Main declarations

- `PaperLib.ProbabilityTheory.pomdpKernelOfFactor`: factored joint transition-observation kernel.
- `PaperLib.ProbabilityTheory.pomdpUnnormBelief`, `PaperLib.ProbabilityTheory.pomdpObsProb`,
  `PaperLib.ProbabilityTheory.pomdpObsPMF`: unnormalized Bayes posterior and marginal observation
  distribution.
- `PaperLib.ProbabilityTheory.pomdpBayesUpdate`,
  `PaperLib.ProbabilityTheory.pomdpObsProb_mul_pomdpBayesUpdate_weights`,
  `PaperLib.ProbabilityTheory.sum_pomdpObsProb_mul_sum_pomdpBayesUpdate`: normalized Bayes belief
  update and total-expectation disintegration.
- `PaperLib.ProbabilityTheory.stdSimplexMix`,
  `PaperLib.ProbabilityTheory.pomdpObsProb_stdSimplexMix`,
  `PaperLib.ProbabilityTheory.pomdpBayesUpdate_stdSimplexMix`: simplex convex mixture and Bayes
  posterior mixture laws.
- `PaperLib.ProbabilityTheory.pomdpBeliefStep`,
  `PaperLib.ProbabilityTheory.continuous_pomdpBeliefStep`,
  `PaperLib.ProbabilityTheory.pomdpBeliefStepBCF`,
  `PaperLib.ProbabilityTheory.isFellerMarkovOp_pomdpBeliefStepBCF`,
  `PaperLib.ProbabilityTheory.lipschitzWith_one_pomdpBeliefStepBCF`,
  `PaperLib.ProbabilityTheory.pomdpBeliefExpectationOp`,
  `PaperLib.ProbabilityTheory.isMarkovExpectationOp_pomdpBeliefExpectationOp`: one-step belief
  expectation operator and its Feller / Markov bridges.
- `PaperLib.ProbabilityTheory.binarySymmetricChannelKernel`,
  `PaperLib.ProbabilityTheory.exists_pomdpBayesUpdate_ne_prior_bool`,
  `PaperLib.ProbabilityTheory.exists_not_mem_range_weights_bool`: concrete `Bool` channel witnesses.

## References

- K. J. Åström, *Optimal control of Markov processes with incomplete state information*, Journal of
  Mathematical Analysis and Applications (1965), DOI `10.1016/0022-247x(65)90154-x`.
- G. E. Monahan, *State of the Art—A Survey of Partially Observable Markov Decision Processes:
  Theory, Models, and Algorithms*, Management Science (1982), DOI `10.1287/mnsc.28.1.1`.
- S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer (1993),
  DOI `10.1007/978-1-4471-3267-7`.
- M. L. Puterman, *Markov Decision Processes*, Wiley (1994), DOI `10.1002/9780470316887`.
- O. Hernández-Lerma and J. B. Lasserre, *Discrete-Time Markov Control Processes*, Springer (1996),
  DOI `10.1007/978-1-4612-0729-0`.
-/

public section

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section BayesFilter

open Convexity
open scoped BigOperators ENNReal

/-- Joint transition-observation kernel on $S \times O$ induced by a state transition kernel
$T : S \to A \to \mathrm{PMF}(S)$ and observation emission kernel $Z : A \to S \to \mathrm{PMF}(O)$,
given by $K(s', o \mid s, a) = T(s' \mid s, a)\, Z(o \mid a, s')$. -/
noncomputable def pomdpKernelOfFactor {S A O : Type*} (T : S → A → PMF S)
    (Z : A → S → PMF O) (s : S) (a : A) : PMF (S × O) :=
  (T s a).bind fun s' ↦ (Z a s').map fun o ↦ (s', o)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.pomdpKernelOfFactor`. -/
lemma pomdpKernelOfFactor_def {S A O : Type*} (T : S → A → PMF S) (Z : A → S → PMF O)
    (s : S) (a : A) :
    pomdpKernelOfFactor T Z s a = (T s a).bind fun s' ↦ (Z a s').map fun o ↦ (s', o) := by
  rfl

/-- Pointwise mass evaluation of `PaperLib.ProbabilityTheory.pomdpKernelOfFactor` at
$p = (s', o) \in S \times O$. -/
@[simp, grind =]
lemma pomdpKernelOfFactor_apply {S A O : Type*} (T : S → A → PMF S) (Z : A → S → PMF O)
    (s : S) (a : A) (p : S × O) :
    pomdpKernelOfFactor T Z s a p = T s a p.1 * Z a p.1 p.2 := by
  classical
  rw [pomdpKernelOfFactor_def, PMF.bind_apply]
  rw [tsum_eq_single p.1]
  · simp only [PMF.map_apply]
    rw [tsum_eq_single p.2]
    · simp
    · intro o ho
      simp [Prod.ext_iff, ho.symm]
  · intro s' hs'
    have hzero : ((Z a s').map fun o ↦ (s', o)) p = 0 := by
      rw [PMF.map_apply]
      refine (tsum_congr fun o ↦ ?_).trans tsum_zero
      exact ite_eq_right fun h ↦ absurd (congrArg Prod.fst h).symm hs'
    rw [hzero, mul_zero]

/-- Real-valued pointwise mass evaluation of `PaperLib.ProbabilityTheory.pomdpKernelOfFactor`. -/
lemma toReal_pomdpKernelOfFactor_apply {S A O : Type*} (T : S → A → PMF S) (Z : A → S → PMF O)
    (s : S) (a : A) (p : S × O) :
    (pomdpKernelOfFactor T Z s a p).toReal = (T s a p.1).toReal * (Z a p.1 p.2).toReal := by
  rw [pomdpKernelOfFactor_apply, ENNReal.toReal_mul]

variable {S A O : Type*} [Fintype S]

/-- Unnormalized Bayes posterior $\tilde{b}_{a, o}(s') = \sum_{s \in S} b(s)\,K(s', o \mid s, a)$
given prior belief $b \in \Delta_S$, action $a \in A$, and observation $o \in O$. -/
noncomputable def pomdpUnnormBelief (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S)
    (a : A) (o : O) (s' : S) : ℝ :=
  ∑ s : S, b.weights s * (K s a (s', o)).toReal

/-- Unfolding formula for `PaperLib.ProbabilityTheory.pomdpUnnormBelief`. -/
lemma pomdpUnnormBelief_def (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S) (a : A) (o : O) :
    pomdpUnnormBelief K b a o = fun s' ↦ ∑ s : S, b.weights s * (K s a (s', o)).toReal := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.pomdpUnnormBelief` at next state
$s' \in S$. -/
@[simp, grind =]
lemma pomdpUnnormBelief_apply (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S) (a : A) (o : O)
    (s' : S) :
    pomdpUnnormBelief K b a o s' = ∑ s : S, b.weights s * (K s a (s', o)).toReal := by
  rfl

/-- Every coordinate of the unnormalized Bayes posterior
`PaperLib.ProbabilityTheory.pomdpUnnormBelief` is nonnegative. -/
lemma pomdpUnnormBelief_nonneg (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S) (a : A) (o : O)
    (s' : S) :
    0 ≤ pomdpUnnormBelief K b a o s' :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (b.weights_nonneg s) ENNReal.toReal_nonneg

/-- Marginal observation likelihood $\mathbb{P}(o \mid b, a) = \sum_{s' \in S} \tilde{b}_{a, o}(s')$
for prior belief $b \in \Delta_S$, action $a \in A$, and observation $o \in O$. -/
noncomputable def pomdpObsProb (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S) (a : A)
    (o : O) : ℝ :=
  ∑ s' : S, pomdpUnnormBelief K b a o s'

/-- Unfolding formula for `PaperLib.ProbabilityTheory.pomdpObsProb`. -/
lemma pomdpObsProb_def (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S) (a : A) :
    pomdpObsProb K b a = fun o ↦ ∑ s' : S, pomdpUnnormBelief K b a o s' := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.pomdpObsProb` at observation $o \in O$. -/
@[simp, grind =]
lemma pomdpObsProb_apply (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S) (a : A) (o : O) :
    pomdpObsProb K b a o = ∑ s' : S, pomdpUnnormBelief K b a o s' := by
  rfl

/-- The marginal observation likelihood `PaperLib.ProbabilityTheory.pomdpObsProb` is nonnegative. -/
lemma pomdpObsProb_nonneg (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S) (a : A) (o : O) :
    0 ≤ pomdpObsProb K b a o :=
  Finset.sum_nonneg fun s' _ ↦ pomdpUnnormBelief_nonneg K b a o s'

/-- On a finite observation space $O$, the marginal observation likelihoods sum to $1$:
$\sum_{o \in O} \mathbb{P}(o \mid b, a) = 1$. -/
theorem sum_pomdpObsProb_eq_one [Fintype O] (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S)
    (a : A) :
    ∑ o : O, pomdpObsProb K b a o = 1 := by
  calc
    ∑ o : O, pomdpObsProb K b a o
      = ∑ o : O, ∑ s' : S, ∑ s : S, b.weights s * (K s a (s', o)).toReal := by
        simp only [pomdpObsProb_apply, pomdpUnnormBelief_apply]
    _ = ∑ o : O, ∑ s : S, ∑ s' : S, b.weights s * (K s a (s', o)).toReal := by
        refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_comm
    _ = ∑ s : S, ∑ o : O, ∑ s' : S, b.weights s * (K s a (s', o)).toReal :=
        Finset.sum_comm
    _ = ∑ s : S, b.weights s * ∑ p : S × O, (K s a p).toReal := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, Fintype.sum_prod_type]
    _ = ∑ s : S, b.weights s * 1 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simpa only [PMF.toProbDist_apply] using
          congrArg (b.weights s * ·) (K s a).isProbDist_toProbDist.sum_eq_one
    _ = 1 := by
        simp only [mul_one, StdSimplex.total_of_fintype]

/-- On a finite observation space $O$, the observation likelihood family
$o \mapsto \mathbb{P}(o \mid b, a)$ satisfies `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_pomdpObsProb [Fintype O] (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S)
    (a : A) :
    IsProbDist (pomdpObsProb K b a) :=
  isProbDist_iff.mpr ⟨pomdpObsProb_nonneg K b a, sum_pomdpObsProb_eq_one K b a⟩

/-- Observation probability mass function on a finite observation space $O$ induced by prior belief
$b \in \Delta_S$, action $a \in A$, and kernel $K$. -/
noncomputable def pomdpObsPMF [Fintype O] (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S)
    (a : A) : PMF O :=
  (isProbDist_pomdpObsProb K b a).toPMF

/-- Unfolding formula for `PaperLib.ProbabilityTheory.pomdpObsPMF`. -/
lemma pomdpObsPMF_def [Fintype O] (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S) (a : A) :
    pomdpObsPMF K b a = (isProbDist_pomdpObsProb K b a).toPMF := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.pomdpObsPMF` at observation $o \in O$. -/
@[simp, grind =]
lemma pomdpObsPMF_apply [Fintype O] (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S) (a : A)
    (o : O) :
    pomdpObsPMF K b a o = ENNReal.ofReal (pomdpObsProb K b a o) := by
  rfl

/-- Converting `PaperLib.ProbabilityTheory.pomdpObsPMF` to its real probability distribution
recovers `PaperLib.ProbabilityTheory.pomdpObsProb`. -/
@[simp, grind =]
lemma toProbDist_pomdpObsPMF [Fintype O] (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S)
    (a : A) :
    (pomdpObsPMF K b a).toProbDist = pomdpObsProb K b a :=
  (isProbDist_pomdpObsProb K b a).toProbDist_toPMF

/-- Taking `ENNReal.toReal` of `PaperLib.ProbabilityTheory.pomdpObsPMF K b a o` recovers
`PaperLib.ProbabilityTheory.pomdpObsProb K b a o`. -/
lemma toReal_pomdpObsPMF_apply [Fintype O] (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S)
    (a : A) (o : O) :
    (pomdpObsPMF K b a o).toReal = pomdpObsProb K b a o :=
  (isProbDist_pomdpObsProb K b a).toReal_toPMF_apply o

/-- Relating `PaperLib.ProbabilityTheory.pomdpObsPMF` to the canonical equivalence
`ProbabilityTheory.probDistEquivPMF`. -/
lemma pomdpObsPMF_eq_probDistEquivPMF [Fintype O] (K : S → A → PMF (S × O))
    (b : StdSimplex ℝ S) (a : A) :
    pomdpObsPMF K b a = probDistEquivPMF O ⟨pomdpObsProb K b a, isProbDist_pomdpObsProb K b a⟩ := by
  rfl

/-- Normalized Bayes filter $\tau(b, a, o) \in \Delta_S$: returns the normalized posterior
$\tilde{b}_{a, o}(s') / \mathbb{P}(o \mid b, a)$ when $\mathbb{P}(o \mid b, a) > 0$, and falls
back to the prior belief $b$ when $\mathbb{P}(o \mid b, a) = 0$. -/
noncomputable def pomdpBayesUpdate (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S)
    (a : A) (o : O) : StdSimplex ℝ S := by
  classical
  exact if h : pomdpObsProb K b a o = 0 then b else
    { weights := Finsupp.equivFunOnFinite.symm fun s' ↦
        pomdpUnnormBelief K b a o s' / pomdpObsProb K b a o
      nonneg := fun s' ↦ by
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        exact div_nonneg (pomdpUnnormBelief_nonneg K b a o s') (pomdpObsProb_nonneg K b a o)
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ← Finset.sum_div,
          ← pomdpObsProb_apply]
        exact div_self h }

/-- When the observation likelihood vanishes ($\mathbb{P}(o \mid b, a) = 0$), the normalized Bayes
filter returns the prior belief $b$. -/
lemma pomdpBayesUpdate_of_zero (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S) (a : A) (o : O)
    (h : pomdpObsProb K b a o = 0) :
    pomdpBayesUpdate K b a o = b := by
  classical
  exact dite_eq_left h

/-- When the observation likelihood is strictly positive ($\mathbb{P}(o \mid b, a) > 0$), the
$s'$-weight of `PaperLib.ProbabilityTheory.pomdpBayesUpdate K b a o` equals
$\tilde{b}_{a, o}(s') / \mathbb{P}(o \mid b, a)$. -/
lemma pomdpBayesUpdate_weights_of_pos (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S) (a : A)
    (o : O) (h : 0 < pomdpObsProb K b a o) (s' : S) :
    (pomdpBayesUpdate K b a o).weights s' =
      pomdpUnnormBelief K b a o s' / pomdpObsProb K b a o := by
  classical
  rw [pomdpBayesUpdate, dite_eq_right h.ne']
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]

/-- Unconditional Bayes product identity: for every $b \in \Delta_S$, $a \in A$, $o \in O$, and
$s' \in S$, $\mathbb{P}(o \mid b, a) \, \tau(b, a, o)(s') = \tilde{b}_{a, o}(s')$. -/
theorem pomdpObsProb_mul_pomdpBayesUpdate_weights (K : S → A → PMF (S × O)) (b : StdSimplex ℝ S)
    (a : A) (o : O) (s' : S) :
    pomdpObsProb K b a o * (pomdpBayesUpdate K b a o).weights s' =
      pomdpUnnormBelief K b a o s' := by
  rcases (pomdpObsProb_nonneg K b a o).lt_or_eq with hpos | hzero
  · rw [pomdpBayesUpdate_weights_of_pos K b a o hpos s', mul_div_cancel₀ _ hpos.ne']
  · have hsum : ∑ x : S, pomdpUnnormBelief K b a o x = 0 := by
      simpa [pomdpObsProb_apply] using hzero.symm
    have hzero_s' : pomdpUnnormBelief K b a o s' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        pomdpUnnormBelief_nonneg K b a o x).mp hsum s' (Finset.mem_univ s')
    rw [← hzero, zero_mul, hzero_s']

/-- Total-expectation / disintegration identity for Bayes filtering on a finite observation space
$O$: for every observable $f : S \to \mathbb{R}$,
$\sum_{o} \mathbb{P}(o \mid b, a) \sum_{s'} \tau(b, a, o)(s') f(s') =
\sum_s b(s) \sum_{s'} \sum_o K(s', o \mid s, a) f(s')$. -/
theorem sum_pomdpObsProb_mul_sum_pomdpBayesUpdate [Fintype O] (K : S → A → PMF (S × O))
    (b : StdSimplex ℝ S) (a : A) (f : S → ℝ) :
    ∑ o : O, pomdpObsProb K b a o * ∑ s' : S, (pomdpBayesUpdate K b a o).weights s' * f s' =
      ∑ s : S, b.weights s * ∑ s' : S, ∑ o : O, (K s a (s', o)).toReal * f s' := by
  calc
    ∑ o : O, pomdpObsProb K b a o * ∑ s' : S, (pomdpBayesUpdate K b a o).weights s' * f s'
      = ∑ o : O, ∑ s' : S,
          (pomdpObsProb K b a o * (pomdpBayesUpdate K b a o).weights s') * f s' := by
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s' _ ↦ (mul_assoc _ _ _).symm
    _ = ∑ o : O, ∑ s' : S, (∑ s : S, b.weights s * (K s a (s', o)).toReal) * f s' := by
        simp_rw [pomdpObsProb_mul_pomdpBayesUpdate_weights, pomdpUnnormBelief_apply]
    _ = ∑ o : O, ∑ s' : S, ∑ s : S, b.weights s * ((K s a (s', o)).toReal * f s') := by
        refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ ↦ mul_assoc _ _ _
    _ = ∑ o : O, ∑ s : S, ∑ s' : S, b.weights s * ((K s a (s', o)).toReal * f s') := by
        refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_comm
    _ = ∑ s : S, ∑ o : O, ∑ s' : S, b.weights s * ((K s a (s', o)).toReal * f s') :=
        Finset.sum_comm
    _ = ∑ s : S, b.weights s * ∑ s' : S, ∑ o : O, (K s a (s', o)).toReal * f s' := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]

end BayesFilter

section BeliefMixtures

open Convexity

/-- Convex mixture $(1 - t) b_1 + t b_2$ in `Convexity.StdSimplex ℝ S` for beliefs
$b_1, b_2 \in \Delta_S$ and interpolation parameter $t \in [0, 1]$. -/
noncomputable def stdSimplexMix {S : Type*} (b₁ b₂ : StdSimplex ℝ S) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : StdSimplex ℝ S :=
  Convexity.convexCombPair (1 - t) t (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t) b₁ b₂

/-- Unfolding formula for `PaperLib.ProbabilityTheory.stdSimplexMix`. -/
lemma stdSimplexMix_def {S : Type*} (b₁ b₂ : StdSimplex ℝ S) (t : ℝ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    stdSimplexMix b₁ b₂ t ht0 ht1 =
      Convexity.convexCombPair (1 - t) t (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t) b₁ b₂ := by
  rfl

/-- Coordinatewise weight formula for `PaperLib.ProbabilityTheory.stdSimplexMix`:
$((1 - t) b_1 + t b_2)(s) = (1 - t) b_1(s) + t b_2(s)$. -/
@[simp, grind =]
lemma stdSimplexMix_weights_apply {S : Type*} (b₁ b₂ : StdSimplex ℝ S) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : S) :
    (stdSimplexMix b₁ b₂ t ht0 ht1).weights s = (1 - t) * b₁.weights s + t * b₂.weights s := by
  simp [stdSimplexMix_def]

/-- Convex mixture at $t = 0$ recovers $b_1$. -/
lemma stdSimplexMix_zero {S : Type*} (b₁ b₂ : StdSimplex ℝ S) :
    stdSimplexMix b₁ b₂ 0 le_rfl zero_le_one = b₁ := by
  ext s
  simp

/-- Convex mixture at $t = 1$ recovers $b_2$. -/
lemma stdSimplexMix_one {S : Type*} (b₁ b₂ : StdSimplex ℝ S) :
    stdSimplexMix b₁ b₂ 1 zero_le_one le_rfl = b₂ := by
  ext s
  simp

variable {S A O : Type*} [Fintype S]

/-- Linearity of the unnormalized Bayes posterior under simplex convex mixtures. -/
theorem pomdpUnnormBelief_stdSimplexMix (K : S → A → PMF (S × O))
    (b₁ b₂ : StdSimplex ℝ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a : A) (o : O) (s' : S) :
    pomdpUnnormBelief K (stdSimplexMix b₁ b₂ t ht0 ht1) a o s' =
      (1 - t) * pomdpUnnormBelief K b₁ a o s' + t * pomdpUnnormBelief K b₂ a o s' := by
  simp only [pomdpUnnormBelief_apply, stdSimplexMix_weights_apply, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]

/-- Affine mixing law for marginal observation probabilities under simplex convex mixtures:
$\mathbb{P}(o \mid (1 - t) b_1 + t b_2, a) =
(1 - t)\,\mathbb{P}(o \mid b_1, a) + t\,\mathbb{P}(o \mid b_2, a)$. -/
theorem pomdpObsProb_stdSimplexMix (K : S → A → PMF (S × O))
    (b₁ b₂ : StdSimplex ℝ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a : A) (o : O) :
    pomdpObsProb K (stdSimplexMix b₁ b₂ t ht0 ht1) a o =
      (1 - t) * pomdpObsProb K b₁ a o + t * pomdpObsProb K b₂ a o := by
  simp only [pomdpObsProb_apply, pomdpUnnormBelief_stdSimplexMix, Finset.sum_add_distrib,
    ← Finset.mul_sum]

/-- Under a simplex convex mixture $(1 - t) b_1 + t b_2$, the second component's weighted
observation likelihood $t\,\mathbb{P}(o \mid b_2, a)$ does not exceed the mixture likelihood
$\mathbb{P}(o \mid (1 - t) b_1 + t b_2, a)$. -/
lemma mul_pomdpObsProb_le_pomdpObsProb_stdSimplexMix (K : S → A → PMF (S × O))
    (b₁ b₂ : StdSimplex ℝ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a : A) (o : O) :
    t * pomdpObsProb K b₂ a o ≤ pomdpObsProb K (stdSimplexMix b₁ b₂ t ht0 ht1) a o := by
  rw [pomdpObsProb_stdSimplexMix]
  linarith [mul_nonneg (sub_nonneg.mpr ht1) (pomdpObsProb_nonneg K b₁ a o)]

/-- Convex decomposition of the Bayes-updated posterior under a simplex convex mixture: whenever
$\mathbb{P}(o \mid (1 - t) b_1 + t b_2, a) > 0$, setting
$\theta = t\,\mathbb{P}(o \mid b_2, a) / \mathbb{P}(o \mid (1 - t) b_1 + t b_2, a) \in [0, 1]$
yields $\tau((1 - t) b_1 + t b_2, a, o) = (1 - \theta)\,\tau(b_1, a, o) + \theta\,\tau(b_2, a, o)$.
-/
theorem pomdpBayesUpdate_stdSimplexMix (K : S → A → PMF (S × O))
    (b₁ b₂ : StdSimplex ℝ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a : A) (o : O)
    (hpos : 0 < pomdpObsProb K (stdSimplexMix b₁ b₂ t ht0 ht1) a o) :
    pomdpBayesUpdate K (stdSimplexMix b₁ b₂ t ht0 ht1) a o =
      stdSimplexMix (pomdpBayesUpdate K b₁ a o) (pomdpBayesUpdate K b₂ a o)
        (t * pomdpObsProb K b₂ a o / pomdpObsProb K (stdSimplexMix b₁ b₂ t ht0 ht1) a o)
        (div_nonneg (mul_nonneg ht0 (pomdpObsProb_nonneg K b₂ a o)) hpos.le)
        (div_le_one_of_le₀ (mul_pomdpObsProb_le_pomdpObsProb_stdSimplexMix K b₁ b₂ ht0 ht1 a o)
          hpos.le) := by
  ext s'
  simp only [stdSimplexMix_weights_apply]
  set p := pomdpObsProb K (stdSimplexMix b₁ b₂ t ht0 ht1) a o
  set p₁ := pomdpObsProb K b₁ a o
  set p₂ := pomdpObsProb K b₂ a o
  set θ := t * p₂ / p
  have hp_ne : p ≠ 0 := hpos.ne'
  apply mul_left_cancel₀ hp_ne
  have hmix : p = (1 - t) * p₁ + t * p₂ := pomdpObsProb_stdSimplexMix K b₁ b₂ ht0 ht1 a o
  have h1θ : p * (1 - θ) = (1 - t) * p₁ := by
    dsimp [θ]
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hp_ne, hmix]
    ring
  have hθ : p * θ = t * p₂ := mul_div_cancel₀ _ hp_ne
  calc
    p * (pomdpBayesUpdate K (stdSimplexMix b₁ b₂ t ht0 ht1) a o).weights s'
      = pomdpUnnormBelief K (stdSimplexMix b₁ b₂ t ht0 ht1) a o s' :=
        pomdpObsProb_mul_pomdpBayesUpdate_weights K _ a o s'
    _ = (1 - t) * pomdpUnnormBelief K b₁ a o s' + t * pomdpUnnormBelief K b₂ a o s' :=
        pomdpUnnormBelief_stdSimplexMix K b₁ b₂ ht0 ht1 a o s'
    _ = (1 - t) * (p₁ * (pomdpBayesUpdate K b₁ a o).weights s') +
          t * (p₂ * (pomdpBayesUpdate K b₂ a o).weights s') := by
        rw [pomdpObsProb_mul_pomdpBayesUpdate_weights K b₁ a o s',
          pomdpObsProb_mul_pomdpBayesUpdate_weights K b₂ a o s']
    _ = (p * (1 - θ)) * (pomdpBayesUpdate K b₁ a o).weights s' +
          (p * θ) * (pomdpBayesUpdate K b₂ a o).weights s' := by
        rw [h1θ, hθ, mul_assoc, mul_assoc]
    _ = p * ((1 - θ) * (pomdpBayesUpdate K b₁ a o).weights s' +
          θ * (pomdpBayesUpdate K b₂ a o).weights s') := by
        ring

end BeliefMixtures

section BeliefStepAndContinuity

open Convexity Filter Topology
open scoped BoundedContinuousFunction NNReal

variable {S A O : Type*} [Fintype S]

section StepAlgebra

variable [Fintype O]

/-- One-step belief expectation operator
$(\mathcal{P}_a V)(b) = \sum_{o \in O} \mathbb{P}(o \mid b, a)\,V(\tau(b, a, o))$ on belief-space
functions $V : \Delta_S \to \mathbb{R}$. -/
noncomputable def pomdpBeliefStep (K : S → A → PMF (S × O)) (a : A) (V : StdSimplex ℝ S → ℝ)
    (b : StdSimplex ℝ S) : ℝ :=
  ∑ o : O, pomdpObsProb K b a o * V (pomdpBayesUpdate K b a o)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.pomdpBeliefStep`. -/
lemma pomdpBeliefStep_def (K : S → A → PMF (S × O)) (a : A) (V : StdSimplex ℝ S → ℝ) :
    pomdpBeliefStep K a V =
      fun b ↦ ∑ o : O, pomdpObsProb K b a o * V (pomdpBayesUpdate K b a o) := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.pomdpBeliefStep` at belief
$b \in \Delta_S$. -/
@[simp, grind =]
lemma pomdpBeliefStep_apply (K : S → A → PMF (S × O)) (a : A) (V : StdSimplex ℝ S → ℝ)
    (b : StdSimplex ℝ S) :
    pomdpBeliefStep K a V b =
      ∑ o : O, pomdpObsProb K b a o * V (pomdpBayesUpdate K b a o) := by
  rfl

/-- Additivity of `PaperLib.ProbabilityTheory.pomdpBeliefStep` in $V$. -/
lemma pomdpBeliefStep_add (K : S → A → PMF (S × O)) (a : A) (U V : StdSimplex ℝ S → ℝ)
    (b : StdSimplex ℝ S) :
    pomdpBeliefStep K a (U + V) b = pomdpBeliefStep K a U b + pomdpBeliefStep K a V b := by
  simp only [pomdpBeliefStep_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `PaperLib.ProbabilityTheory.pomdpBeliefStep` in $V$. -/
lemma pomdpBeliefStep_smul (K : S → A → PMF (S × O)) (a : A) (c : ℝ) (V : StdSimplex ℝ S → ℝ)
    (b : StdSimplex ℝ S) :
    pomdpBeliefStep K a (c • V) b = c * pomdpBeliefStep K a V b := by
  simp only [pomdpBeliefStep_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun o _ ↦ by ring

/-- Pointwise monotonicity of `PaperLib.ProbabilityTheory.pomdpBeliefStep` in $V$. -/
lemma pomdpBeliefStep_mono (K : S → A → PMF (S × O)) (a : A) {U V : StdSimplex ℝ S → ℝ}
    (hUV : ∀ b', U b' ≤ V b') (b : StdSimplex ℝ S) :
    pomdpBeliefStep K a U b ≤ pomdpBeliefStep K a V b :=
  Finset.sum_le_sum fun o _ ↦
    mul_le_mul_of_nonneg_left (hUV _) (pomdpObsProb_nonneg K b a o)

/-- Preservation of constant functions by `PaperLib.ProbabilityTheory.pomdpBeliefStep`. -/
lemma pomdpBeliefStep_const (K : S → A → PMF (S × O)) (a : A) (c : ℝ) (b : StdSimplex ℝ S) :
    pomdpBeliefStep K a (fun _ ↦ c) b = c := by
  simp only [pomdpBeliefStep_apply, ← Finset.sum_mul, sum_pomdpObsProb_eq_one, one_mul]

/-- Preservation of zero by `PaperLib.ProbabilityTheory.pomdpBeliefStep`. -/
lemma pomdpBeliefStep_zero (K : S → A → PMF (S × O)) (a : A) (b : StdSimplex ℝ S) :
    pomdpBeliefStep K a 0 b = 0 := by
  simpa only [Pi.zero_def] using pomdpBeliefStep_const K a 0 b

/-- Constant-shift equivariance of `PaperLib.ProbabilityTheory.pomdpBeliefStep`. -/
lemma pomdpBeliefStep_add_const (K : S → A → PMF (S × O)) (a : A) (V : StdSimplex ℝ S → ℝ)
    (c : ℝ) (b : StdSimplex ℝ S) :
    pomdpBeliefStep K a (fun b' ↦ V b' + c) b = pomdpBeliefStep K a V b + c := by
  have hadd := pomdpBeliefStep_add K a V (fun _ ↦ c) b
  rw [pomdpBeliefStep_const] at hadd
  exact hadd

end StepAlgebra

/-- Continuity of the unnormalized Bayes posterior coordinate $b \mapsto \tilde{b}_{a, o}(s')$ on
`Convexity.StdSimplex ℝ S`. -/
theorem continuous_pomdpUnnormBelief (K : S → A → PMF (S × O)) (a : A) (o : O) (s' : S) :
    Continuous (fun b : StdSimplex ℝ S ↦ pomdpUnnormBelief K b a o s') := by
  simp only [pomdpUnnormBelief_apply]
  exact continuous_finsetSum _ fun s _ ↦
    (StdSimplex.continuous_weights_apply ℝ s).mul continuous_const

/-- Continuity of the marginal observation likelihood $b \mapsto \mathbb{P}(o \mid b, a)$ on
`Convexity.StdSimplex ℝ S`. -/
theorem continuous_pomdpObsProb (K : S → A → PMF (S × O)) (a : A) (o : O) :
    Continuous (fun b : StdSimplex ℝ S ↦ pomdpObsProb K b a o) := by
  simp only [pomdpObsProb_apply]
  exact continuous_finsetSum _ fun s' _ ↦ continuous_pomdpUnnormBelief K a o s'

/-- Continuity of the normalized Bayes filter $b \mapsto \tau(b, a, o)$ at every prior belief
$b_0 \in \Delta_S$ where $\mathbb{P}(o \mid b_0, a) > 0$. -/
theorem continuousAt_pomdpBayesUpdate_of_pos (K : S → A → PMF (S × O)) (a : A) (o : O)
    {b₀ : StdSimplex ℝ S} (hpos : 0 < pomdpObsProb K b₀ a o) :
    ContinuousAt (fun b : StdSimplex ℝ S ↦ pomdpBayesUpdate K b a o) b₀ := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ S).continuousAt_iff, continuousAt_pi]
  intro s'
  have hratio : ContinuousAt
      (fun b : StdSimplex ℝ S ↦ pomdpUnnormBelief K b a o s' / pomdpObsProb K b a o) b₀ :=
    (continuous_pomdpUnnormBelief K a o s').continuousAt.div
      (continuous_pomdpObsProb K a o).continuousAt hpos.ne'
  refine hratio.congr ?_
  have hev : ∀ᶠ b in 𝓝 b₀, 0 < pomdpObsProb K b a o :=
    (continuous_pomdpObsProb K a o).continuousAt.eventually (lt_mem_nhds hpos)
  filter_upwards [hev] with b hb
  exact (pomdpBayesUpdate_weights_of_pos K b a o hb s').symm

/-- Feller continuity of the one-step belief expectation operator: for any continuous function
$V \in C(\Delta_S, \mathbb{R})$ and action $a \in A$, the map $b \mapsto (\mathcal{P}_a V)(b)$ is
continuous on `Convexity.StdSimplex ℝ S`. -/
theorem continuous_pomdpBeliefStep [Fintype O] (K : S → A → PMF (S × O)) (a : A)
    (V : C(StdSimplex ℝ S, ℝ)) :
    Continuous (fun b : StdSimplex ℝ S ↦ pomdpBeliefStep K a V b) := by
  simp only [pomdpBeliefStep_apply]
  refine continuous_finsetSum _ fun o _ ↦ continuous_iff_continuousAt.mpr fun b₀ ↦ ?_
  rcases (pomdpObsProb_nonneg K b₀ a o).lt_or_eq with hpos | hzero
  · exact (continuous_pomdpObsProb K a o).continuousAt.mul
      (V.continuous.continuousAt.comp (continuousAt_pomdpBayesUpdate_of_pos K a o hpos))
  · let Vb : StdSimplex ℝ S →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact V
    have hlim : Tendsto (fun b : StdSimplex ℝ S ↦ pomdpObsProb K b a o * ‖Vb‖) (𝓝 b₀) (𝓝 0) := by
      have h0 : pomdpObsProb K b₀ a o * ‖Vb‖ = 0 := by rw [← hzero, zero_mul]
      rw [← h0]
      exact (continuous_pomdpObsProb K a o).continuousAt.mul_const ‖Vb‖
    have hnorm : Tendsto (fun b : StdSimplex ℝ S ↦
        ‖pomdpObsProb K b a o * V (pomdpBayesUpdate K b a o)‖) (𝓝 b₀) (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun b ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pomdpObsProb_nonneg K b a o)]
        exact mul_le_mul_of_nonneg_left (Vb.norm_coe_le_norm _) (pomdpObsProb_nonneg K b a o))
        hlim
    have htend : Tendsto (fun b : StdSimplex ℝ S ↦
        pomdpObsProb K b a o * V (pomdpBayesUpdate K b a o)) (𝓝 b₀) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    rw [ContinuousAt, ← hzero, zero_mul]
    exact htend

section FellerAndMarkovBridges

variable [Fintype O]

/-- Bounded continuous one-step belief expectation operator
$\mathcal{P}_a : (\Delta_S \to_b \mathbb{R}) \to (\Delta_S \to_b \mathbb{R})$ on the compact
simplex `Convexity.StdSimplex ℝ S`. -/
noncomputable def pomdpBeliefStepBCF (K : S → A → PMF (S × O)) (a : A)
    (V : StdSimplex ℝ S →ᵇ ℝ) : StdSimplex ℝ S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨pomdpBeliefStep K a V, continuous_pomdpBeliefStep K a V.toContinuousMap⟩

/-- Unfolding formula for `PaperLib.ProbabilityTheory.pomdpBeliefStepBCF`. -/
lemma pomdpBeliefStepBCF_def (K : S → A → PMF (S × O)) (a : A) (V : StdSimplex ℝ S →ᵇ ℝ) :
    pomdpBeliefStepBCF K a V = BoundedContinuousFunction.mkOfCompact
      ⟨pomdpBeliefStep K a V, continuous_pomdpBeliefStep K a V.toContinuousMap⟩ := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.pomdpBeliefStepBCF` at belief
$b \in \Delta_S$. -/
@[simp, grind =]
lemma pomdpBeliefStepBCF_apply (K : S → A → PMF (S × O)) (a : A) (V : StdSimplex ℝ S →ᵇ ℝ)
    (b : StdSimplex ℝ S) :
    pomdpBeliefStepBCF K a V b = pomdpBeliefStep K a V b := by
  rfl

/-- For every action $a \in A$, `PaperLib.ProbabilityTheory.pomdpBeliefStepBCF K a` is a Feller
Markov operator on $\Delta_S \to_b \mathbb{R}$. -/
theorem isFellerMarkovOp_pomdpBeliefStepBCF (K : S → A → PMF (S × O)) (a : A) :
    IsFellerMarkovOp (pomdpBeliefStepBCF K a) := by
  rw [isFellerMarkovOp_iff]
  refine ⟨fun U V hUV b ↦ pomdpBeliefStep_mono K a hUV b, fun V c ↦ ?_, ?_⟩
  · ext b
    rw [pomdpBeliefStepBCF_apply, add_apply, BoundedContinuousFunction.const_apply]
    change pomdpBeliefStep K a (fun b' ↦ V b' + c) b = pomdpBeliefStep K a V b + c
    exact pomdpBeliefStep_add_const K a V c b
  · ext b
    rw [pomdpBeliefStepBCF_apply, FunLike.coe_zero, Pi.zero_apply]
    exact pomdpBeliefStep_zero K a b

/-- For every action $a \in A$, `PaperLib.ProbabilityTheory.pomdpBeliefStepBCF K a` is
$1$-Lipschitz in the supremum metric on $\Delta_S \to_b \mathbb{R}$. -/
theorem lipschitzWith_one_pomdpBeliefStepBCF (K : S → A → PMF (S × O)) (a : A) :
    LipschitzWith 1 (pomdpBeliefStepBCF K a) :=
  (isFellerMarkovOp_pomdpBeliefStepBCF K a).lipschitzWith_one

/-- Linear one-step belief Markov expectation operator
$\mathcal{P}_a : (\Delta_S \to \mathbb{R}) \to_{\mathbb{R}} (\Delta_S \to \mathbb{R})$. -/
noncomputable def pomdpBeliefExpectationOp (K : S → A → PMF (S × O)) (a : A) :
    (StdSimplex ℝ S → ℝ) →ₗ[ℝ] (StdSimplex ℝ S → ℝ) where
  toFun := pomdpBeliefStep K a
  map_add' U V := funext fun b ↦ pomdpBeliefStep_add K a U V b
  map_smul' c V := funext fun b ↦ pomdpBeliefStep_smul K a c V b

/-- Unfolding formula for `PaperLib.ProbabilityTheory.pomdpBeliefExpectationOp`. -/
lemma pomdpBeliefExpectationOp_def (K : S → A → PMF (S × O)) (a : A)
    (V : StdSimplex ℝ S → ℝ) :
    pomdpBeliefExpectationOp K a V = pomdpBeliefStep K a V := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.pomdpBeliefExpectationOp` at belief
$b \in \Delta_S$. -/
@[simp, grind =]
lemma pomdpBeliefExpectationOp_apply (K : S → A → PMF (S × O)) (a : A)
    (V : StdSimplex ℝ S → ℝ) (b : StdSimplex ℝ S) :
    pomdpBeliefExpectationOp K a V b = pomdpBeliefStep K a V b := by
  rfl

/-- For every action $a \in A$, `PaperLib.ProbabilityTheory.pomdpBeliefExpectationOp K a` is a
Markov expectation operator on $\Delta_S \to \mathbb{R}$. -/
theorem isMarkovExpectationOp_pomdpBeliefExpectationOp (K : S → A → PMF (S × O)) (a : A) :
    IsMarkovExpectationOp (pomdpBeliefExpectationOp K a) := by
  rw [isMarkovExpectationOp_iff]
  exact ⟨fun _ _ hUV b ↦ pomdpBeliefStep_mono K a hUV b,
    fun b ↦ pomdpBeliefStep_const K a 1 b⟩

end FellerAndMarkovBridges

end BeliefStepAndContinuity

section BoolWitnesses

open Convexity
open scoped ENNReal

/-- Binary symmetric noisy observation channel kernel on `Bool` with static hidden state
($s' = s$) and crossover probability $p \in [0, 1]$ (giving $1 - p$ when $o = s$ and $p$ when
$o \ne s$). -/
noncomputable def binarySymmetricChannelKernel {A : Type*} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Bool) (a : A) : PMF (Bool × Bool) :=
  pomdpKernelOfFactor (fun s _ ↦ PMF.pure s)
    (fun _ s ↦ ((isProbDist_iff (p := fun o : Bool ↦ if o = s then 1 - p else p)).mpr
      ⟨fun o ↦ by split_ifs <;> linarith, by cases s <;> simp⟩).toPMF) s a

/-- Unfolding formula for `PaperLib.ProbabilityTheory.binarySymmetricChannelKernel`. -/
lemma binarySymmetricChannelKernel_def {A : Type*} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Bool) (a : A) :
    binarySymmetricChannelKernel p hp0 hp1 s a =
      pomdpKernelOfFactor (fun s _ ↦ PMF.pure s)
        (fun _ s ↦ ((isProbDist_iff (p := fun o : Bool ↦ if o = s then 1 - p else p)).mpr
          ⟨fun o ↦ by split_ifs <;> linarith, by cases s <;> simp⟩).toPMF) s a := by
  rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.binarySymmetricChannelKernel` at
$(s', o)$. -/
@[simp, grind =]
lemma binarySymmetricChannelKernel_apply {A : Type*} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Bool) (a : A) (q : Bool × Bool) :
    binarySymmetricChannelKernel p hp0 hp1 s a q =
      if q.1 = s then ENNReal.ofReal (if q.2 = s then 1 - p else p) else 0 := by
  rw [binarySymmetricChannelKernel_def, pomdpKernelOfFactor_apply, PMF.pure_apply]
  by_cases h1 : q.1 = s <;> simp [h1]

/-- Real-valued pointwise evaluation of
`PaperLib.ProbabilityTheory.binarySymmetricChannelKernel`. -/
lemma toReal_binarySymmetricChannelKernel_apply {A : Type*} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Bool) (a : A) (s' o : Bool) :
    (binarySymmetricChannelKernel p hp0 hp1 s a (s', o)).toReal =
      if s' = s then (if o = s then 1 - p else p) else 0 := by
  rw [binarySymmetricChannelKernel_apply]
  split_ifs with h1 h2
  · exact ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)
  · exact ENNReal.toReal_ofReal hp0
  · simp

/-- On `Bool` under `PaperLib.ProbabilityTheory.binarySymmetricChannelKernel` with crossover
probability $1/4$, observing `false` from the uniform barycenter prior $(1/2, 1/2)$ yields
observation
likelihood $1/2$ and updated posterior weights $(3/4, 1/4)$. -/
theorem pomdpBayesUpdate_binarySymmetricChannel_barycenter :
    pomdpObsProb
        (binarySymmetricChannelKernel (A := Unit) (1 / 4) (by norm_num) (by norm_num))
        StdSimplex.barycenter () false = 1 / 2 ∧
      (pomdpBayesUpdate
        (binarySymmetricChannelKernel (A := Unit) (1 / 4) (by norm_num) (by norm_num))
        StdSimplex.barycenter () false).weights false = 3 / 4 ∧
      (pomdpBayesUpdate
        (binarySymmetricChannelKernel (A := Unit) (1 / 4) (by norm_num) (by norm_num))
        StdSimplex.barycenter () false).weights true = 1 / 4 := by
  let K : Bool → Unit → PMF (Bool × Bool) :=
    binarySymmetricChannelKernel (1 / 4) (by norm_num) (by norm_num)
  let b : StdSimplex ℝ Bool := StdSimplex.barycenter
  have hb : ∀ s : Bool, b.weights s = 1 / 2 := fun s ↦ by
    simp [b, StdSimplex.weights_barycenter_apply]
  have hu0 : pomdpUnnormBelief K b () false false = 3 / 8 := by
    simp only [pomdpUnnormBelief_apply, Fintype.sum_bool, K,
      toReal_binarySymmetricChannelKernel_apply, hb]
    norm_num
  have hu1 : pomdpUnnormBelief K b () false true = 1 / 8 := by
    simp only [pomdpUnnormBelief_apply, Fintype.sum_bool, K,
      toReal_binarySymmetricChannelKernel_apply, hb]
    norm_num
  have hobs : pomdpObsProb K b () false = 1 / 2 := by
    simp only [pomdpObsProb_apply, Fintype.sum_bool, hu0, hu1]
    norm_num
  have hpos : 0 < pomdpObsProb K b () false := by linarith
  refine ⟨hobs, ?_, ?_⟩
  · rw [pomdpBayesUpdate_weights_of_pos K b () false hpos false, hu0, hobs]
    norm_num
  · rw [pomdpBayesUpdate_weights_of_pos K b () false hpos true, hu1, hobs]
    norm_num

/-- Positive witness on `Bool`: there exist a POMDP kernel, prior belief, action, and observation
whose Bayes update strictly shifts the prior belief. -/
theorem exists_pomdpBayesUpdate_ne_prior_bool :
    ∃ (K : Bool → Unit → PMF (Bool × Bool)) (b : StdSimplex ℝ Bool) (a : Unit) (o : Bool),
      pomdpBayesUpdate K b a o ≠ b := by
  let K : Bool → Unit → PMF (Bool × Bool) :=
    binarySymmetricChannelKernel (1 / 4) (by norm_num) (by norm_num)
  refine ⟨K, StdSimplex.barycenter, (), false, fun heq ↦ ?_⟩
  have hpost := pomdpBayesUpdate_binarySymmetricChannel_barycenter.2.1
  have h0 : (pomdpBayesUpdate K StdSimplex.barycenter () false).weights false =
      (StdSimplex.barycenter (K := ℝ) (M := Bool)).weights false := by
    rw [heq]
  simp only [StdSimplex.weights_barycenter_apply, Fintype.card_bool] at h0
  change (pomdpBayesUpdate K StdSimplex.barycenter () false).weights false = 3 / 4 at hpost
  norm_num [hpost] at h0

/-- Negative witness on `Bool`: the unnormalized posterior $(3/8, 1/8)$ has nonnegative coordinates
failing unit sum and therefore does not lie in the range of weight vectors of
`Convexity.StdSimplex ℝ Bool`. -/
theorem exists_not_mem_range_weights_bool :
    ∃ v : Bool → ℝ, (∀ s : Bool, 0 ≤ v s) ∧
      v ∉ Set.range (fun b : StdSimplex ℝ Bool ↦ (b.weights : Bool → ℝ)) := by
  let K : Bool → Unit → PMF (Bool × Bool) :=
    binarySymmetricChannelKernel (1 / 4) (by norm_num) (by norm_num)
  let v : Bool → ℝ := pomdpUnnormBelief K StdSimplex.barycenter () false
  refine ⟨v, pomdpUnnormBelief_nonneg K StdSimplex.barycenter () false, ?_⟩
  rw [← isProbDist_iff_mem_stdSimplex, isProbDist_iff]
  intro ⟨_, hsum⟩
  have hobs : ∑ s' : Bool, v s' = 1 / 2 := by
    simpa only [v, ← pomdpObsProb_apply] using pomdpBayesUpdate_binarySymmetricChannel_barycenter.1
  linarith

end BoolWitnesses

end PaperLib.ProbabilityTheory
