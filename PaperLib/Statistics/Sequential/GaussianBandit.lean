module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.CompProd
public import PaperLib.InformationTheory.KullbackLeibler.PinskerBretagnolleHuber
public import PaperLib.Statistics.OptimalDesign.Basic

import PaperLib.InformationTheory.Entropy.CompactGroup
import PaperLib.InformationTheory.KullbackLeibler.FreeEnergyVariational
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Probability.Kernel.Composition.Lemmas
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Continuity
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Sequential Gaussian Bandit Interaction Laws, KL Chain Rule, and Minimax Regret

This module formalizes the sequential interaction model for stochastic multi-armed bandits with
homoscedastic Gaussian reward noise $\mathcal{N}(f(x), \sigma^2)$ over a general measurable
action space $X$:

1. **Histories and randomized policies**:
   `ProbabilityTheory.BanditHistory`, `ProbabilityTheory.RandomizedBanditPolicy` (with
   Markov kernel instances, constant policies `const`, deterministic policies `ofDet`, and
   measurable subset embeddings `embedSubset`).
2. **Gaussian reward kernel and sequential interaction laws**:
   `ProbabilityTheory.gaussianRewardKernel`, `ProbabilityTheory.banditSnocEquiv`,
   `ProbabilityTheory.banditStepKernel`, and `ProbabilityTheory.banditInteractionLaw`
   together with prefix marginalization (`banditInteractionLaw_map_init`) and subset
   embedding covariance (`banditInteractionLaw_embedSubset`).
3. **Kullback–Leibler divergence chain rules**:
   `ProbabilityTheory.klDiv_banditInteractionLaw` and
   `ProbabilityTheory.toReal_klDiv_banditInteractionLaw_of_bdd` expressing the KL divergence
   between two bandit interaction laws as the expected cumulative squared mean difference
   divided by $2\sigma^2$, plus joint prior-trajectory laws `ProbabilityTheory.banditJointLaw`
   and their KL chain rules (`klDiv_banditJointLaw_const_left`,
   `toReal_klDiv_banditJointLaw_zero_of_bdd`).
4. **Regret and finite-subset discretization reduction**:
   `ProbabilityTheory.banditPathRegret`, `ProbabilityTheory.banditExpectedRegret`,
   `ProbabilityTheory.banditWorstCaseRegret`, `ProbabilityTheory.banditMinimaxRegret`, and
   `ProbabilityTheory.banditMinimaxRegret_le_subset_add`.
5. **Two-arm Gaussian bandit witnesses**:
   concrete positive and negative witnesses on `Fin 2`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal InformationTheory

namespace ProbabilityTheory

/-! ### 1. Bandit Histories and Randomized Policies -/

section Policies

/-- A sequential bandit interaction history of length `t`, recording pairs `(x_s, y_s)` of
chosen action and observed real reward at each round `s : Fin t`. -/
abbrev BanditHistory (X : Type*) (t : ℕ) : Type _ :=
  Fin t → X × ℝ

/-- A randomized sequential bandit policy over an action space `X`, specified by a sequence of
Markov kernels mapping histories of length `t` to distributions over `X`. -/
structure RandomizedBanditPolicy (X : Type*) [MeasurableSpace X] where
  /-- Action selection kernel at round `t` given past history of length `t`. -/
  actionKernel : (t : ℕ) → Kernel (BanditHistory X t) X
  /-- Each action selection kernel is a Markov kernel. -/
  isMarkovKernel : ∀ t, IsMarkovKernel (actionKernel t)

instance RandomizedBanditPolicy.instIsMarkovKernelActionKernel
    {X : Type*} [MeasurableSpace X] (pol : RandomizedBanditPolicy X) (t : ℕ) :
    IsMarkovKernel (pol.actionKernel t) :=
  pol.isMarkovKernel t

/-- Constant randomized policy selecting `x₀` deterministically at every round. -/
noncomputable def RandomizedBanditPolicy.const {X : Type*} [MeasurableSpace X] (x₀ : X) :
    RandomizedBanditPolicy X where
  actionKernel t := Kernel.const (BanditHistory X t) (Measure.dirac x₀)
  isMarkovKernel _ := inferInstance

/-- Unapplied unfolding of `RandomizedBanditPolicy.const`. -/
lemma RandomizedBanditPolicy.const_def {X : Type*} [MeasurableSpace X] (x₀ : X) :
    RandomizedBanditPolicy.const x₀ =
      ⟨fun t ↦ Kernel.const (BanditHistory X t) (Measure.dirac x₀), fun _ ↦ inferInstance⟩ :=
  rfl

/-- Evaluation of the action kernel of `RandomizedBanditPolicy.const`. -/
@[simp, grind =]
lemma RandomizedBanditPolicy.const_actionKernel {X : Type*} [MeasurableSpace X]
    (x₀ : X) (t : ℕ) :
    (RandomizedBanditPolicy.const x₀).actionKernel t =
      Kernel.const (BanditHistory X t) (Measure.dirac x₀) :=
  rfl

/-- Deterministic measurable bandit policy viewed as a `RandomizedBanditPolicy`. -/
noncomputable def RandomizedBanditPolicy.ofDet {X : Type*} [MeasurableSpace X]
    (pol : (t : ℕ) → BanditHistory X t → X) (hpol : ∀ t, Measurable (pol t)) :
    RandomizedBanditPolicy X where
  actionKernel t := Kernel.deterministic (pol t) (hpol t)
  isMarkovKernel _ := inferInstance

/-- Unapplied unfolding of `RandomizedBanditPolicy.ofDet`. -/
lemma RandomizedBanditPolicy.ofDet_def {X : Type*} [MeasurableSpace X]
    (pol : (t : ℕ) → BanditHistory X t → X) (hpol : ∀ t, Measurable (pol t)) :
    RandomizedBanditPolicy.ofDet pol hpol =
      ⟨fun t ↦ Kernel.deterministic (pol t) (hpol t), fun _ ↦ inferInstance⟩ :=
  rfl

/-- Evaluation of the action kernel of `RandomizedBanditPolicy.ofDet`. -/
@[simp, grind =]
lemma RandomizedBanditPolicy.ofDet_actionKernel {X : Type*} [MeasurableSpace X]
    (pol : (t : ℕ) → BanditHistory X t → X) (hpol : ∀ t, Measurable (pol t)) (t : ℕ) :
    (RandomizedBanditPolicy.ofDet pol hpol).actionKernel t =
      Kernel.deterministic (pol t) (hpol t) :=
  rfl

/-- Restricting a point `x : X` to a subset `A : Set X` with fallback `a₀ : A`. -/
noncomputable def restrictPoint {X : Type*} (A : Set X) (a₀ : A) (x : X) : A :=
  @dite A (x ∈ A) (Classical.propDecidable _) (fun hx ↦ ⟨x, hx⟩) (fun _ ↦ a₀)

lemma restrictPoint_def {X : Type*} (A : Set X) (a₀ : A) :
    restrictPoint A a₀ =
      fun x ↦ @dite A (x ∈ A) (Classical.propDecidable _) (fun hx ↦ ⟨x, hx⟩) (fun _ ↦ a₀) :=
  rfl

@[simp, grind =]
lemma restrictPoint_of_mem {X : Type*} {A : Set X} (a₀ : A) {x : X} (hx : x ∈ A) :
    restrictPoint A a₀ x = ⟨x, hx⟩ := by
  classical
  exact dite_eq_left hx

@[grind =]
lemma restrictPoint_coe {X : Type*} (A : Set X) (a₀ : A) (a : A) :
    restrictPoint A a₀ a.1 = a := by
  simp

lemma measurable_restrictPoint {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) (a₀ : A) :
    Measurable (restrictPoint A a₀) := by
  classical
  have hmem : ∀ x : X, (if x ∈ A then x else a₀.1) ∈ A := fun x ↦ by
    split_ifs with hx
    · exact hx
    · exact a₀.2
  have heq : restrictPoint A a₀ = fun x ↦ ⟨if x ∈ A then x else a₀.1, hmem x⟩ := by
    ext x
    split_ifs with hx <;> simp [restrictPoint, hx]
  rw [heq]
  exact (Measurable.ite hA measurable_id measurable_const).subtype_mk

/-- Restricting a history in `BanditHistory X t` to `BanditHistory A t`. -/
noncomputable def restrictHistory {X : Type*} (A : Set X) (a₀ : A) (t : ℕ)
    (h : BanditHistory X t) : BanditHistory A t :=
  fun s ↦ (restrictPoint A a₀ (h s).1, (h s).2)

lemma restrictHistory_def {X : Type*} (A : Set X) (a₀ : A) (t : ℕ) :
    restrictHistory A a₀ t = fun h s ↦ (restrictPoint A a₀ (h s).1, (h s).2) :=
  rfl

@[simp, grind =]
lemma restrictHistory_apply {X : Type*} (A : Set X) (a₀ : A) (t : ℕ)
    (h : BanditHistory X t) (s : Fin t) :
    restrictHistory A a₀ t h s = (restrictPoint A a₀ (h s).1, (h s).2) :=
  rfl

lemma measurable_restrictHistory {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) (a₀ : A) (t : ℕ) :
    Measurable (restrictHistory A a₀ t) := by
  refine Measurable.of_eval fun s ↦ ?_
  exact ((measurable_restrictPoint hA a₀).comp (measurable_fst.comp (measurable_pi_apply s))).prodMk
    (measurable_snd.comp (measurable_pi_apply s))

/-- Embedding a history in `BanditHistory A t` into `BanditHistory X t`. -/
def liftHistory {X : Type*} (A : Set X) (t : ℕ) (h : BanditHistory A t) : BanditHistory X t :=
  fun s ↦ ((h s).1.1, (h s).2)

lemma liftHistory_def {X : Type*} (A : Set X) (t : ℕ) :
    liftHistory A t = fun h s ↦ ((h s).1.1, (h s).2) :=
  rfl

@[simp, grind =]
lemma liftHistory_apply {X : Type*} (A : Set X) (t : ℕ)
    (h : BanditHistory A t) (s : Fin t) :
    liftHistory A t h s = ((h s).1.1, (h s).2) :=
  rfl

lemma measurable_liftHistory {X : Type*} [MeasurableSpace X] (A : Set X) (t : ℕ) :
    Measurable (liftHistory A t) := by
  refine Measurable.of_eval fun s ↦ ?_
  exact (measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply s))).prodMk
    (measurable_snd.comp (measurable_pi_apply s))

@[simp]
lemma restrictHistory_liftHistory {X : Type*} (A : Set X) (a₀ : A) (t : ℕ)
    (h : BanditHistory A t) :
    restrictHistory A a₀ t (liftHistory A t h) = h := by
  ext s <;> simp

/-- Embedding a randomized policy on a measurable subset `A : Set X` into a policy on `X`. -/
noncomputable def RandomizedBanditPolicy.embedSubset {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) (a₀ : A) (pol : RandomizedBanditPolicy A) :
    RandomizedBanditPolicy X where
  actionKernel t := ((pol.actionKernel t).comap (restrictHistory A a₀ t)
    (measurable_restrictHistory hA a₀ t)).map Subtype.val
  isMarkovKernel _ := Kernel.IsMarkovKernel.map _ measurable_subtype_coe

lemma RandomizedBanditPolicy.embedSubset_def {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) (a₀ : A) (pol : RandomizedBanditPolicy A) :
    pol.embedSubset hA a₀ =
      ⟨fun t ↦ ((pol.actionKernel t).comap (restrictHistory A a₀ t)
        (measurable_restrictHistory hA a₀ t)).map Subtype.val,
        fun _ ↦ Kernel.IsMarkovKernel.map _ measurable_subtype_coe⟩ :=
  rfl

@[simp, grind =]
lemma RandomizedBanditPolicy.embedSubset_actionKernel {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) (a₀ : A) (pol : RandomizedBanditPolicy A) (t : ℕ) :
    (pol.embedSubset hA a₀).actionKernel t =
      ((pol.actionKernel t).comap (restrictHistory A a₀ t)
        (measurable_restrictHistory hA a₀ t)).map Subtype.val :=
  rfl

end Policies

/-! ### 2. Gaussian Reward Kernel and Sequential Interaction Laws -/

section InteractionLaws

/-- Homoscedastic Gaussian reward kernel `x ↦ gaussianReal (f x) σSq`. -/
noncomputable def gaussianRewardKernel {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0) : Kernel X ℝ :=
  Kernel.mk (fun x ↦ gaussianReal (f x) σSq)
    (measurable_gaussianReal.comp (hf.prodMk measurable_const))

lemma gaussianRewardKernel_def {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0) :
    gaussianRewardKernel f hf σSq =
      Kernel.mk (fun x ↦ gaussianReal (f x) σSq)
        (measurable_gaussianReal.comp (hf.prodMk measurable_const)) :=
  rfl

@[simp, grind =]
lemma gaussianRewardKernel_apply {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0) (x : X) :
    gaussianRewardKernel f hf σSq x = gaussianReal (f x) σSq :=
  rfl

instance instIsMarkovKernelGaussianRewardKernel {X : Type*} [MeasurableSpace X]
    (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0) :
    IsMarkovKernel (gaussianRewardKernel f hf σSq) :=
  ⟨fun x ↦ by rw [gaussianRewardKernel_apply]; infer_instance⟩

lemma measurable_snoc_history {X : Type*} [MeasurableSpace X] (t : ℕ) :
    Measurable (fun p : BanditHistory X t × (X × ℝ) ↦
      Fin.snoc (α := fun _ : Fin (t + 1) ↦ X × ℝ) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · intro j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

lemma measurable_init_history {X : Type*} [MeasurableSpace X] (t : ℕ) :
    Measurable (fun h : BanditHistory X (t + 1) ↦
      Fin.init (α := fun _ : Fin (t + 1) ↦ X × ℝ) h) := by
  refine Measurable.of_eval fun j ↦ ?_
  exact measurable_pi_apply j.castSucc

/-- Measurable equivalence appending a round `(x, y)` to a history of length `t`. -/
def banditSnocEquiv (X : Type*) [MeasurableSpace X] (t : ℕ) :
    BanditHistory X t × (X × ℝ) ≃ᵐ BanditHistory X (t + 1) where
  toEquiv :=
    { toFun := fun p ↦ Fin.snoc (α := fun _ : Fin (t + 1) ↦ X × ℝ) p.1 p.2
      invFun := fun h ↦ (Fin.init (α := fun _ : Fin (t + 1) ↦ X × ℝ) h, h (Fin.last t))
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun h ↦ Fin.snoc_init_self h }
  measurable_toFun := measurable_snoc_history t
  measurable_invFun := (measurable_init_history t).prodMk (measurable_pi_apply (Fin.last t))

@[simp, grind =]
lemma banditSnocEquiv_apply {X : Type*} [MeasurableSpace X] (t : ℕ)
    (p : BanditHistory X t × (X × ℝ)) :
    banditSnocEquiv X t p = Fin.snoc (α := fun _ : Fin (t + 1) ↦ X × ℝ) p.1 p.2 :=
  rfl

@[simp, grind =]
lemma banditSnocEquiv_symm_apply {X : Type*} [MeasurableSpace X] (t : ℕ)
    (h : BanditHistory X (t + 1)) :
    (banditSnocEquiv X t).symm h =
      (Fin.init (α := fun _ : Fin (t + 1) ↦ X × ℝ) h, h (Fin.last t)) :=
  rfl

/-- One-step transition kernel on bandit histories at round `t`. -/
noncomputable def banditStepKernel {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0) (t : ℕ) :
    Kernel (BanditHistory X t) (BanditHistory X (t + 1)) :=
  (Kernel.id ×ₖ
    ((pol.actionKernel t) ⊗ₖ
      ((gaussianRewardKernel f hf σSq).comap Prod.snd measurable_snd :
        Kernel (BanditHistory X t × X) ℝ))).map
    (banditSnocEquiv X t)

lemma banditStepKernel_def {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0) (t : ℕ) :
    banditStepKernel pol f hf σSq t =
      (Kernel.id ×ₖ
        ((pol.actionKernel t) ⊗ₖ
          ((gaussianRewardKernel f hf σSq).comap Prod.snd measurable_snd :
            Kernel (BanditHistory X t × X) ℝ))).map
        (banditSnocEquiv X t) :=
  rfl

instance instIsMarkovKernelBanditStepKernel {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0) (t : ℕ) :
    IsMarkovKernel (banditStepKernel pol f hf σSq t) := by
  rw [banditStepKernel_def]
  exact Kernel.IsMarkovKernel.map _ (banditSnocEquiv X t).measurable

/-- Law of the length-`T` bandit interaction history under policy `pol`, mean reward `f`, and
noise variance `σSq`. -/
noncomputable def banditInteractionLaw {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0) :
    (T : ℕ) → Measure (BanditHistory X T)
  | 0 => Measure.dirac Fin.elim0
  | T + 1 =>
    (banditInteractionLaw pol f hf σSq T ⊗ₘ
      (pol.actionKernel T ⊗ₖ
        ((gaussianRewardKernel f hf σSq).comap Prod.snd measurable_snd :
          Kernel (BanditHistory X T × X) ℝ))).map
      (banditSnocEquiv X T)

@[simp]
lemma banditInteractionLaw_zero {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0) :
    banditInteractionLaw pol f hf σSq 0 = Measure.dirac Fin.elim0 :=
  rfl

lemma banditInteractionLaw_succ {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0) (T : ℕ) :
    banditInteractionLaw pol f hf σSq (T + 1) =
      (banditInteractionLaw pol f hf σSq T ⊗ₘ
        (pol.actionKernel T ⊗ₖ
          ((gaussianRewardKernel f hf σSq).comap Prod.snd measurable_snd :
            Kernel (BanditHistory X T × X) ℝ))).map
        (banditSnocEquiv X T) :=
  rfl

instance instIsProbabilityMeasureBanditInteractionLaw {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0) (T : ℕ) :
    IsProbabilityMeasure (banditInteractionLaw pol f hf σSq T) := by
  induction T with
  | zero => rw [banditInteractionLaw_zero]; infer_instance
  | succ T ih =>
    rw [banditInteractionLaw_succ]
    refine ⟨?_⟩
    rw [Measure.map_apply (banditSnocEquiv X T).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- Marginalizing the final round of `banditInteractionLaw pol f hf σSq (T + 1)` recovers
`banditInteractionLaw pol f hf σSq T`. -/
theorem banditInteractionLaw_map_init {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0) (T : ℕ) :
    (banditInteractionLaw pol f hf σSq (T + 1)).map (fun h (i : Fin T) ↦ h i.castSucc) =
      banditInteractionLaw pol f hf σSq T := by
  have hinit : Measurable (fun h : BanditHistory X (T + 1) ↦ fun i : Fin T ↦ h i.castSucc) :=
    measurable_init_history T
  rw [banditInteractionLaw_succ, Measure.map_map hinit (banditSnocEquiv X T).measurable]
  have hcomp : (fun h : BanditHistory X (T + 1) ↦ fun i : Fin T ↦ h i.castSucc) ∘
      (banditSnocEquiv X T) = Prod.fst := by
    funext p i
    simp
  rw [hcomp, ← Measure.fst, Measure.fst_compProd]

end InteractionLaws

/-! ### 3. Kullback–Leibler Divergence Chain Rules and Change-of-Measure -/

section KLChainRules

open InformationTheory

private lemma liftHistory_comp_banditSnocEquiv {X : Type*} [MeasurableSpace X]
    (A : Set X) (T : ℕ) (h : BanditHistory A T) (a : A) (y : ℝ) :
    liftHistory A (T + 1) (banditSnocEquiv A T (h, (a, y))) =
      banditSnocEquiv X T (liftHistory A T h, (a.1, y)) := by
  ext s <;> refine Fin.lastCases ?_ (fun j ↦ ?_) s <;> simp

private lemma sectR_comap_snd {α β γ : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    [mγ : MeasurableSpace γ] (κ : Kernel β γ) (a : α) :
    (@Kernel.comap β γ mβ mγ (α × β) (@Prod.instMeasurableSpace α β mα mβ)
      κ Prod.snd (@measurable_snd α β mα mβ)).sectR a = κ := by
  ext b s hs; simp [Kernel.sectR_apply, Kernel.comap_apply]

/-- Pushing forward the interaction law of a subset-embedded policy `pol.embedSubset hA a₀`
along `liftHistory A T` recovers the interaction law of `pol` restricted to `A`. -/
theorem banditInteractionLaw_embedSubset {X : Type*} [MeasurableSpace X] {A : Set X}
    (hA : MeasurableSet A) (a₀ : A) (pol : RandomizedBanditPolicy A) (f : X → ℝ)
    (hf : Measurable f) (σSq : ℝ≥0) (T : ℕ) :
    banditInteractionLaw (pol.embedSubset hA a₀) f hf σSq T =
      (banditInteractionLaw pol (f ∘ Subtype.val) (hf.comp measurable_subtype_coe) σSq T).map
        (liftHistory A T) := by
  induction T with
  | zero =>
    rw [banditInteractionLaw_zero, banditInteractionLaw_zero,
      Measure.map_dirac' (measurable_liftHistory A 0)]
    congr 1; funext s; exact s.elim0
  | succ T ih =>
    let μX := banditInteractionLaw (pol.embedSubset hA a₀) f hf σSq T
    let μA := banditInteractionLaw pol (f ∘ Subtype.val) (hf.comp measurable_subtype_coe) σSq T
    let γX : Kernel (BanditHistory X T × X) ℝ :=
      (gaussianRewardKernel f hf σSq).comap Prod.snd measurable_snd
    let γA : Kernel (BanditHistory A T × A) ℝ :=
      (gaussianRewardKernel (f ∘ Subtype.val) (hf.comp measurable_subtype_coe) σSq).comap
        Prod.snd measurable_snd
    have hmap_pair : Measurable (Prod.map (liftHistory A T)
        (Prod.map (Subtype.val : A → X) (id : ℝ → ℝ))) :=
      (measurable_liftHistory A T).prodMap (measurable_subtype_coe.prodMap measurable_id)
    have hmap_prod :
        μX ⊗ₘ ((pol.embedSubset hA a₀).actionKernel T ⊗ₖ γX) =
          (μA ⊗ₘ (pol.actionKernel T ⊗ₖ γA)).map
            (Prod.map (liftHistory A T) (Prod.map Subtype.val id)) := by
      ext s hs
      rw [Measure.map_apply hmap_pair hs, Measure.compProd_apply (hs.preimage hmap_pair),
        Measure.compProd_apply hs]
      change ∫⁻ hX, ((pol.embedSubset hA a₀).actionKernel T ⊗ₖ γX) hX (Prod.mk hX ⁻¹' s) ∂μX = _
      rw [show μX = μA.map (liftHistory A T) from ih,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (measurable_liftHistory A T)]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun hA_hist ↦ ?_)
      dsimp only
      rw [Kernel.compProd_apply_eq_compProd_sectR, Kernel.compProd_apply_eq_compProd_sectR]
      have hact : (pol.embedSubset hA a₀).actionKernel T (liftHistory A T hA_hist) =
          (pol.actionKernel T hA_hist).map Subtype.val := by
        rw [RandomizedBanditPolicy.embedSubset_actionKernel, Kernel.map_apply _
          measurable_subtype_coe, Kernel.comap_apply, restrictHistory_liftHistory]
      have hcomap_rew :
          (gaussianRewardKernel f hf σSq).comap (Subtype.val : A → X) measurable_subtype_coe =
            gaussianRewardKernel (f ∘ (Subtype.val : A → X))
              (hf.comp measurable_subtype_coe) σSq := by
        ext a t ht; simp [Kernel.comap_apply]
      rw [hact, sectR_comap_snd (gaussianRewardKernel f hf σSq),
        sectR_comap_snd _ hA_hist, ← hcomap_rew,
        ← Measure.map_prodMap_compProd_comap (pol.actionKernel T hA_hist)
          (gaussianRewardKernel f hf σSq) measurable_subtype_coe,
        Measure.map_apply (measurable_subtype_coe.prodMap measurable_id)
          (measurable_prodMk_left hs)]
      rfl
    have hcomp_snoc :
        liftHistory A (T + 1) ∘ banditSnocEquiv A T =
          banditSnocEquiv X T ∘ Prod.map (liftHistory A T) (Prod.map Subtype.val id) := by
      funext ⟨h, a, y⟩; exact liftHistory_comp_banditSnocEquiv A T h a y
    rw [banditInteractionLaw_succ, banditInteractionLaw_succ]
    change (μX ⊗ₘ ((pol.embedSubset hA a₀).actionKernel T ⊗ₖ γX)).map (banditSnocEquiv X T) =
      ((μA ⊗ₘ (pol.actionKernel T ⊗ₖ γA)).map (banditSnocEquiv A T)).map (liftHistory A (T + 1))
    rw [Measure.map_map (measurable_liftHistory A (T + 1)) (banditSnocEquiv A T).measurable,
      hcomp_snoc, ← Measure.map_map (banditSnocEquiv X T).measurable hmap_pair, ← hmap_prod]

private lemma klDiv_banditInteractionLaw_succ {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f₁ f₂ : X → ℝ)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (σSq : ℝ≥0) (T : ℕ) :
    klDiv (banditInteractionLaw pol f₁ hf₁ σSq (T + 1))
        (banditInteractionLaw pol f₂ hf₂ σSq (T + 1)) =
      klDiv (banditInteractionLaw pol f₁ hf₁ σSq T)
          (banditInteractionLaw pol f₂ hf₂ σSq T) +
        ∫⁻ p : BanditHistory X T × X,
          klDiv (gaussianReal (f₁ p.2) σSq) (gaussianReal (f₂ p.2) σSq)
            ∂(banditInteractionLaw pol f₁ hf₁ σSq T ⊗ₘ pol.actionKernel T) := by
  let μ₁ := banditInteractionLaw pol f₁ hf₁ σSq T
  let μ₂ := banditInteractionLaw pol f₂ hf₂ σSq T
  let γ₁ : Kernel (BanditHistory X T × X) ℝ :=
    (gaussianRewardKernel f₁ hf₁ σSq).comap Prod.snd measurable_snd
  let γ₂ : Kernel (BanditHistory X T × X) ℝ :=
    (gaussianRewardKernel f₂ hf₂ σSq).comap Prod.snd measurable_snd
  rw [banditInteractionLaw_succ, banditInteractionLaw_succ,
    klDiv_map_measurableEquiv _ _ (banditSnocEquiv X T),
    ← Measure.compProd_assoc' (μ := μ₁) (κ := pol.actionKernel T) (η := γ₁),
    ← Measure.compProd_assoc' (μ := μ₂) (κ := pol.actionKernel T) (η := γ₂),
    klDiv_map_measurableEquiv _ _ MeasurableEquiv.prodAssoc,
    klDiv_compProd_eq_add, klDiv_compProd_left, TauCeti.klDiv_compProd_right]
  congr 1

/-- **KL divergence chain rule for sequential Gaussian bandit interaction laws**: for nonzero
variance `σSq`, the relative entropy between two interaction laws equals the expected cumulative
squared mean difference divided by `2 * σSq`. -/
theorem klDiv_banditInteractionLaw {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f₁ f₂ : X → ℝ)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) {σSq : ℝ≥0} (hσ : σSq ≠ 0) (T : ℕ) :
    klDiv (banditInteractionLaw pol f₁ hf₁ σSq T) (banditInteractionLaw pol f₂ hf₂ σSq T) =
      ∑ t : Fin T, ∫⁻ h, ENNReal.ofReal ((f₁ (h t).1 - f₂ (h t).1) ^ 2 / (2 * (σSq : ℝ)))
        ∂(banditInteractionLaw pol f₁ hf₁ σSq T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [klDiv_banditInteractionLaw_succ, ih, Fin.sum_univ_castSucc]
    have hinit : ∀ t : Fin T,
        ∫⁻ h, ENNReal.ofReal ((f₁ (h t).1 - f₂ (h t).1) ^ 2 / (2 * (σSq : ℝ)))
            ∂(banditInteractionLaw pol f₁ hf₁ σSq T) =
          ∫⁻ h, ENNReal.ofReal ((f₁ (h t.castSucc).1 - f₂ (h t.castSucc).1) ^ 2 /
              (2 * (σSq : ℝ))) ∂(banditInteractionLaw pol f₁ hf₁ σSq (T + 1)) := fun t ↦ by
      have hm_t : Measurable (fun h : BanditHistory X T ↦
          ENNReal.ofReal ((f₁ (h t).1 - f₂ (h t).1) ^ 2 / (2 * (σSq : ℝ)))) :=
        ENNReal.measurable_ofReal.comp
          ((((hf₁.comp (measurable_fst.comp (measurable_pi_apply t))).sub
            (hf₂.comp (measurable_fst.comp (measurable_pi_apply t)))).pow_const 2).div_const _)
      have hinit_m :
          Measurable (fun h : BanditHistory X (T + 1) ↦ fun i : Fin T ↦ h i.castSucc) :=
        measurable_init_history T
      rw [← banditInteractionLaw_map_init pol f₁ hf₁ σSq T, lintegral_map hm_t hinit_m]
    have hlast :
        ∫⁻ p : BanditHistory X T × X,
            klDiv (gaussianReal (f₁ p.2) σSq) (gaussianReal (f₂ p.2) σSq)
              ∂(banditInteractionLaw pol f₁ hf₁ σSq T ⊗ₘ pol.actionKernel T) =
          ∫⁻ h, ENNReal.ofReal
              ((f₁ (h (Fin.last T)).1 - f₂ (h (Fin.last T)).1) ^ 2 / (2 * (σSq : ℝ)))
            ∂(banditInteractionLaw pol f₁ hf₁ σSq (T + 1)) := by
      simp_rw [fun p : BanditHistory X T × X ↦ klDiv_gaussianReal_same_var (f₁ p.2) (f₂ p.2) hσ]
      let γ₁ : Kernel (BanditHistory X T × X) ℝ :=
        (gaussianRewardKernel f₁ hf₁ σSq).comap Prod.snd measurable_snd
      let g : BanditHistory X (T + 1) → ℝ≥0∞ := fun h ↦
        ENNReal.ofReal ((f₁ (h (Fin.last T)).1 - f₂ (h (Fin.last T)).1) ^ 2 / (2 * (σSq : ℝ)))
      have hg : Measurable g := ENNReal.measurable_ofReal.comp
        ((((hf₁.comp (measurable_fst.comp (measurable_pi_apply (Fin.last T)))).sub
          (hf₂.comp (measurable_fst.comp (measurable_pi_apply (Fin.last T))))).pow_const
            2).div_const _)
      have hm_comp := (banditSnocEquiv X T).measurable.comp MeasurableEquiv.prodAssoc.measurable
      have hg_assoc : Measurable (fun a : (BanditHistory X T × X) × ℝ ↦
          g (banditSnocEquiv X T (MeasurableEquiv.prodAssoc a))) := hg.comp hm_comp
      rw [banditInteractionLaw_succ, ← Measure.compProd_assoc'
          (μ := banditInteractionLaw pol f₁ hf₁ σSq T) (κ := pol.actionKernel T) (η := γ₁),
        Measure.map_map (banditSnocEquiv X T).measurable MeasurableEquiv.prodAssoc.measurable,
        lintegral_map hg hm_comp]
      dsimp only [Function.comp_apply]
      rw [Measure.lintegral_compProd hg_assoc]
      refine lintegral_congr fun p ↦ ?_
      have hconst_b (b : ℝ) : g (banditSnocEquiv X T (MeasurableEquiv.prodAssoc (p, b))) =
          ENNReal.ofReal ((f₁ p.2 - f₂ p.2) ^ 2 / (2 * (σSq : ℝ))) := by
        dsimp [g]
        rw [show (MeasurableEquiv.prodAssoc (p, b)).1 = p.1 from rfl,
          show (MeasurableEquiv.prodAssoc (p, b)).2 = (p.2, b) from rfl, Fin.snoc_last]
      simp_rw [hconst_b]; simp [γ₁, Kernel.comap_apply]
    simp_rw [hinit]; rw [hlast]

private lemma lintegral_ofReal_sq_div_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g : Ω → ℝ) {M : ℝ} (hg : ∀ ω, |g ω| ≤ M) (σSq : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal ((g ω) ^ 2 / (2 * (σSq : ℝ))) ∂μ ≤
      ENNReal.ofReal (M ^ 2 / (2 * (σSq : ℝ))) := by
  calc ∫⁻ ω, ENNReal.ofReal ((g ω) ^ 2 / (2 * (σSq : ℝ))) ∂μ
      ≤ ∫⁻ _ω, ENNReal.ofReal (M ^ 2 / (2 * (σSq : ℝ))) ∂μ := by
        refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right ?_ (by positivity))
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg ω) 2
    _ = ENNReal.ofReal (M ^ 2 / (2 * (σSq : ℝ))) := by simp

/-- When `σSq ≠ 0` and `f₁ - f₂` is uniformly bounded, the KL divergence between the corresponding
bandit interaction laws is finite. -/
theorem klDiv_banditInteractionLaw_ne_top_of_bdd {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f₁ f₂ : X → ℝ)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) {σSq : ℝ≥0} (hσ : σSq ≠ 0)
    (hbdd : ∃ M : ℝ, ∀ x, |f₁ x - f₂ x| ≤ M) (T : ℕ) :
    klDiv (banditInteractionLaw pol f₁ hf₁ σSq T) (banditInteractionLaw pol f₂ hf₂ σSq T) ≠ ∞ := by
  rw [klDiv_banditInteractionLaw pol f₁ f₂ hf₁ hf₂ hσ T]
  obtain ⟨M, hM⟩ := hbdd
  exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top)
    (Finset.sum_le_sum fun t _ ↦ lintegral_ofReal_sq_div_le
      (banditInteractionLaw pol f₁ hf₁ σSq T) (fun h ↦ f₁ (h t).1 - f₂ (h t).1)
      (fun h ↦ hM (h t).1) σSq)

/-- Real-valued KL chain rule for bandit interaction laws under nonzero noise variance `σSq` and a
uniform bound on `|f₁ - f₂|`. -/
theorem toReal_klDiv_banditInteractionLaw_of_bdd {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f₁ f₂ : X → ℝ)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) {σSq : ℝ≥0} (hσ : σSq ≠ 0)
    (hbdd : ∃ M : ℝ, ∀ x, |f₁ x - f₂ x| ≤ M) (T : ℕ) :
    (klDiv (banditInteractionLaw pol f₁ hf₁ σSq T)
        (banditInteractionLaw pol f₂ hf₂ σSq T)).toReal =
      ∑ t : Fin T, ∫ h, (f₁ (h t).1 - f₂ (h t).1) ^ 2 / (2 * (σSq : ℝ))
        ∂(banditInteractionLaw pol f₁ hf₁ σSq T) := by
  obtain ⟨M, hM⟩ := hbdd
  rw [klDiv_banditInteractionLaw pol f₁ f₂ hf₁ hf₂ hσ T, ENNReal.toReal_sum fun t _ ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_ofReal_sq_div_le
      (banditInteractionLaw pol f₁ hf₁ σSq T) (fun h ↦ f₁ (h t).1 - f₂ (h t).1)
      (fun h ↦ hM (h t).1) σSq)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hm : Measurable (fun h : BanditHistory X T ↦
      (f₁ (h t).1 - f₂ (h t).1) ^ 2 / (2 * (σSq : ℝ))) :=
    (((hf₁.comp (measurable_fst.comp (measurable_pi_apply t))).sub
      (hf₂.comp (measurable_fst.comp (measurable_pi_apply t)))).pow_const 2).div_const _
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (by positivity))
    hm.aestronglyMeasurable]

/-- Markov kernel mapping a parameter `θ : Θ` to the length-`T` bandit interaction law under
mean reward `f θ`. -/
noncomputable def banditInteractionKernel {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f : Θ → X → ℝ) (hf : Measurable (Function.uncurry f))
    (σSq : ℝ≥0) : (T : ℕ) → Kernel Θ (BanditHistory X T)
  | 0 => Kernel.const Θ (Measure.dirac Fin.elim0)
  | T + 1 =>
    ((banditInteractionKernel pol f hf σSq T) ⊗ₖ
      (((pol.actionKernel T).comap Prod.snd measurable_snd) ⊗ₖ
        ((gaussianRewardKernel (Function.uncurry f) hf σSq).comap
          (fun p : (Θ × BanditHistory X T) × X ↦ (p.1.1, p.2))
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).map
      (banditSnocEquiv X T)

private lemma banditInteractionKernel_zero {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f : Θ → X → ℝ) (hf : Measurable (Function.uncurry f))
    (σSq : ℝ≥0) :
    banditInteractionKernel pol f hf σSq 0 = Kernel.const Θ (Measure.dirac Fin.elim0) := rfl

private lemma banditInteractionKernel_succ {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f : Θ → X → ℝ) (hf : Measurable (Function.uncurry f))
    (σSq : ℝ≥0) (T : ℕ) :
    banditInteractionKernel pol f hf σSq (T + 1) =
      ((banditInteractionKernel pol f hf σSq T) ⊗ₖ
        (((pol.actionKernel T).comap Prod.snd measurable_snd) ⊗ₖ
          ((gaussianRewardKernel (Function.uncurry f) hf σSq).comap
            (fun p : (Θ × BanditHistory X T) × X ↦ (p.1.1, p.2))
            ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).map
        (banditSnocEquiv X T) := rfl

instance instIsMarkovKernelBanditInteractionKernel {Θ X : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] (pol : RandomizedBanditPolicy X) (f : Θ → X → ℝ)
    (hf : Measurable (Function.uncurry f)) (σSq : ℝ≥0) (T : ℕ) :
    IsMarkovKernel (banditInteractionKernel pol f hf σSq T) := by
  induction T with
  | zero => rw [banditInteractionKernel_zero]; infer_instance
  | succ T ih => exact Kernel.IsMarkovKernel.map _ (banditSnocEquiv X T).measurable

@[simp, grind =]
lemma banditInteractionKernel_apply {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f : Θ → X → ℝ) (hf : Measurable (Function.uncurry f))
    (σSq : ℝ≥0) (T : ℕ) (θ : Θ) :
    banditInteractionKernel pol f hf σSq T θ =
      banditInteractionLaw pol (f θ) (hf.comp measurable_prodMk_left) σSq T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have hfθ : Measurable (f θ) := hf.comp measurable_prodMk_left
    change banditInteractionKernel pol f hf σSq (T + 1) θ =
      banditInteractionLaw pol (f θ) hfθ σSq (T + 1)
    rw [banditInteractionKernel_succ, Kernel.map_apply _ (banditSnocEquiv X T).measurable,
      Kernel.compProd_apply_eq_compProd_sectR, ih, banditInteractionLaw_succ]
    congr 2; ext h s hs
    rw [Kernel.sectR_apply, Kernel.compProd_apply_eq_compProd_sectR,
      Kernel.compProd_apply_eq_compProd_sectR, sectR_comap_snd]
    congr 1

/-- Joint law of parameter `θ ~ prior` and bandit interaction history `h ~ banditInteractionLaw`
on `Θ × BanditHistory X T`. -/
noncomputable def banditJointLaw {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (prior : Measure Θ) (pol : RandomizedBanditPolicy X) (f : Θ → X → ℝ)
    (hf : Measurable (Function.uncurry f)) (σSq : ℝ≥0) (T : ℕ) :
    Measure (Θ × BanditHistory X T) :=
  prior ⊗ₘ banditInteractionKernel pol f hf σSq T

lemma banditJointLaw_def {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (prior : Measure Θ) (pol : RandomizedBanditPolicy X) (f : Θ → X → ℝ)
    (hf : Measurable (Function.uncurry f)) (σSq : ℝ≥0) (T : ℕ) :
    banditJointLaw prior pol f hf σSq T = prior ⊗ₘ banditInteractionKernel pol f hf σSq T := rfl

private instance instIsFiniteMeasureBanditJointLaw {Θ X : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] (prior : Measure Θ) [IsFiniteMeasure prior]
    (pol : RandomizedBanditPolicy X) (f : Θ → X → ℝ) (hf : Measurable (Function.uncurry f))
    (σSq : ℝ≥0) (T : ℕ) : IsFiniteMeasure (banditJointLaw prior pol f hf σSq T) := by
  rw [banditJointLaw_def]; infer_instance

instance instIsProbabilityMeasureBanditJointLaw {Θ X : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] (prior : Measure Θ) [IsProbabilityMeasure prior]
    (pol : RandomizedBanditPolicy X) (f : Θ → X → ℝ) (hf : Measurable (Function.uncurry f))
    (σSq : ℝ≥0) (T : ℕ) : IsProbabilityMeasure (banditJointLaw prior pol f hf σSq T) := by
  rw [banditJointLaw_def]; infer_instance

private def banditJointSnocEquiv (Θ X : Type*) [MeasurableSpace Θ] [MeasurableSpace X] (T : ℕ) :
    ((Θ × BanditHistory X T) × X) × ℝ ≃ᵐ Θ × BanditHistory X (T + 1) :=
  (MeasurableEquiv.prodAssoc).trans
    ((MeasurableEquiv.prodAssoc).trans ((MeasurableEquiv.refl Θ).prodCongr (banditSnocEquiv X T)))

private lemma banditJointLaw_succ_eq_map {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (prior : Measure Θ) [SFinite prior] (pol : RandomizedBanditPolicy X) (f : Θ → X → ℝ)
    (hf : Measurable (Function.uncurry f)) (σSq : ℝ≥0) (T : ℕ) :
    banditJointLaw prior pol f hf σSq (T + 1) =
      (((banditJointLaw prior pol f hf σSq T ⊗ₘ
          ((pol.actionKernel T).comap Prod.snd measurable_snd)) ⊗ₘ
        ((gaussianRewardKernel (Function.uncurry f) hf σSq).comap
          (fun p : (Θ × BanditHistory X T) × X ↦ (p.1.1, p.2))
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).map
        (banditJointSnocEquiv Θ X T) := by
  let γ : Kernel ((Θ × BanditHistory X T) × X) ℝ :=
    (gaussianRewardKernel (Function.uncurry f) hf σSq).comap
      (fun p : (Θ × BanditHistory X T) × X ↦ (p.1.1, p.2))
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  rw [banditJointLaw_def, banditInteractionKernel_succ,
    Measure.compProd_map (banditSnocEquiv X T).measurable,
    ← Measure.compProd_assoc' (μ := prior) (κ := banditInteractionKernel pol f hf σSq T)
      (η := ((pol.actionKernel T).comap Prod.snd measurable_snd) ⊗ₖ γ),
    show Prod.map (id : Θ → Θ) (banditSnocEquiv X T) =
      ⇑((MeasurableEquiv.refl Θ).prodCongr (banditSnocEquiv X T)) from rfl,
    Measure.map_map ((MeasurableEquiv.refl Θ).prodCongr (banditSnocEquiv X T)).measurable
      MeasurableEquiv.prodAssoc.measurable, ← banditJointLaw_def,
    ← Measure.compProd_assoc' (μ := banditJointLaw prior pol f hf σSq T)
      (κ := (pol.actionKernel T).comap Prod.snd measurable_snd) (η := γ),
    Measure.map_map
      (((MeasurableEquiv.refl Θ).prodCongr (banditSnocEquiv X T)).measurable.comp
        MeasurableEquiv.prodAssoc.measurable) MeasurableEquiv.prodAssoc.measurable]
  rfl

private lemma prod_banditInteractionLaw_succ_eq_map {Θ X : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] (prior : Measure Θ) [SFinite prior] (pol : RandomizedBanditPolicy X)
    (f₀ : X → ℝ) (hf₀ : Measurable f₀) (σSq : ℝ≥0) (T : ℕ) :
    prior.prod (banditInteractionLaw pol f₀ hf₀ σSq (T + 1)) =
      (((prior.prod (banditInteractionLaw pol f₀ hf₀ σSq T) ⊗ₘ
          ((pol.actionKernel T).comap Prod.snd measurable_snd)) ⊗ₘ
        ((gaussianRewardKernel f₀ hf₀ σSq).comap
          (Prod.snd : (Θ × BanditHistory X T) × X → X) measurable_snd))).map
        (banditJointSnocEquiv Θ X T) := by
  let fconst : Θ → X → ℝ := fun _ x ↦ f₀ x
  have hfconst : Measurable (Function.uncurry fconst) := hf₀.comp measurable_snd
  have hconst (k : ℕ) : banditInteractionKernel pol fconst hfconst σSq k =
      Kernel.const Θ (banditInteractionLaw pol f₀ hf₀ σSq k) := by
    ext θ s hs; rw [banditInteractionKernel_apply, Kernel.const_apply]
  let γc : Kernel ((Θ × BanditHistory X T) × X) ℝ :=
    (gaussianRewardKernel (Function.uncurry fconst) hfconst σSq).comap
      (fun p : (Θ × BanditHistory X T) × X ↦ (p.1.1, p.2))
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let γ₀ : Kernel ((Θ × BanditHistory X T) × X) ℝ :=
    (gaussianRewardKernel f₀ hf₀ σSq).comap Prod.snd measurable_snd
  have hrew : γc = γ₀ := by ext p s hs; simp [γc, γ₀, Kernel.comap_apply, fconst]
  rw [← Measure.compProd_const, ← hconst (T + 1), ← banditJointLaw_def,
    banditJointLaw_succ_eq_map prior pol fconst hfconst σSq T,
    show banditJointLaw prior pol fconst hfconst σSq T =
      prior.prod (banditInteractionLaw pol f₀ hf₀ σSq T) by
        rw [banditJointLaw_def, hconst T, Measure.compProd_const]]
  change (((prior.prod (banditInteractionLaw pol f₀ hf₀ σSq T) ⊗ₘ
      ((pol.actionKernel T).comap Prod.snd measurable_snd)) ⊗ₘ γc)).map
    (banditJointSnocEquiv Θ X T) = _
  rw [hrew]

private lemma measurable_klDiv_banditInteractionLaw {Θ X : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] (pol : RandomizedBanditPolicy X) (f : Θ → X → ℝ)
    (hf : Measurable (Function.uncurry f)) (f₀ : X → ℝ) (hf₀ : Measurable f₀)
    (σSq : ℝ≥0) (T : ℕ) :
    Measurable (fun θ : Θ ↦
      klDiv (banditInteractionLaw pol (f θ) (hf.comp measurable_prodMk_left) σSq T)
        (banditInteractionLaw pol f₀ hf₀ σSq T)) := by
  induction T with
  | zero =>
    have hzero : (fun θ : Θ ↦
        klDiv (banditInteractionLaw pol (f θ) (hf.comp measurable_prodMk_left) σSq 0)
          (banditInteractionLaw pol f₀ hf₀ σSq 0)) = fun _ ↦ 0 := by
      ext θ; change klDiv (Measure.dirac Fin.elim0) (Measure.dirac Fin.elim0) = 0
      exact klDiv_self _
    rw [hzero]; exact measurable_const
  | succ T ih =>
    have heq : (fun θ : Θ ↦
        klDiv (banditInteractionLaw pol (f θ) (hf.comp measurable_prodMk_left) σSq (T + 1))
          (banditInteractionLaw pol f₀ hf₀ σSq (T + 1))) = fun θ ↦
          klDiv (banditInteractionLaw pol (f θ) (hf.comp measurable_prodMk_left) σSq T)
            (banditInteractionLaw pol f₀ hf₀ σSq T) +
          ∫⁻ hx : BanditHistory X T × X,
            klDiv (gaussianReal (f θ hx.2) σSq) (gaussianReal (f₀ hx.2) σSq)
              ∂((banditInteractionKernel pol f hf σSq T ⊗ₖ
                ((pol.actionKernel T).comap Prod.snd measurable_snd)) θ) := by
      ext θ
      have hfθ : Measurable (f θ) := hf.comp measurable_prodMk_left
      change klDiv (banditInteractionLaw pol (f θ) hfθ σSq (T + 1))
          (banditInteractionLaw pol f₀ hf₀ σSq (T + 1)) =
        klDiv (banditInteractionLaw pol (f θ) hfθ σSq T)
            (banditInteractionLaw pol f₀ hf₀ σSq T) + _
      rw [klDiv_banditInteractionLaw_succ]
      congr 1; rw [Kernel.compProd_apply_eq_compProd_sectR, banditInteractionKernel_apply]; congr 1
    rw [heq]
    let κ1 : Kernel (Θ × (BanditHistory X T × X)) ℝ :=
      (gaussianRewardKernel (Function.uncurry f) hf σSq).comap
        (fun p : Θ × (BanditHistory X T × X) ↦ (p.1, p.2.2))
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    let κ2 : Kernel (Θ × (BanditHistory X T × X)) ℝ :=
      (gaussianRewardKernel f₀ hf₀ σSq).comap
        (fun p : Θ × (BanditHistory X T × X) ↦ p.2.2) (measurable_snd.comp measurable_snd)
    exact ih.add (Kernel.measurable_klDiv κ1 κ2).lintegral_kernel_prod_right

/-- **Joint-law KL chain rule**: the KL divergence between the joint parameter-history law
`banditJointLaw prior pol f hf σSq T` and the product baseline
`prior.prod (banditInteractionLaw ...)` equals the `prior`-average of the conditional
interaction-law KL divergences. -/
theorem klDiv_banditJointLaw_const_left {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    (prior : Measure Θ) [IsFiniteMeasure prior] (pol : RandomizedBanditPolicy X) (f : Θ → X → ℝ)
    (hf : Measurable (Function.uncurry f)) (f₀ : X → ℝ) (hf₀ : Measurable f₀)
    (σSq : ℝ≥0) (T : ℕ) :
    klDiv (banditJointLaw prior pol f hf σSq T)
        (prior.prod (banditInteractionLaw pol f₀ hf₀ σSq T)) =
      ∫⁻ θ, klDiv (banditInteractionLaw pol (f θ) (hf.comp measurable_prodMk_left) σSq T)
        (banditInteractionLaw pol f₀ hf₀ σSq T) ∂prior := by
  induction T with
  | zero =>
    have h0 : banditJointLaw prior pol f hf σSq 0 =
        prior.prod (banditInteractionLaw pol f₀ hf₀ σSq 0) := by
      rw [banditJointLaw_def, banditInteractionKernel_zero, Measure.compProd_const,
        banditInteractionLaw_zero]
    have hzero : ∀ θ : Θ,
        klDiv (banditInteractionLaw pol (f θ) (hf.comp measurable_prodMk_left) σSq 0)
          (banditInteractionLaw pol f₀ hf₀ σSq 0) = 0 := fun θ ↦ by
      change klDiv (Measure.dirac Fin.elim0) (Measure.dirac Fin.elim0) = 0; exact klDiv_self _
    rw [h0, klDiv_self]; simp_rw [hzero]; simp
  | succ T ih =>
    let γ : Kernel ((Θ × BanditHistory X T) × X) ℝ :=
      (gaussianRewardKernel (Function.uncurry f) hf σSq).comap
        (fun p : (Θ × BanditHistory X T) × X ↦ (p.1.1, p.2))
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    let γ₀ : Kernel ((Θ × BanditHistory X T) × X) ℝ :=
      (gaussianRewardKernel f₀ hf₀ σSq).comap Prod.snd measurable_snd
    rw [banditJointLaw_succ_eq_map, prod_banditInteractionLaw_succ_eq_map,
      klDiv_map_measurableEquiv _ _ (banditJointSnocEquiv Θ X T),
      klDiv_compProd_eq_add, klDiv_compProd_left, ih, TauCeti.klDiv_compProd_right]
    let κ_step : Kernel Θ (BanditHistory X T × X) :=
      banditInteractionKernel pol f hf σSq T ⊗ₖ ((pol.actionKernel T).comap Prod.snd measurable_snd)
    have hstep_eq : banditJointLaw prior pol f hf σSq T ⊗ₘ
        ((pol.actionKernel T).comap Prod.snd measurable_snd) =
        (prior ⊗ₘ κ_step).map MeasurableEquiv.prodAssoc.symm := by
      rw [banditJointLaw_def, Measure.compProd_assoc]
    let κ1 : Kernel (Θ × (BanditHistory X T × X)) ℝ :=
      (gaussianRewardKernel (Function.uncurry f) hf σSq).comap
        (fun p : Θ × (BanditHistory X T × X) ↦ (p.1, p.2.2))
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    let κ2 : Kernel (Θ × (BanditHistory X T × X)) ℝ :=
      (gaussianRewardKernel f₀ hf₀ σSq).comap
        (fun p : Θ × (BanditHistory X T × X) ↦ p.2.2) (measurable_snd.comp measurable_snd)
    let g_kl : Θ × (BanditHistory X T × X) → ℝ≥0∞ :=
      fun p ↦ klDiv (gaussianReal (f p.1 p.2.2) σSq) (gaussianReal (f₀ p.2.2) σSq)
    have hg_kl : Measurable g_kl := Kernel.measurable_klDiv κ1 κ2
    have hγ_eq : ∀ p : (Θ × BanditHistory X T) × X,
        klDiv (γ p) (γ₀ p) = (g_kl ∘ MeasurableEquiv.prodAssoc) p := fun _ ↦ rfl
    have hsecond :
        ∫⁻ p, klDiv (γ p) (γ₀ p)
            ∂(banditJointLaw prior pol f hf σSq T ⊗ₘ
              ((pol.actionKernel T).comap Prod.snd measurable_snd)) =
          ∫⁻ θ, ∫⁻ hx, klDiv (gaussianReal (f θ hx.2) σSq) (gaussianReal (f₀ hx.2) σSq)
            ∂(banditInteractionKernel pol f hf σSq T θ ⊗ₘ pol.actionKernel T) ∂prior := by
      simp_rw [hγ_eq]
      rw [hstep_eq, lintegral_map (hg_kl.comp MeasurableEquiv.prodAssoc.measurable)
        MeasurableEquiv.prodAssoc.symm.measurable]
      simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
      rw [Measure.lintegral_compProd hg_kl]
      refine lintegral_congr fun θ ↦ ?_
      rw [Kernel.compProd_apply_eq_compProd_sectR, sectR_comap_snd]
    rw [hsecond, ← lintegral_add_left
      (measurable_klDiv_banditInteractionLaw pol f hf f₀ hf₀ σSq T)]
    refine lintegral_congr fun θ ↦ ?_
    have hfθ : Measurable (f θ) := hf.comp measurable_prodMk_left
    change _ = klDiv (banditInteractionLaw pol (f θ) hfθ σSq (T + 1))
      (banditInteractionLaw pol f₀ hf₀ σSq (T + 1))
    rw [klDiv_banditInteractionLaw_succ, banditInteractionKernel_apply]

/-- Under a uniform bound on `f θ x` and nonzero variance `σSq`, the KL divergence between the
joint parameter-history law and the zero-mean product baseline is finite. -/
theorem klDiv_banditJointLaw_zero_ne_top_of_bdd {Θ X : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] (prior : Measure Θ) [IsProbabilityMeasure prior]
    (pol : RandomizedBanditPolicy X) (f : Θ → X → ℝ) (hf : Measurable (Function.uncurry f))
    {σSq : ℝ≥0} (hσ : σSq ≠ 0) (hbdd : ∃ M : ℝ, ∀ θ x, |f θ x| ≤ M) (T : ℕ) :
    klDiv (banditJointLaw prior pol f hf σSq T)
        (prior.prod (banditInteractionLaw pol (fun _ ↦ 0) measurable_const σSq T)) ≠ ∞ := by
  rw [klDiv_banditJointLaw_const_left]
  obtain ⟨M, hM⟩ := hbdd
  have hθ_le : ∀ θ : Θ,
      klDiv (banditInteractionLaw pol (f θ) (hf.comp measurable_prodMk_left) σSq T)
          (banditInteractionLaw pol (fun _ ↦ 0) measurable_const σSq T) ≤
        (T : ℝ≥0∞) * ENNReal.ofReal (M ^ 2 / (2 * (σSq : ℝ))) := fun θ ↦ by
    have hfθ : Measurable (f θ) := hf.comp measurable_prodMk_left
    change klDiv (banditInteractionLaw pol (f θ) hfθ σSq T)
        (banditInteractionLaw pol (fun _ ↦ 0) measurable_const σSq T) ≤ _
    rw [klDiv_banditInteractionLaw pol (f θ) (fun _ ↦ 0) hfθ measurable_const hσ T]
    calc ∑ t : Fin T, ∫⁻ h, ENNReal.ofReal ((f θ (h t).1 - 0) ^ 2 / (2 * (σSq : ℝ)))
          ∂(banditInteractionLaw pol (f θ) hfθ σSq T)
        ≤ ∑ _t : Fin T, ENNReal.ofReal (M ^ 2 / (2 * (σSq : ℝ))) :=
          Finset.sum_le_sum fun t _ ↦ lintegral_ofReal_sq_div_le
            (banditInteractionLaw pol (f θ) hfθ σSq T) (fun h ↦ f θ (h t).1 - 0)
            (fun h ↦ by simpa using hM θ (h t).1) σSq
      _ = (T : ℝ≥0∞) * ENNReal.ofReal (M ^ 2 / (2 * (σSq : ℝ))) := by simp
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top T)
    (ENNReal.ofReal_ne_top (r := M ^ 2 / (2 * (σSq : ℝ))))) ?_
  exact (lintegral_mono hθ_le).trans_eq (by simp)

private lemma lintegral_finset_sum_measurable {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫⁻ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Real-valued KL formula for the joint parameter-history law against the zero-mean product
baseline under nonzero variance `σSq` and a uniform bound on `|f θ x|`. -/
theorem toReal_klDiv_banditJointLaw_zero_of_bdd {Θ X : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] (prior : Measure Θ) [IsProbabilityMeasure prior]
    (pol : RandomizedBanditPolicy X) (f : Θ → X → ℝ) (hf : Measurable (Function.uncurry f))
    {σSq : ℝ≥0} (hσ : σSq ≠ 0) (hbdd : ∃ M : ℝ, ∀ θ x, |f θ x| ≤ M) (T : ℕ) :
    (klDiv (banditJointLaw prior pol f hf σSq T)
        (prior.prod (banditInteractionLaw pol (fun _ ↦ 0) measurable_const σSq T))).toReal =
      ∑ t : Fin T, ∫ p, (f p.1 (p.2 t).1) ^ 2 / (2 * (σSq : ℝ))
        ∂(banditJointLaw prior pol f hf σSq T) := by
  obtain ⟨M, hM⟩ := hbdd
  have hf_eval (t : Fin T) : Measurable (fun p : Θ × BanditHistory X T ↦ f p.1 (p.2 t).1) :=
    hf.comp (measurable_fst.prodMk (measurable_fst.comp
      ((measurable_pi_apply t).comp measurable_snd)))
  have hm_term (t : Fin T) : Measurable (fun p : Θ × BanditHistory X T ↦
      ENNReal.ofReal ((f p.1 (p.2 t).1) ^ 2 / (2 * (σSq : ℝ)))) :=
    ENNReal.measurable_ofReal.comp (((hf_eval t).pow_const 2).div_const _)
  have hθ_sum (θ : Θ) :
      klDiv (banditInteractionLaw pol (f θ) (hf.comp measurable_prodMk_left) σSq T)
          (banditInteractionLaw pol (fun _ ↦ 0) measurable_const σSq T) =
        ∑ t : Fin T, ∫⁻ h, ENNReal.ofReal ((f θ (h t).1) ^ 2 / (2 * (σSq : ℝ)))
          ∂(banditInteractionKernel pol f hf σSq T θ) := by
    have hfθ : Measurable (f θ) := hf.comp measurable_prodMk_left
    change klDiv (banditInteractionLaw pol (f θ) hfθ σSq T)
        (banditInteractionLaw pol (fun _ ↦ 0) measurable_const σSq T) = _
    rw [klDiv_banditInteractionLaw pol (f θ) (fun _ ↦ 0) hfθ measurable_const hσ T,
      banditInteractionKernel_apply]; simp only [sub_zero]
  rw [klDiv_banditJointLaw_const_left]; simp_rw [hθ_sum]
  rw [lintegral_finset_sum_measurable prior Finset.univ
    fun t _ ↦ (hm_term t).lintegral_kernel_prod_right]
  have hswap :
      ∑ t : Fin T, ∫⁻ θ, ∫⁻ h, ENNReal.ofReal ((f θ (h t).1) ^ 2 / (2 * (σSq : ℝ)))
          ∂(banditInteractionKernel pol f hf σSq T θ) ∂prior =
        ∑ t : Fin T, ∫⁻ p, ENNReal.ofReal ((f p.1 (p.2 t).1) ^ 2 / (2 * (σSq : ℝ)))
          ∂(banditJointLaw prior pol f hf σSq T) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [banditJointLaw_def,
      Measure.lintegral_compProd (hm_term t)]
  rw [hswap, ENNReal.toReal_sum fun t _ ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (lintegral_ofReal_sq_div_le (banditJointLaw prior pol f hf σSq T) (fun p ↦ f p.1 (p.2 t).1)
      (fun p ↦ hM p.1 (p.2 t).1) σSq)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (by positivity))
    (((hf_eval t).pow_const 2).div_const _).aestronglyMeasurable]

private lemma bddAbove_measureReal_sub_bandit {Ω : Type*} [MeasurableSpace Ω]
    (Q P : Measure Ω) [IsProbabilityMeasure Q] :
    BddAbove {r : ℝ | ∃ A : Set Ω, MeasurableSet A ∧ r = Q.real A - P.real A} := by
  refine ⟨1, ?_⟩
  rintro r ⟨A, _, rfl⟩
  have hQ : Q.real A ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact (ENNReal.toReal_le_toReal (measure_ne_top Q A) ENNReal.one_ne_top).mpr
      ((measure_mono (Set.subset_univ A)).trans_eq measure_univ)
  linarith [measureReal_nonneg (μ := P) (s := A)]

private lemma integrable_measureReal_le_Ioc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Ω → ℝ) (M : ℝ) :
    IntegrableOn (fun t : ℝ ↦ μ.real {ω | t ≤ H ω}) (Set.Ioc 0 M) volume := by
  have hmeas : Measurable (fun t : ℝ ↦ μ.real {ω | t ≤ H ω}) :=
    Measurable.ennreal_toReal (Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦ hst.trans h)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards with t; rw [Real.norm_of_nonneg measureReal_nonneg]
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.one_ne_top).mpr
    ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)

/-- **Change-of-measure inequality for bounded random variables in total variation**:
if `0 ≤ H ≤ M` almost surely under probability measures `Q` and `P`, then
`∫ H dQ - ∫ H dP ≤ M * probTvDist Q P`. -/
theorem integral_sub_le_mul_probTvDist {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {H : Ω → ℝ} (hH : Measurable H) {M : ℝ} (hM : 0 ≤ M)
    (hQ_nonneg : ∀ᵐ ω ∂Q, 0 ≤ H ω) (hQ_le : ∀ᵐ ω ∂Q, H ω ≤ M)
    (hP_nonneg : ∀ᵐ ω ∂P, 0 ≤ H ω) (hP_le : ∀ᵐ ω ∂P, H ω ≤ M) :
    (∫ ω, H ω ∂Q) - (∫ ω, H ω ∂P) ≤ M * ProbabilityTheory.probTvDist Q P := by
  have hintQ : Integrable H Q := Integrable.of_bound hH.aestronglyMeasurable M
    (by filter_upwards [hQ_nonneg, hQ_le] with ω h0 h1; rw [Real.norm_of_nonneg h0]; exact h1)
  have hintP : Integrable H P := Integrable.of_bound hH.aestronglyMeasurable M
    (by filter_upwards [hP_nonneg, hP_le] with ω h0 h1; rw [Real.norm_of_nonneg h0]; exact h1)
  rw [hintQ.integral_eq_integral_Ioc_meas_le hQ_nonneg hQ_le,
    hintP.integral_eq_integral_Ioc_meas_le hP_nonneg hP_le]
  have hIoc_Q := integrable_measureReal_le_Ioc Q H M
  have hIoc_P := integrable_measureReal_le_Ioc P H M
  rw [← integral_sub hIoc_Q hIoc_P]
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) M,
      Q.real {ω | t ≤ H ω} - P.real {ω | t ≤ H ω} ≤ ProbabilityTheory.probTvDist Q P := by
    intro t _; rw [probTvDist_eq_sSup_measureReal_sub]
    exact le_csSup (bddAbove_measureReal_sub_bandit Q P) ⟨{ω | t ≤ H ω}, hH measurableSet_Ici, rfl⟩
  have hfin_Ioc : volume (Set.Ioc (0 : ℝ) M) < ∞ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  calc ∫ t in Set.Ioc 0 M, (Q.real {ω | t ≤ H ω} - P.real {ω | t ≤ H ω})
      ≤ ∫ _t in Set.Ioc 0 M, ProbabilityTheory.probTvDist Q P :=
        setIntegral_mono_on (hIoc_Q.sub hIoc_P) (integrableOn_const hfin_Ioc.ne)
          measurableSet_Ioc hpt
    _ = M * ProbabilityTheory.probTvDist Q P := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hM, sub_zero]

/-- **Pinsker change-of-measure inequality for bounded random variables**. -/
theorem integral_sub_le_mul_sqrt_half_klDiv {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {H : Ω → ℝ} (hH : Measurable H) {M : ℝ} (hM : 0 ≤ M)
    (hQ_nonneg : ∀ᵐ ω ∂Q, 0 ≤ H ω) (hQ_le : ∀ᵐ ω ∂Q, H ω ≤ M)
    (hP_nonneg : ∀ᵐ ω ∂P, 0 ≤ H ω) (hP_le : ∀ᵐ ω ∂P, H ω ≤ M)
    (hfin : klDiv Q P ≠ ∞) :
    (∫ ω, H ω ∂Q) - M * √((klDiv Q P).toReal / 2) ≤ ∫ ω, H ω ∂P := by
  have htv := integral_sub_le_mul_probTvDist hH hM hQ_nonneg hQ_le hP_nonneg hP_le
  linarith [mul_le_mul_of_nonneg_left (probTvDist_le_sqrt_half_toReal_klDiv hfin) hM]

/-- **Bretagnolle–Huber change-of-measure inequality for bounded random variables**. -/
theorem integral_sub_le_mul_sqrt_one_sub_exp_klDiv {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {H : Ω → ℝ} (hH : Measurable H) {M : ℝ} (hM : 0 ≤ M)
    (hQ_nonneg : ∀ᵐ ω ∂Q, 0 ≤ H ω) (hQ_le : ∀ᵐ ω ∂Q, H ω ≤ M)
    (hP_nonneg : ∀ᵐ ω ∂P, 0 ≤ H ω) (hP_le : ∀ᵐ ω ∂P, H ω ≤ M)
    (hfin : klDiv Q P ≠ ∞) :
    (∫ ω, H ω ∂Q) - M * √(1 - Real.exp (-(klDiv Q P).toReal)) ≤ ∫ ω, H ω ∂P := by
  have htv := integral_sub_le_mul_probTvDist hH hM hQ_nonneg hQ_le hP_nonneg hP_le
  linarith [mul_le_mul_of_nonneg_left (probTvDist_le_sqrt_one_sub_exp_neg_toReal_klDiv hfin) hM]

end KLChainRules

/-! ### 4. Regret and Finite-Subset Discretization Reduction -/

section RegretAndMinimax

/-- Cumulative pathwise pseudo-regret of a history `h : BanditHistory X T` relative to mean reward
`f : X → ℝ` and comparator arm set `S : Set X`. -/
noncomputable def banditPathRegret {X : Type*} (f : X → ℝ) (S : Set X) {T : ℕ}
    (h : BanditHistory X T) : ℝ :=
  ∑ t : Fin T, (sSup (f '' S) - f (h t).1)

lemma banditPathRegret_def {X : Type*} (f : X → ℝ) (S : Set X) {T : ℕ} (h : BanditHistory X T) :
    banditPathRegret f S h = ∑ t : Fin T, (sSup (f '' S) - f (h t).1) := rfl

@[simp]
lemma banditPathRegret_zero {X : Type*} (f : X → ℝ) (S : Set X) (h : BanditHistory X 0) :
    banditPathRegret f S h = 0 := by simp [banditPathRegret_def]

lemma banditPathRegret_nonneg {X : Type*} {f : X → ℝ} {S : Set X}
    (hbdd : BddAbove (f '' S)) {T : ℕ} {h : BanditHistory X T} (hmem : ∀ t : Fin T, (h t).1 ∈ S) :
    0 ≤ banditPathRegret f S h :=
  Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr (le_csSup hbdd ⟨(h t).1, hmem t, rfl⟩)

private lemma abs_banditPathRegret_le {X : Type*} {f : X → ℝ} (S : Set X) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) {T : ℕ} (h : BanditHistory X T) :
    |banditPathRegret f S h| ≤ (T : ℝ) * (2 * M) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM (h ⟨0, hT⟩).1)
    have hsup_abs : |sSup (f '' S)| ≤ M := by
      rcases (f '' S).eq_empty_or_nonempty with hemp | hne
      · rw [hemp, Real.sSup_empty, abs_zero]; exact hM_nonneg
      · have hbdd : BddAbove (f '' S) := ⟨M, fun _ ⟨x, _, hx⟩ ↦ hx ▸ (abs_le.mp (hM x)).2⟩
        obtain ⟨_, x₀, hx₀S, rfl⟩ := hne
        exact abs_le.mpr ⟨(abs_le.mp (hM x₀)).1.trans (le_csSup hbdd ⟨x₀, hx₀S, rfl⟩),
          csSup_le ⟨_, x₀, hx₀S, rfl⟩ fun _ ⟨x, _, hx⟩ ↦ hx ▸ (abs_le.mp (hM x)).2⟩
    rw [banditPathRegret_def]
    calc |∑ t : Fin T, (sSup (f '' S) - f (h t).1)|
        ≤ ∑ t : Fin T, |sSup (f '' S) - f (h t).1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : Fin T, (2 * M) := Finset.sum_le_sum fun t _ ↦ by
          have := abs_sub (sSup (f '' S)) (f (h t).1); linarith [hM (h t).1]
      _ = (T : ℝ) * (2 * M) := by simp

lemma banditPathRegret_le {X : Type*} {f : X → ℝ} (S : Set X) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) {T : ℕ} (h : BanditHistory X T) :
    banditPathRegret f S h ≤ (T : ℝ) * (2 * M) :=
  (le_abs_self _).trans (abs_banditPathRegret_le S hM h)

@[fun_prop]
lemma measurable_banditPathRegret {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) (S : Set X) (T : ℕ) :
    Measurable (banditPathRegret f S (T := T)) := by
  change Measurable (fun h : BanditHistory X T ↦ ∑ t : Fin T, (sSup (f '' S) - f (h t).1))
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    measurable_const.sub (hf.comp (measurable_fst.comp (measurable_pi_apply t)))

private lemma integrable_banditPathRegret_of_bdd {X : Type*} [MeasurableSpace X] {T : ℕ}
    {μ : Measure (BanditHistory X T)} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (S : Set X) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Integrable (banditPathRegret f S (T := T)) μ :=
  Integrable.of_bound (measurable_banditPathRegret hf S T).aestronglyMeasurable
    ((T : ℝ) * (2 * M)) (Filter.Eventually.of_forall fun h ↦ abs_banditPathRegret_le S hM h)

/-- Expected cumulative pseudo-regret of policy `pol` on instance `f` over comparator set `S`
and horizon `T`. -/
noncomputable def banditExpectedRegret {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0)
    (S : Set X) (T : ℕ) : ℝ :=
  ∫ h, banditPathRegret f S h ∂(banditInteractionLaw pol f hf σSq T)

lemma banditExpectedRegret_def {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0)
    (S : Set X) (T : ℕ) :
    banditExpectedRegret pol f hf σSq S T =
      ∫ h, banditPathRegret f S h ∂(banditInteractionLaw pol f hf σSq T) := rfl

@[simp]
lemma banditExpectedRegret_zero {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0) (S : Set X) :
    banditExpectedRegret pol f hf σSq S 0 = 0 := by simp [banditExpectedRegret_def]

lemma banditExpectedRegret_nonneg {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) {f : X → ℝ} (hf : Measurable f) (σSq : ℝ≥0)
    {S : Set X} (hbdd : BddAbove (f '' S)) (T : ℕ)
    (hmem : ∀ᵐ h ∂(banditInteractionLaw pol f hf σSq T), ∀ t : Fin T, (h t).1 ∈ S) :
    0 ≤ banditExpectedRegret pol f hf σSq S T := by
  rw [banditExpectedRegret_def]
  exact integral_nonneg_of_ae (hmem.mono fun _ hh ↦ banditPathRegret_nonneg hbdd hh)

/-- Worst-case expected regret of policy `pol` across a measurable reward class `F`. -/
noncomputable def banditWorstCaseRegret {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (F : Set (X → ℝ)) (hF : ∀ f ∈ F, Measurable f)
    (σSq : ℝ≥0) (S : Set X) (T : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (f : X → ℝ) (hf : f ∈ F), r = banditExpectedRegret pol f (hF f hf) σSq S T}

lemma banditWorstCaseRegret_def {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) (F : Set (X → ℝ)) (hF : ∀ f ∈ F, Measurable f)
    (σSq : ℝ≥0) (S : Set X) (T : ℕ) :
    banditWorstCaseRegret pol F hF σSq S T = sSup {r : ℝ | ∃ (f : X → ℝ) (hf : f ∈ F),
      r = banditExpectedRegret pol f (hF f hf) σSq S T} := rfl

private lemma bddAbove_banditExpectedRegret_of_bdd {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) {F : Set (X → ℝ)} (hF : ∀ f ∈ F, Measurable f)
    (σSq : ℝ≥0) (S : Set X) (T : ℕ) (hbdd : ∃ M : ℝ, ∀ f ∈ F, ∀ x, |f x| ≤ M) :
    BddAbove {r : ℝ | ∃ (f : X → ℝ) (hf : f ∈ F),
      r = banditExpectedRegret pol f (hF f hf) σSq S T} := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨(T : ℝ) * (2 * M), ?_⟩
  rintro r ⟨f, hf, rfl⟩
  rw [banditExpectedRegret_def]
  have hint := integrable_banditPathRegret_of_bdd (hF f hf) S (hM f hf)
    (μ := banditInteractionLaw pol f (hF f hf) σSq T)
  calc ∫ h, banditPathRegret f S h ∂(banditInteractionLaw pol f (hF f hf) σSq T)
      ≤ ∫ _h, (T : ℝ) * (2 * M) ∂(banditInteractionLaw pol f (hF f hf) σSq T) :=
        integral_mono hint (integrable_const _) fun h ↦ banditPathRegret_le S (hM f hf) h
    _ = (T : ℝ) * (2 * M) := by simp

lemma le_banditWorstCaseRegret {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) {F : Set (X → ℝ)} (hF : ∀ f ∈ F, Measurable f)
    (σSq : ℝ≥0) (S : Set X) (T : ℕ)
    (hbdd : BddAbove {r : ℝ | ∃ (f : X → ℝ) (hf : f ∈ F),
      r = banditExpectedRegret pol f (hF f hf) σSq S T}) {f : X → ℝ} (hf : f ∈ F) :
    banditExpectedRegret pol f (hF f hf) σSq S T ≤ banditWorstCaseRegret pol F hF σSq S T := by
  rw [banditWorstCaseRegret_def]; exact le_csSup hbdd ⟨f, hf, rfl⟩

lemma banditWorstCaseRegret_nonneg {X : Type*} [MeasurableSpace X]
    (pol : RandomizedBanditPolicy X) {F : Set (X → ℝ)} (hF : ∀ f ∈ F, Measurable f)
    (σSq : ℝ≥0) {S : Set X} (hbdd : ∀ f ∈ F, BddAbove (f '' S)) (T : ℕ)
    (hmem : ∀ (f : X → ℝ) (hf : f ∈ F),
      ∀ᵐ h ∂(banditInteractionLaw pol f (hF f hf) σSq T), ∀ t : Fin T, (h t).1 ∈ S) :
    0 ≤ banditWorstCaseRegret pol F hF σSq S T := by
  rw [banditWorstCaseRegret_def]
  by_cases hne : F.Nonempty
  · obtain ⟨f, hf⟩ := hne
    by_cases htop : BddAbove {r : ℝ | ∃ (g : X → ℝ) (hg : g ∈ F),
        r = banditExpectedRegret pol g (hF g hg) σSq S T}
    · exact (banditExpectedRegret_nonneg pol (hF f hf) σSq (hbdd f hf) T (hmem f hf)).trans
        (le_csSup htop ⟨f, hf, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove htop]
  · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne; simp

/-- Minimax expected regret over all randomized bandit policies on `X` against the reward class
`F` and comparator arm set `S`. -/
noncomputable def banditMinimaxRegret {X : Type*} [MeasurableSpace X]
    (F : Set (X → ℝ)) (hF : ∀ f ∈ F, Measurable f) (σSq : ℝ≥0) (S : Set X) (T : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ pol : RandomizedBanditPolicy X, r = banditWorstCaseRegret pol F hF σSq S T}

lemma banditMinimaxRegret_def {X : Type*} [MeasurableSpace X]
    (F : Set (X → ℝ)) (hF : ∀ f ∈ F, Measurable f) (σSq : ℝ≥0) (S : Set X) (T : ℕ) :
    banditMinimaxRegret F hF σSq S T = sInf {r : ℝ | ∃ pol : RandomizedBanditPolicy X,
      r = banditWorstCaseRegret pol F hF σSq S T} := rfl

lemma le_banditMinimaxRegret {X : Type*} [MeasurableSpace X] [Nonempty X]
    {F : Set (X → ℝ)} (hF : ∀ f ∈ F, Measurable f) (σSq : ℝ≥0) (S : Set X) (T : ℕ)
    {c : ℝ} (hc : ∀ pol : RandomizedBanditPolicy X, c ≤ banditWorstCaseRegret pol F hF σSq S T) :
    c ≤ banditMinimaxRegret F hF σSq S T := by
  rw [banditMinimaxRegret_def]; obtain ⟨x₀⟩ := ‹Nonempty X›
  refine le_csInf ⟨banditWorstCaseRegret (RandomizedBanditPolicy.const x₀) F hF σSq S T,
    RandomizedBanditPolicy.const x₀, rfl⟩ ?_
  rintro r ⟨pol, rfl⟩; exact hc pol

private lemma banditExpectedRegret_embedSubset_le {X : Type*} [MeasurableSpace X]
    {S A : Set X} (hA : MeasurableSet A) (a₀ : A) (polA : RandomizedBanditPolicy A)
    {f : X → ℝ} (hf : Measurable f) (σSq : ℝ≥0) (T : ℕ)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) {ε : ℝ} (happrox : sSup (f '' S) - sSup (f '' A) ≤ ε) :
    banditExpectedRegret (polA.embedSubset hA a₀) f hf σSq S T ≤
      banditExpectedRegret polA (f ∘ (Subtype.val : A → X))
        (hf.comp measurable_subtype_coe) σSq Set.univ T + (T : ℝ) * ε := by
  let hfA : Measurable (f ∘ (Subtype.val : A → X)) := hf.comp measurable_subtype_coe
  have himg : (f ∘ (Subtype.val : A → X)) '' Set.univ = f '' A := by ext y; simp
  rw [banditExpectedRegret_def, banditExpectedRegret_def,
    banditInteractionLaw_embedSubset hA a₀ polA f hf σSq T,
    integral_map (measurable_liftHistory A T).aemeasurable
      (measurable_banditPathRegret hf S T).aestronglyMeasurable]
  have hpath_le (hA_hist : BanditHistory A T) : banditPathRegret f S (liftHistory A T hA_hist) ≤
      banditPathRegret (f ∘ (Subtype.val : A → X)) Set.univ hA_hist + (T : ℝ) * ε := by
    rw [banditPathRegret_def, banditPathRegret_def]
    calc ∑ t : Fin T, (sSup (f '' S) - f (liftHistory A T hA_hist t).1)
        ≤ ∑ t : Fin T, ((sSup ((f ∘ (Subtype.val : A → X)) '' Set.univ) -
            (f ∘ (Subtype.val : A → X)) (hA_hist t).1) + ε) :=
          Finset.sum_le_sum fun t _ ↦ by
            rw [liftHistory_apply, himg, Function.comp_apply]; linarith [happrox]
      _ = ∑ t : Fin T, (sSup ((f ∘ (Subtype.val : A → X)) '' Set.univ) -
            (f ∘ (Subtype.val : A → X)) (hA_hist t).1) + (T : ℝ) * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hintA := integrable_banditPathRegret_of_bdd hfA Set.univ (fun a ↦ hM a.1)
    (μ := banditInteractionLaw polA (f ∘ (Subtype.val : A → X)) hfA σSq T)
  have hintX : Integrable (fun hA_hist ↦ banditPathRegret f S (liftHistory A T hA_hist))
      (banditInteractionLaw polA (f ∘ (Subtype.val : A → X)) hfA σSq T) :=
    Integrable.of_bound ((measurable_banditPathRegret hf S T).comp
      (measurable_liftHistory A T)).aestronglyMeasurable ((T : ℝ) * (2 * M))
      (Filter.Eventually.of_forall fun hA_hist ↦ abs_banditPathRegret_le S hM _)
  calc ∫ hA_hist, banditPathRegret f S (liftHistory A T hA_hist)
        ∂(banditInteractionLaw polA (f ∘ (Subtype.val : A → X)) hfA σSq T)
      ≤ ∫ hA_hist, (banditPathRegret (f ∘ (Subtype.val : A → X)) Set.univ hA_hist + (T : ℝ) * ε)
          ∂(banditInteractionLaw polA (f ∘ (Subtype.val : A → X)) hfA σSq T) :=
        integral_mono hintX (hintA.add (integrable_const _)) hpath_le
    _ = ∫ hA_hist, banditPathRegret (f ∘ (Subtype.val : A → X)) Set.univ hA_hist
            ∂(banditInteractionLaw polA (f ∘ (Subtype.val : A → X)) hfA σSq T) + (T : ℝ) * ε := by
        rw [integral_add hintA (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, one_mul]

/-- **Finite-subset discretization reduction for minimax bandit regret**: if `A : Set X` is a
measurable nonempty subset such that `sSup (f '' S) - sSup (f '' A) ≤ ε` for all `f ∈ F`, then
the minimax regret on `(X, S)` is at most the minimax regret of the restricted class on
`(A, Set.univ)` plus `T * ε`. -/
theorem banditMinimaxRegret_le_subset_add {X : Type*} [MeasurableSpace X]
    {F : Set (X → ℝ)} (hF : ∀ f ∈ F, Measurable f) (σSq : ℝ≥0)
    (S : Set X) {A : Set X} (hA : MeasurableSet A) (a₀ : A) (T : ℕ)
    (hbdd : ∃ M : ℝ, ∀ f ∈ F, ∀ x, |f x| ≤ M)
    {ε : ℝ} (hε : 0 ≤ ε) (happrox : ∀ f ∈ F, sSup (f '' S) - sSup (f '' A) ≤ ε) :
    banditMinimaxRegret F hF σSq S T ≤
      banditMinimaxRegret ((fun f : X → ℝ ↦ f ∘ (Subtype.val : A → X)) '' F)
        (by rintro _ ⟨f, hf, rfl⟩; exact (hF f hf).comp measurable_subtype_coe)
        σSq Set.univ T + (T : ℝ) * ε := by
  let FA : Set (A → ℝ) := (fun f : X → ℝ ↦ f ∘ (Subtype.val : A → X)) '' F
  let hFA : ∀ g ∈ FA, Measurable g := fun _ ⟨f, hf, hfg⟩ ↦
    hfg ▸ (hF f hf).comp measurable_subtype_coe
  by_cases hF_ne : F.Nonempty
  · obtain ⟨M, hM⟩ := hbdd
    have hbdd_A : ∃ M' : ℝ, ∀ g ∈ FA, ∀ a : A, |g a| ≤ M' :=
      ⟨M, by rintro _ ⟨f, hf, rfl⟩ a; exact hM f hf a.1⟩
    have hUX_bdd : BddBelow {r : ℝ | ∃ pol : RandomizedBanditPolicy X,
        r = banditWorstCaseRegret pol F hF σSq S T} := by
      refine ⟨-((T : ℝ) * (2 * M)), ?_⟩
      rintro _ ⟨pol, rfl⟩
      obtain ⟨f₀, hf₀⟩ := hF_ne
      have hint := integrable_banditPathRegret_of_bdd (hF f₀ hf₀) S (hM f₀ hf₀)
        (μ := banditInteractionLaw pol f₀ (hF f₀ hf₀) σSq T)
      have hlow : -((T : ℝ) * (2 * M)) ≤ banditExpectedRegret pol f₀ (hF f₀ hf₀) σSq S T := by
        rw [banditExpectedRegret_def, show -((T : ℝ) * (2 * M)) =
          ∫ _h, -((T : ℝ) * (2 * M)) ∂(banditInteractionLaw pol f₀ (hF f₀ hf₀) σSq T) by simp]
        exact integral_mono (integrable_const _) hint fun h ↦ by
          linarith [(abs_le.mp (abs_banditPathRegret_le S (hM f₀ hf₀) h)).1]
      exact hlow.trans (le_banditWorstCaseRegret pol hF σSq S T
        (bddAbove_banditExpectedRegret_of_bdd pol hF σSq S T ⟨M, hM⟩) hf₀)
    rw [← sub_le_iff_le_add, banditMinimaxRegret_def FA hFA σSq Set.univ T]
    refine le_csInf ⟨banditWorstCaseRegret (RandomizedBanditPolicy.const a₀) FA hFA σSq Set.univ T,
      RandomizedBanditPolicy.const a₀, rfl⟩ ?_
    rintro _ ⟨polA, rfl⟩; rw [sub_le_iff_le_add]
    let pol := polA.embedSubset hA a₀
    have hwc_le : banditWorstCaseRegret pol F hF σSq S T ≤
        banditWorstCaseRegret polA FA hFA σSq Set.univ T + (T : ℝ) * ε := by
      rw [banditWorstCaseRegret_def]
      refine csSup_le (let ⟨f₀, hf₀⟩ := hF_ne
        ⟨banditExpectedRegret pol f₀ (hF f₀ hf₀) σSq S T, f₀, hf₀, rfl⟩) ?_
      rintro _ ⟨f, hf, rfl⟩
      exact (banditExpectedRegret_embedSubset_le hA a₀ polA (hF f hf) σSq T
        (hM f hf) (happrox f hf)).trans (add_le_add_left
          (le_banditWorstCaseRegret polA hFA σSq Set.univ T
            (bddAbove_banditExpectedRegret_of_bdd polA hFA σSq Set.univ T hbdd_A) ⟨f, hf, rfl⟩) _)
    exact (by rw [banditMinimaxRegret_def]; exact csInf_le hUX_bdd ⟨pol, rfl⟩ :
      banditMinimaxRegret F hF σSq S T ≤ banditWorstCaseRegret pol F hF σSq S T).trans hwc_le
  · rw [Set.not_nonempty_iff_eq_empty] at hF_ne
    have hFA_empty : FA = ∅ := by simp [FA, hF_ne]
    have hwc_X (pol : RandomizedBanditPolicy X) : banditWorstCaseRegret pol F hF σSq S T = 0 := by
      simp [banditWorstCaseRegret_def, hF_ne]
    have hwc_A (polA : RandomizedBanditPolicy A) :
        banditWorstCaseRegret polA FA hFA σSq Set.univ T = 0 := by
      simp [banditWorstCaseRegret_def, hFA_empty]
    have hset_X : {r : ℝ | ∃ pol : RandomizedBanditPolicy X,
        r = banditWorstCaseRegret pol F hF σSq S T} = {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hwc_X]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨RandomizedBanditPolicy.const a₀.1, h⟩⟩
    have hset_A : {r : ℝ | ∃ polA : RandomizedBanditPolicy A,
        r = banditWorstCaseRegret polA FA hFA σSq Set.univ T} = {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hwc_A]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨RandomizedBanditPolicy.const a₀, h⟩⟩
    rw [banditMinimaxRegret_def, hset_X, csInf_singleton]
    change 0 ≤ banditMinimaxRegret FA hFA σSq Set.univ T + (T : ℝ) * ε
    rw [banditMinimaxRegret_def FA, hset_A, csInf_singleton]; positivity

end RegretAndMinimax

/-! ### 5. Two-Arm Gaussian Bandit Witnesses -/

section FinTwoWitnesses

open InformationTheory

private lemma banditInteractionLaw_const_one {X : Type*} [MeasurableSpace X]
    (a : X) (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0) :
    banditInteractionLaw (RandomizedBanditPolicy.const a) f hf σSq 1 =
      (gaussianReal (f a) σSq).map (fun y (_ : Fin 1) ↦ (a, y)) := by
  have hm : Measurable (fun y : ℝ ↦ fun (_ : Fin 1) ↦ (a, y)) :=
    Measurable.of_eval fun _ ↦ measurable_const.prodMk measurable_id
  ext s hs
  rw [banditInteractionLaw_succ, banditInteractionLaw_zero,
    Measure.map_apply (banditSnocEquiv X 0).measurable hs, Measure.map_apply hm hs,
    Measure.compProd_apply (hs.preimage (banditSnocEquiv X 0).measurable),
    lintegral_dirac' Fin.elim0
      (Kernel.measurable_kernel_prodMk_left (hs.preimage (banditSnocEquiv X 0).measurable))]
  change ((RandomizedBanditPolicy.const a).actionKernel 0 ⊗ₖ
      ((gaussianRewardKernel f hf σSq).comap Prod.snd measurable_snd)) Fin.elim0
      (Prod.mk Fin.elim0 ⁻¹' ((banditSnocEquiv X 0) ⁻¹' s)) = _
  have hm_sect := measurable_prodMk_left (x := Fin.elim0)
    (hs.preimage (banditSnocEquiv X 0).measurable)
  rw [Kernel.compProd_apply hm_sect, RandomizedBanditPolicy.const_actionKernel, Kernel.const_apply,
    lintegral_dirac' a (Kernel.measurable_kernel_prodMk_left' hm_sect Fin.elim0)]
  have hpre : Prod.mk a ⁻¹' (Prod.mk Fin.elim0 ⁻¹' ((banditSnocEquiv X 0) ⁻¹' s)) =
      (fun y : ℝ ↦ fun (_ : Fin 1) ↦ (a, y)) ⁻¹' s := by
    ext y; simp only [Set.mem_preimage, banditSnocEquiv_apply]
    rw [show Fin.snoc (α := fun _ : Fin 1 ↦ X × ℝ) Fin.elim0 (a, y) = fun _ ↦ (a, y) from
      funext fun i ↦ by rw [Fin.eq_zero i]; rfl]
  rw [hpre]; simp [Kernel.comap_apply, gaussianRewardKernel_apply]

private lemma banditExpectedRegret_const_one {X : Type*} [MeasurableSpace X]
    (a : X) (f : X → ℝ) (hf : Measurable f) (σSq : ℝ≥0) (S : Set X) :
    banditExpectedRegret (RandomizedBanditPolicy.const a) f hf σSq S 1 = sSup (f '' S) - f a := by
  have hm : Measurable (fun y : ℝ ↦ fun (_ : Fin 1) ↦ (a, y)) :=
    Measurable.of_eval fun _ ↦ measurable_const.prodMk measurable_id
  rw [banditExpectedRegret_def, banditInteractionLaw_const_one,
    integral_map hm.aemeasurable (measurable_banditPathRegret hf S 1).aestronglyMeasurable]
  simp [banditPathRegret_def]

private lemma klDiv_banditInteractionLaw_const_one {X : Type*} [MeasurableSpace X]
    (a : X) (f₁ f₂ : X → ℝ) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (σSq : ℝ≥0) :
    klDiv (banditInteractionLaw (RandomizedBanditPolicy.const a) f₁ hf₁ σSq 1)
        (banditInteractionLaw (RandomizedBanditPolicy.const a) f₂ hf₂ σSq 1) =
      klDiv (gaussianReal (f₁ a) σSq) (gaussianReal (f₂ a) σSq) := by
  have hm : Measurable (fun y : ℝ ↦ fun (_ : Fin 1) ↦ (a, y)) :=
    Measurable.of_eval fun _ ↦ measurable_const.prodMk measurable_id
  rw [banditInteractionLaw_const_one, banditInteractionLaw_const_one]
  exact klDiv_map_of_leftInverse (gaussianReal (f₁ a) σSq) (gaussianReal (f₂ a) σSq) hm
    (measurable_snd.comp (measurable_pi_apply 0)) fun _ ↦ rfl

private lemma image_univ_finTwo (f : Fin 2 → ℝ) : f '' Set.univ = {f 0, f 1} := by
  ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
    fun h ↦ by rcases h with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩

private lemma sSup_pair_zero_one : sSup ({0, 1} : Set ℝ) = 1 :=
  le_antisymm (csSup_le (by simp) fun y hy ↦ by rcases hy with rfl | rfl <;> norm_num)
    (le_csSup ⟨1, fun y hy ↦ by rcases hy with rfl | rfl <;> norm_num⟩ (by simp))

private lemma banditExpectedRegret_finTwo_one (pol : RandomizedBanditPolicy (Fin 2))
    (f : Fin 2 → ℝ) (hf : Measurable f) (σSq : ℝ≥0)
    (hf_nn : ∀ x : Fin 2, 0 ≤ sSup (f '' Set.univ) - f x) :
    banditExpectedRegret pol f hf σSq Set.univ 1 =
      (∫⁻ x : Fin 2, ENNReal.ofReal (sSup (f '' Set.univ) - f x)
        ∂(pol.actionKernel 0 Fin.elim0)).toReal := by
  have hnn (h : BanditHistory (Fin 2) 1) : 0 ≤ banditPathRegret f Set.univ h := by
    rw [banditPathRegret_def, Fin.sum_univ_one]; exact hf_nn (h 0).1
  have hmeas_path : Measurable (fun a : BanditHistory (Fin 2) 1 ↦
      ENNReal.ofReal (banditPathRegret f Set.univ a)) :=
    ENNReal.measurable_ofReal.comp (measurable_banditPathRegret hf Set.univ 1)
  have hm_snoc : Measurable (fun a : BanditHistory (Fin 2) 0 × (Fin 2 × ℝ) ↦
      ENNReal.ofReal (banditPathRegret f Set.univ (banditSnocEquiv (Fin 2) 0 a))) :=
    hmeas_path.comp (banditSnocEquiv (Fin 2) 0).measurable
  have hm_pair : Measurable (fun xy : Fin 2 × ℝ ↦
      ENNReal.ofReal (banditPathRegret f Set.univ (banditSnocEquiv (Fin 2) 0 (Fin.elim0, xy)))) :=
    hm_snoc.comp (measurable_prodMk_left (x := Fin.elim0))
  rw [banditExpectedRegret_def, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hnn)
      (measurable_banditPathRegret hf Set.univ 1).aestronglyMeasurable,
    banditInteractionLaw_succ, banditInteractionLaw_zero,
    lintegral_map hmeas_path (banditSnocEquiv (Fin 2) 0).measurable,
    Measure.lintegral_compProd hm_snoc,
    lintegral_dirac' Fin.elim0 (hm_snoc.lintegral_kernel_prod_right),
    Kernel.lintegral_compProd _ _ _ hm_pair]
  congr 1; refine lintegral_congr fun x ↦ ?_
  have hval (y : ℝ) : banditPathRegret f Set.univ (banditSnocEquiv (Fin 2) 0 (Fin.elim0, (x, y))) =
      sSup (f '' Set.univ) - f x := by
    rw [banditPathRegret_def, Fin.sum_univ_one]; simp only [banditSnocEquiv_apply]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
  simp_rw [hval, lintegral_const, measure_univ, mul_one]

/-- Concrete 0-axiom two-arm Gaussian bandit witness on `Fin 2` exercising both zero-KL
indistinguishability with positive regret and positive finite-KL discrimination with zero regret. -/
theorem exists_gaussianBandit_finTwo_witness :
    ∃ (f₀ f₁ : Fin 2 → ℝ) (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
      (pol₀ pol₁ : RandomizedBanditPolicy (Fin 2)),
      klDiv (banditInteractionLaw pol₀ f₀ hf₀ 1 1)
        (banditInteractionLaw pol₀ f₁ hf₁ 1 1) = 0 ∧
      banditExpectedRegret pol₀ f₀ hf₀ 1 Set.univ 1 = 0 ∧
      0 < banditExpectedRegret pol₀ f₁ hf₁ 1 Set.univ 1 ∧
      klDiv (banditInteractionLaw pol₁ f₀ hf₀ 1 1)
        (banditInteractionLaw pol₁ f₁ hf₁ 1 1) ≠ ∞ ∧
      0 < (klDiv (banditInteractionLaw pol₁ f₀ hf₀ 1 1)
        (banditInteractionLaw pol₁ f₁ hf₁ 1 1)).toReal ∧
      banditExpectedRegret pol₁ f₁ hf₁ 1 Set.univ 1 = 0 := by
  let f₀ : Fin 2 → ℝ := fun _ ↦ 0
  let f₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hsup0 : sSup (f₀ '' Set.univ) = 0 := by rw [image_univ_finTwo]; simp [f₀]
  have hsup1 : sSup (f₁ '' Set.univ) = 1 := by
    rw [image_univ_finTwo, show ({f₁ 0, f₁ 1} : Set ℝ) = {0, 1} by simp [f₁]]
    exact sSup_pair_zero_one
  refine ⟨f₀, f₁, measurable_const, Measurable.of_discrete,
    RandomizedBanditPolicy.const 0, RandomizedBanditPolicy.const 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [klDiv_banditInteractionLaw_const_one]; simp [f₀, f₁]
  · rw [banditExpectedRegret_const_one, hsup0]; simp [f₀]
  · rw [banditExpectedRegret_const_one, hsup1]; simp [f₁]
  · rw [klDiv_banditInteractionLaw_const_one]
    exact klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero
  · rw [klDiv_banditInteractionLaw_const_one, toReal_klDiv_gaussianReal_same_var _ _ one_ne_zero]
    simp [f₀, f₁]
  · rw [banditExpectedRegret_const_one, hsup1]; simp [f₁]

/-- Concrete 0-axiom two-arm minimax regret witness on `Fin 2` establishing strict positivity
`1 / 2 ≤ banditMinimaxRegret F ... ≤ 1` for a two-hypothesis family, together with a negative
expected-regret witness when a policy plays outside the comparator set `S`. -/
theorem exists_gaussianBandit_finTwo_minimax_and_negative_regret_witness :
    ∃ (F : Set (Fin 2 → ℝ)) (hF : ∀ f ∈ F, Measurable f),
      1 / 2 ≤ banditMinimaxRegret F hF 1 Set.univ 1 ∧
      banditMinimaxRegret F hF 1 Set.univ 1 ≤ 1 ∧
      ∃ (f : Fin 2 → ℝ) (hf : Measurable f) (pol : RandomizedBanditPolicy (Fin 2)),
        banditExpectedRegret pol f hf 1 {0} 1 < 0 := by
  let fA : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let fB : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let F : Set (Fin 2 → ℝ) := {fA, fB}
  have hF : ∀ f ∈ F, Measurable f := fun _ _ ↦ Measurable.of_discrete
  have hsupA : sSup (fA '' Set.univ) = 1 := by
    rw [image_univ_finTwo, Set.pair_comm, show ({fA 1, fA 0} : Set ℝ) = {0, 1} by simp [fA]]
    exact sSup_pair_zero_one
  have hsupB : sSup (fB '' Set.univ) = 1 := by
    rw [image_univ_finTwo, show ({fB 0, fB 1} : Set ℝ) = {0, 1} by simp [fB]]
    exact sSup_pair_zero_one
  have hbdd (pol : RandomizedBanditPolicy (Fin 2)) :
      BddAbove {r : ℝ | ∃ (f : Fin 2 → ℝ) (hf : f ∈ F),
        r = banditExpectedRegret pol f (hF f hf) 1 Set.univ 1} :=
    bddAbove_banditExpectedRegret_of_bdd pol hF 1 Set.univ 1
      ⟨1, fun f hf x ↦ by rcases hf with rfl | rfl <;> fin_cases x <;> simp [fA, fB]⟩
  have hlower : 1 / 2 ≤ banditMinimaxRegret F hF 1 Set.univ 1 := by
    refine le_banditMinimaxRegret hF 1 Set.univ 1 fun pol ↦ ?_
    let q : Measure (Fin 2) := pol.actionKernel 0 Fin.elim0
    have hA_exp : banditExpectedRegret pol fA (hF fA (by simp [F])) 1 Set.univ 1 = q.real {1} := by
      rw [banditExpectedRegret_finTwo_one pol fA _ 1 fun x ↦ by
        rw [hsupA]; fin_cases x <;> norm_num [fA]]
      rw [show ∫⁻ x : Fin 2, ENNReal.ofReal (sSup (fA '' Set.univ) - fA x) ∂q = q {1} by
        rw [lintegral_fintype, Fin.sum_univ_two, hsupA]; simp [fA], measureReal_def]
    have hB_exp : banditExpectedRegret pol fB (hF fB (by simp [F])) 1 Set.univ 1 = q.real {0} := by
      rw [banditExpectedRegret_finTwo_one pol fB _ 1 fun x ↦ by
        rw [hsupB]; fin_cases x <;> norm_num [fB]]
      rw [show ∫⁻ x : Fin 2, ENNReal.ofReal (sSup (fB '' Set.univ) - fB x) ∂q = q {0} by
        rw [lintegral_fintype, Fin.sum_univ_two, hsupB]; simp [fB], measureReal_def]
    have hsum_q : q.real {0} + q.real {1} = 1 := by
      have huniv : ({0} ∪ {1} : Set (Fin 2)) = Set.univ := by ext i; fin_cases i <;> simp
      rw [← measureReal_union (by simp) (measurableSet_singleton 1), huniv, probReal_univ]
    have hleA := le_banditWorstCaseRegret pol hF 1 Set.univ 1 (hbdd pol) (by simp [F] : fA ∈ F)
    have hleB := le_banditWorstCaseRegret pol hF 1 Set.univ 1 (hbdd pol) (by simp [F] : fB ∈ F)
    rw [hA_exp] at hleA; rw [hB_exp] at hleB; linarith
  have hupper : banditMinimaxRegret F hF 1 Set.univ 1 ≤ 1 := by
    let pol₀ : RandomizedBanditPolicy (Fin 2) := RandomizedBanditPolicy.const 0
    have hUX : BddBelow {r : ℝ | ∃ pol : RandomizedBanditPolicy (Fin 2),
        r = banditWorstCaseRegret pol F hF 1 Set.univ 1} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨pol, rfl⟩
      exact banditWorstCaseRegret_nonneg pol hF 1 (S := Set.univ)
        (fun f hf ↦ by
          rcases hf with rfl | rfl <;> rw [image_univ_finTwo] <;>
            exact ⟨1, fun y hy ↦ by rcases hy with rfl | rfl <;> norm_num [fA, fB]⟩)
        1 (fun _ _ ↦ Filter.Eventually.of_forall fun _ _ ↦ Set.mem_univ _)
    have hmin_le : banditMinimaxRegret F hF 1 Set.univ 1 ≤
        banditWorstCaseRegret pol₀ F hF 1 Set.univ 1 := by
      rw [banditMinimaxRegret_def]; exact csInf_le hUX ⟨pol₀, rfl⟩
    have hwc_le : banditWorstCaseRegret pol₀ F hF 1 Set.univ 1 ≤ 1 := by
      rw [banditWorstCaseRegret_def]
      refine csSup_le ⟨banditExpectedRegret pol₀ fA (hF fA (by simp [F])) 1 Set.univ 1,
        fA, by simp [F], rfl⟩ ?_
      rintro _ ⟨f, hf, rfl⟩; rw [banditExpectedRegret_const_one]
      rcases hf with rfl | rfl <;> [rw [hsupA]; rw [hsupB]] <;> simp [fA, fB]
    exact hmin_le.trans hwc_le
  refine ⟨F, hF, hlower, hupper, fB, Measurable.of_discrete, RandomizedBanditPolicy.const 1, ?_⟩
  rw [banditExpectedRegret_const_one,
    show fB '' {0} = {0} by ext y; simp [fB], csSup_singleton]; simp [fB]

end FinTwoWitnesses

end ProbabilityTheory
