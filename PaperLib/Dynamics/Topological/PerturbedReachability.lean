module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbed Reachability for Discrete, Piecewise Affine, Continuous, and Hybrid Flows

This module develops a unified framework for exact and $\varepsilon$-perturbed reachability in
discrete-time maps, piecewise affine maps, continuous-time vector fields, and monoid-indexed hybrid
flows under standard Lean axioms:

1. General partial discrete-time maps on `α : Type u` (`Dynamics.DiscreteMap`), exact transitions
   (`StepRel`), reachability (`Reaches`, `reachSet`), digraph encoding (`toDigraph`), and the
   least-invariant-set characterization.
2. Step-by-step and exact deterministic emulation between transition relations
   (`Dynamics.IsStepEmulation`, `Dynamics.IsExactStepEmulation`) with multi-step path commutation.
3. Perturbed reachability on pseudometric and metric spaces (`PerturbedStep`, `PerturbedReaches`,
   `OmegaReaches`, `dyadicPerturbedReaches`, `IsRobustOn`), monotonicity, least perturbed-invariant
   sets, $\varepsilon$-rejecting sets, $\varepsilon$-far pairs, eventually decisional maps, the
   closure sandwich lemma, and closedness of $\omega$-reachability sets on closed domains.
4. Closed-ball reachability (`ClosedBallReaches`, `PerturbedClosedBallReaches`,
   `OmegaClosedBallReaches`) and its monotonicity chain.
5. Rational maps, rational half-spaces and polyhedra (`Dynamics.RationalHalfSpace`,
   `Dynamics.IsRationalPolyhedron`), and piecewise affine maps (PAMs) on `Fin d → ℝ`
   (`Dynamics.PiecewiseAffineMap`) with rationality and per-region Lipschitz continuity.
6. Finite trajectory length bounds (`IsFiniteTraj`, `Dynamics.trajLength`, `LengthReaches`),
   continuous-time vector fields with perturbed trajectories (`Dynamics.ContinuousField`), and
   monoid-indexed hybrid flows (`Dynamics.HybridFlow`) with embedding of total discrete maps.
7. Concrete non-vacuity witnesses: a contracting one-dimensional PAM on $[0, 1]$ separating
   $\omega$-reachability from exact reachability, a robust constant PAM on $[0, 1]$ witnessing
   $\varepsilon$-farness, and a zero continuous vector field.
-/

public section

open Set Function Filter
open scoped Topology NNReal

namespace Dynamics

/-! ### 1. General Discrete-Time Maps -/

section DiscreteMaps

universe u v

/-- A partial deterministic discrete-time map on `α`, with ambient `domain`, active transition
domain `stepDom ⊆ domain`, and transition map `step` sending `stepDom` into `domain`. -/
structure DiscreteMap (α : Type u) where
  /-- Ambient invariant state domain. -/
  domain : Set α
  /-- Subset of `domain` on which `step` is enabled. -/
  stepDom : Set α
  /-- Active transition domain is contained in `domain`. -/
  stepDom_subset : stepDom ⊆ domain
  /-- Transition function evaluated on `stepDom`. -/
  step : α → α
  /-- The transition map sends `stepDom` into `domain`. -/
  mapsTo : Set.MapsTo step stepDom domain

namespace DiscreteMap

variable {α : Type u} (S : DiscreteMap α)

/-- One-step exact transition relation: `x ∈ S.stepDom ∧ S.step x = y`. -/
def StepRel (x y : α) : Prop := x ∈ S.stepDom ∧ S.step x = y

theorem stepRel_def : S.StepRel = fun x y => x ∈ S.stepDom ∧ S.step x = y := by rfl

@[simp, grind =]
theorem stepRel_iff {x y : α} : S.StepRel x y ↔ x ∈ S.stepDom ∧ S.step x = y := by rfl

/-- Multi-step exact reachability relation, the reflexive transitive closure of `S.StepRel`. -/
def Reaches : α → α → Prop := Relation.ReflTransGen S.StepRel

theorem reaches_def : S.Reaches = Relation.ReflTransGen S.StepRel := by rfl

theorem reaches_iff {x y : α} : S.Reaches x y ↔ Relation.ReflTransGen S.StepRel x y := by rfl

@[simp]
theorem reaches_refl (x : α) : S.Reaches x x := Relation.ReflTransGen.refl

theorem reaches_trans {x y z : α} (hxy : S.Reaches x y) (hyz : S.Reaches y z) :
    S.Reaches x z := Relation.ReflTransGen.trans hxy hyz

theorem stepRel_imp_reaches {x y : α} (h : S.StepRel x y) : S.Reaches x y :=
  Relation.ReflTransGen.single h

theorem reaches_step {x : α} (hx : x ∈ S.stepDom) : S.Reaches x (S.step x) :=
  S.stepRel_imp_reaches ⟨hx, rfl⟩

/-- The set of all states exactly reachable from `x`. -/
def reachSet (x : α) : Set α := {y | S.Reaches x y}

theorem reachSet_def (x : α) : S.reachSet x = {y | S.Reaches x y} := by rfl

@[simp, grind =]
theorem mem_reachSet_iff {x y : α} : y ∈ S.reachSet x ↔ S.Reaches x y := by rfl

/-- Directed graph representation of `S` with adjacency relation `S.StepRel`. -/
def toDigraph : Digraph α where
  Adj := S.StepRel

theorem toDigraph_def : S.toDigraph = ⟨S.StepRel⟩ := by rfl

@[simp, grind =]
theorem toDigraph_adj {x y : α} : S.toDigraph.Adj x y ↔ S.StepRel x y := by rfl

theorem mem_reachSet_self (x : α) : x ∈ S.reachSet x := S.reaches_refl x

theorem step_mem_reachSet {x y : α} (hy : y ∈ S.reachSet x) (hdom : y ∈ S.stepDom) :
    S.step y ∈ S.reachSet x := Relation.ReflTransGen.tail hy ⟨hdom, rfl⟩

/-- Least-invariant-set property: any `R` containing `x` and closed under `S.step` on
`R ∩ S.stepDom` contains `S.reachSet x`. -/
theorem reachSet_subset_of_invariant {x : α} {R : Set α} (hx : x ∈ R)
    (hinv : ∀ u ∈ R ∩ S.stepDom, S.step u ∈ R) : S.reachSet x ⊆ R := by
  intro y hy
  induction hy with
  | refl => exact hx
  | tail _ hstep ih =>
    rcases hstep with ⟨hdom, rfl⟩
    exact hinv _ ⟨ih, hdom⟩

/-- Exact reachability preserves membership in `S.domain`. -/
theorem reaches_subset_domain {x y : α} (hx : x ∈ S.domain) (hxy : S.Reaches x y) :
    y ∈ S.domain := S.reachSet_subset_of_invariant hx (fun _ hu => S.mapsTo hu.2) hxy

theorem reachSet_subset_domain {x : α} (hx : x ∈ S.domain) : S.reachSet x ⊆ S.domain :=
  fun _ hy => S.reaches_subset_domain hx hy

end DiscreteMap

/-! ### 2. Step-by-Step Emulation Between Transition Relations -/

/-- A map `e : α → β` is a step-by-step emulation from `R₁` to `R₂` if every `R₁`-step maps to an
`R₂`-step. -/
def IsStepEmulation {α : Type u} {β : Type v} (R₁ : α → α → Prop) (R₂ : β → β → Prop)
    (e : α → β) : Prop :=
  ∀ a a', R₁ a a' → R₂ (e a) (e a')

theorem isStepEmulation_def {α : Type u} {β : Type v} (R₁ : α → α → Prop) (R₂ : β → β → Prop)
    (e : α → β) : IsStepEmulation R₁ R₂ e = (∀ a a', R₁ a a' → R₂ (e a) (e a')) := by rfl

theorem isStepEmulation_iff {α : Type u} {β : Type v} {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    {e : α → β} : IsStepEmulation R₁ R₂ e ↔ ∀ a a', R₁ a a' → R₂ (e a) (e a') := by rfl

/-- Step-by-step emulations preserve reflexive transitive closures. -/
theorem IsStepEmulation.reflTransGen {α : Type u} {β : Type v} {R₁ : α → α → Prop}
    {R₂ : β → β → Prop} {e : α → β} (he : IsStepEmulation R₁ R₂ e) {a a' : α}
    (h : Relation.ReflTransGen R₁ a a') : Relation.ReflTransGen R₂ (e a) (e a') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (he _ _ hstep)

/-- Step-by-step emulations preserve transitive closures. -/
theorem IsStepEmulation.transGen {α : Type u} {β : Type v} {R₁ : α → α → Prop}
    {R₂ : β → β → Prop} {e : α → β} (he : IsStepEmulation R₁ R₂ e) {a a' : α}
    (h : Relation.TransGen R₁ a a') : Relation.TransGen R₂ (e a) (e a') := by
  induction h with
  | single hstep => exact Relation.TransGen.single (he _ _ hstep)
  | tail _ hstep ih => exact Relation.TransGen.tail ih (he _ _ hstep)

theorem IsStepEmulation.comp {α : Type u} {β : Type v} {γ : Type*} {R₁ : α → α → Prop}
    {R₂ : β → β → Prop} {R₃ : γ → γ → Prop} {e₁ : α → β} {e₂ : β → γ}
    (h₂ : IsStepEmulation R₂ R₃ e₂) (h₁ : IsStepEmulation R₁ R₂ e₁) :
    IsStepEmulation R₁ R₃ (e₂ ∘ e₁) :=
  fun a a' h => h₂ _ _ (h₁ a a' h)

/-- An exact deterministic emulation of `R₁` by a discrete map `S`: every `R₁`-step `a → a'`
satisfies `S.step (e a) = e a'` with `e a ∈ S.stepDom`. -/
def IsExactStepEmulation {α : Type u} {β : Type v} (R₁ : α → α → Prop) (S : DiscreteMap β)
    (e : α → β) : Prop :=
  ∀ a a', R₁ a a' → S.step (e a) = e a' ∧ e a ∈ S.stepDom

theorem isExactStepEmulation_def {α : Type u} {β : Type v} (R₁ : α → α → Prop)
    (S : DiscreteMap β) (e : α → β) :
    IsExactStepEmulation R₁ S e = (∀ a a', R₁ a a' → S.step (e a) = e a' ∧ e a ∈ S.stepDom) := by
  rfl

theorem isExactStepEmulation_iff {α : Type u} {β : Type v} {R₁ : α → α → Prop}
    {S : DiscreteMap β} {e : α → β} :
    IsExactStepEmulation R₁ S e ↔ ∀ a a', R₁ a a' → S.step (e a) = e a' ∧ e a ∈ S.stepDom := by
  rfl

theorem IsExactStepEmulation.isStepEmulation {α : Type u} {β : Type v} {R₁ : α → α → Prop}
    {S : DiscreteMap β} {e : α → β} (he : IsExactStepEmulation R₁ S e) :
    IsStepEmulation R₁ S.StepRel e :=
  fun a a' h => let ⟨hstep, hdom⟩ := he a a' h; ⟨hdom, hstep⟩

/-- Exact step emulations map multi-step `R₁`-reachability to exact reachability in `S`. -/
theorem IsExactStepEmulation.reaches {α : Type u} {β : Type v} {R₁ : α → α → Prop}
    {S : DiscreteMap β} {e : α → β} (he : IsExactStepEmulation R₁ S e) {a a' : α}
    (h : Relation.ReflTransGen R₁ a a') : S.Reaches (e a) (e a') :=
  he.isStepEmulation.reflTransGen h

/-- Exact step emulations commute with `n`-step paths: `S.step^[n] (e (p 0)) = e (p (Fin.last n))`
along any length-`n` `R₁`-path `p`. -/
theorem IsExactStepEmulation.iterate {α : Type u} {β : Type v} {R₁ : α → α → Prop}
    {S : DiscreteMap β} {e : α → β} (he : IsExactStepEmulation R₁ S e) :
    ∀ (n : ℕ) (p : Fin (n + 1) → α), (∀ i : Fin n, R₁ (p i.castSucc) (p i.succ)) →
      S.step^[n] (e (p 0)) = e (p (Fin.last n))
  | 0, p, _ => by simp
  | n + 1, p, hp => by
    rw [Function.iterate_succ_apply']
    have hprev := he.iterate n (fun i => p i.castSucc) (fun i => hp i.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    change S.step (S.step^[n] (e (p 0))) = e (p (Fin.last (n + 1)))
    rw [hprev]
    simpa [Fin.succ_last] using (he _ _ (hp (Fin.last n))).1

end DiscreteMaps

/-! ### 3. Metric and Euclidean Perturbed Reachability -/

section PerturbedReachability

namespace DiscreteMap

section PseudoMetric

variable {α : Type*} [PseudoMetricSpace α] (S : DiscreteMap α)

/-- One-step `ε`-perturbed transition: `x ∈ S.stepDom`, `y ∈ S.domain`, `dist y (S.step x) < ε`. -/
def PerturbedStep (ε : ℝ) (x y : α) : Prop :=
  x ∈ S.stepDom ∧ y ∈ S.domain ∧ dist y (S.step x) < ε

theorem perturbedStep_def (ε : ℝ) :
    S.PerturbedStep ε = fun x y => x ∈ S.stepDom ∧ y ∈ S.domain ∧ dist y (S.step x) < ε := by rfl

@[simp, grind =]
theorem perturbedStep_iff {ε : ℝ} {x y : α} :
    S.PerturbedStep ε x y ↔ x ∈ S.stepDom ∧ y ∈ S.domain ∧ dist y (S.step x) < ε := by rfl

/-- Multi-step `ε`-perturbed reachability relation. -/
def PerturbedReaches (ε : ℝ) : α → α → Prop := Relation.ReflTransGen (S.PerturbedStep ε)

theorem perturbedReaches_def (ε : ℝ) :
    S.PerturbedReaches ε = Relation.ReflTransGen (S.PerturbedStep ε) := by rfl

theorem perturbedReaches_iff {ε : ℝ} {x y : α} :
    S.PerturbedReaches ε x y ↔ Relation.ReflTransGen (S.PerturbedStep ε) x y := by rfl

@[simp]
theorem perturbedReaches_refl (ε : ℝ) (x : α) : S.PerturbedReaches ε x x :=
  Relation.ReflTransGen.refl

theorem perturbedReaches_trans {ε : ℝ} {x y z : α} (hxy : S.PerturbedReaches ε x y)
    (hyz : S.PerturbedReaches ε y z) : S.PerturbedReaches ε x z :=
  Relation.ReflTransGen.trans hxy hyz

/-- The set of all states `ε`-perturbed reachable from `x`. -/
def perturbedReachSet (ε : ℝ) (x : α) : Set α := {y | S.PerturbedReaches ε x y}

theorem perturbedReachSet_def (ε : ℝ) (x : α) :
    S.perturbedReachSet ε x = {y | S.PerturbedReaches ε x y} := by rfl

@[simp, grind =]
theorem mem_perturbedReachSet_iff {ε : ℝ} {x y : α} :
    y ∈ S.perturbedReachSet ε x ↔ S.PerturbedReaches ε x y := by rfl

/-- Limit perturbed reachability (`ω`-reachability): `ε`-perturbed reachable for all `ε > 0`. -/
def OmegaReaches (x y : α) : Prop := ∀ ε > 0, S.PerturbedReaches ε x y

theorem omegaReaches_def : S.OmegaReaches = fun x y => ∀ ε > 0, S.PerturbedReaches ε x y := by rfl

theorem omegaReaches_iff {x y : α} : S.OmegaReaches x y ↔ ∀ ε > 0, S.PerturbedReaches ε x y := by
  rfl

/-- The set of all states `ω`-reachable from `x`. -/
def omegaReachSet (x : α) : Set α := {y | S.OmegaReaches x y}

theorem omegaReachSet_def (x : α) : S.omegaReachSet x = {y | S.OmegaReaches x y} := by rfl

@[simp, grind =]
theorem mem_omegaReachSet_iff {x y : α} : y ∈ S.omegaReachSet x ↔ S.OmegaReaches x y := by rfl

/-- Dyadic `2^(-n)`-perturbed reachability predicate. -/
def dyadicPerturbedReaches (n : ℕ) (x y : α) : Prop :=
  S.PerturbedReaches ((2 : ℝ) ^ (-(n : ℤ))) x y

theorem dyadicPerturbedReaches_def (n : ℕ) :
    S.dyadicPerturbedReaches n = S.PerturbedReaches ((2 : ℝ) ^ (-(n : ℤ))) := by rfl

theorem dyadicPerturbedReaches_iff {n : ℕ} {x y : α} :
    S.dyadicPerturbedReaches n x y ↔ S.PerturbedReaches ((2 : ℝ) ^ (-(n : ℤ))) x y := by rfl

/-- Robustness on `A`: exact reachability and `ω`-reachability agree on all pairs in `A`. -/
def IsRobustOn (A : Set α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, S.OmegaReaches x y ↔ S.Reaches x y

theorem isRobustOn_def (A : Set α) :
    S.IsRobustOn A = (∀ x ∈ A, ∀ y ∈ A, S.OmegaReaches x y ↔ S.Reaches x y) := by rfl

theorem isRobustOn_iff {A : Set α} :
    S.IsRobustOn A ↔ ∀ x ∈ A, ∀ y ∈ A, S.OmegaReaches x y ↔ S.Reaches x y := by rfl

theorem stepRel_imp_perturbedStep {ε : ℝ} (hε : 0 < ε) {x y : α} (h : S.StepRel x y) :
    S.PerturbedStep ε x y := by
  rcases h with ⟨hdom, rfl⟩
  exact ⟨hdom, S.mapsTo hdom, by simpa using hε⟩

theorem perturbedStep_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {x y : α}
    (h : S.PerturbedStep ε₁ x y) : S.PerturbedStep ε₂ x y :=
  ⟨h.1, h.2.1, lt_of_lt_of_le h.2.2 hε⟩

theorem perturbedReaches_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {x y : α}
    (h : S.PerturbedReaches ε₁ x y) : S.PerturbedReaches ε₂ x y :=
  IsStepEmulation.reflTransGen (e := id) (fun _ _ hs => S.perturbedStep_mono hε hs) h

theorem reaches_imp_perturbedReaches {ε : ℝ} (hε : 0 < ε) {x y : α} (h : S.Reaches x y) :
    S.PerturbedReaches ε x y :=
  IsStepEmulation.reflTransGen (e := id) (fun _ _ hs => S.stepRel_imp_perturbedStep hε hs) h

theorem reaches_imp_omegaReaches {x y : α} (h : S.Reaches x y) : S.OmegaReaches x y :=
  fun _ hε => S.reaches_imp_perturbedReaches hε h

theorem omegaReaches_imp_perturbedReaches {ε : ℝ} (hε : 0 < ε) {x y : α}
    (h : S.OmegaReaches x y) : S.PerturbedReaches ε x y := h ε hε

/-- `ω`-reachability is equivalent to dyadic `2^(-n)`-perturbed reachability for all `n : ℕ`. -/
theorem omegaReaches_iff_forall_dyadic {x y : α} :
    S.OmegaReaches x y ↔ ∀ n : ℕ, S.dyadicPerturbedReaches n x y := by
  constructor
  · intro h n
    exact h ((2 : ℝ) ^ (-(n : ℤ))) (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
  · intro h ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    have hpow : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 2 : ℝ) ^ n := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    exact S.perturbedReaches_mono (hpow ▸ hn.le) (h n)

theorem perturbedReaches_subset_domain {ε : ℝ} {x y : α} (hx : x ∈ S.domain)
    (hxy : S.PerturbedReaches ε x y) : y ∈ S.domain := by
  induction hxy with
  | refl => exact hx
  | tail _ hstep _ => exact hstep.2.1

/-- One-step `ε`-perturbed image of a set `R`. -/
def perturbedStepImage (ε : ℝ) (R : Set α) : Set α := {y | ∃ x ∈ R, S.PerturbedStep ε x y}

theorem perturbedStepImage_def (ε : ℝ) (R : Set α) :
    S.perturbedStepImage ε R = {y | ∃ x ∈ R, S.PerturbedStep ε x y} := by rfl

@[simp, grind =]
theorem mem_perturbedStepImage_iff {ε : ℝ} {R : Set α} {y : α} :
    y ∈ S.perturbedStepImage ε R ↔ ∃ x ∈ R, S.PerturbedStep ε x y := by rfl

/-- Least perturbed-invariant set characterization of `S.perturbedReachSet ε x`. -/
theorem perturbedReachSet_least_invariant (ε : ℝ) (x : α) :
    x ∈ S.perturbedReachSet ε x ∧
      S.perturbedStepImage ε (S.perturbedReachSet ε x) ⊆ S.perturbedReachSet ε x ∧
      ∀ R : Set α, x ∈ R → S.perturbedStepImage ε R ⊆ R → S.perturbedReachSet ε x ⊆ R := by
  refine ⟨S.perturbedReaches_refl ε x, ?_, ?_⟩
  · intro y ⟨u, hu, hstep⟩
    exact Relation.ReflTransGen.tail hu hstep
  · intro R hx hinv y hy
    induction hy with
    | refl => exact hx
    | tail _ hstep ih => exact hinv ⟨_, ih, hstep⟩

/-- A set `R` is `ε`-rejecting for `y` if `R ⊆ S.domain`, `R` is closed under `ε`-perturbed steps,
and `y ∉ R`. -/
def IsEpsRejecting (ε : ℝ) (y : α) (R : Set α) : Prop :=
  R ⊆ S.domain ∧ S.perturbedStepImage ε R ⊆ R ∧ y ∉ R

theorem isEpsRejecting_def (ε : ℝ) (y : α) (R : Set α) :
    S.IsEpsRejecting ε y R = (R ⊆ S.domain ∧ S.perturbedStepImage ε R ⊆ R ∧ y ∉ R) := by rfl

theorem isEpsRejecting_iff {ε : ℝ} {y : α} {R : Set α} :
    S.IsEpsRejecting ε y R ↔ R ⊆ S.domain ∧ S.perturbedStepImage ε R ⊆ R ∧ y ∉ R := by rfl

/-- `y` is `ε`-far from `x` if some `ε`-rejecting set for `y` contains `x`. -/
def IsEpsFar (ε : ℝ) (x y : α) : Prop := ∃ R : Set α, x ∈ R ∧ S.IsEpsRejecting ε y R

theorem isEpsFar_def (ε : ℝ) (x y : α) :
    S.IsEpsFar ε x y = (∃ R : Set α, x ∈ R ∧ S.IsEpsRejecting ε y R) := by rfl

theorem isEpsFar_iff {ε : ℝ} {x y : α} :
    S.IsEpsFar ε x y ↔ ∃ R : Set α, x ∈ R ∧ S.IsEpsRejecting ε y R := by rfl

/-- A map is eventually decisional on `A` if every `x, y ∈ A` either admits an exact path from
`x` to `y` or reaches some `ε`-rejecting set for `y` (`ε > 0`). -/
def IsEventuallyDecisionalOn (A : Set α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A,
    S.Reaches x y ∨ ∃ ε > 0, ∃ R : Set α, S.IsEpsRejecting ε y R ∧ ∃ z ∈ R, S.Reaches x z

theorem isEventuallyDecisionalOn_def (A : Set α) :
    S.IsEventuallyDecisionalOn A =
      (∀ x ∈ A, ∀ y ∈ A, S.Reaches x y ∨
        ∃ ε > 0, ∃ R : Set α, S.IsEpsRejecting ε y R ∧ ∃ z ∈ R, S.Reaches x z) := by rfl

theorem isEventuallyDecisionalOn_iff {A : Set α} :
    S.IsEventuallyDecisionalOn A ↔
      ∀ x ∈ A, ∀ y ∈ A, S.Reaches x y ∨
        ∃ ε > 0, ∃ R : Set α, S.IsEpsRejecting ε y R ∧ ∃ z ∈ R, S.Reaches x z := by rfl

/-- Duality between `ε`-farness and non-reachability under `ε`-perturbations on `S.domain`. -/
theorem isEpsFar_iff_not_perturbedReaches {ε : ℝ} {x y : α} (hx : x ∈ S.domain) :
    S.IsEpsFar ε x y ↔ ¬ S.PerturbedReaches ε x y := by
  constructor
  · rintro ⟨R, hxR, _, hinv, hyR⟩ hreach
    exact hyR ((S.perturbedReachSet_least_invariant ε x).2.2 R hxR hinv hreach)
  · intro hnot
    refine ⟨S.perturbedReachSet ε x, S.perturbedReaches_refl ε x,
      fun _ hz => S.perturbedReaches_subset_domain hx hz,
      (S.perturbedReachSet_least_invariant ε x).2.1, hnot⟩

/-- Robustness on `A ⊆ S.domain` is equivalent to every pair in `A` being either exactly
reachable or `ε`-far for some `ε > 0`. -/
theorem isRobustOn_iff_reaches_or_epsFar {A : Set α} (hA : A ⊆ S.domain) :
    S.IsRobustOn A ↔ ∀ x ∈ A, ∀ y ∈ A, S.Reaches x y ∨ ∃ ε > 0, S.IsEpsFar ε x y := by
  constructor
  · intro hR x hx y hy
    by_cases hreach : S.Reaches x y
    · exact Or.inl hreach
    · right
      have hnot : ¬ S.OmegaReaches x y := fun hω => hreach ((hR x hx y hy).mp hω)
      simp only [OmegaReaches, not_forall] at hnot
      rcases hnot with ⟨ε, hε, hnotp⟩
      exact ⟨ε, hε, (S.isEpsFar_iff_not_perturbedReaches (hA hx)).mpr hnotp⟩
  · intro h x hx y hy
    constructor
    · intro hω
      rcases h x hx y hy with hreach | ⟨ε, hε, hfar⟩
      · exact hreach
      · exact ((S.isEpsFar_iff_not_perturbedReaches (hA hx)).mp hfar (hω ε hε)).elim
    · exact S.reaches_imp_omegaReaches

/-- Every map that is robust on `A ⊆ S.domain` is eventually decisional on `A`. -/
theorem isRobustOn_imp_eventuallyDecisionalOn {A : Set α} (hA : A ⊆ S.domain)
    (hR : S.IsRobustOn A) : S.IsEventuallyDecisionalOn A := by
  intro x hx y hy
  rcases (S.isRobustOn_iff_reaches_or_epsFar hA).mp hR x hx y hy with
    hreach | ⟨ε, hε, R, hxR, hrej⟩
  · exact Or.inl hreach
  · exact Or.inr ⟨ε, hε, R, hrej, x, hxR, S.reaches_refl x⟩

end PseudoMetric

section MetricClosure

variable {α : Type*} [MetricSpace α] (S : DiscreteMap α)

/-- Closure sandwich lemma: on a closed domain, `closure (S.perturbedReachSet ε₂ x)` is contained
in `S.perturbedReachSet ε₁ x` whenever `ε₂ < ε₁`. -/
theorem closure_perturbedReachSet_subset (hdom : IsClosed S.domain) {ε₁ ε₂ : ℝ} (hε : ε₂ < ε₁)
    (x : α) : closure (S.perturbedReachSet ε₂ x) ⊆ S.perturbedReachSet ε₁ x := by
  let T : Set α := {y | Relation.TransGen (S.PerturbedStep ε₂) x y}
  have hsplit : S.perturbedReachSet ε₂ x = {x} ∪ T := by
    ext y
    simp only [mem_perturbedReachSet_iff, perturbedReaches_iff, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, T]
    constructor
    · intro h
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with rfl | ht
      · exact Or.inl rfl
      · exact Or.inr ht
    · rintro (rfl | ht)
      · exact Relation.ReflTransGen.refl
      · exact ht.to_reflTransGen
  rw [hsplit, closure_union, closure_singleton]
  intro z hz
  rcases hz with hzx | hzT
  · rw [Set.mem_singleton_iff.mp hzx]
    exact S.perturbedReaches_refl ε₁ x
  · have hTdom : T ⊆ S.domain := by
      intro y hy
      cases hy with
      | single hstep => exact hstep.2.1
      | tail _ hstep => exact hstep.2.1
    have hzdom : z ∈ S.domain := hdom.closure_subset_iff.mpr hTdom hzT
    obtain ⟨y, hyT, hzy⟩ := Metric.mem_closure_iff.mp hzT (ε₁ - ε₂) (sub_pos.mpr hε)
    cases hyT with
    | single hstep =>
      refine Relation.ReflTransGen.single ⟨hstep.1, hzdom, ?_⟩
      calc
        dist z (S.step x) ≤ dist z y + dist y (S.step x) := dist_triangle z y (S.step x)
        _ < (ε₁ - ε₂) + ε₂ := add_lt_add hzy hstep.2.2
        _ = ε₁ := sub_add_cancel ε₁ ε₂
    | @tail u _ hxu huy =>
      refine Relation.ReflTransGen.tail
        (S.perturbedReaches_mono hε.le hxu.to_reflTransGen) ⟨huy.1, hzdom, ?_⟩
      calc
        dist z (S.step u) ≤ dist z y + dist y (S.step u) := dist_triangle z y (S.step u)
        _ < (ε₁ - ε₂) + ε₂ := add_lt_add hzy huy.2.2
        _ = ε₁ := sub_add_cancel ε₁ ε₂

/-- On a closed domain, `S.omegaReachSet x` equals `⋂ ε > 0, closure (S.perturbedReachSet ε x)`. -/
theorem omegaReachSet_eq_iInter_closure (hdom : IsClosed S.domain) (x : α) :
    S.omegaReachSet x = ⋂ (ε : ℝ) (_ : 0 < ε), closure (S.perturbedReachSet ε x) := by
  ext y
  simp only [mem_omegaReachSet_iff, omegaReaches_iff, Set.mem_iInter]
  constructor
  · intro hy ε hε
    exact subset_closure (hy ε hε)
  · intro hy ε hε
    exact S.closure_perturbedReachSet_subset hdom (half_lt_self hε) x (hy (ε / 2) (half_pos hε))

/-- On a closed domain in a metric space, every `ω`-reachability set is closed. -/
theorem isClosed_omegaReachSet (hdom : IsClosed S.domain) (x : α) :
    IsClosed (S.omegaReachSet x) := by
  rw [S.omegaReachSet_eq_iInter_closure hdom x]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure

end MetricClosure

/-! ### 4. Closed-Ball Reachability -/

section ClosedBall

variable {α : Type*} [PseudoMetricSpace α] (S : DiscreteMap α)

/-- Exact reachability from `x` into `Metric.closedBall y η`. -/
def ClosedBallReaches (x y : α) (η : ℝ) : Prop :=
  ∃ z ∈ Metric.closedBall y η, S.Reaches x z

theorem closedBallReaches_def (x y : α) (η : ℝ) :
    S.ClosedBallReaches x y η = (∃ z ∈ Metric.closedBall y η, S.Reaches x z) := by rfl

theorem closedBallReaches_iff {x y : α} {η : ℝ} :
    S.ClosedBallReaches x y η ↔ ∃ z ∈ Metric.closedBall y η, S.Reaches x z := by rfl

/-- `ε`-perturbed reachability from `x` into `Metric.closedBall y η`. -/
def PerturbedClosedBallReaches (ε : ℝ) (x y : α) (η : ℝ) : Prop :=
  ∃ z ∈ Metric.closedBall y η, S.PerturbedReaches ε x z

theorem perturbedClosedBallReaches_def (ε : ℝ) (x y : α) (η : ℝ) :
    S.PerturbedClosedBallReaches ε x y η =
      (∃ z ∈ Metric.closedBall y η, S.PerturbedReaches ε x z) := by rfl

theorem perturbedClosedBallReaches_iff {ε : ℝ} {x y : α} {η : ℝ} :
    S.PerturbedClosedBallReaches ε x y η ↔
      ∃ z ∈ Metric.closedBall y η, S.PerturbedReaches ε x z := by rfl

/-- `ω`-perturbed closed-ball reachability from `x` into `Metric.closedBall y η`. -/
def OmegaClosedBallReaches (x y : α) (η : ℝ) : Prop :=
  ∀ ε > 0, S.PerturbedClosedBallReaches ε x y η

theorem omegaClosedBallReaches_def (x y : α) (η : ℝ) :
    S.OmegaClosedBallReaches x y η = (∀ ε > 0, S.PerturbedClosedBallReaches ε x y η) := by rfl

theorem omegaClosedBallReaches_iff {x y : α} {η : ℝ} :
    S.OmegaClosedBallReaches x y η ↔ ∀ ε > 0, S.PerturbedClosedBallReaches ε x y η := by rfl

theorem closedBallReaches_imp_omegaClosedBallReaches {x y : α} {η : ℝ}
    (h : S.ClosedBallReaches x y η) : S.OmegaClosedBallReaches x y η := by
  rcases h with ⟨z, hz, hreach⟩
  exact fun ε hε => ⟨z, hz, S.reaches_imp_perturbedReaches hε hreach⟩

theorem omegaClosedBallReaches_imp_perturbedClosedBallReaches {ε : ℝ} (hε : 0 < ε)
    {x y : α} {η : ℝ} (h : S.OmegaClosedBallReaches x y η) :
    S.PerturbedClosedBallReaches ε x y η := h ε hε

theorem perturbedClosedBallReaches_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {x y : α} {η : ℝ}
    (h : S.PerturbedClosedBallReaches ε₁ x y η) : S.PerturbedClosedBallReaches ε₂ x y η := by
  rcases h with ⟨z, hz, hreach⟩
  exact ⟨z, hz, S.perturbedReaches_mono hε hreach⟩

theorem perturbedClosedBallReaches_mono_radius {ε : ℝ} {x y : α} {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂)
    (h : S.PerturbedClosedBallReaches ε x y η₁) : S.PerturbedClosedBallReaches ε x y η₂ := by
  rcases h with ⟨z, hz, hreach⟩
  exact ⟨z, Metric.closedBall_subset_closedBall hη hz, hreach⟩

end ClosedBall

end DiscreteMap

end PerturbedReachability

/-! ### 5. Rational Maps and Piecewise Affine Maps (PAMs) -/

section PiecewiseAffine

/-- A discrete map on `Fin d → ℝ` is rational if `S.step` maps rational points in `S.stepDom`
to rational points. -/
def DiscreteMap.IsRational {d : ℕ} (S : DiscreteMap (Fin d → ℝ)) : Prop :=
  ∀ x : Fin d → ℚ, (fun i => (x i : ℝ)) ∈ S.stepDom →
    ∃ y : Fin d → ℚ, S.step (fun i => (x i : ℝ)) = fun i => (y i : ℝ)

theorem DiscreteMap.isRational_def {d : ℕ} (S : DiscreteMap (Fin d → ℝ)) :
    S.IsRational =
      (∀ x : Fin d → ℚ, (fun i => (x i : ℝ)) ∈ S.stepDom →
        ∃ y : Fin d → ℚ, S.step (fun i => (x i : ℝ)) = fun i => (y i : ℝ)) := by rfl

theorem DiscreteMap.isRational_iff {d : ℕ} {S : DiscreteMap (Fin d → ℝ)} :
    S.IsRational ↔
      ∀ x : Fin d → ℚ, (fun i => (x i : ℝ)) ∈ S.stepDom →
        ∃ y : Fin d → ℚ, S.step (fun i => (x i : ℝ)) = fun i => (y i : ℝ) := by rfl

/-- A rational half-space in `ℝ^d`, strict (`<`) or non-strict (`≤`), specified by rational
coefficients and a rational bound. -/
structure RationalHalfSpace (d : ℕ) where
  /-- Rational linear functional coefficients. -/
  coeffs : Fin d → ℚ
  /-- Rational upper bound. -/
  bound : ℚ
  /-- Whether the inequality is strict (`true`) or non-strict (`false`). -/
  strict : Bool

namespace RationalHalfSpace

/-- Subset of `Fin d → ℝ` cut out by a rational half-space. -/
def toSet {d : ℕ} (H : RationalHalfSpace d) : Set (Fin d → ℝ) :=
  if H.strict then
    {x | ∑ i, (H.coeffs i : ℝ) * x i < (H.bound : ℝ)}
  else
    {x | ∑ i, (H.coeffs i : ℝ) * x i ≤ (H.bound : ℝ)}

theorem toSet_def {d : ℕ} (H : RationalHalfSpace d) :
    H.toSet =
      if H.strict then
        {x | ∑ i, (H.coeffs i : ℝ) * x i < (H.bound : ℝ)}
      else
        {x | ∑ i, (H.coeffs i : ℝ) * x i ≤ (H.bound : ℝ)} := by rfl

@[simp, grind =]
theorem mem_toSet_of_strict_true {d : ℕ} {H : RationalHalfSpace d} (h : H.strict = true)
    {x : Fin d → ℝ} : x ∈ H.toSet ↔ ∑ i, (H.coeffs i : ℝ) * x i < (H.bound : ℝ) := by
  simp [toSet, h]

@[simp, grind =]
theorem mem_toSet_of_strict_false {d : ℕ} {H : RationalHalfSpace d} (h : H.strict = false)
    {x : Fin d → ℝ} : x ∈ H.toSet ↔ ∑ i, (H.coeffs i : ℝ) * x i ≤ (H.bound : ℝ) := by
  simp [toSet, h]

/-- Every rational half-space is convex. -/
theorem convex_toSet {d : ℕ} (H : RationalHalfSpace d) : Convex ℝ H.toSet := by
  intro x hx y hy a b ha hb hab
  have hlin :
      ∑ i, (H.coeffs i : ℝ) * (a • x + b • y) i =
        a * (∑ i, (H.coeffs i : ℝ) * x i) + b * (∑ i, (H.coeffs i : ℝ) * y i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hbound : a * (H.bound : ℝ) + b * (H.bound : ℝ) = (H.bound : ℝ) := by
    rw [← add_mul, hab, one_mul]
  cases hst : H.strict with
  | true =>
    rw [mem_toSet_of_strict_true hst] at hx hy ⊢
    rw [hlin]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy
    · have h1 := mul_lt_mul_of_pos_left hx ha'
      have h2 := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  | false =>
    rw [mem_toSet_of_strict_false hst] at hx hy ⊢
    rw [hlin]
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    linarith

end RationalHalfSpace

/-- A subset of `Fin d → ℝ` is a rational polyhedron if it is a finite intersection of rational
half-spaces. -/
def IsRationalPolyhedron {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  ∃ hs : List (RationalHalfSpace d), P = ⋂ h ∈ hs, h.toSet

theorem isRationalPolyhedron_def {d : ℕ} (P : Set (Fin d → ℝ)) :
    IsRationalPolyhedron P = (∃ hs : List (RationalHalfSpace d), P = ⋂ h ∈ hs, h.toSet) := by rfl

theorem isRationalPolyhedron_iff {d : ℕ} {P : Set (Fin d → ℝ)} :
    IsRationalPolyhedron P ↔ ∃ hs : List (RationalHalfSpace d), P = ⋂ h ∈ hs, h.toSet := by rfl

/-- Every rational polyhedron is convex. -/
theorem IsRationalPolyhedron.convex {d : ℕ} {P : Set (Fin d → ℝ)} (hP : IsRationalPolyhedron P) :
    Convex ℝ P := by
  rcases hP with ⟨hs, rfl⟩
  exact convex_iInter fun h => convex_iInter fun _ => h.convex_toSet

/-- A piecewise affine map (PAM) on `Fin d → ℝ` with `N` pairwise disjoint rational polyhedral
regions and rational affine pieces. -/
structure PiecewiseAffineMap (d N : ℕ) where
  /-- Ambient state domain. -/
  domain : Set (Fin d → ℝ)
  /-- Family of `N` polyhedral regions. -/
  regions : Fin N → Set (Fin d → ℝ)
  /-- Each region is contained in `domain`. -/
  regions_subset : ∀ i, regions i ⊆ domain
  /-- Each region is a rational polyhedron. -/
  regions_polyhedron : ∀ i, IsRationalPolyhedron (regions i)
  /-- Distinct regions are pairwise disjoint. -/
  regions_disjoint : Pairwise (fun i j => Disjoint (regions i) (regions j))
  /-- Rational linear matrix on each region. -/
  matrix : Fin N → Matrix (Fin d) (Fin d) ℚ
  /-- Rational offset on each region. -/
  offset : Fin N → (Fin d → ℚ)
  /-- Each affine piece maps its region into `domain`. -/
  mapsTo : ∀ i x, x ∈ regions i →
    (fun r => ∑ c, (matrix i r c : ℝ) * x c + (offset i r : ℝ)) ∈ domain

namespace PiecewiseAffineMap

/-- The `i`-th affine branch of a piecewise affine map. -/
def affinePiece {d N : ℕ} (P : PiecewiseAffineMap d N) (i : Fin N) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun r => ∑ c, (P.matrix i r c : ℝ) * x c + (P.offset i r : ℝ)

theorem affinePiece_def {d N : ℕ} (P : PiecewiseAffineMap d N) (i : Fin N) :
    P.affinePiece i = fun x r => ∑ c, (P.matrix i r c : ℝ) * x c + (P.offset i r : ℝ) := by rfl

@[simp, grind =]
theorem affinePiece_apply {d N : ℕ} (P : PiecewiseAffineMap d N) (i : Fin N)
    (x : Fin d → ℝ) (r : Fin d) :
    P.affinePiece i x r = ∑ c, (P.matrix i r c : ℝ) * x c + (P.offset i r : ℝ) := by rfl

/-- Underlying discrete-time map of a piecewise affine map. -/
noncomputable def toDiscreteMap {d N : ℕ} (P : PiecewiseAffineMap d N) :
    DiscreteMap (Fin d → ℝ) where
  domain := P.domain
  stepDom := ⋃ i, P.regions i
  stepDom_subset := Set.iUnion_subset P.regions_subset
  step x := by
    classical
    exact if h : ∃ i, x ∈ P.regions i then
      fun r => ∑ c, (P.matrix (Classical.choose h) r c : ℝ) * x c +
        (P.offset (Classical.choose h) r : ℝ)
    else x
  mapsTo x hx := by
    classical
    have hex : ∃ i, x ∈ P.regions i := Set.mem_iUnion.mp hx
    simpa [hex] using P.mapsTo (Classical.choose hex) x (Classical.choose_spec hex)

@[simp, grind =]
theorem toDiscreteMap_domain {d N : ℕ} (P : PiecewiseAffineMap d N) :
    P.toDiscreteMap.domain = P.domain := by rfl

@[simp, grind =]
theorem toDiscreteMap_stepDom {d N : ℕ} (P : PiecewiseAffineMap d N) :
    P.toDiscreteMap.stepDom = ⋃ i, P.regions i := by rfl

/-- On each region `P.regions i`, `P.toDiscreteMap.step` agrees with the `i`-th affine piece. -/
theorem toDiscreteMap_step_of_mem {d N : ℕ} (P : PiecewiseAffineMap d N) {i : Fin N}
    {x : Fin d → ℝ} (hx : x ∈ P.regions i) :
    P.toDiscreteMap.step x = fun r => ∑ c, (P.matrix i r c : ℝ) * x c + (P.offset i r : ℝ) := by
  classical
  have hex : ∃ j, x ∈ P.regions j := ⟨i, hx⟩
  change (if h : ∃ j, x ∈ P.regions j then
    fun r => ∑ c, (P.matrix (Classical.choose h) r c : ℝ) * x c +
      (P.offset (Classical.choose h) r : ℝ)
    else x) = _
  simp only [hex, ↓reduceDIte]
  have hchoose : Classical.choose hex = i := by
    by_contra hne
    exact Set.disjoint_left.mp (P.regions_disjoint hne) (Classical.choose_spec hex) hx
  rw [hchoose]

/-- Every piecewise affine map defines a rational discrete map. -/
theorem toDiscreteMap_isRational {d N : ℕ} (P : PiecewiseAffineMap d N) :
    P.toDiscreteMap.IsRational := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
  refine ⟨fun r => ∑ c, P.matrix i r c * x c + P.offset i r, ?_⟩
  rw [P.toDiscreteMap_step_of_mem hxi]
  ext r
  push_cast
  rfl

/-- Each affine piece of a PAM is globally Lipschitz on its region with constant given by the
maximum row `ℓ₁`-norm of `P.matrix i`. -/
theorem lipschitzOn_region {d N : ℕ} (P : PiecewiseAffineMap d N) (i : Fin N) :
    LipschitzOnWith (Finset.univ.sup fun r => ∑ c, ‖(P.matrix i r c : ℝ)‖₊)
      P.toDiscreteMap.step (P.regions i) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [P.toDiscreteMap_step_of_mem hx, P.toDiscreteMap_step_of_mem hy]
  set K : ℝ≥0 := Finset.univ.sup fun r => ∑ c, ‖(P.matrix i r c : ℝ)‖₊
  rw [dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)]
  intro r
  have hsub :
      (∑ c, (P.matrix i r c : ℝ) * x c + (P.offset i r : ℝ)) -
        (∑ c, (P.matrix i r c : ℝ) * y c + (P.offset i r : ℝ)) =
        ∑ c, (P.matrix i r c : ℝ) * (x c - y c) := by
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [Real.dist_eq, hsub]
  have hleK : (∑ c, ‖(P.matrix i r c : ℝ)‖₊ : ℝ≥0) ≤ K :=
    Finset.le_sup (f := fun r => ∑ c, ‖(P.matrix i r c : ℝ)‖₊) (Finset.mem_univ r)
  have hleK' : ∑ c, |(P.matrix i r c : ℝ)| ≤ (K : ℝ) := by
    simpa only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hleK
  calc
    |∑ c, (P.matrix i r c : ℝ) * (x c - y c)|
      ≤ ∑ c, |(P.matrix i r c : ℝ) * (x c - y c)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c, |(P.matrix i r c : ℝ)| * |x c - y c| :=
        Finset.sum_congr rfl fun c _ => abs_mul _ _
    _ ≤ ∑ c, |(P.matrix i r c : ℝ)| * dist x y :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
          (by simpa [Real.dist_eq] using dist_le_pi_dist x y c) (abs_nonneg _)
    _ = (∑ c, |(P.matrix i r c : ℝ)|) * dist x y := (Finset.sum_mul _ _ _).symm
    _ ≤ (K : ℝ) * dist x y := mul_le_mul_of_nonneg_right hleK' dist_nonneg

end PiecewiseAffineMap

end PiecewiseAffine

/-! ### 6. Trajectory Length, Continuous Vector Fields, and Hybrid Flows -/

section TrajectoryContinuousHybrid

universe u v

namespace DiscreteMap

/-- A finite list of states is a valid trajectory of `S` if consecutive pairs satisfy
`S.StepRel`. -/
def IsFiniteTraj {α : Type u} (S : DiscreteMap α) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => S.StepRel x y ∧ S.IsFiniteTraj (y :: rest)

@[simp, grind =]
theorem isFiniteTraj_nil {α : Type u} (S : DiscreteMap α) : S.IsFiniteTraj [] ↔ True := by rfl

@[simp, grind =]
theorem isFiniteTraj_singleton {α : Type u} (S : DiscreteMap α) (x : α) :
    S.IsFiniteTraj [x] ↔ True := by rfl

@[simp, grind =]
theorem isFiniteTraj_cons_cons {α : Type u} (S : DiscreteMap α) (x y : α) (rest : List α) :
    S.IsFiniteTraj (x :: y :: rest) ↔ S.StepRel x y ∧ S.IsFiniteTraj (y :: rest) := by rfl

/-- Every finite trajectory from `x` to `y` witnesses exact reachability `S.Reaches x y`. -/
theorem isFiniteTraj_imp_reaches {α : Type u} (S : DiscreteMap α) :
    ∀ {tr : List α} {x y : α},
      tr.head? = some x → tr.getLast? = some y → S.IsFiniteTraj tr → S.Reaches x y
  | [], _, _, hhead, _, _ => by simp at hhead
  | [a], x, y, hhead, hlast, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    exact S.reaches_refl a
  | a :: b :: rest, x, y, hhead, hlast, htr => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hlast' : (b :: rest).getLast? = some y := by simpa using hlast
    exact Relation.ReflTransGen.head htr.1 (S.isFiniteTraj_imp_reaches rfl hlast' htr.2)

end DiscreteMap

/-- Total length of a finite trajectory with respect to a step-cost function `δ : α → α → ℝ`. -/
def trajLength {α : Type u} (δ : α → α → ℝ) : List α → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => δ x y + trajLength δ (y :: rest)

@[simp, grind =]
theorem trajLength_nil {α : Type u} (δ : α → α → ℝ) : trajLength δ [] = 0 := by rfl

@[simp, grind =]
theorem trajLength_singleton {α : Type u} (δ : α → α → ℝ) (x : α) : trajLength δ [x] = 0 := by rfl

@[simp, grind =]
theorem trajLength_cons_cons {α : Type u} (δ : α → α → ℝ) (x y : α) (rest : List α) :
    trajLength δ (x :: y :: rest) = δ x y + trajLength δ (y :: rest) := by rfl

namespace DiscreteMap

variable {α : Type u} (S : DiscreteMap α)

/-- Length-bounded exact reachability: there is a finite trajectory from `x` to `y` of `δ`-length
at most `L`. -/
def LengthReaches (δ : α → α → ℝ) (L : ℝ) (x y : α) : Prop :=
  ∃ tr : List α,
    tr.head? = some x ∧ tr.getLast? = some y ∧ S.IsFiniteTraj tr ∧ trajLength δ tr ≤ L

theorem lengthReaches_def (δ : α → α → ℝ) (L : ℝ) (x y : α) :
    S.LengthReaches δ L x y =
      (∃ tr : List α,
        tr.head? = some x ∧ tr.getLast? = some y ∧ S.IsFiniteTraj tr ∧ trajLength δ tr ≤ L) := by
  rfl

theorem lengthReaches_iff {δ : α → α → ℝ} {L : ℝ} {x y : α} :
    S.LengthReaches δ L x y ↔
      ∃ tr : List α,
        tr.head? = some x ∧ tr.getLast? = some y ∧ S.IsFiniteTraj tr ∧ trajLength δ tr ≤ L := by
  rfl

theorem lengthReaches_mono {δ : α → α → ℝ} {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) {x y : α}
    (h : S.LengthReaches δ L₁ x y) : S.LengthReaches δ L₂ x y := by
  rcases h with ⟨tr, hhead, hlast, htr, hlen⟩
  exact ⟨tr, hhead, hlast, htr, le_trans hlen hL⟩

theorem lengthReaches_imp_reaches {δ : α → α → ℝ} {L : ℝ} {x y : α}
    (h : S.LengthReaches δ L x y) : S.Reaches x y := by
  rcases h with ⟨tr, hhead, hlast, htr, _⟩
  exact S.isFiniteTraj_imp_reaches hhead hlast htr

end DiscreteMap

/-- A continuous-time autonomous vector field on a domain in `Fin d → ℝ`. -/
structure ContinuousField (d : ℕ) where
  /-- Ambient state domain. -/
  domain : Set (Fin d → ℝ)
  /-- Autonomous vector field governing right-hand derivatives. -/
  field : (Fin d → ℝ) → (Fin d → ℝ)

namespace ContinuousField

variable {d : ℕ} (S : ContinuousField d)

/-- Exact trajectory starting at `x₀`: continuous on `[0, ∞)`, staying in `S.domain`, with
right-hand derivative `S.field (ξ t)` at every `t ≥ 0`. -/
def IsTrajectory (ξ : ℝ → Fin d → ℝ) (x₀ : Fin d → ℝ) : Prop :=
  ContinuousOn ξ (Set.Ici 0) ∧ ξ 0 = x₀ ∧ (∀ t ≥ 0, ξ t ∈ S.domain) ∧
    ∀ t ≥ 0, HasDerivWithinAt ξ (S.field (ξ t)) (Set.Ici t) t

theorem isTrajectory_def (ξ : ℝ → Fin d → ℝ) (x₀ : Fin d → ℝ) :
    S.IsTrajectory ξ x₀ =
      (ContinuousOn ξ (Set.Ici 0) ∧ ξ 0 = x₀ ∧ (∀ t ≥ 0, ξ t ∈ S.domain) ∧
        ∀ t ≥ 0, HasDerivWithinAt ξ (S.field (ξ t)) (Set.Ici t) t) := by rfl

theorem isTrajectory_iff {ξ : ℝ → Fin d → ℝ} {x₀ : Fin d → ℝ} :
    S.IsTrajectory ξ x₀ ↔
      ContinuousOn ξ (Set.Ici 0) ∧ ξ 0 = x₀ ∧ (∀ t ≥ 0, ξ t ∈ S.domain) ∧
        ∀ t ≥ 0, HasDerivWithinAt ξ (S.field (ξ t)) (Set.Ici t) t := by rfl

/-- `ε`-perturbed trajectory starting at `x₀`: continuous on `[0, ∞)`, staying in `S.domain`, with
right-hand derivative within `ε` of `S.field (ξ t)` at every `t ≥ 0`. -/
def IsPerturbedTrajectory (ε : ℝ) (ξ : ℝ → Fin d → ℝ) (x₀ : Fin d → ℝ) : Prop :=
  ContinuousOn ξ (Set.Ici 0) ∧ ξ 0 = x₀ ∧ (∀ t ≥ 0, ξ t ∈ S.domain) ∧
    ∀ t ≥ 0, ∃ v, HasDerivWithinAt ξ v (Set.Ici t) t ∧ dist v (S.field (ξ t)) < ε

theorem isPerturbedTrajectory_def (ε : ℝ) (ξ : ℝ → Fin d → ℝ) (x₀ : Fin d → ℝ) :
    S.IsPerturbedTrajectory ε ξ x₀ =
      (ContinuousOn ξ (Set.Ici 0) ∧ ξ 0 = x₀ ∧ (∀ t ≥ 0, ξ t ∈ S.domain) ∧
        ∀ t ≥ 0, ∃ v, HasDerivWithinAt ξ v (Set.Ici t) t ∧ dist v (S.field (ξ t)) < ε) := by rfl

theorem isPerturbedTrajectory_iff {ε : ℝ} {ξ : ℝ → Fin d → ℝ} {x₀ : Fin d → ℝ} :
    S.IsPerturbedTrajectory ε ξ x₀ ↔
      ContinuousOn ξ (Set.Ici 0) ∧ ξ 0 = x₀ ∧ (∀ t ≥ 0, ξ t ∈ S.domain) ∧
        ∀ t ≥ 0, ∃ v, HasDerivWithinAt ξ v (Set.Ici t) t ∧ dist v (S.field (ξ t)) < ε := by rfl

/-- Exact continuous-time reachability from `x` to `y`. -/
def Reaches (x y : Fin d → ℝ) : Prop := ∃ ξ, S.IsTrajectory ξ x ∧ ∃ t ≥ 0, ξ t = y

theorem reaches_def (x y : Fin d → ℝ) :
    S.Reaches x y = (∃ ξ, S.IsTrajectory ξ x ∧ ∃ t ≥ 0, ξ t = y) := by rfl

theorem reaches_iff {x y : Fin d → ℝ} :
    S.Reaches x y ↔ ∃ ξ, S.IsTrajectory ξ x ∧ ∃ t ≥ 0, ξ t = y := by rfl

/-- `ε`-perturbed continuous-time reachability from `x` to `y`. -/
def PerturbedReaches (ε : ℝ) (x y : Fin d → ℝ) : Prop :=
  ∃ ξ, S.IsPerturbedTrajectory ε ξ x ∧ ∃ t ≥ 0, ξ t = y

theorem perturbedReaches_def (ε : ℝ) (x y : Fin d → ℝ) :
    S.PerturbedReaches ε x y = (∃ ξ, S.IsPerturbedTrajectory ε ξ x ∧ ∃ t ≥ 0, ξ t = y) := by rfl

theorem perturbedReaches_iff {ε : ℝ} {x y : Fin d → ℝ} :
    S.PerturbedReaches ε x y ↔ ∃ ξ, S.IsPerturbedTrajectory ε ξ x ∧ ∃ t ≥ 0, ξ t = y := by rfl

/-- `ω`-perturbed continuous-time reachability from `x` to `y`. -/
def OmegaReaches (x y : Fin d → ℝ) : Prop := ∀ ε > 0, S.PerturbedReaches ε x y

theorem omegaReaches_def (x y : Fin d → ℝ) :
    S.OmegaReaches x y = (∀ ε > 0, S.PerturbedReaches ε x y) := by rfl

theorem omegaReaches_iff {x y : Fin d → ℝ} :
    S.OmegaReaches x y ↔ ∀ ε > 0, S.PerturbedReaches ε x y := by rfl

theorem isTrajectory_imp_isPerturbedTrajectory {ε : ℝ} (hε : 0 < ε) {ξ : ℝ → Fin d → ℝ}
    {x₀ : Fin d → ℝ} (h : S.IsTrajectory ξ x₀) : S.IsPerturbedTrajectory ε ξ x₀ :=
  ⟨h.1, h.2.1, h.2.2.1, fun t ht => ⟨S.field (ξ t), h.2.2.2 t ht, by simpa using hε⟩⟩

theorem isPerturbedTrajectory_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {ξ : ℝ → Fin d → ℝ}
    {x₀ : Fin d → ℝ} (h : S.IsPerturbedTrajectory ε₁ ξ x₀) : S.IsPerturbedTrajectory ε₂ ξ x₀ :=
  ⟨h.1, h.2.1, h.2.2.1, fun t ht =>
    let ⟨v, hv, hdist⟩ := h.2.2.2 t ht
    ⟨v, hv, lt_of_lt_of_le hdist hε⟩⟩

theorem reaches_imp_perturbedReaches {ε : ℝ} (hε : 0 < ε) {x y : Fin d → ℝ}
    (h : S.Reaches x y) : S.PerturbedReaches ε x y := by
  rcases h with ⟨ξ, hξ, t, ht, hxy⟩
  exact ⟨ξ, S.isTrajectory_imp_isPerturbedTrajectory hε hξ, t, ht, hxy⟩

theorem reaches_imp_omegaReaches {x y : Fin d → ℝ} (h : S.Reaches x y) : S.OmegaReaches x y :=
  fun _ hε => S.reaches_imp_perturbedReaches hε h

theorem perturbedReaches_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {x y : Fin d → ℝ}
    (h : S.PerturbedReaches ε₁ x y) : S.PerturbedReaches ε₂ x y := by
  rcases h with ⟨ξ, hξ, t, ht, hxy⟩
  exact ⟨ξ, S.isPerturbedTrajectory_mono hε hξ, t, ht, hxy⟩

end ContinuousField

/-- A monoid-indexed hybrid flow on `α` with time monoid `T`. -/
structure HybridFlow (α : Type u) (T : Type v) [AddMonoid T] where
  /-- Ambient invariant domain of states. -/
  domain : Set α
  /-- Flow map evolving states forward over time `T`. -/
  flow : α → T → α
  /-- The flow preserves `domain`. -/
  flow_mem : ∀ x ∈ domain, ∀ t, flow x t ∈ domain
  /-- Zero elapsed time fixes every state in `domain`. -/
  flow_zero : ∀ x ∈ domain, flow x 0 = x
  /-- Semigroup additivity of the flow on `domain`. -/
  flow_add : ∀ x ∈ domain, ∀ t₁ t₂, flow (flow x t₁) t₂ = flow x (t₁ + t₂)

namespace HybridFlow

variable {α : Type u} {T : Type v} [AddMonoid T] (H : HybridFlow α T)

/-- Reachability in a hybrid flow: there exists a time `t : T` taking `x` to `y`. -/
def Reaches (x y : α) : Prop := ∃ t : T, H.flow x t = y

theorem reaches_def (x y : α) : H.Reaches x y = (∃ t : T, H.flow x t = y) := by rfl

theorem reaches_iff {x y : α} : H.Reaches x y ↔ ∃ t : T, H.flow x t = y := by rfl

theorem Reaches.refl {x : α} (hx : x ∈ H.domain) : H.Reaches x x := ⟨0, H.flow_zero x hx⟩

theorem Reaches.trans {x y z : α} (hx : x ∈ H.domain) (hxy : H.Reaches x y)
    (hyz : H.Reaches y z) : H.Reaches x z := by
  rcases hxy with ⟨t₁, rfl⟩
  rcases hyz with ⟨t₂, rfl⟩
  exact ⟨t₁ + t₂, (H.flow_add x hx t₁ t₂).symm⟩

end HybridFlow

namespace DiscreteMap

/-- Embedding of a total discrete map (`S.stepDom = S.domain`) as an `ℕ`-indexed `HybridFlow`
via `n ↦ S.step^[n]`. -/
def toHybridFlow {α : Type u} (S : DiscreteMap α) (htotal : S.stepDom = S.domain) :
    HybridFlow α ℕ where
  domain := S.domain
  flow x n := S.step^[n] x
  flow_mem x hx n := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact S.mapsTo (htotal.symm ▸ ih)
  flow_zero _ _ := rfl
  flow_add x _ t₁ t₂ := by rw [← Function.iterate_add_apply, Nat.add_comm]

@[simp, grind =]
theorem toHybridFlow_domain {α : Type u} (S : DiscreteMap α)
    (htotal : S.stepDom = S.domain) : (S.toHybridFlow htotal).domain = S.domain := by rfl

@[simp, grind =]
theorem toHybridFlow_flow {α : Type u} (S : DiscreteMap α)
    (htotal : S.stepDom = S.domain) (x : α) (n : ℕ) :
    (S.toHybridFlow htotal).flow x n = S.step^[n] x := by rfl

/-- On `S.domain`, hybrid-flow reachability of `S.toHybridFlow htotal` agrees with discrete exact
reachability. -/
theorem toHybridFlow_reaches_iff {α : Type u} (S : DiscreteMap α)
    (htotal : S.stepDom = S.domain) {x y : α} (hx : x ∈ S.domain) :
    (S.toHybridFlow htotal).Reaches x y ↔ S.Reaches x y := by
  constructor
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact S.reaches_refl x
    | succ n ih =>
      rw [toHybridFlow_flow, Function.iterate_succ_apply']
      exact Relation.ReflTransGen.tail ih ⟨htotal.symm ▸ S.reaches_subset_domain hx ih, rfl⟩
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨n, hn⟩
      rcases hstep with ⟨_, rfl⟩
      refine ⟨n + 1, ?_⟩
      rw [toHybridFlow_flow, Function.iterate_succ_apply', ← hn]
      rfl

end DiscreteMap

end TrajectoryContinuousHybrid

/-! ### 7. Concrete Non-Vacuity Witnesses -/

section Witnesses

private def unitInterval1D : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}

private theorem unitInterval1D_polyhedron : IsRationalPolyhedron unitInterval1D := by
  refine ⟨[⟨fun _ => -1, 0, false⟩, ⟨fun _ => 1, 1, false⟩], ?_⟩
  ext x
  simp only [Set.mem_iInter, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  rw [RationalHalfSpace.mem_toSet_of_strict_false rfl,
    RationalHalfSpace.mem_toSet_of_strict_false rfl]
  simp [unitInterval1D]

private theorem unitInterval1D_isClosed : IsClosed unitInterval1D :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le (continuous_apply 0) continuous_const)

/-- Concrete one-dimensional contracting piecewise affine map `x ↦ x / 2` on `[0, 1]`. -/
def contractingHalfPAM : PiecewiseAffineMap 1 1 where
  domain := unitInterval1D
  regions _ := unitInterval1D
  regions_subset _ := Subset.rfl
  regions_polyhedron _ := unitInterval1D_polyhedron
  regions_disjoint i j hij := (hij (Subsingleton.elim i j)).elim
  matrix _ := fun _ _ => (1 / 2 : ℚ)
  offset _ := fun _ => 0
  mapsTo _ x hx := by
    rcases hx with ⟨h0, h1⟩
    simp only [unitInterval1D, Set.mem_ofPred_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero, add_zero]
    constructor <;> linarith

/-- Domain of `contractingHalfPAM`. -/
@[simp, grind =] theorem contractingHalfPAM_domain :
    contractingHalfPAM.domain = {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} := by rfl

/-- Region `i` of `contractingHalfPAM`. -/
@[simp, grind =] theorem contractingHalfPAM_regions (i : Fin 1) :
    contractingHalfPAM.regions i = {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} := by rfl

/-- Matrix entry `(r, c)` on region `i` of `contractingHalfPAM`. -/
@[simp, grind =] theorem contractingHalfPAM_matrix (i r c : Fin 1) :
    contractingHalfPAM.matrix i r c = (1 / 2 : ℚ) := by rfl

/-- Offset entry `r` on region `i` of `contractingHalfPAM`. -/
@[simp, grind =] theorem contractingHalfPAM_offset (i r : Fin 1) :
    contractingHalfPAM.offset i r = 0 := by rfl

theorem contractingHalfPAM_isRational : contractingHalfPAM.toDiscreteMap.IsRational :=
  contractingHalfPAM.toDiscreteMap_isRational

theorem contractingHalfPAM_isClosed_domain :
    IsClosed contractingHalfPAM.toDiscreteMap.domain := unitInterval1D_isClosed

theorem contractingHalfPAM_isClosed_omegaReachSet (x : Fin 1 → ℝ) :
    IsClosed (contractingHalfPAM.toDiscreteMap.omegaReachSet x) :=
  contractingHalfPAM.toDiscreteMap.isClosed_omegaReachSet contractingHalfPAM_isClosed_domain x

/-- Exact reachability in `contractingHalfPAM` cannot reach `0` from `1`. -/
theorem contractingHalfPAM_not_reaches_zero :
    ¬ contractingHalfPAM.toDiscreteMap.Reaches (fun _ => 1) (fun _ => 0) := by
  intro hreach
  let R : Set (Fin 1 → ℝ) := {x | 0 < x 0}
  have hsub : contractingHalfPAM.toDiscreteMap.reachSet (fun _ => 1) ⊆ R := by
    refine contractingHalfPAM.toDiscreteMap.reachSet_subset_of_invariant (by simp [R]) ?_
    intro u ⟨huR, hudom⟩
    rcases Set.mem_iUnion.mp hudom with ⟨i, hui⟩
    have hstep := contractingHalfPAM.toDiscreteMap_step_of_mem hui
    have hpos : 0 < u 0 := huR
    change 0 < contractingHalfPAM.toDiscreteMap.step u 0
    rw [hstep]
    simp only [contractingHalfPAM, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero, add_zero]
    linarith
  have h0 : (0 : ℝ) < (fun _ : Fin 1 => (0 : ℝ)) 0 := hsub hreach
  exact lt_irrefl 0 h0

/-- In `contractingHalfPAM`, `0` is `ω`-reachable from `1`. -/
theorem contractingHalfPAM_omegaReaches_zero :
    contractingHalfPAM.toDiscreteMap.OmegaReaches (fun _ => 1) (fun _ => 0) := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  have hwalk : ∀ k : ℕ,
      contractingHalfPAM.toDiscreteMap.Reaches (fun _ => 1) (fun _ => (1 / 2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmem : (fun _ : Fin 1 => (1 / 2 : ℝ) ^ k) ∈ contractingHalfPAM.regions 0 :=
        ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩
      have hstep : contractingHalfPAM.toDiscreteMap.step (fun _ => (1 / 2 : ℝ) ^ k) =
          fun _ => (1 / 2 : ℝ) ^ (k + 1) := by
        rw [contractingHalfPAM.toDiscreteMap_step_of_mem hmem]
        ext r
        simp [contractingHalfPAM, pow_succ']
      exact Relation.ReflTransGen.tail ih ⟨Set.mem_iUnion.mpr ⟨0, hmem⟩, hstep⟩
  have hpwalk := contractingHalfPAM.toDiscreteMap.reaches_imp_perturbedReaches hε (hwalk n)
  have hmemn : (fun _ : Fin 1 => (1 / 2 : ℝ) ^ n) ∈ contractingHalfPAM.regions 0 :=
    ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩
  have hstepn : contractingHalfPAM.toDiscreteMap.step (fun _ => (1 / 2 : ℝ) ^ n) =
      fun _ => (1 / 2 : ℝ) ^ (n + 1) := by
    rw [contractingHalfPAM.toDiscreteMap_step_of_mem hmemn]
    ext r
    simp [contractingHalfPAM, pow_succ']
  have hdist : dist (fun _ : Fin 1 => (0 : ℝ))
      (contractingHalfPAM.toDiscreteMap.step (fun _ => (1 / 2 : ℝ) ^ n)) < ε := by
    rw [hstepn, dist_pi_lt_iff hε]
    intro r
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
      rw [pow_succ]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) n]
    exact lt_of_le_of_lt hle hn
  exact Relation.ReflTransGen.tail hpwalk
    ⟨Set.mem_iUnion.mpr ⟨0, hmemn⟩, by simp [contractingHalfPAM, unitInterval1D], hdist⟩

theorem contractingHalfPAM_not_isRobustOn :
    ¬ contractingHalfPAM.toDiscreteMap.IsRobustOn contractingHalfPAM.domain := by
  intro hR
  exact contractingHalfPAM_not_reaches_zero
    ((hR _ (by simp [contractingHalfPAM, unitInterval1D]) _
      (by simp [contractingHalfPAM, unitInterval1D])).mp contractingHalfPAM_omegaReaches_zero)

/-- Concrete one-dimensional robust piecewise affine map `x ↦ 0` on `[0, 1]`. -/
def constantZeroPAM : PiecewiseAffineMap 1 1 where
  domain := unitInterval1D
  regions _ := unitInterval1D
  regions_subset _ := Subset.rfl
  regions_polyhedron _ := unitInterval1D_polyhedron
  regions_disjoint i j hij := (hij (Subsingleton.elim i j)).elim
  matrix _ := fun _ _ => 0
  offset _ := fun _ => 0
  mapsTo _ _ _ := by simp [unitInterval1D]

/-- Domain of `constantZeroPAM`. -/
@[simp, grind =] theorem constantZeroPAM_domain :
    constantZeroPAM.domain = {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} := by rfl

/-- Region `i` of `constantZeroPAM`. -/
@[simp, grind =] theorem constantZeroPAM_regions (i : Fin 1) :
    constantZeroPAM.regions i = {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} := by rfl

/-- Matrix entry `(r, c)` on region `i` of `constantZeroPAM`. -/
@[simp, grind =] theorem constantZeroPAM_matrix (i r c : Fin 1) :
    constantZeroPAM.matrix i r c = 0 := by rfl

/-- Offset entry `r` on region `i` of `constantZeroPAM`. -/
@[simp, grind =] theorem constantZeroPAM_offset (i r : Fin 1) :
    constantZeroPAM.offset i r = 0 := by rfl

/-- In `constantZeroPAM`, the point `1` is `(1/2)`-far from `0`. -/
theorem constantZeroPAM_isEpsFar_zero_one :
    constantZeroPAM.toDiscreteMap.IsEpsFar (1 / 2) (fun _ => 0) (fun _ => 1) := by
  refine ⟨{x | x ∈ unitInterval1D ∧ x 0 < 1 / 2}, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩,
    fun _ hx => hx.1, ?_, fun h => by linarith [h.2]⟩
  intro y ⟨u, _, hdom, hydom, hdist⟩
  rcases Set.mem_iUnion.mp hdom with ⟨i, hui⟩
  have hstep : constantZeroPAM.toDiscreteMap.step u = fun _ => 0 := by
    rw [constantZeroPAM.toDiscreteMap_step_of_mem hui]
    ext r
    simp [constantZeroPAM]
  rw [hstep, dist_pi_lt_iff (by norm_num)] at hdist
  have h0 := hdist 0
  rw [Real.dist_eq, sub_zero] at h0
  exact ⟨hydom, lt_of_le_of_lt (le_abs_self _) h0⟩

/-- `constantZeroPAM` is robust on its entire domain `[0, 1]`. -/
theorem constantZeroPAM_isRobustOn :
    constantZeroPAM.toDiscreteMap.IsRobustOn constantZeroPAM.domain := by
  intro x hx y _
  constructor
  · intro hω
    by_cases hyx : y = x
    · subst hyx
      exact constantZeroPAM.toDiscreteMap.reaches_refl y
    · by_cases hy0 : y = fun _ => 0
      · subst hy0
        have hstep : constantZeroPAM.toDiscreteMap.step x = fun _ => 0 := by
          rw [constantZeroPAM.toDiscreteMap_step_of_mem (i := 0) hx]
          ext r
          simp [constantZeroPAM]
        exact constantZeroPAM.toDiscreteMap.stepRel_imp_reaches
          ⟨Set.mem_iUnion.mpr ⟨0, hx⟩, hstep⟩
      · have hp := hω (dist y (fun _ => 0)) (dist_pos.mpr hy0)
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hp with rfl | ht
        · exact (hyx rfl).elim
        · exfalso
          cases ht with
          | single hstep =>
            rcases hstep with ⟨hdom, _, hdist⟩
            rcases Set.mem_iUnion.mp hdom with ⟨i, hui⟩
            have hs : constantZeroPAM.toDiscreteMap.step x = fun _ => 0 := by
              rw [constantZeroPAM.toDiscreteMap_step_of_mem hui]; ext r; simp [constantZeroPAM]
            rw [hs] at hdist
            exact lt_irrefl _ hdist
          | @tail u _ _ hstep =>
            rcases hstep with ⟨hdom, _, hdist⟩
            rcases Set.mem_iUnion.mp hdom with ⟨i, hui⟩
            have hs : constantZeroPAM.toDiscreteMap.step u = fun _ => 0 := by
              rw [constantZeroPAM.toDiscreteMap_step_of_mem hui]; ext r; simp [constantZeroPAM]
            rw [hs] at hdist
            exact lt_irrefl _ hdist
  · exact constantZeroPAM.toDiscreteMap.reaches_imp_omegaReaches

/-- Concrete continuous-time vector field on `Fin 1 → ℝ` equal identically to `0`. -/
def zeroContinuousField : ContinuousField 1 where
  domain := Set.univ
  field := fun _ => 0

/-- Domain of `zeroContinuousField`. -/
@[simp, grind =] theorem zeroContinuousField_domain :
    zeroContinuousField.domain = Set.univ := by rfl

/-- Vector field evaluation of `zeroContinuousField`. -/
@[simp, grind =] theorem zeroContinuousField_field (x : Fin 1 → ℝ) :
    zeroContinuousField.field x = 0 := by rfl

theorem zeroContinuousField_isTrajectory (x₀ : Fin 1 → ℝ) :
    zeroContinuousField.IsTrajectory (fun _ => x₀) x₀ :=
  ⟨continuousOn_const, rfl, fun _ _ => Set.mem_univ _, fun t _ => hasDerivWithinAt_const t _ x₀⟩

theorem zeroContinuousField_reaches_self (x₀ : Fin 1 → ℝ) :
    zeroContinuousField.Reaches x₀ x₀ :=
  ⟨fun _ => x₀, zeroContinuousField_isTrajectory x₀, 0, le_rfl, rfl⟩

theorem zeroContinuousField_omegaReaches_self (x₀ : Fin 1 → ℝ) :
    zeroContinuousField.OmegaReaches x₀ x₀ :=
  zeroContinuousField.reaches_imp_omegaReaches (zeroContinuousField_reaches_self x₀)

end Witnesses

end Dynamics
