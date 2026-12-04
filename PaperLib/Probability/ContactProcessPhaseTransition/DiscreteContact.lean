module

public import PaperLib.Probability.ContactProcessPhaseTransition.BernoulliProduct
public import PaperLib.Probability.ContactProcessPhaseTransition.SubcriticalExtinction

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Discrete-Time Contact Process and Trotter–Lie Convergence

This module defines a discrete-time contact process on an arbitrary finite simple graph $G$,
develops its space-time path calculus, and establishes quantitative Trotter–Lie convergence to
the continuous-time contact semigroup `ProbabilityTheory.contactSemigroup`:

1. **One-step discrete Markov operator**: `ProbabilityTheory.StepEdge`,
   `ProbabilityTheory.stepParam`, `ProbabilityTheory.stepSet`, and `ProbabilityTheory.discreteOp`.
2. **Space-time evolution and open paths**: `ProbabilityTheory.stParam`,
   `ProbabilityTheory.discreteEvolve`, `ProbabilityTheory.bernExp_discreteEvolve_eq_iter`,
   `ProbabilityTheory.HasDiscretePath`, `ProbabilityTheory.HasDiscretePathIn`, and
   `ProbabilityTheory.isInteriorEdge`.
3. **Quantitative Trotter–Lie convergence**: one-step first-order expansions
   `ProbabilityTheory.abs_discreteOp_sub_firstOrder_le` and
   `ProbabilityTheory.abs_contactSemigroup_sub_firstOrder_le`, yielding
   `ProbabilityTheory.tendsto_discreteOp_iter_contactSemigroup`.

## Main declarations

* `ProbabilityTheory.StepEdge`, `ProbabilityTheory.stepParam`, `ProbabilityTheory.stepSet`,
  `ProbabilityTheory.discreteOp`.
* `ProbabilityTheory.stParam`, `ProbabilityTheory.discreteEvolve`,
  `ProbabilityTheory.bernExp_discreteEvolve_eq_iter`.
* `ProbabilityTheory.HasDiscretePath`, `ProbabilityTheory.HasDiscretePathIn`,
  `ProbabilityTheory.isInteriorEdge`, `ProbabilityTheory.hasDiscretePathIn_congr_interior`.
* `ProbabilityTheory.discreteOp_iter_infectedMassObs_singleton`,
  `ProbabilityTheory.discreteOp_iter_contactSurvObs_singleton`.
* `ProbabilityTheory.tendsto_discreteOp_iter_contactSemigroup`.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Topology

namespace ProbabilityTheory

/-! ### Discrete-time contact process on finite graphs -/

section StepParam

variable {V : Type*}

/-- Single-step space-time edge index `V ⊕ (V × V)`: vertical persistence `.inl v` and directed
transmission `.inr (u, v)`. -/
abbrev StepEdge (V : Type*) := V ⊕ (V × V)

/-- Single-step Bernoulli parameter vector on `StepEdge V` with vertical persistence `q` and
diagonal transmission `p` along edges of `G`. -/
def stepParam (G : SimpleGraph V) (p q : ℝ) : StepEdge V → ℝ
  | .inl _ => q
  | .inr (u, v) => Set.indicator {x : V × V | G.Adj x.1 x.2} (fun _ ↦ p) (u, v)

/-- Definitional evaluation of `stepParam` on a vertical edge `.inl v`. -/
@[simp]
theorem stepParam_inl (G : SimpleGraph V) (p q : ℝ) (v : V) :
    stepParam G p q (.inl v) = q := rfl

/-- Definitional evaluation of `stepParam` on a directed pair `.inr (u, v)`. -/
theorem stepParam_inr (G : SimpleGraph V) (p q : ℝ) (u v : V) :
    stepParam G p q (.inr (u, v)) =
      Set.indicator {x : V × V | G.Adj x.1 x.2} (fun _ ↦ p) (u, v) := rfl

/-- Evaluation of `stepParam` on an adjacent directed edge `.inr (u, v)`. -/
@[simp]
theorem stepParam_inr_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) (p q : ℝ) :
    stepParam G p q (.inr (u, v)) = p := by
  rw [stepParam_inr]
  exact Set.indicator_of_mem (show (u, v) ∈ {x : V × V | G.Adj x.1 x.2} from h) _

/-- Evaluation of `stepParam` on a non-adjacent directed pair `.inr (u, v)`. -/
@[simp]
theorem stepParam_inr_of_not_adj {G : SimpleGraph V} {u v : V} (h : ¬ G.Adj u v) (p q : ℝ) :
    stepParam G p q (.inr (u, v)) = 0 := by
  rw [stepParam_inr]
  exact Set.indicator_of_notMem (show (u, v) ∉ {x : V × V | G.Adj x.1 x.2} from h) _

/-- Parameter bounds `stepParam G p q e ∈ [0, 1]` whenever `p, q ∈ [0, 1]`. -/
theorem stepParam_mem_Icc (G : SimpleGraph V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (e : StepEdge V) :
    0 ≤ stepParam G p q e ∧ stepParam G p q e ≤ 1 := by
  rcases e with v | ⟨u, v⟩
  · exact ⟨hq0, hq1⟩
  · by_cases h : G.Adj u v
    · rw [stepParam_inr_of_adj h]; exact ⟨hp0, hp1⟩
    · rw [stepParam_inr_of_not_adj h]; exact ⟨le_rfl, zero_le_one⟩

/-- Space-time Bernoulli parameter vector on `Fin K × StepEdge V`. -/
def stParam (G : SimpleGraph V) (K : ℕ) (p q : ℝ) : Fin K × StepEdge V → ℝ :=
  fun e ↦ stepParam G p q e.2

/-- Definitional evaluation of `stParam`. -/
@[simp]
theorem stParam_apply (G : SimpleGraph V) (K : ℕ) (p q : ℝ) (e : Fin K × StepEdge V) :
    stParam G K p q e = stepParam G p q e.2 := rfl

/-- Parameter bounds `stParam G K p q e ∈ [0, 1]` whenever `p, q ∈ [0, 1]`. -/
theorem stParam_mem_Icc (G : SimpleGraph V) (K : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (e : Fin K × StepEdge V) :
    0 ≤ stParam G K p q e ∧ stParam G K p q e ≤ 1 :=
  stepParam_mem_Icc G hp0 hp1 hq0 hq1 e.2

/-- Inductive open space-time path from `(k, u)` to `(j, v)` in a discrete configuration `ω`. -/
inductive HasDiscretePath (G : SimpleGraph V) {K : ℕ} (ω : Fin K × StepEdge V → Bool) :
    ℕ → V → ℕ → V → Prop
  /-- Zero-step path at time `k ≤ K`. -/
  | refl (k : ℕ) (hk : k ≤ K) (v : V) : HasDiscretePath G ω k v k v
  /-- Vertical persistence step from `(k, u)` to `(k + 1, u)` followed by a path to `(j, v)`. -/
  | stepVert {k j : ℕ} (hk : k < K) {u v : V}
      (hopen : ω (⟨k, hk⟩, .inl u) = true)
      (hrest : HasDiscretePath G ω (k + 1) u j v) :
      HasDiscretePath G ω k u j v
  /-- Diagonal transmission step along `G.Adj u w` at step `k` followed by a path to `(j, v)`. -/
  | stepDiag {k j : ℕ} (hk : k < K) {u w v : V}
      (hadj : G.Adj u w) (hopen : ω (⟨k, hk⟩, .inr (u, w)) = true)
      (hrest : HasDiscretePath G ω (k + 1) w j v) :
      HasDiscretePath G ω k u j v

/-- Open path endpoints satisfy `k ≤ j ≤ K`. -/
theorem HasDiscretePath.le {G : SimpleGraph V} {K : ℕ} {ω : Fin K × StepEdge V → Bool}
    {k j : ℕ} {u v : V} (hp : HasDiscretePath G ω k u j v) : k ≤ j ∧ j ≤ K := by
  induction hp with
  | refl _ hk _ => exact ⟨le_rfl, hk⟩
  | stepVert _ _ _ ih => exact ⟨Nat.le_of_succ_le ih.1, ih.2⟩
  | stepDiag _ _ _ _ ih => exact ⟨Nat.le_of_succ_le ih.1, ih.2⟩

/-- Transitivity (concatenation) of `HasDiscretePath`. -/
theorem HasDiscretePath.trans {G : SimpleGraph V} {K : ℕ} {ω : Fin K × StepEdge V → Bool}
    {k m j : ℕ} {u w v : V}
    (h₁ : HasDiscretePath G ω k u m w) (h₂ : HasDiscretePath G ω m w j v) :
    HasDiscretePath G ω k u j v := by
  induction h₁ with
  | refl _ _ _ => exact h₂
  | stepVert hk hopen _ ih => exact .stepVert hk hopen (ih h₂)
  | stepDiag hk hadj hopen _ ih => exact .stepDiag hk hadj hopen (ih h₂)

/-- Configuration monotonicity of `HasDiscretePath`. -/
theorem HasDiscretePath.mono {G : SimpleGraph V} {K : ℕ} {ω₁ ω₂ : Fin K × StepEdge V → Bool}
    (hω : ∀ e, ω₁ e = true → ω₂ e = true) {k j : ℕ} {u v : V}
    (hp : HasDiscretePath G ω₁ k u j v) : HasDiscretePath G ω₂ k u j v := by
  induction hp with
  | refl k hk v => exact .refl k hk v
  | stepVert hk hopen _ ih => exact .stepVert hk (hω _ hopen) ih
  | stepDiag hk hadj hopen _ ih => exact .stepDiag hk hadj (hω _ hopen) ih

/-- Open space-time path whose vertices all remain inside a finite space-time set
`S : Finset (V × Fin K)`. -/
inductive HasDiscretePathIn (G : SimpleGraph V) {K : ℕ} (ω : Fin K × StepEdge V → Bool)
    (S : Finset (V × Fin K)) : ℕ → V → ℕ → V → Prop
  /-- Zero-step path at `(k, v) ∈ S`. -/
  | refl (k : ℕ) (hk : k < K) (v : V) (hv : (v, ⟨k, hk⟩) ∈ S) :
      HasDiscretePathIn G ω S k v k v
  /-- Vertical persistence step inside `S`. -/
  | stepVert {k j : ℕ} (hk : k < K) {u v : V} (hu : (u, ⟨k, hk⟩) ∈ S)
      (hopen : ω (⟨k, hk⟩, .inl u) = true)
      (hrest : HasDiscretePathIn G ω S (k + 1) u j v) :
      HasDiscretePathIn G ω S k u j v
  /-- Diagonal transmission step inside `S`. -/
  | stepDiag {k j : ℕ} (hk : k < K) {u w v : V} (hu : (u, ⟨k, hk⟩) ∈ S)
      (hadj : G.Adj u w) (hopen : ω (⟨k, hk⟩, .inr (u, w)) = true)
      (hrest : HasDiscretePathIn G ω S (k + 1) w j v) :
      HasDiscretePathIn G ω S k u j v

/-- Start vertex of `HasDiscretePathIn` lies in `S`. -/
theorem HasDiscretePathIn.start_mem {G : SimpleGraph V} {K : ℕ} {ω : Fin K × StepEdge V → Bool}
    {S : Finset (V × Fin K)} {k j : ℕ} {u v : V}
    (hp : HasDiscretePathIn G ω S k u j v) : ∃ hk : k < K, (u, ⟨k, hk⟩) ∈ S := by
  cases hp with
  | refl k hk v hv => exact ⟨hk, hv⟩
  | stepVert hk hu _ _ => exact ⟨hk, hu⟩
  | stepDiag hk hu _ _ _ => exact ⟨hk, hu⟩

/-- End vertex of `HasDiscretePathIn` lies in `S`. -/
theorem HasDiscretePathIn.end_mem {G : SimpleGraph V} {K : ℕ} {ω : Fin K × StepEdge V → Bool}
    {S : Finset (V × Fin K)} {k j : ℕ} {u v : V}
    (hp : HasDiscretePathIn G ω S k u j v) : ∃ hj : j < K, (v, ⟨j, hj⟩) ∈ S := by
  induction hp with
  | refl k hk v hv => exact ⟨hk, hv⟩
  | stepVert _ _ _ _ ih => exact ih
  | stepDiag _ _ _ _ _ ih => exact ih

/-- Every path in `S` is a path in `G`. -/
theorem HasDiscretePathIn.toPath {G : SimpleGraph V} {K : ℕ} {ω : Fin K × StepEdge V → Bool}
    {S : Finset (V × Fin K)} {k j : ℕ} {u v : V}
    (hp : HasDiscretePathIn G ω S k u j v) : HasDiscretePath G ω k u j v := by
  induction hp with
  | refl k hk v _ => exact .refl k (Nat.le_of_lt hk) v
  | stepVert hk _ hopen _ ih => exact .stepVert hk hopen ih
  | stepDiag hk _ hadj hopen _ ih => exact .stepDiag hk hadj hopen ih

/-- Transitivity (concatenation) of `HasDiscretePathIn`. -/
theorem HasDiscretePathIn.trans {G : SimpleGraph V} {K : ℕ} {ω : Fin K × StepEdge V → Bool}
    {S : Finset (V × Fin K)} {k m j : ℕ} {u w v : V}
    (h₁ : HasDiscretePathIn G ω S k u m w) (h₂ : HasDiscretePathIn G ω S m w j v) :
    HasDiscretePathIn G ω S k u j v := by
  induction h₁ with
  | refl _ _ _ _ => exact h₂
  | stepVert hk hu hopen _ ih => exact .stepVert hk hu hopen (ih h₂)
  | stepDiag hk hu hadj hopen _ ih => exact .stepDiag hk hu hadj hopen (ih h₂)

/-- Configuration monotonicity of `HasDiscretePathIn`. -/
theorem HasDiscretePathIn.mono {G : SimpleGraph V} {K : ℕ} {ω₁ ω₂ : Fin K × StepEdge V → Bool}
    (hω : ∀ e, ω₁ e = true → ω₂ e = true) {S : Finset (V × Fin K)} {k j : ℕ} {u v : V}
    (hp : HasDiscretePathIn G ω₁ S k u j v) : HasDiscretePathIn G ω₂ S k u j v := by
  induction hp with
  | refl k hk v hv => exact .refl k hk v hv
  | stepVert hk hu hopen _ ih => exact .stepVert hk hu (hω _ hopen) ih
  | stepDiag hk hu hadj hopen _ ih => exact .stepDiag hk hu hadj (hω _ hopen) ih

/-- Whether a space-time edge `(i, e)` has both endpoints inside `S : Finset (V × Fin K)`. -/
def isInteriorEdge {K : ℕ} (S : Finset (V × Fin K)) (e : Fin K × StepEdge V) : Prop :=
  ∃ hnext : e.1.val + 1 < K,
    match e.2 with
    | .inl u => (u, e.1) ∈ S ∧ (u, ⟨e.1.val + 1, hnext⟩) ∈ S
    | .inr (u, w) => (u, e.1) ∈ S ∧ (w, ⟨e.1.val + 1, hnext⟩) ∈ S

/-- `HasDiscretePathIn G ω S` depends only on edges satisfying `isInteriorEdge S`. -/
theorem hasDiscretePathIn_congr_interior {G : SimpleGraph V} {K : ℕ}
    {ω₁ ω₂ : Fin K × StepEdge V → Bool} {S : Finset (V × Fin K)}
    (hω : ∀ e, isInteriorEdge S e → ω₁ e = ω₂ e) {k j : ℕ} {u v : V} :
    HasDiscretePathIn G ω₁ S k u j v ↔ HasDiscretePathIn G ω₂ S k u j v := by
  have imp : ∀ {a b : Fin K × StepEdge V → Bool},
      (∀ e, isInteriorEdge S e → a e = b e) →
      HasDiscretePathIn G a S k u j v → HasDiscretePathIn G b S k u j v := by
    intro a b hab hp
    induction hp with
    | refl k hk v hv => exact .refl k hk v hv
    | @stepVert k' j' hk' u' v' hu' hopen hrest ih =>
      obtain ⟨hnext, hmem⟩ := hrest.start_mem
      have hint : isInteriorEdge S (⟨k', hk'⟩, .inl u') := ⟨hnext, hu', hmem⟩
      exact .stepVert hk' hu' (hab _ hint ▸ hopen) ih
    | @stepDiag k' j' hk' u' w' v' hu' hadj hopen hrest ih =>
      obtain ⟨hnext, hmem⟩ := hrest.start_mem
      have hint : isInteriorEdge S (⟨k', hk'⟩, .inr (u', w')) := ⟨hnext, hu', hmem⟩
      exact .stepDiag hk' hu' hadj (hab _ hint ▸ hopen) ih
  exact ⟨imp hω, imp fun e he ↦ (hω e he).symm⟩

end StepParam

section DiscreteContact

variable {V : Type*} [Fintype V]

/-- One-step discrete contact image of `ξ : Finset V` under a single-step configuration `c`. -/
def stepSet (G : SimpleGraph V) (c : StepEdge V → Bool) (ξ : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦
    (v ∈ ξ ∧ c (.inl v) = true) ∨ ∃ u ∈ ξ, G.Adj u v ∧ c (.inr (u, v)) = true

/-- Membership characterization for `stepSet`. -/
@[simp]
theorem mem_stepSet (G : SimpleGraph V) (c : StepEdge V → Bool) (ξ : Finset V) (v : V) :
    v ∈ stepSet G c ξ ↔
      (v ∈ ξ ∧ c (.inl v) = true) ∨ ∃ u ∈ ξ, G.Adj u v ∧ c (.inr (u, v)) = true := by
  classical simp [stepSet]

/-- The empty configuration is fixed by `stepSet`. -/
@[simp]
theorem stepSet_empty (G : SimpleGraph V) (c : StepEdge V → Bool) :
    stepSet G c ∅ = ∅ := by
  ext v; simp

/-- One-step Markov transition operator of the discrete-time contact process on `G`. -/
def discreteOp (G : SimpleGraph V) (p q : ℝ) (f : Finset V → ℝ) (ξ : Finset V) : ℝ :=
  bernExp (stepParam G p q) (fun c ↦ f (stepSet G c ξ))

/-- Definitional expansion of `discreteOp`. -/
theorem discreteOp_def (G : SimpleGraph V) (p q : ℝ) (f : Finset V → ℝ) (ξ : Finset V) :
    discreteOp G p q f ξ = bernExp (stepParam G p q) (fun c ↦ f (stepSet G c ξ)) := rfl

/-- `discreteOp` preserves the empty configuration evaluation. -/
@[simp]
theorem discreteOp_empty (G : SimpleGraph V) (p q : ℝ) (f : Finset V → ℝ) :
    discreteOp G p q f ∅ = f ∅ := by
  simp [discreteOp_def]

/-- Additivity of `discreteOp`. -/
theorem discreteOp_add (G : SimpleGraph V) (p q : ℝ) (f g : Finset V → ℝ) (ξ : Finset V) :
    discreteOp G p q (fun η ↦ f η + g η) ξ = discreteOp G p q f ξ + discreteOp G p q g ξ :=
  bernExp_add _ _ _

/-- Subtraction law of `discreteOp`. -/
theorem discreteOp_sub (G : SimpleGraph V) (p q : ℝ) (f g : Finset V → ℝ) (ξ : Finset V) :
    discreteOp G p q (fun η ↦ f η - g η) ξ = discreteOp G p q f ξ - discreteOp G p q g ξ :=
  bernExp_sub _ _ _

/-- Scalar multiplication law of `discreteOp`. -/
theorem discreteOp_smul (G : SimpleGraph V) (p q c : ℝ) (f : Finset V → ℝ) (ξ : Finset V) :
    discreteOp G p q (fun η ↦ c * f η) ξ = c * discreteOp G p q f ξ :=
  bernExp_smul _ _ _

/-- Nonnegativity preservation of `discreteOp`. -/
theorem discreteOp_nonneg (G : SimpleGraph V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : Finset V → ℝ}
    (hf : ∀ η, 0 ≤ f η) (ξ : Finset V) : 0 ≤ discreteOp G p q f ξ :=
  bernExp_nonneg (stepParam_mem_Icc G hp0 hp1 hq0 hq1) fun c ↦ hf (stepSet G c ξ)

/-- Pointwise monotonicity of `discreteOp` in the observable `f`. -/
theorem discreteOp_mono (G : SimpleGraph V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f g : Finset V → ℝ}
    (hfg : ∀ η, f η ≤ g η) (ξ : Finset V) :
    discreteOp G p q f ξ ≤ discreteOp G p q g ξ :=
  bernExp_mono (stepParam_mem_Icc G hp0 hp1 hq0 hq1) fun c ↦ hfg (stepSet G c ξ)

/-- Pointwise monotonicity of iterates `(discreteOp G p q)^[k]` in the observable `f`. -/
theorem discreteOp_iter_mono (G : SimpleGraph V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) {f g : Finset V → ℝ}
    (hfg : ∀ η, f η ≤ g η) (ξ : Finset V) :
    ((discreteOp G p q)^[k] f) ξ ≤ ((discreteOp G p q)^[k] g) ξ := by
  induction k generalizing ξ with
  | zero => exact hfg ξ
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact discreteOp_mono G hp0 hp1 hq0 hq1 ih ξ

/-- Sup-norm contraction of `discreteOp` when `p, q ∈ [0, 1]`. -/
theorem abs_discreteOp_le (G : SimpleGraph V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f : Finset V → ℝ} {C : ℝ}
    (hf : ∀ η, |f η| ≤ C) (ξ : Finset V) : |discreteOp G p q f ξ| ≤ C :=
  abs_bernExp_le (stepParam_mem_Icc G hp0 hp1 hq0 hq1) fun c ↦ hf (stepSet G c ξ)

/-- Sup-norm contraction of iterates `(discreteOp G p q)^[k]`. -/
theorem abs_discreteOp_iter_le (G : SimpleGraph V) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) {f : Finset V → ℝ} {C : ℝ}
    (hf : ∀ η, |f η| ≤ C) (ξ : Finset V) : |((discreteOp G p q)^[k] f) ξ| ≤ C := by
  induction k generalizing ξ with
  | zero => exact hf ξ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact abs_discreteOp_le G hp0 hp1 hq0 hq1 ih ξ

/-- Multi-step discrete-time infected set at time `k ≤ K` under space-time configuration `ω`. -/
def discreteEvolve (G : SimpleGraph V) {K : ℕ}
    (ω : Fin K × StepEdge V → Bool) : (k : ℕ) → k ≤ K → Finset V → Finset V
  | 0, _, ξ => ξ
  | k + 1, hk, ξ =>
      stepSet G (fun e ↦ ω (⟨k, hk⟩, e)) (discreteEvolve G ω k (Nat.le_of_succ_le hk) ξ)

/-- Base case `discreteEvolve G ω 0 _ ξ = ξ`. -/
@[simp]
theorem discreteEvolve_zero (G : SimpleGraph V) {K : ℕ}
    (ω : Fin K × StepEdge V → Bool) (h0 : 0 ≤ K) (ξ : Finset V) :
    discreteEvolve G ω 0 h0 ξ = ξ := rfl

/-- Step recurrence for `discreteEvolve`. -/
@[simp]
theorem discreteEvolve_succ (G : SimpleGraph V) {K : ℕ}
    (ω : Fin K × StepEdge V → Bool) (k : ℕ) (hk : k + 1 ≤ K) (ξ : Finset V) :
    discreteEvolve G ω (k + 1) hk ξ =
      stepSet G (fun e ↦ ω (⟨k, hk⟩, e)) (discreteEvolve G ω k (Nat.le_of_succ_le hk) ξ) := rfl

/-- Space-time expectation of `f (discreteEvolve G ω K le_rfl ξ)` equals
`(discreteOp G p q)^[K] f ξ`. -/
theorem bernExp_discreteEvolve_eq_iter (G : SimpleGraph V) (K : ℕ)
    (p q : ℝ) (f : Finset V → ℝ) (ξ : Finset V) :
    bernExp (stParam G K p q) (fun ω ↦ f (discreteEvolve G ω K le_rfl ξ)) =
      ((discreteOp G p q)^[K] f) ξ := by
  classical
  induction K generalizing f with
  | zero =>
    have huniq : Unique (Fin 0 × StepEdge V → Bool) :=
      ⟨⟨fun e ↦ Fin.elim0 e.1⟩, fun ω ↦ funext fun e ↦ Fin.elim0 e.1⟩
    rw [bernExp_def, Fintype.sum_unique]
    simp [bernWeight_def]
  | succ K ih =>
    let eIdx : (Fin K × StepEdge V) ⊕ StepEdge V ≃ Fin (K + 1) × StepEdge V :=
      { toFun := Sum.elim (fun p ↦ (p.1.castSucc, p.2)) (fun e ↦ (Fin.last K, e))
        invFun := fun p ↦
          if h : p.1.val < K then Sum.inl (⟨p.1.val, h⟩, p.2) else Sum.inr p.2
        left_inv := fun x ↦ by
          rcases x with ⟨i, e⟩ | e
          · simp [i.isLt]
          · simp
        right_inv := fun ⟨i, e⟩ ↦ by
          by_cases h : i.val < K
          · simp [h]
          · have hi : i = Fin.last K := Fin.ext (by
              rw [Fin.val_last]; have := i.isLt; omega)
            simp [hi] }
    let eΩ : ((Fin K × StepEdge V → Bool) × (StepEdge V → Bool)) ≃
        (Fin (K + 1) × StepEdge V → Bool) :=
      (Equiv.sumArrowEquivProdArrow _ _ Bool).symm.trans (Equiv.arrowCongr eIdx (Equiv.refl Bool))
    have heval_inl (ω₁ : Fin K × StepEdge V → Bool) (c : StepEdge V → Bool)
        (x : Fin K × StepEdge V) : eΩ (ω₁, c) (eIdx (.inl x)) = ω₁ x := by
      change Sum.elim ω₁ c (eIdx.symm (eIdx (.inl x))) = ω₁ x
      rw [eIdx.symm_apply_apply]; rfl
    have heval_inr (ω₁ : Fin K × StepEdge V → Bool) (c : StepEdge V → Bool)
        (x : StepEdge V) : eΩ (ω₁, c) (eIdx (.inr x)) = c x := by
      change Sum.elim ω₁ c (eIdx.symm (eIdx (.inr x))) = c x
      rw [eIdx.symm_apply_apply]; rfl
    have hweight (ω₁ : Fin K × StepEdge V → Bool) (c : StepEdge V → Bool) :
        bernWeight (stParam G (K + 1) p q) (eΩ (ω₁, c)) =
          bernWeight (stParam G K p q) ω₁ * bernWeight (stepParam G p q) c := by
      rw [bernWeight_def, bernWeight_def, bernWeight_def, ← Equiv.prod_comp eIdx,
        Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun x _ ↦ ?_
        rw [heval_inl]; rfl
      · refine Finset.prod_congr rfl fun x _ ↦ ?_
        rw [heval_inr]; rfl
    have hev_prefix (ω₁ : Fin K × StepEdge V → Bool) (c : StepEdge V → Bool) :
        ∀ (k : ℕ) (hk : k ≤ K),
          discreteEvolve G (eΩ (ω₁, c)) k (Nat.le_succ_of_le hk) ξ =
            discreteEvolve G ω₁ k hk ξ := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [discreteEvolve_succ, ihk (Nat.le_of_succ_le hk)]
        congr 1; funext e
        have heq : (⟨k, Nat.le_succ_of_le hk⟩ : Fin (K + 1)) = (⟨k, hk⟩ : Fin K).castSucc := rfl
        rw [heq]
        exact heval_inl ω₁ c (⟨k, hk⟩, e)
    have hev (ω₁ : Fin K × StepEdge V → Bool) (c : StepEdge V → Bool) :
        discreteEvolve G (eΩ (ω₁, c)) (K + 1) le_rfl ξ =
          stepSet G c (discreteEvolve G ω₁ K le_rfl ξ) := by
      rw [discreteEvolve_succ, hev_prefix ω₁ c K le_rfl]
      congr 1; funext e
      have hlast : (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)) = Fin.last K := rfl
      rw [hlast]
      exact heval_inr ω₁ c e
    rw [bernExp_def, ← Equiv.sum_comp eΩ, Fintype.sum_prod_type]
    simp_rw [hweight, hev, mul_assoc, ← Finset.mul_sum]
    have hinner (ω₁ : Fin K × StepEdge V → Bool) :
        ∑ c : StepEdge V → Bool, bernWeight (stepParam G p q) c *
            f (stepSet G c (discreteEvolve G ω₁ K le_rfl ξ)) =
          discreteOp G p q f (discreteEvolve G ω₁ K le_rfl ξ) := by
      rw [discreteOp_def, bernExp_def]
    simp_rw [hinner]
    rw [← bernExp_def, ih (discreteOp G p q f), Function.iterate_succ_apply]

/-- Pathwise characterization of `discreteEvolve`. -/
theorem mem_discreteEvolve_iff (G : SimpleGraph V) {K : ℕ}
    (ω : Fin K × StepEdge V → Bool) {k : ℕ} (hk : k ≤ K) (ξ : Finset V) (v : V) :
    v ∈ discreteEvolve G ω k hk ξ ↔ ∃ u ∈ ξ, HasDiscretePath G ω 0 u k v := by
  induction k generalizing v with
  | zero =>
    constructor
    · intro hv; exact ⟨v, hv, .refl 0 hk v⟩
    · rintro ⟨u, hu, hp⟩
      cases hp with
      | refl => exact hu
      | stepVert _ _ hrest => have := hrest.le.1; omega
      | stepDiag _ _ _ hrest => have := hrest.le.1; omega
  | succ k ih =>
    rw [discreteEvolve_succ, mem_stepSet]
    constructor
    · rintro (⟨hv, hopen⟩ | ⟨w, hw, hadj, hopen⟩)
      · obtain ⟨u, hu, hp⟩ := (ih (Nat.le_of_succ_le hk) v).mp hv
        exact ⟨u, hu, hp.trans (.stepVert hk hopen (.refl (k + 1) hk v))⟩
      · obtain ⟨u, hu, hp⟩ := (ih (Nat.le_of_succ_le hk) w).mp hw
        exact ⟨u, hu, hp.trans (.stepDiag hk hadj hopen (.refl (k + 1) hk v))⟩
    · rintro ⟨u, hu, hp⟩
      have hstep : ∀ {a b : ℕ} {x y : V}, HasDiscretePath G ω a x b y → a ≤ k → b = k + 1 →
          (HasDiscretePath G ω a x k y ∧ ω (⟨k, hk⟩, .inl y) = true) ∨
          ∃ w, HasDiscretePath G ω a x k w ∧ G.Adj w y ∧ ω (⟨k, hk⟩, .inr (w, y)) = true := by
        intro a b x y h
        induction h with
        | refl m _ z => intro h1 h2; omega
        | @stepVert m j hm x' y' hopen hrest ihp =>
          intro h1 h2
          rcases Nat.lt_or_eq_of_le h1 with hlt | rfl
          · rcases ihp hlt h2 with ⟨hp', ho⟩ | ⟨w, hp', hadj, ho⟩
            · exact Or.inl ⟨.stepVert hm hopen hp', ho⟩
            · exact Or.inr ⟨w, .stepVert hm hopen hp', hadj, ho⟩
          · cases hrest with
            | refl => exact Or.inl ⟨.refl m (Nat.le_of_succ_le hk) x', hopen⟩
            | stepVert _ _ hr => have := hr.le.1; omega
            | stepDiag _ _ _ hr => have := hr.le.1; omega
        | @stepDiag m j hm x' w' y' hadj hopen hrest ihp =>
          intro h1 h2
          rcases Nat.lt_or_eq_of_le h1 with hlt | rfl
          · rcases ihp hlt h2 with ⟨hp', ho⟩ | ⟨w, hp', hadj', ho⟩
            · exact Or.inl ⟨.stepDiag hm hadj hopen hp', ho⟩
            · exact Or.inr ⟨w, .stepDiag hm hadj hopen hp', hadj', ho⟩
          · cases hrest with
            | refl => exact Or.inr ⟨x', .refl m (Nat.le_of_succ_le hk) x', hadj, hopen⟩
            | stepVert _ _ hr => have := hr.le.1; omega
            | stepDiag _ _ _ hr => have := hr.le.1; omega
      rcases hstep hp (Nat.zero_le k) rfl with ⟨hp', ho⟩ | ⟨w, hp', hadj, ho⟩
      · exact Or.inl ⟨(ih (Nat.le_of_succ_le hk) v).mpr ⟨u, hu, hp'⟩, ho⟩
      · exact Or.inr ⟨w, (ih (Nat.le_of_succ_le hk) w).mpr ⟨u, hu, hp'⟩, hadj, ho⟩

/-- Pointwise evaluation of `(discreteOp G p q)^[K] infectedMassObs {o}` as the sum of path
probabilities over all target vertices `y : V`. -/
theorem discreteOp_iter_infectedMassObs_singleton (G : SimpleGraph V) (K : ℕ) (p q : ℝ) (o : V) :
    ((discreteOp G p q)^[K] infectedMassObs) {o} =
      ∑ y : V, bernProb (stParam G K p q) (fun ω ↦ HasDiscretePath G ω 0 o K y) := by
  classical
  rw [← bernExp_discreteEvolve_eq_iter]
  have hcard (ω : Fin K × StepEdge V → Bool) :
      infectedMassObs (discreteEvolve G ω K le_rfl {o}) =
        ∑ y : V, Set.indicator {ω' | HasDiscretePath G ω' 0 o K y} (fun _ ↦ (1 : ℝ)) ω := by
    rw [infectedMassObs_apply]
    have hsum : ∑ y : V, (if y ∈ discreteEvolve G ω K le_rfl {o} then (1 : ℝ) else 0) =
        ((discreteEvolve G ω K le_rfl {o}).card : ℝ) := by simp
    rw [← hsum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hiff : y ∈ discreteEvolve G ω K le_rfl {o} ↔ HasDiscretePath G ω 0 o K y := by
      rw [mem_discreteEvolve_iff]; simp
    by_cases h : HasDiscretePath G ω 0 o K y
    · simp [Set.indicator, h, hiff.mpr h]
    · simp [Set.indicator, h, mt hiff.mp h]
  simp_rw [hcard, bernProb_def]
  exact bernExp_sum Finset.univ _ _

/-- Pointwise evaluation of `(discreteOp G p q)^[K] contactSurvObs {o}` as the probability of an
open path from `(0, o)` to level `K`. -/
theorem discreteOp_iter_contactSurvObs_singleton (G : SimpleGraph V) (K : ℕ) (p q : ℝ) (o : V) :
    ((discreteOp G p q)^[K] contactSurvObs) {o} =
      bernProb (stParam G K p q) (fun ω ↦ ∃ y : V, HasDiscretePath G ω 0 o K y) := by
  classical
  rw [← bernExp_discreteEvolve_eq_iter, bernProb_def]
  simp only [bernExp_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  congr 1
  rw [contactSurvObs_def]
  have hne : (discreteEvolve G ω K le_rfl {o}).Nonempty ↔
      ∃ y : V, HasDiscretePath G ω 0 o K y := by
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨u, hu, hp⟩ := (mem_discreteEvolve_iff G ω le_rfl {o} y).mp hy
      rw [Finset.mem_singleton.mp hu] at hp
      exact ⟨y, hp⟩
    · rintro ⟨y, hp⟩
      exact ⟨y, (mem_discreteEvolve_iff G ω le_rfl {o} y).mpr ⟨o, Finset.mem_singleton_self o, hp⟩⟩
  by_cases h : ∃ y : V, HasDiscretePath G ω 0 o K y
  · simp [Set.indicator, h, hne.mpr h]
  · simp [Set.indicator, h, mt hne.mp h]

end DiscreteContact

/-! ### Quantitative Trotter–Lie convergence to `contactSemigroup` -/

section TrotterLie

variable {V : Type*} [Fintype V]

private theorem one_sub_prod_one_sub_le_sum {α : Type*} (s : Finset α) (a : α → ℝ)
    (ha0 : ∀ x ∈ s, 0 ≤ a x) (ha1 : ∀ x ∈ s, a x ≤ 1) :
    1 - ∏ x ∈ s, (1 - a x) ≤ ∑ x ∈ s, a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hprod_nn : 0 ≤ ∏ y ∈ t, (1 - a y) :=
      Finset.prod_nonneg fun y hy ↦ sub_nonneg.mpr (ha1 y (Finset.mem_insert_of_mem hy))
    have hprod_le : ∏ y ∈ t, (1 - a y) ≤ 1 :=
      Finset.prod_le_one₀ (fun y hy ↦ sub_nonneg.mpr (ha1 y (Finset.mem_insert_of_mem hy)))
        (fun y hy ↦ by linarith [ha0 y (Finset.mem_insert_of_mem hy)])
    have hax0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x t)
    have hih := ih (fun y hy ↦ ha0 y (Finset.mem_insert_of_mem hy))
      (fun y hy ↦ ha1 y (Finset.mem_insert_of_mem hy))
    nlinarith

/-- Quantitative one-step first-order expansion of `discreteOp G p q f ξ` in `p` and `1 - q`. -/
theorem abs_discreteOp_sub_firstOrder_le (G : SimpleGraph V)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : Finset V → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ η, |f η| ≤ C) (ξ : Finset V) :
    |discreteOp G p q f ξ -
      (f ξ + (1 - q) * (∑ u : V, (f (contactRecoveryJump u ξ) - f ξ)) +
        p * (∑ u : V, ∑ v : V, Set.indicator {x : V × V | G.Adj x.1 x.2}
          (fun x ↦ f (contactArrowJump G x.1 x.2 ξ) - f ξ) (u, v)))| ≤
      4 * C * ((Fintype.card (StepEdge V) : ℝ) ^ 2) * (p + (1 - q)) ^ 2 := by
  classical
  let π := stepParam G p q
  have hπ : ∀ e, 0 ≤ π e ∧ π e ≤ 1 := stepParam_mem_Icc G hp0 hp1 hq0 hq1
  let r : ℝ := p + (1 - q)
  have hr : 0 ≤ r := add_nonneg hp0 (sub_nonneg.mpr hq1)
  let actSet : Finset (StepEdge V) := Finset.univ.filter fun e ↦
    match e with
    | .inl u => u ∈ ξ
    | .inr (u, v) => u ∈ ξ ∧ G.Adj u v
  let fires : (StepEdge V → Bool) → StepEdge V → Bool := fun c e ↦
    match e with
    | .inl u => decide (u ∈ ξ) && !c (.inl u)
    | .inr (u, v) => decide (u ∈ ξ ∧ G.Adj u v) && c (.inr (u, v))
  let fired (c : StepEdge V → Bool) : Finset (StepEdge V) :=
    actSet.filter fun e ↦ fires c e = true
  let pFire : StepEdge V → ℝ := fun e ↦
    match e with
    | .inl _ => 1 - q
    | .inr _ => p
  have hpFire_bounds (e : StepEdge V) : 0 ≤ pFire e ∧ pFire e ≤ r := by
    rcases e with u | ⟨u, v⟩ <;> dsimp [pFire, r] <;> constructor <;> linarith
  have hpFire_le_one (e : StepEdge V) : pFire e ≤ 1 := by
    rcases e with u | ⟨u, v⟩ <;> dsimp [pFire] <;> linarith
  let jumpOf (e : StepEdge V) : Finset V :=
    match e with
    | .inl u => contactRecoveryJump u ξ
    | .inr (u, v) => contactArrowJump G u v ξ
  have hstep_zero (c : StepEdge V → Bool) (hc : fired c = ∅) : stepSet G c ξ = ξ := by
    ext v
    rw [mem_stepSet]
    constructor
    · rintro (⟨hv, _⟩ | ⟨u, hu, hadj, hopen⟩)
      · exact hv
      · exfalso
        have hmem : (.inr (u, v) : StepEdge V) ∈ fired c := by
          simp [fired, actSet, fires, hu, hadj, hopen]
        rw [hc] at hmem; exact Finset.notMem_empty _ hmem
    · intro hv
      refine Or.inl ⟨hv, ?_⟩
      by_contra hfalse
      have hcf : c (.inl v) = false := Bool.eq_false_iff.mpr hfalse
      have hmem : (.inl v : StepEdge V) ∈ fired c := by
        simp [fired, actSet, fires, hv, hcf]
      rw [hc] at hmem; exact Finset.notMem_empty _ hmem
  have hstep_single (c : StepEdge V → Bool) {e : StepEdge V} (he : e ∈ actSet)
      (hc : fired c = {e}) : stepSet G c ξ = jumpOf e := by
    rcases e with u₀ | ⟨u₀, v₀⟩
    · have hu₀ : u₀ ∈ ξ := by simpa [actSet] using he
      have hcu₀ : c (.inl u₀) = false := by
        have hm : (.inl u₀ : StepEdge V) ∈ fired c := hc ▸ Finset.mem_singleton_self _
        simpa [fired, fires, hu₀] using (Finset.mem_filter.mp hm).2
      ext v
      rw [mem_stepSet, show jumpOf (.inl u₀) = contactRecoveryJump u₀ ξ from rfl,
        mem_contactRecoveryJump]
      constructor
      · rintro (⟨hv, hcv⟩ | ⟨u, hu, hadj, hopen⟩)
        · refine ⟨hv, fun hvu ↦ ?_⟩
          subst hvu; rw [hcu₀] at hcv; cases hcv
        · exfalso
          have hm : (.inr (u, v) : StepEdge V) ∈ fired c := by
            simp [fired, actSet, fires, hu, hadj, hopen]
          rw [hc, Finset.mem_singleton] at hm; cases hm
      · rintro ⟨hv, hvu⟩
        refine Or.inl ⟨hv, ?_⟩
        by_contra hfalse
        have hcf : c (.inl v) = false := Bool.eq_false_iff.mpr hfalse
        have hm : (.inl v : StepEdge V) ∈ fired c := by
          simp [fired, actSet, fires, hv, hcf]
        rw [hc, Finset.mem_singleton] at hm
        exact hvu (Sum.inl.inj hm)
    · have hu₀ : u₀ ∈ ξ ∧ G.Adj u₀ v₀ := by simpa [actSet] using he
      have hcu₀ : c (.inr (u₀, v₀)) = true := by
        have hm : (.inr (u₀, v₀) : StepEdge V) ∈ fired c := hc ▸ Finset.mem_singleton_self _
        simpa [fired, fires, hu₀.1, hu₀.2] using (Finset.mem_filter.mp hm).2
      ext v
      rw [mem_stepSet, show jumpOf (.inr (u₀, v₀)) = contactArrowJump G u₀ v₀ ξ from rfl,
        mem_contactArrowJump]
      constructor
      · rintro (⟨hv, _⟩ | ⟨u, hu, hadj, hopen⟩)
        · exact Or.inl hv
        · have hm : (.inr (u, v) : StepEdge V) ∈ fired c := by
            simp [fired, actSet, fires, hu, hadj, hopen]
          rw [hc, Finset.mem_singleton] at hm
          rcases Prod.mk.inj (Sum.inr.inj hm) with ⟨rfl, rfl⟩
          exact Or.inr ⟨rfl, hu, hadj⟩
      · rintro (hv | ⟨rfl, _, _⟩)
        · refine Or.inl ⟨hv, ?_⟩
          by_contra hfalse
          have hcf : c (.inl v) = false := Bool.eq_false_iff.mpr hfalse
          have hm : (.inl v : StepEdge V) ∈ fired c := by
            simp [fired, actSet, fires, hv, hcf]
          rw [hc, Finset.mem_singleton] at hm; cases hm
        · exact Or.inr ⟨u₀, hu₀.1, hu₀.2, hcu₀⟩
  have hfirstOrder_eq :
      (1 - q) * (∑ u : V, (f (contactRecoveryJump u ξ) - f ξ)) +
        p * (∑ u : V, ∑ v : V, Set.indicator {x : V × V | G.Adj x.1 x.2}
          (fun x ↦ f (contactArrowJump G x.1 x.2 ξ) - f ξ) (u, v)) =
      ∑ e ∈ actSet, pFire e * (f (jumpOf e) - f ξ) := by
    have hact_split : ∑ e ∈ actSet, pFire e * (f (jumpOf e) - f ξ) =
        (∑ u : V, if u ∈ ξ then (1 - q) * (f (contactRecoveryJump u ξ) - f ξ) else 0) +
        (∑ x : V × V, if x.1 ∈ ξ ∧ G.Adj x.1 x.2 then
          p * (f (contactArrowJump G x.1 x.2 ξ) - f ξ) else 0) := by
      rw [Finset.sum_filter, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun u _ ↦ by by_cases h : u ∈ ξ <;> simp [h, pFire, jumpOf]
      · refine Finset.sum_congr rfl fun x _ ↦ by
          rcases x with ⟨u, v⟩
          by_cases h : u ∈ ξ ∧ G.Adj u v <;> simp [h, pFire, jumpOf]
    rw [hact_split]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u ∈ ξ
      · simp [hu]
      · have hno : contactRecoveryJump u ξ = ξ := by
          ext x; simp only [mem_contactRecoveryJump]
          exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun hxu ↦ hu (hxu ▸ hx)⟩⟩
        simp [hu, hno]
    · rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hadj : G.Adj u v
      · rw [Set.indicator_of_mem (show (u, v) ∈ {x : V × V | G.Adj x.1 x.2} from hadj)]
        by_cases hu : u ∈ ξ
        · simp [hu, hadj]
        · have hno : contactArrowJump G u v ξ = ξ := by ext x; simp [hu]
          simp [hu, hno]
      · rw [Set.indicator_of_notMem (show (u, v) ∉ {x : V × V | G.Adj x.1 x.2} from hadj)]
        simp [hadj]
  have hsingle_prob (e : StepEdge V) (he : e ∈ actSet) :
      bernProb π (fun c ↦ fired c = {e}) =
        pFire e * ∏ e' ∈ actSet.erase e, (1 - pFire e') := by
    let ι : actSet → StepEdge V := Subtype.val
    have hι : Function.Injective ι := Subtype.val_injective
    let P_act : (actSet → Bool) → Prop := fun b ↦
      ∀ x : actSet,
        (match x.1 with | .inl _ => !b x | .inr _ => b x) = decide (x.1 = e)
    have hpred (c : StepEdge V → Bool) : (fired c = {e}) ↔ P_act (c ∘ ι) := by
      constructor
      · intro h x
        have hmem : x.1 ∈ fired c ↔ x.1 = e := by rw [h, Finset.mem_singleton]
        have hfire : fires c x.1 = true ↔
            (match x.1 with | .inl _ => !c x.1 | .inr _ => c x.1) = true := by
          rcases x with ⟨y, hy⟩
          cases y with
          | inl u =>
            have hu : u ∈ ξ := by simpa [actSet] using hy
            simp [fires, hu]
          | inr uv =>
            rcases uv with ⟨u, v⟩
            have huv : u ∈ ξ ∧ G.Adj u v := by simpa [actSet] using hy
            simp [fires, huv.1, huv.2]
        have hiff : (match x.1 with | .inl _ => !c x.1 | .inr _ => c x.1) = true ↔ x.1 = e := by
          rw [← hfire, ← hmem]
          simp [fired, x.2]
        by_cases hxe : x.1 = e
        · have ht := hiff.mpr hxe
          simpa [hxe, ι] using ht
        · have hf : (match x.1 with | .inl _ => !c x.1 | .inr _ => c x.1) = false :=
            Bool.eq_false_iff.mpr fun ht ↦ hxe (hiff.mp ht)
          simpa [hxe, ι] using hf
      · intro h
        ext y
        rw [Finset.mem_singleton]
        by_cases hy : y ∈ actSet
        · have hx := h ⟨y, hy⟩
          rw [show y ∈ fired c ↔ fires c y = true by simp [fired, hy]]
          cases y with
          | inl u =>
            have hu : u ∈ ξ := by simpa [actSet] using hy
            simp only [fires, hu, decide_true, Bool.true_and]
            simpa [ι] using congrArg (· = true) hx
          | inr uv =>
            rcases uv with ⟨u, v⟩
            have huv : u ∈ ξ ∧ G.Adj u v := by simpa [actSet] using hy
            simp only [fires, huv.1, huv.2, and_self, decide_true, Bool.true_and]
            simpa [ι] using congrArg (· = true) hx
        · simp only [fired, Finset.mem_filter, hy, false_and, false_iff]
          rintro rfl; exact hy he
    rw [bernProb_congr π hpred, bernProb_comp_inj hι (fun _ ↦ rfl), bernProb_def]
    let b₀ : actSet → Bool := fun x ↦
      match x.1 with
      | .inl _ => !(decide (x.1 = e))
      | .inr _ => decide (x.1 = e)
    have huniq (b : actSet → Bool) : P_act b ↔ b = b₀ := by
      constructor
      · intro h; ext x
        have hx := h x
        rcases x with ⟨y, hy⟩
        cases y with
        | inl u =>
          dsimp only at hx
          simpa [b₀] using congrArg not hx
        | inr uv =>
          rcases uv with ⟨u, v⟩
          simpa [b₀] using hx
      · rintro rfl ⟨y, hy⟩
        cases y with
        | inl u => simp [b₀]
        | inr uv => rcases uv with ⟨u, v⟩; simp [b₀]
    rw [bernExp_def]
    have hset : {b | P_act b} = {b | b = b₀} := Set.ext huniq
    rw [hset]
    rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ by simp [Set.indicator, hb])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Set.indicator_of_mem (show b₀ ∈ {b | b = b₀} from rfl), mul_one, bernWeight_def]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨e, he⟩)]
    congr 1
    · cases e with
      | inl u => simp [b₀, pFire, π, ι]
      | inr uv =>
        rcases uv with ⟨u, v⟩
        have hadj : G.Adj u v := (by simpa [actSet] using he : u ∈ ξ ∧ G.Adj u v).2
        simp [b₀, pFire, π, ι, hadj]
    · refine Finset.prod_bij (fun x _ ↦ x.1)
        (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, (Finset.mem_erase.mp hy).2⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (congrArg Subtype.val h),
            Finset.mem_univ _⟩, rfl⟩)
        (fun x hx ↦ ?_)
      have hne : x.1 ≠ e := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
      rcases x with ⟨y, hy⟩
      cases y with
      | inl u => simp [b₀, pFire, π, ι, hne]
      | inr uv =>
        rcases uv with ⟨u, v⟩
        have hadj : G.Adj u v := (by simpa [actSet] using hy : u ∈ ξ ∧ G.Adj u v).2
        simp [b₀, pFire, π, ι, hne, hadj]
  have hsingle_prob_diff (e : StepEdge V) (he : e ∈ actSet) :
      |bernProb π (fun c ↦ fired c = {e}) - pFire e| ≤ (actSet.card : ℝ) * r ^ 2 := by
    rw [hsingle_prob e he]
    have hprod_le : ∏ e' ∈ actSet.erase e, (1 - pFire e') ≤ 1 :=
      Finset.prod_le_one₀ (fun e' _ ↦ sub_nonneg.mpr (hpFire_le_one e'))
        (fun e' _ ↦ by linarith [(hpFire_bounds e').1])
    have hdiff_nn : 0 ≤ pFire e * (1 - ∏ e' ∈ actSet.erase e, (1 - pFire e')) :=
      mul_nonneg (hpFire_bounds e).1 (sub_nonneg.mpr hprod_le)
    rw [show pFire e * ∏ e' ∈ actSet.erase e, (1 - pFire e') - pFire e =
        -(pFire e * (1 - ∏ e' ∈ actSet.erase e, (1 - pFire e'))) by ring,
      abs_neg, abs_of_nonneg hdiff_nn]
    have h1 := one_sub_prod_one_sub_le_sum (actSet.erase e) pFire
      (fun e' _ ↦ (hpFire_bounds e').1) (fun e' _ ↦ hpFire_le_one e')
    have h2 : ∑ e' ∈ actSet.erase e, pFire e' ≤ (actSet.card : ℝ) * r := by
      calc ∑ e' ∈ actSet.erase e, pFire e'
          ≤ ∑ _e' ∈ actSet.erase e, r := Finset.sum_le_sum fun e' _ ↦ (hpFire_bounds e').2
        _ = ((actSet.erase e).card : ℝ) * r := by simp
        _ ≤ (actSet.card : ℝ) * r := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset e actSet))) hr
    calc pFire e * (1 - ∏ e' ∈ actSet.erase e, (1 - pFire e'))
        ≤ r * ((actSet.card : ℝ) * r) :=
          mul_le_mul (hpFire_bounds e).2 (h1.trans h2) (sub_nonneg.mpr hprod_le) hr
      _ = (actSet.card : ℝ) * r ^ 2 := by ring
  have hprob_fire_single (e : StepEdge V) (he : e ∈ actSet) :
      bernProb π (fun c ↦ fires c e = true) = pFire e := by
    let ι : Unit → StepEdge V := fun _ ↦ e
    have hι : Function.Injective ι := fun _ _ _ ↦ rfl
    let eBool : Bool ≃ (Unit → Bool) := (Equiv.funUnique Unit Bool).symm
    rcases e with u | ⟨u, v⟩
    · have hu : u ∈ ξ := by simpa [actSet] using he
      have hpred : (fun c : StepEdge V → Bool ↦ fires c (.inl u) = true) =
          fun c ↦ (!(c ∘ ι) ()) = true := by
        funext c; simp [fires, hu, ι]
      rw [hpred, bernProb_comp_inj (P := fun b ↦ (!b ()) = true) hι (fun _ ↦ rfl),
        bernProb_def, bernExp_def, ← Equiv.sum_comp eBool, Fintype.sum_bool]
      simp [bernWeight_def, eBool, pFire, π, ι, Set.indicator]
    · have huv : u ∈ ξ ∧ G.Adj u v := by simpa [actSet] using he
      have hpred : (fun c : StepEdge V → Bool ↦ fires c (.inr (u, v)) = true) =
          fun c ↦ (c ∘ ι) () = true := by
        funext c; simp [fires, huv.1, huv.2, ι]
      rw [hpred, bernProb_comp_inj (P := fun b ↦ b () = true) hι (fun _ ↦ rfl),
        bernProb_def, bernExp_def, ← Equiv.sum_comp eBool, Fintype.sum_bool]
      simp [bernWeight_def, eBool, pFire, π, ι, huv.2, Set.indicator]
  have hge2_prob : bernProb π (fun c ↦ 2 ≤ (fired c).card) ≤ (actSet.card : ℝ) ^ 2 * r ^ 2 := by
    have hsub (c : StepEdge V → Bool) (hc : 2 ≤ (fired c).card) :
        ∃ e₁ ∈ actSet, ∃ e₂ ∈ actSet.erase e₁, fires c e₁ = true ∧ fires c e₂ = true := by
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (fired c).card)
      exact ⟨e₁, (Finset.mem_filter.mp he₁).1, e₂,
        Finset.mem_erase.mpr ⟨hne.symm, (Finset.mem_filter.mp he₂).1⟩,
        (Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2⟩
    calc bernProb π (fun c ↦ 2 ≤ (fired c).card)
        ≤ bernProb π (fun c ↦ ∃ e₁ ∈ actSet, ∃ e₂ ∈ actSet.erase e₁,
            fires c e₁ = true ∧ fires c e₂ = true) := bernProb_mono_pred hπ hsub
      _ ≤ ∑ e₁ ∈ actSet, bernProb π (fun c ↦ ∃ e₂ ∈ actSet.erase e₁,
            fires c e₁ = true ∧ fires c e₂ = true) :=
          bernProb_finset_exists_le_sum actSet hπ _
      _ ≤ ∑ e₁ ∈ actSet, ∑ e₂ ∈ actSet.erase e₁,
            bernProb π (fun c ↦ fires c e₁ = true ∧ fires c e₂ = true) :=
          Finset.sum_le_sum fun e₁ _ ↦ bernProb_finset_exists_le_sum (actSet.erase e₁) hπ _
      _ ≤ ∑ _e₁ ∈ actSet, ∑ _e₂ ∈ actSet.erase _e₁, r ^ 2 := by
          refine Finset.sum_le_sum fun e₁ he₁ ↦ Finset.sum_le_sum fun e₂ he₂ ↦ ?_
          have hne : e₂ ≠ e₁ := (Finset.mem_erase.mp he₂).1
          have hind := bernProb_and_of_disjoint π (fun e ↦ e = e₁)
            (A := fun c ↦ fires c e₁ = true) (B := fun c ↦ fires c e₂ = true)
            (fun c c' h ↦ by rcases e₁ with u | ⟨u, v⟩ <;> simp [fires, h _ rfl])
            (fun c c' h ↦ by rcases e₂ with u | ⟨u, v⟩ <;> simp [fires, h _ hne])
          rw [hind, hprob_fire_single e₁ he₁,
            hprob_fire_single e₂ (Finset.mem_erase.mp he₂).2, sq]
          exact mul_le_mul (hpFire_bounds e₁).2 (hpFire_bounds e₂).2
            (hpFire_bounds e₂).1 hr
      _ ≤ (actSet.card : ℝ) ^ 2 * r ^ 2 := by
          have hsum : ∑ e₁ ∈ actSet, ∑ _e₂ ∈ actSet.erase e₁, r ^ 2 ≤
              ∑ _e₁ ∈ actSet, (actSet.card : ℝ) * r ^ 2 := by
            refine Finset.sum_le_sum fun e₁ _ ↦ ?_
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset e₁ actSet))) (sq_nonneg r)
          exact hsum.trans_eq (by simp [sq, mul_assoc])
  -- Decompose `discreteOp G p q f ξ - f ξ` by `(fired c).card = 0, 1, ≥ 2`
  have hdecomp : discreteOp G p q f ξ - f ξ =
      (∑ e ∈ actSet, bernProb π (fun c ↦ fired c = {e}) * (f (jumpOf e) - f ξ)) +
      bernExp π (fun c ↦ if 2 ≤ (fired c).card then f (stepSet G c ξ) - f ξ else 0) := by
    rw [discreteOp_def,
      show bernExp π (fun c ↦ f (stepSet G c ξ)) - f ξ =
        bernExp π (fun c ↦ f (stepSet G c ξ) - f ξ) by rw [bernExp_sub, bernExp_const]]
    have hpt (c : StepEdge V → Bool) :
        f (stepSet G c ξ) - f ξ =
          (∑ e ∈ actSet, Set.indicator {c' | fired c' = {e}} (fun _ ↦ (1 : ℝ)) c *
            (f (jumpOf e) - f ξ)) +
          (if 2 ≤ (fired c).card then f (stepSet G c ξ) - f ξ else 0) := by
      rcases hcard : (fired c).card with _ | _ | k
      · have hem : fired c = ∅ := Finset.card_eq_zero.mp hcard
        rw [hstep_zero c hem, sub_self]
        have h0 : ∀ e ∈ actSet, fired c ≠ {e} := fun e _ h ↦ by
          rw [hem] at h; exact Finset.singleton_ne_empty e h.symm
        rw [Finset.sum_eq_zero fun e he ↦ by simp [Set.indicator, h0 e he]]
        simp
      · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hcard
        have he₀_act : e₀ ∈ actSet :=
          (Finset.mem_filter.mp (he₀ ▸ Finset.mem_singleton_self e₀)).1
        rw [hstep_single c he₀_act he₀,
          Finset.sum_eq_single e₀
            (fun e _ hne ↦ by
              have hne' : fired c ≠ {e} := by
                rw [he₀]; intro h; exact hne (Finset.singleton_injective h).symm
              simp [Set.indicator, hne'])
            (fun h ↦ absurd he₀_act h)]
        simp [Set.indicator, he₀]
      · have hne1 : ∀ e ∈ actSet, fired c ≠ {e} := fun e _ h ↦ by
          have := congrArg Finset.card h; simp at this; omega
        rw [Finset.sum_eq_zero fun e he ↦ by simp [Set.indicator, hne1 e he], zero_add]
        simp
    rw [show (fun c ↦ f (stepSet G c ξ) - f ξ) = _ from funext hpt, bernExp_add, bernExp_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [bernProb_def, bernExp_def, bernExp_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  rw [show discreteOp G p q f ξ -
        (f ξ + (1 - q) * (∑ u : V, (f (contactRecoveryJump u ξ) - f ξ)) +
          p * (∑ u : V, ∑ v : V, Set.indicator {x : V × V | G.Adj x.1 x.2}
            (fun x ↦ f (contactArrowJump G x.1 x.2 ξ) - f ξ) (u, v))) =
      (discreteOp G p q f ξ - f ξ) -
        ((1 - q) * (∑ u : V, (f (contactRecoveryJump u ξ) - f ξ)) +
          p * (∑ u : V, ∑ v : V, Set.indicator {x : V × V | G.Adj x.1 x.2}
            (fun x ↦ f (contactArrowJump G x.1 x.2 ξ) - f ξ) (u, v))) by ring,
    hdecomp, hfirstOrder_eq]
  rw [show (∑ e ∈ actSet, bernProb π (fun c ↦ fired c = {e}) * (f (jumpOf e) - f ξ)) +
        bernExp π (fun c ↦ if 2 ≤ (fired c).card then f (stepSet G c ξ) - f ξ else 0) -
        ∑ e ∈ actSet, pFire e * (f (jumpOf e) - f ξ) =
      (∑ e ∈ actSet, (bernProb π (fun c ↦ fired c = {e}) - pFire e) * (f (jumpOf e) - f ξ)) +
        bernExp π (fun c ↦ if 2 ≤ (fired c).card then f (stepSet G c ξ) - f ξ else 0) by
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun e _ ↦ by ring]
  have hdiff_bd (η : Finset V) : |f η - f ξ| ≤ 2 * C := by
    calc |f η - f ξ| ≤ |f η| + |f ξ| := abs_sub _ _
      _ ≤ C + C := add_le_add (hf η) (hf ξ)
      _ = 2 * C := by ring
  have hterm1 : |∑ e ∈ actSet,
        (bernProb π (fun c ↦ fired c = {e}) - pFire e) * (f (jumpOf e) - f ξ)| ≤
      2 * C * (actSet.card : ℝ) ^ 2 * r ^ 2 := by
    calc |∑ e ∈ actSet, (bernProb π (fun c ↦ fired c = {e}) - pFire e) * (f (jumpOf e) - f ξ)|
        ≤ ∑ e ∈ actSet,
            |(bernProb π (fun c ↦ fired c = {e}) - pFire e) * (f (jumpOf e) - f ξ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ actSet, ((actSet.card : ℝ) * r ^ 2) * (2 * C) := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hsingle_prob_diff e he) (hdiff_bd _) (abs_nonneg _) (by positivity)
      _ = 2 * C * (actSet.card : ℝ) ^ 2 * r ^ 2 := by simp [sq]; ring
  have hterm2 : |bernExp π (fun c ↦ if 2 ≤ (fired c).card then f (stepSet G c ξ) - f ξ else 0)| ≤
      2 * C * (actSet.card : ℝ) ^ 2 * r ^ 2 := by
    rw [bernExp_def]
    calc |∑ c : StepEdge V → Bool, bernWeight π c *
            (if 2 ≤ (fired c).card then f (stepSet G c ξ) - f ξ else 0)|
        ≤ ∑ c : StepEdge V → Bool,
            |bernWeight π c * (if 2 ≤ (fired c).card then f (stepSet G c ξ) - f ξ else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : StepEdge V → Bool,
            bernWeight π c * (if 2 ≤ (fired c).card then 2 * C else 0) := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (bernWeight_nonneg hπ c)]
          refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg hπ c)
          split_ifs <;> [exact hdiff_bd _; simp]
      _ = (2 * C) * bernProb π (fun c ↦ 2 ≤ (fired c).card) := by
          rw [bernProb_def, bernExp_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases h : 2 ≤ (fired c).card <;> simp [Set.indicator, h]; ring
      _ ≤ (2 * C) * ((actSet.card : ℝ) ^ 2 * r ^ 2) :=
          mul_le_mul_of_nonneg_left hge2_prob (by positivity)
      _ = 2 * C * (actSet.card : ℝ) ^ 2 * r ^ 2 := by ring
  have hcard_le : (actSet.card : ℝ) ≤ (Fintype.card (StepEdge V) : ℝ) := by
    exact_mod_cast Finset.card_le_univ actSet
  have hsq_le : (actSet.card : ℝ) ^ 2 ≤ (Fintype.card (StepEdge V) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2
  calc |(∑ e ∈ actSet, (bernProb π (fun c ↦ fired c = {e}) - pFire e) * (f (jumpOf e) - f ξ)) +
          bernExp π (fun c ↦ if 2 ≤ (fired c).card then f (stepSet G c ξ) - f ξ else 0)|
      ≤ 2 * C * (actSet.card : ℝ) ^ 2 * r ^ 2 + 2 * C * (actSet.card : ℝ) ^ 2 * r ^ 2 :=
        (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    _ = 4 * C * (actSet.card : ℝ) ^ 2 * r ^ 2 := by ring
    _ ≤ 4 * C * (Fintype.card (StepEdge V) : ℝ) ^ 2 * r ^ 2 := by
        have hnn : 0 ≤ 4 * C := by positivity
        have := mul_le_mul_of_nonneg_left hsq_le hnn
        exact mul_le_mul_of_nonneg_right this (sq_nonneg r)

private theorem abs_contactGenerator_le (G : SimpleGraph V) {rate : ℝ} (hrate : 0 ≤ rate)
    {f : Finset V → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ η, |f η| ≤ C) (ξ : Finset V) :
    |contactGenerator G rate f ξ| ≤
      2 * ((Fintype.card V : ℝ) + rate * (Fintype.card V : ℝ) ^ 2) * C := by
  rw [contactGenerator_apply, max_eq_left hrate]
  have hdiff (η : Finset V) : |f η - f ξ| ≤ 2 * C := by
    calc |f η - f ξ| ≤ |f η| + |f ξ| := abs_sub _ _
      _ ≤ C + C := add_le_add (hf η) (hf ξ)
      _ = 2 * C := by ring
  have h1 : |∑ u : V, (f (contactRecoveryJump u ξ) - f ξ)| ≤ (Fintype.card V : ℝ) * (2 * C) := by
    calc |∑ u : V, (f (contactRecoveryJump u ξ) - f ξ)|
        ≤ ∑ u : V, |f (contactRecoveryJump u ξ) - f ξ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : V, (2 * C) := Finset.sum_le_sum fun u _ ↦ hdiff _
      _ = (Fintype.card V : ℝ) * (2 * C) := by simp
  have h2 : |∑ u : V, ∑ v : V, Set.indicator {p : V × V | G.Adj p.1 p.2}
      (fun p ↦ f (contactArrowJump G p.1 p.2 ξ) - f ξ) (u, v)| ≤
      (Fintype.card V : ℝ) ^ 2 * (2 * C) := by
    calc |∑ u : V, ∑ v : V, Set.indicator {p : V × V | G.Adj p.1 p.2}
            (fun p ↦ f (contactArrowJump G p.1 p.2 ξ) - f ξ) (u, v)|
        ≤ ∑ u : V, |∑ v : V, Set.indicator {p : V × V | G.Adj p.1 p.2}
            (fun p ↦ f (contactArrowJump G p.1 p.2 ξ) - f ξ) (u, v)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : V, (Fintype.card V : ℝ) * (2 * C) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          calc |∑ v : V, Set.indicator {p : V × V | G.Adj p.1 p.2}
                  (fun p ↦ f (contactArrowJump G p.1 p.2 ξ) - f ξ) (u, v)|
              ≤ ∑ v : V, |Set.indicator {p : V × V | G.Adj p.1 p.2}
                  (fun p ↦ f (contactArrowJump G p.1 p.2 ξ) - f ξ) (u, v)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _v : V, (2 * C) := Finset.sum_le_sum fun v _ ↦ by
                by_cases h : G.Adj u v
                · rw [Set.indicator_of_mem (show (u, v) ∈ {p : V × V | G.Adj p.1 p.2} from h)]
                  exact hdiff _
                · rw [Set.indicator_of_notMem (show (u, v) ∉ {p : V × V | G.Adj p.1 p.2} from h),
                    abs_zero]; positivity
            _ = (Fintype.card V : ℝ) * (2 * C) := by simp
      _ = (Fintype.card V : ℝ) ^ 2 * (2 * C) := by simp [sq]; ring
  calc |∑ u : V, (f (contactRecoveryJump u ξ) - f ξ) +
          rate * ∑ u : V, ∑ v : V, Set.indicator {p : V × V | G.Adj p.1 p.2}
            (fun p ↦ f (contactArrowJump G p.1 p.2 ξ) - f ξ) (u, v)|
      ≤ (Fintype.card V : ℝ) * (2 * C) + rate * ((Fintype.card V : ℝ) ^ 2 * (2 * C)) := by
        refine (abs_add_le _ _).trans (add_le_add h1 ?_)
        rw [abs_mul, abs_of_nonneg hrate]
        exact mul_le_mul_of_nonneg_left h2 hrate
    _ = 2 * ((Fintype.card V : ℝ) + rate * (Fintype.card V : ℝ) ^ 2) * C := by ring

private theorem abs_contactSemigroup_le (G : SimpleGraph V) (rate : ℝ) {s : ℝ} (hs : 0 ≤ s)
    {f : Finset V → ℝ} {C : ℝ} (hf : ∀ η, |f η| ≤ C) (ξ : Finset V) :
    |contactSemigroup G rate s f ξ| ≤ C := by
  have h1 : contactSemigroup G rate s f ξ ≤ C := by
    simpa using contactSemigroup_mono_fun G rate hs (fun η ↦ (le_abs_self (f η)).trans (hf η)) ξ
  have h2 : -C ≤ contactSemigroup G rate s f ξ := by
    simpa using contactSemigroup_mono_fun G rate hs
      (fun η ↦ neg_le_of_abs_le (hf η)) ξ
  exact abs_le.mpr ⟨h2, h1⟩

/-- Quantitative second-order Taylor bound for `contactSemigroup G rate s f ξ`. -/
theorem abs_contactSemigroup_sub_firstOrder_le (G : SimpleGraph V) {rate s : ℝ}
    (hrate : 0 ≤ rate) (hs : 0 ≤ s) {f : Finset V → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ η, |f η| ≤ C) (ξ : Finset V) :
    |contactSemigroup G rate s f ξ - (f ξ + s * contactGenerator G rate f ξ)| ≤
      (2 * ((Fintype.card V : ℝ) + rate * (Fintype.card V : ℝ) ^ 2)) ^ 2 * C * s ^ 2 := by
  let B : ℝ := 2 * ((Fintype.card V : ℝ) + rate * (Fintype.card V : ℝ) ^ 2)
  have hB : 0 ≤ B := by positivity
  have hstep1 (g : Finset V → ℝ) (Cg : ℝ) (hCg : 0 ≤ Cg) (hg : ∀ η, |g η| ≤ Cg)
      (r : ℝ) (hr : 0 ≤ r) (η : Finset V) :
      |contactSemigroup G rate r g η - g η| ≤ B * Cg * r := by
    have hderiv (τ : ℝ) (_ : τ ∈ Set.Icc 0 r) :
        HasDerivWithinAt (fun t ↦ contactSemigroup G rate t g η)
          (contactSemigroup G rate τ (contactGenerator G rate g) η) (Set.Icc 0 r) τ :=
      (hasDerivAt_jumpSemigroup_backward (contactJumpRate G rate) g η τ).hasDerivWithinAt
    have hbd (τ : ℝ) (hτ : τ ∈ Set.Icc 0 r) :
        ‖contactSemigroup G rate τ (contactGenerator G rate g) η‖ ≤ B * Cg := by
      rw [Real.norm_eq_abs]
      exact abs_contactSemigroup_le G rate hτ.1
        (fun ζ ↦ abs_contactGenerator_le G hrate hCg hg ζ) η
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd (convex_Icc 0 r)
      ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩
    simpa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hr] using hmvt
  let φ : ℝ → ℝ := fun r ↦ contactSemigroup G rate r f ξ - f ξ - r * contactGenerator G rate f ξ
  have hφ_deriv (r : ℝ) (_ : r ∈ Set.Icc 0 s) :
      HasDerivWithinAt φ
        (contactSemigroup G rate r (contactGenerator G rate f) ξ - contactGenerator G rate f ξ)
        (Set.Icc 0 s) r := by
    have hd1 : HasDerivAt (fun t ↦ contactSemigroup G rate t f ξ)
        (contactSemigroup G rate r (contactGenerator G rate f) ξ) r :=
      hasDerivAt_jumpSemigroup_backward (contactJumpRate G rate) f ξ r
    have hd2 : HasDerivAt (fun _ : ℝ ↦ f ξ) 0 r := hasDerivAt_const r (f ξ)
    have hd3 : HasDerivAt (fun t ↦ t * contactGenerator G rate f ξ)
        (contactGenerator G rate f ξ) r := by
      simpa using (hasDerivAt_id r).mul_const (contactGenerator G rate f ξ)
    exact ((hd1.fun_sub hd2).fun_sub hd3).congr_deriv (by ring) |>.hasDerivWithinAt
  have hφ_bd (r : ℝ) (hr : r ∈ Set.Icc 0 s) :
      ‖contactSemigroup G rate r (contactGenerator G rate f) ξ - contactGenerator G rate f ξ‖ ≤
        B ^ 2 * C * s := by
    rw [Real.norm_eq_abs]
    have h1 := hstep1 (contactGenerator G rate f) (B * C) (mul_nonneg hB hC)
      (fun η ↦ abs_contactGenerator_le G hrate hC hf η) r hr.1 ξ
    calc |contactSemigroup G rate r (contactGenerator G rate f) ξ - contactGenerator G rate f ξ|
        ≤ B * (B * C) * r := h1
      _ ≤ B * (B * C) * s := mul_le_mul_of_nonneg_left hr.2 (by positivity)
      _ = B ^ 2 * C * s := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bd (convex_Icc 0 s)
    ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs] at hmvt
  simpa only [φ, sub_sub] using hmvt.trans_eq (by dsimp only [B]; ring)

private theorem abs_discreteOp_iter_sub_contactSemigroup_le (G : SimpleGraph V)
    {p q lam mu h : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hmu : 0 < mu) (hh : 0 ≤ h)
    {ε : ℝ} (hstep : ∀ (g : Finset V → ℝ) (C : ℝ), 0 ≤ C → (∀ η, |g η| ≤ C) →
      ∀ ξ, |discreteOp G p q g ξ - contactSemigroup G (lam / mu) (mu * h) g ξ| ≤ ε * C)
    (M : ℕ) {f : Finset V → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ η, |f η| ≤ C) (ξ : Finset V) :
    |((discreteOp G p q)^[M] f) ξ - contactSemigroup G (lam / mu) (mu * ((M : ℝ) * h)) f ξ| ≤
      (M : ℝ) * ε * C := by
  induction M generalizing ξ with
  | zero => simp
  | succ k ih =>
    have htime : mu * (((k + 1 : ℕ) : ℝ) * h) = mu * h + mu * ((k : ℝ) * h) := by
      push_cast; ring
    rw [Function.iterate_succ_apply', htime, contactSemigroup_add]
    let g₁ : Finset V → ℝ := (discreteOp G p q)^[k] f
    let g₂ : Finset V → ℝ := contactSemigroup G (lam / mu) (mu * ((k : ℝ) * h)) f
    have hsplit : discreteOp G p q g₁ ξ - contactSemigroup G (lam / mu) (mu * h) g₂ ξ =
        discreteOp G p q (fun η ↦ g₁ η - g₂ η) ξ +
          (discreteOp G p q g₂ ξ - contactSemigroup G (lam / mu) (mu * h) g₂ ξ) := by
      rw [discreteOp_sub]; ring
    rw [hsplit]
    have ht1 : |discreteOp G p q (fun η ↦ g₁ η - g₂ η) ξ| ≤ (k : ℝ) * ε * C :=
      abs_discreteOp_le G hp0 hp1 hq0 hq1 (fun η ↦ ih η) ξ
    have hg2_bd (η : Finset V) : |g₂ η| ≤ C :=
      abs_contactSemigroup_le G (lam / mu)
        (mul_nonneg hmu.le (mul_nonneg (Nat.cast_nonneg k) hh)) hf η
    have ht2 : |discreteOp G p q g₂ ξ - contactSemigroup G (lam / mu) (mu * h) g₂ ξ| ≤ ε * C :=
      hstep g₂ C hC hg2_bd ξ
    calc |discreteOp G p q (fun η ↦ g₁ η - g₂ η) ξ +
            (discreteOp G p q g₂ ξ - contactSemigroup G (lam / mu) (mu * h) g₂ ξ)|
        ≤ (k : ℝ) * ε * C + ε * C := (abs_add_le _ _).trans (add_le_add ht1 ht2)
      _ = ((k + 1 : ℕ) : ℝ) * ε * C := by push_cast; ring

/-- **Trotter–Lie convergence**: as $M \to \infty$, if $p_M = \lambda (T/M) + o(1/M)$ and
$1 - q_M = \mu (T/M) + o(1/M)$, then
`(discreteOp G (p M) (q M))^[M] f ξ → contactSemigroup G (lam / mu) (mu * T) f ξ`. -/
theorem tendsto_discreteOp_iter_contactSemigroup (G : SimpleGraph V)
    {lam mu T : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (hT : 0 ≤ T)
    {p q : ℕ → ℝ}
    (hpq : ∀ᶠ M : ℕ in atTop, 0 ≤ p M ∧ p M ≤ 1 ∧ 0 ≤ q M ∧ q M ≤ 1)
    (hp_lim : Tendsto (fun M : ℕ ↦ (M : ℝ) * |p M - lam * (T / M)|) atTop (𝓝 0))
    (hq_lim : Tendsto (fun M : ℕ ↦ (M : ℝ) * |(1 - q M) - mu * (T / M)|) atTop (𝓝 0))
    (f : Finset V → ℝ) (ξ : Finset V) :
    Tendsto (fun M : ℕ ↦ ((discreteOp G (p M) (q M))^[M] f) ξ) atTop
      (𝓝 (contactSemigroup G (lam / mu) (mu * T) f ξ)) := by
  let C : ℝ := ∑ η : Finset V, |f η|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hf : ∀ η, |f η| ≤ C := fun η ↦
    Finset.single_le_sum (f := fun ζ ↦ |f ζ|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ η)
  let N_e : ℝ := (Fintype.card (StepEdge V) : ℝ)
  let N_v : ℝ := (Fintype.card V : ℝ)
  let B : ℝ := 2 * (N_v + (lam / mu) * N_v ^ 2)
  let err : ℕ → ℝ := fun M ↦
    (M : ℝ) * (4 * N_e ^ 2 * (p M + (1 - q M)) ^ 2 +
      2 * (N_v + N_v ^ 2) * (|(1 - q M) - mu * (T / M)| + |p M - lam * (T / M)|) +
      B ^ 2 * (mu * (T / M)) ^ 2) * C
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have hinv : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hM_sq : Tendsto (fun M : ℕ ↦ (M : ℝ) * (mu * (T / M)) ^ 2) atTop (𝓝 0) := by
      have hev : (fun M : ℕ ↦ (M : ℝ) * (mu * (T / M)) ^ 2) =ᶠ[atTop]
          fun M : ℕ ↦ (mu * T) ^ 2 * (M : ℝ)⁻¹ := by
        filter_upwards [Filter.eventually_gt_atTop 0] with M hM
        have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        field_simp [hMne]
      have hlim : Tendsto (fun M : ℕ ↦ (mu * T) ^ 2 * (M : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using hinv.const_mul ((mu * T) ^ 2)
      exact hlim.congr' hev.symm
    have hMp_bound : Tendsto (fun M : ℕ ↦ (M : ℝ) * |p M - lam * (T / M)| + lam * T) atTop
        (𝓝 (lam * T)) := by simpa using hp_lim.add_const (lam * T)
    have hMq_bound : Tendsto (fun M : ℕ ↦ (M : ℝ) * |(1 - q M) - mu * (T / M)| + mu * T) atTop
        (𝓝 (mu * T)) := by simpa using hq_lim.add_const (mu * T)
    have hMr : Tendsto (fun M : ℕ ↦ (M : ℝ) * (p M + (1 - q M)) ^ 2) atTop (𝓝 0) := by
      have hdom : Tendsto (fun M : ℕ ↦
          (((M : ℝ) * |p M - lam * (T / M)| + lam * T) +
            ((M : ℝ) * |(1 - q M) - mu * (T / M)| + mu * T)) ^ 2 * (M : ℝ)⁻¹)
          atTop (𝓝 0) := by
        simpa using ((hMp_bound.add hMq_bound).pow 2).mul hinv
      refine squeeze_zero' ?_ ?_ hdom
      · filter_upwards with M; positivity
      · filter_upwards [hpq, Filter.eventually_gt_atTop 0] with M ⟨hp0, _, _, hq1⟩ hM
        have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
        have hp_le : p M ≤ |p M - lam * (T / M)| + lam * (T / M) := by
          linarith [le_abs_self (p M - lam * (T / M))]
        have hq_le : 1 - q M ≤ |(1 - q M) - mu * (T / M)| + mu * (T / M) := by
          linarith [le_abs_self ((1 - q M) - mu * (T / M))]
        have hsum_le : (M : ℝ) * (p M + (1 - q M)) ≤
            ((M : ℝ) * |p M - lam * (T / M)| + lam * T) +
              ((M : ℝ) * |(1 - q M) - mu * (T / M)| + mu * T) := by
          have h1 : (M : ℝ) * (lam * (T / M)) = lam * T := by field_simp [hMpos.ne']
          have h2 : (M : ℝ) * (mu * (T / M)) = mu * T := by field_simp [hMpos.ne']
          nlinarith
        have hsq : ((M : ℝ) * (p M + (1 - q M))) ^ 2 ≤
            (((M : ℝ) * |p M - lam * (T / M)| + lam * T) +
              ((M : ℝ) * |(1 - q M) - mu * (T / M)| + mu * T)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum_le 2
        have heq : (M : ℝ) * (p M + (1 - q M)) ^ 2 =
            ((M : ℝ) * (p M + (1 - q M))) ^ 2 * (M : ℝ)⁻¹ := by
          field_simp [hMpos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hMpos.le)
    have herr_eq (M : ℕ) : err M =
        (4 * N_e ^ 2 * ((M : ℝ) * (p M + (1 - q M)) ^ 2) +
          2 * (N_v + N_v ^ 2) *
            ((M : ℝ) * |(1 - q M) - mu * (T / M)| + (M : ℝ) * |p M - lam * (T / M)|) +
          B ^ 2 * ((M : ℝ) * (mu * (T / M)) ^ 2)) * C := by
      dsimp only [err]; ring
    rw [show err = _ from funext herr_eq]
    have h0 := (((hMr.const_mul (4 * N_e ^ 2)).add
      ((hq_lim.add hp_lim).const_mul (2 * (N_v + N_v ^ 2)))).add
      (hM_sq.const_mul (B ^ 2))).mul_const C
    simpa only [mul_zero, add_zero, zero_mul] using h0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr_lim
  filter_upwards [hpq, Filter.eventually_gt_atTop 0] with M ⟨hp0, hp1, hq0, hq1⟩ hM
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hh : 0 ≤ T / M := div_nonneg hT hMpos.le
  have hMT : (M : ℝ) * (T / M) = T := mul_div_cancel₀ T hMpos.ne'
  rw [Real.norm_eq_abs, ← hMT]
  refine abs_discreteOp_iter_sub_contactSemigroup_le G hp0 hp1 hq0 hq1 hmu hh
    (fun g Cg hCg hg η ↦ ?_) M hC hf ξ
  have hgen_eq : (mu * (T / M)) * contactGenerator G (lam / mu) g η =
      (mu * (T / M)) * (∑ u : V, (g (contactRecoveryJump u η) - g η)) +
        (lam * (T / M)) * (∑ u : V, ∑ v : V, Set.indicator {x : V × V | G.Adj x.1 x.2}
          (fun x ↦ g (contactArrowJump G x.1 x.2 η) - g η) (u, v)) := by
    rw [contactGenerator_apply, max_eq_left (div_nonneg hlam hmu.le)]
    have hmul : mu * (T / M) * (lam / mu) = lam * (T / M) := by field_simp [hmu.ne']
    rw [mul_add, ← mul_assoc, hmul]
  let L₁ : ℝ := g η + (1 - q M) * (∑ u : V, (g (contactRecoveryJump u η) - g η)) +
    p M * (∑ u : V, ∑ v : V, Set.indicator {x : V × V | G.Adj x.1 x.2}
      (fun x ↦ g (contactArrowJump G x.1 x.2 η) - g η) (u, v))
  let L₂ : ℝ := g η + (mu * (T / M)) * contactGenerator G (lam / mu) g η
  have h1 : |discreteOp G (p M) (q M) g η - L₁| ≤
      4 * Cg * N_e ^ 2 * (p M + (1 - q M)) ^ 2 :=
    abs_discreteOp_sub_firstOrder_le G hp0 hp1 hq0 hq1 hCg hg η
  have h3 : |contactSemigroup G (lam / mu) (mu * (T / M)) g η - L₂| ≤
      B ^ 2 * Cg * (mu * (T / M)) ^ 2 :=
    abs_contactSemigroup_sub_firstOrder_le G (div_nonneg hlam hmu.le)
      (mul_nonneg hmu.le hh) hCg hg η
  have hdiff (ζ : Finset V) : |g ζ - g η| ≤ 2 * Cg := by
    calc |g ζ - g η| ≤ |g ζ| + |g η| := abs_sub _ _
      _ ≤ Cg + Cg := add_le_add (hg ζ) (hg η)
      _ = 2 * Cg := by ring
  have hrec_bd : |∑ u : V, (g (contactRecoveryJump u η) - g η)| ≤ N_v * (2 * Cg) := by
    calc |∑ u : V, (g (contactRecoveryJump u η) - g η)|
        ≤ ∑ u : V, |g (contactRecoveryJump u η) - g η| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : V, (2 * Cg) := Finset.sum_le_sum fun _ _ ↦ hdiff _
      _ = N_v * (2 * Cg) := by simp [N_v]
  have harr_bd : |∑ u : V, ∑ v : V, Set.indicator {x : V × V | G.Adj x.1 x.2}
      (fun x ↦ g (contactArrowJump G x.1 x.2 η) - g η) (u, v)| ≤ N_v ^ 2 * (2 * Cg) := by
    calc |∑ u : V, ∑ v : V, Set.indicator {x : V × V | G.Adj x.1 x.2}
            (fun x ↦ g (contactArrowJump G x.1 x.2 η) - g η) (u, v)|
        ≤ ∑ u : V, |∑ v : V, Set.indicator {x : V × V | G.Adj x.1 x.2}
            (fun x ↦ g (contactArrowJump G x.1 x.2 η) - g η) (u, v)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : V, N_v * (2 * Cg) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          calc |∑ v : V, Set.indicator {x : V × V | G.Adj x.1 x.2}
                  (fun x ↦ g (contactArrowJump G x.1 x.2 η) - g η) (u, v)|
              ≤ ∑ v : V, |Set.indicator {x : V × V | G.Adj x.1 x.2}
                  (fun x ↦ g (contactArrowJump G x.1 x.2 η) - g η) (u, v)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _v : V, (2 * Cg) := Finset.sum_le_sum fun v _ ↦ by
                by_cases hadj : G.Adj u v
                · rw [Set.indicator_of_mem (show (u, v) ∈ {x : V × V | G.Adj x.1 x.2} from hadj)]
                  exact hdiff _
                · rw [Set.indicator_of_notMem (show (u, v) ∉ {x : V × V | G.Adj x.1 x.2} from hadj),
                    abs_zero]; positivity
            _ = N_v * (2 * Cg) := by simp [N_v]
      _ = N_v ^ 2 * (2 * Cg) := by simp [N_v, sq]; ring
  have h2 : |L₁ - L₂| ≤
      2 * (N_v + N_v ^ 2) * (|(1 - q M) - mu * (T / M)| + |p M - lam * (T / M)|) * Cg := by
    have hsub : L₁ - L₂ =
        ((1 - q M) - mu * (T / M)) * (∑ u : V, (g (contactRecoveryJump u η) - g η)) +
          (p M - lam * (T / M)) * (∑ u : V, ∑ v : V, Set.indicator {x : V × V | G.Adj x.1 x.2}
            (fun x ↦ g (contactArrowJump G x.1 x.2 η) - g η) (u, v)) := by
      dsimp only [L₁, L₂]; rw [hgen_eq]; ring
    rw [hsub]
    calc |((1 - q M) - mu * (T / M)) * (∑ u : V, (g (contactRecoveryJump u η) - g η)) +
            (p M - lam * (T / M)) * (∑ u : V, ∑ v : V, Set.indicator {x : V × V | G.Adj x.1 x.2}
              (fun x ↦ g (contactArrowJump G x.1 x.2 η) - g η) (u, v))|
        ≤ |(1 - q M) - mu * (T / M)| * (N_v * (2 * Cg)) +
            |p M - lam * (T / M)| * (N_v ^ 2 * (2 * Cg)) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hrec_bd (abs_nonneg _)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left harr_bd (abs_nonneg _)
      _ ≤ |(1 - q M) - mu * (T / M)| * ((N_v + N_v ^ 2) * (2 * Cg)) +
            |p M - lam * (T / M)| * ((N_v + N_v ^ 2) * (2 * Cg)) := by
          have hNv : 0 ≤ N_v := Nat.cast_nonneg _
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
            (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) <;> nlinarith [hNv, sq_nonneg N_v]
      _ = 2 * (N_v + N_v ^ 2) * (|(1 - q M) - mu * (T / M)| + |p M - lam * (T / M)|) * Cg := by
          ring
  have htri : |discreteOp G (p M) (q M) g η - contactSemigroup G (lam / mu) (mu * (T / M)) g η| ≤
      |discreteOp G (p M) (q M) g η - L₁| + |L₁ - L₂| +
        |contactSemigroup G (lam / mu) (mu * (T / M)) g η - L₂| := by
    calc |discreteOp G (p M) (q M) g η - contactSemigroup G (lam / mu) (mu * (T / M)) g η|
        = |(discreteOp G (p M) (q M) g η - L₁) + (L₁ - L₂) -
            (contactSemigroup G (lam / mu) (mu * (T / M)) g η - L₂)| := by ring_nf
      _ ≤ |(discreteOp G (p M) (q M) g η - L₁) + (L₁ - L₂)| +
            |contactSemigroup G (lam / mu) (mu * (T / M)) g η - L₂| := abs_sub _ _
      _ ≤ |discreteOp G (p M) (q M) g η - L₁| + |L₁ - L₂| +
            |contactSemigroup G (lam / mu) (mu * (T / M)) g η - L₂| :=
          add_le_add (abs_add_le _ _) le_rfl
  linarith

end TrotterLie

end ProbabilityTheory

end
