module

public import PaperLib.InformationTheory.ChannelCapacity.MacCommonDensities

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Slepian–Wolf Coding Theorem for the Two-User DM-MAC with a Common Message

Likelihood-ratio threshold sets, change-of-measure collision bounds, the non-asymptotic
superposition random-coding bound with unique joint threshold decoding, and the **Slepian–Wolf
(1973) achievability theorem** (in nats and bits) for the two-user discrete memoryless
multiple-access channel (DM-MAC) with a common message (under standard Lean axioms).
-/

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Likelihood-ratio threshold sets and change-of-measure collision bounds -/

section ThresholdSets

variable {V₀ X₁ X₂ Y : Type*}

/-- Individual likelihood-ratio threshold set for transmitter 1 given `(V^n, X₂^n, Y^n)`. -/
@[expose] public def macThresholdSet₁ (n : ℕ) (p₁ : V₀ → PMF X₁) (W : DiscreteChannel (X₁ × X₂) Y)
    (τ₁ : ℝ) : Set ((Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) :=
  {z | Real.exp τ₁ * (PMF.pi (fun i ↦ macCondYGivenV₂ p₁ W (z.1 i) (z.2.2.1 i)) z.2.2.2).toReal <
    (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal}

public lemma macThresholdSet₁_def (n : ℕ) (p₁ : V₀ → PMF X₁) (W : DiscreteChannel (X₁ × X₂) Y)
    (τ₁ : ℝ) : macThresholdSet₁ n p₁ W τ₁ = {z | Real.exp τ₁ *
      (PMF.pi (fun i ↦ macCondYGivenV₂ p₁ W (z.1 i) (z.2.2.1 i)) z.2.2.2).toReal <
    (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal} := rfl

@[simp, grind =] public theorem mem_macThresholdSet₁_iff {n : ℕ} {p₁ : V₀ → PMF X₁}
    {W : DiscreteChannel (X₁ × X₂) Y} {τ₁ : ℝ}
    {z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)} :
    z ∈ macThresholdSet₁ n p₁ W τ₁ ↔ Real.exp τ₁ *
      (PMF.pi (fun i ↦ macCondYGivenV₂ p₁ W (z.1 i) (z.2.2.1 i)) z.2.2.2).toReal <
    (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal := Iff.rfl

/-- Individual likelihood-ratio threshold set for transmitter 2 given `(V^n, X₁^n, Y^n)`. -/
@[expose] public def macThresholdSet₂ (n : ℕ) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (τ₂ : ℝ) : Set ((Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) :=
  {z | Real.exp τ₂ * (PMF.pi (fun i ↦ macCondYGivenV₁ p₂ W (z.1 i) (z.2.1 i)) z.2.2.2).toReal <
    (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal}

public lemma macThresholdSet₂_def (n : ℕ) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (τ₂ : ℝ) : macThresholdSet₂ n p₂ W τ₂ = {z | Real.exp τ₂ *
      (PMF.pi (fun i ↦ macCondYGivenV₁ p₂ W (z.1 i) (z.2.1 i)) z.2.2.2).toReal <
    (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal} := rfl

@[simp, grind =] public theorem mem_macThresholdSet₂_iff {n : ℕ} {p₂ : V₀ → PMF X₂}
    {W : DiscreteChannel (X₁ × X₂) Y} {τ₂ : ℝ}
    {z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)} :
    z ∈ macThresholdSet₂ n p₂ W τ₂ ↔ Real.exp τ₂ *
      (PMF.pi (fun i ↦ macCondYGivenV₁ p₂ W (z.1 i) (z.2.1 i)) z.2.2.2).toReal <
    (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal := Iff.rfl

/-- Sum-rate likelihood-ratio threshold set given `(V^n, Y^n)`. -/
@[expose] public def macThresholdSet₁₂ (n : ℕ) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (τ₁₂ : ℝ) :
    Set ((Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) :=
  {z | Real.exp τ₁₂ * (PMF.pi (fun i ↦ macCondYGivenV p₁ p₂ W (z.1 i)) z.2.2.2).toReal <
    (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal}

public lemma macThresholdSet₁₂_def (n : ℕ) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (τ₁₂ : ℝ) : macThresholdSet₁₂ n p₁ p₂ W τ₁₂ =
      {z | Real.exp τ₁₂ * (PMF.pi (fun i ↦ macCondYGivenV p₁ p₂ W (z.1 i)) z.2.2.2).toReal <
        (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal} := rfl

@[simp, grind =] public theorem mem_macThresholdSet₁₂_iff {n : ℕ} {p₁ : V₀ → PMF X₁}
    {p₂ : V₀ → PMF X₂} {W : DiscreteChannel (X₁ × X₂) Y} {τ₁₂ : ℝ}
    {z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)} :
    z ∈ macThresholdSet₁₂ n p₁ p₂ W τ₁₂ ↔ Real.exp τ₁₂ *
      (PMF.pi (fun i ↦ macCondYGivenV p₁ p₂ W (z.1 i)) z.2.2.2).toReal <
    (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal := Iff.rfl

/-- Total-rate likelihood-ratio threshold set against the output law `macOutputPMF`. -/
@[expose] public def macThresholdSet₀₁₂ (n : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) (τ₀₁₂ : ℝ) :
    Set ((Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) :=
  {z | Real.exp τ₀₁₂ * (PMF.pi (fun _ : Fin n ↦ macOutputPMF p₀ p₁ p₂ W) z.2.2.2).toReal <
    (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal}

public lemma macThresholdSet₀₁₂_def (n : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (τ₀₁₂ : ℝ) : macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂ =
      {z | Real.exp τ₀₁₂ * (PMF.pi (fun _ : Fin n ↦ macOutputPMF p₀ p₁ p₂ W) z.2.2.2).toReal <
        (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal} := rfl

@[simp, grind =] public theorem mem_macThresholdSet₀₁₂_iff {n : ℕ} {p₀ : PMF V₀}
    {p₁ : V₀ → PMF X₁} {p₂ : V₀ → PMF X₂} {W : DiscreteChannel (X₁ × X₂) Y} {τ₀₁₂ : ℝ}
    {z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)} :
    z ∈ macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂ ↔ Real.exp τ₀₁₂ *
      (PMF.pi (fun _ : Fin n ↦ macOutputPMF p₀ p₁ p₂ W) z.2.2.2).toReal <
    (dmcExtend n W (fun i ↦ (z.2.1 i, z.2.2.1 i)) z.2.2.2).toReal := Iff.rfl

/-- Joint likelihood-ratio threshold set intersecting all four threshold conditions. -/
@[expose] public def macJointThresholdSet (n : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) (τ₁ τ₂ τ₁₂ τ₀₁₂ : ℝ) :
    Set ((Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) :=
  macThresholdSet₁ n p₁ W τ₁ ∩ macThresholdSet₂ n p₂ W τ₂ ∩
    macThresholdSet₁₂ n p₁ p₂ W τ₁₂ ∩ macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂

public lemma macJointThresholdSet_def (n : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (τ₁ τ₂ τ₁₂ τ₀₁₂ : ℝ) :
    macJointThresholdSet n p₀ p₁ p₂ W τ₁ τ₂ τ₁₂ τ₀₁₂ =
      macThresholdSet₁ n p₁ W τ₁ ∩ macThresholdSet₂ n p₂ W τ₂ ∩
        macThresholdSet₁₂ n p₁ p₂ W τ₁₂ ∩ macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂ := rfl

@[simp, grind =] public theorem mem_macJointThresholdSet_iff {n : ℕ} {p₀ : PMF V₀}
    {p₁ : V₀ → PMF X₁} {p₂ : V₀ → PMF X₂} {W : DiscreteChannel (X₁ × X₂) Y} {τ₁ τ₂ τ₁₂ τ₀₁₂ : ℝ}
    {z : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)} :
    z ∈ macJointThresholdSet n p₀ p₁ p₂ W τ₁ τ₂ τ₁₂ τ₀₁₂ ↔
      z ∈ macThresholdSet₁ n p₁ W τ₁ ∧ z ∈ macThresholdSet₂ n p₂ W τ₂ ∧
        z ∈ macThresholdSet₁₂ n p₁ p₂ W τ₁₂ ∧ z ∈ macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂ := by
  simp only [macJointThresholdSet_def, mem_inter_iff, and_assoc]

private lemma sum2_exp_le {α β γ : Type*} [Fintype α] [Fintype β] (S : Set γ)
    (z : α → β → γ) (a : α → ℝ) (q : β → ℝ) (w : α → β → ℝ) (τ : ℝ) (ha : ∀ x, 0 ≤ a x)
    (hw : ∀ x y, 0 ≤ w x y) (hS : ∀ x y, z x y ∈ S → Real.exp τ * q y < w x y)
    (hW : ∀ x, ∑ y, w x y = 1) (hA : ∑ x, a x = 1) :
    (∑ x, ∑ y, S.indicator (fun _ ↦ a x * q y) (z x y)) ≤ Real.exp (-τ) := by
  classical
  have hpt : ∀ x y, S.indicator (fun _ ↦ a x * q y) (z x y) ≤ Real.exp (-τ) * a x * w x y :=
    fun x y ↦ by
      by_cases hx : z x y ∈ S
      · rw [Set.indicator_of_mem hx]
        have hm := mul_le_mul_of_nonneg_left (hS x y hx).le (Real.exp_pos (-τ)).le
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm
        exact (mul_le_mul_of_nonneg_left hm (ha x)).trans_eq (by ring)
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (ha x)) (hw x y)
  have hy : ∀ x, (∑ y, Real.exp (-τ) * a x * w x y) = Real.exp (-τ) * a x := fun x ↦ by
    rw [← Finset.mul_sum, hW x, mul_one]
  refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt x y).trans_eq ?_
  rw [Finset.sum_congr rfl fun x _ ↦ hy x, ← Finset.mul_sum, hA, mul_one]

private lemma sum_prod3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    (∑ p : A × B × C, f p.1 p.2.1 p.2.2) = ∑ a, ∑ b, ∑ c, f a b c := by
  rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

/-- Change-of-measure collision bound for `macThresholdSet₁`. -/
theorem macThresholdSet₁_prob_le [Fintype X₁] [Fintype Y] (n : ℕ) (p₁ : V₀ → PMF X₁)
    (W : DiscreteChannel (X₁ × X₂) Y) (τ₁ : ℝ) (v : Fin n → V₀) (x₂ : Fin n → X₂) :
    (∑ x₁ : Fin n → X₁, ∑ y : Fin n → Y, (macThresholdSet₁ n p₁ W τ₁).indicator
      (fun _ ↦ (dmcExtend n p₁ v x₁).toReal *
        (PMF.pi (fun i ↦ macCondYGivenV₂ p₁ W (v i) (x₂ i)) y).toReal)
      (v, x₁, x₂, y)) ≤ Real.exp (-τ₁) :=
  sum2_exp_le _ _ _ _ _ τ₁ (fun _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun _ _ h ↦ h) (fun x₁ ↦ (dmcExtend n W fun i ↦ (x₁ i, x₂ i)).sum_toReal_eq_one)
    (dmcExtend n p₁ v).sum_toReal_eq_one

/-- Change-of-measure collision bound for `macThresholdSet₂`. -/
theorem macThresholdSet₂_prob_le [Fintype X₂] [Fintype Y] (n : ℕ) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (τ₂ : ℝ) (v : Fin n → V₀) (x₁ : Fin n → X₁) :
    (∑ x₂ : Fin n → X₂, ∑ y : Fin n → Y, (macThresholdSet₂ n p₂ W τ₂).indicator
      (fun _ ↦ (dmcExtend n p₂ v x₂).toReal *
        (PMF.pi (fun i ↦ macCondYGivenV₁ p₂ W (v i) (x₁ i)) y).toReal)
      (v, x₁, x₂, y)) ≤ Real.exp (-τ₂) :=
  sum2_exp_le _ _ _ _ _ τ₂ (fun _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun _ _ h ↦ h) (fun x₂ ↦ (dmcExtend n W fun i ↦ (x₁ i, x₂ i)).sum_toReal_eq_one)
    (dmcExtend n p₂ v).sum_toReal_eq_one

/-- Change-of-measure collision bound for `macThresholdSet₁₂`. -/
theorem macThresholdSet₁₂_prob_le [Fintype X₁] [Fintype X₂] [Fintype Y] (n : ℕ)
    (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (τ₁₂ : ℝ) (v : Fin n → V₀) :
    (∑ x₁ : Fin n → X₁, ∑ x₂ : Fin n → X₂, ∑ y : Fin n → Y,
      (macThresholdSet₁₂ n p₁ p₂ W τ₁₂).indicator
        (fun _ ↦ (dmcExtend n p₁ v x₁).toReal * (dmcExtend n p₂ v x₂).toReal *
          (PMF.pi (fun i ↦ macCondYGivenV p₁ p₂ W (v i)) y).toReal)
        (v, x₁, x₂, y)) ≤ Real.exp (-τ₁₂) := by
  have h1 : ∀ x₁, (∑ x₂, (dmcExtend n p₁ v x₁).toReal * (dmcExtend n p₂ v x₂).toReal) =
      (dmcExtend n p₁ v x₁).toReal := fun x₁ ↦ by
    rw [← Finset.mul_sum, (dmcExtend n p₂ v).sum_toReal_eq_one, mul_one]
  have hA : (∑ p : (Fin n → X₁) × (Fin n → X₂),
      (dmcExtend n p₁ v p.1).toReal * (dmcExtend n p₂ v p.2).toReal) = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun x₁ _ ↦ h1 x₁]
    exact (dmcExtend n p₁ v).sum_toReal_eq_one
  have h2 := sum2_exp_le (macThresholdSet₁₂ n p₁ p₂ W τ₁₂)
    (fun p : (Fin n → X₁) × (Fin n → X₂) ↦ fun y ↦ (v, p.1, p.2, y))
    (fun p ↦ (dmcExtend n p₁ v p.1).toReal * (dmcExtend n p₂ v p.2).toReal)
    (fun y ↦ (PMF.pi (fun i ↦ macCondYGivenV p₁ p₂ W (v i)) y).toReal)
    (fun p y ↦ (dmcExtend n W (fun i ↦ (p.1 i, p.2 i)) y).toReal) τ₁₂
    (fun _ ↦ by positivity) (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ h ↦ h)
    (fun p ↦ (dmcExtend n W fun i ↦ (p.1 i, p.2 i)).sum_toReal_eq_one) hA
  rwa [Fintype.sum_prod_type] at h2

/-- Change-of-measure collision bound for `macThresholdSet₀₁₂`. -/
theorem macThresholdSet₀₁₂_prob_le [Fintype V₀] [Fintype X₁] [Fintype X₂] [Fintype Y]
    (n : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (τ₀₁₂ : ℝ) :
    (∑ v : Fin n → V₀, ∑ x₁ : Fin n → X₁, ∑ x₂ : Fin n → X₂, ∑ y : Fin n → Y,
      (macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂).indicator
        (fun _ ↦ (PMF.pi (fun _ : Fin n ↦ p₀) v).toReal * (dmcExtend n p₁ v x₁).toReal *
          (dmcExtend n p₂ v x₂).toReal *
          (PMF.pi (fun _ : Fin n ↦ macOutputPMF p₀ p₁ p₂ W) y).toReal)
        (v, x₁, x₂, y)) ≤ Real.exp (-τ₀₁₂) := by
  have hv : ∀ v, (∑ x₁, ∑ x₂, (PMF.pi (fun _ : Fin n ↦ p₀) v).toReal *
      (dmcExtend n p₁ v x₁).toReal * (dmcExtend n p₂ v x₂).toReal) =
      (PMF.pi (fun _ : Fin n ↦ p₀) v).toReal := fun v ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum, (dmcExtend n p₂ v).sum_toReal_eq_one, mul_one,
      (dmcExtend n p₁ v).sum_toReal_eq_one, mul_one]
  have hA : (∑ p : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂),
      (PMF.pi (fun _ : Fin n ↦ p₀) p.1).toReal * (dmcExtend n p₁ p.1 p.2.1).toReal *
        (dmcExtend n p₂ p.1 p.2.2).toReal) = 1 := by
    rw [sum_prod3 (fun v x₁ x₂ ↦ (PMF.pi (fun _ : Fin n ↦ p₀) v).toReal *
      (dmcExtend n p₁ v x₁).toReal * (dmcExtend n p₂ v x₂).toReal),
      Finset.sum_congr rfl fun v _ ↦ hv v]
    exact (PMF.pi fun _ : Fin n ↦ p₀).sum_toReal_eq_one
  have h1 := sum2_exp_le (macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂)
    (fun p : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) ↦ fun y ↦ (p.1, p.2.1, p.2.2, y))
    (fun p ↦ (PMF.pi (fun _ : Fin n ↦ p₀) p.1).toReal *
      (dmcExtend n p₁ p.1 p.2.1).toReal * (dmcExtend n p₂ p.1 p.2.2).toReal)
    (fun y ↦ (PMF.pi (fun _ : Fin n ↦ macOutputPMF p₀ p₁ p₂ W) y).toReal)
    (fun p y ↦ (dmcExtend n W (fun i ↦ (p.2.1 i, p.2.2 i)) y).toReal) τ₀₁₂
    (fun _ ↦ by positivity) (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ h ↦ h)
    (fun p ↦ (dmcExtend n W fun i ↦ (p.2.1 i, p.2.2 i)).sum_toReal_eq_one) hA
  rwa [sum_prod3 (fun v x₁ x₂ ↦ ∑ y, (macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂).indicator
    (fun _ ↦ (PMF.pi (fun _ : Fin n ↦ p₀) v).toReal * (dmcExtend n p₁ v x₁).toReal *
      (dmcExtend n p₂ v x₂).toReal *
      (PMF.pi (fun _ : Fin n ↦ macOutputPMF p₀ p₁ p₂ W) y).toReal) (v, x₁, x₂, y))] at h1

end ThresholdSets

/-! ### Superposition random-coding bound -/

section RandomCoding

variable {V₀ X₁ X₂ Y : Type*}

private lemma piSplit_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι)
    (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi, ← Finset.prod_coe_sort (Finset.univ.erase i)]; congr 1
  refine Finset.prod_bij (fun k _ ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun k _ ↦ ⟨⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩, Finset.mem_univ _, rfl⟩)
    fun k _ ↦ by
      have hk : eqv (a, rest) k.1 = rest ⟨k.1, (Finset.mem_erase.mp k.2).1⟩ := by
        simp [eqv, (Finset.mem_erase.mp k.2).1]
      rw [hk]

private lemma sum_pi_eval_mul {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : PMF α) (g : α → ℝ) (i : ι) :
    (∑ w : ι → α, (PMF.pi (fun _ : ι ↦ μ) w).toReal * g (w i)) = ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have ht : ∀ a rest, (PMF.pi (fun _ : ι ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
      ((μ a).toReal * g a) * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := fun a rest ↦ by
    have hi : eqv (a, rest) i = a := by simp [eqv]
    rw [hi]; dsimp only [eqv]; rw [piSplit_toReal μ i a rest]; ring
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun rest _ ↦ ht a rest]
  simp_rw [← Finset.mul_sum, (PMF.pi (fun _ : {k // k ≠ i} ↦ μ)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_pair_mul {α : Type*} [Fintype α] {M : ℕ} (μ : PMF α) {m m' : Fin M}
    (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : Fin M ↦ α)).symm
  let j₀ : {j : Fin M // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ a rest, (PMF.pi (fun _ : Fin M ↦ μ) (eqv1 (a, rest))).toReal *
      G (eqv1 (a, rest) m) (eqv1 (a, rest) m') =
      (μ a).toReal * ((PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) m = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) m' = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2]; dsimp only [eqv1]; rw [piSplit_toReal μ m a rest]; ring
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun rest _ ↦ hs1 a rest]
  simp_rw [← Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_pi_eval_mul μ (G a) j₀, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma exists_le_of_pmf_expectation_le {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    {B : ℝ} (hle : ∑ a : α, (μ a).toReal * f a ≤ B) : ∃ a : α, f a ≤ B := by
  by_contra hall; push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have hstrict : ∑ a : α, (μ a).toReal * B < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀)
        (ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀))⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hstrict; linarith

private def macCellPMF (n M₁ M₂ : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) :
    PMF ((Fin n → V₀) × (Fin M₁ → (Fin n → X₁)) × (Fin M₂ → (Fin n → X₂))) :=
  (PMF.pi fun _ : Fin n ↦ p₀).bind fun v ↦ (PMF.pi fun _ : Fin M₁ ↦ dmcExtend n p₁ v).bind
    fun x₁s ↦ (PMF.pi fun _ : Fin M₂ ↦ dmcExtend n p₂ v).map fun x₂s ↦ (v, x₁s, x₂s)

private lemma sum_macCellPMF [Fintype V₀] [Fintype X₁] [Fintype X₂] (n M₁ M₂ : ℕ)
    (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (F : ((Fin n → V₀) × (Fin M₁ → (Fin n → X₁)) × (Fin M₂ → (Fin n → X₂))) → ℝ) :
    (∑ cell, (macCellPMF n M₁ M₂ p₀ p₁ p₂ cell).toReal * F cell) =
      ∑ v, (PMF.pi (fun _ : Fin n ↦ p₀) v).toReal *
        ∑ x₁s, (PMF.pi (fun _ : Fin M₁ ↦ dmcExtend n p₁ v) x₁s).toReal *
          ∑ x₂s, (PMF.pi (fun _ : Fin M₂ ↦ dmcExtend n p₂ v) x₂s).toReal * F (v, x₁s, x₂s) := by
  classical
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun x₁s _ ↦
    Finset.sum_congr rfl fun x₂s _ ↦ ?_
  have happ : macCellPMF n M₁ M₂ p₀ p₁ p₂ (v, x₁s, x₂s) =
      PMF.pi (fun _ : Fin n ↦ p₀) v * PMF.pi (fun _ : Fin M₁ ↦ dmcExtend n p₁ v) x₁s *
        PMF.pi (fun _ : Fin M₂ ↦ dmcExtend n p₂ v) x₂s := by
    rw [macCellPMF, PMF.bind_apply, tsum_eq_single v]
    · rw [PMF.bind_apply, tsum_eq_single x₁s]
      · rw [PMF.map_apply, tsum_eq_single x₂s] <;> [simp [mul_assoc]; (intro _ hy; simp [hy.symm])]
      · intro _ h; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [h.symm], mul_zero]
    · intro _ h; rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun _ ↦ by
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [h.symm], mul_zero], mul_zero]
  rw [happ, ENNReal.toReal_mul, ENNReal.toReal_mul]; ring

private lemma sum_macCellPMF_single [Fintype V₀] [Fintype X₁] [Fintype X₂] (n M₁ M₂ : ℕ)
    (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (m₁ : Fin M₁) (m₂ : Fin M₂)
    (f : (Fin n → V₀) → (Fin n → X₁) → (Fin n → X₂) → ℝ) :
    (∑ cell, (macCellPMF n M₁ M₂ p₀ p₁ p₂ cell).toReal *
        f cell.1 (cell.2.1 m₁) (cell.2.2 m₂)) = ∑ v, (PMF.pi (fun _ : Fin n ↦ p₀) v).toReal *
      ∑ x₁, (dmcExtend n p₁ v x₁).toReal * ∑ x₂, (dmcExtend n p₂ v x₂).toReal * f v x₁ x₂ := by
  rw [sum_macCellPMF n M₁ M₂ p₀ p₁ p₂ (fun cell ↦ f cell.1 (cell.2.1 m₁) (cell.2.2 m₂))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; congr 1
  have h2 : ∀ x₁s : Fin M₁ → Fin n → X₁,
      (∑ x₂s, (PMF.pi (fun _ : Fin M₂ ↦ dmcExtend n p₂ v) x₂s).toReal *
        f (v, x₁s, x₂s).1 ((v, x₁s, x₂s).2.1 m₁) ((v, x₁s, x₂s).2.2 m₂)) =
      ∑ x₂, (dmcExtend n p₂ v x₂).toReal * f v (x₁s m₁) x₂ :=
    fun x₁s ↦ sum_pi_eval_mul (dmcExtend n p₂ v) (f v (x₁s m₁)) m₂
  simp_rw [h2]
  exact sum_pi_eval_mul (dmcExtend n p₁ v)
    (fun x₁ ↦ ∑ x₂, (dmcExtend n p₂ v x₂).toReal * f v x₁ x₂) m₁

section CollisionHelpers

variable [Fintype V₀] [Fintype X₁] [Fintype X₂] [Fintype Y]

private lemma mac_pair_collision_le {U γ : Type*} [Fintype U]
    (n : ℕ) (wU : U → ℝ) (S : Set γ) (pt : U → (Fin n → Y) → γ)
    (W_u Q_u : U → (Fin n → Y) → ℝ) {B : ℝ}
    (hmarg : ∀ u' y, (∑ u, wU u * W_u u y) = Q_u u' y)
    (hprob : (∑ u', ∑ y, S.indicator (fun _ ↦ wU u' * Q_u u' y) (pt u' y)) ≤ B) :
    (∑ u, ∑ u', wU u * wU u' * ∑ y, S.indicator (fun _ ↦ W_u u y) (pt u' y)) ≤ B := by
  classical
  refine le_trans (le_of_eq ?_) hprob
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u' _ ↦ ?_
  have h1 : ∀ u, wU u * wU u' * ∑ y, S.indicator (fun _ ↦ W_u u y) (pt u' y) =
      ∑ y, S.indicator (fun _ ↦ wU u' * (wU u * W_u u y)) (pt u' y) := fun u ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h : pt u' y ∈ S <;> simp [h, mul_assoc, mul_left_comm]
  rw [Finset.sum_congr rfl fun u _ ↦ h1 u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : pt u' y ∈ S
  · simp_rw [Set.indicator_of_mem h, ← Finset.mul_sum, hmarg u' y]
  · simp [h]

private lemma sum_pair_comm {U K : Type*} [Fintype U] [Fintype K]
    (wU : U → ℝ) (wK : K → ℝ) (F : U → K → U → ℝ) :
    (∑ u, ∑ u', wU u * wU u' * ∑ k, wK k * F u k u') =
      ∑ k, wK k * ∑ u, ∑ u', wU u * wU u' * F u k u' := by
  have h1 : ∀ u u', wU u * wU u' * (∑ k, wK k * F u k u') =
      ∑ k, wK k * (wU u * wU u' * F u k u') := fun u u' ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : ∀ u, (∑ u', ∑ k, wK k * (wU u * wU u' * F u k u')) =
      ∑ k, wK k * ∑ u', wU u * wU u' * F u k u' := fun u ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ h1 u u']
  have h2' : (∑ u, ∑ u', ∑ k, wK k * (wU u * wU u' * F u k u')) =
      ∑ u, ∑ k, wK k * ∑ u', wU u * wU u' * F u k u' := Finset.sum_congr rfl fun u _ ↦ h2 u
  rw [h2', Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm

private lemma sum_prod_pair {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ℝ) (b : B → ℝ) (G : A → B → A → B → ℝ) :
    (∑ x₁, ∑ x₁', a x₁ * a x₁' * ∑ x₂, ∑ x₂', b x₂ * b x₂' * G x₁ x₂ x₁' x₂') =
      ∑ p : A × B, ∑ p' : A × B, (a p.1 * b p.2) * (a p'.1 * b p'.2) *
        G p.1 p.2 p'.1 p'.2 := by
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  have h1 : ∀ x₁', (a x₁ * a x₁' * ∑ x₂, ∑ x₂', b x₂ * b x₂' * G x₁ x₂ x₁' x₂') =
      ∑ x₂, ∑ x₂', (a x₁ * b x₂) * (a x₁' * b x₂') * G x₁ x₂ x₁' x₂' := fun x₁' ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x₂' _ ↦ by ring
  rw [Finset.sum_congr rfl fun x₁' _ ↦ h1 x₁', Finset.sum_comm]
  exact Finset.sum_congr rfl fun x₂ _ ↦ (Fintype.sum_prod_type (fun p' : A × B ↦
    (a x₁ * b x₂) * (a p'.1 * b p'.2) * G x₁ x₂ p'.1 p'.2)).symm

private lemma sum_macCellPMF_le (n M₁ M₂ : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (F : ((Fin n → V₀) × (Fin M₁ → (Fin n → X₁)) × (Fin M₂ → (Fin n → X₂))) → ℝ) (B : ℝ)
    (hF : ∀ v : Fin n → V₀,
      (∑ x₁s, (PMF.pi (fun _ : Fin M₁ ↦ dmcExtend n p₁ v) x₁s).toReal *
        ∑ x₂s, (PMF.pi (fun _ : Fin M₂ ↦ dmcExtend n p₂ v) x₂s).toReal * F (v, x₁s, x₂s)) ≤ B) :
    (∑ cell, (macCellPMF n M₁ M₂ p₀ p₁ p₂ cell).toReal * F cell) ≤ B := by
  rw [sum_macCellPMF]
  exact (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hF v)
    ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul,
    (PMF.pi fun _ : Fin n ↦ p₀).sum_toReal_eq_one, one_mul])

private lemma mac_collision1_le (n M₁ M₂ : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) (τ₁ : ℝ)
    {m₁ m₁' : Fin M₁} (hne : m₁' ≠ m₁) (m₂ : Fin M₂) :
    (∑ cell, (macCellPMF n M₁ M₂ p₀ p₁ p₂ cell).toReal *
      ∑ y : Fin n → Y, (macThresholdSet₁ n p₁ W τ₁).indicator
        (fun _ ↦ (dmcExtend n W (fun i ↦ (cell.2.1 m₁ i, cell.2.2 m₂ i)) y).toReal)
        (cell.1, cell.2.1 m₁', cell.2.2 m₂, y)) ≤ Real.exp (-τ₁) := by
  classical
  refine sum_macCellPMF_le n M₁ M₂ p₀ p₁ p₂ _ _ fun v ↦ ?_
  have h2 : ∀ x₁s : Fin M₁ → Fin n → X₁,
      (∑ x₂s, (PMF.pi (fun _ : Fin M₂ ↦ dmcExtend n p₂ v) x₂s).toReal *
        ∑ y, (macThresholdSet₁ n p₁ W τ₁).indicator
          (fun _ ↦ (dmcExtend n W (fun i ↦ ((v, x₁s, x₂s).2.1 m₁ i,
            (v, x₁s, x₂s).2.2 m₂ i)) y).toReal)
          ((v, x₁s, x₂s).1, (v, x₁s, x₂s).2.1 m₁', (v, x₁s, x₂s).2.2 m₂, y)) =
      ∑ x₂, (dmcExtend n p₂ v x₂).toReal * ∑ y, (macThresholdSet₁ n p₁ W τ₁).indicator
        (fun _ ↦ (dmcExtend n W (fun i ↦ (x₁s m₁ i, x₂ i)) y).toReal) (v, x₁s m₁', x₂, y) :=
    fun x₁s ↦ sum_pi_eval_mul (dmcExtend n p₂ v) (fun x₂ ↦ ∑ y,
      (macThresholdSet₁ n p₁ W τ₁).indicator
        (fun _ ↦ (dmcExtend n W (fun i ↦ (x₁s m₁ i, x₂ i)) y).toReal) (v, x₁s m₁', x₂, y)) m₂
  simp_rw [h2]
  rw [sum_pi_pair_mul (dmcExtend n p₁ v) hne (fun x₁ x₁' ↦ ∑ x₂, (dmcExtend n p₂ v x₂).toReal *
      ∑ y, (macThresholdSet₁ n p₁ W τ₁).indicator
        (fun _ ↦ (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal) (v, x₁', x₂, y)),
    sum_pair_comm]
  refine (Finset.sum_le_sum fun x₂ _ ↦ mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul,
    (dmcExtend n p₂ v).sum_toReal_eq_one, one_mul])
  exact mac_pair_collision_le n (fun x₁ ↦ (dmcExtend n p₁ v x₁).toReal)
    (macThresholdSet₁ n p₁ W τ₁) (fun x₁' y ↦ (v, x₁', x₂, y))
    (fun x₁ y ↦ (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal)
    (fun _ y ↦ (PMF.pi (fun i ↦ macCondYGivenV₂ p₁ W (v i) (x₂ i)) y).toReal)
    (fun _ y ↦ sum_dmcExtend_macCondYGivenV₂ n p₁ W v x₂ y)
    (macThresholdSet₁_prob_le n p₁ W τ₁ v x₂)

private lemma mac_collision2_le (n M₁ M₂ : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) (τ₂ : ℝ)
    (m₁ : Fin M₁) {m₂ m₂' : Fin M₂} (hne : m₂' ≠ m₂) :
    (∑ cell, (macCellPMF n M₁ M₂ p₀ p₁ p₂ cell).toReal *
      ∑ y : Fin n → Y, (macThresholdSet₂ n p₂ W τ₂).indicator
        (fun _ ↦ (dmcExtend n W (fun i ↦ (cell.2.1 m₁ i, cell.2.2 m₂ i)) y).toReal)
        (cell.1, cell.2.1 m₁, cell.2.2 m₂', y)) ≤ Real.exp (-τ₂) := by
  classical
  refine sum_macCellPMF_le n M₁ M₂ p₀ p₁ p₂ _ _ fun v ↦ ?_
  have h2 : ∀ x₁s : Fin M₁ → Fin n → X₁,
      (∑ x₂s, (PMF.pi (fun _ : Fin M₂ ↦ dmcExtend n p₂ v) x₂s).toReal *
        ∑ y, (macThresholdSet₂ n p₂ W τ₂).indicator
          (fun _ ↦ (dmcExtend n W (fun i ↦ ((v, x₁s, x₂s).2.1 m₁ i,
            (v, x₁s, x₂s).2.2 m₂ i)) y).toReal)
          ((v, x₁s, x₂s).1, (v, x₁s, x₂s).2.1 m₁, (v, x₁s, x₂s).2.2 m₂', y)) =
      ∑ x₂, ∑ x₂', (dmcExtend n p₂ v x₂).toReal * (dmcExtend n p₂ v x₂').toReal *
        ∑ y, (macThresholdSet₂ n p₂ W τ₂).indicator
          (fun _ ↦ (dmcExtend n W (fun i ↦ (x₁s m₁ i, x₂ i)) y).toReal) (v, x₁s m₁, x₂', y) :=
    fun x₁s ↦ sum_pi_pair_mul (dmcExtend n p₂ v) hne (fun x₂ x₂' ↦ ∑ y,
      (macThresholdSet₂ n p₂ W τ₂).indicator
        (fun _ ↦ (dmcExtend n W (fun i ↦ (x₁s m₁ i, x₂ i)) y).toReal) (v, x₁s m₁, x₂', y))
  simp_rw [h2]
  rw [sum_pi_eval_mul (dmcExtend n p₁ v) (fun x₁ ↦ ∑ x₂, ∑ x₂', (dmcExtend n p₂ v x₂).toReal *
      (dmcExtend n p₂ v x₂').toReal * ∑ y, (macThresholdSet₂ n p₂ W τ₂).indicator
        (fun _ ↦ (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal) (v, x₁, x₂', y)) m₁]
  refine (Finset.sum_le_sum fun x₁ _ ↦ mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg).trans_eq (by rw [← Finset.sum_mul,
    (dmcExtend n p₁ v).sum_toReal_eq_one, one_mul])
  exact mac_pair_collision_le n (fun x₂ ↦ (dmcExtend n p₂ v x₂).toReal)
    (macThresholdSet₂ n p₂ W τ₂) (fun x₂' y ↦ (v, x₁, x₂', y))
    (fun x₂ y ↦ (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal)
    (fun _ y ↦ (PMF.pi (fun i ↦ macCondYGivenV₁ p₂ W (v i) (x₁ i)) y).toReal)
    (fun _ y ↦ sum_dmcExtend_macCondYGivenV₁ n p₂ W v x₁ y)
    (macThresholdSet₂_prob_le n p₂ W τ₂ v x₁)

private lemma mac_collision12_le (n M₁ M₂ : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) (τ₁₂ : ℝ)
    {m₁ m₁' : Fin M₁} (hne₁ : m₁' ≠ m₁) {m₂ m₂' : Fin M₂} (hne₂ : m₂' ≠ m₂) :
    (∑ cell, (macCellPMF n M₁ M₂ p₀ p₁ p₂ cell).toReal *
      ∑ y : Fin n → Y, (macThresholdSet₁₂ n p₁ p₂ W τ₁₂).indicator
        (fun _ ↦ (dmcExtend n W (fun i ↦ (cell.2.1 m₁ i, cell.2.2 m₂ i)) y).toReal)
        (cell.1, cell.2.1 m₁', cell.2.2 m₂', y)) ≤ Real.exp (-τ₁₂) := by
  classical
  refine sum_macCellPMF_le n M₁ M₂ p₀ p₁ p₂ _ _ fun v ↦ ?_
  have h2 : ∀ x₁s : Fin M₁ → Fin n → X₁,
      (∑ x₂s, (PMF.pi (fun _ : Fin M₂ ↦ dmcExtend n p₂ v) x₂s).toReal *
        ∑ y, (macThresholdSet₁₂ n p₁ p₂ W τ₁₂).indicator
          (fun _ ↦ (dmcExtend n W (fun i ↦ ((v, x₁s, x₂s).2.1 m₁ i,
            (v, x₁s, x₂s).2.2 m₂ i)) y).toReal)
          ((v, x₁s, x₂s).1, (v, x₁s, x₂s).2.1 m₁', (v, x₁s, x₂s).2.2 m₂', y)) =
      ∑ x₂, ∑ x₂', (dmcExtend n p₂ v x₂).toReal * (dmcExtend n p₂ v x₂').toReal *
        ∑ y, (macThresholdSet₁₂ n p₁ p₂ W τ₁₂).indicator
          (fun _ ↦ (dmcExtend n W (fun i ↦ (x₁s m₁ i, x₂ i)) y).toReal) (v, x₁s m₁', x₂', y) :=
    fun x₁s ↦ sum_pi_pair_mul (dmcExtend n p₂ v) hne₂ (fun x₂ x₂' ↦ ∑ y,
      (macThresholdSet₁₂ n p₁ p₂ W τ₁₂).indicator
        (fun _ ↦ (dmcExtend n W (fun i ↦ (x₁s m₁ i, x₂ i)) y).toReal) (v, x₁s m₁', x₂', y))
  simp_rw [h2]
  rw [sum_pi_pair_mul (dmcExtend n p₁ v) hne₁ (fun x₁ x₁' ↦ ∑ x₂, ∑ x₂',
      (dmcExtend n p₂ v x₂).toReal * (dmcExtend n p₂ v x₂').toReal * ∑ y,
        (macThresholdSet₁₂ n p₁ p₂ W τ₁₂).indicator
          (fun _ ↦ (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal) (v, x₁', x₂', y)),
    sum_prod_pair]
  exact mac_pair_collision_le n
    (fun p : (Fin n → X₁) × (Fin n → X₂) ↦ (dmcExtend n p₁ v p.1).toReal *
      (dmcExtend n p₂ v p.2).toReal)
    (macThresholdSet₁₂ n p₁ p₂ W τ₁₂) (fun p' y ↦ (v, p'.1, p'.2, y))
    (fun p y ↦ (dmcExtend n W (fun i ↦ (p.1 i, p.2 i)) y).toReal)
    (fun _ y ↦ (PMF.pi (fun i ↦ macCondYGivenV p₁ p₂ W (v i)) y).toReal)
    (fun _ y ↦ by rw [Fintype.sum_prod_type]; exact sum_dmcExtend_macCondYGivenV n p₁ p₂ W v y)
    (by simp_rw [Fintype.sum_prod_type]; exact macThresholdSet₁₂_prob_le n p₁ p₂ W τ₁₂ v)

private lemma mac_collision012_le (n M₀ M₁ M₂ : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) (τ₀₁₂ : ℝ)
    {m₀ m₀' : Fin M₀} (hne : m₀' ≠ m₀) (m₁ m₁' : Fin M₁) (m₂ m₂' : Fin M₂) :
    (∑ cb : Fin M₀ → (Fin n → V₀) × (Fin M₁ → (Fin n → X₁)) × (Fin M₂ → (Fin n → X₂)),
      (PMF.pi (fun _ : Fin M₀ ↦ macCellPMF n M₁ M₂ p₀ p₁ p₂) cb).toReal *
        ∑ y : Fin n → Y, (macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂).indicator
          (fun _ ↦ (dmcExtend n W (fun i ↦ ((cb m₀).2.1 m₁ i, (cb m₀).2.2 m₂ i)) y).toReal)
          ((cb m₀').1, (cb m₀').2.1 m₁', (cb m₀').2.2 m₂', y)) ≤ Real.exp (-τ₀₁₂) := by
  classical
  rw [sum_pi_pair_mul (macCellPMF n M₁ M₂ p₀ p₁ p₂) hne (fun cell cell' ↦
    ∑ y, (macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂).indicator
      (fun _ ↦ (dmcExtend n W (fun i ↦ (cell.2.1 m₁ i, cell.2.2 m₂ i)) y).toReal)
      (cell'.1, cell'.2.1 m₁', cell'.2.2 m₂', y))]
  refine mac_pair_collision_le n (fun cell ↦ (macCellPMF n M₁ M₂ p₀ p₁ p₂ cell).toReal)
    (macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂)
    (fun cell' y ↦ (cell'.1, cell'.2.1 m₁', cell'.2.2 m₂', y))
    (fun cell y ↦ (dmcExtend n W (fun i ↦ (cell.2.1 m₁ i, cell.2.2 m₂ i)) y).toReal)
    (fun _ y ↦ (PMF.pi (fun _ : Fin n ↦ macOutputPMF p₀ p₁ p₂ W) y).toReal)
    (fun _ y ↦ by
      rw [sum_macCellPMF_single n M₁ M₂ p₀ p₁ p₂ m₁ m₂
        (fun _ x₁ x₂ ↦ (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal)]
      have h1 : ∀ v, (∑ x₁, (dmcExtend n p₁ v x₁).toReal * ∑ x₂, (dmcExtend n p₂ v x₂).toReal *
          (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal) =
          (PMF.pi (fun i ↦ macCondYGivenV p₁ p₂ W (v i)) y).toReal := fun v ↦ by
        rw [← sum_dmcExtend_macCondYGivenV n p₁ p₂ W v y]
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x₂ _ ↦ (mul_assoc _ _ _).symm
      simp_rw [h1]; exact sum_pi_macCondYGivenV_eq_macOutputPMF n p₀ p₁ p₂ W y) ?_
  have hrw : ∀ cell', (∑ y, (macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂).indicator
      (fun _ ↦ (macCellPMF n M₁ M₂ p₀ p₁ p₂ cell').toReal *
        (PMF.pi (fun _ : Fin n ↦ macOutputPMF p₀ p₁ p₂ W) y).toReal)
      (cell'.1, cell'.2.1 m₁', cell'.2.2 m₂', y)) =
      (macCellPMF n M₁ M₂ p₀ p₁ p₂ cell').toReal *
        ∑ y, (macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂).indicator
          (fun _ ↦ (PMF.pi (fun _ : Fin n ↦ macOutputPMF p₀ p₁ p₂ W) y).toReal)
          (cell'.1, cell'.2.1 m₁', cell'.2.2 m₂', y) := fun cell' ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h : (cell'.1, cell'.2.1 m₁', cell'.2.2 m₂', y) ∈
        macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂ <;> simp [h]
  have hsingle := sum_macCellPMF_single n M₁ M₂ p₀ p₁ p₂ m₁' m₂'
    (fun v x₁ x₂ ↦ ∑ y, (macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂).indicator
      (fun _ ↦ (PMF.pi (fun _ : Fin n ↦ macOutputPMF p₀ p₁ p₂ W) y).toReal) (v, x₁, x₂, y))
  simp_rw [hrw]; rw [hsingle]
  simp_rw [Finset.mul_sum, Set.indicator_apply, mul_ite, mul_zero, ← mul_assoc]
  exact macThresholdSet₀₁₂_prob_le n p₀ p₁ p₂ W τ₀₁₂

end CollisionHelpers

private def macThresholdCode {V₀ X₁ X₂ Y : Type*} (n : ℕ) {M₀ M₁ M₂ : ℕ}
    (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) (τ₁ τ₂ τ₁₂ τ₀₁₂ : ℝ)
    (cb : Fin M₀ → (Fin n → V₀) × (Fin M₁ → (Fin n → X₁)) × (Fin M₂ → (Fin n → X₂))) :
    MacCommonBlockCode X₁ X₂ Y n M₀ M₁ M₂ where
  enc₁ m₀ m₁ := (cb m₀).2.1 m₁; enc₂ m₀ m₂ := (cb m₀).2.2 m₂
  dec y := by
    classical
    let T := macJointThresholdSet n p₀ p₁ p₂ W τ₁ τ₂ τ₁₂ τ₀₁₂
    exact if h : ∃ m : Fin M₀ × Fin M₁ × Fin M₂,
        ((cb m.1).1, (cb m.1).2.1 m.2.1, (cb m.1).2.2 m.2.2, y) ∈ T ∧
        ∀ m' : Fin M₀ × Fin M₁ × Fin M₂,
          ((cb m'.1).1, (cb m'.1).2.1 m'.2.1, (cb m'.1).2.2 m'.2.2, y) ∈ T → m' = m
      then h.choose else (⟨0, hM₀⟩, ⟨0, hM₁⟩, ⟨0, hM₂⟩)

private lemma indicator_one_le_sum {α ι : Type*} (s : Finset ι) (S : Set α) (z : ι → α)
    {i : ι} (hi : i ∈ s) (hz : z i ∈ S) :
    (1 : ℝ) ≤ ∑ j ∈ s, S.indicator (fun _ ↦ (1 : ℝ)) (z j) := by
  classical
  simpa [hz] using Finset.single_le_sum (f := fun j ↦ S.indicator (fun _ ↦ (1 : ℝ)) (z j))
    (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hi

private lemma le_add8_of_nonneg {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℝ}
    (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄)
    (h5 : 0 ≤ a₅) (h6 : 0 ≤ a₆) (h7 : 0 ≤ a₇) (h8 : 0 ≤ a₈)
    (hor : 1 ≤ a₁ ∨ 1 ≤ a₂ ∨ 1 ≤ a₃ ∨ 1 ≤ a₄ ∨ 1 ≤ a₅ ∨ 1 ≤ a₆ ∨ 1 ≤ a₇ ∨ 1 ≤ a₈) :
    1 ≤ a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ := by
  rcases hor with h|h|h|h|h|h|h|h <;> linarith

private lemma macThresholdCode_dec_union {V₀ X₁ X₂ Y : Type*} (n : ℕ) {M₀ M₁ M₂ : ℕ}
    (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) (τ₁ τ₂ τ₁₂ τ₀₁₂ : ℝ)
    (cb : Fin M₀ → (Fin n → V₀) × (Fin M₁ → (Fin n → X₁)) × (Fin M₂ → (Fin n → X₂)))
    (m₀ : Fin M₀) (m₁ : Fin M₁) (m₂ : Fin M₂) (y : Fin n → Y) :
    let T₁ := macThresholdSet₁ n p₁ W τ₁; let T₂ := macThresholdSet₂ n p₂ W τ₂
    let T₁₂ := macThresholdSet₁₂ n p₁ p₂ W τ₁₂; let T₀₁₂ := macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂
    let oneFn : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) → ℝ := fun _ ↦ 1
    let z (a : Fin M₀) (b : Fin M₁) (c : Fin M₂) := ((cb a).1, (cb a).2.1 b, (cb a).2.2 c, y)
    (if (macThresholdCode n hM₀ hM₁ hM₂ p₀ p₁ p₂ W τ₁ τ₂ τ₁₂ τ₀₁₂ cb).dec y ≠ (m₀, m₁, m₂)
      then (1 : ℝ) else 0) ≤
      T₁ᶜ.indicator oneFn (z m₀ m₁ m₂) + T₂ᶜ.indicator oneFn (z m₀ m₁ m₂) +
      T₁₂ᶜ.indicator oneFn (z m₀ m₁ m₂) + T₀₁₂ᶜ.indicator oneFn (z m₀ m₁ m₂) +
      (∑ m₁' ∈ Finset.univ.erase m₁, T₁.indicator oneFn (z m₀ m₁' m₂)) +
      (∑ m₂' ∈ Finset.univ.erase m₂, T₂.indicator oneFn (z m₀ m₁ m₂')) +
      (∑ m₁' ∈ Finset.univ.erase m₁, ∑ m₂' ∈ Finset.univ.erase m₂,
        T₁₂.indicator oneFn (z m₀ m₁' m₂')) +
      (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₁' : Fin M₁, ∑ m₂' : Fin M₂,
        T₀₁₂.indicator oneFn (z m₀' m₁' m₂')) := by
  classical
  intro T₁ T₂ T₁₂ T₀₁₂ oneFn z
  have h0 (S : Set _) w : 0 ≤ S.indicator oneFn w := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have h1s {ι} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f i :=
    Finset.sum_nonneg fun i _ ↦ hf i
  split_ifs with herr
  · refine le_add8_of_nonneg (h0 _ _) (h0 _ _) (h0 _ _) (h0 _ _) (h1s _ _ fun _ ↦ h0 _ _)
      (h1s _ _ fun _ ↦ h0 _ _) (h1s _ _ fun _ ↦ h1s _ _ fun _ ↦ h0 _ _)
      (h1s _ _ fun _ ↦ h1s _ _ fun _ ↦ h1s _ _ fun _ ↦ h0 _ _) ?_
    by_cases h1 : z m₀ m₁ m₂ ∈ T₁; swap; · exact Or.inl (by simp [oneFn, h1])
    by_cases h2 : z m₀ m₁ m₂ ∈ T₂; swap; · exact Or.inr (Or.inl (by simp [oneFn, h2]))
    by_cases h12 : z m₀ m₁ m₂ ∈ T₁₂; swap; · exact Or.inr (Or.inr (Or.inl (by simp [oneFn, h12])))
    by_cases h012 : z m₀ m₁ m₂ ∈ T₀₁₂
    swap; · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [oneFn, h012]))))
    have hj : z m₀ m₁ m₂ ∈ macJointThresholdSet n p₀ p₁ p₂ W τ₁ τ₂ τ₁₂ τ₀₁₂ :=
      ⟨⟨⟨h1, h2⟩, h12⟩, h012⟩
    have hex : ∃ m' : Fin M₀ × Fin M₁ × Fin M₂, z m'.1 m'.2.1 m'.2.2 ∈
        macJointThresholdSet n p₀ p₁ p₂ W τ₁ τ₂ τ₁₂ τ₀₁₂ ∧ m' ≠ (m₀, m₁, m₂) := by
      by_contra hno; push Not at hno
      have huniq : ∃ m : Fin M₀ × Fin M₁ × Fin M₂, z m.1 m.2.1 m.2.2 ∈
          macJointThresholdSet n p₀ p₁ p₂ W τ₁ τ₂ τ₁₂ τ₀₁₂ ∧ ∀ m', z m'.1 m'.2.1 m'.2.2 ∈
            macJointThresholdSet n p₀ p₁ p₂ W τ₁ τ₂ τ₁₂ τ₀₁₂ → m' = m :=
        ⟨(m₀, m₁, m₂), hj, fun m' hm' ↦ hno m' hm'⟩
      have hdec : (macThresholdCode n hM₀ hM₁ hM₂ p₀ p₁ p₂ W τ₁ τ₂ τ₁₂ τ₀₁₂ cb).dec y =
          (m₀, m₁, m₂) := by
        dsimp only [macThresholdCode]; rw [dite_eq_left huniq]
        exact (huniq.choose_spec.2 (m₀, m₁, m₂) hj).symm
      exact herr hdec
    obtain ⟨⟨m₀', m₁', m₂'⟩, hz', hne⟩ := hex
    rw [mem_macJointThresholdSet_iff] at hz'; dsimp only at hz'
    by_cases hm₀ : m₀' = m₀
    · subst hm₀; by_cases hm₁' : m₁' = m₁ <;> by_cases hm₂' : m₂' = m₂
      · exact absurd (by simp [hm₁', hm₂']) hne
      · subst hm₁'
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (indicator_one_le_sum
          (Finset.univ.erase m₂) T₂ (fun k ↦ z m₀' m₁' k)
          (Finset.mem_erase.mpr ⟨hm₂', Finset.mem_univ _⟩) hz'.2.1))))))
      · subst hm₂'
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (indicator_one_le_sum
          (Finset.univ.erase m₁) T₁ (fun k ↦ z m₀' k m₂')
          (Finset.mem_erase.mpr ⟨hm₁', Finset.mem_univ _⟩) hz'.1)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ((indicator_one_le_sum (Finset.univ.erase m₂) T₁₂ (fun k₂ ↦ z m₀' m₁' k₂)
            (Finset.mem_erase.mpr ⟨hm₂', Finset.mem_univ _⟩) hz'.2.2.1).trans
            (Finset.single_le_sum (fun _ _ ↦ h1s _ _ fun _ ↦ h0 _ _)
              (Finset.mem_erase.mpr ⟨hm₁', Finset.mem_univ _⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ((indicator_one_le_sum Finset.univ T₀₁₂ (fun k₂ ↦ z m₀' m₁' k₂)
          (Finset.mem_univ m₂') hz'.2.2.2).trans
          ((Finset.single_le_sum (fun _ _ ↦ h1s _ _ fun _ ↦ h0 _ _) (Finset.mem_univ m₁')).trans
            (Finset.single_le_sum (fun _ _ ↦ h1s _ _ fun _ ↦ h1s _ _ fun _ ↦ h0 _ _)
              (Finset.mem_erase.mpr ⟨hm₀, Finset.mem_univ _⟩))))))))))
  · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (h0 _ _) (h0 _ _)) (h0 _ _)) (h0 _ _)) (h1s _ _ fun _ ↦ h0 _ _))
      (h1s _ _ fun _ ↦ h0 _ _)) (h1s _ _ fun _ ↦ h1s _ _ fun _ ↦ h0 _ _))
      (h1s _ _ fun _ ↦ h1s _ _ fun _ ↦ h1s _ _ fun _ ↦ h0 _ _)

private lemma sum_erase_le_ite {M : ℕ} (m : Fin M) (f : Fin M → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hf : ∀ m' ∈ Finset.univ.erase m, f m' ≤ B) :
    (∑ m' ∈ Finset.univ.erase m, f m') ≤ if 1 < M then (M : ℝ) * B else 0 := by
  by_cases hgt : 1 < M
  · simp only [hgt, ↓reduceIte]
    have hcard : ((Finset.univ.erase m).card : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin M))
    exact (Finset.sum_le_sum hf).trans (by
      simpa [Finset.sum_const, nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard hB0)
  · have : Subsingleton (Fin M) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    have hempty : Finset.univ.erase m = ∅ := by ext x; simp [Subsingleton.elim x m]
    simp [hgt, hempty]

private lemma sum_swap12 {ι α β : Type*} (s : Finset ι) (t₁ : Finset α) (t₂ : Finset β)
    (f : ι → α → β → ℝ) :
    (∑ i ∈ s, ∑ a ∈ t₁, ∑ b ∈ t₂, f i a b) = ∑ a ∈ t₁, ∑ b ∈ t₂, ∑ i ∈ s, f i a b := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_swap13 {ι α β γ : Type*} (s : Finset ι) (t₁ : Finset α) (t₂ : Finset β)
    (t₃ : Finset γ) (f : ι → α → β → γ → ℝ) :
    (∑ i ∈ s, ∑ a ∈ t₁, ∑ b ∈ t₂, ∑ c ∈ t₃, f i a b c) =
      ∑ a ∈ t₁, ∑ b ∈ t₂, ∑ c ∈ t₃, ∑ i ∈ s, f i a b c := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ sum_swap12 s t₂ t₃ _

private lemma sum_swap_err8 {ι : Type*} [Fintype ι] {M₀ M₁ M₂ : ℕ}
    (m₀ : Fin M₀) (m₁ : Fin M₁) (m₂ : Fin M₂) (a₁ a₂ a₃ a₄ : ι → ℝ)
    (b₁ : ι → Fin M₁ → ℝ) (b₂ : ι → Fin M₂ → ℝ) (b₁₂ : ι → Fin M₁ → Fin M₂ → ℝ)
    (b₀₁₂ : ι → Fin M₀ → Fin M₁ → Fin M₂ → ℝ) :
    (∑ i, (a₁ i + a₂ i + a₃ i + a₄ i + (∑ m₁' ∈ Finset.univ.erase m₁, b₁ i m₁') +
      (∑ m₂' ∈ Finset.univ.erase m₂, b₂ i m₂') +
      (∑ m₁' ∈ Finset.univ.erase m₁, ∑ m₂' ∈ Finset.univ.erase m₂, b₁₂ i m₁' m₂') +
      (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₁', ∑ m₂', b₀₁₂ i m₀' m₁' m₂'))) =
      (∑ i, a₁ i) + (∑ i, a₂ i) + (∑ i, a₃ i) + (∑ i, a₄ i) +
      (∑ m₁' ∈ Finset.univ.erase m₁, ∑ i, b₁ i m₁') +
      (∑ m₂' ∈ Finset.univ.erase m₂, ∑ i, b₂ i m₂') +
      (∑ m₁' ∈ Finset.univ.erase m₁, ∑ m₂' ∈ Finset.univ.erase m₂, ∑ i, b₁₂ i m₁' m₂') +
      (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₁', ∑ m₂', ∑ i, b₀₁₂ i m₀' m₁' m₂') := by
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.erase m₁),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ.erase m₂),
    sum_swap12 Finset.univ (Finset.univ.erase m₁) (Finset.univ.erase m₂) b₁₂,
    sum_swap13 Finset.univ (Finset.univ.erase m₀) Finset.univ Finset.univ b₀₁₂]

private def macErrRHS {V₀ X₁ X₂ Y : Type*} [Fintype V₀] [Fintype X₁] [Fintype X₂] [Fintype Y]
    (n M₀ M₁ M₂ : ℕ) (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (τ₁ τ₂ τ₁₂ τ₀₁₂ : ℝ) : ℝ :=
  (∑ z, (macThresholdSet₁ n p₁ W τ₁)ᶜ.indicator
    (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) +
  (∑ z, (macThresholdSet₂ n p₂ W τ₂)ᶜ.indicator
    (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) +
  (∑ z, (macThresholdSet₁₂ n p₁ p₂ W τ₁₂)ᶜ.indicator
    (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) +
  (∑ z, (macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂)ᶜ.indicator
    (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) +
  (if 1 < M₁ then (M₁ : ℝ) * Real.exp (-τ₁) else 0) +
  (if 1 < M₂ then (M₂ : ℝ) * Real.exp (-τ₂) else 0) +
  (if 1 < M₁ ∧ 1 < M₂ then ((M₁ : ℝ) * (M₂ : ℝ)) * Real.exp (-τ₁₂) else 0) +
  (if 1 < M₀ then ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * Real.exp (-τ₀₁₂) else 0)

private lemma macThresholdCode_wordError_le [Fintype V₀] [Fintype X₁] [Fintype X₂] [Fintype Y]
    (n : ℕ) {M₀ M₁ M₂ : ℕ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y)
    (τ₁ τ₂ τ₁₂ τ₀₁₂ : ℝ) (m₀ : Fin M₀) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    let cellPMF := macCellPMF n M₁ M₂ p₀ p₁ p₂
    let cbPMF := PMF.pi fun _ : Fin M₀ ↦ cellPMF
    let C_cb := macThresholdCode n hM₀ hM₁ hM₂ p₀ p₁ p₂ W τ₁ τ₂ τ₁₂ τ₀₁₂
    (∑ cb, (cbPMF cb).toReal * macCommonCodeWordError W (C_cb cb) m₀ m₁ m₂) ≤
      macErrRHS n M₀ M₁ M₂ p₀ p₁ p₂ W τ₁ τ₂ τ₁₂ τ₀₁₂ := by
  classical
  intro cellPMF cbPMF C_cb
  let T₁ := macThresholdSet₁ n p₁ W τ₁; let T₂ := macThresholdSet₂ n p₂ W τ₂
  let T₁₂ := macThresholdSet₁₂ n p₁ p₂ W τ₁₂; let T₀₁₂ := macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂
  let oneFn : (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) → ℝ := fun _ ↦ 1
  let w : (Fin M₀ → (Fin n → V₀) × (Fin M₁ → (Fin n → X₁)) × (Fin M₂ → (Fin n → X₂))) →
      (Fin n → Y) → ℝ :=
    fun cb y ↦ (dmcExtend n W (fun i ↦ ((cb m₀).2.1 m₁ i, (cb m₀).2.2 m₂ i)) y).toReal
  let zPt : (Fin M₀ → (Fin n → V₀) × (Fin M₁ → (Fin n → X₁)) × (Fin M₂ → (Fin n → X₂))) →
      Fin M₀ → Fin M₁ → Fin M₂ → (Fin n → Y) →
      (Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y) :=
    fun cb a b c y ↦ ((cb a).1, (cb a).2.1 b, (cb a).2.2 c, y)
  let pt (cb : Fin M₀ → (Fin n → V₀) × (Fin M₁ → (Fin n → X₁)) × (Fin M₂ → (Fin n → X₂)))
      (S : Set ((Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)))
      (a : Fin M₀) (b : Fin M₁) (c : Fin M₂) (y : Fin n → Y) : ℝ :=
    (cbPMF cb).toReal * w cb y * S.indicator oneFn (zPt cb a b c y)
  let term (S : Set ((Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)))
      a b c : ℝ := ∑ cb, ∑ y, pt cb S a b c y
  have hsum_pt : ∀ cb (S : Set ((Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)))
      a b c, (∑ y, pt cb S a b c y) =
      (cbPMF cb).toReal * ∑ y, S.indicator (fun _ ↦ w cb y) (zPt cb a b c y) :=
    fun cb S a b c ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h : zPt cb a b c y ∈ S <;> simp [pt, oneFn, h, mul_assoc]
  have hcell : ∀ (S : Set ((Fin n → V₀) × (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y))) b c,
      term S m₀ b c = ∑ cell, (cellPMF cell).toReal * ∑ y, S.indicator
        (fun _ ↦ (dmcExtend n W (fun i ↦ (cell.2.1 m₁ i, cell.2.2 m₂ i)) y).toReal)
        (cell.1, cell.2.1 b, cell.2.2 c, y) := fun S b c ↦ by
    dsimp only [term]; simp_rw [hsum_pt]
    exact sum_pi_eval_mul (macCellPMF n M₁ M₂ p₀ p₁ p₂) (fun cell ↦ ∑ y, S.indicator
      (fun _ ↦ (dmcExtend n W (fun i ↦ (cell.2.1 m₁ i, cell.2.2 m₂ i)) y).toReal)
      (cell.1, cell.2.1 b, cell.2.2 c, y)) m₀
  have hmiss : ∀ S, term S m₀ m₁ m₂ =
      ∑ z, S.indicator (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z := fun S ↦ by
    rw [hcell S m₁ m₂, sum_macCellPMF_single n M₁ M₂ p₀ p₁ p₂ m₁ m₂ (fun v x₁ x₂ ↦ ∑ y,
      S.indicator (fun _ ↦ (dmcExtend n W (fun i ↦ (x₁ i, x₂ i)) y).toReal) (v, x₁, x₂, y))]
    simp only [Fintype.sum_prod_type, macCommonBlockJointPMF_apply, ENNReal.toReal_mul,
      Finset.mul_sum, Set.indicator_apply, mul_ite, mul_zero, ← mul_assoc]
  have hcb : ∀ cb, (cbPMF cb).toReal * macCommonCodeWordError W (C_cb cb) m₀ m₁ m₂ ≤
      (∑ y, pt cb T₁ᶜ m₀ m₁ m₂ y) + (∑ y, pt cb T₂ᶜ m₀ m₁ m₂ y) +
      (∑ y, pt cb T₁₂ᶜ m₀ m₁ m₂ y) + (∑ y, pt cb T₀₁₂ᶜ m₀ m₁ m₂ y) +
      (∑ m₁' ∈ Finset.univ.erase m₁, ∑ y, pt cb T₁ m₀ m₁' m₂ y) +
      (∑ m₂' ∈ Finset.univ.erase m₂, ∑ y, pt cb T₂ m₀ m₁ m₂' y) +
      (∑ m₁' ∈ Finset.univ.erase m₁, ∑ m₂' ∈ Finset.univ.erase m₂, ∑ y, pt cb T₁₂ m₀ m₁' m₂' y) +
      (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₁', ∑ m₂', ∑ y, pt cb T₀₁₂ m₀' m₁' m₂' y) :=
    fun cb ↦ by
      rw [macCommonCodeWordError_def, Finset.mul_sum, ← sum_swap_err8 m₀ m₁ m₂]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hm := mul_le_mul_of_nonneg_left
        (macThresholdCode_dec_union n hM₀ hM₁ hM₂ p₀ p₁ p₂ W τ₁ τ₂ τ₁₂ τ₀₁₂ cb m₀ m₁ m₂ y)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg : 0 ≤ (cbPMF cb).toReal * w cb y)
      have hrew : (cbPMF cb).toReal * (if (C_cb cb).dec y ≠ (m₀, m₁, m₂) then w cb y else 0) =
          (cbPMF cb).toReal * w cb y *
            (if (C_cb cb).dec y ≠ (m₀, m₁, m₂) then (1 : ℝ) else 0) := by
        split_ifs <;> ring
      rw [← hrew] at hm; refine hm.trans_eq ?_; simp_rw [mul_add, Finset.mul_sum]; rfl
  have hexp : (∑ cb, (cbPMF cb).toReal * macCommonCodeWordError W (C_cb cb) m₀ m₁ m₂) ≤
      term T₁ᶜ m₀ m₁ m₂ + term T₂ᶜ m₀ m₁ m₂ + term T₁₂ᶜ m₀ m₁ m₂ + term T₀₁₂ᶜ m₀ m₁ m₂ +
      (∑ m₁' ∈ Finset.univ.erase m₁, term T₁ m₀ m₁' m₂) +
      (∑ m₂' ∈ Finset.univ.erase m₂, term T₂ m₀ m₁ m₂') +
      (∑ m₁' ∈ Finset.univ.erase m₁, ∑ m₂' ∈ Finset.univ.erase m₂, term T₁₂ m₀ m₁' m₂') +
      (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₁', ∑ m₂', term T₀₁₂ m₀' m₁' m₂') :=
    (Finset.sum_le_sum fun cb _ ↦ hcb cb).trans_eq (sum_swap_err8 m₀ m₁ m₂ _ _ _ _ _ _ _ _)
  simp_rw [hmiss] at hexp
  have hs1 : (∑ m₁' ∈ Finset.univ.erase m₁, term T₁ m₀ m₁' m₂) ≤
      if 1 < M₁ then (M₁ : ℝ) * Real.exp (-τ₁) else 0 :=
    sum_erase_le_ite m₁ _ (Real.exp (-τ₁)) (Real.exp_pos _).le fun m₁' hm₁' ↦
      (hcell T₁ m₁' m₂).trans_le (mac_collision1_le n M₁ M₂ p₀ p₁ p₂ W τ₁
        (Finset.mem_erase.mp hm₁').1 m₂)
  have hs2 : (∑ m₂' ∈ Finset.univ.erase m₂, term T₂ m₀ m₁ m₂') ≤
      if 1 < M₂ then (M₂ : ℝ) * Real.exp (-τ₂) else 0 :=
    sum_erase_le_ite m₂ _ (Real.exp (-τ₂)) (Real.exp_pos _).le fun m₂' hm₂' ↦
      (hcell T₂ m₁ m₂').trans_le (mac_collision2_le n M₁ M₂ p₀ p₁ p₂ W τ₂
        m₁ (Finset.mem_erase.mp hm₂').1)
  have hs12 : (∑ m₁' ∈ Finset.univ.erase m₁, ∑ m₂' ∈ Finset.univ.erase m₂, term T₁₂ m₀ m₁' m₂') ≤
      if 1 < M₁ ∧ 1 < M₂ then ((M₁ : ℝ) * (M₂ : ℝ)) * Real.exp (-τ₁₂) else 0 := by
    refine (sum_erase_le_ite m₁ _ (if 1 < M₂ then (M₂ : ℝ) * Real.exp (-τ₁₂) else 0)
      (by split_ifs <;> positivity) fun m₁' hm₁' ↦ sum_erase_le_ite m₂ _ (Real.exp (-τ₁₂))
        (Real.exp_pos _).le fun m₂' hm₂' ↦ (hcell T₁₂ m₁' m₂').trans_le
          (mac_collision12_le n M₁ M₂ p₀ p₁ p₂ W τ₁₂ (Finset.mem_erase.mp hm₁').1
            (Finset.mem_erase.mp hm₂').1)).trans ?_
    by_cases h1 : 1 < M₁ <;> by_cases h2 : 1 < M₂ <;> simp [h1, h2, mul_assoc]
  have hs012 : (∑ m₀' ∈ Finset.univ.erase m₀, ∑ m₁', ∑ m₂', term T₀₁₂ m₀' m₁' m₂') ≤
      if 1 < M₀ then ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * Real.exp (-τ₀₁₂) else 0 := by
    refine (sum_erase_le_ite m₀ _ ((M₁ : ℝ) * (M₂ : ℝ) * Real.exp (-τ₀₁₂)) (by positivity)
      fun m₀' hm₀' ↦ ?_).trans ?_
    · have hinner : ∀ m₁' : Fin M₁, (∑ m₂' : Fin M₂, term T₀₁₂ m₀' m₁' m₂') ≤
          (M₂ : ℝ) * Real.exp (-τ₀₁₂) := fun m₁' ↦ by
        dsimp only [term]; simp_rw [hsum_pt]
        refine (Finset.sum_le_sum (s := Finset.univ) fun m₂' _ ↦
          mac_collision012_le n M₀ M₁ M₂ p₀ p₁ p₂ W τ₀₁₂
            (Finset.mem_erase.mp hm₀').1 m₁ m₁' m₂ m₂').trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine (Finset.sum_le_sum (s := Finset.univ) fun m₁' _ ↦ hinner m₁').trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    · by_cases h0 : 1 < M₀ <;> simp [h0, mul_assoc]
  rw [macErrRHS]; linarith

/-- **Non-asymptotic superposition random-coding bound** for the two-user DM-MAC with a common
message using unique joint likelihood-ratio threshold decoding. -/
theorem exists_macCommonBlockCode_avgBlockError_le [Fintype V₀] [Fintype X₁] [Fintype X₂]
    [Fintype Y] (n : ℕ) {M₀ M₁ M₂ : ℕ} (hM₀ : 1 ≤ M₀) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) (τ₁ τ₂ τ₁₂ τ₀₁₂ : ℝ) :
    ∃ C : MacCommonBlockCode X₁ X₂ Y n M₀ M₁ M₂,
      macCommonAvgBlockError W C ≤
        (∑ z, (macThresholdSet₁ n p₁ W τ₁)ᶜ.indicator
          (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) +
        (∑ z, (macThresholdSet₂ n p₂ W τ₂)ᶜ.indicator
          (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) +
        (∑ z, (macThresholdSet₁₂ n p₁ p₂ W τ₁₂)ᶜ.indicator
          (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) +
        (∑ z, (macThresholdSet₀₁₂ n p₀ p₁ p₂ W τ₀₁₂)ᶜ.indicator
          (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) +
        (if 1 < M₁ then (M₁ : ℝ) * Real.exp (-τ₁) else 0) +
        (if 1 < M₂ then (M₂ : ℝ) * Real.exp (-τ₂) else 0) +
        (if 1 < M₁ ∧ 1 < M₂ then ((M₁ : ℝ) * (M₂ : ℝ)) * Real.exp (-τ₁₂) else 0) +
        (if 1 < M₀ then ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * Real.exp (-τ₀₁₂) else 0) := by
  classical
  let cbPMF := PMF.pi fun _ : Fin M₀ ↦ macCellPMF n M₁ M₂ p₀ p₁ p₂
  let C_cb := macThresholdCode n hM₀ hM₁ hM₂ p₀ p₁ p₂ W τ₁ τ₂ τ₁₂ τ₀₁₂
  have hden : (0 : ℝ) < (M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) := by positivity
  have hrew : ∀ cb, (cbPMF cb).toReal * macCommonAvgBlockError W (C_cb cb) =
      (∑ m₀, ∑ m₁, ∑ m₂, (cbPMF cb).toReal * macCommonCodeWordError W (C_cb cb) m₀ m₁ m₂) /
        ((M₀ : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) := fun cb ↦ by
    rw [macCommonAvgBlockError_def, ← mul_div_assoc, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun m₀ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.mul_sum _ _ _
  have havg : (∑ cb, (cbPMF cb).toReal * macCommonAvgBlockError W (C_cb cb)) ≤
      macErrRHS n M₀ M₁ M₂ p₀ p₁ p₂ W τ₁ τ₂ τ₁₂ τ₀₁₂ := by
    simp_rw [hrew, ← Finset.sum_div]; rw [div_le_iff₀ hden, sum_swap13]
    refine (Finset.sum_le_sum fun m₀ _ ↦ Finset.sum_le_sum fun m₁ _ ↦
      Finset.sum_le_sum fun m₂ _ ↦ macThresholdCode_wordError_le n hM₀ hM₁ hM₂
        p₀ p₁ p₂ W τ₁ τ₂ τ₁₂ τ₀₁₂ m₀ m₁ m₂).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  obtain ⟨cb₀, hcb₀⟩ := exists_le_of_pmf_expectation_le cbPMF havg
  exact ⟨C_cb cb₀, hcb₀⟩

end RandomCoding

/-! ### Slepian–Wolf achievability theorems and concrete witness -/

section SlepianWolf

private def macMsgCount (R : ℝ) (n : ℕ) : ℕ := if R = 0 then 1 else ⌈Real.exp ((n : ℝ) * R)⌉₊

private lemma macMsgCount_pos (R : ℝ) (n : ℕ) : 1 ≤ macMsgCount R n := by
  by_cases h : R = 0 <;> simp [macMsgCount, h, Real.exp_pos]

private lemma macMsgCount_rate_le {R : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    R ≤ Real.log (macMsgCount R n) / (n : ℝ) := by
  by_cases h0 : R = 0
  · simp [macMsgCount, h0]
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hexp_le : Real.exp ((n : ℝ) * R) ≤ (macMsgCount R n : ℝ) := by
      simpa [macMsgCount, h0] using Nat.le_ceil (Real.exp ((n : ℝ) * R))
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at hlog; exact (le_div_iff₀ hn_pos).mpr (by linarith)

private lemma macMsgCount_le_two_mul_exp {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    (macMsgCount R n : ℝ) ≤ 2 * Real.exp ((n : ℝ) * R) := by
  by_cases h0 : R = 0
  · simp [macMsgCount, h0]
  · have hexp_ge1 : 1 ≤ Real.exp ((n : ℝ) * R) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hR)
    have hlt := Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ) * R)).le
    simp only [macMsgCount, h0, ↓reduceIte]; linarith

private lemma one_lt_macMsgCount_imp_ne_zero {R : ℝ} {n : ℕ} (h : 1 < macMsgCount R n) :
    R ≠ 0 := fun h0 ↦ by simp [macMsgCount, h0] at h

private lemma mac_ite_collision_le {n : ℕ} (P : Prop) [Decidable P] {S I δ B M : ℝ}
    (hP : P → S ≠ 0) (hδ : δ ≤ if S = 0 then 1 else (I - S) / 2)
    (hB0 : 0 ≤ B) (hM : P → M ≤ B * Real.exp ((n : ℝ) * S)) :
    (if P then M * Real.exp (-((n : ℝ) * (I - δ))) else 0) ≤ B * (Real.exp (-δ)) ^ n := by
  split_ifs with h
  · have hd : δ ≤ (I - S) / 2 :=
      hδ.trans_eq (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (hP h))
    have hexp : Real.exp ((n : ℝ) * S) * Real.exp (-((n : ℝ) * (I - δ))) ≤
        (Real.exp (-δ)) ^ n := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    calc M * Real.exp (-((n : ℝ) * (I - δ)))
        ≤ (B * Real.exp ((n : ℝ) * S)) * Real.exp (-((n : ℝ) * (I - δ))) :=
            mul_le_mul_of_nonneg_right (hM h) (Real.exp_pos _).le
      _ = B * (Real.exp ((n : ℝ) * S) * Real.exp (-((n : ℝ) * (I - δ)))) := mul_assoc _ _ _
      _ ≤ B * (Real.exp (-δ)) ^ n := mul_le_mul_of_nonneg_left hexp hB0
  · positivity

private lemma mac_single_ite_collision_le (n : ℕ) (R I δ : ℝ) (hR : 0 ≤ R)
    (hδ : δ ≤ if R = 0 then 1 else (I - R) / 2) :
    (if 1 < macMsgCount R n then
      (macMsgCount R n : ℝ) * Real.exp (-((n : ℝ) * (I - δ))) else 0) ≤
      2 * (Real.exp (-δ)) ^ n :=
  mac_ite_collision_le (1 < macMsgCount R n) one_lt_macMsgCount_imp_ne_zero hδ
    (by positivity) fun _ ↦ macMsgCount_le_two_mul_exp hR n

private lemma macMsgCount_mul_le {R₁ R₂ : ℝ} (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂) (n : ℕ) :
    (macMsgCount R₁ n : ℝ) * (macMsgCount R₂ n : ℝ) ≤ 4 * Real.exp ((n : ℝ) * (R₁ + R₂)) := by
  calc (macMsgCount R₁ n : ℝ) * (macMsgCount R₂ n : ℝ)
      ≤ (2 * Real.exp ((n : ℝ) * R₁)) * (2 * Real.exp ((n : ℝ) * R₂)) :=
        mul_le_mul (macMsgCount_le_two_mul_exp h1 n) (macMsgCount_le_two_mul_exp h2 n)
          (Nat.cast_nonneg _) (by positivity)
    _ = 4 * Real.exp ((n : ℝ) * (R₁ + R₂)) := by rw [mul_add, Real.exp_add]; ring

private lemma mac_pair_ite_collision_le (n : ℕ) (R₁ R₂ I δ : ℝ) (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂)
    (hδ : δ ≤ if R₁ + R₂ = 0 then 1 else (I - (R₁ + R₂)) / 2) :
    (if 1 < macMsgCount R₁ n ∧ 1 < macMsgCount R₂ n then
      ((macMsgCount R₁ n : ℝ) * (macMsgCount R₂ n : ℝ)) * Real.exp (-((n : ℝ) * (I - δ))) else 0) ≤
      4 * (Real.exp (-δ)) ^ n :=
  mac_ite_collision_le (1 < macMsgCount R₁ n ∧ 1 < macMsgCount R₂ n)
    (fun h ↦ by linarith [lt_of_le_of_ne h1 (one_lt_macMsgCount_imp_ne_zero h.1).symm, h2])
    hδ (by positivity) fun _ ↦ macMsgCount_mul_le h1 h2 n

private lemma mac_triple_ite_collision_le (n : ℕ) (R₀ R₁ R₂ I δ : ℝ) (h0 : 0 ≤ R₀)
    (h1 : 0 ≤ R₁) (h2 : 0 ≤ R₂)
    (hδ : δ ≤ if R₀ + R₁ + R₂ = 0 then 1 else (I - (R₀ + R₁ + R₂)) / 2) :
    (if 1 < macMsgCount R₀ n then
      ((macMsgCount R₀ n : ℝ) * (macMsgCount R₁ n : ℝ) * (macMsgCount R₂ n : ℝ)) *
        Real.exp (-((n : ℝ) * (I - δ))) else 0) ≤ 8 * (Real.exp (-δ)) ^ n :=
  mac_ite_collision_le (1 < macMsgCount R₀ n)
    (fun h ↦ by linarith [lt_of_le_of_ne h0 (one_lt_macMsgCount_imp_ne_zero h).symm, h1, h2])
    hδ (by positivity) fun _ ↦ by
      calc (macMsgCount R₀ n : ℝ) * (macMsgCount R₁ n : ℝ) * (macMsgCount R₂ n : ℝ)
          ≤ (4 * Real.exp ((n : ℝ) * (R₀ + R₁))) * (2 * Real.exp ((n : ℝ) * R₂)) :=
            mul_le_mul (macMsgCount_mul_le h0 h1 n) (macMsgCount_le_two_mul_exp h2 n)
              (Nat.cast_nonneg _) (by positivity)
        _ = 8 * Real.exp ((n : ℝ) * (R₀ + R₁ + R₂)) := by simp_rw [mul_add, Real.exp_add]; ring

section RateRegions

variable {V₀ X₁ X₂ Y : Type*} [Fintype V₀] [Fintype X₁] [Fintype X₂] [Fintype Y]
  [MeasurableSpace V₀] [MeasurableSingletonClass V₀] [MeasurableSpace X₁]
  [MeasurableSingletonClass X₁] [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **Slepian–Wolf (1973) code-sequence achievability** in nats for the two-user DM-MAC with a
common message. -/
theorem exists_seq_macCommonBlockCode_of_lt (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) {R₀ R₁ R₂ : ℝ}
    (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (h1 : R₁ = 0 ∨ R₁ < condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.1)
      (fun z ↦ z.2.2.2) (fun z ↦ (z.2.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure)
    (h2 : R₂ = 0 ∨ R₂ < condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.1)
      (fun z ↦ z.2.2.2) (fun z ↦ (z.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure)
    (h12 : R₁ + R₂ = 0 ∨ R₁ + R₂ < condMutualInfoRVReal
      (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2) (fun z ↦ z.1)
      (macCommonJointPMF p₀ p₁ p₂ W).toMeasure)
    (h012 : R₀ + R₁ + R₂ = 0 ∨ R₀ + R₁ + R₂ < (mutualInfoRV
      (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2)
      (macCommonJointPMF p₀ p₁ p₂ W).toMeasure).toReal) :
    ∃ (M₀ M₁ M₂ : ℕ → ℕ) (C : ∀ n, MacCommonBlockCode X₁ X₂ Y n (M₀ n) (M₁ n) (M₂ n)),
      (∀ n, 1 ≤ M₀ n ∧ 1 ≤ M₁ n ∧ 1 ≤ M₂ n) ∧
      (∀ n, 1 ≤ n →
        R₀ ≤ Real.log (M₀ n) / n ∧ R₁ ≤ Real.log (M₁ n) / n ∧ R₂ ≤ Real.log (M₂ n) / n) ∧
      Tendsto (fun n ↦ macCommonAvgBlockError W (C n)) atTop (nhds 0) := by
  set μ := (macCommonJointPMF p₀ p₁ p₂ W).toMeasure
  set I₁ := condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.1) (fun z ↦ z.2.2.2)
    (fun z ↦ (z.2.2.1, z.1)) μ
  set I₂ := condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.1) (fun z ↦ z.2.2.2)
    (fun z ↦ (z.2.1, z.1)) μ
  set I₁₂ := condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1))
    (fun z ↦ z.2.2.2) (fun z ↦ z.1) μ
  set I₀₁₂ := (mutualInfoRV (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1))
    (fun z ↦ z.2.2.2) μ).toReal
  set d₁ := if R₁ = 0 then 1 else (I₁ - R₁) / 2
  set d₂ := if R₂ = 0 then 1 else (I₂ - R₂) / 2
  set d₁₂ := if R₁ + R₂ = 0 then 1 else (I₁₂ - (R₁ + R₂)) / 2
  set d₀₁₂ := if R₀ + R₁ + R₂ = 0 then 1 else (I₀₁₂ - (R₀ + R₁ + R₂)) / 2
  set δ := min 1 (min d₁ (min d₂ (min d₁₂ d₀₁₂)))
  have hpos_d : ∀ {S I : ℝ}, (S = 0 ∨ S < I) → 0 < if S = 0 then 1 else (I - S) / 2 :=
    fun hSI ↦ by split_ifs with h <;> [exact one_pos; linarith [hSI.resolve_left h]]
  have hδ : 0 < δ :=
    lt_min one_pos (lt_min (hpos_d h1) (lt_min (hpos_d h2) (lt_min (hpos_d h12) (hpos_d h012))))
  let M₀ := macMsgCount R₀; let M₁ := macMsgCount R₁; let M₂ := macMsgCount R₂
  have hcode : ∀ n : ℕ, ∃ C : MacCommonBlockCode X₁ X₂ Y n (M₀ n) (M₁ n) (M₂ n),
      1 ≤ n → macCommonAvgBlockError W C ≤
        (macInfoVariance₁ p₀ p₁ p₂ W + macInfoVariance₂ p₀ p₁ p₂ W +
          macInfoVariance₁₂ p₀ p₁ p₂ W + macInfoVariance₀₁₂ p₀ p₁ p₂ W) / ((n : ℝ) * δ ^ 2) +
          16 * (Real.exp (-δ)) ^ n := fun n ↦ by
    obtain ⟨C, hC⟩ := exists_macCommonBlockCode_avgBlockError_le n
      (macMsgCount_pos R₀ n) (macMsgCount_pos R₁ n) (macMsgCount_pos R₂ n)
      p₀ p₁ p₂ W ((n : ℝ) * (I₁ - δ)) ((n : ℝ) * (I₂ - δ)) ((n : ℝ) * (I₁₂ - δ))
      ((n : ℝ) * (I₀₁₂ - δ))
    refine ⟨C, fun hn ↦ ?_⟩
    have hc1 : (∑ z, (macThresholdSet₁ n p₁ W ((n : ℝ) * (I₁ - δ)))ᶜ.indicator
        (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) ≤
        macInfoVariance₁ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) :=
      chebyshev_not_macThreshold₁ hn p₀ p₁ p₂ W hδ
    have hc2 : (∑ z, (macThresholdSet₂ n p₂ W ((n : ℝ) * (I₂ - δ)))ᶜ.indicator
        (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) ≤
        macInfoVariance₂ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) :=
      chebyshev_not_macThreshold₂ hn p₀ p₁ p₂ W hδ
    have hc12 : (∑ z, (macThresholdSet₁₂ n p₁ p₂ W ((n : ℝ) * (I₁₂ - δ)))ᶜ.indicator
        (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) ≤
        macInfoVariance₁₂ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) :=
      chebyshev_not_macThreshold₁₂ hn p₀ p₁ p₂ W hδ
    have hc012 : (∑ z, (macThresholdSet₀₁₂ n p₀ p₁ p₂ W ((n : ℝ) * (I₀₁₂ - δ)))ᶜ.indicator
        (fun z ↦ (macCommonBlockJointPMF n p₀ p₁ p₂ W z).toReal) z) ≤
        macInfoVariance₀₁₂ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) :=
      chebyshev_not_macThreshold₀₁₂ hn p₀ p₁ p₂ W hδ
    have ht1 := mac_single_ite_collision_le n R₁ I₁ δ hR₁
      ((min_le_right _ _).trans (min_le_left _ _))
    have ht2 := mac_single_ite_collision_le n R₂ I₂ δ hR₂
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have ht12 := mac_pair_ite_collision_le n R₁ R₂ I₁₂ δ hR₁ hR₂
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
    have ht012 := mac_triple_ite_collision_le n R₀ R₁ R₂ I₀₁₂ δ hR₀ hR₁ hR₂
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))))
    have hdiv : macInfoVariance₁ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) +
        macInfoVariance₂ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) +
        macInfoVariance₁₂ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) +
        macInfoVariance₀₁₂ p₀ p₁ p₂ W / ((n : ℝ) * δ ^ 2) =
        (macInfoVariance₁ p₀ p₁ p₂ W + macInfoVariance₂ p₀ p₁ p₂ W +
          macInfoVariance₁₂ p₀ p₁ p₂ W + macInfoVariance₀₁₂ p₀ p₁ p₂ W) / ((n : ℝ) * δ ^ 2) := by
      simp only [add_div]
    linarith
  choose C hC using hcode
  refine ⟨M₀, M₁, M₂, C, fun n ↦ ⟨macMsgCount_pos R₀ n, macMsgCount_pos R₁ n,
    macMsgCount_pos R₂ n⟩, fun n hn ↦ ⟨macMsgCount_rate_le hn, macMsgCount_rate_le hn,
    macMsgCount_rate_le hn⟩, ?_⟩
  set Vsum := macInfoVariance₁ p₀ p₁ p₂ W + macInfoVariance₂ p₀ p₁ p₂ W +
    macInfoVariance₁₂ p₀ p₁ p₂ W + macInfoVariance₀₁₂ p₀ p₁ p₂ W
  have ht1 : Tendsto (fun n : ℕ ↦ Vsum / ((n : ℝ) * δ ^ 2)) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (Vsum / δ ^ 2) * (1 / (n : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := Vsum / δ ^ 2)).mul tendsto_one_div_atTop_nhds_zero_nat
    exact h0.congr fun n ↦ by rw [div_mul_div_comm, mul_one, mul_comm (δ ^ 2)]
  have ht2 : Tendsto (fun n : ℕ ↦ 16 * (Real.exp (-δ)) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (16 : ℝ))).mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.exp_pos (-δ)).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)))
  refine squeeze_zero' (Eventually.of_forall fun n ↦ macCommonAvgBlockError_nonneg W (C n))
    (eventually_atTop.mpr ⟨1, hC⟩) (by simpa using ht1.add ht2)

/-- **Slepian–Wolf (1973) achievability (strict-or-zero region, nats)**. -/
theorem isAchievableMacCommonRateTriple_of_lt (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) {R₀ R₁ R₂ : ℝ}
    (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (h1 : R₁ = 0 ∨ R₁ < condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.1)
      (fun z ↦ z.2.2.2) (fun z ↦ (z.2.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure)
    (h2 : R₂ = 0 ∨ R₂ < condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.1)
      (fun z ↦ z.2.2.2) (fun z ↦ (z.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure)
    (h12 : R₁ + R₂ = 0 ∨ R₁ + R₂ < condMutualInfoRVReal
      (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2) (fun z ↦ z.1)
      (macCommonJointPMF p₀ p₁ p₂ W).toMeasure)
    (h012 : R₀ + R₁ + R₂ = 0 ∨ R₀ + R₁ + R₂ < (mutualInfoRV
      (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2)
      (macCommonJointPMF p₀ p₁ p₂ W).toMeasure).toReal) :
    IsAchievableMacCommonRateTriple W R₀ R₁ R₂ := by
  obtain ⟨M₀, M₁, M₂, C, hpos, hrate, htend⟩ :=
    exists_seq_macCommonBlockCode_of_lt p₀ p₁ p₂ W hR₀ hR₁ hR₂ h1 h2 h12 h012
  refine ⟨hR₀, hR₁, hR₂, fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 ε hε)
  refine ⟨max 1 N₁, le_max_left 1 N₁, fun n hn ↦ ?_⟩
  obtain ⟨hm₀, hm₁, hm₂⟩ := hpos n
  obtain ⟨hr₀, hr₁, hr₂⟩ := hrate n ((le_max_left 1 N₁).trans hn)
  exact ⟨M₀ n, M₁ n, M₂ n, C n, hm₀, hm₁, hm₂, by linarith, by linarith, by linarith,
    (hN₁ n ((le_max_right 1 N₁).trans hn)).le⟩

/-- **Slepian–Wolf (1973) achievability theorem (closed region, nats)**. -/
theorem isAchievableMacCommonRateTriple_of_le (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁) (p₂ : V₀ → PMF X₂)
    (W : DiscreteChannel (X₁ × X₂) Y) {R₀ R₁ R₂ : ℝ}
    (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (h1 : R₁ ≤ condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.1)
      (fun z ↦ z.2.2.2) (fun z ↦ (z.2.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure)
    (h2 : R₂ ≤ condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.1)
      (fun z ↦ z.2.2.2) (fun z ↦ (z.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure)
    (h12 : R₁ + R₂ ≤ condMutualInfoRVReal
      (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2) (fun z ↦ z.1)
      (macCommonJointPMF p₀ p₁ p₂ W).toMeasure)
    (h012 : R₀ + R₁ + R₂ ≤ (mutualInfoRV
      (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2)
      (macCommonJointPMF p₀ p₁ p₂ W).toMeasure).toReal) :
    IsAchievableMacCommonRateTriple W R₀ R₁ R₂ := by
  let c : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hfac : ∀ k : ℕ, 0 < c k ∧ c k < 1 := fun k ↦ by
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    exact ⟨sub_pos.mpr ((div_lt_one (by linarith)).mpr hk2), sub_lt_self _ (by positivity)⟩
  have hsc : ∀ k : ℕ, ∀ {S I : ℝ}, 0 ≤ S → S ≤ I → c k * S = 0 ∨ c k * S < I :=
    fun k {S I} hS hSI ↦ by
      by_cases h0 : c k * S = 0
      · exact Or.inl h0
      · have hSpos : 0 < S := lt_of_le_of_ne hS (fun h ↦ h0 (by simp [← h]))
        exact Or.inr (by nlinarith [hfac k])
  have hc_tend : Tendsto c atTop (nhds 1) := by
    simpa [c, one_div, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
  have hmem : ∀ k : ℕ, (c k * R₀, c k * R₁, c k * R₂) ∈
      {r : ℝ × ℝ × ℝ | IsAchievableMacCommonRateTriple W r.1 r.2.1 r.2.2} := fun k ↦ by
    refine isAchievableMacCommonRateTriple_of_lt p₀ p₁ p₂ W (mul_nonneg (hfac k).1.le hR₀)
      (mul_nonneg (hfac k).1.le hR₁) (mul_nonneg (hfac k).1.le hR₂)
      (hsc k hR₁ h1) (hsc k hR₂ h2) ?_ ?_
    · rw [← mul_add]; exact hsc k (by linarith) h12
    · rw [← mul_add, ← mul_add]; exact hsc k (by linarith) h012
  have hpt : Tendsto (fun k ↦ (c k * R₀, c k * R₁, c k * R₂)) atTop (nhds (R₀, R₁, R₂)) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    simpa using (hc_tend.mul_const R₀).prodMk ((hc_tend.mul_const R₁).prodMk (hc_tend.mul_const R₂))
  exact (isClosed_setOf_isAchievableMacCommonRateTriple W).mem_of_tendsto hpt
    (Eventually.of_forall hmem)

/-- **Slepian–Wolf (1973) achievability theorem (closed region, bits)**. -/
theorem isAchievableMacCommonRateTripleBits_of_le (p₀ : PMF V₀) (p₁ : V₀ → PMF X₁)
    (p₂ : V₀ → PMF X₂) (W : DiscreteChannel (X₁ × X₂) Y) {R₀ R₁ R₂ : ℝ}
    (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (h1 : R₁ ≤ condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.1)
      (fun z ↦ z.2.2.2) (fun z ↦ (z.2.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure /
      Real.log 2)
    (h2 : R₂ ≤ condMutualInfoRVReal (fun z : V₀ × X₁ × X₂ × Y ↦ z.2.2.1)
      (fun z ↦ z.2.2.2) (fun z ↦ (z.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure /
      Real.log 2)
    (h12 : R₁ + R₂ ≤ condMutualInfoRVReal
      (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2) (fun z ↦ z.1)
      (macCommonJointPMF p₀ p₁ p₂ W).toMeasure / Real.log 2)
    (h012 : R₀ + R₁ + R₂ ≤ (mutualInfoRV
      (fun z : V₀ × X₁ × X₂ × Y ↦ (z.2.1, z.2.2.1)) (fun z ↦ z.2.2.2)
      (macCommonJointPMF p₀ p₁ p₂ W).toMeasure).toReal / Real.log 2) :
    IsAchievableMacCommonRateTripleBits W R₀ R₁ R₂ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [isAchievableMacCommonRateTripleBits_iff]
  refine isAchievableMacCommonRateTriple_of_le p₀ p₁ p₂ W (mul_nonneg hR₀ hlog2.le)
    (mul_nonneg hR₁ hlog2.le) (mul_nonneg hR₂ hlog2.le) ((le_div_iff₀ hlog2).mp h1)
    ((le_div_iff₀ hlog2).mp h2) ?_ ?_
  · rw [← add_mul]; exact (le_div_iff₀ hlog2).mp h12
  · rw [← add_mul, ← add_mul]; exact (le_div_iff₀ hlog2).mp h012

end RateRegions

/-- Concrete zero-hypothesis witness on `Bool` alphabets with strictly positive achievable rates
`R₀, R₁, R₂ > 0`. -/
theorem exists_macCommon_achievable_witness :
    ∃ (W : DiscreteChannel (Bool × Bool) Bool) (R₀ R₁ R₂ : ℝ),
      0 < R₀ ∧ 0 < R₁ ∧ 0 < R₂ ∧ IsAchievableMacCommonRateTriple W R₀ R₁ R₂ := by
  let u : PMF Bool := ⟨fun _ ↦ (2 : ℝ≥0∞)⁻¹,
    (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two :
      (∑ _ : Bool, (2 : ℝ≥0∞)⁻¹) = 1) ▸ hasSum_fintype _⟩
  let p₀ : PMF Bool := u; let p₁ : Bool → PMF Bool := fun _ ↦ u
  let p₂ : Bool → PMF Bool := fun _ ↦ u
  let W : DiscreteChannel (Bool × Bool) Bool := fun p ↦ PMF.pure (xor p.1 p.2)
  have hu : ∀ b : Bool, (u b).toReal = 1 / 2 := fun _ ↦ by
    change ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2; norm_num
  have hW : ∀ x₁ x₂ y : Bool, (W (x₁, x₂) y).toReal = if y = xor x₁ x₂ then 1 else 0 :=
    fun x₁ x₂ y ↦ by dsimp [W]; by_cases h : y = xor x₁ x₂ <;> simp [h]
  have hc2 : ∀ v x₂ y : Bool, (macCondYGivenV₂ p₁ W v x₂ y).toReal = 1 / 2 := fun v x₂ y ↦ by
    rw [toReal_macCondYGivenV₂, Fintype.sum_bool]; cases x₂ <;> cases y <;> simp [p₁, hu, hW]
  have hc1 : ∀ v x₁ y : Bool, (macCondYGivenV₁ p₂ W v x₁ y).toReal = 1 / 2 := fun v x₁ y ↦ by
    rw [toReal_macCondYGivenV₁, Fintype.sum_bool]; cases x₁ <;> cases y <;> simp [p₂, hu, hW]
  have hcV : ∀ v y : Bool, (macCondYGivenV p₁ p₂ W v y).toReal = 1 / 2 := fun v y ↦ by
    rw [toReal_macCondYGivenV, Fintype.sum_bool]; cases y <;> simp [p₁, p₂, hu, hW] <;> norm_num
  have hout : ∀ y : Bool, (macOutputPMF p₀ p₁ p₂ W y).toReal = 1 / 2 := fun y ↦ by
    rw [toReal_macOutputPMF, Fintype.sum_bool]; simp [p₀, hu, hcV]; norm_num
  have hI1 : condMutualInfoRVReal (fun z : Bool × Bool × Bool × Bool ↦ z.2.1) (fun z ↦ z.2.2.2)
      (fun z ↦ (z.2.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure = Real.log 2 := by
    rw [← sum_macCommonJointPMF_mul_macInfoDensity₁]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, toReal_macCommonJointPMF,
      macInfoDensity₁_def, p₀, p₁, p₂, hu, hW, hc2]; norm_num; ring
  have hI2 : condMutualInfoRVReal (fun z : Bool × Bool × Bool × Bool ↦ z.2.2.1) (fun z ↦ z.2.2.2)
      (fun z ↦ (z.2.1, z.1)) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure = Real.log 2 := by
    rw [← sum_macCommonJointPMF_mul_macInfoDensity₂]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, toReal_macCommonJointPMF,
      macInfoDensity₂_def, p₀, p₁, p₂, hu, hW, hc1]; norm_num; ring
  have hI12 : condMutualInfoRVReal (fun z : Bool × Bool × Bool × Bool ↦ (z.2.1, z.2.2.1))
      (fun z ↦ z.2.2.2) (fun z ↦ z.1) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure = Real.log 2 := by
    rw [← sum_macCommonJointPMF_mul_macInfoDensity₁₂]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, toReal_macCommonJointPMF,
      macInfoDensity₁₂_def, p₀, p₁, p₂, hu, hW, hcV]; norm_num; ring
  have hI012 : (mutualInfoRV (fun z : Bool × Bool × Bool × Bool ↦ (z.2.1, z.2.2.1))
      (fun z ↦ z.2.2.2) (macCommonJointPMF p₀ p₁ p₂ W).toMeasure).toReal = Real.log 2 := by
    rw [← sum_macCommonJointPMF_mul_macInfoDensity₀₁₂]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, toReal_macCommonJointPMF,
      macInfoDensity₀₁₂_def, p₀, p₁, p₂, hu, hW, hout]; norm_num; ring
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  exact ⟨W, Real.log 2 / 4, Real.log 2 / 4, Real.log 2 / 4, by positivity, by positivity,
    by positivity, isAchievableMacCommonRateTriple_of_le p₀ p₁ p₂ W (by positivity)
    (by positivity) (by positivity) (by rw [hI1]; linarith) (by rw [hI2]; linarith)
    (by rw [hI12]; linarith) (by rw [hI012]; linarith)⟩

end SlepianWolf

end InformationTheory

end
