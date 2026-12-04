module

public import PaperLib.Optimization.InputConvexNetwork.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinatewise Nonnegative-Weight Penalties and Cone Barriers

Coordinatewise $\ell_1$ and $\ell_2$ negative-weight regularizers and partial subset penalties on
finite-dimensional parameter spaces:

1. **Full and partial negative-part penalties**:
   - `Optimization.negPartL1`, `Optimization.negPartL2Sq`, `Optimization.negPartL2`,
     `Optimization.nonnegPenaltyL1`, `Optimization.nonnegPenaltyL2`,
     `Optimization.partialNonnegPenaltyL1`, and `Optimization.partialNonnegPenaltyL2`.
2. **Nonnegativity, cone indicator characterizations, convexity, and barrier divergence**:
   - Exact nonnegative-orthant and subset-orthant characterizations (`negPartL1_eq_zero_iff`,
     `negPartL2Sq_eq_zero_iff`, `negPartL2_eq_zero_iff`, `nonnegPenaltyL1_eq_zero_iff`,
     `nonnegPenaltyL2_eq_zero_iff`, `partialNonnegPenaltyL1_eq_zero_iff`,
     `partialNonnegPenaltyL2_eq_zero_iff`).
   - Global convexity (`convexOn_relu_neg`, `convexOn_negPartL1`, `convexOn_nonnegPenaltyL1`,
     `convexOn_partialNonnegPenaltyL1`, `convexOn_negPartL2Sq`, `convexOn_negPartL2` via the
     Euclidean `PiLp 2` triangle inequality, `convexOn_nonnegPenaltyL2`,
     `convexOn_partialNonnegPenaltyL2`).
   - Exact barrier divergence as `γ → Filter.atTop` (`tendsto_nonnegPenaltyL1_atTop`,
     `tendsto_nonnegPenaltyL2_atTop`, `tendsto_partialNonnegPenaltyL1_atTop`,
     `tendsto_partialNonnegPenaltyL2_atTop`).

## Main declarations

- `Optimization.negPartL1`, `Optimization.negPartL1_def`, `Optimization.negPartL1_nonneg`,
  `Optimization.negPartL1_eq_zero_iff`, `Optimization.negPartL1_pos_of_lt`.
- `Optimization.negPartL2Sq`, `Optimization.negPartL2Sq_def`, `Optimization.negPartL2Sq_nonneg`,
  `Optimization.negPartL2Sq_eq_zero_iff`, `Optimization.negPartL2Sq_pos_of_lt`.
- `Optimization.negPartL2`, `Optimization.negPartL2_def`, `Optimization.negPartL2_nonneg`,
  `Optimization.negPartL2_sq`, `Optimization.negPartL2_eq_zero_iff`,
  `Optimization.negPartL2_pos_of_lt`.
- `Optimization.nonnegPenaltyL1`, `Optimization.nonnegPenaltyL1_def`,
  `Optimization.nonnegPenaltyL1_nonneg`, `Optimization.nonnegPenaltyL1_eq_zero_iff`,
  `Optimization.nonnegPenaltyL2`, `Optimization.nonnegPenaltyL2_def`,
  `Optimization.nonnegPenaltyL2_nonneg`, `Optimization.nonnegPenaltyL2_eq_zero_iff`.
- `Optimization.partialNonnegPenaltyL1`, `Optimization.partialNonnegPenaltyL1_def`,
  `Optimization.partialNonnegPenaltyL1_nonneg`, `Optimization.partialNonnegPenaltyL1_univ`,
  `Optimization.partialNonnegPenaltyL1_eq_zero_iff`, `Optimization.partialNonnegPenaltyL2`,
  `Optimization.partialNonnegPenaltyL2_def`, `Optimization.partialNonnegPenaltyL2_nonneg`,
  `Optimization.partialNonnegPenaltyL2_univ`, `Optimization.partialNonnegPenaltyL2_eq_zero_iff`.
- `Optimization.convexOn_relu_neg`, `Optimization.convexOn_negPartL1`,
  `Optimization.convexOn_nonnegPenaltyL1`, `Optimization.convexOn_partialNonnegPenaltyL1`,
  `Optimization.convexOn_negPartL2Sq`, `Optimization.convexOn_negPartL2`,
  `Optimization.convexOn_nonnegPenaltyL2`, `Optimization.convexOn_partialNonnegPenaltyL2`.
- `Optimization.tendsto_nonnegPenaltyL1_atTop`, `Optimization.tendsto_nonnegPenaltyL2_atTop`,
  `Optimization.tendsto_partialNonnegPenaltyL1_atTop`,
  `Optimization.tendsto_partialNonnegPenaltyL2_atTop`.
-/

@[expose] public section

namespace Optimization

section NonnegPenalties

private lemma sum_relu_neg_eq_zero_iff {ι : Type*} (S : Finset ι) (θ : ι → ℝ) :
    (∑ i ∈ S, Real.relu (-θ i)) = 0 ↔ ∀ i ∈ S, 0 ≤ θ i := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Real.relu_nonneg (-θ i)]
  refine forall₂_congr fun i _ ↦ ?_
  rw [Real.relu_def, max_eq_left_iff, neg_nonpos]

private lemma sum_relu_neg_sq_eq_zero_iff {ι : Type*} (S : Finset ι) (θ : ι → ℝ) :
    (∑ i ∈ S, (Real.relu (-θ i)) ^ 2) = 0 ↔ ∀ i ∈ S, 0 ≤ θ i := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (Real.relu (-θ i))]
  refine forall₂_congr fun i _ ↦ ?_
  rw [sq_eq_zero_iff, Real.relu_def, max_eq_left_iff, neg_nonpos]

private lemma relu_neg_pos_of_lt {t : ℝ} (ht : t < 0) : 0 < Real.relu (-t) := by
  rw [Real.relu_def]
  exact lt_max_iff.mpr (Or.inr (neg_pos.mpr ht))

/-- Coordinatewise $\ell_1$ negative-part penalty $\sum_i \max(0, -\theta_i)$. -/
def negPartL1 {ι : Type*} [Fintype ι] (θ : ι → ℝ) : ℝ :=
  ∑ i, Real.relu (-θ i)

/-- Definitional unfolding of `Optimization.negPartL1`. -/
theorem negPartL1_def {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    negPartL1 θ = ∑ i, Real.relu (-θ i) := rfl

/-- `negPartL1` is everywhere nonnegative. -/
theorem negPartL1_nonneg {ι : Type*} [Fintype ι] (θ : ι → ℝ) : 0 ≤ negPartL1 θ :=
  Finset.sum_nonneg fun i _ ↦ Real.relu_nonneg (-θ i)

/-- `negPartL1 θ = 0` iff every coordinate of `θ` is nonnegative. -/
@[simp, grind =]
theorem negPartL1_eq_zero_iff {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    negPartL1 θ = 0 ↔ ∀ i, 0 ≤ θ i := by
  simpa [negPartL1_def] using sum_relu_neg_eq_zero_iff Finset.univ θ

/-- If `∃ i, θ i < 0`, then `0 < negPartL1 θ`. -/
theorem negPartL1_pos_of_lt {ι : Type*} [Fintype ι] {θ : ι → ℝ} (h : ∃ i, θ i < 0) :
    0 < negPartL1 θ := by
  rcases h with ⟨i, hi⟩
  exact lt_of_lt_of_le (relu_neg_pos_of_lt hi)
    (Finset.single_le_sum (fun j _ ↦ Real.relu_nonneg (-θ j)) (Finset.mem_univ i))

/-- Coordinatewise squared negative-part penalty $\sum_i \max(0, -\theta_i)^2$. -/
def negPartL2Sq {ι : Type*} [Fintype ι] (θ : ι → ℝ) : ℝ :=
  ∑ i, (Real.relu (-θ i)) ^ 2

/-- Definitional unfolding of `Optimization.negPartL2Sq`. -/
theorem negPartL2Sq_def {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    negPartL2Sq θ = ∑ i, (Real.relu (-θ i)) ^ 2 := rfl

/-- `negPartL2Sq` is everywhere nonnegative. -/
theorem negPartL2Sq_nonneg {ι : Type*} [Fintype ι] (θ : ι → ℝ) : 0 ≤ negPartL2Sq θ :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (Real.relu (-θ i))

/-- `negPartL2Sq θ = 0` iff every coordinate of `θ` is nonnegative. -/
@[simp, grind =]
theorem negPartL2Sq_eq_zero_iff {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    negPartL2Sq θ = 0 ↔ ∀ i, 0 ≤ θ i := by
  simpa [negPartL2Sq_def] using sum_relu_neg_sq_eq_zero_iff Finset.univ θ

/-- If `∃ i, θ i < 0`, then `0 < negPartL2Sq θ`. -/
theorem negPartL2Sq_pos_of_lt {ι : Type*} [Fintype ι] {θ : ι → ℝ} (h : ∃ i, θ i < 0) :
    0 < negPartL2Sq θ := by
  rcases h with ⟨i, hi⟩
  exact lt_of_lt_of_le (sq_pos_of_pos (relu_neg_pos_of_lt hi))
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (Real.relu (-θ j))) (Finset.mem_univ i))

/-- Coordinatewise $\ell_2$ negative-part penalty
$\bigl(\sum_i \max(0, -\theta_i)^2\bigr)^{1/2}$. -/
noncomputable def negPartL2 {ι : Type*} [Fintype ι] (θ : ι → ℝ) : ℝ :=
  Real.sqrt (negPartL2Sq θ)

/-- Definitional unfolding of `Optimization.negPartL2`. -/
theorem negPartL2_def {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    negPartL2 θ = Real.sqrt (negPartL2Sq θ) := rfl

/-- `negPartL2` is everywhere nonnegative. -/
theorem negPartL2_nonneg {ι : Type*} [Fintype ι] (θ : ι → ℝ) : 0 ≤ negPartL2 θ :=
  Real.sqrt_nonneg (negPartL2Sq θ)

/-- Squaring `negPartL2 θ` recovers `negPartL2Sq θ`. -/
theorem negPartL2_sq {ι : Type*} [Fintype ι] (θ : ι → ℝ) : negPartL2 θ ^ 2 = negPartL2Sq θ :=
  Real.sq_sqrt (negPartL2Sq_nonneg θ)

/-- `negPartL2 θ = 0` iff every coordinate of `θ` is nonnegative. -/
@[simp, grind =]
theorem negPartL2_eq_zero_iff {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    negPartL2 θ = 0 ↔ ∀ i, 0 ≤ θ i := by
  rw [negPartL2_def, Real.sqrt_eq_zero (negPartL2Sq_nonneg θ), negPartL2Sq_eq_zero_iff]

/-- If `∃ i, θ i < 0`, then `0 < negPartL2 θ`. -/
theorem negPartL2_pos_of_lt {ι : Type*} [Fintype ι] {θ : ι → ℝ} (h : ∃ i, θ i < 0) :
    0 < negPartL2 θ :=
  Real.sqrt_pos.mpr (negPartL2Sq_pos_of_lt h)

/-- Scaled $\ell_1$ nonnegative-weight penalty $\gamma \sum_i \max(0, -\theta_i)$. -/
def nonnegPenaltyL1 {ι : Type*} [Fintype ι] (γ : ℝ) (θ : ι → ℝ) : ℝ :=
  γ * negPartL1 θ

/-- Definitional unfolding of `Optimization.nonnegPenaltyL1`. -/
theorem nonnegPenaltyL1_def {ι : Type*} [Fintype ι] (γ : ℝ) (θ : ι → ℝ) :
    nonnegPenaltyL1 γ θ = γ * negPartL1 θ := rfl

/-- `nonnegPenaltyL1 γ θ` is nonnegative whenever `0 ≤ γ`. -/
theorem nonnegPenaltyL1_nonneg {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 ≤ γ) (θ : ι → ℝ) :
    0 ≤ nonnegPenaltyL1 γ θ :=
  mul_nonneg hγ (negPartL1_nonneg θ)

/-- For `γ > 0`, `nonnegPenaltyL1 γ θ = 0` iff every coordinate of `θ` is nonnegative. -/
@[simp, grind =]
theorem nonnegPenaltyL1_eq_zero_iff {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ) (θ : ι → ℝ) :
    nonnegPenaltyL1 γ θ = 0 ↔ ∀ i, 0 ≤ θ i := by
  rw [nonnegPenaltyL1_def, mul_eq_zero, or_iff_right hγ.ne', negPartL1_eq_zero_iff]

/-- Scaled $\ell_2$ nonnegative-weight penalty
$\gamma \bigl(\sum_i \max(0, -\theta_i)^2\bigr)^{1/2}$. -/
noncomputable def nonnegPenaltyL2 {ι : Type*} [Fintype ι] (γ : ℝ) (θ : ι → ℝ) : ℝ :=
  γ * negPartL2 θ

/-- Definitional unfolding of `Optimization.nonnegPenaltyL2`. -/
theorem nonnegPenaltyL2_def {ι : Type*} [Fintype ι] (γ : ℝ) (θ : ι → ℝ) :
    nonnegPenaltyL2 γ θ = γ * negPartL2 θ := rfl

/-- `nonnegPenaltyL2 γ θ` is nonnegative whenever `0 ≤ γ`. -/
theorem nonnegPenaltyL2_nonneg {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 ≤ γ) (θ : ι → ℝ) :
    0 ≤ nonnegPenaltyL2 γ θ :=
  mul_nonneg hγ (negPartL2_nonneg θ)

/-- For `γ > 0`, `nonnegPenaltyL2 γ θ = 0` iff every coordinate of `θ` is nonnegative. -/
@[simp, grind =]
theorem nonnegPenaltyL2_eq_zero_iff {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ) (θ : ι → ℝ) :
    nonnegPenaltyL2 γ θ = 0 ↔ ∀ i, 0 ≤ θ i := by
  rw [nonnegPenaltyL2_def, mul_eq_zero, or_iff_right hγ.ne', negPartL2_eq_zero_iff]

/-- Partial $\ell_1$ nonnegative-weight penalty restricted to `S : Finset ι`:
$\gamma \sum_{i \in S} \max(0, -\theta_i)$. -/
def partialNonnegPenaltyL1 {ι : Type*} (γ : ℝ) (S : Finset ι) (θ : ι → ℝ) : ℝ :=
  γ * ∑ i ∈ S, Real.relu (-θ i)

/-- Definitional unfolding of `Optimization.partialNonnegPenaltyL1`. -/
theorem partialNonnegPenaltyL1_def {ι : Type*} (γ : ℝ) (S : Finset ι) (θ : ι → ℝ) :
    partialNonnegPenaltyL1 γ S θ = γ * ∑ i ∈ S, Real.relu (-θ i) := rfl

/-- `partialNonnegPenaltyL1 γ S θ` is nonnegative whenever `0 ≤ γ`. -/
theorem partialNonnegPenaltyL1_nonneg {ι : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (S : Finset ι)
    (θ : ι → ℝ) : 0 ≤ partialNonnegPenaltyL1 γ S θ :=
  mul_nonneg hγ (Finset.sum_nonneg fun i _ ↦ Real.relu_nonneg (-θ i))

/-- On `Finset.univ`, `partialNonnegPenaltyL1` reduces to `nonnegPenaltyL1`. -/
@[simp]
theorem partialNonnegPenaltyL1_univ {ι : Type*} [Fintype ι] (γ : ℝ) (θ : ι → ℝ) :
    partialNonnegPenaltyL1 γ Finset.univ θ = nonnegPenaltyL1 γ θ := rfl

/-- For `γ > 0`, `partialNonnegPenaltyL1 γ S θ = 0` iff every coordinate in `S` is nonnegative. -/
@[simp, grind =]
theorem partialNonnegPenaltyL1_eq_zero_iff {ι : Type*} {γ : ℝ} (hγ : 0 < γ) (S : Finset ι)
    (θ : ι → ℝ) : partialNonnegPenaltyL1 γ S θ = 0 ↔ ∀ i ∈ S, 0 ≤ θ i := by
  rw [partialNonnegPenaltyL1_def, mul_eq_zero, or_iff_right hγ.ne', sum_relu_neg_eq_zero_iff]

/-- Partial $\ell_2$ nonnegative-weight penalty restricted to `S : Finset ι`:
$\gamma \bigl(\sum_{i \in S} \max(0, -\theta_i)^2\bigr)^{1/2}$. -/
noncomputable def partialNonnegPenaltyL2 {ι : Type*} (γ : ℝ) (S : Finset ι) (θ : ι → ℝ) : ℝ :=
  γ * Real.sqrt (∑ i ∈ S, (Real.relu (-θ i)) ^ 2)

/-- Definitional unfolding of `Optimization.partialNonnegPenaltyL2`. -/
theorem partialNonnegPenaltyL2_def {ι : Type*} (γ : ℝ) (S : Finset ι) (θ : ι → ℝ) :
    partialNonnegPenaltyL2 γ S θ = γ * Real.sqrt (∑ i ∈ S, (Real.relu (-θ i)) ^ 2) := rfl

/-- `partialNonnegPenaltyL2 γ S θ` is nonnegative whenever `0 ≤ γ`. -/
theorem partialNonnegPenaltyL2_nonneg {ι : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (S : Finset ι)
    (θ : ι → ℝ) : 0 ≤ partialNonnegPenaltyL2 γ S θ :=
  mul_nonneg hγ (Real.sqrt_nonneg _)

/-- On `Finset.univ`, `partialNonnegPenaltyL2` reduces to `nonnegPenaltyL2`. -/
@[simp]
theorem partialNonnegPenaltyL2_univ {ι : Type*} [Fintype ι] (γ : ℝ) (θ : ι → ℝ) :
    partialNonnegPenaltyL2 γ Finset.univ θ = nonnegPenaltyL2 γ θ := rfl

/-- For `γ > 0`, `partialNonnegPenaltyL2 γ S θ = 0` iff every coordinate in `S` is nonnegative. -/
@[simp, grind =]
theorem partialNonnegPenaltyL2_eq_zero_iff {ι : Type*} {γ : ℝ} (hγ : 0 < γ) (S : Finset ι)
    (θ : ι → ℝ) : partialNonnegPenaltyL2 γ S θ = 0 ↔ ∀ i ∈ S, 0 ≤ θ i := by
  have hnonneg : 0 ≤ ∑ i ∈ S, (Real.relu (-θ i)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (Real.relu (-θ i))
  rw [partialNonnegPenaltyL2_def, mul_eq_zero, or_iff_right hγ.ne',
    Real.sqrt_eq_zero hnonneg, sum_relu_neg_sq_eq_zero_iff]

/-! #### Convexity and Barrier Divergence -/

/-- The scalar negative-part function `t ↦ Real.relu (-t)` is globally convex on `ℝ`. -/
theorem convexOn_relu_neg : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.relu (-t)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := convexOn_relu.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  have heq : -(a • x + b • y) = a • (-x) + b • (-y) := by
    simp only [smul_eq_mul]; ring
  dsimp only
  rw [heq]
  exact h

private lemma convexOn_coord_relu_neg {ι : Type*} (i : ι) :
    ConvexOn ℝ Set.univ (fun θ : ι → ℝ ↦ Real.relu (-θ i)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := convexOn_relu_neg.2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h

private lemma convexOn_finset_sum {E α : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : Finset α) (f : α → E → ℝ) (hf : ∀ a ∈ S, ConvexOn ℝ Set.univ (f a)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ a ∈ S, f a x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using convexOn_const (0 : ℝ) convex_univ
  | insert a s ha ih =>
    have hadd : ConvexOn ℝ Set.univ (f a + fun x ↦ ∑ b ∈ s, f b x) :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    refine ⟨convex_univ, fun x hx y hy u v hu hv huv ↦ ?_⟩
    simpa only [Finset.sum_insert ha, Pi.add_apply] using hadd.2 hx hy hu hv huv

/-- `negPartL1` is globally convex on `ι → ℝ`. -/
theorem convexOn_negPartL1 {ι : Type*} [Fintype ι] :
    ConvexOn ℝ Set.univ (negPartL1 (ι := ι)) :=
  convexOn_finset_sum Finset.univ (fun i (θ : ι → ℝ) ↦ Real.relu (-θ i))
    fun i _ ↦ convexOn_coord_relu_neg (ι := ι) i

/-- `nonnegPenaltyL1 γ` is globally convex on `ι → ℝ` for every `0 ≤ γ`. -/
theorem convexOn_nonnegPenaltyL1 {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 ≤ γ) :
    ConvexOn ℝ Set.univ (nonnegPenaltyL1 (ι := ι) γ) := by
  have h : ConvexOn ℝ Set.univ (fun θ : ι → ℝ ↦ γ * negPartL1 θ) := by
    simpa [smul_eq_mul] using (convexOn_negPartL1 (ι := ι)).smul hγ
  exact h

/-- `partialNonnegPenaltyL1 γ S` is globally convex on `ι → ℝ` for every `0 ≤ γ`. -/
theorem convexOn_partialNonnegPenaltyL1 {ι : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (S : Finset ι) :
    ConvexOn ℝ Set.univ (partialNonnegPenaltyL1 (ι := ι) γ S) := by
  have hsum : ConvexOn ℝ Set.univ (fun θ : ι → ℝ ↦ ∑ i ∈ S, Real.relu (-θ i)) :=
    convexOn_finset_sum S (fun i (θ : ι → ℝ) ↦ Real.relu (-θ i))
      fun i _ ↦ convexOn_coord_relu_neg (ι := ι) i
  have h : ConvexOn ℝ Set.univ (fun θ : ι → ℝ ↦ γ * ∑ i ∈ S, Real.relu (-θ i)) := by
    simpa [smul_eq_mul] using hsum.smul hγ
  exact h

private lemma convexOn_coord_relu_neg_sq {ι : Type*} (i : ι) :
    ConvexOn ℝ Set.univ (fun θ : ι → ℝ ↦ (Real.relu (-θ i)) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hconv := (convexOn_coord_relu_neg (ι := ι) i).2
    (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  have hu0 : 0 ≤ Real.relu (-(a • x + b • y) i) := Real.relu_nonneg _
  have h1 : Real.relu (-(a • x + b • y) i) ^ 2 ≤
      (a * Real.relu (-x i) + b * Real.relu (-y i)) ^ 2 := by nlinarith
  have h2 : (a * Real.relu (-x i) + b * Real.relu (-y i)) ^ 2 ≤
      a * Real.relu (-x i) ^ 2 + b * Real.relu (-y i) ^ 2 := by
    nlinarith [sq_nonneg (Real.relu (-x i) - Real.relu (-y i)), mul_nonneg ha hb]
  linarith

/-- `negPartL2Sq` is globally convex on `ι → ℝ`. -/
theorem convexOn_negPartL2Sq {ι : Type*} [Fintype ι] :
    ConvexOn ℝ Set.univ (negPartL2Sq (ι := ι)) :=
  convexOn_finset_sum Finset.univ (fun i (θ : ι → ℝ) ↦ (Real.relu (-θ i)) ^ 2)
    fun i _ ↦ convexOn_coord_relu_neg_sq (ι := ι) i

/-- `negPartL2` is globally convex on `ι → ℝ`, proved via the triangle inequality in
`PiLp 2 (fun _ : ι ↦ ℝ)`. -/
theorem convexOn_negPartL2 {ι : Type*} [Fintype ι] :
    ConvexOn ℝ Set.univ (negPartL2 (ι := ι)) := by
  let r : (ι → ℝ) → PiLp 2 (fun _ : ι ↦ ℝ) :=
    fun θ ↦ WithLp.toLp 2 (fun i ↦ Real.relu (-θ i))
  have hr_norm : ∀ θ : ι → ℝ, ‖r θ‖ = negPartL2 θ := fun θ ↦ by
    rw [PiLp.norm_eq_of_L2 (r θ), negPartL2_def, negPartL2Sq_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [r, Real.norm_eq_abs, sq_abs]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [← hr_norm (a • x + b • y), ← hr_norm x, ← hr_norm y]
  have hmono : ‖r (a • x + b • y)‖ ≤ ‖a • r x + b • r y‖ := by
    rw [PiLp.norm_eq_of_L2 (r (a • x + b • y)), PiLp.norm_eq_of_L2 (a • r x + b • r y)]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hcoord : Real.relu (-(a • x + b • y) i) ≤ a * Real.relu (-x i) + b * Real.relu (-y i) := by
      simpa [smul_eq_mul] using
        (convexOn_coord_relu_neg (ι := ι) i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have h0 : 0 ≤ Real.relu (-(a • x + b • y) i) := Real.relu_nonneg _
    have hrhs : (a • r x + b • r y) i = a * Real.relu (-x i) + b * Real.relu (-y i) := by
      simp [r, smul_eq_mul]
    have hrc : r (a • x + b • y) i = Real.relu (-(a • x + b • y) i) := rfl
    rw [hrc, hrhs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith
  have htri : ‖a • r x + b • r y‖ ≤ a * ‖r x‖ + b * ‖r y‖ := by
    refine (norm_add_le (a • r x) (b • r y)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  exact hmono.trans htri

/-- `nonnegPenaltyL2 γ` is globally convex on `ι → ℝ` for every `0 ≤ γ`. -/
theorem convexOn_nonnegPenaltyL2 {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 ≤ γ) :
    ConvexOn ℝ Set.univ (nonnegPenaltyL2 (ι := ι) γ) := by
  have h : ConvexOn ℝ Set.univ (fun θ : ι → ℝ ↦ γ * negPartL2 θ) := by
    simpa [smul_eq_mul] using (convexOn_negPartL2 (ι := ι)).smul hγ
  exact h

/-- `partialNonnegPenaltyL2 γ S` is globally convex on `ι → ℝ` for every `0 ≤ γ`. -/
theorem convexOn_partialNonnegPenaltyL2 {ι : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (S : Finset ι) :
    ConvexOn ℝ Set.univ (partialNonnegPenaltyL2 (ι := ι) γ S) := by
  have heq : partialNonnegPenaltyL2 γ S =
      fun θ : ι → ℝ ↦ nonnegPenaltyL2 γ (fun i : S ↦ θ i.1) := by
    ext θ
    rw [partialNonnegPenaltyL2_def, nonnegPenaltyL2_def, negPartL2_def, negPartL2Sq_def,
      Finset.sum_coe_sort S (fun i ↦ (Real.relu (-θ i)) ^ 2)]
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  exact (convexOn_nonnegPenaltyL2 (ι := S) hγ).2
    (Set.mem_univ (fun i : S ↦ x i.1)) (Set.mem_univ (fun i : S ↦ y i.1)) ha hb hab

/-- Barrier limit for `nonnegPenaltyL1`: if `∃ i, θ i < 0`, `nonnegPenaltyL1 γ θ → +∞`. -/
theorem tendsto_nonnegPenaltyL1_atTop {ι : Type*} [Fintype ι] {θ : ι → ℝ}
    (h : ∃ i, θ i < 0) :
    Filter.Tendsto (fun γ : ℝ ↦ nonnegPenaltyL1 γ θ) Filter.atTop Filter.atTop := by
  simpa [nonnegPenaltyL1_def] using
    Filter.Tendsto.atTop_mul_const (negPartL1_pos_of_lt h) Filter.tendsto_id

/-- Barrier limit for `nonnegPenaltyL2`: if `∃ i, θ i < 0`, `nonnegPenaltyL2 γ θ → +∞`. -/
theorem tendsto_nonnegPenaltyL2_atTop {ι : Type*} [Fintype ι] {θ : ι → ℝ}
    (h : ∃ i, θ i < 0) :
    Filter.Tendsto (fun γ : ℝ ↦ nonnegPenaltyL2 γ θ) Filter.atTop Filter.atTop := by
  simpa [nonnegPenaltyL2_def] using
    Filter.Tendsto.atTop_mul_const (negPartL2_pos_of_lt h) Filter.tendsto_id

/-- Barrier limit for `partialNonnegPenaltyL1`: if `∃ i ∈ S, θ i < 0`,
`partialNonnegPenaltyL1 γ S θ → +∞`. -/
theorem tendsto_partialNonnegPenaltyL1_atTop {ι : Type*} {S : Finset ι} {θ : ι → ℝ}
    (h : ∃ i ∈ S, θ i < 0) :
    Filter.Tendsto (fun γ : ℝ ↦ partialNonnegPenaltyL1 γ S θ) Filter.atTop Filter.atTop := by
  rcases h with ⟨i, hiS, hi⟩
  have hpos : 0 < ∑ j ∈ S, Real.relu (-θ j) :=
    lt_of_lt_of_le (relu_neg_pos_of_lt hi)
      (Finset.single_le_sum (fun j _ ↦ Real.relu_nonneg (-θ j)) hiS)
  simpa [partialNonnegPenaltyL1_def] using Filter.Tendsto.atTop_mul_const hpos Filter.tendsto_id

/-- Barrier limit for `partialNonnegPenaltyL2`: if `∃ i ∈ S, θ i < 0`,
`partialNonnegPenaltyL2 γ S θ → +∞`. -/
theorem tendsto_partialNonnegPenaltyL2_atTop {ι : Type*} {S : Finset ι} {θ : ι → ℝ}
    (h : ∃ i ∈ S, θ i < 0) :
    Filter.Tendsto (fun γ : ℝ ↦ partialNonnegPenaltyL2 γ S θ) Filter.atTop Filter.atTop := by
  rcases h with ⟨i, hiS, hi⟩
  have hpos : 0 < Real.sqrt (∑ j ∈ S, (Real.relu (-θ j)) ^ 2) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos (relu_neg_pos_of_lt hi))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (Real.relu (-θ j))) hiS))
  simpa [partialNonnegPenaltyL2_def] using Filter.Tendsto.atTop_mul_const hpos Filter.tendsto_id

end NonnegPenalties

end Optimization
