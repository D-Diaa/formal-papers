module

public import PaperLib.Optimization.Combinatorial.VariableNeighborhoodSearch
public import PaperLib.Optimization.DiscreteAllocation.PartitionAssignment

/-!
# Pairwise 1:1 Swap Neighborhoods, Rank-2 Updates, and Descent Convergence

Reusable local-search infrastructure for capacitated partition assignments over finite item sets
`O`, target sets `J`, and attribute sets `I`:

1. **Pairwise `1:1` swap (`swapAssign`)**: transposition precomposition `σ ∘ Equiv.swap o₁ o₂` with
   involution, commutativity, self-cancellation, same-target fixpoint, and pointwise evaluation.
2. **Capacity preservation, eligibility, and rank-2 update**: target fiber-cardinality invariance
   (`card_filter_swapAssign_eq`), feasibility equivalence (`isAssignFeasible_swapAssign_iff`),
   two-site update of `assignInducedQty`, two-column `L¹` cancellation
   (`sum_abs_sub_assignInducedQty_swapAssign`), and global `L¹` lower bound.
3. **Swap local optimality and descent (`IsSwapLocalMinimum`, `swapStepFrom`, `swapStep`,
   `swapDescentLoop`)**: `IsMinOn`/`IsLocalMinimum` bridges, feasibility preservation, monotone
   descent, finite-chain termination, convergence in at most `(f '' {σ | Feas σ}).ncard` steps
   (`exists_swapDescentLoop_converged_of_finite`), and dual-bound / `L¹` sandwiches.
4. **Non-vacuity and separation witnesses on `Fin 4`**: explicit `Fin 4 × Fin 2` capacitated `L¹`
   instance with a strict swap local minimum of objective `8` separated from the global minimum
   of objective `0`, plus `swapDescentLoop` convergence on an improving instance.

## Main declarations

- `Optimization.swapAssign`, `Optimization.swapAssign_def`, `Optimization.swapAssign_apply`,
  `Optimization.swapAssign_self`, `Optimization.swapAssign_comm`,
  `Optimization.swapAssign_swapAssign`, `Optimization.swapAssign_involutive`,
  `Optimization.swapAssign_apply_left`, `Optimization.swapAssign_apply_right`,
  `Optimization.swapAssign_apply_of_ne`, `Optimization.swapAssign_eq_self_of_eq`.
- `Optimization.card_filter_swapAssign_eq`, `Optimization.isAssignFeasible_swapAssign_iff`,
  `Optimization.assignInducedQty_swapAssign_apply_eq`,
  `Optimization.assignInducedQty_swapAssign_apply`,
  `Optimization.sum_abs_sub_assignInducedQty_swapAssign`,
  `Optimization.sum_abs_rowSum_sub_le_sum_abs_sub_assignInducedQty`.
- `Optimization.IsSwapLocalMinimum`, `Optimization.isSwapLocalMinimum_def`,
  `Optimization.isSwapLocalMinimum_iff`, `Optimization.isSwapLocalMinimum_of_isMinOn`,
  `Optimization.swapStepFrom`, `Optimization.swapStep`, `Optimization.swapDescentLoop`,
  `Optimization.swapDescentLoop_converges_of_ncard_le`,
  `Optimization.exists_swapDescentLoop_converged_of_finite`,
  `Optimization.swapDescentLoop_sandwich`, `Optimization.exists_swapDescentLoop_l1_sandwich`.
- `Optimization.isSwapLocalMinimum_swapWitnessLocal`,
  `Optimization.exists_strictSwapLocalMinimum_lt_global`,
  `Optimization.swapDescentLoop_swapWitnessInit_converges`,
  `Optimization.swapDescentLoop_swapWitnessInit_trapped`.
-/

@[expose] public section

namespace Optimization

open PaperLib.Optimization

/-! ### Pairwise 1:1 swap assignments -/

section SwapAssign

variable {O J : Type*}

/-- Pairwise `1:1` swap of `σ : O → J` at `o₁, o₂ : O`, defined as `σ ∘ Equiv.swap o₁ o₂`. -/
def swapAssign [DecidableEq O] (σ : O → J) (o₁ o₂ : O) : O → J := σ ∘ Equiv.swap o₁ o₂

/-- Definitional formula for `swapAssign`. -/
theorem swapAssign_def [DecidableEq O] (σ : O → J) (o₁ o₂ : O) :
    swapAssign σ o₁ o₂ = σ ∘ Equiv.swap o₁ o₂ := rfl

@[simp, grind =]
lemma swapAssign_apply [DecidableEq O] (σ : O → J) (o₁ o₂ o : O) :
    swapAssign σ o₁ o₂ o = σ (Equiv.swap o₁ o₂ o) := rfl

@[simp]
lemma swapAssign_self [DecidableEq O] (σ : O → J) (o : O) : swapAssign σ o o = σ := by
  ext x; simp

/-- Swapping `o₁` and `o₂` is symmetric in `(o₁, o₂)`. -/
theorem swapAssign_comm [DecidableEq O] (σ : O → J) (o₁ o₂ : O) :
    swapAssign σ o₁ o₂ = swapAssign σ o₂ o₁ := by
  rw [swapAssign_def, swapAssign_def, Equiv.swap_comm]

@[simp]
lemma swapAssign_swapAssign [DecidableEq O] (σ : O → J) (o₁ o₂ : O) :
    swapAssign (swapAssign σ o₁ o₂) o₁ o₂ = σ := by
  ext o; simp

/-- Applying `swapAssign · o₁ o₂` twice returns the original assignment. -/
theorem swapAssign_involutive [DecidableEq O] (o₁ o₂ : O) :
    Function.Involutive (fun σ : O → J ↦ swapAssign σ o₁ o₂) :=
  fun σ ↦ swapAssign_swapAssign σ o₁ o₂

lemma swapAssign_apply_left [DecidableEq O] (σ : O → J) (o₁ o₂ : O) :
    swapAssign σ o₁ o₂ o₁ = σ o₂ := by simp

lemma swapAssign_apply_right [DecidableEq O] (σ : O → J) (o₁ o₂ : O) :
    swapAssign σ o₁ o₂ o₂ = σ o₁ := by simp

lemma swapAssign_apply_of_ne [DecidableEq O] (σ : O → J) {o₁ o₂ o : O}
    (h₁ : o ≠ o₁) (h₂ : o ≠ o₂) : swapAssign σ o₁ o₂ o = σ o := by
  simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- Swapping two items assigned to the same target leaves `σ` unchanged. -/
theorem swapAssign_eq_self_of_eq [DecidableEq O] {σ : O → J} {o₁ o₂ : O}
    (h : σ o₁ = σ o₂) : swapAssign σ o₁ o₂ = σ := by
  ext o
  by_cases h₁ : o = o₁
  · subst h₁; simp [h]
  · by_cases h₂ : o = o₂
    · subst h₂; simp [h]
    · exact swapAssign_apply_of_ne σ h₁ h₂

end SwapAssign

/-! ### Capacity preservation, eligibility criterion, and two-site update -/

section SwapProperties

variable {O J I : Type*}

/-- Swapping any two items preserves every target fiber cardinality. -/
theorem card_filter_swapAssign_eq [Fintype O] [DecidableEq O] [DecidableEq J]
    (σ : O → J) (o₁ o₂ : O) (j : J) :
    (Finset.univ.filter fun o ↦ swapAssign σ o₁ o₂ o = j).card =
      (Finset.univ.filter fun o ↦ σ o = j).card := by
  refine Finset.card_bij (fun o _ ↦ Equiv.swap o₁ o₂ o)
    (fun o ho ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ho).2⟩)
    (fun _ _ _ _ h ↦ (Equiv.swap o₁ o₂).injective h)
    (fun o ho ↦ ⟨Equiv.swap o₁ o₂ o,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp ho).2⟩,
      by simp⟩)

/-- Starting from a feasible assignment `σ`, `swapAssign σ o₁ o₂` preserves feasibility if and
only if `o₁` is eligible for `σ o₂` and `o₂` is eligible for `σ o₁`. -/
theorem isAssignFeasible_swapAssign_iff [Fintype O] [DecidableEq O] [DecidableEq J]
    {elig : O → J → Prop} {cap : J → ℕ} {free : J → Prop} {σ : O → J}
    (hσ : IsAssignFeasible elig cap free σ) (o₁ o₂ : O) :
    IsAssignFeasible elig cap free (swapAssign σ o₁ o₂) ↔
      elig o₁ (σ o₂) ∧ elig o₂ (σ o₁) := by
  rw [isAssignFeasible_iff] at hσ ⊢
  rcases hσ with ⟨helig, hcap⟩
  refine ⟨fun ⟨helig', _⟩ ↦ ⟨swapAssign_apply_left σ o₁ o₂ ▸ helig' o₁,
    swapAssign_apply_right σ o₁ o₂ ▸ helig' o₂⟩, fun ⟨h12, h21⟩ ↦ ⟨fun o ↦ ?_, fun j hj ↦ ?_⟩⟩
  · by_cases ho₁ : o = o₁
    · subst ho₁; simpa [swapAssign_apply_left] using h12
    · by_cases ho₂ : o = o₂
      · subst ho₂; simpa [swapAssign_apply_right] using h21
      · rw [swapAssign_apply_of_ne σ ho₁ ho₂]; exact helig o
  · rw [card_filter_swapAssign_eq σ o₁ o₂ j]; exact hcap j hj

/-- General two-site update identity for `assignInducedQty` under any swap `o₁ ↔ o₂`. -/
theorem assignInducedQty_swapAssign_apply_eq [Fintype O] [DecidableEq O] [DecidableEq J]
    (w : O → I → ℝ) (σ : O → J) (o₁ o₂ : O) (i : I) (j : J) :
    assignInducedQty w (swapAssign σ o₁ o₂) i j =
      assignInducedQty w σ i j + (w o₂ i - w o₁ i) *
        ((if j = σ o₁ then (1 : ℝ) else 0) - (if j = σ o₂ then 1 else 0)) := by
  by_cases hsame : σ o₁ = σ o₂
  · rw [swapAssign_eq_self_of_eq hsame, hsame, sub_self, mul_zero, add_zero]
  · have ho_ne : o₁ ≠ o₂ := fun heq ↦ hsame (congrArg σ heq)
    let g : O → ℝ := fun o ↦
      (if swapAssign σ o₁ o₂ o = j then w o i else 0) - (if σ o = j then w o i else 0)
    have hdiff :
        assignInducedQty w (swapAssign σ o₁ o₂) i j - assignInducedQty w σ i j = ∑ o : O, g o := by
      simp only [assignInducedQty_apply, Finset.sum_filter, ← Finset.sum_sub_distrib, g]
    have hsum_eq : ∑ o : O, g o = g o₁ + g o₂ := by
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ o₁),
        ← Finset.add_sum_erase (Finset.univ.erase o₁) g
          (Finset.mem_erase.mpr ⟨ho_ne.symm, Finset.mem_univ o₂⟩)]
      have hzero : ∑ o ∈ (Finset.univ.erase o₁).erase o₂, g o = 0 :=
        Finset.sum_eq_zero fun o ho ↦ by
          dsimp only [g]
          rw [swapAssign_apply_of_ne σ (Finset.mem_erase.mp (Finset.mem_erase.mp ho).2).1
            (Finset.mem_erase.mp ho).1, sub_self]
      rw [hzero, add_zero]
    have hg12 : g o₁ + g o₂ = (w o₂ i - w o₁ i) *
        ((if j = σ o₁ then (1 : ℝ) else 0) - (if j = σ o₂ then 1 else 0)) := by
      dsimp only [g]; rw [swapAssign_apply_left, swapAssign_apply_right]
      by_cases hj1 : j = σ o₁
      · subst hj1; simp [hsame, Ne.symm hsame]; ring
      · by_cases hj2 : j = σ o₂
        · subst hj2; simp [hsame, Ne.symm hsame]; ring
        · simp [hj1, hj2, Ne.symm hj1, Ne.symm hj2]
    rw [hsum_eq, hg12] at hdiff; exact eq_add_of_sub_eq' hdiff

/-- Exact two-site update of `assignInducedQty` when `σ o₁ ≠ σ o₂`. -/
theorem assignInducedQty_swapAssign_apply [Fintype O] [DecidableEq O] [DecidableEq J]
    (w : O → I → ℝ) (σ : O → J) {o₁ o₂ : O} (hne : σ o₁ ≠ σ o₂) (i : I) (j : J) :
    assignInducedQty w (swapAssign σ o₁ o₂) i j = assignInducedQty w σ i j +
      (if j = σ o₁ then w o₂ i - w o₁ i else if j = σ o₂ then w o₁ i - w o₂ i else 0) := by
  rw [assignInducedQty_swapAssign_apply_eq]
  by_cases hj1 : j = σ o₁
  · subst hj1; simp [hne]
  · by_cases hj2 : j = σ o₂
    · subst hj2; simp [hne.symm]
    · simp [hj1, hj2]

lemma assignInducedQty_swapAssign_apply_left [Fintype O] [DecidableEq O] [DecidableEq J]
    (w : O → I → ℝ) (σ : O → J) {o₁ o₂ : O} (hne : σ o₁ ≠ σ o₂) (i : I) :
    assignInducedQty w (swapAssign σ o₁ o₂) i (σ o₁) =
      assignInducedQty w σ i (σ o₁) + (w o₂ i - w o₁ i) := by
  rw [assignInducedQty_swapAssign_apply w σ hne]; simp

lemma assignInducedQty_swapAssign_apply_right [Fintype O] [DecidableEq O] [DecidableEq J]
    (w : O → I → ℝ) (σ : O → J) {o₁ o₂ : O} (hne : σ o₁ ≠ σ o₂) (i : I) :
    assignInducedQty w (swapAssign σ o₁ o₂) i (σ o₂) =
      assignInducedQty w σ i (σ o₂) + (w o₁ i - w o₂ i) := by
  rw [assignInducedQty_swapAssign_apply w σ hne]; simp [hne.symm]

lemma assignInducedQty_swapAssign_apply_of_ne [Fintype O] [DecidableEq O] [DecidableEq J]
    (w : O → I → ℝ) (σ : O → J) {o₁ o₂ : O} (i : I) {j : J}
    (hj₁ : j ≠ σ o₁) (hj₂ : j ≠ σ o₂) :
    assignInducedQty w (swapAssign σ o₁ o₂) i j = assignInducedQty w σ i j := by
  rw [assignInducedQty_swapAssign_apply_eq]; simp [hj₁, hj₂]

/-- Exact `L¹` site-discrepancy change under a cross-site swap (`σ o₁ ≠ σ o₂`): all columns
outside `{σ o₁, σ o₂}` cancel identically. -/
theorem sum_abs_sub_assignInducedQty_swapAssign [Fintype O] [Fintype I] [Fintype J]
    [DecidableEq O] [DecidableEq J] (w : O → I → ℝ) (σ : O → J) (B : Matrix I J ℝ)
    {o₁ o₂ : O} (hne : σ o₁ ≠ σ o₂) :
    (∑ i : I, ∑ j : J, |assignInducedQty w (swapAssign σ o₁ o₂) i j - B i j|) -
        (∑ i : I, ∑ j : J, |assignInducedQty w σ i j - B i j|) =
      ∑ i : I,
        (|assignInducedQty w σ i (σ o₁) + (w o₂ i - w o₁ i) - B i (σ o₁)| -
          |assignInducedQty w σ i (σ o₁) - B i (σ o₁)| +
          (|assignInducedQty w σ i (σ o₂) + (w o₁ i - w o₂ i) - B i (σ o₂)| -
            |assignInducedQty w σ i (σ o₂) - B i (σ o₂)|)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  let d : J → ℝ := fun j ↦
    |assignInducedQty w (swapAssign σ o₁ o₂) i j - B i j| - |assignInducedQty w σ i j - B i j|
  change ∑ j : J, d j = _
  rw [← Finset.add_sum_erase Finset.univ d (Finset.mem_univ (σ o₁)),
    ← Finset.add_sum_erase (Finset.univ.erase (σ o₁)) d
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (σ o₂)⟩)]
  have hzero : ∑ j ∈ (Finset.univ.erase (σ o₁)).erase (σ o₂), d j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      dsimp only [d]
      rw [assignInducedQty_swapAssign_apply_of_ne w σ i
        (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1, sub_self]
  rw [hzero, add_zero]
  dsimp only [d]
  rw [assignInducedQty_swapAssign_apply_left w σ hne i,
    assignInducedQty_swapAssign_apply_right w σ hne i]

/-- Global `L¹` lower bound for `assignInducedQty`: the row-sum `L¹` discrepancy against
`∑ o, w o i` is at most the site-level `L¹` discrepancy for every assignment `σ`. -/
theorem sum_abs_rowSum_sub_le_sum_abs_sub_assignInducedQty
    [Fintype O] [Fintype I] [Fintype J] [DecidableEq J]
    (w : O → I → ℝ) (σ : O → J) (B : Matrix I J ℝ) :
    ∑ i : I, |(∑ o : O, w o i) - ∑ j : J, B i j| ≤
      ∑ i : I, ∑ j : J, |assignInducedQty w σ i j - B i j| := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : (∑ o : O, w o i) - ∑ j : J, B i j = ∑ j : J, (assignInducedQty w σ i j - B i j) := by
    rw [← rowSum_assignInducedQty w σ i, PaperLib.UnitCommitment.rowSum_apply,
      Finset.sum_sub_distrib]
  rw [hrow]; exact Finset.abs_sum_le_sum_abs _ _

end SwapProperties

/-! ### Feasible 1:1-swap local optimality and deterministic descent loop -/

section SwapDescent

variable {O J α : Type*}

/-- An assignment `σ : O → J` is a *feasible `1:1`-swap local minimum* of `f` under `Feas` if
every feasible swap `swapAssign σ o₁ o₂` satisfies `f σ ≤ f (swapAssign σ o₁ o₂)`. -/
def IsSwapLocalMinimum [DecidableEq O] (Feas : (O → J) → Prop) [LE α]
    (f : (O → J) → α) (σ : O → J) : Prop :=
  ∀ o₁ o₂ : O, Feas (swapAssign σ o₁ o₂) → f σ ≤ f (swapAssign σ o₁ o₂)

/-- Definitional formula for `IsSwapLocalMinimum`. -/
theorem isSwapLocalMinimum_def [DecidableEq O] (Feas : (O → J) → Prop) [LE α]
    (f : (O → J) → α) (σ : O → J) :
    IsSwapLocalMinimum Feas f σ =
      ∀ o₁ o₂ : O, Feas (swapAssign σ o₁ o₂) → f σ ≤ f (swapAssign σ o₁ o₂) := rfl

@[simp, grind =]
theorem isSwapLocalMinimum_iff [DecidableEq O] {Feas : (O → J) → Prop} [LE α]
    {f : (O → J) → α} {σ : O → J} :
    IsSwapLocalMinimum Feas f σ ↔
      ∀ o₁ o₂ : O, Feas (swapAssign σ o₁ o₂) → f σ ≤ f (swapAssign σ o₁ o₂) := Iff.rfl

/-- Every global minimizer on `{τ | Feas τ}` is a feasible `1:1`-swap local minimum. -/
theorem isSwapLocalMinimum_of_isMinOn [DecidableEq O] [Preorder α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {σ : O → J}
    (hMin : IsMinOn f {τ | Feas τ} σ) : IsSwapLocalMinimum Feas f σ :=
  fun _ _ hSwap ↦ hMin hSwap

/-- Bridge to `Optimization.IsLocalMinimum`: if `pairs : Fin m → O × O` surjects onto `O × O`,
`IsSwapLocalMinimum Feas f σ` matches `IsLocalMinimum` for feasibility-guarded swap operators. -/
theorem isSwapLocalMinimum_iff_isLocalMinimum [DecidableEq O] [Preorder α] {m : ℕ}
    {Feas : (O → J) → Prop} {f : (O → J) → α} {σ : O → J}
    (pairs : Fin m → O × O) (hsurj : Function.Surjective pairs) :
    IsSwapLocalMinimum Feas f σ ↔
      IsLocalMinimum f (fun k τ ↦ by
        classical exact if Feas (swapAssign τ (pairs k).1 (pairs k).2) then
          swapAssign τ (pairs k).1 (pairs k).2 else τ) σ := by
  classical
  rw [isSwapLocalMinimum_iff, isLocalMinimum_iff]
  refine ⟨fun h k ↦ ?_, fun h o₁ o₂ hFeas ↦ ?_⟩
  · split_ifs with hFeas; exacts [h (pairs k).1 (pairs k).2 hFeas, le_rfl]
  · obtain ⟨k, hk⟩ := hsurj (o₁, o₂)
    have hk' := h k; rw [hk] at hk'; simpa [hFeas] using hk'

/-- Deterministic swap scan starting at index `k` in `pairs`: finds the first feasible swap
strictly decreasing `f`, returning `(true, swapAssign σ p.1 p.2)` via `acceptIfBetter`, or
`(false, σ)` if none exists from `k` onward. -/
noncomputable def swapStepFrom [DecidableEq O] [LT α]
    (Feas : (O → J) → Prop) (f : (O → J) → α)
    (pairs : List (O × O)) (k : ℕ) (σ : O → J) : Bool × (O → J) :=
  if hk : k < pairs.length then
    let p := pairs[k]
    by
      classical
      exact if Feas (swapAssign σ p.1 p.2) then
        let r := acceptIfBetter f (fun τ ↦ swapAssign τ p.1 p.2) σ
        if r.1 then r else swapStepFrom Feas f pairs (k + 1) σ
      else swapStepFrom Feas f pairs (k + 1) σ
  else (false, σ)
termination_by pairs.length - k

/-- Once `k ≥ pairs.length`, `swapStepFrom` returns `(false, σ)`. -/
theorem swapStepFrom_of_ge [DecidableEq O] [LT α] (Feas : (O → J) → Prop) (f : (O → J) → α)
    (pairs : List (O × O)) {k : ℕ} (hk : pairs.length ≤ k) (σ : O → J) :
    swapStepFrom Feas f pairs k σ = (false, σ) := by
  rw [swapStepFrom]; simp [not_lt.mpr hk]

/-- Unfolding equation for `swapStepFrom` at an active index `k < pairs.length`. -/
theorem swapStepFrom_of_lt [DecidableEq O] [LT α] (Feas : (O → J) → Prop) (f : (O → J) → α)
    (pairs : List (O × O)) {k : ℕ} (hk : k < pairs.length) (σ : O → J) :
    swapStepFrom Feas f pairs k σ =
      (let p := pairs[k]
      by
        classical
        exact if Feas (swapAssign σ p.1 p.2) then
          let r := acceptIfBetter f (fun τ ↦ swapAssign τ p.1 p.2) σ
          if r.1 then r else swapStepFrom Feas f pairs (k + 1) σ
        else swapStepFrom Feas f pairs (k + 1) σ) := by
  rw [swapStepFrom]; simp [hk]

/-- Full deterministic first-improvement swap step scanning `pairs` from index `0`. -/
noncomputable def swapStep [DecidableEq O] [LT α]
    (Feas : (O → J) → Prop) (f : (O → J) → α) (pairs : List (O × O)) (σ : O → J) :
    Bool × (O → J) :=
  swapStepFrom Feas f pairs 0 σ

/-- Definitional formula for `swapStep`. -/
theorem swapStep_def [DecidableEq O] [LT α]
    (Feas : (O → J) → Prop) (f : (O → J) → α) (pairs : List (O × O)) (σ : O → J) :
    swapStep Feas f pairs σ = swapStepFrom Feas f pairs 0 σ := rfl

private lemma swapStepFrom_spec [DecidableEq O] [LT α]
    (Feas : (O → J) → Prop) (f : (O → J) → α) (pairs : List (O × O)) (σ : O → J) (k : ℕ) :
    ((swapStepFrom Feas f pairs k σ).1 = true ∧
      ∃ idx : Fin pairs.length, k ≤ idx.1 ∧
        Feas (swapAssign σ (pairs[idx]).1 (pairs[idx]).2) ∧
        f (swapAssign σ (pairs[idx]).1 (pairs[idx]).2) < f σ ∧
        (swapStepFrom Feas f pairs k σ).2 = swapAssign σ (pairs[idx]).1 (pairs[idx]).2) ∨
    ((swapStepFrom Feas f pairs k σ).1 = false ∧ (swapStepFrom Feas f pairs k σ).2 = σ ∧
      ∀ idx : Fin pairs.length, k ≤ idx.1 →
        Feas (swapAssign σ (pairs[idx]).1 (pairs[idx]).2) →
        ¬ f (swapAssign σ (pairs[idx]).1 (pairs[idx]).2) < f σ) := by
  classical
  induction h : pairs.length - k generalizing k with
  | zero =>
    rw [swapStepFrom_of_ge Feas f pairs (by omega)]
    exact Or.inr ⟨rfl, rfl, fun idx _ _ ↦ by omega⟩
  | succ d ih =>
    have hk : k < pairs.length := by omega
    rw [swapStepFrom_of_lt Feas f pairs hk]; dsimp only
    split_ifs with hFeas hr
    · have hlt := acceptIfBetter_fst_eq_true_iff.mp hr
      exact Or.inl ⟨hr, ⟨k, hk⟩, le_rfl, hFeas, hlt, acceptIfBetter_snd_of_lt hlt⟩
    · have hnot : ¬ f (swapAssign σ (pairs[k]).1 (pairs[k]).2) < f σ := by
        simpa [acceptIfBetter_fst_eq_true_iff] using hr
      rcases ih (k + 1) (by omega) with ⟨ht, idx, hidx, hF, hlt, heq⟩ | ⟨hf, heq, hall⟩
      · exact Or.inl ⟨ht, idx, by omega, hF, hlt, heq⟩
      · exact Or.inr ⟨hf, heq, fun idx hidx hF ↦ if hik : k + 1 ≤ idx.1 then hall idx hik hF
          else (Fin.ext (show idx.1 = k by omega) : idx = ⟨k, hk⟩) ▸ hnot⟩
    · rcases ih (k + 1) (by omega) with ⟨ht, idx, hidx, hF, hlt, heq⟩ | ⟨hf, heq, hall⟩
      · exact Or.inl ⟨ht, idx, by omega, hF, hlt, heq⟩
      · exact Or.inr ⟨hf, heq, fun idx hidx hF ↦ if hik : k + 1 ≤ idx.1 then hall idx hik hF
          else absurd hF ((Fin.ext (show idx.1 = k by omega) : idx = ⟨k, hk⟩) ▸ hFeas)⟩

/-- `swapStep` preserves `Feas` on every feasible input assignment. -/
theorem swapStep_preserves [DecidableEq O] [LT α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)} {σ : O → J}
    (hσ : Feas σ) : Feas (swapStep Feas f pairs σ).2 := by
  rcases swapStepFrom_spec Feas f pairs σ 0 with ⟨_, _, _, hF, _, heq⟩ | ⟨_, heq, _⟩
  · rw [swapStep_def, heq]; exact hF
  · rw [swapStep_def, heq]; exact hσ

/-- `swapStep` never worsens the objective value on a preorder. -/
theorem swapStep_snd_le [DecidableEq O] [Preorder α]
    (Feas : (O → J) → Prop) (f : (O → J) → α) (pairs : List (O × O)) (σ : O → J) :
    f (swapStep Feas f pairs σ).2 ≤ f σ := by
  rcases swapStepFrom_spec Feas f pairs σ 0 with ⟨_, _, _, _, hlt, heq⟩ | ⟨_, heq, _⟩
  · rw [swapStep_def, heq]; exact le_of_lt hlt
  · rw [swapStep_def, heq]

/-- When `swapStep` reports improvement (`true`), the objective strictly decreases. -/
theorem swapStep_snd_lt_of_fst [DecidableEq O] [LT α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)} {σ : O → J}
    (h : (swapStep Feas f pairs σ).1 = true) : f (swapStep Feas f pairs σ).2 < f σ := by
  rcases swapStepFrom_spec Feas f pairs σ 0 with ⟨_, _, _, _, hlt, heq⟩ | ⟨hf, _, _⟩
  · rw [swapStep_def, heq]; exact hlt
  · rw [swapStep_def, hf] at h; exact absurd h (by decide)

/-- When `swapStep` reports no improvement (`false`), the returned assignment equals `σ`. -/
theorem swapStep_snd_eq_of_fst_eq_false [DecidableEq O] [LT α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)} {σ : O → J}
    (h : (swapStep Feas f pairs σ).1 = false) : (swapStep Feas f pairs σ).2 = σ := by
  rcases swapStepFrom_spec Feas f pairs σ 0 with ⟨ht, _⟩ | ⟨_, heq, _⟩
  · rw [swapStep_def, ht] at h; exact absurd h (by decide)
  · rw [swapStep_def, heq]

/-- `swapStep` reports improvement iff some pair in `pairs` yields an improving feasible swap. -/
theorem swapStep_fst_eq_true_iff_exists_lt [DecidableEq O] [LT α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)} {σ : O → J} :
    (swapStep Feas f pairs σ).1 = true ↔
      ∃ p ∈ pairs, Feas (swapAssign σ p.1 p.2) ∧ f (swapAssign σ p.1 p.2) < f σ := by
  rcases swapStepFrom_spec Feas f pairs σ 0 with ⟨ht, idx, _, hF, hlt, _⟩ | ⟨hf, _, hall⟩
  · exact ⟨fun _ ↦ ⟨pairs[idx], List.getElem_mem idx.2, hF, hlt⟩, fun _ ↦ ht⟩
  · refine ⟨fun h ↦ by rw [swapStep_def, hf] at h; exact absurd h (by decide), ?_⟩
    rintro ⟨p, hp, hF, hlt⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    exact absurd hlt (hall ⟨k, hk⟩ (Nat.zero_le _) hF)

/-- When `pairs` covers `O × O`, `swapStep` returns `false` iff `σ` is a swap local minimum. -/
theorem swapStep_fst_eq_false_iff_isSwapLocalMinimum [DecidableEq O] [LinearOrder α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)}
    (hp : ∀ o₁ o₂ : O, (o₁, o₂) ∈ pairs) {σ : O → J} :
    (swapStep Feas f pairs σ).1 = false ↔ IsSwapLocalMinimum Feas f σ := by
  rw [Bool.eq_false_iff, ne_eq, swapStep_fst_eq_true_iff_exists_lt, isSwapLocalMinimum_iff]
  push Not
  exact ⟨fun h o₁ o₂ hF ↦ h (o₁, o₂) (hp o₁ o₂) hF, fun h p _ hF ↦ h p.1 p.2 hF⟩

/-- When `pairs` covers `O × O` and `swapStep` returns `false`, its output is a swap local
minimum. -/
theorem swapStep_isSwapLocalMinimum_of_fst_eq_false [DecidableEq O] [LinearOrder α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)}
    (hp : ∀ o₁ o₂ : O, (o₁, o₂) ∈ pairs) {σ : O → J}
    (h : (swapStep Feas f pairs σ).1 = false) :
    IsSwapLocalMinimum Feas f (swapStep Feas f pairs σ).2 := by
  rw [swapStep_snd_eq_of_fst_eq_false h]
  exact (swapStep_fst_eq_false_iff_isSwapLocalMinimum hp).mp h

/-- Fuel-bounded deterministic pairwise-swap descent loop: repeats `swapStep` until no improving
feasible swap exists (returning `(true, σ)`) or `fuel` is exhausted (`(false, σ)`). -/
noncomputable def swapDescentLoop [DecidableEq O] [LT α]
    (Feas : (O → J) → Prop) (f : (O → J) → α) (pairs : List (O × O)) :
    ℕ → (O → J) → Bool × (O → J)
  | 0, σ => (false, σ)
  | fuel + 1, σ =>
    let r := swapStep Feas f pairs σ
    if r.1 then swapDescentLoop Feas f pairs fuel r.2 else (true, r.2)

@[simp, grind =]
theorem swapDescentLoop_zero [DecidableEq O] [LT α]
    (Feas : (O → J) → Prop) (f : (O → J) → α) (pairs : List (O × O)) (σ : O → J) :
    swapDescentLoop Feas f pairs 0 σ = (false, σ) := rfl

/-- Step equation for `swapDescentLoop` at `fuel + 1`. -/
theorem swapDescentLoop_succ [DecidableEq O] [LT α]
    (Feas : (O → J) → Prop) (f : (O → J) → α) (pairs : List (O × O)) (fuel : ℕ) (σ : O → J) :
    swapDescentLoop Feas f pairs (fuel + 1) σ =
      let r := swapStep Feas f pairs σ
      if r.1 then swapDescentLoop Feas f pairs fuel r.2 else (true, r.2) := rfl

/-- `swapDescentLoop` preserves feasibility from any feasible initial assignment. -/
theorem swapDescentLoop_preserves [DecidableEq O] [LT α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)} :
    ∀ (fuel : ℕ) {σ : O → J}, Feas σ → Feas (swapDescentLoop Feas f pairs fuel σ).2
  | 0, _, hσ => hσ
  | fuel + 1, σ, hσ => by
    rw [swapDescentLoop_succ]; dsimp only
    have hr : Feas (swapStep Feas f pairs σ).2 := swapStep_preserves hσ
    split_ifs; exacts [swapDescentLoop_preserves fuel hr, hr]

/-- `swapDescentLoop` never worsens the objective value on a preorder. -/
theorem swapDescentLoop_snd_le [DecidableEq O] [Preorder α]
    (Feas : (O → J) → Prop) (f : (O → J) → α) (pairs : List (O × O)) :
    ∀ (fuel : ℕ) (σ : O → J), f (swapDescentLoop Feas f pairs fuel σ).2 ≤ f σ
  | 0, _ => le_rfl
  | fuel + 1, σ => by
    rw [swapDescentLoop_succ]; dsimp only
    split_ifs
    · exact le_trans (swapDescentLoop_snd_le Feas f pairs fuel _) (swapStep_snd_le Feas f pairs σ)
    · exact swapStep_snd_le Feas f pairs σ

/-- Starting from a non-local-minimum with positive fuel and full `pairs`, `swapDescentLoop`
strictly improves the objective value. -/
theorem swapDescentLoop_snd_lt_of_not_isSwapLocalMinimum [DecidableEq O] [LinearOrder α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)}
    (hp : ∀ o₁ o₂ : O, (o₁, o₂) ∈ pairs) {fuel : ℕ} (hfuel : 0 < fuel) {σ : O → J}
    (hNot : ¬ IsSwapLocalMinimum Feas f σ) :
    f (swapDescentLoop Feas f pairs fuel σ).2 < f σ := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  have hr : (swapStep Feas f pairs σ).1 = true := by
    by_contra hne
    exact hNot ((swapStep_fst_eq_false_iff_isSwapLocalMinimum hp).mp (Bool.eq_false_iff.mpr hne))
  rw [swapDescentLoop_succ]; dsimp only
  split_ifs
  exact lt_of_le_of_lt (swapDescentLoop_snd_le Feas f pairs k _) (swapStep_snd_lt_of_fst hr)

/-- Whenever `swapDescentLoop` signals convergence (`true`) and `pairs` covers `O × O`, its output
is a feasible `1:1`-swap local minimum. -/
theorem swapDescentLoop_isSwapLocalMinimum_of_fst [DecidableEq O] [LinearOrder α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)}
    (hp : ∀ o₁ o₂ : O, (o₁, o₂) ∈ pairs) :
    ∀ {fuel : ℕ} {σ : O → J}, (swapDescentLoop Feas f pairs fuel σ).1 = true →
      IsSwapLocalMinimum Feas f (swapDescentLoop Feas f pairs fuel σ).2
  | 0, _, h => by simp at h
  | fuel + 1, σ, h => by
    rw [swapDescentLoop_succ] at h ⊢; dsimp only at h ⊢
    split_ifs at h ⊢ with hr
    · exact swapDescentLoop_isSwapLocalMinimum_of_fst hp h
    · exact swapStep_isSwapLocalMinimum_of_fst_eq_false hp (Bool.eq_false_iff.mpr hr)

/-- Once `swapDescentLoop` converges at `fuel`, increasing fuel leaves its output unchanged. -/
theorem swapDescentLoop_eq_of_le_of_fst [DecidableEq O] [LT α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)} :
    ∀ {fuel fuel' : ℕ} {σ : O → J}, fuel ≤ fuel' →
      (swapDescentLoop Feas f pairs fuel σ).1 = true →
      swapDescentLoop Feas f pairs fuel' σ = swapDescentLoop Feas f pairs fuel σ
  | 0, _, _, _, h => by simp at h
  | fuel + 1, fuel', σ, hle, h => by
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    rw [swapDescentLoop_succ] at h; rw [swapDescentLoop_succ, swapDescentLoop_succ]
    dsimp only at h ⊢
    split_ifs at h ⊢; exacts [swapDescentLoop_eq_of_le_of_fst (by omega) h, rfl]

/-- Any strictly decreasing feasible trajectory of length `K + 1` satisfies
`K + 1 ≤ (f '' {τ | Feas τ}).ncard`. -/
theorem strictAnti_chain_length_le_ncard [Preorder α] {Feas : (O → J) → Prop} {f : (O → J) → α}
    (hFin : (f '' {τ | Feas τ}).Finite) {K : ℕ} (σs : Fin (K + 1) → (O → J))
    (hFeas : ∀ k, Feas (σs k)) (hDec : ∀ k : Fin K, f (σs k.succ) < f (σs k.castSucc)) :
    K + 1 ≤ (f '' {τ | Feas τ}).ncard := by
  have hMono : ∀ {m n : ℕ} (hm : m < K + 1) (hn : n < K + 1), m < n →
      f (σs ⟨n, hn⟩) < f (σs ⟨m, hm⟩) := by
    intro m n hm hn hmn
    induction n with
    | zero => omega
    | succ n ih =>
      have hstep : f (σs ⟨n + 1, hn⟩) < f (σs ⟨n, by omega⟩) := hDec ⟨n, by omega⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hmn) with hlt | rfl
      · exact lt_trans hstep (ih (by omega) hlt)
      · exact hstep
  have hcard : (Finset.univ : Finset (Fin (K + 1))).card ≤ hFin.toFinset.card :=
    Finset.card_le_card_of_injOn (fun k ↦ f (σs k))
      (fun k _ ↦ hFin.mem_toFinset.mpr ⟨σs k, hFeas k, rfl⟩)
      (fun a _ b _ hab ↦ (show StrictAnti (f ∘ σs) from fun u v h ↦ hMono u.2 v.2 h).injective hab)
  simpa [Fintype.card_fin, Set.ncard_eq_toFinset_card _ hFin] using hcard

/-- No infinite strictly decreasing feasible trajectory exists when `f '' {τ | Feas τ}` is
finite. -/
theorem not_exists_infinite_strictAnti_of_finite [Preorder α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} (hFin : (f '' {τ | Feas τ}).Finite) :
    ¬ ∃ σs : ℕ → (O → J), (∀ k, Feas (σs k)) ∧ (∀ k, f (σs (k + 1)) < f (σs k)) := by
  rintro ⟨σs, hFeas, hDec⟩
  have hle := strictAnti_chain_length_le_ncard hFin
    (fun k : Fin ((f '' {τ | Feas τ}).ncard + 1) ↦ σs k.1)
    (fun k ↦ hFeas k.1) (fun k ↦ hDec k.1)
  omega

private lemma swapDescentLoop_converges_of_sublevel_ncard_le [DecidableEq O] [Preorder α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)}
    (hFin : (f '' {τ | Feas τ}).Finite) :
    ∀ (fuel : ℕ) {σ : O → J}, Feas σ →
      (f '' {τ | Feas τ ∧ f τ ≤ f σ}).ncard ≤ fuel →
      (swapDescentLoop Feas f pairs fuel σ).1 = true
  | 0, σ, hσ, hcard => by
    have hSub : {τ | Feas τ ∧ f τ ≤ f σ} ⊆ {τ | Feas τ} := fun _ hτ ↦ hτ.1
    have hPos : 0 < (f '' {τ | Feas τ ∧ f τ ≤ f σ}).ncard :=
      (Set.ncard_pos (hFin.subset (Set.image_mono hSub))).mpr ⟨f σ, σ, ⟨hσ, le_rfl⟩, rfl⟩
    omega
  | fuel + 1, σ, hσ, hcard => by
    rw [swapDescentLoop_succ]; dsimp only
    split_ifs with hr
    · have hσ' : Feas (swapStep Feas f pairs σ).2 := swapStep_preserves hσ
      have hlt := swapStep_snd_lt_of_fst hr
      have hSub : {τ | Feas τ ∧ f τ ≤ f σ} ⊆ {τ | Feas τ} := fun _ hτ ↦ hτ.1
      have hSSub : f '' {τ | Feas τ ∧ f τ ≤ f (swapStep Feas f pairs σ).2} ⊂
          f '' {τ | Feas τ ∧ f τ ≤ f σ} := by
        refine Set.ssubset_iff_subset_ne.mpr
          ⟨Set.image_mono fun _ hτ ↦ ⟨hτ.1, le_trans hτ.2 (le_of_lt hlt)⟩, fun heq ↦ ?_⟩
        rcases (heq.symm ▸ ⟨σ, ⟨hσ, le_rfl⟩, rfl⟩ :
            f σ ∈ f '' {τ | Feas τ ∧ f τ ≤ f (swapStep Feas f pairs σ).2}) with
          ⟨τ, ⟨_, hτ⟩, hfτ⟩
        exact not_lt_of_ge (hfτ ▸ hτ) hlt
      have hCardLt := Set.ncard_lt_ncard hSSub (hFin.subset (Set.image_mono hSub))
      exact swapDescentLoop_converges_of_sublevel_ncard_le hFin fuel hσ' (by omega)
    · rfl

/-- If `f '' {τ | Feas τ}` is finite, fuel at least its cardinality guarantees convergence. -/
theorem swapDescentLoop_converges_of_ncard_le [DecidableEq O] [Preorder α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)}
    (hFin : (f '' {τ | Feas τ}).Finite) {fuel : ℕ} {σ : O → J}
    (hσ : Feas σ) (hFuel : (f '' {τ | Feas τ}).ncard ≤ fuel) :
    (swapDescentLoop Feas f pairs fuel σ).1 = true :=
  swapDescentLoop_converges_of_sublevel_ncard_le hFin fuel hσ <|
    le_trans (Set.ncard_le_ncard (Set.image_mono fun _ hτ ↦ hτ.1) hFin) hFuel

/-- Finite-image convergence theorem: when `f '' {τ | Feas τ}` is finite and `pairs` covers
`O × O`, `swapDescentLoop` converges in at most `(f '' {τ | Feas τ}).ncard` outer iterations to a
feasible `1:1`-swap local minimum with objective at most `f σ`. -/
theorem exists_swapDescentLoop_converged_of_finite [DecidableEq O] [LinearOrder α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)}
    (hFin : (f '' {τ | Feas τ}).Finite) (hp : ∀ o₁ o₂ : O, (o₁, o₂) ∈ pairs)
    {σ : O → J} (hσ : Feas σ) :
    ∃ fuel ≤ (f '' {τ | Feas τ}).ncard,
      (swapDescentLoop Feas f pairs fuel σ).1 = true ∧
      Feas (swapDescentLoop Feas f pairs fuel σ).2 ∧
      f (swapDescentLoop Feas f pairs fuel σ).2 ≤ f σ ∧
      IsSwapLocalMinimum Feas f (swapDescentLoop Feas f pairs fuel σ).2 := by
  refine ⟨(f '' {τ | Feas τ}).ncard, le_rfl, ?_⟩
  have hConv := swapDescentLoop_converges_of_ncard_le hFin (pairs := pairs) hσ le_rfl
  exact ⟨hConv, swapDescentLoop_preserves _ hσ, swapDescentLoop_snd_le Feas f pairs _ σ,
    swapDescentLoop_isSwapLocalMinimum_of_fst hp hConv⟩

/-- Finite-domain convergence specialization for `Finite O` and `Finite J`. -/
theorem exists_swapDescentLoop_converged [Finite O] [Finite J] [DecidableEq O] [LinearOrder α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)}
    (hp : ∀ o₁ o₂ : O, (o₁, o₂) ∈ pairs) {σ : O → J} (hσ : Feas σ) :
    ∃ fuel ≤ (f '' {τ | Feas τ}).ncard,
      (swapDescentLoop Feas f pairs fuel σ).1 = true ∧
      Feas (swapDescentLoop Feas f pairs fuel σ).2 ∧
      f (swapDescentLoop Feas f pairs fuel σ).2 ≤ f σ ∧
      IsSwapLocalMinimum Feas f (swapDescentLoop Feas f pairs fuel σ).2 :=
  exists_swapDescentLoop_converged_of_finite (Set.Finite.image f (Set.toFinite _)) hp hσ

/-- Dual-bound sandwich inequality for `swapDescentLoop`: any lower bound `lb` valid on all
feasible assignments satisfies `lb ≤ f out ≤ f σ`. -/
theorem swapDescentLoop_sandwich [DecidableEq O] [Preorder α]
    {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)}
    {fuel : ℕ} {σ : O → J} {lb : α} (hLb : ∀ τ, Feas τ → lb ≤ f τ) (hσ : Feas σ) :
    lb ≤ f (swapDescentLoop Feas f pairs fuel σ).2 ∧
      f (swapDescentLoop Feas f pairs fuel σ).2 ≤ f σ :=
  ⟨hLb _ (swapDescentLoop_preserves fuel hσ), swapDescentLoop_snd_le Feas f pairs fuel σ⟩

/-- Discrete-allocation `L¹` termination and dual-bound sandwich theorem: starting from any
feasible assignment `σ₀`, pairwise-swap descent converges in at most `(f '' {τ | Feas τ}).ncard`
outer iterations to a feasible `1:1`-swap local minimum `out` sandwiched between the global `L¹`
lower bound, a global minimizer `σStar`, and `f σ₀`. -/
theorem exists_swapDescentLoop_l1_sandwich {I : Type*} [Fintype O] [Fintype I] [Fintype J]
    [DecidableEq O] [DecidableEq J] (elig : O → J → Prop) (cap : J → ℕ) (free : J → Prop)
    (w : O → I → ℝ) (B : Matrix I J ℝ) (pairs : List (O × O))
    (hp : ∀ o₁ o₂ : O, (o₁, o₂) ∈ pairs) {σ₀ : O → J}
    (hσ₀ : IsAssignFeasible elig cap free σ₀) :
    let Feas := IsAssignFeasible elig cap free
    let f : (O → J) → ℝ := fun σ ↦ ∑ i : I, ∑ j : J, |assignInducedQty w σ i j - B i j|
    ∃ σStar : O → J, ∃ fuel ≤ (f '' {τ | Feas τ}).ncard,
      let out := (swapDescentLoop Feas f pairs fuel σ₀).2
      Feas σStar ∧ (swapDescentLoop Feas f pairs fuel σ₀).1 = true ∧ Feas out ∧
      IsSwapLocalMinimum Feas f out ∧
      (∑ i : I, |(∑ o : O, w o i) - ∑ j : J, B i j|) ≤ f σStar ∧
      f σStar ≤ f out ∧ f out ≤ f σ₀ := by
  intro Feas f
  obtain ⟨σStar, hσStar, hmin⟩ := exists_min_of_isAssignFeasible ⟨σ₀, hσ₀⟩ f
  obtain ⟨fuel, hle, hConv, hFeasOut, hObjOut, hLoc⟩ :=
    exists_swapDescentLoop_converged (Feas := Feas) (f := f) hp hσ₀
  exact ⟨σStar, fuel, hle, hσStar, hConv, hFeasOut, hLoc,
    sum_abs_rowSum_sub_le_sum_abs_sub_assignInducedQty w σStar B, hmin _ hFeasOut, hObjOut⟩

end SwapDescent

/-! ### Non-vacuity and local-vs-global separation witnesses on `Fin 4` -/

section Witnesses

/-- Weight table on `Fin 4 × Fin 3` for the `Fin 4` local-vs-global swap witness. -/
def swapWitnessWeight : Fin 4 → Fin 3 → ℝ
  | 0, 0 => 5 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 5 | 1, 2 => 0
  | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 1 | 3, 0 => 2 | 3, 1 => 2 | 3, 2 => 1

/-- Target matrix `B : Matrix (Fin 3) (Fin 2) ℝ` with columns `(5, 5, 0)` and `(4, 4, 2)`. -/
def swapWitnessTarget : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 5 | 0, 1 => 4 | 1, 0 => 5 | 1, 1 => 4 | 2, 0 => 0 | 2, 1 => 2

/-- Suboptimal strict `1:1`-swap local minimum assigning `{2, 3} ↦ 0` and `{0, 1} ↦ 1`. -/
def swapWitnessLocal : Fin 4 → Fin 2 | 0 => 1 | 1 => 1 | 2 => 0 | 3 => 0

/-- Global minimizer assigning `{0, 1} ↦ 0` and `{2, 3} ↦ 1`. -/
def swapWitnessGlobal : Fin 4 → Fin 2 | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1

/-- Improving initial assignment assigning `{1, 2} ↦ 0` and `{0, 3} ↦ 1`. -/
def swapWitnessInit : Fin 4 → Fin 2 | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 1

/-- `L¹` site-discrepancy objective on `Fin 4 → Fin 2` against `swapWitnessTarget`. -/
noncomputable def swapWitnessObj (σ : Fin 4 → Fin 2) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 2, |assignInducedQty swapWitnessWeight σ i j - swapWitnessTarget i j|

/-- Explicit lexicographic list of all `16` pairs in `Fin 4 × Fin 4`. -/
def swapWitnessPairs : List (Fin 4 × Fin 4) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
   (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]

private lemma mem_swapWitnessPairs (o₁ o₂ : Fin 4) : (o₁, o₂) ∈ swapWitnessPairs := by
  fin_cases o₁ <;> fin_cases o₂ <;> decide

/-- Exact feasibility predicate for the `Fin 4 × Fin 2` witness (capacities `2`, no free sites). -/
def SwapWitnessFeas (σ : Fin 4 → Fin 2) : Prop :=
  IsAssignFeasible (fun _ _ ↦ True) (fun _ ↦ 2) (fun _ ↦ False) σ

private lemma swapWitnessFeas_of_fin4 {σ : Fin 4 → Fin 2}
    (h0 : (Finset.univ.filter fun o ↦ σ o = 0).card = 2)
    (h1 : (Finset.univ.filter fun o ↦ σ o = 1).card = 2) : SwapWitnessFeas σ := by
  rw [SwapWitnessFeas, isAssignFeasible_iff]
  exact ⟨fun _ ↦ trivial, fun j _ ↦ by fin_cases j <;> assumption⟩

/-- `swapWitnessLocal` is feasible. -/
theorem isAssignFeasible_swapWitnessLocal : SwapWitnessFeas swapWitnessLocal :=
  swapWitnessFeas_of_fin4 (by decide) (by decide)

/-- `swapWitnessGlobal` is feasible. -/
theorem isAssignFeasible_swapWitnessGlobal : SwapWitnessFeas swapWitnessGlobal :=
  swapWitnessFeas_of_fin4 (by decide) (by decide)

/-- `swapWitnessInit` is feasible. -/
theorem isAssignFeasible_swapWitnessInit : SwapWitnessFeas swapWitnessInit :=
  swapWitnessFeas_of_fin4 (by decide) (by decide)

private lemma assignInducedQty_swapWitness_eval (σ : Fin 4 → Fin 2) (i : Fin 3) (j : Fin 2) :
    assignInducedQty swapWitnessWeight σ i j =
      (if σ 0 = j then swapWitnessWeight 0 i else 0) +
      (if σ 1 = j then swapWitnessWeight 1 i else 0) +
      (if σ 2 = j then swapWitnessWeight 2 i else 0) +
      (if σ 3 = j then swapWitnessWeight 3 i else 0) := by
  rw [assignInducedQty_apply, Finset.sum_filter, Fin.sum_univ_four]

private lemma swapWitnessObj_eval (σ : Fin 4 → Fin 2) :
    swapWitnessObj σ =
      (|assignInducedQty swapWitnessWeight σ 0 0 - 5| +
        |assignInducedQty swapWitnessWeight σ 0 1 - 4|) +
      (|assignInducedQty swapWitnessWeight σ 1 0 - 5| +
        |assignInducedQty swapWitnessWeight σ 1 1 - 4|) +
      (|assignInducedQty swapWitnessWeight σ 2 0 - 0| +
        |assignInducedQty swapWitnessWeight σ 2 1 - 2|) := by
  simp only [swapWitnessObj, Fin.sum_univ_three, Fin.sum_univ_two, swapWitnessTarget,
    Matrix.of_apply]

/-- `swapWitnessLocal` achieves site-level `L¹` discrepancy `8`. -/
theorem swapWitnessObj_local_eq : swapWitnessObj swapWitnessLocal = 8 := by
  rw [swapWitnessObj_eval]
  simp only [assignInducedQty_swapWitness_eval, swapWitnessLocal, swapWitnessWeight]; norm_num

/-- `swapWitnessGlobal` matches `swapWitnessTarget` identically and achieves objective `0`. -/
theorem swapWitnessObj_global_eq : swapWitnessObj swapWitnessGlobal = 0 := by
  rw [swapWitnessObj_eval]
  simp only [assignInducedQty_swapWitness_eval, swapWitnessGlobal, swapWitnessWeight]; norm_num

/-- `swapWitnessInit` achieves objective `12`. -/
theorem swapWitnessObj_init_eq : swapWitnessObj swapWitnessInit = 12 := by
  rw [swapWitnessObj_eval]
  simp only [assignInducedQty_swapWitness_eval, swapWitnessInit, swapWitnessWeight]; norm_num

/-- Every cross-site swap of `swapWitnessLocal` raises the objective from `8` to `12`. -/
theorem swapWitnessObj_swap_local_eq_twelve {o₁ o₂ : Fin 4}
    (hne : swapWitnessLocal o₁ ≠ swapWitnessLocal o₂) :
    swapWitnessObj (swapAssign swapWitnessLocal o₁ o₂) = 12 := by
  fin_cases o₁ <;> fin_cases o₂ <;> (try exact absurd rfl hne) <;>
    (rw [swapWitnessObj_eval]
     simp only [assignInducedQty_swapWitness_eval, swapAssign_apply, Equiv.swap_apply_def,
       swapWitnessLocal, swapWitnessWeight]
     norm_num)

/-- `swapWitnessLocal` is a feasible `1:1`-swap local minimum. -/
theorem isSwapLocalMinimum_swapWitnessLocal :
    IsSwapLocalMinimum SwapWitnessFeas swapWitnessObj swapWitnessLocal := by
  intro o₁ o₂ _
  by_cases h : swapWitnessLocal o₁ = swapWitnessLocal o₂
  · rw [swapAssign_eq_self_of_eq h]
  · rw [swapWitnessObj_local_eq, swapWitnessObj_swap_local_eq_twelve h]; norm_num

/-- Separation witness on `Fin 4`: `swapWitnessLocal` is a strict feasible `1:1`-swap local
minimum of objective `8`, whereas `swapWitnessGlobal` is feasible and globally minimal with
objective `0 < 8`. -/
theorem exists_strictSwapLocalMinimum_lt_global :
    SwapWitnessFeas swapWitnessLocal ∧ SwapWitnessFeas swapWitnessGlobal ∧
      IsSwapLocalMinimum SwapWitnessFeas swapWitnessObj swapWitnessLocal ∧
      (∀ o₁ o₂ : Fin 4, swapAssign swapWitnessLocal o₁ o₂ ≠ swapWitnessLocal →
        swapWitnessObj swapWitnessLocal < swapWitnessObj (swapAssign swapWitnessLocal o₁ o₂)) ∧
      swapWitnessObj swapWitnessLocal = 8 ∧ swapWitnessObj swapWitnessGlobal = 0 ∧
      swapWitnessObj swapWitnessGlobal < swapWitnessObj swapWitnessLocal ∧
      IsMinOn swapWitnessObj {τ | SwapWitnessFeas τ} swapWitnessGlobal := by
  refine ⟨isAssignFeasible_swapWitnessLocal, isAssignFeasible_swapWitnessGlobal,
    isSwapLocalMinimum_swapWitnessLocal, fun o₁ o₂ hne ↦ ?_, swapWitnessObj_local_eq,
    swapWitnessObj_global_eq, ?_, fun τ _ ↦ ?_⟩
  · have hs : swapWitnessLocal o₁ ≠ swapWitnessLocal o₂ := fun h ↦ hne (swapAssign_eq_self_of_eq h)
    rw [swapWitnessObj_local_eq, swapWitnessObj_swap_local_eq_twelve hs]; norm_num
  · rw [swapWitnessObj_global_eq, swapWitnessObj_local_eq]; norm_num
  · rw [swapWitnessObj_global_eq]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma swapStepFrom_skip_of_not_lt {O J α : Type*} [DecidableEq O] [LT α]
    (Feas : (O → J) → Prop) (f : (O → J) → α) (pairs : List (O × O))
    {k : ℕ} (hk : k < pairs.length) (σ : O → J)
    (hnot : ¬ f (swapAssign σ (pairs[k]).1 (pairs[k]).2) < f σ) :
    swapStepFrom Feas f pairs k σ = swapStepFrom Feas f pairs (k + 1) σ := by
  classical
  rw [swapStepFrom_of_lt Feas f pairs hk]; dsimp only
  split_ifs with hFeas hr
  · exact absurd (acceptIfBetter_fst_eq_true_iff.mp hr) hnot
  · rfl
  · rfl

private lemma swapStepFrom_accept_of_lt {O J α : Type*} [DecidableEq O] [LT α]
    (Feas : (O → J) → Prop) (f : (O → J) → α) (pairs : List (O × O))
    {k : ℕ} (hk : k < pairs.length) (σ : O → J)
    (hFeas : Feas (swapAssign σ (pairs[k]).1 (pairs[k]).2))
    (hlt : f (swapAssign σ (pairs[k]).1 (pairs[k]).2) < f σ) :
    swapStepFrom Feas f pairs k σ = (true, swapAssign σ (pairs[k]).1 (pairs[k]).2) := by
  classical
  rw [swapStepFrom_of_lt Feas f pairs hk]; dsimp only
  have hlt' : f ((fun τ ↦ swapAssign τ (pairs[k]).1 (pairs[k]).2) σ) < f σ := hlt
  have hPair : acceptIfBetter f (fun τ ↦ swapAssign τ (pairs[k]).1 (pairs[k]).2) σ =
      (true, swapAssign σ (pairs[k]).1 (pairs[k]).2) :=
    Prod.ext (acceptIfBetter_fst_eq_true_iff.mpr hlt') (acceptIfBetter_snd_of_lt hlt')
  rw [hPair]; simp [hFeas]

private lemma swapStep_eq_false_of_isSwapLocalMinimum {O J α : Type*} [DecidableEq O]
    [LinearOrder α] {Feas : (O → J) → Prop} {f : (O → J) → α} {pairs : List (O × O)}
    (hp : ∀ o₁ o₂ : O, (o₁, o₂) ∈ pairs) {σ : O → J} (hMin : IsSwapLocalMinimum Feas f σ) :
    swapStep Feas f pairs σ = (false, σ) := by
  have hf := (swapStep_fst_eq_false_iff_isSwapLocalMinimum hp).mpr hMin
  exact Prod.ext hf (swapStep_snd_eq_of_fst_eq_false hf)

/-- Concrete `swapDescentLoop` convergence witness: starting from `swapWitnessInit` (`12`) with
lexicographic `swapWitnessPairs`, `swapDescentLoop` converges in `2` iterations to
`swapWitnessGlobal` (`0`). -/
theorem swapDescentLoop_swapWitnessInit_converges :
    swapDescentLoop SwapWitnessFeas swapWitnessObj swapWitnessPairs 2 swapWitnessInit =
      (true, swapWitnessGlobal) ∧
      SwapWitnessFeas (swapDescentLoop SwapWitnessFeas swapWitnessObj swapWitnessPairs 2
        swapWitnessInit).2 ∧
      IsSwapLocalMinimum SwapWitnessFeas swapWitnessObj
        (swapDescentLoop SwapWitnessFeas swapWitnessObj swapWitnessPairs 2 swapWitnessInit).2 ∧
      swapWitnessObj (swapDescentLoop SwapWitnessFeas swapWitnessObj swapWitnessPairs 2
        swapWitnessInit).2 < swapWitnessObj swapWitnessInit := by
  have h01 : swapWitnessObj (swapAssign swapWitnessInit 0 1) = 12 := by
    rw [swapWitnessObj_eval]
    simp only [assignInducedQty_swapWitness_eval, swapAssign_apply, Equiv.swap_apply_def,
      swapWitnessInit, swapWitnessWeight]; norm_num
  have h02 : swapAssign swapWitnessInit 0 2 = swapWitnessGlobal := by
    ext o; fin_cases o <;> simp [swapAssign_apply, Equiv.swap_apply_def, swapWitnessInit,
      swapWitnessGlobal]
  have hstep0 :
      swapStep SwapWitnessFeas swapWitnessObj swapWitnessPairs swapWitnessInit =
        (true, swapWitnessGlobal) := by
    rw [swapStep_def, swapStepFrom_skip_of_not_lt _ _ _ (by decide) _ (by
        change ¬ swapWitnessObj (swapAssign swapWitnessInit 0 0) < swapWitnessObj swapWitnessInit
        simp [swapAssign_self]),
      swapStepFrom_skip_of_not_lt _ _ _ (by decide) _ (by
        change ¬ swapWitnessObj (swapAssign swapWitnessInit 0 1) < swapWitnessObj swapWitnessInit
        rw [h01, swapWitnessObj_init_eq]; norm_num)]
    exact (swapStepFrom_accept_of_lt SwapWitnessFeas swapWitnessObj swapWitnessPairs
      (k := 2) (by decide) swapWitnessInit
      (by change SwapWitnessFeas (swapAssign swapWitnessInit 0 2)
          rw [h02]; exact isAssignFeasible_swapWitnessGlobal)
      (by change swapWitnessObj (swapAssign swapWitnessInit 0 2) < swapWitnessObj swapWitnessInit
          rw [h02, swapWitnessObj_global_eq, swapWitnessObj_init_eq]; norm_num)).trans
      (by simp [h02, swapWitnessPairs])
  have hminGlobal : IsSwapLocalMinimum SwapWitnessFeas swapWitnessObj swapWitnessGlobal :=
    isSwapLocalMinimum_of_isMinOn fun τ _ ↦ by
      rw [swapWitnessObj_global_eq]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hloop :
      swapDescentLoop SwapWitnessFeas swapWitnessObj swapWitnessPairs 2 swapWitnessInit =
        (true, swapWitnessGlobal) := by
    rw [swapDescentLoop_succ, hstep0]; dsimp only
    rw [swapDescentLoop_succ,
      swapStep_eq_false_of_isSwapLocalMinimum mem_swapWitnessPairs hminGlobal]; rfl
  refine ⟨hloop, ?_, ?_, ?_⟩
  · rw [hloop]; exact isAssignFeasible_swapWitnessGlobal
  · rw [hloop]; exact hminGlobal
  · rw [hloop, swapWitnessObj_global_eq, swapWitnessObj_init_eq]; norm_num

/-- Order-sensitivity witness on `swapWitnessInit`: placing `(1, 3)` first causes
`swapDescentLoop` to converge in `2` iterations to the suboptimal strict local minimum
`swapWitnessLocal` (`8 > 0`). -/
theorem swapDescentLoop_swapWitnessInit_trapped :
    let pairs' : List (Fin 4 × Fin 4) := (1, 3) :: swapWitnessPairs
    swapDescentLoop SwapWitnessFeas swapWitnessObj pairs' 2 swapWitnessInit =
      (true, swapWitnessLocal) ∧
      IsSwapLocalMinimum SwapWitnessFeas swapWitnessObj
        (swapDescentLoop SwapWitnessFeas swapWitnessObj pairs' 2 swapWitnessInit).2 ∧
      swapWitnessObj swapWitnessGlobal <
        swapWitnessObj (swapDescentLoop SwapWitnessFeas swapWitnessObj pairs' 2
          swapWitnessInit).2 := by
  intro pairs'
  have h13 : swapAssign swapWitnessInit 1 3 = swapWitnessLocal := by
    ext o; fin_cases o <;> simp [swapAssign_apply, Equiv.swap_apply_def, swapWitnessInit,
      swapWitnessLocal]
  have hstep0 :
      swapStep SwapWitnessFeas swapWitnessObj pairs' swapWitnessInit =
        (true, swapWitnessLocal) := by
    rw [swapStep_def]
    exact (swapStepFrom_accept_of_lt SwapWitnessFeas swapWitnessObj pairs'
      (k := 0) (by simp [pairs']) swapWitnessInit
      (by change SwapWitnessFeas (swapAssign swapWitnessInit 1 3)
          rw [h13]; exact isAssignFeasible_swapWitnessLocal)
      (by change swapWitnessObj (swapAssign swapWitnessInit 1 3) < swapWitnessObj swapWitnessInit
          rw [h13, swapWitnessObj_local_eq, swapWitnessObj_init_eq]; norm_num)).trans
      (by simp [pairs', h13])
  have hloop :
      swapDescentLoop SwapWitnessFeas swapWitnessObj pairs' 2 swapWitnessInit =
        (true, swapWitnessLocal) := by
    rw [swapDescentLoop_succ, hstep0]; dsimp only
    rw [swapDescentLoop_succ, swapStep_eq_false_of_isSwapLocalMinimum (fun o₁ o₂ ↦
      List.mem_cons_of_mem _ (mem_swapWitnessPairs o₁ o₂)) isSwapLocalMinimum_swapWitnessLocal]; rfl
  refine ⟨hloop, ?_, ?_⟩
  · rw [hloop]; exact isSwapLocalMinimum_swapWitnessLocal
  · rw [hloop, swapWitnessObj_global_eq, swapWitnessObj_local_eq]; norm_num

end Witnesses

end Optimization
