module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic

import TauCeti.Analysis.Convex.TotallyBounded

/-!
# Grothendieck Compactness Criterion in Banach Spaces

This module formalizes Grothendieck's compactness principle characterizing compact and relatively
compact subsets of a real Banach space via closed convex hulls of null sequences (Bühler–Salamon,
*Functional Analysis*, Ch. 2; Diestel, *Sequences and Series in Banach Spaces*, Ch. I), building on
`TauCeti.totallyBounded_iff_exists_tendsto_zero_subset_closure_convexHull`:

For any subset $C$ of a real Banach space $X$, $C$ is compact if and only if $C$ is closed and
there exists a sequence $(x_n)_{n \in \mathbb{N}}$ in $X$ with $x_n \to 0$ such that
$$C \subseteq \overline{\mathrm{conv}}(\{x_n : n \in \mathbb{N}\}).$$

We also deduce the precompact (relatively compact) form for arbitrary subsets $S \subseteq X$
together with positive and negative witnesses on $\mathbb{R}$.

## Main declarations

* `isCompact_iff_subset_closed_convexHull_null_sequence`: Grothendieck's compactness criterion for
  arbitrary subsets of a real Banach space.
* `isCompact_closure_iff_subset_closed_convexHull_null_sequence`: precompact version for arbitrary
  subsets of a real Banach space.
* `exists_null_sequence_Icc`: positive witness on `[0, 1] ⊆ ℝ`.
* `not_exists_null_sequence_univ_real`: negative witness on `Set.univ : Set ℝ`.
-/

public section

open Filter Topology

/-- **Grothendieck compactness criterion.** A subset `C` of a real Banach space `X` is compact if
and only if `C` is closed and there exists a null sequence `x : ℕ → X` (`x n → 0`) such that
`C ⊆ closure (convexHull ℝ (Set.range x))`. -/
theorem isCompact_iff_subset_closed_convexHull_null_sequence
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (C : Set X) :
    IsCompact C ↔
      IsClosed C ∧
        ∃ x : ℕ → X, Tendsto x atTop (𝓝 0) ∧
          C ⊆ closure (convexHull ℝ (Set.range x)) := by
  rw [isCompact_iff_totallyBounded_isComplete, and_comm,
    TauCeti.totallyBounded_iff_exists_tendsto_zero_subset_closure_convexHull]
  exact and_congr ⟨IsComplete.isClosed, IsClosed.isComplete⟩ Iff.rfl

/-- **Grothendieck precompactness criterion.** An arbitrary subset `S` of a real Banach space `X`
is relatively compact (has compact closure) if and only if it is contained in the closed convex
hull of a null sequence in `X`. -/
theorem isCompact_closure_iff_subset_closed_convexHull_null_sequence
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (S : Set X) :
    IsCompact (closure S) ↔
      ∃ x : ℕ → X, Tendsto x atTop (𝓝 0) ∧
        S ⊆ closure (convexHull ℝ (Set.range x)) := by
  rw [isCompact_iff_subset_closed_convexHull_null_sequence (closure S),
    and_iff_right isClosed_closure]
  exact ⟨fun ⟨x, hx, hsub⟩ ↦ ⟨x, hx, subset_closure.trans hsub⟩,
    fun ⟨x, hx, hsub⟩ ↦ ⟨x, hx, closure_minimal hsub isClosed_closure⟩⟩

/-- Positive witness: `[0, 1] ⊆ ℝ` is contained in the closed convex hull of a null sequence. -/
theorem exists_null_sequence_Icc :
    ∃ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) ∧
      Set.Icc (0 : ℝ) 1 ⊆ closure (convexHull ℝ (Set.range x)) :=
  ((isCompact_iff_subset_closed_convexHull_null_sequence (Set.Icc (0 : ℝ) 1)).mp isCompact_Icc).2

/-- Negative witness: `Set.univ : Set ℝ` is not contained in the closed convex hull of any null
sequence. -/
theorem not_exists_null_sequence_univ_real :
    ¬ ∃ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) ∧
      (Set.univ : Set ℝ) ⊆ closure (convexHull ℝ (Set.range x)) := by
  intro hx
  have hK : IsCompact (Set.univ : Set ℝ) :=
    (isCompact_iff_subset_closed_convexHull_null_sequence Set.univ).mpr ⟨isClosed_univ, hx⟩
  exact not_compactSpace_iff.mpr (by infer_instance) (isCompact_univ_iff.mp hK)

end
