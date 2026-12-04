module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundWeights

import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundCoercivity
import PaperLib.Analysis.SeveralComplexVariablesDbar.HodgeRegularity

/-!
# Complete Proof of the Demailly–Hörmander Weighted `L²` `∂̄`-Existence Theorem

Combines:
1. Smooth and admissible weighted `L²` weak `∂̄`-existence
   (`Complex.exists_weak_dbar_solution_smooth_compound_l2` and
   `Complex.exists_weak_dbar_solution_admissible_compound_l2` in `CompoundCoercivity`), losing a
   factor of `2` in weighted `L²` energy; and
2. Kohn minimal-norm projection + Hodge–Laplacian elliptic `C¹` interior regularity
   (`Complex.exists_c1_dbar_solution_of_weak_l2` in `HodgeRegularity`), upgrading any weak
   `L²(ρ)` solution to a classical `C¹` solution `IsDbarSolutionOn D v u` while losing at most
   another factor of `2` in weighted `L²(ρ)` energy.

Together these yield `Complex.DemaillyHormanderEstimateAt n q D 4` for every pseudoconvex domain
`D ⊆ EuclideanSpace ℂ (Fin n)` with `1 ≤ n` and `q + 1 ≤ n`.

## Main declarations

* `Complex.demaillyHormander_weighted_l2_proof`: pure-proof under standard Lean axioms of the
  Demailly–Hörmander
  compound-matrix weighted `L²` `∂̄`-existence theorem with explicit universal constant `C = 4`.
-/

@[expose] public section

open MeasureTheory

namespace Complex

/-- Pure-proof under standard Lean axioms of the **Demailly–Hörmander Compound-Matrix Weighted
`L²` `∂̄`-Existence
Theorem** with explicit constant `C = 4`. -/
theorem demaillyHormander_weighted_l2_proof {n q : ℕ} (hn : 1 ≤ n) (_hqn : q + 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : Set (EuclideanSpace ℂ (Fin n)), IsPseudoconvex D →
      DemaillyHormanderEstimateAt n q D C := by
  refine ⟨4, by norm_num, fun D hD ↦ ⟨by norm_num, ?_, ?_⟩⟩
  · intro ρ v hρ hv hv_int
    obtain ⟨u₀, hu₀_weak, hu₀_int, hu₀_le⟩ :=
      exists_weak_dbar_solution_smooth_compound_l2 hD hρ hv hv_int
    obtain ⟨u, hu_sol, hu_int, hu_le⟩ :=
      exists_c1_dbar_solution_of_weak_l2 hn hD.isOpen hρ.1.continuousOn hv
        hu₀_weak hu₀_int hu₀_le
    exact ⟨u, hu_sol, hu_int, hu_le.trans_eq (by ring)⟩
  · intro ρ v B hadm hv
    obtain ⟨u₀, hu₀_weak, hu₀_int, hu₀_le⟩ :=
      exists_weak_dbar_solution_admissible_compound_l2 hD hadm hv
    obtain ⟨u, hu_sol, hu_int, hu_le⟩ :=
      exists_c1_dbar_solution_of_weak_l2 hn hD.isOpen hadm.1 hv
        hu₀_weak hu₀_int hu₀_le
    exact ⟨u, hu_sol, hu_int, hu_le.trans_eq (by ring)⟩

end Complex
