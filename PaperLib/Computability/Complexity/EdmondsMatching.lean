module

public import PaperLib.Computability.Complexity.MaxWeightMatching
import CslibFrontier.Computability.Complexity.Reduction
import PaperLib.Computability.Complexity.EdmondsMatching.PolyTime

/-!
# Edmonds' Maximum Weight Matching Theorem

This module proves Edmonds' theorem (1965) that the maximum-weight matching decision problem on
simple undirected graphs with nonnegative rational edge weights lies in `P` unconditionally under
standard Lean axioms via Edmonds' primal-dual blossom algorithm
(`PaperLib.Computability.Complexity.EdmondsMatching.PolyTime`), and derives the polynomial-time
solvability of capacitated maximum-weight simple `b`-matching via Tutte's reduction proved in
`PaperLib.Computability.Complexity.MaxWeightMatching`.

## Main results

* `PaperLib.Complexity.edmonds_maxWeightMatching_mem_P`:
  `MaxWeightMatching ∈ P encMaxWeightMatching` (Edmonds 1965), proved unconditionally under
  standard Lean axioms.
* `PaperLib.Complexity.maxWeightSimpleBMatching_mem_P`:
  `MaxWeightSimpleBMatching ∈ P encSimpleBMatching`.

## References

* J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*,
  J. Res. Nat. Bur. Standards Sect. B **69B** (1965), 125–130.
* W. T. Tutte, *A short proof of the factor theorem for finite graphs*,
  Canad. J. Math. **6** (1954), 347–352.
-/

public section

namespace PaperLib.Complexity

open Cslib.Complexity

/-- **Edmonds' Maximum Weight Matching Theorem** (J. Edmonds, *Maximum matching and a polyhedron
with 0,1-vertices*, J. Res. Nat. Bur. Standards Sect. B **69B** (1965), 125–130): deciding whether
a simple undirected graph with nonnegative rational edge weights admits a matching of total weight
at least a given threshold lies in `P`. -/
theorem edmonds_maxWeightMatching_mem_P :
    MaxWeightMatching ∈ P encMaxWeightMatching :=
  Edmonds.edmonds_maxWeightMatching_mem_P_proof

/-- **Polynomial-time solvability of Maximum Weight Simple b-Matching**: combining Edmonds'
algorithm with Tutte's edge-splitting reduction places `MaxWeightSimpleBMatching` in `P`. -/
theorem maxWeightSimpleBMatching_mem_P :
    MaxWeightSimpleBMatching ∈ P encSimpleBMatching :=
  polyTimeReducible_simpleBMatching_maxWeightMatching.mem_P edmonds_maxWeightMatching_mem_P

/-! ### Base-case and sharpness theorems -/

/-- Base case: the empty graph with threshold `0` belongs to `MaxWeightMatching`. -/
theorem empty_mem_maxWeightMatching :
    (⟨0, [], 0⟩ : MaxWeightMatchingInstance) ∈ MaxWeightMatching := by
  refine ⟨⟨fun _ h => by simp at h, by simp⟩, ∅, ⟨fun _ h => by simp at h,
    fun _ h => by simp at h⟩, by simp⟩

/-- Sharpness check: raising the threshold strictly above `0` on the empty graph excludes it from
`MaxWeightMatching`. -/
theorem empty_pos_notMem_maxWeightMatching {t : ℚ} (ht : 0 < t) :
    (⟨0, [], t⟩ : MaxWeightMatchingInstance) ∉ MaxWeightMatching := by
  rintro ⟨-, M, ⟨hM, _⟩, hwt⟩
  have hE : M = ∅ := by
    ext e; simp only [Finset.notMem_empty, iff_false]
    intro he; simpa using hM e he
  rw [hE, matchingWeight_empty] at hwt; linarith

end PaperLib.Complexity
