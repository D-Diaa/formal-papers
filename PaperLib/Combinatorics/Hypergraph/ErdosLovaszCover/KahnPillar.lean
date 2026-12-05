/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.ErdosLovaszCover.Basic
public import PaperLib.Meta.Megatheorem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Kahn's Theorem on the Erdős–Lovász Cover-Number Problem

States J. Kahn's theorem (`n(r) = O(r)`) on the Erdős–Lovász cover-number problem as an atomic
`PaperLib` `megatheorem` pillar on `Fin n`, together with standard Lean axioms base-case witnesses
(`r = 2, 3`), sharpness obstructions (`r < 2`), conditional transport lemmas, and
`@[megatheorem_corollary]` consequences for `erdosLovaszCoverNum r`, arbitrary universes, and
`Combinatorics.UniformHypergraph`.

## Main results

- `PaperLib.Combinatorics.Hypergraph.exists_erdosLovaszExtremal_kahn_base_two_three`:
  unconditional witness under standard Lean axioms for `r = 2, 3` with constant `B = 7 / 3`.
- `PaperLib.Combinatorics.Hypergraph.not_three_le_erdosLovaszCoverNum_of_lt_two`: sharpness of
  `2 ≤ r` in the `3 ≤ erdosLovaszCoverNum r` lower bound (under standard Lean axioms).
- `PaperLib.Combinatorics.Hypergraph.erdosLovaszCoverNum_bounds_of_kahnBound`,
  `PaperLib.Combinatorics.Hypergraph.exists_isErdosLovaszExtremal_of_kahnBound`,
  `PaperLib.Combinatorics.Hypergraph.exists_uniformHypergraph_erdosLovasz_of_kahnBound`:
  deductive transport under standard Lean axioms from any finite Kahn-type bound `B`.
- `PaperLib.Combinatorics.Hypergraph.kahn_erdosLovaszCover_fin`: Kahn's theorem (`megatheorem`,
  J. Kahn, *J. Amer. Math. Soc.* **7** (1994), no. 1, 125–143).
- `PaperLib.Combinatorics.Hypergraph.kahn_erdosLovaszCoverNum_bound`,
  `PaperLib.Combinatorics.Hypergraph.kahn_erdosLovaszCover_polymorphic`,
  `PaperLib.Combinatorics.Hypergraph.kahn_erdosLovaszCover_uniformHypergraph`,
  `PaperLib.Combinatorics.Hypergraph.kahn_erdosLovaszCover_corollaries`:
  `@[megatheorem_corollary]` consequences.

## References

- J. Kahn, *On a problem of Erdős and Lovász. II. $n(r) = O(r)$*, J. Amer. Math. Soc. **7**
  (1994), no. 1, 125–143.
- P. Erdős and L. Lovász, *Problems and results on 3-chromatic hypergraphs and some related
  questions*, in *Infinite and Finite Sets* (Keszthely, 1973), Colloq. Math. Soc. János Bolyai
  **10**, North-Holland, Amsterdam, 1975, pp. 609–627.
-/

universe u

public section

open Hypergraph

namespace PaperLib.Combinatorics.Hypergraph

section StandardLeanAxioms

/-- **Unconditional `r = 2, 3` Kahn-bound base case** (under standard Lean axioms): the triangle
`triangleHypergraph` (`r = 2`, `3` edges) and the Fano plane `fanoPlaneHypergraph` (`r = 3`, `7`
edges) satisfy the Kahn bound with `B = 7 / 3 > 0`. -/
theorem exists_erdosLovaszExtremal_kahn_base_two_three :
    ∀ r : ℕ, r = 2 ∨ r = 3 →
      ∃ (n : ℕ) (H : Hypergraph (Fin n)),
        H.IsUniform r ∧ E(H).Intersecting ∧ H.vertexCoverNum = (r : ℕ∞) ∧
          (H.size : ℝ) ≤ (7 / 3 : ℝ) * (r : ℝ) := by
  rintro r (rfl | rfl)
  · refine ⟨3, triangleHypergraph, triangleHypergraph_isErdosLovaszExtremal.right.left,
      triangleHypergraph_isErdosLovaszExtremal.right.right.left,
      triangleHypergraph_isErdosLovaszExtremal.right.right.right, ?_⟩
    rw [triangleHypergraph_size]
    norm_num
  · refine ⟨7, fanoPlaneHypergraph, fanoPlaneHypergraph_isErdosLovaszExtremal.right.left,
      fanoPlaneHypergraph_isErdosLovaszExtremal.right.right.left,
      fanoPlaneHypergraph_isErdosLovaszExtremal.right.right.right, ?_⟩
    rw [fanoPlaneHypergraph_size]
    norm_num

/-- **Sharpness of `2 ≤ r` in `3 ≤ n(r)`** (under standard Lean axioms): for `r < 2`, we have
`¬ 3 ≤ erdosLovaszCoverNum r`. -/
theorem not_three_le_erdosLovaszCoverNum_of_lt_two {r : ℕ} (hr : r < 2) :
    ¬ 3 ≤ erdosLovaszCoverNum r := by
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · rw [erdosLovaszCoverNum_zero]
    omega
  · rw [erdosLovaszCoverNum_one]
    omega

/-- **Conditional extremal-function bounds** (under standard Lean axioms): from any real
constant `B` satisfying the finite Kahn bound for all `2 ≤ r`, we deduce `3 ≤ n(r) ≤ B * r` for
all `2 ≤ r` and `n(r) ≤ max B 1 * r` for all `r : ℕ`. -/
theorem erdosLovaszCoverNum_bounds_of_kahnBound {B : ℝ}
    (hKahn : ∀ r : ℕ, 2 ≤ r →
      ∃ (n : ℕ) (H : Hypergraph (Fin n)),
        H.IsUniform r ∧ E(H).Intersecting ∧ H.vertexCoverNum = (r : ℕ∞) ∧
          (H.size : ℝ) ≤ B * (r : ℝ)) :
    (∀ r : ℕ, 2 ≤ r →
      3 ≤ erdosLovaszCoverNum r ∧ (erdosLovaszCoverNum r : ℝ) ≤ B * (r : ℝ)) ∧
      (∀ r : ℕ, (erdosLovaszCoverNum r : ℝ) ≤ max B 1 * (r : ℝ)) := by
  have hge2 : ∀ r : ℕ, 2 ≤ r →
      3 ≤ erdosLovaszCoverNum r ∧ (erdosLovaszCoverNum r : ℝ) ≤ B * (r : ℝ) := by
    intro r hr
    obtain ⟨n, H, hunif, hinter, hcov, hsize⟩ := hKahn r hr
    have hmem_witness : H.size ∈ erdosLovaszRealizedSizes r := ⟨n, H, hunif, hinter, hcov, rfl⟩
    have hn_le : (erdosLovaszCoverNum r : ℝ) ≤ B * (r : ℝ) := by
      have hcast : (erdosLovaszCoverNum r : ℝ) ≤ (H.size : ℝ) :=
        Nat.cast_le.mpr (erdosLovaszCoverNum_le hmem_witness)
      exact hcast.trans hsize
    obtain ⟨m, Hmin, hunif_min, hinter_min, hcov_min, hsize_min⟩ :=
      erdosLovaszCoverNum_mem_erdosLovaszRealizedSizes r
    have hEfin : E(Hmin).Finite := Hmin.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(Hmin))
    have h3 : 3 ≤ erdosLovaszCoverNum r := by
      rw [← hsize_min]
      exact three_le_size_of_two_le hr hEfin hunif_min hinter_min hcov_min
    exact ⟨h3, hn_le⟩
  refine ⟨hge2, fun r ↦ ?_⟩
  by_cases hr2 : 2 ≤ r
  · exact (hge2 r hr2).right.trans
      (mul_le_mul_of_nonneg_right (le_max_left B 1) (Nat.cast_nonneg r))
  · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · simp
    · simp only [erdosLovaszCoverNum_one, Nat.cast_one, mul_one]
      exact le_max_right B 1

/-- **Conditional universe-polymorphic simple-hypergraph transport** (under standard Lean axioms):
lifting a finite Kahn witness at `2 ≤ r` to a hypergraph `H : Hypergraph V` in universe `u`. -/
theorem exists_isErdosLovaszExtremal_of_kahnBound {B : ℝ}
    (hKahn : ∀ r : ℕ, 2 ≤ r →
      ∃ (n : ℕ) (H : Hypergraph (Fin n)),
        H.IsUniform r ∧ E(H).Intersecting ∧ H.vertexCoverNum = (r : ℕ∞) ∧
          (H.size : ℝ) ≤ B * (r : ℝ)) :
    ∀ r : ℕ, 2 ≤ r →
      ∃ (V : Type u) (H : Hypergraph V),
        IsErdosLovaszExtremal H r ∧ (H.size : ℝ) ≤ B * (r : ℝ) := by
  intro r hr
  obtain ⟨n, H0, hunif, hinter, hcov, hsize⟩ := hKahn r hr
  have hmem : H0.size ∈ erdosLovaszRealizedSizes r := ⟨n, H0, hunif, hinter, hcov, rfl⟩
  obtain ⟨V, H, hExt, hEq⟩ := (mem_erdosLovaszRealizedSizes_iff_exists.{u}).mp hmem
  exact ⟨V, H, hExt, by simpa [hEq] using hsize⟩

/-- **Conditional universe-polymorphic `Combinatorics.UniformHypergraph` transport** (under
standard Lean axioms): lifting a finite Kahn witness at `2 ≤ r` to an intersecting
`Combinatorics.UniformHypergraph V r` on a finite type `V : Type u`. -/
theorem exists_uniformHypergraph_erdosLovasz_of_kahnBound {B : ℝ}
    (hKahn : ∀ r : ℕ, 2 ≤ r →
      ∃ (n : ℕ) (H : Hypergraph (Fin n)),
        H.IsUniform r ∧ E(H).Intersecting ∧ H.vertexCoverNum = (r : ℕ∞) ∧
          (H.size : ℝ) ≤ B * (r : ℝ)) :
    ∀ r : ℕ, 2 ≤ r →
      ∃ (V : Type u) (_ : Finite V) (_ : DecidableEq V)
          (H' : Combinatorics.UniformHypergraph V r),
        H'.edges.Intersecting ∧ H'.transversalNumber = r ∧
          (H'.edges.ncard : ℝ) ≤ B * (r : ℝ) := by
  intro r hr
  obtain ⟨V, H, hExt, hsize⟩ := exists_isErdosLovaszExtremal_of_kahnBound.{u} hKahn r hr
  obtain ⟨W, hWfin, hWdec, H', hinter, htau, hcard⟩ :=
    (exists_isErdosLovaszExtremal_iff_uniformHypergraph.{u} (by omega : 1 ≤ r)).mp
      ⟨V, H, hExt, rfl⟩
  exact ⟨W, hWfin, hWdec, H', hinter, htau, by simpa [hcard] using hsize⟩

end StandardLeanAxioms

section KahnPillar

/-- **Kahn's Theorem on the Erdős–Lovász Cover-Number Problem** (J. Kahn, *On a problem of
Erdős and Lovász. II. $n(r) = O(r)$*, *J. Amer. Math. Soc.* **7** (1994), no. 1, 125–143):
there exists a constant `B > 0` such that for every `r ≥ 2`, there exist `n : ℕ` and an
`r`-uniform intersecting hypergraph `H : Hypergraph (Fin n)` with `H.vertexCoverNum = (r : ℕ∞)` and
`(H.size : ℝ) ≤ B * (r : ℝ)`. -/
megatheorem kahn_erdosLovaszCover_fin :
    ∃ B : ℝ, 0 < B ∧
      ∀ r : ℕ, 2 ≤ r →
        ∃ (n : ℕ) (H : Hypergraph (Fin n)),
          H.IsUniform r ∧ E(H).Intersecting ∧ H.vertexCoverNum = (r : ℕ∞) ∧
            (H.size : ℝ) ≤ B * (r : ℝ)

/-- **Kahn's linear upper bound for `erdosLovaszCoverNum`**: there exists `B > 0` such that
`3 ≤ erdosLovaszCoverNum r ≤ B * r` for all `2 ≤ r`, and with `B' := max B 1 > 0` we have
`erdosLovaszCoverNum r ≤ B' * r` for all `r : ℕ`. -/
@[megatheorem_corollary]
theorem kahn_erdosLovaszCoverNum_bound :
    ∃ B : ℝ, 0 < B ∧
      (∀ r : ℕ, 2 ≤ r →
        3 ≤ erdosLovaszCoverNum r ∧ (erdosLovaszCoverNum r : ℝ) ≤ B * (r : ℝ)) ∧
      (∃ B' : ℝ, 0 < B' ∧ ∀ r : ℕ, (erdosLovaszCoverNum r : ℝ) ≤ B' * (r : ℝ)) := by
  obtain ⟨B, hB, hKahn⟩ := kahn_erdosLovaszCover_fin
  obtain ⟨hge2, hall⟩ := erdosLovaszCoverNum_bounds_of_kahnBound hKahn
  exact ⟨B, hB, hge2, max B 1, lt_max_of_lt_left hB, hall⟩

/-- **Universe-polymorphic simple-hypergraph formulation of Kahn's theorem**: there exists `B > 0`
such that for every `2 ≤ r`, some `V : Type u` and `H : Hypergraph V` satisfy
`IsErdosLovaszExtremal H r` and `(H.size : ℝ) ≤ B * (r : ℝ)`. -/
@[megatheorem_corollary]
theorem kahn_erdosLovaszCover_polymorphic :
    ∃ B : ℝ, 0 < B ∧
      ∀ r : ℕ, 2 ≤ r →
        ∃ (V : Type u) (H : Hypergraph V),
          IsErdosLovaszExtremal H r ∧ (H.size : ℝ) ≤ B * (r : ℝ) := by
  obtain ⟨B, hB, hKahn⟩ := kahn_erdosLovaszCover_fin
  exact ⟨B, hB, exists_isErdosLovaszExtremal_of_kahnBound.{u} hKahn⟩

/-- **Universe-polymorphic `Combinatorics.UniformHypergraph` formulation of Kahn's theorem**: there
exists `B > 0` such that for every `2 ≤ r`, some finite type `V : Type u` and `H' :
Combinatorics.UniformHypergraph V r` satisfy `H'.edges.Intersecting`, `H'.transversalNumber = r`,
and `(H'.edges.ncard : ℝ) ≤ B * (r : ℝ)`. -/
@[megatheorem_corollary]
theorem kahn_erdosLovaszCover_uniformHypergraph :
    ∃ B : ℝ, 0 < B ∧
      ∀ r : ℕ, 2 ≤ r →
        ∃ (V : Type u) (_ : Finite V) (_ : DecidableEq V)
            (H' : Combinatorics.UniformHypergraph V r),
          H'.edges.Intersecting ∧ H'.transversalNumber = r ∧
            (H'.edges.ncard : ℝ) ≤ B * (r : ℝ) := by
  obtain ⟨B, hB, hKahn⟩ := kahn_erdosLovaszCover_fin
  exact ⟨B, hB, exists_uniformHypergraph_erdosLovasz_of_kahnBound.{u} hKahn⟩

/-- **Unified Kahn cover-number corollaries**: for a single constant `B > 0`, establishes the
`erdosLovaszCoverNum` bounds (both `2 ≤ r` and `r : ℕ`), the universe-polymorphic `Hypergraph`
formulation, and the universe-polymorphic `Combinatorics.UniformHypergraph` formulation. -/
@[megatheorem_corollary]
theorem kahn_erdosLovaszCover_corollaries :
    ∃ B : ℝ, 0 < B ∧
      (∀ r : ℕ, 2 ≤ r →
        3 ≤ erdosLovaszCoverNum r ∧ (erdosLovaszCoverNum r : ℝ) ≤ B * (r : ℝ)) ∧
      (∀ r : ℕ, (erdosLovaszCoverNum r : ℝ) ≤ max B 1 * (r : ℝ)) ∧
      (∀ r : ℕ, 2 ≤ r →
        ∃ (V : Type u) (H : Hypergraph V),
          IsErdosLovaszExtremal H r ∧ (H.size : ℝ) ≤ B * (r : ℝ)) ∧
      (∀ r : ℕ, 2 ≤ r →
        ∃ (V : Type u) (_ : Finite V) (_ : DecidableEq V)
            (H' : Combinatorics.UniformHypergraph V r),
          H'.edges.Intersecting ∧ H'.transversalNumber = r ∧
            (H'.edges.ncard : ℝ) ≤ B * (r : ℝ)) := by
  obtain ⟨B, hB, hKahn⟩ := kahn_erdosLovaszCover_fin
  obtain ⟨hge2, hall⟩ := erdosLovaszCoverNum_bounds_of_kahnBound hKahn
  exact ⟨B, hB, hge2, hall,
    exists_isErdosLovaszExtremal_of_kahnBound.{u} hKahn,
    exists_uniformHypergraph_erdosLovasz_of_kahnBound.{u} hKahn⟩

end KahnPillar

end PaperLib.Combinatorics.Hypergraph

end
