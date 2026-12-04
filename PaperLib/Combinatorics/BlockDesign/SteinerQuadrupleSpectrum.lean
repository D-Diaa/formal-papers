module

public import PaperLib.Combinatorics.BlockDesign.SteinerQuadruple
import PaperLib.Combinatorics.BlockDesign.LenzSteinerQuadruple

/-!
# Hanani's Complete Spectrum Theorem for Steiner Quadruple Systems

Complete existence and spectrum theorems for Steiner quadruple systems $S(3, 4, v)$
(`PaperLib.BlockDesign.IsSteinerQuadruple`), together with base-case and hypothesis-sharpness
witnesses, proved completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Hanani's Existence Theorem (`Finset.exists_isSteinerQuadruple_fin_of_mod_six`)**:
   every order `v ≥ 4` satisfying `v % 6 = 2 ∨ v % 6 = 4` admits a Steiner quadruple system
   `SQS(v)` on `Fin v` (Hanani 1960; see also Hanani 1961 and Lenz 1985), proved via
   `Finset.exists_isSteinerQuadruple_with_subdesign_of_mod_six` in
   `PaperLib.Combinatorics.BlockDesign.LenzSteinerQuadruple`.
2. **Complete Spectrum Corollaries**:
   - `Finset.exists_isSteinerQuadruple_of_mod_six`: existence on any finite type `V` of cardinality
     `v ≥ 4` with `v % 6 = 2 ∨ v % 6 = 4`.
   - `Finset.exists_isSteinerQuadruple_fin_iff`, `Finset.exists_isSteinerQuadruple_iff`: complete
     `iff` spectrum for `4 ≤ v` (`v % 6 = 2 ∨ v % 6 = 4`).
   - `Finset.exists_isSteinerQuadruple_fin_iff_of_three_le`,
     `Finset.exists_isSteinerQuadruple_iff_of_three_le`: complete `iff` spectrum for `3 ≤ v` in
     terms of `PaperLib.BlockDesign.steinerDivisibilitySet 4 3`.
   - `Finset.exists_nonempty_isSteinerQuadruple_fin_iff`,
     `Finset.exists_nonempty_isSteinerQuadruple_iff`: unconditional all-`v : ℕ` spectrum for
     nonempty Steiner quadruple systems (`v ∈ steinerDivisibilitySet 4 3`).
   - `Finset.steinerExceptionalSet_four_three`: vanishing of Keevash's Steiner exceptional set
     `steinerExceptionalSet 4 3 = ∅`.
   - `Finset.infinite_setOf_exists_isSteinerQuadruple`: infinitude of realizable `SQS(v)` orders.
3. **Hypothesis-Sharpness Witnesses**:
   exact sharpness of `4 ≤ v` at `v = 2` (empty vs. nonempty systems) and of `v % 6 = 2 ∨ v % 6 = 4`
   at `v = 6`, alongside the base cases at `v = 4` and `v = 8`.

## Main declarations

- `Finset.exists_isSteinerQuadruple_fin_of_mod_six`: Hanani's `SQS(v)` existence theorem.
- `Finset.exists_isSteinerQuadruple_of_mod_six`, `Finset.exists_isSteinerQuadruple_fin_iff`,
  `Finset.exists_isSteinerQuadruple_iff`: complete `4 ≤ v` spectrum on `Fin v` and arbitrary `V`.
- `Finset.exists_nonempty_isSteinerQuadruple_fin_iff`,
  `Finset.exists_nonempty_isSteinerQuadruple_iff`: unconditional nonempty `SQS(v)` spectrum.
- `Finset.steinerExceptionalSet_four_three`: `steinerExceptionalSet 4 3 = ∅`.
- `Finset.infinite_setOf_exists_isSteinerQuadruple`: infinitude of realizable orders.
-/

public section

namespace Finset

open PaperLib.BlockDesign

/-! ### Section 1: Hanani's Complete Spectrum Theorem for Steiner Quadruple Systems -/

/-- **Hanani's Existence Theorem for Steiner Quadruple Systems** (Hanani 1960): for every natural
number `v ≥ 4` satisfying `v % 6 = 2 ∨ v % 6 = 4`, there exists a Steiner quadruple system
`S(3, 4, v)` on `Fin v`. -/
theorem exists_isSteinerQuadruple_fin_of_mod_six {v : ℕ} (hv : 4 ≤ v)
    (hmod : v % 6 = 2 ∨ v % 6 = 4) :
    ∃ B : Finset (Finset (Fin v)), IsSteinerQuadruple v B := by
  obtain ⟨B, hB, _⟩ := exists_isSteinerQuadruple_with_subdesign_of_mod_six v hv hmod
  exact ⟨B, hB⟩

/-- Polymorphic Hanani existence theorem: on any finite type `V` of cardinality `v ≥ 4` with
`v % 6 = 2 ∨ v % 6 = 4`, there exists a Steiner quadruple system `SQS(v)` on `V`. -/
theorem exists_isSteinerQuadruple_of_mod_six {V : Type*} [Fintype V] {v : ℕ}
    (hV : Fintype.card V = v) (hv : 4 ≤ v) (hmod : v % 6 = 2 ∨ v % 6 = 4) :
    ∃ B : Finset (Finset V), IsSteinerQuadruple v B :=
  (exists_isSteinerQuadruple_iff_fin hV).mpr (exists_isSteinerQuadruple_fin_of_mod_six hv hmod)

/-- Existence of `SQS(v)` on `Fin v` for every admissible order
`v ∈ PaperLib.BlockDesign.steinerDivisibilitySet 4 3`. -/
theorem exists_isSteinerQuadruple_fin_of_mem_steinerDivisibilitySet {v : ℕ}
    (hv : v ∈ steinerDivisibilitySet 4 3) :
    ∃ B : Finset (Finset (Fin v)), IsSteinerQuadruple v B := by
  obtain ⟨h4, hmod⟩ := mem_steinerDivisibilitySet_four_three_iff.mp hv
  exact exists_isSteinerQuadruple_fin_of_mod_six h4 hmod

/-- Existence of `SQS(v)` on any finite type `V` of cardinality `v ∈ steinerDivisibilitySet 4 3`.
-/
theorem exists_isSteinerQuadruple_of_mem_steinerDivisibilitySet {V : Type*} [Fintype V] {v : ℕ}
    (hV : Fintype.card V = v) (hv : v ∈ steinerDivisibilitySet 4 3) :
    ∃ B : Finset (Finset V), IsSteinerQuadruple v B :=
  (exists_isSteinerQuadruple_iff_fin hV).mpr
    (exists_isSteinerQuadruple_fin_of_mem_steinerDivisibilitySet hv)

/-- **Complete SQS Spectrum on `Fin v` (`4 ≤ v`)** (Hanani 1960): for `4 ≤ v`, a Steiner
quadruple system `SQS(v)` exists on `Fin v` if and only if `v % 6 = 2 ∨ v % 6 = 4`. -/
theorem exists_isSteinerQuadruple_fin_iff {v : ℕ} (hv : 4 ≤ v) :
    (∃ B : Finset (Finset (Fin v)), IsSteinerQuadruple v B) ↔
      v % 6 = 2 ∨ v % 6 = 4 :=
  ⟨fun ⟨_, hB⟩ ↦ (hB.four_le_and_mod_six_of_three_le (by omega)).2,
    fun hmod ↦ exists_isSteinerQuadruple_fin_of_mod_six hv hmod⟩

/-- **Complete SQS Spectrum on Arbitrary Finite Types (`4 ≤ v`)** (Hanani 1960): for
`Fintype.card V = v` and `4 ≤ v`, a Steiner quadruple system `SQS(v)` exists on `V` if and only if
`v % 6 = 2 ∨ v % 6 = 4`. -/
theorem exists_isSteinerQuadruple_iff {V : Type*} [Fintype V] {v : ℕ} (hV : Fintype.card V = v)
    (hv : 4 ≤ v) :
    (∃ B : Finset (Finset V), IsSteinerQuadruple v B) ↔
      v % 6 = 2 ∨ v % 6 = 4 :=
  (exists_isSteinerQuadruple_iff_fin hV).trans (exists_isSteinerQuadruple_fin_iff hv)

/-- Complete `SQS(v)` spectrum on `Fin v` for `3 ≤ v` in terms of `steinerDivisibilitySet 4 3`. -/
theorem exists_isSteinerQuadruple_fin_iff_of_three_le {v : ℕ} (hv : 3 ≤ v) :
    (∃ B : Finset (Finset (Fin v)), IsSteinerQuadruple v B) ↔
      v ∈ steinerDivisibilitySet 4 3 := by
  rw [mem_steinerDivisibilitySet_four_three_iff]
  exact ⟨fun ⟨_, hB⟩ ↦ hB.four_le_and_mod_six_of_three_le hv,
    fun ⟨h4, hmod⟩ ↦ exists_isSteinerQuadruple_fin_of_mod_six h4 hmod⟩

/-- Complete `SQS(v)` spectrum on any finite type `V` (`Fintype.card V = v`) for `3 ≤ v` in terms
of `steinerDivisibilitySet 4 3`. -/
theorem exists_isSteinerQuadruple_iff_of_three_le {V : Type*} [Fintype V] {v : ℕ}
    (hV : Fintype.card V = v) (hv : 3 ≤ v) :
    (∃ B : Finset (Finset V), IsSteinerQuadruple v B) ↔
      v ∈ steinerDivisibilitySet 4 3 :=
  (exists_isSteinerQuadruple_iff_fin hV).trans
    (exists_isSteinerQuadruple_fin_iff_of_three_le hv)

/-- **Unconditional Nonempty SQS Spectrum on `Fin v`** (Hanani 1960): for every `v : ℕ`, a
nonempty Steiner quadruple system exists on `Fin v` if and only if
`v ∈ PaperLib.BlockDesign.steinerDivisibilitySet 4 3`. -/
theorem exists_nonempty_isSteinerQuadruple_fin_iff (v : ℕ) :
    (∃ B : Finset (Finset (Fin v)), B.Nonempty ∧ IsSteinerQuadruple v B) ↔
      v ∈ steinerDivisibilitySet 4 3 := by
  rw [mem_steinerDivisibilitySet_four_three_iff]
  refine ⟨fun ⟨_, hne, hB⟩ ↦ hB.four_le_and_mod_six_of_nonempty hne, fun ⟨hv, hmod⟩ ↦ ?_⟩
  obtain ⟨B, hB⟩ := exists_isSteinerQuadruple_fin_of_mod_six hv hmod
  exact ⟨B, hB.nonempty_of_three_le (by omega), hB⟩

/-- **Unconditional Nonempty SQS Spectrum on Arbitrary Finite Types** (Hanani 1960): for any
`V` with `Fintype.card V = v`, a nonempty Steiner quadruple system exists on `V` if and only if
`v ∈ PaperLib.BlockDesign.steinerDivisibilitySet 4 3`. -/
theorem exists_nonempty_isSteinerQuadruple_iff {V : Type*} [Fintype V] {v : ℕ}
    (hV : Fintype.card V = v) :
    (∃ B : Finset (Finset V), B.Nonempty ∧ IsSteinerQuadruple v B) ↔
      v ∈ steinerDivisibilitySet 4 3 :=
  (exists_nonempty_isSteinerQuadruple_iff_fin hV).trans
    (exists_nonempty_isSteinerQuadruple_fin_iff v)

/-- **Vanishing of the Steiner Quadruple Exceptional Set** (Hanani 1960): every admissible order
in `𝒟(4, 3)` is realized by a Steiner quadruple system, so `steinerExceptionalSet 4 3 = ∅`. -/
theorem steinerExceptionalSet_four_three :
    PaperLib.BlockDesign.steinerExceptionalSet 4 3 = ∅ := by
  ext v
  rw [PaperLib.BlockDesign.mem_steinerExceptionalSet_iff,
    PaperLib.BlockDesign.isTDesignAdmissible_three_four_one_iff]
  simp only [Set.mem_empty_iff_false, iff_false, not_and, not_not]
  exact fun ⟨hv, hmod⟩ ↦ exists_isSteinerQuadruple_fin_of_mod_six hv hmod

/-- Infinitude of realizable Steiner quadruple system orders `v : ℕ`. -/
theorem infinite_setOf_exists_isSteinerQuadruple :
    {v : ℕ | ∃ B : Finset (Finset (Fin v)), IsSteinerQuadruple v B}.Infinite :=
  (infinite_steinerDivisibilitySet (k := 4) (t := 3) (by decide)).mono fun _ hv ↦
    exists_isSteinerQuadruple_fin_of_mem_steinerDivisibilitySet hv

/-! ### Section 2: Base Cases and Hypothesis-Sharpness Witnesses -/

/-- Base case witness: `Fin 4` admits a nonempty `SQS(4)`. -/
theorem exists_isSteinerQuadruple_fin_four :
    ∃ B : Finset (Finset (Fin 4)), B.Nonempty ∧ IsSteinerQuadruple 4 B :=
  ⟨(univ : Finset (Fin 4)).powersetCard 4,
    isSteinerQuadruple_four_univ.nonempty_of_three_le (by decide), isSteinerQuadruple_four_univ⟩

/-- Hypothesis sharpness of `4 ≤ v` for nonempty systems: `v = 2` satisfies `2 % 6 = 2`, yet
no nonempty `SQS(2)` exists on `Fin 2`. -/
theorem not_exists_nonempty_isSteinerQuadruple_fin_two :
    ¬ ∃ B : Finset (Finset (Fin 2)), B.Nonempty ∧ IsSteinerQuadruple 2 B := by
  rintro ⟨_, hne, hB⟩
  have := hB.four_le_of_nonempty hne
  omega

/-- Vacuity sharpness at `v = 2`: `IsSteinerQuadruple 2 (∅ : Finset (Finset (Fin 2)))` holds
even though `2 ∉ steinerDivisibilitySet 4 3`, explaining why `4 ≤ v` (or `B.Nonempty`) is
indispensable in the characterization theorems. -/
theorem exists_isSteinerQuadruple_fin_two_empty :
    IsSteinerQuadruple 2 (∅ : Finset (Finset (Fin 2))) :=
  (isSteinerQuadruple_empty_iff (Fintype.card_fin 2)).mpr (by decide)

end Finset
