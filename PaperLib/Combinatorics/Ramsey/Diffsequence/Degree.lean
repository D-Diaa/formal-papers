module

public import PaperLib.Combinatorics.Ramsey.Diffsequence.Basic
public import PaperLib.Combinatorics.Ramsey.Diffsequence.Criteria
public import Mathlib.Data.ENat.Lattice

import PaperLib.Combinatorics.Ramsey.Diffsequence.Compactness
import PaperLib.Combinatorics.Ramsey.Diffsequence.DoublingChain

/-!
# Degree of Accessibility in Extended and Ordinary Natural Numbers

This module introduces full accessibility and the degree of accessibility of a difference set
`D : Set ℕ`, both as an exact invariant in `ℕ∞` and as its `.toNat` projection in `ℕ`:

1. **Full accessibility (`PaperLib.Combinatorics.IsFullyAccessible`)**: the predicate `∀ r : ℕ,
   IsAccessible D r`, together with monotonicity in `D`, positive-gap invariance
   `D ∩ Set.Ioi 0`, and the compactness characterization
   `isFullyAccessible_iff_forall_nonempty_diffseqRamseySet` via `diffseqRamseySet D k r`.
2. **Extended-natural degree of accessibility
   (`PaperLib.Combinatorics.degreeOfAccessibilityENat`)**:
   defined as `⨆ (r : ℕ) (_ : IsAccessible D r), (r : ℕ∞)`. Because `IsAccessible D 0` holds
   unconditionally and `IsAccessible` is downward closed in `r`, every finite threshold satisfies
   `(r : ℕ∞) ≤ degreeOfAccessibilityENat D ↔ IsAccessible D r`, yielding characterizations of
   `< (r : ℕ∞)`, `≤ (r : ℕ∞)`, `= (r : ℕ∞)`, `= ⊤` (`↔ IsFullyAccessible D`), monotonicity in
   `D`, positive-gap invariance, and upper bounds from empty Ramsey threshold sets.
3. **Ordinary natural-number degree (`PaperLib.Combinatorics.degreeOfAccessibility`)**: defined as
   `(degreeOfAccessibilityENat D).toNat`. Since `(⊤ : ℕ∞).toNat = 0`, all bridge, monotonicity,
   and lower-bound equivalences carry explicit `¬ IsFullyAccessible D` or `¬ IsAccessible D _`
   guards, alongside `degreeOfAccessibility_eq_zero_of_isFullyAccessible`.
4. **Concrete evaluations and benchmarks**: exact degree computations for `Disjoint D (Set.Ioi 0)`
   and `∅` (`0`), the positive-gap threshold
   `1 ≤ degreeOfAccessibilityENat D ↔ (D ∩ Set.Ioi 0).Nonempty`, `{1}` (`1`), `powerDiffSet 2`
   (`2`), `powerDiffSet n` for `n ≠ 2` (`1`), and full accessibility (`degree = ⊤`) for
   `multiplesDiffSet m` (`1 ≤ m`) and `posDiffSet T` (`T ⊆ Set.Ici 1` infinite), together with
   sharpness counterexamples at the boundary cases.

## Main declarations

- `PaperLib.Combinatorics.IsFullyAccessible`, `PaperLib.Combinatorics.isFullyAccessible_def`,
  `PaperLib.Combinatorics.isFullyAccessible_iff`,
  `PaperLib.Combinatorics.IsFullyAccessible.isAccessible`,
  `PaperLib.Combinatorics.IsFullyAccessible.mono_diff`,
  `PaperLib.Combinatorics.isFullyAccessible_inter_Ioi_iff`,
  `PaperLib.Combinatorics.isFullyAccessible_iff_forall_nonempty_diffseqRamseySet`.
- `PaperLib.Combinatorics.degreeOfAccessibilityENat`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_def`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_inter_Ioi`,
  `PaperLib.Combinatorics.coe_le_degreeOfAccessibilityENat_iff`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_lt_coe_iff`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_eq_top_iff`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_ne_top_iff`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_lt_top_iff`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_eq_coe_iff`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_le_coe_iff`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_eq_zero_iff`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_mono_diff`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_lt_of_not_isAccessible`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_le_pred_of_not_isAccessible`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_le_pred_of_diffseqRamseySet_eq_empty`.
- `PaperLib.Combinatorics.degreeOfAccessibility`,
  `PaperLib.Combinatorics.degreeOfAccessibility_def`,
  `PaperLib.Combinatorics.degreeOfAccessibility_inter_Ioi`,
  `PaperLib.Combinatorics.degreeOfAccessibility_eq_zero_of_isFullyAccessible`,
  `PaperLib.Combinatorics.coe_degreeOfAccessibility`,
  `PaperLib.Combinatorics.degreeOfAccessibility_eq_iff`,
  `PaperLib.Combinatorics.le_degreeOfAccessibility_iff`,
  `PaperLib.Combinatorics.degreeOfAccessibility_lt_iff`,
  `PaperLib.Combinatorics.degreeOfAccessibility_le_iff`,
  `PaperLib.Combinatorics.degreeOfAccessibility_mono_diff`,
  `PaperLib.Combinatorics.degreeOfAccessibility_le_of_not_isAccessible`,
  `PaperLib.Combinatorics.degreeOfAccessibility_eq_of_isAccessible`,
  `PaperLib.Combinatorics.degreeOfAccessibility_le_pred_of_not_isAccessible`,
  `PaperLib.Combinatorics.degreeOfAccessibility_le_pred_of_diffseqRamseySet_eq_empty`.
- `PaperLib.Combinatorics.degreeOfAccessibilityENat_of_disjoint_Ioi`,
  `PaperLib.Combinatorics.degreeOfAccessibility_of_disjoint_Ioi`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_empty`,
  `PaperLib.Combinatorics.degreeOfAccessibility_empty`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_one_le_iff`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_singleton_one`,
  `PaperLib.Combinatorics.degreeOfAccessibility_singleton_one`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_powerDiffSet_two`,
  `PaperLib.Combinatorics.degreeOfAccessibility_powerDiffSet_two`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_powerDiffSet_of_ne_two`,
  `PaperLib.Combinatorics.degreeOfAccessibility_powerDiffSet_of_ne_two`,
  `PaperLib.Combinatorics.isFullyAccessible_multiplesDiffSet`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_multiplesDiffSet`,
  `PaperLib.Combinatorics.not_isFullyAccessible_multiplesDiffSet_zero`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_multiplesDiffSet_zero`,
  `PaperLib.Combinatorics.isFullyAccessible_posDiffSet`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_posDiffSet`,
  `PaperLib.Combinatorics.not_isFullyAccessible_posDiffSet_singleton`,
  `PaperLib.Combinatorics.degreeOfAccessibilityENat_posDiffSet_singleton`.
## References

* B. M. Landman and A. Robertson, *Ramsey Theory on the Integers*, Student Mathematical Library,
  Vol. 24, American Mathematical Society, 2003, doi:10.1090/stml/024.
* T. C. Brown, R. L. Graham, and B. M. Landman, *On the set of common differences in van der
  Waerden's theorem on arithmetic progressions*, Canad. Math. Bull. 42 (1999), no. 1, 25–36,
  doi:10.4153/cmb-1999-003-9.
* B. M. Landman and A. Robertson, *Avoiding monochromatic sequences with special gaps*, SIAM J.
  Discrete Math. 21 (2007), no. 3, 794–801, doi:10.1137/s0895480103422196.
-/

public section

namespace PaperLib.Combinatorics

/-! ### 1. Full Accessibility -/

section FullAccessibility

/-- A difference set `D : Set ℕ` is fully accessible if it is `r`-accessible for every
`r : ℕ`. -/
def IsFullyAccessible (D : Set ℕ) : Prop :=
  ∀ r : ℕ, IsAccessible D r

/-- Definitional equality for `PaperLib.Combinatorics.IsFullyAccessible`. -/
theorem isFullyAccessible_def (D : Set ℕ) :
    IsFullyAccessible D = (∀ r : ℕ, IsAccessible D r) := by rfl

/-- Unfolding equivalence for `PaperLib.Combinatorics.IsFullyAccessible`. -/
@[grind =] theorem isFullyAccessible_iff {D : Set ℕ} :
    IsFullyAccessible D ↔ ∀ r : ℕ, IsAccessible D r := by exact Iff.rfl

/-- Extracting `r`-accessibility from `PaperLib.Combinatorics.IsFullyAccessible`. -/
theorem IsFullyAccessible.isAccessible {D : Set ℕ} (h : IsFullyAccessible D) (r : ℕ) :
    IsAccessible D r := h r

/-- Enlarging the difference set `D` preserves `PaperLib.Combinatorics.IsFullyAccessible`. -/
theorem IsFullyAccessible.mono_diff {D₁ D₂ : Set ℕ} (hD : D₁ ⊆ D₂)
    (h : IsFullyAccessible D₁) : IsFullyAccessible D₂ :=
  fun r ↦ (h r).mono_diff hD

/-- Removing `0` from `D` does not affect `PaperLib.Combinatorics.IsFullyAccessible`. -/
theorem isFullyAccessible_inter_Ioi_iff {D : Set ℕ} :
    IsFullyAccessible (D ∩ Set.Ioi 0) ↔ IsFullyAccessible D := by
  simp only [isFullyAccessible_iff, isAccessible_inter_Ioi_iff]

/-- Compactness characterization of full accessibility: `D` is fully accessible if and only if
`diffseqRamseySet D k r` is nonempty for all `k, r : ℕ`. -/
theorem isFullyAccessible_iff_forall_nonempty_diffseqRamseySet {D : Set ℕ} :
    IsFullyAccessible D ↔ ∀ k r : ℕ, (diffseqRamseySet D k r).Nonempty := by
  simp only [isFullyAccessible_iff, isAccessible_iff_forall_nonempty_diffseqRamseySet]
  exact ⟨fun h k r ↦ h r k, fun h r k ↦ h k r⟩

end FullAccessibility

/-! ### 2. Extended-Natural Degree of Accessibility -/

section DegreeENat

/-- The degree of accessibility of `D : Set ℕ` in `ℕ∞`, defined as the supremum over all
`r : ℕ` for which `D` is `r`-accessible. -/
noncomputable def degreeOfAccessibilityENat (D : Set ℕ) : ℕ∞ :=
  ⨆ (r : ℕ) (_ : IsAccessible D r), (r : ℕ∞)

/-- Definitional equality for `PaperLib.Combinatorics.degreeOfAccessibilityENat`. -/
theorem degreeOfAccessibilityENat_def (D : Set ℕ) :
    degreeOfAccessibilityENat D = ⨆ (r : ℕ) (_ : IsAccessible D r), (r : ℕ∞) := by rfl

/-- Removing `0` from `D` does not change `PaperLib.Combinatorics.degreeOfAccessibilityENat`. -/
theorem degreeOfAccessibilityENat_inter_Ioi (D : Set ℕ) :
    degreeOfAccessibilityENat (D ∩ Set.Ioi 0) = degreeOfAccessibilityENat D := by
  simp only [degreeOfAccessibilityENat_def, isAccessible_inter_Ioi_iff]

/-- Lower-bound characterization `(r : ℕ∞) ≤ degreeOfAccessibilityENat D ↔ IsAccessible D r`. -/
@[simp, grind =] theorem coe_le_degreeOfAccessibilityENat_iff {D : Set ℕ} {r : ℕ} :
    (r : ℕ∞) ≤ degreeOfAccessibilityENat D ↔ IsAccessible D r := by
  refine ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun hr0 ↦ hnot (hr0 ▸ isAccessible_zero D)
    have hbound : degreeOfAccessibilityENat D ≤ (m : ℕ∞) := by
      refine iSup₂_le fun s hs ↦ ?_
      have hslt : s < m + 1 := by
        by_contra hge
        exact hnot (hs.mono_colors (Nat.le_of_not_lt hge))
      exact ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp hslt)
    have hcontr : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := le_trans hle hbound
    rw [ENat.natCast_le_natCast] at hcontr
    omega
  · exact le_iSup₂ (f := fun s (_ : IsAccessible D s) ↦ (s : ℕ∞)) r h

/-- Strict upper-bound characterization `degreeOfAccessibilityENat D < (r : ℕ∞) ↔
¬ IsAccessible D r`. -/
theorem degreeOfAccessibilityENat_lt_coe_iff {D : Set ℕ} {r : ℕ} :
    degreeOfAccessibilityENat D < (r : ℕ∞) ↔ ¬ IsAccessible D r := by
  rw [← not_le, coe_le_degreeOfAccessibilityENat_iff]

/-- Infinite degree characterization `degreeOfAccessibilityENat D = ⊤ ↔ IsFullyAccessible D`. -/
@[simp, grind =] theorem degreeOfAccessibilityENat_eq_top_iff {D : Set ℕ} :
    degreeOfAccessibilityENat D = ⊤ ↔ IsFullyAccessible D := by
  rw [ENat.eq_top_iff_forall_ge]
  simp only [coe_le_degreeOfAccessibilityENat_iff, isFullyAccessible_iff]

/-- Finiteness characterization `degreeOfAccessibilityENat D ≠ ⊤ ↔ ¬ IsFullyAccessible D`. -/
theorem degreeOfAccessibilityENat_ne_top_iff {D : Set ℕ} :
    degreeOfAccessibilityENat D ≠ ⊤ ↔ ¬ IsFullyAccessible D :=
  degreeOfAccessibilityENat_eq_top_iff.not

/-- Order finiteness characterization `degreeOfAccessibilityENat D < ⊤ ↔ ¬ IsFullyAccessible D`. -/
theorem degreeOfAccessibilityENat_lt_top_iff {D : Set ℕ} :
    degreeOfAccessibilityENat D < ⊤ ↔ ¬ IsFullyAccessible D := by
  rw [lt_top_iff_ne_top, degreeOfAccessibilityENat_ne_top_iff]

/-- Upper-bound characterization `degreeOfAccessibilityENat D ≤ (r : ℕ∞) ↔
¬ IsAccessible D (r + 1)`. -/
theorem degreeOfAccessibilityENat_le_coe_iff {D : Set ℕ} {r : ℕ} :
    degreeOfAccessibilityENat D ≤ (r : ℕ∞) ↔ ¬ IsAccessible D (r + 1) := by
  refine ⟨fun hle hacc ↦ ?_, fun hnot ↦ iSup₂_le fun s hs ↦ ?_⟩
  · have h1 : ((r + 1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) :=
      le_trans (coe_le_degreeOfAccessibilityENat_iff.mpr hacc) hle
    rw [ENat.natCast_le_natCast] at h1
    omega
  · have hsle : s ≤ r := by
      by_contra hgt
      exact hnot (hs.mono_colors (by omega))
    exact ENat.natCast_le_natCast.mpr hsle

/-- Exact finite-degree characterization `degreeOfAccessibilityENat D = (r : ℕ∞) ↔
IsAccessible D r ∧ ¬ IsAccessible D (r + 1)`. -/
theorem degreeOfAccessibilityENat_eq_coe_iff {D : Set ℕ} {r : ℕ} :
    degreeOfAccessibilityENat D = (r : ℕ∞) ↔ IsAccessible D r ∧ ¬ IsAccessible D (r + 1) := by
  rw [le_antisymm_iff, and_comm, coe_le_degreeOfAccessibilityENat_iff,
    degreeOfAccessibilityENat_le_coe_iff]

/-- Zero-degree characterization: `degreeOfAccessibilityENat D = 0 ↔ Disjoint D (Set.Ioi 0)`. -/
theorem degreeOfAccessibilityENat_eq_zero_iff {D : Set ℕ} :
    degreeOfAccessibilityENat D = 0 ↔ Disjoint D (Set.Ioi 0) := by
  rw [← ENat.natCast_zero, degreeOfAccessibilityENat_eq_coe_iff, Nat.zero_add,
    isAccessible_one_iff, Set.not_nonempty_iff_eq_empty, Set.disjoint_iff_inter_eq_empty]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isAccessible_zero D, h⟩⟩

/-- Enlarging `D` monotonically increases `PaperLib.Combinatorics.degreeOfAccessibilityENat`. -/
theorem degreeOfAccessibilityENat_mono_diff {D₁ D₂ : Set ℕ} (hD : D₁ ⊆ D₂) :
    degreeOfAccessibilityENat D₁ ≤ degreeOfAccessibilityENat D₂ :=
  iSup₂_le fun _ hr ↦ coe_le_degreeOfAccessibilityENat_iff.mpr (hr.mono_diff hD)

/-- Strict upper bound on `PaperLib.Combinatorics.degreeOfAccessibilityENat` from failure of
`r`-accessibility. -/
theorem degreeOfAccessibilityENat_lt_of_not_isAccessible {D : Set ℕ} {r : ℕ}
    (h : ¬ IsAccessible D r) : degreeOfAccessibilityENat D < (r : ℕ∞) :=
  degreeOfAccessibilityENat_lt_coe_iff.mpr h

/-- Guarded predecessor upper bound `degreeOfAccessibilityENat D ≤ ((r - 1 : ℕ) : ℕ∞)` from
`1 ≤ r` and failure of `r`-accessibility. -/
theorem degreeOfAccessibilityENat_le_pred_of_not_isAccessible {D : Set ℕ} {r : ℕ}
    (hr : 1 ≤ r) (h : ¬ IsAccessible D r) :
    degreeOfAccessibilityENat D ≤ ((r - 1 : ℕ) : ℕ∞) := by
  rw [degreeOfAccessibilityENat_le_coe_iff]
  have hr_eq : r - 1 + 1 = r := by omega
  rwa [hr_eq]

/-- Guarded predecessor upper bound `degreeOfAccessibilityENat D ≤ ((r - 1 : ℕ) : ℕ∞)` when
`1 ≤ r` and `diffseqRamseySet D k r = ∅`. -/
theorem degreeOfAccessibilityENat_le_pred_of_diffseqRamseySet_eq_empty {D : Set ℕ} {k r : ℕ}
    (hr : 1 ≤ r) (hemp : diffseqRamseySet D k r = ∅) :
    degreeOfAccessibilityENat D ≤ ((r - 1 : ℕ) : ℕ∞) := by
  refine degreeOfAccessibilityENat_le_pred_of_not_isAccessible hr fun hacc ↦ ?_
  have hne := hacc.nonempty_diffseqRamseySet k
  rw [hemp] at hne
  simp at hne

end DegreeENat

/-! ### 3. Ordinary Natural-Number Degree and Guarded Bridges -/

section DegreeNat

/-- The `.toNat` projection of `PaperLib.Combinatorics.degreeOfAccessibilityENat D` to `ℕ`. Note
that
`(⊤ : ℕ∞).toNat = 0`, so inequalities and exact-value bridges require `¬ IsFullyAccessible D` or
an explicit failure `¬ IsAccessible D _`. -/
noncomputable def degreeOfAccessibility (D : Set ℕ) : ℕ :=
  (degreeOfAccessibilityENat D).toNat

/-- Definitional equality for `PaperLib.Combinatorics.degreeOfAccessibility`. -/
theorem degreeOfAccessibility_def (D : Set ℕ) :
    degreeOfAccessibility D = (degreeOfAccessibilityENat D).toNat := by rfl

/-- Removing `0` from `D` does not change `PaperLib.Combinatorics.degreeOfAccessibility`. -/
theorem degreeOfAccessibility_inter_Ioi (D : Set ℕ) :
    degreeOfAccessibility (D ∩ Set.Ioi 0) = degreeOfAccessibility D := by
  rw [degreeOfAccessibility_def, degreeOfAccessibility_def, degreeOfAccessibilityENat_inter_Ioi]

/-- Totalized `.toNat` value for fully accessible sets: `degreeOfAccessibility D = 0` whenever
`IsFullyAccessible D`. -/
theorem degreeOfAccessibility_eq_zero_of_isFullyAccessible {D : Set ℕ}
    (h : IsFullyAccessible D) : degreeOfAccessibility D = 0 := by
  rw [degreeOfAccessibility_def, degreeOfAccessibilityENat_eq_top_iff.mpr h, ENat.toNat_top]

/-- Guarded coercion identity `(degreeOfAccessibility D : ℕ∞) = degreeOfAccessibilityENat D`
whenever `¬ IsFullyAccessible D`. -/
theorem coe_degreeOfAccessibility {D : Set ℕ} (h : ¬ IsFullyAccessible D) :
    (degreeOfAccessibility D : ℕ∞) = degreeOfAccessibilityENat D := by
  rw [degreeOfAccessibility_def]
  exact ENat.natCast_toNat (degreeOfAccessibilityENat_ne_top_iff.mpr h)

/-- Guarded exact-value characterization `degreeOfAccessibility D = r ↔ IsAccessible D r ∧
¬ IsAccessible D (r + 1)` whenever `¬ IsFullyAccessible D`. -/
theorem degreeOfAccessibility_eq_iff {D : Set ℕ} (h : ¬ IsFullyAccessible D) {r : ℕ} :
    degreeOfAccessibility D = r ↔ IsAccessible D r ∧ ¬ IsAccessible D (r + 1) := by
  rw [← ENat.natCast_inj, coe_degreeOfAccessibility h, degreeOfAccessibilityENat_eq_coe_iff]

/-- Guarded lower-bound characterization `r ≤ degreeOfAccessibility D ↔ IsAccessible D r`
whenever `¬ IsFullyAccessible D`. -/
theorem le_degreeOfAccessibility_iff {D : Set ℕ} (h : ¬ IsFullyAccessible D) {r : ℕ} :
    r ≤ degreeOfAccessibility D ↔ IsAccessible D r := by
  rw [← ENat.natCast_le_natCast, coe_degreeOfAccessibility h,
    coe_le_degreeOfAccessibilityENat_iff]

/-- Guarded strict upper-bound characterization `degreeOfAccessibility D < r ↔ ¬ IsAccessible D r`
whenever `¬ IsFullyAccessible D`. -/
theorem degreeOfAccessibility_lt_iff {D : Set ℕ} (h : ¬ IsFullyAccessible D) {r : ℕ} :
    degreeOfAccessibility D < r ↔ ¬ IsAccessible D r := by
  rw [← not_le, le_degreeOfAccessibility_iff h]

/-- Guarded upper-bound characterization `degreeOfAccessibility D ≤ r ↔
¬ IsAccessible D (r + 1)` whenever `¬ IsFullyAccessible D`. -/
theorem degreeOfAccessibility_le_iff {D : Set ℕ} (h : ¬ IsFullyAccessible D) {r : ℕ} :
    degreeOfAccessibility D ≤ r ↔ ¬ IsAccessible D (r + 1) := by
  rw [← ENat.natCast_le_natCast, coe_degreeOfAccessibility h,
    degreeOfAccessibilityENat_le_coe_iff]

/-- Guarded monotonicity `degreeOfAccessibility D₁ ≤ degreeOfAccessibility D₂` for `D₁ ⊆ D₂`
whenever `¬ IsFullyAccessible D₂`. -/
theorem degreeOfAccessibility_mono_diff {D₁ D₂ : Set ℕ} (hD : D₁ ⊆ D₂)
    (h₂ : ¬ IsFullyAccessible D₂) :
    degreeOfAccessibility D₁ ≤ degreeOfAccessibility D₂ := by
  rw [degreeOfAccessibility_def, degreeOfAccessibility_def]
  exact ENat.toNat_le_toNat (degreeOfAccessibilityENat_mono_diff hD)
    (degreeOfAccessibilityENat_ne_top_iff.mpr h₂)

/-- Upper bound `degreeOfAccessibility D ≤ r` from `¬ IsAccessible D (r + 1)`. -/
theorem degreeOfAccessibility_le_of_not_isAccessible {D : Set ℕ} {r : ℕ}
    (h : ¬ IsAccessible D (r + 1)) : degreeOfAccessibility D ≤ r := by
  rw [degreeOfAccessibility_def]
  exact ENat.toNat_le_of_le_natCast (degreeOfAccessibilityENat_le_coe_iff.mpr h)

/-- Exact evaluation `degreeOfAccessibility D = r` from `IsAccessible D r` and
`¬ IsAccessible D (r + 1)`. -/
theorem degreeOfAccessibility_eq_of_isAccessible {D : Set ℕ} {r : ℕ}
    (hr : IsAccessible D r) (hr1 : ¬ IsAccessible D (r + 1)) :
    degreeOfAccessibility D = r := by
  rw [degreeOfAccessibility_def, degreeOfAccessibilityENat_eq_coe_iff.mpr ⟨hr, hr1⟩,
    ENat.toNat_natCast]

/-- Guarded predecessor upper bound `degreeOfAccessibility D ≤ r - 1` from `1 ≤ r` and
`¬ IsAccessible D r`. -/
theorem degreeOfAccessibility_le_pred_of_not_isAccessible {D : Set ℕ} {r : ℕ}
    (hr : 1 ≤ r) (h : ¬ IsAccessible D r) : degreeOfAccessibility D ≤ r - 1 := by
  rw [degreeOfAccessibility_def]
  exact ENat.toNat_le_of_le_natCast
    (degreeOfAccessibilityENat_le_pred_of_not_isAccessible hr h)

/-- Guarded predecessor upper bound `degreeOfAccessibility D ≤ r - 1` when `1 ≤ r` and
`diffseqRamseySet D k r = ∅`. -/
theorem degreeOfAccessibility_le_pred_of_diffseqRamseySet_eq_empty {D : Set ℕ} {k r : ℕ}
    (hr : 1 ≤ r) (hemp : diffseqRamseySet D k r = ∅) :
    degreeOfAccessibility D ≤ r - 1 := by
  rw [degreeOfAccessibility_def]
  exact ENat.toNat_le_of_le_natCast
    (degreeOfAccessibilityENat_le_pred_of_diffseqRamseySet_eq_empty hr hemp)

end DegreeNat

/-! ### 4. Concrete Evaluations and Benchmarks -/

section Evaluations

/-- Any difference set disjoint from `Set.Ioi 0` has extended degree of accessibility `0`. -/
theorem degreeOfAccessibilityENat_of_disjoint_Ioi {D : Set ℕ}
    (hD : Disjoint D (Set.Ioi 0)) : degreeOfAccessibilityENat D = 0 :=
  degreeOfAccessibilityENat_eq_zero_iff.mpr hD

/-- Any difference set disjoint from `Set.Ioi 0` has natural-number degree of accessibility
`0`. -/
theorem degreeOfAccessibility_of_disjoint_Ioi {D : Set ℕ}
    (hD : Disjoint D (Set.Ioi 0)) : degreeOfAccessibility D = 0 := by
  rw [degreeOfAccessibility_def, degreeOfAccessibilityENat_of_disjoint_Ioi hD, ENat.toNat_zero]

/-- The empty difference set has extended degree of accessibility `0`. -/
theorem degreeOfAccessibilityENat_empty : degreeOfAccessibilityENat (∅ : Set ℕ) = 0 :=
  degreeOfAccessibilityENat_of_disjoint_Ioi (Set.empty_disjoint _)

/-- The empty difference set has natural-number degree of accessibility `0`. -/
theorem degreeOfAccessibility_empty : degreeOfAccessibility (∅ : Set ℕ) = 0 :=
  degreeOfAccessibility_of_disjoint_Ioi (Set.empty_disjoint _)

/-- Positive extended degree characterization:
`1 ≤ degreeOfAccessibilityENat D ↔ (D ∩ Set.Ioi 0).Nonempty`. -/
theorem degreeOfAccessibilityENat_one_le_iff {D : Set ℕ} :
    1 ≤ degreeOfAccessibilityENat D ↔ (D ∩ Set.Ioi 0).Nonempty := by
  rw [← ENat.natCast_one, coe_le_degreeOfAccessibilityENat_iff, isAccessible_one_iff]

/-- The singleton difference set `{1}` has extended degree of accessibility `1`. -/
theorem degreeOfAccessibilityENat_singleton_one :
    degreeOfAccessibilityENat ({1} : Set ℕ) = 1 := by
  rw [← ENat.natCast_one, degreeOfAccessibilityENat_eq_coe_iff]
  refine ⟨isAccessible_one_iff.mpr ⟨1, by simp⟩, ?_⟩
  exact not_isAccessible_two_of_mod_eq_one le_rfl fun d hd ↦ by
    rw [Set.mem_singleton_iff.mp hd]

/-- The singleton difference set `{1}` has natural-number degree of accessibility `1`. -/
theorem degreeOfAccessibility_singleton_one :
    degreeOfAccessibility ({1} : Set ℕ) = 1 := by
  rw [degreeOfAccessibility_def, degreeOfAccessibilityENat_singleton_one, ENat.toNat_one]

/-- Powers of `2` have extended degree of accessibility `2`. -/
theorem degreeOfAccessibilityENat_powerDiffSet_two :
    degreeOfAccessibilityENat (powerDiffSet 2) = 2 := by
  change degreeOfAccessibilityENat (powerDiffSet 2) = ((2 : ℕ) : ℕ∞)
  exact degreeOfAccessibilityENat_eq_coe_iff.mpr
    ⟨isAccessible_powerDiffSet_two, not_isAccessible_powerDiffSet_two_three⟩

/-- Powers of `2` have natural-number degree of accessibility `2`. -/
theorem degreeOfAccessibility_powerDiffSet_two :
    degreeOfAccessibility (powerDiffSet 2) = 2 :=
  degreeOfAccessibility_eq_of_isAccessible isAccessible_powerDiffSet_two
    not_isAccessible_powerDiffSet_two_three

/-- For every `n ≠ 2`, `powerDiffSet n` has extended degree of accessibility `1`. -/
theorem degreeOfAccessibilityENat_powerDiffSet_of_ne_two {n : ℕ} (hn : n ≠ 2) :
    degreeOfAccessibilityENat (powerDiffSet n) = 1 := by
  rw [← ENat.natCast_one, degreeOfAccessibilityENat_eq_coe_iff]
  exact ⟨isAccessible_powerDiffSet_one n, not_isAccessible_powerDiffSet_two_of_ne_two hn⟩

/-- For every `n ≠ 2`, `powerDiffSet n` has natural-number degree of accessibility `1`. -/
theorem degreeOfAccessibility_powerDiffSet_of_ne_two {n : ℕ} (hn : n ≠ 2) :
    degreeOfAccessibility (powerDiffSet n) = 1 :=
  degreeOfAccessibility_eq_of_isAccessible (isAccessible_powerDiffSet_one n)
    (not_isAccessible_powerDiffSet_two_of_ne_two hn)

/-- For every `m ≥ 1`, `multiplesDiffSet m` is fully accessible. -/
theorem isFullyAccessible_multiplesDiffSet {m : ℕ} (hm : 1 ≤ m) :
    IsFullyAccessible (multiplesDiffSet m) :=
  fun r ↦ isAccessible_multiplesDiffSet hm r

/-- For every `m ≥ 1`, `multiplesDiffSet m` has extended degree of accessibility `⊤`. -/
theorem degreeOfAccessibilityENat_multiplesDiffSet {m : ℕ} (hm : 1 ≤ m) :
    degreeOfAccessibilityENat (multiplesDiffSet m) = ⊤ :=
  degreeOfAccessibilityENat_eq_top_iff.mpr (isFullyAccessible_multiplesDiffSet hm)

/-- Sharpness witness at `m = 0`: `multiplesDiffSet 0` is not fully accessible. -/
theorem not_isFullyAccessible_multiplesDiffSet_zero :
    ¬ IsFullyAccessible (multiplesDiffSet 0) :=
  fun h ↦ not_isAccessible_multiplesDiffSet_zero (h 1)

/-- Sharpness evaluation at `m = 0`: `multiplesDiffSet 0` has extended degree of accessibility
`0`. -/
theorem degreeOfAccessibilityENat_multiplesDiffSet_zero :
    degreeOfAccessibilityENat (multiplesDiffSet 0) = 0 := by
  apply degreeOfAccessibilityENat_of_disjoint_Ioi
  rw [multiplesDiffSet_zero]
  simp

/-- For every infinite subset `T ⊆ Set.Ici 1`, `posDiffSet T` is fully accessible. -/
theorem isFullyAccessible_posDiffSet {T : Set ℕ} (hT : ∀ t ∈ T, 1 ≤ t) (hTinf : T.Infinite) :
    IsFullyAccessible (posDiffSet T) :=
  fun r ↦ isAccessible_posDiffSet hT hTinf r

/-- For every infinite subset `T ⊆ Set.Ici 1`, `posDiffSet T` has extended degree of
accessibility `⊤`. -/
theorem degreeOfAccessibilityENat_posDiffSet {T : Set ℕ} (hT : ∀ t ∈ T, 1 ≤ t)
    (hTinf : T.Infinite) : degreeOfAccessibilityENat (posDiffSet T) = ⊤ :=
  degreeOfAccessibilityENat_eq_top_iff.mpr (isFullyAccessible_posDiffSet hT hTinf)

/-- Sharpness witness for `T.Infinite`: `posDiffSet {a}` is not fully accessible. -/
theorem not_isFullyAccessible_posDiffSet_singleton (a : ℕ) :
    ¬ IsFullyAccessible (posDiffSet {a}) :=
  fun h ↦ not_isAccessible_posDiffSet_singleton a (h 1)

/-- Sharpness evaluation for `T = {a}`: `posDiffSet {a}` has extended degree of accessibility
`0`. -/
theorem degreeOfAccessibilityENat_posDiffSet_singleton (a : ℕ) :
    degreeOfAccessibilityENat (posDiffSet {a}) = 0 := by
  rw [posDiffSet_singleton]
  exact degreeOfAccessibilityENat_empty

end Evaluations

end PaperLib.Combinatorics
