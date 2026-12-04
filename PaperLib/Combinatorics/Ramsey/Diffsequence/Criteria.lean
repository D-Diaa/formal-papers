module

public import PaperLib.Combinatorics.Ramsey.Diffsequence.Basic
public import Mathlib.Data.Nat.Nth

import Mathlib.Combinatorics.Pigeonhole

/-!
# Accessibility Criteria, Modular Obstructions, and Pigeonhole Thresholds

This module establishes explicit obstructions to `r`-accessibility together with exact pigeonhole
thresholds and accessibility criteria for `D`-diffsequences on `ℕ`:

1. **Periodic divisibility obstructions (`PaperLib.Combinatorics.modDivisibilityColoring`)**: the
   `2`-coloring separating multiples of `m ≥ 2` from non-multiples avoids monochromatic
   `D`-diffsequences of length `m` whenever every `d ∈ D` satisfies `d % m = 1`, refuting
   `DiffseqArrow D N m 2` for all `N` and `IsAccessible D 2`. Specializing to the power sets
   `PaperLib.Combinatorics.powerDiffSet n = {n ^ i | i : ℕ}` yields
   `IsAccessible (powerDiffSet n) 1` for all `n` and `¬ IsAccessible (powerDiffSet n) 2` whenever
   `n ≠ 2`.
2. **Non-divisibility residue obstructions (`PaperLib.Combinatorics.modResidueColoring`)**:
   whenever `p ≥ 2` divides no positive element of `D`, coloring `x ↦ x % p` avoids monochromatic
   `D`-diffsequences of length `2`, refuting `DiffseqArrow D N 2 p` and `IsAccessible D p`.
   Taking `p = 3` shows `¬ DiffseqArrow (powerDiffSet 2) N 2 3` for all `N` and
   `¬ IsAccessible (powerDiffSet 2) r` for all `r ≥ 3`.
3. **Multiples and infinite positive difference sets (`PaperLib.Combinatorics.multiplesDiffSet`,
   `PaperLib.Combinatorics.posDiffSet`)**: pigeonhole thresholds give
   `DiffseqArrow (multiplesDiffSet m) (1 + m * r * (k - 1)) k r` for `m ≥ 1, k ≥ 1`, matched by a
   sharp quotient coloring below `1 + m * r * (k - 1)` when `k ≥ 2, r ≥ 1`, yielding the exact
   Ramsey number `diffseqRamseyNumber (multiplesDiffSet m) k r = 1 + m * r * (k - 1)` and
   `r`-accessibility for all `r : ℕ`. For any infinite `T ⊆ Set.Ici 1`, `posDiffSet T` satisfies
   `DiffseqArrow (posDiffSet T) (Nat.nth (· ∈ T) (r * (k - 1))) k r` for `k ≥ 1`, hence is
   `r`-accessible for every `r : ℕ`.

## Main declarations

- `PaperLib.Combinatorics.modDivisibilityColoring`,
  `PaperLib.Combinatorics.modDivisibilityColoring_def`,
  `PaperLib.Combinatorics.modDivisibilityColoring_eq_zero_iff`,
  `PaperLib.Combinatorics.modDivisibilityColoring_eq_one_iff`,
  `PaperLib.Combinatorics.not_hasMonoDiffsequence_modDivisibilityColoring`,
  `PaperLib.Combinatorics.not_diffseqArrow_of_mod_eq_one`,
  `PaperLib.Combinatorics.diffseqRamseySet_eq_empty_of_mod_eq_one`,
  `PaperLib.Combinatorics.not_isAccessible_two_of_mod_eq_one`.
- `PaperLib.Combinatorics.powerDiffSet`, `PaperLib.Combinatorics.powerDiffSet_def`,
  `PaperLib.Combinatorics.mem_powerDiffSet_iff`, `PaperLib.Combinatorics.pow_mem_powerDiffSet`,
  `PaperLib.Combinatorics.one_mem_powerDiffSet`,
  `PaperLib.Combinatorics.nonempty_powerDiffSet_inter_Ioi`,
  `PaperLib.Combinatorics.powerDiffSet_zero`, `PaperLib.Combinatorics.powerDiffSet_one`,
  `PaperLib.Combinatorics.isAccessible_powerDiffSet_one`,
  `PaperLib.Combinatorics.isAccessible_powerDiffSet_of_le_one`,
  `PaperLib.Combinatorics.not_diffseqArrow_powerDiffSet_two_of_le_one`,
  `PaperLib.Combinatorics.not_diffseqArrow_powerDiffSet_two_of_three_le`,
  `PaperLib.Combinatorics.not_diffseqArrow_powerDiffSet_two_of_ne_two`,
  `PaperLib.Combinatorics.diffseqRamseySet_powerDiffSet_two_eq_empty_of_le_one`,
  `PaperLib.Combinatorics.diffseqRamseySet_powerDiffSet_two_eq_empty_of_three_le`,
  `PaperLib.Combinatorics.diffseqRamseySet_powerDiffSet_two_eq_empty_of_ne_two`,
  `PaperLib.Combinatorics.not_isAccessible_powerDiffSet_two_of_ne_two`,
  `PaperLib.Combinatorics.not_isAccessible_powerDiffSet_of_ne_two_of_two_le`.
- `PaperLib.Combinatorics.modResidueColoring`, `PaperLib.Combinatorics.modResidueColoring_def`,
  `PaperLib.Combinatorics.modResidueColoring_val`,
  `PaperLib.Combinatorics.modResidueColoring_eq_iff`,
  `PaperLib.Combinatorics.not_hasMonoDiffsequence_modResidueColoring`,
  `PaperLib.Combinatorics.not_diffseqArrow_two_of_not_dvd`,
  `PaperLib.Combinatorics.diffseqRamseySet_two_eq_empty_of_not_dvd`,
  `PaperLib.Combinatorics.not_isAccessible_of_not_dvd`,
  `PaperLib.Combinatorics.not_diffseqArrow_powerDiffSet_two_two_three`,
  `PaperLib.Combinatorics.diffseqRamseySet_powerDiffSet_two_two_three_eq_empty`,
  `PaperLib.Combinatorics.not_isAccessible_powerDiffSet_two_three`,
  `PaperLib.Combinatorics.not_diffseqArrow_powerDiffSet_two_two_of_three_le`,
  `PaperLib.Combinatorics.not_isAccessible_powerDiffSet_two_of_three_le`.
- `PaperLib.Combinatorics.multiplesDiffSet`, `PaperLib.Combinatorics.multiplesDiffSet_def`,
  `PaperLib.Combinatorics.mem_multiplesDiffSet_iff`,
  `PaperLib.Combinatorics.mul_mem_multiplesDiffSet`,
  `PaperLib.Combinatorics.multiplesDiffSet_zero`, `PaperLib.Combinatorics.multiplesDiffSet_one`,
  `PaperLib.Combinatorics.not_diffseqArrow_multiplesDiffSet_zero`,
  `PaperLib.Combinatorics.not_isAccessible_multiplesDiffSet_zero`,
  `PaperLib.Combinatorics.diffseqArrow_multiplesDiffSet`,
  `PaperLib.Combinatorics.not_diffseqArrow_multiplesDiffSet_pred`,
  `PaperLib.Combinatorics.nonempty_diffseqRamseySet_multiplesDiffSet`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_multiplesDiffSet`,
  `PaperLib.Combinatorics.isAccessible_multiplesDiffSet`.
- `PaperLib.Combinatorics.posDiffSet`, `PaperLib.Combinatorics.posDiffSet_def`,
  `PaperLib.Combinatorics.mem_posDiffSet_iff`, `PaperLib.Combinatorics.sub_mem_posDiffSet`,
  `PaperLib.Combinatorics.posDiffSet_subset_Ioi`, `PaperLib.Combinatorics.posDiffSet_singleton`,
  `PaperLib.Combinatorics.not_isAccessible_posDiffSet_singleton`,
  `PaperLib.Combinatorics.diffseqArrow_posDiffSet`,
  `PaperLib.Combinatorics.nonempty_diffseqRamseySet_posDiffSet`,
  `PaperLib.Combinatorics.diffseqRamseyNumber_posDiffSet_le`,
  `PaperLib.Combinatorics.isAccessible_posDiffSet`,
  `PaperLib.Combinatorics.not_diffseqArrow_posDiffSet_univ_zero`.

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

/-! ### 1. Periodic Divisibility Obstructions and Powers of Integers -/

section ModularObstruction

/-- Periodic `2`-coloring of `ℕ` assigning color `0` to multiples of `m` and color `1` to
non-multiples of `m`. -/
def modDivisibilityColoring (m x : ℕ) : Fin 2 :=
  if m ∣ x then 0 else 1

/-- Definitional equality for `PaperLib.Combinatorics.modDivisibilityColoring`. -/
theorem modDivisibilityColoring_def (m x : ℕ) :
    modDivisibilityColoring m x = if m ∣ x then 0 else 1 := by rfl

/-- Color `0` characterization for `PaperLib.Combinatorics.modDivisibilityColoring`. -/
@[simp, grind =] theorem modDivisibilityColoring_eq_zero_iff {m x : ℕ} :
    modDivisibilityColoring m x = 0 ↔ m ∣ x := by
  rw [modDivisibilityColoring_def]
  split_ifs with h <;> simp [h]

/-- Color `1` characterization for `PaperLib.Combinatorics.modDivisibilityColoring`. -/
@[simp, grind =] theorem modDivisibilityColoring_eq_one_iff {m x : ℕ} :
    modDivisibilityColoring m x = 1 ↔ ¬ m ∣ x := by
  rw [modDivisibilityColoring_def]
  split_ifs with h <;> simp [h]

/-- If `2 ≤ m` and every `d ∈ D` satisfies `d % m = 1`, then `modDivisibilityColoring m` admits
no monochromatic `D`-diffsequence of length `m` in `Set.Ici 1`. -/
theorem not_hasMonoDiffsequence_modDivisibilityColoring {D : Set ℕ} {m : ℕ} (hm : 2 ≤ m)
    (hD : ∀ d ∈ D, d % m = 1) :
    ¬ HasMonoDiffsequence D (Set.Ici 1)
      (fun x : Set.Ici 1 ↦ modDivisibilityColoring m x.1) m := by
  rw [hasMonoDiffsequence_nat_iff]
  rintro ⟨i, a, ha, hc⟩
  have hmod : ∀ (j : ℕ) (hj : j < m),
      a ⟨j, hj⟩ % m = (a ⟨0, by omega⟩ + j) % m := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < m := Nat.lt_of_succ_lt hj
      have hlt : a ⟨j, hj'⟩ < a ⟨j + 1, hj⟩ := ha.strictMono (by simp [Fin.lt_def])
      have hd : (a ⟨j + 1, hj⟩ - a ⟨j, hj'⟩) % m = 1 := hD _ (ha.sub_mem hj)
      have hadd : a ⟨j + 1, hj⟩ = a ⟨j, hj'⟩ + (a ⟨j + 1, hj⟩ - a ⟨j, hj'⟩) := by omega
      rw [hadd, Nat.add_mod, ih hj', hd, Nat.mod_add_mod, Nat.add_assoc]
  have h0m : a ⟨0, by omega⟩ % m < m := Nat.mod_lt _ (by omega)
  rcases Nat.eq_zero_or_pos (a ⟨0, by omega⟩ % m) with hr0 | hrpos
  · have hc0 : modDivisibilityColoring m (a ⟨0, by omega⟩) = 0 :=
      modDivisibilityColoring_eq_zero_iff.mpr (Nat.dvd_of_mod_eq_zero hr0)
    have hc1 : modDivisibilityColoring m (a ⟨1, by omega⟩) = 1 := by
      rw [modDivisibilityColoring_eq_one_iff, Nat.dvd_iff_mod_eq_zero, hmod 1 (by omega),
        ← Nat.mod_add_mod, hr0, Nat.zero_add]
      have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
      omega
    have heq : (0 : Fin 2) = 1 :=
      hc0.symm.trans ((hc ⟨0, by omega⟩).trans (hc ⟨1, by omega⟩).symm |>.trans hc1)
    exact absurd heq (by decide)
  · have hc0 : modDivisibilityColoring m (a ⟨0, by omega⟩) = 1 := by
      rw [modDivisibilityColoring_eq_one_iff, Nat.dvd_iff_mod_eq_zero]
      omega
    let j0 : ℕ := m - a ⟨0, by omega⟩ % m
    have hj0 : j0 < m := by omega
    have hcj0 : modDivisibilityColoring m (a ⟨j0, hj0⟩) = 0 := by
      rw [modDivisibilityColoring_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, hmod j0 hj0,
        ← Nat.mod_add_mod]
      have hsum : a ⟨0, by omega⟩ % m + j0 = m := by omega
      rw [hsum, Nat.mod_self]
    have heq : (1 : Fin 2) = 0 :=
      hc0.symm.trans ((hc ⟨0, by omega⟩).trans (hc ⟨j0, hj0⟩).symm |>.trans hcj0)
    exact absurd heq (by decide)

/-- If `2 ≤ m` and every `d ∈ D` satisfies `d % m = 1`, then `DiffseqArrow D N m 2` fails for
every `N : ℕ`. -/
theorem not_diffseqArrow_of_mod_eq_one {D : Set ℕ} {m : ℕ} (hm : 2 ≤ m)
    (hD : ∀ d ∈ D, d % m = 1) (N : ℕ) : ¬ DiffseqArrow D N m 2 := by
  refine not_diffseqArrow_of_coloring (modDivisibilityColoring m) ?_
  intro hmono
  exact not_hasMonoDiffsequence_modDivisibilityColoring hm hD
    (hmono.mono_set Set.Icc_subset_Ici_self)

/-- If `2 ≤ m` and every `d ∈ D` satisfies `d % m = 1`, then `diffseqRamseySet D m 2 = ∅`. -/
theorem diffseqRamseySet_eq_empty_of_mod_eq_one {D : Set ℕ} {m : ℕ} (hm : 2 ≤ m)
    (hD : ∀ d ∈ D, d % m = 1) : diffseqRamseySet D m 2 = ∅ := by
  ext N
  simp only [mem_diffseqRamseySet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ ↦ not_diffseqArrow_of_mod_eq_one hm hD N

/-- If `2 ≤ m` and every `d ∈ D` satisfies `d % m = 1`, then `D` is not `2`-accessible. -/
theorem not_isAccessible_two_of_mod_eq_one {D : Set ℕ} {m : ℕ} (hm : 2 ≤ m)
    (hD : ∀ d ∈ D, d % m = 1) : ¬ IsAccessible D 2 :=
  not_isAccessible_of_coloring (modDivisibilityColoring m) m
    (not_hasMonoDiffsequence_modDivisibilityColoring hm hD)

/-- The set `{n ^ i | i : ℕ}` of nonnegative integer powers of `n` (with `0 ^ 0 = 1`). -/
def powerDiffSet (n : ℕ) : Set ℕ :=
  {d | ∃ i : ℕ, d = n ^ i}

/-- Definitional equality for `PaperLib.Combinatorics.powerDiffSet`. -/
theorem powerDiffSet_def (n : ℕ) : powerDiffSet n = {d | ∃ i : ℕ, d = n ^ i} := by rfl

/-- Membership characterization for `PaperLib.Combinatorics.powerDiffSet`. -/
@[grind =] theorem mem_powerDiffSet_iff {n d : ℕ} :
    d ∈ powerDiffSet n ↔ ∃ i : ℕ, d = n ^ i := by exact Iff.rfl

/-- Every power `n ^ i` belongs to `PaperLib.Combinatorics.powerDiffSet n`. -/
@[simp high] theorem pow_mem_powerDiffSet (n i : ℕ) : n ^ i ∈ powerDiffSet n :=
  ⟨i, rfl⟩

/-- `1 = n ^ 0` always belongs to `PaperLib.Combinatorics.powerDiffSet n`. -/
@[simp high] theorem one_mem_powerDiffSet (n : ℕ) : 1 ∈ powerDiffSet n :=
  ⟨0, (pow_zero n).symm⟩

/-- `PaperLib.Combinatorics.powerDiffSet n ∩ Set.Ioi 0` is always nonempty (witnessed by
`1 = n ^ 0`). -/
theorem nonempty_powerDiffSet_inter_Ioi (n : ℕ) : (powerDiffSet n ∩ Set.Ioi 0).Nonempty :=
  ⟨1, one_mem_powerDiffSet n, by simp⟩

/-- Benchmark evaluation: `powerDiffSet 0 = {0, 1}`. -/
theorem powerDiffSet_zero : powerDiffSet 0 = {0, 1} := by
  ext d
  simp only [mem_powerDiffSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    cases i with
    | zero => simp
    | succ i => simp
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

/-- Benchmark evaluation: `powerDiffSet 1 = {1}`. -/
theorem powerDiffSet_one : powerDiffSet 1 = {1} := by
  ext d
  simp [mem_powerDiffSet_iff]

/-- Every power set `powerDiffSet n` is `1`-accessible. -/
theorem isAccessible_powerDiffSet_one (n : ℕ) : IsAccessible (powerDiffSet n) 1 :=
  isAccessible_one_iff.mpr (nonempty_powerDiffSet_inter_Ioi n)

/-- Every power set `powerDiffSet n` is `r`-accessible whenever `r ≤ 1`. -/
theorem isAccessible_powerDiffSet_of_le_one {n r : ℕ} (hr : r ≤ 1) :
    IsAccessible (powerDiffSet n) r :=
  (isAccessible_powerDiffSet_one n).mono_colors hr

private lemma powerDiffSet_inter_Ioi_mod_two_eq_one {n : ℕ} (hn : n ≤ 1) :
    ∀ d ∈ powerDiffSet n ∩ Set.Ioi 0, d % 2 = 1 := by
  intro d ⟨hd, hd0⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · rw [powerDiffSet_zero] at hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    simp only [Set.mem_Ioi] at hd0
    rcases hd with rfl | rfl
    · omega
    · decide
  · rw [powerDiffSet_one, Set.mem_singleton_iff] at hd
    subst hd
    decide

private lemma powerDiffSet_mod_pred_eq_one {n : ℕ} (hn : 3 ≤ n) :
    ∀ d ∈ powerDiffSet n, d % (n - 1) = 1 := by
  rintro d ⟨i, rfl⟩
  have hbase : n % (n - 1) = 1 := by
    have heq : (n - 1) + 1 = n := by omega
    calc
      n % (n - 1) = (n - 1 + 1) % (n - 1) := by rw [heq]
      _ = ((n - 1) % (n - 1) + 1 % (n - 1)) % (n - 1) := Nat.add_mod _ _ _
      _ = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n - 1)]
  induction i with
  | zero => simp [Nat.mod_eq_of_lt (by omega : 1 < n - 1)]
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih, hbase, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)

/-- For `n ≤ 1`, `DiffseqArrow (powerDiffSet n) N 2 2` fails for every `N : ℕ`. -/
theorem not_diffseqArrow_powerDiffSet_two_of_le_one {n : ℕ} (hn : n ≤ 1) (N : ℕ) :
    ¬ DiffseqArrow (powerDiffSet n) N 2 2 := by
  rw [← diffseqArrow_inter_Ioi_iff]
  exact not_diffseqArrow_of_mod_eq_one le_rfl (powerDiffSet_inter_Ioi_mod_two_eq_one hn) N

/-- For `3 ≤ n`, `DiffseqArrow (powerDiffSet n) N (n - 1) 2` fails for every `N : ℕ`. -/
theorem not_diffseqArrow_powerDiffSet_two_of_three_le {n : ℕ} (hn : 3 ≤ n) (N : ℕ) :
    ¬ DiffseqArrow (powerDiffSet n) N (n - 1) 2 :=
  not_diffseqArrow_of_mod_eq_one (by omega) (powerDiffSet_mod_pred_eq_one hn) N

/-- Unified finite non-arrow obstruction for `powerDiffSet n` when `n ≠ 2`: `DiffseqArrow` fails
at length `max 2 (n - 1)` with `2` colors for every `N : ℕ`. -/
theorem not_diffseqArrow_powerDiffSet_two_of_ne_two {n : ℕ} (hn : n ≠ 2) (N : ℕ) :
    ¬ DiffseqArrow (powerDiffSet n) N (max 2 (n - 1)) 2 := by
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hle : n ≤ 1 := Nat.lt_succ_iff.mp hlt
    have hmax : max 2 (n - 1) = 2 := by omega
    rw [hmax]
    exact not_diffseqArrow_powerDiffSet_two_of_le_one hle N
  · have h3 : 3 ≤ n := hgt
    have hmax : max 2 (n - 1) = n - 1 := by omega
    rw [hmax]
    exact not_diffseqArrow_powerDiffSet_two_of_three_le h3 N

/-- For `n ≤ 1`, `diffseqRamseySet (powerDiffSet n) 2 2 = ∅`. -/
theorem diffseqRamseySet_powerDiffSet_two_eq_empty_of_le_one {n : ℕ} (hn : n ≤ 1) :
    diffseqRamseySet (powerDiffSet n) 2 2 = ∅ := by
  rw [← diffseqRamseySet_inter_Ioi]
  exact diffseqRamseySet_eq_empty_of_mod_eq_one le_rfl (powerDiffSet_inter_Ioi_mod_two_eq_one hn)

/-- For `3 ≤ n`, `diffseqRamseySet (powerDiffSet n) (n - 1) 2 = ∅`. -/
theorem diffseqRamseySet_powerDiffSet_two_eq_empty_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    diffseqRamseySet (powerDiffSet n) (n - 1) 2 = ∅ :=
  diffseqRamseySet_eq_empty_of_mod_eq_one (by omega) (powerDiffSet_mod_pred_eq_one hn)

/-- Unified empty-threshold theorem for `powerDiffSet n` when `n ≠ 2`. -/
theorem diffseqRamseySet_powerDiffSet_two_eq_empty_of_ne_two {n : ℕ} (hn : n ≠ 2) :
    diffseqRamseySet (powerDiffSet n) (max 2 (n - 1)) 2 = ∅ := by
  ext N
  simp only [mem_diffseqRamseySet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ ↦ not_diffseqArrow_powerDiffSet_two_of_ne_two hn N

/-- Whenever `n ≠ 2`, `powerDiffSet n` is not `2`-accessible. -/
theorem not_isAccessible_powerDiffSet_two_of_ne_two {n : ℕ} (hn : n ≠ 2) :
    ¬ IsAccessible (powerDiffSet n) 2 := by
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · rw [← isAccessible_inter_Ioi_iff]
    exact not_isAccessible_two_of_mod_eq_one le_rfl
      (powerDiffSet_inter_Ioi_mod_two_eq_one (Nat.lt_succ_iff.mp hlt))
  · exact not_isAccessible_two_of_mod_eq_one (by omega) (powerDiffSet_mod_pred_eq_one hgt)

/-- Whenever `n ≠ 2` and `2 ≤ r`, `powerDiffSet n` is not `r`-accessible. -/
theorem not_isAccessible_powerDiffSet_of_ne_two_of_two_le {n r : ℕ} (hn : n ≠ 2) (hr : 2 ≤ r) :
    ¬ IsAccessible (powerDiffSet n) r :=
  fun h ↦ not_isAccessible_powerDiffSet_two_of_ne_two hn (h.mono_colors hr)

end ModularObstruction

/-! ### 2. Non-Divisibility Residue Obstructions -/

section NonDivisibility

/-- Residue coloring modulo a positive integer `p`, mapping `x : ℕ` to `x % p` in `Fin p`. -/
def modResidueColoring (p : ℕ) (hp : 0 < p) (x : ℕ) : Fin p :=
  ⟨x % p, Nat.mod_lt x hp⟩

/-- Definitional equality for `PaperLib.Combinatorics.modResidueColoring`. -/
theorem modResidueColoring_def (p : ℕ) (hp : 0 < p) (x : ℕ) :
    modResidueColoring p hp x = ⟨x % p, Nat.mod_lt x hp⟩ := by rfl

/-- Underlying natural-number residue value of `PaperLib.Combinatorics.modResidueColoring`. -/
@[simp, grind =] theorem modResidueColoring_val (p : ℕ) (hp : 0 < p) (x : ℕ) :
    (modResidueColoring p hp x).val = x % p := by rfl

/-- Equality characterization for `PaperLib.Combinatorics.modResidueColoring`. -/
theorem modResidueColoring_eq_iff {p : ℕ} {hp : 0 < p} {x y : ℕ} :
    modResidueColoring p hp x = modResidueColoring p hp y ↔ x % p = y % p := by
  simp [Fin.ext_iff]

/-- If `2 ≤ p` and `p` divides no positive element of `D`, then `modResidueColoring p` admits no
monochromatic `D`-diffsequence of length `2` in `Set.Ici 1`. -/
theorem not_hasMonoDiffsequence_modResidueColoring {D : Set ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hD : ∀ d ∈ D, 0 < d → ¬ p ∣ d) :
    ¬ HasMonoDiffsequence D (Set.Ici 1)
      (fun x : Set.Ici 1 ↦ modResidueColoring p (by omega) x.1) 2 := by
  rw [hasMonoDiffsequence_nat_iff]
  rintro ⟨_, a, ha, hc⟩
  have hcol : a ⟨0, by omega⟩ % p = a ⟨1, by omega⟩ % p := by
    have h01 : modResidueColoring p (by omega) (a ⟨0, by omega⟩) =
        modResidueColoring p (by omega) (a ⟨1, by omega⟩) :=
      (hc ⟨0, by omega⟩).trans (hc ⟨1, by omega⟩).symm
    exact modResidueColoring_eq_iff.mp h01
  have hlt : a ⟨0, by omega⟩ < a ⟨1, by omega⟩ := ha.strictMono (by simp [Fin.lt_def])
  have hdiv0 : a ⟨0, by omega⟩ = p * (a ⟨0, by omega⟩ / p) + a ⟨0, by omega⟩ % p :=
    (Nat.div_add_mod (a ⟨0, by omega⟩) p).symm
  have hdiv1 : a ⟨1, by omega⟩ = p * (a ⟨1, by omega⟩ / p) + a ⟨1, by omega⟩ % p :=
    (Nat.div_add_mod (a ⟨1, by omega⟩) p).symm
  have hdvd : p ∣ a ⟨1, by omega⟩ - a ⟨0, by omega⟩ := by
    refine ⟨a ⟨1, by omega⟩ / p - a ⟨0, by omega⟩ / p, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  exact hD _ (ha.sub_mem (by omega : 0 + 1 < 2)) (ha.sub_pos (by omega : 0 + 1 < 2)) hdvd

/-- If `2 ≤ p` and `p` divides no positive element of `D`, then `DiffseqArrow D N 2 p` fails for
every `N : ℕ`. -/
theorem not_diffseqArrow_two_of_not_dvd {D : Set ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hD : ∀ d ∈ D, 0 < d → ¬ p ∣ d) (N : ℕ) : ¬ DiffseqArrow D N 2 p := by
  refine not_diffseqArrow_of_coloring (modResidueColoring p (by omega)) ?_
  intro hmono
  exact not_hasMonoDiffsequence_modResidueColoring hp hD
    (hmono.mono_set Set.Icc_subset_Ici_self)

/-- If `2 ≤ p` and `p` divides no positive element of `D`, then `diffseqRamseySet D 2 p = ∅`. -/
theorem diffseqRamseySet_two_eq_empty_of_not_dvd {D : Set ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hD : ∀ d ∈ D, 0 < d → ¬ p ∣ d) : diffseqRamseySet D 2 p = ∅ := by
  ext N
  simp only [mem_diffseqRamseySet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun _ ↦ not_diffseqArrow_two_of_not_dvd hp hD N

/-- If `2 ≤ p` and `p` divides no positive element of `D`, then `D` is not `p`-accessible. -/
theorem not_isAccessible_of_not_dvd {D : Set ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hD : ∀ d ∈ D, 0 < d → ¬ p ∣ d) : ¬ IsAccessible D p :=
  not_isAccessible_of_coloring (modResidueColoring p (by omega)) 2
    (not_hasMonoDiffsequence_modResidueColoring hp hD)

private lemma not_three_dvd_two_pow (i : ℕ) : ¬ 3 ∣ 2 ^ i := by
  rw [Nat.dvd_iff_mod_eq_zero]
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod]
    omega

/-- For every `N : ℕ`, `DiffseqArrow (powerDiffSet 2) N 2 3` fails. -/
theorem not_diffseqArrow_powerDiffSet_two_two_three (N : ℕ) :
    ¬ DiffseqArrow (powerDiffSet 2) N 2 3 := by
  refine not_diffseqArrow_two_of_not_dvd (p := 3) (by decide) ?_ N
  rintro d ⟨i, rfl⟩ _
  exact not_three_dvd_two_pow i

/-- `diffseqRamseySet (powerDiffSet 2) 2 3 = ∅`. -/
theorem diffseqRamseySet_powerDiffSet_two_two_three_eq_empty :
    diffseqRamseySet (powerDiffSet 2) 2 3 = ∅ := by
  refine diffseqRamseySet_two_eq_empty_of_not_dvd (p := 3) (by decide) ?_
  rintro d ⟨i, rfl⟩ _
  exact not_three_dvd_two_pow i

/-- `powerDiffSet 2` is not `3`-accessible. -/
theorem not_isAccessible_powerDiffSet_two_three : ¬ IsAccessible (powerDiffSet 2) 3 := by
  refine not_isAccessible_of_not_dvd (p := 3) (by decide) ?_
  rintro d ⟨i, rfl⟩ _
  exact not_three_dvd_two_pow i

/-- For every `r ≥ 3` and `N : ℕ`, `DiffseqArrow (powerDiffSet 2) N 2 r` fails. -/
theorem not_diffseqArrow_powerDiffSet_two_two_of_three_le {r : ℕ} (hr : 3 ≤ r) (N : ℕ) :
    ¬ DiffseqArrow (powerDiffSet 2) N 2 r :=
  fun h ↦ not_diffseqArrow_powerDiffSet_two_two_three N
    (h.mono_colors hr (Or.inr (Or.inl (by decide))))

/-- For every `r ≥ 3`, `powerDiffSet 2` is not `r`-accessible. -/
theorem not_isAccessible_powerDiffSet_two_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    ¬ IsAccessible (powerDiffSet 2) r :=
  fun h ↦ not_isAccessible_powerDiffSet_two_three (h.mono_colors hr)

end NonDivisibility

/-! ### 3. Multiples and Infinite Positive Difference Sets -/

section MultiplesAndPosDiffSet

private lemma hasMonoDiffsequence_of_strictMono_pigeonhole {D : Set ℕ} {N k r : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) (x : ℕ → ℕ) (hx_mono : StrictMono x)
    (hx_mem : ∀ j ≤ r * (k - 1), x j ∈ Set.Icc 1 N)
    (hx_diff : ∀ j₁ j₂, j₁ < j₂ → j₂ ≤ r * (k - 1) → x j₂ - x j₁ ∈ D)
    (c : Set.Icc (1 : ℕ) N → Fin r) :
    HasMonoDiffsequence D (Set.Icc 1 N) c k := by
  classical
  let s : Finset ℕ := Finset.range (r * (k - 1) + 1)
  let t : Finset (Fin r) := Finset.univ
  let g : ℕ → Fin r := fun j ↦ if hj : j ≤ r * (k - 1) then c ⟨x j, hx_mem j hj⟩ else ⟨0, hr⟩
  have hlt_card : t.card * (k - 1) < s.card := by
    simp only [t, s, Finset.card_univ, Fintype.card_fin, Finset.card_range]
    omega
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := s) (t := t) (f := g) (n := k - 1) (fun _ _ ↦ Finset.mem_univ _) hlt_card
  let F : Finset ℕ := {j ∈ s | g j = i}
  have hkF : k ≤ F.card := by dsimp only [F]; omega
  let idx : Fin k ↪o ℕ := F.orderEmbOfCardLe hkF
  have hidx_mem : ∀ u : Fin k, idx u ∈ F := fun u ↦ F.orderEmbOfCardLe_mem hkF u
  have hidx_le : ∀ u : Fin k, idx u ≤ r * (k - 1) := by
    intro u
    have hs : idx u ∈ s := (Finset.mem_filter.mp (hidx_mem u)).1
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [hasMonoDiffsequence_iff]
  refine ⟨i, fun u ↦ x (idx u), isMonoDiffsequence_iff.mpr ⟨isDiffsequence_iff.mpr
    ⟨fun u ↦ hx_mem (idx u) (hidx_le u), hx_mono.comp idx.strictMono, fun j hj ↦ ?_⟩,
    fun u ↦ ?_⟩⟩
  · have hlt : idx ⟨j, Nat.lt_of_succ_lt hj⟩ < idx ⟨j + 1, hj⟩ :=
      idx.strictMono (by simp [Fin.lt_def])
    exact hx_diff _ _ hlt (hidx_le ⟨j + 1, hj⟩)
  · have hg : g (idx u) = i := (Finset.mem_filter.mp (hidx_mem u)).2
    have hle : idx u ≤ r * (k - 1) := hidx_le u
    dsimp only [g] at hg
    rw [dite_eq_left hle] at hg
    exact hg

/-- The set `{m * a | a ≥ 1}` of positive integer multiples of `m`. -/
def multiplesDiffSet (m : ℕ) : Set ℕ :=
  {d | ∃ a : ℕ, 1 ≤ a ∧ d = m * a}

/-- Definitional equality for `PaperLib.Combinatorics.multiplesDiffSet`. -/
theorem multiplesDiffSet_def (m : ℕ) :
    multiplesDiffSet m = {d | ∃ a : ℕ, 1 ≤ a ∧ d = m * a} := by rfl

/-- Membership characterization for `PaperLib.Combinatorics.multiplesDiffSet`. -/
@[grind =] theorem mem_multiplesDiffSet_iff {m d : ℕ} :
    d ∈ multiplesDiffSet m ↔ ∃ a : ℕ, 1 ≤ a ∧ d = m * a := by exact Iff.rfl

/-- Every positive multiple `m * a` (`1 ≤ a`) belongs to
`PaperLib.Combinatorics.multiplesDiffSet m`. -/
theorem mul_mem_multiplesDiffSet {m a : ℕ} (ha : 1 ≤ a) : m * a ∈ multiplesDiffSet m :=
  ⟨a, ha, rfl⟩

/-- Benchmark evaluation: `multiplesDiffSet 0 = {0}`. -/
theorem multiplesDiffSet_zero : multiplesDiffSet 0 = {0} := by
  ext d
  simp only [mem_multiplesDiffSet_iff, Set.mem_singleton_iff, Nat.zero_mul]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨1, le_rfl, h⟩⟩

/-- Benchmark evaluation: `multiplesDiffSet 1 = Set.Ici 1`. -/
theorem multiplesDiffSet_one : multiplesDiffSet 1 = Set.Ici 1 := by
  ext d
  simp [mem_multiplesDiffSet_iff]

/-- At `m = 0`, `DiffseqArrow (multiplesDiffSet 0) N k r` fails whenever `2 ≤ k` and `1 ≤ r`. -/
theorem not_diffseqArrow_multiplesDiffSet_zero {N k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    ¬ DiffseqArrow (multiplesDiffSet 0) N k r := by
  refine not_diffseqArrow_of_disjoint_Ioi ?_ hk hr
  rw [multiplesDiffSet_zero]
  simp

/-- Sharpness counterexample at `m = 0`: `multiplesDiffSet 0` is not `1`-accessible. -/
theorem not_isAccessible_multiplesDiffSet_zero : ¬ IsAccessible (multiplesDiffSet 0) 1 := by
  rw [multiplesDiffSet_zero, isAccessible_one_iff]
  simp

/-- Pigeonhole arrow theorem for `PaperLib.Combinatorics.multiplesDiffSet m`: when `1 ≤ m` and
`1 ≤ k`, `(1 + m * r * (k - 1)) →_diff (multiplesDiffSet m, k; r)` for all `r : ℕ`. -/
theorem diffseqArrow_multiplesDiffSet {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    DiffseqArrow (multiplesDiffSet m) (1 + m * r * (k - 1)) k r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact diffseqArrow_zero_colors_of_one_le le_rfl k
  · rw [diffseqArrow_iff]
    intro c
    refine hasMonoDiffsequence_of_strictMono_pigeonhole hk hr (fun j ↦ 1 + j * m)
      (fun i j hij ↦ ?_) (fun j hj ↦ ?_) (fun j₁ j₂ hj12 _ ↦ ?_) c
    · have hmul : i * m < j * m := Nat.mul_lt_mul_of_pos_right hij hm
      dsimp only
      omega
    · simp only [Set.mem_Icc]
      refine ⟨Nat.le_add_right 1 _, ?_⟩
      have hmul : j * m ≤ m * r * (k - 1) := by
        calc
          j * m ≤ r * (k - 1) * m := Nat.mul_le_mul_right m hj
          _ = m * r * (k - 1) := by rw [Nat.mul_comm _ m, Nat.mul_assoc]
      omega
    · have heq : (1 + j₂ * m) - (1 + j₁ * m) = m * (j₂ - j₁) := by
        rw [Nat.mul_comm m (j₂ - j₁), Nat.sub_mul]
        have hle : j₁ * m ≤ j₂ * m := Nat.mul_le_mul_right m (le_of_lt hj12)
        omega
      rw [heq]
      exact mul_mem_multiplesDiffSet (by omega)

/-- Sharpness of the pigeonhole threshold for `PaperLib.Combinatorics.multiplesDiffSet m`: when
`1 ≤ m`, `2 ≤ k`, and `1 ≤ r`, `DiffseqArrow (multiplesDiffSet m) (m * r * (k - 1)) k r`
fails. -/
theorem not_diffseqArrow_multiplesDiffSet_pred {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 2 ≤ k)
    {r : ℕ} (hr : 1 ≤ r) :
    ¬ DiffseqArrow (multiplesDiffSet m) (m * r * (k - 1)) k r := by
  let c0 : ℕ → Fin r := fun x ↦ ⟨((x - 1) / m / (k - 1)) % r, Nat.mod_lt _ hr⟩
  refine not_diffseqArrow_of_coloring c0 ?_
  rw [hasMonoDiffsequence_nat_iff]
  rintro ⟨i, a, ha, hc⟩
  let q : ℕ → ℕ := fun x ↦ (x - 1) / m
  have hq_bounds : ∀ u : Fin k, i.val * (k - 1) ≤ q (a u) ∧
      q (a u) < i.val * (k - 1) + (k - 1) := by
    intro u
    have hau := ha.mem u
    simp only [Set.mem_Icc] at hau
    have hsub : a u - 1 < m * (r * (k - 1)) := by
      have heq : m * r * (k - 1) = m * (r * (k - 1)) := Nat.mul_assoc m r (k - 1)
      omega
    have hqlt : q (a u) < r * (k - 1) := by
      dsimp only [q]
      rw [Nat.div_lt_iff_lt_mul hm]
      simpa [Nat.mul_comm m] using hsub
    have hdivlt : q (a u) / (k - 1) < r :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < k - 1)).mpr hqlt
    have hmod : q (a u) / (k - 1) = i.val := by
      have hci : (c0 (a u)).val = i.val := congrArg Fin.val (hc u)
      dsimp only [c0] at hci
      rwa [Nat.mod_eq_of_lt hdivlt] at hci
    have heuc : q (a u) = (k - 1) * i.val + q (a u) % (k - 1) := by
      have h := (Nat.div_add_mod (q (a u)) (k - 1)).symm
      rwa [hmod] at h
    have hrem : q (a u) % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
    have hmul : (k - 1) * i.val = i.val * (k - 1) := Nat.mul_comm _ _
    omega
  have hq_succ : ∀ (j : ℕ) (hj : j + 1 < k),
      q (a ⟨j, Nat.lt_of_succ_lt hj⟩) < q (a ⟨j + 1, hj⟩) := by
    intro j hj
    have hj' : j < k := Nat.lt_of_succ_lt hj
    have hlt : a ⟨j, hj'⟩ < a ⟨j + 1, hj⟩ := ha.strictMono (by simp [Fin.lt_def])
    have h1 : 1 ≤ a ⟨j, hj'⟩ := (ha.mem ⟨j, hj'⟩).1
    rcases ha.sub_mem hj with ⟨d, hd, hdiff⟩
    have hadd : a ⟨j + 1, hj⟩ - 1 = (a ⟨j, hj'⟩ - 1) + m * d := by omega
    dsimp only [q]
    rw [hadd, Nat.add_mul_div_left _ _ hm]
    omega
  have hq_lower : ∀ (j : ℕ) (hj : j < k),
      i.val * (k - 1) + j ≤ q (a ⟨j, hj⟩) := by
    intro j hj
    induction j with
    | zero => simpa using (hq_bounds ⟨0, hj⟩).1
    | succ j ih =>
      have hj' : j < k := Nat.lt_of_succ_lt hj
      have hprev := ih hj'
      have hstep := hq_succ j hj
      omega
  have hlast_lb := hq_lower (k - 1) (by omega)
  have hlast_ub := (hq_bounds ⟨k - 1, by omega⟩).2
  omega

/-- Whenever `1 ≤ m`, `diffseqRamseySet (multiplesDiffSet m) k r` is nonempty for all
`k r : ℕ`. -/
theorem nonempty_diffseqRamseySet_multiplesDiffSet {m : ℕ} (hm : 1 ≤ m) (k r : ℕ) :
    (diffseqRamseySet (multiplesDiffSet m) k r).Nonempty := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact nonempty_diffseqRamseySet_zero_length (multiplesDiffSet m) r
  · exact ⟨1 + m * r * (k - 1), mem_diffseqRamseySet_iff.mpr
      ⟨Nat.le_add_right 1 _, diffseqArrow_multiplesDiffSet hm hk r⟩⟩

/-- Exact diffsequence Ramsey number formula for `PaperLib.Combinatorics.multiplesDiffSet m`:
`Δ(multiplesDiffSet m, k; r) = 1 + m * r * (k - 1)` for all `1 ≤ m`, `1 ≤ k`, and `r : ℕ`. -/
theorem diffseqRamseyNumber_multiplesDiffSet {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 1 ≤ k)
    (r : ℕ) :
    diffseqRamseyNumber (multiplesDiffSet m) k r = 1 + m * r * (k - 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rcases Nat.lt_or_eq_of_le hk with hk2 | rfl
    · refine le_antisymm
        (diffseqRamseyNumber_le (Nat.le_add_right 1 _) (diffseqArrow_multiplesDiffSet hm hk r)) ?_
      have hsucc := succ_le_diffseqRamseyNumber
        (nonempty_diffseqRamseySet_multiplesDiffSet hm k r)
        (not_diffseqArrow_multiplesDiffSet_pred hm hk2 hr)
      omega
    · simp

/-- Whenever `1 ≤ m`, `multiplesDiffSet m` is `r`-accessible for every `r : ℕ`. -/
theorem isAccessible_multiplesDiffSet {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    IsAccessible (multiplesDiffSet m) r := by
  rw [isAccessible_iff]
  intro c k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hasMonoDiffsequence_zero_iff.mpr ⟨c ⟨1, by simp⟩⟩
  · exact (diffseqArrow_iff.mp (diffseqArrow_multiplesDiffSet hm hk r)
      (fun x ↦ c ⟨x.1, Set.Icc_subset_Ici_self x.2⟩)).mono_set Set.Icc_subset_Ici_self

/-- The positive difference set `{i - j | i ∈ T, j ∈ T, j < i}` of a set `T : Set ℕ`. -/
def posDiffSet (T : Set ℕ) : Set ℕ :=
  {d | ∃ i ∈ T, ∃ j ∈ T, j < i ∧ d = i - j}

/-- Definitional equality for `PaperLib.Combinatorics.posDiffSet`. -/
theorem posDiffSet_def (T : Set ℕ) :
    posDiffSet T = {d | ∃ i ∈ T, ∃ j ∈ T, j < i ∧ d = i - j} := by rfl

/-- Membership characterization for `PaperLib.Combinatorics.posDiffSet`. -/
@[grind =] theorem mem_posDiffSet_iff {T : Set ℕ} {d : ℕ} :
    d ∈ posDiffSet T ↔ ∃ i ∈ T, ∃ j ∈ T, j < i ∧ d = i - j := by exact Iff.rfl

/-- Every positive difference `i - j` of elements `j < i` in `T` belongs to `posDiffSet T`. -/
theorem sub_mem_posDiffSet {T : Set ℕ} {i j : ℕ} (hi : i ∈ T) (hj : j ∈ T) (hij : j < i) :
    i - j ∈ posDiffSet T :=
  ⟨i, hi, j, hj, hij, rfl⟩

/-- Every element of `PaperLib.Combinatorics.posDiffSet T` is positive. -/
theorem posDiffSet_subset_Ioi (T : Set ℕ) : posDiffSet T ⊆ Set.Ioi 0 := by
  rintro d ⟨i, _, j, _, hij, rfl⟩
  simp only [Set.mem_Ioi]
  omega

/-- Sharpness benchmark: the positive difference set of a singleton `{a}` is empty. -/
theorem posDiffSet_singleton (a : ℕ) : posDiffSet {a} = ∅ := by
  ext d
  simp only [mem_posDiffSet_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
    not_exists, not_and]
  intro i rfl j rfl hij
  exact absurd hij (lt_irrefl _)

/-- Sharpness witness for `T.Infinite`: `posDiffSet {a}` is not `1`-accessible. -/
theorem not_isAccessible_posDiffSet_singleton (a : ℕ) : ¬ IsAccessible (posDiffSet {a}) 1 := by
  rw [posDiffSet_singleton, isAccessible_one_iff]
  simp

/-- Pigeonhole arrow theorem for `PaperLib.Combinatorics.posDiffSet T`: if `T ⊆ Set.Ici 1` is
infinite and `1 ≤ k`, then `Nat.nth (· ∈ T) (r * (k - 1)) →_diff (posDiffSet T, k; r)` for all
`r : ℕ`. -/
theorem diffseqArrow_posDiffSet {T : Set ℕ} (hT : ∀ t ∈ T, 1 ≤ t) (hTinf : T.Infinite)
    {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    DiffseqArrow (posDiffSet T) (Nat.nth (· ∈ T) (r * (k - 1))) k r := by
  have hTpred : (Set.ofPred (· ∈ T)).Infinite := by simpa using hTinf
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Nat.zero_mul]
    exact diffseqArrow_zero_colors_of_one_le (hT _ (Nat.nth_mem_of_infinite hTpred 0)) k
  · rw [diffseqArrow_iff]
    intro c
    refine hasMonoDiffsequence_of_strictMono_pigeonhole hk hr (Nat.nth (· ∈ T))
      (Nat.nth_strictMono hTpred) (fun j hj ↦ ?_) (fun j₁ j₂ hj12 _ ↦ ?_) c
    · exact ⟨hT _ (Nat.nth_mem_of_infinite hTpred j), (Nat.nth_le_nth hTpred).mpr hj⟩
    · exact sub_mem_posDiffSet (Nat.nth_mem_of_infinite hTpred j₂)
        (Nat.nth_mem_of_infinite hTpred j₁) ((Nat.nth_lt_nth hTpred).mpr hj12)

/-- For any infinite `T ⊆ Set.Ici 1`, `diffseqRamseySet (posDiffSet T) k r` is nonempty for all
`k r : ℕ`. -/
theorem nonempty_diffseqRamseySet_posDiffSet {T : Set ℕ} (hT : ∀ t ∈ T, 1 ≤ t)
    (hTinf : T.Infinite) (k r : ℕ) :
    (diffseqRamseySet (posDiffSet T) k r).Nonempty := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact nonempty_diffseqRamseySet_zero_length (posDiffSet T) r
  · have hTpred : (Set.ofPred (· ∈ T)).Infinite := by simpa using hTinf
    exact ⟨Nat.nth (· ∈ T) (r * (k - 1)), mem_diffseqRamseySet_iff.mpr
      ⟨hT _ (Nat.nth_mem_of_infinite hTpred (r * (k - 1))),
        diffseqArrow_posDiffSet hT hTinf hk r⟩⟩

/-- Upper bound `Δ(posDiffSet T, k; r) ≤ Nat.nth (· ∈ T) (r * (k - 1))` for infinite
`T ⊆ Set.Ici 1` and `1 ≤ k`. -/
theorem diffseqRamseyNumber_posDiffSet_le {T : Set ℕ} (hT : ∀ t ∈ T, 1 ≤ t)
    (hTinf : T.Infinite) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    diffseqRamseyNumber (posDiffSet T) k r ≤ Nat.nth (· ∈ T) (r * (k - 1)) := by
  have hTpred : (Set.ofPred (· ∈ T)).Infinite := by simpa using hTinf
  exact diffseqRamseyNumber_le (hT _ (Nat.nth_mem_of_infinite hTpred (r * (k - 1))))
    (diffseqArrow_posDiffSet hT hTinf hk r)

/-- For any infinite `T ⊆ Set.Ici 1`, `posDiffSet T` is `r`-accessible for every `r : ℕ`. -/
theorem isAccessible_posDiffSet {T : Set ℕ} (hT : ∀ t ∈ T, 1 ≤ t) (hTinf : T.Infinite)
    (r : ℕ) : IsAccessible (posDiffSet T) r := by
  rw [isAccessible_iff]
  intro c k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hasMonoDiffsequence_zero_iff.mpr ⟨c ⟨1, by simp⟩⟩
  · exact (diffseqArrow_iff.mp (diffseqArrow_posDiffSet hT hTinf hk r)
      (fun x ↦ c ⟨x.1, Set.Icc_subset_Ici_self x.2⟩)).mono_set Set.Icc_subset_Ici_self

/-- Sharpness witness for `∀ t ∈ T, 1 ≤ t` in `PaperLib.Combinatorics.diffseqArrow_posDiffSet`:
when `0 ∈ T` (e.g. `T = Set.univ`), `Nat.nth (· ∈ T) 0 = 0` fails the `r = 0, k = 1` arrow. -/
theorem not_diffseqArrow_posDiffSet_univ_zero :
    ¬ DiffseqArrow (posDiffSet Set.univ) (Nat.nth (· ∈ (Set.univ : Set ℕ)) (0 * (1 - 1))) 1 0 := by
  have h0 : Nat.nth (· ∈ (Set.univ : Set ℕ)) (0 * (1 - 1)) = 0 := by
    simp
  rw [h0]
  exact not_diffseqArrow_zero_one (posDiffSet Set.univ) 0

end MultiplesAndPosDiffSet

end PaperLib.Combinatorics
