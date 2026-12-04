module

public import PaperLib.Combinatorics.Ramsey.Diffsequence.Criteria

import PaperLib.Combinatorics.Ramsey.Diffsequence.Compactness

/-!
# Doubling Chains, the Landman–Robertson Bound, and Power Obstructions

This module establishes the doubling-chain inductive criterion for `2`-accessibility, proves the
Landman–Robertson exponential upper bound for powers of `2`, completes the full accessibility
classifications for integer power difference sets `PaperLib.Combinatorics.powerDiffSet`, and
verifies exact small diffsequence Ramsey numbers alongside a sparse doubling set disjoint from
powers of `2`:

1. **Doubling-chain inductive criterion**: if `1 ≤ m`, `1 ≤ C`, `{2 ^ t * C | t ≤ m} ⊆ D`, and
   `DiffseqArrow D N m 2`, then `DiffseqArrow D (N + 2 ^ m * C) (m + 1) 2`. Iterating this step
   yields nonemptiness of `diffseqRamseySet D k 2` for all `k` and hence `IsAccessible D 2`
   whenever `D` contains doubling chains of every length
   (`PaperLib.Combinatorics.isAccessible_of_doublingChain`).
2. **Landman–Robertson bound and power classification**: specializing to `powerDiffSet 2` yields
   `DiffseqArrow (powerDiffSet 2) (2 ^ k - 1) k 2` and
   `diffseqRamseyNumber₂ (powerDiffSet 2) k ≤ 2 ^ k - 1` for `1 ≤ k`, hence
   `IsAccessible (powerDiffSet 2) 2`. Combining this with the modular and non-divisibility
   obstructions completes `IsAccessible (powerDiffSet n) 2 ↔ n = 2` and
   `IsAccessible (powerDiffSet n) r ↔ r ≤ 1 ∨ (n = 2 ∧ r = 2)`.
3. **Small exact values and sparse doubling witnesses**: proves sharpness of `2 ^ k - 1` for
   `k ∈ {1, 2, 3}` (`Δ(powerDiffSet 2, 1) = 1`, `Δ(powerDiffSet 2, 2) = 3`,
   `Δ(powerDiffSet 2, 3) = 7`), and constructs `PaperLib.Combinatorics.sparseDoublingSet`, showing
   it is disjoint from `powerDiffSet 2` yet `2`-accessible.

## Main declarations

- `PaperLib.Combinatorics.diffseqArrow_doublingChain_step`,
  `PaperLib.Combinatorics.nonempty_diffseqRamseySet_doublingChain_succ`,
  `PaperLib.Combinatorics.diffseqRamseyNumber₂_doublingChain_succ_le`,
  `PaperLib.Combinatorics.nonempty_diffseqRamseySet_of_doublingChain`,
  `PaperLib.Combinatorics.isAccessible_of_doublingChain`.
- `PaperLib.Combinatorics.diffseqArrow_powerDiffSet_two`,
  `PaperLib.Combinatorics.nonempty_diffseqRamseySet_powerDiffSet_two`,
  `PaperLib.Combinatorics.diffseqRamseyNumber₂_powerDiffSet_two_le`,
  `PaperLib.Combinatorics.isAccessible_powerDiffSet_two`.
- `PaperLib.Combinatorics.isAccessible_powerDiffSet_two_iff`,
  `PaperLib.Combinatorics.isAccessible_powerDiffSet_iff`.
- `PaperLib.Combinatorics.diffseqRamseyNumber₂_powerDiffSet_two_one`,
  `PaperLib.Combinatorics.not_diffseqArrow_powerDiffSet_two_two_two`,
  `PaperLib.Combinatorics.diffseqRamseyNumber₂_powerDiffSet_two_two`,
  `PaperLib.Combinatorics.not_diffseqArrow_powerDiffSet_two_six_three`,
  `PaperLib.Combinatorics.diffseqRamseyNumber₂_powerDiffSet_two_three`.
- `PaperLib.Combinatorics.sparseDoublingSet`, `PaperLib.Combinatorics.sparseDoublingSet_def`,
  `PaperLib.Combinatorics.mem_sparseDoublingSet_iff`,
  `PaperLib.Combinatorics.two_pow_mul_three_pow_mem_sparseDoublingSet`,
  `PaperLib.Combinatorics.disjoint_sparseDoublingSet_powerDiffSet_two`,
  `PaperLib.Combinatorics.isAccessible_sparseDoublingSet`.

## References

* B. M. Landman and A. Robertson, *Ramsey Theory on the Integers*, Student Mathematical Library,
  Vol. 24, American Mathematical Society, 2003, doi:10.1090/stml/024.
* B. M. Landman and A. Robertson, *Avoiding monochromatic sequences with special gaps*, SIAM J.
  Discrete Math. 21 (2007), no. 3, 794–801, doi:10.1137/s0895480103422196.
-/

public section

namespace PaperLib.Combinatorics

/-! ### 1. Doubling-Chain Criterion and Landman–Robertson Bound -/

section DoublingChain

/-- Doubling-chain inductive step: if `1 ≤ m`, `1 ≤ C`, `{2 ^ t * C | t ≤ m} ⊆ D`, and
`DiffseqArrow D N m 2`, then `DiffseqArrow D (N + 2 ^ m * C) (m + 1) 2`. -/
theorem diffseqArrow_doublingChain_step {D : Set ℕ} {m C N : ℕ} (hm : 1 ≤ m) (hC : 1 ≤ C)
    (hD : ∀ t : ℕ, t ≤ m → 2 ^ t * C ∈ D) (hN : DiffseqArrow D N m 2) :
    DiffseqArrow D (N + 2 ^ m * C) (m + 1) 2 := by
  rw [diffseqArrow_iff]
  intro c
  let M := N + 2 ^ m * C
  have hsub : Set.Icc (1 : ℕ) N ⊆ Set.Icc (1 : ℕ) M :=
    Set.Icc_subset_Icc_right (Nat.le_add_right N _)
  obtain ⟨i, a, ha_mono⟩ :=
    hasMonoDiffsequence_iff.mp (diffseqArrow_iff.mp hN fun x ↦ c ⟨x.1, hsub x.2⟩)
  obtain ⟨ha, hca⟩ := isMonoDiffsequence_iff.mp ha_mono
  let last : ℕ := a ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  have hlast_mem : last ∈ Set.Icc (1 : ℕ) N := ha.mem ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  have hlast_le : last ≤ N := hlast_mem.2
  let b : ℕ → ℕ := fun t ↦ last + 2 ^ t * C
  have hb_mem : ∀ t : ℕ, t ≤ m → b t ∈ Set.Icc (1 : ℕ) M := by
    intro t ht
    have hpow : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) ht
    have hmul : 2 ^ t * C ≤ 2 ^ m * C := Nat.mul_le_mul_right C hpow
    exact ⟨le_trans hlast_mem.1 (Nat.le_add_right _ _), by
      dsimp only [b, M]; omega⟩
  by_cases hhit : ∃ t : ℕ, ∃ ht : t ≤ m, c ⟨b t, hb_mem t ht⟩ = i
  · obtain ⟨t, ht, hct⟩ := hhit
    let a' : Fin (m + 1) → ℕ := fun j ↦ if hj : j.1 < m then a ⟨j.1, hj⟩ else b t
    have ha'_mem : ∀ j : Fin (m + 1), a' j ∈ Set.Icc (1 : ℕ) M := by
      intro j
      dsimp only [a']
      split_ifs with hj
      · exact hsub (ha.mem ⟨j.1, hj⟩)
      · exact hb_mem t ht
    have hpos_step : 0 < 2 ^ t * C := Nat.mul_pos (Nat.pow_pos (by omega)) hC
    have ha'_mono : StrictMono a' := by
      intro j₁ j₂ hj12
      have hlt : j₁.1 < j₂.1 := hj12
      dsimp only [a']
      split_ifs with h1 h2 h2
      · exact ha.strictMono (by simp [Fin.lt_def, hlt])
      · have hle : (⟨j₁.1, h1⟩ : Fin m) ≤ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ :=
          Nat.le_sub_one_of_lt h1
        have hle_val : a ⟨j₁.1, h1⟩ ≤ last := ha.strictMono.monotone hle
        dsimp only [b]
        omega
      · exfalso; omega
      · exfalso; omega
    have ha'_diff : ∀ (j : ℕ) (hj : j + 1 < m + 1),
        a' ⟨j + 1, hj⟩ - a' ⟨j, Nat.lt_of_succ_lt hj⟩ ∈ D := by
      intro j hj
      dsimp only [a']
      split_ifs with h1 h2 h2
      · exact ha.sub_mem h1
      · exfalso; omega
      · have hj_eq : j = m - 1 := by omega
        have heq_idx : (⟨j, h2⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := by
          ext; exact hj_eq
        rw [heq_idx]
        have hdiff : b t - last = 2 ^ t * C := by dsimp only [b]; omega
        rw [hdiff]
        exact hD t ht
      · exfalso; omega
    refine hasMonoDiffsequence_iff.mpr
      ⟨i, a', isMonoDiffsequence_iff.mpr ⟨isDiffsequence_iff.mpr ⟨ha'_mem, ha'_mono, ha'_diff⟩,
        fun j ↦ ?_⟩⟩
    dsimp only [a']
    split_ifs with hj
    · exact hca ⟨j.1, hj⟩
    · exact hct
  · push Not at hhit
    let i' : Fin 2 := ⟨1 - i.val, by omega⟩
    have hb_color : ∀ (t : ℕ) (ht : t ≤ m), c ⟨b t, hb_mem t ht⟩ = i' := by
      intro t ht
      have hne := hhit t ht
      ext
      have hne_val : (c ⟨b t, hb_mem t ht⟩).val ≠ i.val := fun h ↦ hne (Fin.ext h)
      have hc_lt := (c ⟨b t, hb_mem t ht⟩).isLt
      have hi_lt := i.isLt
      dsimp only [i']
      omega
    have hb_mono : StrictMono (fun t : Fin (m + 1) ↦ b t.1) := by
      intro t₁ t₂ ht12
      have hpow : 2 ^ t₁.1 < 2 ^ t₂.1 := Nat.pow_lt_pow_right (by omega) ht12
      have hmul : 2 ^ t₁.1 * C < 2 ^ t₂.1 * C := Nat.mul_lt_mul_of_pos_right hpow hC
      dsimp only [b]
      omega
    have hb_diff : ∀ (j : ℕ), j + 1 < m + 1 → b (j + 1) - b j ∈ D := by
      intro j hj
      have hpow : 2 ^ (j + 1) * C = 2 ^ j * C + 2 ^ j * C := by
        rw [pow_succ', Nat.two_mul, Nat.add_mul]
      have hdiff : b (j + 1) - b j = 2 ^ j * C := by
        dsimp only [b]
        omega
      rw [hdiff]
      exact hD j (by omega)
    exact hasMonoDiffsequence_iff.mpr
      ⟨i', fun t : Fin (m + 1) ↦ b t.1,
        isMonoDiffsequence_iff.mpr
          ⟨isDiffsequence_iff.mpr ⟨fun t ↦ hb_mem t.1 (Nat.lt_succ_iff.mp t.2), hb_mono, hb_diff⟩,
            fun t ↦ hb_color t.1 (Nat.lt_succ_iff.mp t.2)⟩⟩

/-- Successor nonemptiness of `diffseqRamseySet D (m + 1) 2` from `diffseqRamseySet D m 2`
under a doubling chain `{2 ^ t * C | t ≤ m} ⊆ D` with `1 ≤ m` and `1 ≤ C`. -/
theorem nonempty_diffseqRamseySet_doublingChain_succ {D : Set ℕ} {m C : ℕ} (hm : 1 ≤ m)
    (hC : 1 ≤ C) (hD : ∀ t : ℕ, t ≤ m → 2 ^ t * C ∈ D)
    (hne : (diffseqRamseySet D m 2).Nonempty) :
    (diffseqRamseySet D (m + 1) 2).Nonempty :=
  ⟨diffseqRamseyNumber₂ D m + 2 ^ m * C, mem_diffseqRamseySet_iff.mpr
    ⟨le_trans (one_le_diffseqRamseyNumber hne)
        (diffseqRamseyNumber₂_def D m ▸ Nat.le_add_right _ _),
      diffseqArrow_doublingChain_step hm hC hD (diffseqArrow_diffseqRamseyNumber₂ hne)⟩⟩

/-- Inductive doubling-chain upper bound on the two-color diffsequence Ramsey number:
`Δ(D, m + 1) ≤ Δ(D, m) + 2 ^ m * C` when `1 ≤ m`, `1 ≤ C`, `{2 ^ t * C | t ≤ m} ⊆ D`, and
`diffseqRamseySet D m 2` is nonempty. -/
theorem diffseqRamseyNumber₂_doublingChain_succ_le {D : Set ℕ} {m C : ℕ} (hm : 1 ≤ m)
    (hC : 1 ≤ C) (hD : ∀ t : ℕ, t ≤ m → 2 ^ t * C ∈ D)
    (hne : (diffseqRamseySet D m 2).Nonempty) :
    diffseqRamseyNumber₂ D (m + 1) ≤ diffseqRamseyNumber₂ D m + 2 ^ m * C :=
  diffseqRamseyNumber₂_le
    (le_trans (one_le_diffseqRamseyNumber hne)
      (diffseqRamseyNumber₂_def D m ▸ Nat.le_add_right _ _))
    (diffseqArrow_doublingChain_step hm hC hD (diffseqArrow_diffseqRamseyNumber₂ hne))

/-- If `D` contains a doubling chain `{2 ^ t * C | t ≤ m}` with `1 ≤ C` for every `m ≥ 1`, then
`diffseqRamseySet D k 2` is nonempty for every `k : ℕ`. -/
theorem nonempty_diffseqRamseySet_of_doublingChain {D : Set ℕ}
    (hD : ∀ m : ℕ, 1 ≤ m → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, t ≤ m → 2 ^ t * C ∈ D) (k : ℕ) :
    (diffseqRamseySet D k 2).Nonempty := by
  induction k with
  | zero => exact nonempty_diffseqRamseySet_zero_length D 2
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact nonempty_diffseqRamseySet_one_length D 2
    · obtain ⟨C, hC, hDC⟩ := hD k hk
      exact nonempty_diffseqRamseySet_doublingChain_succ hk hC hDC ih

/-- Doubling-chain criterion for `2`-accessibility: if for every `m ≥ 1` there exists `C ≥ 1`
such that `2 ^ t * C ∈ D` for all `t ≤ m`, then `D` is `2`-accessible. -/
theorem isAccessible_of_doublingChain {D : Set ℕ}
    (hD : ∀ m : ℕ, 1 ≤ m → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, t ≤ m → 2 ^ t * C ∈ D) :
    IsAccessible D 2 :=
  isAccessible_iff_forall_nonempty_diffseqRamseySet.mpr
    (nonempty_diffseqRamseySet_of_doublingChain hD)

/-- Landman–Robertson finitary arrow bound for powers of `2`:
`(2 ^ k - 1) →_diff (powerDiffSet 2, k; 2)` for every `k ≥ 1`. -/
theorem diffseqArrow_powerDiffSet_two {k : ℕ} (hk : 1 ≤ k) :
    DiffseqArrow (powerDiffSet 2) (2 ^ k - 1) k 2 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact diffseqArrow_one_length_of_one_le le_rfl 2
    · have hstep := diffseqArrow_doublingChain_step hm le_rfl
        (D := powerDiffSet 2) (fun t _ ↦ by simp) (ih hm)
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have heq : 2 ^ m - 1 + 2 ^ m * 1 = 2 ^ (m + 1) - 1 := by
        rw [Nat.mul_one, pow_succ', Nat.two_mul]
        omega
      rwa [heq] at hstep

/-- For every `k : ℕ`, `diffseqRamseySet (powerDiffSet 2) k 2` is nonempty. -/
theorem nonempty_diffseqRamseySet_powerDiffSet_two (k : ℕ) :
    (diffseqRamseySet (powerDiffSet 2) k 2).Nonempty := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact nonempty_diffseqRamseySet_zero_length (powerDiffSet 2) 2
  · have hpow : 2 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hk
    exact ⟨2 ^ k - 1, mem_diffseqRamseySet_iff.mpr ⟨by omega, diffseqArrow_powerDiffSet_two hk⟩⟩

/-- Landman–Robertson exponential upper bound:
`Δ(powerDiffSet 2, k) ≤ 2 ^ k - 1` for every `k ≥ 1`. -/
theorem diffseqRamseyNumber₂_powerDiffSet_two_le {k : ℕ} (hk : 1 ≤ k) :
    diffseqRamseyNumber₂ (powerDiffSet 2) k ≤ 2 ^ k - 1 := by
  have hpow : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hk
  exact diffseqRamseyNumber₂_le (by omega) (diffseqArrow_powerDiffSet_two hk)

/-- The set `powerDiffSet 2 = {2 ^ i | i : ℕ}` of powers of `2` is `2`-accessible. -/
theorem isAccessible_powerDiffSet_two : IsAccessible (powerDiffSet 2) 2 :=
  isAccessible_iff_forall_nonempty_diffseqRamseySet.mpr nonempty_diffseqRamseySet_powerDiffSet_two

end DoublingChain

/-! ### 2. Full Accessibility Classification for Integer Powers -/

section PowerClassification

/-- Among integer power difference sets `powerDiffSet n = {n ^ i | i : ℕ}`, `2`-accessibility
holds if and only if `n = 2`. -/
theorem isAccessible_powerDiffSet_two_iff {n : ℕ} :
    IsAccessible (powerDiffSet n) 2 ↔ n = 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hn
    exact not_isAccessible_powerDiffSet_two_of_ne_two hn h
  · rintro rfl
    exact isAccessible_powerDiffSet_two

/-- Full accessibility classification of `powerDiffSet n`: `IsAccessible (powerDiffSet n) r`
holds if and only if `r ≤ 1`, or `n = 2` and `r = 2`. -/
theorem isAccessible_powerDiffSet_iff {n r : ℕ} :
    IsAccessible (powerDiffSet n) r ↔ r ≤ 1 ∨ (n = 2 ∧ r = 2) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hr : r ≤ 1
    · exact Or.inl hr
    · have hr2 : 2 ≤ r := by omega
      have hn : n = 2 := isAccessible_powerDiffSet_two_iff.mp (h.mono_colors hr2)
      subst hn
      by_contra hnot
      have hr3 : 3 ≤ r := by omega
      exact not_isAccessible_powerDiffSet_two_of_three_le hr3 h
  · rintro (hr | ⟨rfl, rfl⟩)
    · exact isAccessible_powerDiffSet_of_le_one hr
    · exact isAccessible_powerDiffSet_two

end PowerClassification

/-! ### 3. Small Exact Values and Sparse Doubling Witnesses -/

section Witnesses

private lemma not_three_dvd_two_pow (i : ℕ) : ¬ 3 ∣ 2 ^ i := by
  rw [Nat.dvd_iff_mod_eq_zero]
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod]
    omega

private lemma three_notMem_powerDiffSet_two : (3 : ℕ) ∉ powerDiffSet 2 := by
  rw [mem_powerDiffSet_iff]
  rintro ⟨i, hi⟩
  exact not_three_dvd_two_pow i ⟨1, by omega⟩

/-- Exact Landman–Robertson threshold at `k = 1`: `Δ(powerDiffSet 2, 1) = 1`. -/
theorem diffseqRamseyNumber₂_powerDiffSet_two_one :
    diffseqRamseyNumber₂ (powerDiffSet 2) 1 = 1 :=
  diffseqRamseyNumber₂_one_length (powerDiffSet 2)

/-- Witness refuting `DiffseqArrow (powerDiffSet 2) 2 2 2`. -/
theorem not_diffseqArrow_powerDiffSet_two_two_two :
    ¬ DiffseqArrow (powerDiffSet 2) 2 2 2 := by
  let c : ℕ → Fin 2 := fun x ↦ if x = 1 then 0 else 1
  refine not_diffseqArrow_of_coloring c ?_
  rw [hasMonoDiffsequence_nat_iff]
  rintro ⟨_, a, ha, hc⟩
  have ha0 := ha.mem ⟨0, by omega⟩
  have ha1 := ha.mem ⟨1, by omega⟩
  have hlt : a ⟨0, by omega⟩ < a ⟨1, by omega⟩ := ha.strictMono (by simp [Fin.lt_def])
  simp only [Set.mem_Icc] at ha0 ha1
  have ha0_eq : a ⟨0, by omega⟩ = 1 := by omega
  have ha1_eq : a ⟨1, by omega⟩ = 2 := by omega
  have hc0 := hc ⟨0, by omega⟩
  have hc1 := hc ⟨1, by omega⟩
  rw [ha0_eq] at hc0
  rw [ha1_eq] at hc1
  dsimp only [c] at hc0 hc1
  simp only [↓reduceIte] at hc0
  have heq : (0 : Fin 2) = 1 := hc0.trans hc1.symm
  exact absurd heq (by decide)

/-- Exact Landman–Robertson threshold at `k = 2`: `Δ(powerDiffSet 2, 2) = 3`. -/
theorem diffseqRamseyNumber₂_powerDiffSet_two_two :
    diffseqRamseyNumber₂ (powerDiffSet 2) 2 = 3 := by
  have hub := diffseqRamseyNumber₂_powerDiffSet_two_le (k := 2) (by omega)
  have hlb := lt_diffseqRamseyNumber₂ (nonempty_diffseqRamseySet_powerDiffSet_two 2)
    not_diffseqArrow_powerDiffSet_two_two_two
  omega

/-- Witness refuting `DiffseqArrow (powerDiffSet 2) 6 3 2`. -/
theorem not_diffseqArrow_powerDiffSet_two_six_three :
    ¬ DiffseqArrow (powerDiffSet 2) 6 3 2 := by
  let c : ℕ → Fin 2 := fun x ↦ if x = 2 ∨ x = 3 ∨ x = 6 then 1 else 0
  refine not_diffseqArrow_of_coloring c ?_
  rw [hasMonoDiffsequence_nat_iff]
  rintro ⟨i, a, ha, hc⟩
  have hx0 := ha.mem ⟨0, by omega⟩
  have hx1 := ha.mem ⟨1, by omega⟩
  have hx2 := ha.mem ⟨2, by omega⟩
  simp only [Set.mem_Icc] at hx0 hx1 hx2
  have h01 : a ⟨0, by omega⟩ < a ⟨1, by omega⟩ := ha.strictMono (by simp [Fin.lt_def])
  have h12 : a ⟨1, by omega⟩ < a ⟨2, by omega⟩ := ha.strictMono (by simp [Fin.lt_def])
  have hc0 : (c (a ⟨0, by omega⟩)).val = i.val := congrArg Fin.val (hc ⟨0, by omega⟩)
  have hc1 : (c (a ⟨1, by omega⟩)).val = i.val := congrArg Fin.val (hc ⟨1, by omega⟩)
  have hc2 : (c (a ⟨2, by omega⟩)).val = i.val := congrArg Fin.val (hc ⟨2, by omega⟩)
  rcases Nat.eq_zero_or_pos i.val with hi | hi
  · have hnot0 : ¬ (a ⟨0, by omega⟩ = 2 ∨ a ⟨0, by omega⟩ = 3 ∨ a ⟨0, by omega⟩ = 6) := by
      dsimp only [c] at hc0; split_ifs at hc0 <;> omega
    have hnot1 : ¬ (a ⟨1, by omega⟩ = 2 ∨ a ⟨1, by omega⟩ = 3 ∨ a ⟨1, by omega⟩ = 6) := by
      dsimp only [c] at hc1; split_ifs at hc1 <;> omega
    have hnot2 : ¬ (a ⟨2, by omega⟩ = 2 ∨ a ⟨2, by omega⟩ = 3 ∨ a ⟨2, by omega⟩ = 6) := by
      dsimp only [c] at hc2; split_ifs at hc2 <;> omega
    have hdiff_eq : a ⟨1, by omega⟩ - a ⟨0, by omega⟩ = 3 := by omega
    have hmem : (3 : ℕ) ∈ powerDiffSet 2 := by
      rw [← hdiff_eq]
      exact ha.sub_mem (by omega : 0 + 1 < 3)
    exact three_notMem_powerDiffSet_two hmem
  · have hpos0 : a ⟨0, by omega⟩ = 2 ∨ a ⟨0, by omega⟩ = 3 ∨ a ⟨0, by omega⟩ = 6 := by
      dsimp only [c] at hc0; split_ifs at hc0 <;> omega
    have hpos1 : a ⟨1, by omega⟩ = 2 ∨ a ⟨1, by omega⟩ = 3 ∨ a ⟨1, by omega⟩ = 6 := by
      dsimp only [c] at hc1; split_ifs at hc1 <;> omega
    have hpos2 : a ⟨2, by omega⟩ = 2 ∨ a ⟨2, by omega⟩ = 3 ∨ a ⟨2, by omega⟩ = 6 := by
      dsimp only [c] at hc2; split_ifs at hc2 <;> omega
    have hdiff_eq : a ⟨2, by omega⟩ - a ⟨1, by omega⟩ = 3 := by omega
    have hmem : (3 : ℕ) ∈ powerDiffSet 2 := by
      rw [← hdiff_eq]
      exact ha.sub_mem (by omega : 1 + 1 < 3)
    exact three_notMem_powerDiffSet_two hmem

/-- Exact Landman–Robertson threshold at `k = 3`: `Δ(powerDiffSet 2, 3) = 7`. -/
theorem diffseqRamseyNumber₂_powerDiffSet_two_three :
    diffseqRamseyNumber₂ (powerDiffSet 2) 3 = 7 := by
  have hub := diffseqRamseyNumber₂_powerDiffSet_two_le (k := 3) (by omega)
  have hlb := lt_diffseqRamseyNumber₂ (nonempty_diffseqRamseySet_powerDiffSet_two 3)
    not_diffseqArrow_powerDiffSet_two_six_three
  omega

/-- Sparse doubling set `{2 ^ t * 3 ^ m | m ≥ 1, t ≤ m}`, which is disjoint from all powers of
`2` yet contains doubling chains of every finite length. -/
def sparseDoublingSet : Set ℕ :=
  {d | ∃ m : ℕ, 1 ≤ m ∧ ∃ t : ℕ, t ≤ m ∧ d = 2 ^ t * 3 ^ m}

/-- Definitional equality for `PaperLib.Combinatorics.sparseDoublingSet`. -/
theorem sparseDoublingSet_def :
    sparseDoublingSet = {d | ∃ m : ℕ, 1 ≤ m ∧ ∃ t : ℕ, t ≤ m ∧ d = 2 ^ t * 3 ^ m} := by rfl

/-- Membership characterization for `PaperLib.Combinatorics.sparseDoublingSet`. -/
@[grind =] theorem mem_sparseDoublingSet_iff {d : ℕ} :
    d ∈ sparseDoublingSet ↔ ∃ m : ℕ, 1 ≤ m ∧ ∃ t : ℕ, t ≤ m ∧ d = 2 ^ t * 3 ^ m := by
  exact Iff.rfl

/-- Every term `2 ^ t * 3 ^ m` with `1 ≤ m` and `t ≤ m` belongs to
`PaperLib.Combinatorics.sparseDoublingSet`. -/
theorem two_pow_mul_three_pow_mem_sparseDoublingSet {m t : ℕ} (hm : 1 ≤ m) (ht : t ≤ m) :
    2 ^ t * 3 ^ m ∈ sparseDoublingSet :=
  ⟨m, hm, t, ht, rfl⟩

/-- `PaperLib.Combinatorics.sparseDoublingSet` is disjoint from
`PaperLib.Combinatorics.powerDiffSet 2`. -/
theorem disjoint_sparseDoublingSet_powerDiffSet_two :
    Disjoint sparseDoublingSet (powerDiffSet 2) := by
  refine Set.disjoint_left.mpr ?_
  rintro d ⟨m, hm, t, _, rfl⟩ hpow
  obtain ⟨i, hi⟩ := mem_powerDiffSet_iff.mp hpow
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hdvd : 3 ∣ 2 ^ i := by
    refine ⟨2 ^ t * 3 ^ m', ?_⟩
    rw [← hi, pow_succ', Nat.mul_left_comm (2 ^ t) 3 (3 ^ m')]
  exact not_three_dvd_two_pow i hdvd

/-- `PaperLib.Combinatorics.sparseDoublingSet` is `2`-accessible via the doubling-chain
criterion. -/
theorem isAccessible_sparseDoublingSet : IsAccessible sparseDoublingSet 2 :=
  isAccessible_of_doublingChain fun m hm ↦
    ⟨3 ^ m, Nat.one_le_pow m 3 (by omega),
      fun _ ht ↦ two_pow_mul_three_pow_mem_sparseDoublingSet hm ht⟩

end Witnesses

end PaperLib.Combinatorics
