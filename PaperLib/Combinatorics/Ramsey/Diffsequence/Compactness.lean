module

public import PaperLib.Combinatorics.Ramsey.Diffsequence.Basic

import Mathlib.Topology.Compactness.Compact

/-!
# Topological Compactness for Diffsequence Accessibility

This module proves the Tychonoff compactness equivalence between global `r`-accessibility on
`Set.Ici 1` and the existence of finite diffsequence Ramsey thresholds `DiffseqArrow D N k r` for
every length `k : ℕ`, together with the minimal obstruction-length characterization for
non-accessibility:

1. **Product-space avoidance family**: equip `Fin r` with its discrete topology and
   `Set.Ici (1 : ℕ) → Fin r` with the compact product topology; for each `N`, the set of
   colorings whose restriction to `Set.Icc 1 N` avoids monochromatic `D`-diffsequences of length `k`
   is closed and nested (`N + 1 ⊆ N`).
2. **Compactness equivalence**: `IsAccessible D r` holds if and only if for every `k : ℕ`, there
   exists `N ≥ 1` with `DiffseqArrow D N k r` (equivalently, `(diffseqRamseySet D k r).Nonempty`),
   ensuring `1 ≤ diffseqRamseyNumber D k r` and `DiffseqArrow D (diffseqRamseyNumber D k r) k r`.
3. **Minimal obstruction length and witnesses**: when `¬ IsAccessible D r`, necessarily `1 ≤ r`
   and the least length `sInf {k : ℕ | diffseqRamseySet D k r = ∅}` satisfies `2 ≤ k₀`, fails
   `DiffseqArrow D N k₀ r` for every `N ≥ 1`, and admits an avoiding `r`-coloring; concrete tests
   verify `¬ IsAccessible (∅ : Set ℕ) r` and `k₀ = 2` for every `r ≥ 1`.

## Main declarations

- `PaperLib.Combinatorics.exists_coloring_not_hasMonoDiffsequence_of_forall_not_diffseqArrow`
- `PaperLib.Combinatorics.exists_nat_coloring_not_hasMonoDiffsequence_of_diffseqRamseySet_eq_empty`
- `PaperLib.Combinatorics.IsAccessible.exists_diffseqArrow`
- `PaperLib.Combinatorics.isAccessible_iff_forall_exists_diffseqArrow`
- `PaperLib.Combinatorics.IsAccessible.nonempty_diffseqRamseySet`
- `PaperLib.Combinatorics.isAccessible_iff_forall_nonempty_diffseqRamseySet`
- `PaperLib.Combinatorics.IsAccessible.one_le_diffseqRamseyNumber`
- `PaperLib.Combinatorics.IsAccessible.diffseqArrow_diffseqRamseyNumber`
- `PaperLib.Combinatorics.diffseqRamseySet_eq_empty_iff`
- `PaperLib.Combinatorics.not_isAccessible_iff_exists_diffseqRamseySet_eq_empty`
- `PaperLib.Combinatorics.least_obstruction_length_spec`
- `PaperLib.Combinatorics.exists_least_obstruction_length_of_not_isAccessible`
- `PaperLib.Combinatorics.not_isAccessible_of_disjoint_Ioi`
- `PaperLib.Combinatorics.least_obstruction_length_of_disjoint_Ioi`
- `PaperLib.Combinatorics.not_isAccessible_empty_of_one_le`
- `PaperLib.Combinatorics.least_obstruction_length_empty`
- `PaperLib.Combinatorics.nonempty_diffseqRamseySet_singleton_two_one`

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

/-! ### 1. Product-Space Avoidance Family and Compactness -/

section Compactness

private def avoidanceSet (D : Set ℕ) (N k r : ℕ) : Set (Set.Ici (1 : ℕ) → Fin r) :=
  {c | ¬ HasMonoDiffsequence D (Set.Icc 1 N) (fun x : Set.Icc 1 N ↦ c ⟨x.1, x.2.1⟩) k}

private lemma isClosed_avoidanceSet (D : Set ℕ) (N k r : ℕ) :
    IsClosed (avoidanceSet D N k r) := by
  have heq : avoidanceSet D N k r =
      ⋂ (i : Fin r) (a : Fin k → ℕ) (ha : IsDiffsequence D (Set.Icc 1 N) a),
        ⋃ j : Fin k, {c : Set.Ici (1 : ℕ) → Fin r | c ⟨a j, (ha.mem j).1⟩ ≠ i} := by
    ext c
    simp only [avoidanceSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      hasMonoDiffsequence_iff, isMonoDiffsequence_iff]
    constructor
    · intro hc i a ha
      by_contra hcon
      push Not at hcon
      exact hc ⟨i, a, ha, hcon⟩
    · rintro hc ⟨i, a, ha, hca⟩
      obtain ⟨j, hj⟩ := hc i a ha
      exact hj (hca j)
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun a ↦ isClosed_iInter fun ha ↦
    isClosed_iUnion_of_finite fun j ↦ ?_
  have hpre : {c : Set.Ici (1 : ℕ) → Fin r | c ⟨a j, (ha.mem j).1⟩ ≠ i} =
      (fun c : Set.Ici (1 : ℕ) → Fin r ↦ c ⟨a j, (ha.mem j).1⟩) ⁻¹' ({i}ᶜ) := rfl
  rw [hpre]
  exact (isClosed_discrete ({i}ᶜ : Set (Fin r))).preimage
    (continuous_apply (⟨a j, (ha.mem j).1⟩ : Set.Ici (1 : ℕ)))

private lemma avoidanceSet_succ_subset (D : Set ℕ) (N k r : ℕ) :
    avoidanceSet D (N + 1) k r ⊆ avoidanceSet D N k r := by
  intro c hc hmono
  exact hc (hmono.mono_set (Set.Icc_subset_Icc_right (Nat.le_succ N)))

private lemma avoidanceSet_nonempty {D : Set ℕ} {N k r : ℕ} (hr : 1 ≤ r)
    (hnot : ¬ DiffseqArrow D N k r) : (avoidanceSet D N k r).Nonempty := by
  rw [diffseqArrow_iff] at hnot
  push Not at hnot
  obtain ⟨f, hf⟩ := hnot
  let c : Set.Ici (1 : ℕ) → Fin r := fun x ↦
    if hx : x.1 ≤ N then f ⟨x.1, x.2, hx⟩ else ⟨0, hr⟩
  refine ⟨c, fun hmono ↦ hf ?_⟩
  have hfeq : (fun x : Set.Icc (1 : ℕ) N ↦ c ⟨x.1, x.2.1⟩) = f := by
    funext x
    dsimp only [c]
    split_ifs with hx
    · rfl
    · exact absurd x.2.2 hx
  rwa [hfeq] at hmono

/-- Tychonoff compactness lifting of finitary avoidance: if `1 ≤ r` and `DiffseqArrow D N k r`
fails for every `N ≥ 1`, then there exists an infinite `r`-coloring `c : Set.Ici 1 → Fin r`
admitting no monochromatic `D`-diffsequence of length `k`. -/
theorem exists_coloring_not_hasMonoDiffsequence_of_forall_not_diffseqArrow
    {D : Set ℕ} {k r : ℕ} (hr : 1 ≤ r)
    (hnot : ∀ N : ℕ, 1 ≤ N → ¬ DiffseqArrow D N k r) :
    ∃ c : Set.Ici (1 : ℕ) → Fin r, ¬ HasMonoDiffsequence D (Set.Ici 1) c k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd (diffseqArrow_zero_length_of_one_le 1 hr) (hnot 1 le_rfl)
  have hne : (⋂ n : ℕ, avoidanceSet D (n + 1) k r).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ avoidanceSet D (n + 1) k r)
      (fun n ↦ avoidanceSet_succ_subset D (n + 1) k r)
      (fun n ↦ avoidanceSet_nonempty hr (hnot (n + 1) (Nat.le_add_left 1 n)))
      (isClosed_avoidanceSet D 1 k r).isCompact
      (fun n ↦ isClosed_avoidanceSet D (n + 1) k r)
  obtain ⟨c, hc⟩ := hne
  refine ⟨c, fun hmono ↦ ?_⟩
  rw [hasMonoDiffsequence_iff] at hmono
  obtain ⟨i, a, ha⟩ := hmono
  rw [isMonoDiffsequence_iff] at ha
  obtain ⟨hseq, hca⟩ := ha
  let N : ℕ := a ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  have hmemN : ∀ j : Fin k, a j ∈ Set.Icc 1 (N + 1) := by
    intro j
    refine ⟨hseq.mem j, ?_⟩
    have hj : j ≤ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ :=
      Nat.le_sub_one_of_lt j.2
    exact le_trans (hseq.strictMono.monotone hj) (Nat.le_succ N)
  have hseqN : IsDiffsequence D (Set.Icc 1 (N + 1)) a :=
    isDiffsequence_iff.mpr ⟨hmemN, hseq.strictMono, fun _ hj ↦ hseq.sub_mem hj⟩
  have hcN := Set.mem_iInter.mp hc N
  exact hcN (hasMonoDiffsequence_iff.mpr ⟨i, a, isMonoDiffsequence_iff.mpr ⟨hseqN, hca⟩⟩)

/-- Characterization of emptiness of `PaperLib.Combinatorics.diffseqRamseySet` as failure of
`PaperLib.Combinatorics.DiffseqArrow` for every positive threshold `N ≥ 1`. -/
theorem diffseqRamseySet_eq_empty_iff {D : Set ℕ} {k r : ℕ} :
    diffseqRamseySet D k r = ∅ ↔ ∀ N : ℕ, 1 ≤ N → ¬ DiffseqArrow D N k r := by
  simp only [Set.eq_empty_iff_forall_notMem, mem_diffseqRamseySet_iff, not_and]

/-- Global `ℕ`-coloring version of compactness avoidance: if `diffseqRamseySet D k r = ∅` (which
forces `1 ≤ r`), there exists `c : ℕ → Fin r` whose restriction to `Set.Ici 1` admits no
monochromatic `D`-diffsequence of length `k`. -/
theorem exists_nat_coloring_not_hasMonoDiffsequence_of_diffseqRamseySet_eq_empty
    {D : Set ℕ} {k r : ℕ} (hemp : diffseqRamseySet D k r = ∅) :
    ∃ c : ℕ → Fin r,
      ¬ HasMonoDiffsequence D (Set.Ici 1) (fun x : Set.Ici 1 ↦ c x.1) k := by
  have hr : 1 ≤ r := by
    by_contra hr0
    have h0 : r = 0 := by omega
    subst h0
    have hne := nonempty_diffseqRamseySet_zero_colors D k
    rw [hemp] at hne
    simp at hne
  have hnot := diffseqRamseySet_eq_empty_iff.mp hemp
  obtain ⟨c₀, hc₀⟩ := exists_coloring_not_hasMonoDiffsequence_of_forall_not_diffseqArrow hr hnot
  let c : ℕ → Fin r := fun n ↦ if hn : 1 ≤ n then c₀ ⟨n, hn⟩ else ⟨0, hr⟩
  refine ⟨c, ?_⟩
  have hceq : (fun x : Set.Ici (1 : ℕ) ↦ c x.1) = c₀ := by
    funext x
    dsimp only [c]
    split_ifs with hx
    · rfl
    · exact absurd x.2 hx
  rwa [hceq]

/-- Compactness forward implication: if `D` is `r`-accessible, then for every `k : ℕ` there
exists a positive finite threshold `N ≥ 1` satisfying `DiffseqArrow D N k r`. -/
theorem IsAccessible.exists_diffseqArrow {D : Set ℕ} {r : ℕ} (h : IsAccessible D r)
    (k : ℕ) : ∃ N : ℕ, 1 ≤ N ∧ DiffseqArrow D N k r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨1, le_rfl, diffseqArrow_zero_colors_of_one_le le_rfl k⟩
  · by_contra hnot
    push Not at hnot
    obtain ⟨c, hc⟩ := exists_coloring_not_hasMonoDiffsequence_of_forall_not_diffseqArrow hr hnot
    exact hc (isAccessible_iff.mp h c k)

/-- Compactness equivalence for accessibility: `D` is `r`-accessible if and only if for every
`k : ℕ`, there exists `N ≥ 1` with `DiffseqArrow D N k r`. -/
theorem isAccessible_iff_forall_exists_diffseqArrow {D : Set ℕ} {r : ℕ} :
    IsAccessible D r ↔ ∀ k : ℕ, ∃ N : ℕ, 1 ≤ N ∧ DiffseqArrow D N k r := by
  refine ⟨fun h k ↦ h.exists_diffseqArrow k, fun h ↦ isAccessible_iff.mpr fun c k ↦ ?_⟩
  obtain ⟨N, _, harrow⟩ := h k
  have hsub : Set.Icc (1 : ℕ) N ⊆ Set.Ici 1 := fun _ hx ↦ hx.1
  exact (diffseqArrow_iff.mp harrow fun x ↦ c ⟨x.1, hsub x.2⟩).mono_set hsub

/-- Every `r`-accessible difference set `D` has nonempty finite Ramsey threshold set
`diffseqRamseySet D k r` for every `k : ℕ`. -/
theorem IsAccessible.nonempty_diffseqRamseySet {D : Set ℕ} {r : ℕ}
    (h : IsAccessible D r) (k : ℕ) : (diffseqRamseySet D k r).Nonempty := by
  obtain ⟨N, hN, harrow⟩ := h.exists_diffseqArrow k
  exact ⟨N, mem_diffseqRamseySet_iff.mpr ⟨hN, harrow⟩⟩

/-- Compactness characterization in terms of Ramsey threshold sets: `IsAccessible D r` holds if
and only if `diffseqRamseySet D k r` is nonempty for every `k : ℕ`. -/
theorem isAccessible_iff_forall_nonempty_diffseqRamseySet {D : Set ℕ} {r : ℕ} :
    IsAccessible D r ↔ ∀ k : ℕ, (diffseqRamseySet D k r).Nonempty := by
  simp only [isAccessible_iff_forall_exists_diffseqArrow, Set.Nonempty, mem_diffseqRamseySet_iff]

/-- When `D` is `r`-accessible, every diffsequence Ramsey number `Δ(D, k; r)` satisfies
`1 ≤ Δ(D, k; r)`. -/
theorem IsAccessible.one_le_diffseqRamseyNumber {D : Set ℕ} {r : ℕ}
    (h : IsAccessible D r) (k : ℕ) : 1 ≤ diffseqRamseyNumber D k r :=
  PaperLib.Combinatorics.one_le_diffseqRamseyNumber (h.nonempty_diffseqRamseySet k)

/-- When `D` is `r`-accessible, the diffsequence Ramsey number `Δ(D, k; r)` attains the finitary
arrow relation `DiffseqArrow D (diffseqRamseyNumber D k r) k r` for every `k : ℕ`. -/
theorem IsAccessible.diffseqArrow_diffseqRamseyNumber {D : Set ℕ} {r : ℕ}
    (h : IsAccessible D r) (k : ℕ) : DiffseqArrow D (diffseqRamseyNumber D k r) k r :=
  PaperLib.Combinatorics.diffseqArrow_diffseqRamseyNumber (h.nonempty_diffseqRamseySet k)

end Compactness

/-! ### 2. Minimal Obstruction Length and Concrete Witnesses -/

section ObstructionLength

/-- Characterization of non-accessibility: `¬ IsAccessible D r` holds if and only if `1 ≤ r` and
there exists a length `k ≥ 2` with `diffseqRamseySet D k r = ∅`. -/
theorem not_isAccessible_iff_exists_diffseqRamseySet_eq_empty {D : Set ℕ} {r : ℕ} :
    ¬ IsAccessible D r ↔ 1 ≤ r ∧ ∃ k : ℕ, 2 ≤ k ∧ diffseqRamseySet D k r = ∅ := by
  constructor
  · intro hnot
    have hr : 1 ≤ r := by
      by_contra hr0
      have h0 : r = 0 := by omega
      subst h0
      exact hnot (isAccessible_zero D)
    rw [isAccessible_iff_forall_nonempty_diffseqRamseySet] at hnot
    push Not at hnot
    obtain ⟨k, hk⟩ := hnot
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · exact absurd (nonempty_diffseqRamseySet_zero_length D r) (by simp [hk])
      · exact absurd (nonempty_diffseqRamseySet_one_length D r) (by simp [hk])
    exact ⟨hr, k, hk2, hk⟩
  · rintro ⟨_, k, _, hk⟩ hacc
    have hne := hacc.nonempty_diffseqRamseySet k
    rw [hk] at hne
    simp at hne

/-- Specification of the least obstruction length `k₀ := sInf {k : ℕ | diffseqRamseySet D k r = ∅}`
when `¬ IsAccessible D r`: `1 ≤ r`, `2 ≤ k₀`, `DiffseqArrow D N k₀ r` fails for all `N ≥ 1`,
every `k < k₀` has nonempty `diffseqRamseySet D k r`, and there exists an `r`-coloring of
`Set.Ici 1` avoiding monochromatic `D`-diffsequences of length `k₀`. -/
theorem least_obstruction_length_spec {D : Set ℕ} {r : ℕ} (h : ¬ IsAccessible D r) :
    1 ≤ r ∧
      2 ≤ sInf {k : ℕ | diffseqRamseySet D k r = ∅} ∧
      (∀ N : ℕ, 1 ≤ N →
        ¬ DiffseqArrow D N (sInf {k : ℕ | diffseqRamseySet D k r = ∅}) r) ∧
      (∀ k : ℕ, k < sInf {k : ℕ | diffseqRamseySet D k r = ∅} →
        (diffseqRamseySet D k r).Nonempty) ∧
      ∃ c : Set.Ici (1 : ℕ) → Fin r,
        ¬ HasMonoDiffsequence D (Set.Ici 1) c
          (sInf {k : ℕ | diffseqRamseySet D k r = ∅}) := by
  obtain ⟨hr, k₁, _, hemp₁⟩ := not_isAccessible_iff_exists_diffseqRamseySet_eq_empty.mp h
  let S : Set ℕ := {k : ℕ | diffseqRamseySet D k r = ∅}
  let k₀ : ℕ := sInf S
  have hk₀mem : k₀ ∈ S := Nat.sInf_mem ⟨k₁, hemp₁⟩
  have hk₀emp : diffseqRamseySet D k₀ r = ∅ := hk₀mem
  have hk₀ge : 2 ≤ k₀ := by
    by_contra hklt
    have hk01 : k₀ = 0 ∨ k₀ = 1 := by omega
    rcases hk01 with h0 | h1
    · have hne := nonempty_diffseqRamseySet_zero_length D r
      rw [← h0, hk₀emp] at hne
      simp at hne
    · have hne := nonempty_diffseqRamseySet_one_length D r
      rw [← h1, hk₀emp] at hne
      simp at hne
  have hnot : ∀ N : ℕ, 1 ≤ N → ¬ DiffseqArrow D N k₀ r :=
    diffseqRamseySet_eq_empty_iff.mp hk₀emp
  have hlt : ∀ k : ℕ, k < k₀ → (diffseqRamseySet D k r).Nonempty := by
    intro k hk
    rw [Set.nonempty_iff_ne_empty]
    intro hkemp
    exact Nat.notMem_of_lt_sInf hk hkemp
  obtain ⟨c, hc⟩ := exists_coloring_not_hasMonoDiffsequence_of_forall_not_diffseqArrow hr hnot
  exact ⟨hr, hk₀ge, hnot, hlt, c, hc⟩

/-- Existence of a minimal obstruction length `k₀ ≥ 2` and an infinite avoiding `r`-coloring
whenever `D` is not `r`-accessible. -/
theorem exists_least_obstruction_length_of_not_isAccessible {D : Set ℕ} {r : ℕ}
    (h : ¬ IsAccessible D r) :
    1 ≤ r ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ (∀ N : ℕ, 1 ≤ N → ¬ DiffseqArrow D N k₀ r) ∧
      (∀ k : ℕ, k < k₀ → (diffseqRamseySet D k r).Nonempty) ∧
      ∃ c : Set.Ici (1 : ℕ) → Fin r, ¬ HasMonoDiffsequence D (Set.Ici 1) c k₀ := by
  obtain ⟨hr, hk₀, hnot, hlt, hc⟩ := least_obstruction_length_spec h
  exact ⟨hr, sInf {k : ℕ | diffseqRamseySet D k r = ∅}, hk₀, hnot, hlt, hc⟩

/-- Any difference set `D` containing no positive integer (`Disjoint D (Set.Ioi 0)`) fails to be
`r`-accessible for every `r ≥ 1`. -/
theorem not_isAccessible_of_disjoint_Ioi {D : Set ℕ} {r : ℕ}
    (hD : Disjoint D (Set.Ioi 0)) (hr : 1 ≤ r) : ¬ IsAccessible D r :=
  not_isAccessible_iff_exists_diffseqRamseySet_eq_empty.mpr
    ⟨hr, 2, le_rfl, diffseqRamseySet_eq_empty_of_disjoint_Ioi hD le_rfl hr⟩

/-- When `Disjoint D (Set.Ioi 0)` and `1 ≤ r`, the least obstruction length equals `2`. -/
theorem least_obstruction_length_of_disjoint_Ioi {D : Set ℕ} {r : ℕ}
    (hD : Disjoint D (Set.Ioi 0)) (hr : 1 ≤ r) :
    sInf {k : ℕ | diffseqRamseySet D k r = ∅} = 2 := by
  have hnot := not_isAccessible_of_disjoint_Ioi hD hr
  have hge := (least_obstruction_length_spec hnot).2.1
  have hle : sInf {k : ℕ | diffseqRamseySet D k r = ∅} ≤ 2 :=
    Nat.sInf_le (diffseqRamseySet_eq_empty_of_disjoint_Ioi hD le_rfl hr)
  exact le_antisymm hle hge

/-- Concrete witness: the empty difference set is not `r`-accessible for any `r ≥ 1`. -/
theorem not_isAccessible_empty_of_one_le {r : ℕ} (hr : 1 ≤ r) :
    ¬ IsAccessible (∅ : Set ℕ) r :=
  not_isAccessible_of_disjoint_Ioi (Set.empty_disjoint _) hr

/-- Concrete witness: for `D = ∅` and any `r ≥ 1`, the least obstruction length is `2`. -/
theorem least_obstruction_length_empty {r : ℕ} (hr : 1 ≤ r) :
    sInf {k : ℕ | diffseqRamseySet (∅ : Set ℕ) k r = ∅} = 2 :=
  least_obstruction_length_of_disjoint_Ioi (Set.empty_disjoint _) hr

/-- Concrete positive witness: `{2}` has nonempty finite Ramsey threshold set
`diffseqRamseySet {2} k 1` for every `k : ℕ`. -/
theorem nonempty_diffseqRamseySet_singleton_two_one (k : ℕ) :
    (diffseqRamseySet {2} k 1).Nonempty :=
  (isAccessible_one_iff.mpr ⟨2, by simp⟩).nonempty_diffseqRamseySet k

end ObstructionLength

end PaperLib.Combinatorics
