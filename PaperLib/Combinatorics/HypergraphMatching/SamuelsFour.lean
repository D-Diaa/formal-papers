/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.HypergraphMatching.SamuelsFourCurves

/-!
# Samuels's Conjecture for Four Variables

This module establishes the sorted four-variable minimal-forbidden chamber classification and
complete proof of Samuels's conjecture for `1 ≤ l ≤ 4`.

## Chamber classification and tightness conditions

Given a monotone vector `v : Fin 4 → ℝ` with `v k < 1`, let
`C = {S ⊆ Fin 4 | ∑ k ∈ S, v k < 1}` be the accepted family of subsets. For a positive weight
vector `w : Fin 4 → ℝ` satisfying `1 ≤ ∑ k ∈ B, w k` for every forbidden set `B ∉ C`, we say
`B ∉ C` is *tight* if `∑ k ∈ B, w k = 1`. The extremal reduction provides two tightness
conditions:

* `(P1)` (coverage): every coordinate `r : Fin 4` belongs to some tight forbidden set `B ∉ C`.
* `(P2)` (separation): every pair of distinct coordinates `i ≠ j` is separated by some tight
  forbidden set `B ∉ C` (`¬ (i ∈ B ↔ j ∈ B)`).

Monotonicity of `v` partitions the possible downsets `C` into four cases corresponding to the
canonical four-variable chambers `4.1`--`4.17`:

* **Case 1 (`{2, 3} ∈ C`; Chambers `4.11`, `4.13`--`4.17`)**: all subsets of size at most `2`
  lie in `C`, so every tight forbidden set has size `3`. Subcase `{0, 1, 2} ∉ C` gives Chamber
  `4.11` (all four triples forbidden); subcase `{0, 1, 2} ∈ C` gives Chambers `4.13`--`4.17`.
* **Case 2 (`{2, 3} ∉ C`, `{1, 3} ∈ C`)**: impossible under `(P2)` for the pair `(0, 1)`.
* **Case 3 (`{1, 3} ∉ C`, `{1, 2} ∈ C`; Chambers `4.5`--`4.8`)**: tight candidates are
  `{0, 3}`, `{1, 3}`, `{2, 3}`, and `{0, 1, 2}`. In particular, `{0, 1, 2} ∉ C` splits into
  Chamber `4.7` (`{0, 3} ∈ C`) and Chamber `4.5` (`{0, 3} ∉ C`).
* **Case 4 (`{1, 2} ∉ C`; Chambers `4.1`--`4.4`)**: every pair in `{1, 2, 3}` is forbidden, so
  every tight forbidden set has size `2`, reducing to star and path configurations on `Fin 4`.

## Main declarations

* `ProbabilityTheory.exists_samuelsQSubset_le_zeroAtomSurvival_four`: every four-variable
  zero-atom survival probability dominates `samuelsQSubset μ T` for some proper subset `T`.
* `ProbabilityTheory.samuelsConjectureFor_of_le_four`: Samuels's conjecture holds unconditionally
  for `1 ≤ l ≤ 4`.
-/

public section

open Finset

namespace ProbabilityTheory

/-! ### Equivariant Pull-Back and Minimal Forbidden Set Helpers on `Fin 4` -/

section ChamberHelpers

/-- Universal equivariant pull-back of a canonical clutter inequality on `Fin 4`. -/
private lemma lift_perm_clutter_bound {C₀ C : Finset (Finset (Fin 4))} {μ w w' : Fin 4 → ℝ}
    (σ : Equiv.Perm (Fin 4)) (hw_pos : ∀ k, 0 < w k) (hμ0 : ∀ k, 0 ≤ μ k) (hμw : ∀ k, μ k ≤ w k)
    (hw_eq : w ∘ σ = w') (hsub : ∀ S ∈ C₀, Equiv.finsetCongr σ S ∈ C)
    (hbound : ∃ T' : Finset (Fin 4), #T' < 4 ∧
      samuelsQSubset (μ ∘ σ) T' ≤ clutterProb C₀ (μ ∘ σ) w') :
    ∃ T : Finset (Fin 4), #T < 4 ∧ samuelsQSubset μ T ≤ clutterProb C μ w := by
  rcases hbound with ⟨T', hT', hle'⟩
  have hC₀_sub : C₀ ⊆ C.map (Equiv.finsetCongr σ.symm).toEmbedding := fun S hS ↦ by
    simp only [mem_map, Equiv.coe_toEmbedding]
    refine ⟨Equiv.finsetCongr σ S, hsub S hS, ?_⟩
    ext x; simp [Equiv.finsetCongr]
  rw [← hw_eq] at hle'
  have hmono : clutterProb C₀ (μ ∘ σ) (w ∘ σ) ≤
      clutterProb (C.map (Equiv.finsetCongr σ.symm).toEmbedding) (μ ∘ σ) (w ∘ σ) :=
    clutterProb_mono_subset hC₀_sub (fun i ↦ hw_pos (σ i))
      (fun i ↦ hμ0 (σ i)) (fun i ↦ hμw (σ i))
  rw [clutterProb_comp_perm C μ w σ] at hmono
  rw [samuelsQSubset_comp_perm μ σ T'] at hle'
  exact ⟨T'.map σ.toEmbedding, by rwa [card_map], hle'.trans hmono⟩

/-- Every tight forbidden set `B ∉ C` is minimal in `univ \ C` and has cardinality `2` or `3`. -/
private lemma tight_minimal_and_card {v w : Fin 4 → ℝ} (hv1 : ∀ k, v k < 1)
    (hw_pos : ∀ k, 0 < w k)
    (hw_forb : ∀ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) → 1 ≤ ∑ k ∈ B, w k)
    (hP2 : ∀ i j : Fin 4, i ≠ j → ∃ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) ∧
        ∑ k ∈ B, w k = 1 ∧ ¬ (i ∈ B ↔ j ∈ B))
    {B : Finset (Fin 4)}
    (hB_notC : B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1))
    (hB1 : ∑ k ∈ B, w k = 1) :
    (∀ A : Finset (Fin 4), A ⊂ B →
      A ∈ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1)) ∧
    (#B = 2 ∨ #B = 3) := by
  let C := univ.filter fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1
  have hmin : ∀ A : Finset (Fin 4), A ⊂ B → A ∈ C := fun A hAB ↦ by
    by_contra hA_notC
    rcases exists_of_ssubset hAB with ⟨x, hxB, hxA⟩
    have hge1 := hw_forb A hA_notC
    have hB_split : ∑ k ∈ B, w k = w x + ∑ k ∈ B.erase x, w k := (add_sum_erase B w hxB).symm
    have hle_er : ∑ k ∈ A, w k ≤ ∑ k ∈ B.erase x, w k :=
      sum_le_sum_of_subset_of_nonneg
        (fun y hy ↦ mem_erase.mpr ⟨fun h ↦ hxA (h ▸ hy), hAB.subset hy⟩)
        (fun k _ _ ↦ (hw_pos k).le)
    linarith [hw_pos x]
  have hne0 : #B ≠ 0 := fun h0 ↦
    hB_notC (by rw [card_eq_zero.mp h0]; exact mem_filter.mpr ⟨mem_univ _, by simp⟩)
  have hne1 : #B ≠ 1 := fun h1 ↦ by
    rcases card_eq_one.mp h1 with ⟨r, rfl⟩
    exact hB_notC (mem_filter.mpr ⟨mem_univ _, by simpa using hv1 r⟩)
  have hne4 : #B ≠ 4 := fun h4 ↦ by
    have hBu : B = univ := eq_of_subset_of_card_le (subset_univ B) (by simp [h4])
    rcases hP2 0 1 (by decide) with ⟨B', _, hB'1, hsep⟩
    have hB'u : B' ≠ univ := fun hu ↦ hsep (by rw [hu]; simp)
    rcases exists_of_ssubset ((subset_univ B').ssubset_of_ne hB'u) with ⟨x, _, hxB'⟩
    have huniv_split : ∑ k ∈ univ, w k = w x + ∑ k ∈ univ.erase x, w k :=
      (add_sum_erase univ w (mem_univ x)).symm
    have hle_er : ∑ k ∈ B', w k ≤ ∑ k ∈ univ.erase x, w k :=
      sum_le_sum_of_subset_of_nonneg
        (fun y hy ↦ mem_erase.mpr ⟨fun h ↦ hxB' (h ▸ hy), mem_univ y⟩)
        (fun k _ _ ↦ (hw_pos k).le)
    rw [hBu] at hB1
    linarith [hw_pos x]
  have hle4 : #B ≤ 4 := by simpa using card_le_univ B
  exact ⟨hmin, by omega⟩

/-- Every subset of `Fin 4` of size at most `1` lies in `C = {S : ∑_{k ∈ S} v_k < 1}`. -/
private lemma c41_sub_of_lt_one {v : Fin 4 → ℝ} (hv1 : ∀ k, v k < 1) :
    (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 1) ⊆
      univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) := by
  intro S hS
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (mem_filter.mp hS).2 with h0 | h1
  · rw [card_eq_zero.mp h0]; exact mem_filter.mpr ⟨mem_univ _, by simp⟩
  · rcases card_eq_one.mp h1 with ⟨r, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, by simpa using hv1 r⟩

/-- Monotone pair dominance: if `v` is `Monotone` and `{2, 3} ∈ C`, then every `#S ≤ 2`
lies in `C`. -/
private lemma c411_sub_of_pair23_mem {v : Fin 4 → ℝ} (hv_mono : Monotone v) (hv1 : ∀ k, v k < 1)
    (h23 : ({2, 3} : Finset (Fin 4)) ∈ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1)) :
    (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 2) ⊆
      univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) := by
  have hv23 : v 2 + v 3 < 1 := by
    have := (mem_filter.mp h23).2; rwa [sum_pair (by decide)] at this
  have hpair : ∀ S : Finset (Fin 4), #S = 2 →
      S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {1, 2} ∨ S = {1, 3} ∨ S = {2, 3} := by decide
  intro S hS
  have hle2 : #S ≤ 2 := (mem_filter.mp hS).2
  by_cases hle1 : #S ≤ 1
  · exact c41_sub_of_lt_one hv1 (mem_filter.mpr ⟨mem_univ _, hle1⟩)
  · have hc2 : #S = 2 := by omega
    have hv02 : v 0 ≤ v 2 := hv_mono (by decide)
    have hv12 : v 1 ≤ v 2 := hv_mono (by decide)
    have hv13 : v 1 ≤ v 3 := hv_mono (by decide)
    have hv23' : v 2 ≤ v 3 := hv_mono (by decide)
    rcases hpair S hc2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (refine mem_filter.mpr ⟨mem_univ _, ?_⟩; rw [sum_pair (by decide)]; linarith)

end ChamberHelpers

/-! ### Case 1: `{2, 3} ∈ C` (Chambers `4.11` and `4.13`..`4.17`) -/

section CasePair23Mem

private lemma fin4_card3_eq_erase {B : Finset (Fin 4)} (hc : #B = 3) :
    ∃ r : Fin 4, B = univ.erase r := by
  revert B hc; decide

private lemma apply_c411_erase_at {C : Finset (Finset (Fin 4))} {μ w : Fin 4 → ℝ}
    (hw_pos : ∀ k, 0 < w k) (hμ0 : ∀ k, 0 ≤ μ k) (hμw : ∀ k, μ k ≤ w k) (hsum : ∑ i, μ i < 1)
    (hC411_sub : (univ.filter fun S : Finset (Fin 4) ↦ #S ≤ 2) ⊆ C)
    (r : Fin 4) (hge_r : 1 ≤ ∑ k ∈ univ.erase r, w k)
    (hall : ∀ k : Fin 4, k ≠ r → ∑ j ∈ univ.erase k, w j = 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧ samuelsQSubset μ T ≤ clutterProb C μ w := by
  have her0 : univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  have her1 : univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  have her2 : univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  have her3 : univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 r
  let t := w (σ 1)
  have hlin_all : w (σ 0) = 1 - 2 * t ∧ w (σ 1) = t ∧ w (σ 2) = t ∧ w (σ 3) = t ∧
      1 / 3 ≤ t ∧ t < 1 / 2 := by
    rcases fin4_eq_cases r with rfl | rfl | rfl | rfl
    · have h1 := hall 1 (by decide); have h2 := hall 2 (by decide); have h3 := hall 3 (by decide)
      rw [her0] at hge_r; rw [her1] at h1; rw [her2] at h2; rw [her3] at h3
      repeat rw [sum_insert (by decide)] at hge_r h1 h2 h3
      simp only [sum_singleton] at hge_r h1 h2 h3
      have : σ = 1 := Equiv.swap_self 0
      dsimp only [t]; rw [this]; dsimp only [Equiv.Perm.coe_one, id_eq]
      exact ⟨by linarith, rfl, by linarith, by linarith, by linarith, by linarith [hw_pos 0]⟩
    · have h0 := hall 0 (by decide); have h2 := hall 2 (by decide); have h3 := hall 3 (by decide)
      rw [her1] at hge_r; rw [her0] at h0; rw [her2] at h2; rw [her3] at h3
      repeat rw [sum_insert (by decide)] at hge_r h0 h2 h3
      simp only [sum_singleton] at hge_r h0 h2 h3
      have hs0 : σ 0 = 1 := by decide
      have hs1 : σ 1 = 0 := by decide
      have hs2 : σ 2 = 2 := by decide
      have hs3 : σ 3 = 3 := by decide
      dsimp only [t]; rw [hs0, hs1, hs2, hs3]
      exact ⟨by linarith, rfl, by linarith, by linarith, by linarith, by linarith [hw_pos 1]⟩
    · have h0 := hall 0 (by decide); have h1 := hall 1 (by decide); have h3 := hall 3 (by decide)
      rw [her2] at hge_r; rw [her0] at h0; rw [her1] at h1; rw [her3] at h3
      repeat rw [sum_insert (by decide)] at hge_r h0 h1 h3
      simp only [sum_singleton] at hge_r h0 h1 h3
      have hs0 : σ 0 = 2 := by decide
      have hs1 : σ 1 = 1 := by decide
      have hs2 : σ 2 = 0 := by decide
      have hs3 : σ 3 = 3 := by decide
      dsimp only [t]; rw [hs0, hs1, hs2, hs3]
      exact ⟨by linarith, rfl, by linarith, by linarith, by linarith, by linarith [hw_pos 2]⟩
    · have h0 := hall 0 (by decide); have h1 := hall 1 (by decide); have h2 := hall 2 (by decide)
      rw [her3] at hge_r; rw [her0] at h0; rw [her1] at h1; rw [her2] at h2
      repeat rw [sum_insert (by decide)] at hge_r h0 h1 h2
      simp only [sum_singleton] at hge_r h0 h1 h2
      have hs0 : σ 0 = 3 := by decide
      have hs1 : σ 1 = 1 := by decide
      have hs2 : σ 2 = 2 := by decide
      have hs3 : σ 3 = 0 := by decide
      dsimp only [t]; rw [hs0, hs1, hs2, hs3]
      exact ⟨by linarith, rfl, by linarith, by linarith, by linarith, by linarith [hw_pos 3]⟩
  have hw_vec : w ∘ σ = ![1 - 2 * t, t, t, t] := by
    ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
      simp [hlin_all.1, hlin_all.2.1, hlin_all.2.2.1, hlin_all.2.2.2.1]
  have hsum_σ : ∑ i, (μ ∘ σ) i < 1 := by
    change ∑ i, μ (σ i) < 1; rwa [Equiv.sum_comp σ μ]
  refine lift_perm_clutter_bound σ hw_pos hμ0 hμw hw_vec ?_
    (c411_line_bound hlin_all.2.2.2.2.1 hlin_all.2.2.2.2.2 (fun i ↦ hμ0 (σ i))
      ⟨hlin_all.1 ▸ hμw (σ 0), hlin_all.2.1 ▸ hμw (σ 1),
        hlin_all.2.2.1 ▸ hμw (σ 2), hlin_all.2.2.2.1 ▸ hμw (σ 3)⟩ hsum_σ)
  intro S hS
  refine hC411_sub (mem_filter.mpr ⟨mem_univ _, ?_⟩)
  have hc : #(Equiv.finsetCongr σ S) = #S := card_map _
  have := (mem_filter.mp hS).2; omega

private lemma case_pair23_mem {μ v w : Fin 4 → ℝ} (hv_mono : Monotone v)
    (hμ_pos : ∀ k, 0 < μ k) (hv1 : ∀ k, v k < 1) (hw_bnd : ∀ k, μ k < w k ∧ w k < 1)
    (hw_forb : ∀ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) → 1 ≤ ∑ k ∈ B, w k)
    (hP2 : ∀ i j : Fin 4, i ≠ j → ∃ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) ∧
        ∑ k ∈ B, w k = 1 ∧ ¬ (i ∈ B ↔ j ∈ B))
    (hsum : ∑ i, μ i < 1)
    (h23 : ({2, 3} : Finset (Fin 4)) ∈ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1)) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) μ w := by
  let C := univ.filter fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1
  have hμ0 : ∀ k, 0 ≤ μ k := fun k ↦ (hμ_pos k).le
  have hw_pos : ∀ k, 0 < w k := fun k ↦ (hμ_pos k).trans (hw_bnd k).1
  have hμw : ∀ k, μ k ≤ w k := fun k ↦ (hw_bnd k).1.le
  have hC411_sub := c411_sub_of_pair23_mem hv_mono hv1 h23
  -- Every tight set is `univ.erase r` for some `r`:
  let isTight3 : Fin 4 → Prop := fun r ↦ univ.erase r ∉ C ∧ ∑ k ∈ univ.erase r, w k = 1
  have hsep_erase : ∀ i j : Fin 4, i ≠ j → isTight3 i ∨ isTight3 j := fun i j hij ↦ by
    rcases hP2 i j hij with ⟨B, hnotC, hB1, hsep⟩
    rcases tight_minimal_and_card hv1 hw_pos hw_forb hP2 hnotC hB1 with ⟨_, h2 | h3⟩
    · exact absurd (hC411_sub (mem_filter.mpr ⟨mem_univ _, by omega⟩)) hnotC
    · rcases fin4_card3_eq_erase h3 with ⟨r, rfl⟩
      have hri_or_j : r = i ∨ r = j := by
        by_contra hnor; push Not at hnor
        exact hsep ⟨fun _ ↦ mem_erase.mpr ⟨hnor.2.symm, mem_univ _⟩,
          fun _ ↦ mem_erase.mpr ⟨hnor.1.symm, mem_univ _⟩⟩
      rcases hri_or_j with rfl | rfl
      · exact Or.inl ⟨hnotC, hB1⟩
      · exact Or.inr ⟨hnotC, hB1⟩
  have her0 : univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  have her1 : univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  have her2 : univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  have her3 : univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  have apply_c411_at : ∀ r : Fin 4,
      (∀ k : Fin 4, k ≠ r → isTight3 k) → univ.erase r ∉ C →
      ∃ T : Finset (Fin 4), #T < 4 ∧ samuelsQSubset μ T ≤ clutterProb C μ w :=
    fun r hall hnotC_r ↦ apply_c411_erase_at hw_pos hμ0 hμw hsum hC411_sub r
      (hw_forb _ hnotC_r) (fun k hk ↦ (hall k hk).2)
  by_cases h012_in : ({0, 1, 2} : Finset (Fin 4)) ∈ C
  · -- Chamber 4.13: `isTight3 3` is false, so `isTight3 0, 1, 2` are ALL true!
    have hnot3 : ¬ isTight3 3 := fun ht ↦ ht.1 (her3 ▸ h012_in)
    have ht0 : isTight3 0 := (hsep_erase 0 3 (by decide)).resolve_right hnot3
    have ht1 : isTight3 1 := (hsep_erase 1 3 (by decide)).resolve_right hnot3
    have ht2 : isTight3 2 := (hsep_erase 2 3 (by decide)).resolve_right hnot3
    have e0 := ht0.2; have e1 := ht1.2; have e2 := ht2.2
    rw [her0] at e0; rw [her1] at e1; rw [her2] at e2
    repeat rw [sum_insert (by decide)] at e0 e1 e2
    simp only [sum_singleton] at e0 e1 e2
    let s := w 0
    have hw1 : w 1 = s := by dsimp only [s]; linarith
    have hw2 : w 2 = s := by dsimp only [s]; linarith
    have hw3 : w 3 = 1 - 2 * s := by dsimp only [s]; linarith
    by_cases hs_th : s ≤ 1 / 3
    · have hw_vec : w ∘ (1 : Equiv.Perm (Fin 4)) = ![s, s, s, 1 - 2 * s] := by
        ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> simp [s, hw1, hw2, hw3]
      refine lift_perm_clutter_bound 1 hw_pos hμ0 hμw hw_vec (fun S hS ↦ ?_)
        ⟨{0, 1, 2}, by decide, curve13_lo_bound (hw_pos 0) hs_th hμ0
          ⟨hμw 0, hw1 ▸ hμw 1, hw2 ▸ hμw 2, hw3 ▸ hμw 3⟩ hsum⟩
      have hid_S : Equiv.finsetCongr (1 : Equiv.Perm (Fin 4)) S = S := by
        ext x; simp only [Equiv.finsetCongr_apply, mem_map_equiv]; rfl
      rw [hid_S]
      rcases (mem_filter.mp hS).2 with hle2 | rfl
      · exact hC411_sub (mem_filter.mpr ⟨mem_univ _, hle2⟩)
      · exact h012_in
    · push Not at hs_th
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
      have hs0 : σ 0 = 3 := by decide
      have hs1 : σ 1 = 1 := by decide
      have hs2 : σ 2 = 2 := by decide
      have hs3 : σ 3 = 0 := by decide
      have hw_vec : w ∘ σ = ![1 - 2 * s, s, s, s] := by
        ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
          simp [hs0, hs1, hs2, hs3, s, hw1, hw2, hw3]
      have hsum_σ : ∑ i, (μ ∘ σ) i < 1 := by
        change ∑ i, μ (σ i) < 1; rwa [Equiv.sum_comp σ μ]
      refine lift_perm_clutter_bound σ hw_pos hμ0 hμw hw_vec ?_
        (c411_line_bound hs_th.le (by linarith [hw_pos 3]) (fun i ↦ hμ0 (σ i))
          ⟨by dsimp; rw [hs0, ← hw3]; exact hμw 3,
            by dsimp; rw [hs1, ← hw1]; exact hμw 1,
            by dsimp; rw [hs2, ← hw2]; exact hμw 2,
            by dsimp; rw [hs3]; exact hμw 0⟩ hsum_σ)
      intro S hS
      refine hC411_sub (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      have hc : #(Equiv.finsetCongr σ S) = #S := card_map _
      have := (mem_filter.mp hS).2; omega
  · -- Chamber 4.11: `{0, 1, 2} ∉ C`, so ALL four triples are `∉ C`!
    have hv012 : 1 ≤ v 0 + v 1 + v 2 := by
      by_contra hlt; push Not at hlt
      refine h012_in (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      repeat rw [sum_insert (by decide)]
      rw [sum_singleton]; linarith
    have hall_notC : ∀ r : Fin 4, univ.erase r ∉ C := fun r hr_in ↦ by
      have hlt := (mem_filter.mp hr_in).2
      have h01 : v 0 ≤ v 1 := hv_mono (by decide)
      have h12 : v 1 ≤ v 2 := hv_mono (by decide)
      have h23' : v 2 ≤ v 3 := hv_mono (by decide)
      rcases fin4_eq_cases r with rfl | rfl | rfl | rfl
      · rw [her0] at hlt; repeat rw [sum_insert (by decide)] at hlt
        rw [sum_singleton] at hlt; linarith
      · rw [her1] at hlt; repeat rw [sum_insert (by decide)] at hlt
        rw [sum_singleton] at hlt; linarith
      · rw [her2] at hlt; repeat rw [sum_insert (by decide)] at hlt
        rw [sum_singleton] at hlt; linarith
      · exact h012_in (her3 ▸ hr_in)
    -- At most one `r` fails `isTight3`:
    by_cases ht0 : isTight3 0
    · by_cases ht1 : isTight3 1
      · by_cases ht2 : isTight3 2
        · exact apply_c411_at 3 (fun k hk ↦ by
            rcases fin4_eq_cases k with rfl | rfl | rfl | rfl <;>
              [exact ht0; exact ht1; exact ht2; contradiction]) (hall_notC 3)
        · exact apply_c411_at 2 (fun k hk ↦ by
            rcases fin4_eq_cases k with rfl | rfl | rfl | rfl <;>
              [exact ht0; exact ht1; contradiction;
                exact (hsep_erase 2 3 (by decide)).resolve_left ht2]) (hall_notC 2)
      · exact apply_c411_at 1 (fun k hk ↦ by
          rcases fin4_eq_cases k with rfl | rfl | rfl | rfl <;>
            [exact ht0; contradiction;
              exact (hsep_erase 1 2 (by decide)).resolve_left ht1;
              exact (hsep_erase 1 3 (by decide)).resolve_left ht1]) (hall_notC 1)
    · exact apply_c411_at 0 (fun k hk ↦ by
        rcases fin4_eq_cases k with rfl | rfl | rfl | rfl <;>
          [contradiction;
            exact (hsep_erase 0 1 (by decide)).resolve_left ht0;
            exact (hsep_erase 0 2 (by decide)).resolve_left ht0;
            exact (hsep_erase 0 3 (by decide)).resolve_left ht0]) (hall_notC 0)

end CasePair23Mem

/-! ### Case 2: `{2, 3} ∉ C` and `{1, 3} ∈ C` (Impossible under `(P2) 0 1`) -/

section CasePair13Mem

private lemma fin4_sep01_cases {B : Finset (Fin 4)} (hc : #B = 2 ∨ #B = 3)
    (hsep : ¬ (0 ∈ B ↔ 1 ∈ B)) :
    B = {0, 2} ∨ B = {0, 3} ∨ B = {1, 2} ∨ B = {1, 3} ∨
      {2, 3} ⊂ B := by
  revert B hc hsep; decide

private lemma case_pair13_mem_23_not {v w : Fin 4 → ℝ} (hv_mono : Monotone v)
    (hv1 : ∀ k, v k < 1) (hw_pos : ∀ k, 0 < w k)
    (hw_forb : ∀ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) → 1 ≤ ∑ k ∈ B, w k)
    (hP2 : ∀ i j : Fin 4, i ≠ j → ∃ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) ∧
        ∑ k ∈ B, w k = 1 ∧ ¬ (i ∈ B ↔ j ∈ B))
    (h23_not : ({2, 3} : Finset (Fin 4)) ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1))
    (h13_in : ({1, 3} : Finset (Fin 4)) ∈ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1)) :
    False := by
  let C := univ.filter fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1
  have hv13 : v 1 + v 3 < 1 := by
    have := (mem_filter.mp h13_in).2; rwa [sum_pair (by decide)] at this
  have h01 : v 0 ≤ v 1 := hv_mono (by decide)
  have h23 : v 2 ≤ v 3 := hv_mono (by decide)
  rcases hP2 0 1 (by decide) with ⟨B, hnotC, hB1, hsep⟩
  rcases tight_minimal_and_card hv1 hw_pos hw_forb hP2 hnotC hB1 with ⟨hmin, hc⟩
  rcases fin4_sep01_cases hc hsep with rfl | rfl | rfl | rfl | h23_ssub
  · exact hnotC (mem_filter.mpr ⟨mem_univ _, by rw [sum_pair (by decide)]; linarith⟩)
  · exact hnotC (mem_filter.mpr ⟨mem_univ _, by rw [sum_pair (by decide)]; linarith⟩)
  · exact hnotC (mem_filter.mpr ⟨mem_univ _, by rw [sum_pair (by decide)]; linarith⟩)
  · exact hnotC h13_in
  · exact h23_not (hmin {2, 3} h23_ssub)

end CasePair13Mem

/-! ### Case 3: `{1, 3} ∉ C` and `{1, 2} ∈ C` (Chambers `4.5`, `4.6`, `4.7`, `4.8`) -/

section CasePair12Mem

private lemma fin4_case3_tight_cases {B : Finset (Fin 4)} (hc : #B = 2 ∨ #B = 3)
    (hno13 : ¬ ({1, 3} ⊂ B)) (hno23 : ¬ ({2, 3} ⊂ B))
    (hno01 : B ≠ {0, 1}) (hno02 : B ≠ {0, 2}) (hno12 : B ≠ {1, 2}) :
    B = {0, 3} ∨ B = {1, 3} ∨ B = {2, 3} ∨ B = {0, 1, 2} := by
  by_cases h3 : (3 : Fin 4) ∈ B
  · by_cases h1 : (1 : Fin 4) ∈ B
    · refine Or.inr (Or.inl (Decidable.byContradiction fun hne ↦ hno13 ?_))
      exact (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h3⟩).ssubset_of_ne (Ne.symm hne)
    · by_cases h2 : (2 : Fin 4) ∈ B
      · refine Or.inr (Or.inr (Or.inl (Decidable.byContradiction fun hne ↦ hno23 ?_)))
        exact (insert_subset_iff.mpr ⟨h2, singleton_subset_iff.mpr h3⟩).ssubset_of_ne (Ne.symm hne)
      · have hsub03 : B ⊆ {0, 3} := fun x hx ↦ by
          rcases fin4_eq_cases x with rfl | rfl | rfl | rfl
          · simp
          · exact (h1 hx).elim
          · exact (h2 hx).elim
          · simp
        have hc_ge : #({0, 3} : Finset (Fin 4)) ≤ #B := by
          have : #({0, 3} : Finset (Fin 4)) = 2 := by decide
          omega
        exact Or.inl (eq_of_subset_of_card_le hsub03 hc_ge)
  · have hsub012 : B ⊆ {0, 1, 2} := fun x hx ↦ by
      rcases fin4_eq_cases x with rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · exact (h3 hx).elim
    rcases hc with hc2 | hc3
    · exfalso
      by_cases h0 : (0 : Fin 4) ∈ B
      · by_cases h1 : (1 : Fin 4) ∈ B
        · by_cases h2 : (2 : Fin 4) ∈ B
          · have h012 : ({0, 1, 2} : Finset (Fin 4)) ⊆ B :=
              insert_subset_iff.mpr ⟨h0, insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩⟩
            have hge3 : 3 ≤ #B :=
              (by decide : 3 ≤ #({0, 1, 2} : Finset (Fin 4))).trans (card_le_card h012)
            omega
          · exact hno01 (eq_of_subset_of_card_le (fun x hx ↦ by
              rcases fin4_eq_cases x with rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact (h2 hx).elim
              · exact (h3 hx).elim) (by rw [hc2]; decide))
        · exact hno02 (eq_of_subset_of_card_le (fun x hx ↦ by
            rcases fin4_eq_cases x with rfl | rfl | rfl | rfl
            · simp
            · exact (h1 hx).elim
            · simp
            · exact (h3 hx).elim) (by rw [hc2]; decide))
      · exact hno12 (eq_of_subset_of_card_le (fun x hx ↦ by
          rcases fin4_eq_cases x with rfl | rfl | rfl | rfl
          · exact (h0 hx).elim
          · simp
          · simp
          · exact (h3 hx).elim) (by rw [hc2]; decide))
    · exact Or.inr (Or.inr (Or.inr (eq_of_subset_of_card_le hsub012 (by rw [hc3]; decide))))

private lemma case_pair12_c45 {C : Finset (Finset (Fin 4))} {μ w : Fin 4 → ℝ}
    (hw_pos : ∀ k, 0 < w k) (hw3_lt1 : w 3 < 1) (hμ0 : ∀ k, 0 ≤ μ k) (hμw : ∀ k, μ k ≤ w k)
    (hsum : ∑ i, μ i < 1)
    (hw_forb : ∀ B : Finset (Fin 4), B ∉ C → 1 ≤ ∑ k ∈ B, w k)
    (hP1 : ∀ r : Fin 4, ∃ B : Finset (Fin 4), B ∉ C ∧ r ∈ B ∧ ∑ k ∈ B, w k = 1)
    (hP2 : ∀ i j : Fin 4, i ≠ j → ∃ B : Finset (Fin 4),
      B ∉ C ∧ ∑ k ∈ B, w k = 1 ∧ ¬ (i ∈ B ↔ j ∈ B))
    (htight_cand : ∀ B : Finset (Fin 4), B ∉ C → ∑ k ∈ B, w k = 1 →
      B = {0, 3} ∨ B = {1, 3} ∨ B = {2, 3} ∨ B = {0, 1, 2})
    (hC45_sub : (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}) ⊆ C)
    (h012_not : ({0, 1, 2} : Finset (Fin 4)) ∉ C)
    (h03_not : ({0, 3} : Finset (Fin 4)) ∉ C)
    (h13_not : ({1, 3} : Finset (Fin 4)) ∉ C)
    (h23_not : ({2, 3} : Finset (Fin 4)) ∉ C) :
    ∃ T : Finset (Fin 4), #T < 4 ∧ samuelsQSubset μ T ≤ clutterProb C μ w := by
  by_cases hall3 : w 0 + w 3 = 1 ∧ w 1 + w 3 = 1 ∧ w 2 + w 3 = 1
  · let t := w 3
    have hge012 := hw_forb {0, 1, 2} h012_not
    rw [sum_insert (by decide), sum_pair (by decide)] at hge012
    have ht_23 : t ≤ 2 / 3 := by dsimp only [t]; linarith
    have hw_vec : w ∘ (1 : Equiv.Perm (Fin 4)) = ![1 - t, 1 - t, 1 - t, t] := by
      ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
      · simp [t]; linarith
      · simp [t]; linarith
      · simp [t]; linarith
      · simp [t]
    refine lift_perm_clutter_bound 1 hw_pos hμ0 hμw hw_vec (fun S hS ↦ ?_)
      (curve5a_bound (hw_pos 3) ht_23 hμ0
        ⟨by dsimp [t]; linarith [hμw 0], by dsimp [t]; linarith [hμw 1],
          by dsimp [t]; linarith [hμw 2], hμw 3⟩ hsum)
    have hid_S : Equiv.finsetCongr (1 : Equiv.Perm (Fin 4)) S = S := by
      ext x; simp only [Equiv.finsetCongr_apply, mem_map_equiv]; rfl
    rw [hid_S]; exact hC45_sub hS
  · -- Some `r ∈ {0, 1, 2}` has `w r + w 3 ≠ 1`, so `{0, 1, 2}` and both `{j, 3}` are tight!
    have hex_not : ∃ r : Fin 4, r ≠ 3 ∧ w r + w 3 ≠ 1 := by
      by_contra hno; push Not at hno
      exact hall3 ⟨hno 0 (by decide), hno 1 (by decide), hno 2 (by decide)⟩
    rcases hex_not with ⟨r, hr3, hwr_ne⟩
    rcases hP1 r with ⟨B_r, hBr_not, hr_mem, hBr1⟩
    have hBr_eq : B_r = {0, 1, 2} := by
      rcases htight_cand B_r hBr_not hBr1 with rfl | rfl | rfl | rfl
      · rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;>
          [exact absurd (by rwa [sum_pair (by decide)] at hBr1) hwr_ne;
            simp at hr_mem; simp at hr_mem; contradiction]
      · rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;>
          [simp at hr_mem; exact absurd (by rwa [sum_pair (by decide)] at hBr1) hwr_ne;
            simp at hr_mem; contradiction]
      · rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;>
          [simp at hr_mem; simp at hr_mem;
            exact absurd (by rwa [sum_pair (by decide)] at hBr1) hwr_ne; contradiction]
      · rfl
    rw [hBr_eq, sum_insert (by decide), sum_pair (by decide)] at hBr1
    have hj_tight : ∀ j : Fin 4, j ≠ 3 → j ≠ r → w j + w 3 = 1 := fun j hj3 hjr ↦ by
      rcases hP2 r j hjr.symm with ⟨B_j, hBj_not, hBj1, hsep_j⟩
      rcases htight_cand B_j hBj_not hBj1 with rfl | rfl | rfl | rfl
      · rw [sum_pair (by decide)] at hBj1
        rcases fin4_eq_cases j with rfl | rfl | rfl | rfl
        · exact hBj1
        · rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;>
            [exact absurd hBj1 hwr_ne; contradiction; simp at hsep_j; contradiction]
        · rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;>
            [exact absurd hBj1 hwr_ne; simp at hsep_j; contradiction; contradiction]
        · contradiction
      · rw [sum_pair (by decide)] at hBj1
        rcases fin4_eq_cases j with rfl | rfl | rfl | rfl
        · rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;>
            [contradiction; exact absurd hBj1 hwr_ne; simp at hsep_j; contradiction]
        · exact hBj1
        · rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;>
            [simp at hsep_j; exact absurd hBj1 hwr_ne; contradiction; contradiction]
        · contradiction
      · rw [sum_pair (by decide)] at hBj1
        rcases fin4_eq_cases j with rfl | rfl | rfl | rfl
        · rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;>
            [contradiction; simp at hsep_j; exact absurd hBj1 hwr_ne; contradiction]
        · rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;>
            [simp at hsep_j; contradiction; exact absurd hBj1 hwr_ne; contradiction]
        · exact hBj1
        · contradiction
      · exfalso
        have hr012 : r ∈ ({0, 1, 2} : Finset (Fin 4)) := by
          rcases fin4_eq_cases r with rfl | rfl | rfl | rfl <;>
            [decide; decide; decide; contradiction]
        have hj012 : j ∈ ({0, 1, 2} : Finset (Fin 4)) := by
          rcases fin4_eq_cases j with rfl | rfl | rfl | rfl <;>
            [decide; decide; decide; contradiction]
        exact hsep_j ⟨fun _ ↦ hj012, fun _ ↦ hr012⟩
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 r
    let t := w 3
    have hr_forb : 1 ≤ w r + w 3 := by
      rcases fin4_eq_cases r with rfl | rfl | rfl | rfl
      · have := hw_forb {0, 3} h03_not; rwa [sum_pair (by decide)] at this
      · have := hw_forb {1, 3} h13_not; rwa [sum_pair (by decide)] at this
      · have := hw_forb {2, 3} h23_not; rwa [sum_pair (by decide)] at this
      · contradiction
    have hlin_σ : w (σ 0) = 2 * t - 1 ∧ w (σ 1) = 1 - t ∧ w (σ 2) = 1 - t ∧
        w (σ 3) = t ∧ 2 / 3 ≤ t := by
      rcases fin4_eq_cases r with rfl | rfl | rfl | rfl
      · have h1 := hj_tight 1 (by decide) (by decide)
        have h2 := hj_tight 2 (by decide) (by decide)
        have : σ = 1 := Equiv.swap_self 0
        rw [this]; dsimp only [Equiv.Perm.coe_one, id_eq, t]
        exact ⟨by linarith, by linarith, by linarith, rfl, by linarith⟩
      · have h0 := hj_tight 0 (by decide) (by decide)
        have h2 := hj_tight 2 (by decide) (by decide)
        have hs0 : σ 0 = 1 := by decide
        have hs1 : σ 1 = 0 := by decide
        have hs2 : σ 2 = 2 := by decide
        have hs3 : σ 3 = 3 := by decide
        rw [hs0, hs1, hs2, hs3]; dsimp only [t]
        exact ⟨by linarith, by linarith, by linarith, rfl, by linarith⟩
      · have h0 := hj_tight 0 (by decide) (by decide)
        have h1 := hj_tight 1 (by decide) (by decide)
        have hs0 : σ 0 = 2 := by decide
        have hs1 : σ 1 = 1 := by decide
        have hs2 : σ 2 = 0 := by decide
        have hs3 : σ 3 = 3 := by decide
        rw [hs0, hs1, hs2, hs3]; dsimp only [t]
        exact ⟨by linarith, by linarith, by linarith, rfl, by linarith⟩
      · contradiction
    have hw_vec : w ∘ σ = ![2 * t - 1, 1 - t, 1 - t, t] := by
      ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
        simp [hlin_σ.1, hlin_σ.2.1, hlin_σ.2.2.1, hlin_σ.2.2.2.1]
    have hsum_σ : ∑ i, (μ ∘ σ) i < 1 := by
      change ∑ i, μ (σ i) < 1; rwa [Equiv.sum_comp σ μ]
    have hσ_c45 : ∀ S ∈ univ.filter (fun S : Finset (Fin 4) ↦
        (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}), Equiv.finsetCongr σ S ∈ C := by
      intro S hS; apply hC45_sub
      rcases fin4_eq_cases r with rfl | rfl | rfl | rfl
      · have : Equiv.finsetCongr σ S = S := by ext x; simp [σ, Equiv.finsetCongr]
        rwa [this]
      · have hd : ∀ R : Finset (Fin 4), ((3 ∉ R ∧ R ≠ {0, 1, 2}) ∨ R = {3}) →
            ((3 ∉ Equiv.finsetCongr (Equiv.swap (0 : Fin 4) 1) R ∧
              Equiv.finsetCongr (Equiv.swap (0 : Fin 4) 1) R ≠ {0, 1, 2}) ∨
              Equiv.finsetCongr (Equiv.swap (0 : Fin 4) 1) R = {3}) := by decide
        exact mem_filter.mpr ⟨mem_univ _, hd S (mem_filter.mp hS).2⟩
      · have hd : ∀ R : Finset (Fin 4), ((3 ∉ R ∧ R ≠ {0, 1, 2}) ∨ R = {3}) →
            ((3 ∉ Equiv.finsetCongr (Equiv.swap (0 : Fin 4) 2) R ∧
              Equiv.finsetCongr (Equiv.swap (0 : Fin 4) 2) R ≠ {0, 1, 2}) ∨
              Equiv.finsetCongr (Equiv.swap (0 : Fin 4) 2) R = {3}) := by decide
        exact mem_filter.mpr ⟨mem_univ _, hd S (mem_filter.mp hS).2⟩
      · contradiction
    exact lift_perm_clutter_bound σ hw_pos hμ0 hμw hw_vec hσ_c45
      (curve5b_bound hlin_σ.2.2.2.2 hw3_lt1 (fun i ↦ hμ0 (σ i))
        ⟨hlin_σ.1 ▸ hμw (σ 0), hlin_σ.2.1 ▸ hμw (σ 1),
          hlin_σ.2.2.1 ▸ hμw (σ 2), hlin_σ.2.2.2.1 ▸ hμw (σ 3)⟩ hsum_σ)

private lemma case_pair12_mem_13_not {μ v w : Fin 4 → ℝ} (hv_mono : Monotone v)
    (hμ_pos : ∀ k, 0 < μ k) (hv1 : ∀ k, v k < 1) (hw_bnd : ∀ k, μ k < w k ∧ w k < 1)
    (hw_forb : ∀ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) → 1 ≤ ∑ k ∈ B, w k)
    (hP1 : ∀ r : Fin 4, ∃ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) ∧ r ∈ B ∧ ∑ k ∈ B, w k = 1)
    (hP2 : ∀ i j : Fin 4, i ≠ j → ∃ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) ∧
        ∑ k ∈ B, w k = 1 ∧ ¬ (i ∈ B ↔ j ∈ B))
    (hsum : ∑ i, μ i < 1)
    (h13_not : ({1, 3} : Finset (Fin 4)) ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1))
    (h12_in : ({1, 2} : Finset (Fin 4)) ∈ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1)) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) μ w := by
  let C := univ.filter fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1
  have hμ0 : ∀ k, 0 ≤ μ k := fun k ↦ (hμ_pos k).le
  have hw_pos : ∀ k, 0 < w k := fun k ↦ (hμ_pos k).trans (hw_bnd k).1
  have hμw : ∀ k, μ k ≤ w k := fun k ↦ (hw_bnd k).1.le
  have hv12 : v 1 + v 2 < 1 := by
    have := (mem_filter.mp h12_in).2; rwa [sum_pair (by decide)] at this
  have h01_in : ({0, 1} : Finset (Fin 4)) ∈ C := mem_filter.mpr ⟨mem_univ _, by
    rw [sum_pair (by decide)]; have : v 0 ≤ v 2 := hv_mono (by decide); linarith⟩
  have h02_in : ({0, 2} : Finset (Fin 4)) ∈ C := mem_filter.mpr ⟨mem_univ _, by
    rw [sum_pair (by decide)]; have : v 0 ≤ v 1 := hv_mono (by decide); linarith⟩
  have h23_not : ({2, 3} : Finset (Fin 4)) ∉ C := fun h ↦ h13_not (mem_filter.mpr ⟨mem_univ _, by
    have hlt := (mem_filter.mp h).2; rw [sum_pair (by decide)] at hlt ⊢
    have : v 1 ≤ v 2 := hv_mono (by decide); linarith⟩)
  have htight_cand : ∀ B : Finset (Fin 4), B ∉ C → ∑ k ∈ B, w k = 1 →
      B = {0, 3} ∨ B = {1, 3} ∨ B = {2, 3} ∨ B = {0, 1, 2} := fun B hnotC hB1 ↦ by
    rcases tight_minimal_and_card hv1 hw_pos hw_forb hP2 hnotC hB1 with ⟨hmin, hc⟩
    exact fin4_case3_tight_cases hc
      (fun hs ↦ h13_not (hmin _ hs)) (fun hs ↦ h23_not (hmin _ hs))
      (fun h ↦ hnotC (h ▸ h01_in)) (fun h ↦ hnotC (h ▸ h02_in)) (fun h ↦ hnotC (h ▸ h12_in))
  have hC45_sub : (univ.filter fun S : Finset (Fin 4) ↦ (3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}) ⊆ C := by
    have hd : ∀ S : Finset (Fin 4), ((3 ∉ S ∧ S ≠ {0, 1, 2}) ∨ S = {3}) →
        #S ≤ 1 ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} := by decide
    intro S hS
    rcases hd S (mem_filter.mp hS).2 with hle1 | rfl | rfl | rfl
    · exact c41_sub_of_lt_one hv1 (mem_filter.mpr ⟨mem_univ _, hle1⟩)
    · exact h01_in
    · exact h02_in
    · exact h12_in
  by_cases h012_in : ({0, 1, 2} : Finset (Fin 4)) ∈ C
  · -- `{0, 1, 2} ∈ C`: tight candidates are `{0, 3}, {1, 3}, {2, 3}`!
    rcases hP1 0 with ⟨B₀, hB₀_not, h0B₀, hB₀1⟩
    rcases hP1 1 with ⟨B₁, hB₁_not, h1B₁, hB₁1⟩
    rcases hP1 2 with ⟨B₂, hB₂_not, h2B₂, hB₂1⟩
    have hB₀_eq : B₀ = {0, 3} := by
      rcases htight_cand B₀ hB₀_not hB₀1 with rfl | rfl | rfl | rfl
      · rfl
      · simp at h0B₀
      · simp at h0B₀
      · exact absurd h012_in hB₀_not
    have hB₁_eq : B₁ = {1, 3} := by
      rcases htight_cand B₁ hB₁_not hB₁1 with rfl | rfl | rfl | rfl
      · simp at h1B₁
      · rfl
      · simp at h1B₁
      · exact absurd h012_in hB₁_not
    have hB₂_eq : B₂ = {2, 3} := by
      rcases htight_cand B₂ hB₂_not hB₂1 with rfl | rfl | rfl | rfl
      · simp at h2B₂
      · simp at h2B₂
      · rfl
      · exact absurd h012_in hB₂_not
    rw [hB₀_eq, sum_pair (by decide)] at hB₀1
    rw [hB₁_eq, sum_pair (by decide)] at hB₁1
    rw [hB₂_eq, sum_pair (by decide)] at hB₂1
    let t := w 3
    have hw_vec : w ∘ (1 : Equiv.Perm (Fin 4)) = ![1 - t, 1 - t, 1 - t, t] := by
      ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
      · simp [t]; linarith
      · simp [t]; linarith
      · simp [t]; linarith
      · simp [t]
    refine lift_perm_clutter_bound 1 hw_pos hμ0 hμw hw_vec (fun S hS ↦ ?_)
      (star3_bound (hw_pos 3) (hw_bnd 3).2 hμ0
        ⟨by dsimp [t]; linarith [hμw 0], by dsimp [t]; linarith [hμw 1],
          by dsimp [t]; linarith [hμw 2], hμw 3⟩ hsum)
    have hid_S : Equiv.finsetCongr (1 : Equiv.Perm (Fin 4)) S = S := by
      ext x; simp only [Equiv.finsetCongr_apply, mem_map_equiv]; rfl
    rw [hid_S]
    have hd : ∀ R : Finset (Fin 4), (3 ∉ R ∨ R = {3}) →
        ((3 ∉ R ∧ R ≠ {0, 1, 2}) ∨ R = {3}) ∨ R = {0, 1, 2} := by decide
    rcases hd S (mem_filter.mp hS).2 with h45 | rfl
    · exact hC45_sub (mem_filter.mpr ⟨mem_univ _, h45⟩)
    · exact h012_in
  · -- `{0, 1, 2} ∉ C`: Chambers 4.7 (`{0, 3} ∈ C`) and 4.5 (`{0, 3} ∉ C`)!
    by_cases h03_in : ({0, 3} : Finset (Fin 4)) ∈ C
    · -- Chamber 4.7: `{0, 1, 2}, {1, 3}, {2, 3}` are ALL tight!
      rcases hP1 0 with ⟨B₀, hB₀_not, h0B₀, hB₀1⟩
      rcases hP2 0 1 (by decide) with ⟨B₁, hB₁_not, hB₁1, hsep1⟩
      rcases hP2 0 2 (by decide) with ⟨B₂, hB₂_not, hB₂1, hsep2⟩
      have hB₀_eq : B₀ = {0, 1, 2} := by
        rcases htight_cand B₀ hB₀_not hB₀1 with rfl | rfl | rfl | rfl
        · exact absurd h03_in hB₀_not
        · simp at h0B₀
        · simp at h0B₀
        · rfl
      have hB₁_eq : B₁ = {1, 3} := by
        rcases htight_cand B₁ hB₁_not hB₁1 with rfl | rfl | rfl | rfl
        · exact absurd h03_in hB₁_not
        · rfl
        · simp at hsep1
        · simp at hsep1
      have hB₂_eq : B₂ = {2, 3} := by
        rcases htight_cand B₂ hB₂_not hB₂1 with rfl | rfl | rfl | rfl
        · exact absurd h03_in hB₂_not
        · simp at hsep2
        · rfl
        · simp at hsep2
      rw [hB₀_eq, sum_insert (by decide), sum_pair (by decide)] at hB₀1
      rw [hB₁_eq, sum_pair (by decide)] at hB₁1
      rw [hB₂_eq, sum_pair (by decide)] at hB₂1
      let t := w 3
      have ht_half : 1 / 2 < t := by dsimp only [t]; linarith [hw_pos 0]
      have hw_vec : w ∘ (1 : Equiv.Perm (Fin 4)) = ![2 * t - 1, 1 - t, 1 - t, t] := by
        ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
        · simp [t]; linarith
        · simp [t]; linarith
        · simp [t]; linarith
        · simp [t]
      by_cases ht_23 : t ≤ 2 / 3
      · refine lift_perm_clutter_bound 1 hw_pos hμ0 hμw hw_vec (fun S hS ↦ ?_)
          (curve7_lo_bound ht_half ht_23 hμ0
            ⟨by dsimp [t]; linarith [hμw 0], by dsimp [t]; linarith [hμw 1],
              by dsimp [t]; linarith [hμw 2], hμw 3⟩ hsum)
        have hid_S : Equiv.finsetCongr (1 : Equiv.Perm (Fin 4)) S = S := by
          ext x; simp only [Equiv.finsetCongr_apply, mem_map_equiv]; rfl
        rw [hid_S]
        rcases (mem_filter.mp hS).2 with h1 | h2 | rfl
        · exact hC45_sub (mem_filter.mpr ⟨mem_univ _, Or.inl h1⟩)
        · exact hC45_sub (mem_filter.mpr ⟨mem_univ _, Or.inr h2⟩)
        · exact h03_in
      · push Not at ht_23
        refine lift_perm_clutter_bound 1 hw_pos hμ0 hμw hw_vec (fun S hS ↦ ?_)
          (curve5b_bound ht_23.le (hw_bnd 3).2 hμ0
            ⟨by dsimp [t]; linarith [hμw 0], by dsimp [t]; linarith [hμw 1],
              by dsimp [t]; linarith [hμw 2], hμw 3⟩ hsum)
        have hid_S : Equiv.finsetCongr (1 : Equiv.Perm (Fin 4)) S = S := by
          ext x; simp only [Equiv.finsetCongr_apply, mem_map_equiv]; rfl
        rw [hid_S]; exact hC45_sub hS
    · exact case_pair12_c45 hw_pos (hw_bnd 3).2 hμ0 hμw hsum hw_forb hP1 hP2
        htight_cand hC45_sub h012_in h03_in h13_not h23_not

end CasePair12Mem

/-! ### Case 4: `{1, 2} ∉ C` (Chambers `4.1`..`4.4`, Tight Pairs Only) -/

section CasePair12Not

private lemma fin4_card3_has_forb123 {B : Finset (Fin 4)} (hc : #B = 3) :
    {1, 2} ⊂ B ∨ {1, 3} ⊂ B ∨ {2, 3} ⊂ B := by
  revert B hc; decide

private lemma fin4_perm_of_distinct {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b ∧ σ 2 = c ∧ σ 3 = d := by
  have huniv : ∀ f : Fin 4 → Fin 4, Function.Injective f → Function.Bijective f :=
    fun _ hf ↦ Finite.injective_iff_bijective.mp hf
  let f : Fin 4 → Fin 4 := fun i ↦
    if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  have hinj : Function.Injective f := fun i j hij ↦ by
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq_cases j with rfl | rfl | rfl | rfl <;>
      dsimp only [f] at hij <;> simp only [↓reduceIte] at hij
    all_goals first | rfl | exact (hab hij).elim | exact (hac hij).elim | exact (had hij).elim |
      exact (hbc hij).elim | exact (hbd hij).elim | exact (hcd hij).elim |
      exact (hab hij.symm).elim | exact (hac hij.symm).elim | exact (had hij.symm).elim |
      exact (hbc hij.symm).elim | exact (hbd hij.symm).elim | exact (hcd hij.symm).elim
  exact ⟨Equiv.ofBijective f (huniv f hinj), rfl, rfl, rfl, rfl⟩

private lemma fin4_fourth_vertex {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  revert a b c hab hac hbc; decide

private lemma fin4_two_of_three_nonzero {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a ≠ 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ c ≠ 0) ∨ (b ≠ 0 ∧ c ≠ 0) := by
  revert a b c hab hac hbc; decide

private lemma case_pair12_not_star {μ v w : Fin 4 → ℝ} {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hμ_pos : ∀ k, 0 < μ k) (hv1 : ∀ k, v k < 1) (hw_bnd : ∀ k, μ k < w k ∧ w k < 1)
    (hw_forb : ∀ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) → 1 ≤ ∑ k ∈ B, w k)
    (hsum : ∑ i, μ i < 1)
    (hforb123 : ∀ x y : Fin 4, x ≠ y → x ≠ 0 → y ≠ 0 →
      ({x, y} : Finset (Fin 4)) ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1))
    (h1 : w a + w b = 1) (h2 : w a + w c = 1) (h3 : w a + w d = 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) μ w := by
  let C := univ.filter fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1
  have hμ0 : ∀ k, 0 ≤ μ k := fun k ↦ (hμ_pos k).le
  have hw_pos : ∀ k, 0 < w k := fun k ↦ (hμ_pos k).trans (hw_bnd k).1
  have hμw : ∀ k, μ k ≤ w k := fun k ↦ (hw_bnd k).1.le
  rcases fin4_perm_of_distinct hab hac had hbc hbd hcd with ⟨σ, hs0, hs1, hs2, hs3⟩
  let s := w a
  have hs_half : s ≤ 1 / 2 := by
    rcases fin4_two_of_three_nonzero hbc hbd hcd with ⟨hb0, hc0⟩ | ⟨hb0, hd0⟩ | ⟨hc0, hd0⟩
    · have hg := hw_forb {b, c} (hforb123 b c hbc hb0 hc0)
      rw [sum_pair hbc] at hg; dsimp only [s]; linarith
    · have hg := hw_forb {b, d} (hforb123 b d hbd hb0 hd0)
      rw [sum_pair hbd] at hg; dsimp only [s]; linarith
    · have hg := hw_forb {c, d} (hforb123 c d hcd hc0 hd0)
      rw [sum_pair hcd] at hg; dsimp only [s]; linarith
  have hw_vec : w ∘ σ = ![s, 1 - s, 1 - s, 1 - s] := by
    ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · simp [hs0, s]
    · simp [hs1, s]; linarith
    · simp [hs2, s]; linarith
    · simp [hs3, s]; linarith
  have hsum_σ : ∑ i, (μ ∘ σ) i < 1 := by
    change ∑ i, μ (σ i) < 1; rwa [Equiv.sum_comp σ μ]
  exact lift_perm_clutter_bound σ hw_pos hμ0 hμw hw_vec
    (fun S hS ↦ c41_sub_of_lt_one hv1 (mem_filter.mpr ⟨mem_univ _, by
      have hc : #(Equiv.finsetCongr σ S) = #S := card_map _
      have := (mem_filter.mp hS).2; omega⟩))
    (c41_line_bound (hw_pos a) hs_half (fun i ↦ hμ0 (σ i))
      ⟨by dsimp [s]; rw [hs0]; exact hμw a,
        by dsimp [s]; rw [hs1]; linarith [hμw b],
        by dsimp [s]; rw [hs2]; linarith [hμw c],
        by dsimp [s]; rw [hs3]; linarith [hμw d]⟩ hsum_σ)

private lemma case_pair12_not_path {μ v w : Fin 4 → ℝ} {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hμ_pos : ∀ k, 0 < μ k) (hv1 : ∀ k, v k < 1) (hw_bnd : ∀ k, μ k < w k ∧ w k < 1)
    (hw_forb : ∀ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) → 1 ≤ ∑ k ∈ B, w k)
    (hsum : ∑ i, μ i < 1)
    (hforb123 : ∀ x y : Fin 4, x ≠ y → x ≠ 0 → y ≠ 0 →
      ({x, y} : Finset (Fin 4)) ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1))
    (h_ac : w a + w c = 1) (h_ad : w a + w d = 1) (h_bc : w b + w c = 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) μ w := by
  let C := univ.filter fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1
  have hμ0 : ∀ k, 0 ≤ μ k := fun k ↦ (hμ_pos k).le
  have hw_pos : ∀ k, 0 < w k := fun k ↦ (hμ_pos k).trans (hw_bnd k).1
  have hμw : ∀ k, μ k ≤ w k := fun k ↦ (hw_bnd k).1.le
  let t := w c
  by_cases hab_in : ({a, b} : Finset (Fin 4)) ∈ C
  · -- `{a, b} ∈ C` forces `0 ∈ {a, b}`, so `c ≠ 0` and `d ≠ 0`, hence `{c, d} ∉ C` and `1 / 2 ≤ t`!
    have hcd_nz : c ≠ 0 ∧ d ≠ 0 := by
      by_contra hno
      have ha0 : a ≠ 0 := fun h ↦ hno ⟨h ▸ hac.symm, h ▸ had.symm⟩
      have hb0 : b ≠ 0 := fun h ↦ hno ⟨h ▸ hbc.symm, h ▸ hbd.symm⟩
      exact hforb123 a b hab ha0 hb0 hab_in
    have hcd_forb := hw_forb {c, d} (hforb123 c d hcd hcd_nz.1 hcd_nz.2)
    rw [sum_pair hcd] at hcd_forb
    have ht_half : 1 / 2 ≤ t := by dsimp only [t]; linarith
    rcases fin4_perm_of_distinct hab hac had hbc hbd hcd with ⟨σ, hs0, hs1, hs2, hs3⟩
    have hw_vec : w ∘ σ = ![1 - t, 1 - t, t, t] := by
      ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
      · simp [hs0, t]; linarith
      · simp [hs1, t]; linarith
      · simp [hs2, t]
      · simp [hs3, t]; linarith
    have hsum_σ : ∑ i, (μ ∘ σ) i < 1 := by
      change ∑ i, μ (σ i) < 1; rwa [Equiv.sum_comp σ μ]
    refine lift_perm_clutter_bound σ hw_pos hμ0 hμw hw_vec (fun S hS ↦ ?_)
      (curve2_bound ht_half (hw_bnd c).2 (fun i ↦ hμ0 (σ i))
        ⟨by dsimp [t]; rw [hs0]; linarith [hμw a],
          by dsimp [t]; rw [hs1]; linarith [hμw b],
          by dsimp [t]; rw [hs2]; exact hμw c,
          by dsimp [t]; rw [hs3]; linarith [hμw d]⟩ hsum_σ)
    rcases (mem_filter.mp hS).2 with hle1 | rfl
    · exact c41_sub_of_lt_one hv1 (mem_filter.mpr ⟨mem_univ _, by
        have hc_m : #(Equiv.finsetCongr σ S) = #S := card_map _; omega⟩)
    · have hpair_eq : Equiv.finsetCongr σ {0, 1} = {a, b} := by
        ext x; simp only [Equiv.finsetCongr_apply, mem_map, Equiv.coe_toEmbedding,
          mem_insert, mem_singleton]
        constructor
        · rintro ⟨y, rfl | rfl, rfl⟩ <;> [exact Or.inl hs0; exact Or.inr hs1]
        · rintro (rfl | rfl) <;> [exact ⟨0, Or.inl rfl, hs0⟩; exact ⟨1, Or.inr rfl, hs1⟩]
      rwa [hpair_eq]
  · by_cases hcd_in : ({c, d} : Finset (Fin 4)) ∈ C
    · -- Symmetric: `{c, d} ∈ C` and `{a, b} ∉ C`, so `1 / 2 ≤ 1 - t`!
      have hab_forb := hw_forb {a, b} hab_in
      rw [sum_pair hab] at hab_forb
      let t' := 1 - t
      have ht'_half : 1 / 2 ≤ t' := by dsimp only [t', t]; linarith
      have ht'_lt1 : t' < 1 := by dsimp only [t', t]; linarith [hw_pos c]
      rcases fin4_perm_of_distinct hcd hac.symm hbc.symm had.symm hbd.symm hab with
        ⟨σ, hs0, hs1, hs2, hs3⟩
      have hw_vec : w ∘ σ = ![1 - t', 1 - t', t', t'] := by
        ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
        · simp [hs0, t', t]
        · simp [hs1, t', t]; linarith
        · simp [hs2, t', t]; linarith
        · simp [hs3, t', t]; linarith
      have hsum_σ : ∑ i, (μ ∘ σ) i < 1 := by
        change ∑ i, μ (σ i) < 1; rwa [Equiv.sum_comp σ μ]
      refine lift_perm_clutter_bound σ hw_pos hμ0 hμw hw_vec (fun S hS ↦ ?_)
        (curve2_bound ht'_half ht'_lt1 (fun i ↦ hμ0 (σ i))
          ⟨by dsimp [t', t]; rw [hs0]; linarith [hμw c],
            by dsimp [t', t]; rw [hs1]; linarith [hμw d],
            by dsimp [t', t]; rw [hs2]; linarith [hμw a],
            by dsimp [t', t]; rw [hs3]; linarith [hμw b]⟩ hsum_σ)
      rcases (mem_filter.mp hS).2 with hle1 | rfl
      · exact c41_sub_of_lt_one hv1 (mem_filter.mpr ⟨mem_univ _, by
          have hc_m : #(Equiv.finsetCongr σ S) = #S := card_map _; omega⟩)
      · have hpair_eq : Equiv.finsetCongr σ {0, 1} = {c, d} := by
          ext x; simp only [Equiv.finsetCongr_apply, mem_map, Equiv.coe_toEmbedding,
            mem_insert, mem_singleton]
          constructor
          · rintro ⟨y, rfl | rfl, rfl⟩ <;> [exact Or.inl hs0; exact Or.inr hs1]
          · rintro (rfl | rfl) <;> [exact ⟨0, Or.inl rfl, hs0⟩; exact ⟨1, Or.inr rfl, hs1⟩]
        rwa [hpair_eq]
    · -- Both `{a, b} ∉ C` and `{c, d} ∉ C`: `2 * (1 - t) ≥ 1` and `2 * t ≥ 1`, so `w = 1 / 2`!
      have hab_f := hw_forb {a, b} hab_in; rw [sum_pair hab] at hab_f
      have hcd_f := hw_forb {c, d} hcd_in; rw [sum_pair hcd] at hcd_f
      have ht_eq : t = 1 / 2 := by dsimp only [t] at *; linarith
      have hw_half : ∀ k : Fin 4, w k = 1 / 2 := fun k ↦ by
        have hall4 : ∀ k' a' b' c' d' : Fin 4, a' ≠ b' → a' ≠ c' → a' ≠ d' → b' ≠ c' →
            b' ≠ d' → c' ≠ d' → k' = a' ∨ k' = b' ∨ k' = c' ∨ k' = d' := by
          intro k'; fin_cases k' <;> decide
        rcases hall4 k a b c d hab hac had hbc hbd hcd with rfl | rfl | rfl | rfl <;>
          (dsimp only [t] at ht_eq; linarith)
      have hw_vec : w ∘ (1 : Equiv.Perm (Fin 4)) = ![1 / 2, 1 / 2, 1 / 2, 1 / 2] := by
        ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> simp [hw_half]
      exact lift_perm_clutter_bound 1 hw_pos hμ0 hμw hw_vec
        (fun S hS ↦ by
          have hid_S : Equiv.finsetCongr (1 : Equiv.Perm (Fin 4)) S = S := by
            ext x; simp only [Equiv.finsetCongr_apply, mem_map_equiv]; rfl
          rw [hid_S]; exact c41_sub_of_lt_one hv1 hS)
        (vert4_half_bound hμ0 (fun i ↦ by dsimp; linarith [hμw i, hw_half i]) hsum)

private lemma case_pair12_not {μ v w : Fin 4 → ℝ} (hv_mono : Monotone v)
    (hμ_pos : ∀ k, 0 < μ k) (hv1 : ∀ k, v k < 1) (hw_bnd : ∀ k, μ k < w k ∧ w k < 1)
    (hw_forb : ∀ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) → 1 ≤ ∑ k ∈ B, w k)
    (hP1 : ∀ r : Fin 4, ∃ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) ∧ r ∈ B ∧ ∑ k ∈ B, w k = 1)
    (hP2 : ∀ i j : Fin 4, i ≠ j → ∃ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) ∧
        ∑ k ∈ B, w k = 1 ∧ ¬ (i ∈ B ↔ j ∈ B))
    (hsum : ∑ i, μ i < 1)
    (h12_not :
      ({1, 2} : Finset (Fin 4)) ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1)) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) μ w := by
  let C := univ.filter fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1
  have hw_pos : ∀ k, 0 < w k := fun k ↦ (hμ_pos k).trans (hw_bnd k).1
  have hv12_ge1 : 1 ≤ v 1 + v 2 := by
    by_contra hlt; push Not at hlt
    exact h12_not (mem_filter.mpr ⟨mem_univ _, by rw [sum_pair (by decide)]; linarith⟩)
  have hforb123 : ∀ x y : Fin 4, x ≠ y → x ≠ 0 → y ≠ 0 → ({x, y} : Finset (Fin 4)) ∉ C := by
    intro x y hxy hx0 hy0 hmem
    have hlt := (mem_filter.mp hmem).2
    rw [sum_pair hxy] at hlt
    have h13 : v 1 ≤ v 3 := hv_mono (by decide)
    have h23 : v 2 ≤ v 3 := hv_mono (by decide)
    rcases fin4_eq_cases x with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq_cases y with rfl | rfl | rfl | rfl <;>
      (try contradiction) <;> linarith
  -- Every tight set has `#B = 2`:
  have htight_pair : ∀ B : Finset (Fin 4), B ∉ C → ∑ k ∈ B, w k = 1 →
      ∃ x y : Fin 4, x ≠ y ∧ B = {x, y} ∧ w x + w y = 1 := fun B hnotC hB1 ↦ by
    rcases tight_minimal_and_card hv1 hw_pos hw_forb hP2 hnotC hB1 with ⟨hmin, h2 | h3⟩
    · rcases card_eq_two.mp h2 with ⟨x, y, hxy, rfl⟩
      rw [sum_pair hxy] at hB1; exact ⟨x, y, hxy, rfl, hB1⟩
    · rcases fin4_card3_has_forb123 h3 with hs | hs | hs
      · exact absurd (hmin _ hs) (hforb123 1 2 (by decide) (by decide) (by decide))
      · exact absurd (hmin _ hs) (hforb123 1 3 (by decide) (by decide) (by decide))
      · exact absurd (hmin _ hs) (hforb123 2 3 (by decide) (by decide) (by decide))
  -- Neighbor helper from `(P1)`:
  have h_nbr : ∀ u : Fin 4, ∃ v_n : Fin 4, u ≠ v_n ∧ w u + w v_n = 1 := fun u ↦ by
    rcases hP1 u with ⟨B, hnotC, huB, hB1⟩
    rcases htight_pair B hnotC hB1 with ⟨x, y, hxy, rfl, hxy1⟩
    rcases mem_insert.mp huB with rfl | huy
    · exact ⟨y, hxy, hxy1⟩
    · rw [mem_singleton.mp huy]; exact ⟨x, hxy.symm, by linarith⟩
  -- Pick `a` tight with `0`, AND by `(P2) 0 a` pick a tight pair separating `0` and `a`:
  rcases h_nbr 0 with ⟨a, h0a, hw0a⟩
  rcases hP2 0 a h0a with ⟨B_s, hBs_not, hBs1, hsep_0a⟩
  rcases htight_pair B_s hBs_not hBs1 with ⟨u_s, v_s, huv_s, rfl, hw_uvs⟩
  -- One endpoint of `{u_s, v_s}` is in `{0, a}` and the other `x` is NOT in `{0, a}`!
  have hex_x : ∃ x : Fin 4, x ≠ 0 ∧ x ≠ a ∧ (w 0 + w x = 1 ∨ w a + w x = 1) := by
    have hsep_dec : ∀ a' u' v' : Fin 4, 0 ≠ a' → u' ≠ v' →
        ¬ (0 ∈ ({u', v'} : Finset (Fin 4)) ↔ a' ∈ ({u', v'} : Finset (Fin 4))) →
        (u' = 0 ∧ v' ≠ 0 ∧ v' ≠ a') ∨ (u' = a' ∧ v' ≠ 0 ∧ v' ≠ a') ∨
          (v' = 0 ∧ u' ≠ 0 ∧ u' ≠ a') ∨ (v' = a' ∧ u' ≠ 0 ∧ u' ≠ a') := by decide
    have hcases := hsep_dec a u_s v_s h0a huv_s hsep_0a
    rcases hcases with ⟨rfl, hv0, hva⟩ | ⟨rfl, hv0, hva⟩ | ⟨rfl, hu0, hua⟩ | ⟨rfl, hu0, hua⟩
    · exact ⟨v_s, hv0, hva, Or.inl hw_uvs⟩
    · exact ⟨v_s, hv0, hva, Or.inr hw_uvs⟩
    · exact ⟨u_s, hu0, hua, Or.inl (by linarith)⟩
    · exact ⟨u_s, hu0, hua, Or.inr (by linarith)⟩
  rcases hex_x with ⟨x, hx0, hxa, h0x | hax⟩
  · -- `0 - a` and `0 - x` are tight; let `y` be the 4th vertex and pick its tight neighbor `z`!
    rcases fin4_fourth_vertex h0a hx0.symm hxa.symm with ⟨y, hy0, hya, hyx⟩
    rcases h_nbr y with ⟨z, hyz, hwyz⟩
    have hz_dec : ∀ y' z' p q r : Fin 4, p ≠ q → p ≠ r → q ≠ r →
        y' ≠ p → y' ≠ q → y' ≠ r → y' ≠ z' → z' = p ∨ z' = q ∨ z' = r := by
      intro y'; fin_cases y' <;> decide
    have hz_cases : z = 0 ∨ z = a ∨ z = x :=
      hz_dec y z 0 a x h0a hx0.symm hxa.symm hy0 hya hyx hyz
    rcases hz_cases with rfl | rfl | rfl
    · exact case_pair12_not_star h0a hx0.symm hy0.symm hxa.symm hya.symm hyx.symm
        hμ_pos hv1 hw_bnd hw_forb hsum hforb123 hw0a h0x (by linarith)
    · -- Path `x - 0 - a - y` -> `{a_p, b_p} = {0, y}`, `{c_p, d_p} = {a, x}`:
      exact case_pair12_not_path hy0.symm h0a hx0.symm hya hyx hxa.symm
        hμ_pos hv1 hw_bnd hw_forb hsum hforb123 hw0a h0x (by linarith)
    · -- Path `a - 0 - x - y` -> `{a_p, b_p} = {0, y}`, `{c_p, d_p} = {x, a}`:
      exact case_pair12_not_path hy0.symm hx0.symm h0a hyx hya hxa
        hμ_pos hv1 hw_bnd hw_forb hsum hforb123 h0x hw0a (by linarith)
  · -- `a - 0` and `a - x` are tight; let `y` be the 4th vertex and pick its tight neighbor `z`!
    rcases fin4_fourth_vertex h0a.symm hxa.symm hx0.symm with ⟨y, hya, hy0, hyx⟩
    rcases h_nbr y with ⟨z, hyz, hwyz⟩
    have hz_dec : ∀ y' z' p q r : Fin 4, p ≠ q → p ≠ r → q ≠ r →
        y' ≠ p → y' ≠ q → y' ≠ r → y' ≠ z' → z' = p ∨ z' = q ∨ z' = r := by
      intro y'; fin_cases y' <;> decide
    have hz_cases : z = a ∨ z = 0 ∨ z = x :=
      hz_dec y z a 0 x h0a.symm hxa.symm hx0.symm hya hy0 hyx hyz
    rcases hz_cases with rfl | rfl | rfl
    · exact case_pair12_not_star h0a.symm hxa.symm hya.symm hx0.symm hy0.symm hyx.symm
        hμ_pos hv1 hw_bnd hw_forb hsum hforb123 (by linarith) hax (by linarith)
    · -- Path `x - a - 0 - y` -> `{a_p, b_p} = {a, y}`, `{c_p, d_p} = {0, x}`:
      exact case_pair12_not_path hya.symm h0a.symm hxa.symm hy0 hyx hx0.symm
        hμ_pos hv1 hw_bnd hw_forb hsum hforb123 (by linarith) hax (by linarith)
    · -- Path `0 - a - x - y` -> `{a_p, b_p} = {a, y}`, `{c_p, d_p} = {x, 0}`:
      exact case_pair12_not_path hya.symm hxa.symm h0a.symm hyx hy0 hx0
        hμ_pos hv1 hw_bnd hw_forb hsum hforb123 hax (by linarith) (by linarith)

end CasePair12Not

/-! ### Main Four-Variable Theorem -/

section MainFour

/-- Complete interior sorted chamber dispatch for `l = 4`. -/
private lemma interior_four_clutter_bound {μ v w : Fin 4 → ℝ}
    (hv_mono : Monotone v) (hμ_pos : ∀ k, 0 < μ k) (hv1 : ∀ k, v k < 1)
    (hw_bnd : ∀ k, μ k < w k ∧ w k < 1)
    (hw_forb : ∀ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) → 1 ≤ ∑ k ∈ B, w k)
    (hP1 : ∀ r : Fin 4, ∃ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) ∧ r ∈ B ∧ ∑ k ∈ B, w k = 1)
    (hP2 : ∀ i j : Fin 4, i ≠ j → ∃ B : Finset (Fin 4),
      B ∉ univ.filter (fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) ∧
        ∑ k ∈ B, w k = 1 ∧ ¬ (i ∈ B ↔ j ∈ B))
    (hsum : ∑ i, μ i < 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset μ T ≤
        clutterProb (univ.filter fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1) μ w := by
  let C := univ.filter fun S : Finset (Fin 4) ↦ ∑ k ∈ S, v k < 1
  by_cases h23 : ({2, 3} : Finset (Fin 4)) ∈ C
  · exact case_pair23_mem hv_mono hμ_pos hv1 hw_bnd hw_forb hP2 hsum h23
  · by_cases h13 : ({1, 3} : Finset (Fin 4)) ∈ C
    · exact False.elim (case_pair13_mem_23_not hv_mono hv1
        (fun k ↦ (hμ_pos k).trans (hw_bnd k).1) hw_forb hP2 h23 h13)
    · by_cases h12 : ({1, 2} : Finset (Fin 4)) ∈ C
      · exact case_pair12_mem_13_not hv_mono hμ_pos hv1 hw_bnd hw_forb hP1 hP2 hsum h13 h12
      · exact case_pair12_not hv_mono hμ_pos hv1 hw_bnd hw_forb hP1 hP2 hsum h12

/-- Zero-atom survival bound for `l = 4`: for any two-point zero-atom parameters
`(q, v)` on `Fin 4` with total expectation `< 1`, `samuelsQSubset (q * v) T ≤ zeroAtomSurvival q v`
for some proper subset `T`. -/
theorem exists_samuelsQSubset_le_zeroAtomSurvival_four (q v : Fin 4 → ℝ)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, q i * v i < 1) :
    ∃ T : Finset (Fin 4), #T < 4 ∧
      samuelsQSubset (fun i ↦ q i * v i) T ≤ zeroAtomSurvival q v := by
  by_cases hbd : ∃ r : Fin 4, q r = 0 ∨ v r = 0 ∨ 1 ≤ v r ∨ q r = 1
  · rcases hbd with ⟨r, hr⟩
    exact exists_samuelsQSubset_le_of_boundary exists_samuelsQSubset_le_zeroAtomSurvival_three
      q v hq hv hsum r hr
  · push Not at hbd
    let σ : Equiv.Perm (Fin 4) := Tuple.sort v
    let qs := q ∘ σ; let vs := v ∘ σ
    let μs : Fin 4 → ℝ := fun i ↦ qs i * vs i
    have hqs_pos : ∀ i, 0 < qs i := fun i ↦ lt_of_le_of_ne (hq (σ i)).1 (hbd (σ i)).1.symm
    have hvs_pos : ∀ i, 0 < vs i := fun i ↦ lt_of_le_of_ne (hv (σ i)) (hbd (σ i)).2.1.symm
    have hvs_lt1 : ∀ i, vs i < 1 := fun i ↦ (hbd (σ i)).2.2.1
    have hqs_lt1 : ∀ i, qs i < 1 := fun i ↦ lt_of_le_of_ne (hq (σ i)).2 (hbd (σ i)).2.2.2
    have hμs_pos : ∀ i, 0 < μs i := fun i ↦ mul_pos (hqs_pos i) (hvs_pos i)
    have hμsv : ∀ i, μs i < vs i := fun i ↦ mul_lt_of_lt_one_left (hvs_pos i) (hqs_lt1 i)
    have hsum_s : ∑ i, μs i < 1 := by
      have : ∑ i, μs i = ∑ i, q i * v i := Equiv.sum_comp σ (fun i ↦ q i * v i)
      linarith
    suffices hs : ∃ T' : Finset (Fin 4), #T' < 4 ∧ samuelsQSubset μs T' ≤ zeroAtomSurvival qs vs by
      rcases hs with ⟨T', hT', hle'⟩
      have hμs_eq : μs = (fun i ↦ q i * v i) ∘ σ := rfl
      rw [hμs_eq, samuelsQSubset_comp_perm, zeroAtomSurvival_comp_perm] at hle'
      exact ⟨T'.map σ.toEmbedding, by rwa [card_map], hle'⟩
    rcases exists_reduced_clutter_minimizer hμs_pos hμsv hvs_lt1 with
      ⟨w, hw_box, hw_forb, hw_prob, ⟨r, hwr⟩ | ⟨hbnd, hP1, hP2⟩⟩
    · have hw_pos : ∀ i, 0 < w i := fun i ↦ (hμs_pos i).trans_le (hw_box i).1
      let q_w : Fin 4 → ℝ := fun i ↦ μs i / w i
      have hqw_mem : ∀ i, q_w i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
        ⟨div_nonneg (hμs_pos i).le (hw_pos i).le, (div_le_one (hw_pos i)).mpr (hw_box i).1⟩
      have hqw_v : (fun i ↦ q_w i * w i) = μs := by
        ext i; exact div_mul_cancel₀ (μs i) (hw_pos i).ne'
      have hqr1 : q_w r = 1 := by dsimp only [q_w]; rw [hwr, div_self (hμs_pos r).ne']
      rcases exists_samuelsQSubset_le_of_boundary exists_samuelsQSubset_le_zeroAtomSurvival_three
        q_w w hqw_mem (fun i ↦ (hw_pos i).le) (by rw [hqw_v]; exact hsum_s) r
        (Or.inr (Or.inr (Or.inr hqr1))) with ⟨T', hT', hle'⟩
      rw [hqw_v] at hle'
      refine ⟨T', hT', hle'.trans ((zeroAtomSurvival_le_clutterProb _ hw_pos
        (fun i ↦ (hμs_pos i).le) (fun i ↦ (hw_box i).1) hw_forb).trans ?_)⟩
      rwa [← zeroAtomSurvival_eq_clutterProb qs vs hvs_pos] at hw_prob
    · rcases interior_four_clutter_bound (Tuple.monotone_sort v) hμs_pos hvs_lt1 hbnd hw_forb
        hP1 hP2 hsum_s with ⟨T', hT', hle'⟩
      refine ⟨T', hT', hle'.trans ?_⟩
      rwa [← zeroAtomSurvival_eq_clutterProb qs vs hvs_pos] at hw_prob

/-- **Samuels's Theorem for `1 ≤ l ≤ 4`** (Samuels 1966):
Samuels' conjecture `samuelsInf μ = samuelsMinQ μ` holds unconditionally for all `1 ≤ l ≤ 4` and
all sorted nonnegative mean vectors `μ : Fin l → ℝ` with `∑ i, μ i < 1`. -/
theorem samuelsConjectureFor_of_le_four {l : ℕ} (hl1 : 1 ≤ l) (hl4 : l ≤ 4) {μ : Fin l → ℝ}
    (hnn : ∀ i, 0 ≤ μ i) (hmono : Monotone μ) (hsum : ∑ i, μ i < 1) :
    SamuelsConjectureFor μ := by
  by_cases hl3 : l ≤ 3
  · exact samuelsConjectureFor_of_le_three hl1 hl3 hnn hmono hsum
  · have hl_eq : l = 4 := by omega
    subst hl_eq
    rw [samuelsConjectureFor_def]
    exact le_antisymm (samuelsInf_le_samuelsMinQ hl1 hnn hsum)
      (samuelsMinQ_le_samuelsInf_of_zeroAtom hnn hmono hsum
        exists_samuelsQSubset_le_zeroAtomSurvival_four)

end MainFour

end ProbabilityTheory
