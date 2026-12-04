/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Dynamics.OrbitEquivalence.VershikSystem

import all PaperLib.Dynamics.OrbitEquivalence.VershikSystem
import PaperLib.SetTheory.Descriptive.BoundedDegreeColoring
import PaperLib.SetTheory.Descriptive.FeldmanMoore
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Borel Bratteli–Vershik Realization of Aperiodic Borel Automorphisms

Proves the Borel Bratteli–Vershik realization theorem for aperiodic Borel automorphisms of standard
Borel spaces (Dougherty, Jackson, and Kechris 1994; Bezuglyi, Dooley, and Kwiatkowski 2006) via
finite Borel graph colorings, nested vanishing marker sections, and zero-dimensional Polish
Kakutani–Rokhlin towers.

## Main declarations

- `Dynamics.exists_borel_complete_section_of_aperiodic`: `N`-separated, `(2 * N)`-syndetic Borel
  complete sections for aperiodic Borel automorphisms.
- `Dynamics.exists_nested_vanishing_complete_sections`: antitone bi-recurrent Borel complete
  sections starting at `Set.univ` with empty intersection.
- `Dynamics.borel_bratteli_vershik_model_vanishing`: Borel conjugacy of any nonempty aperiodic
  standard Borel automorphism to a Vershik map with empty maximal and minimal path sets.
- `Dynamics.borel_bratteli_vershik_model`: Borel Bratteli–Vershik realization of any nonempty
  aperiodic standard Borel automorphism.
- `Dynamics.not_exists_borel_bratteli_vershik_model_id_int`: sharpness showing `MeasurableEquiv.refl
  ℤ` admits no Bratteli–Vershik realization with `B.maxPaths ≠ Set.univ`.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Dynamics

private lemma leftInverse_iterate {α : Type*} {f g : α → α} (hfg : LeftInverse g f) :
    ∀ (k : ℕ) (x : α), g^[k] (f^[k] x) = x
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      leftInverse_iterate hfg k (f x), hfg x]

private lemma leftInverse_iterate_of_le {α : Type*} {f g : α → α} (hfg : LeftInverse g f)
    {j m : ℕ} (hjm : j ≤ m) (x : α) : g^[j] (f^[m] x) = f^[m - j] x := by
  conv_lhs => rw [← Nat.add_sub_of_le hjm, Function.iterate_add_apply]
  exact leftInverse_iterate hfg j _

/-! ### 1. Bounded-Return Borel Complete Sections via Bounded-Degree Coloring -/

section MarkerSection

variable {X : Type*} [MeasurableSpace X]

private def stepGraph (T : X ≃ᵐ X) (N : ℕ) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ k ∈ Finset.Ico 1 N, (T : X → X)^[k] x = y ∨ (T : X → X)^[k] y = x
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨k, hk, hor⟩ := h.2; ⟨k, hk, hor.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma isBorelGraph_stepGraph [StandardBorelSpace X] (T : X ≃ᵐ X) (N : ℕ) :
    (stepGraph T N).IsBorelGraph := by
  have heq : {p : X × X | (stepGraph T N).Adj p.1 p.2} = {p : X × X | p.1 = p.2}ᶜ ∩
      ⋃ k ∈ Finset.Ico 1 N,
        ({p : X × X | (T : X → X)^[k] p.1 = p.2} ∪ {p : X × X | (T : X → X)^[k] p.2 = p.1}) := by
    ext ⟨x, y⟩; simp [stepGraph]
  rw [SimpleGraph.isBorelGraph_iff, heq]
  refine (measurable_fst.measurableSet_eq_of_standardBorel measurable_snd).compl.inter
    (Finset.measurableSet_biUnion _ fun k _ ↦ ?_)
  exact (((T.measurable.iterate k).comp measurable_fst).measurableSet_eq_of_standardBorel
    measurable_snd).union
    (((T.measurable.iterate k).comp measurable_snd).measurableSet_eq_of_standardBorel
      measurable_fst)

private lemma hasBoundedDegree_stepGraph (T : X ≃ᵐ X) (N : ℕ) :
    (stepGraph T N).HasBoundedDegree (2 * N) := by
  classical
  intro x
  let F : Finset X := (Finset.Ico 1 N).image (fun k ↦ (T : X → X)^[k] x) ∪
    (Finset.Ico 1 N).image (fun k ↦ (T.symm : X → X)^[k] x)
  have hsub : (stepGraph T N).neighborSet x ⊆ (F : Set X) := by
    rintro y ⟨_, k, hk, rfl | hy⟩
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))
    · rw [← leftInverse_iterate T.symm_apply_apply k y, hy]
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
  have hcard : F.card ≤ 2 * N := (Finset.card_union_le _ _).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by rw [Nat.card_Ico]; omega))
  exact (Set.encard_le_encard hsub).trans
    ((Set.encard_coe_eq_coe_finsetCard F).trans_le (Nat.cast_le.mpr hcard))

private def stepNbhd (T : X ≃ᵐ X) (N : ℕ) (S : Set X) : Set X :=
  ⋃ k ∈ Finset.Ico 1 N, ((T : X → X)^[k] ⁻¹' S ∪ (T.symm : X → X)^[k] ⁻¹' S)

private lemma mem_stepNbhd_iff {T : X ≃ᵐ X} {N : ℕ} {S : Set X} {x : X} :
    x ∈ stepNbhd T N S ↔
      ∃ k ∈ Finset.Ico 1 N, (T : X → X)^[k] x ∈ S ∨ (T.symm : X → X)^[k] x ∈ S := by
  simp [stepNbhd]

private lemma stepNbhd_mono {T : X ≃ᵐ X} {N : ℕ} {S₁ S₂ : Set X} (h : S₁ ⊆ S₂) :
    stepNbhd T N S₁ ⊆ stepNbhd T N S₂ :=
  biUnion_mono subset_rfl fun _ _ ↦ union_subset_union (preimage_mono h) (preimage_mono h)

private lemma mem_stepNbhd_iff_adj {T : X ≃ᵐ X}
    (haper : ∀ x : X, ∀ n : ℕ, 0 < n → (T : X → X)^[n] x ≠ x) {N : ℕ} {S : Set X} {x : X} :
    x ∈ stepNbhd T N S ↔ ∃ y ∈ S, (stepGraph T N).Adj x y := by
  rw [mem_stepNbhd_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, h1 | h2⟩
    · have hk0 : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Ico.mp hk).1
      exact ⟨(T : X → X)^[k] x, h1, (haper x k hk0).symm, k, hk, Or.inl rfl⟩
    · have hk0 : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Ico.mp hk).1
      refine ⟨(T.symm : X → X)^[k] x, h2, fun heq ↦ haper x k hk0 ?_, k, hk,
        Or.inr (leftInverse_iterate T.apply_symm_apply k x)⟩
      simpa [leftInverse_iterate T.apply_symm_apply] using congrArg (T : X → X)^[k] heq
  · rintro ⟨y, hy, _, k, hk, rfl | hky⟩
    · exact ⟨k, hk, Or.inl hy⟩
    · exact ⟨k, hk, Or.inr (by rwa [← hky, leftInverse_iterate T.symm_apply_apply])⟩

private def greedyStage (T : X ≃ᵐ X) (N : ℕ) (c : X → Fin (2 * N + 1)) : ℕ → Set X
  | 0 => ∅
  | m + 1 => greedyStage T N c m ∪ ({x : X | (c x).1 = m} \ stepNbhd T N (greedyStage T N c m))

private lemma measurableSet_greedyStage (T : X ≃ᵐ X) (N : ℕ) {c : X → Fin (2 * N + 1)}
    (hc : Measurable c) : ∀ m : ℕ, MeasurableSet (greedyStage T N c m)
  | 0 => MeasurableSet.empty
  | m + 1 => by
    have hcm : MeasurableSet {x : X | (c x).1 = m} := by
      by_cases hm : m < 2 * N + 1
      · convert hc (measurableSet_singleton (⟨m, hm⟩ : Fin (2 * N + 1))) using 1
        ext x; simp [Fin.ext_iff]
      · convert MeasurableSet.empty (α := X) using 1
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h ↦ hm (h ▸ (c x).isLt)
    have ih := measurableSet_greedyStage T N hc m
    exact ih.union (hcm.diff (Finset.measurableSet_biUnion _ fun k _ ↦
      ((T.measurable.iterate k) ih).union ((T.symm.measurable.iterate k) ih)))

private lemma indep_greedyStage {T : X ≃ᵐ X}
    (haper : ∀ x : X, ∀ n : ℕ, 0 < n → (T : X → X)^[n] x ≠ x) {N : ℕ}
    {c : X → Fin (2 * N + 1)} (hc : (stepGraph T N).IsBorelProperColoring c) :
    ∀ (m : ℕ) {x y : X}, x ∈ greedyStage T N c m → y ∈ greedyStage T N c m →
      ¬ (stepGraph T N).Adj x y
  | 0, _, _, hx, _ => hx.elim
  | m + 1, x, y, hx, hy => fun hadj ↦ by
    rcases hx with hxS | ⟨hxc, hxN⟩ <;> rcases hy with hyS | ⟨hyc, hyN⟩
    · exact indep_greedyStage haper hc m hxS hyS hadj
    · exact hyN ((mem_stepNbhd_iff_adj haper).mpr ⟨x, hxS, hadj.symm⟩)
    · exact hxN ((mem_stepNbhd_iff_adj haper).mpr ⟨y, hyS, hadj⟩)
    · exact hc.ne_of_adj hadj (Fin.ext (hxc.trans hyc.symm))

private lemma maximal_greedyStage (T : X ≃ᵐ X) (N : ℕ) (c : X → Fin (2 * N + 1)) :
    ∀ (m : ℕ) (x : X), (c x).1 < m →
      x ∈ greedyStage T N c m ∨ x ∈ stepNbhd T N (greedyStage T N c m)
  | 0, _, hlt => (Nat.not_lt_zero _ hlt).elim
  | m + 1, x, hlt => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
    · exact (maximal_greedyStage T N c m x hlt').imp (fun h ↦ subset_union_left h)
        (fun h ↦ stepNbhd_mono subset_union_left h)
    · by_cases hxN : x ∈ stepNbhd T N (greedyStage T N c m)
      · exact Or.inr (stepNbhd_mono subset_union_left hxN)
      · exact Or.inl (Or.inr ⟨heq, hxN⟩)

private lemma syndetic_of_cover {α : Type*} {f g : α → α} (hfg : LeftInverse g f) {M : Set α}
    {N : ℕ} (hN : 1 ≤ N)
    (hcov : ∀ y : α, y ∈ M ∨ ∃ j ∈ Finset.Ico 1 N, f^[j] y ∈ M ∨ g^[j] y ∈ M) (x : α) :
    ∃ k : ℕ, 1 ≤ k ∧ k < 2 * N ∧ f^[k] x ∈ M := by
  rcases hcov (f^[N] x) with hyM | ⟨j, hj, hj1 | hj2⟩
  · exact ⟨N, hN, by omega, hyM⟩
  · obtain ⟨_, _⟩ := Finset.mem_Ico.mp hj
    exact ⟨j + N, by omega, by omega, by rwa [Function.iterate_add_apply]⟩
  · obtain ⟨_, hj_lt⟩ := Finset.mem_Ico.mp hj
    exact ⟨N - j, by omega, by omega,
      by rwa [← leftInverse_iterate_of_le hfg (Nat.le_of_lt hj_lt)]⟩

private lemma exists_borel_marker_pos [StandardBorelSpace X] (T : X ≃ᵐ X)
    (haper : ∀ x : X, ∀ n : ℕ, 0 < n → (T : X → X)^[n] x ≠ x) {N : ℕ} (hN : 1 ≤ N) :
    ∃ M : Set X, MeasurableSet M ∧
      (∀ x ∈ M, ∀ k : ℕ, 1 ≤ k → k < N → (T : X → X)^[k] x ∉ M) ∧
      (∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ k < 2 * N ∧ (T : X → X)^[k] x ∈ M) ∧
      (∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ k < 2 * N ∧ (T.symm : X → X)^[k] x ∈ M) := by
  obtain ⟨c, hc⟩ :=
    (isBorelGraph_stepGraph T N).exists_isBorelProperColoring_fin (hasBoundedDegree_stepGraph T N)
  let M : Set X := greedyStage T N c (2 * N + 1)
  have hcov (y : X) : y ∈ M ∨
      ∃ j ∈ Finset.Ico 1 N, (T : X → X)^[j] y ∈ M ∨ (T.symm : X → X)^[j] y ∈ M :=
    (maximal_greedyStage T N c (2 * N + 1) y (c y).isLt).imp id mem_stepNbhd_iff.mp
  refine ⟨M, measurableSet_greedyStage T N hc.measurable (2 * N + 1), fun x hx k hk1 hkN hkx ↦
    indep_greedyStage haper hc (2 * N + 1) hx hkx
      ⟨(haper x k (lt_of_lt_of_le Nat.zero_lt_one hk1)).symm, k,
        Finset.mem_Ico.mpr ⟨hk1, hkN⟩, Or.inl rfl⟩,
    syndetic_of_cover T.symm_apply_apply hN hcov,
    syndetic_of_cover T.apply_symm_apply hN fun y ↦
      (hcov y).imp id fun ⟨j, hj, hor⟩ ↦ ⟨j, hj, hor.symm⟩⟩

/-- Every aperiodic Borel automorphism `T : X ≃ᵐ X` on a standard Borel space `X` admits, for every
`N ≥ 1`, a Borel complete section `M : Set X` whose positive `T`-returns are separated by at least
`N` steps and that meets every forward and backward `T`-orbit within strictly fewer than `2 * N`
steps. -/
theorem exists_borel_complete_section_of_aperiodic [StandardBorelSpace X]
    (T : X ≃ᵐ X) (haper : ∀ x : X, ∀ n : ℕ, 0 < n → (T : X → X)^[n] x ≠ x)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ M : Set X, MeasurableSet M ∧
      (∀ x ∈ M, ∀ k : ℕ, 1 ≤ k → k < N → (T : X → X)^[k] x ∉ M) ∧
      (∀ x : X, ∃ k : ℕ, k < 2 * N ∧ (T : X → X)^[k] x ∈ M) ∧
      (∀ x : X, ∃ k : ℕ, k < 2 * N ∧ (T.symm : X → X)^[k] x ∈ M) :=
  let ⟨M, hM_meas, hM_sep, hM_fwd, hM_bwd⟩ := exists_borel_marker_pos T haper hN
  ⟨M, hM_meas, hM_sep,
    fun x ↦ let ⟨k, _, hk, hx⟩ := hM_fwd x; ⟨k, hk, hx⟩,
    fun x ↦ let ⟨k, _, hk, hx⟩ := hM_bwd x; ⟨k, hk, hx⟩⟩

end MarkerSection

/-! ### 2. Induced First-Return Automorphisms and Nested Vanishing Complete Sections -/

section VanishingSections

variable {X : Type*}

private noncomputable def firstReturnTime (f : X → X) (S : Set X)
    (hfwd : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ f^[k] x ∈ S) (x : X) : ℕ := by
  classical exact Nat.find (hfwd x)

private lemma firstReturnTime_spec {f : X → X} {S : Set X}
    (hfwd : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ f^[k] x ∈ S) (x : X) :
    1 ≤ firstReturnTime f S hfwd x ∧ f^[firstReturnTime f S hfwd x] x ∈ S := by
  classical exact Nat.find_spec (hfwd x)

private lemma firstReturnTime_min {f : X → X} {S : Set X}
    (hfwd : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ f^[k] x ∈ S) {x : X} {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j < firstReturnTime f S hfwd x) : f^[j] x ∉ S := by
  classical exact fun hmem ↦ Nat.find_min (hfwd x) hj ⟨hj1, hmem⟩

private lemma firstReturnTime_le_of_mem {f : X → X} {S : Set X}
    (hfwd : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ f^[k] x ∈ S) {x : X} {k : ℕ}
    (hk1 : 1 ≤ k) (hmem : f^[k] x ∈ S) : firstReturnTime f S hfwd x ≤ k := by
  classical exact Nat.find_min' (hfwd x) ⟨hk1, hmem⟩

private noncomputable def firstReturnMap (f : X → X) (S : Set X)
    (hfwd : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ f^[k] x ∈ S) (x : S) : S :=
  ⟨f^[firstReturnTime f S hfwd x.1] x.1, (firstReturnTime_spec hfwd x.1).2⟩

private lemma firstReturnMap_iterate_bounded {f : X → X} {S : Set X} {L : ℕ}
    (hfwd : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ f^[k] x ∈ S)
    (hL : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ k ≤ L ∧ f^[k] x ∈ S) :
    ∀ (m : ℕ) (x : S), ∃ K : ℕ, m ≤ K ∧ K ≤ m * L ∧
      ((firstReturnMap f S hfwd)^[m] x).1 = f^[K] x.1
  | 0, _ => ⟨0, le_rfl, Nat.zero_le _, rfl⟩
  | m + 1, x => by
    obtain ⟨K, hKm, hKL, hKeq⟩ := firstReturnMap_iterate_bounded hfwd hL m x
    let z := (firstReturnMap f S hfwd)^[m] x; let r := firstReturnTime f S hfwd z.1
    have hr1 : 1 ≤ r := (firstReturnTime_spec hfwd z.1).1
    obtain ⟨k₀, hk₀1, hk₀L, hk₀mem⟩ := hL z.1
    have hrL : r ≤ L := (firstReturnTime_le_of_mem hfwd hk₀1 hk₀mem).trans hk₀L
    exact ⟨r + K, by omega, by nlinarith, by
      rw [Function.iterate_succ_apply', Function.iterate_add_apply, ← hKeq]; rfl⟩

variable [MeasurableSpace X]

private lemma measurableSet_firstReturnTime_eq {f : X → X} (hf : Measurable f) {S : Set X}
    (hS : MeasurableSet S) (hfwd : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ f^[k] x ∈ S) :
    ∀ m : ℕ, MeasurableSet {x : X | firstReturnTime f S hfwd x = m}
  | 0 => by
    convert MeasurableSet.empty (α := X) using 1
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    have := (firstReturnTime_spec hfwd x).1; omega
  | m + 1 => by
    have heq : {x : X | firstReturnTime f S hfwd x = m + 1} =
        f^[m + 1] ⁻¹' S ∩ ⋂ j ∈ Finset.Ico 1 (m + 1), (f^[j] ⁻¹' S)ᶜ := by
      ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter, Finset.mem_Ico,
        mem_compl_iff]
      exact ⟨fun h ↦ h ▸ ⟨(firstReturnTime_spec hfwd x).2,
        fun j hj ↦ firstReturnTime_min hfwd hj.1 hj.2⟩, fun ⟨hmem, hmin⟩ ↦ le_antisymm
        (firstReturnTime_le_of_mem hfwd (by omega) hmem) (by_contra fun _ ↦
          hmin _ ⟨(firstReturnTime_spec hfwd x).1, by omega⟩ (firstReturnTime_spec hfwd x).2)⟩
    rw [heq]
    exact ((hf.iterate (m + 1)) hS).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ ((hf.iterate j) hS).compl)

private lemma measurable_firstReturnMap {f : X → X} (hf : Measurable f) {S : Set X}
    (hS : MeasurableSet S) (hfwd : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ f^[k] x ∈ S) :
    Measurable (firstReturnMap f S hfwd) := by
  refine Measurable.subtype_mk fun A hA ↦ ?_
  have heq : (fun x : S ↦ f^[firstReturnTime f S hfwd x.1] x.1) ⁻¹' A =
      ⋃ m : ℕ, ((Subtype.val : S → X) ⁻¹' {x : X | firstReturnTime f S hfwd x = m}) ∩
        ((fun x : S ↦ f^[m] x.1) ⁻¹' A) := by
    ext x; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨_, hm, h⟩ ↦ hm ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦
    (measurable_subtype_coe (measurableSet_firstReturnTime_eq hf hS hfwd m)).inter
      (((hf.iterate m).comp measurable_subtype_coe) hA)

private lemma firstReturnMap_symm_left_inv (T : X ≃ᵐ X) {S : Set X}
    (hfwd : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ (T : X → X)^[k] x ∈ S)
    (hbwd : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ (T.symm : X → X)^[k] x ∈ S) (x : S) :
    firstReturnMap T.symm S hbwd (firstReturnMap T S hfwd x) = x := by
  let r := firstReturnTime T S hfwd x.1; let y : S := firstReturnMap T S hfwd x
  have hr1 : 1 ≤ r := (firstReturnTime_spec hfwd x.1).1
  have hret_eq : firstReturnTime T.symm S hbwd y.1 = r :=
    le_antisymm (firstReturnTime_le_of_mem hbwd hr1 (by
      change (T.symm : X → X)^[r] ((T : X → X)^[r] x.1) ∈ S
      rw [leftInverse_iterate T.symm_apply_apply]; exact x.2)) (by_contra fun _ ↦ by
      let j := firstReturnTime T.symm S hbwd y.1
      have hj1 : 1 ≤ j := (firstReturnTime_spec hbwd y.1).1
      have hj_mem : (T.symm : X → X)^[j] ((T : X → X)^[r] x.1) ∈ S :=
        (firstReturnTime_spec hbwd y.1).2
      rw [leftInverse_iterate_of_le T.symm_apply_apply (by omega)] at hj_mem
      exact firstReturnTime_min hfwd (j := r - j) (by omega) (by omega) hj_mem)
  ext; change (T.symm : X → X)^[firstReturnTime T.symm S hbwd y.1] ((T : X → X)^[r] x.1) = x.1
  rw [hret_eq, leftInverse_iterate T.symm_apply_apply]

private noncomputable def firstReturnEquiv (T : X ≃ᵐ X) {S : Set X} (hS : MeasurableSet S)
    (hfwd : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ (T : X → X)^[k] x ∈ S)
    (hbwd : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ (T.symm : X → X)^[k] x ∈ S) : S ≃ᵐ S :=
  ⟨⟨firstReturnMap T S hfwd, firstReturnMap T.symm S hbwd,
    firstReturnMap_symm_left_inv T hfwd hbwd, firstReturnMap_symm_left_inv T.symm hbwd hfwd⟩,
    measurable_firstReturnMap T.measurable hS hfwd,
    measurable_firstReturnMap T.symm.measurable hS hbwd⟩

private lemma induced_syndetic_bound {α : Type*} {f : α → α} {S : Set α} {n : ℕ}
    (hfwd : ∀ x : α, ∃ k : ℕ, 1 ≤ k ∧ f^[k] x ∈ S)
    (hL : ∀ x : α, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ^ n ∧ f^[k] x ∈ S) {U : Set S}
    (hU : ∀ u : S, ∃ j : ℕ, 1 ≤ j ∧ j < 2 * 2 ∧ (firstReturnMap f S hfwd)^[j] u ∈ U) (x : α) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ^ (n + 1) ∧ f^[k] x ∈ Subtype.val '' U := by
  obtain ⟨k₀, hk₀1, hk₀L, hk₀mem⟩ := hL x; let u₀ : S := ⟨f^[k₀] x, hk₀mem⟩
  obtain ⟨j, hj1, hj4, hjU⟩ := hU u₀
  obtain ⟨K, hKj, hKL, hKeq⟩ := firstReturnMap_iterate_bounded hfwd hL j u₀
  have : j ≤ 3 := by omega
  have : 3 * 4 ^ n + 4 ^ n = 4 ^ (n + 1) := by ring
  exact ⟨K + k₀, by omega, by nlinarith, by
    rw [Function.iterate_add_apply, ← hKeq]; exact ⟨(firstReturnMap f S hfwd)^[j] u₀, hjU, rfl⟩⟩

private structure SeparatedMarker (T : X ≃ᵐ X) (n : ℕ) where
  set : Set X
  measurableSet : MeasurableSet set
  sep : ∀ x ∈ set, ∀ k : ℕ, 1 ≤ k → k < 2 ^ n → (T : X → X)^[k] x ∉ set
  fwd : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ^ n ∧ (T : X → X)^[k] x ∈ set
  bwd : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ^ n ∧ (T.symm : X → X)^[k] x ∈ set

private noncomputable def stepSeparatedMarker [StandardBorelSpace X] (T : X ≃ᵐ X)
    (haper : ∀ x : X, ∀ n : ℕ, 0 < n → (T : X → X)^[n] x ≠ x) {n : ℕ}
    (D : SeparatedMarker T n) : {D' : SeparatedMarker T (n + 1) // D'.set ⊆ D.set} := by
  let _ : StandardBorelSpace D.set := D.measurableSet.standardBorel
  have hfwd (x : X) : ∃ k : ℕ, 1 ≤ k ∧ (T : X → X)^[k] x ∈ D.set :=
    let ⟨k, hk1, _, hk⟩ := D.fwd x; ⟨k, hk1, hk⟩
  have hbwd (x : X) : ∃ k : ℕ, 1 ≤ k ∧ (T.symm : X → X)^[k] x ∈ D.set :=
    let ⟨k, hk1, _, hk⟩ := D.bwd x; ⟨k, hk1, hk⟩
  let TS : D.set ≃ᵐ D.set := firstReturnEquiv T D.measurableSet hfwd hbwd
  have hTS_aper (u : D.set) (m : ℕ) (hm : 0 < m) : (TS : D.set → D.set)^[m] u ≠ u := fun heq ↦ by
    obtain ⟨K, hKm, _, hKeq⟩ := firstReturnMap_iterate_bounded hfwd D.fwd m u
    exact haper u.1 K (lt_of_lt_of_le hm hKm) (hKeq.symm.trans (congrArg Subtype.val heq))
  have hex := exists_borel_marker_pos TS hTS_aper (N := 2) (by omega)
  let U : Set D.set := Classical.choose hex
  obtain ⟨hU_meas, hU_sep, hU_fwd, hU_bwd⟩ := Classical.choose_spec hex
  let S' : Set X := Subtype.val '' U
  have hS'_sub : S' ⊆ D.set := by rintro _ ⟨u, _, rfl⟩; exact u.2
  refine ⟨⟨S', (MeasurableEmbedding.subtype_coe D.measurableSet).measurableSet_image.mpr hU_meas,
    ?_, induced_syndetic_bound hfwd D.fwd hU_fwd, induced_syndetic_bound hbwd D.bwd hU_bwd⟩,
    hS'_sub⟩
  rintro _ ⟨u, huU, rfl⟩ k hk1 hklt hkx
  let r₁ := firstReturnTime T D.set hfwd u.1
  have hr₁_ge : 2 ^ n ≤ r₁ := by_contra fun _ ↦ D.sep u.1 u.2 r₁
    (firstReturnTime_spec hfwd u.1).1 (by omega) (firstReturnTime_spec hfwd u.1).2
  rcases lt_trichotomy k r₁ with hkr | rfl | hkr
  · exact firstReturnTime_min hfwd hk1 hkr (hS'_sub hkx)
  · rcases hkx with ⟨w, hwU, hw_eq⟩
    exact hU_sep u huU 1 le_rfl (by omega) (show TS u ∈ U from (Subtype.ext hw_eq : w = TS u) ▸ hwU)
  · let u₁ : D.set := TS u; let r₂ := firstReturnTime T D.set hfwd u₁.1
    have hr₂_ge : 2 ^ n ≤ r₂ := by_contra fun _ ↦ D.sep u₁.1 u₁.2 r₂
      (firstReturnTime_spec hfwd u₁.1).1 (by omega) (firstReturnTime_spec hfwd u₁.1).2
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hmemD : (T : X → X)^[k - r₁] u₁.1 ∈ D.set := by
      change (T : X → X)^[k - r₁] ((T : X → X)^[r₁] u.1) ∈ D.set
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hkr)]
      exact hS'_sub hkx
    exact firstReturnTime_min hfwd (j := k - r₁) (by omega) (by omega) hmemD

private noncomputable def separatedMarkerSeq [StandardBorelSpace X] (T : X ≃ᵐ X)
    (haper : ∀ x : X, ∀ n : ℕ, 0 < n → (T : X → X)^[n] x ≠ x) : ∀ n : ℕ, SeparatedMarker T n
  | 0 => ⟨Set.univ, MeasurableSet.univ, fun _ _ _ hk1 hklt ↦ by omega,
      fun _ ↦ ⟨1, le_rfl, le_rfl, mem_univ _⟩, fun _ ↦ ⟨1, le_rfl, le_rfl, mem_univ _⟩⟩
  | n + 1 => (stepSeparatedMarker T haper (separatedMarkerSeq T haper n)).1

private lemma hit_sdiff_of_sep {α : Type*} {f : α → α} {A B : Set α} {L : ℕ}
    (hfwd : ∀ x : α, ∃ k : ℕ, 1 ≤ k ∧ k ≤ L ∧ f^[k] x ∈ A)
    (hsep : ∀ y ∈ B, ∀ m : ℕ, 1 ≤ m → f^[m] y ∉ B) (x : α) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * L ∧ f^[k] x ∈ A \ B := by
  obtain ⟨k₁, hk₁1, hk₁L, hy₁⟩ := hfwd x
  by_cases h1 : f^[k₁] x ∈ B
  · obtain ⟨k₂, hk₂1, hk₂L, hy₂⟩ := hfwd (f^[k₁] x)
    exact ⟨k₂ + k₁, by omega, by omega,
      by rw [Function.iterate_add_apply]; exact ⟨hy₂, hsep _ h1 k₂ hk₂1⟩⟩
  · exact ⟨k₁, hk₁1, by omega, ⟨hy₁, h1⟩⟩

private lemma exists_nested_vanishing_bounded_markers [StandardBorelSpace X]
    (T : X ≃ᵐ X) (haper : ∀ x : X, ∀ n : ℕ, 0 < n → (T : X → X)^[n] x ≠ x) :
    ∃ (M : ℕ → Set X) (Bnd : ℕ → ℕ),
      M 0 = Set.univ ∧ Antitone M ∧ (∀ n : ℕ, MeasurableSet (M n)) ∧
      (∀ (n : ℕ) (x : X), ∃ k : ℕ, 1 ≤ k ∧ k ≤ Bnd n ∧ (T : X → X)^[k] x ∈ M n) ∧
      (∀ (n : ℕ) (x : X), ∃ k : ℕ, 1 ≤ k ∧ k ≤ Bnd n ∧ (T.symm : X → X)^[k] x ∈ M n) ∧
      (⋂ n : ℕ, M n) = ∅ := by
  let S (n : ℕ) : Set X := (separatedMarkerSeq T haper n).set
  have hS_anti : Antitone S := antitone_nat_of_succ_le fun n ↦
    (stepSeparatedMarker T haper (separatedMarkerSeq T haper n)).2
  let Sinf : Set X := ⋂ k : ℕ, S k
  have hSinf_meas : MeasurableSet Sinf :=
    MeasurableSet.iInter fun n ↦ (separatedMarkerSeq T haper n).measurableSet
  have hSinf_fwd (y : X) (hy : y ∈ Sinf) (m : ℕ) (hm1 : 1 ≤ m) : (T : X → X)^[m] y ∉ Sinf :=
    fun hym ↦ (separatedMarkerSeq T haper m).sep y (mem_iInter.mp hy m) m hm1
      Nat.lt_two_pow_self (mem_iInter.mp hym m)
  have hSinf_bwd (y : X) (hy : y ∈ Sinf) (m : ℕ) (hm1 : 1 ≤ m) : (T.symm : X → X)^[m] y ∉ Sinf :=
    fun hym ↦ hSinf_fwd _ hym m hm1 (by rwa [leftInverse_iterate T.apply_symm_apply])
  let M : ℕ → Set X | 0 => Set.univ | n + 1 => S (n + 1) \ Sinf
  exact ⟨M, fun n ↦ 2 * 4 ^ n, rfl,
    antitone_nat_of_succ_le fun n ↦ match n with
      | 0 => subset_univ _
      | n + 1 => sdiff_subset_sdiff_left (hS_anti (Nat.le_succ (n + 1))),
    fun n ↦ match n with
      | 0 => .univ
      | n + 1 => (separatedMarkerSeq T haper (n + 1)).measurableSet.diff hSinf_meas,
    fun n x ↦ match n with
      | 0 => ⟨1, le_rfl, show 1 ≤ 2 * 4 ^ 0 by omega, mem_univ _⟩
      | n + 1 => hit_sdiff_of_sep (separatedMarkerSeq T haper (n + 1)).fwd hSinf_fwd x,
    fun n x ↦ match n with
      | 0 => ⟨1, le_rfl, show 1 ≤ 2 * 4 ^ 0 by omega, mem_univ _⟩
      | n + 1 => hit_sdiff_of_sep (separatedMarkerSeq T haper (n + 1)).bwd hSinf_bwd x,
    eq_empty_iff_forall_notMem.mpr fun x hx ↦ (mem_iInter.mp hx 1).2 (mem_iInter.mpr fun k ↦
      match k with | 0 => mem_univ x | k + 1 => (mem_iInter.mp hx (k + 1)).1)⟩

/-- **Dougherty–Jackson–Kechris Vanishing Marker Theorem**: every aperiodic Borel automorphism
`T : X ≃ᵐ X` on a standard Borel space `X` admits an antitone sequence `M : ℕ → Set X` of Borel
complete sections with `M 0 = Set.univ` and `(⋂ n, M n) = ∅` such that every forward and backward
`T`-orbit meets each `M n` at positive times. -/
theorem exists_nested_vanishing_complete_sections [StandardBorelSpace X]
    (T : X ≃ᵐ X) (haper : ∀ x : X, ∀ n : ℕ, 0 < n → (T : X → X)^[n] x ≠ x) :
    ∃ M : ℕ → Set X, M 0 = Set.univ ∧ Antitone M ∧ (∀ n : ℕ, MeasurableSet (M n)) ∧
      (∀ (n : ℕ) (x : X), ∃ k : ℕ, 1 ≤ k ∧ (T : X → X)^[k] x ∈ M n) ∧
      (∀ (n : ℕ) (x : X), ∃ k : ℕ, 1 ≤ k ∧ (T.symm : X → X)^[k] x ∈ M n) ∧
      (⋂ n : ℕ, M n) = ∅ :=
  let ⟨M, _, hM0, hM_anti, hM_meas, hM_fwd, hM_bwd, hM_empty⟩ :=
    exists_nested_vanishing_bounded_markers T haper
  ⟨M, hM0, hM_anti, hM_meas,
    fun n x ↦ let ⟨k, hk1, _, hk⟩ := hM_fwd n x; ⟨k, hk1, hk⟩,
    fun n x ↦ let ⟨k, hk1, _, hk⟩ := hM_bwd n x; ⟨k, hk1, hk⟩, hM_empty⟩

end VanishingSections

/-! ### 3. Equivariant Zero-Dimensional Polish Refinement and Clopen Small-Diameter Covers -/

section ZeroDimPolish

private def zpowPerm {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X) :
    Multiplicative ℤ →* Equiv.Perm X where
  toFun g := T.toEquiv ^ Multiplicative.toAdd g
  map_one' := zpow_zero T.toEquiv
  map_mul' g₁ g₂ := zpow_add T.toEquiv (Multiplicative.toAdd g₁) (Multiplicative.toAdd g₂)

private lemma measurable_zpowPerm {X : Type*} [MeasurableSpace X] (T : X ≃ᵐ X)
    (g : Multiplicative ℤ) : Measurable (zpowPerm T g) := by
  change Measurable ((T.toEquiv ^ Multiplicative.toAdd g : Equiv.Perm X) : X → X)
  cases Multiplicative.toAdd g with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Equiv.Perm.coe_pow]; exact T.measurable.iterate k
  | negSucc _ =>
    rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; exact T.symm.measurable.iterate _

private structure InvariantPolish {X : Type*} [mX : MeasurableSpace X] (T : X ≃ᵐ X) where
  top : TopologicalSpace X
  polish : @PolishSpace X top
  borel_eq : mX = @borel X top
  cont : ∀ g : Multiplicative ℤ, @Continuous X X top top (zpowPerm T g)

private noncomputable def refineInvariantPolish {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X}
    (P : InvariantPolish T) {ι : Type*} [Countable ι] (A : ι → Set X)
    (hA : ∀ i : ι, MeasurableSet (A i)) :
    {P' : InvariantPolish T // P'.top ≤ P.top ∧
      ∀ i : ι, @IsClosed X P'.top (A i) ∧ @IsOpen X P'.top (A i)} := by
  let _ : Countable (Multiplicative ℤ) :=
    Function.Injective.countable Multiplicative.toAdd.injective
  have hex : ∀ i : ι, ∃ s : TopologicalSpace X,
      s ≤ P.top ∧ @PolishSpace X s ∧ @IsClosed X s (A i) ∧ @IsOpen X s (A i) := fun i ↦ by
    let _ : TopologicalSpace X := P.top
    let _ : PolishSpace X := P.polish
    let _ : BorelSpace X := ⟨P.borel_eq⟩
    exact (hA i).isClopenable
  choose s hs_le hs_pol hs_closed hs_open using hex
  let fam : Option (Multiplicative ℤ × ι) → TopologicalSpace X
    | none => P.top
    | some (g, i) => (s i).induced (zpowPerm T g)
  have hfam_pol : ∀ o, @PolishSpace X (fam o)
    | none => P.polish
    | some (g, i) => @Equiv.polishSpace_induced X X (s i) (hs_pol i) (zpowPerm T g)
  have hfam_le : ∀ o, fam o ≤ P.top
    | none => le_rfl
    | some (g, i) => fun U hU ↦ ⟨(zpowPerm T g⁻¹) ⁻¹' U,
        hs_le i _ (@IsOpen.preimage X X P.top P.top (zpowPerm T g⁻¹) (P.cont g⁻¹) U hU), by
        ext x; simp⟩
  let t' : TopologicalSpace X := ⨅ o : Option (Multiplicative ℤ × ι), fam o
  have ht'_le : t' ≤ P.top := iInf_le fam none
  have ht'_pol : @PolishSpace X t' :=
    @PolishSpace.iInf X _ _ fam ⟨none, hfam_le⟩ hfam_pol
  have ht'_bor : ‹MeasurableSpace X› = @borel X t' :=
    P.borel_eq.trans (@borel_eq_borel_of_le X t' P.top ht'_pol P.polish ht'_le).symm
  have ht'_cont : ∀ h : Multiplicative ℤ, @Continuous X X t' t' (zpowPerm T h) := fun h ↦ by
    change @Continuous X X t' (⨅ o, fam o) (zpowPerm T h)
    rw [continuous_iInf_rng]
    rintro (_ | ⟨g, i⟩)
    · exact continuous_le_dom ht'_le (P.cont h)
    · change @Continuous X X t' ((s i).induced (zpowPerm T g)) (zpowPerm T h)
      rw [continuous_induced_rng]
      have hcomp : ((zpowPerm T g : X → X) ∘ (zpowPerm T h : X → X)) =
          (zpowPerm T (g * h) : X → X) := by ext x; simp [Equiv.Perm.mul_apply]
      rw [hcomp]
      exact continuous_le_dom (iInf_le fam (some (g * h, i))) continuous_induced_dom
  refine ⟨⟨t', ht'_pol, ht'_bor, ht'_cont⟩, ht'_le, fun i ↦ ?_⟩
  have hind : (s i).induced (zpowPerm T 1) = s i := by
    rw [map_one, Equiv.Perm.coe_one, @induced_id X (s i)]
  have hle_i : t' ≤ s i := hind ▸ iInf_le fam (some (1, i))
  exact ⟨@IsClosed.mono X t' (s i) (A i) (hs_closed i) hle_i,
    @IsOpen.mono X t' (s i) (A i) (hs_open i) hle_i⟩

private noncomputable def stepBasisPolish {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X}
    (P : InvariantPolish T) :
    {P' : InvariantPolish T // P'.top ≤ P.top ∧
      ∀ U ∈ @TopologicalSpace.countableBasis X P.top
          (@PolishSpace.toSecondCountableTopology X P.top P.polish),
        @IsClosed X P'.top U ∧ @IsOpen X P'.top U} := by
  let sc := @PolishSpace.toSecondCountableTopology X P.top P.polish
  let B : Set (Set X) := @TopologicalSpace.countableBasis X P.top sc
  have hB_cnt : Countable B := (@TopologicalSpace.countable_countableBasis X P.top sc).to_subtype
  have hB_meas (u : B) : MeasurableSet u.1 := by
    let _ := P.top; let _ := sc; let _ : BorelSpace X := ⟨P.borel_eq⟩
    exact (TopologicalSpace.isOpen_of_mem_countableBasis u.2).measurableSet
  let R := @refineInvariantPolish X _ T P B hB_cnt Subtype.val hB_meas
  exact ⟨R.1, R.2.1, fun U hU ↦ R.2.2 ⟨U, hU⟩⟩

private noncomputable def basisPolishSeq {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X}
    (P₀ : InvariantPolish T) : ℕ → InvariantPolish T
  | 0 => P₀
  | k + 1 => (stepBasisPolish (basisPolishSeq P₀ k)).1

private lemma basisPolishSeq_le_zero {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X}
    (P₀ : InvariantPolish T) : ∀ k : ℕ, (basisPolishSeq P₀ k).top ≤ P₀.top
  | 0 => le_rfl
  | k + 1 => (stepBasisPolish (basisPolishSeq P₀ k)).2.1.trans (basisPolishSeq_le_zero P₀ k)

private lemma exists_zeroDim_invariantPolish {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (T : X ≃ᵐ X) {ι : Type*} [Countable ι] (A : ι → Set X) (hA : ∀ i : ι, MeasurableSet (A i)) :
    ∃ τ : TopologicalSpace X, @PolishSpace X τ ∧ ‹MeasurableSpace X› = @borel X τ ∧
      @Continuous X X τ τ T ∧ @Continuous X X τ τ T.symm ∧ (∀ i : ι, @IsClopen X τ (A i)) ∧
      (∀ W : Set X, @IsOpen X τ W → ∀ x ∈ W, ∃ C : Set X, @IsClopen X τ C ∧ x ∈ C ∧ C ⊆ W) := by
  let _ : Countable (Multiplicative ℤ) :=
    Function.Injective.countable Multiplicative.toAdd.injective
  obtain ⟨τ_init, h_pol_init, h_bor_init, h_cont_init⟩ :=
    Descriptive.exists_polishSpace_continuous_groupAction (zpowPerm T) (measurable_zpowPerm T)
  let R₀ := refineInvariantPolish ⟨τ_init, h_pol_init, h_bor_init, h_cont_init⟩ A hA
  let P₀ := R₀.1; let seq := basisPolishSeq P₀; let τ : TopologicalSpace X := ⨅ k : ℕ, (seq k).top
  have hτ_le₀ : τ ≤ P₀.top := iInf_le (fun k ↦ (seq k).top) 0
  have hτ_pol : @PolishSpace X τ := @PolishSpace.iInf X ℕ _ (fun k ↦ (seq k).top)
    ⟨0, basisPolishSeq_le_zero P₀⟩ (fun k ↦ (seq k).polish)
  have hτ_bor : ‹MeasurableSpace X› = @borel X τ :=
    P₀.borel_eq.trans (@borel_eq_borel_of_le X τ P₀.top hτ_pol P₀.polish hτ_le₀).symm
  have hτ_cont (g : Multiplicative ℤ) : @Continuous X X τ τ (zpowPerm T g) :=
    continuous_iInf_rng.mpr fun k ↦
      continuous_le_dom (iInf_le (fun j ↦ (seq j).top) k) ((seq k).cont g)
  let t_clopen : TopologicalSpace X :=
    { IsOpen V := ∀ x ∈ V, ∃ C : Set X, @IsClopen X τ C ∧ x ∈ C ∧ C ⊆ V
      isOpen_univ := fun x _ ↦ ⟨Set.univ, @isClopen_univ X τ, mem_univ x, subset_rfl⟩
      isOpen_inter := fun _ _ h₁ h₂ x ⟨hx₁, hx₂⟩ ↦
        let ⟨C₁, hC₁, hxC₁, hs₁⟩ := h₁ x hx₁; let ⟨C₂, hC₂, hxC₂, hs₂⟩ := h₂ x hx₂
        ⟨C₁ ∩ C₂, @IsClopen.inter X τ C₁ C₂ hC₁ hC₂, ⟨hxC₁, hxC₂⟩, inter_subset_inter hs₁ hs₂⟩
      isOpen_sUnion := fun _ hS x ⟨V, hVS, hxV⟩ ↦
        let ⟨C, hC, hxC, hsub⟩ := hS V hVS x hxV
        ⟨C, hC, hxC, hsub.trans (subset_sUnion_of_mem hVS)⟩ }
  have hle_seq (k : ℕ) : t_clopen ≤ (seq k).top := fun U hU x hxU ↦ by
    obtain ⟨B, hB_mem, hxB, hBU⟩ : ∃ B ∈ @TopologicalSpace.countableBasis X (seq k).top
        (@PolishSpace.toSecondCountableTopology X (seq k).top (seq k).polish), x ∈ B ∧ B ⊆ U := by
      let _ := (seq k).top
      let _ := @PolishSpace.toSecondCountableTopology X (seq k).top (seq k).polish
      exact (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hxU hU
    obtain ⟨hcl, hop⟩ := (stepBasisPolish (seq k)).2.2 B hB_mem
    have hle : τ ≤ (seq (k + 1)).top := iInf_le (fun j ↦ (seq j).top) (k + 1)
    exact ⟨B, ⟨@IsClosed.mono X τ _ B hcl hle, @IsOpen.mono X τ _ B hop hle⟩, hxB, hBU⟩
  exact ⟨τ, hτ_pol, hτ_bor, by simpa [zpowPerm] using hτ_cont (.ofAdd 1),
    by simpa [zpowPerm] using hτ_cont (.ofAdd (-1)),
    fun i ↦ ⟨@IsClosed.mono X τ P₀.top (A i) (R₀.2.2 i).1 hτ_le₀,
      @IsOpen.mono X τ P₀.top (A i) (R₀.2.2 i).2 hτ_le₀⟩,
    fun W hW ↦ le_iInf hle_seq W hW⟩

private lemma exists_clopen_small_partition {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [Nonempty X]
    (hbasis : ∀ W : Set X, IsOpen W → ∀ x ∈ W, ∃ C : Set X, IsClopen C ∧ x ∈ C ∧ C ⊆ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ → Set X, (∀ k : ℕ, IsClopen (D k)) ∧ Pairwise (Disjoint on D) ∧
      (⋃ k : ℕ, D k) = Set.univ ∧ ∀ k : ℕ, ∀ x ∈ D k, ∀ y ∈ D k, dist x y < ε := by
  classical
  let B : Set (Set X) := TopologicalSpace.countableBasis X
  have _ : Countable B := (TopologicalSpace.countable_countableBasis X).to_subtype
  let P (U : Set X) : Prop := ∃ C : Set X, IsClopen C ∧ U ⊆ C ∧ ∀ y₁ ∈ C, ∀ y₂ ∈ C, dist y₁ y₂ < ε
  let Sub := {U : Set X // U ∈ B ∧ P U}
  have _ : Countable Sub := Function.Injective.countable (f := fun u : Sub ↦ (⟨u.1, u.2.1⟩ : B))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : B → Set X) h)
  have hcov (x : X) : ∃ u : Sub, x ∈ Classical.choose u.2.2 := by
    obtain ⟨C, hC_clop, hxC, hC_ball⟩ :=
      hbasis (Metric.ball x (ε / 2)) Metric.isOpen_ball x (Metric.mem_ball_self (half_pos hε))
    obtain ⟨U, hUB, hxU, hUC⟩ :=
      (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hxC hC_clop.isOpen
    have hPU : P U := ⟨C, hC_clop, hUC, fun y₁ hy₁ y₂ hy₂ ↦ (dist_triangle_right y₁ y₂ x).trans_lt
      ((add_lt_add (Metric.mem_ball.mp (hC_ball hy₁))
        (Metric.mem_ball.mp (hC_ball hy₂))).trans_eq (add_halves ε))⟩
    exact ⟨⟨U, hUB, hPU⟩, (Classical.choose_spec hPU).2.1 hxU⟩
  have _ : Nonempty Sub := let ⟨x₀⟩ := ‹Nonempty X›; ⟨(hcov x₀).choose⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat Sub
  let raw (k : ℕ) : Set X := Classical.choose (enum k).2.2
  have hraw_cov (x : X) : ∃ k : ℕ, x ∈ raw k :=
    let ⟨u, hxu⟩ := hcov x; let ⟨k, hk⟩ := henum u; ⟨k, by dsimp only [raw]; rwa [hk]⟩
  refine ⟨fun k ↦ raw k \ ⋃ j ∈ Finset.range k, raw j,
    fun k ↦ (Classical.choose_spec (enum k).2.2).1.diff
      (isClopen_biUnion_finset fun j _ ↦ (Classical.choose_spec (enum j).2.2).1),
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_,
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨Nat.find (hraw_cov x), Nat.find_spec (hraw_cov x),
      by simp only [mem_iUnion, Finset.mem_range, not_exists]; exact fun _ ↦ Nat.find_min _⟩,
    fun k _ hx _ hy ↦ (Classical.choose_spec (enum k).2.2).2.2 _ hx.1 _ hy.1⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact hx₂.2 (mem_biUnion (Finset.mem_range.mpr hlt) hx₁.1)
  · exact hne rfl
  · exact hx₁.2 (mem_biUnion (Finset.mem_range.mpr hgt) hx₂.1)

private lemma existsUnique_mem_iInter_of_antitone_dist {X : Type*} [MetricSpace X] [CompleteSpace X]
    {C : ℕ → Set X} (hanti : Antitone C) (hclosed : ∀ n : ℕ, IsClosed (C n))
    (hne : ∀ n : ℕ, (C n).Nonempty)
    (hdist : ∀ n : ℕ, ∀ x ∈ C n, ∀ y ∈ C n, dist x y < (1 / 2 : ℝ) ^ n) :
    ∃! w : X, w ∈ ⋂ n : ℕ, C n := by
  let z : ℕ → X := fun n ↦ (hne n).some
  have hz : ∀ n : ℕ, z n ∈ C n := fun n ↦ (hne n).some_mem
  have hcauchy : CauchySeq z := Metric.cauchySeq_iff.mpr fun ε hε ↦
    let ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
    ⟨N, fun a ha b hb ↦ (hdist N (z a) (hanti ha (hz a)) (z b) (hanti hb (hz b))).trans hN⟩
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hw_mem : w ∈ ⋂ n : ℕ, C n := mem_iInter.mpr fun n ↦
    (hclosed n).mem_of_tendsto hw ((eventually_ge_atTop n).mono fun k hk ↦ hanti hk (hz k))
  refine ⟨w, hw_mem, fun w' hw' ↦ by_contra fun hne_w ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (dist_pos.mpr hne_w) one_half_lt_one
  exact lt_irrefl _ ((hdist N w' (mem_iInter.mp hw' N) w (mem_iInter.mp hw_mem N)).trans hN)

end ZeroDimPolish

/-! ### 4. Clopen Kakutani–Rokhlin Tower Refinement and Bratteli–Vershik Realization -/

section BratteliRealization

universe u

private structure TowerSys (X : Type u) [MetricSpace X] [CompleteSpace X] where
  f : X ≃ₜ X
  M : ℕ → Set X
  Bnd : ℕ → ℕ
  M_zero : M 0 = Set.univ
  M_anti : Antitone M
  M_empty : (⋂ n : ℕ, M n) = ∅
  M_clopen : ∀ n : ℕ, IsClopen (M n)
  M_fwd : ∀ (n : ℕ) (x : X), ∃ k : ℕ, 1 ≤ k ∧ k ≤ Bnd n ∧ (f : X → X)^[k] x ∈ M n
  M_bwd : ∀ (n : ℕ) (x : X), ∃ k : ℕ, 1 ≤ k ∧ k ≤ Bnd n ∧ (f.symm : X → X)^[k] x ∈ M n
  Q : ℕ → ℕ → Set X
  Q_clopen : ∀ n m : ℕ, IsClopen (Q n m)
  Q_nonempty : ∀ n m : ℕ, (Q n m).Nonempty
  Q_disjoint : ∀ n : ℕ, Pairwise (Disjoint on Q n)
  Q_iUnion : ∀ n : ℕ, (⋃ m : ℕ, Q n m) = M n
  D : ℕ → ℕ → Set X
  D_clopen : ∀ n k : ℕ, IsClopen (D n k)
  D_disjoint : ∀ n : ℕ, Pairwise (Disjoint on D n)
  D_iUnion : ∀ n : ℕ, (⋃ k : ℕ, D n k) = Set.univ
  D_dist : ∀ (n k : ℕ), ∀ x ∈ D n k, ∀ y ∈ D n k, dist x y < (1 / 2 : ℝ) ^ n

section TowerHelpers

variable {X : Type u} [MetricSpace X] [CompleteSpace X]

private def TowerSys.retSlice (S : TowerSys X) (n : ℕ) : ℕ → Set X
  | 0 => ∅
  | h + 1 => S.M n ∩ (S.f : X → X)^[h + 1] ⁻¹' S.M n ∩
      ⋂ j ∈ Finset.Ico 1 (h + 1), ((S.f : X → X)^[j] ⁻¹' S.M n)ᶜ

private lemma TowerSys.retSlice_clopen (S : TowerSys X) (n : ℕ) :
    ∀ h : ℕ, IsClopen (S.retSlice n h)
  | 0 => isClopen_empty
  | h + 1 => ((S.M_clopen n).inter ((S.M_clopen n).preimage (S.f.continuous.iterate (h + 1)))).inter
      (isClopen_biInter_finset fun j _ ↦ ((S.M_clopen n).preimage (S.f.continuous.iterate j)).compl)

private lemma TowerSys.retSlice_subset_M (S : TowerSys X) (n : ℕ) :
    ∀ h : ℕ, S.retSlice n h ⊆ S.M n
  | 0 => empty_subset _
  | _ + 1 => fun _ hx ↦ hx.1.1

private lemma TowerSys.retSlice_return (S : TowerSys X) :
    ∀ {n h : ℕ} {x : X}, x ∈ S.retSlice n h → (S.f : X → X)^[h] x ∈ S.M n
  | _, 0, _, hx => hx.elim
  | _, _ + 1, _, hx => hx.1.2

private lemma TowerSys.retSlice_notMem_lt (S : TowerSys X) :
    ∀ {n h j : ℕ} {x : X}, x ∈ S.retSlice n h → 1 ≤ j → j < h → (S.f : X → X)^[j] x ∉ S.M n
  | _, 0, _, _, hx, _, _ => hx.elim
  | _, _ + 1, j, _, hx, hj1, hj => mem_iInter₂.mp hx.2 j (Finset.mem_Ico.mpr ⟨hj1, hj⟩)

private lemma TowerSys.retSlice_disjoint (S : TowerSys X) (n : ℕ) :
    Pairwise (Disjoint on S.retSlice n) := fun h₁ h₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
  have hlt_abs {a b : ℕ} (hlt : a < b) (ha : x ∈ S.retSlice n a) (hb : x ∈ S.retSlice n b) :
      False := by
    rcases a with _ | a
    · exact ha
    · exact S.retSlice_notMem_lt hb (by omega) hlt (S.retSlice_return ha)
  rcases lt_trichotomy h₁ h₂ with hlt | rfl | hgt
  · exact hlt_abs hlt hx₁ hx₂
  · exact hne rfl
  · exact hlt_abs hgt hx₂ hx₁

private lemma TowerSys.exists_mem_retSlice (S : TowerSys X) (n : ℕ) {x : X} (hx : x ∈ S.M n) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ S.Bnd n ∧ x ∈ S.retSlice n h := by
  have hfwd (z : X) : ∃ k : ℕ, 1 ≤ k ∧ (S.f : X → X)^[k] z ∈ S.M n :=
    let ⟨k, hk1, _, hk⟩ := S.M_fwd n z; ⟨k, hk1, hk⟩
  let r := firstReturnTime (S.f : X → X) (S.M n) hfwd x
  obtain ⟨hr1, hr_mem⟩ := firstReturnTime_spec hfwd x
  obtain ⟨k₀, hk₀1, hk₀B, hk₀mem⟩ := S.M_fwd n x
  have hrB : r ≤ S.Bnd n := (firstReturnTime_le_of_mem hfwd hk₀1 hk₀mem).trans hk₀B
  cases hr_eq : r with
  | zero => omega
  | succ m =>
    exact ⟨m + 1, by omega, hr_eq ▸ hrB, ⟨hx, hr_eq ▸ hr_mem⟩, mem_biInter fun j hj ↦
      firstReturnTime_min hfwd (Finset.mem_Ico.mp hj).1
        (by have := (Finset.mem_Ico.mp hj).2; omega)⟩

private lemma TowerSys.retSlice_zero_eq_one (S : TowerSys X) :
    ∀ {h : ℕ} {x : X}, x ∈ S.retSlice 0 h → h = 1
  | 0, _, hx => hx.elim
  | _ + 1, _, hx => by_contra fun _ ↦
      S.retSlice_notMem_lt hx le_rfl (by omega) (S.M_zero ▸ mem_univ _)

private abbrev CandIdx (α : Type) (B : ℕ) : Type :=
  ℕ × Σ h : Fin (B + 1), (Fin h.1 → ℕ) × (Fin h.1 → α)

private def TowerSys.candAtom (S : TowerSys X) (n : ℕ) {α : Type} (prev : α → Set X)
    (c : CandIdx α (S.Bnd n)) : Set X :=
  S.Q n c.1 ∩ S.retSlice n c.2.1.1 ∩
    (⋂ j : Fin c.2.1.1, (S.f : X → X)^[j.1] ⁻¹' S.D n (c.2.2.1 j)) ∩
    (⋂ j : Fin c.2.1.1, (S.f : X → X)^[j.1] ⁻¹' prev (c.2.2.2 j))

private structure BaseLevel (S : TowerSys X) (n : ℕ) : Type (max 1 u) where
  V : Type
  countable_V : Countable V
  infinite_V : Infinite V
  rkHeight : V → ℕ
  base : V → Set X
  rkHeight_pos : ∀ v : V, 1 ≤ rkHeight v
  isClopen_base : ∀ v : V, IsClopen (base v)
  nonempty_base : ∀ v : V, (base v).Nonempty
  base_subset_retSlice : ∀ v : V, base v ⊆ S.retSlice n (rkHeight v)
  pairwiseDisjoint_base : Pairwise (Disjoint on base)
  iUnion_base : (⋃ v : V, base v) = S.M n
  dist_level_lt : ∀ (v : V) (j : ℕ), j < rkHeight v →
    ∀ x ∈ base v, ∀ y ∈ base v, dist ((S.f : X → X)^[j] x) ((S.f : X → X)^[j] y) < (1 / 2 : ℝ) ^ n

private structure StepLevel (S : TowerSys X) (n : ℕ) {α : Type} (prev : α → Set X) extends
    BaseLevel S n where
  visit : ∀ v : V, Fin (rkHeight v) → α
  mem_prev_visit : ∀ (v : V) (j : Fin (rkHeight v)) {x : X},
    x ∈ base v → (S.f : X → X)^[j.1] x ∈ prev (visit v j)

private noncomputable def buildStepLevel (S : TowerSys X) (n : ℕ) {α : Type} [Countable α]
    (prev : α → Set X) (hprev_clop : ∀ a : α, IsClopen (prev a))
    (hprev_disj : Pairwise (Disjoint on prev)) (hprev_cov : (⋃ a : α, prev a) = Set.univ) :
    StepLevel S n prev := by
  let V : Type := {c : CandIdx α (S.Bnd n) // (S.candAtom n prev c).Nonempty}
  have hcov_M : ∀ m : ℕ, ∀ x ∈ S.Q n m, ∃ c : CandIdx α (S.Bnd n),
      c.1 = m ∧ x ∈ S.candAtom n prev c := fun m x hxQ ↦ by
    obtain ⟨h₀, _, hh₀B, hxR⟩ := S.exists_mem_retSlice n (S.Q_iUnion n ▸ mem_iUnion.mpr ⟨m, hxQ⟩)
    choose κ hκ using fun j : Fin h₀ ↦
      mem_iUnion.mp (S.D_iUnion n ▸ mem_univ ((S.f : X → X)^[j.1] x))
    choose σ hσ using fun j : Fin h₀ ↦
      mem_iUnion.mp (hprev_cov ▸ mem_univ ((S.f : X → X)^[j.1] x))
    exact ⟨⟨m, ⟨⟨h₀, by omega⟩, κ, σ⟩⟩, rfl, ⟨⟨⟨hxQ, hxR⟩, mem_iInter.mpr hκ⟩, mem_iInter.mpr hσ⟩⟩
  have hsurj : Function.Surjective (fun v : V ↦ v.1.1) := fun m ↦
    let ⟨x, hxQ⟩ := S.Q_nonempty n m; let ⟨c, hcm, hxc⟩ := hcov_M m x hxQ; ⟨⟨c, ⟨x, hxc⟩⟩, hcm⟩
  refine
    { V, countable_V := inferInstance, infinite_V := Infinite.of_surjective _ hsurj
      rkHeight := fun v ↦ v.1.2.1.1, base := fun v ↦ S.candAtom n prev v.1
      visit := fun v ↦ v.1.2.2.2, nonempty_base := fun v ↦ v.2
      base_subset_retSlice := fun _ _ hx ↦ hx.1.1.2
      rkHeight_pos := fun v ↦ by
        obtain ⟨x, hx⟩ := v.2; have hxR : x ∈ S.retSlice n v.1.2.1.1 := hx.1.1.2
        cases hh : v.1.2.1.1 with | zero => rw [hh] at hxR; exact hxR.elim | succ _ => omega
      isClopen_base := fun v ↦
        (((S.Q_clopen n v.1.1).inter (S.retSlice_clopen n v.1.2.1.1)).inter
          (isClopen_iInter_of_finite fun j ↦
            (S.D_clopen n (v.1.2.2.1 j)).preimage (S.f.continuous.iterate j.1))).inter
          (isClopen_iInter_of_finite fun j ↦
            (hprev_clop (v.1.2.2.2 j)).preimage (S.f.continuous.iterate j.1))
      pairwiseDisjoint_base := fun v₁ v₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| by
        ext1
        rcases v₁ with ⟨⟨m₁, ⟨h₁, κ₁, σ₁⟩⟩, _⟩; rcases v₂ with ⟨⟨m₂, ⟨h₂, κ₂, σ₂⟩⟩, _⟩
        obtain rfl : m₁ = m₂ := by_contra fun h ↦
          Set.disjoint_left.mp (S.Q_disjoint n h) hx₁.1.1.1 hx₂.1.1.1
        obtain rfl : h₁ = h₂ := Fin.ext <| by_contra fun h ↦
          Set.disjoint_left.mp (S.retSlice_disjoint n h) hx₁.1.1.2 hx₂.1.1.2
        obtain rfl : κ₁ = κ₂ := funext fun j ↦ by_contra fun h ↦
          Set.disjoint_left.mp (S.D_disjoint n h) (mem_iInter.mp hx₁.1.2 j)
            (mem_iInter.mp hx₂.1.2 j)
        obtain rfl : σ₁ = σ₂ := funext fun j ↦ by_contra fun h ↦
          Set.disjoint_left.mp (hprev_disj h) (mem_iInter.mp hx₁.2 j) (mem_iInter.mp hx₂.2 j)
        rfl
      iUnion_base := by
        ext x; simp only [mem_iUnion]
        refine ⟨fun ⟨v, hxv⟩ ↦ S.retSlice_subset_M n _ hxv.1.1.2, fun hxM ↦ ?_⟩
        obtain ⟨m, hxm⟩ := mem_iUnion.mp (S.Q_iUnion n ▸ hxM)
        obtain ⟨c, _, hxc⟩ := hcov_M m x hxm
        exact ⟨⟨c, ⟨x, hxc⟩⟩, hxc⟩
      dist_level_lt := fun v j hj x hx y hy ↦ S.D_dist n (v.1.2.2.1 ⟨j, hj⟩)
        _ (mem_iInter.mp hx.1.2 ⟨j, hj⟩) _ (mem_iInter.mp hy.1.2 ⟨j, hj⟩)
      mem_prev_visit := fun v j _ hx ↦ mem_iInter.mp hx.2 j }

private def optPartition (S : TowerSys X) {n : ℕ} (L : BaseLevel S n) : Option L.V → Set X
  | none => (S.M n)ᶜ
  | some v => L.base v

private lemma isClopen_optPartition (S : TowerSys X) {n : ℕ} (L : BaseLevel S n) :
    ∀ o : Option L.V, IsClopen (optPartition S L o)
  | none => (S.M_clopen n).compl
  | some v => L.isClopen_base v

private lemma disjoint_optPartition (S : TowerSys X) {n : ℕ} (L : BaseLevel S n) :
    Pairwise (Disjoint on optPartition S L) := by
  rintro (_ | v₁) (_ | v₂) hne
  · exact (hne rfl).elim
  · exact Set.disjoint_left.mpr fun _ hxc hxv ↦ hxc (L.iUnion_base ▸ mem_iUnion.mpr ⟨v₂, hxv⟩)
  · exact Set.disjoint_left.mpr fun _ hxv hxc ↦ hxc (L.iUnion_base ▸ mem_iUnion.mpr ⟨v₁, hxv⟩)
  · exact L.pairwiseDisjoint_base fun hv ↦ hne (congrArg some hv)

private lemma iUnion_optPartition (S : TowerSys X) {n : ℕ} (L : BaseLevel S n) :
    (⋃ o : Option L.V, optPartition S L o) = Set.univ := by
  classical exact eq_univ_of_forall fun x ↦ if hx : x ∈ S.M n then
    let ⟨v, hxv⟩ := mem_iUnion.mp (L.iUnion_base ▸ hx); mem_iUnion.mpr ⟨some v, hxv⟩
  else mem_iUnion.mpr ⟨none, hx⟩

private noncomputable def levelPair (S : TowerSys X) :
    ∀ n : ℕ, Σ L : BaseLevel S n, StepLevel S (n + 1) (optPartition S L)
  | 0 =>
    let L₀ := (buildStepLevel S 0 (fun _ : Unit ↦ Set.univ) (fun _ ↦ isClopen_univ)
      (fun u₁ u₂ h ↦ (h (Subsingleton.elim u₁ u₂)).elim) (by ext; simp)).toBaseLevel
    let _ := L₀.countable_V; ⟨L₀, buildStepLevel S 1 (optPartition S L₀)
      (isClopen_optPartition S L₀) (disjoint_optPartition S L₀) (iUnion_optPartition S L₀)⟩
  | n + 1 =>
    let L₁ := (levelPair S n).2.toBaseLevel; let _ := L₁.countable_V
    ⟨L₁, buildStepLevel S (n + 2) (optPartition S L₁) (isClopen_optPartition S L₁)
      (disjoint_optPartition S L₁) (iUnion_optPartition S L₁)⟩

private noncomputable def baseLevel (S : TowerSys X) : ∀ n : ℕ, BaseLevel S n
  | 0 => (levelPair S 0).1
  | n + 1 => (levelPair S n).2.toBaseLevel

private noncomputable def visitSchedule (S : TowerSys X) :
    ∀ (n : ℕ) (w : (baseLevel S (n + 1)).V),
      Fin ((baseLevel S (n + 1)).rkHeight w) → Option (baseLevel S n).V
  | 0, w, j => (levelPair S 0).2.visit w j
  | n + 1, w, j => (levelPair S (n + 1)).2.visit w j

private lemma mem_optPartition_visitSchedule (S : TowerSys X) :
    ∀ (n : ℕ) (w : (baseLevel S (n + 1)).V) (j : Fin ((baseLevel S (n + 1)).rkHeight w))
      {x : X}, x ∈ (baseLevel S (n + 1)).base w →
      (S.f : X → X)^[j.1] x ∈ optPartition S (baseLevel S n) (visitSchedule S n w j)
  | 0, w, j, _, hx => (levelPair S 0).2.mem_prev_visit w j hx
  | n + 1, w, j, _, hx => (levelPair S (n + 1)).2.mem_prev_visit w j hx

private lemma rkHeight_zero_eq_one (S : TowerSys X) (v : (baseLevel S 0).V) :
    (baseLevel S 0).rkHeight v = 1 :=
  let ⟨_, hx⟩ := (baseLevel S 0).nonempty_base v
  S.retSlice_zero_eq_one ((baseLevel S 0).base_subset_retSlice v hx)

private lemma tower_unique (S : TowerSys X) {n : ℕ} {v₁ v₂ : (baseLevel S n).V} {i₁ i₂ : ℕ}
    (hi₁ : i₁ < (baseLevel S n).rkHeight v₁) (hi₂ : i₂ < (baseLevel S n).rkHeight v₂)
    {z₁ z₂ : X} (hz₁ : z₁ ∈ (baseLevel S n).base v₁) (hz₂ : z₂ ∈ (baseLevel S n).base v₂)
    (heq : (S.f : X → X)^[i₁] z₁ = (S.f : X → X)^[i₂] z₂) :
    v₁ = v₂ ∧ i₁ = i₂ ∧ z₁ = z₂ := by
  have hlt_abs {u₁ u₂ : (baseLevel S n).V} {a b : ℕ} (hlt : a < b)
      (hb : b < (baseLevel S n).rkHeight u₂) {w₁ w₂ : X} (hw₁ : w₁ ∈ (baseLevel S n).base u₁)
      (hw₂ : w₂ ∈ (baseLevel S n).base u₂) (h : (S.f : X → X)^[a] w₁ = (S.f : X → X)^[b] w₂) :
      False := by
    have hw₁_eq : w₁ = (S.f : X → X)^[b - a] w₂ := by
      rw [← leftInverse_iterate S.f.symm_apply_apply a w₁, h,
        leftInverse_iterate_of_le S.f.symm_apply_apply (Nat.le_of_lt hlt)]
    exact S.retSlice_notMem_lt ((baseLevel S n).base_subset_retSlice u₂ hw₂) (by omega) (by omega)
      (hw₁_eq ▸ S.retSlice_subset_M n _ ((baseLevel S n).base_subset_retSlice u₁ hw₁))
  obtain rfl : i₁ = i₂ := le_antisymm (not_lt.mp fun h ↦ hlt_abs h hi₁ hz₂ hz₁ heq.symm)
    (not_lt.mp fun h ↦ hlt_abs h hi₂ hz₁ hz₂ heq)
  obtain rfl : z₁ = z₂ := by
    rw [← leftInverse_iterate S.f.symm_apply_apply i₁ z₁, heq,
      leftInverse_iterate S.f.symm_apply_apply]
  exact ⟨by_contra fun hv ↦ Set.disjoint_left.mp ((baseLevel S n).pairwiseDisjoint_base hv) hz₁ hz₂,
    rfl, rfl⟩

private lemma exists_tower (S : TowerSys X) (n : ℕ) (x : X) :
    ∃ (v : (baseLevel S n).V) (i : Fin ((baseLevel S n).rkHeight v)) (z : X),
      z ∈ (baseLevel S n).base v ∧ (S.f : X → X)^[i.1] z = x := by
  by_cases hx : x ∈ S.M n
  · obtain ⟨v, hxv⟩ := mem_iUnion.mp ((baseLevel S n).iUnion_base ▸ hx)
    exact ⟨v, ⟨0, (baseLevel S n).rkHeight_pos v⟩, x, hxv, rfl⟩
  · have hbwd (u : X) : ∃ k : ℕ, 1 ≤ k ∧ (S.f.symm : X → X)^[k] u ∈ S.M n :=
      let ⟨k, hk1, _, hk⟩ := S.M_bwd n u; ⟨k, hk1, hk⟩
    let k := firstReturnTime (S.f.symm : X → X) (S.M n) hbwd x
    obtain ⟨hk1, hzM⟩ := firstReturnTime_spec hbwd x
    let z := (S.f.symm : X → X)^[k] x
    obtain ⟨v, hzv⟩ := mem_iUnion.mp (Eq.mp (congrArg (z ∈ ·) (baseLevel S n).iUnion_base.symm) hzM)
    have hlt : k < (baseLevel S n).rkHeight v := by_contra fun hge ↦ by
      have hle : (baseLevel S n).rkHeight v ≤ k := by omega
      have hv_pos := (baseLevel S n).rkHeight_pos v
      have hret := S.retSlice_return ((baseLevel S n).base_subset_retSlice v hzv)
      rw [leftInverse_iterate_of_le S.f.apply_symm_apply hle] at hret
      rcases eq_or_lt_of_le hle with heq | _
      · rw [heq, Nat.sub_self] at hret; exact hx hret
      · exact firstReturnTime_min hbwd (j := k - (baseLevel S n).rkHeight v)
          (by omega) (by omega) hret
    exact ⟨v, ⟨k, hlt⟩, z, hzv, leftInverse_iterate S.f.apply_symm_apply k x⟩

private lemma visitSchedule_zero_isSome (S : TowerSys X) (n : ℕ) (w : (baseLevel S (n + 1)).V) :
    ∃ v₀ : (baseLevel S n).V,
      visitSchedule S n w ⟨0, (baseLevel S (n + 1)).rkHeight_pos w⟩ = some v₀ := by
  obtain ⟨x, hxw⟩ := (baseLevel S (n + 1)).nonempty_base w
  have hxM : x ∈ S.M n := S.M_anti (Nat.le_succ n)
    (S.retSlice_subset_M (n + 1) _ ((baseLevel S (n + 1)).base_subset_retSlice w hxw))
  have hmem := mem_optPartition_visitSchedule S n w ⟨0, (baseLevel S (n + 1)).rkHeight_pos w⟩ hxw
  cases hv : visitSchedule S n w ⟨0, (baseLevel S (n + 1)).rkHeight_pos w⟩ with
  | none => rw [hv] at hmem; exact (hmem hxM).elim
  | some v₀ => exact ⟨v₀, rfl⟩

private lemma visitSchedule_step (S : TowerSys X) {n : ℕ} {w : (baseLevel S (n + 1)).V}
    {j : Fin ((baseLevel S (n + 1)).rkHeight w)} {v : (baseLevel S n).V}
    (hjv : visitSchedule S n w j = some v) :
    j.1 + (baseLevel S n).rkHeight v ≤ (baseLevel S (n + 1)).rkHeight w ∧
      (∀ k : Fin ((baseLevel S (n + 1)).rkHeight w),
        j.1 < k.1 → k.1 < j.1 + (baseLevel S n).rkHeight v → visitSchedule S n w k = none) ∧
      (∀ hlt : j.1 + (baseLevel S n).rkHeight v < (baseLevel S (n + 1)).rkHeight w,
        ∃ v' : (baseLevel S n).V,
          visitSchedule S n w ⟨j.1 + (baseLevel S n).rkHeight v, hlt⟩ = some v') := by
  obtain ⟨x, hxw⟩ := (baseLevel S (n + 1)).nonempty_base w
  have hy_base : (S.f : X → X)^[j.1] x ∈ (baseLevel S n).base v := by
    simpa [hjv, optPartition] using mem_optPartition_visitSchedule S n w j hxw
  have hyR := (baseLevel S n).base_subset_retSlice v hy_base
  have hxR := (baseLevel S (n + 1)).base_subset_retSlice w hxw
  refine ⟨by_contra fun hgt ↦ ?_, fun k hk1 hk2 ↦ ?_, fun hlt ↦ ?_⟩
  · have hnot := S.retSlice_notMem_lt hyR (j := (baseLevel S (n + 1)).rkHeight w - j.1)
      (by omega) (by omega)
    rw [← Function.iterate_add_apply, show (baseLevel S (n + 1)).rkHeight w - j.1 + j.1 =
      (baseLevel S (n + 1)).rkHeight w by omega] at hnot
    exact hnot (S.M_anti (Nat.le_succ n) (S.retSlice_return hxR))
  · have hnot := S.retSlice_notMem_lt hyR (j := k.1 - j.1) (by omega) (by omega)
    rw [← Function.iterate_add_apply, show k.1 - j.1 + j.1 = k.1 by omega] at hnot
    have hk_opt := mem_optPartition_visitSchedule S n w k hxw
    cases hvk : visitSchedule S n w k with
    | none => rfl
    | some v' =>
      rw [hvk] at hk_opt
      exact (hnot (S.retSlice_subset_M n _ ((baseLevel S n).base_subset_retSlice v' hk_opt))).elim
  · have hret : (S.f : X → X)^[(baseLevel S n).rkHeight v] ((S.f : X → X)^[j.1] x) ∈ S.M n :=
      S.retSlice_return hyR
    rw [← Function.iterate_add_apply, Nat.add_comm] at hret
    have hk_opt := mem_optPartition_visitSchedule S n w ⟨j.1 + (baseLevel S n).rkHeight v, hlt⟩ hxw
    cases hvk : visitSchedule S n w ⟨j.1 + (baseLevel S n).rkHeight v, hlt⟩ with
    | none => rw [hvk] at hk_opt; exact (hk_opt hret).elim
    | some v' => exact ⟨v', rfl⟩

private structure LevelEdge (S : TowerSys X) (n : ℕ) : Type where
  target : (baseLevel S (n + 1)).V
  offset : Fin ((baseLevel S (n + 1)).rkHeight target)
  src : (baseLevel S n).V
  visit_eq : visitSchedule S n target offset = some src

private lemma levelEdge_ext {S : TowerSys X} {n : ℕ} {e₁ e₂ : LevelEdge S n}
    (ht : e₁.target = e₂.target) (ho : e₁.offset.1 = e₂.offset.1) : e₁ = e₂ := by
  rcases e₁ with ⟨w₁, o₁, v₁, hv₁⟩; rcases e₂ with ⟨w₂, o₂, v₂, hv₂⟩
  dsimp only at ht ho; subst ht
  obtain rfl : o₁ = o₂ := Fin.ext ho
  obtain rfl : v₁ = v₂ := Option.some.inj (hv₁.symm.trans hv₂)
  rfl

private lemma LevelEdge.visitSchedule_of_target_eq {S : TowerSys X} {n : ℕ}
    (e : LevelEdge S n) {w : (baseLevel S (n + 1)).V} (hw : e.target = w) :
    visitSchedule S n w
      ⟨e.offset.1, lt_of_lt_of_eq e.offset.isLt (congrArg _ hw)⟩ = some e.src := by
  rcases e with ⟨wt, off, v, hv⟩; dsimp only at hw ⊢; subst hw; exact hv

private noncomputable def towerBratteli (S : TowerSys X) : OrderedGeneralizedBratteli.{0, 0} where
  Vertex n := (baseLevel S n).V
  Edge n := LevelEdge S n
  source _ e := e.src
  range _ e := e.target
  countable_vertex n := (baseLevel S n).countable_V
  infinite_vertex n := (baseLevel S n).infinite_V
  countable_edge n := by
    let _ : Countable (baseLevel S (n + 1)).V := (baseLevel S (n + 1)).countable_V
    exact Function.Injective.countable (f := fun e : LevelEdge S n ↦ (e.target, e.offset.1))
      fun _ _ h ↦ levelEdge_ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  nonempty_outgoing n v := by
    obtain ⟨x, hxv⟩ := (baseLevel S n).nonempty_base v
    obtain ⟨w, j, z, hzw, hfz⟩ := exists_tower S (n + 1) x
    have hopt := hfz ▸ mem_optPartition_visitSchedule S n w j hzw
    exact ⟨⟨w, j, v, by_contra fun hne ↦
      Set.disjoint_left.mp (disjoint_optPartition S (baseLevel S n) hne) hopt hxv⟩, rfl⟩
  nonempty_incoming n w :=
    let ⟨v₀, hv₀⟩ := visitSchedule_zero_isSome S n w
    ⟨⟨w, ⟨0, (baseLevel S (n + 1)).rkHeight_pos w⟩, v₀, hv₀⟩, rfl⟩
  finite_incoming n w := Set.finite_coe_iff.mp <| Finite.of_injective
    (fun e : {e : LevelEdge S n | e.target = w} ↦
      (⟨e.1.offset.1, lt_of_lt_of_eq e.1.offset.isLt (congrArg _ e.2)⟩ :
        Fin ((baseLevel S (n + 1)).rkHeight w)))
    fun e₁ e₂ h ↦ Subtype.ext (levelEdge_ext (e₁.2.trans e₂.2.symm) (congrArg Fin.val h))
  edgeOrder n w := LinearOrder.lift' (fun e : {e : LevelEdge S n // e.target = w} ↦ e.1.offset.1)
    fun e₁ e₂ h ↦ Subtype.ext (levelEdge_ext (e₁.2.trans e₂.2.symm) h)

private lemma towerBratteli_isMinEdge_iff (S : TowerSys X) {n : ℕ}
    {e : (towerBratteli S).Edge n} : (towerBratteli S).IsMinEdge n e ↔ e.offset.1 = 0 :=
  ⟨fun hmin ↦ by_contra fun hne0 ↦
    let ⟨v₀, hv₀⟩ := visitSchedule_zero_isSome S n e.target
    hmin ⟨e.target, ⟨0, (baseLevel S (n + 1)).rkHeight_pos e.target⟩, v₀, hv₀⟩ rfl
      ⟨rfl, Nat.pos_of_ne_zero hne0⟩,
    fun h0 e' _ ⟨_, hlt⟩ ↦ by change e'.offset.1 < e.offset.1 at hlt; omega⟩

private lemma towerBratteli_isMaxEdge_iff (S : TowerSys X) {n : ℕ}
    {e : (towerBratteli S).Edge n} :
    (towerBratteli S).IsMaxEdge n e ↔
      e.offset.1 + (baseLevel S n).rkHeight e.src = (baseLevel S (n + 1)).rkHeight e.target := by
  obtain ⟨hle, hnone, hsome⟩ := visitSchedule_step S e.visit_eq
  refine ⟨fun hmax ↦ (eq_or_lt_of_le hle).resolve_right fun hlt ↦ ?_,
    fun heq e' he' ⟨_, hlt'⟩ ↦ ?_⟩
  · obtain ⟨v', hv'⟩ := hsome hlt
    have := (baseLevel S n).rkHeight_pos e.src
    exact hmax ⟨e.target, ⟨e.offset.1 + (baseLevel S n).rkHeight e.src, hlt⟩, v', hv'⟩ rfl
      ⟨rfl, show e.offset.1 < e.offset.1 + (baseLevel S n).rkHeight e.src by omega⟩
  · change e.offset.1 < e'.offset.1 at hlt'
    have he'_t : e'.target = e.target := he'
    have hk_lt : e'.offset.1 < e.offset.1 + (baseLevel S n).rkHeight e.src := by
      rw [heq, ← he'_t]; exact e'.offset.isLt
    have he'_cast := e'.visitSchedule_of_target_eq he'_t
    rw [hnone ⟨e'.offset.1, lt_of_lt_of_eq e'.offset.isLt (congrArg _ he'_t)⟩
      (by dsimp only; exact hlt') (by dsimp only; exact hk_lt)] at he'_cast
    cases he'_cast

private lemma towerBratteli_offset_edgeSucc (S : TowerSys X) {n : ℕ}
    {e : (towerBratteli S).Edge n} (hmax : ¬ (towerBratteli S).IsMaxEdge n e) :
    ((towerBratteli S).edgeSucc n e).offset.1 = e.offset.1 + (baseLevel S n).rkHeight e.src := by
  obtain ⟨hle, hnone, hsome⟩ := visitSchedule_step S e.visit_eq
  have hlt_h := lt_of_le_of_ne hle (mt (towerBratteli_isMaxEdge_iff S).mpr hmax)
  obtain ⟨v', hv'⟩ := hsome hlt_h
  obtain ⟨⟨_, hlt1⟩, hmin⟩ := (towerBratteli S).edgeSucc_spec (e := e)
    (e' := ⟨e.target, ⟨e.offset.1 + (baseLevel S n).rkHeight e.src, hlt_h⟩, v', hv'⟩) rfl
    ⟨rfl, show e.offset.1 < e.offset.1 + (baseLevel S n).rkHeight e.src by
      have := (baseLevel S n).rkHeight_pos e.src; omega⟩
  change e.offset.1 < ((towerBratteli S).edgeSucc n e).offset.1 at hlt1
  have hr : ((towerBratteli S).edgeSucc n e).target = e.target :=
    (towerBratteli S).range_edgeSucc n e
  refine le_antisymm (by_contra fun hgt ↦ hmin ⟨hr.symm, Nat.lt_of_not_ge hgt⟩)
    (by_contra fun _ ↦ ?_)
  have hes_cast := ((towerBratteli S).edgeSucc n e).visitSchedule_of_target_eq hr
  rw [hnone ⟨((towerBratteli S).edgeSucc n e).offset.1,
    lt_of_lt_of_eq ((towerBratteli S).edgeSucc n e).offset.isLt (congrArg _ hr)⟩
    (by dsimp only; exact hlt1) (by dsimp only; omega)] at hes_cast
  cases hes_cast

private def pathOffset (S : TowerSys X) (y : PathSpace (towerBratteli S).diagram) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pathOffset S y n + (y n).offset.1

private lemma pathOffset_lt (S : TowerSys X) (y : PathSpace (towerBratteli S).diagram) :
    ∀ n : ℕ, pathOffset S y n < (baseLevel S n).rkHeight (y.vertex n)
  | 0 => (baseLevel S 0).rkHeight_pos _
  | n + 1 => by
    have ih := pathOffset_lt S y n; have hle := (visitSchedule_step S (y n).visit_eq).1
    have hv : (baseLevel S n).rkHeight (y n).src = (baseLevel S n).rkHeight (y.vertex n) := rfl
    have hw : (baseLevel S (n + 1)).rkHeight (y.vertex (n + 1)) =
      (baseLevel S (n + 1)).rkHeight (y n).target :=
      congrArg (baseLevel S (n + 1)).rkHeight (y.vertex_succ n)
    dsimp only [pathOffset]; omega

private noncomputable def pathCell (S : TowerSys X)
    (y : PathSpace (towerBratteli S).diagram) (n : ℕ) : Set X :=
  (S.f.symm : X → X)^[pathOffset S y n] ⁻¹' (baseLevel S n).base (y.vertex n)

private lemma pathCell_antitone (S : TowerSys X) (y : PathSpace (towerBratteli S).diagram) :
    Antitone (pathCell S y) := antitone_nat_of_succ_le fun n z hz ↦ by
  change (S.f.symm : X → X)^[pathOffset S y n + (y n).offset.1] z ∈
    (baseLevel S (n + 1)).base (y.vertex (n + 1)) at hz
  rw [y.vertex_succ n] at hz
  have hopt := (y n).visit_eq ▸ mem_optPartition_visitSchedule S n (y n).target (y n).offset hz
  have heq : (S.f : X → X)^[(y n).offset.1]
      ((S.f.symm : X → X)^[pathOffset S y n + (y n).offset.1] z) =
      (S.f.symm : X → X)^[pathOffset S y n] z := by
    rw [leftInverse_iterate_of_le S.f.apply_symm_apply (by omega)]; congr 1; omega
  rwa [heq] at hopt

private lemma existsUnique_mem_pathCell (S : TowerSys X)
    (y : PathSpace (towerBratteli S).diagram) : ∃! w : X, w ∈ ⋂ n : ℕ, pathCell S y n := by
  refine existsUnique_mem_iInter_of_antitone_dist (pathCell_antitone S y)
    (fun n ↦ ((baseLevel S n).isClopen_base _).isClosed.preimage (S.f.symm.continuous.iterate _))
    (fun n ↦ ?_) (fun n x hx z hz ↦ ?_)
  · obtain ⟨x, hx⟩ := (baseLevel S n).nonempty_base (y.vertex n)
    refine ⟨(S.f : X → X)^[pathOffset S y n] x, ?_⟩
    change (S.f.symm : X → X)^[pathOffset S y n] ((S.f : X → X)^[pathOffset S y n] x) ∈
      (baseLevel S n).base (y.vertex n)
    rwa [leftInverse_iterate S.f.symm_apply_apply]
  · have hx_b : (S.f.symm : X → X)^[pathOffset S y n] x ∈ (baseLevel S n).base (y.vertex n) := hx
    have hz_b : (S.f.symm : X → X)^[pathOffset S y n] z ∈ (baseLevel S n).base (y.vertex n) := hz
    rw [← leftInverse_iterate S.f.apply_symm_apply (pathOffset S y n) x,
      ← leftInverse_iterate S.f.apply_symm_apply (pathOffset S y n) z]
    exact (baseLevel S n).dist_level_lt (y.vertex n) _ (pathOffset_lt S y n) _ hx_b _ hz_b

private noncomputable def decodePath (S : TowerSys X)
    (y : PathSpace (towerBratteli S).diagram) : X := (existsUnique_mem_pathCell S y).choose

private lemma decodePath_mem (S : TowerSys X) (y : PathSpace (towerBratteli S).diagram) (n : ℕ) :
    decodePath S y ∈ pathCell S y n := mem_iInter.mp (existsUnique_mem_pathCell S y).choose_spec.1 n

private lemma decodePath_eq_of_mem (S : TowerSys X) (y : PathSpace (towerBratteli S).diagram)
    {w : X} (hw : ∀ n : ℕ, w ∈ pathCell S y n) : w = decodePath S y :=
  (existsUnique_mem_pathCell S y).choose_spec.2 w (mem_iInter.mpr hw)

private lemma pathOffset_eq_zero_of_isMin (S : TowerSys X)
    {y : PathSpace (towerBratteli S).diagram} :
    ∀ {m : ℕ}, (∀ k < m, (towerBratteli S).IsMinEdge k (y k)) → pathOffset S y m = 0
  | 0, _ => rfl
  | m + 1, hmin => by
    dsimp only [pathOffset]
    rw [pathOffset_eq_zero_of_isMin S fun k hk ↦ hmin k (Nat.lt_succ_of_lt hk),
      (towerBratteli_isMinEdge_iff S).mp (hmin m (Nat.lt_succ_self m))]

private lemma pathOffset_add_one_of_isMax (S : TowerSys X)
    {y : PathSpace (towerBratteli S).diagram} :
    ∀ {m : ℕ}, (∀ k < m, (towerBratteli S).IsMaxEdge k (y k)) →
      pathOffset S y m + 1 = (baseLevel S m).rkHeight (y.vertex m)
  | 0, _ => (rkHeight_zero_eq_one S (y.vertex 0)).symm
  | m + 1, hmax => by
    have ih := pathOffset_add_one_of_isMax S fun k hk ↦ hmax k (Nat.lt_succ_of_lt hk)
    have hm := (towerBratteli_isMaxEdge_iff S).mp (hmax m (Nat.lt_succ_self m))
    have hv : (baseLevel S m).rkHeight (y m).src = (baseLevel S m).rkHeight (y.vertex m) := rfl
    have hw : (baseLevel S (m + 1)).rkHeight (y.vertex (m + 1)) =
      (baseLevel S (m + 1)).rkHeight (y m).target :=
      congrArg (baseLevel S (m + 1)).rkHeight (y.vertex_succ m)
    dsimp only [pathOffset]; omega

private lemma towerBratteli_minPaths_empty (S : TowerSys X) :
    (towerBratteli S).minPaths = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
  have hmemM : decodePath S y ∈ ⋂ n : ℕ, S.M n := mem_iInter.mpr fun n ↦ by
    have hc : (S.f.symm : X → X)^[pathOffset S y n] (decodePath S y) ∈
        (baseLevel S n).base (y.vertex n) := decodePath_mem S y n
    rw [pathOffset_eq_zero_of_isMin S fun k _ ↦ hy k] at hc
    exact S.retSlice_subset_M n _ ((baseLevel S n).base_subset_retSlice (y.vertex n) hc)
  exact notMem_empty _ (S.M_empty ▸ hmemM)

private lemma towerBratteli_maxPaths_empty (S : TowerSys X) :
    (towerBratteli S).maxPaths = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
  have hmemM : S.f (decodePath S y) ∈ ⋂ n : ℕ, S.M n := mem_iInter.mpr fun n ↦ by
    have hmax := pathOffset_add_one_of_isMax S (y := y) (m := n) fun k _ ↦ hy k
    have hc : (S.f.symm : X → X)^[pathOffset S y n] (decodePath S y) ∈
        (baseLevel S n).base (y.vertex n) := decodePath_mem S y n
    have hf_eq : S.f (decodePath S y) = (S.f : X → X)^[(baseLevel S n).rkHeight (y.vertex n)]
        ((S.f.symm : X → X)^[pathOffset S y n] (decodePath S y)) := by
      rw [← hmax, Function.iterate_succ_apply', leftInverse_iterate S.f.apply_symm_apply]
    rw [hf_eq]
    exact S.retSlice_return ((baseLevel S n).base_subset_retSlice (y.vertex n) hc)
  exact notMem_empty _ (S.M_empty ▸ hmemM)

private noncomputable def towerCoords (S : TowerSys X) (n : ℕ) (x : X) :
    Σ v : (baseLevel S n).V, Fin ((baseLevel S n).rkHeight v) :=
  let hex := exists_tower S n x
  ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex)⟩

private lemma towerCoords_mem (S : TowerSys X) (n : ℕ) (x : X) :
    (S.f.symm : X → X)^[(towerCoords S n x).2.1] x ∈
      (baseLevel S n).base (towerCoords S n x).1 := by
  obtain ⟨z, hz_base, hfz⟩ := Classical.choose_spec (Classical.choose_spec (exists_tower S n x))
  have h1 := congrArg ((S.f.symm : X → X)^[(towerCoords S n x).2.1]) hfz
  dsimp only [towerCoords] at h1 ⊢
  rw [leftInverse_iterate S.f.symm_apply_apply] at h1
  exact h1 ▸ hz_base

private lemma towerCoords_offset_le_succ (S : TowerSys X) (n : ℕ) (x : X) :
    (towerCoords S n x).2.1 ≤ (towerCoords S (n + 1) x).2.1 := by_contra fun hgt ↦ by
  let i₀ := (towerCoords S n x).2.1; let i₁ := (towerCoords S (n + 1) x).2.1
  have hz₁M : (S.f.symm : X → X)^[i₁] x ∈ S.M n := S.M_anti (Nat.le_succ n)
    (S.retSlice_subset_M (n + 1) _
      ((baseLevel S (n + 1)).base_subset_retSlice _ (towerCoords_mem S (n + 1) x)))
  have hstep : (S.f : X → X)^[i₀ - i₁] ((S.f.symm : X → X)^[i₀] x) = (S.f.symm : X → X)^[i₁] x := by
    rw [leftInverse_iterate_of_le S.f.apply_symm_apply (by omega)]; congr 1; omega
  exact S.retSlice_notMem_lt ((baseLevel S n).base_subset_retSlice _ (towerCoords_mem S n x))
    (j := i₀ - i₁) (by omega) (by have := (towerCoords S n x).2.isLt; omega) (hstep ▸ hz₁M)

private noncomputable def encodeEdge (S : TowerSys X) (x : X) (n : ℕ) : LevelEdge S n where
  target := (towerCoords S (n + 1) x).1
  offset := ⟨(towerCoords S (n + 1) x).2.1 - (towerCoords S n x).2.1,
    by have := (towerCoords S (n + 1) x).2.isLt; omega⟩
  src := (towerCoords S n x).1
  visit_eq := by
    have hle := towerCoords_offset_le_succ S n x
    have hopt := mem_optPartition_visitSchedule S n (towerCoords S (n + 1) x).1
      ⟨(towerCoords S (n + 1) x).2.1 - (towerCoords S n x).2.1,
        by have := (towerCoords S (n + 1) x).2.isLt; omega⟩ (towerCoords_mem S (n + 1) x)
    have heq : (S.f : X → X)^[(towerCoords S (n + 1) x).2.1 - (towerCoords S n x).2.1]
        ((S.f.symm : X → X)^[(towerCoords S (n + 1) x).2.1] x) =
        (S.f.symm : X → X)^[(towerCoords S n x).2.1] x := by
      rw [leftInverse_iterate_of_le S.f.apply_symm_apply (Nat.sub_le _ _)]; congr 1; omega
    rw [heq] at hopt
    exact by_contra fun hne ↦ Set.disjoint_left.mp
      (disjoint_optPartition S (baseLevel S n) hne) hopt (towerCoords_mem S n x)

private noncomputable def encodePath (S : TowerSys X) (x : X) :
    PathSpace (towerBratteli S).diagram :=
  { edge := encodeEdge S x, range_eq_source' := fun _ ↦ rfl }

private lemma pathOffset_encodePath (S : TowerSys X) (x : X) :
    ∀ n : ℕ, pathOffset S (encodePath S x) n = (towerCoords S n x).2.1
  | 0 => by
    have := rkHeight_zero_eq_one S (towerCoords S 0 x).1
    have := (towerCoords S 0 x).2.isLt; dsimp only [pathOffset]; omega
  | n + 1 => by
    have := pathOffset_encodePath S x n; have := towerCoords_offset_le_succ S n x
    change pathOffset S (encodePath S x) n +
      ((towerCoords S (n + 1) x).2.1 - (towerCoords S n x).2.1) = _; omega

private lemma decodePath_encodePath (S : TowerSys X) (x : X) :
    decodePath S (encodePath S x) = x :=
  (decodePath_eq_of_mem S (encodePath S x) fun n ↦ by
    change (S.f.symm : X → X)^[pathOffset S (encodePath S x) n] x ∈
      (baseLevel S n).base (towerCoords S n x).1
    rw [pathOffset_encodePath]; exact towerCoords_mem S n x).symm

private lemma encodePath_decodePath (S : TowerSys X)
    (y : PathSpace (towerBratteli S).diagram) : encodePath S (decodePath S y) = y := by
  let x := decodePath S y
  have hcoords (n : ℕ) :
      (towerCoords S n x).1 = y.vertex n ∧ (towerCoords S n x).2.1 = pathOffset S y n := by
    have h2 : (S.f.symm : X → X)^[pathOffset S y n] x ∈ (baseLevel S n).base (y.vertex n) :=
      decodePath_mem S y n
    obtain ⟨hv, hi, -⟩ := tower_unique S (towerCoords S n x).2.isLt (pathOffset_lt S y n)
      (towerCoords_mem S n x) h2
      (by rw [leftInverse_iterate S.f.apply_symm_apply, leftInverse_iterate S.f.apply_symm_apply])
    exact ⟨hv, hi⟩
  ext n; refine levelEdge_ext ((hcoords (n + 1)).1.trans (y.vertex_succ n)) ?_
  change (towerCoords S (n + 1) x).2.1 - (towerCoords S n x).2.1 = (y n).offset.1
  rw [(hcoords (n + 1)).2, (hcoords n).2]; dsimp only [pathOffset]; omega

private lemma continuous_encodePath (S : TowerSys X) : Continuous (encodePath S) := by
  rw [PathSpace.continuous_iff_forall_discrete]; intro n
  let _ : TopologicalSpace (LevelEdge S n) := ⊥
  refine continuous_def.mpr fun U _ ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
  let c₀ := towerCoords S n x; let c₁ := towerCoords S (n + 1) x
  refine ⟨((S.f.symm : X → X)^[c₀.2.1] ⁻¹' (baseLevel S n).base c₀.1) ∩
    ((S.f.symm : X → X)^[c₁.2.1] ⁻¹' (baseLevel S (n + 1)).base c₁.1),
    fun x' ⟨hx'₀, hx'₁⟩ ↦ ?_,
    (((baseLevel S n).isClopen_base _).isOpen.preimage (S.f.symm.continuous.iterate _)).inter
      (((baseLevel S (n + 1)).isClopen_base _).isOpen.preimage (S.f.symm.continuous.iterate _)),
    ⟨towerCoords_mem S n x, towerCoords_mem S (n + 1) x⟩⟩
  have hc₀ := tower_unique S (towerCoords S n x').2.isLt c₀.2.isLt (towerCoords_mem S n x') hx'₀
    (by rw [leftInverse_iterate S.f.apply_symm_apply, leftInverse_iterate S.f.apply_symm_apply])
  have hc₁ := tower_unique S (towerCoords S (n + 1) x').2.isLt c₁.2.isLt
    (towerCoords_mem S (n + 1) x') hx'₁
    (by rw [leftInverse_iterate S.f.apply_symm_apply, leftInverse_iterate S.f.apply_symm_apply])
  have heq : encodePath S x' n = encodePath S x n := levelEdge_ext hc₁.1 (by
    change (towerCoords S (n + 1) x').2.1 - (towerCoords S n x').2.1 = c₁.2.1 - c₀.2.1
    rw [hc₁.2.1, hc₀.2.1])
  change encodePath S x' n ∈ U; exact heq ▸ hx

private lemma decodePath_vershikPartial (S : TowerSys X)
    (y : PathSpace (towerBratteli S).diagram) :
    decodePath S ((towerBratteli S).vershikPartial y) = S.f (decodePath S y) := by
  classical
  let B := towerBratteli S
  have hy : y ∉ B.maxPaths := by rw [towerBratteli_maxPaths_empty S]; exact notMem_empty y
  let m := Nat.find (not_forall.mp hy)
  have hm_max : ∀ k < m, B.IsMaxEdge k (y k) :=
    fun k hk ↦ not_not.mp (Nat.find_min (not_forall.mp hy) hk)
  have hm : ¬ B.IsMaxEdge m (y m) := Nat.find_spec (not_forall.mp hy)
  let y' := B.vershikPartial y
  have hy'_min : ∀ k < m, B.IsMinEdge k (y' k) := fun k hk ↦ by
    cases hm_eq : m with
    | zero => rw [hm_eq] at hk; exact (Nat.not_lt_zero k hk).elim
    | succ r =>
      have hk' : k < r + 1 := hm_eq ▸ hk
      have hrew : y' k = OrderedGeneralizedBratteli.vershikStepAt B (r + 1) k y :=
        hm_eq ▸ OrderedGeneralizedBratteli.vershikPartial_edge_eq_vershikStepAt B hy hm_max hm k
      rw [hrew, OrderedGeneralizedBratteli.vershikStepAt_of_lt B hk']
      exact B.minimalPrefixTo_isMinEdge r _ ⟨k, hk'⟩
  have hy'_m : y' m = B.edgeSucc m (y m) :=
    (OrderedGeneralizedBratteli.vershikPartial_edge_eq_vershikStepAt B hy hm_max hm m).trans
      (OrderedGeneralizedBratteli.vershikStepAt_self B m y)
  have hy'_gt (i : ℕ) (hi : m < i) : y' i = y i :=
    (OrderedGeneralizedBratteli.vershikPartial_edge_eq_vershikStepAt B hy hm_max hm i).trans
      (OrderedGeneralizedBratteli.vershikStepAt_of_gt B hi y)
  have ho_m1 : pathOffset S y' (m + 1) = pathOffset S y (m + 1) + 1 := by
    have ho0 := pathOffset_eq_zero_of_isMin S hy'_min
    have hmax_m := pathOffset_add_one_of_isMax S hm_max
    have hsucc := towerBratteli_offset_edgeSucc S hm
    have hv : (baseLevel S m).rkHeight (y m).src = (baseLevel S m).rkHeight (y.vertex m) := rfl
    dsimp only [pathOffset]; rw [ho0, hy'_m, hsucc]; omega
  have htail (k : ℕ) : m + 1 ≤ k →
      pathOffset S y' k = pathOffset S y k + 1 ∧ y'.vertex k = y.vertex k := by
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk; rcases eq_or_lt_of_le hk with heq | hlt
      · obtain rfl : m = k := by omega
        exact ⟨ho_m1, by rw [y'.vertex_succ m, y.vertex_succ m, hy'_m]; exact B.range_edgeSucc m _⟩
      · obtain ⟨ih1, -⟩ := ih (by omega); have hed := hy'_gt k (by omega)
        have hoff : (y' k).offset.1 = (y k).offset.1 :=
          congrArg (fun e : LevelEdge S k ↦ e.offset.1) hed
        exact ⟨by dsimp only [pathOffset]; omega, by rw [y'.vertex_succ k, y.vertex_succ k, hed]⟩
  have hmem_ge {k : ℕ} (hk : m + 1 ≤ k) : S.f (decodePath S y) ∈ pathCell S y' k := by
    obtain ⟨ho_k, hv_k⟩ := htail k hk
    change (S.f.symm : X → X)^[pathOffset S y' k] (S.f (decodePath S y)) ∈
      (baseLevel S k).base (y'.vertex k)
    rw [ho_k, hv_k, Function.iterate_succ_apply, S.f.symm_apply_apply]
    exact decodePath_mem S y k
  exact (decodePath_eq_of_mem S y' fun n ↦ if hn : m + 1 ≤ n then hmem_ge hn
    else pathCell_antitone S y' (by omega) (hmem_ge le_rfl)).symm

end TowerHelpers

private lemma infinite_section_of_aperiodic {X : Type*} [Nonempty X] {f : X → X}
    (haper : ∀ x : X, ∀ n : ℕ, 0 < n → f^[n] x ≠ x) {S : Set X} {L : ℕ}
    (hL : ∀ x : X, ∃ k : ℕ, 1 ≤ k ∧ k ≤ L ∧ f^[k] x ∈ S) : Infinite S := by
  have hfwd (x : X) : ∃ k : ℕ, 1 ≤ k ∧ f^[k] x ∈ S := let ⟨k, hk1, _, hk⟩ := hL x; ⟨k, hk1, hk⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨k₀, _, _, hk₀⟩ := hL x₀
  let u₀ : S := ⟨f^[k₀] x₀, hk₀⟩; let g : S → S := firstReturnMap f S hfwd
  refine Infinite.of_injective (fun i : ℕ ↦ g^[i] u₀) fun i₁ i₂ heq ↦ ?_
  have habs {a b : ℕ} (hlt : a < b) (h : g^[a] u₀ = g^[b] u₀) : False := by
    obtain ⟨K, hK, _, hKeq⟩ := firstReturnMap_iterate_bounded hfwd hL (b - a) (g^[a] u₀)
    have hfix : g^[b - a] (g^[a] u₀) = g^[a] u₀ := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hlt), h]
    exact haper _ K (by omega) (hKeq.symm.trans (congrArg Subtype.val hfix))
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact (habs hlt heq).elim
  · rfl
  · exact (habs hgt heq.symm).elim

private lemma exists_countable_borel_partition {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {A : Set X} (hA : MeasurableSet A) [Infinite A] :
    ∃ Q : ℕ → Set X, (∀ m : ℕ, MeasurableSet (Q m)) ∧ (∀ m : ℕ, (Q m).Nonempty) ∧
      Pairwise (Disjoint on Q) ∧ (⋃ m : ℕ, Q m) = A := by
  let ι : ℕ → X := fun m ↦ (Infinite.natEmbedding A m).1
  have hι_inj : Function.Injective ι :=
    Subtype.coe_injective.comp (Infinite.natEmbedding A).injective
  have hι_mem (m : ℕ) : ι m ∈ A := (Infinite.natEmbedding A m).2
  have hsing (x : X) : MeasurableSet ({x} : Set X) := by
    convert measurable_id.measurableSet_eq_of_standardBorel (measurable_const (a := x)) using 1
    ext; simp
  let Q : ℕ → Set X | 0 => A \ ⋃ k : ℕ, {ι (k + 1)} | m + 1 => {ι (m + 1)}
  refine ⟨Q, fun m ↦ match m with
      | 0 => hA.diff (MeasurableSet.iUnion fun k ↦ hsing (ι (k + 1)))
      | m + 1 => hsing (ι (m + 1)),
    fun m ↦ match m with
      | 0 => ⟨ι 0, hι_mem 0, fun h ↦
          let ⟨k, hk⟩ := mem_iUnion.mp h; Nat.succ_ne_zero k (hι_inj hk.symm)⟩
      | m + 1 => ⟨ι (m + 1), rfl⟩, ?_, ?_⟩
  · rintro (_ | m₁) (_ | m₂) hne
    · exact (hne rfl).elim
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 (mem_iUnion.mpr ⟨m₂, hx₂⟩)
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (mem_iUnion.mpr ⟨m₁, hx₁⟩)
    · exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        hne (congrArg Nat.succ (Nat.succ.inj (hι_inj (hx₁.symm.trans hx₂))))
  · ext x; simp only [mem_iUnion]; refine ⟨?_, fun hxA ↦ ?_⟩
    · rintro ⟨_ | m, hx⟩
      · exact hx.1
      · exact mem_singleton_iff.mp hx ▸ hι_mem (m + 1)
    · by_cases hex : ∃ k : ℕ, x = ι (k + 1)
      · obtain ⟨k, rfl⟩ := hex; exact ⟨k + 1, rfl⟩
      · exact ⟨0, hxA, by simpa only [mem_iUnion, mem_singleton_iff] using hex⟩

/-- **Borel Bratteli–Vershik Realization with Vanishing Extremal Paths**: every aperiodic Borel
automorphism `T : X ≃ᵐ X` on a nonempty standard Borel space `X` is Borel conjugate to a global
Vershik automorphism `φ` on the path space of an ordered generalized Bratteli diagram `B` whose
maximal and minimal path sets `B.maxPaths` and `B.minPaths` are both empty. -/
theorem borel_bratteli_vershik_model_vanishing
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (T : X ≃ᵐ X) (haper : ∀ x : X, ∀ n : ℕ, 0 < n → (T : X → X)^[n] x ≠ x) :
    ∃ (B : OrderedGeneralizedBratteli.{0, 0}) (φ : PathSpace B.diagram → PathSpace B.diagram)
      (e : X ≃ᵐ PathSpace B.diagram),
      B.IsVershikMap φ ∧ B.maxPaths = ∅ ∧ B.minPaths = ∅ ∧ ∀ x : X, e (T x) = φ (e x) := by
  obtain ⟨M, Bnd, hM0, hM_anti, hM_meas, hM_fwd, hM_bwd, hM_empty⟩ :=
    exists_nested_vanishing_bounded_markers T haper
  have hQ_ex (n : ℕ) : ∃ Q : ℕ → Set X, (∀ m : ℕ, MeasurableSet (Q m)) ∧
      (∀ m : ℕ, (Q m).Nonempty) ∧ Pairwise (Disjoint on Q) ∧ (⋃ m : ℕ, Q m) = M n :=
    @exists_countable_borel_partition X _ _ (M n) (hM_meas n)
      (infinite_section_of_aperiodic haper (hM_fwd n))
  choose Q hQ_meas hQ_ne hQ_disj hQ_cov using hQ_ex
  obtain ⟨τ, hτ_pol, hτ_bor, hT_cont, hTsymm_cont, hfam_clop, hτ_basis⟩ :=
    exists_zeroDim_invariantPolish T (Sum.elim M fun p : ℕ × ℕ ↦ Q p.1 p.2)
      fun | .inl n => hM_meas n | .inr p => hQ_meas p.1 p.2
  let _ : TopologicalSpace X := τ; let _ : PolishSpace X := hτ_pol
  let _ : SecondCountableTopology X := PolishSpace.toSecondCountableTopology
  let _ : BorelSpace X := ⟨hτ_bor⟩; let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  choose D hD_clop hD_disj hD_cov hD_dist using fun n : ℕ ↦
    exists_clopen_small_partition hτ_basis (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)
  let S : TowerSys X :=
    { f := ⟨T.toEquiv, hT_cont, hTsymm_cont⟩, M, Bnd, M_zero := hM0, M_anti := hM_anti
      M_empty := hM_empty, M_clopen := fun n ↦ hfam_clop (.inl n), M_fwd := hM_fwd
      M_bwd := hM_bwd, Q, Q_clopen := fun n m ↦ hfam_clop (.inr (n, m)), Q_nonempty := hQ_ne
      Q_disjoint := hQ_disj, Q_iUnion := hQ_cov, D, D_clopen := hD_clop, D_disjoint := hD_disj
      D_iUnion := hD_cov, D_dist := hD_dist }
  let B := towerBratteli S
  have hmax : B.maxPaths = ∅ := towerBratteli_maxPaths_empty S
  have hmin : B.minPaths = ∅ := towerBratteli_minPaths_empty S
  have hbij : Function.Bijective B.vershikPartial := by
    have hb := B.bijOn_vershikPartial; rw [hmax, hmin, compl_empty] at hb
    exact Set.bijOn_univ.mp hb
  have hversh : B.IsVershikMap B.vershikPartial := ⟨hbij, B.measurable_vershikPartial,
    fun _ _ ↦ rfl, by rw [hmax, hmin]; exact Set.bijOn_empty _⟩
  have henc_emb : MeasurableEmbedding (encodePath S) :=
    (continuous_encodePath S).measurableEmbedding
      (Function.LeftInverse.injective (decodePath_encodePath S))
  have hdec_meas : Measurable (decodePath S) := fun A hA ↦ by
    have himg : decodePath S ⁻¹' A = encodePath S '' A := Set.ext fun y ↦
      ⟨fun hy ↦ ⟨decodePath S y, hy, encodePath_decodePath S y⟩,
        fun ⟨x, hx, hxy⟩ ↦ by simpa only [mem_preimage, ← hxy, decodePath_encodePath] using hx⟩
    rw [himg]; exact henc_emb.measurableSet_image.mpr hA
  let e : X ≃ᵐ PathSpace B.diagram :=
    ⟨⟨encodePath S, decodePath S, decodePath_encodePath S, encodePath_decodePath S⟩,
      henc_emb.measurable, hdec_meas⟩
  refine ⟨B, B.vershikPartial, e, hversh, hmax, hmin, fun x ↦ ?_⟩
  have hdec := (decodePath_vershikPartial S (encodePath S x)).trans
    (congrArg T (decodePath_encodePath S x))
  exact (congrArg (encodePath S) hdec).symm.trans
    (encodePath_decodePath S (B.vershikPartial (encodePath S x)))

/-- **Borel Bratteli–Vershik Realization Theorem**: every aperiodic Borel automorphism `T : X ≃ᵐ X`
on a nonempty standard Borel space `X` is Borel conjugate to a global Vershik automorphism `φ` on
the path space of an ordered generalized Bratteli diagram `B`. -/
theorem borel_bratteli_vershik_model
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (T : X ≃ᵐ X) (haper : ∀ x : X, ∀ n : ℕ, 0 < n → (T : X → X)^[n] x ≠ x) :
    ∃ (B : OrderedGeneralizedBratteli.{0, 0}) (φ : PathSpace B.diagram → PathSpace B.diagram)
      (e : X ≃ᵐ PathSpace B.diagram),
      B.IsVershikMap φ ∧ ∀ x : X, e (T x) = φ (e x) :=
  let ⟨B, φ, e, hφ, _, _, hconj⟩ := borel_bratteli_vershik_model_vanishing T haper
  ⟨B, φ, e, hφ, hconj⟩

/-- **Sharpness of aperiodicity**: the identity Borel automorphism on `ℤ` admits no Borel
Bratteli–Vershik realization `(B, φ, e)` with `B.maxPaths ≠ Set.univ` (in particular with
`B.maxPaths = ∅`), since every non-maximal path is moved strictly forward at its first non-maximal
level by any Vershik map. -/
theorem not_exists_borel_bratteli_vershik_model_id_int :
    ¬ ∃ (B : OrderedGeneralizedBratteli.{0, 0}) (φ : PathSpace B.diagram → PathSpace B.diagram)
        (e : ℤ ≃ᵐ PathSpace B.diagram), B.IsVershikMap φ ∧ B.maxPaths ≠ Set.univ ∧
        ∀ x : ℤ, e (MeasurableEquiv.refl ℤ x) = φ (e x) := by
  classical
  rintro ⟨B, φ, e, ⟨_, _, hφ_eq, _⟩, hne_univ, hconj⟩
  obtain ⟨y, hy⟩ : ∃ y : PathSpace B.diagram, y ∉ B.maxPaths :=
    not_forall.mp fun hall ↦ hne_univ (eq_univ_of_forall hall)
  have hfix : B.vershikPartial y = y := by
    have hx := hconj (e.symm y)
    simp only [MeasurableEquiv.refl_apply, e.apply_symm_apply, hφ_eq y hy] at hx; exact hx.symm
  let m := Nat.find (not_forall.mp hy)
  have hm_max : ∀ k < m, B.IsMaxEdge k (y k) :=
    fun k hk ↦ not_not.mp (Nat.find_min (not_forall.mp hy) hk)
  have hm : ¬ B.IsMaxEdge m (y m) := Nat.find_spec (not_forall.mp hy)
  have hedge := (OrderedGeneralizedBratteli.vershikPartial_edge_eq_vershikStepAt B hy hm_max hm
    m).trans (OrderedGeneralizedBratteli.vershikStepAt_self B m y)
  have hlt := B.edgeLt_edgeSucc hm
  rw [hedge.symm.trans (congrArg (fun p ↦ p m) hfix)] at hlt
  exact B.edgeLt_irrefl m (y m) hlt

end BratteliRealization

end Dynamics
