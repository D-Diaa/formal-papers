module

public import PaperLib.Combinatorics.Hypergraph.TightPath
public import PaperLib.Combinatorics.Ramsey.TightCycleCover
public import PaperLib.Combinatorics.Ramsey.ConnectedCycle.CodegreeClean
public import PaperLib.Combinatorics.Ramsey.ConnectedCycle.DoublePathCount
public import PaperLib.Combinatorics.Ramsey.ConnectedCycle.TourWalk

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight-Cycle Segment Gluing, Cluster Schedules, and Subpart Draws

Discrete combinatorics for assembling a `k`-uniform tight cycle from cyclic tight-path chunks and
bridges along a smooth cluster tour:

1. **Glued-segment tight-cycle embedding (`embeds_tightCycle_of_glued_segments`)**: concatenating
   `K ≥ 2` pairwise-disjoint injective vertex segments `seg u : Fin (B u) → V` (`k ≤ B u`) whose
   cyclic length-`k` boundary windows lie in `G.edges` produces an embedding
   `f : Fin (∑ u, B u) ↪ V` of `tightCycle k (∑ u, B u) hkℓ` into `G`.
2. **Chunk-plus-bridge segment assembly (`ccBuildSeg`, `ccBuildSeg_window`,
   `card_image_ccBuildSeg_inter_le`)**: combining a chunk copy `v_ch : Fin (s * k) → V` with the
   `2 * k` interior vertices of a bridge `v_br : Fin (4 * k - 2) → V` covers all `(s + 2) * k`
   cyclic windows and uses at most `s + 2` vertices per host cluster.
3. **Chunk/bridge cluster maps and subpart assembly (`ccChunkCluster`, `ccBridgeCluster`,
   `ccAssembleParts`, `ccSupportedTuples`, `exists_draw_subparts`)**: cluster-injectivity on
   `(tightPath k M).edges`, endpoint-tuple invariance under `subpartComplex`, and multi-pool
   disjoint subpart extraction outside a forbidden vertex set `Used`.

## Main declarations

- `Combinatorics.embeds_tightCycle_of_glued_segments`
- `Combinatorics.ccBuildSeg`, `Combinatorics.ccBuildSeg_window`,
  `Combinatorics.card_image_chunk_inter_le`, `Combinatorics.card_image_ccBuildSeg_inter_le`
- `Combinatorics.ccChunkCluster`, `Combinatorics.ccChunkCluster_edges`,
  `Combinatorics.ccBridgeCluster`, `Combinatorics.ccBridgeCluster_edges`
- `Combinatorics.ccAssembleParts`, `Combinatorics.ccSupportedTuples`,
  `Combinatorics.ccTupleStart_subpart_assemble`, `Combinatorics.ccTupleEnd_subpart_assemble`,
  `Combinatorics.exists_draw_subparts`
-/

@[expose] public section

open Finset

namespace Combinatorics

open TauCeti TauCeti.UniformHypergraph TauCeti.HypergraphComplex

section GluedSegments

/-- Concatenating `K ≥ 2` pairwise-disjoint injective vertex segments `seg u : Fin (B u) → V`
(`k ≤ B u`) whose cyclic length-`k` windows all belong to `G.edges` embeds `tightCycle k (∑ u, B u)`
into `G`. -/
theorem embeds_tightCycle_of_glued_segments {k K : ℕ} (_hk : 3 ≤ k) (hK : 2 ≤ K)
    {V : Type*} [DecidableEq V] {G : UniformHypergraph k V}
    {B : Fin K → ℕ} (hB : ∀ u : Fin K, k ≤ B u)
    (seg : ∀ u : Fin K, Fin (B u) → V)
    (hseg_inj : ∀ u : Fin K, Function.Injective (seg u))
    (hseg_disj : Pairwise fun u₁ u₂ : Fin K ↦ Disjoint (univ.image (seg u₁)) (univ.image (seg u₂)))
    (hseg_win : ∀ (u : Fin K) (a : ℕ) (_ha : a < B u),
      (univ.image fun r : Fin k ↦
        if h : a + r.1 < B u then
          seg u ⟨a + r.1, h⟩
        else
          let u_nx : Fin K := ⟨(u.1 + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩
          seg u_nx ⟨a + r.1 - B u, by
            have hBn := hB u_nx
            have _ := r.2
            omega⟩) ∈ G.edges) :
    ∃ (hkℓ : k ≤ ∑ u : Fin K, B u) (f : Fin (∑ u : Fin K, B u) ↪ V),
      (tightCycle k (∑ u : Fin K, B u) hkℓ).IsEmbed G f ∧
      univ.map f ⊆ univ.biUnion (fun u : Fin K ↦ univ.image (seg u)) := by
  let pref : ℕ → ℕ := fun j ↦ ∑ u ∈ univ.filter (fun u : Fin K ↦ u.1 < j), B u
  have hpref_0 : pref 0 = 0 := by
    dsimp [pref]
    have hem : (univ : Finset (Fin K)).filter (fun u : Fin K ↦ u.1 < 0) = ∅ :=
      filter_eq_empty_iff.mpr fun _ _ ↦ by omega
    rw [hem, sum_empty]
  have hpref_succ : ∀ u : Fin K, pref (u.1 + 1) = pref u.1 + B u := by
    intro u
    dsimp [pref]
    have hins : (univ : Finset (Fin K)).filter (fun i : Fin K ↦ i.1 < u.1 + 1) =
        insert u (univ.filter (fun i : Fin K ↦ i.1 < u.1)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      exact ⟨fun h ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | hEq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext hEq),
        fun h ↦ h.elim (fun hEq ↦ by
          rw [hEq]
          omega) (fun hlt ↦ by omega)⟩
    have hnot : u ∉ (univ : Finset (Fin K)).filter (fun i : Fin K ↦ i.1 < u.1) := by
      simp only [mem_filter, mem_univ, true_and, lt_irrefl, not_false_eq_true]
    rw [hins, sum_insert hnot, add_comm]
  have hpref_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → pref j₁ ≤ pref j₂ := by
    intro j₁ j₂ hle
    exact sum_le_sum_of_subset fun u hu ↦
      mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2.trans_le hle⟩
  have hpref_K : pref K = ∑ u : Fin K, B u := by
    dsimp [pref]
    rw [filter_true_of_mem fun u _ ↦ u.2]
  set ℓ : ℕ := ∑ u : Fin K, B u
  have hkℓ : k ≤ ℓ := by
    have h1 : pref 1 ≤ pref K := hpref_mono (by omega : 1 ≤ K)
    have hp1 : pref 1 = pref 0 + B ⟨0, by omega⟩ := hpref_succ ⟨0, by omega⟩
    have hB0 : k ≤ B ⟨0, by omega⟩ := hB ⟨0, by omega⟩
    rw [hpref_K] at h1
    omega
  let uOf : Fin ℓ → Fin K := fun i ↦
    let S_i := (range K).filter (fun j ↦ pref j ≤ i.1)
    have h0S : 0 ∈ S_i :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), le_of_eq_of_le hpref_0 i.1.zero_le⟩
    ⟨S_i.max' ⟨0, h0S⟩, mem_range.mp (mem_filter.mp (max'_mem S_i ⟨0, h0S⟩)).1⟩
  have huOf_bounds : ∀ i : Fin ℓ, pref (uOf i).1 ≤ i.1 ∧ i.1 < pref ((uOf i).1 + 1) := by
    intro i
    let S_i := (range K).filter (fun j ↦ pref j ≤ i.1)
    have h0S : 0 ∈ S_i :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), le_of_eq_of_le hpref_0 i.1.zero_le⟩
    set j₀ := S_i.max' ⟨0, h0S⟩
    have hj₀_mem : j₀ ∈ S_i := max'_mem S_i ⟨0, h0S⟩
    obtain ⟨hj₀_r, hj₀_le⟩ := mem_filter.mp hj₀_mem
    have hj₀_lt : j₀ < K := mem_range.mp hj₀_r
    refine ⟨hj₀_le, ?_⟩
    change i.1 < pref (j₀ + 1)
    by_cases htop : j₀ + 1 = K
    · rw [htop, hpref_K]
      exact i.2
    · by_contra hge
      have hmem1 : j₀ + 1 ∈ S_i :=
        mem_filter.mpr ⟨mem_range.mpr (by omega), le_of_not_gt hge⟩
      have hle_max : j₀ + 1 ≤ j₀ := le_max' S_i (j₀ + 1) hmem1
      omega
  have huOf_iff : ∀ (i : Fin ℓ) (u : Fin K),
      uOf i = u ↔ pref u.1 ≤ i.1 ∧ i.1 < pref (u.1 + 1) := by
    intro i u
    constructor
    · rintro rfl
      exact huOf_bounds i
    · rintro ⟨hu1, hu2⟩
      obtain ⟨hi1, hi2⟩ := huOf_bounds i
      rcases lt_trichotomy (uOf i).1 u.1 with hlt | hEq | hgt
      · have hle := hpref_mono (by omega : (uOf i).1 + 1 ≤ u.1)
        omega
      · exact Fin.ext hEq
      · have hle := hpref_mono (by omega : u.1 + 1 ≤ (uOf i).1)
        omega
  let cycFun : Fin ℓ → V := fun i ↦
    seg (uOf i) ⟨i.1 - pref (uOf i).1, by
      have ha : pref (uOf i).1 ≤ i.1 := (huOf_bounds i).1
      have hb : i.1 < pref (uOf i).1 + B (uOf i) := hpref_succ (uOf i) ▸ (huOf_bounds i).2
      omega⟩
  have hinj_cyc : Function.Injective cycFun := by
    have hu2 : ∀ {u₁ u₂ : Fin K} (x : Fin (B u₁)) (y : Fin (B u₂)),
        u₁ = u₂ → seg u₁ x = seg u₂ y → x.1 = y.1 := by
      rintro u₁ _ x y rfl hs
      exact congrArg Fin.val (hseg_inj u₁ hs)
    intro i₁ i₂ hEq
    by_cases hu : uOf i₁ = uOf i₂
    · have hv := hu2 _ _ hu hEq
      dsimp only at hv
      have h1 := (huOf_bounds i₁).1
      have h2 := (huOf_bounds i₂).1
      rw [hu] at h1 hv
      exact Fin.ext (by omega)
    · have hm1 : cycFun i₁ ∈ univ.image (seg (uOf i₁)) := mem_image_of_mem _ (mem_univ _)
      have hm2 : cycFun i₂ ∈ univ.image (seg (uOf i₂)) := mem_image_of_mem _ (mem_univ _)
      exact (Finset.disjoint_left.mp (hseg_disj hu) hm1 (hEq ▸ hm2)).elim
  let f : Fin ℓ ↪ V := ⟨cycFun, hinj_cyc⟩
  refine ⟨hkℓ, f, isEmbed_iff.mpr ⟨f.injective, isHom_iff.mpr fun e he ↦ ?_⟩, fun v hv ↦ ?_⟩
  · rcases (mem_tightCycle_edges_iff hkℓ).mp he with ⟨i, rfl⟩
    let u := uOf i
    have hi1 : pref u.1 ≤ i.1 := (huOf_bounds i).1
    have hi2 : i.1 < pref (u.1 + 1) := (huOf_bounds i).2
    have hp_u : pref (u.1 + 1) = pref u.1 + B u := hpref_succ u
    let a : ℕ := i.1 - pref u.1
    have ha_lt : a < B u := by omega
    have harc_eq : (cyclicArcFinset ℓ k i).image f =
        univ.image (fun r : Fin k ↦
          if h : a + r.1 < B u then
            seg u ⟨a + r.1, h⟩
          else
            let u_nx : Fin K := ⟨(u.1 + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩
            seg u_nx ⟨a + r.1 - B u, by
              have hBn := hB u_nx
              have hr := r.2
              omega⟩) := by
      ext v
      simp only [cyclicArcFinset_def, mem_image, mem_range, mem_univ, true_and]
      have hstep_val : ∀ r : Fin k,
          f ⟨(i.1 + r.1) % ℓ, Nat.mod_lt _ (by omega)⟩ =
            if h : a + r.1 < B u then
              seg u ⟨a + r.1, h⟩
            else
              let u_nx : Fin K := ⟨(u.1 + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩
              seg u_nx ⟨a + r.1 - B u, by
                have hBn := hB u_nx
                have hr := r.2
                omega⟩ := by
        intro r
        have hr_lt : r.1 < k := r.2
        by_cases hlt_B : a + r.1 < B u
        · simp only [hlt_B, ↓reduceDIte]
          have hsum_lt : i.1 + r.1 < ℓ := by
            have hle_K : pref (u.1 + 1) ≤ ℓ := hpref_K ▸ hpref_mono u.2
            omega
          have hmod : (i.1 + r.1) % ℓ = pref u.1 + (a + r.1) := by
            rw [Nat.mod_eq_of_lt hsum_lt]
            omega
          let idx' : Fin ℓ := ⟨(i.1 + r.1) % ℓ, Nat.mod_lt _ (by omega)⟩
          have hu_eq : uOf idx' = u := by
            refine (huOf_iff idx' u).mpr ⟨?_, ?_⟩
            · dsimp [idx']
              rw [hmod]
              omega
            · dsimp [idx']
              rw [hmod]
              omega
          dsimp [f, cycFun]
          have hcast : ∀ (u' : Fin K) (hu' : u' = u) (hpos : idx'.1 - pref u'.1 < B u'),
              seg u' ⟨idx'.1 - pref u'.1, hpos⟩ = seg u ⟨a + r.1, hlt_B⟩ := by
            intro u' hu' hpos
            subst hu'
            congr 1
            apply Fin.ext
            dsimp [idx']
            omega
          exact hcast (uOf idx') hu_eq _
        · simp only [hlt_B, ↓reduceDIte]
          let u_nx : Fin K := ⟨(u.1 + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩
          have hB_nx : k ≤ B u_nx := hB u_nx
          have hrem_lt : a + r.1 - B u < B u_nx := by omega
          let idx' : Fin ℓ := ⟨(i.1 + r.1) % ℓ, Nat.mod_lt _ (by omega)⟩
          have hmod_nx : idx'.1 = pref u_nx.1 + (a + r.1 - B u) := by
            dsimp [idx']
            by_cases hu_lt : u.1 + 1 < K
            · have hmK : u_nx.1 = u.1 + 1 := Nat.mod_eq_of_lt hu_lt
              have hp_nx : pref (u.1 + 2) = pref (u.1 + 1) + B u_nx := by
                have h := hpref_succ u_nx
                rw [hmK] at h
                exact h
              have hle_ℓ : pref (u.1 + 2) ≤ ℓ := hpref_K ▸ hpref_mono hu_lt
              have hlt_ℓ : i.1 + r.1 < ℓ := by omega
              rw [Nat.mod_eq_of_lt hlt_ℓ, hmK]
              omega
            · have hu_end : u.1 + 1 = K := by omega
              have hmK : u_nx.1 = 0 := by
                dsimp [u_nx]
                rw [hu_end, Nat.mod_self]
              have hp_end : pref (u.1 + 1) = ℓ := by rw [hu_end, hpref_K]
              have heq_sum : i.1 + r.1 = (a + r.1 - B u) + 1 * ℓ := by omega
              have hrem_ℓ : a + r.1 - B u < ℓ := by
                have hp1 : pref 1 = pref 0 + B ⟨0, by omega⟩ := hpref_succ ⟨0, by omega⟩
                have h1ℓ : pref 1 ≤ ℓ := hpref_K ▸ hpref_mono (by omega : 1 ≤ K)
                have hnx0 : u_nx = ⟨0, by omega⟩ := Fin.ext hmK
                rw [hnx0] at hrem_lt
                omega
              rw [heq_sum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_ℓ, hmK, hpref_0,
                Nat.zero_add]
          have hu_eq : uOf idx' = u_nx := by
            have hp_nx : pref (u_nx.1 + 1) = pref u_nx.1 + B u_nx := hpref_succ u_nx
            refine (huOf_iff idx' u_nx).mpr ⟨?_, ?_⟩
            · rw [hmod_nx]
              omega
            · rw [hmod_nx]
              omega
          dsimp [f, cycFun]
          have hcast : ∀ (u' : Fin K) (hu' : u' = u_nx) (hpos : idx'.1 - pref u'.1 < B u'),
              seg u' ⟨idx'.1 - pref u'.1, hpos⟩ = seg u_nx ⟨a + r.1 - B u, hrem_lt⟩ := by
            intro u' hu' hpos
            subst hu'
            congr 1
            apply Fin.ext
            dsimp only
            omega
          exact hcast (uOf idx') hu_eq _
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        exact ⟨⟨j, hj⟩, hstep_val ⟨j, hj⟩ ▸ rfl⟩
      · rintro ⟨r, rfl⟩
        exact ⟨⟨(i.1 + r.1) % ℓ, Nat.mod_lt _ (by omega)⟩, ⟨r.1, r.2, rfl⟩, hstep_val r⟩
    rw [harc_eq]
    exact hseg_win u a ha_lt
  · rcases mem_map.mp hv with ⟨i, _, rfl⟩
    exact mem_biUnion.mpr ⟨uOf i, mem_univ _, mem_image_of_mem _ (mem_univ _)⟩

/-- Assembles the `(s + 2) * k`-vertex owned segment of a step from its chunk `v_ch : Fin (s * k) →
V` and the `2 * k` interior vertices `k - 1 .. 3 * k - 2` of its bridge `v_br : Fin (4 * k - 2) →
V`. -/
def ccBuildSeg {k s : ℕ} (hk : 3 ≤ k) {V : Type*}
    (v_ch : Fin (s * k) → V) (v_br : Fin (4 * k - 2) → V) (j : Fin ((s + 2) * k)) : V :=
  if h : j.1 < s * k then
    v_ch ⟨j.1, h⟩
  else
    v_br ⟨(k - 1) + (j.1 - s * k), by
      have h2k : (s + 2) * k = s * k + 2 * k := by ring
      have hj := j.2
      omega⟩

/-- Pointwise formula for `ccBuildSeg hk v_ch v_br j`. -/
@[grind =] lemma ccBuildSeg_apply {k s : ℕ} (hk : 3 ≤ k) {V : Type*}
    (v_ch : Fin (s * k) → V) (v_br : Fin (4 * k - 2) → V) (j : Fin ((s + 2) * k)) :
    ccBuildSeg hk v_ch v_br j =
      if h : j.1 < s * k then
        v_ch ⟨j.1, h⟩
      else
        v_br ⟨(k - 1) + (j.1 - s * k), by
          have _ : (s + 2) * k = s * k + 2 * k := by ring
          have _ := j.2
          omega⟩ :=
  rfl

/-- Every starting position `a < (s + 2) * k` across `ccBuildSeg hk v_ch v_br` followed by any
next-step prefix `nextPref : Fin (k - 1) → V` agreeing with the right end of `v_br` induces a
hyperedge in `G.edges`. -/
lemma ccBuildSeg_window {k s : ℕ} (hk : 3 ≤ k) (hs : 3 ≤ s)
    {V : Type*} [DecidableEq V] {G : UniformHypergraph k V}
    {v_ch : Fin (s * k) → V} {v_br : Fin (4 * k - 2) → V} {nextPref : Fin (k - 1) → V}
    (hch_edges : ∀ e ∈ (tightPath k (s * k)).edges, e.image v_ch ∈ G.edges)
    (hbr_edges : ∀ e ∈ (tightPath k (4 * k - 2)).edges, e.image v_br ∈ G.edges)
    (hleft : ∀ r : Fin (k - 1),
      v_ch (ccEndIdx (by
        have h1 : k ≤ s * k := Nat.le_mul_of_pos_left k (by omega)
        omega : k - 1 ≤ s * k) r) =
        v_br (ccStartIdx (by omega : k - 1 ≤ 4 * k - 2) r))
    (hright : ∀ r : Fin (k - 1),
      v_br (ccEndIdx (by omega : k - 1 ≤ 4 * k - 2) r) = nextPref r)
    (a : ℕ) (ha : a < (s + 2) * k) :
    (univ.image fun r : Fin k ↦
      if h : a + r.1 < (s + 2) * k then
        ccBuildSeg hk v_ch v_br ⟨a + r.1, h⟩
      else
        nextPref ⟨a + r.1 - (s + 2) * k, by
          have _ := r.2
          omega⟩) ∈ G.edges := by
  have hsk_k : k ≤ s * k := Nat.le_mul_of_pos_left k (by omega)
  have h2k_id : (s + 2) * k = s * k + 2 * k := by ring
  by_cases ha_ch : a + k ≤ s * k
  · have he_mem : tightPathEdge k (s * k) a ∈ (tightPath k (s * k)).edges :=
      mem_tightPath_edges_iff.mpr ⟨a, ha_ch, rfl⟩
    have himg_eq : (univ.image fun r : Fin k ↦
        if h : a + r.1 < (s + 2) * k then
          ccBuildSeg hk v_ch v_br ⟨a + r.1, h⟩
        else
          nextPref ⟨a + r.1 - (s + 2) * k, by
            have hr := r.2
            omega⟩) =
        (tightPathEdge k (s * k) a).image v_ch := by
      ext v
      simp only [mem_image, mem_univ, true_and, mem_tightPathEdge_iff]
      constructor
      · rintro ⟨r, rfl⟩
        have hr_lt : r.1 < k := r.2
        have hlt1 : a + r.1 < (s + 2) * k := by omega
        have hlt2 : a + r.1 < s * k := by omega
        simp only [hlt1, ↓reduceDIte, ccBuildSeg, hlt2]
        refine ⟨⟨a + r.1, hlt2⟩, ⟨?_, ?_⟩, rfl⟩
        · dsimp
          omega
        · dsimp
          omega
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        let r : Fin k := ⟨z.1 - a, by omega⟩
        have hlt1 : a + r.1 < (s + 2) * k := by
          dsimp [r]
          omega
        have hlt2 : a + r.1 < s * k := by
          dsimp [r]
          omega
        refine ⟨r, ?_⟩
        simp only [hlt1, ↓reduceDIte, ccBuildSeg, hlt2]
        congr 1
        apply Fin.ext
        dsimp [r]
        omega
    rw [himg_eq]
    exact hch_edges _ he_mem
  · have ha_ge : s * k - (k - 1) ≤ a := by omega
    let b : ℕ := a - (s * k - (k - 1))
    have hb_ub : b + k ≤ 4 * k - 2 := by omega
    have he_mem : tightPathEdge k (4 * k - 2) b ∈ (tightPath k (4 * k - 2)).edges :=
      mem_tightPath_edges_iff.mpr ⟨b, hb_ub, rfl⟩
    have himg_eq : (univ.image fun r : Fin k ↦
        if h : a + r.1 < (s + 2) * k then
          ccBuildSeg hk v_ch v_br ⟨a + r.1, h⟩
        else
          nextPref ⟨a + r.1 - (s + 2) * k, by
            have hr := r.2
            omega⟩) =
        (tightPathEdge k (4 * k - 2) b).image v_br := by
      have hval_eq : ∀ r : Fin k,
          (if h : a + r.1 < (s + 2) * k then
            ccBuildSeg hk v_ch v_br ⟨a + r.1, h⟩
          else
            nextPref ⟨a + r.1 - (s + 2) * k, by
              have hr := r.2
              omega⟩) =
          v_br ⟨b + r.1, by
            have hr := r.2
            omega⟩ := by
        intro r
        have hr_lt : r.1 < k := r.2
        have hsk : k - 1 ≤ s * k := by omega
        have h2k : (s + 2) * k = s * k + 2 * k := by ring
        by_cases hlt1 : a + r.1 < (s + 2) * k
        · simp only [hlt1, ↓reduceDIte, ccBuildSeg]
          by_cases hlt2 : a + r.1 < s * k
          · simp only [hlt2, ↓reduceDIte]
            have hl := hleft ⟨b + r.1, by
              dsimp [b]
              omega⟩
            dsimp [ccEndIdx_apply, ccStartIdx_apply] at hl
            convert hl using 2
            apply Fin.ext
            dsimp [b]
            omega
          · simp only [hlt2, ↓reduceDIte]
            congr 1
            apply Fin.ext
            dsimp [b]
            omega
        · simp only [hlt1, ↓reduceDIte]
          have hr_eq := (hright ⟨a + r.1 - (s + 2) * k, by omega⟩).symm
          dsimp [ccEndIdx_apply] at hr_eq
          rw [hr_eq]
          congr 1
          apply Fin.ext
          dsimp [b]
          omega
      ext v
      simp only [mem_image, mem_univ, true_and, mem_tightPathEdge_iff]
      constructor
      · rintro ⟨r, rfl⟩
        rw [hval_eq r]
        have hr_lt := r.2
        refine ⟨⟨b + r.1, by omega⟩, ⟨?_, ?_⟩, rfl⟩
        · dsimp
          omega
        · dsimp
          omega
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        let r : Fin k := ⟨z.1 - b, by omega⟩
        refine ⟨r, ?_⟩
        rw [hval_eq r]
        congr 1
        apply Fin.ext
        dsimp [r]
        omega
    rw [himg_eq]
    exact hbr_edges _ he_mem

end GluedSegments

section ClusterSchedules

/-- Periodic cluster tuple map `Fin M → Fin t` repeating `w : Fin k → Fin t` modulo `k`. -/
def ccChunkCluster {k t : ℕ} (hk : 3 ≤ k) (w : Fin k → Fin t) (M : ℕ) (z : Fin M) : Fin t :=
  w ⟨z.1 % k, Nat.mod_lt _ (by omega)⟩

/-- Pointwise formula for `ccChunkCluster hk w M z`. -/
@[grind =] lemma ccChunkCluster_apply {k t : ℕ} (hk : 3 ≤ k) (w : Fin k → Fin t)
    (M : ℕ) (z : Fin M) :
    ccChunkCluster hk w M z = w ⟨z.1 % k, Nat.mod_lt _ (by omega)⟩ :=
  rfl

/-- For any injective `w : Fin k → Fin t` with `univ.image w ∈ H.edges`, every hyperedge of
`tightPath k M` is mapped injectively into `H.edges` by `ccChunkCluster hk w M`. -/
lemma ccChunkCluster_edges {k t M : ℕ} (hk : 3 ≤ k) {H : UniformHypergraph k (Fin t)}
    {w : Fin k → Fin t} (hw_inj : Function.Injective w) (hw_mem : univ.image w ∈ H.edges) :
    ∀ e ∈ (tightPath k M).edges,
      Set.InjOn (ccChunkCluster hk w M) (e : Set (Fin M)) ∧
        e.image (ccChunkCluster hk w M) ∈ H.edges := by
  intro e he
  rcases mem_tightPath_edges_iff.mp he with ⟨i, hi, rfl⟩
  let s : Fin (k + 1) := ⟨i % k, Nat.lt_succ_of_lt (Nat.mod_lt i (by omega))⟩
  obtain ⟨hsp_inj, hsp_mem⟩ := ccSmoothStep_self hw_inj hw_mem s
  have hmatch : ∀ z (hz : z ∈ tightPathEdge k M i),
      ccChunkCluster hk w M z =
        ccSpliceTuple w w s ⟨z.1 - i, by
          have h := mem_tightPathEdge_iff.mp hz
          omega⟩ := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_tightPathEdge_iff.mp hz
    dsimp [ccChunkCluster, ccSpliceTuple_apply, s]
    have hdiv := (Nat.div_add_mod i k).symm
    have hrem_lt : z.1 - i < k := by omega
    have hz_eq : z.1 = (i % k + (z.1 - i)) + (i / k) * k := by
      rw [mul_comm]
      omega
    by_cases hsum_lt : i % k + (z.1 - i) < k
    · simp only [hsum_lt, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp only
      conv_lhs => rw [hz_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsum_lt]
    · simp only [hsum_lt, ↓reduceDIte]
      have hub : i % k + (z.1 - i) - k < k := by
        have hm : i % k < k := Nat.mod_lt i (by omega)
        omega
      have hz_eq2 : z.1 = (i % k + (z.1 - i) - k) + (i / k + 1) * k := by
        have h1 : (i / k + 1) * k = (i / k) * k + k := by ring
        omega
      congr 1
      apply Fin.ext
      dsimp only
      conv_lhs => rw [hz_eq2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hub]
  refine ⟨fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_, ?_⟩
  · rw [hmatch z₁ hz₁, hmatch z₂ hz₂] at hEq
    have hv := congrArg Fin.val (hsp_inj hEq)
    dsimp only at hv
    have h1 := (mem_tightPathEdge_iff.mp hz₁).1
    have h2 := (mem_tightPathEdge_iff.mp hz₂).1
    exact Fin.ext (by omega)
  · have himg : (tightPathEdge k M i).image (ccChunkCluster hk w M) =
        univ.image (ccSpliceTuple w w s) := by
      ext x
      simp only [mem_image, mem_tightPathEdge_iff, mem_univ, true_and]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [hmatch z (mem_tightPathEdge_iff.mpr hz)]
        exact ⟨⟨z.1 - i, by omega⟩, rfl⟩
      · rintro ⟨r, rfl⟩
        have hr_lt := r.2
        have hz_mem : i ≤ (⟨i + r.1, by omega⟩ : Fin M).1 ∧
            (⟨i + r.1, by omega⟩ : Fin M).1 < i + k := by
          constructor
          · dsimp
            omega
          · dsimp
            omega
        refine ⟨⟨i + r.1, by omega⟩, hz_mem, ?_⟩
        rw [hmatch ⟨i + r.1, by omega⟩ (mem_tightPathEdge_iff.mpr hz_mem)]
        congr 1
        apply Fin.ext
        dsimp only
        omega
    rw [himg]
    exact hsp_mem

/-- Bridge cluster map `Fin (4 * k - 2) → Fin t` connecting right suffix `w₁ 1 .. w₁ (k - 1)` across
two full `w₁`-periods to left prefix `w₂ 0 .. w₂ (k - 2)`. -/
def ccBridgeCluster {k t : ℕ} (hk : 3 ≤ k) (w₁ w₂ : Fin k → Fin t)
    (z : Fin (4 * k - 2)) : Fin t :=
  if z.1 < 3 * k - 1 then
    w₁ ⟨(z.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  else
    w₂ ⟨z.1 - (3 * k - 1), by omega⟩

/-- Pointwise formula for `ccBridgeCluster hk w₁ w₂ z`. -/
@[grind =] lemma ccBridgeCluster_apply {k t : ℕ} (hk : 3 ≤ k) (w₁ w₂ : Fin k → Fin t)
    (z : Fin (4 * k - 2)) :
    ccBridgeCluster hk w₁ w₂ z =
      if z.1 < 3 * k - 1 then
        w₁ ⟨(z.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      else
        w₂ ⟨z.1 - (3 * k - 1), by omega⟩ :=
  rfl

/-- Whenever `ccSmoothStep H w₁ w₂` holds, every hyperedge of `tightPath k (4 * k - 2)` is mapped
injectively into `H.edges` by `ccBridgeCluster hk w₁ w₂`. -/
lemma ccBridgeCluster_edges {k t : ℕ} (hk : 3 ≤ k) {H : UniformHypergraph k (Fin t)}
    {w₁ w₂ : Fin k → Fin t} (hsm : ccSmoothStep H w₁ w₂) :
    ∀ e ∈ (tightPath k (4 * k - 2)).edges,
      Set.InjOn (ccBridgeCluster hk w₁ w₂) (e : Set (Fin (4 * k - 2))) ∧
        e.image (ccBridgeCluster hk w₁ w₂) ∈ H.edges := by
  intro e he
  rcases mem_tightPath_edges_iff.mp he with ⟨i, hi, rfl⟩
  by_cases hi_left : i < 2 * k
  · have hsm0 := hsm ⟨0, Nat.zero_lt_succ k⟩
    have hsp0 : ccSpliceTuple w₁ w₂ ⟨0, Nat.zero_lt_succ k⟩ = w₁ := by
      funext r
      dsimp [ccSpliceTuple_apply]
      have hr : 0 + r.1 < k := by simp [r.2]
      simp only [hr, ↓reduceDIte]
      congr 1
      exact Fin.ext (Nat.zero_add r.1)
    rw [hsp0] at hsm0
    have hch := ccChunkCluster_edges (M := 4 * k - 1) hk hsm0.1 hsm0.2
      (tightPathEdge k (4 * k - 1) (i + 1))
      (mem_tightPath_edges_iff.mpr ⟨i + 1, by omega, rfl⟩)
    have hval : ∀ z ∈ tightPathEdge k (4 * k - 2) i,
        ccBridgeCluster hk w₁ w₂ z =
          ccChunkCluster hk w₁ (4 * k - 1) ⟨z.1 + 1, by
            have hz_ub := z.2
            omega⟩ := by
      intro z hz
      have hz2 := (mem_tightPathEdge_iff.mp hz).2
      have hlt : z.1 < 3 * k - 1 := by omega
      dsimp [ccBridgeCluster, ccChunkCluster]
      simp only [hlt, ↓reduceIte]
    refine ⟨fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_, ?_⟩
    · rw [hval z₁ hz₁, hval z₂ hz₂] at hEq
      have hz₁' : (⟨z₁.1 + 1, by
          have hz_ub := z₁.2
          omega⟩ : Fin (4 * k - 1)) ∈ tightPathEdge k (4 * k - 1) (i + 1) := by
        have h := mem_tightPathEdge_iff.mp hz₁
        refine mem_tightPathEdge_iff.mpr ⟨?_, ?_⟩
        · dsimp
          omega
        · dsimp
          omega
      have hz₂' : (⟨z₂.1 + 1, by
          have hz_ub := z₂.2
          omega⟩ : Fin (4 * k - 1)) ∈ tightPathEdge k (4 * k - 1) (i + 1) := by
        have h := mem_tightPathEdge_iff.mp hz₂
        refine mem_tightPathEdge_iff.mpr ⟨?_, ?_⟩
        · dsimp
          omega
        · dsimp
          omega
      have hv := congrArg Fin.val (hch.1 hz₁' hz₂' hEq)
      dsimp only at hv
      exact Fin.ext (by omega)
    · have himg : (tightPathEdge k (4 * k - 2) i).image (ccBridgeCluster hk w₁ w₂) =
          (tightPathEdge k (4 * k - 1) (i + 1)).image (ccChunkCluster hk w₁ (4 * k - 1)) := by
        ext x
        simp only [mem_image, mem_tightPathEdge_iff]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [hval z (mem_tightPathEdge_iff.mpr hz)]
          refine ⟨⟨z.1 + 1, by omega⟩, ⟨?_, ?_⟩, rfl⟩
          · dsimp
            omega
          · dsimp
            omega
        · rintro ⟨z', ⟨hz'1, hz'2⟩, rfl⟩
          let z : Fin (4 * k - 2) := ⟨z'.1 - 1, by omega⟩
          have hz_mem : i ≤ z.1 ∧ z.1 < i + k := by
            constructor
            · dsimp [z]
              omega
            · dsimp [z]
              omega
          refine ⟨z, hz_mem, ?_⟩
          rw [hval z (mem_tightPathEdge_iff.mpr hz_mem)]
          congr 1
          apply Fin.ext
          dsimp [z]
          omega
      rw [himg]
      exact hch.2
  · let s : Fin (k + 1) := ⟨i - (2 * k - 1), by omega⟩
    obtain ⟨hsp_inj, hsp_mem⟩ := hsm s
    have hmatch : ∀ z (hz : z ∈ tightPathEdge k (4 * k - 2) i),
        ccBridgeCluster hk w₁ w₂ z =
          ccSpliceTuple w₁ w₂ s ⟨z.1 - i, by
            have h := mem_tightPathEdge_iff.mp hz
            omega⟩ := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_tightPathEdge_iff.mp hz
      dsimp [ccBridgeCluster, ccSpliceTuple_apply, s]
      by_cases hlt : (i - (2 * k - 1)) + (z.1 - i) < k
      · have hz_lt : z.1 < 3 * k - 1 := by omega
        simp only [hz_lt, ↓reduceIte, hlt, ↓reduceDIte]
        have hz1_eq : z.1 + 1 = (i - (2 * k - 1) + (z.1 - i)) + 2 * k := by omega
        congr 1
        apply Fin.ext
        dsimp only
        rw [hz1_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      · have hz_nlt : ¬ (z.1 < 3 * k - 1) := by omega
        simp only [hz_nlt, ↓reduceIte, hlt, ↓reduceDIte]
        congr 1
        apply Fin.ext
        dsimp only
        omega
    refine ⟨fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_, ?_⟩
    · rw [hmatch z₁ hz₁, hmatch z₂ hz₂] at hEq
      have hv := congrArg Fin.val (hsp_inj hEq)
      dsimp only at hv
      have h1 := (mem_tightPathEdge_iff.mp hz₁).1
      have h2 := (mem_tightPathEdge_iff.mp hz₂).1
      exact Fin.ext (by omega)
    · have himg : (tightPathEdge k (4 * k - 2) i).image (ccBridgeCluster hk w₁ w₂) =
          univ.image (ccSpliceTuple w₁ w₂ s) := by
        ext x
        simp only [mem_image, mem_tightPathEdge_iff, mem_univ, true_and]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [hmatch z (mem_tightPathEdge_iff.mpr hz)]
          exact ⟨⟨z.1 - i, by omega⟩, rfl⟩
        · rintro ⟨r, rfl⟩
          have hr_lt := r.2
          let z : Fin (4 * k - 2) := ⟨i + r.1, by omega⟩
          have hz_mem : i ≤ z.1 ∧ z.1 < i + k := by
            constructor
            · dsimp [z]
              omega
            · dsimp [z]
              omega
          refine ⟨z, hz_mem, ?_⟩
          rw [hmatch z (mem_tightPathEdge_iff.mpr hz_mem)]
          congr 1
          apply Fin.ext
          dsimp [z]
          omega
      rw [himg]
      exact hsp_mem

/-- At most `s` vertices of a periodic chunk copy `v_ch : Fin (s * k) → V` along an injective
cluster tuple `w : Fin k → Fin t` belong to any single cluster `P i`. -/
lemma card_image_chunk_inter_le {k t s : ℕ} (hk : 3 ≤ k)
    {V : Type*} [DecidableEq V] {P : Fin t → Finset V}
    (hP_disj : Pairwise fun i₁ i₂ : Fin t ↦ Disjoint (P i₁) (P i₂))
    {w : Fin k → Fin t} (hw_inj : Function.Injective w)
    {v_ch : Fin (s * k) → V}
    (hv_mem : ∀ z : Fin (s * k), v_ch z ∈ P (ccChunkCluster hk w (s * k) z))
    (i : Fin t) :
    #(univ.image v_ch ∩ P i) ≤ s := by
  by_cases hi : i ∈ univ.image w
  · rcases mem_image.mp hi with ⟨r₀, _, rfl⟩
    let Z_r₀ := (univ : Finset (Fin (s * k))).filter (fun z ↦ z.1 % k = r₀.1)
    have hsub : univ.image v_ch ∩ P (w r₀) ⊆ Z_r₀.image v_ch := by
      intro x hx
      obtain ⟨hxim, hxP⟩ := mem_inter.mp hx
      rcases mem_image.mp hxim with ⟨z, _, rfl⟩
      have hzP := hv_mem z
      have hweq : ccChunkCluster hk w (s * k) z = w r₀ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hP_disj hne) hzP hxP
      have hmod : z.1 % k = r₀.1 := congrArg Fin.val (hw_inj hweq)
      exact mem_image_of_mem v_ch (mem_filter.mpr ⟨mem_univ z, hmod⟩)
    have hZ_le : #Z_r₀ ≤ s := by
      have hinj_div : Set.InjOn (fun z : Fin (s * k) ↦ z.1 / k) (Z_r₀ : Set (Fin (s * k))) := by
        intro z₁ hz₁ z₂ hz₂ hEq
        have hm1 : z₁.1 % k = r₀.1 := (mem_filter.mp hz₁).2
        have hm2 : z₂.1 % k = r₀.1 := (mem_filter.mp hz₂).2
        have hd1 := (Nat.div_add_mod z₁.1 k).symm
        have hd2 := (Nat.div_add_mod z₂.1 k).symm
        dsimp only at hEq
        rw [hEq, hm1] at hd1
        rw [hm2] at hd2
        exact Fin.ext (hd1.trans hd2.symm)
      have himg_sub : Z_r₀.image (fun z : Fin (s * k) ↦ z.1 / k) ⊆ range s := by
        intro q hq
        rcases mem_image.mp hq with ⟨z, _, rfl⟩
        have hz_lt : z.1 < k * s := by
          have hz2 := z.2
          have hcomm := mul_comm s k
          omega
        exact mem_range.mpr (Nat.div_lt_of_lt_mul hz_lt)
      calc #Z_r₀ = #(Z_r₀.image (fun z : Fin (s * k) ↦ z.1 / k)) :=
            (card_image_of_injOn hinj_div).symm
        _ ≤ #(range s) := card_le_card himg_sub
        _ = s := card_range s
    exact (card_le_card hsub).trans (card_image_le.trans hZ_le)
  · have hemp : univ.image v_ch ∩ P i = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      obtain ⟨hxim, hxP⟩ := mem_inter.mp hx
      rcases mem_image.mp hxim with ⟨z, _, rfl⟩
      have hne : ccChunkCluster hk w (s * k) z ≠ i :=
        fun hEq ↦ hi (hEq ▸ mem_image_of_mem w (mem_univ _))
      exact Finset.disjoint_left.mp (hP_disj hne) (hv_mem z) hxP
    rw [hemp, card_empty]
    exact Nat.zero_le s

/-- At most `s + 2` vertices of `ccBuildSeg hk v_ch v_br` belong to any single cluster `P i`. -/
lemma card_image_ccBuildSeg_inter_le {k t s : ℕ} (hk : 3 ≤ k)
    {V : Type*} [DecidableEq V] {P : Fin t → Finset V}
    (hP_disj : Pairwise fun i₁ i₂ : Fin t ↦ Disjoint (P i₁) (P i₂))
    {w w₂ : Fin k → Fin t} (hw_inj : Function.Injective w)
    {v_ch : Fin (s * k) → V} {v_br : Fin (4 * k - 2) → V}
    (hch_mem : ∀ z : Fin (s * k), v_ch z ∈ P (ccChunkCluster hk w (s * k) z))
    (hbr_mem : ∀ z : Fin (4 * k - 2), v_br z ∈ P (ccBridgeCluster hk w w₂ z))
    (i : Fin t) :
    #(univ.image (ccBuildSeg hk v_ch v_br) ∩ P i) ≤ s + 2 := by
  let g : Fin ((s + 2) * k) → V := fun j ↦ ccBuildSeg hk v_ch v_br j
  have hg_mem : ∀ j : Fin ((s + 2) * k), g j ∈ P (ccChunkCluster hk w ((s + 2) * k) j) := by
    intro j
    dsimp [g, ccBuildSeg, ccChunkCluster]
    split_ifs with hlt
    · exact hch_mem ⟨j.1, hlt⟩
    · have hlt_br : (k - 1) + (j.1 - s * k) < 3 * k - 1 := by
        have hj := j.2
        have h2k : (s + 2) * k = s * k + 2 * k := by ring
        omega
      have hb := hbr_mem ⟨(k - 1) + (j.1 - s * k), by omega⟩
      dsimp [ccBridgeCluster] at hb
      simp only [hlt_br, ↓reduceIte] at hb
      have hmod_eq : ((k - 1) + (j.1 - s * k) + 1) % k = j.1 % k := by
        have h1 : (k - 1) + (j.1 - s * k) + 1 = (j.1 - s * k) + 1 * k := by omega
        have h2 : j.1 = (j.1 - s * k) + s * k := by omega
        rw [h1, Nat.add_mul_mod_self_right]
        conv_rhs => rw [h2, Nat.add_mul_mod_self_right]
      have hfin : (⟨((k - 1) + (j.1 - s * k) + 1) % k,
          Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨j.1 % k, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext hmod_eq
      rwa [hfin] at hb
  exact card_image_chunk_inter_le hk hP_disj hw_inj hg_mem i

end ClusterSchedules

section SubpartAssembly

/-- Assembles an `M`-tuple of vertex parts (`3 * k ≤ M`) from left prefix `X : Fin (k - 1) →
Finset V`, interior `Mid : Fin (M - 2 * (k - 1)) → Finset V`, and right suffix
`Y : Fin (k - 1) → Finset V`. -/
def ccAssembleParts {k M : ℕ} (_hk : 3 ≤ k) (_hM : 3 * k ≤ M) {V : Type*}
    (X : Fin (k - 1) → Finset V) (Mid : Fin (M - 2 * (k - 1)) → Finset V)
    (Y : Fin (k - 1) → Finset V) (z : Fin M) : Finset V :=
  if h1 : z.1 < k - 1 then
    X ⟨z.1, h1⟩
  else if _h2 : M - (k - 1) ≤ z.1 then
    Y ⟨z.1 - (M - (k - 1)), by omega⟩
  else
    Mid ⟨z.1 - (k - 1), by omega⟩

/-- Pointwise formula for `ccAssembleParts hk hM X Mid Y z`. -/
@[grind =] lemma ccAssembleParts_apply {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M) {V : Type*}
    (X : Fin (k - 1) → Finset V) (Mid : Fin (M - 2 * (k - 1)) → Finset V)
    (Y : Fin (k - 1) → Finset V) (z : Fin M) :
    ccAssembleParts hk hM X Mid Y z =
      if h1 : z.1 < k - 1 then
        X ⟨z.1, h1⟩
      else if _h2 : M - (k - 1) ≤ z.1 then
        Y ⟨z.1 - (M - (k - 1)), by omega⟩
      else
        Mid ⟨z.1 - (k - 1), by omega⟩ :=
  rfl

/-- Standalone `(k - 1)`-face tuples in `∏ r : Fin (k - 1), X r` supported in `J.faces (k - 1)`. -/
def ccSupportedTuples {k : ℕ} {V : Type*} [DecidableEq V]
    (J : HypergraphComplex k V) (X : Fin (k - 1) → Finset V) : Finset (Fin (k - 1) → V) :=
  (Fintype.piFinset X).filter fun x ↦ univ.image x ∈ J.faces (k - 1) (Nat.sub_le k 1)

/-- Membership characterization for `ccSupportedTuples J X`. -/
@[simp, grind =] lemma mem_ccSupportedTuples {k : ℕ} {V : Type*} [DecidableEq V]
    {J : HypergraphComplex k V} {X : Fin (k - 1) → Finset V} {x : Fin (k - 1) → V} :
    x ∈ ccSupportedTuples J X ↔
      (∀ r : Fin (k - 1), x r ∈ X r) ∧ univ.image x ∈ J.faces (k - 1) (Nat.sub_le k 1) := by
  simp [ccSupportedTuples]

private lemma ccTupleAt_subpart_eq_supported {k M : ℕ} (_hk : 3 ≤ k)
    {emb : Fin (k - 1) → Fin M} (hinj : Function.Injective emb)
    {V : Type*} [DecidableEq V] (J : HypergraphComplex k V)
    {Q : Fin M → Finset V} (hQ_disj : Pairwise fun z₁ z₂ ↦ Disjoint (Q z₁) (Q z₂)) :
    ccTupleAt emb (subpartComplex J Q) Q = ccSupportedTuples J (fun r ↦ Q (emb r)) := by
  ext x
  simp only [ccTupleAt_def, ccSupportedTuples, faces_subpartComplex, mem_filter,
    Fintype.mem_piFinset, mem_inter]
  refine and_congr_right fun hxQ ↦ and_iff_left ?_
  have hx_inj : Function.Injective x := by
    intro r₁ r₂ hEq
    by_contra hne
    exact Finset.disjoint_left.mp (hQ_disj (fun h ↦ hne (hinj h))) (hxQ r₁) (hEq ▸ hxQ r₂)
  refine (mem_faces_completePartite k Q (k - 1) (Nat.sub_le k 1)).mpr
    ⟨mem_powersetCard.mpr ⟨fun v hv ↦ ?_, ?_⟩, fun z ↦ ?_⟩
  · rcases mem_image.mp hv with ⟨r, _, rfl⟩
    exact mem_biUnion.mpr ⟨emb r, mem_univ _, hxQ r⟩
  · rw [card_image_of_injective _ hx_inj, card_univ, Fintype.card_fin]
  · by_cases hz : ∃ r : Fin (k - 1), emb r = z
    · rcases hz with ⟨r₀, rfl⟩
      have hsub : univ.image x ∩ Q (emb r₀) ⊆ {x r₀} := by
        intro v hv
        obtain ⟨hvim, hvQ⟩ := mem_inter.mp hv
        rcases mem_image.mp hvim with ⟨r, _, rfl⟩
        by_cases hrr : r = r₀
        · subst hrr
          exact mem_singleton_self _
        · exact (Finset.disjoint_left.mp (hQ_disj (fun h ↦ hrr (hinj h))) (hxQ r) hvQ).elim
      exact (card_le_card hsub).trans (card_singleton _).le
    · have hdisj : Disjoint (univ.image x) (Q z) := by
        refine Finset.disjoint_left.mpr fun v hvim hvQz ↦ ?_
        rcases mem_image.mp hvim with ⟨r, _, rfl⟩
        have hne : emb r ≠ z := fun hEq ↦ hz ⟨r, hEq⟩
        exact Finset.disjoint_left.mp (hQ_disj hne) (hxQ r) hvQz
      rw [disjoint_iff_inter_eq_empty.mp hdisj, card_empty]
      omega

/-- `ccTupleStart` of `subpartComplex J (ccAssembleParts hk hM X Mid Y)` depends only on
`(J, X)`. -/
lemma ccTupleStart_subpart_assemble {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M)
    {V : Type*} [DecidableEq V] (J : HypergraphComplex k V)
    {X : Fin (k - 1) → Finset V} {Mid : Fin (M - 2 * (k - 1)) → Finset V}
    {Y : Fin (k - 1) → Finset V}
    (hdisj : Pairwise fun z₁ z₂ ↦ Disjoint (ccAssembleParts hk hM X Mid Y z₁)
      (ccAssembleParts hk hM X Mid Y z₂)) :
    ccTupleStart (by omega : k - 1 ≤ M) (subpartComplex J (ccAssembleParts hk hM X Mid Y))
      (ccAssembleParts hk hM X Mid Y) = ccSupportedTuples J X := by
  have hM1 : k - 1 ≤ M := by omega
  have hinj : Function.Injective (ccStartIdx hM1) :=
    fun _ _ hEq ↦ Fin.ext (by simpa [val_ccStartIdx] using congrArg Fin.val hEq)
  rw [ccTupleStart_def, ccTupleAt_subpart_eq_supported hk hinj J hdisj]
  have hfun : (fun r ↦ ccAssembleParts hk hM X Mid Y (ccStartIdx hM1 r)) = X := by
    funext r
    dsimp [ccAssembleParts, ccStartIdx_apply]
    simp only [r.2, ↓reduceDIte]
  rw [hfun]

/-- `ccTupleEnd` of `subpartComplex J (ccAssembleParts hk hM X Mid Y)` depends only on `(J, Y)`. -/
lemma ccTupleEnd_subpart_assemble {k M : ℕ} (hk : 3 ≤ k) (hM : 3 * k ≤ M)
    {V : Type*} [DecidableEq V] (J : HypergraphComplex k V)
    {X : Fin (k - 1) → Finset V} {Mid : Fin (M - 2 * (k - 1)) → Finset V}
    {Y : Fin (k - 1) → Finset V}
    (hdisj : Pairwise fun z₁ z₂ ↦ Disjoint (ccAssembleParts hk hM X Mid Y z₁)
      (ccAssembleParts hk hM X Mid Y z₂)) :
    ccTupleEnd (by omega : k - 1 ≤ M) (subpartComplex J (ccAssembleParts hk hM X Mid Y))
      (ccAssembleParts hk hM X Mid Y) = ccSupportedTuples J Y := by
  have hM1 : k - 1 ≤ M := by omega
  have hinj : Function.Injective (ccEndIdx hM1) := by
    intro u₁ u₂ hEq
    have hv : (ccEndIdx hM1 u₁).1 = (ccEndIdx hM1 u₂).1 := congrArg Fin.val hEq
    dsimp [val_ccEndIdx] at hv
    exact Fin.ext (by omega)
  rw [ccTupleEnd_def, ccTupleAt_subpart_eq_supported hk hinj J hdisj]
  have hfun : (fun r ↦ ccAssembleParts hk hM X Mid Y (ccEndIdx hM1 r)) = Y := by
    funext r
    dsimp [ccAssembleParts, ccEndIdx_apply]
    have hn1 : ¬ (M - (k - 1) + r.1 < k - 1) := by omega
    have hge2 : M - (k - 1) ≤ M - (k - 1) + r.1 := by omega
    simp only [hn1, hge2, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only
    omega
  rw [hfun]

/-- **Multi-pool disjoint subpart extraction**: given pairwise-disjoint host clusters `P`, per-pool
subsets `Pool p i ⊆ P i` pairwise disjoint across `p`, a forbidden vertex set `Used`, and a request
map `req : Fin A → Fin P_num × Fin t` whose fiber multiplicity at every requested `(p, i)` satisfies
`mult * n_step ≤ #(Pool p i \ Used)`, there exist pairwise-disjoint subsets `Q : Fin A → Finset V`
of exact cardinality `n_step` with `Q z ⊆ Pool (req z).1 (req z).2 \ Used`. -/
theorem exists_draw_subparts {t P_num A n_step : ℕ} {V : Type*} [DecidableEq V]
    {P : Fin t → Finset V} (hP_disj : Pairwise fun i₁ i₂ : Fin t ↦ Disjoint (P i₁) (P i₂))
    {Pool : Fin P_num → Fin t → Finset V}
    (hPool_sub : ∀ (p : Fin P_num) (i : Fin t), Pool p i ⊆ P i)
    (hPool_disj : ∀ i : Fin t, Pairwise fun p₁ p₂ : Fin P_num ↦ Disjoint (Pool p₁ i) (Pool p₂ i))
    (Used : Finset V) (req : Fin A → Fin P_num × Fin t)
    (hcap : ∀ z : Fin A,
      #((univ : Finset (Fin A)).filter (fun z' ↦ req z' = req z)) * n_step ≤
        #(Pool (req z).1 (req z).2 \ Used)) :
    ∃ Q : Fin A → Finset V,
      (∀ z : Fin A, Q z ⊆ Pool (req z).1 (req z).2 \ Used) ∧
      (∀ z : Fin A, #(Q z) = n_step) ∧
      Pairwise (fun z₁ z₂ : Fin A ↦ Disjoint (Q z₁) (Q z₂)) := by
  classical
  have hex_pi : ∀ q : Fin P_num × Fin t, ∃ f : Fin A → Finset V,
      (∀ z ∈ (univ : Finset (Fin A)).filter (fun z' ↦ req z' = q),
        f z ⊆ Pool q.1 q.2 \ Used ∧ #(f z) = n_step) ∧
      (((((univ : Finset (Fin A)).filter (fun z' ↦ req z' = q)) : Finset (Fin A)) :
        Set (Fin A)).PairwiseDisjoint f) := by
    intro q
    let F_q := (univ : Finset (Fin A)).filter (fun z' ↦ req z' = q)
    have hsum_le : ∑ _z ∈ F_q, n_step ≤ #(Pool q.1 q.2 \ Used) := by
      rw [sum_const, smul_eq_mul]
      by_cases hne : F_q.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        have hq : req z₀ = q := (mem_filter.mp hz₀).2
        subst hq
        exact hcap z₀
      · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, zero_mul]
        exact Nat.zero_le _
    obtain ⟨f, hf_mem, _, hf_disj⟩ :=
      exists_pairwiseDisjoint_subsets_of_sum_le F_q (fun _ ↦ n_step) (Pool q.1 q.2 \ Used) hsum_le
    exact ⟨f, hf_mem, hf_disj⟩
  choose f_pi hf_pi using hex_pi
  let Q : Fin A → Finset V := fun z ↦ f_pi (req z) z
  refine ⟨Q, fun z ↦ ?_, fun z ↦ ?_, fun z₁ z₂ hne ↦ ?_⟩
  · exact ((hf_pi (req z)).1 z (mem_filter.mpr ⟨mem_univ z, rfl⟩)).1
  · exact ((hf_pi (req z)).1 z (mem_filter.mpr ⟨mem_univ z, rfl⟩)).2
  · by_cases hreq : req z₁ = req z₂
    · dsimp [Q]
      rw [hreq]
      exact (hf_pi (req z₂)).2
        (mem_filter.mpr ⟨mem_univ z₁, hreq⟩)
        (mem_filter.mpr ⟨mem_univ z₂, rfl⟩) hne
    · have hsub1 : Q z₁ ⊆ Pool (req z₁).1 (req z₁).2 :=
        (((hf_pi (req z₁)).1 z₁ (mem_filter.mpr ⟨mem_univ z₁, rfl⟩)).1).trans sdiff_subset
      have hsub2 : Q z₂ ⊆ Pool (req z₂).1 (req z₂).2 :=
        (((hf_pi (req z₂)).1 z₂ (mem_filter.mpr ⟨mem_univ z₂, rfl⟩)).1).trans sdiff_subset
      refine Disjoint.mono hsub1 hsub2 ?_
      by_cases hi : (req z₁).2 = (req z₂).2
      · have hp : (req z₁).1 ≠ (req z₂).1 := fun hp_eq ↦ hreq (Prod.ext hp_eq hi)
        rw [hi]
        exact hPool_disj (req z₂).2 hp
      · exact Disjoint.mono (hPool_sub _ _) (hPool_sub _ _) (hP_disj hi)

end SubpartAssembly

end Combinatorics
