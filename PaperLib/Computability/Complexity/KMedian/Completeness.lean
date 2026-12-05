module

public import PaperLib.Computability.Complexity.KMedian.Basic
public import PaperLib.Computability.Complexity.SetCover

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.RazSafra
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Unconditional $\mathrm{NP}$-Completeness of Finite Metric $k$-Median

Constructs the $(0, 1, 2, 3)$ bipartite metric reduction from Set Cover
(`PaperLib.Computability.setCoverDist`, `PaperLib.Computability.setCoverMetricKMedian`,
`PaperLib.Computability.setCoverToKMedian`), proves exact membership equivalence
(`PaperLib.Computability.setCoverToKMedian_mem_iff`) and polynomial-time computability
(`PaperLib.Computability.computableInPolyTime_setCoverToKMedian`), derives unconditional
$\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness of `PaperLib.Computability.kMedianLanguage`
(`PaperLib.Computability.kMedianLanguage_isNPHard`,
`PaperLib.Computability.kMedianLanguage_isNPComplete`,
`PaperLib.Computability.inP_kMedianLanguage_iff_eq`) under standard Lean axioms, and provides
concrete non-vacuity and hypothesis-sharpness witnesses.

## Main declarations

- **$(0, 1, 2, 3)$ bipartite metric & Karp reduction from Set Cover**:
  `PaperLib.Computability.setCoverDist`, `PaperLib.Computability.setCoverMetricKMedian`,
  `PaperLib.Computability.setCoverToKMedian`, `PaperLib.Computability.setCoverToKMedian_mem_iff`,
  `PaperLib.Computability.computableInPolyTime_setCoverToKMedian`,
  `PaperLib.Computability.polyTimeManyOneReducible_setCover_kMedian`.
- **Unconditional $\mathrm{NP}$-hardness & $\mathrm{NP}$-completeness**:
  `PaperLib.Computability.polyTimeManyOneReducible_threeSAT_kMedian`,
  `PaperLib.Computability.kMedianLanguage_isNPHard`,
  `PaperLib.Computability.kMedianLanguage_isNPComplete`,
  `PaperLib.Computability.inP_kMedianLanguage_iff_eq`.
- **Base-case & hypothesis-sharpness witnesses**:
  `PaperLib.Computability.witnessInstanceKMedian`, `PaperLib.Computability.yesWitnessKMedian`,
  `PaperLib.Computability.noWitnessKMedian`, `PaperLib.Computability.oversizedKWitnessKMedian`,
  `PaperLib.Computability.yesWitnessKMedian_mem`, `PaperLib.Computability.noWitnessKMedian_not_mem`,
  `PaperLib.Computability.oversizedKWitnessKMedian_le_and_not_mem`,
  `PaperLib.Computability.exists_mem_and_not_mem_kMedianLanguage`,
  `PaperLib.Computability.witnessInstanceKMedian_toMetricSpace_dist`.
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### Section 4: Karp Reduction from Set Cover and Unconditional $\mathrm{NP}$-Completeness -/

/-- Bipartite $(0, 1, 2, 3)$ metric distance induced by a `SetCoverInstance`: `0` on the
diagonal, `2` between distinct points on the same side, `1` between a client `v` and an
incident set `j` (`v ∈ H.sets j`), and `3` otherwise. -/
@[expose]
noncomputable def setCoverDist (H : SetCoverInstance)
    (x y : Fin (H.numElems + H.numSets)) : ℕ :=
  let _ := Classical.decPred (fun p : Fin H.numElems × Fin H.numSets ↦ p.1 ∈ H.sets p.2)
  if x = y then 0
  else if _ : x.1 < H.numElems ∧ y.1 < H.numElems then 2
  else if _ : H.numElems ≤ x.1 ∧ H.numElems ≤ y.1 then 2
  else if hx : x.1 < H.numElems then
    if ⟨x.1, hx⟩ ∈ H.sets ⟨y.1 - H.numElems, by have := y.2; omega⟩ then 1 else 3
  else
    have hy : y.1 < H.numElems := by omega
    if ⟨y.1, hy⟩ ∈ H.sets ⟨x.1 - H.numElems, by have := x.2; omega⟩ then 1 else 3

private lemma setCoverDist_le_three (H : SetCoverInstance)
    (x y : Fin (H.numElems + H.numSets)) : setCoverDist H x y ≤ 3 := by
  dsimp only [setCoverDist]; split_ifs <;> omega

private lemma one_le_setCoverDist_of_ne (H : SetCoverInstance)
    {x y : Fin (H.numElems + H.numSets)} (hne : x ≠ y) : 1 ≤ setCoverDist H x y := by
  dsimp only [setCoverDist]; split_ifs <;> omega

private lemma setCoverDist_opposite_of_eq_one (H : SetCoverInstance)
    {x y : Fin (H.numElems + H.numSets)} (h : setCoverDist H x y = 1) :
    (x.1 < H.numElems ∧ H.numElems ≤ y.1) ∨ (H.numElems ≤ x.1 ∧ y.1 < H.numElems) := by
  dsimp only [setCoverDist] at h
  split_ifs at h <;> omega

/-- Canonical `KMedianInstance` induced by a `SetCoverInstance` via the $(0, 1, 2, 3)$
bipartite metric `setCoverDist`. -/
@[expose]
noncomputable def setCoverMetricKMedian (H : SetCoverInstance) : KMedianInstance where
  numClients := H.numElems
  numFacilities := H.numSets
  dist := setCoverDist H
  dist_self x := by simp [setCoverDist]
  dist_eq_zero x y h := by
    by_contra hne
    have h1 := one_le_setCoverDist_of_ne H hne
    omega
  dist_comm x y := by
    classical
    dsimp only [setCoverDist]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [hxy, hyx, ↓reduceIte]
      by_cases hx : x.1 < H.numElems <;> by_cases hy : y.1 < H.numElems
      · simp [hx, hy]
      · have hy_ge : H.numElems ≤ y.1 := Nat.le_of_not_lt hy
        simp [hx, hy, show ¬ (H.numElems ≤ x.1 ∧ H.numElems ≤ y.1) by omega]
      · have hx_ge : H.numElems ≤ x.1 := Nat.le_of_not_lt hx
        simp [hx, hy, show ¬ (H.numElems ≤ x.1 ∧ H.numElems ≤ y.1) by omega]
      · have hx_ge : H.numElems ≤ x.1 := Nat.le_of_not_lt hx
        have hy_ge : H.numElems ≤ y.1 := Nat.le_of_not_lt hy
        simp [hx, hy, hx_ge, hy_ge]
  dist_triangle x y z := by
    by_cases hxz : x = z
    · subst hxz; simp [setCoverDist]
    · by_cases hxy : x = y
      · subst hxy; simp [setCoverDist]
      · by_cases hyz : y = z
        · subst hyz; simp [setCoverDist]
        · have h1 := one_le_setCoverDist_of_ne H hxy
          have h2 := one_le_setCoverDist_of_ne H hyz
          have h3 := setCoverDist_le_three H x z
          by_cases hboth : setCoverDist H x y = 1 ∧ setCoverDist H y z = 1
          · have hopp1 := setCoverDist_opposite_of_eq_one H hboth.1
            have hopp2 := setCoverDist_opposite_of_eq_one H hboth.2
            have hsame : (x.1 < H.numElems ∧ z.1 < H.numElems) ∨
                (H.numElems ≤ x.1 ∧ H.numElems ≤ z.1) := by omega
            have hxz_val : setCoverDist H x z = 2 := by
              dsimp only [setCoverDist]
              rcases hsame with ⟨hxa, hza⟩ | ⟨hxa, hza⟩
              · simp [hxz, hxa, hza]
              · simp [hxz, show ¬ (x.1 < H.numElems ∧ z.1 < H.numElems) by omega, hxa, hza]
            omega
          · omega

@[simp, grind =]
lemma setCoverMetricKMedian_numClients (H : SetCoverInstance) :
    (setCoverMetricKMedian H).numClients = H.numElems := rfl

@[simp, grind =]
lemma setCoverMetricKMedian_numFacilities (H : SetCoverInstance) :
    (setCoverMetricKMedian H).numFacilities = H.numSets := rfl

@[simp, grind =]
lemma setCoverMetricKMedian_dist (H : SetCoverInstance)
    (x y : Fin (H.numElems + H.numSets)) :
    (setCoverMetricKMedian H).dist x y = setCoverDist H x y := rfl

private lemma setCoverMetricKMedian_dist_client_facility (H : SetCoverInstance)
    (v : Fin H.numElems) (j : Fin H.numSets) :
    (setCoverMetricKMedian H).dist
      ((setCoverMetricKMedian H).clientPt v)
      ((setCoverMetricKMedian H).facilityPt j) =
      let _ := Classical.decPred (fun p : Fin H.numElems × Fin H.numSets ↦ p.1 ∈ H.sets p.2)
      if v ∈ H.sets j then 1 else 3 := by
  classical
  let c : Fin (H.numElems + H.numSets) := (setCoverMetricKMedian H).clientPt v
  let f : Fin (H.numElems + H.numSets) := (setCoverMetricKMedian H).facilityPt j
  have hne : c ≠ f := (setCoverMetricKMedian H).clientPt_ne_facilityPt v j
  have hc : c.1 = v.1 := rfl
  have hf : f.1 = H.numElems + j.1 := rfl
  change setCoverDist H c f = _
  dsimp only [setCoverDist]
  have hf_not_lt : ¬ (f.1 < H.numElems) := by omega
  have h3 : ¬ (H.numElems ≤ c.1 ∧ H.numElems ≤ f.1) := by omega
  have h4 : c.1 < H.numElems := by omega
  simp only [hne, hf_not_lt, h3, h4, and_false, ↓reduceIte, ↓reduceDIte]
  have hc_eq : (⟨c.1, h4⟩ : Fin H.numElems) = v := Fin.ext rfl
  have hf_eq : (⟨f.1 - H.numElems, by omega⟩ : Fin H.numSets) = j :=
    Fin.ext (by dsimp only; omega)
  rw [hc_eq, hf_eq]

/-- Karp reduction from `SetCoverDecisionInstance` to `KMedianDecisionInstance` using the
$(0, 1, 2, 3)$ bipartite metric on clients `Fin q.1.numElems` and facilities `Fin q.1.numSets`. -/
@[expose]
noncomputable def setCoverToKMedian (q : SetCoverDecisionInstance) : KMedianDecisionInstance :=
  if q.1.numElems = 0 then ((KMedianInstance.discrete 0 1, 1), 0)
  else if q.2 = 0 ∨ q.1.numSets = 0 then ((KMedianInstance.discrete 1 1, 1), 0)
  else ((setCoverMetricKMedian q.1, min q.2 q.1.numSets), q.1.numElems)

lemma setCoverToKMedian_def (q : SetCoverDecisionInstance) :
    setCoverToKMedian q =
      if q.1.numElems = 0 then ((KMedianInstance.discrete 0 1, 1), 0)
      else if q.2 = 0 ∨ q.1.numSets = 0 then ((KMedianInstance.discrete 1 1, 1), 0)
      else ((setCoverMetricKMedian q.1, min q.2 q.1.numSets), q.1.numElems) := rfl

private lemma discrete_0_1_mem : ((KMedianInstance.discrete 0 1, 1), 0) ∈ kMedianLanguage := by
  rw [mem_kMedianLanguage_iff]
  have h0F : 0 < (KMedianInstance.discrete 0 1).numFacilities := Nat.zero_lt_one
  refine ⟨{⟨0, h0F⟩}, Finset.singleton_nonempty _,
    (Finset.card_singleton _), ?_⟩
  rw [KMedianInstance.totalCost_def]
  change ∑ i : Fin 0, _ ≤ 0
  simp only [Finset.univ_eq_empty]
  exact Nat.zero_le 0

private lemma discrete_1_1_not_mem : ((KMedianInstance.discrete 1 1, 1), 0) ∉ kMedianLanguage := by
  rw [mem_kMedianLanguage_iff]
  have h0C : 0 < (KMedianInstance.discrete 1 1).numClients := Nat.zero_lt_one
  rintro ⟨S, hSne, _, hcost⟩
  have h1 : 1 ≤ (KMedianInstance.discrete 1 1).clientDist S ⟨0, h0C⟩ :=
    (KMedianInstance.discrete 1 1).one_le_clientDist_of_nonempty ⟨0, h0C⟩ hSne
  have huniv : (Finset.univ : Finset (Fin (KMedianInstance.discrete 1 1).numClients)) =
      {⟨0, h0C⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
    have hi1 : i.1 < 1 := i.2
    omega
  rw [KMedianInstance.totalCost_def, huniv, Finset.sum_singleton] at hcost
  dsimp only at hcost
  omega

/-- Exact soundness and completeness of the polynomial-time Karp reduction from `setCoverLanguage`
to `kMedianLanguage`. -/
theorem setCoverToKMedian_mem_iff (q : SetCoverDecisionInstance) :
    setCoverToKMedian q ∈ kMedianLanguage ↔ q ∈ setCoverLanguage := by
  classical
  rcases q with ⟨H, B⟩
  rw [setCoverToKMedian_def]
  by_cases hn0 : H.numElems = 0
  · simp only [hn0, ↓reduceIte, mem_setCoverLanguage_iff]
    exact ⟨fun _ ↦ ⟨∅, fun v ↦ Fin.elim0 (hn0 ▸ v), by simp⟩, fun _ ↦ discrete_0_1_mem⟩
  · have hn_pos : 1 ≤ H.numElems := Nat.pos_of_ne_zero hn0
    by_cases hdeg : B = 0 ∨ H.numSets = 0
    · simp only [hn0, ↓reduceIte, hdeg, mem_setCoverLanguage_iff]
      refine ⟨fun h ↦ False.elim (discrete_1_1_not_mem h), ?_⟩
      rintro ⟨C, hC, hCcard⟩
      obtain ⟨j, hjC, _⟩ := hC ⟨0, hn_pos⟩
      rcases hdeg with rfl | hm0
      · have hz : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCcard)
        rw [hz] at hjC; exact (Finset.notMem_empty j hjC).elim
      · exact Fin.elim0 (hm0 ▸ j)
    · have hB_pos : 1 ≤ B := Nat.pos_of_ne_zero fun h ↦ hdeg (Or.inl h)
      have hm_pos : 1 ≤ H.numSets := Nat.pos_of_ne_zero fun h ↦ hdeg (Or.inr h)
      simp only [hn0, ↓reduceIte, hdeg]
      let I := setCoverMetricKMedian H
      let k' := min B H.numSets
      rw [mem_kMedianLanguage_iff_le (le_min hB_pos hm_pos) (min_le_right B H.numSets),
        mem_setCoverLanguage_iff]
      constructor
      · rintro ⟨S, hSne, hScard, hcost⟩
        refine ⟨S, fun v ↦ ?_, hScard.trans (min_le_left B H.numSets)⟩
        have hle1 : I.clientDist S v ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ I.clientDist S v := by omega
          have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin H.numElems))
            (fun u ↦ I.clientDist S u) (Finset.mem_univ v)
          have hrest : ∑ u ∈ Finset.univ.erase v, 1 ≤
              ∑ u ∈ Finset.univ.erase v, I.clientDist S u :=
            Finset.sum_le_sum fun u _ ↦ I.one_le_clientDist_of_nonempty u hSne
          have hcard_er :
              (Finset.univ.erase v : Finset (Fin H.numElems)).card = H.numElems - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
          simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard_er] at hrest
          change ∑ u : Fin H.numElems, I.clientDist S u ≤ H.numElems at hcost
          omega
        obtain ⟨j, hjS, hjEq⟩ := (setCoverMetricKMedian H).exists_mem_clientDist_eq v hSne
        let v' : Fin H.numElems := v
        let j' : Fin H.numSets := j
        have hd := setCoverMetricKMedian_dist_client_facility H v' j'
        change (setCoverMetricKMedian H).clientDist S v' =
          (setCoverMetricKMedian H).dist ((setCoverMetricKMedian H).clientPt v')
            ((setCoverMetricKMedian H).facilityPt j') at hjEq
        rw [hd] at hjEq
        by_cases hvj : v' ∈ H.sets j'
        · exact ⟨j, hjS, hvj⟩
        · have h3 : (setCoverMetricKMedian H).clientDist S v' = 3 :=
            hjEq.trans (ite_eq_right_iff.mpr fun h ↦ (hvj h).elim)
          dsimp only [v'] at h3
          dsimp only [I] at hle1
          omega
      · rintro ⟨C, hC, hCcard⟩
        dsimp only at hC hCcard
        obtain ⟨j₀, hj₀C, _⟩ := hC ⟨0, hn_pos⟩
        have hC_le_m : C.card ≤ H.numSets := (Finset.card_le_univ C).trans_eq (Fintype.card_fin _)
        let C' : Finset (Fin (setCoverMetricKMedian H).numFacilities) := C
        refine ⟨C', ⟨j₀, hj₀C⟩, le_min hCcard hC_le_m, ?_⟩
        rw [KMedianInstance.totalCost_def]
        calc ∑ v : Fin H.numElems, (setCoverMetricKMedian H).clientDist C' v
            ≤ ∑ _ : Fin H.numElems, 1 := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              obtain ⟨j, hjC, hvj⟩ := hC v
              have hjC' : j ∈ C' := hjC
              have hle := (setCoverMetricKMedian H).clientDist_le_of_mem v hjC'
              have hdist := setCoverMetricKMedian_dist_client_facility H v j
              simp [hvj] at hdist
              change (setCoverMetricKMedian H).clientDist C' v ≤ 1; omega
          _ = H.numElems := by simp

private lemma flatMap_finRange_eq_range_km {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range_km {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]
  exact List.map_congr_left fun i _ ↦ h i

private lemma discrete_0_1_width : (KMedianInstance.discrete 0 1).width = 1 := by decide

private lemma discrete_0_1_distBits : (KMedianInstance.discrete 0 1).distBits = [false] := by decide

private lemma discrete_1_1_width : (KMedianInstance.discrete 1 1).width = 2 := by decide

private lemma discrete_1_1_distBits :
    (KMedianInstance.discrete 1 1).distBits =
      [false, false, true, false, true, false, false, false] := by decide

private lemma setCoverMetricKMedian_width_eq (H : SetCoverInstance)
    (hn : 1 ≤ H.numElems) (hm : 1 ≤ H.numSets) :
    (setCoverMetricKMedian H).width =
      if (List.range H.numElems).any (fun v ↦ (List.range H.numSets).any (fun j ↦
          !(decide (j < H.numSets) && (decide (v < H.numElems) &&
            (setCoverBits H).getD (j * H.numElems + v) false)))) then 4
      else if decide (2 ≤ H.numElems) || decide (2 ≤ H.numSets) then 3 else 2 := by
  classical
  let I := setCoverMetricKMedian H
  let hasNonMem : Bool := (List.range H.numElems).any fun v ↦ (List.range H.numSets).any fun j ↦
    !(decide (j < H.numSets) && (decide (v < H.numElems) &&
      (setCoverBits H).getD (j * H.numElems + v) false))
  have hnonmem_iff :
      hasNonMem = true ↔ ∃ (v : Fin H.numElems) (j : Fin H.numSets), v ∉ H.sets j := by
    simp only [hasNonMem, List.any_eq_true, List.mem_range, Bool.not_eq_true',
      Bool.and_eq_false_eq_eq_false_or_eq_false, decide_eq_false_iff_not]
    constructor
    · rintro ⟨v, hv, j, hj, h⟩
      rcases h with h1 | h2 | h3
      · exact (h1 hj).elim
      · exact (h2 hv).elim
      · rw [setCoverBits_getD_entry H ⟨j, hj⟩ ⟨v, hv⟩] at h3
        exact ⟨⟨v, hv⟩, ⟨j, hj⟩, of_decide_eq_false h3⟩
    · rintro ⟨v, j, hnot⟩
      refine ⟨v.1, v.2, j.1, j.2, Or.inr (Or.inr ?_)⟩
      rw [setCoverBits_getD_entry H j v]
      exact decide_eq_false hnot
  have hsup_le_3 : (Finset.univ.sup fun p : Fin (H.numElems + H.numSets) ×
      Fin (H.numElems + H.numSets) ↦ I.dist p.1 p.2) ≤ 3 :=
    Finset.sup_le fun p _ ↦ setCoverDist_le_three H p.1 p.2
  change I.width = if hasNonMem = true then 4 else
    if (decide (2 ≤ H.numElems) || decide (2 ≤ H.numSets)) = true then 3 else 2
  by_cases hnm : hasNonMem = true
  · obtain ⟨v, j, hnot⟩ := hnonmem_iff.mp hnm
    have hdist3 : I.dist (I.clientPt v) (I.facilityPt j) = 3 := by
      have hd := setCoverMetricKMedian_dist_client_facility H v j
      change I.dist (I.clientPt v) (I.facilityPt j) = _ at hd
      simpa [hnot] using hd
    have hge3 : 3 ≤ Finset.univ.sup fun p : Fin (H.numElems + H.numSets) ×
        Fin (H.numElems + H.numSets) ↦ I.dist p.1 p.2 := by
      rw [← hdist3]
      exact Finset.le_sup
        (f := fun p : Fin (H.numElems + H.numSets) × Fin (H.numElems + H.numSets) ↦
          I.dist p.1 p.2)
        (Finset.mem_univ (I.clientPt v, I.facilityPt j))
    simp only [hnm, ↓reduceIte]
    rw [KMedianInstance.width_def]
    change 1 + Finset.univ.sup _ = 1 + 3
    congr 1
    exact le_antisymm hsup_le_3 hge3
  · have hnm_f : hasNonMem = false := Bool.eq_false_iff.mpr hnm
    have hall : ∀ (v : Fin H.numElems) (j : Fin H.numSets), v ∈ H.sets j := fun v j ↦ by
      by_contra hnot; exact hnm (hnonmem_iff.mpr ⟨v, j, hnot⟩)
    simp only [hnm, Bool.false_eq_true, ↓reduceIte]
    by_cases htwo : (decide (2 ≤ H.numElems) || decide (2 ≤ H.numSets)) = true
    · simp only [htwo, ↓reduceIte]
      have hle2 : ∀ x y : Fin (H.numElems + H.numSets), I.dist x y ≤ 2 := fun x y ↦ by
        change setCoverDist H x y ≤ 2; dsimp only [setCoverDist]
        split_ifs with h1 h2 h3 h4 hmem1 hmem2 <;> try omega
        · exfalso; exact hmem1 (hall ⟨x.1, h4⟩ ⟨y.1 - H.numElems, by have := y.2; omega⟩)
        · have hy : y.1 < H.numElems := by omega
          exfalso; exact hmem2 (hall ⟨y.1, hy⟩ ⟨x.1 - H.numElems, by have := x.2; omega⟩)
      have hsup_le_2 : (Finset.univ.sup fun p : Fin (H.numElems + H.numSets) ×
          Fin (H.numElems + H.numSets) ↦ I.dist p.1 p.2) ≤ 2 :=
        Finset.sup_le fun p _ ↦ hle2 p.1 p.2
      have hge2 : 2 ≤ Finset.univ.sup fun p : Fin (H.numElems + H.numSets) ×
          Fin (H.numElems + H.numSets) ↦ I.dist p.1 p.2 := by
        rcases Bool.or_eq_true _ _ |>.mp htwo with hn2 | hm2
        · have hn2' : 2 ≤ H.numElems := of_decide_eq_true hn2
          let v0 : Fin H.numElems := ⟨0, by omega⟩
          let v1 : Fin H.numElems := ⟨1, by omega⟩
          let c0 : Fin (H.numElems + H.numSets) := (setCoverMetricKMedian H).clientPt v0
          let c1 : Fin (H.numElems + H.numSets) := (setCoverMetricKMedian H).clientPt v1
          have hc0_val : c0.1 = 0 := (setCoverMetricKMedian H).clientPt_val v0
          have hc1_val : c1.1 = 1 := (setCoverMetricKMedian H).clientPt_val v1
          have hne : c0 ≠ c1 := fun h ↦ by have hv := congrArg Fin.val h; omega
          have hc01 : I.dist c0 c1 = 2 := by
            change setCoverDist H c0 c1 = 2; dsimp only [setCoverDist]
            split_ifs <;> simp_all [c0, c1] <;> omega
          rw [← hc01]
          exact Finset.le_sup (f := fun p : Fin (H.numElems + H.numSets) ×
            Fin (H.numElems + H.numSets) ↦ I.dist p.1 p.2) (Finset.mem_univ (c0, c1))
        · have hm2' : 2 ≤ H.numSets := of_decide_eq_true hm2
          let j0 : Fin H.numSets := ⟨0, by omega⟩
          let j1 : Fin H.numSets := ⟨1, by omega⟩
          let f0 : Fin (H.numElems + H.numSets) := (setCoverMetricKMedian H).facilityPt j0
          let f1 : Fin (H.numElems + H.numSets) := (setCoverMetricKMedian H).facilityPt j1
          have hf0_val : f0.1 = H.numElems + 0 := (setCoverMetricKMedian H).facilityPt_val j0
          have hf1_val : f1.1 = H.numElems + 1 := (setCoverMetricKMedian H).facilityPt_val j1
          have hne : f0 ≠ f1 := fun h ↦ by have hv := congrArg Fin.val h; omega
          have hf01 : I.dist f0 f1 = 2 := by
            change setCoverDist H f0 f1 = 2; dsimp only [setCoverDist]
            split_ifs <;> simp_all [f0, f1] <;> omega
          rw [← hf01]
          exact Finset.le_sup (f := fun p : Fin (H.numElems + H.numSets) ×
            Fin (H.numElems + H.numSets) ↦ I.dist p.1 p.2) (Finset.mem_univ (f0, f1))
      rw [KMedianInstance.width_def]
      change 1 + Finset.univ.sup _ = 1 + 2
      congr 1
      exact le_antisymm hsup_le_2 hge2
    · simp only [htwo, Bool.false_eq_true, ↓reduceIte]
      have hn1 : H.numElems = 1 := by
        have hlt : ¬ (2 ≤ H.numElems) := fun h ↦ htwo (by simp [h]); omega
      have hm1 : H.numSets = 1 := by
        have hlt : ¬ (2 ≤ H.numSets) := fun h ↦ htwo (by simp [h]); omega
      have hle1 : ∀ x y : Fin (H.numElems + H.numSets), I.dist x y ≤ 1 := fun x y ↦ by
        change setCoverDist H x y ≤ 1; dsimp only [setCoverDist]
        split_ifs with h1 h2 h3 h4 hmem1 hmem2
        · omega
        · exfalso; apply h1; apply Fin.ext; have := x.2; have := y.2; omega
        · exfalso; apply h1; apply Fin.ext; have := x.2; have := y.2; omega
        · omega
        · exfalso; exact hmem1 (hall ⟨x.1, h4⟩ ⟨y.1 - H.numElems, by have := y.2; omega⟩)
        · omega
        · have hy : y.1 < H.numElems := by omega
          exfalso; exact hmem2 (hall ⟨y.1, hy⟩ ⟨x.1 - H.numElems, by have := x.2; omega⟩)
      have hsup_le_1 : (Finset.univ.sup fun p : Fin (H.numElems + H.numSets) ×
          Fin (H.numElems + H.numSets) ↦ I.dist p.1 p.2) ≤ 1 :=
        Finset.sup_le fun p _ ↦ hle1 p.1 p.2
      have hc0f0 : I.dist (I.clientPt ⟨0, hn⟩) (I.facilityPt ⟨0, hm⟩) = 1 := by
        have hd := setCoverMetricKMedian_dist_client_facility H ⟨0, hn⟩ ⟨0, hm⟩
        change I.dist (I.clientPt ⟨0, hn⟩) (I.facilityPt ⟨0, hm⟩) = _ at hd
        simpa [hall ⟨0, hn⟩ ⟨0, hm⟩] using hd
      have hge1 : 1 ≤ Finset.univ.sup fun p : Fin (H.numElems + H.numSets) ×
          Fin (H.numElems + H.numSets) ↦ I.dist p.1 p.2 := by
        rw [← hc0f0]
        exact Finset.le_sup (f := fun p : Fin (H.numElems + H.numSets) ×
          Fin (H.numElems + H.numSets) ↦ I.dist p.1 p.2)
          (Finset.mem_univ (I.clientPt ⟨0, hn⟩, I.facilityPt ⟨0, hm⟩))
      rw [KMedianInstance.width_def]
      change 1 + Finset.univ.sup _ = 1 + 1
      congr 1
      exact le_antisymm hsup_le_1 hge1

/-- `setCoverToKMedian` is computable in polynomial time from `encodeSetCoverDecision` to
`encodeKMedianDecision`. -/
theorem computableInPolyTime_setCoverToKMedian :
    ComputableInPolyTime encodeSetCoverDecision encodeKMedianDecision setCoverToKMedian := by
  let enc0 := encodeSetCoverDecision
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hH0 : ComputableInPolyTime enc0 encodeSetCover (fun q : SetCoverDecisionInstance ↦ q.1) :=
    computableInPolyTime_fst encodeSetCover unaryUnit
  have hB0 : ComputableInPolyTime enc0 unaryUnit (fun q : SetCoverDecisionInstance ↦ q.2) :=
    computableInPolyTime_snd encodeSetCover unaryUnit
  have hn0 := hH0.comp computableInPolyTime_numElems_setCover
  have hm0 := hH0.comp computableInPolyTime_numSets_setCover
  have hH_nm2 : ComputableInPolyTime enc2 encodeSetCover
      (fun u : (SetCoverDecisionInstance × ℕ) × ℕ ↦ u.1.1.1) :=
    ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst enc0 unaryUnit)).comp hH0
  have hv_nm2 : ComputableInPolyTime enc2 unaryUnit
      (fun u : (SetCoverDecisionInstance × ℕ) × ℕ ↦ u.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp (computableInPolyTime_snd enc0 unaryUnit)
  have hj_nm2 : ComputableInPolyTime enc2 unaryUnit
      (fun u : (SetCoverDecisionInstance × ℕ) × ℕ ↦ u.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hexJ_nm1 :=
    ((computableInPolyTime_fst enc0 unaryUnit).comp hm0).exists_lt
      (((hH_nm2.prodMk hj_nm2).prodMk hv_nm2).comp computableInPolyTime_mem_setCover).not
  have hhasNonMem0 := hn0.exists_lt hexJ_nm1
  have htwo0 :=
    (((computableInPolyTime_const enc0 unaryUnit 2).prodMk hn0).comp
      computableInPolyTime_le_unary).or
      (((computableInPolyTime_const enc0 unaryUnit 2).prodMk hm0).comp
        computableInPolyTime_le_unary)
  let widthFn : SetCoverDecisionInstance → ℕ := fun q ↦
    if (List.range q.1.numElems).any (fun v ↦ (List.range q.1.numSets).any (fun j ↦
        !(decide (j < q.1.numSets) && (decide (v < q.1.numElems) &&
          (setCoverBits q.1).getD (j * q.1.numElems + v) false)))) then 4
    else if decide (2 ≤ q.1.numElems) || decide (2 ≤ q.1.numSets) then 3 else 2
  have hwidth0 : ComputableInPolyTime enc0 unaryUnit widthFn :=
    (ComputableInPolyTime.ite hhasNonMem0 (computableInPolyTime_const enc0 unaryUnit 4)
      (ComputableInPolyTime.ite htwo0 (computableInPolyTime_const enc0 unaryUnit 3)
        (computableInPolyTime_const enc0 unaryUnit 2))).of_eq fun _ ↦ rfl
  have hq2 : ComputableInPolyTime enc2 enc0 (fun u : (SetCoverDecisionInstance × ℕ) × ℕ ↦ u.1.1) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp (computableInPolyTime_fst enc0 unaryUnit)
  have hH2 := hq2.comp hH0
  have hn2 := hq2.comp hn0
  have hx2 :
      ComputableInPolyTime enc2 unaryUnit (fun u : (SetCoverDecisionInstance × ℕ) × ℕ ↦ u.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp (computableInPolyTime_snd enc0 unaryUnit)
  have hy2 :
      ComputableInPolyTime enc2 unaryUnit (fun u : (SetCoverDecisionInstance × ℕ) × ℕ ↦ u.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hsamePt := (hx2.prodMk hy2).comp computableInPolyTime_eq_unary
  have hsameSide :=
    (((hx2.prodMk hn2).comp computableInPolyTime_lt_unary).and
      ((hy2.prodMk hn2).comp computableInPolyTime_lt_unary)).or
    (((hn2.prodMk hx2).comp computableInPolyTime_le_unary).and
      ((hn2.prodMk hy2).comp computableInPolyTime_le_unary))
  have hxlt := (hx2.prodMk hn2).comp computableInPolyTime_lt_unary
  have hv2 := ComputableInPolyTime.ite hxlt hx2 hy2
  have hj2 := ((ComputableInPolyTime.ite hxlt hy2 hx2).prodMk hn2).comp
    computableInPolyTime_sub_unary
  have hmem2 := ((hH2.prodMk hj2).prodMk hv2).comp computableInPolyTime_mem_setCover
  let dRawFn : (SetCoverDecisionInstance × ℕ) × ℕ → ℕ := fun u ↦
    let n := u.1.1.1.numElems
    let m := u.1.1.1.numSets
    let x := u.1.2
    let y := u.2
    if decide (x = y) then 0
    else if (decide (x < n) && decide (y < n)) || (decide (n ≤ x) && decide (n ≤ y)) then 2
    else
      let v := if decide (x < n) then x else y
      let j := (if decide (x < n) then y else x) - n
      if decide (j < m) && (decide (v < n) && (setCoverBits u.1.1.1).getD (j * n + v) false)
      then 1 else 3
  have hd_sc : ComputableInPolyTime enc2 unaryUnit dRawFn :=
    (ComputableInPolyTime.ite hsamePt (computableInPolyTime_const enc2 unaryUnit 0)
      (ComputableInPolyTime.ite hsameSide (computableInPolyTime_const enc2 unaryUnit 2)
        (ComputableInPolyTime.ite hmem2 (computableInPolyTime_const enc2 unaryUnit 1)
          (computableInPolyTime_const enc2 unaryUnit 3)))).of_eq fun _ ↦ rfl
  have hbit3 := ((computableInPolyTime_snd enc2 unaryUnit).prodMk
    ((computableInPolyTime_fst enc2 unaryUnit).comp hd_sc)).comp computableInPolyTime_lt_unary
  have hnm0 := (hn0.prodMk hm0).comp computableInPolyTime_add_unary
  let bitsFn : SetCoverDecisionInstance → List Bool := fun q ↦
    (List.range (q.1.numElems + q.1.numSets)).flatMap fun x ↦
      (List.range (q.1.numElems + q.1.numSets)).flatMap fun y ↦
        (List.range (widthFn q)).map fun r ↦ decide (r < dRawFn ((q, x), y))
  have hbits : ComputableInPolyTime enc0 (id : List Bool → List Bool) bitsFn :=
    (hnm0.build_flatMap_bool
      (((computableInPolyTime_fst enc0 unaryUnit).comp hnm0).build_flatMap_bool
        ((hq2.comp hwidth0).build_bool_list hbit3))).of_eq fun _ ↦ rfl
  have hk0 := ComputableInPolyTime.ite
    ((hB0.prodMk hm0).comp computableInPolyTime_le_unary) hB0 hm0
  let rawEnc :=
    encodeProdList
      (encodeProdList
        (encodeProdList (encodeProdList unaryUnit unaryUnit)
          (encodeProdList unaryUnit (id : List Bool → List Bool)))
        unaryUnit)
      unaryUnit
  let rawFun : SetCoverDecisionInstance →
      (((ℕ × ℕ) × (ℕ × List Bool)) × ℕ) × ℕ := fun q ↦
    if decide (q.1.numElems = 0) then ((((0, 1), (1, [false])), 1), 0)
    else if decide (q.2 = 0) || decide (q.1.numSets = 0) then
      ((((1, 1), (2, [false, false, true, false, true, false, false, false])), 1), 0)
    else
      ((((q.1.numElems, q.1.numSets), (widthFn q, bitsFn q)),
        if decide (q.2 ≤ q.1.numSets) then q.2 else q.1.numSets), q.1.numElems)
  have hbranch_main :
      ComputableInPolyTime enc0 rawEnc
        (fun q ↦ ((((q.1.numElems, q.1.numSets), (widthFn q, bitsFn q)),
          if decide (q.2 ≤ q.1.numSets) then q.2 else q.1.numSets), q.1.numElems)) :=
    ((((hn0.prodMk hm0).prodMk (hwidth0.prodMk hbits)).prodMk hk0).prodMk hn0).of_eq fun _ ↦ rfl
  have hcond_n0 := (hn0.prodMk (computableInPolyTime_const enc0 unaryUnit 0)).comp
    computableInPolyTime_eq_unary
  have hcond_deg :=
    ((hB0.prodMk (computableInPolyTime_const enc0 unaryUnit 0)).comp
      computableInPolyTime_eq_unary).or
      ((hm0.prodMk (computableInPolyTime_const enc0 unaryUnit 0)).comp
        computableInPolyTime_eq_unary)
  have hraw : ComputableInPolyTime enc0 rawEnc rawFun :=
    (ComputableInPolyTime.ite hcond_n0
      (computableInPolyTime_const enc0 rawEnc ((((0, 1), (1, [false])), 1), 0))
      (ComputableInPolyTime.ite hcond_deg
        (computableInPolyTime_const enc0 rawEnc
          ((((1, 1), (2, [false, false, true, false, true, false, false, false])), 1), 0))
        hbranch_main)).of_eq fun _ ↦ rfl
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun q ↦ ?_ }⟩
  have hout := M.outputsFun q
  have hraw_eq : ∀ p : KMedianDecisionInstance,
      encodeKMedianDecision p =
        rawEnc ((((p.1.1.numClients, p.1.1.numFacilities), (p.1.1.width, p.1.1.distBits)),
          p.1.2), p.2) := fun ⟨⟨I, k⟩, t⟩ ↦ by
    simp only [rawEnc, encodeKMedianDecision_def, encodeKMedian_def, encodeProdList_apply]
  have heq_enc : encodeKMedianDecision (setCoverToKMedian q) = rawEnc (rawFun q) := by
    rw [hraw_eq]
    apply congrArg rawEnc
    rw [setCoverToKMedian_def]
    dsimp only [rawFun]
    by_cases hn_z : q.1.numElems = 0
    · simp only [hn_z, decide_true, ↓reduceIte]
      change ((((0, 1), ((KMedianInstance.discrete 0 1).width,
          (KMedianInstance.discrete 0 1).distBits)), 1), 0) =
        ((((0, 1), (1, [false])), 1), 0)
      rw [discrete_0_1_width, discrete_0_1_distBits]
    · have hn_pos : 1 ≤ q.1.numElems := Nat.pos_of_ne_zero hn_z
      by_cases hdeg : q.2 = 0 ∨ q.1.numSets = 0
      · have hdegB : (decide (q.2 = 0) || decide (q.1.numSets = 0)) = true := by
          rcases hdeg with hB | hm
          · simp [hB]
          · simp [hm]
        simp only [hn_z, decide_false, Bool.false_eq_true, ↓reduceIte, hdeg, hdegB]
        change ((((1, 1), ((KMedianInstance.discrete 1 1).width,
            (KMedianInstance.discrete 1 1).distBits)), 1), 0) =
          ((((1, 1), (2, [false, false, true, false, true, false, false, false])), 1), 0)
        rw [discrete_1_1_width, discrete_1_1_distBits]
      · have hm_pos : 1 ≤ q.1.numSets := Nat.pos_of_ne_zero fun h ↦ hdeg (Or.inr h)
        have hdegB : (decide (q.2 = 0) || decide (q.1.numSets = 0)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨fun h ↦ hdeg (Or.inl h), fun h ↦ hdeg (Or.inr h)⟩
        simp only [hn_z, decide_false, Bool.false_eq_true, ↓reduceIte, hdeg, hdegB]
        let I := setCoverMetricKMedian q.1
        have hw_eq : I.width = widthFn q := setCoverMetricKMedian_width_eq q.1 hn_pos hm_pos
        have hmin_eq : min q.2 q.1.numSets =
            if decide (q.2 ≤ q.1.numSets) then q.2 else q.1.numSets := by
          by_cases hle : q.2 ≤ q.1.numSets <;> simp [hle, min_def]
        refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext hw_eq ?_)) hmin_eq) rfl
        change I.distBits = bitsFn q
        rw [KMedianInstance.distBits_def]
        dsimp only [bitsFn]
        refine flatMap_finRange_eq_range_km (q.1.numElems + q.1.numSets) _ _ fun x ↦ ?_
        refine flatMap_finRange_eq_range_km (q.1.numElems + q.1.numSets) _ _ fun y ↦ ?_
        rw [hw_eq]
        refine map_finRange_eq_range_km (widthFn q) _ _ fun r ↦ ?_
        congr 2
        classical
        change setCoverDist q.1 x y = dRawFn ((q, x.1), y.1)
        dsimp only [setCoverDist, dRawFn]
        by_cases hxy : x = y
        · simp [hxy]
        · have hne : x.1 ≠ y.1 := fun h ↦ hxy (Fin.ext h)
          simp only [hxy, hne, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hx : x.1 < q.1.numElems <;> by_cases hy : y.1 < q.1.numElems
          · simp [hx, hy]
          · have hy_ge : q.1.numElems ≤ y.1 := Nat.le_of_not_lt hy
            have hy_sub : y.1 - q.1.numElems < q.1.numSets := by have := y.2; omega
            have hnot_le : ¬ (q.1.numElems ≤ x.1) := by omega
            simp only [hx, hy, hy_ge, hy_sub, hnot_le, and_false, false_and, decide_true,
              decide_false, Bool.true_and, Bool.false_and, Bool.or_self, Bool.false_eq_true,
              ↓reduceDIte, ↓reduceIte]
            rw [setCoverBits_getD_entry q.1 ⟨y.1 - q.1.numElems, hy_sub⟩ ⟨x.1, hx⟩]
            by_cases hmem : ⟨x.1, hx⟩ ∈ q.1.sets ⟨y.1 - q.1.numElems, hy_sub⟩ <;> simp [hmem]
          · have hx_ge : q.1.numElems ≤ x.1 := Nat.le_of_not_lt hx
            have hx_sub : x.1 - q.1.numElems < q.1.numSets := by have := x.2; omega
            have hnot_le : ¬ (q.1.numElems ≤ y.1) := by omega
            simp only [hx, hy, hx_ge, hx_sub, hnot_le, false_and, and_false, decide_true,
              decide_false, Bool.true_and, Bool.false_and, Bool.or_self, Bool.false_eq_true,
              ↓reduceDIte, ↓reduceIte]
            rw [setCoverBits_getD_entry q.1 ⟨x.1 - q.1.numElems, hx_sub⟩ ⟨y.1, hy⟩]
            by_cases hmem : ⟨y.1, hy⟩ ∈ q.1.sets ⟨x.1 - q.1.numElems, hx_sub⟩ <;> simp [hmem]
          · have hx_ge : q.1.numElems ≤ x.1 := Nat.le_of_not_lt hx
            have hy_ge : q.1.numElems ≤ y.1 := Nat.le_of_not_lt hy
            simp [hx, hy, hx_ge, hy_ge]
  rw [heq_enc]
  exact hout

/-- Polynomial-time many-one reduction from `setCoverLanguage` to `kMedianLanguage`. -/
theorem polyTimeManyOneReducible_setCover_kMedian :
    PolyTimeManyOneReducible encodeSetCoverDecision encodeKMedianDecision
      setCoverLanguage kMedianLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨setCoverToKMedian, computableInPolyTime_setCoverToKMedian,
      fun q ↦ (setCoverToKMedian_mem_iff q).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `kMedianLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_kMedian :
    PolyTimeManyOneReducible encodeThreeSAT encodeKMedianDecision
      threeSATLanguage kMedianLanguage :=
  polyTimeManyOneReducible_threeSAT_setCover.trans polyTimeManyOneReducible_setCover_kMedian

/-- `kMedianLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeKMedianDecision`. -/
theorem kMedianLanguage_isNPHard : IsNPHard encodeKMedianDecision kMedianLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_kMedian

/-- `kMedianLanguage` is unconditionally $\mathrm{NP}$-complete under `encodeKMedianDecision`. -/
theorem kMedianLanguage_isNPComplete : IsNPComplete encodeKMedianDecision kMedianLanguage :=
  IsNPComplete.of_threeSAT_reducible kMedianLanguage_inNP
    polyTimeManyOneReducible_threeSAT_kMedian

/-- Cook–Karp $\mathrm{P} = \mathrm{NP}$ collapse criterion for finite metric $k$-median. -/
theorem inP_kMedianLanguage_iff_eq :
    InP encodeKMedianDecision kMedianLanguage ↔
      {S : Set KMedianDecisionInstance | InP encodeKMedianDecision S} =
        {S : Set KMedianDecisionInstance | InNP encodeKMedianDecision S} :=
  kMedianLanguage_isNPComplete.inP_iff_eq

/-! ### Section 5: Base-Case and Hypothesis-Sharpness Witnesses -/

/-- Metric distance function on the $2$-client, $2$-facility witness instance. -/
@[expose]
def witnessDist2x2 (x y : Fin (2 + 2)) : ℕ :=
  if x.1 == y.1 then 0
  else if (x.1 == 0 && y.1 == 2) || (x.1 == 2 && y.1 == 0) ||
      (x.1 == 1 && y.1 == 3) || (x.1 == 3 && y.1 == 1) then 1
  else 2

/-- Concrete non-degenerate $2$-client, $2$-facility metric instance where client `0` is at
distance `1` from facility `0` and `2` from facility `1`, while client `1` is at distance `2` from
facility `0` and `1` from facility `1`. -/
@[expose]
def witnessInstanceKMedian : KMedianInstance where
  numClients := 2
  numFacilities := 2
  dist := witnessDist2x2
  dist_self x := by simp [witnessDist2x2]
  dist_eq_zero x y h := by
    dsimp only [witnessDist2x2] at h
    split_ifs at h with h1
    exact Fin.ext (beq_iff_eq.mp h1)
  dist_comm x y := by
    fin_cases x <;> fin_cases y <;> rfl
  dist_triangle x y z := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

private lemma witnessInstanceKMedian_dist_client_facility
    (i : Fin witnessInstanceKMedian.numClients)
    (j : Fin witnessInstanceKMedian.numFacilities) :
    witnessInstanceKMedian.dist (witnessInstanceKMedian.clientPt i)
      (witnessInstanceKMedian.facilityPt j) =
      if i.1 = j.1 then 1 else 2 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Concrete yes-instance of $k$-median: `witnessInstanceKMedian` with budget `k = 2` and
cost bound `t = 2`. -/
@[expose]
def yesWitnessKMedian : KMedianDecisionInstance :=
  ((witnessInstanceKMedian, 2), 2)

/-- Concrete no-instance of $k$-median: `witnessInstanceKMedian` with budget `k = 1` and
cost bound `t = 2`. -/
@[expose]
def noWitnessKMedian : KMedianDecisionInstance :=
  ((witnessInstanceKMedian, 1), 2)

/-- Sharpness witness for `k ≤ I.numFacilities` in `mem_kMedianLanguage_iff_le`:
`KMedianInstance.discrete 1 1` with budget `k = 2` and threshold `t = 1` admits a nonempty
facility set `{0}` with `card ≤ 2` and `totalCost ≤ 1`, yet does **not** belong to
`kMedianLanguage`. -/
@[expose]
def oversizedKWitnessKMedian : KMedianDecisionInstance :=
  ((KMedianInstance.discrete 1 1, 2), 1)

/-- Verification that `yesWitnessKMedian` belongs to `kMedianLanguage`. -/
theorem yesWitnessKMedian_mem : yesWitnessKMedian ∈ kMedianLanguage := by
  rw [mem_kMedianLanguage_iff]
  dsimp only [yesWitnessKMedian]
  have h0F : 0 < witnessInstanceKMedian.numFacilities := Nat.zero_lt_two
  refine ⟨Finset.univ, ⟨⟨0, h0F⟩, Finset.mem_univ _⟩,
    (Finset.card_univ.trans (Fintype.card_fin _)), ?_⟩
  rw [KMedianInstance.totalCost_def]
  calc ∑ i : Fin witnessInstanceKMedian.numClients,
        witnessInstanceKMedian.clientDist Finset.univ i
      ≤ ∑ _ : Fin witnessInstanceKMedian.numClients, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle := witnessInstanceKMedian.clientDist_le_of_mem i
          (Finset.mem_univ (⟨i.1, i.2⟩ : Fin witnessInstanceKMedian.numFacilities))
        rw [witnessInstanceKMedian_dist_client_facility] at hle
        simpa using hle
    _ = 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rfl

/-- Verification that `noWitnessKMedian` does not belong to `kMedianLanguage`. -/
theorem noWitnessKMedian_not_mem : noWitnessKMedian ∉ kMedianLanguage := by
  rw [mem_kMedianLanguage_iff]
  dsimp only [noWitnessKMedian]
  have h0C : 0 < witnessInstanceKMedian.numClients := Nat.zero_lt_two
  have h1C : 1 < witnessInstanceKMedian.numClients := Nat.one_lt_two
  rintro ⟨S, _, hcard, hcost⟩
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard
  have h0 : witnessInstanceKMedian.clientDist {j} ⟨0, h0C⟩ =
      if 0 = j.1 then 1 else 2 := by
    rw [witnessInstanceKMedian.clientDist_of_nonempty _ (Finset.singleton_nonempty j)]
    simp only [Finset.image_singleton, Finset.min'_singleton,
      witnessInstanceKMedian_dist_client_facility]
  have h1 : witnessInstanceKMedian.clientDist {j} ⟨1, h1C⟩ =
      if 1 = j.1 then 1 else 2 := by
    rw [witnessInstanceKMedian.clientDist_of_nonempty _ (Finset.singleton_nonempty j)]
    simp only [Finset.image_singleton, Finset.min'_singleton,
      witnessInstanceKMedian_dist_client_facility]
  have hj2 : j.1 < 2 := j.2
  have huniv : (Finset.univ : Finset (Fin witnessInstanceKMedian.numClients)) =
      {⟨0, h0C⟩, ⟨1, h1C⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
    have hi2 : i.1 < 2 := i.2
    omega
  rw [KMedianInstance.totalCost_def, huniv,
    Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this), h0, h1] at hcost
  split_ifs at hcost <;> omega

/-- Verification that `oversizedKWitnessKMedian` satisfies the `card ≤ 2` relaxation while lying
outside `kMedianLanguage`, proving sharpness of `k ≤ I.numFacilities`. -/
theorem oversizedKWitnessKMedian_le_and_not_mem :
    (∃ S : Finset (Fin (KMedianInstance.discrete 1 1).numFacilities),
      S.Nonempty ∧ S.card ≤ 2 ∧ (KMedianInstance.discrete 1 1).totalCost S ≤ 1) ∧
      oversizedKWitnessKMedian ∉ kMedianLanguage := by
  have h0F : 0 < (KMedianInstance.discrete 1 1).numFacilities := Nat.zero_lt_one
  have h0C : 0 < (KMedianInstance.discrete 1 1).numClients := Nat.zero_lt_one
  let f0 : Fin (KMedianInstance.discrete 1 1).numFacilities := ⟨0, h0F⟩
  let c0 : Fin (KMedianInstance.discrete 1 1).numClients := ⟨0, h0C⟩
  refine ⟨⟨{f0}, Finset.singleton_nonempty f0,
    by rw [Finset.card_singleton]; omega, ?_⟩, ?_⟩
  · have hc0 : (KMedianInstance.discrete 1 1).clientDist {f0} c0 ≤ 1 := by
      have hle := (KMedianInstance.discrete 1 1).clientDist_le_of_mem c0
        (Finset.mem_singleton_self f0)
      change (KMedianInstance.discrete 1 1).clientDist {f0} c0 ≤
        (if (KMedianInstance.discrete 1 1).clientPt c0 =
          (KMedianInstance.discrete 1 1).facilityPt f0 then 0 else 1) at hle
      split_ifs at hle <;> omega
    have huniv : (Finset.univ : Finset (Fin (KMedianInstance.discrete 1 1).numClients)) = {c0} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, c0]
      have hi1 : i.1 < 1 := i.2
      omega
    rw [KMedianInstance.totalCost_def, huniv, Finset.sum_singleton]
    exact hc0
  · rw [mem_kMedianLanguage_iff]
    dsimp only [oversizedKWitnessKMedian]
    rintro ⟨S, _, hcard, _⟩
    have hle : S.card ≤ 1 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
    change S.card = 2 at hcard
    omega

/-- Non-vacuity and non-tautology witness for `kMedianLanguage`. -/
theorem exists_mem_and_not_mem_kMedianLanguage :
    ∃ q₁ q₂ : KMedianDecisionInstance,
      q₁ ∈ kMedianLanguage ∧ q₂ ∉ kMedianLanguage :=
  ⟨yesWitnessKMedian, noWitnessKMedian, yesWitnessKMedian_mem, noWitnessKMedian_not_mem⟩

/-- Sanity check on `KMedianInstance.toMetricSpace`: metric distance on `witnessInstanceKMedian`
agrees with the cast integer distance `(1 : ℝ)` between client `0` and facility `0`. -/
theorem witnessInstanceKMedian_toMetricSpace_dist :
    @Dist.dist _ witnessInstanceKMedian.toMetricSpace.toDist
      (witnessInstanceKMedian.clientPt ⟨0, Nat.zero_lt_two⟩)
      (witnessInstanceKMedian.facilityPt ⟨0, Nat.zero_lt_two⟩) = 1 := by
  have h0C : 0 < witnessInstanceKMedian.numClients := Nat.zero_lt_two
  have h0F : 0 < witnessInstanceKMedian.numFacilities := Nat.zero_lt_two
  change (witnessInstanceKMedian.dist (witnessInstanceKMedian.clientPt ⟨0, h0C⟩)
    (witnessInstanceKMedian.facilityPt ⟨0, h0F⟩) : ℝ) = 1
  rw [witnessInstanceKMedian_dist_client_facility]
  simp

end PaperLib.Computability
