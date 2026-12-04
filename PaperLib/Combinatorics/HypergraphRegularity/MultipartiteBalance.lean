/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteThreshold

import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteSwitch

/-!
# Prescribed-Degree Bipartite Subgraphs and Disjoint Multipartite Balancing

Establishes two general combinatorial balancing theorems, proved unconditionally under standard
Lean axioms:

## Main results

* `PaperLib.SimpleGraph.exists_bipartite_subgraph_of_degrees`: realizes arbitrary equal-sum degree
  sequences `tA, tB ∈ [L, U]` inside a dense bipartite relation `R ⊆ α × β` over finite vertex
  types whenever `(Fintype.card α - dB + U) * U < (dA - U) * L`.
* `PaperLib.SimpleGraph.exists_disjoint_balancing_subgraphs`: iteratively extracts `M` pairwise
  edge-disjoint bounded-degree subgraphs `F s ≤ G` inside a dense `r`-partite graph (`3 ≤ r`) so
  that subtracting any `F s` equalizes given cross-degree targets `D i u j` across all parts
  `j ≠ i`.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, Springer, 2007,
  doi:10.1007/978-1-84628-970-5.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, 1998,
  doi:10.1007/978-1-4612-0619-4.
* B. Barber, D. Kühn, A. Lo, and D. Osthus, *Edge-decompositions of graphs with high minimum
  degree*, Advances in Mathematics **288** (2016), 337–385 (published online 2015),
  doi:10.1016/j.aim.2015.09.032.
* B. Barber, D. Kühn, A. Lo, D. Osthus, and A. Taylor, *Clique decompositions of multipartite
  graphs and completion of Latin squares*, Journal of Combinatorial Theory, Series A **151**
  (2017), 146–201, doi:10.1016/j.jcta.2017.04.005.
-/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

public section

/-- **Prescribed-degree bipartite subgraph**: inside any bipartite relation `R` on finite types
`α × β` with minimum left degree `dA` and minimum right degree `dB`, any degree targets `tA, tB`
in `[L, U]` with equal total sum are realized by a subgraph `F ⊆ R`, provided
`(Fintype.card α - dB + U) * U < (dA - U) * L`. -/
theorem exists_bipartite_subgraph_of_degrees {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R]
    (tA : α → ℕ) (tB : β → ℕ) {dA dB L U : ℕ}
    (htA : ∀ u, L ≤ tA u ∧ tA u ≤ U) (htB : ∀ v, L ≤ tB v ∧ tB v ≤ U)
    (hsum : ∑ u : α, tA u = ∑ v : β, tB v)
    (hdegA : ∀ u, dA ≤ (Finset.univ.filter fun v ↦ R u v).card)
    (hdegB : ∀ v, dB ≤ (Finset.univ.filter fun u ↦ R u v).card)
    (hcond : (Fintype.card α - dB + U) * U < (dA - U) * L) :
    ∃ F : Finset (α × β),
      (∀ e ∈ F, R e.1 e.2) ∧
      (∀ u, (F.filter fun e ↦ e.1 = u).card = tA u) ∧
      (∀ v, (F.filter fun e ↦ e.2 = v).card = tB v) := by
  classical
  have hpos : 0 < (dA - U) * L := lt_of_le_of_lt (Nat.zero_le _) hcond
  have hL : 1 ≤ L := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hpos
  have hdAU : U < dA := by
    have : 0 < dA - U := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hpos
    omega
  let E_R : Finset (α × β) := Finset.univ.filter fun e ↦ R e.1 e.2
  let dA_fn (F : Finset (α × β)) (u : α) : ℕ := (F.filter fun e ↦ e.1 = u).card
  let dB_fn (F : Finset (α × β)) (v : β) : ℕ := (F.filter fun e ↦ e.2 = v).card
  let Valid : Finset (Finset (α × β)) :=
    E_R.powerset.filter fun F ↦ (∀ u, dA_fn F u ≤ tA u) ∧ (∀ v, dB_fn F v ≤ tB v)
  have hmem_Valid : ∀ F, F ∈ Valid ↔
      (∀ e ∈ F, R e.1 e.2) ∧ (∀ u, dA_fn F u ≤ tA u) ∧ (∀ v, dB_fn F v ≤ tB v) := fun F ↦ by
    simp only [Valid, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, E_R,
      Finset.mem_univ, true_and]
  have hValid_ne : Valid.Nonempty :=
    ⟨∅, (hmem_Valid ∅).mpr ⟨by simp, by simp [dA_fn], by simp [dB_fn]⟩⟩
  obtain ⟨F, hF_mem, hF_max⟩ := Finset.exists_max_image Valid Finset.card hValid_ne
  obtain ⟨hFR, hFdA, hFdB⟩ := (hmem_Valid F).mp hF_mem
  have hcard_dA : ∀ G : Finset (α × β), G.card = ∑ u : α, dA_fn G u := fun G ↦ by
    simpa [dA_fn] using (Finset.card_eq_sum_card_fiberwise
      (f := Prod.fst) (s := G) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _))
  have hcard_dB : ∀ G : Finset (α × β), G.card = ∑ v : β, dB_fn G v := fun G ↦ by
    simpa [dB_fn] using (Finset.card_eq_sum_card_fiberwise
      (f := Prod.snd) (s := G) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _))
  have hF_full : F.card = ∑ u : α, tA u := by
    by_contra hne
    have hlt : F.card < ∑ u : α, tA u :=
      lt_of_le_of_ne ((hcard_dA F).trans_le (Finset.sum_le_sum fun u _ ↦ hFdA u)) hne
    have hu0_ex : ∃ u₀ : α, dA_fn F u₀ < tA u₀ := by
      by_contra hall; push Not at hall
      have hge : ∑ u : α, tA u ≤ F.card :=
        (Finset.sum_le_sum fun u _ ↦ hall u).trans (hcard_dA F).symm.le
      omega
    have hv0_ex : ∃ v₀ : β, dB_fn F v₀ < tB v₀ := by
      by_contra hall; push Not at hall
      have hge : ∑ v : β, tB v ≤ F.card :=
        (Finset.sum_le_sum fun v _ ↦ hall v).trans (hcard_dB F).symm.le
      omega
    obtain ⟨u₀, hu₀⟩ := hu0_ex
    obtain ⟨v₀, hv₀⟩ := hv0_ex
    have hno_add : ∀ u v, R u v → (u, v) ∉ F →
        dA_fn F u < tA u → dB_fn F v < tB v → False := by
      intro u v hR hnot hdu hdv
      let F' := insert (u, v) F
      have hF'_valid : F' ∈ Valid := by
        rw [hmem_Valid]
        refine ⟨fun e he ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
        · rcases Finset.mem_insert.mp he with rfl | heF
          · exact hR
          · exact hFR e heF
        · simp only [dA_fn, F', Finset.filter_insert]
          split_ifs with hx
          · rw [Finset.card_insert_of_notMem (by simp [hnot])]; subst hx; exact hdu
          · exact hFdA x
        · simp only [dB_fn, F', Finset.filter_insert]
          split_ifs with hy
          · rw [Finset.card_insert_of_notMem (by simp [hnot])]; subst hy; exact hdv
          · exact hFdB y
      have hle := hF_max F' hF'_valid
      rw [Finset.card_insert_of_notMem hnot] at hle
      omega
    let NA : Finset β := Finset.univ.filter fun v ↦ R u₀ v ∧ (u₀, v) ∉ F
    let NB : Finset α := Finset.univ.filter fun u ↦ R u v₀ ∧ (u, v₀) ∉ F
    have hNA_card : dA - U ≤ NA.card := by
      have hsub : (Finset.univ.filter fun v ↦ R u₀ v) ⊆
          NA ∪ (F.filter fun e ↦ e.1 = u₀).image Prod.snd := by
        intro v hv
        have hR : R u₀ v := (Finset.mem_filter.mp hv).2
        by_cases hmem : (u₀, v) ∈ F
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(u₀, v), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR, hmem⟩)
      have hle1 : (Finset.univ.filter fun v ↦ R u₀ v).card ≤ NA.card + dA_fn F u₀ :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_image_le _))
      have hleU : dA_fn F u₀ ≤ U := (hFdA u₀).trans (htA u₀).2
      have hdeg := hdegA u₀
      omega
    have hNB_compl : (Finset.univ \ NB).card ≤ Fintype.card α - dB + U := by
      have hsub : (Finset.univ.filter fun u ↦ R u v₀) ⊆
          NB ∪ (F.filter fun e ↦ e.2 = v₀).image Prod.fst := by
        intro u hu
        have hR : R u v₀ := (Finset.mem_filter.mp hu).2
        by_cases hmem : (u, v₀) ∈ F
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(u, v₀), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR, hmem⟩)
      have hle1 : (Finset.univ.filter fun u ↦ R u v₀).card ≤ NB.card + dB_fn F v₀ :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_image_le _))
      have hleU : dB_fn F v₀ ≤ U := (hFdB v₀).trans (htB v₀).2
      have hdeg := hdegB v₀
      have hdB_le_card : dB ≤ Fintype.card α := by
        calc dB ≤ (Finset.univ.filter fun u ↦ R u v₀).card := hdeg
          _ ≤ (Finset.univ : Finset α).card := Finset.card_filter_le _ _
          _ = Fintype.card α := Finset.card_univ
      have hcs : (Finset.univ \ NB).card + NB.card = Fintype.card α := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
      omega
    let Fhit : Finset (α × β) := F.filter fun e ↦ e.2 ∈ NA
    let Fmiss : Finset (α × β) := F.filter fun e ↦ e.1 ∉ NB
    have hFhit_card : (dA - U) * L ≤ Fhit.card := by
      have hfib : Fhit.card = ∑ v ∈ NA, (Fhit.filter fun e ↦ e.2 = v).card :=
        Finset.card_eq_sum_card_fiberwise fun e he ↦ (Finset.mem_filter.mp he).2
      have hsat : ∀ v ∈ NA, L ≤ (Fhit.filter fun e ↦ e.2 = v).card := fun v hv ↦ by
        have hfeq : Fhit.filter (fun e ↦ e.2 = v) = F.filter (fun e ↦ e.2 = v) := by
          ext e; simp only [Fhit, Finset.mem_filter]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hv⟩, h2⟩⟩
        rw [hfeq]
        have hNAv := (Finset.mem_filter.mp hv).2
        have hdB_ge : tB v ≤ dB_fn F v := by
          by_contra hltv; push Not at hltv
          exact hno_add u₀ v hNAv.1 hNAv.2 hu₀ hltv
        exact (htB v).1.trans hdB_ge
      have hsum_ge : NA.card * L ≤ Fhit.card := by
        rw [hfib]
        calc NA.card * L = ∑ _ ∈ NA, L := by simp
          _ ≤ ∑ v ∈ NA, (Fhit.filter fun e ↦ e.2 = v).card := Finset.sum_le_sum hsat
      exact (Nat.mul_le_mul_right L hNA_card).trans hsum_ge
    have hFmiss_card : Fmiss.card ≤ (Fintype.card α - dB + U) * U := by
      have hfib : Fmiss.card =
          ∑ u ∈ Finset.univ \ NB, (Fmiss.filter fun e ↦ e.1 = u).card :=
        Finset.card_eq_sum_card_fiberwise fun e he ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      have hbd : ∀ u ∈ Finset.univ \ NB, (Fmiss.filter fun e ↦ e.1 = u).card ≤ U := fun u _ ↦ by
        have hsub : Fmiss.filter (fun e ↦ e.1 = u) ⊆ F.filter (fun e ↦ e.1 = u) :=
          fun e he ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩
        exact (Finset.card_le_card hsub).trans ((hFdA u).trans (htA u).2)
      have hsum_le : Fmiss.card ≤ (Finset.univ \ NB).card * U := by
        rw [hfib]
        calc ∑ u ∈ Finset.univ \ NB, (Fmiss.filter fun e ↦ e.1 = u).card
            ≤ ∑ _ ∈ Finset.univ \ NB, U := Finset.sum_le_sum hbd
          _ = (Finset.univ \ NB).card * U := by simp
      exact hsum_le.trans (Nat.mul_le_mul_right U hNB_compl)
    have hcard_lt : Fmiss.card < Fhit.card :=
      lt_of_le_of_lt hFmiss_card (lt_of_lt_of_le hcond hFhit_card)
    have hex : ∃ e ∈ Fhit, e ∉ Fmiss := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (show Fhit ⊆ Fmiss from hall)
      omega
    obtain ⟨⟨u₁, v₁⟩, hhit, hnotmiss⟩ := hex
    have hu1v1_mem : (u₁, v₁) ∈ F := (Finset.mem_filter.mp hhit).1
    have hv1_NA : v₁ ∈ NA := (Finset.mem_filter.mp hhit).2
    have hu1_NB : u₁ ∈ NB := by
      by_contra hnot
      exact hnotmiss (Finset.mem_filter.mpr ⟨hu1v1_mem, hnot⟩)
    have hRu0v1 : R u₀ v₁ := (Finset.mem_filter.mp hv1_NA).2.1
    have hnot_u0v1 : (u₀, v₁) ∉ F := (Finset.mem_filter.mp hv1_NA).2.2
    have hRu1v0 : R u₁ v₀ := (Finset.mem_filter.mp hu1_NB).2.1
    have hnot_u1v0 : (u₁, v₀) ∉ F := (Finset.mem_filter.mp hu1_NB).2.2
    have hu1_ne_u0 : u₁ ≠ u₀ := fun h ↦ hnot_u0v1 (h ▸ hu1v1_mem)
    have hv1_ne_v0 : v₁ ≠ v₀ := fun h ↦ hnot_u1v0 (h ▸ hu1v1_mem)
    have hne_new : (u₀, v₁) ≠ (u₁, v₀) := fun h ↦ hu1_ne_u0 (Prod.mk.inj h).1.symm
    let F₀ := F.erase (u₁, v₁)
    let F' := insert (u₀, v₁) (insert (u₁, v₀) F₀)
    have hnot0_u0v1 : (u₀, v₁) ∉ insert (u₁, v₀) F₀ := fun h ↦ by
      rcases Finset.mem_insert.mp h with heq | hmem0
      · exact hne_new heq
      · exact hnot_u0v1 (Finset.mem_of_mem_erase hmem0)
    have hnot0_u1v0 : (u₁, v₀) ∉ F₀ := fun h ↦ hnot_u1v0 (Finset.mem_of_mem_erase h)
    have hnot0_u0v1' : (u₀, v₁) ∉ F₀ := fun h ↦ hnot_u0v1 (Finset.mem_of_mem_erase h)
    have hF'_valid : F' ∈ Valid := by
      rw [hmem_Valid]
      refine ⟨fun e he ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
      · rcases Finset.mem_insert.mp he with rfl | he1
        · exact hRu0v1
        · rcases Finset.mem_insert.mp he1 with rfl | he0
          · exact hRu1v0
          · exact hFR e (Finset.mem_of_mem_erase he0)
      · have hcard_er : (F₀.filter fun e ↦ e.1 = x).card =
            if u₁ = x then dA_fn F x - 1 else dA_fn F x := by
          have hfe : F₀.filter (fun e ↦ e.1 = x) =
              (F.filter fun e ↦ e.1 = x).erase (u₁, v₁) := by
            ext e; simp only [F₀, Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hfe]
          split_ifs with hx
          · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu1v1_mem, hx⟩)]
          · rw [Finset.erase_eq_of_notMem (by simp [hx])]
        have h1_le : 1 ≤ dA_fn F u₁ := Finset.card_pos.mpr
          ⟨(u₁, v₁), Finset.mem_filter.mpr ⟨hu1v1_mem, rfl⟩⟩
        have hnf2 : (u₁, v₀) ∉ F₀.filter fun e ↦ e.1 = x :=
          fun h ↦ hnot0_u1v0 (Finset.mem_filter.mp h).1
        have hnf3 : (u₀, v₁) ∉ F₀.filter fun e ↦ e.1 = x :=
          fun h ↦ hnot0_u0v1' (Finset.mem_filter.mp h).1
        by_cases hx0 : u₀ = x
        · subst hx0
          have hcard : dA_fn F' u₀ = dA_fn F u₀ + 1 := by
            change (F'.filter fun e ↦ e.1 = u₀).card = dA_fn F u₀ + 1
            simp only [F', Finset.filter_insert, ite_true, hu1_ne_u0, ite_false]
            rw [Finset.card_insert_of_notMem hnf3, hcard_er]
            simp [hu1_ne_u0]
          rw [hcard]; omega
        · by_cases hx1 : u₁ = x
          · subst hx1
            have hcard : dA_fn F' u₁ = dA_fn F u₁ := by
              change (F'.filter fun e ↦ e.1 = u₁).card = dA_fn F u₁
              simp only [F', Finset.filter_insert, hx0, ite_false, ite_true]
              rw [Finset.card_insert_of_notMem hnf2, hcard_er]
              simp only [ite_true]; omega
            rw [hcard]; exact hFdA u₁
          · have hcard : dA_fn F' x = dA_fn F x := by
              change (F'.filter fun e ↦ e.1 = x).card = dA_fn F x
              simp only [F', Finset.filter_insert, hx0, hx1, ite_false]
              rw [hcard_er]; simp [hx1]
            rw [hcard]; exact hFdA x
      · have hcard_er : (F₀.filter fun e ↦ e.2 = y).card =
            if v₁ = y then dB_fn F y - 1 else dB_fn F y := by
          have hfe : F₀.filter (fun e ↦ e.2 = y) =
              (F.filter fun e ↦ e.2 = y).erase (u₁, v₁) := by
            ext e; simp only [F₀, Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hfe]
          split_ifs with hy
          · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu1v1_mem, hy⟩)]
          · rw [Finset.erase_eq_of_notMem (by simp [hy])]
        have h1_le : 1 ≤ dB_fn F v₁ := Finset.card_pos.mpr
          ⟨(u₁, v₁), Finset.mem_filter.mpr ⟨hu1v1_mem, rfl⟩⟩
        have hnf2 : (u₁, v₀) ∉ F₀.filter fun e ↦ e.2 = y :=
          fun h ↦ hnot0_u1v0 (Finset.mem_filter.mp h).1
        have hnf3 : (u₀, v₁) ∉ F₀.filter fun e ↦ e.2 = y :=
          fun h ↦ hnot0_u0v1' (Finset.mem_filter.mp h).1
        by_cases hy0 : v₀ = y
        · subst hy0
          have hcard : dB_fn F' v₀ = dB_fn F v₀ + 1 := by
            change (F'.filter fun e ↦ e.2 = v₀).card = dB_fn F v₀ + 1
            simp only [F', Finset.filter_insert, hv1_ne_v0, ite_false, ite_true]
            rw [Finset.card_insert_of_notMem hnf2, hcard_er]
            simp [hv1_ne_v0]
          rw [hcard]; omega
        · by_cases hy1 : v₁ = y
          · subst hy1
            have hcard : dB_fn F' v₁ = dB_fn F v₁ := by
              change (F'.filter fun e ↦ e.2 = v₁).card = dB_fn F v₁
              simp only [F', Finset.filter_insert, ite_true, hy0, ite_false]
              rw [Finset.card_insert_of_notMem hnf3, hcard_er]
              simp only [ite_true]; omega
            rw [hcard]; exact hFdB v₁
          · have hcard : dB_fn F' y = dB_fn F y := by
              change (F'.filter fun e ↦ e.2 = y).card = dB_fn F y
              simp only [F', Finset.filter_insert, hy0, hy1, ite_false]
              rw [hcard_er]; simp [hy1]
            rw [hcard]; exact hFdB y
    have hF'_card : F'.card = F.card + 1 := by
      have hFpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨(u₁, v₁), hu1v1_mem⟩
      rw [Finset.card_insert_of_notMem hnot0_u0v1, Finset.card_insert_of_notMem hnot0_u1v0,
        Finset.card_erase_of_mem hu1v1_mem]
      omega
    have hle := hF_max F' hF'_valid
    omega
  refine ⟨F, hFR, fun u ↦ ?_, fun v ↦ ?_⟩
  · by_contra hne
    have hlt : dA_fn F u < tA u := lt_of_le_of_ne (hFdA u) hne
    have hsum_lt : ∑ x : α, dA_fn F x < ∑ x : α, tA x :=
      Finset.sum_lt_sum (fun x _ ↦ hFdA x) ⟨u, Finset.mem_univ _, hlt⟩
    rw [← hcard_dA F] at hsum_lt
    omega
  · by_contra hne
    have hlt : dB_fn F v < tB v := lt_of_le_of_ne (hFdB v) hne
    have hsum_lt : ∑ y : β, dB_fn F y < ∑ y : β, tB y :=
      Finset.sum_lt_sum (fun y _ ↦ hFdB y) ⟨v, Finset.mem_univ _, hlt⟩
    rw [← hcard_dB F, ← hsum] at hsum_lt
    omega

/-- **Disjoint balancing subgraphs**: inside a dense `r`-partite host `G` (`3 ≤ r`,
`dG ≤ G.multipartiteMinDegree (multipartitePart r m)`), given cross-degree targets `D i u j`
satisfying `L + Δ ≤ D i u j` and `D i u j ≤ D i u k + Δ` together with part offsets `S i`
balancing `∑ u, D i u j + S i = ∑ v, D j v i + S j`, extracts `M` pairwise edge-disjoint
subgraphs `F s ≤ G` of max cross-degree at most `L + 2 * Δ` whose removal equalizes `D i u j`
across all `j ≠ i`, provided
`(m - dG + M * (L + 2 * Δ)) * (L + 2 * Δ) < (dG - M * (L + 2 * Δ)) * L`. -/
theorem exists_disjoint_balancing_subgraphs {r m M Δ L dG : ℕ}
    (hr : 3 ≤ r)
    (G : SimpleGraph (Fin r × Fin m)) [DecidableRel G.Adj]
    (hmin : dG ≤ G.multipartiteMinDegree (multipartitePart r m))
    (D : Fin r → Fin m → Fin r → ℕ) (S : Fin r → ℕ)
    (hbal : ∀ i j, i ≠ j → ∑ u : Fin m, D i u j + S i = ∑ v : Fin m, D j v i + S j)
    (hdiff : ∀ i u j k, j ≠ i → k ≠ i → D i u j ≤ D i u k + Δ)
    (hDlo : ∀ i u j, j ≠ i → L + Δ ≤ D i u j)
    (hcond : (m - dG + M * (L + 2 * Δ)) * (L + 2 * Δ) < (dG - M * (L + 2 * Δ)) * L) :
    ∃ F : Fin M → SimpleGraph (Fin r × Fin m),
      (∀ s, F s ≤ G) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (F s₁) (F s₂)) ∧
      (∀ s [DecidableRel (F s).Adj] i u j, j ≠ i →
        (F s).crossDegree (multipartitePart r m j) (i, u) ≤ D i u j ∧
        (F s).crossDegree (multipartitePart r m j) (i, u) ≤ L + 2 * Δ) ∧
      (∀ s [DecidableRel (F s).Adj] i u j k, j ≠ i → k ≠ i →
        D i u j - (F s).crossDegree (multipartitePart r m j) (i, u) =
          D i u k - (F s).crossDegree (multipartitePart r m k) (i, u)) := by
  classical
  by_cases hM : M = 0
  · subst hM
    exact ⟨Fin.elim0, fun s ↦ Fin.elim0 s, fun s₁ ↦ Fin.elim0 s₁, fun s ↦ Fin.elim0 s,
      fun s ↦ Fin.elim0 s⟩
  have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero hM
  let U : ℕ := L + 2 * Δ
  have hpos : 0 < (dG - M * U) * L := lt_of_le_of_lt (Nat.zero_le _) hcond
  have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hpos
  have hMU_lt : M * U < dG := by
    have : 0 < dG - M * U := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hpos
    omega
  have hdG_le_m : dG ≤ m :=
    hmin.trans (multipartiteMinDegree_le_of_card_eq G (card_multipartitePart r m))
  have hU_le_MU : U ≤ M * U := Nat.le_mul_of_pos_left U hM_pos
  have hm_pos : 1 ≤ m := by omega
  let otherParts (i : Fin r) : Finset (Fin r) := Finset.univ.erase i
  have hother_ne : ∀ i : Fin r, (otherParts i).Nonempty := fun i ↦ by
    have hcard : (otherParts i).card = r - 1 := by
      simp [otherParts, Finset.card_erase_of_mem]
    exact Finset.card_pos.mp (by omega)
  let dmin (i : Fin r) (u : Fin m) : ℕ :=
    ((otherParts i).image (D i u)).min' ((hother_ne i).image _)
  have hdmin_le : ∀ i u j, j ≠ i → dmin i u ≤ D i u j := fun i u j hji ↦
    Finset.min'_le _ _
      (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, rfl⟩)
  have hdmin_ge : ∀ i u j, j ≠ i → D i u j ≤ dmin i u + Δ := fun i u j hji ↦ by
    have hmem := Finset.min'_mem ((otherParts i).image (D i u)) ((hother_ne i).image _)
    rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
    dsimp only [dmin]; rw [← hkeq]
    exact hdiff i u j k hji (Finset.mem_erase.mp hk).1
  have hdmin_lo : ∀ i u, L + Δ ≤ dmin i u := fun i u ↦ by
    have hmem := Finset.min'_mem ((otherParts i).image (D i u)) ((hother_ne i).image _)
    rcases Finset.mem_image.mp hmem with ⟨k, hk, hkeq⟩
    dsimp only [dmin]; rw [← hkeq]
    exact hDlo i u k (Finset.mem_erase.mp hk).1
  let baseSum (i : Fin r) : ℕ := (∑ u : Fin m, dmin i u) + S i
  have hbase_diff : ∀ i j, baseSum i ≤ baseSum j + Δ * m := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; omega
    · have h1 : baseSum i ≤ (∑ u : Fin m, D i u j) + S i := by
        dsimp only [baseSum]
        exact Nat.add_le_add_right (Finset.sum_le_sum fun u _ ↦ hdmin_le i u j (Ne.symm hij)) _
      have h2 : (∑ v : Fin m, D j v i) + S j ≤ baseSum j + Δ * m := by
        dsimp only [baseSum]
        have hsum : ∑ v : Fin m, D j v i ≤ (∑ v : Fin m, dmin j v) + Δ * m := by
          calc ∑ v : Fin m, D j v i
              ≤ ∑ v : Fin m, (dmin j v + Δ) :=
                Finset.sum_le_sum fun v _ ↦ hdmin_ge j v i hij
            _ = (∑ v : Fin m, dmin j v) + ∑ _ : Fin m, Δ := Finset.sum_add_distrib
            _ = (∑ v : Fin m, dmin j v) + Δ * m := by simp [mul_comm]
        omega
      have hEq := hbal i j hij
      omega
  have hr_ne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Bmin : ℕ := (Finset.univ.image baseSum).min' (hr_ne.image _)
  have hBmin_le : ∀ i, Bmin ≤ baseSum i := fun i ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem baseSum (Finset.mem_univ i))
  have hBmin_ge : ∀ i, baseSum i ≤ Bmin + Δ * m := fun i ↦ by
    rcases Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image baseSum) (hr_ne.image _)) with
      ⟨j, _, hjeq⟩
    dsimp only [Bmin]; rw [← hjeq]; exact hbase_diff i j
  have hBmin_lo : m * L ≤ Bmin := by
    rcases Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image baseSum) (hr_ne.image _)) with
      ⟨j, _, hjeq⟩
    dsimp only [Bmin]; rw [← hjeq]
    have hsum : m * L ≤ ∑ u : Fin m, dmin j u := by
      calc m * L = ∑ _ : Fin m, L := by simp
        _ ≤ ∑ u : Fin m, dmin j u := Finset.sum_le_sum fun u _ ↦ by
          have := hdmin_lo j u; omega
    dsimp only [baseSum]; omega
  let excess (i : Fin r) : ℕ := baseSum i - Bmin
  have hexcess_le : ∀ i, excess i ≤ Δ * m := fun i ↦ by
    have := hBmin_ge i; dsimp only [excess]; omega
  let adj (i : Fin r) (u : Fin m) : ℕ :=
    excess i / m + if u.1 < excess i % m then 1 else 0
  have hadj_le : ∀ i u, adj i u ≤ Δ := fun i u ↦ by
    have hdivmod : m * (excess i / m) + excess i % m = excess i := Nat.div_add_mod (excess i) m
    have hex := hexcess_le i
    by_cases hmod : excess i % m = 0
    · have hmul : m * (excess i / m) ≤ m * Δ := by rw [mul_comm m Δ]; omega
      have hq : excess i / m ≤ Δ := Nat.le_of_mul_le_mul_left hmul hm_pos
      dsimp only [adj]; rw [hmod]; simp [hq]
    · have hmul : m * (excess i / m) < m * Δ := by rw [mul_comm m Δ]; omega
      have hq : excess i / m < Δ := Nat.lt_of_mul_lt_mul_left hmul
      dsimp only [adj]; split_ifs <;> omega
  have hsum_adj : ∀ i, ∑ u : Fin m, adj i u = excess i := fun i ↦ by
    dsimp only [adj]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hrem : ∑ u : Fin m, (if u.1 < excess i % m then 1 else 0) = excess i % m := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hcard : (Finset.univ.filter fun u : Fin m ↦ u.1 < excess i % m).card =
          (Finset.range (excess i % m)).card := by
        refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ Fin.ext h)
          (fun k hk ↦ ?_)
        · exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
        · have hk' : k < excess i % m := Finset.mem_range.mp hk
          exact ⟨⟨k, lt_trans hk' (Nat.mod_lt _ hm_pos)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
      rw [hcard, Finset.card_range]
    rw [hrem]
    exact Nat.div_add_mod (excess i) m
  let target (i : Fin r) (u : Fin m) : ℕ := dmin i u - (L + adj i u)
  have htarget_le_dmin : ∀ i u, L + adj i u ≤ dmin i u := fun i u ↦ by
    have h1 := hdmin_lo i u; have h2 := hadj_le i u; omega
  let t (i j : Fin r) (u : Fin m) : ℕ := D i u j - target i u
  have ht_bounds : ∀ i j u, j ≠ i → L ≤ t i j u ∧ t i j u ≤ U := fun i j u hji ↦ by
    have h1 := hdmin_le i u j hji
    have h2 := hdmin_ge i u j hji
    have h3 := htarget_le_dmin i u
    have h4 := hadj_le i u
    dsimp only [t, target, U]; omega
  have ht_le_D : ∀ i j u, j ≠ i → t i j u ≤ D i u j := fun _ _ _ _ ↦ Nat.sub_le _ _
  have hD_sub_t : ∀ i j u, j ≠ i → D i u j - t i j u = target i u := fun i j u hji ↦ by
    have h1 := hdmin_le i u j hji
    have h3 := htarget_le_dmin i u
    dsimp only [t, target]; omega
  have hsum_target : ∀ i, ∑ u : Fin m, target i u + S i = Bmin - m * L := fun i ↦ by
    have hadd : ∑ u : Fin m, (target i u + (L + adj i u)) = ∑ u : Fin m, dmin i u :=
      Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (htarget_le_dmin i u)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, hsum_adj] at hadd
    have hle := hBmin_le i
    dsimp only [baseSum, excess] at hle hadd ⊢
    omega
  have hsum_t : ∀ i j, i ≠ j → ∑ u : Fin m, t i j u = ∑ v : Fin m, t j i v := fun i j hij ↦ by
    have hle_i : ∀ u : Fin m, target i u ≤ D i u j := fun u ↦ by
      have h1 := hdmin_le i u j (Ne.symm hij); dsimp only [target]; omega
    have hle_j : ∀ v : Fin m, target j v ≤ D j v i := fun v ↦ by
      have h1 := hdmin_le j v i hij; dsimp only [target]; omega
    have hadd_i : ∑ u : Fin m, t i j u + ∑ u : Fin m, target i u = ∑ u : Fin m, D i u j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hle_i u)
    have hadd_j : ∑ v : Fin m, t j i v + ∑ v : Fin m, target j v = ∑ v : Fin m, D j v i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hle_j v)
    have hb := hbal i j hij
    have hti := hsum_target i
    have htj := hsum_target j
    omega
  have hmin_cross : ∀ i j u, i ≠ j →
      dG ≤ G.crossDegree (multipartitePart r m j) (i, u) := fun i j u hij ↦
    (le_multipartiteMinDegree_iff_of_card_eq (by omega) G
      (card_multipartitePart r m) hdG_le_m).mp hmin i j hij (i, u)
      (mem_multipartitePart_iff.mpr rfl)
  have hstep : ∀ k : ℕ, k ≤ M →
      ∃ F : Fin k → SimpleGraph (Fin r × Fin m),
        (∀ s, F s ≤ G) ∧
        (∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (F s₁) (F s₂)) ∧
        (∀ s [DecidableRel (F s).Adj] i u j, j ≠ i →
          (F s).crossDegree (multipartitePart r m j) (i, u) = t i j u) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun s ↦ Fin.elim0 s, fun s₁ ↦ Fin.elim0 s₁, fun s ↦ Fin.elim0 s⟩
    | succ k ih =>
      intro hkM
      obtain ⟨F₀, hF₀_le, hF₀_disj, hF₀_deg⟩ := ih (by omega)
      let Used : SimpleGraph (Fin r × Fin m) := Finset.univ.sup F₀
      let G_rem : SimpleGraph (Fin r × Fin m) := G \ Used
      have hUsed_deg : ∀ i j u, j ≠ i →
          Used.crossDegree (multipartitePart r m j) (i, u) ≤ k * U := by
        intro i j u hji
        have hsub : Used.crossNeighbors (multipartitePart r m j) (i, u) ⊆
            Finset.univ.biUnion fun s : Fin k ↦
              (F₀ s).crossNeighbors (multipartitePart r m j) (i, u) := by
          intro v hv
          rw [mem_crossNeighbors_iff] at hv
          rcases (finsetSup_adj Finset.univ F₀ (i, u) v).mp hv.2 with ⟨s, _, hadj⟩
          exact Finset.mem_biUnion.mpr
            ⟨s, Finset.mem_univ _, (mem_crossNeighbors_iff _ _ _ _).mpr ⟨hv.1, hadj⟩⟩
        calc Used.crossDegree (multipartitePart r m j) (i, u)
            ≤ (Finset.univ.biUnion fun s : Fin k ↦
                (F₀ s).crossNeighbors (multipartitePart r m j) (i, u)).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ s : Fin k, (F₀ s).crossDegree (multipartitePart r m j) (i, u) :=
              Finset.card_biUnion_le
          _ ≤ ∑ _ : Fin k, U :=
              Finset.sum_le_sum fun s _ ↦ by
                rw [hF₀_deg s i u j hji]; exact (ht_bounds i j u hji).2
          _ = k * U := by simp
      let drem : ℕ := dG - (M - 1) * U
      have hGrem_deg : ∀ i j u, i ≠ j →
          drem ≤ G_rem.crossDegree (multipartitePart r m j) (i, u) := fun i j u hij ↦ by
        have hUsed_le : Used ≤ G := Finset.sup_le fun s _ ↦ hF₀_le s
        have hsd := crossDegree_sdiff_of_le hUsed_le (multipartitePart r m j) (i, u)
        have hmG := hmin_cross i j u hij
        have hUd := hUsed_deg i j u (Ne.symm hij)
        have hk_le : k * U ≤ (M - 1) * U := Nat.mul_le_mul_right U (by omega)
        dsimp only [G_rem, drem]; rw [hsd]; omega
      have hcond_rem : (m - drem + U) * U < (drem - U) * L := by
        have hMU_eq : (M - 1) * U + U = M * U := by
          calc (M - 1) * U + U = (M - 1) * U + 1 * U := by simp
            _ = (M - 1 + 1) * U := (add_mul (M - 1) 1 U).symm
            _ = M * U := by rw [Nat.sub_add_cancel hM_pos]
        have hdrem_sub : drem - U = dG - M * U := by dsimp only [drem]; omega
        have hm_sub : m - drem + U = m - dG + M * U := by dsimp only [drem]; omega
        rw [hdrem_sub, hm_sub]
        exact hcond
      have hex_pair : ∀ (i j : Fin r), i < j →
          ∃ E : Finset (Fin m × Fin m),
            (∀ e ∈ E, G_rem.Adj (i, e.1) (j, e.2)) ∧
            (∀ u, (E.filter fun e ↦ e.1 = u).card = t i j u) ∧
            (∀ v, (E.filter fun e ↦ e.2 = v).card = t j i v) := by
        intro i j hij
        have hne : i ≠ j := ne_of_lt hij
        refine exists_bipartite_subgraph_of_degrees (fun u v ↦ G_rem.Adj (i, u) (j, v))
          (t i j) (t j i) (dA := drem) (dB := drem) (L := L) (U := U)
          (fun u ↦ ht_bounds i j u (Ne.symm hne)) (fun v ↦ ht_bounds j i v hne)
          (hsum_t i j hne) ?_ ?_ (by simpa only [Fintype.card_fin] using hcond_rem)
        · intro u
          have hcard : (Finset.univ.filter fun v ↦ G_rem.Adj (i, u) (j, v)).card =
              G_rem.crossDegree (multipartitePart r m j) (i, u) := by
            rw [crossDegree_def]
            refine Finset.card_bij (fun v _ ↦ (j, v))
              (fun v hv ↦ (mem_crossNeighbors_iff _ _ _ _).mpr
                ⟨mem_multipartitePart_iff.mpr rfl, (Finset.mem_filter.mp hv).2⟩)
              (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
              (fun w hw ↦ ?_)
            rcases (mem_crossNeighbors_iff _ _ _ _).mp hw with ⟨hwj, hadj⟩
            rcases w with ⟨j', v⟩
            obtain rfl : j' = j := mem_multipartitePart_iff.mp hwj
            exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
          rw [hcard]; exact hGrem_deg i j u hne
        · intro v
          have hcard : (Finset.univ.filter fun u ↦ G_rem.Adj (i, u) (j, v)).card =
              G_rem.crossDegree (multipartitePart r m i) (j, v) := by
            rw [crossDegree_def]
            refine Finset.card_bij (fun u _ ↦ (i, u))
              (fun u hu ↦ (mem_crossNeighbors_iff _ _ _ _).mpr
                ⟨mem_multipartitePart_iff.mpr rfl,
                  G_rem.adj_symm (Finset.mem_filter.mp hu).2⟩)
              (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
              (fun w hw ↦ ?_)
            rcases (mem_crossNeighbors_iff _ _ _ _).mp hw with ⟨hwi, hadj⟩
            rcases w with ⟨i', u⟩
            obtain rfl : i' = i := mem_multipartitePart_iff.mp hwi
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G_rem.adj_symm hadj⟩, rfl⟩
          rw [hcard]; exact hGrem_deg j i v (Ne.symm hne)
      choose E hE_adj hE_A hE_B using hex_pair
      let F_new : SimpleGraph (Fin r × Fin m) :=
        { Adj := fun x y ↦
            (∃ h : x.1 < y.1, (x.2, y.2) ∈ E x.1 y.1 h) ∨
            (∃ h : y.1 < x.1, (y.2, x.2) ∈ E y.1 x.1 h)
          symm := ⟨fun _ _ h ↦ h.symm⟩
          loopless := ⟨fun _ h ↦ by rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt⟩ }
      have hFnew_le_Grem : F_new ≤ G_rem := by
        intro x y h
        rcases h with ⟨hlt, hm⟩ | ⟨hlt, hm⟩
        · exact hE_adj x.1 y.1 hlt (x.2, y.2) hm
        · exact G_rem.adj_symm (hE_adj y.1 x.1 hlt (y.2, x.2) hm)
      have hFnew_deg : ∀ [DecidableRel F_new.Adj] i u j, j ≠ i →
          F_new.crossDegree (multipartitePart r m j) (i, u) = t i j u := by
        intro _ i u j hji
        rw [crossDegree_def]
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [← hE_B j i hlt u]
          refine Finset.card_bij (fun w _ ↦ (w.2, u)) (fun w hw ↦ ?_)
            (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun e he ↦ ?_)
          · rcases (mem_crossNeighbors_iff _ _ _ _).mp hw with ⟨hwj, hadj⟩
            have hfst : w.1 = j := mem_multipartitePart_iff.mp hwj
            rcases hadj with ⟨h1, _⟩ | ⟨h2, hm2⟩
            · exact absurd (hfst ▸ h1) (lt_asymm hlt)
            · refine Finset.mem_filter.mpr ⟨?_, rfl⟩
              rcases w with ⟨j', v⟩; dsimp only at hfst; subst hfst; exact hm2
          · have hf1 := mem_multipartitePart_iff.mp ((mem_crossNeighbors_iff _ _ _ _).mp hw₁).1
            have hf2 := mem_multipartitePart_iff.mp ((mem_crossNeighbors_iff _ _ _ _).mp hw₂).1
            exact Prod.ext (hf1.trans hf2.symm) (Prod.mk.inj heq).1
          · rcases Finset.mem_filter.mp he with ⟨hmE, h2⟩
            refine ⟨(j, e.1), (mem_crossNeighbors_iff _ _ _ _).mpr
              ⟨mem_multipartitePart_iff.mpr rfl, Or.inr ⟨hlt, ?_⟩⟩, Prod.ext rfl h2.symm⟩
            rcases e with ⟨v, u'⟩; dsimp only at h2; subst h2; exact hmE
        · rw [← hE_A i j hgt u]
          refine Finset.card_bij (fun w _ ↦ (u, w.2)) (fun w hw ↦ ?_)
            (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun e he ↦ ?_)
          · rcases (mem_crossNeighbors_iff _ _ _ _).mp hw with ⟨hwj, hadj⟩
            have hfst : w.1 = j := mem_multipartitePart_iff.mp hwj
            rcases hadj with ⟨h1, hm1⟩ | ⟨h2, _⟩
            · refine Finset.mem_filter.mpr ⟨?_, rfl⟩
              rcases w with ⟨j', v⟩; dsimp only at hfst; subst hfst; exact hm1
            · exact absurd (hfst ▸ h2) (lt_asymm hgt)
          · have hf1 := mem_multipartitePart_iff.mp ((mem_crossNeighbors_iff _ _ _ _).mp hw₁).1
            have hf2 := mem_multipartitePart_iff.mp ((mem_crossNeighbors_iff _ _ _ _).mp hw₂).1
            exact Prod.ext (hf1.trans hf2.symm) (Prod.mk.inj heq).2
          · rcases Finset.mem_filter.mp he with ⟨hmE, h1⟩
            refine ⟨(j, e.2), (mem_crossNeighbors_iff _ _ _ _).mpr
              ⟨mem_multipartitePart_iff.mpr rfl, Or.inl ⟨hgt, ?_⟩⟩, Prod.ext h1.symm rfl⟩
            rcases e with ⟨u', v⟩; dsimp only at h1; subst h1; exact hmE
      let F_next : Fin (k + 1) → SimpleGraph (Fin r × Fin m) :=
        Fin.snoc (α := fun _ ↦ SimpleGraph (Fin r × Fin m)) F₀ F_new
      refine ⟨F_next, fun s ↦ ?_, fun s₁ s₂ hne ↦ ?_, fun s _ i u j hji ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun s' ↦ ?_) s
        · dsimp only [F_next]; rw [Fin.snoc_last]; exact hFnew_le_Grem.trans sdiff_le
        · dsimp only [F_next]; rw [Fin.snoc_castSucc]; exact hF₀_le s'
      · refine Fin.lastCases (fun hne' ↦ ?_) (fun s₁' hne' ↦ ?_) s₁ hne
        · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun s₂' _ ↦ ?_) s₂ hne'
          dsimp only [F_next]
          rw [Fin.snoc_last, Fin.snoc_castSucc, disjoint_iff_not_adj]
          intro x y ⟨h1, h2⟩
          exact (hFnew_le_Grem h1).2 ((finsetSup_adj Finset.univ F₀ x y).mpr
            ⟨s₂', Finset.mem_univ _, h2⟩)
        · refine Fin.lastCases (fun _ ↦ ?_) (fun s₂' hne'' ↦ ?_) s₂ hne'
          · dsimp only [F_next]
            rw [Fin.snoc_castSucc, Fin.snoc_last, disjoint_iff_not_adj]
            intro x y ⟨h1, h2⟩
            exact (hFnew_le_Grem h2).2 ((finsetSup_adj Finset.univ F₀ x y).mpr
              ⟨s₁', Finset.mem_univ _, h1⟩)
          · dsimp only [F_next]
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hF₀_disj s₁' s₂' (fun h ↦ hne'' (congrArg Fin.castSucc h))
      · refine Fin.lastCases (motive := fun s ↦ ∀ [DecidableRel (F_next s).Adj],
            (F_next s).crossDegree (multipartitePart r m j) (i, u) = t i j u)
            ?_ (fun s' ↦ ?_) s
        · intro _
          have hEq : F_next (Fin.last k) = F_new := Fin.snoc_last _ _
          convert hFnew_deg i u j hji using 1
          simp only [crossDegree_def, crossNeighbors_def, hEq]
        · intro _
          have hEq : F_next s'.castSucc = F₀ s' := Fin.snoc_castSucc _ _ _
          convert hF₀_deg s' i u j hji using 1
          simp only [crossDegree_def, crossNeighbors_def, hEq]
  obtain ⟨F, hF_le, hF_disj, hF_deg⟩ := hstep M le_rfl
  refine ⟨F, hF_le, hF_disj, fun s _ i u j hji ↦ ?_, fun s _ i u j k hji hki ↦ ?_⟩
  · rw [hF_deg s i u j hji]
    exact ⟨ht_le_D i j u hji, (ht_bounds i j u hji).2⟩
  · rw [hF_deg s i u j hji, hF_deg s i u k hki, hD_sub_t i j u hji, hD_sub_t i k u hki]

end

section Examples

example :
    ∃ F : Finset (Fin 5 × Fin 5),
      (∀ e ∈ F, e.1 ≠ e.2) ∧
      (∀ u : Fin 5, (F.filter fun e ↦ e.1 = u).card = 1) ∧
      (∀ v : Fin 5, (F.filter fun e ↦ e.2 = v).card = 1) := by
  refine exists_bipartite_subgraph_of_degrees (fun u v : Fin 5 ↦ u ≠ v)
    (fun _ ↦ 1) (fun _ ↦ 1) (dA := 4) (dB := 4) (L := 1) (U := 1)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ ⟨le_rfl, le_rfl⟩) rfl ?_ ?_ (by decide)
  · intro u
    have hsub : (Finset.univ.erase u : Finset (Fin 5)) ⊆ Finset.univ.filter (fun v ↦ u ≠ v) :=
      fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hv).1.symm⟩
    have hcard : (Finset.univ.erase u : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    exact hcard.symm.le.trans (Finset.card_le_card hsub)
  · intro v
    have hsub : (Finset.univ.erase v : Finset (Fin 5)) ⊆ Finset.univ.filter (fun u ↦ u ≠ v) :=
      fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hu).1⟩
    have hcard : (Finset.univ.erase v : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    exact hcard.symm.le.trans (Finset.card_le_card hsub)

example {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R]
    (tA tB : Fin m → ℕ) {L U : ℕ}
    (hL : 1 ≤ L) (hLU : 5 * U ≤ 6 * L) (hUm : 20 * U ≤ m)
    (htA : ∀ u, L ≤ tA u ∧ tA u ≤ U) (htB : ∀ v, L ≤ tB v ∧ tB v ≤ U)
    (hsum : ∑ u : Fin m, tA u = ∑ v : Fin m, tB v)
    (hdegA : ∀ u, 3 * m ≤ 5 * (Finset.univ.filter fun v ↦ R u v).card)
    (hdegB : ∀ v, 3 * m ≤ 5 * (Finset.univ.filter fun u ↦ R u v).card) :
    ∃ F : Finset (Fin m × Fin m),
      (∀ e ∈ F, R e.1 e.2) ∧
      (∀ u, (F.filter fun e ↦ e.1 = u).card = tA u) ∧
      (∀ v, (F.filter fun e ↦ e.2 = v).card = tB v) := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun u ↦ Fin.elim0 u, fun v ↦ Fin.elim0 v⟩
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm
  have hLU_le : L ≤ U :=
    (htA ⟨0, hm_pos⟩).1.trans (htA ⟨0, hm_pos⟩).2
  let d : ℕ := (3 * m + 4) / 5
  refine exists_bipartite_subgraph_of_degrees R tA tB (dA := d) (dB := d) (L := L) (U := U)
    htA htB hsum (fun u ↦ by have := hdegA u; dsimp only [d]; omega)
    (fun v ↦ by have := hdegB v; dsimp only [d]; omega) ?_
  have hdA_ge : 11 * m ≤ 20 * (d - U) := by dsimp only [d]; omega
  have hdB_le : 20 * (Fintype.card (Fin m) - d + U) ≤ 9 * m := by
    rw [Fintype.card_fin]; dsimp only [d]; omega
  have h1 : 100 * ((Fintype.card (Fin m) - d + U) * U) ≤ 54 * (m * L) := by
    calc 100 * ((Fintype.card (Fin m) - d + U) * U)
        = (20 * (Fintype.card (Fin m) - d + U)) * (5 * U) := by ring
      _ ≤ (9 * m) * (6 * L) := Nat.mul_le_mul hdB_le hLU
      _ = 54 * (m * L) := by ring
  have h2 : 55 * (m * L) ≤ 100 * ((d - U) * L) := by
    calc 55 * (m * L) = 5 * (11 * m) * L := by ring
      _ ≤ 5 * (20 * (d - U)) * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 5 hdA_ge)
      _ = 100 * ((d - U) * L) := by ring
  have hml : 1 ≤ m * L := Nat.mul_pos hm_pos hL
  omega

example :
    let G := completeEquipartiteGraph 3 25
    let D : Fin 3 → Fin 25 → Fin 3 → ℕ :=
      fun i _ j ↦ if i ≠ 0 ∧ j = 0 then 3 else 2
    ∃ F : Fin 2 → SimpleGraph (Fin 3 × Fin 25),
      (∀ s, F s ≤ G) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (F s₁) (F s₂)) ∧
      (∀ s [DecidableRel (F s).Adj] i u j, j ≠ i →
        (F s).crossDegree (multipartitePart 3 25 j) (i, u) ≤ D i u j ∧
        (F s).crossDegree (multipartitePart 3 25 j) (i, u) ≤ 3) ∧
      (∀ s [DecidableRel (F s).Adj] i u j k, j ≠ i → k ≠ i →
        D i u j - (F s).crossDegree (multipartitePart 3 25 j) (i, u) =
          D i u k - (F s).crossDegree (multipartitePart 3 25 k) (i, u)) := by
  classical
  let G := completeEquipartiteGraph 3 25
  let D : Fin 3 → Fin 25 → Fin 3 → ℕ := fun i _ j ↦ if i ≠ 0 ∧ j = 0 then 3 else 2
  let S : Fin 3 → ℕ := fun i ↦ if i = 0 then 25 else 0
  have hmin : 25 ≤ G.multipartiteMinDegree (multipartitePart 3 25) := by
    refine (le_multipartiteMinDegree_iff_of_card_eq (by decide) G
      (card_multipartitePart 3 25) le_rfl).mpr fun i j hij v hv ↦ ?_
    obtain ⟨u, rfl⟩ : ∃ u : Fin 25, (i, u) = v :=
      ⟨v.2, Prod.ext (mem_multipartitePart_iff.mp hv).symm rfl⟩
    rw [crossDegree_completeEquipartiteGraph hij u]
  refine exists_disjoint_balancing_subgraphs (r := 3) (m := 25) (M := 2) (Δ := 1) (L := 1)
    (dG := 25) (by decide) G hmin D S ?_ ?_ ?_ (by decide)
  · intro i j hij
    dsimp only [D, S]
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i u j k _ _
    dsimp only [D]; split_ifs <;> omega
  · intro i u j _
    dsimp only [D]; split_ifs <;> omega

end Examples

end PaperLib.SimpleGraph
