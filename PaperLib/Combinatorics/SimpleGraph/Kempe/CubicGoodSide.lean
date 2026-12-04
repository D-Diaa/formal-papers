module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.CubicReductions

/-!
# Minimal `2`-Edge-Cut Sides and No-Separating-Pair Lemma for Cubic Graphs

Structural cut lemmas for the bridgeless diamond-free case of the Feghali–Johnson–Paulusma (2017)
cubic Kempe-equivalence theorem:

- `PaperLib.SimpleGraph.Kempe.two_le_card_cutEdges_of_bridgeless`: every proper nonempty vertex
  cut in a finite connected bridgeless graph has at least two crossing edges.
- `PaperLib.SimpleGraph.Kempe.exists_good_side_of_bridgeless_diamondFree`: every finite connected
  bridgeless diamond-free `3`-regular graph is either `3`-connected or has a minimal `2`-edge-cut
  side `S` (`6 ≤ S.card`, `6 ≤ Sᶜ.card`, `(G.induce (Sᶜ : Set V)).Connected`) containing no
  separating pair other than its two boundary vertices `{u₁, u₂}`.

## References

- C. Feghali, M. Johnson, and D. Paulusma, "Kempe equivalence of colourings of cubic graphs",
  *European J. Combin.* **59** (2017), 1–10.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib.SimpleGraph.Kempe

variable {V W : Type*}

/-! ### 1. Minimal `2`-Edge-Cut Side and No-Separating-Pair Lemma -/

private def cutEdges [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) : Finset (V × V) :=
  (A ×ˢ Aᶜ).filter fun p ↦ G.Adj p.1 p.2

private lemma card_cutEdges_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    (cutEdges G Aᶜ).card = (cutEdges G A).card := by
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun p hp ↦ ?_)
  · simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
      compl_compl] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    exact ⟨(p.2, p.1), by simp [cutEdges, hp.1.1, hp.1.2, hp.2.symm], rfl⟩

private lemma exists_cross_of_walk {G : SimpleGraph V} {A : Finset V} :
    ∀ {a b : V}, G.Walk a b → a ∈ A → b ∉ A → ∃ x ∈ A, ∃ y ∉ A, G.Adj x y := by
  intro a b p
  induction p with
  | nil => exact fun ha hb ↦ (hb ha).elim
  | @cons a c _ hac _ ih =>
    intro ha hb
    by_cases hc : c ∈ A
    · exact ih hc hb
    · exact ⟨a, ha, c, hc, hac⟩

/-- In a finite connected bridgeless simple graph, every proper nonempty vertex cut has at least
two crossing edges. -/
theorem two_le_card_cutEdges_of_bridgeless [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hbr : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v)
    {A : Finset V} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    2 ≤ ((A ×ˢ Aᶜ).filter fun p ↦ G.Adj p.1 p.2).card := by
  obtain ⟨a₀, ha₀⟩ := hA; obtain ⟨b₀, hb₀⟩ := hAc
  obtain ⟨p₀⟩ := hconn a₀ b₀
  obtain ⟨u, huA, v, hvA, huv⟩ := exists_cross_of_walk p₀ ha₀ (Finset.mem_compl.mp hb₀)
  obtain ⟨p⟩ := hbr u v huv
  have hcross : ∃ x ∈ A, ∃ y ∉ A, (G.deleteEdges {s(u, v)}).Adj x y :=
    exists_cross_of_walk p huA hvA
  obtain ⟨x, hxA, y, hyA, hxy⟩ := hcross
  have hxy' := deleteEdges_adj.mp hxy
  have hne : (u, v) ≠ (x, y) := fun h ↦ by cases h; exact hxy'.2 (Set.mem_singleton _)
  have hsub : ({(u, v), (x, y)} : Finset (V × V)) ⊆ (A ×ˢ Aᶜ).filter fun p ↦ G.Adj p.1 p.2 := by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [huA, hvA, huv, hxA, hyA, hxy'.1]
  exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)

private lemma twoCut_structure [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v)
    (hdiam : ∀ u v x y, u ≠ v → G.Adj x y → G.Adj u x → G.Adj u y →
      G.Adj v x → G.Adj v y → False)
    {A : Finset V} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) (hcut : (cutEdges G A).card ≤ 2) :
    ∃ u₁ u₂ v₁ v₂ : V, 6 ≤ A.card ∧ u₁ ∈ A ∧ u₂ ∈ A ∧ u₁ ≠ u₂ ∧ v₁ ∉ A ∧ v₂ ∉ A ∧ v₁ ≠ v₂ ∧
      (∀ x ∈ A, ∀ y ∉ A, G.Adj x y ↔ (x = u₁ ∧ y = v₁) ∨ (x = u₂ ∧ y = v₂)) ∧
      (G.induce (Aᶜ : Set V)).Connected := by
  classical
  have hcard2 : (cutEdges G A).card = 2 :=
    le_antisymm hcut (two_le_card_cutEdges_of_bridgeless hconn hbr hA hAc)
  obtain ⟨p₁, p₂, hpne, hpeq⟩ := Finset.card_eq_two.mp hcard2
  rcases p₁ with ⟨u₁, v₁⟩; rcases p₂ with ⟨u₂, v₂⟩
  have hm₁ : (u₁, v₁) ∈ cutEdges G A := hpeq ▸ Finset.mem_insert_self _ _
  have hm₂ : (u₂, v₂) ∈ cutEdges G A :=
    hpeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hm₁ hm₂
  have hiff : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y ↔ (x = u₁ ∧ y = v₁) ∨ (x = u₂ ∧ y = v₂) := by
    intro x hx y hy
    have hmem : (x, y) ∈ cutEdges G A ↔ G.Adj x y := by simp [cutEdges, hx, hy]
    rw [← hmem, hpeq]; simp
  have hu12 : u₁ ≠ u₂ := by
    intro heq; subst heq
    by_cases hAe : (A.erase u₁).Nonempty
    · have hle1 : (cutEdges G (A.erase u₁)).card ≤ 1 := by
        have hsub : cutEdges G (A.erase u₁) ⊆
            (((G.neighborFinset u₁).erase v₁).erase v₂).image (fun w ↦ (w, u₁)) := by
          intro ⟨x, y⟩ hxy
          simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
            Finset.mem_erase] at hxy
          have hyu : y = u₁ := by
            by_contra hyne
            have hyNA : y ∉ A := fun hyA ↦ hxy.1.2 ⟨hyne, hyA⟩
            rcases (hiff x hxy.1.1.2 y hyNA).mp hxy.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
              exact hxy.1.1.1 rfl
          subst hyu
          refine Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨fun h ↦ hm₂.1.2 (h ▸ hxy.1.1.2),
            Finset.mem_erase.mpr ⟨fun h ↦ hm₁.1.2 (h ▸ hxy.1.1.2),
              (mem_neighborFinset G _ _).mpr hxy.2.symm⟩⟩, rfl⟩
        have hv12 : v₁ ≠ v₂ := fun h ↦ hpne (by simp [h])
        have hc : (((G.neighborFinset u₁).erase v₁).erase v₂).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv12.symm,
              (mem_neighborFinset G _ _).mpr hm₂.2⟩),
            Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hm₁.2),
            card_neighborFinset_eq_degree, hreg u₁]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hc.le)
      have hge2 : 2 ≤ (cutEdges G (A.erase u₁)).card :=
        two_le_card_cutEdges_of_bridgeless hconn hbr hAe
          ⟨u₁, Finset.mem_compl.mpr (Finset.notMem_erase _ _)⟩
      omega
    · have hAsing : A = {u₁} := by
        ext z; simp only [Finset.mem_singleton]
        refine ⟨fun hz ↦ by_contra fun hne ↦ hAe ⟨z, Finset.mem_erase.mpr ⟨hne, hz⟩⟩,
          fun h ↦ h ▸ hm₁.1.1⟩
      have hcard3 : (cutEdges G A).card = 3 := by
        have hbij : (cutEdges G A).card = (G.neighborFinset u₁).card :=
          Finset.card_bij (fun p _ ↦ p.2)
            (fun p hp ↦ by
              simp only [cutEdges, hAsing, Finset.mem_filter, Finset.mem_product,
                Finset.mem_singleton, Finset.mem_compl] at hp
              exact (mem_neighborFinset G _ _).mpr (hp.1.1 ▸ hp.2))
            (fun p₁ hp₁ p₂ hp₂ h ↦ by
              simp only [cutEdges, hAsing, Finset.mem_filter, Finset.mem_product,
                Finset.mem_singleton] at hp₁ hp₂
              exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) h)
            (fun w hw ↦ ⟨(u₁, w), by
              have hadj := (mem_neighborFinset G _ _).mp hw
              simp [cutEdges, hAsing, hadj, hadj.ne'], rfl⟩)
        rw [hbij, card_neighborFinset_eq_degree, hreg u₁]
      omega
  have hv12 : v₁ ≠ v₂ := by
    intro heq; subst heq
    have hAc_cut : (cutEdges G Aᶜ).card = 2 := by rw [card_cutEdges_compl, hcard2]
    by_cases hAce : (Aᶜ.erase v₁).Nonempty
    · have hle1 : (cutEdges G (Aᶜ.erase v₁)).card ≤ 1 := by
        have hsub : cutEdges G (Aᶜ.erase v₁) ⊆
            (((G.neighborFinset v₁).erase u₁).erase u₂).image (fun w ↦ (w, v₁)) := by
          intro ⟨x, y⟩ hxy
          simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
            Finset.mem_erase] at hxy
          have hyv : y = v₁ := by
            by_contra hyne
            have hyA : y ∈ A := by_contra fun hyNA ↦ hxy.1.2 ⟨hyne, hyNA⟩
            rcases (hiff y hyA x hxy.1.1.2).mp hxy.2.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
              exact hxy.1.1.1 rfl
          subst hyv
          refine Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨fun h ↦ hxy.1.1.2 (h ▸ hm₂.1.1),
            Finset.mem_erase.mpr ⟨fun h ↦ hxy.1.1.2 (h ▸ hm₁.1.1),
              (mem_neighborFinset G _ _).mpr hxy.2.symm⟩⟩, rfl⟩
        have hc : (((G.neighborFinset v₁).erase u₁).erase u₂).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm,
              (mem_neighborFinset G _ _).mpr hm₂.2.symm⟩),
            Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hm₁.2.symm),
            card_neighborFinset_eq_degree, hreg v₁]
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hc.le)
      have hge2 : 2 ≤ (cutEdges G (Aᶜ.erase v₁)).card :=
        two_le_card_cutEdges_of_bridgeless hconn hbr hAce
          ⟨v₁, Finset.mem_compl.mpr (Finset.notMem_erase _ _)⟩
      omega
    · have hAcsing : Aᶜ = {v₁} := by
        ext z; simp only [Finset.mem_singleton]
        refine ⟨fun hz ↦ by_contra fun hne ↦ hAce ⟨z, Finset.mem_erase.mpr ⟨hne, hz⟩⟩,
          fun h ↦ h ▸ Finset.mem_compl.mpr hm₁.1.2⟩
      have hcard3 : (cutEdges G Aᶜ).card = 3 := by
        have hbij : (cutEdges G Aᶜ).card = (G.neighborFinset v₁).card :=
          Finset.card_bij (fun p _ ↦ p.2)
            (fun p hp ↦ by
              simp only [cutEdges, hAcsing, Finset.mem_filter, Finset.mem_product,
                Finset.mem_singleton, Finset.mem_compl] at hp
              exact (mem_neighborFinset G _ _).mpr (hp.1.1 ▸ hp.2))
            (fun p₁ hp₁ p₂ hp₂ h ↦ by
              simp only [cutEdges, hAcsing, Finset.mem_filter, Finset.mem_product,
                Finset.mem_singleton] at hp₁ hp₂
              exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) h)
            (fun w hw ↦ ⟨(v₁, w), by
              have hadj := (mem_neighborFinset G _ _).mp hw
              simp [cutEdges, hAcsing, hadj, hadj.ne'], rfl⟩)
        rw [hbij, card_neighborFinset_eq_degree, hreg v₁]
      omega
  have hAc_conn : (G.induce (Aᶜ : Set V)).Connected := by
    have : Nonempty (Aᶜ : Set V) := ⟨⟨v₁, hm₁.1.2⟩⟩
    by_contra hdisc
    have hnot : ∃ a b : (Aᶜ : Set V), ¬ (G.induce (Aᶜ : Set V)).Reachable a b := by
      by_contra hall; push Not at hall; exact hdisc (Connected.mk hall)
    obtain ⟨a, b, hab⟩ := hnot
    let C₁ : Finset V := Finset.univ.filter fun z ↦
      ∃ hz : z ∈ (Aᶜ : Set V), (G.induce (Aᶜ : Set V)).Reachable a ⟨z, hz⟩
    let C₂ : Finset V := Aᶜ \ C₁
    have hC₁_sub : C₁ ⊆ Aᶜ := fun z hz ↦ by
      obtain ⟨hz', _⟩ := (Finset.mem_filter.mp hz).2; exact Finset.mem_compl.mpr hz'
    have hC₁_ne : C₁.Nonempty :=
      ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, Reachable.refl _⟩⟩
    have hC₂_ne : C₂.Nonempty :=
      ⟨b.1, Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr b.2, fun h ↦ by
        obtain ⟨_, hr⟩ := (Finset.mem_filter.mp h).2; exact hab hr⟩⟩
    have hC₁_sub_cut : cutEdges G C₁ ⊆ cutEdges G Aᶜ := by
      intro ⟨x, y⟩ hxy; simp only [cutEdges, Finset.mem_filter, Finset.mem_product,
        Finset.mem_compl] at hxy ⊢
      refine ⟨⟨Finset.mem_compl.mp (hC₁_sub hxy.1.1), fun hyAc ↦ hxy.1.2 ?_⟩, hxy.2⟩
      obtain ⟨hx', hrx⟩ := (Finset.mem_filter.mp hxy.1.1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyAc,
        hrx.trans (Adj.reachable (show (G.induce (Aᶜ : Set V)).Adj ⟨x, hx'⟩ ⟨y, hyAc⟩ from hxy.2))⟩
    have hC₂_sub_cut : cutEdges G C₂ ⊆ cutEdges G Aᶜ := by
      intro ⟨x, y⟩ hxy; simp only [cutEdges, Finset.mem_filter, Finset.mem_product,
        Finset.mem_compl] at hxy ⊢
      have hxAc := (Finset.mem_sdiff.mp hxy.1.1).1
      refine ⟨⟨Finset.mem_compl.mp hxAc, fun hyAc ↦ hxy.1.2 ?_⟩, hxy.2⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hyAc, fun hyC₁ ↦
        (Finset.mem_sdiff.mp hxy.1.1).2 ?_⟩
      obtain ⟨hy', hry⟩ := (Finset.mem_filter.mp hyC₁).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp hxAc,
        hry.trans (Adj.reachable (show (G.induce (Aᶜ : Set V)).Adj
          ⟨y, hy'⟩ ⟨x, Finset.mem_compl.mp hxAc⟩ from hxy.2.symm))⟩
    have hdisj : Disjoint (cutEdges G C₁) (cutEdges G C₂) := Finset.disjoint_left.mpr
      fun ⟨x, _⟩ h1 h2 ↦ (Finset.mem_sdiff.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp h2).1).1).2 (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
    have h4 := Finset.card_le_card (Finset.union_subset hC₁_sub_cut hC₂_sub_cut)
    rw [Finset.card_union_of_disjoint hdisj, card_cutEdges_compl, hcard2] at h4
    have h1 : 2 ≤ (cutEdges G C₁).card :=
      two_le_card_cutEdges_of_bridgeless hconn hbr hC₁_ne ⟨u₁, Finset.mem_compl.mpr fun h ↦
        (Finset.mem_compl.mp (hC₁_sub h)) hm₁.1.1⟩
    have h2 : 2 ≤ (cutEdges G C₂).card :=
      two_le_card_cutEdges_of_bridgeless hconn hbr hC₂_ne ⟨u₁, Finset.mem_compl.mpr fun h ↦
        (Finset.mem_compl.mp (Finset.mem_sdiff.mp h).1) hm₁.1.1⟩
    omega
  have hdeg_in : ∀ x : (A : Set V),
      (G.induce (A : Set V)).degree x = if x.1 = u₁ ∨ x.1 = u₂ then 2 else 3 := fun x ↦ by
    let emb : (A : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : ((G.induce (A : Set V)).neighborFinset x).map emb =
        (G.neighborFinset x.1).filter (· ∈ A) := by
      ext z; simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, mem_neighborFinset,
        Finset.mem_filter, Subtype.exists]
      exact ⟨fun ⟨w, hwA, hxw, hwz⟩ ↦ hwz ▸ ⟨hxw, hwA⟩, fun ⟨hxz, hzA⟩ ↦ ⟨z, hzA, hxz, rfl⟩⟩
    have hcard_eq : (G.induce (A : Set V)).degree x =
        ((G.neighborFinset x.1).filter (· ∈ A)).card := by
      rw [← card_neighborFinset_eq_degree, ← Finset.card_map emb, hmap]
    have hsplit : ((G.neighborFinset x.1).filter (· ∈ A)).card +
        ((G.neighborFinset x.1).filter (· ∉ A)).card = 3 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
      have hu : (G.neighborFinset x.1).filter (· ∈ A) ∪
          (G.neighborFinset x.1).filter (· ∉ A) = G.neighborFinset x.1 := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [hu, card_neighborFinset_eq_degree, hreg x.1]
    split_ifs with hx
    · have hout : (G.neighborFinset x.1).filter (· ∉ A) = if x.1 = u₁ then {v₁} else {v₂} := by
        ext y; simp only [Finset.mem_filter, mem_neighborFinset]
        split_ifs with h1
        · rw [Finset.mem_singleton]
          refine ⟨fun ⟨hadj, hy⟩ ↦ ?_, fun hy ↦ hy ▸ ⟨h1 ▸ hm₁.2, hm₁.1.2⟩⟩
          rcases (hiff x.1 x.2 y hy).mp hadj with ⟨_, rfl⟩ | ⟨h2, _⟩
          · rfl
          · exact (hu12 (h1.symm.trans h2)).elim
        · have h2 : x.1 = u₂ := hx.resolve_left h1
          rw [Finset.mem_singleton]
          refine ⟨fun ⟨hadj, hy⟩ ↦ ?_, fun hy ↦ hy ▸ ⟨h2 ▸ hm₂.2, hm₂.1.2⟩⟩
          rcases (hiff x.1 x.2 y hy).mp hadj with ⟨h1', _⟩ | ⟨_, rfl⟩
          · exact (h1 h1').elim
          · rfl
      have hc1 : ((G.neighborFinset x.1).filter (· ∉ A)).card = 1 := by
        rw [hout]; split_ifs <;> simp
      omega
    · have hout : (G.neighborFinset x.1).filter (· ∉ A) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro y hy hyNA
        rcases (hiff x.1 x.2 y hyNA).mp ((mem_neighborFinset G _ _).mp hy) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact hx (by tauto)
      rw [hout, Finset.card_empty] at hsplit; omega
  have hge6 : 6 ≤ A.card := by
    have hge2 : 2 ≤ A.card := by
      have := Finset.card_le_card (show ({u₁, u₂} : Finset V) ⊆ A from fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exacts [hm₁.1.1, hm₂.1.1])
      rwa [Finset.card_pair hu12] at this
    have hsum_even : Even (∑ x : (A : Set V), (G.induce (A : Set V)).degree x) := by
      rw [SimpleGraph.sum_degrees_eq_twice_card_edges]; exact even_two_mul _
    have hsum_val : ∑ x : (A : Set V), (G.induce (A : Set V)).degree x = 3 * A.card - 2 := by
      have hrew : ∑ x : (A : Set V), (G.induce (A : Set V)).degree x + 2 =
          ∑ _x : (A : Set V), 3 := by
        let S₂ : Finset (A : Set V) := {⟨u₁, hm₁.1.1⟩, ⟨u₂, hm₂.1.1⟩}
        have hne_sub : (⟨u₁, hm₁.1.1⟩ : (A : Set V)) ≠ ⟨u₂, hm₂.1.1⟩ :=
          fun h ↦ hu12 (congrArg Subtype.val h)
        have hadd : ∀ x : (A : Set V),
            (G.induce (A : Set V)).degree x + (if x ∈ S₂ then 1 else 0) = 3 := fun x ↦ by
          rw [hdeg_in x]
          by_cases hx : x.1 = u₁ ∨ x.1 = u₂
          · have hm : x ∈ S₂ := by
              simp only [S₂, Finset.mem_insert, Finset.mem_singleton]
              rcases hx with h | h
              · exact Or.inl (Subtype.ext h)
              · exact Or.inr (Subtype.ext h)
            simp [hx, hm]
          · have hm : x ∉ S₂ := fun hm ↦ by
              simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hm
              exact hx (hm.imp (congrArg Subtype.val) (congrArg Subtype.val))
            simp [hx, hm]
        calc ∑ x : (A : Set V), (G.induce (A : Set V)).degree x + 2
            = ∑ x : (A : Set V), (G.induce (A : Set V)).degree x +
                ∑ x : (A : Set V), (if x ∈ S₂ then 1 else 0) := by
              rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Nat.cast_id, Finset.card_pair hne_sub]
          _ = ∑ x : (A : Set V), ((G.induce (A : Set V)).degree x +
                (if x ∈ S₂ then 1 else 0)) := (Finset.sum_add_distrib).symm
          _ = ∑ _x : (A : Set V), 3 := Finset.sum_congr rfl fun x _ ↦ hadd x
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hrew
      have hcardA : Fintype.card (A : Set V) = A.card := by simp
      rw [hcardA] at hrew; omega
    have hcardA : Fintype.card (A : Set V) = A.card := by simp
    have hne2 : A.card ≠ 2 := fun h2 ↦ by
      have hd := hdeg_in ⟨u₁, hm₁.1.1⟩; simp only [true_or, ↓reduceIte] at hd
      have hlt := (G.induce (A : Set V)).degree_lt_card_verts ⟨u₁, hm₁.1.1⟩
      rw [hcardA, h2] at hlt; omega
    have hne4 : A.card ≠ 4 := fun h4 ↦ by
      have hrem : ((A.erase u₁).erase u₂).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, hm₂.1.1⟩),
          Finset.card_erase_of_mem hm₁.1.1, h4]
      obtain ⟨x, y, hxy_ne, hxy_eq⟩ := Finset.card_eq_two.mp hrem
      have hxA : x ∈ A := Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (hxy_eq ▸ Finset.mem_insert_self _ _))
      have hyA : y ∈ A := Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hxne : x ≠ u₁ ∧ x ≠ u₂ := by
        have hm := hxy_eq ▸ Finset.mem_insert_self x {y}
        exact ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1, (Finset.mem_erase.mp hm).1⟩
      have hyne : y ≠ u₁ ∧ y ≠ u₂ := by
        have hm := hxy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        exact ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1, (Finset.mem_erase.mp hm).1⟩
      have hadj_all : ∀ w ∈ ({x, y} : Finset V), ∀ z ∈ A, z ≠ w → G.Adj w z := by
        intro w hw z hz hzw
        have hwA : w ∈ A := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have hwn : w ≠ u₁ ∧ w ≠ u₂ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have hdw : (G.induce (A : Set V)).degree ⟨w, hwA⟩ = 3 := by
          rw [hdeg_in ⟨w, hwA⟩]; simp [hwn.1, hwn.2]
        have hsub : ((G.induce (A : Set V)).neighborFinset ⟨w, hwA⟩) =
            Finset.univ.erase ⟨w, hwA⟩ := by
          refine Finset.eq_of_subset_of_card_le (fun t ht ↦ Finset.mem_erase.mpr
            ⟨((mem_neighborFinset (G.induce (A : Set V)) _ _).mp ht).ne', Finset.mem_univ _⟩) ?_
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardA,
            h4, card_neighborFinset_eq_degree, hdw]
        have hm : (⟨z, hz⟩ : (A : Set V)) ∈ (G.induce (A : Set V)).neighborFinset ⟨w, hwA⟩ := by
          rw [hsub]
          exact Finset.mem_erase.mpr ⟨fun h ↦ hzw (congrArg Subtype.val h), Finset.mem_univ _⟩
        exact (mem_neighborFinset (G.induce (A : Set V)) _ _).mp hm
      exact hdiam u₁ u₂ x y hu12
        (hadj_all x (Finset.mem_insert_self _ _) y hyA hxy_ne.symm)
        (hadj_all x (Finset.mem_insert_self _ _) u₁ hm₁.1.1 hxne.1.symm).symm
        (hadj_all y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          u₁ hm₁.1.1 hyne.1.symm).symm
        (hadj_all x (Finset.mem_insert_self _ _) u₂ hm₂.1.1 hxne.2.symm).symm
        (hadj_all y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          u₂ hm₂.1.1 hyne.2.symm).symm
    obtain ⟨k, hk⟩ := hsum_even; rw [hsum_val] at hk; omega
  exact ⟨u₁, u₂, v₁, v₂, hge6, hm₁.1.1, hm₂.1.1, hu12, hm₁.1.2, hm₂.1.2, hv12, hiff, hAc_conn⟩

private lemma exists_twoCut_of_comp_split [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v)
    {a b : V} (hab : a ≠ b) {C₁ : Finset V} (hC₁_ne : C₁.Nonempty)
    (haC₁ : a ∉ C₁) (hbC₁ : b ∉ C₁)
    (hC₀_ne : (({a, b} : Finset V)ᶜ \ C₁).Nonempty)
    (hno : ∀ x ∈ C₁, ∀ y ∈ ({a, b} : Finset V)ᶜ \ C₁, ¬ G.Adj x y) :
    (cutEdges G C₁).card ≤ 2 ∨ (cutEdges G (insert a C₁)).card ≤ 2 ∨
    (cutEdges G (insert b C₁)).card ≤ 2 ∨ (cutEdges G (insert a (insert b C₁))).card ≤ 2 := by
  let C₀ : Finset V := ({a, b} : Finset V)ᶜ \ C₁
  have hpart : ∀ z : V, z ∈ C₁ ∨ z ∈ C₀ ∨ z = a ∨ z = b := fun z ↦ by
    by_cases h1 : z = a; · exact Or.inr (Or.inr (Or.inl h1))
    by_cases h2 : z = b; · exact Or.inr (Or.inr (Or.inr h2))
    by_cases h3 : z ∈ C₁; · exact Or.inl h3
    exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (by simp [h1, h2]), h3⟩))
  have hdisj01 : ∀ z, z ∈ C₁ → z ∉ C₀ := fun z hz h ↦ (Finset.mem_sdiff.mp h).2 hz
  have haC₀ : a ∉ C₀ := fun h ↦ (Finset.mem_compl.mp (Finset.mem_sdiff.mp h).1) (by simp)
  have hbC₀ : b ∉ C₀ := fun h ↦ (Finset.mem_compl.mp (Finset.mem_sdiff.mp h).1) (by simp)
  let na1 := ((G.neighborFinset a).filter (· ∈ C₁)).card
  let na0 := ((G.neighborFinset a).filter (· ∈ C₀)).card
  let nb1 := ((G.neighborFinset b).filter (· ∈ C₁)).card
  let nb0 := ((G.neighborFinset b).filter (· ∈ C₀)).card
  have ha_le : na1 + na0 ≤ 3 := by
    have hdisj : Disjoint ((G.neighborFinset a).filter (· ∈ C₁))
        ((G.neighborFinset a).filter (· ∈ C₀)) := Finset.disjoint_left.mpr fun z h1 h2 ↦
      hdisj01 z (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans (by rw [card_neighborFinset_eq_degree, hreg a])
  have hb_le : nb1 + nb0 ≤ 3 := by
    have hdisj : Disjoint ((G.neighborFinset b).filter (· ∈ C₁))
        ((G.neighborFinset b).filter (· ∈ C₀)) := Finset.disjoint_left.mpr fun z h1 h2 ↦
      hdisj01 z (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans (by rw [card_neighborFinset_eq_degree, hreg b])
  have hcut_C₁ : (cutEdges G C₁).card = na1 + nb1 := by
    have heq : cutEdges G C₁ =
        (((G.neighborFinset a).filter (· ∈ C₁)).image (fun x ↦ (x, a))) ∪
        (((G.neighborFinset b).filter (· ∈ C₁)).image (fun x ↦ (x, b))) := by
      ext ⟨x, y⟩; simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
        Finset.mem_union, Finset.mem_image, mem_neighborFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxC₁, hyN⟩, hxy⟩
        rcases hpart y with hy | hy | rfl | rfl
        · exact (hyN hy).elim
        · exact (hno x hxC₁ y hy hxy).elim
        · exact Or.inl ⟨x, ⟨hxy.symm, hxC₁⟩, rfl, rfl⟩
        · exact Or.inr ⟨x, ⟨hxy.symm, hxC₁⟩, rfl, rfl⟩
      · rintro (⟨x', ⟨h1, h2⟩, rfl, rfl⟩ | ⟨x', ⟨h1, h2⟩, rfl, rfl⟩)
        · exact ⟨⟨h2, haC₁⟩, h1.symm⟩
        · exact ⟨⟨h2, hbC₁⟩, h1.symm⟩
    rw [heq, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    exact Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hab ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
  have hcut_C₀ : (cutEdges G C₀).card = na0 + nb0 := by
    have heq : cutEdges G C₀ =
        (((G.neighborFinset a).filter (· ∈ C₀)).image (fun x ↦ (x, a))) ∪
        (((G.neighborFinset b).filter (· ∈ C₀)).image (fun x ↦ (x, b))) := by
      ext ⟨x, y⟩; simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
        Finset.mem_union, Finset.mem_image, mem_neighborFinset, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxC₀, hyN⟩, hxy⟩
        rcases hpart y with hy | hy | rfl | rfl
        · exact (hno y hy x hxC₀ hxy.symm).elim
        · exact (hyN hy).elim
        · exact Or.inl ⟨x, ⟨hxy.symm, hxC₀⟩, rfl, rfl⟩
        · exact Or.inr ⟨x, ⟨hxy.symm, hxC₀⟩, rfl, rfl⟩
      · rintro (⟨x', ⟨h1, h2⟩, rfl, rfl⟩ | ⟨x', ⟨h1, h2⟩, rfl, rfl⟩)
        · exact ⟨⟨h2, haC₀⟩, h1.symm⟩
        · exact ⟨⟨h2, hbC₀⟩, h1.symm⟩
    rw [heq, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    exact Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hab ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
  have hC₀_compl : C₀ᶜ = insert a (insert b C₁) := by
    ext z; simp only [C₀, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hge1 : 2 ≤ na1 + nb1 :=
    hcut_C₁ ▸ two_le_card_cutEdges_of_bridgeless hconn hbr hC₁_ne ⟨a, Finset.mem_compl.mpr haC₁⟩
  have hge0 : 2 ≤ na0 + nb0 :=
    hcut_C₀ ▸ two_le_card_cutEdges_of_bridgeless hconn hbr hC₀_ne ⟨a, Finset.mem_compl.mpr haC₀⟩
  by_cases h1 : na1 + nb1 ≤ 2
  · exact Or.inl (hcut_C₁.symm ▸ h1)
  by_cases h0 : na0 + nb0 ≤ 2
  · exact Or.inr (Or.inr (Or.inr (by rw [← hC₀_compl, card_cutEdges_compl, hcut_C₀]; exact h0)))
  have hnab : ¬ G.Adj a b := fun hadj ↦ by
    have hdisj : Disjoint ((G.neighborFinset a).filter (· ∈ C₁))
        ((G.neighborFinset a).filter (· ∈ C₀)) := Finset.disjoint_left.mpr fun z h1 h2 ↦
      hdisj01 z (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hsub : ((G.neighborFinset a).filter (· ∈ C₁)) ∪ ((G.neighborFinset a).filter (· ∈ C₀)) ⊆
        (G.neighborFinset a).erase b := Finset.union_subset
      (fun z hz ↦ Finset.mem_erase.mpr ⟨fun h ↦ hbC₁ (h ▸ (Finset.mem_filter.mp hz).2),
        (Finset.mem_filter.mp hz).1⟩)
      (fun z hz ↦ Finset.mem_erase.mpr ⟨fun h ↦ hbC₀ (h ▸ (Finset.mem_filter.mp hz).2),
        (Finset.mem_filter.mp hz).1⟩)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hadj),
      card_neighborFinset_eq_degree, hreg a] at hle
    omega
  have hcut_a : (cutEdges G (insert a C₁)).card ≤ nb1 + na0 := by
    have hsub : cutEdges G (insert a C₁) ⊆
        (((G.neighborFinset b).filter (· ∈ C₁)).image (fun x ↦ (x, b))) ∪
        (((G.neighborFinset a).filter (· ∈ C₀)).image (fun y ↦ (a, y))) := by
      intro ⟨x, y⟩ hxy
      simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
        Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_neighborFinset,
        Prod.mk.injEq] at hxy ⊢
      rcases hxy.1.1 with rfl | hxC₁
      · rcases hpart y with hy | hy | rfl | rfl
        · exact (hxy.1.2 (Or.inr hy)).elim
        · exact Or.inr ⟨y, ⟨hxy.2, hy⟩, rfl, rfl⟩
        · exact (hxy.2.ne rfl).elim
        · exact (hnab hxy.2).elim
      · rcases hpart y with hy | hy | rfl | rfl
        · exact (hxy.1.2 (Or.inr hy)).elim
        · exact (hno x hxC₁ y hy hxy.2).elim
        · exact (hxy.1.2 (Or.inl rfl)).elim
        · exact Or.inl ⟨x, ⟨hxy.2.symm, hxC₁⟩, rfl, rfl⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  have hcut_b : (cutEdges G (insert b C₁)).card ≤ na1 + nb0 := by
    have hsub : cutEdges G (insert b C₁) ⊆
        (((G.neighborFinset a).filter (· ∈ C₁)).image (fun x ↦ (x, a))) ∪
        (((G.neighborFinset b).filter (· ∈ C₀)).image (fun y ↦ (b, y))) := by
      intro ⟨x, y⟩ hxy
      simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
        Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_neighborFinset,
        Prod.mk.injEq] at hxy ⊢
      rcases hxy.1.1 with rfl | hxC₁
      · rcases hpart y with hy | hy | rfl | rfl
        · exact (hxy.1.2 (Or.inr hy)).elim
        · exact Or.inr ⟨y, ⟨hxy.2, hy⟩, rfl, rfl⟩
        · exact (hnab hxy.2.symm).elim
        · exact (hxy.2.ne rfl).elim
      · rcases hpart y with hy | hy | rfl | rfl
        · exact (hxy.1.2 (Or.inr hy)).elim
        · exact (hno x hxC₁ y hy hxy.2).elim
        · exact Or.inl ⟨x, ⟨hxy.2.symm, hxC₁⟩, rfl, rfl⟩
        · exact (hxy.1.2 (Or.inl rfl)).elim
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  by_cases h2 : nb1 + na0 ≤ 2
  · exact Or.inr (Or.inl (hcut_a.trans h2))
  · exact Or.inr (Or.inr (Or.inl (hcut_b.trans (by omega))))

/-- **Minimal `2`-edge-cut side and no-separating-pair lemma**: in any finite connected bridgeless
diamond-free `3`-regular simple graph `G`, either `G - {a, b}` is connected for every pair `a ≠ b`,
or there exists a minimal `2`-edge-cut side `S` (`6 ≤ |S| ≤ |Sᶜ|`) with connected complement `Sᶜ`
and unique cut-edge matching `{u₁ v₁, u₂ v₂}` (`u₁ ≠ u₂ ∈ S`, `v₁ ≠ v₂ ∉ S`) such that `G - {a, b}`
is connected for every pair `a ≠ b ∈ S` with `{a, b} ≠ {u₁, u₂}`. -/
theorem exists_good_side_of_bridgeless_diamondFree [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v)
    (hdiam : ∀ u v x y, u ≠ v → G.Adj x y → G.Adj u x → G.Adj u y →
      G.Adj v x → G.Adj v y → False) :
    (∀ a b : V, a ≠ b → (G.induce ({a, b}ᶜ : Set V)).Connected) ∨
    (∃ (S : Finset V) (u₁ u₂ v₁ v₂ : V),
      6 ≤ S.card ∧ 6 ≤ Sᶜ.card ∧ u₁ ∈ S ∧ u₂ ∈ S ∧ u₁ ≠ u₂ ∧ v₁ ∉ S ∧ v₂ ∉ S ∧ v₁ ≠ v₂ ∧
      (G.induce (Sᶜ : Set V)).Connected ∧
      (∀ x ∈ S, ∀ y ∉ S, G.Adj x y ↔ (x = u₁ ∧ y = v₁) ∨ (x = u₂ ∧ y = v₂)) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ ((a = u₁ ∧ b = u₂) ∨ (a = u₂ ∧ b = u₁)) →
        (G.induce ({a, b}ᶜ : Set V)).Connected)) := by
  classical
  let cuts : Finset (Finset V) :=
    Finset.univ.filter fun A ↦ A.Nonempty ∧ Aᶜ.Nonempty ∧ (cutEdges G A).card ≤ 2
  by_cases hcuts : cuts.Nonempty
  · obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image cuts Finset.card hcuts
    obtain ⟨hSne, hScne, hScut⟩ := (Finset.mem_filter.mp hSmem).2
    obtain ⟨u₁, u₂, v₁, v₂, hge6, hu₁, hu₂, hu12, hv₁, hv₂, hv12, hiff, hSc_conn⟩ :=
      twoCut_structure hconn hreg hbr hdiam hSne hScne hScut
    have hSc_ge6 : 6 ≤ Sᶜ.card := by
      have hSc_mem : Sᶜ ∈ cuts := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hScne, by simpa using hSne, by rw [card_cutEdges_compl]; exact hScut⟩
      exact hge6.trans (hSmin Sᶜ hSc_mem)
    refine Or.inr ⟨S, u₁, u₂, v₁, v₂, hge6, hSc_ge6, hu₁, hu₂, hu12, hv₁, hv₂, hv12, hSc_conn,
      hiff, fun a ha b hb hab hnotu ↦ ?_⟩
    by_contra hdisc
    have hv₁ab : v₁ ∈ ({a, b}ᶜ : Set V) := fun h ↦ by rcases h with rfl | rfl <;> tauto
    have hnot : ∃ z : ({a, b}ᶜ : Set V),
        ¬ (G.induce ({a, b}ᶜ : Set V)).Reachable ⟨v₁, hv₁ab⟩ z := by
      by_contra hall; push Not at hall
      have : Nonempty ({a, b}ᶜ : Set V) := ⟨⟨v₁, hv₁ab⟩⟩
      exact hdisc (Connected.mk fun x y ↦ (hall x).symm.trans (hall y))
    obtain ⟨z₀, hz₀⟩ := hnot
    let C₁ : Finset V := Finset.univ.filter fun z ↦
      ∃ hz : z ∈ ({a, b}ᶜ : Set V), (G.induce ({a, b}ᶜ : Set V)).Reachable z₀ ⟨z, hz⟩
    have hC₁_ne : C₁.Nonempty :=
      ⟨z₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z₀.2, Reachable.refl _⟩⟩
    have haC₁ : a ∉ C₁ := fun h ↦ (Finset.mem_filter.mp h).2.1 (Or.inl rfl)
    have hbC₁ : b ∉ C₁ := fun h ↦ (Finset.mem_filter.mp h).2.1 (Or.inr rfl)
    have hSc_notC₁ : ∀ w ∉ S, w ∉ C₁ := fun w hw hwC₁ ↦ by
      obtain ⟨hwab, hrzw⟩ := (Finset.mem_filter.mp hwC₁).2
      obtain ⟨p⟩ := hSc_conn ⟨v₁, hv₁⟩ ⟨w, hw⟩
      let φ : G.induce (Sᶜ : Set V) →g G.induce ({a, b}ᶜ : Set V) :=
        { toFun := fun t ↦ ⟨t.1, fun h ↦ by rcases h with rfl | rfl <;> exact t.2 (by assumption)⟩
          map_rel' := id }
      exact hz₀ ((p.map φ).reachable.trans hrzw.symm)
    have hC₁_sub_S : C₁ ⊆ S := fun w hw ↦ by_contra fun hwNS ↦ hSc_notC₁ w hwNS hw
    have hC₀_ne : (({a, b} : Finset V)ᶜ \ C₁).Nonempty :=
      ⟨v₁, Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (by
        simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> tauto),
        hSc_notC₁ v₁ hv₁⟩⟩
    have hno : ∀ x ∈ C₁, ∀ y ∈ ({a, b} : Finset V)ᶜ \ C₁, ¬ G.Adj x y := fun x hx y hy hxy ↦ by
      obtain ⟨_, hrx⟩ := (Finset.mem_filter.mp hx).2
      have hyab : y ∈ ({a, b}ᶜ : Set V) := fun h ↦ by
        have hm := Finset.mem_compl.mp (Finset.mem_sdiff.mp hy).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm h
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hyab, hrx.trans (Adj.reachable hxy)⟩)
    have hlt_min : ∀ T : Finset V, T.Nonempty → Tᶜ.Nonempty → T.card < S.card →
        ¬ (cutEdges G T).card ≤ 2 := fun T hT hTc hlt hle ↦ by
      have hm : T ∈ cuts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hTc, hle⟩
      have := hSmin T hm; omega
    have hcard_C₁ : C₁.card ≤ S.card - 2 := by
      have hsub : C₁ ⊆ (S.erase a).erase b := fun w hw ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hbC₁ (h ▸ hw), Finset.mem_erase.mpr ⟨fun h ↦ haC₁ (h ▸ hw),
          hC₁_sub_S hw⟩⟩
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha] at hle
    rcases exists_twoCut_of_comp_split hconn hreg hbr hab hC₁_ne haC₁ hbC₁ hC₀_ne hno with
      h1 | h2 | h3 | h4
    · exact hlt_min C₁ hC₁_ne ⟨v₁, Finset.mem_compl.mpr (hSc_notC₁ v₁ hv₁)⟩ (by omega) h1
    · exact hlt_min (insert a C₁) (Finset.insert_nonempty _ _)
        ⟨v₁, Finset.mem_compl.mpr fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | hm
          exacts [hv₁ ha, hSc_notC₁ v₁ hv₁ hm]⟩
        (by rw [Finset.card_insert_of_notMem haC₁]; omega) h2
    · exact hlt_min (insert b C₁) (Finset.insert_nonempty _ _)
        ⟨v₁, Finset.mem_compl.mpr fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | hm
          exacts [hv₁ hb, hSc_notC₁ v₁ hv₁ hm]⟩
        (by rw [Finset.card_insert_of_notMem hbC₁]; omega) h3
    · have hex_u : ∃ u ∈ S, u ∉ insert a (insert b C₁) := by
        by_cases hu₁_ab : u₁ ≠ a ∧ u₁ ≠ b
        · refine ⟨u₁, hu₁, fun hm ↦ ?_⟩
          have hu₁C₁ : u₁ ∈ C₁ := by
            simp only [Finset.mem_insert] at hm; rcases hm with h | h | h
            · exact (hu₁_ab.1 h).elim
            · exact (hu₁_ab.2 h).elim
            · exact h
          exact hno u₁ hu₁C₁ v₁ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (by
            simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> tauto),
            hSc_notC₁ v₁ hv₁⟩) ((hiff u₁ hu₁ v₁ hv₁).mpr (Or.inl ⟨rfl, rfl⟩))
        · have hu₂_ab : u₂ ≠ a ∧ u₂ ≠ b := by
            have : u₁ = a ∨ u₁ = b := by tauto
            rcases this with rfl | rfl
            · exact ⟨hu12.symm, fun h ↦ hnotu (Or.inl ⟨rfl, h.symm⟩)⟩
            · exact ⟨fun h ↦ hnotu (Or.inr ⟨h.symm, rfl⟩), hu12.symm⟩
          refine ⟨u₂, hu₂, fun hm ↦ ?_⟩
          have hu₂C₁ : u₂ ∈ C₁ := by
            simp only [Finset.mem_insert] at hm; rcases hm with h | h | h
            · exact (hu₂_ab.1 h).elim
            · exact (hu₂_ab.2 h).elim
            · exact h
          exact hno u₂ hu₂C₁ v₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (by
            simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> tauto),
            hSc_notC₁ v₂ hv₂⟩) ((hiff u₂ hu₂ v₂ hv₂).mpr (Or.inr ⟨rfl, rfl⟩))
      obtain ⟨u, huS, huN⟩ := hex_u
      have hsub : insert a (insert b C₁) ⊆ S.erase u := fun w hw ↦
        Finset.mem_erase.mpr ⟨fun h ↦ huN (h ▸ hw), by
          simp only [Finset.mem_insert] at hw
          rcases hw with rfl | rfl | hw; exacts [ha, hb, hC₁_sub_S hw]⟩
      have hlt : (insert a (insert b C₁)).card < S.card :=
        (Finset.card_le_card hsub).trans_lt (by rw [Finset.card_erase_of_mem huS]; omega)
      exact hlt_min _ (Finset.insert_nonempty _ _)
        ⟨v₁, Finset.mem_compl.mpr fun h ↦ by
          simp only [Finset.mem_insert] at h
          rcases h with rfl | rfl | hm
          exacts [hv₁ ha, hv₁ hb, hSc_notC₁ v₁ hv₁ hm]⟩
        hlt h4
  · left; intro a b hab
    by_contra hdisc
    have hcard_ge4 : 4 ≤ Fintype.card V := by
      have hlt := G.degree_lt_card_verts a; rw [hreg a] at hlt; exact hlt
    have hex_ne : Nonempty ({a, b}ᶜ : Set V) := by
      have hcard_pos : 0 < (({a, b} : Finset V)ᶜ).card := by
        rw [Finset.card_compl, Finset.card_pair hab]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_pos
      exact ⟨⟨z, fun h ↦ (Finset.mem_compl.mp hz) (by
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact h)⟩⟩
    have hnot : ∃ x y : ({a, b}ᶜ : Set V), ¬ (G.induce ({a, b}ᶜ : Set V)).Reachable x y := by
      by_contra hall; push Not at hall; exact hdisc (Connected.mk hall)
    obtain ⟨x₀, y₀, hxy₀⟩ := hnot
    let C₁ : Finset V := Finset.univ.filter fun z ↦
      ∃ hz : z ∈ ({a, b}ᶜ : Set V), (G.induce ({a, b}ᶜ : Set V)).Reachable x₀ ⟨z, hz⟩
    have hC₁_ne : C₁.Nonempty :=
      ⟨x₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀.2, Reachable.refl _⟩⟩
    have haC₁ : a ∉ C₁ := fun h ↦ (Finset.mem_filter.mp h).2.1 (Or.inl rfl)
    have hbC₁ : b ∉ C₁ := fun h ↦ (Finset.mem_filter.mp h).2.1 (Or.inr rfl)
    have hy₀N : y₀.1 ∉ C₁ := fun h ↦ hxy₀ (Finset.mem_filter.mp h).2.2
    have hC₀_ne : (({a, b} : Finset V)ᶜ \ C₁).Nonempty :=
      ⟨y₀.1, Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (by
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact y₀.2), hy₀N⟩⟩
    have hno : ∀ x ∈ C₁, ∀ y ∈ ({a, b} : Finset V)ᶜ \ C₁, ¬ G.Adj x y := fun x hx y hy hxy ↦ by
      obtain ⟨_, hrx⟩ := (Finset.mem_filter.mp hx).2
      have hyab : y ∈ ({a, b}ᶜ : Set V) := fun h ↦ by
        have hm := Finset.mem_compl.mp (Finset.mem_sdiff.mp hy).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm h
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hyab, hrx.trans (Adj.reachable hxy)⟩)
    have hno_cut : ∀ T : Finset V, T.Nonempty → Tᶜ.Nonempty → ¬ (cutEdges G T).card ≤ 2 :=
      fun T hT hTc hle ↦ hcuts ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hTc, hle⟩⟩
    rcases exists_twoCut_of_comp_split hconn hreg hbr hab hC₁_ne haC₁ hbC₁ hC₀_ne hno with
      h1 | h2 | h3 | h4
    · exact hno_cut C₁ hC₁_ne ⟨y₀.1, Finset.mem_compl.mpr hy₀N⟩ h1
    · exact hno_cut (insert a C₁) (Finset.insert_nonempty _ _)
        ⟨y₀.1, Finset.mem_compl.mpr fun h ↦ by
          rcases Finset.mem_insert.mp h with h' | hm
          · exact y₀.2 (Or.inl h')
          · exact hy₀N hm⟩ h2
    · exact hno_cut (insert b C₁) (Finset.insert_nonempty _ _)
        ⟨y₀.1, Finset.mem_compl.mpr fun h ↦ by
          rcases Finset.mem_insert.mp h with h' | hm
          · exact y₀.2 (Or.inr h')
          · exact hy₀N hm⟩ h3
    · exact hno_cut (insert a (insert b C₁)) (Finset.insert_nonempty _ _)
        ⟨y₀.1, Finset.mem_compl.mpr fun h ↦ by
          simp only [Finset.mem_insert] at h
          rcases h with h' | h' | hm
          · exact y₀.2 (Or.inl h')
          · exact y₀.2 (Or.inr h')
          · exact hy₀N hm⟩ h4

end PaperLib.SimpleGraph.Kempe
