module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.Mixing
public import Mathlib.Combinatorics.SimpleGraph.Prod

import PaperLib.Combinatorics.SimpleGraph.Kempe.CubicTriangleIndep

/-!
# Feghali–Johnson–Paulusma Cubic Kempe Equivalence

Complete standard-axioms proof of the Feghali–Johnson–Paulusma (2017) theorem on Kempe
equivalence of `3`-colorings of finite connected cubic graphs
(`SimpleGraph.feghaliJohnsonPaulusma_isListSwappable_const_three`), together with
arbitrary-color-list and `Fin 3` lifts and unconditional sharpness and positive witnesses on
`K_4`, the `3`-prism `K_2 □ K_3`, and `K_{3,3}`.

## Main declarations

- **Feghali–Johnson–Paulusma theorem**:
  `SimpleGraph.feghaliJohnsonPaulusma_isListSwappable_const_three`.
- **Arbitrary-color-list and `Fin 3` lifts**:
  `SimpleGraph.feghaliJohnsonPaulusma_isListSwappable_of_forall_list_eq`,
  `SimpleGraph.feghaliJohnsonPaulusma_listKempeEquiv_fin_three`.
- **Sharpness & `[Nontrivial]` witnesses**:
  - `K_4`: `SimpleGraph.isRegularOfDegree_completeGraph_four`,
    `SimpleGraph.isEmpty_iso_prism_completeGraph_four`,
    `SimpleGraph.not_isListSwappable_completeGraph_four_const_three`,
    `SimpleGraph.not_isKSwappable_completeGraph_four_three`.
  - `3`-prism `K_2 □ K_3`: `SimpleGraph.connected_prism`, `SimpleGraph.isRegularOfDegree_prism`,
    `SimpleGraph.isEmpty_iso_completeGraph_four_prism`,
    `SimpleGraph.hasListColoring_and_not_isListSwappable_prism_const_three`,
    `SimpleGraph.not_isKSwappable_prism_three`.
  - Positive cubic witness `K_{3,3}`:
    `SimpleGraph.connected_completeBipartiteGraph_three_three`,
    `SimpleGraph.isRegularOfDegree_completeBipartiteGraph_self`,
    `SimpleGraph.isEmpty_iso_completeGraph_four_completeBipartiteGraph_three_three`,
    `SimpleGraph.isEmpty_iso_prism_completeBipartiteGraph_three_three`,
    `SimpleGraph.isListSwappable_completeBipartiteGraph_three_three_const_three`.
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Feghali–Johnson–Paulusma Cubic Kempe-Equivalence Theorem and Polymorphic Lifts -/

section CanonicalTheorem

open PaperLib.SimpleGraph.Kempe

private theorem feghaliJohnsonPaulusma_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hk4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    (hprism : IsEmpty (G ≃g ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))))) :
    G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  classical
  by_cases hbr : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v
  swap
  · push Not at hbr
    obtain ⟨u, v, huv, hnr⟩ := hbr
    exact isListSwappable_const_three_of_hasBridge hconn hreg hk4 huv hnr
  by_cases hdiam : ∀ u v a b, u ≠ v → G.Adj a b → G.Adj u a → G.Adj u b →
      G.Adj v a → G.Adj v b → False
  swap
  · push Not at hdiam
    obtain ⟨u, v, a, b, huv, hab, hua, hub, hva, hvb, _⟩ := hdiam
    exact isListSwappable_const_three_of_hasDiamond hconn hreg hk4 huv hab hua hub hva hvb
  rcases exists_good_side_of_bridgeless_diamondFree hconn hreg hbr hdiam with
    h3conn | ⟨S, u₁, u₂, v₁, v₂, hS6, hSc6, hu₁, hu₂, hu12, hv₁, hv₂, hv12,
      hSc_conn, hcut_iff, hgood⟩
  · -- Case 1: `G - {a, b}` is connected for every pair `a ≠ b`.
    by_cases htri : ∃ x y z : V, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z
    · obtain ⟨x, y, z, hxy, hxz, hyz⟩ := htri
      obtain ⟨x', hxx', hx'y, hx'z, _⟩ := third_neighbor_of_cubic hreg hxy hxz hyz.ne
      exact isListSwappable_const_three_of_triangle hconn hreg hbr hdiam hprism
        hxy hxz hyz hxx' hx'y hx'z (h3conn x' y hx'y) (h3conn x' z hx'z)
    · obtain ⟨x⟩ := hconn.nonempty
      have hcard : (G.neighborFinset x).card = 3 := by rw [card_neighborFinset_eq_degree, hreg x]
      obtain ⟨y₁, y₂, y₃, h12, h13, h23, hNx⟩ := Finset.card_eq_three.mp hcard
      have hxy₁ : G.Adj x y₁ := (mem_neighborFinset G _ _).mp (hNx ▸ by simp)
      have hxy₂ : G.Adj x y₂ := (mem_neighborFinset G _ _).mp (hNx ▸ by simp)
      have hxy₃ : G.Adj x y₃ := (mem_neighborFinset G _ _).mp (hNx ▸ by simp)
      exact isListSwappable_const_three_of_triangleFree_star hconn hreg hbr
        hxy₁ hxy₂ hxy₃ h12 h13 h23
        (fun h ↦ htri ⟨x, y₁, y₂, hxy₁, hxy₂, h⟩)
        (fun h ↦ htri ⟨x, y₁, y₃, hxy₁, hxy₃, h⟩)
        (fun h ↦ htri ⟨x, y₂, y₃, hxy₂, hxy₃, h⟩)
        (h3conn y₁ y₂ h12) (h3conn y₁ y₃ h13) (h3conn y₂ y₃ h23)
        (fun _ _ _ _ _ a b c _ _ _ hab hbc hac ↦ htri ⟨a, b, c, hab, hac, hbc⟩)
  · -- Case 2: Minimal `2`-edge-cut good side `S`.
    have hS_int : ∀ t ∈ S, t ≠ u₁ → t ≠ u₂ → ∀ w, G.Adj t w → w ∈ S :=
      fun t ht h1 h2 w htw ↦ by
        by_contra hw
        rcases (hcut_iff t ht w hw).mp htw with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact h1 rfl
        · exact h2 rfl
    by_cases htriS : ∃ a b c : V,
        a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
    · -- Subcase 2a: `S` contains a triangle `{a, b, c}`.
      have hfrom_tri : ∀ {p q r : V}, p ∈ S → q ∈ S → r ∈ S →
          G.Adj p q → G.Adj p r → G.Adj q r → p ≠ u₁ → p ≠ u₂ →
          G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
        intro p q r hpS hqS hrS hpq hpr hqr hp1 hp2
        obtain ⟨p', hpp', hp'q, hp'r, _⟩ := third_neighbor_of_cubic hreg hpq hpr hqr.ne
        have hp'S : p' ∈ S := hS_int p hpS hp1 hp2 p' hpp'
        by_cases hp'u : p' ≠ u₁ ∧ p' ≠ u₂
        · exact isListSwappable_const_three_of_triangle hconn hreg hbr hdiam hprism
            hpq hpr hqr hpp' hp'q hp'r
            (hgood p' hp'S q hqS hp'q (by
              rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hp'u.1 h, hp'u.2 h]))
            (hgood p' hp'S r hrS hp'r (by
              rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hp'u.1 h, hp'u.2 h]))
        · push Not at hp'u
          have hp'_mem : p' = u₁ ∨ p' = u₂ := or_iff_not_imp_left.mpr hp'u
          by_cases hqu : q ≠ u₁ ∧ q ≠ u₂
          · by_cases hru : r ≠ u₁ ∧ r ≠ u₂
            · exact isListSwappable_const_three_of_triangle hconn hreg hbr hdiam hprism
                hpq hpr hqr hpp' hp'q hp'r
                (hgood p' hp'S q hqS hp'q (by
                  rintro (⟨_, h⟩ | ⟨_, h⟩); exacts [hqu.2 h, hqu.1 h]))
                (hgood p' hp'S r hrS hp'r (by
                  rintro (⟨_, h⟩ | ⟨_, h⟩); exacts [hru.2 h, hru.1 h]))
            · -- `r ∈ {u₁, u₂}` and `q ∉ {u₁, u₂}`: switch to `q` (`q' ≠ p', r`).
              obtain ⟨q', hqq', hq'p, hq'r, _⟩ :=
                third_neighbor_of_cubic hreg hpq.symm hqr hpr.ne
              have hq'S : q' ∈ S := hS_int q hqS hqu.1 hqu.2 q' hqq'
              obtain ⟨r', hrr', hr'p, hr'q, _⟩ :=
                third_neighbor_of_cubic hreg hpr.symm hqr.symm hpq.ne
              have hp'q' : p' ≠ q' :=
                (triangle_ext_props hdiam hpq hpr hqr hpp' hqq' hrr'
                  hp'q hp'r hq'p hq'r hr'p hr'q).1
              have hr_mem : r = u₁ ∨ r = u₂ := by
                push Not at hru; exact or_iff_not_imp_left.mpr hru
              have hq'u : q' ≠ u₁ ∧ q' ≠ u₂ := by
                rcases hp'_mem with rfl | rfl <;> rcases hr_mem with h | h
                · exact (hp'r h.symm).elim
                · exact ⟨hp'q'.symm, h ▸ hq'r⟩
                · exact ⟨h ▸ hq'r, hp'q'.symm⟩
                · exact (hp'r h.symm).elim
              exact isListSwappable_const_three_of_triangle hconn hreg hbr hdiam hprism
                hpq.symm hqr hpr hqq' hq'p hq'r
                (hgood q' hq'S p hpS hq'p (by
                  rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hq'u.1 h, hq'u.2 h]))
                (hgood q' hq'S r hrS hq'r (by
                  rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hq'u.1 h, hq'u.2 h]))
          · -- `q ∈ {u₁, u₂}`: since `p' ∈ {u₁, u₂}` and `p' ≠ q`, `r ∉ {u₁, u₂}`.
            have hq_mem : q = u₁ ∨ q = u₂ := by
              push Not at hqu; exact or_iff_not_imp_left.mpr hqu
            have hru : r ≠ u₁ ∧ r ≠ u₂ := by
              rcases hp'_mem with rfl | rfl <;> rcases hq_mem with h | h
              · exact (hp'q h.symm).elim
              · exact ⟨hp'r.symm, h ▸ hqr.ne'⟩
              · exact ⟨h ▸ hqr.ne', hp'r.symm⟩
              · exact (hp'q h.symm).elim
            obtain ⟨r', hrr', hr'p, hr'q, _⟩ :=
              third_neighbor_of_cubic hreg hpr.symm hqr.symm hpq.ne
            have hr'S : r' ∈ S := hS_int r hrS hru.1 hru.2 r' hrr'
            obtain ⟨q', hqq', hq'p, hq'r, _⟩ :=
              third_neighbor_of_cubic hreg hpq.symm hqr hpr.ne
            have hp'r' : p' ≠ r' :=
              (triangle_ext_props hdiam hpq hpr hqr hpp' hqq' hrr'
                hp'q hp'r hq'p hq'r hr'p hr'q).2.1
            have hr'u : r' ≠ u₁ ∧ r' ≠ u₂ := by
              rcases hp'_mem with rfl | rfl <;> rcases hq_mem with h | h
              · exact (hp'q h.symm).elim
              · exact ⟨hp'r'.symm, h ▸ hr'q⟩
              · exact ⟨h ▸ hr'q, hp'r'.symm⟩
              · exact (hp'q h.symm).elim
            exact isListSwappable_const_three_of_triangle hconn hreg hbr hdiam hprism
              hpr.symm hqr.symm hpq hrr' hr'p hr'q
              (hgood r' hr'S p hpS hr'p (by
                rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hr'u.1 h, hr'u.2 h]))
              (hgood r' hr'S q hqS hr'q (by
                rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hr'u.1 h, hr'u.2 h]))
      obtain ⟨a, b, c, haS, hbS, hcS, hab, hac, hbc⟩ := htriS
      by_cases ha : a ≠ u₁ ∧ a ≠ u₂
      · exact hfrom_tri haS hbS hcS hab hac hbc ha.1 ha.2
      · by_cases hb : b ≠ u₁ ∧ b ≠ u₂
        · exact hfrom_tri hbS haS hcS hab.symm hbc hac hb.1 hb.2
        · have hc : c ≠ u₁ ∧ c ≠ u₂ := by
            push Not at ha hb
            by_cases ha1 : a = u₁
            · have hb2 : b = u₂ := by
                by_cases hb1 : b = u₁
                · exact (hab.ne (ha1.trans hb1.symm)).elim
                · exact hb hb1
              exact ⟨ha1 ▸ hac.ne', hb2 ▸ hbc.ne'⟩
            · have ha2 : a = u₂ := ha ha1
              have hb1 : b = u₁ := by
                by_contra hb1
                exact hab.ne (ha2.trans (hb hb1).symm)
              exact ⟨hb1 ▸ hbc.ne', ha2 ▸ hac.ne'⟩
          exact hfrom_tri hcS haS hbS hac.symm hbc.symm hab hc.1 hc.2
    · -- Subcase 2b: `S` is triangle-free.
      let Bad : Finset V := {u₁, u₂} ∪ (G.neighborFinset u₁).erase v₁
      have hu₁v₁ : G.Adj u₁ v₁ :=
        (hcut_iff u₁ hu₁ v₁ hv₁).mpr (Or.inl ⟨rfl, rfl⟩)
      have hBad_le : Bad.card ≤ 4 := by
        have h1 : ({u₁, u₂} : Finset V).card ≤ 2 := Finset.card_le_two
        have h2 : ((G.neighborFinset u₁).erase v₁).card = 2 := by
          rw [Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hu₁v₁),
            card_neighborFinset_eq_degree, hreg u₁]
        exact (Finset.card_union_le _ _).trans (by omega)
      have hne_SB : (S \ Bad).Nonempty := Finset.card_pos.mp (by
        have hle := Finset.card_sdiff_add_card_inter S Bad
        have hinter : (S ∩ Bad).card ≤ Bad.card := Finset.card_le_card Finset.inter_subset_right
        omega)
      obtain ⟨x, hx_mem⟩ := hne_SB
      obtain ⟨hxS, hxBad⟩ := Finset.mem_sdiff.mp hx_mem
      have hxu₁ : x ≠ u₁ := fun h ↦ hxBad (Finset.mem_union_left _ (by simp [h]))
      have hxu₂ : x ≠ u₂ := fun h ↦ hxBad (Finset.mem_union_left _ (by simp [h]))
      have hnxu₁ : ¬ G.Adj u₁ x := fun h ↦ hxBad (Finset.mem_union_right _
        (Finset.mem_erase.mpr
          ⟨fun heq ↦ hv₁ (heq ▸ hxS), (mem_neighborFinset G _ _).mpr h⟩))
      have hcard : (G.neighborFinset x).card = 3 := by rw [card_neighborFinset_eq_degree, hreg x]
      obtain ⟨y₁, y₂, y₃, h12, h13, h23, hNx⟩ := Finset.card_eq_three.mp hcard
      have hxy₁ : G.Adj x y₁ := (mem_neighborFinset G _ _).mp (hNx ▸ by simp)
      have hxy₂ : G.Adj x y₂ := (mem_neighborFinset G _ _).mp (hNx ▸ by simp)
      have hxy₃ : G.Adj x y₃ := (mem_neighborFinset G _ _).mp (hNx ▸ by simp)
      have hy₁S : y₁ ∈ S := hS_int x hxS hxu₁ hxu₂ y₁ hxy₁
      have hy₂S : y₂ ∈ S := hS_int x hxS hxu₁ hxu₂ y₂ hxy₂
      have hy₃S : y₃ ∈ S := hS_int x hxS hxu₁ hxu₂ y₃ hxy₃
      have hy₁u₁ : y₁ ≠ u₁ := fun h ↦ hnxu₁ (h ▸ hxy₁.symm)
      have hy₂u₁ : y₂ ≠ u₁ := fun h ↦ hnxu₁ (h ▸ hxy₂.symm)
      have hy₃u₁ : y₃ ≠ u₁ := fun h ↦ hnxu₁ (h ▸ hxy₃.symm)
      refine isListSwappable_const_three_of_triangleFree_star hconn hreg hbr
        hxy₁ hxy₂ hxy₃ h12 h13 h23
        (fun h ↦ htriS ⟨x, y₁, y₂, hxS, hy₁S, hy₂S, hxy₁, hxy₂, h⟩)
        (fun h ↦ htriS ⟨x, y₁, y₃, hxS, hy₁S, hy₃S, hxy₁, hxy₃, h⟩)
        (fun h ↦ htriS ⟨x, y₂, y₃, hxS, hy₂S, hy₃S, hxy₂, hxy₃, h⟩)
        (hgood y₁ hy₁S y₂ hy₂S h12 (by
          rintro (⟨h, _⟩ | ⟨_, h⟩); exacts [hy₁u₁ h, hy₂u₁ h]))
        (hgood y₁ hy₁S y₃ hy₃S h13 (by
          rintro (⟨h, _⟩ | ⟨_, h⟩); exacts [hy₁u₁ h, hy₃u₁ h]))
        (hgood y₂ hy₂S y₃ hy₃S h23 (by
          rintro (⟨h, _⟩ | ⟨_, h⟩); exacts [hy₂u₁ h, hy₃u₁ h]))
        fun C _ _ hC_closed hC_gt a b c haC hbC hcC hab hbc hac ↦ ?_
      have hCS : C ⊆ (S : Set V) := by
        intro t htC
        by_contra htS
        have hSc_sub : (Sᶜ : Set V) ⊆ C := fun w hw ↦ by
          obtain ⟨p⟩ := hSc_conn ⟨t, htS⟩ ⟨w, hw⟩
          have hwalk : ∀ {p₁ p₂ : (Sᶜ : Set V)},
              (G.induce (Sᶜ : Set V)).Walk p₁ p₂ → p₁.1 ∈ C → p₂.1 ∈ C := by
            intro p₁ p₂ q; induction q with
            | nil => exact id
            | @cons r s _ hrs _ ih =>
              intro hrC
              refine ih ?_
              rcases hC_closed r.1 hrC s.1 hrs with hsC | hsX
              · exact hsC
              · exfalso; rcases hsX with rfl | rfl | rfl | rfl
                exacts [s.2 hxS, s.2 hy₁S, s.2 hy₂S, s.2 hy₃S]
          exact hwalk p htC
        have hSc_closed :
            ∀ z ∈ Sᶜ, z ≠ v₁ → z ≠ v₂ → ∀ w, G.Adj z w → w ∈ Sᶜ :=
          fun z hz h1 h2 w hzw ↦ by
            by_contra hw
            have hwS : w ∈ S := by simpa using hw
            have hzS : z ∉ S := Finset.mem_compl.mp hz
            rcases (hcut_iff w hwS z hzS).mp hzw.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩
            exacts [h1 rfl, h2 rfl]
        exact not_isGallaiTree_of_twoCut_side_subset hconn hreg hk4 hbr
          (R := Sᶜ) (v₁ := v₁) (v₂ := v₂) (by omega)
          (Finset.mem_compl.mpr hv₁) (Finset.mem_compl.mpr hv₂) hv12
          hSc_closed (by simpa using hSc_sub) hC_gt
      exact htriS ⟨a, b, c, hCS haC, hCS hbC, hCS hcC, hab, hac, hbc⟩

/-- **Feghali–Johnson–Paulusma Cubic Kempe-Equivalence Theorem** (C. Feghali, M. Johnson, and
D. Paulusma, "Kempe equivalence of colourings of cubic graphs", *European J. Combin.* **59**
(2017), 1–10, Theorem 1): every finite connected `3`-regular simple graph not isomorphic to `K_4`
or the `3`-prism `K_2 □ K_3` is `{0, 1, 2}`-list swappable. -/
theorem feghaliJohnsonPaulusma_isListSwappable_const_three
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hk4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    (hprism : IsEmpty (G ≃g ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))))) :
    G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  cases nonempty_fintype V
  classical
  refine feghaliJohnsonPaulusma_aux hconn ?_ hk4 hprism
  intro v
  convert hreg v

private lemma isListSwappable_map_emb_iff {V α β : Type*} {G : SimpleGraph V}
    (f : α ↪ β) {L : V → Finset α} :
    G.IsListSwappable (fun v ↦ (L v).map f) ↔ G.IsListSwappable L := by
  simp only [isListSwappable_iff, hasListColoring_iff_exists_respectsList]
  constructor
  · rintro ⟨⟨d, hd⟩, hmix⟩
    obtain ⟨c₀, hc₀, _⟩ := hd.exists_eq_recolorOfEmbedding f
    refine ⟨⟨c₀, hc₀⟩, fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
    exact (ListKempeEquiv.map_emb_iff f).mp (hmix _ _ (hc₁.map_emb f) (hc₂.map_emb f))
  · rintro ⟨⟨c₀, hc₀⟩, hmix⟩
    refine ⟨⟨G.recolorOfEmbedding f c₀, hc₀.map_emb f⟩, fun d₁ d₂ hd₁ hd₂ ↦ ?_⟩
    obtain ⟨c₁, hc₁, rfl⟩ := hd₁.exists_eq_recolorOfEmbedding f
    obtain ⟨c₂, hc₂, rfl⟩ := hd₂.exists_eq_recolorOfEmbedding f
    exact ListKempeEquiv.map_emb f (hmix c₁ c₂ hc₁ hc₂)

/-- Arbitrary-color-list lift of `SimpleGraph.feghaliJohnsonPaulusma_isListSwappable_const_three`:
for any color type `α` and any constant `3`-element list assignment `L : V → Finset α`, a finite
connected `3`-regular simple graph not isomorphic to `K_4` or `K_2 □ K_3` is `L`-swappable. -/
theorem feghaliJohnsonPaulusma_isListSwappable_of_forall_list_eq
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {α : Type*} {L : V → Finset α}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hk4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    (hprism : IsEmpty (G ≃g ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3)))))
    (hcard : ∀ v : V, (L v).card = 3) (heq : ∀ u v : V, L u = L v) :
    G.IsListSwappable L := by
  have hconst : G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) :=
    feghaliJohnsonPaulusma_isListSwappable_const_three hconn hreg hk4 hprism
  have hmap_nat :
      (fun _ : V ↦ (Finset.univ : Finset (Fin 3)).map Fin.valEmbedding) =
        fun _ ↦ ({0, 1, 2} : Finset ℕ) := by
    ext v x
    simp only [Finset.mem_map, Finset.mem_univ, Fin.valEmbedding_apply, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp,
      fun hx ↦ by rcases hx with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  have hfin3 : G.IsListSwappable (fun _ : V ↦ (Finset.univ : Finset (Fin 3))) :=
    (isListSwappable_map_emb_iff Fin.valEmbedding).mp (hmap_nat ▸ hconst)
  obtain ⟨v₀⟩ := hconn.nonempty
  let e : (L v₀) ≃ Fin 3 := (L v₀).equivFin.trans (Fin.castOrderIso (hcard v₀)).toEquiv
  let ι : Fin 3 ↪ α :=
    ⟨fun i ↦ (e.symm i).1, fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩
  have hL_eq : (fun _ : V ↦ (Finset.univ : Finset (Fin 3)).map ι) = L := by
    ext v x
    rw [heq v v₀, Finset.mem_map]
    refine ⟨fun ⟨i, _, hix⟩ ↦ hix ▸ (e.symm i).2, fun hx ↦ ?_⟩
    exact ⟨e ⟨x, hx⟩, Finset.mem_univ _, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  rw [← hL_eq]
  exact (isListSwappable_map_emb_iff ι).mpr hfin3

/-- Three-coloring bridge: for any finite connected `3`-regular simple graph not isomorphic to
`K_4` or `K_2 □ K_3`, any two `Fin 3`-colorings of `G` are Kempe equivalent. -/
theorem feghaliJohnsonPaulusma_listKempeEquiv_fin_three
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hk4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    (hprism : IsEmpty (G ≃g ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3)))))
    (c₁ c₂ : G.Coloring (Fin 3)) :
    G.ListKempeEquiv (fun _ ↦ Finset.univ) c₁ c₂ :=
  (feghaliJohnsonPaulusma_isListSwappable_of_forall_list_eq hconn hreg hk4 hprism
    (fun _ ↦ Fintype.card_fin 3) (fun _ _ ↦ rfl)).2 c₁ c₂
    (fun _ ↦ Finset.mem_univ _) (fun _ ↦ Finset.mem_univ _)

end CanonicalTheorem

/-! ### 2. Unconditional Sharpness and `[Nontrivial]` Witnesses -/

section Witnesses

private abbrev prismGraph : SimpleGraph (Fin 2 × Fin 3) :=
  (⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))

/-- `K_4 = completeGraph (Fin 4)` is 3-regular. -/
theorem isRegularOfDegree_completeGraph_four :
    (completeGraph (Fin 4)).IsRegularOfDegree 3 := fun v ↦ by
  rw [← card_neighborFinset_eq_degree]
  fin_cases v <;> decide

/-- `K_4` is not isomorphic to the 3-prism `K_2 □ K_3`. -/
theorem isEmpty_iso_prism_completeGraph_four :
    IsEmpty (completeGraph (Fin 4) ≃g ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3)))) :=
  ⟨fun e ↦ by
    have hcard := Fintype.card_congr e.toEquiv
    simp at hcard⟩

/-- Sharpness witness for `K_4`: `completeGraph (Fin 4)` is not `{0, 1, 2}`-list swappable. -/
theorem not_isListSwappable_completeGraph_four_const_three :
    ¬ (completeGraph (Fin 4)).IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  intro hsw
  obtain ⟨c, hc⟩ := hasListColoring_iff_exists_respectsList.mp hsw.hasListColoring
  have hinj : Function.Injective c := fun i j hij ↦ by
    by_contra hne
    exact c.valid hne hij
  have hle : Fintype.card (Fin 4) ≤ ({0, 1, 2} : Finset ℕ).card := by
    rw [← Finset.card_univ (α := Fin 4)]
    exact Finset.card_le_card_of_injOn c (fun i _ ↦ hc i) (fun i _ j _ h ↦ hinj h)
  simp at hle

/-- Sharpness witness for `K_4`: `completeGraph (Fin 4)` is not `3`-swappable. -/
theorem not_isKSwappable_completeGraph_four_three :
    ¬ (completeGraph (Fin 4)).IsKSwappable 3 := by
  intro h
  exact not_isListSwappable_completeGraph_four_const_three
    ((isKSwappable_iff.mp h) (fun _ ↦ ({0, 1, 2} : Finset ℕ)) (fun _ ↦ rfl))

/-- The 3-prism `K_2 □ K_3` is connected. -/
theorem connected_prism :
    ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).Connected :=
  Connected.mk fun u v ↦ by
    rcases u with ⟨i₁, j₁⟩; rcases v with ⟨i₂, j₂⟩
    have h1 : prismGraph.Reachable (i₁, j₁) (i₂, j₁) := by
      by_cases hi : i₁ = i₂
      · subst hi; exact Reachable.refl _
      · exact Adj.reachable (boxProd_adj_left.mpr hi)
    have h2 : prismGraph.Reachable (i₂, j₁) (i₂, j₂) := by
      by_cases hj : j₁ = j₂
      · subst hj; exact Reachable.refl _
      · exact Adj.reachable (boxProd_adj_right.mpr hj)
    exact h1.trans h2

/-- The 3-prism `K_2 □ K_3` is 3-regular. -/
theorem isRegularOfDegree_prism :
    ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).IsRegularOfDegree 3 := by
  classical
  intro v
  rcases v with ⟨i, j⟩
  rw [← card_neighborFinset_eq_degree]
  have hcard : (prismGraph.neighborFinset (i, j)).card = 3 := by
    fin_cases i <;> fin_cases j <;> decide
  exact hcard

/-- The 3-prism `K_2 □ K_3` is not isomorphic to `K_4`. -/
theorem isEmpty_iso_completeGraph_four_prism :
    IsEmpty (((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))) ≃g completeGraph (Fin 4)) :=
  ⟨fun e ↦ isEmpty_iso_prism_completeGraph_four.false e.symm⟩

private lemma fin3_exists_ne_two (a b : Fin 3) (h : a ≠ b) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  revert a b h; decide

private lemma fin3_eq_or_eq_of_ne (x a b c : Fin 3) (hba : b ≠ a) (hca : c ≠ a)
    (hcb : c ≠ b) (hxa : x ≠ a) : x = b ∨ x = c := by
  revert x a b c hba hca hcb hxa; decide

private lemma prism_kempeComponent_eq_bicolor {c : prismGraph.Coloring ℕ}
    (hc : c.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)))
    {a b : ℕ} (ha : a ∈ ({0, 1, 2} : Finset ℕ)) (hb : b ∈ ({0, 1, 2} : Finset ℕ)) (hab : a ≠ b)
    {v u : Fin 2 × Fin 3} (hv : c v = a ∨ c v = b) (hu : c u = a ∨ c u = b) :
    u ∈ c.kempeComponent a b v := by
  have hsub_card : ({0, 1, 2} \ {a, b} : Finset ℕ).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr
      (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩),
      Finset.card_pair hab]
    decide
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hsub_card
  have hlayer (i : Fin 2) : ∃! j : Fin 3, c (i, j) ≠ a ∧ c (i, j) ≠ b := by
    have hinj : Function.Injective (fun j : Fin 3 ↦ c (i, j)) := fun j₁ j₂ h ↦ by
      by_contra hne
      exact c.valid (boxProd_adj_right.mpr hne) h
    have himg : Finset.univ.image (fun j : Fin 3 ↦ c (i, j)) = ({0, 1, 2} : Finset ℕ) :=
      Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hc (i, j))
        (by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]; decide)
    have hd_mem : d ∈ ({0, 1, 2} \ {a, b} : Finset ℕ) := hd ▸ Finset.mem_singleton_self d
    have hd_img : d ∈ Finset.univ.image (fun j : Fin 3 ↦ c (i, j)) :=
      himg ▸ (Finset.mem_sdiff.mp hd_mem).1
    obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hd_img
    refine ⟨j₀, ?_, fun j hj ↦ ?_⟩
    · have hnot := (Finset.mem_sdiff.mp hd_mem).2
      dsimp; rw [hj₀]
      simpa using hnot
    · have hj_mem : c (i, j) ∈ ({0, 1, 2} \ {a, b} : Finset ℕ) :=
        Finset.mem_sdiff.mpr ⟨hc (i, j), by simp [hj.1, hj.2]⟩
      rw [hd, Finset.mem_singleton] at hj_mem
      exact hinj (hj_mem.trans hj₀.symm)
  obtain ⟨j₀, hj₀, hj₀_uniq⟩ := hlayer 0
  obtain ⟨j₁, hj₁, hj₁_uniq⟩ := hlayer 1
  have hj_ne : j₀ ≠ j₁ := fun h ↦ by
    have h01 : prismGraph.Adj (0, j₀) (1, j₀) := boxProd_adj_left.mpr (by decide)
    have hc0 : c (0, j₀) ∈ ({0, 1, 2} \ {a, b} : Finset ℕ) :=
      Finset.mem_sdiff.mpr ⟨hc (0, j₀), by simp [hj₀.1, hj₀.2]⟩
    have hc1 : c (1, j₀) ∈ ({0, 1, 2} \ {a, b} : Finset ℕ) :=
      Finset.mem_sdiff.mpr ⟨hc (1, j₀), by have := h ▸ hj₁; simp [this.1, this.2]⟩
    rw [hd, Finset.mem_singleton] at hc0 hc1
    exact c.valid h01 (hc0.trans hc1.symm)
  obtain ⟨j₂, hj20, hj21⟩ := fin3_exists_ne_two j₀ j₁ hj_ne
  have hbicolor : ∀ x : Fin 2 × Fin 3, (c x = a ∨ c x = b) ↔
      (x = (0, j₁) ∨ x = (0, j₂) ∨ x = (1, j₂) ∨ x = (1, j₀)) := by
    intro x
    have hnot : ∀ (i' : Fin 2) (j' : Fin 3), (i' = 0 → j' ≠ j₀) → (i' = 1 → j' ≠ j₁) →
        c (i', j') = a ∨ c (i', j') = b := fun i' j' h0 h1 ↦ by
      by_contra hcon
      push Not at hcon
      fin_cases i'
      · exact h0 rfl (hj₀_uniq j' hcon)
      · exact h1 rfl (hj₁_uniq j' hcon)
    constructor
    · rcases x with ⟨i, j⟩
      intro hcx
      fin_cases i
      · have hj' : j ≠ j₀ := fun h ↦ by subst h; exact hcx.elim hj₀.1 hj₀.2
        rcases fin3_eq_or_eq_of_ne j j₀ j₁ j₂ hj_ne.symm hj20 hj21 hj' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hj' : j ≠ j₁ := fun h ↦ by subst h; exact hcx.elim hj₁.1 hj₁.2
        rcases fin3_eq_or_eq_of_ne j j₁ j₂ j₀ hj21 hj_ne hj20.symm hj' with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact hnot 0 j₁ (fun _ ↦ hj_ne.symm) (fun h' ↦ by cases h')
      · exact hnot 0 j₂ (fun _ ↦ hj20) (fun h' ↦ by cases h')
      · exact hnot 1 j₂ (fun h' ↦ by cases h') (fun _ ↦ hj21)
      · exact hnot 1 j₀ (fun h' ↦ by cases h') (fun _ ↦ hj_ne)
  have hmem_0j1 : (0, j₁) ∈ c.kempeComponent a b (0, j₁) :=
    Coloring.mem_kempeComponent_self_iff.mpr ((hbicolor (0, j₁)).mpr (Or.inl rfl))
  have hmem_0j2 : (0, j₂) ∈ c.kempeComponent a b (0, j₁) :=
    c.kempeComponent_adj_mem hmem_0j1 (boxProd_adj_right.mpr hj21.symm)
      ((hbicolor (0, j₂)).mpr (Or.inr (Or.inl rfl)))
  have hmem_1j2 : (1, j₂) ∈ c.kempeComponent a b (0, j₁) :=
    c.kempeComponent_adj_mem hmem_0j2 (boxProd_adj_left.mpr (by decide))
      ((hbicolor (1, j₂)).mpr (Or.inr (Or.inr (Or.inl rfl))))
  have hmem_1j0 : (1, j₀) ∈ c.kempeComponent a b (0, j₁) :=
    c.kempeComponent_adj_mem hmem_1j2 (boxProd_adj_right.mpr hj20)
      ((hbicolor (1, j₀)).mpr (Or.inr (Or.inr (Or.inr rfl))))
  have hall : ∀ x : Fin 2 × Fin 3, (c x = a ∨ c x = b) →
      x ∈ c.kempeComponent a b (0, j₁) := fun x hx ↦ by
    rcases (hbicolor x).mp hx with rfl | rfl | rfl | rfl
    exacts [hmem_0j1, hmem_0j2, hmem_1j2, hmem_1j0]
  exact (c.kempeComponent_eq_of_mem (hall v hv)).symm ▸ hall u hu

private lemma prism_listKempeEquiv_eq_iff {c₁ c₂ : prismGraph.Coloring ℕ}
    (h : prismGraph.ListKempeEquiv (fun _ ↦ ({0, 1, 2} : Finset ℕ)) c₁ c₂)
    (x y : Fin 2 × Fin 3) : c₁ x = c₁ y ↔ c₂ x = c₂ y := by
  induction h with
  | refl => rfl
  | @tail b d _ hstep ih =>
    obtain ⟨hb, p, q, v, rfl, hval⟩ := listKempeStep_iff.mp hstep
    refine ih.trans ?_
    by_cases hpq : p = q
    · subst hpq; simp
    · by_cases hv : b v = p ∨ b v = q
      · have hv_mem : v ∈ b.kempeComponent p q v :=
          Coloring.mem_kempeComponent_self_iff.mpr hv
        have hp_mem : p ∈ ({0, 1, 2} : Finset ℕ) := by
          rcases hv with hbp | hbq
          · exact hbp ▸ hb v
          · have hsw := hval v
            rwa [b.kempeSwap_apply_of_mem_right hv_mem hbq] at hsw
        have hq_mem : q ∈ ({0, 1, 2} : Finset ℕ) := by
          rcases hv with hbp | hbq
          · have hsw := hval v
            rwa [b.kempeSwap_apply_of_mem_left hv_mem hbp] at hsw
          · exact hbq ▸ hb v
        have hsw_eq : b.kempeSwap p q v = b.swapColors p q := by
          ext z
          rw [b.swapColors_apply]
          by_cases hz : b z = p ∨ b z = q
          · rw [b.kempeSwap_apply_of_mem_swap
              (prism_kempeComponent_eq_bicolor hb hp_mem hq_mem hpq hv hz)]
          · push Not at hz
            rw [b.kempeSwap_apply_of_notMem (fun hm ↦
              (b.kempeComponent_subset_bicolor p q v hm).elim hz.1 hz.2),
              Equiv.swap_apply_of_ne_of_ne hz.1 hz.2]
        rw [hsw_eq]
        simp only [Coloring.swapColors_apply]
        exact (Equiv.swap p q).apply_eq_iff_eq.symm
      · push Not at hv
        rw [b.kempeSwap_of_notMem hv.1 hv.2]

/-- Sharpness witness for the 3-prism `K_2 □ K_3`: it admits a `{0, 1, 2}`-list coloring yet is
not `{0, 1, 2}`-list swappable. -/
theorem hasListColoring_and_not_isListSwappable_prism_const_three :
    ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).HasListColoring
      (fun _ ↦ ({0, 1, 2} : Finset ℕ)) ∧
    ¬ ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).IsListSwappable
      (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  let c₁ : prismGraph.Coloring ℕ := Coloring.mk
    (fun v ↦ (v.1.val + v.2.val) % 3) fun {u v} huv ↦ by
      rcases u with ⟨i₁, j₁⟩; rcases v with ⟨i₂, j₂⟩
      simp only [prismGraph, boxProd_adj, top_adj, ne_eq] at huv
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
        simp_all
  let c₂ : prismGraph.Coloring ℕ := Coloring.mk
    (fun v ↦ (2 * v.1.val + v.2.val) % 3) fun {u v} huv ↦ by
      rcases u with ⟨i₁, j₁⟩; rcases v with ⟨i₂, j₂⟩
      simp only [prismGraph, boxProd_adj, top_adj, ne_eq] at huv
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
        simp_all
  have hc₁ : c₁.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := fun ⟨i, j⟩ ↦ by
    fin_cases i <;> fin_cases j <;> decide
  have hc₂ : c₂.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := fun ⟨i, j⟩ ↦ by
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨hasListColoring_iff_exists_respectsList.mpr ⟨c₁, hc₁⟩, fun hsw ↦ ?_⟩
  have heq := prism_listKempeEquiv_eq_iff (hsw.2 c₁ c₂ hc₁ hc₂) (0, 0) (1, 2)
  have h1 : c₁ (0, 0) = c₁ (1, 2) := by decide
  have h2 : c₂ (0, 0) ≠ c₂ (1, 2) := by decide
  exact h2 (heq.mp h1)

/-- Sharpness witness for the 3-prism `K_2 □ K_3`: it is not `3`-swappable. -/
theorem not_isKSwappable_prism_three :
    ¬ ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))).IsKSwappable 3 := by
  intro h
  exact hasListColoring_and_not_isListSwappable_prism_const_three.2
    ((isKSwappable_iff.mp h) (fun _ ↦ ({0, 1, 2} : Finset ℕ)) (fun _ ↦ rfl))

/-- `K_{3,3} = completeBipartiteGraph (Fin 3) (Fin 3)` is connected. -/
theorem connected_completeBipartiteGraph_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected :=
  Connected.mk fun u v ↦ by
    have h0 (x : Fin 3 ⊕ Fin 3) :
        (completeBipartiteGraph (Fin 3) (Fin 3)).Reachable (Sum.inl 0) x := by
      rcases x with i | j
      · exact (Adj.reachable (Or.inl ⟨rfl, rfl⟩ :
          (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0) (Sum.inr 0))).trans
          (Adj.reachable (Or.inr ⟨rfl, rfl⟩ :
            (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr 0) (Sum.inl i)))
      · exact Adj.reachable (Or.inl ⟨rfl, rfl⟩ :
          (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0) (Sum.inr j))
    exact (h0 u).symm.trans (h0 v)

/-- `K_{n,n} = completeBipartiteGraph (Fin n) (Fin n)` is `n`-regular. -/
theorem isRegularOfDegree_completeBipartiteGraph_self (n : ℕ)
    [(completeBipartiteGraph (Fin n) (Fin n)).LocallyFinite] :
    (completeBipartiteGraph (Fin n) (Fin n)).IsRegularOfDegree n := by
  classical
  intro v
  rw [← card_neighborSet_eq_degree]
  rcases v with i | j
  · refine (Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ match x with
          | Sum.inl _ => (by rcases hx with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h : False).elim
          | Sum.inr j => j
        invFun := fun j ↦ ⟨Sum.inr j, Or.inl ⟨rfl, rfl⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with _ | _
          · exact (by rcases hx with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h : False).elim
          · rfl
        right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin n)
  · refine (Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ match x with
          | Sum.inl i => i
          | Sum.inr _ => (by rcases hx with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h : False).elim
        invFun := fun i ↦ ⟨Sum.inl i, Or.inr ⟨rfl, rfl⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with _ | _
          · rfl
          · exact (by rcases hx with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h : False).elim
        right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin n)

/-- `K_{3,3}` is not isomorphic to `K_4`. -/
theorem isEmpty_iso_completeGraph_four_completeBipartiteGraph_three_three :
    IsEmpty (completeBipartiteGraph (Fin 3) (Fin 3) ≃g completeGraph (Fin 4)) :=
  ⟨fun e ↦ by
    have hcard := Fintype.card_congr e.toEquiv
    simp at hcard⟩

/-- `K_{3,3}` is not isomorphic to the 3-prism `K_2 □ K_3`. -/
theorem isEmpty_iso_prism_completeBipartiteGraph_three_three :
    IsEmpty (completeBipartiteGraph (Fin 3) (Fin 3) ≃g
      ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3)))) :=
  ⟨fun e ↦ by
    let x₀ := e.symm (0, 0)
    let x₁ := e.symm (0, 1)
    let x₂ := e.symm (0, 2)
    have h01 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x₀ x₁ :=
      e.symm.map_adj_iff.mpr (boxProd_adj_right.mpr (by decide))
    have h02 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x₀ x₂ :=
      e.symm.map_adj_iff.mpr (boxProd_adj_right.mpr (by decide))
    have h12 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x₁ x₂ :=
      e.symm.map_adj_iff.mpr (boxProd_adj_right.mpr (by decide))
    rcases x₀ with _ | _ <;> rcases x₁ with _ | _ <;> rcases x₂ with _ | _
    · rcases h01 with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
    · rcases h01 with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
    · rcases h02 with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
    · rcases h12 with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
    · rcases h12 with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
    · rcases h02 with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
    · rcases h01 with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
    · rcases h01 with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h⟩

private def k33TwoColor (a b : ℕ) (hab : a ≠ b) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Coloring ℕ :=
  Coloring.mk (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) fun {u v} huv heq ↦ by
    rcases u with _ | _ <;> rcases v with _ | _
    · rcases huv with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
    · exact hab heq
    · exact hab heq.symm
    · rcases huv with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h

private lemma k33TwoColor_congr {a b a' b' : ℕ} (hab : a ≠ b) (hab' : a' ≠ b')
    (ha : a = a') (hb : b = b') : k33TwoColor a b hab = k33TwoColor a' b' hab' := by
  subst ha; subst hb; rfl

private lemma k33_twoColor_equiv_zero_one {a b : ℕ} (ha : a ∈ ({0, 1, 2} : Finset ℕ))
    (hb : b ∈ ({0, 1, 2} : Finset ℕ)) (hab : a ≠ b) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).ListKempeEquiv (fun _ ↦ ({0, 1, 2} : Finset ℕ))
      (k33TwoColor a b hab) (k33TwoColor 0 1 (by decide)) := by
  let L : (Fin 3 ⊕ Fin 3) → Finset ℕ := fun _ ↦ {0, 1, 2}
  have h2c : ∀ x y (hxy : x ≠ y), x ∈ ({0, 1, 2} : Finset ℕ) → y ∈ ({0, 1, 2} : Finset ℕ) →
      (k33TwoColor x y hxy).RespectsList L := fun x y _ hx hy v ↦ by
    rcases v with _ | _ <;> assumption
  have hstep : ∀ (x y z w : ℕ) (hxy : x ≠ y) (hxy' : Equiv.swap z w x ≠ Equiv.swap z w y),
      x ∈ ({0, 1, 2} : Finset ℕ) → y ∈ ({0, 1, 2} : Finset ℕ) →
      z ∈ ({0, 1, 2} : Finset ℕ) → w ∈ ({0, 1, 2} : Finset ℕ) →
      (completeBipartiteGraph (Fin 3) (Fin 3)).ListKempeEquiv L
        (k33TwoColor x y hxy) (k33TwoColor (Equiv.swap z w x) (Equiv.swap z w y) hxy') := by
    intro x y z w hxy hxy' hx hy hz hw
    have heq : (k33TwoColor x y hxy).swapColors z w =
        k33TwoColor (Equiv.swap z w x) (Equiv.swap z w y) hxy' := by
      ext v; rcases v with _ | _ <;> exact (k33TwoColor x y hxy).swapColors_apply z w _
    exact heq ▸ ListKempeEquiv.globalSwap (h2c x y hxy hx hy) hz hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · rfl
  · refine (hstep 0 2 1 2 hab ((Equiv.swap 1 2).injective.ne hab)
      (by decide) (by decide) (by decide) (by decide)).trans ?_
    rw [k33TwoColor_congr (a' := 0) (b' := 1) _ (by decide)
      (by simp [Equiv.swap_apply_def]) (by simp)]
  · refine (hstep 1 0 0 1 hab ((Equiv.swap 0 1).injective.ne hab)
      (by decide) (by decide) (by decide) (by decide)).trans ?_
    rw [k33TwoColor_congr (a' := 0) (b' := 1) _ (by decide) (by simp) (by simp)]
  · exact absurd rfl hab
  · refine (hstep 1 2 0 1 hab ((Equiv.swap 0 1).injective.ne hab)
      (by decide) (by decide) (by decide) (by decide)).trans ?_
    rw [k33TwoColor_congr (a' := 0) (b' := 2) _ (by decide)
      (by simp) (by simp [Equiv.swap_apply_def])]
    refine (hstep 0 2 1 2 (by decide) ((Equiv.swap 1 2).injective.ne (by decide))
      (by decide) (by decide) (by decide) (by decide)).trans ?_
    rw [k33TwoColor_congr (a' := 0) (b' := 1) _ (by decide)
      (by simp [Equiv.swap_apply_def]) (by simp)]
  · refine (hstep 2 0 0 2 hab ((Equiv.swap 0 2).injective.ne hab)
      (by decide) (by decide) (by decide) (by decide)).trans ?_
    rw [k33TwoColor_congr (a' := 0) (b' := 2) _ (by decide) (by simp) (by simp)]
    refine (hstep 0 2 1 2 (by decide) ((Equiv.swap 1 2).injective.ne (by decide))
      (by decide) (by decide) (by decide) (by decide)).trans ?_
    rw [k33TwoColor_congr (a' := 0) (b' := 1) _ (by decide)
      (by simp [Equiv.swap_apply_def]) (by simp)]
  · refine (hstep 2 1 0 2 hab ((Equiv.swap 0 2).injective.ne hab)
      (by decide) (by decide) (by decide) (by decide)).trans ?_
    rw [k33TwoColor_congr (a' := 0) (b' := 1) _ (by decide)
      (by simp) (by simp [Equiv.swap_apply_def])]
  · exact absurd rfl hab

private lemma k33_recolor_left {c : (completeBipartiteGraph (Fin 3) (Fin 3)).Coloring ℕ}
    (hc : c.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)))
    {a b : ℕ} (ha : a ∈ ({0, 1, 2} : Finset ℕ)) (_hb : b ∈ ({0, 1, 2} : Finset ℕ)) (hab : a ≠ b)
    (hright : ∀ j : Fin 3, c (Sum.inr j) = b) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).ListKempeEquiv (fun _ ↦ ({0, 1, 2} : Finset ℕ))
      c (k33TwoColor a b hab) := by
  let L : (Fin 3 ⊕ Fin 3) → Finset ℕ := fun _ ↦ {0, 1, 2}
  let K33 := completeBipartiteGraph (Fin 3) (Fin 3)
  have step (i : Fin 3) (d : K33.Coloring ℕ) (hd : d.RespectsList L)
      (hdr : ∀ j : Fin 3, d (Sum.inr j) = b) :
      ∃ d' : K33.Coloring ℕ, d'.RespectsList L ∧ (∀ j : Fin 3, d' (Sum.inr j) = b) ∧
        d' (Sum.inl i) = a ∧ (∀ i' ≠ i, d' (Sum.inl i') = d (Sum.inl i')) ∧
        K33.ListKempeEquiv L d d' := by
    have hadj : ∀ z, K33.Adj (Sum.inl i) z → d z ≠ a := fun z hz ↦ by
      rcases z with _ | j
      · rcases hz with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
      · exact (hdr j).symm ▸ hab.symm
    let d' := d.recolorVertex (Sum.inl i) a hadj
    refine ⟨d', fun z ↦ ?_, fun j ↦ ?_, d.recolorVertex_self _ _ hadj, fun i' hi' ↦ ?_,
      ListKempeEquiv.of_recolorVertex hd (Sum.inl i) a hadj ha⟩
    · by_cases hz : z = Sum.inl i
      · subst hz; dsimp [d']; rw [d.recolorVertex_self]; exact ha
      · rw [d.recolorVertex_of_ne _ _ hadj hz]; exact hd z
    · rw [d.recolorVertex_of_ne _ _ hadj (by simp)]; exact hdr j
    · exact d.recolorVertex_of_ne _ _ hadj (fun h ↦ hi' (Sum.inl.inj h))
  obtain ⟨d₁, hd₁, hr₁, h0, _, hs₁⟩ := step 0 c hc hright
  obtain ⟨d₂, hd₂, hr₂, h1, h1', hs₂⟩ := step 1 d₁ hd₁ hr₁
  obtain ⟨d₃, _, hr₃, h2, h2', hs₃⟩ := step 2 d₂ hd₂ hr₂
  have hfin : d₃ = k33TwoColor a b hab := by
    ext v; rcases v with i | j
    · fin_cases i
      · exact (h2' 0 (by decide)).trans ((h1' 0 (by decide)).trans h0)
      · exact (h2' 1 (by decide)).trans h1
      · exact h2
    · exact hr₃ j
  exact hfin ▸ (hs₁.trans hs₂).trans hs₃

private lemma k33_recolor_right {c : (completeBipartiteGraph (Fin 3) (Fin 3)).Coloring ℕ}
    (hc : c.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)))
    {a b : ℕ} (_ha : a ∈ ({0, 1, 2} : Finset ℕ)) (hb : b ∈ ({0, 1, 2} : Finset ℕ)) (hab : a ≠ b)
    (hleft : ∀ i : Fin 3, c (Sum.inl i) = a) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).ListKempeEquiv (fun _ ↦ ({0, 1, 2} : Finset ℕ))
      c (k33TwoColor a b hab) := by
  let L : (Fin 3 ⊕ Fin 3) → Finset ℕ := fun _ ↦ {0, 1, 2}
  let K33 := completeBipartiteGraph (Fin 3) (Fin 3)
  have step (j : Fin 3) (d : K33.Coloring ℕ) (hd : d.RespectsList L)
      (hdl : ∀ i : Fin 3, d (Sum.inl i) = a) :
      ∃ d' : K33.Coloring ℕ, d'.RespectsList L ∧ (∀ i : Fin 3, d' (Sum.inl i) = a) ∧
        d' (Sum.inr j) = b ∧ (∀ j' ≠ j, d' (Sum.inr j') = d (Sum.inr j')) ∧
        K33.ListKempeEquiv L d d' := by
    have hadj : ∀ z, K33.Adj (Sum.inr j) z → d z ≠ b := fun z hz ↦ by
      rcases z with i | _
      · exact (hdl i).symm ▸ hab
      · rcases hz with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
    let d' := d.recolorVertex (Sum.inr j) b hadj
    refine ⟨d', fun z ↦ ?_, fun i ↦ ?_, d.recolorVertex_self _ _ hadj, fun j' hj' ↦ ?_,
      ListKempeEquiv.of_recolorVertex hd (Sum.inr j) b hadj hb⟩
    · by_cases hz : z = Sum.inr j
      · subst hz; dsimp [d']; rw [d.recolorVertex_self]; exact hb
      · rw [d.recolorVertex_of_ne _ _ hadj hz]; exact hd z
    · rw [d.recolorVertex_of_ne _ _ hadj (by simp)]; exact hdl i
    · exact d.recolorVertex_of_ne _ _ hadj (fun h ↦ hj' (Sum.inr.inj h))
  obtain ⟨d₁, hd₁, hl₁, h0, _, hs₁⟩ := step 0 c hc hleft
  obtain ⟨d₂, hd₂, hl₂, h1, h1', hs₂⟩ := step 1 d₁ hd₁ hl₁
  obtain ⟨d₃, _, hl₃, h2, h2', hs₃⟩ := step 2 d₂ hd₂ hl₂
  have hfin : d₃ = k33TwoColor a b hab := by
    ext v; rcases v with i | j
    · exact hl₃ i
    · fin_cases j
      · exact (h2' 0 (by decide)).trans ((h1' 0 (by decide)).trans h0)
      · exact (h2' 1 (by decide)).trans h1
      · exact h2
  exact hfin ▸ (hs₁.trans hs₂).trans hs₃

/-- Positive base-case witness under standard Lean axioms for Feghali–Johnson–Paulusma: `K_{3,3}`
is `{0, 1, 2}`-list swappable. -/
theorem isListSwappable_completeBipartiteGraph_three_three_const_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  let L : (Fin 3 ⊕ Fin 3) → Finset ℕ := fun _ ↦ {0, 1, 2}
  let c₀ := k33TwoColor 0 1 (by decide)
  have hc₀ : c₀.RespectsList L := fun v ↦ by
    rcases v with _ | _
    · exact Finset.mem_insert_self 0 {1, 2}
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self 1 {2})
  have hto : ∀ c : (completeBipartiteGraph (Fin 3) (Fin 3)).Coloring ℕ, c.RespectsList L →
      (completeBipartiteGraph (Fin 3) (Fin 3)).ListKempeEquiv L c c₀ := by
    intro c hc
    by_cases hl : ∀ i : Fin 3, c (Sum.inl i) = c (Sum.inl 0)
    · let a := c (Sum.inl 0)
      let b := if a = 0 then 1 else 0
      have ha : a ∈ ({0, 1, 2} : Finset ℕ) := hc (Sum.inl 0)
      have hb : b ∈ ({0, 1, 2} : Finset ℕ) := by dsimp [b]; split_ifs <;> decide
      have hab : a ≠ b := by dsimp [b]; split_ifs <;> omega
      exact (k33_recolor_right hc ha hb hab hl).trans (k33_twoColor_equiv_zero_one ha hb hab)
    · push Not at hl
      obtain ⟨i₁, hi₁⟩ := hl
      have hr : ∀ j : Fin 3, c (Sum.inr j) = c (Sum.inr 0) := by
        intro j
        have ha₀ : c (Sum.inl 0) ≠ c (Sum.inr j) := c.valid (Or.inl ⟨rfl, rfl⟩)
        have ha₁ : c (Sum.inl i₁) ≠ c (Sum.inr j) := c.valid (Or.inl ⟨rfl, rfl⟩)
        have hb₀ : c (Sum.inl 0) ≠ c (Sum.inr 0) := c.valid (Or.inl ⟨rfl, rfl⟩)
        have hb₁ : c (Sum.inl i₁) ≠ c (Sum.inr 0) := c.valid (Or.inl ⟨rfl, rfl⟩)
        have hmem0 := hc (Sum.inl 0)
        have hmem1 := hc (Sum.inl i₁)
        have hmema := hc (Sum.inr j)
        have hmemb := hc (Sum.inr 0)
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1 hmema hmemb
        omega
      let b := c (Sum.inr 0)
      let a := if b = 0 then 1 else 0
      have hb : b ∈ ({0, 1, 2} : Finset ℕ) := hc (Sum.inr 0)
      have ha : a ∈ ({0, 1, 2} : Finset ℕ) := by dsimp [a]; split_ifs <;> decide
      have hab : a ≠ b := by dsimp [a]; split_ifs <;> omega
      exact (k33_recolor_left hc ha hb hab hr).trans (k33_twoColor_equiv_zero_one ha hb hab)
  exact isListSwappable_iff.mpr ⟨hasListColoring_iff_exists_respectsList.mpr ⟨c₀, hc₀⟩,
    fun c₁ c₂ hc₁ hc₂ ↦ (hto c₁ hc₁).trans (hto c₂ hc₂).symm⟩

end Witnesses

end SimpleGraph
