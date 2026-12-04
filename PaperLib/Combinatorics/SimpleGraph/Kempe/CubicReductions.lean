module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.Mixing

import PaperLib.Combinatorics.SimpleGraph.Kempe.BlockList
import PaperLib.Combinatorics.SimpleGraph.Kempe.BrooksChoosability
import PaperLib.Combinatorics.SimpleGraph.Kempe.Swappability

/-!
# Structural Reductions for Cubic Kempe Equivalence

Structural reduction lemmas used in the proof of the Feghali–Johnson–Paulusma (2017) theorem on
Kempe equivalence of `3`-colorings of finite connected cubic graphs:

1. **Brooks `3`-list colorability & common-neighbor mixing**:
   `PaperLib.SimpleGraph.Kempe.hasListColoring_const_three_of_cubic`,
   `PaperLib.SimpleGraph.Kempe.listMixes_eq_of_common_neighbor_const_three`.
2. **Bridge reduction**: `PaperLib.SimpleGraph.Kempe.isListSwappable_const_three_of_hasBridge`.
3. **Diamond (`K_4 - e`) reduction**:
   `PaperLib.SimpleGraph.Kempe.isListSwappable_const_three_of_hasDiamond`.
4. **Minimal `2`-edge-cut side and no-separating-pair lemma**:
   `PaperLib.SimpleGraph.Kempe.exists_good_side_of_bridgeless_diamondFree`.

## References

- C. Feghali, M. Johnson, and D. Paulusma, "Kempe equivalence of colourings of cubic graphs",
  *European J. Combin.* **59** (2017), 1–10.
- D. W. Cranston and R. Mahmoud, "Kempe equivalent list edge-colorings of planar graphs" /
  "In Most `6`-Regular Toroidal Graphs All `5`-Colorings Are Kempe Equivalent", *J. Graph Theory*
  (2023).
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib.SimpleGraph.Kempe

variable {V : Type*}

private abbrev listThree {W : Type*} : W → Finset ℕ :=
  fun _ ↦ ({0, 1, 2} : Finset ℕ)

private lemma mem_three_iff (a : ℕ) : a ∈ ({0, 1, 2} : Finset ℕ) ↔ a = 0 ∨ a = 1 ∨ a = 2 := by
  simp

private lemma exists_third_color {a b : ℕ} (ha : a ∈ ({0, 1, 2} : Finset ℕ))
    (hb : b ∈ ({0, 1, 2} : Finset ℕ)) (hab : a ≠ b) :
    ∃ w ∈ ({0, 1, 2} : Finset ℕ), w ≠ a ∧ w ≠ b := by
  simp only [mem_three_iff] at ha hb ⊢
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact (hab rfl).elim
  · exact ⟨2, by simp, by omega, by omega⟩
  · exact ⟨1, by simp, by omega, by omega⟩
  · exact ⟨2, by simp, by omega, by omega⟩
  · exact (hab rfl).elim
  · exact ⟨0, by simp, by omega, by omega⟩
  · exact ⟨1, by simp, by omega, by omega⟩
  · exact ⟨0, by simp, by omega, by omega⟩
  · exact (hab rfl).elim

private lemma ne_top_of_cubic_not_k4 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hk4 : IsEmpty (G ≃g completeGraph (Fin 4))) : G ≠ ⊤ := by
  classical
  intro htop
  obtain ⟨v₀⟩ := hconn.nonempty
  have hcard : Fintype.card V = 4 := by
    have h1 := hreg v₀
    have hnf : G.neighborFinset v₀ = Finset.univ.erase v₀ := by
      ext w; simp [htop, ne_comm]
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ] at h1
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  exact hk4.false ⟨e, fun {a b} ↦ by
    rw [htop, top_adj, top_adj]; exact e.injective.ne_iff⟩

/-! ### 1. Brooks `3`-Colorability and Common-Neighbor Same-Color Mixing -/

/-- Every finite connected `3`-regular simple graph not isomorphic to `K_4` admits a
`{0, 1, 2}`-list coloring (by Brooks' theorem). -/
theorem hasListColoring_const_three_of_cubic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hk4 : IsEmpty (G ≃g completeGraph (Fin 4))) :
    G.HasListColoring (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  refine hconn.hasListColoring_of_forall_degree_le (ne_top_of_cubic_not_k4 hconn hreg hk4)
    (fun hodd ↦ ?_) (fun v ↦ (hreg v).le) (fun _ ↦ by decide)
  obtain ⟨v₀⟩ := hconn.nonempty
  have h2 := hodd.isRegularOfDegree_two v₀; have h3 := hreg v₀; omega

/-- If `w₁ ≠ w₂` are non-adjacent common neighbors of `v` such that `G - {w₁, w₂}` is connected and
every vertex has degree at most `3`, then all `{0, 1, 2}`-list colorings assigning the same color
to `w₁` and `w₂` Kempe-mix. -/
theorem listMixes_eq_of_common_neighbor_const_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v w₁ w₂ : V} (hw : w₁ ≠ w₂)
    (hconn : (G.induce ({w₁, w₂}ᶜ : Set V)).Connected) (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂)
    (hnadj : ¬ G.Adj w₁ w₂) (hdeg : ∀ z : V, G.degree z ≤ 3) :
    G.ListMixes (fun _ ↦ ({0, 1, 2} : Finset ℕ))
      {c : G.Coloring ℕ | c.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) ∧ c w₁ = c w₂} := by
  have hmix0 := (listMixes_listColoringsWith_inter_of_mem_inter (L := listThree) (a := 0)
    hw hconn hvw₁ hvw₂ hnadj (fun z ↦ (hdeg z).trans (by simp [listThree]))
    (by simp [listThree])).2
  intro c₁ hc₁ c₂ hc₂
  have hto0 : ∀ {c : G.Coloring ℕ}, c.RespectsList listThree → c w₁ = c w₂ →
      ∃ c' ∈ G.listColoringsWith listThree w₁ 0 ∩ G.listColoringsWith listThree w₂ 0,
        G.ListKempeEquiv listThree c c' := fun {c} hc heq ↦ by
    refine ⟨c.swapColors (c w₁) 0, ?_, ListKempeEquiv.globalSwap hc (hc w₁) (by decide)⟩
    have hL' : (c.swapColors (c w₁) 0).RespectsList listThree := fun z ↦ by
      rw [Coloring.swapColors_apply]
      by_cases h1 : c z = c w₁
      · rw [h1, Equiv.swap_apply_left]; simp [listThree]
      · by_cases h2 : c z = 0
        · rw [h2, Equiv.swap_apply_right]; exact hc w₁
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hc z
    exact ⟨⟨hL', by simp [Coloring.swapColors_apply]⟩,
      ⟨hL', by simp [Coloring.swapColors_apply, ← heq]⟩⟩
  obtain ⟨c₁', hc₁', heq₁⟩ := hto0 hc₁.1 hc₁.2
  obtain ⟨c₂', hc₂', heq₂⟩ := hto0 hc₂.1 hc₂.2
  exact heq₁.trans ((hmix0 c₁' hc₁' c₂' hc₂').trans heq₂.symm)

/-! ### 2. Bridge Reduction -/

private lemma reachable_deleteEdges_or_of_walk {G : SimpleGraph V} {u v : V} :
    ∀ {x : V}, G.Walk x u →
      (G.deleteEdges {s(u, v)}).Reachable u x ∨ (G.deleteEdges {s(u, v)}).Reachable v x
  | _, .nil => Or.inl (Reachable.refl _)
  | a, .cons (v := b) hadj q => by
    by_cases heq : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Reachable.refl _)
      · exact Or.inr (Reachable.refl _)
    · have hadj' : (G.deleteEdges {s(u, v)}).Adj b a :=
        deleteEdges_adj.mpr ⟨hadj.symm, by simpa [Sym2.eq_swap] using heq⟩
      exact (reachable_deleteEdges_or_of_walk q).imp (·.trans hadj'.reachable)
        (·.trans hadj'.reachable)

private lemma bridge_side_props {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (hnr : ¬ (G.deleteEdges {s(u, v)}).Reachable u v) :
    let G' := G.deleteEdges {s(u, v)}
    let S₁ : Set V := {x | G'.Reachable u x}
    (u ∈ S₁ ∧ v ∉ S₁) ∧
    (∀ x, x ∉ S₁ ↔ G'.Reachable v x) ∧
    (∀ x ∈ S₁, ∀ y ∉ S₁, G.Adj x y → x = u ∧ y = v) ∧
    (G.induce S₁).Connected ∧ (G.induce S₁ᶜ).Connected := by
  intro G' S₁
  have hpart : ∀ x, x ∉ S₁ ↔ G'.Reachable v x := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun hrv hru ↦ hnr (hru.trans hrv.symm)⟩
    obtain ⟨p⟩ := hconn x u
    exact (reachable_deleteEdges_or_of_walk p).resolve_left hx
  have hcross : ∀ x ∈ S₁, ∀ y ∉ S₁, G.Adj x y → x = u ∧ y = v := fun x hx y hy hxy ↦ by
    by_contra hne
    have hne' : s(x, y) ≠ s(u, v) := fun hs ↦ by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne ⟨rfl, rfl⟩
      · exact hnr hx
    exact hy (hx.trans (deleteEdges_adj.mpr ⟨hxy, hne'⟩).reachable)
  have hconn_side : ∀ (w : V) (T : Set V), (∀ x, x ∈ T ↔ G'.Reachable w x) →
      (G.induce T).Connected := fun w T hT ↦ by
    have hw : w ∈ T := (hT w).mpr (Reachable.refl _)
    have : Nonempty T := ⟨⟨w, hw⟩⟩
    have hwalk : ∀ {a b : V} (q : G'.Walk a b) (ha : a ∈ T),
        (G.induce T).Reachable ⟨a, ha⟩ ⟨b, (hT b).mpr (((hT a).mp ha).trans q.reachable)⟩ := by
      intro a b q; induction q with
      | nil => intro ha; exact Reachable.refl _
      | @cons x y _ hxy _ ih =>
        intro hx
        have hy : y ∈ T := (hT y).mpr (((hT x).mp hx).trans hxy.reachable)
        exact (Adj.reachable (show (G.induce T).Adj ⟨x, hx⟩ ⟨y, hy⟩ from
          G.deleteEdges_le _ hxy)).trans (ih hy)
    refine Connected.mk fun a b ↦ ?_
    obtain ⟨pa⟩ := (hT a.1).mp a.2; obtain ⟨pb⟩ := (hT b.1).mp b.2
    exact (hwalk pa hw).symm.trans (hwalk pb hw)
  exact ⟨⟨Reachable.refl _, hnr⟩, hpart, hcross, hconn_side u S₁ (fun _ ↦ Iff.rfl),
    hconn_side v S₁ᶜ hpart⟩

private lemma kempeComponent_side_eq_of_avoid {G : SimpleGraph V}
    {S : Set V} {u v : V} (hcross : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x = u ∧ y = v)
    {c : G.Coloring ℕ} {a b : ℕ} {z : S}
    (havoid : c v ≠ a ∧ c v ≠ b ∨ u ∉ Subtype.val '' (c.induce S).kempeComponent a b z) :
    c.kempeComponent a b z.1 = Subtype.val '' (c.induce S).kempeComponent a b z := by
  ext w; constructor
  · intro hw
    obtain ⟨hz, _, ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hw
    suffices ∀ {x y : {t : V | c t = a ∨ c t = b}}
        (q : (G.induce {t : V | c t = a ∨ c t = b}).Walk x y) (hxS : x.1 ∈ S),
        ⟨x.1, hxS⟩ ∈ (c.induce S).kempeComponent a b z →
        ∃ hyS : y.1 ∈ S, ⟨y.1, hyS⟩ ∈ (c.induce S).kempeComponent a b z by
      obtain ⟨hwS, hmem⟩ := this p z.2 (Coloring.mem_kempeComponent_self_iff.mpr hz)
      exact ⟨⟨w, hwS⟩, hmem, rfl⟩
    intro x y q; induction q with
    | nil => intro hxS hmem; exact ⟨hxS, hmem⟩
    | @cons x₀ y₀ _ hxy _ ih =>
      intro hxS hxmem
      have hyS : y₀.1 ∈ S := by
        by_contra hyN
        obtain ⟨rfl, rfl⟩ := hcross x₀.1 hxS y₀.1 hyN hxy
        rcases havoid with ⟨hva, hvb⟩ | huN
        · exact y₀.2.elim hva hvb
        · exact huN ⟨⟨x₀.1, hxS⟩, hxmem, rfl⟩
      exact ih hyS ((c.induce S).kempeComponent_adj_mem hxmem hxy y₀.2)
  · rintro ⟨w', hw', rfl⟩
    obtain ⟨hz, hw'', ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hw'
    let φ : (G.induce S).induce {t : S | c t.1 = a ∨ c t.1 = b} →g
        G.induce {t : V | c t = a ∨ c t = b} :=
      { toFun := fun t ↦ ⟨t.1.1, t.2⟩, map_rel' := id }
    exact ⟨hz, hw'', ⟨p.map φ⟩⟩

private lemma bridge_swapColors_on_side [Finite V] {G : SimpleGraph V}
    {S : Set V} {u v : V} (hvS : v ∉ S)
    (hcross : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x = u ∧ y = v)
    {c : G.Coloring ℕ} (hc : c.RespectsList listThree) {a b : ℕ}
    (ha : a ∈ ({0, 1, 2} : Finset ℕ)) (hb : b ∈ ({0, 1, 2} : Finset ℕ))
    (havoid : (c v ≠ a ∧ c v ≠ b) ∨ (c u ≠ a ∧ c u ≠ b)) :
    ∃ c' : G.Coloring ℕ, c'.RespectsList listThree ∧ G.ListKempeEquiv listThree c c' ∧
      (∀ w ∈ S, c' w = Equiv.swap a b (c w)) ∧ (∀ w ∉ S, c' w = c w) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_cases hab : a = b
  · subst hab; exact ⟨c, hc, ListKempeEquiv.refl c, fun _ _ ↦ by simp, fun _ _ ↦ rfl⟩
  suffices ∀ (n : ℕ) (d : G.Coloring ℕ),
      d.RespectsList listThree → G.ListKempeEquiv listThree c d →
      (∀ w ∉ S, d w = c w) →
      (∀ w ∈ S, (c w = a ∨ c w = b) → d w = c w ∨ d w = Equiv.swap a b (c w)) →
      (∀ w ∈ S, c w ≠ a → c w ≠ b → d w = c w) →
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → (c x = a ∨ c x = b) → (c y = a ∨ c y = b) →
        (d x = c x ↔ d y = c y)) →
      ({w : V | w ∈ S ∧ (c w = a ∨ c w = b) ∧ d w = c w}).toFinset.card = n →
      ∃ c' : G.Coloring ℕ, c'.RespectsList listThree ∧ G.ListKempeEquiv listThree c c' ∧
        (∀ w ∈ S, c' w = Equiv.swap a b (c w)) ∧ (∀ w ∉ S, c' w = c w) from
    this _ c hc (ListKempeEquiv.refl c) (fun _ _ ↦ rfl) (fun _ _ _ ↦ Or.inl rfl)
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩) rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d hdL hcd hdout hdsw hdother hdadj hn
    by_cases h0 : n = 0
    · subst h0; rw [Finset.card_eq_zero, Set.toFinset_eq_empty] at hn
      refine ⟨d, hdL, hcd, fun w hwS ↦ ?_, hdout⟩
      by_cases hcw : c w = a ∨ c w = b
      · refine (hdsw w hwS hcw).resolve_left fun heq ↦ ?_
        have hmem : w ∈ ({w : V | w ∈ S ∧ (c w = a ∨ c w = b) ∧ d w = c w} : Set V) :=
          ⟨hwS, hcw, heq⟩
        rw [hn] at hmem; exact hmem
      · push Not at hcw; rw [hdother w hwS hcw.1 hcw.2, Equiv.swap_apply_of_ne_of_ne hcw.1 hcw.2]
    · obtain ⟨z, hzmem⟩ := Finset.card_pos.mp (by omega :
        0 < ({w : V | w ∈ S ∧ (c w = a ∨ c w = b) ∧ d w = c w} : Set V).toFinset.card)
      rw [Set.mem_toFinset] at hzmem; rcases hzmem with ⟨hzS, hcz, hdz⟩
      have hbic : ∀ w ∈ S, (d w = a ∨ d w = b) ↔ (c w = a ∨ c w = b) := fun w hwS ↦ by
        by_cases hcw : c w = a ∨ c w = b
        · simp only [hcw, iff_true]
          rcases hdsw w hwS hcw with h1 | h2
          · exact h1 ▸ hcw
          · rw [h2]; rcases hcw with h | h <;> simp [h]
        · push Not at hcw; simp [hdother w hwS hcw.1 hcw.2, hcw.1, hcw.2]
      have hcomp_sub : d.kempeComponent a b z =
          Subtype.val '' (d.induce S).kempeComponent a b ⟨z, hzS⟩ := by
        refine kempeComponent_side_eq_of_avoid hcross (z := ⟨z, hzS⟩) ?_
        rcases havoid with ⟨hva, hvb⟩ | ⟨hua, hub⟩
        · exact Or.inl ⟨by rwa [hdout v hvS], by rwa [hdout v hvS]⟩
        · refine Or.inr ?_; rintro ⟨⟨u', hu'S⟩, hu'm, rfl⟩
          have hdu := (d.induce S).kempeComponent_subset_bicolor a b ⟨z, hzS⟩ hu'm
          exact ((hbic u' hu'S).mp hdu).elim hua hub
      have hcomp_eq : ∀ w ∈ d.kempeComponent a b z, w ∈ S ∧ d w = c w := fun w hw ↦ by
        rw [hcomp_sub] at hw; obtain ⟨⟨w, hwS⟩, hwm, rfl⟩ := hw
        refine ⟨hwS, ?_⟩
        obtain ⟨_, _, ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hwm
        suffices ∀ {x y : {t : S | d t.1 = a ∨ d t.1 = b}}
            (q : ((G.induce S).induce {t : S | d t.1 = a ∨ d t.1 = b}).Walk x y),
            d x.1.1 = c x.1.1 → d y.1.1 = c y.1.1 from this p hdz
        intro x y q; induction q with
        | nil => exact id
        | @cons x₀ y₀ _ hxy _ ihq =>
          intro hx; exact ihq ((hdadj x₀.1.1 x₀.1.2 y₀.1.1 y₀.1.2 hxy
            ((hbic _ x₀.1.2).mp x₀.2) ((hbic _ y₀.1.2).mp y₀.2)).mp hx)
      let d' := d.kempeSwap a b z
      have hval : G.IsListValidKempeSwap listThree d a b z :=
        isListValidKempeSwap_of_const_list hdL ha hb z
      have hd'L : d'.RespectsList listThree := hval
      have hd'out : ∀ w ∉ S, d' w = c w := fun w hw ↦ by
        rw [d.kempeSwap_apply_of_notMem (fun hm ↦ hw (hcomp_eq w hm).1), hdout w hw]
      have hd'sw : ∀ w ∈ S, (c w = a ∨ c w = b) →
          d' w = c w ∨ d' w = Equiv.swap a b (c w) := fun w hwS hcw ↦ by
        by_cases hm : w ∈ d.kempeComponent a b z
        · rw [d.kempeSwap_apply_of_mem_swap hm, (hcomp_eq w hm).2]; exact Or.inr rfl
        · rw [d.kempeSwap_apply_of_notMem hm]; exact hdsw w hwS hcw
      have hd'other : ∀ w ∈ S, c w ≠ a → c w ≠ b → d' w = c w := fun w hwS hwa hwb ↦ by
        have hm : w ∉ d.kempeComponent a b z := fun hm ↦
          ((hbic w hwS).mp (d.kempeComponent_subset_bicolor a b z hm)).elim hwa hwb
        rw [d.kempeSwap_apply_of_notMem hm, hdother w hwS hwa hwb]
      have hd'adj : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → (c x = a ∨ c x = b) → (c y = a ∨ c y = b) →
          (d' x = c x ↔ d' y = c y) := fun x hxS y hyS hxy hcx hcy ↦ by
        by_cases hx : x ∈ d.kempeComponent a b z
        · have hy : y ∈ d.kempeComponent a b z :=
            d.kempeComponent_adj_mem hx hxy ((hbic y hyS).mpr hcy)
          have hne : ∀ w ∈ d.kempeComponent a b z, (c w = a ∨ c w = b) → d' w ≠ c w :=
            fun w hw hcw ↦ by
              rw [d.kempeSwap_apply_of_mem_swap hw, (hcomp_eq w hw).2]
              rcases hcw with h | h <;> simp [h, hab, Ne.symm hab]
          exact ⟨fun h ↦ (hne x hx hcx h).elim, fun h ↦ (hne y hy hcy h).elim⟩
        · have hy : y ∉ d.kempeComponent a b z := fun hy ↦
            hx (d.kempeComponent_adj_mem hy hxy.symm ((hbic x hxS).mpr hcx))
          rw [d.kempeSwap_apply_of_notMem hx, d.kempeSwap_apply_of_notMem hy]
          exact hdadj x hxS y hyS hxy hcx hcy
      have hssub : ({w : V | w ∈ S ∧ (c w = a ∨ c w = b) ∧ d' w = c w}).toFinset ⊂
          ({w : V | w ∈ S ∧ (c w = a ∨ c w = b) ∧ d w = c w}).toFinset := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨z, Set.mem_toFinset.mpr ⟨hzS, hcz, hdz⟩, fun hm ↦ ?_⟩
          rw [Set.mem_toFinset] at hm
          have hzm : z ∈ d.kempeComponent a b z :=
            Coloring.mem_kempeComponent_self_iff.mpr ((hbic z hzS).mpr hcz)
          have heq := hm.2.2
          rw [d.kempeSwap_apply_of_mem_swap hzm, hdz] at heq
          rcases hcz with h | h <;> simp [h, hab, Ne.symm hab] at heq
        · intro w hw; rw [Set.mem_toFinset] at hw ⊢
          refine ⟨hw.1, hw.2.1, ?_⟩
          by_cases hm : w ∈ d.kempeComponent a b z
          · exact (hcomp_eq w hm).2
          · have h2 := hw.2.2; rwa [d.kempeSwap_apply_of_notMem hm] at h2
      exact ih _ (hn ▸ Finset.card_lt_card hssub) d' hd'L
        (hcd.trans (ListKempeEquiv.of_kempeSwap hdL hval)) hd'out hd'sw hd'other hd'adj rfl

private lemma lift_kempeEquiv_bridge_side [Finite V] {G : SimpleGraph V}
    {S : Set V} {u v : V} (huS : u ∈ S) (hvS : v ∉ S) (huv : G.Adj u v)
    (hcross : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x = u ∧ y = v)
    {c : G.Coloring ℕ} (hc : c.RespectsList listThree) {d : (G.induce S).Coloring ℕ}
    (heq : (G.induce S).ListKempeEquiv listThree (c.induce S) d) :
    ∃ (c' : G.Coloring ℕ) (σ : Equiv.Perm ℕ),
      c'.RespectsList listThree ∧ c'.induce S = d ∧ G.ListKempeEquiv listThree c c' ∧
      (∀ a ∈ ({0, 1, 2} : Finset ℕ), σ a ∈ ({0, 1, 2} : Finset ℕ)) ∧
      (∀ w ∉ S, c' w = σ (c w)) := by
  classical
  rw [listKempeEquiv_iff] at heq
  induction heq with
  | refl => exact ⟨c, Equiv.refl ℕ, hc, rfl, ListKempeEquiv.refl c, fun _ h ↦ h, fun _ _ ↦ rfl⟩
  | @tail d₀ _ _ hstep ih =>
    obtain ⟨ψ, σ, hψL, rfl, hcψ, hσ3, hψout⟩ := ih
    obtain ⟨_, x, y, z, rfl, hval⟩ := listKempeStep_iff.mp hstep
    by_cases hxy : x = y
    · subst hxy; exact ⟨ψ, σ, hψL, by simp, hcψ, hσ3, hψout⟩
    · by_cases hmem : ψ z.1 = x ∨ ψ z.1 = y
      · have hxL : x ∈ ({0, 1, 2} : Finset ℕ) ∧ y ∈ ({0, 1, 2} : Finset ℕ) := by
          have hz_self : z ∈ (ψ.induce S).kempeComponent x y z :=
            Coloring.mem_kempeComponent_self_iff.mpr hmem
          have hzx := hval z; rw [(ψ.induce S).kempeSwap_apply_of_mem_swap hz_self] at hzx
          rcases hmem with h1 | h2
          · exact ⟨h1 ▸ hψL z.1, by simpa [h1] using hzx⟩
          · exact ⟨by simpa [h2] using hzx, h2 ▸ hψL z.1⟩
        have hlift : ∀ (ψ₁ : G.Coloring ℕ) (σ₁ : Equiv.Perm ℕ),
            ψ₁.RespectsList listThree → ψ₁.induce S = ψ.induce S →
            G.ListKempeEquiv listThree c ψ₁ →
            (∀ a ∈ ({0, 1, 2} : Finset ℕ), σ₁ a ∈ ({0, 1, 2} : Finset ℕ)) →
            (∀ w ∉ S, ψ₁ w = σ₁ (c w)) →
            (ψ₁ v ≠ x ∧ ψ₁ v ≠ y ∨ u ∉ Subtype.val '' (ψ₁.induce S).kempeComponent x y z) →
            ∃ (c' : G.Coloring ℕ) (σ' : Equiv.Perm ℕ),
              c'.RespectsList listThree ∧ c'.induce S = (ψ.induce S).kempeSwap x y z ∧
              G.ListKempeEquiv listThree c c' ∧
              (∀ a ∈ ({0, 1, 2} : Finset ℕ), σ' a ∈ ({0, 1, 2} : Finset ℕ)) ∧
              (∀ w ∉ S, c' w = σ' (c w)) := by
          intro ψ₁ σ₁ hψ₁L hψ₁S hcψ₁ hσ₁3 hψ₁out hav
          have hcomp := kempeComponent_side_eq_of_avoid hcross (c := ψ₁) (a := x) (b := y)
            (z := z) hav
          have hvalG : G.IsListValidKempeSwap listThree ψ₁ x y z.1 :=
            isListValidKempeSwap_of_const_list hψ₁L hxL.1 hxL.2 z.1
          refine ⟨ψ₁.kempeSwap x y z.1, σ₁, hvalG, ?_,
            hcψ₁.trans (ListKempeEquiv.of_kempeSwap hψ₁L hvalG), hσ₁3, fun w hw ↦ ?_⟩
          · rw [← hψ₁S]; ext ⟨w, hw⟩; simp only [Coloring.induce_apply]
            by_cases hwm : (⟨w, hw⟩ : S) ∈ (ψ₁.induce S).kempeComponent x y z
            · rw [ψ₁.kempeSwap_apply_of_mem_swap (hcomp ▸ ⟨⟨w, hw⟩, hwm, rfl⟩),
                (ψ₁.induce S).kempeSwap_apply_of_mem_swap hwm]; rfl
            · have hwm' : w ∉ ψ₁.kempeComponent x y z.1 := fun h ↦ by
                rw [hcomp] at h; obtain ⟨⟨w', hw'⟩, hm, rfl⟩ := h; exact hwm hm
              rw [ψ₁.kempeSwap_apply_of_notMem hwm',
                (ψ₁.induce S).kempeSwap_apply_of_notMem hwm]; rfl
          · have hwm' : w ∉ ψ₁.kempeComponent x y z.1 := fun h ↦ by
              rw [hcomp] at h; obtain ⟨⟨w', hw'⟩, _, rfl⟩ := h; exact hw hw'
            rw [ψ₁.kempeSwap_apply_of_notMem hwm', hψ₁out w hw]
        by_cases hav : ψ v ≠ x ∧ ψ v ≠ y ∨ u ∉ Subtype.val '' (ψ.induce S).kempeComponent x y z
        · exact hlift ψ σ hψL rfl hcψ hσ3 hψout hav
        · push Not at hav
          obtain ⟨hψv_xy, ⟨⟨u', hu'S⟩, hu'm, hu'eq⟩⟩ := hav
          have hψu_or : ψ u = x ∨ ψ u = y := by
            subst hu'eq; exact (ψ.induce S).kempeComponent_subset_bicolor x y z hu'm
          obtain ⟨w₀, hw₀3, hw₀x, hw₀y⟩ := exists_third_color hxL.1 hxL.2 hxy
          have hcross' : ∀ a ∈ Sᶜ, ∀ b ∉ Sᶜ, G.Adj a b → a = v ∧ b = u := fun a ha b hb hab ↦ by
            have hbS : b ∈ S := by_contra fun h ↦ hb h
            obtain ⟨rfl, rfl⟩ := hcross b hbS a ha hab.symm; exact ⟨rfl, rfl⟩
          have hψu_ne_v : ψ u ≠ ψ v := ψ.valid huv
          have hψu_ne_w : ψ u ≠ w₀ := hψu_or.elim (fun h ↦ h ▸ hw₀x.symm) (fun h ↦ h ▸ hw₀y.symm)
          obtain ⟨ψ₁, hψ₁L, hψψ₁, hψ₁out, hψ₁in⟩ := bridge_swapColors_on_side (S := Sᶜ)
            (u := v) (v := u) (fun h ↦ h huS) hcross' hψL (hψL v) hw₀3
            (Or.inl ⟨hψu_ne_v, hψu_ne_w⟩)
          have hψ₁S : ψ₁.induce S = ψ.induce S := by
            ext ⟨a, ha⟩; exact hψ₁in a (fun h ↦ h ha)
          refine hlift ψ₁ (σ.trans (Equiv.swap (ψ v) w₀)) hψ₁L hψ₁S (hcψ.trans hψψ₁)
            (fun a ha ↦ ?_) (fun w hw ↦ by simp [hψ₁out w hw, hψout w hw])
            (Or.inl ⟨?_, ?_⟩)
          · simp only [Equiv.trans_apply]
            by_cases h1 : σ a = ψ v
            · rw [h1, Equiv.swap_apply_left]; exact hw₀3
            · by_cases h2 : σ a = w₀
              · rw [h2, Equiv.swap_apply_right]; exact hψL v
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hσ3 a ha
          · rw [hψ₁out v hvS, Equiv.swap_apply_left]; exact hw₀x
          · rw [hψ₁out v hvS, Equiv.swap_apply_left]; exact hw₀y
      · have hce : (ψ.induce S).kempeComponent x y z = ∅ :=
          Coloring.kempeComponent_eq_empty_of_notMem (fun h ↦ hmem (Or.inl h))
            (fun h ↦ hmem (Or.inr h))
        refine ⟨ψ, σ, hψL, ?_, hcψ, hσ3, hψout⟩
        ext w; rw [(ψ.induce S).kempeSwap_apply_of_notMem (by rw [hce]; exact id)]

private lemma degree_induce_le_and_lt_of_adj_notMem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    (hreg : G.IsRegularOfDegree 3) :
    (∀ x : S, (G.induce S).degree x ≤ 3) ∧
    (∀ (x : S) (y : V), y ∉ S → G.Adj x.1 y → (G.induce S).degree x < 3) := by
  classical
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : ∀ x : S, ((G.induce S).neighborFinset x).map emb ⊆ G.neighborFinset x.1 := by
    intro x z hz; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    exact (mem_neighborFinset G _ _).mpr ((mem_neighborFinset (G.induce S) _ _).mp hw)
  refine ⟨fun x ↦ ?_, fun x y hy hxy ↦ ?_⟩
  · have hle := Finset.card_le_card (hsub x)
    rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hreg] at hle
    exact hle
  · have hss : ((G.induce S).neighborFinset x).map emb ⊂ G.neighborFinset x.1 := by
      rw [Finset.ssubset_iff_of_subset (hsub x)]
      refine ⟨y, (mem_neighborFinset G _ _).mpr hxy, fun hm ↦ ?_⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hm; exact hy w.2
    have hlt := Finset.card_lt_card hss
    rwa [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hreg] at hlt

/-- **Bridge reduction for cubic Kempe equivalence**: every finite connected `3`-regular simple
graph not isomorphic to `K_4` that possesses a bridge `s(u, v)` is `{0, 1, 2}`-list swappable. -/
theorem isListSwappable_const_three_of_hasBridge [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hk4 : IsEmpty (G ≃g completeGraph (Fin 4))) {u v : V} (huv : G.Adj u v)
    (hnr : ¬ (G.deleteEdges {s(u, v)}).Reachable u v) :
    G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  classical
  obtain ⟨⟨huS, hvS⟩, _, hcross, hconn₁, hconn₂⟩ := bridge_side_props hconn hnr
  let S₁ : Set V := {x | (G.deleteEdges {s(u, v)}).Reachable u x}
  have hcross' : ∀ a ∈ S₁ᶜ, ∀ b ∉ S₁ᶜ, G.Adj a b → a = v ∧ b = u := fun a ha b hb hab ↦ by
    have hbS : b ∈ S₁ := by_contra fun h ↦ hb h
    obtain ⟨rfl, rfl⟩ := hcross b hbS a ha hab.symm; exact ⟨rfl, rfl⟩
  have hdeg₁ := degree_induce_le_and_lt_of_adj_notMem (S := S₁) hreg
  have hdeg₂ := degree_induce_le_and_lt_of_adj_notMem (S := S₁ᶜ) hreg
  have hsw₁ : (G.induce S₁).IsListSwappable listThree :=
    isListSwappable_of_connected_of_forall_degree_le_of_exists_lt hconn₁
      (fun x ↦ (hdeg₁.1 x).trans (by simp [listThree]))
      ⟨⟨u, huS⟩, (hdeg₁.2 ⟨u, huS⟩ v hvS huv).trans_le (by simp [listThree])⟩
  have hsw₂ : (G.induce S₁ᶜ).IsListSwappable listThree :=
    isListSwappable_of_connected_of_forall_degree_le_of_exists_lt hconn₂
      (fun x ↦ (hdeg₂.1 x).trans (by simp [listThree]))
      ⟨⟨v, hvS⟩, (hdeg₂.2 ⟨v, hvS⟩ u (fun h ↦ h huS) huv.symm).trans_le (by simp [listThree])⟩
  refine isListSwappable_iff.mpr ⟨hasListColoring_const_three_of_cubic hconn hreg hk4,
    fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  obtain ⟨d, _, hdL, hdS₁, hc₁d, _, _⟩ := lift_kempeEquiv_bridge_side huS hvS huv hcross hc₁
    (hsw₁.2 (c₁.induce S₁) (c₂.induce S₁) (hc₁.induce S₁) (hc₂.induce S₁))
  obtain ⟨d', σ, hd'L, hd'S₂, hdd', hσ3, hd'S₁⟩ := lift_kempeEquiv_bridge_side (S := S₁ᶜ)
    (u := v) (v := u) hvS (fun h ↦ h huS) huv.symm hcross' hdL
    (hsw₂.2 (d.induce S₁ᶜ) (c₂.induce S₁ᶜ) (hdL.induce S₁ᶜ) (hc₂.induce S₁ᶜ))
  have hd'in : ∀ w ∈ S₁, d' w = σ (c₂ w) := fun w hw ↦ by
    have h1 := hd'S₁ w (fun h ↦ h hw)
    have h2 := DFunLike.congr_fun hdS₁ ⟨w, hw⟩
    simpa [Coloring.induce_apply] using h1.trans (congrArg σ h2)
  have hd'out : ∀ w ∉ S₁, d' w = c₂ w := fun w hw ↦ by
    simpa [Coloring.induce_apply] using DFunLike.congr_fun hd'S₂ ⟨w, hw⟩
  set a := c₂ u; set b := c₂ v
  have hab : a ≠ b := c₂.valid huv
  obtain ⟨w₀, hw₀3, hw₀a, hw₀b⟩ := exists_third_color (hc₂ u) (hc₂ v) hab
  have hstep1 : ∃ (e : G.Coloring ℕ) (τ : Equiv.Perm ℕ),
      e.RespectsList listThree ∧ G.ListKempeEquiv listThree d' e ∧
      e u = a ∧ (∀ x ∈ ({0, 1, 2} : Finset ℕ), τ x ∈ ({0, 1, 2} : Finset ℕ)) ∧
      (∀ w ∈ S₁, e w = τ (c₂ w)) ∧ (∀ w ∉ S₁, e w = c₂ w) := by
    by_cases hdu : d' u = a
    · exact ⟨d', σ, hd'L, ListKempeEquiv.refl d', hdu, hσ3, hd'in, hd'out⟩
    · have hdu_ne_b : d' u ≠ b := fun h ↦ d'.valid huv (h.trans (hd'out v hvS).symm)
      have hdu_w : d' u = w₀ := by
        have h1 := hd'L u; have ha3 := hc₂ u; have hb3 := hc₂ v
        simp only [mem_three_iff] at h1 ha3 hb3 hw₀3; omega
      obtain ⟨e, heL, hd'e, hein, heout⟩ := bridge_swapColors_on_side hvS hcross hd'L (hc₂ u) hw₀3
        (Or.inl ⟨by rw [hd'out v hvS]; exact hab.symm, by rw [hd'out v hvS]; exact hw₀b.symm⟩)
      refine ⟨e, σ.trans (Equiv.swap a w₀), heL, hd'e, ?_, fun x hx ↦ ?_,
        fun w hw ↦ by rw [hein w hw, hd'in w hw]; rfl, fun w hw ↦ by rw [heout w hw, hd'out w hw]⟩
      · rw [hein u huS, hdu_w, Equiv.swap_apply_right]
      · simp only [Equiv.trans_apply]
        by_cases h1 : σ x = a
        · rw [h1, Equiv.swap_apply_left]; exact hw₀3
        · by_cases h2 : σ x = w₀
          · rw [h2, Equiv.swap_apply_right]; exact hc₂ u
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hσ3 x hx
  obtain ⟨e, τ, heL, hd'e, heu, hτ3, hein, heout⟩ := hstep1
  have hτa : τ a = a := by rw [← hein u huS, heu]
  by_cases hτb : τ b = b
  · have hτw : τ w₀ = w₀ := by
      have h1 := hτ3 w₀ hw₀3; have h2 : τ w₀ ≠ a := fun h ↦ hw₀a (τ.injective (h.trans hτa.symm))
      have h3 : τ w₀ ≠ b := fun h ↦ hw₀b (τ.injective (h.trans hτb.symm))
      have ha3 := hc₂ u; have hb3 := hc₂ v
      simp only [mem_three_iff] at h1 ha3 hb3 hw₀3; omega
    have hec₂ : e = c₂ := by
      ext x; by_cases hx : x ∈ S₁
      · rw [hein x hx]
        have hcx := hc₂ x; have ha3 := hc₂ u; have hb3 := hc₂ v
        have hcases : c₂ x = a ∨ c₂ x = b ∨ c₂ x = w₀ := by
          simp only [mem_three_iff] at hcx ha3 hb3 hw₀3; omega
        rcases hcases with h | h | h <;> simp [h, hτa, hτb, hτw]
      · exact heout x hx
    exact hc₁d.trans (hdd'.trans (hec₂ ▸ hd'e))
  · have hτb_w : τ b = w₀ := by
      have h1 := hτ3 b (hc₂ v)
      have h2 : τ b ≠ a := fun h ↦ hab.symm (τ.injective (h.trans hτa.symm))
      have ha3 := hc₂ u; have hb3 := hc₂ v
      simp only [mem_three_iff] at h1 ha3 hb3 hw₀3; omega
    have hτw_b : τ w₀ = b := by
      have h1 := hτ3 w₀ hw₀3; have h2 : τ w₀ ≠ a := fun h ↦ hw₀a (τ.injective (h.trans hτa.symm))
      have h3 : τ w₀ ≠ w₀ := fun h ↦ hw₀b (τ.injective (h.trans hτb_w.symm))
      have ha3 := hc₂ u; have hb3 := hc₂ v
      simp only [mem_three_iff] at h1 ha3 hb3 hw₀3; omega
    obtain ⟨f, _, hef, hfin, hfout⟩ := bridge_swapColors_on_side hvS hcross heL (hc₂ v) hw₀3
      (Or.inr ⟨by rw [heu]; exact hab, by rw [heu]; exact hw₀a.symm⟩)
    have hfc₂ : f = c₂ := by
      ext x; by_cases hx : x ∈ S₁
      · rw [hfin x hx, hein x hx]
        have hcx := hc₂ x; have ha3 := hc₂ u; have hb3 := hc₂ v
        have hcases : c₂ x = a ∨ c₂ x = b ∨ c₂ x = w₀ := by
          simp only [mem_three_iff] at hcx ha3 hb3 hw₀3; omega
        rcases hcases with h | h | h
        · rw [h, hτa, Equiv.swap_apply_of_ne_of_ne hab hw₀a.symm]
        · rw [h, hτb_w, Equiv.swap_apply_right]
        · rw [h, hτw_b, Equiv.swap_apply_left]
      · rw [hfout x hx, heout x hx]
    exact hc₁d.trans (hdd'.trans (hd'e.trans (hfc₂ ▸ hef)))

/-! ### 3. Diamond (`K_4 - e`) Reduction -/

private lemma neighborFinset_eq_triple [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    G.neighborFinset a = {b, c, d} := by
  have hsub : ({b, c, d} : Finset V) ⊆ G.neighborFinset a := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact (mem_neighborFinset G _ _).mpr (by assumption)
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [card_neighborFinset_eq_degree, hreg a, Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_pair hcd]

private lemma not_adj_of_diamond_not_k4 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hk4 : IsEmpty (G ≃g completeGraph (Fin 4))) {u v x y : V}
    (huv : u ≠ v) (hxy : G.Adj x y) (hux : G.Adj u x) (huy : G.Adj u y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) : ¬ G.Adj u v := by
  classical
  intro hadj
  have hcl : ∀ a ∈ ({u, v, x, y} : Set V), ∀ b, G.Adj a b → b ∈ ({u, v, x, y} : Set V) := by
    intro a ha b hab
    have hmem : ∀ s : Finset V, G.neighborFinset a = s → b ∈ s := fun s hs ↦
      hs ▸ (mem_neighborFinset G a b).mpr hab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl
    · have := hmem _ (neighborFinset_eq_triple hreg hadj hux huy hvx.ne hvy.ne hxy.ne)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
    · have := hmem _ (neighborFinset_eq_triple hreg hadj.symm hvx hvy hux.ne huy.ne hxy.ne)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
    · have := hmem _ (neighborFinset_eq_triple hreg hux.symm hvx.symm hxy huv huy.ne hvy.ne)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
    · have := hmem _ (neighborFinset_eq_triple hreg huy.symm hvy.symm hxy.symm huv hux.ne hvx.ne)
      simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
  have hall : ∀ z : V, z ∈ ({u, v, x, y} : Set V) := fun z ↦ by
    obtain ⟨p⟩ := hconn u z
    suffices ∀ {a b : V} (q : G.Walk a b), a ∈ ({u, v, x, y} : Set V) →
        b ∈ ({u, v, x, y} : Set V) from this p (Set.mem_insert u _)
    intro a b q; induction q with
    | nil => exact id
    | cons h _ ih => intro ha; exact ih (hcl _ ha _ h)
  have htop : G = ⊤ := eq_top_iff.mpr fun a b hab ↦ by
    have ha := hall a; have hb := hall b
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals try exact (hab rfl).elim
    all_goals try exact hadj
    all_goals try exact hadj.symm
    all_goals try exact hux
    all_goals try exact hux.symm
    all_goals try exact huy
    all_goals try exact huy.symm
    all_goals try exact hvx
    all_goals try exact hvx.symm
    all_goals try exact hvy
    all_goals try exact hvy.symm
    all_goals try exact hxy
    exact hxy.symm
  exact ne_top_of_cubic_not_k4 hconn hreg hk4 htop

/-- **Diamond (`K_4 - e`) reduction for cubic Kempe equivalence**: every finite connected
`3`-regular simple graph not isomorphic to `K_4` containing a diamond subgraph (`K_4 - e`) is
`{0, 1, 2}`-list swappable. -/
theorem isListSwappable_const_three_of_hasDiamond [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hk4 : IsEmpty (G ≃g completeGraph (Fin 4))) {u v x y : V}
    (huv : u ≠ v) (hxy : G.Adj x y) (hux : G.Adj u x) (huy : G.Adj u y)
    (hvx : G.Adj v x) (hvy : G.Adj v y) :
    G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  classical
  have hnuv : ¬ G.Adj u v := not_adj_of_diamond_not_k4 hconn hreg hk4 huv hxy hux huy hvx hvy
  have hNx : G.neighborFinset x = {u, v, y} :=
    neighborFinset_eq_triple hreg hux.symm hvx.symm hxy huv huy.ne hvy.ne
  have hNy : G.neighborFinset y = {u, v, x} :=
    neighborFinset_eq_triple hreg huy.symm hvy.symm hxy.symm huv hux.ne hvx.ne
  let W := {z : V // z ≠ x ∧ z ≠ y ∧ z ≠ v}
  let w₀ : W := ⟨u, hux.ne, huy.ne, huv⟩
  let H : SimpleGraph W :=
    { Adj := fun p q ↦ p ≠ q ∧
        ((p ≠ w₀ ∧ q ≠ w₀ ∧ G.Adj p.1 q.1) ∨
         (p = w₀ ∧ (G.Adj u q.1 ∨ G.Adj v q.1)) ∨
         (q = w₀ ∧ (G.Adj u p.1 ∨ G.Adj v p.1)))
      symm := ⟨fun p q ⟨hne, h⟩ ↦ ⟨hne.symm, by
        rcases h with ⟨hp, hq, ha⟩ | ⟨hp, ha⟩ | ⟨hq, ha⟩
        · exact Or.inl ⟨hq, hp, ha.symm⟩
        · exact Or.inr (Or.inr ⟨hp, ha⟩)
        · exact Or.inr (Or.inl ⟨hq, ha⟩)⟩⟩
      loopless := ⟨fun p ⟨hne, _⟩ ↦ hne rfl⟩ }
  let proj : V → W := fun z ↦
    if h : z ≠ x ∧ z ≠ y ∧ z ≠ v then ⟨z, h⟩ else w₀
  have hproj_W : ∀ p : W, proj p.1 = p := fun ⟨z, hz⟩ ↦ by simp [proj, hz]
  have hproj_adj : ∀ a₁ b₁ : V, G.Adj a₁ b₁ → proj a₁ = proj b₁ ∨ H.Adj (proj a₁) (proj b₁) := by
    intro a₁ b₁ hab
    by_cases hEq : proj a₁ = proj b₁
    · exact Or.inl hEq
    · right; refine ⟨hEq, ?_⟩
      by_cases ha : a₁ ≠ x ∧ a₁ ≠ y ∧ a₁ ≠ v <;> by_cases hb : b₁ ≠ x ∧ b₁ ≠ y ∧ b₁ ≠ v
      · by_cases hau : a₁ = u
        · subst hau; right; left
          exact ⟨by simp [proj, w₀, ha], Or.inl (by simpa [proj, hb] using hab)⟩
        · by_cases hbu : b₁ = u
          · subst hbu; right; right
            exact ⟨by simp [proj, w₀, hb], Or.inl (by simpa [proj, ha] using hab.symm)⟩
          · left; refine ⟨fun h ↦ hau (by simpa [proj, ha, w₀] using congrArg Subtype.val h),
              fun h ↦ hbu (by simpa [proj, hb, w₀] using congrArg Subtype.val h),
              by simpa [proj, ha, hb] using hab⟩
      · have hbv : b₁ = v := by
          by_cases hbx : b₁ = x
          · have hm := hNx ▸ (mem_neighborFinset G x a₁).mpr (hbx ▸ hab.symm)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h1 | h1
            · exact (hEq (by simp [proj, w₀, h1, hbx, hux.ne, huy.ne, huv])).elim
            · exact (ha.2.2 h1).elim
            · exact (ha.2.1 h1).elim
          · by_cases hby : b₁ = y
            · have hm := hNy ▸ (mem_neighborFinset G y a₁).mpr (hby ▸ hab.symm)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h1 | h1
              · exact (hEq (by simp [proj, w₀, h1, hby, hux.ne, huy.ne, huv])).elim
              · exact (ha.2.2 h1).elim
              · exact (ha.1 h1).elim
            · tauto
        subst hbv; right; right
        exact ⟨by simp [proj, w₀], Or.inr (by simpa [proj, ha] using hab.symm)⟩
      · have hav : a₁ = v := by
          by_cases hax : a₁ = x
          · have hm := hNx ▸ (mem_neighborFinset G x b₁).mpr (hax ▸ hab)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h1 | h1
            · exact (hEq (by simp [proj, w₀, h1, hax, hux.ne, huy.ne, huv])).elim
            · exact (hb.2.2 h1).elim
            · exact (hb.2.1 h1).elim
          · by_cases hay : a₁ = y
            · have hm := hNy ▸ (mem_neighborFinset G y b₁).mpr (hay ▸ hab)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h1 | h1
              · exact (hEq (by simp [proj, w₀, h1, hay, hux.ne, huy.ne, huv])).elim
              · exact (hb.2.2 h1).elim
              · exact (hb.1 h1).elim
            · tauto
        subst hav; right; left
        exact ⟨by simp [proj, w₀], Or.inr (by simpa [proj, hb] using hab)⟩
      · exact (hEq (by simp [proj, ha, hb])).elim
  have hH_conn : H.Connected := by
    have : Nonempty W := ⟨w₀⟩
    refine Connected.mk fun p q ↦ ?_
    obtain ⟨walk⟩ := hconn p.1 q.1
    suffices ∀ {a b : V}, G.Walk a b → H.Reachable (proj a) (proj b) by
      simpa [hproj_W] using this walk
    intro a b walk; induction walk with
    | nil => exact Reachable.refl _
    | @cons a₁ b₁ _ hab _ ih =>
      exact (hproj_adj a₁ b₁ hab).elim (fun h ↦ h ▸ ih) (fun h ↦ h.reachable.trans ih)
  have hH_deg_w0 : H.degree w₀ ≤ 2 := by
    let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : (H.neighborFinset w₀).map emb ⊆
        ((G.neighborFinset u).erase x).erase y ∪ ((G.neighborFinset v).erase x).erase y := by
      intro z hz; obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hz
      have hadj := (mem_neighborFinset H w₀ q).mp hq
      have hqne : q ≠ w₀ := hadj.1.symm
      have hor : G.Adj u q.1 ∨ G.Adj v q.1 := by
        rcases hadj.2 with ⟨hp, _, _⟩ | ⟨_, h⟩ | ⟨hq0, _⟩
        · exact (hp rfl).elim
        · exact h
        · exact (hqne hq0).elim
      rcases hor with huq | hvq
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨q.2.2.1,
          Finset.mem_erase.mpr ⟨q.2.1, (mem_neighborFinset G _ _).mpr huq⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨q.2.2.1,
          Finset.mem_erase.mpr ⟨q.2.1, (mem_neighborFinset G _ _).mpr hvq⟩⟩)
    have hc1 : (((G.neighborFinset u).erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem
            (Finset.mem_erase.mpr ⟨hxy.ne', (mem_neighborFinset G _ _).mpr huy⟩),
        Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hux),
        card_neighborFinset_eq_degree, hreg u]
    have hc2 : (((G.neighborFinset v).erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem
            (Finset.mem_erase.mpr ⟨hxy.ne', (mem_neighborFinset G _ _).mpr hvy⟩),
        Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hvx),
        card_neighborFinset_eq_degree, hreg v]
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_map, card_neighborFinset_eq_degree, hc1, hc2] at hle; exact hle
  have hH_deg : ∀ p : W, H.degree p ≤ 3 := fun p ↦ by
    by_cases hp : p = w₀
    · subst hp; exact hH_deg_w0.trans (by omega)
    · let f : W → V := fun q ↦ if q = w₀ then (if G.Adj p.1 u then u else v) else q.1
      have hinj : Set.InjOn f (H.neighborFinset p : Set W) := by
        intro q₁ _ q₂ _ hEq; dsimp only [f] at hEq
        by_cases h1 : q₁ = w₀ <;> by_cases h2 : q₂ = w₀
        · exact h1.trans h2.symm
        · simp only [h1, h2, ↓reduceIte] at hEq
          split_ifs at hEq with hpu
          · exact (h2 (Subtype.ext hEq.symm)).elim
          · exact (q₂.2.2.2 hEq.symm).elim
        · simp only [h1, h2, ↓reduceIte] at hEq
          split_ifs at hEq with hpu
          · exact (h1 (Subtype.ext hEq)).elim
          · exact (q₁.2.2.2 hEq).elim
        · simp only [h1, h2, ↓reduceIte] at hEq; exact Subtype.ext hEq
      have hsub : (H.neighborFinset p).image f ⊆ G.neighborFinset p.1 := by
        intro z hz; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
        have hadj := (mem_neighborFinset H p q).mp hq
        dsimp only [f]
        by_cases hq0 : q = w₀
        · simp only [hq0, ↓reduceIte]
          split_ifs with hpu
          · exact (mem_neighborFinset G _ _).mpr hpu
          · rcases hadj.2 with ⟨_, hq', _⟩ | ⟨hp', _⟩ | ⟨_, ha⟩
            · exact (hq' hq0).elim
            · exact (hp hp').elim
            · exact (mem_neighborFinset G _ _).mpr (ha.resolve_left (fun h ↦ hpu h.symm)).symm
        · simp only [hq0, ↓reduceIte]
          rcases hadj.2 with ⟨_, _, ha⟩ | ⟨hp', _⟩ | ⟨hq', _⟩
          · exact (mem_neighborFinset G _ _).mpr ha
          · exact (hp hp').elim
          · exact (hq0 hq').elim
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, hreg p.1] at hle
      exact hle
  have hH_swap : H.IsListSwappable listThree :=
    isListSwappable_of_connected_of_forall_degree_le_of_exists_lt hH_conn
      (fun p ↦ (hH_deg p).trans (by simp [listThree]))
      ⟨w₀, lt_of_le_of_lt hH_deg_w0 (by simp [listThree])⟩
  have hcol_uv : ∀ {c : G.Coloring ℕ}, c.RespectsList listThree → c u = c v := fun {c} hc ↦ by
    have hu3 := hc u; have hv3 := hc v; have hx3 := hc x; have hy3 := hc y
    have h1 := c.valid hux; have h2 := c.valid huy; have h3 := c.valid hvx
    have h4 := c.valid hvy; have h5 := c.valid hxy
    simp only [mem_three_iff] at hu3 hv3 hx3 hy3; omega
  let pCol : ∀ (c : G.Coloring ℕ), c.RespectsList listThree → H.Coloring ℕ := fun c hc ↦
    Coloring.mk (fun p ↦ c p.1) fun {p q} ⟨_, hpq⟩ ↦ by
      rcases hpq with ⟨_, _, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · exact c.valid ha
      · exact ha.elim (c.valid ·) (fun h ↦ hcol_uv hc ▸ c.valid h)
      · exact ha.elim (fun h ↦ (c.valid h).symm) (fun h ↦ hcol_uv hc ▸ (c.valid h).symm)
  have hcomp_iff : ∀ {c : G.Coloring ℕ} (hc : c.RespectsList listThree) {a b : ℕ}
      (ha : a ∈ ({0, 1, 2} : Finset ℕ)) (hb : b ∈ ({0, 1, 2} : Finset ℕ)) (hab : a ≠ b)
      (z p : W),
      p.1 ∈ c.kempeComponent a b z.1 ↔ p ∈ (pCol c hc).kempeComponent a b z := by
    intro c hc a b ha hb hab z p
    have huv_eq := hcol_uv hc
    constructor
    · intro hp
      obtain ⟨hz, hp', ⟨walk⟩⟩ := Coloring.mem_kempeComponent_iff.mp hp
      refine ⟨hz, hp', ?_⟩
      change (H.induce {s : W | c s.1 = a ∨ c s.1 = b}).Reachable ⟨z, hz⟩ ⟨p, hp'⟩
      by_cases hcu : c u = a ∨ c u = b
      · have hpc : ∀ s : V, (c s = a ∨ c s = b) → c (proj s).1 = a ∨ c (proj s).1 = b := by
          intro s hs; dsimp only [proj]; split_ifs
          · exact hs
          · exact hcu
        suffices ∀ {s₁ s₂ : {s : V | c s = a ∨ c s = b}}
            (q : (G.induce {s : V | c s = a ∨ c s = b}).Walk s₁ s₂),
            (H.induce {s : W | c s.1 = a ∨ c s.1 = b}).Reachable
              ⟨proj s₁.1, hpc s₁.1 s₁.2⟩ ⟨proj s₂.1, hpc s₂.1 s₂.2⟩ by
          simpa [hproj_W] using this walk
        intro s₁ s₂ q; induction q with
        | nil => exact Reachable.refl _
        | @cons r₁ r₂ _ hr _ ih =>
          rcases hproj_adj r₁.1 r₂.1 hr with heq | hadj
          · exact (Subtype.ext heq : (⟨proj r₁.1, _⟩ : {s : W | c s.1 = a ∨ c s.1 = b}) =
              ⟨proj r₂.1, _⟩) ▸ ih
          · exact (Adj.reachable (show (H.induce {s : W | c s.1 = a ∨ c s.1 = b}).Adj
              ⟨proj r₁.1, _⟩ ⟨proj r₂.1, _⟩ from hadj)).trans ih
      · push Not at hcu
        have hcv : c v ≠ a ∧ c v ≠ b := huv_eq ▸ hcu
        suffices ∀ {s₁ s₂ : {s : V | c s = a ∨ c s = b}}
            (q : (G.induce {s : V | c s = a ∨ c s = b}).Walk s₁ s₂),
            (h₁ : s₁.1 ≠ x ∧ s₁.1 ≠ y ∧ s₁.1 ≠ v) →
            ∃ h₂ : s₂.1 ≠ x ∧ s₂.1 ≠ y ∧ s₂.1 ≠ v,
              (H.induce {s : W | c s.1 = a ∨ c s.1 = b}).Reachable
                ⟨⟨s₁.1, h₁⟩, s₁.2⟩ ⟨⟨s₂.1, h₂⟩, s₂.2⟩ by
          obtain ⟨_, hr⟩ := this walk z.2; exact hr
        intro s₁ s₂ q; induction q with
        | nil => intro h₁; exact ⟨h₁, Reachable.refl _⟩
        | @cons r₁ r₂ _ hr _ ih =>
          intro h₁
          have h₂ : r₂.1 ≠ x ∧ r₂.1 ≠ y ∧ r₂.1 ≠ v := by
            refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ r₂.2.elim (heq ▸ hcv.1) (heq ▸ hcv.2)⟩
            · have hm := hNx ▸ (mem_neighborFinset G x r₁.1).mpr (heq ▸ hr.symm)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h1 | h1
              · exact r₁.2.elim (h1 ▸ hcu.1) (h1 ▸ hcu.2)
              · exact h₁.2.2 h1
              · exact h₁.2.1 h1
            · have hm := hNy ▸ (mem_neighborFinset G y r₁.1).mpr (heq ▸ hr.symm)
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h1 | h1
              · exact r₁.2.elim (h1 ▸ hcu.1) (h1 ▸ hcu.2)
              · exact h₁.2.2 h1
              · exact h₁.1 h1
          have hr₁_ne : (⟨r₁.1, h₁⟩ : W) ≠ w₀ := fun h ↦
            r₁.2.elim (congrArg Subtype.val h ▸ hcu.1) (congrArg Subtype.val h ▸ hcu.2)
          have hr₂_ne : (⟨r₂.1, h₂⟩ : W) ≠ w₀ := fun h ↦
            r₂.2.elim (congrArg Subtype.val h ▸ hcu.1) (congrArg Subtype.val h ▸ hcu.2)
          have hstep : (H.induce {s : W | c s.1 = a ∨ c s.1 = b}).Adj
              ⟨⟨r₁.1, h₁⟩, r₁.2⟩ ⟨⟨r₂.1, h₂⟩, r₂.2⟩ :=
            ⟨fun h ↦ hr.ne (Subtype.ext (congrArg (fun t : W ↦ t.1) h)),
              Or.inl ⟨hr₁_ne, hr₂_ne, hr⟩⟩
          obtain ⟨h₃, hr'⟩ := ih h₂
          exact ⟨h₃, hstep.reachable.trans hr'⟩
    · intro hp
      obtain ⟨hz, hp', ⟨walk⟩⟩ := Coloring.mem_kempeComponent_iff.mp hp
      refine ⟨hz, hp', ?_⟩
      have huv_reach : ∀ (hu : c u = a ∨ c u = b),
          (G.induce {s : V | c s = a ∨ c s = b}).Reachable ⟨u, hu⟩
            ⟨v, by change c v = a ∨ c v = b; rwa [← huv_eq]⟩ :=
        fun hu ↦ by
        have hv : c v = a ∨ c v = b := by rwa [← huv_eq]
        have hxy_ab : (c x = a ∨ c x = b) ∨ (c y = a ∨ c y = b) := by
          have hu3 := hc u; have hx3 := hc x; have hy3 := hc y
          have h1 := c.valid hux; have h2 := c.valid huy; have h3 := c.valid hxy
          simp only [mem_three_iff] at ha hb hu3 hx3 hy3; omega
        rcases hxy_ab with hxab | hyab
        · exact (Adj.reachable (show (G.induce _).Adj ⟨u, hu⟩ ⟨x, hxab⟩ from hux)).trans
            (Adj.reachable (show (G.induce _).Adj ⟨x, hxab⟩ ⟨v, hv⟩ from hvx.symm))
        · exact (Adj.reachable (show (G.induce _).Adj ⟨u, hu⟩ ⟨y, hyab⟩ from huy)).trans
            (Adj.reachable (show (G.induce _).Adj ⟨y, hyab⟩ ⟨v, hv⟩ from hvy.symm))
      suffices ∀ {s₁ s₂ : {s : W | c s.1 = a ∨ c s.1 = b}}
          (q : (H.induce {s : W | c s.1 = a ∨ c s.1 = b}).Walk s₁ s₂),
          (G.induce {s : V | c s = a ∨ c s = b}).Reachable ⟨s₁.1.1, s₁.2⟩ ⟨s₂.1.1, s₂.2⟩ from
        this walk
      intro s₁ s₂ q; induction q with
      | nil => exact Reachable.refl _
      | @cons r₁ r₂ _ hr _ ih =>
        refine Reachable.trans ?_ ih
        rcases hr.2 with ⟨_, _, hadj⟩ | ⟨hr1, hadj⟩ | ⟨hr2, hadj⟩
        · exact Adj.reachable hadj
        · have hr1u : r₁.1.1 = u := congrArg Subtype.val hr1
          have hu : c u = a ∨ c u = b := hr1u ▸ r₁.2
          have h1 : (⟨r₁.1.1, r₁.2⟩ : {s : V | c s = a ∨ c s = b}) = ⟨u, hu⟩ := Subtype.ext hr1u
          rw [h1]
          exact hadj.elim (fun h ↦ Adj.reachable h)
            (fun h ↦ (huv_reach hu).trans
              (Adj.reachable (show (G.induce {s : V | c s = a ∨ c s = b}).Adj
                ⟨v, by change c v = a ∨ c v = b; rwa [← huv_eq]⟩ ⟨r₂.1.1, r₂.2⟩ from h)))
        · have hr2u : r₂.1.1 = u := congrArg Subtype.val hr2
          have hu : c u = a ∨ c u = b := hr2u ▸ r₂.2
          have h2 : (⟨r₂.1.1, r₂.2⟩ : {s : V | c s = a ∨ c s = b}) = ⟨u, hu⟩ := Subtype.ext hr2u
          rw [h2]
          exact hadj.elim (fun h ↦ Adj.reachable h.symm)
            (fun h ↦ (Adj.reachable (show (G.induce {s : V | c s = a ∨ c s = b}).Adj
              ⟨r₁.1.1, r₁.2⟩ ⟨v, by change c v = a ∨ c v = b; rwa [← huv_eq]⟩ from h.symm)).trans
              (huv_reach hu).symm)
  refine isListSwappable_iff.mpr ⟨hasListColoring_const_three_of_cubic hconn hreg hk4,
    fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  have hlift : ∀ d : H.Coloring ℕ, H.ListKempeEquiv listThree (pCol c₁ hc₁) d →
      ∃ ψ : G.Coloring ℕ, ∃ hψ : ψ.RespectsList listThree,
        pCol ψ hψ = d ∧ G.ListKempeEquiv listThree c₁ ψ := by
    intro d hd; rw [listKempeEquiv_iff] at hd; induction hd with
    | refl => exact ⟨c₁, hc₁, rfl, ListKempeEquiv.refl c₁⟩
    | @tail d₀ _ _ hstep ih =>
      obtain ⟨ψ, hψ, rfl, hc₁ψ⟩ := ih
      obtain ⟨_, a, b, z, rfl, hval⟩ := listKempeStep_iff.mp hstep
      by_cases hab : a = b
      · subst hab; exact ⟨ψ, hψ, by simp, hc₁ψ⟩
      · by_cases hz : ψ z.1 = a ∨ ψ z.1 = b
        · have habL : a ∈ ({0, 1, 2} : Finset ℕ) ∧ b ∈ ({0, 1, 2} : Finset ℕ) := by
            have hzself : z ∈ (pCol ψ hψ).kempeComponent a b z :=
              Coloring.mem_kempeComponent_self_iff.mpr hz
            have hzx := hval z; rw [(pCol ψ hψ).kempeSwap_apply_of_mem_swap hzself] at hzx
            have hzx' : Equiv.swap a b (ψ z.1) ∈ ({0, 1, 2} : Finset ℕ) := hzx
            rcases hz with h1 | h2
            · exact ⟨h1 ▸ hψ z.1, by simpa [h1] using hzx'⟩
            · exact ⟨by simpa [h2] using hzx', h2 ▸ hψ z.1⟩
          have hvalG : G.IsListValidKempeSwap listThree ψ a b z.1 :=
            isListValidKempeSwap_of_const_list hψ habL.1 habL.2 z.1
          refine ⟨ψ.kempeSwap a b z.1, hvalG, ?_,
            hc₁ψ.trans (ListKempeEquiv.of_kempeSwap hψ hvalG)⟩
          ext p; change ψ.kempeSwap a b z.1 p.1 = (pCol ψ hψ).kempeSwap a b z p
          by_cases hpm : p ∈ (pCol ψ hψ).kempeComponent a b z
          · rw [ψ.kempeSwap_apply_of_mem_swap ((hcomp_iff hψ habL.1 habL.2 hab z p).mpr hpm),
              (pCol ψ hψ).kempeSwap_apply_of_mem_swap hpm]; rfl
          · rw [ψ.kempeSwap_apply_of_notMem (mt (hcomp_iff hψ habL.1 habL.2 hab z p).mp hpm),
              (pCol ψ hψ).kempeSwap_apply_of_notMem hpm]; rfl
        · have hce : (pCol ψ hψ).kempeComponent a b z = ∅ :=
            Coloring.kempeComponent_eq_empty_of_notMem (fun h ↦ hz (Or.inl h))
              (fun h ↦ hz (Or.inr h))
          refine ⟨ψ, hψ, ?_, hc₁ψ⟩
          ext p; rw [(pCol ψ hψ).kempeSwap_apply_of_notMem (by rw [hce]; exact id)]
  obtain ⟨ψ, hψ, hψ_eq, hc₁ψ⟩ := hlift (pCol c₂ hc₂)
    (hH_swap.2 _ _ (fun p ↦ hc₁ p.1) (fun p ↦ hc₂ p.1))
  have hψW : ∀ p : W, ψ p.1 = c₂ p.1 := fun p ↦ DFunLike.congr_fun hψ_eq p
  have hψu : ψ u = c₂ u := hψW w₀
  have hψv : ψ v = c₂ v := (hcol_uv hψ).symm.trans (hψu.trans (hcol_uv hc₂))
  by_cases hψx : ψ x = c₂ x
  · have hψy : ψ y = c₂ y := by
      have hu3 := hc₂ u; have hx3 := hc₂ x; have hy3 := hc₂ y; have hψy3 := hψ y
      have h1 := ψ.valid huy; have h2 := ψ.valid hxy; have h3 := c₂.valid huy
      have h4 := c₂.valid hxy; have h5 := c₂.valid hux
      rw [hψu] at h1; rw [hψx] at h2
      simp only [mem_three_iff] at hu3 hx3 hy3 hψy3; omega
    have hEq : ψ = c₂ := by
      ext z; by_cases hz : z ≠ x ∧ z ≠ y ∧ z ≠ v
      · exact hψW ⟨z, hz⟩
      · rcases (by tauto : z = x ∨ z = y ∨ z = v) with rfl | rfl | rfl <;> assumption
    exact hEq ▸ hc₁ψ
  · have hxy_sw : ψ x = c₂ y ∧ ψ y = c₂ x := by
      have hu3 := hc₂ u; have hx3 := hc₂ x; have hy3 := hc₂ y
      have hψx3 := hψ x; have hψy3 := hψ y
      have h1 := ψ.valid hux; have h2 := ψ.valid huy; have h3 := ψ.valid hxy
      have h4 := c₂.valid hux; have h5 := c₂.valid huy; have h6 := c₂.valid hxy
      rw [hψu] at h1 h2; simp only [mem_three_iff] at hu3 hx3 hy3 hψx3 hψy3; omega
    have hcomp_xy : ψ.kempeComponent (ψ x) (ψ y) x = {x, y} := by
      ext t; constructor
      · intro ht; obtain ⟨_, _, ⟨walk⟩⟩ := Coloring.mem_kempeComponent_iff.mp ht
        suffices ∀ {s₁ s₂ : {s : V | ψ s = ψ x ∨ ψ s = ψ y}}
            (q : (G.induce {s : V | ψ s = ψ x ∨ ψ s = ψ y}).Walk s₁ s₂),
            (s₁.1 = x ∨ s₁.1 = y) → (s₂.1 = x ∨ s₂.1 = y) from this walk (Or.inl rfl)
        intro s₁ s₂ q; induction q with
        | nil => exact id
        | @cons r₁ r₂ _ hr _ ih =>
          intro h1; apply ih
          have hru : ψ u ≠ ψ x ∧ ψ u ≠ ψ y := ⟨ψ.valid hux, ψ.valid huy⟩
          have hrv : ψ v ≠ ψ x ∧ ψ v ≠ ψ y := ⟨ψ.valid hvx, ψ.valid hvy⟩
          have hr' : G.Adj r₁.1 r₂.1 := hr
          rcases h1 with hrx | hry
          · rw [hrx] at hr'
            have hm : r₂.1 ∈ ({u, v, y} : Finset V) := hNx ▸ (mem_neighborFinset G x r₂.1).mpr hr'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h2 | h2 | h2
            · exact (r₂.2.elim (h2 ▸ hru.1) (h2 ▸ hru.2)).elim
            · exact (r₂.2.elim (h2 ▸ hrv.1) (h2 ▸ hrv.2)).elim
            · exact Or.inr h2
          · rw [hry] at hr'
            have hm : r₂.1 ∈ ({u, v, x} : Finset V) := hNy ▸ (mem_neighborFinset G y r₂.1).mpr hr'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h2 | h2 | h2
            · exact (r₂.2.elim (h2 ▸ hru.1) (h2 ▸ hru.2)).elim
            · exact (r₂.2.elim (h2 ▸ hrv.1) (h2 ▸ hrv.2)).elim
            · exact Or.inl h2
      · rintro (rfl | rfl)
        · exact Coloring.mem_kempeComponent_self_iff.mpr (Or.inl rfl)
        · exact ψ.kempeComponent_adj_mem (Coloring.mem_kempeComponent_self_iff.mpr (Or.inl rfl))
            hxy (Or.inr rfl)
    have hval : G.IsListValidKempeSwap listThree ψ (ψ x) (ψ y) x :=
      isListValidKempeSwap_of_const_list hψ (hψ x) (hψ y) x
    have hEq : ψ.kempeSwap (ψ x) (ψ y) x = c₂ := by
      ext z; by_cases hz : z = x ∨ z = y
      · rcases hz with rfl | rfl
        · rw [ψ.kempeSwap_apply_of_mem_left (by rw [hcomp_xy]; exact Or.inl rfl) rfl]
          exact hxy_sw.2
        · rw [ψ.kempeSwap_apply_of_mem_right (by rw [hcomp_xy]; exact Or.inr rfl) rfl]
          exact hxy_sw.1
      · push Not at hz
        rw [ψ.kempeSwap_apply_of_notMem (by rw [hcomp_xy]; rintro (rfl | rfl) <;> tauto)]
        by_cases hzv : z = v
        · exact hzv ▸ hψv
        · exact hψW ⟨z, hz.1, hz.2, hzv⟩
    exact hc₁ψ.trans (hEq ▸ ListKempeEquiv.of_kempeSwap hψ hval)

end PaperLib.SimpleGraph.Kempe
