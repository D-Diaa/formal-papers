module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.Defs

import PaperLib.Combinatorics.SimpleGraph.Kempe.DegreeChoosability

/-!
# Versatile Extensions Across Connected Non-Gallai Induced Subgraphs

Versatile list-coloring extension across connected induced subgraphs `G.induce S`:
- **Greedy excess-degree versatile extension**
  (`SimpleGraph.exists_isVersatileAt_extend_of_exists_degree_lt`): extending an `(a, b)`-versatile
  coloring from `Sᶜ` to `G` when `G.degree v ≤ (L v).card` on `S` and `G.degree u < (L u).card`
  at some `u ∈ S`, without merging `(a, b)`-Kempe components of `Sᶜ`.
- **Good-cycle versatile extension**
  (`SimpleGraph.exists_isVersatileAt_extend_of_not_isGallaiTree`):
  extending an `(a, b)`-versatile coloring from `Sᶜ` to `G` whenever `G.induce S` is connected,
  not a Gallai tree, and `G.degree v ≤ (L v).card` on `S`.
- **Concrete `[Nontrivial]` witness**: `SimpleGraph.exists_isVersatileAt_extend_witness_fin_five`.

## Main declarations

- `SimpleGraph.exists_isVersatileAt_extend_of_exists_degree_lt`
- `SimpleGraph.exists_isVersatileAt_extend_of_not_isGallaiTree`
- `SimpleGraph.exists_isVersatileAt_extend_witness_fin_five`
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Versatile Reduced Lists and Single-Vertex Extension -/

section ReducedListAndExtension

private noncomputable def versatileReducedList {V α : Type*} {G : SimpleGraph V}
    (L : V → Finset α) (U : Set V) (cU : (G.induce U).Coloring α)
    (a b : α) (x : V) : Finset α := by
  classical
  exact (L x).filter fun col ↦ (∀ y : U, G.Adj x y.1 → cU y ≠ col) ∧
    ((col = a ∨ col = b) →
      (∀ y : U, G.Adj x y.1 → (cU y = a ∨ cU y = b) → a ∈ L x ∧ b ∈ L x) ∧
      (∀ y₁ y₂ : U, G.Adj x y₁.1 → (cU y₁ = a ∨ cU y₁ = b) →
        G.Adj x y₂.1 → (cU y₂ = a ∨ cU y₂ = b) → y₁ = y₂))

private lemma mem_versatileReducedList_iff {V α : Type*} {G : SimpleGraph V}
    {L : V → Finset α} {U : Set V} {cU : (G.induce U).Coloring α}
    {a b : α} {x : V} {col : α} :
    col ∈ versatileReducedList L U cU a b x ↔
      col ∈ L x ∧ (∀ y : U, G.Adj x y.1 → cU y ≠ col) ∧
      ((col = a ∨ col = b) →
        (∀ y : U, G.Adj x y.1 → (cU y = a ∨ cU y = b) → a ∈ L x ∧ b ∈ L x) ∧
        (∀ y₁ y₂ : U, G.Adj x y₁.1 → (cU y₁ = a ∨ cU y₁ = b) →
          G.Adj x y₂.1 → (cU y₂ = a ∨ cU y₂ = b) → y₁ = y₂)) := by
  classical simp [versatileReducedList]

private lemma versatileReducedList_subset {V α : Type*} {G : SimpleGraph V}
    (L : V → Finset α) (U : Set V) (cU : (G.induce U).Coloring α) (a b : α) (x : V) :
    versatileReducedList L U cU a b x ⊆ L x :=
  fun _ h ↦ (mem_versatileReducedList_iff.mp h).1

private lemma card_ab_sdiff_le_one_of_unique {V α : Type*} [DecidableEq α] {G : SimpleGraph V}
    {L : V → Finset α} {U : Set V} (cU : (G.induce U).Coloring α) {a b : α} {v : V}
    {D : Finset α} (hD_sub : D ⊆ L v \ versatileReducedList L U cU a b v)
    (hD_ab : ∀ col ∈ D, col = a ∨ col = b) {z' : U} (hz'_ab : cU z' = a ∨ cU z' = b)
    (huniq : a ∈ D → b ∈ D →
      ∀ u : U, G.Adj v u.1 → (cU u = a ∨ cU u = b) → u = z') : D.card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun c₁ h₁ c₂ h₂ ↦ by_contra fun hne ↦ ?_
  have ⟨hab_ne, haD, hbD⟩ : a ≠ b ∧ a ∈ D ∧ b ∈ D := by
    rcases hD_ab c₁ h₁ with rfl | rfl <;> rcases hD_ab c₂ h₂ with rfl | rfl
    exacts [(hne rfl).elim, ⟨hne, h₁, h₂⟩, ⟨Ne.symm hne, h₂, h₁⟩, (hne rfl).elim]
  have huniq' := huniq haD hbD
  have haL := (Finset.mem_sdiff.mp (hD_sub haD)).1
  have hbL := (Finset.mem_sdiff.mp (hD_sub hbD)).1
  let other := if cU z' = a then b else a
  have hother_D : other ∈ D := by by_cases hca : cU z' = a <;> simp [other, hca, haD, hbD]
  have hother_ne : other ≠ cU z' := by
    dsimp [other]; split_ifs with hca
    · rw [hca]; exact hab_ne.symm
    · exact fun h ↦ hab_ne (h.trans (hz'_ab.resolve_left hca))
  have hother_L : other ∈ L v := by by_cases hca : cU z' = a <;> simp [other, hca, haL, hbL]
  exact (Finset.mem_sdiff.mp (hD_sub hother_D)).2 (mem_versatileReducedList_iff.mpr
    ⟨hother_L, fun u hvu heq ↦ hother_ne (heq.symm.trans (congrArg cU (huniq' u hvu
      (by dsimp [other] at heq; split_ifs at heq <;> simp [← heq])))),
    fun _ ↦ ⟨fun _ _ _ ↦ ⟨haL, hbL⟩, fun u₁ u₂ h₁ hu₁ h₂ hu₂ ↦
      (huniq' u₁ h₁ hu₁).trans (huniq' u₂ h₂ hu₂).symm⟩⟩)

private lemma card_sdiff_versatileReducedList_split {V α : Type*} [Fintype V] [DecidableEq α]
    {G : SimpleGraph V} [DecidableRel G.Adj] (L : V → Finset α) (U : Set V)
    [DecidablePred (· ∈ U)] (cU : (G.induce U).Coloring α) (a b : α) (x : V) {M : Finset V}
    (hMN : M ⊆ ((G.neighborFinset x).filter (· ∈ U)).filter
      (fun y ↦ ∃ hy : y ∈ U, cU ⟨y, hy⟩ ≠ a ∧ cU ⟨y, hy⟩ ≠ b))
    (himg : (((G.neighborFinset x).filter (· ∈ U)).filter
      (fun y ↦ ∃ hy : y ∈ U, cU ⟨y, hy⟩ ≠ a ∧ cU ⟨y, hy⟩ ≠ b)).image
        (fun y ↦ if hy : y ∈ U then cU ⟨y, hy⟩ else a) ⊆
      M.image (fun y ↦ if hy : y ∈ U then cU ⟨y, hy⟩ else a)) :
    (L x).card - (((G.neighborFinset x).filter (· ∈ U)).card -
      ((((G.neighborFinset x).filter (· ∈ U)).filter
        (fun y ↦ ∃ hy : y ∈ U, cU ⟨y, hy⟩ ≠ a ∧ cU ⟨y, hy⟩ ≠ b)).card - M.card)) ≤
      (versatileReducedList L U cU a b x).card := by
  classical
  let R := L x \ versatileReducedList L U cU a b x
  let NU := (G.neighborFinset x).filter (· ∈ U)
  let Rne := R.filter (fun col ↦ col ≠ a ∧ col ≠ b)
  let Rab := R.filter (fun col ↦ col = a ∨ col = b)
  let Nne := NU.filter (fun y ↦ ∃ hy : y ∈ U, cU ⟨y, hy⟩ ≠ a ∧ cU ⟨y, hy⟩ ≠ b)
  let Nab := NU.filter (fun y ↦ ∃ hy : y ∈ U, cU ⟨y, hy⟩ = a ∨ cU ⟨y, hy⟩ = b)
  have hR_split : R.card = Rne.card + Rab.card := by
    rw [← show R.filter (fun col ↦ ¬ (col ≠ a ∧ col ≠ b)) = Rab from
        Finset.filter_congr fun _ _ ↦ by tauto, Finset.card_filter_add_card_filter_not]
  have hNU_split : NU.card = Nne.card + Nab.card := by
    have hc : NU.filter (fun y ↦ ¬ ∃ hy : y ∈ U, cU ⟨y, hy⟩ ≠ a ∧ cU ⟨y, hy⟩ ≠ b) = Nab :=
      Finset.filter_congr fun y hy ↦ by
        have hyU := (Finset.mem_filter.mp hy).2
        refine ⟨fun h ↦ by by_contra h'; push Not at h'; exact h ⟨hyU, h' hyU⟩, ?_⟩
        rintro ⟨_, h1 | h2⟩ ⟨_, h3, h4⟩ <;> contradiction
    rw [← hc, Finset.card_filter_add_card_filter_not]
  have hRne_sub : Rne ⊆ Nne.image (fun y ↦ if hy : y ∈ U then cU ⟨y, hy⟩ else a) :=
    fun col hcol ↦ by
      simp only [Rne, R, Finset.mem_filter, Finset.mem_sdiff, mem_versatileReducedList_iff]
        at hcol
      rcases hcol with ⟨⟨hcl, hnot⟩, hne_a, hne_b⟩
      have ⟨y, hxy, hyc⟩ : ∃ y : U, G.Adj x y.1 ∧ cU y = col := by
        by_contra hn; push Not at hn
        exact hnot ⟨hcl, hn, fun hab ↦ (hab.elim hne_a hne_b).elim⟩
      exact Finset.mem_image.mpr ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G x y.1).mpr hxy, y.2⟩, y.2, hyc ▸ hne_a, hyc ▸ hne_b⟩,
        by simp [y.2, hyc]⟩
  have hRab : Rab.card ≤ Nab.card := by
    rcases Nat.lt_trichotomy Nab.card 1 with h0 | h1 | h2
    · have hNab_emp : Nab = ∅ := Finset.card_eq_zero.mp (by omega)
      have hno : ∀ y : U, G.Adj x y.1 → ¬ (cU y = a ∨ cU y = b) := fun y hxy hyab ↦
        Finset.notMem_empty y.1 <| hNab_emp ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨(mem_neighborFinset G x y.1).mpr hxy, y.2⟩, y.2, hyab⟩
      have hRab_emp : Rab = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun col hcol ↦ by
        simp only [Rab, R, Finset.mem_filter, Finset.mem_sdiff, mem_versatileReducedList_iff]
          at hcol
        exact hcol.1.2 ⟨hcol.1.1, fun y hxy hyc ↦ hno y hxy (hyc ▸ hcol.2),
          fun _ ↦ ⟨fun y hxy hyab ↦ (hno y hxy hyab).elim,
            fun y₁ _ h₁ hy₁ _ _ ↦ (hno y₁ h₁ hy₁).elim⟩⟩
      rw [hRab_emp, Finset.card_empty]; omega
    · obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp h1
      have hy₀_mem : y₀ ∈ Nab := hy₀ ▸ Finset.mem_singleton_self y₀
      simp only [Nab, NU, Finset.mem_filter, mem_neighborFinset] at hy₀_mem
      have hle := card_ab_sdiff_le_one_of_unique cU (Finset.filter_subset _ R)
        (fun _ h ↦ (Finset.mem_filter.mp h).2) hy₀_mem.2.2 fun _ _ y hxy hyab ↦ Subtype.ext <|
          Finset.mem_singleton.mp <| hy₀ ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨(mem_neighborFinset G x y.1).mpr hxy, y.2⟩, y.2, hyab⟩
      change Rab.card ≤ 1 at hle; omega
    · have hRab_sub : Rab ⊆ {a, b} := fun col hcol ↦ by
        rcases (Finset.mem_filter.mp hcol).2 with h | h <;> simp [h]
      exact ((Finset.card_le_card hRab_sub).trans Finset.card_le_two).trans (by omega)
  have hM_le := Finset.card_le_card hMN
  have hRne_le := (Finset.card_le_card (hRne_sub.trans himg)).trans Finset.card_image_le
  have hsdiff := Finset.card_sdiff_add_card_eq_card (versatileReducedList_subset L U cU a b x)
  dsimp only [R, NU, Rne, Rab, Nne, Nab] at hR_split hNU_split hRab hM_le hRne_le hsdiff; omega

private lemma card_sdiff_versatileReducedList_le {V α : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (L : V → Finset α) (U : Set V)
    [DecidablePred (· ∈ U)] (cU : (G.induce U).Coloring α) (a b : α) (x : V) :
    (L x).card - ((G.neighborFinset x).filter (· ∈ U)).card ≤
      (versatileReducedList L U cU a b x).card := by
  classical
  simpa using card_sdiff_versatileReducedList_split L U cU a b x
    Finset.Subset.rfl Finset.Subset.rfl

private lemma card_sdiff_versatileReducedList_le_sub_one_of_common_color {V α : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (L : V → Finset α) (U : Set V)
    [DecidablePred (· ∈ U)] (cU : (G.induce U).Coloring α) (a b : α) (x : V)
    {y z : U} (hyz : y ≠ z) (hxy : G.Adj x y.1) (hxz : G.Adj x z.1)
    (heq : cU y = cU z) (hya : cU y ≠ a) (hyb : cU y ≠ b) :
    (L x).card - (((G.neighborFinset x).filter (· ∈ U)).card - 1) ≤
      (versatileReducedList L U cU a b x).card := by
  classical
  let Nne := ((G.neighborFinset x).filter (· ∈ U)).filter
    (fun w ↦ ∃ hw : w ∈ U, cU ⟨w, hw⟩ ≠ a ∧ cU ⟨w, hw⟩ ≠ b)
  let f : V → α := fun w ↦ if hw : w ∈ U then cU ⟨w, hw⟩ else a
  have hy_mem : y.1 ∈ Nne := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨(mem_neighborFinset G x y.1).mpr hxy, y.2⟩, y.2, hya, hyb⟩
  have hz_mem : z.1 ∈ Nne.erase y.1 := Finset.mem_erase.mpr ⟨Subtype.val_injective.ne hyz.symm,
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(mem_neighborFinset G x z.1).mpr hxz, z.2⟩,
      z.2, heq ▸ hya, heq ▸ hyb⟩⟩
  have himg_sub : Nne.image f ⊆ (Nne.erase y.1).image f := fun col hc ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
    by_cases hwy : w = y.1
    · exact Finset.mem_image.mpr ⟨z.1, hz_mem, by simp [f, y.2, z.2, hwy, heq]⟩
    · exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwy, hw⟩, rfl⟩
  have h1 := card_sdiff_versatileReducedList_split L U cU a b x (Finset.erase_subset y.1 Nne)
    himg_sub
  have hpos : 1 ≤ Nne.card := Finset.card_pos.mpr ⟨y.1, hy_mem⟩
  rw [Finset.card_erase_of_mem hy_mem] at h1
  have h2 : Nne.card - (Nne.card - 1) = 1 := by omega
  rwa [h2] at h1

private lemma card_sdiff_versatileReducedList_le_one_of_two_neighbors {V α : Type*}
    {G : SimpleGraph V} {L : V → Finset α} {C U : Set V}
    (hCU : Cᶜ ⊆ U) (c₀ : (G.induce Cᶜ).Coloring α) (cU : (G.induce U).Coloring α)
    (hagree : ∀ u : (Cᶜ : Set V), cU ⟨u.1, hCU u.2⟩ = c₀ u) {a b : α} {v : V}
    {x z' : U} (hnb : ∀ u : U, G.Adj v u.1 → u.1 ∈ C → u.1 = x.1 ∨ u.1 = z'.1)
    (hxa : cU x ≠ a) (hxb : cU x ≠ b)
    (hx_not : cU x ∉ versatileReducedList L Cᶜ c₀ a b v) :
    (versatileReducedList L Cᶜ c₀ a b v).card - 1 ≤
      (versatileReducedList L U cU a b v).card := by
  classical
  let L'v := versatileReducedList L Cᶜ c₀ a b v
  let L''v := versatileReducedList L U cU a b v
  let D := L'v \ L''v
  have hu_notC : ∀ u : U, G.Adj v u.1 → (cU u = a ∨ cU u = b) →
      cU z' ≠ a ∧ cU z' ≠ b → u.1 ∉ C := fun u hvu hu_ab ⟨hz'a, hz'b⟩ huC ↦ by
    rcases hnb u hvu huC with hux | huz
    · exact (Subtype.ext hux ▸ hu_ab).elim hxa hxb
    · exact (Subtype.ext huz ▸ hu_ab).elim hz'a hz'b
  have hcol_mem : ∀ col ∈ D,
      col = cU z' ∨ ((col = a ∨ col = b) ∧ (cU z' = a ∨ cU z' = b)) := fun col hcol ↦ by
    rcases Finset.mem_sdiff.mp hcol with ⟨h1, h2⟩
    obtain ⟨hL, hc₀_ne, hc₀_ab⟩ := mem_versatileReducedList_iff.mp h1
    by_contra hnot; push Not at hnot; apply h2; rw [mem_versatileReducedList_iff]
    refine ⟨hL, fun u hvu heq ↦ ?_, fun hcol_ab ↦ ?_⟩
    · by_cases huC : u.1 ∈ C
      · rcases hnb u hvu huC with hux | huz
        · exact hx_not (((Subtype.ext hux : u = x) ▸ heq) ▸ h1)
        · exact hnot.1 ((Subtype.ext huz : u = z') ▸ heq).symm
      · exact hc₀_ne ⟨u.1, huC⟩ hvu (by rw [← hagree ⟨u.1, huC⟩]; exact heq)
    · have hz'_nab := hnot.2 hcol_ab
      refine ⟨fun u hvu hu_ab ↦ ?_, fun u₁ u₂ hvu₁ hu₁ hvu₂ hu₂ ↦ ?_⟩
      · have huC := hu_notC u hvu hu_ab hz'_nab
        exact (hc₀_ab hcol_ab).1 ⟨u.1, huC⟩ hvu ((hagree ⟨u.1, huC⟩).symm ▸ hu_ab)
      · have h1C := hu_notC u₁ hvu₁ hu₁ hz'_nab
        have h2C := hu_notC u₂ hvu₂ hu₂ hz'_nab
        have h1' : c₀ ⟨u₁.1, h1C⟩ = a ∨ c₀ ⟨u₁.1, h1C⟩ = b := (hagree ⟨u₁.1, h1C⟩).symm ▸ hu₁
        have h2' : c₀ ⟨u₂.1, h2C⟩ = a ∨ c₀ ⟨u₂.1, h2C⟩ = b := (hagree ⟨u₂.1, h2C⟩).symm ▸ hu₂
        exact Subtype.ext (Subtype.mk.inj
          ((hc₀_ab hcol_ab).2 ⟨u₁.1, h1C⟩ ⟨u₂.1, h2C⟩ hvu₁ h1' hvu₂ h2'))
  have hD_le : D.card ≤ 1 := by
    by_cases hz'_ab : cU z' = a ∨ cU z' = b
    · refine card_ab_sdiff_le_one_of_unique cU (fun _ h ↦ Finset.mem_sdiff.mpr
        ⟨versatileReducedList_subset L Cᶜ c₀ a b v (Finset.mem_sdiff.mp h).1,
          (Finset.mem_sdiff.mp h).2⟩)
        (fun col hc ↦ (hcol_mem col hc).elim (fun h ↦ h ▸ hz'_ab) (·.1)) hz'_ab
        fun haD hbD u hvu hu_ab ↦ by_cases (fun huC : u.1 ∈ C ↦ Subtype.ext <|
          (hnb u hvu huC).resolve_left fun hux ↦ (Subtype.ext hux ▸ hu_ab).elim hxa hxb)
          fun huC ↦ by
            exfalso; rcases (hagree ⟨u.1, huC⟩).symm ▸ hu_ab with ha | hb
            · exact (mem_versatileReducedList_iff.mp (Finset.mem_sdiff.mp haD).1).2.1
                ⟨u.1, huC⟩ hvu ha
            · exact (mem_versatileReducedList_iff.mp (Finset.mem_sdiff.mp hbD).1).2.1
                ⟨u.1, huC⟩ hvu hb
    · refine Finset.card_le_one.mpr fun c₁ h₁ c₂ h₂ ↦ ?_
      have h_eq : ∀ col ∈ D, col = cU z' := fun col hc ↦
        (hcol_mem col hc).elim id fun h ↦ absurd h.2 hz'_ab
      exact (h_eq c₁ h₁).trans (h_eq c₂ h₂).symm
  have h1 : (L'v ∩ L''v).card ≤ L''v.card := Finset.card_le_card Finset.inter_subset_right
  have h2 := Finset.card_sdiff_add_card_inter L'v L''v
  change L'v.card - 1 ≤ L''v.card; change (L'v \ L''v).card ≤ 1 at hD_le; omega

private lemma reachable_induce_compl_of_unique_adj {W : Type*} {H : SimpleGraph W}
    {x₀ : W} (huniq : ∀ u v : W, H.Adj x₀ u → H.Adj x₀ v → u = v) {u₁ u₂ : W}
    (hu₁ : u₁ ≠ x₀) (hu₂ : u₂ ≠ x₀) (hreach : H.Reachable u₁ u₂) :
    (H.induce {z : W | z ≠ x₀}).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ := by
  classical
  obtain ⟨p⟩ := hreach; let q := p.bypass
  have hx₀ : x₀ ∉ q.support := fun hmem ↦ by
    obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hmem
    have hi_le : i ≤ q.length := by have := q.length_support; omega
    have hget : q.getVert i = x₀ := (Walk.support_getElem_eq_getVert q hi_lt) ▸ hi_eq
    have hi_pos : 0 < i := by
      by_contra h0; rw [show i = 0 by omega, Walk.getVert_zero] at hget; exact hu₁ hget
    have hi_lt_len : i < q.length := by
      by_contra hlen; rw [show i = q.length by omega, Walk.getVert_length] at hget; exact hu₂ hget
    have hadj1 : H.Adj x₀ (q.getVert (i - 1)) := by
      have h := q.adj_getVert_succ (by omega : i - 1 < q.length)
      rw [show i - 1 + 1 = i by omega, hget] at h; exact h.symm
    have hadj2 : H.Adj x₀ (q.getVert (i + 1)) := hget ▸ q.adj_getVert_succ hi_lt_len
    have hidx := congrArg Fin.val ((Walk.isPath_iff_injective_get_support q).mp p.bypass_isPath
      (a₁ := ⟨i - 1, by rw [Walk.length_support]; omega⟩)
      (a₂ := ⟨i + 1, by rw [Walk.length_support]; omega⟩)
      (by simpa [Walk.support_getElem_eq_getVert] using huniq _ _ hadj1 hadj2))
    dsimp at hidx; omega
  exact ⟨q.induce {z : W | z ≠ x₀} fun z hz ↦ ne_of_mem_of_not_mem hz hx₀⟩

private def ExtendsVersatile {V α : Type*} {G : SimpleGraph V} {S : Set V}
    (L : V → Finset α) (c' : (G.induce Sᶜ).Coloring α) (a b : α) (w : (Sᶜ : Set V))
    (U : Set V) (hSU : Sᶜ ⊆ U) (cU : (G.induce U).Coloring α) : Prop :=
  cU.RespectsList (L ∘ Subtype.val) ∧ (∀ u : (Sᶜ : Set V), cU ⟨u.1, hSU u.2⟩ = c' u) ∧
  (G.induce U).IsVersatileAt (L ∘ Subtype.val) cU a b ⟨w.1, hSU w.2⟩ ∧
  (∀ (z : U) (u₁ u₂ : (Sᶜ : Set V)),
    ⟨u₁.1, hSU u₁.2⟩ ∈ cU.kempeComponent a b z →
    ⟨u₂.1, hSU u₂.2⟩ ∈ cU.kempeComponent a b z →
    c'.kempeComponent a b u₁ = c'.kempeComponent a b u₂)

private abbrev ExtendsResult {V α : Type*} (G : SimpleGraph V) (S : Set V)
    (L : V → Finset α) (c' : (G.induce Sᶜ).Coloring α) (a b : α)
    (w : (Sᶜ : Set V)) : Prop :=
  ∃ c : G.Coloring α,
    c.RespectsList L ∧ c.induce Sᶜ = c' ∧ G.IsVersatileAt L c a b w.1 ∧
    (∀ (z : V) (u₁ u₂ : (Sᶜ : Set V)),
      u₁.1 ∈ c.kempeComponent a b z → u₂.1 ∈ c.kempeComponent a b z →
      c'.kempeComponent a b u₁ = c'.kempeComponent a b u₂) ∧
    (c.kempeSwap a b w.1).induce Sᶜ = c'.kempeSwap a b w

private lemma extendsVersatile_of_eq {V α : Type*} {G : SimpleGraph V} {S : Set V}
    {L : V → Finset α} {c' : (G.induce Sᶜ).Coloring α} {a b : α} {w : (Sᶜ : Set V)}
    {U₁ U₂ : Set V} (hU : U₁ = U₂) (hSU₁ : Sᶜ ⊆ U₁)
    (cU : (G.induce U₁).Coloring α) (hcU : ExtendsVersatile L c' a b w U₁ hSU₁ cU) :
    ∃ cU₂ : (G.induce U₂).Coloring α, (∀ u : U₁, cU₂ ⟨u.1, hU ▸ u.2⟩ = cU u) ∧
      ExtendsVersatile L c' a b w U₂ (hU ▸ hSU₁) cU₂ := by
  subst hU; exact ⟨cU, fun _ ↦ rfl, hcU⟩

private lemma extendsVersatile_self {V α : Type*} {G : SimpleGraph V} {S : Set V}
    {L : V → Finset α} {c' : (G.induce Sᶜ).Coloring α}
    (hc' : c'.RespectsList (L ∘ Subtype.val)) {a b : α} {w : (Sᶜ : Set V)}
    (hw : (G.induce Sᶜ).IsVersatileAt (L ∘ Subtype.val) c' a b w) :
    ExtendsVersatile L c' a b w Sᶜ Set.Subset.rfl c' :=
  ⟨hc', fun _ ↦ rfl, hw, fun _ _ _ h₁ h₂ ↦
    (Coloring.kempeComponent_eq_of_mem h₁).trans (Coloring.kempeComponent_eq_of_mem h₂).symm⟩

private lemma extendsVersatile_insert {V α : Type*} {G : SimpleGraph V} {S : Set V}
    {L : V → Finset α} {c' : (G.induce Sᶜ).Coloring α} {a b : α} {w : (Sᶜ : Set V)}
    {U : Set V} (hSU : Sᶜ ⊆ U) (cU : (G.induce U).Coloring α)
    (hcU : ExtendsVersatile L c' a b w U hSU cU) {x : V} (hxU : x ∉ U) {col : α}
    (hcol : col ∈ versatileReducedList L U cU a b x) :
    ∃ cUx : (G.induce (insert x U)).Coloring α,
      (∀ u : U, cUx ⟨u.1, Set.mem_insert_of_mem x u.2⟩ = cU u) ∧
      cUx ⟨x, Set.mem_insert x U⟩ = col ∧
      ExtendsVersatile L c' a b w (insert x U) (hSU.trans (Set.subset_insert x U)) cUx := by
  classical
  obtain ⟨hcU_list, hcU_eq, hwU, hcompU⟩ := hcU
  obtain ⟨hcolL, hcol_ne, hcol_ab⟩ := mem_versatileReducedList_iff.mp hcol
  let U' : Set V := insert x U
  let cUx : (G.induce U').Coloring α := Coloring.mk
    (fun v ↦ if hv : v.1 = x then col
      else cU ⟨v.1, (Set.mem_insert_iff.mp v.2).resolve_left hv⟩)
    fun {u v} huv heq ↦ by
      by_cases hu : u.1 = x <;> by_cases hv : v.1 = x <;> simp only [hu, hv, ↓reduceDIte] at heq
      · exact absurd (Subtype.ext (hu.trans hv.symm)) huv.ne
      · exact hcol_ne ⟨v.1, (Set.mem_insert_iff.mp v.2).resolve_left hv⟩
          (show G.Adj x v.1 from hu ▸ huv) heq.symm
      · exact hcol_ne ⟨u.1, (Set.mem_insert_iff.mp u.2).resolve_left hu⟩
          (show G.Adj x u.1 from hv ▸ (show G.Adj v.1 u.1 from huv.symm)) heq
      · exact cU.valid (show (G.induce U).Adj ⟨u.1, _⟩ ⟨v.1, _⟩ from huv) heq
  have hagree : ∀ u : U, cUx ⟨u.1, Set.mem_insert_of_mem x u.2⟩ = cU u := fun u ↦ by
    change (if hv : u.1 = x then col else _) = cU u
    simp [show u.1 ≠ x from fun h ↦ hxU (h ▸ u.2)]
  have hcx : cUx ⟨x, Set.mem_insert x U⟩ = col := by
    change (if hv : x = x then col else _) = col; simp
  have hback : ∀ u₁ u₂ : U, ⟨u₁.1, Set.mem_insert_of_mem x u₁.2⟩ ∈
      cUx.kempeComponent a b ⟨u₂.1, Set.mem_insert_of_mem x u₂.2⟩ →
      u₁ ∈ cU.kempeComponent a b u₂ := fun u₁ u₂ hmem ↦ by
    obtain ⟨hu₂_ab, hu₁_ab, hreach⟩ := Coloring.mem_kempeComponent_iff.mp hmem
    let B' := {z : U' | cUx z = a ∨ cUx z = b}
    let ψ : ((G.induce U').induce B' |>.induce {z : B' | z.1.1 ≠ x}) →g
        (G.induce U).induce {z : U | cU z = a ∨ cU z = b} :=
      { toFun := fun z ↦
          have hzU := (Set.mem_insert_iff.mp z.1.1.2).resolve_left z.2
          ⟨⟨z.1.1.1, hzU⟩,
            by change cU _ = a ∨ cU _ = b; rw [← hagree ⟨z.1.1.1, hzU⟩]; exact z.1.2⟩
        map_rel' := id }
    let u₂' : {z : B' | z.1.1 ≠ x} :=
      ⟨⟨⟨u₂.1, Set.mem_insert_of_mem x u₂.2⟩, hu₂_ab⟩, fun h ↦ hxU (h ▸ u₂.2)⟩
    let u₁' : {z : B' | z.1.1 ≠ x} :=
      ⟨⟨⟨u₁.1, Set.mem_insert_of_mem x u₁.2⟩, hu₁_ab⟩, fun h ↦ hxU (h ▸ u₁.2)⟩
    have hreach' : ((G.induce U').induce B' |>.induce {z : B' | z.1.1 ≠ x}).Reachable u₂' u₁' := by
      by_cases hcab : col = a ∨ col = b
      · let x₀ : B' := ⟨⟨x, Set.mem_insert x U⟩, by
          change cUx ⟨x, Set.mem_insert x U⟩ = a ∨ cUx ⟨x, Set.mem_insert x U⟩ = b
          rw [hcx]; exact hcab⟩
        have huniq : ∀ p q : B', ((G.induce U').induce B').Adj x₀ p →
            ((G.induce U').induce B').Adj x₀ q → p = q := fun p q hxp hxq ↦ by
          have hpU := (Set.mem_insert_iff.mp p.1.2).resolve_left fun h ↦
            hxp.ne (Subtype.ext (Subtype.ext h.symm))
          have hqU := (Set.mem_insert_iff.mp q.1.2).resolve_left fun h ↦
            hxq.ne (Subtype.ext (Subtype.ext h.symm))
          exact Subtype.ext (Subtype.ext (Subtype.mk.inj ((hcol_ab hcab).2 ⟨p.1.1, hpU⟩
            ⟨q.1.1, hqU⟩ hxp ((hagree ⟨p.1.1, hpU⟩).symm ▸ p.2) hxq
            ((hagree ⟨q.1.1, hqU⟩).symm ▸ q.2))))
        obtain ⟨p0⟩ := reachable_induce_compl_of_unique_adj huniq
          (u₁ := ⟨⟨u₂.1, Set.mem_insert_of_mem x u₂.2⟩, hu₂_ab⟩)
          (u₂ := ⟨⟨u₁.1, Set.mem_insert_of_mem x u₁.2⟩, hu₁_ab⟩)
          (fun h ↦ hxU ((show u₂.1 = x from congrArg (fun z : B' ↦ z.1.1) h) ▸ u₂.2))
          (fun h ↦ hxU ((show u₁.1 = x from congrArg (fun z : B' ↦ z.1.1) h) ▸ u₁.2)) hreach
        let ι : ((G.induce U').induce B' |>.induce {z : B' | z ≠ x₀}) →g
            ((G.induce U').induce B' |>.induce {z : B' | z.1.1 ≠ x}) :=
          { toFun := fun z ↦ ⟨z.1, fun h ↦ z.2 (Subtype.ext (Subtype.ext h))⟩, map_rel' := id }
        exact ⟨p0.map ι⟩
      · obtain ⟨p⟩ := hreach
        exact ⟨p.induce {z : B' | z.1.1 ≠ x} fun z _ hzx ↦ hcab (by
          have hz : cUx z.1 = a ∨ cUx z.1 = b := z.2
          rwa [show z.1 = ⟨x, Set.mem_insert x U⟩ from Subtype.ext hzx, hcx] at hz)⟩
    obtain ⟨p'⟩ := hreach'
    have hu₂c : cU u₂ = a ∨ cU u₂ = b := by rw [← hagree u₂]; exact hu₂_ab
    have hu₁c : cU u₁ = a ∨ cU u₁ = b := by rw [← hagree u₁]; exact hu₁_ab
    exact Coloring.mem_kempeComponent_iff.mpr ⟨hu₂c, hu₁c, ⟨p'.map ψ⟩⟩
  have hlist : cUx.RespectsList (L ∘ Subtype.val) := fun v ↦ by
    by_cases hv : v.1 = x
    · rw [show v = ⟨x, Set.mem_insert x U⟩ from Subtype.ext hv, hcx]; exact hcolL
    · have hvU := (Set.mem_insert_iff.mp v.2).resolve_left hv
      rw [show v = ⟨v.1, Set.mem_insert_of_mem x hvU⟩ from Subtype.ext rfl,
        hagree ⟨v.1, hvU⟩]; exact hcU_list ⟨v.1, hvU⟩
  refine ⟨cUx, hagree, hcx, hlist, fun u ↦ (hagree ⟨u.1, hSU u.2⟩).trans (hcU_eq u), ?_, ?_⟩
  · refine ⟨(hagree ⟨w.1, hSU w.2⟩).symm ▸ hwU.1, fun v ↦ ?_⟩
    by_cases hvc : v ∈ cUx.kempeComponent a b ⟨w.1, Set.mem_insert_of_mem x (hSU w.2)⟩
    · by_cases hvU : v.1 ∈ U
      · have hv_eq : v = ⟨v.1, Set.mem_insert_of_mem x hvU⟩ := Subtype.ext rfl
        have hvcU := hback ⟨v.1, hvU⟩ ⟨w.1, hSU w.2⟩ (hv_eq ▸ hvc)
        have hsw := hwU.2 ⟨v.1, hvU⟩
        rcases cU.kempeComponent_subset_bicolor a b ⟨w.1, hSU w.2⟩ hvcU with hca | hcb
        · rw [cUx.kempeSwap_apply_of_mem_left hvc (hv_eq ▸ (hagree ⟨v.1, hvU⟩).trans hca)]
          simpa [cU.kempeSwap_apply_of_mem_left hvcU hca] using hsw
        · rw [cUx.kempeSwap_apply_of_mem_right hvc (hv_eq ▸ (hagree ⟨v.1, hvU⟩).trans hcb)]
          simpa [cU.kempeSwap_apply_of_mem_right hvcU hcb] using hsw
      · have hv_eq : v = ⟨x, Set.mem_insert x U⟩ :=
          Subtype.ext ((Set.mem_insert_iff.mp v.2).resolve_right hvU)
        subst hv_eq; obtain ⟨hw_ab, hvx_ab, ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hvc
        have hne_xw : (⟨⟨x, Set.mem_insert x U⟩, hvx_ab⟩ : {z : U' // cUx z = a ∨ cUx z = b}) ≠
            ⟨⟨w.1, Set.mem_insert_of_mem x (hSU w.2)⟩, hw_ab⟩ := fun h ↦ by
          have h' : x = w.1 := congrArg (fun z : {z : U' // cUx z = a ∨ cUx z = b} ↦ z.1.1) h
          exact hxU (h' ▸ hSU w.2)
        have hadj := p.reverse.adj_snd (Walk.not_nil_of_ne hne_xw)
        have hsndU := (Set.mem_insert_iff.mp p.reverse.snd.1.2).resolve_left fun h ↦
          hadj.ne (Subtype.ext (Subtype.ext h.symm))
        have ⟨haL, hbL⟩ := (hcol_ab (hcx ▸ hvx_ab)).1 ⟨p.reverse.snd.1.1, hsndU⟩ hadj
          ((hagree ⟨p.reverse.snd.1.1, hsndU⟩).symm ▸ p.reverse.snd.2)
        rcases hvx_ab with hca | hcb
        · rw [cUx.kempeSwap_apply_of_mem_left hvc hca]; exact hbL
        · rw [cUx.kempeSwap_apply_of_mem_right hvc hcb]; exact haL
    · rw [cUx.kempeSwap_apply_of_notMem hvc]; exact hlist v
  · intro z u₁ u₂ hu₁ hu₂
    have hu₁_ab : cU ⟨u₁.1, hSU u₁.2⟩ = a ∨ cU ⟨u₁.1, hSU u₁.2⟩ = b :=
      (hagree ⟨u₁.1, hSU u₁.2⟩) ▸ cUx.kempeComponent_subset_bicolor a b z hu₁
    exact hcompU ⟨u₁.1, hSU u₁.2⟩ u₁ u₂ (Coloring.mem_kempeComponent_self_iff.mpr hu₁_ab)
      (hback ⟨u₂.1, hSU u₂.2⟩ ⟨u₁.1, hSU u₁.2⟩ (Coloring.kempeComponent_eq_of_mem hu₁ ▸ hu₂))

private lemma extendsVersatile_indep {V α : Type*} {G : SimpleGraph V} {S : Set V}
    {L : V → Finset α} {c' : (G.induce Sᶜ).Coloring α} {a b : α} {w : (Sᶜ : Set V)}
    {U : Set V} (hSU : Sᶜ ⊆ U) (cU : (G.induce U).Coloring α)
    (hcU : ExtendsVersatile L c' a b w U hSU cU) (I : Finset V) (hIU : Disjoint (I : Set V) U)
    (hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) (col : V → α)
    (hcol : ∀ x ∈ I, col x ∈ versatileReducedList L U cU a b x) :
    ∃ cUI : (G.induce (U ∪ (I : Set V))).Coloring α,
      (∀ u : U, cUI ⟨u.1, Set.mem_union_left _ u.2⟩ = cU u) ∧
      (∀ x (hx : x ∈ I), cUI ⟨x, Set.mem_union_right _ hx⟩ = col x) ∧
      ExtendsVersatile L c' a b w (U ∪ (I : Set V)) (hSU.trans Set.subset_union_left) cUI := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨cUI, hagree, hcUI⟩ := extendsVersatile_of_eq
      (by simp : U = U ∪ ((∅ : Finset V) : Set V)) hSU cU hcU
    exact ⟨cUI, hagree, fun _ h ↦ (Finset.notMem_empty _ h).elim, hcUI⟩
  | @insert x I' hxI' ih =>
    obtain ⟨cUI', hagree', hcol_eq', hcUI'⟩ := ih
      (Set.disjoint_of_subset_left (Finset.coe_subset.mpr (Finset.subset_insert x I')) hIU)
      (fun u hu v hv ↦ hI_indep u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv))
      (fun u hu ↦ hcol u (Finset.mem_insert_of_mem hu))
    have hxU : x ∉ U := fun hx ↦
      Set.disjoint_left.mp hIU (Finset.mem_coe.mpr (Finset.mem_insert_self x I')) hx
    have hcolx : col x ∈ versatileReducedList L (U ∪ (I' : Set V)) cUI' a b x := by
      have hx0 := mem_versatileReducedList_iff.mp (hcol x (Finset.mem_insert_self x I'))
      have hnoI' : ∀ y : ↥(U ∪ (I' : Set V)), G.Adj x y.1 → y.1 ∈ U := fun y hxy ↦
        y.2.resolve_right fun hyI' ↦ hI_indep x (Finset.mem_insert_self x I') y.1
          (Finset.mem_insert_of_mem hyI') hxy
      refine mem_versatileReducedList_iff.mpr ⟨hx0.1, fun y hxy ↦ ?_, fun hcx_ab ↦
          ⟨fun y hxy hy_ab ↦ ?_, fun y₁ y₂ hxy₁ hy₁ hxy₂ hy₂ ↦ ?_⟩⟩
      · have hyU := hnoI' y hxy; exact (hagree' ⟨y.1, hyU⟩).symm ▸ hx0.2.1 ⟨y.1, hyU⟩ hxy
      · have hyU := hnoI' y hxy
        exact (hx0.2.2 hcx_ab).1 ⟨y.1, hyU⟩ hxy ((hagree' ⟨y.1, hyU⟩) ▸ hy_ab)
      · have hy₁U := hnoI' y₁ hxy₁; have hy₂U := hnoI' y₂ hxy₂
        have h1' := (hagree' ⟨y₁.1, hy₁U⟩) ▸ hy₁; have h2' := (hagree' ⟨y₂.1, hy₂U⟩) ▸ hy₂
        exact Subtype.ext (Subtype.mk.inj
          ((hx0.2.2 hcx_ab).2 ⟨y₁.1, hy₁U⟩ ⟨y₂.1, hy₂U⟩ hxy₁ h1' hxy₂ h2'))
    obtain ⟨cUx, hagree_x, hcx, hcUx⟩ := extendsVersatile_insert
      (hSU.trans Set.subset_union_left) cUI' hcUI' (fun h ↦ h.elim hxU (by simpa using hxI'))
      hcolx
    obtain ⟨cUI, hagree_eq, hcUI⟩ := extendsVersatile_of_eq
      (by ext v; simp [Set.mem_insert_iff] :
        insert x (U ∪ (I' : Set V)) = U ∪ ((insert x I' : Finset V) : Set V))
      (hSU.trans Set.subset_union_left |>.trans (Set.subset_insert x _)) cUx hcUx
    refine ⟨cUI, fun u ↦ (hagree_eq _).trans ((hagree_x _).trans (hagree' u)), fun v hv ↦ ?_,
      hcUI⟩
    rcases Finset.mem_insert.mp hv with rfl | hvI'
    · exact (hagree_eq ⟨v, Set.mem_insert v _⟩).trans hcx
    · exact (hagree_eq _).trans ((hagree_x _).trans (hcol_eq' v hvI'))

private lemma kempeSwap_induce_eq_of_kempeComponent_eq {V α : Type*} {G : SimpleGraph V}
    {S : Set V} {c : G.Coloring α} {c' : (G.induce Sᶜ).Coloring α} (hc_eq : c.induce Sᶜ = c')
    {a b : α} {w : (Sᶜ : Set V)} (hw_ab : c' w = a ∨ c' w = b)
    (hcomp : ∀ (z : V) (u₁ u₂ : (Sᶜ : Set V)),
      u₁.1 ∈ c.kempeComponent a b z → u₂.1 ∈ c.kempeComponent a b z →
      c'.kempeComponent a b u₁ = c'.kempeComponent a b u₂) :
    (c.kempeSwap a b w.1).induce Sᶜ = c'.kempeSwap a b w := by
  classical
  have hiff : ∀ u : (Sᶜ : Set V),
      u.1 ∈ c.kempeComponent a b w.1 ↔ u ∈ c'.kempeComponent a b w := fun u ↦
    ⟨fun hu ↦ by
      have hw_self : w.1 ∈ c.kempeComponent a b w.1 :=
        Coloring.mem_kempeComponent_self_iff.mpr (by simpa [← hc_eq] using hw_ab)
      have hu_ab : c' u = a ∨ c' u = b := by
        simpa [← hc_eq] using c.kempeComponent_subset_bicolor a b w.1 hu
      rw [← hcomp w.1 u w hu hw_self]; exact Coloring.mem_kempeComponent_self_iff.mpr hu_ab,
    fun hu ↦ by
      obtain ⟨hw', hu', ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hu
      let φ : (G.induce Sᶜ).induce {x | c' x = a ∨ c' x = b} →g
          G.induce {x | c x = a ∨ c x = b} :=
        { toFun := fun x ↦ ⟨x.1.1, by simpa [← hc_eq] using x.2⟩, map_rel' := id }
      exact Coloring.mem_kempeComponent_iff.mpr
        ⟨by simpa [← hc_eq] using hw', by simpa [← hc_eq] using hu', ⟨p.map φ⟩⟩⟩
  ext u; rw [Coloring.induce_apply]
  by_cases hu : u ∈ c'.kempeComponent a b w
  · rw [c.kempeSwap_apply_of_mem_swap ((hiff u).mpr hu), c'.kempeSwap_apply_of_mem_swap hu,
      show c u.1 = c' u by rw [← hc_eq]; rfl]
  · rw [c.kempeSwap_apply_of_notMem (fun h ↦ hu ((hiff u).mp h)),
      c'.kempeSwap_apply_of_notMem hu, ← hc_eq]; rfl

private lemma extendsVersatile_univ {V α : Type*} {G : SimpleGraph V} {S : Set V}
    {L : V → Finset α} {c' : (G.induce Sᶜ).Coloring α} {a b : α} {w : (Sᶜ : Set V)}
    (cU : (G.induce Set.univ).Coloring α)
    (hcU : ExtendsVersatile L c' a b w Set.univ (Set.subset_univ _) cU) :
    ExtendsResult G S L c' a b w := by
  obtain ⟨hlist, heq, hwU, hcompU⟩ := hcU
  let e : G.induce Set.univ ≃g G := G.induceUnivIso
  let c : G.Coloring α := G.recolorOfEmbedding (Function.Embedding.refl α) (cU.comap e.symm.toHom)
  have hcomp_map : ∀ z v : V, v ∈ c.kempeComponent a b z ↔
      ⟨v, Set.mem_univ v⟩ ∈ cU.kempeComponent a b ⟨z, Set.mem_univ z⟩ := fun z v ↦ by
    have h : c.kempeComponent a b z = e '' cU.kempeComponent a b ⟨z, Set.mem_univ z⟩ := by
      simpa [c, e] using Coloring.kempeComponent_map_iso e (Function.Embedding.refl α) cU a b
        ⟨z, Set.mem_univ z⟩
    rw [h, Set.mem_image]
    exact ⟨fun ⟨u, hu, huv⟩ ↦ (Subtype.ext huv : u = ⟨v, Set.mem_univ v⟩) ▸ hu,
      fun hv ↦ ⟨⟨v, Set.mem_univ v⟩, hv, rfl⟩⟩
  have hc_induce : c.induce Sᶜ = c' := by ext u; exact heq u
  have hcomp : ∀ (z : V) (u₁ u₂ : (Sᶜ : Set V)),
      u₁.1 ∈ c.kempeComponent a b z → u₂.1 ∈ c.kempeComponent a b z →
      c'.kempeComponent a b u₁ = c'.kempeComponent a b u₂ :=
    fun z u₁ u₂ h₁ h₂ ↦ hcompU ⟨z, Set.mem_univ z⟩ u₁ u₂
      ((hcomp_map z u₁.1).mp h₁) ((hcomp_map z u₂.1).mp h₂)
  have hvers : G.IsVersatileAt L c a b w.1 := ⟨hwU.1, fun v ↦ by
    have hsw := Coloring.kempeSwap_congr e (Function.Embedding.refl α) cU a b
      ⟨w.1, Set.mem_univ w.1⟩
    have hsw' : c.kempeSwap a b w.1 =
        (cU.kempeSwap a b ⟨w.1, Set.mem_univ w.1⟩).comap e.symm.toHom := by
      ext z; simpa [c, e] using (DFunLike.congr_fun hsw z).symm
    rw [hsw']; exact hwU.2 ⟨v, Set.mem_univ v⟩⟩
  exact ⟨c, fun v ↦ hlist ⟨v, Set.mem_univ v⟩, hc_induce, hvers, hcomp,
    kempeSwap_induce_eq_of_kempeComponent_eq hc_induce ((heq w) ▸ hwU.1) hcomp⟩

private lemma extendsVersatile_insert_compl_univ {V α : Type*} {G : SimpleGraph V} {S : Set V}
    {L : V → Finset α} {c' : (G.induce Sᶜ).Coloring α} {a b : α} {w : (Sᶜ : Set V)}
    {x : V} (hSx : Sᶜ ⊆ ({x}ᶜ : Set V)) (cU : (G.induce ({x}ᶜ : Set V)).Coloring α)
    (hcU : ExtendsVersatile L c' a b w ({x}ᶜ : Set V) hSx cU)
    (hne : (versatileReducedList L ({x}ᶜ : Set V) cU a b x).Nonempty) :
    ExtendsResult G S L c' a b w := by
  obtain ⟨col, hcol⟩ := hne
  obtain ⟨cU', _, _, hcU'⟩ := extendsVersatile_insert hSx cU hcU (fun h ↦ h rfl) hcol
  obtain ⟨c_univ, _, hc_univ⟩ := extendsVersatile_of_eq
    (by ext t; simp [em] : insert x ({x}ᶜ : Set V) = Set.univ)
    (hSx.trans (Set.subset_insert _ _)) cU' hcU'
  exact extendsVersatile_univ c_univ hc_univ

end ReducedListAndExtension

/-! ### 2. Greedy Distance-Peeling Extension -/

section GreedyExtension

private lemma extendsVersatile_greedy_to_target {V α : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} {L : V → Finset α}
    {c' : (G.induce Sᶜ).Coloring α} {a b : α} {w : (Sᶜ : Set V)} {U₀ : Set V}
    (hSU₀ : Sᶜ ⊆ U₀) (c₀ : (G.induce U₀).Coloring α)
    (hc₀ : ExtendsVersatile L c' a b w U₀ hSU₀ c₀)
    (hconn : (G.induce U₀ᶜ).Connected) {T : Set V} (hTU₀ : T ⊆ U₀ᶜ) (hTne : T.Nonempty)
    (hdeg : ∀ v ∈ U₀ᶜ \ T, G.degree v ≤ (L v).card) :
    ∃ cT : (G.induce Tᶜ).Coloring α,
      (∀ u : U₀, cT ⟨u.1, Set.subset_compl_comm.mp hTU₀ u.2⟩ = c₀ u) ∧
      ExtendsVersatile L c' a b w Tᶜ (hSU₀.trans (Set.subset_compl_comm.mp hTU₀)) cT := by
  classical
  let Tfin : Finset (U₀ᶜ : Set V) := Finset.univ.filter (fun t ↦ t.1 ∈ T)
  have hTfin_ne : Tfin.Nonempty := let ⟨t₀, ht₀⟩ := hTne
    ⟨⟨t₀, hTU₀ ht₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
  let d (z : (U₀ᶜ : Set V)) : ℕ :=
    (Tfin.image (fun t ↦ (G.induce U₀ᶜ).dist t z)).min' (Finset.image_nonempty.mpr hTfin_ne)
  have hd_zero : ∀ z : (U₀ᶜ : Set V), z.1 ∈ T → d z = 0 := fun z hz ↦ by
    have hle : d z ≤ (G.induce U₀ᶜ).dist z z := Finset.min'_le _ _
      (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩)
    rw [dist_self] at hle; omega
  have hd_ex : ∀ z : (U₀ᶜ : Set V), ∃ t ∈ Tfin, (G.induce U₀ᶜ).dist t z = d z := fun z ↦
    Finset.mem_image.mp (Finset.min'_mem _ (Finset.image_nonempty.mpr hTfin_ne))
  have hd_le : ∀ t ∈ Tfin, ∀ z : (U₀ᶜ : Set V), d z ≤ (G.induce U₀ᶜ).dist t z :=
    fun t ht z ↦ Finset.min'_le _ _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
  have hstep : ∀ (n : ℕ) (U : Set V) (R : Finset V), (∀ v, v ∈ R ↔ v ∉ T ∧ v ∉ U) →
      ∀ (hU₀U : U₀ ⊆ U), U ⊆ Tᶜ → ∀ cU : (G.induce U).Coloring α,
      (∀ u : U₀, cU ⟨u.1, hU₀U u.2⟩ = c₀ u) →
      ExtendsVersatile L c' a b w U (hSU₀.trans hU₀U) cU →
      (∀ (x y : (U₀ᶜ : Set V)), x.1 ∈ U → y.1 ∉ U → d y ≤ d x) → R.card = n →
      ∃ cT : (G.induce Tᶜ).Coloring α,
        (∀ u : U₀, cT ⟨u.1, Set.subset_compl_comm.mp hTU₀ u.2⟩ = c₀ u) ∧
        ExtendsVersatile L c' a b w Tᶜ (hSU₀.trans (Set.subset_compl_comm.mp hTU₀)) cT := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro U R hR hU₀U hUT cU hU₀_eq hcU hd_inv hn
      by_cases hdone : R = ∅
      · have hEq : U = Tᶜ := Set.Subset.antisymm hUT fun v hv ↦ by
          by_contra hvU; exact Finset.notMem_empty v (hdone ▸ (hR v).mpr ⟨hv, hvU⟩)
        obtain ⟨cT, hagree, hcT⟩ := extendsVersatile_of_eq hEq (hSU₀.trans hU₀U) cU hcU
        exact ⟨cT, fun u ↦ (hagree ⟨u.1, hU₀U u.2⟩).trans (hU₀_eq u), hcT⟩
      · obtain ⟨x, hx_mem, hxmax⟩ := Finset.exists_max_image R
          (fun v ↦ if hv : v ∈ U₀ᶜ then d ⟨v, hv⟩ else 0)
          (Finset.nonempty_iff_ne_empty.mpr hdone)
        obtain ⟨hxT, hxU⟩ := (hR x).mp hx_mem
        have hxU₀ : x ∈ U₀ᶜ := fun h ↦ hxU (hU₀U h)
        obtain ⟨t, ht, hdt⟩ := hd_ex ⟨x, hxU₀⟩
        have hdx_pos : 0 < d ⟨x, hxU₀⟩ := by
          have hne : t ≠ ⟨x, hxU₀⟩ := fun h ↦ by
            have htT := (Finset.mem_filter.mp ht).2; rw [h] at htT; exact hxT htT
          have := Nat.pos_of_ne_zero fun h ↦ hne (hconn.dist_eq_zero_iff.mp h); omega
        obtain ⟨p, hp_len⟩ := hconn.exists_walk_length_eq_dist t ⟨x, hxU₀⟩
        have hpr_pos : 0 < p.reverse.length := by
          rw [Walk.length_reverse, hp_len, hdt]; exact hdx_pos
        rcases hpr : p.reverse with _ | ⟨hy_adj, q⟩
        · simp [hpr] at hpr_pos
        · rename_i y
          have hxy : G.Adj x y.1 := hy_adj
          have hq_len : q.reverse.length < d ⟨x, hxU₀⟩ := by
            have := congrArg Walk.length hpr
            rw [Walk.length_reverse, Walk.length_cons, hp_len, hdt] at this
            rw [Walk.length_reverse]; omega
          have hdy_lt : d y < d ⟨x, hxU₀⟩ :=
            ((hd_le t ht y).trans (dist_le q.reverse)).trans_lt hq_len
          have hyU : y.1 ∉ U := fun hyU ↦ by have := hd_inv y ⟨x, hxU₀⟩ hyU hxU; omega
          have hdeg_le : ((G.neighborFinset x).filter (· ∈ U)).card ≤ G.degree x - 1 := by
            have hle := Finset.card_le_card (show (G.neighborFinset x).filter (· ∈ U) ⊆
              (G.neighborFinset x).erase y.1 from fun z hz ↦ Finset.mem_erase.mpr
                ⟨fun hzy ↦ hyU (hzy ▸ (Finset.mem_filter.mp hz).2), (Finset.mem_filter.mp hz).1⟩)
            rwa [Finset.card_erase_of_mem ((mem_neighborFinset G x y.1).mpr hxy),
              card_neighborFinset_eq_degree] at hle
          have hx_deg := hdeg x ⟨hxU₀, hxT⟩
          have hy_pos : 0 < G.degree x :=
            Finset.card_pos.mpr ⟨y.1, (mem_neighborFinset G x y.1).mpr hxy⟩
          obtain ⟨col, hcol⟩ := Finset.card_pos.mp
            (show 0 < (versatileReducedList L U cU a b x).card by
              have := card_sdiff_versatileReducedList_le L U cU a b x; omega)
          obtain ⟨cUx, hagree_x, _, hcUx⟩ :=
            extendsVersatile_insert (hSU₀.trans hU₀U) cU hcU hxU hcol
          refine ih _ (hn ▸ Finset.card_erase_lt_of_mem hx_mem) (insert x U) (R.erase x)
            (fun v ↦ by rw [Finset.mem_erase, hR, Set.mem_insert_iff]; tauto)
            (hU₀U.trans (Set.subset_insert x U)) (Set.insert_subset hxT hUT) cUx
            (fun u ↦ (hagree_x ⟨u.1, hU₀U u.2⟩).trans (hU₀_eq u))
            hcUx (fun u v hu hv ↦ ?_) rfl
          have hvU : v.1 ∉ U := fun h ↦ hv (Set.mem_insert_of_mem x h)
          rcases Set.mem_insert_iff.mp hu with hux | huU
          · rw [show u = ⟨x, hxU₀⟩ from Subtype.ext hux]
            by_cases hvT : v.1 ∈ T
            · rw [hd_zero v hvT]; exact Nat.zero_le _
            · simpa [hxU₀, v.2] using hxmax v.1 ((hR v.1).mpr ⟨hvT, hvU⟩)
          · exact hd_inv u v huU hvU
  exact hstep _ U₀ (Finset.univ.filter fun v ↦ v ∉ T ∧ v ∉ U₀) (fun v ↦ by simp)
    Set.Subset.rfl (Set.subset_compl_comm.mp hTU₀) c₀ (fun _ ↦ rfl) hc₀
    (fun x _ hxU _ ↦ (x.2 hxU).elim) rfl

/-- **Greedy excess-degree versatile extension**: if `G.induce S` is connected,
`G.degree v ≤ (L v).card` for all `v ∈ S`, and `G.degree u < (L u).card` for some `u ∈ S`,
then every `(a, b)`-versatile `L`-list coloring `c'` of `G.induce Sᶜ` at `w ∈ Sᶜ` extends to an
`L`-list coloring `c` of `G` that is `(a, b)`-versatile at `w`, merges no two
`(a, b)`-Kempe components of `c'`, and preserves
`(c.kempeSwap a b w.1).induce Sᶜ = c'.kempeSwap a b w`. -/
theorem exists_isVersatileAt_extend_of_exists_degree_lt
    {V α : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} (hconn : (G.induce S).Connected)
    {L : V → Finset α} (hdeg : ∀ v ∈ S, G.degree v ≤ (L v).card)
    (hlt : ∃ u ∈ S, G.degree u < (L u).card)
    {c' : (G.induce Sᶜ).Coloring α} (hc' : c'.RespectsList (L ∘ Subtype.val))
    {a b : α} {w : (Sᶜ : Set V)}
    (hw : (G.induce Sᶜ).IsVersatileAt (L ∘ Subtype.val) c' a b w) :
    ∃ c : G.Coloring α,
      c.RespectsList L ∧ c.induce Sᶜ = c' ∧ G.IsVersatileAt L c a b w.1 ∧
      (∀ (z : V) (u₁ u₂ : (Sᶜ : Set V)),
        u₁.1 ∈ c.kempeComponent a b z → u₂.1 ∈ c.kempeComponent a b z →
          c'.kempeComponent a b u₁ = c'.kempeComponent a b u₂) ∧
      (c.kempeSwap a b w.1).induce Sᶜ = c'.kempeSwap a b w := by
  classical
  obtain ⟨u₀, hu₀S, hu₀_lt⟩ := hlt
  have hu₀_compl : ({u₀} : Set V) ⊆ Sᶜᶜ := by simpa using hu₀S
  obtain ⟨cU, _, hcU⟩ := extendsVersatile_greedy_to_target Set.Subset.rfl c'
    (extendsVersatile_self hc' hw) (by rw [compl_compl]; exact hconn) hu₀_compl ⟨u₀, rfl⟩
    (fun v hv ↦ hdeg v (by simpa using hv.1))
  have hle : ((G.neighborFinset u₀).filter (· ∈ ({u₀}ᶜ : Set V))).card ≤ G.degree u₀ := by
    rw [← card_neighborFinset_eq_degree]; exact Finset.card_filter_le _ _
  exact extendsVersatile_insert_compl_univ _ cU hcU (Finset.card_pos.mp (by
    have := card_sdiff_versatileReducedList_le L ({u₀}ᶜ : Set V) cU a b u₀; omega))

end GreedyExtension

/-! ### 3. Extension Across Good Cycles -/

section GoodCycleExtension

private lemma IsGoodCycle.connected_induce_sdiff_singleton {V : Type*} [Finite V]
    {G : SimpleGraph V} {C : Set V} (hC : (G.induce C).IsGoodCycle) (x : C) :
    (G.induce (C \ {x.1})).Connected := by
  classical
  have : Fintype C := Fintype.ofFinite C
  have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by have := hC.four_le_card; omega)
  obtain ⟨y₀, hy₀⟩ := exists_ne x
  have : Nonempty (C \ {x.1} : Set V) := ⟨⟨y₀.1, y₀.2, fun h ↦ hy₀ (Subtype.ext h)⟩⟩
  refine Connected.mk fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; exact Reachable.refl _
  · obtain ⟨p, hp⟩ :=
      (hC.connected ⟨u.1, u.2.1⟩ ⟨v.1, v.2.1⟩).exists_walk_notMem_support_of_not_isCutVertex
        (hC.not_isCutVertex x) (fun h ↦ u.2.2 (congrArg Subtype.val h))
        (fun h ↦ v.2.2 (congrArg Subtype.val h))
    let φ : (G.induce C).induce {z : C | z ≠ x} →g G.induce (C \ {x.1}) :=
      { toFun := fun z ↦ ⟨z.1.1, z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩, map_rel' := id }
    exact ⟨(p.induce {z : C | z ≠ x} fun z hz hzx ↦ hp (hzx ▸ hz)).map φ⟩

private lemma cycleGraph_adj_even_iff {n : ℕ} (hn : 4 ≤ n) (heven : Even n) {i j : Fin n}
    (hadj : (cycleGraph n).Adj i j) : Even i.val ↔ Odd j.val := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  rw [cycleGraph_adj] at hadj
  have hstep : ∀ a b : Fin (r + 2), a - b = 1 → (Even b.val ↔ Odd a.val) := fun a b hab ↦ by
    have hv : a.val = (b.val + 1) % (r + 2) := by
      rw [show a = b + 1 from by rw [← hab]; abel, Fin.val_add,
        Fin.val_one' (r + 2), Nat.mod_eq_of_lt (by omega : 1 < r + 2)]
    rcases lt_or_eq_of_le (show b.val + 1 ≤ r + 2 by omega) with hlt | heq
    · rw [hv, Nat.mod_eq_of_lt hlt, Nat.odd_add_one, Nat.not_odd_iff_even]
    · rw [hv, heq, Nat.mod_self]
      have hnb : ¬ Even b.val := fun ⟨m, hm⟩ ↦ by rcases heven with ⟨k, hk⟩; omega
      simp [hnb]
  rcases hadj with h | h
  · rw [← Nat.not_odd_iff_even, ← Nat.not_even_iff_odd (n := j.val), not_iff_not]
    exact (hstep i j h).symm
  · exact hstep j i h

private lemma induce_degree_add_compl_filter {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (T : Set V) [Fintype T] [DecidableRel (G.induce T).Adj]
    [DecidablePred (· ∈ Tᶜ)] (v : T) :
    G.degree v.1 = (G.induce T).degree v + ((G.neighborFinset v.1).filter (· ∈ Tᶜ)).card := by
  classical
  let emb : T ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ((G.induce T).neighborFinset v).map emb =
      (G.neighborFinset v.1).filter (· ∈ T) := by
    ext u; simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk, Finset.mem_filter,
      mem_neighborFinset, Subtype.exists]
    exact ⟨fun ⟨z, hz, hvz, hzu⟩ ↦ hzu ▸ ⟨hvz, hz⟩, fun ⟨hvu, hu⟩ ↦ ⟨u, hu, hvu, rfl⟩⟩
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_map emb, hmap]
  have hcongr : (G.neighborFinset v.1).filter (· ∉ T) =
      (G.neighborFinset v.1).filter (· ∈ Tᶜ) := Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [← hcongr, Finset.card_filter_add_card_filter_not]

private lemma induce_degree_le_versatileReducedList {V α : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : V → Finset α} {C : Set V}
    [Fintype C] [DecidableRel (G.induce C).Adj]
    {c₀ : (G.induce Cᶜ).Coloring α} {a b : α} (hdeg : ∀ v ∈ C, G.degree v ≤ (L v).card)
    (v : C) : (G.induce C).degree v ≤ (versatileReducedList L Cᶜ c₀ a b v.1).card := by
  classical
  have hsplit := induce_degree_add_compl_filter (G := G) C v
  have hle := card_sdiff_versatileReducedList_le L Cᶜ c₀ a b v.1
  have hvdeg := hdeg v.1 v.2; omega

private lemma extendsVersatile_goodCycle_of_adj_notMem {V α : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S C : Set V} [Fintype C]
    [DecidableRel (G.induce C).Adj] (hCS : C ⊆ S) (hC : (G.induce C).IsGoodCycle)
    {L : V → Finset α} (hdeg : ∀ v ∈ C, G.degree v ≤ (L v).card)
    {c' : (G.induce Sᶜ).Coloring α} {a b : α} {w : (Sᶜ : Set V)}
    (c₀ : (G.induce Cᶜ).Coloring α)
    (hc₀ : ExtendsVersatile L c' a b w Cᶜ (Set.compl_subset_compl.mpr hCS) c₀)
    {x y : C} (hxy : (G.induce C).Adj x y) (hdegy : (G.induce C).degree y = 2)
    {γ : α} (hγa : γ ≠ a) (hγb : γ ≠ b)
    (hγx : γ ∈ versatileReducedList L Cᶜ c₀ a b x.1)
    (hγy : γ ∉ versatileReducedList L Cᶜ c₀ a b y.1) :
    ExtendsResult G S L c' a b w := by
  classical
  obtain ⟨c₁, hagree₁, hc₁x, hc₁⟩ :=
    extendsVersatile_insert (Set.compl_subset_compl.mpr hCS) c₀ hc₀ (fun h ↦ h x.2) hγx
  let φ_compl : G.induce (insert x.1 Cᶜ)ᶜ ≃g G.induce (C \ {x.1}) :=
    { toFun := fun z ↦ ⟨z.1, not_not.mp (not_or.mp z.2).2, (not_or.mp z.2).1⟩
      invFun := fun z ↦ ⟨z.1, (by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or]
        exact ⟨z.2.2, not_not.mpr z.2.1⟩)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have hy_compl : ({y.1} : Set V) ⊆ (insert x.1 Cᶜ)ᶜ := fun z hz ↦ by
    subst hz; simp [Set.mem_insert_iff, Subtype.val_injective.ne hxy.ne.symm, y.2]
  obtain ⟨c₂, hagree₂, hc₂⟩ := extendsVersatile_greedy_to_target
    ((Set.compl_subset_compl.mpr hCS).trans (Set.subset_insert _ _)) c₁ hc₁
    (φ_compl.connected_iff.mpr (hC.connected_induce_sdiff_singleton x)) hy_compl ⟨y.1, rfl⟩
    fun v hv ↦ hdeg v (not_not.mp fun h ↦ hv.1 (Set.mem_insert_of_mem _ h))
  have hCU : Cᶜ ⊆ ({y.1}ᶜ : Set V) :=
    Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr y.2)
  have hcard_one : (((G.induce C).neighborFinset y).erase x).card = 1 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset (G.induce C) y x).mpr hxy.symm),
      card_neighborFinset_eq_degree, hdegy]
  obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hcard_one
  let x' : ({y.1}ᶜ : Set V) := ⟨x.1, Subtype.val_injective.ne hxy.ne⟩
  have hz₀_mem : z₀ ∈ ((G.induce C).neighborFinset y).erase x :=
    hz₀ ▸ Finset.mem_singleton_self z₀
  let z' : ({y.1}ᶜ : Set V) := ⟨z₀.1, Subtype.val_injective.ne
    ((mem_neighborFinset (G.induce C) y z₀).mp (Finset.mem_erase.mp hz₀_mem).2).ne.symm⟩
  have hnb : ∀ u : ({y.1}ᶜ : Set V), G.Adj y.1 u.1 → u.1 ∈ C → u.1 = x'.1 ∨ u.1 = z'.1 :=
    fun u hyu huC ↦ by
      by_cases hux : (⟨u.1, huC⟩ : C) = x
      · exact Or.inl (congrArg (fun a : C ↦ a.1) hux)
      · right
        have hmem : (⟨u.1, huC⟩ : C) ∈ ((G.induce C).neighborFinset y).erase x :=
          Finset.mem_erase.mpr ⟨hux, (mem_neighborFinset (G.induce C) y ⟨u.1, huC⟩).mpr hyu⟩
        rw [hz₀, Finset.mem_singleton] at hmem; exact congrArg (fun a : C ↦ a.1) hmem
  have hc₂x' : c₂ x' = γ := (hagree₂ ⟨x.1, Set.mem_insert x.1 Cᶜ⟩).trans hc₁x
  have hle_y := card_sdiff_versatileReducedList_le_one_of_two_neighbors hCU c₀ c₂
    (fun u ↦ (hagree₂ ⟨u.1, Set.mem_insert_of_mem x.1 u.2⟩).trans (hagree₁ u))
    hnb (hc₂x' ▸ hγa) (hc₂x' ▸ hγb) (hc₂x' ▸ hγy)
  have hdeg_y : 2 ≤ (versatileReducedList L Cᶜ c₀ a b y.1).card :=
    hdegy ▸ induce_degree_le_versatileReducedList hdeg y
  exact extendsVersatile_insert_compl_univ _ c₂ hc₂ (Finset.card_pos.mp (by omega))

private lemma extendsVersatile_goodCycle_chordless {V α : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S C : Set V} (hCS : C ⊆ S)
    (hC : (G.induce C).IsGoodCycle) {L : V → Finset α}
    (hdeg : ∀ v ∈ C, G.degree v ≤ (L v).card) {c' : (G.induce Sᶜ).Coloring α}
    {a b : α} (hab : a ≠ b) {w : (Sᶜ : Set V)} (c₀ : (G.induce Cᶜ).Coloring α)
    (hc₀ : ExtendsVersatile L c' a b w Cᶜ (Set.compl_subset_compl.mpr hCS) c₀)
    {n : ℕ} (hn4 : 4 ≤ n) (heven : Even n) (φ : G.induce C ≃g cycleGraph n) :
    ExtendsResult G S L c' a b w := by
  classical
  let L' := versatileReducedList L Cᶜ c₀ a b
  have hdeg2 : ∀ v : C, (G.induce C).degree v = 2 := fun v ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [← φ.degree_eq v, cycleGraph_degree_three_le]
  by_cases hex : ∃ γ : α, γ ≠ a ∧ γ ≠ b ∧ ∃ v₀ : C, γ ∈ L' v₀.1
  · obtain ⟨γ, hγa, hγb, v₀, hγv₀⟩ := hex
    by_cases hdiff : ∃ x y : C, (G.induce C).Adj x y ∧ γ ∈ L' x.1 ∧ γ ∉ L' y.1
    · obtain ⟨x, y, hxy, hγx, hγy⟩ := hdiff
      exact extendsVersatile_goodCycle_of_adj_notMem hCS hC hdeg c₀ hc₀ hxy (hdeg2 y)
        hγa hγb hγx hγy
    · push Not at hdiff
      have hwalk : ∀ {p₁ p₂ : C}, (G.induce C).Walk p₁ p₂ →
          γ ∈ L' p₁.1 → γ ∈ L' p₂.1 := fun q ↦ by
        induction q with | nil => exact id | cons h _ ih => exact fun h0 ↦ ih (hdiff _ _ h h0)
      have hγ_all : ∀ v : C, γ ∈ L' v.1 := fun v ↦ hwalk (hC.connected v₀ v).some hγv₀
      let I : Finset V := (Finset.univ.filter fun v : C ↦ Even (φ v).val).image Subtype.val
      let J : Finset V := (Finset.univ.filter fun v : C ↦ Odd (φ v).val).image Subtype.val
      have hI_mem (z : V) : z ∈ I ↔ ∃ v : C, Even (φ v).val ∧ v.1 = z := by simp [I]
      have hJ_mem (z : V) : z ∈ J ↔ ∃ v : C, Odd (φ v).val ∧ v.1 = z := by simp [J]
      have hIC_disj : Disjoint (I : Set V) Cᶜ := Set.disjoint_left.mpr fun z hz hzC ↦
        let ⟨v, _, hv⟩ := (hI_mem z).mp hz; hv ▸ hzC <| v.2
      have hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := fun u hu v hv hadj ↦ by
        obtain ⟨u', hu', rfl⟩ := (hI_mem u).mp hu; obtain ⟨v', hv', rfl⟩ := (hI_mem v).mp hv
        exact absurd ((cycleGraph_adj_even_iff hn4 heven (φ.map_adj_iff.mpr hadj)).mp hu')
          (Nat.not_odd_iff_even.mpr hv')
      obtain ⟨c₁, hagree₁, hcol₁, hc₁⟩ := extendsVersatile_indep
        (Set.compl_subset_compl.mpr hCS) c₀ hc₀ I hIC_disj hI_indep (fun _ ↦ γ) fun u hu ↦
          let ⟨u', _, hu'⟩ := (hI_mem u).mp hu; hu' ▸ hγ_all u'
      have hJ_disj : Disjoint (J : Set V) (Cᶜ ∪ (I : Set V)) :=
        Set.disjoint_left.mpr fun z hz hzx ↦ by
          obtain ⟨v, hv, rfl⟩ := (hJ_mem z).mp hz
          rcases hzx with hvC | hvI
          · exact hvC v.2
          · obtain ⟨u, hu, huv⟩ := (hI_mem v.1).mp hvI
            rw [Subtype.ext huv] at hu; exact Nat.not_odd_iff_even.mpr hu hv
      have hJ_indep : ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v := fun u hu v hv hadj ↦ by
        obtain ⟨u', hu', rfl⟩ := (hJ_mem u).mp hu; obtain ⟨v', hv', rfl⟩ := (hJ_mem v).mp hv
        exact absurd ((cycleGraph_adj_even_iff hn4 heven (φ.map_adj_iff.mpr hadj).symm).mpr hu')
          (Nat.not_even_iff_odd.mpr hv')
      let colJ : V → α := fun v ↦ if hv : ((L' v).erase γ).Nonempty then hv.choose else γ
      have hcolJ : ∀ v ∈ J, colJ v ∈ versatileReducedList L (Cᶜ ∪ (I : Set V)) c₁ a b v := by
        intro v hv; obtain ⟨v', _, rfl⟩ := (hJ_mem v).mp hv
        have h2 : 2 ≤ (L' v'.1).card := hdeg2 v' ▸ induce_degree_le_versatileReducedList hdeg v'
        have hne : ((L' v'.1).erase γ).Nonempty := Finset.card_pos.mp
          (by have := Finset.pred_card_le_card_erase (s := L' v'.1) (a := γ); omega)
        obtain ⟨hcol_neγ, hcol_L'⟩ := Finset.mem_erase.mp
          (show colJ v'.1 ∈ (L' v'.1).erase γ by
            simp only [colJ, hne, ↓reduceDIte]; exact hne.choose_spec)
        obtain ⟨hL, hc₀_ne, hc₀_ab⟩ := mem_versatileReducedList_iff.mp hcol_L'
        refine mem_versatileReducedList_iff.mpr ⟨hL, fun y hvy ↦ ?_, fun hcol_ab ↦
            ⟨fun y hvy hy_ab ↦ ?_, fun y₁ y₂ hvy₁ hy₁ hvy₂ hy₂ ↦ ?_⟩⟩
        · rcases y.2 with hyC | hyI
          · exact (hagree₁ ⟨y.1, hyC⟩).symm ▸ hc₀_ne ⟨y.1, hyC⟩ hvy
          · exact (hcol₁ y.1 hyI).symm ▸ hcol_neγ.symm
        · rcases y.2 with hyC | hyI
          · exact (hc₀_ab hcol_ab).1 ⟨y.1, hyC⟩ hvy ((hagree₁ ⟨y.1, hyC⟩) ▸ hy_ab)
          · exact (((hcol₁ y.1 hyI) ▸ hy_ab).elim hγa hγb).elim
        · have hy₁C := y₁.2.resolve_right fun h ↦ ((hcol₁ y₁.1 h) ▸ hy₁).elim hγa hγb
          have hy₂C := y₂.2.resolve_right fun h ↦ ((hcol₁ y₂.1 h) ▸ hy₂).elim hγa hγb
          exact Subtype.ext (Subtype.mk.inj ((hc₀_ab hcol_ab).2 ⟨y₁.1, hy₁C⟩ ⟨y₂.1, hy₂C⟩
            hvy₁ ((hagree₁ ⟨y₁.1, hy₁C⟩) ▸ hy₁) hvy₂ ((hagree₁ ⟨y₂.1, hy₂C⟩) ▸ hy₂)))
      obtain ⟨c₂, _, _, hc₂⟩ := extendsVersatile_indep ((Set.compl_subset_compl.mpr hCS).trans
        Set.subset_union_left) c₁ hc₁ J hJ_disj hJ_indep colJ hcolJ
      have huniv : (Cᶜ ∪ (I : Set V)) ∪ (J : Set V) = Set.univ := by
        ext v; simp only [Set.mem_univ, iff_true]
        by_cases hvC : v ∈ C
        · rcases Nat.even_or_odd (φ ⟨v, hvC⟩).val with hv_ev | hv_od
          · exact Or.inl (Or.inr (Finset.mem_coe.mpr
              ((hI_mem v).mpr ⟨⟨v, hvC⟩, hv_ev, rfl⟩)))
          · exact Or.inr (Finset.mem_coe.mpr ((hJ_mem v).mpr ⟨⟨v, hvC⟩, hv_od, rfl⟩))
        · exact Or.inl (Or.inl hvC)
      obtain ⟨c_univ, _, hc_univ⟩ := extendsVersatile_of_eq huniv
        (((Set.compl_subset_compl.mpr hCS).trans Set.subset_union_left).trans
          Set.subset_union_left) c₂ hc₂
      exact extendsVersatile_univ c_univ hc_univ
  · push Not at hex
    have hL'_sub : ∀ v : C, ∀ col ∈ L' v.1, col = a ∨ col = b := fun v col hcol ↦ by
      by_contra hnot; push Not at hnot; exact hex col hnot.1 hnot.2 v hcol
    have hab_mem : ∀ v : C, a ∈ L' v.1 ∧ b ∈ L' v.1 := fun v ↦ by
      have h2 : 2 ≤ (L' v.1).card := hdeg2 v ▸ induce_degree_le_versatileReducedList hdeg v
      refine ⟨?_, ?_⟩ <;> by_contra h
      · have hsub : L' v.1 ⊆ {b} := fun c hc ↦
          Finset.mem_singleton.mpr ((hL'_sub v c hc).resolve_left fun hca ↦ h (hca ▸ hc))
        have := (Finset.card_le_card hsub).trans (Finset.card_singleton b).le; omega
      · have hsub : L' v.1 ⊆ {a} := fun c hc ↦
          Finset.mem_singleton.mpr ((hL'_sub v c hc).resolve_right fun hcb ↦ h (hcb ▸ hc))
        have := (Finset.card_le_card hsub).trans (Finset.card_singleton a).le; omega
    have hno_cross : ∀ (v : C) (u : (Cᶜ : Set V)),
        G.Adj v.1 u.1 → c₀ u ≠ a ∧ c₀ u ≠ b := fun v u hvu ↦
      ⟨(mem_versatileReducedList_iff.mp (hab_mem v).1).2.1 u hvu,
        (mem_versatileReducedList_iff.mp (hab_mem v).2).2.1 u hvu⟩
    let cU : (G.induce Set.univ).Coloring α := Coloring.mk
      (fun v ↦ if hv : v.1 ∈ C then
        (if Even (φ ⟨v.1, hv⟩).val then a else b) else c₀ ⟨v.1, hv⟩)
      fun {u v} huv heq ↦ by
        by_cases huC : u.1 ∈ C <;> by_cases hvC : v.1 ∈ C <;>
          simp only [huC, hvC, ↓reduceDIte] at heq
        · have hev := cycleGraph_adj_even_iff hn4 heven
            (φ.map_adj_iff.mpr (show (G.induce C).Adj ⟨u.1, huC⟩ ⟨v.1, hvC⟩ from huv))
          by_cases hu_ev : Even (φ ⟨u.1, huC⟩).val <;>
            by_cases hv_ev : Even (φ ⟨v.1, hvC⟩).val <;>
            simp only [hu_ev, hv_ev, ↓reduceIte] at heq
          · exact absurd (hev.mp hu_ev) (Nat.not_odd_iff_even.mpr hv_ev)
          · exact hab heq
          · exact hab heq.symm
          · exact absurd (hev.mpr (Nat.not_even_iff_odd.mp hv_ev)) hu_ev
        · rcases hno_cross ⟨u.1, huC⟩ ⟨v.1, hvC⟩ huv with ⟨hna, hnb⟩
          split_ifs at heq <;> [exact hna heq.symm; exact hnb heq.symm]
        · rcases hno_cross ⟨v.1, hvC⟩ ⟨u.1, huC⟩ huv.symm with ⟨hna, hnb⟩
          split_ifs at heq <;> [exact hna heq; exact hnb heq]
        · exact c₀.valid (show (G.induce Cᶜ).Adj ⟨u.1, huC⟩ ⟨v.1, hvC⟩ from huv) heq
    have hcU_C : ∀ u : (Cᶜ : Set V), cU ⟨u.1, Set.mem_univ u.1⟩ = c₀ u := fun u ↦ by
      change (if hv : u.1 ∈ C then _ else _) = c₀ u; simp [show u.1 ∉ C from u.2]
    have hwalk_out : ∀ {p₁ p₂ : {y : (Set.univ : Set V) // cU y = a ∨ cU y = b}}
        (q : ((G.induce Set.univ).induce {y | cU y = a ∨ cU y = b}).Walk p₁ p₂),
        p₁.1.1 ∉ C → ∀ y ∈ q.support, y.1.1 ∉ C := fun q hp₁ y hy ↦ by
      induction q with
      | nil => rcases List.mem_singleton.mp hy with rfl; exact hp₁
      | @cons q₁ q₂ _ hadj _ ih =>
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hp₁
        · refine ih (fun hq₂C ↦ ?_) hy'
          have hne := hno_cross ⟨q₂.1.1, hq₂C⟩ ⟨q₁.1.1, hp₁⟩ hadj.symm
          exact ((hcU_C ⟨q₁.1.1, hp₁⟩).symm ▸ q₁.2).elim hne.1 hne.2
    have hback : ∀ z u : (Cᶜ : Set V),
        ⟨u.1, Set.mem_univ u.1⟩ ∈ cU.kempeComponent a b ⟨z.1, Set.mem_univ z.1⟩ →
        u ∈ c₀.kempeComponent a b z := fun z u hu ↦ by
      obtain ⟨hz_ab, hu_ab, ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hu
      let ψ : ((G.induce Set.univ).induce {y | cU y = a ∨ cU y = b}).induce
            {y : {y : (Set.univ : Set V) // cU y = a ∨ cU y = b} | y.1.1 ∉ C} →g
          (G.induce Cᶜ).induce {y | c₀ y = a ∨ c₀ y = b} :=
        { toFun := fun y ↦ ⟨⟨y.1.1.1, y.2⟩,
            by change c₀ _ = a ∨ c₀ _ = b; rw [← hcU_C ⟨y.1.1.1, y.2⟩]; exact y.1.2⟩
          map_rel' := id }
      exact Coloring.mem_kempeComponent_iff.mpr
        ⟨(hcU_C z) ▸ hz_ab, (hcU_C u) ▸ hu_ab,
          ⟨(p.induce {y | y.1.1 ∉ C} fun y hy ↦ hwalk_out p z.2 y hy).map ψ⟩⟩
    obtain ⟨hc₀_list, hc₀_eq, hw₀, hcomp₀⟩ := hc₀
    have hcU_L : ∀ v : (Set.univ : Set V), cU v ∈ L v.1 := fun v ↦ by
      by_cases hvC : v.1 ∈ C
      · change (if hv : v.1 ∈ C then _ else _) ∈ L v.1; simp only [hvC, ↓reduceDIte]
        split_ifs
        exacts [versatileReducedList_subset L Cᶜ c₀ a b v.1 (hab_mem ⟨v.1, hvC⟩).1,
          versatileReducedList_subset L Cᶜ c₀ a b v.1 (hab_mem ⟨v.1, hvC⟩).2]
      · rw [show v = ⟨v.1, Set.mem_univ v.1⟩ from rfl, hcU_C ⟨v.1, hvC⟩]
        exact hc₀_list ⟨v.1, hvC⟩
    refine extendsVersatile_univ cU ⟨hcU_L, fun u ↦ (hcU_C _).trans (hc₀_eq u),
      ⟨by rw [hcU_C ⟨w.1, Set.compl_subset_compl.mpr hCS w.2⟩]; exact hw₀.1, fun v ↦ ?_⟩,
      fun z u₁ u₂ hu₁ hu₂ ↦ ?_⟩
    · by_cases hv_comp : v ∈ cU.kempeComponent a b ⟨w.1, Set.mem_univ w.1⟩
      · have hvC : v.1 ∉ C := by
          obtain ⟨_, _, ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hv_comp
          exact hwalk_out p (Set.compl_subset_compl.mpr hCS w.2) _ p.end_mem_support
        have hv_comp₀ :=
          hback ⟨w.1, Set.compl_subset_compl.mpr hCS w.2⟩ ⟨v.1, hvC⟩ hv_comp
        have hsw := hw₀.2 ⟨v.1, hvC⟩
        rcases c₀.kempeComponent_subset_bicolor a b
            ⟨w.1, Set.compl_subset_compl.mpr hCS w.2⟩ hv_comp₀ with hca | hcb
        · rw [cU.kempeSwap_apply_of_mem_left hv_comp ((hcU_C ⟨v.1, hvC⟩).trans hca)]
          simpa [c₀.kempeSwap_apply_of_mem_left hv_comp₀ hca] using hsw
        · rw [cU.kempeSwap_apply_of_mem_right hv_comp ((hcU_C ⟨v.1, hvC⟩).trans hcb)]
          simpa [c₀.kempeSwap_apply_of_mem_right hv_comp₀ hcb] using hsw
      · rw [cU.kempeSwap_apply_of_notMem hv_comp]; exact hcU_L v
    · have hu₁_ab : c₀ ⟨u₁.1, Set.compl_subset_compl.mpr hCS u₁.2⟩ = a ∨
          c₀ ⟨u₁.1, Set.compl_subset_compl.mpr hCS u₁.2⟩ = b := by
        rw [← hcU_C ⟨u₁.1, Set.compl_subset_compl.mpr hCS u₁.2⟩]
        exact cU.kempeComponent_subset_bicolor a b z hu₁
      exact hcomp₀ ⟨u₁.1, Set.compl_subset_compl.mpr hCS u₁.2⟩ u₁ u₂
        (Coloring.mem_kempeComponent_self_iff.mpr hu₁_ab)
        (hback _ _ (Coloring.kempeComponent_eq_of_mem hu₁ ▸ hu₂))

private lemma connected_fin_sdiff_neighbors {m : ℕ} {H : SimpleGraph (Fin (m + 4))}
    (hcyc : ∀ x y : Fin (m + 4), (cycleGraph (m + 4)).Adj x y → H.Adj x y)
    {u v : Fin (m + 4)} (huv : u ≠ v) (hncyc : ¬ (cycleGraph (m + 4)).Adj u v)
    (hadj : H.Adj u v) :
    (H.induce {t : Fin (m + 4) | t ≠ u + 1 ∧ t ≠ u - 1}).Connected := by
  let T : Set (Fin (m + 4)) := {t | t ≠ u + 1 ∧ t ≠ u - 1}
  have h1v : (1 : Fin (m + 4)).val = 1 := Fin.val_one' (m + 4)
  have h2v : (2 : Fin (m + 4)).val = 2 := show 2 % (m + 4) = 2 from Nat.mod_eq_of_lt (by omega)
  have h3v : (3 : Fin (m + 4)).val = 3 := show 3 % (m + 4) = 3 from Nat.mod_eq_of_lt (by omega)
  have h12 : (2 : Fin (m + 4)) = 1 + 1 :=
    Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < m + 4)])
  have h13 : (3 : Fin (m + 4)) = 2 + 1 :=
    Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < m + 4)])
  have hu1_ne : u + 1 ≠ u := fun h ↦ by simp at h
  have huT : u ∈ T := ⟨hu1_ne.symm, fun h ↦ hu1_ne (eq_add_of_sub_eq h.symm).symm⟩
  have hvT : v ∈ T :=
    ⟨fun h ↦ hncyc (h ▸ by rw [cycleGraph_adj]; right; abel),
     fun h ↦ hncyc (h ▸ by rw [cycleGraph_adj]; left; abel)⟩
  let f (k : ℕ) : Fin (m + 4) := u + 2 + ⟨k % (m + 4), Nat.mod_lt _ (by omega)⟩
  have hf_succ : ∀ k : ℕ, f (k + 1) = f k + 1 := fun k ↦ by
    have h1 : (⟨(k + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) =
        ⟨k % (m + 4), Nat.mod_lt _ (by omega)⟩ + 1 := Fin.ext (by simp [Fin.val_add, Nat.add_mod])
    dsimp [f]; rw [h1]; abel
  have hfT : ∀ k : ℕ, k ≤ m → f k ∈ T := fun k hk ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 : (⟨(k + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) = 0 := by
        calc (⟨(k + 1) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4))
            = ⟨k % (m + 4), Nat.mod_lt _ (by omega)⟩ + 1 :=
              Fin.ext (by simp [Fin.val_add, Nat.add_mod])
          _ = f k - (u + 1) := by dsimp [f]; rw [h12]; abel
          _ = 0 := sub_eq_zero.mpr h
      have hv0 := congrArg Fin.val h0
      simp only [Nat.mod_eq_of_lt (by omega : k + 1 < m + 4), Fin.val_zero] at hv0; omega
    · have h0 : (⟨(k + 3) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) = 0 := by
        calc (⟨(k + 3) % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4))
            = ⟨k % (m + 4), Nat.mod_lt _ (by omega)⟩ + 3 :=
              Fin.ext (by simp [Fin.val_add, Nat.add_mod])
          _ = f k - (u - 1) := by dsimp [f]; rw [h13]; abel
          _ = 0 := sub_eq_zero.mpr h
      have hv0 := congrArg Fin.val h0
      simp only [Nat.mod_eq_of_lt (by omega : k + 3 < m + 4), Fin.val_zero] at hv0; omega
  have harc : ∀ k : ℕ, (hk : k ≤ m) →
      (H.induce T).Reachable ⟨f 0, hfT 0 (Nat.zero_le m)⟩ ⟨f k, hfT k hk⟩ := by
    intro k hk; induction k with
    | zero => exact Reachable.refl _
    | succ k ih =>
      have hadj_k : (cycleGraph (m + 4)).Adj (f k) (f (k + 1)) := by
        rw [cycleGraph_adj]; right; rw [hf_succ k]; abel
      exact (ih (by omega)).trans (Adj.reachable (hcyc _ _ hadj_k))
  have hk_le : ∀ i : Fin (m + 4), i ≠ u → i ≠ u + 1 → i ≠ u - 1 → (i - (u + 2)).val ≤ m :=
    fun i hi0 hi1 him1 ↦ by
      have h1 : (i - (u + 2)).val ≠ m + 1 := fun h ↦ him1 (by
        have h0 : i - (u + 2) + 3 = 0 :=
          Fin.ext (by rw [Fin.val_add, h, h3v, Nat.mod_self, Fin.val_zero])
        rw [← add_zero (u - 1), ← h0, h13]; abel)
      have h2 : (i - (u + 2)).val ≠ m + 2 := fun h ↦ hi0 (by
        have h0 : i - (u + 2) + 2 = 0 :=
          Fin.ext (by rw [Fin.val_add, h, h2v, Nat.mod_self, Fin.val_zero])
        rw [← add_zero u, ← h0]; abel)
      have h3 : (i - (u + 2)).val ≠ m + 3 := fun h ↦ hi1 (by
        have h0 : i - (u + 2) + 1 = 0 :=
          Fin.ext (by rw [Fin.val_add, h, h1v, Nat.mod_self, Fin.val_zero])
        rw [← add_zero (u + 1), ← h0, h12]; abel)
      have := (i - (u + 2)).isLt; omega
  have hf_eq : ∀ i : Fin (m + 4), f (i - (u + 2)).val = i := fun i ↦ by
    have h1 : (⟨(i - (u + 2)).val % (m + 4), Nat.mod_lt _ (by omega)⟩ : Fin (m + 4)) =
        i - (u + 2) := Fin.ext (Nat.mod_eq_of_lt (i - (u + 2)).isLt)
    dsimp [f]; rw [h1, add_sub_cancel]
  have hto_u : ∀ q : T, (H.induce T).Reachable q ⟨u, huT⟩ := fun ⟨i, hiT⟩ ↦ by
    by_cases hiu : i = u
    · subst hiu; exact Reachable.refl _
    · have hki := hk_le i hiu hiT.1 hiT.2; have hkv := hk_le v huv.symm hvT.1 hvT.2
      have hqi : (⟨i, hiT⟩ : T) = ⟨f (i - (u + 2)).val, hfT _ hki⟩ := Subtype.ext (hf_eq i).symm
      have hv_eq : (⟨v, hvT⟩ : T) = ⟨f (v - (u + 2)).val, hfT _ hkv⟩ := Subtype.ext (hf_eq v).symm
      rw [hqi]; exact (harc _ hki).symm.trans ((harc _ hkv).trans (hv_eq ▸ Adj.reachable hadj.symm))
  have : Nonempty T := ⟨⟨u, huT⟩⟩
  exact Connected.mk fun a b ↦ (hto_u a).trans (hto_u b).symm

private lemma extendsVersatile_goodCycle_chorded {V α : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S C : Set V} [Fintype C]
    [DecidableRel (G.induce C).Adj] (hCS : C ⊆ S) (hC : (G.induce C).IsGoodCycle)
    {L : V → Finset α} (hdeg : ∀ v ∈ C, G.degree v ≤ (L v).card)
    {c' : (G.induce Sᶜ).Coloring α} {a b : α} {w : (Sᶜ : Set V)}
    (c₀ : (G.induce Cᶜ).Coloring α)
    (hc₀ : ExtendsVersatile L c' a b w Cᶜ (Set.compl_subset_compl.mpr hCS) c₀)
    {n : ℕ} (hn4 : 4 ≤ n) (e : C ≃ Fin n)
    (hcyc : ∀ x y : Fin n, (cycleGraph n).Adj x y → (G.induce C).Adj (e.symm x) (e.symm y))
    {u v : Fin n} (huv : u ≠ v) (hncyc : ¬ (cycleGraph n).Adj u v)
    (hadj : (G.induce C).Adj (e.symm u) (e.symm v))
    (hadj_iff : ∀ x y : Fin n, (G.induce C).Adj (e.symm x) (e.symm y) ↔
      (cycleGraph n).Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (hdegu : (G.induce C).degree (e.symm u) = 3)
    (hdeg_other : ∀ t : Fin n, t ≠ u → t ≠ v → (G.induce C).degree (e.symm t) = 2) :
    ExtendsResult G S L c' a b w := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  let L' := versatileReducedList L Cᶜ c₀ a b
  let x := e.symm u; let y := e.symm (u + 1); let z := e.symm (u - 1)
  have h1v : (1 : Fin (m + 4)).val = 1 := Fin.val_one' (m + 4)
  have h2v : (2 : Fin (m + 4)).val = 2 := show 2 % (m + 4) = 2 from Nat.mod_eq_of_lt (by omega)
  have h3v : (3 : Fin (m + 4)).val = 3 := show 3 % (m + 4) = 3 from Nat.mod_eq_of_lt (by omega)
  have h13 : (3 : Fin (m + 4)) = 2 + 1 :=
    Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < m + 4)])
  have hu1_ne : u + 1 ≠ u := fun h ↦ by simp at h
  have hum1_ne : u - 1 ≠ u := fun h ↦ hu1_ne (eq_add_of_sub_eq h).symm
  have hyz_fin : u + 1 ≠ u - 1 := fun h ↦ by
    have := congrArg Fin.val ((show (2 : Fin (m + 4)) = (u + 1) - (u - 1) by abel).trans
      (sub_eq_zero.mpr h))
    rw [h2v, Fin.val_zero] at this; omega
  have hcyc_uy : (cycleGraph (m + 4)).Adj u (u + 1) := by rw [cycleGraph_adj]; right; abel
  have hcyc_uz : (cycleGraph (m + 4)).Adj u (u - 1) := by rw [cycleGraph_adj]; left; abel
  have huv1 : u + 1 ≠ v := fun h ↦ hncyc (h ▸ hcyc_uy)
  have huvm1 : u - 1 ≠ v := fun h ↦ hncyc (h ▸ hcyc_uz)
  have hxy := hcyc u (u + 1) hcyc_uy; have hxz := hcyc u (u - 1) hcyc_uz
  have hdegy := hdeg_other (u + 1) hu1_ne huv1; have hdegz := hdeg_other (u - 1) hum1_ne huvm1
  have hnyz : ¬ (G.induce C).Adj y z := fun h ↦ by
    rcases (hadj_iff (u + 1) (u - 1)).mp h with hc | ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [cycleGraph_adj] at hc; rcases hc with hc1 | hc2
      · have := congrArg Fin.val (show (2 : Fin (m + 4)) = 1 by rw [← hc1]; abel)
        rw [h2v, h1v] at this; omega
      · have := congrArg Fin.val (show (3 : Fin (m + 4)) = 0 by
          rw [show (3 : Fin (m + 4)) = 1 + 2 by rw [h13]; abel, ← hc2,
            show (2 : Fin (m + 4)) = (u + 1) - (u - 1) by abel]; abel)
        rw [h3v, Fin.val_zero] at this; omega
    exacts [hu1_ne h1, hum1_ne h2]
  have h3_x : 3 ≤ (L' x.1).card := hdegu ▸ induce_degree_le_versatileReducedList hdeg x
  obtain ⟨γ, hγ⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (s := L' x.1) (a := a)
    have := Finset.pred_card_le_card_erase (s := (L' x.1).erase a) (a := b); omega :
      0 < (((L' x.1).erase a).erase b).card)
  rcases Finset.mem_erase.mp hγ with ⟨hγb, ha'⟩
  rcases Finset.mem_erase.mp ha' with ⟨hγa, hγx⟩
  by_cases hγyz : γ ∈ L' y.1 ∧ γ ∈ L' z.1
  · let I : Finset V := {y.1, z.1}
    have hIC_disj : Disjoint (I : Set V) Cᶜ := Set.disjoint_left.mpr fun t ht htC ↦ by
      simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> [exact htC y.2; exact htC z.2]
    have hI_indep : ∀ t₁ ∈ I, ∀ t₂ ∈ I, ¬ G.Adj t₁ t₂ := fun t₁ ht₁ t₂ ht₂ hadj' ↦ by
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
      rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
      exacts [G.loopless.irrefl _ hadj', hnyz hadj', hnyz hadj'.symm, G.loopless.irrefl _ hadj']
    obtain ⟨c₁, _, hcol₁, hc₁⟩ := extendsVersatile_indep
      (Set.compl_subset_compl.mpr hCS) c₀ hc₀ I hIC_disj hI_indep (fun _ ↦ γ) fun t ht ↦ by
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> [exact hγyz.1; exact hγyz.2]
    let U₁ := Cᶜ ∪ (I : Set V)
    have hmem_U₁ : ∀ t : Fin (m + 4), t ≠ u + 1 → t ≠ u - 1 → (e.symm t).1 ∈ U₁ᶜ :=
      fun t ht1 htm1 ↦ by
        simp only [U₁, I, Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨not_not.mpr (e.symm t).2, fun h ↦ ht1 (e.symm.injective (Subtype.ext h)),
          fun h ↦ htm1 (e.symm.injective (Subtype.ext h))⟩
    have hxU₁ : x.1 ∈ U₁ᶜ := hmem_U₁ u hu1_ne.symm hum1_ne.symm
    let φ₁ : ((G.induce C).comap e.symm).induce {t : Fin (m + 4) | t ≠ u + 1 ∧ t ≠ u - 1} ≃g
        G.induce U₁ᶜ :=
      { toFun := fun t ↦ ⟨(e.symm t.1).1, hmem_U₁ t.1 t.2.1 t.2.2⟩
        invFun := fun q ↦
          have hqC : q.1 ∈ C := not_not.mp fun h ↦ q.2 (Set.mem_union_left _ h)
          ⟨e ⟨q.1, hqC⟩,
            fun h ↦ q.2 (Set.mem_union_right _ (Finset.mem_coe.mpr (Finset.mem_insert.mpr
              (Or.inl (congrArg (Subtype.val : C → V)
                ((e.symm_apply_apply ⟨q.1, hqC⟩).symm.trans (congrArg e.symm h))))))),
            fun h ↦ q.2 (Set.mem_union_right _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_singleton.mpr (congrArg (Subtype.val : C → V)
                ((e.symm_apply_apply ⟨q.1, hqC⟩).symm.trans (congrArg e.symm h)))))))⟩
        left_inv := fun t ↦ Subtype.ext (e.apply_symm_apply t.1)
        right_inv := fun q ↦ Subtype.ext (congrArg (Subtype.val : C → V)
          (e.symm_apply_apply ⟨q.1, not_not.mp fun h ↦ q.2 (Set.mem_union_left _ h)⟩))
        map_rel_iff' := Iff.rfl }
    have hconn₁ : (G.induce U₁ᶜ).Connected :=
      φ₁.connected_iff.mp (connected_fin_sdiff_neighbors hcyc huv hncyc hadj)
    obtain ⟨c₂, hagree₂, hc₂⟩ := extendsVersatile_greedy_to_target
      ((Set.compl_subset_compl.mpr hCS).trans Set.subset_union_left) c₁ hc₁ hconn₁
      (Set.singleton_subset_iff.mpr hxU₁) ⟨x.1, rfl⟩
      fun t ht ↦ hdeg t (not_not.mp fun h ↦ ht.1 (Set.mem_union_left _ h))
    let y' : ({x.1}ᶜ : Set V) := ⟨y.1, Subtype.val_injective.ne hxy.ne.symm⟩
    let z' : ({x.1}ᶜ : Set V) := ⟨z.1, Subtype.val_injective.ne hxz.ne.symm⟩
    have hy'z' : y' ≠ z' := fun h ↦ hyz_fin (e.symm.injective (Subtype.ext
      (congrArg (Subtype.val : ({x.1}ᶜ : Set V) → V) h)))
    have hc₂y' : c₂ y' = γ :=
      (hagree₂ ⟨y.1, Set.mem_union_right _ (Finset.mem_insert_self _ _)⟩).trans
        (hcol₁ y.1 (Finset.mem_insert_self _ _))
    have hc₂z' : c₂ z' = γ :=
      (hagree₂ ⟨z.1, Set.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩).trans
        (hcol₁ z.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hle_x := card_sdiff_versatileReducedList_le_sub_one_of_common_color L ({x.1}ᶜ : Set V)
      c₂ a b x.1 hy'z' hxy hxz (hc₂y'.trans hc₂z'.symm) (hc₂y' ▸ hγa) (hc₂y' ▸ hγb)
    have hnb_pos : 1 ≤ ((G.neighborFinset x.1).filter (· ∈ ({x.1}ᶜ : Set V))).card :=
      Finset.card_pos.mpr ⟨y.1, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset G x.1 y.1).mpr hxy, y'.2⟩⟩
    have hnb_le : ((G.neighborFinset x.1).filter (· ∈ ({x.1}ᶜ : Set V))).card ≤
        G.degree x.1 := by rw [← card_neighborFinset_eq_degree]; exact Finset.card_filter_le _ _
    have hx_deg := hdeg x.1 x.2
    exact extendsVersatile_insert_compl_univ _ c₂ hc₂ (Finset.card_pos.mp (by omega))
  · rcases not_and_or.mp hγyz with hγy | hγz
    · exact extendsVersatile_goodCycle_of_adj_notMem hCS hC hdeg c₀ hc₀ hxy hdegy hγa hγb hγx hγy
    · exact extendsVersatile_goodCycle_of_adj_notMem hCS hC hdeg c₀ hc₀ hxz hdegz hγa hγb hγx hγz

/-- **Good-cycle versatile extension**: if `G.induce S` is connected and not a Gallai tree,
and `G.degree v ≤ (L v).card` for all `v ∈ S`, then every `(a, b)`-versatile `L`-list coloring
`c'` of `G.induce Sᶜ` at `w ∈ Sᶜ` extends to an `L`-list coloring `c` of `G` that is
`(a, b)`-versatile at `w`, merges no two `(a, b)`-Kempe components of `c'`, and preserves
`(c.kempeSwap a b w.1).induce Sᶜ = c'.kempeSwap a b w`. -/
theorem exists_isVersatileAt_extend_of_not_isGallaiTree
    {V α : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} (hconn : (G.induce S).Connected) (hng : ¬ (G.induce S).IsGallaiTree)
    {L : V → Finset α} (hdeg : ∀ v ∈ S, G.degree v ≤ (L v).card)
    {c' : (G.induce Sᶜ).Coloring α} (hc' : c'.RespectsList (L ∘ Subtype.val))
    {a b : α} {w : (Sᶜ : Set V)}
    (hw : (G.induce Sᶜ).IsVersatileAt (L ∘ Subtype.val) c' a b w) :
    ∃ c : G.Coloring α,
      c.RespectsList L ∧ c.induce Sᶜ = c' ∧ G.IsVersatileAt L c a b w.1 ∧
      (∀ (z : V) (u₁ u₂ : (Sᶜ : Set V)),
        u₁.1 ∈ c.kempeComponent a b z → u₂.1 ∈ c.kempeComponent a b z →
          c'.kempeComponent a b u₁ = c'.kempeComponent a b u₂) ∧
      (c.kempeSwap a b w.1).induce Sᶜ = c'.kempeSwap a b w := by
  classical
  by_cases hab : a = b
  · subst hab
    let L_S : S → Finset α := fun v ↦
      (L v.1).filter fun col ↦ ∀ y : (Sᶜ : Set V), G.Adj v.1 y.1 → c' y ≠ col
    have hdeg_S : ∀ v : S, (G.induce S).degree v ≤ (L_S v).card := fun v ↦ by
      have hsplit := induce_degree_add_compl_filter (G := G) S v
      have hsub : L v.1 \ L_S v ⊆ ((G.neighborFinset v.1).filter (· ∈ Sᶜ)).image
          (fun y ↦ if hy : y ∈ Sᶜ then c' ⟨y, hy⟩ else a) := fun col hcol ↦ by
        rcases Finset.mem_sdiff.mp hcol with ⟨h1, h2⟩
        simp only [L_S, Finset.mem_filter, not_and] at h2
        have hfail := h2 h1; push Not at hfail; obtain ⟨y, hvy, hyc⟩ := hfail
        exact Finset.mem_image.mpr ⟨y.1, Finset.mem_filter.mpr
          ⟨(mem_neighborFinset G v.1 y.1).mpr hvy, y.2⟩, by simp [y.2, hyc]⟩
      have hle_diff := (Finset.card_le_card hsub).trans Finset.card_image_le
      have hsdiff :=
        Finset.card_sdiff_add_card_eq_card (show L_S v ⊆ L v.1 from Finset.filter_subset _ _)
      have hvdeg := hdeg v.1 v.2; omega
    obtain ⟨cS, hcS⟩ := hasListColoring_iff_exists_respectsList.mp
      (hasListColoring_of_connected_of_not_isGallaiTree hconn hng hdeg_S)
    let c : G.Coloring α :=
      Coloring.mk (fun v ↦ if hv : v ∈ S then cS ⟨v, hv⟩ else c' ⟨v, hv⟩)
        fun {u v} huv heq ↦ by
          by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [hu, hv, ↓reduceDIte] at heq
          · exact cS.valid (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) heq
          · exact (Finset.mem_filter.mp (hcS ⟨u, hu⟩)).2 ⟨v, hv⟩ huv heq.symm
          · exact (Finset.mem_filter.mp (hcS ⟨v, hv⟩)).2 ⟨u, hu⟩ huv.symm heq
          · exact c'.valid (show (G.induce Sᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) heq
    have hc_list : c.RespectsList L := fun v ↦ by
      by_cases hv : v ∈ S <;> change (if hv' : v ∈ S then _ else _) ∈ L v <;>
        simp only [hv, ↓reduceDIte]
      · exact (Finset.mem_filter.mp (hcS ⟨v, hv⟩)).1
      · exact hc' ⟨v, hv⟩
    have hc_ind : c.induce Sᶜ = c' := by
      ext u; change (if hv : u.1 ∈ S then _ else _) = c' u; simp [show u.1 ∉ S from u.2]
    have hcomp_self : ∀ z u : V, u ∈ c.kempeComponent a a z → u = z := fun z u hu ↦ by
      obtain ⟨hz', _, ⟨p⟩⟩ := Coloring.mem_kempeComponent_iff.mp hu
      cases p with
      | nil => rfl
      | @cons _ y _ hadj _ =>
        exact (c.valid hadj ((hz'.elim id id).trans (y.2.elim id id).symm)).elim
    refine ⟨c, hc_list, hc_ind,
      ⟨(hc_ind ▸ Coloring.induce_apply (S := Sᶜ) c w) ▸ hw.1,
        by rw [isListValidKempeSwap_iff, Coloring.kempeSwap_self]; exact hc_list⟩,
      fun z u₁ u₂ h₁ h₂ ↦
        by rw [Subtype.ext ((hcomp_self z u₁.1 h₁).trans (hcomp_self z u₂.1 h₂).symm)],
      by rw [Coloring.kempeSwap_self, Coloring.kempeSwap_self, hc_ind]⟩
  · obtain ⟨C₀, hC₀⟩ := exists_induce_isGoodCycle_of_not_isGallaiTree hconn hng
    let C : Set V := Subtype.val '' C₀
    have hCS : C ⊆ S := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2
    have hC : (G.induce C).IsGoodCycle := (isoInduceImage G S C₀).isGoodCycle_iff.mp hC₀
    obtain ⟨c₀, _, hc₀⟩ := extendsVersatile_greedy_to_target Set.Subset.rfl c'
      (extendsVersatile_self hc' hw) (by rw [compl_compl]; exact hconn) (by simpa using hCS)
      (let ⟨z⟩ := hC.connected.nonempty; ⟨z.1, z.2⟩) (fun v hv ↦ hdeg v (by simpa using hv.1))
    obtain ⟨n, hn4, heven, e, hcyc, hcases⟩ := hC.iso_cycleGraph_or_exists_unique_chord
    rcases hcases with ⟨⟨φ⟩⟩ | ⟨u, v, huv, hncyc, hadj, hadj_iff, hdegu, _, hdeg_other⟩
    · exact extendsVersatile_goodCycle_chordless hCS hC (fun z hz ↦ hdeg z (hCS hz)) hab
        c₀ hc₀ hn4 heven φ
    · exact extendsVersatile_goodCycle_chorded hCS hC (fun z hz ↦ hdeg z (hCS hz))
        c₀ hc₀ hn4 e hcyc huv hncyc hadj hadj_iff hdegu hdeg_other

end GoodCycleExtension

/-! ### 4. Concrete `[Nontrivial]` Witness -/

section Witnesses

private def finFiveCyclePlusLeaf : SimpleGraph (Fin 5) where
  Adj i j :=
    (i.val < 4 ∧ j.val < 4 ∧ ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val)) ∨
    (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0)
  symm := ⟨fun i j h ↦ by
    rcases h with ⟨hi, hj, h1 | h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨hj, hi, Or.inr h1⟩, Or.inl ⟨hj, hi, Or.inl h2⟩,
      Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)]⟩
  loopless := ⟨fun i h ↦ by rcases h with ⟨hi, _, h1 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

private instance : DecidableRel finFiveCyclePlusLeaf.Adj := fun i j ↦ by
  dsimp [finFiveCyclePlusLeaf]; infer_instance

/-- Concrete `[Nontrivial]` witness on `Fin 5`: `cycleGraph 4` on `{0, 1, 2, 3}` with an attached
leaf `4` adjacent to `0` satisfies the hypotheses and conclusions of
`SimpleGraph.exists_isVersatileAt_extend_of_not_isGallaiTree`. -/
theorem exists_isVersatileAt_extend_witness_fin_five :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (S : Set (Fin 5))
      (L : Fin 5 → Finset ℕ) (c' : (G.induce Sᶜ).Coloring ℕ) (w : (Sᶜ : Set (Fin 5)))
      (c : G.Coloring ℕ),
      (G.induce S).Connected ∧ ¬ (G.induce S).IsGallaiTree ∧
      (∀ v ∈ S, G.degree v ≤ (L v).card) ∧ c'.RespectsList (L ∘ Subtype.val) ∧
      (G.induce Sᶜ).IsVersatileAt (L ∘ Subtype.val) c' 0 1 w ∧
      c.RespectsList L ∧ c.induce Sᶜ = c' ∧ G.IsVersatileAt L c 0 1 w.1 ∧
      (c.kempeSwap 0 1 w.1).induce Sᶜ = c'.kempeSwap 0 1 w := by
  let G := finFiveCyclePlusLeaf
  let S : Set (Fin 5) := {v | v ≠ 4}
  let L : Fin 5 → Finset ℕ := fun v ↦ if v = 0 then {0, 1, 2} else {0, 1}
  let c' : (G.induce Sᶜ).Coloring ℕ := Coloring.mk (fun _ ↦ 0) fun {u v} huv _ ↦
    huv.ne (Subtype.ext ((not_not.mp u.2).trans (not_not.mp v.2).symm))
  let w : (Sᶜ : Set (Fin 5)) := ⟨4, not_not.mpr rfl⟩
  let φ : G.induce S ≃g cycleGraph 4 :=
    { toFun := fun v ↦ ⟨v.1.val, by have := v.1.isLt; have := v.2; dsimp [S] at this; omega⟩
      invFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp [S, Fin.ext_iff]; omega⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        rw [show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ ↔ G.Adj u v from Iff.rfl, cycleGraph_adj]
        fin_cases u <;> fin_cases v <;>
          first | exact absurd rfl hu | exact absurd rfl hv | (dsimp [G]; decide) }
  have hconn : (G.induce S).Connected := φ.symm.connected_iff.mp connected_cycleGraph_four
  have hng : ¬ (G.induce S).IsGallaiTree := fun h ↦
    not_isGallaiForest_cycleGraph_four (isGallaiTree_iff.mp ((φ.isGallaiTree_iff).mp h)).2
  have hdeg : ∀ v ∈ S, G.degree v ≤ (L v).card := fun v hv ↦ by
    fin_cases v <;> first | exact absurd rfl hv | decide
  have hc' : c'.RespectsList (L ∘ Subtype.val) := fun v ↦ by
    change 0 ∈ L v.1; simp [L, not_not.mp v.2]
  have hw : (G.induce Sᶜ).IsVersatileAt (L ∘ Subtype.val) c' 0 1 w := by
    refine ⟨Or.inl rfl, fun v ↦ ?_⟩
    rw [show v = w from Subtype.ext (not_not.mp v.2),
      c'.kempeSwap_apply_of_mem_left (a := 0) (b := 1)
        (Coloring.mem_kempeComponent_self_iff.mpr (Or.inl rfl)) rfl]
    simp [L, w]
  obtain ⟨c, h1, h2, h3, _, h5⟩ :=
    exists_isVersatileAt_extend_of_not_isGallaiTree hconn hng hdeg hc' hw
  exact ⟨G, inferInstance, S, L, c', w, c, hconn, hng, hdeg, hc', hw, h1, h2, h3, h5⟩

end Witnesses

end SimpleGraph
