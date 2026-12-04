module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import TauCeti.Order.Partition.Finpartition
public import TauCeti.Order.Partition.Pairing

/-!
# Bipartite Color-Alternating Pairings and Factorial Enumeration

This module formalizes color-alternating (bipartite / walled-Brauer) pairings of a finite set
`s : Finset α` with respect to a two-coloring `c : α → Bool`. A partition `P : Finpartition s`
satisfies `P.IsBipartitePairing c` when `P` is a pairing (`#B = 2` for every `B ∈ P.parts`) and
every pair `{x, y} ∈ P.parts` joins elements of opposite colors (`c x ≠ c y`). Such pairings govern
Wick contraction formulas for complex Gaussian variables and the Tannakian representation category
of the unitary group.

## Main declarations

- `Finpartition.IsBipartitePairing`, `Finpartition.isBipartitePairing_def`,
  `Finpartition.isBipartitePairing_iff`, `Finpartition.IsBipartitePairing.isPairing`,
  `Finpartition.IsBipartitePairing.color_ne_of_mem_parts`,
  `Finpartition.IsBipartitePairing.color_ne_of_mem_block`: definition and characterizations of
  color-alternating pairings.
- `Finpartition.IsBipartitePairing.existsUnique_true_partner`,
  `Finpartition.eraseBipartitePairEquiv`: unique opposite-color partner decomposition and pair
  deletion/insertion bijection.
- `Finpartition.card_filter_isBipartitePairing`, `Finpartition.card_subtype_isBipartitePairing`,
  `Finpartition.IsBipartitePairing.card_filter_false_eq_card_filter_true`,
  `Finpartition.not_isBipartitePairing_of_card_filter_ne`: exact factorial count `p!` when the
  two color classes in `s` have equal cardinality `p`, and vanishing (`0`) otherwise.
- `Finpartition.card_filter_isBipartitePairing_fin_four`,
  `Finpartition.exists_isBipartitePairing_fin_four`,
  `Finpartition.forall_not_isBipartitePairing_monochromatic_fin_two`: concrete balanced (`2! = 2`
  on `Fin 4`) and unbalanced (`0` on monochromatic `Fin 2`) witnesses.
-/

public section

open Finset
open scoped Nat

namespace Finpartition

section DefsAndBasic

variable {α : Type*} [DecidableEq α]

/-- A finite partition `P : Finpartition s` is a *bipartite (color-alternating) pairing* with
respect to `c : α → Bool` if `P` is a pairing and every pair block `{x, y} ∈ P.parts` joins
elements of opposite colors (`c x ≠ c y`). -/
def IsBipartitePairing (c : α → Bool) {s : Finset α} (P : Finpartition s) : Prop :=
  P.IsPairing ∧ ∀ ⦃x y : α⦄, {x, y} ∈ P.parts → c x ≠ c y

/-- Definitional formula for `Finpartition.IsBipartitePairing`. -/
theorem isBipartitePairing_def (c : α → Bool) {s : Finset α} (P : Finpartition s) :
    P.IsBipartitePairing c = (P.IsPairing ∧ ∀ ⦃x y : α⦄, {x, y} ∈ P.parts → c x ≠ c y) := by
  rfl

/-- Unfolding equivalence for `Finpartition.IsBipartitePairing`. -/
theorem isBipartitePairing_iff {c : α → Bool} {s : Finset α} {P : Finpartition s} :
    P.IsBipartitePairing c ↔ P.IsPairing ∧ ∀ ⦃x y : α⦄, {x, y} ∈ P.parts → c x ≠ c y := by
  rfl

/-- Decidability of `Finpartition.IsBipartitePairing c P`. -/
instance instDecidablePredIsBipartitePairing (c : α → Bool) (s : Finset α) :
    DecidablePred (fun P : Finpartition s ↦ P.IsBipartitePairing c) := fun P ↦ by
  have hiff : P.IsBipartitePairing c ↔
      P.IsPairing ∧ ∀ B ∈ P.parts, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → c x ≠ c y := by
    rw [isBipartitePairing_iff]
    refine ⟨fun ⟨hP, hcol⟩ ↦ ⟨hP, fun B hB x hx y hy hne ↦ ?_⟩,
      fun ⟨hP, hcol⟩ ↦ ⟨hP, fun x y hxy ↦ ?_⟩⟩
    · have hcard : #B = 2 := isPairing_iff.mp hP B hB
      have hsub : ({x, y} : Finset α) ⊆ B := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz'
        · exact hx
        · exact mem_singleton.mp hz' ▸ hy
      have heq : {x, y} = B := eq_of_subset_of_card_le hsub (by rw [hcard, card_pair hne])
      exact hcol (heq.symm ▸ hB)
    · have hcard : #({x, y} : Finset α) = 2 := isPairing_iff.mp hP {x, y} hxy
      have hne : x ≠ y := by
        rintro rfl
        simp at hcard
      exact hcol {x, y} hxy x (mem_insert_self x {y}) y
        (mem_insert_of_mem (mem_singleton_self y)) hne
  exact decidable_of_iff' _ hiff

/-- Every bipartite pairing is a pairing. -/
theorem IsBipartitePairing.isPairing {c : α → Bool} {s : Finset α} {P : Finpartition s}
    (hP : P.IsBipartitePairing c) : P.IsPairing := by
  exact hP.1

/-- Any pair `{x, y} ∈ P.parts` of a bipartite pairing has `c x ≠ c y`. -/
theorem IsBipartitePairing.color_ne_of_mem_parts {c : α → Bool} {s : Finset α}
    {P : Finpartition s} (hP : P.IsBipartitePairing c) {x y : α} (hxy : {x, y} ∈ P.parts) :
    c x ≠ c y := by
  exact hP.2 hxy

/-- Distinct elements belonging to a common block `B ∈ P.parts` of a bipartite pairing have
opposite colors. -/
theorem IsBipartitePairing.color_ne_of_mem_block {c : α → Bool} {s : Finset α}
    {P : Finpartition s} (hP : P.IsBipartitePairing c) {B : Finset α} (hB : B ∈ P.parts)
    {x y : α} (hxB : x ∈ B) (hyB : y ∈ B) (hne : x ≠ y) : c x ≠ c y := by
  have hcard : #B = 2 := isPairing_iff.mp hP.isPairing B hB
  have hsub : ({x, y} : Finset α) ⊆ B := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz'
    · exact hxB
    · exact mem_singleton.mp hz' ▸ hyB
  have heq : {x, y} = B := eq_of_subset_of_card_le hsub (by rw [hcard, card_pair hne])
  exact hP.color_ne_of_mem_parts (heq.symm ▸ hB)

/-- On the empty finset `∅`, the unique partition `⊥` is a bipartite pairing. -/
@[simp]
theorem isBipartitePairing_empty (c : α → Bool) :
    (⊥ : Finpartition (∅ : Finset α)).IsBipartitePairing c := by
  rw [isBipartitePairing_iff]
  refine ⟨isPairing_iff.mpr ?_, ?_⟩
  · intro B hB
    simp at hB
  · intro x y hxy
    simp at hxy

end DefsAndBasic

section EraseAndInsert

variable {α : Type*} [DecidableEq α] {c : α → Bool}

private lemma sup_parts_erase_pair_aux {s : Finset α} (P : Finpartition s) {x y : α}
    (hxy : {x, y} ∈ P.parts) :
    (P.parts.erase {x, y}).sup id = (s.erase x).erase y := by
  ext z
  simp only [mem_sup, mem_erase, id_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨B, ⟨hBne, hB⟩, hzB⟩
    have hzxy : z ∉ ({x, y} : Finset α) := disjoint_left.1 (P.disjoint hB hxy hBne) hzB
    simp only [mem_insert, mem_singleton, not_or] at hzxy
    exact ⟨hzxy.2, hzxy.1, P.le hB hzB⟩
  · rintro ⟨hzy, hzx, hzs⟩
    obtain ⟨B, hB, hzB⟩ := P.exists_mem hzs
    refine ⟨B, ⟨?_, hB⟩, hzB⟩
    rintro rfl
    simp [hzx, hzy] at hzB

private def erasePairAux {s : Finset α} (P : Finpartition s) {x y : α}
    (hxy : {x, y} ∈ P.parts) : Finpartition ((s.erase x).erase y) :=
  P.ofSubset (erase_subset {x, y} P.parts) (sup_parts_erase_pair_aux P hxy)

private lemma disjoint_erase_erase_pair_aux (s : Finset α) (x y : α) :
    Disjoint ((s.erase x).erase y) {x, y} := by
  rw [disjoint_left]
  intro z hz hxy
  simp only [mem_erase] at hz
  rcases mem_insert.mp hxy with rfl | hzy
  · exact hz.2.1 rfl
  · exact hz.1 (mem_singleton.mp hzy)

private lemma sup_erase_erase_pair_aux {s : Finset α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s.erase x) :
    (s.erase x).erase y ⊔ {x, y} = s := by
  ext z
  simp only [mem_union, mem_erase, mem_insert, mem_singleton]
  refine ⟨?_, fun hzs ↦ ?_⟩
  · rintro (⟨_, _, hzs⟩ | rfl | rfl)
    · exact hzs
    · exact hx
    · exact (mem_erase.mp hy).2
  · by_cases hzx : z = x
    · exact Or.inr (Or.inl hzx)
    · by_cases hzy : z = y
      · exact Or.inr (Or.inr hzy)
      · exact Or.inl ⟨hzy, hzx, hzs⟩

private def insertPairAux {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s.erase x)
    (Q : Finpartition ((s.erase x).erase y)) : Finpartition s :=
  Q.extend (insert_ne_empty x {y}) (disjoint_erase_erase_pair_aux s x y)
    (sup_erase_erase_pair_aux hx hy)

private lemma isBipartitePairing_erasePairAux {s : Finset α} {P : Finpartition s}
    (hP : P.IsBipartitePairing c) {x y : α} (hxy : {x, y} ∈ P.parts) :
    (erasePairAux P hxy).IsBipartitePairing c := by
  rw [isBipartitePairing_iff]
  refine ⟨isPairing_iff.mpr fun B hB ↦ ?_, fun u v huv ↦ ?_⟩
  · change B ∈ P.parts.erase {x, y} at hB
    exact isPairing_iff.mp hP.isPairing B (mem_of_mem_erase hB)
  · change {u, v} ∈ P.parts.erase {x, y} at huv
    exact hP.color_ne_of_mem_parts (mem_of_mem_erase huv)

private lemma isBipartitePairing_insertPairAux {s : Finset α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s.erase x) (hc : c x ≠ c y)
    {Q : Finpartition ((s.erase x).erase y)} (hQ : Q.IsBipartitePairing c) :
    (insertPairAux hx hy Q).IsBipartitePairing c := by
  have hxy_ne : x ≠ y := (ne_of_mem_erase hy).symm
  rw [isBipartitePairing_iff]
  refine ⟨isPairing_iff.mpr fun B hB ↦ ?_, fun u v huv ↦ ?_⟩
  · change B ∈ insert {x, y} Q.parts at hB
    rcases mem_insert.mp hB with rfl | hBQ
    · exact card_pair hxy_ne
    · exact isPairing_iff.mp hQ.isPairing B hBQ
  · change {u, v} ∈ insert {x, y} Q.parts at huv
    rcases mem_insert.mp huv with heq | huv'
    · have hu : u ∈ ({x, y} : Finset α) := heq ▸ mem_insert_self u {v}
      have hv : v ∈ ({x, y} : Finset α) := heq ▸ mem_insert_of_mem (mem_singleton_self v)
      have huv_ne : u ≠ v := by
        rintro rfl
        have hcard := congrArg Finset.card heq
        simp [card_pair hxy_ne] at hcard
      rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
      · exact (huv_ne rfl).elim
      · rw [mem_singleton.mp hv']
        exact hc
      · rw [mem_singleton.mp hu']
        exact hc.symm
      · exact (huv_ne ((mem_singleton.mp hu').trans (mem_singleton.mp hv').symm)).elim
    · exact hQ.color_ne_of_mem_parts huv'

/-- Equivalence between bipartite pairings of `s` containing an opposite-color block `{x, y}` and
bipartite pairings of `(s.erase x).erase y`. -/
def eraseBipartitePairEquiv {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s.erase x)
    (hc : c x ≠ c y) :
    {P : Finpartition s // P.IsBipartitePairing c ∧ {x, y} ∈ P.parts} ≃
      {Q : Finpartition ((s.erase x).erase y) // Q.IsBipartitePairing c} where
  toFun P := ⟨erasePairAux P.1 P.2.2, isBipartitePairing_erasePairAux P.2.1 P.2.2⟩
  invFun Q := ⟨insertPairAux hx hy Q.1, isBipartitePairing_insertPairAux hx hy hc Q.2,
    mem_insert_self {x, y} Q.1.parts⟩
  left_inv P := by
    ext B
    change B ∈ insert {x, y} (P.1.parts.erase {x, y}) ↔ B ∈ P.1.parts
    exact ⟨fun h ↦ (insert_erase P.2.2) ▸ h, fun h ↦ (insert_erase P.2.2).symm ▸ h⟩
  right_inv Q := by
    ext B
    change B ∈ (insert {x, y} Q.1.parts).erase {x, y} ↔ B ∈ Q.1.parts
    have hnot : ({x, y} : Finset α) ∉ Q.1.parts := by
      intro hmem
      have hsub := Q.1.le hmem (mem_insert_self x {y})
      exact (mem_erase.mp (mem_of_mem_erase hsub)).1 rfl
    rw [erase_insert hnot]

/-- In a bipartite pairing `P` of `s`, any `false`-colored element `x ∈ s` has a unique partner
`y ∈ s` colored `true` such that `{x, y} ∈ P.parts`. -/
theorem IsBipartitePairing.existsUnique_true_partner {s : Finset α} {P : Finpartition s}
    (hP : P.IsBipartitePairing c) {x : α} (hx : x ∈ s) (hcx : c x = false) :
    ∃! y, y ∈ s.filter (fun z ↦ c z = true) ∧ {x, y} ∈ P.parts := by
  obtain ⟨y, ⟨hypart, hyx⟩, hyuniq⟩ := hP.isPairing.existsUnique_mem_part_ne hx
  have hpart_mem : P.part x ∈ P.parts := P.part_mem.mpr hx
  have hcard : #(P.part x) = 2 := isPairing_iff.mp hP.isPairing (P.part x) hpart_mem
  have hxpart : x ∈ P.part x := P.mem_part hx
  have hsub : ({x, y} : Finset α) ⊆ P.part x := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz'
    · exact hxpart
    · exact mem_singleton.mp hz' ▸ hypart
  have heq : {x, y} = P.part x := eq_of_subset_of_card_le hsub (by rw [hcard, card_pair hyx.symm])
  have hxy : {x, y} ∈ P.parts := heq.symm ▸ hpart_mem
  have hys : y ∈ s := P.le hpart_mem hypart
  have hcy : c y = true := by
    have hne := hP.color_ne_of_mem_parts hxy
    rw [hcx] at hne
    cases hcy' : c y
    · exact (hne hcy'.symm).elim
    · rfl
  refine ⟨y, ⟨mem_filter.mpr ⟨hys, hcy⟩, hxy⟩, fun z ⟨hzf, hxz⟩ ↦ ?_⟩
  have hcz : c z = true := (mem_filter.mp hzf).2
  have hzx : z ≠ x := by
    rintro rfl
    rw [hcx] at hcz
    exact Bool.false_ne_true hcz
  have hzpart : z ∈ P.part x := by
    rw [P.part_eq_of_mem hxz (mem_insert_self x {z})]
    exact mem_insert_of_mem (mem_singleton_self z)
  exact hyuniq z ⟨hzpart, hzx⟩

end EraseAndInsert

section Enumeration

variable {α : Type*} [DecidableEq α]

private lemma card_filter_erase_erase_false (c : α → Bool) {s : Finset α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (hcx : c x = false) (hcy : c y = true) :
    #(((s.erase x).erase y).filter fun z ↦ c z = false) + 1 =
      #(s.filter fun z ↦ c z = false) := by
  have hy_not : y ∉ (s.erase x).filter (fun z ↦ c z = false) := by
    intro hmem
    have hcy' := (mem_filter.mp hmem).2
    rw [hcy] at hcy'
    exact Bool.false_ne_true hcy'.symm
  have h1 : (((s.erase x).erase y).filter fun z ↦ c z = false) =
      (s.erase x).filter fun z ↦ c z = false := by
    ext z
    simp only [mem_filter, mem_erase]
    refine ⟨fun ⟨⟨_, hzx, hzs⟩, hcz⟩ ↦ ⟨⟨hzx, hzs⟩, hcz⟩,
      fun ⟨⟨hzx, hzs⟩, hcz⟩ ↦ ⟨⟨?_, hzx, hzs⟩, hcz⟩⟩
    rintro rfl
    exact hy_not (mem_filter.mpr ⟨mem_erase.mpr ⟨hzx, hzs⟩, hcz⟩)
  have h2 : (s.erase x).filter (fun z ↦ c z = false) =
      (s.filter fun z ↦ c z = false).erase x := by
    ext z
    simp [mem_filter, mem_erase, and_assoc]
  rw [h1, h2, card_erase_add_one (mem_filter.mpr ⟨hx, hcx⟩)]

private lemma card_filter_erase_erase_true (c : α → Bool) {s : Finset α} {x y : α}
    (_hx : x ∈ s) (hy : y ∈ s) (hcx : c x = false) (hcy : c y = true) :
    #(((s.erase x).erase y).filter fun z ↦ c z = true) + 1 =
      #(s.filter fun z ↦ c z = true) := by
  have h1 : (((s.erase x).erase y).filter fun z ↦ c z = true) =
      (s.filter fun z ↦ c z = true).erase y := by
    ext z
    simp only [mem_filter, mem_erase]
    refine ⟨fun ⟨⟨hzy, _, hzs⟩, hcz⟩ ↦ ⟨hzy, hzs, hcz⟩,
      fun ⟨hzy, hzs, hcz⟩ ↦ ⟨⟨hzy, ?_, hzs⟩, hcz⟩⟩
    rintro rfl
    rw [hcx] at hcz
    exact Bool.false_ne_true hcz
  rw [h1, card_erase_add_one (mem_filter.mpr ⟨hy, hcy⟩)]

private lemma card_bipartite_and_mem_parts (c : α → Bool) {s : Finset α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s.erase x) (hc : c x ≠ c y) :
    #(univ.filter fun P : Finpartition s ↦ P.IsBipartitePairing c ∧ {x, y} ∈ P.parts) =
      #(univ.filter fun Q : Finpartition ((s.erase x).erase y) ↦ Q.IsBipartitePairing c) := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (eraseBipartitePairEquiv hx hy hc)

private lemma card_bipartite_eq_sum_true (c : α → Bool) {s : Finset α} {x : α}
    (hx : x ∈ s) (hcx : c x = false) :
    #(univ.filter fun P : Finpartition s ↦ P.IsBipartitePairing c) =
      ∑ y ∈ s.filter (fun z ↦ c z = true),
        #(univ.filter fun Q : Finpartition ((s.erase x).erase y) ↦ Q.IsBipartitePairing c) := by
  let B := univ.filter fun P : Finpartition s ↦ P.IsBipartitePairing c
  let T := s.filter fun z ↦ c z = true
  have hpart : B = T.biUnion fun y ↦ univ.filter
      (fun P : Finpartition s ↦ P.IsBipartitePairing c ∧ {x, y} ∈ P.parts) := by
    ext P
    simp only [B, T, mem_filter, mem_univ, true_and, mem_biUnion]
    refine ⟨fun hP ↦ ?_, fun ⟨y, _, hP, _⟩ ↦ hP⟩
    obtain ⟨y, ⟨hyT, hxy⟩, _⟩ := hP.existsUnique_true_partner hx hcx
    exact ⟨y, mem_filter.mp hyT, hP, hxy⟩
  have hdisj : (T : Set α).PairwiseDisjoint fun y ↦ univ.filter
      (fun P : Finpartition s ↦ P.IsBipartitePairing c ∧ {x, y} ∈ P.parts) := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Function.onFun, disjoint_left]
    intro P hP₁ hP₂
    rw [mem_filter] at hP₁ hP₂
    obtain ⟨_, _, huniq⟩ := hP₁.2.1.existsUnique_true_partner hx hcx
    have heq₁ := huniq y₁ ⟨hy₁, hP₁.2.2⟩
    have heq₂ := huniq y₂ ⟨hy₂, hP₂.2.2⟩
    exact hne (heq₁.trans heq₂.symm)
  change #B = _
  rw [hpart, card_biUnion hdisj]
  refine sum_congr rfl fun y hyT ↦ ?_
  have hys : y ∈ s := (mem_filter.mp hyT).1
  have hcy : c y = true := (mem_filter.mp hyT).2
  have hyx : y ≠ x := by
    rintro rfl
    rw [hcx] at hcy
    exact Bool.false_ne_true hcy
  have hcy_ne : c x ≠ c y := by
    rw [hcx, hcy]
    exact Bool.false_ne_true
  exact card_bipartite_and_mem_parts c hx (mem_erase.mpr ⟨hyx, hys⟩) hcy_ne

private lemma eq_bot_of_empty (P : Finpartition (∅ : Finset α)) : P = ⊥ := by
  ext B
  refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨z, hz⟩ := P.nonempty_of_mem_parts hB
    exact (notMem_empty z (P.le hB hz)).elim
  · obtain ⟨z, hz⟩ := (⊥ : Finpartition (∅ : Finset α)).nonempty_of_mem_parts hB
    exact (notMem_empty z ((⊥ : Finpartition (∅ : Finset α)).le hB hz)).elim

/-- Exact factorial enumeration of bipartite pairings: for any finite set `s : Finset α` and
coloring `c : α → Bool`, the number of bipartite pairings of `s` equals `p!` when both color
classes in `s` have cardinality `p`, and `0` otherwise. -/
theorem card_filter_isBipartitePairing (c : α → Bool) (s : Finset α) :
    #(univ.filter fun P : Finpartition s ↦ P.IsBipartitePairing c) =
      if #(s.filter fun z ↦ c z = false) = #(s.filter fun z ↦ c z = true) then
        (#(s.filter fun z ↦ c z = false))!
      else 0 := by
  have hmain : ∀ p : ℕ, ∀ s : Finset α, #(s.filter fun z ↦ c z = false) = p →
      #(univ.filter fun P : Finpartition s ↦ P.IsBipartitePairing c) =
        if p = #(s.filter fun z ↦ c z = true) then p ! else 0 := by
    intro p
    induction p with
    | zero =>
      intro s hp
      have hfalse_empty : s.filter (fun z ↦ c z = false) = ∅ := card_eq_zero.mp hp
      by_cases h0 : 0 = #(s.filter fun z ↦ c z = true)
      · have htrue_empty : s.filter (fun z ↦ c z = true) = ∅ := card_eq_zero.mp h0.symm
        have hs_empty : s = ∅ := by
          ext z
          simp only [notMem_empty, iff_false]
          intro hzs
          cases hcz : c z
          · have hmem : z ∈ s.filter (fun w ↦ c w = false) := mem_filter.mpr ⟨hzs, hcz⟩
            rw [hfalse_empty] at hmem
            exact notMem_empty z hmem
          · have hmem : z ∈ s.filter (fun w ↦ c w = true) := mem_filter.mpr ⟨hzs, hcz⟩
            rw [htrue_empty] at hmem
            exact notMem_empty z hmem
        subst hs_empty
        simp only [h0, ↓reduceIte]
        have huniv : (univ.filter fun P : Finpartition (∅ : Finset α) ↦ P.IsBipartitePairing c) =
            {⊥} := by
          ext P
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun _ ↦ eq_bot_of_empty P, fun h ↦ h ▸ isBipartitePairing_empty c⟩
        rw [huniv, card_singleton]
        simp
      · simp only [h0, ↓reduceIte]
        rw [card_eq_zero, filter_eq_empty_iff]
        intro P _ hP
        have htrue_pos : 0 < #(s.filter fun z ↦ c z = true) := Nat.pos_of_ne_zero (Ne.symm h0)
        obtain ⟨y, hy⟩ := card_pos.mp htrue_pos
        have hys : y ∈ s := (mem_filter.mp hy).1
        have hcy : c y = true := (mem_filter.mp hy).2
        obtain ⟨x, ⟨hxpart, hxy_ne⟩, _⟩ := hP.isPairing.existsUnique_mem_part_ne hys
        have hpart_mem : P.part y ∈ P.parts := P.part_mem.mpr hys
        have hcx_ne : c y ≠ c x :=
          hP.color_ne_of_mem_block hpart_mem (P.mem_part hys) hxpart hxy_ne.symm
        rw [hcy] at hcx_ne
        have hcx : c x = false := by
          cases hcx' : c x
          · rfl
          · exact (hcx_ne hcx'.symm).elim
        have hxmem : x ∈ s.filter (fun z ↦ c z = false) :=
          mem_filter.mpr ⟨P.le hpart_mem hxpart, hcx⟩
        rw [hfalse_empty] at hxmem
        exact notMem_empty x hxmem
    | succ p ih =>
      intro s hp
      have hpos_f : 0 < #(s.filter fun z ↦ c z = false) := by omega
      obtain ⟨x, hx⟩ := card_pos.mp hpos_f
      have hxs : x ∈ s := (mem_filter.mp hx).1
      have hcx : c x = false := (mem_filter.mp hx).2
      rw [card_bipartite_eq_sum_true c hxs hcx]
      by_cases hbal : p + 1 = #(s.filter fun z ↦ c z = true)
      · simp only [hbal, ↓reduceIte]
        have hsum :
            (∑ y ∈ s.filter (fun z ↦ c z = true),
                #(univ.filter fun Q : Finpartition ((s.erase x).erase y) ↦
                  Q.IsBipartitePairing c)) =
              ∑ _y ∈ s.filter (fun z ↦ c z = true), p ! := by
          refine sum_congr rfl fun y hy ↦ ?_
          have hys : y ∈ s := (mem_filter.mp hy).1
          have hcy : c y = true := (mem_filter.mp hy).2
          have hfp : #(((s.erase x).erase y).filter fun z ↦ c z = false) = p := by
            have := card_filter_erase_erase_false c hxs hys hcx hcy
            omega
          have htp : p = #(((s.erase x).erase y).filter fun z ↦ c z = true) := by
            have := card_filter_erase_erase_true c hxs hys hcx hcy
            omega
          rw [ih ((s.erase x).erase y) hfp]
          simp only [htp, ↓reduceIte]
        rw [hsum, sum_const, ← hbal, nsmul_eq_mul, Nat.factorial_succ]
        simp
      · simp only [hbal, ↓reduceIte]
        refine sum_eq_zero fun y hy ↦ ?_
        have hys : y ∈ s := (mem_filter.mp hy).1
        have hcy : c y = true := (mem_filter.mp hy).2
        have hfp : #(((s.erase x).erase y).filter fun z ↦ c z = false) = p := by
          have := card_filter_erase_erase_false c hxs hys hcx hcy
          omega
        have htp : p ≠ #(((s.erase x).erase y).filter fun z ↦ c z = true) := by
          have := card_filter_erase_erase_true c hxs hys hcx hcy
          omega
        rw [ih ((s.erase x).erase y) hfp]
        simp only [htp, ↓reduceIte]
  exact hmain _ s rfl

/-- Cardinality of the subtype `{P : Finpartition s // P.IsBipartitePairing c}`. -/
theorem card_subtype_isBipartitePairing (c : α → Bool) (s : Finset α) :
    Fintype.card {P : Finpartition s // P.IsBipartitePairing c} =
      if #(s.filter fun z ↦ c z = false) = #(s.filter fun z ↦ c z = true) then
        (#(s.filter fun z ↦ c z = false))!
      else 0 := by
  rw [Fintype.card_subtype, card_filter_isBipartitePairing]

/-- Every bipartite pairing on `s` forces the `false` and `true` color classes of `s` to have equal
cardinality. -/
theorem IsBipartitePairing.card_filter_false_eq_card_filter_true {c : α → Bool} {s : Finset α}
    {P : Finpartition s} (hP : P.IsBipartitePairing c) :
    #(s.filter fun z ↦ c z = false) = #(s.filter fun z ↦ c z = true) := by
  by_contra hne
  have hmem : P ∈ univ.filter (fun Q : Finpartition s ↦ Q.IsBipartitePairing c) :=
    mem_filter.mpr ⟨mem_univ P, hP⟩
  have hpos : 0 < #(univ.filter fun Q : Finpartition s ↦ Q.IsBipartitePairing c) :=
    card_pos.mpr ⟨P, hmem⟩
  rw [card_filter_isBipartitePairing] at hpos
  simp only [hne, ↓reduceIte] at hpos
  exact lt_irrefl 0 hpos

/-- If the two color classes of `s` have unequal cardinalities, no partition of `s` is a bipartite
pairing. -/
theorem not_isBipartitePairing_of_card_filter_ne {c : α → Bool} {s : Finset α}
    (hne : #(s.filter fun z ↦ c z = false) ≠ #(s.filter fun z ↦ c z = true))
    (P : Finpartition s) :
    ¬ P.IsBipartitePairing c :=
  fun hP ↦ hne hP.card_filter_false_eq_card_filter_true

end Enumeration

section Witnesses

/-- On `Fin 4` colored by parity `fun i ↦ decide (i.val % 2 = 1)`, there are `2! = 2` bipartite
pairings (out of `3` total pairings). -/
theorem card_filter_isBipartitePairing_fin_four :
    #(univ.filter fun P : Finpartition (univ : Finset (Fin 4)) ↦
        P.IsBipartitePairing (fun i : Fin 4 ↦ decide (i.val % 2 = 1))) = 2 := by
  rw [card_filter_isBipartitePairing]
  decide

/-- Concrete existence witness for a bipartite pairing on `Fin 4`. -/
theorem exists_isBipartitePairing_fin_four :
    ∃ P : Finpartition (univ : Finset (Fin 4)),
      P.IsBipartitePairing (fun i : Fin 4 ↦ decide (i.val % 2 = 1)) := by
  have hpos : 0 < #(univ.filter fun P : Finpartition (univ : Finset (Fin 4)) ↦
      P.IsBipartitePairing (fun i : Fin 4 ↦ decide (i.val % 2 = 1))) := by
    rw [card_filter_isBipartitePairing_fin_four]
    omega
  obtain ⟨P, hP⟩ := card_pos.mp hpos
  exact ⟨P, (mem_filter.mp hP).2⟩

/-- On monochromatic `Fin 2` (`c = fun _ ↦ false`), zero bipartite pairings exist. -/
theorem forall_not_isBipartitePairing_monochromatic_fin_two
    (P : Finpartition (univ : Finset (Fin 2))) :
    ¬ P.IsBipartitePairing (fun _ : Fin 2 ↦ false) := by
  refine not_isBipartitePairing_of_card_filter_ne ?_ P
  decide

end Witnesses

end Finpartition
