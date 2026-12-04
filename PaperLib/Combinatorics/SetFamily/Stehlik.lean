module

public import PaperLib.Combinatorics.SetFamily.CriticalCover

import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases

/-!
# Stehlík's Theorem for Critical Covering Families

This module proves **Stehlík's Theorem (2006, dual form)** unconditionally via the
Gallai–Edmonds Structure Theorem (`PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds`):
if `ℋ : Finset (Finset α)` is a critical downward-closed covering family on a finite set `V`
whose pair graph `ℋ.pairGraphOn V` is connected, then for every `z ∈ V`, the deleted ground
set `V.erase z` admits a partition `𝒲 ⊆ ℋ` of cardinality `ℋ.coveringNum V - 1` into sets
each of size at least `2`.

Consequently, `2 * ℋ.coveringNum V ≤ V.card + 1` (equivalently
`2 * ℋ.coveringNum V - 1 ≤ V.card`). This bound is sharp on the 5-cycle covering family
`Finset.cycleFiveCoverFamily` on `Fin 5` (`coveringNum = 3`, `V.card = 5`), and fails when
connectedness of the pair graph is dropped on `Finset.singletonCoverFamilyFin2` on `Fin 2`
(`coveringNum = 2`, `V.card = 2`).

## Main declarations

- `Finset.exists_partition_erase_of_isCriticalCover`: **Stehlík's Theorem (2006, dual form)**.
- `Finset.two_mul_coveringNum_le_card_add_one_of_isCriticalCover`: cardinality bound
  `2 * ℋ.coveringNum V ≤ V.card + 1` for critical down-sets with connected pair graph.
- `Finset.two_mul_coveringNum_sub_one_le_card_of_isCriticalCover`: subtraction form
  `2 * ℋ.coveringNum V - 1 ≤ V.card`.
- `Finset.cycleFiveCoverFamily`, `Finset.isCriticalCover_sharp_cycleFive`: sharpness witness on
  `Fin 5` achieving `2 * 3 = 5 + 1`.
- `Finset.isCriticalCover_disconnected_counterexample`: hypothesis-sharpness witness on `Fin 2`
  showing connectedness of `ℋ.pairGraphOn V` is essential.
-/

namespace Finset

section Stehlik

open SimpleGraph

variable {α : Type*}

private def matchPart [DecidableEq α] (m : α → Option α) (v : α) : Finset α :=
  match m v with | none => {v} | some w => {v, w}

private def matchSets [DecidableEq α] (S : Finset α) (m : α → Option α) :
    Finset (Finset α) :=
  S.image (matchPart m)

private lemma matchSets_props [DecidableEq α] {ℋ : Finset (Finset α)} {V W S : Finset α}
    (hcrit : ℋ.IsCriticalCover V) (hWV : W ⊆ V) (hSW : S ⊆ W)
    {m : α → Option α} (hm : ℋ.pairGraph.IsMatchOn W m)
    (hclosed : ∀ x ∈ S, ∀ y, m x = some y → y ∈ S) :
    matchSets S m ⊆ ℋ ∧ (∀ P ∈ matchSets S m, P.Nonempty) ∧
    (matchSets S m : Set (Finset α)).PairwiseDisjoint id ∧ (matchSets S m).biUnion id = S ∧
    2 * (matchSets S m).card = matchedOn S m + 2 * unmatchedOn S m ∧
    ((matchSets S m).filter fun P ↦ P.card = 1).card = unmatchedOn S m := by
  have hsub : matchSets S m ⊆ ℋ := fun P hP ↦ by
    obtain ⟨x, hxS, rfl⟩ := mem_image.mp hP
    cases hmx : m x with
    | none => simpa [matchPart, hmx] using hcrit.singleton_mem (hWV (hSW hxS))
    | some y => simpa [matchPart, hmx] using ((pairGraph_adj ℋ x y).mp (hm.1 x y hmx).2.2).2
  have hne : ∀ P ∈ matchSets S m, P.Nonempty := fun P hP ↦ by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hP; cases hmx : m x <;> simp [matchPart, hmx]
  have hmem_part : ∀ x ∈ S, ∀ z, z ∈ matchPart m x → matchPart m z = matchPart m x := by
    intro x _ z hz; cases hmx : m x with
    | none => simp only [matchPart, hmx, mem_singleton] at hz; subst hz; rfl
    | some y =>
      simp only [matchPart, hmx, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · rfl
      · simp [matchPart, hmx, hm.2 x z hmx, pair_comm]
  have hdisj : (matchSets S m : Set (Finset α)).PairwiseDisjoint id := by
    intro P₁ hP₁ P₂ hP₂ hneP
    obtain ⟨x₁, hx₁, rfl⟩ := mem_image.mp hP₁
    obtain ⟨x₂, hx₂, rfl⟩ := mem_image.mp hP₂
    exact Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
      hneP ((hmem_part x₁ hx₁ z hz₁).symm.trans (hmem_part x₂ hx₂ z hz₂))
  have hunion : (matchSets S m).biUnion id = S := by
    ext z; simp only [mem_biUnion, id_eq, matchSets, mem_image]
    refine ⟨?_, fun hz ↦
      ⟨matchPart m z, ⟨z, hz, rfl⟩, by cases h : m z <;> simp [matchPart, h]⟩⟩
    rintro ⟨_, ⟨x, hxS, rfl⟩, hz⟩; cases hmx : m x with
    | none => simp only [matchPart, hmx, mem_singleton] at hz; exact hz ▸ hxS
    | some y =>
      simp only [matchPart, hmx, mem_insert, mem_singleton] at hz
      exact hz.elim (· ▸ hxS) (· ▸ hclosed x hxS y hmx)
  let M := S.filter fun x ↦ (m x).isSome
  let U := S.filter fun x ↦ m x = none
  have hsplit : matchSets S m = M.image (matchPart m) ∪ U.image (matchPart m) := by
    rw [matchSets, ← image_union]; congr 1; ext x
    simp only [mem_union, M, U, mem_filter]; cases m x <;> simp
  have hdisjMU : Disjoint (M.image (matchPart m)) (U.image (matchPart m)) :=
    Finset.disjoint_left.mpr fun _ hz1 hz2 ↦ by
      obtain ⟨u, huM, rfl⟩ := mem_image.mp hz1; obtain ⟨v, hvU, hvEq⟩ := mem_image.mp hz2
      obtain ⟨w, huw⟩ := Option.isSome_iff_exists.mp (mem_filter.mp huM).2
      have hc := congrArg card hvEq
      simp only [matchPart, huw, (mem_filter.mp hvU).2, card_singleton,
        card_pair (ℋ.pairGraph.ne_of_adj (hm.1 u w huw).2.2)] at hc; omega
  have hUcard : (U.image (matchPart m)).card = unmatchedOn S m :=
    card_image_of_injOn fun x hx y hy heq ↦ by
      simpa [matchPart, (mem_filter.mp hx).2, (mem_filter.mp hy).2] using heq
  have hMcard : 2 * (M.image (matchPart m)).card = matchedOn S m := by
    have hfib : ∀ e ∈ M.image (matchPart m),
        (M.filter fun x ↦ matchPart m x = e).card = 2 := by
      intro e he; obtain ⟨u, huM, rfl⟩ := mem_image.mp he
      obtain ⟨huS, hmu⟩ := mem_filter.mp huM
      obtain ⟨v, huv⟩ := Option.isSome_iff_exists.mp hmu
      have hvu := hm.2 u v huv; have hvS := hclosed u huS v huv
      have hset : M.filter (fun x ↦ matchPart m x = matchPart m u) = {u, v} := by
        ext x; simp only [mem_filter, mem_insert, mem_singleton, matchPart, huv]
        refine ⟨fun ⟨hxM, hgx⟩ ↦ ?_, ?_⟩
        · obtain ⟨w, hxw⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hxM).2
          have hx : x ∈ ({u, v} : Finset α) := by rw [← hgx, hxw]; exact mem_insert_self x _
          exact (mem_insert.mp hx).imp id mem_singleton.mp
        · rintro (rfl | rfl)
          · exact ⟨huM, by simp [huv]⟩
          · exact ⟨mem_filter.mpr ⟨hvS, by simp [hvu]⟩, by simp [hvu, pair_comm]⟩
      rw [hset, card_pair (ℋ.pairGraph.ne_of_adj (hm.1 u v huv).2.2)]
    have hsum := card_eq_sum_card_fiberwise (f := matchPart m) (s := M)
      (t := M.image (matchPart m)) fun x hx ↦ mem_image_of_mem _ hx
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm] at hsum; exact hsum.symm
  have hsings : ((matchSets S m).filter fun P ↦ P.card = 1) = U.image (matchPart m) := by
    ext P; simp only [mem_filter, matchSets, mem_image, U]
    refine ⟨?_, fun ⟨x, ⟨hxS, hmx⟩, hP⟩ ↦
      ⟨⟨x, hxS, hP⟩, by simp [← hP, matchPart, hmx]⟩⟩
    rintro ⟨⟨x, hxS, rfl⟩, hP1⟩; cases hmx : m x with
    | none => exact ⟨x, ⟨hxS, hmx⟩, rfl⟩
    | some y =>
      simp only [matchPart, hmx, card_pair (ℋ.pairGraph.ne_of_adj (hm.1 x y hmx).2.2)] at hP1
      omega
  refine ⟨hsub, hne, hdisj, hunion, ?_, hsings ▸ hUcard⟩
  rw [hsplit, card_union_of_disjoint hdisjMU, hUcard]; omega

private lemma stehlik_base_matching [DecidableEq α] {ℋ : Finset (Finset α)} {V : Finset α}
    (hcrit : ℋ.IsCriticalCover V) {z : α} (hz : z ∈ V)
    {𝒞₀ : Finset (Finset α)} (h𝒞₀_sub : 𝒞₀ ⊆ ℋ)
    (h𝒞₀_card : 𝒞₀.card + 1 = ℋ.coveringNum V)
    (h𝒞₀_ne : ∀ Q ∈ 𝒞₀, Q.Nonempty)
    (h𝒞₀_disj : (𝒞₀ : Set (Finset α)).PairwiseDisjoint id)
    (h𝒞₀_un : 𝒞₀.biUnion id = V.erase z) :
    let I₃ := 𝒞₀.filter fun Q ↦ 3 ≤ Q.card
    let I₁ := 𝒞₀.filter fun Q ↦ Q.card = 1
    let W := (V.erase z) \ I₃.biUnion id
    ∃ m₀ : α → Option α,
      ℋ.pairGraph.IsMatchOn W m₀ ∧ unmatchedOn W m₀ = I₁.card ∧
      I₃.card + (matchSets W m₀).card = 𝒞₀.card ∧
      matchedOn W m₀ = ℋ.pairGraph.maxMatchedOn W := by
  classical
  intro I₃ I₁ W; let I₂ := 𝒞₀.filter fun Q ↦ Q.card = 2
  have hI12 : Disjoint I₁ I₂ := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hI13 : Disjoint I₁ I₃ := disjoint_filter.mpr fun _ _ h1 h3 ↦ by omega
  have hI23 : Disjoint I₂ I₃ := disjoint_filter.mpr fun _ _ h2 h3 ↦ by omega
  have hI_un : I₁ ∪ I₂ ∪ I₃ = 𝒞₀ := by
    ext Q; simp only [mem_union, I₁, I₂, I₃, mem_filter]
    refine ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun hQ ↦ ?_⟩
    have := (h𝒞₀_ne Q hQ).card_pos
    exact if h1 : Q.card = 1 then Or.inl (Or.inl ⟨hQ, h1⟩)
      else if h2 : Q.card = 2 then Or.inl (Or.inr ⟨hQ, h2⟩) else Or.inr ⟨hQ, by omega⟩
  have hI_card : I₁.card + I₂.card + I₃.card = 𝒞₀.card := by
    rw [← card_union_of_disjoint hI12,
      ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hI13, hI23⟩), hI_un]
  have hW_eq : W = (I₁ ∪ I₂).biUnion id := by
    ext v; simp only [W, mem_sdiff, ← h𝒞₀_un, mem_biUnion, id_eq, mem_union]
    refine ⟨fun ⟨⟨Q, hQ, hvQ⟩, hnot3⟩ ↦ ?_, fun ⟨Q, hQ12, hvQ⟩ ↦ ?_⟩
    · exact (mem_union.mp (hI_un.symm ▸ hQ)).elim (fun h12 ↦ ⟨Q, mem_union.mp h12, hvQ⟩)
        (fun h3 ↦ (hnot3 ⟨Q, h3, hvQ⟩).elim)
    · have hQ𝒞 : Q ∈ 𝒞₀ :=
        hQ12.elim (fun h ↦ (mem_filter.mp h).1) (fun h ↦ (mem_filter.mp h).1)
      refine ⟨⟨Q, hQ𝒞, hvQ⟩, fun ⟨R, hR3, hvR⟩ ↦ ?_⟩
      have hQR : Q = R := by_contra fun hne ↦
        Finset.disjoint_left.mp (h𝒞₀_disj hQ𝒞 (mem_filter.mp hR3).1 hne) hvQ hvR
      subst hQR
      exact hQ12.elim (Finset.disjoint_left.mp hI13 · hR3) (Finset.disjoint_left.mp hI23 · hR3)
  have hdisj_sub : ∀ {I : Finset (Finset α)}, I ⊆ 𝒞₀ →
      (I : Set (Finset α)).PairwiseDisjoint id :=
    fun hI Q₁ hQ₁ Q₂ hQ₂ hne ↦ h𝒞₀_disj (hI hQ₁) (hI hQ₂) hne
  have hW_card : W.card = I₁.card + 2 * I₂.card := by
    have hdisjW : Disjoint (I₁.biUnion id) (I₂.biUnion id) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        obtain ⟨Q₁, hQ₁, hxQ₁⟩ := mem_biUnion.mp hx1
        obtain ⟨Q₂, hQ₂, hxQ₂⟩ := mem_biUnion.mp hx2
        exact Finset.disjoint_left.mp (h𝒞₀_disj (mem_filter.mp hQ₁).1 (mem_filter.mp hQ₂).1
          fun h ↦ Finset.disjoint_left.mp hI12 hQ₁ (h ▸ hQ₂)) hxQ₁ hxQ₂
    rw [hW_eq, union_biUnion, card_union_of_disjoint hdisjW,
      card_biUnion (hdisj_sub (filter_subset _ _)), card_biUnion (hdisj_sub (filter_subset _ _))]
    have h1 : ∑ Q ∈ I₁, Q.card = I₁.card := by
      simpa using sum_congr rfl (s₁ := I₁) (g := fun _ ↦ 1) fun Q hQ ↦ (mem_filter.mp hQ).2
    have h2 : ∑ Q ∈ I₂, Q.card = 2 * I₂.card := by
      simpa [mul_comm] using
        sum_congr rfl (s₁ := I₂) (g := fun _ ↦ 2) fun Q hQ ↦ (mem_filter.mp hQ).2
    simpa [id_eq] using congrArg₂ (· + ·) h1 h2
  let m₀ : α → Option α := fun v ↦
    if h : ∃ Q ∈ I₂, v ∈ Q then
      some (card_eq_one.mp (show (h.choose.erase v).card = 1 by
        rw [card_erase_of_mem h.choose_spec.2, (mem_filter.mp h.choose_spec.1).2])).choose
    else none
  have hm₀_spec : ∀ u v, m₀ u = some v → ∃ Q ∈ I₂, u ≠ v ∧ Q = {u, v} := by
    intro u v huv; by_cases h : ∃ Q ∈ I₂, u ∈ Q
    · simp only [m₀, h, ↓reduceDIte, Option.some.injEq] at huv
      have huQ := h.choose_spec.2
      have hsp := (card_eq_one.mp (by rw [card_erase_of_mem huQ,
        (mem_filter.mp h.choose_spec.1).2] : (h.choose.erase u).card = 1)).choose_spec
      rw [huv] at hsp
      exact ⟨h.choose, h.choose_spec.1, (mem_erase.mp (hsp ▸ mem_singleton_self v)).1.symm,
        by rw [← insert_erase huQ, hsp]⟩
    · simp only [m₀, h, ↓reduceDIte] at huv; cases huv
  have hm₀ : ℋ.pairGraph.IsMatchOn W m₀ := by
    refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
    · obtain ⟨Q, hQI₂, hne, hQeq⟩ := hm₀_spec u v huv
      exact ⟨hW_eq ▸ mem_biUnion.mpr
          ⟨Q, mem_union_right _ hQI₂, hQeq ▸ mem_insert_self u _⟩,
        hW_eq ▸ mem_biUnion.mpr
          ⟨Q, mem_union_right _ hQI₂, hQeq ▸ mem_insert_of_mem (mem_singleton_self v)⟩,
        (pairGraph_adj ℋ u v).mpr ⟨hne, hQeq ▸ h𝒞₀_sub (mem_filter.mp hQI₂).1⟩⟩
    · obtain ⟨Q, hQI₂, hne, hQeq⟩ := hm₀_spec u v huv
      have hv_ex : ∃ R ∈ I₂, v ∈ R :=
        ⟨Q, hQI₂, hQeq ▸ mem_insert_of_mem (mem_singleton_self v)⟩
      have hchoose : hv_ex.choose = Q := by_contra fun hneQ ↦
        Finset.disjoint_left.mp
          (h𝒞₀_disj (mem_filter.mp hv_ex.choose_spec.1).1 (mem_filter.mp hQI₂).1 hneQ)
          hv_ex.choose_spec.2 (hQeq ▸ mem_insert_of_mem (mem_singleton_self v))
      have her : hv_ex.choose.erase v = {u} := by
        rw [hchoose, hQeq]; ext x; simp only [mem_erase, mem_insert, mem_singleton]
        exact ⟨fun ⟨hxv, h⟩ ↦ h.resolve_right hxv, fun h ↦ ⟨h ▸ hne, Or.inl h⟩⟩
      simp only [m₀, hv_ex, ↓reduceDIte, Option.some.injEq]
      exact singleton_injective
        ((card_eq_one.mp (by rw [her, card_singleton])).choose_spec.symm.trans her)
  have hm₀_unm : unmatchedOn W m₀ = I₁.card := by
    have hfilt : W.filter (fun v ↦ m₀ v = none) = I₁.biUnion id := by
      ext v; simp only [mem_filter, hW_eq, mem_biUnion, id_eq, mem_union]
      refine ⟨fun ⟨⟨Q, hQ12, hvQ⟩, hmv⟩ ↦ hQ12.elim (⟨Q, ·, hvQ⟩) fun h2 ↦ by
        have hex : ∃ R ∈ I₂, v ∈ R := ⟨Q, h2, hvQ⟩; simp [m₀, hex] at hmv,
        fun ⟨Q, hQ1, hvQ⟩ ↦ ⟨⟨Q, Or.inl hQ1, hvQ⟩, ?_⟩⟩
      have hnot2 : ¬ ∃ R ∈ I₂, v ∈ R := fun ⟨R, hR2, hvR⟩ ↦ by
        have hQR : Q = R := by_contra fun hne ↦ Finset.disjoint_left.mp
          (h𝒞₀_disj (mem_filter.mp hQ1).1 (mem_filter.mp hR2).1 hne) hvQ hvR
        exact Finset.disjoint_left.mp hI12 hQ1 (hQR ▸ hR2)
      simp [m₀, hnot2]
    rw [unmatchedOn_def, hfilt, card_biUnion (hdisj_sub (filter_subset _ _))]
    simpa [id_eq] using
      sum_congr rfl (s₁ := I₁) (g := fun _ ↦ 1) fun Q hQ ↦ (mem_filter.mp hQ).2
  have hWV : W ⊆ V := Subset.trans sdiff_subset (erase_subset z V)
  have hcard0 :=
    (matchSets_props hcrit hWV Subset.rfl hm₀ (fun _ _ _ h ↦ (hm₀.1 _ _ h).2.1)).2.2.2.2.1
  have hadd0 := matchedOn_add_unmatchedOn W m₀
  have hm₀_max : matchedOn W m₀ = ℋ.pairGraph.maxMatchedOn W := by
    refine le_antisymm (matchedOn_le_maxMatchedOn hm₀) ?_
    obtain ⟨m, hm, hmmax⟩ := ℋ.pairGraph.exists_isMatchOn_maxMatchedOn W
    obtain ⟨hms_sub, _, _, hms_un, hms_card, _⟩ :=
      matchSets_props hcrit hWV Subset.rfl hm (fun _ _ _ h ↦ (hm.1 _ _ h).2.1)
    have hcov : (ℋ.inducedFamily (V.erase z)).IsFamilyCover (V.erase z)
        (I₃ ∪ matchSets W m) :=
      (isFamilyCover_iff_biUnion _ _ _).mpr ⟨union_subset
        (fun Q hQ ↦ mem_inducedFamily.mpr ⟨h𝒞₀_sub (mem_filter.mp hQ).1,
          h𝒞₀_un ▸ subset_biUnion_of_mem id (mem_filter.mp hQ).1⟩)
        (fun P hP ↦ mem_inducedFamily.mpr ⟨hms_sub hP,
          (hms_un ▸ subset_biUnion_of_mem id hP).trans sdiff_subset⟩),
        by rw [union_biUnion, hms_un, union_sdiff_self_eq_union]; exact subset_union_right⟩
    have := ((isCriticalCover_iff ℋ V).mp hcrit).2.2.2 z hz; have := coveringNum_le_card hcov
    have := card_union_le I₃ (matchSets W m); have := matchedOn_add_unmatchedOn W m; omega
  exact ⟨m₀, hm₀, hm₀_unm, by omega, hm₀_max⟩

/-- **Stehlík's Theorem (2006, dual form)**: if `ℋ` is a critical downward-closed covering
family on `V` whose pair graph `ℋ.pairGraphOn V` is connected, then for every `z ∈ V` there
exists a partition `𝒲 ⊆ ℋ` of `V.erase z` into `ℋ.coveringNum V - 1` sets, each of size at
least `2`. -/
public theorem exists_partition_erase_of_isCriticalCover [DecidableEq α]
    {ℋ : Finset (Finset α)} {V : Finset α}
    (hcrit : ℋ.IsCriticalCover V) (hconn : (ℋ.pairGraphOn V).Connected)
    {z : α} (hz : z ∈ V) :
    ∃ 𝒲 : Finset (Finset α),
      𝒲 ⊆ ℋ ∧ 𝒲.card + 1 = ℋ.coveringNum V ∧ (∀ W ∈ 𝒲, 2 ≤ W.card) ∧
      (𝒲 : Set (Finset α)).PairwiseDisjoint id ∧ 𝒲.biUnion id = V.erase z := by
  classical
  set t := ℋ.coveringNum V with ht_def
  have hcrit_iff := (isCriticalCover_iff ℋ V).mp hcrit
  have ht_pos : 1 ≤ t := coveringNum_pos_of_nonempty hcrit_iff.2.2.1 ⟨z, hz⟩
  have hcov_er : ∀ v ∈ V, (ℋ.inducedFamily (V.erase v)).IsCoveredBy (V.erase v) :=
    fun v _ x hx ↦ ⟨{x}, mem_inducedFamily.mpr
      ⟨hcrit.singleton_mem (mem_of_mem_erase hx), singleton_subset_iff.mpr hx⟩,
      mem_singleton_self x⟩
  by_cases ht1 : t = 1
  · have hzero : (ℋ.inducedFamily (V.erase z)).coveringNum (V.erase z) = 0 := by
      have := hcrit_iff.2.2.2 z hz; omega
    exact ⟨∅, empty_subset _, by simp [ht1], by simp, by simp,
      by simp [(coveringNum_eq_zero_iff (hcov_er z hz)).mp hzero]⟩
  have ht2 : 2 ≤ t := by omega
  let IsGoodPart (𝒞 : Finset (Finset α)) : Prop :=
    𝒞 ⊆ ℋ ∧ 𝒞.card + 1 = t ∧ (∀ Q ∈ 𝒞, Q.Nonempty) ∧
    (𝒞 : Set (Finset α)).PairwiseDisjoint id ∧ 𝒞.biUnion id = V.erase z
  have hex_good : ∃ s : ℕ, ∃ 𝒞,
      IsGoodPart 𝒞 ∧ (𝒞.filter fun Q ↦ Q.card = 1).card = s := by
    obtain ⟨𝒞, hsub, hcard, hne, hdisj, hun⟩ :=
      exists_partition_card_eq_coveringNum (isLowerSet_inducedFamily hcrit_iff.1) (hcov_er z hz)
    have := hcrit_iff.2.2.2 z hz
    exact ⟨_, 𝒞,
      ⟨hsub.trans (inducedFamily_subset ℋ _), by omega, hne, hdisj, hun⟩, rfl⟩
  let s₀ := Nat.find hex_good
  obtain ⟨𝒞₀, h𝒞₀_good, hs₀_eq⟩ := Nat.find_spec hex_good
  obtain ⟨h𝒞₀_sub, h𝒞₀_card, h𝒞₀_ne, h𝒞₀_disj, h𝒞₀_un⟩ := h𝒞₀_good
  by_cases hs₀0 : s₀ = 0
  · exact ⟨𝒞₀, h𝒞₀_sub, h𝒞₀_card, fun Q hQ ↦ by
      have := (h𝒞₀_ne Q hQ).card_pos
      have : Q.card ≠ 1 := fun h1 ↦ notMem_empty Q
        ((card_eq_zero.mp (hs₀_eq.trans hs₀0)) ▸ mem_filter.mpr ⟨hQ, h1⟩)
      omega, h𝒞₀_disj, h𝒞₀_un⟩
  exfalso; have hs₀_pos : 1 ≤ s₀ := Nat.pos_of_ne_zero hs₀0
  set I₃ := 𝒞₀.filter fun Q ↦ 3 ≤ Q.card
  set U := I₃.biUnion id; set W := (V.erase z) \ U
  have hU_sub : U ⊆ V.erase z :=
    h𝒞₀_un ▸ biUnion_subset_biUnion_of_subset_left id (filter_subset _ _)
  have hWV : W ⊆ V := Subset.trans sdiff_subset (erase_subset z V)
  have hdisj_UW : Disjoint U W := disjoint_sdiff
  have hunion_UW : U ∪ W = V.erase z := union_sdiff_of_subset hU_sub
  obtain ⟨m₀, (hm₀ : ℋ.pairGraph.IsMatchOn W m₀),
      (hm₀_unm_raw : unmatchedOn W m₀ = (𝒞₀.filter fun Q ↦ Q.card = 1).card),
      (hm₀_card : I₃.card + (matchSets W m₀).card = 𝒞₀.card),
      (hm₀_max : matchedOn W m₀ = ℋ.pairGraph.maxMatchedOn W)⟩ :=
    stehlik_base_matching hcrit hz h𝒞₀_sub h𝒞₀_card h𝒞₀_ne h𝒞₀_disj h𝒞₀_un
  have hm₀_unm : unmatchedOn W m₀ = s₀ := hm₀_unm_raw.trans hs₀_eq
  set G := ℋ.pairGraph; set D := G.gallaiEdmondsD W
  set A := G.gallaiEdmondsA W; set comps := G.gallaiEdmondsComps W
  obtain ⟨_, (hGE_form : W.card + A.card = G.maxMatchedOn W + comps.card)⟩ :=
    G.gallai_edmonds_structure W
  obtain ⟨hCbasic, hCclosed, hCdisj, (hCun : comps.biUnion id = D)⟩ :=
    G.gallaiEdmondsComps_props W
  have hcomps_card : comps.card = s₀ + A.card := by
    have := matchedOn_add_unmatchedOn W m₀; omega
  have hmatch_card : ∀ m : α → Option α,
      G.IsMatchOn W m → matchedOn W m = G.maxMatchedOn W →
      unmatchedOn W m = s₀ ∧ I₃.card + (matchSets W m).card = t - 1 := fun m hm hmax ↦ by
    have hms :=
      (matchSets_props hcrit hWV Subset.rfl hm (fun _ _ _ h ↦ (hm.1 _ _ h).2.1)).2.2.2.2.1
    have hms0 :=
      (matchSets_props hcrit hWV Subset.rfl hm₀ (fun _ _ _ h ↦ (hm₀.1 _ _ h).2.1)).2.2.2.2.1
    have := matchedOn_add_unmatchedOn W m; have := matchedOn_add_unmatchedOn W m₀; omega
  -- No G-edge between D and U
  have hno_DU : ∀ x ∈ D, ∀ u ∈ U, ¬ G.Adj x u := fun x hxD u huU hadj ↦ by
    obtain ⟨hxW, m, hm, hmmax, hmx⟩ := mem_gallaiEdmondsD.mp hxD
    obtain ⟨Q, hQI₃, huQ⟩ := mem_biUnion.mp huU; simp only [id_eq] at huQ
    have hQ𝒞 := (mem_filter.mp hQI₃).1; have hQ3 := (mem_filter.mp hQI₃).2
    obtain ⟨hm_unm, hm_tot⟩ := hmatch_card m hm hmmax
    obtain ⟨hms_sub, hms_ne, hms_disj, hms_un, _, hms_sings⟩ :=
      matchSets_props hcrit hWV Subset.rfl hm (fun _ _ _ h ↦ (hm.1 _ _ h).2.1)
    have hx_in_ms : ({x} : Finset α) ∈ matchSets W m :=
      mem_image.mpr ⟨x, hxW, by simp [matchPart, hmx]⟩
    let ℛ := (I₃.erase Q) ∪ ((matchSets W m).erase {x})
    let 𝒞' := insert {x, u} (insert (Q.erase u) ℛ)
    have hQer_card : 2 ≤ (Q.erase u).card := by rw [card_erase_of_mem huQ]; omega
    have hpair_card : ({x, u} : Finset α).card = 2 := card_pair (G.ne_of_adj hadj)
    have hdisj_I₃_ms : ∀ R₁ ∈ I₃, ∀ R₂ ∈ matchSets W m, Disjoint R₁ R₂ :=
      fun R₁ h1 R₂ h2 ↦ Finset.disjoint_left.mpr fun y hy1 hy2 ↦
        Finset.disjoint_left.mp hdisj_UW (mem_biUnion.mpr ⟨R₁, h1, hy1⟩)
          (hms_un ▸ mem_biUnion.mpr ⟨R₂, h2, hy2⟩)
    have hℛ_disj : Disjoint (I₃.erase Q) ((matchSets W m).erase {x}) :=
      Finset.disjoint_left.mpr fun R h1 h2 ↦ by
        obtain ⟨y, hyR⟩ := hms_ne R (mem_of_mem_erase h2)
        exact Finset.disjoint_left.mp
          (hdisj_I₃_ms R (mem_of_mem_erase h1) R (mem_of_mem_erase h2)) hyR hyR
    have hℛ_pw : (ℛ : Set (Finset α)).PairwiseDisjoint id := by
      intro R₁ hR₁ R₂ hR₂ hne
      rcases mem_union.mp hR₁ with h1 | h1 <;> rcases mem_union.mp hR₂ with h2 | h2
      · exact h𝒞₀_disj (mem_filter.mp (mem_of_mem_erase h1)).1
          (mem_filter.mp (mem_of_mem_erase h2)).1 hne
      · exact hdisj_I₃_ms R₁ (mem_of_mem_erase h1) R₂ (mem_of_mem_erase h2)
      · exact (hdisj_I₃_ms R₂ (mem_of_mem_erase h2) R₁ (mem_of_mem_erase h1)).symm
      · exact hms_disj (mem_of_mem_erase h1) (mem_of_mem_erase h2) hne
    have hdisj_Qer_ℛ : ∀ R ∈ ℛ, Disjoint (Q.erase u) R := fun R hR ↦
      (mem_union.mp hR).elim
        (fun h1 ↦ (h𝒞₀_disj hQ𝒞 (mem_filter.mp (mem_of_mem_erase h1)).1
          (mem_erase.mp h1).1.symm).mono_left (erase_subset u Q))
        (fun h2 ↦ (hdisj_I₃_ms Q hQI₃ R (mem_of_mem_erase h2)).mono_left (erase_subset u Q))
    have hdisj_pair_Qer : Disjoint ({x, u} : Finset α) (Q.erase u) :=
      Finset.disjoint_left.mpr fun y hy1 hy2 ↦ (mem_insert.mp hy1).elim
        (fun h ↦ Finset.disjoint_left.mp hdisj_UW
          (mem_biUnion.mpr ⟨Q, hQI₃, mem_of_mem_erase hy2⟩) (h ▸ hxW))
        (fun hyu ↦ (mem_erase.mp hy2).1 (mem_singleton.mp hyu))
    have hdisj_pair_ℛ : ∀ R ∈ ℛ, Disjoint ({x, u} : Finset α) R := fun R hR ↦
      Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
        rcases mem_union.mp hR with h1 | h2 <;> rcases mem_insert.mp hy1 with rfl | hyu
        · exact Finset.disjoint_left.mp hdisj_UW
            (mem_biUnion.mpr ⟨R, mem_of_mem_erase h1, hy2⟩) hxW
        · exact Finset.disjoint_left.mp
            (h𝒞₀_disj hQ𝒞 (mem_filter.mp (mem_of_mem_erase h1)).1 (mem_erase.mp h1).1.symm)
            ((mem_singleton.mp hyu) ▸ huQ) hy2
        · exact Finset.disjoint_left.mp
            (hms_disj hx_in_ms (mem_of_mem_erase h2) (mem_erase.mp h2).1.symm)
            (mem_singleton_self y) hy2
        · exact Finset.disjoint_left.mp hdisj_UW ((mem_singleton.mp hyu) ▸ huU)
            (hms_un ▸ mem_biUnion.mpr ⟨R, mem_of_mem_erase h2, hy2⟩)
    have hQer_not_ℛ : Q.erase u ∉ ℛ := fun h ↦ by
      obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (Q.erase u).card)
      exact Finset.disjoint_left.mp (hdisj_Qer_ℛ _ h) hy hy
    have hpair_not : ({x, u} : Finset α) ∉ insert (Q.erase u) ℛ := fun h ↦
      (mem_insert.mp h).elim
        (fun heq ↦ Finset.disjoint_left.mp hdisj_pair_Qer (mem_insert_self x _)
          (heq ▸ mem_insert_self x _))
        (fun hℛ ↦ Finset.disjoint_left.mp (hdisj_pair_ℛ _ hℛ)
          (mem_insert_self x _) (mem_insert_self x _))
    have h𝒞'_card : 𝒞'.card + 1 = t := by
      have hcard_ℛ : ℛ.card = I₃.card - 1 + ((matchSets W m).card - 1) := by
        rw [card_union_of_disjoint hℛ_disj, card_erase_of_mem hQI₃, card_erase_of_mem hx_in_ms]
      have := card_pos.mpr ⟨Q, hQI₃⟩; have := card_pos.mpr ⟨{x}, hx_in_ms⟩
      rw [show 𝒞'.card = ℛ.card + 2 by
        rw [card_insert_of_notMem hpair_not, card_insert_of_notMem hQer_not_ℛ]]; omega
    have h𝒞'_sub : 𝒞' ⊆ ℋ := fun R hR ↦
      (mem_insert.mp hR).elim (· ▸ ((pairGraph_adj ℋ x u).mp hadj).2) fun hR' ↦
        (mem_insert.mp hR').elim
          (· ▸ hcrit_iff.1 (erase_subset u Q) (h𝒞₀_sub hQ𝒞)) fun hR'' ↦
          (mem_union.mp hR'').elim
            (fun h ↦ h𝒞₀_sub (mem_filter.mp (mem_of_mem_erase h)).1)
            (fun h ↦ hms_sub (mem_of_mem_erase h))
    have h𝒞'_ne : ∀ R ∈ 𝒞', R.Nonempty := fun R hR ↦
      (mem_insert.mp hR).elim (· ▸ ⟨x, mem_insert_self x _⟩) fun hR' ↦
        (mem_insert.mp hR').elim (· ▸ card_pos.mp (by omega)) fun hR'' ↦
          (mem_union.mp hR'').elim
            (fun h ↦ h𝒞₀_ne R (mem_filter.mp (mem_of_mem_erase h)).1)
            (fun h ↦ hms_ne R (mem_of_mem_erase h))
    have h𝒞'_disj : (𝒞' : Set (Finset α)).PairwiseDisjoint id := by
      intro R₁ hR₁ R₂ hR₂ hne
      rcases mem_insert.mp hR₁ with rfl | h1 <;> rcases mem_insert.mp hR₂ with rfl | h2
      · exact (hne rfl).elim
      · exact (mem_insert.mp h2).elim (· ▸ hdisj_pair_Qer) (hdisj_pair_ℛ R₂)
      · exact (mem_insert.mp h1).elim (· ▸ hdisj_pair_Qer.symm)
          fun h ↦ (hdisj_pair_ℛ R₁ h).symm
      · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
        exacts [(hne rfl).elim, hdisj_Qer_ℛ R₂ h2',
          (hdisj_Qer_ℛ R₁ h1').symm, hℛ_pw h1' h2' hne]
    have h𝒞'_un : 𝒞'.biUnion id = V.erase z := by
      ext y; simp only [𝒞', ℛ, biUnion_insert, id_eq, mem_union, mem_biUnion, mem_insert,
        mem_singleton]
      refine ⟨by rintro ((rfl | rfl) | hyQ | ⟨R, h1 | h2, hyR⟩)
                 exacts [sdiff_subset hxW, hU_sub huU,
                   hU_sub (mem_biUnion.mpr ⟨Q, hQI₃, mem_of_mem_erase hyQ⟩),
                   hU_sub (mem_biUnion.mpr ⟨R, mem_of_mem_erase h1, hyR⟩),
                   sdiff_subset (hms_un ▸ mem_biUnion.mpr ⟨R, mem_of_mem_erase h2, hyR⟩)],
              fun hy ↦ ?_⟩
      rcases mem_union.mp (hunion_UW.symm ▸ hy) with hyU | hyW
      · obtain ⟨R, hRI₃, hyR⟩ := mem_biUnion.mp hyU
        exact if hRQ : R = Q then
          if hyu : y = u then Or.inl (Or.inr hyu)
          else Or.inr (Or.inl (mem_erase.mpr ⟨hyu, hRQ ▸ hyR⟩))
        else Or.inr (Or.inr ⟨R, Or.inl (mem_erase.mpr ⟨hRQ, hRI₃⟩), hyR⟩)
      · exact if hyx : y = x then Or.inl (Or.inl hyx) else by
          obtain ⟨R, hRms, hyR⟩ := mem_biUnion.mp (hms_un.symm ▸ hyW)
          exact Or.inr (Or.inr ⟨R, Or.inr (mem_erase.mpr
            ⟨fun h ↦ hyx (mem_singleton.mp (h ▸ hyR)), hRms⟩), hyR⟩)
    have h𝒞'_sings_sub : (𝒞'.filter fun R ↦ R.card = 1) ⊆
        ((matchSets W m).filter fun R ↦ R.card = 1).erase {x} := fun R hR ↦ by
      obtain ⟨hR𝒞', hR1⟩ := mem_filter.mp hR
      rcases mem_insert.mp hR𝒞' with rfl | hR'
      · omega
      · rcases mem_insert.mp hR' with rfl | hR''
        · omega
        · exact (mem_union.mp hR'').elim (fun h1 ↦ by
            have := (mem_filter.mp (mem_of_mem_erase h1)).2; omega)
            (fun h2 ↦ mem_erase.mpr
              ⟨(mem_erase.mp h2).1, mem_filter.mpr ⟨mem_of_mem_erase h2, hR1⟩⟩)
    have hlt : (𝒞'.filter fun R ↦ R.card = 1).card < s₀ := by
      have hle := card_le_card h𝒞'_sings_sub
      rw [card_erase_of_mem (mem_filter.mpr ⟨hx_in_ms, card_singleton x⟩),
        hms_sings, hm_unm] at hle; omega
    exact Nat.find_min hex_good hlt
      ⟨𝒞', ⟨h𝒞'_sub, h𝒞'_card, h𝒞'_ne, h𝒞'_disj, h𝒞'_un⟩, rfl⟩
  -- No G-edge between D and z
  have hno_Dz : ∀ x ∈ D, ¬ G.Adj x z := fun x hxD hadj ↦ by
    obtain ⟨hxW, m, hm, hmmax, hmx⟩ := mem_gallaiEdmondsD.mp hxD
    obtain ⟨_, hm_tot⟩ := hmatch_card m hm hmmax
    obtain ⟨hms_sub, _, _, hms_un, _, _⟩ :=
      matchSets_props hcrit hWV Subset.rfl hm (fun _ _ _ h ↦ (hm.1 _ _ h).2.1)
    have hx_in_ms : ({x} : Finset α) ∈ matchSets W m :=
      mem_image.mpr ⟨x, hxW, by simp [matchPart, hmx]⟩
    have hcovV : ℋ.IsFamilyCover V (insert {x, z} (I₃ ∪ ((matchSets W m).erase {x}))) := by
      refine ⟨fun R hR ↦ (mem_insert.mp hR).elim (· ▸ ((pairGraph_adj ℋ x z).mp hadj).2)
        fun hR' ↦ (mem_union.mp hR').elim (fun h ↦ h𝒞₀_sub (mem_filter.mp h).1)
          (fun h ↦ hms_sub (mem_of_mem_erase h)), fun y hy ↦ ?_⟩
      by_cases hyz : y = z
      · exact ⟨{x, z}, mem_insert_self _ _, by simp [hyz]⟩
      · rcases mem_union.mp (hunion_UW.symm ▸ mem_erase.mpr ⟨hyz, hy⟩) with hyU | hyW
        · obtain ⟨R, hRI₃, hyR⟩ := mem_biUnion.mp hyU
          exact ⟨R, mem_insert_of_mem (mem_union_left _ hRI₃), hyR⟩
        · by_cases hyx : y = x
          · exact ⟨{x, z}, mem_insert_self _ _, by simp [hyx]⟩
          · obtain ⟨R, hRms, hyR⟩ := mem_biUnion.mp (hms_un.symm ▸ hyW)
            exact ⟨R, mem_insert_of_mem (mem_union_right _
              (mem_erase.mpr ⟨fun h ↦ hyx (mem_singleton.mp (h ▸ hyR)), hRms⟩)), hyR⟩
    have := coveringNum_le_card hcovV
    have := card_insert_le {x, z} (I₃ ∪ (matchSets W m).erase {x})
    have := card_union_le I₃ ((matchSets W m).erase {x})
    have := card_erase_of_mem hx_in_ms; have := card_pos.mpr ⟨{x}, hx_in_ms⟩; omega
  -- Every G-neighbor in V of x ∈ D lies in D ∪ A
  have hN_D : ∀ x ∈ D, ∀ v ∈ V, G.Adj x v → v ∈ D ∪ A := fun x hxD v hvV hadj ↦ by
    have hvW : v ∈ W := mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨fun h ↦ hno_Dz x hxD (h ▸ hadj), hvV⟩,
        fun hvU ↦ hno_DU x hxD v hvU hadj⟩
    exact if hvD : v ∈ D then mem_union_left _ hvD
      else mem_union_right _ (mem_gallaiEdmondsA.mpr ⟨hvW, hvD, x, hxD, hadj⟩)
  -- A is nonempty
  have hAne : A.Nonempty := by
    by_contra hAe; rw [not_nonempty_iff_eq_empty] at hAe
    obtain ⟨K, hK⟩ := card_pos.mp (by omega : 0 < comps.card)
    obtain ⟨x₀, hx₀⟩ := (hCbasic K hK).1; have hx₀D := (hCbasic K hK).2.1 hx₀
    obtain ⟨p⟩ := hconn ⟨x₀, hWV (G.gallaiEdmondsD_subset W hx₀D)⟩ ⟨z, hz⟩
    have hstay : ∀ {u v : (V : Set α)} (q : (ℋ.pairGraphOn V).Walk u v),
        u.1 ∈ D → v.1 ∈ D := by
      intro u v q; induction q with
      | nil => exact id
      | @cons u w v huw q ih =>
        exact fun huD ↦ ih (by simpa [hAe] using hN_D u.1 huD w.1 w.2 huw)
    exact (notMem_erase z V) (sdiff_subset (G.gallaiEdmondsD_subset W (hstay p hx₀D)))
  -- Pick a ∈ A and a (t - 1)-partition 𝒬 of V.erase a
  obtain ⟨a, haA⟩ := hAne; have haV : a ∈ V := hWV (G.gallaiEdmondsA_subset W haA)
  obtain ⟨𝒬, h𝒬_sub, h𝒬_card, h𝒬_ne, _, h𝒬_un⟩ :=
    exists_partition_card_eq_coveringNum (isLowerSet_inducedFamily hcrit_iff.1) (hcov_er a haV)
  have h𝒬_card' : 𝒬.card = t - 1 := by have := hcrit_iff.2.2.2 a haV; omega
  have h𝒬_subℋ : 𝒬 ⊆ ℋ := h𝒬_sub.trans (inducedFamily_subset ℋ _)
  let 𝒬₁ := 𝒬.filter fun Q ↦ (Q ∩ D).Nonempty
  let 𝒬₂ := 𝒬.filter fun Q ↦ ¬ (Q ∩ D).Nonempty
  have h𝒬_split : 𝒬₁.card + 𝒬₂.card = t - 1 := by
    rw [← h𝒬_card']; exact card_filter_add_card_filter_not _
  have h𝒬₁_sub_DA : ∀ Q ∈ 𝒬₁, Q ⊆ D ∪ A := fun Q hQ v hvQ ↦ by
    obtain ⟨hQ𝒬, x, hx⟩ := mem_filter.mp hQ; obtain ⟨hxQ, hxD⟩ := mem_inter.mp hx
    exact if hvx : v = x then mem_union_left _ (hvx ▸ hxD)
      else hN_D x hxD v (hcrit_iff.2.1 Q (h𝒬_subℋ hQ𝒬) hvQ)
        (hcrit.pairGraph_adj_of_mem (h𝒬_subℋ hQ𝒬) hxQ hvQ (Ne.symm hvx))
  -- Component bound on 𝒬₁
  let 𝒬K (K : Finset α) := 𝒬₁.filter fun Q ↦ (Q ∩ K).Nonempty
  have h𝒬K_disj : (comps : Set (Finset α)).PairwiseDisjoint 𝒬K := by
    intro K₁ hK₁ K₂ hK₂ hne
    refine Finset.disjoint_left.mpr fun Q hQ₁ hQ₂ ↦ ?_
    obtain ⟨hQ₁', u, hu⟩ := mem_filter.mp hQ₁; obtain ⟨_, v, hv⟩ := mem_filter.mp hQ₂
    obtain ⟨huQ, huK₁⟩ := mem_inter.mp hu; obtain ⟨hvQ, hvK₂⟩ := mem_inter.mp hv
    have huv : u ≠ v :=
      fun h ↦ Finset.disjoint_left.mp (hCdisj hK₁ hK₂ hne) huK₁ (h ▸ hvK₂)
    exact Finset.disjoint_left.mp (hCdisj hK₁ hK₂ hne)
      (hCclosed K₁ hK₁ u huK₁ v ((hCbasic K₂ hK₂).2.1 hvK₂)
        (hcrit.pairGraph_adj_of_mem (h𝒬_subℋ (mem_filter.mp hQ₁').1) huQ hvQ huv)) hvK₂
  have hcomp_bound : ∀ K ∈ comps, K.card + 1 ≤ 2 * (𝒬K K).card := fun K hK ↦ by
    obtain ⟨x₀, hx₀K⟩ := (hCbasic K hK).1; have hKD : K ⊆ D := (hCbasic K hK).2.1
    have hKW : K ⊆ W := hKD.trans (G.gallaiEdmondsD_subset W)
    obtain ⟨_, m, hm, hmmax, hmx₀⟩ := mem_gallaiEdmondsD.mp (hKD hx₀K)
    obtain ⟨_, hm_tot⟩ := hmatch_card m hm hmmax
    have htight := (G.gallai_edmonds_tightness hm hmmax).2 K hK
    have hK_closed : ∀ x ∈ K, ∀ y, m x = some y → y ∈ K := fun x hxK y hxy ↦ by
      by_contra hyK
      have huniq := htight.unique ⟨hxK, Or.inr ⟨y, hxy, hyK⟩⟩ ⟨hx₀K, Or.inl hmx₀⟩
      rw [huniq, hmx₀] at hxy; cases hxy
    have hWK_closed : ∀ x ∈ W \ K, ∀ y, m x = some y → y ∈ W \ K := fun x hx y hxy ↦
      mem_sdiff.mpr ⟨(hm.1 x y hxy).2.1, fun hyK ↦
        (mem_sdiff.mp hx).2 (hK_closed y hyK x (hm.2 x y hxy))⟩
    obtain ⟨_, hK_ne, _, hK_un, hK_card, _⟩ := matchSets_props hcrit hWV hKW hm hK_closed
    obtain ⟨hWK_sub, _, _, hWK_un, _, _⟩ :=
      matchSets_props hcrit hWV sdiff_subset hm hWK_closed
    have hK_unm : unmatchedOn K m = 1 := by
      have hset : K.filter (fun x ↦ m x = none) = {x₀} := by
        ext x; simp only [mem_filter, mem_singleton]
        refine ⟨fun ⟨hxK, hmx⟩ ↦ ?_, (· ▸ ⟨hx₀K, hmx₀⟩)⟩
        exact htight.unique ⟨hxK, Or.inl hmx⟩ ⟨hx₀K, Or.inl hmx₀⟩
      rw [unmatchedOn_def, hset, card_singleton]
    have hK_ms_card : 2 * (matchSets K m).card = K.card + 1 := by
      have := matchedOn_add_unmatchedOn K m; omega
    have hms_sum : (matchSets W m).card = (matchSets K m).card + (matchSets (W \ K) m).card := by
      rw [show matchSets W m = matchSets K m ∪ matchSets (W \ K) m by
        rw [matchSets, matchSets, matchSets, ← image_union, union_sdiff_of_subset hKW]]
      exact card_union_of_disjoint (Finset.disjoint_left.mpr fun P hP1 hP2 ↦ by
        obtain ⟨y, hyP⟩ := hK_ne P hP1
        exact (mem_sdiff.mp (hWK_un ▸ mem_biUnion.mpr ⟨P, hP2, hyP⟩)).2
          (hK_un ▸ mem_biUnion.mpr ⟨P, hP1, hyP⟩))
    have hcov_er_z : (ℋ.inducedFamily (V.erase z)).IsFamilyCover (V.erase z)
        (I₃ ∪ matchSets (W \ K) m ∪ (𝒬K K).image (· ∩ K)) := by
      refine ⟨fun R hR ↦ ?_, fun v hv ↦ ?_⟩
      · rcases mem_union.mp hR with h12 | h3
        · rcases mem_union.mp h12 with h1 | h2
          · exact mem_inducedFamily.mpr ⟨h𝒞₀_sub (mem_filter.mp h1).1,
              h𝒞₀_un ▸ subset_biUnion_of_mem id (mem_filter.mp h1).1⟩
          · exact mem_inducedFamily.mpr ⟨hWK_sub h2,
              (hWK_un ▸ subset_biUnion_of_mem id h2).trans (sdiff_subset.trans sdiff_subset)⟩
        · obtain ⟨Q, hQK, rfl⟩ := mem_image.mp h3
          exact mem_inducedFamily.mpr
            ⟨hcrit_iff.1 inter_subset_left (h𝒬_subℋ (mem_filter.mp (mem_filter.mp hQK).1).1),
              inter_subset_right.trans (hKW.trans sdiff_subset)⟩
      · rcases mem_union.mp (hunion_UW.symm ▸ hv) with hvU | hvW
        · obtain ⟨R, hRI₃, hvR⟩ := mem_biUnion.mp hvU
          exact ⟨R, mem_union_left _ (mem_union_left _ hRI₃), hvR⟩
        · by_cases hvK : v ∈ K
          · have hva : v ≠ a := fun h ↦ Finset.disjoint_left.mp
              (G.disjoint_gallaiEdmondsD_gallaiEdmondsA W) (hKD hvK) (h ▸ haA)
            obtain ⟨Q, hQ𝒬, hvQ⟩ :=
              mem_biUnion.mp (h𝒬_un.symm ▸ mem_erase.mpr ⟨hva, hWV hvW⟩)
            have hQK : Q ∈ 𝒬K K := mem_filter.mpr
              ⟨mem_filter.mpr ⟨hQ𝒬, v, mem_inter.mpr ⟨hvQ, hKD hvK⟩⟩,
                v, mem_inter.mpr ⟨hvQ, hvK⟩⟩
            exact ⟨Q ∩ K, mem_union_right _ (mem_image_of_mem _ hQK),
              mem_inter.mpr ⟨hvQ, hvK⟩⟩
          · obtain ⟨R, hR, hvR⟩ :=
              mem_biUnion.mp (hWK_un.symm ▸ mem_sdiff.mpr ⟨hvW, hvK⟩)
            exact ⟨R, mem_union_left _ (mem_union_right _ hR), hvR⟩
    have := hcrit_iff.2.2.2 z hz; have := coveringNum_le_card hcov_er_z
    have := (card_union_le (I₃ ∪ matchSets (W \ K) m) ((𝒬K K).image (· ∩ K))).trans
      (Nat.add_le_add (card_union_le _ _) card_image_le); omega
  have hQ₁_bound : D.card + comps.card ≤ 2 * 𝒬₁.card := by
    have hDsum : D.card = ∑ K ∈ comps, K.card := by
      conv_lhs => rw [← hCun]
      exact card_biUnion fun K₁ hK₁ K₂ hK₂ hne ↦ hCdisj hK₁ hK₂ hne
    have hsum1 : D.card + comps.card ≤ ∑ K ∈ comps, 2 * (𝒬K K).card := by
      rw [hDsum, show comps.card = ∑ _K ∈ comps, 1 by simp, ← sum_add_distrib]
      exact sum_le_sum hcomp_bound
    have hsum2 : ∑ K ∈ comps, (𝒬K K).card ≤ 𝒬₁.card := by
      rw [← card_biUnion fun K₁ hK₁ K₂ hK₂ hne ↦ h𝒬K_disj hK₁ hK₂ hne]
      exact card_le_card (biUnion_subset.mpr fun K _ ↦ filter_subset _ _)
    rw [← mul_sum] at hsum1; omega
  -- Bound on 𝒬₂ via m₀ on D ∪ A
  have hDA_closed : ∀ x ∈ D ∪ A, ∀ y, m₀ x = some y → y ∈ D ∪ A := by
    intro x hx y hxy
    exact (mem_union.mp hx).elim
      (fun hxD ↦ hN_D x hxD y (hWV (hm₀.1 x y hxy).2.1) (hm₀.1 x y hxy).2.2)
      (fun hxA ↦ by
        obtain ⟨v, hvD, hxv⟩ := (G.gallai_edmonds_tightness hm₀ hm₀_max).1 x hxA
        exact mem_union_left _ (Option.some.inj (hxy.symm.trans hxv) ▸ hvD))
  have hDA_W : D ∪ A ⊆ W := union_subset (G.gallaiEdmondsD_subset W) (G.gallaiEdmondsA_subset W)
  obtain ⟨hDA_sub, _, _, hDA_un, hDA_card, _⟩ :=
    matchSets_props hcrit hWV hDA_W hm₀ hDA_closed
  have hDA_unm : unmatchedOn (D ∪ A) m₀ = s₀ := by
    have hfilt : (D ∪ A).filter (fun v ↦ m₀ v = none) =
        W.filter (fun v ↦ m₀ v = none) := by
      ext v; simp only [mem_filter]
      exact ⟨fun ⟨hv, hm⟩ ↦ ⟨hDA_W hv, hm⟩, fun ⟨hvW, hm⟩ ↦
        ⟨mem_union_left _ (mem_gallaiEdmondsD.mpr ⟨hvW, m₀, hm₀, hm₀_max, hm⟩), hm⟩⟩
    rw [unmatchedOn_def, hfilt, ← unmatchedOn_def, hm₀_unm]
  have hDA_ms_card : 2 * (matchSets (D ∪ A) m₀).card = D.card + A.card + s₀ := by
    have := matchedOn_add_unmatchedOn (D ∪ A) m₀
    have hDA_eq : (D ∪ A).card = D.card + A.card :=
      card_union_of_disjoint (G.disjoint_gallaiEdmondsD_gallaiEdmondsA W)
    omega
  have hcovV_DA : ℋ.IsFamilyCover V (matchSets (D ∪ A) m₀ ∪ 𝒬₂) := by
    refine ⟨union_subset hDA_sub ((filter_subset _ _).trans h𝒬_subℋ), fun v hv ↦ ?_⟩
    by_cases hvDA : v ∈ D ∪ A
    · obtain ⟨R, hR, hvR⟩ := mem_biUnion.mp (hDA_un.symm ▸ hvDA)
      exact ⟨R, mem_union_left _ hR, hvR⟩
    · have hva : v ≠ a := fun h ↦ hvDA (mem_union_right _ (h ▸ haA))
      obtain ⟨Q, hQ𝒬, hvQ⟩ := mem_biUnion.mp (h𝒬_un.symm ▸ mem_erase.mpr ⟨hva, hv⟩)
      exact ⟨Q, mem_union_right _ (mem_filter.mpr ⟨hQ𝒬, fun hneD ↦
        hvDA (h𝒬₁_sub_DA Q (mem_filter.mpr ⟨hQ𝒬, hneD⟩) hvQ)⟩), hvQ⟩
  have := coveringNum_le_card hcovV_DA
  have := card_union_le (matchSets (D ∪ A) m₀) 𝒬₂; omega

/-- Cardinality lower bound from Stehlík's Theorem: every critical downward-closed family `ℋ`
on `V` whose pair graph `ℋ.pairGraphOn V` is connected satisfies
`2 * ℋ.coveringNum V ≤ V.card + 1`. -/
public theorem two_mul_coveringNum_le_card_add_one_of_isCriticalCover
    {ℋ : Finset (Finset α)} {V : Finset α}
    (hcrit : ℋ.IsCriticalCover V) (hconn : (ℋ.pairGraphOn V).Connected) :
    2 * ℋ.coveringNum V ≤ V.card + 1 := by
  classical
  obtain ⟨⟨z, hz⟩⟩ := hconn.nonempty
  obtain ⟨𝒲, _, hcard, hge2, hdisj, hunion⟩ :=
    exists_partition_erase_of_isCriticalCover hcrit hconn hz
  have hsum : 2 * 𝒲.card ≤ (V.erase z).card := by
    rw [← hunion, card_biUnion fun W₁ hW₁ W₂ hW₂ hne ↦ hdisj hW₁ hW₂ hne]
    calc 2 * 𝒲.card = ∑ _W ∈ 𝒲, 2 := by simp [mul_comm]
      _ ≤ ∑ W ∈ 𝒲, W.card := sum_le_sum hge2
  have := card_erase_of_mem hz; have := card_pos.mpr ⟨z, hz⟩; omega

/-- Equivalent subtraction form of the Stehlík cardinality bound:
`2 * ℋ.coveringNum V - 1 ≤ V.card`. -/
public theorem two_mul_coveringNum_sub_one_le_card_of_isCriticalCover
    {ℋ : Finset (Finset α)} {V : Finset α}
    (hcrit : ℋ.IsCriticalCover V) (hconn : (ℋ.pairGraphOn V).Connected) :
    2 * ℋ.coveringNum V - 1 ≤ V.card := by
  have := two_mul_coveringNum_le_card_add_one_of_isCriticalCover hcrit hconn; omega

end Stehlik

/-! ### Sharpness and Counterexample Witnesses -/

section SharpnessWitnesses

open SimpleGraph

/-- The downward-closed family of edges, singletons, and `∅` of the 5-cycle on `Fin 5`. -/
@[expose] public def cycleFiveCoverFamily : Finset (Finset (Fin 5)) :=
  {∅, {0}, {1}, {2}, {3}, {4}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}}

public lemma cycleFiveCoverFamily_def : cycleFiveCoverFamily =
    {∅, {0}, {1}, {2}, {3}, {4}, {0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}} := rfl

/-- Sharpness witness for Stehlík's Theorem on `Fin 5`: `cycleFiveCoverFamily` is a critical
downward-closed cover of `Finset.univ` with connected pair graph, `coveringNum = 3`, and
exact equality `2 * 3 = 5 + 1`. -/
public theorem isCriticalCover_sharp_cycleFive :
    cycleFiveCoverFamily.IsCriticalCover Finset.univ ∧
      (cycleFiveCoverFamily.pairGraphOn Finset.univ).Connected ∧
      cycleFiveCoverFamily.coveringNum Finset.univ = 3 ∧
      2 * cycleFiveCoverFamily.coveringNum Finset.univ =
        (Finset.univ : Finset (Fin 5)).card + 1 := by
  have hcard_le2 : ∀ Q ∈ cycleFiveCoverFamily, Q.card ≤ 2 := by decide
  have hlb : ∀ (U : Finset (Fin 5)) (𝒞 : Finset (Finset (Fin 5))),
      cycleFiveCoverFamily.IsFamilyCover U 𝒞 → U.card ≤ 2 * 𝒞.card := fun U 𝒞 h𝒞 ↦
    calc U.card ≤ (𝒞.biUnion id).card :=
          card_le_card ((isFamilyCover_iff_biUnion _ _ _).mp h𝒞).2
      _ ≤ ∑ Q ∈ 𝒞, Q.card := card_biUnion_le
      _ ≤ ∑ _Q ∈ 𝒞, 2 := sum_le_sum fun Q hQ ↦ hcard_le2 Q (h𝒞.1 hQ)
      _ = 2 * 𝒞.card := by simp [mul_comm]
  have hcov_univ : cycleFiveCoverFamily.IsCoveredBy Finset.univ := fun v _ ↦
    ⟨{v}, by fin_cases v <;> decide, mem_singleton_self v⟩
  have hcov3 : cycleFiveCoverFamily.coveringNum Finset.univ = 3 :=
    le_antisymm ((coveringNum_le_card (𝒞 := {{0, 1}, {2, 3}, {4}})
        ((isFamilyCover_iff_biUnion _ _ _).mpr ⟨by decide, by decide⟩)).trans (by decide))
      ((le_coveringNum_iff hcov_univ).mpr fun 𝒞 h𝒞 ↦ by
        have h5 := hlb Finset.univ 𝒞 h𝒞; simp only [card_univ, Fintype.card_fin] at h5; omega)
  have hcrit : cycleFiveCoverFamily.IsCriticalCover Finset.univ := by
    rw [isCriticalCover_iff]
    refine ⟨fun A B hBA hA ↦ ?_, fun _ _ ↦ subset_univ _, hcov_univ, fun v _ ↦ ?_⟩
    · rw [mem_coe] at hA ⊢
      exact (show ∀ Q ∈ cycleFiveCoverFamily,
        ∀ R ∈ Q.powerset, R ∈ cycleFiveCoverFamily by decide) A hA B (mem_powerset.mpr hBA)
    · rw [hcov3]
      have her_ge : 2 ≤ (cycleFiveCoverFamily.inducedFamily
          (Finset.univ.erase v)).coveringNum (Finset.univ.erase v) :=
        (le_coveringNum_iff (fun x hx ↦ ⟨{x}, mem_inducedFamily.mpr
          ⟨by fin_cases x <;> decide, singleton_subset_iff.mpr hx⟩,
          mem_singleton_self x⟩)).mpr fun 𝒞 h𝒞 ↦ by
            have h4 := hlb (Finset.univ.erase v) 𝒞 (h𝒞.mono_left (inducedFamily_subset _ _))
            rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at h4; omega
      have hmk : ∀ C : Finset (Finset (Fin 5)),
          (∀ Q ∈ C, Q ∈ cycleFiveCoverFamily ∧ Q ⊆ Finset.univ.erase v) →
          Finset.univ.erase v ⊆ C.biUnion id → C.card ≤ 2 →
          (cycleFiveCoverFamily.inducedFamily (Finset.univ.erase v)).coveringNum
            (Finset.univ.erase v) ≤ 2 := fun C h1 h2 h3 ↦
        (coveringNum_le_card ((isFamilyCover_iff_biUnion _ _ _).mpr
          ⟨fun Q hQ ↦ mem_inducedFamily.mpr (h1 Q hQ), h2⟩)).trans h3
      have her_le : (cycleFiveCoverFamily.inducedFamily
          (Finset.univ.erase v)).coveringNum (Finset.univ.erase v) ≤ 2 := by
        fin_cases v
        exacts [hmk {{1, 2}, {3, 4}} (by decide) (by decide) (by decide),
          hmk {{2, 3}, {4, 0}} (by decide) (by decide) (by decide),
          hmk {{3, 4}, {0, 1}} (by decide) (by decide) (by decide),
          hmk {{4, 0}, {1, 2}} (by decide) (by decide) (by decide),
          hmk {{0, 1}, {2, 3}} (by decide) (by decide) (by decide)]
      omega
  have hconn : (cycleFiveCoverFamily.pairGraphOn Finset.univ).Connected := by
    have : Nonempty ((Finset.univ : Finset (Fin 5)) : Set (Fin 5)) := ⟨⟨0, mem_univ 0⟩⟩
    have hadj : ∀ a b : Fin 5, ({a, b} : Finset (Fin 5)) ∈ cycleFiveCoverFamily → a ≠ b →
        (cycleFiveCoverFamily.pairGraphOn Finset.univ).Reachable ⟨a, mem_univ a⟩
          ⟨b, mem_univ b⟩ := fun _ _ hm hne ↦
      Adj.reachable ((pairGraphOn_adj _ _ _ _).mpr ⟨hne, hm⟩)
    have h01 := hadj 0 1 (by decide) (by decide); have h12 := hadj 1 2 (by decide) (by decide)
    have h23 := hadj 2 3 (by decide) (by decide); have h34 := hadj 3 4 (by decide) (by decide)
    have hreach : ∀ v : (Finset.univ : Finset (Fin 5)),
        (cycleFiveCoverFamily.pairGraphOn Finset.univ).Reachable ⟨0, mem_univ 0⟩ v := by
      rintro ⟨v, _⟩; fin_cases v
      exacts [Reachable.refl _, h01, h01.trans h12, (h01.trans h12).trans h23,
        ((h01.trans h12).trans h23).trans h34]
    exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)
  exact ⟨hcrit, hconn, hcov3, by rw [hcov3, card_univ, Fintype.card_fin]⟩

/-- Hypothesis-sharpness witness on `Fin 2`: connectedness of `ℋ.pairGraphOn V` cannot be
dropped from Stehlík's Theorem (`singletonCoverFamilyFin2` is critical on `Finset.univ` with
`coveringNum = 2`, disconnected pair graph, and `2 * 2 > 2 + 1`). -/
public theorem isCriticalCover_disconnected_counterexample :
    singletonCoverFamilyFin2.IsCriticalCover Finset.univ ∧
      ¬ (singletonCoverFamilyFin2.pairGraphOn Finset.univ).Connected ∧
      singletonCoverFamilyFin2.coveringNum Finset.univ = 2 ∧
      ¬ (2 * singletonCoverFamilyFin2.coveringNum Finset.univ ≤
        (Finset.univ : Finset (Fin 2)).card + 1) := by
  obtain ⟨hcrit, hcov2⟩ := isCriticalCover_singletonCoverFamilyFin2
  have hle1 : ∀ Q ∈ singletonCoverFamilyFin2, Q.card ≤ 1 := by
    rw [singletonCoverFamilyFin2_def]; decide
  refine ⟨hcrit, fun hconn ↦ ?_, hcov2, by rw [hcov2, card_univ, Fintype.card_fin]; omega⟩
  obtain ⟨p⟩ := hconn ⟨0, mem_univ 0⟩ ⟨1, mem_univ 1⟩
  cases p with
  | @cons _ w _ h0w _ =>
    rw [pairGraphOn_adj] at h0w; have := card_pair h0w.1; have := hle1 _ h0w.2; omega

end SharpnessWitnesses

end Finset
