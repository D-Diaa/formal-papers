module

public import PaperLib.Combinatorics.SeagullPacking.CompleteSplit
public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

import PaperLib.Combinatorics.SimpleGraph.CliqueCover
import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds

/-!
# Stehlík's Critical Anti-Connected Coloring Theorem and Plummer–Stiebitz–Toft Equivalence

This module formalizes Stehlík's 2003 refinement of Gallai's theorem on `k`-vertex-critical graphs
with connected complements, criticality properties across complete joins and nonadjacent pairs,
concrete tightness and sharpness witnesses on `C₅` and `K₃`, and the Plummer–Stiebitz–Toft (2003)
equivalence between the independence-two Hadwiger Conjecture and the independence-two half-order
clique-minor conjecture.

## Main declarations

- `PaperLib.SimpleGraph.IsVertexCritical` coloring theorem (`[Fintype V] [DecidableEq V]`):
  `IsVertexCritical.exists_coloring_induce_compl_singleton_two_le_card_of_connected_compl`:
  if `G` is `k`-vertex-critical and `Gᶜ` is connected, then for every `x : V`, `G - x` admits a
  `(k - 1)`-coloring in which every color class has cardinality at least `2`.
- `Set.ncard` formulation for `[Finite V]`:
  `IsVertexCritical.exists_coloring_induce_compl_singleton_two_le_ncard_of_connected_compl`.
- `PaperLib.SimpleGraph.IsVertexCritical.two_mul_sub_one_le_natCard_of_connected_compl_of_stehlik`:
  Gallai's order bound `2 * k - 1 ≤ Nat.card V` derived directly from Stehlík's theorem.
- `PaperLib.SimpleGraph.IsVertexCritical.induce_of_isCompleteBetween`: complete-join decomposition
  of `k`-vertex-critical graphs into critical induced subgraphs whose chromatic numbers sum to `k`.
- `PaperLib.SimpleGraph.IsVertexCritical.three_le_of_ne_top`: every non-complete nonempty finite
  `k`-vertex-critical graph satisfies `3 ≤ k`.
- `PaperLib.SimpleGraph.IsVertexCritical.toNat_chromaticNumber_induce_compl_pair_of_not_adj`:
  deleting a nonadjacent pair of distinct vertices from a finite `k`-vertex-critical graph lowers
  the chromatic number to `k - 1`.
- `PaperLib.SimpleGraph.stehlik_witness_cycleGraph_five`: tightness witness on `C₅`.
- `PaperLib.SimpleGraph.not_exists_stehlik_coloring_top_fin_three`: sharpness witness on `K₃`
  showing anti-connectivity is necessary.
- `PaperLib.SimpleGraph.IndepTwoHalfOrderMinorConjecture.indepTwoHadwigerConjecture`,
  `PaperLib.SimpleGraph.indepTwoHadwigerConjecture_iff_indepTwoHalfOrderMinorConjecture`: the
  Plummer–Stiebitz–Toft equivalence `IndepTwoHadwigerConjecture ↔ IndepTwoHalfOrderMinorConjecture`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset

/-! ### 1. Stehlík's Coloring Theorem on Anti-Connected Critical Graphs -/

section StehlikHelpers

variable {V : Type*}

private lemma colorable_of_adj_ne [Fintype V] {α : Type*} [DecidableEq α]
    {G : SimpleGraph V} (f : V → α) (hf : ∀ u v, G.Adj u v → f u ≠ f v) :
    G.Colorable (Finset.univ.image f).card := by
  let S := Finset.univ.image f
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  exact ⟨Coloring.mk (fun v ↦ e ⟨f v, mem_image_of_mem f (mem_univ v)⟩)
    fun huv heq ↦ hf _ _ huv (congrArg Subtype.val (e.injective heq))⟩

private def matchClass [DecidableEq V] (m : V → Option V) (v : V) : Finset V :=
  match m v with | none => {v} | some w => {v, w}

private lemma matchClass_ne_of_adj [DecidableEq V] {G : SimpleGraph V} {W : Finset V}
    {m : V → Option V} (hm : Gᶜ.IsMatchOn W m) {u v : V} (huv : G.Adj u v) :
    matchClass m u ≠ matchClass m v := by
  have hm' := (isMatchOn_def Gᶜ W m).mp hm
  intro heq; have hne := G.ne_of_adj huv
  cases hmu : m u with
  | none =>
    cases hmv : m v with
    | none => simp only [matchClass, hmu, hmv, singleton_inj] at heq; exact hne heq
    | some w =>
      simp only [matchClass, hmu, hmv] at heq; have hc := congrArg card heq
      rw [card_singleton, card_pair (Gᶜ.ne_of_adj (hm'.1 v w hmv).2.2)] at hc; omega
  | some w =>
    cases hmv : m v with
    | none =>
      simp only [matchClass, hmu, hmv] at heq; have hc := congrArg card heq
      rw [card_pair (Gᶜ.ne_of_adj (hm'.1 u w hmu).2.2), card_singleton] at hc; omega
    | some w' =>
      simp only [matchClass, hmu, hmv] at heq
      have hv : v ∈ ({u, w} : Finset V) := by rw [heq]; exact mem_insert_self v _
      rcases mem_insert.mp hv with rfl | hvw
      · exact hne rfl
      · exact (hm'.1 u w hmu).2.2.2 (mem_singleton.mp hvw ▸ huv)

private lemma card_image_matchClass_mul_two [DecidableEq V] {H : SimpleGraph V} {W : Finset V}
    {m : V → Option V} (hm : H.IsMatchOn W m) (S : Finset V)
    (hclosed : ∀ x ∈ S, ∀ y, m x = some y → y ∈ S) :
    2 * (S.image (matchClass m)).card = matchedOn S m + 2 * unmatchedOn S m := by
  have hm' := (isMatchOn_def H W m).mp hm
  let M := S.filter fun x ↦ (m x).isSome
  let U := S.filter fun x ↦ m x = none
  have hsplit : S.image (matchClass m) = M.image (matchClass m) ∪ U.image (matchClass m) := by
    rw [← image_union]; congr 1; ext x; simp only [mem_union, M, U, mem_filter]
    cases m x <;> simp
  have hdisj : Disjoint (M.image (matchClass m)) (U.image (matchClass m)) :=
    Finset.disjoint_left.mpr fun _ hz1 hz2 ↦ by
      obtain ⟨u, huM, rfl⟩ := mem_image.mp hz1; obtain ⟨v, hvU, hvEq⟩ := mem_image.mp hz2
      obtain ⟨w, huw⟩ := Option.isSome_iff_exists.mp (mem_filter.mp huM).2
      have hmv := (mem_filter.mp hvU).2; have hc := congrArg card hvEq
      simp only [matchClass, huw, hmv, card_singleton,
        card_pair (H.ne_of_adj (hm'.1 u w huw).2.2)] at hc; omega
  have hUcard : (U.image (matchClass m)).card = unmatchedOn S m := by
    rw [unmatchedOn_def]
    refine card_image_of_injOn fun x hx y hy heq ↦ ?_
    simpa [matchClass, (mem_filter.mp hx).2, (mem_filter.mp hy).2] using heq
  have hMcard : 2 * (M.image (matchClass m)).card = matchedOn S m := by
    have hfib : ∀ e ∈ M.image (matchClass m),
        (M.filter fun x ↦ matchClass m x = e).card = 2 := by
      intro e he; obtain ⟨u, huM, rfl⟩ := mem_image.mp he
      obtain ⟨huS, hmu⟩ := mem_filter.mp huM
      obtain ⟨v, huv⟩ := Option.isSome_iff_exists.mp hmu
      have hvu := hm'.2 u v huv; have hvS := hclosed u huS v huv
      have hset : M.filter (fun x ↦ matchClass m x = matchClass m u) = {u, v} := by
        ext x; simp only [mem_filter, mem_insert, mem_singleton, matchClass, huv]
        refine ⟨fun ⟨hxM, hgx⟩ ↦ ?_, ?_⟩
        · obtain ⟨w, hxw⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hxM).2
          have hx : x ∈ ({u, v} : Finset V) := by
            rw [← hgx, hxw]; exact mem_insert_self x _
          exact mem_insert.mp hx |>.imp id mem_singleton.mp
        · rintro (rfl | rfl)
          · exact ⟨huM, by simp [huv]⟩
          · exact ⟨mem_filter.mpr ⟨hvS, by simp [hvu]⟩, by simp [hvu, pair_comm]⟩
      rw [hset, card_pair (H.ne_of_adj (hm'.1 u v huv).2.2)]
    have hsum := card_eq_sum_card_fiberwise (f := matchClass m) (s := M)
      (t := M.image (matchClass m)) fun x hx ↦ mem_image_of_mem _ hx
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm] at hsum
    rw [matchedOn_def]; exact hsum.symm
  rw [hsplit, card_union_of_disjoint hdisj, hUcard, mul_add, hMcard]

private def matchColor [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {x : V}
    (c₀ : (G.induce ({x}ᶜ : Set V)).Coloring (Fin k)) (I₃ : Finset (Fin k))
    (m : V → Option V) (v : ({x}ᶜ : Set V)) : Fin k ⊕ Finset V :=
  if c₀ v ∈ I₃ then Sum.inl (c₀ v) else Sum.inr (matchClass m v.1)

private lemma matchColor_props [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {x : V}
    (c₀ : (G.induce ({x}ᶜ : Set V)).Coloring (Fin k)) (I₃ : Finset (Fin k))
    (hI₃_ne : ∀ i ∈ I₃, ∃ v, c₀ v = i) (W : Finset V)
    (hW : ∀ v, v ∈ W ↔ ∃ hv : v ≠ x, c₀ ⟨v, hv⟩ ∉ I₃)
    {m : V → Option V} (hm : Gᶜ.IsMatchOn W m) :
    (∀ u v, (G.induce ({x}ᶜ : Set V)).Adj u v →
      matchColor c₀ I₃ m u ≠ matchColor c₀ I₃ m v) ∧
    2 * (Finset.univ.image (matchColor c₀ I₃ m)).card =
      2 * I₃.card + matchedOn W m + 2 * unmatchedOn W m := by
  have hm' := (isMatchOn_def Gᶜ W m).mp hm
  have hval : ∀ u v, (G.induce ({x}ᶜ : Set V)).Adj u v →
      matchColor c₀ I₃ m u ≠ matchColor c₀ I₃ m v := by
    intro u v huv; simp only [matchColor]; split_ifs with hu hv hv
    · exact Sum.inl_injective.ne (c₀.valid huv)
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · exact Sum.inr_injective.ne (matchClass_ne_of_adj hm huv)
  have himg : Finset.univ.image (matchColor c₀ I₃ m) =
      I₃.image Sum.inl ∪ (W.image (matchClass m)).image Sum.inr := by
    ext z; simp only [mem_image, mem_univ, true_and, mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, rfl⟩; simp only [matchColor]
      by_cases hv : c₀ v ∈ I₃
      · exact Or.inl ⟨c₀ v, hv, by simp [hv]⟩
      · exact Or.inr ⟨matchClass m v.1, ⟨v.1, (hW v.1).mpr ⟨v.2, hv⟩, rfl⟩, by simp [hv]⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨S, ⟨v, hvW, rfl⟩, rfl⟩)
      · obtain ⟨v, hcv⟩ := hI₃_ne i hi; exact ⟨v, by simp [matchColor, hcv, hi]⟩
      · obtain ⟨hv, hcv⟩ := (hW v).mp hvW
        exact ⟨⟨v, hv⟩, by simp [matchColor, hcv]⟩
  have hdisj : Disjoint (I₃.image Sum.inl) ((W.image (matchClass m)).image Sum.inr) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hc⟩ := mem_image.mp h2; cases hc
  refine ⟨hval, ?_⟩
  rw [himg, card_union_of_disjoint hdisj, card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective]
  have := card_image_matchClass_mul_two hm W fun u _ y huy ↦ (hm'.1 u y huy).2.1
  omega

private lemma stehlik_base_matching [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} [NeZero k] {x : V} (hnot_G' : ¬ (G.induce ({x}ᶜ : Set V)).Colorable (k - 1))
    (c₀ : (G.induce ({x}ᶜ : Set V)).Coloring (Fin k))
    (hcls_ne : ∀ i : Fin k, (Finset.univ.filter fun v ↦ c₀ v = i).Nonempty)
    {I₃ : Finset (Fin k)}
    (hI₃_def : I₃ = Finset.univ.filter fun i ↦
      3 ≤ (Finset.univ.filter fun v ↦ c₀ v = i).card)
    {W : Finset V} (hW_iff : ∀ v, v ∈ W ↔ ∃ hv : v ≠ x, c₀ ⟨v, hv⟩ ∉ I₃) :
    ∃ m₀ : V → Option V, Gᶜ.IsMatchOn W m₀ ∧
      unmatchedOn W m₀ = (Finset.univ.filter fun i : Fin k ↦
        (Finset.univ.filter fun v ↦ c₀ v = i).card = 1).card ∧
      matchedOn W m₀ + 2 * I₃.card + 2 * unmatchedOn W m₀ = 2 * k ∧
      matchedOn W m₀ = Gᶜ.maxMatchedOn W := by
  classical
  let cls (i : Fin k) : Finset ({x}ᶜ : Set V) := Finset.univ.filter fun v ↦ c₀ v = i
  let sings : Finset (Fin k) := Finset.univ.filter fun i ↦ (cls i).card = 1
  have hI₃_ne : ∀ i ∈ I₃, ∃ v, c₀ v = i := fun i _ ↦ by
    obtain ⟨v, hv⟩ := hcls_ne i; exact ⟨v, (mem_filter.mp hv).2⟩
  let m₀ : V → Option V := fun v ↦
    if hv : v ∈ ({x}ᶜ : Set V) then
      if h : ((cls (c₀ ⟨v, hv⟩)).erase ⟨v, hv⟩).card = 1 then
        some (card_eq_one.mp h).choose.1
      else none
    else none
  have hm₀_spec : ∀ u v, m₀ u = some v →
      ∃ (hu : u ∈ ({x}ᶜ : Set V)) (hv : v ∈ ({x}ᶜ : Set V)),
        c₀ ⟨u, hu⟩ ∉ I₃ ∧ c₀ ⟨v, hv⟩ = c₀ ⟨u, hu⟩ ∧ u ≠ v ∧
        cls (c₀ ⟨u, hu⟩) = {⟨u, hu⟩, ⟨v, hv⟩} := fun u v huv ↦ by
    by_cases hu : u ∈ ({x}ᶜ : Set V)
    · dsimp only [m₀] at huv
      rw [dite_eq_left hu] at huv
      by_cases h : ((cls (c₀ ⟨u, hu⟩)).erase ⟨u, hu⟩).card = 1
      · rw [dite_eq_left h, Option.some.injEq] at huv
        set w' := (card_eq_one.mp h).choose
        have hspec : (cls (c₀ ⟨u, hu⟩)).erase ⟨u, hu⟩ = {w'} :=
          (card_eq_one.mp h).choose_spec
        have hv : v ∈ ({x}ᶜ : Set V) := huv ▸ w'.2
        have hw'_eq : w' = ⟨v, hv⟩ := Subtype.ext huv
        have hw'_mem : ⟨v, hv⟩ ∈ (cls (c₀ ⟨u, hu⟩)).erase ⟨u, hu⟩ := by
          rw [hspec, hw'_eq]; exact mem_singleton_self _
        have hvu' : (⟨v, hv⟩ : ({x}ᶜ : Set V)) ≠ ⟨u, hu⟩ := (mem_erase.mp hw'_mem).1
        have hvu : v ≠ u := fun heq ↦ hvu' (Subtype.ext heq)
        have hcv : c₀ ⟨v, hv⟩ = c₀ ⟨u, hu⟩ := (mem_filter.mp (mem_erase.mp hw'_mem).2).2
        have hu_in : (⟨u, hu⟩ : ({x}ᶜ : Set V)) ∈ cls (c₀ ⟨u, hu⟩) :=
          mem_filter.mpr ⟨mem_univ _, rfl⟩
        have hcl : cls (c₀ ⟨u, hu⟩) = {⟨u, hu⟩, ⟨v, hv⟩} := by
          rw [← insert_erase hu_in, hspec, hw'_eq]
        refine ⟨hu, hv, fun hi ↦ ?_, hcv, hvu.symm, hcl⟩
        rw [hI₃_def] at hi; have h3 : 3 ≤ (cls (c₀ ⟨u, hu⟩)).card := (mem_filter.mp hi).2
        rw [hcl, card_pair hvu'.symm] at h3; omega
      · rw [dite_eq_right h] at huv; cases huv
    · exfalso; dsimp only [m₀] at huv; rw [dite_eq_right hu] at huv; cases huv
  have hm₀ : Gᶜ.IsMatchOn W m₀ := by
    rw [isMatchOn_def]
    refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
    · obtain ⟨hu, hv, huI, hcv, hne, _⟩ := hm₀_spec u v huv
      exact ⟨(hW_iff u).mpr ⟨hu, huI⟩, (hW_iff v).mpr ⟨hv, hcv.symm ▸ huI⟩,
        ⟨hne, fun hadj ↦ c₀.valid (show (G.induce ({x}ᶜ : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj)
          hcv.symm⟩⟩
    · obtain ⟨hu, hv, _, hcv, hne, hcl⟩ := hm₀_spec u v huv
      have he : (cls (c₀ ⟨v, hv⟩)).erase ⟨v, hv⟩ = {⟨u, hu⟩} := by
        rw [hcv, hcl]; ext y; simp only [mem_erase, mem_insert, mem_singleton]
        exact ⟨fun ⟨hyv, h⟩ ↦ h.resolve_right hyv,
          fun h ↦ ⟨h ▸ fun heq ↦ hne (congrArg Subtype.val heq), Or.inl h⟩⟩
      have h1 : ((cls (c₀ ⟨v, hv⟩)).erase ⟨v, hv⟩).card = 1 := by rw [he, card_singleton]
      have hch := (card_eq_one.mp h1).choose_spec.symm.trans he
      dsimp only [m₀]; rw [dite_eq_left hv, dite_eq_left h1, Option.some.injEq]
      exact congrArg Subtype.val (singleton_injective hch)
  have hm₀_unm : unmatchedOn W m₀ = sings.card := by
    let fW : V → Fin k := fun v ↦ if hv : v ∈ ({x}ᶜ : Set V) then c₀ ⟨v, hv⟩ else 0
    have hbij : (W.filter fun v ↦ m₀ v = none).image fW = sings := by
      ext i; simp only [mem_image, mem_filter, sings, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ⟨v, ⟨hvW, hmv⟩, rfl⟩
        obtain ⟨hv, hvI⟩ := (hW_iff v).mp hvW
        change v ∈ ({x}ᶜ : Set V) at hv
        dsimp only [fW]; rw [dite_eq_left hv]
        have hv3 : ¬ 3 ≤ (cls (c₀ ⟨v, hv⟩)).card := fun h3 ↦
          hvI (hI₃_def ▸ mem_filter.mpr ⟨mem_univ _, h3⟩)
        have hne2 : (cls (c₀ ⟨v, hv⟩)).card ≠ 2 := fun h2 ↦ by
          have hv_in : (⟨v, hv⟩ : ({x}ᶜ : Set V)) ∈ cls (c₀ ⟨v, hv⟩) :=
            mem_filter.mpr ⟨mem_univ _, rfl⟩
          have he1 : ((cls (c₀ ⟨v, hv⟩)).erase ⟨v, hv⟩).card = 1 := by
            rw [card_erase_of_mem hv_in, h2]
          dsimp only [m₀] at hmv; rw [dite_eq_left hv, dite_eq_left he1] at hmv; cases hmv
        have hpos : 0 < (cls (c₀ ⟨v, hv⟩)).card := (hcls_ne (c₀ ⟨v, hv⟩)).card_pos
        omega
      · intro h1; obtain ⟨v', hv'⟩ := card_eq_one.mp h1
        have hmem : v' ∈ cls i := by rw [hv']; exact mem_singleton_self v'
        have hcv : c₀ v' = i := (mem_filter.mp hmem).2
        have hv_in : (⟨v'.1, v'.2⟩ : ({x}ᶜ : Set V)) ∈ cls (c₀ v') :=
          mem_filter.mpr ⟨mem_univ _, rfl⟩
        have he0 : ((cls (c₀ v')).erase v').card = 0 := by
          rw [card_erase_of_mem hv_in, hcv, h1]
        have hvW : v'.1 ∈ W := (hW_iff v'.1).mpr ⟨v'.2, fun hi ↦ by
          rw [hI₃_def] at hi; have h3 : 3 ≤ (cls (c₀ v')).card := (mem_filter.mp hi).2
          rw [hcv, h1] at h3; omega⟩
        exact ⟨v'.1, ⟨hvW, by
            dsimp only [m₀]; rw [dite_eq_left v'.2, dite_eq_right (by simp [he0])]⟩,
          by dsimp only [fW]; rw [dite_eq_left v'.2, hcv]⟩
    have hinj : Set.InjOn fW (W.filter fun v ↦ m₀ v = none : Set V) :=
      fun u hu v hv heq ↦ by
      have huW := (mem_filter.mp hu).1; have hvW := (mem_filter.mp hv).1
      obtain ⟨hu', _⟩ := (hW_iff u).mp huW; obtain ⟨hv', _⟩ := (hW_iff v).mp hvW
      change u ∈ ({x}ᶜ : Set V) at hu'; change v ∈ ({x}ᶜ : Set V) at hv'
      have hu_in : fW u ∈ sings := hbij ▸ mem_image_of_mem fW hu
      obtain ⟨w, hw⟩ := card_eq_one.mp (mem_filter.mp hu_in).2
      have hfu : fW u = c₀ ⟨u, hu'⟩ := by dsimp only [fW]; rw [dite_eq_left hu']
      have hfv : fW v = c₀ ⟨v, hv'⟩ := by dsimp only [fW]; rw [dite_eq_left hv']
      have huw : (⟨u, hu'⟩ : ({x}ᶜ : Set V)) ∈ cls (fW u) :=
        mem_filter.mpr ⟨mem_univ _, hfu.symm⟩
      have hvw : (⟨v, hv'⟩ : ({x}ᶜ : Set V)) ∈ cls (fW u) :=
        mem_filter.mpr ⟨mem_univ _, (heq.trans hfv).symm⟩
      rw [hw] at huw hvw
      exact congrArg Subtype.val ((mem_singleton.mp huw).trans (mem_singleton.mp hvw).symm)
    rw [unmatchedOn_def, ← hbij, card_image_of_injOn hinj]
  have hm₀_card : matchedOn W m₀ + 2 * I₃.card + 2 * unmatchedOn W m₀ = 2 * k := by
    let J := Finset.univ.filter fun i : Fin k ↦ i ∉ I₃
    let gW : V → Fin k := fun v ↦ if hv : v ∈ ({x}ᶜ : Set V) then c₀ ⟨v, hv⟩ else 0
    have hWsum : W.card = ∑ i ∈ J, (cls i).card := by
      have hfib := card_eq_sum_card_fiberwise (f := gW) (s := W) (t := J) fun v hv ↦ by
        obtain ⟨hvx, hcv⟩ := (hW_iff v).mp hv
        change v ∈ ({x}ᶜ : Set V) at hvx
        exact mem_filter.mpr ⟨mem_univ _, by dsimp only [gW]; rw [dite_eq_left hvx]; exact hcv⟩
      rw [hfib]; refine sum_congr rfl fun i hi ↦ ?_
      refine (card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ?_)).symm
      · have hcu : c₀ u = i := (mem_filter.mp hu).2
        have hiJ : i ∉ I₃ := (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨(hW_iff u.1).mpr ⟨u.2, hcu.symm ▸ hiJ⟩,
          by dsimp only [gW]; rw [dite_eq_left u.2, hcu]⟩
      · obtain ⟨hvW, hgv⟩ := mem_filter.mp hv
        obtain ⟨hvx, _⟩ := (hW_iff v).mp hvW
        change v ∈ ({x}ᶜ : Set V) at hvx
        dsimp only [gW] at hgv; rw [dite_eq_left hvx] at hgv
        exact ⟨⟨v, hvx⟩, mem_filter.mpr ⟨mem_univ _, hgv⟩, rfl⟩
    have hEq2 : ∑ i ∈ J, ((cls i).card + if i ∈ sings then 1 else 0) = 2 * J.card := by
      rw [sum_congr rfl (g := fun _ ↦ 2) fun i hi ↦ ?_, sum_const, smul_eq_mul, mul_comm]
      have hlt3 : ¬ 3 ≤ (cls i).card := fun h3 ↦
        (mem_filter.mp hi).2 (hI₃_def ▸ mem_filter.mpr ⟨mem_univ _, h3⟩)
      have hpos : 0 < (cls i).card := (hcls_ne i).card_pos
      by_cases h1 : i ∈ sings
      · simp only [h1, ↓reduceIte]; have := (mem_filter.mp h1).2; omega
      · simp only [h1, ↓reduceIte]
        have hne1 : (cls i).card ≠ 1 := fun h ↦ h1 (mem_filter.mpr ⟨mem_univ _, h⟩)
        omega
    have hsubJ : sings ⊆ J := fun i hi ↦ mem_filter.mpr ⟨mem_univ i, fun h3 ↦ by
      rw [hI₃_def] at h3; have h1 : (cls i).card = 1 := (mem_filter.mp hi).2
      have h3' : 3 ≤ (cls i).card := (mem_filter.mp h3).2; omega⟩
    rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsubJ] at hEq2
    simp only [Nat.cast_id] at hEq2
    have hJI3 : I₃.card + J.card = k := by
      have := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (p := fun i ↦ i ∈ I₃)
      simp only [card_univ, Fintype.card_fin] at this
      rw [show (Finset.univ.filter fun i : Fin k ↦ i ∈ I₃) = I₃ by ext; simp] at this; exact this
    have := matchedOn_add_unmatchedOn W m₀; omega
  have hm₀_max : matchedOn W m₀ = Gᶜ.maxMatchedOn W := by
    refine le_antisymm (matchedOn_le_maxMatchedOn hm₀) ?_
    obtain ⟨m, hm, hmmax⟩ := Gᶜ.exists_isMatchOn_maxMatchedOn W
    obtain ⟨hval, hcard⟩ := matchColor_props c₀ I₃ hI₃_ne W hW_iff hm
    have hge : k ≤ (Finset.univ.image (matchColor c₀ I₃ m)).card := by
      by_contra hlt'; exact hnot_G' ((colorable_of_adj_ne _ hval).mono (by omega))
    have := matchedOn_add_unmatchedOn W m
    have := matchedOn_add_unmatchedOn W m₀; omega
  exact ⟨m₀, hm₀, hm₀_unm, hm₀_card, hm₀_max⟩

private lemma stehlik_no_edge_D_to_compl_W [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {x : V} (hnot_G : ¬ G.Colorable k)
    (hnot_G' : ¬ (G.induce ({x}ᶜ : Set V)).Colorable (k - 1))
    (c₀ : (G.induce ({x}ᶜ : Set V)).Coloring (Fin k))
    (hcls_ne : ∀ i : Fin k, (Finset.univ.filter fun v ↦ c₀ v = i).Nonempty)
    (hs₀_min : ∀ c : (G.induce ({x}ᶜ : Set V)).Coloring (Fin k),
      (Finset.univ.filter fun i : Fin k ↦
        (Finset.univ.filter fun v ↦ c₀ v = i).card = 1).card ≤
      (Finset.univ.filter fun i : Fin k ↦
        (Finset.univ.filter fun v ↦ c v = i).card = 1).card)
    {I₃ : Finset (Fin k)}
    (hI₃_def : I₃ = Finset.univ.filter fun i ↦
      3 ≤ (Finset.univ.filter fun v ↦ c₀ v = i).card)
    {W : Finset V} (hW_iff : ∀ v, v ∈ W ↔ ∃ hv : v ≠ x, c₀ ⟨v, hv⟩ ∉ I₃)
    {m₀ : V → Option V} (hm₀_unm : unmatchedOn W m₀ = (Finset.univ.filter fun i : Fin k ↦
      (Finset.univ.filter fun v ↦ c₀ v = i).card = 1).card)
    (hm₀_card : matchedOn W m₀ + 2 * I₃.card + 2 * unmatchedOn W m₀ = 2 * k)
    (hm₀_max : matchedOn W m₀ = Gᶜ.maxMatchedOn W) :
    ∀ d ∈ Gᶜ.gallaiEdmondsD W, ∀ v : V, Gᶜ.Adj d v → v ∈ W := by
  classical
  have hI₃_ne : ∀ i ∈ I₃, ∃ v, c₀ v = i := fun i _ ↦ by
    obtain ⟨v, hv⟩ := hcls_ne i; exact ⟨v, (mem_filter.mp hv).2⟩
  intro d hdD v hadj
  obtain ⟨hdW, m, hm, hmmax, hmd⟩ := mem_gallaiEdmondsD.mp hdD
  have hm' := (isMatchOn_def Gᶜ W m).mp hm
  obtain ⟨hd_ne, hdI⟩ := (hW_iff d).mp hdW
  obtain ⟨hval, hcard⟩ := matchColor_props c₀ I₃ hI₃_ne W hW_iff hm
  have hadd := matchedOn_add_unmatchedOn W m
  have hadd0 := matchedOn_add_unmatchedOn W m₀
  have himg_k : (Finset.univ.image (matchColor c₀ I₃ m)).card = k := by omega
  have hfd : matchColor c₀ I₃ m ⟨d, hd_ne⟩ = Sum.inr {d} := by
    simp [matchColor, hdI, matchClass, hmd]
  have hfibS : ∀ w : ({x}ᶜ : Set V), matchColor c₀ I₃ m w = Sum.inr {d} → w.1 = d :=
    fun w hw ↦ by
    by_cases hwI : c₀ w ∈ I₃
    · simp only [matchColor, hwI, ↓reduceIte] at hw; cases hw
    · simp only [matchColor, hwI, ↓reduceIte, Sum.inr.injEq] at hw
      cases hmw : m w.1 with
      | none => simpa [matchClass, hmw] using hw
      | some z =>
        simp only [matchClass, hmw] at hw; have hc := congrArg card hw
        rw [card_pair (Gᶜ.ne_of_adj (hm'.1 w.1 z hmw).2.2), card_singleton] at hc; omega
  have hvx : v ≠ x := by
    intro hv_eq
    let g : V → Fin k ⊕ Finset V := fun u ↦
      if hu : u = x then Sum.inr {d} else matchColor c₀ I₃ m ⟨u, hu⟩
    have hg_val : ∀ u₁ u₂ : V, G.Adj u₁ u₂ → g u₁ ≠ g u₂ := fun u₁ u₂ hu₁₂ ↦ by
      by_cases h1 : u₁ = x <;> by_cases h2 : u₂ = x
      · exact absurd (h1.trans h2.symm) (G.ne_of_adj hu₁₂)
      · rw [h1] at hu₁₂
        dsimp only [g]; rw [dite_eq_left h1, dite_eq_right h2]
        intro heq; rw [hv_eq] at hadj
        exact hadj.2 ((hfibS ⟨u₂, h2⟩ heq.symm) ▸ hu₁₂.symm)
      · rw [h2] at hu₁₂
        dsimp only [g]; rw [dite_eq_right h1, dite_eq_left h2]
        intro heq; rw [hv_eq] at hadj
        exact hadj.2 ((hfibS ⟨u₁, h1⟩ heq) ▸ hu₁₂)
      · dsimp only [g]; rw [dite_eq_right h1, dite_eq_right h2]
        exact hval ⟨u₁, h1⟩ ⟨u₂, h2⟩ hu₁₂
    have hg_sub : Finset.univ.image g ⊆ Finset.univ.image (matchColor c₀ I₃ m) := by
      intro _ hz; obtain ⟨u, _, rfl⟩ := mem_image.mp hz
      by_cases hu : u = x
      · refine mem_image.mpr ⟨⟨d, hd_ne⟩, mem_univ _, ?_⟩
        dsimp only [g]; rw [dite_eq_left hu, hfd]
      · refine mem_image.mpr ⟨⟨u, hu⟩, mem_univ _, ?_⟩
        dsimp only [g]; rw [dite_eq_right hu]
    exact hnot_G ((colorable_of_adj_ne g hg_val).mono ((card_le_card hg_sub).trans_eq himg_k))
  by_contra hvW
  have hvI : c₀ ⟨v, hvx⟩ ∈ I₃ := by
    by_contra hvI'; exact hvW ((hW_iff v).mpr ⟨hvx, hvI'⟩)
  let u' : ({x}ᶜ : Set V) := ⟨v, hvx⟩
  let d' : ({x}ᶜ : Set V) := ⟨d, hd_ne⟩
  let f' := Function.update (matchColor c₀ I₃ m) u' (Sum.inr {d})
  have hf'_val : ∀ v₁ v₂ : ({x}ᶜ : Set V),
      (G.induce ({x}ᶜ : Set V)).Adj v₁ v₂ → f' v₁ ≠ f' v₂ := fun v₁ v₂ huv ↦ by
    by_cases h1 : v₁ = u'
    · subst h1
      simp only [f', Function.update_self,
        Function.update_of_ne ((G.induce ({x}ᶜ : Set V)).ne_of_adj huv).symm]
      intro heq; exact hadj.2 ((hfibS v₂ heq.symm) ▸ huv.symm)
    · by_cases h2 : v₂ = u'
      · subst h2; simp only [f', Function.update_self, Function.update_of_ne h1]
        intro heq; exact hadj.2 ((hfibS v₁ heq) ▸ huv)
      · simp only [f', Function.update_of_ne h1, Function.update_of_ne h2]
        exact hval v₁ v₂ huv
  have hf'_sub : Finset.univ.image f' ⊆ Finset.univ.image (matchColor c₀ I₃ m) := by
    intro _ hz; obtain ⟨w, _, rfl⟩ := mem_image.mp hz
    by_cases hwu : w = u'
    · subst hwu; exact mem_image.mpr ⟨d', mem_univ _, by simpa [f', d'] using hfd⟩
    · exact mem_image.mpr ⟨w, mem_univ w, by simp [f', Function.update_of_ne hwu]⟩
  have hf'_k : (Finset.univ.image f').card = k := by
    have hle := (card_le_card hf'_sub).trans_eq himg_k
    have hge : k ≤ (Finset.univ.image f').card := by
      by_contra hlt'; exact hnot_G' ((colorable_of_adj_ne f' hf'_val).mono (by omega))
    omega
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe (Finset.univ.image f')).trans hf'_k)
  let c' : (G.induce ({x}ᶜ : Set V)).Coloring (Fin k) := Coloring.mk
    (fun w ↦ e ⟨f' w, mem_image_of_mem f' (mem_univ w)⟩)
    fun huv heq ↦ hf'_val _ _ huv (congrArg Subtype.val (e.injective heq))
  let sings' : Finset (Fin k) :=
    Finset.univ.filter fun i ↦ (Finset.univ.filter fun w ↦ c' w = i).card = 1
  have hsub_s : sings'.image (fun i ↦ (e.symm i).1) ⊆
      ((W.filter fun w ↦ m w = none).erase d).image fun y ↦ Sum.inr {y} := by
    intro z hz; obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    have hfeq : Finset.univ.filter (fun w ↦ f' w = (e.symm i).1) =
        Finset.univ.filter fun w ↦ c' w = i := by
      ext w; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h ↦ by
          change e ⟨f' w, _⟩ = i; apply e.symm.injective; exact Subtype.ext (by simpa using h),
        fun h ↦ by
          change e ⟨f' w, _⟩ = i at h; have := congrArg (fun j ↦ (e.symm j).1) h
          simpa using this⟩
    have h1 : (Finset.univ.filter fun w ↦ f' w = (e.symm i).1).card = 1 :=
      hfeq.symm ▸ (mem_filter.mp hi).2
    have hne_d : (e.symm i).1 ≠ Sum.inr {d} := fun heq ↦ by
      have hud : u' ≠ d' := fun h ↦ hdI (congrArg c₀ h ▸ hvI)
      have h2 : ({u', d'} : Finset ({x}ᶜ : Set V)) ⊆
          Finset.univ.filter fun w ↦ f' w = Sum.inr {d} := by
        intro w hw; rcases mem_insert.mp hw with rfl | hwd
        · exact mem_filter.mpr ⟨mem_univ _, by simp [f']⟩
        · rw [mem_singleton.mp hwd]
          exact mem_filter.mpr ⟨mem_univ _,
            by simpa [f', Function.update_of_ne hud.symm, d'] using hfd⟩
      have := card_le_card h2; rw [card_pair hud, ← heq, h1] at this; omega
    obtain ⟨w, _, hwEq⟩ := mem_image.mp (hf'_sub (e.symm i).2)
    by_cases hwI : c₀ w ∈ I₃
    · have heqI : (e.symm i).1 = Sum.inl (c₀ w) := by simpa [matchColor, hwI] using hwEq.symm
      have hsub3 : (Finset.univ.filter fun y ↦ c₀ y = c₀ w).erase u' ⊆
          Finset.univ.filter fun y ↦ f' y = Sum.inl (c₀ w) := fun y hy ↦ by
        obtain ⟨hyu, hcy⟩ := mem_erase.mp hy
        exact mem_filter.mpr ⟨mem_univ y, by
          simp [f', Function.update_of_ne hyu, matchColor, (mem_filter.mp hcy).2, hwI]⟩
      have h3 : 3 ≤ (Finset.univ.filter fun y ↦ c₀ y = c₀ w).card := by
        rw [hI₃_def] at hwI; exact (mem_filter.mp hwI).2
      have hge2 : 2 ≤ ((Finset.univ.filter fun y ↦ c₀ y = c₀ w).erase u').card := by
        by_cases hu'' : u' ∈ Finset.univ.filter fun y ↦ c₀ y = c₀ w
        · rw [card_erase_of_mem hu'']; omega
        · rw [erase_eq_of_notMem hu'']; omega
      have := card_le_card hsub3; rw [← heqI, h1] at this; omega
    · have hwW := (hW_iff w.1).mpr ⟨w.2, hwI⟩
      cases hmw : m w.1 with
      | none =>
        have heqS : (e.symm i).1 = Sum.inr {w.1} := by
          simpa [matchColor, hwI, matchClass, hmw] using hwEq.symm
        have hwd : w.1 ≠ d := fun h ↦ hne_d (heqS.trans (by rw [h]))
        exact mem_image.mpr ⟨w.1, mem_erase.mpr ⟨hwd, mem_filter.mpr ⟨hwW, hmw⟩⟩, heqS.symm⟩
      | some z =>
        have hzW := (hm'.1 w.1 z hmw).2.1
        obtain ⟨hz_ne, hzI⟩ := (hW_iff z).mp hzW
        let z' : ({x}ᶜ : Set V) := ⟨z, hz_ne⟩
        have heqE : (e.symm i).1 = Sum.inr {w.1, z} := by
          simpa [matchColor, hwI, matchClass, hmw] using hwEq.symm
        have hwu : w ≠ u' := fun h ↦ hwI (congrArg c₀ h ▸ hvI)
        have hzu : z' ≠ u' := fun h ↦ hzI (congrArg c₀ h ▸ hvI)
        have hwz' : w ≠ z' := fun h ↦ Gᶜ.ne_of_adj (hm'.1 w.1 z hmw).2.2 (congrArg Subtype.val h)
        have h2 : ({w, z'} : Finset ({x}ᶜ : Set V)) ⊆
            Finset.univ.filter fun y ↦ f' y = Sum.inr {w.1, z} := by
          intro y hy; rcases mem_insert.mp hy with rfl | hyz
          · exact mem_filter.mpr ⟨mem_univ _,
              by simp [f', Function.update_of_ne hwu, matchColor, hwI, matchClass, hmw]⟩
          · rw [mem_singleton.mp hyz]
            exact mem_filter.mpr ⟨mem_univ _,
              by simp [f', Function.update_of_ne hzu, matchColor, hzI, matchClass,
                hm'.2 w.1 z hmw, pair_comm, z']⟩
        have := card_le_card h2; rw [card_pair hwz', ← heqE, h1] at this; omega
  have hle := (card_le_card hsub_s).trans card_image_le
  rw [card_image_of_injective _ (fun _ _ h ↦ e.symm.injective (Subtype.ext h)),
    card_erase_of_mem (mem_filter.mpr ⟨hdW, hmd⟩)] at hle
  have hmin : unmatchedOn W m₀ ≤ sings'.card := hm₀_unm.symm ▸ hs₀_min c'
  have hpos_m : 1 ≤ unmatchedOn W m := by
    rw [unmatchedOn_def]; exact Finset.card_pos.mpr ⟨d, mem_filter.mpr ⟨hdW, hmd⟩⟩
  rw [← unmatchedOn_def] at hle; omega

private lemma stehlik_comp_bound [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {x : V}
    (hnot_G' : ¬ (G.induce ({x}ᶜ : Set V)).Colorable (k - 1))
    (c₀ : (G.induce ({x}ᶜ : Set V)).Coloring (Fin k))
    {I₃ : Finset (Fin k)} (hI₃_ne : ∀ i ∈ I₃, ∃ v, c₀ v = i)
    {W : Finset V} (hW_iff : ∀ v, v ∈ W ↔ ∃ hv : v ≠ x, c₀ ⟨v, hv⟩ ∉ I₃)
    {m₀ : V → Option V}
    (hm₀_card : matchedOn W m₀ + 2 * I₃.card + 2 * unmatchedOn W m₀ = 2 * k)
    (hm₀_max : matchedOn W m₀ = Gᶜ.maxMatchedOn W)
    {a : V} (haA : a ∈ Gᶜ.gallaiEdmondsA W)
    (cQ : (G.induce ({a}ᶜ : Set V)).Coloring (Fin k))
    {K : Finset V} (hK : K ∈ Gᶜ.gallaiEdmondsComps W) :
    let Qcls (j : Fin k) : Finset V :=
      Finset.univ.filter fun v ↦ ∃ hv : v ≠ a, cQ ⟨v, hv⟩ = j
    K.card + 1 ≤ 2 * ((Finset.univ.filter fun j : Fin k ↦
      (Qcls j ∩ Gᶜ.gallaiEdmondsD W).Nonempty).filter fun j ↦ (Qcls j ∩ K).Nonempty).card := by
  classical
  let D := Gᶜ.gallaiEdmondsD W
  let Qcls (j : Fin k) : Finset V := Finset.univ.filter fun v ↦ ∃ hv : v ≠ a, cQ ⟨v, hv⟩ = j
  let JK : Finset (Fin k) :=
    (Finset.univ.filter fun j : Fin k ↦ (Qcls j ∩ D).Nonempty).filter fun j ↦
      (Qcls j ∩ K).Nonempty
  obtain ⟨hCbasic, _, _, _⟩ := Gᶜ.gallaiEdmondsComps_props W
  obtain ⟨x₀, hx₀K⟩ := (hCbasic K hK).1
  obtain ⟨_, mx, hmx, hmxmax, hmx0⟩ := mem_gallaiEdmondsD.mp ((hCbasic K hK).2.1 hx₀K)
  obtain ⟨_, htK⟩ := Gᶜ.gallai_edmonds_tightness hmx hmxmax
  obtain ⟨_, _, huniq⟩ := htK K hK
  have hmx_stay : ∀ u ∈ K, ∀ y, mx u = some y → y ∈ K := fun u huK y huy ↦
    by_contra fun hyK ↦ by
      have h1 := huniq u ⟨huK, Or.inr ⟨y, huy, hyK⟩⟩
      have h2 := huniq x₀ ⟨hx₀K, Or.inl hmx0⟩
      rw [h1.trans h2.symm, hmx0] at huy; cases huy
  have hmx_unm : unmatchedOn K mx = 1 := by
    have hsub : K.filter (fun z ↦ mx z = none) = {x₀} := by
      ext z; simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hzK, hmz⟩ ↦ (huniq z ⟨hzK, Or.inl hmz⟩).trans
          (huniq x₀ ⟨hx₀K, Or.inl hmx0⟩).symm,
        fun h ↦ ⟨h ▸ hx₀K, h ▸ hmx0⟩⟩
    rw [unmatchedOn_def, hsub, card_singleton]
  obtain ⟨hval_mx, hcard_mx⟩ := matchColor_props c₀ I₃ hI₃_ne W hW_iff hmx
  have hfx_k : (Finset.univ.image (matchColor c₀ I₃ mx)).card = k := by
    have := matchedOn_add_unmatchedOn W mx; have := matchedOn_add_unmatchedOn W m₀; omega
  let g : ({x}ᶜ : Set V) → (Fin k ⊕ Finset V) ⊕ Fin k := fun v ↦
    if hv : v.1 ∈ K then
      Sum.inr (cQ ⟨v.1, fun h ↦ (mem_gallaiEdmondsA.mp haA).2.1 (h ▸ (hCbasic K hK).2.1 hv)⟩)
    else Sum.inl (matchColor c₀ I₃ mx v)
  have hg_val : ∀ u v : ({x}ᶜ : Set V), (G.induce ({x}ᶜ : Set V)).Adj u v → g u ≠ g v :=
    fun u v huv ↦ by
    simp only [g]; split_ifs with hu hv hv
    · exact Sum.inr_injective.ne (cQ.valid huv)
    · exact Sum.inr_ne_inl
    · exact Sum.inl_ne_inr
    · exact Sum.inl_injective.ne (hval_mx u v huv)
  have hg_ge : k ≤ (Finset.univ.image g).card := by
    by_contra hlt'; exact hnot_G' ((colorable_of_adj_ne g hg_val).mono (by omega))
  let K' : Finset ({x}ᶜ : Set V) := Finset.univ.filter fun v ↦ v.1 ∈ K
  have hK'card : K'.card = K.card := by
    refine card_bij (fun v _ ↦ v.1) (fun v hv ↦ (mem_filter.mp hv).2)
      (fun v₁ _ v₂ _ h ↦ Subtype.ext h) fun u hu ↦ ?_
    obtain ⟨hu', _⟩ := (hW_iff u).mp (Gᶜ.gallaiEdmondsD_subset W ((hCbasic K hK).2.1 hu))
    exact ⟨⟨u, hu'⟩, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩
  have hK_disj : Disjoint (K'.image (matchColor c₀ I₃ mx))
      ((Finset.univ \ K').image (matchColor c₀ I₃ mx)) := by
    refine Finset.disjoint_left.mpr fun _ hz1 hz2 ↦ ?_
    obtain ⟨u, huK', rfl⟩ := mem_image.mp hz1
    obtain ⟨v, hvNot, heq⟩ := mem_image.mp hz2
    have huK : u.1 ∈ K := (mem_filter.mp huK').2
    have hvK : v.1 ∉ K := fun h ↦ (mem_sdiff.mp hvNot).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨_, huI⟩ := (hW_iff u.1).mp (Gᶜ.gallaiEdmondsD_subset W ((hCbasic K hK).2.1 huK))
    simp only [matchColor, huI, ↓reduceIte] at heq
    by_cases hvI : c₀ v ∈ I₃
    · simp [hvI] at heq
    · simp only [hvI, ↓reduceIte, Sum.inr.injEq] at heq
      have hv_mem : v.1 ∈ matchClass mx u.1 := by
        rw [← heq]; cases hmv : mx v.1 <;> simp [matchClass, hmv]
      cases hmu : mx u.1 with
      | none => simp only [matchClass, hmu, mem_singleton] at hv_mem; exact hvK (hv_mem ▸ huK)
      | some w =>
        simp only [matchClass, hmu, mem_insert, mem_singleton] at hv_mem
        exact hvK (hv_mem.elim (· ▸ huK) (· ▸ hmx_stay u.1 huK w hmu))
  have hK_img : 2 * (K'.image (matchColor c₀ I₃ mx)).card = K.card + 1 := by
    have heq : K'.image (matchColor c₀ I₃ mx) = (K.image (matchClass mx)).image Sum.inr := by
      ext z; simp only [mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hvK : v.1 ∈ K := (mem_filter.mp hv).2
        obtain ⟨_, hvI⟩ := (hW_iff v.1).mp (Gᶜ.gallaiEdmondsD_subset W ((hCbasic K hK).2.1 hvK))
        exact ⟨matchClass mx v.1, ⟨v.1, hvK, rfl⟩, by simp [matchColor, hvI]⟩
      · rintro ⟨S, ⟨u, huK, rfl⟩, rfl⟩
        obtain ⟨hu', huI⟩ := (hW_iff u).mp (Gᶜ.gallaiEdmondsD_subset W ((hCbasic K hK).2.1 huK))
        exact ⟨⟨u, hu'⟩, mem_filter.mpr ⟨mem_univ _, huK⟩, by simp [matchColor, huI]⟩
    rw [heq, card_image_of_injective _ Sum.inr_injective,
      card_image_matchClass_mul_two hmx K hmx_stay]
    have := matchedOn_add_unmatchedOn K mx; omega
  have hg_sub : Finset.univ.image g ⊆
      ((Finset.univ \ K').image (matchColor c₀ I₃ mx)).image Sum.inl ∪ JK.image Sum.inr := by
    intro _ hz; obtain ⟨v, _, rfl⟩ := mem_image.mp hz
    by_cases hv : v.1 ∈ K
    · have hva : v.1 ≠ a := fun h ↦ (mem_gallaiEdmondsA.mp haA).2.1 (h ▸ (hCbasic K hK).2.1 hv)
      refine mem_union_right _
        (mem_image.mpr ⟨cQ ⟨v.1, hva⟩, ?_, by simp only [g, dite_eq_left hv]⟩)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, v.1, mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ v.1, hva, rfl⟩, (hCbasic K hK).2.1 hv⟩⟩,
        v.1, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v.1, hva, rfl⟩, hv⟩⟩
    · refine mem_union_left _ (mem_image.mpr ⟨matchColor c₀ I₃ mx v, ?_,
        by simp only [g, dite_eq_right hv]⟩)
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ v, fun h ↦ hv (mem_filter.mp h).2⟩)
  have hle := (card_le_card hg_sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective] at hle
  have hfx_split : (K'.image (matchColor c₀ I₃ mx)).card +
      ((Finset.univ \ K').image (matchColor c₀ I₃ mx)).card = k := by
    rw [← card_union_of_disjoint hK_disj, ← image_union, union_sdiff_of_subset (subset_univ K'),
      hfx_k]
  change K.card + 1 ≤ 2 * JK.card; omega

private lemma stehlik_partB_bound [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hnot_G : ¬ G.Colorable k) {W : Finset V} {m₀ : V → Option V}
    (hm₀ : Gᶜ.IsMatchOn W m₀) (hm₀_max : matchedOn W m₀ = Gᶜ.maxMatchedOn W)
    (hN_D : ∀ d ∈ Gᶜ.gallaiEdmondsD W, ∀ v : V,
      Gᶜ.Adj d v → v ∈ Gᶜ.gallaiEdmondsD W ∪ Gᶜ.gallaiEdmondsA W)
    {a : V} (haA : a ∈ Gᶜ.gallaiEdmondsA W)
    (cQ : (G.induce ({a}ᶜ : Set V)).Coloring (Fin k)) :
    let D := Gᶜ.gallaiEdmondsD W
    let A := Gᶜ.gallaiEdmondsA W
    let Qcls (j : Fin k) : Finset V :=
      Finset.univ.filter fun v ↦ ∃ hv : v ≠ a, cQ ⟨v, hv⟩ = j
    2 * (k + 1) ≤ D.card + A.card + unmatchedOn W m₀ +
      2 * (Finset.univ.filter fun j : Fin k ↦ ¬ (Qcls j ∩ D).Nonempty).card := by
  classical
  let D := Gᶜ.gallaiEdmondsD W; let A := Gᶜ.gallaiEdmondsA W
  let Qcls (j : Fin k) : Finset V := Finset.univ.filter fun v ↦ ∃ hv : v ≠ a, cQ ⟨v, hv⟩ = j
  let J₂ : Finset (Fin k) := Finset.univ.filter fun j ↦ ¬ (Qcls j ∩ D).Nonempty
  have hm₀' := (isMatchOn_def Gᶜ W m₀).mp hm₀
  obtain ⟨hA_m0, _⟩ := Gᶜ.gallai_edmonds_tightness hm₀ hm₀_max
  have hDA_closed : ∀ u ∈ D ∪ A, ∀ y, m₀ u = some y → y ∈ D ∪ A := fun u hu y huy ↦ by
    rcases mem_union.mp hu with huD | huA
    · exact hN_D u huD y (hm₀'.1 u y huy).2.2
    · obtain ⟨v, hvD, hmv⟩ := hA_m0 u huA
      rw [huy] at hmv; cases hmv; exact mem_union_left _ hvD
  let h : V → Finset V ⊕ Fin k := fun v ↦
    if hv : v ∈ D ∪ A then Sum.inl (matchClass m₀ v)
    else Sum.inr (cQ ⟨v, fun heq ↦ hv (heq ▸ mem_union_right _ haA)⟩)
  have hh_val : ∀ u v, G.Adj u v → h u ≠ h v := fun u v huv ↦ by
    simp only [h]; split_ifs with hu hv hv
    · exact Sum.inl_injective.ne (matchClass_ne_of_adj hm₀ huv)
    · exact Sum.inl_ne_inr
    · exact Sum.inr_ne_inl
    · exact Sum.inr_injective.ne (cQ.valid huv)
  have hh_ge : k + 1 ≤ (Finset.univ.image h).card := by
    by_contra hlt'; exact hnot_G ((colorable_of_adj_ne h hh_val).mono (by omega))
  have hh_sub : Finset.univ.image h ⊆
      ((D ∪ A).image (matchClass m₀)).image Sum.inl ∪ J₂.image Sum.inr := by
    intro _ hz; obtain ⟨v, _, rfl⟩ := mem_image.mp hz
    by_cases hv : v ∈ D ∪ A
    · exact mem_union_left _ (mem_image.mpr
        ⟨matchClass m₀ v, mem_image_of_mem _ hv, by simp only [h, dite_eq_left hv]⟩)
    · have hva : v ≠ a := fun heq ↦ hv (heq ▸ mem_union_right _ haA)
      refine mem_union_right _ (mem_image.mpr ⟨cQ ⟨v, hva⟩, ?_, by simp only [h, dite_eq_right hv]⟩)
      refine mem_filter.mpr ⟨mem_univ _, fun ⟨d, hd⟩ ↦ ?_⟩
      obtain ⟨hdQ, hdD⟩ := mem_inter.mp hd; obtain ⟨hda, hcd⟩ := (mem_filter.mp hdQ).2
      have hdv : d ≠ v := fun heq ↦ hv (heq ▸ mem_union_left _ hdD)
      exact hv (hN_D d hdD v ⟨hdv, fun hadj ↦ cQ.valid
        (show (G.induce ({a}ᶜ : Set V)).Adj ⟨d, hda⟩ ⟨v, hva⟩ from hadj) hcd⟩)
  have hDA_unm : unmatchedOn (D ∪ A) m₀ = unmatchedOn W m₀ := by
    rw [unmatchedOn_def, unmatchedOn_def]; congr 1; ext y; simp only [mem_filter, mem_union]
    exact ⟨fun ⟨hy, hmy⟩ ↦ ⟨hy.elim (fun hD ↦ Gᶜ.gallaiEdmondsD_subset W hD)
        (fun hA ↦ Gᶜ.gallaiEdmondsA_subset W hA), hmy⟩,
      fun ⟨hyW, hmy⟩ ↦ ⟨Or.inl (mem_gallaiEdmondsD.mpr ⟨hyW, m₀, hm₀, hm₀_max, hmy⟩), hmy⟩⟩
  have hDA_disj : Disjoint D A := Gᶜ.disjoint_gallaiEdmondsD_gallaiEdmondsA W
  have hle_h := (card_le_card hh_sub).trans (card_union_le _ _)
  rw [card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective] at hle_h
  have hDA_mc := card_image_matchClass_mul_two hm₀ (D ∪ A) hDA_closed
  have hDA_add := matchedOn_add_unmatchedOn (D ∪ A) m₀
  rw [card_union_of_disjoint hDA_disj] at hDA_add
  change 2 * (k + 1) ≤ D.card + A.card + unmatchedOn W m₀ + 2 * J₂.card; omega

end StehlikHelpers

section StehlikMain

variable {V : Type*}

/-- **Stehlík's Coloring Theorem (2003)**: if `G` is a finite `k`-vertex-critical simple graph whose
complement `Gᶜ` is connected, then for every vertex `x : V`, the deleted graph `G - x` admits a
proper `(k - 1)`-coloring in which every color class has cardinality at least `2`. -/
theorem IsVertexCritical.exists_coloring_induce_compl_singleton_two_le_card_of_connected_compl
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hcrit : G.IsVertexCritical k) (hconn : Gᶜ.Connected) (x : V) :
    ∃ c : (G.induce ({x}ᶜ : Set V)).Coloring (Fin (k - 1)),
      ∀ i : Fin (k - 1), 2 ≤ (Finset.univ.filter fun v ↦ c v = i).card := by
  classical
  cases k with
  | zero => exact False.elim ((isVertexCritical_zero_iff.mp hcrit).false x)
  | succ k' =>
    cases k' with
    | zero =>
      have hsub : Subsingleton V := (isVertexCritical_one_iff.mp hcrit).2
      exact ⟨Coloring.mk (fun v ↦ False.elim (v.2 (Subsingleton.elim v.1 x)))
        (fun {u} ↦ False.elim (u.2 (Subsingleton.elim u.1 x))), fun i ↦ i.elim0⟩
    | succ m =>
      set k := m + 1
      change ∃ c : (G.induce ({x}ᶜ : Set V)).Coloring (Fin k),
        ∀ i : Fin k, 2 ≤ (Finset.univ.filter fun v ↦ c v = i).card
      obtain ⟨hnot_G, hdel⟩ := isVertexCritical_succ_iff_colorable.mp hcrit
      have hnot_G' : ¬ (G.induce ({x}ᶜ : Set V)).Colorable (k - 1) := fun h ↦
        hnot_G (colorable_succ_of_colorable_induce_compl_singleton h)
      let cls (c : (G.induce ({x}ᶜ : Set V)).Coloring (Fin k)) (i : Fin k) :
          Finset ({x}ᶜ : Set V) :=
        Finset.univ.filter fun v ↦ c v = i
      have hcls_ne : ∀ (c : (G.induce ({x}ᶜ : Set V)).Coloring (Fin k)) (i : Fin k),
          (cls c i).Nonempty := fun c i ↦ by
        by_contra hne; rw [not_nonempty_iff_eq_empty] at hne
        have hsub : Finset.univ.image c ⊆ Finset.univ.erase i := fun _ hj ↦ by
          obtain ⟨v, _, rfl⟩ := mem_image.mp hj
          refine mem_erase.mpr ⟨fun heq ↦ ?_, mem_univ _⟩
          have : v ∈ cls c i := mem_filter.mpr ⟨mem_univ v, heq⟩
          rw [hne] at this; exact notMem_empty v this
        exact hnot_G' ((colorable_of_adj_ne c fun _ _ h ↦ c.valid h).mono
          ((card_le_card hsub).trans (by simp [card_erase_of_mem])))
      let sings (c : (G.induce ({x}ᶜ : Set V)).Coloring (Fin k)) : Finset (Fin k) :=
        Finset.univ.filter fun i ↦ (cls c i).card = 1
      have hSex : ∃ s, ∃ c : (G.induce ({x}ᶜ : Set V)).Coloring (Fin k),
          (sings c).card = s := by
        obtain ⟨c⟩ := hdel x; exact ⟨(sings c).card, c, rfl⟩
      let s₀ := Nat.find hSex
      obtain ⟨c₀, hc₀s⟩ := Nat.find_spec hSex
      have hs₀_min : ∀ c : (G.induce ({x}ᶜ : Set V)).Coloring (Fin k),
          s₀ ≤ (sings c).card := fun c ↦ Nat.find_min' hSex ⟨c, rfl⟩
      by_cases hs₀ : s₀ = 0
      · refine ⟨c₀, fun i ↦ ?_⟩
        have hpos : 0 < (cls c₀ i).card := (hcls_ne c₀ i).card_pos
        have hne1 : (cls c₀ i).card ≠ 1 := fun h1 ↦ by
          have hi : i ∈ sings c₀ := mem_filter.mpr ⟨mem_univ i, h1⟩
          have : (sings c₀).card = 0 := hc₀s.trans hs₀
          rw [card_eq_zero.mp this] at hi; exact notMem_empty i hi
        change 2 ≤ (cls c₀ i).card; omega
      · exfalso
        have hs₀_pos : 1 ≤ s₀ := Nat.pos_of_ne_zero hs₀
        let I₃ : Finset (Fin k) := Finset.univ.filter fun i ↦ 3 ≤ (cls c₀ i).card
        let W : Finset V := (Finset.univ.erase x).filter fun v ↦
          ∃ hv : v ≠ x, c₀ ⟨v, hv⟩ ∉ I₃
        have hI₃_ne : ∀ i ∈ I₃, ∃ v, c₀ v = i := fun i _ ↦ by
          obtain ⟨v, hv⟩ := hcls_ne c₀ i; exact ⟨v, (mem_filter.mp hv).2⟩
        have hW_iff : ∀ v, v ∈ W ↔ ∃ hv : v ≠ x, c₀ ⟨v, hv⟩ ∉ I₃ := fun v ↦ by
          simp only [W, mem_filter, mem_erase, ne_eq, mem_univ, and_true]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hv, hc⟩ ↦ ⟨hv, hv, hc⟩⟩
        obtain ⟨m₀, hm₀, hm₀_unm_raw, hm₀_card, hm₀_max⟩ :=
          stehlik_base_matching hnot_G' c₀ (hcls_ne c₀) rfl hW_iff
        have hm₀_unm : unmatchedOn W m₀ = s₀ := hm₀_unm_raw.trans hc₀s
        let D := Gᶜ.gallaiEdmondsD W; let A := Gᶜ.gallaiEdmondsA W
        have hno_compl_W : ∀ d ∈ D, ∀ v : V, Gᶜ.Adj d v → v ∈ W :=
          stehlik_no_edge_D_to_compl_W hnot_G hnot_G' c₀ (hcls_ne c₀)
            (fun c ↦ hc₀s.symm ▸ hs₀_min c) rfl hW_iff hm₀_unm_raw hm₀_card hm₀_max
        obtain ⟨_, hform⟩ := Gᶜ.gallai_edmonds_structure W
        obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := Gᶜ.gallaiEdmondsComps_props W
        change W.card + A.card = Gᶜ.maxMatchedOn W + (Gᶜ.gallaiEdmondsComps W).card at hform
        have hcD_eq : (Gᶜ.gallaiEdmondsComps W).card = s₀ + A.card := by
          have := matchedOn_add_unmatchedOn W m₀; omega
        have hN_D : ∀ d ∈ D, ∀ v : V, Gᶜ.Adj d v → v ∈ D ∪ A := fun d hdD v hadj ↦ by
          have hvW : v ∈ W := hno_compl_W d hdD v hadj
          by_cases hvD : v ∈ D
          · exact mem_union_left _ hvD
          · exact mem_union_right _ (mem_gallaiEdmondsA.mpr ⟨hvW, hvD, d, hdD, hadj⟩)
        have hDne : D.Nonempty := by
          have hpos : 0 < unmatchedOn W m₀ := by omega
          rw [unmatchedOn_def] at hpos
          obtain ⟨d₀, hd₀⟩ := card_pos.mp hpos
          obtain ⟨hd₀W, hm₀d₀⟩ := mem_filter.mp hd₀
          exact ⟨d₀, mem_gallaiEdmondsD.mpr ⟨hd₀W, m₀, hm₀, hm₀_max, hm₀d₀⟩⟩
        have hAne : A.Nonempty := by
          by_contra hAe; rw [not_nonempty_iff_eq_empty] at hAe
          obtain ⟨d₀, hd₀⟩ := hDne
          have hxD : x ∉ D := fun hx ↦ by
            obtain ⟨hx', _⟩ := (hW_iff x).mp (Gᶜ.gallaiEdmondsD_subset W hx)
            exact hx' rfl
          obtain ⟨p⟩ := hconn d₀ x
          have hstay : ∀ {u v : V} (q : Gᶜ.Walk u v), u ∈ D → v ∈ D := by
            intro u v q; induction q with
            | nil => exact id
            | @cons u w v huw q ih =>
              intro huD
              exact ih (by simpa [hAe] using hN_D u huD w huw)
          exact hxD (hstay p hd₀)
        obtain ⟨a, haA⟩ := hAne; obtain ⟨cQ⟩ := hdel a
        let Qcls (j : Fin k) : Finset V :=
          Finset.univ.filter fun v ↦ ∃ hv : v ≠ a, cQ ⟨v, hv⟩ = j
        let J₁ : Finset (Fin k) := Finset.univ.filter fun j ↦ (Qcls j ∩ D).Nonempty
        let J₂ : Finset (Fin k) := Finset.univ.filter fun j ↦ ¬ (Qcls j ∩ D).Nonempty
        have hJsplit : J₁.card + J₂.card = k := by
          simpa [J₁, J₂] using card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin k))) (p := fun j ↦ (Qcls j ∩ D).Nonempty)
        let JK (K : Finset V) : Finset (Fin k) := J₁.filter fun j ↦ (Qcls j ∩ K).Nonempty
        have hJK_disj : (Gᶜ.gallaiEdmondsComps W : Set (Finset V)).PairwiseDisjoint JK := by
          intro K₁ hK₁ K₂ hK₂ hne; refine Finset.disjoint_left.mpr fun _ hj₁ hj₂ ↦ ?_
          obtain ⟨u, hu⟩ := (mem_filter.mp hj₁).2; obtain ⟨v, hv⟩ := (mem_filter.mp hj₂).2
          obtain ⟨huQ, huK₁⟩ := mem_inter.mp hu; obtain ⟨hvQ, hvK₂⟩ := mem_inter.mp hv
          obtain ⟨hua, hcu⟩ := (mem_filter.mp huQ).2; obtain ⟨hva, hcv⟩ := (mem_filter.mp hvQ).2
          have huv : u ≠ v :=
            fun h ↦ Finset.disjoint_left.mp (hCdisj hK₁ hK₂ hne) huK₁ (h ▸ hvK₂)
          have hadj : Gᶜ.Adj u v := ⟨huv, fun hadj ↦ cQ.valid
            (show (G.induce ({a}ᶜ : Set V)).Adj ⟨u, hua⟩ ⟨v, hva⟩ from hadj) (hcu.trans hcv.symm)⟩
          exact Finset.disjoint_left.mp (hCdisj hK₁ hK₂ hne)
            (hCclosed K₁ hK₁ u huK₁ v ((hCbasic K₂ hK₂).2.1 hvK₂) hadj) hvK₂
        have hQ1_bound : D.card + (Gᶜ.gallaiEdmondsComps W).card ≤ 2 * J₁.card := by
          have hDsum : D.card = ∑ K ∈ Gᶜ.gallaiEdmondsComps W, K.card := by
            change (Gᶜ.gallaiEdmondsComps W).biUnion id = D at hCun
            conv_lhs => rw [← hCun]
            exact card_biUnion fun K₁ hK₁ K₂ hK₂ hne ↦ hCdisj hK₁ hK₂ hne
          have hsum1 : D.card + (Gᶜ.gallaiEdmondsComps W).card ≤
              ∑ K ∈ Gᶜ.gallaiEdmondsComps W, 2 * (JK K).card := by
            rw [hDsum, show (Gᶜ.gallaiEdmondsComps W).card =
              ∑ _K ∈ Gᶜ.gallaiEdmondsComps W, 1 by simp, ← sum_add_distrib]
            exact sum_le_sum fun K hK ↦
              stehlik_comp_bound hnot_G' c₀ hI₃_ne hW_iff hm₀_card hm₀_max haA cQ hK
          have hsum2 : ∑ K ∈ Gᶜ.gallaiEdmondsComps W, (JK K).card ≤ J₁.card := by
            rw [← card_biUnion fun K₁ hK₁ K₂ hK₂ hne ↦ hJK_disj hK₁ hK₂ hne]
            exact card_le_card (biUnion_subset.mpr fun K _ ↦ filter_subset _ _)
          rw [← mul_sum] at hsum1; omega
        have hPartB : 2 * (k + 1) ≤ D.card + A.card + s₀ + 2 * J₂.card := by
          simpa [D, A, J₂, Qcls, hm₀_unm] using
            stehlik_partB_bound hnot_G hm₀ hm₀_max hN_D haA cQ
        omega

/-- `Set.ncard` formulation of Stehlík's coloring theorem for arbitrary `[Finite V]`. -/
theorem IsVertexCritical.exists_coloring_induce_compl_singleton_two_le_ncard_of_connected_compl
    [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hcrit : G.IsVertexCritical k) (hconn : Gᶜ.Connected) (x : V) :
    ∃ c : (G.induce ({x}ᶜ : Set V)).Coloring (Fin (k - 1)),
      ∀ i : Fin (k - 1), 2 ≤ {v : ({x}ᶜ : Set V) | c v = i}.ncard := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨c, hc⟩ :=
    IsVertexCritical.exists_coloring_induce_compl_singleton_two_le_card_of_connected_compl
      hcrit hconn x
  refine ⟨c, fun i ↦ ?_⟩
  have hset : ({v : ({x}ᶜ : Set V) | c v = i} : Set ({x}ᶜ : Set V)) =
      ((Finset.univ.filter fun v ↦ c v = i : Finset ({x}ᶜ : Set V)) : Set ({x}ᶜ : Set V)) := by
    ext v; simp
  rw [hset, Set.ncard_coe_finset]
  exact hc i

/-- **Gallai's Theorem (1963)** derived directly from Stehlík's coloring theorem: every finite
`k`-vertex-critical graph `G` whose complement `Gᶜ` is connected satisfies
`2 * k - 1 ≤ Nat.card V`. -/
theorem IsVertexCritical.two_mul_sub_one_le_natCard_of_connected_compl_of_stehlik
    [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hcrit : G.IsVertexCritical k) (hconn : Gᶜ.Connected) :
    2 * k - 1 ≤ Nat.card V := by
  cases k with
  | zero => simp
  | succ m =>
    classical
    have := Fintype.ofFinite V
    obtain ⟨x⟩ := hconn.nonempty
    obtain ⟨c, hc⟩ :=
      IsVertexCritical.exists_coloring_induce_compl_singleton_two_le_card_of_connected_compl
        hcrit hconn x
    have hsum : Fintype.card ({x}ᶜ : Set V) =
        ∑ i : Fin m, (Finset.univ.filter fun v : ({x}ᶜ : Set V) ↦ c v = i).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _
    have hlb : 2 * m ≤ Fintype.card ({x}ᶜ : Set V) := by
      calc 2 * m = ∑ _i : Fin m, (2 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ ∑ i : Fin m, (Finset.univ.filter fun v : ({x}ᶜ : Set V) ↦ c v = i).card :=
          Finset.sum_le_sum fun i _ ↦ hc i
        _ = Fintype.card ({x}ᶜ : Set V) := hsum.symm
    have hcompl : Fintype.card ({x}ᶜ : Set V) = Fintype.card V - 1 := by
      rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton, Finset.card_compl,
        Finset.card_singleton]
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    rw [Nat.card_eq_fintype_card]
    omega

end StehlikMain

/-! ### 2. Criticality Across Complete Joins and Nonadjacent Pairs -/

section CriticalJoinProperties

variable {V : Type*}

private lemma enat_lt_of_add_lt_add_right {a : ℕ∞} {b c : ℕ}
    (h : a + (b : ℕ∞) < (c : ℕ∞) + (b : ℕ∞)) : a < (c : ℕ∞) := by
  by_contra hge
  push Not at hge
  exact h.not_ge (add_le_add_left hge (b : ℕ∞))

private lemma isVertexCritical_induce_left_of_isCompleteBetween [Finite V] {G : SimpleGraph V}
    {k : ℕ} {A B : Set V} (hcrit : G.IsVertexCritical k) (hdisj : Disjoint A B)
    (huniv : A ∪ B = Set.univ) (hcomp : G.IsCompleteBetween A B) :
    (G.induce A).IsVertexCritical (G.induce A).chromaticNumber.toNat := by
  have hcolA : (G.induce A).chromaticNumber ≠ ⊤ := by
    have := Fintype.ofFinite A
    exact chromaticNumber_ne_top_iff_exists.mpr ⟨_, (G.induce A).colorable_of_fintype⟩
  have hcolB : (G.induce B).chromaticNumber ≠ ⊤ := by
    have := Fintype.ofFinite B
    exact chromaticNumber_ne_top_iff_exists.mpr ⟨_, (G.induce B).colorable_of_fintype⟩
  have hsum : G.chromaticNumber.toNat =
      (G.induce A).chromaticNumber.toNat + (G.induce B).chromaticNumber.toNat :=
    toNat_chromaticNumber_eq_add_of_isCompleteBetween huniv hcomp
  have hk : (G.induce A).chromaticNumber.toNat + (G.induce B).chromaticNumber.toNat = k := by
    rw [← hsum, hcrit.chromaticNumber_eq, ENat.toNat_natCast]
  refine ⟨ENat.natCast_toNat hcolA |>.symm, fun u ↦ ?_⟩
  let A' : Set ({u.1}ᶜ : Set V) := {w | w.1 ∈ A}
  let B' : Set ({u.1}ᶜ : Set V) := {w | w.1 ∈ B}
  have huniv' : A' ∪ B' = Set.univ := by
    ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, A', B']
    exact Set.eq_univ_iff_forall.mp huniv w.1
  have hcomp' : (G.induce ({u.1}ᶜ : Set V)).IsCompleteBetween A' B' :=
    fun _ hw₁ _ hw₂ ↦ hcomp hw₁ hw₂
  have hch_del : (G.induce ({u.1}ᶜ : Set V)).chromaticNumber =
      ((G.induce ({u.1}ᶜ : Set V)).induce A').chromaticNumber +
      ((G.induce ({u.1}ᶜ : Set V)).induce B').chromaticNumber :=
    chromaticNumber_eq_add_of_isCompleteBetween huniv' hcomp'
  let isoA : (G.induce ({u.1}ᶜ : Set V)).induce A' ≃g (G.induce A).induce ({u}ᶜ : Set A) :=
    { toFun := fun w ↦ ⟨⟨w.1.1, w.2⟩, fun h ↦ w.1.2 (congrArg Subtype.val h)⟩
      invFun := fun w ↦ ⟨⟨w.1.1, fun h ↦ w.2 (Subtype.ext h)⟩, w.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let isoB : (G.induce ({u.1}ᶜ : Set V)).induce B' ≃g G.induce B :=
    { toFun := fun w ↦ ⟨w.1.1, w.2⟩
      invFun := fun w ↦ ⟨⟨w.1, fun h ↦ Set.disjoint_left.mp hdisj u.2 (h ▸ w.2)⟩, w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [chromaticNumber_congr isoA, chromaticNumber_congr isoB] at hch_del
  have hlt := hcrit.chromaticNumber_induce_compl_singleton_lt u.1
  rw [hch_del, ← ENat.natCast_toNat hcolB, ← hk, Nat.cast_add] at hlt
  exact enat_lt_of_add_lt_add_right hlt

/-- **Criticality across complete joins**: if `G` is a finite `k`-vertex-critical graph whose
vertex set partitions into disjoint subsets `A` and `B` complete to each other, then `G[A]` and
`G[B]` are vertex-critical and their chromatic numbers sum to `k`. -/
theorem IsVertexCritical.induce_of_isCompleteBetween [Finite V] {G : SimpleGraph V} {k : ℕ}
    {A B : Set V} (hcrit : G.IsVertexCritical k) (hdisj : Disjoint A B)
    (huniv : A ∪ B = Set.univ) (hcomp : G.IsCompleteBetween A B) :
    (G.induce A).IsVertexCritical (G.induce A).chromaticNumber.toNat ∧
      (G.induce B).IsVertexCritical (G.induce B).chromaticNumber.toNat ∧
      (G.induce A).chromaticNumber.toNat + (G.induce B).chromaticNumber.toNat = k := by
  have hsum : (G.induce A).chromaticNumber.toNat + (G.induce B).chromaticNumber.toNat = k := by
    rw [← toNat_chromaticNumber_eq_add_of_isCompleteBetween huniv hcomp,
      hcrit.chromaticNumber_eq, ENat.toNat_natCast]
  exact ⟨isVertexCritical_induce_left_of_isCompleteBetween hcrit hdisj huniv hcomp,
    isVertexCritical_induce_left_of_isCompleteBetween hcrit hdisj.symm
      (Set.union_comm A B ▸ huniv) hcomp.symm,
    hsum⟩

/-- Every nonempty non-complete `k`-vertex-critical graph satisfies `3 ≤ k`. -/
theorem IsVertexCritical.three_le_of_ne_top [Nonempty V] {G : SimpleGraph V}
    {k : ℕ} (hcrit : G.IsVertexCritical k) (hne : G ≠ ⊤) : 3 ≤ k := by
  by_contra hlt
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · exact (isVertexCritical_zero_iff.mp hcrit).elim (Classical.arbitrary V)
  · have hsub : Subsingleton V := (isVertexCritical_one_iff.mp hcrit).2
    exact hne (by ext u v; simp [Subsingleton.elim u v])
  · have hadj : ∃ u v : V, G.Adj u v := by
      by_contra hno
      push Not at hno
      have hcol1 : G.Colorable 1 :=
        ⟨Coloring.mk (fun _ ↦ 0) fun {a b} huv ↦ False.elim (hno a b huv)⟩
      have hle := hcol1.chromaticNumber_le
      rw [hcrit.chromaticNumber_eq] at hle
      exact absurd (by simp at hle : 2 ≤ 1) (by decide)
    obtain ⟨u, v, huv⟩ := hadj
    have hw : ∃ w : V, w ≠ u ∧ w ≠ v := by
      by_contra hno
      push Not at hno
      apply hne
      ext a b
      simp only [top_adj]
      refine ⟨fun h ↦ h.ne, fun hab ↦ ?_⟩
      have ha : a = u ∨ a = v := or_iff_not_imp_left.mpr (hno a)
      have hb : b = u ∨ b = v := or_iff_not_imp_left.mpr (hno b)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact huv
      · exact huv.symm
      · exact absurd rfl hab
    obtain ⟨w, hwu, hwv⟩ := hw
    have hadj' : (G.induce ({w}ᶜ : Set V)).Adj ⟨u, hwu.symm⟩ ⟨v, hwv.symm⟩ := huv
    have h2le := two_le_chromaticNumber_of_adj hadj'
    exact (hcrit.chromaticNumber_induce_compl_singleton_lt w).not_ge h2le

/-- Deleting a nonadjacent pair of distinct vertices from a finite `k`-vertex-critical graph
yields an induced subgraph of chromatic number `k - 1`. -/
theorem IsVertexCritical.toNat_chromaticNumber_induce_compl_pair_of_not_adj [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hcrit : G.IsVertexCritical k)
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (G.induce ({u, v}ᶜ : Set V)).chromaticNumber.toNat = k - 1 := by
  have hk0 : k ≠ 0 := fun h ↦ (isVertexCritical_zero_iff.mp (h ▸ hcrit)).false u
  have hk1 : k ≠ 1 := fun h ↦
    hne ((isVertexCritical_one_iff.mp (h ▸ hcrit)).2.elim u v)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hfin : (G.induce ({u, v}ᶜ : Set V)).chromaticNumber ≠ ⊤ := by
    have := Fintype.ofFinite ({u, v}ᶜ : Set V)
    exact chromaticNumber_ne_top_iff_exists.mpr
      ⟨_, (G.induce ({u, v}ᶜ : Set V)).colorable_of_fintype⟩
  have hsub_le : (G.induce ({u, v}ᶜ : Set V)).chromaticNumber ≤
      (G.induce ({u}ᶜ : Set V)).chromaticNumber := by
    refine chromaticNumber_mono_of_hom
      { toFun := fun w ↦ ⟨w.1, fun h ↦ w.2 (Set.mem_insert_iff.mpr (Or.inl h))⟩
        map_rel' := id }
  have hlt : (G.induce ({u, v}ᶜ : Set V)).chromaticNumber < ((m + 2 : ℕ) : ℕ∞) :=
    hsub_le.trans_lt (hcrit.chromaticNumber_induce_compl_singleton_lt u)
  rw [← ENat.natCast_toNat hfin, Nat.cast_lt] at hlt
  have hge : m + 1 ≤ (G.induce ({u, v}ᶜ : Set V)).chromaticNumber.toNat := by
    by_contra hlt'
    push Not at hlt'
    have hle : (G.induce ({u, v}ᶜ : Set V)).chromaticNumber ≤ (m : ℕ∞) := by
      rw [← ENat.natCast_toNat hfin, Nat.cast_le]
      omega
    obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hle
    classical
    have hcol : G.Colorable (m + 1) := by
      refine ⟨Coloring.mk (fun w ↦
        if hw : w = u ∨ w = v then Fin.last m
        else (c ⟨w, by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hw⟩).castSucc)
        ?_⟩
      intro a b hab
      by_cases ha : a = u ∨ a = v <;> by_cases hb : b = u ∨ b = v
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl (G.ne_of_adj hab)
        · exact absurd hab hnadj
        · exact absurd hab.symm hnadj
        · exact absurd rfl (G.ne_of_adj hab)
      · simp only [ha, hb, ↓reduceDIte]
        exact (Fin.castSucc_lt_last _).ne'
      · simp only [ha, hb, ↓reduceDIte]
        exact (Fin.castSucc_lt_last _).ne
      · simp only [ha, hb, ↓reduceDIte]
        exact (Fin.castSucc_injective m).ne (c.valid hab)
    have hleG := hcol.chromaticNumber_le
    rw [hcrit.chromaticNumber_eq] at hleG
    exact absurd (Nat.cast_le.mp hleG) (by omega)
  omega

end CriticalJoinProperties

/-! ### 3. Tightness and Sharpness Witnesses -/

section Witnesses

/-- Positive tightness witness for Stehlík's coloring theorem: `cycleGraph 5` is `3`-vertex-critical
with connected complement, and `(cycleGraph 5) - 0` admits a `2`-coloring in which both color
classes have size at least `2`. -/
theorem stehlik_witness_cycleGraph_five :
    (cycleGraph 5).IsVertexCritical 3 ∧
      (cycleGraph 5)ᶜ.Connected ∧
      ∃ c : ((cycleGraph 5).induce ({(0 : Fin 5)}ᶜ : Set (Fin 5))).Coloring (Fin 2),
        ∀ i : Fin 2, 2 ≤ (Finset.univ.filter fun v ↦ c v = i).card := by
  refine ⟨isVertexCritical_cycleGraph_five, ?_, ?_⟩
  · have hreach : ∀ v : Fin 5, (cycleGraph 5)ᶜ.Reachable 0 v := by
      have h02 : (cycleGraph 5)ᶜ.Adj (0 : Fin 5) 2 := by decide
      have h03 : (cycleGraph 5)ᶜ.Adj (0 : Fin 5) 3 := by decide
      have h24 : (cycleGraph 5)ᶜ.Adj (2 : Fin 5) 4 := by decide
      have h31 : (cycleGraph 5)ᶜ.Adj (3 : Fin 5) 1 := by decide
      intro v; fin_cases v
      · exact Reachable.refl 0
      · exact (Adj.reachable h03).trans (Adj.reachable h31)
      · exact Adj.reachable h02
      · exact Adj.reachable h03
      · exact (Adj.reachable h02).trans (Adj.reachable h24)
    exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)
  · have hcol : ∀ a b : Fin 5, a ≠ 0 → b ≠ 0 → (cycleGraph 5).Adj a b →
        a.val % 2 ≠ b.val % 2 := by decide
    refine ⟨Coloring.mk (fun x ↦ ⟨x.1.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩) ?_, ?_⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab heq
      exact hcol a b ha hb hab (congrArg Fin.val heq)
    · intro i
      fin_cases i
      · have hsub : ({⟨2, by decide⟩, ⟨4, by decide⟩} :
            Finset ({(0 : Fin 5)}ᶜ : Set (Fin 5))) ⊆
            Finset.univ.filter fun v ↦
              ⟨v.1.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ = (0 : Fin 2) := by
          intro v hv
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by decide⟩
        exact (by decide : 2 ≤ ({⟨2, by decide⟩, ⟨4, by decide⟩} :
          Finset ({(0 : Fin 5)}ᶜ : Set (Fin 5))).card).trans (card_le_card hsub)
      · have hsub : ({⟨1, by decide⟩, ⟨3, by decide⟩} :
            Finset ({(0 : Fin 5)}ᶜ : Set (Fin 5))) ⊆
            Finset.univ.filter fun v ↦
              ⟨v.1.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ = (1 : Fin 2) := by
          intro v hv
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by decide⟩
        exact (by decide : 2 ≤ ({⟨1, by decide⟩, ⟨3, by decide⟩} :
          Finset ({(0 : Fin 5)}ᶜ : Set (Fin 5))).card).trans (card_le_card hsub)

/-- Negative sharpness witness for Stehlík's coloring theorem: `⊤ : SimpleGraph (Fin 3)` is
`3`-vertex-critical, has a disconnected complement, and admits no `2`-coloring of `K₃ - 0` whose
color classes both have size at least `2`. -/
theorem not_exists_stehlik_coloring_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsVertexCritical 3 ∧
      ¬ (⊤ : SimpleGraph (Fin 3))ᶜ.Connected ∧
      ¬ ∃ c : ((⊤ : SimpleGraph (Fin 3)).induce ({(0 : Fin 3)}ᶜ : Set (Fin 3))).Coloring (Fin 2),
        ∀ i : Fin 2, 2 ≤ (Finset.univ.filter fun v ↦ c v = i).card := by
  refine ⟨by simpa using isVertexCritical_top (V := Fin 3), ?_, ?_⟩
  · intro hconn
    obtain ⟨p⟩ := hconn (0 : Fin 3) (1 : Fin 3)
    cases p with
    | @cons _ w _ h0w _ => simp at h0w
  · rintro ⟨c, hc⟩
    have hsum : Fintype.card ({(0 : Fin 3)}ᶜ : Set (Fin 3)) =
        ∑ i : Fin 2,
          (Finset.univ.filter fun v : ({(0 : Fin 3)}ᶜ : Set (Fin 3)) ↦ c v = i).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _
    have hlb : 4 ≤ Fintype.card ({(0 : Fin 3)}ᶜ : Set (Fin 3)) := by
      calc 4 = ∑ _i : Fin 2, (2 : ℕ) := by decide
        _ ≤ ∑ i : Fin 2,
            (Finset.univ.filter fun v : ({(0 : Fin 3)}ᶜ : Set (Fin 3)) ↦ c v = i).card :=
          Finset.sum_le_sum fun i _ ↦ hc i
        _ = Fintype.card ({(0 : Fin 3)}ᶜ : Set (Fin 3)) := hsum.symm
    have hcard : Fintype.card ({(0 : Fin 3)}ᶜ : Set (Fin 3)) = 2 := by
      rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton, Finset.card_compl,
        Finset.card_singleton, Fintype.card_fin]
    omega

end Witnesses

/-! ### 4. Plummer–Stiebitz–Toft Equivalence -/

section PlummerStiebitzToft

private lemma hasCliqueMinor_anti_le {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : G.HasCliqueMinor k₂) : G.HasCliqueMinor k₁ := by
  rw [hasCliqueMinor_iff] at h ⊢
  exact (IsMinor.of_injective_of_adj (Fin.castLE_injective hle)
    fun _ _ hab ↦ (Fin.castLE_injective hle).ne hab).trans h

private lemma hasCliqueMinor_induce_of_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) {S : Set V} [Fintype S] (hlt : Fintype.card S < Fintype.card V)
    (ih : ∀ m < Fintype.card V, ∀ H : SimpleGraph (Fin m),
      H.indepNum ≤ 2 → H.HasCliqueMinor H.chromaticNumber.toNat) :
    (G.induce S).HasCliqueMinor (G.induce S).chromaticNumber.toNat := by
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let iso : (G.induce S).comap e ≃g G.induce S := Iso.comap e (G.induce S)
  have hind : ((G.induce S).comap e).indepNum ≤ 2 := by
    rw [indepNum_congr iso]
    exact ((Embedding.induce S).indepNum_le).trans hα
  have hm := ih (Fintype.card S) hlt ((G.induce S).comap e) hind
  rw [chromaticNumber_congr iso, hasCliqueMinor_iff] at hm
  rw [hasCliqueMinor_iff]
  exact (iso.isMinor_congr_right).mp hm

/-- **Plummer–Stiebitz–Toft Equivalence (2003), converse direction**: the independence-two
half-order clique-minor conjecture implies the independence-two Hadwiger Conjecture. -/
theorem IndepTwoHalfOrderMinorConjecture.indepTwoHadwigerConjecture
    (h : IndepTwoHalfOrderMinorConjecture) : IndepTwoHadwigerConjecture := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hα
    by_cases hn : n = 0
    · subst hn
      have hch : G.chromaticNumber = 0 := chromaticNumber_eq_zero_iff.mpr inferInstance
      rw [hch, ENat.toNat_zero, hasCliqueMinor_iff]
      exact IsMinor.of_injective_of_adj (f := Fin.elim0) (fun i ↦ i.elim0) fun i ↦ i.elim0
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
      set k := G.chromaticNumber.toNat
      have hfinG : G.chromaticNumber ≠ ⊤ :=
        chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩
      have hGk : G.chromaticNumber = (k : ℕ∞) := (ENat.natCast_toNat hfinG).symm
      by_cases hcrit : G.IsVertexCritical k
      · by_cases hconn : Gᶜ.Connected
        · have hle_n : 2 * k - 1 ≤ n := by
            simpa [Nat.card_fin] using
              IsVertexCritical.two_mul_sub_one_le_natCard_of_connected_compl_of_stehlik hcrit hconn
          have hk_pos : 1 ≤ k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            have : IsEmpty (Fin n) := isVertexCritical_zero_iff.mp (hk0' ▸ hcrit)
            exact this.elim (Classical.arbitrary (Fin n))
          have hk_le : k ≤ (n + 1) / 2 := by omega
          exact hasCliqueMinor_anti_le hk_le (h n G hα)
        · obtain ⟨A, B, hAne, hBne, hdisj, huniv, hcomp⟩ :=
            exists_disjoint_union_univ_isCompleteBetween_of_not_connected_compl hconn
          classical
          have hunion : A.toFinset ∪ B.toFinset = Finset.univ := by
            ext v; simp [← Set.mem_union, huniv]
          have hcard_sum : Fintype.card A + Fintype.card B = n := by
            have h1 : Fintype.card A = A.toFinset.card := (Set.toFinset_card A).symm
            have h2 : Fintype.card B = B.toFinset.card := (Set.toFinset_card B).symm
            rw [h1, h2, ← card_union_of_disjoint (Set.disjoint_toFinset.mpr hdisj), hunion,
              card_univ, Fintype.card_fin]
          obtain ⟨a, ha⟩ := hAne; obtain ⟨b, hb⟩ := hBne
          have hA_pos : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨⟨a, ha⟩⟩
          have hB_pos : 1 ≤ Fintype.card B := Fintype.card_pos_iff.mpr ⟨⟨b, hb⟩⟩
          have hmA := hasCliqueMinor_induce_of_lt hα (S := A)
            (by simpa [Fintype.card_fin] using (by omega : Fintype.card A < n))
            fun m hm ↦ ih m (by simpa [Fintype.card_fin] using hm)
          have hmB := hasCliqueMinor_induce_of_lt hα (S := B)
            (by simpa [Fintype.card_fin] using (by omega : Fintype.card B < n))
            fun m hm ↦ ih m (by simpa [Fintype.card_fin] using hm)
          have hsum := toNat_chromaticNumber_eq_add_of_isCompleteBetween huniv hcomp
          dsimp only [k]
          rw [hsum]
          exact hasCliqueMinor_add_of_isCompleteBetween hdisj hcomp hmA hmB
      · have hex : ∃ x : Fin n, ¬ (G.induce ({x}ᶜ : Set (Fin n))).chromaticNumber < k := by
          by_contra hno
          push Not at hno
          exact hcrit ⟨hGk, hno⟩
        obtain ⟨x, hx⟩ := hex
        have hle : (G.induce ({x}ᶜ : Set (Fin n))).chromaticNumber ≤ (k : ℕ∞) :=
          hGk ▸ chromaticNumber_mono_of_hom (Embedding.induce ({x}ᶜ : Set (Fin n))).toHom
        have heq_ch : (G.induce ({x}ᶜ : Set (Fin n))).chromaticNumber = (k : ℕ∞) :=
          le_antisymm hle (le_of_not_gt hx)
        have heq_toNat : (G.induce ({x}ᶜ : Set (Fin n))).chromaticNumber.toNat = k := by
          rw [heq_ch, ENat.toNat_natCast]
        have hcard_lt : Fintype.card ({x}ᶜ : Set (Fin n)) < Fintype.card (Fin n) := by
          rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton, Finset.card_compl,
            Finset.card_singleton, Fintype.card_fin]
          have hpos : 0 < n := Nat.pos_of_ne_zero hn
          omega
        have hm := hasCliqueMinor_induce_of_lt hα hcard_lt
          fun m hm ↦ ih m (by simpa [Fintype.card_fin] using hm)
        rw [heq_toNat] at hm
        rw [hasCliqueMinor_iff] at hm ⊢
        exact hm.trans (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ hadj ↦ hadj)

/-- **Plummer–Stiebitz–Toft Equivalence (2003)**: the independence-two Hadwiger Conjecture is
equivalent to the independence-two half-order clique-minor conjecture. -/
theorem indepTwoHadwigerConjecture_iff_indepTwoHalfOrderMinorConjecture :
    IndepTwoHadwigerConjecture ↔ IndepTwoHalfOrderMinorConjecture :=
  ⟨IndepTwoHadwigerConjecture.indepTwoHalfOrderMinorConjecture,
    IndepTwoHalfOrderMinorConjecture.indepTwoHadwigerConjecture⟩

end PlummerStiebitzToft

end PaperLib.SimpleGraph
