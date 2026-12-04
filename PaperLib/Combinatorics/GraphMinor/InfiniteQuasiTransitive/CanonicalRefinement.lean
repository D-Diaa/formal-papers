module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.BagEndSize
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.EndSeparations

/-!
# Canonical End-Refining Tree Decompositions and Hamann's TFAE Theorem

Constructs the monotone chain `𝒩 0 ⊆ 𝒩 1 ⊆ 𝒩 2 ⊆ ⋯` of canonical nested tight end-separating
systems for a locally finite connected quasi-transitive graph `G`, establishes property `(*_k)` on
the resulting bags, extracts an infinite nested chain of infinite bags via a finite-level König
argument whenever no level has all finite bags, and proves the full Hamann–Lehner–Miraftab–Rühmann
treewidth–thin ends equivalence:

1. **Canonical end systems & monotone chain**: uncrossing and minimum-crossing self-nestedness yield
   `exists_canonicalEndSystem_chain`.
2. **Bag connectivity property `(*_k)`**: torso-ray lifting proves
   `componentCompl_eq_of_infinite_inter_treeBag`.
3. **Finite-level König orbit chain & thick-end contradiction**: combining `(*_k)` with
   `endSize_ge_succ_of_infinite_bag` proves `hasCanonicalBoundedTreeDecomposition_of_forall_isThin`
   and the full four-way equivalence `hamann_quasiTransitive_treewidth_ends_tfae_proof`.
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Canonical End-Separating Systems and Monotone Chain -/

section CanonicalEndSystems

variable {V : Type u} {G : SimpleGraph V}

/-- An `Aut(G)`-invariant nested tight system of order at most `k` whose elements all efficiently
separate some pair of ends. -/
structure IsCanonicalEndFamily (G : SimpleGraph V) (k : ℕ) (𝒩 : Set (Set V × Set V)) : Prop where
  sys : G.IsNestedTightFamily k 𝒩
  inv : G.IsAutInvariant 𝒩
  efficient : ∀ p ∈ 𝒩, ∃ ω₁ ω₂ : G.GraphEnd,
    G.SeparatesEnds p ω₁ ω₂ ∧ (p.1 ∩ p.2).ncard = G.minEndSepOrder ω₁ ω₂

lemma IsCanonicalEndFamily.mono {k k' : ℕ} {𝒩 : Set (Set V × Set V)}
    (h : G.IsCanonicalEndFamily k 𝒩) (hle : k ≤ k') : G.IsCanonicalEndFamily k' 𝒩 :=
  ⟨h.sys.mono hle, h.inv, h.efficient⟩

/-- All separations efficiently separating some pair of ends at order exactly `k`. -/
def effEndSeps (G : SimpleGraph V) (k : ℕ) : Set (Set V × Set V) :=
  {p : Set V × Set V | ∃ ω₁ ω₂ : G.GraphEnd,
    G.minEndSepOrder ω₁ ω₂ = k ∧ G.SeparatesEnds p ω₁ ω₂ ∧ (p.1 ∩ p.2).ncard = k}

lemma effEndSeps_tight {k : ℕ} {p : Set V × Set V} (hp : p ∈ effEndSeps G k) :
    G.IsTightSeparation p.1 p.2 := by
  obtain ⟨ω₁, ω₂, hord, hsep, hcard⟩ := hp
  exact isTightSeparation_of_minEndSepOrder hsep (hcard.trans hord.symm)

lemma effEndSeps_fin {k : ℕ} {p : Set V × Set V} (hp : p ∈ effEndSeps G k) :
    (p.1 ∩ p.2).Finite := by
  obtain ⟨_, _, _, ⟨_, hfin, _⟩, _⟩ := hp
  exact hfin

lemma effEndSeps_card {k : ℕ} {p : Set V × Set V} (hp : p ∈ effEndSeps G k) :
    (p.1 ∩ p.2).ncard = k := by
  obtain ⟨_, _, _, _, hcard⟩ := hp
  exact hcard

lemma effEndSeps_symm {k : ℕ} {p : Set V × Set V} (hp : p ∈ effEndSeps G k) :
    p.swap ∈ effEndSeps G k := by
  obtain ⟨ω₁, ω₂, hord, hsep, hcard⟩ := hp
  refine ⟨ω₁, ω₂, hord, hsep.swap, ?_⟩
  simpa [Set.inter_comm] using hcard

lemma effEndSeps_inv (k : ℕ) : G.IsAutInvariant (effEndSeps G k) := by
  intro g p ⟨ω₁, ω₂, hord, hsep, hcard⟩
  refine ⟨g.mapEnd ω₁, g.mapEnd ω₂, ?_, mapEnd_separatesEnds g hsep, ?_⟩
  · rwa [minEndSepOrder_mapEnd]
  · rwa [hMap_inter, Set.ncard_image_of_injective _ g.injective]

private lemma orient_both_left_of_not_separatesEnds {p : Set V × Set V}
    (hp : G.IsSeparation p.1 p.2) (hfin : (p.1 ∩ p.2).Finite) {ω₁ ω₂ : G.GraphEnd}
    (hnot : ¬ G.SeparatesEnds p ω₁ ω₂) :
    ∃ q : Set V × Set V, (q = p ∨ q = p.swap) ∧ G.IsSeparation q.1 q.2 ∧
      ∃ hfq : (q.1 ∩ q.2).Finite, G.EndOnLeft ω₁ q hfq ∧ G.EndOnLeft ω₂ q hfq := by
  rcases endOnLeft_or_endOnRight hp hfin ω₁ with h1L | h1R
  · rcases endOnLeft_or_endOnRight hp hfin ω₂ with h2L | h2R
    · exact ⟨p, .inl rfl, hp, hfin, h1L, h2L⟩
    · exact (hnot ⟨hp, hfin, .inl ⟨h1L, h2R⟩⟩).elim
  · rcases endOnLeft_or_endOnRight hp hfin ω₂ with h2L | h2R
    · exact (hnot ⟨hp, hfin, .inr ⟨h1R, h2L⟩⟩).elim
    · have hfin' : (p.swap.1 ∩ p.swap.2).Finite := by simpa [Set.inter_comm] using hfin
      exact ⟨p.swap, .inr rfl, hp.symm, hfin',
        endOnLeft_swap_iff.mpr h1R, endOnLeft_swap_iff.mpr h2R⟩

private lemma orient_both_right_of_not_separatesEnds {p : Set V × Set V}
    (hp : G.IsSeparation p.1 p.2) (hfin : (p.1 ∩ p.2).Finite) {ω₁ ω₂ : G.GraphEnd}
    (hnot : ¬ G.SeparatesEnds p ω₁ ω₂) :
    ∃ q : Set V × Set V, (q = p ∨ q = p.swap) ∧ G.IsSeparation q.1 q.2 ∧
      ∃ hfq : (q.1 ∩ q.2).Finite, G.EndOnRight ω₁ q hfq ∧ G.EndOnRight ω₂ q hfq := by
  obtain ⟨q, hq, hsep, hfq, hL1, hL2⟩ :=
    orient_both_left_of_not_separatesEnds hp hfin hnot
  have hfq' : (q.swap.1 ∩ q.swap.2).Finite := by simpa [Set.inter_comm] using hfq
  refine ⟨q.swap, ?_, hsep.symm, hfq', endOnRight_swap_iff.mpr hL1, endOnRight_swap_iff.mpr hL2⟩
  rcases hq with rfl | rfl
  · exact .inr rfl
  · exact .inl (by simp)

private lemma orient_left_right_of_separatesEnds {p : Set V × Set V} {ω₁ ω₂ : G.GraphEnd}
    (h : G.SeparatesEnds p ω₁ ω₂) :
    ∃ q : Set V × Set V, (q = p ∨ q = p.swap) ∧ G.IsSeparation q.1 q.2 ∧
      ∃ hfq : (q.1 ∩ q.2).Finite, G.EndOnLeft ω₁ q hfq ∧ G.EndOnRight ω₂ q hfq := by
  obtain ⟨hsep, hfin, ⟨hL, hR⟩ | ⟨hR, hL⟩⟩ := h
  · exact ⟨p, .inl rfl, hsep, hfin, hL, hR⟩
  · have hfin' : (p.swap.1 ∩ p.swap.2).Finite := by simpa [Set.inter_comm] using hfin
    exact ⟨p.swap, .inr rfl, hsep.symm, hfin',
      endOnLeft_swap_iff.mpr hR, endOnRight_swap_iff.mpr hL⟩

private lemma orient_right_of_end {p : Set V × Set V}
    (hp : G.IsSeparation p.1 p.2) (hfin : (p.1 ∩ p.2).Finite) (ω : G.GraphEnd) :
    ∃ q : Set V × Set V, (q = p ∨ q = p.swap) ∧ G.IsSeparation q.1 q.2 ∧
      ∃ hfq : (q.1 ∩ q.2).Finite, G.EndOnRight ω q hfq := by
  rcases endOnLeft_or_endOnRight hp hfin ω with hL | hR
  · have hfin' : (p.swap.1 ∩ p.swap.2).Finite := by simpa [Set.inter_comm] using hfin
    exact ⟨p.swap, .inr rfl, hp.symm, hfin', endOnRight_swap_iff.mpr hL⟩
  · exact ⟨p, .inl rfl, hp, hfin, hR⟩

private lemma separatesEnds_sepInf_of_both_left {p q : Set V × Set V}
    (hp : G.IsSeparation p.1 p.2) (hq : G.IsSeparation q.1 q.2)
    {hfp : (p.1 ∩ p.2).Finite} {hfq : (q.1 ∩ q.2).Finite}
    {ω₁ ω₂ : G.GraphEnd}
    (hsep : G.SeparatesEnds p ω₁ ω₂)
    (hq1 : G.EndOnLeft ω₁ q hfq) (hq2 : G.EndOnLeft ω₂ q hfq) :
    G.SeparatesEnds (hInf p q) ω₁ ω₂ := by
  have hfi : ((hInf p q).1 ∩ (hInf p q).2).Finite :=
    (sepInf_add_sepSup_ncard_le hfp hfq).1
  obtain ⟨_, hfp', ⟨hL, hR⟩ | ⟨hR, hL⟩⟩ := hsep
  · refine ⟨hp.hInf hq, hfi, .inl ⟨endOnLeft_sepInf hp hq hL hq1,
      endOnRight_sepInf_of_left hp hq hR⟩⟩
  · refine ⟨hp.hInf hq, hfi, .inr ⟨endOnRight_sepInf_of_left hp hq hR,
      endOnLeft_sepInf hp hq hL hq2⟩⟩

private lemma separatesEnds_sepSup_of_both_right {p q : Set V × Set V}
    (hp : G.IsSeparation p.1 p.2) (hq : G.IsSeparation q.1 q.2)
    {hfp : (p.1 ∩ p.2).Finite} {hfq : (q.1 ∩ q.2).Finite}
    {η₁ η₂ : G.GraphEnd}
    (hsep : G.SeparatesEnds q η₁ η₂)
    (hp1 : G.EndOnRight η₁ p hfp) (hp2 : G.EndOnRight η₂ p hfp) :
    G.SeparatesEnds (hSup p q) η₁ η₂ := by
  have hfs : ((hSup p q).1 ∩ (hSup p q).2).Finite :=
    (sepInf_add_sepSup_ncard_le hfp hfq).2.1
  obtain ⟨_, hfq', ⟨hL, hR⟩ | ⟨hR, hL⟩⟩ := hsep
  · refine ⟨hp.hSup hq, hfs, .inl ⟨endOnLeft_sepSup_of_right hp hq hL,
      endOnRight_sepSup hp hq hp2 hR⟩⟩
  · refine ⟨hp.hSup hq, hfs, .inr ⟨endOnRight_sepSup hp hq hp1 hR,
      endOnLeft_sepSup_of_right hp hq hL⟩⟩

private lemma eq_or_swap_sepCrosses_left {p p' r : Set V × Set V} (h : p' = p ∨ p' = p.swap) :
    SepCrosses p' r ↔ SepCrosses p r := by
  rcases h with rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun hc ↦ by simpa using hc.swap_left, fun hc ↦ hc.swap_left⟩

private lemma eq_or_swap_sepCrosses_right {p p' r : Set V × Set V} (h : p' = p ∨ p' = p.swap) :
    SepCrosses r p' ↔ SepCrosses r p := by
  rcases h with rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun hc ↦ by simpa using hc.swap_right, fun hc ↦ hc.swap_right⟩

private lemma eq_or_swap_sepNested_left {p p' r : Set V × Set V} (h : p' = p ∨ p' = p.swap) :
    HNest p' r ↔ HNest p r := by
  rcases h with rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun hn ↦ by simpa using hn.swap_left, fun hn ↦ hn.swap_left⟩

private lemma eq_or_swap_separatesEnds {p p' : Set V × Set V} {ω₁ ω₂ : G.GraphEnd}
    (h : p' = p ∨ p' = p.swap) : G.SeparatesEnds p' ω₁ ω₂ ↔ G.SeparatesEnds p ω₁ ω₂ := by
  rcases h with rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun hs ↦ by simpa using hs.swap, fun hs ↦ hs.swap⟩

private lemma eq_or_swap_ncard {p p' : Set V × Set V} (h : p' = p ∨ p' = p.swap) :
    (p'.1 ∩ p'.2).ncard = (p.1 ∩ p.2).ncard := by
  rcases h with rfl | rfl
  · rfl
  · simp [Set.inter_comm]

/-- **Uncrossing Lemma**: any pair of distinct ends at minimum separating order `k` not yet
separated by a canonical end system `𝒩` of order `≤ k` admits an efficient separation of order `k`
that is nested with every separation in `𝒩`. -/
private lemma exists_efficient_nested_of_unseparated [G.LocallyFinite] (hconn : G.Connected)
    {k : ℕ} {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsCanonicalEndFamily k 𝒩)
    {ω₁ ω₂ : G.GraphEnd} (hne : ω₁ ≠ ω₂) (hord : G.minEndSepOrder ω₁ ω₂ = k)
    (hunsep : ∀ q ∈ 𝒩, ¬ G.SeparatesEnds q ω₁ ω₂) :
    ∃ p ∈ effEndSeps G k, G.SeparatesEnds p ω₁ ω₂ ∧ ∀ q ∈ 𝒩, HNest p q := by
  let Cand : Set (Set V × Set V) := {p ∈ effEndSeps G k | G.SeparatesEnds p ω₁ ω₂}
  have hCand_ne : Cand.Nonempty := by
    obtain ⟨p₀, hp₀sep, hp₀card⟩ := exists_minEndSepOrder hne
    exact ⟨p₀, ⟨ω₁, ω₂, hord, hp₀sep, hp₀card.trans hord⟩, hp₀sep⟩
  let cr (p : Set V × Set V) : ℕ := {q ∈ 𝒩 | SepCrosses p q}.ncard
  have hcr_fin (p : Set V × Set V) (hp : p ∈ Cand) : {q ∈ 𝒩 | SepCrosses p q}.Finite := by
    refine (finite_tight_separations_crossing hconn k (effEndSeps_tight hp.1)
      (effEndSeps_fin hp.1)).subset fun q ⟨hq𝒩, hcross⟩ ↦ ?_
    exact ⟨h𝒩.sys.tight q hq𝒩, h𝒩.sys.fin q hq𝒩, h𝒩.sys.order_le q hq𝒩, hcross⟩
  obtain ⟨p, hpCand, hpMin⟩ := Nat.sInf_mem (s := cr '' Cand) (hCand_ne.image cr)
  refine ⟨p, hpCand.1, hpCand.2, fun q hq𝒩 ↦ ?_⟩
  by_contra hcross
  have hcross' : SepCrosses p q := hcross
  obtain ⟨q', hq'eq, hq'sep, hfq', hq'L1, hq'L2⟩ :=
    orient_both_left_of_not_separatesEnds (h𝒩.sys.tight q hq𝒩).1 (h𝒩.sys.fin q hq𝒩) (hunsep q hq𝒩)
  have hq'𝒩 : q' ∈ 𝒩 := by
    rcases hq'eq with rfl | rfl
    · exact hq𝒩
    · exact h𝒩.sys.symm q hq𝒩
  obtain ⟨η₁, η₂, hq'η, hq'ηcard⟩ := h𝒩.efficient q' hq'𝒩
  have hηLR : ∃ η₁' η₂' : G.GraphEnd,
      G.minEndSepOrder η₁' η₂' = (q'.1 ∩ q'.2).ncard ∧
      G.EndOnLeft η₁' q' hfq' ∧ G.EndOnRight η₂' q' hfq' := by
    obtain ⟨_, _, ⟨hL, hR⟩ | ⟨hR, hL⟩⟩ := hq'η
    · exact ⟨η₁, η₂, hq'ηcard.symm, hL, hR⟩
    · exact ⟨η₂, η₁, (minEndSepOrder_comm η₂ η₁).trans hq'ηcard.symm, hL, hR⟩
  obtain ⟨η₁', η₂', hηord, hq'ηL, hq'ηR⟩ := hηLR
  obtain ⟨p', hp'eq, hp'sep, hfp', hp'ηR⟩ :=
    orient_right_of_end (effEndSeps_tight hpCand.1).1 (effEndSeps_fin hpCand.1) η₂'
  have hp'Cand : p' ∈ Cand := by
    rcases hp'eq with rfl | rfl
    · exact hpCand
    · exact ⟨effEndSeps_symm hpCand.1, hpCand.2.swap⟩
  have hcross_pq : SepCrosses p' q' :=
    (eq_or_swap_sepCrosses_left hp'eq).mpr ((eq_or_swap_sepCrosses_right hq'eq).mpr hcross')
  let c₁ := hInf p' q'
  let c₂ := hSup p' q'
  have hsubmod := sepInf_add_sepSup_ncard_le hfp' hfq'
  have hc₁_sep : G.SeparatesEnds c₁ ω₁ ω₂ :=
    separatesEnds_sepInf_of_both_left hp'sep hq'sep (hfp := hfp') (hfq := hfq')
      hp'Cand.2 hq'L1 hq'L2
  have hc₂_sep : G.SeparatesEnds c₂ η₁' η₂' :=
    ⟨hp'sep.hSup hq'sep, hsubmod.2.1, .inl ⟨endOnLeft_sepSup_of_right hp'sep hq'sep hq'ηL,
      endOnRight_sepSup hp'sep hq'sep hp'ηR hq'ηR⟩⟩
  have hsum : (c₁.1 ∩ c₁.2).ncard + (c₂.1 ∩ c₂.2).ncard ≤
      (p'.1 ∩ p'.2).ncard + (q'.1 ∩ q'.2).ncard := hsubmod.2.2
  have hk_le : k ≤ (c₁.1 ∩ c₁.2).ncard := hord ▸ minEndSepOrder_le hc₁_sep
  have hm_le : (q'.1 ∩ q'.2).ncard ≤ (c₂.1 ∩ c₂.2).ncard := hηord ▸ minEndSepOrder_le hc₂_sep
  have hp'_card : (p'.1 ∩ p'.2).ncard = k := effEndSeps_card hp'Cand.1
  have hc₁_card : (c₁.1 ∩ c₁.2).ncard = k := by omega
  have hc₁_Cand : c₁ ∈ Cand := ⟨⟨ω₁, ω₂, hord, hc₁_sep, hc₁_card⟩, hc₁_sep⟩
  have hsub_cr : {r ∈ 𝒩 | SepCrosses c₁ r} ⊆ {r ∈ 𝒩 | SepCrosses p' r} := by
    intro r ⟨hr𝒩, hcr⟩
    refine ⟨hr𝒩, fun hnp' ↦ hcr ?_⟩
    exact (sepNested_sepInf_of_nested hcross_pq hnp'.symm (h𝒩.sys.nested r hr𝒩 q' hq'𝒩)).symm
  have hq'_in : q' ∈ {r ∈ 𝒩 | SepCrosses p' r} := ⟨hq'𝒩, hcross_pq⟩
  have hq'_not : q' ∉ {r ∈ 𝒩 | SepCrosses c₁ r} := fun ⟨_, hcr⟩ ↦
    hcr (.inl (hInf_le_right p' q'))
  have hcr_lt : cr c₁ < cr p' :=
    Set.ncard_lt_ncard
      (Set.ssubset_iff_subset_ne.mpr ⟨hsub_cr, fun heq ↦ hq'_not (heq ▸ hq'_in)⟩)
      (hcr_fin p' hp'Cand)
  have hcr_eq : cr p' = cr p := by
    dsimp only [cr]
    congr 1; ext r
    exact and_congr_right fun _ ↦ eq_or_swap_sepCrosses_left hp'eq
  have hle_min : sInf (cr '' Cand) ≤ cr c₁ := Nat.sInf_le ⟨c₁, hc₁_Cand, rfl⟩
  omega

/-- One canonical extension step: given a canonical end system `𝒩` at level `k` and assuming at
least one order-`k` pair of ends is unseparated by `𝒩`, there exists a nonempty `Aut(G)`-invariant
self-nested family `ℳ ⊆ effEndSeps G k` disjoint from `𝒩` and nested with `𝒩`. -/
private lemma exists_canonical_step_extension [G.LocallyFinite] (hconn : G.Connected)
    {k : ℕ} {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsCanonicalEndFamily k 𝒩)
    (hU_ne : {p ∈ effEndSeps G k | (∀ q ∈ 𝒩, HNest p q) ∧
      ∃ ω₁ ω₂ : G.GraphEnd, G.minEndSepOrder ω₁ ω₂ = k ∧ G.SeparatesEnds p ω₁ ω₂ ∧
        ∀ q ∈ 𝒩, ¬ G.SeparatesEnds q ω₁ ω₂}.Nonempty) :
    ∃ ℳ : Set (Set V × Set V), ℳ.Nonempty ∧ ℳ ⊆ effEndSeps G k ∧ Disjoint ℳ 𝒩 ∧
      G.IsCanonicalEndFamily k (𝒩 ∪ ℳ) := by
  let 𝒰 : Set (Set V × Set V) := {p ∈ effEndSeps G k | (∀ q ∈ 𝒩, HNest p q) ∧
    ∃ ω₁ ω₂ : G.GraphEnd, G.minEndSepOrder ω₁ ω₂ = k ∧ G.SeparatesEnds p ω₁ ω₂ ∧
      ∀ q ∈ 𝒩, ¬ G.SeparatesEnds q ω₁ ω₂}
  have h𝒰_disj : Disjoint 𝒰 𝒩 := Set.disjoint_left.mpr fun p ⟨_, _, ω₁, ω₂, _, hsep, hunsep⟩ hp𝒩 ↦
    hunsep p hp𝒩 hsep
  have h𝒰_symm : ∀ p ∈ 𝒰, p.swap ∈ 𝒰 := fun p ⟨hpE, hnest, ω₁, ω₂, hord, hsep, hunsep⟩ ↦
    ⟨effEndSeps_symm hpE, fun q hq ↦ (hnest q hq).swap_left, ω₁, ω₂, hord, hsep.swap, hunsep⟩
  have h𝒰_inv : G.IsAutInvariant 𝒰 := by
    intro g p ⟨hpE, hnest, ω₁, ω₂, hord, hsep, hunsep⟩
    refine ⟨effEndSeps_inv k g hpE, fun q hq ↦ ?_, g.mapEnd ω₁, g.mapEnd ω₂,
      (minEndSepOrder_mapEnd g ω₁ ω₂).trans hord, mapEnd_separatesEnds g hsep, fun q hq hqsep ↦ ?_⟩
    · have h1 := hnest (hMap g.symm q) (h𝒩.inv g.symm hq)
      have h2 := (sepMap_sepNested_iff g).mpr h1
      rwa [sepMap_self_symm] at h2
    · have h1 := mapEnd_separatesEnds g.symm hqsep
      rw [mapEnd_symm_mapEnd, mapEnd_symm_mapEnd] at h1
      exact hunsep (hMap g.symm q) (h𝒩.inv g.symm hq) h1
  let μ (p : Set V × Set V) : ℕ := {r ∈ 𝒰 | SepCrosses r p}.ncard
  have hμ_fin (p : Set V × Set V) (hp : p ∈ 𝒰) : {r ∈ 𝒰 | SepCrosses r p}.Finite := by
    refine (finite_tight_separations_crossing hconn k (effEndSeps_tight hp.1)
      (effEndSeps_fin hp.1)).subset fun r ⟨hr𝒰, hcross⟩ ↦ ?_
    exact ⟨effEndSeps_tight hr𝒰.1, effEndSeps_fin hr𝒰.1, (effEndSeps_card hr𝒰.1).le, hcross.symm⟩
  have hμ_swap (p : Set V × Set V) : μ p.swap = μ p := by
    dsimp only [μ]; congr 1; ext r
    exact and_congr_right fun _ ↦ eq_or_swap_sepCrosses_right (.inr rfl)
  have hμ_map (g : G ≃g G) (p : Set V × Set V) : μ (hMap g p) = μ p := by
    dsimp only [μ]
    have himg : hMap g '' {r ∈ 𝒰 | SepCrosses r p} = {r ∈ 𝒰 | SepCrosses r (hMap g p)} := by
      ext s
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨r, ⟨hr𝒰, hcr⟩, rfl⟩
        exact ⟨h𝒰_inv g hr𝒰, (sepMap_sepCrosses_iff g).mpr hcr⟩
      · rintro ⟨hs𝒰, hcr⟩
        refine ⟨hMap g.symm s, ⟨h𝒰_inv g.symm hs𝒰, ?_⟩, sepMap_self_symm g s⟩
        have h1 := (sepMap_sepCrosses_iff g.symm).mpr hcr
        rwa [sepMap_symm_self] at h1
    rw [← himg]
    have hinj : Function.Injective (hMap g) := fun x y h ↦ by
      have := congrArg (hMap g.symm) h; simpa [sepMap_symm_self] using this
    exact Set.ncard_image_of_injective _ hinj
  let μ₀ : ℕ := sInf (μ '' 𝒰)
  let ℳ : Set (Set V × Set V) := {p ∈ 𝒰 | μ p = μ₀}
  have hℳ_ne : ℳ.Nonempty := by
    obtain ⟨p, hp𝒰, hpμ⟩ := Nat.sInf_mem (s := μ '' 𝒰) (hU_ne.image μ)
    exact ⟨p, hp𝒰, hpμ⟩
  have hℳ_sub_𝒰 : ℳ ⊆ 𝒰 := fun _ h ↦ h.1
  have hℳ_symm : ∀ p ∈ ℳ, p.swap ∈ ℳ := fun p ⟨hp𝒰, hpμ⟩ ↦
    ⟨h𝒰_symm p hp𝒰, (hμ_swap p).trans hpμ⟩
  have hℳ_inv : G.IsAutInvariant ℳ := fun g p ⟨hp𝒰, hpμ⟩ ↦
    ⟨h𝒰_inv g hp𝒰, (hμ_map g p).trans hpμ⟩
  have hℳ_nested : ∀ p ∈ ℳ, ∀ q ∈ ℳ, HNest p q := by
    intro p ⟨hp𝒰, hpμ⟩ q ⟨hq𝒰, hqμ⟩
    by_contra hcross
    have hcross' : SepCrosses p q := hcross
    have ⟨hpE, hpNest, ω₁, ω₂, hωord, hpω, hωunsep⟩ := hp𝒰
    have ⟨hqE, hqNest, η₁, η₂, hηord, hqη, hηunsep⟩ := hq𝒰
    have hcorners : ∃ p' q' : Set V × Set V, (p' = p ∨ p' = p.swap) ∧ (q' = q ∨ q' = q.swap) ∧
        hInf p' q' ∈ 𝒰 ∧ hSup p' q' ∈ 𝒰 := by
      have hnest_corners : ∀ {p' q' : Set V × Set V},
          (p' = p ∨ p' = p.swap) → (q' = q ∨ q' = q.swap) →
          (∀ r ∈ 𝒩, HNest (hInf p' q') r) ∧ (∀ r ∈ 𝒩, HNest (hSup p' q') r) := by
        intro p' q' hp' hq'
        have hcr : SepCrosses p' q' :=
          (eq_or_swap_sepCrosses_left hp').mpr ((eq_or_swap_sepCrosses_right hq').mpr hcross')
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · exact (sepNested_sepInf_of_nested hcr
            ((eq_or_swap_sepNested_left hp').mpr (hpNest r hr)).symm
            ((eq_or_swap_sepNested_left hq').mpr (hqNest r hr)).symm).symm
        · exact (sepNested_sepSup_of_nested hcr
            ((eq_or_swap_sepNested_left hp').mpr (hpNest r hr)).symm
            ((eq_or_swap_sepNested_left hq').mpr (hqNest r hr)).symm).symm
      by_cases hqω : G.SeparatesEnds q ω₁ ω₂
      · obtain ⟨p', hp'eq, hp'sep, hfp', hp'L, hp'R⟩ := orient_left_right_of_separatesEnds hpω
        obtain ⟨q', hq'eq, hq'sep, hfq', hq'L, hq'R⟩ := orient_left_right_of_separatesEnds hqω
        have hsub := sepInf_add_sepSup_ncard_le hfp' hfq'
        have hci : G.SeparatesEnds (hInf p' q') ω₁ ω₂ :=
          ⟨hp'sep.hInf hq'sep, hsub.1, .inl ⟨endOnLeft_sepInf hp'sep hq'sep hp'L hq'L,
            endOnRight_sepInf_of_left hp'sep hq'sep hp'R⟩⟩
        have hcs : G.SeparatesEnds (hSup p' q') ω₁ ω₂ :=
          ⟨hp'sep.hSup hq'sep, hsub.2.1, .inl ⟨endOnLeft_sepSup_of_left hp'sep hq'sep hp'L,
            endOnRight_sepSup hp'sep hq'sep hp'R hq'R⟩⟩
        have hki : k ≤ ((hInf p' q').1 ∩ (hInf p' q').2).ncard := hωord ▸ minEndSepOrder_le hci
        have hks : k ≤ ((hSup p' q').1 ∩ (hSup p' q').2).ncard := hωord ▸ minEndSepOrder_le hcs
        have hp'c : (p'.1 ∩ p'.2).ncard = k := (eq_or_swap_ncard hp'eq).trans (effEndSeps_card hpE)
        have hq'c : (q'.1 ∩ q'.2).ncard = k := (eq_or_swap_ncard hq'eq).trans (effEndSeps_card hqE)
        have hci_c : ((hInf p' q').1 ∩ (hInf p' q').2).ncard = k := by omega
        have hcs_c : ((hSup p' q').1 ∩ (hSup p' q').2).ncard = k := by omega
        have ⟨hni, hns⟩ := hnest_corners hp'eq hq'eq
        exact ⟨p', q', hp'eq, hq'eq,
          ⟨⟨ω₁, ω₂, hωord, hci, hci_c⟩, hni, ω₁, ω₂, hωord, hci, hωunsep⟩,
          ⟨⟨ω₁, ω₂, hωord, hcs, hcs_c⟩, hns, ω₁, ω₂, hωord, hcs, hωunsep⟩⟩
      · by_cases hpη : G.SeparatesEnds p η₁ η₂
        · obtain ⟨p', hp'eq, hp'sep, hfp', hp'L, hp'R⟩ := orient_left_right_of_separatesEnds hpη
          obtain ⟨q', hq'eq, hq'sep, hfq', hq'L, hq'R⟩ := orient_left_right_of_separatesEnds hqη
          have hsub := sepInf_add_sepSup_ncard_le hfp' hfq'
          have hci : G.SeparatesEnds (hInf p' q') η₁ η₂ :=
            ⟨hp'sep.hInf hq'sep, hsub.1, .inl ⟨endOnLeft_sepInf hp'sep hq'sep hp'L hq'L,
              endOnRight_sepInf_of_left hp'sep hq'sep hp'R⟩⟩
          have hcs : G.SeparatesEnds (hSup p' q') η₁ η₂ :=
            ⟨hp'sep.hSup hq'sep, hsub.2.1, .inl ⟨endOnLeft_sepSup_of_left hp'sep hq'sep hp'L,
              endOnRight_sepSup hp'sep hq'sep hp'R hq'R⟩⟩
          have hki : k ≤ ((hInf p' q').1 ∩ (hInf p' q').2).ncard :=
            hηord ▸ minEndSepOrder_le hci
          have hks : k ≤ ((hSup p' q').1 ∩ (hSup p' q').2).ncard :=
            hηord ▸ minEndSepOrder_le hcs
          have hp'c : (p'.1 ∩ p'.2).ncard = k :=
            (eq_or_swap_ncard hp'eq).trans (effEndSeps_card hpE)
          have hq'c : (q'.1 ∩ q'.2).ncard = k :=
            (eq_or_swap_ncard hq'eq).trans (effEndSeps_card hqE)
          have hci_c : ((hInf p' q').1 ∩ (hInf p' q').2).ncard = k := by omega
          have hcs_c : ((hSup p' q').1 ∩ (hSup p' q').2).ncard = k := by omega
          have ⟨hni, hns⟩ := hnest_corners hp'eq hq'eq
          exact ⟨p', q', hp'eq, hq'eq,
            ⟨⟨η₁, η₂, hηord, hci, hci_c⟩, hni, η₁, η₂, hηord, hci, hηunsep⟩,
            ⟨⟨η₁, η₂, hηord, hcs, hcs_c⟩, hns, η₁, η₂, hηord, hcs, hηunsep⟩⟩
        · obtain ⟨q', hq'eq, hq'sep, hfq', hq'L1, hq'L2⟩ :=
            orient_both_left_of_not_separatesEnds (effEndSeps_tight hqE).1 (effEndSeps_fin hqE) hqω
          obtain ⟨p', hp'eq, hp'sep, hfp', hp'R1, hp'R2⟩ :=
            orient_both_right_of_not_separatesEnds (effEndSeps_tight hpE).1 (effEndSeps_fin hpE) hpη
          have hsub := sepInf_add_sepSup_ncard_le hfp' hfq'
          have hci : G.SeparatesEnds (hInf p' q') ω₁ ω₂ :=
            separatesEnds_sepInf_of_both_left hp'sep hq'sep (hfp := hfp') (hfq := hfq')
              ((eq_or_swap_separatesEnds hp'eq).mpr hpω) hq'L1 hq'L2
          have hcs : G.SeparatesEnds (hSup p' q') η₁ η₂ :=
            separatesEnds_sepSup_of_both_right hp'sep hq'sep (hfp := hfp') (hfq := hfq')
              ((eq_or_swap_separatesEnds hq'eq).mpr hqη) hp'R1 hp'R2
          have hki : k ≤ ((hInf p' q').1 ∩ (hInf p' q').2).ncard :=
            hωord ▸ minEndSepOrder_le hci
          have hks : k ≤ ((hSup p' q').1 ∩ (hSup p' q').2).ncard :=
            hηord ▸ minEndSepOrder_le hcs
          have hp'c : (p'.1 ∩ p'.2).ncard = k :=
            (eq_or_swap_ncard hp'eq).trans (effEndSeps_card hpE)
          have hq'c : (q'.1 ∩ q'.2).ncard = k :=
            (eq_or_swap_ncard hq'eq).trans (effEndSeps_card hqE)
          have hci_c : ((hInf p' q').1 ∩ (hInf p' q').2).ncard = k := by omega
          have hcs_c : ((hSup p' q').1 ∩ (hSup p' q').2).ncard = k := by omega
          have ⟨hni, hns⟩ := hnest_corners hp'eq hq'eq
          exact ⟨p', q', hp'eq, hq'eq,
            ⟨⟨ω₁, ω₂, hωord, hci, hci_c⟩, hni, ω₁, ω₂, hωord, hci, hωunsep⟩,
            ⟨⟨η₁, η₂, hηord, hcs, hcs_c⟩, hns, η₁, η₂, hηord, hcs, hηunsep⟩⟩
    obtain ⟨p', q', hp'eq, hq'eq, hci𝒰, hcs𝒰⟩ := hcorners
    have hp'𝒰 : p' ∈ 𝒰 :=
      hp'eq.elim (fun h ↦ h ▸ hp𝒰) (fun h ↦ h ▸ h𝒰_symm p hp𝒰)
    have hq'𝒰 : q' ∈ 𝒰 :=
      hq'eq.elim (fun h ↦ h ▸ hq𝒰) (fun h ↦ h ▸ h𝒰_symm q hq𝒰)
    have hcr' : SepCrosses p' q' :=
      (eq_or_swap_sepCrosses_left hp'eq).mpr ((eq_or_swap_sepCrosses_right hq'eq).mpr hcross')
    let ℱ : Set (Set V × Set V) := {r ∈ 𝒰 | SepCrosses r p'} ∪ {r ∈ 𝒰 | SepCrosses r q'}
    have hℱfin : ℱ.Finite := (hμ_fin p' hp'𝒰).union (hμ_fin q' hq'𝒰)
    have hq'ℱ : q' ∈ ℱ := .inl ⟨hq'𝒰, hcr'.symm⟩
    have hlt := ncard_cross_hInf_add_hSup_lt hℱfin hq'ℱ hcr'
    have hEq_ci : {r ∈ ℱ | SepCrosses r (hInf p' q')} =
        {r ∈ 𝒰 | SepCrosses r (hInf p' q')} := by
      ext r
      refine ⟨fun ⟨hr, hcr⟩ ↦ ⟨hr.elim (fun h ↦ h.1) (fun h ↦ h.1), hcr⟩,
        fun ⟨hr𝒰, hcr⟩ ↦ ⟨?_, hcr⟩⟩
      by_contra hnot
      have hnp' : HNest r p' := by by_contra hc; exact hnot (.inl ⟨hr𝒰, hc⟩)
      have hnq' : HNest r q' := by by_contra hc; exact hnot (.inr ⟨hr𝒰, hc⟩)
      exact hcr (sepNested_sepInf_of_nested hcr' hnp' hnq')
    have hEq_cs : {r ∈ ℱ | SepCrosses r (hSup p' q')} =
        {r ∈ 𝒰 | SepCrosses r (hSup p' q')} := by
      ext r
      refine ⟨fun ⟨hr, hcr⟩ ↦ ⟨hr.elim (fun h ↦ h.1) (fun h ↦ h.1), hcr⟩,
        fun ⟨hr𝒰, hcr⟩ ↦ ⟨?_, hcr⟩⟩
      by_contra hnot
      have hnp' : HNest r p' := by by_contra hc; exact hnot (.inl ⟨hr𝒰, hc⟩)
      have hnq' : HNest r q' := by by_contra hc; exact hnot (.inr ⟨hr𝒰, hc⟩)
      exact hcr (sepNested_sepSup_of_nested hcr' hnp' hnq')
    have hEq_p' : {r ∈ ℱ | SepCrosses r p'} = {r ∈ 𝒰 | SepCrosses r p'} := by
      ext r
      exact ⟨fun ⟨hr, hcr⟩ ↦ ⟨hr.elim (fun h ↦ h.1) (fun h ↦ h.1), hcr⟩,
        fun ⟨hr𝒰, hcr⟩ ↦ ⟨.inl ⟨hr𝒰, hcr⟩, hcr⟩⟩
    have hEq_q' : {r ∈ ℱ | SepCrosses r q'} = {r ∈ 𝒰 | SepCrosses r q'} := by
      ext r
      exact ⟨fun ⟨hr, hcr⟩ ↦ ⟨hr.elim (fun h ↦ h.1) (fun h ↦ h.1), hcr⟩,
        fun ⟨hr𝒰, hcr⟩ ↦ ⟨.inr ⟨hr𝒰, hcr⟩, hcr⟩⟩
    rw [hEq_ci, hEq_cs, hEq_p', hEq_q'] at hlt
    have hμp' : μ p' = μ₀ :=
      hp'eq.elim (fun h ↦ h ▸ hpμ) (fun h ↦ h ▸ (hμ_swap p).trans hpμ)
    have hμq' : μ q' = μ₀ :=
      hq'eq.elim (fun h ↦ h ▸ hqμ) (fun h ↦ h ▸ (hμ_swap q).trans hqμ)
    have hle1 : μ₀ ≤ μ (hInf p' q') := Nat.sInf_le ⟨hInf p' q', hci𝒰, rfl⟩
    have hle2 : μ₀ ≤ μ (hSup p' q') := Nat.sInf_le ⟨hSup p' q', hcs𝒰, rfl⟩
    change μ (hInf p' q') + μ (hSup p' q') < μ p' + μ q' at hlt
    omega
  refine ⟨ℳ, hℳ_ne, fun p hp ↦ hp.1.1, h𝒰_disj.mono_left hℳ_sub_𝒰, ?_⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro p (hp𝒩 | hpℳ)
    · exact h𝒩.sys.tight p hp𝒩
    · exact effEndSeps_tight hpℳ.1.1
  · rintro p (hp𝒩 | hpℳ)
    · exact h𝒩.sys.fin p hp𝒩
    · exact effEndSeps_fin hpℳ.1.1
  · rintro p (hp𝒩 | hpℳ)
    · exact h𝒩.sys.order_le p hp𝒩
    · exact (effEndSeps_card hpℳ.1.1).le
  · rintro p (hp𝒩 | hpℳ)
    · exact .inl (h𝒩.sys.symm p hp𝒩)
    · exact .inr (hℳ_symm p hpℳ)
  · rintro p (hp𝒩 | hpℳ) q (hq𝒩 | hqℳ)
    · exact h𝒩.sys.nested p hp𝒩 q hq𝒩
    · exact (hqℳ.1.2.1 p hp𝒩).symm
    · exact hpℳ.1.2.1 q hq𝒩
    · exact hℳ_nested p hpℳ q hqℳ
  · rintro g p (hp𝒩 | hpℳ)
    · exact .inl (h𝒩.inv g hp𝒩)
    · exact .inr (hℳ_inv g hpℳ)
  · rintro p (hp𝒩 | hpℳ)
    · exact h𝒩.efficient p hp𝒩
    · obtain ⟨ω₁, ω₂, hord, hsep, hcard⟩ := hpℳ.1.1
      exact ⟨ω₁, ω₂, hsep, hcard.trans hord.symm⟩

/-- Exhaustively extends a canonical end system `𝒩` at level `k` until it separates every pair of
distinct ends of minimum separating order `k`. -/
private lemma extend_canonicalEndSystem [G.LocallyFinite] (hconn : G.Connected)
    (hqt : G.IsQuasiTransitive) (k : ℕ) {𝒩 : Set (Set V × Set V)}
    (h𝒩 : G.IsCanonicalEndFamily k 𝒩) :
    ∃ 𝒩' : Set (Set V × Set V), 𝒩 ⊆ 𝒩' ∧ G.IsCanonicalEndFamily k 𝒩' ∧
      ∀ ω₁ ω₂ : G.GraphEnd, ω₁ ≠ ω₂ → G.minEndSepOrder ω₁ ω₂ = k →
        ∃ e ∈ 𝒩', G.SeparatesEnds e ω₁ ω₂ := by
  obtain ⟨ℱ₀, hℱ₀fin, hℱ₀cov⟩ := exists_finite_orbit_reps_tight_separations hconn hqt k
  let ℱ : Set (Set V × Set V) := ℱ₀ ∩ effEndSeps G k
  have hℱfin : ℱ.Finite := hℱ₀fin.subset Set.inter_subset_left
  suffices aux : ∀ n : ℕ, ∀ 𝒩₁ : Set (Set V × Set V),
      G.IsCanonicalEndFamily k 𝒩₁ → (ℱ \ 𝒩₁).ncard ≤ n →
      ∃ 𝒩' : Set (Set V × Set V), 𝒩₁ ⊆ 𝒩' ∧ G.IsCanonicalEndFamily k 𝒩' ∧
        ∀ ω₁ ω₂ : G.GraphEnd, ω₁ ≠ ω₂ → G.minEndSepOrder ω₁ ω₂ = k →
          ∃ e ∈ 𝒩', G.SeparatesEnds e ω₁ ω₂ from
    aux (ℱ \ 𝒩).ncard 𝒩 h𝒩 le_rfl
  intro n
  induction n with
  | zero =>
    intro 𝒩₁ h𝒩₁ hcard0
    refine ⟨𝒩₁, Set.Subset.rfl, h𝒩₁, fun ω₁ ω₂ hne hord ↦ ?_⟩
    by_contra hunsep
    push Not at hunsep
    obtain ⟨p, hpE, hpsep, hpnest⟩ :=
      exists_efficient_nested_of_unseparated hconn h𝒩₁ hne hord hunsep
    obtain ⟨ℳ, hℳne, hℳsubE, hℳdisj, _⟩ :=
      exists_canonical_step_extension hconn h𝒩₁ ⟨p, hpE, hpnest, ω₁, ω₂, hord, hpsep, hunsep⟩
    obtain ⟨r, hrℳ⟩ := hℳne
    obtain ⟨g, q, hqℱ₀, hgq⟩ := hℱ₀cov r (effEndSeps_tight (hℳsubE hrℳ))
      (effEndSeps_fin (hℳsubE hrℳ)) (effEndSeps_card (hℳsubE hrℳ)).le
    have hq_eq : q = hMap g.symm r := by rw [← hgq, sepMap_symm_self]
    have hqE : q ∈ effEndSeps G k := hq_eq ▸ effEndSeps_inv k g.symm (hℳsubE hrℳ)
    have hqNot𝒩₁ : q ∉ 𝒩₁ := fun hq𝒩₁ ↦
      Set.disjoint_left.mp hℳdisj hrℳ (hgq ▸ h𝒩₁.inv g hq𝒩₁)
    have hpos : 0 < (ℱ \ 𝒩₁).ncard :=
      (Set.ncard_pos (hℱfin.subset Set.sdiff_subset)).mpr ⟨q, ⟨hqℱ₀, hqE⟩, hqNot𝒩₁⟩
    omega
  | succ m ih =>
    intro 𝒩₁ h𝒩₁ hcard
    let 𝒰 : Set (Set V × Set V) := {p ∈ effEndSeps G k | (∀ q ∈ 𝒩₁, HNest p q) ∧
      ∃ ω₁ ω₂ : G.GraphEnd, G.minEndSepOrder ω₁ ω₂ = k ∧ G.SeparatesEnds p ω₁ ω₂ ∧
        ∀ q ∈ 𝒩₁, ¬ G.SeparatesEnds q ω₁ ω₂}
    by_cases hU : 𝒰.Nonempty
    · obtain ⟨ℳ, hℳne, hℳsubE, hℳdisj, hcan'⟩ :=
        exists_canonical_step_extension hconn h𝒩₁ hU
      obtain ⟨r, hrℳ⟩ := hℳne
      obtain ⟨g, q, hqℱ₀, hgq⟩ := hℱ₀cov r (effEndSeps_tight (hℳsubE hrℳ))
        (effEndSeps_fin (hℳsubE hrℳ)) (effEndSeps_card (hℳsubE hrℳ)).le
      have hq_eq : q = hMap g.symm r := by rw [← hgq, sepMap_symm_self]
      have hqE : q ∈ effEndSeps G k := hq_eq ▸ effEndSeps_inv k g.symm (hℳsubE hrℳ)
      have hqNot𝒩₁ : q ∉ 𝒩₁ := fun hq𝒩₁ ↦
        Set.disjoint_left.mp hℳdisj hrℳ (hgq ▸ h𝒩₁.inv g hq𝒩₁)
      have hqIn : q ∈ ℱ \ 𝒩₁ := ⟨⟨hqℱ₀, hqE⟩, hqNot𝒩₁⟩
      have hqℳ : q ∈ 𝒩₁ ∪ ℳ := by
        have h := hcan'.inv g.symm (Set.mem_union_right 𝒩₁ hrℳ)
        rwa [← hq_eq] at h
      have hqNot' : q ∉ ℱ \ (𝒩₁ ∪ ℳ) := fun h ↦ h.2 hqℳ
      have hsub : ℱ \ (𝒩₁ ∪ ℳ) ⊆ ℱ \ 𝒩₁ := fun x ⟨hxℱ, hx⟩ ↦ ⟨hxℱ, fun h ↦ hx (.inl h)⟩
      have hlt : (ℱ \ (𝒩₁ ∪ ℳ)).ncard < (ℱ \ 𝒩₁).ncard :=
        Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hqNot' (heq ▸ hqIn)⟩)
          (hℱfin.subset Set.sdiff_subset)
      obtain ⟨𝒩', hsub', hcan'', hdist'⟩ := ih (𝒩₁ ∪ ℳ) hcan' (by omega)
      exact ⟨𝒩', Set.subset_union_left.trans hsub', hcan'', hdist'⟩
    · refine ⟨𝒩₁, Set.Subset.rfl, h𝒩₁, fun ω₁ ω₂ hne hord ↦ ?_⟩
      by_contra hunsep
      push Not at hunsep
      obtain ⟨p, hpE, hpsep, hpnest⟩ :=
        exists_efficient_nested_of_unseparated hconn h𝒩₁ hne hord hunsep
      exact hU ⟨p, hpE, hpnest, ω₁, ω₂, hord, hpsep, hunsep⟩

/-- Existence of a monotone chain `𝒩 0 ⊆ 𝒩 1 ⊆ 𝒩 2 ⊆ ⋯` of canonical end systems such that `𝒩 k`
efficiently distinguishes all pairs of ends of minimum separating order at most `k`. -/
theorem exists_canonicalEndSystem_chain [G.LocallyFinite] (hconn : G.Connected)
    (hqt : G.IsQuasiTransitive) :
    ∃ 𝒩 : ℕ → Set (Set V × Set V),
      (∀ k, G.IsCanonicalEndFamily k (𝒩 k)) ∧
      (∀ k, 𝒩 k ⊆ 𝒩 (k + 1)) ∧
      (∀ k (ω₁ ω₂ : G.GraphEnd), ω₁ ≠ ω₂ → G.minEndSepOrder ω₁ ω₂ ≤ k →
        ∃ e ∈ 𝒩 k, G.SeparatesEnds e ω₁ ω₂) := by
  classical
  let Inv (k : ℕ) (𝒩 : Set (Set V × Set V)) : Prop :=
    G.IsCanonicalEndFamily k 𝒩 ∧
    ∀ ω₁ ω₂ : G.GraphEnd, ω₁ ≠ ω₂ → G.minEndSepOrder ω₁ ω₂ ≤ k →
      ∃ e ∈ 𝒩, G.SeparatesEnds e ω₁ ω₂
  have h0 : Inv 0 ∅ := by
    refine ⟨⟨⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim,
        fun _ h ↦ h.elim⟩, fun _ _ h ↦ h.elim, fun _ h ↦ h.elim⟩, fun ω₁ ω₂ hne hle ↦ ?_⟩
    obtain ⟨p, hpsep, hpcard⟩ := exists_minEndSepOrder hne
    have htight := isTightSeparation_of_minEndSepOrder hpsep hpcard
    have hneS := IsTightSeparation.inter_nonempty hconn htight
    have hpos : 0 < (p.1 ∩ p.2).ncard := (Set.ncard_pos hpsep.2.1).mpr hneS
    omega
  have hstep : ∀ k (𝒩 : Set (Set V × Set V)), Inv k 𝒩 →
      ∃ 𝒩' : Set (Set V × Set V), 𝒩 ⊆ 𝒩' ∧ Inv (k + 1) 𝒩' := by
    intro k 𝒩 ⟨hcan, hdist⟩
    obtain ⟨𝒩', hsub, hcan', hdistEq⟩ :=
      extend_canonicalEndSystem hconn hqt (k + 1) (hcan.mono (Nat.le_succ k))
    refine ⟨𝒩', hsub, hcan', fun ω₁ ω₂ hne hle ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨e, he𝒩, hsep⟩ := hdist ω₁ ω₂ hne (Nat.le_of_lt_succ hlt)
      exact ⟨e, hsub he𝒩, hsep⟩
    · exact hdistEq ω₁ ω₂ hne heq
  let seq : ∀ k : ℕ, {𝒩 : Set (Set V × Set V) // Inv k 𝒩} :=
    Nat.rec ⟨∅, h0⟩ fun k prev ↦
      ⟨(hstep k prev.1 prev.2).choose, (hstep k prev.1 prev.2).choose_spec.2⟩
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1, fun k ↦ ?_, fun k ↦ (seq k).2.2⟩
  exact (hstep k (seq k).1 (seq k).2).choose_spec.1

end CanonicalEndSystems

/-! ### 2. Bag Connectivity Property `(*_k)` via Torso-Ray Lifting -/

section BagPropertyStar

variable {V : Type u} {G : SimpleGraph V}

private lemma minEndSepOrder_le_of_endComponent_ne {S : Set V} (hS : S.Finite)
    {ω₁ ω₂ : G.GraphEnd} (hne : ω₁.endComponent hS ≠ ω₂.endComponent hS) :
    G.minEndSepOrder ω₁ ω₂ ≤ S.ncard := by
  let C₁ : Set V := (ω₁.endComponent hS : Set V)
  let p : Set V × Set V := (S ∪ C₁, C₁ᶜ)
  have hsep : G.IsSeparation p.1 p.2 := by
    refine ⟨?_, fun u hu v hv hadj ↦ ?_⟩
    · ext x; simp only [p, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
    · have huC : u ∈ C₁ := hu.1.resolve_left fun huS ↦ hu.2 fun huC1 ↦
        (ω₁.endComponent hS).notMem_of_mem huC1 huS
      have hvS : v ∉ S := fun h ↦ hv.2 (.inl h)
      exact hv.1 ((ω₁.endComponent hS).mem_of_adj u v huC hvS hadj)
  have hinter : p.1 ∩ p.2 = S := by
    ext x; simp only [p, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    exact ⟨fun ⟨hx, hnot⟩ ↦ hx.resolve_right hnot,
      fun hxS ↦ ⟨.inl hxS, fun hxC ↦ (ω₁.endComponent hS).notMem_of_mem hxC hxS⟩⟩
  have hfin : (p.1 ∩ p.2).Finite := hinter ▸ hS
  have hdiff1 : p.1 \ p.2 = C₁ := by
    ext x; simp only [p, Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff, not_not]
    exact ⟨fun ⟨_, hxC⟩ ↦ hxC, fun hxC ↦ ⟨.inr hxC, hxC⟩⟩
  have hdiff2 : p.2 \ p.1 = (S ∪ C₁)ᶜ := by
    ext x; simp only [p, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_union, not_or]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2⟩⟩
  have aux : ∀ (ω : G.GraphEnd), (ω.endComponent hfin : Set V) = (ω.endComponent hS : Set V) := by
    intro ω
    have aux' : ∀ {S₁ S₂ : Set V} (_h : S₁ = S₂) (h1 : S₁.Finite) (h2 : S₂.Finite),
        (ω.endComponent h1 : Set V) = (ω.endComponent h2 : Set V) := by
      rintro _ _ rfl _ _; rfl
    exact aux' hinter hfin hS
  have hpsep : G.SeparatesEnds p ω₁ ω₂ := by
    refine ⟨hsep, hfin, .inl ⟨?_, ?_⟩⟩
    · change (ω₁.endComponent hfin : Set V) ⊆ p.1 \ p.2
      rw [aux ω₁, hdiff1]
    · change (ω₂.endComponent hfin : Set V) ⊆ p.2 \ p.1
      rw [aux ω₂, hdiff2]
      intro x hx hxSC
      exact hxSC.elim ((ω₂.endComponent hS).notMem_of_mem hx) fun hxC1 ↦
        hne (hxC1.2.symm.trans hx.2)
  have hle := minEndSepOrder_le hpsep
  rwa [hinter] at hle

/-- Lifting a torso ray avoiding bad adhesions into a `G`-ray inside a component `C` of `G - S`
that visits `treeBag 𝒩 O` infinitely often. -/
private lemma exists_ray_in_component_meeting_bag_infinitely [G.LocallyFinite]
    (hconn : G.Connected) {k : ℕ} {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩)
    (O : TreeNode 𝒩) {S : Set V} (hS : S.Finite) (C : G.ComponentCompl S)
    (hCinf : ((C : Set V) ∩ treeBag 𝒩 O).Infinite) :
    ∃ r : G.Ray, r.toEnd.endComponent hS = C ∧
      ∀ N : ℕ, ∃ n ≥ N, r.1 n ∈ treeBag 𝒩 O := by
  classical
  let E_bad : Set (Set V × Set V) :=
    {e ∈ 𝒩 | ∃ P : TreeNode 𝒩, O.1 \ P.1 = {e} ∧ ((e.1 \ e.2) ∩ S).Nonempty}
  have hE_bad_fin : E_bad.Finite := by
    let pick : Set V × Set V → V := fun e ↦
      if h : ((e.1 \ e.2) ∩ S).Nonempty then h.choose else (hconn.nonempty).some
    have hmaps : ∀ e ∈ E_bad, pick e ∈ S := fun e ⟨_, _, _, hne⟩ ↦ by
      dsimp only [pick]; split_ifs; exact hne.choose_spec.2
    have hinj : Set.InjOn pick E_bad := by
      intro e₁ ⟨he₁, P₁, hd₁, hne₁⟩ e₂ ⟨he₂, P₂, hd₂, hne₂⟩ heq
      by_contra hne
      have hPne : P₁ ≠ P₂ := fun hP ↦
        hne (Set.singleton_eq_singleton_iff.mp (hd₁.symm.trans (hP ▸ hd₂)))
      have h1 : pick e₁ ∈ e₁.1 \ e₁.2 := by dsimp [pick]; split_ifs; exact hne₁.choose_spec.1
      have h2 : pick e₂ ∈ e₂.1 \ e₂.2 := by dsimp [pick]; split_ifs; exact hne₂.choose_spec.1
      exact Set.disjoint_left.mp (disjoint_attachedSides_of_ne h𝒩 he₁ he₂ hd₁ hd₂ hPne)
        h1 (heq ▸ h2)
    exact (hS.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj
  let S_t : Set (treeBag 𝒩 O) := {x : treeBag 𝒩 O | x.1 ∈ S ∨ ∃ e ∈ E_bad, x.1 ∈ e.1 ∩ e.2}
  have hS_t_fin : S_t.Finite := by
    have h1 : {x : treeBag 𝒩 O | x.1 ∈ S}.Finite := hS.preimage Subtype.val_injective.injOn
    have h2 : {x : treeBag 𝒩 O | ∃ e ∈ E_bad, x.1 ∈ e.1 ∩ e.2}.Finite :=
      (hE_bad_fin.biUnion fun e he ↦ h𝒩.fin e he.1).preimage Subtype.val_injective.injOn |>.subset
        fun x ⟨e, he, hxe⟩ ↦ Set.mem_biUnion he hxe
    exact h1.union h2
  let H := G.bagTorso 𝒩 O
  let _ : H.LocallyFinite := locallyFiniteBagTorso hconn h𝒩 O
  have hHpre : H.Preconnected := preconnected_bagTorso hconn h𝒩 O
  have _ : Finite (H.ComponentCompl S_t) := hFinite_compCompl hHpre hS_t_fin
  have hstep_lift : ∀ {x y : treeBag 𝒩 O}, H.Adj x y → x ∉ S_t → y ∉ S_t →
      ∃ w : G.Walk x.1 y.1,
        (∀ z ∈ w.support, z ∉ S) ∧
        (∀ z ∈ w.support, z ∈ treeBag 𝒩 O → z = x.1 ∨ z = y.1) ∧
        (∀ z ∈ w.support, z ∉ treeBag 𝒩 O →
          ∃ (P : TreeNode 𝒩) (e : Set V × Set V), e ∈ 𝒩 ∧ O.1 \ P.1 = {e} ∧
            x.1 ∈ e.1 ∩ e.2 ∧ z ∈ e.1 \ e.2) := by
    intro x y hadj hxS_t hyS_t
    have hxS : x.1 ∉ S := fun h ↦ hxS_t (.inl h)
    have hyS : y.1 ∉ S := fun h ↦ hyS_t (.inl h)
    rcases hadj.2 with hGadj | ⟨P, ⟨e, he, hdiff⟩, hxP, hyP⟩
    · refine ⟨Walk.cons hGadj Walk.nil, fun z hz ↦ ?_, fun z hz _ ↦ ?_, fun z hz hzbag ↦ ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact hxS
        · exact (List.mem_singleton.mp hz') ▸ hyS
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact .inl rfl
        · exact .inr (List.mem_singleton.mp hz')
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact (hzbag x.2).elim
        · exact (hzbag ((List.mem_singleton.mp hz') ▸ y.2)).elim
    · have hTD := isTreeDecomposition_treeGraph hconn h𝒩
      have hinter : treeBag 𝒩 O ∩ treeBag 𝒩 P = e.1 ∩ e.2 := by
        rw [← hTD.edgeSep_inter_eq ⟨e, he, hdiff⟩,
          edgeSep_treeGraph_eq_swap hconn h𝒩 he hdiff, Prod.fst_swap, Prod.snd_swap, Set.inter_comm]
      have hx_e : x.1 ∈ e.1 ∩ e.2 := hinter ▸ ⟨x.2, hxP⟩
      have hy_e : y.1 ∈ e.1 ∩ e.2 := hinter ▸ ⟨y.2, hyP⟩
      have hdisj_eS : Disjoint (e.1 \ e.2) S := by
        rw [Set.disjoint_iff_inter_eq_empty]
        by_contra hne
        exact hxS_t (.inr ⟨e, ⟨he, P, hdiff, Set.nonempty_iff_ne_empty.mpr hne⟩, hx_e⟩)
      obtain ⟨w, hw⟩ := exists_walk_in_attachedSide h𝒩 he hx_e hy_e
      refine ⟨w, fun z hz ↦ ?_, fun z hz hzbag ↦ ?_, fun z hz hzbag ↦ ?_⟩
      · rcases hw z hz with rfl | rfl | hside
        · exact hxS
        · exact hyS
        · exact Set.disjoint_left.mp hdisj_eS hside
      · rcases hw z hz with rfl | rfl | hside
        · exact .inl rfl
        · exact .inr rfl
        · exact (Set.disjoint_left.mp (disjoint_attachedSide_treeBag hdiff) hside hzbag).elim
      · rcases hw z hz with rfl | rfl | hside
        · exact (hzbag x.2).elim
        · exact (hzbag y.2).elim
        · exact ⟨P, e, he, hdiff, hx_e, hside⟩
  -- Pick a component `K` of `H - S_t` infinitely meeting `{x | x.1 ∈ C}`.
  let C_bag : Set (treeBag 𝒩 O) := {x : treeBag 𝒩 O | x.1 ∈ C} \ S_t
  have hC_bag_inf : C_bag.Infinite := by
    have h1 : ({x : treeBag 𝒩 O | x.1 ∈ C}).Infinite := by
      have himg : Subtype.val '' {x : treeBag 𝒩 O | x.1 ∈ C} = (C : Set V) ∩ treeBag 𝒩 O := by
        ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_inter_iff]
        exact ⟨fun ⟨w, hwO, hwC, h⟩ ↦ h ▸ ⟨hwC, hwO⟩, fun ⟨hvC, hvO⟩ ↦ ⟨v, hvO, hvC, rfl⟩⟩
      exact fun hfin ↦ hCinf (himg ▸ hfin.image _)
    exact h1.sdiff hS_t_fin
  have hcov : C_bag ⊆ ⋃ K : H.ComponentCompl S_t, (K : Set (treeBag 𝒩 O)) ∩ C_bag := fun x hx ↦
    Set.mem_iUnion.mpr ⟨H.componentComplMk hx.2, H.componentComplMk_mem hx.2, hx⟩
  have hex_K : ∃ K : H.ComponentCompl S_t, ((K : Set (treeBag 𝒩 O)) ∩ C_bag).Infinite := by
    by_contra hall
    push Not at hall
    exact hC_bag_inf ((Set.finite_iUnion hall).subset hcov)
  obtain ⟨K, hK_inf⟩ := hex_K
  have hK_all_C : ∀ x ∈ K, x.1 ∈ C := by
    obtain ⟨x₀, hx₀K, hx₀C⟩ := hK_inf.nonempty
    intro x hxK
    obtain ⟨q⟩ := ConnectedComponent.exact (hx₀K.2.trans hxK.2.symm)
    have hreach : ∀ {a b : (S_tᶜ : Set (treeBag 𝒩 O))}, (H.induce S_tᶜ).Walk a b →
        a.1.1 ∈ C → b.1.1 ∈ C := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons u v _ huv tl ih =>
        intro huC
        obtain ⟨w, hwS, _, _⟩ := hstep_lift huv u.2 v.2
        have hvS : v.1.1 ∉ S := fun h ↦ v.2 (.inl h)
        have hrg : (G.induce Sᶜ).Reachable ⟨u.1.1, C.notMem_of_mem huC⟩ ⟨v.1.1, hvS⟩ :=
          ⟨w.induce Sᶜ hwS⟩
        exact ih ⟨hvS, (ConnectedComponent.sound hrg).symm.trans huC.2⟩
    exact hreach q hx₀C.1
  obtain ⟨r_t, hr_t_mem, -⟩ := exists_ray_of_infinite_componentCompl hS_t_fin
    (hK_inf.mono Set.inter_subset_left)
  have hseg_ex : ∀ n : ℕ, ∃ w : G.Walk (r_t.1 n).1 (r_t.1 (n + 1)).1,
      (∀ z ∈ w.support, z ∉ S) ∧
      (∀ z ∈ w.support, z ∈ treeBag 𝒩 O → z = (r_t.1 n).1 ∨ z = (r_t.1 (n + 1)).1) ∧
      (∀ z ∈ w.support, z ∉ treeBag 𝒩 O →
        ∃ (P : TreeNode 𝒩) (e : Set V × Set V), e ∈ 𝒩 ∧ O.1 \ P.1 = {e} ∧
          (r_t.1 n).1 ∈ e.1 ∩ e.2 ∧ z ∈ e.1 \ e.2) := fun n ↦
    hstep_lift (r_t.adj n) (K.notMem_of_mem (hr_t_mem n)) (K.notMem_of_mem (hr_t_mem (n + 1)))
  choose seg hseg_notS hseg_bag hseg_out using hseg_ex
  have hlen_pos (n : ℕ) : 0 < (seg n).length := by
    rcases Nat.eq_zero_or_pos (seg n).length with h0 | hpos
    · have heq := Walk.eq_of_length_eq_zero h0
      have hne : n ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_self n)
      exact (hne (r_t.injective (Subtype.ext heq))).elim
    · exact hpos
  let cum : ℕ → ℕ := Nat.rec 0 fun n prev ↦ prev + (seg n).length
  have hcum_strict : StrictMono cum := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_add_of_pos_right (hlen_pos n)
  have hcum_ge (n : ℕ) : n ≤ cum n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => have := hlen_pos n; change n + 1 ≤ cum n + (seg n).length; omega
  have hcum_ex (m : ℕ) : ∃ n, m < cum n := ⟨m + 1, by have := hcum_ge (m + 1); omega⟩
  let blk (m : ℕ) : ℕ := @Nat.find (fun n ↦ m < cum n) (fun n ↦ Nat.decLt m (cum n)) (hcum_ex m) - 1
  have hblk_range (m : ℕ) : cum (blk m) ≤ m ∧ m < cum (blk m + 1) := by
    let t := @Nat.find (fun n ↦ m < cum n) (fun n ↦ Nat.decLt m (cum n)) (hcum_ex m)
    have ht : m < cum t :=
      @Nat.find_spec (fun n ↦ m < cum n) (fun n ↦ Nat.decLt m (cum n)) (hcum_ex m)
    have htpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · change m < cum t at ht; rw [h0] at ht; change m < 0 at ht; omega
      · exact hpos
    have hprev : ¬ m < cum (t - 1) :=
      @Nat.find_min (fun n ↦ m < cum n) (fun n ↦ Nat.decLt m (cum n)) (hcum_ex m) (t - 1) (by omega)
    have hsucc : blk m + 1 = t := by dsimp [blk, t]; omega
    rw [hsucc]
    exact ⟨not_lt.mp hprev, ht⟩
  let w : ℕ → V := fun m ↦ (seg (blk m)).getVert (m - cum (blk m))
  have hw_supp (m : ℕ) : w m ∈ (seg (blk m)).support := Walk.getVert_mem_support _ _
  have hw_in_C (m : ℕ) : w m ∈ C := by
    have hstart : (r_t.1 (blk m)).1 ∈ C := hK_all_C _ (hr_t_mem (blk m))
    have hnotS : w m ∉ S := hseg_notS (blk m) (w m) (hw_supp m)
    let p_pre := (seg (blk m)).takeUntil (w m) (hw_supp m)
    have hp_notS : ∀ z ∈ p_pre.support, z ∉ S := fun z hz ↦
      hseg_notS (blk m) z (Walk.support_takeUntil_subset_support _ _ hz)
    have hreach : (G.induce Sᶜ).Reachable ⟨(r_t.1 (blk m)).1, C.notMem_of_mem hstart⟩
        ⟨w m, hnotS⟩ := ⟨p_pre.induce Sᶜ hp_notS⟩
    exact ⟨hnotS, (ConnectedComponent.sound hreach).symm.trans hstart.2⟩
  have hw_adj (m : ℕ) : G.Adj (w m) (w (m + 1)) := by
    have ⟨hlo, hhi⟩ := hblk_range m
    have hlen : cum (blk m + 1) = cum (blk m) + (seg (blk m)).length := rfl
    by_cases hlast : m + 1 = cum (blk m + 1)
    · have hblk1 : blk (m + 1) = blk m + 1 := by
        have ⟨h1, h2⟩ := hblk_range (m + 1)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : cum (blk (m + 1) + 1) ≤ cum (blk m + 1) :=
            hcum_strict.monotone (show blk (m + 1) + 1 ≤ blk m + 1 by omega)
          omega
        · have : cum (blk m + 1) < cum (blk (m + 1)) := hcum_strict hgt
          omega
      have hstart : w (m + 1) = (r_t.1 (blk m + 1)).1 := by
        dsimp only [w]; rw [hblk1, hlast, Nat.sub_self, Walk.getVert_zero]
      have hstep_adj := (seg (blk m)).adj_getVert_succ (i := m - cum (blk m)) (by omega)
      have hend : (seg (blk m)).getVert (m - cum (blk m) + 1) = (r_t.1 (blk m + 1)).1 := by
        rw [show m - cum (blk m) + 1 = (seg (blk m)).length by omega, Walk.getVert_length]
      rw [hstart, ← hend]; exact hstep_adj
    · have hblk1 : blk (m + 1) = blk m := by
        have ⟨h1, h2⟩ := hblk_range (m + 1)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : cum (blk (m + 1) + 1) ≤ cum (blk m) :=
            hcum_strict.monotone (show blk (m + 1) + 1 ≤ blk m by omega)
          omega
        · have : cum (blk m + 1) ≤ cum (blk (m + 1)) :=
            hcum_strict.monotone (show blk m + 1 ≤ blk (m + 1) by omega)
          omega
      dsimp only [w]; rw [hblk1, show m + 1 - cum (blk m) = m - cum (blk m) + 1 by omega]
      exact (seg (blk m)).adj_getVert_succ (by omega)
  -- For any attached edge `e`, only finitely many blocks `n` have vertices in `e.1 \ e.2`.
  have hblk_in_side_fin : ∀ {P₀ : TreeNode 𝒩} {e₀ : Set V × Set V}, e₀ ∈ 𝒩 → O.1 \ P₀.1 = {e₀} →
      {n : ℕ | ∃ z ∈ (seg n).support, z ∈ e₀.1 \ e₀.2}.Finite := by
    intro P₀ e₀ he₀ hd₀
    have hsub : {n : ℕ | ∃ z ∈ (seg n).support, z ∈ e₀.1 \ e₀.2} ⊆
        {n : ℕ | (r_t.1 n).1 ∈ e₀.1 ∩ e₀.2} := by
      rintro n ⟨z, hzsupp, hzside⟩
      have hznotO : z ∉ treeBag 𝒩 O := fun hzO ↦
        Set.disjoint_left.mp (disjoint_attachedSide_treeBag hd₀) hzside hzO
      obtain ⟨P, e, he, hd, hrn_e, hzside'⟩ := hseg_out n z hzsupp hznotO
      have hPeq : P = P₀ := by
        by_contra hPne
        exact Set.disjoint_left.mp (disjoint_attachedSides_of_ne h𝒩 he he₀ hd hd₀ hPne)
          hzside' hzside
      subst hPeq
      have heeq : e = e₀ := Set.singleton_eq_singleton_iff.mp (hd.symm.trans hd₀)
      exact heeq ▸ hrn_e
    have hfin_e₀ : {n : ℕ | (r_t.1 n).1 ∈ e₀.1 ∩ e₀.2}.Finite :=
      (h𝒩.fin e₀ he₀).preimage (Subtype.val_injective.comp r_t.injective).injOn
    exact hfin_e₀.subset hsub
  have hw_fin : ∀ v : V, {m : ℕ | w m = v}.Finite := fun v ↦ by
    have hblk_fin : {n : ℕ | v ∈ (seg n).support}.Finite := by
      by_cases hvO : v ∈ treeBag 𝒩 O
      · have hsub : {n : ℕ | v ∈ (seg n).support} ⊆
            {n : ℕ | (r_t.1 n).1 = v} ∪ {n : ℕ | (r_t.1 (n + 1)).1 = v} := by
          intro n hn
          rcases hseg_bag n v hn hvO with h1 | h2
          · exact .inl h1.symm
          · exact .inr h2.symm
        have h1 : {n : ℕ | (r_t.1 n).1 = v}.Finite :=
          (Set.finite_singleton v).preimage (Subtype.val_injective.comp r_t.injective).injOn
        have h2 : {n : ℕ | (r_t.1 (n + 1)).1 = v}.Finite :=
          (Set.finite_singleton v).preimage
            ((Subtype.val_injective.comp r_t.injective).comp Nat.succ_injective).injOn
        exact (h1.union h2).subset hsub
      · by_cases hex : ∃ n, v ∈ (seg n).support
        · obtain ⟨n₀, hn₀⟩ := hex
          obtain ⟨P₀, e₀, he₀, hd₀, _, hvside⟩ := hseg_out n₀ v hn₀ hvO
          exact (hblk_in_side_fin he₀ hd₀).subset fun n hn ↦ ⟨v, hn, hvside⟩
        · have hemp : {n : ℕ | v ∈ (seg n).support} = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ hex ⟨n, hn⟩
          rw [hemp]; exact Set.finite_empty
    have hcov_m : {m : ℕ | w m = v} ⊆
        ⋃ n ∈ {n : ℕ | v ∈ (seg n).support}, Set.Iio (cum (n + 1)) := by
      intro m hm
      exact Set.mem_biUnion (hm ▸ hw_supp m) (hblk_range m).2
    exact (hblk_fin.biUnion fun n _ ↦ Set.finite_lt_nat (cum (n + 1))).subset hcov_m
  obtain ⟨r, hr⟩ := exists_ray_of_walk_eventually_notMem hw_adj hw_fin
  refine ⟨r, ?_, ?_⟩
  · change r.endComponent hS = C
    rw [r.endComponent_eq_iff hS]
    refine ⟨0, fun n _ ↦ ?_⟩
    obtain ⟨m, _, hreq⟩ := hr n
    exact hreq ▸ hw_in_C m
  · by_contra hnot
    push Not at hnot
    obtain ⟨T, hT⟩ := hnot
    obtain ⟨mT, _, hTm⟩ := hr T
    have hTnotO : r.1 T ∉ treeBag 𝒩 O := hT T le_rfl
    obtain ⟨PT, eT, heT, hdT, _, hTside⟩ := hseg_out (blk mT) (r.1 T) (hTm ▸ hw_supp mT) hTnotO
    have hTD := isTreeDecomposition_treeGraph hconn h𝒩
    have hinterT : treeBag 𝒩 O ∩ treeBag 𝒩 PT = eT.1 ∩ eT.2 := by
      rw [← hTD.edgeSep_inter_eq ⟨eT, heT, hdT⟩,
        edgeSep_treeGraph_eq_swap hconn h𝒩 heT hdT, Prod.fst_swap, Prod.snd_swap, Set.inter_comm]
    have htrap : ∀ d : ℕ, r.1 (T + d) ∈ eT.1 \ eT.2 := by
      intro d
      induction d with
      | zero => simpa using hTside
      | succ d ih =>
        have hadj : G.Adj (r.1 (T + d)) (r.1 (T + d + 1)) := r.adj (T + d)
        have hnotO : r.1 (T + d + 1) ∉ treeBag 𝒩 O := hT (T + d + 1) (by omega)
        have hsepT := (h𝒩.tight eT heT).1
        have hmem1 : r.1 (T + d + 1) ∈ eT.1 := by
          by_contra h1
          exact hsepT.2 ih ⟨(hsepT.hMem_lr _).resolve_left h1, h1⟩ hadj
        have hnot2 : r.1 (T + d + 1) ∉ eT.2 := fun h2 ↦
          hnotO ((hinterT.symm ▸ ⟨hmem1, h2⟩ : r.1 (T + d + 1) ∈ treeBag 𝒩 O ∩ treeBag 𝒩 PT).1)
        exact ⟨hmem1, hnot2⟩
    let B_set := {n : ℕ | ∃ z ∈ (seg n).support, z ∈ eT.1 \ eT.2}
    have hB_fin : B_set.Finite := hblk_in_side_fin heT hdT
    let U_fin : Set V := ⋃ n ∈ B_set, {z : V | z ∈ (seg n).support}
    have hU_fin : U_fin.Finite := hB_fin.biUnion fun n _ ↦ (seg n).support.finite_toSet
    have hrange_sub : Set.range (fun d : ℕ ↦ r.1 (T + d)) ⊆ U_fin := by
      rintro _ ⟨d, rfl⟩
      obtain ⟨m, _, hm⟩ := hr (T + d)
      have hm' : r.1 (T + d) ∈ (seg (blk m)).support := hm ▸ hw_supp m
      exact Set.mem_biUnion ⟨r.1 (T + d), hm', htrap d⟩ hm'
    have hrange_inf : (Set.range (fun d : ℕ ↦ r.1 (T + d))).Infinite :=
      Set.infinite_range_of_injective (r.injective.comp (add_right_injective T))
    exact hrange_inf (hU_fin.subset hrange_sub)

/-- **Property `(*_k)`**: if `𝒩` is a nested tight system of order `≤ k` distinguishing all pairs
of ends of minimum separating order `≤ k`, then for every bag `treeBag 𝒩 O` and every separator `S`
of size `≤ k`, at most one component of `G - S` meets `treeBag 𝒩 O` infinitely. -/
theorem componentCompl_eq_of_infinite_inter_treeBag [G.LocallyFinite] (hconn : G.Connected)
    {k : ℕ} {𝒩 : Set (Set V × Set V)} (h𝒩 : G.IsNestedTightFamily k 𝒩)
    (hdist : ∀ ω₁ ω₂ : G.GraphEnd, ω₁ ≠ ω₂ → G.minEndSepOrder ω₁ ω₂ ≤ k →
      ∃ e ∈ 𝒩, G.SeparatesEnds e ω₁ ω₂)
    (O : TreeNode 𝒩) (S : Set V) (hS : S.Finite) (hScard : S.ncard ≤ k)
    (C₁ C₂ : G.ComponentCompl S)
    (h1 : ((C₁ : Set V) ∩ treeBag 𝒩 O).Infinite)
    (h2 : ((C₂ : Set V) ∩ treeBag 𝒩 O).Infinite) : C₁ = C₂ := by
  by_contra hneC
  obtain ⟨r₁, hr₁C, hr₁O⟩ := exists_ray_in_component_meeting_bag_infinitely hconn h𝒩 O hS C₁ h1
  obtain ⟨r₂, hr₂C, hr₂O⟩ := exists_ray_in_component_meeting_bag_infinitely hconn h𝒩 O hS C₂ h2
  have hneEnd : r₁.toEnd ≠ r₂.toEnd := fun heq ↦ hneC (hr₁C.symm.trans ((congrArg
    (fun ω : G.GraphEnd ↦ ω.endComponent hS) heq).trans hr₂C))
  have hord : G.minEndSepOrder r₁.toEnd r₂.toEnd ≤ k :=
    (minEndSepOrder_le_of_endComponent_ne hS (by rw [hr₁C, hr₂C]; exact hneC)).trans hScard
  obtain ⟨e, he𝒩, hesep⟩ := hdist r₁.toEnd r₂.toEnd hneEnd hord
  have hex_in_O : ∃ e' ∈ O.1, G.SeparatesEnds e' r₁.toEnd r₂.toEnd := by
    by_cases heO : e ∈ O.1
    · exact ⟨e, heO, hesep⟩
    · exact ⟨e.swap, O.swap_mem_of_notMem he𝒩 heO, hesep.swap⟩
  obtain ⟨e', he'O, he'sep, hfe', hSide⟩ := hex_in_O
  have hbag_sub : treeBag 𝒩 O ⊆ e'.2 := fun v hv ↦ mem_treeBag_iff.mp hv e' he'O
  rcases hSide with ⟨hL, _⟩ | ⟨_, hL⟩
  · obtain ⟨N, hN⟩ := (endOnLeft_toEnd_iff he'sep hfe').mp hL
    obtain ⟨n, hn, hnO⟩ := hr₁O N
    exact (hN n hn).2 (hbag_sub hnO)
  · obtain ⟨N, hN⟩ := (endOnLeft_toEnd_iff he'sep hfe').mp hL
    obtain ⟨n, hn, hnO⟩ := hr₂O N
    exact (hN n hn).2 (hbag_sub hnO)

end BagPropertyStar

/-! ### 3. Finite-Level König Orbit Chain and Hamann's TFAE Theorem -/

section HamannTFAE

variable {V : Type u} {G : SimpleGraph V}

private def treeNodeOrbitSetoid {𝒩 : Set (Set V × Set V)} (hinv : G.IsAutInvariant 𝒩) :
    Setoid (TreeNode 𝒩) where
  r O₁ O₂ := ∃ g : G ≃g G, O₁.smul hinv g = O₂
  iseqv :=
    ⟨fun O ↦ ⟨1, TreeNode.smul_one hinv O⟩,
     fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by rw [← hg, ← TreeNode.smul_mul, inv_mul_cancel, TreeNode.smul_one]⟩,
     fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ↦ ⟨g₂ * g₁, by rw [TreeNode.smul_mul, h₁, h₂]⟩⟩

private lemma exists_frequently_eq_of_finite_range {α : Type*} {S : Set α} (hS : S.Finite)
    {f : ℕ → α} (hf : ∀ n, f n ∈ S) :
    ∃ x ∈ S, ∀ N : ℕ, ∃ n ≥ N, f n = x := by
  classical
  by_contra hno
  push Not at hno
  choose B hB using hno
  let M : ℕ := hS.toFinset.sup fun x ↦ if hx : x ∈ S then B x hx else 0
  have hmem : f M ∈ S := hf M
  have hle : B (f M) hmem ≤ M := by
    have h1 := Finset.le_sup (f := fun x ↦ if hx : x ∈ S then B x hx else 0)
      (hS.mem_toFinset.mpr hmem)
    simpa [hmem] using h1
  exact hB (f M) hmem M hle rfl

/-- Core direction `(2) → (4)` of Hamann–Lehner–Miraftab–Rühmann: if every end of a connected
locally finite quasi-transitive graph `G` is thin, then `G` admits a canonical tight distinct
bounded-width tree decomposition. -/
theorem hasCanonicalBoundedTreeDecomposition_of_forall_isThin [G.LocallyFinite]
    (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (hthin : ∀ ω : G.GraphEnd, ω.IsThin) :
    G.HasCanonicalBoundedTreeDecomposition := by
  classical
  obtain ⟨𝒩, hcan, hmono, hdist⟩ := exists_canonicalEndSystem_chain (G := G) hconn hqt
  by_cases hfin_lvl : ∃ k : ℕ, ∀ O : TreeNode (𝒩 k), (treeBag (𝒩 k) O).Finite
  · obtain ⟨k, hk⟩ := hfin_lvl
    exact hasCanonicalBoundedTreeDecomposition_of_forall_finite_bag hconn hqt
      (hcan k).sys (hcan k).inv hk
  · exfalso
    push Not at hfin_lvl
    have hsub_le : ∀ {a b : ℕ}, a ≤ b → 𝒩 a ⊆ 𝒩 b := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact Set.Subset.rfl
      | succ d ih => exact (ih (Nat.le_add_right a d)).trans (hmono (a + d))
    let restrictLe {a b : ℕ} (hab : a ≤ b) : TreeNode (𝒩 b) → TreeNode (𝒩 a) :=
      TreeNode.restrict (hsub_le hab) (hcan a).sys.symm
    have hrestrict_trans : ∀ {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (O : TreeNode (𝒩 c)),
        restrictLe hab (restrictLe hbc O) = restrictLe (hab.trans hbc) O := by
      intro a b c hab hbc O
      apply TreeNode.ext
      change (O.1 ∩ 𝒩 b) ∩ 𝒩 a = O.1 ∩ 𝒩 a
      rw [Set.inter_assoc, Set.inter_eq_right.mpr (hsub_le hab)]
    have hrestrict_smul : ∀ {a b : ℕ} (hab : a ≤ b) (g : G ≃g G) (O : TreeNode (𝒩 b)),
        restrictLe hab (O.smul (hcan b).inv g) = (restrictLe hab O).smul (hcan a).inv g :=
      fun {a b} hab g O ↦ TreeNode.restrict_smul (hsub_le hab) (hcan a).sys.symm
        (hcan a).inv (hcan b).inv g O
    let Orb (k : ℕ) : Type u := Quotient (treeNodeOrbitSetoid (hcan k).inv)
    let InfOrb (k : ℕ) : Set (Orb k) :=
      {o | ∃ O : TreeNode (𝒩 k), Quotient.mk (treeNodeOrbitSetoid (hcan k).inv) O = o ∧
        (treeBag (𝒩 k) O).Infinite}
    have hInfOrb_all : ∀ {k : ℕ} {O : TreeNode (𝒩 k)},
        Quotient.mk (treeNodeOrbitSetoid (hcan k).inv) O ∈ InfOrb k →
        (treeBag (𝒩 k) O).Infinite := by
      intro k O ⟨O', hEq, hinf⟩
      obtain ⟨g, rfl⟩ := Quotient.exact hEq
      rw [treeBag_smul]
      exact hinf.image g.injective.injOn
    have hInfOrb_ne (k : ℕ) : (InfOrb k).Nonempty := by
      obtain ⟨O, hOinf⟩ := hfin_lvl k
      exact ⟨Quotient.mk _ O, O, rfl, hOinf⟩
    -- Every `InfOrb k` is finite by quasi-transitivity and finite bag fibers.
    have : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
    let repV : MulAction.orbitRel.Quotient (G ≃g G) V → V := fun o ↦ o.exists_rep.choose
    have hrepV (o : MulAction.orbitRel.Quotient (G ≃g G) V) :
        Quotient.mk (MulAction.orbitRel (G ≃g G) V) (repV o) = o := o.exists_rep.choose_spec
    let F₀ : Set V := Set.range repV
    have hF₀fin : F₀.Finite := Set.finite_range repV
    have hInfOrb_fin (k : ℕ) : (InfOrb k).Finite := by
      let ℬ : Set (TreeNode (𝒩 k)) := ⋃ v ∈ F₀, {O : TreeNode (𝒩 k) | v ∈ treeBag (𝒩 k) O}
      have hℬfin : ℬ.Finite := hF₀fin.biUnion fun v _ ↦
        finite_bagFiber_treeGraph hconn (hcan k).sys v
      refine (hℬfin.image (Quotient.mk (treeNodeOrbitSetoid (hcan k).inv))).subset ?_
      rintro o ⟨O, rfl, hOinf⟩
      obtain ⟨v, hv⟩ := hOinf.nonempty
      let ov := Quotient.mk (MulAction.orbitRel (G ≃g G) V) v
      obtain ⟨g, hg⟩ := Quotient.exact (hrepV ov)
      refine ⟨O.smul (hcan k).inv g, ?_, ?_⟩
      · refine Set.mem_biUnion ⟨ov, rfl⟩ ?_
        change repV ov ∈ treeBag (𝒩 k) (O.smul (hcan k).inv g)
        rw [treeBag_smul]; exact ⟨v, hv, hg⟩
      · exact Quotient.sound ⟨g⁻¹, by
          rw [← TreeNode.smul_mul, inv_mul_cancel, TreeNode.smul_one]⟩
    -- Restriction maps on orbit quotients.
    let proj {a b : ℕ} (hab : a ≤ b) : Orb b → Orb a :=
      Quotient.lift (fun O ↦ Quotient.mk (treeNodeOrbitSetoid (hcan a).inv) (restrictLe hab O))
        fun O₁ O₂ ⟨g, hg⟩ ↦ Quotient.sound ⟨g, by rw [← hrestrict_smul hab, hg]⟩
    have hproj_trans : ∀ {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (o : Orb c),
        proj hab (proj hbc o) = proj (hab.trans hbc) o := by
      intro a b c hab hbc o
      induction o using Quotient.ind with
      | _ O => exact congrArg (Quotient.mk _) (hrestrict_trans hab hbc O)
    have hproj_inf : ∀ {a b : ℕ} (hab : a ≤ b) {o : Orb b},
        o ∈ InfOrb b → proj hab o ∈ InfOrb a := by
      rintro a b hab _ ⟨O, rfl, hOinf⟩
      exact ⟨restrictLe hab O, rfl, hOinf.mono (treeBag_subset_restrict _ _ O)⟩
    let HasAllLifts (k : ℕ) (o : Orb k) : Prop :=
      o ∈ InfOrb k ∧ ∀ n (h : k ≤ n), ∃ o' ∈ InfOrb n, proj h o' = o
    have hbase : ∃ o₀ : Orb 0, HasAllLifts 0 o₀ := by
      let f : ℕ → Orb 0 := fun n ↦ proj (Nat.zero_le n) (hInfOrb_ne n).choose
      have hf : ∀ n, f n ∈ InfOrb 0 := fun n ↦ hproj_inf (Nat.zero_le n) (hInfOrb_ne n).choose_spec
      obtain ⟨o₀, ho₀, hfreq⟩ := exists_frequently_eq_of_finite_range (hInfOrb_fin 0) hf
      refine ⟨o₀, ho₀, fun m _ ↦ ?_⟩
      obtain ⟨n, hmn, hfn⟩ := hfreq m
      refine ⟨proj hmn (hInfOrb_ne n).choose, hproj_inf hmn (hInfOrb_ne n).choose_spec, ?_⟩
      rw [hproj_trans (Nat.zero_le m) hmn]; exact hfn
    have hstep_lift : ∀ k (o : Orb k), HasAllLifts k o →
        ∃ o₁ : Orb (k + 1), proj (Nat.le_succ k) o₁ = o ∧ HasAllLifts (k + 1) o₁ := by
      intro k o ⟨_, hlifts⟩
      let pick (d : ℕ) : Orb (k + 1 + d) := (hlifts (k + 1 + d) (by omega)).choose
      have hpick_mem (d : ℕ) : pick d ∈ InfOrb (k + 1 + d) :=
        (hlifts (k + 1 + d) (by omega)).choose_spec.1
      have hpick_proj (d : ℕ) : proj (by omega : k ≤ k + 1 + d) (pick d) = o :=
        (hlifts (k + 1 + d) (by omega)).choose_spec.2
      let f : ℕ → Orb (k + 1) := fun d ↦ proj (Nat.le_add_right (k + 1) d) (pick d)
      have hf : ∀ d, f d ∈ InfOrb (k + 1) := fun d ↦
        hproj_inf (Nat.le_add_right (k + 1) d) (hpick_mem d)
      obtain ⟨o₁, ho₁, hfreq⟩ := exists_frequently_eq_of_finite_range (hInfOrb_fin (k + 1)) hf
      have hproj_o₁ : proj (Nat.le_succ k) o₁ = o := by
        obtain ⟨d, _, hd⟩ := hfreq 0
        rw [← hd]
        exact (hproj_trans (Nat.le_succ k) (Nat.le_add_right (k + 1) d) (pick d)).trans
          (hpick_proj d)
      refine ⟨o₁, hproj_o₁, ho₁, fun n hn ↦ ?_⟩
      obtain ⟨d, hdge, hd⟩ := hfreq (n - (k + 1))
      have hnle : n ≤ k + 1 + d := by omega
      refine ⟨proj hnle (pick d), hproj_inf hnle (hpick_mem d), ?_⟩
      rw [hproj_trans hn hnle]; exact hd
    let oChain : ∀ k : ℕ, {o : Orb k // HasAllLifts k o} :=
      Nat.rec ⟨hbase.choose, hbase.choose_spec⟩ fun k prev ↦
        ⟨(hstep_lift k prev.1 prev.2).choose, (hstep_lift k prev.1 prev.2).choose_spec.2⟩
    have ho_proj (k : ℕ) : proj (Nat.le_succ k) (oChain (k + 1)).1 = (oChain k).1 :=
      (hstep_lift k (oChain k).1 (oChain k).2).choose_spec.1
    -- Lift the compatible orbit chain to actual tree nodes `t k` with `restrictLe (t (k+1)) = t k`.
    have hlift_node : ∀ (k : ℕ) (tk : TreeNode (𝒩 k)),
        Quotient.mk (treeNodeOrbitSetoid (hcan k).inv) tk = (oChain k).1 →
        ∃ tk1 : TreeNode (𝒩 (k + 1)),
          Quotient.mk (treeNodeOrbitSetoid (hcan (k + 1)).inv) tk1 = (oChain (k + 1)).1 ∧
          restrictLe (Nat.le_succ k) tk1 = tk := by
      intro k tk htk
      obtain ⟨s, hs⟩ := Quotient.exists_rep (oChain (k + 1)).1
      have hrest : Quotient.mk (treeNodeOrbitSetoid (hcan k).inv)
          (restrictLe (Nat.le_succ k) s) =
          Quotient.mk (treeNodeOrbitSetoid (hcan k).inv) tk := by
        change proj (Nat.le_succ k) (Quotient.mk _ s) = _
        rw [hs, ho_proj k, htk]
      obtain ⟨g, hg⟩ := Quotient.exact hrest
      refine ⟨s.smul (hcan (k + 1)).inv g, ?_, ?_⟩
      · rw [← hs]
        exact Quotient.sound ⟨g⁻¹, by
          rw [← TreeNode.smul_mul, inv_mul_cancel, TreeNode.smul_one]⟩
      · rw [hrestrict_smul (Nat.le_succ k), hg]
    let tSeq : ∀ k : ℕ, {tk : TreeNode (𝒩 k) //
        Quotient.mk (treeNodeOrbitSetoid (hcan k).inv) tk = (oChain k).1} :=
      Nat.rec ⟨(oChain 0).1.exists_rep.choose, (oChain 0).1.exists_rep.choose_spec⟩ fun k prev ↦
        ⟨(hlift_node k prev.1 prev.2).choose, (hlift_node k prev.1 prev.2).choose_spec.1⟩
    let t (k : ℕ) : TreeNode (𝒩 k) := (tSeq k).1
    have ht_rest (k : ℕ) : restrictLe (Nat.le_succ k) (t (k + 1)) = t k :=
      (hlift_node k (tSeq k).1 (tSeq k).2).choose_spec.2
    have ht_inf (k : ℕ) : (treeBag (𝒩 k) (t k)).Infinite :=
      hInfOrb_all ((tSeq k).2.symm ▸ (oChain k).2.1)
    have ht_sub : ∀ {a b : ℕ}, a ≤ b → treeBag (𝒩 b) (t b) ⊆ treeBag (𝒩 a) (t a) := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact Set.Subset.rfl
      | succ d ih =>
        have hstep_sub : treeBag (𝒩 (a + d + 1)) (t (a + d + 1)) ⊆
            treeBag (𝒩 (a + d)) (t (a + d)) := by
          rw [← ht_rest (a + d)]
          exact treeBag_subset_restrict _ _ (t (a + d + 1))
        exact hstep_sub.trans (ih (Nat.le_add_right a d))
    -- Construct the thick end `ω_∞` lying in the unique component infinitely meeting `t k`.
    have hex_comp : ∀ ⦃K : Set V⦄ (hK : K.Finite) (m : ℕ),
        ∃ C : G.ComponentCompl K, ((C : Set V) ∩ treeBag (𝒩 m) (t m)).Infinite := by
      intro K hK m
      have _ : Finite (G.ComponentCompl K) := hFinite_compCompl hconn.preconnected hK
      have hdiff_inf : (treeBag (𝒩 m) (t m) \ K).Infinite := (ht_inf m).sdiff hK
      have hcov : treeBag (𝒩 m) (t m) \ K ⊆
          ⋃ C : G.ComponentCompl K, (C : Set V) ∩ treeBag (𝒩 m) (t m) := fun v ⟨hvbag, hvK⟩ ↦
        Set.mem_iUnion.mpr ⟨G.componentComplMk hvK, G.componentComplMk_mem hvK, hvbag⟩
      by_contra hall
      push Not at hall
      exact hdiff_inf ((Set.finite_iUnion hall).subset hcov)
    let f : ∀ ⦃K : Set V⦄, K.Finite → G.ComponentCompl K := fun K hK ↦
      (hex_comp hK K.ncard).choose
    have hf_inf_base : ∀ ⦃K : Set V⦄ (hK : K.Finite),
        ((f hK : Set V) ∩ treeBag (𝒩 K.ncard) (t K.ncard)).Infinite := fun K hK ↦
      (hex_comp hK K.ncard).choose_spec
    have huniq : ∀ ⦃K : Set V⦄ (hK : K.Finite) {m : ℕ} (_hm : K.ncard ≤ m)
        (C : G.ComponentCompl K),
        ((C : Set V) ∩ treeBag (𝒩 m) (t m)).Infinite → C = f hK := by
      intro K hK m hm C hCinf
      have hCinf0 : ((C : Set V) ∩ treeBag (𝒩 K.ncard) (t K.ncard)).Infinite :=
        hCinf.mono (Set.inter_subset_inter_right _ (ht_sub hm))
      exact componentCompl_eq_of_infinite_inter_treeBag hconn (hcan K.ncard).sys (hdist K.ncard)
        (t K.ncard) K hK le_rfl C (f hK) hCinf0 (hf_inf_base hK)
    have hf_inf : ∀ ⦃K : Set V⦄ (hK : K.Finite) {m : ℕ}, K.ncard ≤ m →
        ((f hK : Set V) ∩ treeBag (𝒩 m) (t m)).Infinite := by
      intro K hK m hm
      obtain ⟨C, hCinf⟩ := hex_comp hK m
      rwa [← huniq hK hm C hCinf]
    have hcompat : ∀ ⦃K₁ K₂ : Set V⦄ (h₁ : K₁.Finite) (h₂ : K₂.Finite),
        K₁ ⊆ K₂ → (f h₂ : Set V) ⊆ (f h₁ : Set V) := by
      intro K₁ K₂ h₁ h₂ hsub
      let m := max K₁.ncard K₂.ncard
      have h2m : ((f h₂ : Set V) ∩ treeBag (𝒩 m) (t m)).Infinite :=
        hf_inf h₂ (le_max_right _ _)
      obtain ⟨v, hv2, _⟩ := h2m.nonempty
      have hv1 : v ∉ K₁ := fun h ↦ (f h₂).notMem_of_mem hv2 (hsub h)
      let C₁ : G.ComponentCompl K₁ := G.componentComplMk hv1
      have hsub_C : (f h₂ : Set V) ⊆ (C₁ : Set V) := by
        intro w hw
        obtain ⟨p⟩ := ConnectedComponent.exact (hw.2.trans hv2.2.symm)
        let ι : G.induce K₂ᶜ →g G.induce K₁ᶜ :=
          { toFun := fun u ↦ ⟨u.1, fun h ↦ u.2 (hsub h)⟩, map_rel' := id }
        exact ⟨fun h ↦ hw.1 (hsub h), ConnectedComponent.sound ⟨p.map ι⟩⟩
      have hC₁_inf : ((C₁ : Set V) ∩ treeBag (𝒩 m) (t m)).Infinite :=
        h2m.mono (Set.inter_subset_inter_left _ hsub_C)
      rw [← huniq h₁ (le_max_left _ _) C₁ hC₁_inf]
      exact hsub_C
    obtain ⟨ωInf, hωInf⟩ := exists_graphEnd_of_compatible hconn f hcompat
    have hge : ∀ k : ℕ, ((k + 1 : ℕ) : ℕ∞) ≤ ωInf.endSize := fun k ↦
      endSize_ge_succ_of_infinite_bag hconn hqt (hcan k).sys (hcan k).inv
        (fun O S hS hScard C₁ C₂ h1 h2 ↦
          componentCompl_eq_of_infinite_inter_treeBag hconn (hcan k).sys (hdist k)
            O S hS hScard C₁ C₂ h1 h2)
        (t k) (ht_inf k) ωInf (fun S hS hScard ↦ by rw [hωInf hS]; exact hf_inf hS hScard)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (hthin ωInf)
    have hcontra : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := hn ▸ hge n
    have hcontra' : n + 1 ≤ n := by exact_mod_cast hcontra
    omega

/-- Complete proof under standard Lean axioms of the Hamann–Lehner–Miraftab–Rühmann treewidth–thin
ends equivalence
for connected locally finite quasi-transitive simple graphs. -/
theorem hamann_quasiTransitive_treewidth_ends_tfae_proof {V : Type u} (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) (hqt : G.IsQuasiTransitive) :
    [G.HasFiniteTreewidth,
     ∀ ω : G.GraphEnd, ω.IsThin,
     ∃ k : ℕ, 1 ≤ k ∧ ∀ ω : G.GraphEnd, ω.endSize ≤ k,
     G.HasCanonicalBoundedTreeDecomposition].TFAE := by
  have h13 : G.HasFiniteTreewidth → ∃ k : ℕ, 1 ≤ k ∧ ∀ ω : G.GraphEnd, ω.endSize ≤ k :=
    HasFiniteTreewidth.exists_endSize_le
  have h32 : (∃ k : ℕ, 1 ≤ k ∧ ∀ ω : G.GraphEnd, ω.endSize ≤ k) →
      ∀ ω : G.GraphEnd, ω.IsThin := fun ⟨k, _, hk⟩ ω ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top k) (hk ω)
  have h24 : (∀ ω : G.GraphEnd, ω.IsThin) → G.HasCanonicalBoundedTreeDecomposition :=
    hasCanonicalBoundedTreeDecomposition_of_forall_isThin hconn hqt
  have h41 : G.HasCanonicalBoundedTreeDecomposition → G.HasFiniteTreewidth :=
    HasCanonicalBoundedTreeDecomposition.hasFiniteTreewidth
  refine List.tfae_of_forall (b := G.HasFiniteTreewidth) fun _ hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h ↦ h41 (h24 h), fun h ↦ h32 (h13 h)⟩
  · exact ⟨fun h ↦ h41 (h24 (h32 h)), h13⟩
  · exact ⟨h41, fun h ↦ h24 (h32 (h13 h))⟩

end HamannTFAE

end SimpleGraph
