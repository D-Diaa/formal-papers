module

public import PaperLib.Order.Chain.LexicographicLabeling
public import PaperLib.AlgebraicTopology.SimplicialComplex.NonpureRestriction

import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Card

/-!
# Björner–Wachs Non-Pure Lexicographic Shellability

This module establishes the Björner–Wachs non-pure lexicographic shellability theorem for finite
bounded posets equipped with CL-labelings or EL-labelings: any total ordering of the maximal chains
compatible with strict lexicographic order on label sequences is a non-pure shelling order of the
order complex `orderComplex P` whose restriction sets equal the chain descent sets, and removing
the bottom and top elements induces a non-pure shelling order of `orderComplex (ProperPart P)`
whose homology facets are precisely the maximal chains with descending label sequences.

## Main declarations

- `Order.eq_of_isSaturatedChain_of_subset`: two saturated chains between the same endpoints with one
  subset of the other are equal.
- `Order.IsCLLabeling.isNonpureShellingOrder_of_lex`,
  `Order.IsELLabeling.isNonpureShellingOrder_of_lex`: Björner–Wachs non-pure lexicographic shelling
  theorems for CL- and EL-labelings on `orderComplex P`.
- `Order.IsNonpureShellingOrder.properPart`,
  `Order.IsNonpureShellingOrder.isHomologyFacet_properPartFinset_iff`: deleting `⊥` and `⊤`
  transfers a non-pure shelling order of `orderComplex P` to `orderComplex (ProperPart P)` while
  preserving restriction sets on `ProperPart P` and characterizing homology facets via descending
  label sequences.
- `Order.IsCLLabeling.isNonpureShellingOrder_properPart_of_lex`,
  `Order.IsELLabeling.isNonpureShellingOrder_properPart_of_lex`: induced non-pure shelling orders
  and homology-facet characterizations on `orderComplex (ProperPart P)`.
- `Order.exists_topological_sort`: any irreflexive transitive relation on a finite type admits a
  bijective topological sort.
- `Order.ChainEdgeLabeling.exists_lex_bijection`,
  `Order.IsCLLabeling.orderComplex_isNonpureShellable`,
  `Order.IsELLabeling.orderComplex_isNonpureShellable`,
  `Order.IsCLLabeling.properPart_orderComplex_isNonpureShellable`,
  `Order.IsELLabeling.properPart_orderComplex_isNonpureShellable`: existence of lexicographic
  bijections and non-pure shellability of `orderComplex P` and `orderComplex (ProperPart P)`.
-/

public section

namespace Order

/-! ### Björner–Wachs Non-Pure Lexicographic Shellability -/

section NonpureShellability

variable {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]

omit [BoundedOrder P] [PartialOrder Λ] in
/-- Two saturated covering chains between the same endpoints with every vertex of the first
belonging to the second are equal. -/
theorem eq_of_isSaturatedChain_of_subset {a b : P} {c₁ c₂ : List P}
    (hc₁ : IsSaturatedChain a b c₁) (hc₂ : IsSaturatedChain a b c₂)
    (hsub : ∀ x ∈ c₁, x ∈ c₂) : c₁ = c₂ := by
  induction c₁ generalizing a c₂ with
  | nil => exact (hc₁.ne_nil rfl).elim
  | cons u us ih =>
    obtain rfl : u = a := Option.some.inj hc₁.2.1
    cases us with
    | nil =>
      obtain rfl : u = b := isSaturatedChain_singleton.mp hc₁
      exact (isSaturatedChain_self_iff.mp hc₂).symm
    | cons v vs =>
      obtain ⟨huv, hvb⟩ := isSaturatedChain_cons_cons.mp hc₁
      cases c₂ with
      | nil => exact (hc₂.ne_nil rfl).elim
      | cons u' us' =>
        have hu' : u' = u := Option.some.inj hc₂.2.1
        cases hu'
        cases us' with
        | nil =>
          obtain rfl : u = b := isSaturatedChain_singleton.mp hc₂
          exact False.elim (huv.lt.not_ge hvb.le)
        | cons w ws =>
          obtain ⟨huw, hwb⟩ := isSaturatedChain_cons_cons.mp hc₂
          have hvw_eq : v = w := by
            rcases List.mem_cons.mp (hsub v (by simp)) with hv0 | hv'
            · exact False.elim (huv.ne hv0.symm)
            · rcases List.mem_cons.mp hv' with rfl | hv''
              · rfl
              · exact False.elim (huv.2 huw.lt ((List.pairwise_cons.mp
                  (List.isChain_iff_pairwise.mp hwb.strictMono)).1 v hv''))
          subst hvw_eq
          refine congrArg (u :: ·) (ih hvb hwb fun z hz ↦ ?_)
          rcases List.mem_cons.mp (hsub z (List.mem_cons_of_mem u hz)) with rfl | hz'
          · exact False.elim (huv.lt.not_ge (hvb.mem_Icc z hz).1)
          · exact hz'

omit [BoundedOrder P] [PartialOrder Λ] in
private lemma exists_isSaturatedChain_of_le_of_finite [Finite P] {a b : P} (hab : a ≤ b) :
    ∃ c : List P, IsSaturatedChain a b c := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  exact exists_isSaturatedChain_of_le_of_locallyFinite hab

omit [PartialOrder P] [BoundedOrder P] [PartialOrder Λ] in
private lemma mem_saturatedChainConcat_left {c₁ c₂ : List P} {z : P} (hz : z ∈ c₁) :
    z ∈ saturatedChainConcat c₁ c₂ := by
  rw [saturatedChainConcat_def]
  exact List.mem_append_left c₂.tail hz

omit [BoundedOrder P] [PartialOrder Λ] in
private lemma mem_saturatedChainConcat_right {a b d : P} {c₁ c₂ : List P}
    (h₁ : IsSaturatedChain a b c₁) (h₂ : IsSaturatedChain b d c₂) {z : P} (hz : z ∈ c₂) :
    z ∈ saturatedChainConcat c₁ c₂ := by
  cases c₂ with
  | nil => exact (h₂.ne_nil rfl).elim
  | cons w ws =>
    obtain rfl : w = b := Option.some.inj h₂.2.1
    rw [saturatedChainConcat_cons_right]
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact List.mem_append_left ws (List.mem_of_getLast? h₁.2.2)
    · exact List.mem_append_right c₁ hz'

omit [PartialOrder Λ] in
private lemma exists_saturatedChain_top_containing_of_finite [Finite P] :
    ∀ (n : ℕ) (a : P) (σ : Finset P), σ.card = n →
      (∀ x ∈ σ, a ≤ x) → (∀ p ∈ σ, ∀ q ∈ σ, p ≤ q ∨ q ≤ p) →
      ∃ c : List P, IsSaturatedChain a (⊤ : P) c ∧ ∀ x ∈ σ, x ∈ c
  | 0, a, σ, hn, _, _ => by
    obtain rfl : σ = ∅ := Finset.card_eq_zero.mp hn
    obtain ⟨c, hc⟩ := exists_isSaturatedChain_of_le_of_finite (le_top : a ≤ ⊤)
    exact ⟨c, hc, fun _ h ↦ by simp at h⟩
  | k + 1, a, σ, hn, ha, hcomp => by
    classical
    obtain ⟨u, hu, hmin⟩ := σ.finite_toSet.exists_minimal (Finset.card_pos.mp (by omega))
    obtain ⟨c₁, hc₁⟩ := exists_isSaturatedChain_of_le_of_finite (ha u hu)
    have hcard' : (σ.erase u).card = k := by rw [Finset.card_erase_of_mem hu, hn]; omega
    have hu_le : ∀ y ∈ σ.erase u, u ≤ y := fun y hy ↦ by
      obtain ⟨hyu, hyσ⟩ := Finset.mem_erase.mp hy
      exact (hcomp u hu y hyσ).resolve_right fun hyu' ↦
        hyu (le_antisymm hyu' (hmin hyσ hyu'))
    have hcomp' : ∀ p ∈ σ.erase u, ∀ q ∈ σ.erase u, p ≤ q ∨ q ≤ p := fun p hp q hq ↦
      hcomp p (Finset.erase_subset u σ hp) q (Finset.erase_subset u σ hq)
    obtain ⟨c₂, hc₂, hmem₂⟩ :=
      exists_saturatedChain_top_containing_of_finite k u (σ.erase u) hcard' hu_le hcomp'
    refine ⟨saturatedChainConcat c₁ c₂, hc₁.concat hc₂, fun x hx ↦ ?_⟩
    by_cases hxu : x = u
    · subst hxu; exact mem_saturatedChainConcat_left (List.mem_of_getLast? hc₁.2.2)
    · exact mem_saturatedChainConcat_right hc₁ hc₂ (hmem₂ x (Finset.mem_erase.mpr ⟨hxu, hx⟩))

private lemma exists_saturatedChain_top_of_chain
    {lam : ChainEdgeLabeling P Λ} (hlam : IsCLLabeling lam)
    (S : List P) (hS : S.IsChain (· < ·)) :
    ∀ (x : P) (r : List P), IsSaturatedChain (⊥ : P) x r → (∀ z ∈ S, x ≤ z) →
      ∃ c : List P, IsSaturatedChain x (⊤ : P) c ∧
        (∀ z ∈ S, z ∈ c) ∧ (∀ w ∈ lam.rootedDescentList r c, w ∈ S) := by
  induction S with
  | nil =>
    intro x r hr _
    obtain ⟨c, ⟨hc, hasc⟩, _⟩ := hlam.existsUnique_ascending (le_top : x ≤ ⊤) hr
    refine ⟨c, hc, fun _ h ↦ by simp at h, fun w hw ↦ ?_⟩
    rw [lam.rootedDescentList_eq_nil_of_isAscendingLabels hasc] at hw; simp at hw
  | cons u us ih =>
    intro x r hr hxS
    obtain ⟨c₁, ⟨hc₁, hasc₁⟩, _⟩ := hlam.existsUnique_ascending (hxS u (by simp)) hr
    have hpair := List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hS)
    obtain ⟨c₂, hc₂, hmem₂, hdesc₂⟩ :=
      ih (List.isChain_iff_pairwise.mpr hpair.2) u (saturatedChainConcat r c₁) (hr.concat hc₁)
        fun z hz ↦ (hpair.1 z hz).le
    refine ⟨saturatedChainConcat c₁ c₂, hc₁.concat hc₂, fun z hz ↦ ?_, fun w hw ↦ ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact mem_saturatedChainConcat_left (List.mem_of_getLast? hc₁.2.2)
      · exact mem_saturatedChainConcat_right hc₁ hc₂ (hmem₂ z hz')
    · rcases lam.mem_rootedDescentList_concat hr hc₁ hc₂ hw with hw₁ | rfl | hw₂
      · rw [lam.rootedDescentList_eq_nil_of_isAscendingLabels hasc₁] at hw₁; simp at hw₁
      · simp
      · exact List.mem_cons_of_mem u (hdesc₂ w hw₂)

/-- **Björner–Wachs Non-Pure Lexicographic Shellability Theorem (CL-version)**:
Let `P` be a finite bounded poset equipped with a CL-labeling `lam : ChainEdgeLabeling P Λ`.
If `M : Fin t → {m : List P // IsMaximalChain m}` is any bijection onto the maximal chains of `P`
compatible with `LexLabelLt` (`∀ i j, LexLabelLt (lam.labelSeq (M i).1) (lam.labelSeq (M j).1) →
i < j`), then `F j := (M j).1.toFinset` is a `PreAbstractSimplicialComplex.IsNonpureShellingOrder`
for `(TauCeti.AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex` whose
restriction set `PreAbstractSimplicialComplex.restrictionSet F j` equals `lam.descentSet (M j).1`.
-/
theorem IsCLLabeling.isNonpureShellingOrder_of_lex [Finite P] [DecidableEq P]
    {lam : ChainEdgeLabeling P Λ} (hlam : IsCLLabeling lam)
    {t : ℕ} (M : Fin t → {m : List P // IsMaximalChain m}) (hM : Function.Bijective M)
    (hlex : ∀ i j : Fin t, LexLabelLt (lam.labelSeq (M i).1) (lam.labelSeq (M j).1) → i < j) :
    PreAbstractSimplicialComplex.IsNonpureShellingOrder (fun j ↦ (M j).1.toFinset) ∧
      (TauCeti.AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex =
        PreAbstractSimplicialComplex.ofFacets (fun j ↦ (M j).1.toFinset) ∧
      ∀ j : Fin t,
        PreAbstractSimplicialComplex.restrictionSet (fun j ↦ (M j).1.toFinset) j =
          lam.descentSet (M j).1 := by
  let F : Fin t → Finset P := fun j ↦ (M j).1.toFinset
  let R : Fin t → Finset P := fun j ↦ lam.descentSet (M j).1
  have hne : ∀ j : Fin t, (F j).Nonempty := fun j ↦ ⟨⊥, List.mem_toFinset.mpr (M j).2.bot_mem⟩
  have hanti : ∀ i j : Fin t, F i ⊆ F j → i = j := fun i j hsub ↦
    hM.1 (Subtype.ext (eq_of_isSaturatedChain_of_subset (M i).2 (M j).2
      fun x hx ↦ List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hx))))
  have hcomplex :
      (TauCeti.AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex =
        PreAbstractSimplicialComplex.ofFacets F := by
    refine SetLike.ext fun σ ↦ ?_
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff',
      PreAbstractSimplicialComplex.mem_ofFacets_iff]
    refine and_congr_right fun _ ↦ ⟨fun hcomp ↦ ?_, fun ⟨j, hσj⟩ p hp q hq ↦
      TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex
        (M j).2.mem_orderComplex (hσj hp) (hσj hq)⟩
    obtain ⟨m, hm, hsub⟩ :=
      exists_saturatedChain_top_containing_of_finite σ.card (⊥ : P) σ rfl (fun _ _ ↦ bot_le) hcomp
    obtain ⟨j, hj⟩ := hM.2 ⟨m, hm⟩
    exact ⟨j, fun x hx ↦ List.mem_toFinset.mpr (hj ▸ hsub x hx)⟩
  have hmono : ∀ i j : Fin t, R i ⊆ F j → i ≤ j := by
    intro i j hsub
    by_contra hnot
    have hji : j < i := lt_of_not_ge hnot
    have hne_ij : (M i).1 ≠ (M j).1 := fun heq ↦ hji.ne' (hM.1 (Subtype.ext heq))
    have hsub_list : ∀ w ∈ lam.rootedDescentList [⊥] (M i).1, w ∈ (M j).1 := fun w hw ↦
      List.mem_toFinset.mp (hsub ((lam.mem_descentSet_iff_mem_rootedDescentList).mpr hw))
    exact hji.asymm (hlex i j (lexLabelLt_of_rootedDescentList_subset hlam
      (isSaturatedChain_singleton.mpr rfl) (M i).2 (M j).2 hne_ij hsub_list))
  have hpart : ∀ σ : Finset P, ((0 < t ∧ σ = ∅) ∨ σ ∈ PreAbstractSimplicialComplex.ofFacets F) ↔
      ∃! j : Fin t, R j ⊆ σ ∧ σ ⊆ F j := by
    intro σ
    constructor
    · intro hσ
      obtain ⟨j₀, hσj₀⟩ : ∃ j₀ : Fin t, σ ⊆ F j₀ := by
        rcases hσ with ⟨ht, rfl⟩ | hσF
        · exact ⟨⟨0, ht⟩, Finset.empty_subset _⟩
        · obtain ⟨_, j₀, hj₀⟩ := PreAbstractSimplicialComplex.mem_ofFacets_iff.mp hσF
          exact ⟨j₀, hj₀⟩
      let T : Finset P := insert (⊥ : P) (insert (⊤ : P) σ)
      let S : List P := (M j₀).1.filter (fun z ↦ decide (z ∈ T))
      have hS_lt : S.IsChain (· < ·) := List.isChain_iff_pairwise.mpr
        ((List.isChain_iff_pairwise.mp (M j₀).2.strictMono).sublist List.filter_sublist)
      obtain ⟨c, hc, hmem_c, hdesc_c⟩ := exists_saturatedChain_top_of_chain hlam S hS_lt
        (⊥ : P) [⊥] (isSaturatedChain_singleton.mpr rfl) fun _ _ ↦ bot_le
      obtain ⟨j, hj⟩ := hM.2 ⟨c, hc⟩
      have hRj : R j ⊆ σ := by
        intro w hw
        have hw_c : w ∈ lam.descentSet c := by
          change w ∈ lam.descentSet (M j).1 at hw; rwa [hj] at hw
        have hw_S : w ∈ S := hdesc_c w ((lam.mem_descentSet_iff_mem_rootedDescentList).mp hw_c)
        rcases Finset.mem_insert.mp (of_decide_eq_true (List.mem_filter.mp hw_S).2) with
          rfl | hw_T'
        · exact False.elim (lam.bot_notMem_descentSet hc hw_c)
        · rcases Finset.mem_insert.mp hw_T' with rfl | hw_σ
          · exact False.elim (lam.top_notMem_descentSet hc hw_c)
          · exact hw_σ
      have hσFj : σ ⊆ F j := fun z hz ↦ by
        have hz_S : z ∈ S := List.mem_filter.mpr ⟨List.mem_toFinset.mp (hσj₀ hz),
          decide_eq_true (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))⟩
        change z ∈ (M j).1.toFinset
        rw [hj, List.mem_toFinset]
        exact hmem_c z hz_S
      exact ⟨j, ⟨hRj, hσFj⟩, fun k ⟨hRk, hσFk⟩ ↦
        le_antisymm (hmono k j (hRk.trans hσFj)) (hmono j k (hRj.trans hσFk))⟩
    · rintro ⟨j, ⟨_, hσFj⟩, _⟩
      rcases σ.eq_empty_or_nonempty with rfl | hσne
      · exact Or.inl ⟨Nat.zero_lt_of_lt j.2, rfl⟩
      · exact Or.inr (PreAbstractSimplicialComplex.mem_ofFacets_iff.mpr ⟨hσne, j, hσFj⟩)
  have hReq : R = PreAbstractSimplicialComplex.restrictionSet F :=
    PreAbstractSimplicialComplex.restrictionSet_eq_of_intervalPartition
      (fun j ↦ lam.descentSet_subset (M j).1) hpart hmono
  have hshell : PreAbstractSimplicialComplex.IsNonpureShellingOrder F :=
    (PreAbstractSimplicialComplex.isNonpureShellingOrder_iff_restrictionSet hne hanti).mpr
      ⟨R, fun j ↦ lam.descentSet_subset (M j).1, hpart, hmono, hReq⟩
  exact ⟨hshell, hcomplex, fun j ↦ congrFun hReq.symm j⟩

/-- **Björner–Wachs Non-Pure Lexicographic Shellability Theorem (EL-version)**:
Let `P` be a finite bounded poset equipped with an EL-labeling `lam : EdgeLabeling P Λ`.
If `M : Fin t → {m : List P // IsMaximalChain m}` is any bijection onto the maximal chains of `P`
compatible with `LexLabelLt`, then `F j := (M j).1.toFinset` is a
`PreAbstractSimplicialComplex.IsNonpureShellingOrder` for
`(TauCeti.AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex` whose
restriction set `PreAbstractSimplicialComplex.restrictionSet F j` equals `lam.descentSet (M j).1`.
-/
theorem IsELLabeling.isNonpureShellingOrder_of_lex [Finite P] [DecidableEq P]
    {lam : EdgeLabeling P Λ} (hlam : IsELLabeling lam)
    {t : ℕ} (M : Fin t → {m : List P // IsMaximalChain m}) (hM : Function.Bijective M)
    (hlex : ∀ i j : Fin t, LexLabelLt (lam.labelSeq (M i).1) (lam.labelSeq (M j).1) → i < j) :
    PreAbstractSimplicialComplex.IsNonpureShellingOrder (fun j ↦ (M j).1.toFinset) ∧
      (TauCeti.AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex =
        PreAbstractSimplicialComplex.ofFacets (fun j ↦ (M j).1.toFinset) ∧
      ∀ j : Fin t,
        PreAbstractSimplicialComplex.restrictionSet (fun j ↦ (M j).1.toFinset) j =
          lam.descentSet (M j).1 := by
  have hlex' : ∀ i j : Fin t,
      LexLabelLt (lam.toChainEdgeLabeling.labelSeq (M i).1)
        (lam.toChainEdgeLabeling.labelSeq (M j).1) → i < j := fun i j hij ↦ by
    rw [lam.toChainEdgeLabeling_labelSeq (M i).2, lam.toChainEdgeLabeling_labelSeq (M j).2] at hij
    exact hlex i j hij
  exact hlam.isCLLabeling.isNonpureShellingOrder_of_lex M hM hlex'

/-! ### Shelling the Proper Part Order Complex and Homology Facets -/

omit [PartialOrder Λ] in
private lemma two_lt_length_of_nonempty_properPart [Nonempty (ProperPart P)]
    {m : List P} (hm : IsMaximalChain m) : 2 < m.length := by
  obtain ⟨z, hzbot, hztop⟩ := ‹Nonempty (ProperPart P)›
  have hbotz : (⊥ : P) < z := bot_le.lt_of_ne (Ne.symm hzbot)
  have hztop' : z < (⊤ : P) := le_top.lt_of_ne hztop
  have hnot_cov : ¬ ((⊥ : P) ⋖ (⊤ : P)) := fun hcov ↦ hcov.2 hbotz hztop'
  cases m with
  | nil => exact (hm.ne_nil rfl).elim
  | cons u us =>
    obtain rfl : u = ⊥ := Option.some.inj hm.2.1
    cases us with
    | nil =>
      have hbt : (⊥ : P) = ⊤ := isSaturatedChain_singleton.mp hm
      exact False.elim ((hbotz.trans hztop').ne hbt)
    | cons v vs =>
      obtain ⟨huv, hv⟩ := isSaturatedChain_cons_cons.mp hm
      cases vs with
      | nil =>
        obtain rfl : v = ⊤ := isSaturatedChain_singleton.mp hv
        exact False.elim (hnot_cov huv)
      | cons _ _ => simp

omit [PartialOrder Λ] in
private lemma properPartFinset_subset_iff [DecidableEq P] {m₁ m₂ : List P}
    (hm₁ : IsMaximalChain m₁) (hm₂ : IsMaximalChain m₂) :
    hm₁.properPartFinset ⊆ hm₂.properPartFinset ↔ m₁.toFinset ⊆ m₂.toFinset := by
  constructor
  · intro hsub x hx
    rw [List.mem_toFinset] at hx ⊢
    by_cases hbot : x = ⊥
    · exact hbot ▸ hm₂.bot_mem
    · by_cases htop : x = ⊤
      · exact htop ▸ hm₂.top_mem
      · exact hm₂.mem_properPartFinset.mp
          (hsub ((hm₁.mem_properPartFinset (z := ⟨x, hbot, htop⟩)).mpr hx))
  · intro hsub z hz
    exact hm₂.mem_properPartFinset.mpr
      (List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr (hm₁.mem_properPartFinset.mp hz))))

omit [PartialOrder Λ] in
private lemma bot_notMem_restrictionSet_of_isNonpureShellingOrder [DecidableEq P]
    {t : ℕ} {M : Fin t → {m : List P // IsMaximalChain m}}
    (hF : PreAbstractSimplicialComplex.IsNonpureShellingOrder (fun j ↦ (M j).1.toFinset))
    (j : Fin t) :
    (⊥ : P) ∉ PreAbstractSimplicialComplex.restrictionSet (fun j ↦ (M j).1.toFinset) j := by
  intro hmem
  obtain ⟨_, i, hij, hier⟩ :=
    PreAbstractSimplicialComplex.mem_restrictionSet_iff_erase_subset.mp hmem
  have hsub : (M j).1.toFinset ⊆ (M i).1.toFinset := by
    intro w hw
    by_cases hwbot : w = ⊥
    · exact hwbot ▸ List.mem_toFinset.mpr (M i).2.bot_mem
    · exact hier (Finset.mem_erase.mpr ⟨hwbot, hw⟩)
  exact hij.ne (hF.antichain hsub).symm

omit [PartialOrder Λ] in
private lemma top_notMem_restrictionSet_of_isNonpureShellingOrder [DecidableEq P]
    {t : ℕ} {M : Fin t → {m : List P // IsMaximalChain m}}
    (hF : PreAbstractSimplicialComplex.IsNonpureShellingOrder (fun j ↦ (M j).1.toFinset))
    (j : Fin t) :
    (⊤ : P) ∉ PreAbstractSimplicialComplex.restrictionSet (fun j ↦ (M j).1.toFinset) j := by
  intro hmem
  obtain ⟨_, i, hij, hier⟩ :=
    PreAbstractSimplicialComplex.mem_restrictionSet_iff_erase_subset.mp hmem
  have hsub : (M j).1.toFinset ⊆ (M i).1.toFinset := by
    intro w hw
    by_cases hwtop : w = ⊤
    · exact hwtop ▸ List.mem_toFinset.mpr (M i).2.top_mem
    · exact hier (Finset.mem_erase.mpr ⟨hwtop, hw⟩)
  exact hij.ne (hF.antichain hsub).symm

omit [PartialOrder Λ] in
/-- Deleting the bottom and top elements `⊥` and `⊤` transfers any non-pure shelling order of
`orderComplex P` indexed by maximal chains to a non-pure shelling order of
`orderComplex (ProperPart P)`, preserving restriction sets under `ProperPart.orderEmbedding`. -/
theorem IsNonpureShellingOrder.properPart [Finite P] [DecidableEq P] [Nonempty (ProperPart P)]
    {t : ℕ} {M : Fin t → {m : List P // IsMaximalChain m}} (hM : Function.Bijective M)
    (hF : PreAbstractSimplicialComplex.IsNonpureShellingOrder (fun j ↦ (M j).1.toFinset)) :
    PreAbstractSimplicialComplex.IsNonpureShellingOrder (fun j ↦ (M j).2.properPartFinset) ∧
      (TauCeti.AbstractSimplicialComplex.orderComplex
        (ProperPart P)).toPreAbstractSimplicialComplex =
        PreAbstractSimplicialComplex.ofFacets (fun j ↦ (M j).2.properPartFinset) ∧
      ∀ j : Fin t,
        (PreAbstractSimplicialComplex.restrictionSet
          (fun j ↦ (M j).2.properPartFinset) j).map ProperPart.orderEmbedding.toEmbedding =
          PreAbstractSimplicialComplex.restrictionSet (fun j ↦ (M j).1.toFinset) j := by
  let F : Fin t → Finset P := fun j ↦ (M j).1.toFinset
  let Fbar : Fin t → Finset (ProperPart P) := fun j ↦ (M j).2.properPartFinset
  have hshell_bar : PreAbstractSimplicialComplex.IsNonpureShellingOrder Fbar := by
    refine PreAbstractSimplicialComplex.isNonpureShellingOrder_iff_finset.mpr
      ⟨fun j ↦ (M j).2.properPartFinset_nonempty_of_two_lt_length
        (two_lt_length_of_nonempty_properPart (M j).2),
       fun i j hsub ↦ hF.antichain ((properPartFinset_subset_iff (M i).2 (M j).2).mp hsub),
       fun i j hij ↦ ?_⟩
    · obtain ⟨k, x, hkj, hxj, hinter, hker⟩ :=
        (PreAbstractSimplicialComplex.isNonpureShellingOrder_iff_finset.mp hF).2.2 i j hij
      have hxbot : x ≠ ⊥ := fun h ↦ by
        have hmem : ⊥ ∈ F k ∩ F j :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (M k).2.bot_mem,
            List.mem_toFinset.mpr (M j).2.bot_mem⟩
        rw [hker, ← h] at hmem
        exact Finset.notMem_erase _ _ hmem
      have hxtop : x ≠ ⊤ := fun h ↦ by
        have hmem : ⊤ ∈ F k ∩ F j :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (M k).2.top_mem,
            List.mem_toFinset.mpr (M j).2.top_mem⟩
        rw [hker, ← h] at hmem
        exact Finset.notMem_erase _ _ hmem
      let x' : ProperPart P := ⟨x, hxbot, hxtop⟩
      refine ⟨k, x', hkj, (M j).2.mem_properPartFinset.mpr (List.mem_toFinset.mp hxj), ?_, ?_⟩
      · intro w hw
        rw [Finset.mem_inter] at hw ⊢
        have hw' : w.1 ∈ F k ∩ F j := hinter (Finset.mem_inter.mpr
          ⟨List.mem_toFinset.mpr ((M i).2.mem_properPartFinset.mp hw.1),
           List.mem_toFinset.mpr ((M j).2.mem_properPartFinset.mp hw.2)⟩)
        exact ⟨(M k).2.mem_properPartFinset.mpr (List.mem_toFinset.mp (Finset.mem_inter.mp hw').1),
          hw.2⟩
      · ext w
        rw [Finset.mem_inter, Finset.mem_erase, (M k).2.mem_properPartFinset,
          (M j).2.mem_properPartFinset, ← List.mem_toFinset, ← List.mem_toFinset]
        have heq := Finset.ext_iff.mp hker w.1
        rw [Finset.mem_inter, Finset.mem_erase] at heq
        constructor
        · rintro ⟨hwk, hwj⟩
          have hw' := heq.mp ⟨hwk, hwj⟩
          exact ⟨fun h ↦ hw'.1 (congrArg Subtype.val h), hwj⟩
        · rintro ⟨hwne, hwj⟩
          have hw' := heq.mpr ⟨fun h ↦ hwne (ProperPart.ext h), hwj⟩
          exact ⟨hw'.1, hwj⟩
  have hcomplex :
      (TauCeti.AbstractSimplicialComplex.orderComplex
        (ProperPart P)).toPreAbstractSimplicialComplex =
        PreAbstractSimplicialComplex.ofFacets Fbar := by
    refine SetLike.ext fun τ ↦ ?_
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff',
      PreAbstractSimplicialComplex.mem_ofFacets_iff]
    refine and_congr_right fun _ ↦ ⟨fun hcomp ↦ ?_, fun ⟨j, hτj⟩ p hp q hq ↦
      TauCeti.AbstractSimplicialComplex.le_or_le_of_mem_orderComplex
        ((M j).2.properPartFinset_mem_orderComplex
          ((M j).2.properPartFinset_nonempty_of_two_lt_length
            (two_lt_length_of_nonempty_properPart (M j).2)))
        (hτj hp) (hτj hq)⟩
    let σ : Finset P := τ.map ProperPart.orderEmbedding.toEmbedding
    have hcompσ : ∀ p ∈ σ, ∀ q ∈ σ, p ≤ q ∨ q ≤ p := by
      intro p hp q hq
      obtain ⟨p', hp', rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hq
      exact hcomp p' hp' q' hq'
    obtain ⟨m, hm, hsub⟩ :=
      exists_saturatedChain_top_containing_of_finite σ.card (⊥ : P) σ rfl (fun _ _ ↦ bot_le) hcompσ
    obtain ⟨j, hj⟩ := hM.2 ⟨m, hm⟩
    refine ⟨j, fun z hz ↦ (M j).2.mem_properPartFinset.mpr ?_⟩
    have hzm : z.1 ∈ m := hsub z.1 (Finset.mem_map.mpr ⟨z, hz, rfl⟩)
    have hm_eq : m = (M j).1 := (congrArg Subtype.val hj).symm
    rwa [← hm_eq]
  have hrest : ∀ j : Fin t,
      (PreAbstractSimplicialComplex.restrictionSet Fbar j).map
        ProperPart.orderEmbedding.toEmbedding =
        PreAbstractSimplicialComplex.restrictionSet F j := by
    intro j
    ext x
    rw [Finset.mem_map, PreAbstractSimplicialComplex.mem_restrictionSet_iff_erase_subset]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hzj, i, hij, hier⟩ :=
        PreAbstractSimplicialComplex.mem_restrictionSet_iff_erase_subset.mp hz
      refine ⟨List.mem_toFinset.mpr ((M j).2.mem_properPartFinset.mp hzj), i, hij, ?_⟩
      intro w hw
      rw [Finset.mem_erase, List.mem_toFinset] at hw
      by_cases hwbot : w = ⊥
      · exact hwbot ▸ List.mem_toFinset.mpr (M i).2.bot_mem
      · by_cases hwtop : w = ⊤
        · exact hwtop ▸ List.mem_toFinset.mpr (M i).2.top_mem
        · let w' : ProperPart P := ⟨w, hwbot, hwtop⟩
          have hw' : w' ∈ (Fbar j).erase z := Finset.mem_erase.mpr
            ⟨fun h ↦ hw.1 (congrArg Subtype.val h), (M j).2.mem_properPartFinset.mpr hw.2⟩
          exact List.mem_toFinset.mpr ((M i).2.mem_properPartFinset.mp (hier hw'))
    · rintro ⟨hxj, i, hij, hier⟩
      have hxbot : x ≠ ⊥ := fun h ↦
        bot_notMem_restrictionSet_of_isNonpureShellingOrder hF j
          (h ▸ PreAbstractSimplicialComplex.mem_restrictionSet_iff_erase_subset.mpr
            ⟨hxj, i, hij, hier⟩)
      have hxtop : x ≠ ⊤ := fun h ↦
        top_notMem_restrictionSet_of_isNonpureShellingOrder hF j
          (h ▸ PreAbstractSimplicialComplex.mem_restrictionSet_iff_erase_subset.mpr
            ⟨hxj, i, hij, hier⟩)
      let x' : ProperPart P := ⟨x, hxbot, hxtop⟩
      refine ⟨x', PreAbstractSimplicialComplex.mem_restrictionSet_iff_erase_subset.mpr
        ⟨(M j).2.mem_properPartFinset.mpr (List.mem_toFinset.mp hxj), i, hij, ?_⟩, rfl⟩
      intro w hw
      rw [Finset.mem_erase] at hw
      exact (M i).2.mem_properPartFinset.mpr (List.mem_toFinset.mp (hier (Finset.mem_erase.mpr
        ⟨fun h ↦ hw.1 (ProperPart.ext h),
          List.mem_toFinset.mpr ((M j).2.mem_properPartFinset.mp hw.2)⟩)))
  exact ⟨hshell_bar, hcomplex, hrest⟩

/-- For a non-pure shelling order of `orderComplex P` whose restriction sets match `lam.descentSet`,
a facet `properPartFinset` of `orderComplex (ProperPart P)` is a homology facet iff its label
sequence `lam.labelSeq (M j).1` is descending. -/
theorem IsNonpureShellingOrder.isHomologyFacet_properPartFinset_iff [Finite P] [DecidableEq P]
    [Nonempty (ProperPart P)] {lam : ChainEdgeLabeling P Λ}
    {t : ℕ} {M : Fin t → {m : List P // IsMaximalChain m}} (hM : Function.Bijective M)
    (hF : PreAbstractSimplicialComplex.IsNonpureShellingOrder (fun j ↦ (M j).1.toFinset))
    (hR : ∀ j : Fin t,
      PreAbstractSimplicialComplex.restrictionSet (fun j ↦ (M j).1.toFinset) j =
        lam.descentSet (M j).1)
    (j : Fin t) :
    PreAbstractSimplicialComplex.IsHomologyFacet (fun k ↦ (M k).2.properPartFinset) j ↔
      IsDescendingLabels (lam.labelSeq (M j).1) := by
  have hrest := (IsNonpureShellingOrder.properPart hM hF).2.2 j
  rw [PreAbstractSimplicialComplex.isHomologyFacet_iff,
    ← ChainEdgeLabeling.descentSet_eq_properPartFinset_iff_isDescendingLabels lam (M j).2,
    ← hR j, ← hrest]
  constructor
  · intro heq; rw [heq]
  · intro heq
    ext z
    have hz := Finset.ext_iff.mp heq z.1
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Order.ProperPart.orderEmbedding_apply] at hz
    exact ⟨fun h ↦ by
      obtain ⟨w, hw, hwz⟩ := hz.mp ⟨z, h, rfl⟩
      exact (ProperPart.ext hwz) ▸ hw, fun h ↦ by
      obtain ⟨w, hw, hwz⟩ := hz.mpr ⟨z, h, rfl⟩
      exact (ProperPart.ext hwz) ▸ hw⟩

/-- **Björner–Wachs Proper-Part Lexicographic Shellability Theorem (CL-version)**:
Under a CL-labeling `lam`, any lexicographic bijection `M : Fin t → {m // IsMaximalChain m}`
induces a non-pure shelling order `fun j ↦ (M j).2.properPartFinset` of
`orderComplex (ProperPart P)` whose homology facets are precisely the chains with descending
label sequences. -/
theorem IsCLLabeling.isNonpureShellingOrder_properPart_of_lex [Finite P] [DecidableEq P]
    [Nonempty (ProperPart P)] {lam : ChainEdgeLabeling P Λ} (hlam : IsCLLabeling lam)
    {t : ℕ} (M : Fin t → {m : List P // IsMaximalChain m}) (hM : Function.Bijective M)
    (hlex : ∀ i j : Fin t, LexLabelLt (lam.labelSeq (M i).1) (lam.labelSeq (M j).1) → i < j) :
    PreAbstractSimplicialComplex.IsNonpureShellingOrder (fun j ↦ (M j).2.properPartFinset) ∧
      (TauCeti.AbstractSimplicialComplex.orderComplex
        (ProperPart P)).toPreAbstractSimplicialComplex =
        PreAbstractSimplicialComplex.ofFacets (fun j ↦ (M j).2.properPartFinset) ∧
      (∀ j : Fin t,
        (PreAbstractSimplicialComplex.restrictionSet
          (fun j ↦ (M j).2.properPartFinset) j).map ProperPart.orderEmbedding.toEmbedding =
          lam.descentSet (M j).1) ∧
      (∀ j : Fin t,
        PreAbstractSimplicialComplex.IsHomologyFacet (fun k ↦ (M k).2.properPartFinset) j ↔
          IsDescendingLabels (lam.labelSeq (M j).1)) := by
  obtain ⟨hshell, _, hR⟩ := hlam.isNonpureShellingOrder_of_lex M hM hlex
  obtain ⟨hshell_bar, hcomplex_bar, hrest_bar⟩ := IsNonpureShellingOrder.properPart hM hshell
  refine ⟨hshell_bar, hcomplex_bar, fun j ↦ (hrest_bar j).trans (hR j), fun j ↦
    IsNonpureShellingOrder.isHomologyFacet_properPartFinset_iff hM hshell hR j⟩

/-- **Björner–Wachs Proper-Part Lexicographic Shellability Theorem (EL-version)**:
Under an EL-labeling `lam`, any lexicographic bijection `M : Fin t → {m // IsMaximalChain m}`
induces a non-pure shelling order `fun j ↦ (M j).2.properPartFinset` of
`orderComplex (ProperPart P)` whose homology facets are precisely the chains with descending
label sequences. -/
theorem IsELLabeling.isNonpureShellingOrder_properPart_of_lex [Finite P] [DecidableEq P]
    [Nonempty (ProperPart P)] {lam : EdgeLabeling P Λ} (hlam : IsELLabeling lam)
    {t : ℕ} (M : Fin t → {m : List P // IsMaximalChain m}) (hM : Function.Bijective M)
    (hlex : ∀ i j : Fin t, LexLabelLt (lam.labelSeq (M i).1) (lam.labelSeq (M j).1) → i < j) :
    PreAbstractSimplicialComplex.IsNonpureShellingOrder (fun j ↦ (M j).2.properPartFinset) ∧
      (TauCeti.AbstractSimplicialComplex.orderComplex
        (ProperPart P)).toPreAbstractSimplicialComplex =
        PreAbstractSimplicialComplex.ofFacets (fun j ↦ (M j).2.properPartFinset) ∧
      (∀ j : Fin t,
        (PreAbstractSimplicialComplex.restrictionSet
          (fun j ↦ (M j).2.properPartFinset) j).map ProperPart.orderEmbedding.toEmbedding =
          lam.descentSet (M j).1) ∧
      (∀ j : Fin t,
        PreAbstractSimplicialComplex.IsHomologyFacet (fun k ↦ (M k).2.properPartFinset) j ↔
          IsDescendingLabels (lam.labelSeq (M j).1)) := by
  have hlex' : ∀ i j : Fin t,
      LexLabelLt (lam.toChainEdgeLabeling.labelSeq (M i).1)
        (lam.toChainEdgeLabeling.labelSeq (M j).1) → i < j := fun i j hij ↦ by
    rw [lam.toChainEdgeLabeling_labelSeq (M i).2, lam.toChainEdgeLabeling_labelSeq (M j).2] at hij
    exact hlex i j hij
  obtain ⟨hshell, hcomplex, hR, hhom⟩ :=
    hlam.isCLLabeling.isNonpureShellingOrder_properPart_of_lex M hM hlex'
  refine ⟨hshell, hcomplex, fun j ↦ ?_, fun j ↦ ?_⟩
  · simpa [EdgeLabeling.descentSet_def] using hR j
  · rw [hhom j, lam.toChainEdgeLabeling_labelSeq (M j).2]

private lemma exists_minimal_finset_of_irrefl_trans {α : Type*}
    (r : α → α → Prop) (hirrefl : ∀ a, ¬ r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    (S : Finset α) (hSne : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, ¬ r b a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hSne Finset.not_nonempty_empty
  | @insert x s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨x, Finset.mem_insert_self x ∅, fun b hb ↦ (Finset.mem_singleton.mp hb) ▸ hirrefl x⟩
    · obtain ⟨a, has, ha_min⟩ := ih hsne
      by_cases hxa : r x a
      · refine ⟨x, Finset.mem_insert_self x s, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact hirrefl _
        · exact fun hbx ↦ ha_min b hbs (htrans b x a hbx hxa)
      · refine ⟨a, Finset.mem_insert_of_mem has, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact hxa
        · exact ha_min b hbs

omit [PartialOrder P] [BoundedOrder P] [PartialOrder Λ] in
/-- Any irreflexive transitive relation on a finite type admits a bijective topological sort
(linear extension) onto `Fin (Fintype.card α)`. -/
theorem exists_topological_sort :
    ∀ (n : ℕ) (α : Type _) [Fintype α] (r : α → α → Prop),
      Fintype.card α = n → (∀ a, ¬ r a a) → (∀ a b c, r a b → r b c → r a c) →
      ∃ M : Fin n → α, Function.Bijective M ∧ ∀ i j : Fin n, r (M i) (M j) → i < j
  | 0, α, _, r, hcard, _, _ => by
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun a ↦ False.elim (hempty.false a)⟩,
      fun i ↦ Fin.elim0 i⟩
  | k + 1, α, _, r, hcard, hirrefl, htrans => by
    classical
    have _ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a₀, _, ha₀_min⟩ := exists_minimal_finset_of_irrefl_trans r hirrefl htrans
      Finset.univ Finset.univ_nonempty
    let α' := {b : α // b ≠ a₀}
    have hcard' : Fintype.card α' = k := by
      have h1 : Fintype.card {b : α // b = a₀} = 1 := Fintype.card_unique
      have h2 := Fintype.card_subtype_compl (fun b : α ↦ b = a₀)
      change Fintype.card α' = Fintype.card α - Fintype.card {b : α // b = a₀} at h2
      omega
    obtain ⟨M', hM'_bij, hM'_ord⟩ := exists_topological_sort k α'
      (fun u v : α' ↦ r u.1 v.1) hcard' (fun u ↦ hirrefl u.1)
      (fun u v w h1 h2 ↦ htrans u.1 v.1 w.1 h1 h2)
    let M : Fin (k + 1) → α := Fin.cases a₀ (fun i ↦ (M' i).1)
    have hM_inj : Function.Injective M := by
      intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => rfl
        | succ j' => exact False.elim ((M' j').2 hij.symm)
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact False.elim ((M' i').2 hij)
        | succ j' => exact congrArg Fin.succ (hM'_bij.1 (Subtype.ext hij))
    refine ⟨M, (Fintype.bijective_iff_injective_and_card M).mpr ⟨hM_inj, by simp [hcard]⟩,
      fun i j hij ↦ ?_⟩
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact False.elim (hirrefl a₀ hij)
      | succ j' => exact Fin.succ_pos j'
    | succ i' =>
      induction j using Fin.cases with
      | zero => exact False.elim (ha₀_min (M' i').1 (Finset.mem_univ _) hij)
      | succ j' => exact Fin.succ_lt_succ_iff.mpr (hM'_ord i' j' hij)

/-- Every finite bounded poset `P` equipped with a chain-edge labeling `lam` admits a
lexicographic linear extension of its maximal chains. -/
theorem ChainEdgeLabeling.exists_lex_bijection [Finite P]
    (lam : ChainEdgeLabeling P Λ) :
    ∃ (t : ℕ) (M : Fin t → {m : List P // IsMaximalChain m}),
      Function.Bijective M ∧
      ∀ i j : Fin t, LexLabelLt (lam.labelSeq (M i).1) (lam.labelSeq (M j).1) → i < j := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hfin : Finite {m : List P // IsMaximalChain m} :=
    Finite.of_injective (fun m : {m : List P // IsMaximalChain m} ↦ m.1.toFinset)
      fun m₁ m₂ heq ↦ by
        dsimp only at heq
        exact Subtype.ext (eq_of_isSaturatedChain_of_subset m₁.2 m₂.2
          fun x hx ↦ List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr hx))
  let _ : Fintype {m : List P // IsMaximalChain m} := Fintype.ofFinite _
  obtain ⟨M, hM_bij, hM_ord⟩ := exists_topological_sort
    (Fintype.card {m : List P // IsMaximalChain m})
    {m : List P // IsMaximalChain m}
    (fun m₁ m₂ ↦ LexLabelLt (lam.labelSeq m₁.1) (lam.labelSeq m₂.1))
    rfl (fun m ↦ LexLabelLt.irrefl _) (fun _ _ _ h1 h2 ↦ h1.trans h2)
  exact ⟨_, M, hM_bij, hM_ord⟩

/-- The order complex of any finite bounded CL-poset is non-pure shellable. -/
theorem IsCLLabeling.orderComplex_isNonpureShellable [Finite P]
    {lam : ChainEdgeLabeling P Λ} (hlam : IsCLLabeling lam) :
    (TauCeti.AbstractSimplicialComplex.orderComplex P).IsNonpureShellable := by
  classical
  obtain ⟨t, M, hM, hlex⟩ := lam.exists_lex_bijection
  obtain ⟨hshell, hcomplex, _⟩ := hlam.isNonpureShellingOrder_of_lex M hM hlex
  rw [AbstractSimplicialComplex.isNonpureShellable_iff]
  exact ⟨t, fun j ↦ (M j).1.toFinset, hshell, hcomplex⟩

/-- The order complex of any finite bounded EL-poset is non-pure shellable. -/
theorem IsELLabeling.orderComplex_isNonpureShellable [Finite P]
    {lam : EdgeLabeling P Λ} (hlam : IsELLabeling lam) :
    (TauCeti.AbstractSimplicialComplex.orderComplex P).IsNonpureShellable :=
  hlam.isCLLabeling.orderComplex_isNonpureShellable

/-- The order complex of the proper part of any finite bounded CL-poset is non-pure shellable. -/
theorem IsCLLabeling.properPart_orderComplex_isNonpureShellable [Finite P]
    {lam : ChainEdgeLabeling P Λ} (hlam : IsCLLabeling lam) :
    (TauCeti.AbstractSimplicialComplex.orderComplex (ProperPart P)).IsNonpureShellable := by
  classical
  by_cases hne : Nonempty (ProperPart P)
  · obtain ⟨t, M, hM, hlex⟩ := lam.exists_lex_bijection
    obtain ⟨hshell, hcomplex, _⟩ := hlam.isNonpureShellingOrder_properPart_of_lex M hM hlex
    rw [AbstractSimplicialComplex.isNonpureShellable_iff]
    exact ⟨t, fun j ↦ (M j).2.properPartFinset, hshell, hcomplex⟩
  · rw [AbstractSimplicialComplex.isNonpureShellable_iff]
    refine ⟨0, Fin.elim0, ?_, ?_⟩
    · refine PreAbstractSimplicialComplex.isNonpureShellingOrder_def _ |>.mpr
        ⟨fun j ↦ Fin.elim0 j, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · refine SetLike.ext fun σ ↦ ?_
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff,
        PreAbstractSimplicialComplex.mem_ofFacets_iff]
      exact ⟨fun ⟨⟨z, _⟩, _⟩ ↦ False.elim (hne ⟨z⟩), fun ⟨_, j, _⟩ ↦ Fin.elim0 j⟩

/-- The order complex of the proper part of any finite bounded EL-poset is non-pure shellable. -/
theorem IsELLabeling.properPart_orderComplex_isNonpureShellable [Finite P]
    {lam : EdgeLabeling P Λ} (hlam : IsELLabeling lam) :
    (TauCeti.AbstractSimplicialComplex.orderComplex (ProperPart P)).IsNonpureShellable :=
  hlam.isCLLabeling.properPart_orderComplex_isNonpureShellable

end NonpureShellability

end Order
