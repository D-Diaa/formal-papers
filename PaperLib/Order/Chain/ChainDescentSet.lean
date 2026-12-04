module

public import PaperLib.Order.Chain.EdgeLabeling

import Mathlib.Data.List.Chain

/-!
# Descent Sets of Labeled Chains

This module develops rooted descent lists, chain descent sets for chain-edge and edge labelings,
structural descent lemmas, and concrete diamond-lattice descent witnesses under standard Lean
axioms.
-/

public section

namespace Order

/-! ### Endpoint Indexing for Saturated Chains -/

section EndpointHelpers

variable {P : Type*} [PartialOrder P]

/-- The initial entry of a nonempty saturated covering chain from `a` to `b` equals `a`. -/
theorem isSaturatedChain_getElem_zero {a b : P} {c : List P} (hc : IsSaturatedChain a b c)
    (hpos : 0 < c.length) : c[0]'hpos = a := by
  cases c with
  | nil => simp at hpos
  | cons u us =>
    have hhead := hc.2.1
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simpa using hhead

/-- The final entry of a nonempty saturated covering chain from `a` to `b` equals `b`. -/
theorem isSaturatedChain_getElem_last {a b : P} {c : List P} (hc : IsSaturatedChain a b c)
    (hpos : 0 < c.length) : c[c.length - 1]'(by omega) = b := by
  have hgl := hc.2.2
  rw [List.getLast?_eq_getElem?] at hgl
  simp only [List.getElem?_eq_getElem (by omega : c.length - 1 < c.length),
    Option.some.injEq] at hgl
  exact hgl

end EndpointHelpers

/-! ### Descent Sets of Chains -/

section DescentSets

variable {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]

/-- The list of interior descent vertices along a chain `c` rooted at `r` under `lam`. -/
@[expose] noncomputable def ChainEdgeLabeling.rootedDescentList (lam : ChainEdgeLabeling P Λ) :
    List P → List P → List P
  | _, [] => []
  | _, [_] => []
  | _, [_, _] => []
  | r, x :: y :: z :: rest =>
    @dite _ (IsSaturatedChain (⊥ : P) x r ∧ x ⋖ y ∧ y ⋖ z) (Classical.propDecidable _)
      (fun h ↦
        let r₁ := saturatedChainConcat r [x, y]
        let hr₁ := saturatedChainConcat_pair_isSaturated h.1 h.2.1
        let l₁ := lam ⟨r, ⟨(x, y), h.2.1⟩, h.1⟩
        let l₂ := lam ⟨r₁, ⟨(y, z), h.2.2⟩, hr₁⟩
        let tail := lam.rootedDescentList r₁ (y :: z :: rest)
        @ite _ (¬ l₁ ≤ l₂) (Classical.propDecidable _) (y :: tail) tail)
      (fun _ ↦ [])

@[simp] theorem ChainEdgeLabeling.rootedDescentList_nil (lam : ChainEdgeLabeling P Λ)
    (r : List P) : lam.rootedDescentList r [] = [] := rfl

@[simp] theorem ChainEdgeLabeling.rootedDescentList_singleton (lam : ChainEdgeLabeling P Λ)
    (r : List P) (x : P) : lam.rootedDescentList r [x] = [] := rfl

@[simp] theorem ChainEdgeLabeling.rootedDescentList_pair (lam : ChainEdgeLabeling P Λ)
    (r : List P) (x y : P) : lam.rootedDescentList r [x, y] = [] := rfl

/-- Step equation for `ChainEdgeLabeling.rootedDescentList` on two consecutive covering steps
`x ⋖ y` and `y ⋖ z` with valid root `hr`. -/
theorem ChainEdgeLabeling.rootedDescentList_cons_cons_cons (lam : ChainEdgeLabeling P Λ)
    {r : List P} {x y z : P} (rest : List P)
    (hr : IsSaturatedChain (⊥ : P) x r) (hxy : x ⋖ y) (hyz : y ⋖ z) :
    lam.rootedDescentList r (x :: y :: z :: rest) =
      let r₁ := saturatedChainConcat r [x, y]
      let hr₁ := saturatedChainConcat_pair_isSaturated hr hxy
      let l₁ := lam ⟨r, ⟨(x, y), hxy⟩, hr⟩
      let l₂ := lam ⟨r₁, ⟨(y, z), hyz⟩, hr₁⟩
      let tail := lam.rootedDescentList r₁ (y :: z :: rest)
      @ite _ (¬ l₁ ≤ l₂) (Classical.propDecidable _) (y :: tail) tail := by
  rw [rootedDescentList, dite_eq_left_of_eq_true (eq_true ⟨hr, hxy, hyz⟩)]

/-- Membership characterization for `ChainEdgeLabeling.rootedDescentList`:
`x ∈ lam.rootedDescentList r c` iff `x = c[i]` is an interior vertex (`1 ≤ i`, `i + 1 < c.length`)
with `¬ (lam.rootedLabelSeq r c)[i - 1] ≤ (lam.rootedLabelSeq r c)[i]`. -/
theorem ChainEdgeLabeling.mem_rootedDescentList_iff_getElem (lam : ChainEdgeLabeling P Λ)
    (r c : List P) (x : P) :
    x ∈ lam.rootedDescentList r c ↔
      ∃ (i : ℕ), 1 ≤ i ∧ ∃ (hm : i + 1 < c.length)
        (hl1 : i - 1 < (lam.rootedLabelSeq r c).length)
        (hl2 : i < (lam.rootedLabelSeq r c).length),
        c[i] = x ∧ ¬ (lam.rootedLabelSeq r c)[i - 1] ≤ (lam.rootedLabelSeq r c)[i] := by
  induction c generalizing r with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l' =>
      cases l' with
      | nil => simp
      | cons d rest =>
        by_cases h1 : IsSaturatedChain (⊥ : P) a r ∧ a ⋖ b
        · have hr₁ := saturatedChainConcat_pair_isSaturated h1.1 h1.2
          by_cases h2 : b ⋖ d
          · set r₁ := saturatedChainConcat r [a, b]
            set l₁ := lam ⟨r, ⟨(a, b), h1.2⟩, h1.1⟩
            set l₂ := lam ⟨r₁, ⟨(b, d), h2⟩, hr₁⟩
            rw [lam.rootedDescentList_cons_cons_cons rest h1.1 h1.2 h2]
            have hls : lam.rootedLabelSeq r (a :: b :: d :: rest) =
                l₁ :: l₂ :: lam.rootedLabelSeq (saturatedChainConcat r₁ [b, d]) (d :: rest) := by
              rw [lam.rootedLabelSeq_cons_cons (d :: rest) h1.1 h1.2,
                lam.rootedLabelSeq_cons_cons rest hr₁ h2]
            have hls₁ : lam.rootedLabelSeq r₁ (b :: d :: rest) =
                l₂ :: lam.rootedLabelSeq (saturatedChainConcat r₁ [b, d]) (d :: rest) :=
              lam.rootedLabelSeq_cons_cons rest hr₁ h2
            have hmem_head :
                x ∈ (@ite _ (¬ l₁ ≤ l₂) (Classical.propDecidable _)
                  (b :: lam.rootedDescentList r₁ (b :: d :: rest))
                  (lam.rootedDescentList r₁ (b :: d :: rest))) ↔
                (b = x ∧ ¬ l₁ ≤ l₂) ∨ x ∈ lam.rootedDescentList r₁ (b :: d :: rest) := by
              by_cases hdesc : ¬ l₁ ≤ l₂
              · rw [@ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hdesc),
                  List.mem_cons]; tauto
              · rw [@ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false hdesc)]
                tauto
            rw [hmem_head, ih r₁, hls, hls₁]
            constructor
            · rintro (⟨rfl, hdesc⟩ | ⟨i, hi1, hm, hl1, hl2, hget, hdesc⟩)
              · exact ⟨1, le_rfl, by simp, by simp, by simp, rfl, hdesc⟩
              · rcases i with _ | k
                · omega
                · refine ⟨k + 2, by omega, by simpa using hm, by simp at hl1 ⊢; omega,
                    by simp at hl2 ⊢; omega, by simpa using hget, by simpa using hdesc⟩
            · rintro ⟨i, hi1, hm, hl1, hl2, hget, hdesc⟩
              rcases Nat.eq_or_lt_of_le hi1 with rfl | hi_gt
              · exact Or.inl ⟨by simpa using hget, by simpa using hdesc⟩
              · rcases i with _ | _ | m
                · omega
                · omega
                · refine Or.inr ⟨m + 1, by omega, by simp at hm ⊢; omega,
                    by simp at hl1 ⊢; omega, by simp at hl2 ⊢; omega,
                    by simpa using hget, by simpa using hdesc⟩
          · have hnot : ¬ (IsSaturatedChain (⊥ : P) a r ∧ a ⋖ b ∧ b ⋖ d) := fun h ↦ h2 h.2.2
            have hnot2 : ¬ (IsSaturatedChain (⊥ : P) b (saturatedChainConcat r [a, b]) ∧ b ⋖ d) :=
              fun h ↦ h2 h.2
            have hls2 : lam.rootedLabelSeq (saturatedChainConcat r [a, b]) (b :: d :: rest) = [] :=
              dite_eq_right_of_eq_false (eq_false hnot2)
            rw [rootedDescentList, dite_eq_right_of_eq_false (eq_false hnot),
              lam.rootedLabelSeq_cons_cons (d :: rest) h1.1 h1.2, hls2]
            simp
        · have hnot : ¬ (IsSaturatedChain (⊥ : P) a r ∧ a ⋖ b ∧ b ⋖ d) :=
            fun h ↦ h1 ⟨h.1, h.2.1⟩
          have hls1 : lam.rootedLabelSeq r (a :: b :: d :: rest) = [] :=
            dite_eq_right_of_eq_false (eq_false h1)
          rw [rootedDescentList, dite_eq_right_of_eq_false (eq_false hnot), hls1]
          simp

/-- The descent set of a chain `m` under a chain-edge labeling `lam`, consisting of all interior
vertices `x_i` of `m` where `¬ (lam.labelSeq m)[i - 1] ≤ (lam.labelSeq m)[i]`. -/
@[expose] noncomputable def ChainEdgeLabeling.descentSet (lam : ChainEdgeLabeling P Λ)
    (m : List P) : Finset P := by
  classical exact (lam.rootedDescentList [⊥] m).toFinset

theorem ChainEdgeLabeling.descentSet_def (lam : ChainEdgeLabeling P Λ) (m : List P) :
    lam.descentSet m = by classical exact (lam.rootedDescentList [⊥] m).toFinset := rfl

/-- Membership in `lam.descentSet m` is equivalent to membership in
`lam.rootedDescentList [⊥] m`. -/
theorem ChainEdgeLabeling.mem_descentSet_iff_mem_rootedDescentList (lam : ChainEdgeLabeling P Λ)
    {m : List P} {x : P} :
    x ∈ lam.descentSet m ↔ x ∈ lam.rootedDescentList [⊥] m := by
  classical exact List.mem_toFinset

/-- Membership characterization for `ChainEdgeLabeling.descentSet`: `x ∈ lam.descentSet m` iff
`x = m[i]` is an interior vertex (`1 ≤ i` and `i + 1 < m.length`) with
`¬ (lam.labelSeq m)[i - 1] ≤ (lam.labelSeq m)[i]`. -/
theorem ChainEdgeLabeling.mem_descentSet_iff (lam : ChainEdgeLabeling P Λ)
    {m : List P} {x : P} :
    x ∈ lam.descentSet m ↔
      ∃ (i : ℕ), 1 ≤ i ∧ ∃ (hm : i + 1 < m.length)
        (hl1 : i - 1 < (lam.labelSeq m).length) (hl2 : i < (lam.labelSeq m).length),
        m[i] = x ∧ ¬ (lam.labelSeq m)[i - 1] ≤ (lam.labelSeq m)[i] :=
  lam.mem_descentSet_iff_mem_rootedDescentList.trans
    (lam.mem_rootedDescentList_iff_getElem [⊥] m x)

/-- The descent set of `m` is a subset of the vertex set `m.toFinset`. -/
theorem ChainEdgeLabeling.descentSet_subset [DecidableEq P] (lam : ChainEdgeLabeling P Λ)
    (m : List P) : lam.descentSet m ⊆ m.toFinset := by
  intro x hx
  obtain ⟨i, _, hm, _, _, rfl, _⟩ := lam.mem_descentSet_iff.mp hx
  exact List.mem_toFinset.mpr (List.getElem_mem (by omega))

/-- The bottom element `⊥` never belongs to `lam.descentSet m` for any saturated chain `m`
starting at `⊥`. -/
theorem ChainEdgeLabeling.bot_notMem_descentSet (lam : ChainEdgeLabeling P Λ)
    {b : P} {m : List P} (hm : IsSaturatedChain (⊥ : P) b m) :
    (⊥ : P) ∉ lam.descentSet m := by
  intro hbot
  obtain ⟨i, hi1, hmlen, _, _, hget, _⟩ := lam.mem_descentSet_iff.mp hbot
  have hlt := (List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hm.strictMono))
    0 i (by omega) (by omega) (by omega)
  rw [isSaturatedChain_getElem_zero hm (by omega), hget] at hlt
  exact lt_irrefl (⊥ : P) hlt

/-- The top element `⊤` never belongs to `lam.descentSet m` for any saturated chain `m`
ending at `⊤`. -/
theorem ChainEdgeLabeling.top_notMem_descentSet (lam : ChainEdgeLabeling P Λ)
    {a : P} {m : List P} (hm : IsSaturatedChain a (⊤ : P) m) :
    (⊤ : P) ∉ lam.descentSet m := by
  intro htop
  obtain ⟨i, _, hmlen, _, _, hget, _⟩ := lam.mem_descentSet_iff.mp htop
  have hlt := (List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hm.strictMono))
    i (m.length - 1) (by omega) (by omega) (by omega)
  rw [hget, isSaturatedChain_getElem_last hm (by omega)] at hlt
  exact lt_irrefl (⊤ : P) hlt

/-- A chain `m` has empty descent set if and only if its label sequence is ascending. -/
theorem ChainEdgeLabeling.descentSet_eq_empty_iff_isAscendingLabels
    (lam : ChainEdgeLabeling P Λ) (m : List P) :
    lam.descentSet m = ∅ ↔ IsAscendingLabels (lam.labelSeq m) := by
  rw [isAscendingLabels_iff, List.isChain_iff_getElem, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h i hi
    have hmlen : i + 1 + 1 < m.length := by
      rcases lam.length_labelSeq_add_one_le m with hle | hnil
      · omega
      · simp [hnil] at hi
    have hmem := h (m[i + 1]'(by omega))
    rw [lam.mem_descentSet_iff] at hmem
    push Not at hmem
    have hle := hmem (i + 1) (by omega) hmlen (by omega) hi rfl
    have heq : (lam.labelSeq m)[i + 1 - 1]'(by omega) = (lam.labelSeq m)[i] := by congr 1
    rwa [heq] at hle
  · intro hasc x hx
    obtain ⟨i, hi1, _, hl1, hl2, _, hnot⟩ := lam.mem_descentSet_iff.mp hx
    have hle := hasc (i - 1) (by omega)
    have heq : (lam.labelSeq m)[i - 1 + 1]'(by omega) = (lam.labelSeq m)[i] := by congr 1; omega
    exact hnot (heq ▸ hle)

/-- For a maximal chain `m`, `lam.descentSet m` equals the proper-part vertex set of `m` if and
only if `lam.labelSeq m` is descending. -/
theorem ChainEdgeLabeling.descentSet_eq_properPartFinset_iff_isDescendingLabels
    [DecidableEq P] (lam : ChainEdgeLabeling P Λ) {m : List P} (hm : IsMaximalChain m) :
    lam.descentSet m = hm.properPartFinset.map ProperPart.orderEmbedding.toEmbedding ↔
      IsDescendingLabels (lam.labelSeq m) := by
  have hsub : lam.descentSet m ⊆ hm.properPartFinset.map ProperPart.orderEmbedding.toEmbedding :=
    fun x hx ↦ Finset.mem_map.mpr
      ⟨⟨x, fun h ↦ lam.bot_notMem_descentSet hm (h ▸ hx),
           fun h ↦ lam.top_notMem_descentSet hm (h ▸ hx)⟩,
        hm.mem_properPartFinset.mpr (List.mem_toFinset.mp (lam.descentSet_subset m hx)), rfl⟩
  have hlen : (lam.labelSeq m).length + 1 = m.length := by
    rw [lam.length_labelSeq hm, saturatedChainLength_def]
    have hpos : 1 ≤ m.length := List.length_pos_iff.mpr hm.ne_nil
    omega
  rw [Finset.Subset.antisymm_iff, and_iff_right hsub, isDescendingLabels_iff,
    List.isChain_iff_getElem]
  constructor
  · intro hsup i hi
    have him : i + 1 < m.length := by omega
    have hpair := List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hm.strictMono)
    have hne_bot : m[i + 1] ≠ ⊥ := by
      have hlt := hpair 0 (i + 1) (by omega) him (by omega)
      rw [isSaturatedChain_getElem_zero hm (by omega)] at hlt; exact hlt.ne'
    have hne_top : m[i + 1] ≠ ⊤ := by
      have hlt := hpair (i + 1) (m.length - 1) him (by omega) (by omega)
      rw [isSaturatedChain_getElem_last hm (by omega)] at hlt; exact hlt.ne
    have hmem_pp : m[i + 1] ∈ hm.properPartFinset.map ProperPart.orderEmbedding.toEmbedding :=
      Finset.mem_map.mpr ⟨⟨m[i + 1], hne_bot, hne_top⟩,
        hm.mem_properPartFinset.mpr (List.getElem_mem him), rfl⟩
    obtain ⟨j, hj1, hjm, hj1', hj2', heq, hdesc⟩ := lam.mem_descentSet_iff.mp (hsup hmem_pp)
    have hij : (⟨j, by omega⟩ : Fin m.length) = ⟨i + 1, him⟩ :=
      (List.nodup_iff_injective_getElem.mp hm.nodup) heq
    obtain rfl : j = i + 1 := Fin.mk.inj hij
    have heq' : (lam.labelSeq m)[i + 1 - 1]'(by omega) = (lam.labelSeq m)[i] := by congr 1
    rwa [heq'] at hdesc
  · intro hdesc x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨i, him, hget⟩ := List.mem_iff_getElem.mp (hm.mem_properPartFinset.mp hz)
    have hi_pos : 1 ≤ i := by
      by_contra h0; obtain rfl : i = 0 := by omega
      exact z.2.1 (hget.symm.trans (isSaturatedChain_getElem_zero hm (by omega)))
    have hi_lt : i + 1 < m.length := by
      by_contra htop; obtain rfl : i = m.length - 1 := by omega
      exact z.2.2 (hget.symm.trans (isSaturatedChain_getElem_last hm (by omega)))
    refine lam.mem_descentSet_iff.mpr ⟨i, hi_pos, hi_lt, by omega, by omega, hget, ?_⟩
    have heq : (lam.labelSeq m)[i - 1 + 1]'(by omega) = (lam.labelSeq m)[i] := by congr 1; omega
    exact heq ▸ hdesc (i - 1) (by omega)

/-- The descent set of a chain `m` under an edge labeling `lam`, via `lam.toChainEdgeLabeling`. -/
@[expose] noncomputable def EdgeLabeling.descentSet (lam : EdgeLabeling P Λ) (m : List P) :
    Finset P := lam.toChainEdgeLabeling.descentSet m

theorem EdgeLabeling.descentSet_def (lam : EdgeLabeling P Λ) (m : List P) :
    lam.descentSet m = lam.toChainEdgeLabeling.descentSet m := rfl

/-- Membership characterization for `EdgeLabeling.descentSet` on a saturated chain from `⊥`. -/
theorem EdgeLabeling.mem_descentSet_iff (lam : EdgeLabeling P Λ)
    {b : P} {m : List P} (hm : IsSaturatedChain (⊥ : P) b m) {x : P} :
    x ∈ lam.descentSet m ↔
      ∃ (i : ℕ), 1 ≤ i ∧ ∃ (hm_len : i + 1 < m.length)
        (hl1 : i - 1 < (lam.labelSeq m).length) (hl2 : i < (lam.labelSeq m).length),
        m[i] = x ∧ ¬ (lam.labelSeq m)[i - 1] ≤ (lam.labelSeq m)[i] := by
  rw [descentSet_def, lam.toChainEdgeLabeling.mem_descentSet_iff,
    lam.toChainEdgeLabeling_labelSeq hm]

/-- The descent set of `m` under an edge labeling is a subset of `m.toFinset`. -/
theorem EdgeLabeling.descentSet_subset [DecidableEq P] (lam : EdgeLabeling P Λ) (m : List P) :
    lam.descentSet m ⊆ m.toFinset := lam.toChainEdgeLabeling.descentSet_subset m

/-- The bottom element `⊥` never belongs to `lam.descentSet m` for a chain `m` from `⊥`. -/
theorem EdgeLabeling.bot_notMem_descentSet (lam : EdgeLabeling P Λ)
    {b : P} {m : List P} (hm : IsSaturatedChain (⊥ : P) b m) :
    (⊥ : P) ∉ lam.descentSet m := lam.toChainEdgeLabeling.bot_notMem_descentSet hm

/-- The top element `⊤` never belongs to `lam.descentSet m` for a chain `m` to `⊤`. -/
theorem EdgeLabeling.top_notMem_descentSet (lam : EdgeLabeling P Λ)
    {a : P} {m : List P} (hm : IsSaturatedChain a (⊤ : P) m) :
    (⊤ : P) ∉ lam.descentSet m := lam.toChainEdgeLabeling.top_notMem_descentSet hm

/-- A saturated chain `m` from `⊥` has empty descent set iff its label sequence is ascending. -/
theorem EdgeLabeling.descentSet_eq_empty_iff_isAscendingLabels (lam : EdgeLabeling P Λ)
    {b : P} {m : List P} (hm : IsSaturatedChain (⊥ : P) b m) :
    lam.descentSet m = ∅ ↔ IsAscendingLabels (lam.labelSeq m) := by
  rw [descentSet_def, lam.toChainEdgeLabeling.descentSet_eq_empty_iff_isAscendingLabels,
    lam.toChainEdgeLabeling_labelSeq hm]

/-- For a maximal chain `m`, `lam.descentSet m` equals the proper-part vertex set of `m` iff
`lam.labelSeq m` is descending. -/
theorem EdgeLabeling.descentSet_eq_properPartFinset_iff_isDescendingLabels
    [DecidableEq P] (lam : EdgeLabeling P Λ) {m : List P} (hm : IsMaximalChain m) :
    lam.descentSet m = hm.properPartFinset.map ProperPart.orderEmbedding.toEmbedding ↔
      IsDescendingLabels (lam.labelSeq m) := by
  rw [descentSet_def,
    lam.toChainEdgeLabeling.descentSet_eq_properPartFinset_iff_isDescendingLabels hm,
    lam.toChainEdgeLabeling_labelSeq hm]

end DescentSets

/-! ### Structural Lemmas for Rooted Descent Lists -/

section RootedDescentStructure

variable {P Λ : Type*} [PartialOrder P] [BoundedOrder P] [PartialOrder Λ]

/-- Every element in `lam.rootedDescentList r c` lies strictly between the endpoints of `c` and
belongs to `c`. -/
theorem ChainEdgeLabeling.mem_rootedDescentList_lt (lam : ChainEdgeLabeling P Λ)
    {x y : P} {r c : List P} (hc : IsSaturatedChain x y c)
    {z : P} (hz : z ∈ lam.rootedDescentList r c) : x < z ∧ z < y ∧ z ∈ c := by
  obtain ⟨i, hi1, hm, _, _, rfl, _⟩ := (lam.mem_rootedDescentList_iff_getElem r c z).mp hz
  have hpair := List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hc.strictMono)
  have hlt1 := hpair 0 i (by omega) (by omega) (by omega)
  have hlt2 := hpair i (c.length - 1) (by omega) (by omega) (by omega)
  rw [isSaturatedChain_getElem_zero hc (by omega)] at hlt1
  rw [isSaturatedChain_getElem_last hc (by omega)] at hlt2
  exact ⟨hlt1, hlt2, List.getElem_mem (by omega)⟩

/-- If `lam.rootedLabelSeq r c` is ascending, then `lam.rootedDescentList r c` is empty. -/
theorem ChainEdgeLabeling.rootedDescentList_eq_nil_of_isAscendingLabels
    (lam : ChainEdgeLabeling P Λ) {r c : List P}
    (hasc : IsAscendingLabels (lam.rootedLabelSeq r c)) :
    lam.rootedDescentList r c = [] := by
  rcases h : lam.rootedDescentList r c with _ | ⟨z, rest⟩
  · rfl
  · have hz : z ∈ lam.rootedDescentList r c := h ▸ List.mem_cons_self
    obtain ⟨i, hi1, _, hl1, hl2, _, hnot⟩ := (lam.mem_rootedDescentList_iff_getElem r c z).mp hz
    have hle := (List.isChain_iff_getElem.mp hasc) (i - 1) (by omega)
    have heq : (lam.rootedLabelSeq r c)[i - 1 + 1]'(by omega) = (lam.rootedLabelSeq r c)[i] := by
      congr 1; omega
    exact absurd (heq ▸ hle) hnot

/-- If `lam.rootedDescentList r c` is empty for saturated chains `r` and `c`, then
`lam.rootedLabelSeq r c` is ascending. -/
theorem ChainEdgeLabeling.isAscendingLabels_of_rootedDescentList_eq_nil
    (lam : ChainEdgeLabeling P Λ) {x y : P} {r c : List P}
    (hr : IsSaturatedChain (⊥ : P) x r) (hc : IsSaturatedChain x y c)
    (hdl : lam.rootedDescentList r c = []) :
    IsAscendingLabels (lam.rootedLabelSeq r c) := by
  rw [isAscendingLabels_iff, List.isChain_iff_getElem]
  intro j hj
  have hmlen : j + 1 + 1 < c.length := by
    have := lam.length_rootedLabelSeq hr hc
    simp only [saturatedChainLength_def] at this hj ⊢; omega
  have hnot_mem : c[j + 1]'(by omega) ∉ lam.rootedDescentList r c := by rw [hdl]; simp
  rw [lam.mem_rootedDescentList_iff_getElem] at hnot_mem
  push Not at hnot_mem
  have hle := hnot_mem (j + 1) (by omega) hmlen (by omega) hj rfl
  have heq : (lam.rootedLabelSeq r c)[j + 1 - 1]'(by omega) = (lam.rootedLabelSeq r c)[j] := by
    congr 1
  rwa [heq] at hle

/-- Every descent of `saturatedChainConcat c₁ c₂` lies in the descents of `c₁`, equals the join
vertex `y`, or lies in the descents of `c₂` rooted at `saturatedChainConcat r c₁`. -/
theorem ChainEdgeLabeling.mem_rootedDescentList_concat (lam : ChainEdgeLabeling P Λ)
    {x y d : P} {r c₁ c₂ : List P}
    (hr : IsSaturatedChain (⊥ : P) x r) (h₁ : IsSaturatedChain x y c₁)
    (h₂ : IsSaturatedChain y d c₂) {z : P}
    (hz : z ∈ lam.rootedDescentList r (saturatedChainConcat c₁ c₂)) :
    z ∈ lam.rootedDescentList r c₁ ∨ z = y ∨
      z ∈ lam.rootedDescentList (saturatedChainConcat r c₁) c₂ := by
  induction c₁ generalizing x r with
  | nil => exact (h₁.ne_nil rfl).elim
  | cons u us ih =>
    cases us with
    | nil =>
      obtain rfl : u = x := Option.some.inj h₁.2.1
      have hvy_eq : u = y := isSaturatedChain_singleton.mp h₁; subst u
      cases c₂ with
      | nil => exact (h₂.ne_nil rfl).elim
      | cons w ws =>
        have hwy_eq : w = y := Option.some.inj h₂.2.1; subst w
        simp only [saturatedChainConcat_cons_right, List.singleton_append] at hz
        simp only [saturatedChainConcat_singleton_right]
        exact Or.inr (Or.inr hz)
    | cons v vs =>
      obtain rfl : u = x := Option.some.inj h₁.2.1
      obtain ⟨huv, hvy⟩ := isSaturatedChain_cons_cons.mp h₁
      have hr₁ := saturatedChainConcat_pair_isSaturated hr huv
      cases vs with
      | nil =>
        have hvy_eq : v = y := isSaturatedChain_singleton.mp hvy; subst v
        cases c₂ with
        | nil => exact (h₂.ne_nil rfl).elim
        | cons w ws =>
          have hwy_eq : w = y := Option.some.inj h₂.2.1; subst w
          cases ws with
          | nil =>
            simp only [saturatedChainConcat_singleton_right, rootedDescentList_pair,
              List.not_mem_nil] at hz
          | cons q qs =>
            obtain ⟨hyq, _⟩ := isSaturatedChain_cons_cons.mp h₂
            have hcat : saturatedChainConcat [u, y] (y :: q :: qs) = u :: y :: q :: qs := rfl
            rw [hcat, lam.rootedDescentList_cons_cons_cons qs hr huv hyq] at hz
            by_cases hdesc : ¬ lam ⟨r, ⟨(u, y), huv⟩, hr⟩ ≤
                lam ⟨saturatedChainConcat r [u, y], ⟨(y, q), hyq⟩, hr₁⟩
            · rw [@ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hdesc),
                List.mem_cons] at hz
              exact hz.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))
            · rw [@ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _
                (eq_false hdesc)] at hz
              exact Or.inr (Or.inr hz)
      | cons w ws =>
        obtain ⟨hvw, _⟩ := isSaturatedChain_cons_cons.mp hvy
        have hcat : saturatedChainConcat (u :: v :: w :: ws) c₂ =
            u :: v :: w :: (ws ++ c₂.tail) := rfl
        have hcat' : saturatedChainConcat (v :: w :: ws) c₂ = v :: w :: (ws ++ c₂.tail) := rfl
        rw [hcat, lam.rootedDescentList_cons_cons_cons (ws ++ c₂.tail) hr huv hvw] at hz
        rw [lam.rootedDescentList_cons_cons_cons ws hr huv hvw]
        set l₁ := lam ⟨r, ⟨(u, v), huv⟩, hr⟩
        set l₂ := lam ⟨saturatedChainConcat r [u, v], ⟨(v, w), hvw⟩, hr₁⟩
        have hsplit : ∀ hz' : z ∈ lam.rootedDescentList (saturatedChainConcat r [u, v])
            (saturatedChainConcat (v :: w :: ws) c₂),
            z ∈ lam.rootedDescentList (saturatedChainConcat r [u, v]) (v :: w :: ws) ∨ z = y ∨
              z ∈ lam.rootedDescentList (saturatedChainConcat r (u :: v :: w :: ws)) c₂ := by
          intro hz'
          rcases ih hr₁ hvy hz' with hz₁ | rfl | hz₂
          · exact Or.inl hz₁
          · exact Or.inr (Or.inl rfl)
          · rw [saturatedChainConcat_assoc (List.cons_ne_nil u [v])] at hz₂
            exact Or.inr (Or.inr hz₂)
        by_cases hdesc : ¬ l₁ ≤ l₂
        · rw [@ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hdesc),
            List.mem_cons] at hz ⊢
          rcases hz with rfl | hz'
          · exact Or.inl (Or.inl rfl)
          · rcases hsplit (hcat' ▸ hz') with hz₁ | rfl | hz₂
            · exact Or.inl (Or.inr hz₁)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr hz₂)
        · rw [@ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false hdesc)]
            at hz ⊢
          exact hsplit (hcat' ▸ hz)

/-- The initial prefix up to the first descent vertex `z` in `lam.rootedDescentList r c` has
ascending rooted label sequence. -/
theorem ChainEdgeLabeling.isAscendingLabels_init_of_rootedDescentList_cons
    (lam : ChainEdgeLabeling P Λ) {x y z : P} {r c restDesc : List P}
    (hr : IsSaturatedChain (⊥ : P) x r) (hc : IsSaturatedChain x y c)
    (hdl : lam.rootedDescentList r c = z :: restDesc) :
    z ∈ c ∧ IsAscendingLabels (lam.rootedLabelSeq r (saturatedChainInit c z)) := by
  induction c generalizing x r restDesc with
  | nil => simp at hdl
  | cons a l ih =>
    cases l with
    | nil => simp at hdl
    | cons b l' =>
      cases l' with
      | nil => simp at hdl
      | cons d rest =>
        obtain rfl : x = a := (Option.some.inj hc.2.1).symm
        obtain ⟨hxb, hby⟩ := isSaturatedChain_cons_cons.mp hc
        obtain ⟨hbd, hdy⟩ := isSaturatedChain_cons_cons.mp hby
        have hr₁ := saturatedChainConcat_pair_isSaturated hr hxb
        rw [lam.rootedDescentList_cons_cons_cons rest hr hxb hbd] at hdl
        set l₁ := lam ⟨r, ⟨(x, b), hxb⟩, hr⟩
        set l₂ := lam ⟨saturatedChainConcat r [x, b], ⟨(b, d), hbd⟩, hr₁⟩
        by_cases hdesc : ¬ l₁ ≤ l₂
        · rw [@ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true hdesc)] at hdl
          injection hdl with hbz _; subst hbz
          refine ⟨by simp, ?_⟩
          have hinit : saturatedChainInit (x :: b :: d :: rest) b = [x, b] := by
            classical
            have hnil : (d :: rest).filter (fun w ↦ decide (w ≤ b)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro w hw; rw [decide_eq_true_iff]
              rcases List.mem_cons.mp hw with rfl | hw'
              · exact hbd.lt.not_ge
              · exact (hbd.lt.trans ((List.pairwise_cons.mp
                  (List.isChain_iff_pairwise.mp hdy.strictMono)).1 w hw')).not_ge
            simp [saturatedChainInit_eq_filter, hxb.le, hnil]
          rw [hinit, lam.rootedLabelSeq_cons_cons [] hr hxb]
          exact isAscendingLabels_singleton l₁
        · rw [@ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false hdesc)]
            at hdl
          have hle₁₂ : l₁ ≤ l₂ := not_not.mp hdesc
          obtain ⟨hz_mem, hasc_tail⟩ := ih hr₁ hby hdl
          refine ⟨List.mem_cons_of_mem x hz_mem, ?_⟩
          have hbz_lt : b < z := (lam.mem_rootedDescentList_lt hby (hdl ▸ List.mem_cons_self)).1
          have hdz_le : d ≤ z := by
            rcases List.mem_cons.mp hz_mem with rfl | hz'
            · exact absurd hbz_lt (lt_irrefl _)
            · rcases List.mem_cons.mp hz' with rfl | hz''
              · exact le_rfl
              · exact ((List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hdy.strictMono)).1
                  z hz'').le
          classical
          have hinit_sub : saturatedChainInit (b :: d :: rest) z =
              b :: d :: rest.filter (fun w ↦ decide (w ≤ z)) := by
            simp [saturatedChainInit_eq_filter, hbz_lt.le, hdz_le]
          have hinit_full : saturatedChainInit (x :: b :: d :: rest) z =
              x :: b :: d :: rest.filter (fun w ↦ decide (w ≤ z)) := by
            simp [saturatedChainInit_eq_filter, hxb.le.trans hbz_lt.le, hbz_lt.le, hdz_le]
          rw [hinit_sub] at hasc_tail
          rw [hinit_full, lam.rootedLabelSeq_cons_cons _ hr hxb]
          rw [lam.rootedLabelSeq_cons_cons _ hr₁ hbd] at hasc_tail ⊢
          exact isAscendingLabels_cons_cons.mpr ⟨hle₁₂, hasc_tail⟩

end RootedDescentStructure

/-! ### Diamond-Lattice Descent Set Witness -/

section DiamondWitness

/-- Concrete positive and negative descent witnesses on `Finset (Fin 2)` under
`bool2StandardEdgeLabeling`: `[∅, {0}, {0, 1}]` has empty descent set and ascending labels, while
`[∅, {1}, {0, 1}]` has descent set `{{1}}` and descending labels. -/
theorem witness_bool2_descentSet :
    let c₀ : List (Finset (Fin 2)) := [∅, {0}, {0, 1}]
    let c₁ : List (Finset (Fin 2)) := [∅, {1}, {0, 1}]
    IsMaximalChain c₀ ∧ IsMaximalChain c₁ ∧
    bool2StandardEdgeLabeling.descentSet c₀ = ∅ ∧
    bool2StandardEdgeLabeling.descentSet c₁ = {{1}} ∧
    IsAscendingLabels (bool2StandardEdgeLabeling.labelSeq c₀) ∧
    IsDescendingLabels (bool2StandardEdgeLabeling.labelSeq c₁) := by
  have hbot : (⊥ : Finset (Fin 2)) = ∅ := Finset.bot_eq_empty
  have htop : (⊤ : Finset (Fin 2)) = {0, 1} := by rw [Finset.top_eq_univ]; decide
  have hc₀_sat : IsSaturatedChain (⊥ : Finset (Fin 2)) {0, 1} [∅, {0}, {0, 1}] := by
    rw [hbot]; exact isSaturatedChain_cons_cons.mpr
      ⟨bool2_cov0, isSaturatedChain_cons_cons.mpr ⟨bool2_cov01, isSaturatedChain_singleton.mpr rfl⟩⟩
  have hc₁_sat : IsSaturatedChain (⊥ : Finset (Fin 2)) {0, 1} [∅, {1}, {0, 1}] := by
    rw [hbot]; exact isSaturatedChain_cons_cons.mpr
      ⟨bool2_cov1, isSaturatedChain_cons_cons.mpr ⟨bool2_cov10, isSaturatedChain_singleton.mpr rfl⟩⟩
  have hw₀ : bool2StandardEdgeLabeling.labelSeq [∅, {0}, {0, 1}] = [(0 : Fin 2), 1] := by
    rw [bool2StandardEdgeLabeling.labelSeq_cons_cons [{0, 1}] bool2_cov0,
      bool2StandardEdgeLabeling.labelSeq_cons_cons [] bool2_cov01]; rfl
  have hw₁ : bool2StandardEdgeLabeling.labelSeq [∅, {1}, {0, 1}] = [(1 : Fin 2), 0] := by
    rw [bool2StandardEdgeLabeling.labelSeq_cons_cons [{0, 1}] bool2_cov1,
      bool2StandardEdgeLabeling.labelSeq_cons_cons [] bool2_cov10]; rfl
  have hasc₀ : IsAscendingLabels (bool2StandardEdgeLabeling.labelSeq [∅, {0}, {0, 1}]) := by
    rw [hw₀, isAscendingLabels_cons_cons]; exact ⟨by decide, isAscendingLabels_singleton 1⟩
  have hdesc₁ : IsDescendingLabels (bool2StandardEdgeLabeling.labelSeq [∅, {1}, {0, 1}]) := by
    rw [hw₁, isDescendingLabels_cons_cons]; exact ⟨by decide, isDescendingLabels_singleton 0⟩
  have hd₁ : bool2StandardEdgeLabeling.descentSet [∅, {1}, {0, 1}] = {{1}} := by
    ext x
    rw [bool2StandardEdgeLabeling.mem_descentSet_iff hc₁_sat, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi1, hmlen, _, _, rfl, _⟩
      have hi : i = 1 := by simp only [List.length_cons, List.length_nil] at hmlen; omega
      subst hi; rfl
    · rintro rfl
      refine ⟨1, le_rfl, by simp, by simp [hw₁], by simp [hw₁], rfl, by simp [hw₁]⟩
  refine ⟨by rwa [isMaximalChain_def, htop], by rwa [isMaximalChain_def, htop],
    (bool2StandardEdgeLabeling.descentSet_eq_empty_iff_isAscendingLabels hc₀_sat).mpr hasc₀,
    hd₁, hasc₀, hdesc₁⟩

end DiamondWitness

end Order
