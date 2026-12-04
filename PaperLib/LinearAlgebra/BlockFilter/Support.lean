module

public import PaperLib.LinearAlgebra.BlockFilter.Basic
public import PaperLib.Order.Filter.OrderedUnion.Basic

/-!
# Support Projection from Vector-Space Block Sequences to $\mathrm{FIN}^{[\infty]}$

This module formalizes the coordinate-support projection from vector-space block sequences
(`LinearAlgebra.BlockSeq e`) and prefixes (`LinearAlgebra.BlockPrefix e`) over an arbitrary field
`F` and `F`-vector space `E` with an `ℕ`-indexed basis `e : Module.Basis ℕ F E` to finite-subset
block sequences (`PaperLib.Order.FinBlockSeq`) and prefixes (`PaperLib.Order.FinBlockPrefix`):

1. **Support elements (`suppFinNat`, `suppFinNatOfNeZero`)**: maps a nonzero vector
   `v : {w : E // w ≠ 0}` to `⟨supp e v.1, ...⟩ : PaperLib.Order.FinNat`, preserving nonzero scalar
   multiplication and negation.
2. **Support maps (`BlockPrefix.suppPrefix`, `BlockSeq.suppSeq`)**: entrywise coordinate-support
   maps `x ↦ x.toList.map (supp e)` and `X ↦ (n ↦ supp e (X n))`, commuting with `basisSeq`,
   `take`, `tailAfter`, and `tailAfterPrefix`.
3. **Span, order, continuity, and measurability**: exact span image characterization
   `BlockSeq.suppSeq_span_eq`, monotonicity under `≤` (`BlockSeq.le_imp_suppSeq_le`) and
   `leStar` (`BlockSeq.leStar_imp_suppSeq_leStar`), continuity (`BlockSeq.continuous_suppSeq`),
   and Borel measurability (`BlockSeq.measurable_suppSeq`) for arbitrary fields `F`.
4. **Support projection lifting (`BlockSeq.exists_le_and_suppSeq_eq`,
   `BlockSeq.exists_leStar_and_suppSeq_eq`)**: forcing-projection lifting lemma showing that both
   `≤`-subordinate and `leStar`-subordinate sequences in `PaperLib.Order.FinBlockSeq` lift to
   `BlockSeq e`.
5. **Concrete witnesses on `ℕ →₀ ℚ`**: positive lifting witnesses for
   `PaperLib.Order.FinBlockSeq.evens` and `PaperLib.Order.FinBlockSeq.pairSum`, a positive `leStar`
   lifting witness along shrinking tails, and a negative non-lifting witness when
   `¬ (A ≤ X.suppSeq)`.

## Main declarations

- `LinearAlgebra.suppFinNat`, `LinearAlgebra.suppFinNatOfNeZero`,
  `LinearAlgebra.suppFinNat_smul`, `LinearAlgebra.suppFinNat_basis`
- `LinearAlgebra.BlockPrefix.suppPrefix`, `LinearAlgebra.BlockPrefix.suppPrefix_empty`,
  `LinearAlgebra.BlockPrefix.suppPrefix_singleton`, `LinearAlgebra.BlockPrefix.suppPrefix_length`,
  `LinearAlgebra.BlockPrefix.IsPrefixOf.suppPrefix`
- `LinearAlgebra.BlockSeq.suppSeq`, `LinearAlgebra.BlockSeq.suppSeq_apply`,
  `LinearAlgebra.BlockSeq.suppSeq_blockFinNat`, `LinearAlgebra.BlockSeq.suppSeq_basisSeq`,
  `LinearAlgebra.BlockSeq.suppSeq_take`, `LinearAlgebra.BlockSeq.suppSeq_tailAfter`,
  `LinearAlgebra.BlockSeq.suppSeq_tailAfterPrefix`
- `LinearAlgebra.BlockSeq.suppSeq_span_eq`, `LinearAlgebra.BlockSeq.suppSeq_span_eq_image`,
  `LinearAlgebra.BlockSeq.le_imp_suppSeq_le`,
  `LinearAlgebra.BlockSeq.leStar_imp_suppSeq_leStar`,
  `LinearAlgebra.BlockSeq.leStar_iff_eventually_mem_span`
- `LinearAlgebra.BlockSeq.continuous_suppSeq`, `LinearAlgebra.BlockSeq.measurable_suppSeq`
- `LinearAlgebra.BlockSeq.exists_le_and_suppSeq_eq`,
  `LinearAlgebra.BlockSeq.exists_leStar_and_suppSeq_eq`
- `LinearAlgebra.exists_lift_evens_and_pairSum_rat_witness`,
  `LinearAlgebra.exists_lift_leStar_evens_tailAfter_rat_witness`,
  `LinearAlgebra.not_exists_le_and_suppSeq_eq_rat_witness`
-/

@[expose] public section

namespace LinearAlgebra

/-! ### 1. Nonempty finite supports in `PaperLib.Order.FinNat` -/

section SupportFinNat

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- The coordinate support of a nonzero vector `v : {w : E // w ≠ 0}` with respect to `e`,
viewed as an element of `PaperLib.Order.FinNat`. -/
def suppFinNat (e : Module.Basis ℕ F E) (v : {w : E // w ≠ 0}) : PaperLib.Order.FinNat :=
  ⟨supp e v.1, supp_nonempty_iff.mpr v.2⟩

lemma suppFinNat_def (e : Module.Basis ℕ F E) (v : {w : E // w ≠ 0}) :
    suppFinNat e v = ⟨supp e v.1, supp_nonempty_iff.mpr v.2⟩ := rfl

@[simp, grind =]
lemma coe_suppFinNat (e : Module.Basis ℕ F E) (v : {w : E // w ≠ 0}) :
    (suppFinNat e v).1 = supp e v.1 := rfl

/-- Helper constructing the `PaperLib.Order.FinNat` coordinate support of `v : E` from a proof
`hv : v ≠ 0`. -/
def suppFinNatOfNeZero (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) : PaperLib.Order.FinNat :=
  suppFinNat e ⟨v, hv⟩

lemma suppFinNatOfNeZero_def (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) :
    suppFinNatOfNeZero e v hv = suppFinNat e ⟨v, hv⟩ := rfl

@[simp, grind =]
lemma coe_suppFinNatOfNeZero (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) :
    (suppFinNatOfNeZero e v hv).1 = supp e v := rfl

lemma suppFinNat_eq_iff (e : Module.Basis ℕ F E) {v : {w : E // w ≠
    0}} {s : PaperLib.Order.FinNat} :
    suppFinNat e v = s ↔ supp e v.1 = s.1 := Subtype.ext_iff

/-- Scaling by a nonzero scalar preserves `suppFinNat`. -/
@[simp, grind =]
lemma suppFinNat_smul (e : Module.Basis ℕ F E) {c : F} (hc : c ≠ 0) (v : {w : E // w ≠ 0}) :
    suppFinNat e ⟨c • v.1, smul_ne_zero hc v.2⟩ = suppFinNat e v :=
  Subtype.ext (supp_smul e hc v.1)

@[simp, grind =]
lemma suppFinNat_neg (e : Module.Basis ℕ F E) (v : {w : E // w ≠ 0}) :
    suppFinNat e ⟨-v.1, neg_ne_zero.mpr v.2⟩ = suppFinNat e v :=
  Subtype.ext (supp_neg e v.1)

/-- The `PaperLib.Order.FinNat` support of the `n`-th basis vector `e n` is `{n}`. -/
@[simp, grind =]
lemma suppFinNat_basis (e : Module.Basis ℕ F E) (n : ℕ) :
    suppFinNat e ⟨e n, basis_ne_zero e n⟩ = PaperLib.Order.FinNat.singleton n :=
  Subtype.ext (supp_basis e n)

lemma min_suppFinNat (e : Module.Basis ℕ F E) {v : E} (hv : v ≠ 0) :
    (suppFinNat e ⟨v, hv⟩).min = suppMin e v hv := rfl

lemma max_suppFinNat (e : Module.Basis ℕ F E) {v : E} (hv : v ≠ 0) :
    (suppFinNat e ⟨v, hv⟩).max = suppMax e v hv := rfl

end SupportFinNat

/-! ### 2. Support maps on `BlockPrefix` and `BlockSeq` -/

section SupportMaps

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

lemma isFinBlockList_map_supp {e : Module.Basis ℕ F E} {l : List E}
    (hl : IsBlockList e l) : PaperLib.Order.IsFinBlockList (l.map (supp e)) := by
  rw [PaperLib.Order.isFinBlockList_iff]
  refine ⟨fun a ha ↦ ?_, fun i hi x hx y hy ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact supp_nonempty_iff.mpr (hl.ne_zero_of_mem hv)
  · rw [List.length_map] at hi
    rw [List.getElem_map] at hx hy
    exact (isBlockList_iff.mp hl).2 i hi x hx y hy

namespace BlockPrefix

variable {e : Module.Basis ℕ F E}

/-- The finite support prefix `x.toList.map (LinearAlgebra.supp e)` in
`PaperLib.Order.FinBlockPrefix` associated to `x : BlockPrefix e`. -/
def suppPrefix (x : BlockPrefix e) : PaperLib.Order.FinBlockPrefix where
  toList := x.toList.map (LinearAlgebra.supp e)
  isFinBlockList' := isFinBlockList_map_supp x.isBlockList

lemma suppPrefix_def (x : BlockPrefix e) :
    x.suppPrefix =
      ⟨x.toList.map (LinearAlgebra.supp e), isFinBlockList_map_supp x.isBlockList⟩ := rfl

@[simp, grind =]
lemma toList_suppPrefix (x : BlockPrefix e) :
    x.suppPrefix.toList = x.toList.map (LinearAlgebra.supp e) := rfl

@[simp, grind =]
lemma suppPrefix_empty (e : Module.Basis ℕ F E) :
    (BlockPrefix.empty e).suppPrefix = PaperLib.Order.FinBlockPrefix.empty := by
  ext1
  simp

@[simp, grind =]
lemma suppPrefix_singleton (e : Module.Basis ℕ F E) (v : E) (hv : v ≠ 0) :
    (BlockPrefix.singleton e v hv).suppPrefix =
      PaperLib.Order.FinBlockPrefix.singleton (suppFinNat e ⟨v, hv⟩) := by
  ext1
  simp

@[simp, grind =]
lemma suppPrefix_length (x : BlockPrefix e) : x.suppPrefix.length = x.length := by
  rw [PaperLib.Order.FinBlockPrefix.length_def, BlockPrefix.length_def, toList_suppPrefix,
    List.length_map]

@[simp, grind =]
lemma getElem_suppPrefix (x : BlockPrefix e) (i : ℕ) (hi : i < x.suppPrefix.length) :
    x.suppPrefix[i] =
      LinearAlgebra.supp e (x.toList[i]'(BlockPrefix.length_def x ▸ x.suppPrefix_length ▸ hi)) := by
  simp [PaperLib.Order.FinBlockPrefix.getElem_eq_getElem_toList]

end BlockPrefix

namespace BlockSeq

variable {e : Module.Basis ℕ F E}

/-- The support block sequence `n ↦ supp e (X n)` in `PaperLib.Order.FinBlockSeq` associated to
`X : BlockSeq e`. -/
def suppSeq (X : BlockSeq e) : PaperLib.Order.FinBlockSeq where
  toFun n := supp e (X n)
  isFinBlockSeq' :=
    ⟨X.supp_nonempty, fun n a ha b hb ↦ (isBlockSeq_iff.mp X.isBlockSeq).2 n a ha b hb⟩

lemma suppSeq_def (X : BlockSeq e) :
    X.suppSeq = ⟨fun n ↦ supp e (X n), X.suppSeq.isFinBlockSeq'⟩ := rfl

@[simp, grind =]
lemma suppSeq_apply (X : BlockSeq e) (n : ℕ) : X.suppSeq n = supp e (X n) := rfl

@[simp, grind =]
lemma suppSeq_blockFinNat (X : BlockSeq e) (n : ℕ) :
    X.suppSeq.blockFinNat n = suppFinNat e ⟨X n, X.ne_zero n⟩ := rfl

lemma suppSeq_minAt (X : BlockSeq e) (n : ℕ) :
    X.suppSeq.minAt n = suppMin e (X n) (X.ne_zero n) := rfl

lemma suppSeq_maxAt (X : BlockSeq e) (n : ℕ) :
    X.suppSeq.maxAt n = suppMax e (X n) (X.ne_zero n) := rfl

/-- The support sequence of `BlockSeq.basisSeq e` is `PaperLib.Order.FinBlockSeq.singletons`. -/
@[simp, grind =]
lemma suppSeq_basisSeq (e : Module.Basis ℕ F E) :
    (basisSeq e).suppSeq = PaperLib.Order.FinBlockSeq.singletons := by
  ext n x
  simp

@[simp, grind =]
lemma suppSeq_take (X : BlockSeq e) (k : ℕ) :
    (X.take k).suppPrefix = X.suppSeq.take k := by
  ext1
  simp
  rfl

lemma tailAfterIndex_eq_suppSeq_tailIndex (X : BlockSeq e) (n : ℕ) :
    X.tailAfterIndex n = X.suppSeq.tailIndex n := by
  have hiff : ∀ k : ℕ, X.tailAfterIndex n ≤ k ↔ X.suppSeq.tailIndex n ≤ k := fun k ↦ by
    rw [X.tailAfterIndex_le_iff, PaperLib.Order.FinBlockSeq.tailIndex_le_iff, suppSeq_minAt,
      lt_suppMin_iff]
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

@[simp, grind =]
lemma suppSeq_tailAfter (X : BlockSeq e) (n : ℕ) :
    (X.tailAfter n).suppSeq = X.suppSeq.tailAfter n := by
  refine DFunLike.ext _ _ fun k ↦ ?_
  rw [suppSeq_apply, BlockSeq.tailAfter_apply, PaperLib.Order.FinBlockSeq.tailAfter_apply,
    suppSeq_apply,
    X.tailAfterIndex_eq_suppSeq_tailIndex n]

private lemma max'_supp_eq_max'_getLast {x : BlockPrefix e} (hne : x.toList ≠ [])
    (hne' : x.suppPrefix.toList ≠ []) :
    x.supp.max' (BlockPrefix.supp_nonempty_iff.mpr hne) =
      (x.suppPrefix.toList.getLast hne').max'
        (x.suppPrefix.isFinBlockList.1 _ (List.getLast_mem hne')) := by
  have hgetLast : x.suppPrefix.toList.getLast hne' = supp e (x.toList.getLast hne) := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [BlockPrefix.toList_suppPrefix, List.length_map, List.getElem_map]
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le _ _ _ fun a ha ↦ ?_
    obtain ⟨w, hw, haw⟩ := BlockPrefix.mem_supp_iff.mp ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have hlen : 0 < x.toList.length := List.length_pos_iff.mpr hne
    have hlast_eq : x.toList.getLast hne = x.toList[x.toList.length - 1] :=
      List.getLast_eq_getElem hne
    have hmem_last :
        (x.suppPrefix.toList.getLast hne').max'
            (x.suppPrefix.isFinBlockList.1 _ (List.getLast_mem hne')) ∈
          supp e (x.toList[x.toList.length - 1]) := by
      rw [← hlast_eq, ← hgetLast]
      exact Finset.max'_mem _ _
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | heq
    · exact (x.isBlockList.lt_of_lt hlt (Nat.sub_lt hlen Nat.zero_lt_one) haw hmem_last).le
    · cases heq
      have haw' : a ∈ x.suppPrefix.toList.getLast hne' := by
        rw [hgetLast, hlast_eq]
        exact haw
      exact Finset.le_max' _ _ haw'
  · refine Finset.le_max' _ _ (BlockPrefix.mem_supp_iff.mpr ⟨x.toList.getLast hne,
      List.getLast_mem hne, ?_⟩)
    rw [← hgetLast]
    exact Finset.max'_mem _ _

@[simp, grind =]
lemma suppSeq_tailAfterPrefix (X : BlockSeq e) (x : BlockPrefix e) :
    (X.tailAfterPrefix x).suppSeq = X.suppSeq.tailAfterPrefix x.suppPrefix := by
  by_cases hne : x.toList = []
  · have hne' : x.suppPrefix.toList = [] := by simp [hne]
    have hnsupp : ¬ x.supp.Nonempty := by simp [BlockPrefix.supp_nonempty_iff, hne]
    rw [BlockSeq.tailAfterPrefix_def, PaperLib.Order.FinBlockSeq.tailAfterPrefix_def,
      dite_eq_right hnsupp, dite_eq_left hne']
  · have hsupp : x.supp.Nonempty := BlockPrefix.supp_nonempty_iff.mpr hne
    have hne' : x.suppPrefix.toList ≠ [] := by simpa using hne
    rw [BlockSeq.tailAfterPrefix_eq_tailAfter hsupp, PaperLib.Order.FinBlockSeq.tailAfterPrefix_def,
      dite_eq_right hne', suppSeq_tailAfter, max'_supp_eq_max'_getLast hne hne']

end BlockSeq

lemma BlockPrefix.IsPrefixOf.suppPrefix {e : Module.Basis ℕ F E} {x : BlockPrefix e}
    {X : BlockSeq e} (h : x.IsPrefixOf X) : x.suppPrefix.IsPrefixOf X.suppSeq := by
  rw [PaperLib.Order.FinBlockPrefix.isPrefixOf_iff, x.suppPrefix_length, ← X.suppSeq_take,
    BlockPrefix.isPrefixOf_iff_take_eq.mp h]

end SupportMaps

/-! ### 3. Span, order, continuity, and measurability of `suppSeq` -/

section SpanOrderTopology

open scoped Topology

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

namespace BlockSeq

variable {e : Module.Basis ℕ F E}

/-- The span of `X.suppSeq` in `PaperLib.Order.FinNat` equals the set of supports of nonzero
vectors in `X.span`. -/
theorem suppSeq_span_eq (X : BlockSeq e) :
    X.suppSeq.span = {s : PaperLib.Order.FinNat | ∃ v ∈ X.span, supp e v = s.1} := by
  ext s
  simp only [PaperLib.Order.FinBlockSeq.mem_span_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨I, hIne, hs⟩
    refine ⟨∑ i ∈ I, (1 : F) • X i, X.sum_mem_span hIne (fun _ _ ↦ one_ne_zero), ?_⟩
    rw [X.supp_sum_eq_biUnion (fun _ _ ↦ one_ne_zero), hs]
    exact Finset.biUnion_congr rfl fun i _ ↦ (suppSeq_apply X i).symm
  · rintro ⟨v, hv, hvs⟩
    obtain ⟨I, c, hIne, hc, rfl⟩ := X.mem_span_iff_exists.mp hv
    refine ⟨I, hIne, ?_⟩
    rw [← hvs, X.supp_sum_eq_biUnion hc]
    exact Finset.biUnion_congr rfl fun i _ ↦ suppSeq_apply X i

lemma mem_suppSeq_span_iff {X : BlockSeq e} {s : PaperLib.Order.FinNat} :
    s ∈ X.suppSeq.span ↔ ∃ v ∈ X.span, supp e v = s.1 := by
  rw [suppSeq_span_eq, Set.mem_ofPred_eq]

/-- Equivalent image form of `BlockSeq.suppSeq_span_eq` via `suppFinNat e`. -/
theorem suppSeq_span_eq_image (X : BlockSeq e) :
    X.suppSeq.span = suppFinNat e '' {v : {w : E // w ≠ 0} | v.1 ∈ X.span} := by
  ext s
  rw [mem_suppSeq_span_iff, Set.mem_image]
  constructor
  · rintro ⟨v, hv, hvs⟩
    exact ⟨⟨v, (X.mem_span_iff.mp hv).2⟩, hv, Subtype.ext hvs⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.1, hv, rfl⟩

/-- Span inclusion `X ≤ Y` on `BlockSeq e` projects to `X.suppSeq ≤ Y.suppSeq` in
`PaperLib.Order.FinBlockSeq`. -/
theorem le_imp_suppSeq_le {X Y : BlockSeq e} (h : X ≤ Y) : X.suppSeq ≤ Y.suppSeq := by
  rw [PaperLib.Order.FinBlockSeq.le_iff_span_subset]
  intro s hs
  rw [mem_suppSeq_span_iff] at hs ⊢
  obtain ⟨v, hv, hvs⟩ := hs
  exact ⟨v, (BlockSeq.le_iff_span_subset.mp h) hv, hvs⟩

/-- `X.leStar Y` holds iff all sufficiently large entries of `X` lie in `Y.span`. -/
theorem leStar_iff_eventually_mem_span {X Y : BlockSeq e} :
    X.leStar Y ↔ ∃ N : ℕ, ∀ k ≥ N, X k ∈ Y.span := by
  refine ⟨fun h ↦ ?_, fun ⟨N, hN⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := BlockSeq.leStar_iff.mp h
    refine ⟨X.tailAfterIndex n, fun k hk ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    simpa [BlockSeq.tailAfter_apply] using (BlockSeq.le_iff_forall_mem_span.mp hn) j
  · let M : ℕ := suppMax e (X N) (X.ne_zero N)
    refine BlockSeq.leStar_iff.mpr ⟨M, BlockSeq.le_iff_forall_mem_span.mpr fun j ↦ hN _ ?_⟩
    have hgt : N < X.tailAfterIndex M := by
      by_contra hle
      have hle' : X.tailAfterIndex M ≤ N := not_lt.mp hle
      obtain ⟨a, ha⟩ := X.supp_nonempty (X.tailAfterIndex M)
      have hMa : M < a := (X.tailAfterIndex_le_iff M _).mp le_rfl a ha
      rcases hle'.eq_or_lt with heq | hlt
      · have haN : a ∈ supp e (X N) := heq ▸ ha
        exact (le_suppMax e (X.ne_zero N) haN).not_gt hMa
      · have hlt' : a < M := X.lt_of_lt hlt ha (suppMax_mem e (X.ne_zero N))
        exact hlt'.not_gt hMa
    omega

/-- Almost-inclusion `X.leStar Y` on `BlockSeq e` projects to `X.suppSeq.leStar Y.suppSeq` in
`PaperLib.Order.FinBlockSeq`. -/
theorem leStar_imp_suppSeq_leStar {X Y : BlockSeq e} (h : X.leStar Y) :
    X.suppSeq.leStar Y.suppSeq := by
  obtain ⟨n, hn⟩ := BlockSeq.leStar_iff.mp h
  exact PaperLib.Order.FinBlockSeq.leStar_iff.mpr ⟨n,
    (X.suppSeq_tailAfter n) ▸ le_imp_suppSeq_le hn⟩

/-- The support projection `BlockSeq.suppSeq : BlockSeq e → PaperLib.Order.FinBlockSeq` is
continuous for every field `F`. -/
@[continuity, fun_prop]
theorem continuous_suppSeq : Continuous (suppSeq (e := e)) := by
  rw [continuous_iff_continuousAt]
  intro X U hU
  obtain ⟨k, hk⟩ := PaperLib.Order.FinBlockSeq.mem_nhds_iff_cylinder.mp hU
  change suppSeq ⁻¹' U ∈ 𝓝 X
  refine Filter.mem_of_superset ((X.take k).isOpen_cylinder.mem_nhds (X.take_isPrefixOf k)) ?_
  intro Y hY
  apply hk
  rw [PaperLib.Order.FinBlockSeq.mem_cylinder_iff, ← X.suppSeq_take]
  exact (BlockPrefix.mem_cylinder_iff.mp hY).suppPrefix

/-- The support projection `BlockSeq.suppSeq : BlockSeq e → PaperLib.Order.FinBlockSeq` is Borel
measurable for every field `F`. -/
@[fun_prop]
theorem measurable_suppSeq : Measurable (suppSeq (e := e)) :=
  continuous_suppSeq.measurable

end BlockSeq

lemma BlockPrefix.leSeq.suppPrefix_leSeq {e : Module.Basis ℕ F E} {x : BlockPrefix e}
    {X : BlockSeq e} (h : x.leSeq X) : x.suppPrefix.leSeq X.suppSeq := by
  rw [PaperLib.Order.FinBlockPrefix.leSeq_iff]
  intro i hi
  rw [BlockSeq.mem_suppSeq_span_iff]
  have hi' : i < x.toList.length := BlockPrefix.length_def x ▸ x.suppPrefix_length ▸ hi
  refine ⟨x.toList[i], (BlockPrefix.leSeq_iff.mp h) _ (List.getElem_mem hi'), ?_⟩
  simp

end SpanOrderTopology

/-! ### 4. Support projection lifting lemma -/

section SupportProjection

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

namespace BlockSeq

variable {e : Module.Basis ℕ F E}

/-- Support projection lifting along `≤`: if `A ≤ X.suppSeq`, then there exists `Y ≤ X` in
`BlockSeq e` with `Y.suppSeq = A`. -/
theorem exists_le_and_suppSeq_eq {X : BlockSeq e} {A : PaperLib.Order.FinBlockSeq} (hA : A ≤
    X.suppSeq) :
    ∃ Y : BlockSeq e, Y ≤ X ∧ Y.suppSeq = A := by
  classical
  have hmem : ∀ k : ℕ, ∃ v ∈ X.span, supp e v = A k := fun k ↦ by
    have hk : A.blockFinNat k ∈ X.suppSeq.span :=
      (PaperLib.Order.FinBlockSeq.le_iff_forall_mem_span.mp hA) k
    simpa only [PaperLib.Order.FinBlockSeq.coe_blockFinNat] using mem_suppSeq_span_iff.mp hk
  let Yfn : ℕ → E := fun k ↦ Classical.choose (hmem k)
  have hY_span : ∀ k : ℕ, Yfn k ∈ X.span := fun k ↦ (Classical.choose_spec (hmem k)).1
  have hY_supp : ∀ k : ℕ, supp e (Yfn k) = A k := fun k ↦ (Classical.choose_spec (hmem k)).2
  have hY_block : IsBlockSeq e Yfn := by
    rw [isBlockSeq_iff]
    refine ⟨fun k ↦ (X.mem_span_iff.mp (hY_span k)).2, fun k a ha b hb ↦ ?_⟩
    rw [hY_supp k] at ha
    rw [hY_supp (k + 1)] at hb
    exact (PaperLib.Order.isFinBlockSeq_iff.mp A.isFinBlockSeq).2 k a ha b hb
  refine ⟨⟨Yfn, hY_block⟩, le_iff_forall_mem_span.mpr fun k ↦ hY_span k, ?_⟩
  ext k x
  simp [hY_supp k]

private def lastIndexLt (idx : ℕ → ℕ) (k : ℕ) : ℕ :=
  if hk : idx 0 < k then
    ((Finset.range k).filter (fun r ↦ idx r < k)).max'
      ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.zero_le (idx 0)) hk), hk⟩⟩
  else 0

private lemma lastIndexLt_lt {idx : ℕ → ℕ} {k : ℕ} (hk : idx 0 < k) :
    idx (lastIndexLt idx k) < k := by
  rw [lastIndexLt, dite_eq_left hk]
  exact (Finset.mem_filter.mp
    (Finset.max'_mem ((Finset.range k).filter (fun r ↦ idx r < k)) _)).2

private lemma le_lastIndexLt {idx : ℕ → ℕ} (hidx : StrictMono idx) {N k : ℕ}
    (hNk : idx N < k) : N ≤ lastIndexLt idx k := by
  have h0k : idx 0 < k := lt_of_le_of_lt (hidx.monotone (Nat.zero_le N)) hNk
  rw [lastIndexLt, dite_eq_left h0k]
  exact Finset.le_max' _ N
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt (hidx.id_le N) hNk), hNk⟩)

/-- Diagonal support projection lifting along `leStar`: if `(X n)` is `leStar`-decreasing in
`BlockSeq e` and `A.leStar (X n).suppSeq` for every `n`, then there exists `Y : BlockSeq e`
such that `Y.leStar (X n)` for every `n` and `Y.suppSeq = A`. -/
theorem exists_leStar_and_suppSeq_eq {X : ℕ → BlockSeq e} {A : PaperLib.Order.FinBlockSeq}
    (hX : ∀ n : ℕ, (X (n + 1)).leStar (X n)) (hA : ∀ n : ℕ, A.leStar (X n).suppSeq) :
    ∃ Y : BlockSeq e, (∀ n : ℕ, Y.leStar (X n)) ∧ Y.suppSeq = A := by
  classical
  let X' : ℕ → BlockSeq e := fun n ↦ match n with
    | 0 => basisSeq e
    | n + 1 => X n
  have hX'_step : ∀ n : ℕ, (X n).leStar (X' n) := fun n ↦ match n with
    | 0 => leStar_of_le (X 0).le_basisSeq
    | n + 1 => hX n
  let p₁ : ℕ → ℕ := fun n ↦ Classical.choose (PaperLib.Order.FinBlockSeq.leStar_iff.mp (hA n))
  let p₂ : ℕ → ℕ := fun n ↦ Classical.choose (leStar_iff.mp (hX'_step n))
  let idx : ℕ → ℕ :=
    Nat.rec (max (p₁ 0) (p₂ 0))
      (fun n prev ↦ max (prev + 1) (max (p₁ (n + 1)) (p₂ (n + 1))))
  have hidx_strictMono : StrictMono idx :=
    strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hp₁_le : ∀ n : ℕ, p₁ n ≤ idx n := fun n ↦ match n with
    | 0 => le_max_left _ _
    | n + 1 => (le_max_left _ _).trans (le_max_right _ _)
  have hp₂_le : ∀ n : ℕ, p₂ n ≤ idx n := fun n ↦ match n with
    | 0 => le_max_right _ _
    | n + 1 => (le_max_right _ _).trans (le_max_right _ _)
  let m : ℕ → ℕ := fun n ↦ A.maxAt (idx n)
  have hm_strictMono : StrictMono m := A.strictMono_maxAt.comp hidx_strictMono
  have hidx_le_m : ∀ n : ℕ, idx n ≤ m n := fun n ↦
    (A.le_minAt (idx n)).trans (A.minAt_le_maxAt (idx n))
  have hm_A : ∀ n : ℕ, A.tailAfter (m n) ≤ (X n).suppSeq := fun n ↦
    (A.tailAfter_antitone ((hp₁_le n).trans (hidx_le_m n))).trans
      (Classical.choose_spec (PaperLib.Order.FinBlockSeq.leStar_iff.mp (hA n)))
  have hm_X : ∀ n : ℕ, (X n).tailAfter (m n) ≤ X' n := fun n ↦
    ((X n).tailAfter_antitone ((hp₂_le n).trans (hidx_le_m n))).trans
      (Classical.choose_spec (leStar_iff.mp (hX'_step n)))
  have htail_le : ∀ N r : ℕ, N ≤ r → (X r).tailAfter (m r) ≤ X N := by
    intro N r hNr
    induction r, hNr using Nat.le_induction with
    | base => exact (X N).tailAfter_le (m N)
    | succ r _ ih =>
      intro v hv
      have hgt : ∀ a ∈ supp e v, m r < a := fun a ha ↦
        (hm_strictMono (Nat.lt_succ_self r)).trans
          ((((X (r + 1)).mem_span_tailAfter_iff (m (r + 1))).mp hv).2 a ha)
      exact ih (((X r).mem_span_tailAfter_iff (m r)).mpr ⟨hm_X (r + 1) hv, hgt⟩)
  have hy_spec : ∀ k : ℕ, ∃ v : E,
      v ≠ 0 ∧ supp e v = A k ∧
        (idx 0 < k → v ∈ ((X (lastIndexLt idx k)).tailAfter (m (lastIndexLt idx k))).span) := by
    intro k
    rcases lt_or_ge (idx 0) k with hk | hk
    · have hlt : idx (lastIndexLt idx k) < k := lastIndexLt_lt hk
      have hA_tail : A.blockFinNat k ∈ (A.tailAfter (m (lastIndexLt idx k))).span := by
        rw [PaperLib.Order.FinBlockSeq.mem_span_tailAfter_iff]
        refine ⟨A.blockFinNat_mem_span k, fun x hx ↦ ?_⟩
        exact (A.maxAt_lt_minAt hlt).trans_le (A.minAt_le hx)
      have hX_span : A.blockFinNat k ∈ (X (lastIndexLt idx k)).suppSeq.span :=
        hm_A (lastIndexLt idx k) hA_tail
      obtain ⟨v, hv_span, hv_supp⟩ := mem_suppSeq_span_iff.mp hX_span
      have hv_supp' : supp e v = A k := by simpa using hv_supp
      have hv_tail : v ∈ ((X (lastIndexLt idx k)).tailAfter (m (lastIndexLt idx k))).span := by
        rw [(X (lastIndexLt idx k)).mem_span_tailAfter_iff (m (lastIndexLt idx k))]
        refine ⟨hv_span, fun a ha ↦ ?_⟩
        rw [hv_supp'] at ha
        exact (A.maxAt_lt_minAt hlt).trans_le (A.minAt_le ha)
      exact ⟨v, (mem_span_iff.mp hv_span).2, hv_supp', fun _ ↦ hv_tail⟩
    · have hB_span : A.blockFinNat k ∈ (basisSeq e).suppSeq.span := by
        rw [suppSeq_basisSeq]
        exact PaperLib.Order.FinBlockSeq.le_singletons A (A.blockFinNat_mem_span k)
      obtain ⟨v, hv_span, hv_supp⟩ := mem_suppSeq_span_iff.mp hB_span
      exact ⟨v, (mem_span_iff.mp hv_span).2, by simpa using hv_supp,
        fun h ↦ False.elim (hk.not_gt h)⟩
  let Yfn : ℕ → E := fun k ↦ Classical.choose (hy_spec k)
  have hY_ne : ∀ k : ℕ, Yfn k ≠ 0 := fun k ↦ (Classical.choose_spec (hy_spec k)).1
  have hY_supp : ∀ k : ℕ, supp e (Yfn k) = A k := fun k ↦ (Classical.choose_spec (hy_spec k)).2.1
  have hY_tail : ∀ {k : ℕ},
      idx 0 < k → Yfn k ∈ ((X (lastIndexLt idx k)).tailAfter (m (lastIndexLt idx k))).span :=
    fun hk ↦ (Classical.choose_spec (hy_spec _)).2.2 hk
  have hY_block : IsBlockSeq e Yfn := by
    rw [isBlockSeq_iff]
    refine ⟨hY_ne, fun k a ha b hb ↦ ?_⟩
    rw [hY_supp k] at ha
    rw [hY_supp (k + 1)] at hb
    exact (PaperLib.Order.isFinBlockSeq_iff.mp A.isFinBlockSeq).2 k a ha b hb
  refine ⟨⟨Yfn, hY_block⟩, fun N ↦ ?_, ?_⟩
  · refine leStar_iff_eventually_mem_span.mpr ⟨idx N + 1, fun k hk ↦ ?_⟩
    have hNk : idx N < k := Nat.lt_of_succ_le hk
    have h0k : idx 0 < k := lt_of_le_of_lt (hidx_strictMono.monotone (Nat.zero_le N)) hNk
    exact htail_le N (lastIndexLt idx k) (le_lastIndexLt hidx_strictMono hNk) (hY_tail h0k)
  · ext k x
    simp [hY_supp k]

end BlockSeq

end SupportProjection

/-! ### 5. Concrete positive and negative witnesses on `ℕ →₀ ℚ` -/

section Witnesses

/-- Positive support-lifting witness over `ℚ` along `≤`: both `PaperLib.Order.FinBlockSeq.evens`
and `PaperLib.Order.FinBlockSeq.pairSum` lift to `BlockSeq` below
`BlockSeq.basisSeq Finsupp.basisSingleOne`, with `(supp e (Y₂ 0)).card = 2`. -/
theorem exists_lift_evens_and_pairSum_rat_witness :
    let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
    (∃ Y₁ : BlockSeq e, Y₁ ≤ BlockSeq.basisSeq e ∧ Y₁.suppSeq = PaperLib.Order.FinBlockSeq.evens) ∧
      (∃ Y₂ : BlockSeq e,
        Y₂ ≤ BlockSeq.basisSeq e ∧
          Y₂.suppSeq = PaperLib.Order.FinBlockSeq.pairSum ∧
          (supp e (Y₂ 0)).card = 2) := by
  let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  have hev_le : PaperLib.Order.FinBlockSeq.evens ≤ (BlockSeq.basisSeq e).suppSeq := by
    rw [BlockSeq.suppSeq_basisSeq]
    exact PaperLib.Order.FinBlockSeq.le_singletons PaperLib.Order.FinBlockSeq.evens
  have hps_le : PaperLib.Order.FinBlockSeq.pairSum ≤ (BlockSeq.basisSeq e).suppSeq := by
    rw [BlockSeq.suppSeq_basisSeq]
    exact PaperLib.Order.FinBlockSeq.le_singletons PaperLib.Order.FinBlockSeq.pairSum
  obtain ⟨Y₁, hY₁_le, hY₁_supp⟩ := BlockSeq.exists_le_and_suppSeq_eq hev_le
  obtain ⟨Y₂, hY₂_le, hY₂_supp⟩ := BlockSeq.exists_le_and_suppSeq_eq hps_le
  refine ⟨⟨Y₁, hY₁_le, hY₁_supp⟩, ⟨Y₂, hY₂_le, hY₂_supp, ?_⟩⟩
  have h0 : supp e (Y₂ 0) = {0, 1} := by
    have hEq := DFunLike.congr_fun hY₂_supp 0
    simpa [BlockSeq.suppSeq_apply, PaperLib.Order.FinBlockSeq.pairSum_apply] using hEq
  rw [h0]
  decide

/-- Positive diagonal support-lifting witness over `ℚ` along `leStar`:
`X n = (BlockSeq.basisSeq e).tailAfter n` is `leStar`-decreasing and
`PaperLib.Order.FinBlockSeq.evens.leStar (X n).suppSeq` holds for all `n` (even though
`¬ (PaperLib.Order.FinBlockSeq.evens ≤ (X 1).suppSeq)`), yielding a `BlockSeq` lift `Y` with
`∀ n, Y.leStar (X n)` and `Y.suppSeq = PaperLib.Order.FinBlockSeq.evens`. -/
theorem exists_lift_leStar_evens_tailAfter_rat_witness :
    let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
    let X : ℕ → BlockSeq e := fun n ↦ (BlockSeq.basisSeq e).tailAfter n
    ¬ (PaperLib.Order.FinBlockSeq.evens ≤ (X 1).suppSeq) ∧
      ∃ Y : BlockSeq e, (∀ n : ℕ, Y.leStar (X n)) ∧
        Y.suppSeq = PaperLib.Order.FinBlockSeq.evens := by
  let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  let X : ℕ → BlockSeq e := fun n ↦ (BlockSeq.basisSeq e).tailAfter n
  have hnot_le : ¬ (PaperLib.Order.FinBlockSeq.evens ≤ (X 1).suppSeq) := by
    intro hle
    have h0 : PaperLib.Order.FinNat.singleton 0 ∈ (X 1).suppSeq.span := by
      have hm :
          PaperLib.Order.FinBlockSeq.evens.blockFinNat 0 ∈ PaperLib.Order.FinBlockSeq.evens.span :=
        PaperLib.Order.FinBlockSeq.evens.blockFinNat_mem_span 0
      have hblk : PaperLib.Order.FinBlockSeq.evens.blockFinNat 0 =
        PaperLib.Order.FinNat.singleton 0 := by
        ext1; simp [PaperLib.Order.FinBlockSeq.coe_blockFinNat,
          PaperLib.Order.FinBlockSeq.evens_apply]
      exact hblk ▸ hle hm
    have hgt : 1 < (0 : ℕ) := by
      have h0' : PaperLib.Order.FinNat.singleton 0 ∈
          (PaperLib.Order.FinBlockSeq.singletons.tailAfter 1).span := by
        simpa [X, BlockSeq.suppSeq_tailAfter, BlockSeq.suppSeq_basisSeq] using h0
      exact (PaperLib.Order.FinBlockSeq.mem_span_tailAfter_iff.mp h0').2 0 (by simp)
    omega
  have hX_dec : ∀ n : ℕ, (X (n + 1)).leStar (X n) := fun n ↦
    BlockSeq.leStar_of_le ((BlockSeq.basisSeq e).tailAfter_antitone (Nat.le_succ n))
  have hA_leStar : ∀ n : ℕ, PaperLib.Order.FinBlockSeq.evens.leStar (X n).suppSeq := fun n ↦ by
    rw [PaperLib.Order.FinBlockSeq.leStar_iff]
    refine ⟨n, ?_⟩
    calc
      PaperLib.Order.FinBlockSeq.evens.tailAfter n ≤
        PaperLib.Order.FinBlockSeq.singletons.tailAfter n := by
        intro s hs
        rw [PaperLib.Order.FinBlockSeq.mem_span_tailAfter_iff] at hs ⊢
        exact ⟨PaperLib.Order.FinBlockSeq.le_singletons _ hs.1, hs.2⟩
      _ = (X n).suppSeq := by
        simp [X, BlockSeq.suppSeq_tailAfter, BlockSeq.suppSeq_basisSeq]
  exact ⟨hnot_le, BlockSeq.exists_leStar_and_suppSeq_eq hX_dec hA_leStar⟩

/-- Negative witness over `ℚ`: when `X` has supports `{2 * n, 2 * n + 1}` and
`A = PaperLib.Order.FinBlockSeq.evens`, `¬ (A ≤ X.suppSeq)` holds and no `Y ≤ X` can satisfy
`Y.suppSeq = A`. -/
theorem not_exists_le_and_suppSeq_eq_rat_witness :
    let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
    ∃ X : BlockSeq e,
      X.suppSeq = PaperLib.Order.FinBlockSeq.pairSum ∧
      ¬ (PaperLib.Order.FinBlockSeq.evens ≤ X.suppSeq) ∧
      ¬ ∃ Y : BlockSeq e, Y ≤ X ∧ Y.suppSeq = PaperLib.Order.FinBlockSeq.evens := by
  let e : Module.Basis ℕ ℚ (ℕ →₀ ℚ) := Finsupp.basisSingleOne
  let Xfn : ℕ → (ℕ →₀ ℚ) := fun n ↦ Finsupp.single (2 * n) (1 : ℚ) + Finsupp.single (2 * n + 1) 2
  have hX_supp : ∀ n : ℕ, supp e (Xfn n) = {2 * n, 2 * n + 1} := fun n ↦ by
    ext i
    simp only [Xfn, supp_def, e, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply,
      Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert,
      Finset.mem_singleton]
    rcases eq_or_ne i (2 * n) with rfl | h0
    · simp
    · rcases eq_or_ne i (2 * n + 1) with rfl | h1
      · simp
      · simp [h0, h1, h0.symm, h1.symm]
  have hX_block : IsBlockSeq e Xfn := by
    rw [isBlockSeq_iff]
    refine ⟨fun n ↦ ?_, fun n a ha b hb ↦ ?_⟩
    · rw [← supp_nonempty_iff (e := e), hX_supp n]
      exact ⟨2 * n, by simp⟩
    · rw [hX_supp n] at ha
      rw [hX_supp (n + 1)] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      omega
  let X : BlockSeq e := ⟨Xfn, hX_block⟩
  have hX_eq : X.suppSeq = PaperLib.Order.FinBlockSeq.pairSum := by
    refine DFunLike.ext _ _ fun n ↦ ?_
    rw [BlockSeq.suppSeq_apply, BlockSeq.coe_mk, hX_supp n,
      PaperLib.Order.FinBlockSeq.pairSum_apply]
  have hnot_le : ¬ (PaperLib.Order.FinBlockSeq.evens ≤ X.suppSeq) := by
    intro hle
    rw [hX_eq] at hle
    have h0 :
        PaperLib.Order.FinBlockSeq.evens.blockFinNat 0 ∈ PaperLib.Order.FinBlockSeq.pairSum.span :=
      hle (PaperLib.Order.FinBlockSeq.evens.blockFinNat_mem_span 0)
    obtain ⟨I, hIne, hI⟩ := PaperLib.Order.FinBlockSeq.mem_span_iff.mp h0
    obtain ⟨k, hkI⟩ := hIne
    have h1_in : (1 : ℕ) ∈ (PaperLib.Order.FinBlockSeq.evens.blockFinNat 0).1 := by
      have h1_ps : (1 : ℕ) ∈ I.biUnion PaperLib.Order.FinBlockSeq.pairSum := by
        refine Finset.mem_biUnion.mpr ⟨k, hkI, ?_⟩
        have hk0 : k = 0 := by
          have h2k_in : 2 * k ∈ (PaperLib.Order.FinBlockSeq.evens.blockFinNat 0).1 := by
            rw [hI]
            exact Finset.mem_biUnion.mpr ⟨k, hkI,
              by simp [PaperLib.Order.FinBlockSeq.pairSum_apply]⟩
          simp only [PaperLib.Order.FinBlockSeq.coe_blockFinNat,
            PaperLib.Order.FinBlockSeq.evens_apply,
            Finset.mem_singleton] at h2k_in
          omega
        simp [hk0, PaperLib.Order.FinBlockSeq.pairSum_apply]
      exact hI ▸ h1_ps
    simp only [PaperLib.Order.FinBlockSeq.coe_blockFinNat, PaperLib.Order.FinBlockSeq.evens_apply,
      Finset.mem_singleton] at h1_in
    omega
  refine ⟨X, hX_eq, hnot_le, ?_⟩
  rintro ⟨Y, hYX, hYeq⟩
  exact hnot_le (hYeq ▸ BlockSeq.le_imp_suppSeq_le hYX)

end Witnesses

end LinearAlgebra
