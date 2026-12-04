module

public import PaperLib.Analysis.SequenceSpace.JamesTree.JamesSeq

/-!
# Sequence Intervals, Segment Sums, and Partitions for `SegmentJamesSpace`

This module develops order-convex intervals of `ℕ`, segment-sum functionals, interval partitions
`SeqPartition`, partition norms, norm-attaining partitions, and partition surgery operations on
`SegmentJamesSpace`:

1. **Sequence intervals and segment sums (`SegmentJamesSpace.IsInterval`,
   `SegmentJamesSpace.segmentSum`, `SegmentJamesSpace.tendsto_segmentSum`)**: order-convex subsets
   of `ℕ`, correspondence with segments along branches of `DyadicTree`, additive and bounded
   segment-sum functionals, and partial-sum convergence.
2. **Sequence partitions and norm attainment (`SeqPartition`, `SeqPartition.singletons`,
   `SeqPartition.Separates`, `SeqPartition.toBranchTreePartition`,
   `SegmentJamesSpace.partitionNorm`, `SegmentJamesSpace.exists_normingPartition`)**: pairwise
   disjoint nonempty interval partitions of `ℕ`, branch embeddings into `TreePartition`,
   $\ell^2$-domination at singletons, and norm attainment.
3. **Partition surgery (`SeqPartition.restrict`, `SeqPartition.insertSingleton`,
   `SeqPartition.replaceOneByTwo`, `SeqPartition.glueCut`)**: interval-restriction, singleton
   insertion, segment splitting, and cut-gluing operations preserving norming partitions.

## Main declarations

* `SegmentJamesSpace.IsInterval`, `SegmentJamesSpace.segmentSum`,
  `SegmentJamesSpace.segmentSum_union_disjoint`, `SegmentJamesSpace.tendsto_segmentSum`.
* `SeqPartition`, `SeqPartition.singletons`, `SeqPartition.empty`, `SeqPartition.Separates`,
  `SeqPartition.toBranchTreePartition`, `SeqPartition.ofBranchTreePartition`.
* `SegmentJamesSpace.partitionNorm`, `SegmentJamesSpace.partitionNorm_singletons`,
  `SegmentJamesSpace.exists_normingPartition`.
* `SeqPartition.restrict`, `SeqPartition.insertSingleton`, `SeqPartition.replaceOneByTwo`,
  `SeqPartition.glueCut`.

## Source correspondence

* Self-contained interval-partition and segment-sum machinery for the segment-norm James space $J$.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace PaperLib

/-! ### 1. Sequence Intervals and Segment Sums -/

namespace SegmentJamesSpace

/-- An interval of `ℕ` is an order-convex subset `I ⊆ ℕ`. -/
@[expose]
def IsInterval (I : Set ℕ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ c, a ≤ c → c ≤ b → c ∈ I

theorem isInterval_def (I : Set ℕ) :
    IsInterval I ↔ ∀ a ∈ I, ∀ b ∈ I, ∀ c, a ≤ c → c ≤ b → c ∈ I := by
  exact Iff.rfl

theorem IsInterval.mem_of_le {I : Set ℕ} (hI : IsInterval I) {a b c : ℕ}
    (ha : a ∈ I) (hb : b ∈ I) (hac : a ≤ c) (hcb : c ≤ b) : c ∈ I :=
  hI a ha b hb c hac hcb

theorem isInterval_empty : IsInterval (∅ : Set ℕ) :=
  fun _ ha ↦ False.elim ha

theorem isInterval_singleton (n : ℕ) : IsInterval ({n} : Set ℕ) := by
  rintro a rfl b rfl c hac hcb
  exact le_antisymm hcb hac

theorem isInterval_Icc (a b : ℕ) : IsInterval (Set.Icc a b) :=
  fun _ hx _ hy _ hxw hwy ↦ ⟨hx.1.trans hxw, hwy.trans hy.2⟩

theorem isInterval_Iic (a : ℕ) : IsInterval (Set.Iic a) :=
  fun _ _ _ hy _ _ hwy ↦ hwy.trans hy

theorem isInterval_Ici (a : ℕ) : IsInterval (Set.Ici a) :=
  fun _ hx _ _ _ hxw _ ↦ hx.trans hxw

theorem isInterval_Iio (a : ℕ) : IsInterval (Set.Iio a) :=
  fun _ _ _ hy _ _ hwy ↦ lt_of_le_of_lt hwy hy

theorem isInterval_Ioi (a : ℕ) : IsInterval (Set.Ioi a) :=
  fun _ hx _ _ _ hxw _ ↦ lt_of_lt_of_le hx hxw

theorem isInterval_inter {I J : Set ℕ} (hI : IsInterval I) (hJ : IsInterval J) :
    IsInterval (I ∩ J) :=
  fun a ha b hb c hac hcb ↦ ⟨hI a ha.1 b hb.1 c hac hcb, hJ a ha.2 b hb.2 c hac hcb⟩

theorem isInterval_union_of_max_eq_min {I₁ I₂ : Set ℕ} {k : ℕ}
    (hI₁ : IsInterval I₁) (hI₂ : IsInterval I₂)
    (hk₁ : k ∈ I₁) (hmax : ∀ x ∈ I₁, x ≤ k)
    (hk₂ : k ∈ I₂) (hmin : ∀ y ∈ I₂, k ≤ y) :
    IsInterval (I₁ ∪ I₂) := by
  rintro a (ha | ha) b (hb | hb) c hac hcb
  · exact Or.inl (hI₁ a ha b hb c hac hcb)
  · rcases le_total c k with hck | hkc
    · exact Or.inl (hI₁ a ha k hk₁ c hac hck)
    · exact Or.inr (hI₂ k hk₂ b hb c hkc hcb)
  · have hck : c = k := le_antisymm (hcb.trans (hmax b hb)) ((hmin a ha).trans hac)
    exact Or.inl (hck ▸ hk₁)
  · exact Or.inr (hI₂ a ha b hb c hac hcb)

theorem isSegment_image_branchNode (f : ℕ → Bool) {I : Set ℕ} (hI : IsInterval I) :
    DyadicTree.IsSegment (DyadicTree.branchNode f '' I) := by
  rw [DyadicTree.isSegment_def]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rcases le_total a b with hab | hba
    · exact Or.inl (DyadicTree.branchNode_le_iff.mpr hab)
    · exact Or.inr (DyadicTree.branchNode_le_iff.mpr hba)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ w haw hwb
    have hB : DyadicTree.IsCompleteSubtree (DyadicTree.branchOfSeq f) :=
      DyadicTree.isCompleteSubtree_of_isBranch (DyadicTree.isBranch_branchOfSeq f)
    have hwB : w ∈ DyadicTree.branchOfSeq f :=
      hB _ (DyadicTree.branchNode_mem_branchOfSeq f a)
        _ (DyadicTree.branchNode_mem_branchOfSeq f b) w haw hwb
    rcases DyadicTree.mem_branchOfSeq_iff.mp hwB with ⟨c, rfl⟩
    rw [DyadicTree.branchNode_le_iff] at haw hwb
    exact ⟨c, hI a ha b hb c haw hwb, rfl⟩

theorem isSegment_image_leftNode {I : Set ℕ} (hI : IsInterval I) :
    DyadicTree.IsSegment (DyadicTree.leftNode '' I) := by
  have heq : DyadicTree.leftNode '' I = DyadicTree.branchNode (fun _ ↦ false) '' I := by
    ext u
    simp [DyadicTree.leftNode_eq_branchNode]
  rw [heq]
  exact isSegment_image_branchNode (fun _ ↦ false) hI

theorem isInterval_preimage_branchNode (f : ℕ → Bool) {S : Set DyadicTree}
    (hS : DyadicTree.IsSegment S) :
    IsInterval (DyadicTree.branchNode f ⁻¹' S) := by
  intro a ha b hb c hac hcb
  exact hS.mem_of_le ha hb (DyadicTree.branchNode_le_iff.mpr hac)
    (DyadicTree.branchNode_le_iff.mpr hcb)

/-- Images of disjoint sets under an injective map are disjoint. -/
theorem disjoint_image_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {s t : Set α} (h : Disjoint s t) :
    Disjoint (f '' s) (f '' t) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  exact Set.disjoint_left.mp h ha (hf hab ▸ hb)

/-- The sum of coordinates of `x : SegmentJamesSpace` over a subset `I : Set ℕ` (defined as the
corresponding segment sum in `JamesTree` when `I` is an interval, and `0` otherwise). -/
def segmentSum (x : SegmentJamesSpace) (I : Set ℕ) : ℝ := by
  classical
  exact if hI : IsInterval I then
    x.toJamesTree.segmentSum (DyadicTree.leftNode '' I) (isSegment_image_leftNode hI)
  else 0

theorem segmentSum_of_isInterval (x : SegmentJamesSpace) {I : Set ℕ} (hI : IsInterval I) :
    x.segmentSum I =
      x.toJamesTree.segmentSum (DyadicTree.leftNode '' I) (isSegment_image_leftNode hI) := by
  classical
  change (if h : IsInterval I then _ else 0) = _
  split_ifs
  rfl

theorem segmentSum_of_not_isInterval (x : SegmentJamesSpace) {I : Set ℕ} (hI : ¬ IsInterval I) :
    x.segmentSum I = 0 := by
  classical
  change (if h : IsInterval I then _ else 0) = 0
  split_ifs
  rfl

theorem segmentSum_add (x y : SegmentJamesSpace) (I : Set ℕ) :
    (x + y).segmentSum I = x.segmentSum I + y.segmentSum I := by
  by_cases hI : IsInterval I
  · simp [segmentSum_of_isInterval _ hI, JamesTree.segmentSum_add]
  · simp [segmentSum_of_not_isInterval _ hI]

theorem segmentSum_sub (x y : SegmentJamesSpace) (I : Set ℕ) :
    (x - y).segmentSum I = x.segmentSum I - y.segmentSum I := by
  by_cases hI : IsInterval I
  · simp [segmentSum_of_isInterval _ hI, JamesTree.segmentSum_sub]
  · simp [segmentSum_of_not_isInterval _ hI]

theorem segmentSum_neg (x : SegmentJamesSpace) (I : Set ℕ) :
    (-x).segmentSum I = -x.segmentSum I := by
  by_cases hI : IsInterval I
  · simp [segmentSum_of_isInterval _ hI, JamesTree.segmentSum_neg]
  · simp [segmentSum_of_not_isInterval _ hI]

theorem segmentSum_smul (c : ℝ) (x : SegmentJamesSpace) (I : Set ℕ) :
    (c • x).segmentSum I = c * x.segmentSum I := by
  by_cases hI : IsInterval I
  · simp [segmentSum_of_isInterval _ hI, JamesTree.segmentSum_smul]
  · simp [segmentSum_of_not_isInterval _ hI]

@[simp]
theorem segmentSum_zero (I : Set ℕ) : (0 : SegmentJamesSpace).segmentSum I = 0 := by
  by_cases hI : IsInterval I
  · simp [segmentSum_of_isInterval _ hI]
  · simp [segmentSum_of_not_isInterval _ hI]

@[simp]
theorem segmentSum_empty (x : SegmentJamesSpace) : x.segmentSum ∅ = 0 := by
  rw [segmentSum_of_isInterval x isInterval_empty]
  simp

private lemma segmentSum_congr_set {x : JamesTree} {S₁ S₂ : Set DyadicTree}
    (h : S₁ = S₂) (hS₁ : DyadicTree.IsSegment S₁) (hS₂ : DyadicTree.IsSegment S₂) :
    x.segmentSum S₁ hS₁ = x.segmentSum S₂ hS₂ := by
  subst h
  rfl

@[simp]
theorem segmentSum_singleton (x : SegmentJamesSpace) (n : ℕ) : x.segmentSum {n} = x n := by
  rw [segmentSum_of_isInterval x (isInterval_singleton n),
    segmentSum_congr_set (Set.image_singleton) _ (DyadicTree.isSegment_singleton _),
    JamesTree.segmentSum_singleton, apply_leftNode]

theorem abs_segmentSum_le_norm (x : SegmentJamesSpace) (I : Set ℕ) :
    |x.segmentSum I| ≤ ‖x‖ := by
  by_cases hI : IsInterval I
  · rw [segmentSum_of_isInterval x hI, ← norm_toJamesTree]
    exact JamesTree.abs_segmentSum_le_norm x.toJamesTree _ _
  · rw [segmentSum_of_not_isInterval x hI, abs_zero]
    exact norm_nonneg x

theorem segmentSum_union_disjoint (x : SegmentJamesSpace) {I₁ I₂ : Set ℕ}
    (hI₁ : IsInterval I₁) (hI₂ : IsInterval I₂)
    (hI₁₂ : IsInterval (I₁ ∪ I₂)) (hdisj : Disjoint I₁ I₂) :
    x.segmentSum (I₁ ∪ I₂) = x.segmentSum I₁ + x.segmentSum I₂ := by
  rw [segmentSum_of_isInterval x hI₁₂, segmentSum_of_isInterval x hI₁,
    segmentSum_of_isInterval x hI₂]
  have himg : DyadicTree.leftNode '' (I₁ ∪ I₂) =
      (DyadicTree.leftNode '' I₁) ∪ (DyadicTree.leftNode '' I₂) := Set.image_union _ _ _
  have hseg12 :
      DyadicTree.IsSegment ((DyadicTree.leftNode '' I₁) ∪ (DyadicTree.leftNode '' I₂)) :=
    himg ▸ isSegment_image_leftNode hI₁₂
  calc x.toJamesTree.segmentSum (DyadicTree.leftNode '' (I₁ ∪ I₂)) (isSegment_image_leftNode hI₁₂)
      = x.toJamesTree.segmentSum ((DyadicTree.leftNode '' I₁) ∪ (DyadicTree.leftNode '' I₂))
          hseg12 := segmentSum_congr_set himg _ hseg12
    _ = x.toJamesTree.segmentSum (DyadicTree.leftNode '' I₁) (isSegment_image_leftNode hI₁) +
          x.toJamesTree.segmentSum (DyadicTree.leftNode '' I₂) (isSegment_image_leftNode hI₂) :=
        JamesTree.segmentSum_union_disjoint x.toJamesTree (isSegment_image_leftNode hI₁)
          (isSegment_image_leftNode hI₂) hseg12
          (disjoint_image_of_injective DyadicTree.leftNode_injective hdisj)

/-- Partial sums along an interval `I` converge to `x.segmentSum I`. -/
theorem tendsto_segmentSum (x : SegmentJamesSpace) {I : Set ℕ} (hI : IsInterval I)
    [DecidablePred (· ∈ I)] :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ (Finset.range (N + 1)).filter (· ∈ I), x n)
      atTop (𝓝 (x.segmentSum I)) := by
  classical
  rw [segmentSum_of_isInterval x hI]
  have ht := JamesTree.tendsto_segmentSum x.toJamesTree (DyadicTree.leftNode '' I)
    (isSegment_image_leftNode hI)
  refine ht.congr fun N ↦ ?_
  symm
  refine Finset.sum_bij (fun n _ ↦ DyadicTree.leftNode n)
    (fun n hn ↦ ?_)
    (fun m _ n _ h ↦ DyadicTree.leftNode_injective h)
    (fun u hu ↦ ?_)
    (fun n _ ↦ (apply_leftNode x n).symm)
  · rw [Finset.mem_filter, Finset.mem_range] at hn
    exact Finset.mem_filter.mpr
      ⟨DyadicTree.mem_levelBall.mpr (by rw [DyadicTree.depth_leftNode]; omega), ⟨n, hn.2, rfl⟩⟩
  · rw [Finset.mem_filter, DyadicTree.mem_levelBall] at hu
    rcases hu.2 with ⟨n, hnI, rfl⟩
    rw [DyadicTree.depth_leftNode] at hu
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnI⟩, rfl⟩

theorem segmentSum_eq_zero_of_disjoint_support (x : SegmentJamesSpace) {I : Set ℕ}
    (h : ∀ n ∈ I, x n = 0) : x.segmentSum I = 0 := by
  classical
  by_cases hI : IsInterval I
  · have ht := tendsto_segmentSum x hI
    have hconst : (fun N : ℕ ↦ ∑ n ∈ (Finset.range (N + 1)).filter (· ∈ I), x n) =
        fun _ ↦ 0 := funext fun N ↦ Finset.sum_eq_zero fun n hn ↦
      h n (Finset.mem_filter.mp hn).2
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · exact segmentSum_of_not_isInterval x hI

theorem segmentSum_congr_on (x y : SegmentJamesSpace) {I : Set ℕ}
    (h : ∀ n ∈ I, x n = y n) : x.segmentSum I = y.segmentSum I := by
  have hzero : (x - y).segmentSum I = 0 :=
    segmentSum_eq_zero_of_disjoint_support (x - y) fun n hn ↦ by simp [h n hn]
  rw [segmentSum_sub] at hzero
  linarith

end SegmentJamesSpace

/-! ### 2. Sequence Partitions and Norm Attainment -/

/-- A partition of a subset of `ℕ` into pairwise disjoint nonempty intervals. -/
@[ext]
structure SeqPartition where
  /-- The collection of pairwise disjoint nonempty intervals of `ℕ` forming the partition. -/
  segments : Set (Set ℕ)
  /-- Every member of `segments` is an interval of `ℕ`. -/
  isInterval_mem : ∀ I ∈ segments, SegmentJamesSpace.IsInterval I
  /-- Every member of `segments` is nonempty. -/
  nonempty_mem : ∀ I ∈ segments, I.Nonempty
  /-- Distinct members of `segments` are pairwise disjoint. -/
  pairwiseDisjoint : segments.Pairwise Disjoint

namespace SeqPartition

/-- The finest partition of `ℕ` consisting of all singletons `{n}`. -/
@[expose]
def singletons : SeqPartition where
  segments := {I | ∃ n : ℕ, I = {n}}
  isInterval_mem := by
    rintro I ⟨n, rfl⟩
    exact SegmentJamesSpace.isInterval_singleton n
  nonempty_mem := by
    rintro I ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  pairwiseDisjoint := by
    rintro I₁ ⟨m, rfl⟩ I₂ ⟨n, rfl⟩ hne
    rw [Set.disjoint_singleton]
    intro hmn
    exact hne (congrArg singleton hmn)

@[simp]
theorem mem_singletons {I : Set ℕ} : I ∈ singletons.segments ↔ ∃ n : ℕ, I = {n} := by
  exact Iff.rfl

instance instInhabited : Inhabited SeqPartition := ⟨singletons⟩

/-- The empty sequence partition with no segments. -/
@[expose]
def empty : SeqPartition where
  segments := ∅
  isInterval_mem := fun _ h ↦ False.elim h
  nonempty_mem := fun _ h ↦ False.elim h
  pairwiseDisjoint := Set.pairwise_empty _

/-- A partition `P` separates two indices `m` and `n` if no interval of `P` contains both `m`
and `n`. -/
@[expose]
def Separates (P : SeqPartition) (m n : ℕ) : Prop :=
  ∀ I ∈ P.segments, ¬ (m ∈ I ∧ n ∈ I)

theorem separates_def (P : SeqPartition) (m n : ℕ) :
    P.Separates m n ↔ ∀ I ∈ P.segments, ¬ (m ∈ I ∧ n ∈ I) := by
  exact Iff.rfl

theorem separates_comm {P : SeqPartition} {m n : ℕ} :
    P.Separates m n ↔ P.Separates n m := by
  simp only [Separates, and_comm]

@[simp]
theorem separates_singletons_iff {m n : ℕ} : singletons.Separates m n ↔ m ≠ n := by
  constructor
  · rintro h rfl
    exact h {m} ⟨m, rfl⟩ ⟨rfl, rfl⟩
  · rintro hmn I ⟨k, rfl⟩ ⟨hmk, hnk⟩
    exact hmn (hmk.trans hnk.symm)

/-- Maps a `SeqPartition` along the branch embedding `DyadicTree.branchNode f` into a
`TreePartition`. -/
def toBranchTreePartition (P : SeqPartition) (f : ℕ → Bool) : TreePartition where
  segments := {S : Set DyadicTree | ∃ I ∈ P.segments, S = DyadicTree.branchNode f '' I}
  isSegment_mem := by
    rintro S ⟨I, hI, rfl⟩
    exact SegmentJamesSpace.isSegment_image_branchNode f (P.isInterval_mem I hI)
  nonempty_mem := by
    rintro S ⟨I, hI, rfl⟩
    exact (P.nonempty_mem I hI).image (DyadicTree.branchNode f)
  pairwiseDisjoint := by
    rintro S₁ ⟨I₁, hI₁, rfl⟩ S₂ ⟨I₂, hI₂, rfl⟩ hne
    have hIne : I₁ ≠ I₂ := fun h ↦ hne (congrArg (fun I ↦ DyadicTree.branchNode f '' I) h)
    exact SegmentJamesSpace.disjoint_image_of_injective (DyadicTree.branchNode_injective f)
      (P.pairwiseDisjoint hI₁ hI₂ hIne)

@[simp]
theorem mem_toBranchTreePartition {P : SeqPartition} {f : ℕ → Bool} {S : Set DyadicTree} :
    S ∈ (P.toBranchTreePartition f).segments ↔
      ∃ I ∈ P.segments, S = DyadicTree.branchNode f '' I := by
  exact Iff.rfl

theorem separates_toBranchTreePartition_iff (P : SeqPartition) (f : ℕ → Bool) (m n : ℕ) :
    (P.toBranchTreePartition f).Separates (DyadicTree.branchNode f m)
      (DyadicTree.branchNode f n) ↔ P.Separates m n := by
  simp only [TreePartition.separates_def, separates_def, mem_toBranchTreePartition]
  constructor
  · intro h I hI ⟨hm, hn⟩
    exact h _ ⟨I, hI, rfl⟩ ⟨⟨m, hm, rfl⟩, ⟨n, hn, rfl⟩⟩
  · rintro h S ⟨I, hI, rfl⟩ ⟨⟨m', hm', hm_eq⟩, ⟨n', hn', hn_eq⟩⟩
    obtain rfl : m' = m := DyadicTree.branchNode_injective f hm_eq
    obtain rfl : n' = n := DyadicTree.branchNode_injective f hn_eq
    exact h I hI ⟨hm', hn'⟩

end SeqPartition

namespace SegmentJamesSpace

/-- The partition norm `√(∑' I : P.segments, (x.segmentSum I.1) ^ 2)` of `x : SegmentJamesSpace`
with respect to a sequence partition `P : SeqPartition`. -/
def partitionNorm (x : SegmentJamesSpace) (P : SeqPartition) : ℝ :=
  √(∑' I : P.segments, (x.segmentSum I.1) ^ 2)

theorem partitionNorm_def (x : SegmentJamesSpace) (P : SeqPartition) :
    partitionNorm x P = √(∑' I : P.segments, (x.segmentSum I.1) ^ 2) := by
  rfl

end SegmentJamesSpace

namespace SeqPartition

/-- Dot-notation alias `P.partitionNorm x` for `SegmentJamesSpace.partitionNorm x P`. -/
protected abbrev partitionNorm (P : SeqPartition) (x : SegmentJamesSpace) : ℝ :=
  SegmentJamesSpace.partitionNorm x P

end SeqPartition

namespace SegmentJamesSpace

private def branchSegEquiv (P : SeqPartition) (f : ℕ → Bool) :
    P.segments ≃ (P.toBranchTreePartition f).segments where
  toFun I := ⟨DyadicTree.branchNode f '' I.1, ⟨I.1, I.2, rfl⟩⟩
  invFun S := ⟨Classical.choose S.2, (Classical.choose_spec S.2).1⟩
  left_inv I := by
    apply Subtype.ext
    have hmem : DyadicTree.branchNode f '' I.1 ∈ (P.toBranchTreePartition f).segments :=
      ⟨I.1, I.2, rfl⟩
    have hspec := (Classical.choose_spec hmem).2
    exact (Set.image_injective.mpr (DyadicTree.branchNode_injective f)) hspec.symm
  right_inv S := Subtype.ext (Classical.choose_spec S.2).2.symm

theorem partitionNorm_eq_toJamesTree (x : SegmentJamesSpace) (P : SeqPartition) :
    x.partitionNorm P =
      x.toJamesTree.partitionNorm (P.toBranchTreePartition (fun _ ↦ false)) := by
  rw [partitionNorm_def, JamesTree.partitionNorm_def]
  congr 1
  rw [← (branchSegEquiv P (fun _ ↦ false)).tsum_eq]
  refine tsum_congr fun I ↦ ?_
  congr 1
  have himg : DyadicTree.leftNode '' I.1 = DyadicTree.branchNode (fun _ ↦ false) '' I.1 := by
    ext u
    simp [DyadicTree.leftNode_eq_branchNode]
  rw [segmentSum_of_isInterval x (P.isInterval_mem I.1 I.2)]
  exact segmentSum_congr_set himg _ _

theorem summable_sq_segmentSum (x : SegmentJamesSpace) (P : SeqPartition) :
    Summable (fun I : P.segments ↦ (x.segmentSum I.1) ^ 2) := by
  have h := JamesTree.summable_sq_segmentSum x.toJamesTree (P.toBranchTreePartition (fun _ ↦ false))
  have h' := ((branchSegEquiv P (fun _ ↦ false)).summable_iff (f := fun S :
    (P.toBranchTreePartition (fun _ ↦ false)).segments ↦
    (x.toJamesTree.segmentSum S.1 ((P.toBranchTreePartition (fun _ ↦ false)).isSegment_mem
      S.1 S.2)) ^ 2)).mpr h
  refine h'.congr fun I ↦ ?_
  change (x.toJamesTree.segmentSum (DyadicTree.branchNode (fun _ ↦ false) '' I.1) _) ^ 2 =
    (x.segmentSum I.1) ^ 2
  have himg : DyadicTree.leftNode '' I.1 = DyadicTree.branchNode (fun _ ↦ false) '' I.1 := by
    ext u
    simp [DyadicTree.leftNode_eq_branchNode]
  rw [segmentSum_of_isInterval x (P.isInterval_mem I.1 I.2)]
  exact congrArg (· ^ 2) (segmentSum_congr_set himg _ _).symm

theorem partitionNorm_sq (x : SegmentJamesSpace) (P : SeqPartition) :
    x.partitionNorm P ^ 2 = ∑' I : P.segments, (x.segmentSum I.1) ^ 2 := by
  exact Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)

theorem partitionNorm_nonneg (x : SegmentJamesSpace) (P : SeqPartition) :
    0 ≤ x.partitionNorm P := by
  exact Real.sqrt_nonneg _

theorem partitionNorm_le_norm (x : SegmentJamesSpace) (P : SeqPartition) :
    x.partitionNorm P ≤ ‖x‖ := by
  rw [partitionNorm_eq_toJamesTree, ← norm_toJamesTree]
  exact JamesTree.partitionNorm_le_norm x.toJamesTree _

theorem partitionNorm_add_le (x y : SegmentJamesSpace) (P : SeqPartition) :
    (x + y).partitionNorm P ≤ x.partitionNorm P + y.partitionNorm P := by
  simpa only [partitionNorm_eq_toJamesTree, toJamesTree_add] using
    JamesTree.partitionNorm_add_le x.toJamesTree y.toJamesTree
      (P.toBranchTreePartition (fun _ ↦ false))

private def seqSingletonsEquiv : ℕ ≃ SeqPartition.singletons.segments where
  toFun n := ⟨{n}, ⟨n, rfl⟩⟩
  invFun I := Classical.choose I.2
  left_inv n := by
    have h : ({n} : Set ℕ) = {Classical.choose (⟨n, rfl⟩ : ∃ m : ℕ, ({n} : Set ℕ) = {m})} :=
      Classical.choose_spec (⟨n, rfl⟩ : ∃ m : ℕ, ({n} : Set ℕ) = {m})
    exact (Set.singleton_eq_singleton_iff.mp h).symm
  right_inv I := Subtype.ext (Classical.choose_spec I.2).symm

@[simp]
theorem partitionNorm_singletons (x : SegmentJamesSpace) :
    x.partitionNorm SeqPartition.singletons = x.l2Norm := by
  rw [partitionNorm_def, l2Norm_def, ← seqSingletonsEquiv.tsum_eq]
  exact congrArg Real.sqrt (tsum_congr fun n ↦ by simp [seqSingletonsEquiv])

end SegmentJamesSpace

namespace SeqPartition

/-- Pulls back a `TreePartition` supported inside `DyadicTree.branchOfSeq f` to a
`SeqPartition` along `DyadicTree.branchNode f`. -/
def ofBranchTreePartition (Q : TreePartition) (f : ℕ → Bool)
    (hQ : ∀ S ∈ Q.segments, S ⊆ DyadicTree.branchOfSeq f) : SeqPartition where
  segments := {I : Set ℕ | ∃ S ∈ Q.segments, I = DyadicTree.branchNode f ⁻¹' S}
  isInterval_mem := by
    rintro I ⟨S, hS, rfl⟩
    exact SegmentJamesSpace.isInterval_preimage_branchNode f (Q.isSegment_mem S hS)
  nonempty_mem := by
    rintro I ⟨S, hS, rfl⟩
    rcases Q.nonempty_mem S hS with ⟨u, huS⟩
    rcases DyadicTree.mem_branchOfSeq_iff.mp (hQ S hS huS) with ⟨n, rfl⟩
    exact ⟨n, huS⟩
  pairwiseDisjoint := by
    rintro I₁ ⟨S₁, hS₁, rfl⟩ I₂ ⟨S₂, hS₂, rfl⟩ hne
    have hSne : S₁ ≠ S₂ := fun h ↦ hne (congrArg (fun S ↦ DyadicTree.branchNode f ⁻¹' S) h)
    rw [Set.disjoint_left]
    intro n hn₁ hn₂
    exact Set.disjoint_left.mp (Q.pairwiseDisjoint hS₁ hS₂ hSne) hn₁ hn₂

private lemma branchNode_image_preimage_eq {S : Set DyadicTree} {f : ℕ → Bool}
    (hS : S ⊆ DyadicTree.branchOfSeq f) :
    DyadicTree.branchNode f '' (DyadicTree.branchNode f ⁻¹' S) = S := by
  ext u
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro huS
    rcases DyadicTree.mem_branchOfSeq_iff.mp (hS huS) with ⟨n, rfl⟩
    exact ⟨n, huS, rfl⟩

theorem toBranchTreePartition_ofBranchTreePartition (Q : TreePartition) (f : ℕ → Bool)
    (hQ : ∀ S ∈ Q.segments, S ⊆ DyadicTree.branchOfSeq f) :
    (ofBranchTreePartition Q f hQ).toBranchTreePartition f = Q := by
  ext S
  rw [mem_toBranchTreePartition]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
    rw [branchNode_image_preimage_eq (hQ T hT)]
    exact hT
  · intro hS
    exact ⟨DyadicTree.branchNode f ⁻¹' S, ⟨S, hS, rfl⟩,
      (branchNode_image_preimage_eq (hQ S hS)).symm⟩

end SeqPartition

namespace SegmentJamesSpace

/-- Every element `x : SegmentJamesSpace` attains its norm on at least one sequence partition
`P : SeqPartition`. -/
theorem exists_normingPartition (x : SegmentJamesSpace) :
    ∃ P : SeqPartition, P.partitionNorm x = ‖x‖ := by
  obtain ⟨Q, hQsub, hQnorm⟩ := JamesTree.exists_normingPartition_subset
    DyadicTree.leftBranch DyadicTree.isCompleteSubtree_leftBranch x.toJamesTree x.support_subset
  let P := SeqPartition.ofBranchTreePartition Q (fun _ ↦ false)
    (fun S hS ↦ DyadicTree.leftBranch_def ▸ hQsub S hS)
  refine ⟨P, ?_⟩
  change x.partitionNorm P = ‖x‖
  rw [partitionNorm_eq_toJamesTree,
    SeqPartition.toBranchTreePartition_ofBranchTreePartition Q (fun _ ↦ false) _,
    hQnorm, norm_toJamesTree]

/-! ### 3. Partition Surgery Operations -/

private def setUnionEquiv {α : Type*} {S T : Set α} (hST : Disjoint S T) :
    S ⊕ T ≃ ↑(S ∪ T) where
  toFun
    | Sum.inl x => ⟨x.1, Or.inl x.2⟩
    | Sum.inr y => ⟨y.1, Or.inr y.2⟩
  invFun z := by
    classical
    exact if hz : z.1 ∈ S then Sum.inl ⟨z.1, hz⟩ else Sum.inr ⟨z.1, Or.resolve_left z.2 hz⟩
  left_inv x := by
    classical
    rcases x with ⟨x, hx⟩ | ⟨y, hy⟩
    · simp [hx]
    · have hyS : y ∉ S := Set.disjoint_right.mp hST hy
      simp [hyS]
  right_inv z := by
    classical
    rcases z with ⟨z, hz | hz⟩
    · simp [hz]
    · have hzS : z ∉ S := Set.disjoint_right.mp hST hz
      simp [hzS]

theorem summable_sq_subset (x : SegmentJamesSpace) (P : SeqPartition) (S : Set (Set ℕ))
    (hS : S ⊆ P.segments) : Summable (fun I : S ↦ (x.segmentSum I.1) ^ 2) := by
  let e : S ≃ {I : P.segments // I.1 ∈ S} :=
    { toFun := fun I ↦ ⟨⟨I.1, hS I.2⟩, I.2⟩
      invFun := fun I ↦ ⟨I.1.1, I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (e.summable_iff (f := fun I : {I : P.segments // I.1 ∈ S} ↦
    (x.segmentSum I.1.1) ^ 2)).mpr
      ((summable_sq_segmentSum x P).subtype (fun I : P.segments ↦ I.1 ∈ S))

theorem tsum_sq_partition_union (x : SegmentJamesSpace) (P : SeqPartition)
    (S T : Set (Set ℕ)) (hS : S ⊆ P.segments) (hT : T ⊆ P.segments) (hdisj : Disjoint S T) :
    (∑' I : ↑(S ∪ T), (x.segmentSum I.1) ^ 2) =
      (∑' I : S, (x.segmentSum I.1) ^ 2) + (∑' I : T, (x.segmentSum I.1) ^ 2) := by
  rw [← (setUnionEquiv hdisj).tsum_eq]
  exact Summable.tsum_sum (summable_sq_subset x P S hS) (summable_sq_subset x P T hT)

theorem tsum_sq_singleton (x : SegmentJamesSpace) (a : Set ℕ) :
    (∑' I : ({a} : Set (Set ℕ)), (x.segmentSum I.1) ^ 2) = (x.segmentSum a) ^ 2 := by
  rw [tsum_fintype, Fintype.sum_unique]
  rfl

theorem tsum_sq_partition_union₃ (x : SegmentJamesSpace) (P : SeqPartition)
    (S₁ S₂ S₃ : Set (Set ℕ)) (h₁ : S₁ ⊆ P.segments) (h₂ : S₂ ⊆ P.segments)
    (h₃ : S₃ ⊆ P.segments) (h₁₂ : Disjoint S₁ S₂) (h₁₃ : Disjoint S₁ S₃)
    (h₂₃ : Disjoint S₂ S₃) :
    (∑' I : ↑(S₁ ∪ S₂ ∪ S₃), (x.segmentSum I.1) ^ 2) =
      (∑' I : S₁, (x.segmentSum I.1) ^ 2) + (∑' I : S₂, (x.segmentSum I.1) ^ 2) +
        (∑' I : S₃, (x.segmentSum I.1) ^ 2) := by
  rw [tsum_sq_partition_union x P (S₁ ∪ S₂) S₃ (Set.union_subset h₁ h₂) h₃
      (Set.disjoint_union_left.mpr ⟨h₁₃, h₂₃⟩),
    tsum_sq_partition_union x P S₁ S₂ h₁ h₂ h₁₂]

end SegmentJamesSpace

namespace SeqPartition

/-- Restricts a sequence partition `P` to an interval `K ⊆ ℕ` by intersecting each interval with
`K` and discarding empty intersections. -/
@[expose]
def restrict (P : SeqPartition) (K : Set ℕ) (hK : SegmentJamesSpace.IsInterval K) :
    SeqPartition where
  segments := {J | ∃ I ∈ P.segments, J = I ∩ K ∧ J.Nonempty}
  isInterval_mem := by
    rintro J ⟨I, hI, rfl, _⟩
    exact SegmentJamesSpace.isInterval_inter (P.isInterval_mem I hI) hK
  nonempty_mem := by
    rintro J ⟨_, _, rfl, hne⟩
    exact hne
  pairwiseDisjoint := by
    rintro J₁ ⟨I₁, hI₁, rfl, _⟩ J₂ ⟨I₂, hI₂, rfl, _⟩ hne
    have hIne : I₁ ≠ I₂ := fun h ↦ hne (by subst h; rfl)
    exact (P.pairwiseDisjoint hI₁ hI₂ hIne).mono Set.inter_subset_left Set.inter_subset_left

@[simp]
theorem mem_restrict {P : SeqPartition} {K : Set ℕ} {hK : SegmentJamesSpace.IsInterval K}
    {J : Set ℕ} :
    J ∈ (P.restrict K hK).segments ↔ ∃ I ∈ P.segments, J = I ∩ K ∧ J.Nonempty := by
  exact Iff.rfl

/-- Inserts the singleton `{k}` into a partition `P` disjoint from `k`. -/
@[expose]
def insertSingleton (P : SeqPartition) (k : ℕ) (hk : ∀ I ∈ P.segments, k ∉ I) :
    SeqPartition where
  segments := insert {k} P.segments
  isInterval_mem := by
    rintro I (rfl | hI)
    · exact SegmentJamesSpace.isInterval_singleton k
    · exact P.isInterval_mem I hI
  nonempty_mem := by
    rintro I (rfl | hI)
    · exact ⟨k, rfl⟩
    · exact P.nonempty_mem I hI
  pairwiseDisjoint := by
    rw [Set.pairwise_insert_of_symm]
    refine ⟨P.pairwiseDisjoint, fun I hI _ ↦ ?_⟩
    rw [Set.disjoint_singleton_left]
    exact hk I hI

/-- Replaces a single interval `I₀` of `P` with two disjoint intervals `I₁, I₂` partitioning
`I₀`. -/
@[expose]
def replaceOneByTwo (P : SeqPartition) (I₀ I₁ I₂ : Set ℕ)
    (hI₀ : I₀ ∈ P.segments) (hI₁ : SegmentJamesSpace.IsInterval I₁)
    (hI₂ : SegmentJamesSpace.IsInterval I₂) (hne₁ : I₁.Nonempty) (hne₂ : I₂.Nonempty)
    (hdisj : Disjoint I₁ I₂) (hsub : I₁ ∪ I₂ = I₀) : SeqPartition where
  segments := insert I₁ (insert I₂ (P.segments \ {I₀}))
  isInterval_mem := by
    rintro I (rfl | rfl | hI)
    · exact hI₁
    · exact hI₂
    · exact P.isInterval_mem I hI.1
  nonempty_mem := by
    rintro I (rfl | rfl | hI)
    · exact hne₁
    · exact hne₂
    · exact P.nonempty_mem I hI.1
  pairwiseDisjoint := by
    have hdisj₀ : ∀ J ∈ P.segments \ {I₀}, Disjoint I₀ J :=
      fun J hJ ↦ P.pairwiseDisjoint hI₀ hJ.1 (Ne.symm hJ.2)
    rw [Set.pairwise_insert_of_symm]
    refine ⟨?_, ?_⟩
    · rw [Set.pairwise_insert_of_symm]
      refine ⟨P.pairwiseDisjoint.mono Set.sdiff_subset, fun J hJ _ ↦ ?_⟩
      exact (hdisj₀ J hJ).mono_left (hsub ▸ Set.subset_union_right)
    · rintro J (rfl | hJ) _
      · exact hdisj
      · exact (hdisj₀ J hJ).mono_left (hsub ▸ Set.subset_union_left)

theorem subset_Iic_or_Ici_of_separates {P : SeqPartition} {a : ℕ}
    (hsep : P.Separates a (a + 1)) {I : Set ℕ} (hI : I ∈ P.segments) :
    I ⊆ Set.Iic a ∨ I ⊆ Set.Ici (a + 1) := by
  by_cases h1 : I ⊆ Set.Iic a
  · exact Or.inl h1
  · right
    rw [Set.not_subset] at h1
    rcases h1 with ⟨u, huI, hu⟩
    simp only [Set.mem_Iic, not_le] at hu
    intro v hvI
    simp only [Set.mem_Ici]
    by_contra hv
    simp only [not_le] at hv
    have haI : a ∈ I := (P.isInterval_mem I hI) v hvI u huI a (by omega) (by omega)
    have ha1I : a + 1 ∈ I := (P.isInterval_mem I hI) v hvI u huI (a + 1) (by omega) (by omega)
    exact hsep I hI ⟨haI, ha1I⟩

/-- Combines intervals of `P_L` contained in `Set.Iic a` with intervals of `P_R` contained in
`Set.Ici (a + 1)`. -/
@[expose]
def glueCut (P_L P_R : SeqPartition) (a : ℕ) : SeqPartition where
  segments := {I ∈ P_L.segments | I ⊆ Set.Iic a} ∪ {I ∈ P_R.segments | I ⊆ Set.Ici (a + 1)}
  isInterval_mem := by
    rintro I (hI | hI)
    · exact P_L.isInterval_mem I hI.1
    · exact P_R.isInterval_mem I hI.1
  nonempty_mem := by
    rintro I (hI | hI)
    · exact P_L.nonempty_mem I hI.1
    · exact P_R.nonempty_mem I hI.1
  pairwiseDisjoint := by
    rintro I₁ (hI₁ | hI₁) I₂ (hI₂ | hI₂) hne
    · exact P_L.pairwiseDisjoint hI₁.1 hI₂.1 hne
    · rw [Set.disjoint_left]
      intro k hk₁ hk₂
      have h1 : k ≤ a := hI₁.2 hk₁
      have h2 : a + 1 ≤ k := hI₂.2 hk₂
      omega
    · rw [Set.disjoint_left]
      intro k hk₁ hk₂
      have h1 : a + 1 ≤ k := hI₁.2 hk₁
      have h2 : k ≤ a := hI₂.2 hk₂
      omega
    · exact P_R.pairwiseDisjoint hI₁.1 hI₂.1 hne

theorem glueCut_disjoint (P_L P_R : SeqPartition) (a : ℕ) :
    Disjoint {I ∈ P_L.segments | I ⊆ Set.Iic a} {I ∈ P_R.segments | I ⊆ Set.Ici (a + 1)} := by
  rw [Set.disjoint_left]
  intro I hL hR
  rcases P_L.nonempty_mem I hL.1 with ⟨k, hk⟩
  have h1 : k ≤ a := hL.2 hk
  have h2 : a + 1 ≤ k := hR.2 hk
  omega

end SeqPartition

namespace SegmentJamesSpace

theorem partitionNorm_restrict_eq (P : SeqPartition) (K : Set ℕ) (hK : IsInterval K)
    (x : SegmentJamesSpace) (hsum : ∀ I ∈ P.segments, x.segmentSum (I ∩ K) = x.segmentSum I) :
    (P.restrict K hK).partitionNorm x = P.partitionNorm x := by
  classical
  change SegmentJamesSpace.partitionNorm x (P.restrict K hK) =
    SegmentJamesSpace.partitionNorm x P
  rw [SegmentJamesSpace.partitionNorm_def, SegmentJamesSpace.partitionNorm_def]
  congr 1
  set P_hit : Set (Set ℕ) := {I ∈ P.segments | (I ∩ K).Nonempty}
  set P_miss : Set (Set ℕ) := {I ∈ P.segments | ¬ (I ∩ K).Nonempty}
  have hunion : P.segments = P_hit ∪ P_miss := by
    ext I
    simp only [P_hit, P_miss, Set.mem_union, Set.mem_sep_iff]
    tauto
  have hdisj : Disjoint P_hit P_miss :=
    Set.disjoint_left.mpr fun I h1 h2 ↦ h2.2 h1.2
  have hsplit := tsum_sq_partition_union x P P_hit P_miss
    (fun _ h ↦ h.1) (fun _ h ↦ h.1) hdisj
  have hmiss : (∑' I : P_miss, (x.segmentSum I.1) ^ 2) = 0 := by
    trans (∑' _ : P_miss, (0 : ℝ))
    · refine tsum_congr fun ⟨I, hI⟩ ↦ ?_
      have hemp : I ∩ K = ∅ := Set.not_nonempty_iff_eq_empty.mp hI.2
      rw [← hsum I hI.1, hemp, segmentSum_empty, sq, mul_zero]
    · exact tsum_zero
  let e : P_hit ≃ (P.restrict K hK).segments :=
    { toFun := fun I ↦ ⟨I.1 ∩ K, ⟨I.1, I.2.1, rfl, I.2.2⟩⟩
      invFun := fun J ↦ ⟨Classical.choose J.2,
        ⟨(Classical.choose_spec J.2).1, (Classical.choose_spec J.2).2.1 ▸
          (Classical.choose_spec J.2).2.2⟩⟩
      left_inv := fun ⟨I, hI⟩ ↦ by
        apply Subtype.ext
        set I' := Classical.choose (⟨I, hI.1, rfl, hI.2⟩ :
          I ∩ K ∈ (P.restrict K hK).segments)
        have hspec := Classical.choose_spec (⟨I, hI.1, rfl, hI.2⟩ :
          I ∩ K ∈ (P.restrict K hK).segments)
        by_contra hne
        rcases hI.2 with ⟨a, ha⟩
        have ha' : a ∈ I' ∩ K := hspec.2.1 ▸ ha
        exact Set.disjoint_left.mp (P.pairwiseDisjoint hspec.1 hI.1 hne) ha'.1 ha.1
      right_inv := fun J ↦ Subtype.ext (Classical.choose_spec J.2).2.1.symm }
  have hhit : (∑' I : P_hit, (x.segmentSum I.1) ^ 2) =
      ∑' J : (P.restrict K hK).segments, (x.segmentSum J.1) ^ 2 := by
    rw [← e.tsum_eq]
    exact tsum_congr fun I ↦ by simp [e, hsum I.1 I.2.1]
  have hseg : (∑' I : P.segments, (x.segmentSum I.1) ^ 2) =
      ∑' I : ↑(P_hit ∪ P_miss), (x.segmentSum I.1) ^ 2 :=
    congrArg (fun S : Set (Set ℕ) ↦ ∑' I : S, (x.segmentSum I.1) ^ 2) hunion
  rw [hseg, hsplit, hmiss, add_zero, hhit]

theorem partitionNorm_insertSingleton_eq {x : SegmentJamesSpace} {P : SeqPartition} {k : ℕ}
    (hk : ∀ I ∈ P.segments, k ∉ I) (hnorm : P.partitionNorm x = ‖x‖) :
    (P.insertSingleton k hk).partitionNorm x = ‖x‖ := by
  refine le_antisymm (partitionNorm_le_norm x _) ?_
  set Q := P.insertSingleton k hk
  have hnot : {k} ∉ P.segments := fun h ↦ hk {k} h rfl
  have hdisj : Disjoint ({({k} : Set ℕ)} : Set (Set ℕ)) P.segments :=
    Set.disjoint_singleton_left.mpr hnot
  have hunion : Q.segments = {({k} : Set ℕ)} ∪ P.segments := Set.insert_eq _ _
  have hnorm' : x.partitionNorm P = ‖x‖ := hnorm
  have hsq : ‖x‖ ^ 2 ≤ Q.partitionNorm x ^ 2 := by
    rw [partitionNorm_sq, hunion,
      tsum_sq_partition_union x Q {({k} : Set ℕ)} P.segments
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        (Set.subset_insert _ _) hdisj,
      tsum_sq_singleton, segmentSum_singleton, ← partitionNorm_sq, hnorm']
    linarith [sq_nonneg (x k)]
  exact le_of_sq_le_sq hsq (partitionNorm_nonneg x _)

theorem partitionNorm_replaceOneByTwo_eq {x : SegmentJamesSpace} {P : SeqPartition}
    {I₀ I₁ I₂ : Set ℕ} (hI₀ : I₀ ∈ P.segments) (hI₁ : IsInterval I₁) (hI₂ : IsInterval I₂)
    (hne₁ : I₁.Nonempty) (hne₂ : I₂.Nonempty) (hdisj : Disjoint I₁ I₂)
    (hsub : I₁ ∪ I₂ = I₀) (hprod : x.segmentSum I₁ * x.segmentSum I₂ ≤ 0)
    (hnorm : P.partitionNorm x = ‖x‖) :
    (P.replaceOneByTwo I₀ I₁ I₂ hI₀ hI₁ hI₂ hne₁ hne₂ hdisj hsub).partitionNorm x = ‖x‖ := by
  refine le_antisymm (partitionNorm_le_norm x _) ?_
  set Q := P.replaceOneByTwo I₀ I₁ I₂ hI₀ hI₁ hI₂ hne₁ hne₂ hdisj hsub
  set R := P.segments \ {I₀}
  have hI₀R : I₀ ∉ R := fun h ↦ h.2 rfl
  have hI₁R : I₁ ∉ R := fun h ↦ by
    rcases hne₁ with ⟨a, ha⟩
    exact Set.disjoint_left.mp (P.pairwiseDisjoint hI₀ h.1 (Ne.symm h.2))
      (hsub ▸ Or.inl ha) ha
  have hI₂R : I₂ ∉ R := fun h ↦ by
    rcases hne₂ with ⟨a, ha⟩
    exact Set.disjoint_left.mp (P.pairwiseDisjoint hI₀ h.1 (Ne.symm h.2))
      (hsub ▸ Or.inr ha) ha
  have hI₁₂ : I₁ ≠ I₂ := fun h ↦ by
    rcases hne₁ with ⟨a, ha⟩
    exact Set.disjoint_left.mp hdisj ha (h ▸ ha)
  have hPeq : P.segments = {I₀} ∪ R := by
    rw [← Set.insert_eq, Set.insert_sdiff_singleton, Set.insert_eq_self.mpr hI₀]
  have hPsq : P.partitionNorm x ^ 2 =
      (x.segmentSum I₀) ^ 2 + ∑' I : R, (x.segmentSum I.1) ^ 2 := by
    rw [partitionNorm_sq, hPeq,
      tsum_sq_partition_union x P {I₀} R (Set.singleton_subset_iff.mpr hI₀) Set.sdiff_subset
        (Set.disjoint_singleton_left.mpr hI₀R),
      tsum_sq_singleton]
  have hQeq : Q.segments = {I₁} ∪ ({I₂} ∪ R) := by
    ext J
    simp only [Q, SeqPartition.replaceOneByTwo, Set.mem_insert_iff, Set.mem_union,
      Set.mem_singleton_iff]
    tauto
  have hQsq : Q.partitionNorm x ^ 2 =
      (x.segmentSum I₁) ^ 2 + ((x.segmentSum I₂) ^ 2 + ∑' I : R, (x.segmentSum I.1) ^ 2) := by
    have h2Rsub : {I₂} ∪ R ⊆ Q.segments := fun J hJ ↦ Set.mem_insert_of_mem I₁ hJ
    have h1sub : {I₁} ⊆ Q.segments := Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
    have h2sub : {I₂} ⊆ Q.segments :=
      Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hRsubQ : R ⊆ Q.segments := fun J hJ ↦
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hJ)
    rw [partitionNorm_sq, hQeq,
      tsum_sq_partition_union x Q {I₁} ({I₂} ∪ R) h1sub h2Rsub
        (Set.disjoint_singleton_left.mpr (by simp [hI₁₂, hI₁R])),
      tsum_sq_singleton,
      tsum_sq_partition_union x Q {I₂} R h2sub hRsubQ (Set.disjoint_singleton_left.mpr hI₂R),
      tsum_sq_singleton]
  have hsegI₀ : x.segmentSum I₀ = x.segmentSum I₁ + x.segmentSum I₂ := by
    rw [← hsub]
    exact segmentSum_union_disjoint x hI₁ hI₂ (hsub ▸ P.isInterval_mem I₀ hI₀) hdisj
  have hle : ‖x‖ ^ 2 ≤ Q.partitionNorm x ^ 2 := by
    rw [hQsq, ← hnorm, hPsq, hsegI₀]
    nlinarith
  exact le_of_sq_le_sq hle (partitionNorm_nonneg x _)

theorem partitionNorm_glueCut {x : SegmentJamesSpace} {P_L P_R : SeqPartition} {a : ℕ}
    (hsepL : P_L.Separates a (a + 1)) (hsepR : P_R.Separates a (a + 1))
    (hnormL : P_L.partitionNorm x = ‖x‖) (hnormR : P_R.partitionNorm x = ‖x‖) :
    (SeqPartition.glueCut P_L P_R a).partitionNorm x = ‖x‖ := by
  have hunionL : P_L.segments =
      {I ∈ P_L.segments | I ⊆ Set.Iic a} ∪ {I ∈ P_L.segments | I ⊆ Set.Ici (a + 1)} := by
    ext I
    simp only [Set.mem_union, Set.mem_sep_iff]
    constructor
    · intro hI
      rcases SeqPartition.subset_Iic_or_Ici_of_separates hsepL hI with h | h
      · exact Or.inl ⟨hI, h⟩
      · exact Or.inr ⟨hI, h⟩
    · rintro (⟨hI, _⟩ | ⟨hI, _⟩) <;> exact hI
  have hunionR : P_R.segments =
      {I ∈ P_R.segments | I ⊆ Set.Iic a} ∪ {I ∈ P_R.segments | I ⊆ Set.Ici (a + 1)} := by
    ext I
    simp only [Set.mem_union, Set.mem_sep_iff]
    constructor
    · intro hI
      rcases SeqPartition.subset_Iic_or_Ici_of_separates hsepR hI with h | h
      · exact Or.inl ⟨hI, h⟩
      · exact Or.inr ⟨hI, h⟩
    · rintro (⟨hI, _⟩ | ⟨hI, _⟩) <;> exact hI
  have hLsq : ‖x‖ ^ 2 =
      (∑' I : ↑{I ∈ P_L.segments | I ⊆ Set.Iic a}, (x.segmentSum I.1) ^ 2) +
      (∑' I : ↑{I ∈ P_L.segments | I ⊆ Set.Ici (a + 1)}, (x.segmentSum I.1) ^ 2) := by
    rw [← hnormL, partitionNorm_sq,
      congrArg (fun S : Set (Set ℕ) ↦ ∑' I : S, (x.segmentSum I.1) ^ 2) hunionL]
    exact tsum_sq_partition_union x P_L
      {I ∈ P_L.segments | I ⊆ Set.Iic a} {I ∈ P_L.segments | I ⊆ Set.Ici (a + 1)}
      (fun _ h ↦ h.1) (fun _ h ↦ h.1) (SeqPartition.glueCut_disjoint P_L P_L a)
  have hRsq : ‖x‖ ^ 2 =
      (∑' I : ↑{I ∈ P_R.segments | I ⊆ Set.Iic a}, (x.segmentSum I.1) ^ 2) +
      (∑' I : ↑{I ∈ P_R.segments | I ⊆ Set.Ici (a + 1)}, (x.segmentSum I.1) ^ 2) := by
    rw [← hnormR, partitionNorm_sq,
      congrArg (fun S : Set (Set ℕ) ↦ ∑' I : S, (x.segmentSum I.1) ^ 2) hunionR]
    exact tsum_sq_partition_union x P_R
      {I ∈ P_R.segments | I ⊆ Set.Iic a} {I ∈ P_R.segments | I ⊆ Set.Ici (a + 1)}
      (fun _ h ↦ h.1) (fun _ h ↦ h.1) (SeqPartition.glueCut_disjoint P_R P_R a)
  have hLRsq : (SeqPartition.glueCut P_L P_R a).partitionNorm x ^ 2 =
      (∑' I : ↑{I ∈ P_L.segments | I ⊆ Set.Iic a}, (x.segmentSum I.1) ^ 2) +
      (∑' I : ↑{I ∈ P_R.segments | I ⊆ Set.Ici (a + 1)}, (x.segmentSum I.1) ^ 2) := by
    rw [partitionNorm_sq]
    exact tsum_sq_partition_union x (SeqPartition.glueCut P_L P_R a)
      {I ∈ P_L.segments | I ⊆ Set.Iic a} {I ∈ P_R.segments | I ⊆ Set.Ici (a + 1)}
      (fun _ h ↦ Set.mem_union_left _ h) (fun _ h ↦ Set.mem_union_right _ h)
      (SeqPartition.glueCut_disjoint P_L P_R a)
  have hRLsq : (SeqPartition.glueCut P_R P_L a).partitionNorm x ^ 2 =
      (∑' I : ↑{I ∈ P_R.segments | I ⊆ Set.Iic a}, (x.segmentSum I.1) ^ 2) +
      (∑' I : ↑{I ∈ P_L.segments | I ⊆ Set.Ici (a + 1)}, (x.segmentSum I.1) ^ 2) := by
    rw [partitionNorm_sq]
    exact tsum_sq_partition_union x (SeqPartition.glueCut P_R P_L a)
      {I ∈ P_R.segments | I ⊆ Set.Iic a} {I ∈ P_L.segments | I ⊆ Set.Ici (a + 1)}
      (fun _ h ↦ Set.mem_union_left _ h) (fun _ h ↦ Set.mem_union_right _ h)
      (SeqPartition.glueCut_disjoint P_R P_L a)
  have h1 : (SeqPartition.glueCut P_L P_R a).partitionNorm x ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (partitionNorm_nonneg x _) (partitionNorm_le_norm x _) 2
  have h2 : (SeqPartition.glueCut P_R P_L a).partitionNorm x ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (partitionNorm_nonneg x _) (partitionNorm_le_norm x _) 2
  have hsq_eq : (SeqPartition.glueCut P_L P_R a).partitionNorm x ^ 2 = ‖x‖ ^ 2 := by
    linarith [hLsq, hRsq, hLRsq, hRLsq]
  exact le_antisymm (partitionNorm_le_norm x _)
    (le_of_sq_le_sq hsq_eq.ge (partitionNorm_nonneg x _))

end SegmentJamesSpace

end PaperLib

end
