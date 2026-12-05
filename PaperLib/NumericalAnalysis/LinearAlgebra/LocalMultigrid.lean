module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Multigrid

/-!
# Local Multilevel Preconditioning, Five-Level Smoothing Hierarchy, and BEK Complexity

Domain-agnostic Layer 3 foundations built on `Matrix.twoGridErrorMatrix`, `Matrix.energyQuad`,
`Matrix.amgCoarseMatrix`, `Matrix.diagPart`, `Matrix.strictLowerNegPart`,
`Matrix.strictUpperNegPart`, and `Matrix.gaussSeidelMatrix`.
-/

@[expose] public section
namespace Matrix

private theorem range_succ_eq_insert_Icc (J : ℕ) :
    Finset.range (J + 1) = insert 0 (Finset.Icc 1 J) := by
  ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

/-! ### 1. Multilevel node hierarchy and proportional local smoothing -/

section MultilevelHierarchy
variable {α : Type*} [DecidableEq α]

/-- Multilevel node hierarchy with `nodes j = nodes (j - 1) ∪ fineNodes j` disjointly. -/
class IsMultilevelNodeHierarchy (nodes fineNodes : ℕ → Finset α) (J : ℕ) : Prop where
  /-- Newly introduced fine nodes at level `j` are disjoint from previous-level nodes. -/
  fineNodes_disjoint : ∀ j, 0 < j → j ≤ J → Disjoint (nodes (j - 1)) (fineNodes j)
  /-- Level-`j` nodes are the union of level-`(j - 1)` nodes and level-`j` fine nodes. -/
  nodes_succ : ∀ j, 0 < j → j ≤ J → nodes j = nodes (j - 1) ∪ fineNodes j

@[simp, grind =] theorem isMultilevelNodeHierarchy_iff (n f : ℕ → Finset α) (J : ℕ) :
    IsMultilevelNodeHierarchy n f J ↔ (∀ j, 0 < j → j ≤ J → Disjoint (n (j - 1)) (f j)) ∧
      (∀ j, 0 < j → j ≤ J → n j = n (j - 1) ∪ f j) :=
  ⟨fun h ↦ ⟨h.fineNodes_disjoint, h.nodes_succ⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

namespace IsMultilevelNodeHierarchy
variable {n f : ℕ → Finset α} {J : ℕ}
/-- Truncating a multilevel node hierarchy to depth `J' ≤ J` preserves it. -/
theorem mono (h : IsMultilevelNodeHierarchy n f J) {J' : ℕ} (hJ' : J' ≤ J) :
    IsMultilevelNodeHierarchy n f J' :=
  ⟨fun j h0 hj ↦ h.fineNodes_disjoint j h0 (hj.trans hJ'),
   fun j h0 hj ↦ h.nodes_succ j h0 (hj.trans hJ')⟩

/-- Previous-level nodes lie in `n j` (`0 < j ≤ J`). -/
theorem nodes_subset_succ (h : IsMultilevelNodeHierarchy n f J) {j : ℕ} (h0 : 0 < j) (hj : j ≤ J) :
    n (j - 1) ⊆ n j := by rw [h.nodes_succ j h0 hj]; exact Finset.subset_union_left

/-- Fine nodes at level `j` lie in `n j` (`0 < j ≤ J`). -/
theorem fineNodes_subset (h : IsMultilevelNodeHierarchy n f J) {j : ℕ} (h0 : 0 < j) (hj : j ≤ J) :
    f j ⊆ n j := by rw [h.nodes_succ j h0 hj]; exact Finset.subset_union_right

/-- Nestedness of node sets: `n j ⊆ n k` for `j ≤ k ≤ J`. -/
theorem nodes_mono (h : IsMultilevelNodeHierarchy n f J) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ J) :
    n j ⊆ n k := by
  induction k with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hjk; exact Finset.Subset.rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hk)).trans
        (h.nodes_subset_succ (Nat.succ_pos m) hk)

/-- Monotonicity of node cardinalities across levels `j ≤ k ≤ J`. -/
theorem nodes_card_mono (h : IsMultilevelNodeHierarchy n f J) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ J) :
    (n j).card ≤ (n k).card := Finset.card_le_card (h.nodes_mono hjk hk)

/-- Additive cardinality recurrence `|N_j| = |N_{j-1}| + |N_j^f|` (`0 < j ≤ J`). -/
theorem nodes_card_succ (h : IsMultilevelNodeHierarchy n f J) {j : ℕ} (h0 : 0 < j) (hj : j ≤ J) :
    (n j).card = (n (j - 1)).card + (f j).card := by
  rw [h.nodes_succ j h0 hj, Finset.card_union_of_disjoint (h.fineNodes_disjoint j h0 hj)]

/-- Fine-node cardinality equals `|N_j| - |N_{j-1}|` in `ℕ` (`0 < j ≤ J`). -/
theorem fineNodes_card_eq_sub (h : IsMultilevelNodeHierarchy n f J) {j : ℕ} (h0 : 0 < j)
    (hj : j ≤ J) : (f j).card = (n j).card - (n (j - 1)).card := by
  have := h.nodes_card_succ h0 hj; omega

/-- Subtraction-free telescoping sum `|N_0| + ∑_{j=1}^J |N_j^f| = |N_J|`. -/
theorem card_nodes_zero_add_sum_fineNodes (h : IsMultilevelNodeHierarchy n f J) :
    (n 0).card + ∑ j ∈ Finset.Icc 1 J, (f j).card = (n J).card := by
  induction J with
  | zero => simp
  | succ m ih =>
    have hprev := ih (h.mono (Nat.le_succ m))
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have hc : (n (m + 1)).card = (n m).card + (f (m + 1)).card := by
      simpa using h.nodes_card_succ (Nat.succ_pos m) le_rfl
    omega

/-- Exact telescoping sum in `ℕ`: `∑_{j=1}^J |N_j^f| = |N_J| - |N_0|`. -/
theorem sum_fineNodes_card_eq_sub (h : IsMultilevelNodeHierarchy n f J) :
    ∑ j ∈ Finset.Icc 1 J, (f j).card = (n J).card - (n 0).card := by
  have := h.card_nodes_zero_add_sum_fineNodes; omega

/-- Proportional local smoothing total work bound in `ℕ` over `1 ≤ j ≤ J`. -/
theorem sum_card_le_of_proportional_nat (h : IsMultilevelNodeHierarchy n f J) {X : ℕ → Finset α}
    {C : ℕ} (hprop : ∀ j ∈ Finset.Icc 1 J, (X j).card ≤ C * (f j).card) :
    ∑ j ∈ Finset.Icc 1 J, (X j).card ≤ C * ((n J).card - (n 0).card) :=
  (Finset.sum_le_sum hprop).trans_eq (by rw [← Finset.mul_sum, h.sum_fineNodes_card_eq_sub])

/-- Optimal `O(N_J)` total smoothing work in `ℕ` (including level `0`). -/
theorem sum_card_range_le_of_proportional_nat (h : IsMultilevelNodeHierarchy n f J)
    {X : ℕ → Finset α} {C : ℕ} (h0 : (X 0).card ≤ (n 0).card) (hC : 1 ≤ C)
    (hprop : ∀ j ∈ Finset.Icc 1 J, (X j).card ≤ C * (f j).card) :
    ∑ j ∈ Finset.range (J + 1), (X j).card ≤ C * (n J).card - (C - 1) * (n 0).card := by
  rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp)]
  have h1 := h.sum_card_le_of_proportional_nat hprop; have h2 := Nat.mul_sub C (n J).card (n 0).card
  have hC0 : (C - 1) * (n 0).card + (n 0).card = C * (n 0).card := by
    rw [show (C - 1) * (n 0).card + (n 0).card = (C - 1 + 1) * (n 0).card by ring,
      Nat.sub_add_cancel hC]
  have hCN := Nat.mul_le_mul_left C (h.nodes_card_mono (Nat.zero_le J) le_rfl); omega

/-- Proportional local smoothing total work bound in `ℝ` over `1 ≤ j ≤ J`. -/
theorem sum_card_le_of_proportional (h : IsMultilevelNodeHierarchy n f J) {X : ℕ → Finset α}
    {C : ℝ} (hprop : ∀ j ∈ Finset.Icc 1 J, ((X j).card : ℝ) ≤ C * ((f j).card : ℝ)) :
    ∑ j ∈ Finset.Icc 1 J, ((X j).card : ℝ) ≤ C * (((n J).card : ℝ) - ((n 0).card : ℝ)) := by
  have hs : ((n 0).card : ℝ) + ∑ j ∈ Finset.Icc 1 J, ((f j).card : ℝ) = ((n J).card : ℝ) := by
    exact_mod_cast h.card_nodes_zero_add_sum_fineNodes
  exact (Finset.sum_le_sum hprop).trans_eq (by
    rw [← Finset.mul_sum, show ∑ j ∈ Finset.Icc 1 J, ((f j).card : ℝ) =
      ((n J).card : ℝ) - ((n 0).card : ℝ) by linarith])

/-- Sharp `O(N_J)` total smoothing bound in `ℝ` including level `0`. -/
theorem sum_card_range_le_of_proportional (h : IsMultilevelNodeHierarchy n f J) {X : ℕ → Finset α}
    {C : ℝ} (h0 : ((X 0).card : ℝ) ≤ ((n 0).card : ℝ))
    (hprop : ∀ j ∈ Finset.Icc 1 J, ((X j).card : ℝ) ≤ C * ((f j).card : ℝ)) :
    ∑ j ∈ Finset.range (J + 1), ((X j).card : ℝ) ≤
      C * ((n J).card : ℝ) - (C - 1) * ((n 0).card : ℝ) := by
  rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp)]
  linarith [h.sum_card_le_of_proportional hprop]
end IsMultilevelNodeHierarchy
end MultilevelHierarchy

/-! ### 2. Five-level local smoothing hierarchy and support-based sets -/

section FiveLevelHierarchy
/-- The five multilevel smoothing families ordered by inclusion: `hb < bpx < bek < onering < mg`. -/
inductive LocalSmootherKind : Type | hb | bpx | bek | onering | mg deriving DecidableEq, Repr
namespace LocalSmootherKind
/-- Integer rank of `LocalSmootherKind` (`hb ↦ 0, ..., mg ↦ 4`). -/
def rank : LocalSmootherKind → ℕ
  | .hb => 0 | .bpx => 1 | .bek => 2 | .onering => 3 | .mg => 4

/-- Injectivity of `LocalSmootherKind.rank`. -/
theorem rank_injective : Function.Injective rank := fun a b h ↦ by
  cases a <;> cases b <;> simp_all [rank]

/-- Computable linear order `hb < bpx < bek < onering < mg` on `LocalSmootherKind`. -/
instance : LinearOrder LocalSmootherKind where
  le a b := a.rank ≤ b.rank; lt a b := a.rank < b.rank
  le_refl _ := Nat.le_refl _; le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge _ _ := Nat.lt_iff_le_and_not_ge
  le_antisymm _ _ h1 h2 := rank_injective (Nat.le_antisymm h1 h2)
  le_total a b := Nat.le_total a.rank b.rank
  toDecidableLE a b := inferInstanceAs (Decidable (a.rank ≤ b.rank))
  toDecidableLT a b := inferInstanceAs (Decidable (a.rank < b.rank))
  toDecidableEq := inferInstance

@[simp] theorem hb_le (k : LocalSmootherKind) : .hb ≤ k := Nat.zero_le k.rank

@[simp] theorem le_mg (k : LocalSmootherKind) : k ≤ .mg := by cases k <;> decide
end LocalSmootherKind
variable {α : Type*}
section SmoothingSelectors
variable (n h b k o : ℕ → Finset α)
/-- Selects the level-`j` smoothing node set associated with a `LocalSmootherKind`. -/
def smoothingNodes : LocalSmootherKind → ℕ → Finset α
  | .hb => h | .bpx => b | .bek => k | .onering => o | .mg => n

theorem smoothingNodes_def (kind : LocalSmootherKind) (j : ℕ) : smoothingNodes n h b k o kind j =
    match kind with | .hb => h j | .bpx => b j | .bek => k j | .onering => o j | .mg => n j := by
  cases kind <;> rfl

@[simp, grind =] theorem smoothingNodes_hb (j : ℕ) : smoothingNodes n h b k o .hb j = h j := rfl

@[simp, grind =] theorem smoothingNodes_bpx (j : ℕ) : smoothingNodes n h b k o .bpx j = b j := rfl

@[simp, grind =] theorem smoothingNodes_bek (j : ℕ) : smoothingNodes n h b k o .bek j = k j := rfl

@[simp, grind =] theorem smoothingNodes_onering (j : ℕ) :
    smoothingNodes n h b k o .onering j = o j := rfl

@[simp, grind =] theorem smoothingNodes_mg (j : ℕ) : smoothingNodes n h b k o .mg j = n j := rfl

/-- Fraction `|X_j(kind)| / |N_j|` of level-`j` nodes smoothed by `kind` (`0` if `n j = ∅`). -/
noncomputable def smoothingRatio (kind : LocalSmootherKind) (j : ℕ) : ℝ :=
  ((smoothingNodes n h b k o kind j).card : ℝ) / ((n j).card : ℝ)

theorem smoothingRatio_def (kind : LocalSmootherKind) (j : ℕ) : smoothingRatio n h b k o kind j =
    ((smoothingNodes n h b k o kind j).card : ℝ) / ((n j).card : ℝ) := rfl

/-- On any nonempty level `n j`, classical multigrid has smoothing ratio `1`. -/
theorem smoothingRatio_mg_of_nonempty {j : ℕ} (hne : (n j).Nonempty) :
    smoothingRatio n h b k o .mg j = 1 := by
  rw [smoothingRatio_def, smoothingNodes_mg]; exact div_self (Nat.cast_ne_zero.mpr hne.card_pos.ne')
end SmoothingSelectors

/-- Five-level local smoothing hierarchy (`hb = fine` and `hb ⊆ bpx ⊆ bek ⊆ oneRing ⊆ nodes`). -/
class IsLocalSmoothingHierarchy [DecidableEq α]
    (nodes fineNodes hbNodes bpxNodes bekNodes oneRingNodes : ℕ → Finset α) (J : ℕ) : Prop
    extends IsMultilevelNodeHierarchy nodes fineNodes J where
  /-- HB smoothing nodes coincide with fine nodes. -/
  hb_eq_fine : ∀ j, 0 < j → j ≤ J → hbNodes j = fineNodes j
  /-- HB smoothing nodes are contained in BPX smoothing nodes. -/
  hb_subset_bpx : ∀ j, 0 < j → j ≤ J → hbNodes j ⊆ bpxNodes j
  /-- BPX smoothing nodes are contained in BEK smoothing nodes. -/
  bpx_subset_bek : ∀ j, 0 < j → j ≤ J → bpxNodes j ⊆ bekNodes j
  /-- BEK smoothing nodes are contained in one-ring smoothing nodes. -/
  bek_subset_oneRing : ∀ j, 0 < j → j ≤ J → bekNodes j ⊆ oneRingNodes j
  /-- One-ring smoothing nodes are contained in all level-`j` nodes. -/
  oneRing_subset_nodes : ∀ j, 0 < j → j ≤ J → oneRingNodes j ⊆ nodes j

@[simp, grind =] theorem isLocalSmoothingHierarchy_iff [DecidableEq α]
    (n f h b k o : ℕ → Finset α) (J : ℕ) : IsLocalSmoothingHierarchy n f h b k o J ↔
      IsMultilevelNodeHierarchy n f J ∧ (∀ j, 0 < j → j ≤ J → h j = f j) ∧
      (∀ j, 0 < j → j ≤ J → h j ⊆ b j) ∧ (∀ j, 0 < j → j ≤ J → b j ⊆ k j) ∧
      (∀ j, 0 < j → j ≤ J → k j ⊆ o j) ∧ (∀ j, 0 < j → j ≤ J → o j ⊆ n j) :=
  ⟨fun H ↦ ⟨H.toIsMultilevelNodeHierarchy, H.hb_eq_fine, H.hb_subset_bpx, H.bpx_subset_bek,
      H.bek_subset_oneRing, H.oneRing_subset_nodes⟩,
   fun ⟨h0, h1, h2, h3, h4, h5⟩ ↦
      @IsLocalSmoothingHierarchy.mk _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5⟩

namespace IsLocalSmoothingHierarchy
variable [DecidableEq α] {n f h b k o : ℕ → Finset α} {J : ℕ}
/-- Monotonicity across the five-level smoothing chain for `0 < j ≤ J`. -/
theorem smoothingNodes_mono (H : IsLocalSmoothingHierarchy n f h b k o J) {j : ℕ} (h0 : 0 < j)
    (hj : j ≤ J) {k₁ k₂ : LocalSmootherKind} (hk : k₁ ≤ k₂) :
    smoothingNodes n h b k o k₁ j ⊆ smoothingNodes n h b k o k₂ j := by
  have h12 := H.hb_subset_bpx j h0 hj; have h23 := H.bpx_subset_bek j h0 hj
  have h34 := H.bek_subset_oneRing j h0 hj; have h45 := H.oneRing_subset_nodes j h0 hj
  cases k₁ <;> cases k₂ <;> first
    | exact absurd hk (by decide) | exact Finset.Subset.rfl | exact h12 | exact h23 | exact h34
    | exact h45 | exact h12.trans h23 | exact h23.trans h34 | exact h34.trans h45
    | exact (h12.trans h23).trans h34 | exact (h23.trans h34).trans h45
    | exact ((h12.trans h23).trans h34).trans h45

/-- Monotonicity of smoothed-to-total DOF ratios across `LocalSmootherKind`. -/
theorem smoothingRatio_mono (H : IsLocalSmoothingHierarchy n f h b k o J) {j : ℕ} (h0 : 0 < j)
    (hj : j ≤ J) {k₁ k₂ : LocalSmootherKind} (hk : k₁ ≤ k₂) :
    smoothingRatio n h b k o k₁ j ≤ smoothingRatio n h b k o k₂ j :=
  div_le_div_of_nonneg_right
    (by exact_mod_cast Finset.card_le_card (H.smoothingNodes_mono h0 hj hk)) (Nat.cast_nonneg _)

/-- Every local smoother's ratio is bounded above by `1` for `0 < j ≤ J`. -/
theorem smoothingRatio_le_one (H : IsLocalSmoothingHierarchy n f h b k o J) {j : ℕ} (h0 : 0 < j)
    (hj : j ≤ J) (kind : LocalSmootherKind) : smoothingRatio n h b k o kind j ≤ 1 := by
  rw [smoothingRatio_def]; rcases (n j).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · rw [div_le_one (Nat.cast_pos.mpr hne.card_pos)]
    exact_mod_cast Finset.card_le_card (H.smoothingNodes_mono h0 hj (LocalSmootherKind.le_mg kind))
end IsLocalSmoothingHierarchy

section SupportSets
variable {β : Type*} [DecidableEq β]
section SupportFilters
variable (n : ℕ → Finset α) (s : ℕ → α → Finset β) (r : ℕ → Finset β)
/-- Nodes at level `j` whose basis support is contained in `r j` (DOF-2 / BPX). -/
def supportContainedNodes (j : ℕ) : Finset α := (n j).filter fun i ↦ s j i ⊆ r j

theorem supportContainedNodes_def (j : ℕ) :
    supportContainedNodes n s r j = (n j).filter fun i ↦ s j i ⊆ r j := rfl

/-- Nodes at level `j` whose basis support intersects `r j` (BEK / ONERING). -/
def supportIntersectNodes (j : ℕ) : Finset α := (n j).filter fun i ↦ ¬ Disjoint (s j i) (r j)

theorem supportIntersectNodes_def (j : ℕ) :
    supportIntersectNodes n s r j = (n j).filter fun i ↦ ¬ Disjoint (s j i) (r j) := rfl
end SupportFilters
@[simp, grind =] theorem mem_supportContainedNodes {n : ℕ → Finset α} {s : ℕ → α → Finset β}
    {r : ℕ → Finset β} {j : ℕ} {i : α} :
    i ∈ supportContainedNodes n s r j ↔ i ∈ n j ∧ s j i ⊆ r j := by
  rw [supportContainedNodes_def, Finset.mem_filter]

@[simp, grind =] theorem mem_supportIntersectNodes {n : ℕ → Finset α} {s : ℕ → α → Finset β}
    {r : ℕ → Finset β} {j : ℕ} {i : α} :
    i ∈ supportIntersectNodes n s r j ↔ i ∈ n j ∧ ¬ Disjoint (s j i) (r j) := by
  rw [supportIntersectNodes_def, Finset.mem_filter]

/-- Support/mesh-intersection family of local smoothing node sets indexed by `LocalSmootherKind`. -/
def localSmoothingSetsOfSupport (n f : ℕ → Finset α) (s : ℕ → α → Finset β)
    (marked ref : ℕ → Finset β) : LocalSmootherKind → ℕ → Finset α
  | .hb => f | .bpx => supportContainedNodes n s ref | .bek => supportIntersectNodes n s marked
  | .onering => supportIntersectNodes n s ref | .mg => n

/-- Support-based constructor for `IsLocalSmoothingHierarchy`. -/
theorem isLocalSmoothingHierarchy_of_support [DecidableEq α] {n f : ℕ → Finset α}
    {s : ℕ → α → Finset β} {marked ref : ℕ → Finset β} {J : ℕ}
    (hH : IsMultilevelNodeHierarchy n f J) (hm : ∀ j, 0 < j → j ≤ J → marked j ⊆ ref j)
    (hf : ∀ j, 0 < j → j ≤ J → ∀ i ∈ f j, s j i ⊆ ref j)
    (ho : ∀ j, 0 < j → j ≤ J → ∀ i ∈ n j, s j i ⊆ ref j → ¬ Disjoint (s j i) (marked j)) :
    IsLocalSmoothingHierarchy n f f (supportContainedNodes n s ref)
      (supportIntersectNodes n s marked) (supportIntersectNodes n s ref) J :=
  { toIsMultilevelNodeHierarchy := hH, hb_eq_fine := fun _ _ _ ↦ rfl,
    hb_subset_bpx := fun j h0 hj i hi ↦
      mem_supportContainedNodes.mpr ⟨hH.fineNodes_subset h0 hj hi, hf j h0 hj i hi⟩,
    bpx_subset_bek := fun j h0 hj i hi ↦
      let ⟨h1, h2⟩ := mem_supportContainedNodes.mp hi
      mem_supportIntersectNodes.mpr ⟨h1, ho j h0 hj i h1 h2⟩,
    bek_subset_oneRing := fun j h0 hj _ hi ↦
      let ⟨h1, h2⟩ := mem_supportIntersectNodes.mp hi
      mem_supportIntersectNodes.mpr ⟨h1, fun hd ↦ h2 (hd.mono_right (hm j h0 hj))⟩,
    oneRing_subset_nodes := fun _ _ _ _ hi ↦ (mem_supportIntersectNodes.mp hi).1 }
end SupportSets
end FiveLevelHierarchy

/-! ### 3. Additive BPX / HB operators, prolongation chains, symmetric Gauss–Seidel, & 2×2 blocks -/

section AdditiveBPXAndMatrixOperators
/-- Level-`j` BPX scaling weight `2 ^ (j * (d - 2))` in spatial dimension `d`. -/
noncomputable def bpxLevelWeight (d j : ℕ) : ℝ := (2 : ℝ) ^ ((j : ℤ) * ((d : ℤ) - 2))

theorem bpxLevelWeight_def (d j : ℕ) : bpxLevelWeight d j =
    (2 : ℝ) ^ ((j : ℤ) * ((d : ℤ) - 2)) := rfl

@[simp, grind =] theorem bpxLevelWeight_zero (d : ℕ) :
    bpxLevelWeight d 0 = 1 := by simp [bpxLevelWeight_def]

@[simp, grind =] theorem bpxLevelWeight_two (j : ℕ) :
    bpxLevelWeight 2 j = 1 := by simp [bpxLevelWeight_def]

@[simp, grind =] theorem bpxLevelWeight_three (j : ℕ) : bpxLevelWeight 3 j = (2 : ℝ) ^ j := by
  rw [bpxLevelWeight_def, show (j : ℤ) * ((3 : ℕ) - 2 : ℤ) = (j : ℤ) by omega, zpow_natCast]

/-- Positivity of `Matrix.bpxLevelWeight`. -/
theorem bpxLevelWeight_pos (d j : ℕ) : 0 < bpxLevelWeight d j := by
  rw [bpxLevelWeight_def]; positivity

/-- Nonnegativity of `Matrix.bpxLevelWeight`. -/
theorem bpxLevelWeight_nonneg (d j : ℕ) : 0 ≤ bpxLevelWeight d j := (bpxLevelWeight_pos d j).le
section AdditiveQuad
variable {α : Type*}
/-- Additive BPX/HB quadratic form `∑_{j=0}^J 2^{j(d-2)} ∑_{i ∈ X j} (coeff j i) ^ 2`. -/
noncomputable def additiveBPXQuad (d J : ℕ) (X : ℕ → Finset α) (coeff : ℕ → α → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), bpxLevelWeight d j * ∑ i ∈ X j, (coeff j i) ^ 2

theorem additiveBPXQuad_def (d J : ℕ) (X : ℕ → Finset α) (coeff : ℕ → α → ℝ) :
    additiveBPXQuad d J X coeff =
      ∑ j ∈ Finset.range (J + 1), bpxLevelWeight d j * ∑ i ∈ X j, (coeff j i) ^ 2 := rfl

@[simp, grind =] theorem additiveBPXQuad_zero_coeff (d J : ℕ) (X : ℕ → Finset α) :
    additiveBPXQuad d J X (fun _ _ ↦ 0) = 0 := by simp [additiveBPXQuad_def]

/-- Nonnegativity of `Matrix.additiveBPXQuad`. -/
theorem additiveBPXQuad_nonneg (d J : ℕ) (X : ℕ → Finset α) (coeff : ℕ → α → ℝ) :
    0 ≤ additiveBPXQuad d J X coeff := Finset.sum_nonneg fun j _ ↦
  mul_nonneg (bpxLevelWeight_nonneg d j) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Loewner monotonicity of `additiveBPXQuad` under subset inclusion `X j ⊆ Y j`. -/
theorem additiveBPXQuad_mono {d J : ℕ} {X Y : ℕ → Finset α} (hXY : ∀ j ≤ J, X j ⊆ Y j)
    (coeff : ℕ → α → ℝ) : additiveBPXQuad d J X coeff ≤ additiveBPXQuad d J Y coeff :=
  Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (hXY j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      fun _ _ _ ↦ sq_nonneg _) (bpxLevelWeight_nonneg d j)

/-- Two-sided Loewner sandwich (`HB ≤ local BPX ≤ global BPX`). -/
theorem additiveBPXQuad_hb_le_local_le_global {d J : ℕ} {hbNodes X nodes : ℕ → Finset α}
    (h1 : ∀ j ≤ J, hbNodes j ⊆ X j) (h2 : ∀ j ≤ J, X j ⊆ nodes j) (coeff : ℕ → α → ℝ) :
    additiveBPXQuad d J hbNodes coeff ≤ additiveBPXQuad d J X coeff ∧
      additiveBPXQuad d J X coeff ≤ additiveBPXQuad d J nodes coeff :=
  ⟨additiveBPXQuad_mono h1 coeff, additiveBPXQuad_mono h2 coeff⟩
end AdditiveQuad
section CompositeProlongationAndMatrixBPX
section Chain
variable {R : Type*} {I : ℕ → Type*} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
/-- Composite prolongation matrix `P_j^{j + m} = P_{j+m-1}^{j+m} * ... * P_j^{j+1}`. -/
def compositeProlongation [Semiring R] (P : ∀ k, Matrix (I (k + 1)) (I k) R) (j : ℕ) :
    ∀ m : ℕ, Matrix (I (j + m)) (I j) R
  | 0 => 1 | m + 1 => P (j + m) * compositeProlongation P j m

@[simp, grind =] theorem compositeProlongation_zero [Semiring R]
    (P : ∀ k, Matrix (I (k + 1)) (I k) R) (j : ℕ) : compositeProlongation P j 0 = 1 := rfl

@[simp, grind =] theorem compositeProlongation_succ [Semiring R]
    (P : ∀ k, Matrix (I (k + 1)) (I k) R) (j m : ℕ) :
    compositeProlongation P j (m + 1) = P (j + m) * compositeProlongation P j m := rfl

/-- Full column rank (`mulVec` injectivity) is preserved along the composite prolongation chain. -/
theorem compositeProlongation_mulVec_injective [CommSemiring R]
    {P : ∀ k, Matrix (I (k + 1)) (I k) R} (hP : ∀ k, Function.Injective (P k).mulVec) (j m : ℕ) :
    Function.Injective (compositeProlongation P j m).mulVec := by
  induction m with
  | zero => intro x y hxy; simpa [one_mulVec] using hxy
  | succ m ih => intro x y hxy; rw [compositeProlongation_succ, ← mulVec_mulVec,
      ← mulVec_mulVec] at hxy; exact ih (hP (j + m) hxy)
end Chain

variable {I_top : Type*} {I : ℕ → Type*} [∀ j, Fintype (I j)]
section RingMatrixOps
variable {R : Type*} [CommRing R] (J : ℕ) (P : ∀ j, Matrix I_top (I j) R)
/-- Additive multilevel preconditioner with explicit smoothers `∑_{j=0}^J P_j * G_j * P_jᵀ`. -/
def matrixSmootherPreconditioner (G : ∀ j, Matrix (I j) (I j) R) : Matrix I_top I_top R :=
  ∑ j ∈ Finset.range (J + 1), P j * G j * (P j)ᵀ

theorem matrixSmootherPreconditioner_def (G : ∀ j, Matrix (I j) (I j) R) :
    matrixSmootherPreconditioner J P G = ∑ j ∈ Finset.range (J + 1), P j * G j * (P j)ᵀ := rfl

/-- Symmetry preservation of `matrixSmootherPreconditioner`. -/
theorem isSymm_matrixSmootherPreconditioner {G : ∀ j, Matrix (I j) (I j) R}
    (hG : ∀ j ≤ J, (G j).IsSymm) : (matrixSmootherPreconditioner J P G).IsSymm := by
  rw [IsSymm, matrixSmootherPreconditioner_def, transpose_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [transpose_mul, transpose_mul, transpose_transpose,
    (hG j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).eq, Matrix.mul_assoc]

/-- Quadratic-form expansion of `matrixSmootherPreconditioner` via `Matrix.energyQuad`. -/
theorem energyQuad_matrixSmootherPreconditioner [Fintype I_top] (G : ∀ j, Matrix (I j) (I j) R)
    (u : I_top → R) : energyQuad (matrixSmootherPreconditioner J P G) u =
      ∑ j ∈ Finset.range (J + 1), energyQuad (G j) ((P j)ᵀ *ᵥ u) := by
  rw [energyQuad_apply, matrixSmootherPreconditioner_def, sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [energyQuad_apply, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
end RingMatrixOps

/-- `matrixSmootherPreconditioner` is positive semidefinite over `ℝ` when every `G j` is PSD. -/
theorem posSemidef_matrixSmootherPreconditioner [Finite I_top] (J : ℕ)
    (P : ∀ j, Matrix I_top (I j) ℝ) {G : ∀ j, Matrix (I j) (I j) ℝ}
    (hG : ∀ j ≤ J, (G j).PosSemidef) : (matrixSmootherPreconditioner J P G).PosSemidef :=
  posSemidef_sum _ fun j hj ↦ by simpa [conjTranspose_eq_transpose_of_trivial] using
    (hG j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mul_mul_conjTranspose_same (P j)

/-- Matrix BPX preconditioner `∑_{j=0}^J 2^{j(d-2)} • (P_j * P_jᵀ)`. -/
noncomputable def matrixBPXPreconditioner (d J : ℕ) (P : ∀ j, Matrix I_top (I j) ℝ) :
    Matrix I_top I_top ℝ := ∑ j ∈ Finset.range (J + 1), bpxLevelWeight d j • (P j * (P j)ᵀ)

theorem matrixBPXPreconditioner_def (d J : ℕ) (P : ∀ j, Matrix I_top (I j) ℝ) :
    matrixBPXPreconditioner d J P =
      ∑ j ∈ Finset.range (J + 1), bpxLevelWeight d j • (P j * (P j)ᵀ) := rfl

/-- `matrixBPXPreconditioner` is always symmetric. -/
theorem isSymm_matrixBPXPreconditioner (d J : ℕ) (P : ∀ j, Matrix I_top (I j) ℝ) :
    (matrixBPXPreconditioner d J P).IsSymm := by
  rw [IsSymm, matrixBPXPreconditioner_def, transpose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [transpose_smul, transpose_mul, transpose_transpose]

/-- Quadratic-form expansion of `matrixBPXPreconditioner`. -/
theorem energyQuad_matrixBPXPreconditioner [Fintype I_top] (d J : ℕ)
    (P : ∀ j, Matrix I_top (I j) ℝ) (u : I_top → ℝ) : energyQuad (matrixBPXPreconditioner d J P) u =
      ∑ j ∈ Finset.range (J + 1), bpxLevelWeight d j * ∑ i : I j, ((P j)ᵀ *ᵥ u) i ^ 2 := by
  rw [energyQuad_apply, matrixBPXPreconditioner_def, sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, dotProduct]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm

/-- `matrixBPXPreconditioner` is always positive semidefinite over `ℝ`. -/
theorem posSemidef_matrixBPXPreconditioner [Finite I_top] (d J : ℕ)
    (P : ∀ j, Matrix I_top (I j) ℝ) : (matrixBPXPreconditioner d J P).PosSemidef := by
  have := Fintype.ofFinite I_top
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_matrixBPXPreconditioner d J P).eq) fun u ↦ ?_
  have hq := energyQuad_matrixBPXPreconditioner d J P u
  rw [energyQuad_apply] at hq; rw [star_trivial, hq]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (bpxLevelWeight_nonneg d j) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
end CompositeProlongationAndMatrixBPX

section SymmetricGaussSeidel
section TransposeHelpers
variable {I : Type*} [LinearOrder I]
private theorem diagPart_transpose {R : Type*} [Zero R] (A : Matrix I I R) :
    A.diagPartᵀ = A.diagPart := by rw [diagPart_def, diagonal_transpose]

private theorem strictLowerNegPart_transpose {R : Type*} [Neg R] [Zero R] (A : Matrix I I R) :
    A.strictLowerNegPartᵀ = Aᵀ.strictUpperNegPart := by
  ext i j; simp only [transpose_apply, strictLowerNegPart_apply, strictUpperNegPart_apply]

private theorem strictUpperNegPart_transpose {R : Type*} [Neg R] [Zero R] (A : Matrix I I R) :
    A.strictUpperNegPartᵀ = Aᵀ.strictLowerNegPart := by
  ext i j; simp only [transpose_apply, strictLowerNegPart_apply, strictUpperNegPart_apply]
end TransposeHelpers
variable {I : Type*} [LinearOrder I] [Fintype I]
section RingSGS
variable {R : Type*} [CommRing R]
/-- Backward Gauss–Seidel iteration matrix `(D - U)⁻¹ * L` of `A` (in `A = D - L - U`). -/
noncomputable def backwardGaussSeidelMatrix (A : Matrix I I R) : Matrix I I R :=
  (A.diagPart - A.strictUpperNegPart)⁻¹ * A.strictLowerNegPart

theorem backwardGaussSeidelMatrix_def (A : Matrix I I R) :
    A.backwardGaussSeidelMatrix = (A.diagPart - A.strictUpperNegPart)⁻¹ * A.strictLowerNegPart :=
  rfl

/-- Symmetric Gauss–Seidel preconditioner `(D - U)⁻¹ * D * (D - L)⁻¹` (`A = D - L - U`). -/
noncomputable def symmGaussSeidelPrecond (A : Matrix I I R) : Matrix I I R :=
  (A.diagPart - A.strictUpperNegPart)⁻¹ * A.diagPart * (A.diagPart - A.strictLowerNegPart)⁻¹

theorem symmGaussSeidelPrecond_def (A : Matrix I I R) : A.symmGaussSeidelPrecond =
    (A.diagPart - A.strictUpperNegPart)⁻¹ * A.diagPart *
      (A.diagPart - A.strictLowerNegPart)⁻¹ := rfl

/-- Symmetric Gauss–Seidel error propagation matrix `1 - symmGaussSeidelPrecond A * A`. -/
noncomputable def symmGaussSeidelErrorMatrix (A : Matrix I I R) : Matrix I I R :=
  1 - A.symmGaussSeidelPrecond * A

theorem symmGaussSeidelErrorMatrix_def (A : Matrix I I R) :
    A.symmGaussSeidelErrorMatrix = 1 - A.symmGaussSeidelPrecond * A := rfl

/-- Symmetry preservation: if `A` is symmetric, then `symmGaussSeidelPrecond A` is symmetric. -/
theorem isSymm_symmGaussSeidelPrecond {A : Matrix I I R} (hA : A.IsSymm) :
    A.symmGaussSeidelPrecond.IsSymm := by
  rw [IsSymm, symmGaussSeidelPrecond_def, transpose_mul, transpose_mul, diagPart_transpose,
    transpose_nonsing_inv, transpose_nonsing_inv, transpose_sub, transpose_sub, diagPart_transpose,
    strictLowerNegPart_transpose, strictUpperNegPart_transpose, hA.eq, Matrix.mul_assoc]

/-- `A`-self-adjointness of symmetric Gauss–Seidel error propagation. -/
theorem mul_symmGaussSeidelErrorMatrix_eq_transpose_mul {A : Matrix I I R} (hA : A.IsSymm) :
    A * A.symmGaussSeidelErrorMatrix = A.symmGaussSeidelErrorMatrixᵀ * A := by
  rw [symmGaussSeidelErrorMatrix_def, Matrix.mul_sub, Matrix.mul_one, transpose_sub, transpose_one,
    transpose_mul, hA.eq, (isSymm_symmGaussSeidelPrecond hA).eq, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc]

/-- Backward-times-forward factorization of symmetric Gauss–Seidel for unit `D - L`, `D - U`. -/
theorem symmGaussSeidelErrorMatrix_eq_mul_of_isUnit {A : Matrix I I R}
    (hL : IsUnit (A.diagPart - A.strictLowerNegPart))
    (hU : IsUnit (A.diagPart - A.strictUpperNegPart)) :
    A.symmGaussSeidelErrorMatrix = A.backwardGaussSeidelMatrix * A.gaussSeidelMatrix := by
  set D := A.diagPart with hD; set L := A.strictLowerNegPart with hL'
  set U := A.strictUpperNegPart with hU'
  have hA : A = D - L - U := eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A
  have hdL := (D - L).isUnit_iff_isUnit_det.mp hL; have hdU := (D - U).isUnit_iff_isUnit_det.mp hU
  have hG : A.symmGaussSeidelPrecond = (D - L)⁻¹ + (D - U)⁻¹ - (D - U)⁻¹ * A * (D - L)⁻¹ := by
    rw [symmGaussSeidelPrecond_def, ← hD, ← hL', ← hU']
    calc (D - U)⁻¹ * D * (D - L)⁻¹
      _ = (D - U)⁻¹ * ((D - U) + (D - L) - A) * (D - L)⁻¹ := by rw [hA]; congr 2; abel
      _ = ((D - U)⁻¹ * (D - U)) * (D - L)⁻¹ + (D - U)⁻¹ * ((D - L) * (D - L)⁻¹) -
            (D - U)⁻¹ * A * (D - L)⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
            Matrix.mul_assoc]
      _ = (D - L)⁻¹ + (D - U)⁻¹ - (D - U)⁻¹ * A * (D - L)⁻¹ := by
          rw [nonsing_inv_mul _ hdU, mul_nonsing_inv _ hdL, Matrix.one_mul, Matrix.mul_one]
  have hEf : A.gaussSeidelMatrix = 1 - (D - L)⁻¹ * A := by
    rw [gaussSeidelMatrix_def, ← hD, ← hL', ← hU', show U = (D - L) - A by rw [hA]; abel,
      Matrix.mul_sub, nonsing_inv_mul _ hdL]
  have hEb : A.backwardGaussSeidelMatrix = 1 - (D - U)⁻¹ * A := by
    rw [backwardGaussSeidelMatrix_def, ← hD, ← hL', ← hU', show L = (D - U) - A by rw [hA]; abel,
      Matrix.mul_sub, nonsing_inv_mul _ hdU]
  rw [symmGaussSeidelErrorMatrix_def, hG, hEf, hEb]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_assoc]; abel
end RingSGS

/-- Backward-times-forward factorization over any field `K` when `∀ i, A i i ≠ 0`. -/
theorem symmGaussSeidelErrorMatrix_eq_mul {K : Type*} [Field K] {A : Matrix I I K}
    (hdiag : ∀ i : I, A i i ≠ 0) :
    A.symmGaussSeidelErrorMatrix = A.backwardGaussSeidelMatrix * A.gaussSeidelMatrix := by
  have hLT : IsUnit (Aᵀ.diagPart - Aᵀ.strictLowerNegPart) :=
    (isMatrixSplitting_gaussSeidel (A := Aᵀ) (fun i ↦ by simpa using hdiag i)).isUnit
  have hUeq : A.diagPart - A.strictUpperNegPart = (Aᵀ.diagPart - Aᵀ.strictLowerNegPart)ᵀ := by
    rw [transpose_sub, diagPart_transpose, strictLowerNegPart_transpose, transpose_transpose]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  exact symmGaussSeidelErrorMatrix_eq_mul_of_isUnit (isMatrixSplitting_gaussSeidel hdiag).isUnit
    (by rw [hUeq, isUnit_iff_isUnit_det, det_transpose]
        exact (Aᵀ.diagPart - Aᵀ.strictLowerNegPart).isUnit_iff_isUnit_det.mp hLT)

/-- Positive-definiteness of symmetric Gauss–Seidel for `PosDef` matrices over `ℝ`. -/
theorem posDef_symmGaussSeidelPrecond {A : Matrix I I ℝ} (hA : A.PosDef) :
    A.symmGaussSeidelPrecond.PosDef := by
  have hd : ∀ i : I, 0 < A i i := fun i ↦ by
    have he := hA.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ)) (fun h0 ↦ by
      simpa using congr_fun h0 i)
    rwa [show star (Pi.single i (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single i (1 : ℝ)) = A i i by
      simp [dotProduct, mulVec, Pi.single_apply]] at he
  have hD : A.diagPart.PosDef := PosDef.of_dotProduct_mulVec_pos
    (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagPart_transpose]) fun x hx ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    simpa [diagPart_def, dotProduct, mulVec_diagonal, star_trivial] using
      lt_of_lt_of_le (show 0 < x i₀ * (A i₀ i₀ * x i₀) by nlinarith [hd i₀, mul_self_pos.mpr hi₀])
        (Finset.single_le_sum (fun i _ ↦ show 0 ≤ x i * (A i i * x i) by
          nlinarith [hd i, sq_nonneg (x i)]) (Finset.mem_univ i₀))
  have hdL := (A.diagPart - A.strictLowerNegPart).isUnit_iff_isUnit_det.mp
    (isMatrixSplitting_gaussSeidel fun i ↦ (hd i).ne').isUnit
  have hSymm : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  rw [symmGaussSeidelPrecond_def,
    show (A.diagPart - A.strictUpperNegPart)⁻¹ = ((A.diagPart - A.strictLowerNegPart)⁻¹)ᴴ by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, transpose_sub,
        diagPart_transpose, strictLowerNegPart_transpose, hSymm]]
  exact hD.conjTranspose_mul_mul_same fun x y hxy ↦ by
    simpa only [mulVec_mulVec, mul_nonsing_inv _ hdL, one_mulVec] using
      congr_arg ((A.diagPart - A.strictLowerNegPart) *ᵥ ·) hxy
end SymmetricGaussSeidel

section HierarchicalBlocks
/-- Energy quadratic form expansion of `Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` on `Sum.elim u_c u_f`. -/
theorem energyQuad_fromBlocks_elim {I_c I_f R : Type*} [Fintype I_c] [Fintype I_f] [Semiring R]
    (A₁₁ : Matrix I_c I_c R) (A₁₂ : Matrix I_c I_f R) (A₂₁ : Matrix I_f I_c R)
    (A₂₂ : Matrix I_f I_f R) (u_c : I_c → R) (u_f : I_f → R) :
    energyQuad (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (Sum.elim u_c u_f) =
      energyQuad A₁₁ u_c + dotProduct u_c (A₁₂ *ᵥ u_f) +
        dotProduct u_f (A₂₁ *ᵥ u_c) + energyQuad A₂₂ u_f := by
  rw [energyQuad_apply, fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_def,
    Pi.add_apply, mul_add, Finset.sum_add_distrib, energyQuad_apply, mulVec, add_assoc]

section BlockOneRing
variable {I_c I_f R : Type*} [Fintype I_c] [Fintype I_f] [Zero R] [DecidableEq R]
/-- Coarse-node one-ring from the nonzero pattern of the coarse–fine subblock `A₁₂`. -/
def coarseOneRingOfBlock (A₁₂ : Matrix I_c I_f R) : Finset I_c :=
  Finset.univ.filter fun c ↦ (Finset.univ.filter fun f : I_f ↦ A₁₂ c f ≠ 0).Nonempty

theorem coarseOneRingOfBlock_def (A₁₂ : Matrix I_c I_f R) : coarseOneRingOfBlock A₁₂ =
    Finset.univ.filter fun c ↦ (Finset.univ.filter fun f : I_f ↦ A₁₂ c f ≠ 0).Nonempty := rfl

@[simp, grind =] theorem mem_coarseOneRingOfBlock (A₁₂ : Matrix I_c I_f R) (c : I_c) :
    c ∈ coarseOneRingOfBlock A₁₂ ↔ ∃ f : I_f, A₁₂ c f ≠ 0 := by
  rw [coarseOneRingOfBlock_def, Finset.mem_filter]; simp [Finset.Nonempty]

/-- Characterization of `coarseOneRingOfBlock` directly in `Matrix.fromBlocks`. -/
theorem mem_coarseOneRingOfBlock_iff_fromBlocks (A₁₁ : Matrix I_c I_c R) (A₁₂ : Matrix I_c I_f R)
    (A₂₁ : Matrix I_f I_c R) (A₂₂ : Matrix I_f I_f R) (c : I_c) : c ∈ coarseOneRingOfBlock A₁₂ ↔
      ∃ f : I_f, Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ (Sum.inl c) (Sum.inr f) ≠ 0 := by
  simp [mem_coarseOneRingOfBlock]
end BlockOneRing
end HierarchicalBlocks
end AdditiveBPXAndMatrixOperators

/-! ### 4. Algorithm 5.1 local multigrid V-cycle and error propagation -/

section LocalMultigridVcycle
section SubsetProjection
variable {I R : Type*} [DecidableEq I]
section Basic
variable [Zero R] [One R]
/-- Diagonal coordinate projector `R_X` keeping coordinates in `X : Finset I`. -/
def subsetProjMatrix (X : Finset I) : Matrix I I R := diagonal fun i ↦ if i ∈ X then 1 else 0

theorem subsetProjMatrix_def (X : Finset I) : (subsetProjMatrix X : Matrix I I R) =
    diagonal fun i ↦ if i ∈ X then 1 else 0 := rfl

@[simp, grind =] theorem subsetProjMatrix_univ [Fintype I] :
    (subsetProjMatrix (Finset.univ : Finset I) : Matrix I I R) = 1 := by
  ext i j; by_cases h : i = j <;> simp [subsetProjMatrix_def, h, Matrix.one_apply]

@[simp, grind =] theorem subsetProjMatrix_empty : (subsetProjMatrix (∅ : Finset I) : Matrix I I R)
    = 0 := by ext i j; by_cases h : i = j <;> simp [subsetProjMatrix_def, h]

/-- Symmetry of `subsetProjMatrix X`. -/
theorem isSymm_subsetProjMatrix (X : Finset I) : (subsetProjMatrix X : Matrix I I R).IsSymm := by
  rw [IsSymm, subsetProjMatrix_def, diagonal_transpose]
end Basic
/-- Idempotence of `subsetProjMatrix X`. -/
theorem subsetProjMatrix_mul_self [Fintype I] [Semiring R] (X : Finset I) :
    (subsetProjMatrix X : Matrix I I R) * subsetProjMatrix X = subsetProjMatrix X := by
  rw [subsetProjMatrix_def, diagonal_mul_diagonal]; congr 1; ext i
  by_cases hi : i ∈ X <;> simp [hi]

@[simp, grind =] theorem subsetProjMatrix_mulVec_apply [Fintype I] [Semiring R] (X : Finset I)
    (v : I → R) (i : I) : (subsetProjMatrix X *ᵥ v) i = if i ∈ X then v i else 0 := by
  rw [subsetProjMatrix_def, mulVec_diagonal]; by_cases hi : i ∈ X <;> simp [hi]
end SubsetProjection
section LocalAffineSmoother
variable {I R : Type*} [Fintype I] [DecidableEq I] [Ring R] (A B : Matrix I I R) (X : Finset I)
/-- Restricted affine local smoother on `X`: `u ↦ u + (R_X * B * R_X) *ᵥ (f - A *ᵥ u)`. -/
def localAffineSmoother (f u : I → R) : I → R :=
  u + (subsetProjMatrix X * B * subsetProjMatrix X) *ᵥ (f - A *ᵥ u)

theorem localAffineSmoother_def (f u : I → R) : localAffineSmoother A B X f u =
    u + (subsetProjMatrix X * B * subsetProjMatrix X) *ᵥ (f - A *ᵥ u) := rfl

/-- Coordinates outside `X` are left unchanged by `localAffineSmoother`. -/
theorem localAffineSmoother_apply_of_notMem (f u : I → R) {i : I} (hi : i ∉ X) :
    localAffineSmoother A B X f u i = u i := by
  rw [localAffineSmoother_def, Pi.add_apply, Matrix.mul_assoc, ← mulVec_mulVec,
    subsetProjMatrix_mulVec_apply]; simp [hi]

/-- Exact solutions `A *ᵥ u = f` are fixed points of `localAffineSmoother`. -/
theorem localAffineSmoother_fixed_of_mulVec_eq {f u : I → R} (hu : A *ᵥ u = f) :
    localAffineSmoother A B X f u = u := by simp [localAffineSmoother_def, hu]

/-- Single-step error propagation identity for `localAffineSmoother`. -/
theorem localAffineSmoother_sub_eq {f uStar : I → R} (hsol : A *ᵥ uStar = f) (u : I → R) :
    localAffineSmoother A B X f u - uStar =
      (1 - (subsetProjMatrix X * B * subsetProjMatrix X) * A) *ᵥ (u - uStar) := by
  rw [localAffineSmoother_def, show f - A *ᵥ u = -(A *ᵥ (u - uStar)) by
      rw [← hsol, mulVec_sub]; ext i; simp,
    mulVec_neg, mulVec_mulVec, sub_mulVec, one_mulVec]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; abel

/-- `s`-step error propagation identity for `localAffineSmoother`. -/
theorem localAffineSmoother_iterate_sub_eq {f uStar : I → R} (hsol : A *ᵥ uStar = f) (u : I → R)
    (s : ℕ) : (localAffineSmoother A B X f)^[s] u - uStar =
      (1 - (subsetProjMatrix X * B * subsetProjMatrix X) * A) ^ s *ᵥ (u - uStar) := by
  induction s with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', localAffineSmoother_sub_eq A B X hsol, ih,
      mulVec_mulVec, ← pow_succ']
end LocalAffineSmoother

section Vcycle
section RingVcycle
variable {I : ℕ → Type*} {R : Type*} [∀ k, Fintype (I k)] [Ring R]
  (A : ∀ k, Matrix (I k) (I k) R) (P : ∀ k, Matrix (I (k + 1)) (I k) R)
  (R_op : ∀ k, Matrix (I k) (I (k + 1)) R)
/-- Recursive local multigrid V-cycle (`0`-based indexing; `j = 0` is the coarsest grid). -/
def localMGVcycle (solveCoarse : (I 0 → R) → (I 0 → R))
    (pre post : ∀ k, (I k → R) → (I k → R) → (I k → R)) :
    ∀ (j : ℕ), (I j → R) → (I j → R) → (I j → R)
  | 0, _, f => solveCoarse f
  | j + 1, u, f =>
    let u₁ := pre (j + 1) f u
    post (j + 1) f (u₁ + P j *ᵥ localMGVcycle solveCoarse pre post j 0
      (R_op j *ᵥ (f - A (j + 1) *ᵥ u₁)))

@[simp, grind =] theorem localMGVcycle_zero (sc : (I 0 → R) → (I 0 → R))
    (pre post : ∀ k, (I k → R) → (I k → R) → (I k → R)) (u f : I 0 → R) :
    localMGVcycle A P R_op sc pre post 0 u f = sc f := rfl

/-- Fixed-point consistency: exact solutions `A j *ᵥ u = f` are fixed points of `localMGVcycle`. -/
theorem localMGVcycle_fixed_point (sc : (I 0 → R) → (I 0 → R))
    (pre post : ∀ k, (I k → R) → (I k → R) → (I k → R))
    (hc : ∀ u f : I 0 → R, A 0 *ᵥ u = f → sc f = u)
    (hpre : ∀ k (u f : I k → R), A k *ᵥ u = f → pre k f u = u)
    (hpost : ∀ k (u f : I k → R), A k *ᵥ u = f → post k f u = u) :
    ∀ (j : ℕ) (u f : I j → R), A j *ᵥ u = f →
      localMGVcycle A P R_op sc pre post j u f = u := by
  intro j; induction j with
  | zero => exact hc
  | succ m ih =>
    intro u f hs; dsimp only [localMGVcycle]
    rw [hpre (m + 1) u f hs, hs, sub_self, mulVec_zero, ih 0 0 (mulVec_zero _), mulVec_zero,
      add_zero]; exact hpost (m + 1) u f hs

/-- Two-grid local V-cycle error propagation for coarse solver `B_c` and `(s₁, s₂)` steps. -/
theorem twoGridLocalVcycle_sub_eq [∀ k, DecidableEq (I k)] (B_c : Matrix (I 0) (I 0) R)
    (B₁ B₂ : Matrix (I 1) (I 1) R) (X : Finset (I 1)) (s₁ s₂ : ℕ)
    (pre post : ∀ k, (I k → R) → (I k → R) → (I k → R))
    (h1 : pre 1 = fun f u ↦ (localAffineSmoother (A 1) B₁ X f)^[s₁] u)
    (h2 : post 1 = fun f u ↦ (localAffineSmoother (A 1) B₂ X f)^[s₂] u)
    {f uStar : I 1 → R} (hsol : A 1 *ᵥ uStar = f) (u : I 1 → R) :
    localMGVcycle A P R_op (fun r ↦ B_c *ᵥ r) pre post 1 u f - uStar =
      ((1 - (subsetProjMatrix X * B₂ * subsetProjMatrix X) * A 1) ^ s₂ *
        (1 - P 0 * B_c * R_op 0 * A 1) *
        (1 - (subsetProjMatrix X * B₁ * subsetProjMatrix X) * A 1) ^ s₁) *ᵥ (u - uStar) := by
  dsimp only [localMGVcycle]; rw [h1, h2]
  set u₁ := (localAffineSmoother (A 1) B₁ X f)^[s₁] u
  have hu₂ : u₁ + P 0 *ᵥ (B_c *ᵥ (R_op 0 *ᵥ (f - A 1 *ᵥ u₁))) - uStar =
      (1 - P 0 * B_c * R_op 0 * A 1) *ᵥ (u₁ - uStar) := by
    rw [show f - A 1 *ᵥ u₁ = -(A 1 *ᵥ (u₁ - uStar)) by rw [← hsol, mulVec_sub]; ext i; simp,
      mulVec_neg, mulVec_neg, mulVec_neg, sub_mulVec, one_mulVec,
      show P 0 *ᵥ (B_c *ᵥ (R_op 0 *ᵥ (A 1 *ᵥ (u₁ - uStar)))) =
        (P 0 * B_c * R_op 0 * A 1) *ᵥ (u₁ - uStar) by simp only [← mulVec_mulVec]]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; abel
  rw [localAffineSmoother_iterate_sub_eq (A 1) B₂ X hsol _ s₂, hu₂,
    localAffineSmoother_iterate_sub_eq (A 1) B₁ X hsol u s₁,
    mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
end RingVcycle

/-- Direct bridge from two-grid `localMGVcycle` to `Matrix.twoGridErrorMatrix`. -/
theorem twoGridLocalVcycle_sub_eq_twoGridErrorMatrix {I : ℕ → Type*} {R : Type*}
    [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)] [CommRing R]
    (A : ∀ k, Matrix (I k) (I k) R) (P : ∀ k, Matrix (I (k + 1)) (I k) R)
    (B₁ B₂ : Matrix (I 1) (I 1) R) (X : Finset (I 1)) (ν : ℕ)
    (pre post : ∀ k, (I k → R) → (I k → R) → (I k → R))
    (h1 : pre 1 = fun f u ↦ (localAffineSmoother (A 1) B₁ X f)^[ν] u)
    (h2 : post 1 = fun f u ↦ (localAffineSmoother (A 1) B₂ X f)^[ν] u)
    {f uStar : I 1 → R} (hsol : A 1 *ᵥ uStar = f) (u : I 1 → R) :
    localMGVcycle A P (fun k ↦ (P k)ᵀ)
        (fun r ↦ (amgCoarseMatrix (P 0)ᵀ (A 1) (P 0))⁻¹ *ᵥ r) pre post 1 u f - uStar =
      twoGridErrorMatrix (A 1) (P 0) (1 - (subsetProjMatrix X * B₁ * subsetProjMatrix X) * A 1)
        (1 - (subsetProjMatrix X * B₂ * subsetProjMatrix X) * A 1) ν *ᵥ (u - uStar) := by
  rw [twoGridLocalVcycle_sub_eq A P (fun k ↦ (P k)ᵀ) (amgCoarseMatrix (P 0)ᵀ (A 1) (P 0))⁻¹
      B₁ B₂ X ν ν pre post h1 h2 hsol u,
    twoGridErrorMatrix_def, amgErrorPropagation_def, amgCoarseCorrection_def]
end Vcycle
end LocalMultigridVcycle

/-! ### 5. BEK DOF partition and Lemma A.2 -/

section BEKComplexity
section Partition
variable {α β : Type*} [DecidableEq β]
section CoarsePartition
variable (n : ℕ → Finset α) (b : ℕ → α → β)
/-- Coarse nodes at level `j - 1` whose basis function changed at level `j`. -/
def changedCoarseNodes (j : ℕ) : Finset α := (n (j - 1)).filter fun i ↦ b j i ≠ b (j - 1) i

theorem changedCoarseNodes_def (j : ℕ) :
    changedCoarseNodes n b j = (n (j - 1)).filter fun i ↦ b j i ≠ b (j - 1) i := rfl

/-- Coarse nodes at level `j - 1` whose basis function remained unchanged at level `j`. -/
def unchangedCoarseNodes (j : ℕ) : Finset α := (n (j - 1)).filter fun i ↦ b j i = b (j - 1) i

theorem unchangedCoarseNodes_def (j : ℕ) :
    unchangedCoarseNodes n b j = (n (j - 1)).filter fun i ↦ b j i = b (j - 1) i := rfl
end CoarsePartition
@[simp, grind =] theorem mem_changedCoarseNodes {n : ℕ → Finset α} {b : ℕ → α → β} {j : ℕ} {i : α} :
    i ∈ changedCoarseNodes n b j ↔ i ∈ n (j - 1) ∧ b j i ≠ b (j - 1) i := by
  rw [changedCoarseNodes_def, Finset.mem_filter]

@[simp, grind =] theorem mem_unchangedCoarseNodes {n : ℕ → Finset α} {b : ℕ → α → β} {j : ℕ}
    {i : α} : i ∈ unchangedCoarseNodes n b j ↔ i ∈ n (j - 1) ∧ b j i = b (j - 1) i := by
  rw [unchangedCoarseNodes_def, Finset.mem_filter]

/-- `changedCoarseNodes` and `unchangedCoarseNodes` are disjoint. -/
theorem disjoint_changedCoarseNodes_unchangedCoarseNodes (n : ℕ → Finset α) (b : ℕ → α → β)
    (j : ℕ) : Disjoint (changedCoarseNodes n b j) (unchangedCoarseNodes n b j) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (mem_changedCoarseNodes.mp h1).2 (mem_unchangedCoarseNodes.mp h2).2
section DecEqAlpha
variable [DecidableEq α]
/-- `changedCoarseNodes` and `unchangedCoarseNodes` partition `nodes (j - 1)`. -/
theorem changedCoarseNodes_union_unchangedCoarseNodes (n : ℕ → Finset α) (b : ℕ → α → β) (j : ℕ) :
    changedCoarseNodes n b j ∪ unchangedCoarseNodes n b j = n (j - 1) := by
  ext i; simp only [Finset.mem_union, mem_changedCoarseNodes, mem_unchangedCoarseNodes]; tauto

/-- BEK / DOF-3 smoothing set: `n 0` at `j = 0`, `f j ∪ changedCoarseNodes n b j` for `j ≥ 1`. -/
def bekSmoothingNodes (n f : ℕ → Finset α) (b : ℕ → α → β) (j : ℕ) : Finset α :=
  if j = 0 then n 0 else f j ∪ changedCoarseNodes n b j

theorem bekSmoothingNodes_def (n f : ℕ → Finset α) (b : ℕ → α → β) (j : ℕ) :
    bekSmoothingNodes n f b j = if j = 0 then n 0 else f j ∪ changedCoarseNodes n b j := rfl

@[simp, grind =] theorem bekSmoothingNodes_zero (n f : ℕ → Finset α) (b : ℕ → α → β) :
    bekSmoothingNodes n f b 0 = n 0 := by simp [bekSmoothingNodes_def]

@[simp, grind =] theorem bekSmoothingNodes_of_pos (n f : ℕ → Finset α) (b : ℕ → α → β) {j : ℕ}
    (hj : 0 < j) : bekSmoothingNodes n f b j = f j ∪ changedCoarseNodes n b j := by
  simp [bekSmoothingNodes_def, Nat.ne_of_gt hj]

/-- Three-way partition of `n j` into `f j`, `changedCoarseNodes`, and `unchangedCoarseNodes`. -/
theorem bek_three_way_partition_nodes {n f : ℕ → Finset α} (b : ℕ → α → β) {J j : ℕ}
    (hH : IsMultilevelNodeHierarchy n f J) (h0 : 0 < j) (hj : j ≤ J) :
    Disjoint (f j) (changedCoarseNodes n b j) ∧ Disjoint (f j) (unchangedCoarseNodes n b j) ∧
      Disjoint (changedCoarseNodes n b j) (unchangedCoarseNodes n b j) ∧
      n j = f j ∪ changedCoarseNodes n b j ∪ unchangedCoarseNodes n b j :=
  let hd := hH.fineNodes_disjoint j h0 hj
  ⟨hd.symm.mono_right (Finset.filter_subset _ _), hd.symm.mono_right (Finset.filter_subset _ _),
    disjoint_changedCoarseNodes_unchangedCoarseNodes n b j, by
      rw [hH.nodes_succ j h0 hj, Finset.union_comm (n (j - 1)), Finset.union_assoc,
        changedCoarseNodes_union_unchangedCoarseNodes]⟩

/-- Three-way partition of `n (j - 1)` relative to `dof2 j ⊆ changedCoarseNodes n b j`. -/
theorem bek_three_way_partition_coarse (n : ℕ → Finset α) (b : ℕ → α → β) (dof2 : ℕ → Finset α)
    {j : ℕ} (hdof2 : dof2 j ⊆ changedCoarseNodes n b j) :
    Disjoint (dof2 j) (changedCoarseNodes n b j \ dof2 j) ∧
      Disjoint (dof2 j) (unchangedCoarseNodes n b j) ∧
      Disjoint (changedCoarseNodes n b j \ dof2 j) (unchangedCoarseNodes n b j) ∧
      n (j - 1) = dof2 j ∪ (changedCoarseNodes n b j \ dof2 j) ∪ unchangedCoarseNodes n b j :=
  let hdu := disjoint_changedCoarseNodes_unchangedCoarseNodes n b j
  ⟨Finset.disjoint_sdiff, hdu.mono_left hdof2, hdu.mono_left Finset.sdiff_subset, by
    rw [Finset.union_sdiff_of_subset hdof2, changedCoarseNodes_union_unchangedCoarseNodes]⟩

/-- Exact cardinality identity `\tilde{N}_j = (N_j - N_{j-1}) + #changedCoarseNodes_j`. -/
theorem bekSmoothingNodes_card {n f : ℕ → Finset α} (b : ℕ → α → β) {J j : ℕ}
    (hH : IsMultilevelNodeHierarchy n f J) (h0 : 0 < j) (hj : j ≤ J) :
    (bekSmoothingNodes n f b j).card =
      ((n j).card - (n (j - 1)).card) + (changedCoarseNodes n b j).card := by
  rw [bekSmoothingNodes_of_pos n f b h0,
    Finset.card_union_of_disjoint (bek_three_way_partition_nodes b hH h0 hj).1,
    hH.fineNodes_card_eq_sub h0 hj]
end DecEqAlpha
end Partition

section LemmaA2
variable {α : Type*} [DecidableEq α] {n f k c : ℕ → Finset α} {J : ℕ}
/-- General `d`-dim BEK bound (`ℕ`): `d * ∑ |k j| + 2 * |n 0| ≤ (d + 2) * |n J|`. -/
theorem bek_dim_smoothing_sum_nat {d : ℕ} (hH : IsMultilevelNodeHierarchy n f J)
    (h0 : (k 0).card ≤ (n 0).card)
    (hcard : ∀ j ∈ Finset.Icc 1 J, (k j).card ≤ (f j).card + (c j).card)
    (hclos : ∀ j ∈ Finset.Icc 1 J, d * (c j).card ≤ 2 * (f j).card) :
    d * ∑ j ∈ Finset.range (J + 1), (k j).card + 2 * (n 0).card ≤ (d + 2) * (n J).card := by
  rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp), mul_add, Finset.mul_sum]
  have hstep : ∑ j ∈ Finset.Icc 1 J, d * (k j).card ≤
      (d + 2) * ∑ j ∈ Finset.Icc 1 J, (f j).card := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦ by
      have h1 := Nat.mul_le_mul_left d (hcard j hj); have h2 := hclos j hj
      rw [Nat.mul_add] at h1; linarith
  have := hH.card_nodes_zero_add_sum_fineNodes; have := Nat.mul_le_mul_left d h0; nlinarith

/-- Bornemann–Erdmann–Kornhuber Lemma (`ℕ`): `3 * ∑ \tilde{N}_j ≤ 5 * N_J - 2 * N_0`. -/
theorem bek_smoothing_sum_bound_nat (hH : IsMultilevelNodeHierarchy n f J)
    (h0 : (k 0).card ≤ (n 0).card)
    (hcard : ∀ j ∈ Finset.Icc 1 J, (k j).card ≤ (f j).card + (c j).card)
    (hclos : ∀ j ∈ Finset.Icc 1 J, 3 * (c j).card ≤ 2 * (f j).card) :
    3 * ∑ j ∈ Finset.range (J + 1), (k j).card ≤ 5 * (n J).card - 2 * (n 0).card := by
  have := bek_dim_smoothing_sum_nat (d := 3) hH h0 hcard hclos; omega

/-- Bornemann–Erdmann–Kornhuber Lemma (`ℝ`): `∑ \tilde{N}_j ≤ (5/3) N_J - (2/3) N_0`. -/
theorem bek_smoothing_sum_bound (hH : IsMultilevelNodeHierarchy n f J)
    (h0 : (k 0).card ≤ (n 0).card)
    (hcard : ∀ j ∈ Finset.Icc 1 J, (k j).card ≤ (f j).card + (c j).card)
    (hclos : ∀ j ∈ Finset.Icc 1 J, 3 * (c j).card ≤ 2 * (f j).card) :
    ∑ j ∈ Finset.range (J + 1), ((k j).card : ℝ) ≤
      (5 / 3 : ℝ) * ((n J).card : ℝ) - (2 / 3 : ℝ) * ((n 0).card : ℝ) := by
  have hcast : (3 : ℝ) * ∑ j ∈ Finset.range (J + 1), ((k j).card : ℝ) + 2 * ((n 0).card : ℝ) ≤
      5 * ((n J).card : ℝ) := by exact_mod_cast bek_dim_smoothing_sum_nat (d := 3) hH h0 hcard hclos
  linarith

/-- Strict BEK Lemma when `(n 0).Nonempty`: `∑ \tilde{N}_j < (5 / 3) N_J`. -/
theorem bek_smoothing_sum_lt (hH : IsMultilevelNodeHierarchy n f J) (hne : (n 0).Nonempty)
    (h0 : (k 0).card ≤ (n 0).card)
    (hcard : ∀ j ∈ Finset.Icc 1 J, (k j).card ≤ (f j).card + (c j).card)
    (hclos : ∀ j ∈ Finset.Icc 1 J, 3 * (c j).card ≤ 2 * (f j).card) :
    ∑ j ∈ Finset.range (J + 1), ((k j).card : ℝ) < (5 / 3 : ℝ) * ((n J).card : ℝ) := by
  have hle := bek_smoothing_sum_bound hH h0 hcard hclos
  have hpos : (0 : ℝ) < ((n 0).card : ℝ) := Nat.cast_pos.mpr hne.card_pos; linarith

/-- Specialization of the BEK bound directly to `bekSmoothingNodes`. -/
theorem bekSmoothingNodes_sum_bound {β : Type*} [DecidableEq β] (b : ℕ → α → β)
    (hH : IsMultilevelNodeHierarchy n f J)
    (hclos : ∀ j ∈ Finset.Icc 1 J, 3 * (changedCoarseNodes n b j).card ≤ 2 * (f j).card) :
    ∑ j ∈ Finset.range (J + 1), ((bekSmoothingNodes n f b j).card : ℝ) ≤
      (5 / 3 : ℝ) * ((n J).card : ℝ) - (2 / 3 : ℝ) * ((n 0).card : ℝ) :=
  bek_smoothing_sum_bound hH (by simp) (fun j hj ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have hc := bekSmoothingNodes_card b hH h1 h2
    rw [← hH.fineNodes_card_eq_sub h1 h2] at hc; exact le_of_eq hc) hclos
end LemmaA2
end BEKComplexity

/-! ### 6. Nontrivial witnesses -/

section Witnesses
/-- Positive and negative witnesses for `Matrix.IsMultilevelNodeHierarchy` on `ℕ`. -/
theorem exists_isMultilevelNodeHierarchy_and_not :
    (∃ n f : ℕ → Finset ℕ, IsMultilevelNodeHierarchy n f 2 ∧ (n 0).card = 2 ∧ (n 2).card = 5) ∧
    (∃ n f : ℕ → Finset ℕ, (∀ j, 0 < j → j ≤ 1 → n j = n (j - 1) ∪ f j) ∧
      ¬ IsMultilevelNodeHierarchy n f 1) ∧
    (∃ n f : ℕ → Finset ℕ, (∀ j, 0 < j → j ≤ 1 → Disjoint (n (j - 1)) (f j)) ∧
      ¬ IsMultilevelNodeHierarchy n f 1) := by
  let n : ℕ → Finset ℕ | 0 => {0, 1} | 1 => {0, 1, 2} | _ => {0, 1, 2, 3, 4}
  let f : ℕ → Finset ℕ | 1 => {2} | 2 => {3, 4} | _ => ∅
  exact ⟨⟨n, f, ⟨fun j _ _ ↦ by interval_cases j <;> decide,
      fun j _ _ ↦ by interval_cases j <;> decide⟩, by decide, by decide⟩,
    ⟨fun _ ↦ {0, 1}, fun _ ↦ {0}, fun j _ _ ↦ by interval_cases j; decide, fun h ↦
      Finset.disjoint_left.mp (h.fineNodes_disjoint 1 (by decide) le_rfl)
        (by decide : (0 : ℕ) ∈ ({0, 1} : Finset ℕ)) (by decide)⟩,
    ⟨fun _ ↦ {0}, fun _ ↦ {1}, fun j _ _ ↦ by interval_cases j; decide, fun h ↦ by
      have hc := congr_arg Finset.card (h.nodes_succ 1 (by decide) le_rfl); simp at hc⟩⟩

/-- Positive and negative witnesses for `Matrix.IsLocalSmoothingHierarchy` on `ℕ` (strict ratios
`1/5 < 2/5 < 3/5 < 4/5 < 1` plus necessity of the marked-region overlap hypothesis). -/
theorem exists_isLocalSmoothingHierarchy_and_not :
    (∃ n f h b k o : ℕ → Finset ℕ, IsLocalSmoothingHierarchy n f h b k o 1 ∧
      smoothingRatio n h b k o .hb 1 < smoothingRatio n h b k o .bpx 1 ∧
      smoothingRatio n h b k o .bpx 1 < smoothingRatio n h b k o .bek 1 ∧
      smoothingRatio n h b k o .bek 1 < smoothingRatio n h b k o .onering 1 ∧
      smoothingRatio n h b k o .onering 1 < smoothingRatio n h b k o .mg 1) ∧
    (∃ n f h b k o : ℕ → Finset ℕ,
      IsMultilevelNodeHierarchy n f 1 ∧ ¬ IsLocalSmoothingHierarchy n f h b k o 1) ∧
    (∃ (n f : ℕ → Finset ℕ) (supp : ℕ → ℕ → Finset ℕ) (marked ref : ℕ → Finset ℕ),
      IsMultilevelNodeHierarchy n f 1 ∧ marked 1 ⊆ ref 1 ∧ (∀ i ∈ f 1, supp 1 i ⊆ ref 1) ∧
        ¬ IsLocalSmoothingHierarchy n f f (supportContainedNodes n supp ref)
            (supportIntersectNodes n supp marked) (supportIntersectNodes n supp ref) 1) := by
  let n : ℕ → Finset ℕ | 0 => {1, 2, 3, 4} | _ => {0, 1, 2, 3, 4}
  let f : ℕ → Finset ℕ := fun _ ↦ {0}; let b : ℕ → Finset ℕ := fun _ ↦ {0, 1}
  let k : ℕ → Finset ℕ := fun _ ↦ {0, 1, 2}; let o : ℕ → Finset ℕ := fun _ ↦ {0, 1, 2, 3}
  have hH : IsMultilevelNodeHierarchy n f 1 :=
    ⟨fun j _ _ ↦ by interval_cases j; decide, fun j _ _ ↦ by interval_cases j; decide⟩
  have hLS : IsLocalSmoothingHierarchy n f f b k o 1 :=
    { toIsMultilevelNodeHierarchy := hH, hb_eq_fine := fun _ _ _ ↦ rfl,
      hb_subset_bpx := fun j _ _ ↦ by interval_cases j; decide,
      bpx_subset_bek := fun j _ _ ↦ by interval_cases j; decide,
      bek_subset_oneRing := fun j _ _ ↦ by interval_cases j; decide,
      oneRing_subset_nodes := fun j _ _ ↦ by interval_cases j; decide }
  refine ⟨⟨n, f, f, b, k, o, hLS, by simp [smoothingRatio_def, f, b, n]; norm_num,
      by simp [smoothingRatio_def, b, k, n]; norm_num,
      by simp [smoothingRatio_def, k, o, n]; norm_num,
      by simp [smoothingRatio_def, o, n]; norm_num⟩,
    ⟨n, f, f, fun _ ↦ {0, 1}, fun _ ↦ {0}, o, hH, fun h ↦
      absurd ((h.bpx_subset_bek 1 (by decide) le_rfl) (by decide : (1 : ℕ) ∈ {0, 1})) (by decide)⟩,
    ⟨n, f, fun _ _ ↦ {0}, fun _ ↦ ∅, fun _ ↦ {0}, hH, Finset.empty_subset _,
      fun _ _ ↦ Finset.Subset.rfl, fun h ↦
      (mem_supportIntersectNodes.mp ((h.bpx_subset_bek 1 (by decide) le_rfl)
        ((mem_supportContainedNodes (i := 0)).mpr ⟨by decide, Finset.Subset.rfl⟩))).2
        (Finset.disjoint_empty_right _)⟩⟩

/-- Sharp `J = 2` 3D octasection witness attaining BEK equality: `24 = (5/3)*16 - (2/3)*4`. -/
theorem exists_bek_octasection_witness_sharp :
    ∃ (n f k c : ℕ → Finset ℕ), IsMultilevelNodeHierarchy n f 2 ∧
      (n 0).card = 4 ∧ (n 1).card = 10 ∧ (n 2).card = 16 ∧
      (k 0).card = 4 ∧ (k 1).card = 10 ∧ (k 2).card = 10 ∧
      (∀ j ∈ Finset.Icc 1 2, (k j).card = (f j).card + (c j).card) ∧
      (∀ j ∈ Finset.Icc 1 2, 3 * (c j).card = 2 * (f j).card) ∧
      3 * ∑ j ∈ Finset.range 3, (k j).card = 5 * (n 2).card - 2 * (n 0).card ∧
      ∑ j ∈ Finset.range 3, ((k j).card : ℝ) =
        (5 / 3 : ℝ) * ((n 2).card : ℝ) - (2 / 3 : ℝ) * ((n 0).card : ℝ) ∧
      ∑ j ∈ Finset.range 3, ((k j).card : ℝ) < (5 / 3 : ℝ) * ((n 2).card : ℝ) := by
  let n : ℕ → Finset ℕ | 0 => Finset.range 4 | 1 => Finset.range 10 | _ => Finset.range 16
  let f : ℕ → Finset ℕ | 1 => Finset.Ico 4 10 | 2 => Finset.Ico 10 16 | _ => ∅
  let c : ℕ → Finset ℕ | 1 => {0, 1, 2, 3} | 2 => {0, 4, 5, 6} | _ => ∅
  let k : ℕ → Finset ℕ | 0 => n 0 | 1 => f 1 ∪ c 1 | _ => f 2 ∪ c 2
  have hH : IsMultilevelNodeHierarchy n f 2 :=
    ⟨fun j _ _ ↦ by interval_cases j <;> decide, fun j _ _ ↦ by interval_cases j <;> decide⟩
  have hcard : ∀ j ∈ Finset.Icc 1 2, (k j).card = (f j).card + (c j).card := fun j hj ↦ by
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; interval_cases j <;> decide
  have hclos : ∀ j ∈ Finset.Icc 1 2, 3 * (c j).card = 2 * (f j).card := fun j hj ↦ by
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj; interval_cases j <;> decide
  have hsum : ∑ j ∈ Finset.range 3, (k j).card = 24 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; decide
  refine ⟨n, f, k, c, hH, by decide, by decide, by decide, by decide, by decide, by decide,
    hcard, hclos, by rw [hsum]; decide, ?_, bek_smoothing_sum_lt hH (by decide) (by decide)
      (fun j hj ↦ le_of_eq (hcard j hj)) (fun j hj ↦ le_of_eq (hclos j hj))⟩
  rw [show ∑ j ∈ Finset.range 3, ((k j).card : ℝ) = 24 by exact_mod_cast hsum,
    show ((n 0).card : ℝ) = 4 by norm_num [n], show ((n 2).card : ℝ) = 16 by norm_num [n]]; norm_num

/-- Concrete `2 × 2` SPD symmetric Gauss–Seidel witness (`A = [[2, -1], [-1, 2]]`). -/
theorem exists_symmGaussSeidel_posDef_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.PosDef ∧ A.symmGaussSeidelPrecond.PosDef ∧
      A.symmGaussSeidelPrecond.IsSymm ∧
      A.symmGaussSeidelErrorMatrix = A.backwardGaussSeidelMatrix * A.gaussSeidelMatrix := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
  have hHerm : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hA : A.PosDef := PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ by
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rw [show star x ⬝ᵥ (A *ᵥ x) = (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, A, of_apply,
        ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]; ring]
    rcases hne with h0 | h1
    · nlinarith [sq_nonneg (x 0 - x 1), sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
    · nlinarith [sq_nonneg (x 0 - x 1), sq_pos_of_ne_zero h1, sq_nonneg (x 0)]
  exact ⟨A, hA, posDef_symmGaussSeidelPrecond hA, isSymm_symmGaussSeidelPrecond (by
      rw [IsSymm]; simpa [conjTranspose_eq_transpose_of_trivial] using hHerm.eq),
    symmGaussSeidelErrorMatrix_eq_mul (fun i ↦ by fin_cases i <;> simp [A])⟩
end Witnesses
end Matrix
