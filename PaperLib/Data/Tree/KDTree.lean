module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Tree.Basic
import Mathlib.Data.List.Sort

/-!
# Spatial $k$-$d$ Trees and Hyperplane-Pruning Range Search

This module develops universe-polymorphic spatial $k$-$d$ trees (`Data.SpatialKDTree`) over
arbitrary index types `α : Type u` with point coordinates in `EuclideanSpace ℝ (Fin m)`:

- **Carrier and `BinaryTree` embedding**: `Data.SpatialKDTree`, `Data.SpatialKDTree.toBinaryTree`,
  `Data.SpatialKDTree.toBinaryTree_injective`, `Data.SpatialKDTree.indices`, and
  `Data.SpatialKDTree.height`.
- **Spatial partition invariant and range search**: `Data.SpatialKDTree.IsValid`,
  `Data.kdRangeSearch`, and exact hyperplane-pruning correctness (`Data.mem_kdRangeSearch_iff`).
- **Balanced recursive median-split construction**: `Data.buildKDTree`, permutation invariance
  (`Data.buildKDTree_perm`, `Data.mem_buildKDTree_indices`), partition validity
  (`Data.buildKDTree_isValid`), and the logarithmic height bound
  `(buildKDTree pts idxs).height ≤ Nat.clog 2 idxs.length` (`Data.buildKDTree_height_le`).
- **Non-vacuity witness**: `Data.spatialKDTree_nonvacuous` on four distinct points in `ℝ^2`.

All proofs use only standard Lean axioms.
-/

universe u

public section

namespace Data

/-- Spatial $k$-$d$ tree partitioning points in `ℝ^m` across leaf index lists and
axis-aligned splitting hyperplanes. -/
inductive SpatialKDTree (m : ℕ) (α : Type u) : Type u
  /-- Leaf storing a list of point indices. -/
  | leaf (idxs : List α) : SpatialKDTree m α
  /-- Internal node splitting along coordinate `axis` at threshold `thresh`. -/
  | split (axis : Fin m) (thresh : ℝ)
      (left right : SpatialKDTree m α) : SpatialKDTree m α

/-- Embedding of `SpatialKDTree` into Mathlib's `BinaryTree`. -/
def SpatialKDTree.toBinaryTree {m : ℕ} {α : Type u} :
    SpatialKDTree m α → BinaryTree (Sum (Fin m × ℝ) (List α))
  | .leaf idxs => .node (Sum.inr idxs) .nil .nil
  | .split axis thresh left right =>
      .node (Sum.inl (axis, thresh)) left.toBinaryTree right.toBinaryTree

/-- `toBinaryTree` on a leaf node. -/
@[simp]
theorem SpatialKDTree.toBinaryTree_leaf {m : ℕ} {α : Type u} (idxs : List α) :
    (SpatialKDTree.leaf (m := m) idxs).toBinaryTree =
      .node (Sum.inr idxs) .nil .nil := by
  rw [SpatialKDTree.toBinaryTree]

/-- `toBinaryTree` on a split node. -/
@[simp]
theorem SpatialKDTree.toBinaryTree_split {m : ℕ} {α : Type u}
    (axis : Fin m) (thresh : ℝ) (left right : SpatialKDTree m α) :
    (SpatialKDTree.split axis thresh left right).toBinaryTree =
      .node (Sum.inl (axis, thresh)) left.toBinaryTree right.toBinaryTree := by
  rw [SpatialKDTree.toBinaryTree]

/-- The embedding `SpatialKDTree.toBinaryTree` into `BinaryTree` is injective. -/
theorem SpatialKDTree.toBinaryTree_injective {m : ℕ} {α : Type u} :
    Function.Injective (@SpatialKDTree.toBinaryTree m α) := by
  intro t₁
  induction t₁ with
  | leaf idxs₁ =>
    intro t₂ h
    cases t₂ with
    | leaf idxs₂ =>
      simp only [SpatialKDTree.toBinaryTree_leaf, BinaryTree.node.injEq,
        Sum.inr.injEq] at h
      rw [h.1]
    | split => simp at h
  | split a₁ v₁ l₁ r₁ ihl ihr =>
    intro t₂ h
    cases t₂ with
    | leaf => simp at h
    | split a₂ v₂ l₂ r₂ =>
      simp only [SpatialKDTree.toBinaryTree_split, BinaryTree.node.injEq,
        Sum.inl.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hl, hr⟩
      rw [ihl hl, ihr hr]

/-- Point indices stored across all leaves of a spatial $k$-$d$ tree. -/
def SpatialKDTree.indices {m : ℕ} {α : Type u} :
    SpatialKDTree m α → List α
  | .leaf idxs => idxs
  | .split _ _ left right => left.indices ++ right.indices

/-- `indices` of a leaf node. -/
@[simp]
theorem SpatialKDTree.indices_leaf {m : ℕ} {α : Type u} (idxs : List α) :
    (SpatialKDTree.leaf (m := m) idxs).indices = idxs := by
  rw [SpatialKDTree.indices]

/-- `indices` of a split node. -/
@[simp]
theorem SpatialKDTree.indices_split {m : ℕ} {α : Type u}
    (axis : Fin m) (thresh : ℝ) (left right : SpatialKDTree m α) :
    (SpatialKDTree.split axis thresh left right).indices =
      left.indices ++ right.indices := by
  rw [SpatialKDTree.indices]

/-- Structural height of a spatial $k$-$d$ tree (zero at a leaf, one plus the maximum
child height at a split node). -/
def SpatialKDTree.height {m : ℕ} {α : Type u} : SpatialKDTree m α → ℕ
  | .leaf _ => 0
  | .split _ _ left right => max left.height right.height + 1

/-- Definitional characterization of `SpatialKDTree.height`. -/
theorem SpatialKDTree.height_def {m : ℕ} {α : Type u} (t : SpatialKDTree m α) :
    t.height = match t with
      | .leaf _ => 0
      | .split _ _ left right => max left.height right.height + 1 := by
  cases t <;> rw [SpatialKDTree.height]

/-- `height` of a leaf node is `0`. -/
@[simp]
theorem SpatialKDTree.height_leaf {m : ℕ} {α : Type u} (idxs : List α) :
    (SpatialKDTree.leaf (m := m) idxs).height = 0 := by
  rw [SpatialKDTree.height]

/-- `height` of a split node is one plus the maximum child height. -/
@[simp]
theorem SpatialKDTree.height_split {m : ℕ} {α : Type u}
    (axis : Fin m) (thresh : ℝ) (left right : SpatialKDTree m α) :
    (SpatialKDTree.split axis thresh left right).height =
      max left.height right.height + 1 := by
  rw [SpatialKDTree.height]

/-- Spatial partition invariant: every split hyperplane separates the left
subtree (`≤ thresh`) from the right subtree (`≥ thresh`). -/
inductive SpatialKDTree.IsValid {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m)) : SpatialKDTree m α → Prop
  /-- Every leaf node satisfies the spatial partition invariant. -/
  | leaf (idxs : List α) : SpatialKDTree.IsValid pts (.leaf idxs)
  /-- A split node is valid when its hyperplane separates the left and right subtrees and
  both children are valid. -/
  | split (axis : Fin m) (thresh : ℝ) (left right : SpatialKDTree m α)
      (hLeft : ∀ idx ∈ left.indices, pts idx axis ≤ thresh)
      (hRight : ∀ idx ∈ right.indices, thresh ≤ pts idx axis)
      (hValidLeft : left.IsValid pts) (hValidRight : right.IsValid pts) :
      SpatialKDTree.IsValid pts (.split axis thresh left right)

/-- Every leaf node satisfies the spatial partition invariant. -/
@[simp]
theorem SpatialKDTree.isValid_leaf {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m)) (idxs : List α) :
    (SpatialKDTree.leaf idxs).IsValid pts ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ .leaf idxs⟩

/-- Spatial partition invariant at a split node. -/
@[simp]
theorem SpatialKDTree.isValid_split {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m))
    (axis : Fin m) (thresh : ℝ) (left right : SpatialKDTree m α) :
    (SpatialKDTree.split axis thresh left right).IsValid pts ↔
      (∀ idx ∈ left.indices, pts idx axis ≤ thresh) ∧
      (∀ idx ∈ right.indices, thresh ≤ pts idx axis) ∧
      left.IsValid pts ∧ right.IsValid pts := by
  constructor
  · intro h
    cases h with
    | split _ _ _ _ hL hR hvL hvR => exact ⟨hL, hR, hvL, hvR⟩
  · rintro ⟨hL, hR, hvL, hvR⟩
    exact .split axis thresh left right hL hR hvL hvR

/-- Squared-radius range search on a spatial $k$-$d$ tree with
hyperplane-distance pruning. -/
noncomputable def kdRangeSearch {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin m)) (rSq : ℝ) :
    SpatialKDTree m α → List α
  | .leaf idxs =>
      let _ := Classical.propDecidable
      idxs.filter (fun j ↦ decide (dist (pts j) q ^ 2 < rSq))
  | .split axis thresh left right =>
      let _ := Classical.propDecidable
      let leftHits :=
        if q axis ≤ thresh ∨ (q axis - thresh) ^ 2 < rSq
        then kdRangeSearch pts q rSq left else []
      let rightHits :=
        if thresh ≤ q axis ∨ (thresh - q axis) ^ 2 < rSq
        then kdRangeSearch pts q rSq right else []
      leftHits ++ rightHits

/-- Evaluation of `kdRangeSearch` on a leaf node. -/
@[simp]
theorem kdRangeSearch_leaf {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m)) (q : EuclideanSpace ℝ (Fin m))
    (rSq : ℝ) (idxs : List α)
    [DecidablePred fun j ↦ dist (pts j) q ^ 2 < rSq] :
    kdRangeSearch pts q rSq (.leaf idxs) =
      idxs.filter (fun j ↦ decide (dist (pts j) q ^ 2 < rSq)) := by
  rw [kdRangeSearch]
  congr 1
  funext j
  exact decide_eq_decide.mpr Iff.rfl

/-- Evaluation of `kdRangeSearch` on a split node. -/
@[simp]
theorem kdRangeSearch_split {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m)) (q : EuclideanSpace ℝ (Fin m))
    (rSq : ℝ) (axis : Fin m) (thresh : ℝ) (left right : SpatialKDTree m α)
    [Decidable (q axis ≤ thresh ∨ (q axis - thresh) ^ 2 < rSq)]
    [Decidable (thresh ≤ q axis ∨ (thresh - q axis) ^ 2 < rSq)] :
    kdRangeSearch pts q rSq (.split axis thresh left right) =
      (if q axis ≤ thresh ∨ (q axis - thresh) ^ 2 < rSq
       then kdRangeSearch pts q rSq left else []) ++
      (if thresh ≤ q axis ∨ (thresh - q axis) ^ 2 < rSq
       then kdRangeSearch pts q rSq right else []) := by
  classical
  rw [kdRangeSearch]
  congr 1 <;> split_ifs <;> rfl

private theorem coord_sq_le_dist_sq {m : ℕ}
    (x y : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    (x k - y k) ^ 2 ≤ dist x y ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  have hk : (x k - y k) ^ 2 = dist (x k) (y k) ^ 2 := by
    rw [Real.dist_eq, sq_abs]
  rw [hk]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (dist (x i) (y i)))
    (Finset.mem_univ k)

private theorem prune_left_sound {m : ℕ} {x q : EuclideanSpace ℝ (Fin m)}
    {axis : Fin m} {thresh rSq : ℝ}
    (hx : x axis ≤ thresh) (hpr : ¬ (q axis ≤ thresh ∨ (q axis - thresh) ^ 2 < rSq)) :
    ¬ (dist x q ^ 2 < rSq) := by
  push Not at hpr
  have h0 : 0 ≤ q axis - thresh := sub_nonneg.mpr hpr.1.le
  have h1 : q axis - thresh ≤ q axis - x axis := sub_le_sub_left hx (q axis)
  have hsq : (q axis - thresh) ^ 2 ≤ (x axis - q axis) ^ 2 := by
    calc (q axis - thresh) ^ 2 ≤ (q axis - x axis) ^ 2 := by nlinarith
      _ = (x axis - q axis) ^ 2 := by ring
  have hdist : rSq ≤ dist x q ^ 2 :=
    hpr.2.trans (hsq.trans (coord_sq_le_dist_sq x q axis))
  exact not_lt.mpr hdist

private theorem prune_right_sound {m : ℕ} {x q : EuclideanSpace ℝ (Fin m)}
    {axis : Fin m} {thresh rSq : ℝ}
    (hx : thresh ≤ x axis) (hpr : ¬ (thresh ≤ q axis ∨ (thresh - q axis) ^ 2 < rSq)) :
    ¬ (dist x q ^ 2 < rSq) := by
  push Not at hpr
  have h0 : 0 ≤ thresh - q axis := sub_nonneg.mpr hpr.1.le
  have h1 : thresh - q axis ≤ x axis - q axis := sub_le_sub_right hx (q axis)
  have hsq : (thresh - q axis) ^ 2 ≤ (x axis - q axis) ^ 2 := by nlinarith
  have hdist : rSq ≤ dist x q ^ 2 :=
    hpr.2.trans (hsq.trans (coord_sq_le_dist_sq x q axis))
  exact not_lt.mpr hdist

/-- Exact correctness of hyperplane-pruning range search on any valid
`SpatialKDTree`. -/
theorem mem_kdRangeSearch_iff {m : ℕ} {α : Type u}
    {pts : α → EuclideanSpace ℝ (Fin m)} {q : EuclideanSpace ℝ (Fin m)}
    {rSq : ℝ} {t : SpatialKDTree m α} (ht : t.IsValid pts) {j : α} :
    j ∈ kdRangeSearch pts q rSq t ↔
      j ∈ t.indices ∧ dist (pts j) q ^ 2 < rSq := by
  classical
  induction t with
  | leaf idxs =>
    simp [List.mem_filter]
  | split axis thresh left right ihl ihr =>
    rw [SpatialKDTree.isValid_split] at ht
    rcases ht with ⟨hL, hR, hvL, hvR⟩
    rw [kdRangeSearch_split, SpatialKDTree.indices_split, List.mem_append, List.mem_append]
    have ihl' := ihl hvL
    have ihr' := ihr hvR
    by_cases hpL : q axis ≤ thresh ∨ (q axis - thresh) ^ 2 < rSq <;>
      by_cases hpR : thresh ≤ q axis ∨ (thresh - q axis) ^ 2 < rSq
    · simp only [hpL, hpR, ↓reduceIte, ihl', ihr']
      tauto
    · simp only [hpL, hpR, ↓reduceIte, List.not_mem_nil, or_false, ihl']
      exact ⟨fun h ↦ ⟨Or.inl h.1, h.2⟩, fun ⟨hj, hd⟩ ↦
        hj.elim (fun hjL ↦ ⟨hjL, hd⟩) (fun hjR ↦ absurd hd (prune_right_sound (hR j hjR) hpR))⟩
    · simp only [hpL, hpR, ↓reduceIte, List.not_mem_nil, false_or, ihr']
      exact ⟨fun h ↦ ⟨Or.inr h.1, h.2⟩, fun ⟨hj, hd⟩ ↦
        hj.elim (fun hjL ↦ absurd hd (prune_left_sound (hL j hjL) hpL)) (fun hjR ↦ ⟨hjR, hd⟩)⟩
    · simp only [hpL, hpR, ↓reduceIte, List.not_mem_nil, or_self, false_iff, not_and]
      intro hj hd
      rcases hj with hjL | hjR
      · exact prune_left_sound (hL j hjL) hpL hd
      · exact prune_right_sound (hR j hjR) hpR hd

private noncomputable def buildKDTreeAux {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m)) (depth : ℕ) (idxs : List α) :
    SpatialKDTree m α :=
  if hm : m = 0 then
    .leaf idxs
  else if hlen : idxs.length ≤ 1 then
    .leaf idxs
  else
    let axis : Fin m := ⟨depth % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩
    let sorted := idxs.mergeSort
      (fun a b ↦ @decide (pts a axis ≤ pts b axis) (Classical.propDecidable _))
    let mid := sorted.length / 2
    have hmid : mid < sorted.length := by
      have hs : sorted.length = idxs.length := by rw [List.length_mergeSort]
      have h2 : 1 < idxs.length := Nat.lt_of_not_le hlen
      change sorted.length / 2 < sorted.length
      rw [hs]
      exact Nat.div_lt_self (Nat.lt_trans Nat.zero_lt_one h2) Nat.one_lt_two
    let thresh := pts sorted[mid] axis
    let left := buildKDTreeAux pts (depth + 1) (sorted.take mid)
    let right := buildKDTreeAux pts (depth + 1) (sorted.drop mid)
    .split axis thresh left right
termination_by idxs.length
decreasing_by
  · rw [List.length_take, List.length_mergeSort]
    have h2 : 1 < idxs.length := Nat.lt_of_not_le hlen
    exact lt_of_le_of_lt (Nat.min_le_left _ _)
      (Nat.div_lt_self (Nat.lt_trans Nat.zero_lt_one h2) Nat.one_lt_two)
  · rw [List.length_drop, List.length_mergeSort]
    have h2 : 1 < idxs.length := Nat.lt_of_not_le hlen
    have hpos : 0 < idxs.length / 2 := Nat.div_pos h2 (Nat.succ_pos 1)
    omega

/-- Build a balanced spatial $k$-$d$ tree by recursive median splitting along
cycling coordinate axes `depth % m`. -/
noncomputable def buildKDTree {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m)) (idxs : List α) :
    SpatialKDTree m α :=
  buildKDTreeAux pts 0 idxs

private theorem buildKDTreeAux_perm {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m)) (depth : ℕ) (idxs : List α) :
    (buildKDTreeAux pts depth idxs).indices.Perm idxs := by
  fun_induction buildKDTreeAux pts depth idxs with
  | case1 => exact List.Perm.refl _
  | case2 => exact List.Perm.refl _
  | case3 depth idxs hm hlen axis sorted mid hmid thresh left right ihl ihr =>
    rw [SpatialKDTree.indices_split]
    have happ : (sorted.take mid ++ sorted.drop mid).Perm idxs := by
      rw [List.take_append_drop]
      exact List.mergeSort_perm idxs _
    exact (ihl.append ihr).trans happ

/-- The leaf index list of `buildKDTree pts idxs` is a permutation of `idxs`. -/
theorem buildKDTree_perm {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m)) (idxs : List α) :
    (buildKDTree pts idxs).indices.Perm idxs := by
  rw [buildKDTree]
  exact buildKDTreeAux_perm pts 0 idxs

/-- Membership in the leaf indices of `buildKDTree pts idxs` agrees with membership in `idxs`. -/
@[simp]
theorem mem_buildKDTree_indices {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m)) (idxs : List α) (j : α) :
    j ∈ (buildKDTree pts idxs).indices ↔ j ∈ idxs :=
  (buildKDTree_perm pts idxs).mem_iff

private theorem buildKDTreeAux_isValid {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m)) (depth : ℕ) (idxs : List α) :
    (buildKDTreeAux pts depth idxs).IsValid pts := by
  classical
  fun_induction buildKDTreeAux pts depth idxs with
  | case1 => simp
  | case2 => simp
  | case3 depth idxs hm hlen axis sorted mid hmid thresh left right ihl ihr =>
    rw [SpatialKDTree.isValid_split]
    let r : α → α → Prop := fun a b ↦ pts a axis ≤ pts b axis
    have hrTot : Std.Total r := ⟨fun a b ↦ le_total (pts a axis) (pts b axis)⟩
    have hrTrans : IsTrans α r := ⟨fun _ _ _ ↦ le_trans⟩
    have hpair : sorted.Pairwise r := by
      simpa [sorted] using List.pairwise_mergeSort' (r := r) idxs
    rw [List.pairwise_iff_getElem] at hpair
    refine ⟨?_, ?_, ihl, ihr⟩
    · intro idx hidx
      rw [(buildKDTreeAux_perm pts (depth + 1) (sorted.take mid)).mem_iff] at hidx
      rw [List.mem_iff_getElem] at hidx
      rcases hidx with ⟨k, hk, rfl⟩
      rw [List.length_take] at hk
      have hkMid : k < mid := lt_of_lt_of_le hk (Nat.min_le_left _ _)
      have hkLen : k < sorted.length := hkMid.trans hmid
      simpa [List.getElem_take, thresh] using hpair k mid hkLen hmid hkMid
    · intro idx hidx
      rw [(buildKDTreeAux_perm pts (depth + 1) (sorted.drop mid)).mem_iff] at hidx
      rw [List.mem_iff_getElem] at hidx
      rcases hidx with ⟨k, hk, rfl⟩
      rw [List.length_drop] at hk
      rw [List.getElem_drop]
      by_cases hk0 : k = 0
      · subst hk0
        simp [thresh]
      · have hlt : mid < mid + k := Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hk0)
        have hlen' : mid + k < sorted.length := by omega
        exact hpair mid (mid + k) hmid hlen' hlt

/-- Every tree produced by `buildKDTree` satisfies the spatial partition invariant. -/
theorem buildKDTree_isValid {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m)) (idxs : List α) :
    (buildKDTree pts idxs).IsValid pts := by
  rw [buildKDTree]
  exact buildKDTreeAux_isValid pts 0 idxs

private theorem buildKDTreeAux_height_le {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m)) (depth : ℕ) (idxs : List α) :
    (buildKDTreeAux pts depth idxs).height ≤ Nat.clog 2 idxs.length := by
  fun_induction buildKDTreeAux pts depth idxs with
  | case1 =>
    rw [SpatialKDTree.height_leaf]
    exact Nat.zero_le _
  | case2 =>
    rw [SpatialKDTree.height_leaf]
    exact Nat.zero_le _
  | case3 depth idxs hm hlen axis sorted mid hmid thresh left right ihl ihr =>
    rw [SpatialKDTree.height_split]
    have hs : sorted.length = idxs.length := List.length_mergeSort _
    have hgt : 1 < idxs.length := Nat.lt_of_not_le hlen
    have htake : (sorted.take mid).length ≤ (idxs.length + 1) / 2 := by
      rw [List.length_take]
      have hmid_eq : mid = idxs.length / 2 := by
        change sorted.length / 2 = idxs.length / 2
        rw [hs]
      omega
    have hdrop : (sorted.drop mid).length ≤ (idxs.length + 1) / 2 := by
      rw [List.length_drop]
      have hmid_eq : mid = idxs.length / 2 := by
        change sorted.length / 2 = idxs.length / 2
        rw [hs]
      omega
    have hL : left.height ≤ Nat.clog 2 ((idxs.length + 1) / 2) :=
      ihl.trans (Nat.clog_mono_right 2 htake)
    have hR : right.height ≤ Nat.clog 2 ((idxs.length + 1) / 2) :=
      ihr.trans (Nat.clog_mono_right 2 hdrop)
    have hclog : Nat.clog 2 idxs.length = Nat.clog 2 ((idxs.length + 1) / 2) + 1 := by
      rw [Nat.clog_of_one_lt Nat.one_lt_two hgt]
      have harg : (idxs.length + 2 - 1) / 2 = (idxs.length + 1) / 2 := by omega
      rw [harg]
    rw [hclog]
    exact Nat.add_le_add_right (max_le hL hR) 1

/-- Logarithmic height bound for median-split spatial $k$-$d$ trees:
`(buildKDTree pts idxs).height ≤ ⌈log₂ idxs.length⌉`. -/
theorem buildKDTree_height_le {m : ℕ} {α : Type u}
    (pts : α → EuclideanSpace ℝ (Fin m)) (idxs : List α) :
    (buildKDTree pts idxs).height ≤ Nat.clog 2 idxs.length := by
  rw [buildKDTree]
  exact buildKDTreeAux_height_le pts 0 idxs

/-- Non-vacuity witness on four distinct points in `ℝ^2`, exhibiting spatial partition validity,
the logarithmic height bound `height ≤ Nat.clog 2 4`, and exact range-search classification of
both included and excluded points. -/
theorem spatialKDTree_nonvacuous :
    ∃ (pts : Fin 4 → EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2)) (rSq : ℝ),
      Function.Injective pts ∧
      let t := buildKDTree pts (List.finRange 4)
      t.IsValid pts ∧
      t.height ≤ Nat.clog 2 4 ∧
      (0 : Fin 4) ∈ kdRangeSearch pts q rSq t ∧
      (1 : Fin 4) ∈ kdRangeSearch pts q rSq t ∧
      (2 : Fin 4) ∉ kdRangeSearch pts q rSq t ∧
      (3 : Fin 4) ∉ kdRangeSearch pts q rSq t := by
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3]
  let p3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 4]
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![p0, p1, p2, p3]
  refine ⟨pts, p0, 2, ?_, buildKDTree_isValid pts (List.finRange 4), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    fin_cases i <;> fin_cases j <;>
      simp [pts, p0, p1, p2, p3] at h0 h1 ⊢
  · simpa [List.length_finRange] using buildKDTree_height_le pts (List.finRange 4)
  · rw [mem_kdRangeSearch_iff (buildKDTree_isValid pts (List.finRange 4)),
      mem_buildKDTree_indices]
    refine ⟨List.mem_finRange 0, ?_⟩
    rw [EuclideanSpace.dist_sq_eq]
    simp [pts, p0]
  · rw [mem_kdRangeSearch_iff (buildKDTree_isValid pts (List.finRange 4)),
      mem_buildKDTree_indices]
    refine ⟨List.mem_finRange 1, ?_⟩
    rw [EuclideanSpace.dist_sq_eq]
    simp [pts, p0, p1, Fin.sum_univ_two]
  · rw [mem_kdRangeSearch_iff (buildKDTree_isValid pts (List.finRange 4)),
      mem_buildKDTree_indices]
    rintro ⟨_, hlt⟩
    rw [EuclideanSpace.dist_sq_eq] at hlt
    simp [pts, p0, p2, Fin.sum_univ_two] at hlt
    norm_num at hlt
  · rw [mem_kdRangeSearch_iff (buildKDTree_isValid pts (List.finRange 4)),
      mem_buildKDTree_indices]
    rintro ⟨_, hlt⟩
    rw [EuclideanSpace.dist_sq_eq] at hlt
    simp [pts, p0, p3, Fin.sum_univ_two] at hlt
    norm_num at hlt

end Data
