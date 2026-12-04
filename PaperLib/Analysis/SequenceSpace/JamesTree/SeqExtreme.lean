module

public import PaperLib.Analysis.SequenceSpace.JamesTree.SeqSeparation
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.List.TFAE

/-!
# Extreme Points of the Closed Unit Ball of `SegmentJamesSpace`

This module proves the Argyros--González characterization of extreme points of closed balls in
`SegmentJamesSpace`:

1. **Strict $\ell^2$ convexity (`SegmentJamesSpace.mem_extremePoints_of_l2Norm_eq`)**: if
   `x.l2Norm = ‖x‖`, then `x` is an extreme point of `Metric.closedBall 0 ‖x‖`.
2. **Separation of extreme points (`SegmentJamesSpace.isSeparated_of_mem_extremePoints`)**: by
   compactness of separating partitions in `TreePartition`, any extreme point of
   `Metric.closedBall 0 ‖x‖` is separated.
3. **Argyros--González equivalence (`SegmentJamesSpace.extremePoints_unitBall_tfae`,
   `SegmentJamesSpace.mem_extremePoints_iff_isSeparated`)**: for `x : SegmentJamesSpace`,
   extremality in `Metric.closedBall 0 1`, `‖x‖ = 1 ∧ x.l2Norm = 1`, and `‖x‖ = 1 ∧ x.IsSeparated`
   are equivalent.

## Main declarations

* `SegmentJamesSpace.mem_extremePoints_closedBall_iff`,
  `SegmentJamesSpace.norm_eq_of_mem_extremePoints_closedBall`.
* `SegmentJamesSpace.mem_extremePoints_of_l2Norm_eq`,
  `SegmentJamesSpace.isSeparated_of_mem_extremePoints`.
* `SegmentJamesSpace.extremePoints_unitBall_tfae`,
  `SegmentJamesSpace.mem_extremePoints_iff_isSeparated`.

## Source correspondence

* Self-contained formalization of the Argyros--González (2025) extreme-point theorem in the
  segment-norm James space $J$.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace PaperLib

namespace SegmentJamesSpace

/-- Characterization of extreme points of closed balls `Metric.closedBall 0 ‖x‖` in
`SegmentJamesSpace`: `x` is an extreme point if and only if whenever `x` is a strict convex
combination `t • y + (1 - t) • z` (`0 < t < 1`) of elements with `‖y‖ = ‖x‖` and `‖z‖ = ‖x‖`,
we have `x = y ∧ x = z`. -/
theorem mem_extremePoints_closedBall_iff (x : SegmentJamesSpace) :
    x ∈ extremePoints ℝ (Metric.closedBall (0 : SegmentJamesSpace) ‖x‖) ↔
      (∀ y z : SegmentJamesSpace, ‖y‖ = ‖x‖ → ‖z‖ = ‖x‖ →
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, t • y + (1 - t) • z = x → x = y ∧ x = z) := by
  constructor
  · intro hx y z hy hz t ht hteq
    have hyb : y ∈ Metric.closedBall (0 : SegmentJamesSpace) ‖x‖ := by simp [hy]
    have hzb : z ∈ Metric.closedBall (0 : SegmentJamesSpace) ‖x‖ := by simp [hz]
    have hseg : x ∈ openSegment ℝ z y :=
      ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, by rw [add_comm, hteq]⟩
    have hzx : z = x := hx.2 hzb hyb hseg
    rw [openSegment_symm ℝ z y] at hseg
    have hyx : y = x := hx.2 hyb hzb hseg
    exact ⟨hyx.symm, hzx.symm⟩
  · intro h
    refine ⟨by simp, fun y hy z hz hx_seg ↦ ?_⟩
    rcases hx_seg with ⟨a, b, ha, hb, hab1, habx⟩
    have hyle : ‖y‖ ≤ ‖x‖ := mem_closedBall_zero_iff.mp hy
    have hzle : ‖z‖ ≤ ‖x‖ := mem_closedBall_zero_iff.mp hz
    have htri : ‖x‖ ≤ a * ‖y‖ + b * ‖z‖ := by
      calc ‖x‖ = ‖a • y + b • z‖ := by rw [habx]
        _ ≤ ‖a • y‖ + ‖b • z‖ := norm_add_le _ _
        _ = a * ‖y‖ + b * ‖z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
    have haxbx : a * ‖x‖ + b * ‖x‖ = ‖x‖ := by rw [← add_mul, hab1, one_mul]
    have hsum : a * (‖x‖ - ‖y‖) + b * (‖x‖ - ‖z‖) ≤ 0 := by linarith
    have ha_nonneg : 0 ≤ a * (‖x‖ - ‖y‖) := mul_nonneg ha.le (sub_nonneg.mpr hyle)
    have hb_nonneg : 0 ≤ b * (‖x‖ - ‖z‖) := mul_nonneg hb.le (sub_nonneg.mpr hzle)
    have hyeq : ‖y‖ = ‖x‖ := by
      have h0 : a * (‖x‖ - ‖y‖) = 0 := le_antisymm (by linarith) ha_nonneg
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact False.elim (ha.ne' h1)
      · linarith
    have hzeq : ‖z‖ = ‖x‖ := by
      have h0 : b * (‖x‖ - ‖z‖) = 0 := le_antisymm (by linarith) hb_nonneg
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact False.elim (hb.ne' h1)
      · linarith
    have haIoo : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha, by linarith⟩
    exact (h y z hyeq hzeq a haIoo (by rw [show 1 - a = b by linarith]; exact habx)).1.symm

/-- Every extreme point of `Metric.closedBall 0 r` in `SegmentJamesSpace` has norm `r`. -/
theorem norm_eq_of_mem_extremePoints_closedBall {x : SegmentJamesSpace} {r : ℝ}
    (hx : x ∈ extremePoints ℝ (Metric.closedBall (0 : SegmentJamesSpace) r)) :
    ‖x‖ = r := by
  have hxle : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx.1
  rcases eq_or_lt_of_le hxle with h | hlt
  · exact h
  · let δ : ℝ := (r - ‖x‖) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let y : SegmentJamesSpace := x + δ • basisVec 0
    let z : SegmentJamesSpace := x - δ • basisVec 0
    have hy : y ∈ Metric.closedBall (0 : SegmentJamesSpace) r := by
      rw [mem_closedBall_zero_iff]
      calc ‖y‖ ≤ ‖x‖ + ‖δ • basisVec 0‖ := norm_add_le _ _
        _ = ‖x‖ + δ := by rw [norm_smul, Real.norm_of_nonneg hδ.le, norm_basisVec, mul_one]
        _ ≤ r := by dsimp [δ]; linarith
    have hz : z ∈ Metric.closedBall (0 : SegmentJamesSpace) r := by
      rw [mem_closedBall_zero_iff]
      calc ‖z‖ ≤ ‖x‖ + ‖δ • basisVec 0‖ := norm_sub_le _ _
        _ = ‖x‖ + δ := by rw [norm_smul, Real.norm_of_nonneg hδ.le, norm_basisVec, mul_one]
        _ ≤ r := by dsimp [δ]; linarith
    have hseg : x ∈ openSegment ℝ y z := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext n
      simp only [add_apply, smul_apply, sub_apply, y, z]
      ring⟩
    have hyx : y = x := hx.2 hy hz hseg
    have h0 : δ • basisVec 0 = 0 := by
      have : x + δ • basisVec 0 = x + 0 := by simpa [y] using hyx
      exact add_left_cancel this
    have hnorm0 : ‖δ • basisVec 0‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, Real.norm_of_nonneg hδ.le, norm_basisVec, mul_one] at hnorm0
    exact False.elim (hδ.ne' hnorm0)

/-- If `x : SegmentJamesSpace` satisfies `x.l2Norm = ‖x‖`, then `x` is an extreme point of
`Metric.closedBall 0 ‖x‖`. -/
theorem mem_extremePoints_of_l2Norm_eq {x : SegmentJamesSpace} (h : x.l2Norm = ‖x‖) :
    x ∈ extremePoints ℝ (Metric.closedBall (0 : SegmentJamesSpace) ‖x‖) := by
  rw [mem_extremePoints_closedBall_iff]
  intro y z hy hz t ht hteq
  have hyle : y.l2Norm ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← hy]
    exact pow_le_pow_left₀ (l2Norm_nonneg y) (l2Norm_le_norm y) 2
  have hzle : z.l2Norm ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← hz]
    exact pow_le_pow_left₀ (l2Norm_nonneg z) (l2Norm_le_norm z) 2
  have hsum_diff : Summable (fun n : ℕ ↦ (y n - z n) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (((summable_sq_coord y).mul_left 2).add ((summable_sq_coord z).mul_left 2))
    nlinarith [sq_nonneg (y n + z n)]
  have hpt : ∀ n : ℕ, (x n) ^ 2 + (t * (1 - t)) * (y n - z n) ^ 2 =
      t * (y n) ^ 2 + (1 - t) * (z n) ^ 2 := fun n ↦ by
    have hxn : x n = t * y n + (1 - t) * z n := by
      rw [← hteq]
      simp
    rw [hxn]
    ring
  have htsum : x.l2Norm ^ 2 + (t * (1 - t)) * (∑' n : ℕ, (y n - z n) ^ 2) =
      t * y.l2Norm ^ 2 + (1 - t) * z.l2Norm ^ 2 := by
    rw [l2Norm_sq, l2Norm_sq, l2Norm_sq, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (summable_sq_coord x).tsum_add (hsum_diff.mul_left _),
      ← ((summable_sq_coord y).mul_left t).tsum_add ((summable_sq_coord z).mul_left (1 - t))]
    exact tsum_congr hpt
  have htpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hle0 : (t * (1 - t)) * (∑' n : ℕ, (y n - z n) ^ 2) ≤ 0 := by
    have h1 : t * y.l2Norm ^ 2 ≤ t * x.l2Norm ^ 2 :=
      mul_le_mul_of_nonneg_left (h ▸ hyle) ht.1.le
    have h2 : (1 - t) * z.l2Norm ^ 2 ≤ (1 - t) * x.l2Norm ^ 2 :=
      mul_le_mul_of_nonneg_left (h ▸ hzle) (sub_nonneg.mpr ht.2.le)
    have htx : t * x.l2Norm ^ 2 + (1 - t) * x.l2Norm ^ 2 = x.l2Norm ^ 2 := by ring
    linarith [htsum, h1, h2, htx]
  have hsum0 : (∑' n : ℕ, (y n - z n) ^ 2) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle0 htpos) (tsum_nonneg fun _ ↦ sq_nonneg _)
  have hyz : y = z := by
    ext n
    have hterm : (y n - z n) ^ 2 ≤ ∑' m : ℕ, (y m - z m) ^ 2 :=
      hsum_diff.le_tsum n (fun _ _ ↦ sq_nonneg _)
    have hsq0 : (y n - z n) ^ 2 = 0 := le_antisymm (hsum0 ▸ hterm) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  subst hyz
  have hxy : x = y := by
    rw [← hteq]
    ext n
    simp only [add_apply, smul_apply]
    ring
  exact ⟨hxy, hxy⟩

/-- If `x : SegmentJamesSpace` is an extreme point of `Metric.closedBall 0 ‖x‖`, then `x` is
separated. -/
theorem isSeparated_of_mem_extremePoints {x : SegmentJamesSpace}
    (hx : x ∈ extremePoints ℝ (Metric.closedBall (0 : SegmentJamesSpace) ‖x‖)) :
    x.IsSeparated := by
  classical
  intro m _ n _ hmn
  by_contra hno
  let u := DyadicTree.leftNode m
  let v := DyadicTree.leftNode n
  have huv : u ≠ v := fun h ↦ hmn (DyadicTree.leftNode_injective h)
  let K : Set TreePartition := {Q : TreePartition | Q.Separates u v}
  have hK_closed : IsClosed K := TreePartition.isClosed_separates u v
  have hK_compact : IsCompact K := hK_closed.isCompact
  have hK_ne : K.Nonempty :=
    ⟨TreePartition.singletons, TreePartition.separates_singletons_iff.mpr huv⟩
  obtain ⟨Q₀, hQ₀K, hQ₀max⟩ := hK_compact.exists_isMaxOn hK_ne
    (JamesTree.continuous_partitionNorm x.toJamesTree).continuousOn
  let M : ℝ := x.toJamesTree.partitionNorm Q₀
  have hM_le : M ≤ ‖x‖ := by
    rw [← norm_toJamesTree]
    exact JamesTree.partitionNorm_le_norm x.toJamesTree Q₀
  have hM_lt : M < ‖x‖ := by
    rcases eq_or_lt_of_le hM_le with hMeq | hMlt
    · exfalso
      let Q₁ := Q₀.restrict DyadicTree.leftBranch DyadicTree.isCompleteSubtree_leftBranch
      have hQ₁_sub : ∀ S ∈ Q₁.segments, S ⊆ DyadicTree.leftBranch := by
        intro S hS
        rcases TreePartition.mem_restrict.mp hS with ⟨S₀, _, rfl, _⟩
        exact Set.inter_subset_right
      have hQ₁_norm : x.toJamesTree.partitionNorm Q₁ = ‖x‖ := by
        rw [← JamesTree.partitionNorm_restrictSubtree DyadicTree.leftBranch
            DyadicTree.isCompleteSubtree_leftBranch x.toJamesTree Q₀,
          JamesTree.restrictSubtree_of_support_subset
            DyadicTree.isCompleteSubtree_leftBranch x.support_subset]
        exact hMeq
      let P₁ := SeqPartition.ofBranchTreePartition Q₁ (fun _ ↦ false)
        (fun S hS ↦ DyadicTree.leftBranch_def ▸ hQ₁_sub S hS)
      have hP₁_norm : P₁.partitionNorm x = ‖x‖ := by
        change x.partitionNorm P₁ = ‖x‖
        rw [partitionNorm_eq_toJamesTree,
          SeqPartition.toBranchTreePartition_ofBranchTreePartition Q₁ (fun _ ↦ false) _, hQ₁_norm]
      have hP₁_sep : P₁.Separates m n := by
        rw [← SeqPartition.separates_toBranchTreePartition_iff P₁ (fun _ ↦ false) m n,
          SeqPartition.toBranchTreePartition_ofBranchTreePartition Q₁ (fun _ ↦ false) _]
        intro S hS ⟨huS, hvS⟩
        rcases TreePartition.mem_restrict.mp hS with ⟨S₀, hS₀, rfl, _⟩
        have hu₀ : u ∈ S₀ := by simpa [u, DyadicTree.leftNode_eq_branchNode] using huS.1
        have hv₀ : v ∈ S₀ := by simpa [v, DyadicTree.leftNode_eq_branchNode] using hvS.1
        exact hQ₀K S₀ hS₀ ⟨hu₀, hv₀⟩
      exact hno ⟨P₁, hP₁_norm, hP₁_sep⟩
    · exact hMlt
  let δ : ℝ := (‖x‖ - M) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let w : SegmentJamesSpace := δ • (basisVec m - basisVec n)
  have hw_norm : ‖w‖ ≤ ‖x‖ - M := by
    calc ‖w‖ = δ * ‖basisVec m - basisVec n‖ := by
          rw [norm_smul, Real.norm_of_nonneg hδ.le]
      _ ≤ δ * (‖basisVec m‖ + ‖basisVec n‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) hδ.le
      _ = ‖x‖ - M := by
          rw [norm_basisVec, norm_basisVec]
          ring
  have hbasis_sum : ∀ (z : DyadicTree) (S : Set DyadicTree) (hS : DyadicTree.IsSegment S),
      (JamesTree.basisVec z).segmentSum S hS = if z ∈ S then 1 else 0 := fun z S hS ↦ by
    rw [JamesTree.basisVec_def, JamesTree.segmentSum_ofFinsupp, finsuppSegmentSum_single]
  have hpm_norm : ∀ s : ℝ, |s| ≤ 1 → ‖x + s • w‖ ≤ ‖x‖ := by
    intro s hs
    rw [← norm_toJamesTree, JamesTree.norm_eq_iSup_partitionNorm]
    refine ciSup_le fun Q ↦ ?_
    by_cases hQK : Q ∈ K
    · have hQ_le : x.toJamesTree.partitionNorm Q ≤ M := hQ₀max hQK
      calc (x + s • w).toJamesTree.partitionNorm Q
          ≤ x.toJamesTree.partitionNorm Q + (s • w).toJamesTree.partitionNorm Q := by
            rw [toJamesTree_add]
            exact JamesTree.partitionNorm_add_le _ _ Q
        _ ≤ M + ‖(s • w).toJamesTree‖ :=
            add_le_add hQ_le (JamesTree.partitionNorm_le_norm _ Q)
        _ ≤ M + (‖x‖ - M) := by
            rw [norm_toJamesTree, norm_smul, Real.norm_eq_abs]
            have hsw : |s| * ‖w‖ ≤ 1 * (‖x‖ - M) :=
              mul_le_mul hs hw_norm (norm_nonneg w) zero_le_one
            linarith
        _ = ‖x‖ := by ring
    · have hnot_sep : ¬ Q.Separates u v := hQK
      rw [TreePartition.separates_def] at hnot_sep
      push Not at hnot_sep
      rcases hnot_sep with ⟨S₀, hS₀, huS₀, hvS₀⟩
      have hw_zero : ∀ S ∈ Q.segments, ∀ hS : DyadicTree.IsSegment S,
          w.toJamesTree.segmentSum S hS = 0 := by
        intro S hS hSseg
        have hw_tree : w.toJamesTree = δ • (JamesTree.basisVec u - JamesTree.basisVec v) := by
          ext z
          simp [w, basisVec_def, u, v, DyadicTree.leftNode_eq_branchNode]
        rw [hw_tree, JamesTree.segmentSum_smul, JamesTree.segmentSum_sub,
          hbasis_sum u S hSseg, hbasis_sum v S hSseg]
        by_cases hSS₀ : S = S₀
        · subst hSS₀
          simp only [huS₀, ↓reduceIte, hvS₀, sub_self, mul_zero]
        · have hdisj := Q.pairwiseDisjoint hS hS₀ hSS₀
          have huS : u ∉ S := fun h ↦ Set.disjoint_left.mp hdisj h huS₀
          have hvS : v ∉ S := fun h ↦ Set.disjoint_left.mp hdisj h hvS₀
          simp only [huS, ↓reduceIte, hvS, sub_self, mul_zero]
      have hpart_eq : (x + s • w).toJamesTree.partitionNorm Q = x.toJamesTree.partitionNorm Q := by
        rw [JamesTree.partitionNorm_def, JamesTree.partitionNorm_def]
        congr 1
        refine tsum_congr fun S ↦ ?_
        rw [toJamesTree_add, toJamesTree_smul, JamesTree.segmentSum_add, JamesTree.segmentSum_smul,
          hw_zero S.1 S.2 _, mul_zero, add_zero]
      rw [hpart_eq, ← norm_toJamesTree]
      exact JamesTree.partitionNorm_le_norm x.toJamesTree Q
  have hy_ball : x + w ∈ Metric.closedBall (0 : SegmentJamesSpace) ‖x‖ := by
    rw [mem_closedBall_zero_iff]
    simpa using hpm_norm 1 (by norm_num)
  have hz_ball : x - w ∈ Metric.closedBall (0 : SegmentJamesSpace) ‖x‖ := by
    rw [mem_closedBall_zero_iff, sub_eq_add_neg, ← neg_one_smul ℝ w]
    exact hpm_norm (-1) (by norm_num)
  have hseg : x ∈ openSegment ℝ (x + w) (x - w) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext k
      simp only [add_apply, smul_apply, sub_apply]
      ring⟩
  have hxw : x + w = x := hx.2 hy_ball hz_ball hseg
  have hwm : w m = 0 := by
    have : (x + w) m = x m := congrFun (congrArg DFunLike.coe hxw) m
    simpa using this
  have hwm_pos : w m = δ := by
    simp [w, basisVec_apply, hmn]
  linarith

/-- Argyros--González (2025) characterization of extreme points of the closed unit ball of
`SegmentJamesSpace`:
1. `x ∈ extremePoints ℝ (Metric.closedBall 0 1)`,
2. `‖x‖ = 1 ∧ x.l2Norm = 1`,
3. `‖x‖ = 1 ∧ x.IsSeparated`. -/
theorem extremePoints_unitBall_tfae (x : SegmentJamesSpace) :
    [ x ∈ extremePoints ℝ (Metric.closedBall (0 : SegmentJamesSpace) 1),
      ‖x‖ = 1 ∧ x.l2Norm = 1,
      ‖x‖ = 1 ∧ x.IsSeparated ].TFAE := by
  tfae_have 1 → 3 := fun hx ↦ by
    have hnorm : ‖x‖ = 1 := norm_eq_of_mem_extremePoints_closedBall hx
    refine ⟨hnorm, isSeparated_of_mem_extremePoints ?_⟩
    simpa [hnorm] using hx
  tfae_have 3 → 2 := fun ⟨hnorm, hsep⟩ ↦
    ⟨hnorm, (l2Norm_eq_norm_of_isSeparated hsep).trans hnorm⟩
  tfae_have 2 → 1 := fun ⟨hnorm, hl2⟩ ↦ by
    have hx : x ∈ extremePoints ℝ (Metric.closedBall (0 : SegmentJamesSpace) ‖x‖) :=
      mem_extremePoints_of_l2Norm_eq (hl2.trans hnorm.symm)
    simpa [hnorm] using hx
  tfae_finish

/-- An element `x : SegmentJamesSpace` is an extreme point of the closed unit ball
`Metric.closedBall 0 1` if and only if `‖x‖ = 1` and `x` is separated. -/
theorem mem_extremePoints_iff_isSeparated (x : SegmentJamesSpace) :
    x ∈ extremePoints ℝ (Metric.closedBall (0 : SegmentJamesSpace) 1) ↔
      ‖x‖ = 1 ∧ x.IsSeparated :=
  (extremePoints_unitBall_tfae x).out 1 3

end SegmentJamesSpace

end PaperLib

end
