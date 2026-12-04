module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hyperplane Separation via Closest Pairs and Axis-Aligned Bounding Boxes

This module develops the Separating Axis Theorem (SAT) for compact convex sets via closest-point
projection in real inner product spaces, together with Axis-Aligned Bounding Box (AABB) pruning
and exact intersection characterizations in $\mathbb{R}^n$:

1. **Directional scalar projections (`Convex.scalarProj`)**: orthogonal projection of a subset
   $S \subseteq E$ along a vector $v \in E$, preserving compactness (`Convex.isCompact_scalarProj`),
   convexity (`Convex.convex_scalarProj`), and connectedness (`Convex.connected_scalarProj`), and
   collapsing to a closed interval $[\inf, \sup]$ for nonempty compact convex sets
   (`Convex.scalarProj_eq_Icc`).
2. **Closest-point separation (`Convex.exists_closestPair_separatingAxis`)**: for nonempty disjoint
   compact convex sets $U, V$ in a real inner product space $E$, any pair
   $(p_U, p_V) \in U \times V$ minimizing $\|x - y\|^2$ yields a nonzero separating axis
   $v = p_U - p_V$ with $\langle b, v \rangle \le \langle p_V, v \rangle < \langle p_U, v \rangle
   \le \langle a, v \rangle$ for all $a \in U$ and $b \in V$.
3. **Separating Axis Theorem (`Convex.disjoint_iff_exists_separatingAxis`)**: compact convex
   subsets $U, V \subseteq E$ of a real inner product space $E$ are disjoint if and only if there
   exists $v \in E$ such that their scalar projections along $v$ are disjoint.
4. **Axis-Aligned Bounding Box pruning and exact intersection tests (`Convex.coordBounds`,
   `Convex.aabb`)**: outer box enclosure (`Convex.subset_aabb`), broad-phase AABB disjointness
   pruning (`Convex.disjoint_of_disjoint_aabb`), and exact intersection equivalences combining AABB
   overlap with non-separation across all axes (`Convex.inter_nonempty_iff_aabb_and_not_separated`)
   or along a single closest-pair axis (`Convex.inter_nonempty_iff_aabb_and_closestPair`).
5. **Two-dimensional Euclidean non-vacuity witnesses**: explicit disjoint and intersecting compact
   convex configurations in $\mathbb{R}^2$ demonstrating AABB pruning, overlapping-AABB separation,
   and non-separated intersection (`Convex.exists_disjoint_compact_convex_separatingAxis_finTwo`,
   `Convex.exists_disjoint_compact_convex_overlapping_aabb_finTwo`,
   `Convex.exists_nonempty_inter_compact_convex_finTwo`).

## Main declarations

- `Convex.scalarProj`, `Convex.scalarProj_def`, `Convex.mem_scalarProj_iff`,
  `Convex.scalarProj_empty`, `Convex.scalarProj_nonempty_iff`, `Convex.scalarProj_mono`,
  `Convex.isCompact_scalarProj`, `Convex.convex_scalarProj`, `Convex.connected_scalarProj`,
  `Convex.scalarProj_eq_Icc`, `Convex.disjoint_of_disjoint_scalarProj`.
- `Convex.exists_closestPair_separatingAxis`, `Convex.disjoint_iff_exists_separatingAxis`.
- `Convex.coordBounds`, `Convex.coordBounds_def`, `Convex.mem_coordBounds_iff`,
  `Convex.coordBounds_empty`, `Convex.coordBounds_nonempty_iff`,
  `Convex.coordBounds_eq_scalarProj_single`, `Convex.isCompact_coordBounds`,
  `Convex.convex_coordBounds`, `Convex.coordBounds_eq_Icc`.
- `Convex.aabb`, `Convex.aabb_def`, `Convex.mem_aabb_iff`, `Convex.subset_aabb`,
  `Convex.disjoint_of_disjoint_aabb`, `Convex.disjoint_aabb_of_disjoint_coordBounds`,
  `Convex.inter_nonempty_iff_aabb_and_not_separated`,
  `Convex.inter_nonempty_iff_aabb_and_closestPair`.
- `Convex.exists_disjoint_compact_convex_separatingAxis_finTwo`,
  `Convex.exists_disjoint_compact_convex_overlapping_aabb_finTwo`,
  `Convex.exists_nonempty_inter_compact_convex_finTwo`.
-/

public section

open Filter Set
open scoped Topology

namespace Convex

/-! ### 1. Directional Scalar Projections -/

section ScalarProj

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The directional scalar projection of a subset `s : Set E` along a vector `v : E`, defined as
the image `{ inner ℝ x v | x ∈ s } ⊆ ℝ`. -/
@[expose] def scalarProj (v : E) (s : Set E) : Set ℝ :=
  (fun x ↦ inner ℝ x v) '' s

theorem scalarProj_def (v : E) (s : Set E) :
    scalarProj v s = (fun x ↦ inner ℝ x v) '' s :=
  rfl

@[simp, grind =]
theorem mem_scalarProj_iff (v : E) (s : Set E) (r : ℝ) :
    r ∈ scalarProj v s ↔ ∃ x ∈ s, inner ℝ x v = r :=
  Iff.rfl

@[simp, grind =]
theorem scalarProj_empty (v : E) :
    scalarProj v (∅ : Set E) = ∅ :=
  image_empty _

@[simp, grind =]
theorem scalarProj_nonempty_iff (v : E) (s : Set E) :
    (scalarProj v s).Nonempty ↔ s.Nonempty :=
  image_nonempty

/-- Directional scalar projection is monotone with respect to set inclusion. -/
theorem scalarProj_mono (v : E) {s t : Set E} (hst : s ⊆ t) :
    scalarProj v s ⊆ scalarProj v t :=
  image_mono hst

/-- The directional scalar projection of a compact set is compact in `ℝ`. -/
theorem isCompact_scalarProj (v : E) {s : Set E} (hs : IsCompact s) :
    IsCompact (scalarProj v s) :=
  hs.image (continuous_id.inner continuous_const)

/-- The directional scalar projection of a convex set is convex in `ℝ`. -/
theorem convex_scalarProj (v : E) {s : Set E} (hs : Convex ℝ s) :
    Convex ℝ (scalarProj v s) := by
  have hlin : (fun x ↦ inner ℝ x v) = (innerSL ℝ v : E → ℝ) :=
    funext fun x ↦ real_inner_comm v x
  rw [scalarProj_def, hlin]
  exact hs.linear_image (innerSL ℝ v).toLinearMap

/-- The directional scalar projection of a connected set is connected in `ℝ`. -/
theorem connected_scalarProj (v : E) {s : Set E} (hs : IsConnected s) :
    IsConnected (scalarProj v s) :=
  hs.image _ (continuous_id.inner continuous_const).continuousOn

/-- For a nonempty compact convex set `s`, the directional scalar projection along `v` equals the
closed interval `[sInf (scalarProj v s), sSup (scalarProj v s)]`. -/
theorem scalarProj_eq_Icc (v : E) {s : Set E}
    (hs_ne : s.Nonempty) (hs_cpt : IsCompact s) (hs_conv : Convex ℝ s) :
    scalarProj v s = Icc (sInf (scalarProj v s)) (sSup (scalarProj v s)) := by
  have hne : (scalarProj v s).Nonempty := (scalarProj_nonempty_iff v s).mpr hs_ne
  have hcpt : IsCompact (scalarProj v s) := isCompact_scalarProj v hs_cpt
  have hconv : Convex ℝ (scalarProj v s) := convex_scalarProj v hs_conv
  refine Subset.antisymm (fun r hr ↦ ⟨csInf_le hcpt.bddBelow hr, le_csSup hcpt.bddAbove hr⟩) ?_
  exact hconv.ordConnected.out (hcpt.sInf_mem hne) (hcpt.sSup_mem hne)

/-- If two sets have disjoint scalar projections along some vector `v`, then the sets themselves
are disjoint. -/
theorem disjoint_of_disjoint_scalarProj {v : E} {U V : Set E}
    (h : Disjoint (scalarProj v U) (scalarProj v V)) :
    Disjoint U V := by
  rw [disjoint_left] at h ⊢
  intro x hxU hxV
  exact h ⟨x, hxU, rfl⟩ ⟨x, hxV, rfl⟩

end ScalarProj

/-! ### 2. Closest-Point Separation and the Separating Axis Theorem -/

section SeparatingAxis

private lemma inner_nonneg_of_isMinOn_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Set E} (hU_conv : Convex ℝ U) {pU a : E}
    (hpU : pU ∈ U) (ha : a ∈ U) (v : E)
    (hmin : ∀ x ∈ U, ‖v‖ ^ 2 ≤ ‖v + (x - pU)‖ ^ 2) :
    0 ≤ inner ℝ (a - pU) v := by
  by_contra hlt
  push Not at hlt
  set w : E := a - pU
  have hpos_num : 0 < -inner ℝ w v := neg_pos.mpr hlt
  have hpos_den : 0 < ‖w‖ ^ 2 + 1 := by positivity
  set t : ℝ := min (1 / 2) (-inner ℝ w v / (‖w‖ ^ 2 + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hpos_num hpos_den)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_nonneg : 0 ≤ t := ht_pos.le
  have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht_lt_one.le
  have hat_mem : (1 - t) • pU + t • a ∈ U :=
    hU_conv hpU ha h1t_nonneg ht_nonneg (sub_add_cancel 1 t)
  have hat_sub : (1 - t) • pU + t • a - pU = t • w := by
    simp only [w, sub_smul, one_smul, smul_sub]
    abel
  have hcomm : inner ℝ v w = inner ℝ w v := real_inner_comm _ _
  have hsq := hmin ((1 - t) • pU + t • a) hat_mem
  rw [hat_sub, norm_add_sq_real, inner_smul_right, hcomm, norm_smul,
    Real.norm_of_nonneg ht_nonneg, mul_pow] at hsq
  have hlin : 0 ≤ t * (2 * inner ℝ w v + t * ‖w‖ ^ 2) := by linarith
  have hfac : 0 ≤ 2 * inner ℝ w v + t * ‖w‖ ^ 2 :=
    nonneg_of_mul_nonneg_right hlin ht_pos
  have ht_le : t ≤ -inner ℝ w v / (‖w‖ ^ 2 + 1) := min_le_right _ _
  have hbound : t * ‖w‖ ^ 2 ≤ -inner ℝ w v := by
    calc
      t * ‖w‖ ^ 2 ≤ t * (‖w‖ ^ 2 + 1) := by nlinarith
      _ ≤ (-inner ℝ w v / (‖w‖ ^ 2 + 1)) * (‖w‖ ^ 2 + 1) := by nlinarith
      _ = -inner ℝ w v := div_mul_cancel₀ _ hpos_den.ne'
  linarith

private lemma separatingAxis_of_isMinOn_of_disjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U V : Set E} (hU_conv : Convex ℝ U) (hV_conv : Convex ℝ V)
    {pU pV : E} (hpU : pU ∈ U) (hpV : pV ∈ V)
    (hmin : IsMinOn (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2) (U ×ˢ V) (pU, pV))
    (hdisj : Disjoint U V) :
    pU - pV ≠ 0 ∧
    (∀ a ∈ U, ∀ b ∈ V,
      inner ℝ b (pU - pV) ≤ inner ℝ pV (pU - pV) ∧
      inner ℝ pV (pU - pV) < inner ℝ pU (pU - pV) ∧
      inner ℝ pU (pU - pV) ≤ inner ℝ a (pU - pV)) ∧
    Disjoint (scalarProj (pU - pV) U) (scalarProj (pU - pV) V) := by
  set v : E := pU - pV
  have hv_ne : v ≠ 0 := by
    intro hv0
    have heq : pU = pV := sub_eq_zero.mp hv0
    exact Set.disjoint_left.mp hdisj hpU (heq ▸ hpV)
  have hU_ineq : ∀ a ∈ U, inner ℝ pU v ≤ inner ℝ a v := by
    intro a ha
    have h0 : 0 ≤ inner ℝ (a - pU) v := by
      refine inner_nonneg_of_isMinOn_norm_sq hU_conv hpU ha v fun x hx ↦ ?_
      have hx_eq : v + (x - pU) = x - pV := by
        simp only [v]
        abel
      rw [hx_eq]
      exact hmin (a := (x, pV)) ⟨hx, hpV⟩
    rw [inner_sub_left] at h0
    linarith
  have hV_ineq : ∀ b ∈ V, inner ℝ b v ≤ inner ℝ pV v := by
    intro b hb
    have h0 : 0 ≤ inner ℝ (b - pV) (-v) := by
      refine inner_nonneg_of_isMinOn_norm_sq hV_conv hpV hb (-v) fun y hy ↦ ?_
      have hy_eq : -v + (y - pV) = -(pU - y) := by
        simp only [v]
        abel
      rw [norm_neg, hy_eq, norm_neg]
      exact hmin (a := (pU, y)) ⟨hpU, hy⟩
    rw [inner_sub_left, inner_neg_right, inner_neg_right] at h0
    linarith
  have hstrict : inner ℝ pV v < inner ℝ pU v := by
    have hdiff : inner ℝ pU v - inner ℝ pV v = ‖v‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    linarith
  have hproj_disj : Disjoint (scalarProj v U) (scalarProj v V) := by
    rw [disjoint_left]
    rintro r ⟨a, ha, rfl⟩ ⟨b, hb, hbr⟩
    have ha' := hU_ineq a ha
    have hb' := hV_ineq b hb
    linarith
  exact ⟨hv_ne, fun a ha b hb ↦ ⟨hV_ineq b hb, hstrict, hU_ineq a ha⟩, hproj_disj⟩

/-- **Closest-point separating axis**: for any two disjoint nonempty compact convex sets `U` and
`V` in a real inner product space `E`, there exists a closest pair `(pU, pV) ∈ U ×ˢ V` minimizing
`‖x - y‖ ^ 2` such that `v := pU - pV ≠ 0` strictly separates `U` and `V` via
`inner ℝ b v ≤ inner ℝ pV v < inner ℝ pU v ≤ inner ℝ a v` for all `a ∈ U`, `b ∈ V`, and
`Disjoint (scalarProj v U) (scalarProj v V)`. -/
theorem exists_closestPair_separatingAxis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U V : Set E}
    (hU_ne : U.Nonempty) (hU_cpt : IsCompact U) (hU_conv : Convex ℝ U)
    (hV_ne : V.Nonempty) (hV_cpt : IsCompact V) (hV_conv : Convex ℝ V)
    (hdisj : Disjoint U V) :
    ∃ pU ∈ U, ∃ pV ∈ V,
      IsMinOn (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2) (U ×ˢ V) (pU, pV) ∧
      pU - pV ≠ 0 ∧
      (∀ a ∈ U, ∀ b ∈ V,
        inner ℝ b (pU - pV) ≤ inner ℝ pV (pU - pV) ∧
        inner ℝ pV (pU - pV) < inner ℝ pU (pU - pV) ∧
        inner ℝ pU (pU - pV) ≤ inner ℝ a (pU - pV)) ∧
      Disjoint (scalarProj (pU - pV) U) (scalarProj (pU - pV) V) := by
  have hf_cont : Continuous (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2) :=
    ((continuous_fst.sub continuous_snd).norm).pow 2
  obtain ⟨⟨pU, pV⟩, ⟨hpU, hpV⟩, hmin⟩ :=
    (hU_cpt.prod hV_cpt).exists_isMinOn (hU_ne.prod hV_ne) hf_cont.continuousOn
  obtain ⟨hv_ne, hsep, hproj_disj⟩ :=
    separatingAxis_of_isMinOn_of_disjoint hU_conv hV_conv hpU hpV hmin hdisj
  exact ⟨pU, hpU, pV, hpV, hmin, hv_ne, hsep, hproj_disj⟩

/-- **Separating Axis Theorem**: two compact convex sets `U` and `V` in a real inner product
space `E` are disjoint if and only if there exists a vector `v : E` along which their directional
scalar projections `scalarProj v U` and `scalarProj v V` are disjoint. -/
theorem disjoint_iff_exists_separatingAxis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U V : Set E}
    (hU_cpt : IsCompact U) (hU_conv : Convex ℝ U)
    (hV_cpt : IsCompact V) (hV_conv : Convex ℝ V) :
    Disjoint U V ↔ ∃ v : E, Disjoint (scalarProj v U) (scalarProj v V) := by
  constructor
  · intro hdisj
    rcases U.eq_empty_or_nonempty with rfl | hU_ne
    · exact ⟨0, by simp⟩
    rcases V.eq_empty_or_nonempty with rfl | hV_ne
    · exact ⟨0, by simp⟩
    obtain ⟨pU, _, pV, _, _, _, _, hproj_disj⟩ :=
      exists_closestPair_separatingAxis hU_ne hU_cpt hU_conv hV_ne hV_cpt hV_conv hdisj
    exact ⟨pU - pV, hproj_disj⟩
  · rintro ⟨v, hv⟩
    exact disjoint_of_disjoint_scalarProj hv

end SeparatingAxis

/-! ### 3. Axis-Aligned Bounding Boxes and Exact Intersection Tests -/

section AABB

/-- The `i`-th coordinate projection `{ x i | x ∈ U } ⊆ ℝ` of a subset
`U : Set (EuclideanSpace ℝ (Fin n))`. -/
@[expose] def coordBounds {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n) : Set ℝ :=
  (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) '' U

theorem coordBounds_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    coordBounds U i = (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) '' U :=
  rfl

@[simp, grind =]
theorem mem_coordBounds_iff {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n) (r : ℝ) :
    r ∈ coordBounds U i ↔ ∃ x ∈ U, x i = r :=
  Iff.rfl

@[simp, grind =]
theorem coordBounds_empty {n : ℕ} (i : Fin n) :
    coordBounds (∅ : Set (EuclideanSpace ℝ (Fin n))) i = ∅ :=
  image_empty _

@[simp, grind =]
theorem coordBounds_nonempty_iff {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    (coordBounds U i).Nonempty ↔ U.Nonempty :=
  image_nonempty

/-- In `EuclideanSpace ℝ (Fin n)`, the `i`-th coordinate bounds of `U` equal the scalar
projection of `U` along the `i`-th standard basis vector `EuclideanSpace.single i 1`. -/
theorem coordBounds_eq_scalarProj_single {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    coordBounds U i = scalarProj (EuclideanSpace.single i 1) U := by
  ext r
  simp [EuclideanSpace.inner_single_right]

/-- The `i`-th coordinate bounds of a compact subset of `EuclideanSpace ℝ (Fin n)` are
compact. -/
theorem isCompact_coordBounds {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsCompact U) (i : Fin n) :
    IsCompact (coordBounds U i) := by
  rw [coordBounds_eq_scalarProj_single]
  exact isCompact_scalarProj _ hU

/-- The `i`-th coordinate bounds of a convex subset of `EuclideanSpace ℝ (Fin n)` are convex. -/
theorem convex_coordBounds {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : Convex ℝ U) (i : Fin n) :
    Convex ℝ (coordBounds U i) := by
  rw [coordBounds_eq_scalarProj_single]
  exact convex_scalarProj _ hU

/-- For a nonempty compact convex set `U` in `EuclideanSpace ℝ (Fin n)`, the `i`-th coordinate
projection equals `[sInf (coordBounds U i), sSup (coordBounds U i)]`. -/
theorem coordBounds_eq_Icc {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_ne : U.Nonempty) (hU_cpt : IsCompact U) (hU_conv : Convex ℝ U) (i : Fin n) :
    coordBounds U i = Icc (sInf (coordBounds U i)) (sSup (coordBounds U i)) := by
  rw [coordBounds_eq_scalarProj_single]
  exact scalarProj_eq_Icc _ hU_ne hU_cpt hU_conv

/-- The Axis-Aligned Bounding Box (AABB) of `U : Set (EuclideanSpace ℝ (Fin n))`, consisting of
all points whose `i`-th coordinate lies in `coordBounds U i` for every `i : Fin n`. -/
@[expose] def aabb {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ coordBounds U i}

theorem aabb_def {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) :
    aabb U = {x | ∀ i, x i ∈ coordBounds U i} :=
  rfl

@[simp, grind =]
theorem mem_aabb_iff {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ aabb U ↔ ∀ i, x i ∈ coordBounds U i :=
  Iff.rfl

/-- Every set `U` in `EuclideanSpace ℝ (Fin n)` is contained in its Axis-Aligned Bounding Box
`aabb U`. -/
theorem subset_aabb {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) :
    U ⊆ aabb U :=
  fun x hx _ ↦ ⟨x, hx, rfl⟩

/-- **Broad-phase AABB pruning**: if the Axis-Aligned Bounding Boxes `aabb U` and `aabb V` are
disjoint, then `U` and `V` are disjoint. -/
theorem disjoint_of_disjoint_aabb {n : ℕ} {U V : Set (EuclideanSpace ℝ (Fin n))}
    (h : Disjoint (aabb U) (aabb V)) :
    Disjoint U V :=
  h.mono (subset_aabb U) (subset_aabb V)

/-- If the `i`-th coordinate bounds of `U` and `V` are disjoint for some coordinate `i`, then
their Axis-Aligned Bounding Boxes are disjoint. -/
theorem disjoint_aabb_of_disjoint_coordBounds {n : ℕ} {U V : Set (EuclideanSpace ℝ (Fin n))}
    {i : Fin n} (h : Disjoint (coordBounds U i) (coordBounds V i)) :
    Disjoint (aabb U) (aabb V) := by
  rw [disjoint_left] at h ⊢
  intro x hxU hxV
  exact h (hxU i) (hxV i)

/-- **Combined AABB and Separating Axis intersection test**: for compact convex sets `U` and `V`
in `EuclideanSpace ℝ (Fin n)`, `U ∩ V` is nonempty if and only if their Axis-Aligned Bounding
Boxes intersect and no direction `v` separates `scalarProj v U` from `scalarProj v V`. -/
theorem inter_nonempty_iff_aabb_and_not_separated {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hU_cpt : IsCompact U) (hU_conv : Convex ℝ U)
    (hV_cpt : IsCompact V) (hV_conv : Convex ℝ V) :
    (U ∩ V).Nonempty ↔
      (aabb U ∩ aabb V).Nonempty ∧ ∀ v, ¬ Disjoint (scalarProj v U) (scalarProj v V) := by
  constructor
  · intro hUV
    refine ⟨hUV.mono (inter_subset_inter (subset_aabb U) (subset_aabb V)), fun v hv ↦ ?_⟩
    exact Set.not_disjoint_iff_nonempty_inter.mpr hUV (disjoint_of_disjoint_scalarProj hv)
  · rintro ⟨_, hnot_sep⟩
    have hnot_disj : ¬ Disjoint U V := by
      rw [disjoint_iff_exists_separatingAxis hU_cpt hU_conv hV_cpt hV_conv]
      push Not
      exact hnot_sep
    exact Set.not_disjoint_iff_nonempty_inter.mp hnot_disj

/-- **Closest-pair AABB and single-axis intersection test**: for convex sets `U` and `V` in
`EuclideanSpace ℝ (Fin n)` and any closest pair `(pU, pV) ∈ U ×ˢ V` minimizing `‖x - y‖ ^ 2`,
`U ∩ V` is nonempty if and only if `aabb U ∩ aabb V` is nonempty and the single closest-pair axis
`pU - pV` does not separate `scalarProj (pU - pV) U` from `scalarProj (pU - pV) V`. -/
theorem inter_nonempty_iff_aabb_and_closestPair {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hU_conv : Convex ℝ U) (hV_conv : Convex ℝ V)
    {pU pV : EuclideanSpace ℝ (Fin n)} (hpU : pU ∈ U) (hpV : pV ∈ V)
    (hmin : IsMinOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖p.1 - p.2‖ ^ 2)
      (U ×ˢ V) (pU, pV)) :
    (U ∩ V).Nonempty ↔
      (aabb U ∩ aabb V).Nonempty ∧
        ¬ Disjoint (scalarProj (pU - pV) U) (scalarProj (pU - pV) V) := by
  constructor
  · intro hUV
    refine ⟨hUV.mono (inter_subset_inter (subset_aabb U) (subset_aabb V)), fun hv ↦ ?_⟩
    exact Set.not_disjoint_iff_nonempty_inter.mpr hUV (disjoint_of_disjoint_scalarProj hv)
  · rintro ⟨_, hnot_sep⟩
    have hnot_disj : ¬ Disjoint U V := by
      intro hdisj
      obtain ⟨_, _, hproj_disj⟩ :=
        separatingAxis_of_isMinOn_of_disjoint hU_conv hV_conv hpU hpV hmin hdisj
      exact hnot_sep hproj_disj
    exact Set.not_disjoint_iff_nonempty_inter.mp hnot_disj

end AABB

/-! ### 4. Two-Dimensional Euclidean Non-Vacuity Witnesses -/

section Witnesses

private def boxFinTwo (a₀ b₀ a₁ b₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁}

private lemma mem_boxFinTwo_iff {a₀ b₀ a₁ b₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ boxFinTwo a₀ b₀ a₁ b₁ ↔ x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁ :=
  Iff.rfl

private def mkFinTwo (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₀, x₁]

@[simp]
private lemma mkFinTwo_zero (x₀ x₁ : ℝ) : mkFinTwo x₀ x₁ 0 = x₀ := rfl

@[simp]
private lemma mkFinTwo_one (x₀ x₁ : ℝ) : mkFinTwo x₀ x₁ 1 = x₁ := rfl

private lemma boxFinTwo_nonempty {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    (boxFinTwo a₀ b₀ a₁ b₁).Nonempty :=
  ⟨mkFinTwo a₀ a₁, ⟨left_mem_Icc.mpr h₀, left_mem_Icc.mpr h₁⟩⟩

private lemma isCompact_boxFinTwo (a₀ b₀ a₁ b₁ : ℝ) :
    IsCompact (boxFinTwo a₀ b₀ a₁ b₁) := by
  have hpi : IsCompact (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Icc a₀ b₀ else Icc a₁ b₁) :=
    isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc
  have himg : (WithLp.equiv 2 (Fin 2 → ℝ)).symm ''
      (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Icc a₀ b₀ else Icc a₁ b₁) =
      boxFinTwo a₀ b₀ a₁ b₁ := by
    ext x
    simp only [mem_image, Set.mem_pi, mem_univ, forall_true_left, mem_boxFinTwo_iff]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨hf 0, hf 1⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨fun i ↦ x i, fun i ↦ ?_, rfl⟩
      fin_cases i
      · exact hx0
      · exact hx1
  rw [← himg]
  exact hpi.image (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).symm.continuous

private lemma convex_boxFinTwo (a₀ b₀ a₁ b₁ : ℝ) :
    Convex ℝ (boxFinTwo a₀ b₀ a₁ b₁) := by
  intro x hx y hy u v hu hv huv
  simp only [mem_boxFinTwo_iff] at hx hy ⊢
  exact ⟨convex_Icc a₀ b₀ hx.1 hy.1 hu hv huv, convex_Icc a₁ b₁ hx.2 hy.2 hu hv huv⟩

private lemma isCompact_segment_finTwo (x y : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (segment ℝ x y) := by
  have himg : (fun t : ℝ ↦ (1 - t) • x + t • y) '' Icc (0 : ℝ) 1 = segment ℝ x y := by
    ext z
    simp only [mem_image, segment_eq_image']
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨t, ⟨ht0, ht1⟩, by module⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨t, ⟨ht0, ht1⟩, by module⟩
  rw [← himg]
  exact isCompact_Icc.image (by fun_prop)

/-- **Non-vacuity witness (disjoint boxes with AABB and closest-pair separation)**: in
`EuclideanSpace ℝ (Fin 2)`, the axis-aligned boxes `[0, 1] × [0, 1]` and `[3, 4] × [0, 1]` are
nonempty, compact, convex, and disjoint, with disjoint AABBs, an explicit closest pair
`((1, 0), (3, 0))`, and a nonzero separating axis `v = pU - pV`. -/
theorem exists_disjoint_compact_convex_separatingAxis_finTwo :
    ∃ U V : Set (EuclideanSpace ℝ (Fin 2)),
      U.Nonempty ∧ IsCompact U ∧ Convex ℝ U ∧
      V.Nonempty ∧ IsCompact V ∧ Convex ℝ V ∧
      Disjoint (aabb U) (aabb V) ∧ Disjoint U V ∧
      ∃ pU ∈ U, ∃ pV ∈ V,
        IsMinOn
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖p.1 - p.2‖ ^ 2)
          (U ×ˢ V) (pU, pV) ∧
        pU - pV ≠ 0 ∧
        Disjoint (scalarProj (pU - pV) U) (scalarProj (pU - pV) V) := by
  let U := boxFinTwo 0 1 0 1
  let V := boxFinTwo 3 4 0 1
  let pU := mkFinTwo 1 0
  let pV := mkFinTwo 3 0
  have hU_ne : U.Nonempty := boxFinTwo_nonempty (by norm_num) (by norm_num)
  have hV_ne : V.Nonempty := boxFinTwo_nonempty (by norm_num) (by norm_num)
  have hpU : pU ∈ U := by simp [U, pU, mem_boxFinTwo_iff]
  have hpV : pV ∈ V := by simp [V, pV, mem_boxFinTwo_iff]; norm_num
  have hdisj_aabb : Disjoint (aabb U) (aabb V) := by
    refine disjoint_aabb_of_disjoint_coordBounds (i := 0) ?_
    rw [disjoint_left]
    rintro r ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    simp only [U, V, mem_boxFinTwo_iff] at hx hy
    linarith [hx.1.2, hy.1.1]
  have hdisj : Disjoint U V := disjoint_of_disjoint_aabb hdisj_aabb
  have hmin : IsMinOn
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖p.1 - p.2‖ ^ 2)
      (U ×ˢ V) (pU, pV) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [U, V, mem_boxFinTwo_iff] at hx hy
    have hnorm_p : ‖pU - pV‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [pU, pV]
      norm_num
    have hnorm_xy : 4 ≤ ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hx0 : 2 ≤ y 0 - x 0 := by linarith [hx.1.2, hy.1.1]
      have hsq0 : 4 ≤ (x 0 - y 0) ^ 2 := by nlinarith
      have hsq1 : 0 ≤ (x 1 - y 1) ^ 2 := sq_nonneg _
      linarith
    exact le_trans hnorm_p.le hnorm_xy
  obtain ⟨hv_ne, _, hproj_disj⟩ :=
    separatingAxis_of_isMinOn_of_disjoint
      (convex_boxFinTwo 0 1 0 1) (convex_boxFinTwo 3 4 0 1) hpU hpV hmin hdisj
  exact ⟨U, V, hU_ne, isCompact_boxFinTwo 0 1 0 1, convex_boxFinTwo 0 1 0 1,
    hV_ne, isCompact_boxFinTwo 3 4 0 1, convex_boxFinTwo 3 4 0 1,
    hdisj_aabb, hdisj, pU, hpU, pV, hpV, hmin, hv_ne, hproj_disj⟩

/-- **Non-vacuity witness (overlapping AABBs yet disjoint compact convex sets)**: in
`EuclideanSpace ℝ (Fin 2)`, the segments `[(0, 1), (1, 2)]` and `[(1, 0), (2, 1)]` have
overlapping AABBs containing `(1, 1)`, yet are compact, convex, and disjoint, separated by the
diagonal axis `v = (-1, 1)`. -/
theorem exists_disjoint_compact_convex_overlapping_aabb_finTwo :
    ∃ U V : Set (EuclideanSpace ℝ (Fin 2)),
      U.Nonempty ∧ IsCompact U ∧ Convex ℝ U ∧
      V.Nonempty ∧ IsCompact V ∧ Convex ℝ V ∧
      (aabb U ∩ aabb V).Nonempty ∧ Disjoint U V ∧
      ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ Disjoint (scalarProj v U) (scalarProj v V) := by
  let U := segment ℝ (mkFinTwo 0 1) (mkFinTwo 1 2)
  let V := segment ℝ (mkFinTwo 1 0) (mkFinTwo 2 1)
  let v := mkFinTwo (-1) 1
  have hU_ne : U.Nonempty := ⟨mkFinTwo 0 1, left_mem_segment ℝ _ _⟩
  have hV_ne : V.Nonempty := ⟨mkFinTwo 1 0, left_mem_segment ℝ _ _⟩
  have hU_cpt : IsCompact U := isCompact_segment_finTwo _ _
  have hV_cpt : IsCompact V := isCompact_segment_finTwo _ _
  have hU_conv : Convex ℝ U := convex_segment _ _
  have hV_conv : Convex ℝ V := convex_segment _ _
  have haabb : (aabb U ∩ aabb V).Nonempty := by
    refine ⟨mkFinTwo 1 1, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨mkFinTwo 1 2, right_mem_segment ℝ _ _, rfl⟩
      · exact ⟨mkFinTwo 0 1, left_mem_segment ℝ _ _, rfl⟩
    · intro i
      fin_cases i
      · exact ⟨mkFinTwo 1 0, left_mem_segment ℝ _ _, rfl⟩
      · exact ⟨mkFinTwo 2 1, right_mem_segment ℝ _ _, rfl⟩
  have hproj_disj : Disjoint (scalarProj v U) (scalarProj v V) := by
    rw [disjoint_left]
    rintro r ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
    rcases hy with ⟨c, d, hc, hd, hcd, hy_eq⟩
    subst hy_eq
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkFinTwo_zero, mkFinTwo_one,
      star_trivial, v] at hyx
    linarith
  have hdisj : Disjoint U V := disjoint_of_disjoint_scalarProj hproj_disj
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : v 0 = 0 := by simp [hv0]
    simp [v] at h0
  exact ⟨U, V, hU_ne, hU_cpt, hU_conv, hV_ne, hV_cpt, hV_conv, haabb, hdisj, v, hv_ne, hproj_disj⟩

/-- **Non-vacuity witness (intersecting compact convex boxes)**: in `EuclideanSpace ℝ (Fin 2)`,
the boxes `[0, 1] × [0, 1]` and `[1/2, 2] × [1/2, 2]` are nonempty, compact, and convex with
nonempty intersection `(U ∩ V).Nonempty`, nonempty AABB intersection, and non-disjoint scalar
projections along every direction `v`. -/
theorem exists_nonempty_inter_compact_convex_finTwo :
    ∃ U V : Set (EuclideanSpace ℝ (Fin 2)),
      U.Nonempty ∧ IsCompact U ∧ Convex ℝ U ∧
      V.Nonempty ∧ IsCompact V ∧ Convex ℝ V ∧
      (U ∩ V).Nonempty ∧ (aabb U ∩ aabb V).Nonempty ∧
      ∀ v : EuclideanSpace ℝ (Fin 2), ¬ Disjoint (scalarProj v U) (scalarProj v V) := by
  let U := boxFinTwo 0 1 0 1
  let V := boxFinTwo (1 / 2) 2 (1 / 2) 2
  have hU_cpt := isCompact_boxFinTwo 0 1 0 1
  have hU_conv := convex_boxFinTwo 0 1 0 1
  have hV_cpt := isCompact_boxFinTwo (1 / 2) 2 (1 / 2) 2
  have hV_conv := convex_boxFinTwo (1 / 2) 2 (1 / 2) 2
  have hUV : (U ∩ V).Nonempty := by
    refine ⟨mkFinTwo 1 1, ?_, ?_⟩
    · simp [U, mkFinTwo, mem_boxFinTwo_iff]
    · simp [V, mkFinTwo, mem_boxFinTwo_iff]; norm_num
  obtain ⟨haabb, hnot_sep⟩ :=
    (inter_nonempty_iff_aabb_and_not_separated hU_cpt hU_conv hV_cpt hV_conv).mp hUV
  exact ⟨U, V, boxFinTwo_nonempty (by norm_num) (by norm_num), hU_cpt, hU_conv,
    boxFinTwo_nonempty (by norm_num) (by norm_num), hV_cpt, hV_conv, hUV, haabb, hnot_sep⟩

end Witnesses

end Convex
