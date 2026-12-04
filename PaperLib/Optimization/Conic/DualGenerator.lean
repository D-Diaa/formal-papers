module

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.SetOptimization.Gerstewitz

import Mathlib.Analysis.Convex.Exposed

/-!
# Compact Dual Cone Generators and Supplementary Gerstewitz Scalarization Properties

This module develops normalized compact affine bases generating the inner dual of a proper cone and
supplementary properties of the Tammer–Weidner (Gerstewitz) scalarizing functional
`ProperCone.gerstewitz` (from `PaperLib.Optimization.SetOptimization.Gerstewitz`):

1. **Normalized dual cone generators (`ProperCone.dualGenerator`)**: convexity, closedness,
   compactness in finite-dimensional real inner product spaces (`isCompact_dualGenerator`),
   nonemptiness when `[Nontrivial E]` and `K.IsSalient`, and exact conic generation
   `PointedCone.hull ℝ (K.dualGenerator e) = (ProperCone.innerDual (K : Set E)).toPointedCone`.
2. **Supplementary Gerstewitz scalarization properties**: attainment (`gerstewitz_smul_sub_mem`),
   evaluations along `±e` (`gerstewitz_self`, `gerstewitz_neg_self`), exact representability of
   `-K` and `-interior K` (`gerstewitz_nonpos_iff`, `gerstewitz_neg_iff`), explicit Lipschitz
   constant `r⁻¹` from an interior ball (`lipschitzWith_gerstewitz_of_ball_subset`), and the
   finite-dimensional dual support-function identity over `K.dualGenerator e`
   (`gerstewitz_eq_sSup_dualGenerator`).
3. **Second-order cone witness**: exact formula on the non-polyhedral second-order cone
   `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`
   (`ProperCone.gerstewitz_secondOrderCone_fin_two`).

## Main declarations

- `ProperCone.dualGenerator`, `ProperCone.dualGenerator_def`, `ProperCone.mem_dualGenerator_iff`,
  `ProperCone.dualGenerator_subset_innerDual`, `ProperCone.convex_dualGenerator`,
  `ProperCone.isClosed_dualGenerator`, `ProperCone.convexHull_dualGenerator`,
  `ProperCone.isCompact_dualGenerator`, `ProperCone.dualGenerator_nonempty`,
  `ProperCone.pointedCone_hull_dualGenerator`.
- `ProperCone.gerstewitz_smul_sub_mem`, `ProperCone.gerstewitz_self`,
  `ProperCone.gerstewitz_neg_self`, `ProperCone.lipschitzWith_gerstewitz_of_ball_subset`,
  `ProperCone.gerstewitz_nonpos_iff`, `ProperCone.gerstewitz_neg_iff`,
  `ProperCone.gerstewitz_eq_sSup_dualGenerator`, `ProperCone.gerstewitz_secondOrderCone_fin_two`.
-/

@[expose] public section

open Filter Set
open scoped NNReal Pointwise Topology

namespace ProperCone

/-! ### Normalized compact dual cone generators -/

section DualGenerator

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Normalized dual cone generator `{w ∈ innerDual K | inner ℝ w e = 1}` associated with a
proper cone `K` and an element `e : E`. -/
noncomputable def dualGenerator (K : ProperCone ℝ E) (e : E) : Set E :=
  {w : E | w ∈ ProperCone.innerDual (K : Set E) ∧ inner ℝ w e = 1}

/-- Definitional equality for `ProperCone.dualGenerator`. -/
lemma dualGenerator_def (K : ProperCone ℝ E) (e : E) :
    K.dualGenerator e = {w : E | w ∈ ProperCone.innerDual (K : Set E) ∧ inner ℝ w e = 1} := rfl

/-- Membership characterization for `ProperCone.dualGenerator`. -/
@[simp, grind =] lemma mem_dualGenerator_iff {K : ProperCone ℝ E} {e w : E} :
    w ∈ K.dualGenerator e ↔ w ∈ ProperCone.innerDual (K : Set E) ∧ inner ℝ w e = 1 := .rfl

/-- Every element of `K.dualGenerator e` lies in `ProperCone.innerDual (K : Set E)`. -/
theorem dualGenerator_subset_innerDual (K : ProperCone ℝ E) (e : E) :
    K.dualGenerator e ⊆ (ProperCone.innerDual (K : Set E) : Set E) := fun _ hw ↦ hw.1

/-- `K.dualGenerator e` is convex. -/
theorem convex_dualGenerator (K : ProperCone ℝ E) (e : E) : Convex ℝ (K.dualGenerator e) := by
  rw [show K.dualGenerator e = (ProperCone.innerDual (K : Set E) : Set E) ∩
      {w : E | inner ℝ w e = 1} from rfl]
  exact (ProperCone.innerDual (K : Set E)).convex.inter fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    change inner ℝ (a • w₁ + b • w₂) e = 1
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, hw₁, hw₂, mul_one, mul_one, hab]

/-- `K.dualGenerator e` is closed. -/
theorem isClosed_dualGenerator (K : ProperCone ℝ E) (e : E) : IsClosed (K.dualGenerator e) :=
  (ProperCone.innerDual (K : Set E)).isClosed.inter
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const)

/-- Because `K.dualGenerator e` is convex, its convex hull equals itself. -/
@[simp] theorem convexHull_dualGenerator (K : ProperCone ℝ E) (e : E) :
    convexHull ℝ (K.dualGenerator e) = K.dualGenerator e :=
  (K.convex_dualGenerator e).convexHull_eq

end Inner

section FiniteDim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- When `e ∈ interior (K : Set E)` in a finite-dimensional real inner product space,
`K.dualGenerator e` is compact. -/
theorem isCompact_dualGenerator {K : ProperCone ℝ E} {e : E} (he : e ∈ interior (K : Set E)) :
    IsCompact (K.dualGenerator e) := by
  obtain ⟨δ, hδ, hbound⟩ :=
    exists_pos_mul_norm_le_inner_of_forall_innerDual_pos (K := K) (x := e) fun y hy hy0 ↦
      inner_pos_of_mem_interior_of_mem_innerDual he hy hy0
  refine Metric.isCompact_of_isClosed_isBounded (K.isClosed_dualGenerator e) ?_
  refine (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨δ⁻¹, fun w hw ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle : δ * ‖w‖ ≤ inner ℝ e w := hbound w hw.1
  rw [real_inner_comm, hw.2] at hle
  exact (le_inv_mul_iff₀' hδ).mpr (by linarith) |>.trans_eq (mul_one _)

/-- In a nontrivial finite-dimensional real inner product space, if `K` is salient and
`e ∈ interior (K : Set E)`, then `K.dualGenerator e` is nonempty. -/
theorem dualGenerator_nonempty [Nontrivial E] {K : ProperCone ℝ E} {e : E}
    (hK : K.IsSalient) (he : e ∈ interior (K : Set E)) : (K.dualGenerator e).Nonempty := by
  have hne_top : K ≠ ⊤ := ne_top_of_isSalient hK
  have hne_bot : ProperCone.innerDual (K : Set E) ≠ ⊥ := by
    intro hbot
    apply hne_top
    ext x
    simp only [ClosedSubmodule.mem_top, iff_true]
    rw [← K.innerDual_innerDual, hbot]
    intro y hy
    have hy0 : y = 0 := hy
    simp [hy0]
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ ProperCone.innerDual (K : Set E), w ≠ 0 := by
    by_contra h
    push Not at h
    exact hne_bot (le_antisymm (fun w hw ↦ by simp [h w hw]) bot_le)
  have hpos : 0 < inner ℝ e w := inner_pos_of_mem_interior_of_mem_innerDual he hw hw0
  refine ⟨(inner ℝ w e)⁻¹ • w, (ProperCone.innerDual (K : Set E)).smul_mem hw ?_, ?_⟩
  · rw [real_inner_comm]; exact inv_nonneg.mpr hpos.le
  · rw [inner_smul_left, RCLike.conj_to_real, inv_mul_cancel₀]
    rw [real_inner_comm]; exact hpos.ne'

/-- When `e ∈ interior (K : Set E)` in a finite-dimensional real inner product space,
`K.dualGenerator e` generates `(ProperCone.innerDual (K : Set E)).toPointedCone` as a pointed
cone. -/
theorem pointedCone_hull_dualGenerator {K : ProperCone ℝ E} {e : E}
    (he : e ∈ interior (K : Set E)) :
    PointedCone.hull ℝ (K.dualGenerator e) = (ProperCone.innerDual (K : Set E)).toPointedCone := by
  refine le_antisymm ?_ fun w hw ↦ ?_
  · rw [PointedCone.hull, Submodule.span_le]
    exact K.dualGenerator_subset_innerDual e
  · rcases eq_or_ne w 0 with rfl | hw0
    · exact zero_mem _
    · have hpos : 0 < inner ℝ e w := inner_pos_of_mem_interior_of_mem_innerDual he hw hw0
      have hpos' : 0 < inner ℝ w e := by rwa [real_inner_comm]
      have hmem : (inner ℝ w e)⁻¹ • w ∈ K.dualGenerator e := by
        refine ⟨(ProperCone.innerDual (K : Set E)).smul_mem hw (inv_nonneg.mpr hpos'.le), ?_⟩
        rw [inner_smul_left, RCLike.conj_to_real, inv_mul_cancel₀ hpos'.ne']
      have hsmul : inner ℝ w e • ((inner ℝ w e)⁻¹ • w) ∈
          PointedCone.hull ℝ (K.dualGenerator e) :=
        PointedCone.smul_mem (PointedCone.hull ℝ (K.dualGenerator e)) hpos'.le
          (PointedCone.subset_hull hmem)
      rwa [smul_smul, mul_inv_cancel₀ hpos'.ne', one_smul] at hsmul

end FiniteDim

end DualGenerator

/-! ### Supplementary Gerstewitz scalarization properties -/

section GerstewitzNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Attainment: `gerstewitz K e y • e - y ∈ K`. -/
theorem gerstewitz_smul_sub_mem {K : ProperCone ℝ E} (hK : K ≠ ⊤) {e : E}
    (he : e ∈ interior (K : Set E)) (y : E) : gerstewitz K e y • e - y ∈ K :=
  (isClosed_gerstewitzSet K e y).csInf_mem (nonempty_gerstewitzSet he y)
    (bddBelow_gerstewitzSet hK he y)

/-- `gerstewitz K e e = 1`. -/
theorem gerstewitz_self {K : ProperCone ℝ E} (hK : K ≠ ⊤) {e : E}
    (he : e ∈ interior (K : Set E)) : gerstewitz K e e = 1 := by
  have h := gerstewitz_add_smul hK he 0 1
  rwa [zero_add, one_smul, gerstewitz_zero hK he, zero_add] at h

/-- `gerstewitz K e (-e) = -1`. -/
theorem gerstewitz_neg_self {K : ProperCone ℝ E} (hK : K ≠ ⊤) {e : E}
    (he : e ∈ interior (K : Set E)) : gerstewitz K e (-e) = -1 := by
  have h := gerstewitz_add_smul hK he 0 (-1)
  rwa [zero_add, neg_one_smul, gerstewitz_zero hK he, zero_add] at h

/-- Explicit Lipschitz bound for `ProperCone.gerstewitz` whenever
`Metric.ball e r ⊆ K` (`0 < r`). -/
theorem lipschitzWith_gerstewitz_of_ball_subset {K : ProperCone ℝ E} (hK : K ≠ ⊤) {e : E}
    (he : e ∈ interior (K : Set E)) {r : ℝ} (hr : 0 < r) (hball : Metric.ball e r ⊆ K) :
    LipschitzWith (⟨r⁻¹, inv_nonneg.mpr hr.le⟩ : ℝ≥0) (gerstewitz K e) := by
  have hclosed_ball : Metric.closedBall e r ⊆ K := by
    intro w hw
    have hcl : Metric.closedBall e r ⊆ closure (Metric.ball e r) := by
      simpa only [closure_ball e hr.ne'] using Subset.rfl
    exact K.isClosed.closure_subset (closure_mono hball (hcl hw))
  have hnorm_bound : ∀ v : E, gerstewitz K e v ≤ r⁻¹ * ‖v‖ := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv0
    · simp [gerstewitz_zero hK he]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have ht_pos : 0 < r⁻¹ * ‖v‖ := mul_pos (inv_pos.mpr hr) hv_pos
      have hmem : e - (r⁻¹ * ‖v‖)⁻¹ • v ∈ K := hclosed_ball (by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
        have hcalc : (r⁻¹ * ‖v‖)⁻¹ * ‖v‖ = r := by field_simp [hr.ne', hv_pos.ne']
        exact hcalc.le)
      rw [gerstewitz_le_iff hK he,
        show (r⁻¹ * ‖v‖) • e - v = (r⁻¹ * ‖v‖) • (e - (r⁻¹ * ‖v‖)⁻¹ • v) by
          rw [smul_sub, smul_inv_smul₀ ht_pos.ne']]
      exact K.smul_mem hmem ht_pos.le
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  change dist (gerstewitz K e y) (gerstewitz K e z) ≤ r⁻¹ * dist y z
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  have h1 : gerstewitz K e y ≤ gerstewitz K e z + gerstewitz K e (y - z) := by
    simpa only [add_sub_cancel] using gerstewitz_add_le hK he z (y - z)
  have h2 : gerstewitz K e z ≤ gerstewitz K e y + gerstewitz K e (z - y) := by
    simpa only [add_sub_cancel] using gerstewitz_add_le hK he y (z - y)
  have h3 := hnorm_bound (y - z)
  have h4 := hnorm_bound (z - y)
  rw [norm_sub_rev] at h4
  exact ⟨by linarith, by linarith⟩

/-- Cone representability of `-K`: `gerstewitz K e y ≤ 0 ↔ -y ∈ K`. -/
theorem gerstewitz_nonpos_iff {K : ProperCone ℝ E} (hK : K ≠ ⊤)
    {e : E} (he : e ∈ interior (K : Set E)) {y : E} : gerstewitz K e y ≤ 0 ↔ -y ∈ K := by
  simpa only [zero_smul, zero_sub] using gerstewitz_le_iff hK he (x := y) (r := 0)

/-- Cone representability of `-interior K`: `gerstewitz K e y < 0 ↔ -y ∈ interior (K : Set E)`. -/
theorem gerstewitz_neg_iff {K : ProperCone ℝ E} (hK : K ≠ ⊤)
    {e : E} (he : e ∈ interior (K : Set E)) {y : E} :
    gerstewitz K e y < 0 ↔ -y ∈ interior (K : Set E) := by
  simpa only [zero_smul, zero_sub] using gerstewitz_lt_iff hK he (x := y) (r := 0)

end GerstewitzNormed

/-! ### Finite-dimensional dual support representation and second-order cone witness -/

section FiniteDimSupport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a nontrivial finite-dimensional real inner product space, the Gerstewitz functional
coincides with the support function of the compact dual cone generator `K.dualGenerator e`. -/
theorem gerstewitz_eq_sSup_dualGenerator [Nontrivial E] {K : ProperCone ℝ E} (hK : K.IsSalient)
    {e : E} (he : e ∈ interior (K : Set E)) (y : E) :
    gerstewitz K e y = sSup ((fun w : E ↦ inner ℝ w y) '' K.dualGenerator e) := by
  have hne_top : K ≠ ⊤ := ne_top_of_isSalient hK
  have hcomp : IsCompact (K.dualGenerator e) := isCompact_dualGenerator he
  have hne : (K.dualGenerator e).Nonempty := dualGenerator_nonempty hK he
  have himg_comp : IsCompact ((fun w : E ↦ inner ℝ w y) '' K.dualGenerator e) :=
    hcomp.image (continuous_id.inner continuous_const)
  have himg_ne : ((fun w : E ↦ inner ℝ w y) '' K.dualGenerator e).Nonempty := hne.image _
  set M : ℝ := sSup ((fun w : E ↦ inner ℝ w y) '' K.dualGenerator e)
  apply le_antisymm
  · rw [gerstewitz_le_iff hne_top he]
    rw [← K.innerDual_innerDual, mem_innerDual]
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · have hpos : 0 < inner ℝ e w := inner_pos_of_mem_interior_of_mem_innerDual he hw hw0
      have hpos' : 0 < inner ℝ w e := by rwa [real_inner_comm]
      let wc : E := (inner ℝ w e)⁻¹ • w
      have hwc : wc ∈ K.dualGenerator e :=
        ⟨(ProperCone.innerDual (K : Set E)).smul_mem hw (inv_nonneg.mpr hpos'.le), by
          dsimp [wc]; rw [inner_smul_left, RCLike.conj_to_real, inv_mul_cancel₀ hpos'.ne']⟩
      have hle : inner ℝ wc y ≤ M := le_csSup himg_comp.bddAbove ⟨wc, hwc, rfl⟩
      have hwc_in : 0 ≤ inner ℝ wc (M • e - y) := by
        rw [inner_sub_right, inner_smul_right, hwc.2, mul_one, sub_nonneg]
        exact hle
      have hw_eq : w = inner ℝ w e • wc := by
        dsimp [wc]; rw [smul_smul, mul_inv_cancel₀ hpos'.ne', one_smul]
      rw [hw_eq, inner_smul_left, RCLike.conj_to_real]
      exact mul_nonneg hpos'.le hwc_in
  · refine csSup_le himg_ne ?_
    rintro _ ⟨w, hw, rfl⟩
    have hpair : 0 ≤ inner ℝ (gerstewitz K e y • e - y) w :=
      (mem_innerDual.mp hw.1) (gerstewitz_smul_sub_mem hne_top he y)
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hpair
    have hwe : inner ℝ e w = 1 := by rw [real_inner_comm]; exact hw.2
    rw [hwe, mul_one, sub_nonneg, real_inner_comm] at hpair
    exact hpair

end FiniteDimSupport

section Witnesses

/-- Non-vacuity witness on the non-polyhedral second-order cone `secondOrderCone (ℝ²)` with
`e = (1, 0)`: `gerstewitz` evaluates to `y.fst + ‖y.snd‖`. -/
theorem gerstewitz_secondOrderCone_fin_two (y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    gerstewitz (secondOrderCone (EuclideanSpace ℝ (Fin 2))) (WithLp.toLp 2 (1, 0)) y =
      y.fst + ‖y.snd‖ := by
  have he : WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) ∈
      interior (secondOrderCone (EuclideanSpace ℝ (Fin 2)) : Set _) :=
    mem_interior_secondOrderCone_iff.mpr (by simp)
  have hne_top : (secondOrderCone (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ :=
    ne_top_of_isSalient isSalient_secondOrderCone
  apply le_antisymm
  · rw [gerstewitz_le_iff hne_top he, mem_secondOrderCone_iff]
    simp [norm_neg]
  · have hm := mem_secondOrderCone_iff.mp (gerstewitz_smul_sub_mem hne_top he y)
    simp only [WithLp.sub_snd, WithLp.smul_snd, WithLp.toLp_snd, smul_zero, zero_sub, norm_neg,
      WithLp.sub_fst, WithLp.smul_fst, WithLp.toLp_fst, smul_eq_mul, mul_one] at hm
    linarith

end Witnesses

end ProperCone
