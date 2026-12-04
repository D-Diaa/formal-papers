module

public import PaperLib.Optimization.SetOptimization.Gerstewitz

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Dual Cone Bases and Drummond–Svaiter Representation of Gerstewitz Scalarization

This module develops normalized dual cone bases `ProperCone.dualBase K e` in real inner
product spaces and establishes their equivalence with the Gerstewitz (Tammer) nonlinear
scalarizing functional `ProperCone.gerstewitz K e`:

1. **Normalized dual cone base**: `ProperCone.dualBase K e := {w ∈ K* | ⟪w, e⟫_ℝ = 1}`, with
   `dualBase_def`, `@[simp, grind =] mem_dualBase_iff`, closedness, convexity, exclusion of `0`,
   normed boundedness whenever `e ∈ interior (K : Set E)`, and explicit radius-inverse norm
   bounds when `Metric.closedBall e r ⊆ K`.
2. **Compactness and cone generation**: in complete inner product spaces with `K ≠ ⊤` and
   `e ∈ interior (K : Set E)`, `K.dualBase e` is nonempty and generates `K*` by nonnegative
   scaling (`mem_innerDual_iff_exists_smul_dualBase`). In finite-dimensional spaces,
   `K.dualBase e` is compact (`isCompact_dualBase`).
3. **Drummond–Svaiter dual representation and sharp Lipschitz constant**: when `K ≠ ⊤` and
   `e ∈ interior (K : Set E)` in a complete real inner product space,
   `ProperCone.gerstewitz K e y = sSup ((fun w ↦ inner ℝ w y) '' K.dualBase e)`
   (`gerstewitz_eq_sSup_dualBase`), giving exact sublevel and strict-sublevel characterizations
   for `-K` and `-interior K`, attainability in finite dimensions, and sharp Lipschitz bounds
   governed by `sSup (norm '' K.dualBase e)` (`1`-Lipschitz when `Metric.closedBall e 1 ⊆ K`).
4. **Concrete witnesses**: evaluation and `1`-Lipschitz witness on `ProperCone.nonnegOrthant`
   along `!₂[(1 : ℝ), 1]`, plus a steep planar cone witness showing `1`-Lipschitz continuity fails
   when `Metric.closedBall e 1 ⊆ K` does not hold.

## Main declarations

- `ProperCone.dualBase`, `ProperCone.dualBase_def`, `ProperCone.mem_dualBase_iff`,
  `ProperCone.zero_notMem_dualBase`, `ProperCone.isClosed_dualBase`, `ProperCone.convex_dualBase`.
- `ProperCone.norm_le_of_closedBall_subset_of_mem_dualBase`, `ProperCone.isBounded_dualBase`,
  `ProperCone.dualBase_bddAbove_inner`, `ProperCone.dualBase_bddAbove_norm`.
- `ProperCone.innerDual_ne_bot_of_ne_top`, `ProperCone.nonempty_dualBase`,
  `ProperCone.mem_innerDual_iff_exists_smul_dualBase`, `ProperCone.gerstewitz_eq_sSup_dualBase`,
  `ProperCone.gerstewitz_apply_self`, `ProperCone.inner_le_gerstewitz_of_mem_dualBase`,
  `ProperCone.gerstewitz_pos_iff_exists_mem_dualBase`,
  `ProperCone.mem_neg_cone_iff_gerstewitz_nonpos`,
  `ProperCone.mem_neg_interior_iff_gerstewitz_neg`.
- `ProperCone.lipschitzWith_gerstewitz_of_norm_le_dualBase`,
  `ProperCone.abs_gerstewitz_sub_le_mul_sSup_norm`,
  `ProperCone.lipschitzWith_one_gerstewitz_of_closedBall_subset`.
- `ProperCone.isCompact_dualBase`, `ProperCone.exists_mem_dualBase_gerstewitz_eq`.
- `ProperCone.lipschitzWith_one_gerstewitz_nonnegOrthant_finTwo`,
  `ProperCone.planarSteepCone`, `ProperCone.not_lipschitzWith_one_gerstewitz_planarSteepCone`.
-/

public section

open scoped NNReal

namespace ProperCone

/-! ### Conic normalization and sublevel identities for `Gerstewitz` -/

section GerstewitzConic
open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluating `ProperCone.gerstewitz K e` at the reference direction `e` yields `1`. -/
@[simp] theorem gerstewitz_apply_self {K : ProperCone ℝ E} {e : E} (hK : K ≠ ⊤)
    (he : e ∈ interior (K : Set E)) : K.gerstewitz e e = 1 := by
  have h := gerstewitz_add_smul hK he 0 1
  simpa [gerstewitz_zero hK he] using h

/-- Dual-cone membership characterization of `-K` via `ProperCone.gerstewitz`. -/
theorem mem_neg_cone_iff_gerstewitz_nonpos {K : ProperCone ℝ E} {e : E} (hK : K ≠ ⊤)
    (he : e ∈ interior (K : Set E)) {y : E} :
    y ∈ -(K : Set E) ↔ K.gerstewitz e y ≤ 0 := by
  rw [gerstewitz_le_iff hK he, zero_smul, zero_sub, Set.mem_neg, SetLike.mem_coe]

/-- Dual-cone membership characterization of `-interior (K : Set E)` via
`ProperCone.gerstewitz`. -/
theorem mem_neg_interior_iff_gerstewitz_neg {K : ProperCone ℝ E} {e : E} (hK : K ≠ ⊤)
    (he : e ∈ interior (K : Set E)) {y : E} :
    y ∈ -interior (K : Set E) ↔ K.gerstewitz e y < 0 := by
  rw [gerstewitz_lt_iff hK he, zero_smul, zero_sub, Set.mem_neg]

end GerstewitzConic

/-! ### Normalized dual cone base -/

section DualBaseDef
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The normalized dual cone base `{w ∈ ProperCone.innerDual (K : Set E) | inner ℝ w e = 1}`
associated with a proper cone `K` and a direction `e : E`. -/
@[expose] def dualBase (K : ProperCone ℝ E) (e : E) : Set E :=
  {w : E | w ∈ ProperCone.innerDual (K : Set E) ∧ inner ℝ w e = 1}

/-- Definitional equality for `ProperCone.dualBase`. -/
lemma dualBase_def (K : ProperCone ℝ E) (e : E) :
    K.dualBase e = {w : E | w ∈ ProperCone.innerDual (K : Set E) ∧ inner ℝ w e = 1} := rfl

/-- Membership in `K.dualBase e` holds iff `w` lies in `ProperCone.innerDual K` and pairs with
`e` to `1`. -/
@[simp, grind =] lemma mem_dualBase_iff {K : ProperCone ℝ E} {e w : E} :
    w ∈ K.dualBase e ↔ w ∈ ProperCone.innerDual (K : Set E) ∧ inner ℝ w e = 1 := .rfl

/-- The zero vector never belongs to `K.dualBase e`. -/
theorem zero_notMem_dualBase (K : ProperCone ℝ E) (e : E) : (0 : E) ∉ K.dualBase e := by
  rw [mem_dualBase_iff, inner_zero_left]
  rintro ⟨_, h⟩
  exact zero_ne_one h

/-- `K.dualBase e` is closed in `E`. -/
theorem isClosed_dualBase (K : ProperCone ℝ E) (e : E) : IsClosed (K.dualBase e) := by
  rw [dualBase_def]
  exact (ProperCone.innerDual (K : Set E)).isClosed.inter
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const)

/-- `K.dualBase e` is convex. -/
theorem convex_dualBase (K : ProperCone ℝ E) (e : E) : Convex ℝ (K.dualBase e) := by
  intro u hu v hv a b ha hb hab
  rw [mem_dualBase_iff] at hu hv ⊢
  refine ⟨(ProperCone.innerDual (K : Set E)).convex hu.1 hv.1 ha hb hab, ?_⟩
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp_rw [RCLike.conj_to_real]
  rw [hu.2, hv.2, mul_one, mul_one, hab]

/-! ### Boundedness and quantitative norm bounds -/

/-- If `K` contains the closed ball of radius `r > 0` around `e`, then every `w ∈ K.dualBase e`
satisfies `‖w‖ ≤ r⁻¹`. -/
theorem norm_le_of_closedBall_subset_of_mem_dualBase {K : ProperCone ℝ E} {e : E} {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall e r ⊆ (K : Set E)) {w : E} (hw : w ∈ K.dualBase e) :
    ‖w‖ ≤ r⁻¹ := by
  rw [mem_dualBase_iff] at hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let z : E := e - (r / ‖w‖) • w
  have hzball : z ∈ Metric.closedBall e r := by
    rw [Metric.mem_closedBall, dist_eq_norm, show z - e = -((r / ‖w‖) • w) by dsimp [z]; module,
      norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hwnorm.le),
      div_mul_cancel₀ _ hwnorm.ne']
  have hzK : z ∈ K := hball hzball
  have hinner : 0 ≤ inner ℝ z w := hw.1 hzK
  rw [show inner ℝ z w = inner ℝ e w - (r / ‖w‖) * inner ℝ w w by
    dsimp [z]; rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]] at hinner
  have hew : inner ℝ e w = 1 := by rw [real_inner_comm]; exact hw.2
  rw [hew, real_inner_self_eq_norm_sq, div_mul_eq_mul_div, sq, mul_div_assoc,
    mul_div_cancel_right₀ _ hwnorm.ne'] at hinner
  have hrw : r * ‖w‖ ≤ 1 := by linarith
  exact ((le_inv_mul_iff₀ hr).mpr (by linarith)).trans_eq (mul_one _)

/-- Whenever `e ∈ interior (K : Set E)`, the normalized dual cone base `K.dualBase e` is norm
bounded. -/
theorem isBounded_dualBase {K : ProperCone ℝ E} {e : E} (he : e ∈ interior (K : Set E)) :
    Bornology.IsBounded (K.dualBase e) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  have hcb : Metric.closedBall e (δ / 2) ⊆ (K : Set E) := fun z hz ↦
    hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hδ)))
  refine isBounded_iff_forall_norm_le.mpr ⟨(δ / 2)⁻¹, fun w hw ↦ ?_⟩
  exact norm_le_of_closedBall_subset_of_mem_dualBase (half_pos hδ) hcb hw

/-- Whenever `e ∈ interior (K : Set E)`, `w ↦ inner ℝ w y` is bounded above on `K.dualBase e`. -/
theorem dualBase_bddAbove_inner {K : ProperCone ℝ E} {e : E} (he : e ∈ interior (K : Set E))
    (y : E) : BddAbove ((fun w : E ↦ inner ℝ w y) '' K.dualBase e) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isBounded_dualBase he)
  refine ⟨max M 0 * ‖y‖, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (real_inner_le_norm w y).trans
    (mul_le_mul_of_nonneg_right ((hM w hw).trans (le_max_left M 0)) (norm_nonneg y))

/-- Whenever `e ∈ interior (K : Set E)`, `norm '' K.dualBase e` is bounded above. -/
theorem dualBase_bddAbove_norm {K : ProperCone ℝ E} {e : E} (he : e ∈ interior (K : Set E)) :
    BddAbove (norm '' K.dualBase e) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isBounded_dualBase he)
  exact ⟨M, by rintro _ ⟨w, hw, rfl⟩; exact hM w hw⟩

/-! ### Dual cone generation, Drummond–Svaiter representation, and Lipschitz bounds -/

/-- In a complete real inner product space, a proper cone `K ≠ ⊤` has nontrivial inner dual cone
`ProperCone.innerDual (K : Set E) ≠ ⊥`. -/
theorem innerDual_ne_bot_of_ne_top {K : ProperCone ℝ E} (hK : K ≠ ⊤) :
    ProperCone.innerDual (K : Set E) ≠ ⊥ := by
  intro hbot
  apply hK
  have htop : ProperCone.innerDual ((⊥ : ProperCone ℝ E) : Set E) = ⊤ := by
    ext z
    simp [mem_innerDual]
  calc
    K = ProperCone.innerDual (ProperCone.innerDual (K : Set E) : Set E) :=
      K.innerDual_innerDual.symm
    _ = ProperCone.innerDual ((⊥ : ProperCone ℝ E) : Set E) := by rw [hbot]
    _ = ⊤ := htop

/-- Whenever `K ≠ ⊤` and `e ∈ interior (K : Set E)` in a complete real inner product space,
`K.dualBase e` is nonempty. -/
theorem nonempty_dualBase {K : ProperCone ℝ E} {e : E} (hK : K ≠ ⊤)
    (he : e ∈ interior (K : Set E)) : (K.dualBase e).Nonempty := by
  have hne : ProperCone.innerDual (K : Set E) ≠ ⊥ := innerDual_ne_bot_of_ne_top hK
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ : ∃ w₀ ∈ ProperCone.innerDual (K : Set E), w₀ ≠ 0 := by
    by_contra! hall
    apply hne
    ext z
    simp only [ClosedSubmodule.mem_bot]
    exact ⟨fun hz ↦ hall z hz, fun hz ↦ hz ▸ (ProperCone.innerDual (K : Set E)).zero_mem⟩
  have hpos : 0 < inner ℝ w₀ e := by
    rw [real_inner_comm]
    exact inner_pos_of_mem_interior_of_mem_innerDual he hw₀_mem hw₀_ne
  refine ⟨(inner ℝ w₀ e)⁻¹ • w₀, ?_⟩
  rw [mem_dualBase_iff]
  refine ⟨(ProperCone.innerDual (K : Set E)).smul_mem hw₀_mem (inv_nonneg.mpr hpos.le), ?_⟩
  rw [inner_smul_left, RCLike.conj_to_real, inv_mul_cancel₀ hpos.ne']

/-- Whenever `K ≠ ⊤` and `e ∈ interior (K : Set E)` in a complete real inner product space,
`K.dualBase e` generates `ProperCone.innerDual (K : Set E)` by nonnegative scaling. -/
theorem mem_innerDual_iff_exists_smul_dualBase {K : ProperCone ℝ E} {e : E} (hK : K ≠ ⊤)
    (he : e ∈ interior (K : Set E)) {z : E} :
    z ∈ ProperCone.innerDual (K : Set E) ↔
      ∃ t : ℝ, 0 ≤ t ∧ ∃ w ∈ K.dualBase e, z = t • w := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · rcases eq_or_ne z 0 with rfl | hz0
    · obtain ⟨w, hw⟩ := nonempty_dualBase hK he
      exact ⟨0, le_rfl, w, hw, (zero_smul ℝ w).symm⟩
    · have hpos : 0 < inner ℝ z e := by
        rw [real_inner_comm]
        exact inner_pos_of_mem_interior_of_mem_innerDual he hz hz0
      have hw : (inner ℝ z e)⁻¹ • z ∈ K.dualBase e := by
        rw [mem_dualBase_iff]
        refine ⟨(ProperCone.innerDual (K : Set E)).smul_mem hz (inv_nonneg.mpr hpos.le), ?_⟩
        rw [inner_smul_left, RCLike.conj_to_real, inv_mul_cancel₀ hpos.ne']
      exact ⟨inner ℝ z e, hpos.le, (inner ℝ z e)⁻¹ • z, hw,
        by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩
  · rintro ⟨t, ht, w, hw, rfl⟩
    rw [mem_dualBase_iff] at hw
    exact (ProperCone.innerDual (K : Set E)).smul_mem hw.1 ht

/-- **Drummond–Svaiter dual representation of `ProperCone.gerstewitz`**: whenever `K ≠ ⊤` and
`e ∈ interior (K : Set E)` in a complete real inner product space,
`K.gerstewitz e y = sSup ((fun w ↦ inner ℝ w y) '' K.dualBase e)`. -/
theorem gerstewitz_eq_sSup_dualBase {K : ProperCone ℝ E} {e : E} (hK : K ≠ ⊤)
    (he : e ∈ interior (K : Set E)) (y : E) :
    K.gerstewitz e y = sSup ((fun w : E ↦ inner ℝ w y) '' K.dualBase e) := by
  have hne : ((fun w : E ↦ inner ℝ w y) '' K.dualBase e).Nonempty :=
    (nonempty_dualBase hK he).image _
  have hbdd : BddAbove ((fun w : E ↦ inner ℝ w y) '' K.dualBase e) :=
    dualBase_bddAbove_inner he y
  refine le_antisymm ?_ (csSup_le hne ?_)
  · let s : ℝ := sSup ((fun w : E ↦ inner ℝ w y) '' K.dualBase e)
    have hs_mem : s • e - y ∈ K := by
      rw [← K.innerDual_innerDual, mem_innerDual]
      intro z hz
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      · have hpos : 0 < inner ℝ z e := by
          rw [real_inner_comm]
          exact inner_pos_of_mem_interior_of_mem_innerDual he hz hz0
        let w : E := (inner ℝ z e)⁻¹ • z
        have hw : w ∈ K.dualBase e := by
          rw [mem_dualBase_iff]
          refine ⟨(ProperCone.innerDual (K : Set E)).smul_mem hz (inv_nonneg.mpr hpos.le), ?_⟩
          dsimp [w]
          rw [inner_smul_left, RCLike.conj_to_real, inv_mul_cancel₀ hpos.ne']
        have hle : inner ℝ w y ≤ s := le_csSup hbdd ⟨w, hw, rfl⟩
        rw [show inner ℝ w y = (inner ℝ z e)⁻¹ * inner ℝ z y by
          dsimp [w]; rw [inner_smul_left, RCLike.conj_to_real], inv_mul_le_iff₀ hpos] at hle
        change 0 ≤ inner ℝ z (s • e - y)
        rw [inner_sub_right, inner_smul_right, sub_nonneg, mul_comm]
        exact hle
    exact (gerstewitz_le_iff hK he).mpr hs_mem
  · rintro _ ⟨w, hw, rfl⟩
    rw [mem_dualBase_iff] at hw
    have hmem : K.gerstewitz e y • e - y ∈ K := (gerstewitz_le_iff hK he).mp le_rfl
    have h0 : 0 ≤ inner ℝ (K.gerstewitz e y • e - y) w := hw.1 hmem
    have hew : inner ℝ e w = 1 := by rw [real_inner_comm]; exact hw.2
    have hyw : inner ℝ y w = inner ℝ w y := real_inner_comm w y
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hew, mul_one, hyw] at h0
    linarith

/-- Every `w ∈ K.dualBase e` satisfies `inner ℝ w y ≤ K.gerstewitz e y`. -/
theorem inner_le_gerstewitz_of_mem_dualBase {K : ProperCone ℝ E} {e : E} (hK : K ≠ ⊤)
    (he : e ∈ interior (K : Set E)) {w : E} (hw : w ∈ K.dualBase e) (y : E) :
    inner ℝ w y ≤ K.gerstewitz e y := by
  rw [gerstewitz_eq_sSup_dualBase hK he y]
  exact le_csSup (dualBase_bddAbove_inner he y) ⟨w, hw, rfl⟩

/-- `0 < K.gerstewitz e y` iff some `w ∈ K.dualBase e` satisfies `0 < inner ℝ w y`. -/
theorem gerstewitz_pos_iff_exists_mem_dualBase {K : ProperCone ℝ E} {e : E} (hK : K ≠ ⊤)
    (he : e ∈ interior (K : Set E)) {y : E} :
    0 < K.gerstewitz e y ↔ ∃ w ∈ K.dualBase e, 0 < inner ℝ w y := by
  rw [gerstewitz_eq_sSup_dualBase hK he y,
    lt_csSup_iff (dualBase_bddAbove_inner he y) ((nonempty_dualBase hK he).image _)]
  exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hpos⟩ ↦ ⟨w, hw, hpos⟩,
    fun ⟨w, hw, hpos⟩ ↦ ⟨inner ℝ w y, ⟨w, hw, rfl⟩, hpos⟩⟩

/-- Any uniform norm bound `M` on `K.dualBase e` yields `LipschitzWith M (K.gerstewitz e)`. -/
theorem lipschitzWith_gerstewitz_of_norm_le_dualBase {K : ProperCone ℝ E} {e : E} (hK : K ≠ ⊤)
    (he : e ∈ interior (K : Set E)) {M : ℝ≥0} (hM : ∀ w ∈ K.dualBase e, ‖w‖ ≤ M) :
    LipschitzWith M (K.gerstewitz e) := by
  refine LipschitzWith.of_le_add_mul M fun x y ↦ ?_
  have hsub : K.gerstewitz e (x - y) ≤ (M : ℝ) * ‖x - y‖ := by
    rw [gerstewitz_eq_sSup_dualBase hK he]
    refine csSup_le ((nonempty_dualBase hK he).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (real_inner_le_norm w (x - y)).trans
      (mul_le_mul_of_nonneg_right (hM w hw) (norm_nonneg (x - y)))
  calc
    K.gerstewitz e x = K.gerstewitz e (y + (x - y)) := by rw [add_sub_cancel]
    _ ≤ K.gerstewitz e y + K.gerstewitz e (x - y) := gerstewitz_add_le hK he y (x - y)
    _ ≤ K.gerstewitz e y + (M : ℝ) * dist x y := by
      rw [dist_eq_norm]
      exact add_le_add le_rfl hsub

/-- Sharp dual-base Lipschitz inequality for `ProperCone.gerstewitz`:
`|K.gerstewitz e x - K.gerstewitz e y| ≤ sSup (norm '' K.dualBase e) * ‖x - y‖`. -/
theorem abs_gerstewitz_sub_le_mul_sSup_norm {K : ProperCone ℝ E} {e : E} (hK : K ≠ ⊤)
    (he : e ∈ interior (K : Set E)) (x y : E) :
    |K.gerstewitz e x - K.gerstewitz e y| ≤ sSup (norm '' K.dualBase e) * ‖x - y‖ := by
  have hbdd : BddAbove (norm '' K.dualBase e) := dualBase_bddAbove_norm he
  have hnonneg : 0 ≤ sSup (norm '' K.dualBase e) := by
    obtain ⟨w, hw⟩ := nonempty_dualBase hK he
    exact (norm_nonneg w).trans (le_csSup hbdd ⟨w, hw, rfl⟩)
  have hLip := lipschitzWith_gerstewitz_of_norm_le_dualBase hK he
    (M := ⟨sSup (norm '' K.dualBase e), hnonneg⟩) fun w hw ↦ le_csSup hbdd ⟨w, hw, rfl⟩
  have hdist := hLip.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm] at hdist
  exact hdist

/-- If `K` contains the unit closed ball around `e`, then `K.gerstewitz e` is `1`-Lipschitz. -/
theorem lipschitzWith_one_gerstewitz_of_closedBall_subset {K : ProperCone ℝ E} {e : E}
    (hK : K ≠ ⊤) (he : e ∈ interior (K : Set E))
    (hball : Metric.closedBall e 1 ⊆ (K : Set E)) :
    LipschitzWith 1 (K.gerstewitz e) :=
  lipschitzWith_gerstewitz_of_norm_le_dualBase hK he fun _ hw ↦ by
    simpa only [NNReal.coe_one, inv_one] using
      norm_le_of_closedBall_subset_of_mem_dualBase zero_lt_one hball hw

end DualBaseDef

/-! ### Finite-dimensional compactness and attainment -/

section FiniteDimDualBase
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner product space, `K.dualBase e` is compact whenever
`e ∈ interior (K : Set E)`. -/
theorem isCompact_dualBase {K : ProperCone ℝ E} {e : E} (he : e ∈ interior (K : Set E)) :
    IsCompact (K.dualBase e) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_dualBase K e) (isBounded_dualBase he)

/-- In a finite-dimensional real inner product space, `K.gerstewitz e y` is attained by some
`w ∈ K.dualBase e` whenever `K ≠ ⊤` and `e ∈ interior (K : Set E)`. -/
theorem exists_mem_dualBase_gerstewitz_eq {K : ProperCone ℝ E} {e : E} (hK : K ≠ ⊤)
    (he : e ∈ interior (K : Set E)) (y : E) :
    ∃ w ∈ K.dualBase e, K.gerstewitz e y = inner ℝ w y := by
  have hcont : ContinuousOn (fun w : E ↦ inner ℝ w y) (K.dualBase e) :=
    Continuous.continuousOn (continuous_id.inner continuous_const)
  obtain ⟨w, hw, hmax⟩ :=
    (isCompact_dualBase he).exists_isMaxOn (nonempty_dualBase hK he) hcont
  refine ⟨w, hw, ?_⟩
  rw [gerstewitz_eq_sSup_dualBase hK he y]
  refine le_antisymm (csSup_le ((nonempty_dualBase hK he).image _) ?_)
    (le_csSup (dualBase_bddAbove_inner he y) ⟨w, hw, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩
  exact hmax hu

end FiniteDimDualBase

/-! ### Concrete witnesses -/

section Witnesses

/-- On `ProperCone.nonnegOrthant (Fin 2)` along `e = !₂[(1 : ℝ), 1]`, `gerstewitz` is
`1`-Lipschitz because every dual-base vector `w` lies in the unit simplex and has `‖w‖ ≤ 1`. -/
theorem lipschitzWith_one_gerstewitz_nonnegOrthant_finTwo :
    LipschitzWith 1 ((nonnegOrthant (Fin 2)).gerstewitz !₂[(1 : ℝ), 1]) := by
  refine lipschitzWith_gerstewitz_of_norm_le_dualBase
    nonnegOrthant_finTwo_ne_top_and_mem_interior.1
    nonnegOrthant_finTwo_ne_top_and_mem_interior.2 fun w hw ↦ ?_
  rw [mem_dualBase_iff] at hw
  have hmem : w ∈ nonnegOrthant (Fin 2) := by
    have hdual := hw.1
    rwa [isSelfDual_nonnegOrthant (Fin 2)] at hdual
  have hw0 : 0 ≤ w.ofLp 0 := hmem 0
  have hw1 : 0 ≤ w.ofLp 1 := hmem 1
  have hsum : w.ofLp 0 + w.ofLp 1 = 1 := by
    have hinner := hw.2
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hinner
    simpa [RCLike.inner_apply, conj_trivial] using hinner
  have hsq : ‖w‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  change ‖w‖ ≤ (1 : ℝ)
  nlinarith [norm_nonneg w]

/-- The steep planar cone `{x : EuclideanSpace ℝ (Fin 2) | 2 * |x.ofLp 0| ≤ x.ofLp 1}` in `ℝ²`,
which is regular and has interior point `e = !₂[(0 : ℝ), 1]`. -/
@[expose] def planarSteepCone : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | 2 * x.ofLp 0 ≤ x.ofLp 1 ∧ -2 * x.ofLp 0 ≤ x.ofLp 1}
  add_mem' {a b} ha hb := ⟨by simp only [WithLp.ofLp_add, Pi.add_apply]; linarith [ha.1, hb.1],
    by simp only [WithLp.ofLp_add, Pi.add_apply]; linarith [ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c {a} ha := ⟨by
    change 2 * ((c : ℝ) * a.ofLp 0) ≤ (c : ℝ) * a.ofLp 1
    nlinarith [c.2, ha.1],
    by
    change -2 * ((c : ℝ) * a.ofLp 0) ≤ (c : ℝ) * a.ofLp 1
    nlinarith [c.2, ha.2]⟩
  isClosed' :=
    (isClosed_le (continuous_const.mul (PiLp.continuous_apply 2 _ 0))
      (PiLp.continuous_apply 2 _ 1)).inter
      (isClosed_le (continuous_const.mul (PiLp.continuous_apply 2 _ 0))
        (PiLp.continuous_apply 2 _ 1))

private lemma mem_planarSteepCone_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarSteepCone ↔ 2 * x.ofLp 0 ≤ x.ofLp 1 ∧ -2 * x.ofLp 0 ≤ x.ofLp 1 := .rfl

private lemma planarSteepCone_regular_and_interior :
    planarSteepCone.IsRegular ∧
      (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈
        interior (planarSteepCone : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hsal : planarSteepCone.IsSalient := by
    intro x hx hnx
    rw [mem_planarSteepCone_iff] at hx hnx
    simp only [WithLp.ofLp_neg, Pi.neg_apply] at hnx
    have hx1 : x.ofLp 1 = 0 := by linarith [hx.1, hx.2, hnx.1, hnx.2]
    have hx0 : x.ofLp 0 = 0 := by linarith [hx.1, hx.2, hx1]
    ext i
    fin_cases i <;> simp [hx0, hx1]
  have hint : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈
      interior (planarSteepCone : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨(1 / 4 : ℝ), by norm_num, fun x hx ↦ ?_⟩)
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hsq : (x.ofLp 0 - 0) ^ 2 + (x.ofLp 1 - 1) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      have hsq1 : ‖x - !₂[(0 : ℝ), 1]‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
        nlinarith [norm_nonneg (x - !₂[(0 : ℝ), 1])]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq1
      simpa [Real.norm_eq_abs, sq_abs] using hsq1
    have h0sq : (x.ofLp 0) ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x.ofLp 1 - 1)]
    have h1sq : (x.ofLp 1 - 1) ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x.ofLp 0)]
    have h0 : |x.ofLp 0| < 1 / 4 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    have h1 : |x.ofLp 1 - 1| < 1 / 4 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    rw [abs_lt] at h0 h1
    change x ∈ (planarSteepCone : Set (EuclideanSpace ℝ (Fin 2)))
    rw [SetLike.mem_coe, mem_planarSteepCone_iff]
    exact ⟨by linarith, by linarith⟩
  exact ⟨⟨hsal, ⟨!₂[(0 : ℝ), 1], hint⟩⟩, hint⟩

/-- Sharpness witness for the unit-ball Lipschitz hypothesis: `planarSteepCone` is regular with
interior point `e = !₂[(0 : ℝ), 1]`, yet `planarSteepCone.gerstewitz e` is not `1`-Lipschitz
because `Metric.closedBall e 1 ⊆ planarSteepCone` fails. -/
theorem not_lipschitzWith_one_gerstewitz_planarSteepCone :
    planarSteepCone.IsRegular ∧
      (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈
        interior (planarSteepCone : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ LipschitzWith 1 (planarSteepCone.gerstewitz !₂[(0 : ℝ), 1]) := by
  have hreg := planarSteepCone_regular_and_interior
  refine ⟨hreg.1, hreg.2, fun hLip ↦ ?_⟩
  have hne : planarSteepCone ≠ ⊤ := ne_top_of_isSalient hreg.1.isSalient
  have hw : (!₂[(2 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈
      planarSteepCone.dualBase !₂[(0 : ℝ), 1] := by
    rw [mem_dualBase_iff]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_planarSteepCone_iff] at hx
      change 0 ≤ inner ℝ x !₂[(2 : ℝ), 1]
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith [hx.2]
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp
  have hge : (2 : ℝ) ≤ planarSteepCone.gerstewitz !₂[(0 : ℝ), 1] !₂[(1 : ℝ), 0] := by
    have hle := inner_le_gerstewitz_of_mem_dualBase hne hreg.2 hw !₂[(1 : ℝ), 0]
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hle
    simpa using hle
  have hdist := hLip.dist_le_mul !₂[(1 : ℝ), 0] 0
  have h0 : planarSteepCone.gerstewitz !₂[(0 : ℝ), 1] 0 = 0 := gerstewitz_zero hne hreg.2
  have hnorm : dist (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
    rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  rw [h0, hnorm, Real.dist_eq, sub_zero, NNReal.coe_one, one_mul,
    abs_of_nonneg (by linarith)] at hdist
  linarith

end Witnesses

end ProperCone
