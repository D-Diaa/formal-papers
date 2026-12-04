module

public import PaperLib.Analysis.Sobolev.PeriodicLipschitz
public import PaperLib.Topology.Homotopy.ClosedCategory

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Periodic Piecewise-Linear Interpolation and Lusternik–Schnirelmann Category Transfer

This module constructs uniform-grid piecewise-linear interpolation operators
`TauCeti.PeriodicContinuous.piecewiseLinearL : PeriodicContinuous T E →L[ℝ] PeriodicLipschitz T E`
on `[0, T]` with nodes `t_k = k * T / M` (`0 ≤ k ≤ M`), proves uniform approximation on compact
subsets of `C_T([0, T]; E)` (hence density of `W^{1,\infty}_T` in `C_T`), and establishes
open-subset linear-homotopy and Lusternik–Schnirelmann category transfer from `C_T([0, T]; E)` to
`W^{1,\infty}_T([0, T]; E)` for both open (`TauCeti.lsCategoryCount`) and closed
(`TauCeti.closedLsCategoryCount`) Lusternik–Schnirelmann counts.

Using the piecewise-linear Lagrange hat partition of unity
`φ_k(t) = max 0 (1 - |(M / T) * t - k|)`, the interpolant
`I_M(u)(t) = ∑ k, φ_k(t) • u(t_k)` is manifestly linear, continuous, endpoint-preserving
(`I_M(u)(0) = u(0) = u(T) = I_M(u)(T)`), contractive in the uniform norm
(`‖toPeriodicContinuousL (I_M u)‖ ≤ ‖u‖`), and Lipschitz with sharp bound
`(I_M u).lipConst ≤ (2 * M / T) * ‖u‖`.

## Main declarations

* `TauCeti.PeriodicContinuous.gridNode`, `TauCeti.PeriodicContinuous.hatWeight`: uniform grid
  nodes `t_k = k * T / M` in `[0, T]` and piecewise-linear hat partition of unity
  (`sum_hatWeight_eq_one`, `hatWeight_gridNode`).
* `TauCeti.PeriodicContinuous.piecewiseLinearL`: bounded linear interpolation operator
  `PeriodicContinuous T E →L[ℝ] PeriodicLipschitz T E` with nodal exactness
  (`piecewiseLinearL_gridNode`), constant preservation (`piecewiseLinearL_constL`), cell affine
  representation (`piecewiseLinearL_on_cell`), uniform contraction
  (`norm_toPeriodicContinuousL_piecewiseLinearL_le`), sharp Lipschitz bound
  (`lipConst_piecewiseLinearL_le`, `lipConst_piecewiseLinearL_toPeriodicContinuousL_le`), and
  operator-norm bound (`opNorm_piecewiseLinearL_le`).
* Approximation and density:
  `PeriodicContinuous.norm_toPeriodicContinuousL_piecewiseLinearL_sub_le`,
  `PeriodicContinuous.tendsto_toPeriodicContinuousL_piecewiseLinearL`,
  `PeriodicLipschitz.denseRange_toPeriodicContinuousL`,
  `PeriodicContinuous.exists_forall_mem_isCompact_norm_piecewiseLinearL_sub_lt`,
  `PeriodicContinuous.exists_piecewiseLinearL_norm_sub_lt_of_isCompact`.
* Homotopy and Lusternik–Schnirelmann category transfer:
  `TauCeti.closedLsCategoryCount_le_of_homotopic_comp`,
  `PeriodicContinuous.exists_piecewiseLinearL_homotopy_mem_open`,
  `PeriodicContinuous.closedLsCategoryCount_le_piecewiseLinearL_image`,
  `PeriodicContinuous.lsCategoryCount_le_piecewiseLinearL_image`,
  `PeriodicContinuous.exists_compact_piecewiseLinearL_lsCategoryCount_le`.
* Non-vacuity and sharpness witnesses:
  `PeriodicContinuous.tendsto_toPeriodicContinuousL_piecewiseLinearL_sqrtArc`,
  `PeriodicContinuous.lipConst_piecewiseLinearL_two_sqrtArc`,
  `PeriodicContinuous.cosWave`, `PeriodicContinuous.lipConst_piecewiseLinearL_two_cosWave`,
  `PeriodicContinuous.two_le_closedLsCategoryCount_piecewiseLinearL_sphere`.
-/

@[expose] public section

noncomputable section

open ContinuousMap Filter Metric Set TopologicalSpace Topology
open scoped unitInterval NNReal

namespace TauCeti

/-! ### 1. Uniform Grid Nodes and Piecewise-Linear Hat Partition of Unity -/

namespace PeriodicContinuous

section GridAndHat

/-- The `k`-th uniform grid node `k * T / M` in `[0, T]` (`0 ≤ k ≤ M`). -/
def gridNode {T : ℝ} (hT : 0 < T) (M : ℕ) (hM : 0 < M) (k : Fin (M + 1)) : Icc (0 : ℝ) T :=
  ⟨(k : ℝ) * T / M, by positivity, by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hk : (k : ℝ) ≤ M := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)
    rw [div_le_iff₀ hM_pos]
    nlinarith⟩

@[simp, grind =]
theorem gridNode_val {T : ℝ} (hT : 0 < T) (M : ℕ) (hM : 0 < M) (k : Fin (M + 1)) :
    (gridNode hT M hM k : ℝ) = (k : ℝ) * T / M := rfl

@[simp]
theorem gridNode_zero {T : ℝ} (hT : 0 < T) (M : ℕ) (hM : 0 < M) :
    gridNode hT M hM 0 = ⟨0, le_rfl, hT.le⟩ :=
  Subtype.ext (by simp)

@[simp]
theorem gridNode_last {T : ℝ} (hT : 0 < T) (M : ℕ) (hM : 0 < M) :
    gridNode hT M hM (Fin.last M) = ⟨T, hT.le, le_rfl⟩ := by
  apply Subtype.ext
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp [mul_div_cancel_left₀ T hM_ne]

/-- Adjacent uniform grid nodes are separated by the mesh size `T / M`. -/
theorem gridNode_succ_sub {T : ℝ} (hT : 0 < T) (M : ℕ) (hM : 0 < M) (j : Fin M) :
    (gridNode hT M hM j.succ : ℝ) - (gridNode hT M hM j.castSucc : ℝ) = T / M := by
  simp only [gridNode_val, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- The `k`-th piecewise-linear Lagrange hat weight `max 0 (1 - |(M / T) * t - k|)` on the
uniform `M`-subdivision of `[0, T]`. -/
def hatWeight (T : ℝ) (M : ℕ) (k : Fin (M + 1)) (t : ℝ) : ℝ :=
  max 0 (1 - |(M : ℝ) / T * t - (k : ℝ)|)

/-- Definitional unfolding of `hatWeight`. -/
theorem hatWeight_def (T : ℝ) (M : ℕ) (k : Fin (M + 1)) (t : ℝ) :
    hatWeight T M k t = max 0 (1 - |(M : ℝ) / T * t - (k : ℝ)|) := rfl

/-- Every hat weight is nonnegative. -/
theorem hatWeight_nonneg (T : ℝ) (M : ℕ) (k : Fin (M + 1)) (t : ℝ) :
    0 ≤ hatWeight T M k t := le_max_left _ _

/-- Every hat weight is a continuous function on `ℝ`. -/
theorem continuous_hatWeight (T : ℝ) (M : ℕ) (k : Fin (M + 1)) :
    Continuous (hatWeight T M k) := by
  change Continuous fun t : ℝ ↦ max 0 (1 - |(M : ℝ) / T * t - (k : ℝ)|)
  fun_prop

/-- Kronecker-delta nodal property of the hat weights at the uniform grid nodes. -/
theorem hatWeight_gridNode {T : ℝ} (hT : 0 < T) (M : ℕ) (hM : 0 < M) (k m : Fin (M + 1)) :
    hatWeight T M k (gridNode hT M hM m) = if k = m then 1 else 0 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hscale : (M : ℝ) / T * ((m : ℝ) * T / M) = (m : ℝ) := by field_simp [hT.ne', hM_ne]
  rw [hatWeight_def, gridNode_val, hscale]
  split_ifs with hkm
  · subst hkm; simp
  · have hne : (m : ℕ) ≠ (k : ℕ) := fun h ↦ hkm (Fin.ext h.symm)
    have hge : (1 : ℝ) ≤ |(m : ℝ) - (k : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_nonpos (by linarith)]; linarith
      · have h1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    exact max_eq_left (by linarith)

/-- Every point `t ∈ [0, T]` lies in at least one uniform grid cell `[t_j, t_{j+1}]`. -/
theorem exists_mem_gridCell {T : ℝ} (hT : 0 < T) (M : ℕ) (hM : 0 < M) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    ∃ j : Fin M, (gridNode hT M hM j.castSucc : ℝ) ≤ t ∧
      t ≤ (gridNode hT M hM j.succ : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMT_pos : 0 < (M : ℝ) / T := div_pos hM_pos hT
  have hTM_pos : 0 < T / M := div_pos hT hM_pos
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · refine ⟨⟨M - 1, Nat.sub_lt hM zero_lt_one⟩, ?_, ?_⟩
    · simp only [gridNode_val, Fin.val_castSucc]
      rw [div_le_iff₀ hM_pos]
      have hle : ((M - 1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr (Nat.sub_le M 1)
      nlinarith
    · simp only [gridNode_val, Fin.val_succ]
      rw [show M - 1 + 1 = M from Nat.sub_add_cancel hM, mul_div_cancel_left₀ _ hM_pos.ne']
  · set x : ℝ := (M : ℝ) / T * t
    have hx0 : 0 ≤ x := mul_nonneg hMT_pos.le ht.1
    have hxM : x < M := by
      dsimp [x]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hT]
      nlinarith
    have hfl_lt : Nat.floor x < M := (Nat.floor_lt hx0).mpr hxM
    refine ⟨⟨Nat.floor x, hfl_lt⟩, ?_, ?_⟩
    · simp only [gridNode_val, Fin.val_castSucc]
      have h1 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
      have hmul := mul_le_mul_of_nonneg_right h1 hTM_pos.le
      have hxeq : x * (T / M) = t := by dsimp [x]; field_simp [hT.ne', hM_pos.ne']
      have hleq : (Nat.floor x : ℝ) * (T / M) = (Nat.floor x : ℝ) * T / M := by ring
      linarith
    · simp only [gridNode_val, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      have h2 : x ≤ (Nat.floor x : ℝ) + 1 := (Nat.lt_floor_add_one x).le
      have hmul := mul_le_mul_of_nonneg_right h2 hTM_pos.le
      have hxeq : x * (T / M) = t := by dsimp [x]; field_simp [hT.ne', hM_pos.ne']
      have hreq : ((Nat.floor x : ℝ) + 1) * (T / M) = ((Nat.floor x : ℝ) + 1) * T / M := by ring
      linarith

private lemma scaled_mem_Icc_of_mem_gridCell {T : ℝ} (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (j : Fin M) {t : ℝ} (hlo : (gridNode hT M hM j.castSucc : ℝ) ≤ t)
    (hhi : t ≤ (gridNode hT M hM j.succ : ℝ)) :
    (j : ℝ) ≤ (M : ℝ) / T * t ∧ (M : ℝ) / T * t ≤ (j : ℝ) + 1 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMT_pos : 0 < (M : ℝ) / T := div_pos hM_pos hT
  have h1 : (M : ℝ) / T * (gridNode hT M hM j.castSucc : ℝ) = (j : ℝ) := by
    simp only [gridNode_val, Fin.val_castSucc]; field_simp [hT.ne', hM_pos.ne']
  have h2 : (M : ℝ) / T * (gridNode hT M hM j.succ : ℝ) = (j : ℝ) + 1 := by
    simp only [gridNode_val, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hT.ne', hM_pos.ne']
  exact ⟨h1 ▸ mul_le_mul_of_nonneg_left hlo hMT_pos.le,
    h2 ▸ mul_le_mul_of_nonneg_left hhi hMT_pos.le⟩

/-- On the cell `[t_j, t_{j+1}]`, every hat weight with index other than `j` and `j + 1` vanishes.
-/
theorem hatWeight_eq_zero_of_mem_gridCell {T : ℝ} (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (j : Fin M) {k : Fin (M + 1)} (hk1 : k ≠ j.castSucc) (hk2 : k ≠ j.succ) {t : ℝ}
    (hlo : (gridNode hT M hM j.castSucc : ℝ) ≤ t)
    (hhi : t ≤ (gridNode hT M hM j.succ : ℝ)) :
    hatWeight T M k t = 0 := by
  obtain ⟨hx_lo, hx_hi⟩ := scaled_mem_Icc_of_mem_gridCell hT M hM j hlo hhi
  have hne1 : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hk1 (Fin.ext (by simpa using h))
  have hne2 : (k : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hk2 (Fin.ext (by simpa using h))
  rw [hatWeight_def]
  have hge : (1 : ℝ) ≤ |(M : ℝ) / T * t - (k : ℝ)| := by
    have hcases : (k : ℕ) + 1 ≤ (j : ℕ) ∨ (j : ℕ) + 2 ≤ (k : ℕ) := by omega
    rcases hcases with hlt | hgt
    · have hk_le : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk_ge : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonpos (by linarith)]; linarith
  exact max_eq_left (by linarith)

/-- Exact formula for the left hat weight `φ_j` on `[t_j, t_{j+1}]`. -/
theorem hatWeight_castSucc_on_gridCell {T : ℝ} (hT : 0 < T) (M : ℕ) (hM : 0 < M) (j : Fin M)
    {t : ℝ} (hlo : (gridNode hT M hM j.castSucc : ℝ) ≤ t)
    (hhi : t ≤ (gridNode hT M hM j.succ : ℝ)) :
    hatWeight T M j.castSucc t = 1 - ((M : ℝ) / T * t - (j : ℝ)) := by
  obtain ⟨hx_lo, hx_hi⟩ := scaled_mem_Icc_of_mem_gridCell hT M hM j hlo hhi
  rw [hatWeight_def, Fin.val_castSucc, abs_of_nonneg (by linarith)]
  exact max_eq_right (by linarith)

/-- Exact formula for the right hat weight `φ_{j+1}` on `[t_j, t_{j+1}]`. -/
theorem hatWeight_succ_on_gridCell {T : ℝ} (hT : 0 < T) (M : ℕ) (hM : 0 < M) (j : Fin M)
    {t : ℝ} (hlo : (gridNode hT M hM j.castSucc : ℝ) ≤ t)
    (hhi : t ≤ (gridNode hT M hM j.succ : ℝ)) :
    hatWeight T M j.succ t = (M : ℝ) / T * t - (j : ℝ) := by
  obtain ⟨hx_lo, hx_hi⟩ := scaled_mem_Icc_of_mem_gridCell hT M hM j hlo hhi
  rw [hatWeight_def, Fin.val_succ, Nat.cast_add, Nat.cast_one, abs_of_nonpos (by linarith)]
  rw [show 1 - -((M : ℝ) / T * t - ((j : ℝ) + 1)) = (M : ℝ) / T * t - (j : ℝ) by ring]
  exact max_eq_right (by linarith)

/-- The piecewise-linear hat weights form a partition of unity on `[0, T]`. -/
theorem sum_hatWeight_eq_one {T : ℝ} (hT : 0 < T) (M : ℕ) (hM : 0 < M) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    ∑ k : Fin (M + 1), hatWeight T M k t = 1 := by
  obtain ⟨j, hlo, hhi⟩ := exists_mem_gridCell hT M hM ht
  have hsub : ({j.castSucc, j.succ} : Finset (Fin (M + 1))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun k _ hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hatWeight_eq_zero_of_mem_gridCell hT M hM j hk.1 hk.2 hlo hhi),
    Finset.sum_pair (Fin.castSucc_lt_succ (i := j)).ne,
    hatWeight_castSucc_on_gridCell hT M hM j hlo hhi,
    hatWeight_succ_on_gridCell hT M hM j hlo hhi]
  ring

/-- Every positively weighted node `t_k` lies within one mesh step `T / M` of `t`. -/
theorem abs_sub_gridNode_lt_of_hatWeight_pos {T : ℝ} (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (k : Fin (M + 1)) {t : ℝ} (hpos : 0 < hatWeight T M k t) :
    |t - (gridNode hT M hM k : ℝ)| < T / M := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMT_pos : 0 < (M : ℝ) / T := div_pos hM_pos hT
  rw [hatWeight_def] at hpos
  have hlt1 : |(M : ℝ) / T * t - (k : ℝ)| < 1 := by
    rcases le_or_gt (1 - |(M : ℝ) / T * t - (k : ℝ)|) 0 with hle | hgt
    · rw [max_eq_left hle] at hpos; exact False.elim (lt_irrefl 0 hpos)
    · linarith
  have hfac : (M : ℝ) / T * t - (k : ℝ) = (M : ℝ) / T * (t - (gridNode hT M hM k : ℝ)) := by
    rw [gridNode_val]; field_simp [hT.ne', hM_pos.ne']
  rw [hfac, abs_mul, abs_of_pos hMT_pos] at hlt1
  have hmul := mul_lt_mul_of_pos_left hlt1 (div_pos hT hM_pos)
  have hcancel : T / M * ((M : ℝ) / T * |t - (gridNode hT M hM k : ℝ)|) =
      |t - (gridNode hT M hM k : ℝ)| := by field_simp [hT.ne', hM_pos.ne']
  linarith

end GridAndHat

/-! ### 2. Piecewise-Linear Interpolation Operator `piecewiseLinearL` -/

section PiecewiseLinearOperator

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private lemma lipschitz_of_gridCell_bound (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    {f : Icc (0 : ℝ) T → E} {L : ℝ}
    (hcell : ∀ (j : Fin M) (a b : Icc (0 : ℝ) T),
      (gridNode hT M hM j.castSucc : ℝ) ≤ a → (a : ℝ) ≤ b →
      (b : ℝ) ≤ gridNode hT M hM j.succ → ‖f b - f a‖ ≤ L * ((b : ℝ) - a)) :
    ∀ s t : Icc (0 : ℝ) T, ‖f s - f t‖ ≤ L * |(s : ℝ) - t| := by
  have hind : ∀ (k : ℕ) (hk : k ≤ M) (a b : Icc (0 : ℝ) T),
      (a : ℝ) ≤ b → (b : ℝ) ≤ gridNode hT M hM ⟨k, Nat.lt_succ_of_le hk⟩ →
      ‖f b - f a‖ ≤ L * ((b : ℝ) - a) := by
    intro k
    induction k with
    | zero =>
      intro _ a b hab hb0
      have hb_le : (b : ℝ) ≤ 0 := by simpa [gridNode_val] using hb0
      have heq : a = b := Subtype.ext (le_antisymm hab (hb_le.trans a.2.1))
      subst heq; simp
    | succ k ih =>
      intro hk a b hab hb
      let j : Fin M := ⟨k, hk⟩
      let c : Icc (0 : ℝ) T := gridNode hT M hM j.castSucc
      have hj_succ : gridNode hT M hM j.succ = gridNode hT M hM ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      have hj_cast : c = gridNode hT M hM ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
      rcases le_or_gt (b : ℝ) c with hbc | hcb
      · exact ih (Nat.le_of_succ_le hk) a b hab (hj_cast ▸ hbc)
      · rcases le_or_gt (c : ℝ) a with hca | hac
        · exact hcell j a b hca hab (hj_succ ▸ hb)
        · have h1 : ‖f c - f a‖ ≤ L * ((c : ℝ) - a) :=
            ih (Nat.le_of_succ_le hk) a c hac.le (hj_cast ▸ le_rfl)
          have h2 : ‖f b - f c‖ ≤ L * ((b : ℝ) - c) :=
            hcell j c b le_rfl hcb.le (hj_succ ▸ hb)
          have htri : ‖f b - f a‖ ≤ ‖f b - f c‖ + ‖f c - f a‖ := by
            rw [show f b - f a = (f b - f c) + (f c - f a) by abel]
            exact norm_add_le _ _
          linarith
  have hT_node : (gridNode hT M hM ⟨M, Nat.lt_succ_self M⟩ : ℝ) = T := by
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    simp [gridNode_val, mul_div_cancel_left₀ T hM_ne]
  intro s t
  rcases le_total (s : ℝ) t with hst | hts
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hind M le_rfl s t hst (hT_node.symm ▸ t.2.2)
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hind M le_rfl t s hts (hT_node.symm ▸ s.2.2)

private def piecewiseLinearFun (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) (t : Icc (0 : ℝ) T) : E :=
  ∑ k : Fin (M + 1), hatWeight T M k (t : ℝ) • u (gridNode hT M hM k)

private lemma piecewiseLinearFun_on_gridCell (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) (j : Fin M) (t : Icc (0 : ℝ) T)
    (hlo : (gridNode hT M hM j.castSucc : ℝ) ≤ t)
    (hhi : (t : ℝ) ≤ gridNode hT M hM j.succ) :
    piecewiseLinearFun hT M hM u t =
      (1 - ((M : ℝ) / T * (t : ℝ) - (j : ℝ))) • u (gridNode hT M hM j.castSucc) +
        ((M : ℝ) / T * (t : ℝ) - (j : ℝ)) • u (gridNode hT M hM j.succ) := by
  rw [piecewiseLinearFun]
  have hsub : ({j.castSucc, j.succ} : Finset (Fin (M + 1))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun k _ hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hatWeight_eq_zero_of_mem_gridCell hT M hM j hk.1 hk.2 hlo hhi, zero_smul]),
    Finset.sum_pair (Fin.castSucc_lt_succ (i := j)).ne,
    hatWeight_castSucc_on_gridCell hT M hM j hlo hhi,
    hatWeight_succ_on_gridCell hT M hM j hlo hhi]

private lemma piecewiseLinearFun_lipschitz_of_cell (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) {L : ℝ}
    (hslope : ∀ j : Fin M,
      ((M : ℝ) / T) * ‖u (gridNode hT M hM j.succ) - u (gridNode hT M hM j.castSucc)‖ ≤ L) :
    ∀ s t : Icc (0 : ℝ) T,
      ‖piecewiseLinearFun hT M hM u s - piecewiseLinearFun hT M hM u t‖ ≤ L * |(s : ℝ) - t| := by
  refine lipschitz_of_gridCell_bound hT M hM fun j a b ha hab hb ↦ ?_
  rw [piecewiseLinearFun_on_gridCell hT M hM u j b (ha.trans hab) hb,
    piecewiseLinearFun_on_gridCell hT M hM u j a ha (hab.trans hb)]
  have hdiff :
      ((1 - ((M : ℝ) / T * (b : ℝ) - (j : ℝ))) • u (gridNode hT M hM j.castSucc) +
        ((M : ℝ) / T * (b : ℝ) - (j : ℝ)) • u (gridNode hT M hM j.succ)) -
      ((1 - ((M : ℝ) / T * (a : ℝ) - (j : ℝ))) • u (gridNode hT M hM j.castSucc) +
        ((M : ℝ) / T * (a : ℝ) - (j : ℝ)) • u (gridNode hT M hM j.succ)) =
      (((M : ℝ) / T) * ((b : ℝ) - a)) •
        (u (gridNode hT M hM j.succ) - u (gridNode hT M hM j.castSucc)) := by
    module
  rw [hdiff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg M) hT.le) (sub_nonneg.mpr hab))]
  have hrew : ((M : ℝ) / T) * ((b : ℝ) - a) *
      ‖u (gridNode hT M hM j.succ) - u (gridNode hT M hM j.castSucc)‖ =
      (((M : ℝ) / T) * ‖u (gridNode hT M hM j.succ) - u (gridNode hT M hM j.castSucc)‖) *
        ((b : ℝ) - a) := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right (hslope j) (sub_nonneg.mpr hab)

private lemma norm_piecewiseLinearFun_le (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) (t : Icc (0 : ℝ) T) :
    ‖piecewiseLinearFun hT M hM u t‖ ≤ ‖u‖ := by
  calc ‖piecewiseLinearFun hT M hM u t‖
      ≤ ∑ k : Fin (M + 1), ‖hatWeight T M k (t : ℝ) • u (gridNode hT M hM k)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k : Fin (M + 1), hatWeight T M k (t : ℝ) * ‖u‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hatWeight_nonneg T M k t)]
        exact mul_le_mul_of_nonneg_left (u.norm_apply_le _) (hatWeight_nonneg T M k t)
    _ = (∑ k : Fin (M + 1), hatWeight T M k (t : ℝ)) * ‖u‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖u‖ := by rw [sum_hatWeight_eq_one hT M hM t.2, one_mul]

private lemma piecewiseLinearFun_gridNode (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) (m : Fin (M + 1)) :
    piecewiseLinearFun hT M hM u (gridNode hT M hM m) = u (gridNode hT M hM m) := by
  rw [piecewiseLinearFun]
  rw [Finset.sum_eq_single m (fun k _ hkm ↦ by
    have h0 := hatWeight_gridNode hT M hM k m
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hkm h))] at h0
    rw [h0, zero_smul])
    (fun hm ↦ False.elim (hm (Finset.mem_univ _)))]
  have h1 := hatWeight_gridNode hT M hM m m
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))] at h1
  rw [h1, one_smul]

omit [NormedSpace ℝ E] in
private lemma piecewiseLinearFun_slope_le (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) (j : Fin M) :
    ((M : ℝ) / T) * ‖u (gridNode hT M hM j.succ) - u (gridNode hT M hM j.castSucc)‖ ≤
      (2 * (M : ℝ) / T) * ‖u‖ := by
  have htri : ‖u (gridNode hT M hM j.succ) - u (gridNode hT M hM j.castSucc)‖ ≤ 2 * ‖u‖ := by
    have h1 := u.norm_apply_le (gridNode hT M hM j.succ)
    have h2 := u.norm_apply_le (gridNode hT M hM j.castSucc)
    exact (norm_sub_le _ _).trans (by linarith)
  calc ((M : ℝ) / T) * ‖u (gridNode hT M hM j.succ) - u (gridNode hT M hM j.castSucc)‖
      ≤ ((M : ℝ) / T) * (2 * ‖u‖) :=
        mul_le_mul_of_nonneg_left htri (div_nonneg (Nat.cast_nonneg M) hT.le)
    _ = (2 * (M : ℝ) / T) * ‖u‖ := by ring

private lemma continuous_piecewiseLinearFun (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) : Continuous (piecewiseLinearFun hT M hM u) := by
  have hc : ∀ k : Fin (M + 1),
      Continuous fun t : Icc (0 : ℝ) T ↦ hatWeight T M k (t : ℝ) • u (gridNode hT M hM k) :=
    fun k ↦ ((continuous_hatWeight T M k).comp continuous_subtype_val).smul continuous_const
  change Continuous fun t : Icc (0 : ℝ) T ↦
    ∑ k : Fin (M + 1), hatWeight T M k (t : ℝ) • u (gridNode hT M hM k)
  fun_prop

/-- Uniform-grid piecewise-linear interpolation `C_T([0, T]; E) →L[ℝ] W^{1,\infty}_T([0, T]; E)`
on the `M`-subdivision `t_k = k * T / M` (`0 ≤ k ≤ M`) of `[0, T]`. -/
def piecewiseLinearL (hT : 0 < T) (M : ℕ) (hM : 0 < M) :
    PeriodicContinuous T E →L[ℝ] PeriodicLipschitz T E :=
  let toFun : PeriodicContinuous T E → PeriodicLipschitz T E := fun u ↦
    { toContinuousMap :=
        ⟨fun t ↦ ∑ k : Fin (M + 1), hatWeight T M k (t : ℝ) • u (gridNode hT M hM k),
          by
            have hc : ∀ k : Fin (M + 1), Continuous fun t : Icc (0 : ℝ) T ↦
                hatWeight T M k (t : ℝ) • u (gridNode hT M hM k) :=
              fun k ↦ ((continuous_hatWeight T M k).comp continuous_subtype_val).smul
                continuous_const
            fun_prop⟩
      endpoint_eq' := fun _ ↦ by
        change piecewiseLinearFun hT M hM u ⟨0, le_rfl, hT.le⟩ =
          piecewiseLinearFun hT M hM u ⟨T, hT.le, le_rfl⟩
        rw [← gridNode_zero hT M hM, ← gridNode_last hT M hM,
          piecewiseLinearFun_gridNode, piecewiseLinearFun_gridNode,
          gridNode_zero, gridNode_last, u.endpoint_eq hT.le]
      lipschitz :=
        ⟨⟨(2 * (M : ℝ) / T) * ‖u‖, by positivity⟩, LipschitzWith.of_dist_le_mul fun s t ↦ by
          rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
          exact piecewiseLinearFun_lipschitz_of_cell hT M hM u
            (piecewiseLinearFun_slope_le hT M hM u) s t⟩ }
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun u v ↦ PeriodicLipschitz.ext fun t ↦ by
        change (∑ k : Fin (M + 1), hatWeight T M k (t : ℝ) • (u + v) (gridNode hT M hM k)) =
          (∑ k : Fin (M + 1), hatWeight T M k (t : ℝ) • u (gridNode hT M hM k)) +
          (∑ k : Fin (M + 1), hatWeight T M k (t : ℝ) • v (gridNode hT M hM k))
        simp only [PeriodicContinuous.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ PeriodicLipschitz.ext fun t ↦ by
        change (∑ k : Fin (M + 1), hatWeight T M k (t : ℝ) • (c • u) (gridNode hT M hM k)) =
          c • ∑ k : Fin (M + 1), hatWeight T M k (t : ℝ) • u (gridNode hT M hM k)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [PeriodicContinuous.smul_apply, smul_comm] }
    (1 + 2 * (M : ℝ) / T) (fun u ↦ by
      change ‖(toFun u).toContinuousMap‖ + (toFun u).lipConst ≤ (1 + 2 * (M : ℝ) / T) * ‖u‖
      have hsup : ‖(toFun u).toContinuousMap‖ ≤ ‖u‖ :=
        (ContinuousMap.norm_le _ (norm_nonneg u)).mpr (norm_piecewiseLinearFun_le hT M hM u)
      have hlip : (toFun u).lipConst ≤ (2 * (M : ℝ) / T) * ‖u‖ :=
        (PeriodicLipschitz.lipConst_le_iff (by positivity)).mpr
          (piecewiseLinearFun_lipschitz_of_cell hT M hM u
            (piecewiseLinearFun_slope_le hT M hM u))
      linarith)

private lemma piecewiseLinearL_eq_fun (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) (t : Icc (0 : ℝ) T) :
    (piecewiseLinearL hT M hM u) t = piecewiseLinearFun hT M hM u t := rfl

/-- Pointwise hat-basis expansion of `piecewiseLinearL`. -/
theorem piecewiseLinearL_apply_def (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) (t : Icc (0 : ℝ) T) :
    (piecewiseLinearL hT M hM u) t =
      ∑ k : Fin (M + 1), hatWeight T M k (t : ℝ) • u (gridNode hT M hM k) := rfl

/-- `piecewiseLinearL hT M hM u` interpolates `u` exactly at every grid node `t_k = k * T / M`. -/
@[simp]
theorem piecewiseLinearL_gridNode (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) (k : Fin (M + 1)) :
    (piecewiseLinearL hT M hM u) (gridNode hT M hM k) = u (gridNode hT M hM k) :=
  piecewiseLinearFun_gridNode hT M hM u k

/-- On the cell `[t_j, t_{j+1}]`, `piecewiseLinearL hT M hM u` is the linear interpolant between
`u(t_j)` and `u(t_{j+1})`. -/
theorem piecewiseLinearL_on_gridCell (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) (j : Fin M) (t : Icc (0 : ℝ) T)
    (hlo : (gridNode hT M hM j.castSucc : ℝ) ≤ t)
    (hhi : (t : ℝ) ≤ gridNode hT M hM j.succ) :
    (piecewiseLinearL hT M hM u) t =
      (1 - ((M : ℝ) / T * (t : ℝ) - (j : ℝ))) • u (gridNode hT M hM j.castSucc) +
        ((M : ℝ) / T * (t : ℝ) - (j : ℝ)) • u (gridNode hT M hM j.succ) :=
  piecewiseLinearFun_on_gridCell hT M hM u j t hlo hhi

/-- Constant curves are preserved exactly by piecewise-linear interpolation. -/
@[simp]
theorem piecewiseLinearL_constL (hT : 0 < T) (M : ℕ) (hM : 0 < M) (ξ : E) :
    piecewiseLinearL hT M hM (PeriodicContinuous.constL (T := T) ξ) =
      PeriodicLipschitz.constL (T := T) ξ := by
  refine PeriodicLipschitz.ext fun t ↦ ?_
  rw [piecewiseLinearL_apply_def, PeriodicLipschitz.constL_apply]
  simp only [PeriodicContinuous.constL_apply]
  rw [← Finset.sum_smul, sum_hatWeight_eq_one hT M hM t.2, one_smul]

/-- Piecewise-linear interpolation is contractive in the uniform `C_T([0, T]; E)` norm. -/
theorem norm_toPeriodicContinuousL_piecewiseLinearL_le (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) :
    ‖PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u)‖ ≤ ‖u‖ :=
  (PeriodicContinuous.norm_le_iff (norm_nonneg u)).mpr fun t ↦ by
    rw [PeriodicLipschitz.toPeriodicContinuousL_apply, PeriodicLipschitz.toPeriodicContinuous_apply,
      piecewiseLinearL_eq_fun]
    exact norm_piecewiseLinearFun_le hT M hM u t

/-- Exact cell-slope characterization of upper bounds on `(piecewiseLinearL hT M hM u).lipConst`. -/
theorem lipConst_piecewiseLinearL_le_of_forall_cell (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) {L : ℝ} (hL : 0 ≤ L)
    (hslope : ∀ j : Fin M,
      ((M : ℝ) / T) * ‖u (gridNode hT M hM j.succ) - u (gridNode hT M hM j.castSucc)‖ ≤ L) :
    (piecewiseLinearL hT M hM u).lipConst ≤ L :=
  (PeriodicLipschitz.lipConst_le_iff hL).mpr fun s t ↦ by
    simpa only [piecewiseLinearL_eq_fun] using
      piecewiseLinearFun_lipschitz_of_cell hT M hM u hslope s t

/-- Sharp Lipschitz constant bound `(piecewiseLinearL hT M hM u).lipConst ≤ (2 * M / T) * ‖u‖`. -/
theorem lipConst_piecewiseLinearL_le (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) :
    (piecewiseLinearL hT M hM u).lipConst ≤ (2 * (M : ℝ) / T) * ‖u‖ :=
  lipConst_piecewiseLinearL_le_of_forall_cell hT M hM u (by positivity)
    (piecewiseLinearFun_slope_le hT M hM u)

/-- Piecewise-linear interpolation does not increase the optimal Lipschitz constant of a periodic
Lipschitz curve. -/
theorem lipConst_piecewiseLinearL_toPeriodicContinuousL_le (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (v : PeriodicLipschitz T E) :
    (piecewiseLinearL hT M hM (PeriodicLipschitz.toPeriodicContinuousL v)).lipConst ≤ v.lipConst :=
  lipConst_piecewiseLinearL_le_of_forall_cell hT M hM _ v.lipConst_nonneg fun j ↦ by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hsub := v.norm_sub_le_lipConst (gridNode hT M hM j.succ) (gridNode hT M hM j.castSucc)
    rw [gridNode_succ_sub hT M hM j, abs_of_pos (div_pos hT hM_pos)] at hsub
    calc ((M : ℝ) / T) * ‖v (gridNode hT M hM j.succ) - v (gridNode hT M hM j.castSucc)‖
        ≤ ((M : ℝ) / T) * (v.lipConst * (T / M)) :=
          mul_le_mul_of_nonneg_left hsub (div_nonneg hM_pos.le hT.le)
      _ = v.lipConst := by field_simp [hT.ne', hM_pos.ne']

/-- Explicit `W^{1,\infty}_T` norm bound for `piecewiseLinearL hT M hM u`. -/
theorem norm_piecewiseLinearL_le (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) :
    ‖piecewiseLinearL hT M hM u‖ ≤ (1 + 2 * (M : ℝ) / T) * ‖u‖ := by
  rw [PeriodicLipschitz.norm_eq_add_lipConst]
  linarith [norm_toPeriodicContinuousL_piecewiseLinearL_le hT M hM u,
    lipConst_piecewiseLinearL_le hT M hM u]

/-- Explicit operator-norm bound `‖piecewiseLinearL hT M hM‖ ≤ 1 + 2 * M / T`. -/
theorem opNorm_piecewiseLinearL_le (hT : 0 < T) (M : ℕ) (hM : 0 < M) :
    ‖piecewiseLinearL (E := E) hT M hM‖ ≤ 1 + 2 * (M : ℝ) / T :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_piecewiseLinearL_le hT M hM)

end PiecewiseLinearOperator

/-! ### 3. Uniform Approximation on Single Curves and Compact Sets -/

section UniformApproximation

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Modulus-of-continuity error bound: if `u` oscillates by at most `δ` on pairs at distance less
than `T / M`, then `‖toPeriodicContinuousL (piecewiseLinearL hT M hM u) - u‖ ≤ δ`. -/
theorem norm_toPeriodicContinuousL_piecewiseLinearL_sub_le (hT : 0 < T) (M : ℕ) (hM : 0 < M)
    (u : PeriodicContinuous T E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmod : ∀ s t : Icc (0 : ℝ) T, |(s : ℝ) - t| < T / M → ‖u s - u t‖ ≤ δ) :
    ‖PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) - u‖ ≤ δ := by
  refine (PeriodicContinuous.norm_le_iff hδ).mpr fun t ↦ ?_
  have hsub : (PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) - u) t =
      ∑ k : Fin (M + 1), hatWeight T M k (t : ℝ) • (u (gridNode hT M hM k) - u t) := by
    rw [PeriodicContinuous.sub_apply, PeriodicLipschitz.toPeriodicContinuousL_apply,
      PeriodicLipschitz.toPeriodicContinuous_apply, piecewiseLinearL_apply_def]
    have hu : u t = ∑ k : Fin (M + 1), hatWeight T M k (t : ℝ) • u t := by
      rw [← Finset.sum_smul, sum_hatWeight_eq_one hT M hM t.2, one_smul]
    conv_lhs => rw [hu]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  rw [hsub]
  calc ‖∑ k : Fin (M + 1), hatWeight T M k (t : ℝ) • (u (gridNode hT M hM k) - u t)‖
      ≤ ∑ k : Fin (M + 1), ‖hatWeight T M k (t : ℝ) • (u (gridNode hT M hM k) - u t)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k : Fin (M + 1), hatWeight T M k (t : ℝ) * δ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hatWeight_nonneg T M k t)]
        rcases eq_or_lt_of_le (hatWeight_nonneg T M k t) with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · have hdist : |(gridNode hT M hM k : ℝ) - (t : ℝ)| < T / M := by
            rw [abs_sub_comm]
            exact abs_sub_gridNode_lt_of_hatWeight_pos hT M hM k hpos
          exact mul_le_mul_of_nonneg_left (hmod (gridNode hT M hM k) t hdist) hpos.le
    _ = (∑ k : Fin (M + 1), hatWeight T M k (t : ℝ)) * δ := (Finset.sum_mul _ _ _).symm
    _ = δ := by rw [sum_hatWeight_eq_one hT M hM t.2, one_mul]

/-- For every periodic continuous curve `u` and every `ε > 0`, the uniform piecewise-linear
interpolants lie within `ε` of `u` for all sufficiently fine subdivisions `M ≥ M₀`. -/
theorem exists_forall_norm_piecewiseLinearL_sub_lt (hT : 0 < T) (u : PeriodicContinuous T E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M (hM : 0 < M), M₀ ≤ M →
      ‖PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) - u‖ < ε := by
  have huc : UniformContinuous u.toContinuousMap :=
    CompactSpace.uniformContinuous_of_continuous u.toContinuousMap.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (T / δ)
  refine ⟨max 1 M₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀), fun M hM hM_ge ↦ ?_⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hTM_lt : T / M < δ := by
    have hM_gt : T / δ < M := hM₀.trans_le (Nat.cast_le.mpr ((le_max_right 1 M₀).trans hM_ge))
    rw [div_lt_iff₀ hM_pos]
    have hmul := (div_lt_iff₀ hδ_pos).mp hM_gt
    linarith
  have hle := norm_toPeriodicContinuousL_piecewiseLinearL_sub_le hT M hM u (half_pos hε).le
    fun s t hst ↦ by
      have hdist : dist s t < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        exact hst.trans hTM_lt
      simpa [dist_eq_norm] using (hδ hdist).le
  linarith

/-- Uniform convergence `toPeriodicContinuousL (piecewiseLinearL hT (M + 1) _ u) → u` as `M → ∞`.
-/
theorem tendsto_toPeriodicContinuousL_piecewiseLinearL (hT : 0 < T) (u : PeriodicContinuous T E) :
    Tendsto (fun M : ℕ ↦
      PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT (M + 1) (Nat.succ_pos M) u))
      atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, -, hM₀⟩ := exists_forall_norm_piecewiseLinearL_sub_lt hT u hε
  refine ⟨M₀, fun M hM ↦ ?_⟩
  rw [dist_eq_norm]
  exact hM₀ (M + 1) (Nat.succ_pos M) (hM.trans (Nat.le_succ M))

/-- **Uniform approximation on compact sets (tail form)**: for every compact subset
`K ⊆ PeriodicContinuous T E` and `ε > 0`, there exists `M₀ > 0` such that every `M ≥ M₀`
approximates all curves in `K` uniformly within `ε`. -/
theorem exists_forall_mem_isCompact_norm_piecewiseLinearL_sub_lt (hT : 0 < T)
    {K : Set (PeriodicContinuous T E)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M (hM : 0 < M), M₀ ≤ M → ∀ u ∈ K,
      ‖PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) - u‖ < ε := by
  classical
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨s, hsK, hcov⟩ := hK.elim_nhds_subcover (fun u ↦ ball u (ε / 3))
    (fun u _ ↦ ball_mem_nhds u hε3)
  have hpt : ∀ u : PeriodicContinuous T E, ∃ N : ℕ, 0 < N ∧ ∀ M (hM : 0 < M), N ≤ M →
      ‖PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) - u‖ < ε / 3 :=
    fun u ↦ exists_forall_norm_piecewiseLinearL_sub_lt hT u hε3
  choose N _ hN using hpt
  let M₀ : ℕ := max 1 (s.sup N)
  refine ⟨M₀, lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun M hM hM_ge u huK ↦ ?_⟩
  obtain ⟨v, hvs, huv⟩ := mem_iUnion₂.mp (hcov huK)
  have hdist_uv : ‖u - v‖ < ε / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using huv
  have hMv : N v ≤ M := (Finset.le_sup hvs).trans ((le_max_right 1 _).trans hM_ge)
  have happrox_v := hN v M hM hMv
  have hsplit :
      PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) - u =
        (PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM (u - v)) +
          (PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM v) - v)) +
        (v - u) := by
    rw [map_sub, map_sub]; abel
  have htri1 :
      ‖PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM (u - v))‖ ≤ ‖u - v‖ :=
    norm_toPeriodicContinuousL_piecewiseLinearL_le hT M hM (u - v)
  have htri2 : ‖v - u‖ = ‖u - v‖ := norm_sub_rev v u
  have hnorm :
      ‖PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) - u‖ ≤
        ‖PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM (u - v))‖ +
        ‖PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM v) - v‖ +
        ‖v - u‖ := by
    rw [hsplit]
    calc ‖(PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM (u - v)) +
            (PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM v) - v)) +
          (v - u)‖
        ≤ ‖PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM (u - v)) +
            (PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM v) - v)‖ +
          ‖v - u‖ := norm_add_le _ _
      _ ≤ (‖PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM (u - v))‖ +
            ‖PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM v) - v‖) +
          ‖v - u‖ := add_le_add (norm_add_le _ _) le_rfl
  linarith

/-- **Uniform approximation on compact sets**: for every compact `K ⊆ PeriodicContinuous T E` and
`ε > 0`, there exists `M > 0` such that `piecewiseLinearL hT M hM` approximates every curve in `K`
within `ε`. -/
theorem exists_piecewiseLinearL_norm_sub_lt_of_isCompact (hT : 0 < T)
    {K : Set (PeriodicContinuous T E)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (hM : 0 < M), ∀ u ∈ K,
      ‖PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) - u‖ < ε := by
  obtain ⟨M₀, hM₀, h⟩ := exists_forall_mem_isCompact_norm_piecewiseLinearL_sub_lt hT hK hε
  exact ⟨M₀, hM₀, h M₀ hM₀ le_rfl⟩

end UniformApproximation

end PeriodicContinuous

/-- The space `PeriodicLipschitz T E` is dense in `PeriodicContinuous T E` whenever `0 < T`. -/
theorem PeriodicLipschitz.denseRange_toPeriodicContinuousL {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    DenseRange (PeriodicLipschitz.toPeriodicContinuousL (T := T) (E := E)) := by
  intro u
  rw [mem_closure_iff_seq_limit]
  exact ⟨fun M ↦ PeriodicLipschitz.toPeriodicContinuousL
      (PeriodicContinuous.piecewiseLinearL hT (M + 1) (Nat.succ_pos M) u),
    fun M ↦ mem_range_self _,
    PeriodicContinuous.tendsto_toPeriodicContinuousL_piecewiseLinearL hT u⟩

/-! ### 4. Open-Subset Homotopy and Lusternik–Schnirelmann Category Transfer -/

section LSCategoryTransfer

/-- **Factored deformation inequality for closed LS category**: if `A` is closed in `M` and maps
`p : C(A, N)`, `q : C(N, M)` satisfy `(q ∘ p) ≃ subtypeVal A` with `p(A) ⊆ B`, then
`closedLsCategoryCount M A ≤ closedLsCategoryCount N B`. -/
theorem closedLsCategoryCount_le_of_homotopic_comp {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {A : Set M} {B : Set N} (hA : IsClosed A) (p : C(A, N)) (q : C(N, M))
    (hpq : (q.comp p).Homotopic (subtypeVal A)) (hAB : MapsTo p univ B) :
    closedLsCategoryCount M A ≤ closedLsCategoryCount N B := by
  refine le_iInf₂ fun n ⟨c⟩ ↦ ?_
  let F : Fin n → Closeds M := fun i ↦
    ⟨Subtype.val '' (p ⁻¹' (c.closeds i : Set N)),
      hA.isClosedMap_subtype_val _ ((c.closeds i).isClosed.preimage p.continuous)⟩
  have hcov : A ⊆ ⋃ i, (F i : Set M) := fun a ha ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion (hAB (mem_univ (⟨a, ha⟩ : A))))
    exact mem_iUnion.mpr ⟨i, ⟨a, ha⟩, hi, rfl⟩
  have hnull (i : Fin n) : (subtypeVal (F i : Set M)).Nullhomotopic := by
    have hFA : (F i : Set M) ⊆ A := by rintro _ ⟨x, -, rfl⟩; exact x.2
    let incA : C(F i, A) := ⟨Set.inclusion hFA, continuous_inclusion hFA⟩
    let gB : C(F i, c.closeds i) :=
      ⟨fun x ↦ ⟨p (incA x), by
        obtain ⟨y, hy, hyx⟩ := x.2
        have hxy : incA x = y := Subtype.ext hyx.symm
        simpa [hxy] using hy⟩, by fun_prop⟩
    have hfac : q.comp ((subtypeVal (c.closeds i : Set N)).comp gB) = (q.comp p).comp incA :=
      ContinuousMap.ext fun _ ↦ rfl
    have hhom : ((q.comp p).comp incA).Homotopic (subtypeVal (F i : Set M)) := by
      have hsub : (subtypeVal A).comp incA = subtypeVal (F i : Set M) :=
        ContinuousMap.ext fun _ ↦ rfl
      exact hsub ▸ hpq.comp (Homotopic.refl incA)
    obtain ⟨m₀, hm₀⟩ := ((c.nullhomotopic i).comp_left gB).comp_right q
    exact ⟨m₀, hhom.symm.trans (hfac ▸ hm₀)⟩
  exact (ClosedLSCategoricalCover.mk F hcov hnull).closedLsCategoryCount_le

private lemma isAbsoluteNeighborhoodRetractForMetrizable_open {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} (hU : IsOpen U) :
    IsAbsoluteNeighborhoodRetractForMetrizable ↥U :=
  hU.isAbsoluteNeighborhoodRetractForMetrizable
    ((isAbsoluteNeighborhoodRetractForMetrizable_of_convex (convex_univ : Convex ℝ (univ : Set X)))
      |>.of_homeomorph (Homeomorph.Set.univ X))

private lemma isCompact_preimage_subtypeVal {X : Type*} [TopologicalSpace X] {U K : Set X}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    IsCompact ((Subtype.val : U → X) ⁻¹' K) := by
  rw [IsInducing.subtypeVal.isCompact_iff,
    image_preimage_eq_of_subset (hKU.trans Subtype.range_coe.superset)]
  exact hK

namespace PeriodicContinuous

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Open-subset linear homotopy**: for any open `U ⊆ PeriodicContinuous T E` and compact
`K ⊆ U`, for all sufficiently fine subdivisions `M ≥ M₀`, the linear homotopy
`(s, u) ↦ (1 - s) • u + s • toPeriodicContinuousL (piecewiseLinearL hT M hM u)` stays inside `U`
for all `s ∈ [0, 1]` and `u ∈ K`. -/
theorem exists_piecewiseLinearL_homotopy_mem_open (hT : 0 < T)
    {U K : Set (PeriodicContinuous T E)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M (hM : 0 < M), M₀ ≤ M →
      ∀ (s : I) (u : PeriodicContinuous T E), u ∈ K →
        (1 - (s : ℝ)) • u +
          (s : ℝ) • PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) ∈ U := by
  obtain ⟨δ, hδ_pos, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨M₀, hM₀, happrox⟩ := exists_forall_mem_isCompact_norm_piecewiseLinearL_sub_lt hT hK hδ_pos
  refine ⟨M₀, hM₀, fun M hM hM_ge s u huK ↦ hδU (mem_thickening_iff.mpr ⟨u, huK, ?_⟩)⟩
  rw [dist_eq_norm]
  have hdiff : ((1 - (s : ℝ)) • u +
      (s : ℝ) • PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u)) - u =
      (s : ℝ) • (PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) - u) := by
    module
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
  calc (s : ℝ) * ‖PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) - u‖
      ≤ 1 * ‖PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) - u‖ :=
        mul_le_mul_of_nonneg_right s.2.2 (norm_nonneg _)
    _ < δ := by rw [one_mul]; exact happrox M hM hM_ge u huK

/-- **Closed LS-category transfer for a valid interpolation mesh**: if the linear homotopy from `K`
to `toPeriodicContinuousL ∘ piecewiseLinearL hT M hM` stays inside `U`, then
`closedLsCategoryCount U (Subtype.val ⁻¹' K) ≤ closedLsCategoryCount (ι⁻¹ U) (Subtype.val ⁻¹' K')`,
where `K' = piecewiseLinearL hT M hM '' K`. -/
theorem closedLsCategoryCount_le_piecewiseLinearL_image (hT : 0 < T)
    {U K : Set (PeriodicContinuous T E)} (hK : IsCompact K) (_hKU : K ⊆ U)
    {M : ℕ} (hM : 0 < M)
    (hmem : ∀ (s : I) (u : PeriodicContinuous T E), u ∈ K →
      (1 - (s : ℝ)) • u +
        (s : ℝ) • PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) ∈ U) :
    closedLsCategoryCount U ((Subtype.val : U → PeriodicContinuous T E) ⁻¹' K) ≤
      closedLsCategoryCount
        (PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U)
        ((Subtype.val :
            (PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U) → PeriodicLipschitz T E) ⁻¹'
          (piecewiseLinearL hT M hM '' K)) := by
  let A : Set U := (Subtype.val : U → PeriodicContinuous T E) ⁻¹' K
  have hA_cl : IsClosed A := hK.isClosed.preimage continuous_subtype_val
  have hK1 : ∀ u ∈ K,
      PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) ∈ U := fun u hu ↦ by
    simpa using hmem 1 u hu
  let p : C(A, (PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U : Set (PeriodicLipschitz T E))) :=
    ⟨fun a ↦ ⟨piecewiseLinearL hT M hM a.1.1, hK1 a.1.1 a.2⟩,
      ((piecewiseLinearL hT M hM).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  let q : C((PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U : Set (PeriodicLipschitz T E)), U) :=
    ⟨fun v ↦ ⟨PeriodicLipschitz.toPeriodicContinuousL v.1, v.2⟩,
      (PeriodicLipschitz.toPeriodicContinuousL.continuous.comp continuous_subtype_val).subtype_mk
        _⟩
  have hpq : (q.comp p).Homotopic (subtypeVal A) := by
    refine ⟨Homotopy.symm {
      toFun := fun x ↦
        ⟨(1 - (x.1 : ℝ)) • x.2.1.1 +
            (x.1 : ℝ) • PeriodicLipschitz.toPeriodicContinuousL
              (piecewiseLinearL hT M hM x.2.1.1),
          hmem x.1 x.2.1.1 x.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous fun x : I × A ↦ (1 - (x.1 : ℝ)) • x.2.1.1 :=
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
        have h2 : Continuous fun x : I × A ↦
            (x.1 : ℝ) • PeriodicLipschitz.toPeriodicContinuousL
              (piecewiseLinearL hT M hM x.2.1.1) :=
          (continuous_subtype_val.comp continuous_fst).smul
            ((PeriodicLipschitz.toPeriodicContinuousL.comp
              (piecewiseLinearL hT M hM)).continuous.comp
              (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
        exact h1.add h2
      map_zero_left := fun a ↦ Subtype.ext (by simp)
      map_one_left := fun a ↦ Subtype.ext (by simp [p, q]) }⟩
  refine closedLsCategoryCount_le_of_homotopic_comp hA_cl p q hpq fun a _ ↦ ⟨a.1.1, a.2, rfl⟩

/-- **Open LS-category transfer for a valid interpolation mesh**: if `U` is open, `K ⊆ U` is
compact, and the linear homotopy from `K` to `toPeriodicContinuousL ∘ piecewiseLinearL hT M hM`
stays inside `U`, then
`lsCategoryCount U (Subtype.val ⁻¹' K) ≤ lsCategoryCount (ι⁻¹ U) (Subtype.val ⁻¹' K')`,
where `K' = piecewiseLinearL hT M hM '' K`. -/
theorem lsCategoryCount_le_piecewiseLinearL_image (hT : 0 < T)
    {U K : Set (PeriodicContinuous T E)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {M : ℕ} (hM : 0 < M)
    (hmem : ∀ (s : I) (u : PeriodicContinuous T E), u ∈ K →
      (1 - (s : ℝ)) • u +
        (s : ℝ) • PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) ∈ U) :
    lsCategoryCount U ((Subtype.val : U → PeriodicContinuous T E) ⁻¹' K) ≤
      lsCategoryCount
        (PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U)
        ((Subtype.val :
            (PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U) → PeriodicLipschitz T E) ⁻¹'
          (piecewiseLinearL hT M hM '' K)) := by
  have hV_open : IsOpen (PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U :
      Set (PeriodicLipschitz T E)) :=
    hU.preimage PeriodicLipschitz.toPeriodicContinuousL.continuous
  have hK'_comp : IsCompact (piecewiseLinearL hT M hM '' K) :=
    hK.image (piecewiseLinearL hT M hM).continuous
  have hK'_sub : piecewiseLinearL hT M hM '' K ⊆ PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U := by
    rintro _ ⟨u, huK, rfl⟩
    simpa using hmem 1 u huK
  have hU_anr := isAbsoluteNeighborhoodRetractForMetrizable_open hU
  have hV_anr := isAbsoluteNeighborhoodRetractForMetrizable_open hV_open
  rw [← hU_anr.closedLsCategoryCount_eq_lsCategoryCount (isCompact_preimage_subtypeVal hK hKU),
    ← hV_anr.closedLsCategoryCount_eq_lsCategoryCount
      (isCompact_preimage_subtypeVal hK'_comp hK'_sub)]
  exact closedLsCategoryCount_le_piecewiseLinearL_image hT hK hKU hM hmem

/-- **Combined open-subset homotopy and LS-category transfer**: for any open
`U ⊆ PeriodicContinuous T E` and compact `K ⊆ U`, there exists `M > 0` such that the linear
interpolation homotopy stays inside `U` on `I × K`, `K' := piecewiseLinearL hT M hM '' K` is a
compact subset of `toPeriodicContinuousL ⁻¹' U`, and both the open and closed LS category counts
of `K` in `U` are bounded above by those of `K'` in `toPeriodicContinuousL ⁻¹' U`. -/
theorem exists_compact_piecewiseLinearL_lsCategoryCount_le (hT : 0 < T)
    {U K : Set (PeriodicContinuous T E)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (M : ℕ) (hM : 0 < M),
      (∀ (s : I) (u : PeriodicContinuous T E), u ∈ K →
        (1 - (s : ℝ)) • u +
          (s : ℝ) • PeriodicLipschitz.toPeriodicContinuousL (piecewiseLinearL hT M hM u) ∈ U) ∧
      IsCompact (piecewiseLinearL hT M hM '' K) ∧
      piecewiseLinearL hT M hM '' K ⊆ PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U ∧
      lsCategoryCount U ((Subtype.val : U → PeriodicContinuous T E) ⁻¹' K) ≤
        lsCategoryCount
          (PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U)
          ((Subtype.val :
              (PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U) → PeriodicLipschitz T E) ⁻¹'
            (piecewiseLinearL hT M hM '' K)) ∧
      closedLsCategoryCount U ((Subtype.val : U → PeriodicContinuous T E) ⁻¹' K) ≤
        closedLsCategoryCount
          (PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U)
          ((Subtype.val :
              (PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U) → PeriodicLipschitz T E) ⁻¹'
            (piecewiseLinearL hT M hM '' K)) := by
  obtain ⟨M₀, hM₀, hhom⟩ := exists_piecewiseLinearL_homotopy_mem_open hT hU hK hKU
  have hmem := hhom M₀ hM₀ le_rfl
  refine ⟨M₀, hM₀, hmem, hK.image (piecewiseLinearL hT M₀ hM₀).continuous, ?_,
    lsCategoryCount_le_piecewiseLinearL_image hT hU hK hKU hM₀ hmem,
    closedLsCategoryCount_le_piecewiseLinearL_image hT hK hKU hM₀ hmem⟩
  rintro _ ⟨u, huK, rfl⟩
  simpa using hmem 1 u huK

end PeriodicContinuous

end LSCategoryTransfer

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

namespace PeriodicContinuous

/-- Non-Lipschitz `sqrtArc` is uniformly approximated by its piecewise-linear interpolants in
`PeriodicLipschitz 1 ℝ`. -/
theorem tendsto_toPeriodicContinuousL_piecewiseLinearL_sqrtArc :
    Tendsto (fun M : ℕ ↦
      PeriodicLipschitz.toPeriodicContinuousL
        (piecewiseLinearL (zero_lt_one : (0 : ℝ) < 1) (M + 1) (Nat.succ_pos M) sqrtArc))
      atTop (𝓝 sqrtArc) :=
  tendsto_toPeriodicContinuousL_piecewiseLinearL zero_lt_one sqrtArc

/-- Exact Lipschitz constant of the `M = 2` piecewise-linear interpolant of `sqrtArc`: the tent
function of height `1 / 2` on `[0, 1]` has `lipConst = 1`. -/
theorem lipConst_piecewiseLinearL_two_sqrtArc :
    (piecewiseLinearL (zero_lt_one : (0 : ℝ) < 1) 2 (by norm_num) sqrtArc).lipConst = 1 := by
  have h2 : (0 : ℕ) < 2 := by norm_num
  have h0 : sqrtArc (gridNode zero_lt_one 2 h2 0) = 0 := by simp [sqrtArc_apply]
  have h1 : sqrtArc (gridNode zero_lt_one 2 h2 1) = 1 / 2 := by
    rw [sqrtArc_apply, gridNode_val]
    have hsq : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 := by ring
    have hval : ((1 : Fin 3) : ℝ) * 1 / (2 : ℕ) = 1 / 2 := by norm_num
    rw [hval, hsq, Real.sqrt_sq (by norm_num)]
  have h2n : sqrtArc (gridNode zero_lt_one 2 h2 (Fin.last 2)) = 0 := by simp [sqrtArc_apply]
  refine le_antisymm ?_ ?_
  · refine lipConst_piecewiseLinearL_le_of_forall_cell zero_lt_one 2 h2 sqrtArc zero_le_one
        fun j ↦ ?_
    fin_cases j
    · change (2 : ℝ) / 1 * ‖sqrtArc (gridNode zero_lt_one 2 h2 1) -
        sqrtArc (gridNode zero_lt_one 2 h2 0)‖ ≤ 1
      rw [h0, h1]; norm_num
    · change (2 : ℝ) / 1 * ‖sqrtArc (gridNode zero_lt_one 2 h2 (Fin.last 2)) -
        sqrtArc (gridNode zero_lt_one 2 h2 1)‖ ≤ 1
      rw [h1, h2n]; norm_num
  · have hlip := (piecewiseLinearL zero_lt_one 2 h2 sqrtArc).norm_sub_le_lipConst
      (gridNode zero_lt_one 2 h2 1) (gridNode zero_lt_one 2 h2 0)
    rw [piecewiseLinearL_gridNode, piecewiseLinearL_gridNode, h1, h0, gridNode_val, gridNode_val]
      at hlip
    norm_num at hlip; linarith

/-- The `1`-periodic cosine wave `t ↦ cos (2π t)` in `PeriodicContinuous 1 ℝ`. -/
def cosWave : PeriodicContinuous 1 ℝ where
  toContinuousMap := ⟨fun t ↦ Real.cos (2 * Real.pi * (t : ℝ)), by fun_prop⟩
  endpoint_eq' _ := by simp [Real.cos_two_pi]

@[simp]
theorem cosWave_apply (t : Icc (0 : ℝ) 1) :
    cosWave t = Real.cos (2 * Real.pi * (t : ℝ)) := rfl

/-- The supremum norm of `cosWave` on `[0, 1]` is `1`. -/
theorem norm_cosWave : ‖cosWave‖ = 1 := by
  refine le_antisymm ((norm_le_iff zero_le_one).mpr fun t ↦ ?_) ?_
  · rw [cosWave_apply, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  · have h0 := cosWave.norm_apply_le ⟨0, le_rfl, zero_le_one⟩
    simpa [cosWave_apply] using h0

/-- Sharpness witness for `lipConst_piecewiseLinearL_le`: for `cosWave` on `[0, 1]` with `M = 2`,
the bound `lipConst ≤ (2 * M / T) * ‖u‖` is attained with exact equality `4`. -/
theorem lipConst_piecewiseLinearL_two_cosWave :
    (piecewiseLinearL (zero_lt_one : (0 : ℝ) < 1) 2 (by norm_num) cosWave).lipConst =
      (2 * (2 : ℝ) / 1) * ‖cosWave‖ := by
  have h2 : (0 : ℕ) < 2 := by norm_num
  refine le_antisymm (lipConst_piecewiseLinearL_le zero_lt_one 2 h2 cosWave) ?_
  have hlip := (piecewiseLinearL zero_lt_one 2 h2 cosWave).norm_sub_le_lipConst
    (gridNode zero_lt_one 2 h2 1) (gridNode zero_lt_one 2 h2 0)
  rw [piecewiseLinearL_gridNode, piecewiseLinearL_gridNode, cosWave_apply, cosWave_apply,
    gridNode_val, gridNode_val] at hlip
  have hcos1 : Real.cos (2 * Real.pi * (((1 : Fin 3) : ℝ) * 1 / (2 : ℕ))) = -1 := by
    rw [show 2 * Real.pi * (((1 : Fin 3) : ℝ) * 1 / (2 : ℕ)) = Real.pi by norm_num; ring,
      Real.cos_pi]
  have hcos0 : Real.cos (2 * Real.pi * (((0 : Fin 3) : ℝ) * 1 / (2 : ℕ))) = 1 := by
    rw [show 2 * Real.pi * (((0 : Fin 3) : ℝ) * 1 / (2 : ℕ)) = 0 by norm_num, Real.cos_zero]
  rw [hcos1, hcos0] at hlip; norm_num at hlip; rw [norm_cosWave]; linarith

/-- Non-vacuous Lusternik–Schnirelmann category transfer witness: on the open set
`U = {u | ∀ t, u t ≠ 0}` of nowhere-vanishing `1`-periodic loops in `ℝ²`, the circle of unit
constant loops `K = constL '' S¹` transfers via `piecewiseLinearL` to a compact subset `K'` of
`toPeriodicContinuousL ⁻¹' U` with both open and closed LS category counts at least `2`. -/
theorem two_le_closedLsCategoryCount_piecewiseLinearL_sphere :
    let E := EuclideanSpace ℝ (Fin 2)
    let U : Set (PeriodicContinuous 1 E) := {u | ∀ t : Icc (0 : ℝ) 1, u t ≠ 0}
    let K : Set (PeriodicContinuous 1 E) :=
      PeriodicContinuous.constL '' Metric.sphere (0 : E) 1
    IsOpen U ∧ IsCompact K ∧ K ⊆ U ∧
      ∃ (M : ℕ) (hM : 0 < M),
        (2 : ℕ∞) ≤ lsCategoryCount
          (PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U)
          ((Subtype.val :
              (PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U) → PeriodicLipschitz 1 E) ⁻¹'
            (piecewiseLinearL (zero_lt_one : (0 : ℝ) < 1) M hM '' K)) ∧
        (2 : ℕ∞) ≤ closedLsCategoryCount
          (PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U)
          ((Subtype.val :
              (PeriodicLipschitz.toPeriodicContinuousL ⁻¹' U) → PeriodicLipschitz 1 E) ⁻¹'
            (piecewiseLinearL (zero_lt_one : (0 : ℝ) < 1) M hM '' K)) := by
  intro E U K
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro u hu
    obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := Icc (0 : ℝ) 1))
      (continuous_norm.comp u.toContinuousMap.continuous).continuousOn
    refine ⟨‖u t₀‖, norm_pos_iff.mpr (hu t₀), fun v hv t hvt ↦ ?_⟩
    have hvu : ‖v t - u t‖ < ‖u t₀‖ :=
      ((v - u).norm_apply_le t).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hv)
    have hmin : ‖u t₀‖ ≤ ‖u t‖ := ht₀ (mem_univ t)
    rw [hvt, zero_sub, norm_neg] at hvu; linarith
  have hK_comp : IsCompact K := (isCompact_sphere (0 : E) 1).image constL.continuous
  have hKU : K ⊆ U := by
    rintro _ ⟨ξ, hξ, rfl⟩ t
    have h1 : ‖ξ‖ = 1 := by simpa [Metric.mem_sphere] using hξ
    exact norm_ne_zero_iff.mp (by rw [constL_apply, h1]; norm_num)
  have htwo_cl : (2 : ℕ∞) ≤
      closedLsCategoryCount U ((Subtype.val : U → PeriodicContinuous 1 E) ⁻¹' K) := by
    let t0 : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    let g : C(Metric.sphere (0 : E) 1, U) :=
      ⟨fun ξ ↦ ⟨constL ξ.1, hKU ⟨ξ.1, ξ.2, rfl⟩⟩,
        (constL.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let ev0 : C(U, E) :=
      ⟨fun u ↦ u.1 t0,
        (continuous_eval_const (F := C(Icc (0 : ℝ) 1, E)) t0).comp
          (isometry_toContinuousMap.continuous.comp continuous_subtype_val)⟩
    let r : C(U, Metric.sphere (0 : E) 1) :=
      ⟨fun u ↦ ⟨‖ev0 u‖⁻¹ • ev0 u, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (u.2 t0))⟩,
        Continuous.subtype_mk
          (((continuous_norm.comp ev0.continuous).inv₀
            fun u ↦ norm_ne_zero_iff.mpr (u.2 t0)).smul ev0.continuous)
          fun u ↦ by
            rw [Metric.mem_sphere, dist_zero_right]
            change ‖‖ev0 u‖⁻¹ • ev0 u‖ = 1
            rw [norm_smul, norm_inv, norm_norm]
            exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (u.2 t0))⟩
    have hrg : (r.comp g).Homotopic (ContinuousMap.id (Metric.sphere (0 : E) 1)) := by
      have hid : r.comp g = ContinuousMap.id (Metric.sphere (0 : E) 1) := by
        ext ξ; have h1 : ‖ξ.1‖ = 1 := by simp
        simp [r, g, ev0, h1]
      exact hid ▸ Homotopic.refl _
    calc (2 : ℕ∞) = closedLsCategoryCount (Metric.sphere (0 : E) 1) univ :=
          (closedLsCategoryCount_univ_sphere (E := E)).symm
      _ ≤ closedLsCategoryCount U ((Subtype.val : U → PeriodicContinuous 1 E) ⁻¹' K) :=
          closedLsCategoryCount_le_of_mapsTo g r hrg fun ξ _ ↦ ⟨ξ.1, ξ.2, rfl⟩
  have htwo_ls : (2 : ℕ∞) ≤
      lsCategoryCount U ((Subtype.val : U → PeriodicContinuous 1 E) ⁻¹' K) := by
    have hU_anr := isAbsoluteNeighborhoodRetractForMetrizable_open hU_open
    rw [← hU_anr.closedLsCategoryCount_eq_lsCategoryCount
      (isCompact_preimage_subtypeVal hK_comp hKU)]
    exact htwo_cl
  obtain ⟨M, hM, -, -, -, hls, hcl⟩ :=
    exists_compact_piecewiseLinearL_lsCategoryCount_le zero_lt_one hU_open hK_comp hKU
  exact ⟨hU_open, hK_comp, hKU, M, hM, htwo_ls.trans hls, htwo_cl.trans hcl⟩

end PeriodicContinuous

end Witnesses

end TauCeti
