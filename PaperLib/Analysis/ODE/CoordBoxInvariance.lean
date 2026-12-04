module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc

import PaperLib.Analysis.ODE.Compartmental
import PaperLib.Analysis.ODE.NagumoViability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Coordinate-Box Geometry, Clamping Retractions, and ODE Forward Invariance

This module develops coordinate-box geometry (`ODE.coordBox`), `1`-Lipschitz coordinatewise
clamping retractions (`ODE.clampCoordBox`), Bouligand tangent-cone membership, small-step forward
Euler invariance, continuous-time box-excess Lyapunov energy invariance, global existence, and
uniqueness on closed coordinate boxes for autonomous ODEs `x'(t) = v (x t)` on `ι → ℝ`, together
with planar non-vacuity and boundary-inwardness sharpness witnesses.

## Main declarations

- `ODE.coordBox`, `ODE.coordBox_def`, `ODE.mem_coordBox`, `ODE.coordBox_eq_univ_pi`,
  `ODE.isClosed_coordBox`, `ODE.isCompact_coordBox`, `ODE.convex_coordBox`,
  `ODE.nonempty_coordBox_iff`, `ODE.zero_mem_coordBox`, `ODE.update_mem_coordBox`.
- `ODE.clampCoordBox`, `ODE.clampCoordBox_def`, `ODE.clampCoordBox_apply`,
  `ODE.clampCoordBox_mem`, `ODE.clampCoordBox_eq_self`,
  `ODE.clampCoordBox_apply_eq_left_of_le`, `ODE.clampCoordBox_apply_eq_right_of_le`,
  `ODE.lipschitzWith_one_clampCoordBox`, `ODE.continuous_clampCoordBox`.
- `ODE.mem_tangentConeAt_coordBox_of_inward`,
  `ODE.add_smul_mem_coordBox_of_lipschitzOnWith_of_inward_of_mem_Ioc`,
  `ODE.add_smul_mem_coordBox_of_lipschitzOnWith_of_inward`.
- `ODE.mem_coordBox_of_clamped_inward`, `ODE.mem_coordBox_of_inward`,
  `ODE.mem_coordBox_of_inward_of_locallyLipschitz`, `ODE.exists_global_sol_coordBox`,
  `ODE.exists_global_sol_coordBox_of_locallyLipschitz`, `ODE.eqOn_Ici_of_sol_coordBox`.
- `ODE.exists_global_sol_coordBox_fin_two_witness`, `ODE.coordBox_inward_sharp_fin_two`.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace ODE

/-! ## Coordinate Boxes and Coordinatewise Clamping Retractions -/

section CoordBox

/-- The closed coordinate box `{x : ι → ℝ | ∀ i, l i ≤ x i ∧ x i ≤ u i}`. -/
@[expose] def coordBox {ι : Type*} (l u : ι → ℝ) : Set (ι → ℝ) := {x | ∀ i, l i ≤ x i ∧ x i ≤ u i}

/-- Defining equality for `ODE.coordBox`. -/
theorem coordBox_def {ι : Type*} (l u : ι → ℝ) :
    coordBox l u = {x : ι → ℝ | ∀ i, l i ≤ x i ∧ x i ≤ u i} := rfl

/-- Coordinatewise membership characterization for `ODE.coordBox l u`. -/
@[simp, grind =] theorem mem_coordBox {ι : Type*} {l u x : ι → ℝ} :
    x ∈ coordBox l u ↔ ∀ i, l i ≤ x i ∧ x i ≤ u i := Iff.rfl

/-- `ODE.coordBox l u` as a `Set.pi` product of closed intervals `Set.Icc (l i) (u i)`. -/
theorem coordBox_eq_univ_pi {ι : Type*} (l u : ι → ℝ) :
    coordBox l u = Set.univ.pi fun i ↦ Set.Icc (l i) (u i) := by
  ext x; simp [mem_coordBox, Set.mem_Icc, Pi.le_def, forall_and]

/-- Every coordinate box `ODE.coordBox l u` is closed in the product topology on `ι → ℝ`. -/
theorem isClosed_coordBox {ι : Type*} (l u : ι → ℝ) : IsClosed (coordBox l u) := by
  rw [coordBox_eq_univ_pi]; exact isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- Every coordinate box `ODE.coordBox l u` is compact in the product topology on `ι → ℝ`. -/
theorem isCompact_coordBox {ι : Type*} (l u : ι → ℝ) : IsCompact (coordBox l u) := by
  rw [coordBox_eq_univ_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every coordinate box `ODE.coordBox l u` is convex. -/
theorem convex_coordBox {ι : Type*} (l u : ι → ℝ) : Convex ℝ (coordBox l u) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (l i) (u i) (hx i) (hy i) ha hb hab

/-- `ODE.coordBox l u` is nonempty if and only if `l i ≤ u i` for all `i`. -/
theorem nonempty_coordBox_iff {ι : Type*} {l u : ι → ℝ} :
    (coordBox l u).Nonempty ↔ ∀ i, l i ≤ u i :=
  ⟨fun ⟨_, hx⟩ i ↦ (hx i).1.trans (hx i).2, fun hlu ↦ ⟨l, fun i ↦ ⟨le_rfl, hlu i⟩⟩⟩

/-- When `∀ i, 0 ≤ B i`, the origin lies in `ODE.coordBox 0 B`. -/
theorem zero_mem_coordBox {ι : Type*} {B : ι → ℝ} (hB : ∀ i, 0 ≤ B i) :
    (0 : ι → ℝ) ∈ coordBox 0 B := fun i ↦ ⟨le_rfl, hB i⟩

/-- Updating a single coordinate inside `[l i, u i]` preserves membership in `ODE.coordBox l u`. -/
theorem update_mem_coordBox {ι : Type*} [DecidableEq ι] {l u x : ι → ℝ}
    (hx : x ∈ coordBox l u) (i : ι) {r : ℝ} (hr : r ∈ Set.Icc (l i) (u i)) :
    Function.update x i r ∈ coordBox l u := fun j ↦ by
  by_cases hj : j = i
  · subst hj; simpa [Function.update_self] using hr
  · simpa [Function.update_of_ne hj] using hx j

/-- Coordinatewise clamping retraction onto `ODE.coordBox l u`. -/
noncomputable def clampCoordBox {ι : Type*} (l u : ι → ℝ) (hlu : ∀ i, l i ≤ u i) (x : ι → ℝ) :
    ι → ℝ := fun i ↦ Set.projIcc (l i) (u i) (hlu i) (x i)

/-- Defining equality for `ODE.clampCoordBox`. -/
theorem clampCoordBox_def {ι : Type*} (l u : ι → ℝ) (hlu : ∀ i, l i ≤ u i) (x : ι → ℝ) :
    clampCoordBox l u hlu x = fun i ↦ (Set.projIcc (l i) (u i) (hlu i) (x i) : ℝ) := by rfl

/-- Coordinatewise evaluation formula for `ODE.clampCoordBox l u hlu x`. -/
@[simp, grind =] theorem clampCoordBox_apply {ι : Type*} (l u : ι → ℝ) (hlu : ∀ i, l i ≤ u i)
    (x : ι → ℝ) (i : ι) : clampCoordBox l u hlu x i = Set.projIcc (l i) (u i) (hlu i) (x i) := by
  rfl

/-- The clamped point `ODE.clampCoordBox l u hlu x` always belongs to `ODE.coordBox l u`. -/
theorem clampCoordBox_mem {ι : Type*} (l u : ι → ℝ) (hlu : ∀ i, l i ≤ u i) (x : ι → ℝ) :
    clampCoordBox l u hlu x ∈ coordBox l u := fun i ↦ (Set.projIcc (l i) (u i) (hlu i) (x i)).2

/-- `ODE.clampCoordBox l u hlu` fixes every point of `ODE.coordBox l u`. -/
theorem clampCoordBox_eq_self {ι : Type*} (l u : ι → ℝ) (hlu : ∀ i, l i ≤ u i)
    {x : ι → ℝ} (hx : x ∈ coordBox l u) :
    clampCoordBox l u hlu x = x := by
  ext i; rw [clampCoordBox_apply]
  exact congrArg Subtype.val (Set.projIcc_of_mem (hlu i) (hx i))

/-- Whenever `x i ≤ l i`, the `i`-th coordinate of `ODE.clampCoordBox l u hlu x` equals `l i`. -/
theorem clampCoordBox_apply_eq_left_of_le {ι : Type*} (l u : ι → ℝ) (hlu : ∀ i, l i ≤ u i)
    {x : ι → ℝ} {i : ι} (hxi : x i ≤ l i) :
    clampCoordBox l u hlu x i = l i := by
  rw [clampCoordBox_apply]; exact congrArg Subtype.val (Set.projIcc_of_le_left (hlu i) hxi)

/-- Whenever `u i ≤ x i`, the `i`-th coordinate of `ODE.clampCoordBox l u hlu x` equals `u i`. -/
theorem clampCoordBox_apply_eq_right_of_le {ι : Type*} (l u : ι → ℝ) (hlu : ∀ i, l i ≤ u i)
    {x : ι → ℝ} {i : ι} (hxi : u i ≤ x i) :
    clampCoordBox l u hlu x i = u i := by
  rw [clampCoordBox_apply]; exact congrArg Subtype.val (Set.projIcc_of_right_le (hlu i) hxi)

/-- Coordinatewise clamping `ODE.clampCoordBox l u hlu` is `1`-Lipschitz on `ι → ℝ`. -/
theorem lipschitzWith_one_clampCoordBox {ι : Type*} [Fintype ι] (l u : ι → ℝ)
    (hlu : ∀ i, l i ≤ u i) :
    LipschitzWith 1 (clampCoordBox l u hlu) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  have h1 := (LipschitzWith.projIcc (hlu i)).dist_le_mul (x i) (y i)
  rw [NNReal.coe_one, one_mul] at h1
  rw [clampCoordBox_apply, clampCoordBox_apply, ← Subtype.dist_eq]
  exact h1.trans (dist_le_pi_dist x y i)

/-- Coordinatewise clamping `ODE.clampCoordBox l u hlu` is continuous in the product topology. -/
theorem continuous_clampCoordBox {ι : Type*} (l u : ι → ℝ) (hlu : ∀ i, l i ≤ u i) :
    Continuous (clampCoordBox l u hlu) :=
  continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_projIcc.comp (continuous_apply i))

end CoordBox

/-! ## Bouligand Tangent Cone and Euler Step Invariance -/

section TangentAndEuler

/-- Any inward-pointing vector at `x ∈ coordBox l u` belongs to the Bouligand tangent cone
`tangentConeAt ℝ≥0 (coordBox l u) x`. -/
theorem mem_tangentConeAt_coordBox_of_inward {ι : Type*} [Finite ι] {l u : ι → ℝ}
    {x w : ι → ℝ} (hx : x ∈ coordBox l u)
    (hinw : ∀ i, (x i = l i → 0 ≤ w i) ∧ (x i = u i → w i ≤ 0)) :
    w ∈ tangentConeAt ℝ≥0 (coordBox l u) x := by
  cases nonempty_fintype ι
  have hcoord : ∀ i : ι, ∃ h₀ > (0 : ℝ), ∀ h : ℝ, 0 < h → h ≤ h₀ →
      l i ≤ x i + h * w i ∧ x i + h * w i ≤ u i := fun i ↦ by
    obtain ⟨hlx, hxu⟩ := hx i
    rcases eq_or_lt_of_le hlx with hxl | hxl <;> rcases eq_or_lt_of_le hxu with hxu' | hxu'
    · have hw0 : w i = 0 := le_antisymm ((hinw i).2 hxu') ((hinw i).1 hxl.symm)
      exact ⟨1, zero_lt_one, fun _ _ _ ↦ by rw [hw0, mul_zero, add_zero]; exact ⟨hlx, hxu⟩⟩
    · refine ⟨(u i - x i) / (|w i| + 1), div_pos (sub_pos.mpr hxu') (by positivity),
        fun h hh0 hhle ↦ ?_⟩
      have hmul : h * w i ≤ u i - x i :=
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
          hh0.le).trans ((le_div_iff₀ (by positivity)).mp hhle)
      exact ⟨by linarith [mul_nonneg hh0.le ((hinw i).1 hxl.symm)], by linarith⟩
    · refine ⟨(x i - l i) / (|w i| + 1), div_pos (sub_pos.mpr hxl) (by positivity),
        fun h hh0 hhle ↦ ?_⟩
      have h1 : -(|w i| + 1) ≤ w i := by linarith [neg_le_abs (w i)]
      have h2 : h * (-(|w i| + 1)) ≤ h * w i := mul_le_mul_of_nonneg_left h1 hh0.le
      have h3 : h * (|w i| + 1) ≤ x i - l i := (le_div_iff₀ (by positivity)).mp hhle
      exact ⟨by linarith, by linarith [mul_nonpos_of_nonneg_of_nonpos hh0.le ((hinw i).2 hxu')]⟩
    · set m : ℝ := min (x i - l i) (u i - x i)
      refine ⟨m / (|w i| + 1), div_pos (lt_min (sub_pos.mpr hxl) (sub_pos.mpr hxu'))
        (by positivity), fun h hh0 hhle ↦ ?_⟩
      have habs : |h * w i| ≤ m := by
        rw [abs_mul, abs_of_pos hh0]
        exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hh0.le).trans
          ((le_div_iff₀ (by positivity)).mp hhle)
      exact ⟨by linarith [(abs_le.mp habs).1, min_le_left (x i - l i) (u i - x i)],
        by linarith [(abs_le.mp habs).2, min_le_right (x i - l i) (u i - x i)]⟩
  choose hi hpos hmem using hcoord
  obtain ⟨h₀, hh₀_pos, hh₀_le⟩ : ∃ h₀ > (0 : ℝ), ∀ i, h₀ ≤ hi i := by
    rcases isEmpty_or_nonempty ι with hEmpty | _
    · exact ⟨1, zero_lt_one, fun i ↦ hEmpty.elim i⟩
    · let hMin : ℝ≥0 := Finset.univ.inf' Finset.univ_nonempty fun i ↦ ⟨hi i, (hpos i).le⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        fun i ↦ (⟨hi i, (hpos i).le⟩ : ℝ≥0)
      have hMin_eq : (hMin : ℝ) = hi i₀ := congrArg Subtype.val hi₀
      exact ⟨(hMin : ℝ), hMin_eq.symm ▸ hpos i₀,
        fun i ↦ Finset.inf'_le (f := fun j ↦ (⟨hi j, (hpos j).le⟩ : ℝ≥0)) (Finset.mem_univ i)⟩
  rw [mem_tangentConeAt_nnreal_iff_seq]
  refine ⟨fun k ↦ h₀ / (k + 1 : ℝ), fun k ↦ x + (h₀ / (k + 1 : ℝ)) • w,
    fun k ↦ by positivity, ?_, fun k i ↦ hmem i _ (by positivity)
      ((div_le_self hh₀_pos.le (by linarith)).trans (hh₀_le i)), ?_⟩
  · have hlim := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul h₀
    rw [mul_zero] at hlim
    simpa only [one_div, div_eq_mul_inv, one_mul] using hlim
  · have hconst : (fun k : ℕ ↦ (h₀ / (k + 1 : ℝ))⁻¹ • ((x + (h₀ / (k + 1 : ℝ)) • w) - x)) =
        fun _ ↦ w := funext fun k ↦ by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [hconst]; exact tendsto_const_nhds

/-- Explicit small-step forward Euler invariance on `ODE.coordBox l u`: if `v` is `L`-Lipschitz on
`coordBox l u` and inward-pointing on its faces, then `x + h • v x ∈ coordBox l u` for every
`h ∈ Set.Ioc 0 (1 / (L + 1))` and every `x ∈ coordBox l u`. -/
theorem add_smul_mem_coordBox_of_lipschitzOnWith_of_inward_of_mem_Ioc
    {ι : Type*} [Fintype ι] {l u : ι → ℝ} {L : ℝ≥0}
    {v : (ι → ℝ) → (ι → ℝ)} (hv_lip : LipschitzOnWith L v (coordBox l u))
    (hv_inward : ∀ x ∈ coordBox l u, ∀ i, (x i = l i → 0 ≤ v x i) ∧ (x i = u i → v x i ≤ 0))
    {h : ℝ} (hh : h ∈ Set.Ioc 0 (1 / ((L : ℝ) + 1))) {x : ι → ℝ} (hx : x ∈ coordBox l u) :
    x + h • v x ∈ coordBox l u := by
  classical
  intro i
  have hh_pos : 0 < h := hh.1
  have h1m : 0 ≤ 1 - h * (L : ℝ) := sub_nonneg.mpr <| by
    have h1 : h * ((L : ℝ) + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hh.2
    nlinarith [L.2]
  let xLow : ι → ℝ := Function.update x i (l i)
  have hxLow_mem : xLow ∈ coordBox l u := update_mem_coordBox hx i ⟨le_rfl, (hx i).1.trans (hx i).2⟩
  have hvLow_nn : 0 ≤ v xLow i := (hv_inward xLow hxLow_mem i).1 (Function.update_self i (l i) x)
  have hdistLow : dist x xLow ≤ x i - l i := by
    rw [dist_pi_le_iff (sub_nonneg.mpr (hx i).1)]; intro j; by_cases hj : j = i
    · subst hj; simp [xLow, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hx j).1)]
    · simp [xLow, hj, sub_nonneg.mpr (hx i).1]
  have hdiffLow : v xLow i - v x i ≤ (L : ℝ) * (x i - l i) :=
    ((le_abs_self _).trans (by rw [abs_sub_comm, ← Real.dist_eq]; exact dist_le_pi_dist _ _ i))
      |>.trans ((hv_lip.dist_le_mul x hx xLow hxLow_mem).trans
        (mul_le_mul_of_nonneg_left hdistLow L.2))
  let xHigh : ι → ℝ := Function.update x i (u i)
  have hxHigh_mem : xHigh ∈ coordBox l u :=
    update_mem_coordBox hx i ⟨(hx i).1.trans (hx i).2, le_rfl⟩
  have hvHigh_np : v xHigh i ≤ 0 :=
    (hv_inward xHigh hxHigh_mem i).2 (Function.update_self i (u i) x)
  have hdistHigh : dist x xHigh ≤ u i - x i := by
    rw [dist_pi_le_iff (sub_nonneg.mpr (hx i).2)]; intro j; by_cases hj : j = i
    · subst hj; simp [xHigh, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hx j).2)]
    · simp [xHigh, hj, sub_nonneg.mpr (hx i).2]
  have hdiffHigh : v x i - v xHigh i ≤ (L : ℝ) * (u i - x i) :=
    ((le_abs_self _).trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ i)).trans
      ((hv_lip.dist_le_mul x hx xHigh hxHigh_mem).trans
        (mul_le_mul_of_nonneg_left hdistHigh L.2))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by linarith [mul_nonneg h1m (sub_nonneg.mpr (hx i).1),
      mul_le_mul_of_nonneg_left hdiffLow hh_pos.le, mul_nonneg hh_pos.le hvLow_nn],
    by linarith [mul_nonneg h1m (sub_nonneg.mpr (hx i).2),
      mul_le_mul_of_nonneg_left hdiffHigh hh_pos.le,
      mul_nonpos_of_nonneg_of_nonpos hh_pos.le hvHigh_np]⟩

/-- Small-step forward Euler invariance on `ODE.coordBox l u`: if `v` is `L`-Lipschitz on
`coordBox l u` and inward-pointing on its faces, then there exists `h₀ > 0` such that
`x + h • v x ∈ coordBox l u` for all `h ∈ Set.Ioc 0 h₀` and all `x ∈ coordBox l u`. -/
theorem add_smul_mem_coordBox_of_lipschitzOnWith_of_inward
    {ι : Type*} [Fintype ι] {l u : ι → ℝ} {L : ℝ≥0}
    {v : (ι → ℝ) → (ι → ℝ)} (hv_lip : LipschitzOnWith L v (coordBox l u))
    (hv_inward : ∀ x ∈ coordBox l u, ∀ i, (x i = l i → 0 ≤ v x i) ∧ (x i = u i → v x i ≤ 0)) :
    ∃ h₀ > (0 : ℝ), ∀ h ∈ Set.Ioc 0 h₀, ∀ x ∈ coordBox l u, x + h • v x ∈ coordBox l u :=
  ⟨1 / ((L : ℝ) + 1), by positivity, fun _ hh _ hx ↦
    add_smul_mem_coordBox_of_lipschitzOnWith_of_inward_of_mem_Ioc hv_lip hv_inward hh hx⟩

end TangentAndEuler

/-! ## Coordinate-Box Forward Invariance and Global Existence -/

section BoxInvariance

private theorem hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq h_ev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]; exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev

private lemma sub_projIcc_eq_sub_min {a b : ℝ} (hab : a ≤ b) (r : ℝ) :
    r - (Set.projIcc a b hab r : ℝ) = min (r - a) 0 - min (b - r) 0 := by
  rcases le_total r a with hra | har
  · rw [Set.projIcc_of_le_left hab hra, min_eq_left (sub_nonpos.mpr hra),
      min_eq_right (sub_nonneg.mpr (hra.trans hab)), sub_zero]
  · rcases le_total r b with hrb | hbr
    · rw [Set.projIcc_of_mem hab ⟨har, hrb⟩, sub_self, min_eq_right (sub_nonneg.mpr har),
        min_eq_right (sub_nonneg.mpr hrb), sub_zero]
    · rw [Set.projIcc_of_right_le hab hbr, min_eq_right (sub_nonneg.mpr (hab.trans hbr)),
        min_eq_left (sub_nonpos.mpr hbr), zero_sub, neg_sub]

private lemma sub_projIcc_sq_eq {a b : ℝ} (hab : a ≤ b) (r : ℝ) :
    (r - (Set.projIcc a b hab r : ℝ)) ^ 2 = (min (r - a) 0) ^ 2 + (min (b - r) 0) ^ 2 := by
  rw [sub_projIcc_eq_sub_min hab r]
  rcases le_total r a with hra | har
  · rw [min_eq_right (sub_nonneg.mpr (hra.trans hab))]; ring
  · rw [min_eq_right (sub_nonneg.mpr har)]; ring

private lemma norm_sq_le_sum_sq {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    ‖u‖ ^ 2 ≤ ∑ i, (u i) ^ 2 := by
  have hnorm : ‖u‖ ≤ Real.sqrt (∑ i, (u i) ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]; intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i))
  exact (sq_le_sq₀ (norm_nonneg u) (Real.sqrt_nonneg _) |>.mpr hnorm).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)))

/-- **Box-excess energy invariance estimate**: if `x` is continuous on `Icc a b`, differentiable on
`Ioo a b` with derivative `f t`, starts in `coordBox l u`, and `f t` is within
`L * ‖x t - clampCoordBox l u hlu (x t)‖` of a vector `g t` satisfying the inward boundary
condition at the clamped point `clampCoordBox l u hlu (x t)`, then `x t ∈ coordBox l u` for all
`t ∈ Icc a b`. -/
theorem mem_coordBox_of_clamped_inward {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    (hlu : ∀ i, l i ≤ u i) {a b : ℝ} {L : ℝ≥0} {x f g : ℝ → (ι → ℝ)}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (f t) t)
    (hxa : x a ∈ coordBox l u)
    (hfg_lip : ∀ t ∈ Ioo a b, ‖f t - g t‖ ≤ (L : ℝ) * ‖x t - clampCoordBox l u hlu (x t)‖)
    (hg_inward : ∀ t ∈ Ioo a b, ∀ i,
      (clampCoordBox l u hlu (x t) i = l i → 0 ≤ g t i) ∧
      (clampCoordBox l u hlu (x t) i = u i → g t i ≤ 0)) :
    ∀ t ∈ Icc a b, x t ∈ coordBox l u := by
  let E : ℝ → ℝ := fun t ↦ ∑ i, ((min (x t i - l i) 0) ^ 2 + (min (u i - x t i) 0) ^ 2)
  have hE_cont : ContinuousOn E (Icc a b) := by
    have hcoord (i : ι) : ContinuousOn (fun t ↦ x t i) (Icc a b) :=
      (continuous_apply i).continuousOn.comp hx_cont (mapsTo_univ _ _)
    have hterm (i : ι) :
        ContinuousOn (fun t ↦ (min (x t i - l i) 0) ^ 2 + (min (u i - x t i) 0) ^ 2) (Icc a b) := by
      have hi := hcoord i; fun_prop
    change ContinuousOn
      (fun t ↦ ∑ i : ι, ((min (x t i - l i) 0) ^ 2 + (min (u i - x t i) 0) ^ 2)) (Icc a b)
    fun_prop
  have hE_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt E (2 * ∑ i, (min (x t i - l i) 0 - min (u i - x t i) 0) * f t i) t := by
    intro t ht
    have hsum : HasDerivAt E
        (∑ i, 2 * (min (x t i - l i) 0 - min (u i - x t i) 0) * f t i) t :=
      HasDerivAt.fun_sum fun i _ ↦ by
        have hxi : HasDerivAt (fun s ↦ x s i) (f t i) t := (hasDerivAt_pi.mp (hx_deriv t ht)) i
        have h1 := (hasDerivAt_sq_min_zero (x t i - l i)).comp t
          (hxi.fun_sub (hasDerivAt_const t (l i)))
        have h2 := (hasDerivAt_sq_min_zero (u i - x t i)).comp t
          ((hasDerivAt_const t (u i)).fun_sub hxi)
        convert h1.fun_add h2 using 1
        · rfl
        · ring
    simpa only [Finset.mul_sum, mul_assoc] using hsum
  have hE_a : E a = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [min_eq_right (sub_nonneg.mpr (hxa i).1), min_eq_right (sub_nonneg.mpr (hxa i).2),
      zero_pow two_ne_zero, add_zero]
  have hE_ineq : ∀ t ∈ Ioo a b, deriv E t ≤ (2 * (Fintype.card ι : ℝ) * (L : ℝ)) * E t := by
    intro t ht
    rw [(hE_deriv t ht).deriv]
    let z : ι → ℝ := clampCoordBox l u hlu (x t)
    have hdiff_apply (i : ι) : (x t - z) i = min (x t i - l i) 0 - min (u i - x t i) 0 := by
      change x t i - clampCoordBox l u hlu (x t) i = _
      rw [clampCoordBox_apply]; exact sub_projIcc_eq_sub_min (hlu i) (x t i)
    have hnorm_sq : ‖x t - z‖ ^ 2 ≤ E t := by
      refine (norm_sq_le_sum_sq (x t - z)).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      change (x t i - clampCoordBox l u hlu (x t) i) ^ 2 = _
      rw [clampCoordBox_apply]; exact sub_projIcc_sq_eq (hlu i) (x t i)
    have hterm_le (i : ι) :
        (min (x t i - l i) 0 - min (u i - x t i) 0) * f t i ≤ (L : ℝ) * ‖x t - z‖ ^ 2 := by
      have hinw_nonpos : (min (x t i - l i) 0 - min (u i - x t i) 0) * g t i ≤ 0 := by
        rcases lt_or_ge (x t i) (l i) with hlt | hge
        · rw [← hdiff_apply i]
          have hzi : z i = l i := clampCoordBox_apply_eq_left_of_le l u hlu hlt.le
          have hneg : (x t - z) i < 0 := by change x t i - z i < 0; linarith
          exact mul_nonpos_of_nonpos_of_nonneg hneg.le ((hg_inward t ht i).1 hzi)
        · rcases le_or_gt (x t i) (u i) with hle | hgt
          · rw [← hdiff_apply i]
            change (x t i - z i) * g t i ≤ 0
            have hzi : z i = x t i := by
              change clampCoordBox l u hlu (x t) i = x t i
              rw [clampCoordBox_apply]
              exact congrArg Subtype.val (Set.projIcc_of_mem (hlu i) ⟨hge, hle⟩)
            rw [hzi, sub_self, zero_mul]
          · rw [← hdiff_apply i]
            have hzi : z i = u i := clampCoordBox_apply_eq_right_of_le l u hlu hgt.le
            have hpos : 0 < (x t - z) i := by change 0 < x t i - z i; linarith
            exact mul_nonpos_of_nonneg_of_nonpos hpos.le ((hg_inward t ht i).2 hzi)
      have hlip_i : (x t - z) i * (f t - g t) i ≤ (L : ℝ) * ‖x t - z‖ ^ 2 := calc
        (x t - z) i * (f t - g t) i
            ≤ |(x t - z) i| * |(f t - g t) i| := le_abs_self _ |>.trans_eq (abs_mul _ _)
        _ ≤ ‖x t - z‖ * ‖f t - g t‖ :=
            mul_le_mul (norm_le_pi_norm (x t - z) i) (norm_le_pi_norm (f t - g t) i)
              (abs_nonneg _) (norm_nonneg _)
        _ ≤ ‖x t - z‖ * ((L : ℝ) * ‖x t - z‖) :=
            mul_le_mul_of_nonneg_left (hfg_lip t ht) (norm_nonneg _)
        _ = (L : ℝ) * ‖x t - z‖ ^ 2 := by ring
      have hsplit : (min (x t i - l i) 0 - min (u i - x t i) 0) * f t i =
          (min (x t i - l i) 0 - min (u i - x t i) 0) * g t i + (x t - z) i * (f t - g t) i := by
        rw [← hdiff_apply i]; simp only [Pi.sub_apply]; ring
      linarith
    have hsum_le : ∑ i, (min (x t i - l i) 0 - min (u i - x t i) 0) * f t i ≤
        (Fintype.card ι : ℝ) * (L : ℝ) * E t := calc
      ∑ i, (min (x t i - l i) 0 - min (u i - x t i) 0) * f t i
          ≤ ∑ _i : ι, (L : ℝ) * ‖x t - z‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (Fintype.card ι : ℝ) * (L : ℝ) * ‖x t - z‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (Fintype.card ι : ℝ) * (L : ℝ) * E t :=
          mul_le_mul_of_nonneg_left hnorm_sq (mul_nonneg (Nat.cast_nonneg _) L.2)
    linarith
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE_a
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hE_ineq
  intro t ht i
  have hsum_i : (min (x t i - l i) 0) ^ 2 + (min (u i - x t i) 0) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _)).mp (hE_zero ht) i (Finset.mem_univ i)
  have hsq1 : (min (x t i - l i) 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (min (x t i - l i) 0), sq_nonneg (min (u i - x t i) 0)]
  have hsq2 : (min (u i - x t i) 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (min (x t i - l i) 0), sq_nonneg (min (u i - x t i) 0)]
  exact ⟨sub_nonneg.mp (min_eq_right_iff.mp (sq_eq_zero_iff.mp hsq1)),
    sub_nonneg.mp (min_eq_right_iff.mp (sq_eq_zero_iff.mp hsq2))⟩

/-- **Forward invariance of `ODE.coordBox l u`** for locally Lipschitz autonomous ODEs on an
open neighborhood `Ω ⊇ coordBox l u`: if `v` is locally Lipschitz on `Ω` and points inward on all
faces of `coordBox l u`, then every continuous solution on `Icc a b` starting in `coordBox l u`
remains in `coordBox l u` for all `t ∈ Icc a b`. -/
theorem mem_coordBox_of_inward {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    {Ω : Set (ι → ℝ)} (hΩ : IsOpen Ω) (hbox : coordBox l u ⊆ Ω)
    {v : (ι → ℝ) → (ι → ℝ)} (hv_lip : LocallyLipschitzOn Ω v)
    (hv_inward : ∀ x ∈ coordBox l u, ∀ i, (x i = l i → 0 ≤ v x i) ∧ (x i = u i → v x i ≤ 0))
    {a b : ℝ} {x : ℝ → (ι → ℝ)}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (v (x t)) t)
    (hxa : x a ∈ coordBox l u) :
    ∀ t ∈ Icc a b, x t ∈ coordBox l u := by
  intro t ht
  have hlu : ∀ i, l i ≤ u i := fun i ↦ (hxa i).1.trans (hxa i).2
  obtain ⟨M, hM_comp, hboxM, hMΩ⟩ := exists_compact_between (isCompact_coordBox l u) hΩ hbox
  obtain ⟨K, hKv⟩ := (hv_lip.mono hMΩ).exists_lipschitzOnWith_of_compact hM_comp
  let S : Set ℝ := Icc a t ∩ x ⁻¹' coordBox l u
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, ht.1⟩, hxa⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    (hx_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc (isClosed_coordBox l u)
  set tStar : ℝ := sSup S
  have htStar_mem : tStar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have htStar_eq : tStar = t := by
    by_contra hne
    have htStar_lt : tStar < t := lt_of_le_of_ne htStar_mem.1.2 hne
    have hx_nhds : x ⁻¹' interior M ∈ 𝓝[Icc a b] tStar :=
      (hx_cont tStar ⟨htStar_mem.1.1, htStar_mem.1.2.trans ht.2⟩).preimage_mem_nhdsWithin
        (isOpen_interior.mem_nhds (hboxM htStar_mem.2))
    obtain ⟨δ₀, hδ₀, hδ₀_mem⟩ := Metric.mem_nhdsWithin_iff.mp hx_nhds
    let tEnd : ℝ := min t (tStar + δ₀ / 2)
    have htStar_lt_end : tStar < tEnd := lt_min htStar_lt (by linarith)
    have hIcc_sub : Icc tStar tEnd ⊆ Icc a b :=
      Icc_subset_Icc htStar_mem.1.1 ((min_le_left _ _).trans ht.2)
    have hIcc_M : ∀ s ∈ Icc tStar tEnd, x s ∈ M := fun s hs ↦ by
      have hdist : s ∈ Metric.ball tStar δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, min_le_right t (tStar + δ₀ / 2)]
      exact interior_subset (hδ₀_mem ⟨hdist, hIcc_sub hs⟩)
    have htEnd_box : x tEnd ∈ coordBox l u := by
      refine mem_coordBox_of_clamped_inward hlu (hx_cont.mono hIcc_sub)
        (fun s hs ↦ hx_deriv s ⟨htStar_mem.1.1.trans_lt hs.1,
          hs.2.trans_le ((min_le_left _ _).trans ht.2)⟩)
        htStar_mem.2 (f := fun s ↦ v (x s)) (g := fun s ↦ v (clampCoordBox l u hlu (x s)))
        (L := K) (fun s hs ↦ ?_)
        (fun s _ i ↦ hv_inward _ (clampCoordBox_mem l u hlu (x s)) i)
        tEnd ⟨htStar_lt_end.le, le_rfl⟩
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hKv.dist_le_mul (x s) (hIcc_M s (Ioo_subset_Icc_self hs))
        (clampCoordBox l u hlu (x s)) (interior_subset (hboxM (clampCoordBox_mem l u hlu (x s))))
    linarith [le_csSup hS_bdd
      (⟨⟨htStar_mem.1.1.trans htStar_lt_end.le, min_le_left _ _⟩, htEnd_box⟩ : tEnd ∈ S)]
  exact htStar_eq ▸ htStar_mem.2

/-- **Forward invariance of `ODE.coordBox l u`** for globally locally Lipschitz autonomous ODEs
`x' = v (x t)`. -/
theorem mem_coordBox_of_inward_of_locallyLipschitz {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    {v : (ι → ℝ) → (ι → ℝ)} (hv_lip : LocallyLipschitz v)
    (hv_inward : ∀ x ∈ coordBox l u, ∀ i, (x i = l i → 0 ≤ v x i) ∧ (x i = u i → v x i ≤ 0))
    {a b : ℝ} {x : ℝ → (ι → ℝ)}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (v (x t)) t)
    (hxa : x a ∈ coordBox l u) :
    ∀ t ∈ Icc a b, x t ∈ coordBox l u :=
  mem_coordBox_of_inward isOpen_univ (subset_univ _) hv_lip.locallyLipschitzOn
    hv_inward hx_cont hx_deriv hxa

/-- **Global existence and forward invariance on `ODE.coordBox l u`** for autonomous ODEs
`x' = v (x t)` that are Lipschitz on `coordBox l u` and inward-pointing on all faces. -/
theorem exists_global_sol_coordBox {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    {K : ℝ≥0} {v : (ι → ℝ) → (ι → ℝ)} (hv_lip : LipschitzOnWith K v (coordBox l u))
    (hv_inward : ∀ x ∈ coordBox l u, ∀ i, (x i = l i → 0 ≤ v x i) ∧ (x i = u i → v x i ≤ 0))
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ coordBox l u) :
    ∃ x : ℝ → (ι → ℝ),
      x 0 = x₀ ∧ ∀ t : ℝ, 0 ≤ t → x t ∈ coordBox l u ∧ HasDerivAt x (v (x t)) t := by
  have hlu : ∀ i, l i ≤ u i := fun i ↦ (hx₀ i).1.trans (hx₀ i).2
  let vClamp : (ι → ℝ) → (ι → ℝ) := fun x ↦ v (clampCoordBox l u hlu x)
  have hvClamp_lip : LipschitzWith K vClamp := LipschitzWith.of_dist_le_mul fun x y ↦
    (hv_lip.dist_le_mul _ (clampCoordBox_mem l u hlu x) _
      (clampCoordBox_mem l u hlu y)).trans <| mul_le_mul_of_nonneg_left
        (by simpa only [NNReal.coe_one, one_mul] using
          (lipschitzWith_one_clampCoordBox l u hlu).dist_le_mul x y) K.2
  let x : ℝ → (ι → ℝ) := globalSolution vClamp hvClamp_lip x₀
  have hx0 : x 0 = x₀ := globalSolution_zero vClamp hvClamp_lip x₀
  have hx_deriv : ∀ t, HasDerivAt x (vClamp (x t)) t :=
    hasDerivAt_globalSolution vClamp hvClamp_lip x₀
  have hx_box : ∀ t ≥ 0, x t ∈ coordBox l u := fun t ht ↦
    mem_coordBox_of_clamped_inward hlu (a := 0) (b := t) (L := 0)
      (fun s _ ↦ (hx_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hx_deriv s) (hx0 ▸ hx₀) (fun s _ ↦ by dsimp only [vClamp]; simp)
      (fun s _ i ↦ hv_inward _ (clampCoordBox_mem l u hlu (x s)) i) t ⟨ht, le_rfl⟩
  refine ⟨x, hx0, fun t ht ↦ ⟨hx_box t ht, ?_⟩⟩
  have hvc : vClamp (x t) = v (x t) := by
    dsimp only [vClamp]; rw [clampCoordBox_eq_self l u hlu (hx_box t ht)]
  exact hvc ▸ hx_deriv t

/-- **Global existence and forward invariance on `ODE.coordBox l u`** for autonomous ODEs
`x' = v (x t)` that are locally Lipschitz on `coordBox l u` and inward-pointing on all faces. -/
theorem exists_global_sol_coordBox_of_locallyLipschitz {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    {v : (ι → ℝ) → (ι → ℝ)} (hv_lip : LocallyLipschitzOn (coordBox l u) v)
    (hv_inward : ∀ x ∈ coordBox l u, ∀ i, (x i = l i → 0 ≤ v x i) ∧ (x i = u i → v x i ≤ 0))
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ coordBox l u) :
    ∃ x : ℝ → (ι → ℝ),
      x 0 = x₀ ∧ ∀ t : ℝ, 0 ≤ t → x t ∈ coordBox l u ∧ HasDerivAt x (v (x t)) t := by
  obtain ⟨K, hKv⟩ := hv_lip.exists_lipschitzOnWith_of_compact (isCompact_coordBox l u)
  exact exists_global_sol_coordBox hKv hv_inward hx₀

/-- **Uniqueness on `[0, ∞)` inside `ODE.coordBox l u`**: any two continuous curves starting at the
same point, staying in `coordBox l u` for `t ≥ 0`, and solving `x'(t) = v (x t)` on `(0, ∞)` agree
for all `t ≥ 0` whenever `v` is Lipschitz on `coordBox l u`. -/
theorem eqOn_Ici_of_sol_coordBox {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    {K : ℝ≥0} {v : (ι → ℝ) → (ι → ℝ)} (hv_lip : LipschitzOnWith K v (coordBox l u))
    {x y : ℝ → (ι → ℝ)} (hx_cont : ContinuousOn x (Ici 0)) (hy_cont : ContinuousOn y (Ici 0))
    (hxy0 : x 0 = y 0)
    (hx_box : ∀ t ≥ 0, x t ∈ coordBox l u) (hy_box : ∀ t ≥ 0, y t ∈ coordBox l u)
    (hx_deriv : ∀ t > 0, HasDerivAt x (v (x t)) t)
    (hy_deriv : ∀ t > 0, HasDerivAt y (v (y t)) t) :
    EqOn x y (Ici 0) := by
  intro t ht
  have hgr := norm_sol_sub_le_of_perturbed (v₁ := fun _ z ↦ v z) (v₂ := fun _ z ↦ v z)
    (s := fun _ ↦ coordBox l u) (a := 0) (b := t) (L := K) (δ := 0)
    (hx_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hx_deriv s hs.1) (fun s hs ↦ hx_box s hs.1.le)
    (hy_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hy_deriv s hs.1) (fun s hs ↦ hy_box s hs.1.le)
    (fun _ _ z₁ hz₁ z₂ hz₂ ↦ hv_lip.norm_sub_le hz₁ hz₂) (fun _ _ ↦ by simp) t ⟨ht, le_rfl⟩
  rw [hxy0, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

end BoxInvariance

/-! ## Non-Vacuity and Sharpness Witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- Non-vacuity witness on `Fin 2 → ℝ`: `v x = ![1 - 2 * x 0, x 0 - x 1]` is locally Lipschitz and
inward-pointing on `ODE.coordBox 0 (fun _ ↦ 1)`, admitting global forward-invariant solutions. -/
theorem exists_global_sol_coordBox_fin_two_witness :
    let B : Fin 2 → ℝ := fun _ ↦ 1
    let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![1 - 2 * x 0, x 0 - x 1]
    ∀ x₀ ∈ coordBox 0 B, ∃ x : ℝ → (Fin 2 → ℝ),
      x 0 = x₀ ∧ ∀ t : ℝ, 0 ≤ t → x t ∈ coordBox 0 B ∧ HasDerivAt x (v (x t)) t := by
  intro B v x₀ hx₀
  have hv_smooth : ContDiff ℝ 1 v := by
    rw [contDiff_pi]; intro i; fin_cases i
    · change ContDiff ℝ 1 fun x : Fin 2 → ℝ ↦ 1 - 2 * x 0; fun_prop
    · change ContDiff ℝ 1 fun x : Fin 2 → ℝ ↦ x 0 - x 1; fun_prop
  refine exists_global_sol_coordBox_of_locallyLipschitz
    hv_smooth.locallyLipschitz.locallyLipschitzOn ?_ hx₀
  intro x hx i
  have hx0_lo : 0 ≤ x 0 := (hx 0).1
  have hx0_hi : x 0 ≤ 1 := (hx 0).2
  fin_cases i <;> refine ⟨fun hx0 ↦ ?_, fun hx1 ↦ ?_⟩
  · have : x 0 = 0 := hx0; change 0 ≤ 1 - 2 * x 0; linarith
  · have : x 0 = 1 := hx1; change 1 - 2 * x 0 ≤ 0; linarith
  · have : x 1 = 0 := hx0; change 0 ≤ x 0 - x 1; linarith
  · have : x 1 = 1 := hx1; change x 0 - x 1 ≤ 0; linarith

/-- Sharpness witness: dropping the inward-pointing boundary condition breaks forward invariance of
`ODE.coordBox 0 (fun _ ↦ 1)` even for a constant (`0`-Lipschitz) vector field. -/
theorem coordBox_inward_sharp_fin_two :
    let B : Fin 2 → ℝ := fun _ ↦ 1
    let v : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![-1, 0]
    let x : ℝ → (Fin 2 → ℝ) := fun t ↦ ![1 - t, 1 / 2]
    LipschitzWith 0 v ∧ x 0 ∈ coordBox 0 B ∧ (∀ t, HasDerivAt x (v (x t)) t) ∧
      x 2 ∉ coordBox 0 B := by
  intro B v x
  refine ⟨LipschitzWith.const ![-1, 0], fun i ↦ by fin_cases i <;> norm_num [x, B],
    fun t ↦ ?_, fun h ↦ by have h0 : (0 : ℝ) ≤ x 2 0 := (h 0).1; norm_num [x] at h0⟩
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · change HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  · exact hasDerivAt_const t (1 / 2 : ℝ)

end Witnesses
end ODE
