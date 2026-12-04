module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Open Cubes, Smooth Cutoffs, Tail Spaces, and Nonlocal Jump Isoperimetry

Foundational geometric and measure-theoretic infrastructure on `EuclideanSpace ℝ (Fin n)` for
nonlocal porous medium and fast diffusion equations: open coordinate `ℓ^∞`-cubes, exterior and
near-diagonal fractional power integrals, smooth spatial cube and temporal cutoffs, nonlocal tail
spaces and functionals with geometric annulus telescoping bounds, and the nonlocal De Giorgi
isoperimetric jump inequality.

## Main declarations

* `PaperLib.PDE.openCube`: open coordinate `ℓ^∞`-cube centered at `x₀` with half-sidelength `ρ`.
* `PaperLib.PDE.smoothCubeCutoff`, `PaperLib.PDE.smoothTimeCutoff`: smooth spatial cube and
  temporal cutoff functions with explicit Lipschitz and derivative bounds.
* `PaperLib.PDE.MemTailSpace`, `PaperLib.PDE.MemParabolicTailSpace`: spatial and parabolic nonlocal
  tail spaces on `EuclideanSpace ℝ (Fin n)`.
* `PaperLib.PDE.nonlocalTailPow`, `PaperLib.PDE.nonlocalTail`: space-time nonlocal tail
  functionals.
* `PaperLib.PDE.exists_nonlocalTailPow_geometric_telescoping`: geometric annulus telescoping bound
  for `nonlocalTailPow` across dyadic/geometric cube scales and levels.
* `PaperLib.PDE.mul_measure_openCube_le_lintegral_jump`,
  `PaperLib.PDE.mul_volume_real_openCube_le_jump`: nonlocal De Giorgi isoperimetric jump
  inequality.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Real Topology

/-! ### Part 1: Open Cubes in `EuclideanSpace ℝ (Fin n)` -/

section OpenCube

/-- Open coordinate `ℓ^∞`-cube `K_ρ(x₀)` in `EuclideanSpace ℝ (Fin n)` centered at `x₀` with
half-sidelength `ρ` (empty when `ρ ≤ 0`). -/
def openCube {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | 0 < ρ ∧ ∀ i : Fin n, |x.ofLp i - x₀.ofLp i| < ρ}

/-- Definitional expansion of `openCube`. -/
theorem openCube_def {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    openCube x₀ ρ = {x | 0 < ρ ∧ ∀ i : Fin n, |x.ofLp i - x₀.ofLp i| < ρ} := by
  rfl

@[grind =]
theorem mem_openCube_iff {n : ℕ} {x₀ x : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} :
    x ∈ openCube x₀ ρ ↔ 0 < ρ ∧ ∀ i : Fin n, |x.ofLp i - x₀.ofLp i| < ρ := by
  rfl

private theorem openCube_eq_preimage_ball {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    openCube x₀ ρ = WithLp.ofLp ⁻¹' Metric.ball x₀.ofLp ρ := by
  ext x
  rcases le_or_gt ρ 0 with hρ | hρ
  · simp [openCube_def, hρ.not_gt, Metric.ball_eq_empty.2 hρ]
  · simp [openCube_def, hρ, Metric.mem_ball, dist_pi_lt_iff hρ, Real.dist_eq]

@[simp]
theorem openCube_eq_empty_of_nonpos {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : ρ ≤ 0) :
    openCube x₀ ρ = ∅ := by
  rw [openCube_eq_preimage_ball, Metric.ball_eq_empty.2 hρ, preimage_empty]

/-- Every `openCube x₀ ρ` is an open subset of `EuclideanSpace ℝ (Fin n)`. -/
theorem isOpen_openCube {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    IsOpen (openCube x₀ ρ) := by
  rw [openCube_eq_preimage_ball]
  exact Metric.isOpen_ball.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))

/-- Every `openCube x₀ ρ` is Lebesgue measurable. -/
theorem measurableSet_openCube {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    MeasurableSet (openCube x₀ ρ) :=
  (isOpen_openCube x₀ ρ).measurableSet

/-- Every `openCube x₀ ρ` is convex. -/
theorem convex_openCube {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    Convex ℝ (openCube x₀ ρ) := by
  rw [openCube_eq_preimage_ball]
  exact (convex_ball x₀.ofLp ρ).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

/-- Monotonicity of `openCube` in the half-sidelength `ρ`. -/
theorem openCube_mono {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {r ρ : ℝ} (h : r ≤ ρ) :
    openCube x₀ r ⊆ openCube x₀ ρ :=
  fun _ ⟨hr, hx⟩ ↦ ⟨hr.trans_le h, fun i ↦ (hx i).trans_le h⟩

/-- The center `x₀` belongs to `openCube x₀ ρ` whenever `0 < ρ`. -/
theorem center_mem_openCube {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    x₀ ∈ openCube x₀ ρ :=
  ⟨hρ, fun _ ↦ by simp [hρ]⟩

/-- `openCube x₀ ρ` is nonempty whenever `0 < ρ`. -/
theorem openCube_nonempty {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    (openCube x₀ ρ).Nonempty :=
  ⟨x₀, center_mem_openCube x₀ hρ⟩

@[simp]
theorem openCube_nonempty_iff {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ} :
    (openCube x₀ ρ).Nonempty ↔ 0 < ρ :=
  ⟨fun ⟨_, hx⟩ ↦ hx.1, openCube_nonempty x₀⟩

/-- Translation equivariance of `openCube`: translating points by `v` shifts the center by `v`. -/
theorem openCube_translate {n : ℕ} (x₀ v : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    (· + v) '' openCube x₀ ρ = openCube (x₀ + v) ρ := by
  ext y
  constructor
  · rintro ⟨x, ⟨hρ, hx⟩, rfl⟩
    exact ⟨hρ, fun i ↦ by simpa [PiLp.add_apply, add_sub_add_right_eq_sub] using hx i⟩
  · rintro ⟨hρ, hy⟩
    refine ⟨y - v, ⟨hρ, fun i ↦ ?_⟩, sub_add_cancel y v⟩
    have hi := hy i
    rw [PiLp.sub_apply, sub_right_comm]
    simpa only [PiLp.add_apply, ← sub_sub] using hi

/-- Positive homothety scaling of `openCube` centered at the origin. -/
theorem openCube_smul {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {a : ℝ} (ha : 0 < a) (ρ : ℝ) :
    (a • ·) '' openCube x₀ ρ = openCube (a • x₀) (a * ρ) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hρ, hx⟩, rfl⟩
    refine ⟨mul_pos ha hρ, fun i ↦ ?_⟩
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_pos ha]
    exact mul_lt_mul_of_pos_left (hx i) ha
  · rintro ⟨haρ, hy⟩
    refine ⟨a⁻¹ • y, ⟨pos_of_mul_pos_right haρ ha.le, fun i ↦ ?_⟩, smul_inv_smul₀ ha.ne' y⟩
    have hi := hy i
    rw [PiLp.smul_apply, smul_eq_mul] at hi ⊢
    have hsub : a⁻¹ * y.ofLp i - x₀.ofLp i = a⁻¹ * (y.ofLp i - a * x₀.ofLp i) := by
      field_simp [ha.ne']
    rwa [hsub, abs_mul, abs_of_pos (inv_pos.2 ha), inv_mul_lt_iff₀ ha]

/-- Every `openCube x₀ ρ` is contained in `closedBall x₀ (Real.sqrt n * ρ)`. -/
theorem openCube_subset_closedBall {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    openCube x₀ ρ ⊆ Metric.closedBall x₀ (Real.sqrt n * ρ) := by
  intro x ⟨hρ, hx⟩
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) hρ.le, ?_⟩
  calc ∑ i : Fin n, ‖x.ofLp i - x₀.ofLp i‖ ^ 2
      ≤ ∑ _i : Fin n, ρ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i).le 2
    _ = (Real.sqrt n * ρ) ^ 2 := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Every `openCube x₀ ρ` is bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_openCube {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    Bornology.IsBounded (openCube x₀ ρ) :=
  isBounded_closedBall.subset (openCube_subset_closedBall x₀ ρ)

/-- The Euclidean ball `ball x₀ ρ` is contained in `openCube x₀ ρ`. -/
theorem ball_subset_openCube {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    Metric.ball x₀ ρ ⊆ openCube x₀ ρ := by
  intro x hx
  refine ⟨pos_of_mem_ball hx, fun i ↦ ?_⟩
  have hi := PiLp.norm_apply_le (x - x₀) i
  rw [PiLp.sub_apply, Real.norm_eq_abs] at hi
  exact hi.trans_lt (by simpa only [dist_eq_norm] using Metric.mem_ball.1 hx)

/-- In positive dimension `n ≥ 1`, `openCube x₀ ρ` is contained in `ball x₀ (Real.sqrt n * ρ)`. -/
theorem openCube_subset_ball {n : ℕ} [NeZero n] (x₀ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    openCube x₀ ρ ⊆ Metric.ball x₀ (Real.sqrt n * ρ) := by
  intro x ⟨hρ, hx⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  refine (Real.sqrt_lt' (mul_pos (Real.sqrt_pos.2 hn) hρ)).2 ?_
  calc ∑ i : Fin n, ‖x.ofLp i - x₀.ofLp i‖ ^ 2
      < ∑ _i : Fin n, ρ ^ 2 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
        rw [Real.norm_eq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg (x.ofLp i - x₀.ofLp i), hx i]) (hx i)
    _ = (Real.sqrt n * ρ) ^ 2 := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Exact Lebesgue volume of `openCube x₀ ρ` in `ℝ≥0∞` for `0 ≤ ρ` (when `n ≥ 1`). -/
theorem volume_openCube {n : ℕ} [NeZero n] (x₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (openCube x₀ ρ) = ENNReal.ofReal ((2 * ρ) ^ n) := by
  rcases hρ.eq_or_lt with rfl | hρpos
  · simp [zero_pow (NeZero.ne n)]
  · rw [openCube_eq_preimage_ball,
      (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage measurableSet_ball.nullMeasurableSet,
      Real.volume_pi_ball x₀.ofLp hρpos, Fintype.card_fin]

/-- Exact Lebesgue volume of `openCube x₀ ρ` for `0 < ρ` in every dimension `n : ℕ`. -/
theorem volume_openCube_of_pos {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (openCube x₀ ρ) = ENNReal.ofReal ((2 * ρ) ^ n) := by
  rw [openCube_eq_preimage_ball,
    (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage measurableSet_ball.nullMeasurableSet,
    Real.volume_pi_ball x₀.ofLp hρ, Fintype.card_fin]

/-- Exact real Lebesgue volume `volume.real (openCube x₀ ρ) = (2 * ρ) ^ n` for `n ≥ 1` and
`0 ≤ ρ`. -/
theorem volume_real_openCube {n : ℕ} [NeZero n] (x₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) : volume.real (openCube x₀ ρ) = (2 * ρ) ^ n := by
  rw [Measure.real, volume_openCube x₀ hρ, ENNReal.toReal_ofReal (by positivity)]

/-- Outside `openCube x₀ ρ`, the Euclidean distance to `x₀` is at least `ρ`. -/
theorem le_norm_sub_of_notMem_openCube {n : ℕ} {x₀ y : EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ} (hy : y ∉ openCube x₀ ρ) : ρ ≤ ‖y - x₀‖ := by
  by_contra hlt
  push Not at hlt
  exact hy (ball_subset_openCube x₀ ρ (by rwa [Metric.mem_ball, dist_eq_norm]))

/-- Support-separation ratio between `x ∈ openCube x₀ r` and `y ∉ openCube x₀ ρ` for `n ≥ 1` and
`0 < r < ρ`: `((ρ - r) / (2 * Real.sqrt n * ρ)) * ‖y - x₀‖ ≤ ‖x - y‖`. -/
theorem mul_norm_sub_le_norm_sub_of_mem_openCube_of_notMem {n : ℕ} [NeZero n]
    {x₀ x y : EuclideanSpace ℝ (Fin n)} {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hx : x ∈ openCube x₀ r) (hy : y ∉ openCube x₀ ρ) :
    ((ρ - r) / (2 * Real.sqrt n * ρ)) * ‖y - x₀‖ ≤ ‖x - y‖ := by
  have hρ : 0 < ρ := hr.trans hrρ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hsqrt_ge_one : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.2 (NeZero.pos n) : (1 : ℝ) ≤ n)
  have hden_pos : 0 < 2 * Real.sqrt n * ρ := by positivity
  have hgap : ρ - r ≤ ‖x - y‖ := by
    rw [mem_openCube_iff] at hy
    push Not at hy
    obtain ⟨i, hi⟩ := hy hρ
    have hxi : |x.ofLp i - x₀.ofLp i| < r := hx.2 i
    have htri : |y.ofLp i - x₀.ofLp i| ≤ |x.ofLp i - x₀.ofLp i| + |x.ofLp i - y.ofLp i| := by
      calc |y.ofLp i - x₀.ofLp i|
          = |(x.ofLp i - x₀.ofLp i) - (x.ofLp i - y.ofLp i)| := by ring_nf
        _ ≤ |x.ofLp i - x₀.ofLp i| + |x.ofLp i - y.ofLp i| := abs_sub _ _
    have hle_norm : |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
    linarith
  rcases le_or_gt ‖y - x₀‖ (2 * Real.sqrt n * ρ) with hnear | hfar
  · calc ((ρ - r) / (2 * Real.sqrt n * ρ)) * ‖y - x₀‖
        ≤ ((ρ - r) / (2 * Real.sqrt n * ρ)) * (2 * Real.sqrt n * ρ) :=
          mul_le_mul_of_nonneg_left hnear (div_nonneg (sub_nonneg.2 hrρ.le) hden_pos.le)
      _ = ρ - r := div_mul_cancel₀ _ hden_pos.ne'
      _ ≤ ‖x - y‖ := hgap
  · have hx_norm : ‖x - x₀‖ < Real.sqrt n * r := by
      simpa only [Metric.mem_ball, dist_eq_norm] using openCube_subset_ball x₀ r hx
    have htri : ‖y - x₀‖ - ‖x - x₀‖ ≤ ‖x - y‖ := by
      have h1 := norm_add_le (x - x₀) (y - x)
      rw [sub_add_sub_cancel', norm_sub_rev y x] at h1
      linarith
    have hhalf : (1 / 2 : ℝ) * ‖y - x₀‖ ≤ ‖x - y‖ := by
      have hx_le : ‖x - x₀‖ ≤ (1 / 2 : ℝ) * ‖y - x₀‖ := by
        calc ‖x - x₀‖ ≤ Real.sqrt n * r := hx_norm.le
          _ ≤ Real.sqrt n * ρ := mul_le_mul_of_nonneg_left hrρ.le hsqrt_pos.le
          _ = (1 / 2 : ℝ) * (2 * Real.sqrt n * ρ) := by ring
          _ ≤ (1 / 2 : ℝ) * ‖y - x₀‖ := by linarith
      linarith
    have hcoef_le : (ρ - r) / (2 * Real.sqrt n * ρ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden_pos two_pos]; nlinarith
    exact mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _) |>.trans hhalf

/-- Real volume bound for the cubic annulus `openCube x₀ ρ \ openCube x₀ ((1 - σ) * ρ)`
(`0 < σ < 1`, `0 < ρ`):
`volume.real (openCube x₀ ρ \ openCube x₀ ((1 - σ) * ρ)) ≤ n * σ * volume.real (openCube x₀ ρ)`. -/
theorem volume_real_openCube_diff_le {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hρ : 0 < ρ) :
    volume.real (openCube x₀ ρ \ openCube x₀ ((1 - σ) * ρ)) ≤
      (n : ℝ) * σ * volume.real (openCube x₀ ρ) := by
  rcases eq_zero_or_neZero n with rfl | hn
  · have heq : openCube x₀ ρ \ openCube x₀ ((1 - σ) * ρ) = ∅ := by
      ext x; simp [mem_openCube_iff, hρ, mul_pos (sub_pos.2 hσ₁) hρ]
    simp [heq]
  · have h1σ : 0 < 1 - σ := sub_pos.2 hσ₁
    have hsub_cube : openCube x₀ ((1 - σ) * ρ) ⊆ openCube x₀ ρ := openCube_mono (by nlinarith)
    have hfin : volume (openCube x₀ ((1 - σ) * ρ)) ≠ ⊤ :=
      (isBounded_openCube x₀ ((1 - σ) * ρ)).measure_lt_top.ne
    have hfin_outer : volume (openCube x₀ ρ) ≠ ⊤ := (isBounded_openCube x₀ ρ).measure_lt_top.ne
    have hdiff_vol : volume.real (openCube x₀ ρ \ openCube x₀ ((1 - σ) * ρ)) =
        volume.real (openCube x₀ ρ) - volume.real (openCube x₀ ((1 - σ) * ρ)) := by
      rw [Measure.real, Measure.real, Measure.real,
        measure_sdiff hsub_cube (measurableSet_openCube _ _).nullMeasurableSet hfin,
        ENNReal.toReal_sub_of_le (measure_mono hsub_cube) hfin_outer]
    have hbern : ∀ k : ℕ, 1 - (1 - σ) ^ k ≤ (k : ℝ) * σ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        have hmul : (1 - (1 - σ) ^ k) * (1 - σ) ≤ ((k : ℝ) * σ) * 1 :=
          mul_le_mul ih (by linarith) h1σ.le (by positivity)
        calc 1 - (1 - σ) ^ (k + 1) = (1 - (1 - σ) ^ k) * (1 - σ) + σ := by ring
          _ ≤ ((k : ℝ) * σ) * 1 + σ := by linarith
          _ = ((k : ℝ) + 1) * σ := by ring
    rw [hdiff_vol, volume_real_openCube x₀ hρ.le, volume_real_openCube x₀ (mul_pos h1σ hρ).le]
    have hpow : (2 * ((1 - σ) * ρ)) ^ n = (1 - σ) ^ n * (2 * ρ) ^ n := by
      rw [show 2 * ((1 - σ) * ρ) = (1 - σ) * (2 * ρ) by ring, mul_pow]
    rw [hpow]
    calc (2 * ρ) ^ n - (1 - σ) ^ n * (2 * ρ) ^ n
        = (1 - (1 - σ) ^ n) * (2 * ρ) ^ n := by ring
      _ ≤ ((n : ℝ) * σ) * (2 * ρ) ^ n := mul_le_mul_of_nonneg_right (hbern n) (by positivity)

end OpenCube

/-! ### Part 2: Exterior and Interior Fractional Power Integrals -/

section FractionalPowerIntegrals

private theorem integral_norm_rpow_compl_closedBall_zero {n : ℕ} [NeZero n] {s ρ : ℝ}
    (hs : 0 < s) (hρ : 0 < ρ) :
    ∫ y : EuclideanSpace ℝ (Fin n) in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)ᶜ,
        ‖y‖ ^ (-((n : ℝ) + 2 * s)) =
      ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (Metric.ball 0 1) / (2 * s)) *
        ρ ^ (-(2 * s)) := by
  have hd : 1 ≤ n := NeZero.pos n
  let f : ℝ → ℝ := (Ioi ρ).indicator fun r ↦ r ^ (-((n : ℝ) + 2 * s))
  have hind : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ)ᶜ.indicator
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-((n : ℝ) + 2 * s))) = fun y ↦ f ‖y‖ := by
    ext y; simp [f, Set.indicator, Metric.mem_closedBall, dist_zero_right, not_le]
  rw [← integral_indicator isClosed_closedBall.measurableSet.compl, hind,
    integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n))) f,
    finrank_euclideanSpace_fin]
  have heq : EqOn (fun r : ℝ ↦ r ^ (n - 1) • f r)
      ((Ioi ρ).indicator fun r ↦ r ^ (-1 - 2 * s)) (Ioi (0 : ℝ)) := by
    intro r hr
    by_cases h : ρ < r
    · have hrmem : r ∈ Ioi ρ := h
      simp only [f, indicator_of_mem hrmem, smul_eq_mul]
      rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr]
      congr 1; ring
    · simp [f, h]
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • f r = ρ ^ (-(2 * s)) / (2 * s) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.2 (Ioi_subset_Ioi hρ.le), integral_Ioi_rpow_of_lt (by linarith) hρ,
      show -1 - 2 * s + 1 = -(2 * s) by ring, neg_div_neg_eq]
  rw [hrad]; simp only [nsmul_eq_mul, smul_eq_mul]; ring

private theorem integrableOn_and_integral_norm_sub_rpow_compl_closedBall {n : ℕ} [NeZero n]
    (x₀ : EuclideanSpace ℝ (Fin n)) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ (-((n : ℝ) + 2 * s)))
      (Metric.closedBall x₀ r)ᶜ volume ∧
    ∫ y in (Metric.closedBall x₀ r)ᶜ, ‖y - x₀‖ ^ (-((n : ℝ) + 2 * s)) =
      ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ,
        ‖z‖ ^ (-((n : ℝ) + 2 * s)) := by
  have hint_zero : IntegrableOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (-((n : ℝ) + 2 * s)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hr, finrank_euclideanSpace_fin]
    linarith
  have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) x₀
  have hemb := (MeasurableEquiv.addRight x₀ :
    EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
  have hpre : (fun z : EuclideanSpace ℝ (Fin n) ↦ z + x₀) ⁻¹' (Metric.closedBall x₀ r)ᶜ =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ := by
    ext z; simp [Metric.mem_closedBall, dist_eq_norm]
  refine ⟨?_, ?_⟩
  · rw [← hpres.integrableOn_comp_preimage hemb, hpre]
    exact hint_zero.congr (ae_of_all _ fun z ↦ by simp)
  · rw [← hpres.setIntegral_preimage_emb hemb, hpre]
    exact setIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun z _ ↦ by simp

/-- For `n ≥ 1`, `s > 0`, and `ρ > 0`, `y ↦ ‖y - x₀‖ ^ (-(n + 2s))` is Lebesgue integrable on the
complement `(openCube x₀ ρ)ᶜ`. -/
theorem integrableOn_norm_sub_rpow_compl_openCube {n : ℕ} [NeZero n]
    (x₀ : EuclideanSpace ℝ (Fin n)) {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ (-((n : ℝ) + 2 * s)))
      (openCube x₀ ρ)ᶜ volume := by
  have hsub : (openCube x₀ ρ)ᶜ ⊆ (Metric.closedBall x₀ (ρ / 2))ᶜ :=
    compl_subset_compl.2 fun y hy ↦ ball_subset_openCube x₀ ρ
      (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy).trans_lt (half_lt_self hρ)))
  exact (integrableOn_and_integral_norm_sub_rpow_compl_closedBall x₀ hs (half_pos hρ)).1.mono_set
    hsub

/-- Uniform upper bound on the Bochner exterior fractional power integral over `(openCube x₀ ρ)ᶜ`
(`n ≥ 1`, `s > 0`, `ρ > 0`): there exists `C > 0` depending only on `n` and `s` such that
`∫ y in (openCube x₀ ρ)ᶜ, ‖y - x₀‖ ^ (-(n + 2s)) ≤ C * ρ ^ (-2s)`. -/
theorem exists_setIntegral_norm_sub_rpow_compl_openCube_le (n : ℕ) [NeZero n] {s : ℝ}
    (hs : 0 < s) :
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ}, 0 < ρ →
      ∫ y in (openCube x₀ ρ)ᶜ, ‖y - x₀‖ ^ (-((n : ℝ) + 2 * s)) ≤ C * ρ ^ (-(2 * s)) := by
  let v₁ : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin n))).real
    (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hv₁ : 0 < v₁ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
    (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)).ne
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  let C : ℝ := ((n : ℝ) * v₁ / (2 * s)) * (2 : ℝ) ^ (2 * s)
  refine ⟨C, by positivity, fun x₀ ρ hρ ↦ ?_⟩
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hsub : (openCube x₀ ρ)ᶜ ⊆ (Metric.closedBall x₀ (ρ / 2))ᶜ :=
    compl_subset_compl.2 fun y hy ↦ ball_subset_openCube x₀ ρ
      (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy).trans_lt (half_lt_self hρ)))
  obtain ⟨hint_shift, hshift_eq⟩ :=
    integrableOn_and_integral_norm_sub_rpow_compl_closedBall x₀ hs hρ2
  calc ∫ y in (openCube x₀ ρ)ᶜ, ‖y - x₀‖ ^ (-((n : ℝ) + 2 * s))
      ≤ ∫ y in (Metric.closedBall x₀ (ρ / 2))ᶜ, ‖y - x₀‖ ^ (-((n : ℝ) + 2 * s)) :=
        setIntegral_mono_set hint_shift
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub.eventuallySubset
    _ = ((n : ℝ) * v₁ / (2 * s)) * (ρ / 2) ^ (-(2 * s)) :=
        hshift_eq.trans (integral_norm_rpow_compl_closedBall_zero hs hρ2)
    _ = C * ρ ^ (-(2 * s)) := by
        dsimp only [C]
        rw [Real.div_rpow hρ.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul]; ring

/-- Uniform upper bound on the lower Lebesgue exterior fractional power integral over
`(openCube x₀ ρ)ᶜ` (`n ≥ 1`, `s > 0`, `ρ > 0`). -/
theorem exists_setLIntegral_norm_sub_rpow_compl_openCube_le (n : ℕ) [NeZero n] {s : ℝ}
    (hs : 0 < s) :
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ}, 0 < ρ →
      ∫⁻ y in (openCube x₀ ρ)ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ (-((n : ℝ) + 2 * s))) ≤
        ENNReal.ofReal (C * ρ ^ (-(2 * s))) := by
  obtain ⟨C, hC, hbound⟩ := exists_setIntegral_norm_sub_rpow_compl_openCube_le n hs
  refine ⟨C, hC, fun x₀ ρ hρ ↦ ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_sub_rpow_compl_openCube x₀ hs hρ)
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal (hbound x₀ hρ)

/-- Near-diagonal interior fractional power integrability on `openCube x₀ ρ` for `s < 1`: for every
`x`, `y ↦ ‖x - y‖ ^ (2 - (n + 2s))` is integrable on `openCube x₀ ρ`. -/
theorem integrableOn_norm_sub_rpow_two_sub_openCube {n : ℕ}
    (x₀ x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs₁ : s < 1) (ρ : ℝ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (2 - ((n : ℝ) + 2 * s)))
      (openCube x₀ ρ) volume := by
  obtain ⟨R, hR⟩ := (isBounded_openCube x₀ ρ).subset_ball x
  have hexp : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < 2 - ((n : ℝ) + 2 * s) := by
    rw [finrank_euclideanSpace_fin]; linarith
  exact (TauCeti.integrableOn_norm_sub_rpow_ball hexp x (R := R)).mono_set hR

/-- Uniform near-diagonal interior Bochner integral bound on `openCube x₀ ρ` (`n ≥ 1`,
`0 < s < 1`): there exists `C > 0` depending only on `n` and `s` such that for all `x₀`, `ρ > 0`,
and `x ∈ openCube x₀ ρ`,
`∫ y in openCube x₀ ρ, ‖x - y‖ ^ (2 - (n + 2s)) ≤ C * ρ ^ (2 - 2s)`. -/
theorem exists_setIntegral_norm_sub_rpow_two_sub_openCube_le (n : ℕ) [NeZero n] {s : ℝ}
    (hs₁ : s < 1) :
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ}, 0 < ρ →
      ∀ x ∈ openCube x₀ ρ,
        ∫ y in openCube x₀ ρ, ‖x - y‖ ^ (2 - ((n : ℝ) + 2 * s)) ≤ C * ρ ^ (2 - 2 * s) := by
  let v₁ : ℝ :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 : ℝ))
  have hv₁ : 0 < v₁ := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos).ne'
    (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)).ne
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have h2s : 0 < 2 - 2 * s := by linarith
  let C : ℝ := ((n : ℝ) * v₁ / (2 - 2 * s)) * (2 * Real.sqrt n) ^ (2 - 2 * s)
  have hC_pos : 0 < C := by
    dsimp only [C]
    exact mul_pos (div_pos (mul_pos hn_pos hv₁) h2s)
      (Real.rpow_pos_of_pos (mul_pos two_pos (Real.sqrt_pos.2 hn_pos)) _)
  refine ⟨C, hC_pos, fun x₀ ρ hρ x hx ↦ ?_⟩
  let R : ℝ := 2 * Real.sqrt n * ρ
  have hR_pos : 0 < R := mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hn_pos)) hρ
  have hsub : openCube x₀ ρ ⊆ Metric.ball x R := by
    intro y hy
    have hxB := Metric.mem_ball.1 (openCube_subset_ball x₀ ρ hx)
    have hyB := Metric.mem_ball.1 (openCube_subset_ball x₀ ρ hy)
    rw [Metric.mem_ball]
    calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
      _ = dist y x₀ + dist x x₀ := by rw [dist_comm x₀ x]
      _ < Real.sqrt n * ρ + Real.sqrt n * ρ := add_lt_add hyB hxB
      _ = R := by dsimp only [R]; ring
  have hexp : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < 2 - ((n : ℝ) + 2 * s) := by
    rw [finrank_euclideanSpace_fin]; linarith
  calc ∫ y in openCube x₀ ρ, ‖x - y‖ ^ (2 - ((n : ℝ) + 2 * s))
      ≤ ∫ y in Metric.ball x R, ‖x - y‖ ^ (2 - ((n : ℝ) + 2 * s)) :=
        setIntegral_mono_set (TauCeti.integrableOn_norm_sub_rpow_ball hexp x)
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub.eventuallySubset
    _ = C * ρ ^ (2 - 2 * s) := by
        rw [TauCeti.integral_norm_sub_rpow_ball hexp hR_pos.le x, finrank_euclideanSpace_fin]
        have hsum : (n : ℝ) + (2 - ((n : ℝ) + 2 * s)) = 2 - 2 * s := by ring
        rw [hsum]
        dsimp only [C, R, v₁]
        rw [Real.mul_rpow (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hρ.le]
        ring

/-- Uniform near-diagonal interior lower Lebesgue integral bound on `openCube x₀ ρ` (`n ≥ 1`,
`0 < s < 1`): there exists `C > 0` depending only on `n` and `s` such that for all `x₀`, `ρ > 0`,
and `x ∈ openCube x₀ ρ`, the lower integral of `‖x - y‖ ^ (2 - (n + 2s))` over `openCube x₀ ρ` is
at most `ENNReal.ofReal (C * ρ ^ (2 - 2s))`. -/
theorem exists_setLIntegral_norm_sub_rpow_two_sub_openCube_le (n : ℕ) [NeZero n] {s : ℝ}
    (hs₁ : s < 1) :
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {ρ : ℝ}, 0 < ρ →
      ∀ x ∈ openCube x₀ ρ,
        ∫⁻ y in openCube x₀ ρ, ENNReal.ofReal (‖x - y‖ ^ (2 - ((n : ℝ) + 2 * s))) ≤
          ENNReal.ofReal (C * ρ ^ (2 - 2 * s)) := by
  obtain ⟨C, hC, hbound⟩ := exists_setIntegral_norm_sub_rpow_two_sub_openCube_le n hs₁
  refine ⟨C, hC, fun x₀ ρ hρ x hx ↦ ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_norm_sub_rpow_two_sub_openCube x₀ x hs₁ ρ)
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal (hbound x₀ hρ x hx)

end FractionalPowerIntegrals

/-! ### Part 3: Smooth Cube and Time Cutoffs -/

section SmoothCutoffs

/-- Strictly positive global bound on `‖deriv Real.smoothTransition‖` (`sup + 1`). -/
def smoothTransitionLipConst : ℝ :=
  Classical.choose Real.smoothTransition.exists_forall_norm_deriv_le + 1

private theorem norm_deriv_smoothTransition_le (τ : ℝ) :
    ‖deriv Real.smoothTransition τ‖ ≤ smoothTransitionLipConst := by
  have h := Classical.choose_spec Real.smoothTransition.exists_forall_norm_deriv_le τ
  dsimp only [smoothTransitionLipConst]; linarith

/-- Strict positivity of `smoothTransitionLipConst`. -/
theorem smoothTransitionLipConst_pos : 0 < smoothTransitionLipConst :=
  lt_of_le_of_lt (norm_nonneg _) (lt_of_le_of_lt
    (Classical.choose_spec Real.smoothTransition.exists_forall_norm_deriv_le 0)
    (by dsimp only [smoothTransitionLipConst]; linarith))

private theorem abs_smoothTransition_sub_le (a b : ℝ) :
    |Real.smoothTransition a - Real.smoothTransition b| ≤ smoothTransitionLipConst * |a - b| := by
  have hdiff : ∀ x ∈ (univ : Set ℝ), DifferentiableAt ℝ Real.smoothTransition x :=
    fun x _ ↦ (Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable one_ne_zero x
  have hbound : ∀ x ∈ (univ : Set ℝ), ‖fderiv ℝ Real.smoothTransition x‖ ≤
      smoothTransitionLipConst := fun x _ ↦ by
    rw [← norm_deriv_eq_norm_fderiv]; exact norm_deriv_smoothTransition_le x
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound convex_univ (mem_univ b) (mem_univ a)

/-- Dimension-only Lipschitz constant `16 * (n + 1) * smoothTransitionLipConst` for
`smoothCubeCutoff`. -/
def cubeCutoffLipConst (n : ℕ) : ℝ := 16 * ((n : ℝ) + 1) * smoothTransitionLipConst

/-- Definitional expansion of `cubeCutoffLipConst`. -/
theorem cubeCutoffLipConst_def (n : ℕ) :
    cubeCutoffLipConst n = 16 * ((n : ℝ) + 1) * smoothTransitionLipConst := by rfl

/-- Strict positivity of `cubeCutoffLipConst n` for all `n : ℕ`. -/
theorem cubeCutoffLipConst_pos (n : ℕ) : 0 < cubeCutoffLipConst n := by
  rw [cubeCutoffLipConst_def]; have h := smoothTransitionLipConst_pos; positivity

private def coordPlateau (c r ρ t : ℝ) : ℝ :=
  Real.smoothTransition ((4 * (t - c) + (r + 3 * ρ)) / (ρ - r)) *
    Real.smoothTransition ((4 * (c - t) + (r + 3 * ρ)) / (ρ - r))

private theorem contDiff_coordPlateau (c r ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (coordPlateau c r ρ) :=
  (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const).div_const _)).mul
  (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_const.sub contDiff_id)).add contDiff_const).div_const _))

private theorem coordPlateau_nonneg (c r ρ t : ℝ) : 0 ≤ coordPlateau c r ρ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem coordPlateau_le_one (c r ρ t : ℝ) : coordPlateau c r ρ t ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

private theorem coordPlateau_eq_one_of_abs_le {c r ρ t : ℝ} (hrρ : r < ρ)
    (ht : |t - c| ≤ r) : coordPlateau c r ρ t = 1 := by
  have hden : 0 < ρ - r := sub_pos.2 hrρ
  have habs := abs_le.1 ht
  have h1 : 1 ≤ (4 * (t - c) + (r + 3 * ρ)) / (ρ - r) := (one_le_div hden).2 (by linarith)
  have h2 : 1 ≤ (4 * (c - t) + (r + 3 * ρ)) / (ρ - r) := (one_le_div hden).2 (by linarith)
  simp only [coordPlateau, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2, mul_one]

private theorem coordPlateau_eq_zero_of_le_abs {c r ρ t : ℝ} (hrρ : r < ρ)
    (ht : (r + 3 * ρ) / 4 ≤ |t - c|) : coordPlateau c r ρ t = 0 := by
  have hden : 0 < ρ - r := sub_pos.2 hrρ
  rcases le_abs.1 ht with hpos | hneg
  · have h2 := div_nonpos_of_nonpos_of_nonneg (show 4 * (c - t) + (r + 3 * ρ) ≤ 0 by linarith)
      hden.le
    simp only [coordPlateau, Real.smoothTransition.zero_of_nonpos h2, mul_zero]
  · have h1 := div_nonpos_of_nonpos_of_nonneg (show 4 * (t - c) + (r + 3 * ρ) ≤ 0 by linarith)
      hden.le
    simp only [coordPlateau, Real.smoothTransition.zero_of_nonpos h1, zero_mul]

private theorem abs_coordPlateau_sub_le {c r ρ t s : ℝ} (hrρ : r < ρ) :
    |coordPlateau c r ρ t - coordPlateau c r ρ s| ≤
      (8 * smoothTransitionLipConst / (ρ - r)) * |t - s| := by
  have hden : 0 < ρ - r := sub_pos.2 hrρ
  let L := smoothTransitionLipConst
  set u₁ := (4 * (t - c) + (r + 3 * ρ)) / (ρ - r)
  set v₁ := (4 * (s - c) + (r + 3 * ρ)) / (ρ - r)
  set u₂ := (4 * (c - t) + (r + 3 * ρ)) / (ρ - r)
  set v₂ := (4 * (c - s) + (r + 3 * ρ)) / (ρ - r)
  have hdiff1 : |u₁ - v₁| = (4 / (ρ - r)) * |t - s| := by
    rw [show u₁ - v₁ = (4 / (ρ - r)) * (t - s) by dsimp only [u₁, v₁]; ring, abs_mul,
      abs_of_pos (div_pos (by norm_num) hden)]
  have hdiff2 : |u₂ - v₂| = (4 / (ρ - r)) * |t - s| := by
    rw [show u₂ - v₂ = -(4 / (ρ - r)) * (t - s) by dsimp only [u₂, v₂]; ring, abs_mul, abs_neg,
      abs_of_pos (div_pos (by norm_num) hden)]
  have hb1 := (abs_smoothTransition_sub_le u₁ v₁).trans_eq (by rw [hdiff1])
  have hb2 := (abs_smoothTransition_sub_le u₂ v₂).trans_eq (by rw [hdiff2])
  have hsplit : coordPlateau c r ρ t - coordPlateau c r ρ s =
      (Real.smoothTransition u₁ - Real.smoothTransition v₁) * Real.smoothTransition u₂ +
        Real.smoothTransition v₁ * (Real.smoothTransition u₂ - Real.smoothTransition v₂) := by
    change Real.smoothTransition u₁ * Real.smoothTransition u₂ -
      Real.smoothTransition v₁ * Real.smoothTransition v₂ = _; ring
  calc |coordPlateau c r ρ t - coordPlateau c r ρ s|
      ≤ |(Real.smoothTransition u₁ - Real.smoothTransition v₁) * Real.smoothTransition u₂| +
          |Real.smoothTransition v₁ * (Real.smoothTransition u₂ - Real.smoothTransition v₂)| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ |Real.smoothTransition u₁ - Real.smoothTransition v₁| * 1 +
          1 * |Real.smoothTransition u₂ - Real.smoothTransition v₂| := by
        rw [abs_mul, abs_mul]
        gcongr
        · exact Real.smoothTransition.abs_le_one u₂
        · exact Real.smoothTransition.abs_le_one v₁
    _ ≤ L * ((4 / (ρ - r)) * |t - s|) + L * ((4 / (ρ - r)) * |t - s|) := by linarith
    _ = (8 * L / (ρ - r)) * |t - s| := by ring

/-- Smooth tensor-product cube cutoff `ξ : EuclideanSpace ℝ (Fin n) → ℝ` equal to `1` on
`openCube x₀ r` and compactly supported in `openCube x₀ ((r + ρ) / 2)` (for `0 < r < ρ`). -/
def smoothCubeCutoff {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (r ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, coordPlateau (x₀.ofLp i) r ((r + ρ) / 2) (x.ofLp i)

/-- Definitional expansion of `smoothCubeCutoff` as a product of smooth coordinate plateaus. -/
theorem smoothCubeCutoff_def {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (r ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothCubeCutoff x₀ r ρ x =
      ∏ i : Fin n,
        Real.smoothTransition
          ((4 * (x.ofLp i - x₀.ofLp i) + (r + 3 * ((r + ρ) / 2))) / (((r + ρ) / 2) - r)) *
        Real.smoothTransition
          ((4 * (x₀.ofLp i - x.ofLp i) + (r + 3 * ((r + ρ) / 2))) / (((r + ρ) / 2) - r)) := by
  rfl

/-- `smoothCubeCutoff x₀ r ρ` is `C^∞` smooth on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_smoothCubeCutoff {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (r ρ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothCubeCutoff x₀ r ρ) := by
  unfold smoothCubeCutoff
  refine contDiff_prod fun i _ ↦ (contDiff_coordPlateau _ _ _).comp ?_
  exact (ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).contDiff

/-- Pointwise nonnegativity `0 ≤ smoothCubeCutoff x₀ r ρ x`. -/
theorem smoothCubeCutoff_nonneg {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (r ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ smoothCubeCutoff x₀ r ρ x :=
  Finset.prod_nonneg fun i _ ↦ coordPlateau_nonneg _ _ _ (x.ofLp i)

/-- Pointwise upper bound `smoothCubeCutoff x₀ r ρ x ≤ 1`. -/
theorem smoothCubeCutoff_le_one {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (r ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : smoothCubeCutoff x₀ r ρ x ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ coordPlateau_nonneg _ _ _ (x.ofLp i))
    fun i _ ↦ coordPlateau_le_one _ _ _ (x.ofLp i)

/-- On the inner cube `openCube x₀ r` (`r < ρ`), `smoothCubeCutoff x₀ r ρ` is identically `1`. -/
theorem smoothCubeCutoff_eq_one_of_mem {n : ℕ} {x₀ x : EuclideanSpace ℝ (Fin n)} {r ρ : ℝ}
    (hrρ : r < ρ) (hx : x ∈ openCube x₀ r) : smoothCubeCutoff x₀ r ρ x = 1 :=
  Finset.prod_eq_one fun i _ ↦ coordPlateau_eq_one_of_abs_le (by linarith) (hx.2 i).le

/-- Topological support containment
`tsupport (smoothCubeCutoff x₀ r ρ) ⊆ openCube x₀ ((r + ρ) / 2)` for `0 < r < ρ`. -/
theorem tsupport_smoothCubeCutoff_subset {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    tsupport (smoothCubeCutoff x₀ r ρ) ⊆ openCube x₀ ((r + ρ) / 2) := by
  let ρ₁ : ℝ := (r + ρ) / 2
  let ρ₂ : ℝ := (r + 3 * ρ₁) / 4
  have hmid : r < ρ₁ := by dsimp only [ρ₁]; linarith
  have hρ₁_pos : 0 < ρ₁ := by dsimp only [ρ₁]; linarith
  have hρ₂_lt : ρ₂ < ρ₁ := by dsimp only [ρ₂, ρ₁]; linarith
  let K : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i : Fin n, |x.ofLp i - x₀.ofLp i| ≤ ρ₂}
  have hK_closed : IsClosed K := by
    rw [show K = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ |x.ofLp i - x₀.ofLp i|) ⁻¹'
      Iic ρ₂ by ext x; simp [K]]
    exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (continuous_abs.comp
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))).sub
        continuous_const))
  have hsupp : Function.support (smoothCubeCutoff x₀ r ρ) ⊆ K := fun x hx i ↦ by
    by_contra hlt; push Not at hlt
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) (coordPlateau_eq_zero_of_le_abs hmid hlt.le))
  exact (closure_minimal hsupp hK_closed).trans fun x hx ↦ ⟨hρ₁_pos, fun i ↦ (hx i).trans_lt hρ₂_lt⟩

/-- Vanishing of `smoothCubeCutoff x₀ r ρ` outside `openCube x₀ ((r + ρ) / 2)` (`0 < r < ρ`). -/
theorem smoothCubeCutoff_eq_zero_of_notMem {n : ℕ} {x₀ x : EuclideanSpace ℝ (Fin n)}
    {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hx : x ∉ openCube x₀ ((r + ρ) / 2)) :
    smoothCubeCutoff x₀ r ρ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (tsupport_smoothCubeCutoff_subset x₀ hr hrρ hmem)

/-- `smoothCubeCutoff x₀ r ρ` has compact support contained in `openCube x₀ ρ` (`0 < r < ρ`). -/
theorem hasCompactSupport_smoothCubeCutoff {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    HasCompactSupport (smoothCubeCutoff x₀ r ρ) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x₀ (Real.sqrt n * ((r + ρ) / 2)))
    (subset_tsupport (smoothCubeCutoff x₀ r ρ) |>.trans
      ((tsupport_smoothCubeCutoff_subset x₀ hr hrρ).trans (openCube_subset_closedBall x₀ _)))

/-- Topological support of `smoothCubeCutoff x₀ r ρ` lies strictly inside `openCube x₀ ρ`
(`0 < r < ρ`). -/
theorem tsupport_smoothCubeCutoff_subset_outer {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    tsupport (smoothCubeCutoff x₀ r ρ) ⊆ openCube x₀ ρ :=
  (tsupport_smoothCubeCutoff_subset x₀ hr hrρ).trans (openCube_mono (by linarith))

private theorem abs_finset_prod_sub_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1)
    (hg0 : ∀ i ∈ s, 0 ≤ g i) (hg1 : ∀ i ∈ s, g i ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hfp0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hfp1 : ∏ i ∈ s, f i ≤ 1 := Finset.prod_le_one₀
      (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi)
    have hga0 : 0 ≤ g a := hg0 a (Finset.mem_insert_self a s)
    have hga1 : g a ≤ 1 := hg1 a (Finset.mem_insert_self a s)
    calc |f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i|
        ≤ |(f a - g a) * (∏ i ∈ s, f i)| + |g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| := by
          rw [show f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
            (f a - g a) * (∏ i ∈ s, f i) + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) by ring]
          exact abs_add_le _ _
      _ ≤ |f a - g a| * 1 + 1 * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hfp0, abs_of_nonneg hga0]; gcongr
      _ ≤ |f a - g a| + ∑ i ∈ s, |f i - g i| := by
          linarith [ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hg0 i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hg1 i (Finset.mem_insert_of_mem hi))]

/-- Global Lipschitz bound on `smoothCubeCutoff x₀ r ρ` (`r < ρ`) with constant
`cubeCutoffLipConst n` depending only on `n`:
`|ξ x - ξ y| ≤ (cubeCutoffLipConst n / (ρ - r)) * ‖x - y‖`. -/
theorem abs_smoothCubeCutoff_sub_le {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {r ρ : ℝ}
    (hrρ : r < ρ) (x y : EuclideanSpace ℝ (Fin n)) :
    |smoothCubeCutoff x₀ r ρ x - smoothCubeCutoff x₀ r ρ y| ≤
      (cubeCutoffLipConst n / (ρ - r)) * ‖x - y‖ := by
  let ρ₁ : ℝ := (r + ρ) / 2
  have hmid : r < ρ₁ := by dsimp only [ρ₁]; linarith
  have hden : 0 < ρ - r := sub_pos.2 hrρ
  have hgap_eq : ρ₁ - r = (ρ - r) / 2 := by dsimp only [ρ₁]; ring
  calc |smoothCubeCutoff x₀ r ρ x - smoothCubeCutoff x₀ r ρ y|
      ≤ ∑ i : Fin n, |coordPlateau (x₀.ofLp i) r ρ₁ (x.ofLp i) -
          coordPlateau (x₀.ofLp i) r ρ₁ (y.ofLp i)| :=
        abs_finset_prod_sub_le Finset.univ _ _
          (fun _ _ ↦ coordPlateau_nonneg _ _ _ _) (fun _ _ ↦ coordPlateau_le_one _ _ _ _)
          (fun _ _ ↦ coordPlateau_nonneg _ _ _ _) (fun _ _ ↦ coordPlateau_le_one _ _ _ _)
    _ ≤ ∑ i : Fin n, (8 * smoothTransitionLipConst / (ρ₁ - r)) * |x.ofLp i - y.ofLp i| :=
        Finset.sum_le_sum fun _ _ ↦ abs_coordPlateau_sub_le hmid
    _ ≤ ∑ _i : Fin n, (16 * smoothTransitionLipConst / (ρ - r)) * ‖x - y‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [show 8 * smoothTransitionLipConst / (ρ₁ - r) =
          16 * smoothTransitionLipConst / (ρ - r) by rw [hgap_eq]; field_simp [hden.ne']; ring]
        have hcoord : |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
        exact mul_le_mul_of_nonneg_left hcoord
          (div_nonneg (mul_nonneg (by norm_num) smoothTransitionLipConst_pos.le) hden.le)
    _ ≤ (cubeCutoffLipConst n / (ρ - r)) * ‖x - y‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          cubeCutoffLipConst_def, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith [smoothTransitionLipConst_pos]) hden.le

/-- Smooth temporal ramp `η(t) = Real.smoothTransition ((t - t₁) / (t₂ - t₁))` transitioning from
`0` on `(-∞, t₁]` to `1` on `[t₂, ∞)`. -/
def smoothTimeCutoff (t₁ t₂ t : ℝ) : ℝ := Real.smoothTransition ((t - t₁) / (t₂ - t₁))

/-- Definitional expansion of `smoothTimeCutoff`. -/
theorem smoothTimeCutoff_def (t₁ t₂ t : ℝ) :
    smoothTimeCutoff t₁ t₂ t = Real.smoothTransition ((t - t₁) / (t₂ - t₁)) := by rfl

/-- `smoothTimeCutoff t₁ t₂` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_smoothTimeCutoff (t₁ t₂ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothTimeCutoff t₁ t₂) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- Pointwise nonnegativity `0 ≤ smoothTimeCutoff t₁ t₂ t`. -/
theorem smoothTimeCutoff_nonneg (t₁ t₂ t : ℝ) : 0 ≤ smoothTimeCutoff t₁ t₂ t :=
  Real.smoothTransition.nonneg _

/-- Pointwise upper bound `smoothTimeCutoff t₁ t₂ t ≤ 1`. -/
theorem smoothTimeCutoff_le_one (t₁ t₂ t : ℝ) : smoothTimeCutoff t₁ t₂ t ≤ 1 :=
  Real.smoothTransition.le_one _

/-- For `t₁ < t₂` and `t ≤ t₁`, `smoothTimeCutoff t₁ t₂ t = 0`. -/
theorem smoothTimeCutoff_eq_zero_of_le {t₁ t₂ t : ℝ} (ht₁₂ : t₁ < t₂) (ht : t ≤ t₁) :
    smoothTimeCutoff t₁ t₂ t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 ht₁₂).le)

/-- For `t₁ < t₂` and `t₂ ≤ t`, `smoothTimeCutoff t₁ t₂ t = 1`. -/
theorem smoothTimeCutoff_eq_one_of_ge {t₁ t₂ t : ℝ} (ht₁₂ : t₁ < t₂) (ht : t₂ ≤ t) :
    smoothTimeCutoff t₁ t₂ t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 ht₁₂)).2 (by linarith))

/-- Uniform time-derivative bound
`|deriv (smoothTimeCutoff t₁ t₂) t| ≤ smoothTransitionLipConst / (t₂ - t₁)` for `t₁ < t₂`. -/
theorem abs_deriv_smoothTimeCutoff_le {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (t : ℝ) :
    |deriv (smoothTimeCutoff t₁ t₂) t| ≤ smoothTransitionLipConst / (t₂ - t₁) := by
  have hden : 0 < t₂ - t₁ := sub_pos.2 ht₁₂
  have hdiff_outer : DifferentiableAt ℝ Real.smoothTransition ((t - t₁) / (t₂ - t₁)) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable one_ne_zero _
  have hderiv_inner : HasDerivAt (fun s : ℝ ↦ (s - t₁) / (t₂ - t₁)) ((1 - 0) / (t₂ - t₁)) t :=
    ((hasDerivAt_id t).sub (hasDerivAt_const t t₁)).div_const (t₂ - t₁)
  have hd : deriv (smoothTimeCutoff t₁ t₂) t =
      deriv Real.smoothTransition ((t - t₁) / (t₂ - t₁)) * ((1 - 0) / (t₂ - t₁)) :=
    (hdiff_outer.hasDerivAt.comp t hderiv_inner).deriv
  rw [hd, sub_zero, abs_mul, abs_of_pos (one_div_pos.2 hden), mul_one_div]
  exact div_le_div_of_nonneg_right
    (by simpa only [Real.norm_eq_abs] using norm_deriv_smoothTransition_le _) hden.le

end SmoothCutoffs

/-! ### Part 4: Tail Spaces and Nonlocal Tail Functional -/

section TailSpace

/-- Spatial nonlocal tail space `L^m_{2s}(ℝ^n)`: locally integrable functions `f` on
`EuclideanSpace ℝ (Fin n)` with finite `(1 + ‖y‖)^{-(n + 2s)}`-weighted `L^m` integral. -/
def MemTailSpace {n : ℕ} (m s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrable f volume ∧
    ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (|f y| ^ m / (1 + ‖y‖) ^ ((n : ℝ) + 2 * s)) < ⊤

/-- Definitional expansion of `MemTailSpace`. -/
theorem memTailSpace_def {n : ℕ} (m s : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemTailSpace m s f ↔ LocallyIntegrable f volume ∧
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (|f y| ^ m / (1 + ‖y‖) ^ ((n : ℝ) + 2 * s)) < ⊤ := by rfl

@[simp, grind =]
theorem memTailSpace_iff {n : ℕ} {m s : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemTailSpace m s f ↔ LocallyIntegrable f volume ∧
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (|f y| ^ m / (1 + ‖y‖) ^ ((n : ℝ) + 2 * s)) < ⊤ := by rfl

/-- Space-time parabolic tail space `L^∞(I; L^m_{2s}(ℝ^n))` on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
def MemParabolicTailSpace {n : ℕ} (m s : ℝ) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  LocallyIntegrable f volume ∧
    essSup (fun t : ℝ ↦ ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (|f (y, t)| ^ m / (1 + ‖y‖) ^ ((n : ℝ) + 2 * s))) (volume.restrict I) < ⊤

/-- Definitional expansion of `MemParabolicTailSpace`. -/
theorem memParabolicTailSpace_def {n : ℕ} (m s : ℝ) (I : Set ℝ)
    (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    MemParabolicTailSpace m s I f ↔ LocallyIntegrable f volume ∧
      essSup (fun t : ℝ ↦ ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (|f (y, t)| ^ m / (1 + ‖y‖) ^ ((n : ℝ) + 2 * s)))
        (volume.restrict I) < ⊤ := by rfl

@[simp, grind =]
theorem memParabolicTailSpace_iff {n : ℕ} {m s : ℝ} {I : Set ℝ}
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} :
    MemParabolicTailSpace m s I f ↔ LocallyIntegrable f volume ∧
      essSup (fun t : ℝ ↦ ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (|f (y, t)| ^ m / (1 + ‖y‖) ^ ((n : ℝ) + 2 * s)))
        (volume.restrict I) < ⊤ := by rfl

/-- Every bounded a.e. strongly measurable function on `EuclideanSpace ℝ (Fin n)` (`m ≥ 0`, `s > 0`)
belongs to `MemTailSpace m s`. -/
theorem memTailSpace_of_bounded {n : ℕ} {m s : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ᵐ y ∂volume, |f y| ≤ B) :
    MemTailSpace m s f := by
  have hloc : LocallyIntegrable f volume :=
    locallyIntegrable_iff.2 fun K hK ↦
      (integrableOn_const (C := B) hK.isBounded.measure_lt_top.ne).mono' hf_meas.restrict
        (ae_restrict_of_ae (hfB.mono fun y hy ↦ by simpa [Real.norm_eq_abs] using hy))
  refine ⟨hloc, ?_⟩
  have hnr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (n : ℝ) + 2 * s := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hint : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ B ^ m * (1 + ‖y‖) ^ (-((n : ℝ) + 2 * s))) volume :=
    (integrable_one_add_norm hnr).const_mul (B ^ m)
  have hle : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      ENNReal.ofReal (|f y| ^ m / (1 + ‖y‖) ^ ((n : ℝ) + 2 * s)) ≤
        ENNReal.ofReal (B ^ m * (1 + ‖y‖) ^ (-((n : ℝ) + 2 * s))) := by
    filter_upwards [hfB] with y hy
    have hpos : 0 < 1 + ‖y‖ := by positivity
    rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hy hm) (by positivity))
  refine (lintegral_mono_ae hle).trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg hB m) (Real.rpow_nonneg (by positivity) _))]
  exact ENNReal.ofReal_lt_top

/-- Positive `[Nontrivial]` witness for `MemTailSpace`: on `EuclideanSpace ℝ (Fin n)` (`m ≥ 0`,
`s > 0`), the nonzero constant function `fun _ ↦ 1` belongs to `MemTailSpace m s`. -/
theorem exists_nontrivial_memTailSpace (n : ℕ) {m s : ℝ} (hm : 0 ≤ m) (hs : 0 < s) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, f ≠ 0 ∧ MemTailSpace m s f :=
  ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0),
    memTailSpace_of_bounded hm hs aestronglyMeasurable_const zero_le_one
      (ae_of_all _ fun _ ↦ by simp)⟩

/-- Negative `[Nontrivial]` witness for `MemTailSpace`: on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`,
`m > 0`, `s > 0`), the polynomial growth function `y ↦ (1 + ‖y‖) ^ ((n + 2s) / m)` is locally
integrable (in fact continuous) yet fails to belong to `MemTailSpace m s`. -/
theorem exists_locallyIntegrable_not_memTailSpace (n : ℕ) [NeZero n] {m s : ℝ}
    (hm : 0 < m) (hs : 0 < s) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, LocallyIntegrable f volume ∧ ¬ MemTailSpace m s f := by
  let α : ℝ := ((n : ℝ) + 2 * s) / m
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 + ‖y‖) ^ α
  have hf_cont : Continuous f :=
    (continuous_const.add continuous_norm).rpow_const fun _ ↦ Or.inr (by dsimp only [α]; positivity)
  refine ⟨f, hf_cont.locallyIntegrable, fun ⟨_, hfin⟩ ↦ ?_⟩
  have hpoint : ∀ y : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (|f y| ^ m / (1 + ‖y‖) ^ ((n : ℝ) + 2 * s)) = 1 := fun y ↦ by
    have hpos : 0 < 1 + ‖y‖ := by positivity
    rw [abs_of_pos (Real.rpow_pos_of_pos hpos α), ← Real.rpow_mul hpos.le,
      div_mul_cancel₀ _ hm.ne', div_self (Real.rpow_pos_of_pos hpos _).ne', ENNReal.ofReal_one]
  simp_rw [hpoint, lintegral_const, one_mul] at hfin
  let R : ℝ := (volume (univ : Set (EuclideanSpace ℝ (Fin n)))).toReal + 1
  have hR_ge : 1 ≤ R := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hreal_le := ENNReal.toReal_mono hfin.ne
    (measure_mono (subset_univ (openCube (0 : EuclideanSpace ℝ (Fin n)) R)))
  rw [volume_openCube 0 (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal_le
  have hpow_ge : 2 * R ≤ (2 * R) ^ n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 2 * R) (NeZero.pos n)
  dsimp only [R] at hreal_le hpow_ge; linarith

/-- Unrooted `m`-th power space-time nonlocal tail functional on `openCube x₀ r × I`, defined as
`r ^ (2 * s)` times the `I`-essential supremum of the exterior `(openCube x₀ r)ᶜ` tail integral. -/
def nonlocalTailPow {n : ℕ} (m s : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (I : Set ℝ) : ℝ :=
  r ^ (2 * s) * (essSup (fun t : ℝ ↦ ∫⁻ y in (openCube x₀ r)ᶜ,
    ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))) (volume.restrict I)).toReal

/-- Definitional expansion of `nonlocalTailPow`. -/
theorem nonlocalTailPow_def {n : ℕ} (m s : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (I : Set ℝ) :
    nonlocalTailPow m s f x₀ r I = r ^ (2 * s) * (essSup (fun t : ℝ ↦ ∫⁻ y in (openCube x₀ r)ᶜ,
      ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s)))
      (volume.restrict I)).toReal := by rfl

/-- Space-time nonlocal tail functional `(nonlocalTailPow m s f x₀ r I) ^ m⁻¹`. -/
def nonlocalTail {n : ℕ} (m s : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (I : Set ℝ) : ℝ :=
  (nonlocalTailPow m s f x₀ r I) ^ m⁻¹

/-- Definitional expansion of `nonlocalTail`. -/
theorem nonlocalTail_def {n : ℕ} (m s : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (I : Set ℝ) :
    nonlocalTail m s f x₀ r I = (nonlocalTailPow m s f x₀ r I) ^ m⁻¹ := by rfl

/-- Nonnegativity of `nonlocalTailPow` for `0 ≤ r`. -/
theorem nonlocalTailPow_nonneg {n : ℕ} (m s : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) (I : Set ℝ) :
    0 ≤ nonlocalTailPow m s f x₀ r I :=
  mul_nonneg (Real.rpow_nonneg hr _) ENNReal.toReal_nonneg

/-- Nonnegativity of `nonlocalTail` for `0 ≤ r`. -/
theorem nonlocalTail_nonneg {n : ℕ} (m s : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) (I : Set ℝ) :
    0 ≤ nonlocalTail m s f x₀ r I :=
  Real.rpow_nonneg (nonlocalTailPow_nonneg m s f x₀ hr I) _

/-- Raising `nonlocalTail` to the `m`-th power (`m ≠ 0`, `0 ≤ r`) recovers `nonlocalTailPow`. -/
@[simp, grind =]
theorem nonlocalTail_rpow_m {n : ℕ} {m : ℝ} (hm : m ≠ 0) (s : ℝ)
    (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r)
    (I : Set ℝ) :
    (nonlocalTail m s f x₀ r I) ^ m = nonlocalTailPow m s f x₀ r I := by
  rw [nonlocalTail_def, ← Real.rpow_mul (nonlocalTailPow_nonneg m s f x₀ hr I),
    inv_mul_cancel₀ hm, Real.rpow_one]

/-- Monotonicity of `nonlocalTailPow` in `f` and `I` under a finiteness guard on the dominating
essential supremum. -/
theorem nonlocalTailPow_mono {n : ℕ} {m s : ℝ} (hm : 0 ≤ m)
    {f g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r)
    {I J : Set ℝ} (hIJ : I ⊆ J)
    (hfg : ∀ᵐ t ∂volume.restrict I, ∀ᵐ y ∂volume.restrict (openCube x₀ r)ᶜ,
      |f (y, t)| ≤ |g (y, t)|)
    (hg_fin : essSup (fun t : ℝ ↦ ∫⁻ y in (openCube x₀ r)ᶜ,
      ENNReal.ofReal (|g (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))) (volume.restrict J) ≠ ⊤) :
    nonlocalTailPow m s f x₀ r I ≤ nonlocalTailPow m s g x₀ r J := by
  rw [nonlocalTailPow_def, nonlocalTailPow_def]
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hg_fin ?_) (Real.rpow_nonneg hr _)
  have hae : (fun t : ℝ ↦ ∫⁻ y in (openCube x₀ r)ᶜ,
        ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))) ≤ᵐ[volume.restrict I]
      (fun t : ℝ ↦ ∫⁻ y in (openCube x₀ r)ᶜ,
        ENNReal.ofReal (|g (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))) := by
    filter_upwards [hfg] with t ht
    exact lintegral_mono_ae (ht.mono fun _ hy ↦ ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hy hm)
        (Real.rpow_nonneg (norm_nonneg _) _)))
  exact (essSup_mono_ae hae).trans (essSup_mono_measure' (Measure.restrict_mono hIJ le_rfl))

/-- Monotonicity of `nonlocalTail` in `f` and `I` (`0 < m`, `0 ≤ r`) under a finiteness guard on
the dominating essential supremum. -/
theorem nonlocalTail_mono {n : ℕ} {m s : ℝ} (hm : 0 < m)
    {f g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r)
    {I J : Set ℝ} (hIJ : I ⊆ J)
    (hfg : ∀ᵐ t ∂volume.restrict I, ∀ᵐ y ∂volume.restrict (openCube x₀ r)ᶜ,
      |f (y, t)| ≤ |g (y, t)|)
    (hg_fin : essSup (fun t : ℝ ↦ ∫⁻ y in (openCube x₀ r)ᶜ,
      ENNReal.ofReal (|g (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))) (volume.restrict J) ≠ ⊤) :
    nonlocalTail m s f x₀ r I ≤ nonlocalTail m s g x₀ r J :=
  Real.rpow_le_rpow (nonlocalTailPow_nonneg m s f x₀ hr I)
    (nonlocalTailPow_mono hm.le hr hIJ hfg hg_fin) (inv_nonneg.2 hm.le)

private theorem compl_eq_diff_union_compl {α : Type*} {A B : Set α} (h : A ⊆ B) :
    Aᶜ = (B \ A) ∪ Bᶜ := by
  ext y; simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
  exact ⟨fun hyA ↦ (Classical.em (y ∈ B)).imp (fun hyB ↦ ⟨hyB, hyA⟩) id,
    fun h' ↦ h'.elim And.right fun hyB hyA ↦ hyB (h hyA)⟩

private theorem essSup_setLIntegral_tail_le_of_bounded {n : ℕ}
    {m s C r M : ℝ} (hm : 0 ≤ m) (hC : 0 < C) (hr : 0 < r) (hM : 0 ≤ M)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hInt : ∫⁻ y in (openCube x₀ r)ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ (-((n : ℝ) + 2 * s))) ≤
      ENNReal.ofReal (C * r ^ (-(2 * s))))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ (openCube x₀ r)ᶜ)
    (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (I : Set ℝ)
    (hbound : ∀ᵐ t ∂volume.restrict I, ∀ᵐ y ∂volume.restrict S, |f (y, t)| ≤ M) :
    essSup (fun t : ℝ ↦ ∫⁻ y in S,
        ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s)))
      (volume.restrict I) ≤ ENNReal.ofReal (M ^ m * (C * r ^ (-(2 * s)))) ∧
    r ^ (2 * s) * (essSup (fun t : ℝ ↦ ∫⁻ y in S,
        ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s)))
      (volume.restrict I)).toReal ≤ C * M ^ m := by
  have hae : ∀ᵐ t ∂volume.restrict I,
      ∫⁻ y in S, ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s)) ≤
        ENNReal.ofReal (M ^ m * (C * r ^ (-(2 * s)))) := by
    filter_upwards [hbound] with t ht
    have hpt : ∀ᵐ y ∂volume.restrict S,
        ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s)) ≤
          ENNReal.ofReal (M ^ m) * ENNReal.ofReal (‖y - x₀‖ ^ (-((n : ℝ) + 2 * s))) := by
      filter_upwards [ht, ae_restrict_mem hS_meas] with y hy hyS
      have hynorm := lt_of_lt_of_le hr (le_norm_sub_of_notMem_openCube (hS_sub hyS))
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM m), Real.rpow_neg hynorm.le, ← div_eq_mul_inv]
      exact ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hy hm) (by positivity))
    calc ∫⁻ y in S, ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))
        ≤ ∫⁻ y in (openCube x₀ r)ᶜ,
            ENNReal.ofReal (M ^ m) * ENNReal.ofReal (‖y - x₀‖ ^ (-((n : ℝ) + 2 * s))) :=
          (lintegral_mono_ae hpt).trans (lintegral_mono_set hS_sub)
      _ = ENNReal.ofReal (M ^ m) *
            ∫⁻ y in (openCube x₀ r)ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ (-((n : ℝ) + 2 * s))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (M ^ m * (C * r ^ (-(2 * s)))) :=
          (mul_le_mul' le_rfl hInt).trans_eq (ENNReal.ofReal_mul (Real.rpow_nonneg hM m)).symm
  have hess := essSup_le_of_ae_le _ hae
  refine ⟨hess, ?_⟩
  calc r ^ (2 * s) * (essSup (fun t : ℝ ↦ ∫⁻ y in S,
          ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s)))
          (volume.restrict I)).toReal
      ≤ r ^ (2 * s) * (M ^ m * (C * r ^ (-(2 * s)))) := by
        rw [← ENNReal.toReal_ofReal (show 0 ≤ M ^ m * (C * r ^ (-(2 * s))) by positivity)]
        exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.ofReal_ne_top hess)
          (Real.rpow_nonneg hr.le _)
    _ = C * M ^ m := by
        have hmul : r ^ (2 * s) * r ^ (-(2 * s)) = 1 := by
          rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
        calc r ^ (2 * s) * (M ^ m * (C * r ^ (-(2 * s))))
            = C * M ^ m * (r ^ (2 * s) * r ^ (-(2 * s))) := by ring
          _ = C * M ^ m := by rw [hmul, mul_one]

/-- Bounded-function estimate on `nonlocalTailPow` (`n ≥ 1`, `0 ≤ m`, `0 < s`): there exists
`C > 0` depending only on `n` and `s` such that if `|f(y, t)| ≤ M` (`0 ≤ M`) a.e. for `t ∈ I` and
`y ∉ openCube x₀ r` (`0 < r`), then `nonlocalTailPow m s f x₀ r I ≤ C * M ^ m`. -/
theorem exists_nonlocalTailPow_le_of_bounded (n : ℕ) [NeZero n] {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ {m : ℝ}, 0 ≤ m → ∀ (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin n)) {r M : ℝ}, 0 < r → 0 ≤ M → ∀ (I : Set ℝ),
      (∀ᵐ t ∂volume.restrict I, ∀ᵐ y ∂volume.restrict (openCube x₀ r)ᶜ, |f (y, t)| ≤ M) →
      nonlocalTailPow m s f x₀ r I ≤ C * M ^ m := by
  obtain ⟨C, hC, hInt⟩ := exists_setLIntegral_norm_sub_rpow_compl_openCube_le n hs
  refine ⟨C, hC, fun {m} hm f x₀ {r M} hr hM I hbound ↦ ?_⟩
  rw [nonlocalTailPow_def]
  exact (essSup_setLIntegral_tail_le_of_bounded hm hC hr hM (hInt x₀ hr)
    (measurableSet_openCube x₀ r).compl Subset.rfl f I hbound).2

/-- Cube-splitting subadditivity of `nonlocalTailPow` across `0 < r ≤ R`: splitting
`(openCube x₀ r)ᶜ = (openCube x₀ R \ openCube x₀ r) ∪ (openCube x₀ R)ᶜ` bounds
`Tail^m(f; K_r × I)` by the cubic-annulus contribution plus `(r / R)^{2s} * Tail^m(f; K_R × I)`. -/
theorem nonlocalTailPow_split_cube {n : ℕ} (m s : ℝ) (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (I : Set ℝ)
    (hann_fin : essSup (fun t : ℝ ↦ ∫⁻ y in openCube x₀ R \ openCube x₀ r,
      ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))) (volume.restrict I) ≠ ⊤)
    (hout_fin : essSup (fun t : ℝ ↦ ∫⁻ y in (openCube x₀ R)ᶜ,
      ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))) (volume.restrict I) ≠ ⊤) :
    nonlocalTailPow m s f x₀ r I ≤
      r ^ (2 * s) * (essSup (fun t : ℝ ↦ ∫⁻ y in openCube x₀ R \ openCube x₀ r,
        ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s)))
        (volume.restrict I)).toReal +
      (r / R) ^ (2 * s) * nonlocalTailPow m s f x₀ R I := by
  have hR : 0 < R := hr.trans_le hrR
  have hunion := compl_eq_diff_union_compl (openCube_mono (x₀ := x₀) hrR)
  have hdisj : Disjoint (openCube x₀ R \ openCube x₀ r) (openCube x₀ R)ᶜ :=
    disjoint_left.2 fun _ hy1 hy2 ↦ hy2 hy1.1
  let F : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ y in openCube x₀ R \ openCube x₀ r,
    ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))
  let G : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ y in (openCube x₀ R)ᶜ,
    ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))
  have hpt : ∀ t : ℝ, (∫⁻ y in (openCube x₀ r)ᶜ,
      ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))) = F t + G t := fun t ↦ by
    rw [hunion, lintegral_union (measurableSet_openCube x₀ R).compl hdisj]
  have hsum_fin : essSup F (volume.restrict I) + essSup G (volume.restrict I) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hann_fin, hout_fin⟩
  rw [nonlocalTailPow_def, nonlocalTailPow_def]; simp_rw [hpt]
  calc r ^ (2 * s) * (essSup (fun t ↦ F t + G t) (volume.restrict I)).toReal
      ≤ r ^ (2 * s) * (essSup F (volume.restrict I) + essSup G (volume.restrict I)).toReal :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hsum_fin (ENNReal.essSup_add_le F G))
          (Real.rpow_nonneg hr.le _)
    _ = r ^ (2 * s) * (essSup F (volume.restrict I)).toReal +
          (r / R) ^ (2 * s) * (R ^ (2 * s) * (essSup G (volume.restrict I)).toReal) := by
        rw [ENNReal.toReal_add hann_fin hout_fin, mul_add]; congr 1; symm
        rw [Real.div_rpow hr.le hR.le, div_eq_mul_inv, ← mul_assoc, mul_assoc (r ^ (2 * s)),
          inv_mul_cancel₀ (Real.rpow_pos_of_pos hR _).ne', mul_one]

/-- Geometric annulus telescoping bound for `nonlocalTailPow`: for geometric radii
`r_j = γ ^ j * R` (`0 < γ < 1`, `0 < R`), geometric levels `M_j = (1 - κ) ^ j * M`
(`0 ≤ κ < 1`, `0 ≤ M`), and contraction ratio `γ ^ (2 * s) ≤ (1 - κ) ^ m / 2`
(`n ≥ 1`, `0 ≤ m`, `0 < s`), there exists `C > 0` depending only on `n` and `s` such that if
`|f(y, t)| ≤ B * M_j` (`0 ≤ B`) a.e. on `openCube x₀ (γ ^ j * R)` for all `0 ≤ j < l` and `t ∈ I`,
and the outermost tail at scale `R` is finite, then `nonlocalTailPow` at scale `γ ^ l * R` is
bounded by `C * ((1 - κ) ^ (-m) * (B * M_l) ^ m) + (1 / 2) ^ l * ((1 - κ) ^ m) ^ l * Tail^m(R)`. -/
theorem exists_nonlocalTailPow_geometric_telescoping (n : ℕ) [NeZero n] {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ {m γ κ R M B : ℝ} (l : ℕ),
      0 ≤ m → 0 < γ → γ < 1 → 0 ≤ κ → κ < 1 → 0 < R → 0 ≤ M → 0 ≤ B →
      γ ^ (2 * s) ≤ (1 - κ) ^ m / 2 →
      ∀ (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (I : Set ℝ),
        (∀ j < l, ∀ᵐ t ∂volume.restrict I, ∀ᵐ y ∂volume.restrict (openCube x₀ (γ ^ j * R)),
          |f (y, t)| ≤ B * ((1 - κ) ^ j * M)) →
        essSup (fun t : ℝ ↦ ∫⁻ y in (openCube x₀ R)ᶜ,
          ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))) (volume.restrict I) ≠ ⊤ →
        nonlocalTailPow m s f x₀ (γ ^ l * R) I ≤
          C * ((1 - κ) ^ (-m) * (B * ((1 - κ) ^ l * M)) ^ m) +
            (1 / 2 : ℝ) ^ l * ((1 - κ) ^ m) ^ l * nonlocalTailPow m s f x₀ R I := by
  obtain ⟨C₀, hC₀, hInt⟩ := exists_setLIntegral_norm_sub_rpow_compl_openCube_le n hs
  refine ⟨2 * C₀, by positivity,
    fun {m γ κ R M B} l hm hγ₀ hγ₁ hκ₀ hκ₁ hR hM hB hratio f x₀ I hloc hout_fin ↦ ?_⟩
  have h1κ : 0 < 1 - κ := sub_pos.2 hκ₁
  suffices hstep : ∀ k ≤ l,
      essSup (fun t : ℝ ↦ ∫⁻ y in (openCube x₀ (γ ^ k * R))ᶜ,
        ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))) (volume.restrict I) ≠ ⊤ ∧
      nonlocalTailPow m s f x₀ (γ ^ k * R) I ≤
        2 * (1 - (1 / 2 : ℝ) ^ k) * C₀ * ((1 - κ) ^ (-m) * (B * ((1 - κ) ^ k * M)) ^ m) +
          (1 / 2 : ℝ) ^ k * ((1 - κ) ^ m) ^ k * nonlocalTailPow m s f x₀ R I by
    refine (hstep l le_rfl).2.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (Real.rpow_nonneg h1κ.le _) (Real.rpow_nonneg (by positivity) m))) _)
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) l]
  intro k hk
  induction k with
  | zero =>
    exact ⟨by simpa using hout_fin,
      by simp only [pow_zero, one_mul, sub_self, mul_zero, zero_mul, zero_add, le_rfl]⟩
  | succ k ih =>
    obtain ⟨hfin_k, hbound_k⟩ := ih (Nat.le_of_succ_le hk)
    let r_k : ℝ := γ ^ k * R
    let r_next : ℝ := γ ^ (k + 1) * R
    have hr_k : 0 < r_k := mul_pos (pow_pos hγ₀ k) hR
    have hr_next : 0 < r_next := mul_pos (pow_pos hγ₀ (k + 1)) hR
    have hr_le : r_next ≤ r_k := by
      dsimp only [r_next, r_k]; rw [pow_succ']; nlinarith [pow_pos hγ₀ k]
    let B_k : ℝ := B * ((1 - κ) ^ k * M)
    have hB_k : 0 ≤ B_k := by dsimp only [B_k]; positivity
    let ann : Set (EuclideanSpace ℝ (Fin n)) := openCube x₀ r_k \ openCube x₀ r_next
    have hloc_ann := (hloc k (Nat.lt_of_succ_le hk)).mono fun _ ht ↦
      ae_restrict_of_ae_restrict_of_subset (s := ann) sdiff_subset ht
    obtain ⟨hann_ess, hann_val⟩ := essSup_setLIntegral_tail_le_of_bounded hm hC₀ hr_next hB_k
      (hInt x₀ hr_next) ((measurableSet_openCube x₀ r_k).diff (measurableSet_openCube x₀ r_next))
      (fun _ hy ↦ hy.2) f I hloc_ann
    have hann_fin := (hann_ess.trans_lt ENNReal.ofReal_lt_top).ne
    have hfin_next : essSup (fun t : ℝ ↦ ∫⁻ y in (openCube x₀ r_next)ᶜ,
        ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s)))
        (volume.restrict I) ≠ ⊤ := by
      have hunion := compl_eq_diff_union_compl (openCube_mono (x₀ := x₀) hr_le)
      have hdisj : Disjoint (openCube x₀ r_k \ openCube x₀ r_next) (openCube x₀ r_k)ᶜ :=
        disjoint_left.2 fun _ hy1 hy2 ↦ hy2 hy1.1
      have hpt : ∀ t : ℝ, (∫⁻ y in (openCube x₀ r_next)ᶜ,
          ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))) =
            (∫⁻ y in openCube x₀ r_k \ openCube x₀ r_next,
              ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))) +
            (∫⁻ y in (openCube x₀ r_k)ᶜ,
              ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))) := fun t ↦ by
        rw [hunion, lintegral_union (measurableSet_openCube x₀ r_k).compl hdisj]
      simp_rw [hpt]
      exact ((ENNReal.essSup_add_le _ _).trans_lt
        (ENNReal.add_lt_top.2 ⟨hann_fin.lt_top, hfin_k.lt_top⟩)).ne
    refine ⟨hfin_next, ?_⟩
    have hsplit := nonlocalTailPow_split_cube m s f x₀ hr_next hr_le I hann_fin hfin_k
    have hratio_eq : r_next / r_k = γ := by
      dsimp only [r_next, r_k]; rw [pow_succ', mul_assoc]; exact mul_div_cancel_right₀ γ hr_k.ne'
    have hrel_pow : (B * ((1 - κ) ^ (k + 1) * M)) ^ m = (1 - κ) ^ m * B_k ^ m := by
      have hrel : B * ((1 - κ) ^ (k + 1) * M) = (1 - κ) * B_k := by
        dsimp only [B_k]; rw [pow_succ']; ring
      rw [hrel]; exact Real.mul_rpow h1κ.le hB_k
    have hBk_eq : B_k ^ m = (1 - κ) ^ (-m) * (B * ((1 - κ) ^ (k + 1) * M)) ^ m := by
      rw [hrel_pow, ← mul_assoc, ← Real.rpow_add h1κ, neg_add_cancel, Real.rpow_zero, one_mul]
    have hann_term := hann_val.trans_eq (by rw [hBk_eq])
    have hBk_step : ((1 - κ) ^ m / 2) *
        (2 * (1 - (1 / 2 : ℝ) ^ k) * C₀ * ((1 - κ) ^ (-m) * B_k ^ m)) =
        (1 - (1 / 2 : ℝ) ^ k) * C₀ *
          ((1 - κ) ^ (-m) * (B * ((1 - κ) ^ (k + 1) * M)) ^ m) := by
      rw [hrel_pow]; ring
    calc nonlocalTailPow m s f x₀ r_next I
        ≤ r_next ^ (2 * s) * (essSup (fun t : ℝ ↦ ∫⁻ y in openCube x₀ r_k \ openCube x₀ r_next,
            ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s)))
            (volume.restrict I)).toReal + γ ^ (2 * s) * nonlocalTailPow m s f x₀ r_k I := by
          simpa only [hratio_eq] using hsplit
      _ ≤ C₀ * ((1 - κ) ^ (-m) * (B * ((1 - κ) ^ (k + 1) * M)) ^ m) +
          ((1 - κ) ^ m / 2) *
            (2 * (1 - (1 / 2 : ℝ) ^ k) * C₀ * ((1 - κ) ^ (-m) * B_k ^ m) +
              (1 / 2 : ℝ) ^ k * ((1 - κ) ^ m) ^ k * nonlocalTailPow m s f x₀ R I) :=
          add_le_add hann_term
            (mul_le_mul hratio hbound_k (nonlocalTailPow_nonneg m s f x₀ hr_k.le I) (by positivity))
      _ = 2 * (1 - (1 / 2 : ℝ) ^ (k + 1)) * C₀ *
            ((1 - κ) ^ (-m) * (B * ((1 - κ) ^ (k + 1) * M)) ^ m) +
          (1 / 2 : ℝ) ^ (k + 1) * ((1 - κ) ^ m) ^ (k + 1) * nonlocalTailPow m s f x₀ R I := by
        rw [mul_add, hBk_step, pow_succ, pow_succ]; ring

/-- Uniform geometric level bound on `nonlocalTailPow`: when additionally
`nonlocalTailPow m s f x₀ R I ≤ C_R * M ^ m` (`0 ≤ C_R`), `nonlocalTailPow` at scale `γ ^ l * R` is
bounded by `(C * (1 - κ) ^ (-m) * B ^ m + C_R) * ((1 - κ) ^ l * M) ^ m`. -/
theorem exists_nonlocalTailPow_le_mul_geometric_level (n : ℕ) [NeZero n] {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ {m γ κ R M B C_R : ℝ} (l : ℕ),
      0 ≤ m → 0 < γ → γ < 1 → 0 ≤ κ → κ < 1 → 0 < R → 0 ≤ M → 0 ≤ B → 0 ≤ C_R →
      γ ^ (2 * s) ≤ (1 - κ) ^ m / 2 →
      ∀ (f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (I : Set ℝ),
        (∀ j < l, ∀ᵐ t ∂volume.restrict I, ∀ᵐ y ∂volume.restrict (openCube x₀ (γ ^ j * R)),
          |f (y, t)| ≤ B * ((1 - κ) ^ j * M)) →
        essSup (fun t : ℝ ↦ ∫⁻ y in (openCube x₀ R)ᶜ,
          ENNReal.ofReal (|f (y, t)| ^ m / ‖y - x₀‖ ^ ((n : ℝ) + 2 * s))) (volume.restrict I) ≠ ⊤ →
        nonlocalTailPow m s f x₀ R I ≤ C_R * M ^ m →
        nonlocalTailPow m s f x₀ (γ ^ l * R) I ≤
          (C * (1 - κ) ^ (-m) * B ^ m + C_R) * ((1 - κ) ^ l * M) ^ m := by
  obtain ⟨C, hC, hTele⟩ := exists_nonlocalTailPow_geometric_telescoping n hs
  refine ⟨C, hC,
    fun {m γ κ R M B C_R} l hm hγ₀ hγ₁ hκ₀ hκ₁ hR hM hB hCR hratio f x₀ I hloc hout_fin htailR ↦
      ?_⟩
  have h1κ : 0 < 1 - κ := sub_pos.2 hκ₁
  have hhalf_le : (1 / 2 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hMl_pow : ((1 - κ) ^ m) ^ l * M ^ m = ((1 - κ) ^ l * M) ^ m := by
    rw [Real.mul_rpow (pow_nonneg h1κ.le l) hM, ← Real.rpow_natCast_mul h1κ.le,
      ← Real.rpow_mul_natCast h1κ.le, mul_comm (l : ℝ) m]
  have hBMl : (B * ((1 - κ) ^ l * M)) ^ m = B ^ m * ((1 - κ) ^ l * M) ^ m :=
    Real.mul_rpow hB (mul_nonneg (pow_nonneg h1κ.le l) hM)
  calc nonlocalTailPow m s f x₀ (γ ^ l * R) I
      ≤ C * ((1 - κ) ^ (-m) * (B * ((1 - κ) ^ l * M)) ^ m) +
          (1 / 2 : ℝ) ^ l * ((1 - κ) ^ m) ^ l * nonlocalTailPow m s f x₀ R I :=
        hTele l hm hγ₀ hγ₁ hκ₀ hκ₁ hR hM hB hratio f x₀ I hloc hout_fin
    _ ≤ C * ((1 - κ) ^ (-m) * (B ^ m * ((1 - κ) ^ l * M) ^ m)) +
          1 * ((1 - κ) ^ m) ^ l * (C_R * M ^ m) := by
        rw [hBMl]
        exact add_le_add le_rfl (mul_le_mul
          (mul_le_mul_of_nonneg_right hhalf_le (pow_nonneg (Real.rpow_nonneg h1κ.le m) l))
          htailR (nonlocalTailPow_nonneg m s f x₀ hR.le I) (by positivity))
    _ = (C * (1 - κ) ^ (-m) * B ^ m + C_R) * ((1 - κ) ^ l * M) ^ m := by
        calc C * ((1 - κ) ^ (-m) * (B ^ m * ((1 - κ) ^ l * M) ^ m)) +
              1 * ((1 - κ) ^ m) ^ l * (C_R * M ^ m)
            = C * (1 - κ) ^ (-m) * B ^ m * ((1 - κ) ^ l * M) ^ m +
                C_R * (((1 - κ) ^ m) ^ l * M ^ m) := by ring
          _ = (C * (1 - κ) ^ (-m) * B ^ m + C_R) * ((1 - κ) ^ l * M) ^ m := by rw [hMl_pow]; ring

end TailSpace

/-! ### Part 5: Nonlocal De Giorgi Isoperimetric Jump Inequality -/

section IsoperimetricJump

/-- Nonlocal De Giorgi isoperimetric jump inequality (`lintegral` form): for any monotone
`φ : ℝ → ℝ`, `n ≥ 1`, `s > 0`, `ρ > 0`, levels `k < l < q`, and measurable
`u : EuclideanSpace ℝ (Fin n) → ℝ`, the product of the superlevel and sublevel cube measures is
bounded by `(3 * Real.sqrt n * ρ) ^ (n + 2s)` times the nonlocal cross-jump double integral over
`openCube x₀ ρ` and `openCube x₀ (2 * ρ)`. -/
theorem mul_measure_openCube_le_lintegral_jump {n : ℕ} [NeZero n] {φ : ℝ → ℝ} (hφ : Monotone φ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {s ρ k l q : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hkl : k < l) (hlq : l < q) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Measurable u) :
    ENNReal.ofReal ((q - l) * (φ l - φ k)) *
      (volume ({x : EuclideanSpace ℝ (Fin n) | q < u x} ∩ openCube x₀ ρ) *
        volume ({y : EuclideanSpace ℝ (Fin n) | u y < k} ∩ openCube x₀ ρ)) ≤
      ENNReal.ofReal ((3 * Real.sqrt n * ρ) ^ ((n : ℝ) + 2 * s)) *
        ∫⁻ x in openCube x₀ ρ,
          ENNReal.ofReal (max (u x - l) 0) *
            ∫⁻ y in openCube x₀ (2 * ρ),
              ENNReal.ofReal (max (φ l - φ (u y)) 0 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) := by
  let A : Set (EuclideanSpace ℝ (Fin n)) := {x | q < u x} ∩ openCube x₀ ρ
  let B : Set (EuclideanSpace ℝ (Fin n)) := {y | u y < k} ∩ openCube x₀ ρ
  have hA_meas : MeasurableSet A := (hu measurableSet_Ioi).inter (measurableSet_openCube x₀ ρ)
  have hA_sub : A ⊆ openCube x₀ ρ := inter_subset_right
  have hB_sub : B ⊆ openCube x₀ (2 * ρ) :=
    inter_subset_right.trans (openCube_mono (by linarith))
  have hql : 0 < q - l := sub_pos.2 hlq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  let D : ℝ := 3 * Real.sqrt n * ρ
  have hD_pos : 0 < D := mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hn_pos)) hρ
  have hD_pow_pos : 0 < D ^ ((n : ℝ) + 2 * s) := Real.rpow_pos_of_pos hD_pos _
  have hdist_le : ∀ x ∈ openCube x₀ ρ, ∀ y ∈ openCube x₀ (2 * ρ), ‖x - y‖ ≤ D := by
    intro x hx y hy
    have hxB := (Metric.mem_ball.1 (openCube_subset_ball x₀ ρ hx)).le
    have hyB := (Metric.mem_ball.1 (openCube_subset_ball x₀ (2 * ρ) hy)).le
    rw [dist_eq_norm] at hxB hyB
    calc ‖x - y‖ = ‖(x - x₀) - (y - x₀)‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
      _ ≤ Real.sqrt n * ρ + Real.sqrt n * (2 * ρ) := add_le_add hxB hyB
      _ = D := by dsimp only [D]; ring
  have hinner : ∀ x ∈ A,
      ENNReal.ofReal ((φ l - φ k) / D ^ ((n : ℝ) + 2 * s)) * volume B ≤
        ∫⁻ y in openCube x₀ (2 * ρ),
          ENNReal.ofReal (max (φ l - φ (u y)) 0 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) := by
    intro x hx
    calc ENNReal.ofReal ((φ l - φ k) / D ^ ((n : ℝ) + 2 * s)) * volume B
        = ∫⁻ _y in B, ENNReal.ofReal ((φ l - φ k) / D ^ ((n : ℝ) + 2 * s)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in B,
            ENNReal.ofReal (max (φ l - φ (u y)) 0 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) := by
          refine setLIntegral_mono_ae (by
            have hφu : Measurable fun y ↦ φ l - φ (u y) :=
              measurable_const.sub (hφ.measurable.comp hu)
            fun_prop) (ae_of_all _ fun y hy ↦ ?_)
          have hxy_ne : x ≠ y := by
            intro h_eq; subst h_eq
            have h1 : q < u x := hx.1
            have h2 : u x < k := hy.1
            linarith
          have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy_ne)
          have hrpow_le : ‖x - y‖ ^ ((n : ℝ) + 2 * s) ≤ D ^ ((n : ℝ) + 2 * s) :=
            Real.rpow_le_rpow hxy_pos.le (hdist_le x hx.2 y (hB_sub hy)) (by positivity)
          have hnum_le : φ l - φ k ≤ max (φ l - φ (u y)) 0 :=
            (sub_le_sub_left (hφ hy.1.le) (φ l)).trans (le_max_left _ _)
          refine ENNReal.ofReal_le_ofReal ?_
          calc (φ l - φ k) / D ^ ((n : ℝ) + 2 * s)
              ≤ max (φ l - φ (u y)) 0 / D ^ ((n : ℝ) + 2 * s) :=
                div_le_div_of_nonneg_right hnum_le hD_pow_pos.le
            _ ≤ max (φ l - φ (u y)) 0 / ‖x - y‖ ^ ((n : ℝ) + 2 * s) :=
                div_le_div_of_nonneg_left (le_max_right _ _)
                  (Real.rpow_pos_of_pos hxy_pos _) hrpow_le
      _ ≤ ∫⁻ y in openCube x₀ (2 * ρ),
            ENNReal.ofReal (max (φ l - φ (u y)) 0 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) :=
          lintegral_mono_set hB_sub
  have houter :
      ENNReal.ofReal (q - l) *
        (ENNReal.ofReal ((φ l - φ k) / D ^ ((n : ℝ) + 2 * s)) * volume B) * volume A ≤
      ∫⁻ x in openCube x₀ ρ,
        ENNReal.ofReal (max (u x - l) 0) *
          ∫⁻ y in openCube x₀ (2 * ρ),
            ENNReal.ofReal (max (φ l - φ (u y)) 0 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) := by
    calc ENNReal.ofReal (q - l) *
            (ENNReal.ofReal ((φ l - φ k) / D ^ ((n : ℝ) + 2 * s)) * volume B) * volume A
        = ∫⁻ _x in A,
            ENNReal.ofReal (q - l) *
              (ENNReal.ofReal ((φ l - φ k) / D ^ ((n : ℝ) + 2 * s)) * volume B) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in A,
            ENNReal.ofReal (max (u x - l) 0) *
              ∫⁻ y in openCube x₀ (2 * ρ),
                ENNReal.ofReal (max (φ l - φ (u y)) 0 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) := by
          refine lintegral_mono_ae ((ae_restrict_mem hA_meas).mono fun x hx ↦ ?_)
          have hux : q - l ≤ max (u x - l) 0 :=
            (sub_le_sub_right hx.1.le l).trans (le_max_left _ _)
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal hux) (hinner x hx)
      _ ≤ ∫⁻ x in openCube x₀ ρ,
            ENNReal.ofReal (max (u x - l) 0) *
              ∫⁻ y in openCube x₀ (2 * ρ),
                ENNReal.ofReal (max (φ l - φ (u y)) 0 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) :=
          lintegral_mono_set hA_sub
  refine le_trans ?_ (mul_le_mul' le_rfl houter)
  have hconst :
      ENNReal.ofReal (D ^ ((n : ℝ) + 2 * s)) *
        (ENNReal.ofReal (q - l) * ENNReal.ofReal ((φ l - φ k) / D ^ ((n : ℝ) + 2 * s))) =
      ENNReal.ofReal ((q - l) * (φ l - φ k)) := by
    rw [← ENNReal.ofReal_mul hql.le, ← ENNReal.ofReal_mul hD_pow_pos.le]
    congr 1; field_simp [hD_pow_pos.ne']
  refine le_of_eq ?_
  rw [← hconst]
  change ENNReal.ofReal (D ^ ((n : ℝ) + 2 * s)) *
        (ENNReal.ofReal (q - l) * ENNReal.ofReal ((φ l - φ k) / D ^ ((n : ℝ) + 2 * s))) *
        (volume A * volume B) =
      ENNReal.ofReal (D ^ ((n : ℝ) + 2 * s)) *
        (ENNReal.ofReal (q - l) *
          (ENNReal.ofReal ((φ l - φ k) / D ^ ((n : ℝ) + 2 * s)) * volume B) * volume A)
  rw [mul_comm (volume A) (volume B)]
  simp only [mul_assoc]

/-- Nonlocal De Giorgi isoperimetric jump inequality (`volume.real` form): real-valued measure
formulation under finiteness of the right-hand nonlocal cross-jump `lintegral`. -/
theorem mul_volume_real_openCube_le_jump {n : ℕ} [NeZero n] {φ : ℝ → ℝ} (hφ : Monotone φ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {s ρ k l q : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (hkl : k < l) (hlq : l < q) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Measurable u)
    (hfin : (∫⁻ x in openCube x₀ ρ,
      ENNReal.ofReal (max (u x - l) 0) *
        ∫⁻ y in openCube x₀ (2 * ρ),
          ENNReal.ofReal (max (φ l - φ (u y)) 0 / ‖x - y‖ ^ ((n : ℝ) + 2 * s))) ≠ ⊤) :
    (q - l) * (φ l - φ k) *
      (volume.real ({x : EuclideanSpace ℝ (Fin n) | q < u x} ∩ openCube x₀ ρ) *
        volume.real ({y : EuclideanSpace ℝ (Fin n) | u y < k} ∩ openCube x₀ ρ)) ≤
      (3 * Real.sqrt n * ρ) ^ ((n : ℝ) + 2 * s) *
        (∫⁻ x in openCube x₀ ρ,
          ENNReal.ofReal (max (u x - l) 0) *
            ∫⁻ y in openCube x₀ (2 * ρ),
              ENNReal.ofReal (max (φ l - φ (u y)) 0 / ‖x - y‖ ^ ((n : ℝ) + 2 * s))).toReal := by
  have h := mul_measure_openCube_le_lintegral_jump hφ x₀ hs hρ hkl hlq hu
  have hrhs_fin : ENNReal.ofReal ((3 * Real.sqrt n * ρ) ^ ((n : ℝ) + 2 * s)) *
      (∫⁻ x in openCube x₀ ρ,
        ENNReal.ofReal (max (u x - l) 0) *
          ∫⁻ y in openCube x₀ (2 * ρ),
            ENNReal.ofReal (max (φ l - φ (u y)) 0 / ‖x - y‖ ^ ((n : ℝ) + 2 * s))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have htoReal := ENNReal.toReal_mono hrhs_fin h
  have hql : 0 ≤ (q - l) * (φ l - φ k) :=
    mul_nonneg (sub_nonneg.2 hlq.le) (sub_nonneg.2 (hφ hkl.le))
  have hD : 0 ≤ (3 * Real.sqrt n * ρ) ^ ((n : ℝ) + 2 * s) := by positivity
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hql, ENNReal.toReal_ofReal hD,
    Measure.real] using htoReal

end IsoperimetricJump

end PaperLib.PDE
