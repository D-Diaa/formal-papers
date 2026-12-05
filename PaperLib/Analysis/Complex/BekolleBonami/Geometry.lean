module

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Carleson Squares, Top-Half Geometry, and Dyadic Hyperbolic Distance

This module develops the geometry of normalized circle arcs, Carleson squares, $\rho$-top halves,
rotated dyadic grids $\mathcal{D}(\alpha)$ on the unit circle, unique top-half tiling of the open
unit disc, and the dyadic hyperbolic pseudometric $\beta_{\mathcal{D}(\alpha)}$.

## Main declarations

* `Complex.argProj`, `Complex.circleArc`, `Complex.carlesonSquare`, `Complex.carlesonTopHalf`:
  radial projection onto the unit circle, normalized circle arcs, Carleson squares, and
  $\rho$-top halves on `Metric.ball (0 : ℂ) 1`.
* `Complex.diskArea_carlesonSquare`, `Complex.diskArea_carlesonTopHalf`: exact normalized disk-area
  formulas and sharp area comparisons.
* `Complex.argTurn`, `Complex.pointArcStart`, `Complex.pointArc`, `Complex.IsUnionOfTopHalves`:
  point-associated circle arcs and unions of Carleson top halves.
* `Complex.dyadicArc`, `Complex.dyadicSquare`, `Complex.dyadicTopHalf`, `Complex.dyadicGen`,
  `Complex.dyadicIdx`, `Complex.dyadicLCAGen`, `Complex.dyadicHyperbolicDist`,
  `Complex.IsUnionOfDyadicTopHalves`: rotated dyadic grids, unique top-half tiling of the unit
  disk, and dyadic hyperbolic distance.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

private lemma exp_two_pi_I_mul_eq_iff {t₁ t₂ : ℝ} :
    Complex.exp (2 * Real.pi * I * t₁) = Complex.exp (2 * Real.pi * I * t₂) ↔
      ∃ m : ℤ, t₁ = t₂ + m := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun m ↦ ⟨fun hm ↦ ?_, fun hm ↦ by subst hm; push_cast; ring⟩
  have h2piI : (2 : ℂ) * Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hval := congrArg (fun w : ℂ ↦ (w / (2 * Real.pi * I)).re) hm
  have h1 : (2 * (Real.pi : ℂ) * I * (t₁ : ℂ) / (2 * Real.pi * I)).re = t₁ := by
    rw [mul_div_cancel_left₀ _ h2piI, Complex.ofReal_re]
  have h2 : ((2 * (Real.pi : ℂ) * I * (t₂ : ℂ) + (m : ℂ) * (2 * Real.pi * I)) /
      (2 * Real.pi * I)).re = t₂ + m := by
    rw [show 2 * (Real.pi : ℂ) * I * (t₂ : ℂ) + (m : ℂ) * (2 * Real.pi * I) =
        (2 * Real.pi * I) * ((t₂ : ℂ) + m) by ring,
      mul_div_cancel_left₀ _ h2piI, add_re, Complex.ofReal_re, Complex.intCast_re]
  linarith

/-- Radial projection of `z : ℂ` onto the unit circle, sending `0` to `1`. -/
noncomputable def argProj (z : ℂ) : ℂ := if z = 0 then 1 else z / ‖z‖

lemma argProj_def (z : ℂ) : argProj z = if z = 0 then 1 else z / ‖z‖ := rfl

@[simp, grind =] lemma argProj_zero : argProj 0 = 1 := by simp [argProj_def]

lemma argProj_of_ne_zero {z : ℂ} (hz : z ≠ 0) : argProj z = z / ‖z‖ := by simp [argProj_def, hz]

@[simp, grind =]
lemma norm_argProj (z : ℂ) : ‖argProj z‖ = 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [argProj_of_ne_zero hz, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

/-- Measurability of the radial projection `argProj`. -/
lemma measurable_argProj : Measurable argProj :=
  Measurable.ite (measurableSet_singleton 0) measurable_const <|
    measurable_id.div (Complex.measurable_ofReal.comp measurable_norm)

lemma argProj_mul_ofReal {z : ℂ} {r : ℝ} (hz : z ≠ 0) (hr : 0 < r) :
    argProj ((r : ℂ) * z) = argProj z := by
  have hrz : (r : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz
  rw [argProj_of_ne_zero hrz, argProj_of_ne_zero hz, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, Complex.ofReal_mul]
  exact mul_div_mul_left z (‖z‖ : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')

lemma argProj_exp_mul_I (θ : ℝ) : argProj (Complex.exp (θ * I)) = Complex.exp (θ * I) := by
  rw [argProj_of_ne_zero (Complex.exp_ne_zero _), norm_exp_ofReal_mul_I, Complex.ofReal_one,
    div_one]

/-- Normalized arc on the unit circle starting at turn `a` with normalized length `len`
(the half-open parameter interval `[a, a + len)` under `t ↦ exp (2 * π * I * t)`). -/
def circleArc (a len : ℝ) : Set ℂ :=
  {ζ : ℂ | ∃ t ∈ Ico a (a + len), ζ = Complex.exp (2 * Real.pi * I * t)}

lemma circleArc_def (a len : ℝ) :
    circleArc a len = {ζ : ℂ | ∃ t ∈ Ico a (a + len), ζ = Complex.exp (2 * Real.pi * I * t)} := rfl

@[simp, grind =] lemma mem_circleArc_iff {a len : ℝ} {ζ : ℂ} :
    ζ ∈ circleArc a len ↔ ∃ t ∈ Ico a (a + len), ζ = Complex.exp (2 * Real.pi * I * t) := Iff.rfl

/-- Every normalized circle arc is contained in the unit circle `sphere 0 1`. -/
lemma circleArc_subset_sphere {a len : ℝ} : circleArc a len ⊆ sphere (0 : ℂ) 1 := by
  rintro _ ⟨t, _, rfl⟩
  rw [mem_sphere_zero_iff_norm,
    show 2 * (Real.pi : ℂ) * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

lemma circleArc_empty_of_nonpos {a len : ℝ} (hlen : len ≤ 0) : circleArc a len = ∅ := by
  ext ζ; simp only [mem_circleArc_iff, mem_Ico, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro t ht _; linarith [ht.1, ht.2]

/-- Measurability of normalized circle arcs. -/
lemma measurableSet_circleArc {a len : ℝ} : MeasurableSet (circleArc a len) := by
  by_cases hlen : 0 < len
  · have hcont : Continuous (fun t : ℝ ↦ Complex.exp (2 * Real.pi * I * t)) := by fun_prop
    have heq : circleArc a len =
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * I * t)) '' Ico a (a + len) := by
      ext ζ; simp [circleArc_def, eq_comm]
    rw [heq, ← Ioo_union_left (by linarith), Set.image_union]
    refine MeasurableSet.union ?_ (Set.Subsingleton.measurableSet (by simp))
    have hIoo : Ioo a (a + len) =
        ⋃ n : ℕ, Icc (a + (len / 2) / (n + 1)) (a + len - (len / 2) / (n + 1)) := by
      ext t; simp only [mem_Ioo, mem_iUnion, mem_Icc]; constructor
      · intro ⟨ht1, ht2⟩
        set δ := min (t - a) (a + len - t)
        have hδ : 0 < δ := lt_min (by linarith) (by linarith)
        obtain ⟨n, hn⟩ := exists_nat_gt ((len / 2) / δ)
        have hlt : (len / 2) / (n + 1 : ℝ) < δ :=
          (div_lt_iff₀ (by positivity)).mpr
            (((div_lt_iff₀ hδ).mp (hn.trans (by linarith))).trans_eq (mul_comm _ _))
        exact ⟨n, by linarith [min_le_left (t - a) (a + len - t)],
          by linarith [min_le_right (t - a) (a + len - t)]⟩
      · rintro ⟨n, ht1, ht2⟩
        have : 0 < (len / 2) / (n + 1 : ℝ) := by positivity
        exact ⟨by linarith, by linarith⟩
    rw [hIoo, Set.image_iUnion]
    exact MeasurableSet.iUnion fun _ ↦ (isCompact_Icc.image hcont).isClosed.measurableSet
  · rw [circleArc_empty_of_nonpos (not_lt.mp hlen)]; exact MeasurableSet.empty

/-- A circle arc of normalized length `1` is the entire unit circle. -/
lemma circleArc_len_one (a : ℝ) : circleArc a 1 = sphere (0 : ℂ) 1 := by
  refine Subset.antisymm circleArc_subset_sphere fun ζ hζ ↦ ?_
  rw [mem_sphere_zero_iff_norm] at hζ
  set θ := ζ.arg / (2 * Real.pi)
  set k : ℤ := ⌊θ - a⌋
  refine ⟨θ - k, ⟨by linarith [Int.floor_le (θ - a)], by linarith [Int.lt_floor_add_one (θ - a)]⟩,
    ?_⟩
  have harg : Complex.exp (ζ.arg * I) = ζ := by
    have h := norm_mul_exp_arg_mul_I ζ; rwa [hζ, Complex.ofReal_one, one_mul] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp : 2 * (Real.pi : ℂ) * I * ((θ - k : ℝ) : ℂ) =
      (ζ.arg : ℂ) * I + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
    dsimp [θ]; push_cast; field_simp; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, harg]

/-- The Carleson square $S(I) \subseteq \mathbb{D}$ associated with `circleArc a len`, defined with
radial condition `1 - ‖z‖ ≤ len`. -/
def carlesonSquare (a len : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | argProj z ∈ circleArc a len ∧ 1 - ‖z‖ ≤ len}

lemma carlesonSquare_def (a len : ℝ) :
    carlesonSquare a len = {z ∈ ball (0 : ℂ) 1 | argProj z ∈ circleArc a len ∧ 1 - ‖z‖ ≤ len} := rfl

@[simp, grind =] lemma mem_carlesonSquare_iff {a len : ℝ} {z : ℂ} :
    z ∈ carlesonSquare a len ↔
      z ∈ ball (0 : ℂ) 1 ∧ argProj z ∈ circleArc a len ∧ 1 - ‖z‖ ≤ len := Iff.rfl

/-- Every Carleson square is contained in the open unit disk `ball 0 1`. -/
lemma carlesonSquare_subset_ball {a len : ℝ} : carlesonSquare a len ⊆ ball (0 : ℂ) 1 :=
  fun _ hz ↦ hz.1

/-- Measurability of `carlesonSquare a len`. -/
lemma measurableSet_carlesonSquare {a len : ℝ} : MeasurableSet (carlesonSquare a len) :=
  isOpen_ball.measurableSet.inter <| (measurable_argProj measurableSet_circleArc).inter
    (measurableSet_le (measurable_const.sub measurable_norm) measurable_const)

/-- A Carleson square over an arc of full length `1` is the entire open unit disk. -/
lemma carlesonSquare_len_one (a : ℝ) : carlesonSquare a 1 = ball (0 : ℂ) 1 := by
  ext z
  simp only [mem_carlesonSquare_iff, circleArc_len_one, mem_sphere_zero_iff_norm, norm_argProj,
    true_and, and_iff_left_iff_imp]
  intro _; linarith [norm_nonneg z]

/-- Any circle `{z ∈ ball 0 1 | 1 - ‖z‖ = len}` has zero `diskArea`. -/
lemma diskArea_one_sub_norm_eq_zero (len : ℝ) :
    diskArea {z ∈ ball (0 : ℂ) 1 | 1 - ‖z‖ = len} = 0 := by
  refine measure_mono_null (t := sphere (0 : ℂ) (1 - len))
    (fun z hz ↦ by rw [mem_sphere_zero_iff_norm]; linarith [hz.2]) ?_
  rw [diskArea_def, smul_apply, smul_eq_mul, Measure.restrict_apply isClosed_sphere.measurableSet]
  have hsph : volume (sphere (0 : ℂ) (1 - len) ∩ ball (0 : ℂ) 1) = 0 :=
    measure_mono_null Set.inter_subset_left (Measure.addHaar_sphere volume 0 (1 - len))
  simp [hsph]

/-- `carlesonSquare a len` has the same `diskArea` as the strict radial sector `1 - ‖z‖ < len`. -/
lemma diskArea_carlesonSquare_eq_strict (a len : ℝ) :
    diskArea (carlesonSquare a len) =
      diskArea {z ∈ ball (0 : ℂ) 1 | argProj z ∈ circleArc a len ∧ 1 - ‖z‖ < len} := by
  refine measure_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
  · refine measure_mono_null (t := {z ∈ ball (0 : ℂ) 1 | 1 - ‖z‖ = len})
      (fun z ⟨hz1, hz2⟩ ↦ ⟨hz1.1, ?_⟩) (diskArea_one_sub_norm_eq_zero len)
    have hnot : ¬ (1 - ‖z‖ < len) := fun hlt ↦ hz2 ⟨hz1.1, hz1.2.1, hlt⟩
    linarith [hz1.2.2]
  · exact measure_mono_null (t := ∅) (fun _ ⟨hz1, hz2⟩ ↦ (hz2 ⟨hz1.1, hz1.2.1, hz1.2.2.le⟩).elim)
      (measure_empty (μ := diskArea))

/-- The $\rho$-top half $T_\rho(I)$ of the Carleson square `carlesonSquare a len`. -/
def carlesonTopHalf (ρ a len : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | argProj z ∈ circleArc a len ∧ (1 - ρ) * len < 1 - ‖z‖ ∧ 1 - ‖z‖ ≤ len}

lemma carlesonTopHalf_def (ρ a len : ℝ) :
    carlesonTopHalf ρ a len =
      {z ∈ ball (0 : ℂ) 1 |
        argProj z ∈ circleArc a len ∧ (1 - ρ) * len < 1 - ‖z‖ ∧ 1 - ‖z‖ ≤ len} := rfl

@[simp, grind =] lemma mem_carlesonTopHalf_iff {ρ a len : ℝ} {z : ℂ} :
    z ∈ carlesonTopHalf ρ a len ↔
      z ∈ ball (0 : ℂ) 1 ∧ argProj z ∈ circleArc a len ∧
        (1 - ρ) * len < 1 - ‖z‖ ∧ 1 - ‖z‖ ≤ len := Iff.rfl

/-- Measurability of `carlesonTopHalf ρ a len`. -/
lemma measurableSet_carlesonTopHalf {ρ a len : ℝ} : MeasurableSet (carlesonTopHalf ρ a len) :=
  isOpen_ball.measurableSet.inter <| (measurable_argProj measurableSet_circleArc).inter <|
    (measurableSet_lt measurable_const (measurable_const.sub measurable_norm)).inter
      (measurableSet_le (measurable_const.sub measurable_norm) measurable_const)

/-- Every $\rho$-top half is contained in its ambient Carleson square. -/
lemma carlesonTopHalf_subset_carlesonSquare {ρ a len : ℝ} :
    carlesonTopHalf ρ a len ⊆ carlesonSquare a len := fun _ hz ↦ ⟨hz.1, hz.2.1, hz.2.2.2⟩

/-- Monotonicity of `carlesonTopHalf ρ a len` in the parameter `ρ` when `0 ≤ len`. -/
lemma carlesonTopHalf_mono {ρ₁ ρ₂ a len : ℝ} (hρ : ρ₁ ≤ ρ₂) (hlen : 0 ≤ len) :
    carlesonTopHalf ρ₁ a len ⊆ carlesonTopHalf ρ₂ a len :=
  fun _ ⟨hzb, hza, hz1, hz2⟩ ↦ ⟨hzb, hza,
    (mul_le_mul_of_nonneg_right (by linarith) hlen).trans_lt hz1, hz2⟩

/-- The origin belongs to `carlesonTopHalf ρ a 1` whenever `0 < ρ`. -/
lemma zero_mem_carlesonTopHalf_one (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (0 : ℂ) ∈ carlesonTopHalf ρ a 1 := by
  refine ⟨mem_ball_self one_pos, ?_, by simp; linarith, by simp⟩
  rw [circleArc_len_one, mem_sphere_zero_iff_norm, norm_argProj]

/-! ### Polar integration and exact `diskArea` formulas -/

private lemma circleArc_polar_iff {a len θ : ℝ} (hlen : len ≤ 1) :
    Complex.exp (θ * I) ∈ circleArc a len ↔
      θ / (2 * Real.pi) - ⌊θ / (2 * Real.pi) - a⌋ < a + len := by
  set u := θ / (2 * Real.pi)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp_u : Complex.exp (θ * I) = Complex.exp (2 * Real.pi * I * u) := by
    congr 1; dsimp [u]; push_cast; field_simp
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, ht_eq⟩
    obtain ⟨n, htu⟩ := exp_two_pi_I_mul_eq_iff.mp (hexp_u ▸ ht_eq)
    have hfl : ⌊u - a⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [hfl]; linarith
  · intro hlt
    refine ⟨u - ⌊u - a⌋, ⟨by linarith [Int.floor_le (u - a)], hlt⟩, ?_⟩
    rw [hexp_u, exp_two_pi_I_mul_eq_iff]
    exact ⟨⌊u - a⌋, by ring⟩

private lemma intervalIntegral_circleArc_indicator {a len : ℝ} (hlen0 : 0 ≤ len)
    (hlen1 : len ≤ 1) :
    ∫ θ in -Real.pi..Real.pi,
      (circleArc a len).indicator (1 : ℂ → ℝ) (Complex.exp (θ * I)) = 2 * Real.pi * len := by
  let g : ℝ → ℝ := fun θ ↦ (circleArc a len).indicator (1 : ℂ → ℝ) (Complex.exp (θ * I))
  have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp [g]
    rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * Real.pi * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hshift := hper.intervalIntegral_add_eq (2 * Real.pi * a) (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
    show 2 * Real.pi * a + 2 * Real.pi = 2 * Real.pi * (a + 1) by ring] at hshift
  rw [← hshift, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← integral_Ico_eq_integral_Ioc]
  let I₁ : Set ℝ := Ico (2 * Real.pi * a) (2 * Real.pi * (a + len))
  have hcongr : EqOn g (I₁.indicator (fun _ ↦ (1 : ℝ)))
      (Ico (2 * Real.pi * a) (2 * Real.pi * (a + 1))) := fun θ ⟨hθ1, hθ2⟩ ↦ by
    dsimp [g]
    have hu1 : a ≤ θ / (2 * Real.pi) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hu2 : θ / (2 * Real.pi) < a + 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hfl : ⌊θ / (2 * Real.pi) - a⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by linarith, by norm_num; linarith⟩
    by_cases hmem : θ < 2 * Real.pi * (a + len)
    · have hc : Complex.exp (θ * I) ∈ circleArc a len := by
        rw [circleArc_polar_iff hlen1, hfl, Int.cast_zero, sub_zero]
        exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
      rw [indicator_of_mem hc, indicator_of_mem (show θ ∈ I₁ from ⟨hθ1, hmem⟩)]; rfl
    · have hc : Complex.exp (θ * I) ∉ circleArc a len := by
        rw [circleArc_polar_iff hlen1, hfl, Int.cast_zero, sub_zero]
        exact fun hlt ↦ hmem ((div_lt_iff₀ (by positivity)).mp hlt |>.trans_eq (mul_comm _ _))
      rw [indicator_of_notMem hc, indicator_of_notMem (show θ ∉ I₁ from fun h ↦ hmem h.2)]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr, setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_right.mpr (Ico_subset_Ico_right (by nlinarith [Real.pi_pos])),
    setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ico,
    ENNReal.toReal_ofReal (by nlinarith [Real.pi_pos])]
  ring

private lemma diskArea_annular_sector {a len r₁ r₂ : ℝ} (hlen0 : 0 ≤ len) (hlen1 : len ≤ 1)
    (hr1 : 0 ≤ r₁) (hr12 : r₁ ≤ r₂) (hr2 : r₂ ≤ 1) :
    diskArea {z ∈ ball (0 : ℂ) 1 | argProj z ∈ circleArc a len ∧ r₁ ≤ ‖z‖ ∧ ‖z‖ < r₂} =
      ENNReal.ofReal (len * (r₂ ^ 2 - r₁ ^ 2)) := by
  let S : Set ℂ := {z ∈ ball (0 : ℂ) 1 | argProj z ∈ circleArc a len ∧ r₁ ≤ ‖z‖ ∧ ‖z‖ < r₂}
  have hS_meas : MeasurableSet S := isOpen_ball.measurableSet.inter <|
    (measurable_argProj measurableSet_circleArc).inter <|
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
  have hS_sub : S ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ hz.1
  rw [← ENNReal.ofReal_toReal (measure_ne_top diskArea S)]
  congr 1
  have hreal : (diskArea S).toReal = Real.pi⁻¹ * ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) z := by
    rw [diskArea_def, smul_apply, smul_eq_mul, Measure.restrict_apply hS_meas,
      Set.inter_eq_left.mpr hS_sub, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le), ← Measure.real_def,
      ← integral_indicator_one hS_meas]
    rfl
  have hint : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) volume :=
    ((integrableOn_const (hs := measure_ball_lt_top.ne)).mono_set hS_sub).integrable_indicator
      hS_meas
  rw [hreal, hint.integral_eq_integral_circleMap 0]
  have hcongr_r : EqOn (fun r : ℝ ↦ r • ∫ θ in -Real.pi..Real.pi,
        S.indicator (fun _ ↦ (1 : ℝ)) (circleMap 0 r θ))
      ((Ico r₁ r₂).indicator (fun r : ℝ ↦ (2 * Real.pi * len) * r)) (Ioi 0) := fun r hr ↦ by
    dsimp only; rw [smul_eq_mul]
    have hnorm : ∀ θ : ℝ, ‖(r : ℂ) * Complex.exp (θ * I)‖ = r := fun θ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mem_Ioi.mp hr).le,
        norm_exp_ofReal_mul_I, mul_one]
    by_cases hrmem : r ∈ Ico r₁ r₂
    · rw [indicator_of_mem hrmem]
      have heq_θ : ∀ θ : ℝ, S.indicator (fun _ ↦ (1 : ℝ)) (circleMap 0 r θ) =
          (circleArc a len).indicator (1 : ℂ → ℝ) (Complex.exp (θ * I)) := fun θ ↦ by
        simp only [circleMap, zero_add]
        have hargp : argProj ((r : ℂ) * Complex.exp (θ * I)) = Complex.exp (θ * I) := by
          rw [argProj_mul_ofReal (Complex.exp_ne_zero _) hr, argProj_exp_mul_I]
        by_cases hc : Complex.exp (θ * I) ∈ circleArc a len
        · have hs : (r : ℂ) * Complex.exp (θ * I) ∈ S :=
            ⟨by rw [mem_ball_zero_iff, hnorm]; exact hrmem.2.trans_le hr2, by rwa [hargp],
              by rw [hnorm]; exact hrmem.1, by rw [hnorm]; exact hrmem.2⟩
          rw [indicator_of_mem hs, indicator_of_mem hc]; rfl
        · have hs : (r : ℂ) * Complex.exp (θ * I) ∉ S := fun hs ↦ hc (hargp ▸ hs.2.1)
          rw [indicator_of_notMem hs, indicator_of_notMem hc]
      simp_rw [heq_θ]
      rw [intervalIntegral_circleArc_indicator hlen0 hlen1, mul_comm]
    · rw [indicator_of_notMem hrmem]
      have heq0 : ∀ θ : ℝ, S.indicator (fun _ ↦ (1 : ℝ)) (circleMap 0 r θ) = 0 := fun θ ↦ by
        simp only [circleMap, zero_add]
        have hs : (r : ℂ) * Complex.exp (θ * I) ∉ S := fun hs ↦
          hrmem ⟨hnorm θ ▸ hs.2.2.1, hnorm θ ▸ hs.2.2.2⟩
        exact indicator_of_notMem hs _
      simp [heq0]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_r, setIntegral_indicator measurableSet_Ico]
  have hinter : Ioi (0 : ℝ) ∩ Ico r₁ r₂ =ᵐ[volume] Ioc r₁ r₂ := by
    have h1 : Ici (0 : ℝ) ∩ Ico r₁ r₂ = Ico r₁ r₂ :=
      Set.inter_eq_right.mpr fun _ hr ↦ hr1.trans hr.1
    calc Ioi (0 : ℝ) ∩ Ico r₁ r₂
        =ᵐ[volume] Ici (0 : ℝ) ∩ Ico r₁ r₂ := EventuallyEqSet.inter Ioi_ae_eq_Ici .rfl
      _ = Ico r₁ r₂ := h1
      _ =ᵐ[volume] Ioc r₁ r₂ := Ico_ae_eq_Ioc
  rw [setIntegral_congr_set hinter, ← intervalIntegral.integral_of_le hr12,
    intervalIntegral.integral_const_mul, integral_id]
  field_simp [Real.pi_ne_zero]

/-- Exact `diskArea` formula for any Carleson square `carlesonSquare a len` with `0 ≤ len ≤ 1`. -/
theorem diskArea_carlesonSquare {a len : ℝ} (hlen0 : 0 ≤ len) (hlen1 : len ≤ 1) :
    diskArea (carlesonSquare a len) = ENNReal.ofReal (len * (1 - (1 - len) ^ 2)) := by
  have heq : carlesonSquare a len =
      {z ∈ ball (0 : ℂ) 1 | argProj z ∈ circleArc a len ∧ 1 - len ≤ ‖z‖ ∧ ‖z‖ < 1} := by
    ext z; simp only [mem_carlesonSquare_iff, mem_ball_zero_iff, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith, h1⟩,
      fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, by linarith⟩⟩
  rw [heq, diskArea_annular_sector hlen0 hlen1 (by linarith) (by linarith) le_rfl]
  ring_nf

/-- Exact `diskArea` formula for `carlesonTopHalf ρ a len` with `0 ≤ ρ ≤ 1` and `0 ≤ len ≤ 1`. -/
theorem diskArea_carlesonTopHalf {ρ a len : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hlen0 : 0 ≤ len) (hlen1 : len ≤ 1) :
    diskArea (carlesonTopHalf ρ a len) =
      ENNReal.ofReal (len * ((1 - (1 - ρ) * len) ^ 2 - (1 - len) ^ 2)) := by
  have heq : carlesonTopHalf ρ a len =
      {z ∈ ball (0 : ℂ) 1 |
        argProj z ∈ circleArc a len ∧ 1 - len ≤ ‖z‖ ∧ ‖z‖ < 1 - (1 - ρ) * len} := by
    ext z; simp only [mem_carlesonTopHalf_iff, mem_ball_zero_iff, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, by linarith, by linarith⟩⟩
  rw [heq, diskArea_annular_sector hlen0 hlen1 (by linarith) (by nlinarith) (by nlinarith)]

/-- Sharp upper bound `diskArea (carlesonSquare a len) ≤ 4 * diskArea (carlesonTopHalf (1/2) a len)`
for `0 ≤ len ≤ 1`. -/
theorem diskArea_carlesonSquare_le_four_mul_topHalf {a len : ℝ} (hlen0 : 0 ≤ len)
    (hlen1 : len ≤ 1) :
    diskArea (carlesonSquare a len) ≤ 4 * diskArea (carlesonTopHalf (1 / 2) a len) := by
  rw [diskArea_carlesonSquare hlen0 hlen1,
    diskArea_carlesonTopHalf (by norm_num) (by norm_num) hlen0 hlen1,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiff : 4 * (len * ((1 - (1 - 1 / 2) * len) ^ 2 - (1 - len) ^ 2)) -
      len * (1 - (1 - len) ^ 2) = len ^ 2 * (2 - 2 * len) := by ring
  nlinarith [sq_nonneg len]

/-- Sharp lower bound `2 * diskArea (carlesonTopHalf (1/2) a len) ≤ diskArea (carlesonSquare a len)`
for `0 ≤ len ≤ 1`. -/
theorem two_mul_diskArea_topHalf_le_carlesonSquare {a len : ℝ} (hlen0 : 0 ≤ len)
    (hlen1 : len ≤ 1) :
    2 * diskArea (carlesonTopHalf (1 / 2) a len) ≤ diskArea (carlesonSquare a len) := by
  rw [diskArea_carlesonSquare hlen0 hlen1,
    diskArea_carlesonTopHalf (by norm_num) (by norm_num) hlen0 hlen1,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiff : len * (1 - (1 - len) ^ 2) -
      2 * (len * ((1 - (1 - 1 / 2) * len) ^ 2 - (1 - len) ^ 2)) = len ^ 3 / 2 := by ring
  linarith [pow_nonneg hlen0 3]

/-- Parent-child Carleson-square area doubling:
`diskArea (carlesonSquare a (2 * len)) ≤ 4 * diskArea (carlesonSquare b len)` whenever
`0 ≤ len` and `2 * len ≤ 1`. -/
theorem diskArea_carlesonSquare_two_mul_le (a b : ℝ) {len : ℝ} (hlen0 : 0 ≤ len)
    (hlen2 : 2 * len ≤ 1) :
    diskArea (carlesonSquare a (2 * len)) ≤ 4 * diskArea (carlesonSquare b len) := by
  rw [diskArea_carlesonSquare (by linarith) hlen2, diskArea_carlesonSquare hlen0 (by linarith),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiff : 4 * (len * (1 - (1 - len) ^ 2)) - 2 * len * (1 - (1 - 2 * len) ^ 2) =
      4 * len ^ 3 := by ring
  linarith [pow_nonneg hlen0 3]

lemma diskArea_carlesonSquare_pos {a len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1) :
    0 < diskArea (carlesonSquare a len) := by
  rw [diskArea_carlesonSquare hlen0.le hlen1, ENNReal.ofReal_pos,
    show len * (1 - (1 - len) ^ 2) = len ^ 2 * (2 - len) by ring]
  exact mul_pos (sq_pos_of_pos hlen0) (by linarith)

/-! ### Point-associated circle arcs and top-half unions -/

/-- Normalized argument turn of `z : ℂ` in `[0, 1)`, satisfying
`exp (2 * π * I * argTurn z) = argProj z`. -/
noncomputable def argTurn (z : ℂ) : ℝ :=
  if (argProj z).arg < 0 then (argProj z).arg / (2 * Real.pi) + 1
  else (argProj z).arg / (2 * Real.pi)

lemma argTurn_def (z : ℂ) :
    argTurn z = if (argProj z).arg < 0 then (argProj z).arg / (2 * Real.pi) + 1
      else (argProj z).arg / (2 * Real.pi) := rfl

lemma argTurn_mem_Ico (z : ℂ) : argTurn z ∈ Ico (0 : ℝ) 1 := by
  rw [argTurn_def]
  have hlo : -Real.pi < (argProj z).arg := neg_pi_lt_arg (argProj z)
  have hhi : (argProj z).arg ≤ Real.pi := arg_le_pi (argProj z)
  split_ifs with hneg
  · exact ⟨by have : -(1 / 2 : ℝ) < (argProj z).arg / (2 * Real.pi) :=
        (lt_div_iff₀ (by positivity)).mpr (by linarith); linarith,
      by linarith [div_neg_of_neg_of_pos hneg (by positivity : (0 : ℝ) < 2 * Real.pi)]⟩
  · push Not at hneg
    exact ⟨div_nonneg hneg (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

@[simp, grind =]
lemma exp_two_pi_I_mul_argTurn (z : ℂ) :
    Complex.exp (2 * Real.pi * I * argTurn z) = argProj z := by
  have harg : Complex.exp ((argProj z).arg * I) = argProj z := by
    have h := norm_mul_exp_arg_mul_I (argProj z)
    rwa [norm_argProj, Complex.ofReal_one, one_mul] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [argTurn_def]; split_ifs
  · rw [show 2 * (Real.pi : ℂ) * I * (((argProj z).arg / (2 * Real.pi) + 1 : ℝ) : ℂ) =
        ((argProj z).arg : ℂ) * I + 2 * Real.pi * I by push_cast; field_simp,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, harg]
  · rw [show 2 * (Real.pi : ℂ) * I * (((argProj z).arg / (2 * Real.pi) : ℝ) : ℂ) =
        ((argProj z).arg : ℂ) * I by push_cast; field_simp, harg]

/-- Uniqueness of `argTurn z` as the turn in `Ico 0 1` representing `argProj z`. -/
lemma eq_argTurn_of_mem_Ico {z : ℂ} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hexp : Complex.exp (2 * Real.pi * I * t) = argProj z) :
    t = argTurn z := by
  obtain ⟨n, htn⟩ := exp_two_pi_I_mul_eq_iff.mp (hexp.trans (exp_two_pi_I_mul_argTurn z).symm)
  have ha := argTurn_mem_Ico z
  have hlo : (-1 : ℤ) < n := by exact_mod_cast (by linarith [ht.1, ha.2] : (-1 : ℝ) < n)
  have hhi : n < 1 := by exact_mod_cast (by linarith [ht.2, ha.1] : (n : ℝ) < 1)
  have hn0 : n = 0 := by omega
  subst hn0; simpa using htn

lemma circleArc_add_int (a : ℝ) (k : ℤ) (len : ℝ) :
    circleArc (a + k) len = circleArc a len := by
  ext ζ; simp only [mem_circleArc_iff, mem_Ico]
  exact ⟨fun ⟨t, ⟨ht1, ht2⟩, hζ⟩ ↦ ⟨t - k, ⟨by linarith, by linarith⟩,
      hζ.trans (exp_two_pi_I_mul_eq_iff.mpr ⟨k, by ring⟩)⟩,
    fun ⟨t, ⟨ht1, ht2⟩, hζ⟩ ↦ ⟨t + k, ⟨by linarith, by linarith⟩,
      hζ.trans (exp_two_pi_I_mul_eq_iff.mpr ⟨-k, by push_cast; ring⟩)⟩⟩

/-- Starting turn of the circle arc centered at `argProj z` of normalized length `1 - ‖z‖`. -/
noncomputable def pointArcStart (z : ℂ) : ℝ := argTurn z - (1 - ‖z‖) / 2

lemma pointArcStart_def (z : ℂ) : pointArcStart z = argTurn z - (1 - ‖z‖) / 2 := rfl

/-- The normalized circle arc $I_z$ centered at `argProj z` of length `1 - ‖z‖`. -/
noncomputable def pointArc (z : ℂ) : Set ℂ := circleArc (pointArcStart z) (1 - ‖z‖)

lemma pointArc_def (z : ℂ) : pointArc z = circleArc (pointArcStart z) (1 - ‖z‖) := rfl

/-- Every `z ∈ ball 0 1` belongs to the `1 / 2`-top half of its associated arc `pointArc z`. -/
lemma mem_carlesonTopHalf_pointArc {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    z ∈ carlesonTopHalf (1 / 2) (pointArcStart z) (1 - ‖z‖) := by
  have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  exact ⟨hz, ⟨argTurn z, ⟨by rw [pointArcStart_def]; linarith,
    by rw [pointArcStart_def]; linarith⟩, (exp_two_pi_I_mul_argTurn z).symm⟩, by linarith, le_rfl⟩

/-- A subset `Ω ⊆ ℂ` is a union of Carleson `1 / 2`-top halves over circle arcs of length in
`(0, 1]`. -/
def IsUnionOfTopHalves (Ω : Set ℂ) : Prop :=
  ∃ S : Set (ℝ × ℝ), (∀ p ∈ S, 0 < p.2 ∧ p.2 ≤ 1) ∧
    Ω = ⋃ p ∈ S, carlesonTopHalf (1 / 2) p.1 p.2

lemma isUnionOfTopHalves_def (Ω : Set ℂ) :
    IsUnionOfTopHalves Ω = (∃ S : Set (ℝ × ℝ), (∀ p ∈ S, 0 < p.2 ∧ p.2 ≤ 1) ∧
      Ω = ⋃ p ∈ S, carlesonTopHalf (1 / 2) p.1 p.2) := rfl

@[simp, grind =] lemma isUnionOfTopHalves_iff {Ω : Set ℂ} :
    IsUnionOfTopHalves Ω ↔ ∃ S : Set (ℝ × ℝ), (∀ p ∈ S, 0 < p.2 ∧ p.2 ≤ 1) ∧
      Ω = ⋃ p ∈ S, carlesonTopHalf (1 / 2) p.1 p.2 := Iff.rfl

/-- `IsUnionOfTopHalves Ω` is equivalent to `Ω` being a union of point-centered Carleson top halves
`carlesonTopHalf (1 / 2) (pointArcStart z) (1 - ‖z‖)` over a subset `C ⊆ ball 0 1`. -/
theorem isUnionOfTopHalves_iff_exists_centers {Ω : Set ℂ} :
    IsUnionOfTopHalves Ω ↔
      ∃ C ⊆ ball (0 : ℂ) 1, Ω = ⋃ z ∈ C, carlesonTopHalf (1 / 2) (pointArcStart z) (1 - ‖z‖) := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    let centerOf : ℝ × ℝ → ℂ := fun p ↦
      if p.2 = 1 then 0 else ((1 - p.2 : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (p.1 + p.2 / 2) : ℝ) : ℂ) * I)
    refine ⟨centerOf '' S, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩; dsimp [centerOf]; split_ifs with hp1
      · exact mem_ball_self one_pos
      · have hp_lt : p.2 < 1 := lt_of_le_of_ne (hS p hp).2 hp1
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          norm_exp_ofReal_mul_I, mul_one]
        linarith [(hS p hp).1]
    · rw [biUnion_image]; refine iUnion₂_congr fun p hp ↦ ?_
      dsimp [centerOf]; split_ifs with hp1
      · rw [hp1, norm_zero, sub_zero]; ext w
        simp [carlesonTopHalf_def, circleArc_len_one, norm_argProj]
      · have hp_lt : p.2 < 1 := lt_of_le_of_ne (hS p hp).2 hp1
        let c : ℝ := p.1 + p.2 / 2
        let z : ℂ := ((1 - p.2 : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * c : ℝ) : ℂ) * I)
        change carlesonTopHalf (1 / 2) p.1 p.2 = carlesonTopHalf (1 / 2) (pointArcStart z) (1 - ‖z‖)
        have hlen_eq : 1 - ‖z‖ = p.2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            norm_exp_ofReal_mul_I, mul_one]; ring
        have hargp : argProj z = Complex.exp (2 * Real.pi * I * (c : ℂ)) := by
          rw [argProj_mul_ofReal (Complex.exp_ne_zero _) (by linarith), argProj_exp_mul_I]
          congr 1; push_cast; ring
        have hturn : argTurn z = c - ⌊c⌋ := (eq_argTurn_of_mem_Ico
          ⟨sub_nonneg.mpr (Int.floor_le c), by linarith [Int.lt_floor_add_one c]⟩
          (hargp ▸ exp_two_pi_I_mul_eq_iff.mpr ⟨-⌊c⌋, by push_cast; ring⟩)).symm
        have hstart : pointArcStart z = p.1 + ((-⌊c⌋ : ℤ) : ℝ) := by
          rw [pointArcStart_def, hlen_eq, hturn, Int.cast_neg]
          linarith [show c = p.1 + p.2 / 2 from rfl]
        rw [hlen_eq]; ext w; simp only [mem_carlesonTopHalf_iff, hstart, circleArc_add_int]
  · rintro ⟨C, hC, rfl⟩
    exact ⟨(fun z : ℂ ↦ (pointArcStart z, 1 - ‖z‖)) '' C,
      by rintro _ ⟨z, hz, rfl⟩; exact ⟨sub_pos.mpr (mem_ball_zero_iff.mp (hC hz)),
        by linarith [norm_nonneg z]⟩, by rw [biUnion_image]⟩

/-! ### Rotated dyadic grids, unique top-half tiling, and dyadic hyperbolic distance -/

/-- Dyadic circle arc of generation `n` and index `k` in $\mathcal{D}(\alpha)$, starting at
`α + k / 2 ^ n` with normalized length `2⁻¹ ^ n`. -/
noncomputable def dyadicArc (α : ℝ) (n k : ℕ) : Set ℂ :=
  circleArc (α + (k : ℝ) / (2 : ℝ) ^ n) ((2 : ℝ)⁻¹ ^ n)

lemma dyadicArc_def (α : ℝ) (n k : ℕ) :
    dyadicArc α n k = circleArc (α + (k : ℝ) / (2 : ℝ) ^ n) ((2 : ℝ)⁻¹ ^ n) := rfl

/-- Carleson square associated with `dyadicArc α n k`. -/
noncomputable def dyadicSquare (α : ℝ) (n k : ℕ) : Set ℂ :=
  carlesonSquare (α + (k : ℝ) / (2 : ℝ) ^ n) ((2 : ℝ)⁻¹ ^ n)

lemma dyadicSquare_def (α : ℝ) (n k : ℕ) :
    dyadicSquare α n k = carlesonSquare (α + (k : ℝ) / (2 : ℝ) ^ n) ((2 : ℝ)⁻¹ ^ n) := rfl

/-- $\rho$-top half associated with `dyadicArc α n k`. -/
noncomputable def dyadicTopHalf (α ρ : ℝ) (n k : ℕ) : Set ℂ :=
  carlesonTopHalf ρ (α + (k : ℝ) / (2 : ℝ) ^ n) ((2 : ℝ)⁻¹ ^ n)

lemma dyadicTopHalf_def (α ρ : ℝ) (n k : ℕ) :
    dyadicTopHalf α ρ n k = carlesonTopHalf ρ (α + (k : ℝ) / (2 : ℝ) ^ n) ((2 : ℝ)⁻¹ ^ n) := rfl

/-- Every dyadic arc splits into its two dyadic children of generation `n + 1`. -/
theorem dyadicArc_eq_union_children (α : ℝ) (n j : ℕ) :
    dyadicArc α n j = dyadicArc α (n + 1) (2 * j) ∪ dyadicArc α (n + 1) (2 * j + 1) := by
  simp only [dyadicArc_def, circleArc_def]
  have h1 : α + ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = α + (j : ℝ) / (2 : ℝ) ^ n := by
    push_cast; rw [pow_succ']; field_simp
  have h2 : α + ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) + (2 : ℝ)⁻¹ ^ (n + 1) =
      α + ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by push_cast; rw [inv_pow]; field_simp; ring
  have h3 : α + ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) + (2 : ℝ)⁻¹ ^ (n + 1) =
      α + (j : ℝ) / (2 : ℝ) ^ n + (2 : ℝ)⁻¹ ^ n := by
    push_cast; rw [inv_pow, inv_pow, pow_succ']; field_simp; ring
  ext ζ; simp only [mem_ofPred_eq, mem_union]; constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases hmid : t < α + ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
    · exact Or.inl ⟨t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
    · exact Or.inr ⟨t, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨t, ⟨by linarith [ht.1],
        by linarith [ht.2, show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 1) by positivity]⟩, rfl⟩
    · exact ⟨t, ⟨by linarith [ht.1, show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 1) by positivity],
        by linarith [ht.2]⟩, rfl⟩

/-- Distinct dyadic arcs of the same generation `n` with indices `< 2 ^ n` are disjoint. -/
theorem disjoint_dyadicArc (α : ℝ) {n k₁ k₂ : ℕ} (hk₁ : k₁ < 2 ^ n) (hk₂ : k₂ < 2 ^ n)
    (hne : k₁ ≠ k₂) :
    Disjoint (dyadicArc α n k₁) (dyadicArc α n k₂) := by
  rw [Set.disjoint_left]
  rintro ζ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
  obtain ⟨m, htt⟩ := exp_two_pi_I_mul_eq_iff.mp heq
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hbd : ∀ {k : ℕ} {t : ℝ}, k < 2 ^ n →
      t ∈ Ico (α + (k : ℝ) / (2 : ℝ) ^ n) (α + (k : ℝ) / (2 : ℝ) ^ n + (2 : ℝ)⁻¹ ^ n) →
        α ≤ t ∧ t < α + 1 := fun {k t} hk ht ↦ by
    have hk_r : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt hk
    have hsum : (k : ℝ) / (2 : ℝ) ^ n + (2 : ℝ)⁻¹ ^ n ≤ 1 := by
      rw [inv_pow, show (k : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ n)⁻¹ = ((k : ℝ) + 1) / (2 : ℝ) ^ n by
        field_simp, div_le_one hp]
      exact hk_r
    exact ⟨by linarith [ht.1, show (0 : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ n by positivity],
      by linarith [ht.2]⟩
  obtain ⟨ht₁_lo, ht₁_hi⟩ := hbd hk₁ ht₁
  obtain ⟨ht₂_lo, ht₂_hi⟩ := hbd hk₂ ht₂
  have hm_lo : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
  have hm_hi : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
  have hm0 : m = 0 := by omega
  subst hm0; simp only [Int.cast_zero, add_zero] at htt; subst htt
  have hsep : ∀ {a b : ℕ}, a < b → α + (a : ℝ) / (2 : ℝ) ^ n + (2 : ℝ)⁻¹ ^ n ≤
      α + (b : ℝ) / (2 : ℝ) ^ n := fun {a b} hab ↦ by
    have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
    rw [inv_pow]
    linarith [div_le_div_of_nonneg_right hle hp.le,
      show (a : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ n)⁻¹ = ((a : ℝ) + 1) / (2 : ℝ) ^ n by field_simp]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hsep hlt, ht₁.2, ht₂.1]
  · linarith [hsep hgt, ht₂.2, ht₁.1]

/-- The two immediate dyadic children of `dyadicArc α n j` are disjoint whenever `j < 2 ^ n`. -/
lemma disjoint_dyadicArc_children (α : ℝ) {n j : ℕ} (hj : j < 2 ^ n) :
    Disjoint (dyadicArc α (n + 1) (2 * j)) (dyadicArc α (n + 1) (2 * j + 1)) :=
  disjoint_dyadicArc α (by rw [pow_succ']; omega) (by rw [pow_succ']; omega) (by omega)

lemma dyadicArc_child_subset_parent (α : ℝ) (n k : ℕ) :
    dyadicArc α (n + 1) k ⊆ dyadicArc α n (k / 2) := by
  rw [dyadicArc_eq_union_children α n (k / 2)]
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · nth_rw 1 [show k = 2 * (k / 2) by omega]; exact Set.subset_union_left
  · nth_rw 1 [show k = 2 * (k / 2) + 1 by omega]; exact Set.subset_union_right

lemma dyadicArc_subset_ancestor (α : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∀ k : ℕ, dyadicArc α n k ⊆ dyadicArc α m (k / 2 ^ (n - m)) := by
  induction n, hmn using Nat.le_induction with
  | base => intro k; simp
  | succ n _ ih =>
    intro k
    have hdiv : k / 2 / 2 ^ (n - m) = k / 2 ^ (n + 1 - m) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show n + 1 - m = n - m + 1 by omega]
    exact (dyadicArc_child_subset_parent α n k).trans (by simpa [hdiv] using ih (k / 2))

/-- Every dyadic Carleson square of generation `n + 1` is contained in its parent square. -/
theorem dyadicSquare_subset_parent (α : ℝ) (n k : ℕ) :
    dyadicSquare α (n + 1) k ⊆ dyadicSquare α n (k / 2) := by
  intro z ⟨hzb, hza, hzr⟩
  refine ⟨hzb, dyadicArc_child_subset_parent α n k hza, hzr.trans ?_⟩
  rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity]

/-- Decomposition of the dyadic `3 / 4`-top half into the `1 / 2`-top half and those of its two
immediate children. -/
theorem dyadicTopHalf_three_quarters_eq_union (α : ℝ) (n j : ℕ) :
    dyadicTopHalf α (3 / 4) n j =
      dyadicTopHalf α (1 / 2) n j ∪ dyadicTopHalf α (1 / 2) (n + 1) (2 * j) ∪
        dyadicTopHalf α (1 / 2) (n + 1) (2 * j + 1) := by
  ext z; simp only [Set.mem_union, dyadicTopHalf_def, mem_carlesonTopHalf_iff]
  have harc := Set.ext_iff.mp (dyadicArc_eq_union_children α n j) (argProj z)
  simp only [dyadicArc_def, Set.mem_union] at harc
  have hlen : (2 : ℝ)⁻¹ ^ (n + 1) = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n := by rw [pow_succ']; ring
  have h34 : (1 - 3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n = (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) := by
    rw [hlen]; ring
  have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  constructor
  · rintro ⟨hzb, hza, hz1, hz2⟩
    by_cases hmid : (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n < 1 - ‖z‖
    · exact Or.inl (Or.inl ⟨hzb, hza, hmid, hz2⟩)
    · push Not at hmid
      rcases harc.mp hza with hleft | hright
      · exact Or.inl (Or.inr ⟨hzb, hleft, by linarith [h34], by linarith [hlen]⟩)
      · exact Or.inr ⟨hzb, hright, by linarith [h34], by linarith [hlen]⟩
  · rintro ((⟨hzb, hza, hz1, hz2⟩ | ⟨hzb, hza, hz1, hz2⟩) | ⟨hzb, hza, hz1, hz2⟩)
    · exact ⟨hzb, hza, by linarith, hz2⟩
    · exact ⟨hzb, harc.mpr (Or.inl hza), by linarith [h34], by linarith [hlen]⟩
    · exact ⟨hzb, harc.mpr (Or.inr hza), by linarith [h34], by linarith [hlen]⟩

/-- Generation index `dyadicGen z : ℕ` of the unique dyadic top half containing `z ∈ ball 0 1`,
depending solely on `‖z‖` (equal to `0` outside `ball 0 1` or when `1 / 2 < 1 - ‖z‖`). -/
noncomputable def dyadicGen (z : ℂ) : ℕ :=
  if hz : ‖z‖ < 1 then
    Nat.find (p := fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) < 1 - ‖z‖) <| by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hz) (by norm_num : (2 : ℝ)⁻¹ < 1)
      exact ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n))
        hn⟩
  else 0

lemma dyadicGen_def (z : ℂ) :
    dyadicGen z = if hz : ‖z‖ < 1 then
      Nat.find (p := fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) < 1 - ‖z‖) <| by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hz) (by norm_num : (2 : ℝ)⁻¹ < 1)
        exact ⟨n, lt_of_le_of_lt
          (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n)) hn⟩
      else 0 := rfl

@[simp, grind =]
lemma dyadicGen_zero : dyadicGen 0 = 0 := by
  have hz : ‖(0 : ℂ)‖ < 1 := by simp
  rw [dyadicGen_def, dite_eq_left_of_eq_true (eq_true hz)]
  exact Nat.le_zero.mp (Nat.find_min' _ (by norm_num))

lemma dyadicGen_radial_spec {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ dyadicGen z < 1 - ‖z‖ ∧
      1 - ‖z‖ ≤ (2 : ℝ)⁻¹ ^ dyadicGen z := by
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) < 1 - ‖z‖ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hlt) (by norm_num : (2 : ℝ)⁻¹ < 1)
    exact ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n))
      hn⟩
  have hgen : dyadicGen z = Nat.find hex := by
    rw [dyadicGen_def, dite_eq_left_of_eq_true (eq_true hlt)]
  refine ⟨?_, ?_⟩
  · rw [hgen, show (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ Nat.find hex = (2 : ℝ)⁻¹ ^ (Nat.find hex + 1) by
        rw [pow_succ']; ring]
    exact Nat.find_spec hex
  · rw [hgen]
    rcases eq_or_ne (Nat.find hex) 0 with h0 | hpos
    · rw [h0, pow_zero]; linarith [norm_nonneg z]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      rw [hm]; exact not_lt.mp (Nat.find_min hex (by omega))

/-- Angular index `dyadicIdx α z : ℕ` in `{0, ..., 2 ^ (dyadicGen z) - 1}` of the unique dyadic
top half in $\mathcal{D}(\alpha)$ containing `z ∈ ball 0 1`. -/
noncomputable def dyadicIdx (α : ℝ) (z : ℂ) : ℕ :=
  ⌊(argTurn z - α - ⌊argTurn z - α⌋) * (2 : ℝ) ^ dyadicGen z⌋₊

lemma dyadicIdx_def (α : ℝ) (z : ℂ) :
    dyadicIdx α z = ⌊(argTurn z - α - ⌊argTurn z - α⌋) * (2 : ℝ) ^ dyadicGen z⌋₊ := rfl

lemma dyadicIdx_lt_two_pow (α : ℝ) (z : ℂ) : dyadicIdx α z < 2 ^ dyadicGen z := by
  rw [dyadicIdx_def]
  set f := argTurn z - α - ⌊argTurn z - α⌋
  have hp : (0 : ℝ) < (2 : ℝ) ^ dyadicGen z := by positivity
  rw [Nat.floor_lt (mul_nonneg (sub_nonneg.mpr (Int.floor_le _)) hp.le)]
  calc f * (2 : ℝ) ^ dyadicGen z
      < 1 * (2 : ℝ) ^ dyadicGen z :=
        mul_lt_mul_of_pos_right (by linarith [Int.lt_floor_add_one (argTurn z - α)]) hp
    _ = ((2 ^ dyadicGen z : ℕ) : ℝ) := by push_cast; ring

/-- Every `z ∈ ball 0 1` belongs to `dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z)`. -/
theorem mem_dyadicTopHalf_dyadicGen_dyadicIdx (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    z ∈ dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z) := by
  obtain ⟨hr1, hr2⟩ := dyadicGen_radial_spec hz
  refine ⟨hz, ?_, hr1, hr2⟩
  let n := dyadicGen z
  let f := argTurn z - α - ⌊argTurn z - α⌋
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hk_le : (dyadicIdx α z : ℝ) ≤ f * (2 : ℝ) ^ n :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr (Int.floor_le _)) hp.le)
  have hk_lt : f * (2 : ℝ) ^ n < (dyadicIdx α z : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨α + f, ⟨by linarith [(div_le_iff₀ hp).mpr hk_le], ?_⟩, ?_⟩
  · have : f < (dyadicIdx α z : ℝ) / (2 : ℝ) ^ n + (2 : ℝ)⁻¹ ^ n := by
      rw [inv_pow, show (dyadicIdx α z : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ n)⁻¹ =
        ((dyadicIdx α z : ℝ) + 1) / (2 : ℝ) ^ n by field_simp, lt_div_iff₀ hp]
      exact hk_lt
    linarith
  · rw [← exp_two_pi_I_mul_argTurn z]
    exact exp_two_pi_I_mul_eq_iff.mpr ⟨⌊argTurn z - α⌋,
      by linarith [show f = argTurn z - α - ⌊argTurn z - α⌋ from rfl]⟩

/-- Uniqueness of the dyadic `1 / 2`-top half containing `z ∈ ball 0 1`. -/
theorem eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf {α : ℝ} {z : ℂ} {n k : ℕ}
    (hk : k < 2 ^ n) (hz : z ∈ dyadicTopHalf α (1 / 2) n k) :
    n = dyadicGen z ∧ k = dyadicIdx α z := by
  obtain ⟨hzb, hza, hr1, hr2⟩ := hz
  obtain ⟨hr1', hr2'⟩ := dyadicGen_radial_spec hzb
  have hn : n = dyadicGen z := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ)⁻¹ ^ dyadicGen z ≤ (2 : ℝ)⁻¹ ^ (n + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
      linarith [show (2 : ℝ)⁻¹ ^ (n + 1) = (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n by rw [pow_succ']; ring]
    · have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (dyadicGen z + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hgt
      linarith [show (2 : ℝ)⁻¹ ^ (dyadicGen z + 1) =
        (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ dyadicGen z by rw [pow_succ']; ring]
  subst hn; refine ⟨rfl, ?_⟩
  by_contra hkne
  exact Set.disjoint_left.mp (disjoint_dyadicArc α hk (dyadicIdx_lt_two_pow α z) hkne)
    hza (mem_dyadicTopHalf_dyadicGen_dyadicIdx α hzb).2.1

/-- Exact existence and uniqueness of the dyadic `1 / 2`-top half containing `z ∈ ball 0 1`. -/
theorem existsUnique_mem_dyadicTopHalf (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃! p : ℕ × ℕ, p.2 < 2 ^ p.1 ∧ z ∈ dyadicTopHalf α (1 / 2) p.1 p.2 := by
  refine ⟨(dyadicGen z, dyadicIdx α z),
    ⟨dyadicIdx_lt_two_pow α z, mem_dyadicTopHalf_dyadicGen_dyadicIdx α hz⟩, ?_⟩
  rintro ⟨n, k⟩ ⟨hk, hmem⟩
  obtain ⟨rfl, rfl⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hk hmem; rfl

/-- Generation of the least common dyadic ancestor $P_{\mathcal{D}(\alpha)}(\mathcal{I}_z,
\mathcal{I}_\zeta)$ of the top-half tiles of `z` and `ζ`. -/
noncomputable def dyadicLCAGen (α : ℝ) (z ζ : ℂ) : ℕ :=
  Finset.sup (Finset.filter
    (fun m ↦ dyadicIdx α z / 2 ^ (dyadicGen z - m) = dyadicIdx α ζ / 2 ^ (dyadicGen ζ - m))
    (Finset.Iic (min (dyadicGen z) (dyadicGen ζ)))) id

lemma dyadicLCAGen_def (α : ℝ) (z ζ : ℂ) :
    dyadicLCAGen α z ζ = Finset.sup (Finset.filter
      (fun m ↦ dyadicIdx α z / 2 ^ (dyadicGen z - m) = dyadicIdx α ζ / 2 ^ (dyadicGen ζ - m))
      (Finset.Iic (min (dyadicGen z) (dyadicGen ζ)))) id := rfl

lemma dyadicLCAGen_le_min (α : ℝ) (z ζ : ℂ) :
    dyadicLCAGen α z ζ ≤ min (dyadicGen z) (dyadicGen ζ) := by
  rw [dyadicLCAGen_def]
  exact Finset.sup_le fun _ hm ↦ Finset.mem_Iic.mp (Finset.mem_filter.mp hm).1

lemma dyadicLCAGen_spec (α : ℝ) (z ζ : ℂ) :
    dyadicIdx α z / 2 ^ (dyadicGen z - dyadicLCAGen α z ζ) =
      dyadicIdx α ζ / 2 ^ (dyadicGen ζ - dyadicLCAGen α z ζ) := by
  let S := Finset.filter
    (fun m ↦ dyadicIdx α z / 2 ^ (dyadicGen z - m) = dyadicIdx α ζ / 2 ^ (dyadicGen ζ - m))
    (Finset.Iic (min (dyadicGen z) (dyadicGen ζ)))
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _),
    by simp [Nat.div_eq_of_lt (dyadicIdx_lt_two_pow α z),
      Nat.div_eq_of_lt (dyadicIdx_lt_two_pow α ζ)]⟩
  obtain ⟨m, hmS, hmsup⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
  have heq : dyadicLCAGen α z ζ = m := by simpa [dyadicLCAGen_def, S] using hmsup
  rw [heq]; exact (Finset.mem_filter.mp hmS).2

lemma le_dyadicLCAGen {α : ℝ} {z ζ : ℂ} {m : ℕ}
    (hm : m ≤ min (dyadicGen z) (dyadicGen ζ))
    (hdiv : dyadicIdx α z / 2 ^ (dyadicGen z - m) = dyadicIdx α ζ / 2 ^ (dyadicGen ζ - m)) :
    m ≤ dyadicLCAGen α z ζ := by
  rw [dyadicLCAGen_def]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hm, hdiv⟩)

/-- The dyadic hyperbolic pseudometric $\beta_{\mathcal{D}(\alpha)}(z, \zeta)$, equal to the
tree depth from the least common dyadic ancestor of $\mathcal{I}_z$ and $\mathcal{I}_\zeta$ to the
deeper generation. -/
noncomputable def dyadicHyperbolicDist (α : ℝ) (z ζ : ℂ) : ℝ :=
  ((max (dyadicGen z) (dyadicGen ζ) - dyadicLCAGen α z ζ : ℕ) : ℝ)

lemma dyadicHyperbolicDist_def (α : ℝ) (z ζ : ℂ) :
    dyadicHyperbolicDist α z ζ =
      ((max (dyadicGen z) (dyadicGen ζ) - dyadicLCAGen α z ζ : ℕ) : ℝ) := rfl

lemma dyadicHyperbolicDist_nonneg (α : ℝ) (z ζ : ℂ) : 0 ≤ dyadicHyperbolicDist α z ζ :=
  Nat.cast_nonneg _

/-- Symmetry of `dyadicHyperbolicDist`. -/
theorem dyadicHyperbolicDist_comm (α : ℝ) (z ζ : ℂ) :
    dyadicHyperbolicDist α z ζ = dyadicHyperbolicDist α ζ z := by
  have hlca : dyadicLCAGen α z ζ = dyadicLCAGen α ζ z := by
    rw [dyadicLCAGen_def, dyadicLCAGen_def, min_comm]; congr 1; ext m; simp [eq_comm]
  rw [dyadicHyperbolicDist_def, dyadicHyperbolicDist_def, max_comm, hlca]

/-- Vanishing of `dyadicHyperbolicDist` on the diagonal. -/
@[simp, grind =]
theorem dyadicHyperbolicDist_self (α : ℝ) (z : ℂ) : dyadicHyperbolicDist α z z = 0 := by
  have hlca : dyadicLCAGen α z z = dyadicGen z :=
    le_antisymm (by simpa using dyadicLCAGen_le_min α z z) (le_dyadicLCAGen (by simp) rfl)
  simp [dyadicHyperbolicDist_def, hlca]

/-- Closed form `dyadicHyperbolicDist α z 0 = dyadicGen z`. -/
@[simp, grind =]
theorem dyadicHyperbolicDist_zero_right (α : ℝ) (z : ℂ) :
    dyadicHyperbolicDist α z 0 = (dyadicGen z : ℝ) := by
  have hlca : dyadicLCAGen α z 0 = 0 := by
    have hle := dyadicLCAGen_le_min α z 0
    simpa only [dyadicGen_zero, min_zero, Nat.le_zero] using hle
  simp [dyadicHyperbolicDist_def, hlca]

/-- Logarithmic-ratio representation of `dyadicHyperbolicDist α z ζ`. -/
theorem dyadicHyperbolicDist_eq_logb (α : ℝ) (z ζ : ℂ) :
    dyadicHyperbolicDist α z ζ =
      Real.logb 2 (((2 : ℝ)⁻¹ ^ dyadicLCAGen α z ζ) /
        min ((2 : ℝ)⁻¹ ^ dyadicGen z) ((2 : ℝ)⁻¹ ^ dyadicGen ζ)) := by
  have hmin : min ((2 : ℝ)⁻¹ ^ dyadicGen z) ((2 : ℝ)⁻¹ ^ dyadicGen ζ) =
      (2 : ℝ)⁻¹ ^ max (dyadicGen z) (dyadicGen ζ) := by
    rcases le_total (dyadicGen z) (dyadicGen ζ) with hle | hle
    · rw [max_eq_right hle, min_eq_right (pow_le_pow_of_le_one (by positivity) (by norm_num) hle)]
    · rw [max_eq_left hle, min_eq_left (pow_le_pow_of_le_one (by positivity) (by norm_num) hle)]
  have hlca_le : dyadicLCAGen α z ζ ≤ max (dyadicGen z) (dyadicGen ζ) :=
    (dyadicLCAGen_le_min α z ζ).trans min_le_max
  let M := max (dyadicGen z) (dyadicGen ζ)
  let L := dyadicLCAGen α z ζ
  have hratio : ((2 : ℝ)⁻¹ ^ L) / ((2 : ℝ)⁻¹ ^ M) = (2 : ℝ) ^ (M - L) := by
    have hM : (2 : ℝ)⁻¹ ^ M = (2 : ℝ)⁻¹ ^ (M - L) * (2 : ℝ)⁻¹ ^ L := by
      rw [← pow_add, Nat.sub_add_cancel hlca_le]
    rw [hM, inv_pow, inv_pow]; field_simp
  rw [hmin, hratio, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    dyadicHyperbolicDist_def]

/-- Any two points belonging to the same dyadic `3 / 4`-top half `dyadicTopHalf α (3 / 4) n j`
with `j < 2 ^ n` satisfy `dyadicHyperbolicDist α z ζ ≤ 2`. -/
theorem dyadicHyperbolicDist_le_two_of_mem_dyadicTopHalf_three_quarters {α : ℝ} {n j : ℕ}
    (hj : j < 2 ^ n) {z ζ : ℂ} (hz : z ∈ dyadicTopHalf α (3 / 4) n j)
    (hζ : ζ ∈ dyadicTopHalf α (3 / 4) n j) :
    dyadicHyperbolicDist α z ζ ≤ 2 := by
  have hmem_tile : ∀ {w : ℂ}, w ∈ dyadicTopHalf α (3 / 4) n j →
      n ≤ dyadicGen w ∧ dyadicGen w ≤ n + 1 ∧ dyadicIdx α w / 2 ^ (dyadicGen w - n) = j := by
    intro w hw; rw [dyadicTopHalf_three_quarters_eq_union] at hw
    rcases hw with ((hw0 | hw1) | hw2)
    · obtain ⟨hgn, hgk⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hj hw0
      exact ⟨by omega, by omega, by simp [← hgn, ← hgk]⟩
    · obtain ⟨hgn, hgk⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf
        (by rw [pow_succ']; omega) hw1
      exact ⟨by omega, by omega, by rw [← hgn, ← hgk, Nat.add_sub_cancel_left, pow_one]; omega⟩
    · obtain ⟨hgn, hgk⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf
        (by rw [pow_succ']; omega) hw2
      exact ⟨by omega, by omega, by rw [← hgn, ← hgk, Nat.add_sub_cancel_left, pow_one]; omega⟩
  obtain ⟨hz1, hz2, hzj⟩ := hmem_tile hz
  obtain ⟨hζ1, hζ2, hζj⟩ := hmem_tile hζ
  have hn_le_lca : n ≤ dyadicLCAGen α z ζ := le_dyadicLCAGen (le_min hz1 hζ1) (hzj.trans hζj.symm)
  have hmax_le : max (dyadicGen z) (dyadicGen ζ) ≤ n + 1 := max_le hz2 hζ2
  rw [dyadicHyperbolicDist_def]
  exact_mod_cast (by omega : max (dyadicGen z) (dyadicGen ζ) - dyadicLCAGen α z ζ ≤ 2)

/-- A subset `Ω ⊆ ℂ` is a union of dyadic `1 / 2`-top halves in $\mathcal{D}(\alpha)$. -/
def IsUnionOfDyadicTopHalves (α : ℝ) (Ω : Set ℂ) : Prop :=
  ∃ G : Set (ℕ × ℕ), (∀ p ∈ G, p.2 < 2 ^ p.1) ∧ Ω = ⋃ p ∈ G, dyadicTopHalf α (1 / 2) p.1 p.2

lemma isUnionOfDyadicTopHalves_def (α : ℝ) (Ω : Set ℂ) :
    IsUnionOfDyadicTopHalves α Ω =
      (∃ G : Set (ℕ × ℕ), (∀ p ∈ G, p.2 < 2 ^ p.1) ∧
        Ω = ⋃ p ∈ G, dyadicTopHalf α (1 / 2) p.1 p.2) := rfl

@[simp, grind =] lemma isUnionOfDyadicTopHalves_iff {α : ℝ} {Ω : Set ℂ} :
    IsUnionOfDyadicTopHalves α Ω ↔
      ∃ G : Set (ℕ × ℕ), (∀ p ∈ G, p.2 < 2 ^ p.1) ∧
        Ω = ⋃ p ∈ G, dyadicTopHalf α (1 / 2) p.1 p.2 := Iff.rfl

/-- Every union of dyadic top halves in $\mathcal{D}(\alpha)$ satisfies `IsUnionOfTopHalves`. -/
lemma IsUnionOfDyadicTopHalves.isUnionOfTopHalves {α : ℝ} {Ω : Set ℂ}
    (hΩ : IsUnionOfDyadicTopHalves α Ω) : IsUnionOfTopHalves Ω := by
  rcases hΩ with ⟨G, _, rfl⟩
  exact ⟨(fun p : ℕ × ℕ ↦ (α + (p.2 : ℝ) / (2 : ℝ) ^ p.1, (2 : ℝ)⁻¹ ^ p.1)) '' G,
    by rintro _ ⟨p, _, rfl⟩; exact ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩,
    by rw [biUnion_image]; rfl⟩


end Complex
