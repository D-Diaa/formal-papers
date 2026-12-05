/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.AddCircle
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Periodic Cylinder Geometry, Periodized Heat Kernel, and Morrey Spaces on `ℝ² × 𝕋`

Foundational geometry, heat-kernel periodization, Japanese-bracket weight transport, and Morrey
spaces on `Cyl3 := EuclideanSpace ℝ (Fin 2) × AddCircle (2 * Real.pi)` (`ℝ² × 𝕋`).

## Main declarations

* `PeriodicCylinder.Cyl3`, `PeriodicCylinder.cyl3Measure`,
  `PeriodicCylinder.volume_univ_addCircle_two_pi`, `PeriodicCylinder.vec3ToCyl3`: periodic
  cylinder `ℝ² × 𝕋`, product Haar measure, period mass `2π`, and quotient map `ℝ³ → ℝ² × 𝕋`
  (`coe_two_pi_mul_int`, `coe_add_two_pi_mul_int`).
* `PeriodicCylinder.cyl3Dist`, `PeriodicCylinder.cyl3Ball`, `PeriodicCylinder.verticalCylinder`:
  Euclidean product distance on `ℝ² × 𝕋`, geodesic balls `B(x, r)`, vertical cylinders `C(x, r)`,
  exact measure `cyl3Measure_verticalCylinder`, and two-sided `min(r³, r²)` ball-volume bounds.
* `PeriodicCylinder.heatKernelR2`, `PeriodicCylinder.heatKernelT`,
  `PeriodicCylinder.heatKernelCyl3`: planar, `2π`-periodic 1D, and 3D vertically periodized heat
  kernels, summability, periodicity, positivity, product factorization `heatKernelCyl3_eq_mul`, and
  decay `heatKernelCyl3_le_off_support`.
* `PeriodicCylinder.japBracket`, `PeriodicCylinder.cyl3SetDist`,
  `PeriodicCylinder.exists_japBracket_pow_mul_exp_le`,
  `PeriodicCylinder.exists_japBracket_cyl3SetDist_pow_mul_exp_le`: Japanese bracket
  `⟨u⟩ = √(1 + u²)`, set distance `d(y, Γ)`, and parabolic Gaussian weight transport.
* `PeriodicCylinder.cyl3MorreyNorm`, `PeriodicCylinder.cyl3MeasureMorreyNorm`,
  `PeriodicCylinder.MemCyl3Morrey`, `PeriodicCylinder.MemCyl3MeasureMorrey`: function and measure
  Morrey spaces on `ℝ² × 𝕋`, Morrey Hölder (`cyl3MorreyNorm_smul_le`, `cyl3MorreyNorm_mul_le`),
  `L^p ↪ M^p_q` (`cyl3MorreyNorm_le_eLpNorm`, `memCyl3Morrey_of_memLp`,
  `cyl3MorreyNorm_self_eq_eLpNorm`), and `[Nontrivial]` witnesses.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Real Set WithLp
open scoped ENNReal NNReal Topology

namespace PeriodicCylinder

/-! ### 1. Periodic Cylinder Carrier `ℝ² × 𝕋`, Euclidean Distance, Balls, and Cylinders -/

/-- Positivity of the vertical period `2π` on `AddCircle (2 * Real.pi)`. -/
local instance instFactTwoPiPosCyl3 : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Vertically `2π`-periodic cylinder `ℝ² × 𝕋 := EuclideanSpace ℝ (Fin 2) × AddCircle (2 * π)`. -/
abbrev Cyl3 : Type := EuclideanSpace ℝ (Fin 2) × AddCircle (2 * Real.pi)

/-- Total Haar volume of `AddCircle (2 * Real.pi)` equals `2π`. -/
theorem volume_univ_addCircle_two_pi :
    (volume : Measure (AddCircle (2 * Real.pi))) Set.univ = ENNReal.ofReal (2 * Real.pi) :=
  AddCircle.measure_univ (2 * Real.pi)

/-- Product Lebesgue–Haar measure on `Cyl3 = ℝ² × (ℝ / 2πℤ)`. -/
def cyl3Measure : Measure Cyl3 :=
  (volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume : Measure (AddCircle (2 * Real.pi)))

theorem cyl3Measure_def :
    cyl3Measure = (volume : Measure (EuclideanSpace ℝ (Fin 2))).prod
      (volume : Measure (AddCircle (2 * Real.pi))) := rfl

/-- `cyl3Measure` is σ-finite as the product of planar Lebesgue and circle Haar measures. -/
instance instSigmaFiniteCyl3Measure : SigmaFinite cyl3Measure := by
  rw [cyl3Measure_def]; infer_instance

@[simp] theorem cyl3Measure_prod (s : Set (EuclideanSpace ℝ (Fin 2)))
    (t : Set (AddCircle (2 * Real.pi))) : cyl3Measure (s ×ˢ t) = volume s * volume t :=
  Measure.prod_prod s t

/-- Canonical projection `ℝ³ → ℝ² × 𝕋` sending `(x₀, x₁, x₂)` to `((x₀, x₁), x₂ mod 2π)`. -/
def vec3ToCyl3 (x : EuclideanSpace ℝ (Fin 3)) : Cyl3 :=
  (toLp 2 ![x 0, x 1], (x 2 : AddCircle (2 * Real.pi)))

theorem vec3ToCyl3_def (x : EuclideanSpace ℝ (Fin 3)) :
    vec3ToCyl3 x = (toLp 2 ![x 0, x 1], (x 2 : AddCircle (2 * Real.pi))) := rfl

@[simp] theorem vec3ToCyl3_fst (x : EuclideanSpace ℝ (Fin 3)) :
    (vec3ToCyl3 x).1 = toLp 2 ![x 0, x 1] := rfl

@[simp] theorem vec3ToCyl3_snd (x : EuclideanSpace ℝ (Fin 3)) :
    (vec3ToCyl3 x).2 = (x 2 : AddCircle (2 * Real.pi)) := rfl

@[simp] theorem vec3ToCyl3_zero : vec3ToCyl3 0 = 0 :=
  Prod.ext (by ext i; fin_cases i <;> simp [vec3ToCyl3]) (by simp [vec3ToCyl3])

@[simp] theorem vec3ToCyl3_add (x y : EuclideanSpace ℝ (Fin 3)) :
    vec3ToCyl3 (x + y) = vec3ToCyl3 x + vec3ToCyl3 y :=
  Prod.ext (by ext i; fin_cases i <;> simp [vec3ToCyl3])
    (by simp [vec3ToCyl3, QuotientAddGroup.mk_add])

@[simp] theorem vec3ToCyl3_neg (x : EuclideanSpace ℝ (Fin 3)) :
    vec3ToCyl3 (-x) = -vec3ToCyl3 x :=
  Prod.ext (by ext i; fin_cases i <;> simp [vec3ToCyl3])
    (by simp [vec3ToCyl3, QuotientAddGroup.mk_neg])

@[simp] theorem vec3ToCyl3_sub (x y : EuclideanSpace ℝ (Fin 3)) :
    vec3ToCyl3 (x - y) = vec3ToCyl3 x - vec3ToCyl3 y := by
  rw [sub_eq_add_neg, vec3ToCyl3_add, vec3ToCyl3_neg, ← sub_eq_add_neg]

/-- Continuity of the canonical projection `vec3ToCyl3 : ℝ³ → ℝ² × 𝕋`. -/
@[fun_prop] theorem continuous_vec3ToCyl3 : Continuous vec3ToCyl3 := by
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
      (toLp 2 ![x 0, x 1] : EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i <;> simpa using PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _)
  exact h1.prodMk (continuous_quotient_mk'.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))

/-- Measurability of the canonical projection `vec3ToCyl3 : ℝ³ → ℝ² × 𝕋`. -/
@[fun_prop] theorem measurable_vec3ToCyl3 : Measurable vec3ToCyl3 :=
  continuous_vec3ToCyl3.measurable

/-- Surjectivity of `vec3ToCyl3 : ℝ³ → ℝ² × 𝕋`. -/
theorem surjective_vec3ToCyl3 : Function.Surjective vec3ToCyl3 := fun p ↦ by
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective p.2
  exact ⟨toLp 2 ![p.1 0, p.1 1, z], Prod.ext (by ext i; fin_cases i <;> rfl) hz⟩

/-- Integer multiples of `2π` vanish in `AddCircle (2 * Real.pi)`. -/
theorem coe_two_pi_mul_int (k : ℤ) :
    ((2 * Real.pi * k : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
  have hk : (2 * Real.pi * (k : ℝ)) = k • (2 * Real.pi) := by rw [zsmul_eq_mul, mul_comm]
  rw [hk, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, zsmul_zero]

/-- Coercion to `AddCircle (2 * Real.pi)` is invariant under integer multiples of `2π`. -/
theorem coe_add_two_pi_mul_int (z : ℝ) (k : ℤ) :
    ((z + 2 * Real.pi * k : ℝ) : AddCircle (2 * Real.pi)) = (z : AddCircle (2 * Real.pi)) := by
  rw [QuotientAddGroup.mk_add, coe_two_pi_mul_int, add_zero]

/-- `vec3ToCyl3` is `2π`-periodic under vertical lattice shifts `(0, 0, 2πk)`. -/
@[simp] theorem vec3ToCyl3_add_vertical_period (x : EuclideanSpace ℝ (Fin 3)) (k : ℤ) :
    vec3ToCyl3 (x + toLp 2 ![0, 0, 2 * Real.pi * k]) = vec3ToCyl3 x :=
  Prod.ext (by ext i; fin_cases i <;> simp [vec3ToCyl3]) (coe_add_two_pi_mul_int (x 2) k)

/-- `2π`-periodicity of `z ↦ vec3ToCyl3 (x₀, x₁, z)` as a `Function.Periodic` predicate. -/
theorem periodic_vec3ToCyl3_third (x₀ x₁ : ℝ) :
    Function.Periodic (fun z : ℝ ↦ vec3ToCyl3 (toLp 2 ![x₀, x₁, z])) (2 * Real.pi) := fun z ↦ by
  dsimp only; rw [← vec3ToCyl3_add_vertical_period (toLp 2 ![x₀, x₁, z]) 1]
  congr 1; ext i; fin_cases i <;> simp

/-- Genuine Euclidean product distance `cyl3Dist x y = √(‖x.1 - y.1‖² + dist(x.2, y.2)²)` on
`ℝ² × 𝕋`. -/
def cyl3Dist (x y : Cyl3) : ℝ := Real.sqrt (‖x.1 - y.1‖ ^ 2 + dist x.2 y.2 ^ 2)

theorem cyl3Dist_def (x y : Cyl3) :
    cyl3Dist x y = Real.sqrt (‖x.1 - y.1‖ ^ 2 + dist x.2 y.2 ^ 2) := rfl

theorem cyl3Dist_nonneg (x y : Cyl3) : 0 ≤ cyl3Dist x y := Real.sqrt_nonneg _

@[simp] theorem cyl3Dist_sq (x y : Cyl3) : cyl3Dist x y ^ 2 = ‖x.1 - y.1‖ ^ 2 + dist x.2 y.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp] theorem cyl3Dist_self (x : Cyl3) : cyl3Dist x x = 0 := by simp [cyl3Dist_def]

theorem cyl3Dist_comm (x y : Cyl3) : cyl3Dist x y = cyl3Dist y x := by
  rw [cyl3Dist_def, cyl3Dist_def, norm_sub_rev, dist_comm]

@[simp] theorem cyl3Dist_add_right (x y z : Cyl3) : cyl3Dist (x + z) (y + z) = cyl3Dist x y := by
  simp [cyl3Dist_def]

/-- Vanishing of `cyl3Dist x y` characterizes equality `x = y` in `ℝ² × 𝕋`. -/
@[simp] theorem cyl3Dist_eq_zero_iff {x y : Cyl3} : cyl3Dist x y = 0 ↔ x = y := by
  rw [cyl3Dist_def, Real.sqrt_eq_zero (by positivity)]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have h1 : ‖x.1 - y.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1 - y.1‖, sq_nonneg (dist x.2 y.2)]
  have h2 : dist x.2 y.2 ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1 - y.1‖, sq_nonneg (dist x.2 y.2)]
  exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1)))
    (dist_eq_zero.mp (sq_eq_zero_iff.mp h2))

theorem cyl3Dist_pos_iff {x y : Cyl3} : 0 < cyl3Dist x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, cyl3Dist_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨cyl3Dist_nonneg x y, h⟩⟩

/-- Triangle inequality for the Euclidean cylinder distance `cyl3Dist`. -/
theorem cyl3Dist_triangle (x y z : Cyl3) : cyl3Dist x z ≤ cyl3Dist x y + cyl3Dist y z := by
  set a₁ := ‖x.1 - y.1‖; set b₁ := dist x.2 y.2; set a₂ := ‖y.1 - z.1‖; set b₂ := dist y.2 z.2
  have ha : ‖x.1 - z.1‖ ≤ a₁ + a₂ := by simpa only [dist_eq_norm] using dist_triangle x.1 y.1 z.1
  have hb : dist x.2 z.2 ≤ b₁ + b₂ := dist_triangle x.2 y.2 z.2
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
    rcases le_or_gt 0 (a₁ * a₂ + b₁ * b₂) with h0 | h0
    · rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)])
    · exact h0.le.trans (by positivity)
  rw [cyl3Dist_def, cyl3Dist_def, cyl3Dist_def]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha 2, pow_le_pow_left₀ dist_nonneg hb 2,
    Real.sq_sqrt (by positivity : 0 ≤ a₁ ^ 2 + b₁ ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ a₂ ^ 2 + b₂ ^ 2)]

/-- Lower comparison with the `Prod` sup-metric: `dist x y ≤ cyl3Dist x y`. -/
theorem dist_le_cyl3Dist (x y : Cyl3) : dist x y ≤ cyl3Dist x y := by
  rw [Prod.dist_eq, dist_eq_norm, cyl3Dist_def]
  exact max_le (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (dist x.2 y.2)]))
    (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x.1 - y.1‖]))

/-- Upper comparison with the `Prod` sup-metric: `cyl3Dist x y ≤ √2 * dist x y`. -/
theorem cyl3Dist_le_sqrt_two_mul_dist (x y : Cyl3) : cyl3Dist x y ≤ Real.sqrt 2 * dist x y := by
  have h1 : ‖x.1 - y.1‖ ≤ dist x y := by rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_left _ _
  have h2 : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  rw [cyl3Dist_def]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ dist_nonneg h2 2]

theorem norm_fst_sub_le_cyl3Dist (x y : Cyl3) : ‖x.1 - y.1‖ ≤ cyl3Dist x y := by
  have h := dist_le_cyl3Dist x y; rw [Prod.dist_eq, dist_eq_norm] at h
  exact (le_max_left _ _).trans h

theorem dist_snd_le_cyl3Dist (x y : Cyl3) : dist x.2 y.2 ≤ cyl3Dist x y := by
  have h := dist_le_cyl3Dist x y; rw [Prod.dist_eq] at h; exact (le_max_right _ _).trans h

/-- Joint continuity of `cyl3Dist : Cyl3 × Cyl3 → ℝ`. -/
@[fun_prop] theorem continuous_cyl3Dist : Continuous fun p : Cyl3 × Cyl3 ↦ cyl3Dist p.1 p.2 :=
  Real.continuous_sqrt.comp (((continuous_fst.fst.sub continuous_snd.fst).norm.pow 2).add
    ((continuous_fst.snd.dist continuous_snd.snd).pow 2))

/-- Geodesic open ball `B(x, r) = {y ∈ ℝ² × 𝕋 | cyl3Dist x y < r}` on the periodic cylinder. -/
def cyl3Ball (x : Cyl3) (r : ℝ) : Set Cyl3 := {y | cyl3Dist x y < r}

/-- Vertical open cylinder `C(x, r) = {y ∈ ℝ² × 𝕋 | ‖y.1 - x.1‖ < r}` of horizontal radius `r`. -/
def verticalCylinder (x : Cyl3) (r : ℝ) : Set Cyl3 := {y | ‖y.1 - x.1‖ < r}

theorem cyl3Ball_def (x : Cyl3) (r : ℝ) : cyl3Ball x r = {y | cyl3Dist x y < r} := rfl

theorem verticalCylinder_def (x : Cyl3) (r : ℝ) : verticalCylinder x r = {y | ‖y.1 - x.1‖ < r} :=
  rfl

@[simp] theorem mem_cyl3Ball {x y : Cyl3} {r : ℝ} : y ∈ cyl3Ball x r ↔ cyl3Dist x y < r := Iff.rfl

@[simp] theorem mem_verticalCylinder {x y : Cyl3} {r : ℝ} :
    y ∈ verticalCylinder x r ↔ ‖y.1 - x.1‖ < r := Iff.rfl

theorem mem_cyl3Ball_self {x : Cyl3} {r : ℝ} : x ∈ cyl3Ball x r ↔ 0 < r := by simp [cyl3Ball_def]

@[simp] theorem cyl3Ball_eq_empty_of_nonpos {r : ℝ} (hr : r ≤ 0) (x : Cyl3) : cyl3Ball x r = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ not_lt_of_ge (hr.trans (cyl3Dist_nonneg x y)) hy

theorem cyl3Ball_mono {x : Cyl3} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) : cyl3Ball x r₁ ⊆ cyl3Ball x r₂ :=
  fun _ hy ↦ lt_of_lt_of_le hy hr

theorem cyl3Ball_subset_verticalCylinder (x : Cyl3) (r : ℝ) :
    cyl3Ball x r ⊆ verticalCylinder x r := fun y hy ↦ by
  rw [mem_verticalCylinder, norm_sub_rev]; exact (norm_fst_sub_le_cyl3Dist x y).trans_lt hy

/-- Product decomposition of the vertical cylinder: `C(x, r) = B_{ℝ²}(x.1, r) × 𝕋`. -/
theorem verticalCylinder_eq_ball_prod_univ (x : Cyl3) (r : ℝ) :
    verticalCylinder x r = Metric.ball x.1 r ×ˢ (Set.univ : Set (AddCircle (2 * Real.pi))) := by
  ext y; simp [verticalCylinder_def, Metric.mem_ball, dist_eq_norm]

theorem isOpen_cyl3Ball (x : Cyl3) (r : ℝ) : IsOpen (cyl3Ball x r) := by
  rw [cyl3Ball_def]
  exact isOpen_lt (Real.continuous_sqrt.comp (((continuous_const.sub continuous_fst).norm.pow 2).add
    ((continuous_const.dist continuous_snd).pow 2))) continuous_const

theorem isOpen_verticalCylinder (x : Cyl3) (r : ℝ) : IsOpen (verticalCylinder x r) := by
  rw [verticalCylinder_eq_ball_prod_univ]; exact Metric.isOpen_ball.prod isOpen_univ

@[measurability] theorem measurableSet_cyl3Ball (x : Cyl3) (r : ℝ) :
    MeasurableSet (cyl3Ball x r) := (isOpen_cyl3Ball x r).measurableSet

@[measurability] theorem measurableSet_verticalCylinder (x : Cyl3) (r : ℝ) :
    MeasurableSet (verticalCylinder x r) := (isOpen_verticalCylinder x r).measurableSet

/-- Exact measure of `C(x, r)` for `0 ≤ r`: `ENNReal.ofReal (π * r²) * ENNReal.ofReal (2π)`. -/
theorem cyl3Measure_verticalCylinder {r : ℝ} (hr : 0 ≤ r) (x : Cyl3) :
    cyl3Measure (verticalCylinder x r) =
      ENNReal.ofReal (Real.pi * r ^ 2) * ENNReal.ofReal (2 * Real.pi) := by
  rw [verticalCylinder_eq_ball_prod_univ, cyl3Measure_prod, EuclideanSpace.volume_ball_fin_two,
    volume_univ_addCircle_two_pi, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm (r ^ 2) Real.pi]

private lemma volume_ball_addCircle_two_pi (z : AddCircle (2 * Real.pi)) (r : ℝ) :
    volume (Metric.ball z r) = ENNReal.ofReal (min (2 * Real.pi) (2 * r)) := by
  rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall]

/-- Quantitative upper bound on `cyl3Measure (cyl3Ball x r)` for `0 ≤ r`. -/
theorem cyl3Measure_cyl3Ball_le {r : ℝ} (hr : 0 ≤ r) (x : Cyl3) :
    cyl3Measure (cyl3Ball x r) ≤
      ENNReal.ofReal (Real.pi * r ^ 2) * ENNReal.ofReal (min (2 * Real.pi) (2 * r)) := by
  have hsub : cyl3Ball x r ⊆ Metric.ball x.1 r ×ˢ Metric.ball x.2 r := fun y hy ↦
    ⟨by rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        exact (norm_fst_sub_le_cyl3Dist x y).trans_lt hy,
     by rw [Metric.mem_ball, dist_comm]; exact (dist_snd_le_cyl3Dist x y).trans_lt hy⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [cyl3Measure_prod, EuclideanSpace.volume_ball_fin_two, volume_ball_addCircle_two_pi,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm (r ^ 2) Real.pi]

/-- Quantitative lower bound on `cyl3Measure (cyl3Ball x r)` for `0 ≤ r`. -/
theorem le_cyl3Measure_cyl3Ball {r : ℝ} (hr : 0 ≤ r) (x : Cyl3) :
    ENNReal.ofReal (Real.pi * (r ^ 2 / 2)) *
        ENNReal.ofReal (min (2 * Real.pi) (Real.sqrt 2 * r)) ≤
      cyl3Measure (cyl3Ball x r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  set s := r / Real.sqrt 2
  have hs0 : 0 ≤ s := by positivity
  have hsub : Metric.ball x.1 s ×ˢ Metric.ball x.2 s ⊆ cyl3Ball x r := fun y ⟨hy1, hy2⟩ ↦ by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy1
    rw [Metric.mem_ball, dist_comm] at hy2
    rw [mem_cyl3Ball, cyl3Dist_def, ← Real.sqrt_sq hr]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hs_sq : s ^ 2 + s ^ 2 = r ^ 2 := by simp only [s, div_pow, Real.sq_sqrt zero_le_two]; ring
    nlinarith [norm_nonneg (x.1 - y.1), @dist_nonneg _ _ x.2 y.2]
  have h2s : 2 * s = Real.sqrt 2 * r := by
    dsimp only [s]; nth_rw 1 [← Real.sq_sqrt zero_le_two]
    rw [sq, mul_div_assoc', mul_assoc, mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
  have hs2 : s ^ 2 = r ^ 2 / 2 := by simp only [s, div_pow, Real.sq_sqrt zero_le_two]
  refine le_trans ?_ (measure_mono hsub)
  rw [cyl3Measure_prod, EuclideanSpace.volume_ball_fin_two, volume_ball_addCircle_two_pi,
    ← ENNReal.ofReal_pow hs0, ← ENNReal.ofReal_mul (sq_nonneg s), hs2, h2s,
    mul_comm (r ^ 2 / 2) Real.pi]

/-- Every positive-radius ball `cyl3Ball x r` (`0 < r`) has strictly positive `cyl3Measure`. -/
theorem cyl3Measure_cyl3Ball_pos {r : ℝ} (hr : 0 < r) (x : Cyl3) :
    0 < cyl3Measure (cyl3Ball x r) :=
  lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (ENNReal.ofReal_pos.mpr (lt_min Real.two_pi_pos (by positivity))).ne')
    (le_cyl3Measure_cyl3Ball hr.le x)

theorem cyl3Measure_cyl3Ball_ne_zero {r : ℝ} (hr : 0 < r) (x : Cyl3) :
    cyl3Measure (cyl3Ball x r) ≠ 0 := (cyl3Measure_cyl3Ball_pos hr x).ne'

/-- Every cylinder ball `cyl3Ball x r` has finite `cyl3Measure`. -/
theorem cyl3Measure_cyl3Ball_lt_top (x : Cyl3) (r : ℝ) : cyl3Measure (cyl3Ball x r) < ∞ := by
  rcases le_or_gt r 0 with hr | hr
  · simp [cyl3Ball_eq_empty_of_nonpos hr]
  · exact (cyl3Measure_cyl3Ball_le hr.le x).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

theorem cyl3Measure_cyl3Ball_ne_top (x : Cyl3) (r : ℝ) : cyl3Measure (cyl3Ball x r) ≠ ∞ :=
  (cyl3Measure_cyl3Ball_lt_top x r).ne

/-! ### 2. Periodized Heat Kernel on `ℝ² × 𝕋`, Off-Support Decay, and Weight Transport -/

/-- Planar heat kernel `H_{ℝ²}(t, x)` on `EuclideanSpace ℝ (Fin 2)`. -/
def heatKernelR2 (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := TauCeti.heatKernel t x

/-- Periodized one-dimensional heat kernel `H_{𝕋}(t, z)` on `ℝ / 2πℤ` (`t > 0`). -/
def heatKernelT (t : ℝ) (z : ℝ) : ℝ :=
  ∑' k : ℤ, (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z + 2 * Real.pi * k) ^ 2 / (4 * t))

/-- Vertically `2π`-periodized three-dimensional heat kernel `H_{ℝ² × 𝕋}(t, x, z)`. -/
def heatKernelCyl3 (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  ∑' k : ℤ, TauCeti.heatKernel t (toLp 2 ![x 0, x 1, z + 2 * Real.pi * k])

theorem heatKernelR2_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    heatKernelR2 t x = TauCeti.heatKernel t x := rfl

theorem heatKernelT_def (t : ℝ) (z : ℝ) :
    heatKernelT t z = ∑' k : ℤ, (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(z + 2 * Real.pi * k) ^ 2 / (4 * t)) := rfl

theorem heatKernelCyl3_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    heatKernelCyl3 t x z =
      ∑' k : ℤ, TauCeti.heatKernel t (toLp 2 ![x 0, x 1, z + 2 * Real.pi * k]) := rfl

private lemma norm_sq_toLp_fin_three (x : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    ‖(toLp 2 ![x 0, x 1, w] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖x‖ ^ 2 + w ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma summable_exp_neg_mul_int_sq {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ ↦ Real.exp (-a * (k : ℝ) ^ 2) := by
  have hgeo : Summable fun n : ℕ ↦ (Real.exp (-a)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  have hnat : Summable fun n : ℕ ↦ Real.exp (-a * (n : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
      have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        cases n with | zero => norm_num | succ m => push_cast; nlinarith
      nlinarith) hgeo
  exact Summable.of_nat_of_neg hnat (by simpa using hnat)

/-- Shifted Gaussian lattice series `∑_{k ∈ ℤ} exp(-(z + 2πk)² / c)` is summable for `0 < c`. -/
theorem summable_exp_neg_add_two_pi_sq_div {c : ℝ} (hc : 0 < c) (z : ℝ) :
    Summable fun k : ℤ ↦ Real.exp (-(z + 2 * Real.pi * k) ^ 2 / c) := by
  set a := 2 * Real.pi ^ 2 / c
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
    ((summable_exp_neg_mul_int_sq (by positivity : 0 < a)).mul_left (Real.exp (z ^ 2 / c)))
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hsq : 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 ≤ 2 * (z + 2 * Real.pi * k) ^ 2 + 2 * z ^ 2 := by
    nlinarith [sq_nonneg (z + 2 * Real.pi * k + z)]
  have hdiv : a * (k : ℝ) ^ 2 ≤ (z + 2 * Real.pi * k) ^ 2 / c + z ^ 2 / c := by
    simp only [a]; rw [div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hc.le
  rw [neg_div]; linarith

/-- Positivity of `∑_{k ∈ ℤ} exp(-(z + 2πk)² / c)` for `0 < c`. -/
theorem tsum_exp_neg_add_two_pi_sq_div_pos {c : ℝ} (hc : 0 < c) (z : ℝ) :
    0 < ∑' k : ℤ, Real.exp (-(z + 2 * Real.pi * k) ^ 2 / c) :=
  lt_of_lt_of_le (Real.exp_pos _)
    ((summable_exp_neg_add_two_pi_sq_div hc z).le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)

/-- Summability of the defining lattice series of `heatKernelT t z` for `0 < t`. -/
theorem summable_heatKernelT {t : ℝ} (ht : 0 < t) (z : ℝ) :
    Summable fun k : ℤ ↦
      (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z + 2 * Real.pi * k) ^ 2 / (4 * t)) :=
  (summable_exp_neg_add_two_pi_sq_div (by positivity : 0 < 4 * t) z).mul_left _

private lemma heatKernel_toLp_fin_three_eq_mul {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 2)) (w : ℝ) :
    TauCeti.heatKernel t (toLp 2 ![x 0, x 1, w]) =
      heatKernelR2 t x * ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-w ^ 2 / (4 * t))) := by
  rw [heatKernelR2_def, TauCeti.heatKernel_apply, TauCeti.heatKernel_apply,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, norm_sq_toLp_fin_three]
  have hrpow : (4 * Real.pi * t) ^ (-(3 : ℕ) / 2 : ℝ) =
      (4 * Real.pi * t) ^ (-(2 : ℕ) / 2 : ℝ) * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add (by positivity : 0 < 4 * Real.pi * t)]; congr 1; norm_num
  have hexp : Real.exp (-(‖x‖ ^ 2 + w ^ 2) / (4 * t)) =
      Real.exp (-‖x‖ ^ 2 / (4 * t)) * Real.exp (-w ^ 2 / (4 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hrpow, hexp]; ring

/-- Summability of the defining lattice series of `heatKernelCyl3 t x z` for `0 < t`. -/
theorem summable_heatKernelCyl3 {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    Summable fun k : ℤ ↦ TauCeti.heatKernel t (toLp 2 ![x 0, x 1, z + 2 * Real.pi * k]) := by
  rw [show (fun k : ℤ ↦ TauCeti.heatKernel t (toLp 2 ![x 0, x 1, z + 2 * Real.pi * k])) =
    fun k : ℤ ↦ heatKernelR2 t x * ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(z + 2 * Real.pi * k) ^ 2 / (4 * t))) from
    funext fun k ↦ heatKernel_toLp_fin_three_eq_mul ht x (z + 2 * Real.pi * k)]
  exact (summable_heatKernelT ht z).mul_left (heatKernelR2 t x)

/-- Exact product factorization:
`heatKernelCyl3 t x z = heatKernelR2 t x * heatKernelT t z` for `0 < t`. -/
theorem heatKernelCyl3_eq_mul {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    heatKernelCyl3 t x z = heatKernelR2 t x * heatKernelT t z := by
  rw [heatKernelCyl3_def, heatKernelT_def, ← tsum_mul_left]
  exact tsum_congr fun k ↦ heatKernel_toLp_fin_three_eq_mul ht x (z + 2 * Real.pi * k)

/-- `2π`-periodicity of `heatKernelT t`. -/
@[simp] theorem heatKernelT_add_two_pi_mul_int (t z : ℝ) (m : ℤ) :
    heatKernelT t (z + 2 * Real.pi * m) = heatKernelT t z := by
  rw [heatKernelT_def, heatKernelT_def, ← (Equiv.addRight m).tsum_eq fun k : ℤ ↦
    (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z + 2 * Real.pi * k) ^ 2 / (4 * t))]
  refine tsum_congr fun k ↦ ?_; simp only [Equiv.coe_addRight]; congr 3; push_cast; ring

theorem periodic_heatKernelT (t : ℝ) : Function.Periodic (heatKernelT t) (2 * Real.pi) :=
  fun z ↦ by simpa using heatKernelT_add_two_pi_mul_int t z 1

/-- `2π`-periodicity of `heatKernelCyl3 t x` in the vertical variable `z`. -/
@[simp] theorem heatKernelCyl3_add_two_pi_mul_int (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (m : ℤ) : heatKernelCyl3 t x (z + 2 * Real.pi * m) = heatKernelCyl3 t x z := by
  rw [heatKernelCyl3_def, heatKernelCyl3_def, ← (Equiv.addRight m).tsum_eq fun k : ℤ ↦
    TauCeti.heatKernel t (toLp 2 ![x 0, x 1, z + 2 * Real.pi * k])]
  refine tsum_congr fun k ↦ ?_; congr 1; ext i; fin_cases i <;> simp; ring

theorem periodic_heatKernelCyl3 (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (heatKernelCyl3 t x) (2 * Real.pi) :=
  fun z ↦ by simpa using heatKernelCyl3_add_two_pi_mul_int t x z 1

@[simp] theorem heatKernelR2_neg (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    heatKernelR2 t (-x) = heatKernelR2 t x := TauCeti.heatKernel_neg t x

@[simp] theorem heatKernelT_neg (t z : ℝ) : heatKernelT t (-z) = heatKernelT t z := by
  rw [heatKernelT_def, heatKernelT_def, ← (Equiv.neg ℤ).tsum_eq fun k : ℤ ↦
    (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(z + 2 * Real.pi * k) ^ 2 / (4 * t))]
  refine tsum_congr fun k ↦ ?_; simp only [Equiv.neg_apply]; congr 3; push_cast; ring

/-- Positivity of `heatKernelR2 t x` for `0 < t`. -/
theorem heatKernelR2_pos {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < heatKernelR2 t x := TauCeti.heatKernel_pos ht x

/-- Positivity of `heatKernelT t z` for `0 < t`. -/
theorem heatKernelT_pos {t : ℝ} (ht : 0 < t) (z : ℝ) : 0 < heatKernelT t z := by
  rw [heatKernelT_def, tsum_mul_left]
  exact mul_pos (by positivity) (tsum_exp_neg_add_two_pi_sq_div_pos (by positivity) z)

/-- Positivity of `heatKernelCyl3 t x z` for `0 < t`. -/
theorem heatKernelCyl3_pos {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    0 < heatKernelCyl3 t x z := by
  rw [heatKernelCyl3_eq_mul ht]; exact mul_pos (heatKernelR2_pos ht x) (heatKernelT_pos ht z)

/-- Fundamental-domain lattice lower bound: if `|z| ≤ π`, then `|z| ≤ |z + 2πk|` for all `k ∈ ℤ`. -/
theorem abs_le_abs_add_two_pi_mul_int {z : ℝ} (hz : |z| ≤ Real.pi) (k : ℤ) :
    |z| ≤ |z + 2 * Real.pi * k| := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h2pi : 2 * Real.pi ≤ |2 * Real.pi * (k : ℝ)| := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.pi_pos]
    have htri := abs_sub_abs_le_abs_sub (2 * Real.pi * (k : ℝ)) (-z)
    rw [abs_neg, sub_neg_eq_add, add_comm] at htri; linarith

/-- Fundamental-domain squared lattice lower bound: if `|z| ≤ π`, then `z² ≤ (z + 2πk)²`. -/
theorem sq_le_sq_add_two_pi_mul_int {z : ℝ} (hz : |z| ≤ Real.pi) (k : ℤ) :
    z ^ 2 ≤ (z + 2 * Real.pi * k) ^ 2 := by
  rw [← sq_abs z, ← sq_abs (z + 2 * Real.pi * k)]
  exact pow_le_pow_left₀ (abs_nonneg z) (abs_le_abs_add_two_pi_mul_int hz k) 2

/-- **Exponential off-support separation for the periodic cylinder heat kernel**. -/
theorem heatKernelCyl3_le_off_support {t r z : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (hz : |z| ≤ Real.pi)
    (x : EuclideanSpace ℝ (Fin 2)) (hsep : r ≤ Real.sqrt (‖x‖ ^ 2 + z ^ 2)) :
    heatKernelCyl3 t x z ≤
      (4 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-r ^ 2 / (16 * t)) *
        Real.exp (-(‖x‖ ^ 2 + z ^ 2) / (16 * t)) * t ^ (-(3 / 2 : ℝ)) *
        Real.exp (-‖x‖ ^ 2 / (8 * t)) *
        ∑' k : ℤ, Real.exp (-(z + 2 * Real.pi * k) ^ 2 / (8 * t)) := by
  have hr_sq : r ^ 2 ≤ ‖x‖ ^ 2 + z ^ 2 :=
    (pow_le_pow_left₀ hr hsep 2).trans_eq (Real.sq_sqrt (by positivity))
  set pref := (4 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-r ^ 2 / (16 * t)) *
    Real.exp (-(‖x‖ ^ 2 + z ^ 2) / (16 * t)) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-‖x‖ ^ 2 / (8 * t))
  rw [heatKernelCyl3_def, ← tsum_mul_left]
  refine (summable_heatKernelCyl3 ht x z).tsum_le_tsum (fun k ↦ ?_)
    ((summable_exp_neg_add_two_pi_sq_div (by positivity : 0 < 8 * t) z).mul_left pref)
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, norm_sq_toLp_fin_three]
  have hpre : (4 * Real.pi * t) ^ (-(3 : ℕ) / 2 : ℝ) =
      (4 * Real.pi) ^ (-(3 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) := by
    rw [show (-(3 : ℕ) / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num]
    exact Real.mul_rpow (by positivity) ht.le
  have hzk : z ^ 2 ≤ (z + 2 * Real.pi * k) ^ 2 := sq_le_sq_add_two_pi_mul_int hz k
  have hexp_le : Real.exp (-(‖x‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2) / (4 * t)) ≤
      Real.exp (-r ^ 2 / (16 * t)) * Real.exp (-(‖x‖ ^ 2 + z ^ 2) / (16 * t)) *
        Real.exp (-‖x‖ ^ 2 / (8 * t)) * Real.exp (-(z + 2 * Real.pi * k) ^ 2 / (8 * t)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsum : -r ^ 2 / (16 * t) + -(‖x‖ ^ 2 + z ^ 2) / (16 * t) + -‖x‖ ^ 2 / (8 * t) +
        -(z + 2 * Real.pi * k) ^ 2 / (8 * t) =
        -(r ^ 2 + (‖x‖ ^ 2 + z ^ 2) + 2 * ‖x‖ ^ 2 + 2 * (z + 2 * Real.pi * k) ^ 2) / (16 * t) := by
      field_simp; ring
    have h4 : -(‖x‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2) / (4 * t) =
        -(4 * (‖x‖ ^ 2 + (z + 2 * Real.pi * k) ^ 2)) / (16 * t) := by field_simp; ring
    rw [hsum, h4]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [hpre]
  exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by simp only [pref]; ring)

/-- The **Japanese bracket** `⟨u⟩ = √(1 + u²)` on `ℝ`. -/
def japBracket (u : ℝ) : ℝ := Real.sqrt (1 + u ^ 2)

theorem japBracket_def (u : ℝ) : japBracket u = Real.sqrt (1 + u ^ 2) := rfl

@[simp] theorem japBracket_zero : japBracket 0 = 1 := by simp [japBracket_def]

@[simp] theorem japBracket_neg (u : ℝ) : japBracket (-u) = japBracket u := by simp [japBracket_def]

@[simp] theorem japBracket_abs (u : ℝ) : japBracket |u| = japBracket u := by simp [japBracket_def]

@[simp] theorem japBracket_sq (u : ℝ) : japBracket u ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)

theorem one_le_japBracket (u : ℝ) : 1 ≤ japBracket u := by
  rw [japBracket_def]; exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg u])

theorem japBracket_pos (u : ℝ) : 0 < japBracket u :=
  lt_of_lt_of_le zero_lt_one (one_le_japBracket u)

theorem japBracket_nonneg (u : ℝ) : 0 ≤ japBracket u := (japBracket_pos u).le

theorem abs_le_japBracket (u : ℝ) : |u| ≤ japBracket u := by
  rw [japBracket_def]; exact Real.abs_le_sqrt (by linarith)

theorem le_japBracket (u : ℝ) : u ≤ japBracket u := (le_abs_self u).trans (abs_le_japBracket u)

theorem japBracket_mono_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    japBracket u ≤ japBracket v := by
  rw [japBracket_def, japBracket_def]
  exact Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ hu huv 2])

/-- Submultiplicative Peetre inequality for `japBracket`: if `0 ≤ u₁` and `u₁ ≤ u₂ + v`, then
`⟨u₁⟩ ≤ √2 * ⟨u₂⟩ * ⟨v⟩`. -/
theorem japBracket_le_sqrt_two_mul {u₁ u₂ v : ℝ} (hu₁ : 0 ≤ u₁) (htri : u₁ ≤ u₂ + v) :
    japBracket u₁ ≤ Real.sqrt 2 * japBracket u₂ * japBracket v := by
  rw [japBracket_def, japBracket_def, japBracket_def, ← Real.sqrt_mul zero_le_two,
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [pow_le_pow_left₀ hu₁ htri 2, sq_nonneg (u₂ - v), sq_nonneg (u₂ * v)]

/-- **Japanese bracket parabolic weight transport** (general metric-scalar form):
for every `m : ℕ` there exists `C > 0` such that whenever `d₁, d₂, δ ≥ 0`, `d₁ ≤ d₂ + δ`, and
`0 < s ≤ t`, `⟨d₁ / √t⟩^m * exp(-δ² / (16t)) ≤ C * ⟨d₂ / √s⟩^m`. -/
theorem exists_japBracket_pow_mul_exp_le (m : ℕ) :
    ∃ C > 0, ∀ {d₁ d₂ δ s t : ℝ}, 0 ≤ d₁ → 0 ≤ d₂ → 0 ≤ δ → d₁ ≤ d₂ + δ → 0 < s → s ≤ t →
      japBracket (d₁ / Real.sqrt t) ^ m * Real.exp (-δ ^ 2 / (16 * t)) ≤
        C * japBracket (d₂ / Real.sqrt s) ^ m := by
  set N : ℝ := 16 * ((m : ℝ) + 1)
  have hN_pos : 0 < N := by positivity
  have hN_ge1 : 1 ≤ N := by simp only [N]; linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨(Real.sqrt 2 * N) ^ m, by positivity, ?_⟩
  intro d₁ d₂ δ s t hd₁ hd₂ hδ htri hs hst
  have ht : 0 < t := hs.trans_le hst
  set u₁ := d₁ / Real.sqrt t; set u₂ := d₂ / Real.sqrt t; set v := δ / Real.sqrt t
  have hu₁ : 0 ≤ u₁ := div_nonneg hd₁ (Real.sqrt_nonneg t)
  have hu₂ : 0 ≤ u₂ := div_nonneg hd₂ (Real.sqrt_nonneg t)
  have hv : 0 ≤ v := div_nonneg hδ (Real.sqrt_nonneg t)
  have hu_tri : u₁ ≤ u₂ + v := by
    simp only [u₁, u₂, v, ← add_div]; exact div_le_div_of_nonneg_right htri (Real.sqrt_nonneg t)
  have hpeetre : japBracket u₁ ^ m ≤ (Real.sqrt 2) ^ m * japBracket u₂ ^ m * japBracket v ^ m :=
    (pow_le_pow_left₀ (japBracket_nonneg u₁) (japBracket_le_sqrt_two_mul hu₁ hu_tri) m).trans_eq
      (by ring)
  have hu₂_le : japBracket u₂ ^ m ≤ japBracket (d₂ / Real.sqrt s) ^ m :=
    pow_le_pow_left₀ (japBracket_nonneg u₂) (japBracket_mono_of_nonneg hu₂
      (div_le_div_of_nonneg_left hd₂ (Real.sqrt_pos.mpr hs) (Real.sqrt_le_sqrt hst))) m
  have hv_exp : japBracket v ^ m * Real.exp (-δ ^ 2 / (16 * t)) ≤ N ^ m := by
    have hv_sq : δ ^ 2 / (16 * t) = v ^ 2 / 16 := by
      simp only [v, div_pow, Real.sq_sqrt ht.le]; ring
    have hv2 : 0 ≤ v ^ 2 := by simpa only [sq] using mul_nonneg hv hv
    have hv_base : japBracket v ≤ N * Real.exp (v ^ 2 / N) := by
      calc japBracket v
        _ ≤ 1 + v ^ 2 := by rw [← japBracket_sq v]; nlinarith [one_le_japBracket v]
        _ ≤ N * (1 + v ^ 2 / N) := by rw [mul_add, mul_one, mul_div_cancel₀ _ hN_pos.ne']; linarith
        _ ≤ N * Real.exp (v ^ 2 / N) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (v ^ 2 / N)]) hN_pos.le
    have hm_le : (m : ℝ) * (v ^ 2 / N) ≤ v ^ 2 / 16 :=
      (mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
        (div_nonneg hv2 hN_pos.le)).trans_eq (by simp only [N]; field_simp)
    calc japBracket v ^ m * Real.exp (-δ ^ 2 / (16 * t))
      _ ≤ (N * Real.exp (v ^ 2 / N)) ^ m * Real.exp (-(v ^ 2 / 16)) := by
          rw [neg_div, hv_sq, ← neg_div]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (japBracket_nonneg v) hv_base m)
            (Real.exp_pos _).le
      _ = N ^ m * Real.exp ((m : ℝ) * (v ^ 2 / N) - v ^ 2 / 16) := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ N ^ m := (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith))
          (by positivity)).trans_eq (mul_one _)
  calc japBracket u₁ ^ m * Real.exp (-δ ^ 2 / (16 * t))
    _ ≤ (Real.sqrt 2) ^ m * japBracket u₂ ^ m *
          (japBracket v ^ m * Real.exp (-δ ^ 2 / (16 * t))) :=
        (mul_le_mul_of_nonneg_right hpeetre (Real.exp_pos _).le).trans_eq (by ring)
    _ ≤ (Real.sqrt 2) ^ m * japBracket (d₂ / Real.sqrt s) ^ m * N ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu₂_le (by positivity)) hv_exp
          (mul_nonneg (pow_nonneg (japBracket_nonneg _) _) (Real.exp_pos _).le)
          (mul_nonneg (by positivity) (pow_nonneg (japBracket_nonneg _) _))
    _ = (Real.sqrt 2 * N) ^ m * japBracket (d₂ / Real.sqrt s) ^ m := by
        rw [mul_pow (Real.sqrt 2) N m]; ring

/-- Euclidean cylinder distance `d(y, Γ)` from `y : Cyl3` to a subset `Γ : Set Cyl3`, defined via
subtype infimum `⨅ z : Γ, cyl3Dist y z` (`= sInf (cyl3Dist y '' Γ)`). -/
def cyl3SetDist (Γ : Set Cyl3) (y : Cyl3) : ℝ := ⨅ z : Γ, cyl3Dist y z

theorem cyl3SetDist_def (Γ : Set Cyl3) (y : Cyl3) : cyl3SetDist Γ y = ⨅ z : Γ, cyl3Dist y z := rfl

theorem cyl3SetDist_eq_sInf_image (Γ : Set Cyl3) (y : Cyl3) :
    cyl3SetDist Γ y = sInf (cyl3Dist y '' Γ) := sInf_image'.symm

theorem cyl3SetDist_nonneg (Γ : Set Cyl3) (y : Cyl3) : 0 ≤ cyl3SetDist Γ y :=
  Real.iInf_nonneg fun _ ↦ cyl3Dist_nonneg _ _

@[simp] theorem cyl3SetDist_singleton (z y : Cyl3) : cyl3SetDist {z} y = cyl3Dist y z := by
  rw [cyl3SetDist_eq_sInf_image, image_singleton, csInf_singleton]

theorem cyl3SetDist_le_of_mem {Γ : Set Cyl3} {y z : Cyl3} (hz : z ∈ Γ) :
    cyl3SetDist Γ y ≤ cyl3Dist y z := by
  rw [cyl3SetDist_eq_sInf_image]
  exact csInf_le ⟨0, forall_mem_image.mpr fun _ _ ↦ cyl3Dist_nonneg _ _⟩ (mem_image_of_mem _ hz)

@[simp] theorem cyl3SetDist_eq_zero_of_mem {Γ : Set Cyl3} {y : Cyl3} (hy : y ∈ Γ) :
    cyl3SetDist Γ y = 0 :=
  le_antisymm (by simpa using cyl3SetDist_le_of_mem (y := y) hy) (cyl3SetDist_nonneg Γ y)

theorem le_cyl3SetDist_iff {Γ : Set Cyl3} (hΓ : Γ.Nonempty) {y : Cyl3} {c : ℝ} :
    c ≤ cyl3SetDist Γ y ↔ ∀ z ∈ Γ, c ≤ cyl3Dist y z := by
  refine ⟨fun hc z hz ↦ hc.trans (cyl3SetDist_le_of_mem hz), fun h ↦ ?_⟩
  rw [cyl3SetDist_eq_sInf_image]; exact le_csInf (hΓ.image _) (forall_mem_image.mpr h)

/-- `1`-Lipschitz triangle inequality for `cyl3SetDist Γ` when `Γ` is nonempty. -/
theorem cyl3SetDist_le_add_cyl3Dist {Γ : Set Cyl3} (hΓ : Γ.Nonempty) (y y' : Cyl3) :
    cyl3SetDist Γ y ≤ cyl3SetDist Γ y' + cyl3Dist y y' := by
  rw [← sub_le_iff_le_add, le_cyl3SetDist_iff hΓ]
  exact fun z hz ↦ by linarith [cyl3SetDist_le_of_mem (y := y) hz, cyl3Dist_triangle y y' z]

/-- Continuity of `cyl3SetDist Γ` for nonempty `Γ : Set Cyl3`. -/
theorem continuous_cyl3SetDist {Γ : Set Cyl3} (hΓ : Γ.Nonempty) : Continuous (cyl3SetDist Γ) := by
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε / Real.sqrt 2, by positivity, fun {y} hy ↦ ?_⟩
  have hdy : cyl3Dist y y₀ < ε := (cyl3Dist_le_sqrt_two_mul_dist y y₀).trans_lt
    ((mul_lt_mul_of_pos_left hy (Real.sqrt_pos.mpr zero_lt_two)).trans_eq
      (mul_div_cancel₀ ε (Real.sqrt_ne_zero'.mpr zero_lt_two)))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [cyl3SetDist_le_add_cyl3Dist hΓ y₀ y, cyl3Dist_comm y₀ y],
    by linarith [cyl3SetDist_le_add_cyl3Dist hΓ y y₀]⟩

/-- **Japanese bracket weight transport along distance to a nonempty curve/set `Γ ⊆ ℝ² × 𝕋`**. -/
theorem exists_japBracket_cyl3SetDist_pow_mul_exp_le (m : ℕ) :
    ∃ C > 0, ∀ {Γ : Set Cyl3}, Γ.Nonempty → ∀ (y y' : Cyl3) {s t : ℝ}, 0 < s → s ≤ t →
      japBracket (cyl3SetDist Γ y / Real.sqrt t) ^ m *
          Real.exp (-cyl3Dist y y' ^ 2 / (16 * t)) ≤
        C * japBracket (cyl3SetDist Γ y' / Real.sqrt s) ^ m := by
  obtain ⟨C, hC, hbound⟩ := exists_japBracket_pow_mul_exp_le m
  exact ⟨C, hC, fun hΓ y y' _ _ hs hst ↦ hbound (cyl3SetDist_nonneg _ y)
    (cyl3SetDist_nonneg _ y') (cyl3Dist_nonneg y y') (cyl3SetDist_le_add_cyl3Dist hΓ y y') hs hst⟩

/-! ### 3. Cylinder Morrey Spaces -/

/-- Function Morrey extended seminorm `‖f‖_{M^p_q(ℝ² × 𝕋)}`. -/
def cyl3MorreyNorm {F : Type*} [TopologicalSpace F] [ENorm F] (p q : ℝ) (f : Cyl3 → F) : ℝ≥0∞ :=
  ⨆ (y : Cyl3) (l : ℝ) (_ : 0 < l),
    cyl3Measure (cyl3Ball y l) ^ (1 / p - 1 / q) *
      eLpNorm f (ENNReal.ofReal q) (cyl3Measure.restrict (cyl3Ball y l))

/-- Borel-measure Morrey extended norm `‖μ‖_{ℳ^p(ℝ² × 𝕋)}`. -/
def cyl3MeasureMorreyNorm (p : ℝ) (μ : Measure Cyl3) : ℝ≥0∞ :=
  ⨆ (y : Cyl3) (l : ℝ) (_ : 0 < l), cyl3Measure (cyl3Ball y l) ^ (1 / p - 1) * μ (cyl3Ball y l)

theorem cyl3MorreyNorm_def {F : Type*} [TopologicalSpace F] [ENorm F] (p q : ℝ) (f : Cyl3 → F) :
    cyl3MorreyNorm p q f = ⨆ (y : Cyl3) (l : ℝ) (_ : 0 < l),
      cyl3Measure (cyl3Ball y l) ^ (1 / p - 1 / q) *
        eLpNorm f (ENNReal.ofReal q) (cyl3Measure.restrict (cyl3Ball y l)) := rfl

theorem cyl3MeasureMorreyNorm_def (p : ℝ) (μ : Measure Cyl3) :
    cyl3MeasureMorreyNorm p μ = ⨆ (y : Cyl3) (l : ℝ) (_ : 0 < l),
      cyl3Measure (cyl3Ball y l) ^ (1 / p - 1) * μ (cyl3Ball y l) := rfl

/-- Membership in the cylinder Morrey space `M^p_q(ℝ² × 𝕋; F)`. -/
def MemCyl3Morrey {F : Type*} [NormedAddCommGroup F] (p q : ℝ) (f : Cyl3 → F) : Prop :=
  AEStronglyMeasurable f cyl3Measure ∧ cyl3MorreyNorm p q f < ∞

/-- Membership of a Borel measure `μ` in the measure Morrey space `ℳ^p(ℝ² × 𝕋)`. -/
def MemCyl3MeasureMorrey (p : ℝ) (μ : Measure Cyl3) : Prop := cyl3MeasureMorreyNorm p μ < ∞

theorem memCyl3Morrey_def {F : Type*} [NormedAddCommGroup F] (p q : ℝ) (f : Cyl3 → F) :
    MemCyl3Morrey p q f = (AEStronglyMeasurable f cyl3Measure ∧ cyl3MorreyNorm p q f < ∞) := rfl

theorem memCyl3MeasureMorrey_def (p : ℝ) (μ : Measure Cyl3) :
    MemCyl3MeasureMorrey p μ = (cyl3MeasureMorreyNorm p μ < ∞) := rfl

@[simp, grind =] theorem memCyl3Morrey_iff {F : Type*} [NormedAddCommGroup F] {p q : ℝ}
    {f : Cyl3 → F} :
    MemCyl3Morrey p q f ↔ AEStronglyMeasurable f cyl3Measure ∧ cyl3MorreyNorm p q f < ∞ := Iff.rfl

@[simp, grind =] theorem memCyl3MeasureMorrey_iff {p : ℝ} {μ : Measure Cyl3} :
    MemCyl3MeasureMorrey p μ ↔ cyl3MeasureMorreyNorm p μ < ∞ := Iff.rfl

theorem le_cyl3MorreyNorm {F : Type*} [TopologicalSpace F] [ENorm F] {p q l : ℝ} (y : Cyl3)
    (hl : 0 < l) (f : Cyl3 → F) :
    cyl3Measure (cyl3Ball y l) ^ (1 / p - 1 / q) *
        eLpNorm f (ENNReal.ofReal q) (cyl3Measure.restrict (cyl3Ball y l)) ≤
      cyl3MorreyNorm p q f := le_iSup₂_of_le y l (le_iSup_of_le hl le_rfl)

theorem cyl3MorreyNorm_le_iff {F : Type*} [TopologicalSpace F] [ENorm F] {p q : ℝ} {f : Cyl3 → F}
    {C : ℝ≥0∞} :
    cyl3MorreyNorm p q f ≤ C ↔ ∀ (y : Cyl3) (l : ℝ), 0 < l →
      cyl3Measure (cyl3Ball y l) ^ (1 / p - 1 / q) *
        eLpNorm f (ENNReal.ofReal q) (cyl3Measure.restrict (cyl3Ball y l)) ≤ C := by
  simp only [cyl3MorreyNorm_def, iSup_le_iff]

theorem le_cyl3MeasureMorreyNorm {p l : ℝ} (y : Cyl3) (hl : 0 < l) (μ : Measure Cyl3) :
    cyl3Measure (cyl3Ball y l) ^ (1 / p - 1) * μ (cyl3Ball y l) ≤ cyl3MeasureMorreyNorm p μ :=
  le_iSup₂_of_le y l (le_iSup_of_le hl le_rfl)

theorem cyl3MeasureMorreyNorm_le_iff {p : ℝ} {μ : Measure Cyl3} {C : ℝ≥0∞} :
    cyl3MeasureMorreyNorm p μ ≤ C ↔ ∀ (y : Cyl3) (l : ℝ), 0 < l →
      cyl3Measure (cyl3Ball y l) ^ (1 / p - 1) * μ (cyl3Ball y l) ≤ C := by
  simp only [cyl3MeasureMorreyNorm_def, iSup_le_iff]

@[simp] theorem cyl3MorreyNorm_zero {F : Type*} [TopologicalSpace F] [ESeminormedAddMonoid F]
    (p q : ℝ) : cyl3MorreyNorm p q (0 : Cyl3 → F) = 0 := by simp [cyl3MorreyNorm_def]

@[simp] theorem cyl3MeasureMorreyNorm_zero (p : ℝ) :
    cyl3MeasureMorreyNorm p (0 : Measure Cyl3) = 0 := by simp [cyl3MeasureMorreyNorm_def]

theorem memCyl3Morrey_zero {F : Type*} [NormedAddCommGroup F] (p q : ℝ) :
    MemCyl3Morrey p q (0 : Cyl3 → F) := ⟨aestronglyMeasurable_zero, by simp⟩

theorem memCyl3MeasureMorrey_zero (p : ℝ) : MemCyl3MeasureMorrey p 0 := by simp

theorem cyl3MorreyNorm_congr_ae {F : Type*} [TopologicalSpace F] [ENorm F] {p q : ℝ}
    {f₁ f₂ : Cyl3 → F} (h : f₁ =ᵐ[cyl3Measure] f₂) :
    cyl3MorreyNorm p q f₁ = cyl3MorreyNorm p q f₂ := by
  simp only [cyl3MorreyNorm_def]
  exact iSup_congr fun y ↦ iSup_congr fun l ↦ iSup_congr fun _ ↦
    congrArg _ (eLpNorm_congr_ae (ae_restrict_of_ae h))

@[simp] theorem cyl3MorreyNorm_neg {F : Type*} [NormedAddCommGroup F] (p q : ℝ) (f : Cyl3 → F) :
    cyl3MorreyNorm p q (-f) = cyl3MorreyNorm p q f := by simp [cyl3MorreyNorm_def]

@[simp] theorem cyl3MorreyNorm_const_smul {𝕜 F : Type*} [NormedField 𝕜] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (p q : ℝ) (c : 𝕜) (f : Cyl3 → F) :
    cyl3MorreyNorm p q (c • f) = ‖c‖ₑ * cyl3MorreyNorm p q f := by
  rw [cyl3MorreyNorm_def, cyl3MorreyNorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun y ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_congr fun l ↦ ?_; rw [ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ by rw [eLpNorm_const_smul, mul_left_comm]

theorem MemCyl3Morrey.const_smul {𝕜 F : Type*} [NormedField 𝕜] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {p q : ℝ} {f : Cyl3 → F} (hf : MemCyl3Morrey p q f) (c : 𝕜) :
    MemCyl3Morrey p q (c • f) :=
  ⟨hf.1.const_smul c,
    (cyl3MorreyNorm_const_smul p q c f).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩

theorem cyl3MorreyNorm_add_le {F : Type*} [NormedAddCommGroup F] {p q : ℝ} (hq : 1 ≤ q)
    (f g : Cyl3 → F) :
    cyl3MorreyNorm p q (f + g) ≤ cyl3MorreyNorm p q f + cyl3MorreyNorm p q g :=
  cyl3MorreyNorm_le_iff.mpr fun y _ hl ↦
    (mul_le_mul_right (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hq)) _).trans
      ((mul_add _ _ _).trans_le (add_le_add (le_cyl3MorreyNorm y hl f) (le_cyl3MorreyNorm y hl g)))

theorem MemCyl3Morrey.add {F : Type*} [NormedAddCommGroup F] {p q : ℝ} (hq : 1 ≤ q)
    {f g : Cyl3 → F} (hf : MemCyl3Morrey p q f) (hg : MemCyl3Morrey p q g) :
    MemCyl3Morrey p q (f + g) :=
  ⟨hf.1.add hg.1, (cyl3MorreyNorm_add_le hq f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩

/-- **Morrey Hölder inequality for scalar-vector products**. -/
theorem cyl3MorreyNorm_smul_le {𝕜 F : Type*} [NormedRing 𝕜] [NormedAddCommGroup F]
    [MulActionWithZero 𝕜 F] [IsBoundedSMul 𝕜 F] {p p₁ p₂ q q₁ q₂ : ℝ} (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) (hp : 1 / p = 1 / p₁ + 1 / p₂) (hq : 1 / q = 1 / q₁ + 1 / q₂)
    (φ : Cyl3 → 𝕜) (f : Cyl3 → F) :
    cyl3MorreyNorm p q (φ • f) ≤ cyl3MorreyNorm p₁ q₁ φ * cyl3MorreyNorm p₂ q₂ f := by
  have hq_pos : 0 < q := one_div_pos.mp (by rw [hq]; positivity)
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal q₁) (ENNReal.ofReal q₂)
      (ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos hq₁, ← ENNReal.ofReal_inv_of_pos hq₂,
      ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_add (inv_nonneg.mpr hq₁.le)
        (inv_nonneg.mpr hq₂.le)]
    exact congrArg ENNReal.ofReal (by simpa only [one_div] using hq.symm)⟩
  refine cyl3MorreyNorm_le_iff.mpr fun y l hl ↦ ?_
  set v := cyl3Measure (cyl3Ball y l)
  have hv0 : v ≠ 0 := cyl3Measure_cyl3Ball_ne_zero hl y
  have hv_top : v ≠ ∞ := cyl3Measure_cyl3Ball_ne_top y l
  have hexp : 1 / p - 1 / q = (1 / p₁ - 1 / q₁) + (1 / p₂ - 1 / q₂) := by rw [hp, hq]; ring
  have hhold := eLpNorm_smul_le_mul_eLpNorm_of_pos
    (μ := cyl3Measure.restrict (cyl3Ball y l)) (φ := φ) (f := f)
    (ENNReal.ofReal_pos.mpr hq_pos) (hpqr := htriple)
  rw [hexp, ENNReal.rpow_add _ _ hv0 hv_top]
  exact (mul_le_mul_right hhold _).trans ((mul_mul_mul_comm _ _ _ _).trans_le
    (mul_le_mul (le_cyl3MorreyNorm y hl φ) (le_cyl3MorreyNorm y hl f) zero_le zero_le))

/-- **Morrey Hölder inequality for ring multiplication**. -/
theorem cyl3MorreyNorm_mul_le {𝕜 : Type*} [NormedRing 𝕜] {p p₁ p₂ q q₁ q₂ : ℝ} (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) (hp : 1 / p = 1 / p₁ + 1 / p₂) (hq : 1 / q = 1 / q₁ + 1 / q₂)
    (f g : Cyl3 → 𝕜) :
    cyl3MorreyNorm p q (f * g) ≤ cyl3MorreyNorm p₁ q₁ f * cyl3MorreyNorm p₂ q₂ g :=
  cyl3MorreyNorm_smul_le hq₁ hq₂ hp hq f g

theorem MemCyl3Morrey.smul {𝕜 F : Type*} [NormedRing 𝕜] [NormedAddCommGroup F]
    [MulActionWithZero 𝕜 F] [IsBoundedSMul 𝕜 F] {p p₁ p₂ q q₁ q₂ : ℝ} (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) (hp : 1 / p = 1 / p₁ + 1 / p₂) (hq : 1 / q = 1 / q₁ + 1 / q₂)
    {φ : Cyl3 → 𝕜} {f : Cyl3 → F} (hφ : MemCyl3Morrey p₁ q₁ φ) (hf : MemCyl3Morrey p₂ q₂ f) :
    MemCyl3Morrey p q (φ • f) :=
  ⟨hφ.1.smul hf.1,
    (cyl3MorreyNorm_smul_le hq₁ hq₂ hp hq φ f).trans_lt (ENNReal.mul_lt_top hφ.2 hf.2)⟩

theorem MemCyl3Morrey.mul {𝕜 : Type*} [NormedRing 𝕜] {p p₁ p₂ q q₁ q₂ : ℝ} (hq₁ : 0 < q₁)
    (hq₂ : 0 < q₂) (hp : 1 / p = 1 / p₁ + 1 / p₂) (hq : 1 / q = 1 / q₁ + 1 / q₂)
    {f g : Cyl3 → 𝕜} (hf : MemCyl3Morrey p₁ q₁ f) (hg : MemCyl3Morrey p₂ q₂ g) :
    MemCyl3Morrey p q (f * g) :=
  hf.smul hq₁ hq₂ hp hq hg

/-- **Morrey embedding `L^p ↪ M^p_q` on `ℝ² × 𝕋`** (norm bound). -/
theorem cyl3MorreyNorm_le_eLpNorm {F : Type*} [TopologicalSpace F] [ContinuousENorm F] {p q : ℝ}
    (hq : 0 < q) (hqp : q ≤ p) (f : Cyl3 → F) :
    cyl3MorreyNorm p q f ≤ eLpNorm f (ENNReal.ofReal p) cyl3Measure := by
  have hp : 0 < p := hq.trans_le hqp
  refine cyl3MorreyNorm_le_iff.mpr fun y l hl ↦ ?_
  set B := cyl3Ball y l; set v := cyl3Measure B
  have hv0 : v ≠ 0 := cyl3Measure_cyl3Ball_ne_zero hl y
  have hv_top : v ≠ ∞ := cyl3Measure_cyl3Ball_ne_top y l
  have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := cyl3Measure.restrict B)
    (f := f) (ENNReal.ofReal_le_ofReal hqp) (ENNReal.ofReal_pos.mpr hq)
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq.le,
    ENNReal.toReal_ofReal hp.le] at hcomp
  refine (mul_le_mul_right hcomp _).trans ?_
  rw [mul_left_comm, ← ENNReal.rpow_add _ _ hv0 hv_top,
    show (1 / p - 1 / q) + (1 / q - 1 / p) = 0 by ring, ENNReal.rpow_zero, mul_one]
  exact eLpNorm_mono_measure f Measure.restrict_le_self

/-- **Morrey embedding `L^p ⊂ M^p_q`** (membership form). -/
theorem memCyl3Morrey_of_memLp {F : Type*} [NormedAddCommGroup F] {p q : ℝ} (hq : 0 < q)
    (hqp : q ≤ p) {f : Cyl3 → F} (hf : MemLp f (ENNReal.ofReal p) cyl3Measure) :
    MemCyl3Morrey p q f :=
  ⟨hf.aestronglyMeasurable, (cyl3MorreyNorm_le_eLpNorm hq hqp f).trans_lt hf.eLpNorm_lt_top⟩

/-- Diagonal coincidence `M^p_p = L^p` at `q = p > 0`. -/
theorem cyl3MorreyNorm_self_eq_eLpNorm {F : Type*} [TopologicalSpace F] [ContinuousENorm F]
    {p : ℝ} (hp : 0 < p) {f : Cyl3 → F} (hf : AEStronglyMeasurable f cyl3Measure) :
    cyl3MorreyNorm p p f = eLpNorm f (ENNReal.ofReal p) cyl3Measure := by
  refine le_antisymm (cyl3MorreyNorm_le_eLpNorm hp le_rfl f) ?_
  have huniv : (Set.univ : Set Cyl3) = ⋃ k : ℕ, cyl3Ball 0 ((k : ℝ) + 1) := by
    ext y; simp only [mem_univ, mem_iUnion, mem_cyl3Ball, true_iff]
    obtain ⟨k, hk⟩ := exists_nat_ge (cyl3Dist 0 y); exact ⟨k, hk.trans_lt (by linarith)⟩
  have hdir : Directed (· ⊆ ·) fun k : ℕ ↦ cyl3Ball 0 ((k : ℝ) + 1) :=
    Monotone.directed_le fun _ _ hij ↦ cyl3Ball_mono (by exact_mod_cast Nat.add_le_add_right hij 1)
  rw [← ENNReal.rpow_le_rpow_iff hp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one, ← setLIntegral_univ, huniv,
    setLIntegral_iUnion_of_directed _ hdir]
  refine iSup_le fun k ↦ ?_
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hle := le_cyl3MorreyNorm (p := p) (q := p) 0 hk f
  rw [sub_self, ENNReal.rpow_zero, one_mul] at hle
  calc ∫⁻ x in cyl3Ball 0 ((k : ℝ) + 1), ‖f x‖ₑ ^ p ∂cyl3Measure
    _ = eLpNorm f (ENNReal.ofReal p) (cyl3Measure.restrict (cyl3Ball 0 ((k : ℝ) + 1))) ^ p := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
          ENNReal.ofReal_ne_top hf.restrict, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    _ ≤ cyl3MorreyNorm p p f ^ p := ENNReal.rpow_le_rpow hle hp.le

/-- `q = 1` density embedding `M^p_1 ↪ ℳ^p` via `cyl3Measure.withDensity (‖f ·‖ₑ)`. -/
theorem cyl3MeasureMorreyNorm_withDensity_eq {F : Type*} [NormedAddCommGroup F] (p : ℝ)
    {f : Cyl3 → F} (hf : AEStronglyMeasurable f cyl3Measure) :
    cyl3MeasureMorreyNorm p (cyl3Measure.withDensity fun x ↦ ‖f x‖ₑ) = cyl3MorreyNorm p 1 f := by
  simp only [cyl3MeasureMorreyNorm_def, cyl3MorreyNorm_def, div_one, ENNReal.ofReal_one]
  refine iSup_congr fun y ↦ iSup_congr fun l ↦ iSup_congr fun _ ↦ congrArg _ ?_
  rw [withDensity_apply _ (measurableSet_cyl3Ball y l), eLpNorm_one_eq_lintegral_eNorm hf.restrict]

/-! ### 4. Non-Vacuity Witnesses (`[Nontrivial F]`) and Measure Morrey Examples -/

/-- No nonzero constant function belongs to `M^p_q(ℝ² × 𝕋; F)` for `0 < p` and `0 < q`. -/
theorem cyl3MorreyNorm_const_eq_top {F : Type*} [NormedAddCommGroup F] {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) {c : F} (hc : c ≠ 0) :
    cyl3MorreyNorm p q (fun _ : Cyl3 ↦ c) = ∞ := by
  rw [eq_top_iff]; refine le_of_forall_lt fun B hB ↦ ?_
  have hc0 : (0 : ℝ≥0∞) < ‖c‖ₑ := eNorm_pos.mpr hc
  have hB' : B / ‖c‖ₑ < ∞ := ENNReal.div_lt_top hB.ne hc0.ne'
  set A := ((B / ‖c‖ₑ) ^ p).toReal + 1
  set l := max (Real.sqrt 2 * Real.pi) (Real.sqrt A / Real.pi + 1)
  have hl_pos : 0 < l := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hv0 : cyl3Measure (cyl3Ball 0 l) ≠ 0 := cyl3Measure_cyl3Ball_ne_zero hl_pos 0
  have hv_res0 : cyl3Measure.restrict (cyl3Ball 0 l) ≠ 0 := fun h ↦
    hv0 (by simpa using congrArg (fun ν : Measure Cyl3 ↦ ν Set.univ) h)
  have hv_top : cyl3Measure (cyl3Ball 0 l) ≠ ∞ := cyl3Measure_cyl3Ball_ne_top 0 l
  have hterm : ‖c‖ₑ * cyl3Measure (cyl3Ball 0 l) ^ (1 / p) ≤
      cyl3MorreyNorm p q (fun _ : Cyl3 ↦ c) := by
    have hle := le_cyl3MorreyNorm (p := p) (q := q) 0 hl_pos (fun _ : Cyl3 ↦ c)
    rwa [eLpNorm_const c (ENNReal.ofReal_pos.mpr hq).ne' hv_res0, Measure.restrict_apply_univ,
      ENNReal.toReal_ofReal hq.le, ← mul_left_comm, ← ENNReal.rpow_add _ _ hv0 hv_top,
      show (1 / p - 1 / q) + 1 / q = 1 / p by ring] at hle
  have hmin : min (2 * Real.pi) (Real.sqrt 2 * l) = 2 * Real.pi := min_eq_left <| by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (Real.sqrt 2 * Real.pi)
      (Real.sqrt A / Real.pi + 1)) (Real.sqrt_nonneg 2)
    rwa [← mul_assoc, ← sq, Real.sq_sqrt zero_le_two] at h1
  have hv_ge : ENNReal.ofReal A ≤ cyl3Measure (cyl3Ball 0 l) := by
    have hlow := le_cyl3Measure_cyl3Ball hl_pos.le 0
    rw [hmin, ← ENNReal.ofReal_mul (by positivity)] at hlow
    refine (ENNReal.ofReal_le_ofReal ?_).trans hlow
    have hpi_l : Real.sqrt A < Real.pi * l := by
      have h := mul_le_mul_of_nonneg_left (le_max_right (Real.sqrt 2 * Real.pi)
        (Real.sqrt A / Real.pi + 1)) Real.pi_pos.le
      rw [mul_add, mul_div_cancel₀ _ Real.pi_ne_zero, mul_one] at h; linarith [Real.pi_pos]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg A) hpi_l.le 2
    rw [Real.sq_sqrt (by positivity), mul_pow] at hsq; linarith
  have hAp : (B / ‖c‖ₑ) ^ p < ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hp.le hB'.ne)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by simp [A])
  have hrpow : B / ‖c‖ₑ < cyl3Measure (cyl3Ball 0 l) ^ (1 / p) := by
    have h1 := ENNReal.rpow_lt_rpow (hAp.trans_le hv_ge) (one_div_pos.mpr hp)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h1
  calc B = (B / ‖c‖ₑ) * ‖c‖ₑ := (ENNReal.div_mul_cancel hc0.ne' eNorm_ne_top).symm
    _ < cyl3Measure (cyl3Ball 0 l) ^ (1 / p) * ‖c‖ₑ :=
        ENNReal.mul_lt_mul_left hc0.ne' eNorm_ne_top hrpow
    _ ≤ cyl3MorreyNorm p q (fun _ : Cyl3 ↦ c) := by rwa [mul_comm]

/-- **Positive non-vacuity witness for `MemCyl3Morrey`** (`0 < q ≤ p`). -/
theorem exists_memCyl3Morrey_ne_zero {F : Type*} [NormedAddCommGroup F] [Nontrivial F] {p q : ℝ}
    (hq : 0 < q) (hqp : q ≤ p) :
    ∃ f : Cyl3 → F, MemCyl3Morrey p q f ∧ ¬ f =ᵐ[cyl3Measure] 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  let f : Cyl3 → F := (cyl3Ball 0 1).indicator fun _ ↦ v₀
  have hmemLp : MemLp f (ENNReal.ofReal p) cyl3Measure :=
    memLp_indicator_const (ENNReal.ofReal p) (measurableSet_cyl3Ball 0 1).nullMeasurableSet v₀
      (.inr (cyl3Measure_cyl3Ball_ne_top 0 1))
  refine ⟨f, memCyl3Morrey_of_memLp hq hqp hmemLp, fun hae ↦
    cyl3Measure_cyl3Ball_ne_zero one_pos 0 ?_⟩
  exact measure_mono_null (fun x hx ↦ by dsimp [f]; rw [Set.indicator_of_mem hx]; exact hv₀)
    (ae_iff.mp hae)

/-- **Negative non-vacuity witness for `MemCyl3Morrey`** (`0 < p`, `0 < q`). -/
theorem exists_not_memCyl3Morrey {F : Type*} [NormedAddCommGroup F] [Nontrivial F] {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    ∃ f : Cyl3 → F, Continuous f ∧ ¬ MemCyl3Morrey p q f := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  exact ⟨fun _ ↦ v₀, continuous_const, fun h ↦
    (cyl3MorreyNorm_const_eq_top hp hq hv₀ ▸ h.2).false⟩

/-- Exact `ℳ^1` norm of a Dirac mass on `ℝ² × 𝕋`. -/
@[simp] theorem cyl3MeasureMorreyNorm_one_dirac (x₀ : Cyl3) :
    cyl3MeasureMorreyNorm 1 (Measure.dirac x₀) = 1 := by
  refine le_antisymm (cyl3MeasureMorreyNorm_le_iff.mpr fun y l _ ↦ ?_) ?_
  · rw [div_one, sub_self, ENNReal.rpow_zero, one_mul]; exact prob_le_one
  · simpa [Measure.dirac_apply' x₀ (measurableSet_cyl3Ball x₀ 1)] using
      le_cyl3MeasureMorreyNorm (p := 1) x₀ one_pos (Measure.dirac x₀)

/-- For `1 < p`, any Dirac mass on `ℝ² × 𝕋` has infinite `ℳ^p` norm. -/
theorem cyl3MeasureMorreyNorm_dirac_eq_top_of_one_lt {p : ℝ} (hp : 1 < p) (x₀ : Cyl3) :
    cyl3MeasureMorreyNorm p (Measure.dirac x₀) = ∞ := by
  set α := 1 - 1 / p
  have hα : 0 < α := sub_pos.mpr ((div_lt_iff₀ (zero_lt_one.trans hp)).mpr (by linarith))
  rw [eq_top_iff]; refine le_of_forall_lt fun B hB ↦ ?_
  set M := B.toReal + 1; have hM_pos : 0 < M := by positivity
  set l := min 1 ((2 * Real.pi * M ^ (1 / α))⁻¹)
  have hl_pos : 0 < l := lt_min one_pos (by positivity)
  have hv_le : cyl3Measure (cyl3Ball x₀ l) ≤ ENNReal.ofReal (2 * Real.pi * l ^ 3) :=
    (cyl3Measure_cyl3Ball_le hl_pos.le x₀).trans
      ((mul_le_mul_right (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _).trans_eq
        (by rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf))
  have hl3_le : 2 * Real.pi * l ^ 3 ≤ M ^ (-1 / α) := by
    have hl3 : l ^ 3 ≤ l := by
      nlinarith [hl_pos, pow_le_one₀ (n := 2) hl_pos.le (min_le_left 1 _)]
    calc 2 * Real.pi * l ^ 3
      _ ≤ 2 * Real.pi * (2 * Real.pi * M ^ (1 / α))⁻¹ :=
          mul_le_mul_of_nonneg_left (hl3.trans (min_le_right _ _)) Real.two_pi_pos.le
      _ = M ^ (-1 / α) := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul,
            ← Real.rpow_neg hM_pos.le, neg_div]
  have hB_lt : B < ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hB.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (by simp [M])
  have hM_le : ENNReal.ofReal M ≤ cyl3Measure (cyl3Ball x₀ l) ^ (1 / p - 1) := by
    have hrpow : ENNReal.ofReal (M ^ (-1 / α)) ^ (-α) ≤ cyl3Measure (cyl3Ball x₀ l) ^ (-α) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr
        (ENNReal.rpow_le_rpow (hv_le.trans (ENNReal.ofReal_le_ofReal hl3_le)) hα.le)
    rwa [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hM_pos _), ← Real.rpow_mul hM_pos.le,
      show (-1 / α) * (-α) = 1 by field_simp, Real.rpow_one,
      show -α = 1 / p - 1 by simp [α]] at hrpow
  have hterm := le_cyl3MeasureMorreyNorm (p := p) x₀ hl_pos (Measure.dirac x₀)
  rw [Measure.dirac_apply' x₀ (measurableSet_cyl3Ball x₀ l),
    Set.indicator_of_mem (mem_cyl3Ball_self.mpr hl_pos), Pi.one_apply, mul_one] at hterm
  exact (hB_lt.trans_le hM_le).trans_le hterm

/-- **Positive non-vacuity witness for `MemCyl3MeasureMorrey`** (`1 ≤ p`). -/
theorem exists_memCyl3MeasureMorrey_ne_zero {p : ℝ} (hp : 1 ≤ p) :
    ∃ μ : Measure Cyl3, MemCyl3MeasureMorrey p μ ∧ μ ≠ 0 := by
  let f : Cyl3 → ℝ := (cyl3Ball 0 1).indicator fun _ ↦ 1
  have hmemLp : MemLp f (ENNReal.ofReal p) cyl3Measure :=
    memLp_indicator_const (ENNReal.ofReal p) (measurableSet_cyl3Ball 0 1).nullMeasurableSet (1 : ℝ)
      (.inr (cyl3Measure_cyl3Ball_ne_top 0 1))
  have hmorrey : MemCyl3Morrey p 1 f := memCyl3Morrey_of_memLp one_pos hp hmemLp
  let μ := cyl3Measure.withDensity fun x ↦ ‖f x‖ₑ
  refine ⟨μ, ?_, fun h0 ↦ ?_⟩
  · rw [memCyl3MeasureMorrey_iff, cyl3MeasureMorreyNorm_withDensity_eq p hmorrey.1]; exact hmorrey.2
  · have hcongr : ∀ x ∈ cyl3Ball 0 1, ‖f x‖ₑ = 1 := fun x hx ↦ by
      dsimp [f]; rw [Set.indicator_of_mem hx]; simp
    have hball : μ (cyl3Ball 0 1) = cyl3Measure (cyl3Ball 0 1) := by
      rw [withDensity_apply _ (measurableSet_cyl3Ball 0 1),
        setLIntegral_congr_fun (measurableSet_cyl3Ball 0 1) hcongr, lintegral_one,
        Measure.restrict_apply_univ]
    simp [h0] at hball
    exact cyl3Measure_cyl3Ball_ne_zero one_pos 0 hball.symm

/-- **Negative non-vacuity witness for `MemCyl3MeasureMorrey`** (`0 < p`). -/
theorem exists_not_memCyl3MeasureMorrey {p : ℝ} (hp : 0 < p) :
    ∃ μ : Measure Cyl3, SigmaFinite μ ∧ ¬ MemCyl3MeasureMorrey p μ := by
  refine ⟨cyl3Measure, inferInstance, fun h ↦ ?_⟩
  have hconst : cyl3MeasureMorreyNorm p cyl3Measure =
      cyl3MorreyNorm p 1 (fun _ : Cyl3 ↦ (1 : ℝ)) := by
    rw [← cyl3MeasureMorreyNorm_withDensity_eq p aestronglyMeasurable_const]; congr 2; simp
  rw [memCyl3MeasureMorrey_iff, hconst,
    cyl3MorreyNorm_const_eq_top hp one_pos (one_ne_zero : (1 : ℝ) ≠ 0)] at h
  exact lt_irrefl ∞ h

end PeriodicCylinder
