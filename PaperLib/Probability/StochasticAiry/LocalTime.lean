module

public import PaperLib.Probability.StochasticAiry.FormDomain
public import PaperLib.Probability.StochasticAiry.ReflectedCoupling

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Occupation Local Times, Range-Support Intersection, and Pathwise `L²` Bounds

Constructs the dyadic-power mollified and limiting interior occupation local time
`reflectedLocalTime`, the unit Brownian self-intersection functional `unitBrownianSelfInter`, the
origin boundary local time `originBoundaryLocalTime`, and the Robin–Dirichlet boundary killing
weight `boundaryKillWeight` for reflected Brownian bridges on `(0, ∞)`. Establishes Borel
measurability on `SAOHalfLineL2`, pathwise `L²` integrability of the mollified and limiting local
times, and range-support intersection via the intermediate value theorem. (Joint measurability,
almost-sure `L²` convergence, Chen's sub-Gaussian tail, midpoint `h`-transform, and boundary
exponential moments are developed in `LocalTimeMeasurability`, `LocalTimeConvergence`,
`ChenSelfIntersection`, and `LocalTimeBounds`.)

## Main declarations

* `ProbabilityTheory.localTimeScale`, `ProbabilityTheory.reflectedMollifiedOcc`,
  `ProbabilityTheory.pathReflectedLocalTime`, `ProbabilityTheory.reflectedLocalTimeEndpoints`,
  `ProbabilityTheory.reflectedLocalTime`: reflected-kernel mollified and limiting local times.
* `ProbabilityTheory.unrefrMollifiedOcc`, `ProbabilityTheory.pathUnrefrLocalTime`,
  `ProbabilityTheory.unitBrownianSelfInter`: unreflected mollified local time and unit Brownian
  self-intersection functional `L₀`.
* `ProbabilityTheory.pathOriginBoundaryLocalTime`, `ProbabilityTheory.originBoundaryLocalTime`,
  `ProbabilityTheory.boundaryKillWeight`: origin boundary local time and Robin–Dirichlet weight.
* `ProbabilityTheory.integral_brownianHeatKernel_mul_eq`,
  `ProbabilityTheory.memLp_reflectedMollifiedOcc`, `ProbabilityTheory.memLp_reflectedLocalTime`,
  `ProbabilityTheory.memLp_pathUnrefrLocalTime`,
  `ProbabilityTheory.exists_mem_Icc_eq_of_halfLineInner_reflectedLocalTime_ne_zero`: heat-kernel
  convolution, pathwise `L²` membership, and range-support overlap theorem.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Convolution ENNReal InnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### 1. Scales, Mollified Densities, Local Times, and Boundary Killing Weight -/

/-- Dyadic-power mollification scale `ε_n = 16^{-(n + 1)} > 0` (`n : ℕ`). -/
def localTimeScale (n : ℕ) : ℝ := (16 : ℝ) ^ (-((n : ℤ) + 1))

/-- Definitional expansion of `ProbabilityTheory.localTimeScale`. -/
theorem localTimeScale_def (n : ℕ) : localTimeScale n = (16 : ℝ) ^ (-((n : ℤ) + 1)) := by rfl

/-- Representation `localTimeScale n = ((16 : ℝ) ^ (n + 1))⁻¹`. -/
theorem localTimeScale_eq_inv_pow (n : ℕ) : localTimeScale n = ((16 : ℝ) ^ (n + 1))⁻¹ := by
  rw [localTimeScale_def, zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast]

/-- Strict positivity `0 < localTimeScale n`. -/
theorem localTimeScale_pos (n : ℕ) : 0 < localTimeScale n := by
  rw [localTimeScale_eq_inv_pow]
  positivity

/-- Nonnegativity `0 ≤ localTimeScale n`. -/
theorem localTimeScale_nonneg (n : ℕ) : 0 ≤ localTimeScale n := (localTimeScale_pos n).le

/-- Step recurrence `localTimeScale (n + 1) = localTimeScale n / 16`. -/
theorem localTimeScale_succ (n : ℕ) : localTimeScale (n + 1) = localTimeScale n / 16 := by
  rw [localTimeScale_eq_inv_pow, localTimeScale_eq_inv_pow, pow_succ]
  ring

/-- Monotone decrease of `localTimeScale`. -/
theorem localTimeScale_anti : Antitone localTimeScale := by
  intro m n hmn
  rw [localTimeScale_eq_inv_pow, localTimeScale_eq_inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hmn 1))

/-- Square root closed form `Real.sqrt (localTimeScale n) = ((4 : ℝ) ^ (n + 1))⁻¹`. -/
theorem sqrt_localTimeScale (n : ℕ) : Real.sqrt (localTimeScale n) = ((4 : ℝ) ^ (n + 1))⁻¹ := by
  have h16 : (16 : ℝ) ^ (n + 1) = ((4 : ℝ) ^ (n + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm (n + 1) 2, pow_mul]; norm_num
  rw [localTimeScale_eq_inv_pow, Real.sqrt_inv, h16, Real.sqrt_sq (by positivity)]

/-- Convergence `localTimeScale n → 0` as `n → ∞`. -/
theorem tendsto_localTimeScale : Tendsto localTimeScale atTop (𝓝 0) := by
  have hfun : localTimeScale = fun n : ℕ ↦ (1 / 16 : ℝ) * (1 / 16 : ℝ) ^ n := by
    ext n; rw [localTimeScale_eq_inv_pow, pow_succ', mul_inv, one_div, inv_pow]
  rw [hfun, show (0 : ℝ) = (1 / 16 : ℝ) * 0 by ring]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _

/-- **Reflected-kernel mollified occupation density**
`g_n^+(X, t, a) = ∫ s in (0, t], reflectedHeatKernel (localTimeScale n) (X s.toNNReal) a`. -/
def reflectedMollifiedOcc (X : ℝ≥0 → ℝ) (t : ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  ∫ s in Set.Ioc (0 : ℝ) t, reflectedHeatKernel (localTimeScale n) (X s.toNNReal) a

/-- Definitional expansion of `ProbabilityTheory.reflectedMollifiedOcc`. -/
theorem reflectedMollifiedOcc_def (X : ℝ≥0 → ℝ) (t : ℝ) (n : ℕ) (a : ℝ) :
    reflectedMollifiedOcc X t n a =
      ∫ s in Set.Ioc (0 : ℝ) t, reflectedHeatKernel (localTimeScale n) (X s.toNNReal) a := by rfl

/-- Nonnegativity of `reflectedMollifiedOcc`. -/
theorem reflectedMollifiedOcc_nonneg (X : ℝ≥0 → ℝ) (t : ℝ) (n : ℕ) (a : ℝ) :
    0 ≤ reflectedMollifiedOcc X t n a :=
  integral_nonneg fun _ ↦ reflectedHeatKernel_nonneg _ _ _

/-- For `t ≤ 0`, `reflectedMollifiedOcc X t n a` vanishes identically. -/
theorem reflectedMollifiedOcc_of_nonpos {t : ℝ} (ht : t ≤ 0) (X : ℝ≥0 → ℝ) (n : ℕ) (a : ℝ) :
    reflectedMollifiedOcc X t n a = 0 := by
  rw [reflectedMollifiedOcc_def, Set.Ioc_eq_empty (not_lt.mpr ht), Measure.restrict_empty,
    integral_zero_measure]

/-- **Pathwise reflected interior occupation local time** `L_t(X)(a)`: when `0 < t`, `Continuous X`,
`∀ s, 0 ≤ X s`, `0 < a`, `a` lies in the closed path range on `[0, t]`, and `g_n^+(X, t)` is
summably `L²((0, ∞))`-Cauchy, returns the `liminf` of `g_n^+(X, t, a)`, and `0` otherwise. -/
def pathReflectedLocalTime (X : ℝ≥0 → ℝ) (t : ℝ) (a : ℝ) : ℝ :=
  @ite ℝ
    (0 < t ∧ Continuous X ∧ (∀ s, 0 ≤ X s) ∧ 0 < a ∧
      a ∈ Set.Icc (sInf ((fun s : ℝ ↦ X s.toNNReal) '' Set.Icc 0 t))
        (sSup ((fun s : ℝ ↦ X s.toNNReal) '' Set.Icc 0 t)) ∧
      Summable (fun n : ℕ ↦ halfLineL2Norm
        (fun u ↦ reflectedMollifiedOcc X t (n + 1) u - reflectedMollifiedOcc X t n u)))
    (Classical.propDecidable _)
    (Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (reflectedMollifiedOcc X t n a)) atTop).toReal
    0

/-- Definitional expansion of `ProbabilityTheory.pathReflectedLocalTime`. -/
theorem pathReflectedLocalTime_def (X : ℝ≥0 → ℝ) (t : ℝ) (a : ℝ) :
    pathReflectedLocalTime X t a =
      @ite ℝ
        (0 < t ∧ Continuous X ∧ (∀ s, 0 ≤ X s) ∧ 0 < a ∧
          a ∈ Set.Icc (sInf ((fun s : ℝ ↦ X s.toNNReal) '' Set.Icc 0 t))
            (sSup ((fun s : ℝ ↦ X s.toNNReal) '' Set.Icc 0 t)) ∧
          Summable (fun n : ℕ ↦ halfLineL2Norm
            (fun u ↦ reflectedMollifiedOcc X t (n + 1) u - reflectedMollifiedOcc X t n u)))
        (Classical.propDecidable _)
        (Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (reflectedMollifiedOcc X t n a)) atTop).toReal
        0 := by rfl

/-- Nonnegativity of `pathReflectedLocalTime` for all `X, t, a`. -/
theorem pathReflectedLocalTime_nonneg (X : ℝ≥0 → ℝ) (t a : ℝ) :
    0 ≤ pathReflectedLocalTime X t a := by
  classical
  rw [pathReflectedLocalTime_def]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- For `t ≤ 0`, `pathReflectedLocalTime X t a = 0`. -/
theorem pathReflectedLocalTime_of_nonpos_time {t : ℝ} (ht : t ≤ 0) (X : ℝ≥0 → ℝ) (a : ℝ) :
    pathReflectedLocalTime X t a = 0 := by
  rw [pathReflectedLocalTime_def]
  split_ifs with h
  · exact absurd h.1 (not_lt.mpr ht)
  · rfl

/-- For `a ≤ 0`, `pathReflectedLocalTime X t a = 0`. -/
theorem pathReflectedLocalTime_of_nonpos_space {a : ℝ} (ha : a ≤ 0) (X : ℝ≥0 → ℝ) (t : ℝ) :
    pathReflectedLocalTime X t a = 0 := by
  rw [pathReflectedLocalTime_def]
  split_ifs with h
  · exact absurd h.2.2.2.1 (not_lt.mpr ha)
  · rfl

/-- **General-endpoint reflected Brownian bridge local time** on `(0, ∞)`. -/
def reflectedLocalTimeEndpoints {Ω_B : Type*} (t x y : ℝ) (B : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) (a : ℝ) : ℝ :=
  pathReflectedLocalTime (fun s ↦ reflectedBrownianBridgeEndpoints t x y B s ω) t a

/-- Definitional expansion of `ProbabilityTheory.reflectedLocalTimeEndpoints`. -/
theorem reflectedLocalTimeEndpoints_def {Ω_B : Type*} (t x y : ℝ) (B : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) (a : ℝ) :
    reflectedLocalTimeEndpoints t x y B ω a =
      pathReflectedLocalTime (fun s ↦ reflectedBrownianBridgeEndpoints t x y B s ω) t a := by rfl

/-- **Diagonal reflected Brownian bridge local time** `L_t(X_t^{x,x})(ω, a)` on `(0, ∞)`. -/
def reflectedLocalTime {Ω_B : Type*} (t x : ℝ) (B : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) (a : ℝ) : ℝ :=
  pathReflectedLocalTime (fun s ↦ reflectedBrownianBridge t x B s ω) t a

/-- Definitional expansion of `ProbabilityTheory.reflectedLocalTime`. -/
theorem reflectedLocalTime_def {Ω_B : Type*} (t x : ℝ) (B : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) (a : ℝ) :
    reflectedLocalTime t x B ω a =
      pathReflectedLocalTime (fun s ↦ reflectedBrownianBridge t x B s ω) t a := by rfl

/-- Agreement of `reflectedLocalTime` with `reflectedLocalTimeEndpoints` at equal endpoints. -/
theorem reflectedLocalTime_eq_endpoints {Ω_B : Type*} (t x : ℝ) (B : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) (a : ℝ) :
    reflectedLocalTime t x B ω a = reflectedLocalTimeEndpoints t x x B ω a := by
  simp only [reflectedLocalTime_def, reflectedLocalTimeEndpoints_def, reflectedBrownianBridge_def]

/-- Nonnegativity of `reflectedLocalTimeEndpoints` for all parameters and sample points. -/
theorem reflectedLocalTimeEndpoints_nonneg {Ω_B : Type*} (t x y : ℝ) (B : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) (a : ℝ) :
    0 ≤ reflectedLocalTimeEndpoints t x y B ω a :=
  pathReflectedLocalTime_nonneg _ t a

/-- Pathwise nonnegativity `0 ≤ reflectedLocalTime t x B ω a` for all `t, x, a` and `ω`. -/
theorem reflectedLocalTime_nonneg {Ω_B : Type*} (t x : ℝ) (B : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) (a : ℝ) :
    0 ≤ reflectedLocalTime t x B ω a :=
  pathReflectedLocalTime_nonneg _ t a

/-- **Unreflected mollified occupation density**
`h_n(Y, t, b) = ∫ s in (0, t], brownianHeatKernel (localTimeScale n) (Y s.toNNReal - b)`. -/
def unrefrMollifiedOcc (Y : ℝ≥0 → ℝ) (t : ℝ) (n : ℕ) (b : ℝ) : ℝ :=
  ∫ s in Set.Ioc (0 : ℝ) t, brownianHeatKernel (localTimeScale n) (Y s.toNNReal - b)

/-- Definitional expansion of `ProbabilityTheory.unrefrMollifiedOcc`. -/
theorem unrefrMollifiedOcc_def (Y : ℝ≥0 → ℝ) (t : ℝ) (n : ℕ) (b : ℝ) :
    unrefrMollifiedOcc Y t n b =
      ∫ s in Set.Ioc (0 : ℝ) t, brownianHeatKernel (localTimeScale n) (Y s.toNNReal - b) := by rfl

/-- Nonnegativity of `unrefrMollifiedOcc`. -/
theorem unrefrMollifiedOcc_nonneg (Y : ℝ≥0 → ℝ) (t : ℝ) (n : ℕ) (b : ℝ) :
    0 ≤ unrefrMollifiedOcc Y t n b :=
  integral_nonneg fun _ ↦ brownianHeatKernel_nonneg _ _

/-- **Pathwise unreflected occupation local time** `ℓ_t(Y)(b)` on `ℝ`. -/
def pathUnrefrLocalTime (Y : ℝ≥0 → ℝ) (t : ℝ) (b : ℝ) : ℝ :=
  @ite ℝ
    (0 < t ∧ Continuous Y ∧
      b ∈ Set.Icc (sInf ((fun s : ℝ ↦ Y s.toNNReal) '' Set.Icc 0 t))
        (sSup ((fun s : ℝ ↦ Y s.toNNReal) '' Set.Icc 0 t)) ∧
      Summable (fun n : ℕ ↦ Real.sqrt
        (∫ u : ℝ, (unrefrMollifiedOcc Y t (n + 1) u - unrefrMollifiedOcc Y t n u) ^ 2)))
    (Classical.propDecidable _)
    (Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (unrefrMollifiedOcc Y t n b)) atTop).toReal
    0

/-- Definitional expansion of `ProbabilityTheory.pathUnrefrLocalTime`. -/
theorem pathUnrefrLocalTime_def (Y : ℝ≥0 → ℝ) (t : ℝ) (b : ℝ) :
    pathUnrefrLocalTime Y t b =
      @ite ℝ
        (0 < t ∧ Continuous Y ∧
          b ∈ Set.Icc (sInf ((fun s : ℝ ↦ Y s.toNNReal) '' Set.Icc 0 t))
            (sSup ((fun s : ℝ ↦ Y s.toNNReal) '' Set.Icc 0 t)) ∧
          Summable (fun n : ℕ ↦ Real.sqrt
            (∫ u : ℝ, (unrefrMollifiedOcc Y t (n + 1) u - unrefrMollifiedOcc Y t n u) ^ 2)))
        (Classical.propDecidable _)
        (Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (unrefrMollifiedOcc Y t n b)) atTop).toReal
        0 := by rfl

/-- Nonnegativity of `pathUnrefrLocalTime` for all `Y, t, b`. -/
theorem pathUnrefrLocalTime_nonneg (Y : ℝ≥0 → ℝ) (t b : ℝ) :
    0 ≤ pathUnrefrLocalTime Y t b := by
  classical
  rw [pathUnrefrLocalTime_def]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- **Unit-horizon Brownian self-intersection local time**
`L_0(ω_B) = ∫ b : ℝ, ℓ_1(reflectedContMod B · ω_B)(b) ^ 2`. -/
def unitBrownianSelfInter {Ω_B : Type*} (B : ℝ≥0 → Ω_B → ℝ) (ω_B : Ω_B) : ℝ :=
  ∫ b : ℝ, pathUnrefrLocalTime (fun s ↦ reflectedContMod B s ω_B) 1 b ^ 2

/-- Definitional expansion of `ProbabilityTheory.unitBrownianSelfInter`. -/
theorem unitBrownianSelfInter_def {Ω_B : Type*} (B : ℝ≥0 → Ω_B → ℝ) (ω_B : Ω_B) :
    unitBrownianSelfInter B ω_B =
      ∫ b : ℝ, pathUnrefrLocalTime (fun s ↦ reflectedContMod B s ω_B) 1 b ^ 2 := by rfl

/-- Nonnegativity `0 ≤ unitBrownianSelfInter B ω_B` for all `ω_B`. -/
theorem unitBrownianSelfInter_nonneg {Ω_B : Type*} (B : ℝ≥0 → Ω_B → ℝ) (ω_B : Ω_B) :
    0 ≤ unitBrownianSelfInter B ω_B :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- **Pathwise origin boundary local time**
`liminf_{n → ∞} (2 ε_n)⁻¹ ∫ s ∈ (0, t], 1_{[0, ε_n)}(X s.toNNReal)` for `0 < t`, and `0` for
`t ≤ 0`. -/
def pathOriginBoundaryLocalTime (X : ℝ≥0 → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then
    (Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal
      ((1 / (2 * localTimeScale n)) * ∫ s in Set.Ioc (0 : ℝ) t,
        (Set.Ico (0 : ℝ) (localTimeScale n)).indicator (fun _ ↦ (1 : ℝ)) (X s.toNNReal)))
      atTop).toReal
  else 0

/-- Definitional expansion of `ProbabilityTheory.pathOriginBoundaryLocalTime`. -/
theorem pathOriginBoundaryLocalTime_def (X : ℝ≥0 → ℝ) (t : ℝ) :
    pathOriginBoundaryLocalTime X t =
      if 0 < t then
        (Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal
          ((1 / (2 * localTimeScale n)) * ∫ s in Set.Ioc (0 : ℝ) t,
            (Set.Ico (0 : ℝ) (localTimeScale n)).indicator (fun _ ↦ (1 : ℝ)) (X s.toNNReal)))
          atTop).toReal
      else 0 := by rfl

/-- Nonnegativity of `pathOriginBoundaryLocalTime` for all `X` and `t`. -/
theorem pathOriginBoundaryLocalTime_nonneg (X : ℝ≥0 → ℝ) (t : ℝ) :
    0 ≤ pathOriginBoundaryLocalTime X t := by
  rw [pathOriginBoundaryLocalTime_def]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- For `t ≤ 0`, `pathOriginBoundaryLocalTime X t = 0`. -/
theorem pathOriginBoundaryLocalTime_of_nonpos {t : ℝ} (ht : t ≤ 0) (X : ℝ≥0 → ℝ) :
    pathOriginBoundaryLocalTime X t = 0 := by
  rw [pathOriginBoundaryLocalTime_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]

/-- **Origin boundary local time** `𝔏_t^0(X_t^{x,x})(ω)` of the diagonal reflected Brownian
bridge. -/
def originBoundaryLocalTime {Ω_B : Type*} (t x : ℝ) (B : ℝ≥0 → Ω_B → ℝ) (ω : Ω_B × ℝ) : ℝ :=
  pathOriginBoundaryLocalTime (fun s ↦ reflectedBrownianBridge t x B s ω) t

/-- Definitional expansion of `ProbabilityTheory.originBoundaryLocalTime`. -/
theorem originBoundaryLocalTime_def {Ω_B : Type*} (t x : ℝ) (B : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) :
    originBoundaryLocalTime t x B ω =
      pathOriginBoundaryLocalTime (fun s ↦ reflectedBrownianBridge t x B s ω) t := by rfl

/-- Pathwise nonnegativity `0 ≤ originBoundaryLocalTime t x B ω` for all `t, x` and `ω`. -/
theorem originBoundaryLocalTime_nonneg {Ω_B : Type*} (t x : ℝ) (B : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) :
    0 ≤ originBoundaryLocalTime t x B ω :=
  pathOriginBoundaryLocalTime_nonneg _ t

/-- **Robin–Dirichlet boundary killing weight** `κ_w(b)`: `exp(-w₀ * b)` for Robin parameter
`w = (w₀ : ℝ)`, and `1_{b = 0}` for Dirichlet boundary condition `w = ⊤`. -/
def boundaryKillWeight (w : WithTop ℝ) (b : ℝ) : ℝ :=
  match w with
  | (w₀ : ℝ) => Real.exp (-w₀ * b)
  | ⊤ => if b = 0 then 1 else 0

/-- Definitional expansion of `ProbabilityTheory.boundaryKillWeight`. -/
theorem boundaryKillWeight_def (w : WithTop ℝ) (b : ℝ) :
    boundaryKillWeight w b =
      match w with
      | (w₀ : ℝ) => Real.exp (-w₀ * b)
      | ⊤ => if b = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem boundaryKillWeight_coe (w₀ b : ℝ) :
    boundaryKillWeight (w₀ : WithTop ℝ) b = Real.exp (-w₀ * b) := by rfl

@[simp, grind =]
theorem boundaryKillWeight_top (b : ℝ) :
    boundaryKillWeight ⊤ b = if b = 0 then 1 else 0 := by rfl

/-- Nonnegativity of `boundaryKillWeight` for all `w : WithTop ℝ` and `b : ℝ`. -/
theorem boundaryKillWeight_nonneg (w : WithTop ℝ) (b : ℝ) : 0 ≤ boundaryKillWeight w b := by
  cases w with
  | top =>
    rw [boundaryKillWeight_top]
    split_ifs <;> norm_num
  | coe w₀ =>
    rw [boundaryKillWeight_coe]
    exact (Real.exp_pos _).le

/-- At `w = ⊤` (Dirichlet boundary), `boundaryKillWeight ⊤ b ≤ 1` for all `b : ℝ`. -/
theorem boundaryKillWeight_top_le_one (b : ℝ) : boundaryKillWeight ⊤ b ≤ 1 := by
  rw [boundaryKillWeight_top]
  split_ifs <;> norm_num

/-- Borel measurability of `boundaryKillWeight w` for every `w : WithTop ℝ`. -/
@[fun_prop]
theorem measurable_boundaryKillWeight (w : WithTop ℝ) : Measurable (boundaryKillWeight w) := by
  cases w with
  | top =>
    have hfun : boundaryKillWeight ⊤ = fun b : ℝ ↦ if b = 0 then (1 : ℝ) else 0 := by
      ext b; exact boundaryKillWeight_top b
    rw [hfun]
    exact Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const measurable_const
  | coe w₀ =>
    have hfun : boundaryKillWeight (w₀ : WithTop ℝ) = fun b : ℝ ↦ Real.exp (-w₀ * b) := by
      ext b; exact boundaryKillWeight_coe w₀ b
    rw [hfun]
    exact Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)

/-! ### 3. Pathwise `L²` Integrability and Range-Support Intersection -/

/-- Semigroup convolution identity `∫ b, p_α(y - b) * p_β(z - b) = p_{α + β}(y - z)`
for `α, β > 0`. -/
theorem integral_brownianHeatKernel_mul_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (y z : ℝ) :
    ∫ b : ℝ, brownianHeatKernel α (y - b) * brownianHeatKernel β (z - b) =
      brownianHeatKernel (α + β) (y - z) := by
  have hck := congr_fun (TauCeti.heatKernel_convolution_heatKernel (E := ℝ)
    (half_pos hα) (half_pos hβ)) (y - z)
  rw [convolution_def] at hck
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hck
  calc ∫ b : ℝ, brownianHeatKernel α (y - b) * brownianHeatKernel β (z - b)
      = ∫ u : ℝ, brownianHeatKernel α u * brownianHeatKernel β (z - (y - u)) := by
        rw [← integral_sub_left_eq_self
          (fun b : ℝ ↦ brownianHeatKernel α b * brownianHeatKernel β (z - (y - b))) volume y]
        refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
        dsimp only
        rw [show z - (y - (y - b)) = z - b by ring]
    _ = ∫ u : ℝ, TauCeti.heatKernel (α / 2) u * TauCeti.heatKernel (β / 2) (y - z - u) := by
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [show z - (y - u) = -(y - z - u) by ring, brownianHeatKernel_neg,
          brownianHeatKernel_def, brownianHeatKernel_def]
    _ = TauCeti.heatKernel (α / 2 + β / 2) (y - z) := hck
    _ = brownianHeatKernel (α + β) (y - z) := by
        rw [brownianHeatKernel_def, add_div]

private lemma integrable_brownianHeatKernel_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (y z : ℝ) :
    Integrable (fun b : ℝ ↦ brownianHeatKernel α (y - b) * brownianHeatKernel β (z - b)) := by
  refine ((integrable_brownianHeatKernel hβ).comp_sub_left z).bdd_mul
    (((contDiff_brownianHeatKernel (k := 0) α).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (c := (Real.sqrt (2 * Real.pi * α))⁻¹) (Eventually.of_forall fun b ↦ ?_)
  rw [Real.norm_of_nonneg (brownianHeatKernel_nonneg _ _)]
  exact brownianHeatKernel_le_of_pos hα _

private lemma lintegral_sq_mollified_unrefr_le {Y : ℝ≥0 → ℝ} (hY : Measurable Y)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    (∫⁻ b : ℝ, ENNReal.ofReal ((∫ s in Set.Ioc (0 : ℝ) t,
        brownianHeatKernel ε (Y s.toNNReal - b)) ^ 2)) ≤
      ENNReal.ofReal (t ^ 2 * (Real.sqrt (4 * Real.pi * ε))⁻¹) := by
  have hm_ker : Measurable (fun p : ℝ × ℝ ↦ brownianHeatKernel ε (Y p.2.toNNReal - p.1)) :=
    measurable_uncurry_brownianHeatKernel.comp
      (measurable_const.prodMk
        ((hY.comp (measurable_real_toNNReal.comp measurable_snd)).sub measurable_fst))
  have hcs (b : ℝ) :
      (∫ s in Set.Ioc (0 : ℝ) t, brownianHeatKernel ε (Y s.toNNReal - b)) ^ 2 ≤
        t * ∫ s in Set.Ioc (0 : ℝ) t, brownianHeatKernel ε (Y s.toNNReal - b) ^ 2 := by
    let μt := volume.restrict (Set.Ioc (0 : ℝ) t)
    have hμt_real : μt.real Set.univ = t := by
      rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal ht.le]
    have _ : IsFiniteMeasure μt := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
    let f : ℝ → ℝ := fun s ↦ brownianHeatKernel ε (Y s.toNNReal - b)
    have hf_meas : Measurable f := hm_ker.comp (measurable_const.prodMk measurable_id)
    have hf_lp : MemLp f 2 μt := MemLp.of_bound hf_meas.aestronglyMeasurable
      (Real.sqrt (2 * Real.pi * ε))⁻¹ (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (brownianHeatKernel_nonneg _ _)]
        exact brownianHeatKernel_le_of_pos hε _)
    have h1_lp : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μt := memLp_const 1
    have hinner := abs_real_inner_le_norm (h1_lp.toLp _) (hf_lp.toLp f)
    have h1_norm : ‖h1_lp.toLp (fun _ : ℝ ↦ (1 : ℝ))‖ ^ 2 = t := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : ∀ᵐ s ∂μt, ⟪(h1_lp.toLp _ : ℝ → ℝ) s, (h1_lp.toLp _ : ℝ → ℝ) s⟫_ℝ = (1 : ℝ) := by
        filter_upwards [h1_lp.coeFn_toLp] with s hs
        rw [RCLike.inner_apply, conj_trivial, hs]; ring
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, hμt_real]
    have hf_norm : ‖hf_lp.toLp f‖ ^ 2 = ∫ s, f s ^ 2 ∂μt := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf_lp.coeFn_toLp] with s hs
      rw [RCLike.inner_apply, conj_trivial, hs, sq]
    have hint_eq : ⟪h1_lp.toLp _, hf_lp.toLp f⟫_ℝ = ∫ s, f s ∂μt := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h1_lp.coeFn_toLp, hf_lp.coeFn_toLp] with s h1s hfs
      rw [RCLike.inner_apply, conj_trivial, h1s, hfs, mul_one]
    have hsq_le := mul_self_le_mul_self (abs_nonneg _) hinner
    rw [← sq, sq_abs, ← sq, mul_pow, hint_eq, h1_norm, hf_norm] at hsq_le
    exact hsq_le
  have hm_sq : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (brownianHeatKernel ε (Y p.2.toNNReal - p.1) ^ 2)) :=
    (hm_ker.pow_const 2).ennreal_ofReal
  calc (∫⁻ b : ℝ, ENNReal.ofReal ((∫ s in Set.Ioc (0 : ℝ) t,
          brownianHeatKernel ε (Y s.toNNReal - b)) ^ 2))
      ≤ ∫⁻ b : ℝ, ENNReal.ofReal (t * ∫ s in Set.Ioc (0 : ℝ) t,
          brownianHeatKernel ε (Y s.toNNReal - b) ^ 2) :=
        lintegral_mono fun b ↦ ENNReal.ofReal_le_ofReal (hcs b)
    _ = ENNReal.ofReal t * ∫⁻ b : ℝ, ∫⁻ s in Set.Ioc (0 : ℝ) t,
          ENNReal.ofReal (brownianHeatKernel ε (Y s.toNNReal - b) ^ 2) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun b ↦ ?_
        have hint_b : IntegrableOn (fun s ↦ brownianHeatKernel ε (Y s.toNNReal - b) ^ 2)
            (Set.Ioc (0 : ℝ) t) volume := by
          have _ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
            ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
          exact Integrable.of_bound
            ((hm_ker.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
            ((Real.sqrt (2 * Real.pi * ε))⁻¹ ^ 2)
            (Eventually.of_forall fun s ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (brownianHeatKernel_nonneg _ _)
                (brownianHeatKernel_le_of_pos hε _) 2)
        rw [ENNReal.ofReal_mul ht.le,
          ofReal_integral_eq_lintegral_ofReal hint_b (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    _ = ENNReal.ofReal t * ∫⁻ s in Set.Ioc (0 : ℝ) t, ∫⁻ b : ℝ,
          ENNReal.ofReal (brownianHeatKernel ε (Y s.toNNReal - b) ^ 2) := by
        rw [lintegral_lintegral_swap hm_sq.aemeasurable]
    _ = ENNReal.ofReal (t ^ 2 * (Real.sqrt (4 * Real.pi * ε))⁻¹) := by
        have Dinner (s : ℝ) : (∫⁻ b : ℝ,
            ENNReal.ofReal (brownianHeatKernel ε (Y s.toNNReal - b) ^ 2)) =
            ENNReal.ofReal ((Real.sqrt (4 * Real.pi * ε))⁻¹) := by
          simp_rw [sq]
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_brownianHeatKernel_mul hε hε _ _)
            (Eventually.of_forall fun _ ↦ mul_nonneg (brownianHeatKernel_nonneg _ _)
              (brownianHeatKernel_nonneg _ _)),
            integral_brownianHeatKernel_mul_eq hε hε, sub_self,
            brownianHeatKernel_eq_of_pos (add_pos hε hε) 0]
          congr 1
          have h0 : -(0 : ℝ) ^ 2 / (2 * (ε + ε)) = 0 := by ring
          rw [h0, Real.exp_zero, mul_one, show 2 * Real.pi * (ε + ε) = 4 * Real.pi * ε by ring]
        simp_rw [Dinner, setLIntegral_const, Real.volume_Ioc, sub_zero]
        rw [mul_comm (ENNReal.ofReal (Real.sqrt (4 * Real.pi * ε))⁻¹) (ENNReal.ofReal t),
          ← mul_assoc, ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- For any measurable path `Y`, `unrefrMollifiedOcc Y t n` belongs to `L²(ℝ)`. -/
theorem memLp_unrefrMollifiedOcc {Y : ℝ≥0 → ℝ} (hY : Measurable Y) (t : ℝ) (n : ℕ) :
    MemLp (unrefrMollifiedOcc Y t n) 2 volume := by
  by_cases ht : 0 < t
  · have hm : Measurable (unrefrMollifiedOcc Y t n) := by
      unfold unrefrMollifiedOcc
      exact ((measurable_uncurry_brownianHeatKernel.comp
        (measurable_const.prodMk
          ((hY.comp (measurable_real_toNNReal.comp measurable_snd)).sub
            measurable_fst))).stronglyMeasurable.integral_prod_right').measurable
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hm.aestronglyMeasurable, ENNReal.toReal_ofNat]
    have hle : (∫⁻ b : ℝ, ‖unrefrMollifiedOcc Y t n b‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal (t ^ 2 * (Real.sqrt (4 * Real.pi * localTimeScale n))⁻¹) := by
      refine (lintegral_congr fun b ↦ ?_).trans_le
        (lintegral_sq_mollified_unrefr_le hY ht (localTimeScale_pos n))
      rw [Real.eNorm_eq_ofReal (unrefrMollifiedOcc_nonneg Y t n b),
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (unrefrMollifiedOcc_nonneg Y t n b) 2,
        unrefrMollifiedOcc_def]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · have h0 : unrefrMollifiedOcc Y t n = 0 := by
      ext b
      rw [unrefrMollifiedOcc_def, Set.Ioc_eq_empty ht, Measure.restrict_empty,
        integral_zero_measure, Pi.zero_apply]
    rw [h0]
    exact MemLp.zero

/-- Decomposition
`reflectedHeatKernel ε |z| a = brownianHeatKernel ε (z - a) + brownianHeatKernel ε (z + a)`
for all `ε, z, a : ℝ`. -/
theorem reflectedHeatKernel_abs_left (ε z a : ℝ) :
    reflectedHeatKernel ε |z| a = brownianHeatKernel ε (z - a) + brownianHeatKernel ε (z + a) := by
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz, reflectedHeatKernel_def]
  · rw [abs_of_neg hz, reflectedHeatKernel_neg_left, reflectedHeatKernel_def]

/-- Folding identity
`reflectedMollifiedOcc (|Y ·|) t n a = unrefrMollifiedOcc Y t n a + unrefrMollifiedOcc Y t n (-a)`
for any measurable path `Y`. -/
theorem reflectedMollifiedOcc_abs_eq {Y : ℝ≥0 → ℝ} (hY : Measurable Y) (t : ℝ) (n : ℕ) (a : ℝ) :
    reflectedMollifiedOcc (fun s ↦ |Y s|) t n a =
      unrefrMollifiedOcc Y t n a + unrefrMollifiedOcc Y t n (-a) := by
  by_cases ht : 0 < t
  · rw [reflectedMollifiedOcc_def, unrefrMollifiedOcc_def, unrefrMollifiedOcc_def]
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
    have hint (b : ℝ) : IntegrableOn
        (fun s : ℝ ↦ brownianHeatKernel (localTimeScale n) (Y s.toNNReal - b))
        (Set.Ioc (0 : ℝ) t) volume :=
      Integrable.of_bound
        ((measurable_uncurry_brownianHeatKernel.comp
          (measurable_const.prodMk
            ((hY.comp measurable_real_toNNReal).sub measurable_const))).aestronglyMeasurable)
        (Real.sqrt (2 * Real.pi * localTimeScale n))⁻¹
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (brownianHeatKernel_nonneg _ _)]
          exact brownianHeatKernel_le_of_pos (localTimeScale_pos n) _)
    simp_rw [reflectedHeatKernel_abs_left]
    rw [integral_add (hint a) ((hint (-a)).congr_fun
      (fun s _ ↦ by simp only [sub_neg_eq_add]) measurableSet_Ioc)]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by simp only [sub_neg_eq_add]
  · rw [reflectedMollifiedOcc_of_nonpos (not_lt.mp ht), unrefrMollifiedOcc_def,
      unrefrMollifiedOcc_def, Set.Ioc_eq_empty ht, Measure.restrict_empty, integral_zero_measure,
      integral_zero_measure, add_zero]

/-- For any measurable path `X`, `reflectedMollifiedOcc X t n` belongs to `L²((0, ∞))`. -/
theorem memLp_reflectedMollifiedOcc {X : ℝ≥0 → ℝ} (hX : Measurable X) (t : ℝ) (n : ℕ) :
    MemLp (reflectedMollifiedOcc X t n) 2 saoHalfLineMeasure := by
  have h1 : MemLp (unrefrMollifiedOcc X t n) 2 saoHalfLineMeasure :=
    (memLp_unrefrMollifiedOcc hX t n).mono_measure Measure.restrict_le_self
  have h2_full : MemLp (fun a : ℝ ↦ unrefrMollifiedOcc X t n (-a)) 2 volume :=
    (memLp_unrefrMollifiedOcc hX t n).comp_measurePreserving (Measure.measurePreserving_neg volume)
  have h2 : MemLp (fun a : ℝ ↦ unrefrMollifiedOcc X t n (-a)) 2 saoHalfLineMeasure :=
    h2_full.mono_measure Measure.restrict_le_self
  have hsum_eq : (fun a ↦ unrefrMollifiedOcc X t n a + unrefrMollifiedOcc X t n (-a)) =
      fun a ↦ reflectedMollifiedOcc (fun s ↦ |X s|) t n a :=
    funext fun a ↦ (reflectedMollifiedOcc_abs_eq hX t n a).symm
  have hsum_lp :
      MemLp (fun a ↦ reflectedMollifiedOcc (fun s ↦ |X s|) t n a) 2 saoHalfLineMeasure :=
    hsum_eq ▸ (h1.add h2)
  have hbound : ∀ a, ‖reflectedMollifiedOcc X t n a‖ ≤
      ‖reflectedMollifiedOcc (fun s ↦ |X s|) t n a‖ := by
    intro a
    rw [Real.norm_of_nonneg (reflectedMollifiedOcc_nonneg _ _ _ _),
      Real.norm_of_nonneg (reflectedMollifiedOcc_nonneg _ _ _ _),
      reflectedMollifiedOcc_def, reflectedMollifiedOcc_def]
    refine le_of_eq (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_)
    rw [reflectedHeatKernel_abs_left, reflectedHeatKernel_def]
  have hm : Measurable (reflectedMollifiedOcc X t n) := by
    unfold reflectedMollifiedOcc
    exact ((measurable_uncurry_reflectedHeatKernel.comp
      (measurable_const.prodMk
        ((hX.comp (measurable_real_toNNReal.comp measurable_snd)).prodMk
          measurable_fst))).stronglyMeasurable.integral_prod_right').measurable
  exact hsum_lp.mono hm.aestronglyMeasurable (Eventually.of_forall hbound)

/-- Pathwise `L²((0, ∞))` membership of `pathReflectedLocalTime X t` for **all** `X` and `t`. -/
theorem memLp_pathReflectedLocalTime (X : ℝ≥0 → ℝ) (t : ℝ) :
    MemLp (pathReflectedLocalTime X t) 2 saoHalfLineMeasure := by
  classical
  by_cases hcond : 0 < t ∧ Continuous X ∧ (∀ s, 0 ≤ X s) ∧
      Summable (fun n : ℕ ↦ halfLineL2Norm
        (fun u ↦ reflectedMollifiedOcc X t (n + 1) u - reflectedMollifiedOcc X t n u))
  · rcases hcond with ⟨ht, hX_cont, hX_nn, hsum⟩
    have hm_gn (n : ℕ) : Measurable (reflectedMollifiedOcc X t n) := by
      unfold reflectedMollifiedOcc
      exact ((measurable_uncurry_reflectedHeatKernel.comp
        (measurable_const.prodMk
          ((hX_cont.measurable.comp (measurable_real_toNNReal.comp measurable_snd)).prodMk
            measurable_fst))).stronglyMeasurable.integral_prod_right').measurable
    have hm_lim : Measurable (fun a : ℝ ↦
        (Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (reflectedMollifiedOcc X t n a))
          atTop).toReal) :=
      (Measurable.liminf fun n ↦ (hm_gn n).ennreal_ofReal).ennreal_toReal
    let S : Set ℝ := Set.Ioi 0 ∩
      Set.Icc (sInf ((fun s : ℝ ↦ X s.toNNReal) '' Set.Icc 0 t))
        (sSup ((fun s : ℝ ↦ X s.toNNReal) '' Set.Icc 0 t))
    have hS_meas : MeasurableSet S := measurableSet_Ioi.inter measurableSet_Icc
    have heq_ind : pathReflectedLocalTime X t =
        S.indicator (fun a ↦
          (Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (reflectedMollifiedOcc X t n a))
            atTop).toReal) := by
      ext a
      rw [pathReflectedLocalTime_def]
      by_cases haS : a ∈ S
      · rw [Set.indicator_of_mem haS]
        split_ifs with h
        · rfl
        · exact absurd ⟨ht, hX_cont, hX_nn, haS.1, haS.2, hsum⟩ h
      · rw [Set.indicator_of_notMem haS]
        split_ifs with h
        · exact absurd ⟨h.2.2.2.1, h.2.2.2.2.1⟩ haS
        · rfl
    have hm_L : Measurable (pathReflectedLocalTime X t) := by
      rw [heq_ind]; exact hm_lim.indicator hS_meas
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hm_L.aestronglyMeasurable, ENNReal.toReal_ofNat]
    let u : ℕ → SAOHalfLineL2 := fun n ↦
      (memLp_reflectedMollifiedOcc hX_cont.measurable t n).toLp (reflectedMollifiedOcc X t n)
    let B : ℝ := ‖u 0‖ + ∑' k : ℕ, halfLineL2Norm
      (fun a ↦ reflectedMollifiedOcc X t (k + 1) a - reflectedMollifiedOcc X t k a)
    have hB_nn : 0 ≤ B :=
      add_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ halfLineL2Norm_nonneg _)
    have hu_le (n : ℕ) : ‖u n‖ ≤ B := by
      have htel : ‖u n‖ ≤ ‖u 0‖ + ∑ k ∈ Finset.range n, ‖u (k + 1) - u k‖ := by
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ]
          calc ‖u (m + 1)‖ = ‖u m + (u (m + 1) - u m)‖ := by abel_nf
            _ ≤ ‖u m‖ + ‖u (m + 1) - u m‖ := norm_add_le _ _
            _ ≤ ‖u 0‖ + ∑ k ∈ Finset.range m, ‖u (k + 1) - u k‖ + ‖u (m + 1) - u m‖ := by linarith
            _ = ‖u 0‖ + (∑ k ∈ Finset.range m, ‖u (k + 1) - u k‖ + ‖u (m + 1) - u m‖) := by ring
      refine htel.trans (add_le_add_right ?_ _)
      have hterm (k : ℕ) : ‖u (k + 1) - u k‖ = halfLineL2Norm
          (fun a ↦ reflectedMollifiedOcc X t (k + 1) a - reflectedMollifiedOcc X t k a) := by
        have hsub := (memLp_reflectedMollifiedOcc hX_cont.measurable t (k + 1)).sub
          (memLp_reflectedMollifiedOcc hX_cont.measurable t k)
        have heq_u : u (k + 1) - u k = hsub.toLp
            (fun a ↦ reflectedMollifiedOcc X t (k + 1) a - reflectedMollifiedOcc X t k a) := by
          dsimp [u]; rw [← MemLp.toLp_sub]; rfl
        rw [heq_u, norm_toLp_eq_halfLineL2Norm]
      simp_rw [hterm]
      exact hsum.sum_le_tsum (Finset.range n) fun _ _ ↦ halfLineL2Norm_nonneg _
    have hpt (a : ℝ) : ‖pathReflectedLocalTime X t a‖ₑ ^ (2 : ℝ) ≤
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (reflectedMollifiedOcc X t n a ^ 2)) atTop := by
      let z : ℝ≥0∞ := Filter.liminf (fun n ↦ ENNReal.ofReal (reflectedMollifiedOcc X t n a)) atTop
      have h1 : ENNReal.ofReal (pathReflectedLocalTime X t a) ≤ z := by
        rw [heq_ind]
        by_cases haS : a ∈ S
        · rw [Set.indicator_of_mem haS]; exact ENNReal.ofReal_toReal_le
        · rw [Set.indicator_of_notMem haS, ENNReal.ofReal_zero]; exact zero_le
      have hsq_mono : z ^ 2 ≤ Filter.liminf
          (fun n : ℕ ↦ ENNReal.ofReal (reflectedMollifiedOcc X t n a ^ 2)) atTop := by
        rw [sq]
        refine ENNReal.le_liminf_mul.trans_eq (congrArg (Filter.liminf · atTop) ?_)
        ext n
        rw [Pi.mul_apply, ← ENNReal.ofReal_mul (reflectedMollifiedOcc_nonneg X t n a), sq]
      have hpt_step : ENNReal.ofReal (pathReflectedLocalTime X t a) ^ 2 ≤
          Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (reflectedMollifiedOcc X t n a ^ 2)) atTop :=
        (pow_le_pow_left' h1 2).trans hsq_mono
      rw [Real.eNorm_eq_ofReal (pathReflectedLocalTime_nonneg X t a), ENNReal.rpow_two]
      exact hpt_step
    have hfatou : (∫⁻ a, ‖pathReflectedLocalTime X t a‖ₑ ^ (2 : ℝ) ∂saoHalfLineMeasure) ≤
        ENNReal.ofReal (B ^ 2) := by
      calc (∫⁻ a, ‖pathReflectedLocalTime X t a‖ₑ ^ (2 : ℝ) ∂saoHalfLineMeasure)
          ≤ ∫⁻ a, Filter.liminf (fun n : ℕ ↦
              ENNReal.ofReal (reflectedMollifiedOcc X t n a ^ 2)) atTop ∂saoHalfLineMeasure :=
            lintegral_mono hpt
        _ ≤ Filter.liminf (fun n : ℕ ↦ ∫⁻ a,
              ENNReal.ofReal (reflectedMollifiedOcc X t n a ^ 2) ∂saoHalfLineMeasure) atTop :=
            lintegral_liminf_le fun n ↦ ((hm_gn n).pow_const 2).ennreal_ofReal
        _ ≤ ENNReal.ofReal (B ^ 2) := by
            refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
            have hlp := memLp_reflectedMollifiedOcc hX_cont.measurable t n
            rw [← ofReal_integral_eq_lintegral_ofReal hlp.integrable_sq
              (Eventually.of_forall fun _ ↦ sq_nonneg _), ← halfLineL2NormSq_def,
              ← norm_toLp_sq_eq_halfLineL2NormSq hlp]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hu_le n) 2)
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  · have hzero : pathReflectedLocalTime X t = 0 := by
      ext a; rw [pathReflectedLocalTime_def]
      split_ifs with h
      · exact absurd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩ hcond
      · rfl
    rw [hzero]; exact MemLp.zero

/-- Pathwise `L²((0, ∞))` membership of `reflectedLocalTimeEndpoints t x y B ω`. -/
theorem memLp_reflectedLocalTimeEndpoints {Ω_B : Type*} (t x y : ℝ) (B : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) :
    MemLp (reflectedLocalTimeEndpoints t x y B ω) 2 saoHalfLineMeasure :=
  memLp_pathReflectedLocalTime _ t

/-- Pathwise `L²((0, ∞))` membership of `reflectedLocalTime t x B ω` for **all** `t, x` and `ω`. -/
theorem memLp_reflectedLocalTime {Ω_B : Type*} (t x : ℝ) (B : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) :
    MemLp (reflectedLocalTime t x B ω) 2 saoHalfLineMeasure :=
  memLp_pathReflectedLocalTime _ t

/-- Pathwise `L²(ℝ)` membership of `pathUnrefrLocalTime Y t` for **all** `Y` and `t`. -/
theorem memLp_pathUnrefrLocalTime (Y : ℝ≥0 → ℝ) (t : ℝ) :
    MemLp (pathUnrefrLocalTime Y t) 2 volume := by
  classical
  by_cases hcond : 0 < t ∧ Continuous Y ∧
      Summable (fun n : ℕ ↦ Real.sqrt
        (∫ u : ℝ, (unrefrMollifiedOcc Y t (n + 1) u - unrefrMollifiedOcc Y t n u) ^ 2))
  · rcases hcond with ⟨ht, hY_cont, hsum⟩
    have hm_hn (n : ℕ) : Measurable (unrefrMollifiedOcc Y t n) := by
      unfold unrefrMollifiedOcc
      exact ((measurable_uncurry_brownianHeatKernel.comp
        (measurable_const.prodMk
          ((hY_cont.measurable.comp (measurable_real_toNNReal.comp measurable_snd)).sub
            measurable_fst))).stronglyMeasurable.integral_prod_right').measurable
    have hm_lim : Measurable (fun b : ℝ ↦
        (Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (unrefrMollifiedOcc Y t n b))
          atTop).toReal) :=
      (Measurable.liminf fun n ↦ (hm_hn n).ennreal_ofReal).ennreal_toReal
    let S : Set ℝ := Set.Icc (sInf ((fun s : ℝ ↦ Y s.toNNReal) '' Set.Icc 0 t))
      (sSup ((fun s : ℝ ↦ Y s.toNNReal) '' Set.Icc 0 t))
    have heq_ind : pathUnrefrLocalTime Y t =
        S.indicator (fun b ↦
          (Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (unrefrMollifiedOcc Y t n b))
            atTop).toReal) := by
      ext b; rw [pathUnrefrLocalTime_def]
      by_cases hbS : b ∈ S
      · rw [Set.indicator_of_mem hbS]
        split_ifs with h
        · rfl
        · exact absurd ⟨ht, hY_cont, hbS, hsum⟩ h
      · rw [Set.indicator_of_notMem hbS]
        split_ifs with h
        · exact absurd h.2.2.1 hbS
        · rfl
    have hm_L : Measurable (pathUnrefrLocalTime Y t) := by
      rw [heq_ind]; exact hm_lim.indicator measurableSet_Icc
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hm_L.aestronglyMeasurable, ENNReal.toReal_ofNat]
    let u : ℕ → Lp ℝ 2 volume :=
      fun n ↦ (memLp_unrefrMollifiedOcc hY_cont.measurable t n).toLp (unrefrMollifiedOcc Y t n)
    let B : ℝ := ‖u 0‖ + ∑' k : ℕ, Real.sqrt
      (∫ b : ℝ, (unrefrMollifiedOcc Y t (k + 1) b - unrefrMollifiedOcc Y t k b) ^ 2)
    have hu_le (n : ℕ) : ‖u n‖ ≤ B := by
      have htel : ‖u n‖ ≤ ‖u 0‖ + ∑ k ∈ Finset.range n, ‖u (k + 1) - u k‖ := by
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ]
          calc ‖u (m + 1)‖ = ‖u m + (u (m + 1) - u m)‖ := by abel_nf
            _ ≤ ‖u m‖ + ‖u (m + 1) - u m‖ := norm_add_le _ _
            _ ≤ ‖u 0‖ + ∑ k ∈ Finset.range m, ‖u (k + 1) - u k‖ + ‖u (m + 1) - u m‖ := by linarith
            _ = ‖u 0‖ + (∑ k ∈ Finset.range m, ‖u (k + 1) - u k‖ + ‖u (m + 1) - u m‖) := by ring
      refine htel.trans (add_le_add_right ?_ _)
      have hterm (k : ℕ) : ‖u (k + 1) - u k‖ = Real.sqrt
          (∫ b : ℝ, (unrefrMollifiedOcc Y t (k + 1) b - unrefrMollifiedOcc Y t k b) ^ 2) := by
        have hsub := (memLp_unrefrMollifiedOcc hY_cont.measurable t (k + 1)).sub
          (memLp_unrefrMollifiedOcc hY_cont.measurable t k)
        have hnorm_sq : ‖u (k + 1) - u k‖ ^ 2 =
            ∫ b : ℝ, (unrefrMollifiedOcc Y t (k + 1) b - unrefrMollifiedOcc Y t k b) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq_u : u (k + 1) - u k = hsub.toLp
              (unrefrMollifiedOcc Y t (k + 1) - unrefrMollifiedOcc Y t k) := by
            dsimp [u]; rw [← MemLp.toLp_sub]
          rw [heq_u]
          refine integral_congr_ae ?_
          filter_upwards [hsub.coeFn_toLp] with b hb
          rw [RCLike.inner_apply, conj_trivial, hb, Pi.sub_apply]
          exact (sq _).symm
        rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
      simp_rw [hterm]
      exact hsum.sum_le_tsum (Finset.range n) fun _ _ ↦ Real.sqrt_nonneg _
    have hpt (b : ℝ) : ‖pathUnrefrLocalTime Y t b‖ₑ ^ (2 : ℝ) ≤
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (unrefrMollifiedOcc Y t n b ^ 2)) atTop := by
      let z : ℝ≥0∞ := Filter.liminf (fun n ↦ ENNReal.ofReal (unrefrMollifiedOcc Y t n b)) atTop
      have h1 : ENNReal.ofReal (pathUnrefrLocalTime Y t b) ≤ z := by
        rw [heq_ind]
        by_cases hbS : b ∈ S
        · rw [Set.indicator_of_mem hbS]; exact ENNReal.ofReal_toReal_le
        · rw [Set.indicator_of_notMem hbS, ENNReal.ofReal_zero]; exact zero_le
      have hsq_mono : z ^ 2 ≤ Filter.liminf
          (fun n : ℕ ↦ ENNReal.ofReal (unrefrMollifiedOcc Y t n b ^ 2)) atTop := by
        rw [sq]
        refine ENNReal.le_liminf_mul.trans_eq (congrArg (Filter.liminf · atTop) ?_)
        ext n
        rw [Pi.mul_apply, ← ENNReal.ofReal_mul (unrefrMollifiedOcc_nonneg Y t n b), sq]
      have hpt_step : ENNReal.ofReal (pathUnrefrLocalTime Y t b) ^ 2 ≤
          Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (unrefrMollifiedOcc Y t n b ^ 2)) atTop :=
        (pow_le_pow_left' h1 2).trans hsq_mono
      rw [Real.eNorm_eq_ofReal (pathUnrefrLocalTime_nonneg Y t b), ENNReal.rpow_two]
      exact hpt_step
    have hfatou : (∫⁻ b : ℝ, ‖pathUnrefrLocalTime Y t b‖ₑ ^ (2 : ℝ)) ≤
        ENNReal.ofReal (B ^ 2) := by
      calc (∫⁻ b : ℝ, ‖pathUnrefrLocalTime Y t b‖ₑ ^ (2 : ℝ))
          ≤ ∫⁻ b : ℝ, Filter.liminf
              (fun n : ℕ ↦ ENNReal.ofReal (unrefrMollifiedOcc Y t n b ^ 2)) atTop :=
            lintegral_mono hpt
        _ ≤ Filter.liminf (fun n : ℕ ↦ ∫⁻ b : ℝ,
              ENNReal.ofReal (unrefrMollifiedOcc Y t n b ^ 2)) atTop :=
            lintegral_liminf_le fun n ↦ ((hm_hn n).pow_const 2).ennreal_ofReal
        _ ≤ ENNReal.ofReal (B ^ 2) := by
            refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
            have hlp := memLp_unrefrMollifiedOcc hY_cont.measurable t n
            have hnorm_sq : ‖u n‖ ^ 2 = ∫ b : ℝ, unrefrMollifiedOcc Y t n b ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [hlp.coeFn_toLp] with b hb
              rw [RCLike.inner_apply, conj_trivial, hb, sq]
            rw [← ofReal_integral_eq_lintegral_ofReal hlp.integrable_sq
              (Eventually.of_forall fun _ ↦ sq_nonneg _), ← hnorm_sq]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hu_le n) 2)
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  · have hzero : pathUnrefrLocalTime Y t = 0 := by
      ext b; rw [pathUnrefrLocalTime_def]
      split_ifs with h
      · exact absurd ⟨h.1, h.2.1, h.2.2.2⟩ hcond
      · rfl
    rw [hzero]; exact MemLp.zero

/-- **Range-support intersection for reflected local times**: if the `L²((0, ∞))` inner product of
`reflectedLocalTime t x B ω₁` and `reflectedLocalTime u y B ω₂` is nonzero, then the trajectories
`reflectedBrownianBridge t x B · ω₁` on `[0, t]` and `reflectedBrownianBridge u y B · ω₂` on
`[0, u]` intersect at some pair of times `(s₁, s₂)`. -/
theorem exists_mem_Icc_eq_of_halfLineInner_reflectedLocalTime_ne_zero
    {Ω_B : Type*} {t u x y : ℝ} {B : ℝ≥0 → Ω_B → ℝ} {ω₁ ω₂ : Ω_B × ℝ}
    (hne : halfLineInner (reflectedLocalTime t x B ω₁) (reflectedLocalTime u y B ω₂) ≠ 0) :
    ∃ s₁ ∈ Set.Icc (0 : ℝ≥0) t.toNNReal, ∃ s₂ ∈ Set.Icc (0 : ℝ≥0) u.toNNReal,
      reflectedBrownianBridge t x B s₁ ω₁ = reflectedBrownianBridge u y B s₂ ω₂ := by
  classical
  have hex : ∃ a ∈ Set.Ioi (0 : ℝ),
      reflectedLocalTime t x B ω₁ a ≠ 0 ∧ reflectedLocalTime u y B ω₂ a ≠ 0 := by
    by_contra! hall
    apply hne
    rw [halfLineInner_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ ?_
    by_cases h1 : reflectedLocalTime t x B ω₁ a = 0
    · rw [h1, zero_mul]
    · rw [hall a ha h1, mul_zero]
  obtain ⟨a, _, h1, h2⟩ := hex
  have hreach {τ z : ℝ} {ω : Ω_B × ℝ} (hL : reflectedLocalTime τ z B ω a ≠ 0) :
      ∃ s ∈ Set.Icc (0 : ℝ≥0) τ.toNNReal, reflectedBrownianBridge τ z B s ω = a := by
    rw [reflectedLocalTime_def, pathReflectedLocalTime_def] at hL
    have hcond : 0 < τ ∧
        a ∈ Set.Icc
          (sInf ((fun r : ℝ ↦ reflectedBrownianBridge τ z B r.toNNReal ω) '' Set.Icc 0 τ))
          (sSup ((fun r : ℝ ↦ reflectedBrownianBridge τ z B r.toNNReal ω) '' Set.Icc 0 τ)) := by
      by_contra hnot
      apply hL
      split_ifs with h
      · exact absurd ⟨h.1, h.2.2.2.2.1⟩ hnot
      · rfl
    rcases hcond with ⟨hτ, ha_mem⟩
    let g : ℝ → ℝ := fun r ↦ reflectedBrownianBridge τ z B r.toNNReal ω
    have hg_cont : Continuous g :=
      (continuous_reflectedBrownianBridge τ z B ω).comp continuous_real_toNNReal
    have hne_Icc : (Set.Icc (0 : ℝ) τ).Nonempty := ⟨0, le_rfl, hτ.le⟩
    have hcomp_im : IsCompact (g '' Set.Icc 0 τ) := isCompact_Icc.image hg_cont
    have hconn_im : IsPreconnected (g '' Set.Icc 0 τ) :=
      isPreconnected_Icc.image g hg_cont.continuousOn
    have ha_im : a ∈ g '' Set.Icc 0 τ :=
      hconn_im.Icc_subset (hcomp_im.sInf_mem (hne_Icc.image g))
        (hcomp_im.sSup_mem (hne_Icc.image g)) ha_mem
    obtain ⟨r, ⟨hr0, hrτ⟩, hra⟩ := ha_im
    exact ⟨r.toNNReal, ⟨bot_le, Real.toNNReal_le_toNNReal hrτ⟩, hra⟩
  obtain ⟨s₁, hs₁, heq₁⟩ := hreach h1
  obtain ⟨s₂, hs₂, heq₂⟩ := hreach h2
  exact ⟨s₁, hs₁, s₂, hs₂, heq₁.trans heq₂.symm⟩

end ProbabilityTheory
