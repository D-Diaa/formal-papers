/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

/-!
# Autoregressive Quadratic Functionals, Riccati Moment Recursion, and Asymptotic CGF

Exact finite-horizon moment-generating function, exponential-integrability domain equivalence,
non-contractive blow-up, monotone fixed-point convergence, and Cesàro cumulant-generating limit
for the empirical quadratic average `S_T = T⁻¹ * ∑_{t=1}^T X_t²` of a zero-initial first-order
Gaussian autoregressive process `X_0 = 0`, `X_{t+1} = ρ * X_t + ξ_t` (Bryc and Smolenski,
*Statistics & Probability Letters* **17** (1993), 281–285).

## Main declarations

- `ProbabilityTheory.ar1State`, `ProbabilityTheory.ar1QuadAvg`, `ProbabilityTheory.ar1NoiseVec`,
  `ProbabilityTheory.ar1FinQuadSum`, `ProbabilityTheory.ar1FinQuadAvg`,
  `ProbabilityTheory.hasLaw_ar1QuadAvg_of_iIndepFun`, `ProbabilityTheory.ar1RiccatiIter`.
- `ProbabilityTheory.mem_integrableExpSet_ar1FinQuadSum_iff`, `ProbabilityTheory.mgf_ar1FinQuadAvg`,
  `ProbabilityTheory.cgf_ar1FinQuadAvg`, `ProbabilityTheory.mem_integrableExpSet_ar1FinQuadAvg_iff`,
  `ProbabilityTheory.eventually_not_mem_integrableExpSet_ar1FinQuadAvg_of_one_le_abs`.
- `ProbabilityTheory.brycSmolenskiThreshold`, `ProbabilityTheory.ar1RiccatiFixedPt`,
  `ProbabilityTheory.tendsto_ar1RiccatiIter`, `ProbabilityTheory.brycSmolenskiCgf`,
  `ProbabilityTheory.hasDerivAt_brycSmolenskiCgf`, `ProbabilityTheory.brycSmolenskiSaddlePt`,
  `ProbabilityTheory.tendsto_scaledCgf_ar1FinQuadAvg`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Autoregressive Trajectories, Quadratic Averages, and Riccati Iterates -/

section Definitions

/-- Zero-initial first-order autoregressive trajectory `X_0 = 0`, `X_{t+1} = ρ * X_t + ξ t`. -/
def ar1State (ρ : ℝ) (ξ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => ρ * ar1State ρ ξ t + ξ t

@[simp, grind =] theorem ar1State_zero (ρ : ℝ) (ξ : ℕ → ℝ) : ar1State ρ ξ 0 = 0 := rfl

@[simp, grind =]
theorem ar1State_succ (ρ : ℝ) (ξ : ℕ → ℝ) (t : ℕ) :
    ar1State ρ ξ (t + 1) = ρ * ar1State ρ ξ t + ξ t := rfl

theorem ar1State_one (ρ : ℝ) (ξ : ℕ → ℝ) : ar1State ρ ξ 1 = ξ 0 := by simp [ar1State]

/-- Closed-form moving-average expansion `X_t = ∑_{s < t} ρ^(t - 1 - s) * ξ s`. -/
theorem ar1State_eq_sum (ρ : ℝ) (ξ : ℕ → ℝ) (t : ℕ) :
    ar1State ρ ξ t = ∑ s ∈ Finset.range t, ρ ^ (t - 1 - s) * ξ s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ar1State_succ, ih, Finset.sum_range_succ, Finset.mul_sum, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hlt : s < t := Finset.mem_range.mp hs
    rw [show t - s = (t - 1 - s) + 1 by omega, pow_succ']; ring

/-- `ar1State ρ ξ t` depends only on the innovations `ξ s` at indices `s < t`. -/
theorem ar1State_congr {ρ : ℝ} {ξ₁ ξ₂ : ℕ → ℝ} {t : ℕ} (h : ∀ s < t, ξ₁ s = ξ₂ s) :
    ar1State ρ ξ₁ t = ar1State ρ ξ₂ t := by
  rw [ar1State_eq_sum, ar1State_eq_sum]
  exact Finset.sum_congr rfl fun s hs ↦ by rw [h s (Finset.mem_range.mp hs)]

/-- Linearity of `ar1State` under scalar multiplication of the innovation sequence. -/
theorem ar1State_const_mul (ρ c : ℝ) (ξ : ℕ → ℝ) (t : ℕ) :
    ar1State ρ (fun s ↦ c * ξ s) t = c * ar1State ρ ξ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [ar1State_succ, ar1State_succ, ih]; ring

@[simp] theorem ar1State_zero_noise (ρ : ℝ) (t : ℕ) : ar1State ρ 0 t = 0 := by
  induction t with | zero => simp | succ t ih => simp [ih]

/-- Empirical quadratic average `T⁻¹ * ∑_{t=1}^T X_t²` of `ar1State ρ ξ`. -/
def ar1QuadAvg (ρ : ℝ) (T : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ar1State ρ ξ t ^ 2

theorem ar1QuadAvg_def (ρ : ℝ) (T : ℕ) (ξ : ℕ → ℝ) :
    ar1QuadAvg ρ T ξ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ar1State ρ ξ t ^ 2 := rfl

@[simp, grind =] theorem ar1QuadAvg_zero (ρ : ℝ) (ξ : ℕ → ℝ) : ar1QuadAvg ρ 0 ξ = 0 := by
  simp [ar1QuadAvg]

/-- Reindexing `ar1QuadAvg` over `Finset.range T` as `T⁻¹ * ∑_{k < T} X_{k+1}²`. -/
theorem ar1QuadAvg_eq_sum_range (ρ : ℝ) (T : ℕ) (ξ : ℕ → ℝ) :
    ar1QuadAvg ρ T ξ = (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ar1State ρ ξ (k + 1) ^ 2 := by
  rw [ar1QuadAvg_def]; congr 1
  refine Finset.sum_bij (fun t _ ↦ t - 1)
    (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega))
    (fun t₁ ht₁ t₂ ht₂ _ ↦ by have := Finset.mem_Icc.mp ht₁; have := Finset.mem_Icc.mp ht₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
      by omega⟩)
    (fun t ht ↦ by rw [show t - 1 + 1 = t by have := Finset.mem_Icc.mp ht; omega])

/-- `ar1QuadAvg` is everywhere nonnegative. -/
theorem ar1QuadAvg_nonneg (ρ : ℝ) (T : ℕ) (ξ : ℕ → ℝ) : 0 ≤ ar1QuadAvg ρ T ξ :=
  mul_nonneg (inv_nonneg.mpr T.cast_nonneg) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Scaling the innovation sequence by `c` scales `ar1QuadAvg` by `c ^ 2`. -/
theorem ar1QuadAvg_const_mul (ρ c : ℝ) (T : ℕ) (ξ : ℕ → ℝ) :
    ar1QuadAvg ρ T (fun s ↦ c * ξ s) = c ^ 2 * ar1QuadAvg ρ T ξ := by
  rw [ar1QuadAvg_def, ar1QuadAvg_def]; simp_rw [ar1State_const_mul, mul_pow, ← Finset.mul_sum]; ring

@[simp] theorem ar1QuadAvg_zero_noise (ρ : ℝ) (T : ℕ) : ar1QuadAvg ρ T 0 = 0 := by simp [ar1QuadAvg]

/-- Zero-extended innovation trajectory associated to a finite innovation vector `w : Fin T → ℝ`. -/
def ar1NoiseVec {T : ℕ} (w : Fin T → ℝ) (s : ℕ) : ℝ := if h : s < T then w ⟨s, h⟩ else 0

theorem ar1NoiseVec_def {T : ℕ} (w : Fin T → ℝ) (s : ℕ) :
    ar1NoiseVec w s = if h : s < T then w ⟨s, h⟩ else 0 := rfl

@[simp, grind =]
theorem ar1NoiseVec_of_lt {T : ℕ} (w : Fin T → ℝ) {s : ℕ} (hs : s < T) :
    ar1NoiseVec w s = w ⟨s, hs⟩ := by simp [ar1NoiseVec, hs]

@[simp, grind =]
theorem ar1NoiseVec_of_ge {T : ℕ} (w : Fin T → ℝ) {s : ℕ} (hs : T ≤ s) :
    ar1NoiseVec w s = 0 := by simp [ar1NoiseVec, not_lt.mpr hs]

@[simp] theorem ar1NoiseVec_zero_vec (T : ℕ) : ar1NoiseVec (0 : Fin T → ℝ) = 0 := by
  ext s; by_cases hs : s < T <;> simp [ar1NoiseVec, hs]

/-- Unnormalized finite-horizon quadratic functional `∑_{t=1}^T X_t²` on `Fin T → ℝ`. -/
def ar1FinQuadSum (ρ : ℝ) (T : ℕ) (w : Fin T → ℝ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, ar1State ρ (ar1NoiseVec w) t ^ 2

theorem ar1FinQuadSum_def (ρ : ℝ) (T : ℕ) (w : Fin T → ℝ) :
    ar1FinQuadSum ρ T w = ∑ t ∈ Finset.Icc 1 T, ar1State ρ (ar1NoiseVec w) t ^ 2 := rfl

@[simp, grind =]
theorem ar1FinQuadSum_zero (ρ : ℝ) (w : Fin 0 → ℝ) : ar1FinQuadSum ρ 0 w = 0 := by
  simp [ar1FinQuadSum]

/-- `ar1FinQuadSum` is everywhere nonnegative. -/
theorem ar1FinQuadSum_nonneg (ρ : ℝ) (T : ℕ) (w : Fin T → ℝ) : 0 ≤ ar1FinQuadSum ρ T w :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[fun_prop]
private lemma continuous_ar1State_ar1NoiseVec (ρ : ℝ) (T t : ℕ) :
    Continuous (fun w : Fin T → ℝ ↦ ar1State ρ (ar1NoiseVec w) t) := by
  induction t with
  | zero => exact continuous_const
  | succ t ih =>
    simp_rw [ar1State_succ]
    refine (continuous_const.mul ih).add ?_
    by_cases ht : t < T
    · simp_rw [ar1NoiseVec_of_lt _ ht]; exact continuous_apply (⟨t, ht⟩ : Fin T)
    · simp_rw [ar1NoiseVec_of_ge _ (not_lt.mp ht)]; exact continuous_const

@[fun_prop] theorem continuous_ar1FinQuadSum (ρ : ℝ) (T : ℕ) : Continuous (ar1FinQuadSum ρ T) := by
  unfold ar1FinQuadSum; fun_prop

@[fun_prop] theorem measurable_ar1FinQuadSum (ρ : ℝ) (T : ℕ) : Measurable (ar1FinQuadSum ρ T) :=
  (continuous_ar1FinQuadSum ρ T).measurable

/-- Finite-horizon empirical quadratic average `T⁻¹ * ∑_{t=1}^T X_t²` on `Fin T → ℝ`. -/
def ar1FinQuadAvg (ρ : ℝ) (T : ℕ) (w : Fin T → ℝ) : ℝ := ar1QuadAvg ρ T (ar1NoiseVec w)

theorem ar1FinQuadAvg_def (ρ : ℝ) (T : ℕ) (w : Fin T → ℝ) :
    ar1FinQuadAvg ρ T w = ar1QuadAvg ρ T (ar1NoiseVec w) := rfl

theorem ar1FinQuadAvg_eq_inv_mul_sum (ρ : ℝ) (T : ℕ) (w : Fin T → ℝ) :
    ar1FinQuadAvg ρ T w = (T : ℝ)⁻¹ * ar1FinQuadSum ρ T w := rfl

@[simp, grind =] theorem ar1FinQuadAvg_zero (ρ : ℝ) (w : Fin 0 → ℝ) : ar1FinQuadAvg ρ 0 w = 0 := by
  simp [ar1FinQuadAvg]

@[simp] theorem ar1FinQuadAvg_zero_vec (ρ : ℝ) (T : ℕ) : ar1FinQuadAvg ρ T 0 = 0 := by
  simp [ar1FinQuadAvg]

/-- `ar1FinQuadAvg` is everywhere nonnegative. -/
theorem ar1FinQuadAvg_nonneg (ρ : ℝ) (T : ℕ) (w : Fin T → ℝ) : 0 ≤ ar1FinQuadAvg ρ T w :=
  ar1QuadAvg_nonneg ρ T (ar1NoiseVec w)

@[fun_prop] theorem continuous_ar1FinQuadAvg (ρ : ℝ) (T : ℕ) : Continuous (ar1FinQuadAvg ρ T) :=
  continuous_const.mul (continuous_ar1FinQuadSum ρ T)

@[fun_prop] theorem measurable_ar1FinQuadAvg (ρ : ℝ) (T : ℕ) : Measurable (ar1FinQuadAvg ρ T) :=
  (continuous_ar1FinQuadAvg ρ T).measurable

/-- Exact finite-horizon restriction bridge: `ar1QuadAvg ρ T ξ` depends only on the first `T`
innovations `fun i : Fin T ↦ ξ i.1`. -/
theorem ar1QuadAvg_eq_ar1FinQuadAvg (ρ : ℝ) (T : ℕ) (ξ : ℕ → ℝ) :
    ar1QuadAvg ρ T ξ = ar1FinQuadAvg ρ T (fun i : Fin T ↦ ξ i.1) := by
  rw [ar1FinQuadAvg_def, ar1QuadAvg_def, ar1QuadAvg_def]; congr 1
  refine Finset.sum_congr rfl fun t ht ↦ congrArg (· ^ 2) (ar1State_congr fun s hs ↦
    (ar1NoiseVec_of_lt (fun i : Fin T ↦ ξ i.1) (lt_of_lt_of_le hs (Finset.mem_Icc.mp ht).2)).symm)

/-- Law identification between `ar1QuadAvg ρ T` driven by any i.i.d. `gaussianReal 0 v` sequence
`ξ : ℕ → Ω → ℝ` on `(Ω, P)` and `ar1FinQuadAvg ρ T` under `Measure.pi`. -/
theorem hasLaw_ar1QuadAvg_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun ξ P)
    (hlaw : ∀ t : ℕ, HasLaw (ξ t) (gaussianReal 0 v) P) (ρ : ℝ) (T : ℕ) :
    HasLaw (fun ω ↦ ar1QuadAvg ρ T (fun t ↦ ξ t ω))
      ((Measure.pi fun _ : Fin T ↦ gaussianReal 0 v).map (ar1FinQuadAvg ρ T)) P := by
  have hpi := (hindep.precomp Fin.val_injective).hasLaw_pi fun i : Fin T ↦ hlaw i.1
  convert (hasLaw_map (measurable_ar1FinQuadAvg ρ T).aemeasurable).comp hpi using 1
  ext ω; exact ar1QuadAvg_eq_ar1FinQuadAvg ρ T (fun t ↦ ξ t ω)

/-- One-step discrete Riccati map `F(l) = ρ ^ 2 * l / (1 - 2 * v * l) + y`. -/
def ar1RiccatiStep (ρ v y l : ℝ) : ℝ :=
  ρ ^ 2 * l / (1 - 2 * v * l) + y

/-- Definitional expansion of `ar1RiccatiStep`. -/
theorem ar1RiccatiStep_def (ρ v y l : ℝ) :
    ar1RiccatiStep ρ v y l = ρ ^ 2 * l / (1 - 2 * v * l) + y := rfl

/-- Discrete Riccati sequence `λ_0 = y`, `λ_{k+1} = ar1RiccatiStep ρ v y λ_k`. -/
def ar1RiccatiIter (ρ v y : ℝ) : ℕ → ℝ
  | 0 => y
  | k + 1 => ar1RiccatiStep ρ v y (ar1RiccatiIter ρ v y k)

@[simp, grind =] theorem ar1RiccatiIter_zero (ρ v y : ℝ) : ar1RiccatiIter ρ v y 0 = y := rfl

@[simp, grind =]
theorem ar1RiccatiIter_succ (ρ v y : ℝ) (k : ℕ) :
    ar1RiccatiIter ρ v y (k + 1) =
      ρ ^ 2 * ar1RiccatiIter ρ v y k / (1 - 2 * v * ar1RiccatiIter ρ v y k) + y := rfl

/-- Identification of `ar1RiccatiIter ρ v y k` with the `k`-fold iterate of `ar1RiccatiStep`. -/
theorem ar1RiccatiIter_eq_iterate (ρ v y : ℝ) (k : ℕ) :
    ar1RiccatiIter ρ v y k = (ar1RiccatiStep ρ v y)^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

end Definitions

/-! ### 2. Exact Finite-Horizon Riccati MGF, Domain Equivalence, and Non-Contractive Blow-Up -/

section RiccatiMGF

private lemma lintegral_add_sq_eq_unit (m : ℝ) {v : ℝ≥0} (hv : 0 < v) (l : ℝ) :
    ∫⁻ z : ℝ, ENNReal.ofReal (exp (l * (m + z) ^ 2)) ∂gaussianReal 0 v =
      ∫⁻ x : ℝ, ENNReal.ofReal (exp (((v : ℝ) * l) * x ^ 2))
        ∂gaussianReal (m / √(v : ℝ)) 1 := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  let σ : ℝ := √(v : ℝ)
  have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  have hσ_sq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
  let φ : ℝ → ℝ := fun z ↦ m / σ + σ⁻¹ * z
  have hφ_sq : ∀ z : ℝ, l * (m + z) ^ 2 = ((v : ℝ) * l) * (φ z) ^ 2 := fun z ↦ by
    have h1 : σ * φ z = m + z := by dsimp [φ]; field_simp [hσ_ne]
    calc l * (m + z) ^ 2 = l * (σ ^ 2 * (φ z) ^ 2) := by rw [← h1]; ring
      _ = ((v : ℝ) * l) * (φ z) ^ 2 := by rw [hσ_sq]; ring
  have hmap : (gaussianReal 0 v).map φ = gaussianReal (m / σ) 1 := by
    rw [gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow, hσ_sq]
      exact inv_mul_cancel₀ hv_pos.ne'
  simp_rw [hφ_sq]
  rw [← lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (exp (((v : ℝ) * l) * x ^ 2)))
    (g := φ) (by fun_prop) (by fun_prop), hmap]

private lemma lintegral_exp_mul_add_sq_gaussianReal (m : ℝ) (v : ℝ≥0) {l : ℝ}
    (hl : 2 * (v : ℝ) * l < 1) :
    ∫⁻ z : ℝ, ENNReal.ofReal (exp (l * (m + z) ^ 2)) ∂gaussianReal 0 v =
      ENNReal.ofReal ((1 - 2 * (v : ℝ) * l) ^ (-1 / 2 : ℝ) *
        exp (l * m ^ 2 / (1 - 2 * (v : ℝ) * l))) := by
  rcases eq_zero_or_pos v with rfl | hv_pos
  · simp [gaussianReal_zero_var]
  · have hv_real : (0 : ℝ) < (v : ℝ) := hv_pos
    rw [lintegral_add_sq_eq_unit m hv_pos l]
    have ht : (v : ℝ) * l < 2⁻¹ := by linarith
    have hmgf := mgf_sq_gaussianReal_one (m / √(v : ℝ)) ht
    have hb : 0 < 1 - 2 * ((v : ℝ) * l) := by linarith
    have hint : Integrable (fun x : ℝ ↦ exp (((v : ℝ) * l) * x ^ 2))
        (gaussianReal (m / √(v : ℝ)) 1) := by rw [← mgf_pos_iff, hmgf]; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (exp_pos _).le)]
    change ENNReal.ofReal (mgf (fun x ↦ x ^ 2) (gaussianReal (m / √(v : ℝ)) 1) ((v : ℝ) * l)) = _
    rw [hmgf]; congr 1
    have hnum : (m / √(v : ℝ)) ^ 2 * ((v : ℝ) * l) = l * m ^ 2 := by
      rw [div_pow, Real.sq_sqrt hv_real.le]; field_simp [hv_real.ne']
    rw [hnum]; ring_nf

private lemma lintegral_exp_mul_add_sq_gaussianReal_eq_top (m : ℝ) {v : ℝ≥0} (hv : 0 < v)
    {l : ℝ} (hl : 1 ≤ 2 * (v : ℝ) * l) :
    ∫⁻ z : ℝ, ENNReal.ofReal (exp (l * (m + z) ^ 2)) ∂gaussianReal 0 v = ∞ := by
  rw [lintegral_add_sq_eq_unit m hv l]
  by_contra hne_top
  have hint_sq : Integrable (fun x : ℝ ↦ exp (((v : ℝ) * l) * x ^ 2))
      (gaussianReal (m / √(v : ℝ)) 1) :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (exp_pos _).le)).mpr
      (lt_top_iff_ne_top.mpr hne_top)⟩
  have hint_nc : Integrable (fun s : ℝ ↦ exp (((v : ℝ) * l) * s))
      (noncentralChiSquaredMeasure 1 (‖m / √(v : ℝ)‖₊ ^ 2)) := by
    rwa [← gaussianReal_map_sq_noncentral (m / √(v : ℝ)),
      integrable_map_measure (by fun_prop) (by fun_prop)]
  exact not_integrable_exp_mul_noncentralChiSquaredMeasure zero_le_one (Or.inl one_ne_zero)
    (by linarith : (2⁻¹ : ℝ) ≤ (v : ℝ) * l) hint_nc

private def ar1StepFunctional (ρ : ℝ) (n : ℕ) (y l : ℝ) (w : Fin (n + 1) → ℝ) : ℝ :=
  y * (∑ t ∈ Finset.Icc 1 n, ar1State ρ (ar1NoiseVec w) t ^ 2) +
    l * ar1State ρ (ar1NoiseVec w) (n + 1) ^ 2

@[fun_prop]
private lemma continuous_ar1StepFunctional (ρ : ℝ) (n : ℕ) (y l : ℝ) :
    Continuous (ar1StepFunctional ρ n y l) := by unfold ar1StepFunctional; fun_prop

private lemma ar1StepFunctional_self (ρ : ℝ) (n : ℕ) (y : ℝ) (w : Fin (n + 1) → ℝ) :
    ar1StepFunctional ρ n y y w = y * ar1FinQuadSum ρ (n + 1) w := by
  unfold ar1StepFunctional ar1FinQuadSum
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]; ring

private lemma ar1State_insertNth_last (ρ : ℝ) {m : ℕ} (z : ℝ) (u : Fin m → ℝ)
    {t : ℕ} (ht : t ≤ m) :
    ar1State ρ (ar1NoiseVec (@Fin.insertNth m (fun _ ↦ ℝ) (Fin.last m) z u)) t =
      ar1State ρ (ar1NoiseVec u) t := by
  refine ar1State_congr fun s hs ↦ ?_
  have hsm : s < m := lt_of_lt_of_le hs ht
  have hs_succ : s < m + 1 := Nat.lt_succ_of_lt hsm
  rw [ar1NoiseVec_of_lt _ hs_succ, ar1NoiseVec_of_lt _ hsm]
  have hidx : (⟨s, hs_succ⟩ : Fin (m + 1)) = (Fin.last m).succAbove ⟨s, hsm⟩ := by
    ext; simp [Fin.succAbove_last]
  rw [hidx, Fin.insertNth_apply_succAbove]

private lemma ar1StepFunctional_insertNth_last (ρ : ℝ) (n : ℕ) (y l : ℝ)
    (z : ℝ) (u : Fin (n + 1) → ℝ) :
    ar1StepFunctional ρ (n + 1) y l (@Fin.insertNth (n + 1) (fun _ ↦ ℝ) (Fin.last (n + 1)) z u) =
      (y * (∑ t ∈ Finset.Icc 1 n, ar1State ρ (ar1NoiseVec u) t ^ 2) +
        y * ar1State ρ (ar1NoiseVec u) (n + 1) ^ 2) +
        l * (ρ * ar1State ρ (ar1NoiseVec u) (n + 1) + z) ^ 2 := by
  unfold ar1StepFunctional
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum : (∑ t ∈ Finset.Icc 1 (n + 1),
      ar1State ρ (ar1NoiseVec (@Fin.insertNth (n + 1) (fun _ ↦ ℝ) (Fin.last (n + 1)) z u)) t ^ 2) =
      (∑ t ∈ Finset.Icc 1 (n + 1), ar1State ρ (ar1NoiseVec u) t ^ 2) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [ar1State_insertNth_last ρ z u (Finset.mem_Icc.mp ht).2]
  have htop : ar1State ρ
      (ar1NoiseVec (@Fin.insertNth (n + 1) (fun _ ↦ ℝ) (Fin.last (n + 1)) z u)) (n + 2) =
      ρ * ar1State ρ (ar1NoiseVec u) (n + 1) + z := by
    rw [ar1State_succ, ar1State_insertNth_last ρ z u le_rfl,
      ar1NoiseVec_of_lt _ (Nat.lt_succ_self (n + 1))]
    change _ + (@Fin.insertNth (n + 1) (fun _ ↦ ℝ) (Fin.last (n + 1)) z u) (Fin.last (n + 1)) = _
    rw [Fin.insertNth_apply_same]
  rw [hsum, htop, hIcc, Finset.sum_insert (by simp)]; ring

private lemma lintegral_ar1StepFunctional_split (ρ : ℝ) (v : ℝ≥0) (n : ℕ) (y l : ℝ) :
    ∫⁻ w : Fin (n + 2) → ℝ, ENNReal.ofReal (exp (ar1StepFunctional ρ (n + 1) y l w))
      ∂(Measure.pi fun _ : Fin (n + 2) ↦ gaussianReal 0 v) =
    ∫⁻ u : Fin (n + 1) → ℝ,
      ENNReal.ofReal (exp (y * (∑ t ∈ Finset.Icc 1 n, ar1State ρ (ar1NoiseVec u) t ^ 2) +
        y * ar1State ρ (ar1NoiseVec u) (n + 1) ^ 2)) *
      ∫⁻ z : ℝ, ENNReal.ofReal (exp (l * (ρ * ar1State ρ (ar1NoiseVec u) (n + 1) + z) ^ 2))
        ∂gaussianReal 0 v
      ∂(Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 v) := by
  let μ : Fin (n + 2) → Measure ℝ := fun _ ↦ gaussianReal 0 v
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) (Fin.last (n + 1))
  have hmp := (measurePreserving_piFinSuccAbove μ (Fin.last (n + 1))).symm
  have hmeas_F : Measurable (fun w : Fin (n + 2) → ℝ ↦
      ENNReal.ofReal (exp (ar1StepFunctional ρ (n + 1) y l w))) := by fun_prop
  rw [← hmp.map_eq, lintegral_map hmeas_F e.symm.measurable,
    lintegral_prod_symm (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
      ENNReal.ofReal (exp (ar1StepFunctional ρ (n + 1) y l (e.symm p))))
      (hmeas_F.comp e.symm.measurable).aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  have heq : ∀ z : ℝ, ENNReal.ofReal (exp (ar1StepFunctional ρ (n + 1) y l (e.symm (z, u)))) =
      ENNReal.ofReal (exp (y * (∑ t ∈ Finset.Icc 1 n, ar1State ρ (ar1NoiseVec u) t ^ 2) +
        y * ar1State ρ (ar1NoiseVec u) (n + 1) ^ 2)) *
      ENNReal.ofReal (exp (l * (ρ * ar1State ρ (ar1NoiseVec u) (n + 1) + z) ^ 2)) := fun z ↦ by
    change ENNReal.ofReal (exp (ar1StepFunctional ρ (n + 1) y l
      (@Fin.insertNth (n + 1) (fun _ ↦ ℝ) (Fin.last (n + 1)) z u))) = _
    rw [ar1StepFunctional_insertNth_last, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  simp_rw [heq]
  exact lintegral_const_mul _ (by fun_prop)

private lemma ar1StepFunctional_inner_eq (ρ : ℝ) (v : ℝ≥0) (n : ℕ) (y : ℝ) {l : ℝ}
    (hl0 : 2 * (v : ℝ) * l < 1) (u : Fin (n + 1) → ℝ) :
    ENNReal.ofReal (exp (y * (∑ t ∈ Finset.Icc 1 n, ar1State ρ (ar1NoiseVec u) t ^ 2) +
      y * ar1State ρ (ar1NoiseVec u) (n + 1) ^ 2)) *
    (∫⁻ z : ℝ, ENNReal.ofReal (exp (l * (ρ * ar1State ρ (ar1NoiseVec u) (n + 1) + z) ^ 2))
      ∂gaussianReal 0 v) =
    ENNReal.ofReal ((1 - 2 * (v : ℝ) * l) ^ (-1 / 2 : ℝ)) *
      ENNReal.ofReal (exp (ar1StepFunctional ρ n y (ar1RiccatiStep ρ (v : ℝ) y l) u)) := by
  have hb0 : 0 < 1 - 2 * (v : ℝ) * l := by linarith
  rw [lintegral_exp_mul_add_sq_gaussianReal _ v hl0,
    ENNReal.ofReal_mul (Real.rpow_pos_of_pos hb0 _).le, mul_left_comm,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  congr 3
  unfold ar1StepFunctional ar1RiccatiStep
  field_simp [hb0.ne']; ring

private lemma lintegral_ar1StepFunctional (ρ : ℝ) (v : ℝ≥0) :
    ∀ (n : ℕ) (y l : ℝ),
      (∀ k ≤ n, 2 * (v : ℝ) * (ar1RiccatiStep ρ (v : ℝ) y)^[k] l < 1) →
      ∫⁻ w : Fin (n + 1) → ℝ, ENNReal.ofReal (exp (ar1StepFunctional ρ n y l w))
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 v) =
      ENNReal.ofReal (∏ k ∈ Finset.range (n + 1),
        (1 - 2 * (v : ℝ) * (ar1RiccatiStep ρ (v : ℝ) y)^[k] l) ^ (-1 / 2 : ℝ))
  | 0, y, l, hl => by
    have hl0 : 2 * (v : ℝ) * l < 1 := by simpa using hl 0 le_rfl
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 v) 0
    simp_rw [show ∀ w : Fin 1 → ℝ, ar1StepFunctional ρ 0 y l w = l * (0 + w 0) ^ 2 from
      fun w ↦ by simp [ar1StepFunctional]]
    rw [← lintegral_map (f := fun z : ℝ ↦ ENNReal.ofReal (exp (l * (0 + z) ^ 2)))
      (g := fun w : Fin 1 → ℝ ↦ w 0) (by fun_prop) (measurable_pi_apply 0),
      hmp.map_eq, lintegral_exp_mul_add_sq_gaussianReal 0 v hl0]
    simp
  | n + 1, y, l, hl => by
    have hl0 : 2 * (v : ℝ) * l < 1 := by simpa using hl 0 (Nat.zero_le _)
    have hb0 : 0 < 1 - 2 * (v : ℝ) * l := by linarith
    have hl_next : ∀ k ≤ n,
        2 * (v : ℝ) * (ar1RiccatiStep ρ (v : ℝ) y)^[k] (ar1RiccatiStep ρ (v : ℝ) y l) < 1 :=
      fun k hk ↦ by rw [← Function.iterate_succ_apply]; exact hl (k + 1) (Nat.succ_le_succ hk)
    rw [lintegral_ar1StepFunctional_split]
    simp_rw [ar1StepFunctional_inner_eq ρ v n y hl0]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_ar1StepFunctional ρ v n y (ar1RiccatiStep ρ (v : ℝ) y l) hl_next,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hb0 _).le,
      Finset.prod_range_succ' _ (n + 1), Function.iterate_zero_apply, mul_comm]
    simp_rw [Function.iterate_succ_apply]

private lemma lintegral_ar1StepFunctional_lt_top_iff (ρ : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    ∀ (n : ℕ) (y l : ℝ),
      (∫⁻ w : Fin (n + 1) → ℝ, ENNReal.ofReal (exp (ar1StepFunctional ρ n y l w))
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 v)) < ∞ ↔
      ∀ k ≤ n, 2 * (v : ℝ) * (ar1RiccatiStep ρ (v : ℝ) y)^[k] l < 1
  | 0, y, l => by
    refine ⟨fun hlt k hk ↦ ?_, fun hl ↦ ?_⟩
    · obtain rfl := Nat.le_zero.mp hk
      simp only [Function.iterate_zero_apply]
      by_contra hge
      have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 v) 0
      simp_rw [show ∀ w : Fin 1 → ℝ, ar1StepFunctional ρ 0 y l w = l * (0 + w 0) ^ 2 from
        fun w ↦ by simp [ar1StepFunctional]] at hlt
      rw [← lintegral_map (f := fun z : ℝ ↦ ENNReal.ofReal (exp (l * (0 + z) ^ 2)))
        (g := fun w : Fin 1 → ℝ ↦ w 0) (by fun_prop) (measurable_pi_apply 0),
        hmp.map_eq, lintegral_exp_mul_add_sq_gaussianReal_eq_top 0 hv (not_lt.mp hge)] at hlt
      exact lt_irrefl ∞ hlt
    · rw [lintegral_ar1StepFunctional ρ v 0 y l hl]; exact ENNReal.ofReal_lt_top
  | n + 1, y, l => by
    refine ⟨fun hlt ↦ ?_, fun hl ↦ ?_⟩
    · rw [lintegral_ar1StepFunctional_split] at hlt
      have hl0 : 2 * (v : ℝ) * l < 1 := by
        by_contra hge
        have htop : ∀ u : Fin (n + 1) → ℝ,
            ENNReal.ofReal (exp (y * (∑ t ∈ Finset.Icc 1 n, ar1State ρ (ar1NoiseVec u) t ^ 2) +
              y * ar1State ρ (ar1NoiseVec u) (n + 1) ^ 2)) *
            (∫⁻ z : ℝ, ENNReal.ofReal (exp (l * (ρ * ar1State ρ (ar1NoiseVec u) (n + 1) + z) ^ 2))
              ∂gaussianReal 0 v) = ∞ := fun u ↦ by
          rw [lintegral_exp_mul_add_sq_gaussianReal_eq_top _ hv (not_lt.mp hge)]
          exact ENNReal.mul_top ((ENNReal.ofReal_pos.mpr (exp_pos _)).ne')
        simp_rw [htop, lintegral_const, measure_univ, mul_one] at hlt
        exact lt_irrefl ∞ hlt
      have hb0 : 0 < 1 - 2 * (v : ℝ) * l := by linarith
      simp_rw [ar1StepFunctional_inner_eq ρ v n y hl0] at hlt
      rw [lintegral_const_mul _ (by fun_prop)] at hlt
      have hc_pos : ENNReal.ofReal ((1 - 2 * (v : ℝ) * l) ^ (-1 / 2 : ℝ)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hb0 _)).ne'
      have hnext_lt : (∫⁻ u : Fin (n + 1) → ℝ,
          ENNReal.ofReal (exp (ar1StepFunctional ρ n y (ar1RiccatiStep ρ (v : ℝ) y l) u))
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 v)) < ∞ := by
        by_contra htop
        rw [eq_top_iff.mpr (not_lt.mp htop), ENNReal.mul_top hc_pos] at hlt
        exact lt_irrefl ∞ hlt
      have hrec := (lintegral_ar1StepFunctional_lt_top_iff ρ hv n y
        (ar1RiccatiStep ρ (v : ℝ) y l)).mp hnext_lt
      intro k hk
      cases k with
      | zero => simpa using hl0
      | succ k => rw [Function.iterate_succ_apply]; exact hrec k (Nat.le_of_succ_le_succ hk)
    · rw [lintegral_ar1StepFunctional ρ v (n + 1) y l hl]; exact ENNReal.ofReal_lt_top

/-- Sufficient condition for exponential integrability of `ar1FinQuadSum ρ T`: if every Riccati
iterate `λ_k` (`k < T`) satisfies `2 * v * λ_k < 1`, then `y` belongs to `integrableExpSet`. -/
theorem mem_integrableExpSet_ar1FinQuadSum (ρ : ℝ) (v : ℝ≥0) (T : ℕ) {y : ℝ}
    (hy : ∀ k < T, 2 * (v : ℝ) * ar1RiccatiIter ρ (v : ℝ) y k < 1) :
    y ∈ integrableExpSet (ar1FinQuadSum ρ T) (Measure.pi fun _ : Fin T ↦ gaussianReal 0 v) := by
  cases T with
  | zero => simp [integrableExpSet]
  | succ n =>
    simp only [integrableExpSet, mem_ofPred_eq]
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (exp_pos _).le)]
    simp_rw [← ar1StepFunctional_self]
    rw [lintegral_ar1StepFunctional ρ v n y y (fun k hk ↦ by
      rw [← ar1RiccatiIter_eq_iterate]; exact hy k (Nat.lt_succ_of_le hk))]
    exact ENNReal.ofReal_lt_top

/-- **Exact finite-horizon Riccati MGF formula (`ar1FinQuadSum`)**: whenever `2 * v * λ_k < 1`
for all `k < T`, `mgf (ar1FinQuadSum ρ T) P y = ∏_{k < T} (1 - 2 * v * λ_k)^(-1/2)`. -/
theorem mgf_ar1FinQuadSum (ρ : ℝ) (v : ℝ≥0) (T : ℕ) {y : ℝ}
    (hy : ∀ k < T, 2 * (v : ℝ) * ar1RiccatiIter ρ (v : ℝ) y k < 1) :
    mgf (ar1FinQuadSum ρ T) (Measure.pi fun _ : Fin T ↦ gaussianReal 0 v) y =
      ∏ k ∈ Finset.range T,
        (1 - 2 * (v : ℝ) * ar1RiccatiIter ρ (v : ℝ) y k) ^ (-1 / 2 : ℝ) := by
  cases T with
  | zero => simp [mgf]
  | succ n =>
    have hint := mem_integrableExpSet_ar1FinQuadSum ρ v (n + 1) hy
    have hlint : ∫⁻ w : Fin (n + 1) → ℝ,
        ENNReal.ofReal (exp (y * ar1FinQuadSum ρ (n + 1) w))
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 v) =
      ENNReal.ofReal (∏ k ∈ Finset.range (n + 1),
        (1 - 2 * (v : ℝ) * ar1RiccatiIter ρ (v : ℝ) y k) ^ (-1 / 2 : ℝ)) := by
      simp_rw [← ar1StepFunctional_self]
      rw [lintegral_ar1StepFunctional ρ v n y y (fun k hk ↦ by
        rw [← ar1RiccatiIter_eq_iterate]; exact hy k (Nat.lt_succ_of_le hk))]
      simp_rw [ar1RiccatiIter_eq_iterate]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (exp_pos _).le)] at hlint
    have hprod_nn : 0 ≤ ∏ k ∈ Finset.range (n + 1),
        (1 - 2 * (v : ℝ) * ar1RiccatiIter ρ (v : ℝ) y k) ^ (-1 / 2 : ℝ) :=
      Finset.prod_nonneg fun k hk ↦
        (Real.rpow_pos_of_pos (by linarith [hy k (Finset.mem_range.mp hk)]) _).le
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (exp_pos _).le),
      ENNReal.toReal_ofReal hprod_nn, mgf] using congrArg ENNReal.toReal hlint

/-- **Exact exponential-integrability domain of `ar1FinQuadSum`** for `v > 0`: `y` belongs to
`integrableExpSet` if and only if `2 * v * λ_k < 1` for every `k < T`. -/
theorem mem_integrableExpSet_ar1FinQuadSum_iff (ρ : ℝ) {v : ℝ≥0} (hv : 0 < v) (T : ℕ) (y : ℝ) :
    y ∈ integrableExpSet (ar1FinQuadSum ρ T) (Measure.pi fun _ : Fin T ↦ gaussianReal 0 v) ↔
      ∀ k < T, 2 * (v : ℝ) * ar1RiccatiIter ρ (v : ℝ) y k < 1 := by
  cases T with
  | zero => simp [integrableExpSet]
  | succ n =>
    refine ⟨fun hy k hk ↦ ?_, mem_integrableExpSet_ar1FinQuadSum ρ v (n + 1)⟩
    have hfin : ∫⁻ w : Fin (n + 1) → ℝ, ENNReal.ofReal (exp (ar1StepFunctional ρ n y y w))
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 v) < ∞ := by
      simp_rw [ar1StepFunctional_self]
      rw [← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (exp_pos _).le)]; exact hy.2
    rw [ar1RiccatiIter_eq_iterate]
    exact (lintegral_ar1StepFunctional_lt_top_iff ρ hv n y y).mp hfin k (Nat.le_of_lt_succ hk)

private lemma exp_mul_ar1FinQuadAvg_eq (ρ : ℝ) {T : ℕ} (hT : T ≠ 0) (y : ℝ) :
    (fun w : Fin T → ℝ ↦ exp ((y * (T : ℝ)) * ar1FinQuadAvg ρ T w)) =
      fun w : Fin T → ℝ ↦ exp (y * ar1FinQuadSum ρ T w) := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
  ext w; rw [ar1FinQuadAvg_eq_inv_mul_sum]; congr 1; field_simp [hT_ne]

/-- Sufficient condition for exponential integrability of `ar1FinQuadAvg ρ T` at `y * T`. -/
theorem mem_integrableExpSet_ar1FinQuadAvg (ρ : ℝ) (v : ℝ≥0) (T : ℕ) {y : ℝ}
    (hy : ∀ k < T, 2 * (v : ℝ) * ar1RiccatiIter ρ (v : ℝ) y k < 1) :
    y * (T : ℝ) ∈ integrableExpSet (ar1FinQuadAvg ρ T)
      (Measure.pi fun _ : Fin T ↦ gaussianReal 0 v) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp [integrableExpSet]
  · simp only [integrableExpSet, mem_ofPred_eq, exp_mul_ar1FinQuadAvg_eq ρ hT y]
    exact mem_integrableExpSet_ar1FinQuadSum ρ v T hy

/-- **Exact finite-horizon Riccati MGF formula (`ar1FinQuadAvg`)**: whenever `2 * v * λ_k < 1`
for all `k < T`, `mgf (ar1FinQuadAvg ρ T) P (y * T) = ∏_{k < T} (1 - 2 * v * λ_k)^(-1/2)`. -/
theorem mgf_ar1FinQuadAvg (ρ : ℝ) (v : ℝ≥0) (T : ℕ) {y : ℝ}
    (hy : ∀ k < T, 2 * (v : ℝ) * ar1RiccatiIter ρ (v : ℝ) y k < 1) :
    mgf (ar1FinQuadAvg ρ T) (Measure.pi fun _ : Fin T ↦ gaussianReal 0 v) (y * (T : ℝ)) =
      ∏ k ∈ Finset.range T,
        (1 - 2 * (v : ℝ) * ar1RiccatiIter ρ (v : ℝ) y k) ^ (-1 / 2 : ℝ) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp [mgf]
  · rw [← mgf_ar1FinQuadSum ρ v T hy, mgf, mgf, exp_mul_ar1FinQuadAvg_eq ρ hT y]

/-- **Exact finite-horizon Riccati CGF formula (`ar1FinQuadAvg`)**: whenever `2 * v * λ_k < 1`
for all `k < T`,
`cgf (ar1FinQuadAvg ρ T) P (y * T) = ∑_{k < T} -(1/2) * log (1 - 2 * v * λ_k)`. -/
theorem cgf_ar1FinQuadAvg (ρ : ℝ) (v : ℝ≥0) (T : ℕ) {y : ℝ}
    (hy : ∀ k < T, 2 * (v : ℝ) * ar1RiccatiIter ρ (v : ℝ) y k < 1) :
    cgf (ar1FinQuadAvg ρ T) (Measure.pi fun _ : Fin T ↦ gaussianReal 0 v) (y * (T : ℝ)) =
      ∑ k ∈ Finset.range T,
        -(1 / 2 : ℝ) * Real.log (1 - 2 * (v : ℝ) * ar1RiccatiIter ρ (v : ℝ) y k) := by
  rw [cgf, mgf_ar1FinQuadAvg ρ v T hy, Real.log_prod fun k hk ↦
    (Real.rpow_pos_of_pos (by linarith [hy k (Finset.mem_range.mp hk)]) _).ne']
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Real.log_rpow (by linarith [hy k (Finset.mem_range.mp hk)])]; ring

/-- **Exact exponential-integrability domain of `ar1FinQuadAvg` at `y * T`** (`v > 0`, `1 ≤ T`). -/
theorem mem_integrableExpSet_ar1FinQuadAvg_iff (ρ : ℝ) {v : ℝ≥0} (hv : 0 < v) {T : ℕ}
    (hT : 1 ≤ T) (y : ℝ) :
    y * (T : ℝ) ∈ integrableExpSet (ar1FinQuadAvg ρ T)
        (Measure.pi fun _ : Fin T ↦ gaussianReal 0 v) ↔
      ∀ k < T, 2 * (v : ℝ) * ar1RiccatiIter ρ (v : ℝ) y k < 1 := by
  rw [← mem_integrableExpSet_ar1FinQuadSum_iff ρ hv T y]
  simp only [integrableExpSet, mem_ofPred_eq, exp_mul_ar1FinQuadAvg_eq ρ (by omega : T ≠ 0) y]

/-- Transfer of the exact Riccati MGF formula to any i.i.d. `gaussianReal 0 v` sequence `ξ`. -/
theorem mgf_ar1QuadAvg_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} {v : ℝ≥0} (hindep : iIndepFun ξ P)
    (hlaw : ∀ t : ℕ, HasLaw (ξ t) (gaussianReal 0 v) P) (ρ : ℝ) (T : ℕ) {y : ℝ}
    (hy : ∀ k < T, 2 * (v : ℝ) * ar1RiccatiIter ρ (v : ℝ) y k < 1) :
    mgf (fun ω ↦ ar1QuadAvg ρ T (fun t ↦ ξ t ω)) P (y * (T : ℝ)) =
      ∏ k ∈ Finset.range T,
        (1 - 2 * (v : ℝ) * ar1RiccatiIter ρ (v : ℝ) y k) ^ (-1 / 2 : ℝ) := by
  have hS := hasLaw_ar1QuadAvg_of_iIndepFun hindep hlaw ρ T
  rw [← mgf_id_map hS.aemeasurable, hS.map_eq,
    mgf_id_map (measurable_ar1FinQuadAvg ρ T).aemeasurable, mgf_ar1FinQuadAvg ρ v T hy]

/-- **Non-contractive blow-up (`1 ≤ |ρ|`)**: when `1 ≤ |ρ|` and `0 < v`, for every `y > 0` the
scaled parameter `y * T` eventually leaves `integrableExpSet (ar1FinQuadAvg ρ T)` as `T → ∞`. -/
theorem eventually_not_mem_integrableExpSet_ar1FinQuadAvg_of_one_le_abs {ρ : ℝ} (hρ : 1 ≤ |ρ|)
    {v : ℝ≥0} (hv : 0 < v) {y : ℝ} (hy : 0 < y) :
    ∀ᶠ T : ℕ in atTop,
      y * (T : ℝ) ∉ integrableExpSet (ar1FinQuadAvg ρ T)
        (Measure.pi fun _ : Fin T ↦ gaussianReal 0 v) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  have hρ_sq : 1 ≤ ρ ^ 2 := by nlinarith [sq_abs ρ]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * (v : ℝ) * y))
  filter_upwards [eventually_ge_atTop (N + 1)] with T hT hmem
  have hall := (mem_integrableExpSet_ar1FinQuadAvg_iff ρ hv (by omega) y).mp hmem
  have hlin : ∀ k ≤ N, ((k : ℝ) + 1) * y ≤ ar1RiccatiIter ρ (v : ℝ) y k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have ih_k := ih (Nat.le_of_succ_le hk)
      set a := ar1RiccatiIter ρ (v : ℝ) y k
      have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ih_k
      have hb_pos : 0 < 1 - 2 * (v : ℝ) * a := by linarith [hall k (by omega)]
      have hquot : a ≤ ρ ^ 2 * a / (1 - 2 * (v : ℝ) * a) := by
        rw [le_div_iff₀ hb_pos]
        calc a * (1 - 2 * (v : ℝ) * a) ≤ a * 1 :=
              mul_le_mul_of_nonneg_left (by nlinarith) ha_pos.le
          _ ≤ ρ ^ 2 * a := by nlinarith
      rw [ar1RiccatiIter_succ]; push_cast; linarith
  have hN_val := hlin N le_rfl
  have hN_lt := hall N (by omega)
  have hgt : 1 < (N : ℝ) * (2 * (v : ℝ) * y) :=
    (div_lt_iff₀ (by positivity : 0 < 2 * (v : ℝ) * y)).mp hN
  nlinarith

/-- Concrete non-contractive separation witness at unit random walk `ρ = 1`, `v = 1`. -/
theorem not_mem_integrableExpSet_ar1QuadAvg_one {y : ℝ} (hy : 0 < y) :
    ∀ᶠ T : ℕ in atTop,
      y * (T : ℝ) ∉ integrableExpSet (ar1FinQuadAvg 1 T)
        (Measure.pi fun _ : Fin T ↦ gaussianReal 0 1) :=
  eventually_not_mem_integrableExpSet_ar1FinQuadAvg_of_one_le_abs (by simp) zero_lt_one hy

end RiccatiMGF

/-! ### 3. Riccati Fixed-Point Convergence and Asymptotic Cumulant-Generating Function -/

section RiccatiCGF

private lemma one_sub_sq_pos {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  nlinarith [sq_abs ρ, abs_nonneg ρ]

/-- Critical Riccati threshold `y_c(ρ, v) = (1 - |ρ|) ^ 2 / (2 * v)`. -/
def brycSmolenskiThreshold (ρ v : ℝ) : ℝ := (1 - |ρ|) ^ 2 / (2 * v)

theorem brycSmolenskiThreshold_def (ρ v : ℝ) :
    brycSmolenskiThreshold ρ v = (1 - |ρ|) ^ 2 / (2 * v) := rfl

/-- Strict positivity of `brycSmolenskiThreshold ρ v` when `|ρ| < 1` and `0 < v`. -/
theorem brycSmolenskiThreshold_pos {ρ v : ℝ} (hρ : |ρ| < 1) (hv : 0 < v) :
    0 < brycSmolenskiThreshold ρ v :=
  div_pos (sq_pos_of_pos (sub_pos.mpr hρ)) (by positivity)

/-- Algebraic discriminant `Δ(ρ, v, y) = (1 + ρ ^ 2 - 2 * v * y) ^ 2 - 4 * ρ ^ 2`. -/
def brycSmolenskiDiscr (ρ v y : ℝ) : ℝ := (1 + ρ ^ 2 - 2 * v * y) ^ 2 - 4 * ρ ^ 2

theorem brycSmolenskiDiscr_def (ρ v y : ℝ) :
    brycSmolenskiDiscr ρ v y = (1 + ρ ^ 2 - 2 * v * y) ^ 2 - 4 * ρ ^ 2 := rfl

private lemma brycSmolenskiDiscr_eq_mul (ρ v y : ℝ) :
    brycSmolenskiDiscr ρ v y = ((1 - |ρ|) ^ 2 - 2 * v * y) * ((1 + |ρ|) ^ 2 - 2 * v * y) := by
  rw [brycSmolenskiDiscr_def, ← sq_abs ρ]; ring

private lemma brycSmolenskiDiscr_alt (ρ v y : ℝ) :
    brycSmolenskiDiscr ρ v y = (1 - ρ ^ 2 + 2 * v * y) ^ 2 - 8 * v * y := by
  rw [brycSmolenskiDiscr_def]; ring

/-- Equivalent bound `2 * v * y < (1 - |ρ|) ^ 2` for `y < brycSmolenskiThreshold ρ v` (`0 < v`). -/
theorem two_mul_lt_of_lt_brycSmolenskiThreshold {ρ v y : ℝ} (hv : 0 < v)
    (hy : y < brycSmolenskiThreshold ρ v) : 2 * v * y < (1 - |ρ|) ^ 2 := by
  linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * v)).mp hy]

/-- Strict positivity of `brycSmolenskiDiscr ρ v y` below `brycSmolenskiThreshold ρ v` (`0 < v`). -/
theorem brycSmolenskiDiscr_pos {ρ v y : ℝ} (hv : 0 < v) (hy : y < brycSmolenskiThreshold ρ v) :
    0 < brycSmolenskiDiscr ρ v y := by
  have h2vy := two_mul_lt_of_lt_brycSmolenskiThreshold hv hy
  rw [brycSmolenskiDiscr_eq_mul]
  exact mul_pos (sub_pos.mpr h2vy) (by nlinarith [abs_nonneg ρ])

private lemma one_add_sq_sub_two_mul_pos {ρ v y : ℝ} (hv : 0 < v)
    (hy : y < brycSmolenskiThreshold ρ v) : 0 < 1 + ρ ^ 2 - 2 * v * y := by
  linarith [two_mul_lt_of_lt_brycSmolenskiThreshold hv hy, abs_nonneg ρ,
    show 1 + ρ ^ 2 - 2 * v * y = ((1 - |ρ|) ^ 2 - 2 * v * y) + 2 * |ρ| by rw [← sq_abs ρ]; ring]

/-- Smaller fixed point `λ_-(ρ, v, y)` of the Riccati step `ar1RiccatiStep ρ v y`. -/
def ar1RiccatiFixedPt (ρ v y : ℝ) : ℝ :=
  (1 - ρ ^ 2 + 2 * v * y - √(brycSmolenskiDiscr ρ v y)) / (4 * v)

theorem ar1RiccatiFixedPt_def (ρ v y : ℝ) :
    ar1RiccatiFixedPt ρ v y =
      (1 - ρ ^ 2 + 2 * v * y - √(brycSmolenskiDiscr ρ v y)) / (4 * v) := rfl

private def ar1RiccatiUpperRoot (ρ v y : ℝ) : ℝ :=
  (1 - ρ ^ 2 + 2 * v * y + √(brycSmolenskiDiscr ρ v y)) / (4 * v)

/-- Algebraic identity for `1 - 2 * v * ar1RiccatiFixedPt ρ v y` when `v ≠ 0`. -/
theorem one_sub_two_mul_ar1RiccatiFixedPt (ρ : ℝ) {v : ℝ} (hv : v ≠ 0) (y : ℝ) :
    1 - 2 * v * ar1RiccatiFixedPt ρ v y =
      (1 + ρ ^ 2 - 2 * v * y + √(brycSmolenskiDiscr ρ v y)) / 2 := by
  dsimp [ar1RiccatiFixedPt]; field_simp [hv]; ring

private lemma two_mul_ar1RiccatiFixedPt_lt_one {ρ v y : ℝ} (hv : 0 < v)
    (hy : y < brycSmolenskiThreshold ρ v) : 2 * v * ar1RiccatiFixedPt ρ v y < 1 := by
  have hpos : 0 < 1 - 2 * v * ar1RiccatiFixedPt ρ v y := by
    rw [one_sub_two_mul_ar1RiccatiFixedPt ρ hv.ne' y]
    linarith [one_add_sq_sub_two_mul_pos hv hy, Real.sqrt_pos.mpr (brycSmolenskiDiscr_pos hv hy)]
  linarith

private lemma ar1Riccati_quad_eq {ρ v y : ℝ} (hv : 0 < v)
    (hy : y < brycSmolenskiThreshold ρ v) (l : ℝ) :
    2 * v * (l - ar1RiccatiFixedPt ρ v y) * (l - ar1RiccatiUpperRoot ρ v y) =
      2 * v * l ^ 2 - (1 - ρ ^ 2 + 2 * v * y) * l + y := by
  have hsq : √(brycSmolenskiDiscr ρ v y) ^ 2 = (1 - ρ ^ 2 + 2 * v * y) ^ 2 - 8 * v * y := by
    rw [Real.sq_sqrt (brycSmolenskiDiscr_pos hv hy).le, brycSmolenskiDiscr_alt]
  have h1 : 2 * v * (l - ar1RiccatiFixedPt ρ v y) * (l - ar1RiccatiUpperRoot ρ v y) =
      ((4 * v * l - (1 - ρ ^ 2 + 2 * v * y)) ^ 2 - √(brycSmolenskiDiscr ρ v y) ^ 2) / (8 * v) := by
    dsimp [ar1RiccatiFixedPt, ar1RiccatiUpperRoot]; field_simp [hv.ne']; ring
  rw [h1, hsq]; field_simp [hv.ne']; ring

private lemma ar1RiccatiStep_sub_self {ρ v y l : ℝ} (hv : 0 < v)
    (hy : y < brycSmolenskiThreshold ρ v) (hl : 1 - 2 * v * l ≠ 0) :
    ar1RiccatiStep ρ v y l - l =
      2 * v * (l - ar1RiccatiFixedPt ρ v y) * (l - ar1RiccatiUpperRoot ρ v y) /
        (1 - 2 * v * l) := by
  rw [ar1Riccati_quad_eq hv hy l, ar1RiccatiStep_def, eq_div_iff hl]
  calc (ρ ^ 2 * l / (1 - 2 * v * l) + y - l) * (1 - 2 * v * l)
      = ρ ^ 2 * l / (1 - 2 * v * l) * (1 - 2 * v * l) + (y - l) * (1 - 2 * v * l) := by ring
    _ = 2 * v * l ^ 2 - (1 - ρ ^ 2 + 2 * v * y) * l + y := by rw [div_mul_cancel₀ _ hl]; ring

/-- `ar1RiccatiFixedPt ρ v y` is a fixed point of `ar1RiccatiStep ρ v y`. -/
theorem ar1RiccatiStep_fixedPt {ρ v y : ℝ} (hv : 0 < v) (hy : y < brycSmolenskiThreshold ρ v) :
    ar1RiccatiStep ρ v y (ar1RiccatiFixedPt ρ v y) = ar1RiccatiFixedPt ρ v y := by
  have hl : 1 - 2 * v * ar1RiccatiFixedPt ρ v y ≠ 0 := by
    linarith [two_mul_ar1RiccatiFixedPt_lt_one hv hy]
  have hsub := ar1RiccatiStep_sub_self (l := ar1RiccatiFixedPt ρ v y) hv hy hl
  simp only [sub_self, mul_zero, zero_mul, zero_div] at hsub; linarith

private lemma ar1RiccatiStep_mono {ρ v y l₁ l₂ : ℝ}
    (hl₁ : 2 * v * l₁ < 1) (hl₂ : 2 * v * l₂ < 1) (hle : l₁ ≤ l₂) :
    ar1RiccatiStep ρ v y l₁ ≤ ar1RiccatiStep ρ v y l₂ := by
  have hb₁ : 0 < 1 - 2 * v * l₁ := by linarith
  have hb₂ : 0 < 1 - 2 * v * l₂ := by linarith
  have hdiff : ar1RiccatiStep ρ v y l₂ - ar1RiccatiStep ρ v y l₁ =
      ρ ^ 2 * (l₂ - l₁) / ((1 - 2 * v * l₁) * (1 - 2 * v * l₂)) := by
    rw [ar1RiccatiStep_def, ar1RiccatiStep_def, add_sub_add_right_eq_sub,
      div_sub_div _ _ hb₂.ne' hb₁.ne']
    congr 1 <;> ring
  linarith [div_nonneg (mul_nonneg (sq_nonneg ρ) (sub_nonneg.mpr hle)) (mul_pos hb₁ hb₂).le]

private lemma lt_ar1RiccatiUpperRoot {ρ v y : ℝ} (hρ : |ρ| < 1) (hv : 0 < v)
    (hy : y < brycSmolenskiThreshold ρ v) : y < ar1RiccatiUpperRoot ρ v y := by
  have h2vy := two_mul_lt_of_lt_brycSmolenskiThreshold hv hy
  have hsq_le : (1 - |ρ|) ^ 2 ≤ 1 - ρ ^ 2 := by
    nlinarith [abs_nonneg ρ, show (1 - ρ ^ 2) - (1 - |ρ|) ^ 2 = 2 * |ρ| * (1 - |ρ|) by
      rw [← sq_abs ρ]; ring]
  have hdiff : ar1RiccatiUpperRoot ρ v y - y =
      ((1 - ρ ^ 2 - 2 * v * y) + √(brycSmolenskiDiscr ρ v y)) / (4 * v) := by
    dsimp [ar1RiccatiUpperRoot]; field_simp [hv.ne']; ring
  linarith [show 0 < ar1RiccatiUpperRoot ρ v y - y from hdiff ▸
    div_pos (by linarith [Real.sqrt_pos.mpr (brycSmolenskiDiscr_pos hv hy)]) (by positivity)]

private lemma ar1RiccatiFixedPt_lt_upperRoot {ρ v y : ℝ} (hv : 0 < v)
    (hy : y < brycSmolenskiThreshold ρ v) : ar1RiccatiFixedPt ρ v y < ar1RiccatiUpperRoot ρ v y :=
  (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * v)).mpr
    (by linarith [Real.sqrt_pos.mpr (brycSmolenskiDiscr_pos hv hy)])

private lemma self_le_ar1RiccatiFixedPt_of_nonneg {ρ v y : ℝ} (hρ : |ρ| < 1) (hv : 0 < v)
    (hy0 : 0 ≤ y) (hy : y < brycSmolenskiThreshold ρ v) : y ≤ ar1RiccatiFixedPt ρ v y := by
  have hprod := (ar1Riccati_quad_eq hv hy y).trans (by ring : _ = ρ ^ 2 * y)
  have hlt_up := sub_neg.mpr (lt_ar1RiccatiUpperRoot hρ hv hy)
  by_contra hgt
  linarith [mul_nonneg (sq_nonneg ρ) hy0,
    mul_neg_of_pos_of_neg (mul_pos (by positivity : 0 < 2 * v) (sub_pos.mpr (not_le.mp hgt)))
      hlt_up]

private lemma ar1RiccatiFixedPt_le_self_of_nonpos {ρ v y : ℝ} (hρ : |ρ| < 1) (hv : 0 < v)
    (hy0 : y ≤ 0) (hy : y < brycSmolenskiThreshold ρ v) : ar1RiccatiFixedPt ρ v y ≤ y := by
  have hprod := (ar1Riccati_quad_eq hv hy y).trans (by ring : _ = ρ ^ 2 * y)
  have hlt_up := sub_neg.mpr (lt_ar1RiccatiUpperRoot hρ hv hy)
  by_contra hlt
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ρ) hy0,
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * v)
      (sub_neg.mpr (not_le.mp hlt))) hlt_up]

private lemma ar1RiccatiIter_nonneg_props {ρ v y : ℝ} (hρ : |ρ| < 1) (hv : 0 < v)
    (hy0 : 0 ≤ y) (hy : y < brycSmolenskiThreshold ρ v) (k : ℕ) :
    ar1RiccatiIter ρ v y k ≤ ar1RiccatiFixedPt ρ v y ∧
      ar1RiccatiIter ρ v y k ≤ ar1RiccatiIter ρ v y (k + 1) := by
  induction k with
  | zero =>
    have hle := self_le_ar1RiccatiFixedPt_of_nonneg hρ hv hy0 hy
    have h2vy : 2 * v * y < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by positivity))
        (two_mul_ar1RiccatiFixedPt_lt_one hv hy)
    refine ⟨hle, ?_⟩
    change y ≤ ar1RiccatiStep ρ v y y
    have hsub := ar1RiccatiStep_sub_self hv hy (by linarith : 1 - 2 * v * y ≠ 0)
    have hnum : 0 ≤ 2 * v * (y - ar1RiccatiFixedPt ρ v y) * (y - ar1RiccatiUpperRoot ρ v y) :=
      mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle))
        (sub_neg.mpr (lt_ar1RiccatiUpperRoot hρ hv hy)).le
    have hq : 0 ≤ ar1RiccatiStep ρ v y y - y := hsub ▸ div_nonneg hnum (by linarith)
    linarith
  | succ k ih =>
    have hfp := two_mul_ar1RiccatiFixedPt_lt_one hv hy
    have hk_lt : 2 * v * ar1RiccatiIter ρ v y k < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ih.1 (by positivity)) hfp
    have hnext_le : ar1RiccatiIter ρ v y (k + 1) ≤ ar1RiccatiFixedPt ρ v y :=
      (ar1RiccatiStep_mono hk_lt hfp ih.1).trans_eq (ar1RiccatiStep_fixedPt hv hy)
    have hnext_lt : 2 * v * ar1RiccatiIter ρ v y (k + 1) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnext_le (by positivity)) hfp
    exact ⟨hnext_le, ar1RiccatiStep_mono hk_lt hnext_lt ih.2⟩

private lemma ar1RiccatiIter_nonpos_props {ρ v y : ℝ} (hρ : |ρ| < 1) (hv : 0 < v)
    (hy0 : y ≤ 0) (hy : y < brycSmolenskiThreshold ρ v) (k : ℕ) :
    ar1RiccatiFixedPt ρ v y ≤ ar1RiccatiIter ρ v y k ∧
      ar1RiccatiIter ρ v y k ≤ y ∧
      ar1RiccatiIter ρ v y (k + 1) ≤ ar1RiccatiIter ρ v y k := by
  induction k with
  | zero =>
    have hge := ar1RiccatiFixedPt_le_self_of_nonpos hρ hv hy0 hy
    have h2vy : 2 * v * y < 1 := by nlinarith
    refine ⟨hge, le_rfl, ?_⟩
    change ar1RiccatiStep ρ v y y ≤ y
    have hsub := ar1RiccatiStep_sub_self hv hy (by linarith : 1 - 2 * v * y ≠ 0)
    have hnum : 2 * v * (y - ar1RiccatiFixedPt ρ v y) * (y - ar1RiccatiUpperRoot ρ v y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (sub_nonneg.mpr hge))
        (sub_neg.mpr (lt_ar1RiccatiUpperRoot hρ hv hy)).le
    have hq : ar1RiccatiStep ρ v y y - y ≤ 0 :=
      hsub ▸ div_nonpos_of_nonpos_of_nonneg hnum (by linarith)
    linarith
  | succ k ih =>
    rcases ih with ⟨ih_ge, ih_le_y, ih_step⟩
    have hfp := two_mul_ar1RiccatiFixedPt_lt_one hv hy
    have hk_lt : 2 * v * ar1RiccatiIter ρ v y k < 1 := by nlinarith
    have hnext_ge : ar1RiccatiFixedPt ρ v y ≤ ar1RiccatiIter ρ v y (k + 1) :=
      (ar1RiccatiStep_fixedPt hv hy).symm.trans_le (ar1RiccatiStep_mono hfp hk_lt ih_ge)
    have hnext_le_y : ar1RiccatiIter ρ v y (k + 1) ≤ y := ih_step.trans ih_le_y
    have hnext_lt : 2 * v * ar1RiccatiIter ρ v y (k + 1) < 1 := by nlinarith
    exact ⟨hnext_ge, hnext_le_y, ar1RiccatiStep_mono hnext_lt hk_lt ih_step⟩

/-- Below `brycSmolenskiThreshold ρ v`, every Riccati iterate satisfies `2 * v * λ_k < 1`. -/
theorem two_mul_ar1RiccatiIter_lt_one {ρ v y : ℝ} (hρ : |ρ| < 1) (hv : 0 < v)
    (hy : y < brycSmolenskiThreshold ρ v) (k : ℕ) :
    2 * v * ar1RiccatiIter ρ v y k < 1 := by
  rcases le_total 0 y with hy0 | hy0
  · exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (ar1RiccatiIter_nonneg_props hρ hv hy0 hy k).1 (by positivity))
      (two_mul_ar1RiccatiFixedPt_lt_one hv hy)
  · nlinarith [(ar1RiccatiIter_nonpos_props hρ hv hy0 hy k).2.1]

/-- **Monotone convergence of the Riccati iterates**: for `|ρ| < 1`, `0 < v`, and
`y < brycSmolenskiThreshold ρ v`, `ar1RiccatiIter ρ v y k → ar1RiccatiFixedPt ρ v y`. -/
theorem tendsto_ar1RiccatiIter {ρ v y : ℝ} (hρ : |ρ| < 1) (hv : 0 < v)
    (hy : y < brycSmolenskiThreshold ρ v) :
    Tendsto (ar1RiccatiIter ρ v y) atTop (𝓝 (ar1RiccatiFixedPt ρ v y)) := by
  have hexists : ∃ L : ℝ, Tendsto (ar1RiccatiIter ρ v y) atTop (𝓝 L) ∧
      2 * v * L < 1 ∧ L < ar1RiccatiUpperRoot ρ v y := by
    rcases le_total 0 y with hy0 | hy0
    · have hprops := ar1RiccatiIter_nonneg_props hρ hv hy0 hy
      have hmono := monotone_nat_of_le_succ fun k ↦ (hprops k).2
      have hbdd : BddAbove (range (ar1RiccatiIter ρ v y)) :=
        ⟨ar1RiccatiFixedPt ρ v y, by rintro _ ⟨k, rfl⟩; exact (hprops k).1⟩
      let L := ⨆ k, ar1RiccatiIter ρ v y k
      have hL_le : L ≤ ar1RiccatiFixedPt ρ v y := ciSup_le fun k ↦ (hprops k).1
      exact ⟨L, tendsto_atTop_ciSup hmono hbdd,
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hL_le (by positivity))
          (two_mul_ar1RiccatiFixedPt_lt_one hv hy),
        lt_of_le_of_lt hL_le (ar1RiccatiFixedPt_lt_upperRoot hv hy)⟩
    · have hprops := ar1RiccatiIter_nonpos_props hρ hv hy0 hy
      have hanti := antitone_nat_of_succ_le fun k ↦ (hprops k).2.2
      have hbdd : BddBelow (range (ar1RiccatiIter ρ v y)) :=
        ⟨ar1RiccatiFixedPt ρ v y, by rintro _ ⟨k, rfl⟩; exact (hprops k).1⟩
      let L := ⨅ k, ar1RiccatiIter ρ v y k
      have hL_le_y : L ≤ y := (ciInf_le hbdd 0).trans_eq (ar1RiccatiIter_zero ρ v y)
      exact ⟨L, tendsto_atTop_ciInf hanti hbdd, by nlinarith,
        lt_of_le_of_lt hL_le_y (lt_ar1RiccatiUpperRoot hρ hv hy)⟩
  obtain ⟨L, hL_tend, hL_lt1, hL_lt_up⟩ := hexists
  have hden_ne : 1 - 2 * v * L ≠ 0 := by linarith
  have hcont : ContinuousAt (ar1RiccatiStep ρ v y) L :=
    ((continuousAt_const.mul continuousAt_id).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) hden_ne).add
      continuousAt_const
  have hfp_L : ar1RiccatiStep ρ v y L = L :=
    tendsto_nhds_unique (hcont.tendsto.comp hL_tend) ((tendsto_add_atTop_iff_nat 1).mpr hL_tend)
  have hsub := ar1RiccatiStep_sub_self hv hy hden_ne
  rw [hfp_L, sub_self] at hsub
  have h0 := (div_eq_zero_iff.mp hsub.symm).resolve_right hden_ne
  have h1 := (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hL_lt_up.ne)
  rwa [← sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by positivity : 2 * v ≠ 0))]

/-- Asymptotic cumulant-generating function
`Λ(ρ, v, y) = -(1/2) * log ((1 + ρ² - 2 v y + √Δ(ρ, v, y)) / 2)`. -/
def brycSmolenskiCgf (ρ v y : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log ((1 + ρ ^ 2 - 2 * v * y + √(brycSmolenskiDiscr ρ v y)) / 2)

theorem brycSmolenskiCgf_def (ρ v y : ℝ) :
    brycSmolenskiCgf ρ v y =
      -(1 / 2 : ℝ) * Real.log ((1 + ρ ^ 2 - 2 * v * y + √(brycSmolenskiDiscr ρ v y)) / 2) := rfl

/-- At `y = 0` (`|ρ| < 1`), `brycSmolenskiCgf ρ v 0 = 0`. -/
theorem brycSmolenskiCgf_zero {ρ : ℝ} (hρ : |ρ| < 1) (v : ℝ) :
    brycSmolenskiCgf ρ v 0 = 0 := by
  rw [brycSmolenskiCgf_def, show brycSmolenskiDiscr ρ v 0 = (1 - ρ ^ 2) ^ 2 by
    rw [brycSmolenskiDiscr_def]; ring, Real.sqrt_sq (one_sub_sq_pos hρ).le]
  rw [show (1 + ρ ^ 2 - 2 * v * 0 + (1 - ρ ^ 2)) / 2 = 1 by ring, Real.log_one, mul_zero]

theorem brycSmolenskiCgf_eq_unit (ρ v y : ℝ) :
    brycSmolenskiCgf ρ v y = brycSmolenskiCgf ρ 1 (v * y) := by
  simp only [brycSmolenskiCgf_def, brycSmolenskiDiscr_def]; congr 3; ring_nf

/-- For `0 < v`, `brycSmolenskiCgf ρ v y → -∞` as `y → -∞`. -/
theorem tendsto_brycSmolenskiCgf_atBot (ρ : ℝ) {v : ℝ} (hv : 0 < v) :
    Tendsto (brycSmolenskiCgf ρ v) atBot atBot := by
  have h1 : Tendsto (fun y : ℝ ↦ (-2 * v) * y) atBot atTop :=
    Filter.tendsto_id.const_mul_atBot_of_neg (by linarith)
  have hlin : Tendsto (fun y : ℝ ↦ (1 - 2 * v * y) / 2) atBot atTop :=
    (((tendsto_const_nhds (x := (1 : ℝ))).add_atTop h1).atTop_mul_const
      (by norm_num : (0 : ℝ) < 2⁻¹)).congr fun y ↦ by ring
  have harg := tendsto_atTop_mono (g := fun y ↦
    (1 + ρ ^ 2 - 2 * v * y + √(brycSmolenskiDiscr ρ v y)) / 2)
    (fun y ↦ by linarith [sq_nonneg ρ, Real.sqrt_nonneg (brycSmolenskiDiscr ρ v y)]) hlin
  exact (Real.tendsto_log_atTop.comp harg).const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)

/-- Exact derivative `HasDerivAt (brycSmolenskiCgf ρ v) (v / √Δ(ρ, v, y)) y` below the critical
threshold `brycSmolenskiThreshold ρ v`. -/
theorem hasDerivAt_brycSmolenskiCgf {ρ v y : ℝ} (hv : 0 < v)
    (hy : y < brycSmolenskiThreshold ρ v) :
    HasDerivAt (brycSmolenskiCgf ρ v) (v / √(brycSmolenskiDiscr ρ v y)) y := by
  have hΔ_pos := brycSmolenskiDiscr_pos hv hy
  have hrt_pos := Real.sqrt_pos.mpr hΔ_pos
  have hu_pos : 0 < (1 + ρ ^ 2 - 2 * v * y + √(brycSmolenskiDiscr ρ v y)) / 2 := by
    linarith [one_add_sq_sub_two_mul_pos hv hy]
  have hd_aff : HasDerivAt (fun t : ℝ ↦ 1 + ρ ^ 2 - 2 * v * t) (-2 * v) y :=
    ((hasDerivAt_const y (1 + ρ ^ 2)).sub ((hasDerivAt_id y).const_mul (2 * v))).congr_deriv
      (by ring)
  have hd_discr : HasDerivAt (brycSmolenskiDiscr ρ v)
      (2 * (1 + ρ ^ 2 - 2 * v * y) * (-2 * v)) y :=
    ((hd_aff.pow 2).sub_const (4 * ρ ^ 2)).congr_deriv (by ring)
  have hd_u := (hd_aff.add (HasDerivAt.sqrt hd_discr hΔ_pos.ne')).div_const 2
  dsimp only [Pi.add_apply] at hd_u
  refine ((HasDerivAt.log hd_u hu_pos.ne').const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
  have hu_ne : 1 + ρ ^ 2 - 2 * v * y + √(brycSmolenskiDiscr ρ v y) ≠ 0 := by linarith
  field_simp [hrt_pos.ne', hu_pos.ne', hu_ne]; ring

theorem differentiableAt_brycSmolenskiCgf {ρ v y : ℝ} (hv : 0 < v)
    (hy : y < brycSmolenskiThreshold ρ v) : DifferentiableAt ℝ (brycSmolenskiCgf ρ v) y :=
  (hasDerivAt_brycSmolenskiCgf hv hy).differentiableAt

theorem deriv_brycSmolenskiCgf {ρ v y : ℝ} (hv : 0 < v) (hy : y < brycSmolenskiThreshold ρ v) :
    deriv (brycSmolenskiCgf ρ v) y = v / √(brycSmolenskiDiscr ρ v y) :=
  (hasDerivAt_brycSmolenskiCgf hv hy).deriv

/-- At `y = 0` (`|ρ| < 1`, `0 < v`), `deriv (brycSmolenskiCgf ρ v) 0 = v / (1 - ρ²)`. -/
theorem deriv_brycSmolenskiCgf_zero {ρ v : ℝ} (hρ : |ρ| < 1) (hv : 0 < v) :
    deriv (brycSmolenskiCgf ρ v) 0 = v / (1 - ρ ^ 2) := by
  rw [deriv_brycSmolenskiCgf hv (brycSmolenskiThreshold_pos hρ hv),
    show brycSmolenskiDiscr ρ v 0 = (1 - ρ ^ 2) ^ 2 by rw [brycSmolenskiDiscr_def]; ring,
    Real.sqrt_sq (one_sub_sq_pos hρ).le]

/-- Strict monotonicity of `deriv (brycSmolenskiCgf ρ v)` on `Iio (brycSmolenskiThreshold ρ v)`. -/
theorem strictMonoOn_deriv_brycSmolenskiCgf (ρ : ℝ) {v : ℝ} (hv : 0 < v) :
    StrictMonoOn (deriv (brycSmolenskiCgf ρ v)) (Iio (brycSmolenskiThreshold ρ v)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [deriv_brycSmolenskiCgf hv hy₁, deriv_brycSmolenskiCgf hv hy₂]
  have hpos₂ := one_add_sq_sub_two_mul_pos hv hy₂
  have hlt_sq : (1 + ρ ^ 2 - 2 * v * y₂) ^ 2 < (1 + ρ ^ 2 - 2 * v * y₁) ^ 2 :=
    sq_lt_sq' (by nlinarith) (by nlinarith)
  have hΔ₂_pos := brycSmolenskiDiscr_pos hv hy₂
  exact div_lt_div_of_pos_left hv (Real.sqrt_pos.mpr hΔ₂_pos) (Real.sqrt_lt_sqrt hΔ₂_pos.le
    (by rw [brycSmolenskiDiscr_def, brycSmolenskiDiscr_def]; linarith))

/-- Convexity of `brycSmolenskiCgf ρ v` on `Iio (brycSmolenskiThreshold ρ v)`. -/
theorem convexOn_brycSmolenskiCgf (ρ : ℝ) {v : ℝ} (hv : 0 < v) :
    ConvexOn ℝ (Iio (brycSmolenskiThreshold ρ v)) (brycSmolenskiCgf ρ v) := by
  have hdiff : DifferentiableOn ℝ (brycSmolenskiCgf ρ v) (Iio (brycSmolenskiThreshold ρ v)) :=
    fun y hy ↦ (differentiableAt_brycSmolenskiCgf hv hy).differentiableWithinAt
  have hmono : MonotoneOn (deriv (brycSmolenskiCgf ρ v))
      (interior (Iio (brycSmolenskiThreshold ρ v))) := by
    rw [interior_Iio]; exact (strictMonoOn_deriv_brycSmolenskiCgf ρ hv).monotoneOn
  exact hmono.convexOn_of_deriv (convex_Iio _) hdiff.continuousOn
    (by simpa [interior_Iio] using hdiff)

/-- Explicit saddle point `y_⋆(ρ, v, x)` solving `deriv (brycSmolenskiCgf ρ v) y_⋆ = x`
for `x > 0`. -/
def brycSmolenskiSaddlePt (ρ v x : ℝ) : ℝ :=
  (1 + ρ ^ 2 - √(4 * ρ ^ 2 * x ^ 2 + v ^ 2) / x) / (2 * v)

theorem brycSmolenskiSaddlePt_def (ρ v x : ℝ) :
    brycSmolenskiSaddlePt ρ v x =
      (1 + ρ ^ 2 - √(4 * ρ ^ 2 * x ^ 2 + v ^ 2) / x) / (2 * v) := rfl

/-- For `0 < v` and `0 < x`, `brycSmolenskiSaddlePt ρ v x < brycSmolenskiThreshold ρ v`. -/
theorem brycSmolenskiSaddlePt_lt_threshold (ρ : ℝ) {v x : ℝ} (hv : 0 < v) (hx : 0 < x) :
    brycSmolenskiSaddlePt ρ v x < brycSmolenskiThreshold ρ v := by
  rw [brycSmolenskiSaddlePt_def, brycSmolenskiThreshold_def,
    div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * v)]
  have hsq_lt : (2 * |ρ| * x) ^ 2 < 4 * ρ ^ 2 * x ^ 2 + v ^ 2 := by
    have h1 : (2 * |ρ| * x) ^ 2 = 4 * ρ ^ 2 * x ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
    linarith [sq_pos_of_pos hv]
  have hsqrt_lt : 2 * |ρ| * x < √(4 * ρ ^ 2 * x ^ 2 + v ^ 2) := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ 2 * |ρ| * x)] using
      Real.sqrt_lt_sqrt (sq_nonneg (2 * |ρ| * x)) hsq_lt
  linarith [(lt_div_iff₀ hx).mpr hsqrt_lt,
    show (1 - |ρ|) ^ 2 = 1 + ρ ^ 2 - 2 * |ρ| by rw [← sq_abs ρ]; ring]

/-- Discriminant value `(v / x) ^ 2` at `brycSmolenskiSaddlePt ρ v x` (`0 < v`, `0 < x`). -/
theorem brycSmolenskiDiscr_saddlePt (ρ : ℝ) {v x : ℝ} (hv : 0 < v) (hx : 0 < x) :
    brycSmolenskiDiscr ρ v (brycSmolenskiSaddlePt ρ v x) = (v / x) ^ 2 := by
  have h1 : 1 + ρ ^ 2 - 2 * v * brycSmolenskiSaddlePt ρ v x =
      √(4 * ρ ^ 2 * x ^ 2 + v ^ 2) / x := by
    rw [brycSmolenskiSaddlePt_def]; field_simp [hv.ne']; ring
  rw [brycSmolenskiDiscr_def, h1, div_pow, Real.sq_sqrt (by positivity)]; field_simp [hx.ne']; ring

/-- `HasDerivAt` of `brycSmolenskiCgf ρ v` at `brycSmolenskiSaddlePt ρ v x` with slope `x`. -/
theorem hasDerivAt_brycSmolenskiCgf_saddlePt (ρ : ℝ) {v x : ℝ} (hv : 0 < v) (hx : 0 < x) :
    HasDerivAt (brycSmolenskiCgf ρ v) x (brycSmolenskiSaddlePt ρ v x) :=
  (hasDerivAt_brycSmolenskiCgf hv (brycSmolenskiSaddlePt_lt_threshold ρ hv hx)).congr_deriv <| by
    rw [brycSmolenskiDiscr_saddlePt ρ hv hx, Real.sqrt_sq (div_pos hv hx).le]
    field_simp [hv.ne', hx.ne']

/-- `deriv (brycSmolenskiCgf ρ v)` evaluated at `brycSmolenskiSaddlePt ρ v x` equals `x`. -/
theorem deriv_brycSmolenskiCgf_saddlePt (ρ : ℝ) {v x : ℝ} (hv : 0 < v) (hx : 0 < x) :
    deriv (brycSmolenskiCgf ρ v) (brycSmolenskiSaddlePt ρ v x) = x :=
  (hasDerivAt_brycSmolenskiCgf_saddlePt ρ hv hx).deriv

/-- **Cesàro convergence of the scaled CGF**: for `|ρ| < 1`, `0 < v`, and
`y < brycSmolenskiThreshold ρ v`, `(T : ℝ)⁻¹ * cgf (ar1FinQuadAvg ρ T) P_T (y * T)` converges to
`brycSmolenskiCgf ρ v y` as `T → ∞`. -/
theorem tendsto_scaledCgf_ar1FinQuadAvg {ρ : ℝ} (hρ : |ρ| < 1) {v : ℝ≥0} (hv : 0 < v)
    {y : ℝ} (hy : y < brycSmolenskiThreshold ρ (v : ℝ)) :
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ *
      cgf (ar1FinQuadAvg ρ T) (Measure.pi fun _ : Fin T ↦ gaussianReal 0 v) (y * (T : ℝ)))
      atTop (𝓝 (brycSmolenskiCgf ρ (v : ℝ) y)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  let u : ℕ → ℝ := fun k ↦
    -(1 / 2 : ℝ) * Real.log (1 - 2 * (v : ℝ) * ar1RiccatiIter ρ (v : ℝ) y k)
  have hfp_pos : 0 < 1 - 2 * (v : ℝ) * ar1RiccatiFixedPt ρ (v : ℝ) y := by
    linarith [two_mul_ar1RiccatiFixedPt_lt_one hv_pos hy]
  have hu_lim : Tendsto u atTop (𝓝 (brycSmolenskiCgf ρ (v : ℝ) y)) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_ar1RiccatiIter hρ hv_pos hy).const_mul (2 * (v : ℝ)))
    have h2 := ((Real.continuousAt_log hfp_pos.ne').tendsto.comp h1).const_mul (-(1 / 2 : ℝ))
    rwa [one_sub_two_mul_ar1RiccatiFixedPt ρ hv_pos.ne' y, ← brycSmolenskiCgf_def] at h2
  refine hu_lim.cesaro.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T _
  rw [cgf_ar1FinQuadAvg ρ v T (fun k _ ↦ two_mul_ar1RiccatiIter_lt_one hρ hv_pos hy k)]

end RiccatiCGF

end ProbabilityTheory
