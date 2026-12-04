module

public import PaperLib.Analysis.FrequencyEnvelope.Commutator

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic Power Series Composition on `H^{s}(E)`

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure and
`s > dim E / 2`. Using the Banach algebra structure `BesselPotentialSpace.mulCLM`, this module
constructs:

1. **Exponential composition `expSubOne hs u`** (`e^u - 1`) on `H^{s}(E)` via the absolutely
   convergent power series `∑_{n ≥ 0} ((n + 1)!)⁻¹ u^{n + 1}` in `H^{s}(E)`, establishing
   pointwise compatibility `toZeroAtInftyCLM (expSubOne u) x = exp(toZeroAtInftyCLM u x) - 1`,
   exact norm bounds (`‖e^u - 1‖_{H^s} ≤ ‖u‖_{H^s} e^{C ‖u‖_{H^s}}`), local `H^s` and `L²`
   Lipschitz continuity, tame higher-regularity bounds (`σ ≥ s`), real-valuedness preservation,
   Hardy positive-spectrum preservation (`P_+(e^{P_+ u} - 1) = e^{P_+ u} - 1`), and the spatial
   chain rule `∂_x (e^u - 1) = (1 + (e^u - 1)) ∂_x u` for `s > 3/2`.
2. **Small-ball analytic logarithm `logOneAdd hs u`** (`log(1 + u)`) on `H^{s}(E)` whenever
   `‖mulCLM hs‖ * ‖u‖ < 1`, satisfying `expSubOne hs (logOneAdd hs u) = u` and preserving
   `hardyPosCLM` (`P_+`).

Smooth real-differentiable composition (`compSmooth`), the reciprocal shift (`invOneAddSubOne`),
and the global real Cole–Hopf inverse (`twoLogNormOneAdd`) are developed in
`PaperLib.Analysis.FrequencyEnvelope.SmoothComposition`.

## Main declarations

* `BesselPotentialSpace.powMul`: iterated Sobolev product `u^{n + 1}` in `H^{s}(E)`.
* `BesselPotentialSpace.expSubOne`: exponential composition `e^u - 1` on `H^{s}(E)`.
* `BesselPotentialSpace.logOneAdd`: analytic power-series logarithm `log(1 + u)` on a small ball.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Topology ContinuousLinearMap
open scoped ENNReal SchwartzMap BesselPotentialSpace ComplexInnerProductSpace ZeroAtInfty
  LineDeriv RealInnerProductSpace Nat

namespace BesselPotentialSpace

/-! ### 1. Powers and Exponential Composition on `H^{s}(E)` (`dim E < 2 s`) -/

section AnalyticPowerSeries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Continuous evaluation map `u ↦ toZeroAtInftyCLM hs u x` from `H^{s}(E)` to `ℂ`. -/
private def evalZeroAtInftyCLM {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (x : E) :
    H^{s}(E) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ toZeroAtInftyCLM hs u x
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp }
    ‖toZeroAtInftyCLM (E := E) (F := ℂ) hs‖ fun u ↦
      (BoundedContinuousFunction.norm_coe_le_norm (toZeroAtInftyCLM hs u).toBCF x).trans
        ((toZeroAtInftyCLM hs).le_opNorm u)

/-- Iterated algebra power `u^{n + 1}` in `H^{s}(E)` (`dim E < 2 s`), defined recursively using
`mulCLM`. -/
def powMul {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : H^{s}(E)) : ℕ → H^{s}(E)
  | 0 => u
  | n + 1 => mulCLM hs (powMul hs u n) u

@[simp]
theorem powMul_zero {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : H^{s}(E)) :
    powMul hs u 0 = u := by
  rw [powMul]

@[simp]
theorem powMul_succ {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : H^{s}(E)) (n : ℕ) :
    powMul hs u (n + 1) = mulCLM hs (powMul hs u n) u := by
  rw [powMul]

@[simp]
theorem powMul_zero_elem {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (n : ℕ) :
    powMul hs (0 : H^{s}(E)) n = 0 := by
  induction n with
  | zero => exact powMul_zero hs 0
  | succ n ih => simp [ih]

@[simp]
theorem toZeroAtInftyCLM_powMul {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : H^{s}(E)) (n : ℕ) (x : E) :
    toZeroAtInftyCLM hs (powMul hs u n) x = (toZeroAtInftyCLM hs u x) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [powMul_succ, toZeroAtInftyCLM_mulCLM, ih, ← pow_succ]

/-- Norm bound `‖u^{n + 1}‖_{H^s} ≤ ‖mulCLM hs‖^n * ‖u‖_{H^s}^{n + 1}`. -/
theorem norm_powMul_le {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : H^{s}(E)) (n : ℕ) :
    ‖powMul hs u n‖ ≤ ‖mulCLM (E := E) hs‖ ^ n * ‖u‖ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ‖powMul hs u (n + 1)‖
        = ‖mulCLM hs (powMul hs u n) u‖ := by rw [powMul_succ]
      _ ≤ ‖mulCLM (E := E) hs‖ * ‖powMul hs u n‖ * ‖u‖ :=
          (mulCLM hs).le_opNorm₂ (powMul hs u n) u
      _ ≤ ‖mulCLM (E := E) hs‖ * (‖mulCLM (E := E) hs‖ ^ n * ‖u‖ ^ (n + 1)) * ‖u‖ := by gcongr
      _ = ‖mulCLM (E := E) hs‖ ^ (n + 1) * ‖u‖ ^ (n + 2) := by ring

/-- Inclusion compatibility of `powMul`. -/
theorem inclusion_powMul {r s : ℝ} (hr : (Module.finrank ℝ E : ℝ) < 2 * r) (hrs : r ≤ s)
    (u : H^{s}(E)) (n : ℕ) :
    inclusion hrs (powMul (by linarith) u n) = powMul hr (inclusion hrs u) n := by
  apply toZeroAtInftyCLM_injective hr
  ext x
  simp [toZeroAtInftyCLM_inclusion]

/-- `IsRealValued` is closed under `powMul`. -/
theorem IsRealValued.powMul {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    {u : H^{s}(E)} (hu : u.IsRealValued) (n : ℕ) :
    (powMul hs u n).IsRealValued := by
  induction n with
  | zero => rw [powMul_zero]; exact hu
  | succ n ih => rw [powMul_succ]; exact ih.mulCLM hs hu

/-- **Exponential composition `e^u - 1`** on `H^{s}(E)` (`dim E < 2 s`), defined by the
absolutely convergent Banach-algebra power series `∑' n, ((n + 1)! : ℂ)⁻¹ • powMul hs u n`. -/
def expSubOne {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : H^{s}(E)) : H^{s}(E) :=
  ∑' n : ℕ, (((n + 1)! : ℂ)⁻¹) • powMul hs u n

/-- Absolute summability of the norm series for `expSubOne` in `H^{s}(E)`. -/
private theorem summable_norm_expSubOne_series {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : H^{s}(E)) :
    Summable fun n : ℕ ↦ ‖(((n + 1)! : ℂ)⁻¹) • powMul hs u n‖ := by
  set C := ‖mulCLM (E := E) hs‖
  have hmaj : Summable fun n : ℕ ↦ ‖u‖ * ((C * ‖u‖) ^ n / (n ! : ℝ)) :=
    (Real.summable_pow_div_factorial (C * ‖u‖)).mul_left ‖u‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc (((n + 1)! : ℝ))⁻¹ * ‖powMul hs u n‖
      ≤ (((n + 1)! : ℝ))⁻¹ * (C ^ n * ‖u‖ ^ (n + 1)) := by
        gcongr; exact norm_powMul_le hs u n
    _ ≤ ((n ! : ℝ))⁻¹ * (C ^ n * ‖u‖ ^ (n + 1)) :=
        mul_le_mul_of_nonneg_right
          (inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n)))
          (by positivity)
    _ = ‖u‖ * ((C * ‖u‖) ^ n / (n ! : ℝ)) := by rw [mul_pow, pow_succ]; ring

/-- Absolute summability of the exponential power series in `H^{s}(E)`. -/
theorem summable_expSubOne_series {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : H^{s}(E)) :
    Summable fun n : ℕ ↦ (((n + 1)! : ℂ)⁻¹) • powMul hs u n :=
  (summable_norm_expSubOne_series hs u).of_norm

@[simp]
theorem expSubOne_zero {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    expSubOne hs (0 : H^{s}(E)) = 0 := by
  simp [expSubOne]

/-- Pointwise evaluation of `expSubOne`: `(e^u - 1)(x) = exp(u(x)) - 1` for every `x : E`. -/
@[simp]
theorem toZeroAtInftyCLM_expSubOne {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u : H^{s}(E)) (x : E) :
    toZeroAtInftyCLM hs (expSubOne hs u) x = Complex.exp (toZeroAtInftyCLM hs u x) - 1 := by
  have hsum : HasSum (fun n : ℕ ↦ (toZeroAtInftyCLM hs u x) ^ (n + 1) / ((n + 1)! : ℂ))
      (toZeroAtInftyCLM hs (expSubOne hs u) x) := by
    have h0 := (summable_expSubOne_series hs u).hasSum.map (evalZeroAtInftyCLM hs x)
      (evalZeroAtInftyCLM hs x).continuous
    refine h0.congr_fun fun n ↦ ?_
    symm
    change toZeroAtInftyCLM hs ((((n + 1)! : ℂ)⁻¹) • powMul hs u n) x = _
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      toZeroAtInftyCLM_powMul, div_eq_inv_mul]
  have hexp := (hasSum_nat_add_iff' 1).2
    (NormedSpace.expSeries_div_hasSum_exp (toZeroAtInftyCLM hs u x))
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, ← Complex.exp_eq_exp_ℂ] at hexp
  exact hsum.unique hexp

/-- Inclusion compatibility of `expSubOne`. -/
theorem inclusion_expSubOne {r s : ℝ} (hr : (Module.finrank ℝ E : ℝ) < 2 * r) (hrs : r ≤ s)
    (u : H^{s}(E)) :
    inclusion hrs (expSubOne (by linarith) u) = expSubOne hr (inclusion hrs u) := by
  apply toZeroAtInftyCLM_injective hr
  ext x
  simp [toZeroAtInftyCLM_inclusion]

/-- Exponential norm bound (`eq:exp1`): `‖e^u - 1‖_{H^s} ≤ ‖u‖_{H^s} * exp(‖mulCLM hs‖ * ‖u‖)`. -/
theorem norm_expSubOne_le {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : H^{s}(E)) :
    ‖expSubOne hs u‖ ≤ ‖u‖ * Real.exp (‖mulCLM (E := E) hs‖ * ‖u‖) := by
  set C := ‖mulCLM (E := E) hs‖
  have hsum_exp : HasSum (fun n : ℕ ↦ ‖u‖ * ((C * ‖u‖) ^ n / (n ! : ℝ)))
      (‖u‖ * Real.exp (C * ‖u‖)) :=
    (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (C * ‖u‖)).mul_left ‖u‖
  refine (norm_tsum_le_tsum_norm (summable_norm_expSubOne_series hs u)).trans ?_
  rw [← hsum_exp.tsum_eq]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_norm_expSubOne_series hs u) hsum_exp.summable
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc (((n + 1)! : ℝ))⁻¹ * ‖powMul hs u n‖
      ≤ (((n + 1)! : ℝ))⁻¹ * (C ^ n * ‖u‖ ^ (n + 1)) := by gcongr; exact norm_powMul_le hs u n
    _ ≤ ((n ! : ℝ))⁻¹ * (C ^ n * ‖u‖ ^ (n + 1)) :=
        mul_le_mul_of_nonneg_right
          (inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n)))
          (by positivity)
    _ = ‖u‖ * ((C * ‖u‖) ^ n / (n ! : ℝ)) := by rw [mul_pow, pow_succ]; ring

/-- Multiplicative identity `e^{u + v} - 1 = (e^u - 1) + (e^v - 1) + (e^u - 1)(e^v - 1)`. -/
theorem expSubOne_add {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u v : H^{s}(E)) :
    expSubOne hs (u + v) =
      expSubOne hs u + expSubOne hs v + mulCLM hs (expSubOne hs u) (expSubOne hs v) := by
  apply toZeroAtInftyCLM_injective hs
  ext x
  simp [Complex.exp_add]; ring

/-- Difference identity `e^u - e^v = (e^{u - v} - 1) + (e^{u - v} - 1)(e^v - 1)`. -/
theorem expSubOne_sub {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u v : H^{s}(E)) :
    expSubOne hs u - expSubOne hs v =
      expSubOne hs (u - v) + mulCLM hs (expSubOne hs (u - v)) (expSubOne hs v) := by
  have h := expSubOne_add hs (u - v) v
  rw [sub_add_cancel] at h
  rw [h]; abel

/-- Local Lipschitz bound for `expSubOne` in `H^{s}(E)` (`eq:exp3`). -/
theorem norm_expSubOne_sub_le {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u v : H^{s}(E)) :
    ‖expSubOne hs u - expSubOne hs v‖ ≤
      (1 + ‖mulCLM (E := E) hs‖ * ‖v‖ * Real.exp (‖mulCLM (E := E) hs‖ * ‖v‖)) *
        Real.exp (‖mulCLM (E := E) hs‖ * ‖u - v‖) * ‖u - v‖ := by
  set C := ‖mulCLM (E := E) hs‖
  rw [expSubOne_sub hs u v]
  have h1 := norm_expSubOne_le hs (u - v)
  have h2 := norm_expSubOne_le hs v
  calc ‖expSubOne hs (u - v) + mulCLM hs (expSubOne hs (u - v)) (expSubOne hs v)‖
      ≤ ‖expSubOne hs (u - v)‖ + ‖mulCLM hs (expSubOne hs (u - v)) (expSubOne hs v)‖ :=
        norm_add_le _ _
    _ ≤ ‖expSubOne hs (u - v)‖ + C * ‖expSubOne hs (u - v)‖ * ‖expSubOne hs v‖ := by
        gcongr; exact (mulCLM hs).le_opNorm₂ _ _
    _ = (1 + C * ‖expSubOne hs v‖) * ‖expSubOne hs (u - v)‖ := by ring
    _ ≤ (1 + C * (‖v‖ * Real.exp (C * ‖v‖))) * (‖u - v‖ * Real.exp (C * ‖u - v‖)) := by gcongr
    _ = _ := by ring

/-- Uniform-in-ball `H^{s}(E)` Lipschitz constant for `expSubOne`. -/
theorem exists_norm_expSubOne_sub_le {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : H^{s}(E),
      ‖expSubOne hs u - expSubOne hs v‖ ≤
        C * Real.exp (C * (‖u‖ + ‖v‖)) * ‖u - v‖ := by
  set C₀ := max 1 ‖mulCLM (E := E) hs‖
  refine ⟨3 * C₀, by positivity, fun u v ↦ ?_⟩
  have hC₀ : ‖mulCLM (E := E) hs‖ ≤ C₀ := le_max_right 1 _
  have h1C₀ : 1 ≤ C₀ := le_max_left 1 _
  have hsub : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  have hx : C₀ * ‖v‖ ≤ Real.exp (C₀ * ‖v‖) := by
    linarith [Real.add_one_le_exp (C₀ * ‖v‖)]
  have hfac1 : 1 + ‖mulCLM (E := E) hs‖ * ‖v‖ * Real.exp (‖mulCLM (E := E) hs‖ * ‖v‖) ≤
      2 * Real.exp (2 * C₀ * ‖v‖) := by
    have h1 : ‖mulCLM (E := E) hs‖ * ‖v‖ * Real.exp (‖mulCLM (E := E) hs‖ * ‖v‖) ≤
        Real.exp (C₀ * ‖v‖) * Real.exp (C₀ * ‖v‖) := by
      gcongr
      calc ‖mulCLM (E := E) hs‖ * ‖v‖ ≤ C₀ * ‖v‖ := by gcongr
        _ ≤ Real.exp (C₀ * ‖v‖) := hx
    rw [← Real.exp_add, show C₀ * ‖v‖ + C₀ * ‖v‖ = 2 * C₀ * ‖v‖ by ring] at h1
    have hone : (1 : ℝ) ≤ Real.exp (2 * C₀ * ‖v‖) := Real.one_le_exp (by positivity)
    linarith
  have hmul_sub : ‖mulCLM (E := E) hs‖ * ‖u - v‖ ≤ C₀ * (‖u‖ + ‖v‖) := by gcongr
  have h3C : (2 : ℝ) ≤ 3 * C₀ := by linarith
  have hexp : Real.exp (C₀ * ‖u‖ + 3 * C₀ * ‖v‖) ≤ Real.exp ((3 * C₀) * (‖u‖ + ‖v‖)) := by
    gcongr
    have : 0 ≤ C₀ * ‖u‖ := by positivity
    linarith
  calc ‖expSubOne hs u - expSubOne hs v‖
      ≤ (1 + ‖mulCLM (E := E) hs‖ * ‖v‖ * Real.exp (‖mulCLM (E := E) hs‖ * ‖v‖)) *
          Real.exp (‖mulCLM (E := E) hs‖ * ‖u - v‖) * ‖u - v‖ := norm_expSubOne_sub_le hs u v
    _ ≤ (2 * Real.exp (2 * C₀ * ‖v‖)) * Real.exp (C₀ * (‖u‖ + ‖v‖)) * ‖u - v‖ := by gcongr
    _ = 2 * Real.exp (C₀ * ‖u‖ + 3 * C₀ * ‖v‖) * ‖u - v‖ := by
        rw [mul_assoc 2, ← Real.exp_add, show 2 * C₀ * ‖v‖ + C₀ * (‖u‖ + ‖v‖) =
          C₀ * ‖u‖ + 3 * C₀ * ‖v‖ by ring]
    _ ≤ (3 * C₀) * Real.exp ((3 * C₀) * (‖u‖ + ‖v‖)) * ‖u - v‖ := by gcongr

/-- Continuity of `expSubOne` on `H^{s}(E)`. -/
theorem continuous_expSubOne {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) :
    Continuous (expSubOne (E := E) hs) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  obtain ⟨C, hC, hlip⟩ := exists_norm_expSubOne_sub_le (E := E) hs
  set M := C * Real.exp (C * (2 * ‖u‖ + 1))
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun v hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  have hv1 : ‖v - u‖ < 1 := lt_of_lt_of_le hv (min_le_left _ _)
  have hve : ‖v - u‖ < ε / M := lt_of_lt_of_le hv (min_le_right _ _)
  have hnv : ‖v‖ ≤ ‖u‖ + 1 := by
    calc ‖v‖ = ‖(v - u) + u‖ := by abel_nf
      _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ 1 + ‖u‖ := by linarith
      _ = ‖u‖ + 1 := by ring
  have hsum_le : ‖v‖ + ‖u‖ ≤ 2 * ‖u‖ + 1 := by linarith
  calc ‖expSubOne hs v - expSubOne hs u‖
      ≤ C * Real.exp (C * (‖v‖ + ‖u‖)) * ‖v - u‖ := hlip v u
    _ ≤ M * ‖v - u‖ := by
        dsimp only [M]; gcongr
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hve hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- `L²` Lipschitz bound for `expSubOne` on `H^{s}(E)` (`s > dim E / 2`). -/
theorem norm_inclusion_expSubOne_sub_le {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (u v : H^{s}(E)) :
    ‖inclusion (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)] : (0 : ℝ) ≤ s)
        (expSubOne hs u - expSubOne hs v)‖ ≤
      Real.exp (max ‖toZeroAtInftyCLM hs u‖ ‖toZeroAtInftyCLM hs v‖) *
        ‖inclusion (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)] : (0 : ℝ) ≤ s)
          (u - v)‖ := by
  have hs0 : (0 : ℝ) ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  set R := max ‖toZeroAtInftyCLM hs u‖ ‖toZeroAtInftyCLM hs v‖
  rw [← norm_toLp_eq, ← norm_toLp_eq, Lp.norm_def, Lp.norm_def]
  have hpt : ∀ᵐ x : E ∂volume,
      ‖(inclusion hs0 (expSubOne hs u - expSubOne hs v)).toLp x‖ ≤
        Real.exp R * ‖(inclusion hs0 (u - v)).toLp x‖ := by
    filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs hs0 (expSubOne hs u - expSubOne hs v),
      inclusion_toLp_ae_eq_toZeroAtInftyCLM hs hs0 (u - v)] with x hx₁ hx₂
    rw [hx₁, hx₂, map_sub, map_sub, FunLike.coe_sub, FunLike.coe_sub, Pi.sub_apply, Pi.sub_apply,
      toZeroAtInftyCLM_expSubOne, toZeroAtInftyCLM_expSubOne, sub_sub_sub_cancel_right]
    set z₁ := toZeroAtInftyCLM hs u x
    set z₂ := toZeroAtInftyCLM hs v x
    have hz₁ : ‖z₁‖ ≤ R :=
      (BoundedContinuousFunction.norm_coe_le_norm (toZeroAtInftyCLM hs u).toBCF x).trans
        (le_max_left _ _)
    have hz₂ : ‖z₂‖ ≤ R :=
      (BoundedContinuousFunction.norm_coe_le_norm (toZeroAtInftyCLM hs v).toBCF x).trans
        (le_max_right _ _)
    have hftc : Complex.exp z₁ - Complex.exp z₂ =
        ∫ t in (0 : ℝ)..1, Complex.exp (z₂ + (t : ℂ) * (z₁ - z₂)) * (z₁ - z₂) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun τ : ℝ ↦ Complex.exp (z₂ + (τ : ℂ) * (z₁ - z₂)))
            (Complex.exp (z₂ + (t : ℂ) * (z₁ - z₂)) * (z₁ - z₂)) t := fun t _ ↦ by
        have hlin : HasDerivAt (fun τ : ℝ ↦ z₂ + (τ : ℂ) * (z₁ - z₂)) (z₁ - z₂) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z₁ - z₂)).const_add z₂
        simpa [mul_comm] using hlin.cexp
      have hc : Continuous fun τ : ℝ ↦ Complex.exp (z₂ + (τ : ℂ) * (z₁ - z₂)) * (z₁ - z₂) := by
        fun_prop
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hc.intervalIntegrable (μ := volume) 0 1)
      simpa using h.symm
    rw [hftc]
    have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖Complex.exp (z₂ + (t : ℂ) * (z₁ - z₂)) * (z₁ - z₂)‖ ≤ Real.exp R * ‖z₁ - z₂‖ := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul, Complex.norm_exp]
      gcongr
      have hconv : z₂ + (t : ℂ) * (z₁ - z₂) = ((1 - t : ℝ) : ℂ) * z₂ + (t : ℂ) * z₁ := by
        push_cast; ring
      rw [hconv]
      calc (((1 - t : ℝ) : ℂ) * z₂ + (t : ℂ) * z₁).re
          ≤ ‖((1 - t : ℝ) : ℂ) * z₂ + (t : ℂ) * z₁‖ := Complex.re_le_norm _
        _ ≤ ‖((1 - t : ℝ) : ℂ) * z₂‖ + ‖(t : ℂ) * z₁‖ := norm_add_le _ _
        _ = (1 - t) * ‖z₂‖ + t * ‖z₁‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1.le]
        _ ≤ (1 - t) * R + t * R := by
            have ht0 : 0 ≤ t := ht.1.le; have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
            nlinarith
        _ = R := by ring
    simpa [sub_zero, Real.norm_eq_abs, abs_of_nonneg zero_le_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have heLp : eLpNorm (inclusion hs0 (expSubOne hs u - expSubOne hs v)).toLp 2 volume ≤
      ENNReal.ofReal (Real.exp R) * eLpNorm (inclusion hs0 (u - v)).toLp 2 volume := by
    calc eLpNorm (inclusion hs0 (expSubOne hs u - expSubOne hs v)).toLp 2 volume
        ≤ eLpNorm (Real.exp R • fun x ↦ ‖(inclusion hs0 (u - v)).toLp x‖) 2 volume := by
          refine eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable _) (hpt.mono fun x hx ↦ ?_)
          rw [Pi.smul_apply, smul_eq_mul, ← ofReal_norm, ← ofReal_norm,
            Real.norm_of_nonneg (by positivity)]
          exact ENNReal.ofReal_le_ofReal hx
      _ = ENNReal.ofReal (Real.exp R) *
            eLpNorm (fun x ↦ ‖(inclusion hs0 (u - v)).toLp x‖) 2 volume := by
          have := eLpNorm_const_smul (Real.exp R)
            (fun x : E ↦ ‖(inclusion hs0 (u - v)).toLp x‖) (p := 2) (μ := (volume : Measure E))
          simpa [Real.eNorm_eq_ofReal (Real.exp_pos R).le] using this
      _ = ENNReal.ofReal (Real.exp R) * eLpNorm (inclusion hs0 (u - v)).toLp 2 volume := by
          exact congrArg (ENNReal.ofReal (Real.exp R) * ·)
            (eLpNorm_norm ((inclusion hs0 (u - v)).toLp : E → ℂ)
              (Lp.aestronglyMeasurable ((inclusion hs0 (u - v)).toLp)))
  have htoR := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) heLp
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos R).le] at htoR

/-- Tame higher-regularity bound for `expSubOne` (`σ ≥ s > dim E / 2`, `lem:exp`):
`‖e^u - 1‖_{H^σ} ≤ exp(C * ‖u‖_{H^s}) * ‖u‖_{H^σ}`. -/
theorem exists_norm_expSubOne_tame_le {s σ : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    (hsσ : s ≤ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{σ}(E),
      ‖expSubOne (by linarith) u‖ ≤
        Real.exp (C * ‖inclusion hsσ u‖) * ‖u‖ := by
  have hσ : (Module.finrank ℝ E : ℝ) < 2 * σ := by linarith
  have hσ0 : (0 : ℝ) ≤ σ := by
    have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨C_t, hCt, htame⟩ := exists_norm_mul_tame_le (E := E) hσ0
  set C_inf := ‖toLinftyCLM (E := E) (F := ℂ) hs‖
  set C_alg := ‖mulCLM (E := E) hs‖
  set C := max (2 * C_t * C_inf) C_alg
  have hC0 : 0 ≤ C := le_max_of_le_right (norm_nonneg _)
  have hpow_tame : ∀ (u : H^{σ}(E)) (n : ℕ),
      ‖powMul hσ u n‖ ≤ (n + 1 : ℝ) * C ^ n * ‖inclusion hsσ u‖ ^ n * ‖u‖ := by
    intro u n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1_inf : ((toLinftyCLM hs (inclusion hsσ (powMul hσ u n)) : Lp ℂ ∞ volume) :
          𝓢'(E, ℂ)) = (powMul hσ u n).toDistr := by
        rw [toLinftyCLM_inclusion hs hsσ (powMul hσ u n), ← toDistr_toLp_inclusion hσ0]
        ext ψ
        rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_toLinftyCLM hσ (powMul hσ u n),
          inclusion_toLp_ae_eq_toZeroAtInftyCLM hσ hσ0 (powMul hσ u n)] with x h₁ h₂
        exact congrArg (ψ x • ·) (h₁.trans h₂.symm)
      have h2_inf : ((toLinftyCLM hs (inclusion hsσ u) : Lp ℂ ∞ volume) : 𝓢'(E, ℂ)) =
          u.toDistr := by
        rw [toLinftyCLM_inclusion hs hsσ u, ← toDistr_toLp_inclusion hσ0]
        ext ψ
        rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_toLinftyCLM hσ u,
          inclusion_toLp_ae_eq_toZeroAtInftyCLM hσ hσ0 u] with x h₁ h₂
        exact congrArg (ψ x • ·) (h₁.trans h₂.symm)
      obtain ⟨w, hw_d, hw_n⟩ := htame h1_inf h2_inf
      have hw_eq : w = powMul hσ u (n + 1) := by
        apply BesselPotentialSpace.ext
        rw [hw_d, powMul_succ, ← toDistr_toLp_inclusion hσ0 (mulCLM hσ (powMul hσ u n) u)]
        ext ψ
        rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
        refine integral_congr_ae ?_
        filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := ∞) (r := ∞)
            (toLinftyCLM hs (inclusion hsσ (powMul hσ u n))) (toLinftyCLM hs (inclusion hsσ u)),
          coeFn_toLinftyCLM hs (inclusion hsσ (powMul hσ u n)),
          coeFn_toLinftyCLM hs (inclusion hsσ u),
          inclusion_toLp_ae_eq_toZeroAtInftyCLM hσ hσ0 (mulCLM hσ (powMul hσ u n) u)] with
          x h_h h_1 h_2 h_3
        simp only [mul_apply'] at h_h
        refine congrArg (ψ x • ·) ?_
        rw [holderL_apply_apply, h_h, h_1, h_2, h_3, toZeroAtInftyCLM_mulCLM,
          toZeroAtInftyCLM_inclusion, toZeroAtInftyCLM_inclusion]
      rw [← hw_eq]
      have h_inf1 : ‖toLinftyCLM hs (inclusion hsσ (powMul hσ u n))‖ ≤
          C_inf * (C_alg ^ n * ‖inclusion hsσ u‖ ^ (n + 1)) := by
        calc ‖toLinftyCLM hs (inclusion hsσ (powMul hσ u n))‖
            ≤ C_inf * ‖inclusion hsσ (powMul hσ u n)‖ :=
              (toLinftyCLM (E := E) (F := ℂ) hs).le_opNorm _
          _ = C_inf * ‖powMul hs (inclusion hsσ u) n‖ := by rw [inclusion_powMul hs hsσ]
          _ ≤ C_inf * (C_alg ^ n * ‖inclusion hsσ u‖ ^ (n + 1)) := by
              gcongr; exact norm_powMul_le hs (inclusion hsσ u) n
      have h_inf2 : ‖toLinftyCLM hs (inclusion hsσ u)‖ ≤ C_inf * ‖inclusion hsσ u‖ :=
        (toLinftyCLM (E := E) (F := ℂ) hs).le_opNorm _
      have hCalg_le : C_alg ≤ C := le_max_right _ _
      have hCt_le : 2 * C_t * C_inf ≤ C := le_max_left _ _
      have hCt_le' : C_t * C_inf ≤ C := by
        have : 0 ≤ C_t * C_inf := by positivity
        linarith
      calc ‖w‖
          ≤ C_t * (‖toLinftyCLM hs (inclusion hsσ (powMul hσ u n))‖ * ‖u‖ +
              ‖powMul hσ u n‖ * ‖toLinftyCLM hs (inclusion hsσ u)‖) := hw_n
        _ ≤ C_t * ((C_inf * (C_alg ^ n * ‖inclusion hsσ u‖ ^ (n + 1))) * ‖u‖ +
              ((n + 1 : ℝ) * C ^ n * ‖inclusion hsσ u‖ ^ n * ‖u‖) *
                (C_inf * ‖inclusion hsσ u‖)) := by gcongr
        _ ≤ C_t * ((C_inf * (C ^ n * ‖inclusion hsσ u‖ ^ (n + 1))) * ‖u‖ +
              ((n + 1 : ℝ) * C ^ n * ‖inclusion hsσ u‖ ^ n * ‖u‖) *
                (C_inf * ‖inclusion hsσ u‖)) := by gcongr
        _ = (C_t * C_inf) * (((n : ℝ) + 2) * C ^ n * ‖inclusion hsσ u‖ ^ (n + 1) * ‖u‖) := by ring
        _ ≤ C * (((n : ℝ) + 2) * C ^ n * ‖inclusion hsσ u‖ ^ (n + 1) * ‖u‖) := by gcongr
        _ = ((n + 1 : ℕ) + 1 : ℝ) * C ^ (n + 1) * ‖inclusion hsσ u‖ ^ (n + 1) * ‖u‖ := by
            push_cast; ring
  refine ⟨C, hC0, fun u ↦ ?_⟩
  have hsum_exp : HasSum (fun n : ℕ ↦ ((C * ‖inclusion hsσ u‖) ^ n / (n ! : ℝ)) * ‖u‖)
      (Real.exp (C * ‖inclusion hsσ u‖) * ‖u‖) :=
    (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (C * ‖inclusion hsσ u‖)).mul_right ‖u‖
  refine (norm_tsum_le_tsum_norm (summable_norm_expSubOne_series hσ u)).trans ?_
  rw [← hsum_exp.tsum_eq]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_norm_expSubOne_series hσ u) hsum_exp.summable
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc (((n + 1)! : ℝ))⁻¹ * ‖powMul hσ u n‖
      ≤ (((n + 1)! : ℝ))⁻¹ * ((n + 1 : ℝ) * C ^ n * ‖inclusion hsσ u‖ ^ n * ‖u‖) := by
        gcongr; exact hpow_tame u n
    _ = ((C * ‖inclusion hsσ u‖) ^ n / (n ! : ℝ)) * ‖u‖ := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
        have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : (n ! : ℝ) ≠ 0 := by positivity
        push_cast at h1 ⊢
        field_simp [h1, h2]

/-- `IsRealValued` is preserved by `expSubOne`. -/
theorem IsRealValued.expSubOne {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    {u : H^{s}(E)} (hu : u.IsRealValued) : (expSubOne hs u).IsRealValued := by
  rw [isRealValued_iff_im_toZeroAtInftyCLM_eq_zero hs] at hu ⊢
  intro x
  rw [toZeroAtInftyCLM_expSubOne, Complex.sub_im, Complex.one_im, sub_zero,
    Complex.exp_im, hu x, Real.sin_zero, mul_zero]

/-- **Positive-frequency preservation for `expSubOne`**: if `P_+ u = u` in `H^{s}(ℝ)` (`s > 1/2`),
then `P_+ (e^u - 1) = e^u - 1` (equivalently `P_- (e^u - 1) = 0`). -/
theorem hardyPosCLM_expSubOne {s : ℝ} (hs : (Module.finrank ℝ ℝ : ℝ) < 2 * s)
    {u : H^{s}(ℝ)} (hu : hardyPosCLM s u = u) :
    hardyPosCLM s (expSubOne hs u) = expSubOne hs u := by
  have hpow : ∀ n : ℕ, hardyPosCLM s (powMul hs u n) = powMul hs u n := fun n ↦ by
    induction n with
    | zero => rw [powMul_zero]; exact hu
    | succ n ih =>
      have hneg : hardyNegCLM s (powMul hs u (n + 1)) = 0 := by
        rw [powMul_succ]
        have h1 := hardyNegCLM_mulCLM_hardyPosCLM hs (powMul hs u n) u
        rwa [ih, hu] at h1
      have hsum := congrArg (fun T ↦ T (powMul hs u (n + 1))) (hardyPosCLM_add_hardyNegCLM s)
      simp only [add_apply, id_apply, hneg, add_zero] at hsum
      exact hsum
  have hmap : HasSum (fun n : ℕ ↦ (((n + 1)! : ℂ)⁻¹) • powMul hs u n)
      (hardyPosCLM s (expSubOne hs u)) := by
    have h0 := (summable_expSubOne_series hs u).hasSum.map (hardyPosCLM s)
      (hardyPosCLM s).continuous
    refine h0.congr_fun fun n ↦ ?_
    symm
    change hardyPosCLM s ((((n + 1)! : ℂ)⁻¹) • powMul hs u n) = _
    rw [map_smul, hpow n]
  exact hmap.unique (summable_expSubOne_series hs u).hasSum

/-- **Spatial chain rule for `expSubOne`**: for `s > 3/2` and `u ∈ H^{s}(ℝ)`,
`∂_x (e^u - 1) = ∂_x u + (e^u - 1) ∂_x u` in `H^{s - 1}(ℝ)`. -/
theorem derivCLM_expSubOne {s : ℝ} (hs : 3 < 2 * s) (u : H^{s}(ℝ)) :
    derivCLM s (expSubOne (by rw [Module.finrank_self, Nat.cast_one]; linarith) u) =
      derivCLM s u +
        mulCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith)
          (inclusion (by linarith)
            (expSubOne (by rw [Module.finrank_self, Nat.cast_one]; linarith) u))
          (derivCLM s u) := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; linarith
  have hs1' : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1) := by
    rw [Module.finrank_self, Nat.cast_one]; linarith
  apply toZeroAtInftyCLM_injective hs1'
  ext x
  have hd : HasDerivAt (fun y : ℝ ↦ Complex.exp (toZeroAtInftyCLM hs' u y) - 1)
      (Complex.exp (toZeroAtInftyCLM hs' u x) * toZeroAtInftyCLM hs1' (derivCLM s u) x) x := by
    simpa [mul_comm] using ((hasDerivAt_toZeroAtInftyCLM hs' hs1' u x).cexp).sub_const 1
  have hd2 : HasDerivAt (fun y : ℝ ↦ Complex.exp (toZeroAtInftyCLM hs' u y) - 1)
      (toZeroAtInftyCLM hs1' (derivCLM s (expSubOne hs' u)) x) x :=
    (hasDerivAt_toZeroAtInftyCLM hs' hs1' (expSubOne hs' u) x).congr_of_eventuallyEq
      (.of_forall fun y ↦ (toZeroAtInftyCLM_expSubOne hs' u y).symm)
  have heq := hd2.unique hd
  rw [heq, map_add, FunLike.coe_add, Pi.add_apply, toZeroAtInftyCLM_mulCLM,
    toZeroAtInftyCLM_inclusion, toZeroAtInftyCLM_expSubOne]
  ring

/-! ### 2. Small-Ball Analytic Logarithm `logOneAdd` on `H^{s}(E)` -/

/-- **Small-ball analytic logarithm `log(1 + u)`** in `H^{s}(E)` (`dim E < 2 s`), defined by the
Mercator series `∑' n, ((-1)^n / (n + 1)) • powMul hs u n`. Converges whenever
`‖mulCLM hs‖ * ‖u‖ < 1`. -/
def logOneAdd {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s) (u : H^{s}(E)) : H^{s}(E) :=
  ∑' n : ℕ, (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • powMul hs u n)

/-- Summability of the Mercator series for `logOneAdd` when `‖mulCLM hs‖ * ‖u‖ < 1`. -/
theorem summable_logOneAdd_series {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    {u : H^{s}(E)} (hu : ‖mulCLM (E := E) hs‖ * ‖u‖ < 1) :
    Summable fun n : ℕ ↦ ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • powMul hs u n := by
  set r := ‖mulCLM (E := E) hs‖ * ‖u‖
  have hgeom : Summable fun n : ℕ ↦ ‖u‖ * r ^ n :=
    (summable_geometric_of_lt_one (by positivity) hu).mul_left ‖u‖
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom).of_norm
  rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
  have h1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n)
    (by positivity)
  calc (1 / ((n + 1 : ℕ) : ℝ)) * ‖powMul hs u n‖
      ≤ 1 * (‖mulCLM (E := E) hs‖ ^ n * ‖u‖ ^ (n + 1)) := by
        gcongr; exact norm_powMul_le hs u n
    _ = ‖u‖ * r ^ n := by rw [one_mul, mul_pow, pow_succ]; ring

/-- Pointwise evaluation of `logOneAdd` when `‖mulCLM hs‖ * ‖u‖ < 1` and
`‖toZeroAtInftyCLM hs u‖ < 1`. -/
theorem toZeroAtInftyCLM_logOneAdd {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    {u : H^{s}(E)} (hu : ‖mulCLM (E := E) hs‖ * ‖u‖ < 1)
    (hu_inf : ‖toZeroAtInftyCLM hs u‖ < 1) (x : E) :
    toZeroAtInftyCLM hs (logOneAdd hs u) x = Complex.log (1 + toZeroAtInftyCLM hs u x) := by
  have hsum : HasSum (fun n : ℕ ↦
      (-1 : ℂ) ^ (n + 1 + 1) * (toZeroAtInftyCLM hs u x) ^ (n + 1) / ((n + 1 : ℕ) : ℂ))
      (toZeroAtInftyCLM hs (logOneAdd hs u) x) := by
    have h0 := (summable_logOneAdd_series hs hu).hasSum.map (evalZeroAtInftyCLM hs x)
      (evalZeroAtInftyCLM hs x).continuous
    refine h0.congr_fun fun n ↦ ?_
    symm
    change toZeroAtInftyCLM hs (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • powMul hs u n) x = _
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, toZeroAtInftyCLM_powMul]
    have hneg : (-1 : ℂ) ^ (n + 1 + 1) = (-1 : ℂ) ^ n := by
      rw [pow_succ, pow_succ]; ring
    rw [hneg]; ring
  have hzx : ‖toZeroAtInftyCLM hs u x‖ < 1 :=
    (BoundedContinuousFunction.norm_coe_le_norm (toZeroAtInftyCLM hs u).toBCF x).trans_lt hu_inf
  have hlog := (hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_log hzx)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero, sub_zero]
    at hlog
  exact hsum.unique hlog

/-- `expSubOne hs (logOneAdd hs u) = u` on the small ball. -/
theorem expSubOne_logOneAdd {s : ℝ} (hs : (Module.finrank ℝ E : ℝ) < 2 * s)
    {u : H^{s}(E)} (hu : ‖mulCLM (E := E) hs‖ * ‖u‖ < 1)
    (hu_inf : ‖toZeroAtInftyCLM hs u‖ < 1) :
    expSubOne hs (logOneAdd hs u) = u := by
  apply toZeroAtInftyCLM_injective hs
  ext x
  rw [toZeroAtInftyCLM_expSubOne, toZeroAtInftyCLM_logOneAdd hs hu hu_inf x]
  have hne : 1 + toZeroAtInftyCLM hs u x ≠ 0 := by
    intro h0
    have h1 : ‖toZeroAtInftyCLM hs u x‖ = 1 := by
      have : toZeroAtInftyCLM hs u x = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one]
    have hlt : ‖toZeroAtInftyCLM hs u x‖ < 1 :=
      (BoundedContinuousFunction.norm_coe_le_norm (toZeroAtInftyCLM hs u).toBCF x).trans_lt hu_inf
    linarith
  rw [Complex.exp_log hne, add_sub_cancel_left]

/-- Positive-frequency preservation for `logOneAdd`: if `P_+ u = u` and `‖mulCLM hs‖ * ‖u‖ < 1`,
then `P_+ (log(1 + u)) = log(1 + u)`. -/
theorem hardyPosCLM_logOneAdd {s : ℝ} (hs : (Module.finrank ℝ ℝ : ℝ) < 2 * s)
    {u : H^{s}(ℝ)} (hu : hardyPosCLM s u = u) (hsmall : ‖mulCLM (E := ℝ) hs‖ * ‖u‖ < 1) :
    hardyPosCLM s (logOneAdd hs u) = logOneAdd hs u := by
  have hpow : ∀ n : ℕ, hardyPosCLM s (powMul hs u n) = powMul hs u n := fun n ↦ by
    induction n with
    | zero => rw [powMul_zero]; exact hu
    | succ n ih =>
      have hneg : hardyNegCLM s (powMul hs u (n + 1)) = 0 := by
        rw [powMul_succ]
        have h1 := hardyNegCLM_mulCLM_hardyPosCLM hs (powMul hs u n) u
        rwa [ih, hu] at h1
      have hsum := congrArg (fun T ↦ T (powMul hs u (n + 1))) (hardyPosCLM_add_hardyNegCLM s)
      simp only [add_apply, id_apply, hneg, add_zero] at hsum
      exact hsum
  have hmap : HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • powMul hs u n)
      (hardyPosCLM s (logOneAdd hs u)) := by
    have h0 := (summable_logOneAdd_series hs hsmall).hasSum.map (hardyPosCLM s)
      (hardyPosCLM s).continuous
    refine h0.congr_fun fun n ↦ ?_
    symm
    change hardyPosCLM s (((-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ)) • powMul hs u n) = _
    rw [map_smul, hpow n]
  exact hmap.unique (summable_logOneAdd_series hs hsmall).hasSum

end AnalyticPowerSeries

end BesselPotentialSpace
