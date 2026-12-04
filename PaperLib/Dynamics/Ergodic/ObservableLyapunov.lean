module

public import PaperLib.Dynamics.Ergodic.PhysicalMeasure
public import PaperLib.Dynamics.Torus.Automorphism
public import PaperLib.Geometry.Riemannian.FlatTorus
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Extended and Observable Lyapunov Exponents, Borel–Cantelli Decay, and Toral Spectrum Invariance

This module develops extended-real and observable Lyapunov exponents on manifolds, general
Borel–Cantelli subexponential decay criteria along measure-preserving orbits, and invariance of
the observable Lyapunov spectrum for diagonal-Jacobian `C¹` toral maps:

1. **Extended-real logarithm and finite-time log growth rates (`Dynamics.extendedLog`,
   `Dynamics.finiteTimeLogRate`)**: conventions mapping non-positive values to `⊥ : EReal`,
   exponential sublevel equivalence (`Dynamics.finiteTimeLogRate_le_coe_iff`), finite-limit
   characterization (`Dynamics.tendsto_finiteTimeLogRate_coe_iff`), and product-rate limit laws
   (`Dynamics.tendsto_finiteTimeLogRate_mul`).
2. **Extended and observable Lyapunov exponents on manifolds
   (`Dynamics.HasExtendedLyapunovExponentAt`, `Dynamics.HasObservableLyapunovExponentAt`)**:
   pointwise forward `EReal`-valued Lyapunov exponents of tangent iterates and scalar observables
   `ψ ∘ f^[t]`, together with uniqueness, congruence, and bridges to real-valued
   `Dynamics.HasLyapunovExponentAt`.
3. **Borel–Cantelli subexponential decay on general measure spaces**:
   * `Dynamics.ae_tendsto_inv_mul_log_zero_of_integrable_log` and
     `Dynamics.ae_tendsto_finiteTimeLogRate_zero_of_integrable_log`: the `L¹` log-integrability
     criterion for subexponential orbit decay.
   * `Dynamics.HasSublevelEstimate`, `Dynamics.HasBoundedDensity`,
     `Dynamics.measure_sublevel_exp_le`, `Dynamics.measure_limsup_sublevel_eq_zero`,
     `Dynamics.measure_exists_subseq_sublevel_eq_zero`, and
     `Dynamics.ae_tendsto_finiteTimeLogRate_zero_of_sublevel`: power-law sublevel estimates under
     bounded density yield exponential measure decay and zero exponential growth rate almost
     everywhere.
4. **Diagonal-Jacobian observable Lyapunov spectrum invariance on `UnitAddTorus (Fin d)`
   (`Dynamics.ae_observableLyapunov_eq_of_diagonalJacobian`,
   `Dynamics.ae_observableLyapunov_iff_of_diagonalJacobian`)**: for a `C¹` map on the `d`-torus
   with diagonal Jacobian, bounded-density invariant measure, simple coordinate Lyapunov spectrum,
   and `C¹` observable whose partial derivatives satisfy power-law sublevel estimates, the
   observable and extended Lyapunov exponents coincide almost everywhere for every nonzero tangent
   vector and equal the maximum active coordinate exponent.
5. **Non-vacuity witness (`Dynamics.witness_diagonalToralMap_observableLyapunov`)**: the expanding
   diagonal toral endomorphism `(x₁, x₂) ↦ (2 x₁, 3 x₂)` on `UnitAddTorus (Fin 2)` with Haar
   `volume` and observable `ψ(x₁, x₂) = cos(2π x₁) + cos(2π x₂)`.

All results in this module are proved under standard Lean axioms.
-/

public section

open Bundle Filter MeasureTheory Topology
open scoped Manifold Matrix ENNReal NNReal

namespace Dynamics

/-! ### 1. Extended-real logarithm and finite-time logarithmic growth rate -/

section ExtendedLogRate

/-- Extended-real logarithm sending non-positive reals to `⊥` and positive reals `r` to
`(Real.log r : EReal)`. -/
noncomputable def extendedLog (r : ℝ) : EReal :=
  if r ≤ 0 then ⊥ else (Real.log r : EReal)

/-- Definitional unfolding of `Dynamics.extendedLog`. -/
theorem extendedLog_def :
    extendedLog = fun r : ℝ ↦ if r ≤ 0 then ⊥ else (Real.log r : EReal) :=
  (rfl)

/-- Evaluation of `Dynamics.extendedLog` on non-positive reals. -/
@[simp, grind =]
theorem extendedLog_of_nonpos {r : ℝ} (hr : r ≤ 0) : extendedLog r = ⊥ := by
  simp [extendedLog, hr]

/-- Evaluation of `Dynamics.extendedLog` on positive reals. -/
@[simp, grind =]
theorem extendedLog_of_pos {r : ℝ} (hr : 0 < r) : extendedLog r = (Real.log r : EReal) := by
  simp [extendedLog, hr.not_ge]

/-- Finite-time logarithmic growth rate `(1 / t) * log r` in `EReal`, returning `⊥` whenever
`r ≤ 0`. -/
noncomputable def finiteTimeLogRate (r : ℝ) (t : ℕ) : EReal :=
  if r ≤ 0 then ⊥ else (((t : ℝ)⁻¹ * Real.log r : ℝ) : EReal)

/-- Definitional unfolding of `Dynamics.finiteTimeLogRate`. -/
theorem finiteTimeLogRate_def :
    finiteTimeLogRate = fun (r : ℝ) (t : ℕ) ↦
      if r ≤ 0 then ⊥ else (((t : ℝ)⁻¹ * Real.log r : ℝ) : EReal) :=
  (rfl)

/-- Evaluation of `Dynamics.finiteTimeLogRate` on non-positive reals. -/
@[simp, grind =]
theorem finiteTimeLogRate_of_nonpos {r : ℝ} (hr : r ≤ 0) (t : ℕ) :
    finiteTimeLogRate r t = ⊥ := by
  simp [finiteTimeLogRate, hr]

/-- Evaluation of `Dynamics.finiteTimeLogRate` on positive reals. -/
@[simp, grind =]
theorem finiteTimeLogRate_of_pos {r : ℝ} (hr : 0 < r) (t : ℕ) :
    finiteTimeLogRate r t = (((t : ℝ)⁻¹ * Real.log r : ℝ) : EReal) := by
  simp [finiteTimeLogRate, hr.not_ge]

/-- Monotonicity of `Dynamics.finiteTimeLogRate` in the argument `r`. -/
theorem finiteTimeLogRate_mono {r₁ r₂ : ℝ} {t : ℕ} (h : r₁ ≤ r₂) :
    finiteTimeLogRate r₁ t ≤ finiteTimeLogRate r₂ t := by
  by_cases h₁ : r₁ ≤ 0
  · simp [h₁]
  · have hr₁ : 0 < r₁ := lt_of_not_ge h₁
    have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h
    rw [finiteTimeLogRate_of_pos hr₁, finiteTimeLogRate_of_pos hr₂, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hr₁ h) (by positivity)

/-- Sublevel equivalence for `Dynamics.finiteTimeLogRate`: for `t ≥ 1` and `r ≥ 0`, the rate is
bounded by `c` if and only if `r ≤ exp (c * t)`. This holds also when `r = 0`. -/
theorem finiteTimeLogRate_le_coe_iff {r c : ℝ} {t : ℕ} (ht : 1 ≤ t) (hr : 0 ≤ r) :
    finiteTimeLogRate r t ≤ (c : EReal) ↔ r ≤ Real.exp (c * t) := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [Real.exp_nonneg]
  · have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [finiteTimeLogRate_of_pos hpos, EReal.coe_le_coe_iff,
      inv_mul_le_iff₀ ht_pos, mul_comm (t : ℝ) c, Real.log_le_iff_le_exp hpos]

/-- Reverse inequality for `Dynamics.finiteTimeLogRate`: for `t ≥ 1` and `r ≥ 0`, `(c : EReal)`
is bounded by the rate if and only if `Real.exp (c * t) ≤ r`. -/
theorem coe_le_finiteTimeLogRate_iff {r c : ℝ} {t : ℕ} (ht : 1 ≤ t) (hr : 0 ≤ r) :
    (c : EReal) ≤ finiteTimeLogRate r t ↔ Real.exp (c * t) ≤ r := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [Real.exp_pos]
  · have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [finiteTimeLogRate_of_pos hpos, EReal.coe_le_coe_iff,
      le_inv_mul_iff₀ ht_pos, mul_comm (t : ℝ) c, Real.le_log_iff_exp_le hpos]

/-- Convergence of `Dynamics.finiteTimeLogRate` to a finite real limit `chi` is equivalent to
eventual positivity together with real convergence of `(t : ℝ)⁻¹ * Real.log (a t)` to `chi`. -/
theorem tendsto_finiteTimeLogRate_coe_iff {a : ℕ → ℝ} {chi : ℝ} :
    Tendsto (fun t : ℕ ↦ finiteTimeLogRate (a t) t) atTop (𝓝 (chi : EReal)) ↔
      (∀ᶠ t : ℕ in atTop, 0 < a t) ∧
        Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * Real.log (a t)) atTop (𝓝 chi) := by
  constructor
  · intro h
    have hpos : ∀ᶠ t : ℕ in atTop, 0 < a t := by
      filter_upwards [h.eventually (isOpen_Ioi.mem_nhds (EReal.bot_lt_coe chi))] with t ht
      by_contra hle
      rw [finiteTimeLogRate_of_nonpos (not_lt.mp hle)] at ht
      exact lt_irrefl _ ht
    refine ⟨hpos, EReal.tendsto_coe.mp (h.congr' ?_)⟩
    filter_upwards [hpos] with t ht using finiteTimeLogRate_of_pos ht t
  · rintro ⟨hpos, hreal⟩
    refine (EReal.tendsto_coe.mpr hreal).congr' ?_
    filter_upwards [hpos] with t ht using (finiteTimeLogRate_of_pos ht t).symm

/-- If a sequence is eventually non-positive, its finite-time logarithmic growth rate tends to
`⊥ : EReal`. -/
theorem tendsto_finiteTimeLogRate_bot_of_eventually_zero {a : ℕ → ℝ}
    (ha : ∀ᶠ t : ℕ in atTop, a t ≤ 0) :
    Tendsto (fun t : ℕ ↦ finiteTimeLogRate (a t) t) atTop (𝓝 ⊥) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ha] with t ht using (finiteTimeLogRate_of_nonpos ht t).symm

/-- Additivity of `Dynamics.finiteTimeLogRate` under multiplication of positive reals. -/
theorem finiteTimeLogRate_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℕ) :
    finiteTimeLogRate (a * b) t = finiteTimeLogRate a t + finiteTimeLogRate b t := by
  rw [finiteTimeLogRate_of_pos (mul_pos ha hb), finiteTimeLogRate_of_pos ha,
    finiteTimeLogRate_of_pos hb, Real.log_mul ha.ne' hb.ne', mul_add, EReal.coe_add]

private theorem tendsto_nhds_bot_iff_lt_coe {u : ℕ → EReal} :
    Tendsto u atTop (𝓝 (⊥ : EReal)) ↔ ∀ K : ℝ, ∀ᶠ t : ℕ in atTop, u t < (K : EReal) := by
  rw [tendsto_order]
  refine ⟨fun ⟨_, hgt⟩ K ↦ hgt (K : EReal) (EReal.bot_lt_coe K), fun h ↦ ?_⟩
  refine ⟨fun _ ha ↦ (not_lt_bot ha).elim, fun a ha ↦ ?_⟩
  cases a using EReal.rec with
  | bot => exact (lt_irrefl _ ha).elim
  | coe r => exact h r
  | top => filter_upwards [h 0] with t ht using ht.trans (EReal.coe_lt_top 0)

/-- If `a` has logarithmic growth rate tending to `⊥` and `b` is eventually nonnegative with
logarithmic growth rate eventually bounded above by a finite real `M`, then the product `a * b`
has logarithmic growth rate tending to `⊥`. -/
theorem tendsto_finiteTimeLogRate_mul_bot_of_eventually_le {a b : ℕ → ℝ} {M : ℝ}
    (ha0 : ∀ᶠ t : ℕ in atTop, 0 ≤ a t) (hb0 : ∀ᶠ t : ℕ in atTop, 0 ≤ b t)
    (ha : Tendsto (fun t : ℕ ↦ finiteTimeLogRate (a t) t) atTop (𝓝 ⊥))
    (hb : ∀ᶠ t : ℕ in atTop, finiteTimeLogRate (b t) t ≤ (M : EReal)) :
    Tendsto (fun t : ℕ ↦ finiteTimeLogRate (a t * b t) t) atTop (𝓝 ⊥) := by
  rw [tendsto_nhds_bot_iff_lt_coe] at ha ⊢
  intro K
  filter_upwards [ha0, hb0, ha (K - M), hb] with t hta htb hlt hle
  rcases hta.eq_or_lt with hza | hpa
  · simp [← hza]
  · rcases htb.eq_or_lt with hzb | hpb
    · simp [← hzb]
    · rw [finiteTimeLogRate_mul hpa hpb]
      have hb_nb : finiteTimeLogRate (b t) t ≠ ⊥ := by
        rw [finiteTimeLogRate_of_pos hpb]; exact EReal.coe_ne_bot _
      have hsum := EReal.add_lt_add_of_lt_of_le hlt hle hb_nb (EReal.coe_ne_top M)
      rwa [← EReal.coe_add, sub_add_cancel] at hsum

/-- Product limit law for `Dynamics.finiteTimeLogRate`: if two eventually nonnegative sequences
have logarithmic growth rates tending to `chi₁ ≠ ⊤` and `chi₂ ≠ ⊤`, then their product has
logarithmic growth rate tending to `chi₁ + chi₂`. -/
theorem tendsto_finiteTimeLogRate_mul {a b : ℕ → ℝ} {chi₁ chi₂ : EReal}
    (h₁ : chi₁ ≠ ⊤) (h₂ : chi₂ ≠ ⊤)
    (ha0 : ∀ᶠ t : ℕ in atTop, 0 ≤ a t) (hb0 : ∀ᶠ t : ℕ in atTop, 0 ≤ b t)
    (ha : Tendsto (fun t : ℕ ↦ finiteTimeLogRate (a t) t) atTop (𝓝 chi₁))
    (hb : Tendsto (fun t : ℕ ↦ finiteTimeLogRate (b t) t) atTop (𝓝 chi₂)) :
    Tendsto (fun t : ℕ ↦ finiteTimeLogRate (a t * b t) t) atTop (𝓝 (chi₁ + chi₂)) := by
  cases chi₁ using EReal.rec with
  | top => exact (h₁ rfl).elim
  | bot =>
    cases chi₂ using EReal.rec with
    | top => exact (h₂ rfl).elim
    | bot =>
      have hble : ∀ᶠ t : ℕ in atTop, finiteTimeLogRate (b t) t ≤ (0 : EReal) :=
        (hb.eventually (isOpen_Iio.mem_nhds (EReal.bot_lt_coe 0))).mono fun _ ht ↦ ht.le
      simpa using tendsto_finiteTimeLogRate_mul_bot_of_eventually_le ha0 hb0 ha hble
    | coe r₂ =>
      have hble : ∀ᶠ t : ℕ in atTop, finiteTimeLogRate (b t) t ≤ ((r₂ + 1 : ℝ) : EReal) :=
        (hb.eventually (isOpen_Iio.mem_nhds (EReal.coe_lt_coe_iff.mpr (lt_add_one r₂)))).mono
          fun _ ht ↦ ht.le
      simpa using tendsto_finiteTimeLogRate_mul_bot_of_eventually_le ha0 hb0 ha hble
  | coe r₁ =>
    cases chi₂ using EReal.rec with
    | top => exact (h₂ rfl).elim
    | bot =>
      have hale : ∀ᶠ t : ℕ in atTop, finiteTimeLogRate (a t) t ≤ ((r₁ + 1 : ℝ) : EReal) :=
        (ha.eventually (isOpen_Iio.mem_nhds (EReal.coe_lt_coe_iff.mpr (lt_add_one r₁)))).mono
          fun _ ht ↦ ht.le
      simpa [mul_comm] using
        tendsto_finiteTimeLogRate_mul_bot_of_eventually_le hb0 ha0 hb hale
    | coe r₂ =>
      obtain ⟨hapos, hareal⟩ := tendsto_finiteTimeLogRate_coe_iff.mp ha
      obtain ⟨hbpos, hbreal⟩ := tendsto_finiteTimeLogRate_coe_iff.mp hb
      rw [← EReal.coe_add, tendsto_finiteTimeLogRate_coe_iff]
      refine ⟨?_, (hareal.add hbreal).congr' ?_⟩
      · filter_upwards [hapos, hbpos] with t hta htb using mul_pos hta htb
      · filter_upwards [hapos, hbpos] with t hta htb
        rw [Real.log_mul hta.ne' htb.ne', mul_add]

private theorem tendsto_finiteTimeLogRate_zero_of_tendsto_pos {c : ℕ → ℝ} {L : ℝ}
    (hL : 0 < L) (hc : Tendsto c atTop (𝓝 L)) :
    Tendsto (fun t : ℕ ↦ finiteTimeLogRate (c t) t) atTop (𝓝 (0 : EReal)) := by
  rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, tendsto_finiteTimeLogRate_coe_iff]
  refine ⟨hc.eventually (Ioi_mem_nhds hL), ?_⟩
  have hlog := (Real.continuousAt_log hL.ne').tendsto.comp hc
  simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hlog

private theorem tendsto_finiteTimeLogRate_const_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℕ ↦ finiteTimeLogRate c t) atTop (𝓝 (0 : EReal)) :=
  tendsto_finiteTimeLogRate_zero_of_tendsto_pos hc tendsto_const_nhds

end ExtendedLogRate

/-! ### 2. Extended and observable Lyapunov exponents on manifolds -/

section ManifoldExponents

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Extended-real pointwise forward Lyapunov exponent `chi : EReal` of `f : M → M` at
`(x, v) ∈ TM`, using `Dynamics.finiteTimeLogRate` so vanishing iterates contribute `⊥`. -/
def HasExtendedLyapunovExponentAt
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (f : M → M) (x : M) (v : TangentSpace I x) (chi : EReal) : Prop :=
  Tendsto (fun t : ℕ ↦ finiteTimeLogRate ‖mfderiv I I (f^[t]) x v‖ t) atTop (𝓝 chi)

/-- Definitional unfolding of `Dynamics.HasExtendedLyapunovExponentAt`. -/
theorem hasExtendedLyapunovExponentAt_def
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (f : M → M) (x : M) (v : TangentSpace I x) (chi : EReal) :
    HasExtendedLyapunovExponentAt I f x v chi =
      Tendsto (fun t : ℕ ↦ finiteTimeLogRate ‖mfderiv I I (f^[t]) x v‖ t) atTop (𝓝 chi) :=
  (rfl)

/-- Characterization of `Dynamics.HasExtendedLyapunovExponentAt`. -/
@[simp, grind =]
theorem hasExtendedLyapunovExponentAt_iff
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : M → M} {x : M} {v : TangentSpace I x} {chi : EReal} :
    HasExtendedLyapunovExponentAt I f x v chi ↔
      Tendsto (fun t : ℕ ↦ finiteTimeLogRate ‖mfderiv I I (f^[t]) x v‖ t) atTop (𝓝 chi) :=
  Iff.rfl

/-- Pointwise forward observable Lyapunov exponent `chi : EReal` of `f : M → M` along a scalar
observable `ψ : M → ℝ` at `(x, v) ∈ TM`: the limit of `finiteTimeLogRate |d(ψ ∘ f^t)_x(v)| t`. -/
def HasObservableLyapunovExponentAt
    (f : M → M) (ψ : M → ℝ) (x : M) (v : TangentSpace I x) (chi : EReal) : Prop :=
  Tendsto (fun t : ℕ ↦ finiteTimeLogRate |(mfderiv I 𝓘(ℝ) (ψ ∘ f^[t]) x v : ℝ)| t) atTop (𝓝 chi)

/-- Definitional unfolding of `Dynamics.HasObservableLyapunovExponentAt`. -/
theorem hasObservableLyapunovExponentAt_def
    (f : M → M) (ψ : M → ℝ) (x : M) (v : TangentSpace I x) (chi : EReal) :
    HasObservableLyapunovExponentAt I f ψ x v chi =
      Tendsto (fun t : ℕ ↦ finiteTimeLogRate |(mfderiv I 𝓘(ℝ) (ψ ∘ f^[t]) x v : ℝ)| t)
        atTop (𝓝 chi) :=
  (rfl)

/-- Characterization of `Dynamics.HasObservableLyapunovExponentAt`. -/
@[simp, grind =]
theorem hasObservableLyapunovExponentAt_iff
    {f : M → M} {ψ : M → ℝ} {x : M} {v : TangentSpace I x} {chi : EReal} :
    HasObservableLyapunovExponentAt I f ψ x v chi ↔
      Tendsto (fun t : ℕ ↦ finiteTimeLogRate |(mfderiv I 𝓘(ℝ) (ψ ∘ f^[t]) x v : ℝ)| t)
        atTop (𝓝 chi) :=
  Iff.rfl

variable {I}

/-- Uniqueness of the extended pointwise Lyapunov exponent at `(x, v)`. -/
theorem HasExtendedLyapunovExponentAt.unique
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : M → M} {x : M} {v : TangentSpace I x} {chi₁ chi₂ : EReal}
    (h₁ : HasExtendedLyapunovExponentAt I f x v chi₁)
    (h₂ : HasExtendedLyapunovExponentAt I f x v chi₂) : chi₁ = chi₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Congruence of `Dynamics.HasExtendedLyapunovExponentAt` under eventual equality of tangent
iterate norms. -/
theorem HasExtendedLyapunovExponentAt.congr
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f g : M → M} {x : M} {v : TangentSpace I x} {chi : EReal}
    (h : HasExtendedLyapunovExponentAt I f x v chi)
    (hnorm : ∀ᶠ t : ℕ in atTop,
      ‖mfderiv I I (g^[t]) x v‖ = ‖mfderiv I I (f^[t]) x v‖) :
    HasExtendedLyapunovExponentAt I g x v chi := by
  refine h.congr' ?_
  filter_upwards [hnorm] with t ht using congrArg (finiteTimeLogRate · t) ht.symm

/-- Uniqueness of the observable pointwise Lyapunov exponent at `(x, v)`. -/
theorem HasObservableLyapunovExponentAt.unique
    {f : M → M} {ψ : M → ℝ} {x : M} {v : TangentSpace I x} {chi₁ chi₂ : EReal}
    (h₁ : HasObservableLyapunovExponentAt I f ψ x v chi₁)
    (h₂ : HasObservableLyapunovExponentAt I f ψ x v chi₂) : chi₁ = chi₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Congruence of `Dynamics.HasObservableLyapunovExponentAt` under eventual equality of
observable directional derivative magnitudes. -/
theorem HasObservableLyapunovExponentAt.congr
    {f g : M → M} {ψ φ : M → ℝ} {x : M} {v : TangentSpace I x} {chi : EReal}
    (h : HasObservableLyapunovExponentAt I f ψ x v chi)
    (hderiv : ∀ᶠ t : ℕ in atTop,
      (|(mfderiv I 𝓘(ℝ) (φ ∘ g^[t]) x v : ℝ)| : ℝ) =
        (|(mfderiv I 𝓘(ℝ) (ψ ∘ f^[t]) x v : ℝ)| : ℝ)) :
    HasObservableLyapunovExponentAt I g φ x v chi := by
  refine h.congr' ?_
  filter_upwards [hderiv] with t ht using congrArg (finiteTimeLogRate · t) ht.symm

/-- A finite extended Lyapunov exponent implies the corresponding real-valued
`Dynamics.HasLyapunovExponentAt`. -/
theorem HasExtendedLyapunovExponentAt.hasLyapunovExponentAt
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : M → M} {x : M} {v : TangentSpace I x} {chi : ℝ}
    (h : HasExtendedLyapunovExponentAt I f x v (chi : EReal)) :
    HasLyapunovExponentAt I f x v chi :=
  (tendsto_finiteTimeLogRate_coe_iff.mp h).2

/-- Conversely, a real-valued `Dynamics.HasLyapunovExponentAt` lifts to
`Dynamics.HasExtendedLyapunovExponentAt` whenever the tangent iterates are eventually nonzero. -/
theorem HasLyapunovExponentAt.hasExtendedLyapunovExponentAt
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : M → M} {x : M} {v : TangentSpace I x} {chi : ℝ}
    (h : HasLyapunovExponentAt I f x v chi)
    (hne : ∀ᶠ t : ℕ in atTop, mfderiv I I (f^[t]) x v ≠ 0) :
    HasExtendedLyapunovExponentAt I f x v (chi : EReal) :=
  tendsto_finiteTimeLogRate_coe_iff.mpr ⟨hne.mono fun _ ht ↦ norm_pos_iff.mpr ht, h⟩

end ManifoldExponents

/-! ### 3. Borel–Cantelli subexponential decay criteria on general measure spaces -/

section BorelCantelliDecay

private theorem tsum_measure_ge_nat_succ_le_lintegral {M : Type*} [MeasurableSpace M]
    (μ : Measure M) {g : M → ℝ} (hg : Measurable g) :
    (∑' n : ℕ, μ {x | ((n + 1 : ℕ) : ℝ) ≤ g x}) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  have hmeas : ∀ n : ℕ, MeasurableSet {x | ((n + 1 : ℕ) : ℝ) ≤ g x} :=
    fun n ↦ measurableSet_le measurable_const hg
  have hsum :
      (∑' n : ℕ, μ {x | ((n + 1 : ℕ) : ℝ) ≤ g x}) =
        ∫⁻ x, ∑' n : ℕ,
          ({y | ((n + 1 : ℕ) : ℝ) ≤ g y}).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ := by
    rw [lintegral_tsum (fun n ↦ (measurable_const.indicator (hmeas n)).aemeasurable)]
    congr 1 with n
    rw [lintegral_indicator (hmeas n), setLIntegral_const, one_mul]
  rw [hsum]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : g x ≤ 0
  · have hzero : ∀ n : ℕ,
        ({y | ((n + 1 : ℕ) : ℝ) ≤ g y}).indicator (fun _ ↦ (1 : ℝ≥0∞)) x = 0 := fun n ↦
      Set.indicator_of_notMem
        (not_le.mpr (lt_of_le_of_lt hx (Nat.cast_pos.mpr (Nat.succ_pos n)))) _
    simp_rw [hzero]
    simp
  · have hpos : 0 < g x := lt_of_not_ge hx
    let N : ℕ := Nat.floor (g x)
    have htsum_eq :
        (∑' n : ℕ, ({y | ((n + 1 : ℕ) : ℝ) ≤ g y}).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) =
          ∑ n ∈ Finset.range N,
            ({y | ((n + 1 : ℕ) : ℝ) ≤ g y}).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
      refine tsum_eq_sum fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      refine Set.indicator_of_notMem ?_ _
      rw [Set.mem_ofPred_eq, not_le]
      exact lt_of_lt_of_le (Nat.lt_floor_add_one (g x)) (by exact_mod_cast Nat.succ_le_succ hn)
    rw [htsum_eq]
    calc
      ∑ n ∈ Finset.range N, ({y | ((n + 1 : ℕ) : ℝ) ≤ g y}).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
          ≤ ∑ _n ∈ Finset.range N, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun _ _ ↦ Set.indicator_apply_le fun _ ↦ le_rfl
      _ = ENNReal.ofReal (N : ℝ) := by simp
      _ ≤ ENNReal.ofReal (g x) := ENNReal.ofReal_le_ofReal (Nat.floor_le hpos.le)

/-- **Borel–Cantelli `L¹` log-integrability criterion**: if `F : M → M` preserves `μ` and
`log ∘ h` is `μ`-integrable, then `(1 / t) * log (h (F^[t] x)) → 0` for `μ`-almost every `x`. -/
theorem ae_tendsto_inv_mul_log_zero_of_integrable_log {M : Type*} [MeasurableSpace M]
    {μ : Measure M} {F : M → M} {h : M → ℝ}
    (hF : MeasurePreserving F μ μ) (hh : Measurable h)
    (hint : Integrable (fun x ↦ Real.log (h x)) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * Real.log (h (F^[t] x))) atTop (𝓝 0) := by
  have hlog_meas : Measurable (fun x ↦ |Real.log (h x)|) :=
    continuous_abs.measurable.comp (Real.measurable_log.comp hh)
  have hbound : ∀ m : ℕ, ∀ᵐ x ∂μ,
      ∀ᶠ t : ℕ in atTop, |Real.log (h (F^[t] x))| < ((m + 1 : ℕ) : ℝ)⁻¹ * (t : ℝ) := by
    intro m
    let ε : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
    have hε : 0 < ε := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m))
    let B : ℕ → Set M := fun n ↦ {x | ε * ((n + 1 : ℕ) : ℝ) ≤ |Real.log (h (F^[n + 1] x))|}
    have hsum_lt : (∑' n : ℕ, μ (B n)) ≠ ∞ := by
      have hterm : ∀ n : ℕ,
          μ (B n) = μ {x | ((n + 1 : ℕ) : ℝ) ≤ ε⁻¹ * |Real.log (h x)|} := by
        intro n
        have hset : B n = (F^[n + 1]) ⁻¹' {x | ((n + 1 : ℕ) : ℝ) ≤ ε⁻¹ * |Real.log (h x)|} := by
          ext x
          change ε * ((n + 1 : ℕ) : ℝ) ≤ |Real.log (h (F^[n + 1] x))| ↔
            ((n + 1 : ℕ) : ℝ) ≤ ε⁻¹ * |Real.log (h (F^[n + 1] x))|
          rw [le_inv_mul_iff₀ hε, mul_comm ε]
        rw [hset]
        have hmset : MeasurableSet {x | ((n + 1 : ℕ) : ℝ) ≤ ε⁻¹ * |Real.log (h x)|} :=
          measurableSet_le measurable_const (measurable_const.mul hlog_meas)
        exact (hF.iterate (n + 1)).measure_preimage hmset.nullMeasurableSet
      have hle_lint : (∑' n : ℕ, μ (B n)) ≤ ∫⁻ x, ENNReal.ofReal (ε⁻¹ * |Real.log (h x)|) ∂μ := by
        simp_rw [hterm]
        exact tsum_measure_ge_nat_succ_le_lintegral μ (measurable_const.mul hlog_meas)
      have hfin : (∫⁻ x, ENNReal.ofReal (ε⁻¹ * |Real.log (h x)|) ∂μ) < ⊤ := by
        refine lt_of_le_of_lt ?_ (hint.abs.const_mul ε⁻¹).2
        refine lintegral_mono fun x ↦ ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      exact (lt_of_le_of_lt hle_lint hfin).ne
    filter_upwards [MeasureTheory.ae_eventually_notMem hsum_lt] with x hx
    obtain ⟨N, hN⟩ := eventually_atTop.mp hx
    refine eventually_atTop.mpr ⟨N + 1, fun t ht ↦ ?_⟩
    have hmem := hN (t - 1) (by omega)
    have ht' : t - 1 + 1 = t := by omega
    have hlt : |Real.log (h (F^[t - 1 + 1] x))| < ε * ((t - 1 + 1 : ℕ) : ℝ) :=
      not_le.mp hmem
    rw [ht'] at hlt
    exact hlt
  rw [← ae_all_iff] at hbound
  filter_upwards [hbound] with x hx
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hε : ((m + 1 : ℕ) : ℝ)⁻¹ < δ := by simpa [one_div] using hm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx m)
  refine ⟨max N 1, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (le_of_max_le_right ht)
  rw [Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos ht_pos,
    inv_mul_lt_iff₀ ht_pos, mul_comm (t : ℝ) δ]
  exact lt_trans (hN t (le_of_max_le_left ht)) (mul_lt_mul_of_pos_right hε ht_pos)

/-- Extended-real version of the Borel–Cantelli `L¹` log-integrability criterion: when `h > 0`
almost everywhere and `log ∘ h` is integrable, `finiteTimeLogRate (h (F^[t] x)) t → 0`
almost everywhere. -/
theorem ae_tendsto_finiteTimeLogRate_zero_of_integrable_log {M : Type*} [MeasurableSpace M]
    {μ : Measure M} {F : M → M} {h : M → ℝ}
    (hF : MeasurePreserving F μ μ) (hh : Measurable h)
    (hpos : ∀ᵐ x ∂μ, 0 < h x)
    (hint : Integrable (fun x ↦ Real.log (h x)) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun t : ℕ ↦ finiteTimeLogRate (h (F^[t] x)) t) atTop (𝓝 (0 : EReal)) := by
  have hall_pos : ∀ᵐ x ∂μ, ∀ t : ℕ, 0 < h (F^[t] x) :=
    ae_all_iff.mpr fun t ↦ (hF.iterate t).quasiMeasurePreserving.ae hpos
  filter_upwards [hall_pos, ae_tendsto_inv_mul_log_zero_of_integrable_log hF hh hint] with
    x hxpos hxlog
  exact tendsto_finiteTimeLogRate_coe_iff.mpr ⟨Eventually.of_forall hxpos, hxlog⟩

/-- Power-law sublevel-set estimate for a measurable function `g : M → ℝ` with respect to a
reference measure `m`: `m {x | |g x| ≤ r} ≤ C * r ^ α` for all `r > 0`, with `C > 0` and
`α > 0`. -/
def HasSublevelEstimate {M : Type*} [MeasurableSpace M]
    (m : Measure M) (g : M → ℝ) (C α : ℝ) : Prop :=
  0 < C ∧ 0 < α ∧ ∀ r : ℝ, 0 < r → m {x | |g x| ≤ r} ≤ ENNReal.ofReal (C * r ^ α)

/-- Definitional unfolding of `Dynamics.HasSublevelEstimate`. -/
theorem hasSublevelEstimate_def {M : Type*} [MeasurableSpace M]
    (m : Measure M) (g : M → ℝ) (C α : ℝ) :
    HasSublevelEstimate m g C α =
      (0 < C ∧ 0 < α ∧ ∀ r : ℝ, 0 < r → m {x | |g x| ≤ r} ≤ ENNReal.ofReal (C * r ^ α)) :=
  (rfl)

/-- Characterization of `Dynamics.HasSublevelEstimate`. -/
@[simp, grind =]
theorem hasSublevelEstimate_iff {M : Type*} [MeasurableSpace M]
    {m : Measure M} {g : M → ℝ} {C α : ℝ} :
    HasSublevelEstimate m g C α ↔
      0 < C ∧ 0 < α ∧ ∀ r : ℝ, 0 < r → m {x | |g x| ≤ r} ≤ ENNReal.ofReal (C * r ^ α) :=
  Iff.rfl

/-- Bounded Radon–Nikodym density of a measure `ν` relative to a reference measure `m`:
`ν = m.withDensity ρ` for a measurable density `ρ` bounded `m`-a.e. by a positive constant `B`. -/
def HasBoundedDensity {M : Type*} [MeasurableSpace M] (ν m : Measure M) : Prop :=
  ∃ (ρ : M → ℝ≥0∞) (B : ℝ), 0 < B ∧ Measurable ρ ∧ ν = m.withDensity ρ ∧
    ∀ᵐ x ∂m, ρ x ≤ ENNReal.ofReal B

/-- Definitional unfolding of `Dynamics.HasBoundedDensity`. -/
theorem hasBoundedDensity_def {M : Type*} [MeasurableSpace M] (ν m : Measure M) :
    HasBoundedDensity ν m =
      (∃ (ρ : M → ℝ≥0∞) (B : ℝ), 0 < B ∧ Measurable ρ ∧ ν = m.withDensity ρ ∧
        ∀ᵐ x ∂m, ρ x ≤ ENNReal.ofReal B) :=
  (rfl)

/-- Characterization of `Dynamics.HasBoundedDensity`. -/
@[simp, grind =]
theorem hasBoundedDensity_iff {M : Type*} [MeasurableSpace M] {ν m : Measure M} :
    HasBoundedDensity ν m ↔
      ∃ (ρ : M → ℝ≥0∞) (B : ℝ), 0 < B ∧ Measurable ρ ∧ ν = m.withDensity ρ ∧
        ∀ᵐ x ∂m, ρ x ≤ ENNReal.ofReal B :=
  Iff.rfl

/-- Every measure has bounded density with respect to itself (with density `1`). -/
theorem HasBoundedDensity.self {M : Type*} [MeasurableSpace M] (m : Measure M) :
    HasBoundedDensity m m :=
  ⟨fun _ ↦ 1, 1, zero_lt_one, measurable_const, (withDensity_one).symm,
    Eventually.of_forall fun _ ↦ by simp⟩

/-- A measure with bounded density relative to `m` satisfies a uniform scalar bound on every
measurable set. -/
theorem HasBoundedDensity.measure_le {M : Type*} [MeasurableSpace M] {ν m : Measure M}
    (h : HasBoundedDensity ν m) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : Set M, MeasurableSet s → ν s ≤ ENNReal.ofReal B * m s := by
  obtain ⟨ρ, B, hB, _, rfl, hρ⟩ := h
  refine ⟨B, hB, fun s hs ↦ ?_⟩
  rw [withDensity_apply _ hs]
  calc
    ∫⁻ x in s, ρ x ∂m ≤ ∫⁻ _x in s, ENNReal.ofReal B ∂m :=
      lintegral_mono_ae (ae_restrict_of_ae hρ)
    _ = ENNReal.ofReal B * m s := by rw [setLIntegral_const, mul_comm]

/-- Exponential decay of sublevel-set measures under a power-law sublevel estimate and bounded
density. -/
theorem measure_sublevel_exp_le {M : Type*} [MeasurableSpace M]
    {ν m : Measure M} {g : M → ℝ} {C α c : ℝ}
    (hg : Measurable g)
    (hsub : HasSublevelEstimate m g C α)
    (hdens : HasBoundedDensity ν m)
    (hc : c < 0) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ γ : ℝ, 0 < γ ∧
      ∀ t : ℕ, ν {x | |g x| ≤ Real.exp (c * t)} ≤ ENNReal.ofReal (C' * Real.exp (-γ * t)) := by
  obtain ⟨hC, hα, hbound⟩ := hsub
  obtain ⟨B, hB, hν⟩ := hdens.measure_le
  refine ⟨B * C, mul_pos hB hC, -c * α, mul_pos (neg_pos.mpr hc) hα, fun t ↦ ?_⟩
  have hmeas : MeasurableSet {x | |g x| ≤ Real.exp (c * t)} :=
    measurableSet_le (continuous_abs.measurable.comp hg) measurable_const
  calc
    ν {x | |g x| ≤ Real.exp (c * t)}
        ≤ ENNReal.ofReal B * m {x | |g x| ≤ Real.exp (c * t)} := hν _ hmeas
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (C * (Real.exp (c * t)) ^ α) :=
          mul_le_mul_right (hbound _ (Real.exp_pos _)) _
    _ = ENNReal.ofReal (B * (C * (Real.exp (c * t)) ^ α)) :=
          (ENNReal.ofReal_mul hB.le).symm
    _ = ENNReal.ofReal (B * C * Real.exp (-(-c * α) * t)) := by
          rw [← Real.exp_mul, show c * (t : ℝ) * α = -(-c * α) * t by ring, mul_assoc]

/-- Borel–Cantelli null exceptional set for negative exponential growth rate along orbits of a
measure-preserving map with bounded density and a power-law sublevel estimate. -/
theorem measure_limsup_sublevel_eq_zero {M : Type*} [MeasurableSpace M]
    {μ m : Measure M} {F : M → M} {g : M → ℝ} {C α c : ℝ}
    (hF : MeasurePreserving F μ μ)
    (hdens : HasBoundedDensity μ m)
    (hg : Measurable g)
    (hsub : HasSublevelEstimate m g C α)
    (hc : c < 0) :
    μ {x | ∃ᶠ t : ℕ in atTop, finiteTimeLogRate |g (F^[t] x)| t ≤ (c : EReal)} = 0 := by
  obtain ⟨C', hC', γ, hγ, hexp⟩ := measure_sublevel_exp_le hg hsub hdens hc
  let A : ℕ → Set M := fun t ↦ {x | |g (F^[t] x)| ≤ Real.exp (c * t)}
  have hsum : (∑' t : ℕ, μ (A t)) ≠ ∞ := by
    have hterm : ∀ t : ℕ, μ (A t) ≤ ENNReal.ofReal (C' * (Real.exp (-γ)) ^ t) := fun t ↦ by
      have hmeas : MeasurableSet {x | |g x| ≤ Real.exp (c * t)} :=
        measurableSet_le (continuous_abs.measurable.comp hg) measurable_const
      change μ ((F^[t]) ⁻¹' {x | |g x| ≤ Real.exp (c * t)}) ≤ _
      rw [(hF.iterate t).measure_preimage hmeas.nullMeasurableSet]
      calc
        μ {x | |g x| ≤ Real.exp (c * t)}
            ≤ ENNReal.ofReal (C' * Real.exp (-γ * t)) := hexp t
        _ = ENNReal.ofReal (C' * (Real.exp (-γ)) ^ t) := by
            rw [← Real.exp_nat_mul, mul_comm (t : ℝ) (-γ)]
    have hgeom : Summable (fun t : ℕ ↦ C' * (Real.exp (-γ)) ^ t) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))).mul_left C'
    have htsum_lt : (∑' t : ℕ, ENNReal.ofReal (C' * (Real.exp (-γ)) ^ t)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
      exact ENNReal.ofReal_lt_top
    exact (lt_of_le_of_lt (tsum_le_tsum hterm) htsum_lt).ne
  have hbc := MeasureTheory.ae_eventually_notMem hsum
  have hset_eq :
      {x | ∃ᶠ t : ℕ in atTop, finiteTimeLogRate |g (F^[t] x)| t ≤ (c : EReal)} =
        {x | ¬ (∀ᶠ t : ℕ in atTop, ¬ (finiteTimeLogRate |g (F^[t] x)| t ≤ (c : EReal)))} := rfl
  rw [hset_eq, ← ae_iff]
  filter_upwards [hbc] with x hx
  filter_upwards [hx, eventually_ge_atTop 1] with t ht ht1 hle
  exact ht ((finiteTimeLogRate_le_coe_iff ht1 (abs_nonneg _)).mp hle)

/-- Explicit subsequence form of `Dynamics.measure_limsup_sublevel_eq_zero`. -/
theorem measure_exists_subseq_sublevel_eq_zero {M : Type*} [MeasurableSpace M]
    {μ m : Measure M} {F : M → M} {g : M → ℝ} {C α c : ℝ}
    (hF : MeasurePreserving F μ μ)
    (hdens : HasBoundedDensity μ m)
    (hg : Measurable g)
    (hsub : HasSublevelEstimate m g C α)
    (hc : c < 0) :
    μ {x | ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ k : ℕ, finiteTimeLogRate |g (F^[s k] x)| (s k) ≤ (c : EReal)} = 0 := by
  have heq :
      {x | ∃ s : ℕ → ℕ, StrictMono s ∧
          ∀ k : ℕ, finiteTimeLogRate |g (F^[s k] x)| (s k) ≤ (c : EReal)} =
        {x | ∃ᶠ t : ℕ in atTop, finiteTimeLogRate |g (F^[t] x)| t ≤ (c : EReal)} := by
    ext x
    constructor
    · rintro ⟨s, hs, hle⟩
      exact Filter.frequently_atTop.mpr fun N ↦ ⟨s N, hs.id_le N, hle N⟩
    · exact extraction_of_frequently_atTop
  rw [heq]
  exact measure_limsup_sublevel_eq_zero hF hdens hg hsub hc

/-- Boundedness plus a power-law sublevel estimate under bounded density implies that the
finite-time logarithmic growth rate of `|g (F^[t] x)|` converges to `0 : EReal` almost
everywhere. -/
theorem ae_tendsto_finiteTimeLogRate_zero_of_sublevel {M : Type*} [MeasurableSpace M]
    {μ m : Measure M} {F : M → M} {g : M → ℝ} {C α : ℝ}
    (hF : MeasurePreserving F μ μ)
    (hdens : HasBoundedDensity μ m)
    (hg : Measurable g)
    (hsub : HasSublevelEstimate m g C α)
    (hbdd : ∃ K : ℝ, ∀ x : M, |g x| ≤ K) :
    ∀ᵐ x ∂μ, Tendsto (fun t : ℕ ↦ finiteTimeLogRate |g (F^[t] x)| t) atTop (𝓝 (0 : EReal)) := by
  obtain ⟨K, hK⟩ := hbdd
  have hlower : ∀ n : ℕ, ∀ᵐ x ∂μ,
      ∀ᶠ t : ℕ in atTop,
        ((-((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) < finiteTimeLogRate |g (F^[t] x)| t := by
    intro n
    have hc : -((n + 1 : ℕ) : ℝ)⁻¹ < 0 :=
      neg_lt_zero.mpr (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
    have hzero := measure_limsup_sublevel_eq_zero hF hdens hg hsub hc
    have hae : ∀ᵐ x ∂μ,
        ¬ (∃ᶠ t : ℕ in atTop,
          finiteTimeLogRate |g (F^[t] x)| t ≤ ((-((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal)) := by
      rw [ae_iff]
      convert hzero using 2
      ext x
      exact not_not
    filter_upwards [hae] with x hx
    exact (not_frequently.mp hx).mono fun _ ht ↦ lt_of_not_ge ht
  rw [← ae_all_iff] at hlower
  let K' : ℝ := max K 1
  have hupper_tendsto : Tendsto (fun t : ℕ ↦ finiteTimeLogRate K' t) atTop (𝓝 (0 : EReal)) :=
    tendsto_finiteTimeLogRate_const_pos (lt_of_lt_of_le zero_lt_one (le_max_right K 1))
  filter_upwards [hlower] with x hx
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · cases a using EReal.rec with
    | top => exact (not_top_lt ha).elim
    | bot => filter_upwards [hx 0] with t ht using (EReal.bot_lt_coe _).trans ht
    | coe r =>
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr (EReal.coe_lt_coe_iff.mp ha))
      have hlt : (r : EReal) < ((-((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) := by
        rw [EReal.coe_lt_coe_iff]
        have : ((n + 1 : ℕ) : ℝ)⁻¹ < -r := by simpa [one_div] using hn
        linarith
      filter_upwards [hx n] with t ht using hlt.trans ht
  · filter_upwards [hupper_tendsto.eventually (isOpen_Iio.mem_nhds hb)] with t ht
    exact lt_of_le_of_lt (finiteTimeLogRate_mono ((hK _).trans (le_max_left K 1))) ht

end BorelCantelliDecay

/-! ### 4. Observable Lyapunov spectrum invariance for diagonal-Jacobian toral maps -/

section DiagonalToralInvariance

private theorem ratio_tendsto_zero_of_finiteTimeLogRate_lt
    {A B : ℕ → ℝ} {lamA : EReal} {r₀ : ℝ}
    (hA0 : ∀ᶠ t : ℕ in atTop, 0 ≤ A t)
    (hB0 : ∀ᶠ t : ℕ in atTop, 0 ≤ B t)
    (hA : Tendsto (fun t : ℕ ↦ finiteTimeLogRate (A t) t) atTop (𝓝 lamA))
    (hB : Tendsto (fun t : ℕ ↦ finiteTimeLogRate (B t) t) atTop (𝓝 (r₀ : EReal)))
    (hlt : lamA < (r₀ : EReal)) :
    Tendsto (fun t : ℕ ↦ A t / B t) atTop (𝓝 0) := by
  have hex : ∃ δ : ℝ, 0 < δ ∧ lamA < ((r₀ - 2 * δ : ℝ) : EReal) := by
    cases lamA using EReal.rec with
    | top => exact (not_top_lt hlt).elim
    | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe _⟩
    | coe rA =>
      have hr : rA < r₀ := EReal.coe_lt_coe_iff.mp hlt
      exact ⟨(r₀ - rA) / 3, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨δ, hδ, hlam_lt⟩ := hex
  have hA_ev : ∀ᶠ t : ℕ in atTop, finiteTimeLogRate (A t) t ≤ ((r₀ - 2 * δ : ℝ) : EReal) :=
    (hA.eventually (isOpen_Iio.mem_nhds hlam_lt)).mono fun _ ht ↦ ht.le
  have hB_ev : ∀ᶠ t : ℕ in atTop, ((r₀ - δ : ℝ) : EReal) ≤ finiteTimeLogRate (B t) t :=
    (hB.eventually (isOpen_Ioi.mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith)))).mono
      fun _ ht ↦ ht.le
  have hexp_zero : Tendsto (fun t : ℕ ↦ Real.exp (-δ * (t : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero ?_ ?_
  · filter_upwards [hA0, hB0] with t htA htB using div_nonneg htA htB
  · filter_upwards [eventually_ge_atTop 1, hA0, hB0, hA_ev, hB_ev] with t ht1 htA htB hAle hBle
    have hA_le := (finiteTimeLogRate_le_coe_iff ht1 htA).mp hAle
    have hB_ge := (coe_le_finiteTimeLogRate_iff ht1 htB).mp hBle
    calc
      A t / B t ≤ Real.exp ((r₀ - 2 * δ) * t) / Real.exp ((r₀ - δ) * t) :=
        div_le_div₀ (Real.exp_nonneg _) hA_le (Real.exp_pos _) hB_ge
      _ = Real.exp (-δ * (t : ℝ)) := by rw [← Real.exp_sub]; congr 1; ring

private theorem linearMap_diagonal_apply {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hdiag : ∀ k j : Fin d, k ≠ j → L (Pi.single j 1) k = 0)
    (v : Fin d → ℝ) (k : Fin d) :
    L v k = L (Pi.single k 1) k * v k := by
  have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · simp [mul_comm]
  · intro j _ hjk; simp [hdiag k j hjk.symm]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private theorem mfderiv_iterate_diagonal {d : ℕ}
    {F : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)}
    (hF : MDifferentiable (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) F)
    (hdiag : ∀ (x : UnitAddTorus (Fin d)) (k j : Fin d), k ≠ j →
      mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) F x (Pi.single j 1) k = 0) :
    ∀ (t : ℕ) (x : UnitAddTorus (Fin d)) (v : Fin d → ℝ) (k : Fin d),
      mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (F^[t]) x v k =
        mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
          (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (F^[t]) x (Pi.single k 1) k * v k := by
  have hiter_diff : ∀ t : ℕ, MDifferentiable (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (F^[t]) := by
    intro t
    induction t with
    | zero => exact mdifferentiable_id
    | succ t ih => rw [Function.iterate_succ']; exact hF.comp ih
  have hdiag_t : ∀ (t : ℕ) (x : UnitAddTorus (Fin d)) (k j : Fin d), k ≠ j →
      mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (F^[t]) x (Pi.single j 1) k = 0 := by
    intro t
    induction t with
    | zero =>
      intro x k j hkj
      change mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) id x (Pi.single j 1) k = 0
      rw [mfderiv_id]
      exact Pi.single_eq_of_ne hkj 1
    | succ t ih =>
      intro x k j hkj
      rw [Function.iterate_succ', mfderiv_comp x (hF (F^[t] x)) (hiter_diff t x)]
      let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
        mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
          (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) F (F^[t] x)
      let w : Fin d → ℝ :=
        mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
          (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (F^[t]) x (Pi.single j 1)
      change L w k = 0
      have hwk : w k = 0 := ih x k j hkj
      rw [linearMap_diagonal_apply L (hdiag (F^[t] x)) w k, hwk, mul_zero]
  intro t x v k
  exact linearMap_diagonal_apply _ (hdiag_t t x) v k

private theorem continuous_partial_mfderiv_torus {d : ℕ}
    {ψ : UnitAddTorus (Fin d) → ℝ}
    (hψ : ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) 1 ψ)
    (i : Fin d) :
    Continuous (fun x : UnitAddTorus (Fin d) ↦
      (mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ x (Pi.single i 1) : ℝ)) := by
  let g : UnitAddTorus (Fin d) → ℝ :=
    fun x ↦ mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ x (Pi.single i 1)
  have hcomp_diff : ContDiff ℝ 1 (ψ ∘ UnitAddTorus.ofEuclidean d) :=
    (UnitAddTorus.contMDiff_iff_contDiff_comp_ofEuclidean (k := 1)).mp hψ
  let e_i : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm (Pi.single i 1)
  have hg_comp : g ∘ UnitAddTorus.ofEuclidean d =
      fun y : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (ψ ∘ UnitAddTorus.ofEuclidean d) y e_i := by
    ext y
    have hψ_at := (hψ.mdifferentiable one_ne_zero) (UnitAddTorus.ofEuclidean d y)
    have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ)
        (ψ ∘ UnitAddTorus.ofEuclidean d) y
        ((mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ
          (UnitAddTorus.ofEuclidean d y)).comp
          (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap) :=
      hψ_at.hasMFDerivAt.comp y (UnitAddTorus.hasMFDerivAt_ofEuclidean y)
    have h2 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ)
        (ψ ∘ UnitAddTorus.ofEuclidean d) y
        (fderiv ℝ (ψ ∘ UnitAddTorus.ofEuclidean d) y) :=
      (hcomp_diff.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.hasMFDerivAt
    have heq := h1.mfderiv.symm.trans h2.mfderiv
    have heval := DFunLike.congr_fun heq e_i
    change mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ
        (UnitAddTorus.ofEuclidean d y) ((EuclideanSpace.equiv (Fin d) ℝ) e_i) =
      fderiv ℝ (ψ ∘ UnitAddTorus.ofEuclidean d) y e_i at heval
    rwa [show (EuclideanSpace.equiv (Fin d) ℝ) e_i = Pi.single i 1 from
      (EuclideanSpace.equiv (Fin d) ℝ).apply_symm_apply _] at heval
  have hcont_comp : Continuous (g ∘ UnitAddTorus.ofEuclidean d) := by
    rw [hg_comp]
    exact (hcomp_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hquot : Topology.IsQuotientMap (UnitAddTorus.ofEuclidean d) :=
    (UnitAddTorus.isLocalDiffeomorph_ofEuclidean (n := d) 1).isOpenMap.isQuotientMap
      (UnitAddTorus.continuous_ofEuclidean d) (UnitAddTorus.surjective_ofEuclidean d)
  exact hquot.continuous_iff.mpr hcont_comp

private theorem sup_active_eq_max {d : ℕ} {v : Fin d → ℝ} {lam : Fin d → EReal}
    {i₀ : Fin d} (hi₀ : v i₀ ≠ 0) (hmax : ∀ j : Fin d, v j ≠ 0 → lam j ≤ lam i₀) :
    (⨆ (i : Fin d) (_ : v i ≠ 0), lam i) = lam i₀ :=
  le_antisymm (iSup₂_le hmax) (le_iSup₂_of_le i₀ hi₀ le_rfl)

private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ ↦ ∑ i ∈ s, f i t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using hsum

/-- **Observable Lyapunov spectrum invariance for diagonal-Jacobian `C¹` toral maps**:
if `F` is a `C¹` self-map of `UnitAddTorus (Fin d)` with diagonal Jacobian, `μ` is an
`F`-invariant measure with bounded density relative to Haar `volume`, `ψ` is a `C¹` observable
whose partial derivatives satisfy power-law sublevel estimates, and `F` has a simple
non-`⊤` coordinate Lyapunov spectrum `lam` `μ`-a.e., then for `μ`-a.e. `x` and every nonzero
tangent vector `v`, both the extended Lyapunov exponent and the observable Lyapunov exponent along
`ψ` exist and equal `⨆ i ∈ {i | v i ≠ 0}, lam x i`. -/
theorem ae_observableLyapunov_eq_of_diagonalJacobian
    {d : ℕ}
    {F : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)}
    {ψ : UnitAddTorus (Fin d) → ℝ}
    {μ : Measure (UnitAddTorus (Fin d))}
    {C α : Fin d → ℝ}
    {lam : UnitAddTorus (Fin d) → Fin d → EReal}
    (hF_diff : ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 1 F)
    (hψ_diff : ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) 1 ψ)
    (hF_mp : MeasurePreserving F μ μ)
    (hμ_dens : HasBoundedDensity μ volume)
    (hF_diag : ∀ (x : UnitAddTorus (Fin d)) (k j : Fin d), k ≠ j →
      mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) F x (Pi.single j 1) k = 0)
    (hψ_sub : ∀ i : Fin d,
      HasSublevelEstimate volume
        (fun x : UnitAddTorus (Fin d) ↦
          (mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ x (Pi.single i 1) : ℝ))
        (C i) (α i))
    (hlam : ∀ᵐ x ∂μ,
      (∀ i : Fin d, lam x i ≠ ⊤) ∧
      (∀ i j : Fin d, i ≠ j → lam x i ≠ lam x j) ∧
      (∀ i : Fin d,
        Tendsto (fun t : ℕ ↦
          finiteTimeLogRate
            |mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
              (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (F^[t]) x (Pi.single i 1) i| t)
          atTop (𝓝 (lam x i)))) :
    let _ := UnitAddTorus.flatRiemannianBundle d
    ∀ᵐ x ∂μ, ∀ v : TangentSpace (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) x, v ≠ 0 →
      HasExtendedLyapunovExponentAt (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) F x v
        (⨆ (i : Fin d) (_ : (v : Fin d → ℝ) i ≠ 0), lam x i) ∧
      HasObservableLyapunovExponentAt (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) F ψ x v
        (⨆ (i : Fin d) (_ : (v : Fin d → ℝ) i ≠ 0), lam x i) := by
  classical
  let _ := UnitAddTorus.flatRiemannianBundle d
  have hF_mdiff := hF_diff.mdifferentiable one_ne_zero
  have hψ_mdiff := hψ_diff.mdifferentiable one_ne_zero
  have hiter_mdiff : ∀ t : ℕ, MDifferentiable (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (F^[t]) := by
    intro t
    induction t with
    | zero => exact mdifferentiable_id
    | succ t ih => rw [Function.iterate_succ']; exact hF_mdiff.comp ih
  have hdiag_iter := mfderiv_iterate_diagonal hF_mdiff hF_diag
  let g : Fin d → UnitAddTorus (Fin d) → ℝ :=
    fun i x ↦ mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ x (Pi.single i 1)
  have hg_zero : ∀ᵐ x ∂μ, ∀ i : Fin d,
      Tendsto (fun t : ℕ ↦ finiteTimeLogRate |g i (F^[t] x)| t) atTop (𝓝 (0 : EReal)) := by
    rw [ae_all_iff]
    intro i
    have hcont := continuous_partial_mfderiv_torus hψ_diff i
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact ae_tendsto_finiteTimeLogRate_zero_of_sublevel hF_mp hμ_dens hcont.measurable
      (hψ_sub i) ⟨K, fun x ↦ by
        have hKx : ‖g i x‖ ≤ K := hK x (Set.mem_univ x)
        rwa [Real.norm_eq_abs] at hKx⟩
  filter_upwards [hlam, hg_zero] with x ⟨hnot_top, hdist, hcoord⟩ hxg
  intro v hv
  let v' : Fin d → ℝ := v
  have hv' : v' ≠ 0 := hv
  let a : ℕ → Fin d → ℝ := fun t i ↦
    mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (F^[t]) x (Pi.single i 1) i
  have hnorm_eq : ∀ t : ℕ,
      ‖mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (F^[t]) x v‖ =
        Real.sqrt (∑ i : Fin d, (a t i * v' i) ^ 2) := fun t ↦ by
    have hsq : ‖mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (F^[t]) x v‖ ^ 2 =
        ∑ i : Fin d, (a t i * v' i) ^ 2 := by
      rw [UnitAddTorus.norm_sq_flatTorus (F^[t] x)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hdiag_iter t x v' i]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hobs_eq : ∀ t : ℕ,
      (mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) (ψ ∘ F^[t]) x v : ℝ) =
        ∑ i : Fin d, g i (F^[t] x) * a t i * v' i := fun t ↦ by
    rw [mfderiv_comp x (hψ_mdiff (F^[t] x)) (hiter_mdiff t x)]
    let w : Fin d → ℝ :=
      mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (F^[t]) x v
    have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    let L : (Fin d → ℝ) →L[ℝ] ℝ :=
      mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ (F^[t] x)
    change L w = _
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hwi : w i = a t i * v' i := hdiag_iter t x v' i
    have hLi : L (Pi.single i 1) = g i (F^[t] x) := rfl
    rw [map_smul, smul_eq_mul, hwi, hLi]
    ring
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦ v' i ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hv'
    ext i
    have hi : i ∉ S := by simp [h]
    simpa [S] using hi
  obtain ⟨i₀, hi₀S, hi₀max⟩ := Finset.exists_max_image S (lam x) hS_ne
  have hi₀ : v' i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  have hv_zero_of_notMem : ∀ j : Fin d, j ∉ S → v' j = 0 := fun j hj ↦ by
    by_contra hnz
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnz⟩)
  rw [sup_active_eq_max hi₀ fun j hj ↦ hi₀max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)]
  have hterm_rate : ∀ i ∈ S,
      Tendsto (fun t : ℕ ↦ finiteTimeLogRate |a t i * v' i| t) atTop (𝓝 (lam x i)) := by
    intro i hi
    have hvi : 0 < |v' i| := abs_pos.mpr (Finset.mem_filter.mp hi).2
    simpa [abs_mul] using tendsto_finiteTimeLogRate_mul (hnot_top i) (EReal.coe_ne_top 0)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hcoord i) (tendsto_finiteTimeLogRate_const_pos hvi)
  have hw_rate : ∀ i ∈ S,
      Tendsto (fun t : ℕ ↦ finiteTimeLogRate |g i (F^[t] x) * a t i * v' i| t)
        atTop (𝓝 (lam x i)) := fun i hi ↦ by
    simpa [abs_mul, mul_assoc] using tendsto_finiteTimeLogRate_mul (EReal.coe_ne_top 0) (hnot_top i)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hxg i) (hterm_rate i hi)
  cases hlam0 : lam x i₀ using EReal.rec with
  | top => exact (hnot_top i₀ hlam0).elim
  | bot =>
    have hv_zero : ∀ j : Fin d, j ≠ i₀ → v' j = 0 := fun j hne ↦ by
      refine hv_zero_of_notMem j fun hjS ↦ ?_
      have hne_bot : lam x j ≠ ⊥ := hlam0 ▸ hdist j i₀ hne
      exact hne_bot (le_bot_iff.mp (hlam0 ▸ hi₀max j hjS))
    constructor
    · rw [hasExtendedLyapunovExponentAt_iff]
      refine (hlam0 ▸ hterm_rate i₀ hi₀S).congr fun t ↦ ?_
      rw [hnorm_eq t, Finset.sum_eq_single i₀]
      · rw [Real.sqrt_sq_eq_abs]
      · intro j _ hne; rw [hv_zero j hne, mul_zero, zero_pow two_ne_zero]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    · rw [hasObservableLyapunovExponentAt_iff]
      refine (hlam0 ▸ hw_rate i₀ hi₀S).congr fun t ↦ ?_
      rw [hobs_eq t, Finset.sum_eq_single i₀]
      · intro j _ hne; rw [hv_zero j hne, mul_zero]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
  | coe r₀ =>
    have hlt_other : ∀ j ∈ S.erase i₀, lam x j < (r₀ : EReal) := fun j hj ↦
      lt_of_le_of_ne (hlam0 ▸ hi₀max j (Finset.mem_erase.mp hj).2)
        (hlam0 ▸ hdist j i₀ (Finset.mem_erase.mp hj).1)
    constructor
    · rw [hasExtendedLyapunovExponentAt_iff]
      have hmain : Tendsto (fun t : ℕ ↦ finiteTimeLogRate |a t i₀ * v' i₀| t)
          atTop (𝓝 (r₀ : EReal)) := hlam0 ▸ hterm_rate i₀ hi₀S
      have hratio : ∀ j ∈ S.erase i₀,
          Tendsto (fun t : ℕ ↦ (|a t j * v' j| / |a t i₀ * v' i₀|) ^ 2) atTop (𝓝 0) :=
        fun j hj ↦ by
          simpa using (ratio_tendsto_zero_of_finiteTimeLogRate_lt
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (hterm_rate j (Finset.mem_erase.mp hj).2) hmain (hlt_other j hj)).pow 2
      have hfac : Tendsto (fun t : ℕ ↦
          Real.sqrt (1 + ∑ j ∈ S.erase i₀, (|a t j * v' j| / |a t i₀ * v' i₀|) ^ 2))
          atTop (𝓝 1) := by
        have hsum : Tendsto (fun t : ℕ ↦
            ∑ j ∈ S.erase i₀, (|a t j * v' j| / |a t i₀ * v' i₀|) ^ 2) atTop (𝓝 0) :=
          tendsto_finset_sum_zero (S.erase i₀) hratio
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hsum).sqrt
      have hprod := tendsto_finiteTimeLogRate_mul (EReal.coe_ne_top r₀) (EReal.coe_ne_top 0)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
        hmain (tendsto_finiteTimeLogRate_zero_of_tendsto_pos zero_lt_one hfac)
      rw [EReal.coe_zero, add_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [(tendsto_finiteTimeLogRate_coe_iff.mp hmain).1] with t ht
      congr 1
      rw [hnorm_eq t]
      have hsum_S : (∑ i : Fin d, (a t i * v' i) ^ 2) = ∑ i ∈ S, (a t i * v' i) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro j _ hjS; simp [hv_zero_of_notMem j hjS]
      rw [hsum_S, ← Finset.add_sum_erase S _ hi₀S]
      have hfactor :
          (a t i₀ * v' i₀) ^ 2 + ∑ j ∈ S.erase i₀, (a t j * v' j) ^ 2 =
            |a t i₀ * v' i₀| ^ 2 *
              (1 + ∑ j ∈ S.erase i₀, (|a t j * v' j| / |a t i₀ * v' i₀|) ^ 2) := by
        rw [mul_add, mul_one, Finset.mul_sum, sq_abs]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [div_pow, sq_abs, sq_abs, mul_div_cancel₀ _ (pow_ne_zero 2 (abs_pos.mp ht))]
      rw [hfactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
    · rw [hasObservableLyapunovExponentAt_iff]
      let w : ℕ → Fin d → ℝ := fun t i ↦ g i (F^[t] x) * a t i * v' i
      have hmain : Tendsto (fun t : ℕ ↦ finiteTimeLogRate |w t i₀| t)
          atTop (𝓝 (r₀ : EReal)) := hlam0 ▸ hw_rate i₀ hi₀S
      have hratio : ∀ j ∈ S.erase i₀, Tendsto (fun t : ℕ ↦ w t j / w t i₀) atTop (𝓝 0) :=
        fun j hj ↦ by
          have h := ratio_tendsto_zero_of_finiteTimeLogRate_lt
            (Eventually.of_forall fun t ↦ abs_nonneg (w t j))
            (Eventually.of_forall fun t ↦ abs_nonneg (w t i₀))
            (hw_rate j (Finset.mem_erase.mp hj).2) hmain (hlt_other j hj)
          rw [tendsto_zero_iff_norm_tendsto_zero]
          simpa only [Real.norm_eq_abs, abs_div] using h
      have hfac : Tendsto (fun t : ℕ ↦ |1 + ∑ j ∈ S.erase i₀, w t j / w t i₀|) atTop (𝓝 1) := by
        have hsum : Tendsto (fun t : ℕ ↦ ∑ j ∈ S.erase i₀, w t j / w t i₀) atTop (𝓝 0) :=
          tendsto_finset_sum_zero (S.erase i₀) hratio
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hsum).abs
      have hprod := tendsto_finiteTimeLogRate_mul (EReal.coe_ne_top r₀) (EReal.coe_ne_top 0)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hmain (tendsto_finiteTimeLogRate_zero_of_tendsto_pos zero_lt_one hfac)
      rw [EReal.coe_zero, add_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [(tendsto_finiteTimeLogRate_coe_iff.mp hmain).1] with t ht
      congr 1
      rw [hobs_eq t]
      have hsum_S : (∑ i : Fin d, w t i) = ∑ i ∈ S, w t i := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro j _ hjS; simp [w, hv_zero_of_notMem j hjS]
      rw [hsum_S, ← Finset.add_sum_erase S _ hi₀S]
      have hfactor :
          w t i₀ + ∑ j ∈ S.erase i₀, w t j =
            w t i₀ * (1 + ∑ j ∈ S.erase i₀, w t j / w t i₀) := by
        rw [mul_add, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ (mul_div_cancel₀ _ (abs_pos.mp ht)).symm
      rw [hfactor, abs_mul (w t i₀)]

/-- Equivalence corollary of `Dynamics.ae_observableLyapunov_eq_of_diagonalJacobian`: for
`μ`-almost every `x` and every nonzero tangent vector `v`, the extended and observable Lyapunov
exponents agree for all `chi : EReal`. -/
theorem ae_observableLyapunov_iff_of_diagonalJacobian
    {d : ℕ}
    {F : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)}
    {ψ : UnitAddTorus (Fin d) → ℝ}
    {μ : Measure (UnitAddTorus (Fin d))}
    {C α : Fin d → ℝ}
    {lam : UnitAddTorus (Fin d) → Fin d → EReal}
    (hF_diff : ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 1 F)
    (hψ_diff : ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) 1 ψ)
    (hF_mp : MeasurePreserving F μ μ)
    (hμ_dens : HasBoundedDensity μ volume)
    (hF_diag : ∀ (x : UnitAddTorus (Fin d)) (k j : Fin d), k ≠ j →
      mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) F x (Pi.single j 1) k = 0)
    (hψ_sub : ∀ i : Fin d,
      HasSublevelEstimate volume
        (fun x : UnitAddTorus (Fin d) ↦
          (mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ x (Pi.single i 1) : ℝ))
        (C i) (α i))
    (hlam : ∀ᵐ x ∂μ,
      (∀ i : Fin d, lam x i ≠ ⊤) ∧
      (∀ i j : Fin d, i ≠ j → lam x i ≠ lam x j) ∧
      (∀ i : Fin d,
        Tendsto (fun t : ℕ ↦
          finiteTimeLogRate
            |mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
              (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (F^[t]) x (Pi.single i 1) i| t)
          atTop (𝓝 (lam x i)))) :
    let _ := UnitAddTorus.flatRiemannianBundle d
    ∀ᵐ x ∂μ, ∀ v : TangentSpace (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) x, v ≠ 0 →
      ∀ chi : EReal,
        HasExtendedLyapunovExponentAt (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) F x v chi ↔
        HasObservableLyapunovExponentAt (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) F ψ x v chi := by
  let _ := UnitAddTorus.flatRiemannianBundle d
  filter_upwards [ae_observableLyapunov_eq_of_diagonalJacobian
    hF_diff hψ_diff hF_mp hμ_dens hF_diag hψ_sub hlam] with x hx
  intro v hv chi
  obtain ⟨hext, hobs⟩ := hx v hv
  exact ⟨fun h ↦ h.unique hext ▸ hobs, fun h ↦ h.unique hobs ▸ hext⟩

end DiagonalToralInvariance

/-! ### 5. Non-vacuity witness on the 2-torus -/

section Witness

private theorem volume_abs_sin_two_pi_le (s : ℝ) (hs : 0 < s) :
    volume {t : ℝ | t ∈ Set.Ioc (0 : ℝ) 1 ∧ |Real.sin (2 * Real.pi * t)| ≤ s} ≤
      ENNReal.ofReal s := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 4 → |Real.sin (2 * Real.pi * u)| ≤ s → u ≤ s / 4 := by
    intro u hu0 hu1 hsin
    have hge := Real.mul_le_sin (by nlinarith : 0 ≤ 2 * Real.pi * u)
      (by nlinarith : 2 * Real.pi * u ≤ Real.pi / 2)
    have hnonneg : 0 ≤ Real.sin (2 * Real.pi * u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
    rw [abs_of_nonneg hnonneg] at hsin
    have h4 : 2 / Real.pi * (2 * Real.pi * u) = 4 * u := by field_simp; ring
    linarith
  have hsub :
      {t : ℝ | t ∈ Set.Ioc (0 : ℝ) 1 ∧ |Real.sin (2 * Real.pi * t)| ≤ s} ⊆
        Set.Icc 0 (s / 4) ∪ Set.Icc (1 / 2 - s / 4) (1 / 2 + s / 4) ∪ Set.Icc (1 - s / 4) 1 := by
    intro t ⟨⟨ht0, ht1⟩, hsin⟩
    by_cases h1 : t ≤ 1 / 4
    · exact Or.inl (Or.inl ⟨ht0.le, hq t ht0.le h1 hsin⟩)
    · by_cases h2 : t ≤ 1 / 2
      · have heq : Real.sin (2 * Real.pi * (1 / 2 - t)) = Real.sin (2 * Real.pi * t) := by
          rw [show 2 * Real.pi * (1 / 2 - t) = Real.pi - 2 * Real.pi * t by ring, Real.sin_pi_sub]
        have := hq (1 / 2 - t) (by linarith) (by linarith) (by rwa [heq])
        exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
      · by_cases h3 : t ≤ 3 / 4
        · have heq : Real.sin (2 * Real.pi * (t - 1 / 2)) = -Real.sin (2 * Real.pi * t) := by
            rw [show 2 * Real.pi * t = 2 * Real.pi * (t - 1 / 2) + Real.pi by ring,
              Real.sin_add_pi, neg_neg]
          have := hq (t - 1 / 2) (by linarith) (by linarith) (by rwa [heq, abs_neg])
          exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
        · have heq : Real.sin (2 * Real.pi * (1 - t)) = -Real.sin (2 * Real.pi * t) := by
            rw [show 2 * Real.pi * (1 - t) = 2 * Real.pi - 2 * Real.pi * t by ring,
              Real.sin_two_pi_sub]
          have := hq (1 - t) (by linarith) (by linarith) (by rwa [heq, abs_neg])
          exact Or.inr ⟨by linarith, ht1⟩
  calc
    volume {t : ℝ | t ∈ Set.Ioc (0 : ℝ) 1 ∧ |Real.sin (2 * Real.pi * t)| ≤ s}
        ≤ volume (Set.Icc 0 (s / 4) ∪ Set.Icc (1 / 2 - s / 4) (1 / 2 + s / 4) ∪
            Set.Icc (1 - s / 4) 1) := measure_mono hsub
    _ ≤ volume (Set.Icc 0 (s / 4)) + volume (Set.Icc (1 / 2 - s / 4) (1 / 2 + s / 4)) +
          volume (Set.Icc (1 - s / 4) 1) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = ENNReal.ofReal (s / 4 - 0) +
          ENNReal.ofReal ((1 / 2 + s / 4) - (1 / 2 - s / 4)) +
          ENNReal.ofReal (1 - (1 - s / 4)) := by simp [Real.volume_Icc]
    _ = ENNReal.ofReal s := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith),
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring

private theorem contMDiff_and_mfderiv_matrixEndomorphism {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 1 (UnitAddTorus.matrixEndomorphism A) ∧
    ∀ (x : UnitAddTorus (Fin d)) (v : Fin d → ℝ),
      mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus.matrixEndomorphism A) x v =
        (A.map (Int.castRingHom ℝ)) *ᵥ v := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    (Matrix.toLin' (A.map (Int.castRingHom ℝ))).toContinuousLinearMap
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let L_euc : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (e.symm.toContinuousLinearMap.comp L).comp e.toContinuousLinearMap
  have hcomm :
      (UnitAddTorus.matrixEndomorphism A) ∘ UnitAddTorus.ofEuclidean d =
        UnitAddTorus.ofEuclidean d ∘ L_euc := by
    ext y i
    simp only [Function.comp_apply, UnitAddTorus.ofEuclidean_def,
      UnitAddTorus.matrixEndomorphism_coe]
    rfl
  have hcomp_mdiff :
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 1
        ((UnitAddTorus.matrixEndomorphism A) ∘ UnitAddTorus.ofEuclidean d) := by
    rw [hcomm]
    exact (UnitAddTorus.contMDiff_ofEuclidean 1).comp L_euc.contDiff.contMDiff
  have hF_mdiff : ContMDiff (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) 1 (UnitAddTorus.matrixEndomorphism A) :=
    ((UnitAddTorus.isLocalDiffeomorph_ofEuclidean (n := d) 1).contMDiff_comp_iff
      (UnitAddTorus.surjective_ofEuclidean d) le_rfl).mp hcomp_mdiff
  refine ⟨hF_mdiff, fun x v ↦ ?_⟩
  obtain ⟨y, rfl⟩ := UnitAddTorus.surjective_ofEuclidean d x
  have hF_at := (hF_mdiff.mdifferentiable one_ne_zero) (UnitAddTorus.ofEuclidean d y)
  have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      ((UnitAddTorus.matrixEndomorphism A) ∘ UnitAddTorus.ofEuclidean d) y
      ((mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus.matrixEndomorphism A)
        (UnitAddTorus.ofEuclidean d y)).comp e.toContinuousLinearMap) :=
    hF_at.hasMFDerivAt.comp y (UnitAddTorus.hasMFDerivAt_ofEuclidean y)
  have h2 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (UnitAddTorus.ofEuclidean d ∘ L_euc) y (e.toContinuousLinearMap.comp L_euc) :=
    (UnitAddTorus.hasMFDerivAt_ofEuclidean (L_euc y)).comp y L_euc.hasFDerivAt.hasMFDerivAt
  rw [hcomm] at h1
  have heval := DFunLike.congr_fun (h1.mfderiv.symm.trans h2.mfderiv) (e.symm v)
  change mfderiv (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin d ↦ 𝓘(ℝ)) (UnitAddTorus.matrixEndomorphism A)
      (UnitAddTorus.ofEuclidean d y) (e (e.symm v)) =
    e (e.symm (L (e (e.symm v)))) at heval
  rw [e.apply_symm_apply, e.apply_symm_apply] at heval
  simpa only [L, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using heval

/-- **Non-vacuity witness**: on the 2-torus `UnitAddTorus (Fin 2)` with the expanding diagonal
endomorphism `(x₁, x₂) ↦ (2 x₁, 3 x₂)`, Haar `volume`, and smooth observable
`ψ(x₁, x₂) = cos(2π x₁) + cos(2π x₂)`, every hypothesis of
`Dynamics.ae_observableLyapunov_eq_of_diagonalJacobian` holds, and for `volume`-a.e. `x` and every
nonzero `v : Fin 2 → ℝ`, both the extended and observable Lyapunov exponents equal
`⨆ i ∈ {i | v i ≠ 0}, if i = 0 then (Real.log 2 : EReal) else (Real.log 3 : EReal)`. -/
theorem witness_diagonalToralMap_observableLyapunov :
    let _ := UnitAddTorus.flatRiemannianBundle 2
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 0], ![0, 3]]
    let F : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2) := UnitAddTorus.matrixEndomorphism A
    let ψ : UnitAddTorus (Fin 2) → ℝ :=
      fun x ↦ (fourier (T := (1 : ℝ)) (1 : ℤ) (x 0)).re + (fourier (T := (1 : ℝ)) (1 : ℤ) (x 1)).re
    let lam : Fin 2 → EReal := fun i ↦ if i = 0 then (Real.log 2 : EReal) else (Real.log 3 : EReal)
    Nontrivial (UnitAddTorus (Fin 2)) ∧
    MeasurePreserving F (volume : Measure (UnitAddTorus (Fin 2))) volume ∧
    ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 2))),
      ∀ v : TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x, v ≠ 0 →
        HasExtendedLyapunovExponentAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) F x v
          (⨆ (i : Fin 2) (_ : (v : Fin 2 → ℝ) i ≠ 0), lam i) ∧
        HasObservableLyapunovExponentAt (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) F ψ x v
          (⨆ (i : Fin 2) (_ : (v : Fin 2 → ℝ) i ≠ 0), lam i) := by
  let _ := UnitAddTorus.flatRiemannianBundle 2
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 0], ![0, 3]]
  let F : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2) := UnitAddTorus.matrixEndomorphism A
  let ψ : UnitAddTorus (Fin 2) → ℝ :=
    fun x ↦ (fourier (T := (1 : ℝ)) (1 : ℤ) (x 0)).re + (fourier (T := (1 : ℝ)) (1 : ℤ) (x 1)).re
  let lam : Fin 2 → EReal := fun i ↦ if i = 0 then (Real.log 2 : EReal) else (Real.log 3 : EReal)
  have hF_mp : MeasurePreserving F (volume : Measure (UnitAddTorus (Fin 2))) volume :=
    UnitAddTorus.measurePreserving_matrixEndomorphism (by decide : A.det ≠ 0)
  have hnt : Nontrivial (UnitAddTorus (Fin 2)) := by
    refine ⟨⟨0, fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle), fun h ↦ ?_⟩⟩
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congr_fun h 0).symm
    have hk' : (k : ℝ) = 1 / 2 := by simpa using hk
    have hlt1 : k < 1 := by exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith)
    have hgt0 : 0 < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
    omega
  obtain ⟨hF_diff, hF_mf⟩ := contMDiff_and_mfderiv_matrixEndomorphism A
  have hF_diag : ∀ (x : UnitAddTorus (Fin 2)) (k j : Fin 2), k ≠ j →
      mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) F x (Pi.single j 1) k = 0 := by
    intro x k j hkj
    rw [hF_mf]
    fin_cases k <;> fin_cases j <;> simp_all [A, Matrix.mulVec, dotProduct]
  have hψ_comp :
      ψ ∘ UnitAddTorus.ofEuclidean 2 =
        fun y : EuclideanSpace ℝ (Fin 2) ↦
          Real.cos (2 * Real.pi * y.ofLp 0) + Real.cos (2 * Real.pi * y.ofLp 1) := by
    ext y
    simp only [Function.comp_apply, ψ, UnitAddTorus.ofEuclidean_apply, fourier_coe_apply]
    have hre : ∀ t : ℝ, (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑t / ↑(1 : ℝ))).re =
        Real.cos (2 * Real.pi * t) := fun t ↦ by
      have : (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑t / ↑(1 : ℝ) : ℂ) =
          ↑(2 * Real.pi * t) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_re]
    rw [hre, hre]
  let proj : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) k).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hψ_diff : ContMDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 𝓘(ℝ) 1 ψ := by
    rw [UnitAddTorus.contMDiff_iff_contDiff_comp_ofEuclidean, hψ_comp]
    exact (Real.contDiff_cos.comp (contDiff_const.mul (proj 0).contDiff)).add
      (Real.contDiff_cos.comp (contDiff_const.mul (proj 1).contDiff))
  have hψ_partial : ∀ (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      (mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ
        (UnitAddTorus.ofEuclidean 2 y) (Pi.single i 1) : ℝ) =
        -(2 * Real.pi * Real.sin (2 * Real.pi * y.ofLp i)) := by
    intro i y
    have hcomp_at : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ)
        (ψ ∘ UnitAddTorus.ofEuclidean 2) y
        ((mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ
          (UnitAddTorus.ofEuclidean 2 y)).comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap) :=
      ((hψ_diff.mdifferentiable one_ne_zero) _).hasMFDerivAt.comp y
        (UnitAddTorus.hasMFDerivAt_ofEuclidean y)
    have hd : ∀ k : Fin 2, HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * Real.pi * z.ofLp k))
        ((-Real.sin (2 * Real.pi * y.ofLp k)) • ((2 * Real.pi) • proj k)) y := fun k ↦ by
      have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * Real.pi * z.ofLp k)
          ((2 * Real.pi) • proj k) y := (proj k).hasFDerivAt.const_mul (2 * Real.pi)
      exact (Real.hasDerivAt_cos (2 * Real.pi * y.ofLp k)).comp_hasFDerivAt y hlin
    have hdsum : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ)
        (ψ ∘ UnitAddTorus.ofEuclidean 2) y
        (((-Real.sin (2 * Real.pi * y.ofLp 0)) • ((2 * Real.pi) • proj 0)) +
          ((-Real.sin (2 * Real.pi * y.ofLp 1)) • ((2 * Real.pi) • proj 1))) := by
      rw [hψ_comp]
      exact ((hd 0).add (hd 1)).hasMFDerivAt
    have heval := DFunLike.congr_fun (hcomp_at.mfderiv.symm.trans hdsum.mfderiv)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm (Pi.single i 1))
    have h1_val :
        ((mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ
            (UnitAddTorus.ofEuclidean 2 y)).comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm (Pi.single i 1)) =
        (mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ
          (UnitAddTorus.ofEuclidean 2 y) (Pi.single i 1) : ℝ) :=
      congrArg
        (mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ (UnitAddTorus.ofEuclidean 2 y))
        ((EuclideanSpace.equiv (Fin 2) ℝ).apply_symm_apply (Pi.single i 1))
    have hproj_eval : ∀ k : Fin 2,
        proj k ((EuclideanSpace.equiv (Fin 2) ℝ).symm (Pi.single i 1)) =
          (Pi.single i (1 : ℝ) : Fin 2 → ℝ) k := fun k ↦
      congr_fun ((EuclideanSpace.equiv (Fin 2) ℝ).apply_symm_apply (Pi.single i 1)) k
    have h2_val :
        (((-Real.sin (2 * Real.pi * y.ofLp 0)) • ((2 * Real.pi) • proj 0)) +
          ((-Real.sin (2 * Real.pi * y.ofLp 1)) • ((2 * Real.pi) • proj 1)))
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm (Pi.single i 1)) =
        (-Real.sin (2 * Real.pi * y.ofLp 0)) *
            (2 * Real.pi * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 0) +
          (-Real.sin (2 * Real.pi * y.ofLp 1)) *
            (2 * Real.pi * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 1) := by
      simp only [add_apply, smul_apply, smul_eq_mul, hproj_eval]
    have hcomb :
        (mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ
          (UnitAddTorus.ofEuclidean 2 y) (Pi.single i 1) : ℝ) =
        (-Real.sin (2 * Real.pi * y.ofLp 0)) *
            (2 * Real.pi * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 0) +
          (-Real.sin (2 * Real.pi * y.ofLp 1)) *
            (2 * Real.pi * (Pi.single i (1 : ℝ) : Fin 2 → ℝ) 1) :=
      h1_val.symm.trans (heval.trans h2_val)
    fin_cases i
    · rw [Fin.zero_eta, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hcomb
      simpa only [Fin.zero_eta, mul_one, mul_zero, add_zero, neg_mul,
        mul_comm (Real.sin _)] using hcomb
    · rw [Fin.mk_one, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at hcomb
      simpa only [Fin.mk_one, mul_one, mul_zero, zero_add, neg_mul,
        mul_comm (Real.sin _)] using hcomb
  have hψ_sub : ∀ i : Fin 2,
      HasSublevelEstimate volume
        (fun x : UnitAddTorus (Fin 2) ↦
          (mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ x (Pi.single i 1) : ℝ))
        (2 * Real.pi)⁻¹ 1 := by
    intro i
    refine ⟨inv_pos.mpr (by positivity), zero_lt_one, fun r hr ↦ ?_⟩
    rw [Real.rpow_one]
    let Q : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) 1
    let mkT : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun t j ↦ (t j : UnitAddCircle)
    have hmp_mk : MeasurePreserving mkT ((volume : Measure (Fin 2 → ℝ)).restrict Q) volume := by
      have hrest : (volume : Measure (Fin 2 → ℝ)).restrict Q =
          Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1) := by
        rw [← Measure.restrict_pi_pi]; rfl
      rw [hrest]
      exact measurePreserving_pi _ _ fun _ ↦ by simpa using UnitAddCircle.measurePreserving_mk 0
    let S_torus : Set (UnitAddTorus (Fin 2)) :=
      {x | (|(mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ x
        (Pi.single i 1) : ℝ)| : ℝ) ≤ r}
    have hmeas_S : MeasurableSet S_torus :=
      measurableSet_le (continuous_abs.measurable.comp
        (continuous_partial_mfderiv_torus hψ_diff i).measurable) measurable_const
    let B : Set (Fin 2 → ℝ) := Set.univ.pi fun j ↦
      if j = i then
        {t : ℝ | t ∈ Set.Ioc (0 : ℝ) 1 ∧ |Real.sin (2 * Real.pi * t)| ≤ (2 * Real.pi)⁻¹ * r}
      else Set.Ioc (0 : ℝ) 1
    have hsub_box : mkT ⁻¹' S_torus ∩ Q ⊆ B := by
      rintro y ⟨hyS, hyQ⟩ j _
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        refine ⟨hyQ j (Set.mem_univ j), ?_⟩
        have hmk :
            mkT y = UnitAddTorus.ofEuclidean 2 ((EuclideanSpace.equiv (Fin 2) ℝ).symm y) := by
          ext k
          simp [mkT, UnitAddTorus.ofEuclidean_apply]
        have hyS' : (|(mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 𝓘(ℝ) ψ
            (UnitAddTorus.ofEuclidean 2 ((EuclideanSpace.equiv (Fin 2) ℝ).symm y))
            (Pi.single j 1) : ℝ)| : ℝ) ≤ r := hmk ▸ hyS
        rw [hψ_partial j] at hyS'
        have hpi_pos : 0 < 2 * Real.pi := by positivity
        have habs : 2 * Real.pi * |Real.sin (2 * Real.pi * y j)| ≤ r := by
          simpa [abs_neg, abs_mul, abs_of_pos hpi_pos] using hyS'
        rwa [inv_mul_eq_div, le_div_iff₀' hpi_pos]
      · simpa [B, hji] using hyQ j (Set.mem_univ j)
    change volume S_torus ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * r)
    calc
      volume S_torus = ((volume : Measure (Fin 2 → ℝ)).restrict Q) (mkT ⁻¹' S_torus) :=
        (hmp_mk.measure_preimage hmeas_S.nullMeasurableSet).symm
      _ = volume (mkT ⁻¹' S_torus ∩ Q) :=
        Measure.restrict_apply (hmeas_S.preimage hmp_mk.measurable)
      _ ≤ volume B := measure_mono hsub_box
      _ = ∏ j : Fin 2, volume (if j = i then
            {t : ℝ | t ∈ Set.Ioc (0 : ℝ) 1 ∧ |Real.sin (2 * Real.pi * t)| ≤ (2 * Real.pi)⁻¹ * r}
            else Set.Ioc (0 : ℝ) 1) := Measure.pi_pi _ _
      _ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * r) := by
        rw [Fin.prod_univ_two]
        fin_cases i <;>
          · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero,
              Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one, one_mul]
            exact volume_abs_sin_two_pi_le _ (by positivity)
  have hlam : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin 2))),
      (∀ i : Fin 2, lam i ≠ ⊤) ∧
      (∀ i j : Fin 2, i ≠ j → lam i ≠ lam j) ∧
      (∀ i : Fin 2,
        Tendsto (fun t : ℕ ↦
          finiteTimeLogRate
            |mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
              (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (F^[t]) x (Pi.single i 1) i| t)
          atTop (𝓝 (lam i))) := by
    have hpow_rate : ∀ c : ℝ, 0 < c →
        Tendsto (fun t : ℕ ↦ finiteTimeLogRate (c ^ t) t) atTop (𝓝 (Real.log c : EReal)) := by
      intro c hc
      rw [tendsto_finiteTimeLogRate_coe_iff]
      refine ⟨Eventually.of_forall fun t ↦ pow_pos hc t, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop 1] with t ht
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Real.log_pow, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
    have hpow : ∀ t : ℕ, A ^ t = Matrix.of ![![(2 : ℤ) ^ t, 0], ![0, (3 : ℤ) ^ t]] := by
      intro t
      induction t with
      | zero => ext a b; fin_cases a <;> fin_cases b <;> rfl
      | succ t ih =>
        rw [pow_succ, ih]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [A, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    refine Eventually.of_forall fun x ↦ ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [lam]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa only [lam, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, ne_eq,
          EReal.coe_eq_coe_iff] using
          (Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)).ne
      · simpa only [lam, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, ne_eq,
          EReal.coe_eq_coe_iff] using
          (Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)).ne'
      · exact absurd rfl hij
    · intro i
      have hdiag_val : ∀ t : ℕ,
          |mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (F^[t]) x (Pi.single i 1) i| =
            if i = 0 then (2 : ℝ) ^ t else (3 : ℝ) ^ t := fun t ↦ by
        rw [UnitAddTorus.matrixEndomorphism_iterate A t,
          (contMDiff_and_mfderiv_matrixEndomorphism (A ^ t)).2, hpow t]
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, abs_of_pos (pow_pos (zero_lt_two : (0 : ℝ) < 2) t)]
        · simp [Matrix.mulVec, dotProduct, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 3) t)]
      simp_rw [hdiag_val]
      fin_cases i
      · simpa [lam] using hpow_rate 2 zero_lt_two
      · simpa [lam] using hpow_rate 3 (by norm_num)
  exact ⟨hnt, hF_mp, ae_observableLyapunov_eq_of_diagonalJacobian
    hF_diff hψ_diff hF_mp (HasBoundedDensity.self volume) hF_diag hψ_sub hlam⟩

end Witness

end Dynamics
