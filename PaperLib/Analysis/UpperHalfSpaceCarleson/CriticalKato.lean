module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.Spaces

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Critical Navier–Stokes Rescalings, Vector Kato Spaces, and Linear Heat Bounds

This module develops the scaling-critical Navier–Stokes function-space infrastructure on
finite-dimensional real inner product spaces:

1. **Critical rescalings and vector heat extensions**: `criticalInitialRescale`,
   `criticalVelocityRescale`, `criticalPressureRescale`, and componentwise heat extension
   `vecHeatExtension` with joint measurability and scaling covariance.
2. **Vector-valued Besov, heat-Carleson, and Kato spaces**: `vecHomBesovNegOneInftySeminorm`,
   `vecHeatCarlesonInitialSeminorm`, `vecKatoSolutionSeminorm`, their membership predicates,
   subadditivity, negation invariance, horizon congruence, and Fatou lower semicontinuity.
3. **Exact parabolic scaling invariance** (`\label{prop:uhc-ns-scaling}`(i)): exact invariance of
   `homBesovNegOneInftySeminorm`, `heatCarlesonInitialSeminorm`, `katoSolutionSeminorm`, and their
   vector-valued counterparts for all `c > 0` and all horizons `T : ℝ≥0∞` (including `T = ⊤`).
4. **Gaussian lattice sums, unconditional linear heat Carleson-to-Kato bounds, and Kato norm
   comparisons** (`\label{prop:uhc-ns-scaling}`(iii)):
   `‖e^{tΔ} a‖_{X_{n + 2α, T}} ≤ C₀ ‖a‖_{n + 2α, -1, T}` for all `α : ℝ` and `T : ℝ≥0∞`,
   and Kato equivalence for `α > 0`.

## Main declarations

* `MeasureTheory.criticalInitialRescale`, `MeasureTheory.criticalVelocityRescale`,
  `MeasureTheory.criticalPressureRescale`, `MeasureTheory.vecHeatExtension`.
* `MeasureTheory.vecHomBesovNegOneInftySeminorm`, `MeasureTheory.MemVecHomBesovNegOneInfty`,
  `MeasureTheory.vecHeatCarlesonInitialSeminorm`, `MeasureTheory.MemVecHeatCarlesonInitial`,
  `MeasureTheory.vecKatoSolutionSeminorm`, `MeasureTheory.MemVecKatoSolution`.
* `MeasureTheory.katoSolutionSeminorm_congr_on`, `MeasureTheory.vecKatoSolutionSeminorm_congr_on`,
  `MeasureTheory.katoSolutionSeminorm_add_le`, `MeasureTheory.vecKatoSolutionSeminorm_add_le`,
  `MeasureTheory.katoSolutionSeminorm_le_liminf`,
  `MeasureTheory.vecKatoSolutionSeminorm_le_of_tendsto`.
* `MeasureTheory.homBesovNegOneInftySeminorm_criticalInitialRescale`,
  `MeasureTheory.heatCarlesonInitialSeminorm_criticalInitialRescale`,
  `MeasureTheory.katoSolutionSeminorm_criticalVelocityRescale`,
  `MeasureTheory.vecHomBesovNegOneInftySeminorm_criticalInitialRescale`,
  `MeasureTheory.vecHeatCarlesonInitialSeminorm_criticalInitialRescale`,
  `MeasureTheory.vecKatoSolutionSeminorm_criticalVelocityRescale`.
* `MeasureTheory.heatExtension_semigroup_of_integrable`,
  `MeasureTheory.exists_sqrt_mul_abs_heatExtension_le`,
  `MeasureTheory.exists_katoSolutionSeminorm_heatExtension_le`,
  `MeasureTheory.exists_vecKatoSolutionSeminorm_vecHeatExtension_le`,
  `MeasureTheory.katoSolutionSeminorm_le_of_iSup_sqrt`,
  `MeasureTheory.vecKatoSolutionSeminorm_le_of_iSup_sqrt`,
  `MeasureTheory.vecHeatCarlesonInitialSeminorm_le_vecHomBesovNegOneInftySeminorm`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped Convolution ENNReal NNReal Pointwise Real RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Critical rescalings and vector heat extensions -/

section Rescalings
variable {E F : Type*}

/-- Critical Navier–Stokes initial-data rescaling `a_c(x) = c • a(c • x)`. -/
def criticalInitialRescale [SMul ℝ E] [SMul ℝ F] (c : ℝ) (a : E → F) (x : E) : F := c • a (c • x)

theorem criticalInitialRescale_def [SMul ℝ E] [SMul ℝ F] (c : ℝ) (a : E → F) (x : E) :
    criticalInitialRescale c a x = c • a (c • x) := rfl

@[simp, grind =] theorem criticalInitialRescale_apply [SMul ℝ E] [SMul ℝ F] (c : ℝ) (a : E → F)
    (x : E) : criticalInitialRescale c a x = c • a (c • x) := rfl

@[simp] theorem criticalInitialRescale_zero [SMul ℝ E] [Zero F] [SMulWithZero ℝ F] (c : ℝ) :
    criticalInitialRescale c (0 : E → F) = 0 := by ext x; simp

/-- Critical Navier–Stokes velocity rescaling `u_c(x, t) = c • u(c • x, c² t)`. -/
def criticalVelocityRescale [SMul ℝ E] [SMul ℝ F] (c : ℝ) (u : E → ℝ → F) (x : E) (t : ℝ) : F :=
  c • u (c • x) (c ^ 2 * t)

theorem criticalVelocityRescale_def [SMul ℝ E] [SMul ℝ F] (c : ℝ) (u : E → ℝ → F) (x : E) (t : ℝ) :
    criticalVelocityRescale c u x t = c • u (c • x) (c ^ 2 * t) := rfl

@[simp, grind =] theorem criticalVelocityRescale_apply [SMul ℝ E] [SMul ℝ F] (c : ℝ)
    (u : E → ℝ → F) (x : E) (t : ℝ) :
    criticalVelocityRescale c u x t = c • u (c • x) (c ^ 2 * t) := rfl

@[simp] theorem criticalVelocityRescale_zero [SMul ℝ E] [Zero F] [SMulWithZero ℝ F] (c : ℝ) :
    criticalVelocityRescale c (0 : E → ℝ → F) = 0 := by ext x t; simp

/-- Critical Navier–Stokes pressure rescaling `p_c(x, t) = c² p(c • x, c² t)`. -/
def criticalPressureRescale [SMul ℝ E] (c : ℝ) (p : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  c ^ 2 * p (c • x) (c ^ 2 * t)

theorem criticalPressureRescale_def [SMul ℝ E] (c : ℝ) (p : E → ℝ → ℝ) (x : E) (t : ℝ) :
    criticalPressureRescale c p x t = c ^ 2 * p (c • x) (c ^ 2 * t) := rfl

@[simp, grind =] theorem criticalPressureRescale_apply [SMul ℝ E] (c : ℝ) (p : E → ℝ → ℝ)
    (x : E) (t : ℝ) : criticalPressureRescale c p x t = c ^ 2 * p (c • x) (c ^ 2 * t) := rfl

@[simp] theorem criticalPressureRescale_zero [SMul ℝ E] (c : ℝ) :
    criticalPressureRescale c (0 : E → ℝ → ℝ) = 0 := by ext x t; simp

/-- Equivalence `ENNReal.ofReal a < T / ENNReal.ofReal b ↔ ENNReal.ofReal (b * a) < T` (`b > 0`). -/
theorem ofReal_lt_div_ofReal_iff {a b : ℝ} {T : ℝ≥0∞} (hb : 0 < b) :
    ENNReal.ofReal a < T / ENNReal.ofReal b ↔ ENNReal.ofReal (b * a) < T := by
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hb).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm, ← ENNReal.ofReal_mul hb.le]
end Rescalings

section ScalarAndVectorSpaces
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Critical scaling covariance of the scalar heat extension**: for `c > 0` and `t > 0`,
`e^{tΔ}(a_c)(x) = c (e^{c² t Δ} a)(c x)`. -/
theorem heatExtension_criticalInitialRescale {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (a : E → ℝ) (x : E) :
    heatExtension (criticalInitialRescale c a) x t = c * heatExtension a (c • x) (c ^ 2 * t) := by
  have _ := ht.le
  have hK (y : E) : TauCeti.heatKernel t (x - y) =
      c ^ finrank ℝ E * TauCeti.heatKernel (c ^ 2 * t) (c • x - c • y) := by
    have h := TauCeti.heatKernel_mul_eq_mul_heatKernel_smul (s := t) (sq_nonneg c) (c • x - c • y)
    rw [Real.sqrt_sq hc.le, ← smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
    rw [← smul_sub, h, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]
  rw [heatExtension_def, heatExtension_def,
    show (fun y : E ↦ TauCeti.heatKernel t (x - y) * criticalInitialRescale c a y) = fun y ↦
      c * (c ^ finrank ℝ E * (TauCeti.heatKernel (c ^ 2 * t) (c • x - c • y) * a (c • y))) from
      funext fun y ↦ by simp only [criticalInitialRescale_apply, smul_eq_mul, hK y]; ring,
    integral_const_mul, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
      (fun z ↦ TauCeti.heatKernel (c ^ 2 * t) (c • x - z) * a z) c (hR := hc.le)]
  simp only [smul_eq_mul, ← mul_assoc]; rw [mul_inv_cancel_right₀ (pow_ne_zero _ hc.ne')]

/-- Joint measurability of the scalar heat extension `(x, t) ↦ e^{tΔ} a(x)` on `E × ℝ`. -/
theorem aestronglyMeasurable_heatExtension {a : E → ℝ} (ha : AEStronglyMeasurable a volume) :
    AEStronglyMeasurable (Function.uncurry (heatExtension a))
      ((volume : Measure E).prod (volume : Measure ℝ)) := by
  have hK : Measurable (fun p : (E × ℝ) × E ↦ TauCeti.heatKernel p.1.2 (p.1.1 - p.2)) := by
    rw [show (fun p : (E × ℝ) × E ↦ TauCeti.heatKernel p.1.2 (p.1.1 - p.2)) = fun p ↦
      (4 * Real.pi * p.1.2) ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-‖p.1.1 - p.2‖ ^ 2 / (4 * p.1.2))
      from funext fun p ↦ TauCeti.heatKernel_apply _ _]
    exact ((measurable_const.mul (measurable_snd.comp measurable_fst)).pow_const _).mul
      (Real.continuous_exp.measurable.comp ((((continuous_norm.measurable.comp
        ((measurable_fst.comp measurable_fst).sub measurable_snd)).pow_const 2).neg).div
        (measurable_const.mul (measurable_snd.comp measurable_fst))))
  exact (hK.aestronglyMeasurable.mul ha.comp_snd).integral_prod_right'

/-- Componentwise heat extension of a vector field `a : E → EuclideanSpace ℝ (Fin m)`. -/
def vecHeatExtension {m : ℕ} (a : E → EuclideanSpace ℝ (Fin m)) (x : E) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦ heatExtension (fun y ↦ a y j) x t

theorem vecHeatExtension_def {m : ℕ} (a : E → EuclideanSpace ℝ (Fin m)) (x : E) (t : ℝ) :
    vecHeatExtension a x t = WithLp.toLp 2 fun j ↦ heatExtension (fun y ↦ a y j) x t := rfl

@[simp, grind =] theorem vecHeatExtension_apply {m : ℕ} (a : E → EuclideanSpace ℝ (Fin m))
    (x : E) (t : ℝ) (j : Fin m) :
    vecHeatExtension a x t j = heatExtension (fun y ↦ a y j) x t := rfl

@[simp] theorem vecHeatExtension_zero {m : ℕ} (x : E) (t : ℝ) :
    vecHeatExtension (0 : E → EuclideanSpace ℝ (Fin m)) x t = 0 := by
  ext j; exact heatExtension_zero x t

theorem vecHeatExtension_smul {m : ℕ} (c : ℝ) (a : E → EuclideanSpace ℝ (Fin m)) (x : E) (t : ℝ) :
    vecHeatExtension (c • a) x t = c • vecHeatExtension a x t := by
  ext j; exact heatExtension_smul c (fun y ↦ a y j) x t

theorem vecHeatExtension_add {m : ℕ} {a b : E → EuclideanSpace ℝ (Fin m)} {x : E} {t : ℝ}
    (ha : ∀ j, Integrable (fun y : E ↦ TauCeti.heatKernel t (x - y) * a y j))
    (hb : ∀ j, Integrable (fun y : E ↦ TauCeti.heatKernel t (x - y) * b y j)) :
    vecHeatExtension (a + b) x t = vecHeatExtension a x t + vecHeatExtension b x t := by
  ext j; exact heatExtension_add (ha j) (hb j)

/-- **Critical scaling covariance of the vector heat extension**: for `c > 0` and `t > 0`,
`e^{tΔ}(a_c)(x) = c • (e^{c² t Δ} a)(c • x)`. -/
theorem vecHeatExtension_criticalInitialRescale {m : ℕ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (a : E → EuclideanSpace ℝ (Fin m)) (x : E) :
    vecHeatExtension (criticalInitialRescale c a) x t =
      c • vecHeatExtension a (c • x) (c ^ 2 * t) := by
  ext j; exact heatExtension_criticalInitialRescale hc ht (fun y ↦ a y j) x

/-- Joint measurability of each coordinate of `vecHeatExtension a`. -/
theorem aestronglyMeasurable_vecHeatExtension_coord {m : ℕ} {a : E → EuclideanSpace ℝ (Fin m)}
    (ha : AEStronglyMeasurable a volume) (j : Fin m) :
    AEStronglyMeasurable (Function.uncurry fun x t ↦ vecHeatExtension a x t j)
      ((volume : Measure E).prod (volume : Measure ℝ)) :=
  aestronglyMeasurable_heatExtension
    ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable ha)

/-- Vector-valued homogeneous Besov seminorm `∑ j, ‖a_j‖_{Ḃ^{-1, ∞}_∞}`. -/
def vecHomBesovNegOneInftySeminorm {m : ℕ} (a : E → EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ∑ j : Fin m, homBesovNegOneInftySeminorm (fun y ↦ a y j)

theorem vecHomBesovNegOneInftySeminorm_def {m : ℕ} (a : E → EuclideanSpace ℝ (Fin m)) :
    vecHomBesovNegOneInftySeminorm a = ∑ j : Fin m, homBesovNegOneInftySeminorm (fun y ↦ a y j) :=
  rfl

@[simp] theorem vecHomBesovNegOneInftySeminorm_zero {m : ℕ} :
    vecHomBesovNegOneInftySeminorm (0 : E → EuclideanSpace ℝ (Fin m)) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ homBesovNegOneInftySeminorm_zero

/-- Membership in the vector-valued thermic Besov space `Ḃ^{-1, ∞}_∞(E; ℝᵐ)`. -/
def MemVecHomBesovNegOneInfty {m : ℕ} (a : E → EuclideanSpace ℝ (Fin m)) : Prop :=
  AEStronglyMeasurable a volume ∧ vecHomBesovNegOneInftySeminorm a < ⊤

theorem memVecHomBesovNegOneInfty_def {m : ℕ} (a : E → EuclideanSpace ℝ (Fin m)) :
    MemVecHomBesovNegOneInfty a =
      (AEStronglyMeasurable a volume ∧ vecHomBesovNegOneInftySeminorm a < ⊤) := rfl

@[simp, grind =] theorem memVecHomBesovNegOneInfty_iff {m : ℕ}
    {a : E → EuclideanSpace ℝ (Fin m)} :
    MemVecHomBesovNegOneInfty a ↔
      AEStronglyMeasurable a volume ∧ vecHomBesovNegOneInftySeminorm a < ⊤ := Iff.rfl

theorem memVecHomBesovNegOneInfty_zero {m : ℕ} :
    MemVecHomBesovNegOneInfty (0 : E → EuclideanSpace ℝ (Fin m)) :=
  ⟨aestronglyMeasurable_zero, by simp⟩

/-- Vector-valued heat-Carleson initial-data seminorm `∑ j, ‖a_j‖_{n + 2α, -1, T}`. -/
def vecHeatCarlesonInitialSeminorm {m : ℕ} (α : ℝ) (T : ℝ≥0∞)
    (a : E → EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ∑ j : Fin m, heatCarlesonInitialSeminorm α T (fun y ↦ a y j)

theorem vecHeatCarlesonInitialSeminorm_def {m : ℕ} (α : ℝ) (T : ℝ≥0∞)
    (a : E → EuclideanSpace ℝ (Fin m)) :
    vecHeatCarlesonInitialSeminorm α T a =
      ∑ j : Fin m, heatCarlesonInitialSeminorm α T (fun y ↦ a y j) := rfl

@[simp] theorem vecHeatCarlesonInitialSeminorm_zero {m : ℕ} (α : ℝ) (T : ℝ≥0∞) :
    vecHeatCarlesonInitialSeminorm α T (0 : E → EuclideanSpace ℝ (Fin m)) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ heatCarlesonInitialSeminorm_zero α T

/-- Membership in the vector-valued heat-Carleson initial-data space. -/
def MemVecHeatCarlesonInitial {m : ℕ} (α : ℝ) (T : ℝ≥0∞)
    (a : E → EuclideanSpace ℝ (Fin m)) : Prop :=
  AEStronglyMeasurable a volume ∧ vecHeatCarlesonInitialSeminorm α T a < ⊤

theorem memVecHeatCarlesonInitial_def {m : ℕ} (α : ℝ) (T : ℝ≥0∞)
    (a : E → EuclideanSpace ℝ (Fin m)) :
    MemVecHeatCarlesonInitial α T a =
      (AEStronglyMeasurable a volume ∧ vecHeatCarlesonInitialSeminorm α T a < ⊤) := rfl

@[simp, grind =] theorem memVecHeatCarlesonInitial_iff {m : ℕ} {α : ℝ} {T : ℝ≥0∞}
    {a : E → EuclideanSpace ℝ (Fin m)} :
    MemVecHeatCarlesonInitial α T a ↔
      AEStronglyMeasurable a volume ∧ vecHeatCarlesonInitialSeminorm α T a < ⊤ := Iff.rfl

theorem memVecHeatCarlesonInitial_zero {m : ℕ} (α : ℝ) (T : ℝ≥0∞) :
    MemVecHeatCarlesonInitial α T (0 : E → EuclideanSpace ℝ (Fin m)) :=
  ⟨aestronglyMeasurable_zero, by simp⟩

/-- Vector-valued Kato solution seminorm `∑ j, ‖u_j‖_{X_{n + 2α, T}}`. -/
def vecKatoSolutionSeminorm {m : ℕ} (α : ℝ) (T : ℝ≥0∞)
    (u : E → ℝ → EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ∑ j : Fin m, katoSolutionSeminorm α T (fun y t ↦ u y t j)

theorem vecKatoSolutionSeminorm_def {m : ℕ} (α : ℝ) (T : ℝ≥0∞)
    (u : E → ℝ → EuclideanSpace ℝ (Fin m)) :
    vecKatoSolutionSeminorm α T u = ∑ j : Fin m, katoSolutionSeminorm α T (fun y t ↦ u y t j) := rfl

@[simp] theorem vecKatoSolutionSeminorm_zero {m : ℕ} (α : ℝ) (T : ℝ≥0∞) :
    vecKatoSolutionSeminorm α T (0 : E → ℝ → EuclideanSpace ℝ (Fin m)) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ katoSolutionSeminorm_zero α T

/-- Membership in the vector-valued Kato solution space `X_{n + 2α, T}(E × (0, ∞); ℝᵐ)`. -/
def MemVecKatoSolution {m : ℕ} (α : ℝ) (T : ℝ≥0∞)
    (u : E → ℝ → EuclideanSpace ℝ (Fin m)) : Prop := vecKatoSolutionSeminorm α T u < ⊤

theorem memVecKatoSolution_def {m : ℕ} (α : ℝ) (T : ℝ≥0∞)
    (u : E → ℝ → EuclideanSpace ℝ (Fin m)) :
    MemVecKatoSolution α T u = (vecKatoSolutionSeminorm α T u < ⊤) := rfl

@[simp, grind =] theorem memVecKatoSolution_iff {m : ℕ} {α : ℝ} {T : ℝ≥0∞}
    {u : E → ℝ → EuclideanSpace ℝ (Fin m)} :
    MemVecKatoSolution α T u ↔ vecKatoSolutionSeminorm α T u < ⊤ := Iff.rfl

theorem memVecKatoSolution_zero {m : ℕ} (α : ℝ) (T : ℝ≥0∞) :
    MemVecKatoSolution α T (0 : E → ℝ → EuclideanSpace ℝ (Fin m)) := by simp

/-! ### 2. Subadditivity, congruence, and Fatou lower semicontinuity of Kato seminorms -/

private def katoSup (T : ℝ≥0∞) (u : E → ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (x : E) (t : ℝ) (_ : 0 < t) (_ : ENNReal.ofReal t < T), ENNReal.ofReal (Real.sqrt t * |u x t|)

private def katoCarSq (α : ℝ) (T : ℝ≥0∞) (u : E → ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (x₀ : E) (r : ℝ) (_ : 0 < r) (_ : ENNReal.ofReal (r ^ 2) < T),
    ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
      ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r, ENNReal.ofReal (|u y t| ^ 2 * t ^ α)

private lemma kato_eq_add (α : ℝ) (T : ℝ≥0∞) (u : E → ℝ → ℝ) :
    katoSolutionSeminorm α T u = katoSup T u + katoCarSq α T u ^ (1 / 2 : ℝ) := rfl

/-- `katoSolutionSeminorm α T` depends only on `(x, t)` with `0 < t` and `ENNReal.ofReal t < T`. -/
theorem katoSolutionSeminorm_congr_on {α : ℝ} {T : ℝ≥0∞} {u v : E → ℝ → ℝ}
    (h : ∀ (x : E) (t : ℝ), 0 < t → ENNReal.ofReal t < T → u x t = v x t) :
    katoSolutionSeminorm α T u = katoSolutionSeminorm α T v := by
  rw [kato_eq_add, kato_eq_add]; congr 1
  · exact iSup_congr fun x ↦ iSup_congr fun t ↦ iSup_congr fun ht ↦ iSup_congr fun htT ↦ by
      rw [h x t ht htT]
  · congr 1
    exact iSup_congr fun x₀ ↦ iSup_congr fun r ↦ iSup_congr fun _hr ↦ iSup_congr fun hrT ↦ by
      congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
      rw [h y t ht.1 ((ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hrT)]

/-- `vecKatoSolutionSeminorm α T` depends only on `(x, t)` with `0 < t < T`. -/
theorem vecKatoSolutionSeminorm_congr_on {m : ℕ} {α : ℝ} {T : ℝ≥0∞}
    {u v : E → ℝ → EuclideanSpace ℝ (Fin m)}
    (h : ∀ (x : E) (t : ℝ), 0 < t → ENNReal.ofReal t < T → u x t = v x t) :
    vecKatoSolutionSeminorm α T u = vecKatoSolutionSeminorm α T v :=
  Finset.sum_congr rfl fun j _ ↦ katoSolutionSeminorm_congr_on fun x t ht htT ↦
    congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w j) (h x t ht htT)

private lemma liminf_add_le_ennreal (f g : ℕ → ℝ≥0∞) :
    liminf f atTop + liminf g atTop ≤ liminf (fun n ↦ f n + g n) atTop := by
  simp only [liminf_eq_iSup_iInf_of_nat]; rw [ENNReal.iSup_add]; refine iSup_le fun N ↦ ?_
  rw [ENNReal.add_iSup]
  exact iSup_le fun M ↦ le_iSup_of_le (max N M) (le_iInf fun k ↦ le_iInf fun hk ↦
    add_le_add (iInf₂_le k ((le_max_left N M).trans hk)) (iInf₂_le k ((le_max_right N M).trans hk)))

private lemma ae_snd_mem_Ioo_prod_ball (x₀ : E) (r : ℝ) :
    ∀ᵐ p : E × ℝ ∂((volume.restrict (ball x₀ r)).prod (volume.restrict (Ioo (0 : ℝ) (r ^ 2)))),
      p.2 ∈ Ioo (0 : ℝ) (r ^ 2) := by
  rw [ae_iff]
  have hsub : {p : E × ℝ | p.2 ∉ Ioo (0 : ℝ) (r ^ 2)} ⊆ Set.univ ×ˢ (Ioo (0 : ℝ) (r ^ 2))ᶜ :=
    fun p hp ↦ ⟨mem_univ _, hp⟩
  refine measure_mono_null hsub ?_
  rw [Measure.prod_prod, Measure.restrict_apply_univ,
    Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty, mul_zero]

@[simp] theorem katoSolutionSeminorm_neg (α : ℝ) (T : ℝ≥0∞) (u : E → ℝ → ℝ) :
    katoSolutionSeminorm α T (-u) = katoSolutionSeminorm α T u := by simp [katoSolutionSeminorm_def]

@[simp] theorem vecKatoSolutionSeminorm_neg {m : ℕ} (α : ℝ) (T : ℝ≥0∞)
    (u : E → ℝ → EuclideanSpace ℝ (Fin m)) :
    vecKatoSolutionSeminorm α T (-u) = vecKatoSolutionSeminorm α T u :=
  Finset.sum_congr rfl fun j _ ↦ katoSolutionSeminorm_neg α T (fun y t ↦ u y t j)

/-- **Triangle inequality** for `katoSolutionSeminorm` on jointly measurable functions. -/
theorem katoSolutionSeminorm_add_le {α : ℝ} {T : ℝ≥0∞} {u v : E → ℝ → ℝ}
    (hu : AEStronglyMeasurable (Function.uncurry u) ((volume : Measure E).prod volume))
    (hv : AEStronglyMeasurable (Function.uncurry v) ((volume : Measure E).prod volume)) :
    katoSolutionSeminorm α T (u + v) ≤
      katoSolutionSeminorm α T u + katoSolutionSeminorm α T v := by
  rw [kato_eq_add, kato_eq_add, kato_eq_add]
  have hsup : katoSup T (u + v) ≤ katoSup T u + katoSup T v :=
    iSup_le fun x ↦ iSup_le fun t ↦ iSup_le fun ht ↦ iSup_le fun htT ↦
      (ENNReal.ofReal_le_ofReal (by
        rw [Pi.add_apply, Pi.add_apply, ← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.sqrt_nonneg t))).trans <|
        (ENNReal.ofReal_add (by positivity) (by positivity)).le.trans <|
          add_le_add (le_iSup₂_of_le x t (le_iSup₂_of_le ht htT le_rfl))
            (le_iSup₂_of_le x t (le_iSup₂_of_le ht htT le_rfl))
  have hcar : katoCarSq α T (u + v) ^ (1 / 2 : ℝ) ≤
      katoCarSq α T u ^ (1 / 2 : ℝ) + katoCarSq α T v ^ (1 / 2 : ℝ) := by
    set B := katoCarSq α T u ^ (1 / 2 : ℝ) + katoCarSq α T v ^ (1 / 2 : ℝ)
    have hsq : katoCarSq α T (u + v) ≤ B ^ 2 :=
      iSup_le fun x₀ ↦ iSup_le fun r ↦ iSup_le fun hr ↦ iSup_le fun hrT ↦ by
        set μq : Measure (E × ℝ) :=
          (volume.restrict (ball x₀ r)).prod (volume.restrict (Ioo 0 (r ^ 2)))
        set f : E × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (|u p.1 p.2| * p.2 ^ (α / 2))
        set g : E × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (|v p.1 p.2| * p.2 ^ (α / 2))
        have hmeas (w : E → ℝ → ℝ) (hw : AEStronglyMeasurable (Function.uncurry w)
            ((volume : Measure E).prod volume)) :
            AEMeasurable (fun p : E × ℝ ↦ ENNReal.ofReal (|w p.1 p.2| * p.2 ^ (α / 2))) μq :=
          ((hw.norm.aemeasurable.mono_measure (Measure.prod_mono Measure.restrict_le_self
            Measure.restrict_le_self)).mul
            (continuous_snd.measurable.pow_const _).aemeasurable).ennreal_ofReal
        have heq (w : E → ℝ → ℝ) (hw : AEStronglyMeasurable (Function.uncurry w)
            ((volume : Measure E).prod volume)) :
            ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r, ENNReal.ofReal (|w y t| ^ 2 * t ^ α) =
              ∫⁻ p, ENNReal.ofReal (|w p.1 p.2| * p.2 ^ (α / 2)) ^ (2 : ℝ) ∂μq := by
          rw [lintegral_prod_symm _ ((hmeas w hw).pow_const _)]
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦
            setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
          dsimp only
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg _)
            (Real.rpow_nonneg ht.1.le _)) zero_le_two,
            Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le,
            show α / 2 * 2 = α by ring, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hle_sum : ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
              ENNReal.ofReal (|(u + v) y t| ^ 2 * t ^ α) ≤ ∫⁻ p, (f + g) p ^ (2 : ℝ) ∂μq := by
          rw [heq (u + v) (hu.add hv)]
          refine lintegral_mono_ae ((ae_snd_mem_Ioo_prod_ball x₀ r).mono fun p hp ↦
            ENNReal.rpow_le_rpow ?_ zero_le_two)
          change _ ≤ f p + g p
          rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hp.1.le _))
            (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hp.1.le _))]
          exact ENNReal.ofReal_le_ofReal (by
            rw [Pi.add_apply, Pi.add_apply, ← add_mul]
            exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.rpow_nonneg hp.1.le _))
        set c : ℝ≥0∞ := ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ))))
        have hbox : (c * ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
            ENNReal.ofReal (|(u + v) y t| ^ 2 * t ^ α)) ^ (1 / 2 : ℝ) ≤ B := by
          calc _ ≤ (c * ∫⁻ p, (f + g) p ^ (2 : ℝ) ∂μq) ^ (1 / 2 : ℝ) :=
                ENNReal.rpow_le_rpow (mul_le_mul_right hle_sum c) (by positivity)
            _ = c ^ (1 / 2 : ℝ) * (∫⁻ p, (f + g) p ^ (2 : ℝ) ∂μq) ^ (1 / 2 : ℝ) :=
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
            _ ≤ c ^ (1 / 2 : ℝ) * ((∫⁻ p, f p ^ (2 : ℝ) ∂μq) ^ (1 / 2 : ℝ) +
                  (∫⁻ p, g p ^ (2 : ℝ) ∂μq) ^ (1 / 2 : ℝ)) :=
                mul_le_mul_right
                  (ENNReal.lintegral_Lp_add_le (hmeas u hu) (hmeas v hv) one_le_two) _
            _ = (c * ∫⁻ p, f p ^ (2 : ℝ) ∂μq) ^ (1 / 2 : ℝ) +
                  (c * ∫⁻ p, g p ^ (2 : ℝ) ∂μq) ^ (1 / 2 : ℝ) := by
                rw [mul_add, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                  ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
            _ ≤ B := by
                rw [← heq u hu, ← heq v hv]
                exact add_le_add
                  (ENNReal.rpow_le_rpow (le_iSup₂_of_le x₀ r (le_iSup₂_of_le hr hrT le_rfl))
                    (by positivity))
                  (ENNReal.rpow_le_rpow (le_iSup₂_of_le x₀ r (le_iSup₂_of_le hr hrT le_rfl))
                    (by positivity))
        have h := ENNReal.rpow_le_rpow hbox zero_le_two
        rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at h
    exact (ENNReal.rpow_le_rpow hsq (by positivity)).trans_eq
      (by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num)
  exact (add_le_add hsup hcar).trans_eq (by ac_rfl)

/-- **Triangle inequality** for `vecKatoSolutionSeminorm` on jointly measurable vector fields. -/
theorem vecKatoSolutionSeminorm_add_le {m : ℕ} {α : ℝ} {T : ℝ≥0∞}
    {u v : E → ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : ∀ j, AEStronglyMeasurable (Function.uncurry fun y t ↦ u y t j)
      ((volume : Measure E).prod volume))
    (hv : ∀ j, AEStronglyMeasurable (Function.uncurry fun y t ↦ v y t j)
      ((volume : Measure E).prod volume)) :
    vecKatoSolutionSeminorm α T (u + v) ≤
      vecKatoSolutionSeminorm α T u + vecKatoSolutionSeminorm α T v := by
  rw [vecKatoSolutionSeminorm_def, vecKatoSolutionSeminorm_def, vecKatoSolutionSeminorm_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ katoSolutionSeminorm_add_le (hu j) (hv j)

theorem vecKatoSolutionSeminorm_sub_le {m : ℕ} {α : ℝ} {T : ℝ≥0∞}
    {u v : E → ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : ∀ j, AEStronglyMeasurable (Function.uncurry fun y t ↦ u y t j)
      ((volume : Measure E).prod volume))
    (hv : ∀ j, AEStronglyMeasurable (Function.uncurry fun y t ↦ v y t j)
      ((volume : Measure E).prod volume)) :
    vecKatoSolutionSeminorm α T (u - v) ≤
      vecKatoSolutionSeminorm α T u + vecKatoSolutionSeminorm α T v := by
  rw [sub_eq_add_neg, ← vecKatoSolutionSeminorm_neg α T v]
  exact vecKatoSolutionSeminorm_add_le hu fun j ↦ (hv j).neg

/-- **Fatou lower semicontinuity** of `katoSolutionSeminorm` under pointwise convergence on
`E × (0, T)`. -/
theorem katoSolutionSeminorm_le_liminf {α : ℝ} {T : ℝ≥0∞} {u : E → ℝ → ℝ} {un : ℕ → E → ℝ → ℝ}
    (hun : ∀ n, AEStronglyMeasurable (Function.uncurry (un n)) ((volume : Measure E).prod volume))
    (hlim : ∀ (x : E) (t : ℝ), 0 < t → ENNReal.ofReal t < T →
      Tendsto (fun n ↦ un n x t) atTop (𝓝 (u x t))) :
    katoSolutionSeminorm α T u ≤ liminf (fun n ↦ katoSolutionSeminorm α T (un n)) atTop := by
  have hsup : katoSup T u ≤ liminf (fun n ↦ katoSup T (un n)) atTop :=
    iSup_le fun x ↦ iSup_le fun t ↦ iSup_le fun ht ↦ iSup_le fun htT ↦ by
      have htend : Tendsto (fun n ↦ ENNReal.ofReal (Real.sqrt t * |un n x t|)) atTop
          (𝓝 (ENNReal.ofReal (Real.sqrt t * |u x t|))) :=
        (ENNReal.continuous_ofReal.comp
          (continuous_const.mul continuous_abs)).continuousAt.tendsto.comp (hlim x t ht htT)
      rw [← htend.liminf_eq]
      exact liminf_le_liminf (.of_forall fun n ↦ le_iSup₂_of_le x t (le_iSup₂_of_le ht htT le_rfl))
  have hsq : katoCarSq α T u ≤ liminf (fun n ↦ katoCarSq α T (un n)) atTop :=
    iSup_le fun x₀ ↦ iSup_le fun r ↦ iSup_le fun hr ↦ iSup_le fun hrT ↦ by
      set μq : Measure (E × ℝ) :=
        (volume.restrict (ball x₀ r)).prod (volume.restrict (Ioo 0 (r ^ 2)))
      set Fn : ℕ → E × ℝ → ℝ≥0∞ := fun n p ↦ ENNReal.ofReal (|un n p.1 p.2| ^ 2 * p.2 ^ α)
      set F : E × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (|u p.1 p.2| ^ 2 * p.2 ^ α)
      have hFn_meas (n : ℕ) : AEMeasurable (Fn n) μq :=
        (((hun n).norm.aemeasurable.mono_measure (Measure.prod_mono Measure.restrict_le_self
          Measure.restrict_le_self)).pow_const 2 |>.mul
          (continuous_snd.measurable.pow_const α).aemeasurable).ennreal_ofReal
      have hF_ae : ∀ᵐ p : E × ℝ ∂μq, Tendsto (fun n ↦ Fn n p) atTop (𝓝 (F p)) :=
        (ae_snd_mem_Ioo_prod_ball x₀ r).mono fun p hp ↦
          (ENNReal.continuous_ofReal.comp
            ((continuous_abs.pow 2).mul continuous_const)).continuousAt.tendsto.comp
            (hlim p.1 p.2 hp.1 ((ENNReal.ofReal_le_ofReal hp.2.le).trans_lt hrT))
      have hF_meas : AEMeasurable F μq := aemeasurable_of_tendsto_metrizable_ae atTop hFn_meas hF_ae
      set c : ℝ≥0∞ := ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ))))
      have hmul_lim (g : ℕ → ℝ≥0∞) : c * liminf g atTop ≤ liminf (fun n ↦ c * g n) atTop := by
        simp only [liminf_eq_iSup_iInf_of_nat]; rw [ENNReal.mul_iSup]
        exact iSup_le fun N ↦ le_iSup_of_le N (le_iInf fun k ↦ le_iInf fun hk ↦
          mul_le_mul_right (iInf₂_le k hk) c)
      calc c * ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
              ENNReal.ofReal (|u y t| ^ 2 * t ^ α)
        _ = c * ∫⁻ p, F p ∂μq := by rw [lintegral_prod_symm F hF_meas]
        _ ≤ c * liminf (fun n ↦ ∫⁻ p, Fn n p ∂μq) atTop :=
            mul_le_mul_right ((lintegral_mono_ae (hF_ae.mono fun _ h ↦ h.liminf_eq.symm.le)).trans
              (lintegral_liminf_le' hFn_meas)) c
        _ ≤ liminf (fun n ↦ c * ∫⁻ p, Fn n p ∂μq) atTop := hmul_lim _
        _ ≤ _ := liminf_le_liminf (.of_forall fun n ↦ by
            rw [lintegral_prod_symm (Fn n) (hFn_meas n)]
            exact le_iSup₂_of_le x₀ r (le_iSup₂_of_le hr hrT le_rfl))
  have hcar : katoCarSq α T u ^ (1 / 2 : ℝ) ≤
      liminf (fun n ↦ katoCarSq α T (un n) ^ (1 / 2 : ℝ)) atTop := by
    refine (ENNReal.rpow_le_rpow hsq (by positivity)).trans ?_
    simp only [liminf_eq_iSup_iInf_of_nat]
    exact ((ENNReal.orderIsoRpow (1 / 2) (by positivity)).map_iSup _).le.trans
      (iSup_le fun N ↦ le_iSup_of_le N (le_iInf fun n ↦ le_iInf fun hn ↦
        ENNReal.rpow_le_rpow (iInf₂_le n hn) (by positivity)))
  rw [kato_eq_add]; exact (add_le_add hsup hcar).trans (liminf_add_le_ennreal _ _)

/-- **Fatou lower semicontinuity** of `vecKatoSolutionSeminorm` under pointwise convergence on
`E × (0, T)`. -/
theorem vecKatoSolutionSeminorm_le_of_tendsto {m : ℕ} {α : ℝ} {T B : ℝ≥0∞}
    {u : E → ℝ → EuclideanSpace ℝ (Fin m)} {un : ℕ → E → ℝ → EuclideanSpace ℝ (Fin m)}
    (hun : ∀ n j, AEStronglyMeasurable (Function.uncurry fun y t ↦ un n y t j)
      ((volume : Measure E).prod volume))
    (hlim : ∀ (x : E) (t : ℝ), 0 < t → ENNReal.ofReal t < T →
      Tendsto (fun n ↦ un n x t) atTop (𝓝 (u x t)))
    (hbound : ∀ n, vecKatoSolutionSeminorm α T (un n) ≤ B) :
    vecKatoSolutionSeminorm α T u ≤ B := by
  have hsum (s : Finset (Fin m)) :
      ∑ j ∈ s, liminf (fun n ↦ katoSolutionSeminorm α T (fun y t ↦ un n y t j)) atTop ≤
        liminf (fun n ↦ ∑ j ∈ s, katoSolutionSeminorm α T (fun y t ↦ un n y t j)) atTop := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (add_le_add le_rfl ih).trans (liminf_add_le_ennreal _ _)
  exact ((Finset.sum_le_sum fun j _ ↦ katoSolutionSeminorm_le_liminf (fun n ↦ hun n j)
    fun x t ht htT ↦ ((EuclideanSpace.proj j).continuous.continuousAt.tendsto).comp
      (hlim x t ht htT)).trans (hsum Finset.univ)).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hbound))

/-! ### 3. Exact parabolic scaling invariance (`prop:uhc-ns-scaling`(i)) -/

private lemma div_ofReal_sq_inv_sq (T : ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    (T / ENNReal.ofReal (c ^ 2)) / ENNReal.ofReal (c⁻¹ ^ 2) = T := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← ENNReal.mul_inv
    (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc)).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (sq_nonneg c), inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hc.ne'),
    ENNReal.ofReal_one, inv_one, mul_one]

private lemma lintegral_comp_smul_addHaar {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {a : ℝ} (ha : 0 < a) {s t : Set V} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hmem : ∀ x, a • x ∈ t ↔ x ∈ s) (F : V → ℝ≥0∞) :
    ∫⁻ x in s, F (a • x) = ENNReal.ofReal (a ^ (-(finrank ℝ V : ℝ))) * ∫⁻ z in t, F z := by
  have hmap : (volume : Measure V).map (MeasurableEquiv.smul₀ a ha.ne') =
      ENNReal.ofReal (a ^ (-(finrank ℝ V : ℝ))) • (volume : Measure V) := by
    have h2 : ENNReal.ofReal (|a| ^ finrank ℝ V)⁻¹ = ENNReal.ofReal (a ^ (-(finrank ℝ V : ℝ))) := by
      rw [abs_of_pos ha, ← Real.rpow_natCast a, Real.rpow_neg ha.le]
    simpa [MeasurableEquiv.coe_smul₀, h2] using Measure.map_addHaar_smul (volume : Measure V) ha.ne'
  have h1 := lintegral_map_equiv (μ := (volume : Measure V)) (t.indicator F)
    (MeasurableEquiv.smul₀ a ha.ne')
  rw [hmap, lintegral_smul_measure, lintegral_indicator ht] at h1
  rw [← smul_eq_mul, h1, ← lintegral_indicator hs]
  exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx, hmem]

private lemma lintegral_parabolicBox_criticalVelocityRescale (α : ℝ) (u : E → ℝ → ℝ)
    {c : ℝ} (hc : 0 < c) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r,
          ENNReal.ofReal (|criticalVelocityRescale c u y t| ^ 2 * t ^ α) =
      ENNReal.ofReal ((c * r) ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ τ in Ioo (0 : ℝ) ((c * r) ^ 2), ∫⁻ z in ball (c • x₀) (c * r),
          ENNReal.ofReal (|u z τ| ^ 2 * τ ^ α) := by
  set n : ℝ := (finrank ℝ E : ℝ); have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hinner (t : ℝ) (ht : 0 < t) :
      ∫⁻ y in ball x₀ r, ENNReal.ofReal (|criticalVelocityRescale c u y t| ^ 2 * t ^ α) =
        ENNReal.ofReal (c ^ (2 - 2 * α - n)) * ∫⁻ z in ball (c • x₀) (c * r),
          ENNReal.ofReal (|u z (c ^ 2 * t)| ^ 2 * (c ^ 2 * t) ^ α) := by
    have hpt (y : E) : ENNReal.ofReal (|criticalVelocityRescale c u y t| ^ 2 * t ^ α) =
        ENNReal.ofReal (c ^ (2 - 2 * α)) *
          ENNReal.ofReal (|u (c • y) (c ^ 2 * t)| ^ 2 * (c ^ 2 * t) ^ α) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
      simp only [criticalVelocityRescale_apply, smul_eq_mul, abs_mul, abs_of_pos hc, mul_pow,
        Real.mul_rpow hc2.le ht.le]
      have hcpow : c ^ (2 - 2 * α) * (c ^ 2) ^ α = c ^ 2 := by
        rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le, ← Real.rpow_add hc]; congr 1; ring
      linear_combination (|u (c • y) (c ^ 2 * t)| ^ 2 * t ^ α) * hcpow.symm
    simp_rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_comp_smul_addHaar hc measurableSet_ball measurableSet_ball
        (s := ball x₀ r) (t := ball (c • x₀) (c * r)) (fun y ↦ by
          simp only [mem_ball, dist_eq_norm]
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_lt_mul_iff_right₀ hc])
        (fun z ↦ ENNReal.ofReal (|u z (c ^ 2 * t)| ^ 2 * (c ^ 2 * t) ^ α)),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hc,
      show 2 - 2 * α + -n = 2 - 2 * α - n by ring]
  rw [setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ hinner t ht.1,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    show (fun t : ℝ ↦ ∫⁻ z in ball (c • x₀) (c * r),
        ENNReal.ofReal (|u z (c ^ 2 * t)| ^ 2 * (c ^ 2 * t) ^ α)) =
      fun t : ℝ ↦ (fun τ ↦ ∫⁻ z in ball (c • x₀) (c * r),
        ENNReal.ofReal (|u z τ| ^ 2 * τ ^ α)) ((c ^ 2) • t) from rfl,
    lintegral_comp_smul_addHaar (V := ℝ) hc2 measurableSet_Ioo measurableSet_Ioo
      (s := Ioo (0 : ℝ) (r ^ 2)) (t := Ioo (0 : ℝ) ((c * r) ^ 2)) (fun t ↦ by
        simp only [smul_eq_mul, mem_Ioo]
        rw [mul_pow, mul_pos_iff_of_pos_left hc2, mul_lt_mul_iff_right₀ hc2])
      (fun τ ↦ ∫⁻ z in ball (c • x₀) (c * r), ENNReal.ofReal (|u z τ| ^ 2 * τ ^ α)),
    Module.finrank_self, Nat.cast_one, ← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2; rw [Real.mul_rpow hc.le hr.le, mul_comm (c ^ _), mul_assoc, ← Real.rpow_add hc]
  congr 1; congr 1; push_cast; ring

/-- **Exact scaling invariance of `homBesovNegOneInftySeminorm`**
(`\label{prop:uhc-ns-scaling}`(i)): `‖a_c‖_{Ḃ^{-1, ∞}_∞} = ‖a‖_{Ḃ^{-1, ∞}_∞}` for every `c > 0`. -/
theorem homBesovNegOneInftySeminorm_criticalInitialRescale {c : ℝ} (hc : 0 < c) (a : E → ℝ) :
    homBesovNegOneInftySeminorm (criticalInitialRescale c a) = homBesovNegOneInftySeminorm a := by
  have hle : ∀ {d : ℝ} (_ : 0 < d) (f : E → ℝ),
      homBesovNegOneInftySeminorm (criticalInitialRescale d f) ≤ homBesovNegOneInftySeminorm f := by
    intro d hd f
    refine homBesovNegOneInftySeminorm_le_iff.mpr fun x t ht ↦ ?_
    rw [heatExtension_criticalInitialRescale hd ht, abs_mul, abs_of_pos hd,
      show Real.sqrt t * (d * |heatExtension f (d • x) (d ^ 2 * t)|) =
        Real.sqrt (d ^ 2 * t) * |heatExtension f (d • x) (d ^ 2 * t)| from by
          rw [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]; ring]
    exact le_homBesovNegOneInftySeminorm (d • x) (mul_pos (sq_pos_of_pos hd) ht)
  refine le_antisymm (hle hc a) ?_
  have hinv := hle (inv_pos.mpr hc) (criticalInitialRescale c a)
  rwa [show criticalInitialRescale c⁻¹ (criticalInitialRescale c a) = a from by
    ext x; simp [criticalInitialRescale_apply, smul_inv_smul₀ hc.ne',
      inv_mul_cancel_left₀ hc.ne']] at hinv

/-- **Exact scaling invariance of `heatCarlesonInitialSeminorm`**
(`\label{prop:uhc-ns-scaling}`(i)): for `c > 0` and all `T : ℝ≥0∞` (including `T = ⊤`),
`‖a_c‖_{n + 2α, -1, T / c²} = ‖a‖_{n + 2α, -1, T}`. -/
theorem heatCarlesonInitialSeminorm_criticalInitialRescale (α : ℝ) (T : ℝ≥0∞) {c : ℝ}
    (hc : 0 < c) (a : E → ℝ) :
    heatCarlesonInitialSeminorm α (T / ENNReal.ofReal (c ^ 2)) (criticalInitialRescale c a) =
      heatCarlesonInitialSeminorm α T a := by
  have hle : ∀ {d : ℝ} (_ : 0 < d) (S : ℝ≥0∞) (f : E → ℝ),
      heatCarlesonInitialSeminorm α (S / ENNReal.ofReal (d ^ 2)) (criticalInitialRescale d f) ≤
        heatCarlesonInitialSeminorm α S f := by
    intro d hd S f
    have hsq : heatCarlesonInitialSeminorm α (S / ENNReal.ofReal (d ^ 2))
        (criticalInitialRescale d f) ^ 2 ≤ heatCarlesonInitialSeminorm α S f ^ 2 :=
      heatCarlesonInitialSeminorm_sq_le_iff.mpr fun x₀ r hr hrS ↦ by
        rw [setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦
          setLIntegral_congr_fun measurableSet_ball fun y _ ↦ by
            rw [heatExtension_criticalInitialRescale hd ht.1]]
        rw [show (fun t ↦ ∫⁻ y in ball x₀ r,
              ENNReal.ofReal (|d * heatExtension f (d • y) (d ^ 2 * t)| ^ 2 * t ^ α)) =
            fun t ↦ ∫⁻ y in ball x₀ r,
              ENNReal.ofReal (|criticalVelocityRescale d (heatExtension f) y t| ^ 2 * t ^ α) from
              rfl, lintegral_parabolicBox_criticalVelocityRescale α (heatExtension f) hd x₀ hr]
        exact le_heatCarlesonInitialSeminorm_sq (d • x₀) (mul_pos hd hr)
          (by rw [mul_pow]; exact (ofReal_lt_div_ofReal_iff (sq_pos_of_pos hd)).mp hrS)
    simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
  refine le_antisymm (hle hc T a) ?_
  have hinv := hle (inv_pos.mpr hc) (T / ENNReal.ofReal (c ^ 2)) (criticalInitialRescale c a)
  rwa [div_ofReal_sq_inv_sq T hc, show criticalInitialRescale c⁻¹ (criticalInitialRescale c a) = a
    from by ext x; simp [criticalInitialRescale_apply, smul_inv_smul₀ hc.ne',
      inv_mul_cancel_left₀ hc.ne']] at hinv

/-- **Exact scaling invariance of `katoSolutionSeminorm`** (`\label{prop:uhc-ns-scaling}`(i)):
for `c > 0` and all `T : ℝ≥0∞` (including `T = ⊤`),
`‖u_c‖_{X_{n + 2α, T / c²}} = ‖u‖_{X_{n + 2α, T}}`. -/
theorem katoSolutionSeminorm_criticalVelocityRescale (α : ℝ) (T : ℝ≥0∞) {c : ℝ} (hc : 0 < c)
    (u : E → ℝ → ℝ) :
    katoSolutionSeminorm α (T / ENNReal.ofReal (c ^ 2)) (criticalVelocityRescale c u) =
      katoSolutionSeminorm α T u := by
  have hle : ∀ {d : ℝ} (_ : 0 < d) (S : ℝ≥0∞) (v : E → ℝ → ℝ),
      katoSolutionSeminorm α (S / ENNReal.ofReal (d ^ 2)) (criticalVelocityRescale d v) ≤
        katoSolutionSeminorm α S v := by
    intro d hd S v; have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
    rw [kato_eq_add, kato_eq_add]
    refine add_le_add (iSup_le fun x ↦ iSup_le fun t ↦ iSup_le fun ht ↦ iSup_le fun htS ↦ ?_)
      (ENNReal.rpow_le_rpow (iSup_le fun x₀ ↦ iSup_le fun r ↦ iSup_le fun hr ↦
        iSup_le fun hrS ↦ ?_) (by positivity))
    · rw [show Real.sqrt t * |criticalVelocityRescale d v x t| =
          Real.sqrt (d ^ 2 * t) * |v (d • x) (d ^ 2 * t)| from by
            simp only [criticalVelocityRescale_apply, smul_eq_mul, abs_mul, abs_of_pos hd,
              Real.sqrt_mul hd2.le, Real.sqrt_sq hd.le]; ring]
      exact le_iSup₂_of_le (d • x) (d ^ 2 * t)
        (le_iSup₂_of_le (mul_pos hd2 ht) ((ofReal_lt_div_ofReal_iff hd2).mp htS) le_rfl)
    · rw [lintegral_parabolicBox_criticalVelocityRescale α v hd x₀ hr]
      exact le_iSup₂_of_le (d • x₀) (d * r) (le_iSup₂_of_le (mul_pos hd hr)
        (by rw [mul_pow]; exact (ofReal_lt_div_ofReal_iff hd2).mp hrS) le_rfl)
  refine le_antisymm (hle hc T u) ?_
  have hinv := hle (inv_pos.mpr hc) (T / ENNReal.ofReal (c ^ 2)) (criticalVelocityRescale c u)
  rwa [div_ofReal_sq_inv_sq T hc, show criticalVelocityRescale c⁻¹ (criticalVelocityRescale c u) = u
    from by ext x t; simp [criticalVelocityRescale_apply, smul_inv_smul₀ hc.ne', inv_pow,
      mul_inv_cancel_left₀ (pow_ne_zero 2 hc.ne'), inv_mul_cancel_left₀ hc.ne']] at hinv

/-- Exact scaling invariance of `vecHomBesovNegOneInftySeminorm`. -/
theorem vecHomBesovNegOneInftySeminorm_criticalInitialRescale {m : ℕ} {c : ℝ} (hc : 0 < c)
    (a : E → EuclideanSpace ℝ (Fin m)) :
    vecHomBesovNegOneInftySeminorm (criticalInitialRescale c a) =
      vecHomBesovNegOneInftySeminorm a :=
  Finset.sum_congr rfl fun j _ ↦
    homBesovNegOneInftySeminorm_criticalInitialRescale hc (fun y ↦ a y j)

/-- Exact scaling invariance of `vecHeatCarlesonInitialSeminorm`. -/
theorem vecHeatCarlesonInitialSeminorm_criticalInitialRescale {m : ℕ} (α : ℝ) (T : ℝ≥0∞)
    {c : ℝ} (hc : 0 < c) (a : E → EuclideanSpace ℝ (Fin m)) :
    vecHeatCarlesonInitialSeminorm α (T / ENNReal.ofReal (c ^ 2)) (criticalInitialRescale c a) =
      vecHeatCarlesonInitialSeminorm α T a :=
  Finset.sum_congr rfl fun j _ ↦
    heatCarlesonInitialSeminorm_criticalInitialRescale α T hc (fun y ↦ a y j)

/-- Exact scaling invariance of `vecKatoSolutionSeminorm`. -/
theorem vecKatoSolutionSeminorm_criticalVelocityRescale {m : ℕ} (α : ℝ) (T : ℝ≥0∞)
    {c : ℝ} (hc : 0 < c) (u : E → ℝ → EuclideanSpace ℝ (Fin m)) :
    vecKatoSolutionSeminorm α (T / ENNReal.ofReal (c ^ 2)) (criticalVelocityRescale c u) =
      vecKatoSolutionSeminorm α T u :=
  Finset.sum_congr rfl fun j _ ↦
    katoSolutionSeminorm_criticalVelocityRescale α T hc (fun y t ↦ u y t j)

/-! ### 4. Gaussian lattice sums, linear heat bounds, and Kato comparisons
(`prop:uhc-ns-scaling`(iii)) -/

/-- Summability of the 1D Gaussian lattice weight `k ↦ exp(-c k²)` (`c > 0`). -/
theorem summable_exp_neg_sq_int {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ ↦ Real.exp (-(c * (k : ℝ) ^ 2))) := by
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-(c * (n : ℝ) ^ 2))) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ↓reduceIte, add_zero]
        rw [Real.exp_neg, inv_eq_one_div,
          show (1 / c) * ((n : ℝ) ^ 2)⁻¹ = 1 / (c * (n : ℝ) ^ 2) by field_simp]
        exact one_div_le_one_div_of_le (by positivity)
          (by linarith [Real.add_one_le_exp (c * (n : ℝ) ^ 2)]))
      (((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left (1 / c)).add
        (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
          simp [show n ≠ 0 by simpa using hn] : Summable fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0))
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hnat.congr fun n ↦ by simp⟩

/-- Exact `k`-dimensional Gaussian lattice sum
`∑_{q ∈ ℤ^k} exp(-c ∑ q_i²) = (∑_{m ∈ ℤ} e^{-c m²})^k`. -/
theorem tsum_exp_neg_sq_fin {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∑' q : Fin k → ℤ, ENNReal.ofReal (Real.exp (-(c * ∑ i : Fin k, (q i : ℝ) ^ 2))) =
      ENNReal.ofReal ((∑' m : ℤ, Real.exp (-(c * (m : ℝ) ^ 2))) ^ k) := by
  have h1d := summable_exp_neg_sq_int hc
  induction k with
  | zero => rw [tsum_fintype, Fintype.sum_unique]; simp
  | succ k ih =>
    let e : (Fin (k + 1) → ℤ) ≃ ℤ × (Fin k → ℤ) :=
      { toFun := fun q ↦ (q 0, Fin.tail q), invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := Fin.cons_self_tail, right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hstep : ∑' q : Fin (k + 1) → ℤ,
          ENNReal.ofReal (Real.exp (-(c * ∑ i : Fin (k + 1), (q i : ℝ) ^ 2))) =
        ∑' p : ℤ × (Fin k → ℤ), ENNReal.ofReal (Real.exp (-(c * (p.1 : ℝ) ^ 2))) *
          ENNReal.ofReal (Real.exp (-(c * ∑ i : Fin k, (p.2 i : ℝ) ^ 2))) :=
      (tsum_congr fun q ↦ by
        simp only [Fin.sum_univ_succ, mul_add, neg_add, Real.exp_add,
          ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl).trans
        (e.tsum_eq (fun p : ℤ × (Fin k → ℤ) ↦ ENNReal.ofReal (Real.exp (-(c * (p.1 : ℝ) ^ 2))) *
          ENNReal.ofReal (Real.exp (-(c * ∑ i : Fin k, (p.2 i : ℝ) ^ 2)))))
    rw [hstep, tsum_prod']; dsimp only; simp_rw [ENNReal.tsum_mul_left, ih]
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) h1d,
      ← ENNReal.ofReal_mul (tsum_nonneg fun _ ↦ (Real.exp_pos _).le), pow_succ']

/-- **Pointwise Chapman–Kolmogorov semigroup identity** for `heatExtension` when `K_{t₀}(x₀ - ·) a`
is integrable: for `0 < s < t₀`, `e^{t₀ Δ} a(x₀) = ∫ K_{t₀ - s}(x₀ - y) e^{s Δ} a(y) dy`. -/
theorem heatExtension_semigroup_of_integrable {a : E → ℝ} {x₀ : E} {t₀ s : ℝ}
    (hs : 0 < s) (hst : s < t₀)
    (hint : Integrable (fun z : E ↦ TauCeti.heatKernel t₀ (x₀ - z) * a z) volume) :
    heatExtension a x₀ t₀ =
      ∫ y : E, TauCeti.heatKernel (t₀ - s) (x₀ - y) * heatExtension a y s := by
  have hts : 0 < t₀ - s := sub_pos.mpr hst
  have ht₀ : 0 < t₀ := hs.trans hst
  set G : E × E → ℝ := fun p ↦
    TauCeti.heatKernel (t₀ - s) (x₀ - p.1) * (TauCeti.heatKernel s (p.1 - p.2) * a p.2)
  have hck (z : E) : ∫ y : E, TauCeti.heatKernel (t₀ - s) (x₀ - y) *
      TauCeti.heatKernel s (y - z) = TauCeti.heatKernel t₀ (x₀ - z) := by
    have h := congrFun (TauCeti.heatKernel_convolution_heatKernel (E := E) hts hs) (x₀ - z)
    rw [show t₀ - s + s = t₀ by ring] at h
    rw [← h, convolution_def]
    have hchg := integral_sub_left_eq_self
      (fun u : E ↦ TauCeti.heatKernel (t₀ - s) u * TauCeti.heatKernel s ((x₀ - z) - u)) volume x₀
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      show ∀ y : E, (x₀ - z) - (x₀ - y) = y - z from fun y ↦ by abel] using hchg
  have hG_meas : AEStronglyMeasurable G ((volume : Measure E).prod volume) := by
    have hinv_c : Continuous (fun z : E ↦ (TauCeti.heatKernel t₀ (x₀ - z))⁻¹) :=
      ((TauCeti.contDiff_heatKernel (E := E) (k := 0) t₀).continuous.comp
        ((continuous_const (y := x₀)).sub continuous_id)).inv₀
        fun z ↦ (TauCeti.heatKernel_pos ht₀ _).ne'
    have ha_meas : AEStronglyMeasurable a volume :=
      (hint.aestronglyMeasurable.mul hinv_c.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun z ↦ by
          change (TauCeti.heatKernel t₀ (x₀ - z) * a z) * (TauCeti.heatKernel t₀ (x₀ - z))⁻¹ = a z
          rw [mul_comm (TauCeti.heatKernel t₀ (x₀ - z)),
            mul_inv_cancel_right₀ (TauCeti.heatKernel_pos ht₀ _).ne'])
    exact ((((TauCeti.contDiff_heatKernel (E := E) (k := 0) (t₀ - s)).continuous.comp
      ((continuous_const (y := x₀)).sub continuous_fst)).aestronglyMeasurable).mul
      ((((TauCeti.contDiff_heatKernel (E := E) (k := 0) s).continuous.comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul ha_meas.comp_snd))
  have hG_int : Integrable G ((volume : Measure E).prod volume) := by
    refine ⟨hG_meas, ?_⟩
    rw [hasFiniteIntegral_iff_norm, lintegral_prod_symm _ hG_meas.norm.aemeasurable.ennreal_ofReal]
    have hinner (z : E) : ∫⁻ y : E, ENNReal.ofReal ‖G (y, z)‖ =
        ENNReal.ofReal (TauCeti.heatKernel t₀ (x₀ - z) * |a z|) := by
      have hi : Integrable (fun y : E ↦ ‖G (y, z)‖) volume := by
        refine (((TauCeti.integrable_heatKernel hs).comp_sub_right z).const_mul
          ((4 * Real.pi * (t₀ - s)) ^ (-(finrank ℝ E : ℝ) / 2)) |>.mul_const |a z|).mono'
          (Continuous.aestronglyMeasurable <| by
            change Continuous fun y : E ↦
              ‖TauCeti.heatKernel (t₀ - s) (x₀ - y) * (TauCeti.heatKernel s (y - z) * a z)‖
            exact (((TauCeti.contDiff_heatKernel (E := E) (k := 0) (t₀ - s)).continuous.comp
              (continuous_const.sub continuous_id)).mul
              (((TauCeti.contDiff_heatKernel (E := E) (k := 0) s).continuous.comp
                (continuous_id.sub continuous_const)).mul continuous_const)).norm)
          (Filter.Eventually.of_forall fun y ↦ ?_)
        rw [norm_norm]
        dsimp only [G]
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hts _).le,
          Real.norm_of_nonneg (TauCeti.heatKernel_pos hs _).le, Real.norm_eq_abs, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le hts _)
            (TauCeti.heatKernel_pos hs _).le) (abs_nonneg _)
      rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ norm_nonneg _)]
      congr 1
      calc ∫ y : E, ‖G (y, z)‖
        _ = ∫ y : E, (TauCeti.heatKernel (t₀ - s) (x₀ - y) *
              TauCeti.heatKernel s (y - z)) * |a z| :=
            integral_congr_ae (.of_forall fun y ↦ by
              dsimp only [G]
              rw [norm_mul, norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hts _).le,
                Real.norm_of_nonneg (TauCeti.heatKernel_pos hs _).le, Real.norm_eq_abs, mul_assoc])
        _ = TauCeti.heatKernel t₀ (x₀ - z) * |a z| := by rw [integral_mul_const, hck z]
    simp_rw [hinner]
    have hfin := hint.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm] at hfin
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun z ↦ ?_)) hfin
    rw [norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos ht₀ _).le, Real.norm_eq_abs]
  have h1 := integral_prod G hG_int
  have h2 := integral_prod_symm G hG_int
  rw [heatExtension_def]
  have hR : ∫ z : E, (∫ y : E, G (y, z)) =
      ∫ z : E, TauCeti.heatKernel t₀ (x₀ - z) * a z :=
    integral_congr_ae (.of_forall fun z ↦ by
      dsimp only [G]; simp_rw [← mul_assoc, integral_mul_const, hck z])
  have hL : ∫ y : E, (∫ z : E, G (y, z)) =
      ∫ y : E, TauCeti.heatKernel (t₀ - s) (x₀ - y) * heatExtension a y s :=
    integral_congr_ae (.of_forall fun y ↦ by
      dsimp only [G]; rw [integral_const_mul, heatExtension_def])
  exact hR.symm.trans (h2.symm.trans (h1.trans hL))

/-- **Unconditional pointwise linear heat estimate from heat-Carleson data**
(`\label{prop:uhc-ns-scaling}`(iii)): for every `α : ℝ` (including all `α ∈ (-1, 1)` and `E = {0}`),
there exists `C > 0` depending only on `finrank ℝ E` and `α` such that for every `T : ℝ≥0∞`,
measurable `a : E → ℝ`, `x₀ : E`, and `0 < t₀ < T`,
`√t₀ |e^{t₀ Δ} a(x₀)| ≤ C ‖a‖_{n + 2α, -1, T}`. -/
theorem exists_sqrt_mul_abs_heatExtension_le (α : ℝ) :
    ∃ C > 0, ∀ {T : ℝ≥0∞} {a : E → ℝ}, AEStronglyMeasurable a volume →
      ∀ (x₀ : E) {t₀ : ℝ}, 0 < t₀ → ENNReal.ofReal t₀ < T →
        ENNReal.ofReal (Real.sqrt t₀ * |heatExtension a x₀ t₀|) ≤
          ENNReal.ofReal C * heatCarlesonInitialSeminorm α T a := by
  set n : ℕ := finrank ℝ E
  set c0 : ℝ := ((max (n : ℝ) 1) * 24)⁻¹
  have hc0 : 0 < c0 := by positivity
  set S1 : ℝ := ∑' m : ℤ, Real.exp (-(c0 * (m : ℝ) ^ 2))
  have hS1_pos : 0 < S1 := (by norm_num : (0 : ℝ) < Real.exp (-(c0 * ((0 : ℤ) : ℝ) ^ 2))).trans_le
    ((summable_exp_neg_sq_int hc0).le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)
  set Kpref : ℝ := Real.pi ^ (-(n : ℝ) / 2) * Real.exp (1 / 3)
  set C : ℝ := 2 * Kpref * S1 ^ n * (volume.real (ball (0 : E) 1)) ^ (1 / 2 : ℝ) * 2 ^ |α| + 1
  refine ⟨C, by positivity, fun {T a} ha x₀ {t₀} ht₀ ht₀T ↦ ?_⟩
  by_cases hM_top : heatCarlesonInitialSeminorm α T a = ⊤
  · rw [hM_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  by_cases hint : Integrable (fun z : E ↦ TauCeti.heatKernel t₀ (x₀ - z) * a z) volume
  · set M : ℝ := (heatCarlesonInitialSeminorm α T a).toReal
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    set r : ℝ := Real.sqrt t₀; have hr : 0 < r := Real.sqrt_pos.mpr ht₀
    have hr2 : r ^ 2 = t₀ := Real.sq_sqrt ht₀.le
    have hrT : ENNReal.ofReal (r ^ 2) < T := by rwa [hr2]
    have hmaxn : 0 < max (n : ℝ) 1 := by positivity
    set h : ℝ := r / (2 * Real.sqrt (max (n : ℝ) 1))
    have hh : 0 < h := by positivity
    have hh2 : h ^ 2 = r ^ 2 / (4 * max (n : ℝ) 1) := by
      simp only [h]; rw [div_pow, mul_pow, Real.sq_sqrt hmaxn.le]; ring
    let iso : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
    have hnorm_sum (f : Fin n → ℝ) : ‖iso.symm (WithLp.toLp 2 f)‖ ^ 2 = ∑ i : Fin n, f i ^ 2 := by
      rw [iso.symm.norm_map, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    set center : (Fin n → ℤ) → E :=
      fun q ↦ x₀ + h • iso.symm (WithLp.toLp 2 fun i : Fin n ↦ (q i : ℝ))
    have hcover : (Set.univ : Set E) ⊆ ⋃ q : Fin n → ℤ, ball (center q) r := by
      intro y _
      set w : Fin n → ℝ := fun i ↦ iso (y - x₀) i
      refine mem_iUnion.mpr ⟨fun i ↦ ⌊w i / h⌋, ?_⟩
      rw [mem_ball, dist_eq_norm]
      have hdiff : y - center (fun i ↦ ⌊w i / h⌋) =
          h • iso.symm (WithLp.toLp 2 fun i : Fin n ↦ Int.fract (w i / h)) := by
        apply iso.injective
        rw [show y - center (fun i ↦ ⌊w i / h⌋) = (y - x₀) -
            h • iso.symm (WithLp.toLp 2 fun i : Fin n ↦ (⌊w i / h⌋ : ℝ)) by simp [center]; abel,
          map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply, map_smul,
          LinearIsometryEquiv.apply_symm_apply]
        ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Int.fract]
        change w i - h * (⌊w i / h⌋ : ℝ) = h * (w i / h - (⌊w i / h⌋ : ℝ))
        field_simp [hh.ne']
      rw [hdiff, norm_smul, Real.norm_of_nonneg hh.le]
      have hsq : (h * ‖iso.symm (WithLp.toLp 2 fun i : Fin n ↦ Int.fract (w i / h))‖) ^ 2 <
          r ^ 2 := by
        rw [mul_pow, hnorm_sum]
        have hsum_le : ∑ i : Fin n, (Int.fract (w i / h)) ^ 2 ≤ (n : ℝ) := by
          refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])
          nlinarith [Int.fract_nonneg (w i / h), Int.fract_lt_one (w i / h)]
        have h1 : h ^ 2 * ∑ i : Fin n, (Int.fract (w i / h)) ^ 2 ≤ r ^ 2 / 4 := by
          calc h ^ 2 * ∑ i : Fin n, (Int.fract (w i / h)) ^ 2
            _ ≤ h ^ 2 * max (n : ℝ) 1 :=
                mul_le_mul_of_nonneg_left (hsum_le.trans (le_max_left _ _)) (sq_nonneg h)
            _ = r ^ 2 / 4 := by rw [hh2]; field_simp [hmaxn.ne']
        nlinarith [sq_pos_of_pos hr]
      nlinarith [norm_nonneg (iso.symm (WithLp.toLp 2 fun i : Fin n ↦ Int.fract (w i / h)))]
    have hKbound (q : Fin n → ℤ) {s : ℝ} (hs : s ∈ Ioo (t₀ / 4) (3 * t₀ / 4)) {y : E}
        (hy : y ∈ ball (center q) r) :
        TauCeti.heatKernel (t₀ - s) (x₀ - y) ≤
          Kpref * r ^ (-(n : ℝ)) * Real.exp (-(c0 * ∑ i : Fin n, (q i : ℝ) ^ 2)) := by
      have hts_lo : r ^ 2 / 4 < t₀ - s := by linarith [hs.2, hr2]
      have hts_hi : t₀ - s < 3 * r ^ 2 / 4 := by linarith [hs.1, hr2]
      set qv : E := h • iso.symm (WithLp.toLp 2 fun i : Fin n ↦ (q i : ℝ))
      have hqv_sq : ‖qv‖ ^ 2 = (r ^ 2 / (4 * max (n : ℝ) 1)) * ∑ i : Fin n, (q i : ℝ) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hh.le, mul_pow, hnorm_sum, hh2]
      have hy_lt : ‖y - center q‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
      have hpar : ‖qv‖ ^ 2 ≤ 2 * ‖x₀ - y‖ ^ 2 + 2 * ‖y - center q‖ ^ 2 := by
        have hsum_vec : qv = (y - x₀) - (y - center q) := by simp [center, qv]
        have htri : ‖qv‖ ≤ ‖x₀ - y‖ + ‖y - center q‖ := by
          rw [hsum_vec, norm_sub_rev x₀ y]; exact norm_sub_le _ _
        nlinarith [sq_nonneg (‖x₀ - y‖ - ‖y - center q‖), norm_nonneg qv]
      have hexp_arg : -‖x₀ - y‖ ^ 2 / (4 * (t₀ - s)) ≤
          1 / 3 - c0 * ∑ i : Fin n, (q i : ℝ) ^ 2 := by
        have hxy_lo : ‖qv‖ ^ 2 / 2 - r ^ 2 ≤ ‖x₀ - y‖ ^ 2 := by
          nlinarith [norm_nonneg (y - center q), hy_lt]
        have h4ts : 0 < 4 * (t₀ - s) := by linarith [hts_lo, sq_pos_of_pos hr]
        have h1 : (‖qv‖ ^ 2 / 2 - r ^ 2) / (3 * r ^ 2) ≤ ‖x₀ - y‖ ^ 2 / (4 * (t₀ - s)) := by
          by_cases hpos : 0 ≤ ‖qv‖ ^ 2 / 2 - r ^ 2
          · exact (div_le_div_of_nonneg_left hpos h4ts (by linarith)).trans
              (div_le_div_of_nonneg_right hxy_lo h4ts.le)
          · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans
              (div_nonneg (sq_nonneg _) h4ts.le)
        have h2 : (‖qv‖ ^ 2 / 2 - r ^ 2) / (3 * r ^ 2) =
            c0 * (∑ i : Fin n, (q i : ℝ) ^ 2) - 1 / 3 := by
          rw [hqv_sq]; simp only [c0]; field_simp [(sq_pos_of_pos hr).ne', hmaxn.ne']; ring
        have hneg : -(‖x₀ - y‖ ^ 2 / (4 * (t₀ - s))) ≤
            1 / 3 - c0 * ∑ i : Fin n, (q i : ℝ) ^ 2 := by linarith
        simpa only [neg_div] using hneg
      have hpref : (4 * Real.pi * (t₀ - s)) ^ (-(n : ℝ) / 2) ≤
          Real.pi ^ (-(n : ℝ) / 2) * r ^ (-(n : ℝ)) := by
        have hbase : Real.pi * r ^ 2 ≤ 4 * Real.pi * (t₀ - s) := by nlinarith [Real.pi_pos, hts_lo]
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) hbase
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) zero_le_two)
          ).trans_eq ?_
        rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg r), ← Real.rpow_natCast r 2,
          ← Real.rpow_mul hr.le]; congr 2; ring
      rw [TauCeti.heatKernel_apply]
      calc (4 * Real.pi * (t₀ - s)) ^ (-(n : ℝ) / 2) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - s)))
        _ ≤ (Real.pi ^ (-(n : ℝ) / 2) * r ^ (-(n : ℝ))) *
              Real.exp (1 / 3 - c0 * ∑ i : Fin n, (q i : ℝ) ^ 2) :=
            mul_le_mul hpref (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
        _ = Kpref * r ^ (-(n : ℝ)) * Real.exp (-(c0 * ∑ i : Fin n, (q i : ℝ) ^ 2)) := by
            simp only [Kpref, sub_eq_add_neg, Real.exp_add]; ring
    have hbox_cs (q : Fin n → ℤ) :
        ∫⁻ s in Ioo (t₀ / 4) (3 * t₀ / 4), ∫⁻ y in ball (center q) r,
          ENNReal.ofReal |heatExtension a y s| ≤
        ENNReal.ofReal ((volume.real (ball (0 : E) 1)) ^ (1 / 2 : ℝ) * 2 ^ |α| *
          r ^ ((n : ℝ) + 1) * M) := by
      set μq : Measure (E × ℝ) :=
        (volume.restrict (ball (center q) r)).prod (volume.restrict (Ioo (0 : ℝ) (r ^ 2)))
      have hm_u : AEMeasurable (fun p : E × ℝ ↦
          ENNReal.ofReal (|heatExtension a p.1 p.2| * p.2 ^ (α / 2))) μq :=
        (((aestronglyMeasurable_heatExtension ha).norm.aemeasurable.mono_measure
          (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)).mul
          (continuous_snd.measurable.pow_const _).aemeasurable).ennreal_ofReal
      have hsub_Ioo : Ioo (t₀ / 4) (3 * t₀ / 4) ⊆ Ioo (0 : ℝ) (r ^ 2) := fun s hs ↦
        ⟨by linarith [hs.1], by linarith [hs.2, hr2]⟩
      have hweight (s : ℝ) (hs : s ∈ Ioo (t₀ / 4) (3 * t₀ / 4)) :
          1 ≤ (2 ^ |α| * r ^ (-α)) * s ^ (α / 2) := by
        have hs_pos : 0 < s := by linarith [hs.1]
        rcases le_total 0 α with hα0 | hα0
        · have h1 : (r ^ 2 / 4) ^ (α / 2) ≤ s ^ (α / 2) :=
            Real.rpow_le_rpow (by positivity) (by linarith [hs.1, hr2]) (by linarith)
          have h2 : (r ^ 2 / 4) ^ (α / 2) = r ^ α * (2 ^ |α|)⁻¹ := by
            rw [abs_of_nonneg hα0, Real.div_rpow (sq_nonneg r) (by positivity),
              ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, show ((2 : ℕ) : ℝ) * (α / 2) = α
                by ring, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
              ← Real.rpow_mul zero_le_two, show ((2 : ℕ) : ℝ) * (α / 2) = α by ring, div_eq_mul_inv]
          have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.rpow_nonneg zero_le_two |α|)
            (Real.rpow_nonneg hr.le (-α)))
          refine le_trans ?_ hmul; rw [h2]
          have hrp : r ^ (-α) * r ^ α = 1 := by
            rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
          have h2p : (2 : ℝ) ^ |α| * ((2 : ℝ) ^ |α|)⁻¹ = 1 :=
            mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two _).ne'
          exact ((by rw [h2p, hrp, mul_one] :
              (1 : ℝ) = ((2 : ℝ) ^ |α| * ((2 : ℝ) ^ |α|)⁻¹) * (r ^ (-α) * r ^ α)).trans
            (by ring)).le
        · have h1 : (r ^ 2) ^ (α / 2) ≤ s ^ (α / 2) :=
            Real.rpow_le_rpow_of_nonpos hs_pos (by linarith [hs.2, hr2]) (by linarith)
          have h2 : (r ^ 2) ^ (α / 2) = r ^ α := by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; congr 1; ring
          have h2ge : (1 : ℝ) ≤ 2 ^ |α| := Real.one_le_rpow one_le_two (abs_nonneg α)
          have hmul := mul_le_mul h2ge (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr.le (-α)))
            (by positivity) (by positivity)
          rw [h2, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
          simpa [mul_assoc] using hmul
      have hstep1 : ∫⁻ s in Ioo (t₀ / 4) (3 * t₀ / 4), ∫⁻ y in ball (center q) r,
            ENNReal.ofReal |heatExtension a y s| ≤
          ENNReal.ofReal (2 ^ |α| * r ^ (-α)) *
            ∫⁻ p, ENNReal.ofReal (|heatExtension a p.1 p.2| * p.2 ^ (α / 2)) * 1 ∂μq := by
        rw [lintegral_prod_symm (f := fun p : E × ℝ ↦
            ENNReal.ofReal (|heatExtension a p.1 p.2| * p.2 ^ (α / 2)) * 1)
            (hm_u.mul aemeasurable_const),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_).trans
          (lintegral_mono' (Measure.restrict_mono hsub_Ioo le_rfl) le_rfl)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_ball fun y _ ↦ ?_
        dsimp only; rw [mul_one, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |heatExtension a y s| = 1 * |heatExtension a y s| := (one_mul _).symm
          _ ≤ ((2 ^ |α| * r ^ (-α)) * s ^ (α / 2)) * |heatExtension a y s| :=
              mul_le_mul_of_nonneg_right (hweight s hs) (abs_nonneg _)
          _ = 2 ^ |α| * r ^ (-α) * (|heatExtension a y s| * s ^ (α / 2)) := by ring
      have hL2 : (∫⁻ p, ENNReal.ofReal (|heatExtension a p.1 p.2| * p.2 ^ (α / 2)) ^ (2 : ℝ) ∂μq) ^
            (1 / 2 : ℝ) ≤ ENNReal.ofReal (r ^ (α + (n : ℝ) / 2) * M) := by
        have heq : ∫⁻ p, ENNReal.ofReal (|heatExtension a p.1 p.2| * p.2 ^ (α / 2)) ^ (2 : ℝ) ∂μq =
            ∫⁻ s in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball (center q) r,
              ENNReal.ofReal (|heatExtension a y s| ^ 2 * s ^ α) := by
          rw [lintegral_prod_symm _ (hm_u.pow_const _)]
          refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
            setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
          dsimp only
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg _)
              (Real.rpow_nonneg hs.1.le _)) zero_le_two,
            Real.rpow_two, mul_pow, ← Real.rpow_two (s ^ (α / 2)), ← Real.rpow_mul hs.1.le,
            show α / 2 * 2 = α by ring]
        rw [heq]
        have hcar := le_heatCarlesonInitialSeminorm_sq (α := α) (T := T) (f := a) (center q) hr hrT
        rw [← ENNReal.ofReal_toReal hM_top, ← ENNReal.ofReal_pow hM_nn 2] at hcar
        have hmul := mul_le_mul_right hcar (ENNReal.ofReal (r ^ (2 * α + (n : ℝ))))
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr,
          add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)] at hmul
        refine (ENNReal.rpow_le_rpow hmul (by positivity : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (Real.rpow_nonneg hr.le _) (sq_nonneg M), ← Real.rpow_natCast M 2,
          ← Real.rpow_mul hM_nn, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_mul hr.le]
        congr 3; ring
      have hvol1 : (∫⁻ _ : E × ℝ, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μq) ^ (1 / 2 : ℝ) =
          ENNReal.ofReal ((volume.real (ball (0 : E) 1)) ^ (1 / 2 : ℝ) *
            r ^ ((n : ℝ) / 2 + 1)) := by
        simp only [ENNReal.one_rpow, lintegral_const, one_mul]
        rw [show μq Set.univ = (volume (ball (center q) r)) * (volume (Ioo (0 : ℝ) (r ^ 2))) from by
          rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
            Measure.restrict_apply_univ]]
        rw [Measure.addHaar_ball_of_pos volume (center q) hr, Real.volume_Ioo, sub_zero,
          ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← measureReal_def,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (sq_nonneg r),
          Real.mul_rpow (by positivity) measureReal_nonneg,
          ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r 2,
          ← Real.rpow_mul hr.le]
        congr 1; rw [mul_comm (r ^ _), mul_assoc, ← Real.rpow_add hr]; congr 2; ring
      refine hstep1.trans ((mul_le_mul_right
        ((ENNReal.lintegral_mul_le_Lp_mul_Lq μq Real.HolderConjugate.two_two hm_u
          aemeasurable_const).trans (mul_le_mul' hL2 hvol1.le)) _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr.le _) hM_nn),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hrpow :
          r ^ (-α) * r ^ (α + (n : ℝ) / 2) * r ^ ((n : ℝ) / 2 + 1) = r ^ ((n : ℝ) + 1) := by
        rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
      linear_combination ((volume.real (ball (0 : E) 1)) ^ (1 / 2 : ℝ) * 2 ^ |α| * M) * hrpow
    have hpoint (s : ℝ) (hs : s ∈ Ioo (t₀ / 4) (3 * t₀ / 4)) :
        ENNReal.ofReal |heatExtension a x₀ t₀| ≤
          ∫⁻ y : E, ENNReal.ofReal (TauCeti.heatKernel (t₀ - s) (x₀ - y) *
            |heatExtension a y s|) := by
      have hs_pos : 0 < s := by linarith [hs.1]
      have hts_pos : 0 < t₀ - s := by linarith [hs.2]
      rw [heatExtension_semigroup_of_integrable hs_pos (by linarith [hs.2]) hint]
      have houter : ENNReal.ofReal |∫ y : E, TauCeti.heatKernel (t₀ - s) (x₀ - y) *
            heatExtension a y s| ≤
          ∫⁻ y : E, ‖TauCeti.heatKernel (t₀ - s) (x₀ - y) * heatExtension a y s‖ₑ := by
        simpa only [Real.eNorm_eq_ofReal_abs] using eNorm_integral_le_lintegral_eNorm
          (fun y : E ↦ TauCeti.heatKernel (t₀ - s) (x₀ - y) * heatExtension a y s)
      refine houter.trans (lintegral_mono fun y ↦ ?_)
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos hts_pos _)]
    have hmeas_q (q : Fin n → ℤ) :
        AEMeasurable (fun p : ℝ × E ↦ (ball (center q) r).indicator
          (fun y ↦ ENNReal.ofReal (Kpref * r ^ (-(n : ℝ)) *
            Real.exp (-(c0 * ∑ i : Fin n, (q i : ℝ) ^ 2))) *
            ENNReal.ofReal |heatExtension a y p.1|) p.2)
          ((volume.restrict (Ioo (t₀ / 4) (3 * t₀ / 4))).prod volume) := by
      have hmu : AEMeasurable (fun p : ℝ × E ↦ |heatExtension a p.2 p.1|)
          ((volume.restrict (Ioo (t₀ / 4) (3 * t₀ / 4))).prod volume) :=
        (aestronglyMeasurable_heatExtension ha).norm.aemeasurable.prod_swap.mono_measure
          (Measure.prod_mono Measure.restrict_le_self le_rfl)
      rw [show (fun p : ℝ × E ↦ (ball (center q) r).indicator
            (fun y ↦ ENNReal.ofReal (Kpref * r ^ (-(n : ℝ)) *
              Real.exp (-(c0 * ∑ i : Fin n, (q i : ℝ) ^ 2))) *
              ENNReal.ofReal |heatExtension a y p.1|) p.2) =
          (Set.univ ×ˢ ball (center q) r).indicator (fun p : ℝ × E ↦
            ENNReal.ofReal (Kpref * r ^ (-(n : ℝ)) *
              Real.exp (-(c0 * ∑ i : Fin n, (q i : ℝ) ^ 2))) *
              ENNReal.ofReal |heatExtension a p.2 p.1|) from by
            ext ⟨s, y⟩; by_cases hy : y ∈ ball (center q) r <;> simp [hy]]
      exact (aemeasurable_const.mul hmu.ennreal_ofReal).indicator
        (MeasurableSet.prod MeasurableSet.univ measurableSet_ball)
    have havg : ENNReal.ofReal (t₀ / 2) * ENNReal.ofReal |heatExtension a x₀ t₀| ≤
        ENNReal.ofReal (Kpref * S1 ^ n * (volume.real (ball (0 : E) 1)) ^ (1 / 2 : ℝ) *
          2 ^ |α| * r * M) := by
      calc ENNReal.ofReal (t₀ / 2) * ENNReal.ofReal |heatExtension a x₀ t₀|
        _ = ∫⁻ _ in Ioo (t₀ / 4) (3 * t₀ / 4), ENNReal.ofReal |heatExtension a x₀ t₀| := by
            rw [setLIntegral_const, Real.volume_Ioo, mul_comm]; congr 2; ring
        _ ≤ ∫⁻ s in Ioo (t₀ / 4) (3 * t₀ / 4), ∫⁻ y : E,
              ENNReal.ofReal (TauCeti.heatKernel (t₀ - s) (x₀ - y) * |heatExtension a y s|) :=
            setLIntegral_mono' (μ := (volume : Measure ℝ)) measurableSet_Ioo hpoint
        _ ≤ ∫⁻ s in Ioo (t₀ / 4) (3 * t₀ / 4), ∫⁻ y : E, ∑' q : Fin n → ℤ,
              (ball (center q) r).indicator (fun z ↦ ENNReal.ofReal (Kpref * r ^ (-(n : ℝ)) *
                Real.exp (-(c0 * ∑ i : Fin n, (q i : ℝ) ^ 2))) *
                ENNReal.ofReal |heatExtension a z s|) y :=
            setLIntegral_mono' (μ := (volume : Measure ℝ)) measurableSet_Ioo fun s hs ↦
              lintegral_mono fun y ↦ by
                obtain ⟨q, hq⟩ := mem_iUnion.mp (hcover (mem_univ y))
                refine le_trans ?_ (le_tsum _ q)
                rw [indicator_of_mem hq, ← ENNReal.ofReal_mul (by positivity)]
                exact ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_right (hKbound q hs hq) (abs_nonneg _))
        _ = ∑' q : Fin n → ℤ, ENNReal.ofReal (Kpref * r ^ (-(n : ℝ)) *
              Real.exp (-(c0 * ∑ i : Fin n, (q i : ℝ) ^ 2))) *
              ∫⁻ s in Ioo (t₀ / 4) (3 * t₀ / 4), ∫⁻ y in ball (center q) r,
                ENNReal.ofReal |heatExtension a y s| := by
            rw [← lintegral_prod _ (AEMeasurable.tsum hmeas_q), lintegral_tsum hmeas_q]
            refine tsum_congr fun q ↦ ?_
            rw [lintegral_prod _ (hmeas_q q)]
            simp_rw [lintegral_indicator measurableSet_ball,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ∑' q : Fin n → ℤ, ENNReal.ofReal (Kpref *
              (volume.real (ball (0 : E) 1)) ^ (1 / 2 : ℝ) * 2 ^ |α| * r * M) *
              ENNReal.ofReal (Real.exp (-(c0 * ∑ i : Fin n, (q i : ℝ) ^ 2))) := by
            refine tsum_le_tsum fun q ↦ (mul_le_mul_right (hbox_cs q) _).trans_eq ?_
            rw [← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hM_nn)]; congr 1
            have hrp : r ^ (-(n : ℝ)) * r ^ ((n : ℝ) + 1) = r := by
              rw [← Real.rpow_add hr, show -(n : ℝ) + ((n : ℝ) + 1) = 1 by ring, Real.rpow_one]
            linear_combination (Kpref * (volume.real (ball (0 : E) 1)) ^ (1 / 2 : ℝ) *
              2 ^ |α| * M * Real.exp (-(c0 * ∑ i : Fin n, (q i : ℝ) ^ 2))) * hrp
        _ = ENNReal.ofReal (Kpref * S1 ^ n * (volume.real (ball (0 : E) 1)) ^ (1 / 2 : ℝ) *
              2 ^ |α| * r * M) := by
            rw [ENNReal.tsum_mul_left, tsum_exp_neg_sq_fin hc0 n,
              ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hM_nn)]; congr 1; ring
    have hreal : (t₀ / 2) * |heatExtension a x₀ t₀| ≤
        Kpref * S1 ^ n * (volume.real (ball (0 : E) 1)) ^ (1 / 2 : ℝ) * 2 ^ |α| * r * M := by
      rw [← ENNReal.ofReal_mul (by positivity)] at havg
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hM_nn)).mp havg
    have hfin : Real.sqrt t₀ * |heatExtension a x₀ t₀| ≤ C * M := by
      have hmul := mul_le_mul_of_nonneg_left hreal (show (0 : ℝ) ≤ 2 / r by positivity)
      have hlhs : (2 / r) * ((t₀ / 2) * |heatExtension a x₀ t₀|) =
          Real.sqrt t₀ * |heatExtension a x₀ t₀| := by
        change (2 / r) * ((t₀ / 2) * |heatExtension a x₀ t₀|) = r * |heatExtension a x₀ t₀|
        rw [← hr2]; field_simp [hr.ne']
      have hrhs : (2 / r) * (Kpref * S1 ^ n * (volume.real (ball (0 : E) 1)) ^ (1 / 2 : ℝ) *
          2 ^ |α| * r * M) =
          (2 * Kpref * S1 ^ n * (volume.real (ball (0 : E) 1)) ^ (1 / 2 : ℝ) * 2 ^ |α|) * M := by
        field_simp [hr.ne']
      rw [hlhs, hrhs] at hmul; linarith [hM_nn]
    rw [← ENNReal.ofReal_toReal hM_top, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hfin
  · rw [heatExtension_def, integral_undef hint, abs_zero, mul_zero, ENNReal.ofReal_zero]
    exact zero_le

/-- **Unconditional scalar linear heat Carleson-to-Kato bound**
(`\label{prop:uhc-ns-scaling}`(iii)): for every `α : ℝ`, there exists `C₀ > 0` (independent of `T`)
such that `‖e^{tΔ} a‖_{X_{n + 2α, T}} ≤ C₀ ‖a‖_{n + 2α, -1, T}` for measurable `a` and `T`. -/
theorem exists_katoSolutionSeminorm_heatExtension_le (α : ℝ) :
    ∃ C₀ > 0, ∀ (T : ℝ≥0∞) {a : E → ℝ}, AEStronglyMeasurable a volume →
      katoSolutionSeminorm α T (heatExtension a) ≤
        ENNReal.ofReal C₀ * heatCarlesonInitialSeminorm α T a := by
  obtain ⟨C, hC, hsup⟩ := exists_sqrt_mul_abs_heatExtension_le (E := E) α
  refine ⟨C + 1, by positivity, fun T {a} ha ↦ ?_⟩
  refine (katoSolutionSeminorm_le_add (α := α) (T := T)
    (C₁ := ENNReal.ofReal C * heatCarlesonInitialSeminorm α T a)
    (C₂ := heatCarlesonInitialSeminorm α T a) (u := heatExtension a)
    (fun x t ht htT ↦ hsup ha x ht htT)
    (fun x₀ r hr hrT ↦ le_heatCarlesonInitialSeminorm_sq x₀ hr hrT)).trans_eq ?_
  rw [ENNReal.ofReal_add hC.le zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]

/-- **Unconditional vector linear heat Carleson-to-Kato bound**
(`\label{prop:uhc-ns-scaling}`(iii)): for every `α : ℝ` and `m : ℕ`, there exists `C₀ > 0`
(independent of `T`) such that `‖e^{tΔ} a‖_{X_{n + 2α, T}} ≤ C₀ ‖a‖_{n + 2α, -1, T}`. -/
theorem exists_vecKatoSolutionSeminorm_vecHeatExtension_le {m : ℕ} (α : ℝ) :
    ∃ C₀ > 0, ∀ (T : ℝ≥0∞) {a : E → EuclideanSpace ℝ (Fin m)}, AEStronglyMeasurable a volume →
      vecKatoSolutionSeminorm α T (vecHeatExtension a) ≤
        ENNReal.ofReal C₀ * vecHeatCarlesonInitialSeminorm α T a := by
  obtain ⟨C₀, hC₀, hscalar⟩ := exists_katoSolutionSeminorm_heatExtension_le (E := E) α
  refine ⟨C₀, hC₀, fun T {a} ha ↦ ?_⟩
  rw [vecKatoSolutionSeminorm_def, vecHeatCarlesonInitialSeminorm_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    hscalar T ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable ha)

private lemma lintegral_parabolicBox_le_of_iSup_sqrt {α : ℝ} (hα : 0 < α) {T M : ℝ≥0∞}
    {u : E → ℝ → ℝ} (hu : ∀ (x : E) (t : ℝ), 0 < t → ENNReal.ofReal t < T →
      ENNReal.ofReal (Real.sqrt t * |u x t|) ≤ M)
    (x₀ : E) {r : ℝ} (hr : 0 < r) (hrT : ENNReal.ofReal (r ^ 2) < T) :
    ENNReal.ofReal (r ^ (-(2 * α + (finrank ℝ E : ℝ)))) *
        ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r, ENNReal.ofReal (|u y t| ^ 2 * t ^ α) ≤
      ENNReal.ofReal (volume.real (ball (0 : E) 1) / α) * M ^ 2 := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hpt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (r ^ 2)) (y : E) :
      ENNReal.ofReal (|u y t| ^ 2 * t ^ α) ≤ ENNReal.ofReal (t ^ (α - 1)) * M ^ 2 := by
    have h1 := hu y t ht.1 ((ENNReal.ofReal_le_ofReal ht.2.le).trans_lt hrT)
    have hsq : ENNReal.ofReal (t * |u y t| ^ 2) ≤ M ^ 2 := by
      have h2 := mul_le_mul' h1 h1
      rwa [← ENNReal.ofReal_mul (by positivity), ← sq, mul_pow, Real.sq_sqrt ht.1.le, ← sq] at h2
    rw [show |u y t| ^ 2 * t ^ α = t ^ (α - 1) * (t * |u y t| ^ 2) from by
        have htα : t ^ (α - 1) * t = t ^ α := by rw [← Real.rpow_add_one ht.1.ne', sub_add_cancel]
        linear_combination |u y t| ^ 2 * htα.symm,
      ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    exact mul_le_mul_right hsq _
  have hvol : volume (ball x₀ r) = ENNReal.ofReal (r ^ n * volume.real (ball (0 : E) 1)) := by
    rw [Measure.addHaar_ball_of_pos volume x₀ hr, ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_natCast r, measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hint_t : ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (t ^ (α - 1)) =
      ENNReal.ofReal (r ^ (2 * α) / α) := by
    have hI := intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := r ^ 2) (r := α - 1) (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (sq_nonneg r)).mp hI)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _)]
    congr 1
    have hval := integral_rpow (a := 0) (b := r ^ 2) (r := α - 1) (Or.inl (by linarith))
    rw [sub_add_cancel, Real.zero_rpow hα.ne', sub_zero,
      show (r ^ 2) ^ α = r ^ (2 * α) from by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; norm_cast] at hval
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (sq_nonneg r), hval]
  calc ENNReal.ofReal (r ^ (-(2 * α + n))) *
        ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ y in ball x₀ r, ENNReal.ofReal (|u y t| ^ 2 * t ^ α)
    _ ≤ ENNReal.ofReal (r ^ (-(2 * α + n))) *
        ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ∫⁻ _ in ball x₀ r, ENNReal.ofReal (t ^ (α - 1)) * M ^ 2 :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t ht ↦
          setLIntegral_mono' measurableSet_ball fun y _ ↦ hpt t ht y) _
    _ = ENNReal.ofReal (r ^ (-(2 * α + n))) *
        (ENNReal.ofReal (r ^ n * volume.real (ball (0 : E) 1)) *
          (ENNReal.ofReal (r ^ (2 * α) / α) * M ^ 2)) := by
        simp only [setLIntegral_const, hvol]
        rw [lintegral_mul_const _ (by fun_prop), lintegral_mul_const _ (by fun_prop), hint_t]; ring
    _ = ENNReal.ofReal (volume.real (ball (0 : E) 1) / α) * M ^ 2 := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]; congr 2
        have hpow : r ^ (-(2 * α + n)) * r ^ n * r ^ (2 * α) = 1 := by
          rw [← Real.rpow_add hr, ← Real.rpow_add hr,
            show -(2 * α + n) + n + 2 * α = 0 by ring, Real.rpow_zero]
        linear_combination (volume.real (ball (0 : E) 1) / α) * hpow

/-- **Kato norm comparison for `α > 0`** (`\label{prop:uhc-ns-scaling}`(iii), scalar):
`‖u‖_{X_{n + 2α, T}} ≤ (1 + √(ω_n / α)) sup_{x, 0 < t < T} √t |u(x, t)|`, independent of `T`. -/
theorem katoSolutionSeminorm_le_of_iSup_sqrt {α : ℝ} (hα : 0 < α) (T : ℝ≥0∞) (u : E → ℝ → ℝ) :
    katoSolutionSeminorm α T u ≤
      ENNReal.ofReal (1 + Real.sqrt (volume.real (ball (0 : E) 1) / α)) *
        (⨆ (x : E) (t : ℝ) (_ : 0 < t) (_ : ENNReal.ofReal t < T),
          ENNReal.ofReal (Real.sqrt t * |u x t|)) := by
  set M := ⨆ (x : E) (t : ℝ) (_ : 0 < t) (_ : ENNReal.ofReal t < T),
    ENNReal.ofReal (Real.sqrt t * |u x t|)
  set C := Real.sqrt (volume.real (ball (0 : E) 1) / α)
  refine (katoSolutionSeminorm_le_add (α := α) (T := T) (C₁ := M)
    (C₂ := ENNReal.ofReal C * M) (u := u)
    (fun x t ht htT ↦ le_iSup₂_of_le x t (le_iSup₂_of_le ht htT le_rfl))
    (fun x₀ r hr hrT ↦ by
      rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      exact lintegral_parabolicBox_le_of_iSup_sqrt hα
        (fun x t ht htT ↦ le_iSup₂_of_le x t (le_iSup₂_of_le ht htT le_rfl)) x₀ hr hrT)).trans_eq ?_
  rw [ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _), ENNReal.ofReal_one, add_mul, one_mul]

/-- **Kato norm comparison for `α > 0`** (`\label{prop:uhc-ns-scaling}`(iii), vector). -/
theorem vecKatoSolutionSeminorm_le_of_iSup_sqrt {m : ℕ} {α : ℝ} (hα : 0 < α) (T : ℝ≥0∞)
    (u : E → ℝ → EuclideanSpace ℝ (Fin m)) :
    vecKatoSolutionSeminorm α T u ≤
      ENNReal.ofReal (1 + Real.sqrt (volume.real (ball (0 : E) 1) / α)) *
        ∑ j : Fin m, ⨆ (x : E) (t : ℝ) (_ : 0 < t) (_ : ENNReal.ofReal t < T),
          ENNReal.ofReal (Real.sqrt t * |u x t j|) := by
  rw [vecKatoSolutionSeminorm_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ katoSolutionSeminorm_le_of_iSup_sqrt hα T (fun y t ↦ u y t j)

/-- **Vector heat-Carleson / Besov embedding for `α > 0`**:
`vecHeatCarlesonInitialSeminorm α T a ≤ √(ω_n / α) * vecHomBesovNegOneInftySeminorm a`. -/
theorem vecHeatCarlesonInitialSeminorm_le_vecHomBesovNegOneInftySeminorm {m : ℕ} {α : ℝ}
    (hα : 0 < α) (T : ℝ≥0∞) (a : E → EuclideanSpace ℝ (Fin m)) :
    vecHeatCarlesonInitialSeminorm α T a ≤
      ENNReal.ofReal (Real.sqrt (volume.real (ball (0 : E) 1) / α)) *
        vecHomBesovNegOneInftySeminorm a := by
  set C := Real.sqrt (volume.real (ball (0 : E) 1) / α)
  rw [vecHeatCarlesonInitialSeminorm_def, vecHomBesovNegOneInftySeminorm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsq : heatCarlesonInitialSeminorm α T (fun y ↦ a y j) ^ 2 ≤
      (ENNReal.ofReal C * homBesovNegOneInftySeminorm (fun y ↦ a y j)) ^ 2 := by
    rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    exact heatCarlesonInitialSeminorm_sq_le_iff.mpr fun x₀ r hr hrT ↦
      lintegral_parabolicBox_le_of_iSup_sqrt hα
        (fun x t ht _ ↦ le_homBesovNegOneInftySeminorm x ht) x₀ hr hrT
  simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] using
    ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)

end ScalarAndVectorSpaces
end MeasureTheory
