/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Tempered Measures and Etheridge's `M_p` Topology

This module develops `p`-tempered Borel measures on `EuclideanSpace ℝ (Fin d)` and Etheridge's
`M_p`-topology used in the construction and analysis of super-Brownian motion with infinite-mass
initial conditions, proved unconditionally under standard Lean axioms:

* the tempered weight `PaperLib.MeasureTheory.temperedWeight p x = (1 + ‖x‖ ^ 2) ^ (-p / 2)`,
  with positivity, monotonicity in the exponent, Peetre submultiplicativity (via
  `TauCeti.one_add_norm_add_sq_rpow_le_mul`), Lebesgue integrability for `p > d`, and the sharp
  non-integrability threshold `p ≤ d` for `d ≥ 1` (via
  `TauCeti.not_integrableOn_rpow_neg_one_add_norm_sq`);
* the predicate `PaperLib.MeasureTheory.IsTemperedMeasure p μ` (locally finite Borel measures for
  which `temperedWeight p` is integrable), monotonicity in `p`, closure under restriction,
  scaling, and addition, integrability of `C_c(ℝ^d) + ℝ φ_p` test functions, finite measures
  (`p ≥ 0`), Lebesgue volume (`p > d`), and the sharp threshold for `volume`;
* the bundled space `PaperLib.MeasureTheory.TemperedMeasure d p` equipped with Etheridge's
  `M_p`-topology induced by integration against `g + α * temperedWeight p` for
  `g ∈ C_c(ℝ^d, ℝ)` and `α ∈ ℝ`, continuity of pairing functionals,
  `tendsto_temperedMeasure_iff`, and `T2Space`;
* heat-kernel integrability and uniform weighted domination
  `∫ y, K_t(x - y) * temperedWeight p y ≤ C * temperedWeight p x` for `p ≥ 0` and `t > 0`.

## Main definitions

* `PaperLib.MeasureTheory.temperedWeight`: the polynomial tempered weight
  `φ_p(x) = (1 + ‖x‖ ^ 2) ^ (-p / 2)` on `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.MeasureTheory.IsTemperedMeasure`: predicate that a Borel measure is locally finite and
  integrates `temperedWeight p`.
* `PaperLib.MeasureTheory.TemperedMeasure`: bundled space `M_p` of `p`-tempered measures equipped
  with Etheridge's `M_p`-topology (`instTopologicalSpaceTemperedMeasure`), `0`, `+`, `ℝ≥0`-scaling,
  and `TemperedMeasure.dirac`.

## Main results

* `PaperLib.MeasureTheory.temperedWeight_anti_exp`, `PaperLib.MeasureTheory.temperedWeight_add_le`,
  `PaperLib.MeasureTheory.temperedWeight_sub_le`,
  `PaperLib.MeasureTheory.temperedWeight_le_mul_sub`: exponent monotonicity and Peetre
  submultiplicativity inequalities.
* `PaperLib.MeasureTheory.integrable_temperedWeight`,
  `PaperLib.MeasureTheory.not_integrable_temperedWeight_of_le`,
  `PaperLib.MeasureTheory.integrable_temperedWeight_iff`,
  `PaperLib.MeasureTheory.not_integrable_temperedWeight_zero`: sharp Lebesgue integrability
  threshold `p > d` for `d ≥ 1`.
* `PaperLib.MeasureTheory.IsTemperedMeasure.mono_exp`,
  `PaperLib.MeasureTheory.isTemperedMeasure_of_isFiniteMeasure`,
  `PaperLib.MeasureTheory.isTemperedMeasure_volume_iff`,
  `PaperLib.MeasureTheory.IsTemperedMeasure.restrict`,
  `PaperLib.MeasureTheory.IsTemperedMeasure.smul`,
  `PaperLib.MeasureTheory.IsTemperedMeasure.add`,
  `PaperLib.MeasureTheory.IsTemperedMeasure.integrable_add_mul_temperedWeight`,
  `PaperLib.MeasureTheory.not_isTemperedMeasure_volume_zero`: cone closure, inclusions, test
  function integrability, and sharpness at `p ≤ d`.
* `PaperLib.MeasureTheory.continuous_integral_add_mul_temperedWeight`,
  `PaperLib.MeasureTheory.tendsto_temperedMeasure_iff`,
  `PaperLib.MeasureTheory.instT2SpaceTemperedMeasure`: pairing continuity, convergence criterion,
  and Hausdorff property of Etheridge's `M_p`-topology.
* `PaperLib.MeasureTheory.integrable_heatKernel_sub_mul_temperedWeight`,
  `PaperLib.MeasureTheory.exists_integral_heatKernel_sub_mul_temperedWeight_le`: heat-kernel
  integrability and uniform weighted domination.

## References

* A. M. Etheridge, *An Introduction to Superprocesses*, University Lecture Series, Vol. 20,
  American Mathematical Society, Providence, RI, 2000, p. 23, doi:10.1090/ulect/020.
* I. Iscoe, *A weighted occupation time for a class of measured-valued branching processes*,
  Probab. Theory Relat. Fields **71** (1986), no. 1, 85–116, doi:10.1007/bf00366274.
* N. Konno and T. Shiga, *Stochastic partial differential equations for some measure-valued
  diffusions*, Probab. Theory Relat. Fields **79** (1988), no. 2, 201–225, doi:10.1007/bf00320919.
* D. A. Dawson, *Measure-valued Markov processes*, École d'Été de Probabilités de Saint-Flour
  XXI — 1991, Lecture Notes in Mathematics, Vol. 1541, Springer, Berlin, 1993, pp. 1–260,
  doi:10.1007/bfb0084190.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling, Vol. 99, Springer Nature Switzerland, Cham, 2021, doi:10.1007/978-3-030-61871-1,
  ISBN 978-3-030-61871-1.
-/

public section

open MeasureTheory Filter Function Real Set Topology
open scoped CompactlySupported ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Tempered weight and Peetre inequalities -/

section TemperedWeight

/-- The polynomial tempered weight `φ_p(x) = (1 + ‖x‖ ^ 2) ^ (-p / 2)` on `ℝ^d`. -/
@[expose]
noncomputable def temperedWeight {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-p / 2)

/-- Function-level definitional formula for `PaperLib.MeasureTheory.temperedWeight`. -/
theorem temperedWeight_def {d : ℕ} (p : ℝ) :
    temperedWeight (d := d) p = fun x ↦ (1 + ‖x‖ ^ 2) ^ (-p / 2) := rfl

/-- Pointwise definitional formula for `PaperLib.MeasureTheory.temperedWeight`. -/
theorem temperedWeight_apply {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    temperedWeight p x = (1 + ‖x‖ ^ 2) ^ (-p / 2) := rfl

/-- At the origin, `temperedWeight p 0 = 1` for every exponent `p`. -/
@[simp, grind =]
theorem temperedWeight_zero_point {d : ℕ} (p : ℝ) :
    temperedWeight (d := d) p 0 = 1 := by
  simp [temperedWeight_apply]

/-- For exponent `0`, `temperedWeight 0 x = 1` identically. -/
@[simp, grind =]
theorem temperedWeight_zero_exp {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    temperedWeight 0 x = 1 := by
  simp [temperedWeight_apply]

/-- The tempered weight is strictly positive everywhere. -/
theorem temperedWeight_pos {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < temperedWeight p x := by
  rw [temperedWeight_apply]
  positivity

/-- The tempered weight is nonnegative everywhere. -/
theorem temperedWeight_nonneg {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ temperedWeight p x :=
  (temperedWeight_pos p x).le

/-- For `0 ≤ p`, the tempered weight is bounded above by `1`. -/
theorem temperedWeight_le_one {d : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (x : EuclideanSpace ℝ (Fin d)) : temperedWeight p x ≤ 1 := by
  rw [temperedWeight_apply]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)

/-- The tempered weight is radial, hence invariant under negation. -/
@[simp, grind =]
theorem temperedWeight_neg {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    temperedWeight p (-x) = temperedWeight p x := by
  simp [temperedWeight_apply]

/-- Continuity of `temperedWeight p`. -/
@[fun_prop]
theorem continuous_temperedWeight {d : ℕ} (p : ℝ) :
    Continuous (temperedWeight (d := d) p) := by
  rw [temperedWeight_def]
  refine Continuous.rpow (continuous_const.add (continuous_norm.pow 2)) continuous_const ?_
  intro x
  left
  positivity

/-- Measurability of `temperedWeight p`. -/
@[fun_prop]
theorem measurable_temperedWeight {d : ℕ} (p : ℝ) :
    Measurable (temperedWeight (d := d) p) :=
  (continuous_temperedWeight p).measurable

/-- Monotonicity of `temperedWeight` in the exponent: larger `p` gives smaller weight. -/
@[gcongr]
theorem temperedWeight_anti_exp {d : ℕ} {p q : ℝ} (hpq : p ≤ q)
    (x : EuclideanSpace ℝ (Fin d)) : temperedWeight q x ≤ temperedWeight p x := by
  rw [temperedWeight_apply, temperedWeight_apply]
  exact Real.rpow_le_rpow_of_exponent_le
    (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)

/-- Elementary Peetre quadratic bound `1 + ‖x‖² ≤ 2 (1 + ‖y‖²) (1 + ‖x + y‖²)` on `ℝ^d`. -/
theorem one_add_norm_sq_le_two_mul {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    1 + ‖x‖ ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) * (1 + ‖x + y‖ ^ 2) := by
  have hnorm : ‖x‖ ^ 2 ≤ 2 * ‖x + y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    have htri : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (x + y) y
    have hsq := pow_le_pow_left₀ (norm_nonneg x) htri 2
    nlinarith [sq_nonneg (‖x + y‖ - ‖y‖)]
  nlinarith [sq_nonneg ‖y‖, sq_nonneg ‖x + y‖]

/-- **Peetre submultiplicativity (addition)**: for `0 ≤ p`,
`temperedWeight p (x + y) ≤ 2 ^ (p / 2) * (1 + ‖y‖ ^ 2) ^ (p / 2) * temperedWeight p x`. -/
theorem temperedWeight_add_le {d : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (x y : EuclideanSpace ℝ (Fin d)) :
    temperedWeight p (x + y) ≤
      (2 : ℝ) ^ (p / 2) * (1 + ‖y‖ ^ 2) ^ (p / 2) * temperedWeight p x := by
  have h := TauCeti.one_add_norm_add_sq_rpow_le_mul (-p) x y
  rw [abs_neg, abs_of_nonneg hp] at h
  simpa only [temperedWeight_apply] using h.trans_eq (by ring)

/-- **Peetre submultiplicativity (subtraction)**: for `0 ≤ p`,
`temperedWeight p (x - y) ≤ 2 ^ (p / 2) * (1 + ‖y‖ ^ 2) ^ (p / 2) * temperedWeight p x`. -/
theorem temperedWeight_sub_le {d : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (x y : EuclideanSpace ℝ (Fin d)) :
    temperedWeight p (x - y) ≤
      (2 : ℝ) ^ (p / 2) * (1 + ‖y‖ ^ 2) ^ (p / 2) * temperedWeight p x := by
  simpa only [sub_eq_add_neg, norm_neg] using temperedWeight_add_le hp x (-y)

/-- **Symmetric Peetre inequality**: for `0 ≤ p`,
`temperedWeight p y ≤ 2 ^ (p / 2) * (1 + ‖x - y‖ ^ 2) ^ (p / 2) * temperedWeight p x`. -/
theorem temperedWeight_le_mul_sub {d : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (x y : EuclideanSpace ℝ (Fin d)) :
    temperedWeight p y ≤
      (2 : ℝ) ^ (p / 2) * (1 + ‖x - y‖ ^ 2) ^ (p / 2) * temperedWeight p x := by
  simpa only [sub_sub_cancel] using temperedWeight_sub_le hp x (x - y)

end TemperedWeight

/-! ### Lebesgue integrability on `ℝ^d` -/

section LebesgueIntegrability

/-- For `p > d`, the tempered weight `temperedWeight p` is Lebesgue integrable on `ℝ^d`. -/
theorem integrable_temperedWeight {d : ℕ} {p : ℝ} (hp : (d : ℝ) < p) :
    Integrable (temperedWeight (d := d) p) volume := by
  rw [temperedWeight_def]
  refine integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin d)) ?_
  simpa [finrank_euclideanSpace_fin] using hp

/-- Sharpness threshold: for `d ≥ 1` and `p ≤ d`, `temperedWeight p` is not Lebesgue integrable
on `ℝ^d`. -/
theorem not_integrable_temperedWeight_of_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : p ≤ d) :
    ¬ Integrable (temperedWeight (d := d) p) volume := by
  intro hint
  let ξ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)
  have hξ : ξ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h0
    simp [ξ] at h
  have hnot := TauCeti.not_integrableOn_rpow_neg_one_add_norm_sq
    (V := EuclideanSpace ℝ (Fin d)) volume (r := p)
    (by simpa [finrank_euclideanSpace_fin] using hp)
    isOpen_univ (fun _ _ _ _ ↦ trivial) (mem_univ ξ) hξ
  rw [temperedWeight_def] at hint
  exact hnot hint.integrableOn

/-- Characterization of Lebesgue integrability of `temperedWeight p` on `ℝ^d` for `d ≥ 1`. -/
theorem integrable_temperedWeight_iff {d : ℕ} (hd : 1 ≤ d) {p : ℝ} :
    Integrable (temperedWeight (d := d) p) volume ↔ (d : ℝ) < p :=
  ⟨fun h ↦ lt_of_not_ge fun hle ↦ not_integrable_temperedWeight_of_le hd hle h,
    integrable_temperedWeight⟩

/-- Sharpness counterexample: for `d ≥ 1`, `temperedWeight 0` is not Lebesgue integrable on
`ℝ^d`. -/
theorem not_integrable_temperedWeight_zero {d : ℕ} (hd : 1 ≤ d) :
    ¬ Integrable (temperedWeight (d := d) 0) volume :=
  not_integrable_temperedWeight_of_le hd (Nat.cast_nonneg d)

end LebesgueIntegrability

/-! ### Space of `p`-tempered measures -/

section IsTemperedMeasureSection

/-- A Borel measure `μ` on `ℝ^d` is **`p`-tempered** if it is locally finite and `temperedWeight p`
is `μ`-integrable. -/
@[expose]
def IsTemperedMeasure {d : ℕ} (p : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsLocallyFiniteMeasure μ ∧ Integrable (temperedWeight p) μ

/-- Characterization of `PaperLib.MeasureTheory.IsTemperedMeasure`. -/
@[grind =]
theorem isTemperedMeasure_iff {d : ℕ} (p : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsTemperedMeasure p μ ↔ IsLocallyFiniteMeasure μ ∧ Integrable (temperedWeight p) μ :=
  Iff.rfl

/-- A `p`-tempered measure is locally finite. -/
theorem IsTemperedMeasure.isLocallyFiniteMeasure {d : ℕ} {p : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsTemperedMeasure p μ) :
    IsLocallyFiniteMeasure μ :=
  hμ.1

/-- The weight `temperedWeight p` is integrable with respect to any `p`-tempered measure. -/
theorem IsTemperedMeasure.integrable_temperedWeight {d : ℕ} {p : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsTemperedMeasure p μ) :
    Integrable (temperedWeight p) μ :=
  hμ.2

/-- Any `μ`-a.e. strongly measurable function dominated by a constant multiple of
`temperedWeight p` is `μ`-integrable when `μ` is `p`-tempered. -/
theorem IsTemperedMeasure.integrable_of_le_temperedWeight {d : ℕ} {p : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsTemperedMeasure p μ)
    {F : Type*} [NormedAddCommGroup F] {f : EuclideanSpace ℝ (Fin d) → F}
    (hf_meas : AEStronglyMeasurable f μ)
    (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * temperedWeight p x) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := hf_bound
  exact (hμ.integrable_temperedWeight.const_mul C).mono' hf_meas (ae_of_all μ hC)

/-- Every test function `g + α * temperedWeight p` with `g ∈ C_c(ℝ^d, ℝ)` and `α ∈ ℝ` is
integrable against any `p`-tempered measure. -/
theorem IsTemperedMeasure.integrable_add_mul_temperedWeight {d : ℕ} {p : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsTemperedMeasure p μ)
    (g : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ) (α : ℝ) :
    Integrable (fun x ↦ g x + α * temperedWeight p x) μ := by
  have := hμ.isLocallyFiniteMeasure
  exact g.integrable.add (hμ.integrable_temperedWeight.const_mul α)

/-- Monotonicity in the exponent: if `p ≤ q`, every `p`-tempered measure is `q`-tempered. -/
theorem IsTemperedMeasure.mono_exp {d : ℕ} {p q : ℝ} (hpq : p ≤ q)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsTemperedMeasure p μ) :
    IsTemperedMeasure q μ := by
  refine ⟨hμ.isLocallyFiniteMeasure,
    hμ.integrable_of_le_temperedWeight (measurable_temperedWeight q).aestronglyMeasurable
      ⟨1, fun x ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (temperedWeight_nonneg q x), one_mul]
  exact temperedWeight_anti_exp hpq x

/-- The zero measure is `p`-tempered for every `p`. -/
theorem isTemperedMeasure_zero {d : ℕ} (p : ℝ) :
    IsTemperedMeasure p (0 : Measure (EuclideanSpace ℝ (Fin d))) :=
  ⟨inferInstance, integrable_zero_measure⟩

/-- Every Dirac measure is `p`-tempered for every `p`. -/
theorem isTemperedMeasure_dirac {d : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    IsTemperedMeasure p (Measure.dirac x) :=
  ⟨inferInstance, integrable_dirac (by simp)⟩

/-- Every finite Borel measure on `ℝ^d` is `p`-tempered for `0 ≤ p`. -/
theorem isTemperedMeasure_of_isFiniteMeasure {d : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    IsTemperedMeasure p μ := by
  refine ⟨inferInstance, (integrable_const (1 : ℝ)).mono'
    (measurable_temperedWeight p).aestronglyMeasurable (ae_of_all μ fun x ↦ ?_)⟩
  rw [Real.norm_of_nonneg (temperedWeight_nonneg p x)]
  exact temperedWeight_le_one hp x

/-- Lebesgue measure on `ℝ^d` is `p`-tempered whenever `d < p`. -/
theorem isTemperedMeasure_volume {d : ℕ} {p : ℝ} (hp : (d : ℝ) < p) :
    IsTemperedMeasure p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  ⟨inferInstance, integrable_temperedWeight hp⟩

/-- Sharpness threshold: for `d ≥ 1` and `p ≤ d`, Lebesgue volume on `ℝ^d` is not
`p`-tempered. -/
theorem not_isTemperedMeasure_volume_of_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : p ≤ d) :
    ¬ IsTemperedMeasure p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  fun h ↦ not_integrable_temperedWeight_of_le hd hp h.integrable_temperedWeight

/-- Characterization of when Lebesgue volume on `ℝ^d` is `p`-tempered for `d ≥ 1`. -/
theorem isTemperedMeasure_volume_iff {d : ℕ} (hd : 1 ≤ d) {p : ℝ} :
    IsTemperedMeasure p (volume : Measure (EuclideanSpace ℝ (Fin d))) ↔ (d : ℝ) < p :=
  ⟨fun h ↦ (integrable_temperedWeight_iff hd).mp h.integrable_temperedWeight,
    isTemperedMeasure_volume⟩

/-- Restriction to any subset preserves `p`-temperedness. -/
theorem IsTemperedMeasure.restrict {d : ℕ} {p : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsTemperedMeasure p μ)
    (s : Set (EuclideanSpace ℝ (Fin d))) : IsTemperedMeasure p (μ.restrict s) :=
  have : IsLocallyFiniteMeasure μ := hμ.isLocallyFiniteMeasure
  ⟨inferInstance, hμ.integrable_temperedWeight.restrict⟩

/-- Nonnegative real scalar multiplication preserves `p`-temperedness. -/
theorem IsTemperedMeasure.smul {d : ℕ} {p : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsTemperedMeasure p μ) (c : ℝ≥0) :
    IsTemperedMeasure p (c • μ) :=
  have : IsLocallyFiniteMeasure μ := hμ.isLocallyFiniteMeasure
  ⟨inferInstance, hμ.integrable_temperedWeight.smul_measure (by simp)⟩

/-- Addition of `p`-tempered measures is `p`-tempered. -/
theorem IsTemperedMeasure.add {d : ℕ} {p : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsTemperedMeasure p μ) (hν : IsTemperedMeasure p ν) :
    IsTemperedMeasure p (μ + ν) := by
  have := hμ.isLocallyFiniteMeasure
  have := hν.isLocallyFiniteMeasure
  refine ⟨⟨fun x ↦ ?_⟩, hμ.integrable_temperedWeight.add_measure hν.integrable_temperedWeight⟩
  obtain ⟨s, hs, hμs⟩ := μ.finiteAt_nhds x
  obtain ⟨t, ht, hνt⟩ := ν.finiteAt_nhds x
  refine ⟨s ∩ t, inter_mem hs ht, ?_⟩
  rw [add_apply]
  exact ENNReal.add_lt_top.mpr ⟨(measure_mono inter_subset_left).trans_lt hμs,
    (measure_mono inter_subset_right).trans_lt hνt⟩

/-- Sharpness counterexample: for `d ≥ 1`, Lebesgue volume on `ℝ^d` is not `0`-tempered. -/
theorem not_isTemperedMeasure_volume_zero {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsTemperedMeasure 0 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  not_isTemperedMeasure_volume_of_le hd (Nat.cast_nonneg d)

end IsTemperedMeasureSection

/-! ### Bundled `TemperedMeasure` and Etheridge's `M_p`-topology -/

section TemperedMeasureType

/-- Etheridge's space `M_p` of `p`-tempered Borel measures on `ℝ^d`. -/
@[ext]
structure TemperedMeasure (d : ℕ) (p : ℝ) where
  /-- The underlying Borel measure on `EuclideanSpace ℝ (Fin d)`. -/
  toMeasure : Measure (EuclideanSpace ℝ (Fin d))
  /-- Witness that `toMeasure` is `p`-tempered. -/
  isTempered' : IsTemperedMeasure p toMeasure

namespace TemperedMeasure

/-- Coercion from `TemperedMeasure d p` to `Measure (EuclideanSpace ℝ (Fin d))`. -/
instance instCoeOut {d : ℕ} {p : ℝ} :
    CoeOut (TemperedMeasure d p) (Measure (EuclideanSpace ℝ (Fin d))) :=
  ⟨toMeasure⟩

/-- Every `TemperedMeasure d p` has a locally finite underlying measure. -/
instance instIsLocallyFiniteMeasure {d : ℕ} {p : ℝ} (μ : TemperedMeasure d p) :
    IsLocallyFiniteMeasure μ.toMeasure :=
  μ.isTempered'.isLocallyFiniteMeasure

/-- The underlying measure of a `TemperedMeasure d p` is `p`-tempered. -/
theorem isTempered {d : ℕ} {p : ℝ} (μ : TemperedMeasure d p) :
    IsTemperedMeasure p μ.toMeasure :=
  μ.isTempered'

/-- The tempered weight `temperedWeight p` is integrable against `μ.toMeasure`. -/
theorem integrable_temperedWeight {d : ℕ} {p : ℝ} (μ : TemperedMeasure d p) :
    Integrable (temperedWeight p) μ.toMeasure :=
  μ.isTempered.integrable_temperedWeight

/-- Every test function `g + α * temperedWeight p` with `g ∈ C_c(ℝ^d, ℝ)` and `α ∈ ℝ` is
integrable against `μ.toMeasure`. -/
theorem integrable_add_mul_temperedWeight {d : ℕ} {p : ℝ} (μ : TemperedMeasure d p)
    (g : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ) (α : ℝ) :
    Integrable (fun x ↦ g x + α * temperedWeight p x) μ.toMeasure :=
  μ.isTempered.integrable_add_mul_temperedWeight g α

/-- `TemperedMeasure.toMeasure` is injective. -/
theorem toMeasure_injective {d : ℕ} {p : ℝ} :
    Injective (toMeasure : TemperedMeasure d p → Measure (EuclideanSpace ℝ (Fin d))) :=
  fun _ _ h ↦ TemperedMeasure.ext h

/-- The zero `p`-tempered measure. -/
instance instZero {d : ℕ} {p : ℝ} : Zero (TemperedMeasure d p) :=
  ⟨⟨0, isTemperedMeasure_zero p⟩⟩

/-- Default inhabitant of `TemperedMeasure d p` is `0`. -/
instance instInhabited {d : ℕ} {p : ℝ} : Inhabited (TemperedMeasure d p) :=
  ⟨0⟩

@[simp, grind =]
theorem toMeasure_zero {d : ℕ} {p : ℝ} :
    (0 : TemperedMeasure d p).toMeasure = 0 := rfl

/-- Addition of `p`-tempered measures. -/
instance instAdd {d : ℕ} {p : ℝ} : Add (TemperedMeasure d p) :=
  ⟨fun μ ν ↦ ⟨μ.toMeasure + ν.toMeasure, μ.isTempered'.add ν.isTempered'⟩⟩

@[simp, grind =]
theorem toMeasure_add {d : ℕ} {p : ℝ} (μ ν : TemperedMeasure d p) :
    (μ + ν).toMeasure = μ.toMeasure + ν.toMeasure := rfl

/-- Nonnegative real scalar multiplication on `TemperedMeasure d p`. -/
noncomputable instance instSMulNNReal {d : ℕ} {p : ℝ} : SMul ℝ≥0 (TemperedMeasure d p) :=
  ⟨fun c μ ↦ ⟨c • μ.toMeasure, μ.isTempered'.smul c⟩⟩

@[simp, grind =]
theorem toMeasure_smul {d : ℕ} {p : ℝ} (c : ℝ≥0) (μ : TemperedMeasure d p) :
    (c • μ).toMeasure = c • μ.toMeasure := rfl

/-- Dirac point mass as a `p`-tempered measure. -/
@[expose]
noncomputable def dirac {d : ℕ} {p : ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    TemperedMeasure d p :=
  ⟨Measure.dirac x, isTemperedMeasure_dirac p x⟩

/-- Definitional formula for `PaperLib.MeasureTheory.TemperedMeasure.dirac`. -/
theorem dirac_def {d : ℕ} {p : ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    dirac (p := p) x = ⟨Measure.dirac x, isTemperedMeasure_dirac p x⟩ := rfl

@[simp, grind =]
theorem toMeasure_dirac {d : ℕ} {p : ℝ} (x : EuclideanSpace ℝ (Fin d)) :
    (dirac (p := p) x).toMeasure = Measure.dirac x := rfl

end TemperedMeasure

/-- Etheridge's `M_p`-topology on `TemperedMeasure d p`, induced by integration against test
functions `g + α * temperedWeight p` with `g : C_c(ℝ^d, ℝ)` and `α : ℝ`. -/
noncomputable instance instTopologicalSpaceTemperedMeasure {d : ℕ} {p : ℝ} :
    TopologicalSpace (TemperedMeasure d p) :=
  TopologicalSpace.induced
    (fun μ : TemperedMeasure d p ↦
      fun q : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ × ℝ ↦
        ∫ x, (q.1 x + q.2 * temperedWeight p x) ∂μ.toMeasure)
    Pi.topologicalSpace

/-- Each defining test-function pairing `μ ↦ ∫ (g + α φ_p) dμ` is continuous on
`TemperedMeasure d p` equipped with Etheridge's `M_p`-topology. -/
@[fun_prop]
theorem continuous_integral_add_mul_temperedWeight {d : ℕ} {p : ℝ}
    (g : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ) (α : ℝ) :
    Continuous (fun μ : TemperedMeasure d p ↦
      ∫ x, (g x + α * temperedWeight p x) ∂μ.toMeasure) := by
  have hind : IsInducing
      (fun μ : TemperedMeasure d p ↦
        fun q : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ × ℝ ↦
          ∫ x, (q.1 x + q.2 * temperedWeight p x) ∂μ.toMeasure) := ⟨rfl⟩
  exact (continuous_apply (g, α)).comp hind.continuous

/-- Etheridge's convergence criterion in `M_p`: `μ → ν` if and only if
`∫ (g + α φ_p) dμ → ∫ (g + α φ_p) dν` for all `g ∈ C_c(ℝ^d, ℝ)` and `α ∈ ℝ`. -/
theorem tendsto_temperedMeasure_iff {d : ℕ} {p : ℝ} {ι : Type*} {l : Filter ι}
    {μ : ι → TemperedMeasure d p} {ν : TemperedMeasure d p} :
    Tendsto μ l (𝓝 ν) ↔
      ∀ (g : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ) (α : ℝ),
        Tendsto (fun i ↦ ∫ x, (g x + α * temperedWeight p x) ∂(μ i).toMeasure)
          l (𝓝 (∫ x, (g x + α * temperedWeight p x) ∂ν.toMeasure)) := by
  have hind : IsInducing
      (fun μ : TemperedMeasure d p ↦
        fun q : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ × ℝ ↦
          ∫ x, (q.1 x + q.2 * temperedWeight p x) ∂μ.toMeasure) := ⟨rfl⟩
  rw [hind.tendsto_nhds_iff, tendsto_pi_nhds, Prod.forall]
  rfl

/-- Etheridge's `M_p`-topology on `TemperedMeasure d p` is Hausdorff (`T2Space`). -/
instance instT2SpaceTemperedMeasure {d : ℕ} {p : ℝ} : T2Space (TemperedMeasure d p) := by
  let Φ : TemperedMeasure d p →
      (CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ × ℝ → ℝ) :=
    fun μ q ↦ ∫ x, (q.1 x + q.2 * temperedWeight p x) ∂μ.toMeasure
  have hinj : Injective Φ := by
    intro μ ν hμν
    refine TemperedMeasure.ext (Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_)
    have hq := congrFun hμν (g, 0)
    simpa only [Φ, zero_mul, add_zero] using hq
  have hemb : IsEmbedding Φ := ⟨⟨rfl⟩, hinj⟩
  exact hemb.t2Space

-- Non-degenerate infinite-mass witness in `M_3(ℝ^2)` distinct from `0`.
example : ∃ μ : TemperedMeasure 2 3, μ ≠ 0 ∧ ¬ IsFiniteMeasure μ.toMeasure := by
  refine ⟨⟨volume, isTemperedMeasure_volume (by norm_num)⟩, ?_, ?_⟩
  · intro h
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ = 0 := by
      have h' := congrArg (fun ν : TemperedMeasure 2 3 ↦ ν.toMeasure Set.univ) h
      simpa only [TemperedMeasure.toMeasure_zero, FunLike.coe_zero, Pi.zero_apply] using h'
    have hinf : (volume (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) = ⊤ :=
      measure_univ_of_isAddLeftInvariant volume
    simp [hinf] at hvol
  · intro hfin
    have hinf : (volume (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) = ⊤ :=
      measure_univ_of_isAddLeftInvariant volume
    exact measure_ne_top volume Set.univ hinf

end TemperedMeasureType

/-! ### Heat-kernel domination of `temperedWeight` -/

section HeatKernelDomination

private lemma heatKernel_sub_mul_temperedWeight_le {d : ℕ} {p t C₁ : ℝ}
    (hp : 0 ≤ p) (ht : 0 < t)
    (hC₁ : ∀ z : EuclideanSpace ℝ (Fin d),
      (1 + ‖z‖) ^ ⌈p⌉₊ * TauCeti.heatKernel t z ≤ C₁ * TauCeti.heatKernel (2 * t) z)
    (x y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.heatKernel t (x - y) * temperedWeight p y ≤
      ((2 : ℝ) ^ (p / 2) * C₁ * temperedWeight p x) *
        TauCeti.heatKernel (2 * t) (x - y) := by
  have hp1 : (1 + ‖x - y‖ ^ 2) ^ (p / 2) ≤ (1 + ‖x - y‖) ^ ⌈p⌉₊ :=
    (TauCeti.one_add_norm_sq_rpow_le_one_add_norm_rpow (x - y) hp).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (x - y)])
        (Nat.le_ceil p)).trans_eq (Real.rpow_natCast _ _))
  have hpeetre := temperedWeight_le_mul_sub hp x y
  calc TauCeti.heatKernel t (x - y) * temperedWeight p y
      ≤ TauCeti.heatKernel t (x - y) *
          ((2 : ℝ) ^ (p / 2) * (1 + ‖x - y‖ ^ 2) ^ (p / 2) * temperedWeight p x) :=
        mul_le_mul_of_nonneg_left hpeetre (TauCeti.heatKernel_pos ht (x - y)).le
    _ = (2 : ℝ) ^ (p / 2) * temperedWeight p x *
          ((1 + ‖x - y‖ ^ 2) ^ (p / 2) * TauCeti.heatKernel t (x - y)) := by ring
    _ ≤ (2 : ℝ) ^ (p / 2) * temperedWeight p x *
          ((1 + ‖x - y‖) ^ ⌈p⌉₊ * TauCeti.heatKernel t (x - y)) := by
        gcongr
        · exact mul_nonneg (by positivity) (temperedWeight_nonneg p x)
        · exact (TauCeti.heatKernel_pos ht (x - y)).le
    _ ≤ (2 : ℝ) ^ (p / 2) * temperedWeight p x * (C₁ * TauCeti.heatKernel (2 * t) (x - y)) :=
        mul_le_mul_of_nonneg_left (hC₁ (x - y))
          (mul_nonneg (by positivity) (temperedWeight_nonneg p x))
    _ = ((2 : ℝ) ^ (p / 2) * C₁ * temperedWeight p x) * TauCeti.heatKernel (2 * t) (x - y) := by
        ring

private lemma integrable_const_mul_heatKernel_sub {d : ℕ} {t : ℝ} (ht : 0 < t)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ c * TauCeti.heatKernel (2 * t) (x - y))
      volume :=
  ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d))
    (by positivity : 0 < 2 * t)).comp_sub_left x).const_mul c

/-- For `0 ≤ p` and `0 < t`, `y ↦ K_t(x - y) * temperedWeight p y` is Lebesgue integrable on
`ℝ^d`. -/
theorem integrable_heatKernel_sub_mul_temperedWeight {d : ℕ} {p t : ℝ}
    (hp : 0 ≤ p) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel t (x - y) * temperedWeight p y)
      volume := by
  obtain ⟨C₁, -, hC₁⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := EuclideanSpace ℝ (Fin d)) ht ⌈p⌉₊
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel t (x - y) * temperedWeight p y)
      volume := by
    have hcont : Continuous
        (fun y : EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel t (x - y) * temperedWeight p y) :=
      ((TauCeti.contDiff_heatKernel (k := ⊤) t).continuous.comp
        (continuous_const.sub continuous_id)).mul (continuous_temperedWeight p)
    exact hcont.aestronglyMeasurable
  have hdom :=
    integrable_const_mul_heatKernel_sub ht ((2 : ℝ) ^ (p / 2) * C₁ * temperedWeight p x) x
  refine hdom.mono' hmeas (ae_of_all volume fun y ↦ ?_)
  have hnonneg : 0 ≤ TauCeti.heatKernel t (x - y) * temperedWeight p y :=
    mul_nonneg (TauCeti.heatKernel_pos ht (x - y)).le (temperedWeight_nonneg p y)
  rw [Real.norm_of_nonneg hnonneg]
  exact heatKernel_sub_mul_temperedWeight_le hp ht hC₁ x y

/-- **Heat-kernel domination of `temperedWeight`**: for `0 ≤ p` and `0 < t`, there exists
`C > 0` (depending only on `d`, `p`, `t`) such that for all `x : EuclideanSpace ℝ (Fin d)`,
`∫ y, K_t(x - y) * temperedWeight p y ≤ C * temperedWeight p x`. -/
theorem exists_integral_heatKernel_sub_mul_temperedWeight_le {d : ℕ} {p t : ℝ}
    (hp : 0 ≤ p) (ht : 0 < t) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      (∫ y : EuclideanSpace ℝ (Fin d),
          TauCeti.heatKernel t (x - y) * temperedWeight p y) ≤
        C * temperedWeight p x := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := EuclideanSpace ℝ (Fin d)) ht ⌈p⌉₊
  refine ⟨(2 : ℝ) ^ (p / 2) * C₁, by positivity, fun x ↦ ?_⟩
  have hint_lhs := integrable_heatKernel_sub_mul_temperedWeight hp ht x
  have hint_rhs :=
    integrable_const_mul_heatKernel_sub ht ((2 : ℝ) ^ (p / 2) * C₁ * temperedWeight p x) x
  calc ∫ y : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel t (x - y) * temperedWeight p y
      ≤ ∫ y : EuclideanSpace ℝ (Fin d),
          ((2 : ℝ) ^ (p / 2) * C₁ * temperedWeight p x) * TauCeti.heatKernel (2 * t) (x - y) :=
        integral_mono hint_lhs hint_rhs (heatKernel_sub_mul_temperedWeight_le hp ht hC₁ x)
    _ = ((2 : ℝ) ^ (p / 2) * C₁ * temperedWeight p x) *
          ∫ y : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel (2 * t) (x - y) :=
        integral_const_mul _ _
    _ = ((2 : ℝ) ^ (p / 2) * C₁ * temperedWeight p x) *
          ∫ y : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel (2 * t) y := by
        rw [integral_sub_left_eq_self]
    _ = ((2 : ℝ) ^ (p / 2) * C₁) * temperedWeight p x := by
        rw [TauCeti.integral_heatKernel (by positivity : 0 < 2 * t), mul_one]

end HeatKernelDomination

end PaperLib.MeasureTheory
