module

public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.Sobolev.BallCriticalPoincare
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Sobolev Extension Domains

This module defines first-order Sobolev `(p, q)`-extension domains `Sobolev.IsExtensionDomain`,
proves equivalence between the bundled `W^{1,p}` graph norm and the classical integral power norm
`(∫_Ω |u|^p + ‖∇u‖^p) ^ (1 / p)` for finite exponents `1 ≤ p, q < ∞`, establishes basic domain
operations and exponent-lowering reductions using global ball extension operators, and exhibits
positive and negative connected bounded planar witnesses (the open unit disc and a slit unit
rectangle).

## Main declarations

* `Sobolev.IsExtensionDomain`, `Sobolev.isExtensionDomain_def`, `Sobolev.isExtensionDomain_iff`,
  `Sobolev.isExtensionDomain_iff_exists_op`, `Sobolev.IsExtensionDomain.exists_extension`:
  definition and operator-level characterizations of `(p, q)`-extension domains for
  `W^{1,p}(Ω, μ) → W^{1,q}(E, μ)`.
* `TauCeti.W1p.integral_abs_value_rpow_add_norm_gradient_rpow`,
  `TauCeti.W1p.norm_le_two_mul_integral_rpow`,
  `TauCeti.W1p.integral_rpow_le_two_rpow_mul_norm`,
  `TauCeti.W1p.integral_rpow_le_two_mul_norm`,
  `Sobolev.isExtensionDomain_iff_integralPowNorm`: equivalence between the `W^{1,p}` norm and
  the integral power norm `(∫_Ω |u|^p + ‖∇u‖^p) ^ (1 / p)` for `1 ≤ p, q < ∞`.
* `Sobolev.isExtensionDomain_empty`, `Sobolev.isExtensionDomain_top`,
  `Sobolev.isExtensionDomain_of_le`, `Sobolev.isExtensionDomain_ball`,
  `Sobolev.isExtensionDomain_ball_of_le`: empty domain, whole space, exponent-lowering reduction on
  bounded domains, and extension property for arbitrary open balls (`1 ≤ q ≤ p ≤ ∞`).
* `Sobolev.isExtensionDomain_unitDisc`, `Sobolev.slitUnitRect`, `Sobolev.coe_slitUnitRect`,
  `Sobolev.mem_slitUnitRect`, `Sobolev.slitUnitRect_nonempty`, `Sobolev.isBounded_slitUnitRect`,
  `Sobolev.isPreconnected_slitUnitRect`, `Sobolev.not_isExtensionDomain_slitUnitRect`: positive
  extension witness (planar unit disc) and negative connected bounded witness (slit rectangle
  failing `(p, q)`-extension for all `1 ≤ p, q ≤ ∞`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Sobolev

/-! ### Section 1: Definition and Basic Characterizations -/

section Definition

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E]

/-- An open set `Omega ⊆ E` is a `(p, q)`-Sobolev extension domain with respect to an additive Haar
measure `mu` if there exists `C : ℝ≥0` such that every `u ∈ W^{1,p}(Omega, mu)` extends to some
`v ∈ W^{1,q}(E, mu)` agreeing with `u` almost everywhere on `Omega` and satisfying
`‖v‖ ≤ C * ‖u‖`. -/
def IsExtensionDomain (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] : Prop :=
  ∃ C : ℝ≥0, ∀ u : W1p mu Omega p, ∃ v : W1p mu ⊤ q,
    (W1p.value v : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] W1p.value u ∧
      ‖v‖ ≤ (C : ℝ) * ‖u‖

/-- Definitional unfolding of `Sobolev.IsExtensionDomain`. -/
theorem isExtensionDomain_def (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    IsExtensionDomain mu Omega p q =
      ∃ C : ℝ≥0, ∀ u : W1p mu Omega p, ∃ v : W1p mu ⊤ q,
        (W1p.value v : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] W1p.value u ∧
          ‖v‖ ≤ (C : ℝ) * ‖u‖ := by
  rfl

/-- Characterization of `Sobolev.IsExtensionDomain` by uniform bounded extension witnesses. -/
@[simp, grind =]
theorem isExtensionDomain_iff {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    IsExtensionDomain mu Omega p q ↔
      ∃ C : ℝ≥0, ∀ u : W1p mu Omega p, ∃ v : W1p mu ⊤ q,
        (W1p.value v : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] W1p.value u ∧
          ‖v‖ ≤ (C : ℝ) * ‖u‖ :=
  Iff.rfl

/-- Equivalence between `Sobolev.IsExtensionDomain` and the existence of an unbundled bounded
extension operator `Eop : W^{1,p}(Omega, mu) → W^{1,q}(E, mu)`. -/
theorem isExtensionDomain_iff_exists_op {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    IsExtensionDomain mu Omega p q ↔
      ∃ Eop : W1p mu Omega p → W1p mu ⊤ q, ∃ C : ℝ≥0, ∀ u : W1p mu Omega p,
        (W1p.value (Eop u) : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] W1p.value u ∧
          ‖Eop u‖ ≤ (C : ℝ) * ‖u‖ := by
  classical
  constructor
  · rintro ⟨C, hC⟩
    choose Eop hEop using hC
    exact ⟨Eop, C, hEop⟩
  · rintro ⟨Eop, C, hEop⟩
    exact ⟨C, fun u ↦ ⟨Eop u, hEop u⟩⟩

/-- Unpack a uniform extension constant and per-function extension witnesses from
`Sobolev.IsExtensionDomain`. -/
theorem IsExtensionDomain.exists_extension {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : IsExtensionDomain mu Omega p q) :
    ∃ C : ℝ≥0, ∀ u : W1p mu Omega p, ∃ v : W1p mu ⊤ q,
      (W1p.value v : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] W1p.value u ∧
        ‖v‖ ≤ (C : ℝ) * ‖u‖ :=
  h

end Definition

end Sobolev

/-! ### Section 2: Equivalence with the Integral Power Graph Norm -/

section NormEquiv

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E]

namespace TauCeti.W1p

/-- For `1 ≤ p < ∞`, the integral of `|u|^p + ‖∇u‖^p` over `Omega` equals the sum of the `p`-th
powers of the `L^p` norms of `W1p.value u` and `W1p.gradient u`. -/
theorem integral_abs_value_rpow_add_norm_gradient_rpow {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p mu Omega p) (hp : p ≠ ∞) :
    ∫ x in Omega, |W1p.value u x| ^ p.toReal + ‖W1p.gradient u x‖ ^ p.toReal ∂mu =
      ‖W1p.value u‖ ^ p.toReal + ‖W1p.gradient u‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hval_int : Integrable (fun x ↦ |W1p.value u x| ^ p.toReal) (mu.restrict Omega) := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp (W1p.value u)).integrable_norm_rpow hp0 hp
  have hgrad_int : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ p.toReal) (mu.restrict Omega) :=
    (Lp.memLp (W1p.gradient u)).integrable_norm_rpow hp0 hp
  rw [integral_add hval_int hgrad_int]
  have h1 : ∫ x in Omega, |W1p.value u x| ^ p.toReal ∂mu = ‖W1p.value u‖ ^ p.toReal := by
    simpa only [Real.norm_eq_abs] using Lp.integral_norm_rpow_eq_norm_rpow hp0 hp (W1p.value u)
  have h2 : ∫ x in Omega, ‖W1p.gradient u x‖ ^ p.toReal ∂mu = ‖W1p.gradient u‖ ^ p.toReal :=
    Lp.integral_norm_rpow_eq_norm_rpow hp0 hp (W1p.gradient u)
  rw [h1, h2]

/-- Lower integral bound on the `W^{1,p}` norm for `1 ≤ p < ∞`:
`‖u‖ ≤ 2 * (∫_Omega |u|^p + ‖∇u‖^p) ^ (1 / p)`. -/
theorem norm_le_two_mul_integral_rpow {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p mu Omega p) (hp : p ≠ ∞) :
    ‖u‖ ≤ 2 * (∫ x in Omega, |W1p.value u x| ^ p.toReal + ‖W1p.gradient u x‖ ^ p.toReal ∂mu) ^
        (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [integral_abs_value_rpow_add_norm_gradient_rpow u hp]
  set S : ℝ := ‖W1p.value u‖ ^ p.toReal + ‖W1p.gradient u‖ ^ p.toReal
  have hval_le : ‖W1p.value u‖ ≤ S ^ (1 / p.toReal) := by
    have hle : ‖W1p.value u‖ ^ p.toReal ≤ S :=
      le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
    calc ‖W1p.value u‖ = (‖W1p.value u‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ S ^ (1 / p.toReal) := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hle
          (one_div_nonneg.2 hp_pos.le)
  have hgrad_le : ‖W1p.gradient u‖ ≤ S ^ (1 / p.toReal) := by
    have hle : ‖W1p.gradient u‖ ^ p.toReal ≤ S :=
      le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    calc ‖W1p.gradient u‖ = (‖W1p.gradient u‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ S ^ (1 / p.toReal) := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hle
          (one_div_nonneg.2 hp_pos.le)
  calc ‖u‖ ≤ ‖W1p.value u‖ + ‖W1p.gradient u‖ := W1p.norm_le_norm_value_add_norm_gradient u
    _ ≤ S ^ (1 / p.toReal) + S ^ (1 / p.toReal) := add_le_add hval_le hgrad_le
    _ = 2 * S ^ (1 / p.toReal) := (two_mul _).symm

/-- Upper integral bound on the `W^{1,p}` norm for `1 ≤ p < ∞`:
`(∫_Omega |u|^p + ‖∇u‖^p) ^ (1 / p) ≤ 2 ^ (1 / p) * ‖u‖`. -/
theorem integral_rpow_le_two_rpow_mul_norm {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p mu Omega p) (hp : p ≠ ∞) :
    (∫ x in Omega, |W1p.value u x| ^ p.toReal + ‖W1p.gradient u x‖ ^ p.toReal ∂mu) ^
        (1 / p.toReal) ≤
      (2 : ℝ) ^ (1 / p.toReal) * ‖u‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [integral_abs_value_rpow_add_norm_gradient_rpow u hp]
  have h1 : ‖W1p.value u‖ ^ p.toReal ≤ ‖u‖ ^ p.toReal :=
    Real.rpow_le_rpow (norm_nonneg _) (W1p.norm_value_le u) hp_pos.le
  have h2 : ‖W1p.gradient u‖ ^ p.toReal ≤ ‖u‖ ^ p.toReal :=
    Real.rpow_le_rpow (norm_nonneg _) (W1p.norm_gradient_le u) hp_pos.le
  have hsum : ‖W1p.value u‖ ^ p.toReal + ‖W1p.gradient u‖ ^ p.toReal ≤ 2 * ‖u‖ ^ p.toReal := by
    linarith
  have hnonneg : 0 ≤ ‖W1p.value u‖ ^ p.toReal + ‖W1p.gradient u‖ ^ p.toReal :=
    add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  calc (‖W1p.value u‖ ^ p.toReal + ‖W1p.gradient u‖ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (2 * ‖u‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow hnonneg hsum (one_div_nonneg.2 hp_pos.le)
    _ = (2 : ℝ) ^ (1 / p.toReal) * (‖u‖ ^ p.toReal) ^ (1 / p.toReal) :=
        Real.mul_rpow zero_le_two (Real.rpow_nonneg (norm_nonneg _) _)
    _ = (2 : ℝ) ^ (1 / p.toReal) * ‖u‖ := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Simplified upper bound `(∫_Omega |u|^p + ‖∇u‖^p) ^ (1 / p) ≤ 2 * ‖u‖` for `1 ≤ p < ∞`. -/
theorem integral_rpow_le_two_mul_norm {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p mu Omega p) (hp : p ≠ ∞) :
    (∫ x in Omega, |W1p.value u x| ^ p.toReal + ‖W1p.gradient u x‖ ^ p.toReal ∂mu) ^
        (1 / p.toReal) ≤
      2 * ‖u‖ := by
  have hp1 : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp).2 (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hinv_le : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
  have htwo : (2 : ℝ) ^ (1 / p.toReal) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hinv_le
  exact (integral_rpow_le_two_rpow_mul_norm u hp).trans
    (mul_le_mul_of_nonneg_right htwo (norm_nonneg _))

end TauCeti.W1p

end NormEquiv

namespace Sobolev

section NormEquivExtension

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E]

/-- Equivalence between `Sobolev.IsExtensionDomain` and the integral power graph-norm
formulation for finite exponents `1 ≤ p, q < ∞`. -/
theorem isExtensionDomain_iff_integralPowNorm {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞) :
    IsExtensionDomain mu Omega p q ↔
      ∃ C : ℝ≥0, ∀ u : W1p mu Omega p, ∃ v : W1p mu ⊤ q,
        (W1p.value v : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] W1p.value u ∧
          (∫ x in (⊤ : Opens E),
            |W1p.value v x| ^ q.toReal + ‖W1p.gradient v x‖ ^ q.toReal ∂mu) ^ (1 / q.toReal) ≤
            (C : ℝ) * (∫ x in Omega,
              |W1p.value u x| ^ p.toReal + ‖W1p.gradient u x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨4 * C, fun u ↦ ?_⟩
    obtain ⟨v, hval, hnorm⟩ := hC u
    refine ⟨v, hval, ?_⟩
    have hv := W1p.integral_rpow_le_two_mul_norm v hq
    have hu := W1p.norm_le_two_mul_integral_rpow u hp
    calc (∫ x in (⊤ : Opens E),
            |W1p.value v x| ^ q.toReal + ‖W1p.gradient v x‖ ^ q.toReal ∂mu) ^ (1 / q.toReal)
        ≤ 2 * ‖v‖ := hv
      _ ≤ 2 * ((C : ℝ) * ‖u‖) := mul_le_mul_of_nonneg_left hnorm zero_le_two
      _ ≤ 2 * ((C : ℝ) * (2 * (∫ x in Omega,
            |W1p.value u x| ^ p.toReal + ‖W1p.gradient u x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu C.coe_nonneg) zero_le_two
      _ = ((4 * C : ℝ≥0) : ℝ) * (∫ x in Omega,
            |W1p.value u x| ^ p.toReal + ‖W1p.gradient u x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal) := by
          push_cast
          ring
  · rintro ⟨C, hC⟩
    refine ⟨4 * C, fun u ↦ ?_⟩
    obtain ⟨v, hval, hint⟩ := hC u
    refine ⟨v, hval, ?_⟩
    have hv := W1p.norm_le_two_mul_integral_rpow v hq
    have hu := W1p.integral_rpow_le_two_mul_norm u hp
    calc ‖v‖
        ≤ 2 * (∫ x in (⊤ : Opens E),
            |W1p.value v x| ^ q.toReal + ‖W1p.gradient v x‖ ^ q.toReal ∂mu) ^ (1 / q.toReal) := hv
      _ ≤ 2 * ((C : ℝ) * (∫ x in Omega,
            |W1p.value u x| ^ p.toReal + ‖W1p.gradient u x‖ ^ p.toReal ∂mu) ^ (1 / p.toReal)) :=
          mul_le_mul_of_nonneg_left hint zero_le_two
      _ ≤ 2 * ((C : ℝ) * (2 * ‖u‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu C.coe_nonneg) zero_le_two
      _ = ((4 * C : ℝ≥0) : ℝ) * ‖u‖ := by
          push_cast
          ring

end NormEquivExtension

/-! ### Section 3: Empty Domain, Whole Space, Reduction, and Balls -/

section ReductionAndBalls

section GeneralMeasure

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [OpensMeasurableSpace E]

/-- The empty open set `⊥` is a `(p, q)`-extension domain for all `1 ≤ p, q ≤ ∞`. -/
theorem isExtensionDomain_empty {mu : Measure E} [mu.IsAddHaarMeasure]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    IsExtensionDomain mu (⊥ : Opens E) p q := by
  refine ⟨0, fun u ↦ ⟨0, ?_, by simp⟩⟩
  have hae : ae (mu.restrict ((⊥ : Opens E) : Set E)) = ⊥ :=
    ae_eq_bot.2 (by rw [Opens.coe_bot, Measure.restrict_empty])
  exact Filter.Eventually.filter_mono (le_of_eq hae) Filter.eventually_bot

/-- The whole space `⊤` is a `(p, p)`-extension domain for all `1 ≤ p ≤ ∞`. -/
theorem isExtensionDomain_top {mu : Measure E} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsExtensionDomain mu (⊤ : Opens E) p p :=
  ⟨1, fun u ↦ ⟨u, Filter.EventuallyEq.rfl, by simp⟩⟩

end GeneralMeasure

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private lemma ae_eq_ofExponentLE {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} [IsFiniteMeasure (mu.restrict (Omega : Set E))]
    {s q : ℝ≥0∞} [Fact (1 ≤ s)] [Fact (1 ≤ q)] (hsq : s ≤ q) (u : W1p mu Omega q) :
    ((W1p.ofExponentLE hsq u : W1p mu Omega s) : Sobolev1JetLp mu Omega s) =ᵐ[mu.restrict Omega]
      (u : Sobolev1JetLp mu Omega q) := by
  filter_upwards [W1p.coe_ae_eq_toLp_value_gradient (W1p.ofExponentLE hsq u),
    W1p.coe_ae_eq_toLp_value_gradient u] with x h1 h2
  rw [h1, h2, W1p.coeFn_value_ofExponentLE, W1p.coeFn_gradient_ofExponentLE]

omit [FiniteDimensional ℝ E] in
private lemma norm_ofExponentLE_le {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} [IsFiniteMeasure (mu.restrict (Omega : Set E))]
    {s q : ℝ≥0∞} [Fact (1 ≤ s)] [Fact (1 ≤ q)] (hsq : s ≤ q) (u : W1p mu Omega q) :
    ‖W1p.ofExponentLE hsq u‖ ≤
      ((mu (Omega : Set E)) ^ (1 / s.toReal - 1 / q.toReal)).toReal * ‖u‖ := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hs_pos : 0 < s := pos_iff_ne_zero.2 hs0
  have hexp : 0 ≤ 1 / s.toReal - 1 / q.toReal := by
    rw [sub_nonneg]
    rcases eq_or_ne q ∞ with rfl | hq
    · simp only [ENNReal.toReal_top, div_zero]
      positivity
    · exact one_div_le_one_div_of_le
        (ENNReal.toReal_pos hs0 (ne_top_of_le_ne_top hq hsq))
        (ENNReal.toReal_mono hq hsq)
  have hm : mu (Omega : Set E) ≠ ∞ := by
    simpa only [Measure.restrict_apply_univ] using measure_ne_top (mu.restrict (Omega : Set E)) univ
  have hc : mu (Omega : Set E) ^ (1 / s.toReal - 1 / q.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hexp hm
  have hbound : eLpNorm ((W1p.ofExponentLE hsq u : W1p mu Omega s) : Sobolev1JetLp mu Omega s)
        s (mu.restrict (Omega : Set E)) ≤
      eLpNorm (u : Sobolev1JetLp mu Omega q) q (mu.restrict (Omega : Set E)) *
        (mu (Omega : Set E)) ^ (1 / s.toReal - 1 / q.toReal) := by
    calc eLpNorm ((W1p.ofExponentLE hsq u : W1p mu Omega s) : Sobolev1JetLp mu Omega s)
          s (mu.restrict (Omega : Set E))
        = eLpNorm (u : Sobolev1JetLp mu Omega q) s (mu.restrict (Omega : Set E)) :=
          eLpNorm_congr_ae (ae_eq_ofExponentLE hsq u)
      _ ≤ eLpNorm (u : Sobolev1JetLp mu Omega q) q (mu.restrict (Omega : Set E)) *
            (mu.restrict (Omega : Set E)) Set.univ ^ (1 / s.toReal - 1 / q.toReal) :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hsq hs_pos
      _ = eLpNorm (u : Sobolev1JetLp mu Omega q) q (mu.restrict (Omega : Set E)) *
            (mu (Omega : Set E)) ^ (1 / s.toReal - 1 / q.toReal) := by
          rw [Measure.restrict_apply_univ]
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) hc) hbound
  rw [ENNReal.toReal_mul, mul_comm] at hreal
  change ‖(W1p.ofExponentLE hsq u : Sobolev1JetLp mu Omega s)‖ ≤
    ((mu (Omega : Set E)) ^ (1 / s.toReal - 1 / q.toReal)).toReal *
      ‖(u : Sobolev1JetLp mu Omega q)‖
  rw [Lp.norm_def, Lp.norm_def]
  exact hreal

/-- **Exponent-lowering reduction for bounded extension domains.** If `Omega` is bounded and
admits a `(p, q)`-extension for some `1 ≤ p ≤ ∞` and `1 ≤ q ≤ ∞`, then it admits a
`(p, s)`-extension for every `1 ≤ s ≤ q`. -/
theorem isExtensionDomain_of_le [Nontrivial E] {Omega : Opens E}
    (hΩ : Bornology.IsBounded (Omega : Set E)) {p q s : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ s)] (hsq : s ≤ q)
    (h : IsExtensionDomain volume Omega p q) :
    IsExtensionDomain volume Omega p s := by
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_ball (0 : E)
  set R : ℝ := max 1 R₀
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hΩB : (Omega : Set E) ⊆ ball (0 : E) R := hR₀.trans (ball_subset_ball (le_max_right _ _))
  let B : Opens E := ⟨ball (0 : E) R, isOpen_ball⟩
  have hleB : Omega ≤ B := hΩB
  have hfinB : IsFiniteMeasure (volume.restrict (B : Set E)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨T, hT⟩ := exists_extensionL_ball (E := E) (p := s) (0 : E) hR
  obtain ⟨C, hC⟩ := h.exists_extension
  let M : ℝ≥0 :=
    ⟨((volume (B : Set E)) ^ (1 / s.toReal - 1 / q.toReal)).toReal, ENNReal.toReal_nonneg⟩
  refine ⟨‖T‖₊ * M * C, fun u ↦ ?_⟩
  obtain ⟨v, hval, hnorm⟩ := hC u
  let vB : W1p volume B q := W1p.restrictL le_top v
  let wB : W1p volume B s := W1p.ofExponentLE hsq vB
  let w : W1p volume (⊤ : Opens E) s := T wB
  refine ⟨w, ?_, ?_⟩
  · have hTw : W1p.restrictL le_top w = wB := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        congrArg (· wB) hT
    have hae1 : (W1p.value w : E → ℝ) =ᵐ[volume.restrict (B : Set E)] W1p.value wB := by
      simpa only [hTw] using
        (W1p.value_restrictL_ae (Omega := (⊤ : Opens E)) (U := B) le_top w).symm
    have hae2 : (W1p.value wB : E → ℝ) =ᵐ[volume.restrict (B : Set E)] W1p.value vB :=
      (W1p.coeFn_value_ofExponentLE hsq vB).eventuallyEq
    have hae3 : (W1p.value vB : E → ℝ) =ᵐ[volume.restrict (B : Set E)] W1p.value v :=
      W1p.value_restrictL_ae (Omega := (⊤ : Opens E)) (U := B) le_top v
    exact Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset hleB ((hae1.trans hae2).trans hae3)) hval
  · have h1 : ‖w‖ ≤ ‖T‖ * ‖wB‖ := T.le_opNorm wB
    have h2 : ‖wB‖ ≤ (M : ℝ) * ‖vB‖ := norm_ofExponentLE_le hsq vB
    have h3 : ‖vB‖ ≤ ‖v‖ := W1p.norm_restrictL_le le_top v
    calc ‖w‖
        ≤ ‖T‖ * ‖wB‖ := h1
      _ ≤ ‖T‖ * ((M : ℝ) * ‖vB‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg T)
      _ ≤ ‖T‖ * ((M : ℝ) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 M.coe_nonneg) (norm_nonneg T)
      _ ≤ ‖T‖ * ((M : ℝ) * ((C : ℝ) * ‖u‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm M.coe_nonneg) (norm_nonneg T)
      _ = ((‖T‖₊ * M * C : ℝ≥0) : ℝ) * ‖u‖ := by
          push_cast
          ring

/-- Every open ball in a nontrivial finite-dimensional real inner product space is a
`(p, p)`-extension domain for every `1 ≤ p ≤ ∞` and every radius `r : ℝ`. -/
theorem isExtensionDomain_ball [Nontrivial E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x₀ : E) (r : ℝ) :
    IsExtensionDomain volume (⟨ball x₀ r, isOpen_ball⟩ : Opens E) p p := by
  rcases le_or_gt r 0 with hr | hr
  · have hbot : (⟨ball x₀ r, isOpen_ball⟩ : Opens E) = ⊥ :=
      Opens.ext (Metric.ball_eq_empty.2 hr)
    rw [hbot]
    exact isExtensionDomain_empty
  · obtain ⟨T, hT⟩ := exists_extensionL_ball (E := E) (p := p) x₀ hr
    refine ⟨‖T‖₊, fun u ↦ ⟨T u, ?_, T.le_opNorm u⟩⟩
    have hTu : W1p.restrictL le_top (T u) = u := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        congrArg (· u) hT
    simpa only [hTu] using
      (W1p.value_restrictL_ae (Omega := (⊤ : Opens E)) (U := ⟨ball x₀ r, isOpen_ball⟩) le_top
        (T u)).symm

/-- Every open ball in a nontrivial finite-dimensional real inner product space is a
`(p, q)`-extension domain whenever `1 ≤ q ≤ p ≤ ∞`. -/
theorem isExtensionDomain_ball_of_le [Nontrivial E] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (x₀ : E) (r : ℝ) (hqp : q ≤ p) :
    IsExtensionDomain volume (⟨ball x₀ r, isOpen_ball⟩ : Opens E) p q :=
  isExtensionDomain_of_le isBounded_ball hqp (isExtensionDomain_ball x₀ r)

end FiniteDim

end ReductionAndBalls

/-! ### Section 4: Positive and Negative Planar Connected Bounded Witnesses -/

section PlanarWitnesses

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

/-- Positive witness: the open unit disc in `ℝ²` is a connected, bounded, nonempty
`(2, 1)`-extension domain. -/
theorem isExtensionDomain_unitDisc :
    IsPreconnected (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Bornology.IsBounded (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (ball (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty ∧
      IsExtensionDomain volume
        (⟨ball (0 : EuclideanSpace ℝ (Fin 2)) 1, isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin 2))) 2 1 := by
  have h1 : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h2 : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  refine ⟨(convex_ball (0 : Plane2) 1).isPreconnected, isBounded_ball,
    ⟨0, mem_ball_self zero_lt_one⟩, ?_⟩
  exact isExtensionDomain_ball_of_le (p := 2) (q := 1) (0 : Plane2) 1 (by norm_num)

private lemma isOpen_openBox (a b c d : ℝ) :
    IsOpen {x : Plane2 | a < x 0 ∧ x 0 < b ∧ c < x 1 ∧ x 1 < d} := by
  have h0 : Continuous fun x : Plane2 ↦ x 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun x : Plane2 ↦ x 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (isOpen_Ioi.preimage h0).inter
    ((isOpen_Iio.preimage h0).inter ((isOpen_Ioi.preimage h1).inter (isOpen_Iio.preimage h1)))

/-- The slit unit rectangle `(0, 2) × (0, 1) \ ({1} × [1/4, 1))` in `ℝ²`. -/
def slitUnitRect : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1 ∧ ¬(x 0 = 1 ∧ 1 / 4 ≤ x 1)}, by
    have h0 : Continuous fun x : Plane2 ↦ x 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun x : Plane2 ↦ x 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
    have hopen : IsOpen {x : Plane2 | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1} :=
      isOpen_openBox 0 2 0 1
    have hclosed : IsClosed {x : Plane2 | x 0 = 1 ∧ 1 / 4 ≤ x 1} :=
      (isClosed_singleton.preimage h0).inter (isClosed_Ici.preimage h1)
    convert hopen.inter hclosed.isOpen_compl using 1
    ext x
    simp [and_assoc]⟩

/-- Underlying set equality for `Sobolev.slitUnitRect`. -/
theorem coe_slitUnitRect :
    (slitUnitRect : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1 ∧ ¬(x 0 = 1 ∧ 1 / 4 ≤ x 1)} := by
  rfl

/-- Membership characterization for `Sobolev.slitUnitRect`. -/
@[simp, grind =]
theorem mem_slitUnitRect {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ slitUnitRect ↔
      0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1 ∧ ¬(x 0 = 1 ∧ 1 / 4 ≤ x 1) :=
  Iff.rfl

private abbrev mkPlane2 (a b : ℝ) : Plane2 :=
  WithLp.toLp 2 ![a, b]

/-- The slit unit rectangle `Sobolev.slitUnitRect` is nonempty. -/
theorem slitUnitRect_nonempty : (slitUnitRect : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨mkPlane2 1 (1 / 8), by rw [SetLike.mem_coe, mem_slitUnitRect]; norm_num⟩

private lemma openBox_subset_ball (a b c d : ℝ) (ha : 0 ≤ a) (hb : b ≤ 2) (hc : 0 ≤ c)
    (hd : d ≤ 1) :
    {x : Plane2 | a < x 0 ∧ x 0 < b ∧ c < x 1 ∧ x 1 < d} ⊆ ball (0 : Plane2) 3 := by
  intro x hx
  rcases hx with ⟨hx0, hx0', hx1, hx1'⟩
  rw [mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 < 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ‖x 0‖ ^ 2 < 2 ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith
    have h1 : ‖x 1‖ ^ 2 < 1 ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith
    linarith
  nlinarith [norm_nonneg x]

/-- The slit unit rectangle `Sobolev.slitUnitRect` is bounded. -/
theorem isBounded_slitUnitRect :
    Bornology.IsBounded (slitUnitRect : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (isBounded_ball (x := (0 : Plane2)) (r := 3)).subset fun x hx ↦ ?_
  rw [SetLike.mem_coe, mem_slitUnitRect] at hx
  exact openBox_subset_ball 0 2 0 1 le_rfl le_rfl le_rfl le_rfl ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩

private lemma convex_openBox (a b c d : ℝ) :
    Convex ℝ {x : Plane2 | a < x 0 ∧ x 0 < b ∧ c < x 1 ∧ x 1 < d} := by
  intro x hx y hy s t hs ht hst
  rcases hx with ⟨hx0, hx0', hx1, hx1'⟩
  rcases hy with ⟨hy0, hy0', hy1, hy1'⟩
  have hbound : ∀ {u v l r : ℝ}, l < u → u < r → l < v → v < r →
      l < s * u + t * v ∧ s * u + t * v < r := by
    intro u v l r hlu hur hlv hvr
    rcases hs.eq_or_lt with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      subst ht1
      exact ⟨by linarith, by linarith⟩
    · have h1 : s * l < s * u := mul_lt_mul_of_pos_left hlu hs_pos
      have h2 : t * l ≤ t * v := mul_le_mul_of_nonneg_left hlv.le ht
      have h3 : s * u < s * r := mul_lt_mul_of_pos_left hur hs_pos
      have h4 : t * v ≤ t * r := mul_le_mul_of_nonneg_left hvr.le ht
      have hl : s * l + t * l = l := by rw [← add_mul, hst, one_mul]
      have hr : s * r + t * r = r := by rw [← add_mul, hst, one_mul]
      exact ⟨by linarith, by linarith⟩
  exact ⟨(hbound hx0 hx0' hy0 hy0').1, (hbound hx0 hx0' hy0 hy0').2,
    (hbound hx1 hx1' hy1 hy1').1, (hbound hx1 hx1' hy1 hy1').2⟩

/-- The slit unit rectangle `Sobolev.slitUnitRect` is preconnected. -/
theorem isPreconnected_slitUnitRect :
    IsPreconnected (slitUnitRect : Set (EuclideanSpace ℝ (Fin 2))) := by
  let L : Set Plane2 := {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}
  let R : Set Plane2 := {x | 1 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1}
  let B : Set Plane2 := {x | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1 / 4}
  have hLB : IsPreconnected (L ∪ B) :=
    (convex_openBox 0 1 0 1).isPreconnected.union' ⟨mkPlane2 (1 / 2) (1 / 8), by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num⟩
      (convex_openBox 0 2 0 (1 / 4)).isPreconnected
  have hLBR : IsPreconnected ((L ∪ B) ∪ R) :=
    hLB.union' ⟨mkPlane2 (3 / 2) (1 / 8),
      Or.inr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
      (convex_openBox 1 2 0 1).isPreconnected
  have heq : (L ∪ B) ∪ R = (slitUnitRect : Set Plane2) := by
    ext x
    rw [SetLike.mem_coe, mem_slitUnitRect]
    constructor
    · rintro ((hx | hx) | hx)
      · refine ⟨hx.1, by linarith [hx.2.1], hx.2.2.1, hx.2.2.2,
          fun h ↦ by linarith [h.1, hx.2.1]⟩
      · refine ⟨hx.1, hx.2.1, hx.2.2.1, by linarith [hx.2.2.2],
          fun h ↦ by linarith [h.2, hx.2.2.2]⟩
      · refine ⟨by linarith [hx.1], hx.2.1, hx.2.2.1, hx.2.2.2,
          fun h ↦ by linarith [h.1, hx.1]⟩
    · rintro ⟨hx0, hx0', hx1, hx1', hnot⟩
      rcases lt_trichotomy (x 0) 1 with hlt | heq1 | hgt
      · exact Or.inl (Or.inl ⟨hx0, hlt, hx1, hx1'⟩)
      · exact Or.inl (Or.inr ⟨hx0, hx0', hx1, lt_of_not_ge fun hge ↦ hnot ⟨heq1, hge⟩⟩)
      · exact Or.inr ⟨hgt, hx0', hx1, hx1'⟩
  rwa [← heq]

private def slitWitnessFun (x : Plane2) : ℝ :=
  if x 0 < 1 then max 0 (min 1 (4 * (x 1 - 3 / 8))) else 0

private lemma abs_slitWitnessFun_le_one (x : Plane2) : |slitWitnessFun x| ≤ 1 := by
  dsimp only [slitWitnessFun]
  split_ifs
  · rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · norm_num

private lemma lipschitzWith_slitProfile :
    LipschitzWith 4 (fun x : Plane2 ↦ max 0 (min 1 (4 * (x 1 - 3 / 8)))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  have h1 : |max 0 (min 1 (4 * (x 1 - 3 / 8))) - max 0 (min 1 (4 * (y 1 - 3 / 8)))| ≤
      |min 1 (4 * (x 1 - 3 / 8)) - min 1 (4 * (y 1 - 3 / 8))| :=
    (abs_max_sub_max_le_max (0 : ℝ) (min 1 (4 * (x 1 - 3 / 8)))
      0 (min 1 (4 * (y 1 - 3 / 8)))).trans (by
        rw [sub_self, abs_zero]
        exact max_le (abs_nonneg _) le_rfl)
  have h2 : |min 1 (4 * (x 1 - 3 / 8)) - min 1 (4 * (y 1 - 3 / 8))| ≤
      |4 * (x 1 - 3 / 8) - 4 * (y 1 - 3 / 8)| :=
    (abs_min_sub_min_le_max (1 : ℝ) (4 * (x 1 - 3 / 8)) 1 (4 * (y 1 - 3 / 8))).trans (by
      rw [sub_self, abs_zero]
      exact max_le (abs_nonneg _) le_rfl)
  have h3 : |4 * (x 1 - 3 / 8) - 4 * (y 1 - 3 / 8)| = 4 * |x 1 - y 1| := by
    rw [show 4 * (x 1 - 3 / 8) - 4 * (y 1 - 3 / 8) = 4 * (x 1 - y 1) by ring, abs_mul]
    norm_num
  have h4 : |x 1 - y 1| ≤ dist x y := by
    rw [dist_eq_norm]
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  calc |max 0 (min 1 (4 * (x 1 - 3 / 8))) - max 0 (min 1 (4 * (y 1 - 3 / 8)))|
      ≤ |min 1 (4 * (x 1 - 3 / 8)) - min 1 (4 * (y 1 - 3 / 8))| := h1
    _ ≤ |4 * (x 1 - 3 / 8) - 4 * (y 1 - 3 / 8)| := h2
    _ = 4 * |x 1 - y 1| := h3
    _ ≤ (4 : ℝ≥0) * dist x y := by
        norm_cast
        exact mul_le_mul_of_nonneg_left h4 zero_le_four

private lemma exists_open_nhds_lipschitzOnWith_slitWitnessFun {x : Plane2}
    (hx : x ∈ (slitUnitRect : Set Plane2)) :
    ∃ U : Set Plane2, IsOpen U ∧ x ∈ U ∧ LipschitzOnWith 4 slitWitnessFun U := by
  rw [SetLike.mem_coe, mem_slitUnitRect] at hx
  rcases lt_trichotomy (x 0) 1 with hlt | heq | hgt
  · refine ⟨{y : Plane2 | y 0 < 1},
      isOpen_Iio.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous, hlt, ?_⟩
    intro y hy z hz
    have hy0 : y 0 < 1 := hy
    have hz0 : z 0 < 1 := hz
    simpa only [slitWitnessFun, hy0, hz0, ↓reduceIte] using lipschitzWith_slitProfile y z
  · have hy1 : x 1 < 1 / 4 := lt_of_not_ge fun hge ↦ hx.2.2.2.2 ⟨heq, hge⟩
    refine ⟨{y : Plane2 | y 1 < 1 / 4},
      isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous, hy1, ?_⟩
    have hzero : ∀ y ∈ ({y : Plane2 | y 1 < 1 / 4} : Set Plane2), slitWitnessFun y = 0 := by
      intro y hy
      dsimp only [slitWitnessFun]
      split_ifs
      · refine max_eq_left (min_le_of_right_le ?_)
        linarith [show y 1 < 1 / 4 from hy]
      · rfl
    intro y hy z hz
    simp [hzero y hy, hzero z hz]
  · refine ⟨{y : Plane2 | 1 < y 0},
      isOpen_Ioi.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous, hgt, ?_⟩
    have hzero : ∀ y ∈ ({y : Plane2 | 1 < y 0} : Set Plane2), slitWitnessFun y = 0 := by
      intro y hy
      have hy0 : ¬ y 0 < 1 := not_lt.2 (le_of_lt hy)
      simp [slitWitnessFun, hy0]
    intro y hy z hz
    simp [hzero y hy, hzero z hz]

private lemma locallyLipschitzOn_slitWitnessFun :
    LocallyLipschitzOn (slitUnitRect : Set Plane2) slitWitnessFun := by
  intro x hx
  obtain ⟨U, hU, hxU, hlip⟩ := exists_open_nhds_lipschitzOnWith_slitWitnessFun hx
  exact ⟨4, U, nhdsWithin_le_nhds (hU.mem_nhds hxU), hlip⟩

private lemma norm_fderiv_slitWitnessFun_le {x : Plane2} (hx : x ∈ (slitUnitRect : Set Plane2)) :
    ‖fderiv ℝ slitWitnessFun x‖ ≤ 4 := by
  obtain ⟨U, hU, hxU, hlip⟩ := exists_open_nhds_lipschitzOnWith_slitWitnessFun hx
  simpa using norm_fderiv_le_of_lipschitzOn ℝ (hU.mem_nhds hxU) hlip

private lemma volume_eq_zero_x0_eq_one :
    volume ({x : Plane2 | x 0 = 1} : Set Plane2) = 0 := by
  let V : Submodule ℝ Plane2 := LinearMap.ker (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
  let H : AffineSubspace ℝ Plane2 := AffineSubspace.mk' (mkPlane2 1 0) V
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have hmem : mkPlane2 0 0 ∈ H := htop ▸ trivial
    rw [AffineSubspace.mem_mk'] at hmem
    have h0 : (mkPlane2 0 0 -ᵥ mkPlane2 1 0) 0 = 0 := LinearMap.mem_ker.1 hmem
    simp [vsub_eq_sub, PiLp.sub_apply] at h0
  have hcoe : (H : Set Plane2) = {x : Plane2 | x 0 = 1} := by
    ext x
    rw [SetLike.mem_coe, AffineSubspace.mem_mk']
    change (x -ᵥ mkPlane2 1 0) 0 = 0 ↔ x 0 = 1
    simp [vsub_eq_sub, PiLp.sub_apply, sub_eq_zero]
  rw [← hcoe]
  exact Measure.addHaar_affineSubspace volume H hH_ne_top

/-- **Negative witness (failure of Sobolev extension for every `(p, q)`).** The slit unit
rectangle `Sobolev.slitUnitRect` is a nonempty, bounded, connected open subset of `ℝ²` which is
not a `(p, q)`-extension domain for any `1 ≤ p, q ≤ ∞`. -/
theorem not_isExtensionDomain_slitUnitRect {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ¬ IsExtensionDomain volume slitUnitRect p q := by
  intro hExt
  have hfinSlit : IsFiniteMeasure (volume.restrict (slitUnitRect : Set Plane2)) :=
    isFiniteMeasure_restrict.2 isBounded_slitUnitRect.measure_lt_top.ne
  have hweak : HasWeakFDerivOn volume slitUnitRect slitWitnessFun (fderiv ℝ slitWitnessFun) :=
    locallyLipschitzOn_slitWitnessFun.hasWeakFDerivOn_fderiv
  have hmem_u : MemLp slitWitnessFun p (volume.restrict (slitUnitRect : Set Plane2)) :=
    MemLp.of_bound hweak.locallyIntegrableOn.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using abs_slitWitnessFun_le_one x)
  have hmem_D : MemLp (fderiv ℝ slitWitnessFun) p (volume.restrict (slitUnitRect : Set Plane2)) :=
    MemLp.of_bound hweak.locallyIntegrableOn_deriv.aestronglyMeasurable 4
      ((ae_restrict_iff' slitUnitRect.isOpen.measurableSet).2
        (Eventually.of_forall fun _ hx ↦ norm_fderiv_slitWitnessFun_le hx))
  obtain ⟨u, hu_val, _⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hmem_u hmem_D hweak
  obtain ⟨_, hC⟩ := hExt.exists_extension
  obtain ⟨v, hv_val, _⟩ := hC u
  have hv_slit : (W1p.value v : Plane2 → ℝ) =ᵐ[volume.restrict (slitUnitRect : Set Plane2)]
      slitWitnessFun :=
    hv_val.trans hu_val
  -- Restrict the extension `v` to the upper rectangle `(0, 2) × (5/8, 1)` crossing the slit.
  let rectTop : Opens Plane2 :=
    ⟨{x | 0 < x 0 ∧ x 0 < 2 ∧ 5 / 8 < x 1 ∧ x 1 < 1}, isOpen_openBox 0 2 (5 / 8) 1⟩
  let rectLeft : Opens Plane2 :=
    ⟨{x | 0 < x 0 ∧ x 0 < 1 ∧ 5 / 8 < x 1 ∧ x 1 < 1}, isOpen_openBox 0 1 (5 / 8) 1⟩
  let rectRight : Opens Plane2 :=
    ⟨{x | 1 < x 0 ∧ x 0 < 2 ∧ 5 / 8 < x 1 ∧ x 1 < 1}, isOpen_openBox 1 2 (5 / 8) 1⟩
  have hLT : rectLeft ≤ rectTop := fun _ hx ↦ ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩
  have hRT : rectRight ≤ rectTop := fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hLS : rectLeft ≤ slitUnitRect := fun _ hx ↦
    ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2.1], hx.2.2.2,
      fun h ↦ by linarith [h.1, hx.2.1]⟩
  have hRS : rectRight ≤ slitUnitRect := fun _ hx ↦
    ⟨by linarith [hx.1], hx.2.1, by linarith [hx.2.2.1], hx.2.2.2,
      fun h ↦ by linarith [h.1, hx.1]⟩
  have hfinTop : IsFiniteMeasure (volume.restrict (rectTop : Set Plane2)) :=
    isFiniteMeasure_restrict.2
      ((measure_mono
        (openBox_subset_ball 0 2 (5 / 8) 1 le_rfl le_rfl (by norm_num) le_rfl)).trans_lt
        measure_ball_lt_top).ne
  let w : W1p volume rectTop q := W1p.restrictL le_top v
  have hw_v : (W1p.value w : Plane2 → ℝ) =ᵐ[volume.restrict (rectTop : Set Plane2)] W1p.value v :=
    W1p.value_restrictL_ae (Omega := (⊤ : Opens Plane2)) (U := rectTop) le_top v
  have hw_left_one :
      ∀ᵐ x ∂volume.restrict (rectLeft : Set Plane2), W1p.value w x = 1 := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hLT hw_v
    have h2 := ae_restrict_of_ae_restrict_of_subset hLS hv_slit
    filter_upwards [h1, h2, ae_restrict_mem rectLeft.isOpen.measurableSet] with x hx1 hx2 hxL
    rw [hx1, hx2]
    have hx0 : x 0 < 1 := hxL.2.1
    have hlin : (1 : ℝ) ≤ 4 * (x 1 - 3 / 8) := by linarith [hxL.2.2.1]
    simp only [slitWitnessFun, hx0, ↓reduceIte, min_eq_left hlin, max_eq_right zero_le_one]
  have hw_right_zero :
      ∀ᵐ x ∂volume.restrict (rectRight : Set Plane2), W1p.value w x = 0 := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hRT hw_v
    have h2 := ae_restrict_of_ae_restrict_of_subset hRS hv_slit
    filter_upwards [h1, h2, ae_restrict_mem rectRight.isOpen.measurableSet] with x hx1 hx2 hxR
    rw [hx1, hx2]
    have hx0 : ¬ x 0 < 1 := not_lt.2 (le_of_lt hxR.1)
    simp only [slitWitnessFun, hx0, ↓reduceIte]
  have hgrad_left :
      ∀ᵐ x ∂volume.restrict (rectLeft : Set Plane2), W1p.gradient w x = 0 := by
    have hsub_val : ∀ᵐ x ∂volume.restrict (rectLeft : Set Plane2),
        W1p.value (w - W1p.const (mu := volume) (Omega := rectTop) (p := q) 1) x = 0 := by
      have hsub := ae_restrict_of_ae_restrict_of_subset hLT
        (W1p.value_sub_ae w (W1p.const (mu := volume) (Omega := rectTop) (p := q) 1))
      have hc := ae_restrict_of_ae_restrict_of_subset hLT
        (Lp.coeFn_const q (volume.restrict (rectTop : Set Plane2)) (1 : ℝ))
      filter_upwards [hsub, hc, hw_left_one] with x hxs hxc hx1
      rw [hxs, Pi.sub_apply, W1p.value_const, hxc, Function.const_apply, hx1, sub_self]
    have hsub_grad := W1p.gradient_ae_eq_zero_of_value_ae_eq_zero hLT hsub_val
    filter_upwards [hsub_grad] with x hx
    simpa only [W1p.gradient_sub, W1p.gradient_const, sub_zero] using hx
  have hgrad_right :
      ∀ᵐ x ∂volume.restrict (rectRight : Set Plane2), W1p.gradient w x = 0 :=
    W1p.gradient_ae_eq_zero_of_value_ae_eq_zero hRT hw_right_zero
  have hgrad_zero : W1p.gradient w = 0 := by
    apply Lp.ext
    have hline : ∀ᵐ x : Plane2 ∂volume, x 0 ≠ 1 :=
      measure_eq_zero_iff_ae_notMem.mp volume_eq_zero_x0_eq_one
    have hL := (ae_restrict_iff' rectLeft.isOpen.measurableSet).1 hgrad_left
    have hR := (ae_restrict_iff' rectRight.isOpen.measurableSet).1 hgrad_right
    have hTop : ∀ᵐ x ∂volume.restrict (rectTop : Set Plane2), W1p.gradient w x = 0 := by
      rw [ae_restrict_iff' rectTop.isOpen.measurableSet]
      filter_upwards [hline, hL, hR] with x hne hxl hxr hxT
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hxl ⟨hxT.1, hlt, hxT.2.2⟩
      · exact hxr ⟨hgt, hxT.2⟩
    filter_upwards [hTop, Lp.coeFn_zero Plane2 q (volume.restrict (rectTop : Set Plane2))]
      with x hx1 hx2
    rw [hx1, hx2, Pi.zero_apply]
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (convex_openBox 0 2 (5 / 8) 1).isPreconnected hgrad_zero
  have hc_one : c = 1 := by
    have hne : (volume (rectLeft : Set Plane2)) ≠ 0 :=
      (rectLeft.isOpen.measure_pos volume
        ⟨mkPlane2 (1 / 2) (3 / 4), by norm_num, by norm_num, by norm_num, by norm_num⟩).ne'
    have hnb : (ae (volume.restrict (rectLeft : Set Plane2))).NeBot :=
      ae_neBot.2 (by rwa [Ne, Measure.restrict_eq_zero])
    have hae : ∀ᵐ x ∂volume.restrict (rectLeft : Set Plane2), c = 1 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hLT hc, hw_left_one] with x hxc hx1
      exact hxc.symm.trans hx1
    exact hae.exists.choose_spec
  have hc_zero : c = 0 := by
    have hne : (volume (rectRight : Set Plane2)) ≠ 0 :=
      (rectRight.isOpen.measure_pos volume
        ⟨mkPlane2 (3 / 2) (3 / 4), by norm_num, by norm_num, by norm_num, by norm_num⟩).ne'
    have hnb : (ae (volume.restrict (rectRight : Set Plane2))).NeBot :=
      ae_neBot.2 (by rwa [Ne, Measure.restrict_eq_zero])
    have hae : ∀ᵐ x ∂volume.restrict (rectRight : Set Plane2), c = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hRT hc, hw_right_zero] with x hxc hx0
      exact hxc.symm.trans hx0
    exact hae.exists.choose_spec
  exact one_ne_zero (hc_one.symm.trans hc_zero)

end PlanarWitnesses

end Sobolev

end
