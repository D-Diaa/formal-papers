/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Double-Phase Musielak–Orlicz Lebesgue Spaces and Modular–Norm Relations

Vector-valued Musielak–Orlicz double-phase Lebesgue spaces `DoublePhase.DoublePhaseLp E μ p q a`
($L^{\mathcal{H}}(\mu; E)$ for $\mathcal{H}(x, t) = |t|^p + \max(a(x), 0)|t|^q$ with $1 < p \le q$
and $0 \le a$ $\mu$-a.e.), normed abelian group and vector space structure under the Luxemburg norm,
exact modular-norm characterizations, two-sided power bounds on and outside the unit ball,
equivalence of norm and modular convergence/divergence, and a concrete realization on $[0, 1]$.

## Main declarations
* `DoublePhase.IsDoublePhase`, `DoublePhase.weightedMeasure`, `DoublePhase.doublePhaseDensity`,
  `DoublePhase.eModular`, `DoublePhase.modular`, `DoublePhase.MemDoublePhaseLp`,
  `DoublePhase.memDoublePhaseLp_iff_memLp_and_weighted`, `DoublePhase.integrable_parts_of_mem`,
  `DoublePhase.eLuxemburgNorm`, `DoublePhase.luxemburgNorm`, `DoublePhase.luxemburgNorm_eq_sInf`,
  `DoublePhase.DoublePhaseLp`.
* `DoublePhase.DoublePhaseLp.lpModular`, `DoublePhase.DoublePhaseLp.lpModular_eq_add_parts`,
  `DoublePhase.DoublePhaseLp.norm_le_iff_parts_le_one`,
  `DoublePhase.DoublePhaseLp.parts_div_norm_eq_one`,
  `DoublePhase.DoublePhaseLp.norm_eq_iff_modular_smul_eq_one`,
  `DoublePhase.DoublePhaseLp.norm_lt_one_iff_modular_lt_one`,
  `DoublePhase.DoublePhaseLp.rpow_q_le_modular_of_norm_le_one`,
  `DoublePhase.DoublePhaseLp.modular_le_rpow_p_of_norm_le_one`,
  `DoublePhase.DoublePhaseLp.rpow_p_le_modular_of_one_le_norm`,
  `DoublePhase.DoublePhaseLp.modular_le_rpow_q_of_one_le_norm`,
  `DoublePhase.DoublePhaseLp.tendsto_norm_zero_iff_tendsto_modular_zero`,
  `DoublePhase.DoublePhaseLp.tendsto_norm_atTop_iff_tendsto_modular_atTop`.
* `DoublePhase.instIsDoublePhaseIccSq`, `DoublePhase.witnessOneIcc`,
  `DoublePhase.lpModular_witnessOneIcc`.
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace DoublePhase

/-! ### 1. Double-phase parameters, weighted measure, and convex density -/

section ParametersAndMeasure
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : ℝ} {a : α → ℝ}

/-- Admissibility conditions for a double-phase Musielak–Orlicz Lebesgue space:
exponents `1 < p ≤ q` and a `μ`-a.e. strongly measurable, `μ`-a.e. nonnegative weight `a`. -/
class IsDoublePhase (μ : Measure α) (p q : ℝ) (a : α → ℝ) : Prop where
  /-- Strict lower reflexivity bound `1 < p`. -/
  one_lt_p : 1 < p
  /-- Exponent ordering `p ≤ q`. -/
  p_le_q : p ≤ q
  /-- The modulating weight is `μ`-almost everywhere strongly measurable. -/
  aestronglyMeasurable_weight : AEStronglyMeasurable a μ
  /-- The modulating weight is `μ`-almost everywhere nonnegative. -/
  weight_nonneg_ae : ∀ᵐ x ∂μ, 0 ≤ a x

theorem IsDoublePhase.p_pos (h : IsDoublePhase μ p q a) : 0 < p := zero_lt_one.trans h.one_lt_p

theorem IsDoublePhase.one_lt_q (h : IsDoublePhase μ p q a) : 1 < q := h.one_lt_p.trans_le h.p_le_q

theorem IsDoublePhase.q_pos (h : IsDoublePhase μ p q a) : 0 < q := zero_lt_one.trans h.one_lt_q

theorem IsDoublePhase.aemeasurable_weight (h : IsDoublePhase μ p q a) : AEMeasurable a μ :=
  h.aestronglyMeasurable_weight.aemeasurable

theorem IsDoublePhase.fact_one_le_ofReal_p (h : IsDoublePhase μ p q a) :
    Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.one_lt_p.le⟩

theorem IsDoublePhase.fact_one_le_ofReal_q (h : IsDoublePhase μ p q a) :
    Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr h.one_lt_q.le⟩

/-- The weighted measure `a(x) dμ` given by `μ.withDensity (fun x ↦ ENNReal.ofReal (a x))`. -/
def weightedMeasure (μ : Measure α) (a : α → ℝ) : Measure α :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (a x))

theorem weightedMeasure_def (μ : Measure α) (a : α → ℝ) :
    weightedMeasure μ a = μ.withDensity (fun x ↦ ENNReal.ofReal (a x)) := by rfl

theorem weightedMeasure_absolutelyContinuous (μ : Measure α) (a : α → ℝ) :
    weightedMeasure μ a ≪ μ := withDensity_absolutelyContinuous μ _

theorem lintegral_weightedMeasure (ha : AEMeasurable a μ) (g : α → ℝ≥0∞) :
    ∫⁻ x, g x ∂weightedMeasure μ a = ∫⁻ x, ENNReal.ofReal (a x) * g x ∂μ :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable₀ μ ha.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g

theorem integral_weightedMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ha : AEMeasurable a μ) (ha_nn : ∀ᵐ x ∂μ, 0 ≤ a x) (g : α → F) :
    ∫ x, g x ∂weightedMeasure μ a = ∫ x, a x • g x ∂μ := by
  rw [weightedMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ ha.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ha_nn.mono fun _ hx ↦ by dsimp only; rw [ENNReal.toReal_ofReal hx])

instance instSigmaFiniteWeightedMeasure [SigmaFinite μ] (a : α → ℝ) :
    SigmaFinite (weightedMeasure μ a) :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top
end ParametersAndMeasure

section Density
variable {α : Type*}
/-- Symmetric double-phase density `|t|^p + max (a x) 0 * |t|^q`. -/
def doublePhaseDensity (p q : ℝ) (a : α → ℝ) (x : α) (t : ℝ) : ℝ :=
  |t| ^ p + max (a x) 0 * |t| ^ q

theorem doublePhaseDensity_def (p q : ℝ) (a : α → ℝ) (x : α) :
    doublePhaseDensity p q a x = fun t ↦ |t| ^ p + max (a x) 0 * |t| ^ q := by rfl

@[simp, grind =] theorem doublePhaseDensity_apply (p q : ℝ) (a : α → ℝ) (x : α) (t : ℝ) :
    doublePhaseDensity p q a x t = |t| ^ p + max (a x) 0 * |t| ^ q := by rfl

theorem doublePhaseDensity_zero {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a : α → ℝ) (x : α) :
    doublePhaseDensity p q a x 0 = 0 := by simp [Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']

theorem doublePhaseDensity_nonneg (p q : ℝ) (a : α → ℝ) (x : α) (t : ℝ) :
    0 ≤ doublePhaseDensity p q a x t := by rw [doublePhaseDensity_apply]; positivity

theorem doublePhaseDensity_neg (p q : ℝ) (a : α → ℝ) (x : α) (t : ℝ) :
    doublePhaseDensity p q a x (-t) = doublePhaseDensity p q a x t := by
  simp [doublePhaseDensity_apply]

theorem doublePhaseDensity_of_nonneg {p q : ℝ} {a : α → ℝ} {x : α} {t : ℝ}
    (ha : 0 ≤ a x) (ht : 0 ≤ t) : doublePhaseDensity p q a x t = t ^ p + a x * t ^ q := by
  simp [doublePhaseDensity_apply, abs_of_nonneg ht, max_eq_left ha]

theorem monotoneOn_doublePhaseDensity {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (a : α → ℝ) (x : α) :
    MonotoneOn (doublePhaseDensity p q a x) (Ici 0) := fun _ hs _ ht hst ↦ by
  simp only [doublePhaseDensity_apply, abs_of_nonneg hs, abs_of_nonneg ht]
  exact add_le_add (Real.rpow_le_rpow hs hst hp)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hst hq) (le_max_right _ _))

theorem convexOn_doublePhaseDensity {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (a : α → ℝ) (x : α) :
    ConvexOn ℝ univ (doublePhaseDensity p q a x) := by
  have hpow : ∀ {r : ℝ}, 1 ≤ r → ConvexOn ℝ univ (fun t : ℝ ↦ |t| ^ r) := fun {r} hr ↦
    ⟨convex_univ, fun s _ t _ u v hu hv huv ↦ (Real.rpow_le_rpow (abs_nonneg _)
      ((abs_add_le _ _).trans (by simp [smul_eq_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]))
      (zero_le_one.trans hr)).trans ((convexOn_rpow hr).2 (abs_nonneg s) (abs_nonneg t) hu hv huv)⟩
  exact (hpow hp).add ((hpow hq).smul (le_max_right (a x) 0))
end Density

/-! ### 2. Modular, membership, and Luxemburg norm -/

section ModularAndLuxemburg
variable {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {μ : Measure α} {p q : ℝ} {a : α → ℝ}

/-- Extended-real double-phase modular `∫⁻ x, ofReal (‖u x‖ ^ p + max (a x) 0 * ‖u x‖ ^ q) ∂μ`. -/
def eModular (μ : Measure α) (p q : ℝ) (a : α → ℝ) (u : α → E) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ p + max (a x) 0 * ‖u x‖ ^ q) ∂μ

theorem eModular_def (μ : Measure α) (p q : ℝ) (a : α → ℝ) (u : α → E) :
    eModular μ p q a u = ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ p + max (a x) 0 * ‖u x‖ ^ q) ∂μ := by rfl

/-- Real-valued double-phase modular `∫ x, (‖u x‖ ^ p + a x * ‖u x‖ ^ q) ∂μ`. -/
def modular (μ : Measure α) (p q : ℝ) (a : α → ℝ) (u : α → E) : ℝ :=
  ∫ x, (‖u x‖ ^ p + a x * ‖u x‖ ^ q) ∂μ

theorem modular_def (μ : Measure α) (p q : ℝ) (a : α → ℝ) (u : α → E) :
    modular μ p q a u = ∫ x, (‖u x‖ ^ p + a x * ‖u x‖ ^ q) ∂μ := by rfl

/-- Membership predicate: `u` is `μ`-a.e. strongly measurable with `eModular μ p q a u < ⊤`. -/
def MemDoublePhaseLp (μ : Measure α) (p q : ℝ) (a : α → ℝ) (u : α → E) : Prop :=
  AEStronglyMeasurable u μ ∧ eModular μ p q a u < ⊤

@[simp, grind =] theorem memDoublePhaseLp_iff {u : α → E} :
    MemDoublePhaseLp μ p q a u ↔ AEStronglyMeasurable u μ ∧ eModular μ p q a u < ⊤ := Iff.rfl

/-- Extended Luxemburg norm on raw functions `u : α → E`. -/
def eLuxemburgNorm (μ : Measure α) (p q : ℝ) (a : α → ℝ) (u : α → E) : ℝ≥0∞ :=
  ⨅ (lam : ℝ≥0) (_ : 0 < lam)
    (_ : eModular μ p q a (fun x ↦ (lam : ℝ)⁻¹ * ‖u x‖) ≤ 1), (lam : ℝ≥0∞)

theorem eLuxemburgNorm_def (μ : Measure α) (p q : ℝ) (a : α → ℝ) (u : α → E) :
    eLuxemburgNorm μ p q a u = ⨅ (lam : ℝ≥0) (_ : 0 < lam)
      (_ : eModular μ p q a (fun x ↦ (lam : ℝ)⁻¹ * ‖u x‖) ≤ 1), (lam : ℝ≥0∞) := by rfl

/-- Real-valued Luxemburg norm `(eLuxemburgNorm μ p q a u).toReal`. -/
def luxemburgNorm (μ : Measure α) (p q : ℝ) (a : α → ℝ) (u : α → E) : ℝ :=
  (eLuxemburgNorm μ p q a u).toReal

theorem luxemburgNorm_def (μ : Measure α) (p q : ℝ) (a : α → ℝ) (u : α → E) :
    luxemburgNorm μ p q a u = (eLuxemburgNorm μ p q a u).toReal := by rfl

theorem luxemburgNorm_nonneg (μ : Measure α) (p q : ℝ) (a : α → ℝ) (u : α → E) :
    0 ≤ luxemburgNorm μ p q a u := ENNReal.toReal_nonneg

private lemma eModular_congr_norm_ae {u : α → E} {v : α → F}
    (h : (fun x ↦ ‖u x‖) =ᵐ[μ] fun x ↦ ‖v x‖) : eModular μ p q a u = eModular μ p q a v :=
  lintegral_congr_ae (h.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])

theorem eModular_congr_ae {u v : α → E} (h : u =ᵐ[μ] v) :
    eModular μ p q a u = eModular μ p q a v :=
  eModular_congr_norm_ae (h.mono fun _ hx ↦ congrArg norm hx)

theorem modular_congr_ae {u v : α → E} (h : u =ᵐ[μ] v) : modular μ p q a u = modular μ p q a v :=
  integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

private lemma eLuxemburgNorm_congr_norm_ae {u : α → E} {v : α → F}
    (h : (fun x ↦ ‖u x‖) =ᵐ[μ] fun x ↦ ‖v x‖) :
    eLuxemburgNorm μ p q a u = eLuxemburgNorm μ p q a v := by
  rw [eLuxemburgNorm_def, eLuxemburgNorm_def]; refine iInf_congr fun lam ↦ iInf_congr fun _ ↦ ?_
  exact congrArg (fun P : Prop ↦ ⨅ (_ : P), (lam : ℝ≥0∞)) (congrArg (· ≤ 1)
    (eModular_congr_norm_ae (p := p) (q := q) (a := a)
      (h.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])))

theorem eLuxemburgNorm_congr_ae {u v : α → E} (h : u =ᵐ[μ] v) :
    eLuxemburgNorm μ p q a u = eLuxemburgNorm μ p q a v :=
  eLuxemburgNorm_congr_norm_ae (h.mono fun _ hx ↦ congrArg norm hx)

theorem luxemburgNorm_congr_ae {u v : α → E} (h : u =ᵐ[μ] v) :
    luxemburgNorm μ p q a u = luxemburgNorm μ p q a v := by
  rw [luxemburgNorm_def, luxemburgNorm_def, eLuxemburgNorm_congr_ae h]

@[simp] theorem eModular_zero (μ : Measure α) (hp : 0 < p) (hq : 0 < q) (a : α → ℝ) :
    eModular μ p q a (0 : α → E) = 0 := by
  simp [eModular_def, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']

@[simp] theorem modular_zero (μ : Measure α) (hp : 0 < p) (hq : 0 < q) (a : α → ℝ) :
    modular μ p q a (0 : α → E) = 0 := by
  simp [modular_def, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']

@[simp] theorem eModular_neg (μ : Measure α) (p q : ℝ) (a : α → ℝ) (u : α → E) :
    eModular μ p q a (-u) = eModular μ p q a u := by simp [eModular_def]

@[simp] theorem eLuxemburgNorm_neg (μ : Measure α) (p q : ℝ) (a : α → ℝ) (u : α → E) :
    eLuxemburgNorm μ p q a (-u) = eLuxemburgNorm μ p q a u :=
  eLuxemburgNorm_congr_norm_ae (.of_forall fun x ↦ norm_neg (u x))

@[simp] theorem eLuxemburgNorm_zero (μ : Measure α) (hp : 0 < p) (hq : 0 < q) (a : α → ℝ) :
    eLuxemburgNorm μ p q a (0 : α → E) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add, eLuxemburgNorm_def]
  refine iInf_le_of_le ε (iInf_le_of_le hε (iInf_le_of_le ?_ le_rfl))
  rw [show (fun x : α ↦ (ε : ℝ)⁻¹ * ‖(0 : α → E) x‖) = 0 by ext; simp, eModular_zero μ hp hq a]
  exact zero_le_one

private lemma eModular_scale_le (u : α → E) {c : ℝ} (hc : 0 ≤ c) :
    eModular μ p q a (fun x ↦ c * ‖u x‖) ≤
      ENNReal.ofReal (max (c ^ p) (c ^ q)) * eModular μ p q a u := by
  have hC : 0 ≤ max (c ^ p) (c ^ q) := (Real.rpow_nonneg hc p).trans (le_max_left _ _)
  rw [eModular_def, eModular_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [← ENNReal.ofReal_mul hC, Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _)),
    Real.mul_rpow hc (norm_nonneg _), Real.mul_rpow hc (norm_nonneg _)]
  have h2 : max (a x) 0 * (c ^ q * ‖u x‖ ^ q) ≤
      max (c ^ p) (c ^ q) * (max (a x) 0 * ‖u x‖ ^ q) := by
    rw [← mul_assoc, mul_comm (max (a x) 0) (c ^ q), mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  exact ENNReal.ofReal_le_ofReal (by
    linarith [mul_le_mul_of_nonneg_right (le_max_left (c ^ p) (c ^ q))
      (show 0 ≤ ‖u x‖ ^ p by positivity)])

section WithDoublePhase
variable [h : IsDoublePhase μ p q a]

/-- Characterization of `MemDoublePhaseLp`: `u` belongs to the double-phase Lebesgue space iff
`u ∈ L^p(μ; E)` and `u ∈ L^q(weightedMeasure μ a; E)`. -/
theorem memDoublePhaseLp_iff_memLp_and_weighted {u : α → E} :
    MemDoublePhaseLp μ p q a u ↔
      MemLp u (ENNReal.ofReal p) μ ∧ MemLp u (ENNReal.ofReal q) (weightedMeasure μ a) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr h.p_pos).ne'
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr h.q_pos).ne'
  have hp_eq : ∀ x, ‖u x‖ₑ ^ (ENNReal.ofReal p).toReal = ENNReal.ofReal (‖u x‖ ^ p) := fun x ↦ by
    rw [ENNReal.toReal_ofReal h.p_pos.le, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h.p_pos.le]
  have hq_eq : ∫⁻ x, ‖u x‖ₑ ^ (ENNReal.ofReal q).toReal ∂weightedMeasure μ a =
      ∫⁻ x, ENNReal.ofReal (max (a x) 0 * ‖u x‖ ^ q) ∂μ := by
    rw [lintegral_weightedMeasure h.aemeasurable_weight]; refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.toReal_ofReal h.q_pos.le, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h.q_pos.le]
    rcases le_total (a x) 0 with hle | hge
    · simp [ENNReal.ofReal_of_nonpos hle, max_eq_right hle]
    · rw [max_eq_left hge, ENNReal.ofReal_mul hge]
  have hsplit : ∀ (hu : AEStronglyMeasurable u μ), eModular μ p q a u =
      (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ p) ∂μ) +
        ∫⁻ x, ENNReal.ofReal (max (a x) 0 * ‖u x‖ ^ q) ∂μ := fun hu ↦ by
    rw [eModular_def, ← lintegral_add_left' ((hu.norm.aemeasurable.pow_const p).ennreal_ofReal)]
    exact lintegral_congr fun _ ↦ ENNReal.ofReal_add (by positivity) (by positivity)
  refine ⟨fun ⟨hu_m, hfin⟩ ↦ ?_, fun ⟨hu1, hu2⟩ ↦ ⟨hu1.aestronglyMeasurable, ?_⟩⟩
  · rw [hsplit hu_m, ENNReal.add_lt_top] at hfin
    refine ⟨memLp_iff.mpr ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 ENNReal.ofReal_ne_top
        hu_m).mpr (by simpa only [hp_eq] using hfin.1)), memLp_iff.mpr ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 ENNReal.ofReal_ne_top
      (hu_m.mono_ac (weightedMeasure_absolutelyContinuous μ a)), hq_eq]
    exact hfin.2
  · rw [hsplit hu1.aestronglyMeasurable, ENNReal.add_lt_top]
    exact ⟨by simpa only [hp_eq] using (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0
        ENNReal.ofReal_ne_top hu1.aestronglyMeasurable).mp hu1.eLpNorm_lt_top,
      by rw [← hq_eq]; exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0
        ENNReal.ofReal_ne_top hu2.aestronglyMeasurable).mp hu2.eLpNorm_lt_top⟩

/-- Under `IsDoublePhase μ p q a`, `eLuxemburgNorm` is finite iff `eModular` is finite. -/
theorem eLuxemburgNorm_lt_top_iff_eModular_lt_top {u : α → E} :
    eLuxemburgNorm μ p q a u < ⊤ ↔ eModular μ p q a u < ⊤ := by
  constructor
  · intro hlt
    rw [eLuxemburgNorm_def, iInf_lt_iff] at hlt; obtain ⟨lam, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt; obtain ⟨hlam, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt; obtain ⟨hmod, _⟩ := hlt
    have hlp : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
    rw [eModular_congr_norm_ae (u := u) (v := fun x ↦ (lam : ℝ) * ‖(lam : ℝ)⁻¹ * ‖u x‖‖)
      (.of_forall fun _ ↦ by
        dsimp only; rw [Real.norm_of_nonneg (mul_nonneg hlp.le (norm_nonneg _)),
          Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hlp.le) (norm_nonneg _)),
          ← mul_assoc, mul_inv_cancel₀ hlp.ne', one_mul])]
    exact (eModular_scale_le _ hlp.le).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hmod.trans_lt ENNReal.one_lt_top))
  · intro hfin
    set M : ℝ := max 1 (eModular μ p q a u).toReal
    have hMpos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
    let lam : ℝ≥0 := ⟨M, hMpos.le⟩
    have hinv0 : 0 ≤ (lam : ℝ)⁻¹ := inv_nonneg.mpr hMpos.le
    have hmax : max (((lam : ℝ)⁻¹) ^ p) (((lam : ℝ)⁻¹) ^ q) ≤ (lam : ℝ)⁻¹ :=
      max_le (Real.rpow_le_self_of_le_one hinv0 (inv_le_one_of_one_le₀ (le_max_left 1 _))
          h.one_lt_p.le)
        (Real.rpow_le_self_of_le_one hinv0 (inv_le_one_of_one_le₀ (le_max_left 1 _))
          h.one_lt_q.le)
    have hmod : eModular μ p q a (fun x ↦ (lam : ℝ)⁻¹ * ‖u x‖) ≤ 1 := by
      refine (eModular_scale_le u hinv0).trans
        ((mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hmax) zero_le).trans ?_)
      rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul hinv0]
      exact ENNReal.ofReal_le_one.mpr
        ((mul_le_mul_of_nonneg_left (le_max_right 1 _) hinv0).trans_eq (inv_mul_cancel₀ hMpos.ne'))
    exact (iInf_le_of_le lam (iInf_le_of_le (show (0 : ℝ≥0) < lam from hMpos)
      (iInf_le_of_le hmod le_rfl))).trans_lt ENNReal.coe_lt_top

/-- When `MemDoublePhaseLp μ p q a u`, `modular μ p q a u = (eModular μ p q a u).toReal`. -/
theorem modular_eq_toReal_eModular {u : α → E} (hu : MemDoublePhaseLp μ p q a u) :
    modular μ p q a u = (eModular μ p q a u).toReal := by
  have hae : (fun x ↦ ‖u x‖ ^ p + a x * ‖u x‖ ^ q) =ᵐ[μ]
      fun x ↦ ‖u x‖ ^ p + max (a x) 0 * ‖u x‖ ^ q :=
    h.weight_nonneg_ae.mono fun _ hx ↦ by dsimp only; rw [max_eq_left hx]
  have hnn : 0 ≤ᵐ[μ] fun x ↦ ‖u x‖ ^ p + max (a x) 0 * ‖u x‖ ^ q := .of_forall fun _ ↦ by positivity
  have hm : AEStronglyMeasurable (fun x ↦ ‖u x‖ ^ p + max (a x) 0 * ‖u x‖ ^ q) μ :=
    (hu.1.norm.aemeasurable.pow_const p).aestronglyMeasurable.add
      (((h.aemeasurable_weight.max aemeasurable_const).aestronglyMeasurable).mul
        (hu.1.norm.aemeasurable.pow_const q).aestronglyMeasurable)
  have hof : ENNReal.ofReal (∫ x, (‖u x‖ ^ p + max (a x) 0 * ‖u x‖ ^ q) ∂μ) = eModular μ p q a u :=
    ofReal_integral_eq_lintegral_ofReal ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr hu.2⟩ hnn
  rw [modular_def, integral_congr_ae hae, ← hof, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

private lemma eLuxemburgNorm_mono_ae {u : α → E} {v : α → F} (huv : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖v x‖) :
    eLuxemburgNorm μ p q a u ≤ eLuxemburgNorm μ p q a v := by
  refine le_iInf₂ fun lam hlam ↦ le_iInf fun hmod ↦ ?_
  have hc : 0 ≤ (lam : ℝ)⁻¹ := inv_nonneg.mpr lam.coe_nonneg
  refine iInf_le_of_le lam (iInf_le_of_le hlam (iInf_le_of_le
    ((lintegral_mono_ae (huv.mono fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)).trans hmod) le_rfl))
  have hle := mul_le_mul_of_nonneg_left hx hc
  rw [Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _)),
    Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _))]
  exact add_le_add (Real.rpow_le_rpow (by positivity) hle h.p_pos.le)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle h.q_pos.le)
      (le_max_right _ _))

theorem integrable_parts_of_mem {G : Type*} [NormedAddCommGroup G] {u : α → G}
    (hu : MemDoublePhaseLp μ p q a u) :
    Integrable (fun x ↦ ‖u x‖ ^ p) μ ∧ Integrable (fun x ↦ a x * ‖u x‖ ^ q) μ := by
  obtain ⟨hu1, hu2⟩ := memDoublePhaseLp_iff_memLp_and_weighted.mp hu
  have hq : Integrable (fun x ↦ ‖u x‖ ^ q) (μ.withDensity fun x ↦ ENNReal.ofReal (a x)) := by
    rw [← weightedMeasure_def]
    simpa only [ENNReal.toReal_ofReal h.q_pos.le] using
      hu2.integrable_norm_rpow (ENNReal.ofReal_pos.mpr h.q_pos).ne' ENNReal.ofReal_ne_top
  exact ⟨by simpa only [ENNReal.toReal_ofReal h.p_pos.le] using
      hu1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr h.p_pos).ne' ENNReal.ofReal_ne_top,
    ((integrable_withDensity_iff_integrable_smul₀' h.aemeasurable_weight.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hq).congr
      (h.weight_nonneg_ae.mono fun _ hx ↦ by dsimp [smul_eq_mul]; rw [ENNReal.toReal_ofReal hx])⟩

private lemma eModular_inv_mul_of_mem {G : Type*} [NormedAddCommGroup G] {u : α → G}
    (hu : MemDoublePhaseLp μ p q a u) {c : ℝ} (hc : 0 < c) :
    eModular μ p q a (fun x ↦ c⁻¹ * ‖u x‖) =
      ENNReal.ofReal ((∫ x, ‖u x‖ ^ p ∂μ) / c ^ p + (∫ x, a x * ‖u x‖ ^ q ∂μ) / c ^ q) ∧
    modular μ p q a (fun x ↦ c⁻¹ * ‖u x‖) =
      (∫ x, ‖u x‖ ^ p ∂μ) / c ^ p + (∫ x, a x * ‖u x‖ ^ q ∂μ) / c ^ q := by
  have hm : MemDoublePhaseLp μ p q a (fun x ↦ c⁻¹ * ‖u x‖) :=
    ⟨aestronglyMeasurable_const.mul hu.1.norm, (eModular_scale_le u (inv_nonneg.mpr hc.le)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)⟩
  have hmod : modular μ p q a (fun x ↦ c⁻¹ * ‖u x‖) =
      (∫ x, ‖u x‖ ^ p ∂μ) / c ^ p + (∫ x, a x * ‖u x‖ ^ q ∂μ) / c ^ q := by
    have heq : (fun x ↦ ‖c⁻¹ * ‖u x‖‖ ^ p + a x * ‖c⁻¹ * ‖u x‖‖ ^ q) =
        fun x ↦ (c ^ p)⁻¹ * ‖u x‖ ^ p + (c ^ q)⁻¹ * (a x * ‖u x‖ ^ q) := by
      ext x; rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _)),
        Real.mul_rpow (inv_nonneg.mpr hc.le) (norm_nonneg _),
        Real.mul_rpow (inv_nonneg.mpr hc.le) (norm_nonneg _),
        Real.inv_rpow hc.le, Real.inv_rpow hc.le]; ring
    rw [modular_def, heq, integral_add ((integrable_parts_of_mem hu).1.const_mul _)
      ((integrable_parts_of_mem hu).2.const_mul _), integral_const_mul, integral_const_mul,
      div_eq_inv_mul, div_eq_inv_mul]
  exact ⟨by rw [← hmod, modular_eq_toReal_eModular hm, ENNReal.ofReal_toReal hm.2.ne], hmod⟩

private lemma eLuxemburgNorm_le_coe_iff {G : Type*} [NormedAddCommGroup G] {u : α → G}
    (hu : MemDoublePhaseLp μ p q a u) {r : ℝ≥0} (hr : 0 < r) :
    eLuxemburgNorm μ p q a u ≤ r ↔ eModular μ p q a (fun x ↦ (r : ℝ)⁻¹ * ‖u x‖) ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun hmod ↦ iInf_le_of_le r (iInf_le_of_le hr (iInf_le_of_le hmod le_rfl))⟩
  have hrc : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  set A := ∫ x, ‖u x‖ ^ p ∂μ; set B := ∫ x, a x * ‖u x‖ ^ q ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ by positivity
  have hB : 0 ≤ B := integral_nonneg_of_ae (h.weight_nonneg_ae.mono fun _ hx ↦
    mul_nonneg hx (by positivity))
  rw [(eModular_inv_mul_of_mem hu hrc).1, ENNReal.ofReal_le_one]
  have hseq : ∀ n : ℕ, A / ((r : ℝ) + (n + 1 : ℝ)⁻¹) ^ p +
      B / ((r : ℝ) + (n + 1 : ℝ)⁻¹) ^ q ≤ 1 := fun n ↦ by
    set cn : ℝ := (r : ℝ) + (n + 1 : ℝ)⁻¹
    have hcn_pos : 0 < cn := add_pos hrc (inv_pos.mpr (Nat.cast_add_one_pos n))
    let rn : ℝ≥0 := ⟨cn, hcn_pos.le⟩
    have hlt : eLuxemburgNorm μ p q a u < (rn : ℝ≥0∞) := hle.trans_lt (ENNReal.coe_lt_coe.mpr
      (Subtype.mk_lt_mk.mpr (lt_add_of_pos_right (r : ℝ) (inv_pos.mpr (Nat.cast_add_one_pos n)))))
    rw [eLuxemburgNorm_def, iInf_lt_iff] at hlt; obtain ⟨lam, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt; obtain ⟨hlam, hlt⟩ := hlt
    rw [iInf_lt_iff] at hlt; obtain ⟨hmod, hlt⟩ := hlt
    have hlp : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
    have hle_c : (lam : ℝ) ≤ cn := Subtype.mk_le_mk.mp (ENNReal.coe_lt_coe.mp hlt).le
    rw [(eModular_inv_mul_of_mem hu hlp).1, ENNReal.ofReal_le_one] at hmod
    exact (add_le_add (div_le_div_of_nonneg_left hA (Real.rpow_pos_of_pos hlp p)
        (Real.rpow_le_rpow hlp.le hle_c h.p_pos.le))
      (div_le_div_of_nonneg_left hB (Real.rpow_pos_of_pos hlp q)
        (Real.rpow_le_rpow hlp.le hle_c h.q_pos.le))).trans hmod
  have hlim : Tendsto (fun n : ℕ ↦ (r : ℝ) + (n + 1 : ℝ)⁻¹) atTop (𝓝 (r : ℝ)) := by
    simpa [one_div] using
      (tendsto_const_nhds (x := (r : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hcont : ContinuousAt (fun t : ℝ ↦ A / t ^ p + B / t ^ q) (r : ℝ) :=
    (continuousAt_const.div (Real.continuousAt_rpow_const _ p (.inl hrc.ne'))
      (Real.rpow_pos_of_pos hrc p).ne').add
      (continuousAt_const.div (Real.continuousAt_rpow_const _ q (.inl hrc.ne'))
        (Real.rpow_pos_of_pos hrc q).ne')
  exact le_of_tendsto (hcont.tendsto.comp hlim) (.of_forall hseq)

private lemma eLuxemburgNorm_eq_zero_iff_ae_zero {G : Type*} [NormedAddCommGroup G]
    {u : α → G} (hu : MemDoublePhaseLp μ p q a u) :
    eLuxemburgNorm μ p q a u = 0 ↔ u =ᵐ[μ] 0 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ by
    rw [eLuxemburgNorm_congr_ae hae, eLuxemburgNorm_zero μ h.p_pos h.q_pos a]⟩
  have hA0 : ∫ x, ‖u x‖ ^ p ∂μ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (integral_nonneg fun _ ↦ by positivity)
    rw [zero_add]; have hr_pos : 0 < ε ^ (1 / p) := Real.rpow_pos_of_pos hε _
    let r : ℝ≥0 := ⟨ε ^ (1 / p), hr_pos.le⟩
    have hmod := (eLuxemburgNorm_le_coe_iff hu (show 0 < r from hr_pos)).mp (by simp [h0])
    change eModular μ p q a (fun x ↦ (ε ^ (1 / p))⁻¹ * ‖u x‖) ≤ 1 at hmod
    rw [(eModular_inv_mul_of_mem hu hr_pos).1, ENNReal.ofReal_le_one] at hmod
    have hB : 0 ≤ (∫ x, a x * ‖u x‖ ^ q ∂μ) / (ε ^ (1 / p)) ^ q :=
      div_nonneg (integral_nonneg_of_ae (h.weight_nonneg_ae.mono fun _ hx ↦
        mul_nonneg hx (by positivity))) (by positivity)
    rw [← Real.rpow_mul hε.le, one_div_mul_cancel h.p_pos.ne', Real.rpow_one] at hmod
    exact (div_le_one hε).mp (by linarith)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
    (integrable_parts_of_mem hu).1).mp hA0
  exact hae.mono fun _ hx ↦ by
    dsimp only [Pi.zero_apply] at hx ⊢
    by_contra hne; exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) p).ne' hx

private lemma memDoublePhaseLp_add {u v : α → E} (hu : MemDoublePhaseLp μ p q a u)
    (hv : MemDoublePhaseLp μ p q a v) : MemDoublePhaseLp μ p q a (u + v) := by
  obtain ⟨u1, u2⟩ := memDoublePhaseLp_iff_memLp_and_weighted.mp hu
  obtain ⟨v1, v2⟩ := memDoublePhaseLp_iff_memLp_and_weighted.mp hv
  exact memDoublePhaseLp_iff_memLp_and_weighted.mpr ⟨u1.add v1, u2.add v2⟩

private lemma eLuxemburgNorm_add_le {G : Type*} [NormedAddCommGroup G]
    {u v : α → G} (hu : MemDoublePhaseLp μ p q a u) (hv : MemDoublePhaseLp μ p q a v) :
    eLuxemburgNorm μ p q a (u + v) ≤ eLuxemburgNorm μ p q a u + eLuxemburgNorm μ p q a v := by
  have huv := memDoublePhaseLp_add hu hv
  let r₁ : ℝ≥0 := (eLuxemburgNorm μ p q a u).toNNReal
  let r₂ : ℝ≥0 := (eLuxemburgNorm μ p q a v).toNNReal
  have hr₁_eq : (r₁ : ℝ≥0∞) = eLuxemburgNorm μ p q a u :=
    ENNReal.coe_toNNReal (eLuxemburgNorm_lt_top_iff_eModular_lt_top.mpr hu.2).ne
  have hr₂_eq : (r₂ : ℝ≥0∞) = eLuxemburgNorm μ p q a v :=
    ENNReal.coe_toNNReal (eLuxemburgNorm_lt_top_iff_eModular_lt_top.mpr hv.2).ne
  rcases eq_or_lt_of_le (zero_le (a := r₁)) with hr₁0 | hr₁_pos
  · have hu0 := (eLuxemburgNorm_eq_zero_iff_ae_zero hu).mp (by rw [← hr₁_eq, hr₁0.symm]; rfl)
    rw [eLuxemburgNorm_congr_ae (hu0.add .rfl), zero_add]; exact le_add_self
  rcases eq_or_lt_of_le (zero_le (a := r₂)) with hr₂0 | hr₂_pos
  · have hv0 := (eLuxemburgNorm_eq_zero_iff_ae_zero hv).mp (by rw [← hr₂_eq, hr₂0.symm]; rfl)
    rw [eLuxemburgNorm_congr_ae (EventuallyEq.rfl.add hv0), add_zero]; exact le_self_add
  have hmod₁ := (eLuxemburgNorm_le_coe_iff hu hr₁_pos).mp hr₁_eq.ge
  have hmod₂ := (eLuxemburgNorm_le_coe_iff hv hr₂_pos).mp hr₂_eq.ge
  let r : ℝ≥0 := r₁ + r₂; have hr_pos : 0 < r := add_pos hr₁_pos hr₂_pos
  have hr_real : (0 : ℝ) < r := NNReal.coe_pos.mpr hr_pos
  set θ₁ : ℝ := (r₁ : ℝ) / r; set θ₂ : ℝ := (r₂ : ℝ) / r
  have hθ₁ : 0 ≤ θ₁ := div_nonneg r₁.coe_nonneg r.coe_nonneg
  have hθ₂ : 0 ≤ θ₂ := div_nonneg r₂.coe_nonneg r.coe_nonneg
  have hθ_sum : θ₁ + θ₂ = 1 := by
    dsimp only [θ₁, θ₂]; rw [← add_div, ← NNReal.coe_add, div_self hr_real.ne']
  rw [← hr₁_eq, ← hr₂_eq, ← ENNReal.coe_add, eLuxemburgNorm_le_coe_iff huv hr_pos]
  have hm1 : AEMeasurable
      (fun x ↦ ENNReal.ofReal (θ₁ * doublePhaseDensity p q a x ((r₁ : ℝ)⁻¹ * ‖u x‖))) μ :=
    (aemeasurable_const.mul ((((aemeasurable_const.mul hu.1.norm.aemeasurable).norm.pow_const p).add
      ((h.aemeasurable_weight.max aemeasurable_const).mul
        ((aemeasurable_const.mul hu.1.norm.aemeasurable).norm.pow_const q))))).ennreal_ofReal
  have hI : ∀ {θ : ℝ} (hθ : 0 ≤ θ) {s : ℝ≥0} {w : α → G},
      eModular μ p q a (fun x ↦ (s : ℝ)⁻¹ * ‖w x‖) ≤ 1 →
      ∫⁻ x, ENNReal.ofReal (θ * doublePhaseDensity p q a x ((s : ℝ)⁻¹ * ‖w x‖)) ∂μ ≤
        ENNReal.ofReal θ := fun {θ} hθ {s} {w} hmw ↦ by
    have heq : (fun x ↦ ENNReal.ofReal (θ * doublePhaseDensity p q a x ((s : ℝ)⁻¹ * ‖w x‖))) =
        fun x ↦ ENNReal.ofReal θ *
          ENNReal.ofReal (‖(s : ℝ)⁻¹ * ‖w x‖‖ ^ p + max (a x) 0 * ‖(s : ℝ)⁻¹ * ‖w x‖‖ ^ q) := by
      ext x; rw [ENNReal.ofReal_mul hθ, doublePhaseDensity_apply, Real.norm_eq_abs]
    rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_of_nonneg_left hmw zero_le).trans_eq (mul_one _)
  rw [← ENNReal.ofReal_one, ← hθ_sum, ENNReal.ofReal_add hθ₁ hθ₂]
  refine (lintegral_mono fun x ↦ ?_).trans ((lintegral_add_left' hm1 _).trans_le
    (add_le_add (hI hθ₁ hmod₁) (hI hθ₂ hmod₂)))
  rw [← ENNReal.ofReal_add (mul_nonneg hθ₁ (doublePhaseDensity_nonneg _ _ _ _ _))
    (mul_nonneg hθ₂ (doublePhaseDensity_nonneg _ _ _ _ _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have htri : (r : ℝ)⁻¹ * ‖(u + v) x‖ ≤ θ₁ * ((r₁ : ℝ)⁻¹ * ‖u x‖) + θ₂ * ((r₂ : ℝ)⁻¹ * ‖v x‖) := by
    rw [show θ₁ * ((r₁ : ℝ)⁻¹ * ‖u x‖) + θ₂ * ((r₂ : ℝ)⁻¹ * ‖v x‖) =
      (r : ℝ)⁻¹ * (‖u x‖ + ‖v x‖) by
        dsimp only [θ₁, θ₂]
        field_simp [hr_real.ne', (NNReal.coe_pos.mpr hr₁_pos).ne',
          (NNReal.coe_pos.mpr hr₂_pos).ne']]
    exact mul_le_mul_of_nonneg_left (norm_add_le (u x) (v x)) (inv_nonneg.mpr hr_real.le)
  have hmono := monotoneOn_doublePhaseDensity h.p_pos.le h.q_pos.le a x
    (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) htri
  have hconv := @(convexOn_doublePhaseDensity h.one_lt_p.le h.one_lt_q.le a x).2
    ((r₁ : ℝ)⁻¹ * ‖u x‖) trivial ((r₂ : ℝ)⁻¹ * ‖v x‖) trivial θ₁ θ₂ hθ₁ hθ₂ hθ_sum
  simp only [smul_eq_mul] at hconv
  exact (show ‖(r : ℝ)⁻¹ * ‖(u + v) x‖‖ ^ p + max (a x) 0 * ‖(r : ℝ)⁻¹ * ‖(u + v) x‖‖ ^ q =
    doublePhaseDensity p q a x ((r : ℝ)⁻¹ * ‖(u + v) x‖) by
      simp [doublePhaseDensity_apply, Real.norm_eq_abs]).trans_le (hmono.trans hconv)

private lemma eLuxemburgNorm_const_smul_le {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (k : 𝕜) (u : α → E) : eLuxemburgNorm μ p q a (k • u) ≤ ‖k‖ₑ * eLuxemburgNorm μ p q a u := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [zero_smul, eNorm_zero, zero_mul, eLuxemburgNorm_zero μ h.p_pos h.q_pos a]
  by_cases htop : eLuxemburgNorm μ p q a u = ⊤
  · rw [htop, ENNReal.mul_top (eNorm_ne_zero.mpr hk)]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set c : ℝ≥0 := ‖k‖₊; have hc : 0 < c := nnNorm_pos.mpr hk
  have hlt := ENNReal.lt_add_right htop (ENNReal.coe_pos.mpr (mul_pos (inv_pos.mpr hc) hε)).ne'
  conv_lhs at hlt => rw [eLuxemburgNorm_def]
  rw [iInf_lt_iff] at hlt; obtain ⟨lam, hlt⟩ := hlt
  rw [iInf_lt_iff] at hlt; obtain ⟨hlam, hlt⟩ := hlt
  rw [iInf_lt_iff] at hlt; obtain ⟨hmod, hlt⟩ := hlt
  have hmod' : eModular μ p q a (fun x ↦ ((c * lam : ℝ≥0) : ℝ)⁻¹ * ‖(k • u) x‖) ≤ 1 := by
    have heq : (fun x ↦ ‖((c * lam : ℝ≥0) : ℝ)⁻¹ * ‖(k • u) x‖‖) =
        fun x ↦ ‖(lam : ℝ)⁻¹ * ‖u x‖‖ := by
      ext x; dsimp only [Pi.smul_apply]; rw [norm_smul, show ‖k‖ = (c : ℝ) from rfl, NNReal.coe_mul]
      congr 1; field_simp [(NNReal.coe_pos.mpr hc).ne']
    rwa [eModular_congr_norm_ae (.of_forall (congrFun heq))]
  refine (iInf_le_of_le (c * lam) (iInf_le_of_le (mul_pos hc hlam)
    (iInf_le_of_le hmod' le_rfl))).trans ?_
  have hmul := mul_le_mul_of_nonneg_left hlt.le (zero_le (a := (c : ℝ≥0∞)))
  rwa [mul_add, ← ENNReal.coe_mul, ← ENNReal.coe_mul, mul_inv_cancel_left₀ hc.ne'] at hmul

private lemma eLuxemburgNorm_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (k : 𝕜) (u : α → E) : eLuxemburgNorm μ p q a (k • u) = ‖k‖ₑ * eLuxemburgNorm μ p q a u := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [zero_smul, eNorm_zero, zero_mul, eLuxemburgNorm_zero μ h.p_pos h.q_pos a]
  refine le_antisymm (eLuxemburgNorm_const_smul_le k u) ?_
  have hinv := eLuxemburgNorm_const_smul_le (μ := μ) (p := p) (q := q) (a := a) k⁻¹ (k • u)
  rw [inv_smul_smul₀ hk, eNorm_inv hk] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv (zero_le (a := ‖k‖ₑ))
  rwa [← mul_assoc, ENNReal.mul_inv_cancel (eNorm_ne_zero.mpr hk) eNorm_ne_top, one_mul] at hmul

end WithDoublePhase
end ModularAndLuxemburg

/-! ### 3. Quotient Banach space `DoublePhaseLp` -/

/-- The Musielak–Orlicz double-phase Lebesgue space `DoublePhaseLp E μ p q a` of `μ`-a.e.
equivalence classes in `α →ₘ[μ] E` having finite modular `eModular μ p q a f < ⊤`. -/
def DoublePhaseLp (E : Type*) [NormedAddCommGroup E] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p q : ℝ) (a : α → ℝ) [h : IsDoublePhase μ p q a] :
    AddSubgroup (α →ₘ[μ] E) where
  carrier := {f | eModular μ p q a f < ⊤}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, eModular_congr_ae AEEqFun.coeFn_zero, eModular_zero μ h.p_pos h.q_pos a]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, eModular_congr_ae (AEEqFun.coeFn_add f g)]
    exact (memDoublePhaseLp_add ⟨f.aestronglyMeasurable, hf⟩ ⟨g.aestronglyMeasurable, hg⟩).2
  neg_mem' {f} hf := by
    rwa [Set.mem_ofPred_eq, eModular_congr_ae (AEEqFun.coeFn_neg f), eModular_neg]

section QuotientSpace
variable {α 𝕜 E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {μ : Measure α} {p q : ℝ} {a : α → ℝ} [h : IsDoublePhase μ p q a]

/-- Construct an element of `DoublePhaseLp E μ p q a` from a raw function in `MemDoublePhaseLp`. -/
def MemDoublePhaseLp.toDoublePhaseLp (u : α → E) (hu : MemDoublePhaseLp μ p q a u) :
    DoublePhaseLp E μ p q a :=
  ⟨AEEqFun.mk u hu.1, by
    change eModular μ p q a (AEEqFun.mk u hu.1) < ⊤
    rw [eModular_congr_ae (AEEqFun.coeFn_mk u hu.1)]; exact hu.2⟩

namespace DoublePhaseLp

/-- Coercion of `DoublePhaseLp E μ p q a` to its canonical `AEEqFun` representative `α → E`. -/
instance instCoeFun : CoeFun (DoublePhaseLp E μ p q a) (fun _ ↦ α → E) :=
  ⟨fun u ↦ ((u : α →ₘ[μ] E) : α → E)⟩

@[ext high] theorem ext {u v : DoublePhaseLp E μ p q a} (huv : (u : α → E) =ᵐ[μ] v) : u = v := by
  ext; exact huv

@[simp, grind =] theorem mem_iff {f : α →ₘ[μ] E} :
    f ∈ DoublePhaseLp E μ p q a ↔ eModular μ p q a f < ⊤ := Iff.rfl

theorem eModular_lt_top (u : DoublePhaseLp E μ p q a) : eModular μ p q a u < ⊤ := u.prop

theorem eLuxemburgNorm_lt_top (u : DoublePhaseLp E μ p q a) : eLuxemburgNorm μ p q a u < ⊤ :=
  eLuxemburgNorm_lt_top_iff_eModular_lt_top.mpr u.prop

theorem eLuxemburgNorm_ne_top (u : DoublePhaseLp E μ p q a) : eLuxemburgNorm μ p q a u ≠ ⊤ :=
  (eLuxemburgNorm_lt_top u).ne

@[fun_prop] protected theorem stronglyMeasurable (u : DoublePhaseLp E μ p q a) :
    StronglyMeasurable u := u.val.stronglyMeasurable

@[fun_prop] protected theorem aestronglyMeasurable (u : DoublePhaseLp E μ p q a) :
    AEStronglyMeasurable u μ := u.val.aestronglyMeasurable

protected theorem memDoublePhaseLp (u : DoublePhaseLp E μ p q a) :
    MemDoublePhaseLp μ p q a u := ⟨DoublePhaseLp.aestronglyMeasurable u, eModular_lt_top u⟩

theorem coeFn_zero : ⇑(0 : DoublePhaseLp E μ p q a) =ᵐ[μ] 0 := AEEqFun.coeFn_zero

theorem coeFn_neg (u : DoublePhaseLp E μ p q a) : ⇑(-u) =ᵐ[μ] -u := AEEqFun.coeFn_neg _

theorem coeFn_add (u v : DoublePhaseLp E μ p q a) : ⇑(u + v) =ᵐ[μ] u + v := AEEqFun.coeFn_add _ _

theorem coeFn_sub (u v : DoublePhaseLp E μ p q a) : ⇑(u - v) =ᵐ[μ] u - v := AEEqFun.coeFn_sub _ _

theorem coeFn_toDoublePhaseLp {u : α → E} (hu : MemDoublePhaseLp μ p q a u) :
    ⇑(hu.toDoublePhaseLp u) =ᵐ[μ] u := AEEqFun.coeFn_mk u hu.1

@[simp] theorem toDoublePhaseLp_eq_iff {u v : α → E} (hu : MemDoublePhaseLp μ p q a u)
    (hv : MemDoublePhaseLp μ p q a v) : hu.toDoublePhaseLp u = hv.toDoublePhaseLp v ↔ u =ᵐ[μ] v :=
  ⟨fun heq ↦ (coeFn_toDoublePhaseLp hu).symm.trans
    ((DoublePhaseLp.ext_iff.mp heq).trans (coeFn_toDoublePhaseLp hv)),
   fun huv ↦ ext <| (coeFn_toDoublePhaseLp hu).trans (huv.trans (coeFn_toDoublePhaseLp hv).symm)⟩

@[simp] theorem toDoublePhaseLp_coeFn (u : DoublePhaseLp E μ p q a) :
    (DoublePhaseLp.memDoublePhaseLp u).toDoublePhaseLp u = u := ext (coeFn_toDoublePhaseLp _)

/-- Luxemburg norm on `DoublePhaseLp E μ p q a`. -/
instance instNorm : Norm (DoublePhaseLp E μ p q a) where norm u := luxemburgNorm μ p q a u

/-- Nonnegative Luxemburg norm on `DoublePhaseLp E μ p q a`. -/
instance instNNNorm : NNNorm (DoublePhaseLp E μ p q a) where
  nnNorm u := ⟨‖u‖, luxemburgNorm_nonneg μ p q a u⟩

/-- Metric distance induced by the Luxemburg norm on `DoublePhaseLp E μ p q a`. -/
instance instDist : Dist (DoublePhaseLp E μ p q a) where dist u v := ‖-u + v‖

/-- Extended metric distance induced by `eLuxemburgNorm` on `DoublePhaseLp E μ p q a`. -/
instance instEDist : EDist (DoublePhaseLp E μ p q a) where
  edist u v := eLuxemburgNorm μ p q a (-⇑u + ⇑v)

theorem norm_def (u : DoublePhaseLp E μ p q a) : ‖u‖ = luxemburgNorm μ p q a u := rfl

@[simp] theorem norm_toDoublePhaseLp {u : α → E} (hu : MemDoublePhaseLp μ p q a u) :
    ‖hu.toDoublePhaseLp u‖ = luxemburgNorm μ p q a u := by
  rw [norm_def, luxemburgNorm_congr_ae (coeFn_toDoublePhaseLp hu)]

theorem eq_zero_iff_ae_eq_zero {u : DoublePhaseLp E μ p q a} : u = 0 ↔ (u : α → E) =ᵐ[μ] 0 := by
  rw [DoublePhaseLp.ext_iff]; exact EventuallyEq.congr_right coeFn_zero

protected theorem edist_dist (u v : DoublePhaseLp E μ p q a) : edist u v = .ofReal (dist u v) := by
  change eLuxemburgNorm μ p q a (-⇑u + ⇑v) = .ofReal (luxemburgNorm μ p q a ⇑(-u + v))
  rw [luxemburgNorm_def, ENNReal.ofReal_toReal (eLuxemburgNorm_ne_top (-u + v))]
  exact eLuxemburgNorm_congr_ae ((coeFn_add (-u) v).trans ((coeFn_neg u).add .rfl)).symm

/-- `DoublePhaseLp E μ p q a` is a normed abelian group under the Luxemburg norm. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DoublePhaseLp E μ p q a) :=
  fast_instance%
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := (norm : DoublePhaseLp E μ p q a → ℝ)
        map_zero' := by
          rw [norm_def, luxemburgNorm_def, eLuxemburgNorm_congr_ae coeFn_zero,
            eLuxemburgNorm_zero μ h.p_pos h.q_pos a, ENNReal.toReal_zero]
        neg' := fun u ↦ by
          rw [norm_def, norm_def, luxemburgNorm_def, luxemburgNorm_def,
            eLuxemburgNorm_congr_ae (coeFn_neg u), eLuxemburgNorm_neg]
        add_le' := fun u v ↦ by
          rw [norm_def, norm_def, norm_def, luxemburgNorm_def, luxemburgNorm_def, luxemburgNorm_def,
            eLuxemburgNorm_congr_ae (coeFn_add u v), ← ENNReal.toReal_add
              (eLuxemburgNorm_ne_top u) (eLuxemburgNorm_ne_top v)]
          exact ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨eLuxemburgNorm_ne_top u, eLuxemburgNorm_ne_top v⟩)
            (eLuxemburgNorm_add_le (DoublePhaseLp.memDoublePhaseLp u)
              (DoublePhaseLp.memDoublePhaseLp v))
        eq_zero_of_map_eq_zero' := fun u hu ↦ by
          rw [norm_def, luxemburgNorm_def, ENNReal.toReal_eq_zero_iff] at hu
          exact hu.elim (fun h0 ↦ eq_zero_iff_ae_eq_zero.mpr
            ((eLuxemburgNorm_eq_zero_iff_ae_zero (DoublePhaseLp.memDoublePhaseLp u)).mp h0))
            (fun htop ↦ absurd htop (eLuxemburgNorm_ne_top u)) } with
    edist := edist, edist_dist := DoublePhaseLp.edist_dist }

theorem enorm_def (u : DoublePhaseLp E μ p q a) : ‖u‖ₑ = eLuxemburgNorm μ p q a u := by
  rw [← ofReal_norm, norm_def, luxemburgNorm_def, ENNReal.ofReal_toReal (eLuxemburgNorm_ne_top u)]

theorem norm_le_norm_of_ae_le {u : DoublePhaseLp E μ p q a} {v : DoublePhaseLp F μ p q a}
    (huv : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖v x‖) : ‖u‖ ≤ ‖v‖ := by
  rw [norm_def, norm_def, luxemburgNorm_def, luxemburgNorm_def]
  exact ENNReal.toReal_mono (eLuxemburgNorm_ne_top v) (eLuxemburgNorm_mono_ae huv)

theorem norm_eq_norm_of_ae_norm_eq {u : DoublePhaseLp E μ p q a} {v : DoublePhaseLp F μ p q a}
    (huv : ∀ᵐ x ∂μ, ‖u x‖ = ‖v x‖) : ‖u‖ = ‖v‖ :=
  le_antisymm (norm_le_norm_of_ae_le (huv.mono fun _ hx ↦ hx.le))
    (norm_le_norm_of_ae_le (huv.mono fun _ hx ↦ hx.ge))

private lemma smul_mem_doublePhaseLp [NormedField 𝕜] [NormedSpace 𝕜 E] (k : 𝕜)
    {f : α →ₘ[μ] E} (hf : f ∈ DoublePhaseLp E μ p q a) : k • f ∈ DoublePhaseLp E μ p q a := by
  change eModular μ p q a ⇑(k • f) < ⊤
  rw [← eLuxemburgNorm_lt_top_iff_eModular_lt_top,
    eLuxemburgNorm_congr_ae (AEEqFun.coeFn_smul k f), eLuxemburgNorm_const_smul]
  exact ENNReal.mul_lt_top eNorm_lt_top (eLuxemburgNorm_lt_top_iff_eModular_lt_top.mpr hf)

/-- `DoublePhaseLp E μ p q a` as a `𝕜`-submodule of `α →ₘ[μ] E`. -/
def submoduleAEEqFun (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E] : Submodule 𝕜 (α →ₘ[μ] E) :=
  { DoublePhaseLp E μ p q a with smul_mem' := fun k _ hf ↦ smul_mem_doublePhaseLp k hf }

/-- `𝕜`-module structure on `DoublePhaseLp E μ p q a` inherited from `α →ₘ[μ] E`. -/
instance instModule [NormedField 𝕜] [NormedSpace 𝕜 E] : Module 𝕜 (DoublePhaseLp E μ p q a) where
  smul k u := ⟨k • u.1, by exact smul_mem_doublePhaseLp k u.2⟩
  one_smul u := Subtype.ext (one_smul 𝕜 u.1)
  mul_smul c d u := Subtype.ext (mul_smul c d u.1)
  smul_zero c := Subtype.ext (smul_zero c)
  smul_add c u v := Subtype.ext (smul_add c u.1 v.1)
  add_smul c d u := Subtype.ext (add_smul c d u.1)
  zero_smul u := Subtype.ext (zero_smul 𝕜 u.1)

theorem coeFn_smul [NormedField 𝕜] [NormedSpace 𝕜 E] (k : 𝕜) (u : DoublePhaseLp E μ p q a) :
    ⇑(k • u) =ᵐ[μ] k • ⇑u := by
  change ⇑(k • u.1) =ᵐ[μ] k • ⇑u; exact AEEqFun.coeFn_smul k u.1

/-- `DoublePhaseLp E μ p q a` is a normed `𝕜`-vector space for any normed field `𝕜`. -/
instance instNormedSpace [NormedField 𝕜] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (DoublePhaseLp E μ p q a) where
  norm_smul_le k u := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg k) (norm_nonneg u)),
      ENNReal.ofReal_mul (norm_nonneg k), ofReal_norm, ofReal_norm, ofReal_norm,
      enorm_def, enorm_def, eLuxemburgNorm_congr_ae (coeFn_smul k u), eLuxemburgNorm_const_smul]

/-! ### 4. Exact modular–norm relations -/

/-- The real double-phase modular `∫ x, (‖u x‖ ^ p + a x * ‖u x‖ ^ q) ∂μ` on `DoublePhaseLp`. -/
def lpModular (u : DoublePhaseLp E μ p q a) : ℝ := modular μ p q a u

theorem lpModular_def (u : DoublePhaseLp E μ p q a) : lpModular u = modular μ p q a u := by rfl

theorem lpModular_eq_toReal_eModular (u : DoublePhaseLp E μ p q a) :
    lpModular u = (eModular μ p q a u).toReal :=
  modular_eq_toReal_eModular (DoublePhaseLp.memDoublePhaseLp u)

theorem lpModular_nonneg (u : DoublePhaseLp E μ p q a) : 0 ≤ lpModular u := by
  rw [lpModular_eq_toReal_eModular]; exact ENNReal.toReal_nonneg

@[simp] theorem lpModular_zero : lpModular (0 : DoublePhaseLp E μ p q a) = 0 := by
  rw [lpModular_def, modular_congr_ae coeFn_zero, modular_zero μ h.p_pos h.q_pos a]

@[simp] theorem lpModular_neg (u : DoublePhaseLp E μ p q a) : lpModular (-u) = lpModular u := by
  rw [lpModular_def, lpModular_def, modular_congr_ae (coeFn_neg u)]; simp [modular_def]

theorem lpModular_eq_add_parts (u : DoublePhaseLp E μ p q a) :
    lpModular u = (∫ x, ‖u x‖ ^ p ∂μ) + ∫ x, a x * ‖u x‖ ^ q ∂μ :=
  integral_add (integrable_parts_of_mem (DoublePhaseLp.memDoublePhaseLp u)).1
    (integrable_parts_of_mem (DoublePhaseLp.memDoublePhaseLp u)).2

@[simp] theorem lpModular_eq_zero_iff {u : DoublePhaseLp E μ p q a} : lpModular u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ by rw [hu, lpModular_zero]⟩
  have hp0 : ∫ x, ‖u x‖ ^ p ∂μ = 0 := by
    linarith [lpModular_eq_add_parts u,
      (integral_nonneg fun _ ↦ by positivity : 0 ≤ ∫ x, ‖u x‖ ^ p ∂μ),
      (integral_nonneg_of_ae (h.weight_nonneg_ae.mono fun _ hx ↦ mul_nonneg hx (by positivity)) :
        0 ≤ ∫ x, a x * ‖u x‖ ^ q ∂μ)]
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
    (integrable_parts_of_mem (DoublePhaseLp.memDoublePhaseLp u)).1).mp hp0
  exact eq_zero_iff_ae_eq_zero.mpr (hae.mono fun _ hx ↦ by
    dsimp only [Pi.zero_apply] at hx ⊢
    by_contra hne; exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) p).ne' hx)

theorem norm_le_iff_parts_le_one (u : DoublePhaseLp E μ p q a) {c : ℝ} (hc : 0 < c) :
    ‖u‖ ≤ c ↔ (∫ x, ‖u x‖ ^ p ∂μ) / c ^ p + (∫ x, a x * ‖u x‖ ^ q ∂μ) / c ^ q ≤ 1 := by
  let r : ℝ≥0 := ⟨c, hc.le⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hc.le, ofReal_norm, enorm_def,
    show ENNReal.ofReal c = (r : ℝ≥0∞) from ENNReal.ofReal_eq_coe_nnreal hc.le,
    eLuxemburgNorm_le_coe_iff (DoublePhaseLp.memDoublePhaseLp u) (show 0 < r from hc)]
  change eModular μ p q a (fun x ↦ c⁻¹ * ‖u x‖) ≤ 1 ↔ _
  rw [(eModular_inv_mul_of_mem (DoublePhaseLp.memDoublePhaseLp u) hc).1, ENNReal.ofReal_le_one]

theorem parts_div_norm_eq_one {u : DoublePhaseLp E μ p q a} (hu : u ≠ 0) :
    (∫ x, ‖u x‖ ^ p ∂μ) / ‖u‖ ^ p + (∫ x, a x * ‖u x‖ ^ q ∂μ) / ‖u‖ ^ q = 1 := by
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine le_antisymm ((norm_le_iff_parts_le_one u hpos).mp le_rfl) ?_
  set A := ∫ x, ‖u x‖ ^ p ∂μ; set B := ∫ x, a x * ‖u x‖ ^ q ∂μ
  have hseq : ∀ n : ℕ, 1 ≤ A / (‖u‖ * (1 - (n + 2 : ℝ)⁻¹)) ^ p +
      B / (‖u‖ * (1 - (n + 2 : ℝ)⁻¹)) ^ q := fun n ↦ by
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    set cn : ℝ := ‖u‖ * (1 - (n + 2 : ℝ)⁻¹)
    have hcn_pos : 0 < cn := mul_pos hpos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))
    have hcn_lt : cn < ‖u‖ := mul_lt_of_lt_one_right hpos (sub_lt_self 1 (inv_pos.mpr hn2))
    by_contra hlt; push Not at hlt
    exact not_le_of_gt hcn_lt ((norm_le_iff_parts_le_one u hcn_pos).mpr hlt.le)
  have h0 : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp only [Function.comp_def]; push_cast; ring
  have hlim := (tendsto_const_nhds (x := ‖u‖)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
  rw [sub_zero, mul_one] at hlim
  have hcont : ContinuousAt (fun t : ℝ ↦ A / t ^ p + B / t ^ q) ‖u‖ :=
    (continuousAt_const.div (Real.continuousAt_rpow_const ‖u‖ p (.inl hpos.ne'))
      (Real.rpow_pos_of_pos hpos p).ne').add
      (continuousAt_const.div (Real.continuousAt_rpow_const ‖u‖ q (.inl hpos.ne'))
        (Real.rpow_pos_of_pos hpos q).ne')
  exact ge_of_tendsto' (hcont.tendsto.comp hlim) hseq

private lemma parts_strict_anti {u : DoublePhaseLp E μ p q a} (hu : u ≠ 0) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) :
    (∫ x, ‖u x‖ ^ p ∂μ) / t ^ p + (∫ x, a x * ‖u x‖ ^ q ∂μ) / t ^ q <
      (∫ x, ‖u x‖ ^ p ∂μ) / s ^ p + (∫ x, a x * ‖u x‖ ^ q ∂μ) / s ^ q := by
  set A := ∫ x, ‖u x‖ ^ p ∂μ; set B := ∫ x, a x * ‖u x‖ ^ q ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ by positivity
  have hB : 0 ≤ B := integral_nonneg_of_ae (h.weight_nonneg_ae.mono fun _ hx ↦
    mul_nonneg hx (by positivity))
  have hAB : 0 < A + B := lt_of_le_of_ne (add_nonneg hA hB) (by
    rw [← lpModular_eq_add_parts]; exact Ne.symm (lpModular_eq_zero_iff.not.mpr hu))
  have hp_lt := Real.rpow_lt_rpow hs.le hst h.p_pos
  have hq_lt := Real.rpow_lt_rpow hs.le hst h.q_pos
  rcases lt_or_eq_of_le hA with hAp | hA0
  · exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_left hAp (Real.rpow_pos_of_pos hs p) hp_lt)
      (div_le_div_of_nonneg_left hB (Real.rpow_pos_of_pos hs q) hq_lt.le)
  · exact add_lt_add_of_le_of_lt (div_le_div_of_nonneg_left hA (Real.rpow_pos_of_pos hs p) hp_lt.le)
      (div_lt_div_of_pos_left (by linarith) (Real.rpow_pos_of_pos hs q) hq_lt)

/-- Unit-ball characterization `‖u‖ ≤ c ↔ modular μ p q a (fun x ↦ c⁻¹ • u x) ≤ 1` (`0 < c`). -/
theorem norm_le_iff_modular_smul_le_one [NormedSpace ℝ E] (u : DoublePhaseLp E μ p q a)
    {c : ℝ} (hc : 0 < c) : ‖u‖ ≤ c ↔ modular μ p q a (fun x ↦ c⁻¹ • u x) ≤ 1 := by
  have heq : modular μ p q a (fun x ↦ c⁻¹ • u x) = modular μ p q a (fun x ↦ c⁻¹ * ‖u x‖) :=
    integral_congr_ae (.of_forall fun _ ↦ by
      dsimp only; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _))])
  rw [heq, (eModular_inv_mul_of_mem (DoublePhaseLp.memDoublePhaseLp u) hc).2]
  exact norm_le_iff_parts_le_one u hc

/-- Unit-sphere identity: for `u ≠ 0` and `0 < c`, `‖u‖ = c ↔ modular ... (c⁻¹ • u) = 1`. -/
theorem norm_eq_iff_modular_smul_eq_one [NormedSpace ℝ E] {u : DoublePhaseLp E μ p q a}
    (hu : u ≠ 0) {c : ℝ} (hc : 0 < c) :
    ‖u‖ = c ↔ modular μ p q a (fun x ↦ c⁻¹ • u x) = 1 := by
  have heq : modular μ p q a (fun x ↦ c⁻¹ • u x) =
      (∫ x, ‖u x‖ ^ p ∂μ) / c ^ p + (∫ x, a x * ‖u x‖ ^ q ∂μ) / c ^ q := by
    rw [← (eModular_inv_mul_of_mem (DoublePhaseLp.memDoublePhaseLp u) hc).2]
    exact integral_congr_ae (.of_forall fun _ ↦ by
      dsimp only; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _))])
  rw [heq]; refine ⟨fun h ↦ h ▸ parts_div_norm_eq_one hu, fun h1 ↦ ?_⟩
  have hnorm1 := parts_div_norm_eq_one hu
  rcases lt_trichotomy ‖u‖ c with hlt | rfl | hgt
  · linarith [parts_strict_anti hu (norm_pos_iff.mpr hu) hlt]
  · rfl
  · linarith [parts_strict_anti hu hc hgt]

theorem norm_le_one_iff_modular_le_one (u : DoublePhaseLp E μ p q a) :
    ‖u‖ ≤ 1 ↔ lpModular u ≤ 1 := by
  rw [norm_le_iff_parts_le_one u zero_lt_one, Real.one_rpow, Real.one_rpow, div_one, div_one,
    lpModular_eq_add_parts]

theorem norm_eq_one_iff_modular_eq_one (u : DoublePhaseLp E μ p q a) :
    ‖u‖ = 1 ↔ lpModular u = 1 := by
  rcases eq_or_ne u 0 with rfl | hu; · simp
  refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
  · have hdiv := parts_div_norm_eq_one hu
    rwa [h1, Real.one_rpow, Real.one_rpow, div_one, div_one, ← lpModular_eq_add_parts] at hdiv
  · rcases eq_or_lt_of_le ((norm_le_one_iff_modular_le_one u).mpr hm1.le) with h1 | hlt
    · exact h1
    · have hst := parts_strict_anti hu (norm_pos_iff.mpr hu) hlt
      rw [Real.one_rpow, Real.one_rpow, div_one, div_one, ← lpModular_eq_add_parts, hm1,
        parts_div_norm_eq_one hu] at hst
      exact absurd hst (lt_irrefl 1)

theorem norm_lt_one_iff_modular_lt_one (u : DoublePhaseLp E μ p q a) :
    ‖u‖ < 1 ↔ lpModular u < 1 := by
  simp only [lt_iff_le_and_ne, ne_eq, norm_le_one_iff_modular_le_one,
    norm_eq_one_iff_modular_eq_one]

theorem norm_gt_one_iff_modular_gt_one (u : DoublePhaseLp E μ p q a) :
    1 < ‖u‖ ↔ 1 < lpModular u := by rw [← not_le, ← not_le, norm_le_one_iff_modular_le_one]

theorem one_le_norm_iff_one_le_modular (u : DoublePhaseLp E μ p q a) :
    1 ≤ ‖u‖ ↔ 1 ≤ lpModular u := by rw [← not_lt, ← not_lt, norm_lt_one_iff_modular_lt_one]

/-- Lower `q`-power bound on the closed unit ball: `‖u‖ ≤ 1 → ‖u‖ ^ q ≤ lpModular u`. -/
theorem rpow_q_le_modular_of_norm_le_one {u : DoublePhaseLp E μ p q a} (hu : ‖u‖ ≤ 1) :
    ‖u‖ ^ q ≤ lpModular u := by
  rcases eq_or_ne u 0 with rfl | hne; · simp [Real.zero_rpow h.q_pos.ne']
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hne
  have hle : (∫ x, ‖u x‖ ^ p ∂μ) / ‖u‖ ^ p ≤ (∫ x, ‖u x‖ ^ p ∂μ) / ‖u‖ ^ q :=
    div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ by positivity)
      (Real.rpow_pos_of_pos hpos q) (Real.rpow_le_rpow_of_exponent_ge hpos hu h.p_le_q)
  rw [lpModular_eq_add_parts, ← one_le_div (Real.rpow_pos_of_pos hpos q), add_div]
  linarith [parts_div_norm_eq_one hne]

/-- Upper `p`-power bound on the closed unit ball: `‖u‖ ≤ 1 → lpModular u ≤ ‖u‖ ^ p`. -/
theorem modular_le_rpow_p_of_norm_le_one {u : DoublePhaseLp E μ p q a} (hu : ‖u‖ ≤ 1) :
    lpModular u ≤ ‖u‖ ^ p := by
  rcases eq_or_ne u 0 with rfl | hne; · simp [Real.zero_rpow h.p_pos.ne']
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hne
  have hB : 0 ≤ ∫ x, a x * ‖u x‖ ^ q ∂μ :=
    integral_nonneg_of_ae (h.weight_nonneg_ae.mono fun _ hx ↦ mul_nonneg hx (by positivity))
  have hle : (∫ x, a x * ‖u x‖ ^ q ∂μ) / ‖u‖ ^ p ≤ (∫ x, a x * ‖u x‖ ^ q ∂μ) / ‖u‖ ^ q :=
    div_le_div_of_nonneg_left hB (Real.rpow_pos_of_pos hpos q)
      (Real.rpow_le_rpow_of_exponent_ge hpos hu h.p_le_q)
  rw [lpModular_eq_add_parts, ← div_le_one (Real.rpow_pos_of_pos hpos p), add_div]
  linarith [parts_div_norm_eq_one hne]

theorem rpow_q_le_and_modular_le_rpow_p_of_norm_lt_one {u : DoublePhaseLp E μ p q a}
    (hu : ‖u‖ < 1) : ‖u‖ ^ q ≤ lpModular u ∧ lpModular u ≤ ‖u‖ ^ p :=
  ⟨rpow_q_le_modular_of_norm_le_one hu.le, modular_le_rpow_p_of_norm_le_one hu.le⟩

/-- Lower `p`-power bound outside the open unit ball: `1 ≤ ‖u‖ → ‖u‖ ^ p ≤ lpModular u`. -/
theorem rpow_p_le_modular_of_one_le_norm {u : DoublePhaseLp E μ p q a} (hu : 1 ≤ ‖u‖) :
    ‖u‖ ^ p ≤ lpModular u := by
  have hpos : 0 < ‖u‖ := zero_lt_one.trans_le hu
  have hB : 0 ≤ ∫ x, a x * ‖u x‖ ^ q ∂μ :=
    integral_nonneg_of_ae (h.weight_nonneg_ae.mono fun _ hx ↦ mul_nonneg hx (by positivity))
  have hle : (∫ x, a x * ‖u x‖ ^ q ∂μ) / ‖u‖ ^ q ≤ (∫ x, a x * ‖u x‖ ^ q ∂μ) / ‖u‖ ^ p :=
    div_le_div_of_nonneg_left hB (Real.rpow_pos_of_pos hpos p)
      (Real.rpow_le_rpow_of_exponent_le hu h.p_le_q)
  rw [lpModular_eq_add_parts, ← one_le_div (Real.rpow_pos_of_pos hpos p), add_div]
  linarith [parts_div_norm_eq_one (norm_pos_iff.mp hpos)]

/-- Upper `q`-power bound outside the open unit ball: `1 ≤ ‖u‖ → lpModular u ≤ ‖u‖ ^ q`. -/
theorem modular_le_rpow_q_of_one_le_norm {u : DoublePhaseLp E μ p q a} (hu : 1 ≤ ‖u‖) :
    lpModular u ≤ ‖u‖ ^ q := by
  have hpos : 0 < ‖u‖ := zero_lt_one.trans_le hu
  have hle : (∫ x, ‖u x‖ ^ p ∂μ) / ‖u‖ ^ q ≤ (∫ x, ‖u x‖ ^ p ∂μ) / ‖u‖ ^ p :=
    div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ by positivity)
      (Real.rpow_pos_of_pos hpos p) (Real.rpow_le_rpow_of_exponent_le hu h.p_le_q)
  rw [lpModular_eq_add_parts, ← div_le_one (Real.rpow_pos_of_pos hpos q), add_div]
  linarith [parts_div_norm_eq_one (norm_pos_iff.mp hpos)]

theorem rpow_p_le_and_modular_le_rpow_q_of_one_lt_norm {u : DoublePhaseLp E μ p q a}
    (hu : 1 < ‖u‖) : ‖u‖ ^ p ≤ lpModular u ∧ lpModular u ≤ ‖u‖ ^ q :=
  ⟨rpow_p_le_modular_of_one_le_norm hu.le, modular_le_rpow_q_of_one_le_norm hu.le⟩

/-- Norm convergence to `0` is equivalent to modular convergence to `0`. -/
theorem tendsto_norm_zero_iff_tendsto_modular_zero (uSeq : ℕ → DoublePhaseLp E μ p q a) :
    Tendsto (fun j ↦ ‖uSeq j‖) atTop (𝓝 0) ↔
      Tendsto (fun j ↦ lpModular (uSeq j)) atTop (𝓝 0) := by
  constructor <;> intro hlim
  · have h0 := ((Real.continuous_rpow_const h.p_pos.le).tendsto 0).comp hlim
    rw [Real.zero_rpow h.p_pos.ne'] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (.of_forall fun j ↦ lpModular_nonneg (uSeq j))
      ((hlim.eventually (Iic_mem_nhds zero_lt_one)).mono fun _ hj ↦
        modular_le_rpow_p_of_norm_le_one hj)
  · have h0 := ((Real.continuous_rpow_const (one_div_pos.mpr h.q_pos).le).tendsto 0).comp hlim
    rw [Real.zero_rpow (one_div_pos.mpr h.q_pos).ne'] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (.of_forall fun j ↦ norm_nonneg (uSeq j))
      ((hlim.eventually (Iio_mem_nhds zero_lt_one)).mono fun j hj ↦ ?_)
    have hr := Real.rpow_le_rpow (by positivity)
      (rpow_q_le_modular_of_norm_le_one ((norm_lt_one_iff_modular_lt_one (uSeq j)).mpr hj).le)
      (one_div_pos.mpr h.q_pos).le
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel h.q_pos.ne', Real.rpow_one] at hr

/-- Norm divergence to `+∞` is equivalent to modular divergence to `+∞`. -/
theorem tendsto_norm_atTop_iff_tendsto_modular_atTop (uSeq : ℕ → DoublePhaseLp E μ p q a) :
    Tendsto (fun j ↦ ‖uSeq j‖) atTop atTop ↔
      Tendsto (fun j ↦ lpModular (uSeq j)) atTop atTop := by
  constructor <;> intro hlim
  · exact tendsto_atTop_mono' atTop
      ((hlim.eventually_ge_atTop 1).mono fun _ hj ↦ rpow_p_le_modular_of_one_le_norm hj)
      ((tendsto_rpow_atTop h.p_pos).comp hlim)
  · refine tendsto_atTop_mono' atTop ((hlim.eventually_ge_atTop 1).mono fun j hj ↦ ?_)
      ((tendsto_rpow_atTop (one_div_pos.mpr h.q_pos)).comp hlim)
    have hr := Real.rpow_le_rpow (lpModular_nonneg _)
      (modular_le_rpow_q_of_one_le_norm ((one_le_norm_iff_one_le_modular (uSeq j)).mpr hj))
      (one_div_pos.mpr h.q_pos).le
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel h.q_pos.ne', Real.rpow_one] at hr

end DoublePhaseLp

/-- Real infimum formula for `luxemburgNorm` on `MemDoublePhaseLp`:
`luxemburgNorm μ p q a u = sInf {lam : ℝ | 0 < lam ∧ modular μ p q a (fun x ↦ lam⁻¹ • u x) ≤ 1}`. -/
theorem luxemburgNorm_eq_sInf [NormedSpace ℝ E] {u : α → E} (hu : MemDoublePhaseLp μ p q a u) :
    luxemburgNorm μ p q a u =
      sInf {lam : ℝ | 0 < lam ∧ modular μ p q a (fun x ↦ lam⁻¹ • u x) ≤ 1} := by
  let v : DoublePhaseLp E μ p q a := hu.toDoublePhaseLp u
  have hset : {lam : ℝ | 0 < lam ∧ modular μ p q a (fun x ↦ lam⁻¹ • u x) ≤ 1} =
      {lam : ℝ | 0 < lam ∧ ‖v‖ ≤ lam} := by
    ext lam; simp only [Set.mem_ofPred_eq]; refine and_congr_right fun hlam ↦ ?_
    rw [DoublePhaseLp.norm_le_iff_modular_smul_le_one v hlam,
      modular_congr_ae ((DoublePhaseLp.coeFn_toDoublePhaseLp hu).mono fun _ hx ↦
        congrArg (lam⁻¹ • ·) hx)]
  rw [← DoublePhaseLp.norm_toDoublePhaseLp hu, show hu.toDoublePhaseLp u = v from rfl, hset]
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | hpos
  · rw [← h0]; simp [show {lam : ℝ | 0 < lam ∧ 0 ≤ lam} = Ioi (0 : ℝ) by
      ext t; exact ⟨fun ht ↦ ht.1, fun ht ↦ ⟨ht, ht.le⟩⟩, csInf_Ioi]
  · rw [show {lam : ℝ | 0 < lam ∧ ‖v‖ ≤ lam} = Ici ‖v‖ by
      ext t; exact ⟨fun ht ↦ ht.2, fun ht ↦ ⟨hpos.trans_le ht, ht⟩⟩, csInf_Ici]

end QuotientSpace

/-! ### 5. Concrete non-degenerate witness on `[0, 1]` -/

section Witness

/-- `IsDoublePhase` instance on `[0, 1]` with `p = 2`, `q = 3`, and weight `a(x) = x ^ 2`. -/
local instance instIsDoublePhaseIccSq :
    IsDoublePhase (volume.restrict (Icc (0 : ℝ) 1)) 2 3 (fun x : ℝ ↦ x ^ 2) where
  one_lt_p := one_lt_two
  p_le_q := by norm_num
  aestronglyMeasurable_weight := (continuous_pow 2).aestronglyMeasurable
  weight_nonneg_ae := .of_forall fun x ↦ sq_nonneg x

private lemma memDoublePhaseLp_oneIcc :
    MemDoublePhaseLp (volume.restrict (Icc (0 : ℝ) 1)) 2 3 (fun x : ℝ ↦ x ^ 2)
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ⟨aestronglyMeasurable_const, ?_⟩; rw [eModular_def]
  refine (setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal
    (show ‖(1 : ℝ)‖ ^ (2 : ℝ) + max (x ^ 2) 0 * ‖(1 : ℝ)‖ ^ (3 : ℝ) ≤ 2 by
      simp [max_eq_left (sq_nonneg x)]; nlinarith [hx.1, hx.2])).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Icc])

/-- Constant-`1` witness in `DoublePhaseLp ℝ (volume.restrict (Icc 0 1)) 2 3 (fun x ↦ x ^ 2)`. -/
def witnessOneIcc : DoublePhaseLp ℝ (volume.restrict (Icc (0 : ℝ) 1)) 2 3 (fun x : ℝ ↦ x ^ 2) :=
  memDoublePhaseLp_oneIcc.toDoublePhaseLp _

/-- Exact modular `lpModular witnessOneIcc = 4 / 3` on `[0, 1]` (`p = 2, q = 3, a(x) = x ^ 2`). -/
theorem lpModular_witnessOneIcc : DoublePhaseLp.lpModular witnessOneIcc = 4 / 3 := by
  have hw : (witnessOneIcc : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ 1 :=
    DoublePhaseLp.coeFn_toDoublePhaseLp memDoublePhaseLp_oneIcc
  have hae : (fun x : ℝ ↦ ‖witnessOneIcc x‖ ^ (2 : ℝ) + x ^ 2 * ‖witnessOneIcc x‖ ^ (3 : ℝ))
      =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x : ℝ ↦ 1 + x ^ 2 :=
    hw.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; norm_num
  have hsq : ∫ x in (0 : ℝ)..1, x ^ 2 = 1 / 3 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (x ^ 2) x := fun x _ ↦ by
      have := (hasDerivAt_pow 3 x).div_const 3; convert this using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_pow 2).intervalIntegrable 0 1)]; norm_num
  rw [DoublePhaseLp.lpModular_def, modular_def, integral_congr_ae hae,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable 0 1),
    intervalIntegral.integral_const, hsq]
  norm_num

end Witness

end DoublePhase
