module

public import PaperLib.MeasureTheory.Integral.Daniell.Extension
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Inversion

import PaperLib.Data.EReal.ENNReal
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Data.EReal.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Interoperability Between `ℝ≥0∞` Stieltjes Weights, Measure Inversion, and Daniell Upper Integrals

This module bridges the `ℝ`-valued Stieltjes representation theory of positive measures on `ℝ≥0`,
the `ℝ≥0∞`-valued Lebesgue integral `∫⁻`, and the `EReal`-valued Daniell upper-function calculus
`(IsUpperFunction, DaniellIntegral.upperElemIntegral)`.

## Main declarations

* `Analysis.StieltjesDaniellInterop.ennrealStieltjesWeight`,
  `Analysis.StieltjesDaniellInterop.ennrealStieltjesKernel`: the `ℝ≥0∞`-valued Stieltjes weight
  `(1 + x)⁻¹` and kernel `(t + x)⁻¹`, together with `ENNReal.ofReal` identities, monotonicity,
  measurability, `Integrable` vs. `∫⁻ < ⊤` characterizations, and `stieltjesInversion` invariance.
* `Analysis.StieltjesDaniellInterop.isUpperFunction_finset_sum`,
  `Analysis.StieltjesDaniellInterop.isUpperFunction_finset_sup'`,
  `Analysis.StieltjesDaniellInterop.isUpperFunction_finset_inf'`,
  `Analysis.StieltjesDaniellInterop.upperElemIntegral_conical_comb`,
  `Analysis.StieltjesDaniellInterop.isUpperFunction_toENNReal_coe`,
  `Analysis.StieltjesDaniellInterop.isUpperFunction_positiveCone_lattice_simp`: positive-cone,
  finite-lattice, `toENNReal`, and modularity calculus for Daniell upper functions.
* `Analysis.StieltjesDaniellInterop.stieltjesRadialCutoff`,
  `Analysis.StieltjesDaniellInterop.stieltjesWeightApprox`,
  `Analysis.StieltjesDaniellInterop.stieltjesKernelApprox`,
  `Analysis.StieltjesDaniellInterop.stieltjesWeight_isUpperFunction_continuous`,
  `Analysis.StieltjesDaniellInterop.ennrealInv_isUpperFunction_continuous`,
  `Analysis.StieltjesDaniellInterop.stieltjesWeight_monotoneApprox_isUpperFunction`: compactly
  supported continuous and shifted-kernel monotone approximations realizing both the Stieltjes
  weight and the singular kernel `x ↦ x⁻¹` as Daniell upper functions whose `upperElemIntegral`
  under `bochnerDaniellIntegral μ` equals their `ℝ≥0∞` Lebesgue integral coerced to `EReal`.
* `Analysis.StieltjesDaniellInterop.lintegral_stieltjesInversion_monotone_conv`,
  `Analysis.StieltjesDaniellInterop.lintegral_stieltjesInversion_radial_ball_truncation`,
  `Analysis.StieltjesDaniellInterop.lintegral_stieltjesInversion_annular_truncation`,
  `Analysis.StieltjesDaniellInterop.lintegral_stieltjesInversion_level_truncation`: monotone
  convergence, radial ball truncation, self-dual annular truncation, and vertical level truncation
  under `MeasureTheory.Measure.stieltjesInversion`.
* `Analysis.StieltjesDaniellInterop.diracPointMass_stieltjes_witness`,
  `Analysis.StieltjesDaniellInterop.diracPointMass_concrete_witness`: symbolic and concrete
  unconditional Dirac point-mass witnesses linking `TauCeti.RepresentsStieltjes`,
  `stieltjesInversion`, `∫⁻`, and `(bochnerDaniellIntegral μ).upperElemIntegral`.

## Axiom assumptions

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Analysis.StieltjesDaniellInterop

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. `ℝ≥0∞` Stieltjes Weight, Kernel, and Inversion Integrals -/

section WeightAndKernel

/-- The `ℝ≥0∞`-valued Stieltjes weight `x ↦ (1 + x)⁻¹` on `ℝ≥0`. -/
def ennrealStieltjesWeight (x : ℝ≥0) : ℝ≥0∞ :=
  (1 + (x : ℝ≥0∞))⁻¹

/-- Function-level definitional equation for `ennrealStieltjesWeight`. -/
theorem ennrealStieltjesWeight_def :
    ennrealStieltjesWeight = fun x : ℝ≥0 ↦ (1 + (x : ℝ≥0∞))⁻¹ := by rfl

/-- Pointwise evaluation of `ennrealStieltjesWeight`. -/
@[simp]
theorem ennrealStieltjesWeight_apply (x : ℝ≥0) :
    ennrealStieltjesWeight x = (1 + (x : ℝ≥0∞))⁻¹ := by rfl

/-- `ennrealStieltjesWeight` agrees with `ENNReal.ofReal` of `TauCeti.stieltjesWeight`. -/
theorem ennrealStieltjesWeight_eq_ofReal (x : ℝ≥0) :
    ennrealStieltjesWeight x = ENNReal.ofReal (TauCeti.stieltjesWeight x) := by
  rw [ennrealStieltjesWeight_apply, TauCeti.stieltjesWeight_apply]
  have hpos : 0 < 1 + (x : ℝ) := by positivity
  rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_add zero_le_one x.coe_nonneg,
    ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]

/-- The `ℝ≥0∞`-valued Stieltjes weight is bounded above by `1`. -/
theorem ennrealStieltjesWeight_le_one (x : ℝ≥0) : ennrealStieltjesWeight x ≤ 1 := by
  rw [ennrealStieltjesWeight_apply]
  exact ENNReal.inv_le_one.mpr le_self_add

/-- The `ℝ≥0∞`-valued Stieltjes weight never takes the value `⊤`. -/
theorem ennrealStieltjesWeight_ne_top (x : ℝ≥0) : ennrealStieltjesWeight x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (ennrealStieltjesWeight_le_one x)

/-- The `ℝ≥0∞`-valued Stieltjes weight is strictly positive everywhere on `ℝ≥0`. -/
theorem ennrealStieltjesWeight_pos (x : ℝ≥0) : 0 < ennrealStieltjesWeight x := by
  rw [ennrealStieltjesWeight_apply, ENNReal.inv_pos]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩

/-- The `ℝ≥0∞`-valued Stieltjes weight is measurable. -/
@[fun_prop]
theorem measurable_ennrealStieltjesWeight : Measurable ennrealStieltjesWeight := by
  rw [funext ennrealStieltjesWeight_eq_ofReal]
  exact TauCeti.measurable_stieltjesWeight.ennreal_ofReal

/-- The `ℝ≥0∞`-valued Stieltjes kernel `(t, x) ↦ (t + x)⁻¹` on `ℝ≥0 × ℝ≥0`. -/
def ennrealStieltjesKernel (t x : ℝ≥0) : ℝ≥0∞ :=
  ((t : ℝ≥0∞) + (x : ℝ≥0∞))⁻¹

/-- Function-level definitional equation for `ennrealStieltjesKernel`. -/
theorem ennrealStieltjesKernel_def :
    ennrealStieltjesKernel = fun t x : ℝ≥0 ↦ ((t : ℝ≥0∞) + (x : ℝ≥0∞))⁻¹ := by rfl

/-- Pointwise evaluation of `ennrealStieltjesKernel`. -/
@[simp]
theorem ennrealStieltjesKernel_apply (t x : ℝ≥0) :
    ennrealStieltjesKernel t x = ((t : ℝ≥0∞) + (x : ℝ≥0∞))⁻¹ := by rfl

/-- At `t = 0`, `ennrealStieltjesKernel 0 x` reduces to the reciprocal `(x : ℝ≥0∞)⁻¹`. -/
theorem ennrealStieltjesKernel_zero (x : ℝ≥0) :
    ennrealStieltjesKernel 0 x = (x : ℝ≥0∞)⁻¹ := by
  simp [ennrealStieltjesKernel_apply]

/-- At `t = 1`, `ennrealStieltjesKernel 1 x` reduces to `ennrealStieltjesWeight x`. -/
theorem ennrealStieltjesKernel_one (x : ℝ≥0) :
    ennrealStieltjesKernel 1 x = ennrealStieltjesWeight x := by
  simp [ennrealStieltjesKernel_apply, ennrealStieltjesWeight_apply]

/-- For `t > 0`, `ennrealStieltjesKernel t x` agrees with `ENNReal.ofReal ((t + x)⁻¹)`. -/
theorem ennrealStieltjesKernel_eq_ofReal {t : ℝ≥0} (ht : 0 < t) (x : ℝ≥0) :
    ennrealStieltjesKernel t x = ENNReal.ofReal (((t : ℝ) + (x : ℝ))⁻¹) := by
  rw [ennrealStieltjesKernel_apply]
  have hpos : 0 < (t : ℝ) + (x : ℝ) := add_pos_of_pos_of_nonneg ht x.coe_nonneg
  rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_add t.coe_nonneg x.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- `ennrealStieltjesKernel` is antitone in its parameter argument `t`. -/
theorem ennrealStieltjesKernel_antitone_left (x : ℝ≥0) :
    Antitone (fun t : ℝ≥0 ↦ ennrealStieltjesKernel t x) := by
  intro t₁ t₂ ht
  dsimp only
  rw [ennrealStieltjesKernel_apply, ennrealStieltjesKernel_apply]
  exact ENNReal.inv_le_inv.mpr (add_le_add_left (ENNReal.coe_le_coe.mpr ht) _)

/-- `ennrealStieltjesKernel` is antitone in its integration variable `x`. -/
theorem ennrealStieltjesKernel_antitone_right (t : ℝ≥0) :
    Antitone (ennrealStieltjesKernel t) := by
  intro x₁ x₂ hx
  rw [ennrealStieltjesKernel_apply, ennrealStieltjesKernel_apply]
  exact ENNReal.inv_le_inv.mpr (add_le_add_right (ENNReal.coe_le_coe.mpr hx) _)

/-- For each parameter `t : ℝ≥0`, `ennrealStieltjesKernel t` is measurable. -/
@[fun_prop]
theorem measurable_ennrealStieltjesKernel (t : ℝ≥0) :
    Measurable (ennrealStieltjesKernel t) := by
  rw [show ennrealStieltjesKernel t = fun x : ℝ≥0 ↦ ((t : ℝ≥0∞) + (x : ℝ≥0∞))⁻¹ by
    ext x; rfl]
  fun_prop

/-- Bochner integrability of `TauCeti.stieltjesWeight` against `μ` is equivalent to finiteness
of the lower Lebesgue integral of `ennrealStieltjesWeight`. -/
theorem integrable_stieltjesWeight_iff_lintegral_lt_top (μ : Measure ℝ≥0) :
    Integrable TauCeti.stieltjesWeight μ ↔ ∫⁻ x : ℝ≥0, ennrealStieltjesWeight x ∂μ < ⊤ := by
  have h_eq : (fun x : ℝ≥0 ↦ ‖TauCeti.stieltjesWeight x‖ₑ) = ennrealStieltjesWeight := by
    ext x
    have hnn : 0 ≤ TauCeti.stieltjesWeight x := by rw [TauCeti.stieltjesWeight_apply]; positivity
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn, ← ennrealStieltjesWeight_eq_ofReal]
  constructor
  · intro h
    have hfin : HasFiniteIntegral TauCeti.stieltjesWeight μ := h.hasFiniteIntegral
    rwa [HasFiniteIntegral, h_eq] at hfin
  · intro h
    refine ⟨TauCeti.measurable_stieltjesWeight.aestronglyMeasurable, ?_⟩
    rwa [HasFiniteIntegral, h_eq]

/-- For `t > 0`, Bochner integrability of `x ↦ (t + x)⁻¹` against `μ` is equivalent to
finiteness of the lower Lebesgue integral of `ennrealStieltjesKernel t`. -/
theorem integrable_inv_add_iff_lintegral_lt_top (μ : Measure ℝ≥0) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun x : ℝ≥0 ↦ ((t : ℝ) + (x : ℝ))⁻¹) μ ↔
      ∫⁻ x : ℝ≥0, ennrealStieltjesKernel t x ∂μ < ⊤ := by
  have h_eq : (fun x : ℝ≥0 ↦ ‖((t : ℝ) + (x : ℝ))⁻¹‖ₑ) = ennrealStieltjesKernel t := by
    ext x
    have hnn : 0 ≤ ((t : ℝ) + (x : ℝ))⁻¹ := by positivity
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn, ← ennrealStieltjesKernel_eq_ofReal ht]
  have hmeas : Measurable (fun x : ℝ≥0 ↦ ((t : ℝ) + (x : ℝ))⁻¹) := by fun_prop
  constructor
  · intro h
    have hfin : HasFiniteIntegral (fun x : ℝ≥0 ↦ ((t : ℝ) + (x : ℝ))⁻¹) μ := h.hasFiniteIntegral
    rwa [HasFiniteIntegral, h_eq] at hfin
  · intro h
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rwa [HasFiniteIntegral, h_eq]

private lemma inv_mul_ennrealStieltjesWeight_inv_of_pos {x : ℝ≥0} (hx : 0 < x) :
    ((x⁻¹ : ℝ≥0) : ℝ≥0∞) * ennrealStieltjesWeight x⁻¹ = ennrealStieltjesWeight x := by
  have hxne : x ≠ 0 := hx.ne'
  have h1 : (1 + x⁻¹ : ℝ≥0) ≠ 0 := by positivity
  have h2 : (1 + x : ℝ≥0) ≠ 0 := by positivity
  have hnn : x⁻¹ * (1 + x⁻¹)⁻¹ = (1 + x)⁻¹ := by field_simp [hxne]; ring
  have ha : (1 + ((x⁻¹ : ℝ≥0) : ℝ≥0∞)) = ((1 + x⁻¹ : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
  have hb : (1 + (x : ℝ≥0∞)) = ((1 + x : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
  rw [ennrealStieltjesWeight_apply, ennrealStieltjesWeight_apply, ha, hb, ← ENNReal.coe_inv h1,
    ← ENNReal.coe_inv h2, ← ENNReal.coe_mul, hnn]

/-- Integrating `ennrealStieltjesWeight` against `μ.stieltjesInversion` equals the set lower
Lebesgue integral of `ennrealStieltjesWeight` over `(0, ∞)` with respect to `μ`. -/
theorem lintegral_ennrealStieltjesWeight_stieltjesInversion (μ : Measure ℝ≥0) :
    ∫⁻ y, ennrealStieltjesWeight y ∂μ.stieltjesInversion =
      ∫⁻ x in Ioi (0 : ℝ≥0), ennrealStieltjesWeight x ∂μ := by
  rw [Measure.lintegral_stieltjesInversion ennrealStieltjesWeight measurable_ennrealStieltjesWeight,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < x := pos_iff_ne_zero.mpr hx
    rw [indicator_of_mem (mem_Ioi.mpr hpos), inv_mul_ennrealStieltjesWeight_inv_of_pos hpos]

/-- If `μ {0} = 0`, then `μ.stieltjesInversion` preserves the full `ℝ≥0∞` integral of
`ennrealStieltjesWeight`. -/
theorem lintegral_ennrealStieltjesWeight_stieltjesInversion_of_measure_zero
    {μ : Measure ℝ≥0} (hμ : μ {0} = 0) :
    ∫⁻ y, ennrealStieltjesWeight y ∂μ.stieltjesInversion =
      ∫⁻ x, ennrealStieltjesWeight x ∂μ := by
  rw [lintegral_ennrealStieltjesWeight_stieltjesInversion]
  have h_ae : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ≥0) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ] with x hx
    exact mem_Ioi.mpr (pos_iff_ne_zero.mpr (notMem_singleton_iff.mp hx))
  rw [Measure.restrict_eq_self_of_ae_mem h_ae]

end WeightAndKernel

/-! ### 2. Positive-Cone and Lattice Bridges for Daniell Upper Functions -/

section PositiveConeAndLattice

/-- A finite sum of Daniell upper functions is a Daniell upper function. -/
theorem isUpperFunction_finset_sum {Z ι : Type*} {R : RieszSubspace Z}
    (s : Finset ι) (u : ι → Z → EReal) (hu : ∀ i ∈ s, IsUpperFunction R (u i)) :
    IsUpperFunction R (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isUpperFunction_zero R
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isUpperFunction_add (hu a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-- `DaniellIntegral.upperElemIntegral` distributes over finite sums of upper functions. -/
theorem upperElemIntegral_finset_sum {Z ι : Type*} {R : RieszSubspace Z}
    (I : DaniellIntegral R) (s : Finset ι) (u : ι → Z → EReal)
    (hu : ∀ i ∈ s, IsUpperFunction R (u i)) :
    I.upperElemIntegral (∑ i ∈ s, u i) = ∑ i ∈ s, I.upperElemIntegral (u i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hua : IsUpperFunction R (u a) := hu a (Finset.mem_insert_self a s)
    have hus : IsUpperFunction R (∑ i ∈ s, u i) :=
      isUpperFunction_finset_sum s u fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, I.upperElemIntegral_add hua hus,
      ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)]

/-- A nonempty finite supremum `Finset.sup'` of Daniell upper functions is an upper function. -/
theorem isUpperFunction_finset_sup' {Z ι : Type*} {R : RieszSubspace Z}
    {s : Finset ι} (hs : s.Nonempty) (u : ι → Z → EReal)
    (hu : ∀ i ∈ s, IsUpperFunction R (u i)) :
    IsUpperFunction R (s.sup' hs u) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hu a (Finset.mem_singleton_self a)
  | cons a s ha hne ih =>
    rw [Finset.sup'_cons hne]
    exact isUpperFunction_sup (hu a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hu i (Finset.mem_cons_of_mem hi))

/-- A nonempty finite infimum `Finset.inf'` of Daniell upper functions is an upper function. -/
theorem isUpperFunction_finset_inf' {Z ι : Type*} {R : RieszSubspace Z}
    {s : Finset ι} (hs : s.Nonempty) (u : ι → Z → EReal)
    (hu : ∀ i ∈ s, IsUpperFunction R (u i)) :
    IsUpperFunction R (s.inf' hs u) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hu a (Finset.mem_singleton_self a)
  | cons a s ha hne ih =>
    rw [Finset.inf'_cons hne]
    exact isUpperFunction_inf (hu a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hu i (Finset.mem_cons_of_mem hi))

/-- Conical linearity of `DaniellIntegral.upperElemIntegral` on two upper functions. -/
theorem upperElemIntegral_conical_comb {Z : Type*} {R : RieszSubspace Z}
    (I : DaniellIntegral R) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {u v : Z → EReal} (hu : IsUpperFunction R u) (hv : IsUpperFunction R v) :
    I.upperElemIntegral (fun z ↦ (a : EReal) * u z + (b : EReal) * v z) =
      (a : EReal) * I.upperElemIntegral u + (b : EReal) * I.upperElemIntegral v := by
  have hau : IsUpperFunction R (fun z ↦ (a : EReal) * u z) := isUpperFunction_smul_of_nonneg ha hu
  have hbv : IsUpperFunction R (fun z ↦ (b : EReal) * v z) := isUpperFunction_smul_of_nonneg hb hv
  change I.upperElemIntegral ((fun z ↦ (a : EReal) * u z) + fun z ↦ (b : EReal) * v z) = _
  rw [I.upperElemIntegral_add hau hbv, I.upperElemIntegral_smul_of_nonneg ha hu,
    I.upperElemIntegral_smul_of_nonneg hb hv]

/-- Coercing `EReal.toENNReal` back to `EReal` coincides pointwise with truncation `u ⊔ 0`. -/
theorem coe_toENNReal_fun_eq_sup_zero {Z : Type*} (u : Z → EReal) :
    (fun z ↦ ((u z).toENNReal : EReal)) = u ⊔ 0 := by
  ext z
  exact EReal.coe_toENNReal_eq_max.trans (max_comm _ _)

/-- Truncating an upper function to `ℝ≥0∞` via `EReal.toENNReal` and coercing back to `EReal`
yields an upper function. -/
theorem isUpperFunction_toENNReal_coe {Z : Type*} {R : RieszSubspace Z}
    {u : Z → EReal} (hu : IsUpperFunction R u) :
    IsUpperFunction R (fun z ↦ ((u z).toENNReal : EReal)) := by
  rw [coe_toENNReal_fun_eq_sup_zero]
  exact isUpperFunction_sup hu (isUpperFunction_zero R)

/-- For a nonnegative function `0 ≤ u`, `I.upperElemIntegral` is invariant under the round-trip
`u ↦ ((u ·).toENNReal : EReal)`. -/
theorem upperElemIntegral_toENNReal_coe_of_nonneg {Z : Type*} {R : RieszSubspace Z}
    (I : DaniellIntegral R) {u : Z → EReal} (hu0 : 0 ≤ u) :
    I.upperElemIntegral (fun z ↦ ((u z).toENNReal : EReal)) = I.upperElemIntegral u := by
  rw [coe_toENNReal_fun_eq_sup_zero, sup_eq_left.mpr hu0]

/-- Combined positive-cone, lattice, `toENNReal`, and modularity identities for Daniell upper
functions `u, v` and nonnegative scalars `a, b ≥ 0`. -/
theorem isUpperFunction_positiveCone_lattice_simp {Z : Type*} {R : RieszSubspace Z}
    (I : DaniellIntegral R) {u v : Z → EReal} (hu : IsUpperFunction R u)
    (hv : IsUpperFunction R v) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsUpperFunction R (fun z ↦ (a : EReal) * u z + (b : EReal) * v z) ∧
      IsUpperFunction R (u ⊔ v) ∧
      IsUpperFunction R (u ⊓ v) ∧
      IsUpperFunction R (fun z ↦ ((u z).toENNReal : EReal)) ∧
      I.upperElemIntegral (fun z ↦ (a : EReal) * u z + (b : EReal) * v z) =
        (a : EReal) * I.upperElemIntegral u + (b : EReal) * I.upperElemIntegral v ∧
      I.upperElemIntegral (u ⊔ v) + I.upperElemIntegral (u ⊓ v) =
        I.upperElemIntegral u + I.upperElemIntegral v :=
  ⟨isUpperFunction_add (isUpperFunction_smul_of_nonneg ha hu)
      (isUpperFunction_smul_of_nonneg hb hv),
    isUpperFunction_sup hu hv,
    isUpperFunction_inf hu hv,
    isUpperFunction_toENNReal_coe hu,
    upperElemIntegral_conical_comb I ha hb hu hv,
    I.upperElemIntegral_sup_add_inf hu hv⟩

end PositiveConeAndLattice

/-! ### 3. Monotone Approximation of Stieltjes Weight and Kernel as Upper Functions -/

section MonotoneApproximation

/-- Continuous piecewise-linear radial cutoff on `ℝ≥0`: equals `1` on `[0, R - 1]`, interpolates
linearly on `[R - 1, R]`, and vanishes on `[R, ∞)`. -/
def stieltjesRadialCutoff (R : ℝ) (x : ℝ≥0) : ℝ :=
  max 0 (min 1 (R - (x : ℝ)))

/-- Function-level definitional equation for `stieltjesRadialCutoff`. -/
theorem stieltjesRadialCutoff_def (R : ℝ) :
    stieltjesRadialCutoff R = fun x : ℝ≥0 ↦ max 0 (min 1 (R - (x : ℝ))) := by rfl

/-- Pointwise evaluation of `stieltjesRadialCutoff`. -/
@[simp]
theorem stieltjesRadialCutoff_apply (R : ℝ) (x : ℝ≥0) :
    stieltjesRadialCutoff R x = max 0 (min 1 (R - (x : ℝ))) := by rfl

/-- `stieltjesRadialCutoff R` is continuous on `ℝ≥0`. -/
theorem continuous_stieltjesRadialCutoff (R : ℝ) : Continuous (stieltjesRadialCutoff R) := by
  rw [stieltjesRadialCutoff_def]
  fun_prop

/-- `stieltjesRadialCutoff` is nonnegative. -/
theorem stieltjesRadialCutoff_nonneg (R : ℝ) (x : ℝ≥0) : 0 ≤ stieltjesRadialCutoff R x := by
  rw [stieltjesRadialCutoff_apply]
  exact le_max_left _ _

/-- `stieltjesRadialCutoff` is bounded above by `1`. -/
theorem stieltjesRadialCutoff_le_one (R : ℝ) (x : ℝ≥0) : stieltjesRadialCutoff R x ≤ 1 := by
  rw [stieltjesRadialCutoff_apply]
  exact max_le zero_le_one (min_le_left _ _)

/-- `stieltjesRadialCutoff` is monotone in the cutoff radius `R`. -/
theorem stieltjesRadialCutoff_mono {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (x : ℝ≥0) :
    stieltjesRadialCutoff R₁ x ≤ stieltjesRadialCutoff R₂ x := by
  rw [stieltjesRadialCutoff_apply, stieltjesRadialCutoff_apply]
  exact max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right hR (x : ℝ)))

/-- `stieltjesRadialCutoff R x` vanishes outside `[0, R)`. -/
theorem stieltjesRadialCutoff_eq_zero_of_le {R : ℝ} {x : ℝ≥0} (hx : R ≤ (x : ℝ)) :
    stieltjesRadialCutoff R x = 0 := by
  rw [stieltjesRadialCutoff_apply]
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx))

/-- `stieltjesRadialCutoff R x = 1` whenever `(x : ℝ) + 1 ≤ R`. -/
theorem stieltjesRadialCutoff_eq_one_of_add_one_le {R : ℝ} {x : ℝ≥0} (hx : (x : ℝ) + 1 ≤ R) :
    stieltjesRadialCutoff R x = 1 := by
  rw [stieltjesRadialCutoff_apply, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- `stieltjesRadialCutoff R` has compact support inside `[0, max R 0]`. -/
theorem hasCompactSupport_stieltjesRadialCutoff (R : ℝ) :
    HasCompactSupport (stieltjesRadialCutoff R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (K := Icc (0 : ℝ≥0) (Real.toNNReal (max R 0))) isCompact_Icc fun x hx ↦ ?_
  refine ⟨bot_le, ?_⟩
  by_contra! hgt
  apply hx
  apply stieltjesRadialCutoff_eq_zero_of_le
  have h1 : max R 0 < (x : ℝ) := by
    have : (Real.toNNReal (max R 0) : ℝ) < (x : ℝ) := NNReal.coe_lt_coe.mpr hgt
    rwa [Real.coe_toNNReal _ (le_max_right R 0)] at this
  exact (le_max_left R 0).trans h1.le

/-- Compactly-supported continuous monotone approximant to `TauCeti.stieltjesWeight`. -/
def stieltjesWeightApprox (n : ℕ) (x : ℝ≥0) : ℝ :=
  TauCeti.stieltjesWeight x * stieltjesRadialCutoff ((n : ℝ) + 1) x

/-- Function-level definitional equation for `stieltjesWeightApprox`. -/
theorem stieltjesWeightApprox_def (n : ℕ) :
    stieltjesWeightApprox n =
      fun x : ℝ≥0 ↦ TauCeti.stieltjesWeight x * stieltjesRadialCutoff ((n : ℝ) + 1) x := by rfl

/-- Pointwise evaluation of `stieltjesWeightApprox`. -/
theorem stieltjesWeightApprox_apply (n : ℕ) (x : ℝ≥0) :
    stieltjesWeightApprox n x =
      TauCeti.stieltjesWeight x * stieltjesRadialCutoff ((n : ℝ) + 1) x := by rfl

/-- Each approximant `stieltjesWeightApprox n` is continuous on `ℝ≥0`. -/
theorem continuous_stieltjesWeightApprox (n : ℕ) : Continuous (stieltjesWeightApprox n) := by
  rw [stieltjesWeightApprox_def]
  have hw : Continuous TauCeti.stieltjesWeight := by
    rw [funext TauCeti.stieltjesWeight_apply]
    exact Continuous.inv₀ (by fun_prop) fun x ↦ by positivity
  exact hw.mul (continuous_stieltjesRadialCutoff ((n : ℝ) + 1))

/-- Each approximant `stieltjesWeightApprox n` is compactly supported on `ℝ≥0`. -/
theorem hasCompactSupport_stieltjesWeightApprox (n : ℕ) :
    HasCompactSupport (stieltjesWeightApprox n) := by
  rw [stieltjesWeightApprox_def]
  exact (hasCompactSupport_stieltjesRadialCutoff ((n : ℝ) + 1)).mul_left

/-- `stieltjesWeightApprox n` is nonnegative everywhere. -/
theorem stieltjesWeightApprox_nonneg (n : ℕ) (x : ℝ≥0) : 0 ≤ stieltjesWeightApprox n x := by
  rw [stieltjesWeightApprox_apply, TauCeti.stieltjesWeight_apply]
  exact mul_nonneg (by positivity) (stieltjesRadialCutoff_nonneg _ x)

/-- `stieltjesWeightApprox n` is pointwise bounded by `TauCeti.stieltjesWeight`. -/
theorem stieltjesWeightApprox_le_stieltjesWeight (n : ℕ) (x : ℝ≥0) :
    stieltjesWeightApprox n x ≤ TauCeti.stieltjesWeight x := by
  rw [stieltjesWeightApprox_apply]
  have hw : 0 ≤ TauCeti.stieltjesWeight x := by rw [TauCeti.stieltjesWeight_apply]; positivity
  exact mul_le_of_le_one_right hw (stieltjesRadialCutoff_le_one _ x)

/-- The sequence `stieltjesWeightApprox` is pointwise monotone in `n`. -/
theorem stieltjesWeightApprox_mono : Monotone stieltjesWeightApprox := by
  intro m n hmn x
  rw [stieltjesWeightApprox_apply, stieltjesWeightApprox_apply]
  have hw : 0 ≤ TauCeti.stieltjesWeight x := by rw [TauCeti.stieltjesWeight_apply]; positivity
  exact mul_le_mul_of_nonneg_left
    (stieltjesRadialCutoff_mono (add_le_add_left (Nat.cast_le.mpr hmn) 1) x) hw

/-- `stieltjesWeightApprox n` vanishes on `[n + 1, ∞)`. -/
theorem stieltjesWeightApprox_eq_zero_of_le (n : ℕ) {x : ℝ≥0} (hx : (n : ℝ) + 1 ≤ x) :
    stieltjesWeightApprox n x = 0 := by
  rw [stieltjesWeightApprox_apply, stieltjesRadialCutoff_eq_zero_of_le hx, mul_zero]

/-- In `EReal`, the pointwise supremum of `stieltjesWeightApprox n` equals
`ennrealStieltjesWeight`. -/
theorem stieltjesWeightApprox_iSup_ereal (x : ℝ≥0) :
    (⨆ n : ℕ, (stieltjesWeightApprox n x : EReal)) = (ennrealStieltjesWeight x : EReal) := by
  have heq : (ennrealStieltjesWeight x : EReal) = (TauCeti.stieltjesWeight x : EReal) := by
    rw [ennrealStieltjesWeight_eq_ofReal, EReal.coe_ennreal_ofReal, max_eq_left]
    rw [TauCeti.stieltjesWeight_apply]
    positivity
  rw [heq]
  refine le_antisymm
    (iSup_le fun n ↦ EReal.coe_le_coe_iff.mpr (stieltjesWeightApprox_le_stieltjesWeight n x)) ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (x : ℝ)
  have h1 : stieltjesRadialCutoff ((N : ℝ) + 1) x = 1 :=
    stieltjesRadialCutoff_eq_one_of_add_one_le (by linarith)
  have hval : stieltjesWeightApprox N x = TauCeti.stieltjesWeight x := by
    rw [stieltjesWeightApprox_apply, h1, mul_one]
  exact hval ▸ le_iSup (fun n : ℕ ↦ (stieltjesWeightApprox n x : EReal)) N

/-- In `ℝ≥0∞`, the pointwise supremum of `ENNReal.ofReal (stieltjesWeightApprox n x)` equals
`ennrealStieltjesWeight x`. -/
theorem stieltjesWeightApprox_iSup_ennreal (x : ℝ≥0) :
    (⨆ n : ℕ, ENNReal.ofReal (stieltjesWeightApprox n x)) = ennrealStieltjesWeight x := by
  have h := congrArg EReal.toENNReal (stieltjesWeightApprox_iSup_ereal x)
  rw [EReal.toENNReal_iSup, EReal.toENNReal_coe] at h
  simpa only [EReal.real_coe_toENNReal] using h

/-- If `TauCeti.stieltjesWeight` is `μ`-integrable, so is every `stieltjesWeightApprox n`. -/
theorem integrable_stieltjesWeightApprox {μ : Measure ℝ≥0}
    (hμ : Integrable TauCeti.stieltjesWeight μ) (n : ℕ) :
    Integrable (stieltjesWeightApprox n) μ := by
  refine hμ.mono' (continuous_stieltjesWeightApprox n).measurable.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (stieltjesWeightApprox_nonneg n x)]
  exact stieltjesWeightApprox_le_stieltjesWeight n x

/-- Shifted-kernel continuous monotone approximant `x ↦ ((n + 1)⁻¹ + x)⁻¹` on `ℝ≥0`. -/
def stieltjesKernelApprox (n : ℕ) (x : ℝ≥0) : ℝ :=
  (((n : ℝ) + 1)⁻¹ + (x : ℝ))⁻¹

/-- Function-level definitional equation for `stieltjesKernelApprox`. -/
theorem stieltjesKernelApprox_def (n : ℕ) :
    stieltjesKernelApprox n = fun x : ℝ≥0 ↦ (((n : ℝ) + 1)⁻¹ + (x : ℝ))⁻¹ := by rfl

/-- Pointwise evaluation of `stieltjesKernelApprox`. -/
@[simp]
theorem stieltjesKernelApprox_apply (n : ℕ) (x : ℝ≥0) :
    stieltjesKernelApprox n x = (((n : ℝ) + 1)⁻¹ + (x : ℝ))⁻¹ := by rfl

/-- Each approximant `stieltjesKernelApprox n` is continuous on `ℝ≥0`. -/
theorem continuous_stieltjesKernelApprox (n : ℕ) : Continuous (stieltjesKernelApprox n) := by
  rw [stieltjesKernelApprox_def]
  exact Continuous.inv₀ (by fun_prop) fun x ↦ by positivity

/-- `stieltjesKernelApprox n` is strictly positive everywhere on `ℝ≥0`. -/
theorem stieltjesKernelApprox_pos (n : ℕ) (x : ℝ≥0) : 0 < stieltjesKernelApprox n x := by
  rw [stieltjesKernelApprox_apply]; positivity

/-- `stieltjesKernelApprox n` is nonnegative everywhere on `ℝ≥0`. -/
theorem stieltjesKernelApprox_nonneg (n : ℕ) (x : ℝ≥0) : 0 ≤ stieltjesKernelApprox n x :=
  (stieltjesKernelApprox_pos n x).le

/-- The sequence `stieltjesKernelApprox` is pointwise monotone in `n`. -/
theorem stieltjesKernelApprox_mono : Monotone stieltjesKernelApprox := by
  intro m n hmn x
  rw [stieltjesKernelApprox_apply, stieltjesKernelApprox_apply]
  have h_inv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
    inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1) (add_le_add_left (Nat.cast_le.mpr hmn) 1)
  exact inv_anti₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ + (x : ℝ))
    (add_le_add_left h_inv (x : ℝ))

private lemma tendsto_stieltjesKernelApprox_of_pos {x : ℝ≥0} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ stieltjesKernelApprox n x) atTop (nhds (x : ℝ)⁻¹) := by
  have hx_ne : (x : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hx.ne'
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h_add : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ + (x : ℝ)) atTop (nhds (0 + (x : ℝ))) :=
    (tendsto_inv_atTop_zero.comp h1).add tendsto_const_nhds
  rw [zero_add] at h_add
  exact h_add.inv₀ hx_ne

/-- In `EReal`, the pointwise supremum of `stieltjesKernelApprox n` equals the singular Stieltjes
kernel `ennrealStieltjesKernel 0`. -/
theorem stieltjesKernelApprox_iSup_ereal (x : ℝ≥0) :
    (⨆ n : ℕ, (stieltjesKernelApprox n x : EReal)) = (ennrealStieltjesKernel 0 x : EReal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : (ennrealStieltjesKernel 0 0 : EReal) = ⊤ := by simp
    rw [h0]
    by_contra hne
    let S : EReal := ⨆ n : ℕ, (stieltjesKernelApprox n 0 : EReal)
    have hS0 : (0 : EReal) ≤ S := (EReal.coe_nonneg.mpr (stieltjesKernelApprox_nonneg 0 0)).trans
      (le_iSup (fun k : ℕ ↦ (stieltjesKernelApprox k 0 : EReal)) 0)
    lift S to ℝ using ⟨hne, ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hS0)⟩ with s hs
    obtain ⟨n, hn⟩ := exists_nat_gt s
    have hle : (stieltjesKernelApprox n 0 : EReal) ≤ (s : EReal) :=
      hs ▸ le_iSup (fun k : ℕ ↦ (stieltjesKernelApprox k 0 : EReal)) n
    have hn_eq : stieltjesKernelApprox n 0 = (n : ℝ) + 1 := by simp [stieltjesKernelApprox_apply]
    rw [hn_eq, EReal.coe_le_coe_iff] at hle
    linarith
  · have hmono : Monotone (fun n : ℕ ↦ (stieltjesKernelApprox n x : EReal)) := fun _ _ hmn ↦
      EReal.coe_le_coe_iff.mpr (stieltjesKernelApprox_mono hmn x)
    have htend : Tendsto (fun n : ℕ ↦ (stieltjesKernelApprox n x : EReal)) atTop
        (nhds (((x : ℝ)⁻¹ : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr (tendsto_stieltjesKernelApprox_of_pos (pos_iff_ne_zero.mpr hx))
    have hsup : (⨆ n : ℕ, (stieltjesKernelApprox n x : EReal)) = (((x : ℝ)⁻¹ : ℝ) : EReal) :=
      iSup_eq_of_tendsto hmono htend
    have hcoe : (ennrealStieltjesKernel 0 x : EReal) = (((x : ℝ)⁻¹ : ℝ) : EReal) := by
      rw [ennrealStieltjesKernel_zero, ← ENNReal.coe_inv hx, ← ENNReal.ofReal_coe_nnreal,
        EReal.coe_ennreal_ofReal, max_eq_left (by positivity), NNReal.coe_inv]
    exact hsup.trans hcoe.symm

/-- In `ℝ≥0∞`, the pointwise supremum of `ENNReal.ofReal (stieltjesKernelApprox n x)` equals
`ennrealStieltjesKernel 0 x`. -/
theorem stieltjesKernelApprox_iSup_ennreal (x : ℝ≥0) :
    (⨆ n : ℕ, ENNReal.ofReal (stieltjesKernelApprox n x)) = ennrealStieltjesKernel 0 x := by
  have h := congrArg EReal.toENNReal (stieltjesKernelApprox_iSup_ereal x)
  rw [EReal.toENNReal_iSup, EReal.toENNReal_coe] at h
  simpa only [EReal.real_coe_toENNReal] using h

/-- If `TauCeti.stieltjesWeight` is `μ`-integrable, so is every `stieltjesKernelApprox n`. -/
theorem integrable_stieltjesKernelApprox {μ : Measure ℝ≥0}
    (hμ : Integrable TauCeti.stieltjesWeight μ) (n : ℕ) :
    Integrable (stieltjesKernelApprox n) μ := by
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  simpa [stieltjesKernelApprox_def] using TauCeti.integrable_inv_add hμ hpos

/-- The Stieltjes weight `x ↦ (ennrealStieltjesWeight x : EReal)` is a Daniell upper function
over `continuousRieszSubspace ℝ≥0`. -/
theorem stieltjesWeight_isUpperFunction_continuous :
    IsUpperFunction (continuousRieszSubspace ℝ≥0)
      (fun x : ℝ≥0 ↦ (ennrealStieltjesWeight x : EReal)) :=
  ⟨fun n ↦ ⟨stieltjesWeightApprox n, continuous_stieltjesWeightApprox n⟩,
    fun _ _ hmn ↦ stieltjesWeightApprox_mono hmn, fun x ↦ (stieltjesWeightApprox_iSup_ereal x).symm⟩

/-- The singular Stieltjes kernel `x ↦ (ennrealStieltjesKernel 0 x : EReal)` is a Daniell upper
function over `continuousRieszSubspace ℝ≥0`. -/
theorem ennrealInv_isUpperFunction_continuous :
    IsUpperFunction (continuousRieszSubspace ℝ≥0)
      (fun x : ℝ≥0 ↦ (ennrealStieltjesKernel 0 x : EReal)) :=
  ⟨fun n ↦ ⟨stieltjesKernelApprox n, continuous_stieltjesKernelApprox n⟩,
    fun _ _ hmn ↦ stieltjesKernelApprox_mono hmn, fun x ↦ (stieltjesKernelApprox_iSup_ereal x).symm⟩

private lemma coe_real_eq_coe_ofReal {r : ℝ} (hr : 0 ≤ r) :
    (r : EReal) = ((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hr]

/-- If `TauCeti.stieltjesWeight` is `μ`-integrable, then both `ennrealStieltjesWeight` and the
singular kernel `ennrealStieltjesKernel 0` lie in `IsUpperFunction (integrableRieszSubspace μ)`,
and `(bochnerDaniellIntegral μ).upperElemIntegral` agrees with their coerced `ℝ≥0∞` Lebesgue
integrals. -/
theorem stieltjesWeight_monotoneApprox_isUpperFunction (μ : Measure ℝ≥0)
    (hμ : Integrable TauCeti.stieltjesWeight μ) :
    IsUpperFunction (integrableRieszSubspace μ)
        (fun x : ℝ≥0 ↦ (ennrealStieltjesWeight x : EReal)) ∧
      IsUpperFunction (integrableRieszSubspace μ)
        (fun x : ℝ≥0 ↦ (ennrealStieltjesKernel 0 x : EReal)) ∧
      (bochnerDaniellIntegral μ).upperElemIntegral
          (fun x : ℝ≥0 ↦ (ennrealStieltjesWeight x : EReal)) =
        ((∫⁻ x : ℝ≥0, ennrealStieltjesWeight x ∂μ : ℝ≥0∞) : EReal) ∧
      (bochnerDaniellIntegral μ).upperElemIntegral
          (fun x : ℝ≥0 ↦ (ennrealStieltjesKernel 0 x : EReal)) =
        ((∫⁻ x : ℝ≥0, (x : ℝ≥0∞)⁻¹ ∂μ : ℝ≥0∞) : EReal) := by
  let fw : ℕ → integrableRieszSubspace μ :=
    fun n ↦ ⟨stieltjesWeightApprox n, integrable_stieltjesWeightApprox hμ n⟩
  have hfw_mono : Monotone fw := fun _ _ hmn ↦ stieltjesWeightApprox_mono hmn
  have hfw_sup : ∀ x : ℝ≥0,
      (ennrealStieltjesWeight x : EReal) = ⨆ n : ℕ, ((fw n : ℝ≥0 → ℝ) x : EReal) :=
    fun x ↦ (stieltjesWeightApprox_iSup_ereal x).symm
  have hIw : (bochnerDaniellIntegral μ).upperElemIntegral
      (fun x : ℝ≥0 ↦ (ennrealStieltjesWeight x : EReal)) =
        ((∫⁻ x : ℝ≥0, ennrealStieltjesWeight x ∂μ : ℝ≥0∞) : EReal) := by
    rw [(bochnerDaniellIntegral μ).upperElemIntegral_eq_iSup hfw_mono hfw_sup]
    have hterm : ∀ n : ℕ, ((bochnerDaniellIntegral μ (fw n) : ℝ) : EReal) =
        ((∫⁻ x : ℝ≥0, ENNReal.ofReal (stieltjesWeightApprox n x) ∂μ : ℝ≥0∞) : EReal) := by
      intro n
      rw [bochnerDaniellIntegral_apply,
        coe_real_eq_coe_ofReal (integral_nonneg fun x ↦ stieltjesWeightApprox_nonneg n x)]
      congr 1
      exact ofReal_integral_eq_lintegral_ofReal (fw n).2
        (.of_forall fun x ↦ stieltjesWeightApprox_nonneg n x)
    simp_rw [hterm]
    rw [← EReal.coe_ennreal_iSup,
      ← lintegral_iSup (fun n ↦ (continuous_stieltjesWeightApprox n).measurable.ennreal_ofReal)
        (fun _ _ hmn x ↦ ENNReal.ofReal_le_ofReal (stieltjesWeightApprox_mono hmn x))]
    congr 2; ext x; exact stieltjesWeightApprox_iSup_ennreal x
  let fk : ℕ → integrableRieszSubspace μ :=
    fun n ↦ ⟨stieltjesKernelApprox n, integrable_stieltjesKernelApprox hμ n⟩
  have hfk_mono : Monotone fk := fun _ _ hmn ↦ stieltjesKernelApprox_mono hmn
  have hfk_sup : ∀ x : ℝ≥0,
      (ennrealStieltjesKernel 0 x : EReal) = ⨆ n : ℕ, ((fk n : ℝ≥0 → ℝ) x : EReal) :=
    fun x ↦ (stieltjesKernelApprox_iSup_ereal x).symm
  have hIk : (bochnerDaniellIntegral μ).upperElemIntegral
      (fun x : ℝ≥0 ↦ (ennrealStieltjesKernel 0 x : EReal)) =
        ((∫⁻ x : ℝ≥0, (x : ℝ≥0∞)⁻¹ ∂μ : ℝ≥0∞) : EReal) := by
    rw [(bochnerDaniellIntegral μ).upperElemIntegral_eq_iSup hfk_mono hfk_sup]
    have hterm : ∀ n : ℕ, ((bochnerDaniellIntegral μ (fk n) : ℝ) : EReal) =
        ((∫⁻ x : ℝ≥0, ENNReal.ofReal (stieltjesKernelApprox n x) ∂μ : ℝ≥0∞) : EReal) := by
      intro n
      rw [bochnerDaniellIntegral_apply,
        coe_real_eq_coe_ofReal (integral_nonneg fun x ↦ stieltjesKernelApprox_nonneg n x)]
      congr 1
      exact ofReal_integral_eq_lintegral_ofReal (fk n).2
        (.of_forall fun x ↦ stieltjesKernelApprox_nonneg n x)
    simp_rw [hterm]
    rw [← EReal.coe_ennreal_iSup,
      ← lintegral_iSup (fun n ↦ (continuous_stieltjesKernelApprox n).measurable.ennreal_ofReal)
        (fun _ _ hmn x ↦ ENNReal.ofReal_le_ofReal (stieltjesKernelApprox_mono hmn x))]
    congr 2; ext x; rw [stieltjesKernelApprox_iSup_ennreal x, ennrealStieltjesKernel_zero]
  exact ⟨⟨fw, hfw_mono, hfw_sup⟩, ⟨fk, hfk_mono, hfk_sup⟩, hIw, hIk⟩

end MonotoneApproximation

/-! ### 4. Monotone Convergence and Truncation Identities Under `stieltjesInversion` -/

section InversionConvergence

/-- Monotone convergence under `stieltjesInversion`, expressed directly in terms of the pullback
integrand `x ↦ x⁻¹ * g n x⁻¹` against `μ`. -/
theorem lintegral_stieltjesInversion_monotone_conv (μ : Measure ℝ≥0)
    {g : ℕ → ℝ≥0 → ℝ≥0∞} (hg : ∀ n, Measurable (g n)) (hmono : Monotone g) :
    ∫⁻ y, (⨆ n, g n y) ∂μ.stieltjesInversion =
      ⨆ n, ∫⁻ x, ((x⁻¹ : ℝ≥0) : ℝ≥0∞) * g n x⁻¹ ∂μ := by
  rw [lintegral_iSup hg hmono]
  exact iSup_congr fun n ↦ Measure.lintegral_stieltjesInversion (g n) (hg n)

/-- Monotone convergence under `stieltjesInversion` on the target space. -/
theorem lintegral_stieltjesInversion_iSup (μ : Measure ℝ≥0)
    {g : ℕ → ℝ≥0 → ℝ≥0∞} (hg : ∀ n, Measurable (g n)) (hmono : Monotone g) :
    ∫⁻ y, (⨆ n, g n y) ∂μ.stieltjesInversion = ⨆ n, ∫⁻ y, g n y ∂μ.stieltjesInversion :=
  lintegral_iSup hg hmono

/-- Monotone radial ball truncation `Iic (R n)` for `Tendsto R atTop atTop` under
`stieltjesInversion`. -/
theorem lintegral_stieltjesInversion_radial_ball_truncation (μ : Measure ℝ≥0)
    {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) {R : ℕ → ℝ≥0} (hR_mono : Monotone R)
    (hR_top : Tendsto R atTop atTop) :
    ∫⁻ y, f y ∂μ.stieltjesInversion =
        (⨆ n, ∫⁻ y in Iic (R n), f y ∂μ.stieltjesInversion) ∧
      ∫⁻ y, f y ∂μ.stieltjesInversion =
        ⨆ n, ∫⁻ x, ((x⁻¹ : ℝ≥0) : ℝ≥0∞) * (Iic (R n)).indicator f x⁻¹ ∂μ := by
  let g : ℕ → ℝ≥0 → ℝ≥0∞ := fun n ↦ (Iic (R n)).indicator f
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ hf.indicator measurableSet_Iic
  have hg_mono : Monotone g := fun m n hmn ↦
    indicator_le_indicator_of_subset (Iic_subset_Iic.mpr (hR_mono hmn)) (fun _ ↦ bot_le)
  have hg_sup : ∀ y, (⨆ n, g n y) = f y := fun y ↦ by
    refine le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ _) ?_
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp hR_top y).exists
    exact (indicator_of_mem (mem_Iic.mpr hN) f).symm.trans_le (le_iSup (fun n ↦ g n y) N)
  have h_eq : ∫⁻ y, f y ∂μ.stieltjesInversion = ∫⁻ y, (⨆ n, g n y) ∂μ.stieltjesInversion :=
    lintegral_congr fun y ↦ (hg_sup y).symm
  refine ⟨?_, ?_⟩
  · rw [h_eq, lintegral_stieltjesInversion_iSup μ hg_meas hg_mono]
    exact iSup_congr fun n ↦ lintegral_indicator measurableSet_Iic f
  · rw [h_eq, lintegral_stieltjesInversion_monotone_conv μ hg_meas hg_mono]

private lemma mem_annular_inv_iff (n : ℕ) (y : ℝ≥0) :
    y⁻¹ ∈ Icc ((n + 1 : ℝ≥0)⁻¹) (n + 1 : ℝ≥0) ↔
      y ∈ Icc ((n + 1 : ℝ≥0)⁻¹) (n + 1 : ℝ≥0) := by
  have hn : (0 : ℝ≥0) < (n + 1 : ℝ≥0) := by positivity
  simp only [mem_Icc]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hypos : 0 < y := pos_iff_ne_zero.mpr hy
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(inv_le_comm₀ hypos hn).mp h2, ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨inv_anti₀ hypos h2, (inv_le_comm₀ hypos hn).mpr h1⟩⟩
    simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hn) h1

private lemma iUnion_annular_eq_Ioi :
    (⋃ n : ℕ, Icc ((n + 1 : ℝ≥0)⁻¹) (n + 1 : ℝ≥0)) = Ioi (0 : ℝ≥0) := by
  ext y
  simp only [mem_iUnion, mem_Icc, mem_Ioi]
  constructor
  · rintro ⟨n, h1, _⟩
    exact lt_of_lt_of_le (inv_pos.mpr (by positivity : (0 : ℝ≥0) < n + 1)) h1
  · intro hy
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge y
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge y⁻¹
    let N := max n₁ n₂
    have h1 : y ≤ (N : ℝ≥0) + 1 :=
      hn₁.trans (by exact_mod_cast (le_max_left n₁ n₂).trans (Nat.le_succ N))
    have h2 : y⁻¹ ≤ (N : ℝ≥0) + 1 :=
      hn₂.trans (by exact_mod_cast (le_max_right n₁ n₂).trans (Nat.le_succ N))
    exact ⟨N, (inv_le_comm₀ hy (by positivity : (0 : ℝ≥0) < N + 1)).mp h2, h1⟩

/-- Self-dual symmetric annular truncation `Icc ((n + 1)⁻¹) (n + 1)` under `stieltjesInversion`. -/
theorem lintegral_stieltjesInversion_annular_truncation (μ : Measure ℝ≥0)
    {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    (∀ n : ℕ, ∀ y : ℝ≥0,
        y⁻¹ ∈ Icc ((n + 1 : ℝ≥0)⁻¹) (n + 1 : ℝ≥0) ↔
          y ∈ Icc ((n + 1 : ℝ≥0)⁻¹) (n + 1 : ℝ≥0)) ∧
      (⋃ n : ℕ, Icc ((n + 1 : ℝ≥0)⁻¹) (n + 1 : ℝ≥0)) = Ioi (0 : ℝ≥0) ∧
      ∫⁻ y, f y ∂μ.stieltjesInversion =
        (⨆ n : ℕ, ∫⁻ y in Icc ((n + 1 : ℝ≥0)⁻¹) (n + 1 : ℝ≥0), f y ∂μ.stieltjesInversion) ∧
      ∫⁻ y, f y ∂μ.stieltjesInversion =
        ⨆ n : ℕ, ∫⁻ x in Icc ((n + 1 : ℝ≥0)⁻¹) (n + 1 : ℝ≥0),
          ((x⁻¹ : ℝ≥0) : ℝ≥0∞) * f x⁻¹ ∂μ := by
  let A : ℕ → Set ℝ≥0 := fun n ↦ Icc ((n + 1 : ℝ≥0)⁻¹) (n + 1 : ℝ≥0)
  let g : ℕ → ℝ≥0 → ℝ≥0∞ := fun n ↦ (A n).indicator f
  have hA_meas : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_Icc
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ hf.indicator (hA_meas n)
  have hA_mono : Monotone A := fun m n hmn ↦
    Icc_subset_Icc (inv_anti₀ (by positivity : (0 : ℝ≥0) < (m : ℝ≥0) + 1) (by gcongr)) (by gcongr)
  have hg_mono : Monotone g := fun _ _ hmn ↦
    indicator_le_indicator_of_subset (hA_mono hmn) (fun _ ↦ bot_le)
  have hg_sup : ∀ y, (⨆ n, g n y) = (Ioi (0 : ℝ≥0)).indicator f y := fun y ↦ by
    by_cases hy : y ∈ Ioi (0 : ℝ≥0)
    · rw [indicator_of_mem hy]
      obtain ⟨N, hN⟩ := mem_iUnion.mp (iUnion_annular_eq_Ioi.symm ▸ hy)
      exact le_antisymm (iSup_le fun n ↦ indicator_le_self _ _ _)
        ((indicator_of_mem hN f).symm.trans_le (le_iSup (fun n ↦ g n y) N))
    · rw [indicator_of_notMem hy]
      have hnot : ∀ n : ℕ, y ∉ A n := fun n hn ↦ hy (iUnion_annular_eq_Ioi ▸ mem_iUnion.mpr ⟨n, hn⟩)
      simp [g, hnot]
  have h_ae : ∀ᵐ y ∂μ.stieltjesInversion, y ∈ Ioi (0 : ℝ≥0) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (Measure.stieltjesInversion_singleton_zero (μ := μ))] with y hy
    exact mem_Ioi.mpr (pos_iff_ne_zero.mpr (notMem_singleton_iff.mp hy))
  have h_res : ∫⁻ y, f y ∂μ.stieltjesInversion =
      ∫⁻ y, (⨆ n, g n y) ∂μ.stieltjesInversion := by
    conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem h_ae,
      ← lintegral_indicator measurableSet_Ioi]
    exact lintegral_congr fun y ↦ (hg_sup y).symm
  refine ⟨mem_annular_inv_iff, iUnion_annular_eq_Ioi, ?_, ?_⟩
  · rw [h_res, lintegral_stieltjesInversion_iSup μ hg_meas hg_mono]
    exact iSup_congr fun n ↦ lintegral_indicator (hA_meas n) f
  · rw [h_res, lintegral_stieltjesInversion_monotone_conv μ hg_meas hg_mono]
    refine iSup_congr fun n ↦ ?_
    rw [← lintegral_indicator (hA_meas n)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A n
    · have hxinv : x⁻¹ ∈ A n := (mem_annular_inv_iff n x).mpr hx
      simp [g, hx, hxinv]
    · have hxinv : x⁻¹ ∉ A n := fun h ↦ hx ((mem_annular_inv_iff n x).mp h)
      simp [g, hx, hxinv]

private lemma iSup_natCast_ennreal : (⨆ n : ℕ, (n : ℝ≥0∞)) = ⊤ := by
  by_contra hne
  let M : ℝ≥0∞ := ⨆ n : ℕ, (n : ℝ≥0∞)
  change M ≠ ⊤ at hne
  obtain ⟨n, hn⟩ := exists_nat_gt M.toReal
  have hlt : M < (n : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hn)).mpr hn
  exact not_lt_of_ge (le_iSup (fun k : ℕ ↦ (k : ℝ≥0∞)) n) hlt

/-- Vertical level truncation `min (g y) (n : ℝ≥0∞)` under `stieltjesInversion`. -/
theorem lintegral_stieltjesInversion_level_truncation (μ : Measure ℝ≥0)
    {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂μ.stieltjesInversion =
        (⨆ n : ℕ, ∫⁻ y, min (g y) (n : ℝ≥0∞) ∂μ.stieltjesInversion) ∧
      ∫⁻ y, g y ∂μ.stieltjesInversion =
        ⨆ n : ℕ, ∫⁻ x, ((x⁻¹ : ℝ≥0) : ℝ≥0∞) * min (g x⁻¹) (n : ℝ≥0∞) ∂μ := by
  let gn : ℕ → ℝ≥0 → ℝ≥0∞ := fun n y ↦ min (g y) (n : ℝ≥0∞)
  have hgn_meas : ∀ n, Measurable (gn n) := fun _ ↦ hg.min measurable_const
  have hgn_mono : Monotone gn := fun _ _ hmn _ ↦ min_le_min_left _ (Nat.cast_le.mpr hmn)
  have hgn_sup : ∀ y, (⨆ n : ℕ, gn n y) = g y := fun y ↦ by
    refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
    rcases eq_or_ne (g y) ⊤ with htop | hne
    · rw [htop]
      have heq : ∀ n : ℕ, gn n y = (n : ℝ≥0∞) := fun n ↦ by simp [gn, htop]
      simp_rw [heq]
      exact le_of_eq iSup_natCast_ennreal.symm
    · obtain ⟨n, hn⟩ := exists_nat_ge (g y).toReal
      have hle : g y ≤ (n : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hn
      exact (min_eq_left hle) ▸ le_iSup (fun k : ℕ ↦ gn k y) n
  have h_eq : ∫⁻ y, g y ∂μ.stieltjesInversion = ∫⁻ y, (⨆ n, gn n y) ∂μ.stieltjesInversion :=
    lintegral_congr fun y ↦ (hgn_sup y).symm
  exact ⟨h_eq ▸ lintegral_stieltjesInversion_iSup μ hgn_meas hgn_mono,
    h_eq ▸ lintegral_stieltjesInversion_monotone_conv μ hgn_meas hgn_mono⟩

end InversionConvergence

/-! ### 5. Dirac Point-Mass Witness and Concrete Non-Vacuity Evaluation -/

section DiracWitness

/-- Symbolic Dirac point-mass witness connecting `TauCeti.RepresentsStieltjes`,
`MeasureTheory.Measure.stieltjesInversion`, `∫⁻`, and `DaniellIntegral.upperElemIntegral`. -/
theorem diracPointMass_stieltjes_witness (c a t₀ : ℝ≥0) (ht₀ : 0 < t₀) :
    let μ : Measure ℝ≥0 := (a : ℝ≥0∞) • Measure.dirac t₀
    TauCeti.RepresentsStieltjes μ 0 c (fun x : ℝ ↦ (c : ℝ) + (a : ℝ) / (x + (t₀ : ℝ))) ∧
      μ.stieltjesInversion = ((a : ℝ≥0∞) * (t₀⁻¹ : ℝ≥0∞)) • Measure.dirac t₀⁻¹ ∧
      ∫⁻ x, ennrealStieltjesWeight x ∂μ = (a : ℝ≥0∞) * (1 + (t₀ : ℝ≥0∞))⁻¹ ∧
      (bochnerDaniellIntegral μ).upperElemIntegral
          (fun x : ℝ≥0 ↦ (ennrealStieltjesWeight x : EReal)) =
        (((a : ℝ≥0∞) * (1 + (t₀ : ℝ≥0∞))⁻¹ : ℝ≥0∞) : EReal) := by
  intro μ
  have hμ_zero : μ {0} = 0 := by simp [μ, ht₀.ne']
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hμ_int : Integrable TauCeti.stieltjesWeight μ := TauCeti.integrable_stieltjesWeight μ
  have hrep : TauCeti.RepresentsStieltjes μ 0 c
      (fun x : ℝ ↦ (c : ℝ) + (a : ℝ) / (x + (t₀ : ℝ))) := by
    refine TauCeti.representsStieltjes_iff.mpr ⟨hμ_zero, hμ_int, fun x hx ↦ ?_⟩
    have hsm : ∫ y : ℝ≥0, (x + (y : ℝ))⁻¹ ∂μ = (a : ℝ) * (x + (t₀ : ℝ))⁻¹ := by
      rw [integral_smul_measure, integral_dirac' _ t₀ (by fun_prop)]
      simp [ENNReal.coe_toReal]
    rw [hsm, NNReal.coe_zero, zero_div, zero_add, div_eq_mul_inv]
  have hinv : μ.stieltjesInversion = ((a : ℝ≥0∞) * (t₀⁻¹ : ℝ≥0∞)) • Measure.dirac t₀⁻¹ := by
    refine Measure.ext fun s hs ↦ ?_
    rw [← lintegral_indicator_one hs,
      Measure.lintegral_stieltjesInversion _ (measurable_one.indicator hs),
      lintegral_smul_measure, lintegral_dirac' t₀ (by fun_prop),
      ← lintegral_indicator_one hs, lintegral_smul_measure,
      lintegral_dirac' t₀⁻¹ (measurable_one.indicator hs)]
    simp only [smul_eq_mul]
    rw [← mul_assoc, ENNReal.coe_inv ht₀.ne']
  have hlint : ∫⁻ x, ennrealStieltjesWeight x ∂μ = (a : ℝ≥0∞) * (1 + (t₀ : ℝ≥0∞))⁻¹ := by
    rw [lintegral_smul_measure, lintegral_dirac' t₀ measurable_ennrealStieltjesWeight,
      smul_eq_mul, ennrealStieltjesWeight_apply]
  have hupp : (bochnerDaniellIntegral μ).upperElemIntegral
      (fun x : ℝ≥0 ↦ (ennrealStieltjesWeight x : EReal)) =
        (((a : ℝ≥0∞) * (1 + (t₀ : ℝ≥0∞))⁻¹ : ℝ≥0∞) : EReal) := by
    rw [(stieltjesWeight_monotoneApprox_isUpperFunction μ hμ_int).2.2.1, hlint]
  exact ⟨hrep, hinv, hlint, hupp⟩

/-- Concrete unconditional 0-hypothesis witness at `c = 3`, `a = 5`, `t₀ = 2`. -/
theorem diracPointMass_concrete_witness :
    let μ : Measure ℝ≥0 := (5 : ℝ≥0∞) • Measure.dirac (2 : ℝ≥0)
    TauCeti.RepresentsStieltjes μ 0 3 (fun x : ℝ ↦ (3 : ℝ) + (5 : ℝ) / (x + (2 : ℝ))) ∧
      μ.stieltjesInversion =
        ((5 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) • Measure.dirac (2⁻¹ : ℝ≥0) ∧
      ∫⁻ x, ennrealStieltjesWeight x ∂μ = ENNReal.ofReal (5 / 3) ∧
      (bochnerDaniellIntegral μ).upperElemIntegral
          (fun x : ℝ≥0 ↦ (ennrealStieltjesWeight x : EReal)) =
        ((5 / 3 : ℝ) : EReal) := by
  intro μ
  have hμ_eq : μ = (((5 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (2 : ℝ≥0)) := rfl
  obtain ⟨hrep, hinv, hlint, hupp⟩ :=
    diracPointMass_stieltjes_witness (3 : ℝ≥0) (5 : ℝ≥0) (2 : ℝ≥0) (by norm_num)
  have hval : ((5 : ℝ≥0∞) * (1 + ((2 : ℝ≥0) : ℝ≥0∞))⁻¹) = ENNReal.ofReal (5 / 3) := by
    have h1 : (1 + ((2 : ℝ≥0) : ℝ≥0∞)) = ENNReal.ofReal 3 := by norm_num
    rw [h1, div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hrep' : TauCeti.RepresentsStieltjes μ 0 3
      (fun x : ℝ ↦ (3 : ℝ) + (5 : ℝ) / (x + (2 : ℝ))) := by
    rw [hμ_eq]; simpa using hrep
  have hinv' : μ.stieltjesInversion =
      ((5 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞)) • Measure.dirac (2⁻¹ : ℝ≥0) := by
    rw [hμ_eq, hinv, ENNReal.coe_inv (by norm_num)]; norm_num
  have hlint' : ∫⁻ x, ennrealStieltjesWeight x ∂μ = ENNReal.ofReal (5 / 3) := by
    rw [hμ_eq, hlint]; simpa using hval
  have hupp' : (bochnerDaniellIntegral μ).upperElemIntegral
      (fun x : ℝ≥0 ↦ (ennrealStieltjesWeight x : EReal)) = ((5 / 3 : ℝ) : EReal) := by
    rw [hμ_eq, hupp]
    have hval' : ((((5 : ℝ≥0) : ℝ≥0∞) * (1 + ((2 : ℝ≥0) : ℝ≥0∞))⁻¹ : ℝ≥0∞)) =
        ENNReal.ofReal (5 / 3) := by simpa using hval
    rw [hval', EReal.coe_ennreal_ofReal, max_eq_left (by norm_num)]
  exact ⟨hrep', hinv', hlint', hupp'⟩

end DiracWitness

end Analysis.StieltjesDaniellInterop

end
