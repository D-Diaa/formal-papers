/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Renewal.Lattice.Basic

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Exponential.Support
import TauCeti.Probability.Distributions.Tilted

/-!
# Non-Lattice Measures and Cramér–Esscher Tilting

When a renewal equation is defective with survival weight `p ∈ (0, 1)`, exponential Esscher tilting
at the unique positive Cramér root `κ(μ, p) > 0` satisfying `∫ exp (κ * x) ∂μ = 1 / p` converts the
defective law `p • μ` into a proper probability measure `esscherTilt μ p` with the same topological
support (preserving the non-lattice property) and reduces defective renewal equations to Feller's
key renewal theorem. All results in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Probability.Renewal.IsNonLattice`: predicate stating that the topological support of a
  Borel measure on `ℝ` generates a dense additive subgroup of `ℝ`.
* `PaperLib.Probability.Renewal.laplaceExpGen`: two-sided exponential generating integral
  `L_μ(κ) = ∫ x, exp (κ * x) ∂μ`.
* `PaperLib.Probability.Renewal.laplaceFirstMoment`: exponentially weighted first moment
  `M_μ(κ) = ∫ x, x * exp (κ * x) ∂μ`.
* `PaperLib.Probability.Renewal.cramerExponent`: positive Cramér root
  `κ(μ, p) = sInf {κ > 0 | L_μ(κ) = 1 / p}`.
* `PaperLib.Probability.Renewal.esscherTilt`: Esscher-tilted measure with density
  `x ↦ p * exp (κ(μ, p) * x)` with respect to `μ`.
* `PaperLib.Probability.Renewal.esscherTiltedMean`: mean `∫ x, x ∂(esscherTilt μ p)` of the
  Esscher-tilted measure.

## Main results

* `PaperLib.Probability.Renewal.isNonLattice_map_coe_iff`: equivalence with `¬ F.IsLattice` for
  Borel measures `F` on `ℝ≥0`.
* `PaperLib.Probability.Renewal.isNonLattice_smul_dirac_add_iff`,
  `PaperLib.Probability.Renewal.isNonLattice_expMeasure`: irrationality criterion for two-point
  atomic combinations and non-lattice property of positive-rate exponential laws.
* `PaperLib.Probability.Renewal.continuous_laplaceExpGen_of_support_subset_Icc`,
  `PaperLib.Probability.Renewal.strictMono_laplaceExpGen`,
  `PaperLib.Probability.Renewal.tendsto_laplaceExpGen_atTop`,
  `PaperLib.Probability.Renewal.existsUnique_pos_laplaceExpGen_eq`: continuity, strict
  monotonicity, divergence at `+∞`, and existence and uniqueness of the positive Cramér root on
  `[0, Q]`.
* `PaperLib.Probability.Renewal.support_esscherTilt_of_pos`,
  `PaperLib.Probability.Renewal.IsNonLattice.esscherTilt`,
  `PaperLib.Probability.Renewal.esscherTilt_eq_tilted`,
  `PaperLib.Probability.Renewal.isProbabilityMeasure_esscherTilt`,
  `PaperLib.Probability.Renewal.esscherTiltedMean_mem_Ioc`: support invariance, non-lattice
  preservation, identification with `MeasureTheory.Measure.tilted`, probability normalization, and
  tilted-mean bounds.
* `PaperLib.Probability.Renewal.laplaceExpGen_map_log`,
  `PaperLib.Probability.Renewal.laplaceFirstMoment_map_log`,
  `PaperLib.Probability.Renewal.existsUnique_pos_integral_rpow_eq`,
  `PaperLib.Probability.Renewal.integral_rpow_cramerExponent_map_log`,
  `PaperLib.Probability.Renewal.integral_rpow_mul_log_cramerExponent_map_log_pos`,
  `PaperLib.Probability.Renewal.integral_rpow_mul_log_cramerExponent_map_log_le`: logarithmic
  pushforward and Mellin–Cramér `rpow` root identities and moment bounds on `[q, Q]`.
* `PaperLib.Probability.Renewal.laplaceExpGen_expMeasure`,
  `PaperLib.Probability.Renewal.cramerExponent_expMeasure`,
  `PaperLib.Probability.Renewal.esscherTilt_expMeasure`,
  `PaperLib.Probability.Renewal.esscherTiltedMean_expMeasure`: exact closed-form evaluations for
  `ProbabilityTheory.expMeasure r`.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications, Vol. II*, 2nd ed.,
  John Wiley & Sons (1971), Chapter XI.
* S. Asmussen, *Applied Probability and Queues*, 2nd ed., Springer (2003), doi:10.1007/b97236.
* S. Asmussen & H. Albrecher, *Ruin Probabilities*, 2nd ed., World Scientific (2010),
  doi:10.1142/7431.
* P. Embrechts & N. Veraverbeke, "Estimates for the probability of ruin with special emphasis on
  the possibility of large claims", *Insurance Math. Econom.* **1**(1) (1982), 55–72,
  doi:10.1016/0167-6687(82)90021-x.

## Tags

renewal theory, non-lattice measure, Cramér exponent, Esscher tilting, exponential tilt
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace PaperLib.Probability.Renewal

/-! ### Non-lattice Borel measures and Cramér–Esscher parameters -/

/-- A Borel measure `μ` on `ℝ` is *non-lattice* if the additive subgroup of `ℝ` generated by its
topological support is dense in `ℝ`. -/
def IsNonLattice (μ : Measure ℝ) : Prop :=
  Dense (AddSubgroup.closure μ.support : Set ℝ)

/-- Characterization of `PaperLib.Probability.Renewal.IsNonLattice`. -/
@[simp, grind =]
theorem isNonLattice_iff {μ : Measure ℝ} :
    IsNonLattice μ ↔ Dense (AddSubgroup.closure μ.support : Set ℝ) :=
  Iff.rfl

/-- The two-sided exponential generating integral `L_μ(κ) = ∫ x, exp (κ * x) ∂μ` of a Borel measure
`μ` on `ℝ` at real parameter `κ`. By Mathlib's Bochner integral convention, this evaluates to `0`
outside the domain of integrability. -/
def laplaceExpGen (μ : Measure ℝ) (κ : ℝ) : ℝ :=
  ∫ x, Real.exp (κ * x) ∂μ

/-- Definitional expansion of `PaperLib.Probability.Renewal.laplaceExpGen`. -/
theorem laplaceExpGen_def (μ : Measure ℝ) :
    laplaceExpGen μ = fun κ ↦ ∫ x, Real.exp (κ * x) ∂μ :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.Probability.Renewal.laplaceExpGen`. -/
@[simp, grind =]
theorem laplaceExpGen_apply (μ : Measure ℝ) (κ : ℝ) :
    laplaceExpGen μ κ = ∫ x, Real.exp (κ * x) ∂μ :=
  (rfl)

/-- The exponentially weighted first moment `M_μ(κ) = ∫ x, x * exp (κ * x) ∂μ` of a Borel measure
`μ` on `ℝ` at real parameter `κ`. -/
def laplaceFirstMoment (μ : Measure ℝ) (κ : ℝ) : ℝ :=
  ∫ x, x * Real.exp (κ * x) ∂μ

/-- Definitional expansion of `PaperLib.Probability.Renewal.laplaceFirstMoment`. -/
theorem laplaceFirstMoment_def (μ : Measure ℝ) :
    laplaceFirstMoment μ = fun κ ↦ ∫ x, x * Real.exp (κ * x) ∂μ :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.Probability.Renewal.laplaceFirstMoment`. -/
@[simp, grind =]
theorem laplaceFirstMoment_apply (μ : Measure ℝ) (κ : ℝ) :
    laplaceFirstMoment μ κ = ∫ x, x * Real.exp (κ * x) ∂μ :=
  (rfl)

/-- The *Cramér exponent* `κ(μ, p) = inf {κ > 0 | L_μ(κ) = 1 / p}` of a Borel measure `μ` on `ℝ`
at survival parameter `p`. -/
def cramerExponent (μ : Measure ℝ) (p : ℝ) : ℝ :=
  sInf {κ : ℝ | 0 < κ ∧ laplaceExpGen μ κ = 1 / p}

/-- Definitional expansion of `PaperLib.Probability.Renewal.cramerExponent`. -/
theorem cramerExponent_def (μ : Measure ℝ) (p : ℝ) :
    cramerExponent μ p = sInf {κ : ℝ | 0 < κ ∧ laplaceExpGen μ κ = 1 / p} :=
  (rfl)

/-- The *Esscher-tilted measure* `μ^\sharp` of `μ` at survival weight `p`, defined as the measure
with density `x ↦ p * exp (κ(μ, p) * x)` with respect to `μ`. -/
def esscherTilt (μ : Measure ℝ) (p : ℝ) : Measure ℝ :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (p * Real.exp (cramerExponent μ p * x)))

/-- Definitional expansion of `PaperLib.Probability.Renewal.esscherTilt`. -/
theorem esscherTilt_def (μ : Measure ℝ) (p : ℝ) :
    esscherTilt μ p =
      μ.withDensity (fun x ↦ ENNReal.ofReal (p * Real.exp (cramerExponent μ p * x))) :=
  (rfl)

/-- Evaluation of `PaperLib.Probability.Renewal.esscherTilt` on a measurable set `s ⊆ ℝ`. -/
@[simp]
theorem esscherTilt_apply (μ : Measure ℝ) (p : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    esscherTilt μ p s =
      ∫⁻ x in s, ENNReal.ofReal (p * Real.exp (cramerExponent μ p * x)) ∂μ := by
  rw [esscherTilt_def, withDensity_apply _ hs]

/-- The *Esscher-tilted mean* `m^\sharp(μ, p) = ∫ x, x ∂(esscherTilt μ p)` of `μ` at parameter
`p`. -/
def esscherTiltedMean (μ : Measure ℝ) (p : ℝ) : ℝ :=
  ∫ x, x ∂(esscherTilt μ p)

/-- Definitional expansion of `PaperLib.Probability.Renewal.esscherTiltedMean`. -/
theorem esscherTiltedMean_def (μ : Measure ℝ) (p : ℝ) :
    esscherTiltedMean μ p = ∫ x, x ∂(esscherTilt μ p) :=
  (rfl)

/-! ### Part (a): Non-lattice equivalence and characterizations -/

/-- For any Borel measure `F` on `ℝ≥0`, its pushforward to `ℝ` is non-lattice if and only if `F`
is not concentrated on any unshifted lattice `a ℕ` (`a > 0`). -/
theorem isNonLattice_map_coe_iff (F : Measure ℝ≥0) :
    IsNonLattice (F.map ((↑) : ℝ≥0 → ℝ)) ↔ ¬ F.IsLattice := by
  rw [isNonLattice_iff, Measure.dense_addSubgroupClosure_support_map_coe_iff]

/-- The zero measure on `ℝ` is not non-lattice. -/
theorem not_isNonLattice_zero : ¬ IsNonLattice (0 : Measure ℝ) := by
  rw [isNonLattice_iff, Measure.support_zero, AddSubgroup.closure_empty, AddSubgroup.coe_bot]
  intro hd
  obtain ⟨x, hx, hx1, _⟩ := hd.exists_between (zero_lt_one' ℝ)
  rw [mem_singleton_iff] at hx
  exact hx1.ne' hx

/-- No Dirac point mass `δ_a` on `ℝ` is non-lattice. -/
theorem not_isNonLattice_dirac (a : ℝ) : ¬ IsNonLattice (Measure.dirac a) := by
  rw [isNonLattice_iff, Measure.support_dirac, closure_singleton,
    ← AddSubgroup.zmultiples_eq_closure]
  intro hd
  apply not_denseRange_zsmul (a := a)
  simpa [DenseRange, AddSubgroup.coe_zmultiples] using hd

/-- A positive linear combination `c₁ • δ_a + c₂ • δ_b` of two Dirac point masses on `ℝ` is
non-lattice if and only if the ratio `a / b` is irrational. -/
theorem isNonLattice_smul_dirac_add_iff {c₁ c₂ : ℝ≥0∞} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (a b : ℝ) :
    IsNonLattice (c₁ • Measure.dirac a + c₂ • Measure.dirac b) ↔ Irrational (a / b) := by
  have hsupp : (c₁ • Measure.dirac a + c₂ • Measure.dirac b).support = {a, b} := by
    rw [Measure.support_add, Measure.support_smul_measure _ _ hc₁,
      Measure.support_smul_measure _ _ hc₂, Measure.support_dirac, Measure.support_dirac,
      closure_singleton, closure_singleton]
    rfl
  rw [isNonLattice_iff, hsupp, dense_addSubgroupClosure_pair_iff]

/-- Every positive-rate exponential measure `expMeasure r` (`r > 0`) is non-lattice on `ℝ`. -/
theorem isNonLattice_expMeasure {r : ℝ} (hr : 0 < r) : IsNonLattice (expMeasure r) := by
  rw [isNonLattice_iff, TauCeti.Probability.support_expMeasure hr]
  intro x
  rw [mem_closure_iff]
  intro U hU hxU
  refine ⟨x, hxU, ?_⟩
  rcases le_or_gt 0 x with hx | hx
  · exact AddSubgroup.subset_closure (mem_Ici.2 hx)
  · simpa using AddSubgroup.neg_mem _
      (AddSubgroup.subset_closure (mem_Ici.2 (neg_nonneg.2 hx.le)))

/-! ### Part (b): Laplace generating function, Cramér root, and Esscher tilting on `[0, Q]` -/

private lemma integrable_exp_mul_of_support_subset_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hsupp : μ.support ⊆ Icc a b) (κ : ℝ) :
    Integrable (fun x ↦ Real.exp (κ * x)) μ :=
  ProbabilityTheory.integrable_exp_mul_of_mem_Icc aemeasurable_id
    (mem_of_superset μ.support_mem_ae hsupp)

/-- Every exponentially weighted first-moment integrand `x ↦ x * exp (κ * x)` is integrable against
a finite Borel measure on `ℝ` with bounded topological support. -/
theorem integrable_mul_exp_mul_of_support_subset_Icc {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hsupp : μ.support ⊆ Icc a b) (κ : ℝ) :
    Integrable (fun x ↦ x * Real.exp (κ * x)) μ := by
  refine Integrable.of_bound (by fun_prop)
      (max |a| |b| * max (Real.exp (κ * a)) (Real.exp (κ * b))) ?_
  filter_upwards [mem_of_superset μ.support_mem_ae hsupp] with x ⟨hax, hxb⟩
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul (abs_le_max_abs_abs hax hxb) ?_ (Real.exp_pos _).le (by positivity)
  rcases le_or_gt 0 κ with hκ | hκ
  · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxb hκ)).trans (le_max_right _ _)
  · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hax hκ.le)).trans (le_max_left _ _)

/-- Bridge between `PaperLib.Probability.Renewal.laplaceExpGen` and `ProbabilityTheory.mgf id`. -/
theorem laplaceExpGen_eq_mgf_id (μ : Measure ℝ) :
    laplaceExpGen μ = mgf id μ := by
  ext κ
  simp [mgf]

/-- For any finite Borel measure `μ` on `ℝ` with compactly bounded support `μ.support ⊆ [a, b]`,
its exponential generating function `laplaceExpGen μ` is continuous on `ℝ`. -/
theorem continuous_laplaceExpGen_of_support_subset_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hsupp : μ.support ⊆ Icc a b) :
    Continuous (laplaceExpGen μ) := by
  rw [laplaceExpGen_eq_mgf_id]
  exact continuous_mgf fun κ ↦ integrable_exp_mul_of_support_subset_Icc hsupp κ

/-- At `κ = 0`, `laplaceExpGen μ 0 = 1` for every probability measure `μ` on `ℝ`. -/
theorem laplaceExpGen_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    laplaceExpGen μ 0 = 1 := by
  rw [laplaceExpGen_eq_mgf_id]
  exact mgf_zero

/-- For a finite Borel measure `μ` on `ℝ` supported in `[0, Q]` with `μ (Ioi 0) > 0`, the Laplace
generating function `laplaceExpGen μ` is strictly increasing on `ℝ`. -/
theorem strictMono_laplaceExpGen {μ : Measure ℝ} [IsFiniteMeasure μ] {Q : ℝ}
    (hsupp : μ.support ⊆ Icc 0 Q) (hpos : 0 < μ (Ioi 0)) :
    StrictMono (laplaceExpGen μ) := by
  intro κ₁ κ₂ hκ
  have h1 := integrable_exp_mul_of_support_subset_Icc hsupp κ₁
  have h2 := integrable_exp_mul_of_support_subset_Icc hsupp κ₂
  have hdiff_nonneg : 0 ≤ᵐ[μ] fun x ↦ Real.exp (κ₂ * x) - Real.exp (κ₁ * x) := by
    filter_upwards [mem_of_superset μ.support_mem_ae hsupp] with x ⟨hx0, _⟩
    exact sub_nonneg.2 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hκ.le hx0))
  have hdiff_pos : 0 < ∫ x, (Real.exp (κ₂ * x) - Real.exp (κ₁ * x)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae hdiff_nonneg (h2.sub h1)]
    refine hpos.trans_le (measure_mono fun x hx ↦ ?_)
    simp only [Function.mem_support, ne_eq, sub_eq_zero]
    exact (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hκ hx)).ne'
  rw [laplaceExpGen_apply, laplaceExpGen_apply]
  rw [integral_sub h2 h1] at hdiff_pos
  linarith

/-- For a finite Borel measure `μ` on `ℝ` supported in `[0, Q]` with `μ (Ioi 0) > 0`, the Laplace
generating function `laplaceExpGen μ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_laplaceExpGen_Ici {μ : Measure ℝ} [IsFiniteMeasure μ] {Q : ℝ}
    (hsupp : μ.support ⊆ Icc 0 Q) (hpos : 0 < μ (Ioi 0)) :
    StrictMonoOn (laplaceExpGen μ) (Ici 0) :=
  (strictMono_laplaceExpGen hsupp hpos).strictMonoOn _

private lemma exists_Ici_measure_pos {μ : Measure ℝ} (hpos : 0 < μ (Ioi 0)) :
    ∃ a : ℝ, 0 < a ∧ 0 < μ (Ici a) := by
  have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ici ((n + 1 : ℝ)⁻¹) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ici]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x⁻¹
      refine ⟨n, ?_⟩
      have hn1 : x⁻¹ < (n : ℝ) + 1 := hn.trans (lt_add_one _)
      exact ((inv_lt_comm₀ hx (by positivity)).mp hn1).le
    · rintro ⟨_, hn⟩
      exact lt_of_lt_of_le (by positivity) hn
  have hne : μ (⋃ n : ℕ, Ici ((n + 1 : ℝ)⁻¹)) ≠ 0 := by
    rw [← hunion]
    exact hpos.ne'
  have hex : ∃ n : ℕ, μ (Ici ((n + 1 : ℝ)⁻¹)) ≠ 0 := by
    by_contra! hall
    exact hne (measure_iUnion_null_iff.2 hall)
  obtain ⟨n, hn⟩ := hex
  exact ⟨(n + 1 : ℝ)⁻¹, by positivity, pos_iff_ne_zero.2 hn⟩

/-- For a finite Borel measure `μ` on `ℝ` supported in `[0, Q]` with `μ (Ioi 0) > 0`,
`lim_{κ → ∞} L_μ(κ) = ∞`. -/
theorem tendsto_laplaceExpGen_atTop {μ : Measure ℝ} [IsFiniteMeasure μ] {Q : ℝ}
    (hsupp : μ.support ⊆ Icc 0 Q) (hpos : 0 < μ (Ioi 0)) :
    Tendsto (laplaceExpGen μ) atTop atTop := by
  obtain ⟨a, ha, hμa⟩ := exists_Ici_measure_pos hpos
  have hμa_real : 0 < μ.real (Ici a) :=
    ENNReal.toReal_pos hμa.ne' (measure_ne_top μ (Ici a))
  refine tendsto_atTop_mono' atTop
    (f₁ := fun κ : ℝ ↦ μ.real (Ici a) * Real.exp (κ * a)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with κ hκ
    have hint := integrable_exp_mul_of_support_subset_Icc hsupp κ
    have hle1 : ∫ x in Ici a, Real.exp (κ * a) ∂μ ≤ ∫ x in Ici a, Real.exp (κ * x) ∂μ := by
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hint.integrableOn
        measurableSet_Ici fun x hx ↦ ?_
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hκ)
    have hle2 : ∫ x in Ici a, Real.exp (κ * x) ∂μ ≤ ∫ x, Real.exp (κ * x) ∂μ :=
      setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    simpa [laplaceExpGen_apply, setIntegral_const, smul_eq_mul] using hle1.trans hle2
  · exact Tendsto.const_mul_atTop hμa_real
      (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const ha))

/-- Under a finite Borel measure `μ` supported in `[0, Q]` with `μ (Ioi 0) > 0`, the exponentially
weighted first moment `M_μ(κ)` is strictly positive for every `κ ∈ ℝ`. -/
theorem laplaceFirstMoment_pos {μ : Measure ℝ} [IsFiniteMeasure μ] {Q : ℝ}
    (hsupp : μ.support ⊆ Icc 0 Q) (hpos : 0 < μ (Ioi 0)) (κ : ℝ) :
    0 < laplaceFirstMoment μ κ := by
  have hint := integrable_mul_exp_mul_of_support_subset_Icc hsupp κ
  have hnonneg : 0 ≤ᵐ[μ] fun x ↦ x * Real.exp (κ * x) := by
    filter_upwards [mem_of_superset μ.support_mem_ae hsupp] with x ⟨hx0, _⟩
    exact mul_nonneg hx0 (Real.exp_pos _).le
  rw [laplaceFirstMoment_apply, integral_pos_iff_support_of_nonneg_ae hnonneg hint]
  refine hpos.trans_le (measure_mono fun x hx ↦ ?_)
  simp only [Function.mem_support, ne_eq]
  exact (mul_pos hx (Real.exp_pos _)).ne'

/-- For any measure `μ` on `ℝ` and any `p > 0`, weighting by the everywhere strictly positive
continuous Esscher density preserves topological support. -/
@[simp]
theorem support_esscherTilt_of_pos (μ : Measure ℝ) {p : ℝ} (hp : 0 < p) :
    (esscherTilt μ p).support = μ.support := by
  rw [esscherTilt_def]
  refine Measure.support_withDensity_eq (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  exact (ENNReal.ofReal_pos.2 (mul_pos hp (Real.exp_pos _))).ne'

/-- For any non-lattice Borel measure `μ` on `ℝ` and any `p > 0`, the Esscher-tilted measure
`esscherTilt μ p` is non-lattice. -/
theorem IsNonLattice.esscherTilt {μ : Measure ℝ} (hμ : IsNonLattice μ) {p : ℝ} (hp : 0 < p) :
    IsNonLattice (esscherTilt μ p) := by
  rwa [isNonLattice_iff, support_esscherTilt_of_pos μ hp, ← isNonLattice_iff]

/-- Whenever `laplaceExpGen μ (cramerExponent μ p) = 1 / p`, the Esscher-tilted measure
`esscherTilt μ p` coincides with Mathlib's normalized exponential tilt
`μ.tilted (cramerExponent μ p * ·)`. -/
theorem esscherTilt_eq_tilted_of_laplaceExpGen_eq {μ : Measure ℝ} {p : ℝ}
    (heq : laplaceExpGen μ (cramerExponent μ p) = 1 / p) :
    esscherTilt μ p = μ.tilted (cramerExponent μ p * ·) := by
  rw [esscherTilt_def, Measure.tilted]
  congr with x
  have hZ : ∫ y, Real.exp (cramerExponent μ p * y) ∂μ = 1 / p := heq
  rw [hZ, div_eq_mul_inv, one_div, inv_inv, mul_comm]

section BoundedNonnegProbability

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {Q p : ℝ}

/-- Existence and uniqueness of the positive Cramér root: for a probability measure `μ` supported
in `[0, Q]` with `μ (Ioi 0) > 0` and survival weight `p ∈ (0, 1)`, there exists a unique `κ > 0`
satisfying `laplaceExpGen μ κ = 1 / p`. -/
theorem existsUnique_pos_laplaceExpGen_eq (hsupp : μ.support ⊆ Icc 0 Q)
    (hpos : 0 < μ (Ioi 0)) (hp : p ∈ Ioo 0 1) :
    ∃! κ : ℝ, 0 < κ ∧ laplaceExpGen μ κ = 1 / p := by
  have h1p : 1 < 1 / p := one_lt_one_div hp.1 hp.2
  have hcont := continuous_laplaceExpGen_of_support_subset_Icc hsupp
  have hmono := strictMono_laplaceExpGen hsupp hpos
  have htend := tendsto_laplaceExpGen_atTop hsupp hpos
  obtain ⟨B, hB0, hLB⟩ : ∃ B : ℝ, 0 ≤ B ∧ 1 / p ≤ laplaceExpGen μ B := by
    obtain ⟨B, hB⟩ := ((tendsto_atTop.1 htend (1 / p)).and (eventually_ge_atTop 0)).exists
    exact ⟨B, hB.2, hB.1⟩
  have hivt : 1 / p ∈ Icc (laplaceExpGen μ 0) (laplaceExpGen μ B) := by
    rw [laplaceExpGen_zero]
    exact ⟨h1p.le, hLB⟩
  obtain ⟨κ, hκIcc, hκeq⟩ := intermediate_value_Icc hB0 hcont.continuousOn hivt
  have hκpos : 0 < κ := by
    rcases eq_or_lt_of_le hκIcc.1 with rfl | hlt
    · rw [laplaceExpGen_zero] at hκeq
      linarith
    · exact hlt
  refine ⟨κ, ⟨hκpos, hκeq⟩, fun κ' ⟨_, hκ'eq⟩ ↦ hmono.injective (hκ'eq.trans hκeq.symm)⟩

/-- If `κ > 0` solves `laplaceExpGen μ κ = 1 / p` under a probability measure `μ` supported in
`[0, Q]` with `μ (Ioi 0) > 0`, then `cramerExponent μ p = κ`. -/
theorem cramerExponent_eq_of_laplaceExpGen_eq (hsupp : μ.support ⊆ Icc 0 Q)
    (hpos : 0 < μ (Ioi 0)) {κ : ℝ} (hκ : 0 < κ) (heq : laplaceExpGen μ κ = 1 / p) :
    cramerExponent μ p = κ := by
  have hmono := strictMono_laplaceExpGen hsupp hpos
  have hset : {t : ℝ | 0 < t ∧ laplaceExpGen μ t = 1 / p} = {κ} := by
    ext t
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨_, ht⟩ ↦ hmono.injective (ht.trans heq.symm), fun h ↦ h ▸ ⟨hκ, heq⟩⟩
  rw [cramerExponent_def, hset, csInf_singleton]

/-- For a probability measure `μ` supported in `[0, Q]` with `μ (Ioi 0) > 0` and `p ∈ (0, 1)`,
the Cramér exponent `cramerExponent μ p` is strictly positive. -/
theorem cramerExponent_pos (hsupp : μ.support ⊆ Icc 0 Q)
    (hpos : 0 < μ (Ioi 0)) (hp : p ∈ Ioo 0 1) :
    0 < cramerExponent μ p := by
  obtain ⟨κ, ⟨hκpos, hκeq⟩, -⟩ := existsUnique_pos_laplaceExpGen_eq hsupp hpos hp
  rwa [cramerExponent_eq_of_laplaceExpGen_eq hsupp hpos hκpos hκeq]

/-- For a probability measure `μ` supported in `[0, Q]` with `μ (Ioi 0) > 0` and `p ∈ (0, 1)`,
the Cramér exponent satisfies the Cramér root equation
`laplaceExpGen μ (cramerExponent μ p) = 1 / p`. -/
theorem laplaceExpGen_cramerExponent (hsupp : μ.support ⊆ Icc 0 Q)
    (hpos : 0 < μ (Ioi 0)) (hp : p ∈ Ioo 0 1) :
    laplaceExpGen μ (cramerExponent μ p) = 1 / p := by
  obtain ⟨κ, ⟨hκpos, hκeq⟩, -⟩ := existsUnique_pos_laplaceExpGen_eq hsupp hpos hp
  rwa [cramerExponent_eq_of_laplaceExpGen_eq hsupp hpos hκpos hκeq]

/-- Under a probability measure `μ` supported in `[0, Q]` with `μ (Ioi 0) > 0` and `p ∈ (0, 1)`,
the exponentially weighted first moment at the Cramér root satisfies
`laplaceFirstMoment μ (cramerExponent μ p) ≤ Q / p`. -/
theorem laplaceFirstMoment_cramerExponent_le (hsupp : μ.support ⊆ Icc 0 Q)
    (hpos : 0 < μ (Ioi 0)) (hp : p ∈ Ioo 0 1) :
    laplaceFirstMoment μ (cramerExponent μ p) ≤ Q / p := by
  have hint1 := integrable_mul_exp_mul_of_support_subset_Icc hsupp (cramerExponent μ p)
  have hint2 :=
    (integrable_exp_mul_of_support_subset_Icc hsupp (cramerExponent μ p)).const_mul Q
  have hle : (fun x ↦ x * Real.exp (cramerExponent μ p * x)) ≤ᵐ[μ]
      fun x ↦ Q * Real.exp (cramerExponent μ p * x) := by
    filter_upwards [mem_of_superset μ.support_mem_ae hsupp] with x ⟨_, hxQ⟩
    exact mul_le_mul_of_nonneg_right hxQ (Real.exp_pos _).le
  calc
    laplaceFirstMoment μ (cramerExponent μ p)
        ≤ ∫ x, Q * Real.exp (cramerExponent μ p * x) ∂μ := integral_mono_ae hint1 hint2 hle
    _ = Q * laplaceExpGen μ (cramerExponent μ p) := by
        rw [integral_const_mul, laplaceExpGen_apply]
    _ = Q / p := by
        rw [laplaceExpGen_cramerExponent hsupp hpos hp, mul_one_div]

/-- For a probability measure `μ` supported in `[0, Q]` with `μ (Ioi 0) > 0` and `p ∈ (0, 1)`,
`esscherTilt μ p` coincides with `μ.tilted (cramerExponent μ p * ·)`. -/
theorem esscherTilt_eq_tilted (hsupp : μ.support ⊆ Icc 0 Q)
    (hpos : 0 < μ (Ioi 0)) (hp : p ∈ Ioo 0 1) :
    esscherTilt μ p = μ.tilted (cramerExponent μ p * ·) :=
  esscherTilt_eq_tilted_of_laplaceExpGen_eq (laplaceExpGen_cramerExponent hsupp hpos hp)

/-- For a probability measure `μ` supported in `[0, Q]` with `μ (Ioi 0) > 0` and `p ∈ (0, 1)`,
the Esscher-tilted measure `esscherTilt μ p` is a probability measure. -/
theorem isProbabilityMeasure_esscherTilt (hsupp : μ.support ⊆ Icc 0 Q)
    (hpos : 0 < μ (Ioi 0)) (hp : p ∈ Ioo 0 1) :
    IsProbabilityMeasure (esscherTilt μ p) := by
  rw [esscherTilt_eq_tilted hsupp hpos hp]
  exact isProbabilityMeasure_tilted
    (integrable_exp_mul_of_support_subset_Icc hsupp (cramerExponent μ p))

/-- For a probability measure `μ` supported in `[0, Q]` with `μ (Ioi 0) > 0` and `p ∈ (0, 1)`,
`esscherTiltedMean μ p = p * laplaceFirstMoment μ (cramerExponent μ p)`. -/
theorem esscherTiltedMean_eq_mul_laplaceFirstMoment (hsupp : μ.support ⊆ Icc 0 Q)
    (hpos : 0 < μ (Ioi 0)) (hp : p ∈ Ioo 0 1) :
    esscherTiltedMean μ p = p * laplaceFirstMoment μ (cramerExponent μ p) := by
  rw [esscherTiltedMean_def, esscherTilt_eq_tilted hsupp hpos hp, integral_tilted]
  simp only [smul_eq_mul]
  have hZ : ∫ x, Real.exp (cramerExponent μ p * x) ∂μ = 1 / p :=
    laplaceExpGen_cramerExponent hsupp hpos hp
  have hcongr : (fun x : ℝ ↦
      Real.exp (cramerExponent μ p * x) / (∫ y, Real.exp (cramerExponent μ p * y) ∂μ) * x) =
      fun x ↦ p * (x * Real.exp (cramerExponent μ p * x)) := by
    ext x
    rw [hZ, div_eq_mul_inv, one_div, inv_inv]
    ring
  rw [hcongr, integral_const_mul, laplaceFirstMoment_apply]

/-- Under a probability measure `μ` supported in `[0, Q]` with `μ (Ioi 0) > 0` and `p ∈ (0, 1)`,
the Esscher-tilted mean satisfies `esscherTiltedMean μ p ∈ (0, Q]`. -/
theorem esscherTiltedMean_mem_Ioc (hsupp : μ.support ⊆ Icc 0 Q)
    (hpos : 0 < μ (Ioi 0)) (hp : p ∈ Ioo 0 1) :
    esscherTiltedMean μ p ∈ Ioc 0 Q := by
  rw [esscherTiltedMean_eq_mul_laplaceFirstMoment hsupp hpos hp, mem_Ioc]
  refine ⟨mul_pos hp.1 (laplaceFirstMoment_pos hsupp hpos _), ?_⟩
  calc
    p * laplaceFirstMoment μ (cramerExponent μ p)
        ≤ p * (Q / p) :=
          mul_le_mul_of_nonneg_left (laplaceFirstMoment_cramerExponent_le hsupp hpos hp) hp.1.le
    _ = Q := mul_div_cancel₀ Q hp.1.ne'

end BoundedNonnegProbability

/-! ### Part (c): Logarithmic pushforward and Mellin–Cramér `rpow` theorems -/

section LogarithmicPushforward

/-- If `0 < q` and `ν.support ⊆ [q, Q]`, then the topological support of `ν.map Real.log` lies in
`[log q, log Q]`. -/
theorem support_map_log_subset_Icc_log {ν : Measure ℝ} {q Q : ℝ} (hq : 0 < q)
    (hsupp : ν.support ⊆ Icc q Q) :
    (ν.map Real.log).support ⊆ Icc (Real.log q) (Real.log Q) := by
  have hae : ∀ᵐ y ∂ν, y ∈ Icc q Q := mem_of_superset ν.support_mem_ae hsupp
  apply Measure.support_subset_of_isClosed isClosed_Icc
  exact (ae_map_iff Real.measurable_log.aemeasurable isClosed_Icc.measurableSet).2 <|
    hae.mono fun y ⟨hyq, hyQ⟩ ↦
      ⟨Real.log_le_log hq hyq, Real.log_le_log (hq.trans_le hyq) hyQ⟩

private lemma support_map_log_subset_Icc_zero_log {ν : Measure ℝ} {q Q : ℝ} (hq : 1 < q)
    (hsupp : ν.support ⊆ Icc q Q) :
    (ν.map Real.log).support ⊆ Icc 0 (Real.log Q) :=
  (support_map_log_subset_Icc_log (zero_lt_one.trans hq) hsupp).trans fun _ ⟨hx1, hx2⟩ ↦
    ⟨(Real.log_pos hq).le.trans hx1, hx2⟩

/-- If `1 < q` and `ν` is a probability measure supported in `[q, Q]`, then
`(ν.map Real.log) (Ioi 0) > 0`. -/
theorem map_log_Ioi_zero_pos {ν : Measure ℝ} [IsProbabilityMeasure ν] {q Q : ℝ} (hq : 1 < q)
    (hsupp : ν.support ⊆ Icc q Q) :
    0 < (ν.map Real.log) (Ioi 0) := by
  have hae : ∀ᵐ y ∂ν, y ∈ Icc q Q := mem_of_superset ν.support_mem_ae hsupp
  rw [Measure.map_apply Real.measurable_log measurableSet_Ioi]
  have hsub : Icc q Q ⊆ Real.log ⁻¹' Ioi 0 := fun y ⟨hyq, _⟩ ↦
    Real.log_pos (hq.trans_le hyq)
  have hfull : ν (Icc q Q) = 1 := by
    rw [← measure_univ (μ := ν)]
    exact measure_of_measure_compl_eq_zero (mem_ae_iff.1 hae)
  exact zero_lt_one.trans_le (hfull ▸ measure_mono hsub)

/-- If `0 < q` and `ν.support ⊆ [q, Q]`, then the Laplace generating function of `ν.map Real.log`
at `χ` equals the Mellin moment `∫ y, y ^ χ ∂ν`. -/
theorem laplaceExpGen_map_log {ν : Measure ℝ} {q Q : ℝ} (hq : 0 < q)
    (hsupp : ν.support ⊆ Icc q Q) (χ : ℝ) :
    laplaceExpGen (ν.map Real.log) χ = ∫ y, y ^ χ ∂ν := by
  rw [laplaceExpGen_apply, integral_map Real.measurable_log.aemeasurable (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [mem_of_superset ν.support_mem_ae hsupp] with y ⟨hyq, _⟩
  rw [Real.rpow_def_of_pos (hq.trans_le hyq), mul_comm]

/-- If `0 < q` and `ν.support ⊆ [q, Q]`, then the exponentially weighted first moment of
`ν.map Real.log` at `χ` equals `∫ y, y ^ χ * Real.log y ∂ν`. -/
theorem laplaceFirstMoment_map_log {ν : Measure ℝ} {q Q : ℝ} (hq : 0 < q)
    (hsupp : ν.support ⊆ Icc q Q) (χ : ℝ) :
    laplaceFirstMoment (ν.map Real.log) χ = ∫ y, y ^ χ * Real.log y ∂ν := by
  rw [laplaceFirstMoment_apply, integral_map Real.measurable_log.aemeasurable (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [mem_of_superset ν.support_mem_ae hsupp] with y ⟨hyq, _⟩
  change Real.log y * Real.exp (χ * Real.log y) = y ^ χ * Real.log y
  rw [Real.rpow_def_of_pos (hq.trans_le hyq), mul_comm (Real.log y) χ, mul_comm]

/-- If `1 < q`, `ν` is a probability measure supported in `[q, Q]`, and `p ∈ (0, 1)`, then the
Cramér exponent `cramerExponent (ν.map Real.log) p` is strictly positive. -/
theorem cramerExponent_map_log_pos {ν : Measure ℝ} [IsProbabilityMeasure ν] {q Q p : ℝ}
    (hq : 1 < q) (hsupp : ν.support ⊆ Icc q Q) (hp : p ∈ Ioo 0 1) :
    0 < cramerExponent (ν.map Real.log) p := by
  have : IsProbabilityMeasure (ν.map Real.log) :=
    (Measure.isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).2 inferInstance
  exact cramerExponent_pos (support_map_log_subset_Icc_zero_log hq hsupp)
    (map_log_Ioi_zero_pos hq hsupp) hp

/-- If `1 < q`, `ν` is a probability measure supported in `[q, Q]`, and `p ∈ (0, 1)`, there exists
a unique `χ > 0` solving `∫ y, y ^ χ ∂ν = 1 / p`. -/
theorem existsUnique_pos_integral_rpow_eq {ν : Measure ℝ} [IsProbabilityMeasure ν] {q Q p : ℝ}
    (hq : 1 < q) (hsupp : ν.support ⊆ Icc q Q) (hp : p ∈ Ioo 0 1) :
    ∃! χ : ℝ, 0 < χ ∧ (∫ y, y ^ χ ∂ν) = 1 / p := by
  have : IsProbabilityMeasure (ν.map Real.log) :=
    (Measure.isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).2 inferInstance
  simpa only [laplaceExpGen_map_log (zero_lt_one.trans hq) hsupp] using
    existsUnique_pos_laplaceExpGen_eq (support_map_log_subset_Icc_zero_log hq hsupp)
      (map_log_Ioi_zero_pos hq hsupp) hp

/-- If `1 < q`, `ν` is a probability measure supported in `[q, Q]`, and `p ∈ (0, 1)`, the Cramér
exponent `χ = cramerExponent (ν.map Real.log) p` satisfies `∫ y, y ^ χ ∂ν = 1 / p`. -/
theorem integral_rpow_cramerExponent_map_log {ν : Measure ℝ} [IsProbabilityMeasure ν] {q Q p : ℝ}
    (hq : 1 < q) (hsupp : ν.support ⊆ Icc q Q) (hp : p ∈ Ioo 0 1) :
    (∫ y, y ^ (cramerExponent (ν.map Real.log) p) ∂ν) = 1 / p := by
  have : IsProbabilityMeasure (ν.map Real.log) :=
    (Measure.isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).2 inferInstance
  rw [← laplaceExpGen_map_log (zero_lt_one.trans hq) hsupp]
  exact laplaceExpGen_cramerExponent (support_map_log_subset_Icc_zero_log hq hsupp)
    (map_log_Ioi_zero_pos hq hsupp) hp

/-- If `1 < q` and `ν` is a probability measure supported in `[q, Q]`, then
`0 < ∫ y, y ^ (cramerExponent (ν.map Real.log) p) * Real.log y ∂ν` for every `p : ℝ`. -/
theorem integral_rpow_mul_log_cramerExponent_map_log_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {q Q : ℝ} (hq : 1 < q) (hsupp : ν.support ⊆ Icc q Q) (p : ℝ) :
    0 < ∫ y, y ^ (cramerExponent (ν.map Real.log) p) * Real.log y ∂ν := by
  have : IsProbabilityMeasure (ν.map Real.log) :=
    (Measure.isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).2 inferInstance
  rw [← laplaceFirstMoment_map_log (zero_lt_one.trans hq) hsupp]
  exact laplaceFirstMoment_pos (support_map_log_subset_Icc_zero_log hq hsupp)
    (map_log_Ioi_zero_pos hq hsupp) _

/-- If `1 < q`, `ν` is a probability measure supported in `[q, Q]`, and `p ∈ (0, 1)`, then
`∫ y, y ^ (cramerExponent (ν.map Real.log) p) * Real.log y ∂ν ≤ Real.log Q / p`. -/
theorem integral_rpow_mul_log_cramerExponent_map_log_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {q Q p : ℝ} (hq : 1 < q) (hsupp : ν.support ⊆ Icc q Q) (hp : p ∈ Ioo 0 1) :
    (∫ y, y ^ (cramerExponent (ν.map Real.log) p) * Real.log y ∂ν) ≤ Real.log Q / p := by
  have : IsProbabilityMeasure (ν.map Real.log) :=
    (Measure.isProbabilityMeasure_map_iff Real.measurable_log.aemeasurable).2 inferInstance
  rw [← laplaceFirstMoment_map_log (zero_lt_one.trans hq) hsupp]
  exact laplaceFirstMoment_cramerExponent_le (support_map_log_subset_Icc_zero_log hq hsupp)
    (map_log_Ioi_zero_pos hq hsupp) hp

end LogarithmicPushforward

/-! ### Part (d): Exact Cramér–Esscher evaluations for the exponential distribution -/

section ExponentialEsscher

variable {r κ p : ℝ}

/-- For `0 < r` and `κ < r`, the Laplace generating function of `expMeasure r` is
`r / (r - κ)`. -/
theorem laplaceExpGen_expMeasure (hr : 0 < r) (hκ : κ < r) :
    laplaceExpGen (expMeasure r) κ = r / (r - κ) := by
  rw [laplaceExpGen_eq_mgf_id, TauCeti.Probability.mgf_id_expMeasure hr hκ]

/-- For `0 < r` and `r ≤ κ`, `x ↦ exp (κ * x)` is not integrable under `expMeasure r`. -/
theorem not_integrable_exp_mul_expMeasure (hr : 0 < r) (hκ : r ≤ κ) :
    ¬ Integrable (fun x ↦ Real.exp (κ * x)) (expMeasure r) := by
  rwa [TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr, not_lt]

/-- For `0 < r` and `r ≤ κ`, the nonnegative Lebesgue integral of `exp (κ * x)` against
`expMeasure r` diverges to `⊤`. -/
@[simp]
theorem lintegral_ofReal_exp_mul_expMeasure_eq_top (hr : 0 < r) (hκ : r ≤ κ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (κ * x)) ∂expMeasure r) = ⊤ := by
  have hni := not_integrable_exp_mul_expMeasure hr hκ
  have hasm : AEStronglyMeasurable (fun x ↦ Real.exp (κ * x)) (expMeasure r) := by fun_prop
  by_contra hlt
  apply hni
  refine ⟨hasm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  exact lt_top_iff_ne_top.mpr hlt

/-- For `0 < r` and `p ∈ (0, 1)`, the Cramér exponent of `expMeasure r` is `r * (1 - p)`. -/
@[simp]
theorem cramerExponent_expMeasure (hr : 0 < r) (hp : p ∈ Ioo 0 1) :
    cramerExponent (expMeasure r) p = r * (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.2 hp.2
  have hset : {κ : ℝ | 0 < κ ∧ laplaceExpGen (expMeasure r) κ = 1 / p} = {r * (1 - p)} := by
    ext κ
    simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨_, heq⟩
      by_cases hκr : κ < r
      · rw [laplaceExpGen_expMeasure hr hκr] at heq
        have hmul : r * p = 1 * (r - κ) :=
          (div_eq_div_iff (sub_pos.2 hκr).ne' hp.1.ne').1 heq
        linarith
      · have hni := not_integrable_exp_mul_expMeasure hr (not_lt.1 hκr)
        rw [laplaceExpGen_apply, integral_undef hni] at heq
        linarith [one_div_pos.2 hp.1]
    · rintro rfl
      have hκpos : 0 < r * (1 - p) := mul_pos hr h1p
      have hκlt : r * (1 - p) < r := by nlinarith [hp.1]
      refine ⟨hκpos, ?_⟩
      rw [laplaceExpGen_expMeasure hr hκlt]
      have hsub : r - r * (1 - p) = p * r := by ring
      rw [hsub, mul_comm p r, div_mul_eq_div_div, div_self hr.ne']
  rw [cramerExponent_def, hset, csInf_singleton]

/-- For `0 < r` and `p ∈ (0, 1)`, the Esscher-tilted exponential law `esscherTilt (expMeasure r) p`
is `expMeasure (p * r)`. -/
@[simp]
theorem esscherTilt_expMeasure (hr : 0 < r) (hp : p ∈ Ioo 0 1) :
    esscherTilt (expMeasure r) p = expMeasure (p * r) := by
  have hκlt : cramerExponent (expMeasure r) p < r := by
    rw [cramerExponent_expMeasure hr hp]
    nlinarith [hp.1]
  have heq : laplaceExpGen (expMeasure r) (cramerExponent (expMeasure r) p) = 1 / p := by
    rw [laplaceExpGen_expMeasure hr hκlt, cramerExponent_expMeasure hr hp]
    have hsub : r - r * (1 - p) = p * r := by ring
    rw [hsub, mul_comm p r, div_mul_eq_div_div, div_self hr.ne']
  rw [esscherTilt_eq_tilted_of_laplaceExpGen_eq heq]
  exact (TauCeti.Probability.gammaMeasure_tilted_mul one_pos hr hκlt).trans <| by
    rw [cramerExponent_expMeasure hr hp]
    congr 1
    ring

/-- For `0 < r` and `p ∈ (0, 1)`, the Esscher-tilted mean of `expMeasure r` is `1 / (p * r)`. -/
@[simp]
theorem esscherTiltedMean_expMeasure (hr : 0 < r) (hp : p ∈ Ioo 0 1) :
    esscherTiltedMean (expMeasure r) p = 1 / (p * r) := by
  rw [esscherTiltedMean_def, esscherTilt_expMeasure hr hp,
    TauCeti.Probability.integral_id_expMeasure (mul_pos hp.1 hr), one_div]

end ExponentialEsscher

/-! ### Non-vacuity and sharpness examples -/

example :
    IsNonLattice
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (Real.sqrt 2)) := by
  rw [isNonLattice_smul_dirac_add_iff (by simp) (by simp), one_div]
  exact irrational_sqrt_two.inv

example : ¬ IsNonLattice (Measure.dirac (1 : ℝ)) :=
  not_isNonLattice_dirac 1

example : ∃! κ : ℝ, 0 < κ ∧ laplaceExpGen (Measure.dirac (1 : ℝ)) κ = 1 / (1 / 2 : ℝ) := by
  refine existsUnique_pos_laplaceExpGen_eq (Q := 1) ?_ ?_ (by norm_num)
  · rw [Measure.support_dirac, closure_singleton, singleton_subset_iff]
    norm_num
  · simp

example : ∃! χ : ℝ, 0 < χ ∧ (∫ y, y ^ χ ∂(Measure.dirac (2 : ℝ))) = 1 / (1 / 2 : ℝ) := by
  refine existsUnique_pos_integral_rpow_eq (q := 2) (Q := 2) (by norm_num) ?_ (by norm_num)
  rw [Measure.support_dirac, closure_singleton, singleton_subset_iff]
  norm_num

end PaperLib.Probability.Renewal

end

end
