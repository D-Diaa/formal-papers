module

public import PaperLib.MeasureTheory.OptimalTransport.UnbalancedTransport

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous

/-!
# Generalized Wasserstein Distance

Develops the Piccoli–Rossi generalized $p$-Wasserstein extended distance `genWassersteinEDist` and
real-valued distance `genWassersteinDist` combining total-variation mass modification with
`TauCeti.wassersteinEDist` across Borel measures of arbitrary (possibly unequal) total mass.

## Main declarations

- `MeasureTheory.genWassersteinEDist`, `MeasureTheory.genWassersteinEDist_ne_top`,
  `MeasureTheory.genWassersteinEDist_eq_zero_iff`, `MeasureTheory.genWassersteinEDist_triangle`:
  generalized $p$-Wasserstein extended distance, finiteness, Polish separation, and triangle
  inequality.
- `MeasureTheory.genWassersteinEDist_eq_iInf_le`,
  `MeasureTheory.genWassersteinEDist_eq_iInf_isSubCoupling`: dominated sub-measure and sub-coupling
  formulations on finite measures.
- `MeasureTheory.genWassersteinEDist_one_eq_unbalancedTransportCost`,
  `MeasureTheory.genWassersteinEDist_one_eq_mul_unbalancedTransportCost`: exact $p = 1$ bridge to
  `MeasureTheory.unbalancedTransportCost`.
- `MeasureTheory.exists_isSubCoupling_eq_genWassersteinEDist`,
  `MeasureTheory.exists_le_eq_genWassersteinEDist`: attainment of optimal sub-couplings and
  dominated sub-measures on Polish spaces.
- `MeasureTheory.genWassersteinEDist_one_le`, `MeasureTheory.genWassersteinEDist_le_of_edist_le`,
  `MeasureTheory.genWassersteinEDist_le_add_rpow_one`: $W_p$ vs $W_1$ Hölder and truncation
  comparisons.
- `MeasureTheory.genWassersteinDist`, `MeasureTheory.genWassersteinDist_eq_zero_iff`,
  `MeasureTheory.genWassersteinDist_triangle`: real-valued distance API for finite weights.
- `MeasureTheory.genWassersteinEDist_add_le`, `MeasureTheory.genWassersteinEDist_smul_le`,
  `MeasureTheory.genWassersteinEDist_one_smul`: subadditivity and scaling laws.
- `MeasureTheory.genWassersteinEDist_dirac_dirac`, `MeasureTheory.genWassersteinDist_dirac_dirac`:
  exact two-Dirac formula.
-/

@[expose] public section

noncomputable section

open Filter ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory
/-! ### 1. Definition, universal property, and elementary bounds -/

section Defs

variable {X : Type*} [MeasurableSpace X] [EDist X]

/-- **Piccoli–Rossi generalized `p`-Wasserstein extended distance** `W_p^{a,b}(μ, ν)`: the infimum,
over equal-mass finite measures `μ', ν'`, of `a * (etvDist μ μ' + etvDist ν ν') + b * W_p(μ', ν')`.
-/
def genWassersteinEDist (a b p : ℝ≥0∞) (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ (μ' : Measure X) (ν' : Measure X) (_ : μ' univ = ν' univ) (_ : IsFiniteMeasure μ')
    (_ : IsFiniteMeasure ν'),
    (a * (etvDist μ μ' + etvDist ν ν') + b * TauCeti.wassersteinEDist p μ' ν')

/-- Explicit infimum formula for `MeasureTheory.genWassersteinEDist`. -/
theorem genWassersteinEDist_def (a b p : ℝ≥0∞) (μ ν : Measure X) :
    genWassersteinEDist a b p μ ν =
      ⨅ (μ' : Measure X) (ν' : Measure X) (_ : μ' univ = ν' univ) (_ : IsFiniteMeasure μ')
        (_ : IsFiniteMeasure ν'),
        (a * (etvDist μ μ' + etvDist ν ν') + b * TauCeti.wassersteinEDist p μ' ν') :=
  rfl

/-- Every pair of equal-mass finite measures bounds `genWassersteinEDist` from above. -/
theorem genWassersteinEDist_le {a b p : ℝ≥0∞} {μ ν μ' ν' : Measure X}
    [hμ' : IsFiniteMeasure μ'] [hν' : IsFiniteMeasure ν'] (hmass : μ' univ = ν' univ) :
    genWassersteinEDist a b p μ ν ≤
      a * (etvDist μ μ' + etvDist ν ν') + b * TauCeti.wassersteinEDist p μ' ν' :=
  iInf_le_of_le μ' <| iInf_le_of_le ν' <| iInf_le_of_le hmass <|
    iInf_le_of_le hμ' <| iInf_le_of_le hν' le_rfl

/-- A lower bound valid for all equal-mass finite pairs `(μ', ν')` bounds `genWassersteinEDist`. -/
theorem le_genWassersteinEDist {a b p c : ℝ≥0∞} {μ ν : Measure X}
    (h : ∀ (μ' ν' : Measure X), μ' univ = ν' univ → IsFiniteMeasure μ' → IsFiniteMeasure ν' →
      c ≤ a * (etvDist μ μ' + etvDist ν ν') + b * TauCeti.wassersteinEDist p μ' ν') :
    c ≤ genWassersteinEDist a b p μ ν :=
  le_iInf fun μ' ↦ le_iInf fun ν' ↦ le_iInf fun hmass ↦ le_iInf fun hμ' ↦ le_iInf fun hν' ↦
    h μ' ν' hmass hμ' hν'

/-- `genWassersteinEDist a b p μ ν < c` iff some equal-mass finite pair achieves strictly less. -/
theorem genWassersteinEDist_lt_iff {a b p c : ℝ≥0∞} {μ ν : Measure X} :
    genWassersteinEDist a b p μ ν < c ↔
      ∃ (μ' ν' : Measure X), μ' univ = ν' univ ∧ IsFiniteMeasure μ' ∧ IsFiniteMeasure ν' ∧
        a * (etvDist μ μ' + etvDist ν ν') + b * TauCeti.wassersteinEDist p μ' ν' < c := by
  simp only [genWassersteinEDist, iInf_lt_iff, exists_prop]

/-- **Zero-pair mass upper bound**: choosing `μ' = ν' = 0` bounds `genWassersteinEDist` by
`a * (μ univ + ν univ)`. -/
theorem genWassersteinEDist_le_mul_add_univ {Y : Type*} [TopologicalSpace Y]
    [WeakPseudoEMetricSpace Y] [MeasurableSpace Y] [MeasurableEq Y]
    (a b p : ℝ≥0∞) (μ ν : Measure Y) :
    genWassersteinEDist a b p μ ν ≤ a * (μ univ + ν univ) := by
  refine (genWassersteinEDist_le (μ' := 0) (ν' := 0) rfl).trans_eq ?_
  simp

/-- Version of `genWassersteinEDist_le_mul_add_univ` using joint measurability of `edist` instead
of `[MeasurableEq]`. -/
theorem genWassersteinEDist_le_mul_add_univ_of_measurable_edist {Y : Type*} [TopologicalSpace Y]
    [WeakPseudoEMetricSpace Y] [MeasurableSpace Y] (hd : Measurable fun z : Y × Y ↦ edist z.1 z.2)
    (a b p : ℝ≥0∞) (μ ν : Measure Y) :
    genWassersteinEDist a b p μ ν ≤ a * (μ univ + ν univ) := by
  refine (genWassersteinEDist_le (μ' := 0) (ν' := 0) rfl).trans_eq ?_
  rw [etvDist_zero_right, etvDist_zero_right, TauCeti.wassersteinEDist_self_of_measurable_edist hd,
    mul_zero, add_zero]

/-- **Total-variation upper bound**: choosing `μ' = ν' = μ ⊓ ν` bounds `genWassersteinEDist` by
`a * etvDist μ ν`. -/
theorem genWassersteinEDist_le_mul_etvDist {Y : Type*} [TopologicalSpace Y]
    [WeakPseudoEMetricSpace Y] [MeasurableSpace Y] (hd : Measurable fun z : Y × Y ↦ edist z.1 z.2)
    (a b p : ℝ≥0∞) (μ ν : Measure Y) :
    genWassersteinEDist a b p μ ν ≤ a * etvDist μ ν := by
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨hμ, hν⟩ := hfin
    have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
    refine (genWassersteinEDist_le (μ' := μ ⊓ ν) (ν' := μ ⊓ ν) rfl).trans_eq ?_
    rw [TauCeti.wassersteinEDist_self_of_measurable_edist hd, mul_zero, add_zero,
      etvDist_of_ge inf_le_left, etvDist_of_ge inf_le_right,
      ← Measure.sub_apply .univ inf_le_left, ← Measure.sub_apply .univ inf_le_right,
      ← ProbabilityTheory.etvDist_eq_sub_inf_univ_add]
  · rw [etvDist_of_not_isFiniteMeasure hfin]
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using genWassersteinEDist_le_mul_add_univ_of_measurable_edist hd 0 b p μ ν
    · rw [ENNReal.mul_top ha0]; exact le_top

/-- **Balanced Wasserstein upper bound**: for equal-mass finite measures `μ, ν`,
`genWassersteinEDist a b p μ ν ≤ b * TauCeti.wassersteinEDist p μ ν`. -/
theorem genWassersteinEDist_le_mul_wassersteinEDist (a b p : ℝ≥0∞) {μ ν : Measure X}
    [IsFiniteMeasure μ] (hmass : μ univ = ν univ) :
    genWassersteinEDist a b p μ ν ≤ b * TauCeti.wassersteinEDist p μ ν := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  refine (genWassersteinEDist_le (μ' := μ) (ν' := ν) hmass).trans_eq ?_
  simp

/-- Symmetry of `genWassersteinEDist` when `edist` is jointly measurable. -/
theorem genWassersteinEDist_comm {Y : Type*} [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    [MeasurableSpace Y] (hd : Measurable fun z : Y × Y ↦ edist z.1 z.2)
    (a b p : ℝ≥0∞) (μ ν : Measure Y) :
    genWassersteinEDist a b p μ ν = genWassersteinEDist a b p ν μ := by
  have hle : ∀ ρ σ : Measure Y, genWassersteinEDist a b p ρ σ ≤ genWassersteinEDist a b p σ ρ :=
    fun ρ σ ↦ le_genWassersteinEDist fun μ' ν' hmass hμ' hν' ↦ by
      refine (genWassersteinEDist_le (μ' := ν') (ν' := μ') hmass.symm).trans_eq ?_
      rw [add_comm (etvDist ρ ν'), TauCeti.wassersteinEDist_comm hd]
  exact le_antisymm (hle μ ν) (hle ν μ)

/-- On any finite measure `μ`, `genWassersteinEDist a b p μ μ = 0`. -/
@[simp, grind =]
theorem genWassersteinEDist_self {Y : Type*} [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    [MeasurableSpace Y] [MeasurableEq Y] (a b p : ℝ≥0∞) (μ : Measure Y) [IsFiniteMeasure μ] :
    genWassersteinEDist a b p μ μ = 0 :=
  nonpos_iff_eq_zero.1 ((genWassersteinEDist_le_mul_wassersteinEDist a b p rfl).trans_eq (by simp))

/-- Version of `genWassersteinEDist_self` assuming jointly measurable `edist` instead of
`[MeasurableEq]`. -/
theorem genWassersteinEDist_self_of_measurable_edist {Y : Type*} [TopologicalSpace Y]
    [WeakPseudoEMetricSpace Y] [MeasurableSpace Y] (hd : Measurable fun z : Y × Y ↦ edist z.1 z.2)
    (a b p : ℝ≥0∞) (μ : Measure Y) [IsFiniteMeasure μ] :
    genWassersteinEDist a b p μ μ = 0 :=
  nonpos_iff_eq_zero.1 ((genWassersteinEDist_le_mul_etvDist hd a b p μ μ).trans_eq (by simp))

/-- When the mass-modification weight `a` is `0`, `genWassersteinEDist 0 b p μ ν = 0`. -/
@[simp, grind =]
theorem genWassersteinEDist_zero_a {Y : Type*} [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    [MeasurableSpace Y] [MeasurableEq Y] (b p : ℝ≥0∞) (μ ν : Measure Y) :
    genWassersteinEDist 0 b p μ ν = 0 :=
  nonpos_iff_eq_zero.1 ((genWassersteinEDist_le_mul_add_univ 0 b p μ ν).trans_eq (by simp))

private lemma measure_univ_sub_le_etvDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) :
    μ univ - ν univ ≤ etvDist μ ν := by
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨hμ, hν⟩ := hfin
    rw [etvDist_eq_iSup_sub_add_iSup_sub]
    exact (le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) ↦ μ A - ν A)
      univ .univ).trans le_self_add
  · rw [etvDist_of_not_isFiniteMeasure hfin]; exact le_top

/-- **Symmetric mass-excess lower bound**:
`a * max (μ univ - ν univ) (ν univ - μ univ) ≤ genWassersteinEDist a b p μ ν`. -/
theorem mul_max_sub_le_genWassersteinEDist (a b p : ℝ≥0∞) (μ ν : Measure X) :
    a * max (μ univ - ν univ) (ν univ - μ univ) ≤ genWassersteinEDist a b p μ ν :=
  le_genWassersteinEDist fun μ' ν' hmass _ _ ↦ by
    have htri : ∀ x y z : ℝ≥0∞, x - z ≤ (x - y) + (y - z) := fun x y z ↦ by
      refine tsub_le_iff_left.2 ?_
      calc x ≤ (x - y) + y := le_tsub_add
        _ ≤ (x - y) + ((y - z) + z) := add_le_add_right le_tsub_add _
        _ = z + ((x - y) + (y - z)) := by ac_rfl
    have h1 : μ univ - ν univ ≤ etvDist μ μ' + etvDist ν ν' := by
      calc μ univ - ν univ ≤ (μ univ - μ' univ) + (μ' univ - ν univ) := htri _ _ _
        _ = (μ univ - μ' univ) + (ν' univ - ν univ) := by rw [hmass]
        _ ≤ etvDist μ μ' + etvDist ν ν' :=
            add_le_add (measure_univ_sub_le_etvDist μ μ')
              (etvDist_comm ν' ν ▸ measure_univ_sub_le_etvDist ν' ν)
    have h2 : ν univ - μ univ ≤ etvDist μ μ' + etvDist ν ν' := by
      calc ν univ - μ univ ≤ (ν univ - ν' univ) + (ν' univ - μ univ) := htri _ _ _
        _ = (μ' univ - μ univ) + (ν univ - ν' univ) := by rw [← hmass, add_comm]
        _ ≤ etvDist μ μ' + etvDist ν ν' :=
            add_le_add (etvDist_comm μ' μ ▸ measure_univ_sub_le_etvDist μ' μ)
              (measure_univ_sub_le_etvDist ν ν')
    exact (mul_le_mul_right (max_le h1 h2) a).trans le_self_add

/-- **Real mass-difference lower bound**: for finite measures `μ` and `ν`,
`a * ‖μ.real univ - ν.real univ‖ₑ ≤ genWassersteinEDist a b p μ ν`. -/
theorem mul_enorm_measureReal_sub_le_genWassersteinEDist (a b p : ℝ≥0∞)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    a * ‖μ.real univ - ν.real univ‖ₑ ≤ genWassersteinEDist a b p μ ν := by
  have heq : ‖μ.real univ - ν.real univ‖ₑ = max (μ univ - ν univ) (ν univ - μ univ) := by
    rw [Real.eNorm_eq_ofReal_abs]
    rcases le_total (ν.real univ) (μ.real univ) with h | h
    · have h' : ν univ ≤ μ univ := by
        rw [← ofReal_measureReal (μ := ν), ← ofReal_measureReal (μ := μ)]
        exact ENNReal.ofReal_le_ofReal h
      rw [abs_of_nonneg (sub_nonneg.2 h), tsub_eq_zero_of_le h', max_eq_left (by positivity),
        ENNReal.ofReal_sub _ measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]
    · have h' : μ univ ≤ ν univ := by
        rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν)]
        exact ENNReal.ofReal_le_ofReal h
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), tsub_eq_zero_of_le h',
        max_eq_right (by positivity), ENNReal.ofReal_sub _ measureReal_nonneg, ofReal_measureReal,
        ofReal_measureReal]
  exact heq ▸ mul_max_sub_le_genWassersteinEDist a b p μ ν

/-- Distance from `0` on the left equals `a * ν univ`. -/
@[simp, grind =]
theorem genWassersteinEDist_zero_left {Y : Type*} [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    [MeasurableSpace Y] [MeasurableEq Y] (a b p : ℝ≥0∞) (ν : Measure Y) :
    genWassersteinEDist a b p 0 ν = a * ν univ := by
  refine le_antisymm ?_ ?_
  · simpa using genWassersteinEDist_le_mul_add_univ a b p 0 ν
  · simpa using mul_max_sub_le_genWassersteinEDist a b p 0 ν

/-- Distance to `0` on the right equals `a * μ univ`. -/
@[simp, grind =]
theorem genWassersteinEDist_zero_right {Y : Type*} [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    [MeasurableSpace Y] [MeasurableEq Y] (a b p : ℝ≥0∞) (μ : Measure Y) :
    genWassersteinEDist a b p μ 0 = a * μ univ := by
  refine le_antisymm ?_ ?_
  · simpa using genWassersteinEDist_le_mul_add_univ a b p μ 0
  · simpa using mul_max_sub_le_genWassersteinEDist a b p μ 0

end Defs

/-! ### 2. Dominated sub-measure and sub-coupling equivalences -/

section SubCouplingEquiv

private lemma sub_inf_univ_add_etvDist_inf_eq {X : Type*} [MeasurableSpace X]
    (μ μ' : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure μ'] :
    (μ' univ - (μ ⊓ μ') univ) + etvDist μ (μ ⊓ μ') = etvDist μ μ' := by
  have : IsFiniteMeasure (μ ⊓ μ') := isFiniteMeasure_of_le μ inf_le_left
  rw [etvDist_of_ge inf_le_left, ← Measure.sub_apply .univ inf_le_left,
    ← Measure.sub_apply .univ inf_le_right, add_comm,
    ProbabilityTheory.etvDist_eq_sub_inf_univ_add]

private lemma withDensity_fst_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure (X × Y)) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (π.withDensity (g ∘ Prod.fst)).fst = π.fst.withDensity g := by
  ext s hs
  rw [Measure.fst_apply hs, withDensity_apply _ (hs.preimage measurable_fst),
    withDensity_apply _ hs, Measure.fst]
  exact (setLIntegral_map hs hg measurable_fst).symm

private lemma withDensity_snd_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure (X × Y)) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (π.withDensity (g ∘ Prod.snd)).snd = π.snd.withDensity g := by
  ext s hs
  rw [Measure.snd_apply hs, withDensity_apply _ (hs.preimage measurable_snd),
    withDensity_apply _ hs, Measure.snd]
  exact (setLIntegral_map hs hg measurable_snd).symm

private lemma withDensity_le_self_of_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {g : α → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) :
    μ.withDensity g ≤ μ :=
  Measure.le_iff.2 fun s hs ↦ by
    rw [withDensity_apply _ hs]
    exact (setLIntegral_mono' hs fun x _ ↦ hg x).trans_eq (by simp)

/-- Given a coupling `π` of finite measures `(μ', ν')`, dominating `μ'` by `μ ⊓ μ'` via its
Radon–Nikodym density restricts `π` to a sub-plan whose marginals `(μ₁, ν₁)` satisfy `μ₁ ≤ μ` and
do not increase the total-variation penalty or `L^p` cost. -/
private lemma exists_le_left_of_isCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {μ' : Measure X} {ν' : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν']
    {π : Measure (X × Y)} (hπ : TauCeti.IsCoupling π μ' ν') :
    ∃ π₁ : Measure (X × Y), π₁ ≤ π ∧ π₁.fst = μ ⊓ μ' ∧ π₁.snd ≤ ν' ∧
      etvDist μ π₁.fst + etvDist ν π₁.snd ≤ etvDist μ μ' + etvDist ν ν' := by
  have : IsFiniteMeasure (μ ⊓ μ') := isFiniteMeasure_of_le μ inf_le_left
  set g : X → ℝ≥0∞ := fun x ↦ min 1 ((μ ⊓ μ').rnDeriv μ' x)
  have hg_meas : Measurable g := measurable_const.min (Measure.measurable_rnDeriv _ _)
  have hg_ae : g =ᵐ[μ'] (μ ⊓ μ').rnDeriv μ' := by
    filter_upwards [Measure.rnDeriv_le_one_of_le (inf_le_right : μ ⊓ μ' ≤ μ')] with x hx
    exact min_eq_right hx
  set π₁ : Measure (X × Y) := π.withDensity (g ∘ Prod.fst)
  have hπ₁_le : π₁ ≤ π := withDensity_le_self_of_le_one π fun z ↦ min_le_left _ _
  have hfst : π₁.fst = μ ⊓ μ' := by
    rw [withDensity_fst_eq π hg_meas, hπ.fst_eq, withDensity_congr_ae hg_ae]
    exact Measure.withDensity_rnDeriv_eq (μ ⊓ μ') μ'
      (Measure.absolutelyContinuous_of_le inf_le_right)
  have hsnd_le : π₁.snd ≤ ν' := (Measure.snd_mono hπ₁_le).trans hπ.snd_eq.le
  have : IsFiniteMeasure π₁.snd := isFiniteMeasure_of_le ν' hsnd_le
  have hm_eq : ν' univ - π₁.snd univ = μ' univ - (μ ⊓ μ') univ := by
    rw [Measure.snd_univ, ← Measure.fst_univ (ρ := π₁), hfst, hπ.measure_univ_eq]
  have htv_ν : etvDist ν π₁.snd ≤ etvDist ν ν' + (μ' univ - (μ ⊓ μ') univ) := by
    refine (etvDist_triangle ν ν' π₁.snd).trans_eq ?_
    rw [etvDist_of_ge hsnd_le, hm_eq]
  refine ⟨π₁, hπ₁_le, hfst, hsnd_le, ?_⟩
  calc etvDist μ π₁.fst + etvDist ν π₁.snd
      ≤ etvDist μ (μ ⊓ μ') + (etvDist ν ν' + (μ' univ - (μ ⊓ μ') univ)) := by
        rw [hfst]; exact add_le_add le_rfl htv_ν
    _ = ((μ' univ - (μ ⊓ μ') univ) + etvDist μ (μ ⊓ μ')) + etvDist ν ν' := by ac_rfl
    _ = etvDist μ μ' + etvDist ν ν' := by rw [sub_inf_univ_add_etvDist_inf_eq]

/-- **Dominated sub-measure formulation**: for finite measures `μ, ν` and `b ≠ ∞`, the infimum
defining `genWassersteinEDist a b p μ ν` is unchanged when restricted to sub-measures `μ' ≤ μ`,
`ν' ≤ ν` of equal mass (`μ' univ = ν' univ`), where `etvDist μ μ' = μ univ - μ' univ`. -/
theorem genWassersteinEDist_eq_iInf_le {X : Type*} [MeasurableSpace X] [EDist X]
    (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞) (p : ℝ≥0∞) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinEDist a b p μ ν =
      ⨅ (μ' : Measure X) (ν' : Measure X) (_ : μ' ≤ μ) (_ : ν' ≤ ν) (_ : μ' univ = ν' univ),
        (a * ((μ univ - μ' univ) + (ν univ - ν' univ)) + b * TauCeti.wassersteinEDist p μ' ν') := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun μ' ↦ le_iInf fun ν' ↦ le_iInf fun hμ' ↦ le_iInf fun hν' ↦
      le_iInf fun hmass ↦ ?_
    have : IsFiniteMeasure μ' := isFiniteMeasure_of_le μ hμ'
    have : IsFiniteMeasure ν' := isFiniteMeasure_of_le ν hν'
    refine (genWassersteinEDist_le hmass).trans_eq ?_
    rw [etvDist_of_ge hμ', etvDist_of_ge hν']
  · refine le_genWassersteinEDist fun μ' ν' hmass hμ' hν' ↦ ?_
    have hex_le : ∀ π, TauCeti.IsCoupling π μ' ν' →
        (⨅ (μ₁ : Measure X) (ν₁ : Measure X) (_ : μ₁ ≤ μ) (_ : ν₁ ≤ ν)
          (_ : μ₁ univ = ν₁ univ),
          (a * ((μ univ - μ₁ univ) + (ν univ - ν₁ univ)) +
            b * TauCeti.wassersteinEDist p μ₁ ν₁)) ≤
          a * (etvDist μ μ' + etvDist ν ν') +
            b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := fun π hπ ↦ by
      obtain ⟨π₁, hπ₁_le, hπ₁_fst, hπ₁_snd_le, htv₁⟩ := exists_le_left_of_isCoupling μ ν hπ
      have : IsFiniteMeasure π₁.fst := hπ₁_fst ▸ isFiniteMeasure_of_le μ inf_le_left
      have : IsFiniteMeasure π₁.snd := isFiniteMeasure_of_le ν' hπ₁_snd_le
      have hswap : TauCeti.IsCoupling (π₁.map Prod.swap) π₁.snd π₁.fst :=
        ⟨Measure.fst_map_swap, Measure.snd_map_swap⟩
      obtain ⟨π₂s, hπ₂s_le, hπ₂s_fst, hπ₂s_snd_le, htv₂⟩ := exists_le_left_of_isCoupling ν μ hswap
      set π₂ := π₂s.map Prod.swap
      have hπ₂_le : π₂ ≤ π₁ := by
        have h1 := Measure.map_mono hπ₂s_le measurable_swap
        rwa [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq,
          Measure.map_id] at h1
      have hπ₂_fst_le : π₂.fst ≤ μ := by
        rw [Measure.fst_map_swap]; exact hπ₂s_snd_le.trans (hπ₁_fst.trans_le inf_le_left)
      have hπ₂_snd_le : π₂.snd ≤ ν := by
        rw [Measure.snd_map_swap, hπ₂s_fst]; exact inf_le_left
      have hπ₂_mass : π₂.fst univ = π₂.snd univ := by
        rw [Measure.fst_univ, Measure.snd_univ]
      have : IsFiniteMeasure π₂.fst := isFiniteMeasure_of_le μ hπ₂_fst_le
      have : IsFiniteMeasure π₂.snd := isFiniteMeasure_of_le ν hπ₂_snd_le
      have htv_tot : (μ univ - π₂.fst univ) + (ν univ - π₂.snd univ) ≤
          etvDist μ μ' + etvDist ν ν' := by
        rw [← etvDist_of_ge hπ₂_fst_le, ← etvDist_of_ge hπ₂_snd_le]
        have h2 : etvDist ν π₂.snd + etvDist μ π₂.fst ≤
            etvDist ν π₁.snd + etvDist μ π₁.fst := by
          rw [Measure.snd_map_swap, Measure.fst_map_swap]
          exact htv₂
        calc etvDist μ π₂.fst + etvDist ν π₂.snd
            = etvDist ν π₂.snd + etvDist μ π₂.fst := add_comm _ _
          _ ≤ etvDist ν π₁.snd + etvDist μ π₁.fst := h2
          _ = etvDist μ π₁.fst + etvDist ν π₁.snd := add_comm _ _
          _ ≤ etvDist μ μ' + etvDist ν ν' := htv₁
      have hW_le : TauCeti.wassersteinEDist p π₂.fst π₂.snd ≤
          eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π :=
        (TauCeti.wassersteinEDist_le ⟨rfl, rfl⟩ p).trans
          (eLpNorm_mono_measure _ (hπ₂_le.trans hπ₁_le))
      refine iInf_le_of_le π₂.fst <| iInf_le_of_le π₂.snd <|
        iInf_le_of_le hπ₂_fst_le <| iInf_le_of_le hπ₂_snd_le <| iInf_le_of_le hπ₂_mass ?_
      exact add_le_add (by gcongr) (by gcongr)
    rcases eq_or_ne b 0 with rfl | hb0
    · obtain ⟨π₀, hπ₀⟩ := TauCeti.exists_isCoupling_iff.2 hmass
      simpa using hex_le π₀ hπ₀
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      by_cases hW_top : TauCeti.wassersteinEDist p μ' ν' = ∞
      · rw [hW_top, ENNReal.mul_top hb0, add_top, top_add]; exact le_top
      have hεb : 0 < (ε : ℝ≥0∞) / b := ENNReal.div_pos (by exact_mod_cast hε.ne') hb
      obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.1
        (ENNReal.lt_add_right hW_top hεb.ne')
      refine (hex_le π hπ).trans ?_
      calc a * (etvDist μ μ' + etvDist ν ν') + b * eLpNorm (fun z ↦ edist z.1 z.2) p π
          ≤ a * (etvDist μ μ' + etvDist ν ν') +
              b * (TauCeti.wassersteinEDist p μ' ν' + (ε : ℝ≥0∞) / b) :=
            add_le_add le_rfl (mul_le_mul_right hπ_lt.le b)
        _ = a * (etvDist μ μ' + etvDist ν ν') + b * TauCeti.wassersteinEDist p μ' ν' +
              b * ((ε : ℝ≥0∞) / b) := by rw [mul_add (a := b), add_assoc]
        _ ≤ a * (etvDist μ μ' + etvDist ν ν') + b * TauCeti.wassersteinEDist p μ' ν' + ε := by
            gcongr; exact ENNReal.mul_div_le

/-- **Sub-coupling formulation**: for finite measures `μ, ν` and `b ≠ ∞`, `genWassersteinEDist`
equals the infimum over sub-couplings `IsSubCoupling π μ ν` of
`a * ((μ univ - π univ) + (ν univ - π univ)) + b * eLpNorm edist p π`. -/
theorem genWassersteinEDist_eq_iInf_isSubCoupling {X : Type*} [MeasurableSpace X] [EDist X]
    (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞) (p : ℝ≥0∞) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinEDist a b p μ ν =
      ⨅ (π : Measure (X × X)) (_ : IsSubCoupling π μ ν),
        (a * ((μ univ - π univ) + (ν univ - π univ)) +
          b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π) := by
  rw [genWassersteinEDist_eq_iInf_le a hb p μ ν]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun π hπ ↦ ?_
    refine iInf_le_of_le π.fst <| iInf_le_of_le π.snd <|
      iInf_le_of_le hπ.fst_le <| iInf_le_of_le hπ.snd_le <|
      iInf_le_of_le (Measure.fst_univ.trans Measure.snd_univ.symm) ?_
    rw [Measure.fst_univ, Measure.snd_univ]
    exact add_le_add le_rfl (mul_le_mul_right (TauCeti.wassersteinEDist_le ⟨rfl, rfl⟩ p) b)
  · refine le_iInf fun μ' ↦ le_iInf fun ν' ↦ le_iInf fun hμ' ↦ le_iInf fun hν' ↦
      le_iInf fun hmass ↦ ?_
    have : IsFiniteMeasure μ' := isFiniteMeasure_of_le μ hμ'
    rcases eq_or_ne b 0 with rfl | hb0
    · obtain ⟨π, hπ⟩ := TauCeti.exists_isCoupling_iff.2 hmass
      refine (iInf₂_le π ⟨hπ.fst_eq.le.trans hμ', hπ.snd_eq.le.trans hν'⟩).trans ?_
      rw [hπ.measure_univ_left, hπ.measure_univ_right]; simp
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      by_cases hW_top : TauCeti.wassersteinEDist p μ' ν' = ∞
      · rw [hW_top, ENNReal.mul_top hb0, add_top, top_add]; exact le_top
      have hεb : 0 < (ε : ℝ≥0∞) / b := ENNReal.div_pos (by exact_mod_cast hε.ne') hb
      obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.1
        (ENNReal.lt_add_right hW_top hεb.ne')
      have hsub : IsSubCoupling π μ ν := ⟨hπ.fst_eq.le.trans hμ', hπ.snd_eq.le.trans hν'⟩
      refine (iInf₂_le π hsub).trans ?_
      calc a * ((μ univ - π univ) + (ν univ - π univ)) + b * eLpNorm (fun z ↦ edist z.1 z.2) p π
          ≤ a * ((μ univ - μ' univ) + (ν univ - ν' univ)) +
              b * (TauCeti.wassersteinEDist p μ' ν' + (ε : ℝ≥0∞) / b) := by
            rw [hπ.measure_univ_left, hπ.measure_univ_right]
            exact add_le_add le_rfl (mul_le_mul_right hπ_lt.le b)
        _ = a * ((μ univ - μ' univ) + (ν univ - ν' univ)) +
              b * TauCeti.wassersteinEDist p μ' ν' + b * ((ε : ℝ≥0∞) / b) := by
            rw [mul_add (a := b), add_assoc]
        _ ≤ a * ((μ univ - μ' univ) + (ν univ - ν' univ)) +
              b * TauCeti.wassersteinEDist p μ' ν' + ε := by
            gcongr; exact ENNReal.mul_div_le

/-- Every sub-coupling bounds `genWassersteinEDist` from above. -/
theorem genWassersteinEDist_le_of_isSubCoupling {X : Type*} [MeasurableSpace X] [EDist X]
    {a b p : ℝ≥0∞} {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {π : Measure (X × X)} (hπ : IsSubCoupling π μ ν) :
    genWassersteinEDist a b p μ ν ≤
      a * ((μ univ - π univ) + (ν univ - π univ)) +
        b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := by
  have : IsFiniteMeasure π.fst := isFiniteMeasure_of_le μ hπ.fst_le
  have : IsFiniteMeasure π.snd := isFiniteMeasure_of_le ν hπ.snd_le
  refine (genWassersteinEDist_le (μ' := π.fst) (ν' := π.snd)
    (Measure.fst_univ.trans Measure.snd_univ.symm)).trans ?_
  rw [etvDist_of_ge hπ.fst_le, etvDist_of_ge hπ.snd_le, Measure.fst_univ, Measure.snd_univ]
  exact add_le_add le_rfl (mul_le_mul_right (TauCeti.wassersteinEDist_le ⟨rfl, rfl⟩ p) b)

/-- **Exact `p = 1`, `b = 1` bridge to `unbalancedTransportCost`**: for finite measures `μ, ν` and
jointly measurable ground extended distance `edist`,
`genWassersteinEDist a 1 1 μ ν = unbalancedTransportCost edist a μ ν`. -/
theorem genWassersteinEDist_one_eq_unbalancedTransportCost {X : Type*} [MeasurableSpace X]
    [EDist X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (a : ℝ≥0∞) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinEDist a 1 1 μ ν =
      unbalancedTransportCost (fun z : X × X ↦ edist z.1 z.2) a μ ν := by
  rw [genWassersteinEDist_eq_iInf_isSubCoupling a ENNReal.one_ne_top 1 μ ν,
    unbalancedTransportCost_def]
  refine iInf_congr fun π ↦ iInf_congr fun _ ↦ ?_
  rw [one_mul, add_comm, eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable]
  simp

/-- **Exact `p = 1` rescaled bridge to `unbalancedTransportCost`**: for `0 < b < ∞`, finite
measures `μ, ν`, and jointly measurable `edist`,
`genWassersteinEDist a b 1 μ ν = b * unbalancedTransportCost edist (a / b) μ ν`. -/
theorem genWassersteinEDist_one_eq_mul_unbalancedTransportCost {X : Type*} [MeasurableSpace X]
    [EDist X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (a : ℝ≥0∞) {b : ℝ≥0∞}
    (hb0 : 0 < b) (hb_top : b ≠ ∞) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinEDist a b 1 μ ν =
      b * unbalancedTransportCost (fun z : X × X ↦ edist z.1 z.2) (a / b) μ ν := by
  rw [genWassersteinEDist_eq_iInf_isSubCoupling a hb_top 1 μ ν, unbalancedTransportCost_def,
    ENNReal.mul_iInf_of_ne hb0.ne' hb_top]
  refine iInf_congr fun π ↦ ?_
  by_cases hπ : IsSubCoupling π μ ν
  · rw [iInf_pos hπ, iInf_pos hπ, mul_add (a := b), ← mul_assoc b (a / b),
      ENNReal.mul_div_cancel hb0.ne' hb_top, add_comm,
      eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable]
    simp
  · rw [iInf_neg hπ, iInf_neg hπ, ENNReal.mul_top hb0.ne']

end SubCouplingEquiv

/-! ### 3. Attainment, metric axioms, Hölder comparisons, and Polish separation -/

section AttainmentAndMetric

private lemma lowerSemicontinuous_const_mul_ennreal (c : ℝ≥0∞) :
    LowerSemicontinuous fun t : ℝ≥0∞ ↦ c * t := by
  rcases eq_or_ne c ∞ with rfl | hc
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    rcases eq_or_ne y ∞ with rfl | hy
    · simp [isClosed_univ]
    · have heq : (fun t : ℝ≥0∞ ↦ ∞ * t) ⁻¹' Iic y = {(0 : ℝ≥0∞)} := by
        ext t
        rcases eq_or_ne t 0 with rfl | ht0
        · simp
        · simp [ENNReal.top_mul ht0, hy, ht0]
      rw [heq]
      exact isClosed_singleton
  · exact (ENNReal.continuous_const_mul hc).lowerSemicontinuous

private lemma measure_le_iff_forall_lintegral_le {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    ν ≤ μ ↔ ∀ f : X →ᵇ ℝ≥0, ∫⁻ x, f x ∂ν ≤ ∫⁻ x, f x ∂μ := by
  refine ⟨fun h f ↦ lintegral_mono' h le_rfl, fun h ↦ ?_⟩
  have hclosed : ∀ F : Set X, IsClosed F → ν F ≤ μ F := fun F hF ↦
    le_of_tendsto_of_tendsto (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF ν)
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF μ)
      (.of_forall fun n ↦ h _)
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top ν A),
    hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ A)]
  exact iSup₂_mono fun K hK ↦ iSup_mono fun hKc ↦ hclosed K hKc

/-- **Existence of an optimal sub-coupling on Polish spaces**: for `b ≠ ∞`, `0 < p < ∞`, and
finite Borel measures `μ, ν` on a Polish pseudometric space, there exists a sub-coupling `π`
attaining `genWassersteinEDist a b p μ ν`. -/
theorem exists_isSubCoupling_eq_genWassersteinEDist {X : Type*}
    [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ π : Measure (X × X), IsSubCoupling π μ ν ∧
      a * ((μ univ - π univ) + (ν univ - π univ)) +
        b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π =
      genWassersteinEDist a b p μ ν := by
  set S : Set (FiniteMeasure (X × X)) :=
    {π | IsSubCoupling (π : Measure (X × X)) μ ν}
  have h0S : (0 : FiniteMeasure (X × X)) ∈ S := by
    simpa [S] using isSubCoupling_zero μ ν
  have hclosed : IsClosed S := by
    have hS_eq : S =
        (⋂ f : X →ᵇ ℝ≥0, {π : FiniteMeasure (X × X) |
          ∫⁻ x, f x ∂((π.map Prod.fst : FiniteMeasure X) : Measure X) ≤ ∫⁻ x, f x ∂μ}) ∩
        (⋂ f : X →ᵇ ℝ≥0, {π : FiniteMeasure (X × X) |
          ∫⁻ x, f x ∂((π.map Prod.snd : FiniteMeasure X) : Measure X) ≤ ∫⁻ x, f x ∂ν}) := by
      ext π
      have h1 : (π : Measure (X × X)).fst ≤ μ ↔
          ∀ f : X →ᵇ ℝ≥0,
            ∫⁻ x, f x ∂((π.map Prod.fst : FiniteMeasure X) : Measure X) ≤ ∫⁻ x, f x ∂μ := by
        rw [FiniteMeasure.toMeasure_map, ← Measure.fst]
        exact measure_le_iff_forall_lintegral_le _ _
      have h2 : (π : Measure (X × X)).snd ≤ ν ↔
          ∀ f : X →ᵇ ℝ≥0,
            ∫⁻ x, f x ∂((π.map Prod.snd : FiniteMeasure X) : Measure X) ≤ ∫⁻ x, f x ∂ν := by
        rw [FiniteMeasure.toMeasure_map, ← Measure.snd]
        exact measure_le_iff_forall_lintegral_le _ _
      exact ⟨fun ⟨hf, hs⟩ ↦ ⟨mem_iInter.2 (h1.1 hf), mem_iInter.2 (h2.1 hs)⟩,
        fun ⟨hf, hs⟩ ↦ ⟨h1.2 (mem_iInter.1 hf), h2.2 (mem_iInter.1 hs)⟩⟩
    rw [hS_eq]
    refine (isClosed_iInter fun f ↦ ?_).inter (isClosed_iInter fun f ↦ ?_)
    · exact isClosed_le ((FiniteMeasure.continuous_lintegral_boundedContinuousFunction f).comp
        (FiniteMeasure.continuous_map continuous_fst)) continuous_const
    · exact isClosed_le ((FiniteMeasure.continuous_lintegral_boundedContinuousFunction f).comp
        (FiniteMeasure.continuous_map continuous_snd)) continuous_const
  have htight : IsTightMeasureSet {(π : Measure (X × X)) | π ∈ S} := by
    have hdom : ∀ {T : Set (Measure X)} (ρ : Measure X) [IsFiniteMeasure ρ],
        (∀ m ∈ T, m ≤ ρ) → IsTightMeasureSet T := fun ρ _ hle ↦
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun ε hε ↦ by
        obtain ⟨K, hK, hρK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
          (isTightMeasureSet_singleton (μ := ρ)) ε hε
        exact ⟨K, hK, fun m hm ↦ (hle m hm Kᶜ).trans (hρK ρ rfl)⟩
    exact IsTightMeasureSet.prodMk
      (hdom μ fun _ ⟨_, ⟨_, hπS, h1⟩, h2⟩ ↦ h2 ▸ h1 ▸ hπS.fst_le)
      (hdom ν fun _ ⟨_, ⟨_, hπS, h1⟩, h2⟩ ↦ h2 ▸ h1 ▸ hπS.snd_le)
  let μf : FiniteMeasure X := ⟨μ, inferInstance⟩
  have hmass : ∀ π ∈ S, π.mass ≤ μf.mass := fun π hπS ↦ by
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
    exact Measure.fst_univ.symm.trans_le (hπS.fst_le univ)
  have hcomp : IsCompact S := by
    rw [← hclosed.closure_eq]
    exact TauCeti.isCompact_closure_of_isTightMeasureSet_of_mass_le htight hmass
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  set Φ : FiniteMeasure (X × X) → ℝ≥0∞ := fun π ↦
    a * ((μ univ - (π : Measure (X × X)) univ) + (ν univ - (π : Measure (X × X)) univ)) +
      b * (∫⁻ z : X × X, edist z.1 z.2 ^ p.toReal ∂(π : Measure (X × X))) ^ p.toReal⁻¹
  have hΦ_eq : ∀ π : FiniteMeasure (X × X), Φ π =
      a * ((μ univ - (π : Measure (X × X)) univ) + (ν univ - (π : Measure (X × X)) univ)) +
        b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (π : Measure (X × X)) := fun π ↦ by
    simp only [Φ, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      measurable_edist.aestronglyMeasurable, eNorm_eq_self, one_div]
  have hcont_u : Continuous fun π : FiniteMeasure (X × X) ↦
      (μ univ - (π : Measure (X × X)) univ) + (ν univ - (π : Measure (X × X)) univ) := by
    have hmass_cont : Continuous fun π : FiniteMeasure (X × X) ↦ (π : Measure (X × X)) univ := by
      have heq : (fun π : FiniteMeasure (X × X) ↦ (π : Measure (X × X)) univ) =
          fun π ↦ (π.mass : ℝ≥0∞) := funext fun π ↦ FiniteMeasure.ennreal_mass.symm
      rw [heq]
      exact ENNReal.continuous_coe.comp FiniteMeasure.continuous_mass
    exact ((ENNReal.continuous_sub_left (measure_ne_top μ univ)).comp hmass_cont).add
      ((ENNReal.continuous_sub_left (measure_ne_top ν univ)).comp hmass_cont)
  have hlsc : LowerSemicontinuous Φ := by
    refine LowerSemicontinuous.add
      ((lowerSemicontinuous_const_mul_ennreal a).comp hcont_u) ?_
    have hlsc_int : LowerSemicontinuous fun π : FiniteMeasure (X × X) ↦
        ∫⁻ z : X × X, edist z.1 z.2 ^ p.toReal ∂(π : Measure (X × X)) :=
      TauCeti.lowerSemicontinuous_lintegral_finiteMeasure
        (ENNReal.continuous_rpow_const.comp continuous_edist).lowerSemicontinuous
    exact (ENNReal.continuous_const_mul hb).comp_lowerSemicontinuous
      (ENNReal.continuous_rpow_const.comp_lowerSemicontinuous hlsc_int
        (ENNReal.monotone_rpow_of_nonneg (inv_nonneg.2 hr.le)))
      (fun _ _ h ↦ mul_le_mul_right h b)
  obtain ⟨π₀, hπ₀S, hmin⟩ := (hlsc.lowerSemicontinuousOn S).exists_isMinOn ⟨0, h0S⟩ hcomp
  refine ⟨(π₀ : Measure (X × X)), hπ₀S,
    le_antisymm ?_ (genWassersteinEDist_le_of_isSubCoupling hπ₀S)⟩
  rw [← hΦ_eq π₀, genWassersteinEDist_eq_iInf_isSubCoupling a hb p μ ν]
  refine le_iInf₂ fun π hπ ↦ ?_
  have : IsFiniteMeasure π :=
    ⟨(Measure.fst_univ.symm.trans_le (hπ.fst_le univ)).trans_lt (measure_lt_top μ univ)⟩
  let πf : FiniteMeasure (X × X) := ⟨π, inferInstance⟩
  have hle : Φ π₀ ≤ Φ πf := hmin hπ
  rwa [hΦ_eq πf] at hle

/-- **Existence of optimal dominated sub-measures on Polish spaces**: for `b ≠ ∞`, `0 < p < ∞`,
and finite Borel measures `μ, ν` on a Polish pseudometric space, there exist `μ' ≤ μ` and `ν' ≤ ν`
with `μ' univ = ν' univ` attaining `genWassersteinEDist a b p μ ν`. -/
theorem exists_le_eq_genWassersteinEDist {X : Type*}
    [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ μ' ν' : Measure X, μ' ≤ μ ∧ ν' ≤ ν ∧ μ' univ = ν' univ ∧
      a * ((μ univ - μ' univ) + (ν univ - ν' univ)) + b * TauCeti.wassersteinEDist p μ' ν' =
        genWassersteinEDist a b p μ ν := by
  obtain ⟨π, hπ, hπ_eq⟩ := exists_isSubCoupling_eq_genWassersteinEDist a hb hp0 hp_top μ ν
  refine ⟨π.fst, π.snd, hπ.fst_le, hπ.snd_le, Measure.fst_univ.trans Measure.snd_univ.symm, ?_⟩
  refine le_antisymm ?_ ?_
  · rw [Measure.fst_univ, Measure.snd_univ, ← hπ_eq]
    exact add_le_add le_rfl (mul_le_mul_right (TauCeti.wassersteinEDist_le ⟨rfl, rfl⟩ p) b)
  · have : IsFiniteMeasure π.fst := isFiniteMeasure_of_le μ hπ.fst_le
    have : IsFiniteMeasure π.snd := isFiniteMeasure_of_le ν hπ.snd_le
    refine (genWassersteinEDist_le (μ' := π.fst) (ν' := π.snd)
      (Measure.fst_univ.trans Measure.snd_univ.symm)).trans_eq ?_
    rw [etvDist_of_ge hπ.fst_le, etvDist_of_ge hπ.snd_le]

private lemma compProd_mono_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ μ₂ : Measure α} [SFinite μ₁] [SFinite μ₂] (h : μ₁ ≤ μ₂)
    (κ : Kernel α β) [IsSFiniteKernel κ] :
    μ₁ ⊗ₘ κ ≤ μ₂ ⊗ₘ κ :=
  Measure.le_iff.2 fun _ hs ↦ by
    rw [Measure.compProd_apply hs, Measure.compProd_apply hs]; exact lintegral_mono' h le_rfl

private lemma ennreal_sub_mass_triangle {m r n r₁ r₂ s : ℝ≥0∞}
    (hm_top : m ≠ ∞) (hr_top : r ≠ ∞) (hn_top : n ≠ ∞)
    (hr₁_m : r₁ ≤ m) (hr₁_r : r₁ ≤ r) (hr₂_r : r₂ ≤ r) (hr₂_n : r₂ ≤ n)
    (hs₁ : s ≤ r₁) (hs₂ : s ≤ r₂) (hadd : r₁ + r₂ ≤ s + r) :
    (m - s) + (n - s) ≤ ((m - r₁) + (r - r₁)) + ((r - r₂) + (n - r₂)) := by
  have hr₁_top : r₁ ≠ ∞ := (lt_of_le_of_lt hr₁_r hr_top.lt_top).ne
  have hr₂_top : r₂ ≠ ∞ := (lt_of_le_of_lt hr₂_r hr_top.lt_top).ne
  have hs_top : s ≠ ∞ := (lt_of_le_of_lt hs₁ hr₁_top.lt_top).ne
  rw [← ENNReal.ofReal_toReal hm_top, ← ENNReal.ofReal_toReal hn_top,
    ← ENNReal.ofReal_toReal hr_top, ← ENNReal.ofReal_toReal hr₁_top,
    ← ENNReal.ofReal_toReal hr₂_top, ← ENNReal.ofReal_toReal hs_top]
  have _ := ENNReal.toReal_mono hm_top (hs₁.trans hr₁_m)
  have _ := ENNReal.toReal_mono hn_top (hs₂.trans hr₂_n)
  have _ := ENNReal.toReal_mono hm_top hr₁_m; have _ := ENNReal.toReal_mono hr_top hr₁_r
  have _ := ENNReal.toReal_mono hr_top hr₂_r; have _ := ENNReal.toReal_mono hn_top hr₂_n
  have hadd' : r₁.toReal + r₂.toReal ≤ s.toReal + r.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hs_top, hr_top⟩) hadd
    rwa [ENNReal.toReal_add hr₁_top hr₂_top, ENNReal.toReal_add hs_top hr_top] at h
  repeat rw [← ENNReal.ofReal_sub _ (by positivity)]
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Triangle inequality** for `genWassersteinEDist` across finite measures of arbitrary total
masses on a standard Borel extended pseudometric space (`1 ≤ p`, `b ≠ ∞`). -/
theorem genWassersteinEDist_triangle {X : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (μ ν ρ : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    genWassersteinEDist a b p μ ρ ≤
      genWassersteinEDist a b p μ ν + genWassersteinEDist a b p ν ρ := by
  rw [genWassersteinEDist_eq_iInf_isSubCoupling a hb p μ ν]
  simp only [ENNReal.iInf_add]
  refine le_iInf₂ fun π₁₂ h₁₂ ↦ ?_
  rw [genWassersteinEDist_eq_iInf_isSubCoupling a hb p ν ρ]
  simp only [ENNReal.add_iInf]
  refine le_iInf₂ fun π₂₃ h₂₃ ↦ ?_
  rcases isEmpty_or_nonempty X with hX | hX
  · refine (genWassersteinEDist_le_of_isSubCoupling (isSubCoupling_zero μ ρ)).trans ?_
    simp [Measure.eq_zero_of_isEmpty μ, Measure.eq_zero_of_isEmpty ρ]
  have : IsFiniteMeasure π₁₂ :=
    ⟨(Measure.fst_univ.symm.trans_le (h₁₂.fst_le univ)).trans_lt (measure_lt_top _ _)⟩
  have : IsFiniteMeasure π₂₃ :=
    ⟨(Measure.fst_univ.symm.trans_le (h₂₃.fst_le univ)).trans_lt (measure_lt_top _ _)⟩
  set ν₁ := π₁₂.snd; set ν₂ := π₂₃.fst; set σ := ν₁ ⊓ ν₂; set ϖ := π₁₂.map Prod.swap
  have : IsFiniteMeasure ν₁ := isFiniteMeasure_of_le ν h₁₂.snd_le
  have : IsFiniteMeasure ν₂ := isFiniteMeasure_of_le ν h₂₃.fst_le
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le ν₁ inf_le_left
  have : IsFiniteMeasure ϖ := Measure.isFiniteMeasure_map π₁₂ Prod.swap
  set π₁₂' := (σ ⊗ₘ ϖ.condKernel).map Prod.swap
  set π₂₃' := σ ⊗ₘ π₂₃.condKernel
  have h12_le : π₁₂' ≤ π₁₂ := by
    have hle : σ ≤ ϖ.fst := (Measure.fst_map_swap (ρ := π₁₂)).symm ▸ inf_le_left
    have hcomp_le := (compProd_mono_left hle ϖ.condKernel).trans_eq
      (Measure.disintegrate ϖ ϖ.condKernel)
    have hswap : ϖ.map Prod.swap = π₁₂ := by
      simp [ϖ, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq]
    exact hswap ▸ Measure.map_mono hcomp_le measurable_swap
  have h23_le : π₂₃' ≤ π₂₃ :=
    (compProd_mono_left (inf_le_right : σ ≤ π₂₃.fst) π₂₃.condKernel).trans_eq
      (Measure.disintegrate π₂₃ π₂₃.condKernel)
  have : IsFiniteMeasure π₂₃' := isFiniteMeasure_of_le π₂₃ h23_le
  have h12_snd : π₁₂'.snd = σ := by rw [Measure.snd_map_swap, Measure.fst_compProd]
  obtain ⟨γ, hγ₁₂, hγ₂₃⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right π₁₂' π₂₃'
    (h12_snd.trans (Measure.fst_compProd σ π₂₃.condKernel).symm)
  set π₁₃ := γ.map (Prod.map id Prod.snd)
  have hsub13 : IsSubCoupling π₁₃ μ ρ :=
    ⟨(Measure.fst_map_prodMap_id_snd hγ₁₂).le.trans
        ((Measure.fst_mono h12_le).trans h₁₂.fst_le),
     (Measure.snd_map_prodMap_id_snd hγ₂₃).le.trans
        ((Measure.snd_mono h23_le).trans h₂₃.snd_le)⟩
  have h13_univ : π₁₃ univ = σ univ := by
    rw [← Measure.fst_univ, Measure.fst_map_prodMap_id_snd hγ₁₂, Measure.fst_univ,
      ← Measure.snd_univ, h12_snd]
  have heLp_le : eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π₁₃ ≤
      eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π₁₂ +
        eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π₂₃ :=
    (eLpNorm_map_prodMap_id_snd_le hp hγ₁₂ hγ₂₃ hd hd hd
      fun x y z ↦ edist_triangle x y z).trans
      (add_le_add (eLpNorm_mono_measure _ h12_le) (eLpNorm_mono_measure _ h23_le))
  have hσ_add : ν₁ univ + ν₂ univ ≤ σ univ + ν univ := by
    set P := ν₁ - σ
    set N := ν₂ - σ
    have hP : σ + P = ν₁ := by rw [add_comm]; exact Measure.sub_add_cancel_of_le inf_le_left
    have hN : σ + N = ν₂ := by rw [add_comm]; exact Measure.sub_add_cancel_of_le inf_le_right
    obtain ⟨H, hH, hPH, hNHc⟩ := ProbabilityTheory.mutuallySingular_sub_inf (μ := ν₁) (ν := ν₂)
    have hPu : P univ = P Hᶜ := by rw [← measure_add_measure_compl hH (μ := P), hPH, zero_add]
    have hNu : N univ = N H := by rw [← measure_add_measure_compl hH (μ := N), hNHc, add_zero]
    have h1 : σ Hᶜ + P Hᶜ ≤ ν Hᶜ := by rw [← add_apply, hP]; exact h₁₂.snd_le Hᶜ
    have h2 : σ H + N H ≤ ν H := by rw [← add_apply, hN]; exact h₂₃.fst_le H
    calc ν₁ univ + ν₂ univ
        = (σ univ + P univ) + (σ univ + N univ) := by rw [← hP, ← hN, add_apply, add_apply]
      _ = σ univ + ((σ H + N H) + (σ Hᶜ + P Hᶜ)) := by
          rw [hPu, hNu, ← measure_add_measure_compl hH (μ := σ)]
          abel
      _ ≤ σ univ + (ν H + ν Hᶜ) := add_le_add le_rfl (add_le_add h2 h1)
      _ = σ univ + ν univ := by rw [measure_add_measure_compl hH]
  have hmass_ineq :
      (μ univ - π₁₃ univ) + (ρ univ - π₁₃ univ) ≤
        ((μ univ - π₁₂ univ) + (ν univ - π₁₂ univ)) +
          ((ν univ - π₂₃ univ) + (ρ univ - π₂₃ univ)) := by
    have h12u : π₁₂ univ = ν₁ univ := Measure.snd_univ.symm
    have h23u : π₂₃ univ = ν₂ univ := Measure.fst_univ.symm
    rw [h13_univ, h12u, h23u]
    exact ennreal_sub_mass_triangle (measure_ne_top μ univ) (measure_ne_top ν univ)
      (measure_ne_top ρ univ) (by rw [← h12u, ← Measure.fst_univ]; exact h₁₂.fst_le univ)
      (h₁₂.snd_le univ) (h₂₃.fst_le univ)
      (by rw [← h23u, ← Measure.snd_univ]; exact h₂₃.snd_le univ)
      ((inf_le_left : σ ≤ ν₁) univ) ((inf_le_right : σ ≤ ν₂) univ) hσ_add
  calc genWassersteinEDist a b p μ ρ
      ≤ a * ((μ univ - π₁₃ univ) + (ρ univ - π₁₃ univ)) +
          b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π₁₃ :=
        genWassersteinEDist_le_of_isSubCoupling hsub13
    _ ≤ a * (((μ univ - π₁₂ univ) + (ν univ - π₁₂ univ)) +
            ((ν univ - π₂₃ univ) + (ρ univ - π₂₃ univ))) +
          b * (eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π₁₂ +
            eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π₂₃) :=
        add_le_add (by gcongr) (by gcongr)
    _ = (a * ((μ univ - π₁₂ univ) + (ν univ - π₁₂ univ)) +
          b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π₁₂) +
        (a * ((ν univ - π₂₃ univ) + (ρ univ - π₂₃ univ)) +
          b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π₂₃) := by
        rw [mul_add (a := a), mul_add (a := b)]; abel

/-- **Hölder comparison (`p = 1` vs `p ≥ 1`, parameter-shift form)**: for `1 ≤ p < ∞` and `b ≠ ∞`,
`W_1^{a,b}(μ, ν) ≤ W_p^{a, b * min(μ(X), ν(X))^{1 - 1/p}}(μ, ν)`. -/
theorem genWassersteinEDist_one_le_of_mul_rpow {X : Type*} [MeasurableSpace X] [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinEDist a b 1 μ ν ≤
      genWassersteinEDist a (b * min (μ univ) (ν univ) ^ (1 - p.toReal⁻¹)) p μ ν := by
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hexp : 0 ≤ 1 - p.toReal⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hp1)
  have hm_top : min (μ univ) (ν univ) ^ (1 - p.toReal⁻¹) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hexp
      ((min_le_left _ _).trans_lt (measure_lt_top μ univ)).ne
  rw [genWassersteinEDist_eq_iInf_isSubCoupling a hb 1 μ ν,
    genWassersteinEDist_eq_iInf_isSubCoupling a (ENNReal.mul_ne_top hb hm_top) p μ ν]
  refine iInf₂_mono fun π hπ ↦ add_le_add le_rfl ?_
  have hπ_le : π univ ≤ min (μ univ) (ν univ) :=
    le_min (Measure.fst_univ.symm.trans_le (hπ.fst_le univ))
      (Measure.snd_univ.symm.trans_le (hπ.snd_le univ))
  calc b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π
      ≤ b * (eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π *
          π univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)) :=
        mul_le_mul_right (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hd.aestronglyMeasurable) b
    _ = b * (π univ ^ (1 - p.toReal⁻¹) * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π) := by
        simp [one_div, mul_comm]
    _ ≤ b * min (μ univ) (ν univ) ^ (1 - p.toReal⁻¹) *
          eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := by
        rw [mul_assoc]
        gcongr

/-- **Hölder comparison (`p = 1` vs `p ≥ 1`, same-parameter form)**: for `1 ≤ p < ∞` and `b ≠ ∞`,
`W_1^{a,b}(μ, ν) ≤ max 1 (min(μ(X), ν(X))^{1 - 1/p}) * W_p^{a,b}(μ, ν)`. -/
theorem genWassersteinEDist_one_le {X : Type*} [MeasurableSpace X] [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinEDist a b 1 μ ν ≤
      max 1 (min (μ univ) (ν univ) ^ (1 - p.toReal⁻¹)) * genWassersteinEDist a b p μ ν := by
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  set M := min (μ univ) (ν univ) ^ (1 - p.toReal⁻¹)
  have hM_top : M ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ hp1))
      ((min_le_left _ _).trans_lt (measure_lt_top μ univ)).ne
  have hC0 : max 1 M ≠ 0 := (zero_lt_one.trans_le (le_max_left 1 M)).ne'
  have hC_top : max 1 M ≠ ∞ := max_lt_iff.2 ⟨ENNReal.one_lt_top, hM_top.lt_top⟩ |>.ne
  refine (genWassersteinEDist_one_le_of_mul_rpow hd a hb hp hp_top μ ν).trans ?_
  rw [genWassersteinEDist_eq_iInf_isSubCoupling a (ENNReal.mul_ne_top hb hM_top) p μ ν,
    genWassersteinEDist_eq_iInf_isSubCoupling a hb p μ ν,
    ENNReal.mul_iInf_of_ne hC0 hC_top]
  refine le_iInf fun π ↦ ?_
  by_cases hπ : IsSubCoupling π μ ν
  · rw [iInf_pos hπ]
    refine iInf_le_of_le π <| iInf_le_of_le hπ ?_
    rw [mul_add (a := max 1 M)]
    refine add_le_add ?_ ?_
    · simpa using mul_le_mul_left (le_max_left 1 M)
        (a * ((μ univ - π univ) + (ν univ - π univ)))
    · calc b * M * eLpNorm (fun z ↦ edist z.1 z.2) p π
          = M * (b * eLpNorm (fun z ↦ edist z.1 z.2) p π) := by ac_rfl
        _ ≤ max 1 M * (b * eLpNorm (fun z ↦ edist z.1 z.2) p π) :=
            mul_le_mul_left (le_max_right 1 M) _
  · rw [iInf_neg hπ, ENNReal.mul_top hC0]; exact le_top

private lemma mul_eLpNorm_le_mul_rpow_of_ae_le {α : Type*} [MeasurableSpace α]
    {f : α → ℝ≥0∞} (hf : Measurable f) {π : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {b D : ℝ≥0∞} (hae : ∀ᵐ z ∂π, f z ≤ D) :
    b * eLpNorm f p π ≤ (b * D) ^ (1 - p.toReal⁻¹) * (b * eLpNorm f 1 π) ^ p.toReal⁻¹ := by
  set θ : ℝ := p.toReal⁻¹
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hθ_pos : 0 < θ := inv_pos.2 hp_pos
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 (inv_le_one_of_one_le₀ hp1)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hp).ne' hp_top
    hf.aestronglyMeasurable, eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  simp only [eNorm_eq_self, one_div]
  have hint_le : ∫⁻ z, f z ^ p.toReal ∂π ≤ D ^ (p.toReal - 1) * ∫⁻ z, f z ∂π := by
    rw [← lintegral_const_mul _ hf]
    refine lintegral_mono_ae (hae.mono fun z hz ↦ ?_)
    have hsub : 0 ≤ p.toReal - 1 := sub_nonneg.2 hp1
    calc f z ^ p.toReal = f z ^ (p.toReal - 1 + 1) := by ring_nf
      _ = f z ^ (p.toReal - 1) * f z := by
          rw [ENNReal.rpow_add_of_nonneg (p.toReal - 1) 1 hsub zero_le_one, ENNReal.rpow_one]
      _ ≤ D ^ (p.toReal - 1) * f z := mul_le_mul_left (ENNReal.rpow_le_rpow hz hsub) _
  calc b * (∫⁻ z, f z ^ p.toReal ∂π) ^ θ
      ≤ b * (D ^ (p.toReal - 1) * ∫⁻ z, f z ∂π) ^ θ :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hint_le hθ_pos.le) b
    _ = b ^ (1 - θ + θ) * (D ^ (1 - θ) * (∫⁻ z, f z ∂π) ^ θ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ_pos.le, ← ENNReal.rpow_mul,
          show (p.toReal - 1) * θ = 1 - θ by simp [θ, sub_mul, mul_inv_cancel₀ hp_pos.ne']]
        simp
    _ = (b * D) ^ (1 - θ) * (b * ∫⁻ z, f z ∂π) ^ θ := by
        rw [ENNReal.rpow_add_of_nonneg (1 - θ) θ h1θ hθ_pos.le,
          ENNReal.mul_rpow_of_nonneg b D h1θ, ENNReal.mul_rpow_of_nonneg b _ hθ_pos.le]
        ac_rfl

/-- **Bounded-diameter reverse comparison**: when `μ` and `ν` are supported on a measurable set `s`
of `edist`-diameter at most `D`, `W_p^{a,b}` is controlled by `(W_1^{a,b})^{1/p}`. -/
theorem genWassersteinEDist_le_of_edist_le {X : Type*} [MeasurableSpace X] [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set X} (hs : MeasurableSet s)
    (hμs : μ sᶜ = 0) (hνs : ν sᶜ = 0) {D : ℝ≥0∞} (hD_top : D ≠ ∞)
    (hD : ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ D) :
    genWassersteinEDist a b p μ ν ≤
      ((a * (μ univ + ν univ)) ^ (1 - p.toReal⁻¹) + (b * D) ^ (1 - p.toReal⁻¹)) *
        genWassersteinEDist a b 1 μ ν ^ p.toReal⁻¹ := by
  set θ : ℝ := p.toReal⁻¹
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hθ_pos : 0 < θ := inv_pos.2 hp_pos
  have h1θ : 0 ≤ 1 - θ :=
    sub_nonneg.2 (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp))
  set C := (a * (μ univ + ν univ)) ^ (1 - θ) + (b * D) ^ (1 - θ)
  have hC_top : C ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg h1θ
      (ENNReal.mul_ne_top ha (ENNReal.add_ne_top.2 ⟨measure_ne_top μ univ, measure_ne_top ν univ⟩)),
     ENNReal.rpow_ne_top_of_nonneg h1θ (ENNReal.mul_ne_top hb hD_top)⟩
  rcases eq_or_ne C 0 with hC0 | hC0
  · rw [hC0, zero_mul]
    rw [add_eq_zero, ENNReal.rpow_eq_zero_iff, ENNReal.rpow_eq_zero_iff] at hC0
    have hθ1 : θ = 1 → False := fun h1 ↦ by simp [h1] at hC0
    have h1θ_pos : 0 < 1 - θ := lt_of_le_of_ne h1θ (sub_ne_zero.2 (Ne.symm hθ1)).symm
    have ha0 : a * (μ univ + ν univ) = 0 :=
      (hC0.1.resolve_right fun h ↦ h.2.not_gt h1θ_pos).1
    rcases mul_eq_zero.1 ha0 with rfl | hμν0
    · exact (genWassersteinEDist_le_of_isSubCoupling (isSubCoupling_zero μ ν)).trans_eq (by simp)
    · rw [add_eq_zero] at hμν0
      have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.1 hμν0.1
      have hν0 : ν = 0 := Measure.measure_univ_eq_zero.1 hμν0.2
      subst hμ0 hν0
      exact (genWassersteinEDist_le_of_isSubCoupling (isSubCoupling_zero 0 0)).trans_eq (by simp)
  have hpw : ∀ π, IsSubCoupling π μ ν →
      genWassersteinEDist a b p μ ν ≤
        C * (a * ((μ univ - π univ) + (ν univ - π univ)) +
          b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π) ^ θ := fun π hπ ↦ by
    have hπ_compl : π (s ×ˢ s)ᶜ = 0 := by
      have hsub : (s ×ˢ s)ᶜ ⊆ (sᶜ ×ˢ univ) ∪ (univ ×ˢ sᶜ) := by
        rintro ⟨x, y⟩ hxy
        exact (not_and_or.1 hxy).imp (fun hx ↦ ⟨hx, trivial⟩) (fun hy ↦ ⟨trivial, hy⟩)
      refine nonpos_iff_eq_zero.1 ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
      have h1 : π (sᶜ ×ˢ univ) ≤ μ sᶜ := by
        rw [show (sᶜ ×ˢ univ : Set (X × X)) = Prod.fst ⁻¹' sᶜ by ext; simp,
          ← Measure.fst_apply hs.compl]
        exact hπ.fst_le sᶜ
      have h2 : π (univ ×ˢ sᶜ) ≤ ν sᶜ := by
        rw [show (univ ×ˢ sᶜ : Set (X × X)) = Prod.snd ⁻¹' sᶜ by ext; simp,
          ← Measure.snd_apply hs.compl]
        exact hπ.snd_le sᶜ
      simpa [hμs, hνs] using add_le_add h1 h2
    have hae_D : ∀ᵐ z ∂π, edist z.1 z.2 ≤ D := by
      rw [ae_iff]
      refine nonpos_iff_eq_zero.1 ((measure_mono ?_).trans_eq hπ_compl)
      rintro z (hz : ¬edist z.1 z.2 ≤ D) hzs
      exact hz (hD z.1 hzs.1 z.2 hzs.2)
    set A := a * ((μ univ - π univ) + (ν univ - π univ))
    set B₁ := b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π
    have hA_le : A ≤ a * (μ univ + ν univ) :=
      mul_le_mul_right (add_le_add tsub_le_self tsub_le_self) a
    have hA_pow : A ≤ (a * (μ univ + ν univ)) ^ (1 - θ) * (A + B₁) ^ θ := by
      calc A = A ^ (1 - θ + θ) := by simp
        _ = A ^ (1 - θ) * A ^ θ := ENNReal.rpow_add_of_nonneg (1 - θ) θ h1θ hθ_pos.le
        _ ≤ (a * (μ univ + ν univ)) ^ (1 - θ) * (A + B₁) ^ θ :=
            mul_le_mul (ENNReal.rpow_le_rpow hA_le h1θ)
              (ENNReal.rpow_le_rpow le_self_add hθ_pos.le) (by positivity) (by positivity)
    have hB_pow : b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π ≤
        (b * D) ^ (1 - θ) * (A + B₁) ^ θ :=
      (mul_eLpNorm_le_mul_rpow_of_ae_le hd hp hp_top hae_D).trans
        (mul_le_mul_right (ENNReal.rpow_le_rpow le_add_self hθ_pos.le) _)
    refine (genWassersteinEDist_le_of_isSubCoupling hπ).trans ?_
    exact (add_le_add hA_pow hB_pow).trans_eq (add_mul _ _ _).symm
  rw [genWassersteinEDist_eq_iInf_isSubCoupling a hb 1 μ ν]
  set I := ⨅ (π : Measure (X × X)) (_ : IsSubCoupling π μ ν),
    (a * ((μ univ - π univ) + (ν univ - π univ)) +
      b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π)
  set J := ⨅ (π : Measure (X × X)) (_ : IsSubCoupling π μ ν),
    (a * ((μ univ - π univ) + (ν univ - π univ)) +
      b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π) ^ θ
  have hrpow_iInf : I ^ θ = J := by
    refine le_antisymm (le_iInf₂ fun π hπ ↦ ENNReal.rpow_le_rpow (iInf₂_le π hπ) hθ_pos.le) ?_
    have hIJ : J ^ θ⁻¹ ≤ I := le_iInf₂ fun π hπ ↦
      (ENNReal.rpow_le_rpow (iInf₂_le π hπ) (inv_nonneg.2 hθ_pos.le)).trans_eq
        (ENNReal.rpow_rpow_inv hθ_pos.ne' _)
    calc J = (J ^ θ⁻¹) ^ θ := (ENNReal.rpow_inv_rpow hθ_pos.ne' J).symm
      _ ≤ I ^ θ := ENNReal.rpow_le_rpow hIJ hθ_pos.le
  rw [hrpow_iInf, ENNReal.mul_iInf_of_ne hC0 hC_top]
  refine le_iInf fun π ↦ ?_
  by_cases hπ : IsSubCoupling π μ ν
  · rw [iInf_pos hπ]; exact hpw π hπ
  · rw [iInf_neg hπ, ENNReal.mul_top hC0]; exact le_top

/-- **Global `W_p^{a,b}` upper bound by `W_1^{a,b}` via distance truncation**: for `a < ∞`,
`0 < b < ∞`, and `1 ≤ p < ∞`, truncating any sub-coupling to `{edist ≤ 2a/b}` bounds
`W_p^{a,b}(μ, ν)` globally in terms of `W_1^{a,b}(μ, ν)` without any support diameter hypothesis. -/
theorem genWassersteinEDist_le_add_rpow_one {X : Type*} [MeasurableSpace X] [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {a b : ℝ≥0∞} (ha_top : a ≠ ∞)
    (hb0 : 0 < b) (hb_top : b ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinEDist a b p μ ν ≤
      genWassersteinEDist a b 1 μ ν +
        (2 * a) ^ (1 - p.toReal⁻¹) * genWassersteinEDist a b 1 μ ν ^ p.toReal⁻¹ := by
  set θ : ℝ := p.toReal⁻¹
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hθ_pos : 0 < θ := inv_pos.2 hp_pos
  have hθ_le : θ ≤ 1 := inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp)
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ_le
  set E : Set (X × X) := {z | edist z.1 z.2 ≤ 2 * a / b}
  have hE : MeasurableSet E := hd measurableSet_Iic
  have hpw : ∀ π, IsSubCoupling π μ ν →
      genWassersteinEDist a b p μ ν ≤
        (a * ((μ univ - π univ) + (ν univ - π univ)) +
          b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π) +
        (2 * a) ^ (1 - θ) *
          (a * ((μ univ - π univ) + (ν univ - π univ)) +
            b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π) ^ θ := fun π hπ ↦ by
    have : IsFiniteMeasure π :=
      ⟨(Measure.fst_univ.symm.trans_le (hπ.fst_le univ)).trans_lt (measure_lt_top μ univ)⟩
    set π' := π.restrict E
    have hπ'_le : π' ≤ π := Measure.restrict_le_self
    have hπ'_sub : IsSubCoupling π' μ ν := ⟨(Measure.fst_mono hπ'_le).trans hπ.fst_le,
      (Measure.snd_mono hπ'_le).trans hπ.snd_le⟩
    have hπ_split : π' univ + π Eᶜ = π univ := by
      rw [Measure.restrict_apply_univ, measure_add_measure_compl hE]
    have hsub_split : ∀ {m : ℝ≥0∞}, m ≠ ∞ → π univ ≤ m → m - π' univ = (m - π univ) + π Eᶜ :=
      fun {m} hm hle ↦ ENNReal.sub_eq_of_eq_add
        (ne_top_of_le_ne_top hm ((hπ'_le univ).trans hle))
        ((tsub_add_cancel_of_le hle).symm.trans (by rw [← hπ_split]; ac_rfl))
    have hu_eq : (μ univ - π' univ) + (ν univ - π' univ) =
        (μ univ - π univ) + (ν univ - π univ) + 2 * π Eᶜ := by
      rw [hsub_split (measure_ne_top μ univ) (Measure.fst_univ.symm.trans_le (hπ.fst_le univ)),
        hsub_split (measure_ne_top ν univ) (Measure.snd_univ.symm.trans_le (hπ.snd_le univ)),
        two_mul]
      ac_rfl
    have hEc_bound : 2 * a * π Eᶜ ≤ b * ∫⁻ z in Eᶜ, edist z.1 z.2 ∂π := by
      have hle_pt : ∀ z ∈ Eᶜ, 2 * a ≤ b * edist z.1 z.2 := fun z hz ↦
        (ENNReal.mul_div_cancel hb0.ne' hb_top).symm.trans_le
          (mul_le_mul_right (not_le.1 hz).le b)
      calc 2 * a * π Eᶜ = ∫⁻ _ in Eᶜ, 2 * a ∂π := by simp
        _ ≤ ∫⁻ z in Eᶜ, b * edist z.1 z.2 ∂π := setLIntegral_mono (hd.const_mul b) hle_pt
        _ = b * ∫⁻ z in Eᶜ, edist z.1 z.2 ∂π := lintegral_const_mul b hd
    set J₁ := a * ((μ univ - π univ) + (ν univ - π univ)) +
      b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π
    set J₁' := a * ((μ univ - π' univ) + (ν univ - π' univ)) +
      b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π'
    have hJ₁'_le : J₁' ≤ J₁ := by
      simp only [J₁', J₁, eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable, eNorm_eq_self]
      rw [hu_eq, mul_add, show a * (2 * π Eᶜ) = 2 * a * π Eᶜ by ac_rfl, add_assoc]
      refine add_le_add le_rfl ?_
      calc 2 * a * π Eᶜ + b * ∫⁻ z, edist z.1 z.2 ∂π'
          ≤ b * (∫⁻ z in Eᶜ, edist z.1 z.2 ∂π) + b * ∫⁻ z in E, edist z.1 z.2 ∂π :=
            add_le_add hEc_bound le_rfl
        _ = b * ((∫⁻ z in E, edist z.1 z.2 ∂π) + ∫⁻ z in Eᶜ, edist z.1 z.2 ∂π) := by
            rw [← mul_add, add_comm]
        _ = b * ∫⁻ z, edist z.1 z.2 ∂π := by rw [lintegral_add_compl _ hE]
    have heLp_p : b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π' ≤
        (2 * a) ^ (1 - θ) * (b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π') ^ θ := by
      simpa [ENNReal.mul_div_cancel hb0.ne' hb_top] using
        mul_eLpNorm_le_mul_rpow_of_ae_le hd hp hp_top (b := b) (D := 2 * a / b)
          (ae_restrict_of_forall_mem hE fun z hz ↦ hz)
    refine (genWassersteinEDist_le_of_isSubCoupling hπ'_sub).trans ?_
    calc a * ((μ univ - π' univ) + (ν univ - π' univ)) +
          b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π'
        ≤ J₁' + (2 * a) ^ (1 - θ) * J₁' ^ θ :=
          add_le_add le_self_add (heLp_p.trans
            (mul_le_mul_right (ENNReal.rpow_le_rpow le_add_self hθ_pos.le) _))
      _ ≤ J₁ + (2 * a) ^ (1 - θ) * J₁ ^ θ :=
          add_le_add hJ₁'_le (mul_le_mul_right (ENNReal.rpow_le_rpow hJ₁'_le hθ_pos.le) _)
  by_cases hW1_top : genWassersteinEDist a b 1 μ ν = ∞
  · rw [hW1_top, top_add]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε0 : (0 : ℝ≥0∞) < ε := by exact_mod_cast hε
  set C := (2 * a) ^ (1 - θ)
  have hC_top : C ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg h1θ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ha_top)
  obtain ⟨δ, hδ_pos, hδ1, hCδ⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ≥0∞) ≤ (ε : ℝ≥0∞) / 2 ∧
      C * (δ : ℝ≥0∞) ^ θ ≤ (ε : ℝ≥0∞) / 2 := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have hr : Tendsto (fun n : ℕ ↦ C * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ θ) atTop (𝓝 0) := by
      have hc : Continuous fun t : ℝ≥0∞ ↦ C * t ^ θ :=
        (ENNReal.continuous_const_mul hC_top).comp (ENNReal.continuous_rpow_const (y := θ))
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hθ_pos] using
        hc.continuousAt.tendsto.comp h0
    have hhalf : 0 < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos hε0.ne'
    obtain ⟨n, hn1, hn2⟩ :=
      ((h0.eventually (Iio_mem_nhds hhalf)).and (hr.eventually (Iio_mem_nhds hhalf))).exists
    have hne_top : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ∞ := by simp
    refine ⟨(((n + 1 : ℕ) : ℝ≥0∞)⁻¹).toNNReal, ?_, ?_, ?_⟩
    · exact ENNReal.toNNReal_pos (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top (n + 1))) hne_top
    · rw [ENNReal.coe_toNNReal hne_top]; exact hn1.le
    · rw [ENNReal.coe_toNNReal hne_top]; exact hn2.le
  set W₁ := genWassersteinEDist a b 1 μ ν
  have hlt : ⨅ (π : Measure (X × X)) (_ : IsSubCoupling π μ ν),
      (a * ((μ univ - π univ) + (ν univ - π univ)) +
        b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π) < W₁ + δ := by
    rw [← genWassersteinEDist_eq_iInf_isSubCoupling a hb_top 1 μ ν]
    exact ENNReal.lt_add_right hW1_top (by exact_mod_cast hδ_pos.ne')
  simp only [iInf_lt_iff, exists_prop] at hlt
  obtain ⟨π, hπ, hπ_lt⟩ := hlt
  refine (hpw π hπ).trans ?_
  calc (a * ((μ univ - π univ) + (ν univ - π univ)) + b * eLpNorm (fun z ↦ edist z.1 z.2) 1 π) +
        C * (a * ((μ univ - π univ) + (ν univ - π univ)) +
          b * eLpNorm (fun z ↦ edist z.1 z.2) 1 π) ^ θ
      ≤ (W₁ + δ) + C * (W₁ + δ) ^ θ :=
        add_le_add hπ_lt.le (mul_le_mul_right (ENNReal.rpow_le_rpow hπ_lt.le hθ_pos.le) C)
    _ ≤ (W₁ + δ) + C * (W₁ ^ θ + (δ : ℝ≥0∞) ^ θ) :=
        add_le_add le_rfl (mul_le_mul_right (ENNReal.rpow_add_le_add_rpow W₁ δ hθ_pos.le hθ_le) C)
    _ = W₁ + C * W₁ ^ θ + ((δ : ℝ≥0∞) + C * (δ : ℝ≥0∞) ^ θ) := by rw [mul_add]; abel
    _ ≤ W₁ + C * W₁ ^ θ + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by gcongr
    _ = W₁ + C * W₁ ^ θ + ε := by rw [ENNReal.add_halves]

/-- For `a ≠ ∞` and finite measures `μ, ν`, `genWassersteinEDist a b p μ ν` is finite. -/
theorem genWassersteinEDist_ne_top {X : Type*} [MeasurableSpace X] [EDist X]
    {a : ℝ≥0∞} (ha : a ≠ ∞) (b p : ℝ≥0∞) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinEDist a b p μ ν ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ha
    (ENNReal.add_ne_top.2 ⟨measure_ne_top μ univ, measure_ne_top ν univ⟩)) ?_
  simpa using genWassersteinEDist_le_of_isSubCoupling (a := a) (b := b) (p := p)
    (isSubCoupling_zero μ ν)

/-- **Separation on Polish spaces**: on a Polish pseudometric space, for `0 < a`, `0 < b < ∞`,
and `0 < p < ∞`, two finite Borel measures have zero generalized Wasserstein distance if and only
if they are equal. -/
theorem genWassersteinEDist_eq_zero_iff {X : Type*}
    [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {a b p : ℝ≥0∞} (ha0 : 0 < a) (hb0 : 0 < b) (hb_top : b ≠ ∞) (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinEDist a b p μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ genWassersteinEDist_self a b p μ⟩
  obtain ⟨μ', ν', hμ', hν', _, heq⟩ :=
    exists_le_eq_genWassersteinEDist a hb_top hp0 hp_top μ ν
  rw [h, add_eq_zero, mul_eq_zero, mul_eq_zero] at heq
  have hsub := heq.1.resolve_left ha0.ne'
  rw [add_eq_zero, tsub_eq_zero_iff_le, tsub_eq_zero_iff_le] at hsub
  have : IsFiniteMeasure μ' := isFiniteMeasure_of_le μ hμ'
  have : IsFiniteMeasure ν' := isFiniteMeasure_of_le ν hν'
  rw [← Measure.eq_of_le_of_measure_univ_eq hμ' (le_antisymm (hμ' univ) hsub.1),
    ← Measure.eq_of_le_of_measure_univ_eq hν' (le_antisymm (hν' univ) hsub.2)]
  exact TauCeti.eq_of_wassersteinEDist_eq_zero hp0 μ' ν' (heq.2.resolve_left hb0.ne')

end AttainmentAndMetric

/-! ### 4. Real-valued generalized Wasserstein distance -/

section RealDist

/-- Real-valued Piccoli–Rossi generalized `p`-Wasserstein distance
`W_p^{a,b}(μ, ν) = (genWassersteinEDist a b p μ ν).toReal` for finite weights `a, b : ℝ≥0`. -/
def genWassersteinDist {X : Type*} [MeasurableSpace X] [EDist X]
    (a b : ℝ≥0) (p : ℝ≥0∞) (μ ν : Measure X) : ℝ :=
  (genWassersteinEDist a b p μ ν).toReal

/-- Explicit `ENNReal.toReal` formula for `MeasureTheory.genWassersteinDist`. -/
theorem genWassersteinDist_def {X : Type*} [MeasurableSpace X] [EDist X]
    (a b : ℝ≥0) (p : ℝ≥0∞) (μ ν : Measure X) :
    genWassersteinDist a b p μ ν = (genWassersteinEDist a b p μ ν).toReal :=
  rfl

/-- `genWassersteinDist` is non-negative. -/
@[simp, grind ←]
theorem genWassersteinDist_nonneg {X : Type*} [MeasurableSpace X] [EDist X]
    (a b : ℝ≥0) (p : ℝ≥0∞) (μ ν : Measure X) :
    0 ≤ genWassersteinDist a b p μ ν :=
  ENNReal.toReal_nonneg

/-- On any finite measure `μ`, `genWassersteinDist a b p μ μ = 0`. -/
@[simp, grind =]
theorem genWassersteinDist_self {Y : Type*} [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    [MeasurableSpace Y] [MeasurableEq Y] (a b : ℝ≥0) (p : ℝ≥0∞) (μ : Measure Y)
    [IsFiniteMeasure μ] :
    genWassersteinDist a b p μ μ = 0 := by
  simp [genWassersteinDist]

/-- Symmetry of `genWassersteinDist` when `edist` is jointly measurable. -/
theorem genWassersteinDist_comm {Y : Type*} [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    [MeasurableSpace Y] (hd : Measurable fun z : Y × Y ↦ edist z.1 z.2)
    (a b : ℝ≥0) (p : ℝ≥0∞) (μ ν : Measure Y) :
    genWassersteinDist a b p μ ν = genWassersteinDist a b p ν μ := by
  simp only [genWassersteinDist, genWassersteinEDist_comm hd]

/-- On finite measures, `ENNReal.ofReal` recovers `genWassersteinEDist` from
`genWassersteinDist`. -/
theorem ofReal_genWassersteinDist {X : Type*} [MeasurableSpace X] [EDist X]
    (a b : ℝ≥0) (p : ℝ≥0∞) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ENNReal.ofReal (genWassersteinDist a b p μ ν) = genWassersteinEDist a b p μ ν :=
  ENNReal.ofReal_toReal (genWassersteinEDist_ne_top ENNReal.coe_ne_top b p μ ν)

/-- Separation of `genWassersteinDist` on Polish pseudometric spaces for `0 < a`, `0 < b`,
and `0 < p < ∞`. -/
theorem genWassersteinDist_eq_zero_iff {X : Type*}
    [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {a b : ℝ≥0} (ha0 : 0 < a) (hb0 : 0 < b) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinDist a b p μ ν = 0 ↔ μ = ν := by
  rw [genWassersteinDist, ENNReal.toReal_eq_zero_iff,
    or_iff_left (genWassersteinEDist_ne_top ENNReal.coe_ne_top b p μ ν)]
  exact genWassersteinEDist_eq_zero_iff (by exact_mod_cast ha0) (by exact_mod_cast hb0)
    ENNReal.coe_ne_top hp0 hp_top μ ν

/-- Triangle inequality for `genWassersteinDist` on standard Borel extended pseudometric spaces
for `1 ≤ p`. -/
theorem genWassersteinDist_triangle {X : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (a b : ℝ≥0) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ ν ρ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    genWassersteinDist a b p μ ρ ≤
      genWassersteinDist a b p μ ν + genWassersteinDist a b p ν ρ := by
  have h1 := genWassersteinEDist_ne_top ENNReal.coe_ne_top (a := a) b p μ ν
  have h2 := genWassersteinEDist_ne_top ENNReal.coe_ne_top (a := a) b p ν ρ
  rw [genWassersteinDist, genWassersteinDist, genWassersteinDist, ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
    (genWassersteinEDist_triangle hd a ENNReal.coe_ne_top hp μ ν ρ)

/-- Distance from `0` on the left equals `(a : ℝ) * ν.real univ`. -/
@[simp, grind =]
theorem genWassersteinDist_zero_left {Y : Type*} [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    [MeasurableSpace Y] [MeasurableEq Y] (a b : ℝ≥0) (p : ℝ≥0∞) (ν : Measure Y) :
    genWassersteinDist a b p 0 ν = a * ν.real univ := by
  simp [genWassersteinDist, Measure.real]

/-- Distance to `0` on the right equals `(a : ℝ) * μ.real univ`. -/
@[simp, grind =]
theorem genWassersteinDist_zero_right {Y : Type*} [TopologicalSpace Y] [WeakPseudoEMetricSpace Y]
    [MeasurableSpace Y] [MeasurableEq Y] (a b : ℝ≥0) (p : ℝ≥0∞) (μ : Measure Y) :
    genWassersteinDist a b p μ 0 = a * μ.real univ := by
  simp [genWassersteinDist, Measure.real]

end RealDist

/-! ### 5. Algebraic laws and two-Dirac formula -/

section AlgebraAndDirac

/-- **Subadditivity**: for `1 ≤ p`, `b ≠ ∞`, and finite measures `μ₁, μ₂, ν₁, ν₂`,
`W_p^{a,b}(μ₁ + μ₂, ν₁ + ν₂) ≤ W_p^{a,b}(μ₁, ν₁) + W_p^{a,b}(μ₂, ν₂)`. -/
theorem genWassersteinEDist_add_le {X : Type*} [MeasurableSpace X] [EDist X]
    (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (μ₁ μ₂ ν₁ ν₂ : Measure X)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    genWassersteinEDist a b p (μ₁ + μ₂) (ν₁ + ν₂) ≤
      genWassersteinEDist a b p μ₁ ν₁ + genWassersteinEDist a b p μ₂ ν₂ := by
  rw [genWassersteinEDist_eq_iInf_isSubCoupling a hb p μ₁ ν₁]
  simp only [ENNReal.iInf_add]
  refine le_iInf₂ fun π₁ h₁ ↦ ?_
  rw [genWassersteinEDist_eq_iInf_isSubCoupling a hb p μ₂ ν₂]
  simp only [ENNReal.add_iInf]
  refine le_iInf₂ fun π₂ h₂ ↦ ?_
  have hsub : IsSubCoupling (π₁ + π₂) (μ₁ + μ₂) (ν₁ + ν₂) :=
    ⟨by rw [Measure.fst_add]; exact add_le_add h₁.fst_le h₂.fst_le,
     by rw [Measure.snd_add]; exact add_le_add h₁.snd_le h₂.snd_le⟩
  have hsub_add : ∀ {x₁ x₂ y₁ y₂ : ℝ≥0∞}, x₁ ≠ ∞ → x₂ ≠ ∞ → y₁ ≤ x₁ → y₂ ≤ x₂ →
      (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := fun {x₁ x₂ y₁ y₂} hx₁ hx₂ h1 h2 ↦
    ENNReal.sub_eq_of_eq_add
      (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top hx₁ h1, ne_top_of_le_ne_top hx₂ h2⟩)
      (by
        calc x₁ + x₂ = ((x₁ - y₁) + y₁) + ((x₂ - y₂) + y₂) := by
              rw [tsub_add_cancel_of_le h1, tsub_add_cancel_of_le h2]
          _ = ((x₁ - y₁) + (x₂ - y₂)) + (y₁ + y₂) := by ac_rfl)
  have hμ_sub : (μ₁ + μ₂) univ - (π₁ + π₂) univ = (μ₁ univ - π₁ univ) + (μ₂ univ - π₂ univ) :=
    hsub_add (measure_ne_top μ₁ univ) (measure_ne_top μ₂ univ)
      (Measure.fst_univ.symm.trans_le (h₁.fst_le univ))
      (Measure.fst_univ.symm.trans_le (h₂.fst_le univ))
  have hν_sub : (ν₁ + ν₂) univ - (π₁ + π₂) univ = (ν₁ univ - π₁ univ) + (ν₂ univ - π₂ univ) :=
    hsub_add (measure_ne_top ν₁ univ) (measure_ne_top ν₂ univ)
      (Measure.snd_univ.symm.trans_le (h₁.snd_le univ))
      (Measure.snd_univ.symm.trans_le (h₂.snd_le univ))
  calc genWassersteinEDist a b p (μ₁ + μ₂) (ν₁ + ν₂)
      ≤ a * (((μ₁ + μ₂) univ - (π₁ + π₂) univ) + ((ν₁ + ν₂) univ - (π₁ + π₂) univ)) +
          b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (π₁ + π₂) :=
        genWassersteinEDist_le_of_isSubCoupling hsub
    _ ≤ a * (((μ₁ univ - π₁ univ) + (μ₂ univ - π₂ univ)) +
            ((ν₁ univ - π₁ univ) + (ν₂ univ - π₂ univ))) +
          b * (eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π₁ +
            eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π₂) := by
        rw [hμ_sub, hν_sub]
        exact add_le_add le_rfl (mul_le_mul_right (eLpNorm_add_measure_le _ hp) b)
    _ = (a * ((μ₁ univ - π₁ univ) + (ν₁ univ - π₁ univ)) +
          b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π₁) +
        (a * ((μ₂ univ - π₂ univ) + (ν₂ univ - π₂ univ)) +
          b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π₂) := by ring

/-- **Scalar-multiplication subhomogeneity**: for `c ≠ ∞`, `b ≠ ∞`, `0 < p < ∞`, and finite
measures `μ, ν`, `W_p^{a,b}(c • μ, c • ν) ≤ max (c ^ p.toReal⁻¹) c * W_p^{a,b}(μ, ν)`. -/
theorem genWassersteinEDist_smul_le {X : Type*} [MeasurableSpace X] [EDist X]
    (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinEDist a b p (c • μ) (c • ν) ≤
      max (c ^ p.toReal⁻¹) c * genWassersteinEDist a b p μ ν := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rcases eq_or_ne c 0 with rfl | hc0
  · simp only [zero_smul]
    exact (genWassersteinEDist_le_of_isSubCoupling (isSubCoupling_zero 0 0)).trans_eq
      (by simp [hp_pos])
  have : IsFiniteMeasure (c • μ) :=
    ⟨by simp [ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ univ)]⟩
  have : IsFiniteMeasure (c • ν) :=
    ⟨by simp [ENNReal.mul_lt_top hc.lt_top (measure_lt_top ν univ)]⟩
  set M := max (c ^ p.toReal⁻¹) c
  have hM0 : M ≠ 0 := (pos_iff_ne_zero.2 hc0 |>.trans_le (le_max_right _ _)).ne'
  have hM_top : M ≠ ∞ :=
    (max_lt_iff.2 ⟨(ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp_pos.le) hc).lt_top,
      hc.lt_top⟩).ne
  rw [genWassersteinEDist_eq_iInf_isSubCoupling a hb p μ ν, ENNReal.mul_iInf_of_ne hM0 hM_top]
  refine le_iInf fun π ↦ ?_
  by_cases hπ : IsSubCoupling π μ ν
  · rw [iInf_pos hπ]
    have hsub : IsSubCoupling (c • π) (c • μ) (c • ν) :=
      ⟨Measure.le_iff.2 fun s hs ↦ by
          rw [Measure.fst_apply hs, smul_apply, smul_apply, ← Measure.fst_apply hs]
          exact mul_le_mul_right (hπ.fst_le s) c,
       Measure.le_iff.2 fun s hs ↦ by
          rw [Measure.snd_apply hs, smul_apply, smul_apply, ← Measure.snd_apply hs]
          exact mul_le_mul_right (hπ.snd_le s) c⟩
    have hmul_sub : ∀ {m k : ℝ≥0∞}, m ≠ ∞ → k ≤ m → c * m - c * k = c * (m - k) :=
      fun hm hkm ↦ ENNReal.sub_eq_of_eq_add (ENNReal.mul_ne_top hc (ne_top_of_le_ne_top hm hkm))
        (by rw [← mul_add, tsub_add_cancel_of_le hkm])
    have hμ_sub : (c • μ) univ - (c • π) univ = c * (μ univ - π univ) :=
      hmul_sub (measure_ne_top μ univ) (Measure.fst_univ.symm.trans_le (hπ.fst_le univ))
    have hν_sub : (c • ν) univ - (c • π) univ = c * (ν univ - π univ) :=
      hmul_sub (measure_ne_top ν univ) (Measure.snd_univ.symm.trans_le (hπ.snd_le univ))
    have heLp : eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (c • π) =
        c ^ p.toReal⁻¹ * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := by
      rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top hp0 hp_top c]; simp [one_div]
    refine (genWassersteinEDist_le_of_isSubCoupling hsub).trans ?_
    rw [hμ_sub, hν_sub, heLp, ← mul_add c, mul_add M]
    refine add_le_add ?_ ?_
    · rw [mul_left_comm a c]; exact mul_le_mul_left (le_max_right _ _) _
    · rw [mul_left_comm b (c ^ p.toReal⁻¹)]; exact mul_le_mul_left (le_max_left _ _) _
  · rw [iInf_neg hπ, ENNReal.mul_top hM0]; exact le_top

/-- **Exact positive homogeneity for `p = 1`**: for `c ≠ ∞`, `b ≠ ∞`, and finite measures `μ, ν`,
`W_1^{a,b}(c • μ, c • ν) = c * W_1^{a,b}(μ, ν)`. -/
theorem genWassersteinEDist_one_smul {X : Type*} [MeasurableSpace X] [EDist X]
    (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞) {c : ℝ≥0∞} (hc : c ≠ ∞) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinEDist a b 1 (c • μ) (c • ν) = c * genWassersteinEDist a b 1 μ ν := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp only [zero_smul, zero_mul]
    exact nonpos_iff_eq_zero.1
      ((genWassersteinEDist_le_of_isSubCoupling (isSubCoupling_zero 0 0)).trans_eq (by simp))
  refine le_antisymm
    (by simpa using genWassersteinEDist_smul_le a hb one_ne_zero ENNReal.one_ne_top hc μ ν) ?_
  have : IsFiniteMeasure (c • μ) :=
    ⟨by simp [ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ univ)]⟩
  have : IsFiniteMeasure (c • ν) :=
    ⟨by simp [ENNReal.mul_lt_top hc.lt_top (measure_lt_top ν univ)]⟩
  have hinv := genWassersteinEDist_smul_le a hb one_ne_zero ENNReal.one_ne_top
    (ENNReal.inv_ne_top.2 hc0) (c • μ) (c • ν)
  simp only [ENNReal.toReal_one, inv_one, ENNReal.rpow_one, max_self, smul_smul,
    ENNReal.inv_mul_cancel hc0 hc, one_smul] at hinv
  exact (mul_le_mul_right hinv c).trans_eq (by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc,
    one_mul])

/-- Subadditivity of `genWassersteinDist` for `1 ≤ p` and finite measures. -/
theorem genWassersteinDist_add_le {X : Type*} [MeasurableSpace X] [EDist X]
    (a b : ℝ≥0) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ₁ μ₂ ν₁ ν₂ : Measure X)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    genWassersteinDist a b p (μ₁ + μ₂) (ν₁ + ν₂) ≤
      genWassersteinDist a b p μ₁ ν₁ + genWassersteinDist a b p μ₂ ν₂ := by
  have h1 := genWassersteinEDist_ne_top ENNReal.coe_ne_top (a := a) b p μ₁ ν₁
  have h2 := genWassersteinEDist_ne_top ENNReal.coe_ne_top (a := a) b p μ₂ ν₂
  rw [genWassersteinDist, genWassersteinDist, genWassersteinDist, ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
    (genWassersteinEDist_add_le a ENNReal.coe_ne_top hp μ₁ μ₂ ν₁ ν₂)

/-- Scalar-multiplication subhomogeneity of `genWassersteinDist` for `0 < p < ∞`, `c : ℝ≥0`,
and finite measures. -/
theorem genWassersteinDist_smul_le {X : Type*} [MeasurableSpace X] [EDist X]
    (a b : ℝ≥0) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (c : ℝ≥0) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinDist a b p (c • μ) (c • ν) ≤
      max ((c : ℝ) ^ p.toReal⁻¹) (c : ℝ) * genWassersteinDist a b p μ ν := by
  have hr : 0 ≤ p.toReal⁻¹ := inv_nonneg.2 (ENNReal.toReal_pos hp0 hp_top).le
  have hcp : (c : ℝ≥0∞) ^ p.toReal⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr ENNReal.coe_ne_top
  have hM_top : max ((c : ℝ≥0∞) ^ p.toReal⁻¹) (c : ℝ≥0∞) ≠ ∞ :=
    (max_lt_iff.2 ⟨hcp.lt_top, ENNReal.coe_lt_top⟩).ne
  have hM_toReal : (max ((c : ℝ≥0∞) ^ p.toReal⁻¹) (c : ℝ≥0∞)).toReal =
      max ((c : ℝ) ^ p.toReal⁻¹) (c : ℝ) := by
    rw [ENNReal.toReal_max hcp ENNReal.coe_ne_top, ← ENNReal.toReal_rpow, ENNReal.coe_toReal]
  rw [genWassersteinDist, genWassersteinDist, ← hM_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top hM_top (genWassersteinEDist_ne_top ENNReal.coe_ne_top b p μ ν))
    (by simpa only [ENNReal.smul_def] using
      genWassersteinEDist_smul_le a ENNReal.coe_ne_top hp0 hp_top ENNReal.coe_ne_top μ ν)

/-- Exact positive homogeneity of `genWassersteinDist` for `p = 1`, `c : ℝ≥0`, and finite
measures. -/
theorem genWassersteinDist_one_smul {X : Type*} [MeasurableSpace X] [EDist X]
    (a b : ℝ≥0) (c : ℝ≥0) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinDist a b 1 (c • μ) (c • ν) = c * genWassersteinDist a b 1 μ ν := by
  rw [genWassersteinDist, genWassersteinDist, ← ENNReal.coe_toReal (r := c), ← ENNReal.toReal_mul]
  congr 1
  simpa only [ENNReal.smul_def] using
    genWassersteinEDist_one_smul a ENNReal.coe_ne_top ENNReal.coe_ne_top μ ν

/-- **Two-Dirac exact formula**: on a Borel extended pseudometric space, for `b ≠ ∞` and
`1 ≤ p < ∞`, `W_p^{a,b}(δ_x, δ_y) = min (2 * a) (b * edist x y)`. -/
theorem genWassersteinEDist_dirac_dirac {X : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (x y : X) :
    genWassersteinEDist a b p (Measure.dirac x) (Measure.dirac y) =
      min (2 * a) (b * edist x y) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set θ : ℝ := p.toReal⁻¹
  have hθ_le : θ ≤ 1 := inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp)
  have hS : ∀ z : X, MeasurableSet {u : X | edist u z = 0} := fun z ↦
    (isClosed_eq (continuous_edist.comp (continuous_id.prodMk continuous_const))
      continuous_const).measurableSet
  set Sx : Set X := {u | edist u x = 0}
  set Sy : Set X := {v | edist v y = 0}
  have hSx : MeasurableSet Sx := hS x
  have hSy : MeasurableSet Sy := hS y
  have heLp_eq : ∀ π : Measure (X × X), IsSubCoupling π (Measure.dirac x) (Measure.dirac y) →
      eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π = edist x y * π univ ^ θ := fun π hπ ↦ by
    have hcompl : π (Sx ×ˢ Sy)ᶜ = 0 := by
      have hsub : (Sx ×ˢ Sy)ᶜ ⊆ (Sxᶜ ×ˢ univ) ∪ (univ ×ˢ Syᶜ) := by
        rintro ⟨u, v⟩ huv
        exact (not_and_or.1 huv).imp (fun hu ↦ ⟨hu, trivial⟩) (fun hv ↦ ⟨trivial, hv⟩)
      refine nonpos_iff_eq_zero.1 ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
      have h1 : π (Sxᶜ ×ˢ univ) ≤ (Measure.dirac x) Sxᶜ := by
        rw [show (Sxᶜ ×ˢ univ : Set (X × X)) = Prod.fst ⁻¹' Sxᶜ by ext; simp,
          ← Measure.fst_apply hSx.compl]
        exact hπ.fst_le Sxᶜ
      have h2 : π (univ ×ˢ Syᶜ) ≤ (Measure.dirac y) Syᶜ := by
        rw [show (univ ×ˢ Syᶜ : Set (X × X)) = Prod.snd ⁻¹' Syᶜ by ext; simp,
          ← Measure.snd_apply hSy.compl]
        exact hπ.snd_le Syᶜ
      simpa [Measure.dirac_apply' _ hSx.compl, Measure.dirac_apply' _ hSy.compl,
        show x ∈ Sx from edist_self x, show y ∈ Sy from edist_self y] using add_le_add h1 h2
    have hae : (fun z : X × X ↦ edist z.1 z.2) =ᵐ[π] fun _ ↦ edist x y := by
      rw [Filter.EventuallyEq, ae_iff]
      refine nonpos_iff_eq_zero.1 ((measure_mono ?_).trans_eq hcompl)
      rintro ⟨u, v⟩ hne ⟨hu, hv⟩
      exact hne (le_antisymm
        ((edist_triangle u x v).trans ((add_le_add le_rfl (edist_triangle x y v)).trans_eq
          (by rw [hu, edist_comm y v, hv, zero_add, add_zero])))
        ((edist_triangle x u y).trans ((add_le_add le_rfl (edist_triangle u v y)).trans_eq
          (by rw [edist_comm x u, hu, hv, zero_add, add_zero]))))
    rw [eLpNorm_congr_ae hae, eLpNorm_const' (edist x y) hp0 hp_top, eNorm_eq_self, one_div]
  refine le_antisymm (le_min ?_ ?_) ?_
  · refine (genWassersteinEDist_le_of_isSubCoupling
      (isSubCoupling_zero (Measure.dirac x) (Measure.dirac y))).trans_eq ?_
    simp [mul_add, two_mul]
  · have hsub_dirac : IsSubCoupling (Measure.dirac (x, y)) (Measure.dirac x) (Measure.dirac y) :=
      ⟨Measure.le_iff.2 fun s hs ↦ by
          rw [Measure.fst_apply hs, Measure.dirac_apply' _ (hs.preimage measurable_fst),
            Measure.dirac_apply' _ hs]; rfl,
       Measure.le_iff.2 fun s hs ↦ by
          rw [Measure.snd_apply hs, Measure.dirac_apply' _ (hs.preimage measurable_snd),
            Measure.dirac_apply' _ hs]; rfl⟩
    refine (genWassersteinEDist_le_of_isSubCoupling hsub_dirac).trans_eq ?_
    rw [heLp_eq _ hsub_dirac]; simp
  · rw [genWassersteinEDist_eq_iInf_isSubCoupling a hb p (Measure.dirac x) (Measure.dirac y)]
    refine le_iInf₂ fun π hπ ↦ ?_
    rw [heLp_eq π hπ, measure_univ (μ := Measure.dirac x), measure_univ (μ := Measure.dirac y)]
    set m := π univ
    have hm1 : m ≤ 1 := by simpa using Measure.fst_univ.symm.trans_le (hπ.fst_le univ)
    have hm_rpow : m ≤ m ^ θ := by
      simpa [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_ge hm1 hθ_le
    calc min (2 * a) (b * edist x y)
        = (1 - m) * min (2 * a) (b * edist x y) + m * min (2 * a) (b * edist x y) := by
            rw [← add_mul, tsub_add_cancel_of_le hm1, one_mul]
      _ ≤ (1 - m) * (2 * a) + m * (b * edist x y) :=
            add_le_add (mul_le_mul_right (min_le_left _ _) _)
              (mul_le_mul_right (min_le_right _ _) _)
      _ = a * ((1 - m) + (1 - m)) + b * (edist x y * m) := by rw [two_mul]; ring
      _ ≤ a * ((1 - m) + (1 - m)) + b * (edist x y * m ^ θ) := by gcongr

/-- **Real-valued two-Dirac exact formula**: on a Borel pseudometric space, for `1 ≤ p < ∞`,
`genWassersteinDist a b p (δ_x) (δ_y) = min (2 * a) (b * dist x y)`. -/
theorem genWassersteinDist_dirac_dirac {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (a b : ℝ≥0) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (x y : X) :
    genWassersteinDist a b p (Measure.dirac x) (Measure.dirac y) =
      min (2 * (a : ℝ)) ((b : ℝ) * dist x y) := by
  rw [genWassersteinDist, genWassersteinEDist_dirac_dirac a ENNReal.coe_ne_top hp hp_top x y,
    edist_dist, ENNReal.toReal_min (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal dist_nonneg]

end AlgebraAndDirac

end MeasureTheory
