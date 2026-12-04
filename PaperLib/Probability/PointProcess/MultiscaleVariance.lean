module

public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Multiscale Variance Inequality, Spatial Oscillation, and Matérn Hard-Core Thinning

This module formalizes four closely related foundational components in spatial probability and
point-process functional inequalities:

1. **Exponentially decaying weights** (`ProbabilityTheory.HasExpDecayWeight`): nonnegative,
   antitone weight functions on `[0, ∞)` dominated by `C * exp (-r / C)`, together with
   integrability of polynomial-weighted moments `r ^ k * π r` on `[0, ∞)`.
2. **Spatial agreement outside a region and oscillation** (`ProbabilityTheory.AgreeOutside`,
   `ProbabilityTheory.agreeOutsideFiber`, `ProbabilityTheory.setOscillationOn`,
   `ProbabilityTheory.supDiffOn`, `ProbabilityTheory.ennOscillationOn`): equivalence and
   monotonicity properties of agreement outside a region `B`, bounded real-valued oscillation
   `sSup - sInf`, comparison with `2 * supDiffOn`, and an extended nonnegative oscillation
   immune to unbounded-set totalization.
3. **Multiscale variance inequality** (`ProbabilityTheory.SatisfiesMultiscaleVariance`): the
   Duerinckx–Gloria multiscale variance inequality on `EuclideanSpace ℝ (Fin d)` stated in
   `ℝ≥0∞` via `ProbabilityTheory.evariance` and Lebesgue integration to avoid Bochner-integral
   totalization, together with weight monotonicity, a deterministic Dirac witness, and a bridge
   to the real-valued Bochner-integral variance inequality.
4. **Hard-core separation and Matérn hard-core thinning** (`ProbabilityTheory.IsHardcoreSeparated`,
   `ProbabilityTheory.AreInclusionsSeparated`, `ProbabilityTheory.maternTypeIThinning`,
   `ProbabilityTheory.PointConfig.maternTypeIThinning`, `ProbabilityTheory.maternTypeIIThinning`):
   hard-core separation for point sets and families of inclusions, Type I and Type II Matérn
   thinning constructions, preservation of local finiteness on `PointConfig`, hard-core separation
   of the thinned outputs, translation equivariance, finite-range locality with respect to closed
   `R`-thickenings, and explicit positive and negative witnesses on `ℝ`.

All results are proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.HasExpDecayWeight`, `ProbabilityTheory.hasExpDecayWeight_exp_decay`,
  `ProbabilityTheory.HasExpDecayWeight.integrableOn_Ici`,
  `ProbabilityTheory.HasExpDecayWeight.integrableOn_Ici_mul_rpow`.
- `ProbabilityTheory.AgreeOutside`, `ProbabilityTheory.agreeOutsideFiber`,
  `ProbabilityTheory.setOscillationOn`, `ProbabilityTheory.supDiffOn`,
  `ProbabilityTheory.ennOscillationOn`, `ProbabilityTheory.abs_sub_le_setOscillationOn`,
  `ProbabilityTheory.setOscillationOn_le_two_mul_supDiff`,
  `ProbabilityTheory.setOscillationOn_mono`,
  `ProbabilityTheory.ennOscillationOn_eq_ofReal_setOscillationOn`.
- `ProbabilityTheory.SatisfiesMultiscaleVariance`,
  `ProbabilityTheory.SatisfiesMultiscaleVariance.mono_weight`,
  `ProbabilityTheory.SatisfiesMultiscaleVariance.of_trivial_point`,
  `ProbabilityTheory.SatisfiesMultiscaleVariance.variance_le_integral`.
- `ProbabilityTheory.IsHardcoreSeparated`, `ProbabilityTheory.AreInclusionsSeparated`,
  `ProbabilityTheory.maternTypeIThinning`, `ProbabilityTheory.PointConfig.maternTypeIThinning`,
  `ProbabilityTheory.maternTypeIIThinning`,
  `ProbabilityTheory.isHardcoreSeparated_maternTypeIThinning`,
  `ProbabilityTheory.isHardcoreSeparated_maternTypeIIThinning`,
  `ProbabilityTheory.maternTypeIThinning_equivariant`,
  `ProbabilityTheory.maternTypeIIThinning_equivariant`,
  `ProbabilityTheory.maternTypeIThinning_local`,
  `ProbabilityTheory.maternTypeIIThinning_local`,
  `ProbabilityTheory.exists_maternTypeI_ssubset_typeII`,
  `ProbabilityTheory.not_isHardcoreSeparated_pair`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Exponentially decaying weights -/

/-- A weight function `π : ℝ → ℝ` has exponential decay on `[0, ∞)` if it is nonnegative and
antitone on `[0, ∞)` and bounded above by `C * Real.exp (-r / C)` for some constant `C > 0`. -/
def HasExpDecayWeight (π : ℝ → ℝ) : Prop :=
  (∀ r, 0 ≤ r → 0 ≤ π r) ∧ AntitoneOn π (Ici 0) ∧
    ∃ C > 0, ∀ r, 0 ≤ r → π r ≤ C * Real.exp (-r / C)

/-- Unfolding equality for `HasExpDecayWeight`. -/
theorem hasExpDecayWeight_def (π : ℝ → ℝ) :
    HasExpDecayWeight π =
      ((∀ r, 0 ≤ r → 0 ≤ π r) ∧ AntitoneOn π (Ici 0) ∧
        ∃ C > 0, ∀ r, 0 ≤ r → π r ≤ C * Real.exp (-r / C)) := by rfl

/-- Characterization of `HasExpDecayWeight`. -/
@[simp]
theorem hasExpDecayWeight_iff (π : ℝ → ℝ) :
    HasExpDecayWeight π ↔
      (∀ r, 0 ≤ r → 0 ≤ π r) ∧ AntitoneOn π (Ici 0) ∧
        ∃ C > 0, ∀ r, 0 ≤ r → π r ≤ C * Real.exp (-r / C) := by rfl

/-- An exponentially decaying weight is nonnegative on `[0, ∞)`. -/
theorem HasExpDecayWeight.nonneg {π : ℝ → ℝ} (hπ : HasExpDecayWeight π) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ π r :=
  hπ.1 r hr

/-- An exponentially decaying weight is antitone on `[0, ∞)`. -/
theorem HasExpDecayWeight.antitoneOn {π : ℝ → ℝ} (hπ : HasExpDecayWeight π) :
    AntitoneOn π (Ici 0) :=
  hπ.2.1

/-- The canonical exponential weight `r ↦ C * Real.exp (-r / C)` has exponential decay
for `C > 0`. -/
theorem hasExpDecayWeight_exp_decay (C : ℝ) (hC : 0 < C) :
    HasExpDecayWeight (fun r ↦ C * Real.exp (-r / C)) := by
  refine ⟨fun r _ ↦ mul_nonneg hC.le (Real.exp_nonneg _), ?_, C, hC, fun _ _ ↦ le_rfl⟩
  intro r₁ _ r₂ _ hle
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hle) hC.le)

private lemma pow_mul_exp_neg_div_le (C : ℝ) (hC : 0 < C) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    r ^ k * Real.exp (-r / C) ≤
      (2 * C) ^ k * (Nat.factorial k : ℝ) * Real.exp (-(1 / (2 * C)) * r) := by
  have h2C : 0 < 2 * C := by linarith
  have hx : 0 ≤ r / (2 * C) := div_nonneg hr h2C.le
  have hpow : (r / (2 * C)) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (r / (2 * C)) :=
    Real.pow_div_factorial_le_exp (r / (2 * C)) hx k
  have hfact : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 : r ^ k ≤ (2 * C) ^ k * (Nat.factorial k : ℝ) * Real.exp (r / (2 * C)) := by
    have hdiv : r ^ k / ((2 * C) ^ k * (Nat.factorial k : ℝ)) ≤ Real.exp (r / (2 * C)) := by
      simpa [div_pow, div_div] using hpow
    have hden : 0 < (2 * C) ^ k * (Nat.factorial k : ℝ) := mul_pos (pow_pos h2C k) hfact
    have hmul := (div_le_iff₀ hden).mp hdiv
    linarith [mul_comm (Real.exp (r / (2 * C))) ((2 * C) ^ k * (Nat.factorial k : ℝ))]
  calc
    r ^ k * Real.exp (-r / C)
        ≤ ((2 * C) ^ k * (Nat.factorial k : ℝ) * Real.exp (r / (2 * C))) *
            Real.exp (-r / C) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = (2 * C) ^ k * (Nat.factorial k : ℝ) *
          (Real.exp (r / (2 * C)) * Real.exp (-r / C)) := by ring
    _ = (2 * C) ^ k * (Nat.factorial k : ℝ) *
          Real.exp (r / (2 * C) + -r / C) := by rw [← Real.exp_add]
    _ = (2 * C) ^ k * (Nat.factorial k : ℝ) * Real.exp (-(1 / (2 * C)) * r) := by
          congr 2
          field_simp [hC.ne']
          ring

/-- Every polynomial moment `r ↦ r ^ k * π r` of an exponentially decaying weight is integrable on
`[0, ∞)`. -/
theorem HasExpDecayWeight.integrableOn_Ici_mul_rpow {π : ℝ → ℝ} (hπ : HasExpDecayWeight π)
    (k : ℕ) : IntegrableOn (fun r ↦ r ^ k * π r) (Ici 0) volume := by
  rcases hπ with ⟨hnonneg, hanti, C, hC, hbound⟩
  have h2C : 0 < 2 * C := by linarith
  have ha : -(1 / (2 * C)) < 0 := neg_lt_zero.mpr (one_div_pos.mpr h2C)
  have hexp : IntegrableOn (fun r ↦ Real.exp (-(1 / (2 * C)) * r)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi ha 0
  have hdom : IntegrableOn
      (fun r ↦ C * ((2 * C) ^ k * (Nat.factorial k : ℝ)) * Real.exp (-(1 / (2 * C)) * r))
      (Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hcm : Integrable
        (fun r ↦ C * ((2 * C) ^ k * (Nat.factorial k : ℝ)) * Real.exp (-(1 / (2 * C)) * r))
        (volume.restrict (Ioi 0)) := by
      simpa only [mul_assoc] using hexp.const_mul (C * ((2 * C) ^ k * (Nat.factorial k : ℝ)))
    exact hcm
  have hmeas_π : AEStronglyMeasurable π (volume.restrict (Ici 0)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ici hanti).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ r ^ k * π r) (volume.restrict (Ici 0)) :=
    ((measurable_id.pow_const k).aestronglyMeasurable).mul hmeas_π
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
  have hr0 : 0 ≤ r := hr
  have hval_nonneg : 0 ≤ r ^ k * π r := mul_nonneg (pow_nonneg hr0 k) (hnonneg r hr0)
  rw [Real.norm_of_nonneg hval_nonneg]
  calc
    r ^ k * π r ≤ r ^ k * (C * Real.exp (-r / C)) :=
      mul_le_mul_of_nonneg_left (hbound r hr0) (pow_nonneg hr0 k)
    _ = C * (r ^ k * Real.exp (-r / C)) := by ring
    _ ≤ C * ((2 * C) ^ k * (Nat.factorial k : ℝ) * Real.exp (-(1 / (2 * C)) * r)) :=
      mul_le_mul_of_nonneg_left (pow_mul_exp_neg_div_le C hC k hr0) hC.le
    _ = C * ((2 * C) ^ k * (Nat.factorial k : ℝ)) * Real.exp (-(1 / (2 * C)) * r) := by ring

/-- An exponentially decaying weight is integrable on `[0, ∞)`. -/
theorem HasExpDecayWeight.integrableOn_Ici {π : ℝ → ℝ} (hπ : HasExpDecayWeight π) :
    IntegrableOn π (Ici 0) volume := by
  simpa using hπ.integrableOn_Ici_mul_rpow 0

/-! ### Agreement outside a region and spatial oscillation -/

/-- Two subsets `S, S' : Set E` agree outside a region `B` when their intersections with `Bᶜ`
coincide. -/
def AgreeOutside {E : Type*} (B S S' : Set E) : Prop :=
  S ∩ Bᶜ = S' ∩ Bᶜ

/-- Unfolding equality for `AgreeOutside`. -/
theorem agreeOutside_def {E : Type*} (B S S' : Set E) :
    AgreeOutside B S S' = (S ∩ Bᶜ = S' ∩ Bᶜ) := by rfl

/-- Characterization of `AgreeOutside`. -/
@[simp]
theorem agreeOutside_iff {E : Type*} (B S S' : Set E) :
    AgreeOutside B S S' ↔ S ∩ Bᶜ = S' ∩ Bᶜ := by rfl

/-- Reflexivity of `AgreeOutside`. -/
theorem agreeOutside_refl {E : Type*} (B S : Set E) : AgreeOutside B S S := by rfl

/-- Symmetry of `AgreeOutside`. -/
theorem agreeOutside_symm {E : Type*} {B S S' : Set E} (h : AgreeOutside B S S') :
    AgreeOutside B S' S :=
  h.symm

/-- Transitivity of `AgreeOutside`. -/
theorem agreeOutside_trans {E : Type*} {B S₁ S₂ S₃ : Set E}
    (h₁ : AgreeOutside B S₁ S₂) (h₂ : AgreeOutside B S₂ S₃) :
    AgreeOutside B S₁ S₃ :=
  h₁.trans h₂

/-- Monotonicity of `AgreeOutside` in the excluded region `B`. -/
theorem agreeOutside_mono {E : Type*} {B₁ B₂ S S' : Set E}
    (hB : B₁ ⊆ B₂) (h : AgreeOutside B₁ S S') : AgreeOutside B₂ S S' := by
  rw [agreeOutside_iff] at h ⊢
  have hcompl : B₂ᶜ ⊆ B₁ᶜ := compl_subset_compl.mpr hB
  calc
    S ∩ B₂ᶜ = (S ∩ B₁ᶜ) ∩ B₂ᶜ := by
      rw [inter_assoc, inter_eq_self_of_subset_right hcompl]
    _ = (S' ∩ B₁ᶜ) ∩ B₂ᶜ := by rw [h]
    _ = S' ∩ B₂ᶜ := by
      rw [inter_assoc, inter_eq_self_of_subset_right hcompl]

/-- The fiber of outcomes whose random set agrees with `S ω` outside `B`. -/
def agreeOutsideFiber {Ω E : Type*} (S : Ω → Set E) (B : Set E) (ω : Ω) : Set Ω :=
  {ω' | AgreeOutside B (S ω) (S ω')}

/-- Unfolding equality for `agreeOutsideFiber`. -/
theorem agreeOutsideFiber_def {Ω E : Type*} (S : Ω → Set E) (B : Set E) (ω : Ω) :
    agreeOutsideFiber S B ω = {ω' | AgreeOutside B (S ω) (S ω')} := by rfl

/-- Membership characterization for `agreeOutsideFiber`. -/
@[simp]
theorem mem_agreeOutsideFiber_iff {Ω E : Type*} (S : Ω → Set E) (B : Set E) (ω ω' : Ω) :
    ω' ∈ agreeOutsideFiber S B ω ↔ AgreeOutside B (S ω) (S ω') := by rfl

/-- Every outcome belongs to its own agreement-outside fiber. -/
theorem self_mem_agreeOutsideFiber {Ω E : Type*} (S : Ω → Set E) (B : Set E) (ω : Ω) :
    ω ∈ agreeOutsideFiber S B ω :=
  agreeOutside_refl B (S ω)

/-- Monotonicity of `agreeOutsideFiber` in the region `B`. -/
theorem agreeOutsideFiber_mono {Ω E : Type*} (S : Ω → Set E) {B₁ B₂ : Set E}
    (hB : B₁ ⊆ B₂) (ω : Ω) :
    agreeOutsideFiber S B₁ ω ⊆ agreeOutsideFiber S B₂ ω :=
  fun _ h ↦ agreeOutside_mono hB h

/-- The real-valued oscillation `sSup - sInf` of a set functional `F` over admissible sets `S' ∈ 𝒜`
agreeing with `S` outside `B`. -/
noncomputable def setOscillationOn {E : Type*} (𝒜 : Set (Set E)) (B : Set E)
    (F : Set E → ℝ) (S : Set E) : ℝ :=
  sSup (F '' {S' ∈ 𝒜 | AgreeOutside B S S'}) - sInf (F '' {S' ∈ 𝒜 | AgreeOutside B S S'})

/-- Unfolding equality for `setOscillationOn`. -/
theorem setOscillationOn_def {E : Type*} (𝒜 : Set (Set E)) (B : Set E)
    (F : Set E → ℝ) (S : Set E) :
    setOscillationOn 𝒜 B F S =
      sSup (F '' {S' ∈ 𝒜 | AgreeOutside B S S'}) - sInf (F '' {S' ∈ 𝒜 | AgreeOutside B S S'}) :=
  by rfl

/-- The supremum deviation `sup_{S' ∈ 𝒜, S' = S outside B} |F S' - F S|`. -/
noncomputable def supDiffOn {E : Type*} (𝒜 : Set (Set E)) (B : Set E)
    (F : Set E → ℝ) (S : Set E) : ℝ :=
  sSup ((fun S' ↦ |F S' - F S|) '' {S' ∈ 𝒜 | AgreeOutside B S S'})

/-- Unfolding equality for `supDiffOn`. -/
theorem supDiffOn_def {E : Type*} (𝒜 : Set (Set E)) (B : Set E)
    (F : Set E → ℝ) (S : Set E) :
    supDiffOn 𝒜 B F S = sSup ((fun S' ↦ |F S' - F S|) '' {S' ∈ 𝒜 | AgreeOutside B S S'}) := by
  rfl

/-- The extended nonnegative oscillation `⨆_{S', S''} ENNReal.ofReal |F S' - F S''|` over
admissible configurations agreeing with `S` outside `B`. Unlike `sSup - sInf` in `ℝ`, this
quantity is unconditionally nonnegative, monotone in `B`, and equals `⊤` on unbounded fibers. -/
noncomputable def ennOscillationOn {E : Type*} (𝒜 : Set (Set E)) (B : Set E)
    (F : Set E → ℝ) (S : Set E) : ℝ≥0∞ :=
  ⨆ S' ∈ {S' ∈ 𝒜 | AgreeOutside B S S'},
    ⨆ S'' ∈ {S'' ∈ 𝒜 | AgreeOutside B S S''}, ENNReal.ofReal |F S' - F S''|

/-- Unfolding equality for `ennOscillationOn`. -/
theorem ennOscillationOn_def {E : Type*} (𝒜 : Set (Set E)) (B : Set E)
    (F : Set E → ℝ) (S : Set E) :
    ennOscillationOn 𝒜 B F S =
      ⨆ S' ∈ {S' ∈ 𝒜 | AgreeOutside B S S'},
        ⨆ S'' ∈ {S'' ∈ 𝒜 | AgreeOutside B S S''}, ENNReal.ofReal |F S' - F S''| := by rfl

/-- The real-valued oscillation is nonnegative whenever `S ∈ 𝒜` and the fiber image is bounded
above and below. -/
theorem setOscillationOn_nonneg {E : Type*} {𝒜 : Set (Set E)} {B : Set E}
    {F : Set E → ℝ} {S : Set E} (hS : S ∈ 𝒜)
    (hU : BddAbove (F '' {S' ∈ 𝒜 | AgreeOutside B S S'}))
    (hL : BddBelow (F '' {S' ∈ 𝒜 | AgreeOutside B S S'})) :
    0 ≤ setOscillationOn 𝒜 B F S := by
  rw [setOscillationOn_def, sub_nonneg]
  exact csInf_le_csSup ⟨F S, S, ⟨hS, agreeOutside_refl B S⟩, rfl⟩ hL hU

/-- The real-valued oscillation of a constant functional vanishes. -/
@[simp]
theorem setOscillationOn_const {E : Type*} (𝒜 : Set (Set E)) (B : Set E) (c : ℝ) (S : Set E) :
    setOscillationOn 𝒜 B (fun _ ↦ c) S = 0 := by
  rw [setOscillationOn_def]
  by_cases hne : ({S' ∈ 𝒜 | AgreeOutside B S S'}).Nonempty
  · rw [hne.image_const, csSup_singleton, csInf_singleton, sub_self]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty, Real.sSup_empty, Real.sInf_empty,
      sub_self]

/-- On a bounded fiber containing `S`, every difference `|F S' - F S|` is bounded by the
real-valued oscillation. -/
theorem abs_sub_le_setOscillationOn {E : Type*} {𝒜 : Set (Set E)} {B : Set E}
    {F : Set E → ℝ} {S S' : Set E} (hS : S ∈ 𝒜) (hS' : S' ∈ 𝒜) (hA : AgreeOutside B S S')
    (hU : BddAbove (F '' {T ∈ 𝒜 | AgreeOutside B S T}))
    (hL : BddBelow (F '' {T ∈ 𝒜 | AgreeOutside B S T})) :
    |F S' - F S| ≤ setOscillationOn 𝒜 B F S := by
  rw [setOscillationOn_def, abs_sub_le_iff]
  have hmemS : F S ∈ F '' {T ∈ 𝒜 | AgreeOutside B S T} := ⟨S, ⟨hS, agreeOutside_refl B S⟩, rfl⟩
  have hmemS' : F S' ∈ F '' {T ∈ 𝒜 | AgreeOutside B S T} := ⟨S', ⟨hS', hA⟩, rfl⟩
  constructor
  · exact sub_le_sub (le_csSup hU hmemS') (csInf_le hL hmemS)
  · exact sub_le_sub (le_csSup hU hmemS) (csInf_le hL hmemS')

/-- On a bounded fiber containing `S`, the real-valued oscillation is at most twice `supDiffOn`. -/
theorem setOscillationOn_le_two_mul_supDiff {E : Type*} {𝒜 : Set (Set E)} {B : Set E}
    {F : Set E → ℝ} {S : Set E} (hS : S ∈ 𝒜)
    (hU : BddAbove (F '' {T ∈ 𝒜 | AgreeOutside B S T}))
    (hL : BddBelow (F '' {T ∈ 𝒜 | AgreeOutside B S T})) :
    setOscillationOn 𝒜 B F S ≤ 2 * supDiffOn 𝒜 B F S := by
  rw [setOscillationOn_def, supDiffOn_def]
  set fib : Set (Set E) := {T ∈ 𝒜 | AgreeOutside B S T}
  have hne : (F '' fib).Nonempty := ⟨F S, S, ⟨hS, agreeOutside_refl B S⟩, rfl⟩
  have hdiffU : BddAbove ((fun T ↦ |F T - F S|) '' fib) := by
    rcases hU with ⟨M, hM⟩
    rcases hL with ⟨m, hm⟩
    refine ⟨max (M - F S) (F S - m), ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    rw [abs_sub_le_iff]
    exact ⟨le_trans (sub_le_sub_right (hM ⟨T, hT, rfl⟩) (F S)) (le_max_left _ _),
      le_trans (sub_le_sub_left (hm ⟨T, hT, rfl⟩) (F S)) (le_max_right _ _)⟩
  have hsup_le : sSup (F '' fib) ≤ F S + sSup ((fun T ↦ |F T - F S|) '' fib) := by
    refine csSup_le hne ?_
    rintro _ ⟨T, hT, rfl⟩
    have h1 : F T - F S ≤ |F T - F S| := le_abs_self _
    have h2 : |F T - F S| ≤ sSup ((fun T' ↦ |F T' - F S|) '' fib) :=
      le_csSup hdiffU ⟨T, hT, rfl⟩
    linarith
  have hinf_ge : F S - sSup ((fun T ↦ |F T - F S|) '' fib) ≤ sInf (F '' fib) := by
    refine le_csInf hne ?_
    rintro _ ⟨T, hT, rfl⟩
    have h1 : F S - F T ≤ |F T - F S| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have h2 : |F T - F S| ≤ sSup ((fun T' ↦ |F T' - F S|) '' fib) :=
      le_csSup hdiffU ⟨T, hT, rfl⟩
    linarith
  linarith

/-- Monotonicity of `setOscillationOn` in the region `B` when the larger fiber is bounded. -/
theorem setOscillationOn_mono {E : Type*} {𝒜 : Set (Set E)} {B₁ B₂ : Set E}
    {F : Set E → ℝ} {S : Set E} (hB : B₁ ⊆ B₂) (hS : S ∈ 𝒜)
    (hU : BddAbove (F '' {T ∈ 𝒜 | AgreeOutside B₂ S T}))
    (hL : BddBelow (F '' {T ∈ 𝒜 | AgreeOutside B₂ S T})) :
    setOscillationOn 𝒜 B₁ F S ≤ setOscillationOn 𝒜 B₂ F S := by
  rw [setOscillationOn_def, setOscillationOn_def]
  have hsub : F '' {T ∈ 𝒜 | AgreeOutside B₁ S T} ⊆ F '' {T ∈ 𝒜 | AgreeOutside B₂ S T} :=
    image_mono fun _ hT ↦ ⟨hT.1, agreeOutside_mono hB hT.2⟩
  have hne : (F '' {T ∈ 𝒜 | AgreeOutside B₁ S T}).Nonempty :=
    ⟨F S, S, ⟨hS, agreeOutside_refl B₁ S⟩, rfl⟩
  exact sub_le_sub (csSup_le_csSup hU hne hsub) (csInf_le_csInf hL hne hsub)

/-- The extended nonnegative oscillation of a constant functional vanishes. -/
@[simp]
theorem ennOscillationOn_const {E : Type*} (𝒜 : Set (Set E)) (B : Set E) (c : ℝ) (S : Set E) :
    ennOscillationOn 𝒜 B (fun _ ↦ c) S = 0 := by
  rw [ennOscillationOn_def]
  simp

/-- Unconditional monotonicity of `ennOscillationOn` in the region `B`. -/
theorem ennOscillationOn_mono {E : Type*} {𝒜 : Set (Set E)} {B₁ B₂ : Set E}
    {F : Set E → ℝ} {S : Set E} (hB : B₁ ⊆ B₂) :
    ennOscillationOn 𝒜 B₁ F S ≤ ennOscillationOn 𝒜 B₂ F S := by
  rw [ennOscillationOn_def, ennOscillationOn_def]
  refine iSup₂_le fun S' hS' ↦ iSup₂_le fun S'' hS'' ↦ ?_
  refine le_iSup₂_of_le S' ⟨hS'.1, agreeOutside_mono hB hS'.2⟩ ?_
  exact le_iSup₂_of_le S'' ⟨hS''.1, agreeOutside_mono hB hS''.2⟩ le_rfl

/-- Any admissible perturbation outside `B` satisfies
`ENNReal.ofReal |F S' - F S| ≤ ennOscillationOn 𝒜 B F S`. -/
theorem ofReal_abs_sub_le_ennOscillationOn {E : Type*} {𝒜 : Set (Set E)} {B : Set E}
    {F : Set E → ℝ} {S S' : Set E} (hS : S ∈ 𝒜) (hS' : S' ∈ 𝒜) (hA : AgreeOutside B S S') :
    ENNReal.ofReal |F S' - F S| ≤ ennOscillationOn 𝒜 B F S := by
  rw [ennOscillationOn_def]
  refine le_iSup₂_of_le S' ⟨hS', hA⟩ ?_
  exact le_iSup₂_of_le S ⟨hS, agreeOutside_refl B S⟩ le_rfl

/-- On a bounded fiber containing `S`, `ennOscillationOn` coincides with
`ENNReal.ofReal (setOscillationOn 𝒜 B F S)`. -/
theorem ennOscillationOn_eq_ofReal_setOscillationOn {E : Type*} {𝒜 : Set (Set E)} {B : Set E}
    {F : Set E → ℝ} {S : Set E} (hS : S ∈ 𝒜)
    (hU : BddAbove (F '' {T ∈ 𝒜 | AgreeOutside B S T}))
    (hL : BddBelow (F '' {T ∈ 𝒜 | AgreeOutside B S T})) :
    ennOscillationOn 𝒜 B F S = ENNReal.ofReal (setOscillationOn 𝒜 B F S) := by
  set fib : Set (Set E) := {T ∈ 𝒜 | AgreeOutside B S T}
  have hne : (F '' fib).Nonempty := ⟨F S, S, ⟨hS, agreeOutside_refl B S⟩, rfl⟩
  have hle_ofReal : ennOscillationOn 𝒜 B F S ≤ ENNReal.ofReal (setOscillationOn 𝒜 B F S) := by
    rw [ennOscillationOn_def]
    refine iSup₂_le fun S' hS' ↦ iSup₂_le fun S'' hS'' ↦ ENNReal.ofReal_le_ofReal ?_
    rw [setOscillationOn_def, abs_sub_le_iff]
    exact ⟨sub_le_sub (le_csSup hU ⟨S', hS', rfl⟩) (csInf_le hL ⟨S'', hS'', rfl⟩),
      sub_le_sub (le_csSup hU ⟨S'', hS'', rfl⟩) (csInf_le hL ⟨S', hS', rfl⟩)⟩
  apply le_antisymm hle_ofReal
  have hne_top : ennOscillationOn 𝒜 B F S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_ofReal
  refine (ENNReal.ofReal_le_iff_le_toReal hne_top).mpr ?_
  rw [setOscillationOn_def]
  have hpair : ∀ S' ∈ fib, ∀ S'' ∈ fib,
      F S' - F S'' ≤ (ennOscillationOn 𝒜 B F S).toReal := by
    intro S' hS' S'' hS''
    have hle : ENNReal.ofReal |F S' - F S''| ≤ ennOscillationOn 𝒜 B F S := by
      rw [ennOscillationOn_def]
      exact le_iSup₂_of_le S' hS' (le_iSup₂_of_le S'' hS'' le_rfl)
    calc
      F S' - F S'' ≤ |F S' - F S''| := le_abs_self _
      _ = (ENNReal.ofReal |F S' - F S''|).toReal :=
        (ENNReal.toReal_ofReal (abs_nonneg _)).symm
      _ ≤ (ennOscillationOn 𝒜 B F S).toReal := ENNReal.toReal_mono hne_top hle
  have hsub1 : ∀ S'' ∈ fib,
      sSup (F '' fib) - (ennOscillationOn 𝒜 B F S).toReal ≤ F S'' := by
    intro S'' hS''
    have hsup : sSup (F '' fib) ≤ F S'' + (ennOscillationOn 𝒜 B F S).toReal := by
      refine csSup_le hne ?_
      rintro _ ⟨S', hS', rfl⟩
      linarith [hpair S' hS' S'' hS'']
    linarith
  have hinf : sSup (F '' fib) - (ennOscillationOn 𝒜 B F S).toReal ≤ sInf (F '' fib) := by
    refine le_csInf hne ?_
    rintro _ ⟨S'', hS'', rfl⟩
    exact hsub1 S'' hS''
  linarith

/-! ### Multiscale variance inequality -/

/-- The Duerinckx–Gloria multiscale variance inequality for a random set
`S : Ω → Set (EuclideanSpace ℝ (Fin d))` over admissible configurations `𝒜` with weight `π`.
Stated in `ℝ≥0∞` via `evariance` and Lebesgue integration so that non-integrable right-hand sides
evaluate to `∞` rather than collapsing to `0`. -/
def SatisfiesMultiscaleVariance {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (S : Ω → Set (EuclideanSpace ℝ (Fin d)))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))) (π : ℝ → ℝ) : Prop :=
  ∀ F : Set (EuclideanSpace ℝ (Fin d)) → ℝ,
    Measurable (F ∘ S) →
    evariance (fun ω ↦ F (S ω)) P ≤
      ∫⁻ ω, ∫⁻ l in Ioi (1 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin d),
        (ennOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
          ENNReal.ofReal (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume ∂volume ∂P

/-- Unfolding equality for `SatisfiesMultiscaleVariance`. -/
theorem satisfiesMultiscaleVariance_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (S : Ω → Set (EuclideanSpace ℝ (Fin d)))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))) (π : ℝ → ℝ) :
    SatisfiesMultiscaleVariance P S 𝒜 π =
      (∀ F : Set (EuclideanSpace ℝ (Fin d)) → ℝ,
        Measurable (F ∘ S) →
        evariance (fun ω ↦ F (S ω)) P ≤
          ∫⁻ ω, ∫⁻ l in Ioi (1 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin d),
            (ennOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
              ENNReal.ofReal (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume ∂volume ∂P) := by rfl

/-- Characterization of `SatisfiesMultiscaleVariance`. -/
@[simp]
theorem satisfiesMultiscaleVariance_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (S : Ω → Set (EuclideanSpace ℝ (Fin d)))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))) (π : ℝ → ℝ) :
    SatisfiesMultiscaleVariance P S 𝒜 π ↔
      ∀ F : Set (EuclideanSpace ℝ (Fin d)) → ℝ,
        Measurable (F ∘ S) →
        evariance (fun ω ↦ F (S ω)) P ≤
          ∫⁻ ω, ∫⁻ l in Ioi (1 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin d),
            (ennOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
              ENNReal.ofReal (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume ∂volume ∂P := by rfl

/-- Monotonicity of `SatisfiesMultiscaleVariance` with respect to the weight function on
`[0, ∞)`. -/
theorem SatisfiesMultiscaleVariance.mono_weight {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {S : Ω → Set (EuclideanSpace ℝ (Fin d))}
    {𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))} {π₁ π₂ : ℝ → ℝ}
    (h : SatisfiesMultiscaleVariance P S 𝒜 π₁)
    (hπ : ∀ r, 0 ≤ r → π₁ r ≤ π₂ r) :
    SatisfiesMultiscaleVariance P S 𝒜 π₂ := by
  intro F hF
  refine le_trans (h F hF) ?_
  refine lintegral_mono fun ω ↦ ?_
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
  refine lintegral_mono fun x ↦ ?_
  have hl0 : 0 ≤ l := le_trans zero_le_one (le_of_lt hl)
  have hl1 : 0 ≤ l - 1 := sub_nonneg.mpr (le_of_lt hl)
  have hpow : 0 ≤ l ^ (-(d : ℝ)) := Real.rpow_nonneg hl0 _
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hπ _ hl1) hpow)) _

/-- A deterministic (Dirac) random set satisfies the multiscale variance inequality for every
weight function `π`, since its extended variance is zero. -/
theorem SatisfiesMultiscaleVariance.of_trivial_point {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ω₀ : Ω) (S : Ω → Set (EuclideanSpace ℝ (Fin d)))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))) (π : ℝ → ℝ) :
    SatisfiesMultiscaleVariance (Measure.dirac ω₀) S 𝒜 π := by
  intro F hF
  have hvar : evariance (fun ω ↦ F (S ω)) (Measure.dirac ω₀) = 0 := by
    have hsm : StronglyMeasurable (fun ω ↦ F (S ω)) := hF.stronglyMeasurable
    rw [evariance, integral_dirac' _ _ hsm, lintegral_dirac' _]
    · simp
    · exact ((hF.sub measurable_const).eNorm).pow_const 2
  rw [hvar]
  exact bot_le

/-- Bridge from `SatisfiesMultiscaleVariance` to the real-valued Bochner-integral variance
inequality when `F` is bounded on `𝒜` and the triple real integrand is integrable at each layer. -/
theorem SatisfiesMultiscaleVariance.variance_le_integral {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {S : Ω → Set (EuclideanSpace ℝ (Fin d))}
    {𝒜 : Set (Set (EuclideanSpace ℝ (Fin d)))} {π : ℝ → ℝ}
    (h : SatisfiesMultiscaleVariance P S 𝒜 π)
    {F : Set (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hF : Measurable (F ∘ S))
    (hS : ∀ ω, S ω ∈ 𝒜)
    (hU : BddAbove (F '' 𝒜))
    (hL : BddBelow (F '' 𝒜))
    (hπ : ∀ r, 0 ≤ r → 0 ≤ π r)
    (hintX : ∀ ω, ∀ l ∈ Ioi (1 : ℝ),
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (setOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
          (l ^ (-(d : ℝ)) * π (l - 1))) volume)
    (hintL : ∀ ω,
      IntegrableOn (fun l : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        (setOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
          (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume) (Ioi (1 : ℝ)) volume)
    (hintΩ :
      Integrable (fun ω ↦ ∫ l in Ioi (1 : ℝ), ∫ x : EuclideanSpace ℝ (Fin d),
        (setOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
          (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume ∂volume) P) :
    variance (fun ω ↦ F (S ω)) P ≤
      ∫ ω, ∫ l in Ioi (1 : ℝ), ∫ x : EuclideanSpace ℝ (Fin d),
        (setOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
          (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume ∂volume ∂P := by
  have hev := h F hF
  have hfibU : ∀ ω x l, BddAbove (F '' {T ∈ 𝒜 | AgreeOutside (Metric.ball x l) (S ω) T}) :=
    fun _ _ _ ↦ hU.mono (image_mono fun _ hT ↦ hT.1)
  have hfibL : ∀ ω x l, BddBelow (F '' {T ∈ 𝒜 | AgreeOutside (Metric.ball x l) (S ω) T}) :=
    fun _ _ _ ↦ hL.mono (image_mono fun _ hT ↦ hT.1)
  have hinner : ∀ ω, ∀ l ∈ Ioi (1 : ℝ),
      (∫⁻ x : EuclideanSpace ℝ (Fin d),
        (ennOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
          ENNReal.ofReal (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume) =
      ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin d),
        (setOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
          (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume) := by
    intro ω l hl
    have hnn_x : ∀ x : EuclideanSpace ℝ (Fin d),
        0 ≤ (setOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
          (l ^ (-(d : ℝ)) * π (l - 1)) := by
      intro x
      refine mul_nonneg (sq_nonneg _) ?_
      exact mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hl)) _)
        (hπ _ (sub_nonneg.mpr (le_of_lt hl)))
    rw [ofReal_integral_eq_lintegral_ofReal (hintX ω l hl) (Filter.Eventually.of_forall hnn_x)]
    refine lintegral_congr fun x ↦ ?_
    rw [ennOscillationOn_eq_ofReal_setOscillationOn (hS ω) (hfibU ω x l) (hfibL ω x l)]
    have hosc_nn : 0 ≤ setOscillationOn 𝒜 (Metric.ball x l) F (S ω) :=
      setOscillationOn_nonneg (hS ω) (hfibU ω x l) (hfibL ω x l)
    rw [← ENNReal.ofReal_pow hosc_nn 2, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hmid : ∀ ω,
      (∫⁻ l in Ioi (1 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin d),
        (ennOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
          ENNReal.ofReal (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume ∂volume) =
      ENNReal.ofReal (∫ l in Ioi (1 : ℝ), ∫ x : EuclideanSpace ℝ (Fin d),
        (setOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
          (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume ∂volume) := by
    intro ω
    have hnn_l : ∀ᵐ l ∂(volume.restrict (Ioi (1 : ℝ))),
        0 ≤ ∫ x : EuclideanSpace ℝ (Fin d),
          (setOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
            (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
      refine integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) ?_
      exact mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hl)) _)
        (hπ _ (sub_nonneg.mpr (le_of_lt hl)))
    rw [ofReal_integral_eq_lintegral_ofReal (hintL ω) hnn_l]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    exact hinner ω l hl
  have houter :
      (∫⁻ ω, ∫⁻ l in Ioi (1 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin d),
        (ennOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
          ENNReal.ofReal (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume ∂volume ∂P) =
      ENNReal.ofReal (∫ ω, ∫ l in Ioi (1 : ℝ), ∫ x : EuclideanSpace ℝ (Fin d),
        (setOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
          (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume ∂volume ∂P) := by
    have hnn_ω : ∀ ω,
        0 ≤ ∫ l in Ioi (1 : ℝ), ∫ x : EuclideanSpace ℝ (Fin d),
          (setOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
            (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume ∂volume := by
      intro ω
      refine setIntegral_nonneg measurableSet_Ioi fun l hl ↦ ?_
      refine integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) ?_
      exact mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hl)) _)
        (hπ _ (sub_nonneg.mpr (le_of_lt hl)))
    rw [ofReal_integral_eq_lintegral_ofReal hintΩ (Filter.Eventually.of_forall hnn_ω)]
    exact lintegral_congr hmid
  rw [houter] at hev
  have hrhs_nn :
      0 ≤ ∫ ω, ∫ l in Ioi (1 : ℝ), ∫ x : EuclideanSpace ℝ (Fin d),
        (setOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
          (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume ∂volume ∂P := by
    refine integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Ioi fun l hl ↦ ?_
    refine integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) ?_
    exact mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_of_lt hl)) _)
      (hπ _ (sub_nonneg.mpr (le_of_lt hl)))
  rw [variance]
  calc
    (evariance (fun ω ↦ F (S ω)) P).toReal
        ≤ (ENNReal.ofReal (∫ ω, ∫ l in Ioi (1 : ℝ), ∫ x : EuclideanSpace ℝ (Fin d),
            (setOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
              (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume ∂volume ∂P)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hev
    _ = ∫ ω, ∫ l in Ioi (1 : ℝ), ∫ x : EuclideanSpace ℝ (Fin d),
          (setOscillationOn 𝒜 (Metric.ball x l) F (S ω)) ^ 2 *
            (l ^ (-(d : ℝ)) * π (l - 1)) ∂volume ∂volume ∂P :=
          ENNReal.toReal_ofReal hrhs_nn

/-! ### Hard-core separation and Matérn hard-core thinning -/

/-- A point set `C : Set E` is `δ`-hard-core separated if every pair of distinct points in `C` lies
at distance strictly greater than `δ`. -/
def IsHardcoreSeparated {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (C : Set E) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → δ < dist x y

/-- Unfolding equality for `IsHardcoreSeparated`. -/
theorem isHardcoreSeparated_def {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (C : Set E) :
    IsHardcoreSeparated δ C = (∀ x ∈ C, ∀ y ∈ C, x ≠ y → δ < dist x y) := by rfl

/-- Characterization of `IsHardcoreSeparated`. -/
@[simp]
theorem isHardcoreSeparated_iff {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (C : Set E) :
    IsHardcoreSeparated δ C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → δ < dist x y := by rfl

/-- The empty set is `δ`-hard-core separated for every `δ`. -/
theorem isHardcoreSeparated_empty {E : Type*} [PseudoMetricSpace E] (δ : ℝ) :
    IsHardcoreSeparated δ (∅ : Set E) := by
  intro x hx
  exact (notMem_empty x hx).elim

/-- Every singleton set is `δ`-hard-core separated for every `δ`. -/
theorem isHardcoreSeparated_singleton {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (x : E) :
    IsHardcoreSeparated δ ({x} : Set E) := by
  intro a ha b hb hab
  exact (hab (ha.trans hb.symm)).elim

/-- Hard-core separation passes to subsets. -/
theorem IsHardcoreSeparated.mono_set {E : Type*} [PseudoMetricSpace E] {δ : ℝ} {C₁ C₂ : Set E}
    (h : IsHardcoreSeparated δ C₂) (hsub : C₁ ⊆ C₂) : IsHardcoreSeparated δ C₁ :=
  fun x hx y hy hne ↦ h x (hsub hx) y (hsub hy) hne

/-- Hard-core separation is antitone in the separation threshold `δ`. -/
theorem IsHardcoreSeparated.anti_dist {E : Type*} [PseudoMetricSpace E] {δ₁ δ₂ : ℝ} {C : Set E}
    (h : IsHardcoreSeparated δ₂ C) (hδ : δ₁ ≤ δ₂) : IsHardcoreSeparated δ₁ C :=
  fun x hx y hy hne ↦ lt_of_le_of_lt hδ (h x hx y hy hne)

/-- An indexed family of inclusions `s : ι → Set E` is `δ`-separated if the extended infimum
distance between `s i` and `s j` strictly exceeds `ENNReal.ofReal δ` whenever `i ≠ j`. Using
`Metric.infEDist` avoids the `infDist ∅ = 0` totalization trap. -/
def AreInclusionsSeparated {ι E : Type*} [PseudoMetricSpace E] (δ : ℝ) (s : ι → Set E) : Prop :=
  ∀ i j, i ≠ j → ENNReal.ofReal δ < ⨅ x ∈ s i, Metric.infEDist x (s j)

/-- Unfolding equality for `AreInclusionsSeparated`. -/
theorem areInclusionsSeparated_def {ι E : Type*} [PseudoMetricSpace E] (δ : ℝ) (s : ι → Set E) :
    AreInclusionsSeparated δ s =
      (∀ i j, i ≠ j → ENNReal.ofReal δ < ⨅ x ∈ s i, Metric.infEDist x (s j)) := by rfl

/-- Characterization of `AreInclusionsSeparated`. -/
@[simp]
theorem areInclusionsSeparated_iff {ι E : Type*} [PseudoMetricSpace E] (δ : ℝ) (s : ι → Set E) :
    AreInclusionsSeparated δ s ↔
      ∀ i j, i ≠ j → ENNReal.ofReal δ < ⨅ x ∈ s i, Metric.infEDist x (s j) := by rfl

/-- Points belonging to distinct `δ`-separated inclusions lie at distance strictly greater than
`δ`. -/
theorem AreInclusionsSeparated.dist_gt {ι E : Type*} [PseudoMetricSpace E] {δ : ℝ}
    {s : ι → Set E} (h : AreInclusionsSeparated δ s) {i j : ι} (hij : i ≠ j)
    {x y : E} (hx : x ∈ s i) (hy : y ∈ s j) : δ < dist x y := by
  have hlt : ENNReal.ofReal δ < edist x y := by
    calc
      ENNReal.ofReal δ < ⨅ x' ∈ s i, Metric.infEDist x' (s j) := h i j hij
      _ ≤ Metric.infEDist x (s j) := iInf₂_le x hx
      _ ≤ edist x y := Metric.infEDist_le_edist_of_mem hy
  rw [edist_dist] at hlt
  by_contra hle
  push Not at hle
  exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hlt

/-- Distinct `δ`-separated inclusions with `0 ≤ δ` are pairwise disjoint. -/
theorem AreInclusionsSeparated.disjoint {ι E : Type*} [PseudoMetricSpace E] {δ : ℝ}
    {s : ι → Set E} (h : AreInclusionsSeparated δ s) (hδ : 0 ≤ δ) {i j : ι} (hij : i ≠ j) :
    Disjoint (s i) (s j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hgt : δ < dist x x := h.dist_gt hij hxi hxj
  rw [dist_self] at hgt
  linarith

/-- Matérn Type I hard-core thinning of radius `R`: retains all points of `C` that have no other
point of `C` within distance `R`. -/
def maternTypeIThinning {E : Type*} [PseudoMetricSpace E] (R : ℝ) (C : Set E) : Set E :=
  {x ∈ C | ∀ y ∈ C, y ≠ x → R < dist x y}

/-- Unfolding equality for `maternTypeIThinning`. -/
theorem maternTypeIThinning_def {E : Type*} [PseudoMetricSpace E] (R : ℝ) (C : Set E) :
    maternTypeIThinning R C = {x ∈ C | ∀ y ∈ C, y ≠ x → R < dist x y} := by rfl

/-- Membership characterization for `maternTypeIThinning`. -/
@[simp]
theorem mem_maternTypeIThinning_iff {E : Type*} [PseudoMetricSpace E] (R : ℝ) (C : Set E)
    (x : E) :
    x ∈ maternTypeIThinning R C ↔ x ∈ C ∧ ∀ y ∈ C, y ≠ x → R < dist x y := by rfl

/-- Matérn Type I thinning is a subset of the original point set. -/
theorem maternTypeIThinning_subset {E : Type*} [PseudoMetricSpace E] (R : ℝ) (C : Set E) :
    maternTypeIThinning R C ⊆ C :=
  fun _ hx ↦ hx.1

/-- The output of Matérn Type I thinning is `R`-hard-core separated. -/
theorem isHardcoreSeparated_maternTypeIThinning {E : Type*} [PseudoMetricSpace E]
    (R : ℝ) (C : Set E) :
    IsHardcoreSeparated R (maternTypeIThinning R C) :=
  fun _ hx y hy hxy ↦ hx.2 y hy.1 hxy.symm

/-- Matérn Type I thinning on locally finite `PointConfig` configurations. -/
def PointConfig.maternTypeIThinning {E : Type*} [PseudoMetricSpace E]
    (R : ℝ) (ω : PointConfig E) : PointConfig E :=
  ⟨ProbabilityTheory.maternTypeIThinning R ω.pts,
    ω.isLocallyFinite.subset (maternTypeIThinning_subset R ω.pts)⟩

/-- Unfolding equality for `PointConfig.maternTypeIThinning`. -/
theorem PointConfig.maternTypeIThinning_def {E : Type*} [PseudoMetricSpace E]
    (R : ℝ) (ω : PointConfig E) :
    ω.maternTypeIThinning R =
      ⟨ProbabilityTheory.maternTypeIThinning R ω.pts,
        ω.isLocallyFinite.subset (maternTypeIThinning_subset R ω.pts)⟩ := by rfl

/-- Underlying point set of `PointConfig.maternTypeIThinning`. -/
@[simp]
theorem PointConfig.pts_maternTypeIThinning {E : Type*} [PseudoMetricSpace E]
    (R : ℝ) (ω : PointConfig E) :
    (ω.maternTypeIThinning R).pts = ProbabilityTheory.maternTypeIThinning R ω.pts := by rfl

/-- The underlying point set of `PointConfig.maternTypeIThinning` is `R`-hard-core separated. -/
theorem PointConfig.isHardcoreSeparated_pts_maternTypeIThinning {E : Type*} [PseudoMetricSpace E]
    (R : ℝ) (ω : PointConfig E) :
    IsHardcoreSeparated R (ω.maternTypeIThinning R).pts :=
  isHardcoreSeparated_maternTypeIThinning R ω.pts

/-- Matérn Type II hard-core thinning of radius `R` on a marked point configuration
`M : Set (E × ℝ)`: retains a location `x` if it carries a mark `t` strictly smaller than the mark
of every distinct point within distance `R`. -/
def maternTypeIIThinning {E : Type*} [PseudoMetricSpace E] (R : ℝ) (M : Set (E × ℝ)) : Set E :=
  {x | ∃ t, (x, t) ∈ M ∧ ∀ y s, (y, s) ∈ M → y ≠ x → dist x y ≤ R → t < s}

/-- Unfolding equality for `maternTypeIIThinning`. -/
theorem maternTypeIIThinning_def {E : Type*} [PseudoMetricSpace E] (R : ℝ) (M : Set (E × ℝ)) :
    maternTypeIIThinning R M =
      {x | ∃ t, (x, t) ∈ M ∧ ∀ y s, (y, s) ∈ M → y ≠ x → dist x y ≤ R → t < s} := by rfl

/-- Membership characterization for `maternTypeIIThinning`. -/
@[simp]
theorem mem_maternTypeIIThinning_iff {E : Type*} [PseudoMetricSpace E] (R : ℝ) (M : Set (E × ℝ))
    (x : E) :
    x ∈ maternTypeIIThinning R M ↔
      ∃ t, (x, t) ∈ M ∧ ∀ y s, (y, s) ∈ M → y ≠ x → dist x y ≤ R → t < s := by rfl

/-- Matérn Type II thinning is a subset of the projected spatial locations `Prod.fst '' M`. -/
theorem maternTypeIIThinning_subset_fst {E : Type*} [PseudoMetricSpace E]
    (R : ℝ) (M : Set (E × ℝ)) :
    maternTypeIIThinning R M ⊆ Prod.fst '' M := by
  rintro x ⟨t, hxt, _⟩
  exact ⟨(x, t), hxt, rfl⟩

/-- The output of Matérn Type II thinning is unconditionally `R`-hard-core separated. -/
theorem isHardcoreSeparated_maternTypeIIThinning {E : Type*} [PseudoMetricSpace E]
    (R : ℝ) (M : Set (E × ℝ)) :
    IsHardcoreSeparated R (maternTypeIIThinning R M) := by
  rintro x ⟨t, hxt, hx⟩ y ⟨s, hys, hy⟩ hxy
  by_contra hle
  push Not at hle
  have hts : t < s := hx y s hys hxy.symm hle
  have hst : s < t := hy x t hxt hxy (by rwa [dist_comm])
  exact lt_asymm hts hst

/-- Matérn Type I thinning commutes with spatial translations. -/
theorem maternTypeIThinning_equivariant {E : Type*} [SeminormedAddCommGroup E]
    (R : ℝ) (C : Set E) (v : E) :
    maternTypeIThinning R ((fun x ↦ x + v) '' C) =
      (fun x ↦ x + v) '' maternTypeIThinning R C := by
  ext z
  simp only [mem_maternTypeIThinning_iff, mem_image]
  constructor
  · rintro ⟨⟨x, hxC, rfl⟩, hfar⟩
    refine ⟨x, ⟨hxC, fun y hyC hyx ↦ ?_⟩, rfl⟩
    have hneq : y + v ≠ x + v := fun h ↦ hyx (add_right_cancel h)
    simpa [dist_add_right] using hfar (y + v) ⟨y, hyC, rfl⟩ hneq
  · rintro ⟨x, ⟨hxC, hfar⟩, rfl⟩
    refine ⟨⟨x, hxC, rfl⟩, ?_⟩
    rintro _ ⟨y, hyC, rfl⟩ hneq
    have hyx : y ≠ x := fun h ↦ hneq (congrArg (· + v) h)
    simpa [dist_add_right] using hfar y hyC hyx

/-- Matérn Type II thinning commutes with spatial translations (leaving marks unchanged). -/
theorem maternTypeIIThinning_equivariant {E : Type*} [SeminormedAddCommGroup E]
    (R : ℝ) (M : Set (E × ℝ)) (v : E) :
    maternTypeIIThinning R ((fun p : E × ℝ ↦ (p.1 + v, p.2)) '' M) =
      (fun x ↦ x + v) '' maternTypeIIThinning R M := by
  ext z
  simp only [mem_maternTypeIIThinning_iff, mem_image]
  constructor
  · rintro ⟨t, ⟨⟨x, t'⟩, hM, hpair⟩, hmin⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    refine ⟨x, ⟨t', hM, fun y s hyM hyx hdist ↦ ?_⟩, rfl⟩
    have hneq : y + v ≠ x + v := fun h ↦ hyx (add_right_cancel h)
    refine hmin (y + v) s ⟨(y, s), hyM, rfl⟩ hneq ?_
    simpa [dist_add_right] using hdist
  · rintro ⟨x, ⟨t, hxt, hmin⟩, rfl⟩
    refine ⟨t, ⟨(x, t), hxt, rfl⟩, ?_⟩
    rintro _ s ⟨⟨y, s'⟩, hyM, hpair⟩ hneq hdist
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    have hyx : y ≠ x := fun h ↦ hneq (congrArg (· + v) h)
    refine hmin y s' hyM hyx ?_
    simpa [dist_add_right] using hdist

private lemma mem_cthickening_of_dist_le {E : Type*} [PseudoMetricSpace E]
    {R : ℝ} {B : Set E} {x y : E} (hx : x ∈ B) (hdist : dist x y ≤ R) :
    y ∈ Metric.cthickening R B := by
  rw [Metric.mem_cthickening_iff]
  calc
    Metric.infEDist y B ≤ edist y x := Metric.infEDist_le_edist_of_mem hx
    _ = ENNReal.ofReal (dist x y) := by rw [edist_comm, edist_dist]
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal hdist

/-- Finite-range locality of Matérn Type I thinning: the thinned set inside `B` depends only on
the input configuration inside the closed `R`-thickening `Metric.cthickening R B`. -/
theorem maternTypeIThinning_local {E : Type*} [PseudoMetricSpace E]
    (R : ℝ) (B C₁ C₂ : Set E)
    (h : C₁ ∩ Metric.cthickening R B = C₂ ∩ Metric.cthickening R B) :
    maternTypeIThinning R C₁ ∩ B = maternTypeIThinning R C₂ ∩ B := by
  have hmem : ∀ z ∈ Metric.cthickening R B, z ∈ C₁ ↔ z ∈ C₂ := by
    intro z hz
    have hiff : z ∈ C₁ ∩ Metric.cthickening R B ↔ z ∈ C₂ ∩ Metric.cthickening R B := by
      rw [h]
    simpa [hz] using hiff
  ext x
  simp only [mem_inter_iff, mem_maternTypeIThinning_iff]
  constructor
  · rintro ⟨⟨hxC₁, hfar⟩, hxB⟩
    have hxthick : x ∈ Metric.cthickening R B := by
      rw [Metric.mem_cthickening_iff, Metric.infEDist_zero_of_mem hxB]
      exact bot_le
    refine ⟨⟨(hmem x hxthick).mp hxC₁, fun y hyC₂ hyx ↦ ?_⟩, hxB⟩
    by_contra hle
    push Not at hle
    have hyC₁ : y ∈ C₁ := (hmem y (mem_cthickening_of_dist_le hxB hle)).mpr hyC₂
    exact not_lt_of_ge hle (hfar y hyC₁ hyx)
  · rintro ⟨⟨hxC₂, hfar⟩, hxB⟩
    have hxthick : x ∈ Metric.cthickening R B := by
      rw [Metric.mem_cthickening_iff, Metric.infEDist_zero_of_mem hxB]
      exact bot_le
    refine ⟨⟨(hmem x hxthick).mpr hxC₂, fun y hyC₁ hyx ↦ ?_⟩, hxB⟩
    by_contra hle
    push Not at hle
    have hyC₂ : y ∈ C₂ := (hmem y (mem_cthickening_of_dist_le hxB hle)).mp hyC₁
    exact not_lt_of_ge hle (hfar y hyC₂ hyx)

/-- Finite-range locality of Matérn Type II thinning: the thinned set inside `B` depends only on
the marked configuration inside `Metric.cthickening R B ×ˢ Set.univ`. -/
theorem maternTypeIIThinning_local {E : Type*} [PseudoMetricSpace E]
    (R : ℝ) (B : Set E) (M₁ M₂ : Set (E × ℝ))
    (h : M₁ ∩ (Metric.cthickening R B ×ˢ (univ : Set ℝ)) =
      M₂ ∩ (Metric.cthickening R B ×ˢ (univ : Set ℝ))) :
    maternTypeIIThinning R M₁ ∩ B = maternTypeIIThinning R M₂ ∩ B := by
  have hmem : ∀ z ∈ Metric.cthickening R B, ∀ t : ℝ, (z, t) ∈ M₁ ↔ (z, t) ∈ M₂ := by
    intro z hz t
    have hiff : (z, t) ∈ M₁ ∩ (Metric.cthickening R B ×ˢ (univ : Set ℝ)) ↔
        (z, t) ∈ M₂ ∩ (Metric.cthickening R B ×ˢ (univ : Set ℝ)) := by
      rw [h]
    simpa [hz] using hiff
  ext x
  simp only [mem_inter_iff, mem_maternTypeIIThinning_iff]
  constructor
  · rintro ⟨⟨t, hxt, hmin⟩, hxB⟩
    have hxthick : x ∈ Metric.cthickening R B := by
      rw [Metric.mem_cthickening_iff, Metric.infEDist_zero_of_mem hxB]
      exact bot_le
    refine ⟨⟨t, (hmem x hxthick t).mp hxt, fun y s hyM₂ hyx hdist ↦ ?_⟩, hxB⟩
    have hyM₁ : (y, s) ∈ M₁ := (hmem y (mem_cthickening_of_dist_le hxB hdist) s).mpr hyM₂
    exact hmin y s hyM₁ hyx hdist
  · rintro ⟨⟨t, hxt, hmin⟩, hxB⟩
    have hxthick : x ∈ Metric.cthickening R B := by
      rw [Metric.mem_cthickening_iff, Metric.infEDist_zero_of_mem hxB]
      exact bot_le
    refine ⟨⟨t, (hmem x hxthick t).mpr hxt, fun y s hyM₁ hyx hdist ↦ ?_⟩, hxB⟩
    have hyM₂ : (y, s) ∈ M₂ := (hmem y (mem_cthickening_of_dist_le hxB hdist) s).mp hyM₁
    exact hmin y s hyM₂ hyx hdist

/-- Positive witness on `ℝ`: there exists an explicit finite marked configuration whose Matérn
Type II thinning strictly contains its Matérn Type I thinning, with both outputs nonempty and
`1`-hard-core separated. -/
theorem exists_maternTypeI_ssubset_typeII :
    ∃ (C : Set ℝ) (M : Set (ℝ × ℝ)),
      C.Finite ∧ M.Finite ∧ Prod.fst '' M = C ∧
      (maternTypeIThinning 1 C).Nonempty ∧
      maternTypeIThinning 1 C ⊂ maternTypeIIThinning 1 M ∧
      IsHardcoreSeparated 1 (maternTypeIThinning 1 C) ∧
      IsHardcoreSeparated 1 (maternTypeIIThinning 1 M) := by
  let C : Set ℝ := {0, (1 / 2 : ℝ), 2}
  let M : Set (ℝ × ℝ) := {(0, 0), ((1 / 2 : ℝ), 1), (2, 0)}
  refine ⟨C, M, ?_, ?_, ?_, ?_, ?_,
    isHardcoreSeparated_maternTypeIThinning 1 C,
    isHardcoreSeparated_maternTypeIIThinning 1 M⟩
  · exact (Set.finite_singleton _).union ((Set.finite_singleton _).union (Set.finite_singleton _))
  · exact (Set.finite_singleton _).union ((Set.finite_singleton _).union (Set.finite_singleton _))
  · ext x
    simp [C, M]
  · refine ⟨2, ?_⟩
    simp only [mem_maternTypeIThinning_iff, C, mem_insert_iff, mem_singleton_iff]
    refine ⟨by simp, ?_⟩
    rintro y (rfl | rfl | rfl) hy
    · norm_num [Real.dist_eq]
    · norm_num [Real.dist_eq]
    · exact (hy rfl).elim
  · refine ⟨?_, ?_⟩
    · intro x hx
      have hx2 : x = 2 := by
        simp only [mem_maternTypeIThinning_iff, C, mem_insert_iff, mem_singleton_iff] at hx
        rcases hx.1 with rfl | rfl | rfl
        · exfalso
          have h1 := hx.2 (1 / 2 : ℝ) (Or.inr (Or.inl rfl)) (by norm_num)
          norm_num [Real.dist_eq] at h1
        · exfalso
          have h1 := hx.2 0 (Or.inl rfl) (by norm_num)
          norm_num [Real.dist_eq] at h1
        · rfl
      subst hx2
      refine ⟨0, Or.inr (Or.inr rfl), ?_⟩
      rintro y s (h | h | h) hy hdist
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        norm_num [Real.dist_eq] at hdist
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        norm_num [Real.dist_eq] at hdist
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact (hy rfl).elim
    · intro hsub
      have h0II : (0 : ℝ) ∈ maternTypeIIThinning 1 M := by
        refine ⟨0, Or.inl rfl, ?_⟩
        rintro y s (h | h | h) hy hdist
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact (hy rfl).elim
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          norm_num
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          norm_num [Real.dist_eq] at hdist
      have h0I := hsub h0II
      have h1 := h0I.2 (1 / 2 : ℝ) (Or.inr (Or.inl rfl)) (by norm_num)
      norm_num [Real.dist_eq] at h1

/-- Negative witness on `ℝ`: two distinct points at distance `1 / 2 ≤ 1` fail to be
`1`-hard-core separated. -/
theorem not_isHardcoreSeparated_pair :
    ¬ IsHardcoreSeparated (1 : ℝ) ({0, (1 / 2 : ℝ)} : Set ℝ) := by
  intro h
  have hgt : (1 : ℝ) < dist (0 : ℝ) (1 / 2 : ℝ) :=
    h 0 (Or.inl rfl) (1 / 2 : ℝ) (Or.inr rfl) (by norm_num)
  norm_num [Real.dist_eq] at hgt

end ProbabilityTheory
