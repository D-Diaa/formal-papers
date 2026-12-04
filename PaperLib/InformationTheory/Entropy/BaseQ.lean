module

public import PaperLib.InformationTheory.Entropy.ChannelCapacity
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Cryptography.LinearHashSmoothing.Distances
public import PaperLib.InformationTheory.Entropy.GraphEntropy.Defs
public import PaperLib.InformationTheory.Entropy.GraphEntropy.Korner
public import PaperLib.InformationTheory.Entropy.GraphEntropy.AlonOrlitsky
public import PaperLib.InformationTheory.SourceCoding.OneToOneCode.Bounds
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Base-$q$ Discrete Entropy, Conditional Entropy, and Graph Entropy

This module develops a unified base-$q$ discrete information-theoretic API for finite-alphabet
Shannon entropy, random-variable Shannon entropy, conditional entropy, conditional mutual
information, Fano's inequality, and base-$q$ chromatic and Körner graph entropy, bridging
`PaperLib.InformationTheory.Entropy.{ChannelCapacity,Conditional,SourceCoding}`,
`PaperLib.InformationTheory.Cryptography.LinearHashSmoothing.Distances`,
`PaperLib.InformationTheory.SourceCoding.OneToOneCode.Bounds` (which provides `binEntropyBase`),
and `PaperLib.InformationTheory.Entropy.GraphEntropy.{Defs,Korner,AlonOrlitsky}`.

All results are proved under standard Lean axioms.

## Main declarations
- `shannonEntropyBase`, `shannonEntropyRVBase`, `condEntropyRVBase`, `condMutualInfoRVBase`:
  base-$q$ discrete entropies and conditional mutual information.
- `pmfEntropyBase_eq_shannonEntropyBase_toMeasure`, `shannonEntropyRVBase_toMeasure_map`,
  `shannonEntropyRVBase_prod_eq_right`, `shannonEntropyRVBase_prod_eq_left`,
  `condEntropyRVBase_prod_left`, `mutualInfoRVBase_eq_sub_condEntropyRVBase`,
  `shannonEntropyRVBase_eq_mutualInfoRVBase_of_comp`, `condMutualInfoRVBase_nonneg`:
  base-$q$ chain rules, conditioning inequalities, and mutual-information identities.
- `condEntropyRVBase_le_binEntropyBase_add_mul_logb`,
  `condEntropyRVBase_le_binEntropyBase_of_card_two`, `binEntropyBase_two_inv_two`,
  `binEntropyBase_half_two`, `binEntropyBase_mono_on_Icc_half`:
  base-$q$ Fano inequalities and binary-entropy monotonicity.
- `chromaticEntropyBase`, `kornerEntropyBase`,
  `chromaticEntropyBase_eq_sInf`, `kornerEntropyBase_le_chromaticEntropyBase`,
  `kornerEntropyBase_orPow`, `tendsto_chromaticEntropyBase_orPow_div_eq_kornerEntropyBase`:
  base-$q$ chromatic and Körner graph entropies and their asymptotic OR-power bridge.
-/

public section
noncomputable section

open Filter MeasureTheory Topology
open PaperLib.InformationTheory (mutualInfoRVBase mutualInfoRVBase_def binEntropyBase
  binEntropyBase_def)

namespace InformationTheory

private lemma log_two_div_log_nat_nonneg (q : ℕ) : 0 ≤ Real.log 2 / Real.log (q : ℝ) :=
  div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_natCast_nonneg q)

private lemma pmfEntropyBase_eq_two_mul_log_div {X : Type*} [Fintype X] (q : ℕ) (p : PMF X) :
    pmfEntropyBase q p = pmfEntropyBase 2 p * (Real.log 2 / Real.log (q : ℝ)) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [pmfEntropyBase_def, pmfEntropyBase_two_eq, pmfShannonEntropyReal_def]
  by_cases hq : Real.log (q : ℝ) = 0
  · simp [hq]
  · field_simp [hlog2, hq]

private lemma measurable_of_finite_singleton {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (f : X → Y) : Measurable f := by
  intro s _
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hs : f ⁻¹' s = ⋃ x ∈ Finset.univ.filter (fun x ↦ f x ∈ s), ({x} : Set X) := by
    ext x
    simp
  rw [hs]
  exact Finset.measurableSet_biUnion _ fun x _ ↦ measurableSet_singleton x

/-! ### Base-$q$ Shannon, conditional, and binary entropy definitions -/

section Definitions

variable {Ω X Y Z : Type*}

/-- Base-$q$ discrete Shannon entropy $H_q(\mu) = H_{\mathbb{R}}(\mu) / \log q$. -/
def shannonEntropyBase [Fintype X] [MeasurableSpace X] (q : ℕ) (μ : Measure X) : ℝ :=
  shannonEntropyReal μ / Real.log (q : ℝ)

/-- Definitional unfolding of `shannonEntropyBase`. -/
lemma shannonEntropyBase_def [Fintype X] [MeasurableSpace X] (q : ℕ) (μ : Measure X) :
    shannonEntropyBase q μ = shannonEntropyReal μ / Real.log (q : ℝ) := by
  rfl

/-- Base-$q$ Shannon entropy $H_{P,q}(X) = H_{P,\mathbb{R}}(X) / \log q$ of a random variable. -/
def shannonEntropyRVBase [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y]
    (q : ℕ) (X : Ω → Y) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal X P / Real.log (q : ℝ)

/-- Definitional unfolding of `shannonEntropyRVBase`. -/
lemma shannonEntropyRVBase_def [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y]
    (q : ℕ) (X : Ω → Y) (P : Measure Ω) :
    shannonEntropyRVBase q X P = shannonEntropyRVReal X P / Real.log (q : ℝ) := by
  rfl

/-- Base-$q$ conditional Shannon entropy
$H_{P,q}(U \mid V) = H_{P,\mathbb{R}}(U \mid V) / \log q$. -/
def condEntropyRVBase [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (q : ℕ) (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  condEntropyRVReal U V P / Real.log (q : ℝ)

/-- Definitional unfolding of `condEntropyRVBase`. -/
lemma condEntropyRVBase_def [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (q : ℕ) (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyRVBase q U V P = condEntropyRVReal U V P / Real.log (q : ℝ) := by
  rfl

/-- Base-$q$ conditional mutual information
$I_{P,q}(U; V \mid W) = I_{P,\mathbb{R}}(U; V \mid W) / \log q$. -/
def condMutualInfoRVBase [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (q : ℕ) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal U V W P / Real.log (q : ℝ)

/-- Definitional unfolding of `condMutualInfoRVBase`. -/
lemma condMutualInfoRVBase_def [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (q : ℕ) (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) :
    condMutualInfoRVBase q U V W P = condMutualInfoRVReal U V W P / Real.log (q : ℝ) := by
  rfl

end Definitions

/-! ### Core base-$q$ identities and inequalities -/

section CoreIdentities

variable {Ω X Y Z : Type*} [MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- Base-$q$ PMF entropy agrees with base-$q$ measure Shannon entropy of `p.toMeasure`. -/
theorem pmfEntropyBase_eq_shannonEntropyBase_toMeasure [Fintype X] (q : ℕ) (p : PMF X) :
    pmfEntropyBase q p = shannonEntropyBase q p.toMeasure := by
  rw [pmfEntropyBase_def, shannonEntropyBase_def, shannonEntropyReal_toMeasure,
    pmfShannonEntropyReal_def]

/-- Base-$q$ random-variable entropy under `p.toMeasure` equals base-$q$ PMF entropy of
`p.map f`. -/
theorem shannonEntropyRVBase_toMeasure_map [Finite X] [Fintype Y] (q : ℕ) (f : X → Y) (p : PMF X) :
    shannonEntropyRVBase q f p.toMeasure = pmfEntropyBase q (p.map f) := by
  have hf : Measurable f := measurable_of_finite_singleton f
  rw [shannonEntropyRVBase_def, shannonEntropyRVReal_def, PMF.toMeasure_map f p hf,
    ← shannonEntropyBase_def, ← pmfEntropyBase_eq_shannonEntropyBase_toMeasure]

omit [MeasurableSingletonClass Y] in
/-- Base-$q$ random-variable Shannon entropy is nonnegative. -/
theorem shannonEntropyRVBase_nonneg [Fintype Y] (q : ℕ) {U : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    0 ≤ shannonEntropyRVBase q U P := by
  have : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  rw [shannonEntropyRVBase_def, shannonEntropyRVReal_def]
  exact div_nonneg (shannonEntropyReal_nonneg (P.map U)) (Real.log_natCast_nonneg q)

/-- Base-$q$ random-variable Shannon entropy is bounded above by $\log_q |Y|$. -/
theorem shannonEntropyRVBase_le_logb_card [Fintype Y] (q : ℕ) {U : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    shannonEntropyRVBase q U P ≤ Real.logb (q : ℝ) (Fintype.card Y) := by
  have : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  rw [shannonEntropyRVBase_def, shannonEntropyRVReal_def, Real.logb]
  exact div_le_div_of_nonneg_right (shannonEntropyReal_le_log_card (P.map U))
    (Real.log_natCast_nonneg q)

/-- Base-$q$ Shannon entropy of a constant random variable vanishes. -/
@[simp] theorem shannonEntropyRVBase_const [Fintype Y] (q : ℕ) (c : Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    shannonEntropyRVBase q (fun _ : Ω ↦ c) P = 0 := by
  rw [shannonEntropyRVBase_def, shannonEntropyRVReal_const, zero_div]

/-- Base-$q$ conditional Shannon entropy is nonnegative. -/
theorem condEntropyRVBase_nonneg [Fintype X] [Fintype Y] (q : ℕ) (U : Ω → X) (V : Ω → Y)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ condEntropyRVBase q U V P := by
  rw [condEntropyRVBase_def]
  exact div_nonneg (condEntropyRVReal_nonneg U V P) (Real.log_natCast_nonneg q)

/-- Conditioning does not increase base-$q$ Shannon entropy. -/
theorem condEntropyRVBase_le_shannonEntropyRVBase [Fintype X] [Fintype Y] (q : ℕ) {U : Ω → X}
    {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyRVBase q U V P ≤ shannonEntropyRVBase q U P := by
  rw [condEntropyRVBase_def, shannonEntropyRVBase_def]
  exact div_le_div_of_nonneg_right (condEntropyRVReal_le_shannonEntropyRVReal hU hV)
    (Real.log_natCast_nonneg q)

/-- A deterministic function of the conditioning variable has zero base-$q$ conditional entropy. -/
@[simp] theorem condEntropyRVBase_comp_self [Fintype X] [Fintype Y] (q : ℕ) {g : Y → X}
    {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : Measurable g) (hV : AEMeasurable V P) :
    condEntropyRVBase q (g ∘ V) V P = 0 := by
  rw [condEntropyRVBase_def, condEntropyRVReal_comp_self hg hV, zero_div]

/-- Base-$q$ conditional Shannon entropy of a constant variable vanishes. -/
@[simp] theorem condEntropyRVBase_const_left [Fintype X] [Fintype Y] (q : ℕ) (c : X) {V : Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] (hV : AEMeasurable V P) :
    condEntropyRVBase q (fun _ : Ω ↦ c) V P = 0 := by
  rw [condEntropyRVBase_def, condEntropyRVReal_const_left c hV, zero_div]

/-- Conditioning on a constant leaves base-$q$ Shannon entropy unchanged. -/
@[simp] theorem condEntropyRVBase_const_right [Fintype X] [Fintype Y] (q : ℕ) {U : Ω → X} (c : Y)
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    condEntropyRVBase q U (fun _ : Ω ↦ c) P = shannonEntropyRVBase q U P := by
  rw [condEntropyRVBase_def, condEntropyRVReal_const_right c hU, shannonEntropyRVBase_def]

/-- Base-$q$ binary chain rule conditioning on the second variable. -/
theorem shannonEntropyRVBase_prod_eq_right [Fintype X] [Fintype Y] (q : ℕ) {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRVBase q (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRVBase q V P + condEntropyRVBase q U V P := by
  rw [shannonEntropyRVBase_def, shannonEntropyRVBase_def, condEntropyRVBase_def,
    shannonEntropyRVReal_prod_eq_right hU hV, add_div]

/-- Base-$q$ binary chain rule conditioning on the first variable. -/
theorem shannonEntropyRVBase_prod_eq_left [Fintype X] [Fintype Y] (q : ℕ) {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} [IsFiniteMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    shannonEntropyRVBase q (fun ω ↦ (U ω, V ω)) P =
      shannonEntropyRVBase q U P + condEntropyRVBase q V U P := by
  rw [shannonEntropyRVBase_def, shannonEntropyRVBase_def, condEntropyRVBase_def,
    shannonEntropyRVReal_prod_eq_left hU hV, add_div]

/-- Base-$q$ conditional chain rule for a pair conditioned on a third variable. -/
theorem condEntropyRVBase_prod_left [Fintype X] [Fintype Y] [Fintype Z] (q : ℕ)
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyRVBase q (fun ω ↦ (U ω, V ω)) W P =
      condEntropyRVBase q V W P + condEntropyRVBase q U (fun ω ↦ (V ω, W ω)) P := by
  rw [condEntropyRVBase_def, condEntropyRVBase_def, condEntropyRVBase_def,
    condEntropyRVReal_prod_left hU hV hW, add_div]

/-- Adding a conditioning variable does not increase base-$q$ conditional entropy. -/
theorem condEntropyRVBase_prod_right_le [Fintype X] [Fintype Y] [Fintype Z] (q : ℕ)
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyRVBase q U (fun ω ↦ (V ω, W ω)) P ≤ condEntropyRVBase q U W P := by
  rw [condEntropyRVBase_def, condEntropyRVBase_def]
  exact div_le_div_of_nonneg_right (condEntropyRVReal_prod_right_le hU hV hW)
    (Real.log_natCast_nonneg q)

/-- Post-processing the conditioning variable cannot decrease base-$q$ conditional entropy. -/
theorem condEntropyRVBase_le_comp_right [Fintype X] [Fintype Y] [Fintype Z] (q : ℕ)
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {h : Y → Z} (hh : Measurable h) :
    condEntropyRVBase q U V P ≤ condEntropyRVBase q U (h ∘ V) P := by
  rw [condEntropyRVBase_def, condEntropyRVBase_def]
  exact div_le_div_of_nonneg_right (condEntropyRVReal_le_comp_right hU hV hh)
    (Real.log_natCast_nonneg q)

/-- Base-$q$ mutual information equals Shannon entropy minus conditional entropy. -/
theorem mutualInfoRVBase_eq_sub_condEntropyRVBase [Fintype X] [Fintype Y] (q : ℕ)
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRVBase (q : ℝ) U V P = shannonEntropyRVBase q U P - condEntropyRVBase q U V P := by
  rw [mutualInfoRVBase_def, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV, sub_div,
    shannonEntropyRVBase_def, condEntropyRVBase_def]

/-- For a deterministic function `ψ ∘ U`, its base-$q$ Shannon entropy equals its base-$q$
mutual information with `U`. -/
theorem shannonEntropyRVBase_eq_mutualInfoRVBase_of_comp [Finite X] [Fintype Y] (q : ℕ)
    {U : Ω → X} {ψ : X → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hψ : Measurable ψ) :
    shannonEntropyRVBase q (ψ ∘ U) P = mutualInfoRVBase (q : ℝ) U (ψ ∘ U) P := by
  let _ : Fintype X := Fintype.ofFinite X
  have hψU : AEMeasurable (ψ ∘ U) P := hψ.comp_aemeasurable hU
  rw [mutualInfoRVBase_def, mutualInfoRV_comm hU hψU, ← mutualInfoRVBase_def,
    mutualInfoRVBase_eq_sub_condEntropyRVBase q hψU hU, condEntropyRVBase_comp_self q hψ hU,
    sub_zero]

/-- Base-$q$ conditional mutual information is nonnegative. -/
theorem condMutualInfoRVBase_nonneg [Fintype X] [Fintype Y] [Fintype Z] (q : ℕ)
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    0 ≤ condMutualInfoRVBase q U V W P := by
  rw [condMutualInfoRVBase_def]
  exact div_nonneg (condMutualInfoRVReal_nonneg hU hV hW) (Real.log_natCast_nonneg q)

/-- Base-$q$ conditional mutual information equals the drop in conditional entropy. -/
theorem condMutualInfoRVBase_eq_cond_sub [Fintype X] [Fintype Y] [Fintype Z] (q : ℕ)
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVBase q U V W P =
      condEntropyRVBase q U W P - condEntropyRVBase q U (fun ω ↦ (V ω, W ω)) P := by
  rw [condMutualInfoRVBase_def, condMutualInfoRVReal_eq_cond_sub hU hV hW, sub_div,
    condEntropyRVBase_def, condEntropyRVBase_def]

/-- Base-$q$ conditional mutual information is symmetric in its first two arguments. -/
theorem condMutualInfoRVBase_comm [Fintype X] [Fintype Y] [Fintype Z] (q : ℕ)
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVBase q U V W P = condMutualInfoRVBase q V U W P := by
  rw [condMutualInfoRVBase_def, condMutualInfoRVReal_comm hU hV hW, condMutualInfoRVBase_def]

end CoreIdentities

/-! ### Base-$q$ Fano inequalities and binary entropy properties -/

section FanoAndBinaryEntropy

variable {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Base-$q$ Fano inequality for alphabets with at least two elements. -/
theorem condEntropyRVBase_le_binEntropyBase_add_mul_logb (q : ℕ)
    (hcard : 2 ≤ Fintype.card X) {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {gHat : Y → X} (hg : Measurable gHat) :
    condEntropyRVBase q U V P ≤
      binEntropyBase q (P.real {ω | gHat (V ω) ≠ U ω}) +
        P.real {ω | gHat (V ω) ≠ U ω} * Real.logb (q : ℝ) ((Fintype.card X : ℝ) - 1) := by
  rw [condEntropyRVBase_def, binEntropyBase_def, Real.logb, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right
    (condEntropyRVReal_le_binEntropy_add_mul_log hcard hU hV hg)
    (Real.log_natCast_nonneg q)

/-- Base-$q$ binary Fano inequality when $|X| = 2$. -/
theorem condEntropyRVBase_le_binEntropyBase_of_card_two (q : ℕ)
    (hcard : Fintype.card X = 2) {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {gHat : Y → X} (hg : Measurable gHat) :
    condEntropyRVBase q U V P ≤ binEntropyBase q (P.real {ω | gHat (V ω) ≠ U ω}) := by
  rw [condEntropyRVBase_def, binEntropyBase_def]
  exact div_le_div_of_nonneg_right
    (condEntropyRVReal_le_binEntropy_of_card_two hcard hU hV hg)
    (Real.log_natCast_nonneg q)

/-- Base-$2$ binary entropy at $2^{-1}$ equals $1$. -/
theorem binEntropyBase_two_inv_two : binEntropyBase 2 2⁻¹ = 1 := by
  rw [binEntropyBase_def, Real.binEntropy_two_inv, Nat.cast_ofNat]
  exact div_self (Real.log_pos (by norm_num)).ne'

/-- Base-$2$ binary entropy at $1/2$ equals $1$. -/
theorem binEntropyBase_half_two : binEntropyBase 2 (1 / 2) = 1 := by
  rw [one_div, binEntropyBase_two_inv_two]

/-- Base-$q$ binary entropy is monotonically nondecreasing on $[0, 1/2]$. -/
theorem binEntropyBase_mono_on_Icc_half (q : ℕ) {p₁ p₂ : ℝ}
    (h0 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (h2 : p₂ ≤ 1 / 2) :
    binEntropyBase q p₁ ≤ binEntropyBase q p₂ := by
  have hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨h0, by linarith⟩
  have hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨h0.trans h12, by linarith⟩
  rw [binEntropyBase_def, binEntropyBase_def]
  exact div_le_div_of_nonneg_right
    (Real.binEntropy_strictMonoOn.monotoneOn hp₁ hp₂ h12)
    (Real.log_natCast_nonneg q)

end FanoAndBinaryEntropy

/-! ### Base-$q$ graph entropy and Körner entropy -/

section GraphEntropyBaseQ

variable {V W X Y : Type*}

/-- Base-$q$ chromatic entropy $H_q^{\chi}(G, p) = H^{\chi}(G, p) \cdot (\log 2 / \log q)$. -/
def chromaticEntropyBase [Fintype V] (q : ℕ) (G : SimpleGraph V) (p : PMF V) : ℝ :=
  chromaticEntropy G p * (Real.log 2 / Real.log (q : ℝ))

/-- Definitional unfolding of `chromaticEntropyBase`. -/
lemma chromaticEntropyBase_def [Fintype V] (q : ℕ) (G : SimpleGraph V) (p : PMF V) :
    chromaticEntropyBase q G p = chromaticEntropy G p * (Real.log 2 / Real.log (q : ℝ)) := by
  rfl

/-- Base-$2$ chromatic entropy agrees with `chromaticEntropy`. -/
@[simp] theorem chromaticEntropyBase_two [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    chromaticEntropyBase 2 G p = chromaticEntropy G p := by
  rw [chromaticEntropyBase_def, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num)).ne', mul_one]

/-- Every proper coloring upper-bounds the base-$q$ chromatic entropy. -/
theorem chromaticEntropyBase_le [Fintype V] [Fintype X] (q : ℕ) {G : SimpleGraph V}
    (p : PMF V) (c : G.Coloring X) :
    chromaticEntropyBase q G p ≤ pmfEntropyBase q (p.map c) := by
  rw [chromaticEntropyBase_def, pmfEntropyBase_eq_two_mul_log_div]
  exact mul_le_mul_of_nonneg_right (chromaticEntropy_le p c) (log_two_div_log_nat_nonneg q)

/-- Base-$q$ chromatic entropy equals the infimum of base-$q$ coloring entropies. -/
theorem chromaticEntropyBase_eq_sInf [Fintype V] (q : ℕ) (G : SimpleGraph V) (p : PMF V) :
    chromaticEntropyBase q G p =
      sInf (Set.range fun c : G.Coloring V ↦ pmfEntropyBase q (p.map c)) := by
  obtain ⟨c₀, hc₀⟩ := exists_coloring_eq_chromaticEntropy G p
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨pmfEntropyBase q (p.map c₀), ⟨c₀, rfl⟩⟩ ?_
    rintro _ ⟨c, rfl⟩
    exact chromaticEntropyBase_le q p c
  · have hbdd : BddBelow (Set.range fun c : G.Coloring V ↦ pmfEntropyBase q (p.map c)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨c, rfl⟩
      exact pmfEntropyBase_nonneg q (p.map c)
    have hval : pmfEntropyBase q (p.map c₀) = chromaticEntropyBase q G p := by
      rw [pmfEntropyBase_eq_two_mul_log_div, hc₀, chromaticEntropyBase_def]
    exact hval ▸ csInf_le hbdd ⟨c₀, rfl⟩

/-- Base-$q$ chromatic entropy is nonnegative. -/
theorem chromaticEntropyBase_nonneg [Fintype V] (q : ℕ) (G : SimpleGraph V) (p : PMF V) :
    0 ≤ chromaticEntropyBase q G p := by
  rw [chromaticEntropyBase_def]
  exact mul_nonneg (chromaticEntropy_nonneg G p) (log_two_div_log_nat_nonneg q)

/-- Base-$q$ chromatic entropy is bounded above by the base-$q$ source entropy. -/
theorem chromaticEntropyBase_le_pmfEntropyBase [Fintype V] (q : ℕ)
    (G : SimpleGraph V) (p : PMF V) :
    chromaticEntropyBase q G p ≤ pmfEntropyBase q p := by
  rw [chromaticEntropyBase_def, pmfEntropyBase_eq_two_mul_log_div]
  exact mul_le_mul_of_nonneg_right (chromaticEntropy_le_pmfEntropyBase G p)
    (log_two_div_log_nat_nonneg q)

/-- Base-$q$ Körner graph entropy $H_q(G, p) = H(G, p) \cdot (\log 2 / \log q)$. -/
def kornerEntropyBase [Fintype V] (q : ℕ) (G : SimpleGraph V) (p : PMF V) : ℝ :=
  kornerEntropy G p * (Real.log 2 / Real.log (q : ℝ))

/-- Definitional unfolding of `kornerEntropyBase`. -/
lemma kornerEntropyBase_def [Fintype V] (q : ℕ) (G : SimpleGraph V) (p : PMF V) :
    kornerEntropyBase q G p = kornerEntropy G p * (Real.log 2 / Real.log (q : ℝ)) := by
  rfl

/-- Base-$2$ Körner graph entropy agrees with `kornerEntropy`. -/
@[simp] theorem kornerEntropyBase_two [Fintype V] (G : SimpleGraph V) (p : PMF V) :
    kornerEntropyBase 2 G p = kornerEntropy G p := by
  rw [kornerEntropyBase_def, Nat.cast_ofNat, div_self (Real.log_pos (by norm_num)).ne', mul_one]

/-- Base-$q$ Körner graph entropy is bounded above by base-$q$ chromatic entropy. -/
theorem kornerEntropyBase_le_chromaticEntropyBase [Fintype V] (q : ℕ)
    (G : SimpleGraph V) (p : PMF V) :
    kornerEntropyBase q G p ≤ chromaticEntropyBase q G p := by
  rw [kornerEntropyBase_def, chromaticEntropyBase_def]
  exact mul_le_mul_of_nonneg_right (kornerEntropy_le_chromaticEntropy G p)
    (log_two_div_log_nat_nonneg q)

/-- Base-$q$ Körner graph entropy is nonnegative. -/
theorem kornerEntropyBase_nonneg [Fintype V] (q : ℕ) (G : SimpleGraph V) (p : PMF V) :
    0 ≤ kornerEntropyBase q G p := by
  rw [kornerEntropyBase_def]
  exact mul_nonneg (kornerEntropy_nonneg G p) (log_two_div_log_nat_nonneg q)

/-- Base-$q$ Körner graph entropy is bounded above by the base-$q$ source entropy. -/
theorem kornerEntropyBase_le_pmfEntropyBase [Fintype V] (q : ℕ)
    (G : SimpleGraph V) (p : PMF V) :
    kornerEntropyBase q G p ≤ pmfEntropyBase q p := by
  rw [kornerEntropyBase_def, pmfEntropyBase_eq_two_mul_log_div]
  exact mul_le_mul_of_nonneg_right (kornerEntropy_le_pmfEntropyBase G p)
    (log_two_div_log_nat_nonneg q)

/-- Base-$q$ Körner graph entropy is additive under the OR-product of graphs. -/
theorem kornerEntropyBase_orProd [Fintype V] [Fintype W] (q : ℕ)
    (G : SimpleGraph V) (H : SimpleGraph W) (p : PMF V) (r : PMF W) :
    kornerEntropyBase q (G.orProd H) (p.prod r) =
      kornerEntropyBase q G p + kornerEntropyBase q H r := by
  rw [kornerEntropyBase_def, kornerEntropyBase_def, kornerEntropyBase_def,
    kornerEntropy_orProd, add_mul]

/-- Base-$q$ Körner graph entropy scales linearly on OR-powers. -/
theorem kornerEntropyBase_orPow [Fintype V] (q : ℕ) (G : SimpleGraph V) (p : PMF V) (n : ℕ) :
    kornerEntropyBase q (G.orPow n) (PMF.pi fun _ : Fin n ↦ p) =
      (n : ℝ) * kornerEntropyBase q G p := by
  rw [kornerEntropyBase_def, kornerEntropyBase_def, kornerEntropy_orPow, mul_assoc]

/-- Base-$q$ Körner graph entropy is bounded above by the normalized base-$q$ chromatic entropy
of any positive OR-power. -/
theorem kornerEntropyBase_le_chromaticEntropyBase_orPow_div [Fintype V] (q : ℕ)
    (G : SimpleGraph V) (p : PMF V) {n : ℕ} (hn : 1 ≤ n) :
    kornerEntropyBase q G p ≤
      chromaticEntropyBase q (G.orPow n) (PMF.pi fun _ : Fin n ↦ p) / (n : ℝ) := by
  rw [kornerEntropyBase_def, chromaticEntropyBase_def, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (kornerEntropy_le_chromaticEntropy_orPow_div G p hn)
    (log_two_div_log_nat_nonneg q)

/-- Base-$q$ normalized chromatic entropy of OR-powers converges to base-$q$ Körner entropy. -/
theorem tendsto_chromaticEntropyBase_orPow_div_eq_kornerEntropyBase [Fintype V] (q : ℕ)
    (G : SimpleGraph V) (p : PMF V) :
    Tendsto
      (fun n : ℕ ↦ chromaticEntropyBase q (G.orPow n) (PMF.pi fun _ : Fin n ↦ p) / (n : ℝ))
      atTop (𝓝 (kornerEntropyBase q G p)) := by
  have hlim :=
    (tendsto_chromaticEntropy_orPow_div_eq_kornerEntropy G p).mul_const
      (Real.log 2 / Real.log (q : ℝ))
  refine hlim.congr fun n ↦ ?_
  rw [chromaticEntropyBase_def, mul_div_right_comm]

end GraphEntropyBaseQ

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Uniform distribution on a finite nonempty alphabet has base-$q$ entropy $\log_q |X|$. -/
theorem pmfEntropyBase_uniformFintype_eq_logb {X : Type*} [Fintype X] [Nonempty X] (q : ℕ) :
    pmfEntropyBase q (PMF.uniformFintype X) = Real.logb (q : ℝ) (Fintype.card X) := by
  rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype X)).2 rfl, Real.logb]

/-- Non-vacuity witness: base-$3$ entropy of the uniform distribution on `Fin 3` equals $1$. -/
theorem pmfEntropyBase_three_uniformFintype_fin_three :
    pmfEntropyBase 3 (PMF.uniformFintype (Fin 3)) = 1 := by
  rw [pmfEntropyBase_uniformFintype_eq_logb, Fintype.card_fin, Nat.cast_ofNat]
  exact Real.logb_self_eq_one (by norm_num)

/-- Non-vacuity witness: base-$2$ Körner entropy of the complete graph on `Bool` with the uniform
distribution equals $1$. -/
theorem kornerEntropyBase_two_top_uniformFintype_bool :
    kornerEntropyBase 2 (⊤ : SimpleGraph Bool) (PMF.uniformFintype Bool) = 1 := by
  rw [kornerEntropyBase_two, kornerEntropy_top, pmfEntropyBase_uniformFintype_eq_logb,
    Fintype.card_bool, Nat.cast_ofNat]
  exact Real.logb_self_eq_one (by norm_num)

end Witnesses

end InformationTheory
