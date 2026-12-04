module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation

import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Mixed Discrete-General Conditional Shannon Entropy

Conditional Shannon entropy `condEntropyGivenRVNats` (in nats) and `condEntropyGivenRV` (in bits)
of a finite discrete random variable `U : Ω → X` given an arbitrary measurable random variable
`V : Ω → Y` on a probability space `(Ω, P)`, defined via `H(U) - I(U; V)`.

## Main declarations

- `InformationTheory.condEntropyGivenRVNats`, `InformationTheory.condEntropyGivenRV`: conditional
  Shannon entropy of a finite discrete variable given an arbitrary measurable variable in nats and
  in bits.
- `InformationTheory.mutualInfoRV_le_ofReal_shannonEntropyRVReal`,
  `InformationTheory.mutualInfoRV_ne_top_of_finite_left`,
  `InformationTheory.mutualInfoRV_comp_equiv_left`,
  `InformationTheory.mutualInfoRV_comp_equiv_right`: mutual information finiteness, entropy bound,
  and invariance under measurable equivalences.
- `InformationTheory.condEntropyGivenRVNats_nonneg`,
  `InformationTheory.condEntropyGivenRV_nonneg`,
  `InformationTheory.condEntropyGivenRVNats_le`, `InformationTheory.condEntropyGivenRV_le`,
  `InformationTheory.condEntropyGivenRVNats_eq_condEntropyRVReal`: nonnegativity, unconditional
  upper bound, and discrete specialization.
- `InformationTheory.condEntropyGivenRVNats_prod_eq_add`,
  `InformationTheory.condEntropyGivenRV_prod_eq_add`,
  `InformationTheory.condEntropyGivenRVNats_le_comp_right`,
  `InformationTheory.condEntropyGivenRV_le_comp_right`,
  `InformationTheory.condEntropyGivenRVNats_le_prod_left`,
  `InformationTheory.condEntropyGivenRV_le_prod_left`,
  `InformationTheory.condEntropyGivenRVNats_subadd`, `InformationTheory.condEntropyGivenRV_subadd`,
  `InformationTheory.condEntropyGivenRVNats_prod_eq_sub`,
  `InformationTheory.condEntropyGivenRV_prod_eq_sub`: chain rules, conditioning monotonicity,
  subadditivity, and deterministic-function decomposition.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : P Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr h]
  exact zero_ne_one (h0.symm.trans measure_univ)

section MixedConditionalEntropy

variable {Ω X Y Z W : Type*} [MeasurableSpace Ω]

/-- Conditional Shannon entropy (in nats) of a finite discrete random variable `U : Ω → X` given
an arbitrary measurable random variable `V : Ω → Y`, defined via `H(U) - I(U; V)`. -/
def condEntropyGivenRVNats [Fintype X] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal U P - (mutualInfoRV U V P).toReal

/-- Definitional unfolding of `condEntropyGivenRVNats`. -/
lemma condEntropyGivenRVNats_def [Fintype X] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyGivenRVNats U V P = shannonEntropyRVReal U P - (mutualInfoRV U V P).toReal := rfl

/-- Conditional Shannon entropy (in bits) of a finite discrete random variable `U : Ω → X` given
an arbitrary measurable random variable `V : Ω → Y`. -/
def condEntropyGivenRV [Fintype X] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  condEntropyGivenRVNats U V P / Real.log 2

/-- Definitional unfolding of `condEntropyGivenRV`. -/
lemma condEntropyGivenRV_def [Fintype X] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyGivenRV U V P = condEntropyGivenRVNats U V P / Real.log 2 := rfl

private lemma condMutualInfoRV_unit_eq_mutualInfoRV [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condMutualInfoRV U V (fun _ : Ω ↦ ()) P = mutualInfoRV U V P := by
  let ρ := P.map fun ω ↦ ((), (U ω, V ω))
  have hm_ρ : AEMeasurable (fun ω ↦ ((), (U ω, V ω))) P :=
    aemeasurable_const.prodMk (hU.prodMk hV)
  have hm_UV : AEMeasurable (fun ω ↦ (U ω, V ω)) P := hU.prodMk hV
  have hfst : ρ.fst = Measure.dirac () := by
    ext s hs
    rw [Measure.fst_apply hs, Measure.map_apply_of_aemeasurable hm_ρ (measurable_fst hs),
      Measure.dirac_apply' _ hs]
    by_cases h0 : () ∈ s
    · have hpre : (fun ω ↦ ((), (U ω, V ω))) ⁻¹' (Prod.fst ⁻¹' s) = Set.univ := by
        ext ω; simp [h0]
      rw [hpre, measure_univ, Set.indicator_of_mem h0, Pi.one_apply]
    · have hpre : (fun ω ↦ ((), (U ω, V ω))) ⁻¹' (Prod.fst ⁻¹' s) = ∅ := by
        ext ω; simp [h0]
      rw [hpre, measure_empty, Set.indicator_of_notMem h0]
  have hcomp : ρ = ρ.fst ⊗ₘ Kernel.const Unit (P.map fun ω ↦ (U ω, V ω)) := by
    rw [hfst]
    ext s hs
    rw [Measure.map_apply_of_aemeasurable hm_ρ hs, Measure.compProd_apply hs, lintegral_dirac]
    simp only [Kernel.const_apply]
    rw [Measure.map_apply_of_aemeasurable hm_UV (measurable_prodMk_left hs)]
    rfl
  have hae := eq_condKernel_of_measure_eq_compProd
    (Kernel.const Unit (P.map fun ω ↦ (U ω, V ω))) hcomp
  rw [condMutualInfoRV_def, mutualInfoRV_def]
  calc ∫⁻ z, mutualInfo (ρ.condKernel z) ∂ρ.fst
    _ = ∫⁻ z, mutualInfo (Kernel.const Unit (P.map fun ω ↦ (U ω, V ω)) z) ∂ρ.fst := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with z hz
        rw [hz]
    _ = mutualInfo (P.map fun ω ↦ (U ω, V ω)) := by
        rw [hfst, lintegral_dirac, Kernel.const_apply]

/-- Mutual information between a finite discrete variable and a standard Borel variable is bounded
by the discrete Shannon entropy `shannonEntropyRVReal U P`. -/
theorem mutualInfoRV_le_ofReal_shannonEntropyRVReal [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRV U V P ≤ ENNReal.ofReal (shannonEntropyRVReal U P) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have _ : Nonempty X := ⟨U ω₀⟩
  rw [← condMutualInfoRV_unit_eq_mutualInfoRV hU hV]
  exact condMutualInfoRV_le_ofReal_shannonEntropyRVReal hU hV aemeasurable_const

/-- Mutual information between a finite discrete variable and a standard Borel variable is
finite. -/
theorem mutualInfoRV_ne_top_of_finite_left [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRV U V P ≠ ∞ := by
  have _ : Fintype X := Fintype.ofFinite X
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (mutualInfoRV_le_ofReal_shannonEntropyRVReal hU hV)

/-- Conditional entropy `condEntropyGivenRVNats U V P` is nonnegative. -/
theorem condEntropyGivenRVNats_nonneg [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    0 ≤ condEntropyGivenRVNats U V P := by
  have _ : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hle : (mutualInfoRV U V P).toReal ≤ shannonEntropyRVReal U P :=
    ENNReal.toReal_le_of_le_ofReal (shannonEntropyReal_nonneg (P.map U))
      (mutualInfoRV_le_ofReal_shannonEntropyRVReal hU hV)
  rw [condEntropyGivenRVNats_def]
  linarith

/-- Conditional entropy in bits `condEntropyGivenRV U V P` is nonnegative. -/
theorem condEntropyGivenRV_nonneg [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    0 ≤ condEntropyGivenRV U V P :=
  div_nonneg (condEntropyGivenRVNats_nonneg hU hV) log_two_pos.le

/-- Conditioning reduces Shannon entropy in nats: `H(U | V) ≤ H(U)`. -/
theorem condEntropyGivenRVNats_le [Fintype X] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyGivenRVNats U V P ≤ shannonEntropyRVReal U P := by
  rw [condEntropyGivenRVNats_def]
  exact sub_le_self _ ENNReal.toReal_nonneg

/-- Conditioning reduces Shannon entropy in bits: `H(U | V) ≤ H(U) / log 2`. -/
theorem condEntropyGivenRV_le [Fintype X] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyGivenRV U V P ≤ shannonEntropyRVReal U P / Real.log 2 :=
  div_le_div_of_nonneg_right (condEntropyGivenRVNats_le U V P) log_two_pos.le

/-- Conditional entropy of a constant random variable in nats is zero. -/
@[simp]
theorem condEntropyGivenRVNats_const_left [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (c : X) (V : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P] (hV : AEMeasurable V P) :
    condEntropyGivenRVNats (fun _ : Ω ↦ c) V P = 0 := by
  have hge := condEntropyGivenRVNats_nonneg (aemeasurable_const : AEMeasurable (fun _ ↦ c) P) hV
  have hle := (condEntropyGivenRVNats_le (fun _ : Ω ↦ c) V P).trans_eq
    (shannonEntropyRVReal_const c P)
  exact le_antisymm hle hge

/-- Conditional entropy of a constant random variable in bits is zero. -/
@[simp]
theorem condEntropyGivenRV_const_left [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (c : X) (V : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P] (hV : AEMeasurable V P) :
    condEntropyGivenRV (fun _ : Ω ↦ c) V P = 0 := by
  rw [condEntropyGivenRV_def, condEntropyGivenRVNats_const_left c V P hV, zero_div]

/-- When `V` also has a finite discrete alphabet, `condEntropyGivenRVNats U V P` agrees with
`condEntropyRVReal U V P`. -/
theorem condEntropyGivenRVNats_eq_condEntropyRVReal [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyGivenRVNats U V P = condEntropyRVReal U V P := by
  rw [condEntropyGivenRVNats_def, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV]
  ring

/-- Mutual information is invariant under measurable equivalences of the left variable. -/
theorem mutualInfoRV_comp_equiv_left [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (e : X ≃ᵐ Z) {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRV (e ∘ U) V P = mutualInfoRV U V P := by
  have hmap : P.map (fun ω ↦ ((e ∘ U) ω, V ω)) =
      (P.map (fun ω ↦ (U ω, V ω))).map (e.prodCongr (MeasurableEquiv.refl Y)) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (e.prodCongr (MeasurableEquiv.refl Y)).measurable.aemeasurable (hU.prodMk hV)]
    rfl
  rw [mutualInfoRV_def, mutualInfoRV_def, hmap]
  refine le_antisymm ?_ ?_
  · exact mutualInfo_map_prodMap_le _ e.measurable measurable_id
  · have hback : P.map (fun ω ↦ (U ω, V ω)) =
        ((P.map (fun ω ↦ (U ω, V ω))).map (e.prodCongr (MeasurableEquiv.refl Y))).map
          (e.symm.prodCongr (MeasurableEquiv.refl Y)) := by
      rw [Measure.map_map (e.symm.prodCongr (MeasurableEquiv.refl Y)).measurable
        (e.prodCongr (MeasurableEquiv.refl Y)).measurable]
      have hid : ((e.symm.prodCongr (MeasurableEquiv.refl Y) : Z × Y → X × Y) ∘
          (e.prodCongr (MeasurableEquiv.refl Y) : X × Y → Z × Y)) = id := by
        funext ⟨x, y⟩
        exact Prod.ext (e.symm_apply_apply x) rfl
      rw [hid, Measure.map_id]
    conv_lhs => rw [hback]
    exact mutualInfo_map_prodMap_le _ e.symm.measurable measurable_id

/-- Mutual information is invariant under measurable equivalences of the right variable. -/
theorem mutualInfoRV_comp_equiv_right [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (e : Y ≃ᵐ Z) {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoRV U (e ∘ V) P = mutualInfoRV U V P := by
  rw [mutualInfoRV_comm hU (e.measurable.comp_aemeasurable hV),
    mutualInfoRV_comp_equiv_left e hV hU, mutualInfoRV_comm hV hU]

/-- Mixed conditional entropy is invariant under measurable equivalences of the left variable. -/
theorem condEntropyGivenRVNats_comp_equiv_left [Fintype X] [Fintype Z]
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace Y] (e : X ≃ᵐ Z) {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyGivenRVNats (e ∘ U) V P = condEntropyGivenRVNats U V P := by
  rw [condEntropyGivenRVNats_def, condEntropyGivenRVNats_def,
    shannonEntropyRVReal_comp_equiv e hU, mutualInfoRV_comp_equiv_left e hU hV]

/-- Mixed conditional entropy is invariant under measurable equivalences of the conditioning
variable. -/
theorem condEntropyGivenRVNats_comp_equiv_right [Fintype X] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (e : Y ≃ᵐ Z)
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyGivenRVNats U (e ∘ V) P = condEntropyGivenRVNats U V P := by
  rw [condEntropyGivenRVNats_def, condEntropyGivenRVNats_def,
    mutualInfoRV_comp_equiv_right e hU hV]

/-- Bit-valued mixed conditional entropy is invariant under left measurable equivalences. -/
theorem condEntropyGivenRV_comp_equiv_left [Fintype X] [Fintype Z]
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace Y] (e : X ≃ᵐ Z) {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyGivenRV (e ∘ U) V P = condEntropyGivenRV U V P := by
  rw [condEntropyGivenRV_def, condEntropyGivenRV_def,
    condEntropyGivenRVNats_comp_equiv_left e hU hV]

/-- Bit-valued mixed conditional entropy is invariant under right measurable equivalences. -/
theorem condEntropyGivenRV_comp_equiv_right [Fintype X] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (e : Y ≃ᵐ Z)
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyGivenRV U (e ∘ V) P = condEntropyGivenRV U V P := by
  rw [condEntropyGivenRV_def, condEntropyGivenRV_def,
    condEntropyGivenRVNats_comp_equiv_right e hU hV]

/-- Deterministic function augmentation on the conditioning side preserves mixed conditional
entropy in nats: `H(U | (V, f(V))) = H(U | V)`. -/
theorem condEntropyGivenRVNats_comp_right_prod_fun [Fintype X] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (f : Y → Z) (hf : Measurable f)
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyGivenRVNats U (fun ω ↦ (V ω, f (V ω))) P = condEntropyGivenRVNats U V P := by
  have hm : Measurable (fun y : Y ↦ (y, f y)) := measurable_id.prodMk hf
  have hmi : mutualInfoRV U (fun ω ↦ (V ω, f (V ω))) P = mutualInfoRV U V P := by
    refine le_antisymm ?_ ?_
    · rw [show (fun ω ↦ (V ω, f (V ω))) = (fun y ↦ (y, f y)) ∘ V from rfl]
      exact mutualInfoRV_comp_le hU hV measurable_id hm
    · rw [show V = Prod.fst ∘ (fun ω ↦ (V ω, f (V ω))) from rfl]
      exact mutualInfoRV_comp_le hU (hm.comp_aemeasurable hV) measurable_id measurable_fst
  rw [condEntropyGivenRVNats_def, condEntropyGivenRVNats_def, hmi]

/-- Deterministic function augmentation on the conditioning side preserves mixed conditional
entropy in bits: `H(U | (V, f(V))) = H(U | V)`. -/
theorem condEntropyGivenRV_comp_right_prod_fun [Fintype X] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (f : Y → Z) (hf : Measurable f)
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condEntropyGivenRV U (fun ω ↦ (V ω, f (V ω))) P = condEntropyGivenRV U V P := by
  rw [condEntropyGivenRV_def, condEntropyGivenRV_def,
    condEntropyGivenRVNats_comp_right_prod_fun f hf hU hV]

/-- Chain rule for mixed discrete-general conditional entropy in nats:
`H((U, V) | Y) = H(U | Y) + H(V | (Y, U))`. -/
theorem condEntropyGivenRVNats_prod_eq_add [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {U : Ω → X} {V : Ω → Z} {Y : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hY : AEMeasurable Y P) :
    condEntropyGivenRVNats (fun ω ↦ (U ω, V ω)) Y P =
      condEntropyGivenRVNats U Y P + condEntropyGivenRVNats V (fun ω ↦ (Y ω, U ω)) P := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have _ : Nonempty X := ⟨U ω₀⟩
  have _ : Nonempty Z := ⟨V ω₀⟩
  have hfin_UY : mutualInfoRV U Y P ≠ ∞ := mutualInfoRV_ne_top_of_finite_left hU hY
  have hfin_VU : mutualInfoRV V U P ≠ ∞ := mutualInfoRV_ne_top_of_finite_left hV hU
  have hfin_VY_U : condMutualInfoRV V Y U P ≠ ∞ := by
    have hle : condMutualInfoRV V Y U P ≤ ENNReal.ofReal (shannonEntropyRVReal V P) :=
      condMutualInfoRV_le_ofReal_shannonEntropyRVReal hV hY hU
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hchain1 := mutualInfoRV_prod_left_eq_add hV hY hU
  have hcomp_swap :
      (⇑(MeasurableEquiv.prodComm : Z × X ≃ᵐ X × Z) ∘ fun ω ↦ (V ω, U ω)) =
        fun ω ↦ (U ω, V ω) := by
    funext ω; rfl
  have hswap_mi :
      mutualInfoRV (fun ω ↦ (U ω, V ω)) Y P = mutualInfoRV (fun ω ↦ (V ω, U ω)) Y P := by
    rw [← hcomp_swap]
    exact mutualInfoRV_comp_equiv_left MeasurableEquiv.prodComm (hV.prodMk hU) hY
  have hchain1' :
      mutualInfoRV (fun ω ↦ (U ω, V ω)) Y P =
        mutualInfoRV U Y P + condMutualInfoRV V Y U P :=
    hswap_mi.trans hchain1
  have hchain2 := mutualInfoRV_prod_right_eq_add hV hY hU
  have htoReal1 :
      (mutualInfoRV (fun ω ↦ (U ω, V ω)) Y P).toReal =
        (mutualInfoRV U Y P).toReal + (condMutualInfoRV V Y U P).toReal := by
    rw [hchain1', ENNReal.toReal_add hfin_UY hfin_VY_U]
  have htoReal2 :
      (mutualInfoRV V (fun ω ↦ (Y ω, U ω)) P).toReal =
        (mutualInfoRV V U P).toReal + (condMutualInfoRV V Y U P).toReal := by
    rw [hchain2, ENNReal.toReal_add hfin_VU hfin_VY_U]
  have hent_prod := shannonEntropyRVReal_prod_eq_left hU hV
  have hV_cond := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hV hU
  rw [condEntropyGivenRVNats_def, condEntropyGivenRVNats_def, condEntropyGivenRVNats_def,
    hent_prod, htoReal1, htoReal2]
  linarith

/-- Chain rule for mixed discrete-general conditional entropy in bits:
`H((U, V) | Y) = H(U | Y) + H(V | (Y, U))`. -/
theorem condEntropyGivenRV_prod_eq_add [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {U : Ω → X} {V : Ω → Z} {Y : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hY : AEMeasurable Y P) :
    condEntropyGivenRV (fun ω ↦ (U ω, V ω)) Y P =
      condEntropyGivenRV U Y P + condEntropyGivenRV V (fun ω ↦ (Y ω, U ω)) P := by
  rw [condEntropyGivenRV_def, condEntropyGivenRV_def, condEntropyGivenRV_def,
    condEntropyGivenRVNats_prod_eq_add hU hV hY, add_div]

/-- Deterministic function augmentation on the left preserves mixed conditional entropy in nats. -/
theorem condEntropyGivenRVNats_prod_comp_right [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace Y] (f : X → Z) {U : Ω → X} {Y : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hY : AEMeasurable Y P) :
    condEntropyGivenRVNats (fun ω ↦ (U ω, f (U ω))) Y P = condEntropyGivenRVNats U Y P := by
  have hmf : AEMeasurable (fun ω ↦ f (U ω)) P :=
    (Measurable.of_discrete (f := f)).comp_aemeasurable hU
  have hc : condEntropyRVReal (fun ω ↦ f (U ω)) U P = 0 := by
    simpa [Function.comp_def] using
      condEntropyRVReal_comp_self (Measurable.of_discrete (f := f)) hU
  have h1 :
      shannonEntropyRVReal (fun ω ↦ (U ω, f (U ω))) P = shannonEntropyRVReal U P := by
    rw [shannonEntropyRVReal_prod_eq_left hU hmf, hc, add_zero]
  have h2 : mutualInfoRV (fun ω ↦ (U ω, f (U ω))) Y P = mutualInfoRV U Y P := by
    have hm_f : Measurable (fun x : X ↦ (x, f x)) := Measurable.of_discrete
    have hm_fst : Measurable (Prod.fst : X × Z → X) := measurable_fst
    refine le_antisymm ?_ ?_
    · rw [show (fun ω ↦ (U ω, f (U ω))) = (fun x ↦ (x, f x)) ∘ U from rfl]
      exact mutualInfoRV_comp_le hU hY hm_f measurable_id
    · rw [show U = Prod.fst ∘ (fun ω ↦ (U ω, f (U ω))) from rfl]
      exact mutualInfoRV_comp_le (hm_f.comp_aemeasurable hU) hY hm_fst measurable_id
  rw [condEntropyGivenRVNats_def, condEntropyGivenRVNats_def, h1, h2]

/-- Deterministic function augmentation on the left preserves mixed conditional entropy in bits. -/
theorem condEntropyGivenRV_prod_comp_right [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace Y] (f : X → Z) {U : Ω → X} {Y : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hY : AEMeasurable Y P) :
    condEntropyGivenRV (fun ω ↦ (U ω, f (U ω))) Y P = condEntropyGivenRV U Y P := by
  rw [condEntropyGivenRV_def, condEntropyGivenRV_def,
    condEntropyGivenRVNats_prod_comp_right f hU hY]

/-- Conditioning on an additional standard Borel variable cannot increase mixed conditional
entropy in nats: `H(U | (T, S)) ≤ H(U | T)`. -/
theorem condEntropyGivenRVNats_le_comp_right [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {U : Ω → X} {T : Ω → Y} {S : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hT : AEMeasurable T P) (hS : AEMeasurable S P) :
    condEntropyGivenRVNats U (fun ω ↦ (T ω, S ω)) P ≤ condEntropyGivenRVNats U T P := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have _ : Nonempty X := ⟨U ω₀⟩
  have hcomp_swap :
      (⇑(MeasurableEquiv.prodComm : Z × Y ≃ᵐ Y × Z) ∘ fun ω ↦ (S ω, T ω)) =
        fun ω ↦ (T ω, S ω) := by
    funext ω; rfl
  have hswap :
      mutualInfoRV U (fun ω ↦ (T ω, S ω)) P = mutualInfoRV U (fun ω ↦ (S ω, T ω)) P := by
    rw [← hcomp_swap]
    exact mutualInfoRV_comp_equiv_right MeasurableEquiv.prodComm hU (hS.prodMk hT)
  have hle : mutualInfoRV U T P ≤ mutualInfoRV U (fun ω ↦ (T ω, S ω)) P := by
    rw [hswap, mutualInfoRV_prod_right_eq_add hU hS hT]
    exact le_self_add
  have hfin : mutualInfoRV U (fun ω ↦ (T ω, S ω)) P ≠ ∞ :=
    mutualInfoRV_ne_top_of_finite_left hU (hT.prodMk hS)
  have htoReal : (mutualInfoRV U T P).toReal ≤ (mutualInfoRV U (fun ω ↦ (T ω, S ω)) P).toReal :=
    ENNReal.toReal_mono hfin hle
  rw [condEntropyGivenRVNats_def, condEntropyGivenRVNats_def]
  linarith

/-- Conditioning on an additional standard Borel variable cannot increase mixed conditional
entropy in bits: `H(U | (T, S)) ≤ H(U | T)`. -/
theorem condEntropyGivenRV_le_comp_right [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {U : Ω → X} {T : Ω → Y} {S : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hT : AEMeasurable T P) (hS : AEMeasurable S P) :
    condEntropyGivenRV U (fun ω ↦ (T ω, S ω)) P ≤ condEntropyGivenRV U T P :=
  div_le_div_of_nonneg_right (condEntropyGivenRVNats_le_comp_right hU hT hS) log_two_pos.le

/-- Augmenting the target variable cannot decrease mixed conditional entropy in nats:
`H(U | Y) ≤ H((U, W) | Y)`. -/
theorem condEntropyGivenRVNats_le_prod_left [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {U : Ω → X} {W : Ω → Z} {Y : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hW : AEMeasurable W P) (hY : AEMeasurable Y P) :
    condEntropyGivenRVNats U Y P ≤ condEntropyGivenRVNats (fun ω ↦ (U ω, W ω)) Y P := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have _ : Nonempty X := ⟨U ω₀⟩
  rw [condEntropyGivenRVNats_prod_eq_add hU hW hY]
  exact le_add_of_nonneg_right (condEntropyGivenRVNats_nonneg hW (hY.prodMk hU))

/-- Augmenting the target variable cannot decrease mixed conditional entropy in bits:
`H(U | Y) ≤ H((U, W) | Y)`. -/
theorem condEntropyGivenRV_le_prod_left [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {U : Ω → X} {W : Ω → Z} {Y : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hW : AEMeasurable W P) (hY : AEMeasurable Y P) :
    condEntropyGivenRV U Y P ≤ condEntropyGivenRV (fun ω ↦ (U ω, W ω)) Y P :=
  div_le_div_of_nonneg_right (condEntropyGivenRVNats_le_prod_left hU hW hY) log_two_pos.le

/-- Subadditivity of mixed conditional entropy in nats: `H((U, V) | Y) ≤ H(U | Y) + H(V | Y)`. -/
theorem condEntropyGivenRVNats_subadd [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {U : Ω → X} {V : Ω → Z} {Y : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hY : AEMeasurable Y P) :
    condEntropyGivenRVNats (fun ω ↦ (U ω, V ω)) Y P ≤
      condEntropyGivenRVNats U Y P + condEntropyGivenRVNats V Y P := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have _ : Nonempty X := ⟨U ω₀⟩
  rw [condEntropyGivenRVNats_prod_eq_add hU hV hY]
  exact add_le_add le_rfl (condEntropyGivenRVNats_le_comp_right hV hY hU)

/-- Subadditivity of mixed conditional entropy in bits: `H((U, V) | Y) ≤ H(U | Y) + H(V | Y)`. -/
theorem condEntropyGivenRV_subadd [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {U : Ω → X} {V : Ω → Z} {Y : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hY : AEMeasurable Y P) :
    condEntropyGivenRV (fun ω ↦ (U ω, V ω)) Y P ≤
      condEntropyGivenRV U Y P + condEntropyGivenRV V Y P := by
  rw [condEntropyGivenRV_def, condEntropyGivenRV_def, condEntropyGivenRV_def, ← add_div]
  exact div_le_div_of_nonneg_right (condEntropyGivenRVNats_subadd hU hV hY) log_two_pos.le

/-- Deterministic function chain rule: if `S = f(U, V)`, then
`H((U, V) | (Y, S)) + H(S | Y) = H((U, V) | Y)`. -/
theorem condEntropyGivenRVNats_prod_eq_sub [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (f : X × Z → W) {U : Ω → X} {V : Ω → Z} {Y : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hY : AEMeasurable Y P) :
    condEntropyGivenRVNats (fun ω ↦ (U ω, V ω)) (fun ω ↦ (Y ω, f (U ω, V ω))) P +
        condEntropyGivenRVNats (fun ω ↦ f (U ω, V ω)) Y P =
      condEntropyGivenRVNats (fun ω ↦ (U ω, V ω)) Y P := by
  have hS : AEMeasurable (fun ω ↦ f (U ω, V ω)) P :=
    (Measurable.of_discrete (f := f)).comp_aemeasurable (hU.prodMk hV)
  have hcomp_swap :
      (⇑(MeasurableEquiv.prodComm : (X × Z) × W ≃ᵐ W × (X × Z)) ∘
        fun ω ↦ ((U ω, V ω), f (U ω, V ω))) =
      fun ω ↦ (f (U ω, V ω), (U ω, V ω)) := by
    funext ω; rfl
  have hswap :
      condEntropyGivenRVNats (fun ω ↦ (f (U ω, V ω), (U ω, V ω))) Y P =
        condEntropyGivenRVNats (fun ω ↦ ((U ω, V ω), f (U ω, V ω))) Y P := by
    rw [← hcomp_swap]
    exact condEntropyGivenRVNats_comp_equiv_left MeasurableEquiv.prodComm
      ((hU.prodMk hV).prodMk hS) hY
  have hchain := condEntropyGivenRVNats_prod_eq_add hS (hU.prodMk hV) hY
  have hdet := condEntropyGivenRVNats_prod_comp_right f (hU.prodMk hV) hY
  rw [hswap, hdet] at hchain
  linarith

/-- Bit-valued deterministic function chain rule: if `S = f(U, V)`, then
`H((U, V) | (Y, S)) + H(S | Y) = H((U, V) | Y)`. -/
theorem condEntropyGivenRV_prod_eq_sub [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (f : X × Z → W) {U : Ω → X} {V : Ω → Z} {Y : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hY : AEMeasurable Y P) :
    condEntropyGivenRV (fun ω ↦ (U ω, V ω)) (fun ω ↦ (Y ω, f (U ω, V ω))) P +
        condEntropyGivenRV (fun ω ↦ f (U ω, V ω)) Y P =
      condEntropyGivenRV (fun ω ↦ (U ω, V ω)) Y P := by
  rw [condEntropyGivenRV_def, condEntropyGivenRV_def, condEntropyGivenRV_def, ← add_div,
    condEntropyGivenRVNats_prod_eq_sub f hU hV hY]

end MixedConditionalEntropy

end InformationTheory
end
