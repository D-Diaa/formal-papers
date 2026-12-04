module

public import PaperLib.InformationTheory.RateDistortion.Basic
public import PaperLib.InformationTheory.RateDistortion.BlahutArimoto
public import PaperLib.InformationTheory.Entropy.Conditional

import PaperLib.InformationTheory.Entropy.Softmax.Projection
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# The Information Bottleneck Principle, Data Processing, and Triviality

Finite-alphabet Markov-chain data processing inequalities, the discrete channel Information
Bottleneck (IB) Lagrangian $\mathcal{L}_{\mathrm{IB}}(p_{XY}, \beta, q) = I_{\mathrm{nat}}(X; H) -
\beta\, I_{\mathrm{nat}}(H; Y)$, conditional relevance and induced decoder channels, IB data
processing bounds, subcritical triviality for $\beta \le 1$ and $\beta < 1$, and a non-degenerate
`Fin 2 × Fin 2` strict DPI and phase-transition witness.

## Main declarations

- `InformationTheory.IsMarkovTriple.mutualInfoRV_le_left`,
  `InformationTheory.IsMarkovTriple.mutualInfoRV_le_right`,
  `InformationTheory.IsMarkovTriple.condProb_eq_of_pos`.
- `InformationTheory.ibSourcePMF`, `InformationTheory.ibRelevancePMF`,
  `InformationTheory.ibJointPMF`, `InformationTheory.ibEncoderMarginal`,
  `InformationTheory.ibDecoderJoint`, `InformationTheory.ibRelevanceChannel`,
  `InformationTheory.ibDecoderChannel`, `InformationTheory.ibDecoderJoint_eq_channelJointPMF`,
  `InformationTheory.ibRelevanceMutualInfo`, `InformationTheory.ibLagrangian`,
  `InformationTheory.ibRelevanceMutualInfo_nonneg`,
  `InformationTheory.ibRelevanceMutualInfo_le_compression`,
  `InformationTheory.ibRelevanceMutualInfo_le_sourceRelevance`,
  `InformationTheory.ibLagrangian_nonneg_of_le_one`,
  `InformationTheory.ibLagrangian_const_eq_zero`,
  `InformationTheory.ibLagrangian_eq_zero_iff_of_lt_one`.
- `InformationTheory.ibWitnessEncoder`, `InformationTheory.ibWitnessJointPMF`,
  `InformationTheory.ibWitness_strict_dpi_and_phase_transition`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Finite-Alphabet Markov Chain & Data Processing Inequality -/

section MarkovChainDPI

variable {Ω α β γ : Type*} [MeasurableSpace Ω]

section DPI

variable [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [Finite α] [Finite β] [Finite γ]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]

/-- **Left data processing inequality**: along $H - X - Y$,
$I_{P,\mathbb{R}}(H; Y) \le I_{P,\mathbb{R}}(H; X)$. -/
theorem IsMarkovTriple.mutualInfoRV_le_left {H : Ω → α} {X : Ω → β} {Y : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hM : IsMarkovTriple H X Y P)
    (hH : AEMeasurable H P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (mutualInfoRV H Y P).toReal ≤ (mutualInfoRV H X P).toReal :=
  toReal_mutualInfoRV_le_of_isMarkovTriple hH hX hY hM

/-- **Right data processing inequality**: along $H - X - Y$,
$I_{P,\mathbb{R}}(H; Y) \le I_{P,\mathbb{R}}(X; Y)$. -/
theorem IsMarkovTriple.mutualInfoRV_le_right {H : Ω → α} {X : Ω → β} {Y : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hM : IsMarkovTriple H X Y P)
    (hH : AEMeasurable H P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (mutualInfoRV H Y P).toReal ≤ (mutualInfoRV X Y P).toReal :=
  toReal_mutualInfoRV_le_of_isMarkovTriple_right hH hX hY hM

end DPI

/-- **Conditional probability invariance**: along $H - X - Y$, $p(y \mid h, x) = p(y \mid x)$
and $p(h \mid x, y) = p(h \mid x)$ on strictly positive fibers. -/
theorem IsMarkovTriple.condProb_eq_of_pos {H : Ω → α} {X : Ω → β} {Y : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hM : IsMarkovTriple H X Y P)
    {h : α} {x : β} {y : γ}
    (hhx : P.real (H ⁻¹' {h} ∩ X ⁻¹' {x}) ≠ 0) (hyx : P.real (Y ⁻¹' {y} ∩ X ⁻¹' {x}) ≠ 0) :
    P.real (Y ⁻¹' {y} ∩ (H ⁻¹' {h} ∩ X ⁻¹' {x})) / P.real (H ⁻¹' {h} ∩ X ⁻¹' {x}) =
      P.real (Y ⁻¹' {y} ∩ X ⁻¹' {x}) / P.real (X ⁻¹' {x}) ∧
    P.real (H ⁻¹' {h} ∩ (Y ⁻¹' {y} ∩ X ⁻¹' {x})) / P.real (Y ⁻¹' {y} ∩ X ⁻¹' {x}) =
      P.real (H ⁻¹' {h} ∩ X ⁻¹' {x}) / P.real (X ⁻¹' {x}) := by
  have hfac := (isMarkovTriple_iff H X Y P).mp hM h x y
  have hs123 : {ω | H ω = h ∧ X ω = x ∧ Y ω = y} = Y ⁻¹' {y} ∩ (H ⁻¹' {h} ∩ X ⁻¹' {x}) := by
    ext ω; simp [and_assoc, and_comm]
  have hs2 : {ω | X ω = x} = X ⁻¹' {x} := rfl
  have hs12 : {ω | H ω = h ∧ X ω = x} = H ⁻¹' {h} ∩ X ⁻¹' {x} := rfl
  have hs23 : {ω | X ω = x ∧ Y ω = y} = Y ⁻¹' {y} ∩ X ⁻¹' {x} := by ext ω; simp [and_comm]
  rw [hs123, hs2, hs12, hs23] at hfac
  have hpx : P.real (X ⁻¹' {x}) ≠ 0 := fun hx0 ↦
    hhx (le_antisymm ((measureReal_mono Set.inter_subset_right).trans_eq hx0) measureReal_nonneg)
  refine ⟨?_, ?_⟩
  · rw [div_eq_div_iff hhx hpx]; linarith [hfac]
  · rw [Set.inter_left_comm, div_eq_div_iff hyx hpx]; exact hfac

end MarkovChainDPI

/-! ### 2. Channel Information Bottleneck Formulation, DPI & Triviality -/

section IBDefinitions

variable {X Y H : Type*}

private lemma toReal_ne_zero_of_ne_top {a : ℝ≥0∞} (ha : a ≠ ⊤) : a.toReal ≠ 0 ↔ a ≠ 0 := by
  rw [ne_eq, ENNReal.toReal_eq_zero_iff]; simp [ha]

private lemma channelOutputPMF_ne_zero_ib {α β : Type*} (p : PMF α) (W : DiscreteChannel α β)
    (a : α) {b : β} (ha : p a ≠ 0) (hb : W a b ≠ 0) : channelOutputPMF p W b ≠ 0 := by
  rw [channelOutputPMF_def, PMF.bind_apply, ne_eq, tsum_eq_zero_iff]
  push Not; exact ⟨a, mul_ne_zero ha hb⟩

private lemma discreteKLDiv_pmf_nonneg {α : Type*} [Fintype α] {p q : PMF α}
    (hsupp : ∀ a, q a = 0 → p a = 0) :
    0 ≤ discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal) :=
  discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    p.sum_toReal_eq_one q.sum_toReal_eq_one fun a ha ↦ by
      simp [hsupp a (((ENNReal.toReal_eq_zero_iff _).1 ha).resolve_right (q.apply_ne_top a))]

private lemma discreteKLDiv_pmf_eq_zero_iff {α : Type*} [Fintype α] {p q : PMF α}
    (hsupp : ∀ a, q a = 0 → p a = 0) :
    discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal) = 0 ↔ p = q := by
  rw [PaperLib.InformationTheory.discreteKLDiv_eq_zero_iff
    ⟨fun _ ↦ ENNReal.toReal_nonneg, p.sum_toReal_eq_one⟩
    ⟨fun _ ↦ ENNReal.toReal_nonneg, q.sum_toReal_eq_one⟩ fun a ha ↦ by
      simp [hsupp a (((ENNReal.toReal_eq_zero_iff _).1 ha).resolve_right (q.apply_ne_top a))]]
  exact ⟨fun h ↦ PMF.ext fun a ↦ (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a)
    (q.apply_ne_top a)).1 (congrFun h a), fun h ↦ h ▸ rfl⟩

/-- Marginal source probability mass function $p_X$ on `X` extracted from `pXY : PMF (X × Y)`. -/
@[expose] def ibSourcePMF (pXY : PMF (X × Y)) : PMF X := pXY.map Prod.fst

/-- Definitional unfolding of `ibSourcePMF`. -/
lemma ibSourcePMF_def (pXY : PMF (X × Y)) : ibSourcePMF pXY = pXY.map Prod.fst := rfl

/-- Pointwise evaluation of `ibSourcePMF pXY` on finite `Y`. -/
theorem ibSourcePMF_apply_fintype [Fintype Y] (pXY : PMF (X × Y)) (x : X) :
    ibSourcePMF pXY x = ∑ y : Y, pXY (x, y) := pXY.map_fst_apply_fintype x

/-- Real-valued pointwise evaluation of `ibSourcePMF pXY` on finite `Y`. -/
theorem toReal_ibSourcePMF_apply [Fintype Y] (pXY : PMF (X × Y)) (x : X) :
    (ibSourcePMF pXY x).toReal = ∑ y : Y, (pXY (x, y)).toReal := by
  rw [ibSourcePMF_apply_fintype, ENNReal.toReal_sum fun y _ ↦ pXY.apply_ne_top (x, y)]

/-- Marginal relevance probability mass function $p_Y$ on `Y` extracted from `pXY`. -/
@[expose] def ibRelevancePMF (pXY : PMF (X × Y)) : PMF Y := pXY.map Prod.snd

/-- Definitional unfolding of `ibRelevancePMF`. -/
lemma ibRelevancePMF_def (pXY : PMF (X × Y)) : ibRelevancePMF pXY = pXY.map Prod.snd := rfl

/-- Pointwise evaluation of `ibRelevancePMF pXY` on finite `X`. -/
theorem ibRelevancePMF_apply_fintype [Fintype X] (pXY : PMF (X × Y)) (y : Y) :
    ibRelevancePMF pXY y = ∑ x : X, pXY (x, y) := pXY.map_snd_apply_fintype y

/-- Real-valued pointwise evaluation of `ibRelevancePMF pXY` on finite `X`. -/
theorem toReal_ibRelevancePMF_apply [Fintype X] (pXY : PMF (X × Y)) (y : Y) :
    (ibRelevancePMF pXY y).toReal = ∑ x : X, (pXY (x, y)).toReal := by
  rw [ibRelevancePMF_apply_fintype, ENNReal.toReal_sum fun x _ ↦ pXY.apply_ne_top (x, y)]

private lemma pXY_eq_zero_of_source_eq_zero {pXY : PMF (X × Y)} {x : X}
    (hx : ibSourcePMF pXY x = 0) (y : Y) : pXY (x, y) = 0 := by
  classical
  have hle : pXY (x, y) ≤ ibSourcePMF pXY x := by
    rw [ibSourcePMF_def, PMF.map_apply]
    simpa using le_tsum (fun z : X × Y ↦ if x = z.1 then pXY z else 0) (x, y)
  exact le_antisymm (hle.trans_eq hx) zero_le

/-- Joint Markov-chain law $p_{H, X, Y}(h, x, y) = p_{XY}(x, y)\, q(h \mid x)$ on `H × X × Y`. -/
@[expose] def ibJointPMF (pXY : PMF (X × Y)) (q : DiscreteChannel X H) : PMF (H × X × Y) :=
  pXY.bind fun z ↦ (q z.1).map fun h ↦ (h, z)

/-- Definitional unfolding of `ibJointPMF`. -/
lemma ibJointPMF_def (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    ibJointPMF pXY q = pXY.bind fun z ↦ (q z.1).map fun h ↦ (h, z) := rfl

/-- Pointwise evaluation of `ibJointPMF pXY q` at `(h, x, y)` equals `pXY (x, y) * q x h`. -/
@[simp, grind =]
theorem ibJointPMF_apply (pXY : PMF (X × Y)) (q : DiscreteChannel X H) (h : H) (x : X) (y : Y) :
    ibJointPMF pXY q (h, x, y) = pXY (x, y) * q x h := by
  classical
  rw [ibJointPMF_def, PMF.bind_apply, tsum_eq_single (x, y)]
  · rw [PMF.map_apply, tsum_eq_single h] <;> simp +contextual [eq_comm]
  · intro z hz
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun h' ↦ by simp [hz.symm], mul_zero]

/-- Second marginal of `ibJointPMF pXY q` recovers `pXY`. -/
@[simp, grind =]
theorem map_snd_ibJointPMF (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    (ibJointPMF pXY q).map Prod.snd = pXY := by
  rw [ibJointPMF_def, PMF.map_bind]
  have hrow : (fun z : X × Y ↦ ((q z.1).map fun h ↦ (h, z)).map Prod.snd) = PMF.pure :=
    funext fun z ↦ by
      rw [PMF.map_comp, show Prod.snd ∘ (fun h : H ↦ (h, z)) = Function.const H z from rfl,
        PMF.map_const]
  rw [hrow, PMF.bind_pure]

/-- Induced representation marginal $p_H = q_\#(p_X) \in \mathrm{PMF}\,H$. -/
@[expose] def ibEncoderMarginal (pXY : PMF (X × Y)) (q : DiscreteChannel X H) : PMF H :=
  channelOutputPMF (ibSourcePMF pXY) q

/-- Definitional unfolding of `ibEncoderMarginal`. -/
lemma ibEncoderMarginal_def (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    ibEncoderMarginal pXY q = channelOutputPMF (ibSourcePMF pXY) q := rfl

/-- First marginal of `ibJointPMF pXY q` equals `ibEncoderMarginal pXY q`. -/
@[simp, grind =]
theorem map_fst_ibJointPMF (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    (ibJointPMF pXY q).map Prod.fst = ibEncoderMarginal pXY q := by
  rw [ibJointPMF_def, ibEncoderMarginal_def, channelOutputPMF_def, ibSourcePMF_def,
    PMF.map_bind, PMF.bind_map]
  have hrow : (fun z : X × Y ↦ ((q z.1).map fun h ↦ (h, z)).map Prod.fst) = q ∘ Prod.fst :=
    funext fun z ↦ by
      rw [PMF.map_comp, show Prod.fst ∘ (fun h : H ↦ (h, z)) = id from rfl, PMF.map_id]; rfl
  rw [hrow]

/-- Real-valued pointwise evaluation of `ibEncoderMarginal pXY q` on finite `X`. -/
theorem toReal_ibEncoderMarginal_apply [Fintype X] (pXY : PMF (X × Y))
    (q : DiscreteChannel X H) (h : H) :
    (ibEncoderMarginal pXY q h).toReal = ∑ x : X, (ibSourcePMF pXY x).toReal * (q x h).toReal :=
  toReal_channelOutputPMF_apply (ibSourcePMF pXY) q h

/-- Joint distribution $p_{H, Y}(h, y) = \sum_x p_{XY}(x, y)\, q(h \mid x)$ on `H × Y`. -/
@[expose] def ibDecoderJoint (pXY : PMF (X × Y)) (q : DiscreteChannel X H) : PMF (H × Y) :=
  (ibJointPMF pXY q).map fun z ↦ (z.1, z.2.2)

/-- Definitional unfolding of `ibDecoderJoint`. -/
lemma ibDecoderJoint_def (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    ibDecoderJoint pXY q = (ibJointPMF pXY q).map fun z ↦ (z.1, z.2.2) := rfl

/-- Pointwise evaluation of `ibDecoderJoint pXY q` on finite `X`. -/
theorem ibDecoderJoint_apply_fintype [Fintype X] (pXY : PMF (X × Y))
    (q : DiscreteChannel X H) (h : H) (y : Y) :
    ibDecoderJoint pXY q (h, y) = ∑ x : X, pXY (x, y) * q x h := by
  classical
  rw [ibDecoderJoint_def, PMF.map_apply, tsum_prod', tsum_eq_single h]
  · rw [tsum_prod', tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tsum_eq_single y]
    · simp [ibJointPMF_apply]
    · intro y' hy'; simp [hy'.symm]
  · intro h' hh'; simp [hh'.symm]

/-- Real-valued pointwise evaluation of `ibDecoderJoint pXY q` on finite `X`. -/
theorem toReal_ibDecoderJoint_apply [Fintype X] (pXY : PMF (X × Y))
    (q : DiscreteChannel X H) (h : H) (y : Y) :
    (ibDecoderJoint pXY q (h, y)).toReal = ∑ x : X, (pXY (x, y)).toReal * (q x h).toReal := by
  rw [ibDecoderJoint_apply_fintype, ENNReal.toReal_sum fun x _ ↦
    ENNReal.mul_ne_top (pXY.apply_ne_top (x, y)) ((q x).apply_ne_top h)]
  exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul

/-- First marginal of `ibDecoderJoint pXY q` equals `ibEncoderMarginal pXY q`. -/
@[simp, grind =]
theorem map_fst_ibDecoderJoint (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    (ibDecoderJoint pXY q).map Prod.fst = ibEncoderMarginal pXY q := by
  rw [ibDecoderJoint_def, PMF.map_comp]; exact map_fst_ibJointPMF pXY q

/-- Second marginal of `ibDecoderJoint pXY q` equals `ibRelevancePMF pXY`. -/
@[simp, grind =]
theorem map_snd_ibDecoderJoint (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    (ibDecoderJoint pXY q).map Prod.snd = ibRelevancePMF pXY := by
  rw [ibDecoderJoint_def, PMF.map_comp]
  change (ibJointPMF pXY q).map (Prod.snd ∘ Prod.snd) = _
  rw [← PMF.map_comp, map_snd_ibJointPMF, ← ibRelevancePMF_def]

private lemma decoderJoint_eq_zero_of_marginal_eq_zero {pXY : PMF (X × Y)}
    {q : DiscreteChannel X H} {h : H} (hh : ibEncoderMarginal pXY q h = 0) (y : Y) :
    ibDecoderJoint pXY q (h, y) = 0 := by
  classical
  have hle : ibDecoderJoint pXY q (h, y) ≤ ibEncoderMarginal pXY q h := by
    rw [← map_fst_ibDecoderJoint pXY q, PMF.map_apply]
    simpa using le_tsum (fun z : H × Y ↦ if h = z.1 then ibDecoderJoint pXY q z else 0) (h, y)
  exact le_antisymm (hle.trans_eq hh) zero_le

/-- Conditional relevance channel $p_{Y \mid X}(y \mid x) = p_{XY}(x, y) / p_X(x)$ on supported
`x` (falling back to `ibRelevancePMF pXY` when $p_X(x) = 0$). -/
@[expose] noncomputable def ibRelevanceChannel [Fintype Y] (pXY : PMF (X × Y)) :
    DiscreteChannel X Y := fun x ↦
  @dite _ (ibSourcePMF pXY x = 0) (Classical.propDecidable _) (fun _ ↦ ibRelevancePMF pXY)
    fun hx ↦ PMF.ofFintype (fun y ↦ pXY (x, y) * (ibSourcePMF pXY x)⁻¹) (by
      rw [← Finset.sum_mul, ← ibSourcePMF_apply_fintype,
        ENNReal.mul_inv_cancel hx ((ibSourcePMF pXY).apply_ne_top x)])

/-- Definitional unfolding of `ibRelevanceChannel`. -/
lemma ibRelevanceChannel_def [Fintype Y] (pXY : PMF (X × Y)) (x : X) :
    ibRelevanceChannel pXY x =
      @dite _ (ibSourcePMF pXY x = 0) (Classical.propDecidable _) (fun _ ↦ ibRelevancePMF pXY)
        fun hx ↦ PMF.ofFintype (fun y ↦ pXY (x, y) * (ibSourcePMF pXY x)⁻¹) (by
          rw [← Finset.sum_mul, ← ibSourcePMF_apply_fintype,
            ENNReal.mul_inv_cancel hx ((ibSourcePMF pXY).apply_ne_top x)]) := rfl

/-- Real-valued transition probability of `ibRelevanceChannel` when `ibSourcePMF pXY x ≠ 0`. -/
theorem toReal_ibRelevanceChannel_apply_of_ne_zero [Fintype Y] (pXY : PMF (X × Y))
    {x : X} (hx : ibSourcePMF pXY x ≠ 0) (y : Y) :
    (ibRelevanceChannel pXY x y).toReal = (pXY (x, y)).toReal / (ibSourcePMF pXY x).toReal := by
  rw [ibRelevanceChannel_def, dite_eq_right hx, PMF.ofFintype_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_mul_inv]

/-- Product identity `(p_X x).toReal * (ibRelevanceChannel pXY x y).toReal = (pXY (x, y)).toReal`.
-/
@[simp]
theorem mul_toReal_ibRelevanceChannel_apply [Fintype Y] (pXY : PMF (X × Y)) (x : X) (y : Y) :
    (ibSourcePMF pXY x).toReal * (ibRelevanceChannel pXY x y).toReal = (pXY (x, y)).toReal := by
  by_cases hx : ibSourcePMF pXY x = 0
  · simp [hx, pXY_eq_zero_of_source_eq_zero hx y]
  · rw [toReal_ibRelevanceChannel_apply_of_ne_zero pXY hx y,
      mul_div_cancel₀ _ ((toReal_ne_zero_of_ne_top ((ibSourcePMF pXY).apply_ne_top x)).2 hx)]

/-- Pushing `ibSourcePMF pXY` through `ibRelevanceChannel pXY` recovers `ibRelevancePMF pXY`. -/
@[simp]
theorem channelOutputPMF_ibRelevanceChannel [Finite X] [Fintype Y] (pXY : PMF (X × Y)) :
    channelOutputPMF (ibSourcePMF pXY) (ibRelevanceChannel pXY) = ibRelevancePMF pXY := by
  let _ := Fintype.ofFinite X
  ext y
  rw [← ENNReal.toReal_eq_toReal_iff'
    ((channelOutputPMF (ibSourcePMF pXY) (ibRelevanceChannel pXY)).apply_ne_top y)
    ((ibRelevancePMF pXY).apply_ne_top y),
    toReal_channelOutputPMF_apply, toReal_ibRelevancePMF_apply]
  simp_rw [mul_toReal_ibRelevanceChannel_apply]

/-- Induced IB decoder channel $p_q(y \mid h) = p_{H,Y}(h, y) / p_H(h)$ on supported `h`
(falling back to `ibRelevancePMF pXY` when $p_H(h) = 0$). -/
@[expose] noncomputable def ibDecoderChannel [Fintype Y] (pXY : PMF (X × Y))
    (q : DiscreteChannel X H) : DiscreteChannel H Y := fun h ↦
  @dite _ (ibEncoderMarginal pXY q h = 0) (Classical.propDecidable _) (fun _ ↦ ibRelevancePMF pXY)
    fun hh ↦ PMF.ofFintype (fun y ↦ ibDecoderJoint pXY q (h, y) * (ibEncoderMarginal pXY q h)⁻¹)
      (by
        have hsum : ∑ y : Y, ibDecoderJoint pXY q (h, y) = ibEncoderMarginal pXY q h := by
          rw [← map_fst_ibDecoderJoint pXY q, PMF.map_fst_apply_fintype]
        rw [← Finset.sum_mul, hsum,
          ENNReal.mul_inv_cancel hh ((ibEncoderMarginal pXY q).apply_ne_top h)])

/-- Definitional unfolding of `ibDecoderChannel`. -/
lemma ibDecoderChannel_def [Fintype Y] (pXY : PMF (X × Y)) (q : DiscreteChannel X H) (h : H) :
    ibDecoderChannel pXY q h =
      @dite _ (ibEncoderMarginal pXY q h = 0) (Classical.propDecidable _)
        (fun _ ↦ ibRelevancePMF pXY)
        fun hh ↦ PMF.ofFintype
          (fun y ↦ ibDecoderJoint pXY q (h, y) * (ibEncoderMarginal pXY q h)⁻¹) (by
            have hsum : ∑ y : Y, ibDecoderJoint pXY q (h, y) = ibEncoderMarginal pXY q h := by
              rw [← map_fst_ibDecoderJoint pXY q, PMF.map_fst_apply_fintype]
            rw [← Finset.sum_mul, hsum,
              ENNReal.mul_inv_cancel hh ((ibEncoderMarginal pXY q).apply_ne_top h)]) := rfl

/-- Real-valued transition probability of `ibDecoderChannel` when `p_H(h) ≠ 0`. -/
theorem toReal_ibDecoderChannel_apply_of_ne_zero [Fintype Y] (pXY : PMF (X × Y))
    (q : DiscreteChannel X H) {h : H} (hh : ibEncoderMarginal pXY q h ≠ 0) (y : Y) :
    (ibDecoderChannel pXY q h y).toReal =
      (ibDecoderJoint pXY q (h, y)).toReal / (ibEncoderMarginal pXY q h).toReal := by
  rw [ibDecoderChannel_def, dite_eq_right hh, PMF.ofFintype_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_mul_inv]

/-- Product identity `(p_H h).toReal * (ibDecoderChannel pXY q h y).toReal = (p_HY(h,y)).toReal`.
-/
@[simp]
theorem mul_toReal_ibDecoderChannel_apply [Fintype Y] (pXY : PMF (X × Y))
    (q : DiscreteChannel X H) (h : H) (y : Y) :
    (ibEncoderMarginal pXY q h).toReal * (ibDecoderChannel pXY q h y).toReal =
      (ibDecoderJoint pXY q (h, y)).toReal := by
  by_cases hh : ibEncoderMarginal pXY q h = 0
  · simp [hh, decoderJoint_eq_zero_of_marginal_eq_zero hh y]
  · rw [toReal_ibDecoderChannel_apply_of_ne_zero pXY q hh y, mul_div_cancel₀ _
      ((toReal_ne_zero_of_ne_top ((ibEncoderMarginal pXY q).apply_ne_top h)).2 hh)]

/-- Disintegration `ibDecoderJoint pXY q = channelJointPMF p_H (ibDecoderChannel pXY q)`. -/
theorem ibDecoderJoint_eq_channelJointPMF [Fintype Y] (pXY : PMF (X × Y))
    (q : DiscreteChannel X H) :
    ibDecoderJoint pXY q = channelJointPMF (ibEncoderMarginal pXY q) (ibDecoderChannel pXY q) := by
  ext ⟨h, y⟩
  rw [channelJointPMF_apply]
  by_cases hh : ibEncoderMarginal pXY q h = 0
  · simp [hh, decoderJoint_eq_zero_of_marginal_eq_zero hh y]
  · rw [← ENNReal.toReal_eq_toReal_iff' ((ibDecoderJoint pXY q).apply_ne_top (h, y))
      (ENNReal.mul_ne_top ((ibEncoderMarginal pXY q).apply_ne_top h)
        ((ibDecoderChannel pXY q h).apply_ne_top y)),
      ENNReal.toReal_mul, mul_toReal_ibDecoderChannel_apply]

/-- Pushing `ibEncoderMarginal pXY q` through `ibDecoderChannel pXY q` gives `ibRelevancePMF`. -/
@[simp]
theorem channelOutputPMF_ibDecoderChannel [Fintype Y] (pXY : PMF (X × Y))
    (q : DiscreteChannel X H) :
    channelOutputPMF (ibEncoderMarginal pXY q) (ibDecoderChannel pXY q) = ibRelevancePMF pXY := by
  rw [← map_snd_channelJointPMF, ← ibDecoderJoint_eq_channelJointPMF, map_snd_ibDecoderJoint]

/-- Natural-base relevance mutual information
$I_{\mathrm{nat}}(H; Y) = \sum_{h, y} p_{H,Y}(h, y)\log \frac{p_{H,Y}(h, y)}{p_H(h)\, p_Y(y)}$. -/
@[expose] def ibRelevanceMutualInfo [Fintype H] [Fintype Y]
    (pXY : PMF (X × Y)) (q : DiscreteChannel X H) : ℝ :=
  ∑ h : H, ∑ y : Y, (ibDecoderJoint pXY q (h, y)).toReal *
    Real.log ((ibDecoderJoint pXY q (h, y)).toReal /
      ((ibEncoderMarginal pXY q h).toReal * (ibRelevancePMF pXY y).toReal))

/-- Definitional unfolding of `ibRelevanceMutualInfo`. -/
lemma ibRelevanceMutualInfo_def [Fintype H] [Fintype Y]
    (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    ibRelevanceMutualInfo pXY q = ∑ h : H, ∑ y : Y, (ibDecoderJoint pXY q (h, y)).toReal *
      Real.log ((ibDecoderJoint pXY q (h, y)).toReal /
        ((ibEncoderMarginal pXY q h).toReal * (ibRelevancePMF pXY y).toReal)) := rfl

/-- `ibRelevanceMutualInfo` equals the discrete KL divergence from the product of marginals. -/
theorem ibRelevanceMutualInfo_eq_discreteKLDiv [Fintype H] [Fintype Y]
    (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    ibRelevanceMutualInfo pXY q = discreteKLDiv (fun z : H × Y ↦ (ibDecoderJoint pXY q z).toReal)
      (fun z : H × Y ↦ (ibEncoderMarginal pXY q z.1).toReal * (ibRelevancePMF pXY z.2).toReal) := by
  rw [ibRelevanceMutualInfo_def, discreteKLDiv_eq_sum, Fintype.sum_prod_type]

/-- `ibRelevanceMutualInfo` coincides with `channelMutualInfoNat` of the induced decoder channel. -/
theorem ibRelevanceMutualInfo_eq_channelMutualInfoNat_ibDecoderChannel [Fintype H] [Fintype Y]
    (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    ibRelevanceMutualInfo pXY q =
      channelMutualInfoNat (ibEncoderMarginal pXY q) (ibDecoderChannel pXY q) := by
  rw [ibRelevanceMutualInfo_def, channelMutualInfoNat_def, channelOutputPMF_ibDecoderChannel]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hh : ibEncoderMarginal pXY q h = 0
  · simp [hh, decoderJoint_eq_zero_of_marginal_eq_zero hh y]
  · rw [mul_toReal_ibDecoderChannel_apply, toReal_ibDecoderChannel_apply_of_ne_zero pXY q hh y,
      ← div_div]

/-- Bridge between measure-theoretic `mutualInfo` of `(ibDecoderJoint pXY q).toMeasure` and
`ibRelevanceMutualInfo pXY q`. -/
theorem toReal_mutualInfo_ibDecoderJoint_eq_ibRelevanceMutualInfo [Fintype H] [Fintype Y]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    (mutualInfo (ibDecoderJoint pXY q).toMeasure).toReal = ibRelevanceMutualInfo pXY q := by
  rw [ibDecoderJoint_eq_channelJointPMF, toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat,
    ← ibRelevanceMutualInfo_eq_channelMutualInfoNat_ibDecoderChannel]

/-- Relevance mutual information is always nonnegative: `0 ≤ ibRelevanceMutualInfo pXY q`. -/
theorem ibRelevanceMutualInfo_nonneg [Fintype H] [Fintype Y]
    (pXY : PMF (X × Y)) (q : DiscreteChannel X H) : 0 ≤ ibRelevanceMutualInfo pXY q := by
  let _ : MeasurableSpace H := ⊤
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [← toReal_mutualInfo_ibDecoderJoint_eq_ibRelevanceMutualInfo]
  exact ENNReal.toReal_nonneg

/-- Information Bottleneck Lagrangian
$\mathcal{L}_{\mathrm{IB}}(p_{XY}, \beta, q) = I_{\mathrm{nat}}(X; H) - \beta\,
I_{\mathrm{nat}}(H; Y)$ at trade-off parameter `β : ℝ`. -/
@[expose] def ibLagrangian [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (q : DiscreteChannel X H) : ℝ :=
  channelMutualInfoNat (ibSourcePMF pXY) q - β * ibRelevanceMutualInfo pXY q

/-- Definitional unfolding of `ibLagrangian`. -/
lemma ibLagrangian_def [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (q : DiscreteChannel X H) :
    ibLagrangian pXY β q =
      channelMutualInfoNat (ibSourcePMF pXY) q - β * ibRelevanceMutualInfo pXY q := rfl

end IBDefinitions

section IBDataProcessingAndTriviality

variable {X Y H : Type*}

private lemma map_fst_snd_fst_ibJointPMF (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    (ibJointPMF pXY q).map (fun z : H × X × Y ↦ (z.1, z.2.1)) =
      (channelJointPMF (ibSourcePMF pXY) q).map Prod.swap := by
  rw [ibJointPMF_def, channelJointPMF_def, ibSourcePMF_def, PMF.map_bind, PMF.map_bind,
    PMF.bind_map]
  have hrow : (fun z : X × Y ↦ ((q z.1).map fun h ↦ (h, z)).map fun w ↦ (w.1, w.2.1)) =
      (fun a ↦ ((q a).map (Prod.mk a)).map Prod.swap) ∘ Prod.fst := funext fun z ↦ by
    simp only [PMF.map_comp, Function.comp_def, Prod.swap_prod_mk]
  rw [hrow]

private lemma isMarkovTriple_ibJointPMF
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    IsMarkovTriple (Prod.fst : H × X × Y → H) (fun z ↦ z.2.1) (fun z ↦ z.2.2)
      (ibJointPMF pXY q).toMeasure := by
  classical
  let P := (ibJointPMF pXY q).toMeasure
  have hH : Measurable (Prod.fst : H × X × Y → H) := measurable_fst
  have hX : Measurable (fun z : H × X × Y ↦ z.2.1) := measurable_fst.comp measurable_snd
  rw [isMarkovTriple_iff]
  intro h x y
  have h123 : P.real {z : H × X × Y | z.1 = h ∧ z.2.1 = x ∧ z.2.2 = y} =
      (pXY (x, y)).toReal * (q x h).toReal := by
    rw [show {z : H × X × Y | z.1 = h ∧ z.2.1 = x ∧ z.2.2 = y} = {(h, x, y)} by
          ext ⟨h', x', y'⟩; simp,
      Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ibJointPMF_apply, ENNReal.toReal_mul]
  have hx_eq : P.real {z : H × X × Y | z.2.1 = x} = (ibSourcePMF pXY x).toReal := by
    rw [show {z : H × X × Y | z.2.1 = x} = (fun z : H × X × Y ↦ z.2.1) ⁻¹' {x} from rfl,
      Measure.real, ← Measure.map_apply hX (measurableSet_singleton x),
      PMF.toMeasure_map _ _ hX, show (fun z : H × X × Y ↦ z.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← PMF.map_comp, map_snd_ibJointPMF, ← ibSourcePMF_def,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
  have hhx_eq : P.real {z : H × X × Y | z.1 = h ∧ z.2.1 = x} =
      (ibSourcePMF pXY x).toReal * (q x h).toReal := by
    rw [show {z : H × X × Y | z.1 = h ∧ z.2.1 = x} =
          (fun z : H × X × Y ↦ (z.1, z.2.1)) ⁻¹' {(h, x)} by ext z; simp,
      Measure.real, ← Measure.map_apply (hH.prodMk hX) (measurableSet_singleton (h, x)),
      PMF.toMeasure_map _ _ (hH.prodMk hX), map_fst_snd_fst_ibJointPMF,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply,
      tsum_eq_single (x, h)]
    · simp [ENNReal.toReal_mul]
    · intro z hz
      simp only [ite_eq_right_iff]
      intro hsw
      exact False.elim (hz (Prod.ext (congrArg Prod.snd hsw).symm (congrArg Prod.fst hsw).symm))
  have hyx_eq : P.real {z : H × X × Y | z.2.1 = x ∧ z.2.2 = y} = (pXY (x, y)).toReal := by
    rw [show {z : H × X × Y | z.2.1 = x ∧ z.2.2 = y} =
          Prod.snd ⁻¹' {(x, y)} by ext z; simp [Prod.ext_iff],
      Measure.real, ← Measure.map_apply measurable_snd (measurableSet_singleton (x, y)),
      PMF.toMeasure_map _ _ measurable_snd, map_snd_ibJointPMF,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (x, y))]
  rw [h123, hx_eq, hhx_eq, hyx_eq]; ring

/-- **IB Compression Data Processing Inequality**:
$I_{\mathrm{nat}}(H; Y) \le I_{\mathrm{nat}}(X; H)$. -/
theorem ibRelevanceMutualInfo_le_compression [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    ibRelevanceMutualInfo pXY q ≤ channelMutualInfoNat (ibSourcePMF pXY) q := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Y := ⊤; let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have hme1 : Measurable (fun z : H × X × Y ↦ (z.1, z.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hme2 : Measurable (fun z : H × X × Y ↦ (z.1, z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hle := (isMarkovTriple_ibJointPMF pXY q).mutualInfoRV_le_left measurable_fst.aemeasurable
    (measurable_fst.comp measurable_snd).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable
  rw [mutualInfoRV_def, PMF.toMeasure_map _ _ hme1, ← ibDecoderJoint_def,
    toReal_mutualInfo_ibDecoderJoint_eq_ibRelevanceMutualInfo, mutualInfoRV_def,
    PMF.toMeasure_map _ _ hme2, map_fst_snd_fst_ibJointPMF,
    ← PMF.toMeasure_map _ _ measurable_swap, mutualInfo_swap,
    toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat] at hle
  exact hle

/-- **IB Relevance Data Processing Inequality**: $I_{\mathrm{nat}}(H; Y) \le I(X; Y)$. -/
theorem ibRelevanceMutualInfo_le_sourceRelevance [Finite X] [Fintype Y] [Fintype H]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    ibRelevanceMutualInfo pXY q ≤ (mutualInfo pXY.toMeasure).toReal := by
  let _ := Fintype.ofFinite X; let _ : MeasurableSpace H := ⊤
  have _ : MeasurableSingletonClass H := ⟨fun _ ↦ trivial⟩
  have hme1 : Measurable (fun z : H × X × Y ↦ (z.1, z.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hle := (isMarkovTriple_ibJointPMF pXY q).mutualInfoRV_le_right measurable_fst.aemeasurable
    (measurable_fst.comp measurable_snd).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable
  rw [mutualInfoRV_def, PMF.toMeasure_map _ _ hme1, ← ibDecoderJoint_def,
    toReal_mutualInfo_ibDecoderJoint_eq_ibRelevanceMutualInfo, mutualInfoRV_def,
    show (fun ω : H × X × Y ↦ (ω.2.1, ω.2.2)) = Prod.snd from rfl,
    PMF.toMeasure_map _ _ measurable_snd, map_snd_ibJointPMF] at hle
  exact hle

/-- High-compression nonnegativity: whenever `β ≤ 1`, `0 ≤ ibLagrangian pXY β q`. -/
theorem ibLagrangian_nonneg_of_le_one [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) {β : ℝ} (hβ : β ≤ 1) (q : DiscreteChannel X H) :
    0 ≤ ibLagrangian pXY β q := by
  rw [ibLagrangian_def]
  nlinarith [ibRelevanceMutualInfo_nonneg pXY q, ibRelevanceMutualInfo_le_compression pXY q]

/-- Any input-independent encoder `fun _ ↦ r₀` achieves `ibLagrangian pXY β (fun _ ↦ r₀) = 0`. -/
@[simp]
theorem ibLagrangian_const_eq_zero [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (r₀ : PMF H) : ibLagrangian pXY β (fun _ ↦ r₀) = 0 := by
  have hmi : channelMutualInfoNat (ibSourcePMF pXY) (fun _ ↦ r₀) = 0 := by
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, channelOutputPMF_def, PMF.bind_const,
      ← Finset.sum_mul, (ibSourcePMF pXY).sum_toReal_eq_one, one_mul, sub_self]
  have hrel : ibRelevanceMutualInfo pXY (fun _ ↦ r₀) = 0 := le_antisymm
    ((ibRelevanceMutualInfo_le_compression pXY _).trans_eq hmi) (ibRelevanceMutualInfo_nonneg pXY _)
  rw [ibLagrangian_def, hmi, hrel, mul_zero, sub_zero]

/-- **Subcritical triviality characterization ($\beta < 1$)**: for `β < 1`, the IB Lagrangian
vanishes iff the encoder `q` is constant across the source support. -/
theorem ibLagrangian_eq_zero_iff_of_lt_one [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) {β : ℝ} (hβ : β < 1) (q : DiscreteChannel X H) :
    ibLagrangian pXY β q = 0 ↔
      ∀ x : X, ibSourcePMF pXY x ≠ 0 → q x = ibEncoderMarginal pXY q := by
  have hsupp : ∀ x, ibSourcePMF pXY x ≠ 0 → ∀ h, ibEncoderMarginal pXY q h = 0 → q x h = 0 :=
    fun x hx h hmh ↦ by
      by_contra hqh; exact channelOutputPMF_ne_zero_ib (ibSourcePMF pXY) q x hx hqh hmh
  have hmi_iff : channelMutualInfoNat (ibSourcePMF pXY) q = 0 ↔
      ∀ x : X, ibSourcePMF pXY x ≠ 0 → q x = ibEncoderMarginal pXY q := by
    rw [channelMutualInfoNat_eq_sum_discreteKLDiv, ← ibEncoderMarginal_def,
      Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by
        by_cases hx : ibSourcePMF pXY x = 0
        · simp [hx]
        · exact mul_nonneg ENNReal.toReal_nonneg (discreteKLDiv_pmf_nonneg (hsupp x hx))]
    refine ⟨fun hall x hx ↦ ?_, fun hall x _ ↦ ?_⟩
    · have hpx_ne := (toReal_ne_zero_of_ne_top ((ibSourcePMF pXY).apply_ne_top x)).2 hx
      exact (discreteKLDiv_pmf_eq_zero_iff (hsupp x hx)).1
        ((mul_eq_zero.1 (hall x (Finset.mem_univ x))).resolve_left hpx_ne)
    · by_cases hx : ibSourcePMF pXY x = 0
      · simp [hx]
      · simp [hall x hx, discreteKLDiv_self]
  refine ⟨fun hL ↦ hmi_iff.1 ?_, fun hall ↦ ?_⟩
  · have hnn_comp := channelMutualInfoNat_nonneg (ibSourcePMF pXY) q
    have hnn_rel := ibRelevanceMutualInfo_nonneg pXY q
    have hdpi := ibRelevanceMutualInfo_le_compression pXY q
    rw [ibLagrangian_def] at hL
    rcases le_or_gt β 0 with hβ0 | hβ0
    · nlinarith [mul_nonneg (neg_nonneg.2 hβ0) hnn_rel]
    · have : (1 - β) * channelMutualInfoNat (ibSourcePMF pXY) q ≤ 0 := by nlinarith
      linarith [nonpos_of_mul_nonpos_right this (sub_pos.2 hβ)]
  · have hcomp := hmi_iff.2 hall
    have hrel := le_antisymm ((ibRelevanceMutualInfo_le_compression pXY q).trans_eq hcomp)
      (ibRelevanceMutualInfo_nonneg pXY q)
    rw [ibLagrangian_def, hcomp, hrel, mul_zero, sub_zero]

end IBDataProcessingAndTriviality

/-! ### 3. Non-Degenerate Binary Witness -/

section IBWitness

/-- Binary symmetric channel on `Fin 2` with crossover probability `1 / 4`. -/
@[expose] noncomputable def ibWitnessEncoder : DiscreteChannel (Fin 2) (Fin 2) := fun x ↦
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (if x = y then 3 / 4 else 1 / 4)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ by split_ifs <;> norm_num)]
    fin_cases x <;> simp [Fin.sum_univ_two] <;> norm_num)

/-- Symmetric noisy binary joint law $p_{XY}$ on `Fin 2 × Fin 2` with uniform source marginal
and diagonal mass `3 / 8`, off-diagonal mass `1 / 8`. -/
@[expose] noncomputable def ibWitnessJointPMF : PMF (Fin 2 × Fin 2) :=
  channelJointPMF (PMF.uniformFintype (Fin 2)) ibWitnessEncoder

/-- **Non-degenerate `Fin 2 × Fin 2` IB witness**: verifies strict data processing
$0 < I_{\mathrm{nat}}(H; Y) < I_{\mathrm{nat}}(X; H)$ and $I_{\mathrm{nat}}(H; Y) < I(X; Y)$,
subcritical triviality at $\beta = 1 / 2 < 1$, and strict negative Lagrangian at $\beta = 5$. -/
theorem ibWitness_strict_dpi_and_phase_transition :
    let pXY := ibWitnessJointPMF
    let q := ibWitnessEncoder
    0 < ibRelevanceMutualInfo pXY q ∧
      ibRelevanceMutualInfo pXY q < channelMutualInfoNat (ibSourcePMF pXY) q ∧
      ibRelevanceMutualInfo pXY q < (mutualInfo pXY.toMeasure).toReal ∧
      0 < ibLagrangian pXY (1 / 2) q ∧
      ibLagrangian pXY (1 / 2) (fun _ ↦ PMF.uniformFintype (Fin 2)) = 0 ∧
      ibLagrangian pXY 5 q < 0 := by
  intro pXY q
  have hsrc : ibSourcePMF pXY = PMF.uniformFintype (Fin 2) := by
    rw [ibSourcePMF_def, show pXY = channelJointPMF (PMF.uniformFintype (Fin 2)) q from rfl,
      map_fst_channelJointPMF]
  have hpX : ∀ x : Fin 2, (ibSourcePMF pXY x).toReal = 1 / 2 := fun x ↦ by
    rw [hsrc, PMF.uniformFintype_apply]; norm_num
  have hq_val : ∀ x y : Fin 2, (q x y).toReal = if x = y then 3 / 4 else 1 / 4 := fun x y ↦ by
    change (ibWitnessEncoder x y).toReal = _
    rw [ibWitnessEncoder, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  have hpXY_val : ∀ x y : Fin 2,
      (pXY (x, y)).toReal = if x = y then 3 / 8 else 1 / 8 := fun x y ↦ by
    change (channelJointPMF (PMF.uniformFintype (Fin 2)) q (x, y)).toReal = _
    rw [channelJointPMF_apply, ENNReal.toReal_mul, ← hsrc, hpX, hq_val]; split_ifs <;> norm_num
  have hpH : ∀ h : Fin 2, (ibEncoderMarginal pXY q h).toReal = 1 / 2 := fun h ↦ by
    rw [toReal_ibEncoderMarginal_apply, Fin.sum_univ_two]
    fin_cases h <;> simp [hpX, hq_val] <;> norm_num
  have hpY : ∀ y : Fin 2, (ibRelevancePMF pXY y).toReal = 1 / 2 := fun y ↦ by
    rw [toReal_ibRelevancePMF_apply, Fin.sum_univ_two]; fin_cases y <;> simp [hpXY_val] <;> norm_num
  have hpHY : ∀ h y : Fin 2,
      (ibDecoderJoint pXY q (h, y)).toReal = if h = y then 5 / 16 else 3 / 16 := fun h y ↦ by
    rw [toReal_ibDecoderJoint_apply, Fin.sum_univ_two]
    fin_cases h <;> fin_cases y <;> simp [hpXY_val, hq_val] <;> norm_num
  have hcomp : channelMutualInfoNat (ibSourcePMF pXY) q = Real.log (729 / 256) / 8 := by
    rw [channelMutualInfoNat_def, ← ibEncoderMarginal_def, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Fin.isValue, hpX, hpH, hq_val, ↓reduceIte, zero_ne_one, one_ne_zero]
    rw [show (3 / 4 : ℝ) / (1 / 2) = 3 / 2 by norm_num,
      show (1 / 4 : ℝ) / (1 / 2) = 1 / 2 by norm_num,
      show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv],
      show Real.log (729 / 256 : ℝ) = 6 * Real.log (3 / 2) - 2 * Real.log 2 by
        rw [show (729 / 256 : ℝ) = (3 / 2 : ℝ) ^ 6 / (2 : ℝ) ^ 2 by norm_num,
          Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring]
    ring
  have hrel : ibRelevanceMutualInfo pXY q = Real.log (84375 / 65536) / 8 := by
    rw [ibRelevanceMutualInfo_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, hpHY, hpH, hpY, ↓reduceIte, zero_ne_one, one_ne_zero]
    rw [show (5 / 16 : ℝ) / (1 / 2 * (1 / 2)) = 5 / 4 by norm_num,
      show (3 / 16 : ℝ) / (1 / 2 * (1 / 2)) = 3 / 4 by norm_num,
      show Real.log (84375 / 65536 : ℝ) = 5 * Real.log (5 / 4) + 3 * Real.log (3 / 4) by
        rw [show (84375 / 65536 : ℝ) = (5 / 4 : ℝ) ^ 5 * (3 / 4 : ℝ) ^ 3 by norm_num,
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring]
    ring
  have hsrc_mi : (mutualInfo pXY.toMeasure).toReal = channelMutualInfoNat (ibSourcePMF pXY) q :=
    (toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat _ _).trans
      (congrArg (fun p ↦ channelMutualInfoNat p q) hsrc.symm)
  have hrel_pos : 0 < ibRelevanceMutualInfo pXY q := by
    rw [hrel]; exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hdpi_lt : ibRelevanceMutualInfo pXY q < channelMutualInfoNat (ibSourcePMF pXY) q := by
    rw [hrel, hcomp]
    exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)
  have hL_five : ibLagrangian pXY 5 q < 0 := by
    rw [ibLagrangian_def, hcomp, hrel]
    have hlt : Real.log (729 / 256 : ℝ) < 5 * Real.log (84375 / 65536 : ℝ) := by
      rw [show (5 : ℝ) * Real.log (84375 / 65536 : ℝ) =
        Real.log ((84375 / 65536 : ℝ) ^ (5 : ℕ)) by rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  exact ⟨hrel_pos, hdpi_lt, hsrc_mi ▸ hdpi_lt, by rw [ibLagrangian_def]; linarith,
    ibLagrangian_const_eq_zero pXY (1 / 2) (PMF.uniformFintype (Fin 2)), hL_five⟩

end IBWitness

end InformationTheory
end
