module

public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck
public import PaperLib.InformationTheory.RateDistortion.BlahutArimoto

import PaperLib.InformationTheory.Entropy.Softmax.Projection
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information Bottleneck Stationarity and Blahut–Arimoto Iteration

First-order Tishby–Pereira–Bialek Gibbs stationarity and three-variable Information Bottleneck
(IB) Blahut–Arimoto alternating minimization for finite-alphabet channels: the Gibbs partition
function $Z_\beta(p_{XY}, q, x)$, directional first variation along zero-row-sum channel
perturbations, equivalence between stationarity and the self-consistent Gibbs fixed-point
equation, the three-variable variational functional $\mathcal{F}_{\mathrm{IB}}(p_{XY}, \beta, q,
r, s)$, exact Csiszár–Tusnády Kullback–Leibler identities for both alternating updates, and
monotone descent of the IB Lagrangian along full-support iterations for $\beta \ge 0$.

## Main declarations

- `InformationTheory.ibPartitionFn`, `InformationTheory.ibPartitionFn_def`,
  `InformationTheory.ibPartitionFn_pos`, `InformationTheory.ibPartitionFn_ne_zero`,
  `InformationTheory.ibPerturbedChannel`, `InformationTheory.ibPerturbedChannel_def`,
  `InformationTheory.ibPerturbedChannel_zero`,
  `InformationTheory.hasDerivAt_ibLagrangian_ibPerturbedChannel`,
  `InformationTheory.ibLagrangian_stationary_iff_gibbs`.
- `InformationTheory.ibVariationalObj`, `InformationTheory.ibVariationalObj_def`,
  `InformationTheory.ibVariationalObj_eq_sum_discreteKLDiv`,
  `InformationTheory.ibVariationalObj_sub_ibLagrangian_eq`,
  `InformationTheory.ibVariationalObj_self_eq_ibLagrangian`.
- `InformationTheory.ibEncoderStep`, `InformationTheory.ibEncoderStep_def`,
  `InformationTheory.toReal_ibEncoderStep_apply`,
  `InformationTheory.support_ibEncoderStep_eq_support`,
  `InformationTheory.ibVariationalObj_sub_encoderStep_eq`.
- `InformationTheory.ibBlahutArimotoIter`, `InformationTheory.ibBlahutArimotoIter_zero`,
  `InformationTheory.ibBlahutArimotoIter_succ`,
  `InformationTheory.ibLagrangian_sub_encoderStep_eq`,
  `InformationTheory.antitone_ibLagrangian_blahutArimotoIter`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Common Support & Sum Helpers -/

section PrivateHelpers

variable {X Y H : Type*}

private lemma toReal_ne_zero_of_ne_top_iter {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    a.toReal ≠ 0 ↔ a ≠ 0 := by
  rw [ne_eq, ENNReal.toReal_eq_zero_iff]; simp [ha]

private lemma eq_zero_of_toReal_eq_zero_iter {a : ℝ≥0∞} (ha : a ≠ ⊤) (h0 : a.toReal = 0) :
    a = 0 :=
  ((ENNReal.toReal_eq_zero_iff a).1 h0).resolve_right ha

private lemma pXY_eq_zero_of_source_zero_iter {pXY : PMF (X × Y)} {x : X}
    (hx : ibSourcePMF pXY x = 0) (y : Y) : pXY (x, y) = 0 := by
  classical
  have hle : pXY (x, y) ≤ ibSourcePMF pXY x := by
    rw [ibSourcePMF_def, PMF.map_apply]
    simpa using le_tsum (fun z : X × Y ↦ if x = z.1 then pXY z else 0) (x, y)
  exact le_antisymm (hle.trans_eq hx) zero_le

private lemma pXY_eq_zero_of_rel_zero_iter {pXY : PMF (X × Y)} {y : Y}
    (hy : ibRelevancePMF pXY y = 0) (x : X) : pXY (x, y) = 0 := by
  classical
  have hle : pXY (x, y) ≤ ibRelevancePMF pXY y := by
    rw [ibRelevancePMF_def, PMF.map_apply]
    simpa using le_tsum (fun z : X × Y ↦ if y = z.2 then pXY z else 0) (x, y)
  exact le_antisymm (hle.trans_eq hy) zero_le

private lemma decoderJoint_eq_zero_of_marginal_zero_iter {pXY : PMF (X × Y)}
    {q : DiscreteChannel X H} {h : H} (hh : ibEncoderMarginal pXY q h = 0) (y : Y) :
    ibDecoderJoint pXY q (h, y) = 0 := by
  classical
  have hle : ibDecoderJoint pXY q (h, y) ≤ ibEncoderMarginal pXY q h := by
    rw [← map_fst_ibDecoderJoint pXY q, PMF.map_apply]
    simpa using le_tsum (fun z : H × Y ↦ if h = z.1 then ibDecoderJoint pXY q z else 0) (h, y)
  exact le_antisymm (hle.trans_eq hh) zero_le

private lemma ibEncoderMarginal_ne_zero_of_full_support (pXY : PMF (X × Y))
    {q : DiscreteChannel X H} (hq : ∀ x h, q x h ≠ 0) (h : H) :
    ibEncoderMarginal pXY q h ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := (ibSourcePMF pXY).support_nonempty
  rw [ibEncoderMarginal_def, channelOutputPMF_def, PMF.bind_apply, ne_eq, tsum_eq_zero_iff]
  push Not
  exact ⟨x₀, mul_ne_zero ((PMF.mem_support_iff _ _).1 hx₀) (hq x₀ h)⟩

private lemma ibDecoderJoint_ne_zero_of_full_support (pXY : PMF (X × Y))
    {q : DiscreteChannel X H} (hq : ∀ x h, q x h ≠ 0) (h : H) {y : Y}
    (hy : ibRelevancePMF pXY y ≠ 0) : ibDecoderJoint pXY q (h, y) ≠ 0 := by
  have hy_mem : y ∈ (ibRelevancePMF pXY).support := (PMF.mem_support_iff _ _).2 hy
  rw [ibRelevancePMF_def, PMF.mem_support_map_iff] at hy_mem
  obtain ⟨z, hz, rfl⟩ := hy_mem
  have hj : (h, z.1, z.2) ∈ (ibJointPMF pXY q).support := by
    rw [PMF.mem_support_iff, ibJointPMF_apply]
    exact mul_ne_zero ((PMF.mem_support_iff _ _).1 hz) (hq z.1 h)
  rw [← PMF.mem_support_iff, ibDecoderJoint_def, PMF.mem_support_map_iff]
  exact ⟨(h, z.1, z.2), hj, rfl⟩

private lemma ibDecoderChannel_ne_zero_of_full_support [Fintype Y] (pXY : PMF (X × Y))
    {q : DiscreteChannel X H} (hq : ∀ x h, q x h ≠ 0) (h : H) {y : Y}
    (hy : ibRelevancePMF pXY y ≠ 0) : ibDecoderChannel pXY q h y ≠ 0 := by
  have hm := @ibEncoderMarginal_ne_zero_of_full_support X Y H pXY q hq h
  have hdj := ibDecoderJoint_ne_zero_of_full_support pXY hq h hy
  rw [← toReal_ne_zero_of_ne_top_iter ((ibDecoderChannel pXY q h).apply_ne_top y),
    toReal_ibDecoderChannel_apply_of_ne_zero pXY q hm y]
  exact div_ne_zero ((toReal_ne_zero_of_ne_top_iter ((ibDecoderJoint pXY q).apply_ne_top
    (h, y))).2 hdj) ((toReal_ne_zero_of_ne_top_iter ((ibEncoderMarginal pXY q).apply_ne_top
    h)).2 hm)

private lemma discreteKLDiv_pmf_nonneg_iter {α : Type*} [Fintype α] {p q : PMF α}
    (hsupp : ∀ a, q a = 0 → p a = 0) :
    0 ≤ discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal) :=
  discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    p.sum_toReal_eq_one q.sum_toReal_eq_one fun a ha ↦ by
      simp [hsupp a (((ENNReal.toReal_eq_zero_iff _).1 ha).resolve_right (q.apply_ne_top a))]

private lemma sum_comm_3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    ∑ b : β, ∑ c : γ, ∑ a : α, f a b c = ∑ a : α, ∑ b : β, ∑ c : γ, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

end PrivateHelpers

/-! ### 1. Tishby–Pereira–Bialek First-Order Stationarity -/

section IBStationarity

variable {X Y H : Type*}

/-- Information Bottleneck Gibbs partition function
$Z_\beta(p_{XY}, q, x) = \sum_{h \in H} p_H(h) \exp\bigl(-\beta\, D_{\mathrm{KL}}(p_{Y\mid X}
(\cdot \mid x) \Vert p_q(\cdot \mid h))\bigr)$. -/
@[expose] def ibPartitionFn [Fintype Y] [Fintype H] (pXY : PMF (X × Y)) (β : ℝ)
    (q : DiscreteChannel X H) (x : X) : ℝ :=
  ∑ h : H, (ibEncoderMarginal pXY q h).toReal *
    Real.exp (-β * discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal)
      (fun y ↦ (ibDecoderChannel pXY q h y).toReal))

/-- Definitional unfolding of `ibPartitionFn`. -/
lemma ibPartitionFn_def [Fintype Y] [Fintype H] (pXY : PMF (X × Y)) (β : ℝ)
    (q : DiscreteChannel X H) (x : X) :
    ibPartitionFn pXY β q x = ∑ h : H, (ibEncoderMarginal pXY q h).toReal *
      Real.exp (-β * discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal)
        (fun y ↦ (ibDecoderChannel pXY q h y).toReal)) := rfl

/-- Strict positivity of the IB Gibbs partition function: `0 < ibPartitionFn pXY β q x`. -/
theorem ibPartitionFn_pos [Fintype Y] [Fintype H] (pXY : PMF (X × Y)) (β : ℝ)
    (q : DiscreteChannel X H) (x : X) : 0 < ibPartitionFn pXY β q x := by
  obtain ⟨h₀, hh₀⟩ := (ibEncoderMarginal pXY q).support_nonempty
  have hm₀ : 0 < (ibEncoderMarginal pXY q h₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 hh₀)
      ((ibEncoderMarginal pXY q).apply_ne_top h₀)
  rw [ibPartitionFn_def]
  exact lt_of_lt_of_le (mul_pos hm₀ (Real.exp_pos _))
    (Finset.single_le_sum (fun h _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      (Finset.mem_univ h₀))

/-- Nonvanishing of the IB Gibbs partition function: `ibPartitionFn pXY β q x ≠ 0`. -/
theorem ibPartitionFn_ne_zero [Fintype Y] [Fintype H] (pXY : PMF (X × Y)) (β : ℝ)
    (q : DiscreteChannel X H) (x : X) : ibPartitionFn pXY β q x ≠ 0 :=
  (ibPartitionFn_pos pXY β q x).ne'

/-- First-order simplex perturbation of a discrete encoder `q` along a direction `η : X → H → ℝ`
at step `t : ℝ`, returning `PMF.ofFintype (fun h ↦ ENNReal.ofReal ((q x h).toReal + t * η x h))`
when row `x` stays nonnegative with zero-sum `η x` and falling back to `q x` otherwise. -/
@[expose] noncomputable def ibPerturbedChannel [Fintype H] (q : DiscreteChannel X H)
    (η : X → H → ℝ) (t : ℝ) : DiscreteChannel X H := fun x ↦
  @dite _ ((∀ h : H, 0 ≤ (q x h).toReal + t * η x h) ∧ ∑ h : H, η x h = 0)
    (Classical.propDecidable _)
    (fun hx ↦ PMF.ofFintype (fun h ↦ ENNReal.ofReal ((q x h).toReal + t * η x h)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun h _ ↦ hx.1 h, Finset.sum_add_distrib,
        (q x).sum_toReal_eq_one, ← Finset.mul_sum, hx.2, mul_zero, add_zero, ENNReal.ofReal_one]))
    (fun _ ↦ q x)

/-- Definitional unfolding of `ibPerturbedChannel`. -/
lemma ibPerturbedChannel_def [Fintype H] (q : DiscreteChannel X H) (η : X → H → ℝ) (t : ℝ)
    (x : X) : ibPerturbedChannel q η t x =
      @dite _ ((∀ h : H, 0 ≤ (q x h).toReal + t * η x h) ∧ ∑ h : H, η x h = 0)
        (Classical.propDecidable _)
        (fun hx ↦ PMF.ofFintype (fun h ↦ ENNReal.ofReal ((q x h).toReal + t * η x h)) (by
          rw [← ENNReal.ofReal_sum_of_nonneg fun h _ ↦ hx.1 h, Finset.sum_add_distrib,
            (q x).sum_toReal_eq_one, ← Finset.mul_sum, hx.2, mul_zero, add_zero,
            ENNReal.ofReal_one]))
        (fun _ ↦ q x) := rfl

/-- Evaluating `ibPerturbedChannel` at `t = 0` recovers `q`. -/
@[simp]
theorem ibPerturbedChannel_zero [Fintype H] (q : DiscreteChannel X H) (η : X → H → ℝ) :
    ibPerturbedChannel q η 0 = q := by
  ext x h
  rw [ibPerturbedChannel_def]
  split_ifs with hx
  · simp [PMF.ofFintype_apply, ENNReal.ofReal_toReal ((q x).apply_ne_top h)]
  · rfl

private lemma toReal_ibPerturbedChannel_eventuallyEq [Finite X] [Fintype H]
    {q : DiscreteChannel X H} (hq : ∀ x h, 0 < (q x h).toReal)
    {η : X → H → ℝ} (hη : ∀ x, ∑ h : H, η x h = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x h,
      (ibPerturbedChannel q η t x h).toReal = (q x h).toReal + t * η x h := by
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : X, ∀ h : H, 0 < (q x h).toReal + t * η x h := by
    rw [Filter.eventually_all]
    intro x
    rw [Filter.eventually_all]
    intro h
    have hc : ContinuousAt (fun t : ℝ ↦ (q x h).toReal + t * η x h) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hmem : (fun t : ℝ ↦ (q x h).toReal + t * η x h) 0 ∈ Set.Ioi (0 : ℝ) := by
      simpa using hq x h
    exact hc.eventually (isOpen_Ioi.mem_nhds hmem)
  filter_upwards [hpos] with t ht x h
  have hcond : (∀ h' : H, 0 ≤ (q x h').toReal + t * η x h') ∧ ∑ h' : H, η x h' = 0 :=
    ⟨fun h' ↦ (ht x h').le, hη x⟩
  rw [ibPerturbedChannel_def, dite_eq_left hcond, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (ht x h).le]

private lemma hasDerivAt_log_ratio {a b da db : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (a + t * da) * Real.log ((a + t * da) / (b + t * db)))
      (da * Real.log (a / b) + da - a * (db / b)) 0 := by
  have hfa : HasDerivAt (fun t : ℝ ↦ a + t * da) da 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const da).const_add a
  have hfb : HasDerivAt (fun t : ℝ ↦ b + t * db) db 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const db).const_add b
  have ha0 : a + 0 * da ≠ 0 := by simpa using ha
  have hb0 : b + 0 * db ≠ 0 := by simpa using hb
  have hdiv : HasDerivAt (fun t : ℝ ↦ (a + t * da) / (b + t * db))
      ((da * b - a * db) / b ^ 2) 0 := by
    convert HasDerivAt.fun_div hfa hfb hb0 using 1
    simp
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((a + t * da) / (b + t * db)))
      (((da * b - a * db) / b ^ 2) / (a / b)) 0 := by
    convert hdiv.log (div_ne_zero ha0 hb0) using 1
    simp
  convert hfa.fun_mul hlog using 1
  simp only [zero_mul, add_zero]
  field_simp [ha, hb]
  ring

private lemma hasDerivAt_ibComp_perturbed [Fintype X] [Fintype H]
    (pXY : PMF (X × Y)) {q : DiscreteChannel X H} (hq : ∀ x h, 0 < (q x h).toReal)
    {η : X → H → ℝ} (hη : ∀ x, ∑ h : H, η x h = 0) :
    HasDerivAt (fun t ↦ channelMutualInfoNat (ibSourcePMF pXY) (ibPerturbedChannel q η t))
      (∑ x : X, ∑ h : H, (ibSourcePMF pXY x).toReal * η x h *
        Real.log ((q x h).toReal / (ibEncoderMarginal pXY q h).toReal)) 0 := by
  let dH : H → ℝ := fun h ↦ ∑ x : X, (ibSourcePMF pXY x).toReal * η x h
  have hdH_sum : ∑ h : H, dH h = 0 := by
    simp only [dH]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [← Finset.mul_sum, hη x, mul_zero]
  have hq_ne : ∀ x h, q x h ≠ 0 := fun x h ↦
    (toReal_ne_zero_of_ne_top_iter ((q x).apply_ne_top h)).1 (hq x h).ne'
  have hm_ne : ∀ h, (ibEncoderMarginal pXY q h).toReal ≠ 0 := fun h ↦
    (toReal_ne_zero_of_ne_top_iter ((ibEncoderMarginal pXY q).apply_ne_top h)).2
      (ibEncoderMarginal_ne_zero_of_full_support pXY hq_ne h)
  have heq : (fun t ↦ channelMutualInfoNat (ibSourcePMF pXY) (ibPerturbedChannel q η t)) =ᶠ[𝓝 0]
      fun t ↦ ∑ x : X, ∑ h : H, (ibSourcePMF pXY x).toReal * ((q x h).toReal + t * η x h) *
        Real.log (((q x h).toReal + t * η x h) /
          ((ibEncoderMarginal pXY q h).toReal + t * dH h)) := by
    filter_upwards [toReal_ibPerturbedChannel_eventuallyEq hq hη] with t ht
    rw [channelMutualInfoNat_def]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    have hm_t : (channelOutputPMF (ibSourcePMF pXY) (ibPerturbedChannel q η t) h).toReal =
        (ibEncoderMarginal pXY q h).toReal + t * dH h := by
      rw [toReal_channelOutputPMF_apply, toReal_ibEncoderMarginal_apply]
      simp_rw [ht, mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ t, mul_assoc,
        ← Finset.mul_sum]
      rfl
    rw [ht, hm_t]
  have hsum : HasDerivAt (fun t ↦ ∑ x : X, ∑ h : H, (ibSourcePMF pXY x).toReal *
      ((q x h).toReal + t * η x h) * Real.log (((q x h).toReal + t * η x h) /
        ((ibEncoderMarginal pXY q h).toReal + t * dH h)))
      (∑ x : X, ∑ h : H, ((ibSourcePMF pXY x).toReal * η x h *
        Real.log ((q x h).toReal / (ibEncoderMarginal pXY q h).toReal) +
        (ibSourcePMF pXY x).toReal * η x h -
        (ibSourcePMF pXY x).toReal * (q x h).toReal *
          (dH h / (ibEncoderMarginal pXY q h).toReal))) 0 := by
    refine HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.fun_sum fun h _ ↦ ?_
    have hd := (hasDerivAt_log_ratio (da := η x h) (db := dH h)
      (hq x h).ne' (hm_ne h)).const_mul (ibSourcePMF pXY x).toReal
    convert hd using 1
    · ext t; ring
    · ring
  have hval : ∑ x : X, ∑ h : H, ((ibSourcePMF pXY x).toReal * η x h *
      Real.log ((q x h).toReal / (ibEncoderMarginal pXY q h).toReal) +
      (ibSourcePMF pXY x).toReal * η x h -
      (ibSourcePMF pXY x).toReal * (q x h).toReal *
        (dH h / (ibEncoderMarginal pXY q h).toReal)) =
      ∑ x : X, ∑ h : H, (ibSourcePMF pXY x).toReal * η x h *
        Real.log ((q x h).toReal / (ibEncoderMarginal pXY q h).toReal) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ x : X, ∑ h : H, (ibSourcePMF pXY x).toReal * η x h = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by rw [← Finset.mul_sum, hη x, mul_zero]
    have h2 : ∑ x : X, ∑ h : H, (ibSourcePMF pXY x).toReal * (q x h).toReal *
        (dH h / (ibEncoderMarginal pXY q h).toReal) = 0 := by
      rw [Finset.sum_comm]
      have hterm : ∑ h : H, ∑ x : X, (ibSourcePMF pXY x).toReal * (q x h).toReal *
          (dH h / (ibEncoderMarginal pXY q h).toReal) = ∑ h : H, dH h :=
        Finset.sum_congr rfl fun h _ ↦ by
          rw [← Finset.sum_mul, ← toReal_ibEncoderMarginal_apply, mul_div_cancel₀ _ (hm_ne h)]
      rw [hterm, hdH_sum]
    rw [h1, h2, add_zero, sub_zero]
  exact (hval ▸ hsum).congr_of_eventuallyEq heq

private lemma hasDerivAt_ibRel_perturbed [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) {q : DiscreteChannel X H} (hq : ∀ x h, 0 < (q x h).toReal)
    {η : X → H → ℝ} (hη : ∀ x, ∑ h : H, η x h = 0) :
    HasDerivAt (fun t ↦ ibRelevanceMutualInfo pXY (ibPerturbedChannel q η t))
      (-∑ x : X, ∑ h : H, (ibSourcePMF pXY x).toReal * η x h *
        discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal)
          (fun y ↦ (ibDecoderChannel pXY q h y).toReal)) 0 := by
  let dH : H → ℝ := fun h ↦ ∑ x : X, (ibSourcePMF pXY x).toReal * η x h
  let dHY : H → Y → ℝ := fun h y ↦ ∑ x : X, (pXY (x, y)).toReal * η x h
  have hdH_sum : ∑ h : H, dH h = 0 := by
    simp only [dH]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [← Finset.mul_sum, hη x, mul_zero]
  have hdHY_sum : ∀ y : Y, ∑ h : H, dHY h y = 0 := fun y ↦ by
    simp only [dHY]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [← Finset.mul_sum, hη x, mul_zero]
  have hq_ne : ∀ x h, q x h ≠ 0 := fun x h ↦
    (toReal_ne_zero_of_ne_top_iter ((q x).apply_ne_top h)).1 (hq x h).ne'
  have hm_ne : ∀ h, (ibEncoderMarginal pXY q h).toReal ≠ 0 := fun h ↦
    (toReal_ne_zero_of_ne_top_iter ((ibEncoderMarginal pXY q).apply_ne_top h)).2
      (ibEncoderMarginal_ne_zero_of_full_support pXY hq_ne h)
  have heq : (fun t ↦ ibRelevanceMutualInfo pXY (ibPerturbedChannel q η t)) =ᶠ[𝓝 0]
      fun t ↦ ∑ h : H, ∑ y : Y, ((ibDecoderJoint pXY q (h, y)).toReal + t * dHY h y) *
        Real.log (((ibDecoderJoint pXY q (h, y)).toReal + t * dHY h y) /
          (((ibEncoderMarginal pXY q h).toReal + t * dH h) * (ibRelevancePMF pXY y).toReal)) := by
    filter_upwards [toReal_ibPerturbedChannel_eventuallyEq hq hη] with t ht
    rw [ibRelevanceMutualInfo_def]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hm_t : (ibEncoderMarginal pXY (ibPerturbedChannel q η t) h).toReal =
        (ibEncoderMarginal pXY q h).toReal + t * dH h := by
      rw [toReal_ibEncoderMarginal_apply, toReal_ibEncoderMarginal_apply]
      simp_rw [ht, mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ t, mul_assoc,
        ← Finset.mul_sum]
      rfl
    have hdj_t : (ibDecoderJoint pXY (ibPerturbedChannel q η t) (h, y)).toReal =
        (ibDecoderJoint pXY q (h, y)).toReal + t * dHY h y := by
      rw [toReal_ibDecoderJoint_apply, toReal_ibDecoderJoint_apply]
      simp_rw [ht, mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ t, mul_assoc,
        ← Finset.mul_sum]
      rfl
    rw [hm_t, hdj_t]
  let g' : H → Y → ℝ := fun h y ↦ if ibRelevancePMF pXY y = 0 then 0 else
    dHY h y * Real.log ((ibDecoderJoint pXY q (h, y)).toReal /
      ((ibEncoderMarginal pXY q h).toReal * (ibRelevancePMF pXY y).toReal)) + dHY h y -
    (ibDecoderChannel pXY q h y).toReal * dH h
  have hg : ∀ h y, HasDerivAt (fun t ↦ ((ibDecoderJoint pXY q (h, y)).toReal + t * dHY h y) *
      Real.log (((ibDecoderJoint pXY q (h, y)).toReal + t * dHY h y) /
        (((ibEncoderMarginal pXY q h).toReal + t * dH h) * (ibRelevancePMF pXY y).toReal)))
      (g' h y) 0 := fun h y ↦ by
    by_cases hy : ibRelevancePMF pXY y = 0
    · have hdj0 : (ibDecoderJoint pXY q (h, y)).toReal = 0 := by
        rw [toReal_ibDecoderJoint_apply]
        exact Finset.sum_eq_zero fun x _ ↦ by simp [pXY_eq_zero_of_rel_zero_iter hy x]
      have hdhy0 : dHY h y = 0 := Finset.sum_eq_zero fun x _ ↦ by
        simp [pXY_eq_zero_of_rel_zero_iter hy x]
      have hcon : (fun t : ℝ ↦ ((ibDecoderJoint pXY q (h, y)).toReal + t * dHY h y) *
          Real.log (((ibDecoderJoint pXY q (h, y)).toReal + t * dHY h y) /
            (((ibEncoderMarginal pXY q h).toReal + t * dH h) *
              (ibRelevancePMF pXY y).toReal))) = fun _ ↦ 0 := funext fun t ↦ by
        simp [hdj0, hdhy0]
      rw [hcon]; simpa [g', hy] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · have hdj_ne : (ibDecoderJoint pXY q (h, y)).toReal ≠ 0 :=
        (toReal_ne_zero_of_ne_top_iter ((ibDecoderJoint pXY q).apply_ne_top (h, y))).2
          (ibDecoderJoint_ne_zero_of_full_support pXY hq_ne h hy)
      have hy_ne : (ibRelevancePMF pXY y).toReal ≠ 0 :=
        (toReal_ne_zero_of_ne_top_iter ((ibRelevancePMF pXY).apply_ne_top y)).2 hy
      have hm_ne_prod : (ibEncoderMarginal pXY q h).toReal * (ibRelevancePMF pXY y).toReal ≠ 0 :=
        mul_ne_zero (hm_ne h) hy_ne
      have hd := hasDerivAt_log_ratio (a := (ibDecoderJoint pXY q (h, y)).toReal)
        (b := (ibEncoderMarginal pXY q h).toReal * (ibRelevancePMF pXY y).toReal)
        (da := dHY h y) (db := dH h * (ibRelevancePMF pXY y).toReal) hdj_ne hm_ne_prod
      have hm_not : ibEncoderMarginal pXY q h ≠ 0 :=
        ibEncoderMarginal_ne_zero_of_full_support pXY hq_ne h
      convert hd using 1
      · ext t; simp only [add_mul, mul_assoc]
      · simp only [g', hy, ↓reduceIte, toReal_ibDecoderChannel_apply_of_ne_zero pXY q hm_not y]
        field_simp [hm_ne h, hy_ne]
  have hsum : HasDerivAt (fun t ↦ ∑ h : H, ∑ y : Y,
      ((ibDecoderJoint pXY q (h, y)).toReal + t * dHY h y) *
        Real.log (((ibDecoderJoint pXY q (h, y)).toReal + t * dHY h y) /
          (((ibEncoderMarginal pXY q h).toReal + t * dH h) * (ibRelevancePMF pXY y).toReal)))
      (∑ h : H, ∑ y : Y, g' h y) 0 :=
    HasDerivAt.fun_sum fun h _ ↦ HasDerivAt.fun_sum fun y _ ↦ hg h y
  have hval : ∑ h : H, ∑ y : Y, g' h y = -∑ x : X, ∑ h : H,
      (ibSourcePMF pXY x).toReal * η x h *
        discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal)
          (fun y ↦ (ibDecoderChannel pXY q h y).toReal) := by
    have hsplit : ∑ h : H, ∑ y : Y, g' h y = ∑ h : H, ∑ y : Y, dHY h y *
        Real.log ((ibDecoderChannel pXY q h y).toReal / (ibRelevancePMF pXY y).toReal) := by
      have hterm_eq : ∀ h y, g' h y = dHY h y *
          Real.log ((ibDecoderChannel pXY q h y).toReal / (ibRelevancePMF pXY y).toReal) +
          dHY h y - (ibDecoderChannel pXY q h y).toReal * dH h := fun h y ↦ by
        by_cases hy : ibRelevancePMF pXY y = 0
        · have hdhy0 : dHY h y = 0 := Finset.sum_eq_zero fun x _ ↦ by
            simp [pXY_eq_zero_of_rel_zero_iter hy x]
          have hdc0 : (ibDecoderChannel pXY q h y).toReal = 0 := by
            rw [toReal_ibDecoderChannel_apply_of_ne_zero pXY q
              (ibEncoderMarginal_ne_zero_of_full_support pXY hq_ne h) y,
              toReal_ibDecoderJoint_apply]
            have h0 : ∑ x : X, (pXY (x, y)).toReal * (q x h).toReal = 0 :=
              Finset.sum_eq_zero fun x _ ↦ by simp [pXY_eq_zero_of_rel_zero_iter hy x]
            rw [h0, zero_div]
          simp [g', hy, hdhy0, hdc0]
        · have hm_not : ibEncoderMarginal pXY q h ≠ 0 :=
            ibEncoderMarginal_ne_zero_of_full_support pXY hq_ne h
          simp only [g', hy, ↓reduceIte,
            toReal_ibDecoderChannel_apply_of_ne_zero pXY q hm_not y, div_div]
      simp_rw [hterm_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ h : H, ∑ y : Y, dHY h y = 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun y _ ↦ hdHY_sum y
      have h2 : ∑ h : H, ∑ y : Y, (ibDecoderChannel pXY q h y).toReal * dH h = 0 := by
        rw [Finset.sum_congr rfl fun h _ ↦ by
          rw [← Finset.sum_mul, (ibDecoderChannel pXY q h).sum_toReal_eq_one, one_mul]]
        exact hdH_sum
      rw [h1, h2, add_zero, sub_zero]
    rw [hsplit]
    have hexpand : ∑ h : H, ∑ y : Y, dHY h y *
        Real.log ((ibDecoderChannel pXY q h y).toReal / (ibRelevancePMF pXY y).toReal) =
        ∑ x : X, ∑ h : H, ∑ y : Y, (pXY (x, y)).toReal * η x h *
          Real.log ((ibDecoderChannel pXY q h y).toReal / (ibRelevancePMF pXY y).toReal) := by
      simp only [dHY, Finset.sum_mul]
      rw [sum_comm_3]
    rw [hexpand, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : ibSourcePMF pXY x = 0
    · have lhs0 : ∑ h : H, ∑ y : Y, (pXY (x, y)).toReal * η x h *
          Real.log ((ibDecoderChannel pXY q h y).toReal / (ibRelevancePMF pXY y).toReal) = 0 :=
        Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun y _ ↦ by
          simp [pXY_eq_zero_of_source_zero_iter hx y]
      have rhs0 : -∑ h : H, (ibSourcePMF pXY x).toReal * η x h *
          discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal)
            (fun y ↦ (ibDecoderChannel pXY q h y).toReal) = 0 := by
        simp [hx]
      rw [lhs0, rhs0]
    · let cX : ℝ := ∑ y : Y, (ibRelevanceChannel pXY x y).toReal *
          Real.log ((ibRelevanceChannel pXY x y).toReal / (ibRelevancePMF pXY y).toReal)
      have hinner : ∀ h : H, ∑ y : Y, (pXY (x, y)).toReal * η x h *
          Real.log ((ibDecoderChannel pXY q h y).toReal / (ibRelevancePMF pXY y).toReal) =
          (ibSourcePMF pXY x).toReal * η x h * (cX -
            discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal)
              (fun y ↦ (ibDecoderChannel pXY q h y).toReal)) := fun h ↦ by
        rw [discreteKLDiv_eq_sum, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hxy : pXY (x, y) = 0
        · have hrc0 : (ibRelevanceChannel pXY x y).toReal = 0 := by
            rw [toReal_ibRelevanceChannel_apply_of_ne_zero pXY hx y, hxy, ENNReal.toReal_zero,
              zero_div]
          simp [hxy, hrc0]
        · have hy : ibRelevancePMF pXY y ≠ 0 := fun hy0 ↦ hxy (pXY_eq_zero_of_rel_zero_iter hy0 x)
          have hrc_ne : (ibRelevanceChannel pXY x y).toReal ≠ 0 := by
            rw [toReal_ibRelevanceChannel_apply_of_ne_zero pXY hx y]
            exact div_ne_zero ((toReal_ne_zero_of_ne_top_iter (pXY.apply_ne_top (x, y))).2 hxy)
              ((toReal_ne_zero_of_ne_top_iter ((ibSourcePMF pXY).apply_ne_top x)).2 hx)
          have hdc_ne : (ibDecoderChannel pXY q h y).toReal ≠ 0 :=
            (toReal_ne_zero_of_ne_top_iter ((ibDecoderChannel pXY q h).apply_ne_top y)).2
              (ibDecoderChannel_ne_zero_of_full_support pXY hq_ne h hy)
          have hy_ne : (ibRelevancePMF pXY y).toReal ≠ 0 :=
            (toReal_ne_zero_of_ne_top_iter ((ibRelevancePMF pXY).apply_ne_top y)).2 hy
          have hlog : Real.log ((ibDecoderChannel pXY q h y).toReal /
                (ibRelevancePMF pXY y).toReal) =
              Real.log ((ibRelevanceChannel pXY x y).toReal / (ibRelevancePMF pXY y).toReal) -
                Real.log ((ibRelevanceChannel pXY x y).toReal /
                  (ibDecoderChannel pXY q h y).toReal) := by
            rw [Real.log_div hdc_ne hy_ne, Real.log_div hrc_ne hy_ne, Real.log_div hrc_ne hdc_ne]
            ring
          rw [← mul_toReal_ibRelevanceChannel_apply pXY x y, hlog]; ring
      simp_rw [hinner, mul_sub, Finset.sum_sub_distrib]
      have hc0 : ∑ h : H, (ibSourcePMF pXY x).toReal * η x h * cX = 0 := by
        have : ∑ h : H, (ibSourcePMF pXY x).toReal * η x h * cX =
            (ibSourcePMF pXY x).toReal * cX * ∑ h : H, η x h := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ ↦ by ring
        rw [this, hη x, mul_zero]
      rw [hc0, zero_sub]
  exact (hval ▸ hsum).congr_of_eventuallyEq heq

/-- **Exact Tishby–Pereira–Bialek first variation**: for a strictly positive encoder `q` and a
zero-row-sum perturbation `η`, the directional derivative of
$t \mapsto \mathcal{L}_{\mathrm{IB}}(p_{XY}, \beta, q_t)$ at $t = 0$ equals
$\sum_{x, h} p_X(x)\, \eta(x, h)\, \bigl(\log(q(h \mid x) / p_H(h)) +
\beta\, D_{\mathrm{KL}}(p_{Y \mid X}(\cdot \mid x) \Vert p_q(\cdot \mid h))\bigr)$. -/
theorem hasDerivAt_ibLagrangian_ibPerturbedChannel [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) {q : DiscreteChannel X H} (hq : ∀ x h, 0 < (q x h).toReal)
    {η : X → H → ℝ} (hη : ∀ x, ∑ h : H, η x h = 0) :
    HasDerivAt (fun t ↦ ibLagrangian pXY β (ibPerturbedChannel q η t))
      (∑ x : X, ∑ h : H, (ibSourcePMF pXY x).toReal * η x h *
        (Real.log ((q x h).toReal / (ibEncoderMarginal pXY q h).toReal) +
          β * discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal)
            (fun y ↦ (ibDecoderChannel pXY q h y).toReal))) 0 := by
  have hL : (fun t ↦ ibLagrangian pXY β (ibPerturbedChannel q η t)) =
      fun t ↦ channelMutualInfoNat (ibSourcePMF pXY) (ibPerturbedChannel q η t) -
        β * ibRelevanceMutualInfo pXY (ibPerturbedChannel q η t) := by
    ext t; exact ibLagrangian_def pXY β _
  rw [hL]
  have hd := (hasDerivAt_ibComp_perturbed pXY hq hη).sub
    ((hasDerivAt_ibRel_perturbed pXY hq hη).const_mul β)
  convert hd using 1
  simp only [mul_add, mul_neg, sub_neg_eq_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_)
  ring

/-- **Tishby–Pereira–Bialek Gibbs stationarity theorem**: a strictly positive encoder `q` is
first-order stationary for `ibLagrangian pXY β` along all zero-row-sum perturbations iff on every
supported input `x` (`ibSourcePMF pXY x ≠ 0`), `q` satisfies the self-consistent Gibbs equation
$q(h \mid x) = p_H(h) \exp\bigl(-\beta\, D_{\mathrm{KL}}(p_{Y\mid X}(\cdot \mid x) \Vert
p_q(\cdot \mid h))\bigr) / Z_\beta(p_{XY}, q, x)$. -/
theorem ibLagrangian_stationary_iff_gibbs [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (q : DiscreteChannel X H) (hq : ∀ x h, 0 < (q x h).toReal) :
    (∀ η : X → H → ℝ, (∀ x, ∑ h : H, η x h = 0) →
      HasDerivAt (fun t ↦ ibLagrangian pXY β (ibPerturbedChannel q η t)) 0 0) ↔
    ∀ x, ibSourcePMF pXY x ≠ 0 → ∀ h,
      (q x h).toReal = (ibEncoderMarginal pXY q h).toReal *
        Real.exp (-β * discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal)
          (fun y ↦ (ibDecoderChannel pXY q h y).toReal)) / ibPartitionFn pXY β q x := by
  classical
  let A : X → H → ℝ := fun x h ↦
    Real.log ((q x h).toReal / (ibEncoderMarginal pXY q h).toReal) +
      β * discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal)
        (fun y ↦ (ibDecoderChannel pXY q h y).toReal)
  have hq_ne : ∀ x h, q x h ≠ 0 := fun x h ↦
    (toReal_ne_zero_of_ne_top_iter ((q x).apply_ne_top h)).1 (hq x h).ne'
  have hm_pos : ∀ h, 0 < (ibEncoderMarginal pXY q h).toReal := fun h ↦
    ENNReal.toReal_pos (ibEncoderMarginal_ne_zero_of_full_support pXY hq_ne h)
      ((ibEncoderMarginal pXY q).apply_ne_top h)
  refine ⟨fun hstat x hx h ↦ ?_, fun hgibbs η hη ↦ ?_⟩
  · have hconst : ∀ h₁ h₂ : H, A x h₁ = A x h₂ := fun h₁ h₂ ↦ by
      let η : X → H → ℝ := fun x' h' ↦
        if x' = x then (if h' = h₁ then 1 else 0) - (if h' = h₂ then 1 else 0) else 0
      have hη : ∀ x', ∑ h' : H, η x' h' = 0 := fun x' ↦ by
        by_cases hx' : x' = x
        · simp [η, hx', Finset.sum_sub_distrib]
        · simp [η, hx']
      have hd0 := (hstat η hη).unique (hasDerivAt_ibLagrangian_ibPerturbedChannel pXY β hq hη)
      have hsum : ∑ x' : X, ∑ h' : H, (ibSourcePMF pXY x').toReal * η x' h' * A x' h' =
          (ibSourcePMF pXY x).toReal * (A x h₁ - A x h₂) := by
        rw [Finset.sum_eq_single x]
        · simp only [η, ↓reduceIte, sub_mul, mul_sub, mul_ite, mul_one, mul_zero, ite_mul,
            zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        · intro x' _ hx'; simp [η, hx']
        · intro hmem; exact absurd (Finset.mem_univ x) hmem
      have hpx_ne : (ibSourcePMF pXY x).toReal ≠ 0 :=
        (toReal_ne_zero_of_ne_top_iter ((ibSourcePMF pXY).apply_ne_top x)).2 hx
      have hdiff0 : (ibSourcePMF pXY x).toReal * (A x h₁ - A x h₂) = 0 :=
        hsum.symm.trans hd0.symm
      exact sub_eq_zero.mp ((mul_eq_zero.1 hdiff0).resolve_left hpx_ne)
    have hq_exp : ∀ h' : H, (q x h').toReal = (ibEncoderMarginal pXY q h').toReal *
        Real.exp (A x h) * Real.exp (-β * discreteKLDiv
          (fun y ↦ (ibRelevanceChannel pXY x y).toReal)
          (fun y ↦ (ibDecoderChannel pXY q h' y).toReal)) := fun h' ↦ by
      have hexpA : Real.exp (A x h') = (q x h').toReal / (ibEncoderMarginal pXY q h').toReal *
          Real.exp (β * discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal)
            (fun y ↦ (ibDecoderChannel pXY q h' y).toReal)) := by
        simp only [A, Real.exp_add, Real.exp_log (div_pos (hq x h') (hm_pos h'))]
      rw [← hconst h' h, hexpA, mul_assoc, mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel,
        Real.exp_zero, mul_one]
      exact (mul_div_cancel₀ _ (hm_pos h').ne').symm
    have hZ_eq : Real.exp (A x h) * ibPartitionFn pXY β q x = 1 := by
      calc Real.exp (A x h) * ibPartitionFn pXY β q x
          = ∑ h' : H, (ibEncoderMarginal pXY q h').toReal * Real.exp (A x h) *
              Real.exp (-β * discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal)
                (fun y ↦ (ibDecoderChannel pXY q h' y).toReal)) := by
              rw [ibPartitionFn_def, Finset.mul_sum]
              exact Finset.sum_congr rfl fun h' _ ↦ by ring
        _ = ∑ h' : H, (q x h').toReal := Finset.sum_congr rfl fun h' _ ↦ (hq_exp h').symm
        _ = 1 := (q x).sum_toReal_eq_one
    have hexp_inv : Real.exp (A x h) = (ibPartitionFn pXY β q x)⁻¹ :=
      eq_inv_of_mul_eq_one_left (mul_comm (Real.exp (A x h)) _ ▸ hZ_eq)
    rw [hq_exp h, hexp_inv, div_eq_mul_inv]; ring
  · have hd := hasDerivAt_ibLagrangian_ibPerturbedChannel pXY β hq hη
    have hzero : ∑ x : X, ∑ h : H, (ibSourcePMF pXY x).toReal * η x h * A x h = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : ibSourcePMF pXY x = 0
      · simp [hx]
      · have hA : ∀ h : H, A x h = -Real.log (ibPartitionFn pXY β q x) := fun h ↦ by
          have hrat : (q x h).toReal / (ibEncoderMarginal pXY q h).toReal =
              Real.exp (-β * discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal)
                (fun y ↦ (ibDecoderChannel pXY q h y).toReal)) / ibPartitionFn pXY β q x := by
            rw [hgibbs x hx h, div_div, mul_comm (ibPartitionFn pXY β q x),
              mul_div_mul_left _ _ (hm_pos h).ne']
          simp only [A, hrat, Real.log_div (Real.exp_pos _).ne' (ibPartitionFn_ne_zero pXY β q x),
            Real.log_exp]
          ring
        simp_rw [hA]
        rw [← Finset.sum_mul, ← Finset.mul_sum, hη x, mul_zero, zero_mul]
    exact hzero ▸ hd

end IBStationarity

/-! ### 2. Three-Variable IB Blahut–Arimoto Alternating Minimization -/

section IBBlahutArimoto

variable {X Y H : Type*}

/-- Three-variable IB Blahut–Arimoto variational functional
$\mathcal{F}_{\mathrm{IB}}(p_{XY}, \beta, q, r, s) = \sum_{x, h} p_X(x) q(h \mid x)
\log\frac{q(h \mid x)}{r(h)} + \beta \sum_{x, h, y} p_{XY}(x, y) q(h \mid x)
\log\frac{p_{Y\mid X}(y \mid x)}{s(h)(y)} - \beta\, I_{\mathrm{nat}}(X; Y)$. -/
@[expose] def ibVariationalObj [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (q : DiscreteChannel X H)
    (r : PMF H) (s : DiscreteChannel H Y) : ℝ :=
  (∑ x : X, ∑ h : H,
    (ibSourcePMF pXY x).toReal * (q x h).toReal * Real.log ((q x h).toReal / (r h).toReal)) +
  β * (∑ x : X, ∑ h : H, ∑ y : Y, (pXY (x, y)).toReal * (q x h).toReal *
    Real.log ((ibRelevanceChannel pXY x y).toReal / (s h y).toReal)) -
  β * channelMutualInfoNat (ibSourcePMF pXY) (ibRelevanceChannel pXY)

/-- Definitional unfolding of `ibVariationalObj`. -/
lemma ibVariationalObj_def [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (q : DiscreteChannel X H)
    (r : PMF H) (s : DiscreteChannel H Y) :
    ibVariationalObj pXY β q r s =
      (∑ x : X, ∑ h : H, (ibSourcePMF pXY x).toReal * (q x h).toReal *
        Real.log ((q x h).toReal / (r h).toReal)) +
      β * (∑ x : X, ∑ h : H, ∑ y : Y, (pXY (x, y)).toReal * (q x h).toReal *
        Real.log ((ibRelevanceChannel pXY x y).toReal / (s h y).toReal)) -
      β * channelMutualInfoNat (ibSourcePMF pXY) (ibRelevanceChannel pXY) := rfl

/-- Conditional KL divergence form of `ibVariationalObj`. -/
theorem ibVariationalObj_eq_sum_discreteKLDiv [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (q : DiscreteChannel X H)
    (r : PMF H) (s : DiscreteChannel H Y) :
    ibVariationalObj pXY β q r s =
      (∑ x : X, (ibSourcePMF pXY x).toReal *
        discreteKLDiv (fun h ↦ (q x h).toReal) (fun h ↦ (r h).toReal)) +
      β * (∑ x : X, ∑ h : H, (ibSourcePMF pXY x).toReal * (q x h).toReal *
        discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal) (fun y ↦ (s h y).toReal)) -
      β * channelMutualInfoNat (ibSourcePMF pXY) (ibRelevanceChannel pXY) := by
  rw [ibVariationalObj_def]
  have h1 : ∑ x : X, ∑ h : H, (ibSourcePMF pXY x).toReal * (q x h).toReal *
      Real.log ((q x h).toReal / (r h).toReal) = ∑ x : X, (ibSourcePMF pXY x).toReal *
        discreteKLDiv (fun h ↦ (q x h).toReal) (fun h ↦ (r h).toReal) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [discreteKLDiv_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ ↦ by ring
  have h2 : ∑ x : X, ∑ h : H, ∑ y : Y, (pXY (x, y)).toReal * (q x h).toReal *
      Real.log ((ibRelevanceChannel pXY x y).toReal / (s h y).toReal) =
      ∑ x : X, ∑ h : H, (ibSourcePMF pXY x).toReal * (q x h).toReal *
        discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal) (fun y ↦ (s h y).toReal) :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun h _ ↦ by
      rw [discreteKLDiv_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by
        rw [← mul_toReal_ibRelevanceChannel_apply pXY x y]; ring
  rw [h1, h2]

/-- **IB marginal and decoder optimality identity**: whenever `r` dominates
`ibEncoderMarginal pXY q` and `s` dominates `ibDecoderChannel pXY q` on `ibDecoderJoint pXY q`,
$\mathcal{F}_{\mathrm{IB}}(p_{XY}, \beta, q, r, s) - \mathcal{L}_{\mathrm{IB}}(p_{XY}, \beta,
q) = D_{\mathrm{KL}}(p_H \Vert r) + \beta \sum_h p_H(h)\, D_{\mathrm{KL}}(p_q(\cdot \mid h)
\Vert s(\cdot \mid h))$. -/
theorem ibVariationalObj_sub_ibLagrangian_eq [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (q : DiscreteChannel X H) (r : PMF H) (s : DiscreteChannel H Y)
    (hr : ∀ h, ibEncoderMarginal pXY q h ≠ 0 → r h ≠ 0)
    (hs : ∀ h y, ibDecoderJoint pXY q (h, y) ≠ 0 → s h y ≠ 0) :
    ibVariationalObj pXY β q r s - ibLagrangian pXY β q =
      discreteKLDiv (fun h ↦ (ibEncoderMarginal pXY q h).toReal) (fun h ↦ (r h).toReal) +
      β * ∑ h : H, (ibEncoderMarginal pXY q h).toReal *
        discreteKLDiv (fun y ↦ (ibDecoderChannel pXY q h y).toReal) (fun y ↦ (s h y).toReal) := by
  rw [ibVariationalObj_def, ibLagrangian_def, ibRelevanceMutualInfo_def]
  have ht1 : (∑ x : X, ∑ h : H, (ibSourcePMF pXY x).toReal * (q x h).toReal *
        Real.log ((q x h).toReal / (r h).toReal)) -
      channelMutualInfoNat (ibSourcePMF pXY) q =
      discreteKLDiv (fun h ↦ (ibEncoderMarginal pXY q h).toReal) (fun h ↦ (r h).toReal) := by
    rw [channelMutualInfoNat_def, ← ibEncoderMarginal_def, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm, discreteKLDiv_eq_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hinner : ∀ x : X, (ibSourcePMF pXY x).toReal * (q x h).toReal *
        Real.log ((q x h).toReal / (r h).toReal) -
        (ibSourcePMF pXY x).toReal * (q x h).toReal *
          Real.log ((q x h).toReal / (ibEncoderMarginal pXY q h).toReal) =
        (ibSourcePMF pXY x).toReal * (q x h).toReal *
          Real.log ((ibEncoderMarginal pXY q h).toReal / (r h).toReal) := fun x ↦ by
      by_cases hxq : (ibSourcePMF pXY x).toReal * (q x h).toReal = 0
      · simp [hxq]
      · have hpx : ibSourcePMF pXY x ≠ 0 :=
          (toReal_ne_zero_of_ne_top_iter ((ibSourcePMF pXY).apply_ne_top x)).1
            (left_ne_zero_of_mul hxq)
        have hqh : q x h ≠ 0 :=
          (toReal_ne_zero_of_ne_top_iter ((q x).apply_ne_top h)).1 (right_ne_zero_of_mul hxq)
        have hm0 : ibEncoderMarginal pXY q h ≠ 0 := by
          rw [ibEncoderMarginal_def, channelOutputPMF_def, PMF.bind_apply, ne_eq, tsum_eq_zero_iff]
          push Not; exact ⟨x, mul_ne_zero hpx hqh⟩
        have hq_ne : (q x h).toReal ≠ 0 := right_ne_zero_of_mul hxq
        have hm_ne : (ibEncoderMarginal pXY q h).toReal ≠ 0 :=
          (toReal_ne_zero_of_ne_top_iter ((ibEncoderMarginal pXY q).apply_ne_top h)).2 hm0
        have hr_ne : (r h).toReal ≠ 0 :=
          (toReal_ne_zero_of_ne_top_iter (r.apply_ne_top h)).2 (hr h hm0)
        rw [← mul_sub, Real.log_div hq_ne hr_ne, Real.log_div hq_ne hm_ne,
          Real.log_div hm_ne hr_ne]
        ring
    simp_rw [hinner, ← Finset.sum_mul, ← toReal_ibEncoderMarginal_apply]
  have ht2 : (∑ x : X, ∑ h : H, ∑ y : Y, (pXY (x, y)).toReal * (q x h).toReal *
        Real.log ((ibRelevanceChannel pXY x y).toReal / (s h y).toReal)) -
      channelMutualInfoNat (ibSourcePMF pXY) (ibRelevanceChannel pXY) =
      ∑ h : H, ∑ y : Y, (ibDecoderJoint pXY q (h, y)).toReal *
        Real.log ((ibRelevancePMF pXY y).toReal / (s h y).toReal) := by
    rw [channelMutualInfoNat_def, channelOutputPMF_ibRelevanceChannel]
    have hmi_exp : ∑ x : X, ∑ y : Y, (ibSourcePMF pXY x).toReal *
        (ibRelevanceChannel pXY x y).toReal *
          Real.log ((ibRelevanceChannel pXY x y).toReal / (ibRelevancePMF pXY y).toReal) =
        ∑ x : X, ∑ h : H, ∑ y : Y, (pXY (x, y)).toReal * (q x h).toReal *
          Real.log ((ibRelevanceChannel pXY x y).toReal / (ibRelevancePMF pXY y).toReal) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [mul_toReal_ibRelevanceChannel_apply, ← Finset.sum_mul, ← Finset.mul_sum,
        (q x).sum_toReal_eq_one, mul_one]
    rw [hmi_exp, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [← sum_comm_3]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [toReal_ibDecoderJoint_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxy : pXY (x, y) = 0
    · simp [hxy]
    · by_cases hqh : q x h = 0
      · simp [hqh]
      · have hx : ibSourcePMF pXY x ≠ 0 := fun hx0 ↦ hxy (pXY_eq_zero_of_source_zero_iter hx0 y)
        have hy : ibRelevancePMF pXY y ≠ 0 := fun hy0 ↦ hxy (pXY_eq_zero_of_rel_zero_iter hy0 x)
        have hdj : ibDecoderJoint pXY q (h, y) ≠ 0 := by
          have hm : ibJointPMF pXY q (h, x, y) ≠ 0 := by
            rw [ibJointPMF_apply]; exact mul_ne_zero hxy hqh
          rw [← PMF.mem_support_iff, ibDecoderJoint_def, PMF.mem_support_map_iff]
          exact ⟨(h, x, y), (PMF.mem_support_iff _ _).2 hm, rfl⟩
        have hrc_ne : (ibRelevanceChannel pXY x y).toReal ≠ 0 := by
          rw [toReal_ibRelevanceChannel_apply_of_ne_zero pXY hx y]
          exact div_ne_zero ((toReal_ne_zero_of_ne_top_iter (pXY.apply_ne_top (x, y))).2 hxy)
            ((toReal_ne_zero_of_ne_top_iter ((ibSourcePMF pXY).apply_ne_top x)).2 hx)
        have hy_ne : (ibRelevancePMF pXY y).toReal ≠ 0 :=
          (toReal_ne_zero_of_ne_top_iter ((ibRelevancePMF pXY).apply_ne_top y)).2 hy
        have hs_ne : (s h y).toReal ≠ 0 :=
          (toReal_ne_zero_of_ne_top_iter ((s h).apply_ne_top y)).2 (hs h y hdj)
        rw [← mul_sub, Real.log_div hrc_ne hs_ne, Real.log_div hrc_ne hy_ne,
          Real.log_div hy_ne hs_ne]
        ring
  have ht3 : (∑ h : H, ∑ y : Y, (ibDecoderJoint pXY q (h, y)).toReal *
        Real.log ((ibRelevancePMF pXY y).toReal / (s h y).toReal)) +
      (∑ h : H, ∑ y : Y, (ibDecoderJoint pXY q (h, y)).toReal *
        Real.log ((ibDecoderJoint pXY q (h, y)).toReal /
          ((ibEncoderMarginal pXY q h).toReal * (ibRelevancePMF pXY y).toReal))) =
      ∑ h : H, (ibEncoderMarginal pXY q h).toReal *
        discreteKLDiv (fun y ↦ (ibDecoderChannel pXY q h y).toReal) (fun y ↦ (s h y).toReal) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Finset.sum_add_distrib, discreteKLDiv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hm : ibEncoderMarginal pXY q h = 0
    · simp [hm, decoderJoint_eq_zero_of_marginal_zero_iter hm y]
    · by_cases hdj : ibDecoderJoint pXY q (h, y) = 0
      · have hdc0 : (ibDecoderChannel pXY q h y).toReal = 0 := by
          rw [toReal_ibDecoderChannel_apply_of_ne_zero pXY q hm y, hdj, ENNReal.toReal_zero,
            zero_div]
        simp [hdj, hdc0]
      · have hy_ne : (ibRelevancePMF pXY y).toReal ≠ 0 :=
          (toReal_ne_zero_of_ne_top_iter ((ibRelevancePMF pXY).apply_ne_top y)).2 fun hy0 ↦ by
            apply hdj
            apply eq_zero_of_toReal_eq_zero_iter ((ibDecoderJoint pXY q).apply_ne_top (h, y))
            rw [toReal_ibDecoderJoint_apply]
            exact Finset.sum_eq_zero fun x _ ↦ by simp [pXY_eq_zero_of_rel_zero_iter hy0 x]
        have hs_ne : (s h y).toReal ≠ 0 :=
          (toReal_ne_zero_of_ne_top_iter ((s h).apply_ne_top y)).2 (hs h y hdj)
        have hdc_ne : (ibDecoderChannel pXY q h y).toReal ≠ 0 := by
          rw [toReal_ibDecoderChannel_apply_of_ne_zero pXY q hm y]
          exact div_ne_zero
            ((toReal_ne_zero_of_ne_top_iter ((ibDecoderJoint pXY q).apply_ne_top (h, y))).2 hdj)
            ((toReal_ne_zero_of_ne_top_iter ((ibEncoderMarginal pXY q).apply_ne_top h)).2 hm)
        rw [← mul_toReal_ibDecoderChannel_apply pXY q h y, mul_div_mul_left _ _
          ((toReal_ne_zero_of_ne_top_iter ((ibEncoderMarginal pXY q).apply_ne_top h)).2 hm),
          ← mul_add, Real.log_div hy_ne hs_ne, Real.log_div hdc_ne hy_ne,
          Real.log_div hdc_ne hs_ne]
        ring
  linear_combination ht1 + β * ht2 + β * ht3

/-- Evaluating `ibVariationalObj` at the induced marginal and decoder recovers `ibLagrangian`. -/
@[simp]
theorem ibVariationalObj_self_eq_ibLagrangian [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (q : DiscreteChannel X H) :
    ibVariationalObj pXY β q (ibEncoderMarginal pXY q) (ibDecoderChannel pXY q) =
      ibLagrangian pXY β q := by
  have hdiff := ibVariationalObj_sub_ibLagrangian_eq pXY β q (ibEncoderMarginal pXY q)
    (ibDecoderChannel pXY q) (fun _ ↦ id) fun h y hdj ↦ by
      have hm : ibEncoderMarginal pXY q h ≠ 0 := fun hm0 ↦
        hdj (decoderJoint_eq_zero_of_marginal_zero_iter hm0 y)
      rw [← toReal_ne_zero_of_ne_top_iter ((ibDecoderChannel pXY q h).apply_ne_top y),
        toReal_ibDecoderChannel_apply_of_ne_zero pXY q hm y]
      exact div_ne_zero
        ((toReal_ne_zero_of_ne_top_iter ((ibDecoderJoint pXY q).apply_ne_top (h, y))).2 hdj)
        ((toReal_ne_zero_of_ne_top_iter ((ibEncoderMarginal pXY q).apply_ne_top h)).2 hm)
  simp only [discreteKLDiv_self, mul_zero, Finset.sum_const_zero, add_zero] at hdiff
  linarith

/-- Gibbs tilted encoder update
$q'(h \mid x) \propto r(h) \exp\bigl(-\beta\, D_{\mathrm{KL}}(p_{Y\mid X}(\cdot \mid x) \Vert
s(\cdot \mid h))\bigr)$ for the three-variable IB Blahut–Arimoto alternating iteration. -/
@[expose] noncomputable def ibEncoderStep [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (r : PMF H) (s : DiscreteChannel H Y) : DiscreteChannel X H :=
  baChannelStep (fun x h ↦
    discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal) (fun y ↦ (s h y).toReal)) β r

/-- Definitional unfolding of `ibEncoderStep`. -/
lemma ibEncoderStep_def [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (r : PMF H) (s : DiscreteChannel H Y) :
    ibEncoderStep pXY β r s = baChannelStep (fun x h ↦
      discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal) (fun y ↦ (s h y).toReal))
      β r := rfl

/-- Real-valued pointwise transition probability of `ibEncoderStep`. -/
@[simp, grind =]
theorem toReal_ibEncoderStep_apply [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (r : PMF H) (s : DiscreteChannel H Y) (x : X) (h : H) :
    (ibEncoderStep pXY β r s x h).toReal = (r h).toReal * Real.exp (-β *
      discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal) (fun y ↦ (s h y).toReal)) /
      baPartitionFn (fun x' h' ↦
        discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x' y).toReal) (fun y ↦ (s h' y).toReal))
        β r x :=
  toReal_baChannelStep_apply _ β r x h

/-- Each conditional row of `ibEncoderStep` has the exact same support as `r`. -/
@[simp]
theorem support_ibEncoderStep_eq_support [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (r : PMF H) (s : DiscreteChannel H Y) (x : X) :
    (ibEncoderStep pXY β r s x).support = r.support :=
  support_baChannelStep_eq_support _ β r x

/-- **Csiszár–Tusnády IB encoder minimization identity**: whenever `r` dominates `q` on
`ibSourcePMF pXY`,
$\mathcal{F}_{\mathrm{IB}}(p_{XY}, \beta, q, r, s) - \mathcal{F}_{\mathrm{IB}}(p_{XY}, \beta,
q', r, s) = \sum_x p_X(x)\, D_{\mathrm{KL}}(q(\cdot \mid x) \Vert q'(\cdot \mid x))$ where
$q' = \mathrm{ibEncoderStep}(p_{XY}, \beta, r, s)$. -/
theorem ibVariationalObj_sub_encoderStep_eq [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (q : DiscreteChannel X H) (r : PMF H) (s : DiscreteChannel H Y)
    (hsupp : ∀ x h, ibSourcePMF pXY x ≠ 0 → q x h ≠ 0 → r h ≠ 0) :
    ibVariationalObj pXY β q r s - ibVariationalObj pXY β (ibEncoderStep pXY β r s) r s =
      ∑ x : X, (ibSourcePMF pXY x).toReal *
        discreteKLDiv (fun h ↦ (q x h).toReal)
          (fun h ↦ (ibEncoderStep pXY β r s x h).toReal) := by
  let d : X → H → ℝ := fun x h ↦
    discreteKLDiv (fun y ↦ (ibRelevanceChannel pXY x y).toReal) (fun y ↦ (s h y).toReal)
  have hba : ∀ q' : DiscreteChannel X H, ibVariationalObj pXY β q' r s =
      baObjective (ibSourcePMF pXY) d β q' r -
        β * channelMutualInfoNat (ibSourcePMF pXY) (ibRelevanceChannel pXY) := fun q' ↦ by
    rw [ibVariationalObj_eq_sum_discreteKLDiv, baObjective_eq_sum_discreteKLDiv,
      expectedDistortion_def]
  rw [hba q, hba (ibEncoderStep pXY β r s), sub_sub_sub_cancel_right, ibEncoderStep_def]
  exact baObjective_sub_baObjective_baChannelStep_eq_sum_discreteKLDiv (ibSourcePMF pXY) d β q r
    hsupp

/-- Three-variable IB Blahut–Arimoto alternating sequence starting from `q₀`:
$q_{k+1} = \mathrm{ibEncoderStep}(p_{XY}, \beta, p_{H,k}, p_{q_k})$. -/
@[expose] noncomputable def ibBlahutArimotoIter [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (q₀ : DiscreteChannel X H) : ℕ → DiscreteChannel X H
  | 0 => q₀
  | k + 1 =>
      let qk := ibBlahutArimotoIter pXY β q₀ k
      ibEncoderStep pXY β (ibEncoderMarginal pXY qk) (ibDecoderChannel pXY qk)

/-- Initial encoder of `ibBlahutArimotoIter` is `q₀`. -/
@[simp]
theorem ibBlahutArimotoIter_zero [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (q₀ : DiscreteChannel X H) :
    ibBlahutArimotoIter pXY β q₀ 0 = q₀ := rfl

/-- Recursive step of `ibBlahutArimotoIter` at `k + 1`. -/
@[simp]
theorem ibBlahutArimotoIter_succ [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) (q₀ : DiscreteChannel X H) (k : ℕ) :
    ibBlahutArimotoIter pXY β q₀ (k + 1) =
      let qk := ibBlahutArimotoIter pXY β q₀ k
      ibEncoderStep pXY β (ibEncoderMarginal pXY qk) (ibDecoderChannel pXY qk) := rfl

/-- **Exact single-step IB Lagrangian gap identity**: for a full-support encoder `q` and its
single IB Blahut–Arimoto update $q' = \mathrm{ibEncoderStep}(p_{XY}, \beta, p_H, p_q)$,
$\mathcal{L}_{\mathrm{IB}}(p_{XY}, \beta, q) - \mathcal{L}_{\mathrm{IB}}(p_{XY}, \beta, q')$
equals the sum of three KL divergences. -/
theorem ibLagrangian_sub_encoderStep_eq [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (β : ℝ) {q : DiscreteChannel X H} (hq : ∀ x h, q x h ≠ 0) :
    let q' := ibEncoderStep pXY β (ibEncoderMarginal pXY q) (ibDecoderChannel pXY q)
    ibLagrangian pXY β q - ibLagrangian pXY β q' =
      (∑ x : X, (ibSourcePMF pXY x).toReal *
        discreteKLDiv (fun h ↦ (q x h).toReal) (fun h ↦ (q' x h).toReal)) +
      discreteKLDiv (fun h ↦ (ibEncoderMarginal pXY q' h).toReal)
        (fun h ↦ (ibEncoderMarginal pXY q h).toReal) +
      β * ∑ h : H, (ibEncoderMarginal pXY q' h).toReal *
        discreteKLDiv (fun y ↦ (ibDecoderChannel pXY q' h y).toReal)
          (fun y ↦ (ibDecoderChannel pXY q h y).toReal) := by
  intro q'
  have hm : ∀ h, ibEncoderMarginal pXY q h ≠ 0 :=
    @ibEncoderMarginal_ne_zero_of_full_support X Y H pXY q hq
  have h1 := ibVariationalObj_self_eq_ibLagrangian pXY β q
  have h2 := ibVariationalObj_sub_encoderStep_eq pXY β q (ibEncoderMarginal pXY q)
    (ibDecoderChannel pXY q) fun _ h _ _ ↦ hm h
  have h3 := ibVariationalObj_sub_ibLagrangian_eq pXY β q' (ibEncoderMarginal pXY q)
    (ibDecoderChannel pXY q) (fun h _ ↦ hm h) fun h y hdj ↦ by
      have hy : ibRelevancePMF pXY y ≠ 0 := fun hy0 ↦ by
        apply hdj
        apply eq_zero_of_toReal_eq_zero_iter ((ibDecoderJoint pXY q').apply_ne_top (h, y))
        rw [toReal_ibDecoderJoint_apply]
        exact Finset.sum_eq_zero fun x _ ↦ by simp [pXY_eq_zero_of_rel_zero_iter hy0 x]
      exact ibDecoderChannel_ne_zero_of_full_support pXY hq h hy
  linarith

/-- **Monotone descent of the IB Lagrangian along `ibBlahutArimotoIter`**: for `β ≥ 0` and any
full-support initial encoder `q₀`, `k ↦ ibLagrangian pXY β (ibBlahutArimotoIter pXY β q₀ k)` is
antitone. -/
theorem antitone_ibLagrangian_blahutArimotoIter [Fintype X] [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) {β : ℝ} (hβ : 0 ≤ β) (q₀ : DiscreteChannel X H)
    (hq₀ : ∀ x h, q₀ x h ≠ 0) :
    Antitone (fun k ↦ ibLagrangian pXY β (ibBlahutArimotoIter pXY β q₀ k)) := by
  have hfull : ∀ k x h, ibBlahutArimotoIter pXY β q₀ k x h ≠ 0 := by
    intro k
    induction k with
    | zero => exact hq₀
    | succ k ih =>
      intro x h
      rw [ibBlahutArimotoIter_succ, ← PMF.mem_support_iff, support_ibEncoderStep_eq_support,
        PMF.mem_support_iff]
      exact @ibEncoderMarginal_ne_zero_of_full_support X Y H pXY _ ih h
  refine antitone_nat_of_succ_le fun k ↦ ?_
  let qk := ibBlahutArimotoIter pXY β q₀ k
  have hgap : ibLagrangian pXY β qk -
      ibLagrangian pXY β (ibBlahutArimotoIter pXY β q₀ (k + 1)) =
      (∑ x : X, (ibSourcePMF pXY x).toReal *
        discreteKLDiv (fun h ↦ (qk x h).toReal)
          (fun h ↦ (ibBlahutArimotoIter pXY β q₀ (k + 1) x h).toReal)) +
      discreteKLDiv
        (fun h ↦ (ibEncoderMarginal pXY (ibBlahutArimotoIter pXY β q₀ (k + 1)) h).toReal)
        (fun h ↦ (ibEncoderMarginal pXY qk h).toReal) +
      β * ∑ h : H, (ibEncoderMarginal pXY (ibBlahutArimotoIter pXY β q₀ (k + 1)) h).toReal *
        discreteKLDiv
          (fun y ↦ (ibDecoderChannel pXY (ibBlahutArimotoIter pXY β q₀ (k + 1)) h y).toReal)
          (fun y ↦ (ibDecoderChannel pXY qk h y).toReal) :=
    ibLagrangian_sub_encoderStep_eq pXY β (hfull k)
  have hsupp_q : ∀ x h, ibBlahutArimotoIter pXY β q₀ (k + 1) x h = 0 → qk x h = 0 := fun x h h0 ↦
    False.elim (hfull (k + 1) x h h0)
  have hsupp_m : ∀ h, ibEncoderMarginal pXY qk h = 0 →
      ibEncoderMarginal pXY (ibBlahutArimotoIter pXY β q₀ (k + 1)) h = 0 := fun h hm0 ↦
    False.elim (@ibEncoderMarginal_ne_zero_of_full_support X Y H pXY qk (hfull k) h hm0)
  have hsupp_d : ∀ h y, ibDecoderChannel pXY qk h y = 0 →
      ibDecoderChannel pXY (ibBlahutArimotoIter pXY β q₀ (k + 1)) h y = 0 := fun h y hy0 ↦ by
    by_cases hy : ibRelevancePMF pXY y = 0
    · apply eq_zero_of_toReal_eq_zero_iter
        ((ibDecoderChannel pXY (ibBlahutArimotoIter pXY β q₀ (k + 1)) h).apply_ne_top y)
      rw [toReal_ibDecoderChannel_apply_of_ne_zero pXY _
          (@ibEncoderMarginal_ne_zero_of_full_support X Y H pXY _ (hfull (k + 1)) h) y,
        toReal_ibDecoderJoint_apply]
      have h0 : ∑ x : X, (pXY (x, y)).toReal *
          (ibBlahutArimotoIter pXY β q₀ (k + 1) x h).toReal = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [pXY_eq_zero_of_rel_zero_iter hy x]
      rw [h0, zero_div]
    · exact False.elim (ibDecoderChannel_ne_zero_of_full_support pXY (hfull k) h hy hy0)
  have ht1 : 0 ≤ ∑ x : X, (ibSourcePMF pXY x).toReal *
      discreteKLDiv (fun h ↦ (qk x h).toReal)
        (fun h ↦ (ibBlahutArimotoIter pXY β q₀ (k + 1) x h).toReal) :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (discreteKLDiv_pmf_nonneg_iter (hsupp_q x))
  have ht2 : 0 ≤ discreteKLDiv
      (fun h ↦ (ibEncoderMarginal pXY (ibBlahutArimotoIter pXY β q₀ (k + 1)) h).toReal)
      (fun h ↦ (ibEncoderMarginal pXY qk h).toReal) :=
    discreteKLDiv_pmf_nonneg_iter hsupp_m
  have ht3 : 0 ≤ β * ∑ h : H,
      (ibEncoderMarginal pXY (ibBlahutArimotoIter pXY β q₀ (k + 1)) h).toReal *
        discreteKLDiv
          (fun y ↦ (ibDecoderChannel pXY (ibBlahutArimotoIter pXY β q₀ (k + 1)) h y).toReal)
          (fun y ↦ (ibDecoderChannel pXY qk h y).toReal) :=
    mul_nonneg hβ (Finset.sum_nonneg fun h _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (discreteKLDiv_pmf_nonneg_iter (hsupp_d h)))
  linarith

end IBBlahutArimoto

end InformationTheory
end
