module

public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck
public import PaperLib.InformationTheory.RateDistortion.BlahutArimoto

import PaperLib.InformationTheory.Entropy.Softmax.Projection
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Variational Information Bottleneck, InfoNCE Bounds, and the $\beta$-VAE Objective

Variational compression bounds, finite-sample InfoNCE lower bounds, asymptotic $B \to \infty$
convergence, combined VIB Lagrangian bounds, $\beta$-VAE ELBO identities, and a non-degenerate
`Fin 2 × Fin 2` witness.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set
namespace InformationTheory

section PrivateHelpers
private lemma pmf_toReal_eq_zero {α : Type*} (p : PMF α) (a : α) :
    (p a).toReal = 0 ↔ p a = 0 := by simp [ENNReal.toReal_eq_zero_iff, p.apply_ne_top a]

private lemma pYH_eq_zero_fst {Y H : Type*} {pYH : PMF (Y × H)} {y : Y}
    (hy : pYH.map Prod.fst y = 0) (h : H) : pYH (y, h) = 0 := by
  classical
  rw [PMF.map_apply, tsum_eq_zero_iff] at hy; simpa using hy (y, h)

private lemma pYH_eq_zero_snd {Y H : Type*} {pYH : PMF (Y × H)} {h : H}
    (hh : pYH.map Prod.snd h = 0) (y : Y) : pYH (y, h) = 0 := by
  classical
  rw [PMF.map_apply, tsum_eq_zero_iff] at hh; simpa using hh (y, h)

private lemma pYH_toReal_eq_zero_prod {Y H : Type*} (pYH : PMF (Y × H)) {y : Y} {h : H}
    (h0 : (pYH.map Prod.fst y).toReal * (pYH.map Prod.snd h).toReal = 0) :
    (pYH (y, h)).toReal = 0 := by
  rcases mul_eq_zero.1 h0 with hy | hh
  · simp [pYH_eq_zero_fst ((pmf_toReal_eq_zero _ _).1 hy) h]
  · simp [pYH_eq_zero_snd ((pmf_toReal_eq_zero _ _).1 hh) y]

private lemma pYH_pos_parts {Y H : Type*} (pYH : PMF (Y × H)) {y : Y} {h : H}
    (hyh : pYH (y, h) ≠ 0) : 0 < (pYH (y, h)).toReal ∧
      0 < (pYH.map Prod.fst y).toReal ∧ 0 < (pYH.map Prod.snd h).toReal :=
  ⟨ENNReal.toReal_pos hyh (pYH.apply_ne_top _),
    ENNReal.toReal_pos (fun h0 ↦ hyh (pYH_eq_zero_fst h0 h)) ((pYH.map Prod.fst).apply_ne_top _),
    ENNReal.toReal_pos (fun h0 ↦ hyh (pYH_eq_zero_snd h0 y)) ((pYH.map Prod.snd).apply_ne_top _)⟩

private lemma channelOutputPMF_supp_of_supp {X H : Type*} {pX : PMF X} {q : DiscreteChannel X H}
    {r : PMF H} (hsupp : ∀ x h, pX x ≠ 0 → q x h ≠ 0 → r h ≠ 0) (h : H)
    (hm : channelOutputPMF pX q h ≠ 0) : r h ≠ 0 := by
  rw [channelOutputPMF_def, PMF.bind_apply, ne_eq, tsum_eq_zero_iff] at hm; push Not at hm
  obtain ⟨x, hx⟩ := hm; exact hsupp x h (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx)

private lemma channelOutputPMF_toReal_eq_zero {X H : Type*} {pX : PMF X}
    {q : DiscreteChannel X H} {r : PMF H} (hsupp : ∀ x h, pX x ≠ 0 → q x h ≠ 0 → r h ≠ 0)
    {h : H} (hr0 : (r h).toReal = 0) : (channelOutputPMF pX q h).toReal = 0 :=
  (pmf_toReal_eq_zero _ h).2 <| by_contra fun hm ↦
    channelOutputPMF_supp_of_supp hsupp h hm ((pmf_toReal_eq_zero r h).1 hr0)

private lemma sum_prod_weight_eq_one {α : Type*} [Fintype α] (n : ℕ) {w : α → ℝ}
    (hw : ∑ a : α, w a = 1) : ∑ y : Fin n → α, ∏ j : Fin n, w (y j) = 1 := by
  rw [← Fintype.prod_sum fun _ a ↦ w a]; simp [hw]

private lemma infoNCE_den_pos {Y H : Type*} (f : Y → H → ℝ) (hf : ∀ y h, 0 < f y h) {n : ℕ}
    (y₀ : Y) (yneg : Fin n → Y) (h : H) : 0 < f y₀ h + ∑ j : Fin n, f (yneg j) h :=
  add_pos_of_pos_of_nonneg (hf y₀ h) (Finset.sum_nonneg fun j _ ↦ (hf (yneg j) h).le)

private lemma infoNCE_Z_pos {Y H : Type*} [Fintype Y] (pYH : PMF (Y × H)) (f : Y → H → ℝ)
    (hf : ∀ y h, 0 < f y h) {n : ℕ} (h : H) (yneg : Fin n → Y) : 0 < ∑ y₀ : Y,
      (pYH.map Prod.fst y₀).toReal * (f y₀ h / (f y₀ h + ∑ j : Fin n, f (yneg j) h)) := by
  obtain ⟨y₀, hy₀⟩ := (pYH.map Prod.fst).support_nonempty
  exact Finset.sum_pos' (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (div_pos (hf y h) (infoNCE_den_pos f hf y yneg h)).le) ⟨y₀, Finset.mem_univ _,
    mul_pos (ENNReal.toReal_pos hy₀ ((pYH.map Prod.fst).apply_ne_top _))
      (div_pos (hf y₀ h) (infoNCE_den_pos f hf y₀ yneg h))⟩

private lemma sum_prod_channel_eq_one {A B : Type*} [Fintype A] [Fintype B] (p : PMF A)
    (W : A → PMF B) : ∑ z : A × B, (p z.1).toReal * (W z.1 z.2).toReal = 1 := by
  rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, (W _).sum_toReal_eq_one, mul_one]
  exact p.sum_toReal_eq_one
end PrivateHelpers

/-! ### 1. Variational IB Compression Upper Bound -/
section VIBCompression
variable {X H : Type*}
/-- Variational IB compression bound $\sum_x p_X(x)\, D_{\mathrm{KL}}(q(\cdot\mid x)\Vert r)$. -/
@[expose] def vibCompressionBound [Fintype X] [Fintype H]
    (pX : PMF X) (q : DiscreteChannel X H) (r : PMF H) : ℝ :=
  ∑ x : X, (pX x).toReal * discreteKLDiv (fun h ↦ (q x h).toReal) (fun h ↦ (r h).toReal)

/-- Definitional unfolding of `vibCompressionBound`. -/
lemma vibCompressionBound_def [Fintype X] [Fintype H] (pX : PMF X) (q : DiscreteChannel X H)
    (r : PMF H) : vibCompressionBound pX q r = ∑ x : X, (pX x).toReal *
      discreteKLDiv (fun h ↦ (q x h).toReal) (fun h ↦ (r h).toReal) := rfl

/-- Evaluating `vibCompressionBound` at `channelOutputPMF pX q` gives `channelMutualInfoNat`. -/
@[simp] theorem vibCompressionBound_channelOutputPMF [Fintype X] [Fintype H]
    (pX : PMF X) (q : DiscreteChannel X H) :
    vibCompressionBound pX q (channelOutputPMF pX q) = channelMutualInfoNat pX q :=
  (channelMutualInfoNat_eq_sum_discreteKLDiv pX q).symm

/-- Excess KL identity: `vibCompressionBound pX q r - I(pX, q) = D_KL(pX q ‖ r)`. -/
theorem vibCompressionBound_sub_channelMutualInfoNat_eq [Fintype X] [Fintype H]
    (pX : PMF X) (q : DiscreteChannel X H) (r : PMF H)
    (hsupp : ∀ x h, pX x ≠ 0 → q x h ≠ 0 → r h ≠ 0) : vibCompressionBound pX q r -
      channelMutualInfoNat pX q = discreteKLDiv (fun h ↦ (channelOutputPMF pX q h).toReal)
        (fun h ↦ (r h).toReal) := by
  rw [show vibCompressionBound pX q r = baObjective pX (fun _ _ ↦ 0) 0 q r by
    simp [vibCompressionBound_def, baObjective_eq_sum_discreteKLDiv],
    ← rdLagrangian_zero_beta pX (fun _ _ ↦ 0) q]
  exact baObjective_sub_rdLagrangian_eq_discreteKLDiv pX _ 0 q r
    (channelOutputPMF_supp_of_supp hsupp)

/-- Variational IB compression upper bound: `channelMutualInfoNat pX q ≤ vibCompressionBound`. -/
theorem channelMutualInfoNat_le_vibCompressionBound [Fintype X] [Fintype H]
    (pX : PMF X) (q : DiscreteChannel X H) (r : PMF H)
    (hsupp : ∀ x h, pX x ≠ 0 → q x h ≠ 0 → r h ≠ 0) :
    channelMutualInfoNat pX q ≤ vibCompressionBound pX q r := by
  linarith [vibCompressionBound_sub_channelMutualInfoNat_eq pX q r hsupp, discreteKLDiv_nonneg
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (channelOutputPMF pX q).sum_toReal_eq_one r.sum_toReal_eq_one
    (fun _ ↦ channelOutputPMF_toReal_eq_zero hsupp)]

/-- Equality in `channelMutualInfoNat_le_vibCompressionBound` holds iff `r = channelOutputPMF`. -/
theorem vibCompressionBound_eq_channelMutualInfoNat_iff [Fintype X] [Fintype H]
    (pX : PMF X) (q : DiscreteChannel X H) (r : PMF H)
    (hsupp : ∀ x h, pX x ≠ 0 → q x h ≠ 0 → r h ≠ 0) :
    vibCompressionBound pX q r = channelMutualInfoNat pX q ↔ r = channelOutputPMF pX q := by
  rw [← sub_eq_zero, vibCompressionBound_sub_channelMutualInfoNat_eq pX q r hsupp,
    PaperLib.InformationTheory.discreteKLDiv_eq_zero_iff ⟨fun _ ↦ ENNReal.toReal_nonneg,
      (channelOutputPMF pX q).sum_toReal_eq_one⟩ ⟨fun _ ↦ ENNReal.toReal_nonneg,
      r.sum_toReal_eq_one⟩ (fun _ ↦ channelOutputPMF_toReal_eq_zero hsupp)]
  exact ⟨fun h ↦ PMF.ext fun a ↦ (ENNReal.toReal_eq_toReal_iff' (r.apply_ne_top a)
    ((channelOutputPMF pX q).apply_ne_top a)).1 (congrFun h a).symm, fun h ↦ h ▸ rfl⟩
end VIBCompression

/-! ### 2. Joint Mutual Information and Finite-Sample InfoNCE Lower Bound -/
section InfoNCE
variable {Y H : Type*}
/-- Natural-base mutual information $I_{\mathrm{nat}}(Y; H)$ of `pYH : PMF (Y × H)`. -/
@[expose] def ibJointMutualInfo [Fintype Y] [Fintype H] (pYH : PMF (Y × H)) : ℝ :=
  ∑ y : Y, ∑ h : H, (pYH (y, h)).toReal *
    Real.log ((pYH (y, h)).toReal / ((pYH.map Prod.fst y).toReal * (pYH.map Prod.snd h).toReal))

/-- Definitional unfolding of `ibJointMutualInfo`. -/
lemma ibJointMutualInfo_def [Fintype Y] [Fintype H] (pYH : PMF (Y × H)) :
    ibJointMutualInfo pYH = ∑ y : Y, ∑ h : H, (pYH (y, h)).toReal *
      Real.log ((pYH (y, h)).toReal /
        ((pYH.map Prod.fst y).toReal * (pYH.map Prod.snd h).toReal)) := rfl

/-- `ibJointMutualInfo pYH` equals the discrete KL divergence from the product of marginals. -/
theorem ibJointMutualInfo_eq_discreteKLDiv [Fintype Y] [Fintype H] (pYH : PMF (Y × H)) :
    ibJointMutualInfo pYH = discreteKLDiv (fun z : Y × H ↦ (pYH z).toReal)
      (fun z : Y × H ↦ (pYH.map Prod.fst z.1).toReal * (pYH.map Prod.snd z.2).toReal) := by
  rw [ibJointMutualInfo_def, discreteKLDiv_eq_sum, Fintype.sum_prod_type]

/-- Nonnegativity of `ibJointMutualInfo pYH`. -/
theorem ibJointMutualInfo_nonneg [Fintype Y] [Fintype H] (pYH : PMF (Y × H)) :
    0 ≤ ibJointMutualInfo pYH :=
  ibJointMutualInfo_eq_discreteKLDiv pYH ▸ discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) pYH.sum_toReal_eq_one
    (sum_prod_channel_eq_one (pYH.map Prod.fst) (fun _ ↦ pYH.map Prod.snd))
    (fun _ hz ↦ pYH_toReal_eq_zero_prod pYH hz)

/-- Bridge between measure-theoretic `mutualInfo pYH.toMeasure` and `ibJointMutualInfo pYH`. -/
theorem toReal_mutualInfo_eq_ibJointMutualInfo [Fintype Y] [Fintype H] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace H] [MeasurableSingletonClass H]
    (pYH : PMF (Y × H)) : (mutualInfo pYH.toMeasure).toReal = ibJointMutualInfo pYH := by
  rw [mutualInfo_def]
  let P : Matrix Y H ℝ := fun y h ↦ (pYH (y, h)).toReal
  let K : Matrix Y H ℝ := fun y h ↦ (pYH.map Prod.fst y).toReal * (pYH.map Prod.snd h).toReal
  have hPK (y h) (hK : K y h = 0) : P y h = 0 := pYH_toReal_eq_zero_prod pYH hK
  have hkl := Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
    pYH.toMeasure (pYH.toMeasure.fst.prod pYH.toMeasure.snd) P K (fun _ _ ↦ by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)])
    (fun y h ↦ by
      rw [Measure.fst, Measure.snd, PMF.toMeasure_map _ _ measurable_fst, PMF.toMeasure_map _ _
        measurable_snd, ← Set.singleton_prod_singleton, Measure.real, Measure.prod_prod,
        ENNReal.toReal_mul]
      simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), K]) hPK
  have hrel : Matrix.relEntropy P K = ibJointMutualInfo pYH := by
    rw [Matrix.relEntropy_def, ibJointMutualInfo_def]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hyh : pYH (y, h) = 0; · simp [P, hyh]
    have hP := ENNReal.toReal_pos hyh (pYH.apply_ne_top _)
    rw [Real.log_div hP.ne' (mt (hPK y h) hP.ne')]; ring
  simp only [Measure.real, measure_univ, ENNReal.toReal_one] at hkl
  rw [hkl, add_sub_cancel_right, hrel, ENNReal.toReal_ofReal (ibJointMutualInfo_nonneg pYH)]

/-- Swapping coordinates preserves `ibJointMutualInfo`. -/
@[simp] theorem ibJointMutualInfo_map_swap [Fintype Y] [Fintype H] (pYH : PMF (Y × H)) :
    ibJointMutualInfo (pYH.map Prod.swap) = ibJointMutualInfo pYH := by
  classical
  rw [ibJointMutualInfo_def, ibJointMutualInfo_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  have hswap : pYH.map Prod.swap (h, y) = pYH (y, h) := by
    rw [PMF.map_apply, tsum_eq_single (y, h)]; · simp
    · intro _ hz; split_ifs with hh
      · exact absurd (Prod.ext (congrArg Prod.snd hh).symm (congrArg Prod.fst hh).symm) hz
      · rfl
  rw [hswap, show (pYH.map Prod.swap).map Prod.fst = pYH.map Prod.snd by rw [PMF.map_comp]; rfl,
    show (pYH.map Prod.swap).map Prod.snd = pYH.map Prod.fst by rw [PMF.map_comp]; rfl,
    mul_comm (pYH.map Prod.snd h).toReal]

/-- Specialization of `ibJointMutualInfo` to `ibDecoderJoint pXY q` gives
`ibRelevanceMutualInfo`. -/
@[simp] theorem ibJointMutualInfo_ibDecoderJoint {X : Type*} [Fintype Y] [Fintype H]
    (pXY : PMF (X × Y)) (q : DiscreteChannel X H) :
    ibJointMutualInfo (ibDecoderJoint pXY q) = ibRelevanceMutualInfo pXY q := by
  rw [ibJointMutualInfo_def, ibRelevanceMutualInfo_def, map_fst_ibDecoderJoint,
    map_snd_ibDecoderJoint]

/-- InfoNCE cross-entropy loss with one positive `(y₀, h) ~ pYH` and `n` negatives from `pY`. -/
@[expose] def infoNCELoss [Fintype Y] [Fintype H] (pYH : PMF (Y × H)) (f : Y → H → ℝ) (n : ℕ) :
    ℝ := ∑ h : H, ∑ y₀ : Y, (pYH (y₀, h)).toReal * ∑ yneg : Fin n → Y,
  (∏ j : Fin n, (pYH.map Prod.fst (yneg j)).toReal) *
    (-Real.log (f y₀ h / (f y₀ h + ∑ j : Fin n, f (yneg j) h)))

/-- Definitional unfolding of `infoNCELoss`. -/
lemma infoNCELoss_def [Fintype Y] [Fintype H] (pYH : PMF (Y × H)) (f : Y → H → ℝ) (n : ℕ) :
    infoNCELoss pYH f n = ∑ h : H, ∑ y₀ : Y, (pYH (y₀, h)).toReal * ∑ yneg : Fin n → Y,
      (∏ j : Fin n, (pYH.map Prod.fst (yneg j)).toReal) *
        (-Real.log (f y₀ h / (f y₀ h + ∑ j : Fin n, f (yneg j) h))) := rfl

/-- Multi-sample InfoNCE lower bound `log(n + 1) - infoNCELoss pYH f n` at batch size `n + 1`. -/
@[expose] def infoNCE [Fintype Y] [Fintype H] (pYH : PMF (Y × H)) (f : Y → H → ℝ) (n : ℕ) : ℝ :=
  Real.log (n + 1 : ℝ) - infoNCELoss pYH f n

/-- Definitional unfolding of `infoNCE`. -/
lemma infoNCE_def [Fintype Y] [Fintype H] (pYH : PMF (Y × H)) (f : Y → H → ℝ) (n : ℕ) :
    infoNCE pYH f n = Real.log (n + 1 : ℝ) - infoNCELoss pYH f n := rfl

/-- At batch size `B = 1` (`n = 0`), `infoNCELoss pYH f 0 = 0`. -/
@[simp] theorem infoNCELoss_zero_eq_zero [Fintype Y] [Fintype H] (pYH : PMF (Y × H))
    (f : Y → H → ℝ) : infoNCELoss pYH f 0 = 0 := by
  rw [infoNCELoss_def]; exact Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun y₀ _ ↦
    mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _
      (by by_cases hf0 : f y₀ h = 0 <;> simp [hf0]))

/-- At batch size `B = 1` (`n = 0`), `infoNCE pYH f 0 = 0`. -/
@[simp] theorem infoNCE_zero_eq_zero [Fintype Y] [Fintype H] (pYH : PMF (Y × H))
    (f : Y → H → ℝ) : infoNCE pYH f 0 = 0 := by simp [infoNCE_def]

/-- For a positive critic `f`, `infoNCELoss pYH f n` is nonnegative. -/
theorem infoNCELoss_nonneg [Fintype Y] [Fintype H] (pYH : PMF (Y × H)) (f : Y → H → ℝ)
    (hf : ∀ y h, 0 < f y h) (n : ℕ) : 0 ≤ infoNCELoss pYH f n :=
  Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun y₀ _ ↦ mul_nonneg ENNReal.toReal_nonneg <|
    Finset.sum_nonneg fun yneg _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      (neg_nonneg.2 (Real.log_nonpos (div_pos (hf _ _) (infoNCE_den_pos f hf y₀ yneg h)).le
        ((div_le_one (infoNCE_den_pos f hf y₀ yneg h)).2
          (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ (hf _ _).le)))))

/-- `infoNCE pYH f n` is bounded above by `Real.log (n + 1 : ℝ)`. -/
theorem infoNCE_le_log_succ [Fintype Y] [Fintype H] (pYH : PMF (Y × H)) (f : Y → H → ℝ)
    (hf : ∀ y h, 0 < f y h) (n : ℕ) : infoNCE pYH f n ≤ Real.log (n + 1 : ℝ) := by
  rw [infoNCE_def]; linarith [infoNCELoss_nonneg pYH f hf n]

/-- Batch-mean log-ratio form of `infoNCE` for a positive critic `f`. -/
theorem infoNCE_eq_sum_log_div_mean [Fintype Y] [Fintype H] (pYH : PMF (Y × H)) (f : Y → H → ℝ)
    (hf : ∀ y h, 0 < f y h) (n : ℕ) : infoNCE pYH f n = ∑ h : H, ∑ y₀ : Y, (pYH (y₀, h)).toReal *
      ∑ yneg : Fin n → Y, (∏ j : Fin n, (pYH.map Prod.fst (yneg j)).toReal) *
        Real.log (f y₀ h / ((f y₀ h + ∑ j : Fin n, f (yneg j) h) / (n + 1 : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlog_c : Real.log (n + 1 : ℝ) = ∑ h : H, ∑ y₀ : Y, (pYH (y₀, h)).toReal *
      ∑ yneg : Fin n → Y, (∏ j, (pYH.map Prod.fst (yneg j)).toReal) * Real.log (n + 1 : ℝ) := by
    simp_rw [← Finset.sum_mul, sum_prod_weight_eq_one n (pYH.map Prod.fst).sum_toReal_eq_one,
      one_mul]; rw [Finset.sum_comm, ← Fintype.sum_prod_type', pYH.sum_toReal_eq_one, one_mul]
  rw [infoNCE_def, hlog_c, infoNCELoss_def]; simp only [← Finset.sum_sub_distrib, ← mul_sub]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun y₀ _ ↦ congrArg _
    (Finset.sum_congr rfl fun yneg _ ↦ ?_)
  have hden := infoNCE_den_pos f hf y₀ yneg h
  rw [sub_neg_eq_add, ← Real.log_mul hn_pos.ne' (div_pos (hf _ _) hden).ne']
  congr 2; field_simp [hn_pos.ne', hden.ne']

private lemma coord_swap_expectation_eq_inv {α : Type*} [Fintype α] (n : ℕ) {w g : α → ℝ}
    (hw : ∑ a : α, w a = 1) (hg : ∀ a, 0 < g a) : ∑ y : Fin (n + 1) → α,
      (∏ j : Fin (n + 1), w (y j)) * (g (y 0) / ∑ j : Fin (n + 1), g (y j)) = (n + 1 : ℝ)⁻¹ := by
  have hswap (i : Fin (n + 1)) : ∑ y : Fin (n + 1) → α, (∏ j, w (y j)) *
      (g (y 0) / ∑ j, g (y j)) = ∑ y : Fin (n + 1) → α, (∏ j, w (y j)) *
      (g (y i) / ∑ j, g (y j)) := by
    let s := Equiv.swap (0 : Fin (n + 1)) i
    let e : (Fin (n + 1) → α) ≃ (Fin (n + 1) → α) := Equiv.piCongrLeft (fun _ ↦ α) s
    refine Fintype.sum_equiv e _ _ fun y ↦ ?_
    have he (k) : e y k = y (s k) := by simp [e, s, Equiv.piCongrLeft, Equiv.swap_comm]
    have hp := (Equiv.prod_comp s fun j ↦ w (y j)).symm
    have hs := (Equiv.sum_comp s fun j ↦ g (y j)).symm
    simp_rw [← he] at hp hs; rw [← hp, ← hs, show g (y 0) = g (e y i) by rw [he]; simp [s]]
  suffices htot : (n + 1 : ℝ) * ∑ y : Fin (n + 1) → α, (∏ j, w (y j)) *
      (g (y 0) / ∑ j, g (y j)) = 1 from eq_inv_of_mul_eq_one_right (mul_comm (n + 1 : ℝ) _ ▸ htot)
  calc (n + 1 : ℝ) * _ = ∑ i : Fin (n + 1), ∑ y : Fin (n + 1) → α, (∏ j, w (y j)) *
        (g (y i) / ∑ j, g (y j)) := by simp_rw [← hswap]; simp [nsmul_eq_mul]
    _ = ∑ y : Fin (n + 1) → α, ∏ j, w (y j) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.sum_div,
          div_self (Finset.sum_pos (fun j _ ↦ hg (y j)) ⟨0, Finset.mem_univ 0⟩).ne', mul_one]
    _ = 1 := sum_prod_weight_eq_one (n + 1) hw

private lemma infoNCE_joint_kl_bound [Fintype Y] [Fintype H] (pYH : PMF (Y × H))
    (f : Y → H → ℝ) (hf : ∀ y h, 0 < f y h) {n : ℕ} (yneg : Fin n → Y) :
    let Z : H → ℝ := fun h ↦ ∑ y₀ : Y, (pYH.map Prod.fst y₀).toReal *
      (f y₀ h / (f y₀ h + ∑ j : Fin n, f (yneg j) h))
    ∑ h : H, ∑ y₀ : Y, (pYH (y₀, h)).toReal * Real.log (f y₀ h /
      (f y₀ h + ∑ j : Fin n, f (yneg j) h)) ≤ ibJointMutualInfo pYH +
      ∑ h : H, (pYH.map Prod.snd h).toReal * Real.log (Z h) := by
  intro Z; let pY := pYH.map Prod.fst; let pH := pYH.map Prod.snd
  let r (y₀ : Y) (h : H) : ℝ := f y₀ h / (f y₀ h + ∑ j : Fin n, f (yneg j) h)
  have hr_p (y₀ h) : 0 < r y₀ h := div_pos (hf y₀ h) (infoNCE_den_pos f hf y₀ yneg h)
  have hZ_p (h) : 0 < Z h := infoNCE_Z_pos pYH f hf h yneg
  let q : Y × H → ℝ := fun z ↦ (pH z.2).toReal * (pY z.1).toReal * r z.1 z.2 / Z z.2
  have hq_sum : ∑ z : Y × H, q z = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [q, ← Finset.sum_div, mul_assoc,
      ← Finset.mul_sum]
    exact (Finset.sum_congr rfl fun h _ ↦ mul_div_cancel_right₀ _ (hZ_p h).ne').trans
      pH.sum_toReal_eq_one
  have hkl := discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun z : Y × H ↦ div_nonneg
    (mul_nonneg (by positivity) (hr_p z.1 z.2).le) (hZ_p z.2).le) pYH.sum_toReal_eq_one hq_sum
    fun ⟨y₀, h⟩ h0 ↦ pYH_toReal_eq_zero_prod pYH (mul_comm (pH h).toReal (pY y₀).toReal ▸
      (mul_eq_zero.1 ((div_eq_zero_iff.1 h0).resolve_right (hZ_p h).ne')).resolve_right
        (hr_p y₀ h).ne')
  have hsplit : discreteKLDiv (fun z : Y × H ↦ (pYH z).toReal) q = ibJointMutualInfo pYH -
      (∑ h : H, ∑ y₀ : Y, (pYH (y₀, h)).toReal * Real.log (r y₀ h)) +
      ∑ h : H, (pH h).toReal * Real.log (Z h) := by
    rw [discreteKLDiv_eq_sum, Fintype.sum_prod_type, ibJointMutualInfo_def,
      show ∑ h : H, (pH h).toReal * Real.log (Z h) = ∑ y₀ : Y, ∑ h : H, (pYH (y₀, h)).toReal *
        Real.log (Z h) by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ ↦ ?_; rw
          [← Finset.sum_mul, pYH.map_snd_apply_fintype, ENNReal.toReal_sum fun _ _ ↦
            pYH.apply_ne_top _],
      Finset.sum_comm (f := fun h y₀ ↦ (pYH (y₀, h)).toReal * Real.log (r y₀ h))]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y₀ _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hyh : pYH (y₀, h) = 0; · simp [hyh]
    obtain ⟨hyh_p, hy_p, hh_p⟩ := pYH_pos_parts pYH hyh
    have hden := mul_pos (mul_pos hh_p hy_p) (hr_p y₀ h)
    rw [Real.log_div hyh_p.ne' (div_pos hden (hZ_p h)).ne', Real.log_div hden.ne' (hZ_p h).ne',
      Real.log_mul (mul_pos hh_p hy_p).ne' (hr_p y₀ h).ne', Real.log_mul hh_p.ne' hy_p.ne',
      Real.log_div hyh_p.ne' (mul_pos hy_p hh_p).ne', Real.log_mul hy_p.ne' hh_p.ne']; ring
  linarith

/-- **Finite-sample InfoNCE lower bound**: for any positive critic `f : Y → H → ℝ` and batch
size `B = n + 1 ≥ 1`, `infoNCE pYH f n ≤ ibJointMutualInfo pYH`. -/
theorem infoNCE_le_ibJointMutualInfo [Fintype Y] [Fintype H]
    (pYH : PMF (Y × H)) (f : Y → H → ℝ) (hf : ∀ y h, 0 < f y h) (n : ℕ) :
    infoNCE pYH f n ≤ ibJointMutualInfo pYH := by
  let pY := pYH.map Prod.fst; let pH := pYH.map Prod.snd
  let w : (Fin n → Y) → ℝ := fun yneg ↦ ∏ j, (pY (yneg j)).toReal
  let Z : H → (Fin n → Y) → ℝ := fun h yneg ↦
    ∑ y₀ : Y, (pY y₀).toReal * (f y₀ h / (f y₀ h + ∑ j : Fin n, f (yneg j) h))
  have hneg1 : ∑ yneg, w yneg = 1 := sum_prod_weight_eq_one n pY.sum_toReal_eq_one
  have hL : -infoNCELoss pYH f n = ∑ yneg, w yneg * ∑ h, ∑ y₀, (pYH (y₀, h)).toReal *
      Real.log (f y₀ h / (f y₀ h + ∑ j, f (yneg j) h)) := by
    rw [infoNCELoss_def, ← Finset.sum_neg_distrib]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hEZ : ∑ z : H × (Fin n → Y), ((pH z.1).toReal * w z.2) * Z z.1 z.2 = (n + 1 : ℝ)⁻¹ := by
    let e : (Y × (Fin n → Y)) ≃ (Fin (n + 1) → Y) := ⟨fun p ↦ Fin.cons p.1 p.2,
      fun y ↦ (y 0, Fin.tail y), fun ⟨_, _⟩ ↦ by simp, fun y ↦ Fin.cons_self_tail y⟩
    have hrowZ (h : H) : ∑ yneg, w yneg * Z h yneg = (n + 1 : ℝ)⁻¹ := by
      rw [show ∑ yneg, w yneg * Z h yneg = ∑ p : Y × (Fin n → Y), ((pY p.1).toReal * w p.2) *
          (f p.1 h / (f p.1 h + ∑ j, f (p.2 j) h)) by
        rw [Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [Z, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
        Fintype.sum_equiv e _ (fun y : Fin (n + 1) → Y ↦ (∏ j, (pY (y j)).toReal) *
          (f (y 0) h / ∑ j, f (y j) h)) fun ⟨_, _⟩ ↦ by
        simp [e, w, Fin.prod_univ_succ, Fin.sum_univ_succ]]
      exact coord_swap_expectation_eq_inv n pY.sum_toReal_eq_one fun y ↦ hf y h
    rw [Fintype.sum_prod_type]; simp_rw [mul_assoc, ← Finset.mul_sum, hrowZ, ← Finset.sum_mul,
      pH.sum_toReal_eq_one, one_mul]
  have h1 : -infoNCELoss pYH f n ≤ ibJointMutualInfo pYH +
      ∑ z : H × (Fin n → Y), ((pH z.1).toReal * w z.2) * Real.log (Z z.1 z.2) := by
    rw [hL]; refine (Finset.sum_le_sum fun yneg _ ↦ mul_le_mul_of_nonneg_left
      (infoNCE_joint_kl_bound pYH f hf yneg)
      (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hneg1, one_mul, Fintype.sum_prod_type, Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ z : H × (Fin n → Y), ((pH z.1).toReal * w z.2) * Real.log (Z z.1 z.2) ≤
      Real.log (n + 1 : ℝ)⁻¹ := by
    rw [← hEZ]; simpa [smul_eq_mul] using ConcaveOn.le_map_sum
      _root_.strictConcaveOn_log_Ioi.concaveOn (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)) (by
        rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum,
          sum_prod_weight_eq_one n pY.sum_toReal_eq_one, mul_one, pH.sum_toReal_eq_one])
      (fun z _ ↦ infoNCE_Z_pos pYH f hf z.1 z.2)
  rw [Real.log_inv] at h2; rw [infoNCE_def]; linarith
end InfoNCE

/-! ### 3. Asymptotic Convergence as Batch Size Tends to Infinity -/
section InfoNCEAsymptotics
variable {Y H : Type*}
/-- Asymptotic Barber–Agakov bound: for positive `f` with `∀ h, ∑ y, pY(y) f(y,h) ≤ 1`,
`∑ z, pYH(z) log(f(z.1, z.2)) ≤ ibJointMutualInfo pYH`. -/
theorem sum_toReal_mul_log_le_ibJointMutualInfo [Fintype Y] [Fintype H]
    (pYH : PMF (Y × H)) {f : Y → H → ℝ} (hf_pos : ∀ y h, 0 < f y h)
    (hf_le : ∀ h : H, ∑ y : Y, (pYH.map Prod.fst y).toReal * f y h ≤ 1) :
    ∑ z : Y × H, (pYH z).toReal * Real.log (f z.1 z.2) ≤ ibJointMutualInfo pYH := by
  let q : Y × H → ℝ := fun z ↦
    (pYH.map Prod.fst z.1).toReal * (pYH.map Prod.snd z.2).toReal * f z.1 z.2
  have hsum_le : ∑ z : Y × H, q z ≤ ∑ z : Y × H, (pYH z).toReal := by
    rw [pYH.sum_toReal_eq_one, Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_le_sum fun h _ ↦ ?_).trans_eq (pYH.map Prod.snd).sum_toReal_eq_one
    rw [show ∑ y : Y, q (y, h) = (pYH.map Prod.snd h).toReal * ∑ y : Y,
        (pYH.map Prod.fst y).toReal * f y h by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [q]; ring]
    exact (mul_le_mul_of_nonneg_left (hf_le h) ENNReal.toReal_nonneg).trans_eq (mul_one _)
  have hkl := discreteKLDiv_nonneg_of_sum_le (fun _ ↦ ENNReal.toReal_nonneg)
    (fun (z : Y × H) ↦ mul_nonneg (by positivity) (hf_pos z.1 z.2).le) hsum_le
    fun (z : Y × H) hq0 ↦ pYH_toReal_eq_zero_prod pYH
      ((mul_eq_zero.1 hq0).resolve_right (hf_pos z.1 z.2).ne')
  have hdiff : discreteKLDiv (fun z : Y × H ↦ (pYH z).toReal) q =
      ibJointMutualInfo pYH - ∑ z : Y × H, (pYH z).toReal * Real.log (f z.1 z.2) := by
    rw [discreteKLDiv_eq_sum, ibJointMutualInfo_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hz : pYH (y, h) = 0; · simp [hz]
    obtain ⟨hz_p, hy_p, hh_p⟩ := pYH_pos_parts pYH hz; dsimp only [q]
    rw [Real.log_div hz_p.ne' (mul_pos (mul_pos hy_p hh_p) (hf_pos y h)).ne',
      Real.log_mul (mul_pos hy_p hh_p).ne' (hf_pos y h).ne',
      Real.log_div hz_p.ne' (mul_pos hy_p hh_p).ne']; ring
  linarith

private lemma abs_log_le_inv_mul_abs_sub_one {m x : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hx : m ≤ x) :
    |Real.log x| ≤ m⁻¹ * |x - 1| := by
  have hx_pos : 0 < x := hm.trans_le hx
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (sub_nonneg.2 hx1)]
    exact (Real.log_le_sub_one_of_pos hx_pos).trans <| by
      simpa using mul_le_mul_of_nonneg_right ((one_le_inv₀ hm).2 hm1) (sub_nonneg.2 hx1)
  · rw [abs_of_nonpos (Real.log_nonpos hx_pos.le hx1.le), abs_of_neg (sub_neg.2 hx1), neg_sub]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.2 hx_pos); rw [Real.log_inv] at hinv
    have hdiv : x⁻¹ - 1 ≤ m⁻¹ * (1 - x) := by
      rw [show x⁻¹ - 1 = (1 - x) * x⁻¹ by field_simp [hx_pos.ne'], mul_comm m⁻¹]
      exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hx_pos hm).2 hx) (sub_nonneg.2 hx1.le)
    linarith

private lemma sum_prod_mul_prod {α : Type*} [Fintype α] {n : ℕ} (S : Finset (Fin n))
    {p g : α → ℝ} (hp : ∑ a, p a = 1) : ∑ y : Fin n → α,
      (∏ r : Fin n, p (y r)) * ∏ r ∈ S, g (y r) = (∑ a : α, p a * g a) ^ S.card := by
  classical
  have heq (y : Fin n → α) : (∏ r : Fin n, p (y r)) * ∏ r ∈ S, g (y r) =
      ∏ r : Fin n, if r ∈ S then p (y r) * g (y r) else p (y r) := by
    rw [← Finset.prod_mul_prod_compl S (fun r ↦ if r ∈ S then p (y r) * g (y r) else p (y r)),
      Finset.prod_congr rfl (fun _ hr ↦ ite_eq_left_iff.mpr fun h ↦ absurd hr h),
      Finset.prod_congr rfl (fun _ hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h
        (Finset.mem_compl.1 hr)), Finset.prod_mul_distrib, mul_right_comm,
      Finset.prod_mul_prod_compl S (fun r ↦ p (y r))]
  simp_rw [heq, ← Fintype.prod_sum fun r a ↦ if r ∈ S then p a * g a else p a,
    show ∀ r : Fin n, (∑ a : α, if r ∈ S then p a * g a else p a) = if r ∈ S then
      ∑ a : α, p a * g a else 1 from fun r ↦ by by_cases hr : r ∈ S <;> simp [hr, hp]]
  simp

private lemma pi_second_moment_bound {α : Type*} [Fintype α] {p Δ : α → ℝ}
    (hp₀ : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1) (hmean : ∑ a, p a * Δ a = 0)
    {C : ℝ} (hC : ∀ a, |Δ a| ≤ C) (a₀ : α) (n : ℕ) : ∑ yneg : Fin n → α,
      (∏ j : Fin n, p (yneg j)) * ((Δ a₀ + ∑ j : Fin n, Δ (yneg j)) / (n + 1 : ℝ)) ^ 2 ≤
      C ^ 2 / (n + 1 : ℝ) := by
  have hexp (yneg : Fin n → α) : (∏ r, p (yneg r)) * (Δ a₀ + ∑ j, Δ (yneg j)) ^ 2 =
      (∏ r, p (yneg r)) * (Δ a₀) ^ 2 + 2 * Δ a₀ * ∑ j, (∏ r, p (yneg r)) * Δ (yneg j) +
      ∑ j, ∑ k, (∏ r, p (yneg r)) * (Δ (yneg j) * Δ (yneg k)) := by
    rw [add_sq, sq (∑ j, Δ (yneg j)), Finset.sum_mul_sum, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]; simp_rw [Finset.mul_sum]; ring_nf
  have hjk (j : Fin n) : ∑ yneg : Fin n → α, ∑ k : Fin n, (∏ r, p (yneg r)) *
      (Δ (yneg j) * Δ (yneg k)) = ∑ a : α, p a * (Δ a) ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · simpa [← sq] using sum_prod_mul_prod ({j} : Finset (Fin n)) (g := fun a ↦ Δ a * Δ a) hp₁
    · intro k _ hkj; simpa [Finset.prod_pair hkj.symm, Finset.card_pair hkj.symm, hmean] using
        sum_prod_mul_prod ({j, k} : Finset (Fin n)) (g := Δ) hp₁
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hsq : ∑ yneg : Fin n → α, (∏ j, p (yneg j)) * (Δ a₀ + ∑ j, Δ (yneg j)) ^ 2 =
      (Δ a₀) ^ 2 + (n : ℝ) * ∑ a : α, p a * (Δ a) ^ 2 := by
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, sum_prod_weight_eq_one n hp₁, one_mul, ← Finset.mul_sum,
      Finset.sum_comm]
    simp_rw [show ∀ j : Fin n, ∑ yneg : Fin n → α, (∏ r, p (yneg r)) * Δ (yneg j) = 0 from
      fun j ↦ by simpa [hmean] using sum_prod_mul_prod ({j} : Finset (Fin n)) (g := Δ) hp₁,
      Finset.sum_const_zero, mul_zero, add_zero]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → α)))]
    simp_rw [hjk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar : ∑ a : α, p a * (Δ a) ^ 2 ≤ C ^ 2 := (Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hC a)).1 (abs_le.1 (hC a)).2)
      (hp₀ a)).trans_eq (by rw [← Finset.sum_mul, hp₁, one_mul])
  have hda0 := sq_le_sq' (abs_le.1 (hC a₀)).1 (abs_le.1 (hC a₀)).2
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  simp_rw [div_pow, mul_div_assoc', ← Finset.sum_div]
  rw [hsq, div_le_div_iff₀ (sq_pos_of_pos hn1) hn1]
  nlinarith [mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg n)]

/-- **Asymptotic $B \to \infty$ convergence of InfoNCE**: for positive `f` with
`∀ h, ∑ y, pY(y) f(y,h) = 1`, `infoNCE pYH f n → ∑ z, pYH(z) log(f(z.1, z.2))`. -/
theorem tendsto_infoNCE [Fintype Y] [Fintype H] (pYH : PMF (Y × H)) {f : Y → H → ℝ}
    (hf_pos : ∀ y h, 0 < f y h)
    (hf_norm : ∀ h : H, ∑ y : Y, (pYH.map Prod.fst y).toReal * f y h = 1) :
    Tendsto (fun n ↦ infoNCE pYH f n) atTop
      (𝓝 (∑ z : Y × H, (pYH z).toReal * Real.log (f z.1 z.2))) := by
  let pY := pYH.map Prod.fst; obtain ⟨⟨y₀₀, h₀₀⟩, _⟩ := pYH.support_nonempty
  have hne : (Finset.univ : Finset (Y × H)).Nonempty := ⟨(y₀₀, h₀₀), Finset.mem_univ _⟩
  let m := Finset.univ.inf' hne (fun z : Y × H ↦ f z.1 z.2)
  let C := Finset.univ.sup' hne (fun z : Y × H ↦ |f z.1 z.2 - 1|)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).2 fun z _ ↦ hf_pos z.1 z.2
  have hm_le (y h) : m ≤ f y h := Finset.inf'_le (fun z ↦ f z.1 z.2) (Finset.mem_univ (y, h))
  have hm1 : m ≤ 1 := by
    have hle : ∑ y : Y, (pY y).toReal * m ≤ ∑ y : Y, (pY y).toReal * f y h₀₀ :=
      Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hm_le y h₀₀) ENNReal.toReal_nonneg
    rwa [← Finset.sum_mul, pY.sum_toReal_eq_one, one_mul, hf_norm h₀₀] at hle
  have hC_bound (y h) : |f y h - 1| ≤ C :=
    Finset.le_sup' (fun z : Y × H ↦ |f z.1 z.2 - 1|) (Finset.mem_univ (y, h))
  have hrow_err (h : H) (y₀ : Y) (n : ℕ) : |∑ yneg : Fin n → Y, (∏ j, (pY (yneg j)).toReal) *
      Real.log ((f y₀ h + ∑ j : Fin n, f (yneg j) h) / (n + 1 : ℝ))| ≤
      (C / m) * (Real.sqrt (n + 1 : ℝ))⁻¹ := by
    let w : (Fin n → Y) → ℝ := fun yneg ↦ ∏ j, (pY (yneg j)).toReal
    let A : (Fin n → Y) → ℝ := fun yneg ↦ (f y₀ h + ∑ j, f (yneg j) h) / (n + 1 : ℝ)
    have hw_nn (yneg) : 0 ≤ w yneg := Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hw1 : ∑ yneg, w yneg = 1 := sum_prod_weight_eq_one n pY.sum_toReal_eq_one
    have hmean : ∑ y : Y, (pY y).toReal * (f y h - 1) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, pY.sum_toReal_eq_one]
      exact sub_eq_zero.2 (hf_norm h)
    have hsq : (∑ yneg, w yneg * |A yneg - 1|) ^ 2 ≤ (C * (Real.sqrt (n + 1 : ℝ))⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← div_eq_mul_inv]
      refine (show (∑ yneg, w yneg * |A yneg - 1|) ^ 2 ≤ ∑ yneg, w yneg * (A yneg - 1) ^ 2 by
        simpa [← mul_assoc, Real.mul_self_sqrt (hw_nn _), mul_pow, Real.sq_sqrt (hw_nn _), sq_abs,
          hw1] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun yneg ↦ Real.sqrt (w yneg)) (fun yneg ↦ Real.sqrt (w yneg) * |A yneg - 1|)).trans ?_
      simp_rw [show ∀ yneg, A yneg - 1 = ((f y₀ h - 1) + ∑ j : Fin n, (f (yneg j) h - 1)) /
        (n + 1 : ℝ) from fun yneg ↦ by
        have : (n + 1 : ℝ) ≠ 0 := by positivity
        simp only [A, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]; field_simp [this]; ring]
      exact pi_second_moment_bound (fun _ ↦ ENNReal.toReal_nonneg) pY.sum_toReal_eq_one hmean
        (fun y ↦ hC_bound y h) y₀ n
    calc |∑ yneg, w yneg * Real.log (A yneg)| ≤ m⁻¹ * ∑ yneg, w yneg * |A yneg - 1| := by
          rw [Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun yneg _ ↦ ?_
          have hA : m ≤ A yneg := (le_div_iff₀ (by positivity)).2 <| by
            linarith [(by simp : (n : ℝ) * m = ∑ _ : Fin n, m).trans_le
              (Finset.sum_le_sum fun j _ ↦ hm_le (yneg j) h), hm_le y₀ h]
          rw [abs_mul, abs_of_nonneg (hw_nn yneg), ← mul_left_comm]
          exact mul_le_mul_of_nonneg_left (abs_log_le_inv_mul_abs_sub_one hm_pos hm1 hA)
            (hw_nn yneg)
      _ ≤ (C / m) * (Real.sqrt (n + 1 : ℝ))⁻¹ := (mul_le_mul_of_nonneg_left (le_of_sq_le_sq hsq
          (mul_nonneg ((abs_nonneg _).trans (hC_bound y₀₀ h₀₀)) (by positivity)))
          (inv_pos.2 hm_pos).le).trans_eq (by ring)
  have herr (n : ℕ) : ‖infoNCE pYH f n - ∑ z : Y × H, (pYH z).toReal * Real.log (f z.1 z.2)‖ ≤
      (C / m) * (Real.sqrt (n + 1 : ℝ))⁻¹ := by
    have h_in (h : H) (y₀ : Y) : ∑ yneg : Fin n → Y, (∏ j, (pY (yneg j)).toReal) *
        Real.log (f y₀ h / ((f y₀ h + ∑ j, f (yneg j) h) / (n + 1 : ℝ))) = Real.log (f y₀ h) -
        ∑ yneg : Fin n → Y, (∏ j, (pY (yneg j)).toReal) *
          Real.log ((f y₀ h + ∑ j, f (yneg j) h) / (n + 1 : ℝ)) := by
      simp_rw [show ∀ yneg : Fin n → Y, Real.log (f y₀ h / ((f y₀ h + ∑ j, f (yneg j) h) /
          (n + 1 : ℝ))) = Real.log (f y₀ h) - Real.log ((f y₀ h + ∑ j, f (yneg j) h) /
          (n + 1 : ℝ)) from fun yneg ↦ Real.log_div (hf_pos y₀ h).ne'
          (div_pos (infoNCE_den_pos f hf_pos y₀ yneg h) (by positivity)).ne',
        mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_prod_weight_eq_one n pY.sum_toReal_eq_one, one_mul]
    have hdecomp : infoNCE pYH f n - ∑ z : Y × H, (pYH z).toReal * Real.log (f z.1 z.2) =
        -∑ h : H, ∑ y₀ : Y, (pYH (y₀, h)).toReal * ∑ yneg : Fin n → Y,
          (∏ j, (pY (yneg j)).toReal) *
            Real.log ((f y₀ h + ∑ j, f (yneg j) h) / (n + 1 : ℝ)) := by
      rw [infoNCE_eq_sum_log_div_mean pYH f hf_pos n]
      change (∑ h : H, ∑ y₀ : Y, (pYH (y₀, h)).toReal * ∑ yneg : Fin n → Y,
        (∏ j, (pY (yneg j)).toReal) * _) - _ = _
      simp_rw [h_in, mul_sub, Finset.sum_sub_distrib]
      rw [Fintype.sum_prod_type, Finset.sum_comm (f := fun y₀ h ↦
        (pYH (y₀, h)).toReal * Real.log (f y₀ h))]; ring
    have hpt (h : H) (y₀ : Y) : |(pYH (y₀, h)).toReal * ∑ yneg : Fin n → Y,
        (∏ j, (pY (yneg j)).toReal) * Real.log ((f y₀ h + ∑ j, f (yneg j) h) / (n + 1 : ℝ))| ≤
        (pYH (y₀, h)).toReal * ((C / m) * (Real.sqrt (n + 1 : ℝ))⁻¹) := by
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hrow_err h y₀ n) ENNReal.toReal_nonneg
    rw [hdecomp, Real.norm_eq_abs, abs_neg]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun h _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun y₀ _ ↦ hpt h y₀).trans_eq ?_
    simp_rw [← Finset.sum_mul]; rw [Finset.sum_comm, ← Fintype.sum_prod_type',
      pYH.sum_toReal_eq_one, one_mul]
  exact tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) herr <|
    by simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        tendsto_const_nhds)))

/-- Optimal density-ratio critic $f^\star(y, h) = p_{YH}(y, h) / (p_Y(y)\, p_H(h))$. -/
@[expose] def fStar (pYH : PMF (Y × H)) (y : Y) (h : H) : ℝ :=
  (pYH (y, h)).toReal / ((pYH.map Prod.fst y).toReal * (pYH.map Prod.snd h).toReal)

/-- Definitional unfolding of `fStar`. -/
lemma fStar_def (pYH : PMF (Y × H)) (y : Y) (h : H) : fStar pYH y h =
    (pYH (y, h)).toReal / ((pYH.map Prod.fst y).toReal * (pYH.map Prod.snd h).toReal) := rfl

/-- Strict positivity of `fStar pYH` whenever `pYH` has full support. -/
theorem fStar_pos {pYH : PMF (Y × H)} (hpos : ∀ z : Y × H, 0 < (pYH z).toReal) (y : Y) (h : H) :
    0 < fStar pYH y h := by
  obtain ⟨h0, hy, hh⟩ := pYH_pos_parts pYH ((pmf_toReal_eq_zero pYH (y, h)).not.1 (hpos _).ne')
  exact div_pos h0 (mul_pos hy hh)

/-- Marginal normalization `∑ y, (pYH.map Prod.fst y).toReal * fStar pYH y h = 1`. -/
theorem sum_toReal_mul_fStar [Fintype Y] {pYH : PMF (Y × H)}
    (hpos : ∀ z : Y × H, 0 < (pYH z).toReal) (h : H) :
    ∑ y : Y, (pYH.map Prod.fst y).toReal * fStar pYH y h = 1 := by
  obtain ⟨⟨y₀, _⟩, _⟩ := pYH.support_nonempty
  have hh_p := (pYH_pos_parts pYH ((pmf_toReal_eq_zero pYH (y₀, h)).not.1 (hpos _).ne')).2.2
  simp_rw [show ∀ y : Y, (pYH.map Prod.fst y).toReal * fStar pYH y h =
      (pYH (y, h)).toReal / (pYH.map Prod.snd h).toReal from fun y ↦ by
    have hy_p := (pYH_pos_parts pYH ((pmf_toReal_eq_zero pYH (y, h)).not.1 (hpos _).ne')).2.1
    rw [fStar_def]; field_simp [hy_p.ne', hh_p.ne'], ← Finset.sum_div]
  rw [show ∑ y : Y, (pYH (y, h)).toReal = (pYH.map Prod.snd h).toReal by
    rw [pYH.map_snd_apply_fintype, ENNReal.toReal_sum fun y _ ↦ pYH.apply_ne_top (y, h)],
    div_self hh_p.ne']

/-- Asymptotic tightness of InfoNCE at `fStar`:
`infoNCE pYH (fStar pYH) n → ibJointMutualInfo pYH`. -/
theorem tendsto_infoNCE_fStar [Fintype Y] [Fintype H]
    {pYH : PMF (Y × H)} (hpos : ∀ z : Y × H, 0 < (pYH z).toReal) :
    Tendsto (fun n ↦ infoNCE pYH (fStar pYH) n) atTop (𝓝 (ibJointMutualInfo pYH)) := by
  have hlim := tendsto_infoNCE pYH (fStar_pos hpos) (sum_toReal_mul_fStar hpos)
  rwa [show (∑ z : Y × H, (pYH z).toReal * Real.log (fStar pYH z.1 z.2)) =
      ibJointMutualInfo pYH by rw [ibJointMutualInfo_def, Fintype.sum_prod_type]; rfl] at hlim
end InfoNCEAsymptotics

/-! ### 4. Variational IB Lagrangian and $\beta$-VAE Objective -/
section VIBLagrangianAndBetaVAE
variable {X Y H : Type*}
/-- Combined Variational IB Lagrangian `vibCompressionBound pX q r - β * infoNCE pHY f n`. -/
@[expose] def vibLagrangian [Fintype X] [Fintype Y] [Fintype H] (pXY : PMF (X × Y))
    (q : DiscreteChannel X H) (r : PMF H) (f : H → Y → ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  vibCompressionBound (ibSourcePMF pXY) q r - β * infoNCE (ibDecoderJoint pXY q) f n

/-- Definitional unfolding of `vibLagrangian`. -/
lemma vibLagrangian_def [Fintype X] [Fintype Y] [Fintype H] (pXY : PMF (X × Y))
    (q : DiscreteChannel X H) (r : PMF H) (f : H → Y → ℝ) (n : ℕ) (β : ℝ) :
    vibLagrangian pXY q r f n β =
      vibCompressionBound (ibSourcePMF pXY) q r - β * infoNCE (ibDecoderJoint pXY q) f n := rfl

/-- At batch size `B = 1` (`n = 0`), `vibLagrangian` reduces to `vibCompressionBound`. -/
@[simp] theorem vibLagrangian_zero [Fintype X] [Fintype Y] [Fintype H] (pXY : PMF (X × Y))
    (q : DiscreteChannel X H) (r : PMF H) (f : H → Y → ℝ) (β : ℝ) :
    vibLagrangian pXY q r f 0 β = vibCompressionBound (ibSourcePMF pXY) q r := by
  simp [vibLagrangian_def]

/-- Combined VIB Lagrangian upper bound for `β ≥ 0` and supporting prior `r`. -/
theorem ibLagrangian_le_vibLagrangian [Fintype X] [Fintype Y] [Fintype H] (pXY : PMF (X × Y))
    (q : DiscreteChannel X H) (r : PMF H) (f : H → Y → ℝ) (n : ℕ) (β : ℝ)
    (hsupp : ∀ x h, ibSourcePMF pXY x ≠ 0 → q x h ≠ 0 → r h ≠ 0)
    (hf : ∀ h y, 0 < f h y) (hβ : 0 ≤ β) :
    ibLagrangian pXY β q ≤ vibLagrangian pXY q r f n β := by
  rw [ibLagrangian_def, vibLagrangian_def]
  linarith [channelMutualInfoNat_le_vibCompressionBound (ibSourcePMF pXY) q r hsupp,
    mul_le_mul_of_nonneg_left ((ibJointMutualInfo_ibDecoderJoint pXY q).symm ▸
      infoNCE_le_ibJointMutualInfo (ibDecoderJoint pXY q) f hf n) hβ]

/-- Asymptotic limit of `vibLagrangian` at the optimal critic `fStar (ibDecoderJoint pXY q)`. -/
theorem tendsto_vibLagrangian_fStar [Fintype X] [Fintype Y] [Fintype H] (pXY : PMF (X × Y))
    (q : DiscreteChannel X H) (r : PMF H) (β : ℝ)
    (hpos : ∀ z : H × Y, 0 < (ibDecoderJoint pXY q z).toReal) :
    Tendsto (fun n ↦ vibLagrangian pXY q r (fStar (ibDecoderJoint pXY q)) n β) atTop
      (𝓝 (vibCompressionBound (ibSourcePMF pXY) q r - β * ibRelevanceMutualInfo pXY q)) := by
  have hnce := tendsto_infoNCE_fStar hpos; rw [ibJointMutualInfo_ibDecoderJoint] at hnce
  simpa [vibLagrangian_def] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hnce)

/-- Textbook $\beta$-VAE objective (negative $\beta$-ELBO averaged over `pX`). -/
@[expose] def betaVaeObjective [Fintype X] [Fintype H] (pX : PMF X) (q : DiscreteChannel X H)
    (r : PMF H) (s : DiscreteChannel H X) (β : ℝ) : ℝ :=
  (∑ x : X, ∑ h : H, (pX x).toReal * (q x h).toReal * (-Real.log (s h x).toReal)) +
    β * vibCompressionBound pX q r

/-- Definitional unfolding of `betaVaeObjective`. -/
lemma betaVaeObjective_def [Fintype X] [Fintype H] (pX : PMF X) (q : DiscreteChannel X H)
    (r : PMF H) (s : DiscreteChannel H X) (β : ℝ) : betaVaeObjective pX q r s β =
      (∑ x : X, ∑ h : H, (pX x).toReal * (q x h).toReal * (-Real.log (s h x).toReal)) +
        β * vibCompressionBound pX q r := rfl

/-- Exact ELBO KL-gap identity at `β = 1` under support dominance on `r` and `s`. -/
theorem betaVaeObjective_one_sub_entropy_eq [Fintype X] [Fintype H] (pX : PMF X)
    (q : DiscreteChannel X H) (r : PMF H) (s : DiscreteChannel H X)
    (hsuppR : ∀ x h, pX x ≠ 0 → q x h ≠ 0 → r h ≠ 0)
    (hsuppS : ∀ x h, pX x ≠ 0 → q x h ≠ 0 → s h x ≠ 0) :
    betaVaeObjective pX q r s 1 - pmfShannonEntropyReal pX =
      discreteKLDiv (fun z : X × H ↦ (pX z.1).toReal * (q z.1 z.2).toReal)
        (fun z : X × H ↦ (r z.2).toReal * (s z.2 z.1).toReal) := by
  rw [betaVaeObjective_def, one_mul, vibCompressionBound_def, pmfShannonEntropyReal_def,
    show ∑ x : X, Real.negMulLog (pX x).toReal = ∑ x : X, ∑ h : H, (pX x).toReal * (q x h).toReal
      * (-Real.log (pX x).toReal) from Finset.sum_congr rfl fun x _ ↦ by rw [Real.negMulLog,
        ← Finset.sum_mul, ← Finset.mul_sum, (q x).sum_toReal_eq_one, mul_one]; ring,
    discreteKLDiv_eq_sum, Fintype.sum_prod_type, add_sub_assoc]
  simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases hpx : pX x = 0; · simp [hpx]
  by_cases hqh : q x h = 0; · simp [hqh]
  have hpx_p := ENNReal.toReal_pos hpx (pX.apply_ne_top x)
  have hqh_p := ENNReal.toReal_pos hqh ((q x).apply_ne_top h)
  have hrh_p := ENNReal.toReal_pos (hsuppR x h hpx hqh) (r.apply_ne_top h)
  have hsh_p := ENNReal.toReal_pos (hsuppS x h hpx hqh) ((s h).apply_ne_top x)
  rw [Real.log_div hqh_p.ne' hrh_p.ne', Real.log_div (mul_pos hpx_p hqh_p).ne'
    (mul_pos hrh_p hsh_p).ne', Real.log_mul hpx_p.ne' hqh_p.ne',
    Real.log_mul hrh_p.ne' hsh_p.ne']; ring

/-- Exact ELBO entropy lower bound at `β = 1`: `H(pX) ≤ betaVaeObjective pX q r s 1`. -/
theorem pmfShannonEntropyReal_le_betaVaeObjective_one [Fintype X] [Fintype H] (pX : PMF X)
    (q : DiscreteChannel X H) (r : PMF H) (s : DiscreteChannel H X)
    (hsuppR : ∀ x h, pX x ≠ 0 → q x h ≠ 0 → r h ≠ 0)
    (hsuppS : ∀ x h, pX x ≠ 0 → q x h ≠ 0 → s h x ≠ 0) :
    pmfShannonEntropyReal pX ≤ betaVaeObjective pX q r s 1 := by
  have hq1 : ∑ z : X × H, (r z.2).toReal * (s z.2 z.1).toReal = 1 :=
    (Fintype.sum_equiv (Equiv.prodComm X H) _ _ fun _ ↦ rfl).trans (sum_prod_channel_eq_one r s)
  linarith [betaVaeObjective_one_sub_entropy_eq pX q r s hsuppR hsuppS, discreteKLDiv_nonneg
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (sum_prod_channel_eq_one pX q) hq1
    fun ⟨x, h⟩ h0 ↦ by_contra fun hnz ↦ absurd h0 <| mul_ne_zero
      ((pmf_toReal_eq_zero r h).not.2 (hsuppR x h ((pmf_toReal_eq_zero _ _).not.1
        (left_ne_zero_of_mul hnz)) ((pmf_toReal_eq_zero _ _).not.1 (right_ne_zero_of_mul hnz))))
      ((pmf_toReal_eq_zero (s h) x).not.2 (hsuppS x h ((pmf_toReal_eq_zero _ _).not.1
        (left_ne_zero_of_mul hnz)) ((pmf_toReal_eq_zero _ _).not.1 (right_ne_zero_of_mul hnz))))]

/-- Comparison between autoencoding IB Lagrangian and $\beta$-VAE objective for `0 < β`. -/
theorem ibLagrangian_self_le_betaVaeObjective [Fintype X] [Fintype H] (pX : PMF X)
    (q : DiscreteChannel X H) (r : PMF H) (s : DiscreteChannel H X) {β : ℝ} (hβ : 0 < β)
    (hsuppR : ∀ x h, pX x ≠ 0 → q x h ≠ 0 → r h ≠ 0)
    (hsuppS : ∀ x h, pX x ≠ 0 → q x h ≠ 0 → s h x ≠ 0) :
    ibLagrangian (pX.map fun x ↦ (x, x)) β q ≤
      β * (betaVaeObjective pX q r s β⁻¹ - pmfShannonEntropyReal pX) := by
  classical
  let pXX := pX.map fun x ↦ (x, x)
  have hsrc : ibSourcePMF pXX = pX := by rw [ibSourcePMF_def, PMF.map_comp]; exact PMF.map_id pX
  have hrel_pmf : ibRelevancePMF pXX = pX := by
    rw [ibRelevancePMF_def, PMF.map_comp]; exact PMF.map_id pX
  have hpXX (x y : X) : pXX (x, y) = if x = y then pX x else 0 := by
    rw [PMF.map_apply, tsum_eq_single x]; · simp [eq_comm]
    · intro _ ha; split_ifs with h; · exact absurd (congrArg Prod.fst h).symm ha
      · rfl
  have hrel_eq : ibRelevanceMutualInfo pXX q = channelMutualInfoNat pX q := by
    rw [ibRelevanceMutualInfo_def, ibEncoderMarginal_def, hsrc, hrel_pmf,
      channelMutualInfoNat_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [show (ibDecoderJoint pXX q (h, y)).toReal = (pX y).toReal * (q y h).toReal by
      rw [toReal_ibDecoderJoint_apply, Finset.sum_eq_single y]; · simp [hpXX]
      · exact fun _ _ hxy ↦ by simp [hpXX, hxy]
      · exact fun hy ↦ absurd (Finset.mem_univ y) hy]
    by_cases hy : (pX y).toReal = 0; · simp [hy]
    · rw [mul_comm (channelOutputPMF pX q h).toReal, mul_div_mul_left _ _ hy]
  have helbo := pmfShannonEntropyReal_le_betaVaeObjective_one pX q (channelOutputPMF pX q) s
    (fun x h hx hq ↦ by
      rw [channelOutputPMF_def, PMF.bind_apply, ne_eq, tsum_eq_zero_iff]; push Not
      exact ⟨x, mul_ne_zero hx hq⟩) hsuppS
  rw [betaVaeObjective_def, one_mul, vibCompressionBound_channelOutputPMF] at helbo
  have hcomp := channelMutualInfoNat_le_vibCompressionBound pX q r hsuppR
  rw [ibLagrangian_def, hsrc, hrel_eq, betaVaeObjective_def,
    show β * ((∑ x, ∑ h, (pX x).toReal * (q x h).toReal * (-Real.log (s h x).toReal)) +
      β⁻¹ * vibCompressionBound pX q r - pmfShannonEntropyReal pX) = vibCompressionBound pX q r +
      β * ((∑ x, ∑ h, (pX x).toReal * (q x h).toReal * (-Real.log (s h x).toReal)) -
        pmfShannonEntropyReal pX) by field_simp [hβ.ne']; ring]
  nlinarith
end VIBLagrangianAndBetaVAE

/-! ### 5. Non-Degenerate Binary Witness -/
section VIBWitness
/-- Skewed binary latent prior on `Fin 2` assigning mass `2 / 3` to `0` and `1 / 3` to `1`. -/
@[expose] def vibWitnessPrior : PMF (Fin 2) :=
  PMF.ofFintype (fun h : Fin 2 ↦ ENNReal.ofReal (if h = 0 then 2 / 3 else 1 / 3)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num), Fin.sum_univ_two]
    norm_num)

/-- Definitional unfolding of `vibWitnessPrior`. -/
lemma vibWitnessPrior_def : vibWitnessPrior = PMF.ofFintype
    (fun h : Fin 2 ↦ ENNReal.ofReal (if h = 0 then 2 / 3 else 1 / 3)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num), Fin.sum_univ_two]
      norm_num) := rfl

/-- Non-degenerate `Fin 2 × Fin 2` VIB witness verifying strict compression, InfoNCE, Lagrangian,
and ELBO inequalities at `B = 1` and `B = 2`. -/
theorem vibWitness_strict_bounds :
    let pXY := ibWitnessJointPMF; let q := ibWitnessEncoder; let r := vibWitnessPrior
    let f := fStar (ibDecoderJoint pXY q); let pX := ibSourcePMF pXY
    channelMutualInfoNat pX q < vibCompressionBound pX q r ∧
      infoNCE (ibDecoderJoint pXY q) f 0 = 0 ∧
      infoNCE (ibDecoderJoint pXY q) f 1 = Real.log (84375 / 65536) / 16 ∧
      infoNCE (ibDecoderJoint pXY q) f 0 < infoNCE (ibDecoderJoint pXY q) f 1 ∧
      infoNCE (ibDecoderJoint pXY q) f 1 < ibRelevanceMutualInfo pXY q ∧
      ibLagrangian pXY 1 q < vibLagrangian pXY q r f 1 1 ∧
      vibLagrangian pXY q r f 1 1 < vibLagrangian pXY q r f 0 1 ∧
      pmfShannonEntropyReal pX < betaVaeObjective pX q r q 1 := by
  intro pXY q r f pX
  have hsrc : pX = PMF.uniformFintype (Fin 2) := map_fst_channelJointPMF _ _
  have hpX (x : Fin 2) : (ibSourcePMF pXY x).toReal = 1 / 2 := by
    change (pX x).toReal = _; rw [hsrc, PMF.uniformFintype_apply]; norm_num
  have hq_val (x h : Fin 2) : (q x h).toReal = if x = h then 3 / 4 else 1 / 4 := by
    rw [show q x h = PMF.ofFintype
        (fun y : Fin 2 ↦ ENNReal.ofReal (if x = y then 3 / 4 else 1 / 4))
      (by rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num)]
          fin_cases x <;> simp [Fin.sum_univ_two] <;> norm_num) h from rfl,
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  have hpXY_val (x y : Fin 2) : (pXY (x, y)).toReal = if x = y then 3 / 8 else 1 / 8 := by
    change (channelJointPMF (PMF.uniformFintype (Fin 2)) ibWitnessEncoder (x, y)).toReal = _
    rw [channelJointPMF_apply, ENNReal.toReal_mul, ← hsrc, hpX x, hq_val]; split_ifs <;> norm_num
  have hpH (h : Fin 2) : (ibEncoderMarginal pXY q h).toReal = 1 / 2 := by
    rw [toReal_ibEncoderMarginal_apply, Fin.sum_univ_two]; fin_cases h <;> simp [hpX, hq_val] <;>
      norm_num
  have hpY (y : Fin 2) : (ibRelevancePMF pXY y).toReal = 1 / 2 := by
    rw [toReal_ibRelevancePMF_apply, Fin.sum_univ_two]; fin_cases y <;> simp [hpXY_val] <;> norm_num
  have hpHY (h y : Fin 2) : (ibDecoderJoint pXY q (h, y)).toReal =
      if h = y then 5 / 16 else 3 / 16 := by
    rw [toReal_ibDecoderJoint_apply, Fin.sum_univ_two]; fin_cases h <;> fin_cases y <;>
      simp [hpXY_val, hq_val] <;> norm_num
  have hr_val (h : Fin 2) : (r h).toReal = if h = 0 then 2 / 3 else 1 / 3 := by
    change (vibWitnessPrior h).toReal = _; rw [vibWitnessPrior_def, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  have hr_ne (h : Fin 2) : r h ≠ 0 :=
    (pmf_toReal_eq_zero r h).not.1 (by rw [hr_val]; split_ifs <;> norm_num)
  have hq_ne (x h : Fin 2) : q x h ≠ 0 :=
    (pmf_toReal_eq_zero (q x) h).not.1 (by rw [hq_val]; split_ifs <;> norm_num)
  have hcomp_lt : channelMutualInfoNat pX q < vibCompressionBound pX q r := by
    refine lt_of_le_of_ne (channelMutualInfoNat_le_vibCompressionBound pX q r fun _ h _ _ ↦
      hr_ne h) (Ne.symm (mt (vibCompressionBound_eq_channelMutualInfoNat_iff pX q r
      fun _ h _ _ ↦ hr_ne h).1 fun heq ↦ ?_))
    have h0 := congrArg (fun p : PMF (Fin 2) ↦ (p 0).toReal) heq
    rw [hr_val 0, show (channelOutputPMF pX q 0).toReal = 1 / 2 from hpH 0] at h0; norm_num at h0
  have hf_val (h y : Fin 2) : f h y = if h = y then 5 / 4 else 3 / 4 := by
    simp only [f, fStar_def, map_fst_ibDecoderJoint, map_snd_ibDecoderJoint, hpHY, hpH, hpY]
    split_ifs <;> norm_num
  have hlog_id : Real.log (84375 / 65536 : ℝ) = 5 * Real.log (5 / 4) + 3 * Real.log (3 / 4) := by
    rw [show (84375 / 65536 : ℝ) = (5 / 4 : ℝ) ^ 5 * (3 / 4 : ℝ) ^ 3 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have hnce1 : infoNCE (ibDecoderJoint pXY q) f 1 = Real.log (84375 / 65536) / 16 := by
    rw [infoNCE_eq_sum_log_div_mean _ _ (fun h y ↦ by rw [hf_val]; split_ifs <;> norm_num) 1]
    simp only [Nat.cast_one]
    have hsum_neg (h₀ y : Fin 2) : ∑ yneg : Fin 1 → Fin 2, (∏ j : Fin 1,
        ((ibDecoderJoint pXY q).map Prod.fst (yneg j)).toReal) * Real.log (f h₀ y /
          ((f h₀ y + ∑ j : Fin 1, f (yneg j) y) / (1 + 1 : ℝ))) = (1 / 2 : ℝ) *
        (Real.log (f h₀ y / ((f h₀ y + f 0 y) / 2)) +
          Real.log (f h₀ y / ((f h₀ y + f 1 y) / 2))) := by
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ (fun a : Fin 2 ↦
          ((ibDecoderJoint pXY q).map Prod.fst a).toReal * Real.log (f h₀ y /
            ((f h₀ y + f a y) / 2))) (fun _ ↦ by simp; norm_num), Fin.sum_univ_two,
        map_fst_ibDecoderJoint, hpH 0, hpH 1]; ring
    simp_rw [hsum_neg]; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, hpHY, hf_val, ↓reduceIte, zero_ne_one, one_ne_zero]
    norm_num [Real.log_one, hlog_id]; ring
  have hrel_val : ibRelevanceMutualInfo pXY q = Real.log (84375 / 65536) / 8 := by
    rw [ibRelevanceMutualInfo_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, hpHY, hpH, hpY, ↓reduceIte, zero_ne_one, one_ne_zero]
    norm_num [hlog_id]; ring
  have hlog_pos : 0 < Real.log (84375 / 65536 : ℝ) := Real.log_pos (by norm_num)
  have helbo_lt : pmfShannonEntropyReal pX < betaVaeObjective pX q r q 1 := by
    have hkl : 0 < discreteKLDiv
        (fun z : Fin 2 × Fin 2 ↦ (pX z.1).toReal * (q z.1 z.2).toReal)
        (fun z : Fin 2 × Fin 2 ↦ (r z.2).toReal * (q z.2 z.1).toReal) :=
      PaperLib.InformationTheory.discreteKLDiv_pos_of_ne
        (isProbDist_iff.2 ⟨fun _ ↦ by positivity,
        sum_prod_channel_eq_one pX q⟩) (isProbDist_iff.2 ⟨fun _ ↦ by positivity,
        (Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ ↦ rfl).trans
          (sum_prod_channel_eq_one r q)⟩) (fun ⟨x, h⟩ h0 ↦ absurd h0 <| mul_ne_zero
        ((pmf_toReal_eq_zero r h).not.2 (hr_ne h))
        ((pmf_toReal_eq_zero (q h) x).not.2 (hq_ne h x))) fun heq ↦ by
        have h00 := congrFun heq (0, 0); rw [hpX 0, hq_val 0 0, hr_val 0] at h00; norm_num at h00
    linarith [betaVaeObjective_one_sub_entropy_eq pX q r q
      (fun _ h _ _ ↦ hr_ne h) (fun x h _ _ ↦ hq_ne h x)]
  refine ⟨hcomp_lt, infoNCE_zero_eq_zero _ _, hnce1,
    by rw [infoNCE_zero_eq_zero, hnce1]; linarith, by rw [hnce1, hrel_val]; linarith,
    by rw [ibLagrangian_def, vibLagrangian_def]; linarith [hnce1, hrel_val],
    by rw [vibLagrangian_def, vibLagrangian_def, infoNCE_zero_eq_zero]; linarith [hnce1],
    helbo_lt⟩
end VIBWitness
end InformationTheory
end
