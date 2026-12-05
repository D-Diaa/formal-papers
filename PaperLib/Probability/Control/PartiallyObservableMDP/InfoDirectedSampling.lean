/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Control.PartiallyObservableMDP.BeliefReward
public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.Analysis.MeanInequalities

/-!
# Bayesian Partially Observable Markov Decision Processes: Information-Directed Sampling

Operator-theoretic discounted cost calculus, Young–Hölder inequalities, one-step sub-optimality
regret recursion, Shannon–Bregman discounted information gain, entropy telescoping, generalized
$\alpha$-information ratios ($\alpha \in [0, 1]$), discounted Information-Directed Sampling
($\mathrm{IDS}(\alpha)$) regret bounds, and sharpness witnesses on `Bool`.

## Main declarations

* `PaperLib.ProbabilityTheory.discountedCostBellmanOp`,
  `PaperLib.ProbabilityTheory.discountedCostOp`, `PaperLib.ProbabilityTheory.discountedCostOp_eq`,
  `PaperLib.ProbabilityTheory.discountedCostOp_unique`,
  `PaperLib.ProbabilityTheory.discountedCostOp_mono`,
  `PaperLib.ProbabilityTheory.discountedCostOp_nonneg`,
  `PaperLib.ProbabilityTheory.discountedCostOp_add`,
  `PaperLib.ProbabilityTheory.discountedCostOp_smul`,
  `PaperLib.ProbabilityTheory.discountedCostOp_const`,
  `PaperLib.ProbabilityTheory.discountedCostOp_le_rpow_mul_rpow`: discounted cost operator, Banach
  fixed point, linearity, and Young–Hölder inequality.
* `PaperLib.ProbabilityTheory.pomdpOneStepRegret`,
  `PaperLib.ProbabilityTheory.pomdpOneStepRegret_nonneg`,
  `PaperLib.ProbabilityTheory.pomdpOneStepRegret_stationary`,
  `PaperLib.ProbabilityTheory.pomdpRegret_recursion`,
  `PaperLib.ProbabilityTheory.pomdpRegret_eq_discountedCostOp`: one-step regret and Bellman
  recursion.
* `PaperLib.ProbabilityTheory.pmfRelEntropyReal`,
  `PaperLib.ProbabilityTheory.pmfRelEntropyReal_nonneg`,
  `PaperLib.ProbabilityTheory.sum_pomdpObsMarginal_mul_pmfRelEntropyReal`,
  `PaperLib.ProbabilityTheory.discountedInfoGain`,
  `PaperLib.ProbabilityTheory.discountedInfoGain_eq_sub`,
  `PaperLib.ProbabilityTheory.discountedInfoGain_stationary`,
  `PaperLib.ProbabilityTheory.discountedInfoGain_nonneg`,
  `PaperLib.ProbabilityTheory.discountedInfoGain_pos_of_entropy_pos`,
  `PaperLib.ProbabilityTheory.entropyDiffFun`,
  `PaperLib.ProbabilityTheory.discountedCostOp_entropyDiffFun_eq`: relative entropy, discounted
  information gain, and entropy telescoping.
* `PaperLib.ProbabilityTheory.pomdpInfoRatio`, `PaperLib.ProbabilityTheory.pomdpSupInfoRatio`,
  `PaperLib.ProbabilityTheory.pomdpIDSObj`,
  `PaperLib.ProbabilityTheory.pomdpIDSObj_eq_rpow_pomdpInfoRatio`,
  `PaperLib.ProbabilityTheory.pomdpRegret_le_infoRatio_bound`,
  `PaperLib.ProbabilityTheory.pomdpRegret_le_infoRatio_bound_zero`,
  `PaperLib.ProbabilityTheory.pomdpRegret_le_infoRatio_bound_one`,
  `PaperLib.ProbabilityTheory.exists_discountedCostOp_young_sharpness_bool`,
  `PaperLib.ProbabilityTheory.exists_pomdpRegret_infoRatio_sharpness_bool`: $\alpha$-information
  ratio, monotone IDS objective, regret bounds ($\alpha \in [0, 1]$), and `Bool` sharpness
  witnesses.

## References

* D. Russo and B. Van Roy, *Learning to Optimize via Information-Directed Sampling*,
  Operations Research 66(1) (2017), 230–252, DOI: `10.1287/opre.2017.1663`.
* V. Krishnamurthy and B. Wahlberg, *Partially Observed Markov Decision Process Multiarmed
  Bandits—Structural Results*, Mathematics of Operations Research 34(2) (2009), 287–302,
  DOI: `10.1287/moor.1080.0371`.
* M. L. Puterman, *Markov Decision Processes*, Wiley, 1994, DOI: `10.1002/9780470316887`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, ISBN 978-0-19-953525-5, DOI: `10.1093/acprof:oso/9780199535255.001.0001`.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, ISBN 0-691-08069-0,
  DOI: `10.1515/9781400873173`.
-/

public section

open Filter InformationTheory MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

private lemma PMF.sum_toReal_eq_one {ι : Type*} [Fintype ι] (p : PMF ι) :
    ∑ i : ι, (p i).toReal = 1 := by
  have hsum : ∑ i : ι, p i = 1 := by
    have h := p.tsum_coe
    rwa [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun i _ ↦ p.apply_ne_top i), hsum, ENNReal.toReal_one]

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

noncomputable section

private lemma abs_sum_pmf_toReal_mul_le {ι : Type*} [Fintype ι] (p : PMF ι) {f : ι → ℝ} {M : ℝ}
    (hf : ∀ i, |f i| ≤ M) : |∑ i : ι, (p i).toReal * f i| ≤ M := by
  calc |∑ i : ι, (p i).toReal * f i| ≤ ∑ i : ι, |(p i).toReal * f i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, (p i).toReal * |f i| :=
      Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ i : ι, (p i).toReal * M :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i) ENNReal.toReal_nonneg
    _ = M := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma norm_beliefOp_sub_le_of_mono_add_const {S : Type*}
    {F : BeliefValueFun S → BeliefValueFun S} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hmono : Monotone F)
    (hshift : ∀ (V : BeliefValueFun S) (c : ℝ),
      F (V + pomdpConstFun S c) = F V + pomdpConstFun S (γ * c))
    (V W : BeliefValueFun S) : ‖F V - F W‖ ≤ γ * ‖V - W‖ := by
  refine (beliefValueFun_norm_le_iff (mul_nonneg hγ₀ (norm_nonneg (V - W)))).mpr fun b ↦ ?_
  have hVW : V ≤ W + pomdpConstFun S ‖V - W‖ := fun b' ↦ by
    have hn := beliefValueFun_abs_sub_le_norm V W b'
    rw [WeightedSupFun.coe_add, pomdpConstFun_apply]; linarith [le_abs_self (V b' - W b')]
  have hWV : W ≤ V + pomdpConstFun S ‖V - W‖ := fun b' ↦ by
    have hn := beliefValueFun_abs_sub_le_norm W V b'; rw [norm_sub_rev] at hn
    rw [WeightedSupFun.coe_add, pomdpConstFun_apply]; linarith [le_abs_self (W b' - V b')]
  have hup := hmono hVW b; have hlo := hmono hWV b
  rw [hshift, WeightedSupFun.coe_add, pomdpConstFun_apply] at hup hlo
  rw [WeightedSupFun.coe_sub]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma fixedPoint_beliefOp_le_of_op_le {S : Type*}
    {F : BeliefValueFun S → BeliefValueFun S} {K : ℝ≥0} (hmono : Monotone F)
    (hf : ContractingWith K F) {V : BeliefValueFun S} (hV : F V ≤ V) : hf.fixedPoint F ≤ V := by
  have hiter : ∀ k : ℕ, F^[k] V ≤ V := fun k ↦ Nat.rec le_rfl
    (fun k ih ↦ Function.iterate_succ_apply' F k V ▸ (hmono ih).trans hV) k
  exact fun b ↦ le_of_tendsto'
    ((WeightedSupFun.continuous_apply b).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint V))
    fun k ↦ hiter k b

private def entropyBeliefFun (S : Type*) [Fintype S] : BeliefValueFun S :=
  WeightedSupFun.ofFun (C := max 0 (Real.log (Fintype.card S))) pmfShannonEntropyReal
    (le_max_left 0 _) fun b ↦ by
      rw [mul_one, abs_of_nonneg (pmfShannonEntropyReal_nonneg b)]
      exact (pmfShannonEntropyReal_le_log_card b).trans (le_max_right _ _)

/-! ### Cumulative Discounted Cost Operator -/

section DiscountedCost
variable {S Y A : Type*} [Fintype S] [Fintype Y] [Fintype A]
  (T : S → A → PMF S) (O : S → A → PMF Y)

section BellmanOp
variable (γ : ℝ) (π : PMF S → PMF A) (f : BeliefValueFun S)

/-- Affine Bellman operator for cumulative discounted cost
$(T_{f, \pi} W)(b) = f(b) + \gamma \sum_a \pi(a \mid b) \sum_y p_b(y \mid a)\,W(b'_{ay})$. -/
def discountedCostBellmanOp (W : BeliefValueFun S) : BeliefValueFun S :=
  WeightedSupFun.ofFun (C := ‖f‖ + |γ| * ‖W‖)
    (fun b ↦ f b + γ * ∑ a : A, (π b a).toReal *
      ∑ y : Y, (pomdpObsMarginal O b a y).toReal * W (pomdpPosteriorBelief T O b a y))
    (by positivity) fun b ↦ by
      rw [mul_one]
      have hfut : |∑ a : A, (π b a).toReal *
          ∑ y : Y, (pomdpObsMarginal O b a y).toReal * W (pomdpPosteriorBelief T O b a y)| ≤ ‖W‖ :=
        abs_sum_pmf_toReal_mul_le (π b) fun a ↦
          abs_sum_pmf_toReal_mul_le (pomdpObsMarginal O b a) fun y ↦
            beliefValueFun_abs_apply_le_norm W (pomdpPosteriorBelief T O b a y)
      refine (abs_add_le _ _).trans ?_; rw [abs_mul]
      exact add_le_add (beliefValueFun_abs_apply_le_norm f b)
        (mul_le_mul_of_nonneg_left hfut (abs_nonneg γ))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.discountedCostBellmanOp`. -/
lemma discountedCostBellmanOp_def (W : BeliefValueFun S) :
    (discountedCostBellmanOp T O γ π f W : PMF S → ℝ) = fun b ↦ f b + γ * ∑ a : A,
      (π b a).toReal * ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
        W (pomdpPosteriorBelief T O b a y) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.discountedCostBellmanOp`. -/
@[simp, grind =]
lemma discountedCostBellmanOp_apply (W : BeliefValueFun S) (b : PMF S) :
    discountedCostBellmanOp T O γ π f W b = f b + γ * ∑ a : A, (π b a).toReal *
      ∑ y : Y, (pomdpObsMarginal O b a y).toReal * W (pomdpPosteriorBelief T O b a y) := by rfl

/-- Constant-shift equivariance
$T_{f, \pi}(W + c\,\mathbf{1}) = T_{f, \pi} W + \gamma c\,\mathbf{1}$. -/
theorem discountedCostBellmanOp_add_const (W : BeliefValueFun S) (c : ℝ) :
    discountedCostBellmanOp T O γ π f (W + pomdpConstFun S c) =
      discountedCostBellmanOp T O γ π f W + pomdpConstFun S (γ * c) := by
  ext b; rw [discountedCostBellmanOp_apply, WeightedSupFun.coe_add, discountedCostBellmanOp_apply,
    pomdpConstFun_apply]
  have hy : ∀ a : A, (∑ y : Y, (pomdpObsMarginal O b a y).toReal *
      (W + pomdpConstFun S c) (pomdpPosteriorBelief T O b a y)) =
      (∑ y : Y, (pomdpObsMarginal O b a y).toReal * W (pomdpPosteriorBelief T O b a y)) + c :=
    fun a ↦ by simp_rw [WeightedSupFun.coe_add, pomdpConstFun_apply, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  simp_rw [hy, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  ring

end BellmanOp

/-- For $\gamma \ge 0$, `discountedCostBellmanOp` is monotone in its continuation value. -/
theorem discountedCostBellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : PMF S → PMF A)
    (f : BeliefValueFun S) : Monotone (discountedCostBellmanOp T O γ π f) := fun _ _ hVW b ↦ by
  rw [discountedCostBellmanOp_apply, discountedCostBellmanOp_apply]; gcongr with a _ y; exact hVW _

/-- Supremum-norm Lipschitz bound $\|T_{f, \pi} V - T_{f, \pi} W\| \le \gamma \|V - W\|$. -/
theorem norm_discountedCostBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (π : PMF S → PMF A)
    (f V W : BeliefValueFun S) :
    ‖discountedCostBellmanOp T O γ π f V - discountedCostBellmanOp T O γ π f W‖ ≤ γ * ‖V - W‖ :=
  norm_beliefOp_sub_le_of_mono_add_const hγ₀ (discountedCostBellmanOp_mono T O hγ₀ π f)
    (discountedCostBellmanOp_add_const T O γ π f) V W

/-- For $\gamma \in [0, 1)$, `discountedCostBellmanOp` is a $\gamma$-contraction. -/
theorem contractingWith_discountedCostBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : PMF S → PMF A) (f : BeliefValueFun S) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (discountedCostBellmanOp T O γ π f) := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (discountedCostBellmanOp T O γ π f V) (discountedCostBellmanOp T O γ π f W) ≤
    γ * dist V W
  simpa only [dist_eq_norm] using norm_discountedCostBellmanOp_sub_le T O hγ₀ π f V W

section CostFixedPoint
variable (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : PMF S → PMF A)

/-- Cumulative discounted cost $C_f(\pi, \cdot) \in \mathrm{BeliefValueFun}(S)$
for $\gamma \in [0, 1)$. -/
def discountedCostOp (f : BeliefValueFun S) : BeliefValueFun S :=
  (contractingWith_discountedCostBellmanOp T O hγ₀ hγ₁ π f).fixedPoint
    (discountedCostBellmanOp T O γ π f)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.discountedCostOp`. -/
lemma discountedCostOp_def (f : BeliefValueFun S) : discountedCostOp T O γ hγ₀ hγ₁ π f =
    (contractingWith_discountedCostBellmanOp T O hγ₀ hγ₁ π f).fixedPoint
      (discountedCostBellmanOp T O γ π f) := by rfl

/-- Fixed-point equation $T_{f, \pi} C_f(\pi, \cdot) = C_f(\pi, \cdot)$. -/
@[simp, grind =]
theorem discountedCostOp_eq (f : BeliefValueFun S) :
    discountedCostBellmanOp T O γ π f (discountedCostOp T O γ hγ₀ hγ₁ π f) =
      discountedCostOp T O γ hγ₀ hγ₁ π f :=
  (contractingWith_discountedCostBellmanOp T O hγ₀ hγ₁ π f).fixedPoint_isFixedPt

/-- Pointwise fixed-point expansion of `discountedCostOp` at belief `b`. -/
theorem discountedCostOp_apply_eq (f : BeliefValueFun S) (b : PMF S) :
    discountedCostOp T O γ hγ₀ hγ₁ π f b = f b + γ * ∑ a : A, (π b a).toReal *
      ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
        discountedCostOp T O γ hγ₀ hγ₁ π f (pomdpPosteriorBelief T O b a y) := by
  conv_lhs => rw [← discountedCostOp_eq T O γ hγ₀ hγ₁ π f]
  rfl

/-- Uniqueness of `discountedCostOp` among fixed points of `discountedCostBellmanOp`. -/
theorem discountedCostOp_unique (f : BeliefValueFun S) {W : BeliefValueFun S}
    (hW : discountedCostBellmanOp T O γ π f W = W) : W = discountedCostOp T O γ hγ₀ hγ₁ π f :=
  (contractingWith_discountedCostBellmanOp T O hγ₀ hγ₁ π f).fixedPoint_unique hW

/-- Monotonicity of `discountedCostOp`: $f_1 \le f_2 \implies C_{f_1} \le C_{f_2}$. -/
theorem discountedCostOp_mono : Monotone (discountedCostOp T O γ hγ₀ hγ₁ π) := fun f₁ f₂ hf ↦
  fixedPoint_beliefOp_le_of_op_le (discountedCostBellmanOp_mono T O hγ₀ π f₁)
    (contractingWith_discountedCostBellmanOp T O hγ₀ hγ₁ π f₁) fun b ↦
      ((add_le_add_left (hf b) _ :
        discountedCostBellmanOp T O γ π f₁ (discountedCostOp T O γ hγ₀ hγ₁ π f₂) b ≤
          discountedCostBellmanOp T O γ π f₂ (discountedCostOp T O γ hγ₀ hγ₁ π f₂) b)).trans_eq
        (DFunLike.congr_fun (discountedCostOp_eq T O γ hγ₀ hγ₁ π f₂) b)

/-- Cumulative discounted cost of the zero function is zero. -/
@[simp]
theorem discountedCostOp_zero : discountedCostOp T O γ hγ₀ hγ₁ π 0 = 0 := by
  symm; refine discountedCostOp_unique T O γ hγ₀ hγ₁ π 0 ?_; ext b; simp

/-- Nonnegativity of `discountedCostOp`: $0 \le f \implies 0 \le C_f(\pi, b)$. -/
theorem discountedCostOp_nonneg {f : BeliefValueFun S} (hf : ∀ b, 0 ≤ f b) (b : PMF S) :
    0 ≤ discountedCostOp T O γ hγ₀ hγ₁ π f b := by
  have h := discountedCostOp_mono T O γ hγ₀ hγ₁ π
    (fun b' ↦ by rw [WeightedSupFun.coe_zero]; exact hf b' : (0 : BeliefValueFun S) ≤ f) b
  rwa [discountedCostOp_zero, WeightedSupFun.coe_zero] at h

/-- Additivity of `discountedCostOp`: $C_{f_1 + f_2} = C_{f_1} + C_{f_2}$. -/
theorem discountedCostOp_add (f₁ f₂ : BeliefValueFun S) :
    discountedCostOp T O γ hγ₀ hγ₁ π (f₁ + f₂) =
      discountedCostOp T O γ hγ₀ hγ₁ π f₁ + discountedCostOp T O γ hγ₀ hγ₁ π f₂ := by
  symm; refine discountedCostOp_unique T O γ hγ₀ hγ₁ π (f₁ + f₂) ?_; ext b
  rw [discountedCostBellmanOp_apply, WeightedSupFun.coe_add, WeightedSupFun.coe_add]
  conv_rhs => rw [discountedCostOp_apply_eq T O γ hγ₀ hγ₁ π f₁ b,
    discountedCostOp_apply_eq T O γ hγ₀ hγ₁ π f₂ b]
  simp_rw [WeightedSupFun.coe_add, mul_add, Finset.sum_add_distrib]
  simp_rw [mul_add, Finset.sum_add_distrib]; ring

/-- Scalar homogeneity of `discountedCostOp`: $C_{c \cdot f} = c \cdot C_f$. -/
theorem discountedCostOp_smul (c : ℝ) (f : BeliefValueFun S) :
    discountedCostOp T O γ hγ₀ hγ₁ π (c • f) = c • discountedCostOp T O γ hγ₀ hγ₁ π f := by
  symm; refine discountedCostOp_unique T O γ hγ₀ hγ₁ π (c • f) ?_; ext b
  rw [discountedCostBellmanOp_apply, WeightedSupFun.coe_smul, WeightedSupFun.coe_smul]
  conv_rhs => rw [discountedCostOp_apply_eq T O γ hγ₀ hγ₁ π f b]
  simp_rw [WeightedSupFun.coe_smul, mul_add, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_; ring

/-- Pointwise evaluation on a constant cost: $C_{c\,\mathbf{1}}(\pi, b) = c / (1 - \gamma)$. -/
theorem discountedCostOp_const (c : ℝ) (b : PMF S) :
    discountedCostOp T O γ hγ₀ hγ₁ π (pomdpConstFun S c) b = c / (1 - γ) := by
  have heq : pomdpConstFun S (c / (1 - γ)) =
      discountedCostOp T O γ hγ₀ hγ₁ π (pomdpConstFun S c) := by
    refine discountedCostOp_unique T O γ hγ₀ hγ₁ π (pomdpConstFun S c) ?_; ext b'
    rw [discountedCostBellmanOp_apply, pomdpConstFun_apply]
    simp_rw [pomdpConstFun_apply, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'; field_simp; ring
  rw [← heq, pomdpConstFun_apply]

/-- Stationary point-mass reduction $C_f(\pi, \delta_s) = f(\delta_s) / (1 - \gamma)$. -/
theorem discountedCostOp_stationary_pure (f : BeliefValueFun S) (s : S) :
    discountedCostOp (fun s' _ ↦ PMF.pure s') O γ hγ₀ hγ₁ π f (PMF.pure s) =
      f (PMF.pure s) / (1 - γ) := by
  have hfix := discountedCostOp_apply_eq (fun s' _ ↦ PMF.pure s') O γ hγ₀ hγ₁ π f (PMF.pure s)
  simp_rw [pomdpPosteriorBelief_stationary_pure, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
    one_mul] at hfix
  rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul] at hfix
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'; rw [eq_div_iff h1γ]; linarith

end CostFixedPoint

/-! ### Young–Hölder Inequality for Discounted Costs -/

private lemma young_rpow_pointwise_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hsupp : v = 0 → u = 0)
    (hw : w = u ^ (1 / α) * v ^ (1 - 1 / α)) {lam : ℝ} (hlam : 0 < lam) :
    u ≤ (α * lam ^ (1 - 1 / α)) * w + ((1 - α) * lam) * v := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁; have hα_ne : α ≠ 0 := hα₀.ne'
  rcases eq_or_lt_of_le hv with hv0 | hv_pos
  · rw [hsupp hv0.symm, hw, hsupp hv0.symm, Real.zero_rpow (one_div_ne_zero hα_ne), zero_mul, ← hv0]
    simp
  · have hw_nn : 0 ≤ w := hw ▸ mul_nonneg (Real.rpow_nonneg hu _) (Real.rpow_nonneg hv _)
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hα₀.le h1α.le
      (p₁ := lam ^ (1 - 1 / α) * w) (p₂ := lam * v)
      (mul_nonneg (Real.rpow_nonneg hlam.le _) hw_nn) (mul_nonneg hlam.le hv) (add_sub_cancel α 1)
    have hexp0 : (1 - 1 / α) * α + (1 - α) = 0 := by field_simp; ring
    have hprod : (lam ^ (1 - 1 / α) * w) ^ α * (lam * v) ^ (1 - α) = u := by
      rw [Real.mul_rpow (Real.rpow_nonneg hlam.le _) hw_nn, hw,
        Real.mul_rpow (Real.rpow_nonneg hu _) (Real.rpow_nonneg hv _), Real.mul_rpow hlam.le hv,
        ← Real.rpow_mul hlam.le, ← Real.rpow_mul hu, ← Real.rpow_mul hv,
        one_div_mul_cancel hα_ne, Real.rpow_one]
      calc lam ^ ((1 - 1 / α) * α) * (u * v ^ ((1 - 1 / α) * α)) * (lam ^ (1 - α) * v ^ (1 - α))
          = (lam ^ ((1 - 1 / α) * α) * lam ^ (1 - α)) * u *
              (v ^ ((1 - 1 / α) * α) * v ^ (1 - α)) := by ring
        _ = u := by rw [← Real.rpow_add hlam, ← Real.rpow_add hv_pos, hexp0, Real.rpow_zero,
            Real.rpow_zero, one_mul, mul_one]
    linarith [hprod]

/-- **Young–Hölder inequality for cumulative discounted costs**: for $0 < \alpha < 1$ and
nonnegative cost functions $f, g$ with $\mathrm{supp}(f) \subseteq \mathrm{supp}(g)$,
$C_f(\pi, b) \le C_{f^{1/\alpha} g^{1 - 1/\alpha}}(\pi, b)^\alpha \, C_g(\pi, b)^{1 - \alpha}$. -/
theorem discountedCostOp_le_rpow_mul_rpow (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : PMF S → PMF A) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {f g hfg : BeliefValueFun S} (hf : ∀ b, 0 ≤ f b) (hg : ∀ b, 0 ≤ g b)
    (hsupp : ∀ b, g b = 0 → f b = 0)
    (hhfg : ∀ b, hfg b = (f b) ^ (1 / α) * (g b) ^ (1 - 1 / α)) (b : PMF S) :
    discountedCostOp T O γ hγ₀ hγ₁ π f b ≤
      (discountedCostOp T O γ hγ₀ hγ₁ π hfg b) ^ α *
        (discountedCostOp T O γ hγ₀ hγ₁ π g b) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁; have hα_ne : α ≠ 0 := hα₀.ne'
  have hhfg_nn : ∀ b', 0 ≤ hfg b' := fun b' ↦
    (hhfg b').symm ▸ mul_nonneg (Real.rpow_nonneg (hf b') _) (Real.rpow_nonneg (hg b') _)
  set Cf := discountedCostOp T O γ hγ₀ hγ₁ π f b
  set A_val := discountedCostOp T O γ hγ₀ hγ₁ π hfg b
  set B_val := discountedCostOp T O γ hγ₀ hγ₁ π g b
  have hA_nn : 0 ≤ A_val := discountedCostOp_nonneg T O γ hγ₀ hγ₁ π hhfg_nn b
  have hB_nn : 0 ≤ B_val := discountedCostOp_nonneg T O γ hγ₀ hγ₁ π hg b
  have hlam : ∀ {lam : ℝ}, 0 < lam →
      Cf ≤ α * lam ^ (1 - 1 / α) * A_val + (1 - α) * lam * B_val := fun {lam} hl ↦ by
    have hpt : f ≤ (α * lam ^ (1 - 1 / α)) • hfg + ((1 - α) * lam) • g := fun b' ↦ by
      rw [WeightedSupFun.coe_add, WeightedSupFun.coe_smul, WeightedSupFun.coe_smul]
      exact young_rpow_pointwise_le hα₀ hα₁ (hf b') (hg b') (hsupp b') (hhfg b') hl
    have hm := discountedCostOp_mono T O γ hγ₀ hγ₁ π hpt b
    rw [discountedCostOp_add, discountedCostOp_smul, discountedCostOp_smul,
      WeightedSupFun.coe_add, WeightedSupFun.coe_smul, WeightedSupFun.coe_smul] at hm
    simpa only [mul_assoc] using hm
  have h_eps : (∀ ε > 0, Cf ≤ ε) → Cf ≤ 0 := fun h ↦ by
    by_contra! hp; linarith [h (Cf / 2) (half_pos hp)]
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · rw [← hB0, Real.zero_rpow h1α.ne', mul_zero]; refine h_eps fun ε hε ↦ ?_
    rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · have hb1 := hlam zero_lt_one; rw [← hA0, ← hB0] at hb1; linarith
    · have ht : 0 < α * A_val / ε := div_pos (mul_pos hα₀ hA_pos) hε
      have hb := @hlam ((α * A_val / ε) ^ (α / (1 - α))) (Real.rpow_pos_of_pos ht _)
      rw [← hB0, mul_zero, add_zero, ← Real.rpow_mul ht.le,
        show (α / (1 - α)) * (1 - 1 / α) = -1 by field_simp; ring, Real.rpow_neg_one, inv_div] at hb
      exact hb.trans_eq (by have := hA_pos.ne'; field_simp)
  · rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · rw [← hA0, Real.zero_rpow hα_ne, zero_mul]; refine h_eps fun ε hε ↦ ?_
      have hb := hlam (div_pos hε (mul_pos h1α hB_pos)); rw [← hA0, mul_zero, zero_add] at hb
      exact hb.trans_eq (by have := hB_pos.ne'; field_simp)
    · have hb := @hlam ((A_val / B_val) ^ α) (Real.rpow_pos_of_pos (div_pos hA_pos hB_pos) _)
      have hterm1 : ((A_val / B_val) ^ α) ^ (1 - 1 / α) * A_val = A_val ^ α * B_val ^ (1 - α) := by
        rw [← Real.rpow_mul (div_nonneg hA_nn hB_nn), show α * (1 - 1 / α) = α - 1 by field_simp,
          Real.div_rpow hA_nn hB_nn, div_mul_eq_mul_div,
          show A_val ^ (α - 1) * A_val = A_val ^ α by
            conv_rhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hA_pos, Real.rpow_one],
          div_eq_mul_inv, ← Real.rpow_neg hB_nn, neg_sub]
      have hterm2 : (A_val / B_val) ^ α * B_val = A_val ^ α * B_val ^ (1 - α) := by
        rw [Real.div_rpow hA_nn hB_nn, div_mul_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hB_nn]
        conv_rhs => rw [show 1 - α = -α + 1 by ring, Real.rpow_add hB_pos, Real.rpow_one]
        ring
      calc Cf ≤ α * (((A_val / B_val) ^ α) ^ (1 - 1 / α) * A_val) +
            (1 - α) * ((A_val / B_val) ^ α * B_val) := by simpa only [mul_assoc] using hb
        _ = A_val ^ α * B_val ^ (1 - α) := by rw [hterm1, hterm2]; ring

end DiscountedCost

/-! ### One-Step Sub-Optimality Regret and Bellman Recursion -/

section OneStepRegret
variable {S Y A : Type*} [Fintype S] [Fintype A] [Nonempty A]
  (T : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : PMF S → PMF A)

/-- One-step MDP sub-optimality gap $\Delta(\pi, b) = \sum_a \pi(a \mid b) \sum_s b(s)
(V_{\mathrm{MDP}}^*(s) - Q_{\mathrm{MDP}}^*(s, a))$ in `BeliefValueFun S`. -/
def pomdpOneStepRegret : BeliefValueFun S :=
  WeightedSupFun.ofFun
    (C := ∑ s : S, ∑ a : A, |optValue T r hγ₀ hγ₁ s -
      bellmanActionVal T r γ (optValue T r hγ₀ hγ₁) s a|)
    (fun b ↦ ∑ a : A, (π b a).toReal * ∑ s : S, (b s).toReal *
      (optValue T r hγ₀ hγ₁ s - bellmanActionVal T r γ (optValue T r hγ₀ hγ₁) s a))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun b ↦ by
      rw [mul_one]
      refine abs_sum_pmf_toReal_mul_le (π b) fun a ↦ abs_sum_pmf_toReal_mul_le b fun s ↦ ?_
      exact (Finset.single_le_sum (f := fun a' : A ↦ |optValue T r hγ₀ hγ₁ s -
        bellmanActionVal T r γ (optValue T r hγ₀ hγ₁) s a'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun s' : S ↦ ∑ a' : A, |optValue T r hγ₀ hγ₁ s' -
          bellmanActionVal T r γ (optValue T r hγ₀ hγ₁) s' a'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpOneStepRegret`. -/
lemma pomdpOneStepRegret_def : (pomdpOneStepRegret T r γ hγ₀ hγ₁ π : PMF S → ℝ) =
    fun b ↦ ∑ a : A, (π b a).toReal * ∑ s : S, (b s).toReal *
      (optValue T r hγ₀ hγ₁ s - bellmanActionVal T r γ (optValue T r hγ₀ hγ₁) s a) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.pomdpOneStepRegret`. -/
@[simp, grind =]
lemma pomdpOneStepRegret_apply (b : PMF S) : pomdpOneStepRegret T r γ hγ₀ hγ₁ π b =
    ∑ a : A, (π b a).toReal * ∑ s : S, (b s).toReal *
      (optValue T r hγ₀ hγ₁ s - bellmanActionVal T r γ (optValue T r hγ₀ hγ₁) s a) := by rfl

/-- Nonnegativity of `pomdpOneStepRegret`: $0 \le \Delta(\pi, b)$. -/
theorem pomdpOneStepRegret_nonneg (b : PMF S) : 0 ≤ pomdpOneStepRegret T r γ hγ₀ hγ₁ π b := by
  rw [pomdpOneStepRegret_apply]
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg <|
    Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg <| sub_nonneg.mpr ?_
  exact (bellmanActionVal_le_optBellmanOp T r γ (optValue T r hγ₀ hγ₁) s a).trans_eq
    (congr_fun (optBellmanOp_optValue T r hγ₀ hγ₁) s)

/-- One-step Bellman regret recursion:
$\mathcal{R}(\pi, b) = \Delta(\pi, b) + \gamma \sum_a \pi(a \mid b) \sum_y p_b(y \mid a)
\mathcal{R}(\pi, b'_{ay})$. -/
theorem pomdpRegret_recursion [Fintype Y] (O : S → A → PMF Y) (b : PMF S) :
    pomdpRegret T O r γ hγ₀ hγ₁ π b = pomdpOneStepRegret T r γ hγ₀ hγ₁ π b +
      γ * ∑ a : A, (π b a).toReal * ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
        pomdpRegret T O r γ hγ₀ hγ₁ π (pomdpPosteriorBelief T O b a y) := by
  have hfut : ∀ a : A, (∑ y : Y, (pomdpObsMarginal O b a y).toReal *
      beliefMdpOptValue T r γ hγ₀ hγ₁ (pomdpPosteriorBelief T O b a y)) =
      ∑ s : S, (b s).toReal * ∑ s' : S, (T s a s').toReal * optValue T r hγ₀ hγ₁ s' := fun a ↦ by
    simp_rw [beliefMdpOptValue_def, Finset.mul_sum]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl (g := fun s' ↦ (∑ s : S, (b s).toReal * (T s a s').toReal) *
      optValue T r hγ₀ hγ₁ s') fun s' _ ↦ ?_).trans ?_
    · simp_rw [← mul_assoc, ← Finset.sum_mul]
      rw [sum_pomdpObsMarginal_mul_pomdpPosteriorBelief, pomdpPredBelief_toReal]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).trans <|
        Finset.sum_congr rfl fun s' _ ↦ mul_assoc _ _ _
  have hterm : ∀ a : A, beliefMdpOptValue T r γ hγ₀ hγ₁ b -
      pomdpActionVal T O r γ (pomdpRewardPolicyValue T O r γ hγ₀ hγ₁ π) b a =
      (∑ s : S, (b s).toReal * (optValue T r hγ₀ hγ₁ s -
        bellmanActionVal T r γ (optValue T r hγ₀ hγ₁) s a)) +
        γ * ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
          pomdpRegret T O r γ hγ₀ hγ₁ π (pomdpPosteriorBelief T O b a y) := fun a ↦ by
    rw [pomdpActionVal_def, pomdpBeliefReward_def, beliefMdpOptValue_def]
    simp_rw [pomdpRegret_def, mul_sub, Finset.sum_sub_distrib, hfut a, bellmanActionVal_def]
    have h1 : (∑ x : S, (b x).toReal * optValue T r hγ₀ hγ₁ x) - ((∑ s : S, (b s).toReal * r s a) +
        γ * ∑ s : S, (b s).toReal * ∑ s' : S, (T s a s').toReal * optValue T r hγ₀ hγ₁ s') =
        ∑ s : S, (b s).toReal * (optValue T r hγ₀ hγ₁ s - (r s a + γ * ∑ s' : S,
          (T s a s').toReal * optValue T r hγ₀ hγ₁ s')) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    simp_rw [mul_sub] at h1; rw [← Finset.sum_sub_distrib, mul_sub]; linarith
  have hVπ_fix :=
    DFunLike.congr_fun (pomdpRewardPolicyBellmanOp_pomdpRewardPolicyValue T O r γ hγ₀ hγ₁ π) b
  rw [pomdpRewardPolicyBellmanOp_apply] at hVπ_fix
  have hv_avg : beliefMdpOptValue T r γ hγ₀ hγ₁ b =
      ∑ a : A, (π b a).toReal * beliefMdpOptValue T r γ hγ₀ hγ₁ b := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [pomdpRegret_def, hv_avg, ← hVπ_fix, ← Finset.sum_sub_distrib, pomdpOneStepRegret_apply]
  simp_rw [← mul_sub, hterm, mul_add]; rw [Finset.sum_add_distrib]
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Policy regret equals the cumulative discounted cost of `pomdpOneStepRegret`:
$\mathcal{R}(\pi, b) = C_{\Delta(\pi, \cdot)}(\pi, b)$. -/
theorem pomdpRegret_eq_discountedCostOp [Fintype Y] (O : S → A → PMF Y) (b : PMF S) :
    pomdpRegret T O r γ hγ₀ hγ₁ π b =
      discountedCostOp T O γ hγ₀ hγ₁ π (pomdpOneStepRegret T r γ hγ₀ hγ₁ π) b := by
  set vStar := optValue T r hγ₀ hγ₁; set Vπ := pomdpRewardPolicyValue T O r γ hγ₀ hγ₁ π
  let R_fun : BeliefValueFun S := WeightedSupFun.ofFun (pomdpRegret T O r γ hγ₀ hγ₁ π)
    (add_nonneg (Finset.sum_nonneg fun s _ ↦ abs_nonneg (vStar s)) (norm_nonneg Vπ)) fun b' ↦ by
      rw [mul_one, pomdpRegret_def, beliefMdpOptValue_def]
      exact (abs_sub _ _).trans (add_le_add (abs_sum_pmf_toReal_mul_le b' fun s ↦
        Finset.single_le_sum (f := fun s' : S ↦ |vStar s'|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ s)) (beliefValueFun_abs_apply_le_norm Vπ b'))
  have hfix : discountedCostBellmanOp T O γ π (pomdpOneStepRegret T r γ hγ₀ hγ₁ π) R_fun =
      R_fun := by
    ext b'; rw [discountedCostBellmanOp_apply, WeightedSupFun.ofFun_apply]
    exact (pomdpRegret_recursion T r γ hγ₀ hγ₁ π O b').symm
  exact DFunLike.congr_fun
    (discountedCostOp_unique T O γ hγ₀ hγ₁ π (pomdpOneStepRegret T r γ hγ₀ hγ₁ π) hfix) b

end OneStepRegret

section ActionIndepRegret
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Stationary specialization of `pomdpOneStepRegret` when
$T(s' \mid s, a) = \mathbf{1}_{\{s' = s\}}$. -/
theorem pomdpOneStepRegret_stationary (r : S → A → ℝ) (γ : ℝ)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : PMF S → PMF A) (b : PMF S) :
    pomdpOneStepRegret (fun s _ ↦ PMF.pure s) r γ hγ₀ hγ₁ π b =
      ∑ a : A, (π b a).toReal * ∑ s : S, (b s).toReal *
        (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ r s a') - r s a) := by
  rw [pomdpOneStepRegret_apply]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg _ <| Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1; set vStar := optValue (fun s' _ ↦ PMF.pure s') r hγ₀ hγ₁
  set c := γ * ∑ s' : S, (PMF.pure s s').toReal * vStar s'
  have hv_eq : vStar s = Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ r s a') + c := by
    have hfix := (congr_fun (optBellmanOp_optValue (fun s' _ ↦ PMF.pure s') r hγ₀ hγ₁) s).symm
    rw [optBellmanOp_apply] at hfix; simp_rw [bellmanActionVal_def] at hfix
    change vStar s = Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ r s a' + c) at hfix
    rw [hfix]; refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦
      add_le_add_left (Finset.le_sup' (fun a'' ↦ r s a'') (Finset.mem_univ a')) c) ?_
    obtain ⟨a', -, ha'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a'' ↦ r s a'')
    rw [ha']; exact Finset.le_sup' (fun a'' ↦ r s a'' + c) (Finset.mem_univ a')
  rw [hv_eq, bellmanActionVal_def]
  change (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ r s a') + c) - (r s a + c) = _; ring

end ActionIndepRegret

/-! ### Relative Entropy, Discounted Information Gain, and Entropy Telescoping -/

section DiscountedInfo
variable {S Y A : Type*} [Fintype S]

/-- Real-valued discrete Kullback–Leibler divergence
$D_{\mathrm{KL}}(p \Vert q) = \sum_{s \in S} p(s) \log(p(s) / q(s))$. -/
def pmfRelEntropyReal (p q : PMF S) : ℝ :=
  ∑ s : S, (p s).toReal * Real.log ((p s).toReal / (q s).toReal)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pmfRelEntropyReal`. -/
lemma pmfRelEntropyReal_def (p q : PMF S) :
    pmfRelEntropyReal p q = ∑ s : S, (p s).toReal * Real.log ((p s).toReal / (q s).toReal) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.pmfRelEntropyReal`. -/
@[simp, grind =]
lemma pmfRelEntropyReal_apply (p q : PMF S) :
    pmfRelEntropyReal p q = ∑ s : S, (p s).toReal * Real.log ((p s).toReal / (q s).toReal) := by rfl

/-- Relative entropy of a distribution with respect to itself vanishes. -/
theorem pmfRelEntropyReal_self (p : PMF S) : pmfRelEntropyReal p p = 0 := by
  rw [pmfRelEntropyReal_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
  rcases eq_or_ne (p s) 0 with hs | hs
  · simp [hs]
  · rw [div_self (ENNReal.toReal_pos hs (p.apply_ne_top s)).ne', Real.log_one, mul_zero]

/-- **Gibbs' inequality**: when `p.support ⊆ q.support`, `0 ≤ pmfRelEntropyReal p q`. -/
theorem pmfRelEntropyReal_nonneg {p q : PMF S} (hsupp : p.support ⊆ q.support) :
    0 ≤ pmfRelEntropyReal p q := by
  rw [pmfRelEntropyReal_apply]
  have hterm : ∀ s : S, (p s).toReal - (q s).toReal ≤
      (p s).toReal * Real.log ((p s).toReal / (q s).toReal) := fun s ↦ by
    rcases eq_or_ne (p s) 0 with hp0 | hp0
    · simp [hp0, ENNReal.toReal_nonneg]
    · have hp_pos : 0 < (p s).toReal := ENNReal.toReal_pos hp0 (p.apply_ne_top s)
      have hq_pos : 0 < (q s).toReal :=
        ENNReal.toReal_pos (hsupp ((p.mem_support_iff s).2 hp0)) (q.apply_ne_top s)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      rw [Real.log_div hq_pos.ne' hp_pos.ne'] at hlog
      have hge : 1 - (q s).toReal / (p s).toReal ≤ Real.log ((p s).toReal / (q s).toReal) := by
        rw [Real.log_div hp_pos.ne' hq_pos.ne']; linarith
      calc (p s).toReal - (q s).toReal = (p s).toReal * (1 - (q s).toReal / (p s).toReal) := by
            have := hp_pos.ne'; field_simp
        _ ≤ (p s).toReal * Real.log ((p s).toReal / (q s).toReal) :=
            mul_le_mul_of_nonneg_left hge hp_pos.le
  calc (0 : ℝ) = ∑ s : S, ((p s).toReal - (q s).toReal) := by
        rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, sub_self]
    _ ≤ ∑ s : S, (p s).toReal * Real.log ((p s).toReal / (q s).toReal) :=
        Finset.sum_le_sum fun s _ ↦ hterm s

/-- Support preservation of Bayes posterior updates relative to the predicted prior belief. -/
lemma support_pomdpPosteriorBelief_subset_pomdpPredBelief (T : S → A → PMF S) (O : S → A → PMF Y)
    (b : PMF S) (a : A) (y : Y) :
    (pomdpPosteriorBelief T O b a y).support ⊆ (pomdpPredBelief T b a).support := by
  intro s' hs'; rw [PMF.mem_support_iff] at hs' ⊢; intro hpred; apply hs'
  by_cases hm : pomdpObsMarginal O b a y = 0
  · rw [pomdpPosteriorBelief_apply_of_zero hm, hpred]
  · rw [pomdpPosteriorBelief_apply_of_ne_zero hm]; rw [pomdpPredBelief_apply] at hpred
    rw [Finset.sum_eq_zero (fun s _ ↦ ?_), ENNReal.zero_div]
    have hle : b s * T s a s' ≤ ∑ x : S, b x * T x a s' :=
      Finset.single_le_sum (f := fun x : S ↦ b x * T x a s') (fun _ _ ↦ by positivity)
        (Finset.mem_univ s)
    rw [hpred, nonpos_iff_eq_zero] at hle
    calc b s * O s a y * T s a s' = (b s * T s a s') * O s a y := by ring
      _ = 0 := by rw [hle, zero_mul]

/-- **Bregman / KL conditional mutual information identity**:
$\sum_y p_b(y \mid a) D_{\mathrm{KL}}(b'_{ay} \Vert \hat{b}_a)
= H(\hat{b}_a) - \sum_y p_b(y \mid a) H(b'_{ay})$. -/
theorem sum_pomdpObsMarginal_mul_pmfRelEntropyReal [Fintype Y] (T : S → A → PMF S)
    (O : S → A → PMF Y) (b : PMF S) (a : A) :
    ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
      pmfRelEntropyReal (pomdpPosteriorBelief T O b a y) (pomdpPredBelief T b a) =
      pmfShannonEntropyReal (pomdpPredBelief T b a) -
        ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
          pmfShannonEntropyReal (pomdpPosteriorBelief T O b a y) := by
  have hkl : ∀ y : Y, pmfRelEntropyReal (pomdpPosteriorBelief T O b a y) (pomdpPredBelief T b a) =
      -pmfShannonEntropyReal (pomdpPosteriorBelief T O b a y) -
        ∑ s' : S, (pomdpPosteriorBelief T O b a y s').toReal *
          Real.log (pomdpPredBelief T b a s').toReal := fun y ↦ by
    rw [pmfRelEntropyReal_apply, pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rcases eq_or_ne (pomdpPosteriorBelief T O b a y s') 0 with hp0 | hp0
    · simp [hp0]
    · have hq0 : pomdpPredBelief T b a s' ≠ 0 :=
        support_pomdpPosteriorBelief_subset_pomdpPredBelief T O b a y
          ((pomdpPosteriorBelief T O b a y).mem_support_iff s' |>.2 hp0)
      rw [Real.log_div
        (ENNReal.toReal_pos hp0 ((pomdpPosteriorBelief T O b a y).apply_ne_top s')).ne'
        (ENNReal.toReal_pos hq0 ((pomdpPredBelief T b a).apply_ne_top s')).ne', Real.negMulLog]
      ring
  simp_rw [hkl, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hcross : (∑ y : Y, (pomdpObsMarginal O b a y).toReal *
      ∑ s' : S, (pomdpPosteriorBelief T O b a y s').toReal *
        Real.log (pomdpPredBelief T b a s').toReal) =
      -pmfShannonEntropyReal (pomdpPredBelief T b a) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, pmfShannonEntropyReal_def,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, sum_pomdpObsMarginal_mul_pomdpPosteriorBelief,
      Real.negMulLog]; ring
  rw [hcross]; ring

section JointInfo
variable [Fintype Y] [Fintype A] (T : S → A → PMF S) (O : S → A → PMF Y)

section JointPolicy
variable (γ : ℝ) (π : PMF S → PMF A)

/-- Discounted Shannon–Bregman information gain functional
$\Theta(\pi, b) = (1 - \gamma) H(b)
+ \gamma \sum_a \pi(a \mid b) \sum_y p_b(y \mid a) D_{\mathrm{KL}}(b'_{ay} \Vert \hat{b}_a)$. -/
def discountedInfoGain (b : PMF S) : ℝ :=
  (1 - γ) * pmfShannonEntropyReal b + γ * ∑ a : A, (π b a).toReal *
    ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
      pmfRelEntropyReal (pomdpPosteriorBelief T O b a y) (pomdpPredBelief T b a)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.discountedInfoGain`. -/
lemma discountedInfoGain_def : discountedInfoGain T O γ π = fun b ↦
    (1 - γ) * pmfShannonEntropyReal b + γ * ∑ a : A, (π b a).toReal *
      ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
        pmfRelEntropyReal (pomdpPosteriorBelief T O b a y) (pomdpPredBelief T b a) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.discountedInfoGain`. -/
@[simp, grind =]
lemma discountedInfoGain_apply (b : PMF S) : discountedInfoGain T O γ π b =
    (1 - γ) * pmfShannonEntropyReal b + γ * ∑ a : A, (π b a).toReal *
      ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
        pmfRelEntropyReal (pomdpPosteriorBelief T O b a y) (pomdpPredBelief T b a) := by rfl

/-- Prior-drift plus entropy-telescoping decomposition of `discountedInfoGain`. -/
theorem discountedInfoGain_eq_sub (b : PMF S) : discountedInfoGain T O γ π b =
    γ * ∑ a : A, (π b a).toReal * (pmfShannonEntropyReal (pomdpPredBelief T b a) -
      pmfShannonEntropyReal b) + (pmfShannonEntropyReal b - γ * ∑ a : A, (π b a).toReal *
      ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
        pmfShannonEntropyReal (pomdpPosteriorBelief T O b a y)) := by
  rw [discountedInfoGain_apply]
  simp_rw [sum_pomdpObsMarginal_mul_pmfRelEntropyReal, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]; ring

/-- One-step discounted entropy difference
$g_\pi(b) = H(b) - \gamma \sum_a \pi(a \mid b) \sum_y p_b(y \mid a) H(b'_{ay})$
in `BeliefValueFun S`. -/
def entropyDiffFun : BeliefValueFun S :=
  WeightedSupFun.ofFun (C := (1 + |γ|) * max 0 (Real.log (Fintype.card S)))
    (fun b ↦ pmfShannonEntropyReal b - γ * ∑ a : A, (π b a).toReal *
      ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
        pmfShannonEntropyReal (pomdpPosteriorBelief T O b a y))
    (by positivity) fun b ↦ by
      rw [mul_one]; set M := max 0 (Real.log (Fintype.card S))
      have hH : ∀ p : PMF S, |pmfShannonEntropyReal p| ≤ M := fun p ↦ by
        rw [abs_of_nonneg (pmfShannonEntropyReal_nonneg p)]
        exact (pmfShannonEntropyReal_le_log_card p).trans (le_max_right _ _)
      refine (abs_sub _ _).trans ?_; rw [abs_mul, add_mul, one_mul]
      exact add_le_add (hH b) (mul_le_mul_of_nonneg_left
        (abs_sum_pmf_toReal_mul_le (π b) fun a ↦
          abs_sum_pmf_toReal_mul_le (pomdpObsMarginal O b a) fun y ↦ hH _) (abs_nonneg γ))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.entropyDiffFun`. -/
lemma entropyDiffFun_def : (entropyDiffFun T O γ π : PMF S → ℝ) = fun b ↦
    pmfShannonEntropyReal b - γ * ∑ a : A, (π b a).toReal *
      ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
        pmfShannonEntropyReal (pomdpPosteriorBelief T O b a y) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.entropyDiffFun`. -/
@[simp, grind =]
lemma entropyDiffFun_apply (b : PMF S) : entropyDiffFun T O γ π b =
    pmfShannonEntropyReal b - γ * ∑ a : A, (π b a).toReal *
      ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
        pmfShannonEntropyReal (pomdpPosteriorBelief T O b a y) := by rfl

end JointPolicy

private lemma sum_pomdp_kl_nonneg (π : PMF S → PMF A) (b : PMF S) :
    0 ≤ ∑ a : A, (π b a).toReal * ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
      pmfRelEntropyReal (pomdpPosteriorBelief T O b a y) (pomdpPredBelief T b a) :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg <|
    Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg <|
      pmfRelEntropyReal_nonneg (support_pomdpPosteriorBelief_subset_pomdpPredBelief T O b a y)

/-- Nonnegativity of `discountedInfoGain` for $\gamma \in [0, 1]$. -/
theorem discountedInfoGain_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (π : PMF S → PMF A)
    (b : PMF S) : 0 ≤ discountedInfoGain T O γ π b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hγ₁) (pmfShannonEntropyReal_nonneg b))
    (mul_nonneg hγ₀ (sum_pomdp_kl_nonneg T O π b))

/-- Strict positivity of `discountedInfoGain` whenever $\gamma \in [0, 1)$ and $H(b) > 0$. -/
theorem discountedInfoGain_pos_of_entropy_pos {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : PMF S → PMF A) {b : PMF S} (hb : 0 < pmfShannonEntropyReal b) :
    0 < discountedInfoGain T O γ π b :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hγ₁) hb)
    (mul_nonneg hγ₀ (sum_pomdp_kl_nonneg T O π b))

/-- **Entropy telescoping identity**: cumulative discounted entropy difference equals initial
Shannon entropy $C_{g_\pi}(\pi, b) = H(b)$. -/
theorem discountedCostOp_entropyDiffFun_eq (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : PMF S → PMF A) (b : PMF S) :
    discountedCostOp T O γ hγ₀ hγ₁ π (entropyDiffFun T O γ π) b = pmfShannonEntropyReal b := by
  have hfix : discountedCostBellmanOp T O γ π (entropyDiffFun T O γ π) (entropyBeliefFun S) =
      entropyBeliefFun S := by
    ext b'; rw [discountedCostBellmanOp_apply, entropyDiffFun_apply]
    dsimp only [entropyBeliefFun]; simp_rw [WeightedSupFun.ofFun_apply]; ring
  exact (DFunLike.congr_fun
    (discountedCostOp_unique T O γ hγ₀ hγ₁ π (entropyDiffFun T O γ π) hfix) b).symm

end JointInfo

/-- Stationary reduction of `discountedInfoGain` when
$T(s' \mid s, a) = \mathbf{1}_{\{s' = s\}}$. -/
theorem discountedInfoGain_stationary [Fintype Y] [Fintype A] (O : S → A → PMF Y) (γ : ℝ)
    (π : PMF S → PMF A) (b : PMF S) :
    discountedInfoGain (fun s _ ↦ PMF.pure s) O γ π b =
      pmfShannonEntropyReal b - γ * ∑ a : A, (π b a).toReal *
        ∑ y : Y, (pomdpObsMarginal O b a y).toReal *
          pmfShannonEntropyReal (pomdpPosteriorBelief (fun s _ ↦ PMF.pure s) O b a y) := by
  rw [discountedInfoGain_eq_sub]
  simp_rw [pomdpPredBelief_stationary, sub_self, mul_zero, Finset.sum_const_zero, mul_zero,
    zero_add]

end DiscountedInfo

/-! ### Generalized Information Ratio, IDS Regret Bounds, and Sharpness Witnesses -/

section InfoRatioAndBounds
variable {S Y A : Type*} [Fintype S] [Fintype Y] [Fintype A] [Nonempty A]
  (T : S → A → PMF S) (O : S → A → PMF Y) (r : S → A → ℝ)
  (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)

section RatioDefs
variable (α : ℝ) (π : PMF S → PMF A)

/-- Generalized $\alpha$-information ratio $\Psi_\alpha(\pi, b)$ for $\alpha \in [0, 1]$:
$\Delta(\pi, b) / \Theta(\pi, b)$ at $\alpha = 0$, $\Delta(\pi, b)$ at $\alpha = 1$, and
$\Delta(\pi, b)^{1/\alpha} / \Theta(\pi, b)^{1/\alpha - 1}$ otherwise. -/
def pomdpInfoRatio (b : PMF S) : ℝ :=
  if α = 0 then pomdpOneStepRegret T r γ hγ₀ hγ₁ π b / discountedInfoGain T O γ π b
  else if α = 1 then pomdpOneStepRegret T r γ hγ₀ hγ₁ π b
  else (pomdpOneStepRegret T r γ hγ₀ hγ₁ π b) ^ (1 / α) /
    (discountedInfoGain T O γ π b) ^ (1 / α - 1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpInfoRatio`. -/
lemma pomdpInfoRatio_def : pomdpInfoRatio T O r γ hγ₀ hγ₁ α π = fun b ↦
    if α = 0 then pomdpOneStepRegret T r γ hγ₀ hγ₁ π b / discountedInfoGain T O γ π b
    else if α = 1 then pomdpOneStepRegret T r γ hγ₀ hγ₁ π b
    else (pomdpOneStepRegret T r γ hγ₀ hγ₁ π b) ^ (1 / α) /
      (discountedInfoGain T O γ π b) ^ (1 / α - 1) := by rfl

/-- Nonnegativity of `pomdpInfoRatio`: $0 \le \Psi_\alpha(\pi, b)$. -/
theorem pomdpInfoRatio_nonneg (b : PMF S) : 0 ≤ pomdpInfoRatio T O r γ hγ₀ hγ₁ α π b := by
  have hΔ := pomdpOneStepRegret_nonneg T r γ hγ₀ hγ₁ π b
  have hΘ := discountedInfoGain_nonneg T O hγ₀ hγ₁.le π b
  dsimp only [pomdpInfoRatio]; split_ifs
  exacts [div_nonneg hΔ hΘ, hΔ, div_nonneg (Real.rpow_nonneg hΔ _) (Real.rpow_nonneg hΘ _)]

/-- Policy supremum of the generalized $\alpha$-information ratio:
$\Psi_\alpha(\pi) = \sup_{b \in \Delta_S} \Psi_\alpha(\pi, b)$. -/
def pomdpSupInfoRatio : ℝ := ⨆ b : PMF S, pomdpInfoRatio T O r γ hγ₀ hγ₁ α π b

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpSupInfoRatio`. -/
lemma pomdpSupInfoRatio_def :
    pomdpSupInfoRatio T O r γ hγ₀ hγ₁ α π =
      ⨆ b : PMF S, pomdpInfoRatio T O r γ hγ₀ hγ₁ α π b := by rfl

/-- Nonnegativity of `pomdpSupInfoRatio`: $0 \le \Psi_\alpha(\pi)$. -/
theorem pomdpSupInfoRatio_nonneg : 0 ≤ pomdpSupInfoRatio T O r γ hγ₀ hγ₁ α π :=
  Real.iSup_nonneg fun b ↦ pomdpInfoRatio_nonneg T O r γ hγ₀ hγ₁ α π b

/-- Pointwise upper bound `pomdpInfoRatio ... b ≤ pomdpSupInfoRatio ...` under boundedness. -/
theorem pomdpInfoRatio_le_pomdpSupInfoRatio
    (hbdd : BddAbove (Set.range (pomdpInfoRatio T O r γ hγ₀ hγ₁ α π))) (b : PMF S) :
    pomdpInfoRatio T O r γ hγ₀ hγ₁ α π b ≤ pomdpSupInfoRatio T O r γ hγ₀ hγ₁ α π :=
  le_ciSup hbdd b

/-- Monotone rescaled $\alpha$-IDS objective
$\Phi_\alpha(\pi, b) = \Delta(\pi, b)^{1/(1 - \alpha)} / \Theta(\pi, b)$. -/
def pomdpIDSObj (b : PMF S) : ℝ :=
  (pomdpOneStepRegret T r γ hγ₀ hγ₁ π b) ^ (1 / (1 - α)) / discountedInfoGain T O γ π b

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pomdpIDSObj`. -/
lemma pomdpIDSObj_def : pomdpIDSObj T O r γ hγ₀ hγ₁ α π = fun b ↦
    (pomdpOneStepRegret T r γ hγ₀ hγ₁ π b) ^ (1 / (1 - α)) / discountedInfoGain T O γ π b := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.pomdpIDSObj`. -/
@[simp, grind =]
lemma pomdpIDSObj_apply (b : PMF S) : pomdpIDSObj T O r γ hγ₀ hγ₁ α π b =
    (pomdpOneStepRegret T r γ hγ₀ hγ₁ π b) ^ (1 / (1 - α)) / discountedInfoGain T O γ π b := by rfl

end RatioDefs

/-- Evaluation of `pomdpInfoRatio` at $\alpha = 0$: $\Psi_0(\pi, b) = \Delta / \Theta$. -/
@[simp, grind =]
lemma pomdpInfoRatio_zero (π : PMF S → PMF A) (b : PMF S) :
    pomdpInfoRatio T O r γ hγ₀ hγ₁ 0 π b =
      pomdpOneStepRegret T r γ hγ₀ hγ₁ π b / discountedInfoGain T O γ π b := ite_eq_left rfl

/-- Evaluation of `pomdpInfoRatio` at $\alpha = 1$: $\Psi_1(\pi, b) = \Delta(\pi, b)$. -/
@[simp, grind =]
lemma pomdpInfoRatio_one (π : PMF S → PMF A) (b : PMF S) :
    pomdpInfoRatio T O r γ hγ₀ hγ₁ 1 π b = pomdpOneStepRegret T r γ hγ₀ hγ₁ π b :=
  (ite_eq_right one_ne_zero).trans (ite_eq_left rfl)

/-- Evaluation of `pomdpInfoRatio` for $\alpha \notin \{0, 1\}$. -/
lemma pomdpInfoRatio_of_ne {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (π : PMF S → PMF A) (b : PMF S) :
    pomdpInfoRatio T O r γ hγ₀ hγ₁ α π b =
      (pomdpOneStepRegret T r γ hγ₀ hγ₁ π b) ^ (1 / α) /
        (discountedInfoGain T O γ π b) ^ (1 / α - 1) :=
  (ite_eq_right hα₀).trans (ite_eq_right hα₁)

/-- Monotone power equivalence $\Phi_\alpha(\pi, b) = \Psi_\alpha(\pi, b)^{\alpha / (1 - \alpha)}$
for $0 < \alpha < 1$. -/
theorem pomdpIDSObj_eq_rpow_pomdpInfoRatio {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (π : PMF S → PMF A) (b : PMF S) :
    pomdpIDSObj T O r γ hγ₀ hγ₁ α π b =
      (pomdpInfoRatio T O r γ hγ₀ hγ₁ α π b) ^ (α / (1 - α)) := by
  have h1α_ne : 1 - α ≠ 0 := (sub_pos.mpr hα₁).ne'; have hα_ne : α ≠ 0 := hα₀.ne'
  have hΔ := pomdpOneStepRegret_nonneg T r γ hγ₀ hγ₁ π b
  have hΘ := discountedInfoGain_nonneg T O hγ₀ hγ₁.le π b
  rw [pomdpIDSObj_apply, pomdpInfoRatio_of_ne T O r γ hγ₀ hγ₁ hα_ne hα₁.ne π b,
    Real.div_rpow (Real.rpow_nonneg hΔ _) (Real.rpow_nonneg hΘ _), ← Real.rpow_mul hΔ,
    ← Real.rpow_mul hΘ, show (1 / α) * (α / (1 - α)) = 1 / (1 - α) by field_simp,
    show (1 / α - 1) * (α / (1 - α)) = 1 by field_simp, Real.rpow_one]

/-- **Discounted $\mathrm{IDS}(1)$ regret bound**:
$\mathcal{R}(\pi, b) \le \Psi_1(\pi) / (1 - \gamma)$. -/
theorem pomdpRegret_le_infoRatio_bound_one (π : PMF S → PMF A) (b : PMF S) :
    pomdpRegret T O r γ hγ₀ hγ₁ π b ≤ pomdpSupInfoRatio T O r γ hγ₀ hγ₁ 1 π / (1 - γ) := by
  set M₁ := pomdpSupInfoRatio T O r γ hγ₀ hγ₁ 1 π
  have hbdd : BddAbove (Set.range (pomdpInfoRatio T O r γ hγ₀ hγ₁ 1 π)) :=
    ⟨‖pomdpOneStepRegret T r γ hγ₀ hγ₁ π‖, by
      rintro _ ⟨b', rfl⟩; rw [pomdpInfoRatio_one]
      exact (le_abs_self _).trans (beliefValueFun_abs_apply_le_norm _ b')⟩
  have hle : pomdpOneStepRegret T r γ hγ₀ hγ₁ π ≤ pomdpConstFun S M₁ := fun b' ↦ by
    rw [pomdpConstFun_apply]
    simpa only [pomdpInfoRatio_one] using
      pomdpInfoRatio_le_pomdpSupInfoRatio T O r γ hγ₀ hγ₁ 1 π hbdd b'
  rw [pomdpRegret_eq_discountedCostOp]
  exact (discountedCostOp_mono T O γ hγ₀ hγ₁ π hle b).trans_eq
    (discountedCostOp_const T O γ hγ₀ hγ₁ π M₁ b)

end InfoRatioAndBounds

section StationaryBounds
variable {S Y A : Type*} [Fintype S] [Fintype Y] [Fintype A] [Nonempty A]
  (O : S → A → PMF Y) (r : S → A → ℝ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)

omit [Nonempty A] in
private lemma stationary_entropyDiffFun_eq (π : PMF S → PMF A) (b : PMF S) :
    entropyDiffFun (fun s _ ↦ PMF.pure s) O γ π b =
      discountedInfoGain (fun s _ ↦ PMF.pure s) O γ π b := by
  rw [entropyDiffFun_apply, discountedInfoGain_stationary]

/-- **Discounted $\mathrm{IDS}(\alpha)$ regret bound** in a stationary environment
$T(s' \mid s, a) = \mathbf{1}_{\{s' = s\}}$ for $0 < \alpha < 1$:
$\mathcal{R}(\pi, b) \le (\Psi_\alpha(\pi) / (1 - \gamma))^\alpha \, H(b)^{1 - \alpha}$. -/
theorem pomdpRegret_le_infoRatio_bound {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (π : PMF S → PMF A)
    (hbdd : BddAbove (Set.range (pomdpInfoRatio (fun s _ ↦ PMF.pure s) O r γ hγ₀ hγ₁ α π)))
    (hsupp : ∀ b', discountedInfoGain (fun s _ ↦ PMF.pure s) O γ π b' = 0 →
      pomdpOneStepRegret (fun s _ ↦ PMF.pure s) r γ hγ₀ hγ₁ π b' = 0)
    (b : PMF S) :
    pomdpRegret (fun s _ ↦ PMF.pure s) O r γ hγ₀ hγ₁ π b ≤
      (pomdpSupInfoRatio (fun s _ ↦ PMF.pure s) O r γ hγ₀ hγ₁ α π / (1 - γ)) ^ α *
        (pmfShannonEntropyReal b) ^ (1 - α) := by
  have hα_ne : α ≠ 0 := hα₀.ne'
  let T₀ : S → A → PMF S := fun s _ ↦ PMF.pure s
  let f := pomdpOneStepRegret T₀ r γ hγ₀ hγ₁ π; let g := entropyDiffFun T₀ O γ π
  set M := pomdpSupInfoRatio T₀ O r γ hγ₀ hγ₁ α π
  have hM : 0 ≤ M := pomdpSupInfoRatio_nonneg T₀ O r γ hγ₀ hγ₁ α π
  have hf_nn : ∀ b', 0 ≤ f b' := fun b' ↦ pomdpOneStepRegret_nonneg T₀ r γ hγ₀ hγ₁ π b'
  have hg_nn : ∀ b', 0 ≤ g b' := fun b' ↦ by
    rw [stationary_entropyDiffFun_eq]; exact discountedInfoGain_nonneg T₀ O hγ₀ hγ₁.le π b'
  have hhfg_le : ∀ b', (f b') ^ (1 / α) * (g b') ^ (1 - 1 / α) ≤ M := fun b' ↦ by
    rcases eq_or_lt_of_le (hg_nn b') with hg0 | hg_pos
    · rw [← hg0, Real.zero_rpow (fun h ↦ hα₁.ne ((div_eq_one_iff_eq hα_ne).mp (by linarith)).symm),
        mul_zero]; exact hM
    · have hratio : (f b') ^ (1 / α) * (g b') ^ (1 - 1 / α) =
          pomdpInfoRatio T₀ O r γ hγ₀ hγ₁ α π b' := by
        dsimp only [f]; rw [pomdpInfoRatio_of_ne T₀ O r γ hγ₀ hγ₁ hα_ne hα₁.ne π b',
          ← stationary_entropyDiffFun_eq O γ π b', show 1 - 1 / α = -(1 / α - 1) by ring,
          Real.rpow_neg hg_pos.le, ← div_eq_mul_inv]
      rw [hratio]; exact pomdpInfoRatio_le_pomdpSupInfoRatio T₀ O r γ hγ₀ hγ₁ α π hbdd b'
  let hfg : BeliefValueFun S := WeightedSupFun.ofFun
    (fun b' ↦ (f b') ^ (1 / α) * (g b') ^ (1 - 1 / α)) hM fun b' ↦ by
      rw [mul_one, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hf_nn b') _)
        (Real.rpow_nonneg (hg_nn b') _))]; exact hhfg_le b'
  have hyoung := discountedCostOp_le_rpow_mul_rpow T₀ O γ hγ₀ hγ₁ π hα₀ hα₁
    (f := f) (g := g) (hfg := hfg) hf_nn hg_nn
    (fun b' hg0 ↦ hsupp b' ((stationary_entropyDiffFun_eq O γ π b').symm.trans hg0))
    (fun b' ↦ WeightedSupFun.ofFun_apply _ _ _ b') b
  have hChfg_le : discountedCostOp T₀ O γ hγ₀ hγ₁ π hfg b ≤ M / (1 - γ) :=
    (discountedCostOp_mono T₀ O γ hγ₀ hγ₁ π
      (fun b' ↦ (hhfg_le b').trans_eq (pomdpConstFun_apply S M b').symm) b).trans_eq
      (discountedCostOp_const T₀ O γ hγ₀ hγ₁ π M b)
  have hChfg_nn := discountedCostOp_nonneg T₀ O γ hγ₀ hγ₁ π (f := hfg)
    (fun b' ↦ mul_nonneg (Real.rpow_nonneg (hf_nn b') _) (Real.rpow_nonneg (hg_nn b') _)) b
  rw [pomdpRegret_eq_discountedCostOp]
  refine hyoung.trans ?_; rw [discountedCostOp_entropyDiffFun_eq]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hChfg_nn hChfg_le hα₀.le)
    (Real.rpow_nonneg (pmfShannonEntropyReal_nonneg b) _)

/-- **Discounted $\mathrm{IDS}(0)$ regret bound** in a stationary environment
$T(s' \mid s, a) = \mathbf{1}_{\{s' = s\}}$: $\mathcal{R}(\pi, b) \le \Psi_0(\pi) \, H(b)$. -/
theorem pomdpRegret_le_infoRatio_bound_zero (π : PMF S → PMF A)
    (hbdd : BddAbove (Set.range (pomdpInfoRatio (fun s _ ↦ PMF.pure s) O r γ hγ₀ hγ₁ 0 π)))
    (hsupp : ∀ b', discountedInfoGain (fun s _ ↦ PMF.pure s) O γ π b' = 0 →
      pomdpOneStepRegret (fun s _ ↦ PMF.pure s) r γ hγ₀ hγ₁ π b' = 0)
    (b : PMF S) :
    pomdpRegret (fun s _ ↦ PMF.pure s) O r γ hγ₀ hγ₁ π b ≤
      pomdpSupInfoRatio (fun s _ ↦ PMF.pure s) O r γ hγ₀ hγ₁ 0 π * pmfShannonEntropyReal b := by
  let T₀ : S → A → PMF S := fun s _ ↦ PMF.pure s
  let f := pomdpOneStepRegret T₀ r γ hγ₀ hγ₁ π; let g := entropyDiffFun T₀ O γ π
  set M₀ := pomdpSupInfoRatio T₀ O r γ hγ₀ hγ₁ 0 π
  have hle : f ≤ M₀ • g := fun b' ↦ by
    dsimp only [f]; rw [WeightedSupFun.coe_smul, stationary_entropyDiffFun_eq]
    rcases eq_or_lt_of_le (discountedInfoGain_nonneg T₀ O hγ₀ hγ₁.le π b') with hg0 | hg_pos
    · rw [hsupp b' hg0.symm, ← hg0, mul_zero]
    · have hr := pomdpInfoRatio_le_pomdpSupInfoRatio T₀ O r γ hγ₀ hγ₁ 0 π hbdd b'
      rw [pomdpInfoRatio_zero] at hr; exact (div_le_iff₀ hg_pos).mp hr
  rw [pomdpRegret_eq_discountedCostOp]
  exact (discountedCostOp_mono T₀ O γ hγ₀ hγ₁ π hle b).trans_eq
    (by rw [discountedCostOp_smul, WeightedSupFun.coe_smul, discountedCostOp_entropyDiffFun_eq])

end StationaryBounds

/-! ### Sharpness Witnesses on `Bool` -/

/-- Binary sharpness witness for the support hypothesis in `discountedCostOp_le_rpow_mul_rpow`. -/
theorem exists_discountedCostOp_young_sharpness_bool :
    ∃ (T : Bool → Bool → PMF Bool) (O : Bool → Bool → PMF Bool) (π : PMF Bool → PMF Bool)
      (f g hfg : BeliefValueFun Bool) (b : PMF Bool),
      (∀ b', 0 ≤ f b') ∧ (∀ b', 0 ≤ g b') ∧
      (∀ b', hfg b' = (f b') ^ (1 / (1 / 2 : ℝ)) * (g b') ^ (1 - 1 / (1 / 2 : ℝ))) ∧
      (discountedCostOp T O (1 / 2) (by norm_num) (by norm_num) π hfg b) ^ (1 / 2 : ℝ) *
        (discountedCostOp T O (1 / 2) (by norm_num) (by norm_num) π g b) ^ (1 - 1 / 2 : ℝ) <
        discountedCostOp T O (1 / 2) (by norm_num) (by norm_num) π f b := by
  classical
  let T : Bool → Bool → PMF Bool := fun s _ ↦ PMF.pure s
  let π : PMF Bool → PMF Bool := fun _ ↦ PMF.pure false
  let f : BeliefValueFun Bool := WeightedSupFun.ofFun
    (fun b' ↦ if b' = PMF.pure false then 1 else 0) zero_le_one fun b' ↦ by
      rw [mul_one]; split_ifs <;> norm_num
  refine ⟨T, T, π, f, entropyBeliefFun Bool, 0, PMF.pure false, ?_, ?_, ?_, ?_⟩
  · intro b'; dsimp only [f]; rw [WeightedSupFun.ofFun_apply]; split_ifs <;> norm_num
  · intro b'; dsimp only [entropyBeliefFun]; rw [WeightedSupFun.ofFun_apply]
    exact pmfShannonEntropyReal_nonneg b'
  · intro b'; rw [WeightedSupFun.coe_zero]; dsimp only [f, entropyBeliefFun]
    rw [WeightedSupFun.ofFun_apply, WeightedSupFun.ofFun_apply]
    by_cases hb : b' = PMF.pure false
    · subst hb; rw [pmfShannonEntropyReal_pure, Real.zero_rpow (by norm_num), mul_zero]
    · rw [ite_eq_right hb, Real.zero_rpow (by norm_num), zero_mul]
  · have hChfg : discountedCostOp T T (1 / 2) (by norm_num) (by norm_num) π 0
        (PMF.pure false) = 0 := by rw [discountedCostOp_zero, WeightedSupFun.coe_zero]
    have hCg : discountedCostOp T T (1 / 2) (by norm_num) (by norm_num) π
        (entropyBeliefFun Bool) (PMF.pure false) = 0 := by
      dsimp only [T]; rw [discountedCostOp_stationary_pure]
      dsimp only [entropyBeliefFun]; rw [WeightedSupFun.ofFun_apply, pmfShannonEntropyReal_pure,
        zero_div]
    have hCf : discountedCostOp T T (1 / 2) (by norm_num) (by norm_num) π f
        (PMF.pure false) = 2 := by
      dsimp only [T]; rw [discountedCostOp_stationary_pure]
      dsimp only [f]; rw [WeightedSupFun.ofFun_apply, ite_eq_left rfl]; norm_num
    rw [hChfg, hCg, hCf, Real.zero_rpow (by norm_num), zero_mul]; norm_num

/-- Binary sharpness witness for the support condition
$\Theta(\pi, b) = 0 \implies \Delta(\pi, b) = 0$ in the discounted $\mathrm{IDS}(\alpha)$ regret
bound on `Bool`. -/
theorem exists_pomdpRegret_infoRatio_sharpness_bool :
    ∃ (O : Bool → Bool → PMF Bool) (r : Bool → Bool → ℝ) (π : PMF Bool → PMF Bool)
      (b : PMF Bool),
      discountedInfoGain (fun s _ ↦ PMF.pure s) O (1 / 2) π b = 0 ∧
      0 < pomdpOneStepRegret (fun s _ ↦ PMF.pure s) r (1 / 2) (by norm_num) (by norm_num) π b ∧
      0 < pomdpRegret (fun s _ ↦ PMF.pure s) O r (1 / 2) (by norm_num) (by norm_num) π b := by
  let O : Bool → Bool → PMF Bool := fun s _ ↦ PMF.pure s
  let r : Bool → Bool → ℝ := fun s a ↦ if s = a then 1 else 0
  let π : PMF Bool → PMF Bool := fun _ ↦ PMF.pure false
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun a' : Bool ↦ r true a') = 1 :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ by fin_cases a' <;> norm_num [r])
      ((le_of_eq (by norm_num [r])).trans (Finset.le_sup' _ (Finset.mem_univ true)))
  have hΔ : pomdpOneStepRegret (fun s _ ↦ PMF.pure s) r (1 / 2) (by norm_num) (by norm_num)
      π (PMF.pure true) = 1 := by
    rw [pomdpOneStepRegret_stationary]; dsimp only [π]
    simp only [Fintype.sum_bool, PMF.pure_apply, ↓reduceIte, Bool.false_eq_true,
      ENNReal.toReal_zero, zero_mul, add_zero, ENNReal.toReal_one, one_mul, hsup]
    norm_num [r]
  refine ⟨O, r, π, PMF.pure true, ?_, ?_, ?_⟩
  · rw [discountedInfoGain_stationary]
    simp only [pmfShannonEntropyReal_pure, pomdpPosteriorBelief_stationary_pure,
      mul_zero, Finset.sum_const_zero, sub_self]
  · linarith
  · rw [pomdpRegret_eq_discountedCostOp, discountedCostOp_stationary_pure, hΔ]; norm_num

end

end PaperLib.ProbabilityTheory
