module

public import PaperLib.Dynamics.YoungTower.TiltedOperator
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Parameter-Free Single-Branch Transfer Operators and `νbar`-Koopman Duality

Establishes scalar `Real.exp` Taylor remainder inequalities, polynomial-vs-exponential roof-envelope
absorption bounds, continuous linear combinators (`smulRightCLM`, `applyCLM`,
`WeightedHolder.evalCLM`), the parameter-free single-branch weighted composition operator
`IsFullBranchGibbsMarkov.branchOp` on `WeightedHolder`, and its `νbar`-Koopman duality under
standard Lean axioms.

## Main declarations

- `Dynamics.smulRightCLM`, `Dynamics.applyCLM`, `Dynamics.WeightedHolder.evalCLM`
- `Dynamics.summable_piece_pow_mul_exp`, `Dynamics.tiltedRadius`
- `Dynamics.IsFullBranchGibbsMarkov.weightUpperConst`,
  `Dynamics.IsFullBranchGibbsMarkov.HasBranchBounds`,
  `Dynamics.IsFullBranchGibbsMarkov.IsBranchHolder`,
  `Dynamics.IsFullBranchGibbsMarkov.branchOp`,
  `Dynamics.IsFullBranchGibbsMarkov.integral_branchOp_mul`
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### Section 1: Scalar `Real.exp` Taylor Remainder, Absorption, and Linear Combinators -/

section ExpTaylor

/-- First-order Lipschitz bound for `Real.exp` on `ℝ`. -/
lemma abs_exp_sub_le_max (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * max (Real.exp a) (Real.exp b) := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b, max_comm]
    exact this b a (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, ⟨_, hcb⟩, hc⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
      Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
    have hdiff : Real.exp b - Real.exp a = Real.exp c * (b - a) :=
      (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hc.symm
    have hmax : Real.exp c ≤ max (Real.exp a) (Real.exp b) :=
      (Real.exp_le_exp.mpr hcb.le).trans (le_max_right _ _)
    rw [abs_sub_comm, abs_sub_comm a b, hdiff, abs_mul, abs_of_pos (Real.exp_pos c), mul_comm]
    exact mul_le_mul_of_nonneg_left hmax (abs_nonneg _)

private lemma abs_exp_sub_one_le_aux (x : ℝ) :
    |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have h1 := abs_exp_sub_le_max x 0
  rw [Real.exp_zero, sub_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (max_le (Real.exp_le_exp.mpr (le_abs_self x)) (Real.one_le_exp (abs_nonneg x)))
    (abs_nonneg x))

/-- Difference bound for the first-order exponential remainder `u ↦ exp u - 1 - u`. -/
lemma abs_exp_taylor1_sub_le (u v : ℝ) :
    |(Real.exp u - 1 - u) - (Real.exp v - 1 - v)| ≤
      |u - v| * max |u| |v| * Real.exp (max |u| |v|) := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v, max_comm |u| |v|]
    exact this v u (le_of_not_ge huv)
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · let g : ℝ → ℝ := fun z ↦ Real.exp z - 1 - z
    have hg_cont : Continuous g := by fun_prop
    have hg_deriv : ∀ z : ℝ, HasDerivAt g (Real.exp z - 1) z := fun z ↦
      (((Real.hasDerivAt_exp z).sub_const 1).sub (hasDerivAt_id z)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    obtain ⟨c, ⟨huc, hcv⟩, hc⟩ := exists_hasDerivAt_eq_slope g (fun z ↦ Real.exp z - 1) hlt
      hg_cont.continuousOn fun z _ ↦ hg_deriv z
    have hdiff : g v - g u = (Real.exp c - 1) * (v - u) :=
      (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hc.symm
    have hc_le : |c| ≤ max |u| |v| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le u, le_max_left |u| |v|],
        by linarith [le_abs_self v, le_max_right |u| |v|]⟩
    calc |g u - g v| = |Real.exp c - 1| * |u - v| := by
          rw [abs_sub_comm, hdiff, abs_mul, abs_sub_comm u v]
      _ ≤ (|c| * Real.exp |c|) * |u - v| :=
          mul_le_mul_of_nonneg_right (abs_exp_sub_one_le_aux c) (abs_nonneg _)
      _ ≤ (max |u| |v| * Real.exp (max |u| |v|)) * |u - v| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hc_le (Real.exp_le_exp.mpr hc_le) (Real.exp_pos _).le (by positivity))
            (abs_nonneg _)
      _ = |u - v| * max |u| |v| * Real.exp (max |u| |v|) := by ring

/-- Quadratic Taylor remainder bound `|exp x - 1 - x| ≤ x ^ 2 * exp |x|` at `0`. -/
lemma abs_exp_taylor1_zero_le (x : ℝ) :
    |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp |x| := by
  have h1 := abs_exp_taylor1_sub_le x 0
  rw [Real.exp_zero, sub_self, sub_zero, sub_zero, sub_zero, abs_zero,
    max_eq_left (abs_nonneg x), abs_mul_abs_self] at h1
  simpa only [sq] using h1

/-- Absorbs `(R_val + z) ^ k * exp(-κ * z)` into `K_abs * R_val ^ k` for `R_val ≥ 1` and `z ≥ 0`. -/
lemma add_pow_mul_exp_neg_le {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    ∃ K_abs > 0, ∀ {R_val z : ℝ}, 1 ≤ R_val → 0 ≤ z →
      (R_val + z) ^ k * Real.exp (-κ * z) ≤ K_abs * R_val ^ k := by
  set Ck : ℝ := (Nat.factorial k : ℝ) / κ ^ k + 1
  refine ⟨(2 : ℝ) ^ k * Ck, by positivity, fun {R_val z} hR1 hz ↦ ?_⟩
  have hmax : R_val + z ≤ 2 * max R_val z := by
    linarith [le_max_left R_val z, le_max_right R_val z]
  have hpow1 : (R_val + z) ^ k ≤ (2 : ℝ) ^ k * max (R_val ^ k) (z ^ k) := by
    calc (R_val + z) ^ k ≤ (2 * max R_val z) ^ k := pow_le_pow_left₀ (by linarith) hmax k
      _ = (2 : ℝ) ^ k * (max R_val z) ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k * max (R_val ^ k) (z ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases max_choice R_val z with hm | hm <;> rw [hm]
          · exact le_max_left _ _
          · exact le_max_right _ _
  have hz_exp : z ^ k * Real.exp (-κ * z) ≤ Ck := by
    have h1 := Real.pow_div_factorial_le_exp (κ * z) (mul_nonneg hκ.le hz) k
    rw [mul_pow] at h1
    have h2 : κ ^ k * z ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (κ * z) := by
      linarith [(div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h1]
    have h3 : z ^ k ≤ ((Nat.factorial k : ℝ) / κ ^ k) * Real.exp (κ * z) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hκ k)]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-κ * z)).le
    rw [mul_assoc, ← Real.exp_add, show κ * z + -κ * z = 0 by ring, Real.exp_zero, mul_one] at h4
    dsimp only [Ck]; linarith
  have hR_ge1 : 1 ≤ R_val ^ k := one_le_pow₀ hR1
  have hCk1 : 1 ≤ Ck := le_add_of_nonneg_left (by positivity)
  have hmax_exp : max (R_val ^ k) (z ^ k) * Real.exp (-κ * z) ≤ Ck * R_val ^ k := by
    rcases max_choice (R_val ^ k) (z ^ k) with hm | hm <;> rw [hm]
    · have hexp1 : Real.exp (-κ * z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc R_val ^ k * Real.exp (-κ * z) ≤ R_val ^ k * 1 :=
            mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ ≤ Ck * R_val ^ k := by nlinarith
    · calc z ^ k * Real.exp (-κ * z) ≤ Ck * 1 := by linarith
        _ ≤ Ck * R_val ^ k := mul_le_mul_of_nonneg_left hR_ge1 (by positivity)
  calc (R_val + z) ^ k * Real.exp (-κ * z)
    _ ≤ ((2 : ℝ) ^ k * max (R_val ^ k) (z ^ k)) * Real.exp (-κ * z) :=
        mul_le_mul_of_nonneg_right hpow1 (Real.exp_pos _).le
    _ = (2 : ℝ) ^ k * (max (R_val ^ k) (z ^ k) * Real.exp (-κ * z)) := by ring
    _ ≤ (2 : ℝ) ^ k * (Ck * R_val ^ k) := mul_le_mul_of_nonneg_left hmax_exp (by positivity)
    _ = ((2 : ℝ) ^ k * Ck) * R_val ^ k := by ring

/-- Continuous linear map sending `v : F` to `φ.smulRight v : E →L[ℝ] F`. -/
noncomputable def smulRightCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E →L[ℝ] ℝ) : F →L[ℝ] (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ φ.smulRight v
      map_add' := fun u v ↦ by ext x; simp [smul_add]
      map_smul' := fun c v ↦ by
        ext x
        simp only [RingHom.id_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
        exact smul_comm (φ x) c v }
    ‖φ‖
    (fun v ↦ ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg φ) (norm_nonneg v))
      fun x ↦ by
        change ‖φ x • v‖ ≤ ‖φ‖ * ‖v‖ * ‖x‖
        rw [norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs]
        calc ‖φ x‖ * ‖v‖ ≤ (‖φ‖ * ‖x‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (φ.le_opNorm x) (norm_nonneg v)
          _ = ‖φ‖ * ‖v‖ * ‖x‖ := by ring)

@[simp]
lemma smulRightCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E →L[ℝ] ℝ) (v : F) :
    smulRightCLM φ v = φ.smulRight v :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- Continuous linear map evaluating `T : E →L[ℝ] F` at a fixed vector `v : E`. -/
noncomputable def applyCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : E) : (E →L[ℝ] F) →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ T v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖v‖
    (fun T ↦ (T.le_opNorm v).trans_eq (mul_comm _ _))

@[simp]
lemma applyCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v : E) (T : E →L[ℝ] F) :
    applyCLM v T = T v := by
  rfl

/-- Polynomial-times-exponential summability from exponential summability with `2 * δ₀` margin. -/
lemma summable_piece_pow_mul_exp {J : Type*} {a : J → ℝ} (ha : ∀ j, 0 ≤ a j)
    {Rj : J → ℕ} {α δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsum : Summable (fun j : J ↦ a j * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ)))) (k : ℕ) :
    Summable (fun j : J ↦ a j * ((Rj j : ℝ) ^ k * Real.exp ((α + δ₀) * (Rj j : ℝ)))) := by
  set Ck : ℝ := (Nat.factorial k : ℝ) / δ₀ ^ k
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (ha j) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) k) (Real.exp_pos _).le))
    (fun j ↦ ?_) (hsum.mul_left Ck)
  have h1 : (δ₀ * (Rj j : ℝ)) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (δ₀ * (Rj j : ℝ)) :=
    Real.pow_div_factorial_le_exp (δ₀ * (Rj j : ℝ)) (mul_nonneg hδ₀.le (Nat.cast_nonneg _)) k
  have h2 : (Rj j : ℝ) ^ k ≤ Ck * Real.exp (δ₀ * (Rj j : ℝ)) := by
    rw [mul_pow] at h1
    have hm : δ₀ ^ k * (Rj j : ℝ) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (δ₀ * (Rj j : ℝ)) := by
      linarith [(div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp h1]
    dsimp only [Ck]
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ₀ k)]; linarith
  calc a j * ((Rj j : ℝ) ^ k * Real.exp ((α + δ₀) * (Rj j : ℝ)))
    _ ≤ a j * ((Ck * Real.exp (δ₀ * (Rj j : ℝ))) * Real.exp ((α + δ₀) * (Rj j : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (ha j)
    _ = Ck * (a j * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))) := by
        rw [mul_assoc Ck, ← Real.exp_add]
        have heq : δ₀ * (Rj j : ℝ) + (α + δ₀) * (Rj j : ℝ) = (α + 2 * δ₀) * (Rj j : ℝ) := by ring
        rw [heq]; ring

/-- Open parameter ball radius around `(0, 0)` on which `tiltedFamily` is `C^2`. -/
noncomputable def tiltedRadius (ρ α δ₀ C₀ : ℝ) : ℝ :=
  min (δ₀ / (4 * (C₀ + 1))) (α * (1 - ρ) / (8 * (C₀ + 1)))

lemma tiltedRadius_pos {ρ α δ₀ C₀ : ℝ} (hρ1 : ρ < 1) (hα0 : 0 < α) (hδ₀ : 0 < δ₀)
    (hC₀ : 0 < C₀) : 0 < tiltedRadius ρ α δ₀ C₀ := by
  have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
  unfold tiltedRadius
  positivity

lemma tiltedRadius_le_delta (ρ α δ₀ C₀ : ℝ) :
    tiltedRadius ρ α δ₀ C₀ ≤ δ₀ / (4 * (C₀ + 1)) :=
  min_le_left _ _

lemma tiltedRadius_le_alpha (ρ α δ₀ C₀ : ℝ) :
    tiltedRadius ρ α δ₀ C₀ ≤ α * (1 - ρ) / (8 * (C₀ + 1)) :=
  min_le_right _ _

end ExpTaylor

/-! ### Section 2: Parameter-Free Single-Branch Operators and `νbar`-Duality -/

section BranchOperators

namespace WeightedHolder

/-- Pointwise evaluation `v ↦ v y` as a continuous linear functional on `WeightedHolder`. -/
noncomputable def evalCLM {Q : Type*} [MetricSpace Q] {S : Set Q} {V : Q → ℝ} {α γ : ℝ} (y : S) :
    WeightedHolder S V α γ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v y
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (Real.exp (α * V y.1))
    (fun v ↦ by rw [Real.norm_eq_abs, mul_comm]; exact v.abs_apply_le_norm y)

@[simp]
lemma evalCLM_apply {Q : Type*} [MetricSpace Q] {S : Set Q} {V : Q → ℝ} {α γ : ℝ} (y : S)
    (v : WeightedHolder S V α γ) : evalCLM y v = v y := by
  rfl

end WeightedHolder

namespace IsFullBranchGibbsMarkov

variable {Q J : Type*} [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β₁ : ℝ}

/-- Uniform constant satisfying `h.normWeight j y ≤ weightUpperConst * νbar.real (P j)`. -/
noncomputable def weightUpperConst (h : IsFullBranchGibbsMarkov fbar m νbar P β₁) : ℝ :=
  Real.exp (h.jacDist / (1 - β₁) + 2 * h.invDensityLip)

lemma weightUpperConst_pos (h : IsFullBranchGibbsMarkov fbar m νbar P β₁) :
    0 < h.weightUpperConst :=
  Real.exp_pos _

lemma normWeight_le_weightUpperConst_mul (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    (j : J) (y : Q) :
    h.normWeight j y ≤ h.weightUpperConst * νbar.real (P j) := by
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  set LW : ℝ := h.jacDist / (1 - β₁) + 2 * h.invDensityLip
  have hLW : 0 ≤ LW := by
    dsimp only [LW]
    have := div_nonneg h.jacFun_spec.2.1 (sub_pos.mpr h.beta_lt_one).le
    have := h.invDensityLip_nonneg; linarith
  have hD : 0 < h.weightUpperConst := h.weightUpperConst_pos
  have hratio : ∀ z : Q, h.normWordWeight [j] y ≤ h.weightUpperConst * h.normWordWeight [j] z :=
      fun z ↦ by
    have hlog : Real.log (h.normWordWeight [j] y) ≤ LW + Real.log (h.normWordWeight [j] z) := by
      have h1 := (abs_le.mp (h.abs_log_normWordWeight_sub_le [j] y z)).2
      have h2 : LW * dist y z ≤ LW := mul_le_of_le_one_right hLW (h.dist_le_one y z)
      linarith
    calc h.normWordWeight [j] y
      _ = Real.exp (Real.log (h.normWordWeight [j] y)) :=
          (Real.exp_log (h.normWordWeight_pos [j] y)).symm
      _ ≤ Real.exp (LW + Real.log (h.normWordWeight [j] z)) := Real.exp_le_exp.mpr hlog
      _ = h.weightUpperConst * h.normWordWeight [j] z := by
          unfold weightUpperConst
          rw [Real.exp_add, Real.exp_log (h.normWordWeight_pos [j] z)]
  have hlo_lin : ENNReal.ofReal (h.weightUpperConst⁻¹ * h.normWordWeight [j] y) ≤
      νbar (wordPiece fbar P [j]) := by
    rw [h.measure_inv_wordPiece_eq_lintegral [j]]
    exact (by simp : ENNReal.ofReal (h.weightUpperConst⁻¹ * h.normWordWeight [j] y) =
      ∫⁻ _z, ENNReal.ofReal (h.weightUpperConst⁻¹ * h.normWordWeight [j] y) ∂νbar).trans_le
      (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal
        ((inv_mul_le_iff₀ hD).mpr (by linarith [hratio z])))
  have hreal_lo : h.weightUpperConst⁻¹ * h.normWordWeight [j] y ≤
      νbar.real (wordPiece fbar P [j]) := by
    have hto := ENNReal.toReal_mono (measure_ne_top νbar _) hlo_lin
    rwa [ENNReal.toReal_ofReal
      (mul_nonneg (inv_nonneg.mpr hD.le) (h.normWordWeight_pos [j] y).le), ← measureReal_def]
      at hto
  have hwp : wordPiece fbar P [j] = P j := by simp
  have hnw : h.normWordWeight [j] y = h.normWeight j y := by
    rw [normWordWeight_cons, wordBranch_nil, normWordWeight_nil, mul_one]
  rw [hwp, hnw] at hreal_lo
  have hm := mul_le_mul_of_nonneg_left hreal_lo hD.le
  rwa [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul] at hm

/-- Explicit `(Bψ, Lψ)` weighted Hölder multiplier bounds on branch `j : J`. -/
@[expose] def HasBranchBounds (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    (Rbar : Q → ℕ) (ρ α γ : ℝ) (j : J) (ψ : Q → ℝ) (Bψ Lψ : ℝ) : Prop :=
  let S := GoodRoofSet fbar Rbar ρ
  let V := roofEnvelope fbar Rbar ρ
  0 ≤ Bψ ∧ 0 ≤ Lψ ∧
    (∀ y : S, |ψ (h.inverseBranch j y.1)| * Real.exp (α * V (h.inverseBranch j y.1)) ≤
      Bψ * Real.exp (α * V y.1)) ∧
    (∀ a b : S, V a.1 ≤ V b.1 →
      |ψ (h.inverseBranch j a.1) - ψ (h.inverseBranch j b.1)| *
        Real.exp (α * V (h.inverseBranch j a.1)) ≤
        Lψ * Real.exp (α * V b.1) * dist a.1 b.1 ^ γ)

/-- Existence of weighted Hölder multiplier bounds on branch `j : J`. -/
def IsBranchHolder (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    (Rbar : Q → ℕ) (ρ α γ : ℝ) (j : J) (ψ : Q → ℝ) : Prop :=
  ∃ Bψ Lψ : ℝ, h.HasBranchBounds Rbar ρ α γ j ψ Bψ Lψ

private lemma branchOp_estimates_of_bounds (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ : ℝ} (hρ0 : 0 < ρ) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {j : J} {ψ : Q → ℝ} {Bψ Lψ : ℝ} (hb : h.HasBranchBounds Rbar ρ α γ j ψ Bψ Lψ)
    (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ) :
    let S := GoodRoofSet fbar Rbar ρ
    let V := roofEnvelope fbar Rbar ρ
    let wj := h.weightUpperConst * νbar.real (P j)
    (∀ y : S, |h.normWeight j y.1 * ψ (h.inverseBranch j y.1) *
        v ⟨h.inverseBranch j y.1, (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y.1).mpr y.2⟩| ≤
      (wj * Bψ * ‖v‖) * Real.exp (α * V y.1)) ∧
    (∀ y₁ y₂ : S,
      |h.normWeight j y₁.1 * ψ (h.inverseBranch j y₁.1) *
          v ⟨h.inverseBranch j y₁.1, (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y₁.1).mpr y₁.2⟩ -
        h.normWeight j y₂.1 * ψ (h.inverseBranch j y₂.1) *
          v ⟨h.inverseBranch j y₂.1, (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y₂.1).mpr y₂.2⟩| ≤
        (wj * ((1 + h.normWeightLip) * Bψ + Lψ) * ‖v‖) *
          max (Real.exp (α * V y₁.1)) (Real.exp (α * V y₂.1)) * dist y₁.1 y₂.1 ^ γ) := by
  intro S V wj
  rcases hb with ⟨hBψ0, hLψ0, hBψ, hLψ⟩
  have hinv_S : ∀ y : S, h.inverseBranch j y.1 ∈ S :=
    fun y ↦ (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y.1).mpr y.2
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_of_pos (h.normWeight_pos j y.1)]
    have h1 := h.normWeight_le_weightUpperConst_mul j y.1
    have h2 : |ψ (h.inverseBranch j y.1)| * |v ⟨h.inverseBranch j y.1, hinv_S y⟩| ≤
        ‖v‖ * (Bψ * Real.exp (α * V y.1)) := by
      calc |ψ (h.inverseBranch j y.1)| * |v ⟨h.inverseBranch j y.1, hinv_S y⟩|
        _ ≤ |ψ (h.inverseBranch j y.1)| * (‖v‖ * Real.exp (α * V (h.inverseBranch j y.1))) :=
          mul_le_mul_of_nonneg_left (v.abs_apply_le_norm _) (abs_nonneg _)
        _ = ‖v‖ * (|ψ (h.inverseBranch j y.1)| * Real.exp (α * V (h.inverseBranch j y.1))) := by
          ring
        _ ≤ ‖v‖ * (Bψ * Real.exp (α * V y.1)) :=
          mul_le_mul_of_nonneg_left (hBψ y) (norm_nonneg v)
    calc h.normWeight j y.1 * |ψ (h.inverseBranch j y.1)| *
            |v ⟨h.inverseBranch j y.1, hinv_S y⟩|
      _ = h.normWeight j y.1 *
            (|ψ (h.inverseBranch j y.1)| * |v ⟨h.inverseBranch j y.1, hinv_S y⟩|) := by ring
      _ ≤ wj * (‖v‖ * (Bψ * Real.exp (α * V y.1))) :=
          mul_le_mul h1 h2 (by positivity)
            (mul_nonneg h.weightUpperConst_pos.le measureReal_nonneg)
      _ = (wj * Bψ * ‖v‖) * Real.exp (α * V y.1) := by ring
  · suffices hord : ∀ {a b : S}, V a.1 ≤ V b.1 →
        |h.normWeight j a.1 * ψ (h.inverseBranch j a.1) *
            v ⟨h.inverseBranch j a.1, hinv_S a⟩ -
          h.normWeight j b.1 * ψ (h.inverseBranch j b.1) *
            v ⟨h.inverseBranch j b.1, hinv_S b⟩| ≤
          (wj * ((1 + h.normWeightLip) * Bψ + Lψ) * ‖v‖) *
            Real.exp (α * V b.1) * dist a.1 b.1 ^ γ by
      intro y₁ y₂
      rcases le_total (V y₁.1) (V y₂.1) with hle | hle
      · rw [max_eq_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hα0.le))]
        exact hord hle
      · rw [abs_sub_comm, dist_comm,
          max_eq_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hα0.le))]
        exact hord hle
    intro a b hVab
    let ga : S := ⟨h.inverseBranch j a.1, hinv_S a⟩
    let gb : S := ⟨h.inverseBranch j b.1, hinv_S b⟩
    have hVga_gb : V ga.1 ≤ V gb.1 := by
      dsimp only [V, ga, gb]
      rw [h.roofEnvelope_inverseBranch hRj_eq hρ0 j a.2,
        h.roofEnvelope_inverseBranch hRj_eq hρ0 j b.2]
      linarith [mul_le_mul_of_nonneg_left hVab hρ0.le]
    have hexp_ab : Real.exp (α * V a.1) ≤ Real.exp (α * V b.1) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hVab hα0.le)
    have hψv_a : |ψ ga.1| * |v ga| ≤ (Bψ * ‖v‖) * Real.exp (α * V b.1) := by
      calc |ψ ga.1| * |v ga|
        _ ≤ |ψ ga.1| * (‖v‖ * Real.exp (α * V ga.1)) :=
          mul_le_mul_of_nonneg_left (v.abs_apply_le_norm ga) (abs_nonneg _)
        _ = ‖v‖ * (|ψ ga.1| * Real.exp (α * V ga.1)) := by ring
        _ ≤ ‖v‖ * (Bψ * Real.exp (α * V b.1)) :=
          mul_le_mul_of_nonneg_left
            ((hBψ a).trans (mul_le_mul_of_nonneg_left hexp_ab hBψ0)) (norm_nonneg v)
        _ = (Bψ * ‖v‖) * Real.exp (α * V b.1) := by ring
    have hsplit :
        h.normWeight j a.1 * ψ ga.1 * v ga - h.normWeight j b.1 * ψ gb.1 * v gb =
          (h.normWeight j a.1 - h.normWeight j b.1) * ψ ga.1 * v ga +
          h.normWeight j b.1 * (ψ ga.1 - ψ gb.1) * v ga +
          h.normWeight j b.1 * ψ gb.1 * (v ga - v gb) := by ring
    have hp1 : |(h.normWeight j a.1 - h.normWeight j b.1) * ψ ga.1 * v ga| ≤
        (wj * (h.normWeightLip * Bψ) * ‖v‖) * Real.exp (α * V b.1) * dist a.1 b.1 ^ γ := by
      rw [abs_mul, abs_mul, mul_assoc]
      have hw_sub : |h.normWeight j a.1 - h.normWeight j b.1| ≤
          h.normWeightLip * wj * dist a.1 b.1 ^ γ :=
        (h.abs_normWeight_sub_le j a.1 b.1).trans
          (mul_le_mul
            (mul_le_mul_of_nonneg_left (h.normWeight_le_weightUpperConst_mul j b.1)
              h.normWeightLip_nonneg)
            (h.rpow_dist_le_dist hγ0 hγ1 a.1 b.1) dist_nonneg
            (mul_nonneg h.normWeightLip_nonneg
              (mul_nonneg h.weightUpperConst_pos.le measureReal_nonneg)))
      exact (mul_le_mul hw_sub hψv_a (by positivity)
        (mul_nonneg (mul_nonneg h.normWeightLip_nonneg
          (mul_nonneg h.weightUpperConst_pos.le measureReal_nonneg))
          (Real.rpow_nonneg dist_nonneg γ))).trans_eq (by ring)
    have hp2 : |h.normWeight j b.1 * (ψ ga.1 - ψ gb.1) * v ga| ≤
        (wj * Lψ * ‖v‖) * Real.exp (α * V b.1) * dist a.1 b.1 ^ γ := by
      rw [abs_mul, abs_mul, abs_of_pos (h.normWeight_pos j b.1), mul_assoc]
      have hsub_v : |ψ ga.1 - ψ gb.1| * |v ga| ≤
          (Lψ * ‖v‖) * Real.exp (α * V b.1) * dist a.1 b.1 ^ γ := by
        calc |ψ ga.1 - ψ gb.1| * |v ga|
          _ ≤ ‖v‖ * (|ψ ga.1 - ψ gb.1| * Real.exp (α * V ga.1)) :=
            (mul_le_mul_of_nonneg_left (v.abs_apply_le_norm ga) (abs_nonneg _)).trans_eq (by ring)
          _ ≤ (Lψ * ‖v‖) * Real.exp (α * V b.1) * dist a.1 b.1 ^ γ :=
            (mul_le_mul_of_nonneg_left (hLψ a b hVab) (norm_nonneg v)).trans_eq (by ring)
      exact (mul_le_mul (h.normWeight_le_weightUpperConst_mul j b.1) hsub_v (by positivity)
        (mul_nonneg h.weightUpperConst_pos.le measureReal_nonneg)).trans_eq (by ring)
    have hp3 : |h.normWeight j b.1 * ψ gb.1 * (v ga - v gb)| ≤
        (wj * Bψ * ‖v‖) * Real.exp (α * V b.1) * dist a.1 b.1 ^ γ := by
      rw [abs_mul, abs_mul, abs_of_pos (h.normWeight_pos j b.1), mul_assoc]
      have h1 := v.abs_sub_le_norm ga gb
      rw [max_eq_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hVga_gb hα0.le))] at h1
      have hd_le : dist ga.1 gb.1 ^ γ ≤ dist a.1 b.1 ^ γ :=
        Real.rpow_le_rpow dist_nonneg
          ((h.dist_inverseBranch j a.1 b.1).le.trans
            (mul_le_of_le_one_left dist_nonneg h.beta_lt_one.le)) hγ0.le
      have hv_sub : |ψ gb.1| * |v ga - v gb| ≤
          (Bψ * ‖v‖) * Real.exp (α * V b.1) * dist a.1 b.1 ^ γ := by
        calc |ψ gb.1| * |v ga - v gb|
          _ ≤ (‖v‖ * dist a.1 b.1 ^ γ) * (|ψ gb.1| * Real.exp (α * V gb.1)) :=
            (mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left hd_le (by positivity)))
              (abs_nonneg _)).trans_eq (by ring)
          _ ≤ (Bψ * ‖v‖) * Real.exp (α * V b.1) * dist a.1 b.1 ^ γ :=
            (mul_le_mul_of_nonneg_left (hBψ b) (by positivity)).trans_eq (by ring)
      exact (mul_le_mul (h.normWeight_le_weightUpperConst_mul j b.1) hv_sub (by positivity)
        (mul_nonneg h.weightUpperConst_pos.le measureReal_nonneg)).trans_eq (by ring)
    rw [hsplit]
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add hp1 hp2) hp3).trans_eq (by ring))

/-- Parameter-free single-branch weighted composition operator on `WeightedHolder`, equal to `0`
when `ψ` does not satisfy `IsBranchHolder`. -/
noncomputable def branchOp (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ : ℝ} (hρ0 : 0 < ρ) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (j : J) (ψ : Q → ℝ) :
    WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ →L[ℝ]
      WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ :=
  @dite _ (h.IsBranchHolder Rbar ρ α γ j ψ) (Classical.propDecidable _)
    (fun hψ ↦
      let Bψ := Classical.choose hψ
      let Lψ := Classical.choose (Classical.choose_spec hψ)
      let hb := Classical.choose_spec (Classical.choose_spec hψ)
      let wj := h.weightUpperConst * νbar.real (P j)
      have hwj0 : 0 ≤ wj := mul_nonneg h.weightUpperConst_pos.le measureReal_nonneg
      have h1w : 0 ≤ 1 + h.normWeightLip := add_nonneg zero_le_one h.normWeightLip_nonneg
      LinearMap.mkContinuous
        { toFun := fun v ↦
            ⟨fun y ↦ h.normWeight j y.1 * ψ (h.inverseBranch j y.1) *
                v ⟨h.inverseBranch j y.1, (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y.1).mpr y.2⟩,
              ⟨wj * Bψ * ‖v‖, mul_nonneg (mul_nonneg hwj0 hb.1) (norm_nonneg v),
                wj * ((1 + h.normWeightLip) * Bψ + Lψ) * ‖v‖,
                mul_nonneg (mul_nonneg hwj0 (add_nonneg (mul_nonneg h1w hb.1) hb.2.1))
                  (norm_nonneg v),
                (h.branchOp_estimates_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 hb v).1,
                (h.branchOp_estimates_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 hb v).2⟩⟩
          map_add' := fun u v ↦ WeightedHolder.ext fun y ↦ by
            change _ * (u _ + v _) = _ * u _ + _ * v _; ring
          map_smul' := fun c v ↦ WeightedHolder.ext fun y ↦ by
            change _ * (c * v _) = c * (_ * v _); ring }
        (wj * ((2 + h.normWeightLip) * Bψ + Lψ))
        (fun v ↦ (WeightedHolder.norm_le_of_bounds _
          (mul_nonneg (mul_nonneg hwj0 hb.1) (norm_nonneg v))
          (mul_nonneg (mul_nonneg hwj0 (add_nonneg (mul_nonneg h1w hb.1) hb.2.1)) (norm_nonneg v))
          (h.branchOp_estimates_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 hb v).1
          (h.branchOp_estimates_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 hb v).2).trans_eq (by ring)))
    (fun _ ↦ 0)

lemma branchOp_apply_of_bounds (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ : ℝ} (hρ0 : 0 < ρ) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {j : J} {ψ : Q → ℝ} {Bψ Lψ : ℝ} (hb : h.HasBranchBounds Rbar ρ α γ j ψ Bψ Lψ)
    (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ)
    (y : GoodRoofSet fbar Rbar ρ) :
    h.branchOp hRj_eq hρ0 hα0 hγ0 hγ1 j ψ v y =
      h.normWeight j y.1 * ψ (h.inverseBranch j y.1) *
        v ⟨h.inverseBranch j y.1, (h.inverseBranch_mem_goodRoofSet_iff hρ0 j y.1).mpr y.2⟩ := by
  have hψ : h.IsBranchHolder Rbar ρ α γ j ψ := ⟨Bψ, Lψ, hb⟩
  unfold branchOp
  simp only [hψ, ↓reduceDIte]
  rfl

lemma norm_branchOp_le_of_bounds (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ : ℝ} (hρ0 : 0 < ρ) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {j : J} {ψ : Q → ℝ} {Bψ Lψ : ℝ} (hb : h.HasBranchBounds Rbar ρ α γ j ψ Bψ Lψ) :
    ‖h.branchOp hRj_eq hρ0 hα0 hγ0 hγ1 j ψ‖ ≤
      h.weightUpperConst * νbar.real (P j) * ((2 + h.normWeightLip) * Bψ + Lψ) := by
  set wj : ℝ := h.weightUpperConst * νbar.real (P j)
  have hwj0 : 0 ≤ wj := mul_nonneg h.weightUpperConst_pos.le measureReal_nonneg
  have h1w : 0 ≤ 1 + h.normWeightLip := add_nonneg zero_le_one h.normWeightLip_nonneg
  have h2w : 0 ≤ 2 + h.normWeightLip := add_nonneg zero_le_two h.normWeightLip_nonneg
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hwj0 (add_nonneg (mul_nonneg h2w hb.1) hb.2.1)) fun v ↦ ?_
  have hest := h.branchOp_estimates_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 hb v
  refine (WeightedHolder.norm_le_of_bounds (h.branchOp hRj_eq hρ0 hα0 hγ0 hγ1 j ψ v)
    (A := wj * Bψ * ‖v‖) (B := wj * ((1 + h.normWeightLip) * Bψ + Lψ) * ‖v‖)
    (mul_nonneg (mul_nonneg hwj0 hb.1) (norm_nonneg v))
    (mul_nonneg (mul_nonneg hwj0 (add_nonneg (mul_nonneg h1w hb.1) hb.2.1)) (norm_nonneg v))
    (fun y ↦ by rw [h.branchOp_apply_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 hb v y]; exact hest.1 y)
    (fun y₁ y₂ ↦ by
      rw [h.branchOp_apply_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 hb v y₁,
        h.branchOp_apply_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 hb v y₂]
      exact hest.2 y₁ y₂)).trans_eq ?_
  dsimp only [wj]; ring

/-- `νbar`-Koopman duality for a single branch operator `branchOp`. -/
lemma integral_branchOp_mul (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {ρ α γ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {j : J} {ψ : Q → ℝ} (hψm : Measurable ψ) {Bψ Lψ : ℝ}
    (hb : h.HasBranchBounds Rbar ρ α γ j ψ Bψ Lψ)
    (v : WeightedHolder (GoodRoofSet fbar Rbar ρ) (roofEnvelope fbar Rbar ρ) α γ)
    {χ : Q → ℝ} (hχm : Measurable χ)
    (hint_pj : IntegrableOn (fun x : Q ↦ ψ x * v.extZero x * χ (fbar x)) (P j) νbar) :
    ∫ y, (h.branchOp hRj_eq hρ0 hα0 hγ0 hγ1 j ψ v).extZero y * χ y ∂νbar =
      ∫ x in P j, ψ x * v.extZero x * χ (fbar x) ∂νbar := by
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  let S := GoodRoofSet fbar Rbar ρ
  let V := roofEnvelope fbar Rbar ρ
  have hSm : MeasurableSet S := measurableSet_goodRoofSet h.measurable_f hRm ρ
  have hVm : Measurable V := measurable_roofEnvelope h.measurable_f hRm ρ
  have hSc : νbar Sᶜ = 0 :=
    measure_compl_goodRoofSet_eq_zero h.measurePreserving_inv hRm hInt hρ0 hρ1
  let F : Q → ℝ := fun x ↦ ψ x * v.extZero x * χ (fbar x)
  have hFm : Measurable F :=
    (hψm.mul (v.measurable_extZero hSm hVm hγ0)).mul (hχm.comp h.measurable_f)
  have hnn : ∀ {G : Q → ℝ}, Measurable G → (∀ x, 0 ≤ G x) → IntegrableOn G (P j) νbar →
      Integrable (fun y ↦ h.normWeight j y * G (h.inverseBranch j y)) νbar ∧
        ∫ y, h.normWeight j y * G (h.inverseBranch j y) ∂νbar = ∫ x in P j, G x ∂νbar := by
    intro G hGm hG0 hGint
    have hpt0 : ∀ y : Q, 0 ≤ h.normWeight j y * G (h.inverseBranch j y) :=
      fun y ↦ mul_nonneg (h.normWeight_pos j y).le (hG0 _)
    have hlin : ∫⁻ y, ENNReal.ofReal (h.normWeight j y * G (h.inverseBranch j y)) ∂νbar =
        ∫⁻ x in P j, ENNReal.ofReal (G x) ∂νbar := by
      have heq : (fun y ↦ ENNReal.ofReal (h.normWeight j y * G (h.inverseBranch j y))) =
          fun y ↦ ENNReal.ofReal (h.normWeight j y) *
            ENNReal.ofReal (G (h.inverseBranch j y)) :=
        funext fun y ↦ ENNReal.ofReal_mul (h.normWeight_pos j y).le
      rw [heq]
      simpa using (h.setLIntegral_comp_inverseBranch_inv j MeasurableSet.univ
        (ENNReal.measurable_ofReal.comp hGm)).symm
    have hint_y : Integrable (fun y ↦ h.normWeight j y * G (h.inverseBranch j y)) νbar :=
      ⟨((h.measurable_normWeight j).mul
        (hGm.comp (h.measurable_inverseBranch j))).aestronglyMeasurable,
        by rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hpt0), hlin]
           exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hG0)).mp hGint.hasFiniteIntegral⟩
    have hofr1 := ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ hpt0)
    have hofr2 := ofReal_integral_eq_lintegral_ofReal hGint (ae_of_all _ hG0)
    have hto := congrArg ENNReal.toReal (hofr1.trans (hlin.trans hofr2.symm))
    rw [ENNReal.toReal_ofReal (integral_nonneg hpt0),
      ENNReal.toReal_ofReal (integral_nonneg hG0)] at hto
    exact ⟨hint_y, hto⟩
  let Fp : Q → ℝ := fun x ↦ max (F x) 0
  let Fm : Q → ℝ := fun x ↦ max (-F x) 0
  have hFp_int : IntegrableOn Fp (P j) νbar :=
    Integrable.mono' hint_pj.abs (hFm.max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        dsimp only [Fp, Pi.abs_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _))
  have hFm_int : IntegrableOn Fm (P j) νbar :=
    Integrable.mono' hint_pj.abs (hFm.neg.max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        dsimp only [Fm, Pi.abs_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs _) (abs_nonneg _))
  rcases hnn (G := Fp) (hFm.max measurable_const) (fun _ ↦ le_max_right _ _) hFp_int with
    ⟨hi1, he1⟩
  rcases hnn (G := Fm) (hFm.neg.max measurable_const) (fun _ ↦ le_max_right _ _) hFm_int with
    ⟨hi2, he2⟩
  have hF_split : ∀ x, F x = Fp x - Fm x := fun x ↦ by
    dsimp only [Fp, Fm]
    rcases le_total 0 (F x) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
  have hae_lhs : (fun y ↦
      (h.branchOp hRj_eq hρ0 hα0 hγ0 hγ1 j ψ v).extZero y * χ y) =ᵐ[νbar]
      fun y ↦ h.normWeight j y * Fp (h.inverseBranch j y) -
        h.normWeight j y * Fm (h.inverseBranch j y) := by
    filter_upwards [ae_iff.mpr hSc] with y hy
    have hfy : χ y = χ (fbar (h.inverseBranch j y)) :=
      congrArg χ (h.apply_inverseBranch j y).symm
    rw [(h.branchOp hRj_eq hρ0 hα0 hγ0 hγ1 j ψ v).extZero_of_mem hy,
      h.branchOp_apply_of_bounds hRj_eq hρ0 hα0 hγ0 hγ1 hb v ⟨y, hy⟩,
      ← v.extZero_of_mem ((h.inverseBranch_mem_goodRoofSet_iff hρ0 j y).mpr hy), hfy]
    have hmul_eq : h.normWeight j y * ψ (h.inverseBranch j y) *
        v.extZero (h.inverseBranch j y) * χ (fbar (h.inverseBranch j y)) =
        h.normWeight j y * F (h.inverseBranch j y) := by dsimp only [F]; ring
    rw [hmul_eq, hF_split, mul_sub]
  rw [integral_congr_ae hae_lhs, integral_sub hi1 hi2, he1, he2,
    show (fun x ↦ ψ x * v.extZero x * χ (fbar x)) = fun x ↦ Fp x - Fm x from funext hF_split,
    integral_sub hFp_int hFm_int]

end IsFullBranchGibbsMarkov

end BranchOperators

end Dynamics

end
