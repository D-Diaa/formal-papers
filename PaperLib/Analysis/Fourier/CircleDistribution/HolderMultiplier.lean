module

public import PaperLib.Analysis.Fourier.CircleDistribution.GagliardoSobolev
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Fractional Hölder Multipliers and Endpoint Failure on the Circle

This module establishes fractional-order $C^{s+\delta}(\mathbb{T}_T)$ multiplier bounds ($s \ge 0$,
$\delta > 0$) on $\dot{H}^s_0(\mathbb{T}_T, \mathbb{K})$ and $\dot{H}^{-s}_0(\mathbb{T}_T,
\mathbb{K})$ via Gagliardo–Slobodeckij norm equivalence (`GagliardoSobolev`), together with an
explicit lacunary cosine counterexample proving failure of the $C^{1/2}(\mathbb{T}_T)$ endpoint
multiplier bound on $\dot{H}^{-1/2}_0(\mathbb{T}_T, \mathbb{R})$ under standard Lean axioms.

## Main declarations

* `AddCircle.circleHolderMultiplierConst`,
  `AddCircle.SmoothMap.homogeneousSobolevNorm_mul_le_holder`,
  `AddCircle.distribMul_memHomogeneousSobolev_neg_holder`,
  `AddCircle.homogeneousSobolevNorm_meanFreeProj_distribMul_neg_le_holder`,
  `AddCircle.SmoothMap.homogeneousSobolevNorm_mul_neg_le_holder`: fractional-order
  $C^{s+\delta}(\mathbb{T}_T)$ multiplier bounds on $\dot{H}^s_0$ and $\dot{H}^{-s}_0$.
* `AddCircle.lacunaryCosineAlpha`, `AddCircle.lacunaryCosineBeta`,
  `AddCircle.exists_lacunaryCosineAlpha_circleHolderNorm_half_le`,
  `AddCircle.lacunaryCosineBeta_homogeneousSobolevNorm_neg_half_le`,
  `AddCircle.lacunaryCosine_mul_homogeneousSobolevNorm_neg_half_ge`,
  `AddCircle.not_exists_circleHolderHalf_multiplier_bound`: endpoint $s = 1/2$ failure via
  lacunary cosine polynomials.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace AddCircle

/-! ### Private integral, Fourier, and algebraic helpers -/

private theorem integrable_complex_of_continuous {T : ℝ} [Fact (0 < T)] {f : AddCircle T → ℂ}
    (hf : Continuous f) : Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem rclikeMap_real_hm (r : ℝ) : RCLike.map ℝ ℂ r = (r : ℂ) := by simp

private theorem smoothMap_finset_sum_apply_hm {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    (s : Finset ι) (f : ι → SmoothMap T 𝕜) (x : AddCircle T) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum ({ toFun := (· x), map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    SmoothMap T 𝕜 →+ 𝕜) f s

private theorem distribFourierCoeffRCLike_ofSmoothMap_sum {T : ℝ} {𝕜 : Type*} [RCLike 𝕜]
    [Fact (0 < T)] {ι : Type*} (s : Finset ι) (f : ι → SmoothMap T 𝕜) (ξ : ℤ) :
    distribFourierCoeffRCLike (ofSmoothMap (∑ i ∈ s, f i)) ξ =
      ∑ i ∈ s, distribFourierCoeffRCLike (ofSmoothMap (f i)) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ofSmoothMap_zero, distribFourierCoeffRCLike_zero_dist]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ofSmoothMap_add,
      distribFourierCoeffRCLike_add, ih]

private theorem distribFourierCoeffRCLike_ofSmoothMap_real_smul {T : ℝ} [Fact (0 < T)]
    (r : ℝ) (φ : SmoothMap T ℝ) (ξ : ℤ) :
    distribFourierCoeffRCLike (ofSmoothMap (r • φ)) ξ =
      (r : ℂ) * distribFourierCoeffRCLike (ofSmoothMap φ) ξ := by
  rw [ofSmoothMap_smul, distribFourierCoeffRCLike_smul]; simp

private theorem integral_cosChar_eq_zero {T : ℝ} [Fact (0 < T)] {m : ℤ} (hm : m ≠ 0) :
    ∫ x, SmoothMap.cosChar T m x ∂haarAddCircle = 0 := by
  have hc := (cos_sin_eval_of_distribFourierCoeffRCLike (constDistribution T (1 : ℝ)) m).1
  rw [distribFourierCoeffRCLike_constDistribution, ite_eq_right_iff.mpr fun h ↦ absurd h hm,
    distribFourierCoeffRCLike_constDistribution,
    ite_eq_right_iff.mpr fun h ↦ absurd h (neg_ne_zero.mpr hm),
    constDistribution_apply, one_mul, SmoothMap.ofRealRCLike_real, rclikeMap_real_hm] at hc
  exact Complex.ofReal_eq_zero.mp (hc.trans (by norm_num))

private theorem sum_choose_mul_pow_hm (m : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * x ^ k) = (1 + x) ^ m := by
  rw [add_comm 1 x, add_pow]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_comm]

private theorem ennreal_mul_left_mono_hm {c a b : ℝ≥0∞} (h : a ≤ b) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left h (zero_le (a := c))

private theorem setLIntegral_Ioc_symm_le_hm (r : ℝ) (F : ℝ → ℝ≥0∞)
    (hFeven : ∀ h, F (-h) = F h) :
    ∫⁻ h in Ioc (-r) r, F h ≤ 2 * ∫⁻ h in Ioc 0 r, F h := by
  have hsub : Ioc (-r) r ⊆ Neg.neg ⁻¹' Ico 0 r ∪ Ioc 0 r := fun h ⟨h1, h2⟩ ↦
    if h0 : h ≤ 0 then Or.inl ⟨neg_nonneg.mpr h0, neg_lt.mp h1⟩ else Or.inr ⟨lt_of_not_ge h0, h2⟩
  have hneg_eq : ∫⁻ h in Neg.neg ⁻¹' Ico 0 r, F h = ∫⁻ y in Ioc 0 r, F y := by
    calc ∫⁻ h in Neg.neg ⁻¹' Ico 0 r, F h
        = ∫⁻ h in Neg.neg ⁻¹' Ico 0 r, F (-(-h)) := by simp_rw [neg_neg]
      _ = ∫⁻ y in Ico 0 r, F (-y) :=
          (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.neg ℝ).measurableEmbedding (fun y ↦ F (-y)) (Ico 0 r)
      _ = ∫⁻ y in Ico 0 r, F y := by simp_rw [hFeven]
      _ = ∫⁻ y in Ioc 0 r, F y := setLIntegral_congr Ico_ae_eq_Ioc
  calc ∫⁻ h in Ioc (-r) r, F h
      ≤ ∫⁻ h in Neg.neg ⁻¹' Ico 0 r ∪ Ioc 0 r, F h := lintegral_mono_set hsub
    _ ≤ (∫⁻ h in Neg.neg ⁻¹' Ico 0 r, F h) + ∫⁻ h in Ioc 0 r, F h := lintegral_union_le F _ _
    _ = 2 * ∫⁻ h in Ioc 0 r, F h := by rw [hneg_eq, two_mul]

private theorem setLIntegral_Ioc_zero_rpow_hm {p a : ℝ} (hp : -1 < p) (ha : 0 ≤ a) :
    ∫⁻ h in Ioc 0 a, ENNReal.ofReal (h ^ p) = ENNReal.ofReal (a ^ (p + 1) / (p + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_rpow' hp).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ Real.rpow_nonneg hx.1.le p),
    ← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl hp),
    Real.zero_rpow (by linarith), sub_zero]

private theorem sSup_iteratedDeriv_nonneg_hm {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (f : AddCircle T → 𝕜) :
    0 ≤ sSup (range fun x : ℝ ↦
      ‖_root_.iteratedDeriv k (fun y : ℝ ↦ f (y : AddCircle T)) x‖) :=
  Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; positivity)

/-! ### Section 1: Fractional-order $C^{s+\delta}(\mathbb{T}_T)$ multiplier bounds -/

section HolderMultiplier
variable {T : ℝ} {𝕜 : Type*} [RCLike 𝕜]

/-- Explicit positive constant governing fractional-order $C^{s+\delta}(\mathbb{T}_T)$ multipliers
on $\dot{H}^s(\mathbb{T}_T)$ and $\dot{H}^{-s}(\mathbb{T}_T)$ for `s ≥ 0` and `δ > 0`. -/
def circleHolderMultiplierConst (T s δ : ℝ) : ℝ :=
  if s = (⌊s⌋₊ : ℝ) then circleNatMultiplierConst T ⌊s⌋₊
  else let θ := s - (⌊s⌋₊ : ℝ); (1 + T / (2 * Real.pi)) ^ ⌊s⌋₊ *
    Real.sqrt (2 * gagliardoUpperConst T θ / gagliardoLowerConst T θ +
      4 * max ((T / 2) ^ (2 - 2 * θ) / (2 - 2 * θ)) ((T / 2) ^ (2 * δ) / (2 * δ)) /
        gagliardoLowerConst T θ)

theorem circleHolderMultiplierConst_def (T s δ : ℝ) :
    circleHolderMultiplierConst T s δ =
      if s = (⌊s⌋₊ : ℝ) then circleNatMultiplierConst T ⌊s⌋₊
      else let θ := s - (⌊s⌋₊ : ℝ); (1 + T / (2 * Real.pi)) ^ ⌊s⌋₊ *
        Real.sqrt (2 * gagliardoUpperConst T θ / gagliardoLowerConst T θ +
          4 * max ((T / 2) ^ (2 - 2 * θ) / (2 - 2 * θ)) ((T / 2) ^ (2 * δ) / (2 * δ)) /
            gagliardoLowerConst T θ) := by rfl

theorem circleHolderMultiplierConst_pos [Fact (0 < T)] {s δ : ℝ} (hs : 0 ≤ s) (_hδ : 0 < δ) :
    0 < circleHolderMultiplierConst T s δ := by
  have hTpos : 0 < T := Fact.out; rw [circleHolderMultiplierConst_def]
  split_ifs with hint
  · exact circleNatMultiplierConst_pos ⌊s⌋₊
  · have hθ0 : 0 < s - (⌊s⌋₊ : ℝ) := sub_pos.mpr ((Nat.floor_le hs).lt_of_ne' hint)
    have hθ1 : s - (⌊s⌋₊ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one s)
    have hlo := gagliardoLowerConst_pos (T := T) (s - (⌊s⌋₊ : ℝ))
    have hhi := gagliardoUpperConst_pos (T := T) hθ0 hθ1
    have h2θ : 0 < 2 - 2 * (s - (⌊s⌋₊ : ℝ)) := by linarith
    have h1 : 0 < (T / 2) ^ (2 - 2 * (s - (⌊s⌋₊ : ℝ))) / (2 - 2 * (s - (⌊s⌋₊ : ℝ))) := by
      positivity
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))

private theorem circleHolderNorm_nat_le_add (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (α : SmoothMap T 𝕜) :
    circleHolderNorm T (m : ℝ) α ≤ circleHolderNorm T ((m : ℝ) + δ) α := by
  rw [circleHolderNorm_def, circleHolderNorm_def, Nat.floor_natCast,
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), add_zero]
  have htail : 0 ≤ if (m : ℝ) + δ = (⌊(m : ℝ) + δ⌋₊ : ℝ) then (0 : ℝ) else
      circleHolderSeminorm ((m : ℝ) + δ - ⌊(m : ℝ) + δ⌋₊)
        (_root_.iteratedDeriv ⌊(m : ℝ) + δ⌋₊ fun y : ℝ ↦ α (y : AddCircle T)) := by
    split_ifs
    · exact le_rfl
    · exact circleHolderSeminorm_nonneg _ _
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ (Nat.le_floor (by linarith))))
    fun j _ _ ↦ sSup_iteratedDeriv_nonneg_hm j α).trans (le_add_of_nonneg_right htail)

private theorem norm_iteratedDeriv_sub_le_circleHolderNorm [Fact (0 < T)] {s δ : ℝ} (hs : 0 ≤ s)
    (_hδ : 0 < δ) {j : ℕ} (hj : j ≤ ⌊s⌋₊) (α : SmoothMap T 𝕜) (x : AddCircle T) (h : ℝ) :
    ‖α.iteratedDeriv j (x + (h : AddCircle T)) - α.iteratedDeriv j x‖ ≤
      circleHolderNorm T (s + δ) α *
        (if j < ⌊s + δ⌋₊ then |h| else |h| ^ (s - (⌊s⌋₊ : ℝ) + δ)) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← AddCircle.coe_add, SmoothMap.iteratedDeriv_coe, SmoothMap.iteratedDeriv_coe]
  set G : ℝ → 𝕜 := _root_.iteratedDeriv j fun z : ℝ ↦ α (z : AddCircle T)
  by_cases hlt : j < ⌊s + δ⌋₊
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hlt h']
    have hdiff := α.contDiff_lift.differentiable_iteratedDeriv j
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
    have hdbound : ∀ z : ℝ, ‖_root_.deriv G z‖ ≤ circleHolderNorm T (s + δ) α := fun z ↦ by
      rw [show _root_.deriv G z = _root_.iteratedDeriv (j + 1) (fun t : ℝ ↦ α (t : AddCircle T)) z
          from (congr_fun _root_.iteratedDeriv_succ z).symm, ← SmoothMap.iteratedDeriv_coe]
      exact (norm_apply_le_smoothSeminorm_zero (α.iteratedDeriv (j + 1)) z).trans
        (by rw [smoothSeminorm_iteratedDeriv, zero_add]
            exact smoothSeminorm_le_circleHolderNorm_of_le (Nat.succ_le_of_lt hlt) α)
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hdiff z) (fun z _ ↦ hdbound z) convex_univ (mem_univ y) (mem_univ (y + h))
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hlt]
    have hj_eq : j = ⌊s + δ⌋₊ := le_antisymm (hj.trans (Nat.floor_mono (by linarith)))
      (Nat.le_of_not_lt hlt)
    have hfl_eq : ⌊s + δ⌋₊ = ⌊s⌋₊ := le_antisymm (hj_eq ▸ hj) (Nat.floor_mono (by linarith))
    have hθδ_pos : 0 < s - (⌊s⌋₊ : ℝ) + δ := by linarith [Nat.floor_le hs]
    have hne_int : s + δ ≠ (⌊s + δ⌋₊ : ℝ) := by rw [hfl_eq]; linarith [Nat.floor_le hs]
    by_cases hh : h = 0
    · subst hh; simp [Real.zero_rpow hθδ_pos.ne']
    · obtain ⟨_, _, hhold⟩ := isCircleHolder_iff.mp (α.isCircleHolder (by linarith : 0 ≤ s + δ))
      rcases hhold with hcontra | ⟨C, _, hC⟩
      · exact (hne_int hcontra).elim
      have hbdd : BddAbove { r : ℝ | ∃ u v : ℝ, u ≠ v ∧ r =
          ‖_root_.iteratedDeriv ⌊s + δ⌋₊ (fun z : ℝ ↦ α (z : AddCircle T)) u -
            _root_.iteratedDeriv ⌊s + δ⌋₊ (fun z : ℝ ↦ α (z : AddCircle T)) v‖ /
            |u - v| ^ (s + δ - (⌊s + δ⌋₊ : ℝ)) } := ⟨C, by
        rintro _ ⟨u, v, huv, rfl⟩
        exact (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr huv)) _)).mpr
          (hC u v)⟩
      have hsemi_ge : ‖G (y + h) - G y‖ / |h| ^ (s - (⌊s⌋₊ : ℝ) + δ) ≤
          circleHolderSeminorm (s + δ - (⌊s + δ⌋₊ : ℝ))
            (_root_.iteratedDeriv ⌊s + δ⌋₊ fun z : ℝ ↦ α (z : AddCircle T)) := by
        rw [circleHolderSeminorm_def]
        refine le_csSup hbdd ⟨y + h, y, fun heq ↦ hh (by linarith), ?_⟩
        simp only [G, hj_eq, show s + δ - (⌊s + δ⌋₊ : ℝ) = s - (⌊s⌋₊ : ℝ) + δ by
          rw [hfl_eq]; ring, add_sub_cancel_left]
      have hsemi_le : circleHolderSeminorm (s + δ - (⌊s + δ⌋₊ : ℝ))
          (_root_.iteratedDeriv ⌊s + δ⌋₊ fun z : ℝ ↦ α (z : AddCircle T)) ≤
          circleHolderNorm T (s + δ) α := by
        rw [circleHolderNorm_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' hne_int]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ ↦ sSup_iteratedDeriv_nonneg_hm k α)
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr hh) _)).mp (hsemi_ge.trans hsemi_le)

private theorem integral_weight_d_sq_le [Fact (0 < T)] {s δ θ : ℝ} (hδ : 0 < δ) (_hθ0 : 0 < θ)
    (hθ1 : θ < 1) (j : ℕ) :
    ∫⁻ h in Ioc (-T / 2) (T / 2),
        ENNReal.ofReal (|h| ^ (-1 - 2 * θ) *
          (if j < ⌊s + δ⌋₊ then |h| else |h| ^ (θ + δ)) ^ 2) ≤
      ENNReal.ofReal (2 * max ((T / 2) ^ (2 - 2 * θ) / (2 - 2 * θ))
        ((T / 2) ^ (2 * δ) / (2 * δ))) := by
  have hTpos : 0 < T := Fact.out
  have h2θ_pos : 0 < 2 - 2 * θ := by linarith
  let d : ℝ → ℝ := fun h ↦ if j < ⌊s + δ⌋₊ then |h| else |h| ^ (θ + δ)
  change ∫⁻ h in Ioc (-T / 2) (T / 2), ENNReal.ofReal (|h| ^ (-1 - 2 * θ) * (d h) ^ 2) ≤ _
  have hsym := setLIntegral_Ioc_symm_le_hm (T / 2)
    (fun h ↦ ENNReal.ofReal (|h| ^ (-1 - 2 * θ) * (d h) ^ 2)) fun h ↦ by simp [d, abs_neg]
  rw [← neg_div] at hsym
  refine hsym.trans ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_mul (by positivity)]
  refine ennreal_mul_left_mono_hm ?_
  by_cases hlt : j < ⌊s + δ⌋₊
  · have hpt_d : ∀ h ∈ Ioc 0 (T / 2),
        ENNReal.ofReal (|h| ^ (-1 - 2 * θ) * (d h) ^ 2) = ENNReal.ofReal (h ^ (1 - 2 * θ)) :=
      fun h ⟨h1, _⟩ ↦ by
        simp only [d, ite_eq_left_iff.mpr fun h' ↦ absurd hlt h', abs_of_pos h1]
        congr 1; rw [← Real.rpow_natCast h 2, ← Real.rpow_add h1]; congr 1; push_cast; ring
    rw [setLIntegral_congr_fun measurableSet_Ioc hpt_d,
      setLIntegral_Ioc_zero_rpow_hm (by linarith : -1 < 1 - 2 * θ) (by positivity),
      show 1 - 2 * θ + 1 = 2 - 2 * θ by ring]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · have hpt_d : ∀ h ∈ Ioc 0 (T / 2),
        ENNReal.ofReal (|h| ^ (-1 - 2 * θ) * (d h) ^ 2) = ENNReal.ofReal (h ^ (-1 + 2 * δ)) :=
      fun h ⟨h1, _⟩ ↦ by
        simp only [d, ite_eq_right_iff.mpr fun h' ↦ absurd h' hlt, abs_of_pos h1]
        congr 1; rw [← Real.rpow_natCast (h ^ (θ + δ)) 2, ← Real.rpow_mul h1.le,
          ← Real.rpow_add h1]; congr 1; push_cast; ring
    rw [setLIntegral_congr_fun measurableSet_Ioc hpt_d,
      setLIntegral_Ioc_zero_rpow_hm (by linarith : -1 < -1 + 2 * δ) (by positivity),
      show (-1 + 2 * δ + 1 : ℝ) = 2 * δ by ring]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

private theorem homogeneousSobolevNorm_mul_le_theta [Fact (0 < T)] {s δ θ : ℝ} (hs : 0 ≤ s)
    (hδ : 0 < δ) (hθ_eq : θ = s - (⌊s⌋₊ : ℝ)) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {j : ℕ} (hj : j ≤ ⌊s⌋₊) (α b : SmoothMap T 𝕜) :
    homogeneousSobolevNorm θ (ofSmoothMap (α.iteratedDeriv j * b)) ≤
      Real.sqrt (2 * gagliardoUpperConst T θ / gagliardoLowerConst T θ +
        4 * max ((T / 2) ^ (2 - 2 * θ) / (2 - 2 * θ)) ((T / 2) ^ (2 * δ) / (2 * δ)) /
          gagliardoLowerConst T θ) *
        circleHolderNorm T (s + δ) α *
        Real.sqrt (max (homogeneousSobolevSqNorm θ (ofSmoothMap b))
          (∫ x : AddCircle T, ‖b x‖ ^ 2 ∂haarAddCircle)) := by
  have hTpos : 0 < T := Fact.out
  have h2θ_pos : 0 < 2 - 2 * θ := by linarith
  set L2b : ℝ := ∫ x : AddCircle T, ‖b x‖ ^ 2 ∂haarAddCircle
  set M0 : ℝ := max ((T / 2) ^ (2 - 2 * θ) / (2 - 2 * θ)) ((T / 2) ^ (2 * δ) / (2 * δ))
  have hint_nn : 0 ≤ L2b := integral_nonneg fun _ ↦ sq_nonneg _
  have hmax_nn : 0 ≤ M0 := le_max_of_le_left (by positivity)
  set N : ℝ := circleHolderNorm T (s + δ) α
  have hN0 : 0 ≤ N := circleHolderNorm_nonneg T (s + δ) α
  set a : SmoothMap T 𝕜 := α.iteratedDeriv j
  have ha_sup : ∀ z : AddCircle T, ‖a z‖ ≤ N := fun z ↦
    (norm_apply_le_smoothSeminorm_zero a z).trans (by
      rw [smoothSeminorm_iteratedDeriv, zero_add]
      exact smoothSeminorm_le_circleHolderNorm_of_le (hj.trans (Nat.floor_mono (by linarith))) α)
  let d : ℝ → ℝ := fun h ↦ if j < ⌊s + δ⌋₊ then |h| else |h| ^ (θ + δ)
  have hd_pt : ∀ (x : AddCircle T) (h : ℝ), ‖a (x + (h : AddCircle T)) - a x‖ ≤ N * d h :=
    fun x h ↦ by
      simpa only [a, N, d, hθ_eq] using norm_iteratedDeriv_sub_le_circleHolderNorm hs hδ hj α x h
  have hpt : ∀ (h : ℝ) (x : AddCircle T),
      ENNReal.ofReal (‖(a * b) (x + (h : AddCircle T)) - (a * b) x‖ ^ 2) ≤
        ENNReal.ofReal (2 * N ^ 2 * (d h) ^ 2 * ‖b x‖ ^ 2) +
          ENNReal.ofReal (2 * N ^ 2 * ‖b (x + (h : AddCircle T)) - b x‖ ^ 2) := fun h x ↦ by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htri := norm_add_le ((a (x + (h : AddCircle T)) - a x) * b x)
      (a (x + (h : AddCircle T)) * (b (x + (h : AddCircle T)) - b x))
    have hsq1 : ‖(a (x + (h : AddCircle T)) - a x) * b x‖ ^ 2 ≤ N ^ 2 * (d h) ^ 2 * ‖b x‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right (hd_pt x h) (norm_nonneg _))) 2).trans_eq (by ring)
    have hsq2 : ‖a (x + (h : AddCircle T)) * (b (x + (h : AddCircle T)) - b x)‖ ^ 2 ≤
        N ^ 2 * ‖b (x + (h : AddCircle T)) - b x‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_right (ha_sup _) (norm_nonneg _))) 2).trans_eq (by ring)
    rw [show (a * b) (x + (h : AddCircle T)) - (a * b) x =
      (a (x + (h : AddCircle T)) - a x) * b x +
        a (x + (h : AddCircle T)) * (b (x + (h : AddCircle T)) - b x) by
      simp only [SmoothMap.mul_apply]; ring]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖(a (x + (h : AddCircle T)) - a x) * b x‖ -
        ‖a (x + (h : AddCircle T)) * (b (x + (h : AddCircle T)) - b x)‖)]
  have hinner : ∀ h : ℝ,
      ∫⁻ x : AddCircle T, ENNReal.ofReal (‖(a * b) (x + (h : AddCircle T)) - (a * b) x‖ ^ 2)
        ∂haarAddCircle ≤
      ENNReal.ofReal (2 * N ^ 2 * (d h) ^ 2) * ENNReal.ofReal L2b + ENNReal.ofReal (2 * N ^ 2) *
        ∫⁻ x : AddCircle T, ENNReal.ofReal (‖b (x + (h : AddCircle T)) - b x‖ ^ 2)
          ∂haarAddCircle := fun h ↦ by
    refine (lintegral_mono (hpt h)).trans_eq ?_
    have hm1 : Measurable (fun x : AddCircle T ↦ 2 * N ^ 2 * (d h) ^ 2 * ‖b x‖ ^ 2) :=
      continuous_const.measurable.mul (b.continuous.norm.pow 2).measurable
    rw [lintegral_add_left hm1.ennreal_ofReal]
    have hmul1 : (fun x : AddCircle T ↦ ENNReal.ofReal (2 * N ^ 2 * (d h) ^ 2 * ‖b x‖ ^ 2)) =
        fun x ↦ ENNReal.ofReal (2 * N ^ 2 * (d h) ^ 2) * ENNReal.ofReal (‖b x‖ ^ 2) :=
      funext fun _ ↦ ENNReal.ofReal_mul (by positivity)
    have hmul2 : (fun x : AddCircle T ↦
          ENNReal.ofReal (2 * N ^ 2 * ‖b (x + (h : AddCircle T)) - b x‖ ^ 2)) =
        fun x ↦ ENNReal.ofReal (2 * N ^ 2) *
          ENNReal.ofReal (‖b (x + (h : AddCircle T)) - b x‖ ^ 2) :=
      funext fun _ ↦ ENNReal.ofReal_mul (by positivity)
    rw [hmul1, hmul2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    dsimp only [L2b]
    rw [ofReal_integral_eq_lintegral_ofReal ((b.memLp 2).norm.integrable_sq)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have houter :
      (∫⁻ h in Ioc (-T / 2) (T / 2), ENNReal.ofReal (|h| ^ (-1 - 2 * θ)) *
        ∫⁻ x : AddCircle T, ENNReal.ofReal (‖(a * b) (x + (h : AddCircle T)) - (a * b) x‖ ^ 2)
          ∂haarAddCircle) ≤ ENNReal.ofReal (2 * N ^ 2 * (2 * M0) * L2b +
      2 * N ^ 2 * gagliardoUpperConst T θ * homogeneousSobolevSqNorm θ (ofSmoothMap b)) := by
    have hpt_out : ∀ h : ℝ,
        ENNReal.ofReal (|h| ^ (-1 - 2 * θ)) * ∫⁻ x : AddCircle T,
            ENNReal.ofReal (‖(a * b) (x + (h : AddCircle T)) - (a * b) x‖ ^ 2) ∂haarAddCircle ≤
          ENNReal.ofReal (2 * N ^ 2 * L2b) * ENNReal.ofReal (|h| ^ (-1 - 2 * θ) * (d h) ^ 2) +
            ENNReal.ofReal (2 * N ^ 2) * (ENNReal.ofReal (|h| ^ (-1 - 2 * θ)) *
              ∫⁻ x : AddCircle T, ENNReal.ofReal (‖b (x + (h : AddCircle T)) - b x‖ ^ 2)
                ∂haarAddCircle) := fun h ↦ by
      refine (ennreal_mul_left_mono_hm (hinner h)).trans (le_of_eq ?_)
      rw [mul_add]; congr 1
      · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      · rw [← mul_assoc, mul_comm (ENNReal.ofReal (|h| ^ (-1 - 2 * θ))) _, mul_assoc]
    have hd_meas : Measurable d := by
      by_cases hlt : j < ⌊s + δ⌋₊ <;> simp only [d, hlt, ↓reduceIte]
      exacts [continuous_abs.measurable, continuous_abs.measurable.pow_const _]
    have hm_out : Measurable (fun h : ℝ ↦
        ENNReal.ofReal (2 * N ^ 2 * L2b) * ENNReal.ofReal (|h| ^ (-1 - 2 * θ) * (d h) ^ 2)) :=
      ((continuous_abs.measurable.pow_const (-1 - 2 * θ)).mul
        (hd_meas.pow_const 2)).ennreal_ofReal.const_mul _
    refine (lintegral_mono hpt_out).trans ?_
    rw [lintegral_add_left hm_out, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hhi_nn := (gagliardoUpperConst_pos (T := T) hθ0 hθ1).le
    have hsob_nn := homogeneousSobolevSqNorm_nonneg θ (ofSmoothMap b)
    refine (add_le_add (ennreal_mul_left_mono_hm (integral_weight_d_sq_le hδ hθ0 hθ1 j))
      (ennreal_mul_left_mono_hm (SmoothMap.lintegral_gagliardo_bounds hθ0 hθ1 b).2)).trans
        (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hlo := (SmoothMap.lintegral_gagliardo_bounds hθ0 hθ1 (a * b)).1
  have hlo_pos : 0 < gagliardoLowerConst T θ := gagliardoLowerConst_pos θ
  have hhi_pos := (gagliardoUpperConst_pos (T := T) hθ0 hθ1).le
  have hsob_nn := homogeneousSobolevSqNorm_nonneg θ (ofSmoothMap b)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlo.trans houter)
  rw [ENNReal.toReal_ofReal (mul_nonneg hlo_pos.le (homogeneousSobolevSqNorm_nonneg _ _)),
    ENNReal.toReal_ofReal (by positivity)] at hr
  set M := max (homogeneousSobolevSqNorm θ (ofSmoothMap b)) L2b
  have hdiv : homogeneousSobolevSqNorm θ (ofSmoothMap (a * b)) ≤
      (2 * gagliardoUpperConst T θ / gagliardoLowerConst T θ +
        4 * M0 / gagliardoLowerConst T θ) * N ^ 2 * M := by
    rw [show (2 * gagliardoUpperConst T θ / gagliardoLowerConst T θ +
        4 * M0 / gagliardoLowerConst T θ) * N ^ 2 * M =
        (4 * M0 * N ^ 2 * M + 2 * gagliardoUpperConst T θ * N ^ 2 * M) /
          gagliardoLowerConst T θ by ring]
    refine (le_div_iff₀ hlo_pos).mpr ?_
    calc homogeneousSobolevSqNorm θ (ofSmoothMap (a * b)) * gagliardoLowerConst T θ
        ≤ 4 * M0 * N ^ 2 * L2b +
            2 * gagliardoUpperConst T θ * N ^ 2 * homogeneousSobolevSqNorm θ (ofSmoothMap b) := by
          linarith
      _ ≤ 4 * M0 * N ^ 2 * M + 2 * gagliardoUpperConst T θ * N ^ 2 * M := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _
  have hC0 : 0 ≤ 2 * gagliardoUpperConst T θ / gagliardoLowerConst T θ +
      4 * M0 / gagliardoLowerConst T θ := by positivity
  rw [homogeneousSobolevNorm_def]
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (by
    rw [Real.sqrt_mul (mul_nonneg hC0 (sq_nonneg N)), Real.sqrt_mul hC0 (N ^ 2), Real.sqrt_sq hN0])

/-- **Fractional-order $C^{s+\delta}(\mathbb{T}_T)$ multiplier bound on
$\dot{H}^s_0(\mathbb{T}_T, \mathbb{K})$**. -/
theorem SmoothMap.homogeneousSobolevNorm_mul_le_holder [Fact (0 < T)] {s δ : ℝ} (hs : 0 ≤ s)
    (hδ : 0 < δ) (α : SmoothMap T 𝕜) {φ : SmoothMap T 𝕜}
    (hφ : ∫ x, φ x ∂haarAddCircle = 0) :
    homogeneousSobolevNorm s (ofSmoothMap (α * φ)) ≤
      circleHolderMultiplierConst T s δ * circleHolderNorm T (s + δ) α *
        homogeneousSobolevNorm s (ofSmoothMap φ) := by
  have hTpos : 0 < T := Fact.out
  by_cases hint : s = (⌊s⌋₊ : ℝ)
  · rw [circleHolderMultiplierConst_def, ite_eq_left_iff.mpr fun h' ↦ absurd hint h']
    have hnat := SmoothMap.homogeneousSobolevNorm_mul_le_nat ⌊s⌋₊ α hφ
    have hnorm_le := circleHolderNorm_nat_le_add ⌊s⌋₊ hδ.le α
    rw [← hint] at hnat hnorm_le
    exact hnat.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnorm_le (circleNatMultiplierConst_pos _).le)
      (homogeneousSobolevNorm_nonneg _ _))
  · set m : ℕ := ⌊s⌋₊; set θ : ℝ := s - (m : ℝ)
    have hθ0 : 0 < θ := sub_pos.mpr ((Nat.floor_le hs).lt_of_ne' hint)
    have hθ1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one s)
    rw [circleHolderMultiplierConst_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' hint]
    dsimp only
    set Cθ : ℝ := Real.sqrt (2 * gagliardoUpperConst T θ / gagliardoLowerConst T θ +
      4 * max ((T / 2) ^ (2 - 2 * θ) / (2 - 2 * θ)) ((T / 2) ^ (2 * δ) / (2 * δ)) /
        gagliardoLowerConst T θ)
    have hscal : homogeneousSobolevNorm s (ofSmoothMap (α * φ)) =
        (T / (2 * Real.pi)) ^ m *
          homogeneousSobolevNorm θ (ofSmoothMap ((α * φ).iteratedDeriv m)) := by
      have h1 := homogeneousSobolevNorm_distribIteratedDeriv m s (ofSmoothMap (α * φ))
      rw [distribIteratedDeriv_ofSmoothMap] at h1
      rw [h1, ← mul_assoc, ← mul_pow,
        show T / (2 * Real.pi) * (2 * Real.pi / T) = 1 by field_simp [hTpos.ne', Real.pi_pos.ne'],
        one_pow, one_mul]
    have hleib : homogeneousSobolevNorm θ (ofSmoothMap ((α * φ).iteratedDeriv m)) ≤
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
          homogeneousSobolevNorm θ (ofSmoothMap (α.iteratedDeriv (m - k) * φ.iteratedDeriv k)) := by
      rw [SmoothMap.iteratedDeriv_mul]
      refine (homogeneousSobolevNorm_finset_sum_le θ (Finset.range (m + 1)) _).trans
        (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [ofSmoothMap_smul, homogeneousSobolevNorm_smul,
        show (m.choose k : 𝕜) = ((m.choose k : ℝ) : 𝕜) by push_cast; rfl,
        RCLike.norm_ofReal, abs_of_nonneg (Nat.cast_nonneg _)]
    have hterm : ∀ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
          homogeneousSobolevNorm θ (ofSmoothMap (α.iteratedDeriv (m - k) * φ.iteratedDeriv k)) ≤
        (m.choose k : ℝ) * (2 * Real.pi / T) ^ k * Cθ * circleHolderNorm T (s + δ) α *
          homogeneousSobolevNorm s (ofSmoothMap φ) := fun k hk ↦ by
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 := homogeneousSobolevNorm_mul_le_theta hs hδ rfl hθ0 hθ1 (Nat.sub_le m k) α
        (φ.iteratedDeriv k)
      have hsob_b : homogeneousSobolevSqNorm θ (ofSmoothMap (φ.iteratedDeriv k)) ≤
          ((2 * Real.pi / T) ^ k * homogeneousSobolevNorm s (ofSmoothMap φ)) ^ 2 := by
        rw [← homogeneousSobolevNorm_sq]
        refine pow_le_pow_left₀ (homogeneousSobolevNorm_nonneg _ _) ?_ 2
        have hd := homogeneousSobolevNorm_distribIteratedDeriv k ((k : ℝ) + θ) (ofSmoothMap φ)
        rw [add_sub_cancel_left, distribIteratedDeriv_ofSmoothMap] at hd
        rw [hd]
        exact mul_le_mul_of_nonneg_left (homogeneousSobolevNorm_le_of_le
          (by dsimp only [θ]; linarith [(Nat.cast_le (α := ℝ)).mpr hk_le])
          (φ.memHomogeneousSobolev s)) (by positivity)
      have hl2_b : ∫ x : AddCircle T, ‖φ.iteratedDeriv k x‖ ^ 2 ∂haarAddCircle ≤
          ((2 * Real.pi / T) ^ k * homogeneousSobolevNorm s (ofSmoothMap φ)) ^ 2 := by
        rw [← Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (SmoothMap.l2_norm_iteratedDeriv_le_homogeneousSobolev
            (((Nat.cast_le (α := ℝ)).mpr hk_le).trans (Nat.floor_le hs)) φ hφ) 2
      have hsqrt_le : Real.sqrt (max (homogeneousSobolevSqNorm θ (ofSmoothMap (φ.iteratedDeriv k)))
            (∫ x : AddCircle T, ‖φ.iteratedDeriv k x‖ ^ 2 ∂haarAddCircle)) ≤
          (2 * Real.pi / T) ^ k * homogeneousSobolevNorm s (ofSmoothMap φ) :=
        (Real.sqrt_le_sqrt (max_le hsob_b hl2_b)).trans_eq
          (Real.sqrt_sq (mul_nonneg (by positivity) (homogeneousSobolevNorm_nonneg _ _)))
      exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hsqrt_le
        (mul_nonneg (Real.sqrt_nonneg _) (circleHolderNorm_nonneg _ _ _))))
        (Nat.cast_nonneg _)).trans_eq (by ring)
    have hsum_le : homogeneousSobolevNorm θ (ofSmoothMap ((α * φ).iteratedDeriv m)) ≤
        (1 + 2 * Real.pi / T) ^ m * Cθ * circleHolderNorm T (s + δ) α *
          homogeneousSobolevNorm s (ofSmoothMap φ) :=
      hleib.trans ((Finset.sum_le_sum hterm).trans_eq
        (by simp_rw [← Finset.sum_mul, sum_choose_mul_pow_hm]))
    rw [hscal]
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_pow,
      show T / (2 * Real.pi) * (1 + 2 * Real.pi / T) = 1 + T / (2 * Real.pi) by
        field_simp [hTpos.ne', Real.pi_pos.ne']; ring]

/-- Distributional multiplication by `α : SmoothMap T 𝕜` preserves $\dot{H}^{-s}(\mathbb{T}_T)$
for `s ≥ 0`, `δ > 0`, and `u : ZeroMeanHomogeneousSobolev T 𝕜 (-s)`. -/
theorem distribMul_memHomogeneousSobolev_neg_holder [Fact (0 < T)] {s δ : ℝ} (hs : 0 ≤ s)
    (hδ : 0 < δ) (α : SmoothMap T 𝕜) (u : ZeroMeanHomogeneousSobolev T 𝕜 (-s)) :
    MemHomogeneousSobolev (-s) (distribMul α u.toDist) :=
  distribMul_memHomogeneousSobolev_neg_of_forward_bound α
    (mul_nonneg (circleHolderMultiplierConst_pos hs hδ).le (circleHolderNorm_nonneg _ _ _))
    (fun _ hφ ↦ SmoothMap.homogeneousSobolevNorm_mul_le_holder hs hδ α hφ) u

/-- **Fractional-order $C^{s+\delta}(\mathbb{T}_T)$ multiplier bound on
$\dot{H}^{-s}_0(\mathbb{T}_T, \mathbb{K})$**. -/
theorem homogeneousSobolevNorm_meanFreeProj_distribMul_neg_le_holder [Fact (0 < T)] {s δ : ℝ}
    (hs : 0 ≤ s) (hδ : 0 < δ) (α : SmoothMap T 𝕜)
    (u : ZeroMeanHomogeneousSobolev T 𝕜 (-s)) :
    homogeneousSobolevNorm (-s) (meanFreeProj T (distribMul α u.toDist)) ≤
      circleHolderMultiplierConst T s δ * circleHolderNorm T (s + δ) α * ‖u‖ :=
  homogeneousSobolevNorm_meanFreeProj_distribMul_neg_le_of_forward_bound α
    (mul_nonneg (circleHolderMultiplierConst_pos hs hδ).le (circleHolderNorm_nonneg _ _ _))
    (fun _ hφ ↦ SmoothMap.homogeneousSobolevNorm_mul_le_holder hs hδ α hφ) u

/-- Smooth negative-order specialization of the fractional $C^{s+\delta}(\mathbb{T}_T)$ multiplier
bound. -/
theorem SmoothMap.homogeneousSobolevNorm_mul_neg_le_holder [Fact (0 < T)] {s δ : ℝ} (hs : 0 ≤ s)
    (hδ : 0 < δ) (α : SmoothMap T 𝕜) {β : SmoothMap T 𝕜}
    (hβ : ∫ x, β x ∂haarAddCircle = 0) :
    homogeneousSobolevNorm (-s) (ofSmoothMap (α * β)) ≤
      circleHolderMultiplierConst T s δ * circleHolderNorm T (s + δ) α *
        homogeneousSobolevNorm (-s) (ofSmoothMap β) :=
  SmoothMap.homogeneousSobolevNorm_mul_neg_le_of_forward_bound α hβ
    (homogeneousSobolevNorm_meanFreeProj_distribMul_neg_le_holder hs hδ α)

end HolderMultiplier

/-! ### Section 2: Endpoint `s = 1 / 2` failure counterexample -/

section EndpointCounterexample

/-- First family of lacunary cosine polynomials $\alpha_N(x) = \sum_{k=2}^{N+1} 2^{-k/2}
\cos(2\pi \cdot 2^k x / T)$, bounded uniformly in $C^{1/2}(\mathbb{T}_T, \mathbb{R})$. -/
def lacunaryCosineAlpha (T : ℝ) (N : ℕ) : SmoothMap T ℝ :=
  ∑ k ∈ Finset.Icc 2 (N + 1), ((2 : ℝ) ^ (-(k : ℝ) / 2)) • SmoothMap.cosChar T ((2 : ℤ) ^ k)

theorem lacunaryCosineAlpha_def (T : ℝ) (N : ℕ) :
    lacunaryCosineAlpha T N =
      ∑ k ∈ Finset.Icc 2 (N + 1), ((2 : ℝ) ^ (-(k : ℝ) / 2)) • SmoothMap.cosChar T ((2 : ℤ) ^ k) :=
  by rfl

@[simp] theorem lacunaryCosineAlpha_apply (T : ℝ) (N : ℕ) (x : AddCircle T) :
    lacunaryCosineAlpha T N x = ∑ k ∈ Finset.Icc 2 (N + 1),
      (2 : ℝ) ^ (-(k : ℝ) / 2) * SmoothMap.cosChar T ((2 : ℤ) ^ k) x := by
  simp [lacunaryCosineAlpha]

/-- Second family of lacunary cosine polynomials $\beta_N(x) = \sum_{k=2}^{N+1}
\frac{2^{k/2}}{\sqrt{N}} \cos(2\pi (2^k + 1) x / T)$, bounded uniformly in
$\dot{H}^{-1/2}_0(\mathbb{T}_T, \mathbb{R})$. -/
def lacunaryCosineBeta (T : ℝ) (N : ℕ) : SmoothMap T ℝ :=
  ∑ k ∈ Finset.Icc 2 (N + 1),
    ((2 : ℝ) ^ ((k : ℝ) / 2) / Real.sqrt N) • SmoothMap.cosChar T ((2 : ℤ) ^ k + 1)

theorem lacunaryCosineBeta_def (T : ℝ) (N : ℕ) :
    lacunaryCosineBeta T N = ∑ k ∈ Finset.Icc 2 (N + 1),
      ((2 : ℝ) ^ ((k : ℝ) / 2) / Real.sqrt N) • SmoothMap.cosChar T ((2 : ℤ) ^ k + 1) := by rfl

@[simp] theorem lacunaryCosineBeta_apply (T : ℝ) (N : ℕ) (x : AddCircle T) :
    lacunaryCosineBeta T N x = ∑ k ∈ Finset.Icc 2 (N + 1),
      ((2 : ℝ) ^ ((k : ℝ) / 2) / Real.sqrt N) *
        SmoothMap.cosChar T ((2 : ℤ) ^ k + 1) x := by
  simp [lacunaryCosineBeta]

private theorem lacunaryCosineAlpha_coe (T : ℝ) (N : ℕ) (x : ℝ) :
    lacunaryCosineAlpha T N (x : AddCircle T) = ∑ k ∈ Finset.Icc 2 (N + 1),
      (2 : ℝ) ^ (-(k : ℝ) / 2) * Real.cos (2 * Real.pi * ((2 : ℤ) ^ k : ℤ) * x / T) := by
  simp only [lacunaryCosineAlpha, smoothMap_finset_sum_apply_hm, IsSMulApply.smul_apply,
    smul_eq_mul, SmoothMap.cosChar_coe]

private theorem cosChar_sum_integral_eq_zero {T : ℝ} [Fact (0 < T)] {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (m : ι → ℤ) (hm : ∀ i ∈ s, m i ≠ 0) :
    ∫ x, (∑ i ∈ s, c i • SmoothMap.cosChar T (m i)) x ∂haarAddCircle = 0 := by
  have heq : (fun x ↦ (∑ i ∈ s, c i • SmoothMap.cosChar T (m i)) x) =
      fun x ↦ ∑ i ∈ s, (c i • SmoothMap.cosChar T (m i)) x :=
    funext fun x ↦ smoothMap_finset_sum_apply_hm s _ x
  rw [heq, integral_finsetSum _ fun i _ ↦ (c i • SmoothMap.cosChar T (m i)).integrable]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  change ∫ x, c i • SmoothMap.cosChar T (m i) x ∂haarAddCircle = 0
  rw [integral_smul, integral_cosChar_eq_zero (hm i hi), smul_zero]

theorem lacunaryCosineAlpha_integral_eq_zero (T : ℝ) [Fact (0 < T)] (N : ℕ) :
    ∫ x, lacunaryCosineAlpha T N x ∂haarAddCircle = 0 :=
  cosChar_sum_integral_eq_zero _ _ _ fun k _ ↦ pow_ne_zero k (by norm_num)

theorem lacunaryCosineBeta_integral_eq_zero (T : ℝ) [Fact (0 < T)] (N : ℕ) :
    ∫ x, lacunaryCosineBeta T N x ∂haarAddCircle = 0 :=
  cosChar_sum_integral_eq_zero _ _ _ fun k _ ↦ (add_pos (pow_pos (by norm_num) k) one_pos).ne'

private theorem two_rpow_neg_half_eq (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ) / 2) = (Real.sqrt 2)⁻¹ ^ k := by
  rw [show -(k : ℝ) / 2 = (-1 / 2 : ℝ) * (k : ℝ) by ring, Real.rpow_mul (by norm_num),
    Real.rpow_natCast, show (2 : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]]

private theorem sqrt_two_pow_eq (k : ℕ) : (Real.sqrt 2) ^ k = Real.sqrt ((2 : ℝ) ^ k) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num),
    mul_comm (1 / 2 : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow]

theorem exists_lacunaryCosineAlpha_circleHolderNorm_half_le (T : ℝ) [hT : Fact (0 < T)] :
    ∃ Cα > 0, ∀ N : ℕ, circleHolderNorm T (1 / 2) (lacunaryCosineAlpha T N) ≤ Cα := by
  have hTpos : 0 < T := hT.out
  let q : ℝ := (Real.sqrt 2)⁻¹
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := inv_lt_one_of_one_lt₀ hsqrt2_gt1
  have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt1
  let C0 : ℝ := 1 / (1 - q)
  let C1 : ℝ := 2 * Real.pi / T * Real.sqrt (2 * T) / (Real.sqrt 2 - 1) +
    2 / (1 - q) * Real.sqrt T⁻¹
  have hgeom_q : ∀ M : ℕ, ∑ j ∈ Finset.range M, q ^ j ≤ 1 / (1 - q) := fun M ↦ by
    rw [geom_sum_eq hq_lt1.ne M, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq_pos.le M)) h1mq.le
  refine ⟨C0 + C1, add_pos (by positivity) (by positivity), fun N ↦ ?_⟩
  rw [circleHolderNorm_def, Nat.floor_eq_zero.mpr (by norm_num : (1 / 2 : ℝ) < 1), zero_add,
    Finset.range_one, Finset.sum_singleton, ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)),
    _root_.iteratedDeriv_zero, Nat.cast_zero, sub_zero]
  have hsup0 : sSup (range fun x : ℝ ↦ ‖lacunaryCosineAlpha T N (x : AddCircle T)‖) ≤ C0 := by
    refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_; rintro _ ⟨x, rfl⟩; dsimp only
    rw [lacunaryCosineAlpha_coe, Real.norm_eq_abs]
    calc |∑ k ∈ Finset.Icc 2 (N + 1),
          (2 : ℝ) ^ (-(k : ℝ) / 2) * Real.cos (2 * Real.pi * ((2 : ℤ) ^ k : ℤ) * x / T)|
        ≤ ∑ k ∈ Finset.Icc 2 (N + 1), q ^ k := (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, two_rpow_neg_half_eq, abs_of_nonneg (pow_nonneg hq_pos.le k)]
            exact mul_le_of_le_one_right (pow_nonneg hq_pos.le k) (Real.abs_cos_le_one _)
      _ ≤ ∑ k ∈ Finset.range (N + 2), q ^ k := Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
          fun _ _ _ ↦ pow_nonneg hq_pos.le _
      _ ≤ C0 := hgeom_q (N + 2)
  have hsemi : circleHolderSeminorm (1 / 2)
      (fun y : ℝ ↦ lacunaryCosineAlpha T N (y : AddCircle T)) ≤ C1 := by
    rw [circleHolderSeminorm_def]
    refine csSup_le ⟨_, 1, 0, one_ne_zero, rfl⟩ ?_; rintro _ ⟨x, y, hxy, rfl⟩
    set d : ℝ := |x - y|; have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hxy)
    classical
    let K : ℕ := Nat.find (pow_unbounded_of_one_lt (T / d) one_lt_two)
    have hK_gt := Nat.find_spec (pow_unbounded_of_one_lt (T / d) one_lt_two)
    have hK_min : ∀ k < K, (2 : ℝ) ^ k ≤ T / d := fun k hk ↦
      le_of_not_gt (Nat.find_min (pow_unbounded_of_one_lt (T / d) one_lt_two) hk)
    let ccos (k : ℕ) (z : ℝ) : ℝ := Real.cos (2 * Real.pi * ((2 : ℤ) ^ k : ℤ) * z / T)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hd _)]
    have hdiff_sum :
        ‖lacunaryCosineAlpha T N (x : AddCircle T) - lacunaryCosineAlpha T N (y : AddCircle T)‖ ≤
          (∑ k ∈ (Finset.Icc 2 (N + 1)).filter (· < K), q ^ k * |ccos k x - ccos k y|) +
            ∑ k ∈ (Finset.Icc 2 (N + 1)).filter (fun k ↦ ¬ k < K),
              q ^ k * |ccos k x - ccos k y| := by
      rw [lacunaryCosineAlpha_coe, lacunaryCosineAlpha_coe, ← Finset.sum_sub_distrib,
        Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 (N + 1)) (· < K)]
      refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun k _ ↦ ?_)
      all_goals
        rw [← mul_sub, abs_mul, two_rpow_neg_half_eq, abs_of_nonneg (pow_nonneg hq_pos.le k)]
    have hlo_sum : (∑ k ∈ (Finset.Icc 2 (N + 1)).filter (· < K), q ^ k * |ccos k x - ccos k y|) ≤
        (2 * Real.pi / T * Real.sqrt (2 * T) / (Real.sqrt 2 - 1)) * d ^ (1 / 2 : ℝ) := by
      have h1 : (∑ k ∈ (Finset.Icc 2 (N + 1)).filter (· < K), q ^ k * |ccos k x - ccos k y|) ≤
          (2 * Real.pi / T * d) * ∑ k ∈ Finset.range K, (Real.sqrt 2) ^ k := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2) fun _ _ _ ↦ by positivity)
        have hcos := Real.abs_cos_sub_cos_le
          (2 * Real.pi * ((2 : ℤ) ^ k : ℤ) * x / T) (2 * Real.pi * ((2 : ℤ) ^ k : ℤ) * y / T)
        have harg : |2 * Real.pi * ((2 : ℤ) ^ k : ℤ) * x / T -
            2 * Real.pi * ((2 : ℤ) ^ k : ℤ) * y / T| = 2 * Real.pi / T * (2 : ℝ) ^ k * d := by
          rw [show 2 * Real.pi * ((2 : ℤ) ^ k : ℤ) * x / T -
              2 * Real.pi * ((2 : ℤ) ^ k : ℤ) * y / T =
              (2 * Real.pi / T * (2 : ℝ) ^ k) * (x - y) by push_cast; ring,
            abs_mul, abs_of_nonneg (by positivity)]
        have h2sq : q * (2 : ℝ) = Real.sqrt 2 := by
          dsimp only [q]
          rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num)),
            Real.mul_self_sqrt (by norm_num)]
        exact (mul_le_mul_of_nonneg_left (hcos.trans_eq harg) (pow_nonneg hq_pos.le k)).trans_eq
          (by rw [← (by rw [← mul_pow]; exact congrArg (· ^ k) h2sq :
            q ^ k * (2 : ℝ) ^ k = (Real.sqrt 2) ^ k)]; ring)
      refine h1.trans ?_
      match hK : K with
      | 0 => simp only [Finset.range_zero, Finset.sum_empty, mul_zero]; positivity
      | m + 1 =>
        have h2m_le : (2 : ℝ) ^ (m + 1) * d ≤ 2 * T := by
          have hm_le := (le_div_iff₀ hd).mp (hK_min m (by omega)); rw [pow_succ']; linarith
        have hgeom : (∑ k ∈ Finset.range (m + 1), (Real.sqrt 2) ^ k) ≤
            (Real.sqrt 2) ^ (m + 1) / (Real.sqrt 2 - 1) := by
          rw [geom_sum_eq hsqrt2_gt1.ne']
          exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one)
            (sub_nonneg.mpr hsqrt2_gt1.le)
        have hrt : (Real.sqrt 2) ^ (m + 1) * d ≤ Real.sqrt (2 * T) * d ^ (1 / 2 : ℝ) :=
          (show (Real.sqrt 2) ^ (m + 1) * d = Real.sqrt ((2 : ℝ) ^ (m + 1) * d) * Real.sqrt d by
            rw [sqrt_two_pow_eq, Real.sqrt_mul (by positivity), mul_assoc, Real.mul_self_sqrt hd.le]
          ).trans_le <| (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2m_le)
            (Real.sqrt_nonneg _)).trans_eq (by rw [Real.sqrt_eq_rpow d])
        calc (2 * Real.pi / T * d) * ∑ k ∈ Finset.range (m + 1), (Real.sqrt 2) ^ k
            ≤ (2 * Real.pi / T * d) * ((Real.sqrt 2) ^ (m + 1) / (Real.sqrt 2 - 1)) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ ≤ 2 * Real.pi / T * (Real.sqrt (2 * T) * d ^ (1 / 2 : ℝ)) / (Real.sqrt 2 - 1) := by
              rw [show (2 * Real.pi / T * d) * ((Real.sqrt 2) ^ (m + 1) / (Real.sqrt 2 - 1)) =
                2 * Real.pi / T * ((Real.sqrt 2) ^ (m + 1) * d) / (Real.sqrt 2 - 1) by ring]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrt (by positivity))
                (sub_nonneg.mpr hsqrt2_gt1.le)
          _ = _ := by ring
    have hhi_sum : (∑ k ∈ (Finset.Icc 2 (N + 1)).filter (fun k ↦ ¬ k < K),
          q ^ k * |ccos k x - ccos k y|) ≤ (2 / (1 - q) * Real.sqrt T⁻¹) * d ^ (1 / 2 : ℝ) := by
      have h1 : (∑ k ∈ (Finset.Icc 2 (N + 1)).filter (fun k ↦ ¬ k < K),
            q ^ k * |ccos k x - ccos k y|) ≤ 2 * q ^ K * ∑ j ∈ Finset.range (N + 2), q ^ j := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum (g := fun k ↦ 2 * q ^ k) fun k _ ↦ ?_).trans ?_
        · exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ((add_le_add
            (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans_eq (by norm_num)))
            (pow_nonneg hq_pos.le k)).trans_eq (mul_comm _ 2)
        · have himg : ∑ j ∈ Finset.range (N + 2), 2 * q ^ K * q ^ j =
              ∑ k ∈ (Finset.range (N + 2)).image (K + ·), 2 * q ^ k := by
            rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, ← pow_add]
          rw [himg]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ by positivity
          simp only [Finset.mem_filter, Finset.mem_Icc, not_lt] at hk
          exact Finset.mem_image.mpr ⟨k - K, Finset.mem_range.mpr (by omega), by omega⟩
      have hqK : q ^ K ≤ Real.sqrt T⁻¹ * d ^ (1 / 2 : ℝ) := by
        calc q ^ K = (Real.sqrt ((2 : ℝ) ^ K))⁻¹ := by
              rw [← sqrt_two_pow_eq]; exact inv_pow (Real.sqrt 2) K
          _ ≤ (Real.sqrt (T / d))⁻¹ :=
              (inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity))
                (Real.sqrt_pos.mpr (by positivity))).mpr (Real.sqrt_le_sqrt hK_gt.le)
          _ = Real.sqrt T⁻¹ * d ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_inv, inv_div, div_eq_mul_inv, mul_comm d T⁻¹,
                Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow d]
      exact (h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hqK zero_le_two) (hgeom_q (N + 2))
        (by positivity) (by positivity))).trans_eq (by ring)
    exact hdiff_sum.trans ((add_le_add hlo_sum hhi_sum).trans_eq (by dsimp only [C1]; ring))
  exact add_le_add hsup0 hsemi

private theorem distribFourierCoeffRCLike_cosChar_real {T : ℝ} [Fact (0 < T)] (m ξ : ℤ) :
    distribFourierCoeffRCLike (ofSmoothMap (SmoothMap.cosChar T m)) ξ =
      (if ξ = m then (1 / 2 : ℂ) else 0) + (if ξ = -m then (1 / 2 : ℂ) else 0) := by
  have hcos : (fun x : AddCircle T ↦ RCLike.map ℝ ℂ (SmoothMap.cosChar T m x)) =
      fun x ↦ (1 / 2 : ℂ) * fourier m x + (1 / 2 : ℂ) * fourier (-m) x := funext fun x ↦ by
    have hp := congr_arg (· x) (SmoothMap.ofReal_cosChar_add_I_sinChar T m)
    have hm := congr_arg (· x) (SmoothMap.ofReal_cosChar_sub_I_sinChar T m)
    simp only [IsAddApply.add_apply, IsSubApply.sub_apply, IsSMulApply.smul_apply,
      SmoothMap.ofReal_apply, smul_eq_mul, SmoothMap.fourierChar_apply] at hp hm
    rw [rclikeMap_real_hm]; linear_combination (1 / 2 : ℂ) * (hp + hm)
  have hi : ∀ n : ℤ,
      Integrable (fun x : AddCircle T ↦ fourier (-ξ) x • ((1 / 2 : ℂ) * fourier n x))
        haarAddCircle := fun n ↦
    (integrable_complex_of_continuous (continuous_const.mul (fourier n).continuous)).fourier_smul
      (-ξ)
  rw [distribFourierCoeffRCLike_ofSmoothMap, hcos, fourierCoeff]
  simp_rw [smul_add, integral_add (hi m) (hi (-m)), smul_eq_mul,
    show ∀ n : ℤ, (fun x : AddCircle T ↦ fourier (-ξ) x * ((1 / 2 : ℂ) * fourier n x)) =
      fun x ↦ (1 / 2 : ℂ) * (fourier (-ξ) x • fourier n x) from
      fun _ ↦ funext fun _ ↦ by simp [smul_eq_mul]; ring, integral_const_mul]
  change (1 / 2 : ℂ) * fourierCoeff (fourier m) ξ + (1 / 2 : ℂ) * fourierCoeff (fourier (-m)) ξ = _
  rw [congr_fun (fourierCoeff_fourier (T := T) m) ξ,
    congr_fun (fourierCoeff_fourier (T := T) (-m)) ξ]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]

private theorem distribFourierCoeffRCLike_lacunaryCosineBeta {T : ℝ} [Fact (0 < T)] (N : ℕ)
    (ξ : ℤ) :
    distribFourierCoeffRCLike (ofSmoothMap (lacunaryCosineBeta T N)) ξ =
      ∑ k ∈ Finset.Icc 2 (N + 1), (((2 : ℝ) ^ ((k : ℝ) / 2) / Real.sqrt N : ℝ) : ℂ) *
        ((if ξ = (2 : ℤ) ^ k + 1 then (1 / 2 : ℂ) else 0) +
          (if ξ = -((2 : ℤ) ^ k + 1) then (1 / 2 : ℂ) else 0)) := by
  rw [lacunaryCosineBeta, distribFourierCoeffRCLike_ofSmoothMap_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [distribFourierCoeffRCLike_ofSmoothMap_real_smul, distribFourierCoeffRCLike_cosChar_real]

theorem lacunaryCosineBeta_homogeneousSobolevNorm_neg_half_le (T : ℝ) [Fact (0 < T)] {N : ℕ}
    (hN : 1 ≤ N) :
    homogeneousSobolevNorm (-1 / 2) (ofSmoothMap (lacunaryCosineBeta T N)) ≤ 1 := by
  let S := Finset.Icc 2 (N + 1)
  let Fp := S.image fun k ↦ ((2 : ℤ) ^ k + 1 : ℤ)
  let Fn := S.image fun k ↦ -((2 : ℤ) ^ k + 1 : ℤ)
  let term : ℤ → ℝ := fun ξ ↦ (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (2 * (-1 / 2 : ℝ))) *
    ‖distribFourierCoeffRCLike (ofSmoothMap (lacunaryCosineBeta T N)) ξ‖ ^ 2
  have hpow_inj : Function.Injective (fun k : ℕ ↦ ((2 : ℤ) ^ k + 1 : ℤ)) := fun a b h ↦
    Nat.pow_right_injective (by norm_num : 1 < 2) (by exact_mod_cast (by linarith :
      (2 : ℤ) ^ a = (2 : ℤ) ^ b))
  have hdisj : Disjoint Fp Fn := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
    have ha : (0 : ℤ) < (2 : ℤ) ^ a := pow_pos (by norm_num) a
    have hb0 : (0 : ℤ) < (2 : ℤ) ^ b := pow_pos (by norm_num) b; linarith
  have hsupp : ∀ ξ : ℤ, ξ ∉ Fp ∪ Fn → term ξ = 0 := fun ξ hξ ↦ by
    dsimp only [term]; rw [distribFourierCoeffRCLike_lacunaryCosineBeta]
    rw [Finset.sum_eq_zero fun k hk ↦ by
      have hp : ξ ≠ (2 : ℤ) ^ k + 1 := fun h ↦
        hξ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk, h.symm⟩))
      have hn : ξ ≠ -((2 : ℤ) ^ k + 1) := fun h ↦
        hξ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hk, h.symm⟩))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn, add_zero, mul_zero], norm_zero, sq, mul_zero,
      mul_zero]
  have hterm_pos : ∀ k ∈ S, term ((2 : ℤ) ^ k + 1) ≤ 1 / (4 * (N : ℝ)) := fun k hk ↦ by
    dsimp only [term]; rw [distribFourierCoeffRCLike_lacunaryCosineBeta]
    have hpos_z : (0 : ℤ) < (2 : ℤ) ^ k := pow_pos (by norm_num) k
    have hne : ((2 : ℤ) ^ k + 1 : ℤ) ≠ 0 := by linarith
    have hsum_eq : (∑ j ∈ S, (((2 : ℝ) ^ ((j : ℝ) / 2) / Real.sqrt N : ℝ) : ℂ) *
          ((if ((2 : ℤ) ^ k + 1 : ℤ) = (2 : ℤ) ^ j + 1 then (1 / 2 : ℂ) else 0) +
            (if ((2 : ℤ) ^ k + 1 : ℤ) = -((2 : ℤ) ^ j + 1) then (1 / 2 : ℂ) else 0))) =
        ((((2 : ℝ) ^ ((k : ℝ) / 2) / Real.sqrt N / 2 : ℝ) : ℂ)) := by
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by
        have h1 : ((2 : ℤ) ^ k + 1 : ℤ) ≠ (2 : ℤ) ^ j + 1 := fun h ↦ hj (hpow_inj h).symm
        have h2 : ((2 : ℤ) ^ k + 1 : ℤ) ≠ -((2 : ℤ) ^ j + 1) := by
          have hb : (0 : ℤ) < (2 : ℤ) ^ j := pow_pos (by norm_num) j; intro h; linarith
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2, add_zero, mul_zero]) (fun h ↦ absurd hk h),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by intro h; linarith), add_zero]
      push_cast; ring
    have hpos_val : (0 : ℝ) < ((2 : ℤ) ^ k + 1 : ℤ) := by
      exact_mod_cast (by linarith : (0 : ℤ) < (2 : ℤ) ^ k + 1)
    rw [hsum_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hne, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, show (2 * (-1 / 2 : ℝ) : ℝ) = -1 by ring, Real.rpow_neg_one, abs_of_pos hpos_val,
      div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      show ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ k by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
          show (k : ℝ) / 2 * ((2 : ℕ) : ℝ) = k by push_cast; ring, Real.rpow_natCast]]
    have hrat : ((2 : ℝ) ^ k + 1)⁻¹ * ((2 : ℝ) ^ k / N / 2 ^ 2) =
        ((2 : ℝ) ^ k / ((2 : ℝ) ^ k + 1)) * (1 / (4 * (N : ℝ))) := by ring
    push_cast; rw [hrat]
    have hpow1_pos : (0 : ℝ) < (2 : ℝ) ^ k + 1 := by positivity
    exact (mul_le_mul_of_nonneg_right ((div_le_one hpow1_pos).mpr (by linarith))
      (by positivity)).trans_eq (one_mul _)
  have hterm_neg : ∀ k ∈ S, term (-((2 : ℤ) ^ k + 1)) ≤ 1 / (4 * (N : ℝ)) := fun k hk ↦ by
    have hconj := distribFourierCoeffRCLike_neg_of_I_eq_zero (T := T) (𝕜 := ℝ) rfl
      (ofSmoothMap (lacunaryCosineBeta T N)) ((2 : ℤ) ^ k + 1)
    have heq : term (-((2 : ℤ) ^ k + 1)) = term ((2 : ℤ) ^ k + 1) := by
      dsimp only [term]
      have h1 : ((-((2 : ℤ) ^ k + 1 : ℤ) : ℤ) = 0) ↔ ((2 : ℤ) ^ k + 1 : ℤ) = 0 := neg_eq_zero
      rw [hconj, RCLike.norm_conj, Int.cast_neg, abs_neg]; simp only [h1]
    exact heq.le.trans (hterm_pos k hk)
  rw [homogeneousSobolevNorm_def, homogeneousSobolevSqNorm_def]
  change Real.sqrt (∑' ξ : ℤ, term ξ) ≤ 1
  rw [tsum_eq_sum hsupp, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hpow_inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ hpow_inj (neg_inj.mp h))]
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hsq_le : ∑ k ∈ S, term ((2 : ℤ) ^ k + 1) + ∑ k ∈ S, term (-((2 : ℤ) ^ k + 1)) ≤ 1 := by
    refine (add_le_add (Finset.sum_le_sum hterm_pos) (Finset.sum_le_sum hterm_neg)).trans ?_
    rw [Finset.sum_const, show S.card = N by simp [S, Nat.card_Icc], nsmul_eq_mul]
    linarith [show (N : ℝ) * (1 / (4 * (N : ℝ))) + (N : ℝ) * (1 / (4 * (N : ℝ))) = 1 / 2 by
      field_simp [hNne]; ring]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq Real.sqrt_one

private theorem cosChar_mul_cosChar (T : ℝ) (p q : ℤ) :
    SmoothMap.cosChar T p * SmoothMap.cosChar T q =
      (1 / 2 : ℝ) • SmoothMap.cosChar T (p + q) + (1 / 2 : ℝ) • SmoothMap.cosChar T (p - q) := by
  refine SmoothMap.ext_coe fun x ↦ ?_
  simp only [SmoothMap.mul_apply, IsAddApply.add_apply, IsSMulApply.smul_apply,
    SmoothMap.cosChar_coe, smul_eq_mul, Int.cast_add, Int.cast_sub]
  rw [show 2 * Real.pi * ((p : ℝ) + q) * x / T = 2 * Real.pi * p * x / T + 2 * Real.pi * q * x / T
      by ring,
    show 2 * Real.pi * ((p : ℝ) - q) * x / T = 2 * Real.pi * p * x / T - 2 * Real.pi * q * x / T
      by ring, Real.cos_add, Real.cos_sub]; ring

theorem lacunaryCosine_mul_homogeneousSobolevNorm_neg_half_ge (T : ℝ) [Fact (0 < T)] {N : ℕ}
    (hN : 1 ≤ N) :
    Real.sqrt N / 4 ≤
      homogeneousSobolevNorm (-1 / 2)
        (ofSmoothMap (lacunaryCosineAlpha T N * lacunaryCosineBeta T N)) := by
  have h1 : ‖distribFourierCoeffRCLike
      (ofSmoothMap (lacunaryCosineAlpha T N * lacunaryCosineBeta T N)) 1‖ ^ 2 ≤
      homogeneousSobolevSqNorm (-1 / 2 : ℝ)
        (ofSmoothMap (lacunaryCosineAlpha T N * lacunaryCosineBeta T N)) := by
    calc ‖distribFourierCoeffRCLike
          (ofSmoothMap (lacunaryCosineAlpha T N * lacunaryCosineBeta T N)) 1‖ ^ 2
        = (if (1 : ℤ) = 0 then (0 : ℝ) else |((1 : ℤ) : ℝ)| ^ (2 * (-1 / 2 : ℝ))) *
            ‖distribFourierCoeffRCLike
              (ofSmoothMap (lacunaryCosineAlpha T N * lacunaryCosineBeta T N)) 1‖ ^ 2 := by
          simp
      _ ≤ homogeneousSobolevSqNorm (-1 / 2 : ℝ)
            (ofSmoothMap (lacunaryCosineAlpha T N * lacunaryCosineBeta T N)) := by
          rw [homogeneousSobolevSqNorm_def]
          exact ((memHomogeneousSobolev_iff (-1 / 2) _).mp
            ((lacunaryCosineAlpha T N * lacunaryCosineBeta T N).memHomogeneousSobolev
              (-1 / 2))).le_tsum 1 fun _ _ ↦ by split_ifs <;> positivity
  have hge : ‖distribFourierCoeffRCLike
      (ofSmoothMap (lacunaryCosineAlpha T N * lacunaryCosineBeta T N)) 1‖ ≤
      homogeneousSobolevNorm (-1 / 2)
        (ofSmoothMap (lacunaryCosineAlpha T N * lacunaryCosineBeta T N)) := by
    rw [homogeneousSobolevNorm_def, ← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt h1
  refine le_trans ?_ hge
  let S := Finset.Icc 2 (N + 1)
  let a : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℝ) / 2)
  let b : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ ((j : ℝ) / 2) / Real.sqrt N
  have hprod : lacunaryCosineAlpha T N * lacunaryCosineBeta T N =
      ∑ k ∈ S, ∑ j ∈ S, ((a k * b j / 2 : ℝ) •
        SmoothMap.cosChar T ((2 : ℤ) ^ k + ((2 : ℤ) ^ j + 1)) +
        (a k * b j / 2 : ℝ) • SmoothMap.cosChar T ((2 : ℤ) ^ k - ((2 : ℤ) ^ j + 1))) := by
    refine SmoothMap.ext_coe fun x ↦ ?_
    simp only [SmoothMap.mul_apply, lacunaryCosineAlpha, lacunaryCosineBeta,
      smoothMap_finset_sum_apply_hm, IsAddApply.add_apply, IsSMulApply.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc := congr_arg (· x) (cosChar_mul_cosChar T ((2 : ℤ) ^ k) ((2 : ℤ) ^ j + 1))
    simp only [SmoothMap.mul_apply, IsAddApply.add_apply, IsSMulApply.smul_apply, smul_eq_mul] at hc
    dsimp only [a, b]
    linear_combination (2 : ℝ) ^ (-(k : ℝ) / 2) * ((2 : ℝ) ^ ((j : ℝ) / 2) / Real.sqrt N) * hc
  have hmode : ∀ k j : ℕ, 2 ≤ k → 2 ≤ j →
      distribFourierCoeffRCLike (ofSmoothMap
        (SmoothMap.cosChar T ((2 : ℤ) ^ k + ((2 : ℤ) ^ j + 1)))) 1 +
      distribFourierCoeffRCLike (ofSmoothMap
        (SmoothMap.cosChar T ((2 : ℤ) ^ k - ((2 : ℤ) ^ j + 1)))) 1 =
        if j = k then (1 / 2 : ℂ) else 0 := fun k j hk hj ↦ by
    rw [distribFourierCoeffRCLike_cosChar_real, distribFourierCoeffRCLike_cosChar_real]
    have hk4 : (2 : ℤ) ^ k = 4 * (2 : ℤ) ^ (k - 2) := by
      have : k = 2 + (k - 2) := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    have hj4 : (2 : ℤ) ^ j = 4 * (2 : ℤ) ^ (j - 2) := by
      have : j = 2 + (j - 2) := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    have hk_pos : (0 : ℤ) < (2 : ℤ) ^ (k - 2) := pow_pos (by norm_num) _
    have hj_pos : (0 : ℤ) < (2 : ℤ) ^ (j - 2) := pow_pos (by norm_num) _
    rw [hk4, hj4]
    have hiff : ((1 : ℤ) = -(4 * (2 : ℤ) ^ (k - 2) - (4 * (2 : ℤ) ^ (j - 2) + 1))) ↔ j = k :=
      ⟨fun h ↦ Nat.pow_right_injective (by norm_num : 1 < 2)
        (by exact_mod_cast (by linarith [hk4, hj4] : (2 : ℤ) ^ j = (2 : ℤ) ^ k)),
       by rintro rfl; omega⟩
    have h1 : (1 : ℤ) ≠ 4 * (2 : ℤ) ^ (k - 2) + (4 * (2 : ℤ) ^ (j - 2) + 1) := by linarith
    have h2 : (1 : ℤ) ≠ -(4 * (2 : ℤ) ^ (k - 2) + (4 * (2 : ℤ) ^ (j - 2) + 1)) := by linarith
    have h3 : (1 : ℤ) ≠ 4 * (2 : ℤ) ^ (k - 2) - (4 * (2 : ℤ) ^ (j - 2) + 1) := by omega
    simp only [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      ite_eq_right_iff.mpr fun h ↦ absurd h h2,
      ite_eq_right_iff.mpr fun h ↦ absurd h h3, hiff]
    split_ifs <;> norm_num
  have hfc_prod : distribFourierCoeffRCLike
      (ofSmoothMap (lacunaryCosineAlpha T N * lacunaryCosineBeta T N)) 1 =
      ((Real.sqrt N / 4 : ℝ) : ℂ) := by
    rw [hprod, distribFourierCoeffRCLike_ofSmoothMap_sum]
    have hrow : ∀ k ∈ S,
        distribFourierCoeffRCLike (ofSmoothMap (∑ j ∈ S, ((a k * b j / 2 : ℝ) •
          SmoothMap.cosChar T ((2 : ℤ) ^ k + ((2 : ℤ) ^ j + 1)) +
          (a k * b j / 2 : ℝ) • SmoothMap.cosChar T ((2 : ℤ) ^ k - ((2 : ℤ) ^ j + 1))))) 1 =
          ((1 / (4 * Real.sqrt N) : ℝ) : ℂ) := fun k hk ↦ by
      rw [distribFourierCoeffRCLike_ofSmoothMap_sum]
      have hterm : ∀ j ∈ S,
          distribFourierCoeffRCLike (ofSmoothMap ((a k * b j / 2 : ℝ) •
            SmoothMap.cosChar T ((2 : ℤ) ^ k + ((2 : ℤ) ^ j + 1)) +
            (a k * b j / 2 : ℝ) • SmoothMap.cosChar T ((2 : ℤ) ^ k - ((2 : ℤ) ^ j + 1)))) 1 =
            if j = k then ((a k * b k / 4 : ℝ) : ℂ) else 0 := fun j hj ↦ by
        rw [ofSmoothMap_add, distribFourierCoeffRCLike_add,
          distribFourierCoeffRCLike_ofSmoothMap_real_smul,
          distribFourierCoeffRCLike_ofSmoothMap_real_smul, ← mul_add,
          hmode k j (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hj).1]
        split_ifs with hjk
        · subst hjk; push_cast; ring
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S k,
        ite_eq_left_iff.mpr fun h ↦ absurd hk h, show a k * b k = 1 / Real.sqrt N by
          dsimp only [a, b]; rw [← mul_div_assoc, ← Real.rpow_add (by norm_num),
            show -(k : ℝ) / 2 + (k : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_div]]
      push_cast; ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, show S.card = N by simp [S, Nat.card_Icc],
      nsmul_eq_mul]
    have hNne : (Real.sqrt N : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'
    have hsq : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
    push_cast; rw [← hsq]; field_simp [hNne]
  rw [hfc_prod, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Endpoint failure at $s = 1/2$**: there exists no constant `C : ℝ` bounding
`‖α * β‖_{\dot{H}^{-1/2}} ≤ C * ‖α‖_{C^{1/2}} * ‖β‖_{\dot{H}^{-1/2}}` uniformly over all
`α, β : SmoothMap T ℝ` with `∫ β = 0`. -/
theorem not_exists_circleHolderHalf_multiplier_bound (T : ℝ) [Fact (0 < T)] :
    ¬ ∃ C : ℝ, ∀ α β : SmoothMap T ℝ, ∫ x, β x ∂haarAddCircle = 0 →
      homogeneousSobolevNorm (-1 / 2) (ofSmoothMap (α * β)) ≤
        C * circleHolderNorm T (1 / 2) α *
          homogeneousSobolevNorm (-1 / 2) (ofSmoothMap β) := by
  rintro ⟨C, hC⟩
  obtain ⟨Cα, hCα, hα_bd⟩ := exists_lacunaryCosineAlpha_circleHolderNorm_half_le T
  obtain ⟨N, hN⟩ := exists_nat_ge (max (4 * max C 0 * Cα + 1) 1 ^ 2)
  have hN1 : 1 ≤ N := by exact_mod_cast (one_le_pow₀ (le_max_right _ _) :
    (1 : ℝ) ≤ max (4 * max C 0 * Cα + 1) 1 ^ 2).trans hN
  have hsqrt_ge : 4 * max C 0 * Cα + 1 ≤ Real.sqrt N :=
    (le_max_left _ 1).trans (Real.le_sqrt_of_sq_le hN)
  have h1 := hC (lacunaryCosineAlpha T N) (lacunaryCosineBeta T N)
    (lacunaryCosineBeta_integral_eq_zero T N)
  have hlo := lacunaryCosine_mul_homogeneousSobolevNorm_neg_half_ge T hN1
  have hβ := lacunaryCosineBeta_homogeneousSobolevNorm_neg_half_le T hN1
  have hC_pos : C * circleHolderNorm T (1 / 2) (lacunaryCosineAlpha T N) *
      homogeneousSobolevNorm (-1 / 2) (ofSmoothMap (lacunaryCosineBeta T N)) ≤
      max C 0 * Cα * 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left C 0) (hα_bd N)
      (circleHolderNorm_nonneg T (1 / 2) _) (le_max_right C 0))
      (homogeneousSobolevNorm_nonneg _ _)).trans
      (mul_le_mul_of_nonneg_left hβ (mul_nonneg (le_max_right C 0) hCα.le))
  linarith

end EndpointCounterexample

end AddCircle
end
