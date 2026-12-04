module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiVarStab

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stability of Dyadic Derivatives, Squared-Gradient Pullbacks, and Time Derivatives

Establishes uniform quantitative stability of `deriv (parisiDyadicBackward ...)`,
`parisiPullbackGradSq`, and `parisiDyadicDt` with respect to both:
1. Weight perturbation `t = (β p) ^ 2 ∈ [0, T]` (`abs_parisiDyadicDt_update_sub_le`), and
2. Parisi measure perturbation `ζ` in the weak-* topology via dyadic CDF $L^1$ distance
   (`exists_nhds_forall_dyadicCDFL1Dist_lt`, `parisiDyadicDt_weak_stability`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ParisiStabHelpers

/-- Uniform `L^1` dyadic CDF distance between two Parisi measures at mesh level `n`. -/
noncomputable def dyadicCDFL1Dist (ζ₁ ζ₂ : ParisiMeasure) (n : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ r ∈ Finset.range (2 ^ n),
    |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)|

lemma dyadicCDFL1Dist_def (ζ₁ ζ₂ : ParisiMeasure) (n : ℕ) :
    dyadicCDFL1Dist ζ₁ ζ₂ n =
      (1 / (2 : ℝ) ^ n) * ∑ r ∈ Finset.range (2 ^ n),
        |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| := rfl

@[simp] lemma dyadicCDFL1Dist_self (ζ : ParisiMeasure) (n : ℕ) :
    dyadicCDFL1Dist ζ ζ n = 0 := by
  simp [dyadicCDFL1Dist_def]

lemma dyadicCDFL1Dist_nonneg (ζ₁ ζ₂ : ParisiMeasure) (n : ℕ) :
    0 ≤ dyadicCDFL1Dist ζ₁ ζ₂ n :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

lemma dyadicCDFL1Dist_comm (ζ₁ ζ₂ : ParisiMeasure) (n : ℕ) :
    dyadicCDFL1Dist ζ₁ ζ₂ n = dyadicCDFL1Dist ζ₂ ζ₁ n := by
  simp only [dyadicCDFL1Dist_def, abs_sub_comm]

lemma dyadicCDFL1Dist_le_one (ζ₁ ζ₂ : ParisiMeasure) (n : ℕ) :
    dyadicCDFL1Dist ζ₁ ζ₂ n ≤ 1 := by
  dsimp only [dyadicCDFL1Dist]
  have hterm : ∀ r ∈ Finset.range (2 ^ n),
      |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
        parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| ≤ 1 :=
    fun r _ ↦ by
      rw [abs_le]
      constructor <;>
        linarith [parisiCDF_nonnegGen ζ₁ ((r : ℝ) / (2 : ℝ) ^ n),
          parisiCDF_le_oneGen ζ₁ ((r : ℝ) / (2 : ℝ) ^ n),
          parisiCDF_nonnegGen ζ₂ ((r : ℝ) / (2 : ℝ) ^ n),
          parisiCDF_le_oneGen ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)]
  calc (1 / (2 : ℝ) ^ n) * ∑ r ∈ Finset.range (2 ^ n),
        |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)|
      ≤ (1 / (2 : ℝ) ^ n) * ∑ _r ∈ Finset.range (2 ^ n), (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n : ℝ) := by simp
    _ = 1 := by rw [one_div_mul_cancel (by positivity)]

private noncomputable def stabCutoffUp (a b : ℝ) (_hab : a < b) :
    BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ max 0 (min 1 ((b - (x : ℝ)) / (b - a))),
      continuous_const.max (continuous_const.min
        ((continuous_const.sub continuous_subtype_val).div_const _))⟩

private lemma stabCutoffUp_bounds {a b : ℝ} (hab : a < b) (x : Set.Icc (0 : ℝ) 1) :
    0 ≤ stabCutoffUp a b hab x ∧ stabCutoffUp a b hab x ≤ 1 := by
  simp only [stabCutoffUp, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma parisiCDF_le_integral_stabCutoffUp (ζ : ParisiMeasure) {a b : ℝ} (hab : a < b) :
    parisiCDF ζ a ≤
      ∫ x : Set.Icc (0 : ℝ) 1, stabCutoffUp a b hab x
        ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) := by
  rw [parisiCDF_def]
  have hmeas : MeasurableSet {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ a} :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hind : ∫ x : Set.Icc (0 : ℝ) 1,
      ({u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ a}).indicator (fun _ ↦ (1 : ℝ)) x
      ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) =
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).real {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ a} := by
    rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  rw [← hind]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    ((stabCutoffUp a b hab).integrable (ζ : Measure (Set.Icc (0 : ℝ) 1)))
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : (x : ℝ) ≤ a
  · rw [Set.indicator_of_mem hx]
    simp only [stabCutoffUp, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
    have h1 : 1 ≤ (b - (x : ℝ)) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
    rw [min_eq_left h1, max_eq_right zero_le_one]
  · rw [Set.indicator_of_notMem hx]
    exact (stabCutoffUp_bounds hab x).1

private lemma integral_stabCutoffUp_le_parisiCDF (ζ : ParisiMeasure) {a b : ℝ} (hab : a < b) :
    (∫ x : Set.Icc (0 : ℝ) 1, stabCutoffUp a b hab x
        ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))) ≤
      parisiCDF ζ b := by
  rw [parisiCDF_def]
  have hmeas : MeasurableSet {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ b} :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hind : ∫ x : Set.Icc (0 : ℝ) 1,
      ({u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ b}).indicator (fun _ ↦ (1 : ℝ)) x
      ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) =
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).real {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ b} := by
    rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  rw [← hind]
  refine integral_mono ((stabCutoffUp a b hab).integrable (ζ : Measure (Set.Icc (0 : ℝ) 1)))
    ((integrable_const (1 : ℝ)).indicator hmeas) fun x ↦ ?_
  by_cases hx : (x : ℝ) ≤ b
  · rw [Set.indicator_of_mem hx]
    exact (stabCutoffUp_bounds hab x).2
  · rw [Set.indicator_of_notMem hx]
    simp only [stabCutoffUp, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
    have h0 : (b - (x : ℝ)) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
      (sub_pos.mpr hab).le
    rw [max_eq_left ((min_le_right _ _).trans h0)]

private noncomputable def stabExtCDF (ζ : ParisiMeasure) (n : ℕ) (k : ℤ) : ℝ :=
  if k < 0 then 0 else parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n)

private lemma stabExtCDF_nonneg (ζ : ParisiMeasure) (n : ℕ) (k : ℤ) :
    0 ≤ stabExtCDF ζ n k := by
  dsimp only [stabExtCDF]; split_ifs <;> [exact le_rfl; exact parisiCDF_nonnegGen ζ _]

private lemma stabExtCDF_le_one (ζ : ParisiMeasure) (n : ℕ) (k : ℤ) :
    stabExtCDF ζ n k ≤ 1 := by
  dsimp only [stabExtCDF]; split_ifs <;> [exact zero_le_one; exact parisiCDF_le_oneGen ζ _]

private lemma stabExtCDF_mono (ζ : ParisiMeasure) (n : ℕ) : Monotone (stabExtCDF ζ n) := by
  intro i j hij; dsimp only [stabExtCDF]; split_ifs with hi hj hj
  · exact le_rfl
  · exact parisiCDF_nonnegGen ζ _
  · omega
  · exact parisiCDF_monoGen ζ (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity))

private lemma stabExtCDF_of_nonneg (ζ : ParisiMeasure) (n k : ℕ) :
    stabExtCDF ζ n (k : ℤ) = parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n) := by simp [stabExtCDF]

private lemma sum_stabExtCDF_step_le (ζ : ParisiMeasure) (n d : ℕ) :
    (∑ r ∈ Finset.range (2 ^ n),
        (stabExtCDF ζ n ((r : ℤ) + d) - stabExtCDF ζ n ((r : ℤ) - 1))) ≤
      (d + 1 : ℝ) := by
  have hle : ∀ r ∈ Finset.range (2 ^ n),
      stabExtCDF ζ n ((r : ℤ) + d) - stabExtCDF ζ n ((r : ℤ) - 1) ≤
        ∑ j ∈ Finset.range (d + 1),
          (stabExtCDF ζ n ((r : ℤ) + j) - stabExtCDF ζ n ((r : ℤ) + j - 1)) := fun r _ ↦ by
    let F : ℕ → ℝ := fun j ↦ stabExtCDF ζ n ((r : ℤ) + (j : ℤ) - 1)
    have htel := Finset.sum_range_sub F (d + 1)
    have hcongr : ∑ j ∈ Finset.range (d + 1),
        (stabExtCDF ζ n ((r : ℤ) + j) - stabExtCDF ζ n ((r : ℤ) + j - 1)) =
        ∑ j ∈ Finset.range (d + 1), (F (j + 1) - F j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [F]; congr 2; push_cast; ring
    rw [hcongr, htel]
    dsimp only [F]
    have h1 : (r : ℤ) + ((d + 1 : ℕ) : ℤ) - 1 = (r : ℤ) + (d : ℤ) := by push_cast; ring
    have h2 : (r : ℤ) + ((0 : ℕ) : ℤ) - 1 = (r : ℤ) - 1 := by push_cast; ring
    rw [h1, h2]
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range (d + 1),
      (∑ r ∈ Finset.range (2 ^ n),
        (stabExtCDF ζ n ((r : ℤ) + j) - stabExtCDF ζ n ((r : ℤ) + j - 1))) ≤ 1 := by
    intro j _
    let G : ℕ → ℝ := fun r ↦ stabExtCDF ζ n ((r : ℤ) + (j : ℤ) - 1)
    have htel := Finset.sum_range_sub G (2 ^ n)
    have hcongr : ∑ r ∈ Finset.range (2 ^ n),
        (stabExtCDF ζ n ((r : ℤ) + j) - stabExtCDF ζ n ((r : ℤ) + j - 1)) =
        ∑ r ∈ Finset.range (2 ^ n), (G (r + 1) - G r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [G]; congr 2; push_cast; ring
    rw [hcongr, htel]
    dsimp only [G]
    linarith [stabExtCDF_le_one ζ n (((2 ^ n : ℕ) : ℤ) + (j : ℤ) - 1),
      stabExtCDF_nonneg ζ n (((0 : ℕ) : ℤ) + (j : ℤ) - 1)]
  exact (Finset.sum_le_sum hinner).trans_eq (by simp)

/-- Uniform-in-`n ≥ n₀` weak-* neighborhood bound on `dyadicCDFL1Dist`. -/
lemma exists_nhds_forall_dyadicCDFL1Dist_lt (ζ : ParisiMeasure) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S ∈ 𝓝 ζ, ∃ n₀ : ℕ,
      ∀ ζ' ∈ S, ∀ n ≥ n₀, dyadicCDFL1Dist ζ' ζ n < δ := by
  obtain ⟨n₀, hn₀⟩ :=
    exists_pow_lt_of_lt_one (div_pos (half_pos hδ) (by norm_num : (0 : ℝ) < 4))
      (by norm_num : (1 / 2 : ℝ) < 1)
  let δ₀ : ℝ := (1 : ℝ) / (2 : ℝ) ^ n₀
  have hδ₀pos : 0 < δ₀ := by positivity
  let η : ℝ := δ / 2
  have hηpos : 0 < η := half_pos hδ
  let φPlus (m : ℕ) : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
    stabCutoffUp (((m + 1 : ℕ) : ℝ) * δ₀) (((m + 2 : ℕ) : ℝ) * δ₀) (by
      have hlt : ((m + 1 : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_self _
      exact mul_lt_mul_of_pos_right hlt hδ₀pos)
  let φMinus (m : ℕ) : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
    stabCutoffUp (((m : ℝ) - 1) * δ₀) ((m : ℝ) * δ₀) (by
      have hlt : (m : ℝ) - 1 < (m : ℝ) := sub_lt_self _ zero_lt_one
      exact mul_lt_mul_of_pos_right hlt hδ₀pos)
  let S : Set ParisiMeasure :=
    ⋂ m ∈ Finset.range (2 ^ n₀),
      ({ζ' : ParisiMeasure |
        |(∫ u, φPlus m u ∂(ζ' : Measure _)) - ∫ u, φPlus m u ∂(ζ : Measure _)| < η} ∩
       {ζ' : ParisiMeasure |
        |(∫ u, φMinus m u ∂(ζ' : Measure _)) - ∫ u, φMinus m u ∂(ζ : Measure _)| < η})
  have hS_open : IsOpen S := by
    refine isOpen_biInter_finset fun m _ ↦ IsOpen.inter ?_ ?_
    · exact isOpen_lt ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (φPlus m)).sub continuous_const).abs continuous_const
    · exact isOpen_lt ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (φMinus m)).sub continuous_const).abs continuous_const
  have hζ_mem : ζ ∈ S := by
    simp only [S, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, sub_self, abs_zero]
    exact fun _ _ ↦ ⟨hηpos, hηpos⟩
  refine ⟨S, hS_open.mem_nhds hζ_mem, n₀, fun ζ' hmem n hn ↦ ?_⟩
  simp only [S, Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq] at hmem
  have hbound_coarse (m : ℕ) (hm : m < 2 ^ n₀) :
      parisiCDF ζ' (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n₀) ≤
          stabExtCDF ζ n₀ ((m : ℤ) + 2) + η ∧
        stabExtCDF ζ n₀ ((m : ℤ) - 1) - η ≤
          parisiCDF ζ' ((m : ℝ) / (2 : ℝ) ^ n₀) := by
    constructor
    · have hm1 : (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n₀) = ((m + 1 : ℕ) : ℝ) * δ₀ := by
        dsimp only [δ₀]; ring
      rw [hm1]
      have h1 := parisiCDF_le_integral_stabCutoffUp ζ' (a := ((m + 1 : ℕ) : ℝ) * δ₀)
        (b := ((m + 2 : ℕ) : ℝ) * δ₀) (by
          have hlt : ((m + 1 : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.lt_succ_self _
          exact mul_lt_mul_of_pos_right hlt hδ₀pos)
      have h2 : (∫ u, φPlus m u ∂(ζ' : Measure _)) <
          (∫ u, φPlus m u ∂(ζ : Measure _)) + η := by
        linarith [(abs_lt.mp (hmem m hm).1).2]
      have h3 := integral_stabCutoffUp_le_parisiCDF ζ (a := ((m + 1 : ℕ) : ℝ) * δ₀)
        (b := ((m + 2 : ℕ) : ℝ) * δ₀) (by
          have hlt : ((m + 1 : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.lt_succ_self _
          exact mul_lt_mul_of_pos_right hlt hδ₀pos)
      have h4 :
          parisiCDF ζ (((m + 2 : ℕ) : ℝ) * δ₀) = stabExtCDF ζ n₀ ((m : ℤ) + 2) := by
        rw [show (((m + 2 : ℕ) : ℝ) * δ₀) = ((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n₀ by
          dsimp only [δ₀]; ring]
        simpa [Nat.cast_add] using (stabExtCDF_of_nonneg ζ n₀ (m + 2)).symm
      linarith [h1, h2, h3, h4]
    · rcases m with _ | m
      · simp only [stabExtCDF, show ((0 : ℕ) : ℤ) - 1 < 0 by omega, ↓reduceIte]
        linarith [parisiCDF_nonnegGen ζ' ((0 : ℕ) / (2 : ℝ) ^ n₀)]
      · have hm1 : (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n₀) = ((m + 1 : ℕ) : ℝ) * δ₀ := by
          dsimp only [δ₀]; ring
        rw [hm1]
        have h1 := integral_stabCutoffUp_le_parisiCDF ζ' (a := (((m + 1 : ℕ) : ℝ) - 1) * δ₀)
          (b := ((m + 1 : ℕ) : ℝ) * δ₀) (by
            have hlt : ((m + 1 : ℕ) : ℝ) - 1 < ((m + 1 : ℕ) : ℝ) :=
              sub_lt_self _ zero_lt_one
            exact mul_lt_mul_of_pos_right hlt hδ₀pos)
        have h2 : (∫ u, φMinus (m + 1) u ∂(ζ : Measure _)) - η <
            ∫ u, φMinus (m + 1) u ∂(ζ' : Measure _) := by
          linarith [(abs_lt.mp (hmem (m + 1) hm).2).1]
        have h3 := parisiCDF_le_integral_stabCutoffUp ζ (a := (((m + 1 : ℕ) : ℝ) - 1) * δ₀)
          (b := ((m + 1 : ℕ) : ℝ) * δ₀) (by
            have hlt : ((m + 1 : ℕ) : ℝ) - 1 < ((m + 1 : ℕ) : ℝ) :=
              sub_lt_self _ zero_lt_one
            exact mul_lt_mul_of_pos_right hlt hδ₀pos)
        have h4 : parisiCDF ζ ((((m + 1 : ℕ) : ℝ) - 1) * δ₀) =
            stabExtCDF ζ n₀ (((m + 1 : ℕ) : ℤ) - 1) := by
          rw [show ((((m + 1 : ℕ) : ℝ) - 1) * δ₀) = (m : ℝ) / (2 : ℝ) ^ n₀ by
            dsimp only [δ₀]; push_cast; ring]
          simpa [Nat.cast_add] using (stabExtCDF_of_nonneg ζ n₀ m).symm
        exact (sub_le_sub_right (h4 ▸ h3) η).trans (h2.le.trans h1)
  let d := n - n₀
  have hn_eq : 2 ^ n = 2 ^ n₀ * 2 ^ d := by
    rw [← pow_add, show n₀ + d = n by omega]
  have hr_pt (r : ℕ) (hr : r < 2 ^ n) :
      |parisiCDF ζ' ((r : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n)| ≤
        (stabExtCDF ζ n₀ (((r / 2 ^ d : ℕ) : ℤ) + 2) -
          stabExtCDF ζ n₀ (((r / 2 ^ d : ℕ) : ℤ) - 1)) + η := by
    set m : ℕ := r / 2 ^ d
    have h2d_pos : 0 < 2 ^ d := pow_pos (by decide) d
    have hm_lt : m < 2 ^ n₀ := by
      rw [Nat.div_lt_iff_lt_mul h2d_pos]; exact hr.trans_eq hn_eq
    have hm_le : (m : ℝ) / (2 : ℝ) ^ n₀ ≤ (r : ℝ) / (2 : ℝ) ^ n := by
      have hcast : (m : ℝ) * (2 : ℝ) ^ d ≤ (r : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self r (2 ^ d)
      have hn_real : (2 : ℝ) ^ n = (2 : ℝ) ^ n₀ * (2 : ℝ) ^ d := by
        rw [← pow_add, show n₀ + d = n by omega]
      rw [div_le_div_iff₀ (by positivity) (by positivity), hn_real]
      calc (m : ℝ) * ((2 : ℝ) ^ n₀ * (2 : ℝ) ^ d)
          = ((m : ℝ) * (2 : ℝ) ^ d) * (2 : ℝ) ^ n₀ := by ring
        _ ≤ (r : ℝ) * (2 : ℝ) ^ n₀ := mul_le_mul_of_nonneg_right hcast (by positivity)
    have h_lt_m1 : (r : ℝ) / (2 : ℝ) ^ n ≤ ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n₀ := by
      have hdm := Nat.div_add_mod r (2 ^ d)
      have hmod := Nat.mod_lt r h2d_pos
      have hlt : r < (m + 1) * 2 ^ d := by
        dsimp only [m]
        nlinarith
      have hcast : (r : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d := by exact_mod_cast hlt.le
      have hn_real : (2 : ℝ) ^ n = (2 : ℝ) ^ n₀ * (2 : ℝ) ^ d := by
        rw [← pow_add, show n₀ + d = n by omega]
      rw [div_le_div_iff₀ (by positivity) (by positivity), hn_real]
      calc (r : ℝ) * (2 : ℝ) ^ n₀
          ≤ (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ d) * (2 : ℝ) ^ n₀ :=
            mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n₀ * (2 : ℝ) ^ d) := by ring
    have hc := hbound_coarse m hm_lt
    have hζ'_up :
        parisiCDF ζ' ((r : ℝ) / (2 : ℝ) ^ n) ≤ stabExtCDF ζ n₀ ((m : ℤ) + 2) + η :=
      (parisiCDF_monoGen ζ' h_lt_m1).trans hc.1
    have hζ'_lo :
        stabExtCDF ζ n₀ ((m : ℤ) - 1) - η ≤ parisiCDF ζ' ((r : ℝ) / (2 : ℝ) ^ n) :=
      hc.2.trans (parisiCDF_monoGen ζ' hm_le)
    have hζ_up :
        parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n) ≤ stabExtCDF ζ n₀ ((m : ℤ) + 2) := by
      refine (parisiCDF_monoGen ζ h_lt_m1).trans ?_
      have h := stabExtCDF_mono ζ n₀ (by omega : ((m + 1 : ℕ) : ℤ) ≤ (m : ℤ) + 2)
      rwa [stabExtCDF_of_nonneg] at h
    have hζ_lo :
        stabExtCDF ζ n₀ ((m : ℤ) - 1) ≤ parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n) := by
      refine le_trans ?_ (parisiCDF_monoGen ζ hm_le)
      have h := stabExtCDF_mono ζ n₀ (by omega : (m : ℤ) - 1 ≤ (m : ℤ))
      rwa [stabExtCDF_of_nonneg] at h
    rw [abs_le]; constructor <;> linarith
  let F : ℕ → ℝ :=
    fun m ↦ stabExtCDF ζ n₀ ((m : ℤ) + 2) - stabExtCDF ζ n₀ ((m : ℤ) - 1)
  have hsum_F : (∑ r ∈ Finset.range (2 ^ n), F (r / 2 ^ d)) =
      (2 : ℝ) ^ d * ∑ m ∈ Finset.range (2 ^ n₀), F m := by
    let block : ℕ → Finset ℕ := fun m ↦
      (Finset.range (2 ^ d)).map ⟨fun j ↦ m * 2 ^ d + j, fun a b h ↦ Nat.add_left_cancel h⟩
    have hrange : Finset.range (2 ^ n) = (Finset.range (2 ^ n₀)).biUnion block := by
      ext r
      simp only [block, Finset.mem_range, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro hr
        refine ⟨r / 2 ^ d, ?_, r % 2 ^ d, Nat.mod_lt _ (pow_pos (by decide) d), ?_⟩
        · rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) d)]; exact hr.trans_eq hn_eq
        · change (r / 2 ^ d) * 2 ^ d + r % 2 ^ d = r
          rw [mul_comm, Nat.div_add_mod]
      · rintro ⟨m, hm, j, hj, rfl⟩
        calc m * 2 ^ d + j < m * 2 ^ d + 2 ^ d := Nat.add_lt_add_left hj _
          _ = (m + 1) * 2 ^ d := by ring
          _ ≤ 2 ^ n₀ * 2 ^ d := Nat.mul_le_mul_right _ hm
          _ = 2 ^ n := hn_eq.symm
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 ^ n₀) : Set ℕ) block := by
      intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun, block]
      rw [Finset.disjoint_left]
      simp only [Finset.mem_map, Finset.mem_range]
      rintro x ⟨j₁, hj₁, rfl⟩ ⟨j₂, hj₂, hEq⟩
      have hdiv1 : (m₁ * 2 ^ d + j₁) / 2 ^ d = m₁ := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (pow_pos (by decide) d),
          Nat.div_eq_of_lt hj₁, zero_add]
      have hdiv2 : (m₂ * 2 ^ d + j₂) / 2 ^ d = m₂ := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (pow_pos (by decide) d),
          Nat.div_eq_of_lt hj₂, zero_add]
      change m₂ * 2 ^ d + j₂ = m₁ * 2 ^ d + j₁ at hEq
      exact hne (hdiv1.symm.trans (by rw [← hEq]; exact hdiv2))
    rw [hrange, Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_map]
    have hconst : ∀ j ∈ Finset.range (2 ^ d), F ((m * 2 ^ d + j) / 2 ^ d) = F m := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (pow_pos (by decide) d),
        Nat.div_eq_of_lt hj, zero_add]
    trans ∑ _j ∈ Finset.range (2 ^ d), F m
    · exact Finset.sum_congr rfl hconst
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have htel : (∑ m ∈ Finset.range (2 ^ n₀), F m) ≤ 4 := by
    have hstep := sum_stabExtCDF_step_le ζ n₀ 2
    exact hstep.trans (by norm_num)
  have hsum_le : (∑ r ∈ Finset.range (2 ^ n),
      |parisiCDF ζ' ((r : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n)|) ≤
      (2 : ℝ) ^ d * 4 + (2 : ℝ) ^ n * η := by
    calc ∑ r ∈ Finset.range (2 ^ n),
          |parisiCDF ζ' ((r : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n)|
        ≤ ∑ r ∈ Finset.range (2 ^ n), (F (r / 2 ^ d) + η) :=
          Finset.sum_le_sum fun r hr ↦ hr_pt r (Finset.mem_range.mp hr)
      _ = (∑ r ∈ Finset.range (2 ^ n), F (r / 2 ^ d)) + ∑ _r ∈ Finset.range (2 ^ n), η :=
          Finset.sum_add_distrib
      _ = (2 : ℝ) ^ d * (∑ m ∈ Finset.range (2 ^ n₀), F m) + (2 : ℝ) ^ n * η := by
          rw [hsum_F]; simp
      _ ≤ (2 : ℝ) ^ d * 4 + (2 : ℝ) ^ n * η := by gcongr
  have hdiv_d : (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ d * 4) = 4 * (1 / 2 : ℝ) ^ n₀ := by
    have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ n₀ * (2 : ℝ) ^ d := by
      rw [← pow_add, show n₀ + d = n by omega]
    rw [h2n, one_div, one_div, inv_pow]
    field_simp
  have hdiv_n : (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * η) = η := by field_simp
  have h4pow : 4 * (1 / 2 : ℝ) ^ n₀ < δ / 2 := by
    have hlt := (lt_div_iff₀' (by norm_num : (0 : ℝ) < 4)).mp hn₀
    linarith
  dsimp only [dyadicCDFL1Dist]
  calc (1 / (2 : ℝ) ^ n) * ∑ r ∈ Finset.range (2 ^ n),
        |parisiCDF ζ' ((r : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n)|
      ≤ (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ d * 4 + (2 : ℝ) ^ n * η) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 4 * (1 / 2 : ℝ) ^ n₀ + η := by rw [mul_add, hdiv_d, hdiv_n]
    _ < δ := by dsimp only [η]; linarith

end ParisiStabHelpers

section ParisiWeightStab

/-- Uniform `O(√|t₁ - t₂|)` derivative stability of `parisiDyadicBackward` under
perturbing `β p` to `√t`. -/
theorem abs_deriv_parisiDyadicBackward_update_sub_le {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (ζ : ParisiMeasure) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₂0 : 0 ≤ t₂)
    (n m : ℕ) (hm : m ≤ 2 ^ n) (y : ℝ) :
    |deriv (parisiDyadicBackward (Function.update β p (Real.sqrt t₁)) ζ n m) y -
        deriv (parisiDyadicBackward (Function.update β p (Real.sqrt t₂)) ζ n m) y| ≤
      4 * Real.sqrt ((1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂|) := by
  let β₁ := Function.update β p (Real.sqrt t₁)
  let β₂ := Function.update β p (Real.sqrt t₂)
  have hadm₁ := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₁)
  have hadm₂ := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₂)
  have hb₁ := hasParisiBounds_parisiDyadicBackward hadm₁ ζ n m hm
  have hb₂ := hasParisiBounds_parisiDyadicBackward hadm₂ ζ n m hm
  have h1_cd2 : ContDiff ℝ 2 (deriv (parisiDyadicBackward β₁ ζ n m)) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hb₁.contDiff).2.2
  have h2_cd2 : ContDiff ℝ 2 (deriv (parisiDyadicBackward β₂ ζ n m)) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hb₂.contDiff).2.2
  let g : ℝ → ℝ := fun z ↦
    parisiDyadicBackward β₁ ζ n m z - parisiDyadicBackward β₂ ζ n m z
  have hg_diff : Differentiable ℝ g :=
    (hb₁.contDiff.differentiable (by decide)).sub (hb₂.contDiff.differentiable (by decide))
  have hdeq : deriv g = fun z ↦
      deriv (parisiDyadicBackward β₁ ζ n m) z - deriv (parisiDyadicBackward β₂ ζ n m) z :=
    funext fun z ↦ deriv_sub (hb₁.contDiff.differentiable (by decide) z)
      (hb₂.contDiff.differentiable (by decide) z)
  have hg1_diff : Differentiable ℝ (deriv g) := by
    rw [hdeq]; exact (h1_cd2.differentiable (by decide)).sub (h2_cd2.differentiable (by decide))
  have hg_bd : ∀ z, |g z| ≤ (1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂| := fun z ↦ by
    have hsub := abs_parisiDyadicBackward_update_sub_le hβ hp ζ ht₁0 ht₂0 n m hm z
    have hq0 : 0 ≤ (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) := by positivity
    exact hsub.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have hg2_bd : ∀ z, |deriv (deriv g) z| ≤ 2 := fun z ↦ by
    have hdeq2 : deriv (deriv g) z =
        deriv (deriv (parisiDyadicBackward β₁ ζ n m)) z -
          deriv (deriv (parisiDyadicBackward β₂ ζ n m)) z := by
      rw [hdeq]
      exact deriv_sub (h1_cd2.differentiable (by decide) z)
        (h2_cd2.differentiable (by decide) z)
    rw [hdeq2]
    have ha1 : |deriv (deriv (parisiDyadicBackward β₁ ζ n m)) z| ≤ 1 := by
      rw [abs_of_nonneg (hb₁.deriv2_nonneg z)]
      linarith [hb₁.deriv2_le_one_sub_sq z,
        sq_nonneg (deriv (parisiDyadicBackward β₁ ζ n m) z)]
    have ha2 : |deriv (deriv (parisiDyadicBackward β₂ ζ n m)) z| ≤ 1 := by
      rw [abs_of_nonneg (hb₂.deriv2_nonneg z)]
      linarith [hb₂.deriv2_le_one_sub_sq z,
        sq_nonneg (deriv (parisiDyadicBackward β₂ ζ n m) z)]
    exact (abs_sub _ _).trans (by linarith)
  have hsup := abs_deriv_le_of_sup_and_deriv2 hg_diff hg1_diff
    (by positivity : 0 ≤ (1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂|) zero_lt_two hg_bd hg2_bd y
  have hdy : deriv g y =
      deriv (parisiDyadicBackward β₁ ζ n m) y -
        deriv (parisiDyadicBackward β₂ ζ n m) y := by
    rw [hdeq]
  have halg : 2 * Real.sqrt (2 * ((1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂|) * 2) =
      4 * Real.sqrt ((1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂|) := by
    rw [show 2 * ((1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂|) * 2 =
      2 ^ 2 * ((1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂|) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    ring
  rw [hdy] at hsup
  exact hsup.trans_eq halg

/-- First-derivative stability bound constant for the Parisi tilt pullback. -/
noncomputable def stabB1 (V : ℝ) : ℝ := Real.exp (parisiCovBound V * V) * 2

/-- Second-derivative stability bound constant for the Parisi tilt pullback. -/
noncomputable def stabB2 (V : ℝ) : ℝ :=
  let M₀ : ℝ := 3 * Real.exp (3 * parisiCovBound V * V) - 1
  let B₂_seed : ℝ := 2 + 2 * M₀
  let K : ℝ := parisiCovBound V * (M₀ + 4) * Real.exp (parisiCovBound V * V) * 2
  Real.exp (2 * parisiCovBound V * V) * (B₂_seed + K * V)

lemma stabB1_nonneg (V : ℝ) : 0 ≤ stabB1 V := by dsimp only [stabB1]; positivity

lemma stabB2_nonneg {V : ℝ} (hV : 0 ≤ V) : 0 ≤ stabB2 V := by
  have hc0 : 0 ≤ parisiCovBound V := parisiCovBound_nonneg V
  have hM₀ : 0 ≤ 3 * Real.exp (3 * parisiCovBound V * V) - 1 := by
    have h1 : 1 ≤ Real.exp (3 * parisiCovBound V * V) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hc0) hV)
    linarith
  dsimp only [stabB2]
  positivity

/-- Uniform stability of `parisiPullbackGradSq` under perturbing `β p` to `√t` for
`t ∈ [0, T]`. -/
theorem abs_parisiPullbackGradSq_update_sub_le {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (ζ : ParisiMeasure) {t₁ t₂ T : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (ht₂0 : 0 ≤ t₂) (ht₂T : t₂ ≤ T)
    (n k : ℕ) (hk : k ≤ 2 ^ n) (x : ℝ) :
    let V := pSpinCovDeriv β 1 + (p : ℝ) * T
    let εf := 4 * Real.sqrt ((1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂|)
    |parisiPullbackGradSq (Function.update β p (Real.sqrt t₁)) ζ n k x -
        parisiPullbackGradSq (Function.update β p (Real.sqrt t₂)) ζ n k x| ≤
      2 * εf + parisiCovBound V * stabB1 V * V * εf +
        ((1 / 2 : ℝ) * stabB2 V + stabB1 V + 1) * (p : ℝ) * |t₁ - t₂| := by
  let V := pSpinCovDeriv β 1 + (p : ℝ) * T
  let β₁ := Function.update β p (Real.sqrt t₁)
  let β₂ := Function.update β p (Real.sqrt t₂)
  have hadm₁ := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₁)
  have hadm₂ := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₂)
  have hV₁ : pSpinCovDeriv β₁ 1 ≤ V := pSpinCovDeriv_update_sqrt_le hβ hp ht₁0 ht₁T
  have hV₂ : pSpinCovDeriv β₂ 1 ≤ V := pSpinCovDeriv_update_sqrt_le hβ hp ht₂0 ht₂T
  have hV_nn : 0 ≤ V := (pSpinCovDeriv_nonneg zero_le_one).trans hV₁
  let εf := 4 * Real.sqrt ((1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂|)
  have hεf_nn : 0 ≤ εf := by positivity
  let φ₁ : ℝ → ℝ := fun y ↦ (deriv (parisiDyadicBackward β₁ ζ n (2 ^ n - k)) y) ^ 2
  let φ₂ : ℝ → ℝ := fun y ↦ (deriv (parisiDyadicBackward β₂ ζ n (2 ^ n - k)) y) ^ 2
  have hseed₁ := hasBounds2_parisiPullbackGradSq_seed hadm₁ hV₁ ζ n k hk
  have hseed₂ := hasBounds2_parisiPullbackGradSq_seed hadm₂ hV₂ ζ n k hk
  have hφ_sub : ∀ y, |φ₁ y - φ₂ y| ≤ 2 * εf := fun y ↦ by
    have hb₁ := hasParisiBounds_parisiDyadicBackward hadm₁ ζ n (2 ^ n - k) (Nat.sub_le _ _)
    have hb₂ := hasParisiBounds_parisiDyadicBackward hadm₂ ζ n (2 ^ n - k) (Nat.sub_le _ _)
    have hd := abs_deriv_parisiDyadicBackward_update_sub_le hβ hp ζ ht₁0 ht₂0
      n (2 ^ n - k) (Nat.sub_le _ _) y
    dsimp only [φ₁, φ₂]
    rw [show (deriv (parisiDyadicBackward β₁ ζ n (2 ^ n - k)) y) ^ 2 -
        (deriv (parisiDyadicBackward β₂ ζ n (2 ^ n - k)) y) ^ 2 =
        (deriv (parisiDyadicBackward β₁ ζ n (2 ^ n - k)) y +
          deriv (parisiDyadicBackward β₂ ζ n (2 ^ n - k)) y) *
        (deriv (parisiDyadicBackward β₁ ζ n (2 ^ n - k)) y -
          deriv (parisiDyadicBackward β₂ ζ n (2 ^ n - k)) y) by ring, abs_mul]
    have hsum : |deriv (parisiDyadicBackward β₁ ζ n (2 ^ n - k)) y +
        deriv (parisiDyadicBackward β₂ ζ n (2 ^ n - k)) y| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [hb₁.abs_deriv_le_one y, hb₂.abs_deriv_le_one y])
    exact mul_le_mul hsum hd (abs_nonneg _) zero_le_two
  let C_v := (1 / 2 : ℝ) * stabB2 V + stabB1 V + 1
  have hCv_nn : 0 ≤ C_v := by
    have h1 := stabB1_nonneg V
    have h2 := stabB2_nonneg hV_nn
    dsimp only [C_v]; positivity
  have hgen : ∀ (j s : ℕ), s + j = k → ∀ y,
      |parisiTiltPullback β₁ ζ n s j φ₁ y - parisiTiltPullback β₂ ζ n s j φ₂ y| ≤
        2 * εf + parisiCovBound V * stabB1 V *
          (pSpinCovDeriv β₂ (((s + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β₂ ((s : ℝ) / (2 : ℝ) ^ n)) * εf +
          C_v * (p : ℝ) * |t₁ - t₂| *
            ((((s + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) -
              ((s : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) := by
    intro j
    induction j with
    | zero =>
      intro s hs y
      subst hs
      simpa [parisiTiltPullback_zero] using hφ_sub y
    | succ j ih =>
      intro s hs y
      have h_le : s + 1 + j = k := by omega
      let qS : ℝ := (s : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      let α := parisiCDF ζ qS
      let v₁ := pSpinCovDeriv β₁ qNext - pSpinCovDeriv β₁ qS
      let v₂ := pSpinCovDeriv β₂ qNext - pSpinCovDeriv β₂ qS
      let f₁ := parisiDyadicBackward β₁ ζ n (2 ^ n - (s + 1))
      let f₂ := parisiDyadicBackward β₂ ζ n (2 ^ n - (s + 1))
      let ψ₁ := parisiTiltPullback β₁ ζ n (s + 1) j φ₁
      let ψ₂ := parisiTiltPullback β₂ ζ n (s + 1) j φ₂
      have hqS0 : 0 ≤ qS := by positivity
      have hqLe : qS ≤ qNext := by
        dsimp only [qS, qNext]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
      have hqNext1 : qNext ≤ 1 := by
        dsimp only [qNext]; rw [div_le_one (by positivity)]
        exact_mod_cast (by omega : s + 1 ≤ 2 ^ n)
      have hv₁0 : 0 ≤ v₁ := sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hadm₁
        ⟨hqS0, hqLe.trans hqNext1⟩ ⟨hqS0.trans hqLe, hqNext1⟩ hqLe)
      have hv₂0 : 0 ≤ v₂ := sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hadm₂
        ⟨hqS0, hqLe.trans hqNext1⟩ ⟨hqS0.trans hqLe, hqNext1⟩ hqLe)
      have hv₂V : v₂ ≤ V := by
        have hle := monotoneOn_pSpinCovDeriv hadm₂ ⟨hqS0.trans hqLe, hqNext1⟩
          ⟨zero_le_one, le_rfl⟩ hqNext1
        linarith [pSpinCovDeriv_nonneg hqS0 (β := β₂), hV₂]
      have hpb₁ := hasBounds2_parisiTiltPullback hadm₁ hV₁ ζ n (s + 1) j (by omega)
        hseed₁.1 hseed₁.2.1 hseed₁.2.2.1 zero_le_one zero_le_two
        (by
          have hc0 := parisiCovBound_nonneg V
          have h1 : 1 ≤ Real.exp (3 * parisiCovBound V * V) :=
            Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hc0) hV_nn)
          linarith)
        hseed₁.2.2.2.1 hseed₁.2.2.2.2.1 hseed₁.2.2.2.2.2
      have hpb₂ := hasBounds2_parisiTiltPullback hadm₂ hV₂ ζ n (s + 1) j (by omega)
        hseed₂.1 hseed₂.2.1 hseed₂.2.2.1 zero_le_one zero_le_two
        (by
          have hc0 := parisiCovBound_nonneg V
          have h1 : 1 ≤ Real.exp (3 * parisiCovBound V * V) :=
            Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hc0) hV_nn)
          linarith)
        hseed₂.2.2.2.1 hseed₂.2.2.2.2.1 hseed₂.2.2.2.2.2
      have hψ₂_b1 : ∀ z, |deriv ψ₂ z| ≤ stabB1 V := hpb₂.2.2.2.2.1
      have hq1_mem : ((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).mpr
          (by exact_mod_cast (by omega : s + 1 ≤ 2 ^ n))⟩
      have hq2_mem : ((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one (by positivity)).mpr
          (by exact_mod_cast (by omega : s + 1 + j ≤ 2 ^ n))⟩
      have hq_le_s1 : ((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤
          ((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
      have hΔ0 : 0 ≤ pSpinCovDeriv β₂ (((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β₂ (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) :=
        sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hadm₂ hq1_mem hq2_mem hq_le_s1)
      have hψ₂_b2 : ∀ z, |deriv (deriv ψ₂) z| ≤ stabB2 V := fun z ↦ by
        refine (hpb₂.2.2.2.2.2 z).trans ?_
        have hc0 : 0 ≤ parisiCovBound V := parisiCovBound_nonneg V
        have hM₀ : 0 ≤ 3 * Real.exp (3 * parisiCovBound V * V) - 1 := by
          have h1 : 1 ≤ Real.exp (3 * parisiCovBound V * V) :=
            Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hc0) hV_nn)
          linarith
        have hΔV : pSpinCovDeriv β₂ (((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β₂ (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ V := by
          have h1 := monotoneOn_pSpinCovDeriv hadm₂ hq2_mem ⟨zero_le_one, le_rfl⟩ hq2_mem.2
          linarith [pSpinCovDeriv_nonneg (β := β₂) hq1_mem.1, hV₂]
        dsimp only [stabB2]; gcongr
      have hψ₂_lip : ∀ a b, |ψ₂ a - ψ₂ b| ≤ stabB1 V * |a - b| := fun a b ↦ by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := ψ₂) (f' := deriv ψ₂) (C := stabB1 V)
          (fun z _ ↦ (hpb₂.1 z).hasDerivAt.hasDerivWithinAt)
          (fun z _ ↦ by simpa [Real.norm_eq_abs] using hψ₂_b1 z) convex_univ
          (mem_univ b) (mem_univ a)
        simpa [Real.norm_eq_abs] using hmv
      have hf₁_lip : ∀ a b, |f₁ a - f₁ b| ≤ |a - b| :=
        parisiDyadicBackward_lipschitz_one _ _ _ _
      have hf₂_lip : ∀ a b, |f₂ a - f₂ b| ≤ |a - b| :=
        parisiDyadicBackward_lipschitz_one _ _ _ _
      have hstep1 : |tiltStep α v₁ f₁ ψ₁ y - tiltStep α v₁ f₁ ψ₂ y| ≤
          2 * εf + parisiCovBound V * stabB1 V *
            (pSpinCovDeriv β₂ (((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β₂ (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) * εf +
            C_v * (p : ℝ) * |t₁ - t₂| *
              ((((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) -
                (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) := by
        have hbd := ih (s + 1) h_le
        have hdiff_s1 : 0 ≤ (((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) -
            (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) :=
          sub_nonneg.mpr (pow_le_pow_left₀ hq1_mem.1 hq_le_s1 _)
        have hBnn : 0 ≤ 2 * εf + parisiCovBound V * stabB1 V *
            (pSpinCovDeriv β₂ (((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β₂ (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) * εf +
            C_v * (p : ℝ) * |t₁ - t₂| *
              ((((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) -
                (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) := by
          have hc0 := parisiCovBound_nonneg V
          have hb1 := stabB1_nonneg V
          positivity
        exact abs_tiltStep_sub_le hf₁_lip hpb₁.1.continuous hpb₂.1.continuous
          hpb₁.2.2.2.1 hpb₂.2.2.2.1 hBnn hbd y
      have hstep2 : |tiltStep α v₁ f₁ ψ₂ y - tiltStep α v₂ f₁ ψ₂ y| ≤
          C_v * (p : ℝ) * |t₁ - t₂| * (qNext ^ (p - 1) - qS ^ (p - 1)) := by
        have hfb₁ := hasParisiBounds_parisiDyadicBackward hadm₁ ζ n (2 ^ n - (s + 1))
          (Nat.sub_le _ _)
        have hvar := abs_tiltStep_var_sub_le (parisiCDF_nonnegGen ζ qS) (parisiCDF_le_oneGen ζ qS)
          hv₁0 hv₂0 hfb₁ hpb₂.1 hpb₂.2.1 hpb₂.2.2.1 zero_le_one (stabB1_nonneg V)
          (stabB2_nonneg hV_nn) hpb₂.2.2.2.1 hψ₂_b1 hψ₂_b2 y
        have hqSabs : |qS| ≤ 1 := abs_le.mpr ⟨by linarith, hqLe.trans hqNext1⟩
        have hqNextabs : |qNext| ≤ 1 := abs_le.mpr ⟨by linarith [hqS0.trans hqLe], hqNext1⟩
        have hv_eq :
            v₁ - v₂ = (p : ℝ) * (t₁ - t₂) * (qNext ^ (p - 1) - qS ^ (p - 1)) := by
          dsimp only [v₁, v₂, β₁, β₂]
          rw [pSpinCovDeriv_update hβ hp (Real.sqrt t₁) hqNextabs,
            pSpinCovDeriv_update hβ hp (Real.sqrt t₁) hqSabs,
            pSpinCovDeriv_update hβ hp (Real.sqrt t₂) hqNextabs,
            pSpinCovDeriv_update hβ hp (Real.sqrt t₂) hqSabs,
            Real.sq_sqrt ht₁0, Real.sq_sqrt ht₂0]
          ring
        have hpow_nn : 0 ≤ qNext ^ (p - 1) - qS ^ (p - 1) :=
          sub_nonneg.mpr (pow_le_pow_left₀ hqS0 hqLe _)
        have hv_abs :
            |v₁ - v₂| = (p : ℝ) * |t₁ - t₂| * (qNext ^ (p - 1) - qS ^ (p - 1)) := by
          rw [hv_eq, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg p), abs_of_nonneg hpow_nn]
        rw [hv_abs] at hvar
        exact hvar.trans_eq (by dsimp only [C_v]; ring)
      have hstep3 : |tiltStep α v₂ f₁ ψ₂ y - tiltStep α v₂ f₂ ψ₂ y| ≤
          parisiCovBound V * stabB1 V * v₂ * εf := by
        have hf_diff : ∀ a b,
            |(f₂ a - f₁ a) - (f₂ b - f₁ b)| ≤ εf * |a - b| := fun a b ↦ by
          have hb₁ := hasParisiBounds_parisiDyadicBackward hadm₁ ζ n (2 ^ n - (s + 1))
            (Nat.sub_le _ _)
          have hb₂ := hasParisiBounds_parisiDyadicBackward hadm₂ ζ n (2 ^ n - (s + 1))
            (Nat.sub_le _ _)
          let δf : ℝ → ℝ := fun z ↦ f₂ z - f₁ z
          have hδf_diff : Differentiable ℝ δf :=
            (hb₂.contDiff.differentiable (by decide)).sub
              (hb₁.contDiff.differentiable (by decide))
          have hδf_bd : ∀ z, |deriv δf z| ≤ εf := fun z ↦ by
            have hdeq : deriv δf z = deriv f₂ z - deriv f₁ z :=
              deriv_sub (hb₂.contDiff.differentiable (by decide) z)
                (hb₁.contDiff.differentiable (by decide) z)
            rw [hdeq, abs_sub_comm]
            exact abs_deriv_parisiDyadicBackward_update_sub_le hβ hp ζ ht₁0 ht₂0
              n (2 ^ n - (s + 1)) (Nat.sub_le _ _) z
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := δf) (f' := deriv δf) (C := εf)
            (fun z _ ↦ (hδf_diff z).hasDerivAt.hasDerivWithinAt)
            (fun z _ ↦ by simpa [Real.norm_eq_abs] using hδf_bd z) convex_univ
            (mem_univ b) (mem_univ a)
          simpa [Real.norm_eq_abs, δf] using hmv
        have hft := abs_tiltStep_f_sub_le (parisiCDF_nonnegGen ζ qS) (parisiCDF_le_oneGen ζ qS)
          hv₂0 hv₂V (stabB1_nonneg V) zero_le_one hεf_nn hf₁_lip hf₂_lip hψ₂_lip
          hpb₂.2.2.2.1 hf_diff y
        exact hft.trans_eq (by ring)
      rw [parisiTiltPullback_succ_left, parisiTiltPullback_succ_left]
      change |tiltStep α v₁ f₁ ψ₁ y - tiltStep α v₂ f₂ ψ₂ y| ≤ _
      have htri1 := abs_sub_le (tiltStep α v₁ f₁ ψ₁ y) (tiltStep α v₁ f₁ ψ₂ y)
        (tiltStep α v₂ f₂ ψ₂ y)
      have htri2 := abs_sub_le (tiltStep α v₁ f₁ ψ₂ y) (tiltStep α v₂ f₁ ψ₂ y)
        (tiltStep α v₂ f₂ ψ₂ y)
      have hs1_eq : (s + 1 + j : ℕ) = s + (j + 1) := by omega
      have h_alg1 : (pSpinCovDeriv β₂ (((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β₂ (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) + v₂ =
          pSpinCovDeriv β₂ (((s + (j + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β₂ ((s : ℝ) / (2 : ℝ) ^ n) := by
        rw [hs1_eq]; dsimp only [v₂, qNext, qS]; ring
      have h_alg2 : ((((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) -
            (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) +
            (qNext ^ (p - 1) - qS ^ (p - 1)) =
          (((s + (j + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) -
            ((s : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) := by
        rw [hs1_eq]; dsimp only [qNext, qS]; ring
      linarith [htri1, htri2, hstep1, hstep2, hstep3,
        show parisiCovBound V * stabB1 V *
            (pSpinCovDeriv β₂ (((s + (j + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β₂ ((s : ℝ) / (2 : ℝ) ^ n)) * εf =
            parisiCovBound V * stabB1 V *
              (pSpinCovDeriv β₂ (((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                pSpinCovDeriv β₂ (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) * εf +
              parisiCovBound V * stabB1 V * v₂ * εf by rw [← h_alg1]; ring,
        show C_v * (p : ℝ) * |t₁ - t₂| *
            ((((s + (j + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) -
              ((s : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) =
            C_v * (p : ℝ) * |t₁ - t₂| *
              ((((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) -
                (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) +
              C_v * (p : ℝ) * |t₁ - t₂| * (qNext ^ (p - 1) - qS ^ (p - 1)) by
          rw [← h_alg2]; ring]
  have h0 := hgen k 0 (Nat.zero_add k) x
  simp only [Nat.zero_add, Nat.cast_zero, zero_div, pSpinCovDeriv_zero_right, sub_zero,
    zero_pow (by omega : p - 1 ≠ 0)] at h0
  rw [parisiPullbackGradSq_def, parisiPullbackGradSq_def]
  have hqk0 : 0 ≤ (k : ℝ) / (2 : ℝ) ^ n := by positivity
  have hqk1 : (k : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hk
  have hV_le : pSpinCovDeriv β₂ ((k : ℝ) / (2 : ℝ) ^ n) ≤ V :=
    (monotoneOn_pSpinCovDeriv hadm₂ ⟨hqk0, hqk1⟩ ⟨zero_le_one, le_rfl⟩ hqk1).trans hV₂
  have hq_le1 : ((k : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) ≤ 1 := pow_le_one₀ hqk0 hqk1
  have hcb0 : 0 ≤ parisiCovBound V := parisiCovBound_nonneg V
  have hB10 : 0 ≤ stabB1 V := stabB1_nonneg V
  have ht1 : parisiCovBound V * stabB1 V * pSpinCovDeriv β₂ ((k : ℝ) / (2 : ℝ) ^ n) * εf ≤
      parisiCovBound V * stabB1 V * V * εf := by gcongr
  have ht2 : C_v * (p : ℝ) * |t₁ - t₂| * ((k : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) ≤
      C_v * (p : ℝ) * |t₁ - t₂| * 1 := by gcongr
  dsimp only [φ₁, φ₂, C_v] at h0 ht2
  linarith

/-- Uniform stability of `parisiDyadicDt` with respect to `t = (β p) ^ 2 ∈ [0, T]`. -/
theorem abs_parisiDyadicDt_update_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (ζ : ParisiMeasure) {t₁ t₂ T : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (ht₂0 : 0 ≤ t₂) (ht₂T : t₂ ≤ T)
    (n : ℕ) (x : ℝ) :
    let V := pSpinCovDeriv β 1 + (p : ℝ) * T
    let εf := 4 * Real.sqrt ((1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂|)
    let E := 2 * εf + parisiCovBound V * stabB1 V * V * εf +
      ((1 / 2 : ℝ) * stabB2 V + stabB1 V + 1) * (p : ℝ) * |t₁ - t₂|
    |parisiDyadicDt β p ζ t₁ n (2 ^ n) x - parisiDyadicDt β p ζ t₂ n (2 ^ n) x| ≤
      (1 / 2 : ℝ) * (p : ℝ) * E := by
  let V := pSpinCovDeriv β 1 + (p : ℝ) * T
  let εf := 4 * Real.sqrt ((1 / 2 : ℝ) * (p : ℝ) * |t₁ - t₂|)
  let E := 2 * εf + parisiCovBound V * stabB1 V * V * εf +
    ((1 / 2 : ℝ) * stabB2 V + stabB1 V + 1) * (p : ℝ) * |t₁ - t₂|
  have hE0 : 0 ≤ E := by
    have hV0 : 0 ≤ V := by
      dsimp only [V]
      exact add_nonneg (pSpinCovDeriv_nonneg zero_le_one)
        (mul_nonneg (Nat.cast_nonneg p) (ht₁0.trans ht₁T))
    have h1 := stabB1_nonneg V
    have h2 := stabB2_nonneg hV0
    have hcb := parisiCovBound_nonneg V
    dsimp only [E, εf]; positivity
  rw [parisiDyadicDt_abel_sum hβ hp ζ t₁ n x, parisiDyadicDt_abel_sum hβ hp ζ t₂ n x]
  simp_rw [← parisiPullbackGradSq_def]
  have hfactor : (1 / 2 : ℝ) * (p : ℝ) * (1 - ∑ k ∈ Finset.range (2 ^ n),
        (parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n)) *
        (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) *
        parisiPullbackGradSq (Function.update β p (Real.sqrt t₁)) ζ n (k + 1) x) -
      (1 / 2 : ℝ) * (p : ℝ) * (1 - ∑ k ∈ Finset.range (2 ^ n),
        (parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n)) *
        (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) *
        parisiPullbackGradSq (Function.update β p (Real.sqrt t₂)) ζ n (k + 1) x) =
      (1 / 2 : ℝ) * (p : ℝ) * ∑ k ∈ Finset.range (2 ^ n),
        (parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n)) *
        (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) *
        (parisiPullbackGradSq (Function.update β p (Real.sqrt t₂)) ζ n (k + 1) x -
          parisiPullbackGradSq (Function.update β p (Real.sqrt t₁)) ζ n (k + 1) x) := by
    rw [← mul_sub]; congr 1
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfactor, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * (p : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hterm : ∀ k ∈ Finset.range (2 ^ n),
      |(parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n)) *
        (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) *
        (parisiPullbackGradSq (Function.update β p (Real.sqrt t₂)) ζ n (k + 1) x -
          parisiPullbackGradSq (Function.update β p (Real.sqrt t₁)) ζ n (k + 1) x)| ≤
        (parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n)) * E := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hΔ0 : 0 ≤ parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n) :=
      sub_nonneg.mpr (parisiCDF_monoGen ζ (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.le_succ k) (by positivity)))
    have hq0 : 0 ≤ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) := by positivity
    have hq1 : (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) ≤ 1 := by
      refine pow_le_one₀ (by positivity) ?_
      rw [div_le_one (by positivity)]; exact_mod_cast hk'
    have hg := abs_parisiPullbackGradSq_update_sub_le hβ hp ζ ht₁0 ht₁T ht₂0 ht₂T
      n (k + 1) hk' x
    rw [abs_sub_comm (parisiPullbackGradSq (Function.update β p (Real.sqrt t₁)) ζ n (k + 1) x)]
      at hg
    rw [abs_mul, abs_mul, abs_of_nonneg hΔ0, abs_of_nonneg hq0]
    calc (parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n)) *
          (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) *
          |parisiPullbackGradSq (Function.update β p (Real.sqrt t₂)) ζ n (k + 1) x -
            parisiPullbackGradSq (Function.update β p (Real.sqrt t₁)) ζ n (k + 1) x|
        ≤ (parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n)) * 1 * E := by gcongr
      _ = (parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n)) * E := by ring
  calc |∑ k ∈ Finset.range (2 ^ n),
        (parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n)) *
        (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) *
        (parisiPullbackGradSq (Function.update β p (Real.sqrt t₂)) ζ n (k + 1) x -
          parisiPullbackGradSq (Function.update β p (Real.sqrt t₁)) ζ n (k + 1) x)|
      ≤ ∑ k ∈ Finset.range (2 ^ n),
          |(parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n)) *
            (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) *
            (parisiPullbackGradSq (Function.update β p (Real.sqrt t₂)) ζ n (k + 1) x -
              parisiPullbackGradSq (Function.update β p (Real.sqrt t₁)) ζ n (k + 1) x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (2 ^ n),
          (parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n)) * E := Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range (2 ^ n),
          (parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n))) * E := (Finset.sum_mul _ _ _).symm
    _ = (1 - parisiCDF ζ 0) * E := by
        rw [Finset.sum_range_sub (fun k : ℕ ↦ parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n)) (2 ^ n)]
        simp only [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity : (2 : ℝ) ^ n ≠ 0),
          parisiCDF_one, Nat.cast_zero, zero_div]
    _ ≤ 1 * E := mul_le_mul_of_nonneg_right (by linarith [parisiCDF_nonnegGen ζ 0]) hE0
    _ = E := one_mul E

end ParisiWeightStab

end ProbabilityTheory
