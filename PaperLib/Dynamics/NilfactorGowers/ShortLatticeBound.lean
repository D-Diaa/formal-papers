module

public import PaperLib.Dynamics.NilfactorGowers.MajorArcShells

import PaperLib.Dynamics.NilfactorGowers.ContPolySquare
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Master Short $2$-Variation Bound on $\mathbb{Z}^d$

This module proves the master short $2$-variation theorem `exists_arithAvg_shortTwoVar_le` on
$\ell^p(\mathbb{Z}^d)$ ($1 < p < \infty$, $d \ge 1$) for both polynomial averages
(`isPrime = false`) and von Mangoldt weighted polynomial averages (`isPrime = true`), by combining:
1. The Rademacher–Menshov level decomposition (`eLpNorm_shortTwoVar_le_tsum_shortLevelSq`)
   and low-scale cutoff bounds (`shortLevelSq_split_le`).
2. The major-arc shell package (`MajorArcShells.exists_majorArc_shell_params`).
3. Hilbert-valued Ionescu–Wainger estimates at intermediate scales using
   `exists_contPolyMult_shortStep_fin_smoothBump_sq_le`, and the periodic high-scale
   model `PeriodicShellModel.exists_eLpNorm_periodicPoly_shortLevelSq_le`.
-/

open scoped ENNReal NNReal BigOperators
open MeasureTheory
open MeasureTheory.VariationalTransfer MeasureTheory.ShortStepBounds
open MeasureTheory.LatticeTransference
open MeasureTheory.PolyArcBridge MeasureTheory.MajorArcApprox
open MeasureTheory.IonescuWainger MeasureTheory.GaussSampling
open MeasureTheory.DiscDensity MeasureTheory.ArcParams
open MeasureTheory.ContPolyCurve
open MeasureTheory.PeriodicShellModel MeasureTheory.MajorArcShells
open PaperLib.Dynamics.NilfactorGowers

namespace MeasureTheory.ShortLatticeBound

/-! ### 1. Elementary $\ell^2$ Minkowski, Triangle, and Geometric-Series Helpers -/

private lemma eLpNorm_add_ennreal_le {α : Type*} [MeasurableSpace α]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (u v : α → ℝ≥0∞) :
    eLpNorm (fun x ↦ u x + v x) p Measure.count ≤
      eLpNorm u p Measure.count + eLpNorm v p Measure.count :=
  eLpNorm_add_le (f := u) (g := v) hp

private lemma eLpNorm_ofReal_norm_eq {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : ℝ≥0∞) (f : α → ℂ) :
    eLpNorm (fun x ↦ ENNReal.ofReal ‖f x‖) p Measure.count = eLpNorm f p Measure.count := by
  simp_rw [ofReal_norm]
  exact eLpNorm_eNorm f (measurable_of_countable f).aestronglyMeasurable

private lemma geom_tsum_ennreal {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∑' s : ℕ, ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ))) =
      ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-c))) := by
  let r : ℝ := (2 : ℝ) ^ (-c)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc)
  have hpow : ∀ s : ℕ, C * (2 : ℝ) ^ (-c * (s : ℝ)) = C * r ^ s := fun s ↦ by
    congr 1; dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  simp_rw [hpow]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left C),
    tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

private lemma shortStep_mem_Icc {k l j : ℕ} (hlk : l ≤ k) (hj : j < 2 ^ l) :
    2 ^ k ≤ 2 ^ k + j * 2 ^ (k - l) ∧ 2 ^ k + j * 2 ^ (k - l) ≤ 2 ^ (k + 1) ∧
    2 ^ k ≤ 2 ^ k + (j + 1) * 2 ^ (k - l) ∧ 2 ^ k + (j + 1) * 2 ^ (k - l) ≤ 2 ^ (k + 1) := by
  have hpow : 2 ^ l * 2 ^ (k - l) = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le hlk]
  have h2k1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, mul_two]
  refine ⟨Nat.le_add_right _ _, ?_, Nat.le_add_right _ _, ?_⟩
  · rw [h2k1]; exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ hj.le).trans_eq hpow) _
  · rw [h2k1]; exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ hj).trans_eq hpow) _

private lemma l2_finset_le_l1 {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    (∑ i ∈ s, a i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    calc (a x ^ (2 : ℝ) + ∑ i ∈ t, a i ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (a x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) + (∑ i ∈ t, a i ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
      _ ≤ a x + ∑ i ∈ t, a i := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
          exact add_le_add le_rfl ih

private lemma l2_range_tsum_le (n : ℕ) (F : ℕ → ℕ → ℝ≥0∞) :
    (∑ j ∈ Finset.range n, (∑' s : ℕ, F j s) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ∑' s : ℕ, (∑ j ∈ Finset.range n, F j s ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hmink := TauCeti.lintegral_Lp_lintegral_le
    (μ := (Measure.count : Measure (Fin n))) (ν := (Measure.count : Measure ℕ))
    (f := fun (j : Fin n) (s : ℕ) ↦ F j.1 s)
    (measurable_of_countable _).aemeasurable (by norm_num : (1 : ℝ) ≤ 2)
  simp only [lintegral_count, tsum_fintype] at hmink
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (∑' s : ℕ, F j s) ^ (2 : ℝ)) n] at hmink
  exact hmink.trans_eq (tsum_congr fun s ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ F j s ^ (2 : ℝ)) n])

private lemma l2_nat_tsum_le (G : ℕ → ℕ → ℝ≥0∞) :
    (∑' k : ℕ, (∑' s : ℕ, G k s) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ∑' s : ℕ, (∑' k : ℕ, G k s ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h := TauCeti.lintegral_Lp_lintegral_le
    (μ := (Measure.count : Measure ℕ)) (ν := (Measure.count : Measure ℕ))
    (f := G) (measurable_of_countable _).aemeasurable (by norm_num : (1 : ℝ) ≤ 2)
  simpa only [lintegral_count] using h

private lemma l2_nat_add_le (u v : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, (u k + v k) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (∑' k : ℕ, u k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
      (∑' k : ℕ, v k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_Lp_add_le (μ := (Measure.count : Measure ℕ))
    (f := u) (g := v) (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable (by norm_num : (1 : ℝ) ≤ 2)
  simpa only [lintegral_count, Pi.add_apply] using h

private lemma l2_nat_le_l1 (u : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, u k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ∑' k : ℕ, u k := by
  classical
  have h := l2_nat_tsum_le (fun k s ↦ if s = k then u k else 0)
  have hL : ∀ k : ℕ, (∑' s : ℕ, if s = k then u k else 0) = u k :=
    fun k ↦ tsum_ite_eq k (fun _ ↦ u k)
  have hR : ∀ s : ℕ,
      (∑' k : ℕ, (if s = k then u k else 0) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = u s := fun s ↦ by
    have hite : ∀ k : ℕ, (if s = k then u k else 0) ^ (2 : ℝ) =
        if k = s then u s ^ (2 : ℝ) else 0 := fun k ↦ by
      by_cases hks : k = s
      · subst hks; simp
      · have hsk : s ≠ k := Ne.symm hks
        simp [hks, hsk, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp_rw [hite, tsum_ite_eq s (fun _ ↦ u s ^ (2 : ℝ))]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
  simpa only [hL, hR] using h

private lemma shortLevelSq_split_three {d : ℕ} (S_hi : Set ℕ) (l : ℕ)
    (hl : ∀ k ∈ S_hi, l ≤ k)
    (A : ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ))
    (Err : ℕ → ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ))
    (C₁ C₂ : ℕ → ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ))
    (P₁ P₂ : ℕ → ℕ → Prop) [∀ s k, Decidable (P₁ s k)] [∀ s k, Decidable (P₂ s k)]
    (R : ℕ → Finset ℕ) (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ)
    (hdecomp : ∀ k ∈ S_hi, ∀ N : ℕ, 2 ^ k ≤ N → N ≤ 2 ^ (k + 1) →
      A N g m = Err k N g m +
        (∑ s ∈ R k, if P₁ s k then C₁ s N g m else 0) +
        (∑ s ∈ R k, if P₂ s k then C₂ s N g m else 0)) :
    shortLevelSq A S_hi l g m ≤
      (∑' k : ℕ, S_hi.indicator (fun k ↦ shortScaleLevelSq (Err k) k l g m) k) +
      (∑' s : ℕ, shortLevelSq (C₁ s) (S_hi ∩ {k | P₁ s k}) l g m) +
      (∑' s : ℕ, shortLevelSq (C₂ s) (S_hi ∩ {k | P₂ s k}) l g m) := by
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h21 : (1 : ℝ) ≤ 2 := by norm_num
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hscale : ∀ k ∈ S_hi, shortScaleLevelSq A k l g m ≤
      shortScaleLevelSq (Err k) k l g m +
      (∑' s : ℕ, if P₁ s k then shortScaleLevelSq (C₁ s) k l g m else 0) +
      (∑' s : ℕ, if P₂ s k then shortScaleLevelSq (C₂ s) k l g m else 0) := fun k hk ↦ by
    let aErr : ℕ → ℝ≥0∞ := fun j ↦
      ENNReal.ofReal ‖Err k (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
        Err k (2 ^ k + j * 2 ^ (k - l)) g m‖
    let F₁ : ℕ → ℕ → ℝ≥0∞ := fun j s ↦
      if P₁ s k then ENNReal.ofReal ‖C₁ s (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
        C₁ s (2 ^ k + j * 2 ^ (k - l)) g m‖ else 0
    let F₂ : ℕ → ℕ → ℝ≥0∞ := fun j s ↦
      if P₂ s k then ENNReal.ofReal ‖C₂ s (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
        C₂ s (2 ^ k + j * 2 ^ (k - l)) g m‖ else 0
    have hstep : ∀ j ∈ Finset.range (2 ^ l),
        ENNReal.ofReal ‖A (2 ^ k + (j + 1) * 2 ^ (k - l)) g m -
            A (2 ^ k + j * 2 ^ (k - l)) g m‖ ≤
          aErr j + (∑' s : ℕ, F₁ j s) + (∑' s : ℕ, F₂ j s) := fun j hj ↦ by
      have hbd := shortStep_mem_Icc (hl k hk) (Finset.mem_range.mp hj)
      set N₁ := 2 ^ k + j * 2 ^ (k - l)
      set N₂ := 2 ^ k + (j + 1) * 2 ^ (k - l)
      have hdiff : A N₂ g m - A N₁ g m =
          (Err k N₂ g m - Err k N₁ g m) +
          (∑ s ∈ R k, if P₁ s k then C₁ s N₂ g m - C₁ s N₁ g m else 0) +
          (∑ s ∈ R k, if P₂ s k then C₂ s N₂ g m - C₂ s N₁ g m else 0) := by
        rw [hdecomp k hk N₂ hbd.2.2.1 hbd.2.2.2, hdecomp k hk N₁ hbd.1 hbd.2.1]
        have hs1 : (∑ s ∈ R k, if P₁ s k then C₁ s N₂ g m else 0) -
            (∑ s ∈ R k, if P₁ s k then C₁ s N₁ g m else 0) =
            ∑ s ∈ R k, if P₁ s k then C₁ s N₂ g m - C₁ s N₁ g m else 0 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
        have hs2 : (∑ s ∈ R k, if P₂ s k then C₂ s N₂ g m else 0) -
            (∑ s ∈ R k, if P₂ s k then C₂ s N₁ g m else 0) =
            ∑ s ∈ R k, if P₂ s k then C₂ s N₂ g m - C₂ s N₁ g m else 0 := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
        linear_combination hs1 + hs2
      have hnorm : ‖A N₂ g m - A N₁ g m‖ ≤
          ‖Err k N₂ g m - Err k N₁ g m‖ +
          (∑ s ∈ R k, if P₁ s k then ‖C₁ s N₂ g m - C₁ s N₁ g m‖ else 0) +
          (∑ s ∈ R k, if P₂ s k then ‖C₂ s N₂ g m - C₂ s N₁ g m‖ else 0) := by
        rw [hdiff]
        have h12' := norm_add_le ((Err k N₂ g m - Err k N₁ g m) +
            ∑ s ∈ R k, if P₁ s k then C₁ s N₂ g m - C₁ s N₁ g m else 0)
          (∑ s ∈ R k, if P₂ s k then C₂ s N₂ g m - C₂ s N₁ g m else 0)
        have h1' := norm_add_le (Err k N₂ g m - Err k N₁ g m)
          (∑ s ∈ R k, if P₁ s k then C₁ s N₂ g m - C₁ s N₁ g m else 0)
        have hn1 :
            ‖∑ s ∈ R k, if P₁ s k then C₁ s N₂ g m - C₁ s N₁ g m else 0‖ ≤
              ∑ s ∈ R k, if P₁ s k then ‖C₁ s N₂ g m - C₁ s N₁ g m‖ else 0 :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp)
        have hn2 :
            ‖∑ s ∈ R k, if P₂ s k then C₂ s N₂ g m - C₂ s N₁ g m else 0‖ ≤
              ∑ s ∈ R k, if P₂ s k then ‖C₂ s N₂ g m - C₂ s N₁ g m‖ else 0 :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp)
        linarith
      have hnn1 :
          0 ≤ ∑ s ∈ R k, if P₁ s k then ‖C₁ s N₂ g m - C₁ s N₁ g m‖ else 0 :=
        Finset.sum_nonneg fun s _ ↦ by split_ifs <;> positivity
      have hnn2 :
          0 ≤ ∑ s ∈ R k, if P₂ s k then ‖C₂ s N₂ g m - C₂ s N₁ g m‖ else 0 :=
        Finset.sum_nonneg fun s _ ↦ by split_ifs <;> positivity
      calc ENNReal.ofReal ‖A N₂ g m - A N₁ g m‖
          ≤ aErr j + (∑ s ∈ R k, F₁ j s) + (∑ s ∈ R k, F₂ j s) := by
            refine (ENNReal.ofReal_le_ofReal hnorm).trans_eq ?_
            rw [ENNReal.ofReal_add (add_nonneg (norm_nonneg _) hnn1) hnn2,
              ENNReal.ofReal_add (norm_nonneg _) hnn1,
              ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ by split_ifs <;> positivity),
              ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ by split_ifs <;> positivity)]
            congr 1
            · congr 1
              exact Finset.sum_congr rfl fun s _ ↦ by
                dsimp only [F₁, N₁, N₂]; split_ifs <;> simp
            · exact Finset.sum_congr rfl fun s _ ↦ by
                dsimp only [F₂, N₁, N₂]; split_ifs <;> simp
        _ ≤ aErr j + (∑' s : ℕ, F₁ j s) + (∑' s : ℕ, F₂ j s) :=
            add_le_add (add_le_add le_rfl (sum_le_tsum (R k))) (sum_le_tsum (R k))
    have hF1 : ∀ s : ℕ, (∑ j ∈ Finset.range (2 ^ l), F₁ j s ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        if P₁ s k then shortScaleLevelSq (C₁ s) k l g m else 0 := fun s ↦ by
      by_cases hp1 : P₁ s k
      · simp only [F₁, hp1, ↓reduceIte]; rfl
      · simp [F₁, hp1, ENNReal.zero_rpow_of_pos h2pos]
    have hF2 : ∀ s : ℕ, (∑ j ∈ Finset.range (2 ^ l), F₂ j s ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        if P₂ s k then shortScaleLevelSq (C₂ s) k l g m else 0 := fun s ↦ by
      by_cases hp2 : P₂ s k
      · simp only [F₂, hp2, ↓reduceIte]; rfl
      · simp [F₂, hp2, ENNReal.zero_rpow_of_pos h2pos]
    calc shortScaleLevelSq A k l g m
        ≤ (∑ j ∈ Finset.range (2 ^ l),
            (aErr j + (∑' s : ℕ, F₁ j s) +
              (∑' s : ℕ, F₂ j s)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          change (∑ j ∈ Finset.range (2 ^ l), _) ^ (1 / 2 : ℝ) ≤ _
          exact ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j hj ↦
            ENNReal.rpow_le_rpow (hstep j hj) (by norm_num)) h12
      _ ≤ (∑ j ∈ Finset.range (2 ^ l),
            (aErr j + ∑' s : ℕ, F₁ j s) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
          (∑ j ∈ Finset.range (2 ^ l), (∑' s : ℕ, F₂ j s) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.Lp_add_le (Finset.range (2 ^ l)) _ _ h21
      _ ≤ shortScaleLevelSq (Err k) k l g m +
          (∑ j ∈ Finset.range (2 ^ l), (∑' s : ℕ, F₁ j s) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
          (∑ j ∈ Finset.range (2 ^ l), (∑' s : ℕ, F₂ j s) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          add_le_add (ENNReal.Lp_add_le (Finset.range (2 ^ l)) aErr _ h21) le_rfl
      _ ≤ shortScaleLevelSq (Err k) k l g m +
          (∑' s : ℕ, if P₁ s k then shortScaleLevelSq (C₁ s) k l g m else 0) +
          (∑' s : ℕ, if P₂ s k then shortScaleLevelSq (C₂ s) k l g m else 0) := by
          refine add_le_add (add_le_add le_rfl ?_) ?_
          · exact (l2_range_tsum_le (2 ^ l) F₁).trans_eq (tsum_congr hF1)
          · exact (l2_range_tsum_le (2 ^ l) F₂).trans_eq (tsum_congr hF2)
  let uE : ℕ → ℝ≥0∞ := S_hi.indicator fun k ↦ shortScaleLevelSq (Err k) k l g m
  let G₁ : ℕ → ℕ → ℝ≥0∞ := fun k s ↦
    (S_hi ∩ {k | P₁ s k}).indicator (fun k ↦ shortScaleLevelSq (C₁ s) k l g m) k
  let G₂ : ℕ → ℕ → ℝ≥0∞ := fun k s ↦
    (S_hi ∩ {k | P₂ s k}).indicator (fun k ↦ shortScaleLevelSq (C₂ s) k l g m) k
  have hk_ptw : ∀ k : ℕ,
      S_hi.indicator (fun k ↦ shortScaleLevelSq A k l g m ^ (2 : ℝ)) k ≤
        (uE k + (∑' s : ℕ, G₁ k s) + (∑' s : ℕ, G₂ k s)) ^ (2 : ℝ) := fun k ↦ by
    by_cases hk : k ∈ S_hi
    · rw [Set.indicator_of_mem hk]
      refine ENNReal.rpow_le_rpow ((hscale k hk).trans_eq ?_) (by norm_num)
      have he1 : uE k = shortScaleLevelSq (Err k) k l g m := Set.indicator_of_mem hk _
      have hg1 : ∀ s : ℕ, G₁ k s =
          if P₁ s k then shortScaleLevelSq (C₁ s) k l g m else 0 := fun s ↦ by
        dsimp only [G₁]; by_cases hp1 : P₁ s k
        · have hmem : k ∈ S_hi ∩ {k | P₁ s k} := ⟨hk, hp1⟩
          simp only [Set.indicator_of_mem hmem, hp1, ↓reduceIte]
        · have hnmem : k ∉ S_hi ∩ {k | P₁ s k} := fun h ↦ hp1 h.2
          simp only [Set.indicator_of_notMem hnmem, hp1, ↓reduceIte]
      have hg2 : ∀ s : ℕ, G₂ k s =
          if P₂ s k then shortScaleLevelSq (C₂ s) k l g m else 0 := fun s ↦ by
        dsimp only [G₂]; by_cases hp2 : P₂ s k
        · have hmem : k ∈ S_hi ∩ {k | P₂ s k} := ⟨hk, hp2⟩
          simp only [Set.indicator_of_mem hmem, hp2, ↓reduceIte]
        · have hnmem : k ∉ S_hi ∩ {k | P₂ s k} := fun h ↦ hp2 h.2
          simp only [Set.indicator_of_notMem hnmem, hp2, ↓reduceIte]
      simp_rw [he1, hg1, hg2]
    · rw [Set.indicator_of_notMem hk]; exact bot_le
  have hG_sq : ∀ (C : ℕ → ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ))
      (P : ℕ → ℕ → Prop) (s : ℕ),
      (∑' k : ℕ, ((S_hi ∩ {k | P s k}).indicator
          (fun k ↦ shortScaleLevelSq (C s) k l g m) k) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        shortLevelSq (C s) (S_hi ∩ {k | P s k}) l g m := fun C P s ↦ by
    change _ = (∑' k : ℕ, (S_hi ∩ {k | P s k}).indicator
      (fun k ↦ shortScaleLevelSq (C s) k l g m ^ (2 : ℝ)) k) ^ (1 / 2 : ℝ)
    congr 1; refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ S_hi ∩ {k | P s k} <;> simp [hk, ENNReal.zero_rpow_of_pos h2pos]
  calc shortLevelSq A S_hi l g m
      ≤ (∑' k : ℕ, (uE k + (∑' s : ℕ, G₁ k s) +
            (∑' s : ℕ, G₂ k s)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        change (∑' k : ℕ, _) ^ (1 / 2 : ℝ) ≤ _
        exact ENNReal.rpow_le_rpow (tsum_le_tsum hk_ptw) h12
    _ ≤ (∑' k : ℕ, (uE k + ∑' s : ℕ, G₁ k s) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        (∑' k : ℕ, (∑' s : ℕ, G₂ k s) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        l2_nat_add_le _ _
    _ ≤ (∑' k : ℕ, uE k ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        (∑' k : ℕ, (∑' s : ℕ, G₁ k s) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        (∑' k : ℕ, (∑' s : ℕ, G₂ k s) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        add_le_add (l2_nat_add_le uE _) le_rfl
    _ ≤ (∑' k : ℕ, uE k) +
        (∑' s : ℕ, shortLevelSq (C₁ s) (S_hi ∩ {k | P₁ s k}) l g m) +
        (∑' s : ℕ, shortLevelSq (C₂ s) (S_hi ∩ {k | P₂ s k}) l g m) := by
        refine add_le_add (add_le_add (l2_nat_le_l1 uE) ?_) ?_
        · exact (l2_nat_tsum_le G₁).trans_eq (tsum_congr (hG_sq C₁ P₁))
        · exact (l2_nat_tsum_le G₂).trans_eq (tsum_congr (hG_sq C₂ P₂))

/-! ### 2. Piece-by-Piece Level Bounds for Short $2$-Variation -/

private noncomputable def shortErrOp (d : ℕ) (isPrime : Bool) (M K_init K_dom C_K : ℕ)
    (ρ C_r : ℝ) (k N : ℕ) (f : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) : ℂ :=
  discMult (minorArcRem d isPrime M ρ k N) f m +
    ∑ s ∈ Finset.range (activeShell M k + 1),
      if k < shellBigScale K_init K_dom C_K s then
        discMult (shellMajorA d isPrime M ρ s k N) f m -
          discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) f m
      else
        discMult (shellMajorA d isPrime M ρ s k N) f m -
          discMult (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) f m

private lemma shortLevelSq_low_piece (d : ℕ) (isPrime : Bool) {p : ℝ≥0∞} (hp : 1 < p)
    (hpt : p ≠ ⊤) (k₀ K_init : ℕ) (hK_init : 1 ≤ K_init) {c_tot : ℝ}
    (hc_tot : c_tot ≤ shortStepExp p / 2) (l : ℕ) (g : (Fin d → ℤ) → ℂ) :
    eLpNorm (fun m ↦ ∑ k ∈ Finset.Ico (max k₀ l) (max K_init (shortCutoff p l)),
        shortScaleLevelSq (arithAvg d isPrime) k l g m) p Measure.count ≤
      ENNReal.ofReal ((8 + 2 * (K_init : ℝ) ^ 2) * (2 : ℝ) ^ (-c_tot * (l : ℝ))) *
        eLpNorm g p Measure.count := by
  have hp1 : 1 ≤ p := hp.le
  let K_cut : ℕ := max K_init (shortCutoff p l)
  have hsub_ico : Finset.Ico (max k₀ l) K_cut ⊆
      Finset.Ico (max k₀ l) (shortCutoff p l) ∪ Finset.Ico (max k₀ l) K_init := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
    rcases le_total K_init (shortCutoff p l) with hle | hle
    · left; exact ⟨h1, by dsimp only [K_cut] at h2; rwa [max_eq_right hle] at h2⟩
    · right; exact ⟨h1, by dsimp only [K_cut] at h2; rwa [max_eq_left hle] at h2⟩
  have hptw_low : ∀ m : Fin d → ℤ,
      (∑ k ∈ Finset.Ico (max k₀ l) K_cut,
        shortScaleLevelSq (arithAvg d isPrime) k l g m) ≤
      (∑ k ∈ Finset.Ico (max k₀ l) (shortCutoff p l),
          shortScaleLevelSq (arithAvg d isPrime) k l g m) +
      (∑ k ∈ Finset.Ico (max k₀ l) K_init,
          shortScaleLevelSq (arithAvg d isPrime) k l g m) := fun m ↦ by
    let A₁ := Finset.Ico (max k₀ l) (shortCutoff p l)
    let A₂ := Finset.Ico (max k₀ l) K_init
    have hun : A₁ ∪ A₂ = A₁ ∪ (A₂ \ A₁) := (Finset.union_sdiff_self_eq_union).symm
    calc ∑ k ∈ Finset.Ico (max k₀ l) K_cut, shortScaleLevelSq (arithAvg d isPrime) k l g m
        ≤ ∑ k ∈ A₁ ∪ A₂, shortScaleLevelSq (arithAvg d isPrime) k l g m :=
          Finset.sum_le_sum_of_subset hsub_ico
      _ = (∑ k ∈ A₁, shortScaleLevelSq (arithAvg d isPrime) k l g m) +
          (∑ k ∈ A₂ \ A₁, shortScaleLevelSq (arithAvg d isPrime) k l g m) := by
          rw [hun, Finset.sum_union Finset.disjoint_sdiff]
      _ ≤ (∑ k ∈ A₁, shortScaleLevelSq (arithAvg d isPrime) k l g m) +
          (∑ k ∈ A₂, shortScaleLevelSq (arithAvg d isPrime) k l g m) :=
          add_le_add le_rfl (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
  have hlow1 : eLpNorm (fun m ↦ ∑ k ∈ Finset.Ico (max k₀ l) (shortCutoff p l),
        shortScaleLevelSq (arithAvg d isPrime) k l g m) p Measure.count ≤
      ENNReal.ofReal (8 * (2 : ℝ) ^ (-(shortStepExp p / 2 * (l : ℝ)))) *
        eLpNorm g p Measure.count := by
    cases isPrime
    · have heq : arithAvg d false = polyLatticeAvg d := funext₂ (arithAvg_false d)
      rw [heq]; exact eLpNorm_shortLevelSq_low_poly_le hp hpt g
    · have heq : arithAvg d true = vonMangoldtLatticeAvg d := funext₂ (arithAvg_true d)
      rw [heq]; exact eLpNorm_shortLevelSq_low_vonMangoldt_le hp hpt g
  have hlow2 : eLpNorm (fun m ↦ ∑ k ∈ Finset.Ico (max k₀ l) K_init,
        shortScaleLevelSq (arithAvg d isPrime) k l g m) p Measure.count ≤
      ENNReal.ofReal (2 * (K_init : ℝ) ^ 2 * (2 : ℝ) ^ (-(shortStepExp p * (l : ℝ)))) *
        eLpNorm g p Measure.count := by
    refine (eLpNorm_finset_sum_ennreal_le_count hp1 _ _).trans ?_
    have hterm : ∀ k ∈ Finset.Ico (max k₀ l) K_init,
        eLpNorm (shortScaleLevelSq (arithAvg d isPrime) k l g) p Measure.count ≤
          ENNReal.ofReal (2 * (K_init : ℝ) * (2 : ℝ) ^ (-(shortStepExp p * (l : ℝ)))) *
            eLpNorm g p Measure.count := fun k hk ↦ by
      have hk' := Finset.mem_Ico.mp hk
      have hlk : l ≤ k := (le_max_right k₀ l).trans hk'.1
      cases isPrime
      · have heq : arithAvg d false = polyLatticeAvg d := funext₂ (arithAvg_false d)
        rw [heq]
        refine (eLpNorm_shortScaleLevelSq_poly_le hlk hp hpt g).trans ?_
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have hK1 : (1 : ℝ) ≤ (K_init : ℝ) := by exact_mod_cast hK_init
        have hpow_nn : 0 ≤ (2 : ℝ) ^ (-(shortStepExp p * (l : ℝ))) := by positivity
        nlinarith
      · have heq : arithAvg d true = vonMangoldtLatticeAvg d := funext₂ (arithAvg_true d)
        rw [heq]
        refine (eLpNorm_shortScaleLevelSq_vonMangoldt_le hlk hp hpt g).trans ?_
        gcongr; exact_mod_cast Nat.succ_le_of_lt hk'.2
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hcard : ((Finset.Ico (max k₀ l) K_init).card : ℝ) ≤ (K_init : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le _ _
    calc ((Finset.Ico (max k₀ l) K_init).card : ℝ) *
          (2 * (K_init : ℝ) * (2 : ℝ) ^ (-(shortStepExp p * (l : ℝ))))
        ≤ (K_init : ℝ) *
            (2 * (K_init : ℝ) * (2 : ℝ) ^ (-(shortStepExp p * (l : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (K_init : ℝ) ^ 2 * (2 : ℝ) ^ (-(shortStepExp p * (l : ℝ))) := by ring
  have hdec1 : (2 : ℝ) ^ (-(shortStepExp p / 2 * (l : ℝ))) ≤
      (2 : ℝ) ^ (-c_tot * (l : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) l])
  have hdec2 : (2 : ℝ) ^ (-(shortStepExp p * (l : ℝ))) ≤
      (2 : ℝ) ^ (-c_tot * (l : ℝ)) := by
    have hesp : 0 < shortStepExp p := shortStepExp_pos hp hpt
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) l])
  calc eLpNorm (fun m ↦ ∑ k ∈ Finset.Ico (max k₀ l) K_cut,
          shortScaleLevelSq (arithAvg d isPrime) k l g m) p Measure.count
      ≤ eLpNorm (fun m ↦
          (∑ k ∈ Finset.Ico (max k₀ l) (shortCutoff p l),
            shortScaleLevelSq (arithAvg d isPrime) k l g m) +
          (∑ k ∈ Finset.Ico (max k₀ l) K_init,
            shortScaleLevelSq (arithAvg d isPrime) k l g m)) p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun m ↦ by
          simpa only [eNorm_eq_self] using hptw_low m
    _ ≤ ENNReal.ofReal (8 * (2 : ℝ) ^ (-(shortStepExp p / 2 * (l : ℝ)))) *
          eLpNorm g p Measure.count +
        ENNReal.ofReal (2 * (K_init : ℝ) ^ 2 * (2 : ℝ) ^ (-(shortStepExp p * (l : ℝ)))) *
          eLpNorm g p Measure.count :=
        (eLpNorm_add_ennreal_le hp1 _ _).trans (add_le_add hlow1 hlow2)
    _ ≤ ENNReal.ofReal ((8 + 2 * (K_init : ℝ) ^ 2) * (2 : ℝ) ^ (-c_tot * (l : ℝ))) *
          eLpNorm g p Measure.count := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h8 := mul_le_mul_of_nonneg_left hdec1 (by norm_num : (0 : ℝ) ≤ 8)
        have hK := mul_le_mul_of_nonneg_left hdec2 (by positivity : 0 ≤ 2 * (K_init : ℝ) ^ 2)
        linarith

private lemma shortLevelSq_err_piece (d : ℕ) (isPrime : Bool) {p : ℝ≥0∞} (hp : 1 < p)
    (hpt : p ≠ ⊤) (M K_init K_dom C_K : ℕ) {ρ C_r c_s B_err C_err C_tail c_tot : ℝ}
    (hB_err : 2 ≤ B_err) (hc_s : 0 < c_s) (hC_err : 0 < C_err) (hC_tail_pos : 0 < C_tail)
    (hc_tot1 : c_tot ≤ 1)
    (hC_tail : ∀ l : ℕ, 2 * (2 : ℝ) ^ l *
      (∑' k : ℕ, if shortCutoff p l ≤ k then (k : ℝ) ^ (-B_err) else 0) ≤
        C_tail * (2 : ℝ) ^ (-(l : ℝ)))
    (hProp6_min : ∀ k N : ℕ, K_init ≤ k → 2 ^ k ≤ N → N ≤ 2 ^ (k + 1) →
      ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
        eLpNorm (discMult (minorArcRem d isPrime M ρ k N) f) p Measure.count ≤
          ENNReal.ofReal (C_err * (k : ℝ) ^ (-B_err)) * eLpNorm f p Measure.count)
    (hProp6_rs : ∀ k s N : ℕ, K_init ≤ k → s ≤ activeShell M k → 2 ^ k ≤ N → N ≤ 2 ^ (k + 1) →
      ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
        eLpNorm (discMult (shellMajorA d isPrime M ρ s k N) f -
            discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) f)
            p Measure.count ≤
          ENNReal.ofReal (C_err * (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-B_err)) *
            eLpNorm f p Measure.count)
    (hProp6_rbig : ∀ k s N : ℕ, shellBigScale K_init K_dom C_K s ≤ k →
      2 ^ k ≤ N → N ≤ 2 ^ (k + 1) →
      ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
        eLpNorm (discMult (shellMajorA d isPrime M ρ s k N) f -
            discMult (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) f)
            p Measure.count ≤
          ENNReal.ofReal (C_err * (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-B_err)) *
            eLpNorm f p Measure.count)
    (l : ℕ) (S_hi : Set ℕ) (hShi_l : ∀ k ∈ S_hi, l ≤ k) (hShi_Kinit : ∀ k ∈ S_hi, K_init ≤ k)
    (hShi_cut : ∀ k ∈ S_hi, shortCutoff p l ≤ k)
    (g : (Fin d → ℤ) → ℂ) (hg : g.support.Finite) :
    eLpNorm (fun m ↦ ∑' k : ℕ,
        S_hi.indicator (fun k ↦
          shortScaleLevelSq (shortErrOp d isPrime M K_init K_dom C_K ρ C_r k) k l g m) k)
        p Measure.count ≤
      ENNReal.ofReal (C_err * (1 + 1 / (1 - (2 : ℝ) ^ (-c_s))) * C_tail *
          (2 : ℝ) ^ (-c_tot * (l : ℝ))) * eLpNorm g p Measure.count := by
  have hp1 : 1 ≤ p := hp.le
  have h2_ofReal : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hden_cs : 0 < 1 - (2 : ℝ) ^ (-c_s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc_s))
  let C_err' : ℝ := C_err * (1 + 1 / (1 - (2 : ℝ) ^ (-c_s)))
  have hC_err' : 0 < C_err' := by dsimp only [C_err']; positivity
  let K_big : ℕ → ℕ := shellBigScale K_init K_dom C_K
  let Err_k := shortErrOp d isPrime M K_init K_dom C_K ρ C_r
  have hErr_N : ∀ k ∈ S_hi, ∀ N : ℕ, 2 ^ k ≤ N → N ≤ 2 ^ (k + 1) →
      eLpNorm (Err_k k N g) p Measure.count ≤
        ENNReal.ofReal (C_err' * (k : ℝ) ^ (-B_err)) * eLpNorm g p Measure.count := by
    intro k hk N hNlo hNhi
    have hk_init : K_init ≤ k := hShi_Kinit k hk
    have hmin := hProp6_min k N hk_init hNlo hNhi g hg
    have hsum_A : eLpNorm (fun m ↦ ∑ s ∈ Finset.range (activeShell M k + 1),
          if k < K_big s then
            discMult (shellMajorA d isPrime M ρ s k N) g m -
              discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) g m
          else
            discMult (shellMajorA d isPrime M ρ s k N) g m -
              discMult
                (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) g m)
          p Measure.count ≤
        ENNReal.ofReal (C_err * (k : ℝ) ^ (-B_err) / (1 - (2 : ℝ) ^ (-c_s))) *
          eLpNorm g p Measure.count := by
      refine (eLpNorm_finset_sum_le_count hp1 _ _).trans ?_
      have hterm_s : ∀ s ∈ Finset.range (activeShell M k + 1),
          eLpNorm (fun m ↦ if k < K_big s then
              discMult (shellMajorA d isPrime M ρ s k N) g m -
                discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) g m
            else discMult (shellMajorA d isPrime M ρ s k N) g m -
                discMult
                  (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) g m)
            p Measure.count ≤
          ENNReal.ofReal (C_err * (k : ℝ) ^ (-B_err) * (2 : ℝ) ^ (-c_s * (s : ℝ))) *
            eLpNorm g p Measure.count := fun s hs ↦ by
        have hmul_eq : C_err * (2 : ℝ) ^ (-c_s * (s : ℝ)) * (k : ℝ) ^ (-B_err) =
            C_err * (k : ℝ) ^ (-B_err) * (2 : ℝ) ^ (-c_s * (s : ℝ)) := by ring
        by_cases hlt : k < K_big s
        · simp only [hlt, ↓reduceIte]
          change eLpNorm (discMult (shellMajorA d isPrime M ρ s k N) g -
              discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) g)
              p Measure.count ≤ _
          simpa only [hmul_eq] using
            hProp6_rs k s N hk_init (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hNlo hNhi g hg
        · simp only [hlt, ↓reduceIte]
          change eLpNorm (discMult (shellMajorA d isPrime M ρ s k N) g -
              discMult (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) g)
              p Measure.count ≤ _
          simpa only [hmul_eq] using hProp6_rbig k s N (not_lt.mp hlt) hNlo hNhi g hg
      calc ∑ s ∈ Finset.range (activeShell M k + 1), _
          ≤ ∑ s ∈ Finset.range (activeShell M k + 1),
              ENNReal.ofReal (C_err * (k : ℝ) ^ (-B_err) * (2 : ℝ) ^ (-c_s * (s : ℝ))) *
                eLpNorm g p Measure.count := Finset.sum_le_sum hterm_s
        _ = (∑ s ∈ Finset.range (activeShell M k + 1),
              ENNReal.ofReal (C_err * (k : ℝ) ^ (-B_err) * (2 : ℝ) ^ (-c_s * (s : ℝ)))) *
                eLpNorm g p Measure.count := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑' s : ℕ,
              ENNReal.ofReal (C_err * (k : ℝ) ^ (-B_err) * (2 : ℝ) ^ (-c_s * (s : ℝ)))) *
                eLpNorm g p Measure.count :=
              mul_le_mul_left (sum_le_tsum _) _
        _ = ENNReal.ofReal (C_err * (k : ℝ) ^ (-B_err) / (1 - (2 : ℝ) ^ (-c_s))) *
              eLpNorm g p Measure.count := by
              rw [geom_tsum_ennreal (by positivity) hc_s]
    have hfun : Err_k k N g = discMult (minorArcRem d isPrime M ρ k N) g +
        fun m ↦ ∑ s ∈ Finset.range (activeShell M k + 1),
          if k < K_big s then
            discMult (shellMajorA d isPrime M ρ s k N) g m -
              discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) g m
          else discMult (shellMajorA d isPrime M ρ s k N) g m -
            discMult
              (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) g m := rfl
    rw [hfun]
    refine (eLpNorm_add_le hp1).trans ((add_le_add hmin hsum_A).trans_eq ?_)
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; dsimp only [C_err']; ring
  have hErr_k : ∀ k : ℕ,
      eLpNorm (fun m ↦ S_hi.indicator (fun k ↦ shortScaleLevelSq (Err_k k) k l g m) k)
        p Measure.count ≤
      ENNReal.ofReal (C_err' * (2 * (2 : ℝ) ^ l *
        if shortCutoff p l ≤ k then (k : ℝ) ^ (-B_err) else 0)) *
        eLpNorm g p Measure.count := fun k ↦ by
    by_cases hk : k ∈ S_hi
    · simp only [Set.indicator_of_mem hk, hShi_cut k hk, ↓reduceIte]
      have hsc : ∀ m : Fin d → ℤ, shortScaleLevelSq (Err_k k) k l g m ≤
          ∑ j ∈ Finset.range (2 ^ l),
            (ENNReal.ofReal ‖Err_k k (2 ^ k + (j + 1) * 2 ^ (k - l)) g m‖ +
              ENNReal.ofReal ‖Err_k k (2 ^ k + j * 2 ^ (k - l)) g m‖) := fun m ↦ by
        change (∑ j ∈ Finset.range (2 ^ l), _) ^ (1 / 2 : ℝ) ≤ _
        refine (l2_finset_le_l1 _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
      calc eLpNorm (shortScaleLevelSq (Err_k k) k l g) p Measure.count
          ≤ eLpNorm (fun m ↦ ∑ j ∈ Finset.range (2 ^ l),
              (ENNReal.ofReal ‖Err_k k (2 ^ k + (j + 1) * 2 ^ (k - l)) g m‖ +
                ENNReal.ofReal ‖Err_k k (2 ^ k + j * 2 ^ (k - l)) g m‖)) p Measure.count :=
            eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun m ↦ by
              simpa only [eNorm_eq_self] using hsc m
        _ ≤ ∑ j ∈ Finset.range (2 ^ l),
              eLpNorm (fun m ↦
                ENNReal.ofReal ‖Err_k k (2 ^ k + (j + 1) * 2 ^ (k - l)) g m‖ +
                ENNReal.ofReal ‖Err_k k (2 ^ k + j * 2 ^ (k - l)) g m‖) p Measure.count :=
            eLpNorm_finset_sum_ennreal_le_count hp1 _ _
        _ ≤ ∑ _j ∈ Finset.range (2 ^ l),
              (ENNReal.ofReal (C_err' * (k : ℝ) ^ (-B_err)) * eLpNorm g p Measure.count +
              ENNReal.ofReal (C_err' * (k : ℝ) ^ (-B_err)) * eLpNorm g p Measure.count) := by
            refine Finset.sum_le_sum fun j hj ↦ (eLpNorm_add_ennreal_le hp1 _ _).trans ?_
            have hbd := shortStep_mem_Icc (hShi_l k hk) (Finset.mem_range.mp hj)
            rw [eLpNorm_ofReal_norm_eq p, eLpNorm_ofReal_norm_eq p]
            exact add_le_add (hErr_N k hk _ hbd.2.2.1 hbd.2.2.2) (hErr_N k hk _ hbd.1 hbd.2.1)
        _ = ENNReal.ofReal (C_err' * (2 * (2 : ℝ) ^ l * (k : ℝ) ^ (-B_err))) *
              eLpNorm g p Measure.count := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← two_mul, ← mul_assoc,
              ← mul_assoc, ← ENNReal.ofReal_natCast (2 ^ l), h2_ofReal,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; push_cast; ring
    · have h0 :
          (fun m ↦ S_hi.indicator (fun k ↦ shortScaleLevelSq (Err_k k) k l g m) k) = 0 :=
        funext fun m ↦ Set.indicator_of_notMem hk _
      rw [h0, eLpNorm_zero]; exact bot_le
  have hcut1 : 1 ≤ shortCutoff p l := by have := two_le_shortCutoff p l; omega
  have hsumm : Summable fun k : ℕ ↦
      if shortCutoff p l ≤ k then (k : ℝ) ^ (-B_err) else 0 :=
    (tsum_nat_rpow_neg_tail_le hcut1 hB_err).1
  have hdecA : (2 : ℝ) ^ (-(l : ℝ)) ≤ (2 : ℝ) ^ (-c_tot * (l : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) l])
  calc eLpNorm (fun m ↦ ∑' k : ℕ,
          S_hi.indicator (fun k ↦ shortScaleLevelSq (Err_k k) k l g m) k) p Measure.count
      ≤ ∑' k : ℕ, eLpNorm (fun m ↦ S_hi.indicator
          (fun k ↦ shortScaleLevelSq (Err_k k) k l g m) k) p Measure.count :=
        eLpNorm_tsum_le_count hp1 hpt _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C_err' * (2 * (2 : ℝ) ^ l *
          if shortCutoff p l ≤ k then (k : ℝ) ^ (-B_err) else 0)) *
          eLpNorm g p Measure.count := tsum_le_tsum hErr_k
    _ = (∑' k : ℕ, ENNReal.ofReal (C_err' * (2 * (2 : ℝ) ^ l *
          if shortCutoff p l ≤ k then (k : ℝ) ^ (-B_err) else 0))) *
          eLpNorm g p Measure.count := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (C_err' * (2 * (2 : ℝ) ^ l *
          ∑' k : ℕ, if shortCutoff p l ≤ k then (k : ℝ) ^ (-B_err) else 0)) *
          eLpNorm g p Measure.count := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs <;> positivity)
            ((hsumm.mul_left _).mul_left _), tsum_mul_left, tsum_mul_left]
    _ ≤ ENNReal.ofReal (C_err' * C_tail * (2 : ℝ) ^ (-c_tot * (l : ℝ))) *
          eLpNorm g p Measure.count := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        calc C_err' * (2 * (2 : ℝ) ^ l *
                ∑' k : ℕ, if shortCutoff p l ≤ k then (k : ℝ) ^ (-B_err) else 0)
            ≤ C_err' * (C_tail * (2 : ℝ) ^ (-(l : ℝ))) :=
              mul_le_mul_of_nonneg_left (hC_tail l) hC_err'.le
          _ ≤ C_err' * C_tail * (2 : ℝ) ^ (-c_tot * (l : ℝ)) := by
              rw [← mul_assoc C_err' C_tail]
              exact mul_le_mul_of_nonneg_left hdecA (mul_nonneg hC_err'.le hC_tail_pos.le)

private lemma shortLevelSq_mid_piece (d : ℕ) (isPrime : Bool) {p : ℝ≥0∞} (hp : 1 < p)
    (hpt : p ≠ ⊤) (M K_init K_dom C_K : ℕ) {ρ C_r c_G C_G C_iw_sh c_iw_sh c_tot : ℝ}
    {C_iw : ℝ≥0} {q₀ q₁ : ℝ≥0∞}
    (hC_r : 0 < C_r) (hc_G : 0 < c_G) (hC_G : 0 < C_G) (hC_iw_sh : 0 < C_iw_sh)
    (hc_tot : c_tot ≤ c_iw_sh)
    (hC_sh_iw : ∀ {r : ℝ}, 0 < r → ∀ (l M_v : ℕ) (kOf jOf : Fin M_v → ℕ),
      (∀ i, l ≤ kOf i ∧ jOf i < 2 ^ l) → Function.Injective (fun i ↦ (kOf i, jOf i)) →
      ∀ q' ∈ ({q₀, q₁} : Finset ℝ≥0∞),
      ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
        Integrable (contFourier F) volume →
        eLpNorm (fun x ↦ Real.sqrt (∑ i : Fin M_v,
          ‖contMult (fun β ↦ (contPolyMult d ((2 ^ kOf i + (jOf i + 1) * 2 ^ (kOf i - l) : ℕ) : ℝ)
              β - contPolyMult d ((2 ^ kOf i + jOf i * 2 ^ (kOf i - l) : ℕ) : ℝ) β) *
            smoothBump d r β) F x‖ ^ 2)) q' volume ≤
          ENNReal.ofReal (C_iw_sh * (2 : ℝ) ^ (-c_iw_sh * (l : ℝ))) * eLpNorm F q' volume)
    (hProp2 : ∀ s : ℕ, ∀ {M_v : ℕ} {m : Fin M_v → (Fin d → ℝ) → ℂ} {A : ℝ≥0},
      (∀ j, AEStronglyMeasurable (m j) volume) →
      (∀ j, ∃ B : ℝ, ∀ ξ, ‖m j ξ‖ ≤ B) →
      (∀ j ξ, ξ ∉ symmCube d (2 * shellRadius (1 / 16) C_r ρ s) → m j ξ = 0) →
      (∀ q' ∈ ({q₀, q₁} : Finset ℝ≥0∞),
        ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
          Integrable (contFourier F) volume →
          eLpNorm (fun x ↦ Real.sqrt (∑ j : Fin M_v, ‖contMult (m j) F x‖ ^ 2)) q' volume ≤
            (A : ℝ≥0∞) * eLpNorm F q' volume) →
      ∀ {h : (Fin d → ℤ) → ℂ}, (Summable fun n : Fin d → ℤ ↦ ‖h n‖) →
        eLpNorm (fun n ↦ Real.sqrt (∑ j : Fin M_v,
          ‖discMult (multiFreqMult (iwSet d (2 ^ s) ρ) (m j)) h n‖ ^ 2)) p Measure.count ≤
          ((C_iw * A : ℝ≥0) : ℝ≥0∞) * eLpNorm h p Measure.count)
    (hProp3_1 : ∀ s : ℕ, ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
      eLpNorm (discMult (shellGaussMult d isPrime ρ s (2 * shellRadius (1 / 16) C_r ρ s)) f)
          p Measure.count ≤
        ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm f p Measure.count)
    (hProp4_1 : ∀ s N : ℕ, ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite → ∀ n : Fin d → ℤ,
      discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) f n =
        discMult (multiFreqMult (iwSet d (2 ^ s) ρ)
          (fun β ↦ contPolyMult d (N : ℝ) β * smoothBump d (shellRadius (1 / 16) C_r ρ s) β))
          (discMult (shellGaussMult d isPrime ρ s (2 * shellRadius (1 / 16) C_r ρ s)) f) n)
    (l : ℕ) (S_hi : Set ℕ) (hShi_l : ∀ k ∈ S_hi, l ≤ k)
    (g : (Fin d → ℤ) → ℂ) (hg : g.support.Finite) :
    eLpNorm (fun m ↦ ∑' s : ℕ,
        shortLevelSq
          (fun N f ↦ discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) f)
          (S_hi ∩ {k | shellStart M s ≤ k ∧ k < shellBigScale K_init K_dom C_K s}) l g m)
        p Measure.count ≤
      ENNReal.ofReal (((C_iw : ℝ) * C_iw_sh * C_G / (1 - (2 : ℝ) ^ (-c_G))) *
          (2 : ℝ) ^ (-c_tot * (l : ℝ))) * eLpNorm g p Measure.count := by
  classical
  have hp1 : 1 ≤ p := hp.le
  have hden_cG : 0 < 1 - (2 : ℝ) ^ (-c_G) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc_G))
  let K_big : ℕ → ℕ := shellBigScale K_init K_dom C_K
  let C_rs : ℕ → ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ) :=
    fun s N f ↦ discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) f
  let P₁ : ℕ → ℕ → Prop := fun s k ↦ shellStart M s ≤ k ∧ k < K_big s
  let C_mid : ℝ := (C_iw : ℝ) * C_iw_sh * C_G / (1 - (2 : ℝ) ^ (-c_G))
  have hshellB : ∀ s : ℕ,
      eLpNorm (shortLevelSq (C_rs s) (S_hi ∩ {k | P₁ s k}) l g) p Measure.count ≤
        ENNReal.ofReal ((C_iw : ℝ) * C_iw_sh * C_G * (2 : ℝ) ^ (-c_iw_sh * (l : ℝ)) *
          (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm g p Measure.count := fun s ↦ by
    let r_s : ℝ := shellRadius (1 / 16) C_r ρ s
    have hr_s : 0 < r_s := shellRadius_pos (by norm_num) C_r ρ s
    have hr_s16 : r_s ≤ 1 / 16 := shellRadius_le (by norm_num) hC_r.le (ρ := ρ) s
    let h_s : (Fin d → ℤ) → ℂ := discMult (shellGaussMult d isPrime ρ s (2 * r_s)) g
    have hh_s : Summable fun n : Fin d → ℤ ↦ ‖h_s n‖ :=
      summable_norm_discMult_shellGaussMult isPrime ρ s (by positivity) (by linarith) hg
    let S_mid : Finset ℕ :=
      (Finset.range (K_big s)).filter (fun k ↦ k ∈ S_hi ∧ shellStart M s ≤ k)
    have hSmid_mem : ∀ k : ℕ, k ∈ S_mid ↔ k ∈ S_hi ∩ {k | P₁ s k} := fun k ↦ by
      simp only [S_mid, P₁, Finset.mem_filter, Finset.mem_range, Set.mem_inter_iff]
      change (k < K_big s ∧ k ∈ S_hi ∧ shellStart M s ≤ k) ↔
        k ∈ S_hi ∧ shellStart M s ≤ k ∧ k < K_big s
      tauto
    let Pset : Finset (ℕ × ℕ) := S_mid ×ˢ Finset.range (2 ^ l)
    let M_v : ℕ := Pset.card
    let e : Pset ≃ Fin M_v := (Fintype.equivFin Pset).trans (finCongr (Fintype.card_coe Pset))
    let kOf : Fin M_v → ℕ := fun i ↦ (e.symm i).1.1
    let jOf : Fin M_v → ℕ := fun i ↦ (e.symm i).1.2
    have hRange : ∀ i : Fin M_v, l ≤ kOf i ∧ jOf i < 2 ^ l := fun i ↦ by
      have hi := Finset.mem_product.mp (e.symm i).2
      exact ⟨hShi_l _ ((hSmid_mem _).mp hi.1).1, Finset.mem_range.mp hi.2⟩
    have hInj : Function.Injective (fun i : Fin M_v ↦ (kOf i, jOf i)) := fun i₁ i₂ hEq ↦
      e.symm.injective (Subtype.ext (Prod.ext (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)))
    let mP : ℕ → (Fin d → ℝ) → ℂ :=
      fun N β ↦ contPolyMult d (N : ℝ) β * smoothBump d r_s β
    let mDiff : Fin M_v → (Fin d → ℝ) → ℂ := fun i β ↦
      (contPolyMult d ((2 ^ kOf i + (jOf i + 1) * 2 ^ (kOf i - l) : ℕ) : ℝ) β -
        contPolyMult d ((2 ^ kOf i + jOf i * 2 ^ (kOf i - l) : ℕ) : ℝ) β) *
        smoothBump d r_s β
    have hsupp_rs : ∀ (c : ℂ) (β : Fin d → ℝ),
        (∃ a : Fin d, 2 * r_s ≤ |β a|) → c * smoothBump d r_s β = 0 := fun c β h ↦ by
      rw [smoothBump_eq_zero hr_s h, mul_zero]
    have hsupp_half : ∀ (c : ℂ) (β : Fin d → ℝ),
        (∃ a : Fin d, (1 / 2 : ℝ) ≤ |β a|) → c * smoothBump d r_s β = 0 :=
      fun c β ⟨a, ha⟩ ↦ hsupp_rs c β ⟨a, by linarith⟩
    have hP_mb : ∀ N : ℕ,
        AEStronglyMeasurable (multiFreqMult (iwSet d (2 ^ s) ρ) (mP N))
          (volume.restrict (unitCube d)) ∧
        ∃ B : ℝ, ∀ᵐ ξ ∂(volume.restrict (unitCube d)),
          ‖multiFreqMult (iwSet d (2 ^ s) ρ) (mP N) ξ‖ ≤ B := fun N ↦
      unitCube_props_of_multiFreq (iwSet d (2 ^ s) ρ) (R := 2 * r_s) (B := 1)
        ((continuous_contPolyMult d _).mul (continuous_smoothBump d r_s)).aestronglyMeasurable
        (norm_contPoly_mul_smoothBump_le_one d _ r_s) (fun β h ↦ hsupp_rs _ β h)
    have hdiff_op : ∀ (i : Fin M_v) (n : Fin d → ℤ),
        C_rs s (2 ^ kOf i + (jOf i + 1) * 2 ^ (kOf i - l)) g n -
          C_rs s (2 ^ kOf i + jOf i * 2 ^ (kOf i - l)) g n =
        discMult (multiFreqMult (iwSet d (2 ^ s) ρ) (mDiff i)) h_s n := fun i n ↦ by
      set N₁ := 2 ^ kOf i + jOf i * 2 ^ (kOf i - l)
      set N₂ := 2 ^ kOf i + (jOf i + 1) * 2 ^ (kOf i - l)
      dsimp only [C_rs]
      rw [hProp4_1 s N₂ g hg n, hProp4_1 s N₁ g hg n]
      have hmeq : multiFreqMult (iwSet d (2 ^ s) ρ) (mDiff i) = fun ξ ↦
          multiFreqMult (iwSet d (2 ^ s) ρ) (mP N₂) ξ -
          multiFreqMult (iwSet d (2 ^ s) ρ) (mP N₁) ξ := by
        ext ξ
        change ∑ θ ∈ iwSet d (2 ^ s) ρ,
            periodize 1 (mDiff i) (fun a ↦ ξ a - (θ a : ℝ)) =
          (∑ θ ∈ iwSet d (2 ^ s) ρ,
            periodize 1 (mP N₂) (fun a ↦ ξ a - (θ a : ℝ))) -
          (∑ θ ∈ iwSet d (2 ^ s) ρ,
            periodize 1 (mP N₁) (fun a ↦ ξ a - (θ a : ℝ)))
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        have h1 : mDiff i = fun β ↦ mP N₂ β - mP N₁ β :=
          funext fun β ↦ by dsimp only [mDiff, mP, N₁, N₂]; ring
        rw [h1]
        exact periodize_sub_of_supp (Q := 1) zero_lt_one (fun β h ↦ hsupp_half _ β h)
          (fun β h ↦ hsupp_half _ β h) _
      obtain ⟨B₁, hB₁⟩ := (hP_mb N₂).2
      obtain ⟨B₂, hB₂⟩ := (hP_mb N₁).2
      rw [hmeq]
      exact (discMult_sub_mult (hP_mb N₂).1 hB₁ (hP_mb N₁).1 hB₂ hh_s n).symm
    have hptw_eq : ∀ n : Fin d → ℤ,
        shortLevelSq (C_rs s) (S_hi ∩ {k | P₁ s k}) l g n =
          ‖Real.sqrt (∑ i : Fin M_v,
            ‖discMult (multiFreqMult (iwSet d (2 ^ s) ρ) (mDiff i)) h_s n‖ ^ 2)‖ₑ := fun n ↦ by
      change (∑' k : ℕ, (S_hi ∩ {k | P₁ s k}).indicator
          (fun k ↦ shortScaleLevelSq (C_rs s) k l g n ^ (2 : ℝ)) k) ^ (1 / 2 : ℝ) = _
      rw [tsum_eq_sum (s := S_mid) fun k hk ↦
        Set.indicator_of_notMem (mt (hSmid_mem k).mpr hk) _]
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      congr 1
      have hsum_k : ∑ k ∈ S_mid, (S_hi ∩ {k | P₁ s k}).indicator
            (fun k ↦ shortScaleLevelSq (C_rs s) k l g n ^ (2 : ℝ)) k =
          ∑ k ∈ S_mid, ∑ j ∈ Finset.range (2 ^ l),
            ENNReal.ofReal ‖C_rs s (2 ^ k + (j + 1) * 2 ^ (k - l)) g n -
              C_rs s (2 ^ k + j * 2 ^ (k - l)) g n‖ ^ (2 : ℝ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Set.indicator_of_mem ((hSmid_mem k).mp hk)]
        change ((∑ j ∈ Finset.range (2 ^ l), _) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = _
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      rw [hsum_k, ← Finset.sum_product']
      refine Finset.sum_bij (fun x hx ↦ e ⟨x, hx⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ hEq ↦ congrArg Subtype.val (e.injective hEq))
        (fun i _ ↦ ⟨(e.symm i).1, (e.symm i).2, by simp⟩) (fun x hx ↦ ?_)
      have h1 : kOf (e ⟨x, hx⟩) = x.1 := by simp [kOf]
      have h2 : jOf (e ⟨x, hx⟩) = x.2 := by simp [jOf]
      rw [← h1, ← h2, hdiff_op, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two]
    have heLp_eq :
        eLpNorm (shortLevelSq (C_rs s) (S_hi ∩ {k | P₁ s k}) l g) p Measure.count =
        eLpNorm (fun n : Fin d → ℤ ↦ Real.sqrt (∑ i : Fin M_v,
          ‖discMult (multiFreqMult (iwSet d (2 ^ s) ρ) (mDiff i)) h_s n‖ ^ 2))
          p Measure.count :=
      le_antisymm
        (eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun n ↦ by
          rw [eNorm_eq_self, hptw_eq n])
        (eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun n ↦ by
          rw [eNorm_eq_self, hptw_eq n])
    let A_nn : ℝ≥0 := ⟨C_iw_sh * (2 : ℝ) ^ (-c_iw_sh * (l : ℝ)), by positivity⟩
    have hA_coe :
        (A_nn : ℝ≥0∞) = ENNReal.ofReal (C_iw_sh * (2 : ℝ) ^ (-c_iw_sh * (l : ℝ))) :=
      ENNReal.ofReal_coe_nnreal.symm
    rw [heLp_eq]
    have hIW := hProp2 s (M_v := M_v) (m := mDiff) (A := A_nn)
      (fun i ↦ (((continuous_contPolyMult d _).sub (continuous_contPolyMult d _)).mul
        (continuous_smoothBump d r_s)).aestronglyMeasurable)
      (fun i ↦ ⟨2, fun β ↦ by
        let N₁ := 2 ^ kOf i + jOf i * 2 ^ (kOf i - l)
        let N₂ := 2 ^ kOf i + (jOf i + 1) * 2 ^ (kOf i - l)
        change ‖(contPolyMult d (N₂ : ℝ) β - contPolyMult d (N₁ : ℝ) β) *
          smoothBump d r_s β‖ ≤ 2
        rw [norm_mul]
        have h2 : ‖contPolyMult d (N₂ : ℝ) β - contPolyMult d (N₁ : ℝ) β‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by
            linarith [norm_contPolyMult_le_one d (N₂ : ℝ) β,
              norm_contPolyMult_le_one d (N₁ : ℝ) β])
        exact (mul_le_mul h2 (norm_smoothBump_le_one d r_s β) (norm_nonneg _)
          (by norm_num)).trans_eq (mul_one 2)⟩)
      (fun i β hβ ↦ by
        have hex : ∃ a : Fin d, 2 * r_s < |β a| := by
          by_contra hall; push Not at hall; exact hβ fun a _ ↦ abs_le.mp (hall a)
        obtain ⟨a, ha⟩ := hex
        exact hsupp_rs _ β ⟨a, ha.le⟩)
      (fun q' hq' F hFc hFi hFhat ↦ by
        rw [hA_coe]
        exact hC_sh_iw hr_s l M_v kOf jOf hRange hInj q' hq' F hFc hFi hFhat)
      hh_s
    calc eLpNorm (fun n ↦ Real.sqrt (∑ i : Fin M_v,
            ‖discMult (multiFreqMult (iwSet d (2 ^ s) ρ) (mDiff i)) h_s n‖ ^ 2))
            p Measure.count
        ≤ ((C_iw * A_nn : ℝ≥0) : ℝ≥0∞) * eLpNorm h_s p Measure.count := hIW
      _ ≤ ((C_iw * A_nn : ℝ≥0) : ℝ≥0∞) *
            (ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))) *
              eLpNorm g p Measure.count) := mul_le_mul_right (hProp3_1 s g hg) _
      _ = ENNReal.ofReal ((C_iw : ℝ) * C_iw_sh * C_G * (2 : ℝ) ^ (-c_iw_sh * (l : ℝ)) *
            (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm g p Measure.count := by
          rw [← mul_assoc, ENNReal.coe_mul, hA_coe, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have hdecB : (2 : ℝ) ^ (-c_iw_sh * (l : ℝ)) ≤ (2 : ℝ) ^ (-c_tot * (l : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) l])
  calc eLpNorm (fun m ↦ ∑' s : ℕ,
          shortLevelSq (C_rs s) (S_hi ∩ {k | P₁ s k}) l g m) p Measure.count
      ≤ ∑' s : ℕ,
          eLpNorm (shortLevelSq (C_rs s) (S_hi ∩ {k | P₁ s k}) l g) p Measure.count :=
        eLpNorm_tsum_le_count hp1 hpt _
    _ ≤ ∑' s : ℕ, ENNReal.ofReal ((C_iw : ℝ) * C_iw_sh * C_G *
          (2 : ℝ) ^ (-c_iw_sh * (l : ℝ)) * (2 : ℝ) ^ (-c_G * (s : ℝ))) *
          eLpNorm g p Measure.count := tsum_le_tsum hshellB
    _ = ENNReal.ofReal (C_mid * (2 : ℝ) ^ (-c_iw_sh * (l : ℝ))) *
          eLpNorm g p Measure.count := by
        rw [ENNReal.tsum_mul_right, geom_tsum_ennreal (by positivity) hc_G]
        congr 2; dsimp only [C_mid]; ring
    _ ≤ ENNReal.ofReal (C_mid * (2 : ℝ) ^ (-c_tot * (l : ℝ))) *
          eLpNorm g p Measure.count := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        exact mul_le_mul_of_nonneg_left hdecB (by dsimp only [C_mid]; positivity)

private lemma shortLevelSq_high_piece (d : ℕ) (isPrime : Bool) {p : ℝ≥0∞} (hp : 1 < p)
    (hpt : p ≠ ⊤) (K_init K_dom C_K : ℕ) {ρ C_r c_G C_G C_per c_per c_tot : ℝ}
    (hC_r : 0 < C_r) (hc_G : 0 < c_G) (hC_G : 0 < C_G) (hC_per_pos : 0 < C_per)
    (hc_tot : c_tot ≤ c_per)
    (hProp1_rad : ∀ s : ℕ,
      2 * shellBigRadius d (1 / 16) (1 / 8) C_r ρ s ≤ 1 / (4 * (shellQ d ρ s : ℝ)))
    (hProp3_2 : ∀ s : ℕ, ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite →
      eLpNorm (discMult (shellGaussMult d isPrime ρ s
            (shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s)) f)
          p Measure.count ≤
        ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm f p Measure.count)
    (hProp4_2 : ∀ s N : ℕ, ∀ f : (Fin d → ℤ) → ℂ, f.support.Finite → ∀ n : Fin d → ℤ,
      discMult (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) f n =
        discMult (periodize (shellQ d ρ s)
          (fun β ↦ contPolyMult d (N : ℝ) β *
            smoothBump d (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) β))
          (discMult (shellGaussMult d isPrime ρ s
            (shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s)) f) n)
    (hC_per : ∀ (Q : ℕ) (r : ℝ), 0 < Q → 0 < r → 2 * r ≤ 1 / (4 * (Q : ℝ)) →
      ∀ (l : ℕ) (S : Set ℕ), (∀ k ∈ S, l ≤ k) →
      ∀ h : (Fin d → ℤ) → ℂ, (Summable fun n : Fin d → ℤ ↦ ‖h n‖) →
        eLpNorm (shortLevelSq (fun N f ↦ discMult (periodize Q (fun β ↦
            contPolyMult d (N : ℝ) β * smoothBump d r β)) f) S l h) p Measure.count ≤
          ENNReal.ofReal (C_per * (2 : ℝ) ^ (-c_per * (l : ℝ))) * eLpNorm h p Measure.count)
    (l : ℕ) (S_hi : Set ℕ) (hShi_l : ∀ k ∈ S_hi, l ≤ k)
    (g : (Fin d → ℤ) → ℂ) (hg : g.support.Finite) :
    eLpNorm (fun m ↦ ∑' s : ℕ,
        shortLevelSq (fun N f ↦
            discMult (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) f)
          (S_hi ∩ {k | shellBigScale K_init K_dom C_K s ≤ k}) l g m) p Measure.count ≤
      ENNReal.ofReal ((C_per * C_G / (1 - (2 : ℝ) ^ (-c_G))) * (2 : ℝ) ^ (-c_tot * (l : ℝ))) *
        eLpNorm g p Measure.count := by
  have hp1 : 1 ≤ p := hp.le
  have hden_cG : 0 < 1 - (2 : ℝ) ^ (-c_G) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc_G))
  let C_rbig : ℕ → ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ) :=
    fun s N f ↦ discMult (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) f
  let P₂ : ℕ → ℕ → Prop := fun s k ↦ shellBigScale K_init K_dom C_K s ≤ k
  let C_hi_per : ℝ := C_per * C_G / (1 - (2 : ℝ) ^ (-c_G))
  have hshellC : ∀ s : ℕ,
      eLpNorm (shortLevelSq (C_rbig s) (S_hi ∩ {k | P₂ s k}) l g) p Measure.count ≤
        ENNReal.ofReal (C_per * C_G * (2 : ℝ) ^ (-c_per * (l : ℝ)) *
          (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm g p Measure.count := fun s ↦ by
    let h_big : (Fin d → ℤ) → ℂ :=
      discMult (shellGaussMult d isPrime ρ s (shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s)) g
    have hrG_pos : 0 < shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s :=
      shellGaussRadius_pos d (by norm_num) (by norm_num) C_r ρ s
    have hrG_le : shellGaussRadius d (1 / 16) (1 / 8) C_r ρ s ≤ 1 / 4 :=
      (min_le_left _ _).trans
        (by linarith [shellRadius_le (r₀ := 1 / 16) (by norm_num) hC_r.le (ρ := ρ) s])
    have hh_big : Summable fun n : Fin d → ℤ ↦ ‖h_big n‖ :=
      summable_norm_discMult_shellGaussMult isPrime ρ s hrG_pos hrG_le hg
    have heq_sq : shortLevelSq (C_rbig s) (S_hi ∩ {k | P₂ s k}) l g =
        shortLevelSq (fun N f ↦ discMult (periodize (shellQ d ρ s)
          (fun β ↦ contPolyMult d (N : ℝ) β *
            smoothBump d (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) β)) f)
          (S_hi ∩ {k | P₂ s k}) l h_big := by
      ext m
      change (∑' k : ℕ, (S_hi ∩ {k | P₂ s k}).indicator
          (fun k ↦ shortScaleLevelSq (C_rbig s) k l g m ^ (2 : ℝ)) k) ^ (1 / 2 : ℝ) =
        (∑' k : ℕ, (S_hi ∩ {k | P₂ s k}).indicator
          (fun k ↦ shortScaleLevelSq _ k l h_big m ^ (2 : ℝ)) k) ^ (1 / 2 : ℝ)
      congr 1; refine tsum_congr fun k ↦ ?_
      by_cases hk : k ∈ S_hi ∩ {k | P₂ s k}
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
        congr 1
        change (∑ j ∈ Finset.range (2 ^ l), _) ^ (1 / 2 : ℝ) =
          (∑ j ∈ Finset.range (2 ^ l), _) ^ (1 / 2 : ℝ)
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [C_rbig, h_big]
        rw [hProp4_2 s (2 ^ k + (j + 1) * 2 ^ (k - l)) g hg m,
          hProp4_2 s (2 ^ k + j * 2 ^ (k - l)) g hg m]
      · simp [hk]
    rw [heq_sq]
    have hper := hC_per (shellQ d ρ s) (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s)
      (shellQ_pos d ρ s) (shellBigRadius_pos d (by norm_num) (by norm_num) C_r ρ s)
      (hProp1_rad s) l (S_hi ∩ {k | P₂ s k}) (fun k hk ↦ hShi_l k hk.1) h_big hh_big
    calc eLpNorm _ p Measure.count
        ≤ ENNReal.ofReal (C_per * (2 : ℝ) ^ (-c_per * (l : ℝ))) *
            eLpNorm h_big p Measure.count := hper
      _ ≤ ENNReal.ofReal (C_per * (2 : ℝ) ^ (-c_per * (l : ℝ))) *
            (ENNReal.ofReal (C_G * (2 : ℝ) ^ (-c_G * (s : ℝ))) *
              eLpNorm g p Measure.count) := mul_le_mul_right (hProp3_2 s g hg) _
      _ = ENNReal.ofReal (C_per * C_G * (2 : ℝ) ^ (-c_per * (l : ℝ)) *
            (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm g p Measure.count := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  have hdecC : (2 : ℝ) ^ (-c_per * (l : ℝ)) ≤ (2 : ℝ) ^ (-c_tot * (l : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [Nat.cast_nonneg (α := ℝ) l])
  calc eLpNorm (fun m ↦ ∑' s : ℕ,
          shortLevelSq (C_rbig s) (S_hi ∩ {k | P₂ s k}) l g m) p Measure.count
      ≤ ∑' s : ℕ,
          eLpNorm (shortLevelSq (C_rbig s) (S_hi ∩ {k | P₂ s k}) l g) p Measure.count :=
        eLpNorm_tsum_le_count hp1 hpt _
    _ ≤ ∑' s : ℕ, ENNReal.ofReal (C_per * C_G * (2 : ℝ) ^ (-c_per * (l : ℝ)) *
          (2 : ℝ) ^ (-c_G * (s : ℝ))) * eLpNorm g p Measure.count := tsum_le_tsum hshellC
    _ = ENNReal.ofReal (C_hi_per * (2 : ℝ) ^ (-c_per * (l : ℝ))) *
          eLpNorm g p Measure.count := by
        rw [ENNReal.tsum_mul_right, geom_tsum_ennreal (by positivity) hc_G]
        congr 2; dsimp only [C_hi_per]; ring
    _ ≤ ENNReal.ofReal (C_hi_per * (2 : ℝ) ^ (-c_tot * (l : ℝ))) *
          eLpNorm g p Measure.count := by
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        exact mul_le_mul_of_nonneg_left hdecC (by dsimp only [C_hi_per]; positivity)

/-! ### 3. Master Short $2$-Variation Bound on $\mathbb{Z}^d$ -/

public section

/-- **Master short $2$-variation bound on $\mathbb{Z}^d$**: for $d \ge 1$, `isPrime : Bool`,
$1 < p < \infty$, and any initial scale $k_0 \in \mathbb{N}$, the short $2$-variation of
`arithAvg d isPrime` is bounded on $\ell^p(\mathbb{Z}^d)$ for finitely supported inputs. -/
theorem exists_arithAvg_shortTwoVar_le (d : ℕ) (hd : 1 ≤ d) (isPrime : Bool)
    {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) (k₀ : ℕ) :
    ∃ C : ℝ≥0, ∀ g : (Fin d → ℤ) → ℂ, g.support.Finite →
      eLpNorm (fun m ↦ shortTwoVar k₀ (fun N ↦ arithAvg d isPrime N g m)) p Measure.count ≤
        (C : ℝ≥0∞) * eLpNorm g p Measure.count := by
  have hp1 : 1 ≤ p := hp.le
  have h2_ofReal : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hesp : 0 < shortStepExp p := shortStepExp_pos hp hpt
  let B_err : ℝ := 2 + 8 / shortStepExp p
  have hB_err : 2 ≤ B_err := by
    dsimp only [B_err]; linarith [div_pos (by norm_num : (0 : ℝ) < 8) hesp]
  obtain ⟨M, K_init, K_dom, C_K, C_K0, ρ, C_r, c_s, c_G, C_err, C_G, C_single, C_iw, q₀, q₁,
      hM2, hK_init2, hρ, _, hC_r, hc_s, hc_G, hC_err, hC_G, _, hq₀, hq₀₁, hq₁,
      hProp1, hProp2, hProp3, hProp4, _, hProp6_min, hProp6_rs, hProp6_rbig⟩ :=
    exists_majorArc_shell_params d hd isPrime hp hpt hB_err
  have hM1 : 1 ≤ M := by omega
  have hq₀t : q₀ ≠ ⊤ := ne_top_of_le_ne_top hq₁ hq₀₁
  obtain ⟨C_sh_q0, c_sh_q0, hC_sh_q0_pos, hc_sh_q0, hC_sh_q0⟩ :=
    exists_contPolyMult_shortStep_fin_smoothBump_sq_le hd hq₀ hq₀t
  obtain ⟨C_sh_q1, c_sh_q1, hC_sh_q1_pos, hc_sh_q1, hC_sh_q1⟩ :=
    exists_contPolyMult_shortStep_fin_smoothBump_sq_le hd (hq₀.trans_le hq₀₁) hq₁
  let c_iw_sh : ℝ := min c_sh_q0 c_sh_q1
  let C_iw_sh : ℝ := max C_sh_q0 C_sh_q1
  have hc_iw_sh : 0 < c_iw_sh := lt_min hc_sh_q0 hc_sh_q1
  have hC_iw_sh : 0 < C_iw_sh := lt_of_lt_of_le hC_sh_q0_pos (le_max_left _ _)
  have hC_sh_iw : ∀ {r : ℝ}, 0 < r → ∀ (l M_v : ℕ) (kOf jOf : Fin M_v → ℕ),
      (∀ i, l ≤ kOf i ∧ jOf i < 2 ^ l) → Function.Injective (fun i ↦ (kOf i, jOf i)) →
      ∀ q' ∈ ({q₀, q₁} : Finset ℝ≥0∞),
      ∀ F : (Fin d → ℝ) → ℂ, Continuous F → Integrable F volume →
        Integrable (contFourier F) volume →
        eLpNorm (fun x ↦ Real.sqrt (∑ i : Fin M_v,
          ‖contMult (fun β ↦ (contPolyMult d ((2 ^ kOf i + (jOf i + 1) * 2 ^ (kOf i - l) : ℕ) : ℝ)
              β - contPolyMult d ((2 ^ kOf i + jOf i * 2 ^ (kOf i - l) : ℕ) : ℝ) β) *
            smoothBump d r β) F x‖ ^ 2)) q' volume ≤
          ENNReal.ofReal (C_iw_sh * (2 : ℝ) ^ (-c_iw_sh * (l : ℝ))) * eLpNorm F q' volume := by
    intro r hr l M_v kOf jOf hRange hInj q' hq' F hFc hFi hFhat
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl
    · refine (hC_sh_q0 hr l M_v kOf jOf hRange hInj F hFc hFi hFhat).trans ?_
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by nlinarith [min_le_left c_sh_q0 c_sh_q1, Nat.cast_nonneg (α := ℝ) l]))
        (by positivity) hC_iw_sh.le
    · refine (hC_sh_q1 hr l M_v kOf jOf hRange hInj F hFc hFi hFhat).trans ?_
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by nlinarith [min_le_right c_sh_q0 c_sh_q1, Nat.cast_nonneg (α := ℝ) l]))
        (by positivity) hC_iw_sh.le
  obtain ⟨C_per, c_per, hC_per_pos, hc_per, hC_per⟩ :=
    exists_eLpNorm_periodicPoly_shortLevelSq_le hd hp hpt
  obtain ⟨C_tail, hC_tail_pos, hC_tail⟩ := exists_two_pow_mul_tsum_shortCutoff_le hp hpt
  let c_tot : ℝ := min (shortStepExp p / 2) (min 1 (min c_iw_sh c_per))
  have hc_tot : 0 < c_tot := lt_min (half_pos hesp) (lt_min one_pos (lt_min hc_iw_sh hc_per))
  have hden_cs : 0 < 1 - (2 : ℝ) ^ (-c_s) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc_s))
  have hden_cG : 0 < 1 - (2 : ℝ) ^ (-c_G) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc_G))
  have hden_ctot : 0 < 1 - (2 : ℝ) ^ (-c_tot) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc_tot))
  let C_err' : ℝ := C_err * (1 + 1 / (1 - (2 : ℝ) ^ (-c_s)))
  let C_mid : ℝ := (C_iw : ℝ) * C_iw_sh * C_G / (1 - (2 : ℝ) ^ (-c_G))
  let C_hi_per : ℝ := C_per * C_G / (1 - (2 : ℝ) ^ (-c_G))
  let C_lvl : ℝ := 8 + 2 * (K_init : ℝ) ^ 2 + C_err' * C_tail + C_mid + C_hi_per
  have hC_lvl_nn : 0 ≤ C_lvl := by dsimp only [C_lvl, C_err', C_mid, C_hi_per]; positivity
  let C_tot : ℝ≥0 := ⟨2 * (C_lvl / (1 - (2 : ℝ) ^ (-c_tot))), by positivity⟩
  have hlevel : ∀ (l : ℕ) (g : (Fin d → ℤ) → ℂ), g.support.Finite →
      eLpNorm (shortLevelSq (arithAvg d isPrime) {k | max k₀ l ≤ k} l g) p Measure.count ≤
        ENNReal.ofReal (C_lvl * (2 : ℝ) ^ (-c_tot * (l : ℝ))) * eLpNorm g p Measure.count := by
    intro l g hg
    let K_cut : ℕ := max K_init (shortCutoff p l)
    let S_hi : Set ℕ := {k : ℕ | max (max k₀ l) K_cut ≤ k}
    have hShi_l : ∀ k ∈ S_hi, l ≤ k := fun k hk ↦
      (le_max_right k₀ l).trans ((le_max_left _ K_cut).trans hk)
    have hShi_Kinit : ∀ k ∈ S_hi, K_init ≤ k := fun k hk ↦
      (le_max_left K_init _).trans ((le_max_right _ K_cut).trans hk)
    have hShi_cut : ∀ k ∈ S_hi, shortCutoff p l ≤ k := fun k hk ↦
      (le_max_right K_init _).trans ((le_max_right _ K_cut).trans hk)
    have hlow := shortLevelSq_low_piece d isPrime hp hpt k₀ K_init (by omega)
      (c_tot := c_tot) (min_le_left _ _) l g
    let K_big : ℕ → ℕ := shellBigScale K_init K_dom C_K
    let C_rs : ℕ → ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ) :=
      fun s N f ↦ discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) f
    let C_rbig : ℕ → ℕ → ((Fin d → ℤ) → ℂ) → ((Fin d → ℤ) → ℂ) := fun s N f ↦
      discMult (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) f
    let Err_k := shortErrOp d isPrime M K_init K_dom C_K ρ C_r
    let P₁ : ℕ → ℕ → Prop := fun s k ↦ shellStart M s ≤ k ∧ k < K_big s
    let P₂ : ℕ → ℕ → Prop := fun s k ↦ K_big s ≤ k
    have hdecomp : ∀ k ∈ S_hi, ∀ N : ℕ, 2 ^ k ≤ N → N ≤ 2 ^ (k + 1) →
        ∀ m : Fin d → ℤ, arithAvg d isPrime N g m = Err_k k N g m +
          (∑ s ∈ Finset.range (activeShell M k + 1), if P₁ s k then C_rs s N g m else 0) +
          (∑ s ∈ Finset.range (activeShell M k + 1),
            if P₂ s k then C_rbig s N g m else 0) := by
      intro k _ N hNlo _ m
      have hN1 : 1 ≤ N := Nat.le_trans Nat.one_le_two_pow hNlo
      rw [arithAvg_eq_discMult_minorArcRem_add_sum_shellMajorA hd isPrime M hρ (k := k) hN1 hg m]
      dsimp only [Err_k, shortErrOp, P₁, P₂, C_rs, C_rbig, K_big]
      have hsum_eq :
          (∑ s ∈ Finset.range (activeShell M k + 1),
            discMult (shellMajorA d isPrime M ρ s k N) g m) =
          (∑ s ∈ Finset.range (activeShell M k + 1),
            if k < shellBigScale K_init K_dom C_K s then
              discMult (shellMajorA d isPrime M ρ s k N) g m -
                discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) g m
            else discMult (shellMajorA d isPrime M ρ s k N) g m -
              discMult
                (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N) g m) +
          (∑ s ∈ Finset.range (activeShell M k + 1),
            if shellStart M s ≤ k ∧ k < shellBigScale K_init K_dom C_K s then
              discMult (shellMajorC d isPrime ρ s (shellRadius (1 / 16) C_r ρ s) N) g m else 0) +
          (∑ s ∈ Finset.range (activeShell M k + 1),
            if shellBigScale K_init K_dom C_K s ≤ k then
              discMult (shellMajorC d isPrime ρ s (shellBigRadius d (1 / 16) (1 / 8) C_r ρ s) N)
                g m else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hs_st : shellStart M s ≤ k :=
          (shellStart_le_iff_le_activeShell hM1).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
        by_cases hlt : k < shellBigScale K_init K_dom C_K s
        · have hnot : ¬ shellBigScale K_init K_dom C_K s ≤ k := not_le.mpr hlt
          simp only [hs_st, hlt, hnot, and_self, ↓reduceIte, add_zero, sub_add_cancel]
        · have hge : shellBigScale K_init K_dom C_K s ≤ k := not_lt.mp hlt
          simp only [hlt, hge, and_false, ↓reduceIte, add_zero, sub_add_cancel]
      linear_combination hsum_eq
    have hPieceA := shortLevelSq_err_piece d isPrime hp hpt M K_init K_dom C_K hB_err hc_s hC_err
      hC_tail_pos (c_tot := c_tot) ((min_le_right _ _).trans (min_le_left _ _)) hC_tail hProp6_min
      hProp6_rs hProp6_rbig l S_hi hShi_l hShi_Kinit hShi_cut g hg
    have hPieceB := shortLevelSq_mid_piece d isPrime hp hpt M K_init K_dom C_K hC_r hc_G hC_G
      hC_iw_sh (c_tot := c_tot)
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      hC_sh_iw hProp2 (fun s f hf ↦ (hProp3 s f hf).1) (fun s N f hf n ↦ (hProp4 s N f hf n).1)
      l S_hi hShi_l g hg
    have hPieceC := shortLevelSq_high_piece d isPrime hp hpt K_init K_dom C_K hC_r hc_G hC_G
      hC_per_pos (c_tot := c_tot)
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      (fun s ↦ (hProp1 s).2.2.2.1) (fun s f hf ↦ (hProp3 s f hf).2)
      (fun s N f hf n ↦ (hProp4 s N f hf n).2) hC_per l S_hi hShi_l g hg
    have hhigh : eLpNorm (shortLevelSq (arithAvg d isPrime) S_hi l g) p Measure.count ≤
        ENNReal.ofReal ((C_err' * C_tail + C_mid + C_hi_per) * (2 : ℝ) ^ (-c_tot * (l : ℝ))) *
          eLpNorm g p Measure.count := by
      calc eLpNorm (shortLevelSq (arithAvg d isPrime) S_hi l g) p Measure.count
          ≤ eLpNorm (fun m ↦
              (∑' k : ℕ, S_hi.indicator (fun k ↦ shortScaleLevelSq (Err_k k) k l g m) k) +
              (∑' s : ℕ, shortLevelSq (C_rs s) (S_hi ∩ {k | P₁ s k}) l g m) +
              (∑' s : ℕ, shortLevelSq (C_rbig s) (S_hi ∩ {k | P₂ s k}) l g m))
              p Measure.count :=
            eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun m ↦ by
              simpa only [eNorm_eq_self] using
                shortLevelSq_split_three S_hi l hShi_l (arithAvg d isPrime) Err_k C_rs C_rbig
                  P₁ P₂ (fun k ↦ Finset.range (activeShell M k + 1)) g m
                  (fun k hk N hlo hhi ↦ hdecomp k hk N hlo hhi m)
        _ ≤ ENNReal.ofReal (C_err' * C_tail * (2 : ℝ) ^ (-c_tot * (l : ℝ))) *
              eLpNorm g p Measure.count +
            ENNReal.ofReal (C_mid * (2 : ℝ) ^ (-c_tot * (l : ℝ))) *
              eLpNorm g p Measure.count +
            ENNReal.ofReal (C_hi_per * (2 : ℝ) ^ (-c_tot * (l : ℝ))) *
              eLpNorm g p Measure.count :=
            (eLpNorm_add_ennreal_le hp1 _ _).trans
              (add_le_add ((eLpNorm_add_ennreal_le hp1 _ _).trans
                (add_le_add hPieceA hPieceB)) hPieceC)
        _ = ENNReal.ofReal ((C_err' * C_tail + C_mid + C_hi_per) *
              (2 : ℝ) ^ (-c_tot * (l : ℝ))) * eLpNorm g p Measure.count := by
            rw [← add_mul, ← add_mul,
              ← ENNReal.ofReal_add (by dsimp only [C_err']; positivity)
                (by dsimp only [C_mid]; positivity),
              ← ENNReal.ofReal_add (by dsimp only [C_err', C_mid]; positivity)
                (by dsimp only [C_hi_per]; positivity)]
            congr 2; ring
    calc eLpNorm (shortLevelSq (arithAvg d isPrime) {k | max k₀ l ≤ k} l g) p Measure.count
        ≤ eLpNorm (fun m ↦
            (∑ k ∈ Finset.Ico (max k₀ l) K_cut,
              shortScaleLevelSq (arithAvg d isPrime) k l g m) +
            shortLevelSq (arithAvg d isPrime) S_hi l g m) p Measure.count :=
          eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun m ↦ by
            simpa only [eNorm_eq_self] using
              shortLevelSq_split_le (arithAvg d isPrime) k₀ l K_cut g m
      _ ≤ ENNReal.ofReal ((8 + 2 * (K_init : ℝ) ^ 2) * (2 : ℝ) ^ (-c_tot * (l : ℝ))) *
            eLpNorm g p Measure.count +
          ENNReal.ofReal ((C_err' * C_tail + C_mid + C_hi_per) * (2 : ℝ) ^ (-c_tot * (l : ℝ))) *
            eLpNorm g p Measure.count :=
          (eLpNorm_add_ennreal_le hp1 _ _).trans (add_le_add hlow hhigh)
      _ = ENNReal.ofReal (C_lvl * (2 : ℝ) ^ (-c_tot * (l : ℝ))) *
            eLpNorm g p Measure.count := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity)
            (by dsimp only [C_err', C_mid, C_hi_per]; positivity)]
          congr 2; dsimp only [C_lvl]; ring
  refine ⟨C_tot, fun g hg ↦ ?_⟩
  calc eLpNorm (fun m ↦ shortTwoVar k₀ (fun N ↦ arithAvg d isPrime N g m)) p Measure.count
      ≤ 2 * ∑' l : ℕ, eLpNorm (shortLevelSq (arithAvg d isPrime) {k | max k₀ l ≤ k} l g)
          p Measure.count :=
        eLpNorm_shortTwoVar_le_tsum_shortLevelSq (arithAvg d isPrime) k₀ hp1 hpt g
    _ ≤ 2 * ∑' l : ℕ, ENNReal.ofReal (C_lvl * (2 : ℝ) ^ (-c_tot * (l : ℝ))) *
          eLpNorm g p Measure.count := by gcongr with l; exact hlevel l g hg
    _ = (2 * ∑' l : ℕ, ENNReal.ofReal (C_lvl * (2 : ℝ) ^ (-c_tot * (l : ℝ)))) *
          eLpNorm g p Measure.count := by rw [ENNReal.tsum_mul_right, mul_assoc]
    _ = (C_tot : ℝ≥0∞) * eLpNorm g p Measure.count := by
        rw [geom_tsum_ennreal hC_lvl_nn hc_tot, h2_ofReal,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_coe_nnreal]
        rfl

end

end MeasureTheory.ShortLatticeBound
