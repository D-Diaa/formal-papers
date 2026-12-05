module

public import PaperLib.Probability.EmpiricalProcess.DudleyContinuity
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Scale-Free Separated Dudley Tail, Expectation, and Metric Entropy Integral Bounds

Scale-free sub-Gaussian tail, confidence, and expectation bounds for the anchored supremum
$\sup_{z \in Z} |X_z - X_{z_0}|$ and unanchored supremum $\sup_{z \in Z} |X_z|$ of a
Doob-separable $\sigma$-sub-Gaussian increment process on a nonempty pseudometric space $(Z, d)$
of diameter at most $D \ge 0$, bridges between `dudleyEntropyLinteg` and
`dudleyEntropyIntegral` / `absDudleyEntropyIntegral`, closed-form calculus bounds for parametric
logarithmic metric entropy integrals, and positive and negative Doob-separability witnesses
(Dudley 1967, Talagrand 2014, Vershynin 2018).

Unlike fixed-scale bounds at $R = 1$, anchoring the level-$0$ dyadic net at $\{z_0\}$ and
chaining across $r_k = D \cdot 2^{-k}$ separates the deviation parameter $u \ge 0$ cleanly from
$\mathcal{J}(Z, D)$ and eliminates additive constant offsets, degenerating to $0$ when
$\sigma = 0$ or $D = 0$. All declarations hold under standard Lean axioms.

## Scope

Provides separated anchored and unanchored Dudley sub-Gaussian tail, confidence, and $L^1$
expectation bounds at arbitrary $(\sigma, D)$, bridges between `dudleyEntropyLinteg` and
`dudleyEntropyIntegral` / `absDudleyEntropyIntegral`, closed-form parametric logarithmic entropy
integral bounds, and positive/negative Doob-separability witnesses.
-/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Scale-Free Separated Dudley Modification and Tail Inequalities -/

section SeparatedTail

variable {Z Ω : Type*} [PseudoMetricSpace Z] [MeasurableSpace Ω]

private lemma metricEntropy_rpow_eq_ofReal_sqrt_of_ne_top {S : Set Z} {ε : ℝ}
    (h : Metric.coveringNumber (Real.toNNReal ε) S ≠ ⊤) :
    (metricEntropy S ε) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (√(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))) := by
  rw [metricEntropy_eq_ofReal_log h,
    ENNReal.ofReal_rpow_of_nonneg (Real.log_natCast_nonneg _) (by norm_num), Real.sqrt_eq_rpow]

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma sqrt_add_three_le_sum {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    √(a + b + c) ≤ √a + √b + √c :=
  (sqrt_add_le_sqrt_add_sqrt (add_nonneg ha hb) hc).trans
    (add_le_add_left (sqrt_add_le_sqrt_add_sqrt ha hb) _)

private lemma sqrt_four_eq : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

private lemma nat_add_one_le_three_halves_mul_pow (m : ℕ) :
    (m : ℝ) + 1 ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ m := by
  match m with
  | 0 | 1 => norm_num
  | k + 2 =>
    have ih := nat_add_one_le_three_halves_mul_pow (k + 1)
    have hstep : (((k + 2 : ℕ) : ℝ) + 1) ≤ (3 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hstep.trans
      ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by rw [pow_succ]; ring))

private lemma tsum_dyadic_sqrt_log_scaled_le {D : ℝ} (hD : 0 < D)
    (hE : dudleyEntropyLinteg (Set.univ : Set Z) D < ⊤) :
    let f : ℕ → ℝ := fun m ↦ D * (2 : ℝ)⁻¹ ^ (m + 1) *
      √(Real.log ((Metric.coveringNumber
        (Real.toNNReal D * (2 : ℝ≥0)⁻¹ ^ (m + 1)) (Set.univ : Set Z)).toNat : ℝ))
    Summable f ∧ ∑' m, f m ≤ 2 * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal := by
  intro f; have hf_nn : ∀ m, 0 ≤ f m := fun _ ↦ by positivity
  have hpartial : ∀ K : ℕ, ∑ m ∈ Finset.range K, f m ≤
      2 * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal := fun K ↦ by
    let J : ℕ → Set ℝ := fun m ↦ Set.Ioc (D * (2 : ℝ)⁻¹ ^ (m + 2)) (D * (2 : ℝ)⁻¹ ^ (m + 1))
    have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint J := fun a _ b _ hne ↦ by
      have h : ∀ i j : ℕ, i < j → Disjoint (J i) (J j) := fun i j hij ↦
        disjoint_left.mpr fun x hxi hxj ↦ by
          have hpow : (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ ^ (i + 2) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          linarith [hxi.1, hxj.2, mul_le_mul_of_nonneg_left hpow hD.le]
      exact (lt_or_gt_of_ne hne).elim (h a b) fun hba ↦ (h b a hba).symm
    have hterm : ∀ m, ENNReal.ofReal (f m) ≤
        2 * ∫⁻ ε in J m, (metricEntropy (Set.univ : Set Z) ε) ^ (1 / 2 : ℝ) := fun m ↦ by
      have hr_coe : Real.toNNReal (D * (2 : ℝ)⁻¹ ^ (m + 1)) =
          Real.toNNReal D * (2 : ℝ≥0)⁻¹ ^ (m + 1) := by
        ext; rw [Real.coe_toNNReal _ (by positivity)]; push_cast; rw [Real.coe_toNNReal D hD.le]
      have hval := metricEntropy_rpow_eq_ofReal_sqrt_of_ne_top (S := (Set.univ : Set Z))
        (ε := D * (2 : ℝ)⁻¹ ^ (m + 1)) (hr_coe.symm ▸
          (coveringNumber_lt_top_of_dudleyEntropyLinteg_lt_top hD hE
            (Real.toNNReal D * (2 : ℝ≥0)⁻¹ ^ (m + 1))
            (mul_pos (Real.toNNReal_pos.mpr hD) (pow_pos (by norm_num) (m + 1)))).ne)
      rw [hr_coe] at hval
      have hmul : ENNReal.ofReal (f m) = 2 * ∫⁻ _ in J m,
          (metricEntropy (Set.univ : Set Z) (D * (2 : ℝ)⁻¹ ^ (m + 1))) ^ (1 / 2 : ℝ) := by
        rw [setLIntegral_const, hval, Real.volume_Ioc,
          show D * (2 : ℝ)⁻¹ ^ (m + 1) - D * (2 : ℝ)⁻¹ ^ (m + 2) = D * (2 : ℝ)⁻¹ ^ (m + 2) by
            rw [pow_succ]; ring, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
        congr 1; simp only [f, pow_succ]; ring
      rw [hmul]; exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun _ hε ↦
        ENNReal.rpow_le_rpow (metricEntropy_antitone Set.univ hε.2) (by norm_num)) 2
    have hsum_le : ENNReal.ofReal (∑ m ∈ Finset.range K, f m) ≤
        2 * dudleyEntropyLinteg (Set.univ : Set Z) D := by
      rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hf_nn m]
      calc ∑ m ∈ Finset.range K, ENNReal.ofReal (f m)
        _ ≤ 2 * ∑ m ∈ Finset.range K,
              ∫⁻ ε in J m, (metricEntropy (Set.univ : Set Z) ε) ^ (1 / 2 : ℝ) :=
            (Finset.sum_le_sum fun m _ ↦ hterm m).trans_eq (Finset.mul_sum _ _ _).symm
        _ = 2 * ∫⁻ ε in ⋃ m ∈ Finset.range K, J m,
              (metricEntropy (Set.univ : Set Z) ε) ^ (1 / 2 : ℝ) := by
            rw [lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)]
        _ ≤ 2 * dudleyEntropyLinteg (Set.univ : Set Z) D :=
            mul_le_mul_right (lintegral_mono_set fun _ hε ↦ by
              obtain ⟨m, _, hm⟩ := Set.mem_iUnion₂.mp hε
              exact ⟨lt_trans (mul_pos hD (pow_pos (by norm_num) (m + 2))) hm.1,
                hm.2.trans (mul_le_of_le_one_right hD.le
                  (pow_le_one₀ (by positivity) (by norm_num)))⟩) 2
    simpa [ENNReal.toReal_mul] using
      (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top (by norm_num) hE.ne)).mp hsum_le
  exact ⟨summable_of_sum_range_le hf_nn hpartial, Real.tsum_le_of_sum_range_le hf_nn hpartial⟩

omit [PseudoMetricSpace Z] in
private def dudleyTauScaled (Z : Type*) [PseudoMetricSpace Z] (σ : ℝ≥0) (D : ℝ)
    (m : ℕ) (u : ℝ) : ℝ :=
  √(2 * (((σ * Real.toNNReal (3 * D * (2 : ℝ)⁻¹ ^ (m + 1))) ^ 2 : ℝ≥0) : ℝ) *
    (Real.log (2 * ((Metric.coveringNumber (Real.toNNReal D * (2 : ℝ≥0)⁻¹ ^ (m + 1))
        (Set.univ : Set Z)).toNat : ℝ) ^ 2) + (u ^ 2 / 2 + ((m : ℝ) + 1) * Real.log 2)))

private lemma dudleyTauScaled_summable_and_le [Nonempty Z] {σ : ℝ≥0} {D : ℝ} (hD : 0 < D)
    (hE : dudleyEntropyLinteg (Set.univ : Set Z) D < ⊤) {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun m ↦ dudleyTauScaled Z σ D m u) ∧
      ∑' m, dudleyTauScaled Z σ D m u ≤
        18 * (σ : ℝ) * D + 12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
          3 * (σ : ℝ) * D * u := by
  let N : ℕ → ℕ := fun m ↦
    (Metric.coveringNumber (Real.toNNReal D * (2 : ℝ≥0)⁻¹ ^ (m + 1)) (Set.univ : Set Z)).toNat
  have hlog2_le : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  obtain ⟨hdy_sum, hdy_le⟩ := tsum_dyadic_sqrt_log_scaled_le hD hE
  have hN_pos : ∀ m, 1 ≤ N m := fun m ↦ Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦
    (Metric.coveringNumber_pos_iff.mpr Set.univ_nonempty).ne' <|
      (ENat.natCast_toNat (coveringNumber_lt_top_of_dudleyEntropyLinteg_lt_top hD hE
        (Real.toNNReal D * (2 : ℝ≥0)⁻¹ ^ (m + 1))
        (mul_pos (Real.toNNReal_pos.mpr hD) (pow_pos (by norm_num) (m + 1)))).ne).symm.trans
          (by dsimp only [N] at h0; rw [h0]; rfl))
  have hle_term : ∀ m, dudleyTauScaled Z σ D m u ≤
      (9 / 2 : ℝ) * (σ : ℝ) * D * (3 / 4 : ℝ) ^ m +
      6 * (σ : ℝ) * (D * (2 : ℝ)⁻¹ ^ (m + 1) * √(Real.log (N m : ℝ))) +
      3 * (σ : ℝ) * D * u * (2 : ℝ)⁻¹ ^ (m + 1) := fun m ↦ by
    have hN1 : (0 : ℝ) < N m := by exact_mod_cast hN_pos m
    have hrad : 2 * (((σ * Real.toNNReal (3 * D * (2 : ℝ)⁻¹ ^ (m + 1))) ^ 2 : ℝ≥0) : ℝ) *
        (Real.log (2 * (N m : ℝ) ^ 2) + (u ^ 2 / 2 + ((m : ℝ) + 1) * Real.log 2)) =
        (3 * (σ : ℝ) * D * (2 : ℝ)⁻¹ ^ (m + 1)) ^ 2 *
          (2 * ((m : ℝ) + 2) * Real.log 2 + 4 * Real.log (N m : ℝ) + u ^ 2) := by
      push_cast; rw [Real.coe_toNNReal _ (by positivity),
        Real.log_mul two_ne_zero (pow_pos hN1 2).ne', Real.log_pow]; ring
    rw [dudleyTauScaled, hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsplit := sqrt_add_three_le_sum (a := 2 * ((m : ℝ) + 2) * Real.log 2)
      (b := 4 * Real.log (N m : ℝ)) (c := u ^ 2)
      (mul_nonneg (by positivity) (Real.log_nonneg one_le_two))
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg (N m))) (sq_nonneg u)
    have h1 : √(2 * ((m : ℝ) + 2) * Real.log 2) ≤ 3 * (3 / 2 : ℝ) ^ m := by
      refine (Real.sqrt_le_sqrt (by nlinarith [hlog2_le, Nat.cast_nonneg (α := ℝ) m] :
        2 * ((m : ℝ) + 2) * Real.log 2 ≤ 4 * ((m : ℝ) + 1))).trans ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_four_eq]
      have hsq : √((m : ℝ) + 1) ≤ (m : ℝ) + 1 :=
        (Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) m])).trans_eq
          (Real.sqrt_sq (by positivity))
      linarith [nat_add_one_le_three_halves_mul_pow m]
    have h2 : √(4 * Real.log (N m : ℝ)) = 2 * √(Real.log (N m : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num), sqrt_four_eq]
    have hprod1 : 3 * (σ : ℝ) * D * (2 : ℝ)⁻¹ ^ (m + 1) * (3 * (3 / 2 : ℝ) ^ m) =
        (9 / 2 : ℝ) * (σ : ℝ) * D * (3 / 4 : ℝ) ^ m := by
      rw [pow_succ, show 3 * (σ : ℝ) * D * ((2 : ℝ)⁻¹ ^ m * 2⁻¹) * (3 * (3 / 2 : ℝ) ^ m) =
        (9 / 2 : ℝ) * (σ : ℝ) * D * ((2 : ℝ)⁻¹ * (3 / 2 : ℝ)) ^ m by rw [mul_pow]; ring]; norm_num
    have hsq3 : 3 * (σ : ℝ) * D * (2 : ℝ)⁻¹ ^ (m + 1) *
        √(2 * ((m : ℝ) + 2) * Real.log 2 + 4 * Real.log (N m : ℝ) + u ^ 2) ≤
        3 * (σ : ℝ) * D * (2 : ℝ)⁻¹ ^ (m + 1) *
          (3 * (3 / 2 : ℝ) ^ m + 2 * √(Real.log (N m : ℝ)) + u) := by
      gcongr; linarith [hsplit, h1, h2, Real.sqrt_sq hu]
    linarith [hprod1]
  have hsum1 : Summable (fun m : ℕ ↦ (9 / 2 : ℝ) * (σ : ℝ) * D * (3 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum2 : Summable
      (fun m : ℕ ↦ 6 * (σ : ℝ) * (D * (2 : ℝ)⁻¹ ^ (m + 1) * √(Real.log (N m : ℝ)))) :=
    hdy_sum.mul_left (6 * (σ : ℝ))
  have hsum3_eq : (fun m : ℕ ↦ 3 * (σ : ℝ) * D * u * (2 : ℝ)⁻¹ ^ (m + 1)) =
      fun m ↦ (3 * (σ : ℝ) * D * u * 2⁻¹) * (2 : ℝ)⁻¹ ^ m := funext fun m ↦ by rw [pow_succ]; ring
  have hsum3 : Summable (fun m : ℕ ↦ 3 * (σ : ℝ) * D * u * (2 : ℝ)⁻¹ ^ (m + 1)) :=
    hsum3_eq ▸ (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hτ_s := Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) hle_term
    ((hsum1.add hsum2).add hsum3)
  refine ⟨hτ_s, (hτ_s.tsum_le_tsum hle_term ((hsum1.add hsum2).add hsum3)).trans ?_⟩
  rw [Summable.tsum_add (hsum1.add hsum2) hsum3, Summable.tsum_add hsum1 hsum2, hsum3_eq,
    tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have hdy_le' : ∑' m, D * (2 : ℝ)⁻¹ ^ (m + 1) * √(Real.log (N m : ℝ)) ≤
      2 * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal := hdy_le
  have h9 : (9 / 2 : ℝ) * (σ : ℝ) * D * (1 - 3 / 4 : ℝ)⁻¹ = 18 * (σ : ℝ) * D := by ring
  have h3 : 3 * (σ : ℝ) * D * u * 2⁻¹ * (1 - 2⁻¹ : ℝ)⁻¹ = 3 * (σ : ℝ) * D * u := by ring
  nlinarith [hdy_le', σ.coe_nonneg]

private lemma measureReal_iUnion_pair_bad_scaled_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Z → Ω → ℝ} {σ : ℝ≥0} {D : ℝ} (hX : IsSubgaussianIncrementProcess X σ μ)
    (P : ℕ → Finset (Z × Z)) (hP_ne : ∀ m, (P m).Nonempty)
    (hP_dist : ∀ m, ∀ p ∈ P m, dist p.1 p.2 ≤ 3 * D * (2 : ℝ)⁻¹ ^ (m + 1))
    (hP_card : ∀ m, ((P m).card : ℝ) ≤
      ((Metric.coveringNumber (Real.toNNReal D * (2 : ℝ≥0)⁻¹ ^ (m + 1))
        (Set.univ : Set Z)).toNat : ℝ) ^ 2)
    (u : ℝ) :
    μ.real (⋃ m : ℕ, {ω | ∃ p ∈ P m, dudleyTauScaled Z σ D m u < |X p.1 ω - X p.2 ω|}) ≤
      Real.exp (-u ^ 2 / 2) := by
  have hterm : ∀ m, μ {ω | ∃ p ∈ P m, dudleyTauScaled Z σ D m u < |X p.1 ω - X p.2 ω|} ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) * Real.exp (-u ^ 2 / 2)) := fun m ↦ by
    let c : ℝ≥0 := (σ * Real.toNNReal (3 * D * (2 : ℝ)⁻¹ ^ (m + 1))) ^ 2
    have hsubg : ∀ p ∈ P m, HasSubgaussianMGF (fun ω ↦ X p.1 ω - X p.2 ω) c μ := fun p hp ↦
      (hX.hasSubgaussianMGF_sub p.1 p.2).mono (pow_le_pow_left' (by
        rw [← NNReal.coe_le_coe]; push_cast
        rw [Real.coe_toNNReal _ (dist_nonneg.trans (hP_dist m p hp))]
        exact mul_le_mul_of_nonneg_left (hP_dist m p hp) σ.coe_nonneg) 2)
    let δ : ℝ := u ^ 2 / 2 + ((m : ℝ) + 1) * Real.log 2
    have hle_τ : √(2 * (c : ℝ) * (Real.log (2 * ((P m).card : ℝ)) + δ)) ≤
        dudleyTauScaled Z σ D m u :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add_left
        (Real.log_le_log (mul_pos zero_lt_two (Nat.cast_pos.mpr (hP_ne m).card_pos))
          (mul_le_mul_of_nonneg_left (hP_card m) zero_le_two)) δ) (by positivity))
    have hsub : {ω | ∃ p ∈ P m, dudleyTauScaled Z σ D m u < |X p.1 ω - X p.2 ω|} ⊆
        {ω | √(2 * (c : ℝ) * (Real.log (2 * ((P m).card : ℝ)) + δ)) <
          (P m).sup' (hP_ne m) (fun p ↦ |X p.1 ω - X p.2 ω|)} := fun ω ⟨p, hp, hlt⟩ ↦
      (hle_τ.trans_lt hlt).trans_le (Finset.le_sup' (fun q : Z × Z ↦ |X q.1 ω - X q.2 ω|) hp)
    have hprob : μ.real {ω | ∃ p ∈ P m, dudleyTauScaled Z σ D m u < |X p.1 ω - X p.2 ω|} ≤
        (2 : ℝ)⁻¹ ^ (m + 1) * Real.exp (-u ^ 2 / 2) :=
      (measureReal_mono hsub).trans <|
        (measure_sup'_abs_gt_sqrt_le_of_hasSubgaussianMGF (hP_ne m) hsubg
          (add_nonneg (div_nonneg (sq_nonneg u) zero_le_two) (by positivity))).trans_eq <| by
          rw [show -δ = -(((m + 1 : ℕ) : ℝ) * Real.log 2) + -u ^ 2 / 2 by
                dsimp only [δ]; push_cast; ring,
            Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log zero_lt_two, inv_pow]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]; exact ENNReal.ofReal_le_ofReal hprob
  have hgeom_eq : (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1) * Real.exp (-u ^ 2 / 2)) =
      fun m ↦ (2⁻¹ * Real.exp (-u ^ 2 / 2)) * (2 : ℝ)⁻¹ ^ m := funext fun m ↦ by
    rw [pow_succ]; ring
  have hgeom : Summable (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1) * Real.exp (-u ^ 2 / 2)) :=
    hgeom_eq ▸ (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (Real.exp_pos _).le).mp <|
    (measure_iUnion_le _).trans <| (tsum_le_tsum hterm).trans_eq <| by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom, hgeom_eq, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; congr 1; ring

private lemma measurableSet_iUnion_pair_bad_scaled {μ : Measure Ω} {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX : IsSubgaussianIncrementProcess X σ μ) (D : ℝ) (P : ℕ → Finset (Z × Z)) (u : ℝ) :
    MeasurableSet
      (⋃ m : ℕ, {ω | ∃ p ∈ P m, dudleyTauScaled Z σ D m u < |X p.1 ω - X p.2 ω|}) :=
  MeasurableSet.iUnion fun m ↦ by
    rw [show {ω | ∃ p ∈ P m, dudleyTauScaled Z σ D m u < |X p.1 ω - X p.2 ω|} =
        ⋃ p ∈ P m, {ω | dudleyTauScaled Z σ D m u < |X p.1 ω - X p.2 ω|} by ext; simp]
    exact MeasurableSet.biUnion (P m).countable_toSet fun p _ ↦
      ((hX.measurable p.1).sub (hX.measurable p.2)).norm measurableSet_Ioi

omit [PseudoMetricSpace Z] in
private lemma ae_eventually_notMem_of_tsum_le_geom {μ : Measure Ω} {E : ℕ → Set Ω} {C : ℝ}
    (hC : 0 ≤ C) (hE : ∀ k : ℕ, μ (E k) ≤ ENNReal.ofReal (C * (Real.exp (-1 / 2)) ^ k)) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ E k := by
  have hgeom : Summable (fun k : ℕ ↦ C * (Real.exp (-1 / 2)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left C
  have hne : ∑' k : ℕ, ENNReal.ofReal (C * (Real.exp (-1 / 2)) ^ k) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]; exact ENNReal.ofReal_ne_top
  rw [ae_iff]
  exact measure_mono_null (fun ω hω ↦ Filter.mem_limsup_iff_frequently_mem.mpr
    ((Filter.not_eventually.mp hω).mono fun _ h ↦ not_not.mp h))
    (MeasureTheory.measure_limsup_atTop_eq_zero ((tsum_le_tsum hE).trans_lt hne.lt_top).ne)

private lemma tendsto_X_net_ae_scaled {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ}
    {σ : ℝ≥0} (hX : IsSubgaussianIncrementProcess X σ μ) (hσ : 0 < σ) {D : ℝ} (hD : 0 < D)
    (π : ℕ → Z → Z) (hπ_dist : ∀ k z, dist z (π k z) ≤ D * (2 : ℝ)⁻¹ ^ k) (z : Z) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ X (π k z) ω) atTop (𝓝 (X z ω)) := by
  let E : ℕ → Set Ω := fun k ↦
    {ω | ((k : ℝ) + 1) * ((σ : ℝ) * D * (2 : ℝ)⁻¹ ^ k) ≤ |X z ω - X (π k z) ω|}
  have hbc : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ E k :=
    ae_eventually_notMem_of_tsum_le_geom zero_le_two fun k ↦ by
      let r : ℝ≥0 := σ * Real.toNNReal D * (2 : ℝ≥0)⁻¹ ^ k
      have hr_pos : 0 < r := mul_pos (mul_pos hσ (Real.toNNReal_pos.mpr hD)) (by positivity)
      have hr_coe : (r : ℝ) = (σ : ℝ) * D * (2 : ℝ)⁻¹ ^ k := by
        simp only [r]; push_cast; rw [Real.coe_toNNReal D hD.le]
      have hsubg : HasSubgaussianMGF (fun ω ↦ X z ω - X (π k z) ω) (r ^ 2) μ :=
        (hX.hasSubgaussianMGF_sub z (π k z)).mono (pow_le_pow_left' (by
          rw [← NNReal.coe_le_coe, hr_coe]; push_cast
          simpa [coe_nndist, mul_assoc] using
            mul_le_mul_of_nonneg_left (hπ_dist k z) σ.coe_nonneg) 2)
      have htail := hsubg.measure_abs_ge_le (pow_pos hr_pos 2)
        (ε := ((k : ℝ) + 1) * (r : ℝ)) (by positivity)
      rw [show -(((k : ℝ) + 1) * (r : ℝ)) ^ 2 / (2 * ((r ^ 2 : ℝ≥0) : ℝ)) =
          -((k : ℝ) + 1) ^ 2 / 2 by
        rw [show ((r ^ 2 : ℝ≥0) : ℝ) = (r : ℝ) ^ 2 by push_cast; rfl, mul_pow]
        have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr_pos.ne'
        field_simp [hr_ne]] at htail
      rw [hr_coe] at htail
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (htail.trans (by
        rw [← Real.exp_nat_mul]; gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) k]))
  filter_upwards [hbc] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * ((σ : ℝ) * D * (2 : ℝ)⁻¹ ^ k))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun k ↦ by
      calc ((k : ℝ) + 1) * ((σ : ℝ) * D * (2 : ℝ)⁻¹ ^ k)
        _ ≤ ((3 / 2 : ℝ) * (3 / 2 : ℝ) ^ k) * ((σ : ℝ) * D * (2 : ℝ)⁻¹ ^ k) := by
            gcongr; exact nat_add_one_le_three_halves_mul_pow k
        _ = ((3 / 2 : ℝ) * (σ : ℝ) * D) * (3 / 4 : ℝ) ^ k := by
            rw [show ((3 / 2 : ℝ) * (3 / 2 : ℝ) ^ k) * ((σ : ℝ) * D * (2 : ℝ)⁻¹ ^ k) =
              ((3 / 2 : ℝ) * (σ : ℝ) * D) * ((3 / 2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) by ring,
              ← mul_pow]; norm_num)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ))
        (by norm_num) (by norm_num)).const_mul ((3 / 2 : ℝ) * (σ : ℝ) * D))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hω
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hlt2 := hN₂ k (le_of_max_le_right hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt2
  rw [Real.dist_eq, abs_sub_comm]; exact (not_le.mp (hN₁ k (le_of_max_le_left hk))).trans hlt2

omit [MeasurableSpace Ω] in
private lemma ciSup_eq_ciSup_dense_sub {f : Z → ℝ} (hf_cont : Continuous f)
    {S : Set Z} (hS_dense : Dense S) [Nonempty Z] (hbdd : BddAbove (Set.range f)) :
    (⨆ z : Z, f z) = ⨆ y : S, f y.1 := by
  have := hS_dense.nonempty.to_subtype
  have hbddS : BddAbove (Set.range (fun y : S ↦ f y.1)) :=
    let ⟨M, hM⟩ := hbdd; ⟨M, fun _ ⟨y, hy⟩ ↦ hy ▸ hM ⟨y.1, rfl⟩⟩
  refine le_antisymm (ciSup_le fun z ↦ isClosed_Iic.closure_subset_iff.mpr
    (by rintro _ ⟨y, hy, rfl⟩; exact le_ciSup hbddS ⟨y, hy⟩)
    (hf_cont.continuousOn.image_closure (Set.mem_image_of_mem f (hS_dense z))))
    (ciSup_le fun y ↦ le_ciSup hbdd y.1)

omit [MeasurableSpace Ω] in
private lemma ciSup_eq_toReal_iSup_ofReal_dense [Nonempty Z] {S : Set Z} (hS_dense : Dense S)
    {g : Z → Ω → ℝ} (hg_nn : ∀ z ω, 0 ≤ g z ω) (hg_cont : ∀ ω, Continuous (fun z ↦ g z ω))
    (hg_bdd : ∀ ω, BddAbove (Set.range (fun z ↦ g z ω))) :
    (fun ω ↦ ⨆ z : Z, g z ω) = fun ω ↦ (⨆ y : S, ENNReal.ofReal (g y.1 ω)).toReal := by
  have hS_ne : Nonempty S := hS_dense.nonempty.to_subtype
  funext ω; rw [ciSup_eq_ciSup_dense_sub (hg_cont ω) hS_dense (hg_bdd ω)]
  obtain ⟨M, hM⟩ := hg_bdd ω
  have hbddS : BddAbove (range (fun y : S ↦ g y.1 ω)) := ⟨M, fun _ ⟨y, hy⟩ ↦ hy ▸ hM ⟨y.1, rfl⟩⟩
  have htop : (⨆ y : S, ENNReal.ofReal (g y.1 ω)) ≠ ⊤ :=
    ((iSup_le fun y : S ↦ ENNReal.ofReal_le_ofReal (hM ⟨y.1, rfl⟩)).trans_lt
      ENNReal.ofReal_lt_top).ne
  have hnn : 0 ≤ ⨆ y : S, g y.1 ω :=
    let ⟨y₀⟩ := hS_ne; (hg_nn y₀.1 ω).trans (le_ciSup hbddS y₀)
  have hofReal : ENNReal.ofReal (⨆ y : S, g y.1 ω) = ⨆ y : S, ENNReal.ofReal (g y.1 ω) :=
    le_antisymm ((ENNReal.ofReal_le_iff_le_toReal htop).mpr <| ciSup_le fun y : S ↦
      (ENNReal.ofReal_le_iff_le_toReal htop).mp
        (le_iSup (fun y : S ↦ ENNReal.ofReal (g y.1 ω)) y))
      (iSup_le fun y : S ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbddS y))
  rw [← hofReal, ENNReal.toReal_ofReal hnn]

private lemma measurable_ciSup_of_countable_dense_sub [Nonempty Z] {S : Set Z}
    (hS_count : S.Countable) (hS_dense : Dense S) {g : Z → Ω → ℝ}
    (hg_meas : ∀ z, Measurable (g z)) (hg_nn : ∀ z ω, 0 ≤ g z ω)
    (hg_cont : ∀ ω, Continuous (fun z ↦ g z ω))
    (hg_bdd : ∀ ω, BddAbove (Set.range (fun z ↦ g z ω))) :
    Measurable (fun ω ↦ ⨆ z : Z, g z ω) := by
  have : Countable S := hS_count.to_subtype
  rw [ciSup_eq_toReal_iSup_ofReal_dense hS_dense hg_nn hg_cont hg_bdd]
  exact (Measurable.iSup fun y : S ↦ ENNReal.measurable_ofReal.comp (hg_meas y.1)).ennreal_toReal

private lemma ae_eq_anchor_of_sigma_zero_or_diam_zero {μ : Measure Ω}
    {X : Z → Ω → ℝ} {σ : ℝ≥0} (hX : IsSubgaussianIncrementProcess X σ μ) (z₀ : Z) {D : ℝ}
    (hdiam : ∀ z w : Z, dist z w ≤ D) (hdeg : σ = 0 ∨ D = 0) (z : Z) : X z =ᵐ[μ] X z₀ := by
  have hc0 : (σ * nndist z z₀) ^ 2 = 0 := by
    rcases hdeg with rfl | rfl
    · simp
    · have hnn0 : nndist z z₀ = 0 := NNReal.coe_injective (by
        simpa using le_antisymm (hdiam z z₀) dist_nonneg)
      simp [hnn0]
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun ω hne ↦ abs_pos.mpr (sub_ne_zero.mpr hne))
    (hc0 ▸ hX.hasSubgaussianMGF_sub z z₀).measure_abs_pos_eq_zero_of_zero

/-- **Scale-Free Uniformly Continuous Modification with Separated Dudley Tail Bounds**:
For any $\sigma$-sub-Gaussian increment process $(X_z)_{z \in Z}$ on a nonempty pseudometric
space $(Z, d)$ of diameter at most $D \ge 0$ with finite extended Dudley entropy integral
$\mathcal{J}(Z, D) < \infty$ and any anchor $z_0 \in Z$, there exists a modification
$(Y_z)_{z \in Z}$ with globally uniformly continuous sample paths, bounded measurable anchored
increment supremum $\sup_{z \in Z} |Y_z - X_{z_0}|$, and scale-free separated sub-Gaussian tail
decay with zero additive constant offset. -/
theorem IsSubgaussianIncrementProcess.exists_continuous_modification_sub_of_diam
    [Nonempty Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX_inc : IsSubgaussianIncrementProcess X σ μ) (z₀ : Z)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ z w : Z, dist z w ≤ D)
    (hE : dudleyEntropyLinteg (Set.univ : Set Z) D < ⊤) :
    ∃ Y : Z → Ω → ℝ,
      (∀ z : Z, Y z =ᵐ[μ] X z) ∧
      (∀ ω : Ω, UniformContinuous (fun z ↦ Y z ω)) ∧
      (∀ ω : Ω, BddAbove (Set.range (fun z : Z ↦ |Y z ω - X z₀ ω|))) ∧
      Measurable (fun ω ↦ ⨆ z : Z, |Y z ω - X z₀ ω|) ∧
      (∀ u : ℝ, 0 ≤ u →
        μ.real {ω | 24 * (σ : ℝ) * D +
            12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
            3 * (σ : ℝ) * D * u < ⨆ z : Z, |Y z ω - X z₀ ω|} ≤
          Real.exp (-u ^ 2 / 2)) ∧
      (0 < σ → 0 < D → ∀ u : ℝ, 0 ≤ u →
        μ.real {ω | 24 * (σ : ℝ) * D +
            12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
            3 * (σ : ℝ) * D * u ≤ ⨆ z : Z, |Y z ω - X z₀ ω|} ≤
          Real.exp (-u ^ 2 / 2)) := by
  classical
  by_cases hdeg : σ = 0 ∨ D = 0
  · refine ⟨fun _ ω ↦ X z₀ ω,
      fun z ↦ (ae_eq_anchor_of_sigma_zero_or_diam_zero hX_inc z₀ hdiam hdeg z).symm,
      fun _ ↦ uniformContinuous_const, fun _ ↦ ⟨0, by rintro _ ⟨z, rfl⟩; simp⟩, ?_, ?_, ?_⟩
    · simp_rw [sub_self, abs_zero, ciSup_const]; exact measurable_const
    · intro u hu; simp_rw [sub_self, abs_zero, ciSup_const]
      have hthr_nn : 0 ≤ 24 * (σ : ℝ) * D +
          12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
          3 * (σ : ℝ) * D * u := by positivity
      have hempty : {ω : Ω | 24 * (σ : ℝ) * D +
          12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
          3 * (σ : ℝ) * D * u < 0} = ∅ := by ext ω; simp [not_lt.mpr hthr_nn]
      rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
    · intro hσ hD_pos; exact False.elim (hdeg.elim hσ.ne' hD_pos.ne')
  · push Not at hdeg
    have hσ : 0 < σ := pos_iff_ne_zero.mpr hdeg.1
    have hD_pos : 0 < D := lt_of_le_of_ne hD (Ne.symm hdeg.2)
    set I : ℝ := (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal
    let r : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal D * (2 : ℝ≥0)⁻¹ ^ k
    have hcov_lt : ∀ k, Metric.coveringNumber (r k) (Set.univ : Set Z) < ⊤ := fun k ↦
      coveringNumber_lt_top_of_dudleyEntropyLinteg_lt_top hD_pos hE (r k)
        (mul_pos (Real.toNNReal_pos.mpr hD_pos) (by positivity))
    choose T_raw hT_raw_ne _ hT_raw_card hT_raw_cov using fun k ↦
      exists_finset_isCover_of_coveringNumber_lt_top (Set.univ_nonempty (α := Z)) (hcov_lt k)
    have hπ_raw_ex : ∀ k z, ∃ x ∈ T_raw k, dist z x ≤ D * (2 : ℝ)⁻¹ ^ k := fun k z ↦ by
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (hT_raw_cov k (Set.mem_univ z))
      exact ⟨x, hx, by simpa [r, Real.coe_toNNReal D hD] using Metric.mem_closedBall.mp hzx⟩
    choose π_raw hπ_raw_mem hπ_raw_dist using hπ_raw_ex
    let T : ℕ → Finset Z := fun k ↦ match k with | 0 => {z₀} | m + 1 => T_raw (m + 1)
    let π : ℕ → Z → Z := fun k ↦ match k with | 0 => fun _ ↦ z₀ | m + 1 => π_raw (m + 1)
    have hπ_mem : ∀ k z, π k z ∈ T k := fun k z ↦ by
      cases k with | zero => exact Finset.mem_singleton_self z₀ | succ m => exact hπ_raw_mem _ z
    have hπ_dist : ∀ k z, dist z (π k z) ≤ D * (2 : ℝ)⁻¹ ^ k := fun k z ↦ by
      cases k with | zero => simpa using hdiam z z₀ | succ m => exact hπ_raw_dist _ z
    let N : ℕ → ℕ := fun k ↦ (Metric.coveringNumber (r k) (Set.univ : Set Z)).toNat
    have hN_pos : ∀ k, 1 ≤ N k := fun k ↦ by
      dsimp only [N]; rw [← hT_raw_card k]; exact (hT_raw_ne k).card_pos
    have hN_mono : ∀ k, N k ≤ N (k + 1) := fun k ↦
      ENat.toNat_le_toNat (Metric.coveringNumber_anti (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)) (by positivity)))
        (hcov_lt (k + 1)).ne
    have hT_card_le : ∀ k, (T k).card ≤ N k := fun k ↦ by
      cases k with | zero => simpa [T] using hN_pos 0 | succ m => exact (hT_raw_card _).le
    let A : ℕ → Finset (Z × Z) := fun m ↦
      (T (m + 1) ×ˢ T m).filter (fun p ↦ dist p.1 p.2 ≤ 3 * D * (2 : ℝ)⁻¹ ^ (m + 1))
    let B : ℕ → Finset (Z × Z) := fun m ↦
      (T (m + 1) ×ˢ T (m + 1)).filter (fun p ↦ dist p.1 p.2 ≤ 3 * D * (2 : ℝ)⁻¹ ^ (m + 1))
    have hA_mem : ∀ m z, (π (m + 1) z, π m z) ∈ A m := fun m z ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hπ_mem (m + 1) z, hπ_mem m z⟩, ?_⟩
      have hsum : D * (2 : ℝ)⁻¹ ^ (m + 1) + D * (2 : ℝ)⁻¹ ^ m =
          3 * D * (2 : ℝ)⁻¹ ^ (m + 1) := by rw [pow_succ]; ring
      linarith [dist_triangle_left (π (m + 1) z) (π m z) z, hπ_dist m z, hπ_dist (m + 1) z]
    have hA_card : ∀ m, ((A m).card : ℝ) ≤ (N (m + 1) : ℝ) ^ 2 := fun m ↦ by
      exact_mod_cast (((Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _)).trans
        (Nat.mul_le_mul (hT_card_le (m + 1)) ((hT_card_le m).trans (hN_mono m)))).trans_eq
        (sq (N (m + 1))).symm
    have hB_card : ∀ m, ((B m).card : ℝ) ≤ (N (m + 1) : ℝ) ^ 2 := fun m ↦ by
      exact_mod_cast (((Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _)).trans
        (Nat.mul_le_mul (hT_card_le (m + 1)) (hT_card_le (m + 1)))).trans_eq
        (sq (N (m + 1))).symm
    let BadA : ℝ → Set Ω := fun u ↦
      ⋃ m, {ω | ∃ p ∈ A m, dudleyTauScaled Z σ D m u < |X p.1 ω - X p.2 ω|}
    let BadB : ℝ → Set Ω := fun u ↦
      ⋃ m, {ω | ∃ p ∈ B m, dudleyTauScaled Z σ D m u < |X p.1 ω - X p.2 ω|}
    have hBadA_prob : ∀ u, 0 ≤ u → μ.real (BadA u) ≤ Real.exp (-u ^ 2 / 2) := fun u _ ↦
      measureReal_iUnion_pair_bad_scaled_le hX_inc A (fun m ↦ ⟨_, hA_mem m z₀⟩)
        (fun m p hp ↦ (Finset.mem_filter.mp hp).2) hA_card u
    have hBadB_prob : ∀ u, 0 ≤ u → μ.real (BadB u) ≤ Real.exp (-u ^ 2 / 2) := fun u _ ↦
      measureReal_iUnion_pair_bad_scaled_le hX_inc B (fun m ↦ ⟨(π (m + 1) z₀, π (m + 1) z₀),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hπ_mem (m + 1) z₀, hπ_mem (m + 1) z₀⟩,
          by rw [dist_self]; positivity⟩⟩)
        (fun m p hp ↦ (Finset.mem_filter.mp hp).2) hB_card u
    let BadChain : ℕ → Set Ω := fun n ↦ BadA (n : ℝ) ∪ BadB (n : ℝ)
    let Ω₂ : Set Ω := ⋃ n : ℕ, (BadChain n)ᶜ
    have hΩ₂_meas : MeasurableSet Ω₂ := MeasurableSet.iUnion fun n ↦
      ((measurableSet_iUnion_pair_bad_scaled hX_inc D A n).union
        (measurableSet_iUnion_pair_bad_scaled hX_inc D B n)).compl
    have hΩ₂_ae : ∀ᵐ ω ∂μ, ω ∈ Ω₂ := by
      have hbc := ae_eventually_notMem_of_tsum_le_geom (μ := μ) (E := BadChain)
        (C := 2 * Real.exp (1 / 2)) (by positivity) fun n ↦ by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          refine ENNReal.ofReal_le_ofReal ((measureReal_union_le _ _).trans ?_)
          have h1 : 2 * Real.exp (-(n : ℝ) ^ 2 / 2) ≤
              2 * Real.exp (1 / 2) * (Real.exp (-1 / 2)) ^ n := by
            rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
            gcongr; nlinarith [sq_nonneg ((n : ℝ) - 1)]
          linarith [hBadA_prob n (Nat.cast_nonneg n), hBadB_prob n (Nat.cast_nonneg n)]
      exact hbc.mono fun ω hω ↦ let ⟨M, hM⟩ := Filter.eventually_atTop.mp hω
        Set.mem_iUnion.mpr ⟨M, hM M le_rfl⟩
    let Y : Z → Ω → ℝ := fun z ω ↦
      if ω ∈ Ω₂ then limUnder atTop (fun k ↦ X (π k z) ω) else X z₀ ω
    have hY_off : ∀ ω ∉ Ω₂, ∀ z : Z, Y z ω = X z₀ ω := fun ω hω z ↦ by
      dsimp only [Y]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hω h)
    have hnotA_of : ∀ u ω, ω ∉ BadA u → ∀ m, ∀ p ∈ A m,
        |X p.1 ω - X p.2 ω| ≤ dudleyTauScaled Z σ D m u := fun u ω hnot m p hp ↦
      not_lt.mp fun hlt ↦ hnot (Set.mem_iUnion.mpr ⟨m, p, hp, hlt⟩)
    have hY_tendsto : ∀ ω ∈ Ω₂, ∀ z : Z, Tendsto (fun k ↦ X (π k z) ω) atTop (𝓝 (Y z ω)) := by
      intro ω hω z; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_dist_le_of_summable (f := fun k ↦ X (π k z) ω)
          (fun m ↦ dudleyTauScaled Z σ D m n)
          (fun m ↦ by
            rw [Real.dist_eq, abs_sub_comm]
            exact hnotA_of n ω (fun h ↦ hn (Or.inl h)) m _ (hA_mem m z))
          (dudleyTauScaled_summable_and_le (σ := σ) hD_pos hE (Nat.cast_nonneg n)).1)
      have hY_eq : Y z ω = L := by dsimp only [Y]; split_ifs; exact hL.limUnder_eq
      simpa [hY_eq] using hL
    have hY_tail_est : ∀ ω, ∀ n : ℕ, ω ∉ BadChain n → ∀ m z,
        |Y z ω - X (π m z) ω| ≤ ∑' j : ℕ, dudleyTauScaled Z σ D (m + j) n := fun ω n hn m z ↦ by
      have hsum_shift : Summable (fun j : ℕ ↦ dudleyTauScaled Z σ D (m + j) n) := by
        simpa [Function.comp_def, Nat.add_comm] using
          (dudleyTauScaled_summable_and_le (σ := σ) hD_pos hE (Nat.cast_nonneg n)).1.comp_injective
            (add_left_injective m)
      refine le_of_tendsto (((hY_tendsto ω (Set.mem_iUnion.mpr ⟨n, hn⟩) z).comp
        (tendsto_add_atTop_nat m)).sub_const _).abs (Filter.Eventually.of_forall fun L ↦ ?_)
      have htel : X (π (L + m) z) ω - X (π m z) ω =
          ∑ j ∈ Finset.range L, (X (π (m + j + 1) z) ω - X (π (m + j) z) ω) := by
        simpa [add_comm L m, add_assoc] using
          (Finset.sum_range_sub (fun j ↦ X (π (m + j) z) ω) L).symm
      change |X (π (L + m) z) ω - X (π m z) ω| ≤ _
      rw [htel]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun j _ ↦
          hnotA_of n ω (fun h ↦ hn (Or.inl h)) (m + j) _ (hA_mem (m + j) z)).trans <|
          (hsum_shift.sum_le_tsum (Finset.range L) fun _ _ ↦ Real.sqrt_nonneg _)
    have hmod : ∀ z : Z, Y z =ᵐ[μ] X z := fun z ↦ by
      filter_upwards [hΩ₂_ae, tendsto_X_net_ae_scaled hX_inc hσ hD_pos π hπ_dist z] with ω hω ht
      exact tendsto_nhds_unique (hY_tendsto ω hω z) ht
    have huc : ∀ ω : Ω, UniformContinuous (fun z ↦ Y z ω) := fun ω ↦ by
      by_cases hω : ω ∈ Ω₂
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
        have hnotB : ∀ m, ∀ p ∈ B m, |X p.1 ω - X p.2 ω| ≤ dudleyTauScaled Z σ D m n :=
          fun m p hp ↦ not_lt.mp fun hlt ↦ hn (Or.inr (Set.mem_iUnion.mpr ⟨m, p, hp, hlt⟩))
        rw [Metric.uniformContinuous_iff]; intro ε hε
        have hτ_s := (dudleyTauScaled_summable_and_le (σ := σ) hD_pos hE (Nat.cast_nonneg n)).1
        have htail0 : Tendsto (fun m : ℕ ↦ ∑' j : ℕ, dudleyTauScaled Z σ D (m + j) n)
            atTop (𝓝 0) := by
          have heq : ∀ m : ℕ, (∑' j : ℕ, dudleyTauScaled Z σ D (m + j) n) =
              (∑' j : ℕ, dudleyTauScaled Z σ D j n) -
                ∑ j ∈ Finset.range m, dudleyTauScaled Z σ D j n := fun m ↦ by
            have h := hτ_s.sum_add_tsum_nat_add m
            simp_rw [add_comm _ m] at h; linarith
          simp_rw [heq]
          exact sub_self (∑' j : ℕ, dudleyTauScaled Z σ D j n) ▸
            tendsto_const_nhds.sub hτ_s.tendsto_sum_tsum_nat
        obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htail0) (ε / 3) (by positivity)
        have hsum_m : dudleyTauScaled Z σ D m n +
            ∑' j : ℕ, dudleyTauScaled Z σ D (m + 1 + j) n < ε / 3 := by
          have h0 := hm m le_rfl
          have hnn : 0 ≤ ∑' j : ℕ, dudleyTauScaled Z σ D (m + j) n :=
            tsum_nonneg fun _ ↦ Real.sqrt_nonneg _
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
          have hshift : Summable (fun j : ℕ ↦ dudleyTauScaled Z σ D (m + j) n) := by
            simpa [Function.comp_def, Nat.add_comm] using
              hτ_s.comp_injective (add_left_injective m)
          rw [hshift.tsum_eq_zero_add] at h0
          simpa only [add_zero, Nat.add_comm 1, add_assoc] using h0
        refine ⟨D * (2 : ℝ)⁻¹ ^ (m + 1), by positivity, fun z w hzw ↦ ?_⟩
        have hBm : (π (m + 1) z, π (m + 1) w) ∈ B m := by
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hπ_mem (m + 1) z, hπ_mem (m + 1) w⟩, ?_⟩
          have htri := (dist_triangle (π (m + 1) z) z (π (m + 1) w)).trans
            (add_le_add_right (dist_triangle z w (π (m + 1) w)) _)
          rw [dist_comm (π (m + 1) z) z] at htri
          linarith [hπ_dist (m + 1) z, hπ_dist (m + 1) w, hzw]
        rw [Real.dist_eq]
        have hsplit : |Y z ω - Y w ω| ≤ |Y z ω - X (π (m + 1) z) ω| +
            |X (π (m + 1) z) ω - X (π (m + 1) w) ω| + |Y w ω - X (π (m + 1) w) ω| := by
          linarith [abs_sub_le (Y z ω) (X (π (m + 1) z) ω) (Y w ω),
            abs_sub_le (X (π (m + 1) z) ω) (X (π (m + 1) w) ω) (Y w ω),
            abs_sub_comm (X (π (m + 1) w) ω) (Y w ω)]
        have hB_est : |X (π (m + 1) z) ω - X (π (m + 1) w) ω| ≤ dudleyTauScaled Z σ D m ↑n :=
          hnotB m _ hBm
        have hT_nn : 0 ≤ dudleyTauScaled Z σ D m ↑n := Real.sqrt_nonneg _
        have hS_nn : 0 ≤ ∑' (j : ℕ), dudleyTauScaled Z σ D (m + 1 + j) ↑n :=
          tsum_nonneg fun _ ↦ Real.sqrt_nonneg _
        linarith [hY_tail_est ω n hn (m + 1) z, hB_est, hY_tail_est ω n hn (m + 1) w]
      · rw [show (fun z ↦ Y z ω) = fun _ ↦ X z₀ ω from funext (hY_off ω hω)]
        exact uniformContinuous_const
    have hY_meas : ∀ z : Z, Measurable (Y z) := fun z ↦
      measurable_of_tendsto_metrizable
        (f := fun k ω ↦ Ω₂.indicator (X (π k z)) ω + Ω₂ᶜ.indicator (X z₀) ω)
        (fun k ↦ ((hX_inc.measurable (π k z)).indicator hΩ₂_meas).add
          ((hX_inc.measurable z₀).indicator hΩ₂_meas.compl))
        (tendsto_pi_nhds.mpr fun ω ↦ by
          by_cases hω : ω ∈ Ω₂
          · simp_rw [Set.indicator_of_mem hω,
              Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω), add_zero]
            exact hY_tendsto ω hω z
          · simp [Set.indicator_of_notMem hω, Set.indicator_of_mem (Set.mem_compl hω),
              hY_off ω hω z])
    have hY_bdd : ∀ ω : Ω, BddAbove (Set.range (fun z : Z ↦ |Y z ω - X z₀ ω|)) := fun ω ↦ by
      by_cases hω : ω ∈ Ω₂
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
        exact ⟨∑' j, dudleyTauScaled Z σ D j n, by
          rintro _ ⟨z, rfl⟩; simpa [π] using hY_tail_est ω n hn 0 z⟩
      · exact ⟨0, by rintro _ ⟨z, rfl⟩; simp [hY_off ω hω z]⟩
    have hS_dense : Dense (⋃ k : ℕ, (T k : Set Z)) := by
      rw [Metric.dense_iff]; intro z ε hε
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hD_pos) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hkD : D * (2 : ℝ)⁻¹ ^ k < ε := by
        have h := mul_lt_mul_of_pos_left hk hD_pos; rwa [mul_div_cancel₀ _ hD_pos.ne'] at h
      exact ⟨π k z, Metric.mem_ball.mpr (by rw [dist_comm]; exact (hπ_dist k z).trans_lt hkD),
        Set.mem_iUnion.mpr ⟨k, Finset.mem_coe.mpr (hπ_mem k z)⟩⟩
    have hsup_meas : Measurable (fun ω ↦ ⨆ z : Z, |Y z ω - X z₀ ω|) :=
      measurable_ciSup_of_countable_dense_sub
        (Set.countable_iUnion fun k ↦ (T k).countable_toSet) hS_dense
        (fun z ↦ ((hY_meas z).sub (hX_inc.measurable z₀)).norm) (fun _ _ ↦ abs_nonneg _)
        (fun ω ↦ ((huc ω).continuous.sub continuous_const).abs) hY_bdd
    have htail_ge : ∀ u : ℝ, 0 ≤ u →
        μ.real {ω | 24 * (σ : ℝ) * D + 12 * (σ : ℝ) * I + 3 * (σ : ℝ) * D * u ≤
            ⨆ z : Z, |Y z ω - X z₀ ω|} ≤ Real.exp (-u ^ 2 / 2) := fun u hu ↦ by
      have h18 := dudleyTauScaled_summable_and_le (σ := σ) hD_pos hE hu
      have h18' : ∑' m, dudleyTauScaled Z σ D m u ≤
          18 * (σ : ℝ) * D + 12 * (σ : ℝ) * I + 3 * (σ : ℝ) * D * u := h18.2
      have hpos_prod : 0 < (σ : ℝ) * D := mul_pos (by exact_mod_cast hσ) hD_pos
      have hsub : {ω | 24 * (σ : ℝ) * D + 12 * (σ : ℝ) * I + 3 * (σ : ℝ) * D * u ≤
          ⨆ z : Z, |Y z ω - X z₀ ω|} ⊆ BadA u := fun ω hge ↦ by
        by_contra hnot
        have hsup_le : ⨆ z : Z, |Y z ω - X z₀ ω| ≤ ∑' m, dudleyTauScaled Z σ D m u := by
          refine ciSup_le fun z ↦ ?_
          by_cases hω2 : ω ∈ Ω₂
          · refine le_of_tendsto ((hY_tendsto ω hω2 z).sub_const (X z₀ ω)).abs
              (Filter.Eventually.of_forall fun L ↦ ?_)
            have htel : X (π L z) ω - X z₀ ω =
                ∑ m ∈ Finset.range L, (X (π (m + 1) z) ω - X (π m z) ω) := by
              simpa [π] using (Finset.sum_range_sub (fun m ↦ X (π m z) ω) L).symm
            rw [htel]
            exact (Finset.abs_sum_le_sum_abs _ _).trans <|
              (Finset.sum_le_sum fun m _ ↦ hnotA_of u ω hnot m _ (hA_mem m z)).trans <|
                h18.1.sum_le_tsum (Finset.range L) fun _ _ ↦ Real.sqrt_nonneg _
          · rw [hY_off ω hω2 z, sub_self, abs_zero]; exact tsum_nonneg fun _ ↦ Real.sqrt_nonneg _
        rw [Set.mem_ofPred_eq] at hge; linarith
      exact (measureReal_mono hsub).trans (hBadA_prob u hu)
    exact ⟨Y, hmod, huc, hY_bdd, hsup_meas,
      fun u hu ↦ (measureReal_mono
        (s₁ := {ω | 24 * (σ : ℝ) * D + 12 * (σ : ℝ) * I + 3 * (σ : ℝ) * D * u <
          ⨆ z : Z, |Y z ω - X z₀ ω|})
        (s₂ := {ω | 24 * (σ : ℝ) * D + 12 * (σ : ℝ) * I + 3 * (σ : ℝ) * D * u ≤
          ⨆ z : Z, |Y z ω - X z₀ ω|})
        fun _ hlt ↦ le_of_lt (Set.mem_ofPred_eq.mp hlt)).trans (htail_ge u hu),
      fun _ _ ↦ htail_ge⟩

omit [PseudoMetricSpace Z] in
private lemma sup_abs_sub_ae_eq_of_ae_eq {X Y : Z → Ω → ℝ} {μ : Measure Ω}
    (hall : ∀ᵐ ω ∂μ, ∀ z : Z, X z ω = Y z ω) (z₀ : Z) :
    (fun ω ↦ ⨆ z : Z, |X z ω - X z₀ ω|) =ᵐ[μ] (fun ω ↦ ⨆ z : Z, |Y z ω - X z₀ ω|) :=
  hall.mono fun ω hω ↦ congrArg iSup (funext fun z ↦ by rw [hω z])

omit [PseudoMetricSpace Z] in
private lemma sup_abs_ae_eq_of_ae_eq {X Y : Z → Ω → ℝ} {μ : Measure Ω}
    (hall : ∀ᵐ ω ∂μ, ∀ z : Z, X z ω = Y z ω) :
    (fun ω ↦ ⨆ z : Z, |X z ω|) =ᵐ[μ] (fun ω ↦ ⨆ z : Z, |Y z ω|) :=
  hall.mono fun ω hω ↦ congrArg iSup (funext fun z ↦ by rw [hω z])

private lemma exists_continuous_modification_sub_ae_eq [Nonempty Z] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX_inc : IsSubgaussianIncrementProcess X σ μ) (hX_sep : IsSeparableProcess X μ)
    (z₀ : Z) {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ z w : Z, dist z w ≤ D)
    (hE : dudleyEntropyLinteg (Set.univ : Set Z) D < ⊤) :
    ∃ Y : Z → Ω → ℝ, (∀ z : Z, Y z =ᵐ[μ] X z) ∧
      (∀ ω : Ω, UniformContinuous (fun z ↦ Y z ω)) ∧
      (∀ ω : Ω, BddAbove (Set.range (fun z : Z ↦ |Y z ω - X z₀ ω|))) ∧
      Measurable (fun ω ↦ ⨆ z : Z, |Y z ω - X z₀ ω|) ∧
      (∀ᵐ ω ∂μ, ∀ z : Z, X z ω = Y z ω) ∧
      (∀ u : ℝ, 0 ≤ u → μ.real {ω | 24 * (σ : ℝ) * D +
        12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
        3 * (σ : ℝ) * D * u < ⨆ z : Z, |Y z ω - X z₀ ω|} ≤ Real.exp (-u ^ 2 / 2)) ∧
      (0 < σ → 0 < D → ∀ u : ℝ, 0 ≤ u → μ.real {ω | 24 * (σ : ℝ) * D +
        12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
        3 * (σ : ℝ) * D * u ≤ ⨆ z : Z, |Y z ω - X z₀ ω|} ≤ Real.exp (-u ^ 2 / 2)) := by
  obtain ⟨Y, hmod, huc, hY_bdd, hmeas, hgt, hge⟩ :=
    hX_inc.exists_continuous_modification_sub_of_diam z₀ hD hdiam hE
  exact ⟨Y, hmod, huc, hY_bdd, hmeas, hX_sep.ae_eq_forall_of_ae_eq_continuous
    (fun z ↦ (hmod z).symm) (ae_of_all _ fun ω ↦ (huc ω).continuous), hgt, hge⟩

private lemma prob_le_of_measureReal_gt_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → ℝ) {T δ : ℝ} (hgt : μ.real {ω | T < f ω} ≤ δ) : 1 - δ ≤ μ.real {ω | f ω ≤ T} := by
  have hun : 1 ≤ μ.real {ω | f ω ≤ T} + μ.real {ω | T < f ω} :=
    (probReal_univ (μ := μ)).symm.le.trans
      ((measureReal_mono fun ω _ ↦ le_or_gt _ T).trans (measureReal_union_le _ _))
  linarith

/-- **Scale-Free Separated Dudley Sub-Gaussian Tail Bound (Strict Form)**:
For a Doob-separable $\sigma$-sub-Gaussian increment process $(X_z)_{z \in Z}$ on a nonempty
pseudometric space of diameter at most $D \ge 0$ with $\mathcal{J}(Z, D) < \infty$, the anchored
supremum $\sup_{z \in Z} |X_z - X_{z_0}|$ satisfies
$$\mu_{\mathbb{R}}\!\left(\sup_{z \in Z} |X_z - X_{z_0}| > 24\sigma D + 12\sigma \mathcal{J}(Z, D)
  + 3\sigma D u\right) \le e^{-u^2 / 2}$$
for all $u \ge 0$, degenerating cleanly at $\sigma = 0$ or $D = 0$. -/
theorem IsSubgaussianIncrementProcess.measureReal_sup_abs_sub_gt_le
    [Nonempty Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX_inc : IsSubgaussianIncrementProcess X σ μ) (hX_sep : IsSeparableProcess X μ)
    (z₀ : Z) {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ z w : Z, dist z w ≤ D)
    (hE : dudleyEntropyLinteg (Set.univ : Set Z) D < ⊤) {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | 24 * (σ : ℝ) * D +
        12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
        3 * (σ : ℝ) * D * u < ⨆ z : Z, |X z ω - X z₀ ω|} ≤
      Real.exp (-u ^ 2 / 2) := by
  obtain ⟨Y, _, _, _, _, hall_eq, htail_gt, _⟩ :=
    exists_continuous_modification_sub_ae_eq hX_inc hX_sep z₀ hD hdiam hE
  refine (measureReal_congr (t := {ω | 24 * (σ : ℝ) * D +
      12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
      3 * (σ : ℝ) * D * u < ⨆ z : Z, |Y z ω - X z₀ ω|})
    ((sup_abs_sub_ae_eq_of_ae_eq hall_eq z₀).mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, hω])).trans_le (htail_gt u hu)

/-- **Scale-Free Separated Dudley Sub-Gaussian Tail Bound (Non-Strict Form)**:
When $\sigma > 0$ and $D > 0$, the non-strict tail probability also obeys the identical
$e^{-u^2 / 2}$ bound without any factor-of-$2$ or additive constant penalty. -/
theorem IsSubgaussianIncrementProcess.measureReal_sup_abs_sub_ge_le
    [Nonempty Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX_inc : IsSubgaussianIncrementProcess X σ μ) (hX_sep : IsSeparableProcess X μ)
    (z₀ : Z) (hσ : 0 < σ) {D : ℝ} (hD : 0 < D) (hdiam : ∀ z w : Z, dist z w ≤ D)
    (hE : dudleyEntropyLinteg (Set.univ : Set Z) D < ⊤) {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | 24 * (σ : ℝ) * D +
        12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
        3 * (σ : ℝ) * D * u ≤ ⨆ z : Z, |X z ω - X z₀ ω|} ≤
      Real.exp (-u ^ 2 / 2) := by
  obtain ⟨Y, _, _, _, _, hall_eq, _, htail_ge⟩ :=
    exists_continuous_modification_sub_ae_eq hX_inc hX_sep z₀ hD.le hdiam hE
  refine (measureReal_congr (t := {ω | 24 * (σ : ℝ) * D +
      12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
      3 * (σ : ℝ) * D * u ≤ ⨆ z : Z, |Y z ω - X z₀ ω|})
    ((sup_abs_sub_ae_eq_of_ae_eq hall_eq z₀).mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, hω])).trans_le (htail_ge hσ hD u hu)

/-- **High-Probability Quantile Form of the Separated Dudley Tail Bound**:
For every $\delta \in (0, 1]$ and $D \ge 0$, with probability at least $1 - \delta$,
$\sup_{z \in Z} |X_z - X_{z_0}| \le 24\sigma D + 12\sigma \mathcal{J}(Z, D) +
3\sigma D \sqrt{2\log(2 / \delta)}$. -/
theorem IsSubgaussianIncrementProcess.prob_sup_abs_sub_le
    [Nonempty Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX_inc : IsSubgaussianIncrementProcess X σ μ) (hX_sep : IsSeparableProcess X μ)
    (z₀ : Z) {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ z w : Z, dist z w ≤ D)
    (hE : dudleyEntropyLinteg (Set.univ : Set Z) D < ⊤) {δ : ℝ} (hδ : 0 < δ) (_hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | ⨆ z : Z, |X z ω - X z₀ ω| ≤
        24 * (σ : ℝ) * D +
          12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
          3 * (σ : ℝ) * D * √(2 * Real.log (2 / δ))} := by
  let u : ℝ := √(2 * Real.log (2 / δ))
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ]; linarith)
  refine prob_le_of_measureReal_gt_le (fun ω ↦ ⨆ z : Z, |X z ω - X z₀ ω|) ?_
  refine (hX_inc.measureReal_sup_abs_sub_gt_le hX_sep z₀ hD hdiam hE
    (Real.sqrt_nonneg _)).trans ?_
  have hexp : Real.exp (-u ^ 2 / 2) = δ / 2 := by
    dsimp only [u]
    rw [Real.sq_sqrt (mul_nonneg zero_le_two hlog_nn),
      show -(2 * Real.log (2 / δ)) / 2 = -Real.log (2 / δ) by ring,
      Real.exp_neg, Real.exp_log (by positivity), inv_div]
  linarith

/-- **Unanchored Separated Dudley Sub-Gaussian Tail Bound**:
If the anchor marginal $X_{z_0}$ is $\sigma_0^2$-sub-Gaussian, then for all $D \ge 0$ and
$u \ge 0$,
$$\mu_{\mathbb{R}}\!\left(\sup_{z \in Z} |X_z| > 24\sigma D + 12\sigma \mathcal{J}(Z, D) +
  \sqrt{2\sigma_0^2 \log 2} + (3\sigma D + \sigma_0) u\right) \le 2 e^{-u^2 / 2}.$$ -/
theorem IsSubgaussianIncrementProcess.measureReal_sup_abs_gt_le
    [Nonempty Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX_inc : IsSubgaussianIncrementProcess X σ μ) (hX_sep : IsSeparableProcess X μ)
    {z₀ : Z} {σ₀ : ℝ≥0} (hX₀ : HasSubgaussianMGF (X z₀) (σ₀ ^ 2) μ)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ z w : Z, dist z w ≤ D)
    (hE : dudleyEntropyLinteg (Set.univ : Set Z) D < ⊤) {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | 24 * (σ : ℝ) * D +
        12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
        √(2 * (σ₀ : ℝ) ^ 2 * Real.log 2) + (3 * (σ : ℝ) * D + (σ₀ : ℝ)) * u <
          ⨆ z : Z, |X z ω|} ≤
      2 * Real.exp (-u ^ 2 / 2) := by
  obtain ⟨Y, _, _, hY_bdd, _, hall_eq, htail_gt, _⟩ :=
    exists_continuous_modification_sub_ae_eq hX_inc hX_sep z₀ hD hdiam hE
  let T_inc : ℝ := 24 * (σ : ℝ) * D +
    12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal + 3 * (σ : ℝ) * D * u
  let T₀ : ℝ := √(2 * (σ₀ : ℝ) ^ 2 * Real.log 2) + (σ₀ : ℝ) * u
  rw [show 24 * (σ : ℝ) * D +
      12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
      √(2 * (σ₀ : ℝ) ^ 2 * Real.log 2) + (3 * (σ : ℝ) * D + (σ₀ : ℝ)) * u = T_inc + T₀ by ring,
    measureReal_congr (t := {ω | T_inc + T₀ < ⨆ z : Z, |Y z ω|})
      ((sup_abs_ae_eq_of_ae_eq hall_eq).mono fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, hω])]
  have hsub : {ω | T_inc + T₀ < ⨆ z : Z, |Y z ω|} ⊆
      {ω | T_inc < ⨆ z : Z, |Y z ω - X z₀ ω|} ∪ {ω | T₀ < |X z₀ ω|} := fun ω hlt ↦ by
    by_contra hnot
    have h1 : ⨆ z : Z, |Y z ω - X z₀ ω| ≤ T_inc := not_lt.mp fun h ↦ hnot (Or.inl h)
    have h2 : |X z₀ ω| ≤ T₀ := not_lt.mp fun h ↦ hnot (Or.inr h)
    have htri : ∀ z, |Y z ω| ≤ |Y z ω - X z₀ ω| + |X z₀ ω| := fun z ↦ by
      simpa using abs_add_le (Y z ω - X z₀ ω) (X z₀ ω)
    exact hlt.not_ge (ciSup_le fun z ↦ (htri z).trans
      (add_le_add ((le_ciSup (hY_bdd ω) z).trans h1) h2))
  have hprob₀ : μ.real {ω | T₀ < |X z₀ ω|} ≤ Real.exp (-u ^ 2 / 2) := by
    have hτ_le : √(2 * ((σ₀ ^ 2 : ℝ≥0) : ℝ) * (Real.log 2 + u ^ 2 / 2)) ≤ T₀ := by
      rw [show 2 * ((σ₀ ^ 2 : ℝ≥0) : ℝ) * (Real.log 2 + u ^ 2 / 2) =
          2 * (σ₀ : ℝ) ^ 2 * Real.log 2 + ((σ₀ : ℝ) * u) ^ 2 by push_cast; ring]
      exact (sqrt_add_le_sqrt_add_sqrt
        (mul_nonneg (by positivity) (Real.log_nonneg one_le_two)) (sq_nonneg _)).trans_eq
        (by rw [Real.sqrt_sq (mul_nonneg σ₀.coe_nonneg hu)])
    refine (measureReal_mono (s₁ := {ω | T₀ < |X z₀ ω|})
      (s₂ := {ω | √(2 * ((σ₀ ^ 2 : ℝ≥0) : ℝ) * (Real.log 2 + u ^ 2 / 2)) < |X z₀ ω|})
      fun _ h ↦ hτ_le.trans_lt (Set.mem_ofPred_eq.mp h)).trans ?_
    simpa [neg_div] using hX₀.measure_abs_gt_sqrt_le (δ := u ^ 2 / 2) (by positivity)
  calc μ.real {ω | T_inc + T₀ < ⨆ z : Z, |Y z ω|}
    _ ≤ μ.real ({ω | T_inc < ⨆ z : Z, |Y z ω - X z₀ ω|} ∪ {ω | T₀ < |X z₀ ω|}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | T_inc < ⨆ z : Z, |Y z ω - X z₀ ω|} + μ.real {ω | T₀ < |X z₀ ω|} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-u ^ 2 / 2) := by linarith [htail_gt u hu, hprob₀]

/-- **Unanchored High-Probability Quantile Bound**:
Under the hypotheses of `measureReal_sup_abs_gt_le`, for every $\delta \in (0, 1]$, with
probability at least $1 - \delta$,
$\sup_{z \in Z} |X_z| \le 24\sigma D + 12\sigma \mathcal{J}(Z, D) + \sqrt{2\sigma_0^2 \log 2} +
(3\sigma D + \sigma_0)\sqrt{2\log(2 / \delta)}$. -/
theorem IsSubgaussianIncrementProcess.prob_sup_abs_le
    [Nonempty Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX_inc : IsSubgaussianIncrementProcess X σ μ) (hX_sep : IsSeparableProcess X μ)
    {z₀ : Z} {σ₀ : ℝ≥0} (hX₀ : HasSubgaussianMGF (X z₀) (σ₀ ^ 2) μ)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ z w : Z, dist z w ≤ D)
    (hE : dudleyEntropyLinteg (Set.univ : Set Z) D < ⊤) {δ : ℝ} (hδ : 0 < δ) (_hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | ⨆ z : Z, |X z ω| ≤
        24 * (σ : ℝ) * D +
          12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
          √(2 * (σ₀ : ℝ) ^ 2 * Real.log 2) +
          (3 * (σ : ℝ) * D + (σ₀ : ℝ)) * √(2 * Real.log (2 / δ))} := by
  let u : ℝ := √(2 * Real.log (2 / δ))
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [one_le_div hδ]; linarith)
  refine prob_le_of_measureReal_gt_le (fun ω ↦ ⨆ z : Z, |X z ω|) ?_
  refine (hX_inc.measureReal_sup_abs_gt_le hX_sep hX₀ hD hdiam hE
    (Real.sqrt_nonneg _)).trans ?_
  have hexp : 2 * Real.exp (-u ^ 2 / 2) = δ := by
    dsimp only [u]
    rw [Real.sq_sqrt (mul_nonneg zero_le_two hlog_nn),
      show -(2 * Real.log (2 / δ)) / 2 = -Real.log (2 / δ) by ring,
      Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring
  exact hexp.le

end SeparatedTail

/-! ### 2. Expectation Bounds and Bridge to `dudleyEntropyIntegral` -/

section ExpectationAndBridge

variable {Z Ω : Type*} [PseudoMetricSpace Z] [MeasurableSpace Ω]

private lemma integrable_and_integral_le_of_linear_subgaussian_tail {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Ω → ℝ} (hS_meas : Measurable S) (hS_nn : ∀ ω, 0 ≤ S ω)
    {A B : ℝ} (hB : 0 < B)
    (htail : ∀ u : ℝ, 0 ≤ u → μ.real {ω | A + B * u ≤ S ω} ≤ Real.exp (-u ^ 2 / 2)) :
    Integrable S μ ∧ ∫ ω, S ω ∂μ ≤ A + 4 * B := by
  let W : Ω → ℝ := fun ω ↦ max (S ω - A) 0
  have hW_meas : Measurable W := (hS_meas.sub measurable_const).max measurable_const
  have hW_nn : ∀ ω, 0 ≤ W ω := fun _ ↦ le_max_right _ _
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul_of_measurable μ hW_nn hW_meas
    (fun _ _ ↦ intervalIntegrable_const) measurable_const (fun _ _ ↦ zero_le_one)
  simp_rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, ENNReal.ofReal_one,
    mul_one] at hlayer
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), μ {ω | t ≤ W ω} ≤
      ENNReal.ofReal (Real.exp (1 / 2) * Real.exp ((-B⁻¹) * t)) := fun t ht ↦ by
    have hset : {ω | t ≤ W ω} = {ω | A + B * (t / B) ≤ S ω} := by
      have hmul : B * (t / B) = t := mul_div_cancel₀ t hB.ne'
      ext ω; simp only [W, Set.mem_ofPred_eq, le_max_iff, hmul]
      exact ⟨fun h ↦ h.elim (fun _ ↦ by linarith) (fun _ ↦ by linarith [Set.mem_Ioi.mp ht]),
        fun _ ↦ Or.inl (by linarith)⟩
    have hexp : -(t / B) ^ 2 / 2 ≤ 1 / 2 + (-B⁻¹) * t := by
      have hdiff : (1 / 2 + (-B⁻¹) * t) - (-(t / B) ^ 2 / 2) = (t / B - 1) ^ 2 / 2 := by
        field_simp [hB.ne']; ring
      linarith [sq_nonneg (t / B - 1)]
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal ((htail (t / B) (div_nonneg (Set.mem_Ioi.mp ht).le hB.le)).trans
      ((Real.exp_le_exp.mpr hexp).trans_eq (Real.exp_add _ _)))
  have hW_lint : ∫⁻ ω, ENNReal.ofReal (W ω) ∂μ ≤ ENNReal.ofReal (4 * B) := by
    rw [hlayer]; refine (setLIntegral_mono' measurableSet_Ioi hpt).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi
        (neg_lt_zero.mpr (inv_pos.mpr hB)) 0).const_mul _) (ae_of_all _ fun _ ↦ by positivity),
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hB)) 0,
      mul_zero, Real.exp_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul : Real.exp (1 / 2) * (-1 / -B⁻¹) = Real.exp (1 / 2) * B := by field_simp [hB.ne']
    have he_lt : Real.exp (1 / 2) < 4 := lt_of_le_of_lt
      (Real.exp_le_exp.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1)) (by linarith [Real.exp_one_lt_d9])
    nlinarith
  have hW_int : Integrable W μ := ⟨hW_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hW_nn)).mpr (hW_lint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hW_le : ∫ ω, W ω ∂μ ≤ 4 * B := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    (by rwa [ofReal_integral_eq_lintegral_ofReal hW_int (ae_of_all _ hW_nn)])
  have hpt_le : ∀ ω, S ω ≤ A + W ω := fun ω ↦ by linarith [le_max_left (S ω - A) 0]
  have hS_int : Integrable S μ := ((integrable_const A).add hW_int).mono'
    hS_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hS_nn ω)]; exact hpt_le ω)
  have hmono := (integral_mono hS_int ((integrable_const A).add hW_int) hpt_le).trans_eq
    (integral_add (integrable_const A) hW_int)
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  exact ⟨hS_int, by linarith⟩

private lemma ae_sup_abs_sub_eq_zero_of_deg [Nonempty Z] {μ : Measure Ω}
    {X : Z → Ω → ℝ} {σ : ℝ≥0} (hX_inc : IsSubgaussianIncrementProcess X σ μ)
    (hX_sep : IsSeparableProcess X μ) (z₀ : Z) {D : ℝ} (hdiam : ∀ z w : Z, dist z w ≤ D)
    (hdeg : σ = 0 ∨ D = 0) : (fun ω ↦ ⨆ z : Z, |X z ω - X z₀ ω|) =ᵐ[μ] 0 := by
  exact (hX_sep.ae_eq_forall_of_ae_eq_continuous
    (fun z ↦ ae_eq_anchor_of_sigma_zero_or_diam_zero hX_inc z₀ hdiam hdeg z)
    (ae_of_all _ fun _ ↦ continuous_const)).mono fun ω hω ↦ by
    have heq : (fun z : Z ↦ |X z ω - X z₀ ω|) = fun _ ↦ (0 : ℝ) :=
      funext fun z ↦ by rw [hω z, sub_self, abs_zero]
    dsimp only [Pi.zero_apply]; rw [heq, ciSup_const]

private lemma integrable_and_integral_sup_abs_sub_le [Nonempty Z] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX_inc : IsSubgaussianIncrementProcess X σ μ) (hX_sep : IsSeparableProcess X μ)
    (z₀ : Z) {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ z w : Z, dist z w ≤ D)
    (hE : dudleyEntropyLinteg (Set.univ : Set Z) D < ⊤) :
    Integrable (fun ω ↦ ⨆ z : Z, |X z ω - X z₀ ω|) μ ∧
      ∫ ω, (⨆ z : Z, |X z ω - X z₀ ω|) ∂μ ≤
        36 * (σ : ℝ) * D + 12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal := by
  by_cases hdeg : σ = 0 ∨ D = 0
  · have hae := ae_sup_abs_sub_eq_zero_of_deg hX_inc hX_sep z₀ hdiam hdeg
    refine ⟨(integrable_zero _ _ _).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, Pi.zero_def, integral_zero]; positivity
  · push Not at hdeg
    have hσ : 0 < σ := pos_iff_ne_zero.mpr hdeg.1
    have hD_pos : 0 < D := lt_of_le_of_ne hD (Ne.symm hdeg.2)
    obtain ⟨Y, _, _, hY_bdd, hSY_meas, hall_eq, _, htail_ge⟩ :=
      exists_continuous_modification_sub_ae_eq hX_inc hX_sep z₀ hD hdiam hE
    have hsup_ae := sup_abs_sub_ae_eq_of_ae_eq hall_eq z₀
    obtain ⟨hint, hbd⟩ := integrable_and_integral_le_of_linear_subgaussian_tail hSY_meas
      (fun ω ↦ (abs_nonneg _).trans (le_ciSup (hY_bdd ω) z₀))
      (mul_pos (mul_pos (by norm_num) (by exact_mod_cast hσ)) hD_pos) (htail_ge hσ hD_pos)
    refine ⟨hint.congr hsup_ae.symm, ?_⟩
    rw [integral_congr_ae hsup_ae]; linarith

/-- **$L^1$ Integrability of the Anchored Increment Supremum**:
Under the hypotheses of `measureReal_sup_abs_sub_gt_le`, $\omega \mapsto \sup_{z \in Z}
|X_z(\omega) - X_{z_0}(\omega)|$ is integrable under $\mu$. -/
theorem IsSubgaussianIncrementProcess.integrable_sup_abs_sub
    [Nonempty Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX_inc : IsSubgaussianIncrementProcess X σ μ) (hX_sep : IsSeparableProcess X μ)
    (z₀ : Z) {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ z w : Z, dist z w ≤ D)
    (hE : dudleyEntropyLinteg (Set.univ : Set Z) D < ⊤) :
    Integrable (fun ω ↦ ⨆ z : Z, |X z ω - X z₀ ω|) μ :=
  (integrable_and_integral_sup_abs_sub_le hX_inc hX_sep z₀ hD hdiam hE).1

/-- **Scale-Free Dudley Expectation Bound**:
Under the hypotheses of `measureReal_sup_abs_sub_gt_le`,
$$\int_\Omega \sup_{z \in Z} |X_z(\omega) - X_{z_0}(\omega)|\,d\mu(\omega)
  \le 36\sigma D + 12\sigma \mathcal{J}(Z, D).$$ -/
theorem IsSubgaussianIncrementProcess.integral_sup_abs_sub_le
    [Nonempty Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX_inc : IsSubgaussianIncrementProcess X σ μ) (hX_sep : IsSeparableProcess X μ)
    (z₀ : Z) {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ z w : Z, dist z w ≤ D)
    (hE : dudleyEntropyLinteg (Set.univ : Set Z) D < ⊤) :
    ∫ ω, (⨆ z : Z, |X z ω - X z₀ ω|) ∂μ ≤
      36 * (σ : ℝ) * D + 12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal :=
  (integrable_and_integral_sup_abs_sub_le hX_inc hX_sep z₀ hD hdiam hE).2

/-- **Unanchored $L^1$ Integrability of the Process Supremum**:
If in addition $X_{z_0}$ is $\sigma_0^2$-sub-Gaussian, then $\omega \mapsto \sup_{z \in Z}
|X_z(\omega)|$ is integrable under $\mu$. -/
theorem IsSubgaussianIncrementProcess.integrable_sup_abs
    [Nonempty Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX_inc : IsSubgaussianIncrementProcess X σ μ) (hX_sep : IsSeparableProcess X μ)
    {z₀ : Z} {σ₀ : ℝ≥0} (hX₀ : HasSubgaussianMGF (X z₀) (σ₀ ^ 2) μ)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ z w : Z, dist z w ≤ D)
    (hE : dudleyEntropyLinteg (Set.univ : Set Z) D < ⊤) :
    Integrable (fun ω ↦ ⨆ z : Z, |X z ω|) μ := by
  obtain ⟨Y, hmod, huc, hY_bdd, _, hall_eq, _, _⟩ :=
    exists_continuous_modification_sub_ae_eq hX_inc hX_sep z₀ hD hdiam hE
  have htri : ∀ z ω, |Y z ω| ≤ |Y z ω - X z₀ ω| + |X z₀ ω| := fun z ω ↦ by
    simpa using abs_add_le (Y z ω - X z₀ ω) (X z₀ ω)
  have hY_abs_bdd : ∀ ω, BddAbove (Set.range (fun z : Z ↦ |Y z ω|)) := fun ω ↦ by
    obtain ⟨M, hM⟩ := hY_bdd ω
    exact ⟨M + |X z₀ ω|, by
      rintro _ ⟨z, rfl⟩; exact (htri z ω).trans (add_le_add (hM ⟨z, rfl⟩) le_rfl)⟩
  have ⟨S_cnt, hS_count, hS_dense, _⟩ := hX_sep
  have : Countable S_cnt := hS_count.to_subtype
  have hsupY_aemeas : AEStronglyMeasurable (fun ω ↦ ⨆ z : Z, |Y z ω|) μ := by
    rw [ciSup_eq_toReal_iSup_ofReal_dense hS_dense (fun _ _ ↦ abs_nonneg _)
      (fun ω ↦ (huc ω).continuous.abs) hY_abs_bdd]
    exact (AEMeasurable.iSup fun y : S_cnt ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      ((hX_inc.measurable y.1).aemeasurable.congr (hmod y.1).symm).norm).ennreal_toReal
      |>.aestronglyMeasurable
  have hdom_int := (hX_inc.integrable_sup_abs_sub hX_sep z₀ hD hdiam hE).add hX₀.integrable.norm
  refine (hdom_int.mono' hsupY_aemeas ?_).congr
    (sup_abs_ae_eq_of_ae_eq (hall_eq.mono fun _ h z ↦ (h z).symm))
  filter_upwards [hall_eq] with ω hω
  rw [Real.norm_of_nonneg ((abs_nonneg _).trans (le_ciSup (hY_abs_bdd ω) z₀))]
  refine ciSup_le fun z ↦ ?_
  have hsub_eq : (⨆ w : Z, |X w ω - X z₀ ω|) = ⨆ w : Z, |Y w ω - X z₀ ω| :=
    congrArg iSup (funext fun w ↦ by rw [hω w])
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, hsub_eq]
  exact (htri z ω).trans (add_le_add (le_ciSup (hY_bdd ω) z) le_rfl)

/-- **Unanchored Scale-Free Dudley Expectation Bound**:
If $X_{z_0}$ is $\sigma_0^2$-sub-Gaussian, then
$$\int_\Omega \sup_{z \in Z} |X_z(\omega)|\,d\mu(\omega)
  \le 36\sigma D + 12\sigma \mathcal{J}(Z, D) + \sigma_0.$$ -/
theorem IsSubgaussianIncrementProcess.integral_sup_abs_le
    [Nonempty Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Z → Ω → ℝ} {σ : ℝ≥0}
    (hX_inc : IsSubgaussianIncrementProcess X σ μ) (hX_sep : IsSeparableProcess X μ)
    {z₀ : Z} {σ₀ : ℝ≥0} (hX₀ : HasSubgaussianMGF (X z₀) (σ₀ ^ 2) μ)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ z w : Z, dist z w ≤ D)
    (hE : dudleyEntropyLinteg (Set.univ : Set Z) D < ⊤) :
    ∫ ω, (⨆ z : Z, |X z ω|) ∂μ ≤
      36 * (σ : ℝ) * D + 12 * (σ : ℝ) * (dudleyEntropyLinteg (Set.univ : Set Z) D).toReal +
        (σ₀ : ℝ) := by
  obtain ⟨Y, _, _, hY_bdd, _, hall_eq, _, _⟩ :=
    exists_continuous_modification_sub_ae_eq hX_inc hX_sep z₀ hD hdiam hE
  have hpt : ∀ᵐ ω ∂μ, (⨆ z : Z, |X z ω|) ≤ (⨆ z : Z, |X z ω - X z₀ ω|) + |X z₀ ω| := by
    filter_upwards [hall_eq] with ω hω
    have h1 : (⨆ z : Z, |X z ω|) = ⨆ z : Z, |Y z ω| := congrArg iSup (funext fun z ↦ by rw [hω z])
    have h2 : (⨆ z : Z, |X z ω - X z₀ ω|) = ⨆ z : Z, |Y z ω - X z₀ ω| :=
      congrArg iSup (funext fun z ↦ by rw [hω z])
    rw [h1, h2]
    exact ciSup_le fun z ↦ (by simpa using abs_add_le (Y z ω - X z₀ ω) (X z₀ ω) :
      |Y z ω| ≤ |Y z ω - X z₀ ω| + |X z₀ ω|).trans (add_le_add (le_ciSup (hY_bdd ω) z) le_rfl)
  have hint_sub := hX_inc.integrable_sup_abs_sub hX_sep z₀ hD hdiam hE
  have hint_abs0 : Integrable (fun ω ↦ |X z₀ ω|) μ := hX₀.integrable.norm
  have hmono := (integral_mono_ae (hX_inc.integrable_sup_abs hX_sep hX₀ hD hdiam hE)
    (hint_sub.add hint_abs0) hpt).trans_eq (integral_add hint_sub hint_abs0)
  have habs0_le : ∫ ω, |X z₀ ω| ∂μ ≤ (σ₀ : ℝ) := by
    rcases eq_or_lt_of_le (NNReal.coe_nonneg σ₀) with h0 | hpos
    · have h0' : σ₀ ^ 2 = 0 := by rw [NNReal.coe_eq_zero.mp h0.symm]; simp
      have hae0 : (fun ω ↦ |X z₀ ω|) =ᵐ[μ] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        exact measure_mono_null (fun ω hne ↦ lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne))
          (h0' ▸ hX₀).measure_abs_pos_eq_zero_of_zero
      rw [integral_congr_ae hae0, Pi.zero_def, integral_zero, ← h0]
    · have hsq_int : Integrable (fun ω ↦ X z₀ ω ^ 2) μ := (hX₀.memLp 2).integrable_sq
      have hsq_le : ∫ ω, X z₀ ω ^ 2 ∂μ ≤ (σ₀ : ℝ) ^ 2 := by simpa using hX₀.integral_sq_le
      have hle := integral_mono hint_abs0
        ((hsq_int.add (integrable_const ((σ₀ : ℝ) ^ 2))).div_const (2 * (σ₀ : ℝ))) fun ω ↦ by
          rw [Pi.add_apply, le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (|X z₀ ω| - (σ₀ : ℝ)), sq_abs (X z₀ ω)]
      simp only [Pi.add_apply] at hle
      rw [integral_div, integral_add hsq_int (integrable_const _), integral_const,
        probReal_univ, smul_eq_mul, one_mul] at hle
      have hdiv : ((σ₀ : ℝ) ^ 2 + (σ₀ : ℝ) ^ 2) / (2 * (σ₀ : ℝ)) = (σ₀ : ℝ) := by
        field_simp [hpos.ne']; ring
      linarith [div_le_div_of_nonneg_right (add_le_add_left hsq_le ((σ₀ : ℝ) ^ 2))
        (by positivity : 0 ≤ 2 * (σ₀ : ℝ))]
  linarith [hX_inc.integral_sup_abs_sub_le hX_sep z₀ hD hdiam hE]

/-- Finiteness of `dudleyEntropyLinteg S D` implies Bochner integrability of the Dudley covering
entropy integrand $\varepsilon \mapsto \sqrt{\log N(\varepsilon, S, d)}$ on $(0, D]$. -/
theorem integrableOn_dudleyEntropyIntegrand_of_dudleyEntropyLinteg_lt_top {S : Set Z} {D : ℝ}
    (hE : dudleyEntropyLinteg S D < ⊤) :
    IntegrableOn (fun ε : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ)))
      (Set.Ioc 0 D) := by
  rcases le_or_gt D 0 with hD | hD
  · rw [Set.Ioc_eq_empty (not_lt.mpr hD)]; exact integrableOn_empty
  · have hofReal : ∀ ε ∈ Set.Ioc 0 D,
        ENNReal.ofReal (√(Real.log ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))) =
          (metricEntropy S ε) ^ (1 / 2 : ℝ) := fun ε hε ↦
      (metricEntropy_rpow_eq_ofReal_sqrt_of_ne_top
        (coveringNumber_lt_top_of_dudleyEntropyLinteg_lt_top hD hE (Real.toNNReal ε)
          (Real.toNNReal_pos.mpr hε.1)).ne).symm
    refine ⟨(((measurable_metricEntropy S).pow_const (1 / 2 : ℝ)).ennreal_toReal
      |>.aestronglyMeasurable).congr ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε ↦ by
        dsimp only; rw [← hofReal ε hε, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]),
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)).mpr ?_⟩
    simpa [dudleyEntropyLinteg_def] using
      (setLIntegral_congr_fun measurableSet_Ioc hofReal).trans_lt hE

/-- **Bridge Between Extended and Bochner Dudley Entropy Integrals**:
Whenever `dudleyEntropyLinteg S D < ⊤`, `(dudleyEntropyLinteg S D).toReal` coincides with
`dudleyEntropyIntegral D S`. -/
theorem toReal_dudleyEntropyLinteg_eq_dudleyEntropyIntegral {S : Set Z} {D : ℝ}
    (hE : dudleyEntropyLinteg S D < ⊤) :
    (dudleyEntropyLinteg S D).toReal = dudleyEntropyIntegral D S := by
  rcases le_or_gt D 0 with hD | hD
  · rw [dudleyEntropyLinteg_of_nonpos S hD, ENNReal.toReal_zero, dudleyEntropyIntegral_of_nonpos hD]
  · have hofReal : ENNReal.ofReal (dudleyEntropyIntegral D S) = dudleyEntropyLinteg S D := by
      rw [dudleyEntropyIntegral_def,
        ofReal_integral_eq_lintegral_ofReal
          (integrableOn_dudleyEntropyIntegrand_of_dudleyEntropyLinteg_lt_top hE)
          (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _), dudleyEntropyLinteg_def]
      exact setLIntegral_congr_fun measurableSet_Ioc fun ε hε ↦
        (metricEntropy_rpow_eq_ofReal_sqrt_of_ne_top
          (coveringNumber_lt_top_of_dudleyEntropyLinteg_lt_top hD hE (Real.toNNReal ε)
            (Real.toNNReal_pos.mpr hε.1)).ne).symm
    rw [← hofReal, ENNReal.toReal_ofReal (dudleyEntropyIntegral_nonneg D S)]

private lemma coveringNumber_toNat_pos_of_Ioc {S : Set Z} (hS : S.Nonempty) {D : ℝ} (hD : 0 < D)
    (hE : dudleyEntropyLinteg S D < ⊤) {ε : ℝ} (hε : ε ∈ Set.Ioc 0 D) :
    (0 : ℝ) < (Metric.coveringNumber (Real.toNNReal ε) S).toNat :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ (Metric.coveringNumber_pos_iff.mpr hS).ne'
    ((ENat.natCast_toNat (coveringNumber_lt_top_of_dudleyEntropyLinteg_lt_top hD hE
      (Real.toNNReal ε) (Real.toNNReal_pos.mpr hε.1)).ne).symm.trans (by simp [h0])))

private lemma sqrt_log_two_mul_nat_le (n : ℕ) (hn : 0 < (n : ℝ)) :
    √(Real.log (2 * (n : ℝ))) ≤ √(Real.log (n : ℝ)) + √(Real.log 2) := by
  rw [Real.log_mul two_ne_zero hn.ne', add_comm (Real.log 2)]
  exact sqrt_add_le_sqrt_add_sqrt (Real.log_natCast_nonneg _) (Real.log_nonneg one_le_two)

private lemma integrableOn_absDudleyEntropyIntegrand_of_dudleyEntropyLinteg_lt_top
    {S : Set Z} {D : ℝ} (hE : dudleyEntropyLinteg S D < ⊤) :
    IntegrableOn
      (fun ε : ℝ ↦ √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))))
      (Set.Ioc 0 D) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [Metric.coveringNumber_empty]
  · rcases le_or_gt D 0 with hD | hD
    · rw [Set.Ioc_eq_empty (not_lt.mpr hD)]; exact integrableOn_empty
    · have haemeas : AEStronglyMeasurable
          (fun ε : ℝ ↦ √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ))))
          (volume.restrict (Set.Ioc 0 D)) :=
        ((Real.continuous_sqrt.measurable.comp
          ((measurable_const (a := Real.log 2)).add (measurable_metricEntropy S).ennreal_toReal))
          |>.aestronglyMeasurable).congr ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε ↦ by
            change √(Real.log 2 + (metricEntropy S ε).toReal) = _; dsimp only
            rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
                  (coveringNumber_toNat_pos_of_Ioc hS hD hE hε).ne',
              metricEntropy_eq_ofReal_log
                (coveringNumber_lt_top_of_dudleyEntropyLinteg_lt_top hD hE (Real.toNNReal ε)
                  (Real.toNNReal_pos.mpr hε.1)).ne,
              ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)])
      refine ((integrableOn_dudleyEntropyIntegrand_of_dudleyEntropyLinteg_lt_top hE).add
        (integrableOn_const (C := √(Real.log 2)) (hs := measure_Ioc_lt_top.ne))).mono'
        haemeas ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact sqrt_log_two_mul_nat_le _ (coveringNumber_toNat_pos_of_Ioc hS hD hE hε)

/-- Whenever `dudleyEntropyLinteg S D < ⊤`, the one-sided Dudley integral is bounded above by the
two-sided Dudley integral `absDudleyEntropyIntegral D S`. -/
theorem dudleyEntropyIntegral_le_absDudleyEntropyIntegral {S : Set Z} {D : ℝ}
    (hE : dudleyEntropyLinteg S D < ⊤) :
    dudleyEntropyIntegral D S ≤ absDudleyEntropyIntegral D S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rcases le_or_gt D 0 with hD | hD
    · simp [hD]
    · rw [dudleyEntropyIntegral_def, absDudleyEntropyIntegral_def]
      refine setIntegral_mono_on
        (integrableOn_dudleyEntropyIntegrand_of_dudleyEntropyLinteg_lt_top hE)
        (integrableOn_absDudleyEntropyIntegrand_of_dudleyEntropyLinteg_lt_top hE)
        measurableSet_Ioc fun ε hε ↦ Real.sqrt_le_sqrt
          (Real.log_le_log (coveringNumber_toNat_pos_of_Ioc hS hD hE hε) (by linarith))

/-- Reverse comparison between two-sided and one-sided Dudley entropy integrals for $D \ge 0$ and
finite `dudleyEntropyLinteg S D`. -/
theorem absDudleyEntropyIntegral_le_add_mul_sqrt_log_two {S : Set Z} {D : ℝ} (hD : 0 ≤ D)
    (hE : dudleyEntropyLinteg S D < ⊤) :
    absDudleyEntropyIntegral D S ≤ dudleyEntropyIntegral D S + D * √(Real.log 2) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [absDudleyEntropyIntegral_empty, dudleyEntropyIntegral_empty, zero_add]
    exact mul_nonneg hD (Real.sqrt_nonneg _)
  · rcases eq_or_lt_of_le hD with rfl | hD_pos
    · simp
    · have hint1 := integrableOn_dudleyEntropyIntegrand_of_dudleyEntropyLinteg_lt_top hE
      have hintc : IntegrableOn (fun _ : ℝ ↦ √(Real.log 2)) (Set.Ioc 0 D) :=
        integrableOn_const (C := √(Real.log 2)) (hs := measure_Ioc_lt_top.ne)
      have hmono := (setIntegral_mono_on
        (integrableOn_absDudleyEntropyIntegrand_of_dudleyEntropyLinteg_lt_top hE)
        (hint1.add hintc) measurableSet_Ioc fun ε hε ↦
          sqrt_log_two_mul_nat_le _ (coveringNumber_toNat_pos_of_Ioc hS hD_pos hE hε)).trans_eq
        (integral_add hint1 hintc)
      rw [← absDudleyEntropyIntegral_def, ← dudleyEntropyIntegral_def, setIntegral_const,
        Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hD, smul_eq_mul] at hmono
      exact hmono

end ExpectationAndBridge

/-! ### 3. Parametric Logarithmic Metric Entropy Integral Bounds -/

section EntropyIntegralCalculus

private lemma max_log_div_eq_zero_of_Ioc_min {χ M ε : ℝ} (hχ : 0 < χ)
    (hε : ε ∈ Set.Ioc (min M χ) M) : max (Real.log (χ / ε)) 0 = 0 := by
  rcases le_or_gt M χ with hMχ | hχM
  · exfalso; rw [min_eq_left hMχ] at hε; linarith [hε.1, hε.2]
  · have hχε : χ < ε := by simpa [min_eq_right hχM.le] using hε.1
    have hε0 : 0 < ε := hχ.trans hχε
    exact max_eq_right (Real.log_nonpos (div_pos hχ hε0).le ((div_le_one hε0).mpr hχε.le))

/-- Integrability of $\varepsilon \mapsto \max(\log(\chi / \varepsilon), 0)$ on $(0, M]$ for
$\chi > 0$ and $M > 0$. -/
theorem integrableOn_Ioc_max_log_div {χ M : ℝ} (hχ : 0 < χ) (hM : 0 < M) :
    IntegrableOn (fun ε : ℝ ↦ max (Real.log (χ / ε)) 0) (Set.Ioc 0 M) := by
  let m : ℝ := min M χ
  have hm_pos : 0 < m := lt_min hM hχ
  rw [← Set.Ioc_union_Ioc_eq_Ioc hm_pos.le (min_le_left M χ)]
  exact (((integrableOn_const (C := Real.log χ) (hs := measure_Ioc_lt_top.ne)).sub
      (intervalIntegral.intervalIntegrable_log' (a := 0) (b := m)).1).congr_fun
      (fun ε hε ↦ by
        rw [Pi.sub_apply,
          max_eq_left (Real.log_nonneg ((one_le_div hε.1).mpr (hε.2.trans (min_le_right M χ)))),
          Real.log_div hχ.ne' hε.1.ne']) measurableSet_Ioc).union
    ((integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioc m M)).congr_fun
      (fun _ hε ↦ (max_log_div_eq_zero_of_Ioc_min hχ hε).symm) measurableSet_Ioc)

/-- **Logarithmic Entropy Integral Bound**:
For all $\chi > 0$ and $M > 0$,
$$\int_{(0, M]} \max\bigl(\log(\chi / \varepsilon),\, 0\bigr)\,d\varepsilon
  \le M \bigl(\log \max(\chi / M, 1) + 1\bigr).$$ -/
theorem integral_Ioc_max_log_div_le {χ M : ℝ} (hχ : 0 < χ) (hM : 0 < M) :
    ∫ ε in Set.Ioc 0 M, max (Real.log (χ / ε)) 0 ≤ M * (Real.log (max (χ / M) 1) + 1) := by
  let m : ℝ := min M χ
  have hm_pos : 0 < m := lt_min hM hχ
  have hm_le : m ≤ M := min_le_left M χ
  have hsplit : ∫ ε in Set.Ioc 0 M, max (Real.log (χ / ε)) 0 =
      (∫ ε in Set.Ioc 0 m, max (Real.log (χ / ε)) 0) +
      (∫ ε in Set.Ioc m M, max (Real.log (χ / ε)) 0) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hm_pos.le hm_le,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((integrableOn_Ioc_max_log_div hχ hM).mono_set (Set.Ioc_subset_Ioc_right hm_le))
        ((integrableOn_Ioc_max_log_div hχ hM).mono_set (Set.Ioc_subset_Ioc_left hm_pos.le))]
  rw [hsplit,
    setIntegral_eq_zero_of_forall_eq_zero fun _ hε ↦ max_log_div_eq_zero_of_Ioc_min hχ hε,
    add_zero, setIntegral_congr_fun measurableSet_Ioc (fun ε hε ↦ by
      rw [max_eq_left (Real.log_nonneg ((one_le_div hε.1).mpr (hε.2.trans (min_le_right M χ)))),
        Real.log_div hχ.ne' hε.1.ne']),
    integral_sub (integrableOn_const (C := Real.log χ) (hs := measure_Ioc_lt_top.ne))
      (intervalIntegral.intervalIntegrable_log' (a := 0) (b := m)).1,
    setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hm_pos.le, smul_eq_mul, ← intervalIntegral.integral_of_le hm_pos.le,
    integral_log_from_zero (b := m),
    show m * Real.log χ - (m * Real.log m - m) = m * (Real.log χ - Real.log m) + m by ring,
    ← Real.log_div hχ.ne' hm_pos.ne']
  dsimp only [m]
  rcases le_or_gt M χ with hMχ | hχM
  · rw [min_eq_left hMχ, max_eq_left ((one_le_div hM).mpr hMχ)]
    exact (by ring : M * Real.log (χ / M) + M = M * (Real.log (χ / M) + 1)).le
  · rw [min_eq_right hχM.le, div_self hχ.ne', Real.log_one, mul_zero, zero_add,
      max_eq_right ((div_le_one hM).mpr hχM.le), Real.log_one, zero_add, mul_one]; exact hχM.le

/-- Integrability of $\varepsilon \mapsto \sqrt{a \max(\log(\chi / \varepsilon), 0) + b}$ on
$(0, M]$ for $\chi, M > 0$ and $a, b \ge 0$. -/
theorem integrableOn_Ioc_sqrt_mul_max_log_div_add {χ M a b : ℝ} (hχ : 0 < χ) (hM : 0 < M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntegrableOn (fun ε : ℝ ↦ √(a * max (Real.log (χ / ε)) 0 + b)) (Set.Ioc 0 M) := by
  have hg_int : IntegrableOn (fun ε : ℝ ↦ a * max (Real.log (χ / ε)) 0 + b) (Set.Ioc 0 M) :=
    ((integrableOn_Ioc_max_log_div hχ hM).const_mul a).add
      (integrableOn_const (C := b) (hs := measure_Ioc_lt_top.ne))
  have hmeas : Measurable (fun ε : ℝ ↦ √(a * max (Real.log (χ / ε)) 0 + b)) :=
    Real.continuous_sqrt.measurable.comp ((measurable_const.mul ((Real.measurable_log.comp
      (measurable_const.div measurable_id)).max measurable_const)).add measurable_const)
  refine ((hg_int.add (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))).div_const
    2).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ε ↦ ?_)
  rw [Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _), le_div_iff₀ zero_lt_two]
  nlinarith [sq_nonneg (√(a * max (Real.log (χ / ε)) 0 + b) - 1),
    Real.sq_sqrt (add_nonneg (mul_nonneg ha (le_max_right (Real.log (χ / ε)) 0)) hb)]

/-- **Tight Cauchy--Schwarz Parametric Entropy Integral Bound**:
For all $\chi, M > 0$ and $a, b \ge 0$,
$$\int_{(0, M]} \sqrt{a \max\bigl(\log(\chi / \varepsilon),\, 0\bigr) + b}\,d\varepsilon
  \le M \sqrt{a \bigl(\log \max(\chi / M, 1) + 1\bigr) + b}.$$ -/
theorem integral_Ioc_sqrt_mul_max_log_div_add_le_mul_sqrt {χ M a b : ℝ} (hχ : 0 < χ) (hM : 0 < M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ ε in Set.Ioc 0 M, √(a * max (Real.log (χ / ε)) 0 + b) ≤
      M * √(a * (Real.log (max (χ / M) 1) + 1) + b) := by
  let g : ℝ → ℝ := fun ε ↦ a * max (Real.log (χ / ε)) 0 + b
  let K : ℝ := a * (Real.log (max (χ / M) 1) + 1) + b
  have hlog_nn : 0 ≤ Real.log (max (χ / M) 1) := Real.log_nonneg (le_max_right _ _)
  rcases eq_or_lt_of_le (show 0 ≤ K by positivity) with hK0 | hK_pos
  · have ha0 : a = 0 := by dsimp only [K] at hK0; nlinarith
    have hb0 : b = 0 := by dsimp only [K] at hK0; nlinarith
    simp [ha0, hb0]
  · have hf_int := integrableOn_Ioc_max_log_div hχ hM
    have hci (C : ℝ) : IntegrableOn (fun _ : ℝ ↦ C) (Set.Ioc 0 M) :=
      integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)
    have hg_int : IntegrableOn g (Set.Ioc 0 M) := (hf_int.const_mul a).add (hci b)
    have hg_le : ∫ ε in Set.Ioc 0 M, g ε ≤ M * K := by
      dsimp only [g, K]
      rw [integral_add (hf_int.const_mul a) (hci b), integral_const_mul, setIntegral_const,
        Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hM.le, smul_eq_mul]
      nlinarith [integral_Ioc_max_log_div_le hχ hM]
    have hmono := setIntegral_mono_on (integrableOn_Ioc_sqrt_mul_max_log_div_add hχ hM ha hb)
      ((hg_int.add (hci K)).div_const (2 * √K)) measurableSet_Ioc fun ε _ ↦ by
        have hg_nn : 0 ≤ g ε := add_nonneg (mul_nonneg ha (le_max_right (Real.log (χ / ε)) 0)) hb
        dsimp only [g]
        rw [Pi.add_apply, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (√(g ε) - √K), Real.sq_sqrt hg_nn, Real.sq_sqrt hK_pos.le]
    simp only [Pi.add_apply] at hmono
    rw [integral_div, integral_add hg_int (hci K), setIntegral_const, Measure.real,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hM.le, smul_eq_mul] at hmono
    have hcalc : (M * K + M * K) / (2 * √K) = M * √K := by
      have hsq : K = √K * √K := (Real.mul_self_sqrt hK_pos.le).symm
      calc (M * K + M * K) / (2 * √K)
        _ = (M * (√K * √K) + M * (√K * √K)) / (2 * √K) := by rw [← hsq]
        _ = M * √K := by field_simp [(Real.sqrt_pos.mpr hK_pos).ne']; ring
    exact hmono.trans ((div_le_div_of_nonneg_right (add_le_add_left hg_le (M * K))
      (by positivity)).trans_eq hcalc)

private lemma mul_sqrt_log_add_one_add_le {M a b c : ℝ} (hM : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : M * √(a * (c + 1) + b) ≤ √a * M * (√c + 1) + M * √b := by
  have h1 := sqrt_add_le_sqrt_add_sqrt (mul_nonneg ha (add_nonneg hc zero_le_one)) hb
  rw [Real.sqrt_mul ha] at h1
  have h2 : √(c + 1) ≤ √c + 1 :=
    (sqrt_add_le_sqrt_add_sqrt hc zero_le_one).trans_eq (by rw [Real.sqrt_one])
  exact (mul_le_mul_of_nonneg_left
    (h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg a)) _))
    hM.le).trans_eq (by ring)

/-- **Subadditive Parametric Entropy Integral Bound**:
For all $\chi, M > 0$ and $a, b \ge 0$,
$$\int_{(0, M]} \sqrt{a \max\bigl(\log(\chi / \varepsilon),\, 0\bigr) + b}\,d\varepsilon
  \le \sqrt{a}\,M\Bigl(\sqrt{\log \max(\chi / M, 1)} + 1\Bigr) + M\sqrt{b}.$$ -/
theorem integral_Ioc_sqrt_mul_max_log_div_add_le {χ M a b : ℝ} (hχ : 0 < χ) (hM : 0 < M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ ε in Set.Ioc 0 M, √(a * max (Real.log (χ / ε)) 0 + b) ≤
      √a * M * (√(Real.log (max (χ / M) 1)) + 1) + M * √b :=
  (integral_Ioc_sqrt_mul_max_log_div_add_le_mul_sqrt hχ hM ha hb).trans
    (mul_sqrt_log_add_one_add_le hM ha hb (Real.log_nonneg (le_max_right _ _)))

private lemma dudleyEntropyLinteg_le_ofReal_integral_of_metricEntropy_le {Z : Type*}
    [PseudoMetricSpace Z] {S : Set Z} {χ M a b : ℝ} (hχ : 0 < χ) (hM : 0 < M) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hent : ∀ ε ∈ Set.Ioc 0 M,
      metricEntropy S ε ≤ ENNReal.ofReal (a * max (Real.log (χ / ε)) 0 + b)) :
    dudleyEntropyLinteg S M ≤
      ENNReal.ofReal (∫ ε in Set.Ioc 0 M, √(a * max (Real.log (χ / ε)) 0 + b)) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioc_sqrt_mul_max_log_div_add hχ hM ha hb)
    (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _), dudleyEntropyLinteg_def]
  refine setLIntegral_mono' measurableSet_Ioc fun ε hε ↦
    (ENNReal.rpow_le_rpow (hent ε hε) (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (add_nonneg (mul_nonneg ha (le_max_right _ _)) hb)
    (by norm_num), Real.sqrt_eq_rpow]

/-- **Finiteness of `dudleyEntropyLinteg` Under Parametric Metric Entropy Control**:
If $H(S, \varepsilon) \le a \max(\log(\chi / \varepsilon), 0) + b$ on $(0, M]$, then
`dudleyEntropyLinteg S M < ⊤`. -/
theorem dudleyEntropyLinteg_lt_top_of_metricEntropy_le {Z : Type*} [PseudoMetricSpace Z]
    {S : Set Z} {χ M a b : ℝ} (hχ : 0 < χ) (hM : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hent : ∀ ε ∈ Set.Ioc 0 M,
      metricEntropy S ε ≤ ENNReal.ofReal (a * max (Real.log (χ / ε)) 0 + b)) :
    dudleyEntropyLinteg S M < ⊤ :=
  (dudleyEntropyLinteg_le_ofReal_integral_of_metricEntropy_le hχ hM ha hb hent).trans_lt
    ENNReal.ofReal_lt_top

/-- **Tight Quantitative `dudleyEntropyLinteg` Bound Under Parametric Metric Entropy Control**:
Under the hypotheses of `dudleyEntropyLinteg_lt_top_of_metricEntropy_le`,
$\mathcal{J}(S, M) \le M \sqrt{a(\log\max(\chi / M, 1) + 1) + b}$. -/
theorem toReal_dudleyEntropyLinteg_le_mul_sqrt_of_metricEntropy_le {Z : Type*}
    [PseudoMetricSpace Z] {S : Set Z} {χ M a b : ℝ} (hχ : 0 < χ) (hM : 0 < M) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hent : ∀ ε ∈ Set.Ioc 0 M,
      metricEntropy S ε ≤ ENNReal.ofReal (a * max (Real.log (χ / ε)) 0 + b)) :
    (dudleyEntropyLinteg S M).toReal ≤ M * √(a * (Real.log (max (χ / M) 1) + 1) + b) :=
  (ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)
    (dudleyEntropyLinteg_le_ofReal_integral_of_metricEntropy_le hχ hM ha hb hent)).trans
    (integral_Ioc_sqrt_mul_max_log_div_add_le_mul_sqrt hχ hM ha hb)

/-- **Subadditive Quantitative `dudleyEntropyLinteg` Bound Under Parametric Metric Entropy**:
Under the hypotheses of `dudleyEntropyLinteg_lt_top_of_metricEntropy_le`,
$\mathcal{J}(S, M) \le \sqrt{a}\,M(\sqrt{\log\max(\chi / M, 1)} + 1) + M\sqrt{b}$. -/
theorem toReal_dudleyEntropyLinteg_le_of_metricEntropy_le {Z : Type*} [PseudoMetricSpace Z]
    {S : Set Z} {χ M a b : ℝ} (hχ : 0 < χ) (hM : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hent : ∀ ε ∈ Set.Ioc 0 M,
      metricEntropy S ε ≤ ENNReal.ofReal (a * max (Real.log (χ / ε)) 0 + b)) :
    (dudleyEntropyLinteg S M).toReal ≤ √a * M * (√(Real.log (max (χ / M) 1)) + 1) + M * √b :=
  (toReal_dudleyEntropyLinteg_le_mul_sqrt_of_metricEntropy_le hχ hM ha hb hent).trans
    (mul_sqrt_log_add_one_add_le hM ha hb (Real.log_nonneg (le_max_right _ _)))

end EntropyIntegralCalculus

/-! ### 4. Positive and Negative Non-Vacuity / Sharpness Witnesses -/

section Witnesses

local notation "I01" => Set.Icc (0 : ℝ) 1

/-- **Positive Non-Vacuity Witness for Scale-Free Separated Dudley Tail and Expectation Bounds**:
On the nontrivial compact interval $[0, 1]$ under `TauCeti.Probability.rademacherMeasure`, the
linear process $X_t(\omega) = t \omega$ anchored at $z_0 = 0$ has $1$-sub-Gaussian increments,
is Doob separable, has finite Dudley entropy integral $\mathcal{J}([0, 1], 1) < \infty$, has
nontrivial supremum expectation $\mathbb{E}[\sup_{t \in [0, 1]} |X_t - X_0|] = 1$, and satisfies
both the separated sub-Gaussian tail inequality and the scale-free expectation bound. -/
theorem exists_nontrivial_dudley_tail_witness :
    Nontrivial I01 ∧
    IsProbabilityMeasure TauCeti.Probability.rademacherMeasure ∧
    dudleyEntropyLinteg (Set.univ : Set I01) 1 < ⊤ ∧
    (∃ (X : I01 → ℝ → ℝ) (z₀ : I01),
      IsSubgaussianIncrementProcess X 1 TauCeti.Probability.rademacherMeasure ∧
      IsSeparableProcess X TauCeti.Probability.rademacherMeasure ∧
      (∀ s t : I01, dist s t ≤ 1) ∧
      ∫ ω, (⨆ t : I01, |X t ω - X z₀ ω|) ∂TauCeti.Probability.rademacherMeasure = 1 ∧
      (∀ u : ℝ, 0 ≤ u →
        TauCeti.Probability.rademacherMeasure.real
            {ω | 24 * (1 : ℝ) * 1 +
              12 * (1 : ℝ) * (dudleyEntropyLinteg (Set.univ : Set I01) 1).toReal +
              3 * (1 : ℝ) * 1 * u ≤ ⨆ t : I01, |X t ω - X z₀ ω|} ≤
          Real.exp (-u ^ 2 / 2)) ∧
      ∫ ω, (⨆ t : I01, |X t ω - X z₀ ω|) ∂TauCeti.Probability.rademacherMeasure ≤
        36 * (1 : ℝ) * 1 +
          12 * (1 : ℝ) * (dudleyEntropyLinteg (Set.univ : Set I01) 1).toReal) := by
  let z₀ : I01 := ⟨0, le_rfl, zero_le_one⟩
  let z₁ : I01 := ⟨1, zero_le_one, le_rfl⟩
  let X : I01 → ℝ → ℝ := fun t ω ↦ (t : ℝ) * ω
  have hX_inc : IsSubgaussianIncrementProcess X 1 TauCeti.Probability.rademacherMeasure :=
    ⟨fun _ ↦ measurable_const.mul measurable_id, fun t s ↦
      ((NNReal.coe_injective (by push_cast; rw [Subtype.dist_eq, Real.dist_eq, one_mul,
          mul_one, sq_abs]) :
        NNReal.mk (((t : ℝ) - (s : ℝ)) ^ 2) (sq_nonneg _) * 1 = (1 * nndist t s) ^ 2) ▸
        hasSubgaussianMGF_id_rademacherMeasure.const_mul ((t : ℝ) - (s : ℝ))).congr
        (ae_of_all _ fun ω ↦ by simp [X, sub_mul])⟩
  have hX_sep : IsSeparableProcess X TauCeti.Probability.rademacherMeasure :=
    isSeparableProcess_of_ae_continuous (ae_of_all _ fun _ ↦
      continuous_subtype_val.mul continuous_const)
  have hdiam : ∀ s t : I01, dist s t ≤ 1 := fun s t ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
  have hsup_ae : (fun ω : ℝ ↦ ⨆ t : I01, |X t ω - X z₀ ω|) =ᵐ[
      TauCeti.Probability.rademacherMeasure] fun _ ↦ (1 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      Measure.map_id] with ω hω
    have habsω : |ω| = 1 := by rcases hω with rfl | rfl <;> norm_num
    simp_rw [show ∀ t : I01, |X t ω - X z₀ ω| = (t : ℝ) from fun t ↦ by
      simp [X, z₀, abs_mul, abs_of_nonneg t.2.1, habsω]]
    exact le_antisymm (ciSup_le fun t ↦ t.2.2)
      (le_ciSup (f := fun t : I01 ↦ (t : ℝ)) ⟨1, by rintro _ ⟨t, rfl⟩; exact t.2.2⟩ z₁)
  refine ⟨⟨⟨z₀, z₁, fun h ↦ by norm_num [z₀, z₁, Subtype.ext_iff] at h⟩⟩,
    inferInstance, dudleyEntropyLinteg_Icc_zero_one_lt_top, ⟨X, z₀, hX_inc, hX_sep, hdiam,
    by rw [integral_congr_ae hsup_ae, integral_const, probReal_univ, smul_eq_mul, mul_one],
    fun u hu ↦ by
      simpa using hX_inc.measureReal_sup_abs_sub_ge_le hX_sep z₀ zero_lt_one zero_lt_one hdiam
        dudleyEntropyLinteg_Icc_zero_one_lt_top hu,
    by
      simpa using hX_inc.integral_sup_abs_sub_le hX_sep z₀ zero_le_one hdiam
        dudleyEntropyLinteg_Icc_zero_one_lt_top⟩⟩

/-- **Negative Sharpness Witness (Indispensability of Doob Separability)**:
On the unit interval $I = [0, 1]$ equipped with Lebesgue probability measure `volume`, Doob's
diagonal process $X_t(\omega) = \mathbf{1}_{\{t\}}(\omega)$ is a modification of $0$ and hence a
$0$-sub-Gaussian increment process (`σ = 0`) on a finite-entropy metric space of diameter $1$,
yet `¬ IsSeparableProcess X volume`, $\sup_{t \in I} |X_t(\omega)| = 1$ for every $\omega \in I$,
and $\int_I \sup_{t \in I} |X_t(\omega) - X_0(\omega)|\,d\omega = 1 > 0$, violating the
$\sigma = 0$ Dudley tail and expectation bounds when Doob separability is omitted. -/
theorem exists_nonseparable_dudley_tail_counterexample :
    IsProbabilityMeasure (volume : Measure I01) ∧
    dudleyEntropyLinteg (Set.univ : Set I01) 1 < ⊤ ∧
    ∃ X : I01 → I01 → ℝ,
      (∀ t : I01, X t t = 1) ∧
      (∀ t ω : I01, t ≠ ω → X t ω = 0) ∧
      (∀ t : I01, X t =ᵐ[volume] 0) ∧
      IsSubgaussianIncrementProcess X 0 (volume : Measure I01) ∧
      ¬ IsSeparableProcess X (volume : Measure I01) ∧
      (∀ ω : I01, (⨆ t : I01, |X t ω|) = 1) ∧
      ∫ ω : I01, (⨆ t : I01, |X t ω - X ⟨0, le_rfl, zero_le_one⟩ ω|) ∂volume = 1 := by
  let z₀ : I01 := ⟨0, le_rfl, zero_le_one⟩
  let X : I01 → I01 → ℝ := fun t ω ↦ ({t} : Set I01).indicator (fun _ ↦ (1 : ℝ)) ω
  have hae0 : ∀ t : I01, X t =ᵐ[volume] 0 := fun t ↦
    Set.indicator_ae_eq_zero.mpr (measure_mono_null Set.inter_subset_left (measure_singleton t))
  have hsup_one : ∀ ω : I01, (⨆ t : I01, |X t ω|) = 1 := fun ω ↦ by
    have hpt : ∀ t : I01, |X t ω| ≤ 1 := fun t ↦ by
      by_cases h : t = ω
      · subst h; simp [X]
      · simp [X, h]
    exact le_antisymm (ciSup_le hpt) ((by simp [X] : (1 : ℝ) ≤ |X ω ω|).trans
      (le_ciSup (f := fun t : I01 ↦ |X t ω|) ⟨1, by rintro _ ⟨t, rfl⟩; exact hpt t⟩ ω))
  have hsup_sub_ae : (fun ω : I01 ↦ ⨆ t : I01, |X t ω - X z₀ ω|) =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hae0 z₀] with ω hω0
    simp only [Pi.zero_apply] at hω0; simp_rw [hω0, sub_zero]; exact hsup_one ω
  refine ⟨inferInstance, dudleyEntropyLinteg_Icc_zero_one_lt_top,
    X, fun t ↦ Set.indicator_of_mem (Set.mem_singleton t) _,
    fun t ω hne ↦ Set.indicator_of_notMem (fun h ↦ hne (Set.mem_singleton_iff.mp h).symm) _,
    hae0, ⟨fun t ↦ measurable_const.indicator (measurableSet_singleton t), fun t s ↦ by
      have hsub0 : (fun ω ↦ X t ω - X s ω) =ᵐ[volume] 0 := by
        filter_upwards [hae0 t, hae0 s] with ω ht hs; simp [ht, hs]
      simpa using (HasSubgaussianMGF.zero (Ω := I01) (μ := volume)).congr hsub0.symm⟩,
    fun hsep ↦ by
      have hall := hsep.ae_eq_forall_of_ae_eq_continuous (Y := fun _ _ ↦ (0 : ℝ)) hae0
        (ae_of_all _ fun _ ↦ continuous_const)
      have hfalse : ∀ᵐ _ : I01 ∂volume, False := hall.mono fun ω hω ↦ by
        have h1 := hω ω; simp [X] at h1
      exact IsProbabilityMeasure.ne_zero (volume : Measure I01)
        (Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hfalse)),
    hsup_one,
    by rw [integral_congr_ae hsup_sub_ae, integral_const, probReal_univ, smul_eq_mul, mul_one]⟩

end Witnesses

end ProbabilityTheory
