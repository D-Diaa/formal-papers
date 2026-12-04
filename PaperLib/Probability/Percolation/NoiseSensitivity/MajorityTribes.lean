module

public import PaperLib.Probability.Percolation.NoiseSensitivity.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Majority and Tribes on the Spin Hypercube: Anti-Concentration, Stability, and Pivotal Tribes

Foundational constructions and quantitative estimates for the majority and tribes Boolean functions
on $\{-1, 1\}^\iota$:

1. **Coordinate sum and majority (`PaperLib.ProbabilityTheory.spinCoordSum`,
   `PaperLib.ProbabilityTheory.spinMajority`)**: total signed spin $\sum_{i \in \iota} \omega_i$,
   its negation antisymmetry, permutation invariance, monotonicity, and the majority function
   $\mathrm{Maj}_\iota(\omega) = \mathbf{1}_{\sum \omega_i \ge 0} - \mathbf{1}_{\sum \omega_i < 0}$,
   which is monotone and symmetric under the full symmetric group $\mathfrak{S}_\iota$.
2. **Central binomial anti-concentration and uniform noise stability of majority**: the sharp
   squared central binomial decay $\binom{2m}{m}^2 / 16^m \le (2m + 1)^{-1}$, uniform slice bound
   $\binom{d}{j} 2^{-d} \le d^{-1/2}$, single-level anti-concentration
   $\mathbb{P}_\iota[\sum \omega_i = z] \le |\iota|^{-1/2}$, coupling $L^2$-increment identity
   $\mathbb{E}_{\mathbf{Q}_{\iota, \varepsilon}}[(\sum \omega_i - \sum \omega'_i)^2] =
   2\varepsilon|\iota|$, uniform disagreement bound
   $\mathbb{P}[f(\omega) \ne f(N_\varepsilon(\omega))] \le 4\varepsilon^{1/3}$, and uniform noise
   stability of arbitrary majority sequences.
3. **Tribes and pivotal-tribe concentration (`PaperLib.ProbabilityTheory.tribesFn`,
   `PaperLib.ProbabilityTheory.pivotalTribeFinset`,
   `PaperLib.ProbabilityTheory.pivotalTribeCount`)**: the $k$-tribe, width-$l$ Ben-Or–Linial tribes
   function on $\mathrm{Fin}\, l \times \mathrm{Fin}\, k$, monotonicity, coordinate transitivity,
   exact zero-probability $(1 - 2^{-l})^k$, identification of pivotal coordinates on
   $\{T_{l, k} = 0\}$ with pivotal tribes (tribes having a unique $-1$), exact mean $k l 2^{-l}$ and
   variance bound $\le k l 2^{-l}$ for the pivotal-tribe count, and high-probability lower
   concentration above $\lfloor \mu_n / 2 \rfloor$ when $\mu_n = k_n l_n 2^{-l_n} \to \infty$.

## Main declarations

* `PaperLib.ProbabilityTheory.spinCoordSum`, `PaperLib.ProbabilityTheory.spinMajority`,
  `PaperLib.ProbabilityTheory.monotone_spinMajority`,
  `PaperLib.ProbabilityTheory.coordAutGroup_spinMajority_eq_top`,
  `PaperLib.ProbabilityTheory.isCoordTransitive_spinMajority`.
* `PaperLib.ProbabilityTheory.centralBinom_sq_mul_four_pow_le`,
  `PaperLib.ProbabilityTheory.choose_mul_two_pow_le_inv_sqrt`,
  `PaperLib.ProbabilityTheory.hypercubeUniformMeasure_real_spinCoordSum_eq_le`,
  `PaperLib.ProbabilityTheory.integral_spinCoordSum_sub_sq_hypercubeNoiseCoupling`,
  `PaperLib.ProbabilityTheory.noiseDisagreeProb_spinMajority_le`,
  `PaperLib.ProbabilityTheory.isNoiseStableSeq_spinMajority`.
* `PaperLib.ProbabilityTheory.tribesFn`, `PaperLib.ProbabilityTheory.pivotalTribeFinset`,
  `PaperLib.ProbabilityTheory.pivotalTribeCount`, `PaperLib.ProbabilityTheory.monotone_tribesFn`,
  `PaperLib.ProbabilityTheory.isCoordTransitive_tribesFn`,
  `PaperLib.ProbabilityTheory.hypercubeUniformMeasure_real_tribesFn_eq_zero`,
  `PaperLib.ProbabilityTheory.card_spinPivotalFinset_tribesFn_of_eq_zero`,
  `PaperLib.ProbabilityTheory.integral_pivotalTribeCount`,
  `PaperLib.ProbabilityTheory.variance_pivotalTribeCount_le`,
  `PaperLib.ProbabilityTheory.hypercubeUniformMeasure_real_pivotalTribeCount_gt_tendsto_one`.

## References

* I. Benjamini, G. Kalai, and O. Schramm, *Noise sensitivity of Boolean functions and applications
  to percolation*, Publ. Math. IHÉS 90 (1999), 5–43, DOI `10.1007/bf02698830`.
* C. Garban and J. E. Steif, *Noise Sensitivity of Boolean Functions and Percolation*, Cambridge
  University Press, 2014, DOI `10.1017/cbo9781139924160`.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  DOI `10.1017/cbo9781139814782`.
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

private lemma integral_finset_sum_finite {Ω α : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset α)
    (f : α → Ω → ℝ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

/-! ### 1. Coordinate sum and majority function -/

section Majority

/-- Total signed coordinate sum $\sum_{i \in \iota} \omega_i \in \mathbb{Z}$. -/
@[expose] def spinCoordSum {ι : Type*} [Fintype ι] (ω : ι → Spin) : ℤ := ∑ i : ι, (ω i : ℤ)

/-- Definitional expansion of `spinCoordSum`. -/
theorem spinCoordSum_def {ι : Type*} [Fintype ι] (ω : ι → Spin) :
    spinCoordSum ω = ∑ i : ι, (ω i : ℤ) := rfl

/-- Negating a spin configuration negates its coordinate sum. -/
theorem spinCoordSum_neg {ι : Type*} [Fintype ι] (ω : ι → Spin) :
    spinCoordSum (-ω) = -spinCoordSum ω := by
  simp [spinCoordSum_def, Finset.sum_neg_distrib]

/-- Coordinate permutations leave `spinCoordSum` invariant. -/
theorem spinCoordSum_permSpinConfig {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) (ω : ι → Spin) :
    spinCoordSum (permSpinConfig σ ω) = spinCoordSum ω := by
  simp only [spinCoordSum_def, permSpinConfig_apply]
  exact Equiv.sum_comp σ⁻¹ fun i ↦ (ω i : ℤ)

/-- `spinCoordSum` is monotone with respect to the coordinatewise order on `ι → Spin`. -/
theorem spinCoordSum_mono {ι : Type*} [Fintype ι] :
    Monotone (spinCoordSum (ι := ι)) := fun _ _ hle ↦
  Finset.sum_le_sum fun i _ ↦ Subtype.coe_le_coe.mpr (hle i)

/-- The majority function $\mathrm{Maj}_\iota(\omega) \in \{-1, 1\}$, breaking ties to $+1$. -/
@[expose] def spinMajority {ι : Type*} [Fintype ι] (ω : ι → Spin) : Spin :=
  if 0 ≤ spinCoordSum ω then posSpin else negSpin

/-- Definitional expansion of `spinMajority`. -/
theorem spinMajority_def {ι : Type*} [Fintype ι] (ω : ι → Spin) :
    spinMajority ω = if 0 ≤ spinCoordSum ω then posSpin else negSpin := rfl

/-- `spinMajority ω = posSpin` iff `0 ≤ spinCoordSum ω`. -/
@[simp, grind =]
theorem spinMajority_eq_posSpin_iff {ι : Type*} [Fintype ι] {ω : ι → Spin} :
    spinMajority ω = posSpin ↔ 0 ≤ spinCoordSum ω := by
  rw [spinMajority_def]; split_ifs with h <;> simp [negSpin_ne_posSpin, h]

/-- `spinMajority ω = negSpin` iff `spinCoordSum ω < 0`. -/
@[simp, grind =]
theorem spinMajority_eq_negSpin_iff {ι : Type*} [Fintype ι] {ω : ι → Spin} :
    spinMajority ω = negSpin ↔ spinCoordSum ω < 0 := by
  rw [spinMajority_def]; split_ifs with h
  · simp [posSpin_ne_negSpin, h]
  · simp [not_le.mp h]

/-- Majority is monotone with respect to the coordinatewise product order on `ι → Spin`. -/
theorem monotone_spinMajority {ι : Type*} [Fintype ι] : Monotone (spinMajority (ι := ι)) := by
  intro ω₁ ω₂ hle; rw [spinMajority_def, spinMajority_def]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1.trans (spinCoordSum_mono hle)) h2
  · exact negSpin_lt_posSpin.le
  · exact le_rfl

/-- Every coordinate permutation lies in `coordAutGroup spinMajority`. -/
theorem mem_coordAutGroup_spinMajority {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι) :
    σ ∈ coordAutGroup (spinMajority (ι := ι)) := by
  rw [mem_coordAutGroup_iff]; intro ω; simp [spinMajority_def, spinCoordSum_permSpinConfig]

/-- The coordinate automorphism group of `spinMajority` is the full symmetric group. -/
theorem coordAutGroup_spinMajority_eq_top {ι : Type*} [Fintype ι] :
    coordAutGroup (spinMajority (ι := ι)) = ⊤ :=
  eq_top_iff.mpr fun σ _ ↦ mem_coordAutGroup_spinMajority σ

/-- `spinMajority` is coordinate transitive on every finite index type. -/
theorem isCoordTransitive_spinMajority {ι : Type*} [Fintype ι] :
    IsCoordTransitive (spinMajority (ι := ι)) := by
  classical
  rw [isCoordTransitive_iff]
  exact fun i j ↦ ⟨Equiv.swap i j, mem_coordAutGroup_spinMajority _, Equiv.swap_apply_left i j⟩

end Majority

/-! ### 2. Central binomial anti-concentration and uniform noise stability of majority -/

section MajorityNoiseStability

/-- Sharp squared central binomial decay $\binom{2m}{m}^2 / 16^m \le (2m + 1)^{-1}$. -/
theorem centralBinom_sq_mul_four_pow_le (m : ℕ) :
    (Nat.choose (2 * m) m : ℝ) ^ 2 / (16 : ℝ) ^ m ≤ 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hrec_nat := Nat.succ_mul_centralBinom_succ m
    simp only [Nat.centralBinom_eq_two_mul_choose] at hrec_nat
    have hrec : ((m : ℝ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hrec_nat
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2m3 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    have hcb : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) / ((m : ℝ) + 1) :=
      eq_div_of_mul_eq hm1.ne' (by linarith)
    calc (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) ^ 2 / (16 : ℝ) ^ (m + 1)
      _ = ((2 * (m : ℝ) + 1) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2)) *
            ((Nat.choose (2 * m) m : ℝ) ^ 2 / (16 : ℝ) ^ m) := by
          rw [hcb, pow_succ]; field_simp; ring
      _ ≤ ((2 * (m : ℝ) + 1) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2)) * (1 / (2 * (m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 * (m : ℝ) + 1) / (4 * ((m : ℝ) + 1) ^ 2) := by field_simp
      _ ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) h2m3]; push_cast; nlinarith

private lemma choose_sq_div_four_pow_le_inv {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    (Nat.choose d j : ℝ) ^ 2 / (4 : ℝ) ^ d ≤ 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hch_nat : Nat.choose (m + m) j ≤ Nat.choose (2 * m) m := by
      rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose]; exact Nat.choose_le_centralBinom j m
    have hch : (Nat.choose (m + m) j : ℝ) ≤ (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hch_nat
    have hpow : (4 : ℝ) ^ (m + m) = (16 : ℝ) ^ m := by rw [← two_mul, pow_mul]; norm_num
    calc (Nat.choose (m + m) j : ℝ) ^ 2 / (4 : ℝ) ^ (m + m)
      _ ≤ (Nat.choose (2 * m) m : ℝ) ^ 2 / (16 : ℝ) ^ m := by rw [hpow]; gcongr
      _ ≤ 1 / (2 * (m : ℝ) + 1) := centralBinom_sq_mul_four_pow_le m
      _ ≤ 1 / ((m + m : ℕ) : ℝ) := by
          apply one_div_le_one_div_of_le hd_pos; push_cast; linarith
  · have hmid : (Nat.choose (2 * m + 1) j : ℝ) ≤ (Nat.choose (2 * m + 1) m : ℝ) := by
      have hle := Nat.choose_le_middle j (2 * m + 1)
      rw [show (2 * m + 1) / 2 = m by omega] at hle; exact_mod_cast hle
    have hrel_nat : (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
      calc (m + 1) * Nat.choose (2 * m + 1) m
        _ = Nat.choose (2 * m + 1) m * (2 * m + 1 - m) := by
            rw [show 2 * m + 1 - m = m + 1 by omega, mul_comm]
        _ = Nat.choose (2 * m) m * (2 * m + 1) := (Nat.choose_mul_succ_eq (2 * m) m).symm
        _ = (2 * m + 1) * Nat.choose (2 * m) m := mul_comm _ _
    have hrel : ((m : ℝ) + 1) * (Nat.choose (2 * m + 1) m : ℝ) =
        (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hrel_nat
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hcb : (Nat.choose (2 * m + 1) m : ℝ) =
        (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) / ((m : ℝ) + 1) :=
      eq_div_of_mul_eq hm1.ne' (by linarith)
    have hpow : (4 : ℝ) ^ (2 * m + 1) = 4 * (16 : ℝ) ^ m := by rw [pow_succ', pow_mul]; norm_num
    calc (Nat.choose (2 * m + 1) j : ℝ) ^ 2 / (4 : ℝ) ^ (2 * m + 1)
      _ ≤ (Nat.choose (2 * m + 1) m : ℝ) ^ 2 / (4 : ℝ) ^ (2 * m + 1) := by gcongr
      _ = ((2 * (m : ℝ) + 1) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2)) *
            ((Nat.choose (2 * m) m : ℝ) ^ 2 / (16 : ℝ) ^ m) := by rw [hcb, hpow]; field_simp
      _ ≤ ((2 * (m : ℝ) + 1) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2)) * (1 / (2 * (m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (centralBinom_sq_mul_four_pow_le m) (by positivity)
      _ = (2 * (m : ℝ) + 1) / (4 * ((m : ℝ) + 1) ^ 2) := by field_simp
      _ ≤ 1 / ((2 * m + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hd_pos]; push_cast; nlinarith

/-- Uniform binomial slice bound $\binom{d}{j} 2^{-d} \le d^{-1/2}$ for $d \ge 1$. -/
theorem choose_mul_two_pow_le_inv_sqrt {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    (Nat.choose d j : ℝ) * (1 / 2 : ℝ) ^ d ≤ 1 / Real.sqrt d := by
  have hnonneg : 0 ≤ (Nat.choose d j : ℝ) * (1 / 2 : ℝ) ^ d := by positivity
  have h4 : ((1 / 2 : ℝ) ^ d) ^ 2 = ((4 : ℝ) ^ d)⁻¹ := by
    rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num; rw [one_div_pow, one_div]
  have hsq : ((Nat.choose d j : ℝ) * (1 / 2 : ℝ) ^ d) ^ 2 ≤ 1 / (d : ℝ) := by
    convert choose_sq_div_four_pow_le_inv hd j using 1; rw [mul_pow, h4, div_eq_mul_inv]
  calc (Nat.choose d j : ℝ) * (1 / 2 : ℝ) ^ d
    _ = Real.sqrt (((Nat.choose d j : ℝ) * (1 / 2 : ℝ) ^ d) ^ 2) := (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt (1 / (d : ℝ)) := Real.sqrt_le_sqrt hsq
    _ = 1 / Real.sqrt d := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

private lemma spinCoordSum_eq_two_mul_card_sub {ι : Type*} [Fintype ι] (ω : ι → Spin) :
    spinCoordSum ω =
      2 * ((Finset.univ.filter fun i : ι ↦ ω i = posSpin).card : ℤ) - (Fintype.card ι : ℤ) := by
  classical
  let S : Finset ι := Finset.univ.filter fun i : ι ↦ ω i = posSpin
  have hsplit : spinCoordSum ω = (∑ i ∈ S, (ω i : ℤ)) + ∑ i ∈ Finset.univ \ S, (ω i : ℤ) := by
    rw [spinCoordSum_def, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  have hpos : ∑ i ∈ S, (ω i : ℤ) = (S.card : ℤ) := by
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, coe_posSpin],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hneg : ∑ i ∈ Finset.univ \ S, (ω i : ℤ) = -((Finset.univ \ S).card : ℤ) := by
    have h1 : ∀ i ∈ Finset.univ \ S, (ω i : ℤ) = -1 := fun i hi ↦ by
      have hne : ω i ≠ posSpin := by simpa [S] using (Finset.mem_sdiff.mp hi).2
      exact (eq_negSpin_or_eq_posSpin (ω i)).elim (fun h ↦ by rw [h, coe_negSpin])
        (fun h ↦ absurd h hne)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hcard : ((Finset.univ \ S).card : ℤ) = (Fintype.card ι : ℤ) - (S.card : ℤ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ,
      Nat.cast_sub (Finset.card_le_univ S)]
  linarith

private lemma ncard_spinCoordSum_eq_le_choose {ι : Type*} [Fintype ι] (z : ℤ) :
    ∃ j : ℕ, Set.ncard {ω : ι → Spin | spinCoordSum ω = z} ≤ Nat.choose (Fintype.card ι) j := by
  classical
  by_cases hempty : {ω : ι → Spin | spinCoordSum ω = z}.Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hempty
    let posSet : (ι → Spin) → Finset ι := fun ω ↦ Finset.univ.filter fun i : ι ↦ ω i = posSpin
    refine ⟨(posSet ω₀).card, ?_⟩
    have hinj : Function.Injective posSet := by
      intro ω₁ ω₂ heq; ext i
      have hi : ω₁ i = posSpin ↔ ω₂ i = posSpin := by
        simpa [posSet] using Finset.ext_iff.mp heq i
      rcases eq_negSpin_or_eq_posSpin (ω₁ i) with h1 | h1 <;>
        rcases eq_negSpin_or_eq_posSpin (ω₂ i) with h2 | h2
      · rw [h1, h2]
      · exact absurd (hi.mpr h2) (by rw [h1]; exact negSpin_ne_posSpin)
      · exact absurd (hi.mp h1) (by rw [h2]; exact negSpin_ne_posSpin)
      · rw [h1, h2]
    let _ : Fintype (ι → Spin) := Fintype.ofFinite (ι → Spin)
    have hmap : ({ω : ι → Spin | spinCoordSum ω = z}.toFinset).image posSet ⊆
        Finset.powersetCard (posSet ω₀).card (Finset.univ : Finset ι) := by
      intro S hS
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hS
      rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hω
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have h1 := spinCoordSum_eq_two_mul_card_sub ω
      have h2 := spinCoordSum_eq_two_mul_card_sub ω₀
      dsimp [posSet] at *; omega
    calc Set.ncard {ω : ι → Spin | spinCoordSum ω = z}
      _ = (({ω : ι → Spin | spinCoordSum ω = z}.toFinset).image posSet).card := by
          rw [Set.ncard_eq_toFinset_card', Finset.card_image_of_injective _ hinj]
      _ ≤ (Finset.powersetCard (posSet ω₀).card (Finset.univ : Finset ι)).card :=
          Finset.card_le_card hmap
      _ = Nat.choose (Fintype.card ι) (posSet ω₀).card := by simp
  · exact ⟨0, by rw [Set.not_nonempty_iff_eq_empty.mp hempty, Set.ncard_empty]; exact Nat.zero_le _⟩

/-- Single-level anti-concentration $\mathbb{P}_\iota[\sum \omega_i = z] \le |\iota|^{-1/2}$. -/
theorem hypercubeUniformMeasure_real_spinCoordSum_eq_le {ι : Type*} [Fintype ι]
    (hd : 1 ≤ Fintype.card ι) (z : ℤ) :
    (hypercubeUniformMeasure ι).real {ω | spinCoordSum ω = z} ≤ 1 / Real.sqrt (Fintype.card ι) := by
  obtain ⟨j, hj⟩ := ncard_spinCoordSum_eq_le_choose (ι := ι) z
  rw [hypercubeUniformMeasure_real_apply]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)).trans
    (choose_mul_two_pow_le_inv_sqrt hd j)

/-- Under $\mathbf{Q}_{\iota, \varepsilon}$, the squared coordinate-sum increment has expectation
$2\varepsilon |\iota|$. -/
theorem integral_spinCoordSum_sub_sq_hypercubeNoiseCoupling (ι : Type*) [Fintype ι]
    (ε : unitInterval) :
    ∫ p, ((spinCoordSum p.1 : ℝ) - (spinCoordSum p.2 : ℝ)) ^ 2 ∂hypercubeNoiseCoupling ι ε =
      2 * (ε : ℝ) * (Fintype.card ι : ℝ) := by
  let Q := hypercubeNoiseCoupling ι ε
  let Δ : ι → (ι → Spin) × (ι → Spin) → ℝ :=
    fun i p ↦ ((p.1 i : ℤ) : ℝ) - ((p.2 i : ℤ) : ℝ)
  have hint_Δ : ∀ i : ι, ∫ p, Δ i p ∂Q = 0 := by
    intro i
    have h1 : ∫ p, ((p.1 i : ℤ) : ℝ) ∂Q = 0 := by
      dsimp [Q]
      rw [← integral_map (f := fun ω : ι → Spin ↦ ((ω i : ℤ) : ℝ))
        measurable_fst.aemeasurable Integrable.of_finite.aestronglyMeasurable,
        map_fst_hypercubeNoiseCoupling, integral_eval_hypercubeUniformMeasure]
    have h2 : ∫ p, ((p.2 i : ℤ) : ℝ) ∂Q = 0 := by
      dsimp [Q]
      rw [← integral_map (f := fun ω : ι → Spin ↦ ((ω i : ℤ) : ℝ))
        measurable_snd.aemeasurable Integrable.of_finite.aestronglyMeasurable,
        map_snd_hypercubeNoiseCoupling, integral_eval_hypercubeUniformMeasure]
    simp only [Δ]; rw [integral_sub Integrable.of_finite Integrable.of_finite, h1, h2, sub_zero]
  have hvar_Δ : ∀ i : ι, Var[Δ i; Q] = 2 * (ε : ℝ) := by
    intro i; rw [variance_eq_sub MemLp.of_discrete, hint_Δ i]
    simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    exact integral_sub_sq_eval_hypercubeNoiseCoupling ι ε i
  have hindep : iIndepFun Δ Q :=
    (iIndepFun_pair_eval_hypercubeNoiseCoupling ι ε).comp
      (fun _ (q : Spin × Spin) ↦ ((q.1 : ℤ) : ℝ) - ((q.2 : ℤ) : ℝ))
      fun _ ↦ measurable_of_countable _
  have hint_sum : ∫ p, (∑ i : ι, Δ i) p ∂Q = 0 := by
    simp_rw [Finset.sum_apply]; rw [integral_finset_sum_finite Q Finset.univ Δ]; simp [hint_Δ]
  have hsq_eq : (∫ p, ((spinCoordSum p.1 : ℝ) - (spinCoordSum p.2 : ℝ)) ^ 2 ∂Q) =
      ∫ p, ((∑ i : ι, Δ i) p) ^ 2 ∂Q := by
    congr 1; ext p; simp [Δ, spinCoordSum_def, Finset.sum_sub_distrib]
  have hvar_sum : Var[∑ i : ι, Δ i; Q] = ∫ p, ((∑ i : ι, Δ i) p) ^ 2 ∂Q := by
    rw [variance_eq_sub MemLp.of_discrete, hint_sum]
    simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  rw [hsq_eq, ← hvar_sum, IndepFun.variance_sum (fun _ _ ↦ MemLp.of_discrete)
    (fun _ _ _ _ hij ↦ hindep.indepFun hij)]
  simp only [hvar_Δ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma markov_spinCoordSum_sub_ge {ι : Type*} [Fintype ι] (ε : unitInterval) {t : ℝ}
    (ht : 0 < t) :
    (hypercubeNoiseCoupling ι ε).real
        {p | t ≤ |(spinCoordSum p.1 : ℝ) - (spinCoordSum p.2 : ℝ)|} ≤
      (2 * (ε : ℝ) * (Fintype.card ι : ℝ)) / t ^ 2 := by
  let E : Set ((ι → Spin) × (ι → Spin)) :=
    {p | t ≤ |(spinCoordSum p.1 : ℝ) - (spinCoordSum p.2 : ℝ)|}
  have hE : MeasurableSet E := Set.Countable.measurableSet (Set.to_countable _)
  have hpt : ∀ p : (ι → Spin) × (ι → Spin),
      t ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) p ≤
        ((spinCoordSum p.1 : ℝ) - (spinCoordSum p.2 : ℝ)) ^ 2 := by
    intro p; by_cases hp : p ∈ E
    · simp only [E, Set.mem_ofPred_eq, Set.indicator_of_mem hp, mul_one] at hp ⊢
      calc t ^ 2 ≤ |(spinCoordSum p.1 : ℝ) - (spinCoordSum p.2 : ℝ)| ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_pos ht, abs_abs]; exact hp)
        _ = ((spinCoordSum p.1 : ℝ) - (spinCoordSum p.2 : ℝ)) ^ 2 := sq_abs _
    · simp only [Set.indicator_of_notMem hp, mul_zero]; positivity
  have hint := integral_mono (μ := hypercubeNoiseCoupling ι ε)
    Integrable.of_finite Integrable.of_finite hpt
  rw [integral_const_mul, integral_indicator_const _ hE, smul_eq_mul, mul_one,
    integral_spinCoordSum_sub_sq_hypercubeNoiseCoupling] at hint
  exact (le_div_iff₀' (sq_pos_of_pos ht)).mpr hint

private lemma small_spinCoordSum_measure_le {ι : Type*} [Fintype ι] (hd : 1 ≤ Fintype.card ι)
    {t : ℝ} (ht : 1 < t) :
    (hypercubeUniformMeasure ι).real {ω | |(spinCoordSum ω : ℝ)| < t} ≤
      (2 * t) / Real.sqrt (Fintype.card ι) := by
  let d : ℕ := Fintype.card ι
  let lo : ℕ := Nat.ceil (((d : ℝ) - t) / 2)
  let hi : ℕ := Nat.floor (((d : ℝ) + t) / 2)
  let vals : Finset ℤ := (Finset.Icc lo hi).image fun j : ℕ ↦ 2 * (j : ℤ) - (d : ℤ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsub : {ω : ι → Spin | |(spinCoordSum ω : ℝ)| < t} ⊆
      ⋃ z ∈ vals, {ω | spinCoordSum ω = z} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, abs_lt] at hω; rw [Set.mem_iUnion₂]
    let j : ℕ := (Finset.univ.filter fun i : ι ↦ ω i = posSpin).card
    have hcast : ((spinCoordSum ω : ℤ) : ℝ) = 2 * (j : ℝ) - (d : ℝ) := by
      exact_mod_cast spinCoordSum_eq_two_mul_card_sub ω
    refine ⟨2 * (j : ℤ) - (d : ℤ), Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩,
      spinCoordSum_eq_two_mul_card_sub ω⟩
    · rw [Nat.ceil_le]; linarith [hω.1]
    · rw [Nat.le_floor_iff (by linarith)]; linarith [hω.2]
  have hcard_Icc : ((Finset.Icc lo hi).card : ℝ) ≤ 2 * t := by
    by_cases hlohi : lo ≤ hi
    · have hlo : ((d : ℝ) - t) / 2 ≤ (lo : ℝ) := Nat.le_ceil _
      have hhi : (hi : ℝ) ≤ ((d : ℝ) + t) / 2 := Nat.floor_le (by linarith)
      rw [Nat.card_Icc, Nat.cast_sub (by omega)]; push_cast; linarith
    · rw [Finset.card_eq_zero.mpr (Finset.Icc_eq_empty_of_lt (not_le.mp hlohi)), Nat.cast_zero]
      linarith
  calc (hypercubeUniformMeasure ι).real {ω | |(spinCoordSum ω : ℝ)| < t}
    _ ≤ (hypercubeUniformMeasure ι).real (⋃ z ∈ vals, {ω | spinCoordSum ω = z}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ z ∈ vals, (hypercubeUniformMeasure ι).real {ω | spinCoordSum ω = z} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ vals, (1 / Real.sqrt (Fintype.card ι)) :=
        Finset.sum_le_sum fun z _ ↦ hypercubeUniformMeasure_real_spinCoordSum_eq_le hd z
    _ = (vals.card : ℝ) * (1 / Real.sqrt (Fintype.card ι)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Finset.Icc lo hi).card : ℝ) * (1 / Real.sqrt (Fintype.card ι)) := by
        gcongr; exact Nat.cast_le.mpr (Finset.card_image_le (s := Finset.Icc lo hi))
    _ ≤ (2 * t) * (1 / Real.sqrt (Fintype.card ι)) := by gcongr
    _ = (2 * t) / Real.sqrt (Fintype.card ι) := by ring

private lemma spinMajority_ne_imp_one_le_abs_sub {ι : Type*} [Fintype ι] {ω₁ ω₂ : ι → Spin}
    (hne : spinMajority ω₁ ≠ spinMajority ω₂) :
    (1 : ℝ) ≤ |(spinCoordSum ω₁ : ℝ) - (spinCoordSum ω₂ : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |spinCoordSum ω₁ - spinCoordSum ω₂| := by
    rw [spinMajority_def, spinMajority_def] at hne
    split_ifs at hne with ha hb hb
    · exact absurd rfl hne
    · rw [not_le] at hb; exact (show 1 ≤ spinCoordSum ω₁ - spinCoordSum ω₂ by omega).trans
        (le_abs_self _)
    · rw [not_le] at ha; exact (show 1 ≤ -(spinCoordSum ω₁ - spinCoordSum ω₂) by omega).trans
        (neg_le_abs _)
    · exact absurd rfl hne
  exact_mod_cast h1

/-- Uniform noise disagreement bound
$\mathbb{P}[\mathrm{Maj}_\iota(\omega) \ne \mathrm{Maj}_\iota(N_\varepsilon(\omega))] \le
4\varepsilon^{1/3}$ across all finite coordinate sets $\iota$ and $\varepsilon \in [0, 1]$. -/
theorem noiseDisagreeProb_spinMajority_le (ι : Type*) [Fintype ι] (ε : unitInterval) :
    noiseDisagreeProb (spinMajority (ι := ι)) ε ≤ 4 * (ε : ℝ) ^ ((1 : ℝ) / 3) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hd0 | hd
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hd0
    have hemp : {p : (ι → Spin) × (ι → Spin) | spinMajority p.1 ≠ spinMajority p.2} = ∅ := by
      ext p; simp [Subsingleton.elim p.1 p.2]
    rw [noiseDisagreeProb_def, hemp, measureReal_empty]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg ε.2.1 _)
  rcases eq_or_lt_of_le ε.2.1 with hε0 | hε
  · nth_rw 1 [show ε = 0 from Subtype.ext hε0.symm]; rw [noiseDisagreeProb_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg ε.2.1 _)
  let d : ℕ := Fintype.card ι
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  let t : ℝ := (ε : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt (d : ℝ)
  have ht_pos : 0 < t := mul_pos (Real.rpow_pos_of_pos hε _) hsqrt_pos
  have ht_sq : t ^ 2 = (ε : ℝ) ^ ((2 : ℝ) / 3) * (d : ℝ) := by
    dsimp [t]; rw [mul_pow, Real.sq_sqrt hd_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  have hratio : (2 * (ε : ℝ) * (d : ℝ)) / t ^ 2 = 2 * (ε : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [ht_sq]; nth_rw 1 [show (ε : ℝ) = (ε : ℝ) ^ ((1 : ℝ) / 3) * (ε : ℝ) ^ ((2 : ℝ) / 3) by
      rw [← Real.rpow_add hε]; norm_num]
    have h23_ne : (ε : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
    field_simp [hd_pos.ne']
  by_cases ht1 : t ≤ 1
  · have hsub : {p : (ι → Spin) × (ι → Spin) | spinMajority p.1 ≠ spinMajority p.2} ⊆
        {p | t ≤ |(spinCoordSum p.1 : ℝ) - (spinCoordSum p.2 : ℝ)|} :=
      fun _ hp ↦ ht1.trans (spinMajority_ne_imp_one_le_abs_sub hp)
    rw [noiseDisagreeProb_def]
    calc (hypercubeNoiseCoupling ι ε).real {p | spinMajority p.1 ≠ spinMajority p.2}
      _ ≤ (hypercubeNoiseCoupling ι ε).real
            {p | t ≤ |(spinCoordSum p.1 : ℝ) - (spinCoordSum p.2 : ℝ)|} := measureReal_mono hsub
      _ ≤ (2 * (ε : ℝ) * (d : ℝ)) / t ^ 2 := markov_spinCoordSum_sub_ge ε ht_pos
      _ = 2 * (ε : ℝ) ^ ((1 : ℝ) / 3) := hratio
      _ ≤ 4 * (ε : ℝ) ^ ((1 : ℝ) / 3) := by
          have := Real.rpow_nonneg hε.le ((1 : ℝ) / 3); linarith
  · push Not at ht1
    have hsub : {p : (ι → Spin) × (ι → Spin) | spinMajority p.1 ≠ spinMajority p.2} ⊆
        {p | t ≤ |(spinCoordSum p.1 : ℝ) - (spinCoordSum p.2 : ℝ)|} ∪
          {p | |(spinCoordSum p.1 : ℝ)| < t} := by
      intro p hp
      by_cases hdiff : t ≤ |(spinCoordSum p.1 : ℝ) - (spinCoordSum p.2 : ℝ)|
      · exact Or.inl hdiff
      · push Not at hdiff; refine Or.inr ?_
        simp only [Set.mem_ofPred_eq, abs_lt] at hp hdiff ⊢
        rw [spinMajority_def, spinMajority_def] at hp
        split_ifs at hp with h1 h2 h2
        · exact absurd rfl hp
        · rw [not_le] at h2
          have h1' : (0 : ℝ) ≤ (spinCoordSum p.1 : ℝ) := by exact_mod_cast h1
          have h2' : (spinCoordSum p.2 : ℝ) < 0 := by exact_mod_cast h2
          constructor <;> linarith [hdiff.2]
        · rw [not_le] at h1
          have h1' : (spinCoordSum p.1 : ℝ) < 0 := by exact_mod_cast h1
          have h2' : (0 : ℝ) ≤ (spinCoordSum p.2 : ℝ) := by exact_mod_cast h2
          constructor <;> linarith [hdiff.1]
        · exact absurd rfl hp
    have hfst : (hypercubeNoiseCoupling ι ε).real {p | |(spinCoordSum p.1 : ℝ)| < t} =
        (hypercubeUniformMeasure ι).real {ω | |(spinCoordSum ω : ℝ)| < t} := by
      rw [← map_fst_hypercubeNoiseCoupling ι ε,
        map_measureReal_apply measurable_fst (Set.Countable.measurableSet (Set.to_countable _))]
      rfl
    rw [noiseDisagreeProb_def]
    calc (hypercubeNoiseCoupling ι ε).real {p | spinMajority p.1 ≠ spinMajority p.2}
      _ ≤ (hypercubeNoiseCoupling ι ε).real
            ({p | t ≤ |(spinCoordSum p.1 : ℝ) - (spinCoordSum p.2 : ℝ)|} ∪
              {p | |(spinCoordSum p.1 : ℝ)| < t}) := measureReal_mono hsub
      _ ≤ (hypercubeNoiseCoupling ι ε).real
            {p | t ≤ |(spinCoordSum p.1 : ℝ) - (spinCoordSum p.2 : ℝ)|} +
          (hypercubeNoiseCoupling ι ε).real {p | |(spinCoordSum p.1 : ℝ)| < t} :=
          measureReal_union_le _ _
      _ ≤ (2 * (ε : ℝ) * (d : ℝ)) / t ^ 2 + (2 * t) / Real.sqrt (d : ℝ) := by
          rw [hfst]
          exact add_le_add (markov_spinCoordSum_sub_ge ε ht_pos)
            (small_spinCoordSum_measure_le hd ht1)
      _ = 4 * (ε : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [hratio]; dsimp [t]; field_simp [hsqrt_pos.ne']; ring

/-- Every sequence of majority functions over finite coordinate sets is noise stable. -/
theorem isNoiseStableSeq_spinMajority {ι : ℕ → Type*} [∀ n, Fintype (ι n)] :
    IsNoiseStableSeq (fun n ↦ spinMajority (ι := ι n)) := by
  rw [isNoiseStableSeq_iff_forall_pos]; intro η hη
  refine ⟨(η / 4) ^ 3, by positivity, fun ε hε0 hεδ n ↦ ?_⟩
  have hpow : (ε : ℝ) ^ ((1 : ℝ) / 3) ≤ η / 4 := by
    calc (ε : ℝ) ^ ((1 : ℝ) / 3)
      _ ≤ ((η / 4) ^ 3) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow hε0.le hεδ.le (by norm_num)
      _ = η / 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  exact (noiseDisagreeProb_spinMajority_le (ι n) ε).trans (by linarith)

end MajorityNoiseStability

/-! ### 3. Tribes function and pivotal-tribe count -/

section Tribes

/-- The Ben-Or–Linial tribes function $T_{l, k} : (\mathrm{Fin}\, l \times \mathrm{Fin}\, k \to
\mathrm{Spin}) \to \mathbb{Z}$, returning `1` iff some tribe $r$ is identically `+1`. -/
@[expose] def tribesFn (l k : ℕ) (ω : Fin l × Fin k → Spin) : ℤ :=
  if ∃ r : Fin k, ∀ s : Fin l, ω (s, r) = posSpin then 1 else 0

/-- Definitional expansion of `tribesFn`. -/
theorem tribesFn_def (l k : ℕ) (ω : Fin l × Fin k → Spin) :
    tribesFn l k ω = if ∃ r : Fin k, ∀ s : Fin l, ω (s, r) = posSpin then 1 else 0 := rfl

/-- `tribesFn l k ω = 1` iff at least one tribe is all `+1`. -/
@[grind =]
theorem tribesFn_eq_one_iff (l k : ℕ) (ω : Fin l × Fin k → Spin) :
    tribesFn l k ω = 1 ↔ ∃ r : Fin k, ∀ s : Fin l, ω (s, r) = posSpin := by
  rw [tribesFn_def]; split_ifs with h <;> simp [h]

/-- `tribesFn l k ω = 0` iff every tribe contains at least one `-1`. -/
@[grind =]
theorem tribesFn_eq_zero_iff (l k : ℕ) (ω : Fin l × Fin k → Spin) :
    tribesFn l k ω = 0 ↔ ∀ r : Fin k, ∃ s : Fin l, ω (s, r) = negSpin := by
  rw [tribesFn_def]; split_ifs with h
  · simp only [one_ne_zero, false_iff, not_forall, not_exists]
    obtain ⟨r, hr⟩ := h; exact ⟨r, fun s hs ↦ negSpin_ne_posSpin (hs.symm.trans (hr s))⟩
  · simp only [true_iff]; push Not at h; intro r; obtain ⟨s, hs⟩ := h r
    exact (eq_negSpin_or_eq_posSpin (ω (s, r))).elim
      (fun hneg ↦ ⟨s, hneg⟩) (fun hpos ↦ absurd hpos hs)

/-- `tribesFn` takes values in `{0, 1}`. -/
theorem tribesFn_eq_zero_or_one (l k : ℕ) (ω : Fin l × Fin k → Spin) :
    tribesFn l k ω = 0 ∨ tribesFn l k ω = 1 := by
  rw [tribesFn_def]; split_ifs <;> simp

/-- `tribesFn` is nonnegative. -/
theorem tribesFn_nonneg (l k : ℕ) (ω : Fin l × Fin k → Spin) : 0 ≤ tribesFn l k ω := by
  rcases tribesFn_eq_zero_or_one l k ω with h | h <;> simp [h]

/-- `tribesFn` is bounded above by `1`. -/
theorem tribesFn_le_one (l k : ℕ) (ω : Fin l × Fin k → Spin) : tribesFn l k ω ≤ 1 := by
  rcases tribesFn_eq_zero_or_one l k ω with h | h <;> simp [h]

/-- The finset of pivotal tribes $r \in \mathrm{Fin}\, k$ having exactly one `-1` coordinate. -/
@[expose] def pivotalTribeFinset (l k : ℕ) (ω : Fin l × Fin k → Spin) : Finset (Fin k) :=
  Finset.univ.filter fun r : Fin k ↦
    (Finset.univ.filter fun s : Fin l ↦ ω (s, r) = negSpin).card = 1

/-- Definitional expansion of `pivotalTribeFinset`. -/
theorem pivotalTribeFinset_def (l k : ℕ) (ω : Fin l × Fin k → Spin) :
    pivotalTribeFinset l k ω = Finset.univ.filter fun r : Fin k ↦
      (Finset.univ.filter fun s : Fin l ↦ ω (s, r) = negSpin).card = 1 := rfl

/-- Membership in `pivotalTribeFinset`. -/
@[simp, grind =]
theorem mem_pivotalTribeFinset {l k : ℕ} {ω : Fin l × Fin k → Spin} {r : Fin k} :
    r ∈ pivotalTribeFinset l k ω ↔
      (Finset.univ.filter fun s : Fin l ↦ ω (s, r) = negSpin).card = 1 := by
  simp [pivotalTribeFinset_def]

/-- The number of pivotal tribes in `ω : Fin l × Fin k → Spin`. -/
@[expose] def pivotalTribeCount (l k : ℕ) (ω : Fin l × Fin k → Spin) : ℕ :=
  (pivotalTribeFinset l k ω).card

/-- Definitional expansion of `pivotalTribeCount`. -/
theorem pivotalTribeCount_def (l k : ℕ) (ω : Fin l × Fin k → Spin) :
    pivotalTribeCount l k ω = (pivotalTribeFinset l k ω).card := rfl

/-- `tribesFn l k` is monotone with respect to the coordinatewise order on spins. -/
theorem monotone_tribesFn (l k : ℕ) : Monotone (tribesFn l k) := by
  intro ω₁ ω₂ hle
  rcases tribesFn_eq_zero_or_one l k ω₁ with h0 | h1
  · rw [h0]; exact tribesFn_nonneg l k ω₂
  · obtain ⟨r, hr⟩ := (tribesFn_eq_one_iff l k ω₁).mp h1
    rw [h1, (tribesFn_eq_one_iff l k ω₂).mpr
      ⟨r, fun s ↦ le_antisymm (le_posSpin _) (hr s ▸ hle (s, r))⟩]

/-- `tribesFn l k` is coordinate transitive via block-preserving permutations
$\mathfrak{S}_l \times \mathfrak{S}_k$. -/
theorem isCoordTransitive_tribesFn (l k : ℕ) : IsCoordTransitive (tribesFn l k) := by
  rw [isCoordTransitive_iff]
  rintro ⟨s₁, r₁⟩ ⟨s₂, r₂⟩
  let σ : Equiv.Perm (Fin l × Fin k) := (Equiv.swap s₁ s₂).prodCongr (Equiv.swap r₁ r₂)
  refine ⟨σ, mem_coordAutGroup_iff.mpr fun ω ↦ ?_, by simp [σ]⟩
  rcases tribesFn_eq_zero_or_one l k ω with h0 | h1
  · rw [h0, tribesFn_eq_zero_iff]; intro r
    obtain ⟨s, hs⟩ := (tribesFn_eq_zero_iff l k ω).mp h0 ((Equiv.swap r₁ r₂)⁻¹ r)
    refine ⟨(Equiv.swap s₁ s₂) s, ?_⟩
    simp only [σ, permSpinConfig_apply, Equiv.Perm.inv_def, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_swap, Equiv.swap_apply_self]
    exact hs
  · rw [h1, tribesFn_eq_one_iff]; obtain ⟨r, hr⟩ := (tribesFn_eq_one_iff l k ω).mp h1
    refine ⟨(Equiv.swap r₁ r₂) r, fun s ↦ ?_⟩
    simp only [σ, permSpinConfig_apply, Equiv.Perm.inv_def, Equiv.prodCongr_symm,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_swap, Equiv.swap_apply_self]
    exact hr ((Equiv.swap s₁ s₂) s)

/-- Under the uniform hypercube measure, $\mathbb{P}[T_{l, k} = 0] = (1 - 2^{-l})^k$. -/
theorem hypercubeUniformMeasure_real_tribesFn_eq_zero (l k : ℕ) :
    (hypercubeUniformMeasure (Fin l × Fin k)).real {ω | tribesFn l k ω = 0} =
      (1 - (1 / 2 : ℝ) ^ l) ^ k := by
  let Bad : Type := {v : Fin l → Spin // v ≠ fun _ ↦ posSpin}
  have hcard_bad : Fintype.card Bad = 2 ^ l - 1 := by
    change Fintype.card {v : Fin l → Spin // ¬(v = fun _ ↦ posSpin)} = 2 ^ l - 1
    rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, card_spin,
      Fintype.card_unique]
  let e : {ω : Fin l × Fin k → Spin | tribesFn l k ω = 0} ≃ (Fin k → Bad) :=
    { toFun := fun ⟨ω, hω⟩ r ↦ ⟨fun s ↦ ω (s, r), fun hv ↦ by
        obtain ⟨s, hs⟩ := (tribesFn_eq_zero_iff l k ω).mp hω r
        exact negSpin_ne_posSpin (hs.symm.trans (congrFun hv s))⟩
      invFun := fun f ↦ ⟨fun p ↦ (f p.2).1 p.1, (tribesFn_eq_zero_iff l k _).mpr fun r ↦ by
        obtain ⟨s, hs⟩ := Function.ne_iff.mp (f r).2
        exact (eq_negSpin_or_eq_posSpin ((f r).1 s)).elim (fun h ↦ ⟨s, h⟩) (fun h ↦ absurd h hs)⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext ⟨_, _⟩; rfl
      right_inv := fun _ ↦ by ext _ _; rfl }
  have hncard : Set.ncard {ω : Fin l × Fin k → Spin | tribesFn l k ω = 0} = (2 ^ l - 1) ^ k := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, Fintype.card_congr e,
      Fintype.card_fun, Fintype.card_fin, hcard_bad]
  rw [hypercubeUniformMeasure_real_apply, hncard, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  calc ((2 : ℝ) ^ l - 1) ^ k * (1 / 2 : ℝ) ^ (l * k)
    _ = (((2 : ℝ) ^ l - 1) * (1 / 2 : ℝ) ^ l) ^ k := by rw [pow_mul, mul_pow]
    _ = (1 - (1 / 2 : ℝ) ^ l) ^ k := by
        congr 1; rw [sub_mul, one_mul, ← mul_pow]; norm_num

private lemma mem_spinPivotalFinset_tribesFn_of_eq_zero_iff {l k : ℕ}
    {ω : Fin l × Fin k → Spin} (h0 : tribesFn l k ω = 0) (p : Fin l × Fin k) :
    p ∈ spinPivotalFinset (tribesFn l k) ω ↔
      (Finset.univ.filter fun s : Fin l ↦ ω (s, p.2) = negSpin) = {p.1} := by
  rcases p with ⟨s₀, r₀⟩
  rw [mem_spinPivotalFinset, h0]
  refine ⟨fun hp ↦ ?_, fun hfilt ↦ ?_⟩
  · have h1 : tribesFn l k (flipSpinCoord ω (s₀, r₀)) = 1 :=
      (tribesFn_eq_zero_or_one l k _).resolve_left hp
    obtain ⟨r, hr⟩ := (tribesFn_eq_one_iff l k _).mp h1
    have hr_eq : r = r₀ := by
      by_contra hne
      obtain ⟨s, hs⟩ := (tribesFn_eq_zero_iff l k ω).mp h0 r
      have hflip : flipSpinCoord ω (s₀, r₀) (s, r) = ω (s, r) :=
        flipSpinCoord_of_ne ω fun heq ↦ hne (Prod.mk.inj heq).2
      exact negSpin_ne_posSpin (hs.symm.trans (hflip.symm.trans (hr s)))
    subst hr_eq; ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hs ↦ ?_, ?_⟩
    · by_contra hne
      have hflip : flipSpinCoord ω (s₀, r) (s, r) = ω (s, r) :=
        flipSpinCoord_of_ne ω fun heq ↦ hne (Prod.mk.inj heq).1
      exact negSpin_ne_posSpin (hs.symm.trans (hflip.symm.trans (hr s)))
    · rintro rfl; have hflip := hr s; rw [flipSpinCoord_same] at hflip
      simpa using congrArg Neg.neg hflip
  · suffices h1 : tribesFn l k (flipSpinCoord ω (s₀, r₀)) = 1 by rw [h1]; exact one_ne_zero
    rw [tribesFn_eq_one_iff]; refine ⟨r₀, fun s ↦ ?_⟩
    by_cases hs : s = s₀
    · subst hs
      have hmem : s ∈ Finset.univ.filter fun u : Fin l ↦ ω (u, r₀) = negSpin := by
        rw [hfilt]; exact Finset.mem_singleton_self s
      rw [flipSpinCoord_same, (Finset.mem_filter.mp hmem).2, neg_negSpin]
    · have hnotmem : s ∉ Finset.univ.filter fun u : Fin l ↦ ω (u, r₀) = negSpin := by
        rw [hfilt]; exact Finset.notMem_singleton.mpr hs
      have hne_neg : ω (s, r₀) ≠ negSpin := by simpa using hnotmem
      rw [flipSpinCoord_of_ne ω fun heq ↦ hs (Prod.mk.inj heq).1]
      exact (eq_negSpin_or_eq_posSpin (ω (s, r₀))).elim (fun h ↦ absurd h hne_neg) id

/-- On the zero set $\{T_{l, k}(\omega) = 0\}$, the number of pivotal coordinates equals the
number of pivotal tribes. -/
theorem card_spinPivotalFinset_tribesFn_of_eq_zero {l k : ℕ} {ω : Fin l × Fin k → Spin}
    (h0 : tribesFn l k ω = 0) :
    (spinPivotalFinset (tribesFn l k) ω).card = pivotalTribeCount l k ω := by
  rw [pivotalTribeCount_def]
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · intro p hp
    rw [mem_pivotalTribeFinset,
      (mem_spinPivotalFinset_tribesFn_of_eq_zero_iff h0 p).mp hp, Finset.card_singleton]
  · intro p₁ hp₁ p₂ hp₂ hreq
    have hf₁ := (mem_spinPivotalFinset_tribesFn_of_eq_zero_iff h0 p₁).mp hp₁
    have hf₂ := (mem_spinPivotalFinset_tribesFn_of_eq_zero_iff h0 p₂).mp hp₂
    rw [hreq] at hf₁
    exact Prod.ext (Finset.singleton_injective (hf₁.symm.trans hf₂)) hreq
  · intro r₀ hr₀
    rw [mem_pivotalTribeFinset, Finset.card_eq_one] at hr₀
    obtain ⟨s₀, hs₀⟩ := hr₀
    exact ⟨(s₀, r₀), (mem_spinPivotalFinset_tribesFn_of_eq_zero_iff h0 (s₀, r₀)).mpr hs₀, rfl⟩

private noncomputable def tribePivotalInd (l k : ℕ) (r : Fin k)
    (ω : Fin l × Fin k → Spin) : ℝ :=
  if (Finset.univ.filter fun s : Fin l ↦ ω (s, r) = negSpin).card = 1 then 1 else 0

private lemma integral_tribePivotalInd (l k : ℕ) (r : Fin k) :
    ∫ ω, tribePivotalInd l k r ω ∂hypercubeUniformMeasure (Fin l × Fin k) =
      (l : ℝ) * (1 / 2 : ℝ) ^ l := by
  let E : Set (Fin l → Spin) :=
    {v | (Finset.univ.filter fun s : Fin l ↦ v s = negSpin).card = 1}
  let π : (Fin l × Fin k → Spin) → (Fin l → Spin) := fun ω s ↦ ω (s, r)
  have hπ_map : (hypercubeUniformMeasure (Fin l × Fin k)).map π =
      hypercubeUniformMeasure (Fin l) :=
    map_comp_injective_hypercubeUniformMeasure (fun s : Fin l ↦ (s, r))
      fun _ _ h ↦ (Prod.mk.inj h).1
  have hpt : tribePivotalInd l k r = fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) (π ω) := by
    ext ω; simp only [tribePivotalInd, E, π, Set.indicator, Set.mem_ofPred_eq]
  rw [hpt, ← integral_map (Measurable.of_eval fun s ↦ measurable_pi_apply (s, r)).aemeasurable
    Integrable.of_finite.aestronglyMeasurable, hπ_map,
    integral_indicator_const _ (Set.Countable.measurableSet (Set.to_countable _)),
    smul_eq_mul, mul_one, hypercubeUniformMeasure_real_apply, Fintype.card_fin]
  congr 1
  let f : Fin l → Fin l → Spin := fun s₀ s ↦ if s = s₀ then negSpin else posSpin
  have hinj : Function.Injective f := fun s₁ s₂ heq ↦ by
    have h1 := congrFun heq s₁; simp only [f, ↓reduceIte] at h1
    split_ifs at h1 with hs; exacts [hs, absurd h1 negSpin_ne_posSpin]
  have hEq : E.toFinset = Finset.univ.image f := by
    ext v; simp only [E, Set.mem_toFinset, Set.mem_ofPred_eq, Finset.card_eq_one,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨s₀, hs₀⟩ ↦ ⟨s₀, funext fun s ↦ ?_⟩, fun ⟨s₀, hv⟩ ↦ ⟨s₀, ?_⟩⟩
    · by_cases hs : s = s₀
      · subst hs
        have hmem : s ∈ Finset.univ.filter fun u : Fin l ↦ v u = negSpin := by
          rw [hs₀]; exact Finset.mem_singleton_self s
        simp [f, (Finset.mem_filter.mp hmem).2]
      · have hnotmem : s ∉ Finset.univ.filter fun u : Fin l ↦ v u = negSpin := by
          rw [hs₀]; exact Finset.notMem_singleton.mpr hs
        have hne_neg : v s ≠ negSpin := by simpa using hnotmem
        exact (eq_negSpin_or_eq_posSpin (v s)).elim (fun h ↦ absurd h hne_neg)
          (fun h ↦ by simp [f, hs, h])
    · subst hv; ext s; simp [f, negSpin_ne_posSpin, eq_comm]
  rw [Set.ncard_eq_toFinset_card', hEq, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

private lemma indepFun_tribePivotalInd (l k : ℕ) {r₁ r₂ : Fin k} (hne : r₁ ≠ r₂) :
    IndepFun (tribePivotalInd l k r₁) (tribePivotalInd l k r₂)
      (hypercubeUniformMeasure (Fin l × Fin k)) := by
  let Z : (Fin l × Fin k) → (Fin l × Fin k → Spin) → Spin := fun i ω ↦ ω i
  let S : Fin k → Set (Fin l × Fin k) := fun r ↦ Set.range fun s : Fin l ↦ (s, r)
  have hmeas : ∀ r : Fin k, Measurable[TauCeti.Probability.blockSigma Z (S r)]
      (tribePivotalInd l k r) := by
    intro r
    have hπ : Measurable[TauCeti.Probability.blockSigma Z (S r)]
        (fun ω : Fin l × Fin k → Spin ↦ fun s : Fin l ↦ ω (s, r)) :=
      (@measurable_pi_iff _ _ _ (TauCeti.Probability.blockSigma Z (S r)) _ _).mpr fun s ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := S r)
          (Set.mem_range.mpr ⟨s, rfl⟩)
    let g : (Fin l → Spin) → ℝ := fun v ↦
      if (Finset.univ.filter fun s : Fin l ↦ v s = negSpin).card = 1 then 1 else 0
    exact (measurable_of_countable g).comp hπ
  have hdisj : Disjoint (S r₁) (S r₂) := by
    rw [Set.disjoint_left]; rintro _ ⟨s₁, rfl⟩ ⟨s₂, heq⟩; exact hne (Prod.mk.inj heq).2.symm
  exact TauCeti.Probability.indepFun_of_measurable_blockSigma
    ((iIndepFun_eval_hypercubeUniformMeasure (Fin l × Fin k)).precomp Subtype.val_injective)
    (fun i _ ↦ measurable_pi_apply i) hdisj (hmeas r₁) (hmeas r₂)

/-- Expected number of pivotal tribes under the uniform measure is $k l 2^{-l}$. -/
theorem integral_pivotalTribeCount (l k : ℕ) :
    ∫ ω, (pivotalTribeCount l k ω : ℝ) ∂hypercubeUniformMeasure (Fin l × Fin k) =
      (k : ℝ) * (l : ℝ) * (1 / 2 : ℝ) ^ l := by
  have hsum : (fun ω : Fin l × Fin k → Spin ↦ (pivotalTribeCount l k ω : ℝ)) =
      fun ω ↦ ∑ r : Fin k, tribePivotalInd l k r ω := by
    ext ω; simp [pivotalTribeCount_def, pivotalTribeFinset_def, tribePivotalInd, Finset.sum_boole]
  rw [hsum, integral_finset_sum_finite _ Finset.univ (tribePivotalInd l k)]
  simp only [integral_tribePivotalInd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; ring

/-- Variance of `pivotalTribeCount` is bounded above by its mean $k l 2^{-l}$. -/
theorem variance_pivotalTribeCount_le (l k : ℕ) :
    Var[fun ω ↦ (pivotalTribeCount l k ω : ℝ); hypercubeUniformMeasure (Fin l × Fin k)] ≤
      (k : ℝ) * (l : ℝ) * (1 / 2 : ℝ) ^ l := by
  let μ := hypercubeUniformMeasure (Fin l × Fin k)
  have hsum : (fun ω : Fin l × Fin k → Spin ↦ (pivotalTribeCount l k ω : ℝ)) =
      ∑ r : Fin k, tribePivotalInd l k r := by
    ext ω; simp [pivotalTribeCount_def, pivotalTribeFinset_def, tribePivotalInd, Finset.sum_boole]
  have hvar_r : ∀ r : Fin k, Var[tribePivotalInd l k r; μ] ≤ (l : ℝ) * (1 / 2 : ℝ) ^ l := by
    intro r
    have hsq : (fun ω ↦ tribePivotalInd l k r ω ^ 2) = tribePivotalInd l k r := by
      ext ω; simp only [tribePivotalInd]; split_ifs <;> norm_num
    rw [variance_eq_sub MemLp.of_discrete]; simp only [Pi.pow_apply]
    rw [show (fun ω ↦ tribePivotalInd l k r ω ^ 2) = tribePivotalInd l k r from hsq,
      integral_tribePivotalInd]
    linarith [sq_nonneg ((l : ℝ) * (1 / 2 : ℝ) ^ l)]
  rw [hsum, IndepFun.variance_sum (fun _ _ ↦ MemLp.of_discrete)
    (fun _ _ _ _ hne ↦ indepFun_tribePivotalInd l k hne)]
  calc ∑ r : Fin k, Var[tribePivotalInd l k r; μ]
    _ ≤ ∑ _r : Fin k, (l : ℝ) * (1 / 2 : ℝ) ^ l := Finset.sum_le_sum fun r _ ↦ hvar_r r
    _ = (k : ℝ) * (l : ℝ) * (1 / 2 : ℝ) ^ l := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- When $\mu_n = k_n l_n 2^{-l_n} \to \infty$, the pivotal-tribe count exceeds
$\lfloor \mu_n / 2 \rfloor$ with probability tending to `1`. -/
theorem hypercubeUniformMeasure_real_pivotalTribeCount_gt_tendsto_one {l k : ℕ → ℕ}
    (hμ : Filter.Tendsto (fun n ↦ (k n : ℝ) * (l n : ℝ) * (1 / 2 : ℝ) ^ (l n))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ (hypercubeUniformMeasure (Fin (l n) × Fin (k n))).real
        {ω | Nat.floor (((k n : ℝ) * (l n : ℝ) * (1 / 2 : ℝ) ^ (l n)) / 2) <
          pivotalTribeCount (l n) (k n) ω})
      Filter.atTop (nhds 1) := by
  let μseq : ℕ → ℝ := fun n ↦ (k n : ℝ) * (l n : ℝ) * (1 / 2 : ℝ) ^ (l n)
  have h_inv : Filter.Tendsto (fun n ↦ 1 - 4 / μseq n) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n ↦ 4 / μseq n) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hμ
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_inv tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hμ.eventually_gt_atTop 0] with n hμn
  let P := hypercubeUniformMeasure (Fin (l n) × Fin (k n))
  let X : (Fin (l n) × Fin (k n) → Spin) → ℝ := fun ω ↦ (pivotalTribeCount (l n) (k n) ω : ℝ)
  let E : Set (Fin (l n) × Fin (k n) → Spin) :=
    {ω | Nat.floor (μseq n / 2) < pivotalTribeCount (l n) (k n) ω}
  have hE : MeasurableSet E := Set.Countable.measurableSet (Set.to_countable _)
  have hcompl_sub : Eᶜ ⊆ {ω | μseq n / 2 ≤ |X ω - P[X]|} := by
    intro ω hω
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
    have hX : X ω ≤ μseq n / 2 :=
      (Nat.cast_le.mpr hω).trans (Nat.floor_le (by positivity))
    rw [integral_pivotalTribeCount (l n) (k n)]
    calc μseq n / 2 ≤ μseq n - X ω := by linarith
      _ ≤ |μseq n - X ω| := le_abs_self _
      _ = |X ω - μseq n| := abs_sub_comm _ _
  have hcheb : P.real {ω | μseq n / 2 ≤ |X ω - P[X]|} ≤ 4 / μseq n := by
    have hmeas := meas_ge_le_variance_div_sq (μ := P) (X := X) MemLp.of_discrete (half_pos hμn)
    rw [measureReal_def]
    calc (P {ω | μseq n / 2 ≤ |X ω - P[X]|}).toReal
      _ ≤ (ENNReal.ofReal (Var[X; P] / (μseq n / 2) ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas
      _ = Var[X; P] / (μseq n / 2) ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (variance_nonneg X P) (sq_nonneg _))
      _ ≤ μseq n / (μseq n / 2) ^ 2 := by gcongr; exact variance_pivotalTribeCount_le (l n) (k n)
      _ = 4 / μseq n := by field_simp [hμn.ne']; ring
  have hprob : P.real E = 1 - P.real Eᶜ := by rw [measureReal_compl hE, probReal_univ]; ring
  rw [hprob]; linarith [measureReal_mono (μ := P) hcompl_sub]

end Tribes

end PaperLib.ProbabilityTheory
