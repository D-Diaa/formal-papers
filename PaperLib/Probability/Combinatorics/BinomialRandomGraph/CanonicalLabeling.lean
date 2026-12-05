module

public import PaperLib.Combinatorics.SimpleGraph.DegreeNeighborhood
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DiameterTwo
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeFiber
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.NeighborhoodFiber
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.PairExclusionFiber
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.Distributions.BinomialMode
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Degree-Neighborhood Uniqueness and Canonical Labeling in `G(n, p)`

In `G(Fin n, p n)` with `p n ≤ 1 - c` (`c > 0`, in particular `p n ≤ 1 / 2`) and
`n * p n / (log n)^2 → ∞`, all distinct vertices have pairwise distinct degree neighborhoods with
high probability (Mossel–Ross, *IEEE Trans. Netw. Sci. Eng.* 6(2):145–157, 2019; strengthening
Czajka–Pandurangan, *J. Discrete Algorithms* 6(1):85–92, 2008). Consequently
`SimpleGraph.canonicalDegreeLabeling` canonically labels `G(Fin n, p n)`, `Aut(G)` is trivial, and
`G(Fin n, p n)` is exactly shotgun `3`-reconstructable when `p n ≤ 1 - c`, while unrestricted
`n * p n / (log n)^2 → ∞` yields shotgun `3`-reconstructability up to isomorphism, all under
standard Lean axioms.

## Main declarations

- Finite-vertex collision bounds: `SimpleGraph.binomialRandom_real_sameDegreeNeighborhood_le`,
  `SimpleGraph.binomialRandom_real_exists_sameDegreeNeighborhood_le`.
- High-probability uniqueness, canonical labeling, and asymmetry:
  `SimpleGraph.tendsto_binomialRandom_real_unique_degreeNeighborhood_of_le`,
  `SimpleGraph.tendsto_binomialRandom_real_unique_degreeNeighborhood`,
  `SimpleGraph.tendsto_binomialRandom_real_injective_degreeNeighborhoodKey_of_le`,
  `SimpleGraph.tendsto_binomialRandom_real_injective_degreeNeighborhoodKey`,
  `SimpleGraph.tendsto_binomialRandom_real_subsingleton_iso_of_le`,
  `SimpleGraph.tendsto_binomialRandom_real_unique_degreeNeighborhood_of_log_log`,
  `SimpleGraph.tendsto_binomialRandom_real_injective_degreeNeighborhoodKey_of_log_log`.
- Shotgun `3`-reconstructability and boundary sharpness:
  `SimpleGraph.tendsto_binomialRandom_real_isExactShotgunReconstructable_three_of_le`,
  `SimpleGraph.tendsto_binomialRandom_real_isExactShotgunReconstructable_three`,
  `SimpleGraph.tendsto_binomialRandom_real_isShotgunReconstructable_three`,
  `SimpleGraph.binomialRandom_zero_real_sameDegreeNeighborhood_eq_one`,
  `SimpleGraph.binomialRandom_zero_real_unique_degreeNeighborhood_eq_zero`,
  `SimpleGraph.binomialRandom_one_real_sameDegreeNeighborhood_eq_one`,
  `SimpleGraph.binomialRandom_one_real_unique_degreeNeighborhood_eq_zero`,
  `SimpleGraph.binomialRandom_one_real_isShotgunReconstructable_three_eq_one`.
-/

public section

namespace SimpleGraph

open Filter MeasureTheory Measure ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Unimodal binomial residue-class equidistribution -/

section BinomialResidue

private lemma sum_range_binomial_real_singleton (m : ℕ) (q : unitInterval) :
    ∑ k ∈ Finset.range (m + 1), Bin(m, q).real {k} = 1 := by
  calc ∑ k ∈ Finset.range (m + 1), Bin(m, q).real {k}
      = ∑ k ∈ Finset.range (m + 1), (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (m - k) * (m.choose k : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [binomial_real_singleton]; ring
    _ = ((q : ℝ) + (1 - (q : ℝ))) ^ m := (add_pow (q : ℝ) (1 - (q : ℝ)) m).symm
    _ = 1 := by ring

private lemma binomial_real_eq_inter_range (m : ℕ) (q : unitInterval) (S : Set ℕ) :
    Bin(m, q).real S = Bin(m, q).real (S ∩ (Finset.range (m + 1) : Set ℕ)) := by
  have hm_fin : MeasurableSet (Finset.range (m + 1) : Set ℕ) := (Set.toFinite _).measurableSet
  have hcompl : Bin(m, q).real ((Finset.range (m + 1) : Set ℕ)ᶜ) = 0 := by
    rw [measureReal_compl hm_fin, probReal_univ, ← sum_measureReal_singleton,
      sum_range_binomial_real_singleton, sub_self]
  have hsub : S \ (Finset.range (m + 1) : Set ℕ) ⊆ (Finset.range (m + 1) : Set ℕ)ᶜ :=
    fun _ h ↦ h.2
  have hdiff : Bin(m, q).real (S \ (Finset.range (m + 1) : Set ℕ)) = 0 :=
    le_antisymm ((measureReal_mono hsub (measure_ne_top _ _)).trans_eq hcompl) measureReal_nonneg
  linarith [measureReal_inter_add_sdiff (μ := Bin(m, q)) (s := S) hm_fin]

private lemma binomial_real_mod_eq_sum (m : ℕ) (q : unitInterval) {K r : ℕ} (hr : r < K) :
    Bin(m, q).real {k : ℕ | k % K = r} =
      ∑ j ∈ Finset.range (m + 1), Bin(m, q).real {j * K + r} := by
  have hK : 0 < K := Nat.zero_lt_of_lt hr
  let S₀ : Finset ℕ := (Finset.range (m + 1)).filter fun k ↦ k % K = r
  let J₀ : Finset ℕ := (Finset.range (m + 1)).filter fun j ↦ j * K + r < m + 1
  rw [binomial_real_eq_inter_range, show ({k : ℕ | k % K = r} ∩ (Finset.range (m + 1) : Set ℕ)) =
      (S₀ : Set ℕ) by ext k; simp [S₀, and_comm], ← sum_measureReal_singleton]
  have hsumJ : ∑ j ∈ Finset.range (m + 1), Bin(m, q).real {j * K + r} =
      ∑ j ∈ J₀, Bin(m, q).real {j * K + r} := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun j ↦ j * K + r < m + 1) _)]
    intro j hj hjJ; simp only [Finset.mem_filter, hj, true_and, not_lt] at hjJ
    rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [hsumJ]; refine Finset.sum_nbij' (fun k ↦ k / K) (fun j ↦ j * K + r) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [S₀, J₀, Finset.mem_filter, Finset.mem_range] at hk ⊢
    rw [mul_comm, ← hk.2, Nat.div_add_mod]
    exact ⟨lt_of_le_of_lt (Nat.div_le_self k K) hk.1, hk.1⟩
  · intro j hj; simp only [S₀, J₀, Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.2, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]⟩
  · intro k hk; simp only [S₀, Finset.mem_filter, Finset.mem_range] at hk
    rw [mul_comm, ← hk.2, Nat.div_add_mod]
  · intro _ _; rw [mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt hr, add_zero]
  · intro k hk; simp only [S₀, Finset.mem_filter, Finset.mem_range] at hk
    rw [mul_comm, ← hk.2, Nat.div_add_mod]

private lemma sum_mod_diff_le_two_mul_mode (m : ℕ) {q : unitInterval} (hq1 : (q : ℝ) < 1)
    {K r₁ r₂ : ℕ} (hr12 : r₁ ≤ r₂) (hr₂ : r₂ < K) :
    |Bin(m, q).real {k : ℕ | k % K = r₂} - Bin(m, q).real {k : ℕ | k % K = r₁}| ≤
      2 * Bin(m, q).real {⌊((m : ℝ) + 1) * (q : ℝ)⌋₊} := by
  have hK : 0 < K := Nat.zero_lt_of_lt hr₂
  have hr₁ : r₁ < K := lt_of_le_of_lt hr12 hr₂
  have hmp_nn : 0 ≤ ((m : ℝ) + 1) * (q : ℝ) := mul_nonneg (by positivity) q.2.1
  set x₀ : ℕ := ⌊((m : ℝ) + 1) * (q : ℝ)⌋₊
  set f : ℕ → ℝ := fun k ↦ Bin(m, q).real {k}
  have hx₀_le : (x₀ : ℝ) ≤ ((m : ℝ) + 1) * (q : ℝ) := Nat.floor_le hmp_nn
  have hx₀_lt : x₀ < m + 1 :=
    (Nat.floor_lt hmp_nn).mpr (by simpa using (by gcongr : ((m : ℝ) + 1) * q < ((m : ℝ) + 1) * 1))
  let j₀ : ℕ := x₀ / K
  have hj₀_le : j₀ ≤ m := le_trans (Nat.div_le_self x₀ K) (Nat.lt_succ_iff.mp hx₀_lt)
  have hj₀_mul_le : j₀ * K ≤ x₀ := Nat.div_mul_le_self x₀ K
  have hx₀_lt_succ : x₀ < (j₀ + 1) * K := by
    have := Nat.mod_lt x₀ hK; have : K * j₀ + x₀ % K = x₀ := Nat.div_add_mod x₀ K; nlinarith
  let g : ℕ → ℝ := fun j ↦ f (j * K + r₂) - f (j * K + r₁)
  have hdiff : Bin(m, q).real {k : ℕ | k % K = r₂} - Bin(m, q).real {k : ℕ | k % K = r₁} =
      (∑ j ∈ Finset.range j₀, g j) + g j₀ + ∑ t ∈ Finset.range (m - j₀), g (j₀ + 1 + t) := by
    rw [binomial_real_mod_eq_sum m q hr₂, binomial_real_mod_eq_sum m q hr₁,
      ← Finset.sum_sub_distrib, show m + 1 = (j₀ + 1) + (m - j₀) by omega,
      Finset.sum_range_add, Finset.sum_range_succ]
  have hS1_nn : 0 ≤ ∑ j ∈ Finset.range j₀, g j :=
    Finset.sum_nonneg fun j hj ↦ sub_nonneg.mpr <| by
      have hj1 : (j + 1) * K ≤ x₀ :=
        (Nat.mul_le_mul_right K (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans hj₀_mul_le
      have hjr : j * K + r₂ < (j + 1) * K := by rw [add_mul, one_mul]; omega
      exact binomial_real_singleton_mono_of_le hq1 (Nat.add_le_add_left hr12 _)
        ((Nat.cast_le.mpr (hjr.le.trans hj1)).trans hx₀_le)
  have hS1_le : ∑ j ∈ Finset.range j₀, g j ≤ f x₀ := by
    cases hEq : j₀ with
    | zero => simp [f]
    | succ d =>
        have hd_le : (d + 1) * K ≤ x₀ := hEq ▸ hj₀_mul_le
        have htele1 : ∑ j ∈ Finset.range (d + 1), g j =
            (∑ j ∈ Finset.range d, (f (j * K + r₂) - f ((j + 1) * K + r₁))) +
              f (d * K + r₂) - f r₁ := by
          dsimp only [g]; rw [Finset.sum_sub_distrib,
            Finset.sum_range_succ (fun j ↦ f (j * K + r₂)) d,
            Finset.sum_range_succ' (fun j ↦ f (j * K + r₁)) d, zero_mul, zero_add,
            Finset.sum_sub_distrib]; ring
        rw [htele1]
        have hmid : ∑ j ∈ Finset.range d, (f (j * K + r₂) - f ((j + 1) * K + r₁)) ≤ 0 :=
          Finset.sum_nonpos fun j hj ↦ sub_nonpos.mpr <| by
            have hj2 : (j + 2) * K ≤ x₀ :=
              (Nat.mul_le_mul_right K (by have := Finset.mem_range.mp hj; omega)).trans hd_le
            have hjr : (j + 1) * K + r₁ < (j + 2) * K := by nlinarith
            exact binomial_real_singleton_mono_of_le hq1 (by nlinarith)
              ((Nat.cast_le.mpr (hjr.le.trans hj2)).trans hx₀_le)
        linarith [measureReal_nonneg (μ := Bin(m, q)) (s := {r₁}),
          binomial_real_singleton_le_mode m hq1 (d * K + r₂)]
  have hmid_lo : -f x₀ ≤ g j₀ := by
    dsimp only [g]; linarith [measureReal_nonneg (μ := Bin(m, q)) (s := {j₀ * K + r₂}),
      binomial_real_singleton_le_mode m hq1 (j₀ * K + r₁)]
  have hmid_hi : g j₀ ≤ f x₀ := by
    dsimp only [g]; linarith [binomial_real_singleton_le_mode m hq1 (j₀ * K + r₂),
      measureReal_nonneg (μ := Bin(m, q)) (s := {j₀ * K + r₁})]
  have hS3_le : ∑ t ∈ Finset.range (m - j₀), g (j₀ + 1 + t) ≤ 0 :=
    Finset.sum_nonpos fun _ _ ↦ sub_nonpos.mpr
      (binomial_real_singleton_anti_of_ge (by nlinarith) (by omega))
  have hS3_ge : -f x₀ ≤ ∑ t ∈ Finset.range (m - j₀), g (j₀ + 1 + t) := by
    cases m - j₀ with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, neg_le_iff_add_nonneg, zero_add]
        exact measureReal_nonneg
    | succ d =>
        have htele2 : ∑ t ∈ Finset.range (d + 1), g (j₀ + 1 + t) =
            (∑ t ∈ Finset.range d, (f ((j₀ + 1 + t) * K + r₂) -
              f ((j₀ + 1 + (t + 1)) * K + r₁))) +
              f ((j₀ + 1 + d) * K + r₂) - f ((j₀ + 1) * K + r₁) := by
          dsimp only [g]; rw [Finset.sum_sub_distrib,
            Finset.sum_range_succ (fun t ↦ f ((j₀ + 1 + t) * K + r₂)) d,
            Finset.sum_range_succ' (fun t ↦ f ((j₀ + 1 + t) * K + r₁)) d,
            add_zero, Finset.sum_sub_distrib]; ring
        rw [htele2]
        have hmid : 0 ≤ ∑ t ∈ Finset.range d,
            (f ((j₀ + 1 + t) * K + r₂) - f ((j₀ + 1 + (t + 1)) * K + r₁)) :=
          Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr
            (binomial_real_singleton_anti_of_ge (by nlinarith) (by nlinarith))
        linarith [measureReal_nonneg (μ := Bin(m, q)) (s := {(j₀ + 1 + d) * K + r₂}),
          binomial_real_singleton_le_mode m hq1 ((j₀ + 1) * K + r₁)]
  rw [hdiff, abs_le]; constructor <;> linarith

private lemma sum_range_binomial_real_mod (m : ℕ) (q : unitInterval) {K : ℕ} (hK : 0 < K) :
    ∑ r ∈ Finset.range K, Bin(m, q).real {k : ℕ | k % K = r} = 1 := by
  have hcongr : ∀ r ∈ Finset.range K, Bin(m, q).real {k : ℕ | k % K = r} =
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ k % K = r), Bin(m, q).real {k} := fun r _ ↦ by
    rw [binomial_real_eq_inter_range,
      show ({k : ℕ | k % K = r} ∩ (Finset.range (m + 1) : Set ℕ)) =
        (((Finset.range (m + 1)).filter fun k ↦ k % K = r) : Set ℕ) by ext k; simp [and_comm],
      ← sum_measureReal_singleton]
  rw [Finset.sum_congr rfl hcongr,
    Finset.sum_fiberwise_of_maps_to (fun k _ ↦ Finset.mem_range.mpr (Nat.mod_lt k hK)),
    sum_range_binomial_real_singleton]

private lemma add_mod_eq_iff {K c r k : ℕ} (hr : r < K) :
    (c + k) % K = r ↔ k % K = (r + K - c % K) % K := by
  have hc_lt : c % K < K := Nat.mod_lt c (Nat.zero_lt_of_lt hr)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 := congrArg (fun x ↦ (x + (K - c % K)) % K) ((Nat.add_mod c k K).symm.trans h)
    rwa [Nat.mod_add_mod, show c % K + k % K + (K - c % K) = K + k % K by omega,
      show r + (K - c % K) = r + K - c % K by omega, Nat.add_mod_left, Nat.mod_mod] at h2
  · rw [Nat.add_mod, h, Nat.add_mod_mod, show c % K + (r + K - c % K) = r + K by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private lemma binomial_real_add_mod_bounds {m : ℕ} (hm : 1 ≤ m) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) {K : ℕ} (hK : 1 ≤ K)
    (hsd : 16 * (K : ℝ) ≤ Real.sqrt ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))))
    (c : ℕ) {r : ℕ} (hr : r < K) :
    1 / (2 * (K : ℝ)) ≤ Bin(m, q).real {k : ℕ | (c + k) % K = r} ∧
      Bin(m, q).real {k : ℕ | (c + k) % K = r} ≤ 3 / (2 * (K : ℝ)) := by
  have hKpos : 0 < K := hK
  have _ : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  set r' : ℕ := (r + K - c % K) % K
  have hr' : r' < K := Nat.mod_lt _ hKpos
  rw [show {k : ℕ | (c + k) % K = r} = {k : ℕ | k % K = r'} by ext k; exact add_mod_eq_iff hr]
  set x₀ : ℕ := ⌊((m : ℝ) + 1) * (q : ℝ)⌋₊
  have hmode_le : 2 * Bin(m, q).real {x₀} ≤ 1 / (2 * (K : ℝ)) := by
    have := binomial_real_singleton_le_div_sqrt hm hq0 hq1 x₀
    have : 0 < Real.sqrt ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := lt_of_lt_of_le (by positivity) hsd
    calc 2 * Bin(m, q).real {x₀}
        ≤ 2 * (4 / Real.sqrt ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) := by gcongr
      _ = 8 / Real.sqrt ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by ring
      _ ≤ 8 / (16 * (K : ℝ)) := by gcongr
      _ = 1 / (2 * (K : ℝ)) := by field_simp; ring
  have habs_pair : ∀ s < K,
      |Bin(m, q).real {k : ℕ | k % K = r'} - Bin(m, q).real {k : ℕ | k % K = s}| ≤
        2 * Bin(m, q).real {x₀} := fun s hs ↦ by
    rcases le_total s r' with h | h
    · exact sum_mod_diff_le_two_mul_mode m hq1 h hr'
    · rw [abs_sub_comm]; exact sum_mod_diff_le_two_mul_mode m hq1 h hs
  have habs2 : |(K : ℝ) * Bin(m, q).real {k : ℕ | k % K = r'} - 1| ≤ 1 / 2 := by
    have hrew : (K : ℝ) * Bin(m, q).real {k : ℕ | k % K = r'} - 1 =
        ∑ s ∈ Finset.range K,
          (Bin(m, q).real {k : ℕ | k % K = r'} - Bin(m, q).real {k : ℕ | k % K = s}) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        sum_range_binomial_real_mod m q hKpos]
    calc |(K : ℝ) * Bin(m, q).real {k : ℕ | k % K = r'} - 1|
        ≤ ∑ s ∈ Finset.range K,
            |Bin(m, q).real {k : ℕ | k % K = r'} - Bin(m, q).real {k : ℕ | k % K = s}| := by
          rw [hrew]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range K, (2 * Bin(m, q).real {x₀}) :=
          Finset.sum_le_sum fun s hs ↦ habs_pair s (Finset.mem_range.mp hs)
      _ = (K : ℝ) * (2 * Bin(m, q).real {x₀}) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (1 / (2 * (K : ℝ))) := by gcongr
      _ = 1 / 2 := by field_simp
  rw [abs_le] at habs2
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by linarith),
    (le_div_iff₀ (by positivity)).mpr (by linarith)⟩

end BinomialResidue

/-! ### 2. Independent multiset collision bound modulo `2 * L` -/

section MultisetCollision

private def bucketOf {L : ℕ} (y : Fin (2 * L)) : Fin L := ⟨y.1 / 2, by omega⟩

private def bitOf {L : ℕ} (y : Fin (2 * L)) : Bool := decide (y.1 % 2 = 0)

private def ofBucketBit {L : ℕ} (b : Fin L) (bit : Bool) : Fin (2 * L) :=
  if bit then ⟨2 * b.1, by omega⟩ else ⟨2 * b.1 + 1, by omega⟩

private lemma bucketOf_ofBucketBit {L : ℕ} (b : Fin L) (bit : Bool) :
    bucketOf (ofBucketBit b bit) = b := by
  ext; cases bit <;> (simp only [bucketOf, ofBucketBit, Bool.false_eq_true, ↓reduceIte]; omega)

private lemma bitOf_ofBucketBit {L : ℕ} (b : Fin L) (bit : Bool) :
    bitOf (ofBucketBit b bit) = bit := by cases bit <;> simp [bitOf, ofBucketBit]

private lemma ofBucketBit_bucketOf_bitOf {L : ℕ} (y : Fin (2 * L)) :
    ofBucketBit (bucketOf y) (bitOf y) = y := by
  ext; by_cases h : y.1 % 2 = 0 <;>
    (simp only [bucketOf, bitOf, ofBucketBit, h, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true]; omega)

private lemma val_eq_two_mul_iff {L : ℕ} (y : Fin (2 * L)) (b : Fin L) :
    y.1 = 2 * b.1 ↔ bucketOf y = b ∧ bitOf y = true := by
  refine ⟨fun hy ↦ ⟨by ext; simp [bucketOf, hy], by simp [bitOf, hy]⟩, ?_⟩
  rintro ⟨rfl, hbit⟩
  simpa [ofBucketBit, hbit] using congrArg Fin.val (ofBucketBit_bucketOf_bitOf y).symm

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      linarith [Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f),
        Finset.sum_nonneg (s := t a ∩ s'.biUnion t) fun x _ ↦ hf x]

private lemma sum_pi_missing_bucket_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ℕ} (hL : 1 ≤ L) (ν : ι → Measure (Fin (2 * L))) [∀ i, IsProbabilityMeasure (ν i)]
    (hlo : ∀ (i : ι) (y : Fin (2 * L)), 1 / (4 * (L : ℝ)) ≤ (ν i).real {y}) :
    ∑ η ∈ Finset.univ.filter (fun η : ι → Fin (2 * L) ↦
        ¬ Function.Surjective (fun i ↦ bucketOf (η i))),
      ∏ i : ι, (ν i).real {η i} ≤
        (L : ℝ) * Real.exp (-(Fintype.card ι : ℝ) / (2 * (L : ℝ))) := by
  have _ : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let Miss (b : Fin L) : Finset (ι → Fin (2 * L)) :=
    Finset.univ.filter fun η ↦ ∀ i : ι, bucketOf (η i) ≠ b
  have hsub : Finset.univ.filter (fun η : ι → Fin (2 * L) ↦
      ¬ Function.Surjective (fun i ↦ bucketOf (η i))) ⊆ Finset.univ.biUnion Miss := by
    intro η hη; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη
    rw [Function.Surjective] at hη; push Not at hη; obtain ⟨b, hb⟩ := hη
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ η, hb⟩⟩
  have hnn : ∀ η : ι → Fin (2 * L), 0 ≤ ∏ i : ι, (ν i).real {η i} :=
    fun _ ↦ Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
  refine ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hnn _).trans
    (sum_biUnion_le_of_nonneg _ _ hnn)).trans ?_
  calc ∑ b : Fin L, ∑ η ∈ Miss b, ∏ i : ι, (ν i).real {η i}
      ≤ ∑ _ : Fin L, Real.exp (-(Fintype.card ι : ℝ) / (2 * (L : ℝ))) := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        have hf : Miss b = Fintype.piFinset
            (fun _ : ι ↦ Finset.univ.filter fun y : Fin (2 * L) ↦ bucketOf y ≠ b) := by
          ext η; simp [Miss, Fintype.mem_piFinset]
        rw [hf, (Finset.prod_univ_sum _ fun i y ↦ (ν i).real {y}).symm]
        have hfactor : ∀ i : ι,
            ∑ y ∈ Finset.univ.filter (fun y : Fin (2 * L) ↦ bucketOf y ≠ b), (ν i).real {y} ≤
              Real.exp (-1 / (2 * (L : ℝ))) := fun i ↦ by
          have htot : ∑ y : Fin (2 * L), (ν i).real {y} = 1 := by
            rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
          have hcomp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * L)))
            (fun y ↦ bucketOf y ≠ b) (fun y ↦ (ν i).real {y})
          have heq_b : Finset.univ.filter (fun y : Fin (2 * L) ↦ ¬ bucketOf y ≠ b) =
              {ofBucketBit b true, ofBucketBit b false} := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Classical.not_not,
              Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hy ↦ by rw [← ofBucketBit_bucketOf_bitOf y, hy]; cases bitOf y <;> simp,
              by rintro (rfl | rfl) <;> exact bucketOf_ofBucketBit b _⟩
          have hpair : 1 / (2 * (L : ℝ)) ≤
              ∑ y ∈ Finset.univ.filter (fun y : Fin (2 * L) ↦ ¬ bucketOf y ≠ b),
                (ν i).real {y} := by
            rw [heq_b, Finset.sum_pair fun h ↦ by
              have := congrArg bitOf h; simp [bitOf_ofBucketBit] at this]
            linarith [hlo i (ofBucketBit b true), hlo i (ofBucketBit b false),
              show 1 / (4 * (L : ℝ)) + 1 / (4 * (L : ℝ)) = 1 / (2 * (L : ℝ)) by ring]
          linarith [Real.add_one_le_exp (-1 / (2 * (L : ℝ))),
            show -1 / (2 * (L : ℝ)) + 1 = 1 - 1 / (2 * (L : ℝ)) by ring]
        calc ∏ i : ι, ∑ y ∈ Finset.univ.filter (fun y : Fin (2 * L) ↦ bucketOf y ≠ b),
                (ν i).real {y}
            ≤ ∏ _ : ι, Real.exp (-1 / (2 * (L : ℝ))) := by gcongr with i; exact hfactor i
          _ = Real.exp (-(Fintype.card ι : ℝ) / (2 * (L : ℝ))) := by
              rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]; congr 1; ring
    _ = (L : ℝ) * Real.exp (-(Fintype.card ι : ℝ) / (2 * (L : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_surjective_bits_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ℕ} (ν : ι → Measure (Fin (2 * L)))
    (hlo : ∀ (i : ι) (y : Fin (2 * L)), 1 / (4 * (L : ℝ)) ≤ (ν i).real {y})
    (hhi : ∀ (i : ι) (y : Fin (2 * L)), (ν i).real {y} ≤ 3 / (4 * (L : ℝ)))
    {β : ι → Fin L} (hβ : Function.Surjective β) (t : Fin L → ℕ) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : ι → Bool ↦
        ∀ b : Fin L, #(Finset.univ.filter fun i : ι ↦ β i = b ∧ ξ i = true) = t b),
      ∏ i : ι, (ν i).real {ofBucketBit (β i) (ξ i)} ≤
        (3 / 4 : ℝ) ^ L *
          ∏ i : ι, ((ν i).real {ofBucketBit (β i) true} +
            (ν i).real {ofBucketBit (β i) false}) := by
  let w : ι → Fin L → ℝ := fun i b ↦
    (ν i).real {ofBucketBit b true} + (ν i).real {ofBucketBit b false}
  have hw_nn : ∀ i b, 0 ≤ w i b := fun _ _ ↦ add_nonneg measureReal_nonneg measureReal_nonneg
  have hbit_le : ∀ (i : ι) (b : Fin L) (bit : Bool),
      (ν i).real {ofBucketBit b bit} ≤ (3 / 4 : ℝ) * w i b := fun i b bit ↦ by
    have h1 := hlo i (ofBucketBit b true); have h2 := hhi i (ofBucketBit b true)
    have h3 := hlo i (ofBucketBit b false); have h4 := hhi i (ofBucketBit b false)
    have hrat : 3 / (4 * (L : ℝ)) = 3 * (1 / (4 * (L : ℝ))) := by ring
    rw [hrat] at h2 h4; cases bit <;> dsimp only [w] <;> linarith
  let g : Fin L → ι := Function.surjInv hβ
  have hg_right : ∀ b : Fin L, β (g b) = b := Function.surjInv_eq hβ
  have hg_inj : Function.Injective g := Function.injective_surjInv hβ
  let S : Finset ι := Finset.univ.image g; let Sc : Finset ι := Finset.univ \ S
  have hdisj : Disjoint S Sc := disjoint_sdiff_self_right
  have hunion : S ∪ Sc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
  let mkSigma : (Sc → Bool) → (Fin L → Bool) → (ι → Bool) := fun τ ρ i ↦
    if hi : i ∈ Sc then τ ⟨i, hi⟩ else ρ (β i)
  have hmk_g : ∀ τ ρ (b : Fin L), mkSigma τ ρ (g b) = ρ b := fun τ ρ b ↦ by
    have hgb : g b ∉ Sc := by simp [Sc, S]
    simp [mkSigma, hgb, hg_right b]
  have hmk_Sc : ∀ τ ρ (x : Sc), mkSigma τ ρ x.1 = τ x := fun τ ρ x ↦ by simp [mkSigma, x.2]
  let equivBits : ((Sc → Bool) × (Fin L → Bool)) ≃ (ι → Bool) :=
    { toFun := fun p ↦ mkSigma p.1 p.2, invFun := fun ξ ↦ (fun x ↦ ξ x.1, fun b ↦ ξ (g b))
      left_inv := fun ⟨τ, ρ⟩ ↦ Prod.ext (funext (hmk_Sc τ ρ)) (funext (hmk_g τ ρ))
      right_inv := fun ξ ↦ by
        funext i; by_cases hi : i ∈ Sc
        · simp [mkSigma, hi]
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp
            ((Finset.mem_union.mp (hunion ▸ Finset.mem_univ i)).resolve_right hi)
          simp [mkSigma, hi, hg_right b] }
  have hsplit : ∑ ξ ∈ Finset.univ.filter (fun ξ : ι → Bool ↦
        ∀ b : Fin L, #(Finset.univ.filter fun i : ι ↦ β i = b ∧ ξ i = true) = t b),
      ∏ i : ι, (ν i).real {ofBucketBit (β i) (ξ i)} =
      ∑ τ : Sc → Bool, (∏ x : Sc, (ν x.1).real {ofBucketBit (β x.1) (τ x)}) *
        ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin L → Bool ↦ ∀ b : Fin L,
            #(Sc.filter fun i : ι ↦
                β i = b ∧ (if hi : i ∈ Sc then τ ⟨i, hi⟩ else false) = true) +
              (if ρ b = true then 1 else 0) = t b),
          ∏ b : Fin L, (ν (g b)).real {ofBucketBit b (ρ b)} := by
    have hcount : ∀ (τ : Sc → Bool) (ρ : Fin L → Bool) (b : Fin L),
        #(Finset.univ.filter fun i : ι ↦ β i = b ∧ mkSigma τ ρ i = true) =
          #(Sc.filter fun i : ι ↦ β i = b ∧ (if hi : i ∈ Sc then τ ⟨i, hi⟩ else false) = true) +
            (if ρ b = true then 1 else 0) := fun τ ρ b ↦ by
      rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj), add_comm]; congr 1
      · exact congrArg Finset.card (Finset.filter_congr fun i hi ↦ by simp [mkSigma, hi])
      · have hS_eq : S.filter (fun i : ι ↦ β i = b ∧ mkSigma τ ρ i = true) =
            if ρ b = true then {g b} else ∅ := by
          ext i; simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨?_, fun hi ↦ ?_⟩
          · rintro ⟨⟨b', rfl⟩, hb', htrue⟩
            rw [hg_right b'] at hb'; subst hb'; rw [hmk_g] at htrue; simp [htrue]
          · split_ifs at hi with hρ
            · rw [Finset.mem_singleton] at hi; subst hi
              exact ⟨⟨b, rfl⟩, hg_right b, by rw [hmk_g, hρ]⟩
            · exact (Finset.notMem_empty i hi).elim
        rw [hS_eq]; split_ifs <;> simp
    have hprod_split : ∀ (τ : Sc → Bool) (ρ : Fin L → Bool),
        ∏ i : ι, (ν i).real {ofBucketBit (β i) (mkSigma τ ρ i)} =
          (∏ x : Sc, (ν x.1).real {ofBucketBit (β x.1) (τ x)}) *
            ∏ b : Fin L, (ν (g b)).real {ofBucketBit b (ρ b)} := fun τ ρ ↦ by
      rw [← hunion, Finset.prod_union hdisj, mul_comm]; congr 1
      · rw [← Finset.prod_coe_sort Sc]; exact Finset.prod_congr rfl fun x _ ↦ by rw [hmk_Sc]
      · rw [Finset.prod_image (fun _ _ _ _ h ↦ hg_inj h)]
        exact Finset.prod_congr rfl fun b _ ↦ by rw [hg_right b, hmk_g]
    rw [Finset.sum_filter, ← equivBits.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    change (if ∀ b : Fin L, #(Finset.univ.filter fun i : ι ↦
        β i = b ∧ mkSigma τ ρ i = true) = t b then
        ∏ i : ι, (ν i).real {ofBucketBit (β i) (mkSigma τ ρ i)} else 0) = _
    simp_rw [hcount τ ρ, hprod_split τ ρ]
  rw [hsplit]
  have hinner : ∀ τ : Sc → Bool,
      ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin L → Bool ↦ ∀ b : Fin L,
          #(Sc.filter fun i : ι ↦
              β i = b ∧ (if hi : i ∈ Sc then τ ⟨i, hi⟩ else false) = true) +
            (if ρ b = true then 1 else 0) = t b),
        ∏ b : Fin L, (ν (g b)).real {ofBucketBit b (ρ b)} ≤
      (3 / 4 : ℝ) ^ L * ∏ b : Fin L, w (g b) b := fun τ ↦ by
    let base (b : Fin L) : ℕ :=
      #(Sc.filter fun i : ι ↦ β i = b ∧ (if hi : i ∈ Sc then τ ⟨i, hi⟩ else false) = true)
    let R (b : Fin L) : Finset Bool :=
      Finset.univ.filter fun bit : Bool ↦ base b + (if bit = true then 1 else 0) = t b
    have hfilt_eq : Finset.univ.filter (fun ρ : Fin L → Bool ↦ ∀ b : Fin L,
        base b + (if ρ b = true then 1 else 0) = t b) = Fintype.piFinset R := by
      ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, R]
    change ∑ ρ ∈ Finset.univ.filter (fun ρ : Fin L → Bool ↦ ∀ b : Fin L,
        base b + (if ρ b = true then 1 else 0) = t b), _ ≤ _
    rw [hfilt_eq, (Finset.prod_univ_sum R fun b bit ↦ (ν (g b)).real {ofBucketBit b bit}).symm]
    have hR_le : ∀ b : Fin L,
        ∑ bit ∈ R b, (ν (g b)).real {ofBucketBit b bit} ≤ (3 / 4 : ℝ) * w (g b) b := fun b ↦ by
      have hsubR : R b ⊆ if base b + 1 = t b then {true}
          else if base b = t b then {false} else ∅ := by
        intro bit hbit; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hbit
        split_ifs <;> cases bit <;> simp_all
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsubR fun _ _ _ ↦ measureReal_nonneg).trans ?_
      split_ifs
      · simp only [Finset.sum_singleton]; exact hbit_le (g b) b true
      · simp only [Finset.sum_singleton]; exact hbit_le (g b) b false
      · simp only [Finset.sum_empty]; exact mul_nonneg (by positivity) (hw_nn _ _)
    calc ∏ b : Fin L, ∑ bit ∈ R b, (ν (g b)).real {ofBucketBit b bit}
        ≤ ∏ b : Fin L, ((3 / 4 : ℝ) * w (g b) b) := by gcongr with b; exact hR_le b
      _ = (3 / 4 : ℝ) ^ L * ∏ b : Fin L, w (g b) b := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (hinner τ)
    (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)).trans ?_
  rw [← Finset.sum_mul, mul_comm,
    (Fintype.prod_sum fun (x : Sc) (bit : Bool) ↦ (ν x.1).real {ofBucketBit (β x.1) bit}).symm]
  have hSc_eq : (∏ x : Sc, ∑ bit : Bool, (ν x.1).real {ofBucketBit (β x.1) bit}) =
      ∏ x : Sc, w x.1 (β x.1) := Finset.prod_congr rfl fun x _ ↦ Fintype.sum_bool _
  rw [hSc_eq, mul_assoc]; refine le_of_eq (congrArg _ ?_)
  rw [← hunion, Finset.prod_union hdisj]; congr 1
  · rw [Finset.prod_image (fun _ _ _ _ h ↦ hg_inj h)]
    exact Finset.prod_congr rfl fun b _ ↦ by rw [hg_right b]
  · exact Finset.prod_coe_sort Sc fun i ↦ w i (β i)

private lemma sum_pi_surjective_parity_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ℕ} (ν : ι → Measure (Fin (2 * L))) [∀ i, IsProbabilityMeasure (ν i)]
    (hlo : ∀ (i : ι) (y : Fin (2 * L)), 1 / (4 * (L : ℝ)) ≤ (ν i).real {y})
    (hhi : ∀ (i : ι) (y : Fin (2 * L)), (ν i).real {y} ≤ 3 / (4 * (L : ℝ)))
    (t : Fin L → ℕ) :
    ∑ η ∈ Finset.univ.filter (fun η : ι → Fin (2 * L) ↦
        Function.Surjective (fun i ↦ bucketOf (η i)) ∧
          ∀ b : Fin L, #(Finset.univ.filter fun i : ι ↦ (η i).1 = 2 * b.1) = t b),
      ∏ i : ι, (ν i).real {η i} ≤ (3 / 4 : ℝ) ^ L := by
  let w : ι → Fin L → ℝ := fun i b ↦
    (ν i).real {ofBucketBit b true} + (ν i).real {ofBucketBit b false}
  let equivAll : ((ι → Fin L) × (ι → Bool)) ≃ (ι → Fin (2 * L)) :=
    { toFun := fun p i ↦ ofBucketBit (p.1 i) (p.2 i)
      invFun := fun η ↦ (fun i ↦ bucketOf (η i), fun i ↦ bitOf (η i))
      left_inv := fun ⟨β, ξ⟩ ↦ Prod.ext (funext fun i ↦ bucketOf_ofBucketBit (β i) (ξ i))
        (funext fun i ↦ bitOf_ofBucketBit (β i) (ξ i))
      right_inv := fun η ↦ funext fun i ↦ ofBucketBit_bucketOf_bitOf (η i) }
  have hrewrite : ∑ η ∈ Finset.univ.filter (fun η : ι → Fin (2 * L) ↦
        Function.Surjective (fun i ↦ bucketOf (η i)) ∧
          ∀ b : Fin L, #(Finset.univ.filter fun i : ι ↦ (η i).1 = 2 * b.1) = t b),
      ∏ i : ι, (ν i).real {η i} =
      ∑ β ∈ Finset.univ.filter (Function.Surjective : (ι → Fin L) → Prop),
        ∑ ξ ∈ Finset.univ.filter (fun ξ : ι → Bool ↦
            ∀ b : Fin L, #(Finset.univ.filter fun i : ι ↦ β i = b ∧ ξ i = true) = t b),
          ∏ i : ι, (ν i).real {ofBucketBit (β i) (ξ i)} := by
    rw [Finset.sum_filter, ← equivAll.sum_comp, Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hβ : Function.Surjective β
    · simp only [hβ, ↓reduceIte, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      have hbuck : (fun i ↦ bucketOf (equivAll (β, ξ) i)) = β :=
        funext fun i ↦ bucketOf_ofBucketBit (β i) (ξ i)
      have hcond : (∀ b : Fin L, #(Finset.univ.filter fun i : ι ↦
            (equivAll (β, ξ) i).1 = 2 * b.1) = t b) ↔
          (∀ b : Fin L, #(Finset.univ.filter fun i : ι ↦ β i = b ∧ ξ i = true) = t b) :=
        forall_congr' fun b ↦ by
          rw [Finset.filter_congr fun i _ ↦ by
            change (ofBucketBit (β i) (ξ i)).1 = 2 * b.1 ↔ _
            rw [val_eq_two_mul_iff, bucketOf_ofBucketBit, bitOf_ofBucketBit]]
      change (if Function.Surjective (fun i ↦ bucketOf (equivAll (β, ξ) i)) ∧ _ then _ else 0) = _
      simp only [hbuck, hcond, hβ, true_and]; rfl
    · simp only [hβ, ↓reduceIte]; refine Finset.sum_eq_zero fun ξ _ ↦ ?_
      have hbuck : (fun i ↦ bucketOf (equivAll (β, ξ) i)) = β :=
        funext fun i ↦ bucketOf_ofBucketBit (β i) (ξ i)
      change (if Function.Surjective (fun i ↦ bucketOf (equivAll (β, ξ) i)) ∧ _ then _ else 0) = 0
      simp only [hbuck, hβ, false_and, ↓reduceIte]
  rw [hrewrite]
  have hw_sum : ∀ i : ι, ∑ b : Fin L, w i b = 1 := fun i ↦ by
    rw [← show ∑ y : Fin (2 * L), (ν i).real {y} = 1 by
      rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ],
      (Finset.sum_fiberwise_of_maps_to (g := bucketOf) (fun _ _ ↦ Finset.mem_univ _) _).symm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have heq_b : Finset.univ.filter (fun y : Fin (2 * L) ↦ bucketOf y = b) =
        {ofBucketBit b true, ofBucketBit b false} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun hy ↦ by rw [← ofBucketBit_bucketOf_bitOf y, hy]; cases bitOf y <;> simp,
        by rintro (rfl | rfl) <;> exact bucketOf_ofBucketBit b _⟩
    rw [heq_b, Finset.sum_pair fun h ↦ by
      have := congrArg bitOf h; simp [bitOf_ofBucketBit] at this]
  refine ((Finset.sum_le_sum fun β hβ ↦
    sum_surjective_bits_le ν hlo hhi (Finset.mem_filter.mp hβ).2 t).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦
        add_nonneg measureReal_nonneg measureReal_nonneg))).trans_eq ?_
  rw [← Finset.mul_sum]
  change (3 / 4 : ℝ) ^ L * ∑ β : ι → Fin L, ∏ i : ι, w i (β i) = (3 / 4 : ℝ) ^ L
  rw [← Fintype.prod_sum w]; simp [hw_sum]

private lemma measureReal_multiset_map_add_eq_le {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ι → Ω → ℕ} {m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) {q : unitInterval}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hsd : 32 * (L : ℝ) ≤ Real.sqrt ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))))
    (hmeas : ∀ i : ι, Measurable (X i)) (hindep : iIndepFun X μ)
    (hlaw : ∀ i : ι, HasLaw (X i) Bin(m, q) μ) (c : ι → ℕ) (M : Multiset ℕ) :
    μ.real {ω : Ω | (Finset.univ.val.map fun i : ι ↦ c i + X i ω) = M} ≤
      (3 / 4 : ℝ) ^ L + (L : ℝ) * Real.exp (-(Fintype.card ι : ℝ) / (2 * (L : ℝ))) := by
  classical
  have h2L : 1 ≤ 2 * L := by omega
  let modFn : ι → ℕ → Fin (2 * L) := fun i k ↦ ⟨(c i + k) % (2 * L), Nat.mod_lt _ (by omega)⟩
  let Y : ι → Ω → Fin (2 * L) := fun i ω ↦ modFn i (X i ω)
  have hY_meas : ∀ i : ι, Measurable (Y i) := fun i ↦
    (measurable_of_countable (modFn i)).comp (hmeas i)
  let ν : ι → Measure (Fin (2 * L)) := fun i ↦ μ.map (Y i)
  have _ : ∀ i : ι, IsProbabilityMeasure (ν i) := fun i ↦
    ⟨by rw [Measure.map_apply (hY_meas i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hpi_law : HasLaw (fun ω i ↦ Y i ω) (Measure.pi ν) μ :=
    (hindep.comp modFn fun i ↦ measurable_of_countable (modFn i)).hasLaw_pi fun i ↦
      { aemeasurable := (hY_meas i).aemeasurable, map_eq := rfl }
  have hν_eq : ∀ (i : ι) (y : Fin (2 * L)),
      (ν i).real {y} = Bin(m, q).real {k : ℕ | (c i + k) % (2 * L) = y.1} := fun i y ↦ by
    have hpre : Y i ⁻¹' ({y} : Set (Fin (2 * L))) =
        X i ⁻¹' {k : ℕ | (c i + k) % (2 * L) = y.1} := by ext ω; simp [Y, modFn, Fin.ext_iff]
    rw [measureReal_def, Measure.map_apply (hY_meas i) (MeasurableSet.singleton y), hpre,
      ← Measure.map_apply (hmeas i) MeasurableSet.of_discrete, (hlaw i).map_eq, ← measureReal_def]
  have hsd' : 16 * ((2 * L : ℕ) : ℝ) ≤ Real.sqrt ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
    push_cast; linarith
  have hden : (2 * ((2 * L : ℕ) : ℝ)) = 4 * (L : ℝ) := by push_cast; ring
  have hlo : ∀ (i : ι) (y : Fin (2 * L)), 1 / (4 * (L : ℝ)) ≤ (ν i).real {y} := fun i y ↦ by
    rw [hν_eq]; have hb := (binomial_real_add_mod_bounds hm hq0 hq1 h2L hsd' (c i) y.2).1
    rwa [hden] at hb
  have hhi : ∀ (i : ι) (y : Fin (2 * L)), (ν i).real {y} ≤ 3 / (4 * (L : ℝ)) := fun i y ↦ by
    rw [hν_eq]; have hb := (binomial_real_add_mod_bounds hm hq0 hq1 h2L hsd' (c i) y.2).2
    rwa [hden] at hb
  let t : Fin L → ℕ := fun b ↦ M.countP (fun d ↦ d % (2 * L) = 2 * b.1)
  let Good : Finset (ι → Fin (2 * L)) := Finset.univ.filter fun η ↦
    ∀ b : Fin L, #(Finset.univ.filter fun i : ι ↦ (η i).1 = 2 * b.1) = t b
  have hsub_ev : {ω : Ω | (Finset.univ.val.map fun i : ι ↦ c i + X i ω) = M} ⊆
      (fun ω i ↦ Y i ω) ⁻¹' (Good : Set (ι → Fin (2 * L))) := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω
    simp only [Set.mem_preimage, Finset.mem_coe, Good, Finset.mem_filter, Finset.mem_univ,
      true_and]; intro b; dsimp only [t]
    rw [← hω, Multiset.countP_map]
    exact congrArg Finset.card (show (Finset.univ.filter fun i : ι ↦ (Y i ω).1 = 2 * b.1) =
      ⟨Multiset.filter _ Finset.univ.val, Finset.univ.nodup.filter _⟩ by ext x; simp [Y, modFn])
  calc μ.real {ω : Ω | (Finset.univ.val.map fun i : ι ↦ c i + X i ω) = M}
      ≤ μ.real ((fun ω i ↦ Y i ω) ⁻¹' (Good : Set (ι → Fin (2 * L)))) :=
        measureReal_mono hsub_ev (measure_ne_top _ _)
    _ = (Measure.pi ν).real (Good : Set (ι → Fin (2 * L))) := by
        rw [measureReal_def, ← Measure.map_apply (measurable_pi_iff.mpr hY_meas)
          MeasurableSet.of_discrete, hpi_law.map_eq, ← measureReal_def]
    _ = ∑ η ∈ Good, ∏ i : ι, (ν i).real {η i} := by
        rw [← sum_measureReal_singleton]; exact Finset.sum_congr rfl fun η _ ↦ by
          simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    _ ≤ (3 / 4 : ℝ) ^ L + (L : ℝ) * Real.exp (-(Fintype.card ι : ℝ) / (2 * (L : ℝ))) := by
        rw [← Finset.sum_filter_add_sum_filter_not Good
          (fun η ↦ Function.Surjective (fun i ↦ bucketOf (η i)))]
        have hsub1 : Good.filter (fun η ↦ Function.Surjective (fun i ↦ bucketOf (η i))) ⊆
            Finset.univ.filter (fun η : ι → Fin (2 * L) ↦
              Function.Surjective (fun i ↦ bucketOf (η i)) ∧
                ∀ b : Fin L, #(Finset.univ.filter fun i : ι ↦ (η i).1 = 2 * b.1) = t b) := by
          intro η hη; dsimp only [Good] at hη
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢
          exact ⟨hη.2, hη.1⟩
        have hsub2 : Good.filter (fun η ↦ ¬ Function.Surjective (fun i ↦ bucketOf (η i))) ⊆
            Finset.univ.filter (fun η : ι → Fin (2 * L) ↦
              ¬ Function.Surjective (fun i ↦ bucketOf (η i))) := by
          intro η hη; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢
          exact hη.2
        have hnn : ∀ η : ι → Fin (2 * L), 0 ≤ ∏ i : ι, (ν i).real {η i} :=
          fun _ ↦ Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
        linarith [(Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ hnn _).trans
            (sum_pi_surjective_parity_le ν hlo hhi t),
          (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ hnn _).trans
            (sum_pi_missing_bucket_le hL ν hlo)]

end MultisetCollision

/-! ### 3. Finite-vertex pair collision and union bounds in `G(V, p)` -/

/-- Classical decidability of adjacency on `SimpleGraph V`. -/
noncomputable local instance instDecidableRelCanonicalLabeling {V : Type*}
    (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel G.Adj

section FiniteGraphBounds

private lemma measureReal_biUnion_inter_le {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset ι) (C : ι → Set Ω) (B : Set Ω) {δ : ℝ}
    (hdisj : (s : Set ι).PairwiseDisjoint C)
    (hmeasC : ∀ i ∈ s, MeasurableSet (C i)) (hB : MeasurableSet B)
    (hle : ∀ i ∈ s, μ.real (C i ∩ B) ≤ δ * μ.real (C i)) :
    μ.real ((⋃ i ∈ s, C i) ∩ B) ≤ δ * μ.real (⋃ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      have hdisj_a : Disjoint (C a) (⋃ i ∈ s', C i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_insert_self a s') (Finset.mem_insert_of_mem hi) fun heq ↦ ha (heq ▸ hi)
      have hm_u : MeasurableSet (⋃ i ∈ s', C i) :=
        s'.measurableSet_biUnion fun i hi ↦ hmeasC i (Finset.mem_insert_of_mem hi)
      rw [Finset.set_biUnion_insert, Set.union_inter_distrib_right,
        measureReal_union (hdisj_a.mono Set.inter_subset_left Set.inter_subset_left)
          (hm_u.inter hB) (measure_ne_top μ _) (measure_ne_top μ _),
        measureReal_union hdisj_a hm_u (measure_ne_top μ _) (measure_ne_top μ _)]
      linarith [hle a (Finset.mem_insert_self a s'),
        ih (hdisj.subset (Finset.subset_insert a s'))
          (fun i hi ↦ hmeasC i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi))]

private lemma adj_eq_of_compl_edgesBetween {V : Type*} {A R : Finset V}
    {G₁ G₂ : SimpleGraph V}
    (hEq : G₁.edgeSet ∩ (edgesBetween (A : Set V) (R : Set V))ᶜ =
      G₂.edgeSet ∩ (edgesBetween (A : Set V) (R : Set V))ᶜ)
    {x z : V} (hnot : ¬ ((x ∈ A ∧ z ∈ R) ∨ (z ∈ A ∧ x ∈ R))) :
    G₁.Adj x z ↔ G₂.Adj x z := by
  have he : s(x, z) ∈ (edgesBetween (A : Set V) (R : Set V))ᶜ := by
    rw [Set.mem_compl_iff, mk_mem_edgesBetween_iff]; simpa [or_comm, and_comm] using hnot
  have hiff := Set.ext_iff.mp hEq s(x, z)
  simp only [Set.mem_inter_iff, mem_edgeSet, he, and_true] at hiff; exact hiff

private lemma neighborFinset_and_degree_eq_of_notMem {V : Type*} [Fintype V]
    {A R : Finset V} {G₁ G₂ : SimpleGraph V}
    (hEq : G₁.edgeSet ∩ (edgesBetween (A : Set V) (R : Set V))ᶜ =
      G₂.edgeSet ∩ (edgesBetween (A : Set V) (R : Set V))ᶜ)
    {x : V} (hxA : x ∉ A) (hxR : x ∉ R) :
    G₁.neighborFinset x = G₂.neighborFinset x ∧ G₁.degree x = G₂.degree x := by
  have hnb : G₁.neighborFinset x = G₂.neighborFinset x := by
    ext z; simp only [mem_neighborFinset]; exact adj_eq_of_compl_edgesBetween hEq (by tauto)
  exact ⟨hnb, by rw [← G₁.card_neighborFinset_eq_degree, ← G₂.card_neighborFinset_eq_degree, hnb]⟩

private def exclFinset {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (N₁ N₂ : Finset V) :
    Finset V := (Finset.univ \ {u, v}).filter fun w ↦ w ∈ N₁ ∧ w ∉ N₂

private def restFinset {V : Type*} [Fintype V] [DecidableEq V] (u v : V) (N₁ N₂ : Finset V) :
    Finset V := (Finset.univ \ {u, v}).filter fun w ↦ w ∉ N₁ ∧ w ∉ N₂

private lemma fiber_sameDegreeNeighborhood_subset_multiset {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} {N₁ N₂ : Finset V}
    {G₀ G₁ : SimpleGraph V} (hG₀_u : G₀.neighborFinset u = N₁) (hG₀_v : G₀.neighborFinset v = N₂)
    (hG₁_eq_G₀ : G₁.edgeSet ∩
        (edgesBetween (exclFinset u v N₁ N₂ : Set V) (restFinset u v N₁ N₂ : Set V))ᶜ =
      G₀.edgeSet ∩
        (edgesBetween (exclFinset u v N₁ N₂ : Set V) (restFinset u v N₁ N₂ : Set V))ᶜ)
    (hG₁_same : G₁.SameDegreeNeighborhood u v) :
    let A := exclFinset u v N₁ N₂; let R := restFinset u v N₁ N₂
    let E₁ : Set (Sym2 V) := (edgesBetween (A : Set V) (R : Set V))ᶜ
    {G : SimpleGraph V | G.edgeSet ∩ E₁ = G₁.edgeSet ∩ E₁ ∧ G.SameDegreeNeighborhood u v} ⊆
      {G : SimpleGraph V | (Finset.univ.val.map fun w : A ↦
          #((Finset.univ \ R).filter fun z ↦ G₁.Adj w.1 z) +
            #(R.filter fun z ↦ G.Adj w.1 z)) = A.val.map fun w ↦ G₁.degree w} := by
  intro A R E₁ G ⟨hEq, hG_same⟩; rw [Set.mem_ofPred_eq]
  have hdisj_AR : Disjoint A R := Finset.disjoint_left.mpr fun _ hxA hxR ↦
    (Finset.mem_filter.mp hxR).2.1 (Finset.mem_filter.mp hxA).2.1
  have hu_not : u ∉ A ∧ u ∉ R := by simp [A, R, exclFinset, restFinset]
  have hv_not : v ∉ A ∧ v ∉ R := by simp [A, R, exclFinset, restFinset]
  have hA_sub : A ⊆ N₁ := fun _ hw ↦ (Finset.mem_filter.mp hw).2.1
  have hG₁_u : G₁.neighborFinset u = N₁ :=
    (neighborFinset_and_degree_eq_of_notMem hG₁_eq_G₀ hu_not.1 hu_not.2).1.trans hG₀_u
  have hG₁_v : G₁.neighborFinset v = N₂ :=
    (neighborFinset_and_degree_eq_of_notMem hG₁_eq_G₀ hv_not.1 hv_not.2).1.trans hG₀_v
  have hGu : G.neighborFinset u = N₁ :=
    (neighborFinset_and_degree_eq_of_notMem hEq hu_not.1 hu_not.2).1.trans hG₁_u
  have hGv : G.neighborFinset v = N₂ :=
    (neighborFinset_and_degree_eq_of_notMem hEq hv_not.1 hv_not.2).1.trans hG₁_v
  have hdeg_v : G.degreeNeighborhood v = G₁.degreeNeighborhood v := by
    rw [degreeNeighborhood_def, degreeNeighborhood_def, hGv, hG₁_v]
    exact Multiset.map_congr rfl fun y hy ↦ (neighborFinset_and_degree_eq_of_notMem hEq
      (fun h ↦ (Finset.mem_filter.mp h).2.2 hy) (fun h ↦ (Finset.mem_filter.mp h).2.2 hy)).2
  have hN₁_val : N₁.val = A.val + (N₁ \ A).val := by
    have hu' : A.disjUnion (N₁ \ A) disjoint_sdiff_self_right = N₁ := by
      rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset hA_sub]
    conv_lhs => rw [← hu']
    rw [Finset.disjUnion_val]
  have hrest_eq : ((N₁ \ A).val.map fun z ↦ G.degree z) =
      ((N₁ \ A).val.map fun z ↦ G₁.degree z) :=
    Multiset.map_congr rfl fun z hz ↦ by
      obtain ⟨hzN₁, hzA⟩ := Finset.mem_sdiff.mp hz
      exact (neighborFinset_and_degree_eq_of_notMem hEq hzA
        fun h ↦ (Finset.mem_filter.mp h).2.1 hzN₁).2
  have hA_map : (A.val.map fun w ↦ G.degree w) = (A.val.map fun w ↦ G₁.degree w) := by
    apply add_right_cancel (b := (N₁ \ A).val.map fun z ↦ G₁.degree z)
    rw [sameDegreeNeighborhood_iff] at hG_same hG₁_same
    have h1 : G.degreeNeighborhood u =
        (A.val.map fun w ↦ G.degree w) + ((N₁ \ A).val.map fun z ↦ G₁.degree z) := by
      rw [degreeNeighborhood_def, hGu, hN₁_val, Multiset.map_add, hrest_eq]
    have h2 : G₁.degreeNeighborhood u =
        (A.val.map fun w ↦ G₁.degree w) + ((N₁ \ A).val.map fun z ↦ G₁.degree z) := by
      rw [degreeNeighborhood_def, hG₁_u, hN₁_val, Multiset.map_add]
    rw [← h1, hG_same, hdeg_v, ← hG₁_same, h2]
  rw [← hA_map, Finset.univ_eq_attach]
  conv_rhs => rw [(Multiset.attach_map_val A.val).symm, Multiset.map_map]
  refine Multiset.map_congr rfl fun w _ ↦ ?_
  have hwR : w.1 ∉ R := Finset.disjoint_left.mp hdisj_AR w.2
  dsimp only [Function.comp_def]
  conv_rhs =>
    rw [← G.card_neighborFinset_eq_degree,
      show G.neighborFinset w.1 = Finset.univ.filter (fun z ↦ G.Adj w.1 z) by
        ext z; simp [mem_neighborFinset],
      ← Finset.sdiff_union_of_subset (Finset.subset_univ R), Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_sdiff_self_left)]
  exact congrArg (· + _) (congrArg Finset.card (Finset.filter_congr fun z hz ↦ by
    have hzR : z ∉ R := (Finset.mem_sdiff.mp hz).2
    exact (adj_eq_of_compl_edgesBetween hEq (by tauto)).symm))

private lemma fiber_sameDegreeNeighborhood_le {V : Type*} [Fintype V] [DecidableEq V]
    {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {u v : V} {N₁ N₂ : Finset V} {kA kR L : ℕ}
    (hkR : 1 ≤ kR) (hL : 1 ≤ L) (hkA_le : kA ≤ #(exclFinset u v N₁ N₂))
    (hkR_le : kR ≤ #(restFinset u v N₁ N₂))
    (hsd : 32 * (L : ℝ) ≤ Real.sqrt ((kR : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) {F₀ : Set (Sym2 V)}
    (hF₀ : ∃ G₀ : SimpleGraph V, G₀.neighborFinset u = N₁ ∧ G₀.neighborFinset v = N₂ ∧
      G₀.edgeSet ∩ (edgesBetween (exclFinset u v N₁ N₂ : Set V)
        (restFinset u v N₁ N₂ : Set V))ᶜ = F₀) :
    let E₁ : Set (Sym2 V) := (edgesBetween (exclFinset u v N₁ N₂ : Set V)
      (restFinset u v N₁ N₂ : Set V))ᶜ
    let Fb : Set (SimpleGraph V) := (fun G ↦ G.edgeSet ∩ E₁) ⁻¹' {F₀}
    (G(V, p)).real (Fb ∩ {G : SimpleGraph V | G.SameDegreeNeighborhood u v}) ≤
      ((3 / 4 : ℝ) ^ L + (L : ℝ) * Real.exp (-(kA : ℝ) / (2 * (L : ℝ)))) * (G(V, p)).real Fb := by
  classical
  intro E₁ Fb; let A := exclFinset u v N₁ N₂; let R := restFinset u v N₁ N₂
  let δ : ℝ := (3 / 4 : ℝ) ^ L + (L : ℝ) * Real.exp (-(kA : ℝ) / (2 * (L : ℝ)))
  have hδ_nn : 0 ≤ δ := by positivity
  by_cases hzero : G(V, p) Fb = 0
  · rw [measureReal_def, measure_mono_null Set.inter_subset_left hzero, ENNReal.toReal_zero]
    exact mul_nonneg hδ_nn measureReal_nonneg
  by_cases hexists : ∃ G₁ ∈ Fb, G₁.SameDegreeNeighborhood u v
  · obtain ⟨G₁, hG₁_Fb, hG₁_same⟩ := hexists; obtain ⟨G₀, hG₀_u, hG₀_v, hG₀_F⟩ := hF₀
    have hm_Fb : MeasurableSet Fb := (Set.toFinite Fb).measurableSet
    have hcond_mul : (G(V, p)).real (Fb ∩ {G | G.SameDegreeNeighborhood u v}) =
        (G(V, p)[|Fb]).real (Fb ∩ {G | G.SameDegreeNeighborhood u v}) * (G(V, p)).real Fb := by
      have hmul : G(V, p) (Fb ∩ {G | G.SameDegreeNeighborhood u v}) =
          (G(V, p)[|Fb]) {G | G.SameDegreeNeighborhood u v} * G(V, p) Fb := by
        rw [cond_apply hm_Fb, mul_comm, ← mul_assoc,
          ENNReal.mul_inv_cancel hzero (measure_ne_top _ _), one_mul]
      have hsame_c : (G(V, p)[|Fb]) (Fb ∩ {G | G.SameDegreeNeighborhood u v}) =
          (G(V, p)[|Fb]) {G | G.SameDegreeNeighborhood u v} := by
        rw [cond_apply hm_Fb, cond_apply hm_Fb, ← Set.inter_assoc, Set.inter_self]
      rw [measureReal_def, hmul, ENNReal.toReal_mul, ← hsame_c, ← measureReal_def,
        ← measureReal_def]
    rw [hcond_mul]; refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have hdisj_AR : Disjoint A R := Finset.disjoint_left.mpr fun _ hxA hxR ↦
      (Finset.mem_filter.mp hxR).2.1 (Finset.mem_filter.mp hxA).2.1
    let c : A → ℕ := fun w ↦ #((Finset.univ \ R).filter fun z ↦ G₁.Adj w.1 z)
    let X : A → SimpleGraph V → ℕ := fun w G ↦ #(R.filter fun z ↦ G.Adj w.1 z)
    let Mstar : Multiset ℕ := A.val.map fun w ↦ G₁.degree w
    have hsub_ev : Fb ∩ {G : SimpleGraph V | G.SameDegreeNeighborhood u v} ⊆
        {G : SimpleGraph V | (Finset.univ.val.map fun w : A ↦ c w + X w G) = Mstar} :=
      fun _ ⟨hGFb, hGsame⟩ ↦ fiber_sameDegreeNeighborhood_subset_multiset hG₀_u hG₀_v
        (hG₁_Fb.trans hG₀_F.symm) hG₁_same ⟨hGFb.trans hG₁_Fb.symm, hGsame⟩
    let μ : Measure (SimpleGraph V) := G(V, p)[|Fb]
    have _ : IsProbabilityMeasure μ := cond_isProbabilityMeasure hzero
    let Ew : A → Set (Sym2 V) := fun w ↦ edgesBetween ({w.1} : Set V) (R : Set V)
    have hdisjE : ∀ w : A, Disjoint E₁ (Ew w) := fun w ↦ Set.disjoint_left.mpr fun e heE₁ hew ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_edgesBetween_iff.mp hew
      rw [Set.mem_singleton_iff] at ha; subst ha
      exact heE₁ (mem_edgesBetween_iff.mpr ⟨w.1, w.2, b, hb, rfl⟩)
    have hdisj_pair : Pairwise (Function.onFun Disjoint Ew) := by
      intro w₁ w₂ hw; rw [Function.onFun, Set.disjoint_left]; intro e he₁ he₂
      obtain ⟨a₁, ha₁, b₁, _, rfl⟩ := mem_edgesBetween_iff.mp he₁
      obtain ⟨a₂, ha₂, b₂, hb₂, heq⟩ := mem_edgesBetween_iff.mp he₂
      rw [Set.mem_singleton_iff] at ha₁ ha₂; subst ha₁; subst ha₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hw (Subtype.ext h1)
      · exact (Finset.disjoint_left.mp hdisj_AR w₁.2 (h1 ▸ hb₂)).elim
    have hm_sing : MeasurableSet ({F₀} : Set (Set (Sym2 V))) :=
      (Set.finite_singleton F₀).measurableSet
    let cntFn : A → Set (Sym2 V) → ℕ := fun w F ↦ #(R.filter fun z ↦ s(w.1, z) ∈ F)
    have hX_eq : X = fun w G ↦ cntFn w (G.edgeSet ∩ Ew w) := funext fun w ↦ funext fun G ↦ by
      dsimp only [X, cntFn]; congr 1; ext z
      simp only [Finset.mem_filter, Set.mem_inter_iff, mem_edgeSet, and_congr_right_iff]
      exact fun hz ↦ ⟨fun h ↦ ⟨h, mem_edgesBetween_iff.mpr ⟨w.1, rfl, z, hz, rfl⟩⟩, fun h ↦ h.1⟩
    have hindep_X : iIndepFun X μ := by
      rw [hX_eq]
      exact (iIndepFun_edgeSet_inter_cond_binomialRandom p hdisjE hdisj_pair hm_sing hzero).comp
        cntFn fun _ _ _ ↦ (Set.toFinite _).measurableSet
    have hlaw_X : ∀ w : A, HasLaw (X w) Bin(#R, p) μ := fun w ↦
      hasLaw_card_fixedEndpointAdj_cond_binomialRandom p w.1
        (Finset.disjoint_left.mp hdisj_AR w.2)
        (fun z hz (he : s(w.1, z) ∈ E₁) ↦ he (mem_edgesBetween_iff.mpr ⟨w.1, w.2, z, hz, rfl⟩))
        hm_sing hzero
    have hsdR : 32 * (L : ℝ) ≤ Real.sqrt ((#R : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :=
      hsd.trans <| Real.sqrt_le_sqrt <| by
        have : (kR : ℝ) ≤ (#R : ℝ) := Nat.cast_le.mpr hkR_le
        have : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) := mul_nonneg hp0.le (by linarith)
        nlinarith
    calc μ.real (Fb ∩ {G : SimpleGraph V | G.SameDegreeNeighborhood u v})
        ≤ μ.real {G : SimpleGraph V | (Finset.univ.val.map fun w : A ↦ c w + X w G) = Mstar} :=
          measureReal_mono hsub_ev (measure_ne_top _ _)
      _ ≤ (3 / 4 : ℝ) ^ L + (L : ℝ) * Real.exp (-(Fintype.card A : ℝ) / (2 * (L : ℝ))) :=
          measureReal_multiset_map_add_eq_le (hkR.trans hkR_le) hL hp0 hp1 hsdR
            (fun _ _ _ ↦ (Set.toFinite _).measurableSet) hindep_X hlaw_X c Mstar
      _ ≤ δ := by
          dsimp only [δ]; rw [Fintype.card_coe]
          have : (kA : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr hkA_le
          have : Real.exp (-(#A : ℝ) / (2 * (L : ℝ))) ≤ Real.exp (-(kA : ℝ) / (2 * (L : ℝ))) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
          gcongr
  · rw [show Fb ∩ {G | G.SameDegreeNeighborhood u v} = ∅ by
      ext G; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨h1, h2⟩ ↦ hexists ⟨G, h1, h2⟩, measureReal_empty]
    exact mul_nonneg hδ_nn measureReal_nonneg

/-- **Quantitative finite-vertex pair collision bound**: for distinct vertices `u ≠ v` in a finite
vertex type `V`, edge probability `p ∈ (0, 1)`, and integers `kR, L ≥ 1` and `kA` below half the
expected exclusive-neighbor and non-neighbor counts with `32 * L ≤ √(kR * p * (1 - p))`, the
probability under `G(V, p)` that `u` and `v` share the same degree neighborhood is bounded by two
Chernoff lower-tail exponentials plus `(3 / 4) ^ L + L * exp (-kA / (2 * L))`. -/
theorem binomialRandom_real_sameDegreeNeighborhood_le {V : Type*} [Fintype V]
    {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {u v : V} (huv : u ≠ v)
    {kA kR L : ℕ} (hkR : 1 ≤ kR) (hL : 1 ≤ L)
    (hkA_mean : (kA : ℝ) ≤ (1 / 2) * ((p : ℝ) * (1 - (p : ℝ)) * ((Fintype.card V - 2 : ℕ) : ℝ)))
    (hkR_mean : (kR : ℝ) ≤ (1 / 2) * ((1 - (p : ℝ)) ^ 2 * ((Fintype.card V - 2 : ℕ) : ℝ)))
    (hsd : 32 * (L : ℝ) ≤ Real.sqrt ((kR : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) :
    (G(V, p)).real {G : SimpleGraph V | G.SameDegreeNeighborhood u v} ≤
      Real.exp (-((p : ℝ) * (1 - (p : ℝ)) * ((Fintype.card V - 2 : ℕ) : ℝ)) / 8) +
        Real.exp (-((1 - (p : ℝ)) ^ 2 * ((Fintype.card V - 2 : ℕ) : ℝ)) / 8) +
        (3 / 4 : ℝ) ^ L + (L : ℝ) * Real.exp (-(kA : ℝ) / (2 * (L : ℝ))) := by
  classical
  let S₀ : Finset V := Finset.univ \ {u, v}
  have hcard_S₀ : #S₀ = Fintype.card V - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair huv]
  let exclG : SimpleGraph V → Finset V := fun G ↦ S₀.filter fun w ↦ G.Adj u w ∧ ¬ G.Adj v w
  let restG : SimpleGraph V → Finset V := fun G ↦ S₀.filter fun w ↦ ¬ G.Adj u w ∧ ¬ G.Adj v w
  have hBadA : (G(V, p)).real {G : SimpleGraph V | #(exclG G) < kA} ≤
      Real.exp (-((p : ℝ) * (1 - (p : ℝ)) * ((Fintype.card V - 2 : ℕ) : ℝ)) / 8) := by
    have hlawA : HasLaw (fun G : SimpleGraph V ↦ #(exclG G)) Bin(#S₀, p * σ p) G(V, p) :=
      hasLaw_card_exclusiveNeighbor_binomialRandom p huv (S := S₀) (by simp [S₀]) (by simp [S₀])
    have hqA : ((p * σ p : unitInterval) : ℝ) = (p : ℝ) * (1 - (p : ℝ)) := by simp
    have hsubA : {G : SimpleGraph V | #(exclG G) < kA} ⊆
        {G : SimpleGraph V | (#(exclG G) : ℝ) ≤
          (1 - (1 / 2 : ℝ)) * (((p * σ p : unitInterval) : ℝ) * (#S₀ : ℝ))} := fun G hG ↦ by
      have : (#(exclG G) : ℝ) ≤ (kA : ℝ) := Nat.cast_le.mpr (Set.mem_ofPred_eq.mp hG).le
      rw [Set.mem_ofPred_eq, hqA, hcard_S₀]; linarith
    refine (measureReal_mono hsubA (measure_ne_top _ _)).trans
      ((measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hlawA (by positivity)).trans_eq ?_)
    rw [hqA, hcard_S₀]; congr 1; ring
  have hBadR : (G(V, p)).real {G : SimpleGraph V | #(restG G) < kR} ≤
      Real.exp (-((1 - (p : ℝ)) ^ 2 * ((Fintype.card V - 2 : ℕ) : ℝ)) / 8) := by
    have hWS : Disjoint ({u, v} : Finset V) S₀ := disjoint_sdiff_self_right
    have hlawR : HasLaw (fun G : SimpleGraph V ↦ #(restG G)) Bin(#S₀, (σ p) ^ 2) G(V, p) := by
      have h0 := hasLaw_card_starCylinder_binomialRandom (Q := ∅) (W := {u, v}) (S := S₀) p
        (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) hWS
      rw [Finset.card_empty, pow_zero, one_mul, Finset.card_pair huv] at h0
      convert h0 using 1; ext G; congr 1; ext w; simp [restG]
    have hqR : (((σ p) ^ 2 : unitInterval) : ℝ) = (1 - (p : ℝ)) ^ 2 := by simp
    have hsubR : {G : SimpleGraph V | #(restG G) < kR} ⊆
        {G : SimpleGraph V | (#(restG G) : ℝ) ≤
          (1 - (1 / 2 : ℝ)) * ((((σ p) ^ 2 : unitInterval) : ℝ) * (#S₀ : ℝ))} := fun G hG ↦ by
      have : (#(restG G) : ℝ) ≤ (kR : ℝ) := Nat.cast_le.mpr (Set.mem_ofPred_eq.mp hG).le
      rw [Set.mem_ofPred_eq, hqR, hcard_S₀]; linarith
    refine (measureReal_mono hsubR (measure_ne_top _ _)).trans
      ((measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hlawR (by positivity)).trans_eq ?_)
    rw [hqR, hcard_S₀]; congr 1; ring
  let δ : ℝ := (3 / 4 : ℝ) ^ L + (L : ℝ) * Real.exp (-(kA : ℝ) / (2 * (L : ℝ)))
  let Cell : Finset V × Finset V → Set (SimpleGraph V) := fun P ↦
    {G | G.neighborFinset u = P.1 ∧ G.neighborFinset v = P.2}
  let GoodCells : Finset (Finset V × Finset V) := Finset.univ.filter fun P ↦
    kA ≤ #(exclFinset u v P.1 P.2) ∧ kR ≤ #(restFinset u v P.1 P.2)
  have hCell_le : ∀ P ∈ GoodCells,
      (G(V, p)).real (Cell P ∩ {G | G.SameDegreeNeighborhood u v}) ≤
        δ * (G(V, p)).real (Cell P) := by
    rintro ⟨N₁, N₂⟩ hP
    obtain ⟨hkA_P, hkR_P⟩ := (Finset.mem_filter.mp hP).2
    let E₁ : Set (Sym2 V) :=
      (edgesBetween (exclFinset u v N₁ N₂ : Set V) (restFinset u v N₁ N₂ : Set V))ᶜ
    let projE : SimpleGraph V → Set (Sym2 V) := fun G ↦ G.edgeSet ∩ E₁
    let Im : Finset (Set (Sym2 V)) := (Set.toFinite (projE '' Cell (N₁, N₂))).toFinset
    have hCell_eq : Cell (N₁, N₂) = ⋃ F₀ ∈ Im, projE ⁻¹' {F₀} := by
      ext G; simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_preimage,
        Set.mem_singleton_iff, Im]
      exact ⟨fun hG ↦ ⟨projE G, ⟨G, hG, rfl⟩, rfl⟩, fun ⟨_, ⟨G₀, hG₀, rfl⟩, hEq⟩ ↦
        ⟨(neighborFinset_and_degree_eq_of_notMem hEq
            (by simp [exclFinset]) (by simp [restFinset])).1.trans hG₀.1,
          (neighborFinset_and_degree_eq_of_notMem hEq
            (by simp [exclFinset]) (by simp [restFinset])).1.trans hG₀.2⟩⟩
    rw [hCell_eq]
    refine measureReal_biUnion_inter_le Im (fun F₀ ↦ projE ⁻¹' {F₀})
      {G | G.SameDegreeNeighborhood u v}
      (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2))
      (fun _ _ ↦ (Set.toFinite _).measurableSet) (Set.toFinite _).measurableSet ?_
    intro F₀ hF₀_mem
    obtain ⟨G₀, hG₀_cell, hG₀_eq⟩ := (Set.Finite.mem_toFinset _).mp hF₀_mem
    exact fiber_sameDegreeNeighborhood_le hp0 hp1 hkR hL hkA_P hkR_P hsd
      ⟨G₀, hG₀_cell.1, hG₀_cell.2, hG₀_eq⟩
  have hGood_le : (G(V, p)).real
      ((⋃ P ∈ GoodCells, Cell P) ∩ {G | G.SameDegreeNeighborhood u v}) ≤ δ := by
    have hdisj_C : (GoodCells : Set (Finset V × Finset V)).PairwiseDisjoint Cell :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
    exact (measureReal_biUnion_inter_le GoodCells Cell _ hdisj_C
      (fun _ _ ↦ (Set.toFinite _).measurableSet) (Set.toFinite _).measurableSet hCell_le).trans
      ((mul_le_mul_of_nonneg_left
        ((measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
        (by positivity)).trans_eq (mul_one δ))
  have hcover : {G : SimpleGraph V | G.SameDegreeNeighborhood u v} ⊆
      {G | #(exclG G) < kA} ∪ ({G | #(restG G) < kR} ∪
        ((⋃ P ∈ GoodCells, Cell P) ∩ {G | G.SameDegreeNeighborhood u v})) := by
    intro G hG
    by_cases h1 : #(exclG G) < kA; · exact Or.inl h1
    by_cases h2 : #(restG G) < kR; · exact Or.inr (Or.inl h2)
    refine Or.inr (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨(G.neighborFinset u, G.neighborFinset v), ?_,
      rfl, rfl⟩, hG⟩)
    simp only [GoodCells, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show exclFinset u v (G.neighborFinset u) (G.neighborFinset v) = exclG G by
        ext w; simp [exclFinset, exclG, S₀, mem_neighborFinset],
      show restFinset u v (G.neighborFinset u) (G.neighborFinset v) = restG G by
        ext w; simp [restFinset, restG, S₀, mem_neighborFinset]]
    exact ⟨not_lt.mp h1, not_lt.mp h2⟩
  refine (measureReal_mono hcover (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ?_)
  have hu2 := measureReal_union_le (μ := G(V, p)) {G | #(restG G) < kR}
    ((⋃ P ∈ GoodCells, Cell P) ∩ {G | G.SameDegreeNeighborhood u v})
  dsimp only [δ] at hGood_le; linarith

/-- **Finite-vertex union bound on degree-neighborhood collisions**: under the hypotheses of
`binomialRandom_real_sameDegreeNeighborhood_le`, the probability that some pair of distinct
vertices in `G ~ G(V, p)` shares the same degree neighborhood is bounded by `|V|^2` times the
single-pair collision bound. -/
theorem binomialRandom_real_exists_sameDegreeNeighborhood_le {V : Type*} [Fintype V]
    {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {kA kR L : ℕ} (hkR : 1 ≤ kR) (hL : 1 ≤ L)
    (hkA_mean : (kA : ℝ) ≤ (1 / 2) * ((p : ℝ) * (1 - (p : ℝ)) * ((Fintype.card V - 2 : ℕ) : ℝ)))
    (hkR_mean : (kR : ℝ) ≤ (1 / 2) * ((1 - (p : ℝ)) ^ 2 * ((Fintype.card V - 2 : ℕ) : ℝ)))
    (hsd : 32 * (L : ℝ) ≤ Real.sqrt ((kR : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) :
    (G(V, p)).real {G : SimpleGraph V | ∃ u v : V, u ≠ v ∧ G.SameDegreeNeighborhood u v} ≤
      (Fintype.card V : ℝ) ^ 2 *
        (Real.exp (-((p : ℝ) * (1 - (p : ℝ)) * ((Fintype.card V - 2 : ℕ) : ℝ)) / 8) +
          Real.exp (-((1 - (p : ℝ)) ^ 2 * ((Fintype.card V - 2 : ℕ) : ℝ)) / 8) +
          (3 / 4 : ℝ) ^ L + (L : ℝ) * Real.exp (-(kA : ℝ) / (2 * (L : ℝ)))) := by
  classical
  let B : ℝ := Real.exp (-((p : ℝ) * (1 - (p : ℝ)) * ((Fintype.card V - 2 : ℕ) : ℝ)) / 8) +
    Real.exp (-((1 - (p : ℝ)) ^ 2 * ((Fintype.card V - 2 : ℕ) : ℝ)) / 8) +
    (3 / 4 : ℝ) ^ L + (L : ℝ) * Real.exp (-(kA : ℝ) / (2 * (L : ℝ)))
  have hB_nn : 0 ≤ B := by positivity
  let Pairs : Finset (V × V) := Finset.univ.filter fun P ↦ P.1 ≠ P.2
  rw [show {G : SimpleGraph V | ∃ u v : V, u ≠ v ∧ G.SameDegreeNeighborhood u v} =
      ⋃ P ∈ Pairs, {G : SimpleGraph V | G.SameDegreeNeighborhood P.1 P.2} by ext G; simp [Pairs]]
  have hbi : ∀ s : Finset (V × V), s ⊆ Pairs →
      (G(V, p)).real (⋃ P ∈ s, {G : SimpleGraph V | G.SameDegreeNeighborhood P.1 P.2}) ≤
        (#s : ℝ) * B := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => simp [B]
    | @insert P s' hP ih =>
        rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hP,
          Nat.cast_add, Nat.cast_one]
        have hP_ne : P.1 ≠ P.2 := (Finset.mem_filter.mp (hs (Finset.mem_insert_self P s'))).2
        have h1 := binomialRandom_real_sameDegreeNeighborhood_le hp0 hp1 hP_ne hkR hL
          hkA_mean hkR_mean hsd
        have h2 := ih (Finset.Subset.trans (Finset.subset_insert P s') hs)
        exact (measureReal_union_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  refine (hbi Pairs Finset.Subset.rfl).trans (mul_le_mul_of_nonneg_right ?_ hB_nn)
  have hle : #Pairs ≤ Fintype.card (V × V) := Finset.card_le_univ Pairs
  rw [Fintype.card_prod, ← sq] at hle; exact_mod_cast hle

end FiniteGraphBounds

/-! ### 4. High-probability uniqueness, canonical labeling, and shotgun `3`-reconstruction -/

section AsymptoticCanonicalLabeling

private lemma sq_mul_exp_neg_three_log_le_inv {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : 3 * Real.log (n : ℝ) ≤ x) :
    (n : ℝ) ^ 2 * Real.exp (-x) ≤ 1 / (n : ℝ) := by
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc (n : ℝ) ^ 2 * Real.exp (-x)
      ≤ (n : ℝ) ^ 2 * Real.exp (-(3 * Real.log (n : ℝ))) := by gcongr
    _ = (n : ℝ) ^ 2 * ((n : ℝ) ^ (3 : ℕ))⁻¹ := by
        congr 1; rw [show -(3 * Real.log (n : ℝ)) = -((3 : ℕ) * Real.log n) by push_cast; ring,
          Real.exp_neg, Real.exp_nat_mul, Real.exp_log hnr]
    _ = 1 / (n : ℝ) := by field_simp

private lemma exists_sameDegreeNeighborhood_le_sixteen_div {n : ℕ}
    {q : unitInterval} {c : ℝ}
    (hc : 0 < c) (hn4 : 4 ≤ n) (hln : 2 ≤ Real.log (n : ℝ)) (hq_up : (q : ℝ) ≤ 1 - c)
    (hcnp : 2000 * Real.log (n : ℝ) ^ 2 ≤ c * ((n : ℝ) * (q : ℝ)))
    (hc3np : 1500000 * Real.log (n : ℝ) ^ 2 ≤ c ^ 3 * ((n : ℝ) * (q : ℝ)))
    (hc2n : 48 * Real.log (n : ℝ) ≤ c ^ 2 * (n : ℝ)) :
    (G(Fin n, q)).real
        {G : SimpleGraph (Fin n) | ∃ u v : Fin n, u ≠ v ∧ G.SameDegreeNeighborhood u v} ≤
      16 / (n : ℝ) := by
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsub_ge : (n : ℝ) / 2 ≤ ((n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  have hq0 : 0 < (q : ℝ) :=
    pos_of_mul_pos_right (pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hcnp) hc.le)
      hnr_pos.le
  have hq1 : (q : ℝ) < 1 := by linarith
  have h1mq : c ≤ 1 - (q : ℝ) := by linarith
  obtain ⟨kA, hkA_lo, hkA_hi⟩ : ∃ kA : ℕ, (1 / 8 : ℝ) * (c * ((n : ℝ) * (q : ℝ))) ≤ (kA : ℝ) ∧
      (kA : ℝ) ≤ (1 / 2) * ((q : ℝ) * (1 - (q : ℝ)) * ((n - 2 : ℕ) : ℝ)) := by
    refine ⟨⌊(1 / 2 : ℝ) * (c * (q : ℝ) * ((n - 2 : ℕ) : ℝ))⌋₊, ?_, ?_⟩
    · have hfl := Nat.lt_floor_add_one ((1 / 2 : ℝ) * (c * (q : ℝ) * ((n - 2 : ℕ) : ℝ)))
      have hsq4 : (4 : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
      have h1 := mul_le_mul_of_nonneg_right hsub_ge (mul_nonneg hc.le hq0.le)
      linarith [show (n : ℝ) / 2 * (c * (q : ℝ)) = (1 / 2) * (c * ((n : ℝ) * (q : ℝ))) by ring,
        show ((n - 2 : ℕ) : ℝ) * (c * (q : ℝ)) = c * (q : ℝ) * ((n - 2 : ℕ) : ℝ) by ring]
    · refine (Nat.floor_le (by positivity)).trans ?_
      have : c * (q : ℝ) ≤ (q : ℝ) * (1 - (q : ℝ)) := (mul_comm c (q : ℝ)).trans_le (by gcongr)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)) (by positivity)
  obtain ⟨kR, hkR1, hkR_lo, hkR_hi⟩ : ∃ kR : ℕ, 1 ≤ kR ∧ (1 / 8 : ℝ) * c ^ 2 * (n : ℝ) ≤ kR ∧
      (kR : ℝ) ≤ (1 / 2) * ((1 - (q : ℝ)) ^ 2 * ((n - 2 : ℕ) : ℝ)) := by
    refine ⟨⌊(1 / 2 : ℝ) * (c ^ 2 * ((n - 2 : ℕ) : ℝ))⌋₊, ?_, ?_, ?_⟩
    · refine Nat.le_floor ?_; push_cast
      have : c ^ 2 * ((n : ℝ) / 2) ≤ c ^ 2 * ((n - 2 : ℕ) : ℝ) := by gcongr
      linarith
    · have hfl := Nat.lt_floor_add_one ((1 / 2 : ℝ) * (c ^ 2 * ((n - 2 : ℕ) : ℝ)))
      have : c ^ 2 * ((n : ℝ) / 2) ≤ c ^ 2 * ((n - 2 : ℕ) : ℝ) := by gcongr
      linarith
    · refine (Nat.floor_le (by positivity)).trans ?_
      have : c ^ 2 ≤ (1 - (q : ℝ)) ^ 2 := by gcongr
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)) (by positivity)
  obtain ⟨L, hL1, hL_lo, hL_hi⟩ : ∃ L : ℕ, 1 ≤ L ∧
      12 * Real.log (n : ℝ) ≤ (L : ℝ) ∧ (L : ℝ) ≤ 13 * Real.log (n : ℝ) :=
    ⟨⌈12 * Real.log (n : ℝ)⌉₊, Nat.ceil_pos.mpr (by linarith), Nat.le_ceil _,
      by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 12 * Real.log (n : ℝ))]⟩
  have hsd : 32 * (L : ℝ) ≤ Real.sqrt ((kR : ℝ) * (q : ℝ) * (1 - (q : ℝ))) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hL0 : 0 ≤ (L : ℝ) := by positivity
    calc (32 * (L : ℝ)) ^ 2 ≤ (32 * (13 * Real.log (n : ℝ))) ^ 2 := by gcongr
      _ = 173056 * Real.log (n : ℝ) ^ 2 := by ring
      _ ≤ (1 / 8 : ℝ) * (1500000 * Real.log (n : ℝ) ^ 2) := by linarith [sq_nonneg (Real.log n)]
      _ ≤ (1 / 8 : ℝ) * (c ^ 3 * ((n : ℝ) * (q : ℝ))) := by gcongr
      _ = ((1 / 8 : ℝ) * c ^ 2 * (n : ℝ)) * (q : ℝ) * c := by ring
      _ ≤ (kR : ℝ) * (q : ℝ) * (1 - (q : ℝ)) := by gcongr
  have hub := binomialRandom_real_exists_sameDegreeNeighborhood_le (V := Fin n)
    hq0 hq1 hkR1 hL1 (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) hsd
  rw [Fintype.card_fin] at hub
  have ht1 : (n : ℝ) ^ 2 *
      Real.exp (-((q : ℝ) * (1 - (q : ℝ)) * ((n - 2 : ℕ) : ℝ)) / 8) ≤ 1 / (n : ℝ) := by
    rw [neg_div]; refine sq_mul_exp_neg_three_log_le_inv (by omega) ?_
    have h1 : c * ((n : ℝ) * (q : ℝ)) / 2 ≤ (q : ℝ) * (1 - (q : ℝ)) * ((n - 2 : ℕ) : ℝ) :=
      (show c * ((n : ℝ) * q) / 2 = (q : ℝ) * c * ((n : ℝ) / 2) by ring).trans_le (by gcongr)
    have : Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
    linarith
  have ht2 : (n : ℝ) ^ 2 *
      Real.exp (-((1 - (q : ℝ)) ^ 2 * ((n - 2 : ℕ) : ℝ)) / 8) ≤ 1 / (n : ℝ) := by
    rw [neg_div]; refine sq_mul_exp_neg_three_log_le_inv (by omega) ?_
    have h1 : c ^ 2 * ((n : ℝ) / 2) ≤ (1 - (q : ℝ)) ^ 2 * ((n - 2 : ℕ) : ℝ) := by gcongr
    linarith
  have ht3 : (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ L ≤ 1 / (n : ℝ) := by
    have h34 : (3 / 4 : ℝ) ^ L ≤ Real.exp (-((L : ℝ) / 4)) := by
      calc (3 / 4 : ℝ) ^ L ≤ (Real.exp (-1 / 4)) ^ L := by
            gcongr; linarith [Real.add_one_le_exp (-1 / 4), show (-1 / 4 : ℝ) + 1 = 3 / 4 by ring]
        _ = Real.exp (-((L : ℝ) / 4)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    exact (mul_le_mul_of_nonneg_left h34 (by positivity)).trans
      (sq_mul_exp_neg_three_log_le_inv (by omega) (by linarith))
  have ht4 : (n : ℝ) ^ 2 * ((L : ℝ) * Real.exp (-(kA : ℝ) / (2 * (L : ℝ)))) ≤ 13 / (n : ℝ) := by
    have hL_13n : (L : ℝ) ≤ 13 * (n : ℝ) := by
      have h := Real.add_one_le_exp (Real.log (n : ℝ)); rw [Real.exp_log hnr_pos] at h; linarith
    have h4log : 4 * Real.log (n : ℝ) ≤ (kA : ℝ) / (2 * (L : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc 4 * Real.log (n : ℝ) * (2 * (L : ℝ))
          ≤ 4 * Real.log (n : ℝ) * (2 * (13 * Real.log (n : ℝ))) := by gcongr
        _ = 104 * Real.log (n : ℝ) ^ 2 := by ring
        _ ≤ (1 / 8 : ℝ) * (2000 * Real.log (n : ℝ) ^ 2) := by linarith [sq_nonneg (Real.log n)]
        _ ≤ (1 / 8 : ℝ) * (c * ((n : ℝ) * (q : ℝ))) := by gcongr
        _ ≤ (kA : ℝ) := hkA_lo
    have hexp4 : Real.exp (-(kA : ℝ) / (2 * (L : ℝ))) ≤ ((n : ℝ) ^ (4 : ℕ))⁻¹ := by
      calc Real.exp (-(kA : ℝ) / (2 * (L : ℝ)))
          ≤ Real.exp (-(4 * Real.log (n : ℝ))) := by rw [neg_div]; gcongr
        _ = ((n : ℝ) ^ (4 : ℕ))⁻¹ := by
            rw [show -(4 * Real.log (n : ℝ)) = -((4 : ℕ) * Real.log n) by push_cast; ring,
              Real.exp_neg, Real.exp_nat_mul, Real.exp_log hnr_pos]
    calc (n : ℝ) ^ 2 * ((L : ℝ) * Real.exp (-(kA : ℝ) / (2 * (L : ℝ))))
        ≤ (n : ℝ) ^ 2 * ((13 * (n : ℝ)) * ((n : ℝ) ^ (4 : ℕ))⁻¹) := by gcongr
      _ = 13 / (n : ℝ) := by field_simp
  calc (G(Fin n, q)).real {G | ∃ u v : Fin n, u ≠ v ∧ G.SameDegreeNeighborhood u v}
      ≤ (n : ℝ) ^ 2 * Real.exp (-((q : ℝ) * (1 - (q : ℝ)) * ((n - 2 : ℕ) : ℝ)) / 8) +
          (n : ℝ) ^ 2 * Real.exp (-((1 - (q : ℝ)) ^ 2 * ((n - 2 : ℕ) : ℝ)) / 8) +
          (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ L +
          (n : ℝ) ^ 2 * ((L : ℝ) * Real.exp (-(kA : ℝ) / (2 * (L : ℝ)))) :=
        hub.trans_eq (by ring)
    _ ≤ 1 / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) + 13 / (n : ℝ) := by gcongr
    _ = 16 / (n : ℝ) := by ring

/-- **High-probability degree-neighborhood uniqueness (`p_n ≤ 1 - c`)**: if `0 < c`, `p n ≤ 1 - c`
eventually, and `n * p n / (log n)^2 → ∞`, all distinct vertices of `G(Fin n, p n)` have distinct
degree neighborhoods with probability tending to `1`. -/
theorem tendsto_binomialRandom_real_unique_degreeNeighborhood_of_le
    {p : ℕ → unitInterval} {c : ℝ}
    (hc : 0 < c) (hp_up : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hp_low : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | ∀ ⦃u v : Fin n⦄, u ≠ v → ¬ G.SameDegreeNeighborhood u v})
      atTop (nhds 1) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hn_div_log : Tendsto (fun n : ℕ ↦ c ^ 2 * (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (hlog_top.const_mul_atTop (show 0 < c ^ 2 / 2 by positivity))
    filter_upwards [(tendsto_atTop.mp hlog_top) 2, eventually_ge_atTop (1 : ℕ)] with n hln hn1
    have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsq : Real.log (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) := by
      simpa [Real.exp_log hnr, Nat.factorial] using
        Real.pow_div_factorial_le_exp (Real.log (n : ℝ)) (by linarith) 2
    rw [le_div_iff₀ (by linarith)]
    calc c ^ 2 / 2 * Real.log (n : ℝ) * Real.log (n : ℝ)
        = c ^ 2 * (Real.log (n : ℝ) ^ 2 / 2) := by ring
      _ ≤ c ^ 2 * (n : ℝ) := by gcongr
  have hbad_zero : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | ∃ u v : Fin n, u ≠ v ∧ G.SameDegreeNeighborhood u v})
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (show Tendsto (fun n : ℕ ↦ 16 / (n : ℝ)) atTop (nhds 0) from
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [hp_up, eventually_ge_atTop (4 : ℕ), (tendsto_atTop.mp hlog_top) 2,
      (tendsto_atTop.mp (hp_low.const_mul_atTop hc)) 2000,
      (tendsto_atTop.mp (hp_low.const_mul_atTop (pow_pos hc 3))) 1500000,
      (tendsto_atTop.mp hn_div_log) 48] with n hq_up hn4 hln h1 h2 h3
    have hlsq : 0 < Real.log (n : ℝ) ^ 2 := by positivity
    refine exists_sameDegreeNeighborhood_le_sixteen_div hc hn4 hln hq_up ?_ ?_ ?_
    · rw [mul_div_assoc'] at h1; exact (le_div_iff₀ hlsq).mp h1
    · rw [mul_div_assoc'] at h2; exact (le_div_iff₀ hlsq).mp h2
    · exact (le_div_iff₀ (by linarith)).mp h3
  have hcompl : ∀ n : ℕ, (G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) | ∀ ⦃u v : Fin n⦄, u ≠ v → ¬ G.SameDegreeNeighborhood u v} =
      1 - (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | ∃ u v : Fin n, u ≠ v ∧ G.SameDegreeNeighborhood u v} :=
    fun n ↦ by
      rw [show {G : SimpleGraph (Fin n) |
            ∀ ⦃u v : Fin n⦄, u ≠ v → ¬ G.SameDegreeNeighborhood u v} =
          {G : SimpleGraph (Fin n) | ∃ u v : Fin n, u ≠ v ∧ G.SameDegreeNeighborhood u v}ᶜ by
          ext G; simp,
        measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
  simp_rw [hcompl]; simpa using tendsto_const_nhds.sub hbad_zero

/-- **High-probability degree-neighborhood uniqueness (`p_n ≤ 1 / 2`)** (Mossel–Ross 2019). -/
theorem tendsto_binomialRandom_real_unique_degreeNeighborhood
    {p : ℕ → unitInterval}
    (hp_up : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 / 2)
    (hp_low : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | ∀ ⦃u v : Fin n⦄, u ≠ v → ¬ G.SameDegreeNeighborhood u v})
      atTop (nhds 1) :=
  tendsto_binomialRandom_real_unique_degreeNeighborhood_of_le (c := 1 / 2) (by norm_num)
    (hp_up.mono fun _ h ↦ by linarith) hp_low

/-- **High-probability canonical labeling via `degreeNeighborhoodKey` (`p_n ≤ 1 - c`)**. -/
theorem tendsto_binomialRandom_real_injective_degreeNeighborhoodKey_of_le
    {p : ℕ → unitInterval} {c : ℝ}
    (hc : 0 < c) (hp_up : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hp_low : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | Function.Injective G.degreeNeighborhoodKey})
      atTop (nhds 1) := by
  simp_rw [injective_degreeNeighborhoodKey_iff]
  exact tendsto_binomialRandom_real_unique_degreeNeighborhood_of_le hc hp_up hp_low

/-- **High-probability canonical labeling via `degreeNeighborhoodKey` (`p_n ≤ 1 / 2`)**. -/
theorem tendsto_binomialRandom_real_injective_degreeNeighborhoodKey
    {p : ℕ → unitInterval}
    (hp_up : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 / 2)
    (hp_low : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | Function.Injective G.degreeNeighborhoodKey})
      atTop (nhds 1) :=
  tendsto_binomialRandom_real_injective_degreeNeighborhoodKey_of_le (c := 1 / 2) (by norm_num)
    (hp_up.mono fun _ h ↦ by linarith) hp_low

/-- **High-probability graph asymmetry (`Subsingleton (G ≃g G)`)**: when `0 < c`, `p n ≤ 1 - c`
eventually, and `n * p n / (log n)^2 → ∞`, `Aut(G)` is trivial with probability tending to `1`. -/
theorem tendsto_binomialRandom_real_subsingleton_iso_of_le {p : ℕ → unitInterval} {c : ℝ}
    (hc : 0 < c) (hp_up : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hp_low : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | Subsingleton (G ≃g G)})
      atTop (nhds 1) := by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_binomialRandom_real_injective_degreeNeighborhoodKey_of_le hc hp_up hp_low)
    tendsto_const_nhds (fun _ ↦ measureReal_mono (fun G hinj ↦ ?_) (measure_ne_top _ _))
    (fun _ ↦ (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  rw [Set.mem_ofPred_eq] at hinj ⊢
  exact ⟨fun e₁ e₂ ↦ RelIso.ext fun u ↦
    hinj ((e₁.degreeNeighborhoodKey_eq u).trans (e₂.degreeNeighborhoodKey_eq u).symm)⟩

private lemma tendsto_np_div_log_sq_of_log_log {p : ℕ → unitInterval}
    (hp_cp : Tendsto (fun n : ℕ ↦
        (n : ℝ) * (p n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ^ 4) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ^ 2) atTop atTop := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hp_cp
  filter_upwards [(tendsto_atTop.mp hlog_top) 2] with n hln
  have hln_pos : 0 < Real.log (n : ℝ) := by linarith
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) ^ 2 := by
    have h1 := Real.add_one_le_exp (Real.log (Real.log (n : ℝ)))
    rw [Real.exp_log hln_pos] at h1; nlinarith
  have hdiv_le : Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ^ 2 ≤ 1 :=
    (div_le_one (by positivity)).mpr hll_le
  calc (n : ℝ) * (p n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ^ 4
      = ((n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ^ 2) *
          (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ^ 2) := by ring
    _ ≤ ((n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hdiv_le (div_nonneg (mul_nonneg (by positivity) (p n).2.1)
          (by positivity))
    _ = (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ^ 2 := mul_one _

/-- **Czajka–Pandurangan (2008) degree-neighborhood uniqueness corollary**. -/
theorem tendsto_binomialRandom_real_unique_degreeNeighborhood_of_log_log
    {p : ℕ → unitInterval}
    (hp_up : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 / 2)
    (hp_cp : Tendsto (fun n : ℕ ↦
        (n : ℝ) * (p n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ^ 4) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | ∀ ⦃u v : Fin n⦄, u ≠ v → ¬ G.SameDegreeNeighborhood u v})
      atTop (nhds 1) :=
  tendsto_binomialRandom_real_unique_degreeNeighborhood hp_up
    (tendsto_np_div_log_sq_of_log_log hp_cp)

/-- **Czajka–Pandurangan (2008) canonical-labeling corollary**. -/
theorem tendsto_binomialRandom_real_injective_degreeNeighborhoodKey_of_log_log
    {p : ℕ → unitInterval}
    (hp_up : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 / 2)
    (hp_cp : Tendsto (fun n : ℕ ↦
        (n : ℝ) * (p n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) ^ 4) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | Function.Injective G.degreeNeighborhoodKey})
      atTop (nhds 1) :=
  tendsto_binomialRandom_real_injective_degreeNeighborhoodKey hp_up
    (tendsto_np_div_log_sq_of_log_log hp_cp)

/-- **Exact shotgun `3`-reconstructability (`p_n ≤ 1 - c`)**. -/
theorem tendsto_binomialRandom_real_isExactShotgunReconstructable_three_of_le
    {p : ℕ → unitInterval} {c : ℝ} (hc : 0 < c)
    (hp_up : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hp_low : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | G.IsExactShotgunReconstructable 3}) atTop (nhds 1) := by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_binomialRandom_real_unique_degreeNeighborhood_of_le hc hp_up hp_low)
    tendsto_const_nhds
    (fun _ ↦ measureReal_mono
      (fun _ huniq ↦ isExactShotgunReconstructable_three_of_unique_degreeNeighborhood huniq)
      (measure_ne_top _ _))
    (fun _ ↦ (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)

/-- **Exact shotgun `3`-reconstructability (`p_n ≤ 1 / 2`)**. -/
theorem tendsto_binomialRandom_real_isExactShotgunReconstructable_three
    {p : ℕ → unitInterval} (hp_up : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 / 2)
    (hp_low : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | G.IsExactShotgunReconstructable 3}) atTop (nhds 1) :=
  tendsto_binomialRandom_real_isExactShotgunReconstructable_three_of_le (c := 1 / 2) (by norm_num)
    (hp_up.mono fun _ h ↦ by linarith) hp_low

/-- **Unrestricted shotgun `3`-reconstructability (`n * p_n / (log n)^2 → ∞`)**: for any sequence
`p : ℕ → unitInterval` satisfying `n * p n / (log n)^2 → ∞`, `G(Fin n, p n)` is shotgun
`3`-reconstructable up to isomorphism with probability tending to `1`. -/
theorem tendsto_binomialRandom_real_isShotgunReconstructable_three {p : ℕ → unitInterval}
    (hp_low : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | G.IsShotgunReconstructable 3}) atTop (nhds 1) := by
  let halfI : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let q : ℕ → unitInterval := fun n ↦ min (p n) halfI
  have hq_up : ∀ᶠ n : ℕ in atTop, (q n : ℝ) ≤ 1 / 2 :=
    Eventually.of_forall fun n ↦ show min (p n : ℝ) (1 / 2) ≤ 1 / 2 from min_le_right _ _
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hhalf_low : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) / Real.log (n : ℝ) ^ 2)
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (hlog_top.const_mul_atTop (show (0 : ℝ) < 1 / 12 by positivity))
    filter_upwards [(tendsto_atTop.mp hlog_top) 2, eventually_ge_atTop (1 : ℕ)] with n hln hn1
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hlog3 : Real.log (n : ℝ) ^ 3 / 6 ≤ (n : ℝ) := by
      simpa [Real.exp_log hnr_pos, Nat.factorial] using
        Real.pow_div_factorial_le_exp (Real.log (n : ℝ)) (by linarith) 3
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hq_low : Tendsto (fun n : ℕ ↦ (n : ℝ) * (q n : ℝ) / Real.log (n : ℝ) ^ 2) atTop atTop := by
    rw [tendsto_atTop]; intro B
    filter_upwards [(tendsto_atTop.mp hp_low) B, (tendsto_atTop.mp hhalf_low) B] with n h1 h2
    change (n : ℝ) * min (p n : ℝ) (1 / 2) / Real.log (n : ℝ) ^ 2 ≥ B
    rcases le_total (p n : ℝ) (1 / 2) with hle | hge
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hge]
  have hq_recon : Tendsto (fun n : ℕ ↦ (G(Fin n, q n)).real
        {G : SimpleGraph (Fin n) | G.IsShotgunReconstructable 3}) atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_binomialRandom_real_isExactShotgunReconstructable_three hq_up hq_low)
      tendsto_const_nhds
      (fun _ ↦ measureReal_mono (fun _ hG ↦ hG.isShotgunReconstructable) (measure_ne_top _ _))
      (fun _ ↦ (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  have hdiam_err : Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ 2 * Real.exp (-((n - 2 : ℕ) : ℝ) * (1 / 4 : ℝ))) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      (show Tendsto (fun n : ℕ ↦ 3072 / (n : ℝ)) atTop (nhds 0) from
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn4
    have hnr_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsub_ge : (n : ℝ) / 2 ≤ ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    have hexp_ge : ((n : ℝ) / 8) ^ 3 / 6 ≤ Real.exp (((n - 2 : ℕ) : ℝ) * (1 / 4 : ℝ)) :=
      (show ((n : ℝ) / 8) ^ 3 / 6 ≤ (((n - 2 : ℕ) : ℝ) * (1 / 4 : ℝ)) ^ 3 / 6 by
        gcongr; linarith).trans
        (by simpa [Nat.factorial] using
          Real.pow_div_factorial_le_exp (((n - 2 : ℕ) : ℝ) * (1 / 4 : ℝ)) (by positivity) 3)
    calc (n : ℝ) ^ 2 * Real.exp (-((n - 2 : ℕ) : ℝ) * (1 / 4 : ℝ))
        = (n : ℝ) ^ 2 / Real.exp (((n - 2 : ℕ) : ℝ) * (1 / 4 : ℝ)) := by
          rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      _ ≤ (n : ℝ) ^ 2 / (((n : ℝ) / 8) ^ 3 / 6) := by gcongr
      _ = 3072 / (n : ℝ) := by field_simp; ring
  have h1_sub : Tendsto (fun n : ℕ ↦
      1 - (n : ℝ) ^ 2 * Real.exp (-((n - 2 : ℕ) : ℝ) * (1 / 4 : ℝ))) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiam_err
  have hmin_one : Tendsto (fun n : ℕ ↦
        min ((G(Fin n, q n)).real {G : SimpleGraph (Fin n) | G.IsShotgunReconstructable 3})
          (1 - (n : ℝ) ^ 2 * Real.exp (-((n - 2 : ℕ) : ℝ) * (1 / 4 : ℝ))))
      atTop (nhds 1) := by simpa using hq_recon.min h1_sub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hmin_one tendsto_const_nhds (fun n ↦ ?_)
    (fun _ ↦ (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  by_cases hle : (p n : ℝ) ≤ 1 / 2
  · rw [← show q n = p n from Subtype.ext (min_eq_left hle)]; exact min_le_left _ _
  · push Not at hle; refine (min_le_right _ _).trans ?_
    have hbad_le : (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | ¬ G.IsShotgunReconstructable 3} ≤
        (n : ℝ) ^ 2 * Real.exp (-((n - 2 : ℕ) : ℝ) * (1 / 4 : ℝ)) := by
      have hsub : {G : SimpleGraph (Fin n) | ¬ G.IsShotgunReconstructable 3} ⊆
          {G : SimpleGraph (Fin n) | (2 : ℕ∞) < G.ediam} := fun G hG ↦ by
        rw [Set.mem_ofPred_eq] at hG ⊢; by_contra hle2; push Not at hle2
        exact hG (isShotgunReconstructable_of_ediam_le (hle2.trans (by norm_num)))
      calc (G(Fin n, p n)).real {G | ¬ G.IsShotgunReconstructable 3}
          ≤ (G(Fin n, p n)).real {G | (2 : ℕ∞) < G.ediam} :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ (n : ℝ) ^ 2 * Real.exp (-((n - 2 : ℕ) : ℝ) * (p n : ℝ) ^ 2) := by
            simpa using binomialRandom_real_two_lt_ediam_le_exp (V := Fin n) (p n)
        _ ≤ (n : ℝ) ^ 2 * Real.exp (-((n - 2 : ℕ) : ℝ) * (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
              have : (1 / 4 : ℝ) ≤ (p n : ℝ) ^ 2 := by nlinarith
              nlinarith [Nat.cast_nonneg (α := ℝ) (n - 2)])) (by positivity)
    have hcompl : (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.IsShotgunReconstructable 3} =
        1 - (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ¬ G.IsShotgunReconstructable 3} := by
      rw [show {G : SimpleGraph (Fin n) | G.IsShotgunReconstructable 3} =
          {G : SimpleGraph (Fin n) | ¬ G.IsShotgunReconstructable 3}ᶜ by ext G; simp,
        measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
    linarith

end AsymptoticCanonicalLabeling

/-! ### 5. Boundary sharpness at `p = 0` and `p = 1` -/

section BoundarySharpness

/-- At `p = 0`, `G(V, 0)` is supported on `⊥`, so every pair of vertices shares the same degree
neighborhood with probability `1`. -/
theorem binomialRandom_zero_real_sameDegreeNeighborhood_eq_one {V : Type*} [Fintype V]
    (u v : V) :
    (G(V, 0)).real {G : SimpleGraph V | G.SameDegreeNeighborhood u v} = 1 := by
  rw [← binomialRandomMeasure_eq_binomialRandom, binomialRandomMeasure_zero]
  have hmem : (⊥ : SimpleGraph V) ∈ {G : SimpleGraph V | G.SameDegreeNeighborhood u v} := by
    simp [sameDegreeNeighborhood_iff, degreeNeighborhood_def]
  rw [measureReal_def, Measure.dirac_apply_of_mem hmem, ENNReal.toReal_one]

/-- **Necessity of positive edge density (`p = 0`)**: when `2 ≤ Fintype.card V`, pairwise
degree-neighborhood uniqueness has probability `0` at `p = 0`. -/
theorem binomialRandom_zero_real_unique_degreeNeighborhood_eq_zero {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) :
    (G(V, 0)).real {G : SimpleGraph V | ∀ ⦃u v : V⦄, u ≠ v → ¬ G.SameDegreeNeighborhood u v} =
      0 := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  rw [← binomialRandomMeasure_eq_binomialRandom, binomialRandomMeasure_zero]
  have hnot : (⊥ : SimpleGraph V) ∉
      {G : SimpleGraph V | ∀ ⦃x y : V⦄, x ≠ y → ¬ G.SameDegreeNeighborhood x y} := fun h ↦
    h huv (by simp [sameDegreeNeighborhood_iff, degreeNeighborhood_def])
  rw [measureReal_def, Measure.dirac_apply' _ (Set.toFinite _).measurableSet,
    Set.indicator_of_notMem hnot, ENNReal.toReal_zero]

/-- At `p = 1`, `G(V, 1)` is supported on `⊤`, so every pair of vertices shares the same degree
neighborhood with probability `1`. -/
theorem binomialRandom_one_real_sameDegreeNeighborhood_eq_one {V : Type*} [Fintype V]
    (u v : V) :
    (G(V, 1)).real {G : SimpleGraph V | G.SameDegreeNeighborhood u v} = 1 := by
  classical
  rw [← binomialRandomMeasure_eq_binomialRandom, binomialRandomMeasure_one]
  have hmem : (⊤ : SimpleGraph V) ∈ {G : SimpleGraph V | G.SameDegreeNeighborhood u v} := by
    let e : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V) :=
      { toEquiv := Equiv.swap u v, map_rel_iff' := fun {x y} ↦ by simp }
    rw [Set.mem_ofPred_eq, sameDegreeNeighborhood_iff]
    convert (e.degreeNeighborhood_eq u).symm; simp [e]
  rw [measureReal_def, Measure.dirac_apply_of_mem hmem, ENNReal.toReal_one]

/-- **Necessity of `p_n ≤ 1 - c` (`p = 1`)**: when `2 ≤ Fintype.card V`, pairwise
degree-neighborhood uniqueness has probability `0` at `p = 1`. -/
theorem binomialRandom_one_real_unique_degreeNeighborhood_eq_zero {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) :
    (G(V, 1)).real {G : SimpleGraph V | ∀ ⦃u v : V⦄, u ≠ v → ¬ G.SameDegreeNeighborhood u v} =
      0 := by
  classical
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hcompl : (G(V, 1)).real ({G : SimpleGraph V | G.SameDegreeNeighborhood u v}ᶜ) = 0 := by
    rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ,
      binomialRandom_one_real_sameDegreeNeighborhood_eq_one u v, sub_self]
  have hsub : {G : SimpleGraph V | ∀ ⦃x y : V⦄, x ≠ y → ¬ G.SameDegreeNeighborhood x y} ⊆
      {G : SimpleGraph V | G.SameDegreeNeighborhood u v}ᶜ := fun _ h hsame ↦ h huv hsame
  exact le_antisymm ((measureReal_mono hsub (measure_ne_top _ _)).trans_eq hcompl)
    measureReal_nonneg

/-- **Separation between canonical degree labeling and shotgun `3`-reconstruction at `p = 1`**: on
any finite vertex set `V`, `G(V, 1)` is shotgun `3`-reconstructable with probability `1`. -/
theorem binomialRandom_one_real_isShotgunReconstructable_three_eq_one {V : Type*} [Finite V] :
    (G(V, 1)).real {G : SimpleGraph V | G.IsShotgunReconstructable 3} = 1 := by
  classical
  rw [← binomialRandomMeasure_eq_binomialRandom, binomialRandomMeasure_one]
  have hd : (⊤ : SimpleGraph V).ediam ≤ (3 : ℕ) := ediam_le_iff.mpr fun x y ↦
    ((⊤ : SimpleGraph V).edist_le_one_iff_adj_or_eq.mpr
      (by by_cases h : x = y <;> simp [h])).trans (by norm_num)
  rw [measureReal_def, Measure.dirac_apply_of_mem (isShotgunReconstructable_of_ediam_le hd),
    ENNReal.toReal_one]

end BoundarySharpness

end SimpleGraph
