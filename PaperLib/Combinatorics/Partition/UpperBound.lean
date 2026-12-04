module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import PaperLib.Combinatorics.Enumerative.Partition
import PaperLib.Combinatorics.Partition.Boltzmann
import PaperLib.NumberTheory.QSeries.EtaAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Monotonicity, Sub-Fibonacci Bounds, and Apostol's Upper Bound for Partition Numbers

This module establishes elementary and analytic upper bounds for the integer partition function
$p(n) = \mathrm{Fintype.card}\ n.\mathrm{Partition}$:

- **Monotonicity and sub-Fibonacci recurrence** (`Nat.card_partition_mono`,
  `Nat.card_partition_le_add_pred`, `Nat.card_partition_lt_sum_range`): prepending a part of size
  `1` shows `p(n)` is monotone; pairing opposite-sign terms $k = \pm 2m$ with $k = \pm (2m + 1)$
  in Euler's pentagonal recurrence yields $p(n + 2) \le p(n + 1) + p(n)$ and hence
  $p(n) < \sum_{j = 0}^{n - 1} p(j)$ for all $n \ge 3$.
- **Apostol's elementary-analytic upper bound** (`Nat.card_partition_lt_pi_div_sqrt_mul_exp`):
  for every $n \ge 1$,
  $$p(n) < \frac{\pi}{\sqrt{6n}} \exp\Bigl(\pi \sqrt{\frac{2n}{3}}\Bigr).$$
  For $n \ge 2$, setting $t = \pi / \sqrt{6n}$, Boltzmann Fourier inversion reduces $p(n)$ to an
  integral over $[-\pi, \pi]$ of $\|(e^{-(t - i\theta)}; e^{-(t - i\theta)})_\infty^{-1}\|$. On
  the major arc $|\theta| \le 2t$, Dedekind-eta modular inversion reduces the integral to a
  Gaussian integral; on the minor arc $2t \le |\theta| \le \pi$, termwise comparison in the
  logarithmic expansion bounds the integrand uniformly away from the real-axis peak.
- **Concrete witness** (`Nat.card_partition_bounds_witness`): exact partition counts for
  $n = 0, \dots, 5$, strict sub-Fibonacci and range-sum gaps, sharpness at $n = 2$, and explicit
  instances of Apostol's bound.

## Main declarations

- `Nat.card_partition_mono`
- `Nat.card_partition_le_add_pred`
- `Nat.card_partition_lt_sum_range`
- `Nat.card_partition_lt_pi_div_sqrt_mul_exp`
- `Nat.card_partition_bounds_witness`
-/

@[expose] public section

open Complex MeasureTheory Filter Topology
open scoped BigOperators Real

namespace Nat

/-! ### Monotonicity and Sub-Fibonacci Recurrence -/

/-- The integer partition function `n ↦ Fintype.card n.Partition` is monotone nondecreasing,
via the injection prepending a part of size `1`. -/
theorem card_partition_mono : Monotone (fun n : ℕ ↦ Fintype.card n.Partition) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  refine Fintype.card_le_of_injective
    (fun p : n.Partition ↦
      (⟨1 ::ₘ p.parts,
        fun {i} hi ↦ by
          rcases Multiset.mem_cons.mp hi with rfl | hp
          · exact Nat.one_pos
          · exact p.parts_pos hp,
        by simp [p.parts_sum, Nat.add_comm]⟩ : (n + 1).Partition)) ?_
  intro p q hpq
  ext1
  exact (Multiset.cons_inj_right 1).mp (congrArg Nat.Partition.parts hpq)

private lemma sum_pentagonal_pair_nonpos (N a b : ℕ) (hab : a ≤ b) :
    (if a ≤ N then -(Fintype.card (N - a).Partition : ℤ) else 0) +
      (if b ≤ N then (Fintype.card (N - b).Partition : ℤ) else 0) ≤ 0 := by
  by_cases hb : b ≤ N
  · have ha : a ≤ N := hab.trans hb
    simp only [ha, hb, ↓reduceIte]
    have hmono : Fintype.card (N - b).Partition ≤ Fintype.card (N - a).Partition :=
      card_partition_mono (Nat.sub_le_sub_left hab N)
    omega
  · by_cases ha : a ≤ N
    · simp only [ha, hb, ↓reduceIte, add_zero, Left.neg_nonpos_iff]
      exact Int.natCast_nonneg _
    · simp [ha, hb]

private lemma negOnePow_even_pair (m : ℤ) :
    Int.negOnePow (2 * m - 1) = -1 ∧ Int.negOnePow (2 * m + 1 - 1) = 1 ∧
      Int.negOnePow (-(2 * m) - 1) = -1 ∧ Int.negOnePow (-(2 * m + 1) - 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.negOnePow_sub, Int.negOnePow_two_mul, Int.negOnePow_one]; decide
  · rw [show 2 * m + 1 - 1 = 2 * m by ring, Int.negOnePow_two_mul]
  · rw [Int.negOnePow_sub, Int.negOnePow_neg, Int.negOnePow_two_mul, Int.negOnePow_one]; decide
  · rw [show -(2 * m + 1) - 1 = 2 * (-m - 1) by ring, Int.negOnePow_two_mul]

/-- **Sub-Fibonacci partition bound**: for every `n : ℕ`,
`p(n + 2) ≤ p(n + 1) + p(n)`. -/
theorem card_partition_le_add_pred (n : ℕ) :
    Fintype.card (n + 2).Partition ≤
      Fintype.card (n + 1).Partition + Fintype.card n.Partition := by
  let N : ℕ := n + 2
  let f : ℤ → ℤ := fun k ↦
    if k ≠ 0 ∧ pentagonal k ≤ N then
      Int.negOnePow (k - 1) * (Fintype.card (N - pentagonal k).Partition : ℤ)
    else 0
  have hrec := Nat.Partition.card_partition_eq_sum_pentagonal (n := N) (by omega)
  rw [Finset.sum_filter] at hrec
  change (Fintype.card N.Partition : ℤ) = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k at hrec
  let g : ℤ → Finset ℤ := fun m ↦ {2 * m, 2 * m + 1, -(2 * m), -(2 * m + 1)}
  let S : Finset ℤ := ({1, -1} : Finset ℤ) ∪ (Finset.Icc (1 : ℤ) N).biUnion g
  have hIcc_sub : (Finset.Icc (-(N : ℤ)) N).erase 0 ⊆ S := by
    intro k hk
    simp only [Finset.mem_erase, Finset.mem_Icc] at hk
    rcases hk with ⟨hk0, hklo, hkhi⟩
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_Icc]
    by_cases hk1 : k = 1
    · left; left; exact hk1
    · by_cases hkm1 : k = -1
      · left; right; exact hkm1
      · right
        by_cases hpos : 0 < k
        · refine ⟨k / 2, ⟨by omega, by omega⟩, ?_⟩
          simp only [g, Finset.mem_insert, Finset.mem_singleton]; omega
        · refine ⟨(-k) / 2, ⟨by omega, by omega⟩, ?_⟩
          simp only [g, Finset.mem_insert, Finset.mem_singleton]; omega
  have hf_zero_diff : ∀ k ∈ S, k ∉ (Finset.Icc (-(N : ℤ)) N).erase 0 → f k = 0 := by
    intro k _ hkn
    by_cases hk0 : k = 0
    · simp [f, hk0]
    · have hnot : ¬ pentagonal k ≤ N := fun hle ↦ by
        have hbd := neg_le_and_le_of_pentagonal_le hle
        exact hkn (Finset.mem_erase.mpr ⟨hk0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
      simp [f, hnot]
  have hsum_eq : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k = ∑ k ∈ S, f k := by
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ f h0mem, show f 0 = 0 by simp [f], zero_add]
    exact Finset.sum_subset hIcc_sub hf_zero_diff
  have hdisj_head : Disjoint ({1, -1} : Finset ℤ) ((Finset.Icc (1 : ℤ) N).biUnion g) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
    simp only [Finset.mem_biUnion, Finset.mem_Icc, g, Finset.mem_insert,
      Finset.mem_singleton] at hk2
    obtain ⟨m, ⟨hm1, _⟩, hkm⟩ := hk2
    omega
  have hdisj_g : Set.PairwiseDisjoint (Finset.Icc (1 : ℤ) N : Set ℤ) g := by
    intro m₁ hm₁ m₂ hm₂ hne
    dsimp only [Function.onFun]
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [g, Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
    omega
  have hpair_sum : ∀ m ∈ Finset.Icc (1 : ℤ) N,
      ∑ k ∈ g m, f k = (f (2 * m) + f (2 * m + 1)) + (f (-(2 * m)) + f (-(2 * m + 1))) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    dsimp only [g]
    rw [Finset.sum_insert (by intro h; simp only [Finset.mem_insert,
          Finset.mem_singleton] at h; omega),
      Finset.sum_insert (by intro h; simp only [Finset.mem_insert,
          Finset.mem_singleton] at h; omega),
      Finset.sum_insert (by intro h; simp only [Finset.mem_singleton] at h; omega),
      Finset.sum_singleton]
    ring
  have hpair_nonpos : ∀ m ∈ Finset.Icc (1 : ℤ) N, ∑ k ∈ g m, f k ≤ 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [hpair_sum m hm]
    obtain ⟨hs1, hs2, hs3, hs4⟩ := negOnePow_even_pair m
    have hpos_pair : f (2 * m) + f (2 * m + 1) ≤ 0 := by
      have hne1 : 2 * m ≠ 0 := by omega
      have hne2 : 2 * m + 1 ≠ 0 := by omega
      have hle_p : pentagonal (2 * m) ≤ pentagonal (2 * m + 1) :=
        (pentagonal_strictMonoOn (by simp; omega) (by simp; omega) (by omega)).le
      have hf1 : f (2 * m) = if pentagonal (2 * m) ≤ N then
          -(Fintype.card (N - pentagonal (2 * m)).Partition : ℤ) else 0 := by
        by_cases h : pentagonal (2 * m) ≤ N
        · simp [f, hne1, h, hs1]
        · simp [f, h]
      have hf2 : f (2 * m + 1) = if pentagonal (2 * m + 1) ≤ N then
          (Fintype.card (N - pentagonal (2 * m + 1)).Partition : ℤ) else 0 := by
        by_cases h : pentagonal (2 * m + 1) ≤ N
        · dsimp only [f]
          simp only [hne2, h, ne_eq, not_false_eq_true, true_and, ↓reduceIte, hs2,
            Units.val_one, one_mul]
        · dsimp only [f]
          simp only [h, and_false, ↓reduceIte]
      rw [hf1, hf2]
      exact sum_pentagonal_pair_nonpos N (pentagonal (2 * m)) (pentagonal (2 * m + 1)) hle_p
    have hneg_pair : f (-(2 * m)) + f (-(2 * m + 1)) ≤ 0 := by
      have hne1 : -(2 * m) ≠ 0 := by omega
      have hne2 : -(2 * m + 1) ≠ 0 := by omega
      have hle_p : pentagonal (-(2 * m)) ≤ pentagonal (-(2 * m + 1)) :=
        (pentagonal_strictAntiOn (by simp; omega) (by simp; omega) (by omega)).le
      have hf1 : f (-(2 * m)) = if pentagonal (-(2 * m)) ≤ N then
          -(Fintype.card (N - pentagonal (-(2 * m))).Partition : ℤ) else 0 := by
        by_cases h : pentagonal (-(2 * m)) ≤ N
        · simp [f, hne1, h, hs3]
        · simp [f, h]
      have hf2 : f (-(2 * m + 1)) = if pentagonal (-(2 * m + 1)) ≤ N then
          (Fintype.card (N - pentagonal (-(2 * m + 1))).Partition : ℤ) else 0 := by
        by_cases h : pentagonal (-(2 * m + 1)) ≤ N
        · dsimp only [f]
          simp only [hne2, h, ne_eq, not_false_eq_true, true_and, ↓reduceIte, hs4,
            Units.val_one, one_mul]
        · dsimp only [f]
          simp only [h, and_false, ↓reduceIte]
      rw [hf1, hf2]
      exact sum_pentagonal_pair_nonpos N (pentagonal (-(2 * m))) (pentagonal (-(2 * m + 1))) hle_p
    omega
  have hp1 : pentagonal 1 = 1 := by simp [pentagonal_def]
  have hpm1 : pentagonal (-1) = 2 := by simp [pentagonal_def]
  have hf1 : f 1 = (Fintype.card (n + 1).Partition : ℤ) := by
    have h1N : pentagonal 1 ≤ N := by omega
    have hpow : (Int.negOnePow (1 - 1) : ℤ) = 1 := by decide
    dsimp only [f]
    split_ifs with h
    · rw [hpow, one_mul, hp1]; rfl
    · exact False.elim (h ⟨by decide, h1N⟩)
  have hfm1 : f (-1) = (Fintype.card n.Partition : ℤ) := by
    have hm1N : pentagonal (-1) ≤ N := by omega
    have hpow : (Int.negOnePow (-1 - 1) : ℤ) = 1 := by decide
    dsimp only [f]
    split_ifs with h
    · rw [hpow, one_mul, hpm1]; rfl
    · exact False.elim (h ⟨by decide, hm1N⟩)
  have hhead : ∑ k ∈ ({1, -1} : Finset ℤ), f k =
      (Fintype.card (n + 1).Partition : ℤ) + (Fintype.card n.Partition : ℤ) := by
    rw [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1), hf1, hfm1]
  have hbi_le : ∑ k ∈ (Finset.Icc (1 : ℤ) N).biUnion g, f k ≤ 0 := by
    rw [Finset.sum_biUnion hdisj_g]
    exact Finset.sum_nonpos hpair_nonpos
  have htot : (Fintype.card (n + 2).Partition : ℤ) ≤
      (Fintype.card (n + 1).Partition : ℤ) + (Fintype.card n.Partition : ℤ) := by
    rw [show n + 2 = N from rfl, hrec, hsum_eq, Finset.sum_union hdisj_head, hhead]
    linarith
  exact_mod_cast htot

/-- For every `n ≥ 3`, `p(n)` is strictly bounded by the sum of all previous partition numbers
`∑ j ∈ Finset.range n, p(j)`. -/
theorem card_partition_lt_sum_range {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card n.Partition < ∑ j ∈ Finset.range n, Fintype.card j.Partition := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub_fib : Fintype.card (m + 3).Partition ≤
      Fintype.card (m + 2).Partition + Fintype.card (m + 1).Partition :=
    card_partition_le_add_pred (m + 1)
  have h0pos : 0 < Fintype.card (0 : ℕ).Partition := Fintype.card_pos
  have hs : ({0, m + 1, m + 2} : Finset ℕ) ⊆ Finset.range (m + 3) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_range]
    omega
  have hsum_ge : Fintype.card (0 : ℕ).Partition + Fintype.card (m + 1).Partition +
      Fintype.card (m + 2).Partition ≤
      ∑ j ∈ Finset.range (m + 3), Fintype.card j.Partition := by
    have htri : Fintype.card (0 : ℕ).Partition +
        (Fintype.card (m + 1).Partition + Fintype.card (m + 2).Partition) =
        ∑ j ∈ ({0, m + 1, m + 2} : Finset ℕ), Fintype.card j.Partition := by
      rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
    calc Fintype.card (0 : ℕ).Partition + Fintype.card (m + 1).Partition +
          Fintype.card (m + 2).Partition
        = ∑ j ∈ ({0, m + 1, m + 2} : Finset ℕ), Fintype.card j.Partition := by omega
      _ ≤ ∑ j ∈ Finset.range (m + 3), Fintype.card j.Partition :=
          Finset.sum_le_sum_of_subset hs
  omega

/-! ### Apostol's Elementary-Analytic Upper Bound -/

private lemma qPochhammerInf_self_eq_tprod_succ {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' k : ℕ, (1 - q ^ (k + 1)) := by
  rw [TauCeti.qPochhammerInf_def,
    tprod_eq_zero_mul' (f := fun k : ℕ ↦ 1 - q ^ (k + 1))
      (by simpa [pow_succ] using TauCeti.multipliable_one_sub_pow_mul hq q)]
  simp only [zero_add, pow_one]
  exact congrArg ((1 - q) * ·) (tprod_congr fun k ↦ by ring)

private lemma norm_cexp_neg_lt_one {z : ℂ} (hz : 0 < z.re) : ‖cexp (-z)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  simpa using hz

private lemma continuous_inv_qPochhammerInf_cexp_neg {t : ℝ} (ht : 0 < t) :
    Continuous (fun θ : ℝ ↦
      (TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
        (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let q : ℂ → ℂ := fun z ↦ cexp (-z)
  have hq_diff : DifferentiableOn ℂ q U :=
    (Complex.differentiable_exp.comp differentiable_neg).differentiableOn
  have hq_lt : ∀ z ∈ U, ‖q z‖ < 1 := fun z hz ↦ norm_cexp_neg_lt_one hz
  have htprod_cont : ContinuousOn (fun z ↦ ∏' k : ℕ, (1 - q z ^ (k + 1) * q z)) U :=
    (TauCeti.differentiableOn_tprod_one_sub_pow_mul hU hq_diff hq_lt hq_diff).continuousOn
  have hpoch_cont : ContinuousOn (fun z ↦ TauCeti.qPochhammerInf (q z) (q z)) U :=
    ((continuousOn_const.sub hq_diff.continuousOn).mul htprod_cont).congr
      fun z _ ↦ (TauCeti.qPochhammerInf_def (q z) (q z)).symm
  have hinv_cont : ContinuousOn (fun z ↦ (TauCeti.qPochhammerInf (q z) (q z))⁻¹) U :=
    hpoch_cont.inv₀ fun z hz ↦
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (hq_lt z hz) (hq_lt z hz)
  refine hinv_cont.comp_continuous (by fun_prop) fun θ ↦ ?_
  simpa [U] using ht

private lemma boltzmann_fourier_upper_bound {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (Fintype.card n.Partition : ℝ) ≤
      Real.exp (n * t) / (2 * Real.pi) *
        ∫ θ in (-Real.pi)..Real.pi,
          ‖(TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
            (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹‖ := by
  let _ := Nat.Partition.isProbabilityMeasure_boltzmannMeasure ht
  have hinv := Nat.Partition.integral_size_eq_fourier_inversion ht n
    (g := fun _ : Σ m : ℕ, Nat.Partition m ↦ (1 : ℂ)) (integrable_const _)
  have hlhs_eq :
      (∫ _ in {p : Σ m : ℕ, Nat.Partition m | p.1 = n}, (1 : ℂ)
        ∂Nat.Partition.boltzmannMeasure t) =
      (((Fintype.card n.Partition : ℝ) * Real.exp (-t * n) /
        Nat.Partition.boltzmannZ t : ℝ) : ℂ) := by
    rw [setIntegral_const, Complex.real_smul, mul_one, Complex.ofReal_inj,
      measureReal_def, Nat.Partition.boltzmannMeasure_size_eq ht n,
      ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
        (Nat.Partition.boltzmannZ_pos ht).le)]
  have hchar_eq : ∀ θ : ℝ,
      (∫ p : Σ m : ℕ, Nat.Partition m,
        (1 : ℂ) * cexp (I * (θ : ℂ) * (p.1 : ℂ)) ∂Nat.Partition.boltzmannMeasure t) =
      (Nat.Partition.boltzmannZ t : ℂ)⁻¹ *
        (TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
          (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹ := by
    intro θ
    let qθ : ℂ := cexp (-((t : ℂ) - I * (θ : ℂ)))
    have hqθ_norm : ‖qθ‖ < 1 := norm_cexp_neg_lt_one (by simpa using ht)
    have hrew : (fun p : Σ m : ℕ, Nat.Partition m ↦
          (1 : ℂ) * cexp (I * (θ : ℂ) * (p.1 : ℂ))) =
        fun p : Σ m : ℕ, Nat.Partition m ↦
          cexp (I * ∑ k ∈ p.2.parts.toFinset,
            ((θ * ((k : ℕ) : ℝ) : ℝ) : ℂ) * (p.2.parts.count k : ℂ)) := by
      ext p
      rw [one_mul]
      congr 1
      have hmult := Nat.Partition.sum_toFinset_mul_multiplicity p
      simp only [Nat.Partition.multiplicity_def] at hmult
      have hpR : ∑ k ∈ p.2.parts.toFinset, θ * ((k : ℝ) * (p.2.parts.count k : ℝ)) =
          θ * (p.1 : ℝ) := by
        rw [← Finset.mul_sum, hmult]
      have hpC := congrArg (fun x : ℝ ↦ (x : ℂ)) hpR
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] at hpC
      rw [mul_assoc I, ← hpC]
      refine congrArg (I * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      push_cast
      ring
    rw [hrew, Nat.Partition.integral_exp_weighted_boltzmannMeasure ht (fun k ↦ θ * k)]
    have hqθ_pow : ∀ k : ℕ,
        (Real.exp (-t * ((k : ℝ) + 1)) : ℂ) * cexp (I * ((θ * ((k : ℝ) + 1) : ℝ) : ℂ)) =
          qθ ^ (k + 1) := by
      intro k
      dsimp only [qθ]
      rw [← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hZ_has : HasProd (fun k : ℕ ↦ (1 - (Real.exp (-t * ((k : ℝ) + 1)) : ℂ)))
        ((Nat.Partition.boltzmannZ t : ℂ)⁻¹) := by
      have hreal := (Nat.Partition.multipliable_boltzmannZ ht).hasProd
      rw [← Nat.Partition.boltzmannZ_def] at hreal
      have hreal_inv := hreal.inv₀ (Nat.Partition.boltzmannZ_pos ht).ne'
      simp_rw [inv_inv] at hreal_inv
      have hmap := hreal_inv.map Complex.ofRealHom Complex.continuous_ofReal
      simp only [Function.comp_def, map_inv₀, map_sub, map_one] at hmap
      exact hmap
    have hq_has : HasProd (fun k : ℕ ↦ 1 - qθ ^ (k + 1)) (TauCeti.qPochhammerInf qθ qθ) := by
      rw [qPochhammerInf_self_eq_tprod_succ hqθ_norm]
      have hm : Multipliable fun k : ℕ ↦ 1 - qθ ^ (k + 1) := by
        simpa using TauCeti.multipliable_one_sub_pow_mul hqθ_norm 1
      exact hm.hasProd
    have hq_inv : HasProd (fun k : ℕ ↦ (1 - qθ ^ (k + 1))⁻¹)
        (TauCeti.qPochhammerInf qθ qθ)⁻¹ :=
      hq_has.inv₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqθ_norm hqθ_norm)
    have hprod : (∏' k : ℕ, (1 - (Real.exp (-t * ((k : ℝ) + 1)) : ℂ)) /
          (1 - (Real.exp (-t * ((k : ℝ) + 1)) : ℂ) *
            cexp (I * ((θ * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)))) =
        (Nat.Partition.boltzmannZ t : ℂ)⁻¹ * (TauCeti.qPochhammerInf qθ qθ)⁻¹ := by
      rw [← (hZ_has.mul hq_inv).tprod_eq]
      refine tprod_congr fun k ↦ ?_
      rw [← div_eq_mul_inv]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [hqθ_pow]
    exact hprod
  rw [hlhs_eq] at hinv
  simp_rw [hchar_eq] at hinv
  have hZne : (Nat.Partition.boltzmannZ t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.Partition.boltzmannZ_pos ht).ne'
  have hmul_eq :
      ((Fintype.card n.Partition : ℝ) * Real.exp (-t * n) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi,
          cexp (-I * (n : ℂ) * (θ : ℂ)) *
            (TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
              (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹ := by
    have h1 := congrArg ((Nat.Partition.boltzmannZ t : ℂ) * ·) hinv
    have hpull :
        (∫ θ in (-Real.pi)..Real.pi,
          cexp (-I * (n : ℂ) * (θ : ℂ)) *
            ((Nat.Partition.boltzmannZ t : ℂ)⁻¹ *
              (TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
                (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹)) =
        (Nat.Partition.boltzmannZ t : ℂ)⁻¹ *
          ∫ θ in (-Real.pi)..Real.pi,
            cexp (-I * (n : ℂ) * (θ : ℂ)) *
              (TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
                (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      ring
    rw [hpull] at h1
    have hleft : (Nat.Partition.boltzmannZ t : ℂ) *
        (((Fintype.card n.Partition : ℝ) * Real.exp (-t * n) /
          Nat.Partition.boltzmannZ t : ℝ) : ℂ) =
        ((Fintype.card n.Partition : ℝ) * Real.exp (-t * n) : ℂ) := by
      push_cast
      field_simp [hZne]
    rw [hleft] at h1
    rw [h1]
    field_simp [hZne]
  have hnorm_eq := congrArg norm hmul_eq
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hle_int := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun θ : ℝ ↦ cexp (-I * (n : ℂ) * (θ : ℂ)) *
      (TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
        (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹) hpi_le
  have hnorm_lhs : ‖((Fintype.card n.Partition : ℝ) * Real.exp (-t * n) : ℂ)‖ =
      (Fintype.card n.Partition : ℝ) * Real.exp (-t * n) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hnorm_pref : ‖((2 * Real.pi : ℝ)⁻¹ : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm_integrand :
      (∫ θ in (-Real.pi)..Real.pi,
        ‖cexp (-I * (n : ℂ) * (θ : ℂ)) *
          (TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
            (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹‖) =
      ∫ θ in (-Real.pi)..Real.pi,
        ‖(TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
          (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹‖ := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hexp_norm : ‖cexp (-I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
      rw [show -I * (n : ℂ) * (θ : ℂ) = ((-(n : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp_norm, one_mul]
  rw [hnorm_eq, norm_mul, hnorm_pref] at hnorm_lhs
  have hbound1 : (Fintype.card n.Partition : ℝ) * Real.exp (-t * n) ≤
      (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          ‖(TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
            (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹‖ := by
    rw [← hnorm_lhs, ← hnorm_integrand]
    exact mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr (by positivity))
  have hexp_mul := mul_le_mul_of_nonneg_left hbound1 (Real.exp_pos (n * t)).le
  have hcancel : Real.exp (n * t) * ((Fintype.card n.Partition : ℝ) * Real.exp (-t * n)) =
      (Fintype.card n.Partition : ℝ) := by
    calc Real.exp (n * t) * ((Fintype.card n.Partition : ℝ) * Real.exp (-t * n))
        = (Fintype.card n.Partition : ℝ) * (Real.exp (n * t) * Real.exp (-t * n)) := by ring
      _ = (Fintype.card n.Partition : ℝ) * Real.exp (n * t + -t * n) := by rw [← Real.exp_add]
      _ = (Fintype.card n.Partition : ℝ) := by
          rw [show (n : ℝ) * t + -t * (n : ℝ) = 0 by ring, Real.exp_zero, mul_one]
  rw [hcancel] at hexp_mul
  calc (Fintype.card n.Partition : ℝ)
      ≤ Real.exp (n * t) * ((2 * Real.pi)⁻¹ *
          ∫ θ in (-Real.pi)..Real.pi,
            ‖(TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
              (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹‖) := hexp_mul
    _ = Real.exp (n * t) / (2 * Real.pi) *
          ∫ θ in (-Real.pi)..Real.pi,
            ‖(TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
              (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹‖ := by ring

private lemma norm_inv_qPochhammerInf_le_of_norm_le {q : ℂ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1 / 256) (hq : ‖q‖ ≤ r) :
    ‖(TauCeti.qPochhammerInf q q)⁻¹‖ ≤ 101 / 100 := by
  have hq_lt : ‖q‖ < 1 := hq.trans_lt (hr1.trans_lt (by norm_num))
  have hq_has : HasProd (fun k : ℕ ↦ 1 - q ^ (k + 1)) (TauCeti.qPochhammerInf q q) := by
    rw [qPochhammerInf_self_eq_tprod_succ hq_lt]
    have hm : Multipliable fun k : ℕ ↦ 1 - q ^ (k + 1) := by
      simpa using TauCeti.multipliable_one_sub_pow_mul hq_lt 1
    exact hm.hasProd
  have hq_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_lt hq_lt
  have hinv_has := hq_has.inv₀ hq_ne
  have htend : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, ‖(1 - q ^ (k + 1))⁻¹‖) atTop
      (𝓝 ‖(TauCeti.qPochhammerInf q q)⁻¹‖) := by
    have hn := (hinv_has.tendsto_prod_nat).norm
    simpa only [norm_prod] using hn
  have hterm : ∀ k : ℕ, ‖(1 - q ^ (k + 1))⁻¹‖ ≤ Real.exp (r ^ (k + 1) / (1 - r)) := by
    intro k
    have hrk_lt : r ^ (k + 1) < 1 := pow_lt_one₀ hr0 (hr1.trans_lt (by norm_num)) (by omega)
    have h1rk_pos : 0 < 1 - r ^ (k + 1) := sub_pos.mpr hrk_lt
    have h1r_pos : 0 < 1 - r := by linarith
    have hq_low : 1 - r ^ (k + 1) ≤ ‖1 - q ^ (k + 1)‖ := by
      have htri : (1 : ℝ) ≤ ‖1 - q ^ (k + 1)‖ + ‖q ^ (k + 1)‖ := by
        simpa using norm_add_le (1 - q ^ (k + 1)) (q ^ (k + 1))
      have hpow : ‖q ^ (k + 1)‖ ≤ r ^ (k + 1) := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hq _
      linarith
    have hinv_le : ‖(1 - q ^ (k + 1))⁻¹‖ ≤ (1 - r ^ (k + 1))⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ h1rk_pos hq_low
    have hrk_le_r : r ^ (k + 1) ≤ r := by
      rw [pow_add, pow_one]
      exact mul_le_of_le_one_left hr0 (pow_le_one₀ hr0 (hr1.trans (by norm_num)))
    have hfrac_le : (1 - r ^ (k + 1))⁻¹ ≤ 1 + r ^ (k + 1) / (1 - r) := by
      rw [show (1 - r ^ (k + 1))⁻¹ = 1 + r ^ (k + 1) / (1 - r ^ (k + 1)) by
        field_simp [h1rk_pos.ne']; ring]
      gcongr
    have hexp_one := Real.add_one_le_exp (r ^ (k + 1) / (1 - r))
    linarith
  have hprod_bound : ∀ N : ℕ,
      ∏ k ∈ Finset.range N, ‖(1 - q ^ (k + 1))⁻¹‖ ≤ 101 / 100 := by
    intro N
    have h1r_pos : 0 < 1 - r := by linarith
    have hsum_le : ∑ k ∈ Finset.range N, r ^ (k + 1) / (1 - r) ≤ 1 / 250 := by
      have hgeo := (summable_geometric_of_lt_one hr0 (hr1.trans_lt (by norm_num))).sum_le_tsum
        (Finset.range N) (fun k _ ↦ pow_nonneg hr0 k)
      rw [tsum_geometric_of_lt_one hr0 (hr1.trans_lt (by norm_num))] at hgeo
      have hfactor : ∑ k ∈ Finset.range N, r ^ (k + 1) / (1 - r) =
          (r / (1 - r)) * ∑ k ∈ Finset.range N, r ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_add, pow_one]
        ring
      rw [hfactor]
      have hmul : (r / (1 - r)) * ∑ k ∈ Finset.range N, r ^ k ≤ (r / (1 - r)) * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeo (div_nonneg hr0 h1r_pos.le)
      have hsq : (r / (1 - r)) * (1 - r)⁻¹ ≤ 1 / 250 := by
        have hden : (255 / 256 : ℝ) ≤ 1 - r := by linarith
        calc (r / (1 - r)) * (1 - r)⁻¹
            = r / (1 - r) ^ 2 := by field_simp [h1r_pos.ne']
          _ ≤ (1 / 256) / (255 / 256) ^ 2 := by gcongr
          _ ≤ 1 / 250 := by norm_num
      exact hmul.trans hsq
    have hexp_1250 : Real.exp (1 / 250 : ℝ) ≤ 101 / 100 := by
      have hneg := Real.add_one_le_exp (-(1 / 250 : ℝ))
      have hinv : Real.exp (1 / 250 : ℝ) = (Real.exp (-(1 / 250 : ℝ)))⁻¹ := by
        rw [Real.exp_neg, inv_inv]
      rw [hinv]
      have h1 : (249 / 250 : ℝ) ≤ Real.exp (-(1 / 250 : ℝ)) := by linarith
      exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)
    calc ∏ k ∈ Finset.range N, ‖(1 - q ^ (k + 1))⁻¹‖
        ≤ ∏ k ∈ Finset.range N, Real.exp (r ^ (k + 1) / (1 - r)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ hterm k
      _ = Real.exp (∑ k ∈ Finset.range N, r ^ (k + 1) / (1 - r)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (1 / 250) := Real.exp_le_exp.mpr hsum_le
      _ ≤ 101 / 100 := hexp_1250
  exact le_of_tendsto htend (Eventually.of_forall hprod_bound)

private lemma norm_inv_qPochhammerInf_cexp_neg_four_pi_sq_le {z : ℂ}
    (hre : 8 ≤ (4 * (Real.pi : ℂ) ^ 2 / z).re) :
    ‖(TauCeti.qPochhammerInf (cexp (-4 * (Real.pi : ℂ) ^ 2 / z))
      (cexp (-4 * (Real.pi : ℂ) ^ 2 / z)))⁻¹‖ ≤ 101 / 100 := by
  have hq2 : ‖cexp (-4 * (Real.pi : ℂ) ^ 2 / z)‖ ≤ 1 / 256 := by
    rw [Complex.norm_exp, show -4 * (Real.pi : ℂ) ^ 2 / z = -(4 * (Real.pi : ℂ) ^ 2 / z) by ring,
      Complex.neg_re]
    have hexp8 : Real.exp (-8 : ℝ) ≤ 1 / 256 := by
      rw [Real.exp_neg, show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact (inv_anti₀ (by norm_num)
        (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 8)).trans (by norm_num)
    exact (Real.exp_le_exp.mpr (by linarith)).trans hexp8
  exact norm_inv_qPochhammerInf_le_of_norm_le (by norm_num) le_rfl hq2

private lemma exp_nt_add_pi_sq_div_six_t {n : ℕ} (hn : 1 ≤ n) :
    let t := Real.pi / Real.sqrt (6 * (n : ℝ))
    Real.exp (n * t) * Real.exp (Real.pi ^ 2 / (6 * t)) =
      Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
  intro t
  rw [← Real.exp_add]
  congr 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h6n_pos : (0 : ℝ) < 6 * (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (6 * (n : ℝ)) := Real.sqrt_pos.mpr h6n_pos
  have hsq6n : Real.sqrt ((n : ℝ) * 6) ^ 2 = (n : ℝ) * 6 := Real.sq_sqrt (by positivity)
  have hsum : (n : ℝ) * t + Real.pi ^ 2 / (6 * t) =
      2 * (n : ℝ) * Real.pi / Real.sqrt (6 * (n : ℝ)) := by
    dsimp only [t]
    field_simp [Real.pi_ne_zero, hsqrt_pos.ne']
    rw [hsq6n]
    ring
  rw [hsum]
  have hsqrt_eq : Real.sqrt (2 * (n : ℝ) / 3) = 2 * (n : ℝ) / Real.sqrt (6 * (n : ℝ)) := by
    symm
    rw [div_eq_iff hsqrt_pos.ne', ← Real.sqrt_mul (by positivity),
      show (2 * (n : ℝ) / 3) * (6 * (n : ℝ)) = (2 * (n : ℝ)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt_eq]
  ring

private lemma param_t_bounds {n : ℕ} (hn : 2 ≤ n) :
    let t := Real.pi / Real.sqrt (6 * (n : ℝ))
    0 < t ∧ t < 1 ∧ 2 * t < Real.pi ∧ 8 < 4 * Real.pi ^ 2 / (5 * t) := by
  intro t
  have hnR : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h6n_pos : (0 : ℝ) < 6 * (n : ℝ) := by positivity
  have ht0 : 0 < t := _root_.div_pos Real.pi_pos (Real.sqrt_pos.mpr h6n_pos)
  have hpi_lt : Real.pi < Real.sqrt (6 * (n : ℝ)) := by
    rw [Real.lt_sqrt Real.pi_pos.le]
    have hpi_d2 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have ht1 : t < 1 := (div_lt_one (Real.sqrt_pos.mpr h6n_pos)).mpr hpi_lt
  have h2_lt_sqrt : (2 : ℝ) < Real.sqrt (6 * (n : ℝ)) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have h2t_lt_pi : 2 * t < Real.pi := by
    dsimp only [t]
    rw [mul_div_assoc', div_lt_iff₀ (Real.sqrt_pos.mpr h6n_pos)]
    linarith [mul_lt_mul_of_pos_left h2_lt_sqrt Real.pi_pos]
  have h8_lt : 8 < 4 * Real.pi ^ 2 / (5 * t) := by
    have heq : 4 * Real.pi ^ 2 / (5 * t) = 4 * Real.pi * Real.sqrt (6 * (n : ℝ)) / 5 := by
      dsimp only [t]
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr h6n_pos).ne']
    rw [heq, lt_div_iff₀ (by norm_num)]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsqrt12 : Real.sqrt 12 ≤ Real.sqrt (6 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    have hsqrt12_gt : (10 / 3 : ℝ) < Real.sqrt 12 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    nlinarith
  exact ⟨ht0, ht1, h2t_lt_pi, h8_lt⟩

private lemma major_arc_integrand_bound {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ : |θ| ≤ 2 * (Real.pi / Real.sqrt (6 * (n : ℝ)))) :
    let t := Real.pi / Real.sqrt (6 * (n : ℝ))
    ‖(TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
      (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹‖ ≤
      (101 / 100) * (3 / 2) * Real.sqrt (t / (2 * Real.pi)) *
        Real.exp (Real.pi ^ 2 / (6 * t) - Real.pi ^ 2 / (30 * t ^ 3) * θ ^ 2) := by
  intro t
  obtain ⟨ht0, _, _, h8_lt⟩ := param_t_bounds hn
  change 0 < t at ht0
  change |θ| ≤ 2 * t at hθ
  let z : ℂ := (t : ℂ) - I * (θ : ℂ)
  have hz_re : 0 < z.re := by
    dsimp only [z]
    simp [ht0]
  have hid := QSeries.inv_qPochhammerInf_cexp_neg_eq hz_re
  have hθ2 : θ ^ 2 ≤ 4 * t ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg θ) hθ 2
    rw [sq_abs] at hsq
    linarith
  have hnsq : Complex.normSq z = t ^ 2 + θ ^ 2 := by
    rw [Complex.normSq_apply]
    simp [z]; ring
  have hz_norm_sq : ‖z‖ ^ 2 = t ^ 2 + θ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, hnsq]
  have hz_norm_le : ‖z‖ ≤ Real.sqrt 5 * t := by
    rw [← Real.sqrt_sq (norm_nonneg z), hz_norm_sq]
    have h5t : Real.sqrt (5 * t ^ 2) = Real.sqrt 5 * t := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq ht0.le]
    rw [← h5t]
    exact Real.sqrt_le_sqrt (by linarith)
  have hfac1 : ‖(z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)‖ ≤
      (3 / 2 : ℝ) * Real.sqrt (t / (2 * Real.pi)) := by
    rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real,
      ← Real.sqrt_eq_rpow, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hsqrt5 : Real.sqrt (Real.sqrt 5) ≤ 3 / 2 := by
      have h5 : Real.sqrt 5 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sqrt_le_left (by positivity)]; norm_num
      exact (Real.sqrt_le_sqrt h5).trans_eq (Real.sqrt_sq (by norm_num))
    calc Real.sqrt (‖z‖ / (2 * Real.pi))
        ≤ Real.sqrt (Real.sqrt 5 * t / (2 * Real.pi)) := by gcongr
      _ = Real.sqrt (Real.sqrt 5) * Real.sqrt (t / (2 * Real.pi)) := by
          rw [mul_div_assoc, Real.sqrt_mul (Real.sqrt_nonneg 5)]
      _ ≤ (3 / 2 : ℝ) * Real.sqrt (t / (2 * Real.pi)) := by gcongr
  have hfac2 : ‖cexp ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24)‖ ≤
      Real.exp (Real.pi ^ 2 / (6 * t) - Real.pi ^ 2 / (30 * t ^ 3) * θ ^ 2) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hre_div : ((Real.pi : ℂ) ^ 2 / (6 * z)).re =
        Real.pi ^ 2 / 6 * (t / (t ^ 2 + θ ^ 2)) := by
      rw [div_eq_mul_inv, show (6 : ℂ) * z = ((6 : ℝ) : ℂ) * z by norm_num, mul_inv,
        ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul, Complex.inv_re, hnsq]
      dsimp only [z]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, zero_mul, sub_self]
      ring
    have hre_sub : (z / 24).re = t / 24 := by
      rw [div_eq_mul_inv, mul_comm, show (24 : ℂ)⁻¹ = ((24⁻¹ : ℝ) : ℂ) by norm_num,
        Complex.re_ofReal_mul]
      simp [z]; ring
    have hinv_le : t / (t ^ 2 + θ ^ 2) ≤ 1 / t - θ ^ 2 / (5 * t ^ 3) := by
      have hden1 : 0 < t ^ 2 + θ ^ 2 := by positivity
      have hden2 : 0 < 5 * t ^ 3 := by positivity
      rw [le_sub_iff_add_le, div_add_div _ _ hden1.ne' hden2.ne',
        div_le_div_iff₀ (by positivity) ht0]
      have h5 : 0 ≤ t * θ ^ 2 * (4 * t ^ 2 - θ ^ 2) :=
        mul_nonneg (mul_nonneg ht0.le (sq_nonneg θ)) (sub_nonneg.mpr hθ2)
      linarith
    rw [Complex.sub_re, hre_div, hre_sub]
    have h1 := mul_le_mul_of_nonneg_left hinv_le (show 0 ≤ Real.pi ^ 2 / 6 by positivity)
    linarith [show 0 ≤ t / 24 by positivity,
      show Real.pi ^ 2 / 6 * (1 / t - θ ^ 2 / (5 * t ^ 3)) =
        Real.pi ^ 2 / (6 * t) - Real.pi ^ 2 / (30 * t ^ 3) * θ ^ 2 by ring]
  have hfac3 : ‖(TauCeti.qPochhammerInf (cexp (-4 * (Real.pi : ℂ) ^ 2 / z))
      (cexp (-4 * (Real.pi : ℂ) ^ 2 / z)))⁻¹‖ ≤ 101 / 100 := by
    refine norm_inv_qPochhammerInf_cexp_neg_four_pi_sq_le ?_
    have hre : (4 * (Real.pi : ℂ) ^ 2 / z).re = 4 * Real.pi ^ 2 * t / (t ^ 2 + θ ^ 2) := by
      rw [div_eq_mul_inv, show 4 * (Real.pi : ℂ) ^ 2 = ((4 * Real.pi ^ 2 : ℝ) : ℂ) by
          push_cast; ring, Complex.re_ofReal_mul, Complex.inv_re, hnsq]
      simp [z]; ring
    rw [hre]
    have hden : 0 < t ^ 2 + θ ^ 2 := by positivity
    have hdiv : 4 * Real.pi ^ 2 / (5 * t) ≤ 4 * Real.pi ^ 2 * t / (t ^ 2 + θ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hden]
      nlinarith
    linarith
  rw [hid, norm_mul, norm_mul]
  calc ‖(z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)‖ *
        ‖cexp ((Real.pi : ℂ) ^ 2 / (6 * z) - z / 24)‖ *
        ‖(TauCeti.qPochhammerInf (cexp (-4 * (Real.pi : ℂ) ^ 2 / z))
          (cexp (-4 * (Real.pi : ℂ) ^ 2 / z)))⁻¹‖
      ≤ ((3 / 2 : ℝ) * Real.sqrt (t / (2 * Real.pi))) *
          Real.exp (Real.pi ^ 2 / (6 * t) - Real.pi ^ 2 / (30 * t ^ 3) * θ ^ 2) *
          (101 / 100) :=
        mul_le_mul (mul_le_mul hfac1 hfac2 (norm_nonneg _) (by positivity)) hfac3
          (norm_nonneg _) (by positivity)
    _ = (101 / 100) * (3 / 2) * Real.sqrt (t / (2 * Real.pi)) *
          Real.exp (Real.pi ^ 2 / (6 * t) - Real.pi ^ 2 / (30 * t ^ 3) * θ ^ 2) := by ring

private lemma major_arc_integral_le {n : ℕ} (hn : 2 ≤ n) :
    let t := Real.pi / Real.sqrt (6 * (n : ℝ))
    Real.exp (n * t) / (2 * Real.pi) *
        ∫ θ in (-(2 * t))..(2 * t),
          ‖(TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
            (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹‖ ≤
      (101 / 300 : ℝ) * t * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
  intro t
  obtain ⟨ht0, ht1, _, _⟩ := param_t_bounds hn
  change 0 < t at ht0
  change t < 1 at ht1
  let f : ℝ → ℝ := fun θ ↦
    ‖(TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
      (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹‖
  let b : ℝ := Real.pi ^ 2 / (30 * t ^ 3)
  have hb : 0 < b := by positivity
  let C : ℝ := (101 / 100) * (3 / 2) * Real.sqrt (t / (2 * Real.pi)) *
    Real.exp (Real.pi ^ 2 / (6 * t))
  have hf_int : IntervalIntegrable f volume (-(2 * t)) (2 * t) :=
    (continuous_inv_qPochhammerInf_cexp_neg ht0).norm.intervalIntegrable _ _
  have hg_cont : Continuous (fun θ : ℝ ↦ C * Real.exp (-b * θ ^ 2)) := by fun_prop
  have hg_int : IntervalIntegrable (fun θ : ℝ ↦ C * Real.exp (-b * θ ^ 2))
      volume (-(2 * t)) (2 * t) :=
    hg_cont.intervalIntegrable _ _
  have hmono : ∫ θ in (-(2 * t))..(2 * t), f θ ≤
      ∫ θ in (-(2 * t))..(2 * t), C * Real.exp (-b * θ ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith) hf_int hg_int fun θ hθ ↦ ?_
    have hbd := major_arc_integrand_bound hn (abs_le.mpr hθ)
    dsimp only [f, C, b] at hbd ⊢
    rw [show Real.pi ^ 2 / (6 * t) - Real.pi ^ 2 / (30 * t ^ 3) * θ ^ 2 =
        Real.pi ^ 2 / (6 * t) + -(Real.pi ^ 2 / (30 * t ^ 3)) * θ ^ 2 by ring,
      Real.exp_add] at hbd
    exact hbd.trans_eq (by ring)
  have hgauss_le : ∫ θ in (-(2 * t))..(2 * t), Real.exp (-b * θ ^ 2) ≤
      Real.sqrt (Real.pi / b) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← _root_.integral_gaussian b]
    exact MeasureTheory.setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hint_le : ∫ θ in (-(2 * t))..(2 * t), f θ ≤ C * Real.sqrt (Real.pi / b) := by
    calc ∫ θ in (-(2 * t))..(2 * t), f θ
        ≤ ∫ θ in (-(2 * t))..(2 * t), C * Real.exp (-b * θ ^ 2) := hmono
      _ = C * ∫ θ in (-(2 * t))..(2 * t), Real.exp (-b * θ ^ 2) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ C * Real.sqrt (Real.pi / b) := mul_le_mul_of_nonneg_left hgauss_le (by positivity)
  have hsqrt_prod : Real.sqrt (t / (2 * Real.pi)) * Real.sqrt (Real.pi / b) ≤
      4 * t ^ 2 / Real.pi := by
    have hprod_eq : (t / (2 * Real.pi)) * (Real.pi / b) = 15 * (t ^ 2 / Real.pi) ^ 2 := by
      dsimp only [b]; field_simp [Real.pi_ne_zero, ht0.ne']; ring
    rw [← Real.sqrt_mul (by positivity), hprod_eq, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by positivity)]
    have h15 : Real.sqrt 15 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hmul := mul_le_mul_of_nonneg_right h15 (show 0 ≤ t ^ 2 / Real.pi by positivity)
    linarith [show 4 * (t ^ 2 / Real.pi) = 4 * t ^ 2 / Real.pi by ring]
  have hcoeff_le : (1 / (2 * Real.pi)) * ((101 / 100) * (3 / 2) * (4 * t ^ 2 / Real.pi)) ≤
      (101 / 300 : ℝ) * t := by
    rw [show (1 / (2 * Real.pi)) * ((101 / 100) * (3 / 2) * (4 * t ^ 2 / Real.pi)) =
        (303 / 100 : ℝ) / Real.pi ^ 2 * t ^ 2 by ring]
    have hpi3 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h1 : (303 / 100 : ℝ) / Real.pi ^ 2 ≤ (101 / 300 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have ht2 : t ^ 2 ≤ t := by nlinarith
    calc (303 / 100 : ℝ) / Real.pi ^ 2 * t ^ 2
        ≤ (101 / 300 : ℝ) * t ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
      _ ≤ (101 / 300 : ℝ) * t := mul_le_mul_of_nonneg_left ht2 (by norm_num)
  have hexp_eq := exp_nt_add_pi_sq_div_six_t (by omega : 1 ≤ n)
  change Real.exp (n * t) * Real.exp (Real.pi ^ 2 / (6 * t)) =
    Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) at hexp_eq
  calc Real.exp (n * t) / (2 * Real.pi) * ∫ θ in (-(2 * t))..(2 * t), f θ
      ≤ Real.exp (n * t) / (2 * Real.pi) * (C * Real.sqrt (Real.pi / b)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (Real.exp (n * t) * Real.exp (Real.pi ^ 2 / (6 * t))) *
          ((1 / (2 * Real.pi)) * ((101 / 100) * (3 / 2) *
            (Real.sqrt (t / (2 * Real.pi)) * Real.sqrt (Real.pi / b)))) := by
        dsimp only [C]; ring
    _ ≤ Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) *
          ((1 / (2 * Real.pi)) * ((101 / 100) * (3 / 2) * (4 * t ^ 2 / Real.pi))) := by
        rw [hexp_eq]; gcongr
    _ ≤ Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) * ((101 / 300 : ℝ) * t) := by
        gcongr
    _ = (101 / 300 : ℝ) * t * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by ring

private lemma summable_geom_prod {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun p : ℕ × ℕ ↦ r ^ (p.1 + 1) * r ^ p.2) := by
  rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
  refine ⟨fun k ↦ (summable_geometric_of_lt_one hr0 hr1).mul_left (r ^ (k + 1)), ?_⟩
  simp_rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  exact ((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_right (1 - r)⁻¹ |>.congr
    fun k ↦ by rw [pow_add, pow_one]; ring

private lemma log_norm_inv_qPochhammerInf_cexp_neg {z : ℂ} (hz : 0 < z.re) :
    Summable (fun m : ℕ ↦ (m + 1 : ℝ)⁻¹ * ((cexp (((m + 1 : ℕ) : ℂ) * z) - 1)⁻¹).re) ∧
      ‖(TauCeti.qPochhammerInf (cexp (-z)) (cexp (-z)))⁻¹‖ =
        Real.exp (∑' m : ℕ, (m + 1 : ℝ)⁻¹ * ((cexp (((m + 1 : ℕ) : ℂ) * z) - 1)⁻¹).re) := by
  let q : ℂ := cexp (-z)
  have hq : ‖q‖ < 1 := norm_cexp_neg_lt_one hz
  let r : ℝ := Real.exp (-z.re)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let a : ℕ × ℕ → ℝ := fun p ↦
    (p.2 + 1 : ℝ)⁻¹ * (cexp (-(((p.1 + 1 : ℕ) * (p.2 + 1 : ℕ) : ℕ) : ℂ) * z)).re
  have ha_summable : Summable a := by
    refine (summable_geom_prod hr0 hr1).of_norm_bounded fun p ↦ ?_
    have h1 : (p.2 + 1 : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) p.2])
    have hre_le := Complex.abs_re_le_norm (cexp (-(((p.1 + 1 : ℕ) * (p.2 + 1 : ℕ) : ℕ) : ℂ) * z))
    have hnorm_eq : ‖cexp (-(((p.1 + 1 : ℕ) * (p.2 + 1 : ℕ) : ℕ) : ℂ) * z)‖ =
        r ^ ((p.1 + 1) * (p.2 + 1)) := by
      rw [Complex.norm_exp]
      dsimp only [r]
      rw [← Real.exp_nat_mul]
      congr 1
      rw [neg_mul, Complex.neg_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      push_cast; ring
    have hpow_le : r ^ ((p.1 + 1) * (p.2 + 1)) ≤ r ^ (p.1 + 1) * r ^ p.2 := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one hr0 hr1.le (by nlinarith)
    calc ‖a p‖
        = (p.2 + 1 : ℝ)⁻¹ * |(cexp (-(((p.1 + 1 : ℕ) * (p.2 + 1 : ℕ) : ℕ) : ℂ) * z)).re| := by
          dsimp only [a]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 1 * r ^ ((p.1 + 1) * (p.2 + 1)) := by
          rw [← hnorm_eq]; exact mul_le_mul h1 hre_le (abs_nonneg _) zero_le_one
      _ ≤ r ^ (p.1 + 1) * r ^ p.2 := by simpa using hpow_le
  have hlog_k : ∀ k : ℕ,
      HasSum (fun m : ℕ ↦ a (k, m)) (Real.log ‖(1 - q ^ (k + 1))⁻¹‖) := by
    intro k
    have hqk : ‖q ^ (k + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    have hts := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' hqk)
    have hlog_eq : (-Complex.log (1 - q ^ (k + 1))).re = Real.log ‖(1 - q ^ (k + 1))⁻¹‖ := by
      rw [Complex.neg_re, Complex.log_re, norm_inv, Real.log_inv]
    rw [hlog_eq] at hts
    refine hts.congr_fun fun m ↦ ?_
    dsimp only [a]
    have hpow_q : (q ^ (k + 1)) ^ (m + 1) =
        cexp (-(((k + 1 : ℕ) * (m + 1 : ℕ) : ℕ) : ℂ) * z) := by
      dsimp only [q]; rw [← pow_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hpow_q, div_eq_mul_inv,
      show (((m : ℂ) + 1)⁻¹) = ((((m + 1 : ℝ)⁻¹) : ℝ) : ℂ) by push_cast; ring,
      mul_comm (cexp _), Complex.re_ofReal_mul]
  have hrow_m : ∀ m : ℕ,
      HasSum (fun k : ℕ ↦ a (k, m))
        ((m + 1 : ℝ)⁻¹ * ((cexp (((m + 1 : ℕ) : ℂ) * z) - 1)⁻¹).re) := by
    intro m
    let w : ℂ := cexp (-((m + 1 : ℕ) : ℂ) * z)
    have hw : ‖w‖ < 1 := by
      dsimp only [w]
      rw [Complex.norm_exp, Real.exp_lt_one_iff, neg_mul, Complex.neg_re,
        ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      nlinarith [hz]
    have hgeom := (hasSum_geometric_of_norm_lt_one hw).mul_left w
    have hw_eq : w * (1 - w)⁻¹ = (cexp (((m + 1 : ℕ) : ℂ) * z) - 1)⁻¹ := by
      have hw0 : w ≠ 0 := Complex.exp_ne_zero _
      have hwinv : w⁻¹ = cexp (((m + 1 : ℕ) : ℂ) * z) := by
        dsimp only [w]; rw [← Complex.exp_neg]; congr 1; ring
      have h1w : 1 - w ≠ 0 := fun h0 ↦ by
        have h1 : ‖w‖ = 1 := by rw [show w = 1 by linear_combination -h0, norm_one]
        linarith
      rw [← hwinv]
      field_simp [hw0, h1w]
    rw [hw_eq] at hgeom
    refine ((Complex.hasSum_re hgeom).mul_left ((m + 1 : ℝ)⁻¹)).congr_fun fun k ↦ ?_
    dsimp only [a, w]
    congr 2
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hs_m : Summable (fun m : ℕ ↦ (m + 1 : ℝ)⁻¹ * ((cexp (((m + 1 : ℕ) : ℂ) * z) - 1)⁻¹).re) :=
    (ha_summable.prod_symm.prod).congr fun m ↦ (hrow_m m).tsum_eq
  have hs_k : Summable (fun k : ℕ ↦ Real.log ‖(1 - q ^ (k + 1))⁻¹‖) :=
    ha_summable.prod.congr fun k ↦ (hlog_k k).tsum_eq
  have hswap : ∑' k : ℕ, Real.log ‖(1 - q ^ (k + 1))⁻¹‖ =
      ∑' m : ℕ, (m + 1 : ℝ)⁻¹ * ((cexp (((m + 1 : ℕ) : ℂ) * z) - 1)⁻¹).re := by
    calc ∑' k : ℕ, Real.log ‖(1 - q ^ (k + 1))⁻¹‖
        = ∑' k : ℕ, ∑' m : ℕ, a (k, m) := tsum_congr fun k ↦ (hlog_k k).tsum_eq.symm
      _ = ∑' m : ℕ, ∑' k : ℕ, a (k, m) := (ha_summable.tsum_comm (f := fun k m ↦ a (k, m))).symm
      _ = ∑' m : ℕ, (m + 1 : ℝ)⁻¹ * ((cexp (((m + 1 : ℕ) : ℂ) * z) - 1)⁻¹).re :=
          tsum_congr fun m ↦ (hrow_m m).tsum_eq
  have hprod_pos : ∀ k : ℕ, 0 < ‖(1 - q ^ (k + 1))⁻¹‖ := fun k ↦ by
    rw [norm_pos_iff]
    refine inv_ne_zero fun h0 ↦ ?_
    have h1 : ‖q ^ (k + 1)‖ = 1 := by rw [show q ^ (k + 1) = 1 by linear_combination -h0, norm_one]
    have hlt : ‖q ^ (k + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    linarith
  have hq_has : HasProd (fun k : ℕ ↦ 1 - q ^ (k + 1)) (TauCeti.qPochhammerInf q q) := by
    rw [qPochhammerInf_self_eq_tprod_succ hq]
    have hm : Multipliable fun k : ℕ ↦ 1 - q ^ (k + 1) := by
      simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
    exact hm.hasProd
  have hinv_has := hq_has.inv₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  have hnorm_has := Real.hasProd_of_hasSum_log hprod_pos hs_k.hasSum
  have ht1 : Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, ‖(1 - q ^ (k + 1))⁻¹‖) atTop
      (𝓝 ‖(TauCeti.qPochhammerInf q q)⁻¹‖) := by
    simpa only [norm_prod] using (hinv_has.tendsto_prod_nat).norm
  refine ⟨hs_m, ?_⟩
  rw [← hswap]
  exact tendsto_nhds_unique ht1 hnorm_has.tendsto_prod_nat

private lemma re_inv_cexp_sub_one_diff (a psi : ℝ) (ha : 0 < a) :
    (Real.exp a - 1)⁻¹ - ((cexp ((a : ℂ) - I * (psi : ℂ)) - 1)⁻¹).re =
      (Real.exp a * (Real.exp a + 1) * (1 - Real.cos psi)) /
        ((Real.exp a - 1) * ((Real.exp a - 1) ^ 2 + 2 * Real.exp a * (1 - Real.cos psi))) := by
  let E : ℝ := Real.exp a
  let c : ℝ := Real.cos psi
  let s : ℝ := Real.sin psi
  have hE1 : 1 < E := Real.one_lt_exp_iff.mpr ha
  have hexp_eq : cexp ((a : ℂ) - I * (psi : ℂ)) - 1 = ⟨E * c - 1, -(E * s)⟩ := by
    rw [show (a : ℂ) - I * (psi : ℂ) = (a : ℂ) + -(I * (psi : ℂ)) by ring, Complex.exp_add]
    have h1 : cexp (-(I * (psi : ℂ))) = (c : ℂ) - (s : ℂ) * I := by
      rw [show -(I * (psi : ℂ)) = (-(psi : ℂ)) * I by ring, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [c, s]
      ring
    rw [show cexp (a : ℂ) = (E : ℂ) from (Complex.ofReal_exp a).symm, h1]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re]
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_im]
      ring
  have hnormSq : Complex.normSq (cexp ((a : ℂ) - I * (psi : ℂ)) - 1) =
      (E - 1) ^ 2 + 2 * E * (1 - c) := by
    rw [hexp_eq, Complex.normSq_apply]
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq psi
    calc (E * c - 1) * (E * c - 1) + -(E * s) * -(E * s)
        = E ^ 2 * (c ^ 2 + s ^ 2) - 2 * E * c + 1 := by ring
      _ = E ^ 2 * 1 - 2 * E * c + 1 := by rw [hcs]
      _ = (E - 1) ^ 2 + 2 * E * (1 - c) := by ring
  have hre : ((cexp ((a : ℂ) - I * (psi : ℂ)) - 1)⁻¹).re =
      (E * c - 1) / ((E - 1) ^ 2 + 2 * E * (1 - c)) := by
    rw [Complex.inv_re, hnormSq, hexp_eq]
  have hden1 : E - 1 ≠ 0 := by linarith
  have hden2 : (E - 1) ^ 2 + 2 * E * (1 - c) ≠ 0 := by
    have h1c : 0 ≤ 1 - c := sub_nonneg.mpr (Real.cos_le_one psi)
    nlinarith
  rw [hre, ← one_div, div_sub_div _ _ hden1 hden2,
    div_eq_div_iff (mul_ne_zero hden1 hden2) (mul_ne_zero hden1 hden2)]
  ring

private lemma minor_arc_integrand_bound {t θ : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hθ_lo : 2 * t ≤ |θ|) (hθ_hi : |θ| ≤ Real.pi) :
    ‖(TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
      (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹‖ ≤
      ‖(TauCeti.qPochhammerInf (cexp (-(t : ℂ))) (cexp (-(t : ℂ))))⁻¹‖ *
        Real.exp (-(1 / (4 * t))) := by
  let z : ℂ := (t : ℂ) - I * (θ : ℂ)
  have hz : 0 < z.re := by dsimp only [z]; simp [ht0]
  have htz : 0 < ((t : ℂ)).re := by simpa using ht0
  obtain ⟨hsz, heqz⟩ := log_norm_inv_qPochhammerInf_cexp_neg hz
  obtain ⟨hst, heqt⟩ := log_norm_inv_qPochhammerInf_cexp_neg htz
  have hterm_le : ∀ m : ℕ,
      (m + 1 : ℝ)⁻¹ * ((cexp (((m + 1 : ℕ) : ℂ) * z) - 1)⁻¹).re ≤
        (m + 1 : ℝ)⁻¹ * ((cexp (((m + 1 : ℕ) : ℂ) * (t : ℂ)) - 1)⁻¹).re := by
    intro m
    let a : ℝ := ((m + 1 : ℕ) : ℝ) * t
    let psi : ℝ := ((m + 1 : ℕ) : ℝ) * θ
    have ha : 0 < a := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) ht0
    have hre_t : ((cexp (((m + 1 : ℕ) : ℂ) * (t : ℂ)) - 1)⁻¹).re = (Real.exp a - 1)⁻¹ := by
      have hcast : cexp (((m + 1 : ℕ) : ℂ) * (t : ℂ)) - 1 = ((Real.exp a - 1 : ℝ) : ℂ) := by
        rw [show ((m + 1 : ℕ) : ℂ) * (t : ℂ) = (a : ℂ) by dsimp only [a]; push_cast; ring,
          ← Complex.ofReal_exp]
        push_cast; rfl
      rw [hcast, ← Complex.ofReal_inv, Complex.ofReal_re]
    have hdiff := re_inv_cexp_sub_one_diff a psi ha
    have hm_eq : ((m + 1 : ℕ) : ℂ) * z = (a : ℂ) - I * (psi : ℂ) := by
      dsimp only [a, psi, z]; push_cast; ring
    rw [hre_t, hm_eq]
    have h1c : 0 ≤ 1 - Real.cos psi := sub_nonneg.mpr (Real.cos_le_one psi)
    have hE1 : 0 < Real.exp a - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
    have hdiff_nn : 0 ≤ (Real.exp a - 1)⁻¹ - ((cexp ((a : ℂ) - I * (psi : ℂ)) - 1)⁻¹).re := by
      rw [hdiff]; positivity
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hdrop0 : 1 / (4 * t) ≤ (Real.exp t - 1)⁻¹ - ((cexp z - 1)⁻¹).re := by
    rw [show z = (t : ℂ) - I * (θ : ℂ) from rfl, re_inv_cexp_sub_one_diff t θ ht0]
    have hcos_le : Real.cos θ ≤ Real.cos (2 * t) := by
      rw [← Real.cos_abs θ]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩
        ⟨by linarith, hθ_hi⟩ hθ_lo
    have hsin_ge : (5 / 6 : ℝ) * t ≤ Real.sin t := by
      have hsin_cube := Real.sin_ge_sub_cube ht0.le
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hu0_ge : (25 / 18 : ℝ) * t ^ 2 ≤ 1 - Real.cos θ := by
      have h1cos : 1 - Real.cos (2 * t) = 2 * Real.sin t ^ 2 := by
        rw [Real.cos_two_mul, show 1 - (2 * Real.cos t ^ 2 - 1) = 2 * (1 - Real.cos t ^ 2) by ring,
          ← Real.sin_sq]
      have hsq : ((5 / 6 : ℝ) * t) ^ 2 ≤ Real.sin t ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_ge 2
      linarith
    let E : ℝ := Real.exp t
    have hE_ge1 : 1 ≤ E := Real.one_le_exp ht0.le
    have hE_sub_pos : 0 < E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht0)
    have hE_sub_le : E - 1 ≤ (7 / 4 : ℝ) * t := by
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (show (0 : ℝ) ≤ 1 - t by linarith) ht0.le (show (1 - t) + t = 1 by ring)
      simp only [smul_eq_mul, Real.exp_zero, mul_one, mul_zero, zero_add] at hconv
      have he1 : Real.exp 1 ≤ 11 / 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith
    let u0 : ℝ := (25 / 18 : ℝ) * t ^ 2
    let u : ℝ := 1 - Real.cos θ
    have hu0_pos : 0 < u0 := by positivity
    have hmono_u :
        (E * (E + 1) * u0) / ((E - 1) * ((E - 1) ^ 2 + 2 * E * u0)) ≤
          (E * (E + 1) * u) / ((E - 1) * ((E - 1) ^ 2 + 2 * E * u)) := by
      have hd1 : 0 < (E - 1) * ((E - 1) ^ 2 + 2 * E * u0) := by positivity
      have hu_nn : 0 ≤ u := sub_nonneg.mpr (Real.cos_le_one θ)
      have hd2 : 0 < (E - 1) * ((E - 1) ^ 2 + 2 * E * u) :=
        mul_pos hE_sub_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hE_sub_pos) (by positivity))
      rw [div_le_div_iff₀ hd1 hd2]
      have hfac1 : (E - 1) ^ 2 * u0 ≤ (E - 1) ^ 2 * u :=
        mul_le_mul_of_nonneg_left hu0_ge (sq_nonneg _)
      have hfac : u0 * ((E - 1) ^ 2 + 2 * E * u) ≤ u * ((E - 1) ^ 2 + 2 * E * u0) := by
        linarith [show u0 * (2 * E * u) = u * (2 * E * u0) by ring]
      have hpos_e : 0 ≤ E * (E + 1) * (E - 1) := by
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hE_sub_pos.le
      nlinarith [mul_le_mul_of_nonneg_left hfac hpos_e]
    have hlow : 1 / (4 * t) ≤ (E * (E + 1) * u0) / ((E - 1) * ((E - 1) ^ 2 + 2 * E * u0)) := by
      have hd : 0 < (E - 1) * ((E - 1) ^ 2 + 2 * E * u0) := by positivity
      rw [div_le_div_iff₀ (by positivity) hd]
      have hE_sq : (E - 1) ^ 2 ≤ (7 / 4 : ℝ) ^ 2 * t ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ hE_sub_pos.le hE_sub_le 2
      have h2_le : 2 ≤ E + 1 := by linarith
      have hleft : (E - 1) * ((E - 1) ^ 2 + 2 * E * u0) ≤
          (7 / 4 : ℝ) * t * ((7 / 4 : ℝ) ^ 2 * t ^ 2 + 2 * E * u0) :=
        mul_le_mul hE_sub_le (by linarith) (by positivity) (by positivity)
      have h1 : (7 / 4 : ℝ) ^ 2 * t ^ 2 ≤ (441 / 200 : ℝ) * u0 := by
        dsimp only [u0]; nlinarith
      have h2 : (7 / 4 : ℝ) * ((441 / 200 : ℝ) * u0 + 2 * E * u0) ≤ 4 * (E * 2 * u0) := by
        nlinarith [hE_ge1, hu0_pos]
      have h3 : 4 * (E * 2 * u0) ≤ 4 * (E * (E + 1) * u0) := by
        nlinarith [h2_le, hE_ge1, hu0_pos]
      have h4 : (7 / 4 : ℝ) * ((7 / 4 : ℝ) ^ 2 * t ^ 2 + 2 * E * u0) ≤
          4 * (E * (E + 1) * u0) := by linarith
      nlinarith [ht0]
    exact hlow.trans hmono_u
  have hsum_drop :
      ∑' m : ℕ, (m + 1 : ℝ)⁻¹ * ((cexp (((m + 1 : ℕ) : ℂ) * z) - 1)⁻¹).re ≤
        (∑' m : ℕ, (m + 1 : ℝ)⁻¹ * ((cexp (((m + 1 : ℕ) : ℂ) * (t : ℂ)) - 1)⁻¹).re) -
          1 / (4 * t) := by
    rw [hsz.tsum_eq_zero_add, hst.tsum_eq_zero_add]
    have htail : ∑' m : ℕ, ((m + 1 : ℕ) + 1 : ℝ)⁻¹ *
          ((cexp ((((m + 1 : ℕ) + 1 : ℕ) : ℂ) * z) - 1)⁻¹).re ≤
        ∑' m : ℕ, ((m + 1 : ℕ) + 1 : ℝ)⁻¹ *
          ((cexp ((((m + 1 : ℕ) + 1 : ℕ) : ℂ) * (t : ℂ)) - 1)⁻¹).re := by
      refine Summable.tsum_le_tsum (fun m ↦ hterm_le (m + 1)) ?_ ?_
      · exact (summable_nat_add_iff 1).mpr hsz
      · exact (summable_nat_add_iff 1).mpr hst
    have hre_t0 : ((cexp (((0 + 1 : ℕ) : ℂ) * (t : ℂ)) - 1)⁻¹).re = (Real.exp t - 1)⁻¹ := by
      have hcast : cexp (((0 + 1 : ℕ) : ℂ) * (t : ℂ)) - 1 = ((Real.exp t - 1 : ℝ) : ℂ) := by
        simp [← Complex.ofReal_exp]
      rw [hcast, ← Complex.ofReal_inv, Complex.ofReal_re]
    have h0_z : ((0 + 1 : ℕ) : ℝ)⁻¹ * ((cexp (((0 + 1 : ℕ) : ℂ) * z) - 1)⁻¹).re =
        ((cexp z - 1)⁻¹).re := by simp
    have h0_t : ((0 + 1 : ℕ) : ℝ)⁻¹ * ((cexp (((0 + 1 : ℕ) : ℂ) * (t : ℂ)) - 1)⁻¹).re =
        (Real.exp t - 1)⁻¹ := by
      simpa using congrArg (fun x ↦ ((0 + 1 : ℕ) : ℝ)⁻¹ * x) hre_t0
    simp only [Nat.cast_add, Nat.cast_one] at htail ⊢
    linarith
  rw [heqz, heqt, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma minor_arc_integral_le {n : ℕ} (hn : 2 ≤ n) :
    let t := Real.pi / Real.sqrt (6 * (n : ℝ))
    Real.exp (n * t) / (2 * Real.pi) *
        ((∫ θ in (-Real.pi)..(-(2 * t)),
            ‖(TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
              (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹‖) +
          (∫ θ in (2 * t)..Real.pi,
            ‖(TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
              (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹‖)) ≤
      (101 / 170 : ℝ) * t * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
  intro t
  obtain ⟨ht0, ht1, h2t_pi, h8_lt⟩ := param_t_bounds hn
  change 0 < t at ht0
  change t < 1 at ht1
  let f : ℝ → ℝ := fun θ ↦
    ‖(TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
      (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹‖
  have hf_cont : Continuous f := (continuous_inv_qPochhammerInf_cexp_neg ht0).norm
  let M : ℝ := ‖(TauCeti.qPochhammerInf (cexp (-(t : ℂ))) (cexp (-(t : ℂ))))⁻¹‖ *
    Real.exp (-(1 / (4 * t)))
  have hI1 : ∫ θ in (-Real.pi)..(-(2 * t)), f θ ≤ (Real.pi - 2 * t) * M := by
    have hle : -(Real.pi : ℝ) ≤ -(2 * t) := by linarith
    have hm := intervalIntegral.integral_mono_on hle (hf_cont.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) fun θ hθ ↦ minor_arc_integrand_bound ht0 ht1
        (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2])
        (abs_le.mpr ⟨hθ.1, by linarith [hθ.2]⟩)
    exact hm.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have hI2 : ∫ θ in (2 * t)..Real.pi, f θ ≤ (Real.pi - 2 * t) * M := by
    have hm := intervalIntegral.integral_mono_on h2t_pi.le (hf_cont.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) fun θ hθ ↦ minor_arc_integrand_bound ht0 ht1
        (by rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.1)
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    exact hm.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
  have hsum_int : (∫ θ in (-Real.pi)..(-(2 * t)), f θ) + (∫ θ in (2 * t)..Real.pi, f θ) ≤
      2 * Real.pi * M := by
    have hM0 : 0 ≤ M := by positivity
    linarith [mul_le_mul_of_nonneg_right (show 2 * (Real.pi - 2 * t) ≤ 2 * Real.pi by linarith) hM0]
  have hFt : ‖(TauCeti.qPochhammerInf (cexp (-(t : ℂ))) (cexp (-(t : ℂ))))⁻¹‖ ≤
      (101 / 100) * Real.sqrt (t / (2 * Real.pi)) * Real.exp (Real.pi ^ 2 / (6 * t)) := by
    have htC : 0 < ((t : ℂ)).re := by simpa only [Complex.ofReal_re] using ht0
    have hid := QSeries.inv_qPochhammerInf_cexp_neg_eq htC
    have hf1 : ‖((t : ℂ) / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2)‖ =
        Real.sqrt (t / (2 * Real.pi)) := by
      rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real,
        ← Real.sqrt_eq_rpow, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg Real.pi_pos.le]
    have hf2 : ‖cexp ((Real.pi : ℂ) ^ 2 / (6 * (t : ℂ)) - (t : ℂ) / 24)‖ ≤
        Real.exp (Real.pi ^ 2 / (6 * t)) := by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hre : ((Real.pi : ℂ) ^ 2 / (6 * (t : ℂ)) - (t : ℂ) / 24).re =
          Real.pi ^ 2 / (6 * t) - t / 24 := by
        rw [Complex.sub_re,
          show (Real.pi : ℂ) ^ 2 / (6 * (t : ℂ)) = ((Real.pi ^ 2 / (6 * t) : ℝ) : ℂ) by
            push_cast; rfl,
          show (t : ℂ) / 24 = ((t / 24 : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re, Complex.ofReal_re]
      linarith
    have hf3 : ‖(TauCeti.qPochhammerInf (cexp (-4 * (Real.pi : ℂ) ^ 2 / (t : ℂ)))
        (cexp (-4 * (Real.pi : ℂ) ^ 2 / (t : ℂ))))⁻¹‖ ≤ 101 / 100 := by
      refine norm_inv_qPochhammerInf_cexp_neg_four_pi_sq_le ?_
      rw [show 4 * (Real.pi : ℂ) ^ 2 / (t : ℂ) = ((4 * Real.pi ^ 2 / t : ℝ) : ℂ) by
          push_cast; ring, Complex.ofReal_re]
      have h1 : 4 * Real.pi ^ 2 / (5 * t) ≤ 4 * Real.pi ^ 2 / t := by gcongr; linarith
      linarith
    rw [hid, norm_mul, norm_mul, hf1]
    calc Real.sqrt (t / (2 * Real.pi)) *
          ‖cexp ((Real.pi : ℂ) ^ 2 / (6 * (t : ℂ)) - (t : ℂ) / 24)‖ *
          ‖(TauCeti.qPochhammerInf (cexp (-4 * (Real.pi : ℂ) ^ 2 / (t : ℂ)))
            (cexp (-4 * (Real.pi : ℂ) ^ 2 / (t : ℂ))))⁻¹‖
        ≤ Real.sqrt (t / (2 * Real.pi)) * Real.exp (Real.pi ^ 2 / (6 * t)) * (101 / 100) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf2 (Real.sqrt_nonneg _)) hf3
            (norm_nonneg _) (by positivity)
      _ = (101 / 100) * Real.sqrt (t / (2 * Real.pi)) * Real.exp (Real.pi ^ 2 / (6 * t)) := by ring
  have hsqrt_exp : Real.sqrt (t / (2 * Real.pi)) * Real.exp (-(1 / (4 * t))) ≤
      (10 / 17 : ℝ) * t := by
    have h12t : 1 / (2 * t) ≤ Real.exp (1 / (2 * t)) := by
      linarith [Real.add_one_le_exp (1 / (2 * t))]
    have hsq_bound : Real.exp (-(1 / (4 * t))) ≤ Real.sqrt (2 * t) := by
      have hinv : Real.exp (-(1 / (2 * t))) ≤ 2 * t := by
        rw [Real.exp_neg]
        exact (inv_anti₀ (by positivity) h12t).trans_eq (by rw [one_div, inv_inv])
      have hsq : Real.exp (-(1 / (4 * t))) ^ 2 = Real.exp (-(1 / (2 * t))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [← Real.sqrt_sq (Real.exp_pos _).le, hsq]
      exact Real.sqrt_le_sqrt hinv
    have hpi_sqrt : (17 / 10 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt' (by norm_num)]
      linarith [Real.pi_gt_three]
    calc Real.sqrt (t / (2 * Real.pi)) * Real.exp (-(1 / (4 * t)))
        ≤ Real.sqrt (t / (2 * Real.pi)) * Real.sqrt (2 * t) :=
          mul_le_mul_of_nonneg_left hsq_bound (Real.sqrt_nonneg _)
      _ = t / Real.sqrt Real.pi := by
          rw [← Real.sqrt_mul (by positivity),
            show t / (2 * Real.pi) * (2 * t) = t ^ 2 / Real.pi by field_simp,
            Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht0.le]
      _ ≤ t / (17 / 10 : ℝ) := div_le_div_of_nonneg_left ht0.le (by norm_num) hpi_sqrt
      _ = (10 / 17 : ℝ) * t := by ring
  have hexp_eq := exp_nt_add_pi_sq_div_six_t (by omega : 1 ≤ n)
  change Real.exp (n * t) * Real.exp (Real.pi ^ 2 / (6 * t)) =
    Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) at hexp_eq
  calc Real.exp (n * t) / (2 * Real.pi) *
        ((∫ θ in (-Real.pi)..(-(2 * t)), f θ) + (∫ θ in (2 * t)..Real.pi, f θ))
      ≤ Real.exp (n * t) / (2 * Real.pi) * (2 * Real.pi * M) :=
        mul_le_mul_of_nonneg_left hsum_int (by positivity)
    _ = Real.exp (n * t) * M := by field_simp [Real.pi_ne_zero]
    _ ≤ Real.exp (n * t) *
          (((101 / 100) * Real.sqrt (t / (2 * Real.pi)) * Real.exp (Real.pi ^ 2 / (6 * t))) *
            Real.exp (-(1 / (4 * t)))) := by
        dsimp only [M]; gcongr
    _ = (101 / 100) * (Real.sqrt (t / (2 * Real.pi)) * Real.exp (-(1 / (4 * t)))) *
          (Real.exp (n * t) * Real.exp (Real.pi ^ 2 / (6 * t))) := by ring
    _ ≤ (101 / 100) * ((10 / 17 : ℝ) * t) *
          Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
        rw [hexp_eq]; gcongr
    _ = (101 / 170 : ℝ) * t * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by ring

/-- **Apostol's upper bound for the partition function**: for every integer `n ≥ 1`,
`p(n) < (π / √(6n)) * exp (π √(2n / 3))`. -/
theorem card_partition_lt_pi_div_sqrt_mul_exp {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card n.Partition : ℝ) <
      Real.pi / Real.sqrt (6 * (n : ℝ)) *
        Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1 : Fintype.card (1 : ℕ).Partition = 1 := Fintype.card_unique
    rw [h1]
    simp only [Nat.cast_one, mul_one]
    have hsqrt6_lt : Real.sqrt 6 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hdiv_gt : 1 < Real.pi / Real.sqrt 6 :=
      (one_lt_div (Real.sqrt_pos.mpr (by norm_num))).mpr (hsqrt6_lt.trans Real.pi_gt_three)
    have hexp_gt : 1 < Real.exp (Real.pi * Real.sqrt (2 / 3)) :=
      Real.one_lt_exp_iff.mpr (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num)))
    calc (1 : ℝ) < Real.pi / Real.sqrt 6 := hdiv_gt
      _ = (Real.pi / Real.sqrt 6) * 1 := (mul_one _).symm
      _ < Real.pi / Real.sqrt 6 * Real.exp (Real.pi * Real.sqrt (2 / 3)) :=
          mul_lt_mul_of_pos_left hexp_gt (by positivity)
  · have hn2' : 2 ≤ n := hn2
    obtain ⟨ht0, _, _, _⟩ := param_t_bounds hn2'
    change 0 < Real.pi / Real.sqrt (6 * (n : ℝ)) at ht0
    let t := Real.pi / Real.sqrt (6 * (n : ℝ))
    let f : ℝ → ℝ := fun θ ↦
      ‖(TauCeti.qPochhammerInf (cexp (-((t : ℂ) - I * (θ : ℂ))))
        (cexp (-((t : ℂ) - I * (θ : ℂ)))))⁻¹‖
    have hf_cont : Continuous f := (continuous_inv_qPochhammerInf_cexp_neg ht0).norm
    have hsplit : ∫ θ in (-Real.pi)..Real.pi, f θ =
        (∫ θ in (-Real.pi)..(-(2 * t)), f θ) +
          (∫ θ in (-(2 * t))..(2 * t), f θ) +
          (∫ θ in (2 * t)..Real.pi, f θ) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (-Real.pi) (-(2 * t)) (μ := volume))
        (hf_cont.intervalIntegrable (-(2 * t)) (2 * t) (μ := volume))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (-Real.pi) (2 * t) (μ := volume))
        (hf_cont.intervalIntegrable (2 * t) Real.pi (μ := volume))
      linarith
    have hf_four := boltzmann_fourier_upper_bound ht0 n
    change (Fintype.card n.Partition : ℝ) ≤ Real.exp (n * t) / (2 * Real.pi) *
      ∫ θ in (-Real.pi)..Real.pi, f θ at hf_four
    have hmaj : Real.exp (n * t) / (2 * Real.pi) * ∫ θ in (-(2 * t))..(2 * t), f θ ≤
        (101 / 300 : ℝ) * t * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) :=
      major_arc_integral_le hn2'
    have hmin : Real.exp (n * t) / (2 * Real.pi) *
          ((∫ θ in (-Real.pi)..(-(2 * t)), f θ) + (∫ θ in (2 * t)..Real.pi, f θ)) ≤
        (101 / 170 : ℝ) * t * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) :=
      minor_arc_integral_le hn2'
    have htot : (Fintype.card n.Partition : ℝ) ≤
        ((101 / 300 : ℝ) + 101 / 170) * t *
          Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
      calc (Fintype.card n.Partition : ℝ)
          ≤ Real.exp (n * t) / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, f θ := hf_four
        _ = Real.exp (n * t) / (2 * Real.pi) * (∫ θ in (-(2 * t))..(2 * t), f θ) +
              Real.exp (n * t) / (2 * Real.pi) *
                ((∫ θ in (-Real.pi)..(-(2 * t)), f θ) + (∫ θ in (2 * t)..Real.pi, f θ)) := by
            rw [hsplit]; ring
        _ ≤ (101 / 300 : ℝ) * t * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) +
              (101 / 170 : ℝ) * t * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) :=
            _root_.add_le_add hmaj hmin
        _ = ((101 / 300 : ℝ) + 101 / 170) * t *
              Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by ring
    have hconst_lt : ((101 / 300 : ℝ) + 101 / 170) * t *
          Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) <
        t * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) := by
      have hpos : 0 < t * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) :=
        mul_pos ht0 (Real.exp_pos _)
      have hc : (101 / 300 : ℝ) + 101 / 170 < 1 := by norm_num
      linarith [mul_lt_mul_of_pos_right hc hpos]
    exact htot.trans_lt hconst_lt

/-! ### Small-n Concrete Bounds and Sharpness Witness -/

private lemma filter_pentagonal_le_four (n : ℕ) (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    (Finset.Icc (-(n : ℤ)) n).filter (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n) = {-1, 1} := by
  have hp1 : pentagonal 1 = 1 := by simp [pentagonal_def]
  have hpm1 : pentagonal (-1) = 2 := by simp [pentagonal_def]
  have hp2 : pentagonal 2 = 5 := by simp [pentagonal_def]
  have hpm2 : pentagonal (-2) = 7 := by simp [pentagonal_def]
  have hp3 : pentagonal 3 = 12 := by simp [pentagonal_def]
  have hpm3 : pentagonal (-3) = 15 := by simp [pentagonal_def]
  have hp4 : pentagonal 4 = 22 := by simp [pentagonal_def]
  have hpm4 : pentagonal (-4) = 26 := by simp [pentagonal_def]
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ⟨⟨hklo, hkhi⟩, hne, hle⟩
    have hlo : (-4 : ℤ) ≤ k := by omega
    have hhi : k ≤ 4 := by omega
    interval_cases k
    all_goals first | exact Or.inl rfl | exact Or.inr rfl | omega
  · rintro (rfl | rfl)
    · refine ⟨⟨by omega, by omega⟩, by decide, ?_⟩; omega
    · refine ⟨⟨by omega, by omega⟩, by decide, ?_⟩; omega

private lemma filter_pentagonal_five :
    (Finset.Icc (-((5 : ℕ) : ℤ)) ((5 : ℕ) : ℤ)).filter
        (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ 5) = {-1, 1, 2} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ⟨⟨_, _⟩, hne, hle⟩
    interval_cases k <;> simp_all [pentagonal_def]
  · rintro (rfl | rfl | rfl) <;> refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩ <;>
      simp [pentagonal_def]

/-- Concrete small-`n` witness recording `p(0)..p(5)` (`1, 1, 2, 3, 5, 7`), the strict
sub-Fibonacci gap at `n = 3` (`p(5) = 7 < 8 = p(4) + p(3)`), the range-sum bound at `n = 3`
(`p(3) = 3 < 4 = ∑ j ∈ Finset.range 3, p(j)`), sharpness of `3 ≤ n` at `n = 2`
(`p(2) = 2 = ∑ j ∈ Finset.range 2, p(j)`), and Apostol's bound at `n = 1` and `n = 5`. -/
theorem card_partition_bounds_witness :
    Fintype.card (Nat.Partition 0) = 1 ∧
      Fintype.card (Nat.Partition 1) = 1 ∧
      Fintype.card (Nat.Partition 2) = 2 ∧
      Fintype.card (Nat.Partition 3) = 3 ∧
      Fintype.card (Nat.Partition 4) = 5 ∧
      Fintype.card (Nat.Partition 5) = 7 ∧
      Fintype.card (Nat.Partition 5) <
        Fintype.card (Nat.Partition 4) + Fintype.card (Nat.Partition 3) ∧
      Fintype.card (Nat.Partition 3) <
        ∑ j ∈ Finset.range 3, Fintype.card (Nat.Partition j) ∧
      Fintype.card (Nat.Partition 2) =
        ∑ j ∈ Finset.range 2, Fintype.card (Nat.Partition j) ∧
      (Fintype.card (Nat.Partition 1) : ℝ) <
        Real.pi / Real.sqrt (6 * 1) * Real.exp (Real.pi * Real.sqrt (2 * 1 / 3)) ∧
      (Fintype.card (Nat.Partition 5) : ℝ) <
        Real.pi / Real.sqrt (6 * 5) * Real.exp (Real.pi * Real.sqrt (2 * 5 / 3)) := by
  have hp0 : Fintype.card (Nat.Partition 0) = 1 := Fintype.card_unique
  have hp1 : Fintype.card (Nat.Partition 1) = 1 := Fintype.card_unique
  have hpm1 : pentagonal (-1) = 2 := by simp [pentagonal_def]
  have hp1_val : pentagonal 1 = 1 := by simp [pentagonal_def]
  have hp2_val : pentagonal 2 = 5 := by simp [pentagonal_def]
  have he_m1 : (Int.negOnePow (-1 - 1) : ℤ) = 1 := by decide
  have he_1 : (Int.negOnePow (1 - 1) : ℤ) = 1 := by decide
  have he_2 : (Int.negOnePow (2 - 1) : ℤ) = -1 := by decide
  have hp2 : Fintype.card (Nat.Partition 2) = 2 := by
    have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 2) (by decide)
    rw [filter_pentagonal_le_four 2 (by decide) (by decide),
      Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1), hpm1, hp1_val, he_m1, he_1] at h
    simp only [Nat.sub_self, show 2 - 1 = 1 by decide, hp0, hp1] at h
    omega
  have hp3 : Fintype.card (Nat.Partition 3) = 3 := by
    have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 3) (by decide)
    rw [filter_pentagonal_le_four 3 (by decide) (by decide),
      Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1), hpm1, hp1_val, he_m1, he_1] at h
    simp only [show 3 - 2 = 1 by decide, show 3 - 1 = 2 by decide, hp1, hp2] at h
    omega
  have hp4 : Fintype.card (Nat.Partition 4) = 5 := by
    have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 4) (by decide)
    rw [filter_pentagonal_le_four 4 (by decide) (by decide),
      Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1), hpm1, hp1_val, he_m1, he_1] at h
    simp only [show 4 - 2 = 2 by decide, show 4 - 1 = 3 by decide, hp2, hp3] at h
    omega
  have hp5 : Fintype.card (Nat.Partition 5) = 7 := by
    have h := Nat.Partition.card_partition_eq_sum_pentagonal (n := 5) (by decide)
    rw [filter_pentagonal_five,
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({1, 2} : Finset ℤ)),
      Finset.sum_pair (by decide : (1 : ℤ) ≠ 2), hpm1, hp1_val, hp2_val, he_m1, he_1, he_2] at h
    simp only [show 5 - 2 = 3 by decide, show 5 - 1 = 4 by decide, Nat.sub_self,
      hp3, hp4, hp0] at h
    omega
  refine ⟨hp0, hp1, hp2, hp3, hp4, hp5, by omega, ?_, ?_, ?_, ?_⟩
  · simp [Finset.sum_range_succ, hp2, hp3]
  · simp [Finset.sum_range_succ, hp2]
  · simpa using card_partition_lt_pi_div_sqrt_mul_exp (n := 1) le_rfl
  · simpa using card_partition_lt_pi_div_sqrt_mul_exp (n := 5) (by decide)

end Nat
