/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Bergman

import PaperLib.Analysis.Complex.AnalyticBesov.Duality
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Taylor Coefficient Criterion for Bergman Spaces $A^p(\mathbb{D})$

Establishes the Buckley--Koskela--Vukoti\'c Taylor coefficient characterization for holomorphic
power series $f(z) = \sum_{n=0}^{\infty} a_n z^n$ with nonnegative real coefficients $a_n \ge 0$
in the Bergman spaces $A^p(\mathbb{D})$ ($1 < p < \infty$, equipped with normalized area measure
`Complex.diskAreaMeasure`): if $(a_n)$ is globally monotonic or satisfies dyadic-block monotonicity
and comparability (`Complex.IsDyadicBlockComparable`), then $f \in L^p(\mathbb{D}, \mathrm{d}A)$
if and only if $\sum_{n=0}^{\infty} (n + 1)^{p - 3} a_n^p < \infty$.

## Main declarations

* `Complex.IsDyadicBlockComparable`, `Complex.isDyadicBlockComparable_def`,
  `Complex.isDyadicBlockComparable_iff`, `Complex.IsDyadicBlockComparable.mono`:
  dyadic-block monotonicity and comparability predicate on blocks $[2^k, 2^{k+1})$.
* `Complex.summable_rpow_mul_pow_of_memLp_tsum`:
  forward direction ($f \in L^p(\mathbb{D}, \mathrm{d}A) \implies
  \sum (n+1)^{p-3} a_n^p < \infty$).
* `Complex.memLp_tsum_of_summable_rpow_mul_pow`:
  converse direction ($\sum (n+1)^{p-3} a_n^p < \infty$ implies convergence on $\mathbb{D}$,
  holomorphicity on $\mathbb{D}$, and $f \in L^p(\mathbb{D}, \mathrm{d}A)$).
* `Complex.memLp_tsum_iff_summable_rpow_mul_pow`:
  combined equivalence characterizing $L^p(\mathbb{D}, \mathrm{d}A)$-membership of power series
  with nonnegative globally monotonic or dyadic-block comparable coefficients.
* `Complex.memLp_tsum_pow_iff`:
  sharpness witness showing $\sum_{n=0}^{\infty} z^n \in L^p(\mathbb{D}, \mathrm{d}A)$ if and
  only if $p < 2$ (for $1 < p < \infty$).

## Source correspondence

* Buckley, Koskela, and Vukoti\'c (1999), *Fractional integration, differentiation, and weighted
  Bergman spaces*, Math. Proc. Cambridge Philos. Soc. 126(2), Proposition 2.4.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

/-! ### Dyadic Block Comparability -/

/-- A sequence `a : ℕ → ℝ` is *dyadic-block comparable* with constant `C` if on every dyadic block
$B_k = [2^k, 2^{k+1})$ ($k \in \mathbb{N}$), the restriction of `a` to $B_k$ is monotonic
(nondecreasing or nonincreasing) and satisfies $a_m \le C a_n$ for all $m, n \in B_k$. -/
def IsDyadicBlockComparable (a : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ k : ℕ,
    (MonotoneOn a (Set.Ico (2 ^ k) (2 ^ (k + 1))) ∨
      AntitoneOn a (Set.Ico (2 ^ k) (2 ^ (k + 1)))) ∧
    ∀ n ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)), ∀ m ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)),
      a m ≤ C * a n

/-- Definitional expansion of `Complex.IsDyadicBlockComparable`. -/
theorem isDyadicBlockComparable_def (a : ℕ → ℝ) (C : ℝ) :
    IsDyadicBlockComparable a C ↔
      ∀ k : ℕ,
        (MonotoneOn a (Set.Ico (2 ^ k) (2 ^ (k + 1))) ∨
          AntitoneOn a (Set.Ico (2 ^ k) (2 ^ (k + 1)))) ∧
        ∀ n ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)), ∀ m ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)),
          a m ≤ C * a n :=
  Iff.rfl

/-- Characterization of `Complex.IsDyadicBlockComparable` in `simp`-normal form. -/
@[simp]
theorem isDyadicBlockComparable_iff (a : ℕ → ℝ) (C : ℝ) :
    IsDyadicBlockComparable a C ↔
      ∀ k : ℕ,
        (MonotoneOn a (Set.Ico (2 ^ k) (2 ^ (k + 1))) ∨
          AntitoneOn a (Set.Ico (2 ^ k) (2 ^ (k + 1)))) ∧
        ∀ n, 2 ^ k ≤ n → n < 2 ^ (k + 1) →
          ∀ m, 2 ^ k ≤ m → m < 2 ^ (k + 1) → a m ≤ C * a n := by
  simp [IsDyadicBlockComparable]

/-- Increasing the comparability constant preserves `Complex.IsDyadicBlockComparable` for
nonnegative sequences. -/
theorem IsDyadicBlockComparable.mono {a : ℕ → ℝ} {C C' : ℝ} (h : IsDyadicBlockComparable a C)
    (ha : ∀ n, 0 ≤ a n) (hCC' : C ≤ C') : IsDyadicBlockComparable a C' := fun k ↦
  ⟨(h k).1, fun n hn m hm ↦ ((h k).2 n hn m hm).trans (mul_le_mul_of_nonneg_right hCC' (ha n))⟩

/-! ### Elementary Dyadic, Hölder, and Power-Series Helpers -/

section Helpers

private lemma rpow_pow_eq {x : ℝ} (hx : 0 ≤ x) (y : ℝ) (k : ℕ) : (x ^ k) ^ y = (x ^ y) ^ k := by
  rw [← Real.rpow_natCast x k, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]

private lemma two_rpow_pow_mul (a b : ℝ) (k : ℕ) :
    ((2 : ℝ) ^ a) ^ k * ((2 : ℝ) ^ b) ^ k = ((2 : ℝ) ^ (a + b)) ^ k := by
  rw [← mul_pow, ← Real.rpow_add zero_lt_two]

private lemma two_rpow_pow_rpow (a b : ℝ) (k : ℕ) :
    (((2 : ℝ) ^ a) ^ k) ^ b = ((2 : ℝ) ^ (a * b)) ^ k := by
  rw [rpow_pow_eq (by positivity), ← Real.rpow_mul zero_le_two]

private lemma card_dyadicBlock (k : ℕ) :
    ((Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1))).card : ℝ) = (2 : ℝ) ^ k := by
  rw [Nat.card_Ico, show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ]; omega]; norm_cast

private lemma dyadic_rpow_succ_bounds {q : ℝ} {k n : ℕ}
    (hn : n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1))) :
    min 1 ((2 : ℝ) ^ q) * ((2 : ℝ) ^ q) ^ k ≤ (n + 1 : ℝ) ^ q ∧
      (n + 1 : ℝ) ^ q ≤ max 1 ((2 : ℝ) ^ q) * ((2 : ℝ) ^ q) ^ k := by
  rw [Finset.mem_Ico] at hn
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  set u : ℝ := (n + 1 : ℝ) / (2 : ℝ) ^ k
  have hu1 : 1 ≤ u := (one_le_div h2k).mpr (by exact_mod_cast le_trans hn.1 (Nat.le_succ n))
  have hu2 : u ≤ 2 := (div_le_iff₀ h2k).mpr <| by
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hn.2
    simpa [pow_succ, mul_comm] using h2
  rw [show (n + 1 : ℝ) ^ q = u ^ q * ((2 : ℝ) ^ q) ^ k by
    rw [← rpow_pow_eq zero_le_two, ← Real.mul_rpow (by positivity) h2k.le,
      div_mul_cancel₀ _ h2k.ne']]
  constructor <;> refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  · by_cases hq : 0 ≤ q
    · exact (min_le_left _ _).trans <| by
        rw [← Real.one_rpow q]; exact Real.rpow_le_rpow zero_le_one hu1 hq
    · exact (min_le_right _ _).trans <|
        Real.rpow_le_rpow_of_nonpos (by positivity) hu2 (le_of_not_ge hq)
  · by_cases hq : 0 ≤ q
    · exact (Real.rpow_le_rpow (by positivity) hu2 hq).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hu1 (le_of_not_ge hq)).trans <| by
        rw [Real.one_rpow]; exact le_max_left _ _

private lemma sum_range_pow_two_eq {α : Type*} [AddCommMonoid α] (g : ℕ → α) (K : ℕ) :
    ∑ n ∈ Finset.range (2 ^ K), g n =
      g 0 + ∑ k ∈ Finset.range K, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), g n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive g (Nat.zero_le (2 ^ K))
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))).symm

private lemma summable_of_dyadic_blocks {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hdy : Summable fun k : ℕ ↦ ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), g n) : Summable g :=
  summable_of_sum_range_le hg
    (c := g 0 + ∑' k : ℕ, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), g n) fun N ↦
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono Nat.lt_two_pow_self.le)
      fun _ _ _ ↦ hg _).trans_eq (sum_range_pow_two_eq g N)).trans <|
      add_le_add_right
        (hdy.sum_le_tsum (Finset.range N) fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hg _) _

private lemma summable_dyadic_blocks_of_summable {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hsum : Summable g) :
    Summable fun k : ℕ ↦ ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), g n :=
  summable_of_sum_range_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hg _) (c := ∑' n, g n) fun K ↦
    ((le_add_of_nonneg_left (hg 0)).trans_eq (sum_range_pow_two_eq g K).symm).trans
      (hsum.sum_le_tsum (Finset.range (2 ^ K)) fun _ _ ↦ hg _)

private lemma rpow_add_le_two_rpow_mul_add {p u v : ℝ} (hp : 0 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ p ≤ (2 : ℝ) ^ p * (u ^ p + v ^ p) :=
  ((Real.rpow_le_rpow (add_nonneg hu hv) (by linarith [le_max_left u v, le_max_right u v])
    hp.le).trans_eq (Real.mul_rpow zero_le_two (le_trans hu (le_max_left u v)))).trans <| by
      gcongr
      rcases le_total u v with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hu p)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hv p)

private lemma rpow_sum_mul_le_of_holder {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 1 < p)
    (u v : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) :
    (∑ i ∈ s, u i * v i) ^ p ≤
      (∑ i ∈ s, u i ^ p) * (∑ i ∈ s, v i ^ (p / (p - 1))) ^ (p - 1) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]; refine ⟨hp, ?_⟩
    dsimp only [q]; field_simp [hp0.ne', hp1.ne']; ring
  have hu_nn : 0 ≤ ∑ i ∈ s, u i ^ p := Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hu i hi) p
  have hv_nn : 0 ≤ ∑ i ∈ s, v i ^ q := Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hv i hi) q
  exact ((Real.rpow_le_rpow (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hu i hi) (hv i hi))
    (Real.inner_le_Lp_mul_Lq_of_nonneg s hpq hu hv) hp0.le).trans_eq
    (Real.mul_rpow (Real.rpow_nonneg hu_nn _) (Real.rpow_nonneg hv_nn _))).trans_eq <| by
      rw [← Real.rpow_mul hu_nn, one_div_mul_cancel hp0.ne', Real.rpow_one, ← Real.rpow_mul hv_nn]
      congr 2; dsimp only [q]; field_simp [hp0.ne', hp1.ne']

private lemma sum_range_pow_le_of_one_lt {ρ : ℝ} (hρ : 1 < ρ) (m : ℕ) :
    ∑ k ∈ Finset.range m, ρ ^ k ≤ (ρ - 1)⁻¹ * ρ ^ m := by
  rw [geom_sum_eq hρ.ne', div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (sub_pos.mpr hρ).le)

private lemma sum_filter_ge_pow_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (s : Finset ℕ) (k : ℕ) :
    ∑ m ∈ s.filter (k ≤ ·), r ^ m ≤ (1 - r)⁻¹ * r ^ k := by
  have hsum : Summable fun j : ℕ ↦ r ^ (k + j) := by
    simpa [pow_add] using (summable_geometric_of_lt_one hr0 hr1).mul_left (r ^ k)
  let t : Finset ℕ := (s.filter (k ≤ ·)).image fun m : ℕ ↦ m - k
  have hbij : ∑ m ∈ s.filter (k ≤ ·), r ^ m = ∑ j ∈ t, r ^ (k + j) :=
    Finset.sum_nbij (fun m ↦ m - k) (fun _ hm ↦ Finset.mem_image_of_mem _ hm)
      (fun _ hx _ hy hxy ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy; dsimp only at hxy; omega)
      (fun _ hj ↦ by
        rw [Finset.mem_coe, Finset.mem_image] at hj
        rcases hj with ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩)
      (fun _ hm ↦ by rw [Finset.mem_filter] at hm; rw [Nat.add_sub_of_le hm.2])
  rw [hbij]
  exact (hsum.sum_le_tsum t fun _ _ ↦ pow_nonneg hr0 _).trans_eq <| by
    simp_rw [pow_add]; rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, mul_comm]

private lemma sum_mul_sum_filter_comm (M K : ℕ) (P : ℕ → ℕ → Prop)
    [∀ m k, Decidable (P m k)] (w v : ℕ → ℝ) :
    ∑ m ∈ Finset.range M, w m * ∑ k ∈ (Finset.range K).filter (P m), v k =
      ∑ k ∈ Finset.range K, v k * ∑ m ∈ (Finset.range M).filter (fun m ↦ P m k), w m := by
  simp_rw [Finset.mul_sum, Finset.sum_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by
    by_cases h : P m k <;> simp [h, mul_comm]

private lemma tsum_dyadic_schur_rpow_le {c : ℕ → ℝ} {p A B δ C₁ C₂ : ℝ}
    (P : ℕ → ℕ → Prop) [∀ m k, Decidable (P m k)]
    (hc : ∀ k, 0 ≤ c k) (hp : 1 < p) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hrow : ∀ m K, ∑ k ∈ (Finset.range K).filter (P m),
      ((2 : ℝ) ^ (p / (p - 1) * δ)) ^ k ≤ C₁ * ((2 : ℝ) ^ (p / (p - 1) * δ)) ^ m)
    (hcol : ∀ k M, ∑ m ∈ (Finset.range M).filter (fun m ↦ P m k),
      ((2 : ℝ) ^ (A + p * δ)) ^ m ≤ C₂ * ((2 : ℝ) ^ (A + p * δ)) ^ k)
    (hcsum : Summable fun k : ℕ ↦ ((2 : ℝ) ^ (A + p * B)) ^ k * (c k) ^ p) (K : ℕ) :
    ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ A) ^ m *
      (∑ k ∈ (Finset.range K).filter (P m), c k * ((2 : ℝ) ^ B) ^ k) ^ p) ≤
      ENNReal.ofReal (C₁ ^ (p - 1) * C₂ *
        ∑' k : ℕ, ((2 : ℝ) ^ (A + p * B)) ^ k * (c k) ^ p) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set q : ℝ := p / (p - 1)
  have hqp : q * δ * (p - 1) = p * δ := by dsimp only [q]; field_simp [hp1.ne']
  refine ENNReal.tsum_le_of_sum_range_le fun M ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ mul_nonneg (by positivity) (Real.rpow_nonneg
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) (by positivity)) p)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hterm : ∀ m : ℕ,
      (∑ k ∈ (Finset.range K).filter (P m), c k * ((2 : ℝ) ^ B) ^ k) ^ p ≤
        C₁ ^ (p - 1) * ((2 : ℝ) ^ (p * δ)) ^ m *
          ∑ k ∈ (Finset.range K).filter (P m),
            (c k) ^ p * ((2 : ℝ) ^ (p * (B - δ))) ^ k := fun m ↦ by
    let s := (Finset.range K).filter (P m)
    rw [show ∑ k ∈ s, c k * ((2 : ℝ) ^ B) ^ k =
        ∑ k ∈ s, (c k * ((2 : ℝ) ^ (B - δ)) ^ k) * ((2 : ℝ) ^ δ) ^ k from
      Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_assoc, two_rpow_pow_mul, show (B - δ) + δ = B by ring]]
    have hhold := rpow_sum_mul_le_of_holder s hp
      (fun k ↦ c k * ((2 : ℝ) ^ (B - δ)) ^ k) (fun k ↦ ((2 : ℝ) ^ δ) ^ k)
      (fun k _ ↦ mul_nonneg (hc k) (by positivity)) (fun _ _ ↦ by positivity)
    rw [show ∑ k ∈ s, (c k * ((2 : ℝ) ^ (B - δ)) ^ k) ^ p =
        ∑ k ∈ s, (c k) ^ p * ((2 : ℝ) ^ (p * (B - δ))) ^ k from
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Real.mul_rpow (hc k) (by positivity), two_rpow_pow_rpow, mul_comm (B - δ) p]] at hhold
    have h2 : (∑ k ∈ s, (((2 : ℝ) ^ δ) ^ k) ^ q) ^ (p - 1) ≤
        C₁ ^ (p - 1) * ((2 : ℝ) ^ (p * δ)) ^ m := by
      simp_rw [two_rpow_pow_rpow, mul_comm δ q]
      exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) (hrow m K)
        hp1.le).trans_eq <| by
          rw [Real.mul_rpow hC₁.le (by positivity), two_rpow_pow_rpow, hqp]
    have hnn := Finset.sum_nonneg (s := s) fun k _ ↦
      mul_nonneg (Real.rpow_nonneg (hc k) p) (show 0 ≤ ((2 : ℝ) ^ (p * (B - δ))) ^ k by positivity)
    exact (hhold.trans (mul_le_mul_of_nonneg_left h2 hnn)).trans_eq (by ring)
  calc ∑ m ∈ Finset.range M, ((2 : ℝ) ^ A) ^ m *
          (∑ k ∈ (Finset.range K).filter (P m), c k * ((2 : ℝ) ^ B) ^ k) ^ p
      ≤ C₁ ^ (p - 1) * ∑ m ∈ Finset.range M, ((2 : ℝ) ^ (A + p * δ)) ^ m *
          ∑ k ∈ (Finset.range K).filter (P m), (c k) ^ p * ((2 : ℝ) ^ (p * (B - δ))) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ ↦
          (mul_le_mul_of_nonneg_left (hterm m) (by positivity)).trans_eq ?_
        rw [← two_rpow_pow_mul A (p * δ) m]; ring
    _ = C₁ ^ (p - 1) * ∑ k ∈ Finset.range K, ((c k) ^ p * ((2 : ℝ) ^ (p * (B - δ))) ^ k) *
          ∑ m ∈ (Finset.range M).filter (fun m ↦ P m k), ((2 : ℝ) ^ (A + p * δ)) ^ m := by
        rw [sum_mul_sum_filter_comm M K P]
    _ ≤ C₁ ^ (p - 1) * (C₂ * ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (A + p * B)) ^ k * (c k) ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦
          (mul_le_mul_of_nonneg_left (hcol k M)
            (mul_nonneg (Real.rpow_nonneg (hc k) p) (by positivity))).trans_eq ?_
        have hp' : ((2 : ℝ) ^ (p * (B - δ))) ^ k * ((2 : ℝ) ^ (A + p * δ)) ^ k =
            ((2 : ℝ) ^ (A + p * B)) ^ k := by
          rw [two_rpow_pow_mul, show p * (B - δ) + (A + p * δ) = A + p * B by ring]
        rw [← hp']; ring
    _ ≤ C₁ ^ (p - 1) * C₂ * ∑' k : ℕ, ((2 : ℝ) ^ (A + p * B)) ^ k * (c k) ^ p := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcsum.sum_le_tsum (Finset.range K) fun k _ ↦
          mul_nonneg (by positivity) (Real.rpow_nonneg (hc k) p)) (by positivity)

private lemma tsum_dyadic_le_filter_rpow_le {c : ℕ → ℝ} {p A : ℝ} (B : ℝ)
    (hc : ∀ k, 0 ≤ c k) (hp : 1 < p) (hA : A < 0)
    (hcsum : Summable fun k : ℕ ↦ ((2 : ℝ) ^ (A + p * B)) ^ k * (c k) ^ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ,
      ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ A) ^ m *
        (∑ k ∈ (Finset.range K).filter (· ≤ m), c k * ((2 : ℝ) ^ B) ^ k) ^ p) ≤
        ENNReal.ofReal (C * ∑' k : ℕ, ((2 : ℝ) ^ (A + p * B)) ^ k * (c k) ^ p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  set δ : ℝ := -A / (2 * p)
  set ρ : ℝ := (2 : ℝ) ^ (p / (p - 1) * δ)
  have hρ : 1 < ρ := Real.one_lt_rpow one_lt_two
    (mul_pos (div_pos hp0 (sub_pos.mpr hp)) (div_pos (neg_pos.mpr hA) (by positivity)))
  have hAδ : A + p * δ = A / 2 := by dsimp only [δ]; field_simp [hp0.ne']; ring
  set r : ℝ := (2 : ℝ) ^ (A + p * δ)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hC₁ : 0 < ρ / (ρ - 1) := div_pos (lt_trans zero_lt_one hρ) (sub_pos.mpr hρ)
  have hC₂ : 0 < (1 - r)⁻¹ := inv_pos.mpr (sub_pos.mpr hr)
  refine ⟨(ρ / (ρ - 1)) ^ (p - 1) * (1 - r)⁻¹, mul_pos (Real.rpow_pos_of_pos hC₁ _) hC₂,
    tsum_dyadic_schur_rpow_le (δ := δ) (fun m k ↦ k ≤ m) hc hp hC₁ hC₂
      (fun m K ↦ ?_) (fun k M ↦ ?_) hcsum⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        rw [Finset.mem_filter] at hk; rw [Finset.mem_range]; omega)
        fun _ _ _ ↦ by positivity).trans <|
      (sum_range_pow_le_of_one_lt hρ (m + 1)).trans_eq (by rw [pow_succ]; ring)
  · exact sum_filter_ge_pow_le_of_lt_one (by positivity) hr (Finset.range M) k

private lemma tsum_dyadic_gt_filter_rpow_le {c : ℕ → ℝ} {p A : ℝ} (B : ℝ)
    (hc : ∀ k, 0 ≤ c k) (hp : 1 < p) (hA : 0 < A)
    (hcsum : Summable fun k : ℕ ↦ ((2 : ℝ) ^ (A + p * B)) ^ k * (c k) ^ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ,
      ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ A) ^ m *
        (∑ k ∈ (Finset.range K).filter (m < ·), c k * ((2 : ℝ) ^ B) ^ k) ^ p) ≤
        ENNReal.ofReal (C * ∑' k : ℕ, ((2 : ℝ) ^ (A + p * B)) ^ k * (c k) ^ p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  set δ : ℝ := -A / (2 * p)
  set r : ℝ := (2 : ℝ) ^ (p / (p - 1) * δ)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (mul_neg_of_pos_of_neg (div_pos hp0 (sub_pos.mpr hp))
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr hA) (by positivity)))
  have hAδ : A + p * δ = A / 2 := by dsimp only [δ]; field_simp [hp0.ne']; ring
  set σ : ℝ := (2 : ℝ) ^ (A + p * δ)
  have hσ : 1 < σ := Real.one_lt_rpow one_lt_two (by linarith)
  have hC₁ : 0 < (1 - r)⁻¹ := inv_pos.mpr (sub_pos.mpr hr)
  have hC₂ : 0 < (σ - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hσ)
  refine ⟨(1 - r)⁻¹ ^ (p - 1) * (σ - 1)⁻¹, mul_pos (Real.rpow_pos_of_pos hC₁ _) hC₂,
    tsum_dyadic_schur_rpow_le (δ := δ) (fun m k ↦ m < k) hc hp hC₁ hC₂
      (fun m K ↦ ?_) (fun k M ↦ ?_) hcsum⟩
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.le⟩) fun _ _ _ ↦ by positivity).trans
      (sum_filter_ge_pow_le_of_lt_one (by positivity) hr (Finset.range K) m)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
        rw [Finset.mem_filter] at hm; exact Finset.mem_range.mpr hm.2)
        fun _ _ _ ↦ by positivity).trans (sum_range_pow_le_of_one_lt hσ k)

private lemma differentiableOn_tsum_of_summable_ball {a : ℕ → ℝ}
    (hsum : ∀ z ∈ ball (0 : ℂ) 1, Summable fun n : ℕ ↦ (a n : ℂ) * z ^ n) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, (a n : ℂ) * z ^ n) (ball (0 : ℂ) 1) := by
  intro z₀ hz₀
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  set r : ℝ := (‖z₀‖ + 1) / 2
  set ρ : ℝ := (r + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp only [r, ρ]; linarith [norm_nonneg z₀]
  have hρ_mem : (ρ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hρ_pos.le]; dsimp only [r, ρ]; linarith
  obtain ⟨M, hM⟩ := ((hsum (ρ : ℂ) hρ_mem).tendsto_atTop_zero.norm).bddAbove_range
  set M' : ℝ := max M 0
  have hu : Summable fun n : ℕ ↦ M' * (r / ρ) ^ n :=
    (summable_geometric_of_lt_one (div_nonneg (by dsimp only [r]; linarith [norm_nonneg z₀])
      hρ_pos.le) ((div_lt_one hρ_pos).mpr (by dsimp only [r, ρ]; linarith))).mul_left M'
  have hdiff_r : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, (a n : ℂ) * z ^ n) (ball (0 : ℂ) r) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun n ↦ ((differentiable_const _).mul (differentiable_pow n)).differentiableOn)
      isOpen_ball fun n w hw ↦ by
        have h1 : ‖(a n : ℂ)‖ * ρ ^ n ≤ M' := by
          have h : ‖(a n : ℂ) * (ρ : ℂ) ^ n‖ ≤ M' := (hM ⟨n, rfl⟩).trans (le_max_left M 0)
          rwa [norm_mul, norm_pow, Complex.norm_of_nonneg hρ_pos.le] at h
        calc ‖(a n : ℂ) * w ^ n‖ = ‖(a n : ℂ)‖ * ‖w‖ ^ n := by rw [norm_mul, norm_pow]
          _ ≤ ‖(a n : ℂ)‖ * r ^ n := by gcongr; exact (mem_ball_zero_iff.mp hw).le
          _ = (‖(a n : ℂ)‖ * ρ ^ n) * (r / ρ) ^ n := by
              rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hρ_pos.ne']
          _ ≤ M' * (r / ρ) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
  exact (hdiff_r.differentiableAt (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr (by dsimp only [r]; linarith)))).differentiableWithinAt

private lemma summable_coe_mul_pow_of_summable_rpow {a : ℕ → ℝ} {p : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hp : 1 < p)
    (hcoeff : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (p - 3)) * (a n) ^ p) :
    ∀ z ∈ ball (0 : ℂ) 1, Summable fun n : ℕ ↦ (a n : ℂ) * z ^ n := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  obtain ⟨M, hM⟩ := hcoeff.tendsto_atTop_zero.bddAbove_range
  set M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  set K : ℕ := Nat.ceil (max 0 ((3 - p) / p))
  have hK : (3 - p) / p ≤ (K : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
  intro z hz
  have hgeom : Summable fun n : ℕ ↦ (n : ℝ) ^ K * ‖z‖ ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one K (by simpa using mem_ball_zero_iff.mp hz)
  have hgeom_succ : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ K) * ‖z‖ ^ n := by
    have hshift : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ K) * ‖z‖ ^ (n + 1) := by
      simpa using (summable_nat_add_iff 1).mpr hgeom
    by_cases hz0 : z = 0
    · subst hz0
      exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp [zero_pow (show n ≠ 0 by simpa using hn)]
    · exact (hshift.mul_left ‖z‖⁻¹).congr fun n ↦ by
        rw [pow_succ]; field_simp [norm_ne_zero_iff.mpr hz0]
  refine Summable.of_norm_bounded (hgeom_succ.mul_left (M' ^ (1 / p))) fun n ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hap : (a n) ^ p ≤ M' * (n + 1 : ℝ) ^ (3 - p) := by
    have hterm : ((n + 1 : ℝ) ^ (p - 3)) * (a n) ^ p ≤ M' := (hM ⟨n, rfl⟩).trans (le_max_left M 0)
    have hmul := mul_le_mul_of_nonneg_left hterm
      (Real.rpow_nonneg (show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity) (3 - p))
    have hcancel : (n + 1 : ℝ) ^ (3 - p) * ((n + 1 : ℝ) ^ (p - 3) * (a n) ^ p) = (a n) ^ p := by
      rw [← mul_assoc, ← Real.rpow_add (by positivity), show (3 - p) + (p - 3) = 0 by ring,
        Real.rpow_zero, one_mul]
    rw [hcancel, mul_comm] at hmul; exact hmul
  have ha_le : a n ≤ M' ^ (1 / p) * (n + 1 : ℝ) ^ K := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (ha n) p) hap (by positivity : 0 ≤ 1 / p)
    rw [← Real.rpow_mul (ha n), mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow hM'_nn (Real.rpow_nonneg (show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity) _),
      ← Real.rpow_mul (show (0 : ℝ) ≤ (n + 1 : ℝ) by positivity)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hM'_nn _))
    rw [show (3 - p) * (1 / p) = (3 - p) / p by ring, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hK
  rw [norm_mul, Complex.norm_of_nonneg (ha n), norm_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ha_le (by positivity)

end Helpers

/-! ### Forward Direction: Bergman Integrability Implies Coefficient Summability -/

section ForwardDirection

private lemma subball_mean_value_rpow_le {f : ℂ → ℂ} {p ρ : ℝ} {c : ℂ}
    (hp : 1 < p) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hρ : 0 < ρ) (hsub : closedBall c ρ ⊆ ball (0 : ℂ) 1) :
    ρ ^ 2 * ‖f c‖ ^ p ≤ ∫ z in ball c ρ, ‖f z‖ ^ p ∂diskAreaMeasure := by
  have hp1 : Fact (1 ≤ p) := ⟨hp.le⟩
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let φ : ℂ → ℂ := fun w ↦ c + (ρ : ℂ) * w
  have hφ_maps_cl : MapsTo φ (closedBall (0 : ℂ) 1) (closedBall c ρ) := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm, show φ w - c = (ρ : ℂ) * w by ring, norm_mul,
      Complex.norm_of_nonneg hρ.le]
    simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) hρ.le
  have hφ_image : φ '' ball (0 : ℂ) 1 = ball c ρ := by
    ext z; refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun hz ↦ ⟨((ρ : ℂ)⁻¹) * (z - c), ?_, by
      dsimp only [φ]; field_simp [Complex.ofReal_ne_zero.mpr hρ.ne']; ring⟩⟩
    · subst h; rw [mem_ball, dist_eq_norm, show φ w - c = (ρ : ℂ) * w by ring, norm_mul,
        Complex.norm_of_nonneg hρ.le]
      simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) hρ
    · rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_of_nonneg hρ.le,
        inv_mul_lt_iff₀ hρ, mul_one]; simpa [mem_ball, dist_eq_norm] using hz
  let g : ℂ → ℂ := fun w ↦ f (φ w)
  have hφ_diff : Differentiable ℂ φ :=
    (differentiable_const c).add ((differentiable_const (ρ : ℂ)).mul differentiable_id)
  have hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1) :=
    hf.continuousOn.comp hφ_diff.continuous.continuousOn fun w hw ↦ hsub (hφ_maps_cl hw)
  have hg_mem : MemLp g (ENNReal.ofReal p) diskAreaMeasure := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg_cont
    exact MemLp.of_bound
      (aestronglyMeasurable_diskAreaMeasure_of_continuousOn (hg_cont.mono ball_subset_closedBall))
      B (ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ hB w (ball_subset_closedBall hw))
  let G : DiskBergmanSpace p := DiskBergmanSpace.mkOfDifferentiableOn p g
    (hf.comp hφ_diff.differentiableOn fun w hw ↦ hsub (hφ_maps_cl (ball_subset_closedBall hw)))
    hg_mem
  have hG0 : ‖f c‖ ^ p ≤ ∫ w, ‖g w‖ ^ p ∂diskAreaMeasure := by
    have h0p := Real.rpow_le_rpow (norm_nonneg _) G.norm_apply_zero_le hp0.le
    rw [DiskBergmanSpace.norm_rpow_eq_integral, show G 0 = f c by
      rw [DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ (mem_ball_self zero_lt_one)]
      simp [g, φ]] at h0p
    exact h0p.trans_eq (integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ by
      dsimp only [G]; rw [DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hw]))
  have hderiv : ∀ w : ℂ, deriv φ w = (ρ : ℂ) := fun w ↦ by
    have hd : HasDerivAt φ ((0 : ℂ) + (ρ : ℂ) * 1) w :=
      (hasDerivAt_const w c).add ((hasDerivAt_id w).const_mul (ρ : ℂ))
    simpa using hd.deriv
  have hcov := TauCeti.integral_image_eq_integral_norm_deriv_sq_smul (s := ball (0 : ℂ) 1)
    (fun _ _ ↦ hφ_diff.differentiableAt) isOpen_ball.measurableSet
    (fun _ _ _ _ h ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ.ne') (add_left_cancel h))
    (fun z ↦ ‖f z‖ ^ p)
  rw [hφ_image] at hcov
  rw [setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet,
    inter_eq_left.mpr (ball_subset_closedBall.trans hsub), smul_eq_mul, hcov,
    setIntegral_congr_fun isOpen_ball.measurableSet fun w _ ↦ by
      rw [hderiv w, Complex.norm_of_nonneg hρ.le, smul_eq_mul],
    integral_const_mul, ← mul_assoc, mul_comm Real.pi⁻¹ (ρ ^ 2), mul_assoc,
    show Real.pi⁻¹ * ∫ w in ball (0 : ℂ) 1, ‖g w‖ ^ p = ∫ w, ‖g w‖ ^ p ∂diskAreaMeasure by
      rw [integral_diskAreaMeasure_eq, smul_eq_mul]]
  exact mul_le_mul_of_nonneg_left hG0 (sq_nonneg ρ)

private lemma summable_dyadic_eval_rpow {f : ℂ → ℂ} {p : ℝ}
    (hp : 1 < p) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hmem : MemLp f (ENNReal.ofReal p) diskAreaMeasure) :
    Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (2 * k) * ‖f ((1 - (2 : ℝ)⁻¹ ^ k : ℝ) : ℂ)‖ ^ p := by
  have hp1 : Fact (1 ≤ p) := ⟨hp.le⟩
  let F : DiskBergmanSpace p := DiskBergmanSpace.mkOfDifferentiableOn p f hf hmem
  have hfp_int : Integrable (fun z ↦ ‖f z‖ ^ p) diskAreaMeasure :=
    F.integrable_norm_rpow.congr (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
      dsimp only [F]; rw [DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz])
  let r : ℕ → ℝ := fun k ↦ 1 - (2 : ℝ)⁻¹ ^ k
  let ρ : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (k + 2)
  have hρ_eq : ∀ k : ℕ, ρ k = (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k := fun k ↦ by
    dsimp only [ρ]; rw [pow_add]; norm_num; ring
  have hsub : ∀ k : ℕ, closedBall ((r k : ℝ) : ℂ) (ρ k) ⊆ ball (0 : ℂ) 1 := fun k z hz ↦ by
    rw [mem_ball_zero_iff]
    have hzk : ‖z - ((r k : ℝ) : ℂ)‖ ≤ ρ k := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hrk_nn : 0 ≤ r k := by
      dsimp only [r]
      linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) (n := k)]
    have htri : ‖z‖ ≤ r k + ‖z - ((r k : ℝ) : ℂ)‖ := by
      have h := norm_add_le ((r k : ℝ) : ℂ) (z - ((r k : ℝ) : ℂ))
      rw [add_sub_cancel, Complex.norm_of_nonneg hrk_nn] at h; exact h
    have h2k_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    rw [hρ_eq k] at hzk; dsimp only [r] at htri hzk; linarith
  have hdisj : Pairwise fun k m ↦ Disjoint (ball ((r k : ℝ) : ℂ) (ρ k))
      (ball ((r m : ℝ) : ℂ) (ρ m)) := by
    intro k m hkm
    wlog hlt : k < m generalizing k m
    · exact (this hkm.symm (lt_of_le_of_ne (not_lt.mp hlt) hkm.symm)).symm
    rw [Set.disjoint_left]; intro z hzk hzm
    have h1 : ‖z - ((r k : ℝ) : ℂ)‖ < ρ k := by simpa [mem_ball, dist_eq_norm] using hzk
    have h2 : ‖z - ((r m : ℝ) : ℂ)‖ < ρ m := by simpa [mem_ball, dist_eq_norm] using hzm
    have hm_le : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
    have hrm_gt : (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ r m - r k := by
      dsimp only [r]; rw [pow_succ] at hm_le; linarith
    have hρm_le : ρ m ≤ (1 / 8 : ℝ) * (2 : ℝ)⁻¹ ^ k :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : k + 3 ≤ m + 2)).trans_eq
        (by rw [pow_add]; norm_num; ring)
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    have htri : r m - r k ≤ ‖z - ((r m : ℝ) : ℂ)‖ + ‖z - ((r k : ℝ) : ℂ)‖ := by
      rw [← Complex.norm_of_nonneg (show 0 ≤ r m - r k by linarith), Complex.ofReal_sub,
        show ((r m : ℝ) : ℂ) - ((r k : ℝ) : ℂ) =
          (z - ((r k : ℝ) : ℂ)) - (z - ((r m : ℝ) : ℂ)) by ring]
      linarith [norm_sub_le (z - ((r k : ℝ) : ℂ)) (z - ((r m : ℝ) : ℂ))]
    rw [hρ_eq k] at h1; linarith
  have hsum_ρ : Summable fun k : ℕ ↦ (ρ k) ^ 2 * ‖f ((r k : ℝ) : ℂ)‖ ^ p :=
    summable_of_sum_range_le
      (fun k ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) p))
      (c := ∫ z, ‖f z‖ ^ p ∂diskAreaMeasure) fun N ↦
        (Finset.sum_le_sum fun k _ ↦
          subball_mean_value_rpow_le hp hf (by dsimp only [ρ]; positivity) (hsub k)).trans <|
        (integral_biUnion_finset (Finset.range N) (fun _ _ ↦ isOpen_ball.measurableSet)
          (fun _ _ _ _ hkm ↦ hdisj hkm) fun _ _ ↦ hfp_int.integrableOn).symm.trans_le <|
        setIntegral_le_integral hfp_int
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  exact (hsum_ρ.mul_left 16).congr fun k ↦ by
    dsimp only [ρ, r]
    rw [← mul_assoc, show (16 : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 2)) ^ 2 = (2 : ℝ)⁻¹ ^ (2 * k) by
      rw [pow_add, mul_pow, ← pow_mul, mul_comm k 2]; norm_num; ring]

private lemma bernoulli_dyadic_pow_ge {k : ℕ} (hk : 1 ≤ k) :
    (1 / 16 : ℝ) ≤ (1 - (2 : ℝ)⁻¹ ^ k) ^ (2 ^ (k + 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hx : -2 ≤ -((2 : ℝ)⁻¹ ^ (j + 1)) := by
    linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) (n := j + 1)]
  have hprod : ((2 ^ j : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (j + 1) = 1 / 2 := by
    rw [pow_succ, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]; norm_num
  have hhalf : (1 / 2 : ℝ) ≤ (1 - (2 : ℝ)⁻¹ ^ (j + 1)) ^ (2 ^ j) := by
    rw [sub_eq_add_neg]
    exact (by rw [mul_neg, hprod]; ring : (1 / 2 : ℝ) =
      1 + ((2 ^ j : ℕ) : ℝ) * -((2 : ℝ)⁻¹ ^ (j + 1))).trans_le (one_add_mul_le_pow hx (2 ^ j))
  have h4 := pow_le_pow_left₀ (by norm_num) hhalf 4
  rw [← pow_mul, show 2 ^ j * 4 = 2 ^ (j + 1 + 1) by
    rw [show j + 1 + 1 = j + 2 by omega, pow_add]; norm_num] at h4
  linarith [show ((1 / 2 : ℝ) ^ 4) = 1 / 16 by norm_num]

private lemma summable_dyadic_block_sum_rpow {a : ℕ → ℝ} {p : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hp : 1 < p)
    (hsum : ∀ z ∈ ball (0 : ℂ) 1, Summable fun n : ℕ ↦ (a n : ℂ) * z ^ n)
    (hmem : MemLp (fun z : ℂ ↦ ∑' n : ℕ, (a n : ℂ) * z ^ n) (ENNReal.ofReal p) diskAreaMeasure) :
    Summable fun k : ℕ ↦
      (2 : ℝ)⁻¹ ^ (2 * k) * (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), a n) ^ p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have heval := summable_dyadic_eval_rpow hp (differentiableOn_tsum_of_summable_ball hsum) hmem
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦ ha n) p))
    (fun k ↦ ?_) (((summable_nat_add_iff 1).mpr heval).mul_left ((16 : ℝ) ^ p))
  set m : ℕ := k + 1
  set r : ℝ := 1 - (2 : ℝ)⁻¹ ^ m
  have hr_nn : 0 ≤ r := by
    dsimp only [r]
    linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) (n := m)]
  have hr_lt : r < 1 := by dsimp only [r]; linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ m by positivity]
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_nn]; exact hr_lt
  have hsum_real : Summable fun n : ℕ ↦ a n * r ^ n :=
    (Complex.reCLM.summable (hsum (r : ℂ) hr_mem)).congr fun n ↦ by
      change Complex.re ((a n : ℂ) * (r : ℂ) ^ n) = a n * r ^ n
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hf_eq : ‖∑' n : ℕ, (a n : ℂ) * (r : ℂ) ^ n‖ = ∑' n : ℕ, a n * r ^ n := by
    rw [show (∑' n : ℕ, (a n : ℂ) * (r : ℂ) ^ n) = ((∑' n : ℕ, a n * r ^ n : ℝ) : ℂ) by
      rw [Complex.ofReal_tsum]; congr 1; funext n; push_cast; rfl,
      Complex.norm_of_nonneg (tsum_nonneg fun n ↦ mul_nonneg (ha n) (pow_nonneg hr_nn n))]
  have hge : (1 / 16 : ℝ) * ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), a n ≤
      ‖∑' n : ℕ, (a n : ℂ) * (r : ℂ) ^ n‖ := by
    rw [hf_eq, Finset.mul_sum]
    exact (Finset.sum_le_sum fun n hn ↦ by
      rw [Finset.mem_Ico] at hn; rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((bernoulli_dyadic_pow_ge (Nat.succ_le_succ (Nat.zero_le k))).trans
          (pow_le_pow_of_le_one hr_nn hr_lt.le hn.2.le)) (ha n)).trans
      (hsum_real.sum_le_tsum _ fun n _ ↦ mul_nonneg (ha n) (pow_nonneg hr_nn n))
  have hpow_le : (∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), a n) ^ p ≤
      (16 : ℝ) ^ p * ‖∑' n : ℕ, (a n : ℂ) * (r : ℂ) ^ n‖ ^ p := by
    rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun n _ ↦ ha n) (by linarith) hp0.le
  exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (by ring)

/-- **Forward Buckley--Koskela--Vukoti\'c Taylor coefficient criterion**: if $a_n \ge 0$,
$1 < p < \infty$, $(a_n)$ is globally monotonic or dyadic-block comparable, the power series
$f(z) = \sum_{n=0}^{\infty} a_n z^n$ converges on the open unit disc $\mathbb{D}$, and
$f \in L^p(\mathbb{D}, \mathrm{d}A)$, then $\sum_{n=0}^{\infty} (n + 1)^{p - 3} a_n^p < \infty$. -/
theorem summable_rpow_mul_pow_of_memLp_tsum {a : ℕ → ℝ} {p : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hp : 1 < p)
    (hreg : (Monotone a ∨ Antitone a) ∨ ∃ C, IsDyadicBlockComparable a C)
    (hsum : ∀ z ∈ ball (0 : ℂ) 1, Summable fun n : ℕ ↦ (a n : ℂ) * z ^ n)
    (hmem : MemLp (fun z : ℂ ↦ ∑' n : ℕ, (a n : ℂ) * z ^ n)
      (ENNReal.ofReal p) diskAreaMeasure) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (p - 3)) * (a n) ^ p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hS := summable_dyadic_block_sum_rpow ha hp hsum hmem
  let S : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), a n
  have hS_nn : ∀ k, 0 ≤ S k := fun k ↦ Finset.sum_nonneg fun n _ ↦ ha n
  let c₂ : ℝ := max 1 ((2 : ℝ) ^ (p - 3))
  have hterm_nn : ∀ n : ℕ, 0 ≤ ((n + 1 : ℝ) ^ (p - 3)) * (a n) ^ p := fun n ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (ha n) p)
  refine summable_of_dyadic_blocks hterm_nn ?_
  have hblock : ∀ k : ℕ, ∀ B : ℝ, 0 ≤ B →
      (∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), a n ≤ B) →
      ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), ((n + 1 : ℝ) ^ (p - 3)) * (a n) ^ p ≤
        c₂ * ((2 : ℝ) ^ (p - 2)) ^ k * B ^ p := fun k B hB hle ↦ by
    have h2 : (2 : ℝ) ^ k * ((2 : ℝ) ^ (p - 3)) ^ k = ((2 : ℝ) ^ (p - 2)) ^ k := by
      simpa [Real.rpow_one, show (1 : ℝ) + (p - 3) = p - 2 by ring] using
        two_rpow_pow_mul 1 (p - 3) k
    exact (Finset.sum_le_sum fun n hn ↦ mul_le_mul (dyadic_rpow_succ_bounds hn).2
      (Real.rpow_le_rpow (ha n) (hle n hn) hp0.le) (Real.rpow_nonneg (ha n) p)
      (by positivity)).trans_eq <| by
        rw [Finset.sum_const, nsmul_eq_mul, card_dyadicBlock, ← h2]; ring
  have h2pow : ∀ k : ℕ, ((2 : ℝ) ^ (p - 2)) ^ k * ((2 : ℝ)⁻¹ ^ k) ^ p = (2 : ℝ)⁻¹ ^ (2 * k) :=
    fun k ↦ by
      rw [rpow_pow_eq (by positivity), Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
        two_rpow_pow_mul, show (p - 2) + -p = (-2 : ℝ) by ring, Real.rpow_neg zero_le_two,
        show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_cast, ← inv_pow, ← pow_mul]
  have hdiv : ∀ j : ℕ, ∀ x y : ℝ, (2 : ℝ) ^ j * x ≤ y → x ≤ (2 : ℝ)⁻¹ ^ j * y := fun j x y h ↦
    (by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul] :
      x = (2 : ℝ)⁻¹ ^ j * ((2 : ℝ) ^ j * x)).trans_le (mul_le_mul_of_nonneg_left h (by positivity))
  rcases hreg with (hmono | hanti) | ⟨C, hcomp⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun n _ ↦ hterm_nn n) (fun k ↦ ?_)
      (((summable_nat_add_iff 1).mpr hS).mul_left (c₂ * (2 : ℝ) ^ (2 - p)))
    refine (hblock k ((2 : ℝ)⁻¹ ^ (k + 1) * S (k + 1)) (mul_nonneg (by positivity) (hS_nn _))
      fun n hn ↦ hdiv (k + 1) (a n) (S (k + 1)) <| by
        rw [← card_dyadicBlock (k + 1), ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun m hm ↦
          hmono (le_trans (Finset.mem_Ico.mp hn).2.le (Finset.mem_Ico.mp hm).1)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (hS_nn _), pow_succ,
      Real.mul_rpow (by positivity) (by positivity),
      show (2 : ℝ)⁻¹ ^ (2 * (k + 1)) = (2 : ℝ)⁻¹ ^ 2 * (2 : ℝ)⁻¹ ^ (2 * k) by
        rw [mul_add, pow_add, mul_comm], ← h2pow k,
      ← show (2 : ℝ) ^ (2 - p) * (2 : ℝ)⁻¹ ^ 2 = (2 : ℝ)⁻¹ ^ p by
        rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
          show (2 : ℝ)⁻¹ ^ 2 = (2 : ℝ) ^ (-2 : ℝ) by rw [Real.rpow_neg zero_le_two]; norm_num,
          ← Real.rpow_add zero_lt_two]; congr 1; ring]
    ring
  · rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun n _ ↦ hterm_nn n) (fun k ↦ ?_)
      (hS.mul_left (c₂ * (2 : ℝ) ^ (p - 2)))
    refine (hblock (k + 1) ((2 : ℝ)⁻¹ ^ k * S k) (mul_nonneg (by positivity) (hS_nn _))
      fun n hn ↦ hdiv k (a n) (S k) <| by
        rw [← card_dyadicBlock k, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun m hm ↦
          hanti (le_trans (Finset.mem_Ico.mp hm).2.le (Finset.mem_Ico.mp hn).1)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (hS_nn _), pow_succ, ← h2pow k]; ring
  · set C' : ℝ := max C 0
    have hC' : 0 ≤ C' := le_max_right _ _
    have hcomp' : IsDyadicBlockComparable a C' := hcomp.mono ha (le_max_left _ _)
    refine Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun n _ ↦ hterm_nn n) (fun k ↦ ?_)
      (hS.mul_left (c₂ * C' ^ p))
    refine (hblock k (C' * ((2 : ℝ)⁻¹ ^ k * S k))
      (mul_nonneg hC' (mul_nonneg (by positivity) (hS_nn _))) fun n hn ↦
      (hdiv k (a n) (C' * S k) <| by
        rw [← card_dyadicBlock k, ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
        exact Finset.sum_le_sum fun m hm ↦
          (hcomp' k).2 m (by simpa using hm) n (by simpa using hn)).trans_eq (by ring)).trans_eq ?_
    rw [Real.mul_rpow hC' (mul_nonneg (by positivity) (hS_nn _)),
      Real.mul_rpow (by positivity) (hS_nn _), ← h2pow k]; ring

end ForwardDirection

/-! ### Converse Direction: Coefficient Summability Implies Bergman Integrability -/

section ConverseDirection

private lemma memLp_of_lintegral_enorm_rpow_lt_top {f : ℂ → ℂ} {p : ℝ} (hp : 1 < p)
    (hmeas : AEStronglyMeasurable f diskAreaMeasure)
    (hlt : ∫⁻ z, ‖f z‖ₑ ^ p ∂diskAreaMeasure < ∞) :
    MemLp f (ENNReal.ofReal p) diskAreaMeasure :=
  (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
    ENNReal.ofReal_ne_top hmeas).mpr (by rwa [ENNReal.toReal_ofReal (zero_lt_one.trans hp).le])

private lemma lintegral_diskAreaMeasure_eq_setLIntegral_ball (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g z ∂diskAreaMeasure = ∫⁻ z in ball (0 : ℂ) 1, g z ∂diskAreaMeasure := by
  rw [← setLIntegral_univ]
  exact (setLIntegral_congr (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by simp [hz])).symm

private lemma dyadicBlock_mono_or_anti {a : ℕ → ℝ}
    (hreg : (Monotone a ∨ Antitone a) ∨ ∃ C, IsDyadicBlockComparable a C) (k : ℕ) :
    MonotoneOn a (Set.Ico (2 ^ k) (2 ^ (k + 1))) ∨
      AntitoneOn a (Set.Ico (2 ^ k) (2 ^ (k + 1))) :=
  hreg.elim (fun h ↦ h.elim (fun hm ↦ Or.inl (hm.monotoneOn _))
    (fun ha' ↦ Or.inr (ha'.antitoneOn _))) fun ⟨_, hcomp⟩ ↦ (hcomp k).1

private lemma ennreal_add_rpow_le {p : ℝ} (hp : 0 < p) (u v : ℝ≥0∞) :
    (u + v) ^ p ≤ (2 : ℝ≥0∞) ^ p * (u ^ p + v ^ p) :=
  ((ENNReal.rpow_le_rpow (by rw [two_mul]; exact add_le_add (le_max_left u v) (le_max_right u v))
    hp.le).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hp.le)).trans <| by
      gcongr; rcases le_total u v with h | h
      · rw [max_eq_right h]; exact le_add_self
      · rw [max_eq_left h]; exact le_self_add

private lemma memLp_tsum_of_summable_two {a : ℕ → ℝ}
    (hcoeff : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ ((2 : ℝ) - 3)) * (a n) ^ (2 : ℝ))
    (hsum : ∀ z ∈ ball (0 : ℂ) 1, Summable fun n : ℕ ↦ (a n : ℂ) * z ^ n)
    (hf_diff : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, (a n : ℂ) * z ^ n) (ball (0 : ℂ) 1)) :
    MemLp (fun z : ℂ ↦ ∑' n : ℕ, (a n : ℂ) * z ^ n) (ENNReal.ofReal 2) diskAreaMeasure := by
  let f : ℂ → ℂ := fun z ↦ ∑' n : ℕ, (a n : ℂ) * z ^ n
  let S : ℕ → ℂ → ℂ := fun N z ↦ ∑ n ∈ Finset.range N, (a n : ℂ) * z ^ n
  have hcoeff2 : Summable fun n : ℕ ↦ (a n) ^ 2 / (n + 1 : ℝ) := hcoeff.congr fun n ↦ by
    rw [show (2 : ℝ) - 3 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two, div_eq_inv_mul]
  let B : ℝ := ∑' n : ℕ, (a n) ^ 2 / (n + 1 : ℝ)
  have hball_le : ∀ r : ℝ, 0 < r → r < 1 →
      ∫⁻ z in ball (0 : ℂ) r, ‖f z‖ₑ ^ (2 : ℝ) ∂diskAreaMeasure ≤ ENNReal.ofReal B := by
    intro r hr0 hr1
    have hint_ball : ∀ {E : Type} [NormedAddCommGroup E] (g : ℂ → E),
        Continuous g → Integrable g (diskAreaMeasure.restrict (ball (0 : ℂ) r)) := fun _ hg ↦ by
      rw [diskAreaMeasure_def, Measure.restrict_smul]
      exact ((hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
        ball_subset_closedBall).restrict.smul_measure ENNReal.ofReal_ne_top
    have hSN_int : ∀ N : ℕ, ∫ z in ball (0 : ℂ) r, ‖S N z‖ ^ 2 ∂diskAreaMeasure ≤ B := fun N ↦ by
      have hterm_int : ∀ m n : ℕ,
          Integrable (fun z : ℂ ↦ ((a m * a n : ℝ) : ℂ) * (star (z ^ m) * z ^ n))
            (diskAreaMeasure.restrict (ball (0 : ℂ) r)) := fun m n ↦
        hint_ball _ (continuous_const.mul ((continuous_pow m).star.mul (continuous_pow n)))
      have hexp : ∀ z : ℂ, ((‖S N z‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ Finset.range N,
          ∑ n ∈ Finset.range N, ((a m * a n : ℝ) : ℂ) * (star (z ^ m) * z ^ n) := fun z ↦ by
        rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def]
        dsimp only [S]; rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
      have hc_eq : ((∫ z in ball (0 : ℂ) r, ‖S N z‖ ^ 2 ∂diskAreaMeasure : ℝ) : ℂ) =
          ((∑ n ∈ Finset.range N, (a n) ^ 2 * r ^ (2 * n + 2) / (n + 1 : ℝ) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal (f := fun z ↦ ‖S N z‖ ^ 2)]; simp_rw [hexp]
        rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hterm_int m n,
          Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [integral_finsetSum _ fun n _ ↦ hterm_int m n,
          Finset.sum_congr rfl (g := fun n ↦
            if m = n then ((a n ^ 2 * r ^ (2 * n + 2) / (n + 1 : ℝ) : ℝ) : ℂ) else 0)
            fun n _ ↦ ?_,
          Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
        rw [integral_const_mul, setIntegral_star_pow_mul_pow_diskAreaMeasure hr0.le hr1.le m n]
        split_ifs with hmn
        · subst hmn; push_cast; ring
        · simp
      rw [Complex.ofReal_injective hc_eq]
      exact (Finset.sum_le_sum fun n _ ↦ div_le_div_of_nonneg_right
        (by nlinarith [sq_nonneg (a n), pow_le_one₀ hr0.le hr1.le (n := 2 * n + 2)])
        (by positivity)).trans (hcoeff2.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity)
    have hSN_lint : ∀ N : ℕ,
        ∫⁻ z in ball (0 : ℂ) r, ‖S N z‖ₑ ^ (2 : ℝ) ∂diskAreaMeasure ≤ ENNReal.ofReal B := fun N ↦ by
      have hcont_S : Continuous fun z : ℂ ↦ ‖S N z‖ ^ 2 := by dsimp only [S]; fun_prop
      rw [show ∫⁻ z in ball (0 : ℂ) r, ‖S N z‖ₑ ^ (2 : ℝ) ∂diskAreaMeasure =
            ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (‖S N z‖ ^ 2) ∂diskAreaMeasure from
          lintegral_congr fun z ↦ by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
              Real.rpow_two],
        ← ofReal_integral_eq_lintegral_ofReal (hint_ball _ hcont_S)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hSN_int N)
    have hfatou := lintegral_liminf_le (u := atTop)
      (μ := diskAreaMeasure.restrict (ball (0 : ℂ) r))
      (f := fun (N : ℕ) (z : ℂ) ↦ ‖S N z‖ₑ ^ (2 : ℝ)) fun N ↦
        ((show Continuous (S N) by dsimp only [S]; fun_prop).eNorm.measurable).pow_const (2 : ℝ)
    exact (le_of_eq <| setLIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ by
      dsimp only [f, S]
      exact (((ENNReal.continuous_rpow_const (y := 2)).tendsto _).comp
        ((continuous_eNorm.tendsto _).comp
          ((hsum z (ball_subset_ball hr1.le hz)).hasSum.tendsto_sum_nat))).liminf_eq.symm).trans
      (hfatou.trans (liminf_le_of_frequently_le' (Eventually.of_forall hSN_lint).frequently))
  let rad : ℕ → ℝ := fun m ↦ 1 - ((m + 2 : ℝ)⁻¹)
  have hrad_lt : ∀ m : ℕ, rad m < 1 := fun m ↦ by
    dsimp only [rad]; linarith [show (0 : ℝ) < (m + 2 : ℝ)⁻¹ by positivity]
  have hUnion : ⋃ m : ℕ, ball (0 : ℂ) (rad m) = ball (0 : ℂ) 1 := by
    ext z; simp only [mem_iUnion, mem_ball_zero_iff]
    refine ⟨fun ⟨m, hm⟩ ↦ hm.trans (hrad_lt m), fun hz ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (1 - ‖z‖)⁻¹
    have hinv := (inv_lt_comm₀ (sub_pos.mpr hz) (by positivity : (0 : ℝ) < m + 2)).mp (by linarith)
    exact ⟨m, by dsimp only [rad]; linarith⟩
  have hrad_mono : Monotone fun m : ℕ ↦ ball (0 : ℂ) (rad m) := fun m n hmn ↦ ball_subset_ball <| by
    have hle : (m + 2 : ℝ) ≤ n + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    dsimp only [rad]; linarith [inv_anti₀ (by positivity : (0 : ℝ) < m + 2) hle]
  refine memLp_of_lintegral_enorm_rpow_lt_top one_lt_two
    (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hf_diff.continuousOn) ?_
  rw [lintegral_diskAreaMeasure_eq_setLIntegral_ball, ← hUnion,
    setLIntegral_iUnion_of_directed _ hrad_mono.directed_le]
  exact lt_of_le_of_lt (iSup_le fun m ↦ hball_le (rad m) (by
    dsimp only [rad]; linarith [inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] :
      (1 : ℝ) < m + 2)]) (hrad_lt m)) ENNReal.ofReal_lt_top

private def dyadicPeak (a : ℕ → ℝ) (k : ℕ) : ℝ := max (a (2 ^ k)) (a (2 ^ (k + 1) - 1))

private lemma dyadicPeak_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (k : ℕ) : 0 ≤ dyadicPeak a k :=
  le_trans (ha _) (le_max_left _ _)

private lemma summable_dyadicPeak_rpow {a : ℕ → ℝ} {p : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hp : 1 < p)
    (hreg : (Monotone a ∨ Antitone a) ∨ ∃ C, IsDyadicBlockComparable a C)
    (hcoeff : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (p - 3)) * (a n) ^ p) :
    Summable fun k : ℕ ↦ ((2 : ℝ) ^ (p - 2)) ^ k * (dyadicPeak a k) ^ p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let T : ℕ → ℝ := fun k ↦
    ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), ((n + 1 : ℝ) ^ (p - 3)) * (a n) ^ p
  have hT_sum : Summable T := summable_dyadic_blocks_of_summable
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (ha n) p)) hcoeff
  let c₁ : ℝ := min 1 ((2 : ℝ) ^ (p - 3))
  have hc₁_pos : 0 < c₁ := lt_min zero_lt_one (by positivity)
  have hlow_sum : ∀ k : ℕ, ∀ B : ℝ, 0 ≤ B →
      (∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), B ≤ a n) →
      ((2 : ℝ) ^ (p - 2)) ^ k * B ^ p ≤ c₁⁻¹ * T k := fun k B hB hle ↦ by
    have h2 : (2 : ℝ) ^ k * ((2 : ℝ) ^ (p - 3)) ^ k = ((2 : ℝ) ^ (p - 2)) ^ k := by
      simpa [Real.rpow_one, show (1 : ℝ) + (p - 3) = p - 2 by ring] using
        two_rpow_pow_mul 1 (p - 3) k
    have h1 : c₁ * ((2 : ℝ) ^ (p - 2)) ^ k * B ^ p ≤ T k := by
      rw [← h2, show c₁ * ((2 : ℝ) ^ k * ((2 : ℝ) ^ (p - 3)) ^ k) * B ^ p =
        (2 : ℝ) ^ k * (c₁ * ((2 : ℝ) ^ (p - 3)) ^ k * B ^ p) by ring,
        ← card_dyadicBlock k, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun n hn ↦ mul_le_mul (dyadic_rpow_succ_bounds hn).1
        (Real.rpow_le_rpow hB (hle n hn) hp0.le) (Real.rpow_nonneg hB p)
        (Real.rpow_nonneg (by positivity) _)
    exact (by field_simp [hc₁_pos.ne'] : ((2 : ℝ) ^ (p - 2)) ^ k * B ^ p =
      c₁⁻¹ * (c₁ * ((2 : ℝ) ^ (p - 2)) ^ k * B ^ p)).trans_le
      (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₁_pos.le))
  have hend_le : ∀ k : ℕ, 2 ^ k ≤ 2 ^ (k + 1) - 1 := fun k ↦ by
    have h : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ]; omega
  have hpk_nn : ∀ k, 0 ≤ ((2 : ℝ) ^ (p - 2)) ^ k * (dyadicPeak a k) ^ p := fun k ↦
    mul_nonneg (by positivity) (Real.rpow_nonneg (dyadicPeak_nonneg ha k) p)
  rcases hreg with (hmono | hanti) | ⟨C, hcomp⟩
  · refine Summable.of_nonneg_of_le hpk_nn (fun k ↦ ?_)
      (((summable_nat_add_iff 1).mpr hT_sum).mul_left (((2 : ℝ) ^ (2 - p)) * c₁⁻¹))
    have hbound := hlow_sum (k + 1) (dyadicPeak a k) (dyadicPeak_nonneg ha k) fun n hn ↦ by
      rw [show dyadicPeak a k = a (2 ^ (k + 1) - 1) from max_eq_right (hmono (hend_le k))]
      rw [Finset.mem_Ico] at hn; exact hmono (by omega)
    rw [show ((2 : ℝ) ^ (p - 2)) ^ k = (2 : ℝ) ^ (2 - p) * ((2 : ℝ) ^ (p - 2)) ^ (k + 1) by
      rw [pow_succ, ← mul_assoc, mul_comm ((2 : ℝ) ^ (2 - p)), mul_assoc,
        ← Real.rpow_add zero_lt_two, show (2 - p) + (p - 2) = 0 by ring, Real.rpow_zero, mul_one],
      mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  · rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun k ↦ hpk_nn (k + 1)) (fun k ↦ ?_)
      (hT_sum.mul_left (((2 : ℝ) ^ (p - 2)) * c₁⁻¹))
    have hbound := hlow_sum k (dyadicPeak a (k + 1)) (dyadicPeak_nonneg ha _) fun n hn ↦ by
      rw [show dyadicPeak a (k + 1) = a (2 ^ (k + 1)) from max_eq_left (hanti (hend_le (k + 1)))]
      exact hanti (Finset.mem_Ico.mp hn).2.le
    rw [pow_succ, mul_comm (((2 : ℝ) ^ (p - 2)) ^ k), mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  · set C' : ℝ := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hcomp' : IsDyadicBlockComparable a C' := hcomp.mono ha (le_max_left _ _)
    refine Summable.of_nonneg_of_le hpk_nn (fun k ↦ ?_) (hT_sum.mul_left (C' ^ p * c₁⁻¹))
    have hbound := hlow_sum k (C'⁻¹ * dyadicPeak a k)
      (mul_nonneg (inv_nonneg.mpr hC'_pos.le) (dyadicPeak_nonneg ha k)) fun n hn ↦ by
        have hn' : n ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)) := by simpa using hn
        exact (mul_le_mul_of_nonneg_left (max_le
          ((hcomp' k).2 n hn' _ ⟨le_rfl, Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)⟩)
          ((hcomp' k).2 n hn' _ ⟨hend_le k, Nat.sub_lt (by positivity) zero_lt_one⟩))
          (inv_nonneg.mpr hC'_pos.le)).trans_eq (by field_simp [hC'_pos.ne'])
    rw [Real.mul_rpow (inv_nonneg.mpr hC'_pos.le) (dyadicPeak_nonneg ha k),
      Real.inv_rpow hC'_pos.le] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hC'_pos.le p)
    rwa [show C' ^ p * (((2 : ℝ) ^ (p - 2)) ^ k * ((C' ^ p)⁻¹ * (dyadicPeak a k) ^ p)) =
      ((2 : ℝ) ^ (p - 2)) ^ k * (dyadicPeak a k) ^ p by
        field_simp [(Real.rpow_pos_of_pos hC'_pos p).ne'], ← mul_assoc] at hmul

private lemma abel_summation_range (b : ℕ → ℝ) (z : ℂ) :
    ∀ M : ℕ, 1 ≤ M → ∑ j ∈ Finset.range M, (b j : ℂ) * z ^ j =
      (b (M - 1) : ℂ) * (∑ i ∈ Finset.range M, z ^ i) - ∑ j ∈ Finset.range (M - 1),
        ((b (j + 1) - b j : ℝ) : ℂ) * (∑ i ∈ Finset.range (j + 1), z ^ i) := by
  intro M hM; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 - 1 = m + 1 by omega, Finset.sum_range_succ,
      ih (Nat.succ_le_succ (Nat.zero_le m)), show m + 1 - 1 = m by omega,
      Finset.sum_range_succ (fun j ↦ ((b (j + 1) - b j : ℝ) : ℂ) *
        ∑ i ∈ Finset.range (j + 1), z ^ i) m, Finset.sum_range_succ (fun i ↦ z ^ i) (m + 1)]
    push_cast; ring

private lemma norm_sum_dyadic_block_le {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {k : ℕ}
    (hmono : MonotoneOn a (Set.Ico (2 ^ k) (2 ^ (k + 1))) ∨
      AntitoneOn a (Set.Ico (2 ^ k) (2 ^ (k + 1))))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (a n : ℂ) * z ^ n‖ ≤
      4 * dyadicPeak a k * ‖z‖ ^ (2 ^ k) * min ((2 : ℝ) ^ k) (1 / ‖1 - z‖) := by
  set M : ℕ := 2 ^ k
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr <| sub_ne_zero.mpr fun h ↦ by
    have : ‖z‖ = 1 := by rw [← h, norm_one]
    linarith
  let b : ℕ → ℝ := fun j ↦ a (M + j)
  have hshift : ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (a n : ℂ) * z ^ n =
      z ^ M * ∑ j ∈ Finset.range M, (b j : ℂ) * z ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (· - M)
      (fun _ hn ↦ Finset.mem_range.mpr <| by
        rw [Finset.mem_Ico] at hn; dsimp only [M] at *; rw [pow_succ] at hn; omega)
      (fun _ hx _ hy hxy ↦ by
        simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy; dsimp only [M] at *; omega)
      (fun j hj ↦ ⟨M + j, Finset.mem_coe.mpr <| Finset.mem_Ico.mpr <| by
        have := Finset.mem_range.mp hj; dsimp only [M]; rw [pow_succ]; omega,
        by dsimp; omega⟩)
      (fun _ hn ↦ by
        have h1 := (Finset.mem_Ico.mp hn).1
        dsimp only [b]; rw [Nat.add_sub_of_le h1, mul_left_comm, ← pow_add, Nat.add_sub_of_le h1])
  have hU_le : ∀ m ≤ M, ‖∑ i ∈ Finset.range m, z ^ i‖ ≤
      2 * min ((2 : ℝ) ^ k) (1 / ‖(1 : ℂ) - z‖) := fun m hm ↦ by
    have h1 : ‖∑ i ∈ Finset.range m, z ^ i‖ ≤ (2 : ℝ) ^ k := by
      calc ‖∑ i ∈ Finset.range m, z ^ i‖
          ≤ ∑ i ∈ Finset.range m, ‖z ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by
            rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz_lt.le
        _ ≤ (2 : ℝ) ^ k := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; exact_mod_cast hm
    have h2 : ‖∑ i ∈ Finset.range m, z ^ i‖ ≤ 2 * (1 / ‖(1 : ℂ) - z‖) := by
      rw [mul_one_div, le_div_iff₀ h1z_pos, mul_comm, ← norm_mul,
        show (1 - z) * ∑ i ∈ Finset.range m, z ^ i = 1 - z ^ m by
          simpa [mul_comm] using geom_sum_mul_neg z m]
      have hzpow : ‖z ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz_lt.le
      linarith [norm_sub_le (1 : ℂ) (z ^ m), norm_one (α := ℂ)]
    rw [mul_min_of_nonneg _ _ zero_le_two]
    exact le_min (h1.trans (by linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity])) h2
  have htv : b (M - 1) + ∑ j ∈ Finset.range (M - 1), |b (j + 1) - b j| ≤ 2 * dyadicPeak a k := by
    have hmem : ∀ j < M, M + j ∈ Set.Ico (2 ^ k) (2 ^ (k + 1)) := fun j hj ↦ by
      rw [Set.mem_Ico]; dsimp only [M] at *; rw [pow_succ]; omega
    rcases hmono with hm | ha'
    · rw [Finset.sum_congr rfl fun j hj ↦ abs_of_nonneg <| sub_nonneg.mpr <|
          hm (hmem j (by have := Finset.mem_range.mp hj; omega))
            (hmem (j + 1) (by have := Finset.mem_range.mp hj; omega)) (by omega),
        Finset.sum_range_sub b (M - 1)]
      have hle : b (M - 1) ≤ dyadicPeak a k := by
        rw [show b (M - 1) = a (2 ^ (k + 1) - 1) by
          dsimp only [b, M]; congr 1; rw [pow_succ]; omega]
        exact le_max_right _ _
      linarith [ha (M + 0)]
    · rw [Finset.sum_congr rfl (g := fun j ↦ b j - b (j + 1)) fun j hj ↦ by
          rw [abs_sub_comm]; exact abs_of_nonneg <| sub_nonneg.mpr <|
            ha' (hmem j (by have := Finset.mem_range.mp hj; omega))
              (hmem (j + 1) (by have := Finset.mem_range.mp hj; omega)) (by omega),
        Finset.sum_range_sub' b (M - 1)]
      have hle : b 0 ≤ dyadicPeak a k := by
        rw [show b 0 = a (2 ^ k) by dsimp only [b, M]; simp]; exact le_max_left _ _
      linarith [dyadicPeak_nonneg ha k]
  set K : ℝ := 2 * min ((2 : ℝ) ^ k) (1 / ‖(1 : ℂ) - z‖)
  have hinner : ‖∑ j ∈ Finset.range M, (b j : ℂ) * z ^ j‖ ≤ 2 * dyadicPeak a k * K := by
    rw [abel_summation_range b z M Nat.one_le_two_pow]
    calc _ ≤ ‖(b (M - 1) : ℂ) * (∑ i ∈ Finset.range M, z ^ i)‖ + ‖∑ j ∈ Finset.range (M - 1),
              ((b (j + 1) - b j : ℝ) : ℂ) * (∑ i ∈ Finset.range (j + 1), z ^ i)‖ := norm_sub_le _ _
      _ ≤ b (M - 1) * K + ∑ j ∈ Finset.range (M - 1), |b (j + 1) - b j| * K :=
          add_le_add (by rw [norm_mul, Complex.norm_of_nonneg (ha _)]; exact
            mul_le_mul_of_nonneg_left (hU_le M le_rfl) (ha _))
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left
                (hU_le (j + 1) (by have := Finset.mem_range.mp hj; omega)) (abs_nonneg _)))
      _ = (b (M - 1) + ∑ j ∈ Finset.range (M - 1), |b (j + 1) - b j|) * K := by
          rw [← Finset.sum_mul, add_mul]
      _ ≤ 2 * dyadicPeak a k * K := mul_le_mul_of_nonneg_right htv (by positivity)
  rw [hshift, norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by dsimp only [K, M]; ring)

private lemma lintegral_tsum_rpow_le_of_dyadic_bound {a : ℕ → ℝ} {p : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hp : 1 < p)
    (hblock : ∀ k : ℕ, MonotoneOn a (Set.Ico (2 ^ k) (2 ^ (k + 1))) ∨
      AntitoneOn a (Set.Ico (2 ^ k) (2 ^ (k + 1))))
    (hsum : ∀ z ∈ ball (0 : ℂ) 1, Summable fun n : ℕ ↦ (a n : ℂ) * z ^ n)
    {B : ℝ≥0∞} (hB : B < ∞)
    (hG : ∀ K : ℕ,
      ∫⁻ z, ENNReal.ofReal (∑ k ∈ Finset.range K,
        dyadicPeak a k * ‖z‖ ^ (2 ^ k) * min ((2 : ℝ) ^ k) (1 / ‖1 - z‖)) ^ p
        ∂diskAreaMeasure ≤ B) :
    ∫⁻ z, ‖∑' n : ℕ, (a n : ℂ) * z ^ n‖ₑ ^ p ∂diskAreaMeasure < ∞ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let G : ℕ → ℂ → ℝ := fun K z ↦ ∑ k ∈ Finset.range K,
    dyadicPeak a k * ‖z‖ ^ (2 ^ k) * min ((2 : ℝ) ^ k) (1 / ‖1 - z‖)
  have hG_nn : ∀ (k : ℕ) (z : ℂ),
      0 ≤ dyadicPeak a k * ‖z‖ ^ (2 ^ k) * min ((2 : ℝ) ^ k) (1 / ‖1 - z‖) := fun k z ↦
    mul_nonneg (mul_nonneg (dyadicPeak_nonneg ha k) (by positivity))
      (le_min (by positivity) (by positivity))
  have hG_mono : ∀ z : ℂ, Monotone fun K ↦ ENNReal.ofReal (G K z) := fun z _ _ h12 ↦
    ENNReal.ofReal_le_ofReal <| Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h12)
      fun k _ _ ↦ hG_nn k z
  have hG_meas : ∀ K : ℕ, Measurable fun z : ℂ ↦ ENNReal.ofReal (G K z) ^ p := fun K ↦
    (ENNReal.measurable_ofReal.comp <| Finset.measurable_sum _ fun _ _ ↦
      ((measurable_const.mul (continuous_norm.measurable.pow_const _)).mul
        (measurable_const.min (measurable_const.div
          (continuous_const.sub continuous_id).norm.measurable)))).pow_const p
  let Gsup : ℂ → ℝ≥0∞ := fun z ↦ ⨆ K : ℕ, ENNReal.ofReal (G K z)
  have hpt : ∀ z ∈ ball (0 : ℂ) 1,
      ‖∑' n : ℕ, (a n : ℂ) * z ^ n‖ₑ ≤ ENNReal.ofReal (a 0) + 4 * Gsup z := fun z hz ↦ by
    refine le_of_tendsto ((continuous_eNorm.tendsto _).comp ((hsum z hz).hasSum.tendsto_sum_nat.comp
        (tendsto_atTop_mono (fun _ ↦ Nat.lt_two_pow_self.le) tendsto_id)))
      (Eventually.of_forall fun K ↦ ?_)
    have hle_real : ‖∑ n ∈ Finset.range (2 ^ K), (a n : ℂ) * z ^ n‖ ≤ a 0 + 4 * G K z := by
      rw [sum_range_pow_two_eq]
      calc ‖(a 0 : ℂ) * z ^ 0 + ∑ k ∈ Finset.range K,
              ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (a n : ℂ) * z ^ n‖
          ≤ ‖(a 0 : ℂ) * z ^ 0‖ + ‖∑ k ∈ Finset.range K,
              ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (a n : ℂ) * z ^ n‖ := norm_add_le _ _
        _ ≤ a 0 + ∑ k ∈ Finset.range K,
              4 * dyadicPeak a k * ‖z‖ ^ (2 ^ k) * min ((2 : ℝ) ^ k) (1 / ‖1 - z‖) := by
            rw [pow_zero, mul_one, Complex.norm_of_nonneg (ha 0)]
            exact add_le_add_right ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦
              norm_sum_dyadic_block_le ha (hblock k) hz) _
        _ = a 0 + 4 * G K z := by
            dsimp only [G]; rw [Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    calc ‖∑ n ∈ Finset.range (2 ^ K), (a n : ℂ) * z ^ n‖ₑ
        ≤ ENNReal.ofReal (a 0 + 4 * G K z) := by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal (a 0) + 4 * ENNReal.ofReal (G K z) := by
          rw [ENNReal.ofReal_add (ha 0) (mul_nonneg (by norm_num)
            (Finset.sum_nonneg fun k _ ↦ hG_nn k z)),
            ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 4 = 4 by norm_num]
      _ ≤ ENNReal.ofReal (a 0) + 4 * Gsup z := by
          gcongr; exact le_iSup (fun K ↦ ENNReal.ofReal (G K z)) K
  have hGsup_int : ∫⁻ z, Gsup z ^ p ∂diskAreaMeasure ≤ B := by
    simp_rw [Gsup, ENNReal.iSup_rpow_of_pos hp0]
    rw [lintegral_iSup hG_meas (fun _ _ h12 z ↦ ENNReal.rpow_le_rpow (hG_mono z h12) hp0.le)]
    exact iSup_le hG
  have h2lt : (2 : ℝ≥0∞) ^ p < ∞ := ENNReal.rpow_lt_top_of_nonneg hp0.le (by norm_num)
  have h4lt : (4 : ℝ≥0∞) ^ p < ∞ := ENNReal.rpow_lt_top_of_nonneg hp0.le (by norm_num)
  have hle_tot : ∫⁻ z, ‖∑' n : ℕ, (a n : ℂ) * z ^ n‖ₑ ^ p ∂diskAreaMeasure ≤
      (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal (a 0) ^ p + (4 : ℝ≥0∞) ^ p * B) :=
    (lintegral_mono_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦
      (ENNReal.rpow_le_rpow (hpt z hz) hp0.le).trans <| (ennreal_add_rpow_le hp0 _ _).trans_eq <|
        by rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le])).trans <| by
      rw [lintegral_const_mul' _ _ h2lt.ne, lintegral_add_left measurable_const,
        lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ h4lt.ne]; gcongr
  exact lt_of_le_of_lt hle_tot <| ENNReal.mul_lt_top h2lt <| ENNReal.add_lt_top.mpr
    ⟨ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top, ENNReal.mul_lt_top h4lt hB⟩

private lemma exists_dyadic_shell {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) :
    ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m ≤ x ∧ x < 2 * (2 : ℝ)⁻¹ ^ m := by
  classical
  have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m ≤ x :=
    let ⟨m, hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num)).eventually (gt_mem_nhds hx0)).exists; ⟨m, hm.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hm0 | hm_pos
  · rw [hm0]; simpa using hx2
  · have hlt : x < (2 : ℝ)⁻¹ ^ (Nat.find hex - 1) := by
      have h := Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one); push Not at h; exact h
    conv_rhs => rw [show Nat.find hex = (Nat.find hex - 1) + 1 by omega, pow_succ]
    linarith

private def dyadicShell (m : ℕ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | (2 : ℝ)⁻¹ ^ m ≤ ‖(1 : ℂ) - z‖ ∧ ‖(1 : ℂ) - z‖ < 2 * (2 : ℝ)⁻¹ ^ m}

private lemma measurableSet_dyadicShell (m : ℕ) : MeasurableSet (dyadicShell m) :=
  isOpen_ball.measurableSet.inter
    ((measurableSet_le measurable_const (continuous_const.sub continuous_id).norm.measurable).inter
      (measurableSet_lt (continuous_const.sub continuous_id).norm.measurable measurable_const))

private lemma inv_norm_one_sub_le_of_mem_dyadicShell {m : ℕ} {z : ℂ} (hz : z ∈ dyadicShell m) :
    1 / ‖(1 : ℂ) - z‖ ≤ (2 : ℝ) ^ m := by
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hz.2.1)]
  exact (by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow] :
    (1 : ℝ) = (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m).trans_le
    (mul_le_mul_of_nonneg_left hz.2.1 (by positivity))

private lemma ball_subset_iUnion_dyadicShell : ball (0 : ℂ) 1 ⊆ ⋃ m : ℕ, dyadicShell m :=
  fun z hz ↦ by
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z_pos : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr <| sub_ne_zero.mpr fun h ↦ by
      have : ‖z‖ = 1 := by rw [← h, norm_one]
      linarith
    obtain ⟨m, hm⟩ := exists_dyadic_shell h1z_pos
      ((norm_sub_le (1 : ℂ) z).trans_lt (by rw [norm_one]; linarith))
    exact mem_iUnion.mpr ⟨m, hz, hm⟩

private lemma diskAreaMeasure_dyadicShell_le (m : ℕ) :
    diskAreaMeasure (dyadicShell m) ≤ ENNReal.ofReal (4 * ((2 : ℝ) ^ (-2 : ℝ)) ^ m) := by
  calc diskAreaMeasure (dyadicShell m)
      ≤ diskAreaMeasure (ball (1 : ℂ) (2 * (2 : ℝ)⁻¹ ^ m)) :=
        measure_mono fun z hz ↦ by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hz.2.2
    _ ≤ ENNReal.ofReal Real.pi⁻¹ * volume (ball (1 : ℂ) (2 * (2 : ℝ)⁻¹ ^ m)) := by
        rw [diskAreaMeasure_def, smul_apply, smul_eq_mul,
          Measure.restrict_apply' isOpen_ball.measurableSet]; gcongr; exact inter_subset_left
    _ = ENNReal.ofReal (4 * ((2 : ℝ) ^ (-2 : ℝ)) ^ m) := by
        rw [Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
          ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h2m : ((2 : ℝ)⁻¹ ^ m) ^ 2 = ((2 : ℝ) ^ (-2 : ℝ)) ^ m := by
          rw [← pow_mul, mul_comm m 2, pow_mul, Real.rpow_neg zero_le_two,
            show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_cast, inv_pow]
        rw [mul_pow, h2m]; field_simp [Real.pi_pos.ne']; norm_num

private lemma lintegral_ofReal_rpow_le_of_dyadicShell {g : ℂ → ℝ} {p : ℝ} {u : ℕ → ℝ≥0∞}
    (hpt : ∀ m, ∀ z ∈ dyadicShell m, ENNReal.ofReal (g z) ^ p ≤ u m) :
    ∫⁻ z, ENNReal.ofReal (g z) ^ p ∂diskAreaMeasure ≤
      ∑' m : ℕ, u m * ENNReal.ofReal (4 * ((2 : ℝ) ^ (-2 : ℝ)) ^ m) := by
  rw [lintegral_diskAreaMeasure_eq_setLIntegral_ball]
  refine ((lintegral_mono_set ball_subset_iUnion_dyadicShell).trans
    (lintegral_iUnion_le _ _)).trans <|
    tsum_le_tsum fun m ↦ (setLIntegral_mono' (measurableSet_dyadicShell m) (hpt m)).trans <| by
      rw [setLIntegral_const]; gcongr; exact diskAreaMeasure_dyadicShell_le m

private lemma memLp_tsum_of_summable_gt_two {a : ℕ → ℝ} {p : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hp2 : 2 < p)
    (hreg : (Monotone a ∨ Antitone a) ∨ ∃ C, IsDyadicBlockComparable a C)
    (hcoeff : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (p - 3)) * (a n) ^ p)
    (hsum : ∀ z ∈ ball (0 : ℂ) 1, Summable fun n : ℕ ↦ (a n : ℂ) * z ^ n)
    (hf_diff : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, (a n : ℂ) * z ^ n) (ball (0 : ℂ) 1)) :
    MemLp (fun z : ℂ ↦ ∑' n : ℕ, (a n : ℂ) * z ^ n) (ENNReal.ofReal p) diskAreaMeasure := by
  have hp : 1 < p := lt_trans one_lt_two hp2
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let c : ℕ → ℝ := dyadicPeak a
  have hc : ∀ k, 0 ≤ c k := dyadicPeak_nonneg ha
  have hcsum := summable_dyadicPeak_rpow ha hp hreg hcoeff
  obtain ⟨C₁, hC₁, hlow⟩ := tsum_dyadic_le_filter_rpow_le (1 : ℝ) hc hp
    (by norm_num : (-2 : ℝ) < 0) (hcsum.congr fun k ↦ by rw [show p - 2 = -2 + p * 1 by ring])
  obtain ⟨C₂, hC₂, hhi⟩ := tsum_dyadic_gt_filter_rpow_le (0 : ℝ) hc hp (sub_pos.mpr hp2)
    (hcsum.congr fun k ↦ by rw [mul_zero, add_zero])
  let S₀ : ℝ := ∑' k : ℕ, ((2 : ℝ) ^ (p - 2)) ^ k * (c k) ^ p
  have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun k ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (hc k) p)
  refine memLp_of_lintegral_enorm_rpow_lt_top hp
    (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hf_diff.continuousOn) ?_
  let B : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ p * 4 * (C₁ + C₂) * S₀)
  refine lintegral_tsum_rpow_le_of_dyadic_bound ha hp (dyadicBlock_mono_or_anti hreg) hsum (B := B)
    ENNReal.ofReal_lt_top fun K ↦ ?_
  let G : ℂ → ℝ := fun z ↦ ∑ k ∈ Finset.range K,
    c k * ‖z‖ ^ (2 ^ k) * min ((2 : ℝ) ^ k) (1 / ‖1 - z‖)
  let P : ℕ → ℝ := fun m ↦ ∑ k ∈ (Finset.range K).filter (· ≤ m), c k * ((2 : ℝ) ^ (1 : ℝ)) ^ k
  let Q : ℕ → ℝ := fun m ↦ ∑ k ∈ (Finset.range K).filter (m < ·), c k * ((2 : ℝ) ^ (0 : ℝ)) ^ k
  have hP_nn : ∀ m, 0 ≤ P m := fun _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) (by positivity)
  have hQ_nn : ∀ m, 0 ≤ Q m := fun _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) (by positivity)
  have hpt : ∀ m, ∀ z ∈ dyadicShell m, ENNReal.ofReal (G z) ^ p ≤
      ENNReal.ofReal ((2 : ℝ) ^ p * ((P m) ^ p + ((2 : ℝ) ^ m * Q m) ^ p)) := fun m z hz ↦ by
    have hG_nn : 0 ≤ G z := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (hc k) (by positivity)) (le_min (by positivity) (by positivity))
    have hG_le : G z ≤ P m + (2 : ℝ) ^ m * Q m := by
      refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul
        (mul_le_of_le_one_right (hc k)
          (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz.1).le))
        (min_le_min_left _ (inv_norm_one_sub_le_of_mem_dyadicShell hz))
        (le_min (by positivity) (by positivity)) (hc k)).trans_eq ?_
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K) (· ≤ m)]
      congr 1
      · exact Finset.sum_congr rfl fun k hk ↦ by
          rw [min_eq_left (pow_le_pow_right₀ one_le_two (Finset.mem_filter.mp hk).2), Real.rpow_one]
      · rw [Finset.mul_sum, show (Finset.range K).filter (fun k ↦ ¬ k ≤ m) =
            (Finset.range K).filter (m < ·) by ext k; simp [not_le]]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [min_eq_right (pow_le_pow_right₀ one_le_two (Finset.mem_filter.mp hk).2.le),
            Real.rpow_zero, one_pow]; ring
    rw [ENNReal.ofReal_rpow_of_nonneg hG_nn hp0.le]
    exact ENNReal.ofReal_le_ofReal <| (Real.rpow_le_rpow hG_nn hG_le hp0.le).trans
      (rpow_add_le_two_rpow_mul_add hp0 (hP_nn m) (mul_nonneg (by positivity) (hQ_nn m)))
  have hterm_eq : ∀ m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ p * ((P m) ^ p + ((2 : ℝ) ^ m * Q m) ^ p)) *
      ENNReal.ofReal (4 * ((2 : ℝ) ^ (-2 : ℝ)) ^ m) = ENNReal.ofReal (4 * (2 : ℝ) ^ p) *
        (ENNReal.ofReal (((2 : ℝ) ^ (-2 : ℝ)) ^ m * (P m) ^ p) +
          ENNReal.ofReal (((2 : ℝ) ^ (p - 2)) ^ m * (Q m) ^ p)) := fun m ↦ by
    rw [← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_add
      (mul_nonneg (by positivity) (Real.rpow_nonneg (hP_nn m) p))
      (mul_nonneg (by positivity) (Real.rpow_nonneg (hQ_nn m) p)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) (hQ_nn m), rpow_pow_eq zero_le_two,
      ← show ((2 : ℝ) ^ (-2 : ℝ)) ^ m * ((2 : ℝ) ^ p) ^ m = ((2 : ℝ) ^ (p - 2)) ^ m by
        rw [two_rpow_pow_mul, show (-2 : ℝ) + p = p - 2 by ring]]
    ring
  calc ∫⁻ z, ENNReal.ofReal (G z) ^ p ∂diskAreaMeasure
      ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ p) *
          ((∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-2 : ℝ)) ^ m * (P m) ^ p)) +
            (∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (p - 2)) ^ m * (Q m) ^ p))) := by
        rw [← tsum_add, ← ENNReal.tsum_mul_left]
        exact (lintegral_ofReal_rpow_le_of_dyadicShell hpt).trans_eq (tsum_congr hterm_eq)
    _ ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ p) *
          (ENNReal.ofReal (C₁ * S₀) + ENNReal.ofReal (C₂ * S₀)) := by
        gcongr
        · exact (hlow K).trans_eq <| by
            congr 2; exact tsum_congr fun k ↦ by rw [show (-2 : ℝ) + p * 1 = p - 2 by ring]
        · exact (hhi K).trans_eq <| by
            congr 2; exact tsum_congr fun k ↦ by simp [mul_zero, add_zero]
    _ = B := by
        rw [← ENNReal.ofReal_add (mul_nonneg hC₁.le hS₀_nn) (mul_nonneg hC₂.le hS₀_nn),
          ← ENNReal.ofReal_mul (by positivity)]; dsimp only [B]; congr 1; ring

private lemma radial_pow_dyadic_decay {r : ℝ} {j k : ℕ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 - (2 : ℝ)⁻¹ ^ (j + 1)) (hjk : j < k) :
    r ^ (2 ^ k) ≤ 4 * ((2 : ℝ) ^ (-2 : ℝ)) ^ (k - j) := by
  set d : ℕ := k - j - 1
  have hnn : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ (j + 1) := by
    linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) (n := j + 1)]
  have hexp1 : (1 - (2 : ℝ)⁻¹ ^ (j + 1)) ^ (2 ^ (j + 1)) ≤ (2 : ℝ)⁻¹ := by
    have hbase : 1 - (2 : ℝ)⁻¹ ^ (j + 1) ≤ Real.exp (-((2 : ℝ)⁻¹ ^ (j + 1))) := by
      linarith [Real.add_one_le_exp (-((2 : ℝ)⁻¹ ^ (j + 1)))]
    have h2 : (1 - (2 : ℝ)⁻¹ ^ (j + 1)) ^ (2 ^ (j + 1)) ≤ Real.exp (-1) :=
      (pow_le_pow_left₀ hnn hbase (2 ^ (j + 1))).trans_eq <| by
        rw [← Real.exp_nat_mul]; congr 1
        rw [mul_neg, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    exact h2.trans <| by
      rw [Real.exp_neg]; exact inv_anti₀ zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h2d : 2 * d ≤ 2 ^ d := by
    induction d with
    | zero => norm_num
    | succ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · norm_num
      · have : 2 ≤ 2 ^ d :=
          (show 2 = 2 ^ 1 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) hd)
        rw [pow_succ]; omega
  calc r ^ (2 ^ k) ≤ (1 - (2 : ℝ)⁻¹ ^ (j + 1)) ^ (2 ^ k) := pow_le_pow_left₀ hr0 hr _
    _ = ((1 - (2 : ℝ)⁻¹ ^ (j + 1)) ^ (2 ^ (j + 1))) ^ (2 ^ d) := by
        rw [show k = (j + 1) + d by omega, pow_add 2 (j + 1) d, pow_mul]
    _ ≤ (2 : ℝ)⁻¹ ^ (2 ^ d) := pow_le_pow_left₀ (pow_nonneg hnn _) hexp1 _
    _ ≤ (2 : ℝ)⁻¹ ^ (2 * d) := pow_le_pow_of_le_one (by positivity) (by norm_num) h2d
    _ = 4 * ((2 : ℝ) ^ (-2 : ℝ)) ^ (k - j) := by
        rw [show k - j = d + 1 by omega, pow_succ, pow_mul, Real.rpow_neg zero_le_two,
          show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_cast, inv_pow]; norm_num; ring

private lemma circle_lintegral_forelliRudin_le {p C_FR r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hFR : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p) ≤ C_FR * (1 - r) ^ (1 - p)) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖(1 : ℂ) - circleMap 0 r θ‖ ^ (-p)) ≤
      ENNReal.ofReal (C_FR * (1 - r) ^ (1 - p)) := by
  have hcont_θ : Continuous fun θ : ℝ ↦ ‖(1 : ℂ) - circleMap 0 r θ‖ ^ (-p) :=
    ((continuous_const.sub (continuous_circleMap 0 r)).norm).rpow_const fun θ ↦ Or.inl <|
      (norm_pos_iff.mpr <| sub_ne_zero.mpr fun h ↦ by
        have : ‖circleMap 0 r θ‖ = 1 := by rw [← h, norm_one]
        simp [circleMap, abs_of_pos hr.1] at this; linarith [hr.2]).ne'
  have hper : Function.Periodic (fun θ : ℝ ↦ ‖(1 : ℂ) - circleMap 0 r θ‖ ^ (-p)) (2 * Real.pi) :=
    fun θ ↦ congrArg (fun z : ℂ ↦ ‖(1 : ℂ) - z‖ ^ (-p)) (periodic_circleMap 0 r θ)
  rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont_θ.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ by positivity),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hs := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hs; rw [hs]
  simp_rw [show ∀ θ : ℝ, circleMap 0 r θ = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) from
    fun θ ↦ by simp [circleMap, mul_comm]]
  exact ENNReal.ofReal_le_ofReal hFR

private lemma memLp_tsum_of_summable_lt_two {a : ℕ → ℝ} {p : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hp1 : 1 < p) (hp2 : p < 2)
    (hreg : (Monotone a ∨ Antitone a) ∨ ∃ C, IsDyadicBlockComparable a C)
    (hcoeff : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (p - 3)) * (a n) ^ p)
    (hsum : ∀ z ∈ ball (0 : ℂ) 1, Summable fun n : ℕ ↦ (a n : ℂ) * z ^ n)
    (hf_diff : DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, (a n : ℂ) * z ^ n) (ball (0 : ℂ) 1)) :
    MemLp (fun z : ℂ ↦ ∑' n : ℕ, (a n : ℂ) * z ^ n) (ENNReal.ofReal p) diskAreaMeasure := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  let c : ℕ → ℝ := dyadicPeak a
  have hc : ∀ k, 0 ≤ c k := dyadicPeak_nonneg ha
  have hcsum := summable_dyadicPeak_rpow ha hp1 hreg hcoeff
  obtain ⟨C₂, hC₂, hU⟩ := tsum_dyadic_le_filter_rpow_le (0 : ℝ) hc hp1 (sub_neg.mpr hp2)
    (hcsum.congr fun k ↦ by rw [mul_zero, add_zero])
  obtain ⟨C₃, hC₃, hV⟩ := tsum_dyadic_gt_filter_rpow_le (-2 : ℝ) hc hp1
    (by linarith : (0 : ℝ) < 3 * p - 2)
    (hcsum.congr fun k ↦ by rw [show p - 2 = (3 * p - 2) + p * (-2) by ring])
  obtain ⟨C_FR, hC_FR, hFR⟩ := forelliRudin_circle_integral_le hp1
  let S₀ : ℝ := ∑' k : ℕ, ((2 : ℝ) ^ (p - 2)) ^ k * (c k) ^ p
  have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun k ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (hc k) p)
  refine memLp_of_lintegral_enorm_rpow_lt_top hp1
    (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hf_diff.continuousOn) ?_
  let B₂ : ℝ := Real.pi⁻¹ * C_FR * (2 : ℝ) ^ (p - 2) * (2 : ℝ) ^ p * (C₂ + (4 : ℝ) ^ p * C₃) * S₀
  refine lintegral_tsum_rpow_le_of_dyadic_bound ha hp1 (dyadicBlock_mono_or_anti hreg) hsum
    (B := ENNReal.ofReal B₂) ENNReal.ofReal_lt_top fun K ↦ ?_
  let G : ℂ → ℝ := fun z ↦ ∑ k ∈ Finset.range K,
    c k * ‖z‖ ^ (2 ^ k) * min ((2 : ℝ) ^ k) (1 / ‖1 - z‖)
  let R : ℝ → ℝ := fun r ↦ ∑ k ∈ Finset.range K, c k * r ^ (2 ^ k)
  have hR_nn : ∀ r, 0 ≤ r → 0 ≤ R r := fun _ hr ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) (pow_nonneg hr _)
  have hH_meas : Measurable fun z : ℂ ↦ ENNReal.ofReal (‖(1 : ℂ) - z‖ ^ (-p) * (R ‖z‖) ^ p) :=
    ENNReal.measurable_ofReal.comp <|
      ((continuous_const.sub continuous_id).norm.measurable.pow_const (-p)).mul
        ((Finset.measurable_sum _ fun _ _ ↦
          measurable_const.mul (continuous_norm.measurable.pow_const _)).pow_const p)
  have hG_le_H : ∫⁻ z, ENNReal.ofReal (G z) ^ p ∂diskAreaMeasure ≤
      ∫⁻ z, ENNReal.ofReal (‖(1 : ℂ) - z‖ ^ (-p) * (R ‖z‖) ^ p) ∂diskAreaMeasure :=
    lintegral_mono_ae <| ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
      have h1z : 0 < ‖(1 : ℂ) - z‖ := norm_pos_iff.mpr <| sub_ne_zero.mpr fun h ↦ by
        have : ‖z‖ = 1 := by rw [← h, norm_one]
        linarith [mem_ball_zero_iff.mp hz]
      have hG_nn : 0 ≤ G z := Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (hc k) (by positivity)) (le_min (by positivity) (by positivity))
      have hpt : G z ≤ (1 / ‖(1 : ℂ) - z‖) * R ‖z‖ := by
        dsimp only [G, R]; rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦ by
          rw [mul_comm (1 / ‖(1 : ℂ) - z‖)]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (hc k) (by positivity))
      rw [ENNReal.ofReal_rpow_of_nonneg hG_nn hp0.le]
      exact ENNReal.ofReal_le_ofReal <| (Real.rpow_le_rpow hG_nn hpt hp0.le).trans_eq <| by
        rw [Real.mul_rpow (by positivity) (hR_nn ‖z‖ (norm_nonneg z)),
          one_div, Real.inv_rpow h1z.le, ← Real.rpow_neg h1z.le]
  refine hG_le_H.trans ?_
  rw [lintegral_diskAreaMeasure_eq_polar _ hH_meas]
  have hθ_bound : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal r * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (‖(1 : ℂ) - circleMap 0 r θ‖ ^ (-p) * (R ‖circleMap 0 r θ‖) ^ p) ≤
        ENNReal.ofReal C_FR * ENNReal.ofReal ((1 - r) ^ (1 - p) * (R r) ^ p) := fun r hr ↦ by
    have hpull : ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (‖(1 : ℂ) - circleMap 0 r θ‖ ^ (-p) * (R ‖circleMap 0 r θ‖) ^ p) =
        ENNReal.ofReal ((R r) ^ p) * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (‖(1 : ℂ) - circleMap 0 r θ‖ ^ (-p)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun θ ↦ by
        rw [show ‖circleMap 0 r θ‖ = r by simp [circleMap, abs_of_pos hr.1],
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (hR_nn r hr.1.le) p), mul_comm]
    rw [hpull]
    calc _ ≤ 1 * (ENNReal.ofReal ((R r) ^ p) * ENNReal.ofReal (C_FR * (1 - r) ^ (1 - p))) := by
          gcongr
          · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr.2.le
          · exact circle_lintegral_forelliRudin_le hr (hFR r ⟨hr.1.le, hr.2⟩)
      _ = _ := by
          rw [one_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hR_nn r hr.1.le) p),
            ← ENNReal.ofReal_mul hC_FR.le]; congr 1; ring
  let Jset : ℕ → Set ℝ := fun j ↦ Ioc (1 - (2 : ℝ)⁻¹ ^ j) (1 - (2 : ℝ)⁻¹ ^ (j + 1))
  have hIoo_sub : Ioo (0 : ℝ) 1 ⊆ ⋃ j : ℕ, Jset j := fun r hr ↦ by
    obtain ⟨m, hm1, hm2⟩ := exists_dyadic_shell (sub_pos.mpr hr.2) (by linarith [hr.1])
    have hm_pos : 0 < m := by
      by_contra h0; rw [show m = 0 by omega, pow_zero] at hm1; linarith [hr.1]
    exact mem_iUnion.mpr ⟨m - 1,
      by rw [show m = (m - 1) + 1 by omega, pow_succ] at hm2; linarith,
      by rw [show m - 1 + 1 = m by omega]; linarith⟩
  let U : ℕ → ℝ := fun j ↦ ∑ k ∈ (Finset.range K).filter (· ≤ j), c k * ((2 : ℝ) ^ (0 : ℝ)) ^ k
  let V : ℕ → ℝ := fun j ↦ ∑ k ∈ (Finset.range K).filter (j < ·), c k * ((2 : ℝ) ^ (-2 : ℝ)) ^ k
  have hU_nn : ∀ j, 0 ≤ U j := fun _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) (by positivity)
  have hV_nn : ∀ j, 0 ≤ V j := fun _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) (by positivity)
  have hJ_bound : ∀ j : ℕ,
      ∫⁻ r in Jset j, ENNReal.ofReal ((1 - r) ^ (1 - p) * (R r) ^ p) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (p - 2) * (2 : ℝ) ^ p) *
          (ENNReal.ofReal (((2 : ℝ) ^ (p - 2)) ^ j * (U j) ^ p) +
            ENNReal.ofReal ((4 : ℝ) ^ p) *
              ENNReal.ofReal (((2 : ℝ) ^ (3 * p - 2)) ^ j * (V j) ^ p)) := fun j ↦ by
    have hptJ : ∀ r ∈ Jset j, ENNReal.ofReal ((1 - r) ^ (1 - p) * (R r) ^ p) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (p - 1)) ^ (j + 1) * (2 : ℝ) ^ p *
          ((U j) ^ p + (4 : ℝ) ^ p * ((2 : ℝ) ^ (2 * p)) ^ j * (V j) ^ p)) := fun r hr ↦ by
      have hr0 : 0 ≤ r := by
        linarith [hr.1, pow_le_one₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) (n := j)]
      have h1r : (1 - r) ^ (1 - p) ≤ ((2 : ℝ) ^ (p - 1)) ^ (j + 1) :=
        (Real.rpow_le_rpow_of_nonpos (x := (2 : ℝ)⁻¹ ^ (j + 1)) (by positivity)
          (by linarith [hr.2]) (by linarith)).trans_eq <| by
            rw [rpow_pow_eq (by positivity), Real.inv_rpow zero_le_two,
              ← Real.rpow_neg zero_le_two]; congr 2; ring
      have hRr : R r ≤ U j + 4 * ((2 : ℝ) ^ (2 : ℝ)) ^ j * V j := by
        dsimp only [R]; rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K) (· ≤ j)]
        refine add_le_add (Finset.sum_le_sum fun k _ ↦ by
          rw [Real.rpow_zero, one_pow, mul_one]
          exact mul_le_of_le_one_right (hc k) (pow_le_one₀ hr0
            (by linarith [hr.2, show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (j + 1) by positivity]))) ?_
        rw [show (Finset.range K).filter (fun k ↦ ¬ k ≤ j) = (Finset.range K).filter (j < ·) by
          ext k; simp [not_le], Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hjk : j < k := (Finset.mem_filter.mp hk).2
        have hsp : ((2 : ℝ) ^ (-2 : ℝ)) ^ (k - j) =
            ((2 : ℝ) ^ (2 : ℝ)) ^ j * ((2 : ℝ) ^ (-2 : ℝ)) ^ k := by
          conv_rhs => rw [show k = (k - j) + j by omega, pow_add, ← mul_assoc,
            mul_comm (((2 : ℝ) ^ (2 : ℝ)) ^ j), mul_assoc, two_rpow_pow_mul,
            show (2 : ℝ) + -2 = 0 by ring, Real.rpow_zero, one_pow, mul_one]
        exact (mul_le_mul_of_nonneg_left (radial_pow_dyadic_decay hr0 hr.2 hjk) (hc k)).trans_eq
          (by rw [hsp]; ring)
      have hRp : (R r) ^ p ≤ (2 : ℝ) ^ p *
          ((U j) ^ p + (4 : ℝ) ^ p * ((2 : ℝ) ^ (2 * p)) ^ j * (V j) ^ p) :=
        ((Real.rpow_le_rpow (hR_nn r hr0) hRr hp0.le).trans (rpow_add_le_two_rpow_mul_add hp0
          (hU_nn j) (mul_nonneg (by positivity) (hV_nn j)))).trans_eq <| by
            rw [Real.mul_rpow (by positivity) (hV_nn j),
              Real.mul_rpow (by norm_num) (by positivity), two_rpow_pow_rpow]
      exact ENNReal.ofReal_le_ofReal <| by
        rw [mul_assoc]
        exact mul_le_mul h1r hRp (Real.rpow_nonneg (hR_nn r hr0) p) (by positivity)
    have hvol : volume (Jset j) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 1)) := by
      dsimp only [Jset]; rw [Real.volume_Ioc]; congr 1; rw [pow_succ]; ring
    refine ((setLIntegral_mono' measurableSet_Ioc hptJ).trans_eq
      (by rw [setLIntegral_const, hvol])).trans_eq ?_
    rw [← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (Real.rpow_nonneg (hU_nn j) p))
        (mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.rpow_nonneg (hV_nn j) p))),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hs1 : ((2 : ℝ) ^ (p - 1)) ^ (j + 1) * (2 : ℝ)⁻¹ ^ (j + 1) =
        (2 : ℝ) ^ (p - 2) * ((2 : ℝ) ^ (p - 2)) ^ j := by
      rw [← mul_pow, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
        ← Real.rpow_add zero_lt_two, show (p - 1) + -1 = p - 2 by ring, pow_succ, mul_comm]
    have hs2 : ((2 : ℝ) ^ (p - 2)) ^ j * ((2 : ℝ) ^ (2 * p)) ^ j = ((2 : ℝ) ^ (3 * p - 2)) ^ j := by
      rw [two_rpow_pow_mul, show (p - 2) + 2 * p = 3 * p - 2 by ring]
    calc _ = ((((2 : ℝ) ^ (p - 1)) ^ (j + 1) * (2 : ℝ)⁻¹ ^ (j + 1)) * (2 : ℝ) ^ p) *
            ((U j) ^ p + (4 : ℝ) ^ p * ((2 : ℝ) ^ (2 * p)) ^ j * (V j) ^ p) := by ring
      _ = _ := by rw [hs1, ← hs2]; ring
  calc _ ≤ ENNReal.ofReal (Real.pi⁻¹ * C_FR) *
          ∑' j : ℕ, ∫⁻ r in Jset j, ENNReal.ofReal ((1 - r) ^ (1 - p) * (R r) ^ p) := by
        refine (mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioo hθ_bound)
          zero_le).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
        gcongr; exact (lintegral_mono_set hIoo_sub).trans (lintegral_iUnion_le _ _)
    _ ≤ ENNReal.ofReal (Real.pi⁻¹ * C_FR) * (ENNReal.ofReal ((2 : ℝ) ^ (p - 2) * (2 : ℝ) ^ p) *
          (ENNReal.ofReal (C₂ * S₀) +
            ENNReal.ofReal ((4 : ℝ) ^ p) * ENNReal.ofReal (C₃ * S₀))) := by
        gcongr; refine (tsum_le_tsum hJ_bound).trans ?_
        rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left]; gcongr
        · exact (hU K).trans_eq <| by
            congr 2; exact tsum_congr fun k ↦ by simp [mul_zero, add_zero]
        · exact (hV K).trans_eq <| by
            congr 2; exact tsum_congr fun k ↦ by rw [show (3 * p - 2) + p * (-2) = p - 2 by ring]
    _ = ENNReal.ofReal B₂ := by
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (mul_nonneg hC₂.le hS₀_nn) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        dsimp only [B₂]; congr 1; ring

/-- **Converse Buckley--Koskela--Vukoti\'c Taylor coefficient criterion**: if $a_n \ge 0$,
$1 < p < \infty$, $(a_n)$ is globally monotonic or dyadic-block comparable, and
$\sum_{n=0}^{\infty} (n + 1)^{p - 3} a_n^p < \infty$, then $f(z) = \sum_{n=0}^{\infty} a_n z^n$
converges on the open unit disc $\mathbb{D}$, is holomorphic on $\mathbb{D}$, and belongs to
$L^p(\mathbb{D}, \mathrm{d}A)$. -/
theorem memLp_tsum_of_summable_rpow_mul_pow {a : ℕ → ℝ} {p : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hp : 1 < p)
    (hreg : (Monotone a ∨ Antitone a) ∨ ∃ C, IsDyadicBlockComparable a C)
    (hcoeff : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (p - 3)) * (a n) ^ p) :
    (∀ z ∈ ball (0 : ℂ) 1, Summable fun n : ℕ ↦ (a n : ℂ) * z ^ n) ∧
      DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n : ℕ, (a n : ℂ) * z ^ n) (ball (0 : ℂ) 1) ∧
      MemLp (fun z : ℂ ↦ ∑' n : ℕ, (a n : ℂ) * z ^ n) (ENNReal.ofReal p) diskAreaMeasure := by
  have hsum := summable_coe_mul_pow_of_summable_rpow ha hp hcoeff
  have hdiff := differentiableOn_tsum_of_summable_ball hsum
  refine ⟨hsum, hdiff, ?_⟩
  rcases lt_trichotomy p 2 with hp2 | rfl | hp2
  · exact memLp_tsum_of_summable_lt_two ha hp hp2 hreg hcoeff hsum hdiff
  · exact memLp_tsum_of_summable_two hcoeff hsum hdiff
  · exact memLp_tsum_of_summable_gt_two ha hp2 hreg hcoeff hsum hdiff

end ConverseDirection

/-! ### Combined Characterization and Geometric-Series Sharpness -/

/-- **Buckley--Koskela--Vukoti\'c Taylor coefficient characterization** (Proposition 2.4): for
$a_n \ge 0$, $1 < p < \infty$, globally monotonic or dyadic-block comparable $(a_n)$, and a power
series $f(z) = \sum_{n=0}^{\infty} a_n z^n$ converging on $\mathbb{D}$, one has
$f \in L^p(\mathbb{D}, \mathrm{d}A)$ if and only if
$\sum_{n=0}^{\infty} (n + 1)^{p - 3} a_n^p < \infty$. -/
theorem memLp_tsum_iff_summable_rpow_mul_pow {a : ℕ → ℝ} {p : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hp : 1 < p)
    (hreg : (Monotone a ∨ Antitone a) ∨ ∃ C, IsDyadicBlockComparable a C)
    (hsum : ∀ z ∈ ball (0 : ℂ) 1, Summable fun n : ℕ ↦ (a n : ℂ) * z ^ n) :
    MemLp (fun z : ℂ ↦ ∑' n : ℕ, (a n : ℂ) * z ^ n) (ENNReal.ofReal p) diskAreaMeasure ↔
      Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (p - 3)) * (a n) ^ p :=
  ⟨summable_rpow_mul_pow_of_memLp_tsum ha hp hreg hsum,
    fun h ↦ (memLp_tsum_of_summable_rpow_mul_pow ha hp hreg h).2.2⟩

/-- **Sharpness witness on the geometric series**: for $1 < p < \infty$, the power series
$z \mapsto \sum_{n=0}^{\infty} z^n$ belongs to $L^p(\mathbb{D}, \mathrm{d}A)$ if and only if
$p < 2$. -/
theorem memLp_tsum_pow_iff {p : ℝ} (hp : 1 < p) :
    MemLp (fun z : ℂ ↦ ∑' n : ℕ, z ^ n) (ENNReal.ofReal p) diskAreaMeasure ↔ p < 2 := by
  rw [show (fun z : ℂ ↦ ∑' n : ℕ, z ^ n) =
      fun z : ℂ ↦ ∑' n : ℕ, (((fun _ : ℕ ↦ (1 : ℝ)) n : ℂ)) * z ^ n by funext z; simp,
    memLp_tsum_iff_summable_rpow_mul_pow (fun _ ↦ zero_le_one) hp (Or.inl (Or.inl monotone_const))
      fun z hz ↦ by simpa using summable_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz),
    show (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (p - 3)) * (1 : ℝ) ^ p) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (p - 3) by funext n; simp,
    summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (p - 3)) 1, Real.summable_nat_rpow]
  constructor <;> intro h <;> linarith

end Complex
