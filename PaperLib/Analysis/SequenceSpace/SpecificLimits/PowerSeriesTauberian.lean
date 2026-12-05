/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecificLimits.CesaroTauberian

import TauCeti.Analysis.Polynomial.Integral
import TauCeti.Analysis.Polynomial.OneSidedApproximation

/-!
# Power-Series Tauberian Theorems of Tauber, Hardy–Littlewood–Karamata, and Littlewood

Power-series Tauberian theorems as `r → 1⁻` (`𝓝[<] 1`) built on `CesaroTauberian` under standard
Lean axioms: Tauber's Banach-space criterion and $o(1/n)$ theorem, the Hardy–Littlewood–Karamata
Abelian–Tauberian equivalence via Karamata's polynomial approximation on `[0, 1]`, Littlewood's
$O(1/n)$ theorem, and Grandi / alternating harmonic sharpness and active examples.

## Main results

* `PaperLib.Filter.tendsto_sum_range_iff_tendsto_tsum_pow_and_zero`,
  `PaperLib.Filter.summable_norm_pow_smul_of_tendsto_nsmul_zero`,
  `PaperLib.Filter.tendsto_sum_range_of_tendsto_tsum_pow_of_tendsto_nsmul_zero`: Tauber's
  necessary and sufficient criterion, $o(1/n)$ absolute summability on `(-1, 1)`, and Tauber's
  $o(1/n)$ theorem.
* `PaperLib.Real.tendsto_one_sub_mul_tsum_pow_iff_tendsto_cesaro`: Hardy–Littlewood–Karamata
  Abelian–Tauberian equivalence for bounded-below real sequences.
* `PaperLib.Real.summable_abs_mul_pow_of_abs_le_div`,
  `PaperLib.Real.tendsto_sum_range_of_tendsto_tsum_pow_of_abs_le_div`: absolute summability on
  `(-1, 1)` and Littlewood's $O(1/n)$ power-series Tauberian theorem.
* `PaperLib.Real.tendsto_cesaroSeriesMean_neg_one_pow`,
  `PaperLib.Real.summable_neg_one_pow_mul_pow`,
  `PaperLib.Real.tendsto_tsum_neg_one_pow_mul_pow`,
  `PaperLib.Real.not_tendsto_sum_range_neg_one_pow`,
  `PaperLib.Real.exists_abs_eq_inv_succ_and_not_tendsto_mul_zero_and_tendsto_sum_range`: Grandi's
  $O(1)$ sharpness results and the alternating harmonic active example for Littlewood's theorem.

## References

* G. H. Hardy and J. E. Littlewood, *Tauberian theorems concerning power series and Dirichlet's
  series whose coefficients are positive*, Proc. London Math. Soc. (2) 13 (1914), 174–191,
  doi:10.1112/plms/s2-13.1.174.
* G. H. Hardy and J. E. Littlewood, *Notes on the theory of series (XI): On Tauberian theorems*,
  Proc. London Math. Soc. (2) 30 (1930), 23–37, doi:10.1112/plms/s2-30.1.23.
* J. Karamata, *Über die Hardy-Littlewoodschen Umkehrungen des Abelschen Stetigkeitssatzes*,
  Math. Z. 32 (1930), 319–320, doi:10.1007/bf01194636.
* N. Wiener, *Tauberian theorems*, Ann. of Math. (2) 33 (1932), 1–100, doi:10.2307/1968102.
* J. Korevaar, *Tauberian Theory: A Century of Developments*, Grundlehren Math. Wiss. 329,
  Springer, 2004/2010, doi:10.1007/978-3-662-10225-1.
* J. B. Conway, *A Course in Functional Analysis*, Grad. Texts in Math. 96, Springer, 1985,
  doi:10.1007/978-1-4757-3828-5.
-/

public section

open Filter Real
open scoped Topology

namespace PaperLib.Filter

private lemma sum_range_succ_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w : ℕ → ℝ) (v : ℕ → E) (A m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), w (j + A) • (v (j + A + 1) - v (j + A)) =
      w (m + A) • v (m + 1 + A) - w A • v A +
        ∑ j ∈ Finset.range m, (w (j + A) - w (j + 1 + A)) • v (j + 1 + A) := by
  induction m with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, Finset.range_zero,
      Finset.sum_empty, add_zero, smul_sub, Nat.add_comm 1 A]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; simp only [smul_sub, sub_smul]
    rw [show m + 1 + A + 1 = m + 1 + 1 + A by omega]; abel

private lemma sum_range_succ_mul_diff (w : ℕ → ℝ) (A m : ℕ) :
    w (m + A) * ((m + 1 + A : ℕ) : ℝ) +
      ∑ j ∈ Finset.range m, (w (j + A) - w (j + 1 + A)) * ((j + 1 + A : ℕ) : ℝ) =
      w A * (A : ℝ) + ∑ j ∈ Finset.range (m + 1), w (j + A) := by
  have hid := sum_range_succ_smul_sub w (fun k : ℕ ↦ (k : ℝ)) A m
  have hlin : ∑ j ∈ Finset.range (m + 1), w (j + A) • (((j + A + 1 : ℕ) : ℝ) - ((j + A : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range (m + 1), w (j + A) :=
    Finset.sum_congr rfl fun _ _ ↦ by push_cast; simp only [smul_eq_mul]; ring
  rw [hlin] at hid; simp only [smul_eq_mul] at hid; linarith

private lemma one_sub_pow_div_antitone {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 - r ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) ≤ (1 - r ^ k) / (k : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 hk)]
  have hgeom (n : ℕ) : 1 - r ^ n = (1 - r) * ∑ j ∈ Finset.range n, r ^ j := by
    linarith [geom_sum_mul_neg r n]
  rw [hgeom (k + 1), hgeom k]
  have hle : (k : ℝ) * r ^ k ≤ ∑ j ∈ Finset.range k, r ^ j :=
    (show (k : ℝ) * r ^ k = ∑ _ ∈ Finset.range k, r ^ k by simp).trans_le
      (Finset.sum_le_sum fun j hj ↦ pow_le_pow_of_le_one hr0 hr1 (Finset.mem_range.1 hj).le)
  have hsum : (∑ j ∈ Finset.range (k + 1), r ^ j) * (k : ℝ) ≤
      (∑ j ∈ Finset.range k, r ^ j) * ((k + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]; linarith
  nlinarith

private lemma one_sub_pow_le_mul {r : ℝ} (hr0 : 0 ≤ r) (k : ℕ) :
    1 - r ^ k ≤ (1 - r) * (k : ℝ) := by
  have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) k
  rw [add_sub_cancel] at h
  linarith

/-! ### Tauber's first and second theorems in complete seminormed spaces -/

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tauber_head_norm_le {a : ℕ → E} {ε : ℝ} (hε : 0 < ε) {M₀ N : ℕ}
    (hM₀ : 2 ≤ M₀) (hN : M₀ + 1 ≤ N)
    (hv_bound : ∀ {m : ℕ}, M₀ ≤ m → ‖∑ k ∈ Finset.range m, (k : ℝ) • a k‖ ≤ (ε / 8) * (m : ℝ)) :
    ‖∑ k ∈ Finset.range N, (1 - (1 - (N : ℝ)⁻¹) ^ k) • a k‖ ≤
      (N : ℝ)⁻¹ * (∑ k ∈ Finset.range M₀, ‖∑ j ∈ Finset.range k, (j : ℝ) • a j‖) + ε / 8 := by
  let v : ℕ → E := fun m ↦ ∑ k ∈ Finset.range m, (k : ℝ) • a k
  have hv_sub (k : ℕ) : v (k + 1) - v k = (k : ℝ) • a k := by
    simp only [v, Finset.sum_range_succ, add_sub_cancel_left]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set r : ℝ := 1 - (N : ℝ)⁻¹
  have hr0 : 0 ≤ r := sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N)))
  have hr1 : r ≤ 1 := sub_le_self 1 (inv_nonneg.2 hNpos.le)
  let c : ℕ → ℝ := fun k ↦ (1 - r ^ k) / (k : ℝ)
  have hc_nonneg (k : ℕ) : 0 ≤ c k := div_nonneg (sub_nonneg.2 (pow_le_one₀ hr0 hr1)) k.cast_nonneg
  have hc_le (k : ℕ) (hk : 1 ≤ k) : c k ≤ (N : ℝ)⁻¹ := by
    rw [div_le_iff₀ (Nat.cast_pos.2 hk), show (N : ℝ)⁻¹ = 1 - r by dsimp only [r]; ring]
    exact one_sub_pow_le_mul hr0 k
  have hc_anti (k : ℕ) (hk : 1 ≤ k) : 0 ≤ c k - c (k + 1) :=
    sub_nonneg.2 (one_sub_pow_div_antitone hr0 hr1 hk)
  -- Step 1: Rewrite the head difference by summation by parts with weights `c k`.
  set m : ℕ := N - 2; have hm1N : m + 1 + 1 = N := by omega
  have hhead_eq : ∑ k ∈ Finset.range N, (1 - r ^ k) • a k =
      c (m + 1) • v N + ∑ j ∈ Finset.range m, (c (j + 1) - c (j + 1 + 1)) • v (j + 1 + 1) := by
    have h0 : ∑ k ∈ Finset.range N, (1 - r ^ k) • a k =
        ∑ j ∈ Finset.range (m + 1), c (j + 1) • (v (j + 1 + 1) - v (j + 1)) := by
      rw [show N = 1 + (m + 1) by omega,
        Finset.sum_range_add (fun k ↦ (1 - r ^ k) • a k) 1 (m + 1)]
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, sub_self, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [Nat.add_comm 1 j, hv_sub (j + 1), smul_smul]; dsimp only [c]
        rw [div_mul_cancel₀ _ (by positivity : ((j + 1 : ℕ) : ℝ) ≠ 0)]
    rw [h0, sum_range_succ_smul_sub c v 1 m, show v 1 = 0 by simp [v], smul_zero, sub_zero, hm1N]
  -- Step 2: Bound the total scalar weight of the summation-by-parts terms by `1`.
  have hhead_scalar : c (m + 1) * (N : ℝ) +
      ∑ j ∈ Finset.range m, (c (j + 1) - c (j + 1 + 1)) * ((j + 1 + 1 : ℕ) : ℝ) ≤ 1 := by
    have hid := sum_range_succ_mul_diff c 1 m; rw [hm1N, Nat.cast_one, mul_one] at hid
    have hsum_le : ∑ j ∈ Finset.range (m + 1), c (j + 1) ≤ ((m + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ :=
      (Finset.sum_le_sum fun j _ ↦ hc_le (j + 1) (by omega)).trans_eq (by simp)
    have htot : (N : ℝ)⁻¹ + ((m + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ = 1 :=
      (show (N : ℝ)⁻¹ + ((m + 1 : ℕ) : ℝ) * (N : ℝ)⁻¹ = ((m + 2 : ℕ) : ℝ) * (N : ℝ)⁻¹ by
        push_cast; ring).trans (by rw [show m + 2 = N by omega]; exact mul_inv_cancel₀ hNpos.ne')
    linarith [hc_le 1 le_rfl]
  -- Step 3: Split the intermediate sum at `K = M₀ - 2` and apply `hv_bound` on `k ≥ M₀`.
  rw [hhead_eq]
  have hvN : ‖c (m + 1) • v N‖ ≤ (ε / 8) * (c (m + 1) * (N : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hv_bound (by omega)) (hc_nonneg _)).trans_eq (by ring)
  set C₀ : ℝ := ∑ k ∈ Finset.range M₀, ‖v k‖; set K : ℕ := M₀ - 2
  have hmid : ‖∑ j ∈ Finset.range m, (c (j + 1) - c (j + 1 + 1)) • v (j + 1 + 1)‖ ≤
      (N : ℝ)⁻¹ * C₀ +
        (ε / 8) * ∑ j ∈ Finset.range m, (c (j + 1) - c (j + 1 + 1)) * ((j + 1 + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : K ≤ m)]
    have hlow : ‖∑ j ∈ Finset.range K, (c (j + 1) - c (j + 1 + 1)) • v (j + 1 + 1)‖ ≤
        (N : ℝ)⁻¹ * C₀ := by
      have hC₀_split : C₀ = (∑ k ∈ Finset.range 2, ‖v k‖) + ∑ j ∈ Finset.range K, ‖v (2 + j)‖ := by
        dsimp only [C₀]; rw [show M₀ = 2 + K by omega]; exact Finset.sum_range_add _ 2 K
      have h02 : 0 ≤ ∑ k ∈ Finset.range 2, ‖v k‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg (v k)
      calc ‖∑ j ∈ Finset.range K, (c (j + 1) - c (j + 1 + 1)) • v (j + 1 + 1)‖
          ≤ ∑ j ∈ Finset.range K, ‖(c (j + 1) - c (j + 1 + 1)) • v (j + 1 + 1)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range K, (N : ℝ)⁻¹ * ‖v (2 + j)‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc_anti (j + 1) (by omega)),
              show j + 1 + 1 = 2 + j by omega]
            exact mul_le_mul_of_nonneg_right
              (by linarith [hc_nonneg (2 + j), hc_le (j + 1) (by omega)]) (norm_nonneg (v (2 + j)))
        _ = (N : ℝ)⁻¹ * ∑ j ∈ Finset.range K, ‖v (2 + j)‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ (N : ℝ)⁻¹ * C₀ := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hNpos.le)
    have hhigh : ‖∑ j ∈ Finset.Ico K m, (c (j + 1) - c (j + 1 + 1)) • v (j + 1 + 1)‖ ≤
        (ε / 8) * ∑ j ∈ Finset.range m, (c (j + 1) - c (j + 1 + 1)) * ((j + 1 + 1 : ℕ) : ℝ) := by
      calc ‖∑ j ∈ Finset.Ico K m, (c (j + 1) - c (j + 1 + 1)) • v (j + 1 + 1)‖
          ≤ ∑ j ∈ Finset.Ico K m, ‖(c (j + 1) - c (j + 1 + 1)) • v (j + 1 + 1)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico K m, (ε / 8) * ((c (j + 1) - c (j + 1 + 1)) * ↑(j + 1 + 1)) :=
            Finset.sum_le_sum fun j hj ↦ by
              have hKj := (Finset.mem_Ico.1 hj).1; have hd0 := hc_anti (j + 1) (by omega)
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd0]
              exact (mul_le_mul_of_nonneg_left (hv_bound (by omega)) hd0).trans_eq (by ring)
        _ ≤ ∑ j ∈ Finset.range m, (ε / 8) * ((c (j + 1) - c (j + 1 + 1)) * ↑(j + 1 + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hj).2) fun j _ _ ↦
              mul_nonneg (by positivity) (mul_nonneg (hc_anti (j + 1) (by omega)) (by positivity))
        _ = _ := (Finset.mul_sum _ _ _).symm
    exact (norm_add_le _ _).trans (add_le_add hlow hhigh)
  linarith [norm_add_le (c (m + 1) • v N)
    (∑ j ∈ Finset.range m, (c (j + 1) - c (j + 1 + 1)) • v (j + 1 + 1)),
    mul_le_mul_of_nonneg_left hhead_scalar (by positivity : 0 ≤ ε / 8)]

private lemma tauber_tail_norm_le {a : ℕ → E} {ε : ℝ} (hε : 0 < ε) {M₀ N : ℕ}
    (hM₀ : 2 ≤ M₀) (hN : M₀ + 1 ≤ N)
    (hs : Summable (fun k : ℕ ↦ (1 - (N : ℝ)⁻¹) ^ k • a k))
    (hv_bound : ∀ {m : ℕ}, M₀ ≤ m → ‖∑ k ∈ Finset.range m, (k : ℝ) • a k‖ ≤ (ε / 8) * (m : ℝ)) :
    ‖(∑' k : ℕ, (1 - (N : ℝ)⁻¹) ^ k • a k) -
      ∑ k ∈ Finset.range N, (1 - (N : ℝ)⁻¹) ^ k • a k‖ ≤ 3 * ε / 8 := by
  let v : ℕ → E := fun m ↦ ∑ k ∈ Finset.range m, (k : ℝ) • a k
  have hv_sub (k : ℕ) : v (k + 1) - v k = (k : ℝ) • a k := by
    simp only [v, Finset.sum_range_succ, add_sub_cancel_left]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set r : ℝ := 1 - (N : ℝ)⁻¹
  have hr0 : 0 ≤ r := sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N)))
  have hr1 : r ≤ 1 := sub_le_self 1 (inv_nonneg.2 hNpos.le)
  have h1mr : 1 - r = (N : ℝ)⁻¹ := by dsimp only [r]; ring
  have htail_hasSum := (hasSum_nat_add_iff' (f := fun k : ℕ ↦ r ^ k • a k) N).2 hs.hasSum
  let w : ℕ → ℝ := fun k ↦ r ^ k / (k : ℝ)
  have hw_nonneg (k : ℕ) : 0 ≤ w k := div_nonneg (pow_nonneg hr0 k) k.cast_nonneg
  have hw_anti (k : ℕ) (hk : 1 ≤ k) : 0 ≤ w k - w (k + 1) :=
    sub_nonneg.2 ((div_le_div_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1 (Nat.le_succ k))
      (by positivity)).trans (div_le_div_of_nonneg_left (pow_nonneg hr0 k) (Nat.cast_pos.2 hk)
      (by exact_mod_cast Nat.le_succ k)))
  -- Step 1: Pass to the limit over finite tail partial sums `q + 1`.
  refine le_of_tendsto' (htail_hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).norm
    fun q ↦ ?_
  dsimp only [Function.comp_apply]
  -- Step 2: Apply summation by parts with weights `w k = r ^ k / k` and bound the scalar sum.
  have hrew : ∑ j ∈ Finset.range (q + 1), r ^ (j + N) • a (j + N) =
      w (q + N) • v (q + 1 + N) - w N • v N +
        ∑ j ∈ Finset.range q, (w (j + N) - w (j + 1 + N)) • v (j + 1 + N) := by
    rw [← sum_range_succ_smul_sub w v N q]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hv_sub (j + N), smul_smul]; dsimp only [w]
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
  have hscal : w (q + N) * ((q + 1 + N : ℕ) : ℝ) +
      ∑ j ∈ Finset.range q, (w (j + N) - w (j + 1 + N)) * ((j + 1 + N : ℕ) : ℝ) ≤ 2 := by
    rw [sum_range_succ_mul_diff w N q]
    have hwN : w N * (N : ℝ) ≤ 1 := by
      dsimp only [w]; rw [div_mul_cancel₀ _ hNpos.ne']; exact pow_le_one₀ hr0 hr1
    have hw_sum : ∑ j ∈ Finset.range (q + 1), w (j + N) ≤ 1 := by
      calc ∑ j ∈ Finset.range (q + 1), w (j + N)
          ≤ ∑ j ∈ Finset.range (q + 1), (N : ℝ)⁻¹ * r ^ j := Finset.sum_le_sum fun j _ ↦ by
            dsimp only [w]; rw [pow_add, div_eq_inv_mul]
            exact mul_le_mul (by gcongr; exact_mod_cast Nat.le_add_left N j)
              (mul_le_of_le_one_right (pow_nonneg hr0 j) (pow_le_one₀ hr0 hr1))
              (mul_nonneg (pow_nonneg hr0 j) (pow_nonneg hr0 N)) (by positivity)
        _ = (N : ℝ)⁻¹ * ∑ j ∈ Finset.range (q + 1), r ^ j := (Finset.mul_sum _ _ _).symm
        _ ≤ (N : ℝ)⁻¹ * (N : ℝ) := by
            have h1 : (∑ j ∈ Finset.range (q + 1), r ^ j) * (N : ℝ)⁻¹ ≤ 1 := by
              rw [← h1mr]; linarith [geom_sum_mul_neg r (q + 1), pow_nonneg hr0 (q + 1)]
            exact mul_le_mul_of_nonneg_left (by linarith [(mul_inv_le_iff₀ hNpos).1 h1])
              (inv_nonneg.2 hNpos.le)
        _ = 1 := inv_mul_cancel₀ hNpos.ne'
    linarith
  -- Step 3: Apply `hv_bound` to each term in the tail decomposition.
  rw [hrew]
  have h1 : ‖w (q + N) • v (q + 1 + N)‖ ≤ (ε / 8) * (w (q + N) * ((q + 1 + N : ℕ) : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hv_bound (by omega)) (hw_nonneg _)).trans_eq (by ring)
  have h2 : ‖w N • v N‖ ≤ ε / 8 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hv_bound (by omega)) (hw_nonneg _)).trans ?_
    rw [show w N * ((ε / 8) * (N : ℝ)) = (ε / 8) * r ^ N by dsimp only [w]; field_simp [hNpos.ne']]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr0 hr1)
  have h3 : ‖∑ j ∈ Finset.range q, (w (j + N) - w (j + 1 + N)) • v (j + 1 + N)‖ ≤
      (ε / 8) * ∑ j ∈ Finset.range q, (w (j + N) - w (j + 1 + N)) * ((j + 1 + N : ℕ) : ℝ) := by
    calc ‖∑ j ∈ Finset.range q, (w (j + N) - w (j + 1 + N)) • v (j + 1 + N)‖
        ≤ ∑ j ∈ Finset.range q, ‖(w (j + N) - w (j + 1 + N)) • v (j + 1 + N)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range q, (ε / 8) * ((w (j + N) - w (j + 1 + N)) * ↑(j + 1 + N)) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hd0 : 0 ≤ w (j + N) - w (j + 1 + N) := by
              rw [show j + 1 + N = (j + N) + 1 by omega]; exact hw_anti (j + N) (by omega)
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd0]
            exact (mul_le_mul_of_nonneg_left (hv_bound (by omega)) hd0).trans_eq (by ring)
      _ = _ := (Finset.mul_sum _ _ _).symm
  linarith [norm_add_le (w (q + N) • v (q + 1 + N) - w N • v N)
    (∑ j ∈ Finset.range q, (w (j + N) - w (j + 1 + N)) • v (j + 1 + N)),
    norm_sub_le (w (q + N) • v (q + 1 + N)) (w N • v N),
    mul_le_mul_of_nonneg_left hscal (by positivity : 0 ≤ ε / 8)]

/-- **Tauber's necessary and sufficient theorem.** Let `E` be a complete real seminormed space and
let `a : ℕ → E` be a sequence such that `∑' n, r ^ n • a n` is summable for every `r ∈ (0, 1)`.
Then `∑ k ∈ Finset.range N, a k` converges to `L` if and only if both `∑' n, r ^ n • a n` converges
to `L` as `r → 1⁻` and `N⁻¹ • ∑ k ∈ Finset.range N, (k : ℝ) • a k` converges to `0`. -/
theorem tendsto_sum_range_iff_tendsto_tsum_pow_and_zero [CompleteSpace E] {a : ℕ → E} {L : E}
    (hsum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n : ℕ ↦ r ^ n • a n)) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 L) ↔
      Tendsto (fun r : ℝ ↦ ∑' n : ℕ, r ^ n • a n) (𝓝[<] 1) (𝓝 L) ∧
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (k : ℝ) • a k) atTop (𝓝 0) := by
  constructor
  · intro hS
    obtain ⟨hσ, hd⟩ := tendsto_sum_range_iff_tendsto_cesaroSeriesMean_and_zero.1 hS
    exact ⟨tendsto_tsum_pow_of_tendsto_cesaroSeriesMean hσ, hd⟩
  · rintro ⟨hf, hv_lim⟩
    -- Step 1: Fix `M₀ ≥ 2` so `‖∑ k < m, k • a k‖ ≤ (ε / 8) * m` for all `m ≥ M₀`.
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hv_lim) (ε / 8) (by positivity))
    set M₀ : ℕ := max K₀ 2
    have hv_bound {m : ℕ} (hm : M₀ ≤ m) :
        ‖∑ k ∈ Finset.range m, (k : ℝ) • a k‖ ≤ (ε / 8) * (m : ℝ) := by
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
      have hlt := hK₀ m ((le_max_left K₀ 2).trans hm)
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 hmpos.le)] at hlt
      exact (mul_comm (m : ℝ) (ε / 8)) ▸ (inv_mul_le_iff₀ hmpos).1 hlt.le
    -- Step 2: Evaluate at `r = 1 - N⁻¹ → 1⁻` and combine head, tail, and Abel limit bounds.
    set C₀ : ℝ := ∑ k ∈ Finset.range M₀, ‖∑ j ∈ Finset.range k, (j : ℝ) • a j‖
    have hC₀_lim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * C₀) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_nhds_zero_nat.mul_const C₀; rwa [zero_mul] at h
    have hr_tendsto : Tendsto (fun N : ℕ ↦ 1 - (N : ℝ)⁻¹) atTop (𝓝[<] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_nhds_zero_nat)
        (eventually_ge_atTop 1 |>.mono fun N hN ↦ sub_lt_self 1 (inv_pos.2 (Nat.cast_pos.2 hN)))
    filter_upwards [eventually_ge_atTop (M₀ + 1),
      hC₀_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
      (Metric.tendsto_nhds.1 (hf.comp hr_tendsto)) (ε / 4) (by positivity)] with N hN hNC₀ hfN
    rw [dist_eq_norm] at hfN ⊢; dsimp only [Function.comp_apply] at hfN
    set r : ℝ := 1 - (N : ℝ)⁻¹
    have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.2 (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < N))),
        sub_lt_self 1 (inv_pos.2 (Nat.cast_pos.2 (by omega)))⟩
    have hhead := tauber_head_norm_le hε (le_max_right K₀ 2) hN hv_bound
    have htail := tauber_tail_norm_le hε (le_max_right K₀ 2) hN (hsum r hr_mem) hv_bound
    rw [show (∑ k ∈ Finset.range N, a k) - L =
        (∑ k ∈ Finset.range N, (1 - r ^ k) • a k) -
          ((∑' k : ℕ, r ^ k • a k) - ∑ k ∈ Finset.range N, r ^ k • a k) +
          ((∑' k : ℕ, r ^ k • a k) - L) by
      rw [show ∑ k ∈ Finset.range N, (1 - r ^ k) • a k =
          (∑ k ∈ Finset.range N, a k) - ∑ k ∈ Finset.range N, r ^ k • a k by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [sub_smul, one_smul]]
      abel]
    linarith [norm_add_le ((∑ k ∈ Finset.range N, (1 - r ^ k) • a k) -
        ((∑' k : ℕ, r ^ k • a k) - ∑ k ∈ Finset.range N, r ^ k • a k))
      ((∑' k : ℕ, r ^ k • a k) - L),
      norm_sub_le (∑ k ∈ Finset.range N, (1 - r ^ k) • a k)
        ((∑' k : ℕ, r ^ k • a k) - ∑ k ∈ Finset.range N, r ^ k • a k)]

/-- If `(n : ℝ) • a n` tends to `0` in a real seminormed space `E`, then the power series
`∑' n, ‖r ^ n • a n‖` is summable for every `r ∈ (-1, 1)`. -/
theorem summable_norm_pow_smul_of_tendsto_nsmul_zero {a : ℕ → E}
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) • a n) atTop (𝓝 0)) {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ ↦ ‖r ^ n • a n‖) := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ ha).exists_norm_le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ ⟨0, rfl⟩)
  have ha_bd (n : ℕ) : ‖a n‖ ≤ B + ‖a 0‖ := by
    cases n with
    | zero => linarith
    | succ m =>
      have hle : ‖a (m + 1)‖ ≤ ‖((m + 1 : ℕ) : ℝ) • a (m + 1)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.succ_pos m)
      linarith [hB _ ⟨m + 1, rfl⟩, norm_nonneg (a 0)]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left (B + ‖a 0‖))
  rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (ha_bd n) (pow_nonneg (abs_nonneg r) n)

/-- **Tauber's $o(1/n)$ power-series theorem.** In a complete real seminormed space `E`, if
`(n : ℝ) • a n` tends to `0` and `∑' n, r ^ n • a n` tends to `L` as `r → 1⁻`, then
`∑ k ∈ Finset.range N, a k` converges to `L`. -/
theorem tendsto_sum_range_of_tendsto_tsum_pow_of_tendsto_nsmul_zero [CompleteSpace E] {a : ℕ → E}
    {L : E} (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) • a n) atTop (𝓝 0))
    (hf : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, r ^ n • a n) (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 L) :=
  (tendsto_sum_range_iff_tendsto_tsum_pow_and_zero fun _ hr ↦
    (summable_norm_pow_smul_of_tendsto_nsmul_zero ha (abs_lt.2 ⟨by linarith [hr.1], hr.2⟩)).of_norm)
    |>.2 ⟨hf, tendsto_inv_smul_sum_range ha⟩

end Seminormed

end PaperLib.Filter

/-! ### Hardy–Littlewood–Karamata equivalence and Littlewood's $O(1/n)$ Tauberian theorem -/

namespace PaperLib.Real

open Filter

private noncomputable def karamataKernel (x : ℝ) : ℝ := if exp (-1) ≤ x then x⁻¹ else 0

private noncomputable def clampedInv (x : ℝ) : ℝ := (max x (exp (-1)))⁻¹

private noncomputable def karamataRamp (b w x : ℝ) : ℝ := max 0 (min 1 ((x - b) / w))

private lemma continuous_clampedInv : Continuous clampedInv :=
  (continuous_id.max continuous_const).inv₀ fun x ↦
    ((exp_pos (-1)).trans_le (le_max_right x (exp (-1)))).ne'

private lemma clampedInv_le_exp_one (x : ℝ) : clampedInv x ≤ exp 1 := by
  rw [clampedInv, show exp 1 = (exp (-1))⁻¹ by rw [exp_neg, inv_inv]]
  exact inv_anti₀ (exp_pos (-1)) (le_max_right x (exp (-1)))

private lemma continuous_karamataRamp (b w : ℝ) : Continuous (karamataRamp b w) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const w))

private lemma karamataRamp_eq_zero {b w x : ℝ} (hw : 0 < w) (hx : x ≤ b) : karamataRamp b w x = 0 :=
  max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le))

private lemma karamataRamp_eq_one {b w x : ℝ} (hw : 0 < w) (hx : b + w ≤ x) :
    karamataRamp b w x = 1 := by
  rw [karamataRamp, min_eq_left ((le_div_iff₀ hw).2 (by linarith)), max_eq_right zero_le_one]

private lemma exists_polynomial_ge_karamataKernel {η : ℝ} (hη : 0 < η) :
    ∃ P : Polynomial ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, karamataKernel x ≤ P.eval x) ∧
      ∫ x in (0 : ℝ)..1, P.eval x ≤ 1 + η := by
  set a : ℝ := exp (-1); have ha0 : 0 < a := exp_pos (-1)
  have ha1 : a < 1 := exp_lt_one_iff.2 (by norm_num)
  set w : ℝ := min (η / (4 * exp 1)) a; have hwa : w ≤ a := min_le_right _ _
  have hw : 0 < w := lt_min (div_pos hη (by positivity)) ha0
  have hw_bound : w * exp 1 ≤ η / 4 := (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (exp_pos 1).le).trans_eq (by field_simp [(exp_pos 1).ne'])
  let f : ℝ → ℝ := fun x ↦ clampedInv x * karamataRamp (a - w) w x
  have hf_cont : Continuous f := continuous_clampedInv.mul (continuous_karamataRamp (a - w) w)
  have hf_ge (x : ℝ) : karamataKernel x ≤ f x := by
    dsimp only [karamataKernel, f]; split_ifs with hx
    · rw [clampedInv, max_eq_left hx, karamataRamp_eq_one hw (by linarith), mul_one]
    · exact mul_nonneg (inv_nonneg.2 (ha0.le.trans (le_max_right x a))) (le_max_left _ _)
  have hf_int : ∫ x in (0 : ℝ)..1, f x ≤ 1 + η / 4 := by
    have h01 : (∫ x in (0 : ℝ)..a, f x) + ∫ x in a..1, f x = ∫ x in (0 : ℝ)..1, f x :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 a) (hf_cont.intervalIntegrable a 1)
    have h0a : (∫ x in (0 : ℝ)..(a - w), f x) + ∫ x in (a - w)..a, f x = ∫ x in (0 : ℝ)..a, f x :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 (a - w)) (hf_cont.intervalIntegrable (a - w) a)
    have hint1 : ∫ x in (0 : ℝ)..(a - w), f x ≤ ∫ _ in (0 : ℝ)..(a - w), (0 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (hf_cont.intervalIntegrable 0 (a - w))
        intervalIntegrable_const fun x hx ↦ by
          dsimp only [f]; rw [karamataRamp_eq_zero hw hx.2, mul_zero]
    have hint2 : ∫ x in (a - w)..a, f x ≤ ∫ _ in (a - w)..a, exp 1 :=
      intervalIntegral.integral_mono_on (by linarith) (hf_cont.intervalIntegrable (a - w) a)
        intervalIntegrable_const fun x _ ↦
          (mul_le_mul_of_nonneg_right (clampedInv_le_exp_one x) (le_max_left _ _)).trans
            (mul_le_of_le_one_right (exp_pos 1).le (max_le zero_le_one (min_le_left _ _)))
    have hint3 : ∫ x in a..1, f x = 1 := by
      have hc : ∫ x in a..1, f x = ∫ x in a..1, x⁻¹ := intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le ha1.le] at hx; dsimp only [f]
        rw [clampedInv, max_eq_left hx.1, karamataRamp_eq_one hw (by linarith [hx.1]), mul_one]
      rw [hc, integral_inv_of_pos ha0 zero_lt_one, one_div]; dsimp only [a]
      rw [exp_neg, inv_inv, log_exp]
    simp only [intervalIntegral.integral_zero, intervalIntegral.integral_const, smul_eq_mul,
      sub_sub_cancel] at hint1 hint2
    linarith
  obtain ⟨P, hP⟩ := TauCeti.exists_polynomial_ge_of_continuousOn hf_cont.continuousOn (half_pos hη)
  refine ⟨P, fun x hx ↦ (hf_ge x).trans (hP x hx).1, ?_⟩
  have hPint : ∫ x in (0 : ℝ)..1, P.eval x ≤ ∫ x in (0 : ℝ)..1, (f x + η / 2) :=
    intervalIntegral.integral_mono_on zero_le_one (P.continuous.intervalIntegrable 0 1)
      ((hf_cont.add continuous_const).intervalIntegrable 0 1) fun x hx ↦ (hP x hx).2
  rw [intervalIntegral.integral_add (hf_cont.intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hPint
  linarith

private lemma exists_polynomial_le_karamataKernel {η : ℝ} (hη : 0 < η) :
    ∃ P : Polynomial ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, P.eval x ≤ karamataKernel x) ∧
      1 - η ≤ ∫ x in (0 : ℝ)..1, P.eval x := by
  set a : ℝ := exp (-1); have ha0 : 0 < a := exp_pos (-1)
  have ha1 : a < 1 := exp_lt_one_iff.2 (by norm_num)
  set w : ℝ := min (η / (4 * exp 1)) (1 - a)
  have hw : 0 < w := lt_min (div_pos hη (by positivity)) (by linarith)
  have hwa : a + w ≤ 1 := by linarith [min_le_right (η / (4 * exp 1)) (1 - a)]
  have hw_bound : w * exp 1 ≤ η / 4 := (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (exp_pos 1).le).trans_eq (by field_simp [(exp_pos 1).ne'])
  let f : ℝ → ℝ := fun x ↦ clampedInv x * karamataRamp a w x
  have hf_cont : Continuous f := continuous_clampedInv.mul (continuous_karamataRamp a w)
  have hf_le (x : ℝ) : f x ≤ karamataKernel x := by
    dsimp only [karamataKernel, f]; split_ifs with hx
    · rw [clampedInv, max_eq_left hx]
      exact mul_le_of_le_one_right (inv_nonneg.2 (ha0.le.trans hx))
        (max_le zero_le_one (min_le_left _ _))
    · rw [karamataRamp_eq_zero hw (not_le.1 hx).le, mul_zero]
  have hf_int : 1 - η / 4 ≤ ∫ x in (0 : ℝ)..1, f x := by
    have hsplit : (∫ x in (0 : ℝ)..(a + w), f x) + ∫ x in (a + w)..1, f x =
        ∫ x in (0 : ℝ)..1, f x :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 (a + w)) (hf_cont.intervalIntegrable (a + w) 1)
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..(a + w), f x :=
      intervalIntegral.integral_nonneg (by linarith) fun x _ ↦
        mul_nonneg (inv_nonneg.2 (ha0.le.trans (le_max_right x a))) (le_max_left _ _)
    have htail_eq : ∫ x in (a + w)..1, f x = -log (a + w) := by
      rw [intervalIntegral.integral_congr fun x hx ↦ ?_,
        integral_inv_of_pos (by positivity) zero_lt_one, one_div, log_inv]
      rw [Set.uIcc_of_le hwa] at hx; dsimp only [f]
      rw [clampedInv, max_eq_left (by linarith [hx.1]), karamataRamp_eq_one hw hx.1, mul_one]
    have hlog : log (a + w) ≤ -1 + w * exp 1 := by
      rw [show a + w = exp (-1) * (1 + w * exp 1) by
          dsimp only [a]; rw [mul_add, mul_one, mul_left_comm, ← exp_add, neg_add_cancel,
            exp_zero, mul_one],
        log_mul (exp_pos (-1)).ne' (by positivity), log_exp]
      linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + w * exp 1)]
    linarith
  obtain ⟨P, hP⟩ := TauCeti.exists_polynomial_le_of_continuousOn hf_cont.continuousOn (half_pos hη)
  refine ⟨P, fun x hx ↦ (hP x hx).2.trans (hf_le x), ?_⟩
  have hPint : ∫ x in (0 : ℝ)..1, (f x - η / 2) ≤ ∫ x in (0 : ℝ)..1, P.eval x :=
    intervalIntegral.integral_mono_on zero_le_one
      ((hf_cont.sub continuous_const).intervalIntegrable 0 1) (P.continuous.intervalIntegrable 0 1)
      fun x hx ↦ (hP x hx).1
  rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hPint
  linarith

private lemma pow_succ_pow_eq (r : ℝ) (k n : ℕ) : (r ^ (k + 1)) ^ n = r ^ n * (r ^ n) ^ k := by
  rw [← pow_mul, mul_comm (k + 1) n, pow_mul, pow_succ']

private lemma summable_coeff_mul_pow_pow {u : ℕ → ℝ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n : ℕ ↦ u n * s ^ n))
    (P : Polynomial ℝ) (k : ℕ) :
    Summable (fun n : ℕ ↦ P.coeff k * (u n * r ^ n * (r ^ n) ^ k)) :=
  ((hsum (r ^ (k + 1)) ⟨pow_pos hr.1 _, pow_lt_one₀ hr.1.le hr.2 (Nat.succ_ne_zero k)⟩).mul_left
    (P.coeff k)).congr fun n ↦ by rw [pow_succ_pow_eq]; ring

private lemma mul_pow_eval_eq_sum (u : ℕ → ℝ) (r : ℝ) (P : Polynomial ℝ) (n : ℕ) :
    u n * r ^ n * P.eval (r ^ n) =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (u n * r ^ n * (r ^ n) ^ k) := by
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma summable_mul_pow_eval_of_summable {u : ℕ → ℝ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n : ℕ ↦ u n * s ^ n)) (P : Polynomial ℝ) :
    Summable (fun n : ℕ ↦ u n * r ^ n * P.eval (r ^ n)) :=
  (summable_sum (s := Finset.range (P.natDegree + 1)) fun k _ ↦
    summable_coeff_mul_pow_pow hr hsum P k).congr fun n ↦ (mul_pow_eval_eq_sum u r P n).symm

private lemma tendsto_one_sub_mul_tsum_pow_eval {u : ℕ → ℝ} {L : ℝ}
    (hsum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n : ℕ ↦ u n * r ^ n))
    (hf : Tendsto (fun r : ℝ ↦ (1 - r) * ∑' n : ℕ, u n * r ^ n) (𝓝[<] 1) (𝓝 L))
    (P : Polynomial ℝ) :
    Tendsto (fun r : ℝ ↦ (1 - r) * ∑' n : ℕ, u n * r ^ n * P.eval (r ^ n)) (𝓝[<] 1)
      (𝓝 (L * ∫ x in (0 : ℝ)..1, P.eval x)) := by
  -- Step 1: Establish convergence on each monomial `x ↦ x ^ k`.
  have hmon (k : ℕ) : Tendsto
      (fun r : ℝ ↦ (1 - r) * ∑' n : ℕ, u n * r ^ n * (r ^ n) ^ k) (𝓝[<] 1)
      (𝓝 (L / ((k : ℝ) + 1))) := by
    have hrpow : Tendsto (fun r : ℝ ↦ r ^ (k + 1)) (𝓝[<] 1) (𝓝[<] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          simpa using ((continuous_pow (k + 1)).tendsto (1 : ℝ)).mono_left
            (nhdsWithin_le_nhds (s := Set.Iio 1)))
        (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦
          pow_lt_one₀ hr.1.le hr.2 (Nat.succ_ne_zero k))
    have hgeom : Tendsto (fun r : ℝ ↦ ∑ j ∈ Finset.range (k + 1), r ^ j) (𝓝[<] 1)
        (𝓝 ((k : ℝ) + 1)) := by
      have hc : Continuous (fun r : ℝ ↦ ∑ j ∈ Finset.range (k + 1), r ^ j) := by fun_prop
      simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    have hprod := (hgeom.inv₀ (by positivity : ((k : ℝ) + 1) ≠ 0)).mul (hf.comp hrpow)
    rw [inv_mul_eq_div] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    dsimp only [Function.comp_apply]
    have hsum_pos : ∑ j ∈ Finset.range (k + 1), r ^ j ≠ 0 :=
      (Finset.sum_pos (fun j _ ↦ pow_pos hr.1 j) ⟨0, Finset.mem_range.2 (Nat.succ_pos k)⟩).ne'
    have hratio : (∑ j ∈ Finset.range (k + 1), r ^ j)⁻¹ * (1 - r ^ (k + 1)) = 1 - r := by
      rw [inv_mul_eq_div, div_eq_iff hsum_pos]; linarith [geom_sum_mul_neg r (k + 1)]
    rw [tsum_congr fun n ↦ by rw [pow_succ_pow_eq, ← mul_assoc], ← mul_assoc, hratio]
  -- Step 2: Sum over monomials in `P` and pass `tsum` through the finite sum.
  rw [show L * ∫ x in (0 : ℝ)..1, P.eval x =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (L / ((k : ℝ) + 1)) by
    rw [P.integral_eval_eq_sum 0 1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, zero_pow (Nat.succ_ne_zero k)]; ring]
  refine (tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun k _ ↦
    (hmon k).const_mul (P.coeff k)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  simp_rw [mul_pow_eval_eq_sum u r P]
  rw [Summable.tsum_finsetSum fun k _ ↦ summable_coeff_mul_pow_pow hr hsum P k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [tsum_mul_left]; ring

private lemma tendsto_mul_one_sub_exp_neg_inv :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * (1 - exp (-(N : ℝ)⁻¹))) atTop (𝓝 1) := by
  have hlow : Tendsto (fun N : ℕ ↦ (1 + (N : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_nhds_zero_nat).inv₀
      (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    set x : ℝ := (N : ℝ)⁻¹; have hxpos : 0 < x := inv_pos.2 hNpos
    have hexp : exp (-x) ≤ (1 + x)⁻¹ := by
      rw [exp_neg]; exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp x])
    have h1x : 1 + x ≠ 0 := by linarith
    have hsub : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1x]; ring
    have hmul := mul_le_mul_of_nonneg_left (by linarith : x / (1 + x) ≤ 1 - exp (-x)) hNpos.le
    have hlhs : (N : ℝ) * (x / (1 + x)) = (1 + x)⁻¹ := by
      dsimp only [x]; field_simp [hNpos.ne', h1x]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    exact (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-(N : ℝ)⁻¹)])
      hNpos.le).trans_eq (mul_inv_cancel₀ hNpos.ne')

private lemma karamata_hasSum_trunc {u : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) :
    HasSum (fun n : ℕ ↦ u n * (exp (-(N : ℝ)⁻¹)) ^ n * karamataKernel ((exp (-(N : ℝ)⁻¹)) ^ n))
      (∑ n ∈ Finset.range (N + 1), u n) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN; set r : ℝ := exp (-(N : ℝ)⁻¹)
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.range (N + 1))
    (f := fun n : ℕ ↦ u n * r ^ n * karamataKernel (r ^ n)) (fun n hn ↦ ?_) using 1
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnle : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    have hexp : exp (-1) ≤ r ^ n := by
      dsimp only [r]; rw [← exp_nat_mul, exp_le_exp, mul_neg, neg_le_neg_iff, ← div_eq_mul_inv]
      exact (div_le_one hNpos).2 hnle
    dsimp only [karamataKernel]
    rw [ite_eq_left hexp, mul_assoc, mul_inv_cancel₀ (pow_pos (exp_pos _) n).ne', mul_one]
  · have hgt : (N : ℝ) < n :=
      by exact_mod_cast not_le.1 fun h ↦ hn (Finset.mem_range.2 (Nat.lt_succ_iff.2 h))
    have hnot : ¬ exp (-1) ≤ r ^ n := by
      dsimp only [r]; rw [← exp_nat_mul, exp_le_exp, mul_neg, neg_le_neg_iff, ← div_eq_mul_inv,
        not_le]
      exact (one_lt_div hNpos).2 hgt
    dsimp only [karamataKernel]; rw [ite_eq_right hnot, mul_zero]

private lemma tendsto_cesaro_of_tendsto_one_sub_mul_tsum_pow_nonneg {u : ℕ → ℝ} {L : ℝ}
    (hu0 : ∀ n : ℕ, 0 ≤ u n)
    (hsum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n : ℕ ↦ u n * r ^ n))
    (hf : Tendsto (fun r : ℝ ↦ (1 - r) * ∑' n : ℕ, u n * r ^ n) (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, u n) atTop (𝓝 L) := by
  have hL0 : 0 ≤ L := ge_of_tendsto hf <| by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact mul_nonneg (sub_nonneg.2 hr.2.le)
      (tsum_nonneg fun n ↦ mul_nonneg (hu0 n) (pow_nonneg hr.1.le n))
  -- Step 1: Evaluate the polynomial-weighted Abel limit along `r_N = exp (-1 / N)`.
  have hrN_tendsto : Tendsto (fun N : ℕ ↦ exp (-(N : ℝ)⁻¹)) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        have ht := ((continuous_exp.comp continuous_neg).tendsto 0).comp
          tendsto_inv_atTop_nhds_zero_nat
        rw [Function.comp_apply, neg_zero, exp_zero] at ht; exact ht.congr fun _ ↦ rfl)
      (eventually_ge_atTop 1 |>.mono fun N hN ↦
        exp_lt_one_iff.2 (neg_neg_of_pos (inv_pos.2 (Nat.cast_pos.2 hN))))
  have hP_seq (P : Polynomial ℝ) : Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∑' n : ℕ, u n * (exp (-(N : ℝ)⁻¹)) ^ n * P.eval ((exp (-(N : ℝ)⁻¹)) ^ n))
      atTop (𝓝 (L * ∫ x in (0 : ℝ)..1, P.eval x)) := by
    have hPlim := ((tendsto_one_sub_mul_tsum_pow_eval hsum hf P).comp hrN_tendsto).div
      tendsto_mul_one_sub_exp_neg_inv one_ne_zero
    rw [div_one] at hPlim
    refine hPlim.congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
      have h1mr : 1 - exp (-(N : ℝ)⁻¹) ≠ 0 :=
        (sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos (inv_pos.2 hNpos)))).ne'
      dsimp only [Pi.div_apply, Function.comp_apply]; field_simp [hNpos.ne', h1mr])
  -- Step 2: Sandwich `N⁻¹ * ∑_{n=0}^N u n` between lower and upper Karamata polynomials.
  have hsucc : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1), u n) atTop (𝓝 L) := by
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun b hb ↦ ?_⟩
    · set η : ℝ := (L - c) / (2 * (L + 1))
      obtain ⟨P, hP_le, hP_int⟩ := exists_polynomial_le_karamataKernel
        (div_pos (sub_pos.2 hc) (by positivity) : 0 < η)
      have hLη : L * η ≤ (L - c) / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
      have hL_lt : c < L * ∫ x in (0 : ℝ)..1, P.eval x := by nlinarith
      filter_upwards [eventually_ge_atTop 1,
        (hP_seq P).eventually (lt_mem_nhds hL_lt)] with N hN hlt
      have hr : exp (-(N : ℝ)⁻¹) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨exp_pos _, exp_lt_one_iff.2 (neg_neg_of_pos (inv_pos.2 (Nat.cast_pos.2 hN)))⟩
      have hk := karamata_hasSum_trunc (u := u) hN
      refine hlt.trans_le (mul_le_mul_of_nonneg_left (hk.tsum_eq ▸
        (summable_mul_pow_eval_of_summable hr hsum P).tsum_le_tsum (fun n ↦
          mul_le_mul_of_nonneg_left (hP_le _ ⟨pow_nonneg hr.1.le n, pow_le_one₀ hr.1.le hr.2.le⟩)
            (mul_nonneg (hu0 n) (pow_nonneg hr.1.le n))) hk.summable) (by positivity))
    · set η : ℝ := (b - L) / (2 * (L + 1))
      obtain ⟨P, hP_ge, hP_int⟩ := exists_polynomial_ge_karamataKernel
        (div_pos (sub_pos.2 hb) (by positivity) : 0 < η)
      have hLη : L * η ≤ (b - L) / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
      have hL_gt : L * ∫ x in (0 : ℝ)..1, P.eval x < b := by nlinarith
      filter_upwards [eventually_ge_atTop 1,
        (hP_seq P).eventually (gt_mem_nhds hL_gt)] with N hN hgt
      have hr : exp (-(N : ℝ)⁻¹) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨exp_pos _, exp_lt_one_iff.2 (neg_neg_of_pos (inv_pos.2 (Nat.cast_pos.2 hN)))⟩
      have hk := karamata_hasSum_trunc (u := u) hN
      refine (mul_le_mul_of_nonneg_left (hk.tsum_eq ▸ hk.summable.tsum_le_tsum (fun n ↦
        mul_le_mul_of_nonneg_left (hP_ge _ ⟨pow_nonneg hr.1.le n, pow_le_one₀ hr.1.le hr.2.le⟩)
          (mul_nonneg (hu0 n) (pow_nonneg hr.1.le n)))
        (summable_mul_pow_eval_of_summable hr hsum P)) (by positivity)).trans_lt hgt
  -- Step 3: Shift the index `M - 1 ↦ M` using `(M - 1) / M → 1`.
  have hpred_top : Tendsto (fun M : ℕ ↦ M - 1) atTop atTop :=
    tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + 1, fun M hM ↦ by omega⟩
  have hrat : Tendsto (fun M : ℕ ↦ ((M - 1 : ℕ) : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_nhds_zero_nat
    rw [sub_zero] at h1
    refine h1.congr' ?_; filter_upwards [eventually_ge_atTop 1] with M hM
    rw [Nat.cast_sub hM, Nat.cast_one]; field_simp [Nat.cast_ne_zero.2 (by omega : M ≠ 0)]
  have hprod := hrat.mul (hsucc.comp hpred_top); rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  dsimp only [Function.comp_apply]
  rw [show M - 1 + 1 = M by omega, div_eq_mul_inv, ← mul_assoc,
    mul_right_comm ((M - 1 : ℕ) : ℝ) (M : ℝ)⁻¹ ((M - 1 : ℕ) : ℝ)⁻¹,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega)), one_mul]

/-- **Hardy–Littlewood–Karamata Abelian–Tauberian equivalence.** For a sequence `u : ℕ → ℝ`
bounded below on `ℕ` such that `∑' n, u n * r ^ n` is summable for every `r ∈ (0, 1)`,
`(1 - r) * ∑' n, u n * r ^ n` tends to `L` as `r → 1⁻` if and only if the Cesàro averages
`N⁻¹ * ∑ n ∈ Finset.range N, u n` tend to `L`. -/
theorem tendsto_one_sub_mul_tsum_pow_iff_tendsto_cesaro {u : ℕ → ℝ} {L : ℝ}
    (hbdd : BddBelow (Set.range u))
    (hsum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n : ℕ ↦ u n * r ^ n)) :
    Tendsto (fun r : ℝ ↦ (1 - r) * ∑' n : ℕ, u n * r ^ n) (𝓝[<] 1) (𝓝 L) ↔
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, u n) atTop (𝓝 L) := by
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := hbdd
    let v : ℕ → ℝ := fun n ↦ u n - c
    have hv0 (n : ℕ) : 0 ≤ v n := sub_nonneg.2 (hc ⟨n, rfl⟩)
    have hv_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun n : ℕ ↦ v n * r ^ n) := fun r hr ↦
      ((hsum r hr).sub ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left c)).congr fun _ ↦ by
        dsimp only [v]; ring
    have hv_lim : Tendsto (fun r : ℝ ↦ (1 - r) * ∑' n : ℕ, v n * r ^ n) (𝓝[<] 1) (𝓝 (L - c)) := by
      refine (hf.sub tendsto_const_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [show (fun n : ℕ ↦ v n * r ^ n) = (fun n : ℕ ↦ u n * r ^ n - c * r ^ n) from
          funext fun _ ↦ by dsimp only [v]; ring,
        (hsum r hr).tsum_sub ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left c),
        tsum_mul_left, tsum_geometric_of_lt_one hr.1.le hr.2, mul_sub]
      congr 1; field_simp [(sub_pos.2 hr.2).ne']
    have hu_ces := (tendsto_cesaro_of_tendsto_one_sub_mul_tsum_pow_nonneg hv0 hv_sum hv_lim).add
      (tendsto_const_nhds (x := c))
    rw [sub_add_cancel] at hu_ces
    refine hu_ces.congr' ?_; filter_upwards [eventually_ge_atTop 1] with N hN; dsimp only [v]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (by omega)), sub_add_cancel]
  · intro hces
    refine (tendsto_one_sub_smul_tsum_pow_of_tendsto_cesaro (E := ℝ)
      (by simpa only [smul_eq_mul] using hces)).congr fun r ↦ ?_
    exact congrArg ((1 - r) * ·) (tsum_congr fun n ↦ mul_comm (r ^ n) (u n))

/-- If `|a n| ≤ C / (n + 1)` for all `n : ℕ`, then `∑' n, |a n * r ^ n|` is summable for every
`r ∈ (-1, 1)`. -/
theorem summable_abs_mul_pow_of_abs_le_div {a : ℕ → ℝ}
    (ha : ∃ C : ℝ, ∀ n : ℕ, |a n| ≤ C / (n + 1 : ℝ)) {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ ↦ |a n * r ^ n|) := by
  obtain ⟨C, hC⟩ := ha; set C' : ℝ := max C 0
  have hC' (n : ℕ) : |a n| ≤ C' / (n + 1 : ℝ) :=
    (hC n).trans (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left C')
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right
    ((hC' n).trans (div_le_self (le_max_right C 0) (by linarith [n.cast_nonneg (α := ℝ)])))
    (pow_nonneg (abs_nonneg r) n)

/-- **Littlewood's $O(1/n)$ power-series Tauberian theorem.** If `|a n| ≤ C / (n + 1)` for all
`n : ℕ` and `∑' n, a n * r ^ n` converges to `L` as `r → 1⁻`, then `∑ k ∈ Finset.range N, a k`
converges to `L`. -/
theorem tendsto_sum_range_of_tendsto_tsum_pow_of_abs_le_div {a : ℕ → ℝ} {L : ℝ}
    (ha : ∃ C : ℝ, ∀ n : ℕ, |a n| ≤ C / (n + 1 : ℝ))
    (hf : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, a n * r ^ n) (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 L) := by
  have ha_sum (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : Summable (fun n : ℕ ↦ a n * r ^ n) :=
    (summable_abs_mul_pow_of_abs_le_div ha (abs_lt.2 ⟨by linarith [hr.1], hr.2⟩)).of_abs
  obtain ⟨C, hC⟩ := ha; set C' : ℝ := max C 0; have hC'0 : 0 ≤ C' := le_max_right C 0
  have hC' (n : ℕ) : |a n| ≤ C' / (n + 1 : ℝ) :=
    (hC n).trans (div_le_div_of_nonneg_right (le_max_left C 0) (by positivity))
  -- Step 1: Bound the partial sums `u N = ∑_{k ≤ N} a k` using `r_N = 1 - (N + 2)⁻¹`.
  let u : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), a k
  let rSeq : ℕ → ℝ := fun N ↦ 1 - ((N : ℝ) + 2)⁻¹
  have hrSeq_mem (N : ℕ) : rSeq N ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith [N.cast_nonneg (α := ℝ)])),
      sub_lt_self 1 (by positivity)⟩
  have hrSeq_lim : Tendsto rSeq atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by
        simpa [rSeq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      (Eventually.of_forall fun N ↦ (hrSeq_mem N).2)
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ (hf.comp hrSeq_lim)).exists_norm_le
  have hu_diff (N : ℕ) : |u N - ∑' k : ℕ, a k * (rSeq N) ^ k| ≤ 2 * C' := by
    set r : ℝ := rSeq N; have hr : r ∈ Set.Ioo (0 : ℝ) 1 := hrSeq_mem N
    have h1mr : 1 - r = ((N : ℝ) + 2)⁻¹ := by dsimp only [r, rSeq]; ring
    have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
    have hhead : |∑ k ∈ Finset.range (N + 1), (1 - r ^ k) * a k| ≤ C' := by
      calc |∑ k ∈ Finset.range (N + 1), (1 - r ^ k) * a k|
          ≤ ∑ k ∈ Finset.range (N + 1), |(1 - r ^ k) * a k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range (N + 1), C' / ((N : ℝ) + 2) := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (pow_le_one₀ hr.1.le hr.2.le))]
            have hpow_le := h1mr ▸ PaperLib.Filter.one_sub_pow_le_mul hr.1.le k
            calc (1 - r ^ k) * |a k|
                ≤ (((N : ℝ) + 2)⁻¹ * (k : ℝ)) * (C' / ((k : ℝ) + 1)) :=
                  mul_le_mul hpow_le (hC' k) (abs_nonneg _) (by positivity)
              _ = (C' / ((N : ℝ) + 2)) * ((k : ℝ) / ((k : ℝ) + 1)) := by ring
              _ ≤ (C' / ((N : ℝ) + 2)) * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
              _ = C' / ((N : ℝ) + 2) := mul_one _
        _ = C' * (((N : ℝ) + 1) / ((N : ℝ) + 2)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ C' * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
        _ = C' := mul_one _
    have htail : |∑' j : ℕ, a (j + (N + 1)) * r ^ (j + (N + 1))| ≤ C' := by
      have hdom : HasSum (fun j : ℕ ↦ (C' / ((N : ℝ) + 2)) * r ^ j) C' := by
        convert (hasSum_geometric_of_lt_one hr.1.le hr.2).mul_left (C' / ((N : ℝ) + 2)) using 1
        rw [h1mr, inv_inv]; field_simp [hN2]
      rw [← Real.norm_eq_abs]
      refine ((summable_nat_add_iff (N + 1)).2 (ha_sum r hr)).hasSum.norm_le_of_bounded hdom
        fun j ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _), pow_add]
      exact mul_le_mul ((hC' (j + (N + 1))).trans
          (div_le_div_of_nonneg_left hC'0 (by positivity) (by push_cast; linarith)))
        (mul_le_of_le_one_right (pow_nonneg hr.1.le j) (pow_le_one₀ hr.1.le hr.2.le))
        (mul_nonneg (pow_nonneg hr.1.le j) (pow_nonneg hr.1.le _)) (by positivity)
    rw [show u N - ∑' k : ℕ, a k * r ^ k =
        (∑ k ∈ Finset.range (N + 1), (1 - r ^ k) * a k) -
          ∑' j : ℕ, a (j + (N + 1)) * r ^ (j + (N + 1)) by
      rw [← (ha_sum r hr).sum_add_tsum_nat_add (N + 1)]
      have : u N - ∑ k ∈ Finset.range (N + 1), a k * r ^ k =
          ∑ k ∈ Finset.range (N + 1), (1 - r ^ k) * a k := by
        dsimp only [u]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith]
    exact (abs_sub _ _).trans (by linarith)
  -- Step 2: Deduce `u` is bounded below and its Cesàro averages tend to `L` by Karamata.
  have hu_abs (n : ℕ) : |u n| ≤ B + 2 * C' :=
    by linarith [hu_diff n, abs_sub_abs_le_abs_sub (u n) (∑' k : ℕ, a k * (rSeq n) ^ k),
      show |∑' k : ℕ, a k * (rSeq n) ^ k| ≤ B by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using hB _ ⟨n, rfl⟩]
  have hu_bdd : BddBelow (Set.range u) :=
    ⟨-(B + 2 * C'), fun _ ⟨n, hn⟩ ↦ hn ▸ neg_le_of_abs_le (hu_abs n)⟩
  have hu_sum (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : Summable (fun n : ℕ ↦ u n * r ^ n) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left (B + 2 * C'))
      fun n ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le n)]; exact
        mul_le_mul_of_nonneg_right (hu_abs n) (pow_nonneg hr.1.le n)
  have hu_abel : Tendsto (fun r : ℝ ↦ (1 - r) * ∑' n : ℕ, u n * r ^ n) (𝓝[<] 1) (𝓝 L) := by
    refine hf.congr' ?_; filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hu_s : Summable (fun n : ℕ ↦ r ^ n • u n) :=
      (hu_sum r hr).congr fun _ ↦ by rw [smul_eq_mul, mul_comm]
    have hrel := (hasSum_pow_smul_of_sum_range_succ hu_s).tsum_eq
    simp only [smul_eq_mul] at hrel
    rw [tsum_congr fun _ ↦ mul_comm _ _, tsum_congr fun n ↦ mul_comm (u n) (r ^ n), hrel]
  -- Step 3: Conclude by Hardy's `O(1/n)` Cesàro Tauberian theorem.
  have hces := (tendsto_one_sub_mul_tsum_pow_iff_tendsto_cesaro hu_bdd hu_sum).1 hu_abel
  exact tendsto_sum_range_of_tendsto_cesaroSeriesMean_of_norm_le_div
    (hces.congr fun _ ↦ by rw [cesaroSeriesMean_def]; simp only [smul_eq_mul, u])
    ⟨C, fun n ↦ by rw [Real.norm_eq_abs]; exact hC n⟩

/-! ### Sharpness of $O(1/n)$ and active Littlewood examples -/

private lemma sum_range_succ_neg_one_pow (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k = (1 + (-1 : ℝ) ^ m) / 2 := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- Grandi's series `(-1) ^ n` has Cesàro series means converging to `1 / 2`. -/
theorem tendsto_cesaroSeriesMean_neg_one_pow :
    Tendsto (cesaroSeriesMean (fun n : ℕ ↦ (-1 : ℝ) ^ n)) atTop (𝓝 (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_ge_atTop 1,
    tendsto_inv_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with N hN hNε
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [dist_eq_norm, Real.norm_eq_abs, cesaroSeriesMean_def, smul_eq_mul]
  have hsum : ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k =
      (N : ℝ) / 2 + (∑ m ∈ Finset.range N, (-1 : ℝ) ^ m) / 2 := by
    simp_rw [sum_range_succ_neg_one_pow, add_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.sum_div]; ring
  rw [show (N : ℝ)⁻¹ * (∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k) - 1 / 2 =
      (N : ℝ)⁻¹ * (∑ m ∈ Finset.range N, (-1 : ℝ) ^ m) / 2 by
    rw [hsum]; field_simp [hNpos.ne']; ring,
    abs_div, abs_mul, abs_of_pos (inv_pos.2 hNpos), abs_two]
  have hbd : |∑ m ∈ Finset.range N, (-1 : ℝ) ^ m| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using norm_sum_neg_one_pow_le N
  calc (N : ℝ)⁻¹ * |∑ m ∈ Finset.range N, (-1 : ℝ) ^ m| / 2
      ≤ (N : ℝ)⁻¹ * 1 / 2 := by gcongr
    _ ≤ (N : ℝ)⁻¹ := by linarith [inv_pos.2 hNpos]
    _ < ε := hNε

/-- Grandi's power series `∑' n, (-1) ^ n * r ^ n` is summable for every `r ∈ (-1, 1)`. -/
theorem summable_neg_one_pow_mul_pow {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n * r ^ n) :=
  (summable_norm_pow_smul_of_tendsto_cesaroSeriesMean
    tendsto_cesaroSeriesMean_neg_one_pow hr).of_norm.congr fun _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Grandi's power series `∑' n, (-1) ^ n * r ^ n` converges to `1 / 2` as `r → 1⁻`. -/
theorem tendsto_tsum_neg_one_pow_mul_pow :
    Tendsto (fun r : ℝ ↦ ∑' n : ℕ, (-1 : ℝ) ^ n * r ^ n) (𝓝[<] 1) (𝓝 (1 / 2 : ℝ)) :=
  (tendsto_tsum_pow_of_tendsto_cesaroSeriesMean
    tendsto_cesaroSeriesMean_neg_one_pow).congr fun _ ↦
    tsum_congr fun _ ↦ by rw [smul_eq_mul, mul_comm]

/-- The partial sums of Grandi's series `(-1) ^ k` do not converge to any real limit `L`, showing
that the $O(1/n)$ Tauberian decay exponent cannot be relaxed to $O(1)$. -/
theorem not_tendsto_sum_range_neg_one_pow (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k) atTop (𝓝 L) := by
  intro h
  have habs := ((h.comp (tendsto_add_atTop_nat 1)).sub h).abs
  simp only [Function.comp_apply, Finset.sum_range_succ, add_sub_cancel_left, sub_self, abs_pow,
    abs_neg, abs_one, one_pow, abs_zero] at habs
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds habs)

/-- **Active Littlewood separation witness failing Tauber's $o(1/n)$ condition.** There exist
`a : ℕ → ℝ` and `L : ℝ` (realized by the alternating harmonic sequence `(-1) ^ n / (n + 1)`)
such that `|a n| = (n + 1)⁻¹` for all `n`, `(n : ℝ) * a n` does not tend to `0`,
`∑' n, a n * r ^ n` is summable for every `r ∈ (-1, 1)`, and both the Abel power series and the
partial sums converge to `L`. -/
theorem exists_abs_eq_inv_succ_and_not_tendsto_mul_zero_and_tendsto_sum_range :
    ∃ (a : ℕ → ℝ) (L : ℝ),
      (∀ n : ℕ, |a n| = (n + 1 : ℝ)⁻¹) ∧
        ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop (𝓝 0) ∧
        (∀ r : ℝ, |r| < 1 → Summable (fun n : ℕ ↦ a n * r ^ n)) ∧
        Tendsto (fun r : ℝ ↦ ∑' n : ℕ, a n * r ^ n) (𝓝[<] 1) (𝓝 L) ∧
        Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 L) := by
  let a : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / (n + 1 : ℝ)
  have habs_eq (n : ℕ) : |a n| = (n + 1 : ℝ)⁻¹ := by
    dsimp [a]; rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity), one_div]
  have hzero : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨L, hL⟩ := Antitone.tendsto_alternating_series_of_tendsto_zero (fun m n hmn ↦
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) hzero
  have hS : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 L) :=
    hL.congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ (div_eq_mul_inv _ _).symm
  have hsum_r (r : ℝ) (hr : |r| < 1) : Summable (fun n : ℕ ↦ a n * r ^ n) :=
    (summable_abs_mul_pow_of_abs_le_div ⟨1, fun n ↦ by rw [habs_eq n, one_div]⟩ hr).of_abs
  have habel : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, a n * r ^ n) (𝓝[<] 1) (𝓝 L) :=
    (tendsto_tsum_pow_of_tendsto_cesaroSeriesMean
      (tendsto_sum_range_iff_tendsto_cesaroSeriesMean_and_zero.1 hS).1).congr fun _ ↦
      tsum_congr fun _ ↦ by rw [smul_eq_mul, mul_comm]
  refine ⟨a, L, habs_eq, fun hmul ↦ ?_, hsum_r, habel, hS⟩
  have h1 : Tendsto (fun n : ℕ ↦ |(n : ℝ) * a n|) atTop (𝓝 1) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hzero; rw [sub_zero] at hlim
    exact hlim.congr fun n ↦ by
      rw [abs_mul, abs_of_nonneg n.cast_nonneg, habs_eq n]; field_simp; ring
  exact one_ne_zero (tendsto_nhds_unique h1 (by simpa using hmul.abs))

end PaperLib.Real
