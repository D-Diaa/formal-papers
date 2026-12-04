module

public import PaperLib.Analysis.QCalculus.ThreeTermTransform
import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Jackson's Terminating, Rogers's Non-Terminating, and Confluent ${}_6\phi_5$ Summations

This module develops Jackson's terminating very-well-poised ${}_6\phi_5$ summation, Rogers's
non-terminating very-well-poised ${}_6\phi_5$ summation, and the unrestricted-ratio confluent
very-well-poised ${}_5\phi_5$ summation over arbitrary and complete normed fields, including the
pole-free $d = 1$ locus via the Kronecker-delta Bailey pair (`QCalculus.deltaBaileyAlpha`).

## Main declarations

* `QCalculus.sum_jackson_6phi5_poleFree`, `QCalculus.sum_jackson_6phi5`.
* `QCalculus.summable_norm_rogers_6phi5_poleFree`, `QCalculus.summable_rogers_6phi5_poleFree`,
  `QCalculus.tsum_rogers_6phi5_poleFree`, `QCalculus.summable_rogers_6phi5`,
  `QCalculus.tsum_rogers_6phi5`, `QCalculus.tsum_rogers_6phi5_poleFree_witness`.
* `QCalculus.summable_norm_confluent_5phi5_poleFree`,
  `QCalculus.summable_confluent_5phi5_poleFree`, `QCalculus.tsum_confluent_5phi5_poleFree`,
  `QCalculus.summable_confluent_5phi5`, `QCalculus.tsum_confluent_5phi5`,
  `QCalculus.tsum_confluent_5phi5_poleFree_witness`.
-/

@[expose] public section

namespace QCalculus

open TauCeti (qPochhammer qPochhammerInf)

section PrivateHelpers

private lemma qPochhammer_ne_zero_of_le_field {F : Type*} [Field F] {a q : F} {k m : ℕ}
    (hkm : k ≤ m) (hm : qPochhammer a q m ≠ 0) : qPochhammer a q k ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  exact left_ne_zero_of_mul (TauCeti.qPochhammer_add a q k r ▸ hm)

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma prod_sub_eq_pow_mul_qPochhammer {F : Type*} [Field F] {u : F} (hu : u ≠ 0)
    (v q : F) (k : ℕ) :
    (∏ i ∈ Finset.range k, (u - v * q ^ i)) = u ^ k * qPochhammer (v / u) q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, TauCeti.qPochhammer_succ, pow_succ, ih]; field_simp [hu]

private lemma sum_range_triangular_swap {M : Type*} [AddCommMonoid M]
    (N : ℕ) (f : ℕ → ℕ → M) :
    (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1), f k j) =
      ∑ j ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (N - j + 1), f (j + r) j := by
  trans ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), if j ≤ k then f k j else 0
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN := Finset.mem_range.mp hk
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]; symm
    refine Finset.sum_nbij (fun r ↦ j + r)
      (fun r hr ↦ by
        simp only [Finset.mem_range] at hr; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      (fun _ _ _ _ h ↦ by dsimp at h; omega)
      (fun k hk ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
        exact ⟨k - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩)
      (fun _ _ ↦ rfl)

end PrivateHelpers

/-! ### Jackson's terminating very-well-poised ${}_6\phi_5$ summation -/

section JacksonTerminating

variable {F : Type*} [Field F]

private lemma deltaBaileyAlpha_eq_of_one_sub_ne_zero {d q : F} (hd : 1 - d ≠ 0) (x : ℕ) :
    deltaBaileyAlpha d q x =
      (-1 : F) ^ x * q ^ (x.choose 2) *
        ((1 - d * q ^ (2 * x)) / (1 - d)) * (qPochhammer d q x / qPochhammer q q x) := by
  cases x with
  | zero => simp [div_self hd]
  | succ r =>
    rw [deltaBaileyAlpha_succ, Nat.choose_two_right, Nat.add_sub_cancel,
      TauCeti.qPochhammer_succ_left d q r]; field_simp [hd]

private lemma deltaBailey_partial_sum_finite {d q : F} {N : ℕ}
    (hqN : qPochhammer q q N ≠ 0) (hd2N : qPochhammer (d * q) q (2 * N) ≠ 0)
    {n : ℕ} (hnN : n ≤ N) (R : ℕ) (hRn : R < n) :
    (∑ r ∈ Finset.range (R + 1),
        deltaBaileyAlpha d q r / (qPochhammer (d * q) q (n + r) * qPochhammer q q (n - r))) =
      (-1 : F) ^ R * q ^ ((R + 1).choose 2) * qPochhammer (d * q) q R /
        ((1 - q ^ n) * qPochhammer q q R * qPochhammer (d * q) q (n + R) *
          qPochhammer q q (n - 1 - R)) := by
  have hn : n = (n - 1) + 1 := by omega
  have hqn_ne := qPochhammer_ne_zero_of_le_field hnN hqN
  have h1qn : 1 - q ^ n ≠ 0 := by
    rw [hn, TauCeti.qPochhammer_succ, ← pow_succ', ← hn] at hqn_ne
    exact right_ne_zero_of_mul hqn_ne
  induction R with
  | zero =>
    have hch1 : (1 : ℕ).choose 2 = 0 := rfl
    simp only [hch1, zero_add, Finset.range_one, Finset.sum_singleton, deltaBaileyAlpha_zero,
      add_zero, Nat.sub_zero, pow_zero, TauCeti.qPochhammer_zero, mul_one]
    have hqn1 := qPochhammer_ne_zero_of_le_field (by omega : n - 1 ≤ N) hqN
    have hdn := qPochhammer_ne_zero_of_le_field (by omega : n ≤ 2 * N) hd2N
    conv_lhs => rw [hn, TauCeti.qPochhammer_succ q q (n - 1), ← pow_succ', ← hn]
    field_simp [h1qn, hdn, hqn1]
  | succ R ih =>
    rw [Finset.sum_range_succ, ih (by omega), deltaBaileyAlpha_succ]
    have hsub : n - 1 - R = (n - 1 - (R + 1)) + 1 := by omega
    have hq_sub1 := qPochhammer_ne_zero_of_le_field (by omega : n - 1 - R ≤ N) hqN
    have h1qsub : 1 - q ^ (n - 1 - R) ≠ 0 := by
      rw [hsub, TauCeti.qPochhammer_succ, ← pow_succ', ← hsub] at hq_sub1
      exact right_ne_zero_of_mul hq_sub1
    have hqR1 := qPochhammer_ne_zero_of_le_field (by omega : R + 1 ≤ N) hqN
    have hqR := qPochhammer_ne_zero_of_le_field (Nat.le_succ R) hqR1
    have h1qR1 : 1 - q ^ (R + 1) ≠ 0 :=
      right_ne_zero_of_mul (by rwa [TauCeti.qPochhammer_succ, ← pow_succ'] at hqR1)
    have hdnR1 := qPochhammer_ne_zero_of_le_field (by omega : n + R + 1 ≤ 2 * N) hd2N
    have hdnR := qPochhammer_ne_zero_of_le_field (Nat.le_succ _) hdnR1
    have h1dnR1 : 1 - d * q ^ (n + R + 1) ≠ 0 :=
      right_ne_zero_of_mul (by rwa [TauCeti.qPochhammer_succ, mul_assoc, ← pow_succ'] at hdnR1)
    have hq_sub2 := qPochhammer_ne_zero_of_le_field (by omega : n - 1 - (R + 1) ≤ N) hqN
    have h1 : q ^ (R + 1) * q ^ (n - 1 - R) = q ^ n := by
      rw [← pow_add, show R + 1 + (n - 1 - R) = n by omega]
    have h2 : q ^ (R + 1) * q ^ (R + 1) = q ^ (2 * (R + 1)) := by
      rw [← pow_add, show R + 1 + (R + 1) = 2 * (R + 1) by omega]
    have h3 : q ^ (R + 1) * q ^ (n - 1 - R) * q ^ (R + 1) = q ^ (n + R + 1) := by
      rw [h1, ← pow_add, show n + (R + 1) = n + R + 1 by omega]
    have hchR : (R + 1) * R / 2 = (R + 1).choose 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
    rw [hchR, show n - (R + 1) = n - 1 - R by omega,
      show n + (R + 1) = (n + R) + 1 by omega, TauCeti.qPochhammer_succ q q R, ← pow_succ' q R,
      TauCeti.qPochhammer_succ (d * q) q (n + R), mul_assoc d q (q ^ (n + R)),
      ← pow_succ' q (n + R), TauCeti.qPochhammer_succ (d * q) q R, mul_assoc d q (q ^ R),
      ← pow_succ' q R, choose_two_succ (R + 1), pow_add q ((R + 1).choose 2) (R + 1),
      pow_succ (-1 : F) R]
    conv_lhs => rw [hsub, TauCeti.qPochhammer_succ q q (n - 1 - (R + 1)), ← pow_succ', ← hsub]
    field_simp [h1qn, hqR, h1qR1, hdnR, h1dnR1, hq_sub2, h1qsub]
    rw [← h3, ← h2, ← h1]; ring

private lemma deltaBailey_sum_finite {d q : F} {N : ℕ}
    (hqN : qPochhammer q q N ≠ 0) (hd2N : qPochhammer (d * q) q (2 * N) ≠ 0)
    {n : ℕ} (hnN : n ≤ N) :
    (∑ x ∈ Finset.range (n + 1),
        deltaBaileyAlpha d q x / (qPochhammer (d * q) q (n + x) * qPochhammer q q (n - x))) =
      deltaBaileyBeta (F := F) n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [deltaBaileyBeta_succ, Finset.sum_range_succ,
      deltaBailey_partial_sum_finite hqN hd2N hnN m (Nat.lt_succ_self m), deltaBaileyAlpha_succ]
    have hqm1 := qPochhammer_ne_zero_of_le_field hnN hqN
    have hqm := qPochhammer_ne_zero_of_le_field (Nat.le_succ m) hqm1
    have h1qm1 : 1 - q ^ (m + 1) ≠ 0 :=
      right_ne_zero_of_mul (by rwa [TauCeti.qPochhammer_succ, ← pow_succ'] at hqm1)
    have hd2m2 := qPochhammer_ne_zero_of_le_field (by omega : 2 * (m + 1) ≤ 2 * N) hd2N
    have hd2m1 := qPochhammer_ne_zero_of_le_field (by omega : m + 1 + m ≤ 2 * N) hd2N
    have h1d : 1 - d * q ^ (2 * (m + 1)) ≠ 0 := by
      rw [show 2 * (m + 1) = (m + 1 + m) + 1 by omega, TauCeti.qPochhammer_succ, mul_assoc,
        ← pow_succ', show m + 1 + m + 1 = 2 * (m + 1) by omega] at hd2m2
      exact right_ne_zero_of_mul hd2m2
    have hchm : (m + 1) * m / 2 = (m + 1).choose 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
    rw [hchm, show m + 1 - 1 - m = 0 by omega, Nat.sub_self,
      TauCeti.qPochhammer_zero, mul_one, mul_one, show m + 1 + (m + 1) = (m + 1 + m) + 1 by omega,
      TauCeti.qPochhammer_succ (d * q) q (m + 1 + m), mul_assoc d q, ← pow_succ',
      show m + 1 + m + 1 = 2 * (m + 1) by omega,
      TauCeti.qPochhammer_succ q q m, ← pow_succ' q m, pow_succ (-1 : F) m]
    field_simp [h1qm1, hqm, hd2m1, h1d]; ring

/-- **Pole-free Jackson's terminating very-well-poised ${}_6\phi_5$ summation** over any field `F`:
valid even at $d = 1$ because `QCalculus.deltaBaileyAlpha` has no $1 - d$ denominator. -/
theorem sum_jackson_6phi5_poleFree {d ρ₁ ρ₂ q : F} {N : ℕ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hq : q ≠ 0)
    (hqN : qPochhammer q q N ≠ 0)
    (hd2N : qPochhammer (d * q) q (2 * N) ≠ 0)
    (hdρ₁ : qPochhammer (d * q / ρ₁) q N ≠ 0)
    (hdρ₂ : qPochhammer (d * q / ρ₂) q N ≠ 0) :
    (∑ x ∈ Finset.range (N + 1),
        deltaBaileyAlpha d q x * (-1 : F) ^ x * (q ^ (x.choose 2))⁻¹ *
          (qPochhammer ρ₁ q x * qPochhammer ρ₂ q x * qPochhammer ((q ^ N)⁻¹) q x /
            (qPochhammer (d * q / ρ₁) q x * qPochhammer (d * q / ρ₂) q x *
              qPochhammer (d * q ^ (N + 1)) q x)) *
          (d * q ^ (N + 1) / (ρ₁ * ρ₂)) ^ x) =
      qPochhammer (d * q) q N * qPochhammer (d * q / (ρ₁ * ρ₂)) q N /
        (qPochhammer (d * q / ρ₁) q N * qPochhammer (d * q / ρ₂) q N) := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [Finset.sum_range_succ' _ N]
    have htail := Finset.sum_eq_zero (s := Finset.range N) (fun x _ ↦ by
      simp [zero_pow (Nat.succ_ne_zero x)] : ∀ x ∈ Finset.range N,
        deltaBaileyAlpha 0 q (x + 1) * (-1 : F) ^ (x + 1) * (q ^ ((x + 1).choose 2))⁻¹ *
          (qPochhammer ρ₁ q (x + 1) * qPochhammer ρ₂ q (x + 1) *
              qPochhammer ((q ^ N)⁻¹) q (x + 1) /
            (qPochhammer (0 * q / ρ₁) q (x + 1) * qPochhammer (0 * q / ρ₂) q (x + 1) *
              qPochhammer (0 * q ^ (N + 1)) q (x + 1))) *
          (0 * q ^ (N + 1) / (ρ₁ * ρ₂)) ^ (x + 1) = 0)
    rw [htail, zero_add]; simp
  · have hdN := qPochhammer_ne_zero_of_le_field (by omega : N ≤ 2 * N) hd2N
    suffices hkey :
        (∑ x ∈ Finset.range (N + 1),
            deltaBaileyAlpha d q x *
              (qPochhammer ρ₁ q x * qPochhammer ρ₂ q x * (d * q / (ρ₁ * ρ₂)) ^ x /
                qPochhammer (d * q) q (2 * x)) *
              (qPochhammer (d * q / ρ₁ * q ^ x) q (N - x) *
                  qPochhammer (d * q / ρ₂ * q ^ x) q (N - x) /
                (qPochhammer q q (N - x) * qPochhammer (d * q * q ^ (2 * x)) q (N - x)))) =
          qPochhammer (d * q / (ρ₁ * ρ₂)) q N / qPochhammer q q N by
      have hmul := congrArg (fun t ↦
        t * (qPochhammer (d * q) q N * qPochhammer q q N /
          (qPochhammer (d * q / ρ₁) q N * qPochhammer (d * q / ρ₂) q N))) hkey
      rw [Finset.sum_mul] at hmul
      refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans
        (hmul.trans (by field_simp [hqN, hdρ₁, hdρ₂]))
      have hxN : x ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
      have hqNx := qPochhammer_ne_zero_of_le_field (Nat.sub_le N x) hqN
      have hd1_split : qPochhammer (d * q / ρ₁) q N =
          qPochhammer (d * q / ρ₁) q x * qPochhammer (d * q / ρ₁ * q ^ x) q (N - x) := by
        rw [← TauCeti.qPochhammer_add, Nat.add_sub_of_le hxN]
      have hd2_split : qPochhammer (d * q / ρ₂) q N =
          qPochhammer (d * q / ρ₂) q x * qPochhammer (d * q / ρ₂ * q ^ x) q (N - x) := by
        rw [← TauCeti.qPochhammer_add, Nat.add_sub_of_le hxN]
      have hd_nx : qPochhammer (d * q) q (N + x) =
          qPochhammer (d * q) q N * qPochhammer (d * q ^ (N + 1)) q x := by
        rw [TauCeti.qPochhammer_add (d * q) q N x, mul_assoc d q (q ^ N), ← pow_succ' q N]
      have hd_2x : qPochhammer (d * q) q (N + x) =
          qPochhammer (d * q) q (2 * x) * qPochhammer (d * q * q ^ (2 * x)) q (N - x) := by
        rw [← TauCeti.qPochhammer_add, show 2 * x + (N - x) = N + x by omega]
      have hdNx_ne := qPochhammer_ne_zero_of_le_field (by omega : N + x ≤ 2 * N) hd2N
      have hd2x_ne := left_ne_zero_of_mul (hd_2x ▸ hdNx_ne)
      have hd2x_tail := right_ne_zero_of_mul (hd_2x ▸ hdNx_ne)
      have hdNx_tail := right_ne_zero_of_mul (hd_nx ▸ hdNx_ne)
      have hd1x_ne := left_ne_zero_of_mul (hd1_split ▸ hdρ₁)
      have hd2x_ρ₂ := left_ne_zero_of_mul (hd2_split ▸ hdρ₂)
      have hd1_tail0 := right_ne_zero_of_mul (hd1_split ▸ hdρ₁)
      have hd1_tail : qPochhammer (d * q * q ^ x / ρ₁) q (N - x) ≠ 0 := by
        rwa [div_mul_eq_mul_div] at hd1_tail0
      have hd2_tail0 := right_ne_zero_of_mul (hd2_split ▸ hdρ₂)
      have hd2_tail : qPochhammer (d * q * q ^ x / ρ₂) q (N - x) ≠ 0 := by
        rwa [div_mul_eq_mul_div] at hd2_tail0
      have hpow_arg : (d * q ^ (N + 1) / (ρ₁ * ρ₂)) ^ x =
          q ^ (N * x) * (d * q / (ρ₁ * ρ₂)) ^ x := by
        rw [pow_succ' q N, show d * (q * q ^ N) / (ρ₁ * ρ₂) = q ^ N * (d * q / (ρ₁ * ρ₂)) by ring,
          mul_pow, ← pow_mul]
      rw [qPochhammer_inv_pow_eq hq hxN hqNx, hpow_arg, hd1_split, hd2_split,
        div_mul_eq_mul_div (d * q) ρ₁ (q ^ x), div_mul_eq_mul_div (d * q) ρ₂ (q ^ x)]
      have hd_eq := hd_nx.symm.trans hd_2x
      field_simp [hqN, hqNx, hdN, hdNx_tail, hd2x_ne, hd2x_tail, hd1x_ne, hd1_tail,
        hd2x_ρ₂, hd2_tail, pow_ne_zero (x.choose 2) hq, pow_ne_zero (N * x) hq]
      have hsq1 : ((-1 : F) ^ x) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm x 2, pow_mul, neg_one_sq, one_pow]
      rw [hsq1]
      linear_combination deltaBaileyAlpha d q x * qPochhammer ρ₁ q x * qPochhammer ρ₂ q x * (-hd_eq)
    trans ∑ x ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N - x + 1),
        (qPochhammer (d * q / (ρ₁ * ρ₂)) q (N - (x + k)) / qPochhammer q q (N - (x + k))) *
          (qPochhammer ρ₁ q (x + k) * qPochhammer ρ₂ q (x + k) *
            (d * q / (ρ₁ * ρ₂)) ^ (x + k)) *
          (deltaBaileyAlpha d q x /
            (qPochhammer (d * q) q ((x + k) + x) * qPochhammer q q (x + k - x)))
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxN : x ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
      have hqNx := qPochhammer_ne_zero_of_le_field (Nat.sub_le N x) hqN
      have hd_2x : qPochhammer (d * q) q (N + x) =
          qPochhammer (d * q) q (2 * x) * qPochhammer (d * q * q ^ (2 * x)) q (N - x) := by
        rw [← TauCeti.qPochhammer_add, show 2 * x + (N - x) = N + x by omega]
      have hdNx_ne := qPochhammer_ne_zero_of_le_field (by omega : N + x ≤ 2 * N) hd2N
      have hd2x_ne := left_ne_zero_of_mul (hd_2x ▸ hdNx_ne)
      have hd2x_tail := right_ne_zero_of_mul (hd_2x ▸ hdNx_ne)
      have hCx_ne : d * q * q ^ (2 * x) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hd0 hq) (pow_ne_zero (2 * x) hq)
      have hconv := sum_cauchy_qConvolution_poleFree (d * q / ρ₁ * q ^ x) (d * q / ρ₂ * q ^ x)
        hqNx hd2x_tail hCx_ne
      have hrat : (d * q / ρ₁ * q ^ x) * (d * q / ρ₂ * q ^ x) / (d * q * q ^ (2 * x)) =
          d * q / (ρ₁ * ρ₂) := by
        rw [two_mul, pow_add q x x]; field_simp [hd0, hq, hρ₁, hρ₂, pow_ne_zero x hq]
      rw [hrat] at hconv; rw [← hconv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkNx := Finset.mem_range.mp hk
      have hA_ne : d * q / ρ₁ * q ^ x ≠ 0 :=
        mul_ne_zero (div_ne_zero (mul_ne_zero hd0 hq) hρ₁) (pow_ne_zero x hq)
      have hB_ne : d * q / ρ₂ * q ^ x ≠ 0 :=
        mul_ne_zero (div_ne_zero (mul_ne_zero hd0 hq) hρ₂) (pow_ne_zero x hq)
      have hCA : d * q * q ^ (2 * x) / (d * q / ρ₁ * q ^ x) = ρ₁ * q ^ x := by
        rw [two_mul, pow_add q x x]; field_simp [hd0, hq, hρ₁, pow_ne_zero x hq]
      have hCB : d * q * q ^ (2 * x) / (d * q / ρ₂ * q ^ x) = ρ₂ * q ^ x := by
        rw [two_mul, pow_add q x x]; field_simp [hd0, hq, hρ₂, pow_ne_zero x hq]
      rw [prod_sub_eq_pow_mul_qPochhammer hA_ne (d * q * q ^ (2 * x)) q k, hCA,
        prod_sub_eq_pow_mul_qPochhammer hB_ne (d * q * q ^ (2 * x)) q k, hCB,
        show N - x - k = N - (x + k) by omega, Nat.add_sub_cancel_left]
      have hpow_k : (d * q / ρ₁ * q ^ x) ^ k * (d * q / ρ₂ * q ^ x) ^ k /
            (d * q * q ^ (2 * x)) ^ k = (d * q / (ρ₁ * ρ₂)) ^ k := by
        rw [← mul_pow, ← div_pow, hrat]
      have hd_add : qPochhammer (d * q) q (2 * x) * qPochhammer (d * q * q ^ (2 * x)) q k =
          qPochhammer (d * q) q ((x + k) + x) := by
        rw [← TauCeti.qPochhammer_add, show 2 * x + k = x + k + x by omega]
      have hd_k_ne := right_ne_zero_of_mul (hd_add.symm ▸
        qPochhammer_ne_zero_of_le_field (by omega : x + k + x ≤ 2 * N) hd2N)
      have hqk_ne := qPochhammer_ne_zero_of_le_field (by omega : k ≤ N) hqN
      rw [pow_add (d * q / (ρ₁ * ρ₂)) x k, TauCeti.qPochhammer_add ρ₁ q x k,
        TauCeti.qPochhammer_add ρ₂ q x k, ← hd_add]
      calc _ = (qPochhammer (d * q / (ρ₁ * ρ₂)) q (N - (x + k)) / qPochhammer q q (N - (x + k))) *
              (qPochhammer ρ₁ q x * qPochhammer (ρ₁ * q ^ x) q k *
                (qPochhammer ρ₂ q x * qPochhammer (ρ₂ * q ^ x) q k) *
                ((d * q / (ρ₁ * ρ₂)) ^ x *
                  ((d * q / ρ₁ * q ^ x) ^ k * (d * q / ρ₂ * q ^ x) ^ k /
                    (d * q * q ^ (2 * x)) ^ k))) *
              (deltaBaileyAlpha d q x /
                (qPochhammer (d * q) q (2 * x) * qPochhammer (d * q * q ^ (2 * x)) q k *
                  qPochhammer q q k)) := by
            field_simp [hd2x_ne, hd_k_ne, hqk_ne, pow_ne_zero k hCx_ne]
        _ = _ := by rw [hpow_k]
    · rw [← sum_range_triangular_swap N (fun n x ↦
        (qPochhammer (d * q / (ρ₁ * ρ₂)) q (N - n) / qPochhammer q q (N - n)) *
          (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * (d * q / (ρ₁ * ρ₂)) ^ n) *
          (deltaBaileyAlpha d q x /
            (qPochhammer (d * q) q (n + x) * qPochhammer q q (n - x))))]
      have hcollapse : ∀ n ∈ Finset.range (N + 1),
          (∑ x ∈ Finset.range (n + 1),
              (qPochhammer (d * q / (ρ₁ * ρ₂)) q (N - n) / qPochhammer q q (N - n)) *
                (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * (d * q / (ρ₁ * ρ₂)) ^ n) *
                (deltaBaileyAlpha d q x /
                  (qPochhammer (d * q) q (n + x) * qPochhammer q q (n - x)))) =
            (qPochhammer (d * q / (ρ₁ * ρ₂)) q (N - n) / qPochhammer q q (N - n)) *
              (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * (d * q / (ρ₁ * ρ₂)) ^ n) *
              deltaBaileyBeta (F := F) n := fun n hn ↦ by
        rw [← Finset.mul_sum, deltaBailey_sum_finite hqN hd2N
          (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
      rw [Finset.sum_congr rfl hcollapse, Finset.sum_range_succ' _ N]; simp

/-- **Jackson's terminating very-well-poised ${}_6\phi_5$ summation** over any field `F` when
`1 - d ≠ 0`. -/
theorem sum_jackson_6phi5 {d ρ₁ ρ₂ q : F} {N : ℕ}
    (hd : 1 - d ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hq : q ≠ 0)
    (hqN : qPochhammer q q N ≠ 0)
    (hd2N : qPochhammer (d * q) q (2 * N) ≠ 0)
    (hdρ₁ : qPochhammer (d * q / ρ₁) q N ≠ 0)
    (hdρ₂ : qPochhammer (d * q / ρ₂) q N ≠ 0) :
    (∑ x ∈ Finset.range (N + 1),
        ((1 - d * q ^ (2 * x)) / (1 - d)) *
          (qPochhammer d q x * qPochhammer ρ₁ q x * qPochhammer ρ₂ q x *
              qPochhammer ((q ^ N)⁻¹) q x /
            (qPochhammer q q x * qPochhammer (d * q / ρ₁) q x * qPochhammer (d * q / ρ₂) q x *
              qPochhammer (d * q ^ (N + 1)) q x)) *
          (d * q ^ (N + 1) / (ρ₁ * ρ₂)) ^ x) =
      qPochhammer (d * q) q N * qPochhammer (d * q / (ρ₁ * ρ₂)) q N /
        (qPochhammer (d * q / ρ₁) q N * qPochhammer (d * q / ρ₂) q N) := by
  rw [← sum_jackson_6phi5_poleFree hρ₁ hρ₂ hq hqN hd2N hdρ₁ hdρ₂]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsign : (-1 : F) ^ x * (-1 : F) ^ x = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hqp : q ^ (x.choose 2) * (q ^ (x.choose 2))⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ hq)
  rw [deltaBaileyAlpha_eq_of_one_sub_ne_zero hd x]; symm
  calc _ = ((-1 : F) ^ x * (-1 : F) ^ x) * (q ^ x.choose 2 * (q ^ x.choose 2)⁻¹) *
          (((1 - d * q ^ (2 * x)) / (1 - d)) *
            (qPochhammer d q x * qPochhammer ρ₁ q x * qPochhammer ρ₂ q x *
                qPochhammer ((q ^ N)⁻¹) q x /
              (qPochhammer q q x * qPochhammer (d * q / ρ₁) q x * qPochhammer (d * q / ρ₂) q x *
                qPochhammer (d * q ^ (N + 1)) q x)) *
            (d * q ^ (N + 1) / (ρ₁ * ρ₂)) ^ x) := by ring
    _ = _ := by rw [hsign, hqp, one_mul, one_mul]

end JacksonTerminating

/-! ### Rogers's non-terminating very-well-poised ${}_6\phi_5$ summation -/

section RogersNonTerminating

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma summable_deltaBaileyAlpha_mul_pow {d q w : 𝕜} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    Summable fun r : ℕ ↦ ‖deltaBaileyAlpha d q r‖ * ‖w‖ ^ r := by
  have hq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let B_q : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
  let C : ℝ := max 1 ((1 + ‖d‖) * Real.exp (‖d * q‖ / (1 - ‖q‖)) * B_q)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left C)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg w) r)
  cases r with
  | zero => simp [C]
  | succ r =>
    refine le_trans ?_ (le_max_right 1 _)
    rw [deltaBaileyAlpha_succ, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_pow (-1 : 𝕜), norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have h1 : ‖q‖ ^ ((r + 1) * r / 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    have h2 : ‖1 - d * q ^ (2 * (r + 1))‖ ≤ 1 + ‖d‖ :=
      (norm_sub_le (1 : 𝕜) _).trans (by
        have hqp : ‖q‖ ^ (2 * (r + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        rw [norm_one, norm_mul, norm_pow]; linarith [mul_le_of_le_one_right (norm_nonneg d) hqp])
    have h3 := norm_qPochhammer_le_exp (d * q) hq r
    have h4 := norm_inv_qPochhammer_le hq hq_inf (r + 1)
    have hBq_nn : 0 ≤ B_q := by dsimp [B_q]; positivity
    calc _ ≤ 1 * (1 + ‖d‖) * Real.exp (‖d * q‖ / (1 - ‖q‖)) * B_q := by gcongr
      _ = _ := by ring

/-- Absolute summability of Rogers's pole-free non-terminating ${}_6\phi_5$ series. -/
theorem summable_norm_rogers_6phi5_poleFree {d ρ₁ ρ₂ q : 𝕜}
    (hq : ‖q‖ < 1) (hx : ‖d * q / (ρ₁ * ρ₂)‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0) :
    Summable fun n : ℕ ↦
      ‖deltaBaileyAlpha d q n *
          (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
            (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
          (d * q / (ρ₁ * ρ₂)) ^ n‖ := by
  let B₁ : ℝ := (1 + ‖d * q / ρ₁‖) * Real.exp (‖d * q / ρ₁‖ / (1 - ‖q‖)) /
    ‖qPochhammerInf (d * q / ρ₁) q‖
  let B₂ : ℝ := (1 + ‖d * q / ρ₂‖) * Real.exp (‖d * q / ρ₂‖ / (1 - ‖q‖)) /
    ‖qPochhammerInf (d * q / ρ₂) q‖
  let K : ℝ := Real.exp (‖ρ₁‖ / (1 - ‖q‖)) * Real.exp (‖ρ₂‖ / (1 - ‖q‖)) * B₁ * B₂
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_deltaBaileyAlpha_mul_pow (d := d) hq hx).mul_left K)
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
  have h1 := norm_qPochhammer_le_exp ρ₁ hq n
  have h2 := norm_qPochhammer_le_exp ρ₂ hq n
  have h3 := norm_inv_qPochhammer_le hq hdρ₁ n
  have h4 := norm_inv_qPochhammer_le hq hdρ₂ n
  have hB₁_nn : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; positivity
  calc _ = (‖qPochhammer ρ₁ q n‖ * ‖qPochhammer ρ₂ q n‖ *
          ‖(qPochhammer (d * q / ρ₁) q n)⁻¹‖ * ‖(qPochhammer (d * q / ρ₂) q n)⁻¹‖) *
          (‖deltaBaileyAlpha d q n‖ * ‖d * q / (ρ₁ * ρ₂)‖ ^ n) := by ring
    _ ≤ K * (‖deltaBaileyAlpha d q n‖ * ‖d * q / (ρ₁ * ρ₂)‖ ^ n) := by dsimp [K]; gcongr

/-- Summability of Rogers's pole-free non-terminating ${}_6\phi_5$ series. -/
theorem summable_rogers_6phi5_poleFree {d ρ₁ ρ₂ q : 𝕜}
    (hq : ‖q‖ < 1) (hx : ‖d * q / (ρ₁ * ρ₂)‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0) :
    Summable fun n : ℕ ↦
      deltaBaileyAlpha d q n *
        (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
          (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
        (d * q / (ρ₁ * ρ₂)) ^ n :=
  (summable_norm_rogers_6phi5_poleFree hq hx hdρ₁ hdρ₂).of_norm

/-- **Pole-free Rogers's non-terminating ${}_6\phi_5$ summation** over any complete normed field
`𝕜`: valid even at $d = 1$ via `QCalculus.tsum_bailey_lemma` specialized to
`QCalculus.isBaileyPair_delta`. -/
theorem tsum_rogers_6phi5_poleFree {d ρ₁ ρ₂ q : 𝕜}
    (hq : ‖q‖ < 1) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hx : ‖d * q / (ρ₁ * ρ₂)‖ < 1)
    (hdq : qPochhammerInf (d * q) q ≠ 0)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0) :
    (∑' n : ℕ,
        deltaBaileyAlpha d q n *
          (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
            (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
          (d * q / (ρ₁ * ρ₂)) ^ n) =
      (qPochhammerInf (d * q) q * qPochhammerInf (d * q / (ρ₁ * ρ₂)) q) /
        (qPochhammerInf (d * q / ρ₁) q * qPochhammerInf (d * q / ρ₂) q) := by
  have hpair := isBaileyPair_delta
    (qPochhammer_self_ne_zero_of_norm_lt_one hq)
    (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hdq)
  have hbl := tsum_bailey_lemma hpair hq hx hρ₁ hρ₂ hdq hdρ₁ hdρ₂
    (summable_deltaBaileyAlpha_mul_pow hq hx)
  have hlhs : (∑' n : ℕ, qPochhammer ρ₁ q n * qPochhammer ρ₂ q n *
      (d * q / (ρ₁ * ρ₂)) ^ n * deltaBaileyBeta (F := 𝕜) n) = 1 := by
    rw [tsum_eq_single 0]; · simp
    · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp
  rw [hlhs] at hbl
  have hx_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hx
  rw [tsum_congr fun n : ℕ ↦ show
    deltaBaileyAlpha d q n * (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
        (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
      (d * q / (ρ₁ * ρ₂)) ^ n =
    qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * (d * q / (ρ₁ * ρ₂)) ^ n *
      deltaBaileyAlpha d q n /
      (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n) by ring]
  set S := ∑' n : ℕ, qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * (d * q / (ρ₁ * ρ₂)) ^ n *
    deltaBaileyAlpha d q n / (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)
  field_simp [hdq, hx_inf, hdρ₁, hdρ₂] at hbl ⊢
  linear_combination -hbl

/-- Summability of Rogers's non-terminating ${}_6\phi_5$ series when `1 - d ≠ 0`. -/
theorem summable_rogers_6phi5 {d ρ₁ ρ₂ q : 𝕜}
    (hd : 1 - d ≠ 0) (hq : ‖q‖ < 1) (hx : ‖d * q / (ρ₁ * ρ₂)‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0) :
    Summable fun n : ℕ ↦
      ((1 - d * q ^ (2 * n)) / (1 - d)) *
        (qPochhammer d q n * qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
          (qPochhammer q q n * qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
        ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) * (d * q / (ρ₁ * ρ₂)) ^ n :=
  (summable_rogers_6phi5_poleFree hq hx hdρ₁ hdρ₂).congr fun n ↦ by
    rw [deltaBaileyAlpha_eq_of_one_sub_ne_zero hd n]; ring

/-- **Rogers's non-terminating ${}_6\phi_5$ summation** over any complete normed field `𝕜` when
`1 - d ≠ 0`. -/
theorem tsum_rogers_6phi5 {d ρ₁ ρ₂ q : 𝕜}
    (hd : 1 - d ≠ 0) (hq : ‖q‖ < 1) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hx : ‖d * q / (ρ₁ * ρ₂)‖ < 1)
    (hdq : qPochhammerInf (d * q) q ≠ 0)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0) :
    (∑' n : ℕ,
        ((1 - d * q ^ (2 * n)) / (1 - d)) *
          (qPochhammer d q n * qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
            (qPochhammer q q n * qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
          ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) * (d * q / (ρ₁ * ρ₂)) ^ n) =
      (qPochhammerInf (d * q) q * qPochhammerInf (d * q / (ρ₁ * ρ₂)) q) /
        (qPochhammerInf (d * q / ρ₁) q * qPochhammerInf (d * q / ρ₂) q) := by
  rw [← tsum_rogers_6phi5_poleFree hq hρ₁ hρ₂ hx hdq hdρ₁ hdρ₂]
  exact tsum_congr fun n ↦ by rw [deltaBaileyAlpha_eq_of_one_sub_ne_zero hd n]; ring

/-- Concrete non-vacuity witness for Rogers's pole-free ${}_6\phi_5$ summation at the pole locus
$d = 1$ with $(\rho_1, \rho_2, q) = (-2, -2, 1 / 2)$ on $\mathbb{R}$, showing nonvanishing sum. -/
theorem tsum_rogers_6phi5_poleFree_witness :
    (∑' n : ℕ,
        deltaBaileyAlpha (1 : ℝ) (1 / 2) n *
          (qPochhammer (-2 : ℝ) (1 / 2) n * qPochhammer (-2 : ℝ) (1 / 2) n /
            (qPochhammer (-1 / 4 : ℝ) (1 / 2) n * qPochhammer (-1 / 4 : ℝ) (1 / 2) n)) *
          (1 / 8 : ℝ) ^ n) =
      qPochhammerInf (1 / 2 : ℝ) (1 / 2) * qPochhammerInf (1 / 8) (1 / 2) /
        (qPochhammerInf (-1 / 4 : ℝ) (1 / 2) * qPochhammerInf (-1 / 4 : ℝ) (1 / 2)) ∧
      (qPochhammerInf (1 / 2 : ℝ) (1 / 2) * qPochhammerInf (1 / 8) (1 / 2) /
        (qPochhammerInf (-1 / 4 : ℝ) (1 / 2) * qPochhammerInf (-1 / 4 : ℝ) (1 / 2))) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hx : ‖(1 : ℝ) * (1 / 2) / ((-2) * (-2))‖ < 1 := by norm_num
  have hdq : qPochhammerInf ((1 : ℝ) * (1 / 2)) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hdρ : qPochhammerInf ((1 : ℝ) * (1 / 2) / (-2)) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have h := tsum_rogers_6phi5_poleFree (d := (1 : ℝ)) (ρ₁ := -2) (ρ₂ := -2) (q := 1 / 2)
    hq (by norm_num) (by norm_num) hx hdq hdρ hdρ
  rw [show (1 : ℝ) * (1 / 2) / (-2) = -1 / 4 by norm_num,
    show (1 : ℝ) * (1 / 2) / ((-2) * (-2)) = 1 / 8 by norm_num,
    show (1 : ℝ) * (1 / 2) = 1 / 2 by norm_num] at h
  refine ⟨h, div_ne_zero (mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)))
    (mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num))
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)))⟩

end RogersNonTerminating

/-! ### Confluent very-well-poised ${}_5\phi_5$ summation with unrestricted argument ratio -/

section ConfluentFivePhiFive

private lemma tendsto_qPochhammer_of_tendsto_zero {𝕜 : Type*} [NormedField 𝕜]
    (q : 𝕜) (x : ℕ) {f : ℕ → 𝕜}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ qPochhammer (f N) q x) Filter.atTop (nhds 1) := by
  induction x with
  | zero => simp
  | succ x ih =>
    have hstep : Filter.Tendsto (fun N : ℕ ↦ 1 - f N * q ^ x) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hf.mul_const (q ^ x))
    simpa [TauCeti.qPochhammer_succ] using ih.mul hstep

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma summable_deltaBaileyAlpha_mul_pow_unrestricted {d q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    Summable fun r : ℕ ↦ ‖deltaBaileyAlpha d q r‖ * ‖w‖ ^ r := by
  have hq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let B_q : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
  let C : ℝ := max 1 ((1 + ‖d‖) * Real.exp (‖d * q‖ / (1 - ‖q‖)) * B_q)
  have hlim : Filter.Tendsto (fun r : ℕ ↦ ‖q‖ ^ r * ‖w‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖w‖
  have hgeom : Summable fun r : ℕ ↦ ‖q‖ ^ (r.choose 2) * ‖w‖ ^ r := by
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with r hr
    have hnn : 0 ≤ ‖q‖ ^ (r.choose 2) * ‖w‖ ^ r := by positivity
    have hnn1 : 0 ≤ ‖q‖ ^ ((r + 1).choose 2) * ‖w‖ ^ (r + 1) := by positivity
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn, choose_two_succ, pow_add, pow_succ]
    calc _ = (‖q‖ ^ r * ‖w‖) * (‖q‖ ^ (r.choose 2) * ‖w‖ ^ r) := by ring
      _ ≤ (1 / 2) * (‖q‖ ^ (r.choose 2) * ‖w‖ ^ r) := mul_le_mul_of_nonneg_right hr.le hnn
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) (hgeom.mul_left C)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg w) r)
  cases r with
  | zero => simp [C]
  | succ r =>
    have hch : (r + 1) * r / 2 = (r + 1).choose 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
    rw [deltaBaileyAlpha_succ, hch, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_pow (-1 : 𝕜), norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have h2 : ‖1 - d * q ^ (2 * (r + 1))‖ ≤ 1 + ‖d‖ :=
      (norm_sub_le (1 : 𝕜) _).trans (by
        have hqp : ‖q‖ ^ (2 * (r + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        rw [norm_one, norm_mul, norm_pow]; linarith [mul_le_of_le_one_right (norm_nonneg d) hqp])
    have h3 := norm_qPochhammer_le_exp (d * q) hq r
    have h4 := norm_inv_qPochhammer_le hq hq_inf (r + 1)
    have hBq_nn : 0 ≤ B_q := by dsimp [B_q]; positivity
    have hbd : ‖1 - d * q ^ (2 * (r + 1))‖ * ‖qPochhammer (d * q) q r‖ *
        ‖(qPochhammer q q (r + 1))⁻¹‖ ≤ C :=
      (by gcongr : _ ≤ (1 + ‖d‖) * Real.exp (‖d * q‖ / (1 - ‖q‖)) * B_q).trans (le_max_right 1 _)
    calc ‖q‖ ^ (r + 1).choose 2 * ‖1 - d * q ^ (2 * (r + 1))‖ *
            ‖qPochhammer (d * q) q r‖ * ‖(qPochhammer q q (r + 1))⁻¹‖
        = (‖1 - d * q ^ (2 * (r + 1))‖ * ‖qPochhammer (d * q) q r‖ *
            ‖(qPochhammer q q (r + 1))⁻¹‖) * ‖q‖ ^ (r + 1).choose 2 := by ring
      _ ≤ C * ‖q‖ ^ (r + 1).choose 2 :=
          mul_le_mul_of_nonneg_right hbd (pow_nonneg (norm_nonneg q) _)

/-- Absolute summability of the confluent very-well-poised ${}_5\phi_5$ series for arbitrary
argument ratio $d q / (\rho_1 \rho_2)$ (requiring no norm bound on $d q / (\rho_1 \rho_2)$). -/
theorem summable_norm_confluent_5phi5_poleFree {d ρ₁ ρ₂ q : 𝕜}
    (hq : ‖q‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0) :
    Summable fun n : ℕ ↦
      ‖deltaBaileyAlpha d q n *
          (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
            (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
          (d * q / (ρ₁ * ρ₂)) ^ n‖ := by
  let B₁ : ℝ := (1 + ‖d * q / ρ₁‖) * Real.exp (‖d * q / ρ₁‖ / (1 - ‖q‖)) /
    ‖qPochhammerInf (d * q / ρ₁) q‖
  let B₂ : ℝ := (1 + ‖d * q / ρ₂‖) * Real.exp (‖d * q / ρ₂‖ / (1 - ‖q‖)) /
    ‖qPochhammerInf (d * q / ρ₂) q‖
  let K : ℝ := Real.exp (‖ρ₁‖ / (1 - ‖q‖)) * Real.exp (‖ρ₂‖ / (1 - ‖q‖)) * B₁ * B₂
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_deltaBaileyAlpha_mul_pow_unrestricted (d := d) hq
      (d * q / (ρ₁ * ρ₂))).mul_left K)
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
  have h1 := norm_qPochhammer_le_exp ρ₁ hq n
  have h2 := norm_qPochhammer_le_exp ρ₂ hq n
  have h3 := norm_inv_qPochhammer_le hq hdρ₁ n
  have h4 := norm_inv_qPochhammer_le hq hdρ₂ n
  have hB₁_nn : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; positivity
  calc _ = (‖qPochhammer ρ₁ q n‖ * ‖qPochhammer ρ₂ q n‖ *
          ‖(qPochhammer (d * q / ρ₁) q n)⁻¹‖ * ‖(qPochhammer (d * q / ρ₂) q n)⁻¹‖) *
          (‖deltaBaileyAlpha d q n‖ * ‖d * q / (ρ₁ * ρ₂)‖ ^ n) := by ring
    _ ≤ K * (‖deltaBaileyAlpha d q n‖ * ‖d * q / (ρ₁ * ρ₂)‖ ^ n) := by dsimp [K]; gcongr

/-- Summability of the pole-free confluent very-well-poised ${}_5\phi_5$ series for arbitrary
argument ratio $d q / (\rho_1 \rho_2)$. -/
theorem summable_confluent_5phi5_poleFree {d ρ₁ ρ₂ q : 𝕜}
    (hq : ‖q‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0) :
    Summable fun n : ℕ ↦
      deltaBaileyAlpha d q n *
        (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
          (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
        (d * q / (ρ₁ * ρ₂)) ^ n :=
  (summable_norm_confluent_5phi5_poleFree hq hdρ₁ hdρ₂).of_norm

/-- **Pole-free confluent very-well-poised ${}_5\phi_5$ summation** over any complete normed field
`𝕜`: valid for all `d` (including $d = 1$) and for **arbitrary** nonzero
$\rho_1, \rho_2 \in \mathbb{K}$ without requiring $\|d q / (\rho_1 \rho_2)\| < 1$. -/
theorem tsum_confluent_5phi5_poleFree {d ρ₁ ρ₂ q : 𝕜}
    (hq : ‖q‖ < 1) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hdq : qPochhammerInf (d * q) q ≠ 0)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0) :
    (∑' n : ℕ,
        deltaBaileyAlpha d q n *
          (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
            (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
          (d * q / (ρ₁ * ρ₂)) ^ n) =
      (qPochhammerInf (d * q) q * qPochhammerInf (d * q / (ρ₁ * ρ₂)) q) /
        (qPochhammerInf (d * q / ρ₁) q * qPochhammerInf (d * q / ρ₂) q) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  · let term : ℕ → 𝕜 := fun x ↦
      deltaBaileyAlpha d q x *
        (qPochhammer ρ₁ q x * qPochhammer ρ₂ q x /
          (qPochhammer (d * q / ρ₁) q x * qPochhammer (d * q / ρ₂) q x)) *
        (d * q / (ρ₁ * ρ₂)) ^ x
    let L : ℕ → ℕ → 𝕜 := fun N x ↦
      if x ≤ N then
        term x * (qPochhammer (q ^ (N - x + 1)) q x / qPochhammer (d * q ^ (N + 1)) q x)
      else 0
    have hsum_N : ∀ N : ℕ,
        (∑' x : ℕ, L N x) =
          qPochhammer (d * q) q N * qPochhammer (d * q / (ρ₁ * ρ₂)) q N /
            (qPochhammer (d * q / ρ₁) q N * qPochhammer (d * q / ρ₂) q N) := fun N ↦ by
      have hL_sum : (∑' x : ℕ, L N x) = ∑ x ∈ Finset.range (N + 1), L N x :=
        tsum_eq_sum fun x hx ↦ by
          have hnx : ¬ x ≤ N := by simp only [Finset.mem_range, not_lt] at hx; omega
          dsimp only [L]; simp only [hnx, ↓reduceIte]
      have hqN := qPochhammer_self_ne_zero_of_norm_lt_one hq N
      have hd2N := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hdq (2 * N)
      have hdρ₁N := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hdρ₁ N
      have hdρ₂N := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hdρ₂ N
      rw [hL_sum, ← sum_jackson_6phi5_poleFree hρ₁ hρ₂ hq0 hqN hd2N hdρ₁N hdρ₂N]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxN : x ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
      dsimp only [L, term]; simp only [hxN, ↓reduceIte]
      have hqNx := qPochhammer_ne_zero_of_le_field (Nat.sub_le N x) hqN
      have hqN_split : qPochhammer q q N =
          qPochhammer q q (N - x) * qPochhammer (q ^ (N - x + 1)) q x := by
        rw [pow_succ' q (N - x), ← TauCeti.qPochhammer_add q q (N - x) x,
          Nat.sub_add_cancel hxN]
      have hd_nx : qPochhammer (d * q) q (N + x) =
          qPochhammer (d * q) q N * qPochhammer (d * q ^ (N + 1)) q x := by
        rw [TauCeti.qPochhammer_add (d * q) q N x, mul_assoc d q (q ^ N), ← pow_succ' q N]
      have hdNx_tail := right_ne_zero_of_mul
        (hd_nx ▸ qPochhammer_ne_zero_of_le_field (by omega : N + x ≤ 2 * N) hd2N)
      have hd1x_ne := qPochhammer_ne_zero_of_le_field hxN hdρ₁N
      have hd2x_ne := qPochhammer_ne_zero_of_le_field hxN hdρ₂N
      have hpow_arg : (d * q ^ (N + 1) / (ρ₁ * ρ₂)) ^ x =
          q ^ (N * x) * (d * q / (ρ₁ * ρ₂)) ^ x := by
        rw [pow_succ' q N, show d * (q * q ^ N) / (ρ₁ * ρ₂) = q ^ N * (d * q / (ρ₁ * ρ₂)) by ring,
          mul_pow, ← pow_mul]
      rw [qPochhammer_inv_pow_eq hq0 hxN hqNx, hqN_split, hpow_arg]
      have hsq1 : (-1 : 𝕜) ^ x * (-1 : 𝕜) ^ x = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      field_simp [hqNx, hdNx_tail, hd1x_ne, hd2x_ne,
        pow_ne_zero (x.choose 2) hq0, pow_ne_zero (N * x) hq0]
      linear_combination
        deltaBaileyAlpha d q x * qPochhammer ρ₁ q x * qPochhammer ρ₂ q x *
          qPochhammer (q ^ (N - x + 1)) q x * (d * q / (ρ₁ * ρ₂)) ^ x * (-hsq1)
    let B_dq : ℝ := (1 + ‖d * q‖) * Real.exp (‖d * q‖ / (1 - ‖q‖)) / ‖qPochhammerInf (d * q) q‖
    let M : ℝ := Real.exp (1 / (1 - ‖q‖)) * (Real.exp (‖d * q‖ / (1 - ‖q‖)) * B_dq)
    have hlim_lhs : Filter.Tendsto (fun N : ℕ ↦ ∑' x : ℕ, L N x) Filter.atTop
        (nhds (∑' x : ℕ, term x)) := by
      refine tendsto_tsum_of_dominated_convergence
        ((summable_norm_confluent_5phi5_poleFree hq hdρ₁ hdρ₂).mul_left M)
        (fun x ↦ ?_) (Filter.Eventually.of_forall fun N x ↦ ?_)
      · have hsub1 : Filter.Tendsto (fun N : ℕ ↦ N - x + 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m + x, fun N hN ↦ by omega⟩
        have hsucc : Filter.Tendsto (fun N : ℕ ↦ N + 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun N hN ↦ by omega⟩
        have hq_zero : Filter.Tendsto (fun m : ℕ ↦ q ^ m) Filter.atTop (nhds 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr (by
            simpa only [norm_pow] using
              tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
        have hnum := tendsto_qPochhammer_of_tendsto_zero q x (hq_zero.comp hsub1)
        have hden := tendsto_qPochhammer_of_tendsto_zero q x
          (by simpa using (hq_zero.comp hsucc).const_mul d)
        have hfrac : Filter.Tendsto
            (fun N : ℕ ↦ qPochhammer (q ^ (N - x + 1)) q x / qPochhammer (d * q ^ (N + 1)) q x)
            Filter.atTop (nhds 1) := by
          have hdiv := hnum.div hden one_ne_zero
          rwa [div_one] at hdiv
        have hev : ∀ᶠ N : ℕ in Filter.atTop,
            L N x = term x *
              (qPochhammer (q ^ (N - x + 1)) q x / qPochhammer (d * q ^ (N + 1)) q x) :=
          Filter.eventually_atTop.mpr ⟨x, fun N hN ↦ by dsimp only [L]; simp only [hN, ↓reduceIte]⟩
        have hmul_lim : Filter.Tendsto
            (fun N : ℕ ↦ term x *
              (qPochhammer (q ^ (N - x + 1)) q x / qPochhammer (d * q ^ (N + 1)) q x))
            Filter.atTop (nhds (term x)) := by
          have hm := hfrac.const_mul (term x)
          rwa [mul_one] at hm
        exact hmul_lim.congr' (hev.mono fun N h ↦ h.symm)
      · dsimp only [L]; split_ifs with hxN
        · have hnum_le : ‖qPochhammer (q ^ (N - x + 1)) q x‖ ≤ Real.exp (1 / (1 - ‖q‖)) := by
            refine (norm_qPochhammer_le_exp (q ^ (N - x + 1)) hq x).trans (Real.exp_le_exp.mpr ?_)
            have hqp : ‖q ^ (N - x + 1)‖ ≤ 1 := by
              rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
            exact div_le_div_of_nonneg_right hqp (sub_nonneg.mpr hq.le)
          have hd_nx : qPochhammer (d * q) q (N + x) =
              qPochhammer (d * q) q N * qPochhammer (d * q ^ (N + 1)) q x := by
            rw [TauCeti.qPochhammer_add (d * q) q N x, mul_assoc d q (q ^ N), ← pow_succ' q N]
          have hdNx_ne := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hdq (N + x)
          have hinv_eq : (qPochhammer (d * q ^ (N + 1)) q x)⁻¹ =
              qPochhammer (d * q) q N * (qPochhammer (d * q) q (N + x))⁻¹ := by
            have htail_ne := right_ne_zero_of_mul (hd_nx ▸ hdNx_ne)
            rw [eq_comm, mul_inv_eq_iff_eq_mul₀ hdNx_ne, hd_nx]
            field_simp [htail_ne]
          have hden_le : ‖(qPochhammer (d * q ^ (N + 1)) q x)⁻¹‖ ≤
              Real.exp (‖d * q‖ / (1 - ‖q‖)) * B_dq := by
            rw [hinv_eq, norm_mul]
            exact mul_le_mul (norm_qPochhammer_le_exp (d * q) hq N)
              (norm_inv_qPochhammer_le hq hdq (N + x)) (norm_nonneg _) (Real.exp_nonneg _)
          rw [norm_mul (term x), div_eq_mul_inv (qPochhammer (q ^ (N - x + 1)) q x),
            norm_mul (qPochhammer (q ^ (N - x + 1)) q x), mul_comm ‖term x‖]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hnum_le hden_le (norm_nonneg _) (Real.exp_nonneg _))
            (norm_nonneg (term x))
        · rw [norm_zero]
          have hB_nn : 0 ≤ B_dq := by dsimp [B_dq]; positivity
          have hM_nn : 0 ≤ M := by dsimp [M]; positivity
          positivity
    have hlim_rhs : Filter.Tendsto
        (fun N : ℕ ↦ qPochhammer (d * q) q N * qPochhammer (d * q / (ρ₁ * ρ₂)) q N /
          (qPochhammer (d * q / ρ₁) q N * qPochhammer (d * q / ρ₂) q N))
        Filter.atTop
        (nhds ((qPochhammerInf (d * q) q * qPochhammerInf (d * q / (ρ₁ * ρ₂)) q) /
          (qPochhammerInf (d * q / ρ₁) q * qPochhammerInf (d * q / ρ₂) q))) :=
      ((TauCeti.tendsto_qPochhammer hq (d * q)).mul
        (TauCeti.tendsto_qPochhammer hq (d * q / (ρ₁ * ρ₂)))).div
        ((TauCeti.tendsto_qPochhammer hq (d * q / ρ₁)).mul
          (TauCeti.tendsto_qPochhammer hq (d * q / ρ₂)))
        (mul_ne_zero hdρ₁ hdρ₂)
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun N ↦ (hsum_N N).symm)

/-- Summability of the confluent very-well-poised ${}_5\phi_5$ series when `1 - d ≠ 0`, with no
norm restriction on $d q / (\rho_1 \rho_2)$. -/
theorem summable_confluent_5phi5 {d ρ₁ ρ₂ q : 𝕜}
    (hd : 1 - d ≠ 0) (hq : ‖q‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0) :
    Summable fun n : ℕ ↦
      ((1 - d * q ^ (2 * n)) / (1 - d)) *
        (qPochhammer d q n * qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
          (qPochhammer q q n * qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
        ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) * (d * q / (ρ₁ * ρ₂)) ^ n :=
  (summable_confluent_5phi5_poleFree hq hdρ₁ hdρ₂).congr fun n ↦ by
    rw [deltaBaileyAlpha_eq_of_one_sub_ne_zero hd n]; ring

/-- **Confluent very-well-poised ${}_5\phi_5$ summation** over any complete normed field `𝕜` when
`1 - d ≠ 0`, valid for arbitrary nonzero $\rho_1, \rho_2 \in \mathbb{K}$ without requiring
$\|d q / (\rho_1 \rho_2)\| < 1$. -/
theorem tsum_confluent_5phi5 {d ρ₁ ρ₂ q : 𝕜}
    (hd : 1 - d ≠ 0) (hq : ‖q‖ < 1) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hdq : qPochhammerInf (d * q) q ≠ 0)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0) :
    (∑' n : ℕ,
        ((1 - d * q ^ (2 * n)) / (1 - d)) *
          (qPochhammer d q n * qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
            (qPochhammer q q n * qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
          ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) * (d * q / (ρ₁ * ρ₂)) ^ n) =
      (qPochhammerInf (d * q) q * qPochhammerInf (d * q / (ρ₁ * ρ₂)) q) /
        (qPochhammerInf (d * q / ρ₁) q * qPochhammerInf (d * q / ρ₂) q) := by
  rw [← tsum_confluent_5phi5_poleFree hq hρ₁ hρ₂ hdq hdρ₁ hdρ₂]
  exact tsum_congr fun n ↦ by rw [deltaBaileyAlpha_eq_of_one_sub_ne_zero hd n]; ring

/-- Concrete non-vacuity witness for the confluent ${}_5\phi_5$ summation outside the unit disk
at $(d, \rho_1, \rho_2, q) = (1, -1 / 3, 1 / 3, 1 / 2)$ on $\mathbb{R}$, where the argument ratio
has $|d q / (\rho_1 \rho_2)| = |-9 / 2| = 9 / 2 > 1$ and the sum is nonzero. -/
theorem tsum_confluent_5phi5_poleFree_witness :
    (∑' n : ℕ,
        deltaBaileyAlpha (1 : ℝ) (1 / 2) n *
          (qPochhammer (-1 / 3 : ℝ) (1 / 2) n * qPochhammer (1 / 3 : ℝ) (1 / 2) n /
            (qPochhammer (-3 / 2 : ℝ) (1 / 2) n * qPochhammer (3 / 2 : ℝ) (1 / 2) n)) *
          (-9 / 2 : ℝ) ^ n) =
      qPochhammerInf (1 / 2 : ℝ) (1 / 2) * qPochhammerInf (-9 / 2) (1 / 2) /
        (qPochhammerInf (-3 / 2 : ℝ) (1 / 2) * qPochhammerInf (3 / 2 : ℝ) (1 / 2)) ∧
      1 < ‖(-9 / 2 : ℝ)‖ ∧
      (qPochhammerInf (1 / 2 : ℝ) (1 / 2) * qPochhammerInf (-9 / 2) (1 / 2) /
        (qPochhammerInf (-3 / 2 : ℝ) (1 / 2) * qPochhammerInf (3 / 2 : ℝ) (1 / 2))) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hdq : qPochhammerInf ((1 : ℝ) * (1 / 2)) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hneg32 : qPochhammerInf (-3 / 2 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ by
      have : (-3 / 2 : ℝ) * (1 / 2) ^ k < 0 :=
        mul_neg_of_neg_of_pos (by norm_num) (pow_pos (by norm_num) k)
      linarith
  have hneg92 : qPochhammerInf (-9 / 2 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ by
      have : (-9 / 2 : ℝ) * (1 / 2) ^ k < 0 :=
        mul_neg_of_neg_of_pos (by norm_num) (pow_pos (by norm_num) k)
      linarith
  have hpos32 : qPochhammerInf (3 / 2 : ℝ) (1 / 2) ≠ 0 := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq (3 / 2 : ℝ),
      show (3 / 2 : ℝ) * (1 / 2) = 3 / 4 by norm_num]
    exact mul_ne_zero (by norm_num)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num))
  have hdρ₁ : qPochhammerInf ((1 : ℝ) * (1 / 2) / (-1 / 3)) (1 / 2) ≠ 0 := by
    rwa [show (1 : ℝ) * (1 / 2) / (-1 / 3) = -3 / 2 by norm_num]
  have hdρ₂ : qPochhammerInf ((1 : ℝ) * (1 / 2) / (1 / 3)) (1 / 2) ≠ 0 := by
    rwa [show (1 : ℝ) * (1 / 2) / (1 / 3) = 3 / 2 by norm_num]
  have h := tsum_confluent_5phi5_poleFree (d := (1 : ℝ)) (ρ₁ := -1 / 3) (ρ₂ := 1 / 3) (q := 1 / 2)
    hq (by norm_num) (by norm_num) hdq hdρ₁ hdρ₂
  rw [show (1 : ℝ) * (1 / 2) / (-1 / 3) = -3 / 2 by norm_num,
    show (1 : ℝ) * (1 / 2) / (1 / 3) = 3 / 2 by norm_num,
    show (1 : ℝ) * (1 / 2) / ((-1 / 3) * (1 / 3)) = -9 / 2 by norm_num,
    show (1 : ℝ) * (1 / 2) = 1 / 2 by norm_num] at h
  have hdq' : qPochhammerInf (1 / 2 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  exact ⟨h, by norm_num, div_ne_zero (mul_ne_zero hdq' hneg92) (mul_ne_zero hneg32 hpos32)⟩

end ConfluentFivePhiFive

end QCalculus
