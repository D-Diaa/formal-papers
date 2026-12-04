module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Lower Bounds for Complex Power Sums

This module develops Dirichlet-approximation lower bounds for finite complex power sums
`∑ i ∈ s, (c i : ℂ) * (z i) ^ n` with nonnegative real weights `c i ≥ 0`, generalizing
Monsky's complex power-sum lemma.

Using `TauCeti.simultaneous_dirichlet`, for any finite family `w : ι → ℂ`, positive integer
`M`, and parameter `Q ≥ 2`, there is a positive multiple `n` of `M` bounded by
`M * Q ^ s.card` such that `‖w i‖ ^ n * Real.cos (2 * Real.pi / Q) ≤ ((w i) ^ n).re`
simultaneously for all `i ∈ s`. Specializing to `Q = 4` aligns all phases into the closed
right half-plane `Re ≥ 0`; normalizing by a chosen term `z i₀ ≠ 0` then isolates the
`i₀`-th contribution and yields
`c i₀ * ‖z i₀‖ ^ n ≤ ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖`
for infinitely many `n`, with explicit quantitative bound `n ≤ M * 4 ^ s.card`.

## Main declarations

* `Complex.exists_nat_dvd_norm_pow_mul_cos_le_re_pow_of_fintype`,
  `Complex.exists_nat_dvd_norm_pow_mul_cos_le_re_pow`: quantitative simultaneous phase alignment
  via `TauCeti.simultaneous_dirichlet` for `Q ≥ 2`.
* `Complex.exists_nat_dvd_re_pow_nonneg`,
  `Complex.exists_nat_dvd_re_pow_nonneg_of_fintype`: `Q = 4` right-half-plane phase alignment
  `0 ≤ ((w i) ^ n).re` with `M ∣ n` and `n ≤ M * 4 ^ s.card`.
* `Complex.exists_nat_dvd_mul_norm_pow_le_norm_sum_pow`,
  `Complex.exists_nat_ge_mul_norm_pow_le_norm_sum_pow`: weighted Monsky complex power-sum
  lower bound `c i₀ * ‖z i₀‖ ^ n ≤ ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖`
  for nonnegative real weights.
* `Complex.exists_nat_ge_norm_pow_le_norm_sum_pow`,
  `Complex.exists_nat_ge_sup'_norm_pow_le_norm_sum_pow`: unweighted and maximum-modulus Monsky
  power-sum lower bounds.
* `Complex.exists_nat_ge_mul_sum_norm_pow_le_norm_sum_pow`: near-triangle-equality lower bound
  `θ * ∑ i ∈ s, c i * ‖z i‖ ^ n ≤ ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖`
  for any `θ < 1`.
* `Complex.frequently_mul_norm_pow_le_norm_sum_pow`,
  `Complex.frequently_norm_pow_le_norm_sum_pow`,
  `Complex.frequently_sup'_norm_pow_le_norm_sum_pow`: `Filter.atTop` frequency formulations.
* `Complex.frequently_mul_pow_lt_norm_sum_pow`,
  `Complex.exists_nat_pos_mul_pow_lt_norm_sum_pow`, `Complex.not_isBigO_sum_mul_pow`,
  `Complex.not_isBigO_sum_pow`, `Complex.norm_le_of_isBigO_sum_mul_pow`,
  `Complex.norm_le_of_isBigO_sum_pow`: exponential growth lower bounds, non-`O(r ^ n)`
  results, and contrapositive modulus bounds.
* `Complex.sum_pow_witness_signed_weights_eq_zero`,
  `Complex.isBigO_sum_pow_at_max_norm_witness`, `Complex.norm_sum_pow_even_witness`,
  `Complex.sum_pow_odd_witness_eq_zero`: sharpness and non-vacuity witnesses demonstrating
  necessity of weight nonnegativity, strict inequality `r < ‖z i₀‖`, and frequency
  (`∃ᶠ` vs `∀ᶠ`).
-/

public section

open Filter Asymptotics

namespace Complex

/-! ### Simultaneous phase alignment via Dirichlet approximation -/

private lemma re_pow_eq_norm_pow_mul_cos_arg (w : ℂ) (n : ℕ) :
    (w ^ n).re = ‖w‖ ^ n * Real.cos ((n : ℝ) * w.arg) := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I w]
  rw [mul_pow, ← ofReal_pow, ← exp_nat_mul]
  have hmul : (n : ℂ) * (↑w.arg * I) = ↑((n : ℝ) * w.arg) * I := by
    push_cast
    ring
  rw [hmul, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- Quantitative simultaneous phase alignment for a finitely indexed family of complex numbers.
Given `w : ι → ℂ`, a positive integer `M`, and `Q ≥ 2`, Dirichlet's simultaneous
approximation theorem produces a positive multiple `n` of `M` with
`n ≤ M * Q ^ Fintype.card ι` such that
`‖w i‖ ^ n * Real.cos (2 * Real.pi / Q) ≤ ((w i) ^ n).re` for every `i`. -/
theorem exists_nat_dvd_norm_pow_mul_cos_le_re_pow_of_fintype {ι : Type*} [Fintype ι]
    (w : ι → ℂ) {M : ℕ} (hM : 0 < M) {Q : ℝ} (hQ : 2 ≤ Q) :
    ∃ n : ℕ, 0 < n ∧ M ∣ n ∧ (n : ℝ) ≤ (M : ℝ) * Q ^ Fintype.card ι ∧
      ∀ i : ι, ‖w i‖ ^ n * Real.cos (2 * Real.pi / Q) ≤ ((w i) ^ n).re := by
  have hQ₁ : 1 < Q := by linarith
  have hQ₀ : 0 < Q := by linarith
  let α : ι → ℝ := fun i ↦ (M : ℝ) * (w i).arg / (2 * Real.pi)
  obtain ⟨x, y, hy_pos, hy_le, happrox⟩ := TauCeti.simultaneous_dirichlet α hQ₁
  let k : ℕ := y.toNat
  have hk_cast : (k : ℝ) = (y : ℝ) := by
    dsimp [k]
    exact_mod_cast Int.toNat_of_nonneg hy_pos.le
  have hk_pos : 0 < k := by
    dsimp [k]
    exact Int.lt_toNat.mpr (by simpa using hy_pos)
  refine ⟨M * k, Nat.mul_pos hM hk_pos, dvd_mul_right M k, ?_, fun i ↦ ?_⟩
  · calc ((M * k : ℕ) : ℝ) = (M : ℝ) * (y : ℝ) := by rw [Nat.cast_mul, hk_cast]
      _ ≤ (M : ℝ) * Q ^ Fintype.card ι := mul_le_mul_of_nonneg_left hy_le (Nat.cast_nonneg M)
  · rw [re_pow_eq_norm_pow_mul_cos_arg]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    set δ : ℝ := (α i * (y : ℝ) - (x i : ℝ)) * (2 * Real.pi)
    have hangle : ((M * k : ℕ) : ℝ) * (w i).arg = δ + (x i : ℤ) * (2 * Real.pi) := by
      rw [Nat.cast_mul, hk_cast]
      dsimp [δ, α]
      field_simp [h2pi_pos.ne']
      ring
    rw [hangle, Real.cos_add_int_mul_two_pi, ← Real.cos_abs δ]
    have hδ_le : |δ| ≤ 2 * Real.pi / Q := by
      dsimp [δ]
      rw [abs_mul, abs_of_pos h2pi_pos, abs_sub_comm]
      calc |(x i : ℝ) - α i * (y : ℝ)| * (2 * Real.pi)
          ≤ Q⁻¹ * (2 * Real.pi) := mul_le_mul_of_nonneg_right (happrox i) h2pi_pos.le
        _ = 2 * Real.pi / Q := by rw [inv_mul_eq_div]
    have hpi : 2 * Real.pi / Q ≤ Real.pi := by
      rw [div_le_iff₀ hQ₀]
      nlinarith [Real.pi_pos]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg δ) hpi hδ_le

/-- Quantitative simultaneous phase alignment for a `Finset`-indexed family of complex
numbers. Given `s : Finset ι`, `w : ι → ℂ`, `0 < M`, and `2 ≤ Q`, there exists a positive
multiple `n` of `M` with `n ≤ M * Q ^ s.card` such that
`‖w i‖ ^ n * Real.cos (2 * Real.pi / Q) ≤ ((w i) ^ n).re` for every `i ∈ s`. -/
theorem exists_nat_dvd_norm_pow_mul_cos_le_re_pow {ι : Type*} (s : Finset ι)
    (w : ι → ℂ) {M : ℕ} (hM : 0 < M) {Q : ℝ} (hQ : 2 ≤ Q) :
    ∃ n : ℕ, 0 < n ∧ M ∣ n ∧ (n : ℝ) ≤ (M : ℝ) * Q ^ s.card ∧
      ∀ i ∈ s, ‖w i‖ ^ n * Real.cos (2 * Real.pi / Q) ≤ ((w i) ^ n).re := by
  obtain ⟨n, hn_pos, hdvd, hle, hcos⟩ :=
    exists_nat_dvd_norm_pow_mul_cos_le_re_pow_of_fintype (fun i : s ↦ w i.1) hM hQ
  refine ⟨n, hn_pos, hdvd, ?_, fun i hi ↦ hcos ⟨i, hi⟩⟩
  simpa [Fintype.card_coe] using hle

/-- Simultaneous right-half-plane phase alignment for a finite subset `s : Finset ι`.
For any `w : ι → ℂ` and `0 < M`, there exists a positive multiple `n` of `M` with
`n ≤ M * 4 ^ s.card` such that `0 ≤ ((w i) ^ n).re` for every `i ∈ s`. -/
theorem exists_nat_dvd_re_pow_nonneg {ι : Type*} (s : Finset ι)
    (w : ι → ℂ) {M : ℕ} (hM : 0 < M) :
    ∃ n : ℕ, 0 < n ∧ M ∣ n ∧ n ≤ M * 4 ^ s.card ∧
      ∀ i ∈ s, 0 ≤ ((w i) ^ n).re := by
  obtain ⟨n, hn_pos, hdvd, hle, hcos⟩ :=
    exists_nat_dvd_norm_pow_mul_cos_le_re_pow s w hM (Q := 4) (by norm_num)
  refine ⟨n, hn_pos, hdvd, ?_, fun i hi ↦ ?_⟩
  · exact_mod_cast hle
  · have hpi : 2 * Real.pi / (4 : ℝ) = Real.pi / 2 := by ring
    have h0 := hcos i hi
    rwa [hpi, Real.cos_pi_div_two, mul_zero] at h0

/-- Simultaneous right-half-plane phase alignment for a `[Fintype ι]` family `w : ι → ℂ`.
For any `0 < M`, there exists a positive multiple `n` of `M` with
`n ≤ M * 4 ^ Fintype.card ι` such that `0 ≤ ((w i) ^ n).re` for every `i : ι`. -/
theorem exists_nat_dvd_re_pow_nonneg_of_fintype {ι : Type*} [Fintype ι]
    (w : ι → ℂ) {M : ℕ} (hM : 0 < M) :
    ∃ n : ℕ, 0 < n ∧ M ∣ n ∧ n ≤ M * 4 ^ Fintype.card ι ∧
      ∀ i : ι, 0 ≤ ((w i) ^ n).re := by
  obtain ⟨n, hn_pos, hdvd, hle, hre⟩ := exists_nat_dvd_re_pow_nonneg Finset.univ w hM
  exact ⟨n, hn_pos, hdvd, by simpa using hle, fun i ↦ hre i (Finset.mem_univ i)⟩

/-! ### Monsky's complex power-sum lower bounds -/

/-- **Monsky's complex power-sum lower bound (quantitative weighted form).**
Let `s : Finset ι`, `c : ι → ℝ` with `0 ≤ c i` on `s`, `z : ι → ℂ`, `i₀ ∈ s`, and
`0 < M`. Then there exists a positive multiple `n` of `M` with `n ≤ M * 4 ^ s.card` such
that `c i₀ * ‖z i₀‖ ^ n ≤ ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖`. -/
theorem exists_nat_dvd_mul_norm_pow_le_norm_sum_pow {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hc : ∀ i ∈ s, 0 ≤ c i) {M : ℕ} (hM : 0 < M) :
    ∃ n : ℕ, 0 < n ∧ M ∣ n ∧ n ≤ M * 4 ^ s.card ∧
      c i₀ * ‖z i₀‖ ^ n ≤ ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖ := by
  by_cases hz₀ : z i₀ = 0
  · refine ⟨M, hM, dvd_refl M, Nat.le_mul_of_pos_right M (by positivity), ?_⟩
    rw [hz₀, norm_zero, zero_pow hM.ne', mul_zero]
    exact norm_nonneg _
  · let w : ι → ℂ := fun i ↦ z i / z i₀
    obtain ⟨n, hn_pos, hdvd, hn_le, hre⟩ := exists_nat_dvd_re_pow_nonneg s w hM
    refine ⟨n, hn_pos, hdvd, hn_le, ?_⟩
    have hwi₀ : w i₀ = 1 := div_self hz₀
    have hsum_re : c i₀ ≤ (∑ i ∈ s, (c i : ℂ) * (w i) ^ n).re := by
      rw [re_sum]
      simp only [re_ofReal_mul]
      calc c i₀ = c i₀ * ((w i₀) ^ n).re := by simp [hwi₀]
        _ ≤ ∑ i ∈ s, c i * ((w i) ^ n).re :=
          Finset.single_le_sum (fun i hi ↦ mul_nonneg (hc i hi) (hre i hi)) hi₀
    have hnorm_w : c i₀ ≤ ‖∑ i ∈ s, (c i : ℂ) * (w i) ^ n‖ :=
      hsum_re.trans (re_le_norm _)
    have hfactor : ∑ i ∈ s, (c i : ℂ) * (z i) ^ n =
        (z i₀) ^ n * ∑ i ∈ s, (c i : ℂ) * (w i) ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [w]
      rw [div_pow, mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero n hz₀)]
    calc c i₀ * ‖z i₀‖ ^ n
        ≤ ‖∑ i ∈ s, (c i : ℂ) * (w i) ^ n‖ * ‖z i₀‖ ^ n :=
          mul_le_mul_of_nonneg_right hnorm_w (pow_nonneg (norm_nonneg _) _)
      _ = ‖(z i₀) ^ n * ∑ i ∈ s, (c i : ℂ) * (w i) ^ n‖ := by
          rw [norm_mul, norm_pow, mul_comm]
      _ = ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖ := by rw [← hfactor]

/-- **Monsky's complex power-sum lower bound (weighted form).**
For any `s : Finset ι`, nonnegative weights `c : ι → ℝ` on `s`, `z : ι → ℂ`,
`i₀ ∈ s`, and threshold `M : ℕ`, there exists `n ≥ max M 1` such that
`c i₀ * ‖z i₀‖ ^ n ≤ ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖`. -/
theorem exists_nat_ge_mul_norm_pow_le_norm_sum_pow {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hc : ∀ i ∈ s, 0 ≤ c i) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ 1 ≤ n ∧
      c i₀ * ‖z i₀‖ ^ n ≤ ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖ := by
  have hM' : 0 < max M 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right M 1)
  obtain ⟨n, hn_pos, hdvd, -, hle⟩ :=
    exists_nat_dvd_mul_norm_pow_le_norm_sum_pow s c z hi₀ hc hM'
  have hge : max M 1 ≤ n := Nat.le_of_dvd hn_pos hdvd
  exact ⟨n, le_trans (le_max_left M 1) hge, le_trans (le_max_right M 1) hge, hle⟩

/-- **Monsky's complex power-sum lower bound (unweighted form).**
For any `s : Finset ι`, `z : ι → ℂ`, `i₀ ∈ s`, and `M : ℕ`, there exists `n ≥ max M 1`
such that `‖z i₀‖ ^ n ≤ ‖∑ i ∈ s, (z i) ^ n‖`. -/
theorem exists_nat_ge_norm_pow_le_norm_sum_pow {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ s) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ 1 ≤ n ∧ ‖z i₀‖ ^ n ≤ ‖∑ i ∈ s, (z i) ^ n‖ := by
  obtain ⟨n, hMn, hn1, hle⟩ :=
    exists_nat_ge_mul_norm_pow_le_norm_sum_pow s (fun _ ↦ 1) z hi₀ (fun _ _ ↦ zero_le_one) M
  exact ⟨n, hMn, hn1, by simpa using hle⟩

/-- Maximum-modulus form of Monsky's complex power-sum lower bound: for any nonempty
`s : Finset ι`, `z : ι → ℂ`, and `M : ℕ`, there exists `n ≥ max M 1` such that
`(s.sup' hs fun i ↦ ‖z i‖) ^ n ≤ ‖∑ i ∈ s, (z i) ^ n‖`. -/
theorem exists_nat_ge_sup'_norm_pow_le_norm_sum_pow {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (z : ι → ℂ) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ 1 ≤ n ∧
      (s.sup' hs fun i ↦ ‖z i‖) ^ n ≤ ‖∑ i ∈ s, (z i) ^ n‖ := by
  obtain ⟨i₀, hi₀, hsup⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ ‖z i‖)
  obtain ⟨n, hMn, hn1, hle⟩ := exists_nat_ge_norm_pow_le_norm_sum_pow s z hi₀ M
  exact ⟨n, hMn, hn1, by rwa [← hsup] at hle⟩

/-- Near-triangle-equality lower bound for complex power sums with nonnegative real weights.
For any `θ < 1` and `M : ℕ`, simultaneous phase alignment yields `n ≥ max M 1` such that
`θ * ∑ i ∈ s, c i * ‖z i‖ ^ n ≤ ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖`. -/
theorem exists_nat_ge_mul_sum_norm_pow_le_norm_sum_pow {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (z : ι → ℂ) (hc : ∀ i ∈ s, 0 ≤ c i)
    {θ : ℝ} (hθ : θ < 1) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ 1 ≤ n ∧
      θ * ∑ i ∈ s, c i * ‖z i‖ ^ n ≤ ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖ := by
  have hM' : 0 < max M 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right M 1)
  have hlim : Tendsto (fun Q : ℝ ↦ Real.cos (2 * Real.pi / Q)) atTop (nhds 1) := by
    simpa [Real.cos_zero, Function.comp_def] using
      (Real.continuous_cos.tendsto 0).comp
        (tendsto_const_nhds.div_atTop tendsto_id)
  have hev : ∀ᶠ Q : ℝ in atTop, 2 ≤ Q ∧ θ < Real.cos (2 * Real.pi / Q) :=
    (eventually_ge_atTop (2 : ℝ)).and (hlim.eventually (Ioi_mem_nhds hθ))
  obtain ⟨Q, hQ, hθQ⟩ := hev.exists
  obtain ⟨n, hn_pos, hdvd, -, hcos⟩ := exists_nat_dvd_norm_pow_mul_cos_le_re_pow s z hM' hQ
  have hge : max M 1 ≤ n := Nat.le_of_dvd hn_pos hdvd
  refine ⟨n, le_trans (le_max_left M 1) hge, le_trans (le_max_right M 1) hge, ?_⟩
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, c i * ‖z i‖ ^ n :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hc i hi) (pow_nonneg (norm_nonneg _) _)
  calc θ * ∑ i ∈ s, c i * ‖z i‖ ^ n
      ≤ Real.cos (2 * Real.pi / Q) * ∑ i ∈ s, c i * ‖z i‖ ^ n :=
        mul_le_mul_of_nonneg_right hθQ.le hsum_nonneg
    _ = ∑ i ∈ s, c i * (‖z i‖ ^ n * Real.cos (2 * Real.pi / Q)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ ≤ ∑ i ∈ s, c i * ((z i) ^ n).re :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hcos i hi) (hc i hi)
    _ = (∑ i ∈ s, (c i : ℂ) * (z i) ^ n).re := by
        rw [re_sum]
        simp only [re_ofReal_mul]
    _ ≤ ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖ := re_le_norm _

/-! ### Asymptotic frequency and exponential growth corollaries -/

/-- `Filter.atTop` frequency formulation of weighted Monsky's complex power-sum lower bound. -/
theorem frequently_mul_norm_pow_le_norm_sum_pow {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    ∃ᶠ n in atTop, c i₀ * ‖z i₀‖ ^ n ≤ ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖ :=
  frequently_atTop.mpr fun M ↦
    let ⟨n, hMn, _, hle⟩ := exists_nat_ge_mul_norm_pow_le_norm_sum_pow s c z hi₀ hc M
    ⟨n, hMn, hle⟩

/-- `Filter.atTop` frequency formulation of unweighted Monsky's complex power-sum lower bound. -/
theorem frequently_norm_pow_le_norm_sum_pow {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ s) :
    ∃ᶠ n in atTop, ‖z i₀‖ ^ n ≤ ‖∑ i ∈ s, (z i) ^ n‖ :=
  frequently_atTop.mpr fun M ↦
    let ⟨n, hMn, _, hle⟩ := exists_nat_ge_norm_pow_le_norm_sum_pow s z hi₀ M
    ⟨n, hMn, hle⟩

/-- `Filter.atTop` frequency formulation of the maximum-modulus Monsky power-sum lower bound.
-/
theorem frequently_sup'_norm_pow_le_norm_sum_pow {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (z : ι → ℂ) :
    ∃ᶠ n in atTop, (s.sup' hs fun i ↦ ‖z i‖) ^ n ≤ ‖∑ i ∈ s, (z i) ^ n‖ :=
  frequently_atTop.mpr fun M ↦
    let ⟨n, hMn, _, hle⟩ := exists_nat_ge_sup'_norm_pow_le_norm_sum_pow s hs z M
    ⟨n, hMn, hle⟩

/-- Exponential growth lower bound for complex power sums with nonnegative real weights: if
`i₀ ∈ s` has positive weight `0 < c i₀` and `0 ≤ r < ‖z i₀‖`, then for every constant
`C : ℝ`, the power sum exceeds `C * r ^ n` frequently as `n → ∞`. -/
theorem frequently_mul_pow_lt_norm_sum_pow {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hci₀ : 0 < c i₀) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : r < ‖z i₀‖) (C : ℝ) :
    ∃ᶠ n in atTop, C * r ^ n < ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖ := by
  have hev : ∀ᶠ n : ℕ in atTop, C * r ^ n < c i₀ * ‖z i₀‖ ^ n := by
    rcases hr₀.eq_or_lt with rfl | hr_pos
    · refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
      rw [zero_pow (Nat.one_le_iff_ne_zero.mp hn), mul_zero]
      exact mul_pos hci₀ (pow_pos hr n)
    · have hratio : 1 < ‖z i₀‖ / r := (one_lt_div hr_pos).mpr hr
      have htend := tendsto_pow_atTop_atTop_of_one_lt hratio
      refine (htend.eventually (eventually_gt_atTop (C / c i₀))).mono fun n hn ↦ ?_
      rw [div_pow, div_lt_div_iff₀ hci₀ (pow_pos hr_pos n)] at hn
      simpa [mul_comm, mul_left_comm, mul_assoc] using hn
  exact ((frequently_mul_norm_pow_le_norm_sum_pow s c z hi₀ hc).and_eventually hev).mono
    fun _ ⟨h₁, h₂⟩ ↦ h₂.trans_le h₁

/-- Existential form of `Complex.frequently_mul_pow_lt_norm_sum_pow`: under the same hypotheses,
there exists `n ≥ 1` with `C * r ^ n < ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖`. -/
theorem exists_nat_pos_mul_pow_lt_norm_sum_pow {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hci₀ : 0 < c i₀) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : r < ‖z i₀‖) (C : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ C * r ^ n < ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖ :=
  frequently_atTop.mp (frequently_mul_pow_lt_norm_sum_pow s c z hi₀ hc hci₀ hr₀ hr C) 1

/-- Non-`O(r ^ n)` theorem for complex power sums with nonnegative real weights: if `i₀ ∈ s`
carries positive weight `0 < c i₀` and `0 ≤ r < ‖z i₀‖`, then the power sum is not
`O(r ^ n)` as `n → ∞`. -/
theorem not_isBigO_sum_mul_pow {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hci₀ : 0 < c i₀) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : r < ‖z i₀‖) :
    ¬ ((fun n : ℕ ↦ ∑ i ∈ s, (c i : ℂ) * (z i) ^ n) =O[atTop]
        fun n : ℕ ↦ r ^ n) := by
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  have hC' : ∀ᶠ n : ℕ in atTop, ‖∑ i ∈ s, (c i : ℂ) * (z i) ^ n‖ ≤ C * r ^ n :=
    hC.mono fun n hn ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg hr₀] using hn
  obtain ⟨n, hlt, hle⟩ :=
    ((frequently_mul_pow_lt_norm_sum_pow s c z hi₀ hc hci₀ hr₀ hr C).and_eventually
      hC').exists
  exact hlt.not_ge hle

/-- Unweighted non-`O(r ^ n)` theorem: if `i₀ ∈ s` and `0 ≤ r < ‖z i₀‖`, then
`n ↦ ∑ i ∈ s, (z i) ^ n` is not `O(r ^ n)` as `n → ∞`. -/
theorem not_isBigO_sum_pow {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    {i₀ : ι} (hi₀ : i₀ ∈ s) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < ‖z i₀‖) :
    ¬ ((fun n : ℕ ↦ ∑ i ∈ s, (z i) ^ n) =O[atTop] fun n : ℕ ↦ r ^ n) := by
  simpa using
    not_isBigO_sum_mul_pow s (fun _ ↦ 1) z hi₀ (fun _ _ ↦ zero_le_one) zero_lt_one hr₀ hr

/-- Contrapositive modulus bound for weighted complex power sums: if `c ≥ 0` on `s`,
`0 ≤ r`, and `n ↦ ∑ i ∈ s, (c i : ℂ) * (z i) ^ n` is `O(r ^ n)` as `n → ∞`, then
`‖z i‖ ≤ r` for every `i ∈ s` with `0 < c i`. -/
theorem norm_le_of_isBigO_sum_mul_pow {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (z : ι → ℂ) (hc : ∀ i ∈ s, 0 ≤ c i) {r : ℝ} (hr₀ : 0 ≤ r)
    (hO : (fun n : ℕ ↦ ∑ i ∈ s, (c i : ℂ) * (z i) ^ n) =O[atTop] fun n : ℕ ↦ r ^ n)
    {i : ι} (hi : i ∈ s) (hci : 0 < c i) :
    ‖z i‖ ≤ r := by
  by_contra hlt
  exact not_isBigO_sum_mul_pow s c z hi hc hci hr₀ (not_le.mp hlt) hO

/-- Contrapositive modulus bound for unweighted complex power sums: if `0 ≤ r` and
`n ↦ ∑ i ∈ s, (z i) ^ n` is `O(r ^ n)` as `n → ∞`, then `‖z i‖ ≤ r` for
every `i ∈ s`. -/
theorem norm_le_of_isBigO_sum_pow {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) {r : ℝ} (hr₀ : 0 ≤ r)
    (hO : (fun n : ℕ ↦ ∑ i ∈ s, (z i) ^ n) =O[atTop] fun n : ℕ ↦ r ^ n)
    {i : ι} (hi : i ∈ s) :
    ‖z i‖ ≤ r :=
  norm_le_of_isBigO_sum_mul_pow s (fun _ ↦ 1) z (fun _ _ ↦ zero_le_one) hr₀
    (by simpa using hO) hi zero_lt_one

/-! ### Sharpness and non-vacuity witnesses -/

/-- Negative sharpness witness for the nonnegativity hypothesis on weights: with signed weights
`c = ![1, -1]` and `z = ![2, 2]`, we have `c 0 = 1 > 0` and `‖z 0‖ = 2`, yet the weighted
power sum vanishes identically for every `n : ℕ` (and in particular is `O(1 ^ n)`). -/
theorem sum_pow_witness_signed_weights_eq_zero :
    (∀ n : ℕ,
        ∑ i : Fin 2, ((![(1 : ℝ), -1] i : ℝ) : ℂ) * (![(2 : ℂ), 2] i) ^ n = 0) ∧
      ((fun n : ℕ ↦
          ∑ i : Fin 2, ((![(1 : ℝ), -1] i : ℝ) : ℂ) * (![(2 : ℂ), 2] i) ^ n)
        =O[atTop] fun n : ℕ ↦ (1 : ℝ) ^ n) := by
  have hzero : ∀ n : ℕ,
      ∑ i : Fin 2, ((![(1 : ℝ), -1] i : ℝ) : ℂ) * (![(2 : ℂ), 2] i) ^ n = 0 := by
    intro n
    simp [Fin.sum_univ_two]
  refine ⟨hzero, ?_⟩
  simp_rw [hzero]
  exact isBigO_zero _ _

/-- Boundary sharpness witness for the strict radius inequality `r < ‖z i₀‖`: for
`z = ![1, -1]`, `‖z 0‖ = 1`, yet at `r = 1` the power sum satisfies
`‖∑ i, (z i) ^ n‖ ≤ 2 * 1 ^ n` for all `n` and is therefore `O(1 ^ n)`. -/
theorem isBigO_sum_pow_at_max_norm_witness :
    (∀ n : ℕ, ‖∑ i : Fin 2, (![(1 : ℂ), -1] i) ^ n‖ ≤ 2 * (1 : ℝ) ^ n) ∧
      ((fun n : ℕ ↦ ∑ i : Fin 2, (![(1 : ℂ), -1] i) ^ n)
        =O[atTop] fun n : ℕ ↦ (1 : ℝ) ^ n) := by
  have hbound : ∀ n : ℕ,
      ‖∑ i : Fin 2, (![(1 : ℂ), -1] i) ^ n‖ ≤ 2 * (1 : ℝ) ^ n := by
    intro n
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
    calc ‖(1 : ℂ) + (-1 : ℂ) ^ n‖
        ≤ ‖(1 : ℂ)‖ + ‖(-1 : ℂ) ^ n‖ := norm_add_le _ _
      _ = 2 := by rw [norm_pow, norm_neg, norm_one, one_pow]; norm_num
  refine ⟨hbound, isBigO_iff.mpr ⟨2, Eventually.of_forall fun n ↦ ?_⟩⟩
  simpa using hbound n

/-- Positive witness for Monsky's power-sum lower bound: for `z = ![2, -2]`, at every even
exponent `n = 2 * k`, `‖∑ i, (z i) ^ (2 * k)‖ = 2 * 2 ^ (2 * k) ≥ 2 ^ (2 * k)`. -/
theorem norm_sum_pow_even_witness (k : ℕ) :
    ‖∑ i : Fin 2, (![(2 : ℂ), -2] i) ^ (2 * k)‖ = 2 * (2 : ℝ) ^ (2 * k) ∧
      (2 : ℝ) ^ (2 * k) ≤ ‖∑ i : Fin 2, (![(2 : ℂ), -2] i) ^ (2 * k)‖ := by
  have heq : ‖∑ i : Fin 2, (![(2 : ℂ), -2] i) ^ (2 * k)‖ = 2 * (2 : ℝ) ^ (2 * k) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [neg_pow, Even.neg_one_pow ⟨k, two_mul k⟩, one_mul, ← two_mul, norm_mul, norm_pow,
      norm_ofNat]
  exact ⟨heq, by rw [heq]; linarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (2 * k)]⟩

/-- Frequency-sharpness witness showing `∃ᶠ` cannot be upgraded to `∀ᶠ` in Monsky's lower
bound: for `z = ![2, -2]`, the power sum vanishes at every odd exponent `n = 2 * k + 1`. -/
theorem sum_pow_odd_witness_eq_zero (k : ℕ) :
    ∑ i : Fin 2, (![(2 : ℂ), -2] i) ^ (2 * k + 1) = 0 := by
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩]
  ring

end Complex
