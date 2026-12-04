module

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.Algebraic.Denominator

/-!
# Mahler's 1929 Transcendence Theorem for the Thue–Morse Power Series

This module formalizes Kurt Mahler's 1929 theorem that the Thue–Morse generating power series
$$T(z) = \sum_{n=0}^{\infty} t_n z^n = \prod_{j=0}^{\infty} \bigl(1 - z^{2^j}\bigr),
\qquad t_n = (-1)^{s_2(n)} \in \{-1, 1\},$$
is transcendental over $\mathbb{Q}$ at every nonzero algebraic point $\alpha \in \mathbb{C}$ with
$|\alpha| < 1$, together with its real counterpart on $(-1, 1)$ and the sharpness witness
$T(0) = 1 \in \mathbb{Q}$.

## Main declarations

- `Complex.thueMorseSeries`, `Complex.thueMorseSeries_def`, `Complex.thueMorseSeries_zero`,
  `Complex.summable_thueMorseSeries`: complex Thue–Morse series, value at `0`, and convergence on
  the open unit disk `‖z‖ < 1`.
- `Complex.prod_one_sub_pow_two_pow_eq_sum_thueMorseSign`: finite product identity
  `∏ j < K, (1 - z ^ (2 ^ j)) = ∑ n < 2 ^ K, t_n z ^ n` in any commutative ring.
- `Complex.tendsto_prod_one_sub_pow_two_pow`, `Complex.thueMorseSeries_eq_prod_mul`,
  `Complex.thueMorseSeries_func_eq`, `Complex.thueMorseSeries_ne_zero`: infinite-product limit,
  functional equations `T(z) = (∏ j < k, (1 - z ^ (2 ^ j))) * T(z ^ (2 ^ k))` and
  `T(z) = (1 - z) * T(z ^ 2)`, and nonvanishing on `‖z‖ < 1`.
- `Complex.tendsto_thueMorseSeries_one_left`, `Complex.tendsto_thueMorseSeries_rootOfUnity`,
  `Complex.not_exists_polynomial_thueMorseSeries`: radial limits `T(r ζ) → 0` at every `2 ^ k`-th
  root of unity `ζ` and transcendence of `T(z)` over `ℂ[z]`.
- `Complex.thueMorseSeries_transcendental`, `Complex.isAlgebraic_thueMorseSeries_zero`:
  Mahler's 1929 transcendence theorem `Transcendental ℚ (T α)` for nonzero algebraic `α` in the
  open unit disk and sharpness witness `IsAlgebraic ℚ (T 0)`.
- `Real.thueMorseSeries`, `Real.thueMorseSeries_def`, `Real.thueMorseSeries_zero`,
  `Real.summable_thueMorseSeries`, `Real.thueMorseSeries_ofReal`,
  `Real.thueMorseSeries_eq_prod_mul`, `Real.thueMorseSeries_func_eq`,
  `Real.thueMorseSeries_ne_zero`, `Real.tendsto_thueMorseSeries_one_left`,
  `Real.thueMorseSeries_transcendental`, `Real.isAlgebraic_thueMorseSeries_zero`,
  `Real.transcendental_thueMorseSeries_ratCast`, `Real.irrational_thueMorseSeries_ratCast`:
  real Thue–Morse power series and transcendence on `(-1, 1) \ {0}`.
-/

@[expose] public section

open Filter Finset Polynomial TauCeti
open scoped Topology

namespace Complex

/-! ### Definition, convergence, and functional equations -/

/-- The **Thue–Morse power series** `T(z) = ∑' n : ℕ, t_n z ^ n` on `ℂ`, where
`t_n = thueMorseSign n ∈ {-1, 1}` is the `±1`-valued Thue–Morse sequence. -/
noncomputable def thueMorseSeries (z : ℂ) : ℂ :=
  ∑' n : ℕ, (thueMorseSign n : ℂ) * z ^ n

/-- Explicit infinite-series definition of `Complex.thueMorseSeries`. -/
theorem thueMorseSeries_def (z : ℂ) :
    thueMorseSeries z = ∑' n : ℕ, (thueMorseSign n : ℂ) * z ^ n :=
  rfl

private lemma norm_thueMorseSign_cast_complex (n : ℕ) : ‖(thueMorseSign n : ℂ)‖ = 1 := by
  rw [Complex.norm_intCast, ← Int.cast_abs, abs_thueMorseSign, Int.cast_one]

private lemma summable_norm_thueMorseSeries {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(thueMorseSign n : ℂ) * z ^ n‖) := by
  refine (summable_geometric_of_lt_one (norm_nonneg z) hz).congr fun n ↦ ?_
  rw [norm_mul, norm_thueMorseSign_cast_complex, one_mul, norm_pow]

/-- The defining series of `Complex.thueMorseSeries z` is summable for every `z : ℂ` with
`‖z‖ < 1`. -/
theorem summable_thueMorseSeries {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ (thueMorseSign n : ℂ) * z ^ n) :=
  (summable_norm_thueMorseSeries hz).of_norm

/-- At `z = 0`, the Thue–Morse series evaluates to `1`. -/
@[simp, grind =]
theorem thueMorseSeries_zero : thueMorseSeries 0 = 1 := by
  rw [thueMorseSeries_def, tsum_eq_single 0]
  · simp [thueMorseSign_zero]
  · intro n hn; simp [pow_eq_zero_iff hn]

/-- **Finite product expansion for Thue–Morse signs**: in any commutative ring `R`,
`∏ j < K, (1 - z ^ (2 ^ j)) = ∑ n < 2 ^ K, (thueMorseSign n : R) * z ^ n`. -/
theorem prod_one_sub_pow_two_pow_eq_sum_thueMorseSign {R : Type*} [CommRing R] (z : R) (K : ℕ) :
    ∏ j ∈ Finset.range K, (1 - z ^ (2 ^ j)) =
      ∑ n ∈ Finset.range (2 ^ K), (thueMorseSign n : R) * z ^ n := by
  induction K with
  | zero => simp [thueMorseSign_zero]
  | succ K ih =>
    rw [Finset.prod_range_succ, ih, pow_succ', two_mul, Finset.sum_range_add]
    have hneg :
        ∑ r ∈ Finset.range (2 ^ K), (thueMorseSign (2 ^ K + r) : R) * z ^ (2 ^ K + r) =
          -∑ r ∈ Finset.range (2 ^ K), (thueMorseSign r : R) * z ^ r * z ^ (2 ^ K) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [thueMorseSign_two_pow_add (Finset.mem_range.mp hr), Int.cast_neg, pow_add]
      ring
    rw [hneg, ← Finset.sum_mul]
    ring

/-- On the open unit disk `‖z‖ < 1`, the partial products `∏ j < K, (1 - z ^ (2 ^ j))` converge
to `Complex.thueMorseSeries z`. -/
theorem tendsto_prod_one_sub_pow_two_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun K : ℕ ↦ ∏ j ∈ Finset.range K, (1 - z ^ (2 ^ j)))
      atTop (𝓝 (thueMorseSeries z)) := by
  have hsum := (summable_thueMorseSeries hz).hasSum.tendsto_sum_nat
  have hpow : Tendsto (fun K : ℕ ↦ (2 : ℕ) ^ K) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  exact (hsum.comp hpow).congr fun K ↦ (prod_one_sub_pow_two_pow_eq_sum_thueMorseSign z K).symm

/-- **Iterated functional equation**: for `‖z‖ < 1` and every `k : ℕ`,
`T(z) = (∏ j < k, (1 - z ^ (2 ^ j))) * T(z ^ (2 ^ k))`. -/
theorem thueMorseSeries_eq_prod_mul {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    thueMorseSeries z =
      (∏ j ∈ Finset.range k, (1 - z ^ (2 ^ j))) * thueMorseSeries (z ^ (2 ^ k)) := by
  have hzpow : ‖z ^ (2 ^ k)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (pow_ne_zero k two_ne_zero)
  have hlim1 := (tendsto_prod_one_sub_pow_two_pow hz).comp (tendsto_add_atTop_nat k)
  have hlim2 :
      Tendsto (fun K : ℕ ↦ (∏ j ∈ Finset.range k, (1 - z ^ (2 ^ j))) *
          ∏ j ∈ Finset.range K, (1 - (z ^ (2 ^ k)) ^ (2 ^ j)))
        atTop (𝓝 ((∏ j ∈ Finset.range k, (1 - z ^ (2 ^ j))) *
          thueMorseSeries (z ^ (2 ^ k)))) :=
    tendsto_const_nhds.mul (tendsto_prod_one_sub_pow_two_pow hzpow)
  have heq :
      (fun K : ℕ ↦ ∏ j ∈ Finset.range (K + k), (1 - z ^ (2 ^ j))) =
        (fun K : ℕ ↦ (∏ j ∈ Finset.range k, (1 - z ^ (2 ^ j))) *
          ∏ j ∈ Finset.range K, (1 - (z ^ (2 ^ k)) ^ (2 ^ j))) := by
    funext K
    rw [add_comm K k, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [pow_add, pow_mul]
  exact tendsto_nhds_unique (heq ▸ hlim1) hlim2

/-- **Mahler functional equation**: `T(z) = (1 - z) * T(z ^ 2)` for every `z : ℂ` with
`‖z‖ < 1`. -/
theorem thueMorseSeries_func_eq {z : ℂ} (hz : ‖z‖ < 1) :
    thueMorseSeries z = (1 - z) * thueMorseSeries (z ^ 2) := by
  simpa using thueMorseSeries_eq_prod_mul hz 1

private lemma thueMorseSeries_ne_zero_of_norm_lt {w : ℂ} (hw : ‖w‖ < 1 / 3) :
    thueMorseSeries w ≠ 0 := by
  have hw1 : ‖w‖ < 1 := hw.trans (by norm_num)
  have hsplit : thueMorseSeries w =
      1 + ∑' n : ℕ, (thueMorseSign (n + 1) : ℂ) * w ^ (n + 1) := by
    rw [thueMorseSeries_def, (summable_thueMorseSeries hw1).tsum_eq_zero_add]
    simp [thueMorseSign_zero]
  have hsumm : Summable (fun n : ℕ ↦ ‖(thueMorseSign (n + 1) : ℂ) * w ^ (n + 1)‖) := by
    simpa using (summable_nat_add_iff 1).mpr (summable_norm_thueMorseSeries hw1)
  have htail_norm : ‖∑' n : ℕ, (thueMorseSign (n + 1) : ℂ) * w ^ (n + 1)‖ < 1 / 2 := by
    have hterm (n : ℕ) : ‖(thueMorseSign (n + 1) : ℂ) * w ^ (n + 1)‖ = ‖w‖ * ‖w‖ ^ n := by
      rw [norm_mul, norm_thueMorseSign_cast_complex, one_mul, norm_pow, pow_succ']
    have hle : ∑' n : ℕ, ‖(thueMorseSign (n + 1) : ℂ) * w ^ (n + 1)‖ = ‖w‖ / (1 - ‖w‖) := by
      simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hw1, div_eq_mul_inv]
    refine (norm_tsum_le_tsum_norm hsumm).trans_lt ?_
    rw [hle, div_lt_iff₀ (sub_pos.mpr hw1)]
    linarith
  intro hz0
  rw [hz0] at hsplit
  have hneg : ∑' n : ℕ, (thueMorseSign (n + 1) : ℂ) * w ^ (n + 1) = -1 := by
    linear_combination -hsplit
  have hnorm1 : ‖∑' n : ℕ, (thueMorseSign (n + 1) : ℂ) * w ^ (n + 1)‖ = 1 := by
    rw [hneg, norm_neg, norm_one]
  linarith

/-- The Thue–Morse series `Complex.thueMorseSeries z` does not vanish anywhere on the open unit
disk `‖z‖ < 1`. -/
theorem thueMorseSeries_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : thueMorseSeries z ≠ 0 := by
  have hlim : Tendsto (fun k : ℕ ↦ ‖z‖ ^ (2 ^ k)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).exists
  rw [thueMorseSeries_eq_prod_mul hz k]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ hfac ↦ ?_)
    (thueMorseSeries_ne_zero_of_norm_lt (by rw [norm_pow]; exact hk))
  have hnorm : ‖z‖ ^ (2 ^ j) = 1 := by rw [← norm_pow, (sub_eq_zero.mp hfac).symm, norm_one]
  linarith [pow_lt_one₀ (norm_nonneg z) hz (pow_ne_zero j two_ne_zero)]

/-! ### Radial boundary limits and polynomial transcendence over `ℂ[z]` -/

private lemma norm_thueMorseSeries_ofReal_le_prod {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ‖thueMorseSeries (r : ℂ)‖ ≤ ∏ j ∈ Finset.range (m + 1), (1 - r ^ (2 ^ j)) := by
  have hz : ‖(r : ℂ)‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  refine le_of_tendsto (tendsto_prod_one_sub_pow_two_pow hz).norm ?_
  filter_upwards [eventually_ge_atTop (m + 1)] with K hK
  have hfac (j : ℕ) : 0 ≤ 1 - r ^ (2 ^ j) ∧ 1 - r ^ (2 ^ j) ≤ 1 :=
    ⟨sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le), sub_le_self 1 (pow_nonneg hr0 _)⟩
  have hnorm_prod :
      ‖∏ j ∈ Finset.range K, (1 - (r : ℂ) ^ (2 ^ j))‖ =
        ∏ j ∈ Finset.range K, (1 - r ^ (2 ^ j)) := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcast : 1 - (r : ℂ) ^ (2 ^ j) = ((1 - r ^ (2 ^ j) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfac j).1]
  rw [hnorm_prod]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [Finset.prod_range_add]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ ↦ (hfac j).1)
    (Finset.prod_le_one₀ (fun j _ ↦ (hfac _).1) (fun j _ ↦ (hfac _).2))

/-- As `r → 1⁻` along the real axis, `Complex.thueMorseSeries (r : ℂ) → 0`. -/
theorem tendsto_thueMorseSeries_one_left :
    Tendsto (fun r : ℝ ↦ thueMorseSeries (r : ℂ)) (𝓝[<] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpow_lim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨m, hm⟩ := (hpow_lim.eventually (gt_mem_nhds hε)).exists
  have hcont : Tendsto (fun r : ℝ ↦ r ^ (2 ^ m)) (𝓝[<] 1) (𝓝 1) := by
    have hc : Continuous (fun r : ℝ ↦ r ^ (2 ^ m)) := continuous_pow (2 ^ m)
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hge_half : ∀ᶠ (r : ℝ) in 𝓝[<] 1, (1 / 2 : ℝ) ≤ r ^ (2 ^ m) :=
    hcont.eventually (le_mem_nhds (by norm_num))
  have hnonneg : ∀ᶠ (r : ℝ) in 𝓝[<] 1, (0 : ℝ) ≤ r :=
    nhdsWithin_le_nhds (le_mem_nhds zero_lt_one)
  filter_upwards [hge_half, hnonneg, self_mem_nhdsWithin] with r hr_half hr0 hr1
  rw [dist_zero_right]
  refine (norm_thueMorseSeries_ofReal_le_prod hr0 hr1 m).trans_lt ?_
  calc ∏ j ∈ Finset.range (m + 1), (1 - r ^ (2 ^ j))
      ≤ ∏ _j ∈ Finset.range (m + 1), (1 / 2 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le)) ?_
        intro j hj
        have hj_le : 2 ^ j ≤ 2 ^ m :=
          Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        linarith [pow_le_pow_of_le_one hr0 hr1.le hj_le]
    _ = (1 / 2 : ℝ) ^ (m + 1) := by simp
    _ < ε := hm

/-- For every `2 ^ k`-th root of unity `ζ : ℂ`, `Complex.thueMorseSeries ((r : ℂ) * ζ) → 0` as
`r → 1⁻`. -/
theorem tendsto_thueMorseSeries_rootOfUnity {ζ : ℂ} {k : ℕ} (hζ : ζ ^ (2 ^ k) = 1) :
    Tendsto (fun r : ℝ ↦ thueMorseSeries ((r : ℂ) * ζ)) (𝓝[<] 1) (𝓝 0) := by
  have hζ_norm : ‖ζ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (pow_ne_zero k two_ne_zero)).mp
      (by rw [← norm_pow, hζ, norm_one])
  have hprod_lim :
      Tendsto (fun r : ℝ ↦ ∏ j ∈ Finset.range k, (1 - ((r : ℂ) * ζ) ^ (2 ^ j)))
        (𝓝[<] 1) (𝓝 (∏ j ∈ Finset.range k, (1 - ((1 : ℂ) * ζ) ^ (2 ^ j)))) :=
    tendsto_finsetProd _ fun j _ ↦ tendsto_const_nhds.sub
      (((Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
        tendsto_const_nhds).pow _)
  have hpow_within : Tendsto (fun r : ℝ ↦ r ^ (2 ^ k)) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun r : ℝ ↦ r ^ (2 ^ k)) := continuous_pow (2 ^ k)
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
        r hr0 hr1
      exact pow_lt_one₀ hr0.le hr1 (pow_ne_zero k two_ne_zero)
  have htail_lim :
      Tendsto (fun r : ℝ ↦ thueMorseSeries (((r : ℂ) * ζ) ^ (2 ^ k))) (𝓝[<] 1) (𝓝 0) :=
    (tendsto_thueMorseSeries_one_left.comp hpow_within).congr fun r ↦ by simp [mul_pow, hζ]
  have hmul_lim :
      Tendsto (fun r : ℝ ↦ (∏ j ∈ Finset.range k, (1 - ((r : ℂ) * ζ) ^ (2 ^ j))) *
          thueMorseSeries (((r : ℂ) * ζ) ^ (2 ^ k)))
        (𝓝[<] 1) (𝓝 0) := by
    simpa using hprod_lim.mul htail_lim
  refine hmul_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
    r hr0 hr1
  have hr_norm : ‖(r : ℂ) * ζ‖ < 1 := by
    rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hζ_norm, mul_one]
  exact (thueMorseSeries_eq_prod_mul hr_norm k).symm

private noncomputable def dyadicRootOfUnity (k : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / (2 ^ (k + 1) : ℕ) : ℝ) : ℂ) * Complex.I)

private lemma dyadicRootOfUnity_pow (k : ℕ) : dyadicRootOfUnity k ^ (2 ^ (k + 1)) = 1 := by
  dsimp only [dyadicRootOfUnity]
  rw [← Complex.exp_nat_mul]
  have hne : ((2 ^ (k + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have harg : ((2 ^ (k + 1) : ℕ) : ℂ) *
      (((2 * Real.pi / (2 ^ (k + 1) : ℕ) : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
    push_cast; field_simp [hne]
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma injective_dyadicRootOfUnity : Function.Injective dyadicRootOfUnity := by
  intro a b hab
  have hre : Real.cos (2 * Real.pi / (2 ^ (a + 1) : ℕ)) =
      Real.cos (2 * Real.pi / (2 ^ (b + 1) : ℕ)) := by
    dsimp only [dyadicRootOfUnity] at hab
    simpa only [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hab
  have hmem (m : ℕ) : 2 * Real.pi / (2 ^ (m + 1) : ℕ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    have h2 : (2 : ℝ) ≤ (2 ^ (m + 1) : ℕ) := by
      exact_mod_cast (by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 1 m))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hdiv := Real.strictAntiOn_cos.injOn (hmem a) (hmem b) hre
  have hpow : (2 ^ (a + 1) : ℝ) = (2 ^ (b + 1) : ℝ) := by
    have ha0 : (2 ^ (a + 1) : ℝ) ≠ 0 := by positivity
    have hb0 : (2 ^ (b + 1) : ℝ) ≠ 0 := by positivity
    field_simp [ha0, hb0] at hdiv
    exact_mod_cast hdiv.symm
  have hab1 := Nat.pow_right_injective (by norm_num)
    (by exact_mod_cast hpow : 2 ^ (a + 1) = 2 ^ (b + 1))
  omega

private lemma coeff_zero_eq_zero_of_poly_rel {p : ℕ} {P : Fin (p + 1) → Polynomial ℂ}
    (hP : ∀ z : ℂ, ‖z‖ < 1 →
      ∑ i : Fin (p + 1), (P i).eval z * thueMorseSeries z ^ (i : ℕ) = 0) :
    P 0 = 0 := by
  have hroot (k : ℕ) : (P 0).IsRoot (dyadicRootOfUnity k) := by
    let ζ : ℂ := dyadicRootOfUnity k
    have hζ_root : ζ ^ (2 ^ (k + 1)) = 1 := dyadicRootOfUnity_pow k
    have hζ_norm : ‖ζ‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ two_ne_zero)).mp
        (by rw [← norm_pow, hζ_root, norm_one])
    have hzero_ev : ∀ᶠ (r : ℝ) in 𝓝[<] 1,
        ∑ i : Fin (p + 1), (P i).eval ((r : ℂ) * ζ) *
          thueMorseSeries ((r : ℂ) * ζ) ^ (i : ℕ) = 0 := by
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
        r hr0 hr1
      have hr_norm : ‖(r : ℂ) * ζ‖ < 1 := by
        rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hζ_norm, mul_one]
      exact hP ((r : ℂ) * ζ) hr_norm
    have hc : Continuous (fun r : ℝ ↦ (r : ℂ) * ζ) := Complex.continuous_ofReal.mul continuous_const
    have hlim0 : Tendsto (fun r : ℝ ↦ (P 0).eval ((r : ℂ) * ζ)) (𝓝[<] 1) (𝓝 ((P 0).eval ζ)) := by
      simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
        (((P 0).continuous.comp hc).tendsto 1).mono_left nhdsWithin_le_nhds
    have hlim_tail :
        Tendsto (fun r : ℝ ↦ ∑ i : Fin p, (P i.succ).eval ((r : ℂ) * ζ) *
            thueMorseSeries ((r : ℂ) * ζ) ^ ((i : ℕ) + 1))
          (𝓝[<] 1) (𝓝 0) := by
      have hsum_lim := tendsto_finsetSum (Finset.univ : Finset (Fin p)) fun i _ ↦ by
        have hpoly : Tendsto (fun r : ℝ ↦ (P i.succ).eval ((r : ℂ) * ζ)) (𝓝[<] 1)
            (𝓝 ((P i.succ).eval ζ)) := by
          simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
            (((P i.succ).continuous.comp hc).tendsto 1).mono_left nhdsWithin_le_nhds
        exact hpoly.mul ((tendsto_thueMorseSeries_rootOfUnity hζ_root).pow ((i : ℕ) + 1))
      simpa using hsum_lim
    have hlim_sum :
        Tendsto (fun r : ℝ ↦ ∑ i : Fin (p + 1), (P i).eval ((r : ℂ) * ζ) *
            thueMorseSeries ((r : ℂ) * ζ) ^ (i : ℕ))
          (𝓝[<] 1) (𝓝 ((P 0).eval ζ)) := by
      have hsplit : (fun r : ℝ ↦ ∑ i : Fin (p + 1), (P i).eval ((r : ℂ) * ζ) *
            thueMorseSeries ((r : ℂ) * ζ) ^ (i : ℕ)) =
          (fun r : ℝ ↦ (P 0).eval ((r : ℂ) * ζ) +
            ∑ i : Fin p, (P i.succ).eval ((r : ℂ) * ζ) *
              thueMorseSeries ((r : ℂ) * ζ) ^ ((i : ℕ) + 1)) := by
        funext r; rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one]; rfl
      simpa [hsplit] using hlim0.add hlim_tail
    exact tendsto_nhds_unique hlim_sum (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h ↦ h.symm))
  by_contra hP0
  have hsub : Set.range dyadicRootOfUnity ⊆ ((P 0).roots.toFinset : Set ℂ) := by
    rintro _ ⟨k, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    exact hroot k
  exact (Set.infinite_range_of_injective injective_dyadicRootOfUnity)
    (((P 0).roots.toFinset.finite_toSet).subset hsub)

/-- **Transcendence of `T(z)` over `ℂ[z]`**: no nontrivial polynomial relation
`∑ i, P_i(z) T(z)^i = 0` with `P_i ∈ ℂ[X]` can hold identically on `{z : ℂ | ‖z‖ < 1}`. -/
theorem not_exists_polynomial_thueMorseSeries {p : ℕ} {P : Fin (p + 1) → Polynomial ℂ}
    (hP : ∀ z : ℂ, ‖z‖ < 1 →
      ∑ i : Fin (p + 1), (P i).eval z * thueMorseSeries z ^ (i : ℕ) = 0) :
    ∀ i, P i = 0 := by
  induction p with
  | zero =>
    intro i; rw [Fin.eq_zero i]; exact coeff_zero_eq_zero_of_poly_rel hP
  | succ p ih =>
    have hP0 : P 0 = 0 := coeff_zero_eq_zero_of_poly_rel hP
    have hP_succ : ∀ z : ℂ, ‖z‖ < 1 →
        ∑ i : Fin (p + 1), (P i.succ).eval z * thueMorseSeries z ^ (i : ℕ) = 0 := by
      intro z hz
      have h := hP z hz
      rw [Fin.sum_univ_succ, hP0, Polynomial.eval_zero, zero_mul, zero_add] at h
      have hfac :
          ∑ x : Fin (p + 1), (P x.succ).eval z * thueMorseSeries z ^ (x.succ : ℕ) =
            thueMorseSeries z *
              ∑ i : Fin (p + 1), (P i.succ).eval z * thueMorseSeries z ^ (i : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.val_succ, pow_succ']; ring
      exact (mul_eq_zero.mp (hfac ▸ h)).resolve_left (thueMorseSeries_ne_zero hz)
    have ih_res := ih hP_succ
    intro i
    cases i using Fin.cases with
    | zero => exact hP0
    | succ j => exact ih_res j

/-! ### Mahler's 1929 transcendence theorem -/

section MahlerProofHelpers

private noncomputable def thueMorsePowerSeries : PowerSeries ℤ :=
  PowerSeries.mk thueMorseSign

private lemma summable_norm_and_hasSum_mul_ps {φ ψ : PowerSeries ℤ} {z a b : ℂ}
    (hφ : Summable (fun n : ℕ ↦ ‖(φ.coeff n : ℂ) * z ^ n‖) ∧
      HasSum (fun n : ℕ ↦ (φ.coeff n : ℂ) * z ^ n) a)
    (hψ : Summable (fun n : ℕ ↦ ‖(ψ.coeff n : ℂ) * z ^ n‖) ∧
      HasSum (fun n : ℕ ↦ (ψ.coeff n : ℂ) * z ^ n) b) :
    Summable (fun n : ℕ ↦ ‖((φ * ψ).coeff n : ℂ) * z ^ n‖) ∧
      HasSum (fun n : ℕ ↦ ((φ * ψ).coeff n : ℂ) * z ^ n) (a * b) := by
  have hterm (n : ℕ) :
      ((φ * ψ).coeff n : ℂ) * z ^ n =
        ∑ kl ∈ Finset.antidiagonal n,
          ((φ.coeff kl.1 : ℂ) * z ^ kl.1) * ((ψ.coeff kl.2 : ℂ) * z ^ kl.2) := by
    rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Int.cast_mul, ← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  have hanti_norm := summable_norm_sum_mul_antidiagonal_of_summable_norm hφ.1 hψ.1
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖((φ * ψ).coeff n : ℂ) * z ^ n‖) :=
    hanti_norm.congr fun n ↦ by rw [hterm n]
  have htsum : (∑' n : ℕ, ((φ * ψ).coeff n : ℂ) * z ^ n) = a * b := by
    rw [tsum_congr hterm, ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hφ.1 hψ.1,
      hφ.2.tsum_eq, hψ.2.tsum_eq]
  exact ⟨hnorm_sum, htsum ▸ hnorm_sum.of_norm.hasSum⟩

private lemma summable_norm_and_hasSum_pow_thueMorsePowerSeries (i : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖((thueMorsePowerSeries ^ i).coeff n : ℂ) * z ^ n‖) ∧
      HasSum (fun n : ℕ ↦ ((thueMorsePowerSeries ^ i).coeff n : ℂ) * z ^ n)
        (thueMorseSeries z ^ i) := by
  induction i with
  | zero =>
    have hterm (n : ℕ) : ((thueMorsePowerSeries ^ 0).coeff n : ℂ) * z ^ n =
        if n = 0 then (1 : ℂ) else 0 := by
      rw [pow_zero, PowerSeries.coeff_one]; split_ifs with hn <;> simp_all
    have hnorm (n : ℕ) : ‖((thueMorsePowerSeries ^ 0).coeff n : ℂ) * z ^ n‖ =
        if n = 0 then (1 : ℝ) else 0 := by
      rw [hterm n]; split_ifs <;> simp
    exact ⟨((hasSum_ite_eq 0 (1 : ℝ)).summable).congr fun n ↦ (hnorm n).symm,
      (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ hterm n⟩
  | succ i ih =>
    rw [pow_succ, pow_succ]
    refine summable_norm_and_hasSum_mul_ps ih ?_
    have hcoeff (n : ℕ) : thueMorsePowerSeries.coeff n = thueMorseSign n := by
      simp [thueMorsePowerSeries]
    simp_rw [hcoeff]
    exact ⟨summable_norm_thueMorseSeries hz, (summable_thueMorseSeries hz).hasSum⟩

private lemma summable_norm_and_hasSum_poly_mul_pow {p : ℕ} (P : Fin (p + 1) → Polynomial ℤ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    let E : PowerSeries ℤ :=
      ∑ i : Fin (p + 1), (P i : PowerSeries ℤ) * thueMorsePowerSeries ^ (i : ℕ)
    Summable (fun n : ℕ ↦ ‖(E.coeff n : ℂ) * z ^ n‖) ∧
      HasSum (fun n : ℕ ↦ (E.coeff n : ℂ) * z ^ n)
        (∑ i : Fin (p + 1), Polynomial.aeval z (P i) * thueMorseSeries z ^ (i : ℕ)) := by
  intro E
  have hpoly (i : Fin (p + 1)) :
      Summable (fun n : ℕ ↦ ‖(((P i : PowerSeries ℤ)).coeff n : ℂ) * z ^ n‖) ∧
        HasSum (fun n : ℕ ↦ (((P i : PowerSeries ℤ)).coeff n : ℂ) * z ^ n)
          (Polynomial.aeval z (P i)) := by
    have hfin (n : ℕ) (hn : n ∉ Finset.range ((P i).natDegree + 1)) :
        ((P i : PowerSeries ℤ).coeff n : ℂ) * z ^ n = 0 := by
      rw [Finset.mem_range, not_lt] at hn
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn, Int.cast_zero,
        zero_mul]
    have hnorm_fin (n : ℕ) (hn : n ∉ Finset.range ((P i).natDegree + 1)) :
        ‖((P i : PowerSeries ℤ).coeff n : ℂ) * z ^ n‖ = 0 := by rw [hfin n hn, norm_zero]
    refine ⟨summable_of_ne_finset_zero hnorm_fin, ?_⟩
    have hsum :
        ∑ n ∈ Finset.range ((P i).natDegree + 1), ((P i : PowerSeries ℤ).coeff n : ℂ) * z ^ n =
          Polynomial.aeval z (P i) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      refine Finset.sum_congr rfl fun n _ ↦ by rw [Polynomial.coeff_coe, eq_intCast]
    exact hsum ▸ hasSum_sum_of_ne_finset_zero hfin
  have hterm (i : Fin (p + 1)) :=
    summable_norm_and_hasSum_mul_ps (hpoly i)
      (summable_norm_and_hasSum_pow_thueMorsePowerSeries (i : ℕ) hz)
  have hcoeff (n : ℕ) :
      (E.coeff n : ℂ) * z ^ n =
        ∑ i : Fin (p + 1),
          (((P i : PowerSeries ℤ) * thueMorsePowerSeries ^ (i : ℕ)).coeff n : ℂ) * z ^ n := by
    dsimp only [E]; rw [map_sum, Int.cast_sum, Finset.sum_mul]
  have hnorm : Summable (fun n : ℕ ↦ ‖(E.coeff n : ℂ) * z ^ n‖) := by
    have hsum_norm : Summable (fun n : ℕ ↦ ∑ i ∈ (Finset.univ : Finset (Fin (p + 1))),
        ‖(((P i : PowerSeries ℤ) * thueMorsePowerSeries ^ (i : ℕ)).coeff n : ℂ) * z ^ n‖) :=
      summable_sum fun i _ ↦ (hterm i).1
    refine hsum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [hcoeff n]; exact norm_sum_le _ _
  exact ⟨hnorm, (hasSum_sum fun i _ ↦ (hterm i).2).congr_fun fun n ↦ hcoeff n⟩

private lemma coeff_monomial_mul_ps (j : ℕ) (a : ℤ) (g : PowerSeries ℤ) (n : ℕ) :
    (PowerSeries.monomial j a * g).coeff n = if j ≤ n then a * g.coeff (n - j) else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l ↦ (PowerSeries.monomial j a).coeff k * g.coeff l)]
  simp_rw [PowerSeries.coeff_monomial]
  split_ifs with hjn
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj_mem; exact False.elim (hj_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)))
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hkj : k ≠ j := by omega
    simp [hkj]

private lemma exists_poly_vanishing_order (p : ℕ) :
    ∃ P : Fin (p + 1) → Polynomial ℤ,
      (∃ i, P i ≠ 0) ∧ (∀ i, (P i).natDegree ≤ p) ∧
      ∀ n < (p + 1) ^ 2 - 1,
        (∑ i : Fin (p + 1),
          (P i : PowerSeries ℤ) * thueMorsePowerSeries ^ (i : ℕ)).coeff n = 0 := by
  let L : (Fin (p + 1) × Fin (p + 1) → ℚ) →ₗ[ℚ] (Fin ((p + 1) ^ 2 - 1) → ℚ) :=
    { toFun := fun a n ↦ ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        a (i, j) * (if (j : ℕ) ≤ (n : ℕ) then
          (((thueMorsePowerSeries ^ (i : ℕ)).coeff ((n : ℕ) - (j : ℕ)) : ℤ) : ℚ) else 0)
      map_add' := fun a b ↦ by ext n; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by
        ext n; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hfin_lt : Module.finrank ℚ (Fin ((p + 1) ^ 2 - 1) → ℚ) <
      Module.finrank ℚ (Fin (p + 1) × Fin (p + 1) → ℚ) := by
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, ← sq]
    exact Nat.sub_lt (Nat.pow_pos (Nat.succ_pos p)) Nat.one_pos
  obtain ⟨a, ha_mem, ha_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hfin_lt)
  have ha_ker : L a = 0 := LinearMap.mem_ker.mp ha_mem
  let D : ℕ := ∏ q : Fin (p + 1) × Fin (p + 1), (a q).den
  have hD_pos : 0 < D := Finset.prod_pos fun q _ ↦ (a q).pos
  let c : Fin (p + 1) × Fin (p + 1) → ℤ := fun q ↦ (a q).num * (D / (a q).den : ℕ)
  have hc_cast (q : Fin (p + 1) × Fin (p + 1)) : (c q : ℚ) = (D : ℚ) * a q := by
    have hmul_den : (a q).den * (D / (a q).den) = D :=
      Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ q))
    dsimp only [c]
    rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num (a q), mul_assoc, ← Nat.cast_mul,
      hmul_den]
    ring
  have hc_ne : ∃ q, c q ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply ha_ne; ext q
    exact (mul_eq_zero.mp (by rw [← hc_cast q, hzero q, Int.cast_zero])).resolve_left
      (Nat.cast_ne_zero.mpr hD_pos.ne')
  let P : Fin (p + 1) → Polynomial ℤ := fun i ↦
    ∑ j : Fin (p + 1), Polynomial.C (c (i, j)) * Polynomial.X ^ (j : ℕ)
  have hps (i : Fin (p + 1)) :
      (P i : PowerSeries ℤ) = ∑ j : Fin (p + 1), PowerSeries.monomial (j : ℕ) (c (i, j)) := by
    dsimp only [P]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.X_pow_eq, ← PowerSeries.monomial_zero_eq_C,
      PowerSeries.monomial_mul_monomial, zero_add, mul_one]
  refine ⟨P, ?_, ?_, ?_⟩
  · obtain ⟨⟨i, j⟩, hij⟩ := hc_ne
    refine ⟨i, fun hPi ↦ hij ?_⟩
    have hc_eq : (P i).coeff (j : ℕ) = c (i, j) := by
      rw [← Polynomial.coeff_coe, hps i, map_sum]
      simp_rw [PowerSeries.coeff_monomial]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; have hne : (j : ℕ) ≠ (j' : ℕ) := fun h ↦ hj' (Fin.ext h).symm; simp [hne]
      · intro hj_mem; exact False.elim (hj_mem (Finset.mem_univ j))
    rw [← hc_eq, hPi, Polynomial.coeff_zero]
  · intro i
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.isLt)
  · intro n hn
    apply Int.cast_injective (α := ℚ)
    have heq :
        (((∑ i : Fin (p + 1), (P i : PowerSeries ℤ) *
            thueMorsePowerSeries ^ (i : ℕ)).coeff n : ℤ) : ℚ) =
          (D : ℚ) * L a ⟨n, hn⟩ := by
      simp only [hps, Finset.sum_mul, map_sum, coeff_monomial_mul_ps]
      push_cast; dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hjn
      · rw [hc_cast (i, j)]; ring
      · simp
    rw [heq, ha_ker]; simp

private lemma exists_nonzero_order_and_bound {p : ℕ} (P : Fin (p + 1) → Polynomial ℤ)
    (hP_ne : ∃ i, P i ≠ 0)
    (hP_van : ∀ n < (p + 1) ^ 2 - 1,
      (∑ i : Fin (p + 1), (P i : PowerSeries ℤ) * thueMorsePowerSeries ^ (i : ℕ)).coeff n = 0)
    {α : ℂ} (hα_ne : α ≠ 0) (hα_lt : ‖α‖ < 1) :
    ∃ (k₀ : ℕ) (C₀ : ℝ), 0 < C₀ ∧ ∀ k ≥ k₀,
      let w := α ^ (2 ^ k)
      let E := ∑ i : Fin (p + 1), Polynomial.aeval w (P i) * thueMorseSeries w ^ (i : ℕ)
      E ≠ 0 ∧ ‖E‖ ≤ C₀ * (‖α‖ ^ ((p + 1) ^ 2 - 1)) ^ (2 ^ k) := by
  classical
  let E_ps : PowerSeries ℤ :=
    ∑ i : Fin (p + 1), (P i : PowerSeries ℤ) * thueMorsePowerSeries ^ (i : ℕ)
  have hE_ne : ∃ n : ℕ, E_ps.coeff n ≠ 0 := by
    by_contra hall; push Not at hall
    have hpoly_zero : ∀ z : ℂ, ‖z‖ < 1 →
        ∑ i : Fin (p + 1), ((P i).map (Int.castRingHom ℂ)).eval z *
          thueMorseSeries z ^ (i : ℕ) = 0 := by
      intro z hz
      have hhas := (summable_norm_and_hasSum_poly_mul_pow P hz).2
      have hzero : HasSum (fun n : ℕ ↦ (E_ps.coeff n : ℂ) * z ^ n) 0 := by
        convert hasSum_zero with n; simp [hall n]
      have heval_eq :
          ∑ i : Fin (p + 1), ((P i).map (Int.castRingHom ℂ)).eval z *
              thueMorseSeries z ^ (i : ℕ) =
            ∑ i : Fin (p + 1), Polynomial.aeval z (P i) * thueMorseSeries z ^ (i : ℕ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
      exact heval_eq ▸ hhas.unique hzero
    obtain ⟨i, hi⟩ := hP_ne
    exact hi ((Polynomial.map_eq_zero_iff (RingHom.injective_int _)).mp
      (not_exists_polynomial_thueMorseSeries hpoly_zero i))
  let m : ℕ := Nat.find hE_ne
  have hm_ne : E_ps.coeff m ≠ 0 := Nat.find_spec hE_ne
  have hm_lt (n : ℕ) (hn : n < m) : E_ps.coeff n = 0 := by
    by_contra h; exact Nat.find_min hE_ne hn h
  have hm_ge : (p + 1) ^ 2 - 1 ≤ m := by
    by_contra hlt; exact hm_ne (hP_van m (Nat.lt_of_not_ge hlt))
  have hhalf_summ := (summable_norm_and_hasSum_poly_mul_pow P (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)).1
  change Summable (fun n : ℕ ↦ ‖(E_ps.coeff n : ℂ) * ((1 / 2 : ℂ)) ^ n‖) at hhalf_summ
  have htail_summ :
      Summable (fun r : ℕ ↦ ‖(E_ps.coeff (m + 1 + r) : ℂ)‖ * (1 / 2 : ℝ) ^ r) := by
    have hshift :
        Summable (fun r : ℕ ↦ ‖(E_ps.coeff (m + 1 + r) : ℂ) * ((1 / 2 : ℂ)) ^ (m + 1 + r)‖) := by
      simpa [add_comm, add_assoc] using (summable_nat_add_iff (m + 1)).mpr hhalf_summ
    refine (hshift.mul_left ((2 : ℝ) ^ (m + 1))).congr fun r ↦ ?_
    have hpow : ‖(1 / 2 : ℂ) ^ (m + 1 + r)‖ = (1 / 2 : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ r := by
      rw [norm_pow, pow_add]; norm_num
    rw [norm_mul, hpow, ← mul_assoc ((2 : ℝ) ^ (m + 1)),
      mul_comm ((2 : ℝ) ^ (m + 1)) ‖(E_ps.coeff (m + 1 + r) : ℂ)‖, mul_assoc,
      ← mul_assoc ((2 : ℝ) ^ (m + 1)), ← mul_pow]
    norm_num
  set M₁ : ℝ := ∑' r : ℕ, ‖(E_ps.coeff (m + 1 + r) : ℂ)‖ * (1 / 2 : ℝ) ^ r
  have hlim_w : Tendsto (fun k : ℕ ↦ ‖α ^ (2 ^ k)‖) atTop (𝓝 0) := by
    simp_rw [norm_pow]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα_lt).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hlim_M : Tendsto (fun k : ℕ ↦ ‖α ^ (2 ^ k)‖ * M₁) atTop (𝓝 0) := by
    simpa using hlim_w.mul_const M₁
  obtain ⟨k₀, hk₀⟩ :=
    ((hlim_w.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (hlim_M.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists_forall_of_atTop
  refine ⟨k₀, ‖(E_ps.coeff m : ℂ)‖ + 1, by positivity, fun k hk ↦ ?_⟩
  obtain ⟨hw_half, hwM_half⟩ := hk₀ k hk
  let w : ℂ := α ^ (2 ^ k)
  let E : ℂ := ∑ i : Fin (p + 1), Polynomial.aeval w (P i) * thueMorseSeries w ^ (i : ℕ)
  have hw_lt : ‖w‖ < 1 := hw_half.trans_lt (by norm_num)
  have hE_has := (summable_norm_and_hasSum_poly_mul_pow P hw_lt).2
  change HasSum (fun n ↦ (E_ps.coeff n : ℂ) * w ^ n) E at hE_has
  have hE_shift : HasSum (fun r : ℕ ↦ (E_ps.coeff (m + r) : ℂ) * w ^ (m + r)) E := by
    have h0 : ∑ n ∈ Finset.range m, (E_ps.coeff n : ℂ) * w ^ n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by simp [hm_lt n (Finset.mem_range.mp hn)]
    simpa [add_comm, h0] using (hasSum_nat_add_iff' m).mpr hE_has
  have hE_split : E = w ^ m * ((E_ps.coeff m : ℂ) +
      w * ∑' r : ℕ, (E_ps.coeff (m + 1 + r) : ℂ) * w ^ r) := by
    have hstep := hE_shift.summable.tsum_eq_zero_add
    rw [hE_shift.tsum_eq] at hstep
    have htsum_tail :
        (∑' r : ℕ, (E_ps.coeff (m + (r + 1)) : ℂ) * w ^ (m + (r + 1))) =
          w ^ m * (w * ∑' r : ℕ, (E_ps.coeff (m + 1 + r) : ℂ) * w ^ r) := by
      have hterm (r : ℕ) : (E_ps.coeff (m + (r + 1)) : ℂ) * w ^ (m + (r + 1)) =
          w ^ m * (w * ((E_ps.coeff (m + 1 + r) : ℂ) * w ^ r)) := by
        rw [add_assoc m 1 r, add_comm 1 r, pow_add, pow_add, pow_one]; ring
      simp_rw [hterm, tsum_mul_left]
    rw [hstep, add_zero, htsum_tail]; ring
  have htail_summ_w : Summable (fun r : ℕ ↦ ‖(E_ps.coeff (m + 1 + r) : ℂ) * w ^ r‖) := by
    refine htail_summ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_half r) (norm_nonneg _)
  have htail_le : ‖∑' r : ℕ, (E_ps.coeff (m + 1 + r) : ℂ) * w ^ r‖ ≤ M₁ :=
    (norm_tsum_le_tsum_norm htail_summ_w).trans (htail_summ_w.tsum_le_tsum (fun r ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_half r) (norm_nonneg _))
      htail_summ)
  have hrem_norm : ‖w * ∑' r : ℕ, (E_ps.coeff (m + 1 + r) : ℂ) * w ^ r‖ ≤ 1 / 2 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left htail_le (norm_nonneg w)).trans hwM_half
  have hm_norm_ge : (1 : ℝ) ≤ ‖(E_ps.coeff m : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hm_ne
  have hbracket_ne :
      (E_ps.coeff m : ℂ) + w * ∑' r : ℕ, (E_ps.coeff (m + 1 + r) : ℂ) * w ^ r ≠ 0 := by
    intro h0
    have hnorm_eq : ‖(E_ps.coeff m : ℂ)‖ =
        ‖w * ∑' r : ℕ, (E_ps.coeff (m + 1 + r) : ℂ) * w ^ r‖ := by
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
    linarith
  change E ≠ 0 ∧ ‖E‖ ≤ (‖(E_ps.coeff m : ℂ)‖ + 1) * (‖α‖ ^ ((p + 1) ^ 2 - 1)) ^ (2 ^ k)
  refine ⟨?_, ?_⟩
  · rw [hE_split]; exact mul_ne_zero (pow_ne_zero m (pow_ne_zero _ hα_ne)) hbracket_ne
  · rw [hE_split, norm_mul, norm_pow]
    have hpow_le : ‖w‖ ^ m ≤ (‖α‖ ^ ((p + 1) ^ 2 - 1)) ^ (2 ^ k) := by
      have h1 : ‖w‖ ^ m ≤ ‖w‖ ^ ((p + 1) ^ 2 - 1) :=
        pow_le_pow_of_le_one (norm_nonneg w) hw_lt.le hm_ge
      calc ‖w‖ ^ m ≤ ‖w‖ ^ ((p + 1) ^ 2 - 1) := h1
        _ = (‖α‖ ^ (2 ^ k)) ^ ((p + 1) ^ 2 - 1) := by rw [norm_pow]
        _ = (‖α‖ ^ ((p + 1) ^ 2 - 1)) ^ (2 ^ k) := by rw [← pow_mul, mul_comm, pow_mul]
    rw [mul_comm]
    exact mul_le_mul ((norm_add_le _ _).trans (by linarith)) hpow_le
      (pow_nonneg (norm_nonneg w) m) (by positivity)

private lemma exists_nat_denom_of_isAlgebraic {K : Type*} [Field K] [Algebra ℚ K] {x : K}
    (hx : IsAlgebraic ℚ x) : ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : K) * x) :=
  ⟨Algebra.natDenominator x,
    Nat.pos_of_ne_zero (Algebra.natDenominator_ne_zero_of_isAlgebraic_rat hx),
    by simpa [nsmul_eq_mul] using Algebra.isIntegral_natDenominator_smul x⟩

private lemma isIntegral_mahlerGamma {K : Type*} [Field K] {α β : K}
    {Dα Dβ : ℕ} (hα : IsIntegral ℤ ((Dα : K) * α)) (hβ : IsIntegral ℤ ((Dβ : K) * β))
    {p : ℕ} (P : Fin (p + 1) → Polynomial ℤ) (hP_deg : ∀ i, (P i).natDegree ≤ p) (k : ℕ) :
    IsIntegral ℤ (((Dβ : K) ^ p * (Dα : K) ^ (2 * p * 2 ^ k)) *
      ∑ i : Fin (p + 1), (Polynomial.aeval (α ^ (2 ^ k)) (P i)) *
        (∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))) ^ (p - (i : ℕ)) * β ^ (i : ℕ)) := by
  let Q : K := ∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))
  have hQ_int : IsIntegral ℤ ((Dα : K) ^ (2 ^ k) * Q) := by
    have hsum_pow : ∑ j ∈ Finset.range k, 2 ^ j = 2 ^ k - 1 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ']
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        omega
    have hD_pow : (Dα : K) ^ (2 ^ k) =
        (Dα : K) * ∏ j ∈ Finset.range k, (Dα : K) ^ (2 ^ j) := by
      have h2k : 2 ^ k = 1 + ∑ j ∈ Finset.range k, 2 ^ j := by
        rw [hsum_pow]; have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num); omega
      rw [h2k, pow_add, pow_one, ← Finset.prod_pow_eq_pow_sum]
    have hprod :
        (Dα : K) ^ (2 ^ k) * Q =
          (Dα : K) * ∏ j ∈ Finset.range k, ((Dα : K) ^ (2 ^ j) - ((Dα : K) * α) ^ (2 ^ j)) := by
      rw [hD_pow, mul_assoc]; congr 1
      dsimp only [Q]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ by rw [mul_sub, mul_one, mul_pow]
    rw [hprod]
    exact (isIntegral_natCast Dα).mul (IsIntegral.prod _ fun j _ ↦
      ((isIntegral_natCast Dα).pow (2 ^ j)).sub (hα.pow (2 ^ j)))
  have heq :
      ((Dβ : K) ^ p * (Dα : K) ^ (2 * p * 2 ^ k)) *
        ∑ i : Fin (p + 1), (Polynomial.aeval (α ^ (2 ^ k)) (P i)) *
          Q ^ (p - (i : ℕ)) * β ^ (i : ℕ) =
        ∑ i : Fin (p + 1),
          ((Dα : K) ^ (p * 2 ^ k) * Polynomial.aeval (α ^ (2 ^ k)) (P i)) *
            ((Dα : K) ^ (2 ^ k) * Q) ^ (p - (i : ℕ)) *
            ((Dα : K) ^ (2 ^ k)) ^ (i : ℕ) *
            ((Dβ : K) ^ (p - (i : ℕ)) * ((Dβ : K) * β) ^ (i : ℕ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hadd : p - (i : ℕ) + (i : ℕ) = p := Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.isLt)
    have hpow1 : (Dα : K) ^ (p * 2 ^ k) * ((Dα : K) ^ (2 ^ k)) ^ (p - (i : ℕ)) *
        ((Dα : K) ^ (2 ^ k)) ^ (i : ℕ) = (Dα : K) ^ (2 * p * 2 ^ k) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      zify [Nat.lt_succ_iff.mp i.isLt]
      ring
    have hpow2 : (Dβ : K) ^ (p - (i : ℕ)) * (Dβ : K) ^ (i : ℕ) = (Dβ : K) ^ p := by
      rw [← pow_add, hadd]
    rw [mul_pow ((Dα : K) ^ (2 ^ k)) Q, mul_pow (Dβ : K) β]
    calc ((Dβ : K) ^ p * (Dα : K) ^ (2 * p * 2 ^ k)) *
          (Polynomial.aeval (α ^ (2 ^ k)) (P i) * Q ^ (p - (i : ℕ)) * β ^ (i : ℕ))
        = (Dβ : K) ^ p * ((Dα : K) ^ (2 * p * 2 ^ k) *
            (Polynomial.aeval (α ^ (2 ^ k)) (P i) * Q ^ (p - (i : ℕ)) * β ^ (i : ℕ))) := by ring
      _ = ((Dβ : K) ^ (p - (i : ℕ)) * (Dβ : K) ^ (i : ℕ)) *
            (((Dα : K) ^ (p * 2 ^ k) * ((Dα : K) ^ (2 ^ k)) ^ (p - (i : ℕ)) *
              ((Dα : K) ^ (2 ^ k)) ^ (i : ℕ)) *
              (Polynomial.aeval (α ^ (2 ^ k)) (P i) * Q ^ (p - (i : ℕ)) * β ^ (i : ℕ))) := by
          rw [hpow1, hpow2]
      _ = ((Dα : K) ^ (p * 2 ^ k) * Polynomial.aeval (α ^ (2 ^ k)) (P i)) *
            (((Dα : K) ^ (2 ^ k)) ^ (p - (i : ℕ)) * Q ^ (p - (i : ℕ))) *
            ((Dα : K) ^ (2 ^ k)) ^ (i : ℕ) *
            ((Dβ : K) ^ (p - (i : ℕ)) * ((Dβ : K) ^ (i : ℕ) * β ^ (i : ℕ))) := by ring
  rw [heq]
  refine IsIntegral.sum _ fun i _ ↦ ?_
  have hP_int : IsIntegral ℤ ((Dα : K) ^ (p * 2 ^ k) * Polynomial.aeval (α ^ (2 ^ k)) (P i)) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine IsIntegral.sum _ fun l _ ↦ ?_
    by_cases hlp : l ≤ p
    · have hexp : p * 2 ^ k = (p - l) * 2 ^ k + l * 2 ^ k := by
        rw [← add_mul, Nat.sub_add_cancel hlp]
      have hterm :
          (Dα : K) ^ (p * 2 ^ k) * (algebraMap ℤ K ((P i).coeff l) * (α ^ (2 ^ k)) ^ l) =
            ((P i).coeff l : K) * (Dα : K) ^ ((p - l) * 2 ^ k) *
              ((Dα : K) * α) ^ (l * 2 ^ k) := by
        rw [hexp, pow_add, ← pow_mul, mul_comm (2 ^ k) l, eq_intCast, mul_pow]; ring
      rw [hterm]
      exact ((isIntegral_intCast ((P i).coeff l)).mul ((isIntegral_natCast Dα).pow _)).mul
        (hα.pow _)
    · have hcoeff0 : (P i).coeff l = 0 := by
        by_contra hc0; exact hlp ((Polynomial.le_natDegree_of_ne_zero hc0).trans (hP_deg i))
      simp [hcoeff0, isIntegral_zero]
  exact (((hP_int.mul (hQ_int.pow _)).mul (((isIntegral_natCast Dα).pow _).pow _)).mul
    (((isIntegral_natCast Dβ).pow _).mul (hβ.pow _)))

private lemma norm_mahlerGamma_sigma_le {K : Type*} [Field K] [Algebra ℚ K]
    (α β : K) (Dα Dβ : ℕ) {p : ℕ} (P : Fin (p + 1) → Polynomial ℤ)
    (hP_deg : ∀ i, (P i).natDegree ≤ p)
    {Mα Mβ : ℝ} (hMα1 : 1 ≤ Mα) (hMβ1 : 1 ≤ Mβ)
    (σ : K →ₐ[ℚ] ℂ) (hσα : ‖σ α‖ ≤ Mα) (hσβ : ‖σ β‖ ≤ Mβ) (k : ℕ) :
    let γ : K := ((Dβ : K) ^ p * (Dα : K) ^ (2 * p * 2 ^ k)) *
      ∑ i : Fin (p + 1), (Polynomial.aeval (α ^ (2 ^ k)) (P i)) *
        (∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))) ^ (p - (i : ℕ)) * β ^ (i : ℕ)
    let AP : ℝ := 1 + ∑ i : Fin (p + 1), ∑ l ∈ Finset.range (p + 1), ‖((P i).coeff l : ℂ)‖
    let B : ℝ := (Dα : ℝ) ^ 2 * 2 * Mα ^ 2
    ‖σ γ‖ ≤ ((p + 1 : ℝ) * AP * ((Dβ : ℝ) * Mβ) ^ p) * (B ^ p) ^ (2 ^ k) := by
  intro γ AP B
  have hmap :
      σ γ = ((Dβ : ℂ) ^ p * (Dα : ℂ) ^ (2 * p * 2 ^ k)) *
        ∑ i : Fin (p + 1), (Polynomial.aeval ((σ α) ^ (2 ^ k)) (P i)) *
          (∏ j ∈ Finset.range k, (1 - (σ α) ^ (2 ^ j))) ^ (p - (i : ℕ)) *
          (σ β) ^ (i : ℕ) := by
    dsimp only [γ]
    simp only [map_mul, map_pow, map_natCast, map_sum, map_prod, map_sub, map_one]
    congr 2; ext i; congr 2
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by simp [eq_intCast, map_mul, map_pow, map_intCast]
  have hQ_le : ‖∏ j ∈ Finset.range k, (1 - (σ α) ^ (2 ^ j))‖ ≤ (2 * Mα) ^ (2 ^ k) := by
    rw [norm_prod]
    calc ∏ j ∈ Finset.range k, ‖1 - (σ α) ^ (2 ^ j)‖
        ≤ ∏ j ∈ Finset.range k, (2 * Mα ^ (2 ^ j)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
          have h1 : (1 : ℝ) ≤ Mα ^ (2 ^ j) := one_le_pow₀ hMα1
          have h2 : ‖σ α‖ ^ (2 ^ j) ≤ Mα ^ (2 ^ j) := pow_le_pow_left₀ (norm_nonneg _) hσα _
          calc ‖1 - (σ α) ^ (2 ^ j)‖ ≤ ‖(1 : ℂ)‖ + ‖(σ α) ^ (2 ^ j)‖ := norm_sub_le _ _
            _ = 1 + ‖σ α‖ ^ (2 ^ j) := by rw [norm_one, norm_pow]
            _ ≤ 2 * Mα ^ (2 ^ j) := by linarith
      _ = 2 ^ k * Mα ^ (∑ j ∈ Finset.range k, 2 ^ j) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
            Finset.prod_pow_eq_pow_sum]
      _ ≤ 2 ^ (2 ^ k) * Mα ^ (2 ^ k) := by
          have hsum_le : ∑ j ∈ Finset.range k, 2 ^ j ≤ 2 ^ k := by
            clear * -; induction k with
            | zero => simp
            | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) Nat.lt_two_pow_self.le)
            (pow_le_pow_right₀ hMα1 hsum_le) (by positivity) (by positivity)
      _ = (2 * Mα) ^ (2 ^ k) := (mul_pow 2 Mα (2 ^ k)).symm
  have hP_le (i : Fin (p + 1)) :
      ‖Polynomial.aeval ((σ α) ^ (2 ^ k)) (P i)‖ ≤ AP * Mα ^ (p * 2 ^ k) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    have hsub : Finset.range ((P i).natDegree + 1) ⊆ Finset.range (p + 1) :=
      Finset.range_mono (Nat.add_le_add_right (hP_deg i) 1)
    calc ‖∑ l ∈ Finset.range ((P i).natDegree + 1),
            algebraMap ℤ ℂ ((P i).coeff l) * ((σ α) ^ (2 ^ k)) ^ l‖
        ≤ ∑ l ∈ Finset.range ((P i).natDegree + 1), ‖((P i).coeff l : ℂ)‖ * Mα ^ (p * 2 ^ k) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
          have hl_le : l ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hsub hl))
          rw [eq_intCast, norm_mul, norm_pow, norm_pow, ← pow_mul, mul_comm (2 ^ k) l]
          exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hσα _).trans
            (pow_le_pow_right₀ hMα1 (Nat.mul_le_mul_right (2 ^ k) hl_le))) (norm_nonneg _)
      _ ≤ (∑ l ∈ Finset.range (p + 1), ‖((P i).coeff l : ℂ)‖) * Mα ^ (p * 2 ^ k) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ AP * Mα ^ (p * 2 ^ k) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hi_le := Finset.single_le_sum
            (f := fun i' : Fin (p + 1) ↦ ∑ l ∈ Finset.range (p + 1), ‖((P i').coeff l : ℂ)‖)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
          dsimp only [AP]; linarith
  have hsum_le :
      ‖∑ i : Fin (p + 1), Polynomial.aeval ((σ α) ^ (2 ^ k)) (P i) *
          (∏ j ∈ Finset.range k, (1 - (σ α) ^ (2 ^ j))) ^ (p - (i : ℕ)) * (σ β) ^ (i : ℕ)‖ ≤
        (p + 1 : ℝ) * (AP * Mβ ^ p * (2 * Mα ^ 2) ^ (p * 2 ^ k)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin (p + 1),
            ‖Polynomial.aeval ((σ α) ^ (2 ^ k)) (P i) *
              (∏ j ∈ Finset.range k, (1 - (σ α) ^ (2 ^ j))) ^ (p - (i : ℕ)) *
              (σ β) ^ (i : ℕ)‖
        ≤ ∑ _i : Fin (p + 1), (AP * Mβ ^ p * (2 * Mα ^ 2) ^ (p * 2 ^ k)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : 1 ≤ (2 * Mα) ^ (2 ^ k) := one_le_pow₀ (by linarith)
          have hQ_pow :
              ‖∏ j ∈ Finset.range k, (1 - (σ α) ^ (2 ^ j))‖ ^ (p - (i : ℕ)) ≤
                (2 * Mα) ^ (p * 2 ^ k) := by
            calc ‖∏ j ∈ Finset.range k, (1 - (σ α) ^ (2 ^ j))‖ ^ (p - (i : ℕ))
                ≤ ((2 * Mα) ^ (2 ^ k)) ^ (p - (i : ℕ)) :=
                  pow_le_pow_left₀ (norm_nonneg _) hQ_le _
              _ ≤ ((2 * Mα) ^ (2 ^ k)) ^ p := pow_le_pow_right₀ h1 (Nat.sub_le p i)
              _ = (2 * Mα) ^ (p * 2 ^ k) := by rw [← pow_mul, mul_comm (2 ^ k) p]
          have hβ_pow : ‖σ β‖ ^ (i : ℕ) ≤ Mβ ^ p :=
            (pow_le_pow_left₀ (norm_nonneg _) hσβ _).trans
              (pow_le_pow_right₀ hMβ1 (Nat.lt_succ_iff.mp i.isLt))
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
          calc ‖Polynomial.aeval ((σ α) ^ (2 ^ k)) (P i)‖ *
                ‖∏ j ∈ Finset.range k, (1 - (σ α) ^ (2 ^ j))‖ ^ (p - (i : ℕ)) *
                ‖σ β‖ ^ (i : ℕ)
              ≤ (AP * Mα ^ (p * 2 ^ k)) * (2 * Mα) ^ (p * 2 ^ k) * Mβ ^ p :=
                mul_le_mul (mul_le_mul (hP_le i) hQ_pow (by positivity) (by positivity))
                  hβ_pow (by positivity) (by positivity)
            _ = AP * Mβ ^ p * (2 * Mα ^ 2) ^ (p * 2 ^ k) := by
                rw [mul_pow, show Mα ^ 2 = Mα * Mα from sq Mα, mul_pow, mul_pow]; ring
      _ = (p + 1 : ℝ) * (AP * Mβ ^ p * (2 * Mα ^ 2) ^ (p * 2 ^ k)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  rw [hmap, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  calc (Dβ : ℝ) ^ p * (Dα : ℝ) ^ (2 * p * 2 ^ k) *
        ‖∑ i : Fin (p + 1), Polynomial.aeval ((σ α) ^ (2 ^ k)) (P i) *
          (∏ j ∈ Finset.range k, (1 - (σ α) ^ (2 ^ j))) ^ (p - (i : ℕ)) * (σ β) ^ (i : ℕ)‖
      ≤ (Dβ : ℝ) ^ p * (Dα : ℝ) ^ (2 * p * 2 ^ k) *
          ((p + 1 : ℝ) * (AP * Mβ ^ p * (2 * Mα ^ 2) ^ (p * 2 ^ k))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((p + 1 : ℝ) * AP * ((Dβ : ℝ) * Mβ) ^ p) * (B ^ p) ^ (2 ^ k) := by
        dsimp only [B]
        rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        have he1 : (Dα : ℝ) ^ (2 * p * 2 ^ k) = (Dα : ℝ) ^ (2 * (p * 2 ^ k)) := by
          congr 1; ring
        rw [he1]; ring

private lemma mahlerGamma_sigma₀_eval {K : Type*} [Field K] [Algebra ℚ K]
    (σ₀ : K →ₐ[ℚ] ℂ) {αK βK : K} {α : ℂ} (hα_lt : ‖α‖ < 1)
    (hσα : σ₀ αK = α) (hσβ : σ₀ βK = thueMorseSeries α)
    (Dα Dβ p : ℕ) (P : Fin (p + 1) → Polynomial ℤ) (k : ℕ) :
    let γ : K := ((Dβ : K) ^ p * (Dα : K) ^ (2 * p * 2 ^ k)) *
      ∑ i : Fin (p + 1), (Polynomial.aeval (αK ^ (2 ^ k)) (P i)) *
        (∏ j ∈ Finset.range k, (1 - αK ^ (2 ^ j))) ^ (p - (i : ℕ)) * βK ^ (i : ℕ)
    σ₀ γ = ((Dβ : ℂ) ^ p * (Dα : ℂ) ^ (2 * p * 2 ^ k)) *
      (∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))) ^ p *
      ∑ i : Fin (p + 1), Polynomial.aeval (α ^ (2 ^ k)) (P i) *
        thueMorseSeries (α ^ (2 ^ k)) ^ (i : ℕ) := by
  intro γ
  have hmap :
      σ₀ γ = ((Dβ : ℂ) ^ p * (Dα : ℂ) ^ (2 * p * 2 ^ k)) *
        ∑ i : Fin (p + 1), Polynomial.aeval (α ^ (2 ^ k)) (P i) *
          (∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))) ^ (p - (i : ℕ)) *
          thueMorseSeries α ^ (i : ℕ) := by
    dsimp only [γ]
    simp only [map_mul, map_pow, map_natCast, map_sum, map_prod, map_sub, map_one, hσα, hσβ]
    congr 2; ext i; congr 2
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by
      simp [eq_intCast, map_mul, map_pow, map_intCast, hσα]
  rw [hmap, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_le : (i : ℕ) ≤ p := Nat.lt_succ_iff.mp i.isLt
  rw [thueMorseSeries_eq_prod_mul hα_lt k, mul_pow]
  have hQ : (∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))) ^ (p - (i : ℕ)) *
      (∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))) ^ (i : ℕ) =
      (∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))) ^ p := by
    rw [← pow_add, Nat.sub_add_cancel hi_le]
  calc ((Dβ : ℂ) ^ p * (Dα : ℂ) ^ (2 * p * 2 ^ k)) *
        (Polynomial.aeval (α ^ (2 ^ k)) (P i) *
          (∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))) ^ (p - (i : ℕ)) *
          ((∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))) ^ (i : ℕ) *
            thueMorseSeries (α ^ (2 ^ k)) ^ (i : ℕ)))
      = ((Dβ : ℂ) ^ p * (Dα : ℂ) ^ (2 * p * 2 ^ k)) *
          ((∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))) ^ (p - (i : ℕ)) *
            (∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))) ^ (i : ℕ)) *
          (Polynomial.aeval (α ^ (2 ^ k)) (P i) * thueMorseSeries (α ^ (2 ^ k)) ^ (i : ℕ)) := by
        ring
    _ = ((Dβ : ℂ) ^ p * (Dα : ℂ) ^ (2 * p * 2 ^ k)) *
          (∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))) ^ p *
          (Polynomial.aeval (α ^ (2 ^ k)) (P i) * thueMorseSeries (α ^ (2 ^ k)) ^ (i : ℕ)) := by
        rw [hQ]

private lemma norm_mahlerGamma_sigma₀_le {α : ℂ} (hα_lt : ‖α‖ < 1)
    {Mα : ℝ} (hMα1 : 1 ≤ Mα) (Dα Dβ p : ℕ) (P : Fin (p + 1) → Polynomial ℤ)
    (C₀ : ℝ) (k : ℕ)
    (hE_le : ‖∑ i : Fin (p + 1), Polynomial.aeval (α ^ (2 ^ k)) (P i) *
      thueMorseSeries (α ^ (2 ^ k)) ^ (i : ℕ)‖ ≤ C₀ * (‖α‖ ^ ((p + 1) ^ 2 - 1)) ^ (2 ^ k)) :
    let B : ℝ := (Dα : ℝ) ^ 2 * 2 * Mα ^ 2
    ‖((Dβ : ℂ) ^ p * (Dα : ℂ) ^ (2 * p * 2 ^ k)) *
        (∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))) ^ p *
        ∑ i : Fin (p + 1), Polynomial.aeval (α ^ (2 ^ k)) (P i) *
          thueMorseSeries (α ^ (2 ^ k)) ^ (i : ℕ)‖ ≤
      ((Dβ : ℝ) ^ p * C₀) * (B ^ p * ‖α‖ ^ ((p + 1) ^ 2 - 1)) ^ (2 ^ k) := by
  intro B
  have hQ_le : ‖∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))‖ ≤ (2 * Mα ^ 2) ^ (2 ^ k) := by
    rw [norm_prod]
    calc ∏ j ∈ Finset.range k, ‖1 - α ^ (2 ^ j)‖
        ≤ ∏ _j ∈ Finset.range k, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
          have hlt : ‖α‖ ^ (2 ^ j) ≤ 1 := pow_le_one₀ (norm_nonneg α) hα_lt.le
          calc ‖1 - α ^ (2 ^ j)‖ ≤ ‖(1 : ℂ)‖ + ‖α ^ (2 ^ j)‖ := norm_sub_le _ _
            _ = 1 + ‖α‖ ^ (2 ^ j) := by rw [norm_one, norm_pow]
            _ ≤ 2 := by linarith
      _ = 2 ^ k := by simp
      _ ≤ 2 ^ (2 ^ k) := pow_le_pow_right₀ (by norm_num) Nat.lt_two_pow_self.le
      _ ≤ (2 * Mα ^ 2) ^ (2 ^ k) := by
          refine pow_le_pow_left₀ (by norm_num) ?_ (2 ^ k)
          have hM2 : 1 ≤ Mα ^ 2 := one_le_pow₀ hMα1; linarith
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
    Complex.norm_natCast, Complex.norm_natCast]
  have hB_fac : (Dα : ℝ) ^ (2 * p * 2 ^ k) * ‖∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))‖ ^ p ≤
      (B ^ p) ^ (2 ^ k) := by
    calc (Dα : ℝ) ^ (2 * p * 2 ^ k) * ‖∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))‖ ^ p
        ≤ (Dα : ℝ) ^ (2 * p * 2 ^ k) * ((2 * Mα ^ 2) ^ (2 ^ k)) ^ p :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQ_le p) (by positivity)
      _ = (B ^ p) ^ (2 ^ k) := by
          have h1 : (Dα : ℝ) ^ (2 * p * 2 ^ k) = ((Dα : ℝ) ^ (2 * p)) ^ (2 ^ k) := by
            rw [← pow_mul]
          have h2 : ((2 * Mα ^ 2) ^ (2 ^ k)) ^ p = ((2 * Mα ^ 2) ^ p) ^ (2 ^ k) := by
            rw [← pow_mul, mul_comm (2 ^ k) p, pow_mul]
          dsimp only [B]
          rw [h1, h2, ← mul_pow]
          congr 1
          rw [pow_mul, ← mul_pow, mul_assoc]
  calc (Dβ : ℝ) ^ p * (Dα : ℝ) ^ (2 * p * 2 ^ k) *
        ‖∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))‖ ^ p *
        ‖∑ i : Fin (p + 1), Polynomial.aeval (α ^ (2 ^ k)) (P i) *
          thueMorseSeries (α ^ (2 ^ k)) ^ (i : ℕ)‖
      ≤ (Dβ : ℝ) ^ p * (B ^ p) ^ (2 ^ k) * (C₀ * (‖α‖ ^ ((p + 1) ^ 2 - 1)) ^ (2 ^ k)) := by
        refine mul_le_mul ?_ hE_le (norm_nonneg _) (by positivity)
        rw [mul_assoc ((Dβ : ℝ) ^ p)]
        exact mul_le_mul_of_nonneg_left hB_fac (by positivity)
    _ = ((Dβ : ℝ) ^ p * C₀) * (B ^ p * ‖α‖ ^ ((p + 1) ^ 2 - 1)) ^ (2 ^ k) := by
        rw [mul_pow]; ring

end MahlerProofHelpers

/-- **Mahler's 1929 transcendence theorem for the Thue–Morse power series**: for every nonzero
algebraic complex number `α : ℂ` with `‖α‖ < 1`, the value `TauCeti.thueMorseSeries α` is
transcendental over `ℚ`. -/
theorem thueMorseSeries_transcendental {α : ℂ} (hα_ne : α ≠ 0) (hα_lt : ‖α‖ < 1)
    (hα_alg : IsAlgebraic ℚ α) : Transcendental ℚ (thueMorseSeries α) := by
  classical
  intro hβ_alg
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α, thueMorseSeries α} : Set ℂ)
  have hfin : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin_pair hα_alg.isIntegral hβ_alg.isIntegral
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  let αK : K := ⟨α, IntermediateField.mem_adjoin_pair_left ℚ α (thueMorseSeries α)⟩
  let βK : K := ⟨thueMorseSeries α, IntermediateField.mem_adjoin_pair_right ℚ α (thueMorseSeries α)⟩
  obtain ⟨Dα, hDα_pos, hDα_int⟩ :=
    exists_nat_denom_of_isAlgebraic (Algebra.IsIntegral.isIntegral αK).isAlgebraic
  obtain ⟨Dβ, hDβ_pos, hDβ_int⟩ :=
    exists_nat_denom_of_isAlgebraic (Algebra.IsIntegral.isIntegral βK).isAlgebraic
  let Mα : ℝ := 1 + ∑ σ : K →ₐ[ℚ] ℂ, ‖σ αK‖
  let Mβ : ℝ := 1 + ∑ σ : K →ₐ[ℚ] ℂ, ‖σ βK‖
  have hMα1 : 1 ≤ Mα := by
    dsimp only [Mα]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (K →ₐ[ℚ] ℂ)))
      fun σ _ ↦ norm_nonneg (σ αK)]
  have hMβ1 : 1 ≤ Mβ := by
    dsimp only [Mβ]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (K →ₐ[ℚ] ℂ)))
      fun σ _ ↦ norm_nonneg (σ βK)]
  have hσα_le (σ : K →ₐ[ℚ] ℂ) : ‖σ αK‖ ≤ Mα := by
    dsimp only [Mα]
    linarith [Finset.single_le_sum (f := fun σ : K →ₐ[ℚ] ℂ ↦ ‖σ αK‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ σ)]
  have hσβ_le (σ : K →ₐ[ℚ] ℂ) : ‖σ βK‖ ≤ Mβ := by
    dsimp only [Mβ]
    linarith [Finset.single_le_sum (f := fun σ : K →ₐ[ℚ] ℂ ↦ ‖σ βK‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ σ)]
  let B : ℝ := (Dα : ℝ) ^ 2 * 2 * Mα ^ 2
  have hB_pos : 0 < B := by
    have hD1 : (1 : ℝ) ≤ Dα := by exact_mod_cast hDα_pos
    dsimp only [B]; positivity
  have hlim_p : Tendsto (fun p : ℕ ↦ B ^ d * ‖α‖ ^ (p + 2)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα_lt).comp (tendsto_add_atTop_nat 2))
  obtain ⟨p, hp1, hp_lt⟩ :=
    ((eventually_ge_atTop 1).and (hlim_p.eventually (gt_mem_nhds one_pos))).exists
  let θ : ℝ := B ^ (d * p) * ‖α‖ ^ ((p + 1) ^ 2 - 1)
  have hθ_lt1 : θ < 1 := by
    have hexp : (p + 1) ^ 2 - 1 = (p + 2) * p := by
      have hp2 : 1 ≤ (p + 1) ^ 2 := Nat.one_le_pow 2 (p + 1) (Nat.succ_pos p)
      zify [hp2]; ring
    have hθ_eq : θ = (B ^ d * ‖α‖ ^ (p + 2)) ^ p := by
      have hB_pow : B ^ (d * p) = (B ^ d) ^ p := pow_mul B d p
      have hα_pow : ‖α‖ ^ ((p + 2) * p) = (‖α‖ ^ (p + 2)) ^ p := pow_mul ‖α‖ (p + 2) p
      dsimp only [θ]
      rw [hexp, hB_pow, hα_pow, ← mul_pow]
    exact hθ_eq ▸ pow_lt_one₀ (by positivity) hp_lt (by omega)
  obtain ⟨P, hP_ne, hP_deg, hP_van⟩ := exists_poly_vanishing_order p
  obtain ⟨k₀, C₀, hC₀_pos, hk₀⟩ := exists_nonzero_order_and_bound P hP_ne hP_van hα_ne hα_lt
  let γ : ℕ → K := fun k ↦
    ((Dβ : K) ^ p * (Dα : K) ^ (2 * p * 2 ^ k)) *
      ∑ i : Fin (p + 1), (Polynomial.aeval (αK ^ (2 ^ k)) (P i)) *
        (∏ j ∈ Finset.range k, (1 - αK ^ (2 ^ j))) ^ (p - (i : ℕ)) * βK ^ (i : ℕ)
  let σ₀ : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
  let AP : ℝ := 1 + ∑ i : Fin (p + 1), ∑ l ∈ Finset.range (p + 1), ‖((P i).coeff l : ℂ)‖
  let C₁ : ℝ := (p + 1 : ℝ) * AP * ((Dβ : ℝ) * Mβ) ^ p
  let C₂ : ℝ := (Dβ : ℝ) ^ p * C₀
  have hmain_bound (k : ℕ) (hk : k ≥ k₀) : 1 ≤ (C₂ * C₁ ^ (d - 1)) * θ ^ (2 ^ k) := by
    obtain ⟨hE_ne, hE_le⟩ := hk₀ k hk
    have hσ₀_ev := mahlerGamma_sigma₀_eval σ₀ hα_lt
      (IsScalarTower.toAlgHom_apply ℚ K ℂ αK) (IsScalarTower.toAlgHom_apply ℚ K ℂ βK) Dα Dβ p P k
    have hγ_ne : γ k ≠ 0 := by
      intro h0
      have hσ0 : σ₀ (γ k) = 0 := by rw [h0, map_zero]
      rw [hσ₀_ev] at hσ0
      have hDβ0 : (Dβ : ℂ) ^ p ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hDβ_pos.ne')
      have hDα0 : (Dα : ℂ) ^ (2 * p * 2 ^ k) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr hDα_pos.ne')
      have hQ0 : (∏ j ∈ Finset.range k, (1 - α ^ (2 ^ j))) ^ p ≠ 0 := by
        refine pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ hfac ↦ ?_)
        have hnorm : ‖α‖ ^ (2 ^ j) = 1 := by
          rw [← norm_pow, (sub_eq_zero.mp hfac).symm, norm_one]
        linarith [pow_lt_one₀ (norm_nonneg α) hα_lt (pow_ne_zero j two_ne_zero)]
      exact hE_ne ((mul_eq_zero.mp hσ0).resolve_left (mul_ne_zero (mul_ne_zero hDβ0 hDα0) hQ0))
    have hnorm_int := Algebra.isIntegral_norm ℚ (isIntegral_mahlerGamma hDα_int hDβ_int P hP_deg k)
    obtain ⟨n_k, hn_k⟩ := (isIntegrallyClosed_iff ℚ).mp GCDMonoid.toIsIntegrallyClosed hnorm_int
    have hn_ne : n_k ≠ 0 := fun h0 ↦
      hγ_ne (Algebra.norm_eq_zero_iff.mp (by rw [← hn_k, h0, map_zero]))
    have h1_le_norm : (1 : ℝ) ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ (γ k))‖ := by
      rw [← hn_k, ← IsScalarTower.algebraMap_apply ℤ ℚ ℂ, eq_intCast, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hn_ne
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ (γ k), norm_prod,
      ← Finset.mul_prod_erase Finset.univ (fun σ : K →ₐ[ℚ] ℂ ↦ ‖σ (γ k)‖) (Finset.mem_univ σ₀)]
      at h1_le_norm
    have hσ₀_le : ‖σ₀ (γ k)‖ ≤ C₂ * (B ^ p * ‖α‖ ^ ((p + 1) ^ 2 - 1)) ^ (2 ^ k) := by
      rw [hσ₀_ev]; exact norm_mahlerGamma_sigma₀_le hα_lt hMα1 Dα Dβ p P C₀ k hE_le
    have hprod_other :
        ∏ σ ∈ Finset.univ.erase σ₀, ‖σ (γ k)‖ ≤ (C₁ * (B ^ p) ^ (2 ^ k)) ^ (d - 1) := by
      have hcard : (Finset.univ.erase σ₀).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ σ₀), Finset.card_univ, AlgHom.card]
      calc ∏ σ ∈ Finset.univ.erase σ₀, ‖σ (γ k)‖
          ≤ ∏ _σ ∈ Finset.univ.erase σ₀, (C₁ * (B ^ p) ^ (2 ^ k)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun σ _ ↦
              norm_mahlerGamma_sigma_le αK βK Dα Dβ P hP_deg hMα1 hMβ1 σ (hσα_le σ) (hσβ_le σ) k
        _ = (C₁ * (B ^ p) ^ (2 ^ k)) ^ (d - 1) := by rw [Finset.prod_const, hcard]
    refine h1_le_norm.trans ((mul_le_mul hσ₀_le hprod_other
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).trans_eq ?_)
    have hpow_d :
        ((B ^ p) ^ (2 ^ k) * ((B ^ p) ^ (2 ^ k)) ^ (d - 1)) = (B ^ (d * p)) ^ (2 ^ k) := by
      have hd1 : 1 + (d - 1) = d := by omega
      calc (B ^ p) ^ (2 ^ k) * ((B ^ p) ^ (2 ^ k)) ^ (d - 1)
          = ((B ^ p) ^ (2 ^ k)) ^ (1 + (d - 1)) := by rw [pow_add, pow_one]
        _ = (B ^ (d * p)) ^ (2 ^ k) := by
          rw [hd1, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    rw [mul_pow (B ^ p) (‖α‖ ^ ((p + 1) ^ 2 - 1)), mul_pow C₁ ((B ^ p) ^ (2 ^ k))]
    calc C₂ * ((B ^ p) ^ (2 ^ k) * (‖α‖ ^ ((p + 1) ^ 2 - 1)) ^ (2 ^ k)) *
          (C₁ ^ (d - 1) * ((B ^ p) ^ (2 ^ k)) ^ (d - 1))
        = (C₂ * C₁ ^ (d - 1)) *
            (((B ^ p) ^ (2 ^ k) * ((B ^ p) ^ (2 ^ k)) ^ (d - 1)) *
              (‖α‖ ^ ((p + 1) ^ 2 - 1)) ^ (2 ^ k)) := by ring
      _ = (C₂ * C₁ ^ (d - 1)) * θ ^ (2 ^ k) := by rw [hpow_d, ← mul_pow]
  have hlim_rhs : Tendsto (fun k : ℕ ↦ (C₂ * C₁ ^ (d - 1)) * θ ^ (2 ^ k)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hθ_lt1).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  obtain ⟨k, hk_ge, hk_lt⟩ :=
    ((eventually_ge_atTop k₀).and (hlim_rhs.eventually (gt_mem_nhds one_pos))).exists
  linarith [hmain_bound k hk_ge]

/-- Sharpness witness for `Complex.thueMorseSeries_transcendental`: at `α = 0`,
`Complex.thueMorseSeries 0 = 1` is algebraic over `ℚ`. -/
theorem isAlgebraic_thueMorseSeries_zero : IsAlgebraic ℚ (thueMorseSeries 0) := by
  rw [thueMorseSeries_zero]; exact isAlgebraic_one

end Complex

namespace Real

/-! ### Real Thue–Morse power series and transcendence on `(-1, 1) \ {0}` -/

/-- The real **Thue–Morse power series** `T(x) = ∑' n : ℕ, t_n x ^ n` on `ℝ`, where
`t_n = TauCeti.thueMorseSign n ∈ {-1, 1}` is the `±1`-valued Thue–Morse sequence. -/
noncomputable def thueMorseSeries (x : ℝ) : ℝ :=
  ∑' n : ℕ, (TauCeti.thueMorseSign n : ℝ) * x ^ n

/-- Explicit infinite-series definition of `Real.thueMorseSeries`. -/
theorem thueMorseSeries_def (x : ℝ) :
    Real.thueMorseSeries x = ∑' n : ℕ, (TauCeti.thueMorseSign n : ℝ) * x ^ n :=
  rfl

/-- At `x = 0`, the real Thue–Morse series evaluates to `1`. -/
@[simp, grind =]
theorem thueMorseSeries_zero : Real.thueMorseSeries 0 = 1 := by
  rw [Real.thueMorseSeries_def, tsum_eq_single 0]
  · simp [TauCeti.thueMorseSign_zero]
  · intro n hn; simp [pow_eq_zero_iff hn]

/-- The defining series of `Real.thueMorseSeries x` is summable for every `x : ℝ` with
`|x| < 1`. -/
theorem summable_thueMorseSeries {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (TauCeti.thueMorseSign n : ℝ) * x ^ n) := by
  have hnorm : Summable (fun n : ℕ ↦ ‖(TauCeti.thueMorseSign n : ℝ) * x ^ n‖) := by
    refine (summable_geometric_of_lt_one (abs_nonneg x) hx).congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, ← Int.cast_abs, TauCeti.abs_thueMorseSign, Int.cast_one,
      one_mul, abs_pow]
  exact hnorm.of_norm

/-- Casting `Real.thueMorseSeries x` to `ℂ` agrees identically with `Complex.thueMorseSeries x`
for every `x : ℝ` (including outside `(-1, 1)` where both totalized `tsum`s are `0`). -/
theorem thueMorseSeries_ofReal (x : ℝ) :
    (Real.thueMorseSeries x : ℂ) = Complex.thueMorseSeries (x : ℂ) := by
  rw [Real.thueMorseSeries_def, Complex.thueMorseSeries_def, Complex.ofReal_tsum]
  congr 1; funext n; push_cast; rfl

/-- **Iterated functional equation (real)**: for `|x| < 1` and every `k : ℕ`,
`T(x) = (∏ j < k, (1 - x ^ (2 ^ j))) * T(x ^ (2 ^ k))`. -/
theorem thueMorseSeries_eq_prod_mul {x : ℝ} (hx : |x| < 1) (k : ℕ) :
    Real.thueMorseSeries x =
      (∏ j ∈ Finset.range k, (1 - x ^ (2 ^ j))) * Real.thueMorseSeries (x ^ (2 ^ k)) := by
  apply Complex.ofReal_injective
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  simpa [Real.thueMorseSeries_ofReal] using Complex.thueMorseSeries_eq_prod_mul hxC k

/-- **Mahler functional equation (real)**: `T(x) = (1 - x) * T(x ^ 2)` for every `x : ℝ` with
`|x| < 1`. -/
theorem thueMorseSeries_func_eq {x : ℝ} (hx : |x| < 1) :
    Real.thueMorseSeries x = (1 - x) * Real.thueMorseSeries (x ^ 2) := by
  simpa using Real.thueMorseSeries_eq_prod_mul hx 1

/-- The real Thue–Morse series `Real.thueMorseSeries x` does not vanish anywhere on `(-1, 1)`. -/
theorem thueMorseSeries_ne_zero {x : ℝ} (hx : |x| < 1) : Real.thueMorseSeries x ≠ 0 := by
  intro h0
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  apply Complex.thueMorseSeries_ne_zero hxC
  rw [← Real.thueMorseSeries_ofReal, h0, Complex.ofReal_zero]

/-- As `r → 1⁻`, `Real.thueMorseSeries r → 0`. -/
theorem tendsto_thueMorseSeries_one_left : Tendsto Real.thueMorseSeries (𝓝[<] 1) (𝓝 0) := by
  have hre : Tendsto (fun r : ℝ ↦ (Complex.thueMorseSeries (r : ℂ)).re) (𝓝[<] 1) (𝓝 0) := by
    have h :=
      Complex.continuous_re.continuousAt.tendsto.comp Complex.tendsto_thueMorseSeries_one_left
    simpa only [Function.comp_def, Complex.zero_re] using h
  exact hre.congr fun r ↦ by rw [← Real.thueMorseSeries_ofReal, Complex.ofReal_re]

/-- **Mahler's 1929 transcendence theorem (real)**: for every nonzero real algebraic number
`α : ℝ` with `|α| < 1`, the value `Real.thueMorseSeries α` is transcendental over `ℚ`. -/
theorem thueMorseSeries_transcendental {α : ℝ} (hα_ne : α ≠ 0) (hα_lt : |α| < 1)
    (hα_alg : IsAlgebraic ℚ α) : Transcendental ℚ (Real.thueMorseSeries α) := by
  have hαC_lt : ‖(α : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hα_lt
  have htr := Complex.thueMorseSeries_transcendental (Complex.ofReal_ne_zero.mpr hα_ne)
    hαC_lt hα_alg.algebraMap
  rw [← Real.thueMorseSeries_ofReal] at htr
  exact (transcendental_algebraMap_iff Complex.ofReal_injective).mp htr

/-- Sharpness witness for `Real.thueMorseSeries_transcendental`: at `α = 0`,
`Real.thueMorseSeries 0 = 1` is algebraic over `ℚ`. -/
theorem isAlgebraic_thueMorseSeries_zero : IsAlgebraic ℚ (Real.thueMorseSeries 0) := by
  rw [Real.thueMorseSeries_zero]; exact isAlgebraic_one

/-- For every nonzero rational number `q : ℚ` with `|q| < 1` (for example `q = 1 / 2`),
`Real.thueMorseSeries (q : ℝ)` is transcendental over `ℚ`. -/
theorem transcendental_thueMorseSeries_ratCast {q : ℚ} (hq_ne : q ≠ 0) (hq_lt : |q| < 1) :
    Transcendental ℚ (Real.thueMorseSeries (q : ℝ)) :=
  Real.thueMorseSeries_transcendental (Rat.cast_ne_zero.mpr hq_ne)
    (by exact_mod_cast hq_lt) (isAlgebraic_ratCast ℚ q)

/-- For every nonzero rational number `q : ℚ` with `|q| < 1`, `Real.thueMorseSeries (q : ℝ)` is
irrational. -/
theorem irrational_thueMorseSeries_ratCast {q : ℚ} (hq_ne : q ≠ 0) (hq_lt : |q| < 1) :
    Irrational (Real.thueMorseSeries (q : ℝ)) :=
  (Real.transcendental_thueMorseSeries_ratCast hq_ne hq_lt).irrational

end Real
