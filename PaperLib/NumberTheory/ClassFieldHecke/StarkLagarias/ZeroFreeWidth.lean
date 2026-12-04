module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.ArtinBridge
public import TauCeti.NumberTheory.QuadraticOrder.Field

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Stark Single-Point Hadamard Zero-Free Width, Minkowski Bounds, and Zero Repulsion

For an algebraic number field `L` with `[L : ℚ] > 1` and discriminant `d_L = NumberField.discr L`,
this module establishes the strict Minkowski degree-to-discriminant inequalities, the optimal
single-point Hadamard positivity zero-exclusion theory up to the exact algebraic threshold
`starkWidthThresh = 6 - 4 * √2`, complex conjugate-pair exclusion near `s = 1`, quantitative
real-zero repulsion, and concrete witnesses and sharpness counterexamples (proved unconditionally
under standard Lean axioms, following H. M. Stark 1974, Lemma 3 and Theorem 1):

1. **Strict Minkowski degree-to-discriminant bounds**:
   `[L : ℚ] < 3 * log |d_L| < 4 * log |d_L|` and `(6 - 4 * √2) * [L : ℚ] < log |d_L|`, whence
   `1 - 1 / [L : ℚ] < 1 - (6 - 4 * √2) / log |d_L| < 1 - 1 / (3 * log |d_L|) <
   1 - 1 / (4 * log |d_L|)`.
2. **Optimal single-point Hadamard exclusion (`c ≤ 6 - 4 * √2`)**:
   defining `StarkWidthHadamardBound m logD`, proving `heckeZeroMult 1` satisfies it via
   archimedean digamma negativity `1 / σ + Re (γ_L'/γ_L(σ)) < 0` on `(1, 2]`, and deducing that
   total real zero multiplicity in `[1 - c / logD, 1)` is at most `1` for `0 ≤ c ≤ 6 - 4 * √2`
   (including `c = 1 / 3` and `c = 1 / 4`), yielding simplicity and uniqueness.
3. **Complex conjugate-pair exclusion and real-zero repulsion**:
   conjugate symmetry `m_L(conj ρ) = m_L(ρ)`, exclusion of non-real zeros from the Stark box
   `1 - Re ρ ≤ 1 / (8 * logD) ∧ |Im ρ| ≤ 1 / (4 * logD)`, algebraic repulsion
   `starkWidthRepulsionWidth δ = (1 - δ) / (1 + 3 * δ)`, and unbounded logarithmic
   Deuring–Heilbronn real-zero repulsion `starkWidthLogRepulsion δ` as `δ → 0⁺`.
4. **Concrete witnesses and sharpness**:
   zero and single-pole witnesses on `(1, 2]`, minimal quadratic witnesses `ℚ(√(-3))` and
   `ℚ(√5)`, Minkowski sharpness at `L = ℚ`, and double-pole sharpness counterexamples for every
   `c ∈ (6 - 4 * √2, 6 + 4 * √2)` (including `c = 1 / 2` and `c = 1`).

## References

- H. M. Stark, *Some effective cases of the Brauer–Siegel theorem*, Invent. Math. 23 (1974),
  135–152, Lemma 3 and Theorem 1.
- J. C. Lagarias and A. M. Odlyzko, *Effective versions of the Chebotarev density theorem*,
  Algebraic Number Fields (Durham Symp.), Academic Press (1977), 409–464.
-/

@[expose] public section

noncomputable section

open Complex Filter NumberField NumberField.InfinitePlace Set Topology
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped ComplexConjugate NumberField

namespace NumberField.StarkLagarias

/-! ### 1. Optimal Stark Threshold and Strict Minkowski Degree-to-Discriminant Bounds -/

section ThresholdAndMinkowski

/-- The optimal single-point Hadamard threshold `c_St = 6 - 4 * √2` of Stark's positivity method
near `s = 1`. -/
def starkWidthThresh : ℝ := 6 - 4 * Real.sqrt 2

@[simp]
theorem starkWidth_thresh_def : starkWidthThresh = 6 - 4 * Real.sqrt 2 := rfl

private theorem sq_four_mul_sqrt_two : (4 * Real.sqrt 2) ^ 2 = (32 : ℝ) := by
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Sharp rational enclosure `1 / 4 < 1 / 3 < 6 - 4 * √2 < 7 / 20` for `starkWidthThresh`. -/
theorem starkWidth_thresh_bounds :
    (1 / 4 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < starkWidthThresh ∧ starkWidthThresh < 7 / 20 := by
  have hsq : (4 * Real.sqrt 2) ^ 2 = (32 : ℝ) := sq_four_mul_sqrt_two
  have hsqrt_nn : 0 ≤ 4 * Real.sqrt 2 := by positivity
  have hlt_17_3 : 4 * Real.sqrt 2 < 17 / 3 := by
    have h1 : (4 * Real.sqrt 2) ^ 2 < (17 / 3 : ℝ) ^ 2 := by
      rw [hsq]
      norm_num
    nlinarith
  have hgt_113_20 : (113 / 20 : ℝ) < 4 * Real.sqrt 2 := by
    have h2 : (113 / 20 : ℝ) ^ 2 < (4 * Real.sqrt 2) ^ 2 := by
      rw [hsq]
      norm_num
    nlinarith
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [starkWidth_thresh_def]
    linarith
  · rw [starkWidth_thresh_def]
    linarith

/-- The optimal Stark threshold `6 - 4 * √2` is strictly positive. -/
theorem starkWidth_thresh_pos : 0 < starkWidthThresh := by
  linarith [starkWidth_thresh_bounds.1, starkWidth_thresh_bounds.2.1]

/-- Factorization `(6 - 4 * √2 - c) * (6 + 4 * √2 - c) = c^2 - 12 * c + 4`. -/
theorem starkWidth_discriminant_factor (c : ℝ) :
    (starkWidthThresh - c) * (6 + 4 * Real.sqrt 2 - c) = c ^ 2 - 12 * c + 4 := by
  have hsq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [starkWidth_thresh_def]
  calc (6 - 4 * Real.sqrt 2 - c) * (6 + 4 * Real.sqrt 2 - c)
      = (6 - c) ^ 2 - 16 * (Real.sqrt 2 ^ 2) := by ring
    _ = (6 - c) ^ 2 - 16 * 2 := by rw [hsq]
    _ = c ^ 2 - 12 * c + 4 := by ring

private theorem three_quarters_lt_log_nine_quarters : (3 / 4 : ℝ) < Real.log (9 / 4 : ℝ) := by
  have hexp1 : Real.exp 1 < 68 / 25 := by linarith [Real.exp_one_lt_d9]
  have hexp3 : Real.exp 3 < (9 / 4 : ℝ) ^ 4 := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [h3]
    exact (pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 3) hexp3
  rw [Real.log_exp, Real.log_pow] at hlog
  linarith

private theorem pred_finrank_mul_log_nine_quarters_lt_log_discr
    {L : Type*} [Field L] [NumberField L] (hL : 1 < Module.finrank ℚ L) :
    ((Module.finrank ℚ L - 1 : ℕ) : ℝ) * Real.log (9 / 4 : ℝ) <
      Real.log ((NumberField.discr L).natAbs : ℝ) := by
  set n : ℕ := Module.finrank ℚ L
  have hn_pos : 0 < n := by omega
  have hmink := NumberField.abs_discr_ge hL
  have hcast : ((|NumberField.discr L| : ℤ) : ℝ) = ((NumberField.discr L).natAbs : ℝ) := by
    rw [← Int.natCast_natAbs, Int.cast_natCast]
  rw [hcast] at hmink
  have hpi : (9 / 4 : ℝ) < 3 * Real.pi / 4 := by linarith [Real.pi_gt_three]
  have h1 : (4 / 9 : ℝ) * (9 / 4 : ℝ) ^ n = (9 / 4 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    ring
  have h2 : (4 / 9 : ℝ) * (9 / 4 : ℝ) ^ n < (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ n :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hpi (by norm_num) hn_pos.ne') (by norm_num)
  have hpow_lt : (9 / 4 : ℝ) ^ (n - 1) < ((NumberField.discr L).natAbs : ℝ) := by linarith
  have hlog := Real.log_lt_log (by positivity) hpow_lt
  rwa [Real.log_pow] at hlog

/-- **Strict Minkowski degree-to-discriminant bound (`< 3 * log |d_L|`)**: for `1 < [L : ℚ]`,
`[L : ℚ] < 3 * log |d_L|`. -/
theorem starkWidth_finrank_lt_three_mul_log_discr
    (L : Type*) [Field L] [NumberField L] (hL : 1 < Module.finrank ℚ L) :
    (Module.finrank ℚ L : ℝ) < 3 * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  set n : ℕ := Module.finrank ℚ L
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n from hL)
  have hlog94 : (2 / 3 : ℝ) < Real.log (9 / 4 : ℝ) := by
    linarith [three_quarters_lt_log_nine_quarters]
  have hmul := mul_lt_mul_of_pos_right hlog94 (by linarith : (0 : ℝ) < ((n - 1 : ℕ) : ℝ))
  linarith [pred_finrank_mul_log_nine_quarters_lt_log_discr hL]

/-- **Strict Minkowski degree-to-discriminant bound (`< 4 * log |d_L|`)**: for `1 < [L : ℚ]`,
`[L : ℚ] < 4 * log |d_L|`. -/
theorem starkWidth_finrank_lt_four_mul_log_discr
    (L : Type*) [Field L] [NumberField L] (hL : 1 < Module.finrank ℚ L) :
    (Module.finrank ℚ L : ℝ) < 4 * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  linarith [starkWidth_finrank_lt_three_mul_log_discr L hL,
    one_lt_log_natAbs_discr_of_one_lt_finrank hL]

/-- **Optimal Stark-threshold Minkowski bound**: for `1 < [L : ℚ]`,
`(6 - 4 * √2) * [L : ℚ] < log |d_L|`. -/
theorem starkWidth_thresh_mul_finrank_lt_log_discr
    (L : Type*) [Field L] [NumberField L] (hL : 1 < Module.finrank ℚ L) :
    starkWidthThresh * (Module.finrank ℚ L : ℝ) <
      Real.log ((NumberField.discr L).natAbs : ℝ) := by
  set n : ℕ := Module.finrank ℚ L
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n from hL)
  have h1 := mul_lt_mul_of_pos_right starkWidth_thresh_bounds.2.2 (by linarith : (0 : ℝ) < n)
  have hlog94 : (7 / 10 : ℝ) < Real.log (9 / 4 : ℝ) := by
    linarith [three_quarters_lt_log_nine_quarters]
  have hmul := mul_lt_mul_of_pos_left hlog94 (by linarith : (0 : ℝ) < ((n - 1 : ℕ) : ℝ))
  linarith [pred_finrank_mul_log_nine_quarters_lt_log_discr hL]

/-- **Strict inclusion of the optimal Stark interval in the Brauer–Heilbronn window**: for
`1 < [L : ℚ]`, `1 - 1 / [L : ℚ] < 1 - (6 - 4 * √2) / log |d_L|`. -/
theorem starkWidth_one_sub_inv_finrank_lt_thresh_log_discr
    (L : Type*) [Field L] [NumberField L] (hL : 1 < Module.finrank ℚ L) :
    1 - 1 / (Module.finrank ℚ L : ℝ) <
      1 - starkWidthThresh / Real.log ((NumberField.discr L).natAbs : ℝ) := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hL)
  have hlog_pos : 0 < Real.log ((NumberField.discr L).natAbs : ℝ) :=
    lt_trans zero_lt_one (one_lt_log_natAbs_discr_of_one_lt_finrank hL)
  have hdiv : starkWidthThresh / Real.log ((NumberField.discr L).natAbs : ℝ) <
      1 / (Module.finrank ℚ L : ℝ) := by
    rw [div_lt_div_iff₀ hlog_pos hn_pos, one_mul]
    exact starkWidth_thresh_mul_finrank_lt_log_discr L hL
  linarith

/-- **Strict inclusion of the `1 / 3` Stark interval in the Brauer–Heilbronn window**: for
`1 < [L : ℚ]`, `1 - 1 / [L : ℚ] < 1 - 1 / (3 * log |d_L|)`. -/
theorem starkWidth_one_sub_inv_finrank_lt_three_log_discr
    (L : Type*) [Field L] [NumberField L] (hL : 1 < Module.finrank ℚ L) :
    1 - 1 / (Module.finrank ℚ L : ℝ) <
      1 - 1 / (3 * Real.log ((NumberField.discr L).natAbs : ℝ)) := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hL)
  have hdiv := one_div_lt_one_div_of_lt hn_pos (starkWidth_finrank_lt_three_mul_log_discr L hL)
  linarith

/-- **Strict inclusion of the `1 / 4` Stark interval in the Brauer–Heilbronn window**: for
`1 < [L : ℚ]`, `1 - 1 / [L : ℚ] < 1 - 1 / (4 * log |d_L|)`. -/
theorem starkWidth_one_sub_inv_finrank_lt_four_log_discr
    (L : Type*) [Field L] [NumberField L] (hL : 1 < Module.finrank ℚ L) :
    1 - 1 / (Module.finrank ℚ L : ℝ) <
      1 - 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ)) := by
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hL)
  have hdiv := one_div_lt_one_div_of_lt hn_pos (starkWidth_finrank_lt_four_mul_log_discr L hL)
  linarith

/-- Every real `β` in `[1 - 1 / (4 * log |d_L|), 1)` lies strictly inside `(1 - 1 / [L : ℚ], 1)`. -/
theorem starkWidth_mem_brauer_window_of_mem_quarter
    (L : Type*) [Field L] [NumberField L] (hL : 1 < Module.finrank ℚ L)
    {β : ℝ} (hβ : β ∈ Set.Ico (1 - 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ))) 1) :
    β ∈ Set.Ioo (1 - 1 / (Module.finrank ℚ L : ℝ)) 1 :=
  ⟨lt_of_lt_of_le (starkWidth_one_sub_inv_finrank_lt_four_log_discr L hL) hβ.1, hβ.2⟩

end ThresholdAndMinkowski

/-! ### 2. Stark Hadamard Positivity Interface and Quadratic Kernel Optimization -/

section HadamardOptimization

/-- **Stark single-point Hadamard positivity bound**: `1 < logD` and for every `σ ∈ (1, 2]` and
finite subset `S : Finset ℂ`, `∑ ρ ∈ S, m(ρ) * Re ((σ - ρ)⁻¹) < 1 / (σ - 1) + logD / 2`. -/
def StarkWidthHadamardBound (m : ℂ → ℕ) (logD : ℝ) : Prop :=
  1 < logD ∧
    ∀ σ ∈ Set.Ioc (1 : ℝ) 2, ∀ S : Finset ℂ,
      ∑ ρ ∈ S, (m ρ : ℝ) * (((σ : ℂ) - ρ)⁻¹).re < 1 / (σ - 1) + logD / 2

/-- Exact evaluation of the Hadamard kernel `Re ((σ - β)⁻¹)` at real arguments `σ, β : ℝ`. -/
theorem starkWidth_real_kernel_eq (σ β : ℝ) :
    (((σ : ℂ) - (β : ℂ))⁻¹).re = 1 / (σ - β) := by
  have hsub : (σ : ℂ) - (β : ℂ) = ((σ - β : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]

/-- **Algebraic kernel lower bound**: for real `β ∈ [1 - c / logD, 1)` and
`σ = 1 + lam / logD` (`0 < logD`, `0 ≤ c`, `0 < lam`),
`Re ((σ - β)⁻¹) = 1 / (σ - β) ≥ logD / (lam + c)`. -/
theorem starkWidth_real_kernel_ge {logD c lam β : ℝ}
    (hD : 0 < logD) (hc : 0 ≤ c) (hlam : 0 < lam)
    (hβ : β ∈ Set.Ico (1 - c / logD) 1) :
    let σ : ℝ := 1 + lam / logD
    (((σ : ℂ) - (β : ℂ))⁻¹).re = 1 / (σ - β) ∧
      logD / (lam + c) ≤ (((σ : ℂ) - (β : ℂ))⁻¹).re := by
  intro σ
  have hkeq := starkWidth_real_kernel_eq σ β
  refine ⟨hkeq, ?_⟩
  rw [hkeq]
  have hlam_div_pos : 0 < lam / logD := div_pos hlam hD
  have hden_pos : 0 < σ - β := by linarith [hβ.2]
  have hden_le : σ - β ≤ (lam + c) / logD := by
    have hsum : (1 + lam / logD) - (1 - c / logD) = (lam + c) / logD := by ring
    linarith [hβ.1]
  have hlc_pos : 0 < lam + c := by linarith
  rw [div_le_div_iff₀ hlc_pos hden_pos]
  have hmul := mul_le_mul_of_nonneg_right hden_le hD.le
  have hsimp : (lam + c) / logD * logD = lam + c := div_mul_cancel₀ (lam + c) hD.ne'
  linarith

/-- Explicit endpoint check at `c = 1 / 4` and `lam = 1`:
`2 / (1 + 1 / 4) = 8 / 5 > 3 / 2 = 1 / 1 + 1 / 2`. -/
theorem starkWidth_quarter_lam_one_gt :
    (2 : ℝ) / (1 + 1 / 4) = 8 / 5 ∧ (1 : ℝ) / 1 + 1 / 2 < 2 / (1 + 1 / 4) := by
  constructor
  · norm_num
  · norm_num

/-- Explicit endpoint equality at `c = starkWidthThresh = 6 - 4 * √2` and
`lam = 2 * √2 - 2 ∈ (0, 1]`: `2 / (lam + starkWidthThresh) = 1 / lam + 1 / 2`. -/
theorem starkWidth_thresh_opt_eq :
    let lam : ℝ := 2 * Real.sqrt 2 - 2
    lam ∈ Set.Ioc (0 : ℝ) 1 ∧ 2 / (lam + starkWidthThresh) = 1 / lam + 1 / 2 := by
  intro lam
  have hsq2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hgt1 : (1 : ℝ) < Real.sqrt 2 := by
    have h1 : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by
      rw [hsq2]
      norm_num
    nlinarith
  have hlt32 : Real.sqrt 2 < 3 / 2 := by
    have h2 : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
      rw [hsq2]
      norm_num
    nlinarith
  have hlam_pos : 0 < lam := by linarith
  have hlam_le1 : lam ≤ 1 := by linarith
  have hsum_pos : 0 < lam + starkWidthThresh := by linarith [starkWidth_thresh_pos]
  refine ⟨⟨hlam_pos, hlam_le1⟩, ?_⟩
  have hnum : 4 * lam - (2 + lam) * (lam + starkWidthThresh) = 0 := by
    dsimp only [lam]
    rw [starkWidth_thresh_def]
    calc 4 * (2 * Real.sqrt 2 - 2) -
          (2 + (2 * Real.sqrt 2 - 2)) * ((2 * Real.sqrt 2 - 2) + (6 - 4 * Real.sqrt 2))
        = 4 * (Real.sqrt 2 ^ 2) - 8 := by ring
      _ = 4 * 2 - 8 := by rw [hsq2]
      _ = 0 := by ring
  have hdiff : 2 / (lam + starkWidthThresh) - (1 / lam + 1 / 2) =
      (4 * lam - (2 + lam) * (lam + starkWidthThresh)) /
        (2 * lam * (lam + starkWidthThresh)) := by
    field_simp [hlam_pos.ne', hsum_pos.ne']
    ring
  have hzero : 2 / (lam + starkWidthThresh) - (1 / lam + 1 / 2) = 0 := by
    rw [hdiff, hnum, zero_div]
  linarith

/-- **Exact quadratic optimization lemma**: whenever `0 < c ≤ starkWidthThresh = 6 - 4 * √2`,
there exists `lam ∈ (0, 1]` (specifically `lam = 1 - c / 2`) such that
`1 / lam + 1 / 2 ≤ 2 / (lam + c)`. -/
theorem starkWidth_exists_lam_two_div_ge {c : ℝ}
    (hc0 : 0 < c) (hc_le : c ≤ starkWidthThresh) :
    ∃ lam ∈ Set.Ioc (0 : ℝ) 1, 1 / lam + 1 / 2 ≤ 2 / (lam + c) := by
  have hc_lt : c < 7 / 20 := lt_of_le_of_lt hc_le starkWidth_thresh_bounds.2.2
  set lam : ℝ := 1 - c / 2 with hlam_def
  have hlam_pos : 0 < lam := by linarith [hlam_def]
  have hlam_le1 : lam ≤ 1 := by linarith [hlam_def]
  have hsum_pos : 0 < lam + c := by linarith
  refine ⟨lam, ⟨hlam_pos, hlam_le1⟩, ?_⟩
  have hdisc_nn : 0 ≤ c ^ 2 - 12 * c + 4 := by
    rw [← starkWidth_discriminant_factor c]
    have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    exact mul_nonneg (sub_nonneg.mpr hc_le) (by linarith)
  have hdiff : 2 / (lam + c) - (1 / lam + 1 / 2) =
      (c ^ 2 - 12 * c + 4) / (8 * lam * (lam + c)) := by
    field_simp [hlam_pos.ne', hsum_pos.ne']
    dsimp only [lam]
    ring
  have hquot_nn : 0 ≤ (c ^ 2 - 12 * c + 4) / (8 * lam * (lam + c)) :=
    div_nonneg hdisc_nn (by positivity)
  linarith

end HadamardOptimization

/-! ### 3. Archimedean Digamma Negativity and Dedekind Zeta Realization -/

section ArchimedeanAndZeta

private theorem real_ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) :
    ∀ m : ℕ, x ≠ -(m : ℝ) := by
  intro m
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem ofReal_ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) :
    ∀ n : ℕ, (x : ℂ) ≠ -(n : ℂ) := by
  intro n h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem ofReal_ne_neg_two_mul_nat_of_pos {x : ℝ} (hx : 0 < x) :
    ∀ n : ℕ, (x : ℂ) ≠ -(2 * (n : ℂ)) := by
  intro n h
  have hcast : -(2 * (n : ℂ)) = -((2 * n : ℕ) : ℂ) := by
    push_cast
    rfl
  exact ofReal_ne_neg_nat_of_pos hx (2 * n) (h.trans hcast)

private theorem re_logDeriv_Gammaℝ_ofReal {σ : ℝ} (hσ : 0 < σ) :
    (logDeriv Gammaℝ (σ : ℂ)).re = (Real.digamma (σ / 2) - Real.log Real.pi) / 2 := by
  rw [Complex.logDeriv_Gammaℝ (ofReal_ne_neg_two_mul_nat_of_pos hσ)]
  have hdiv : (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hdiv, Complex.digamma_ofReal]
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re]
  ring

private theorem re_logDeriv_Gammaℂ_ofReal {σ : ℝ} (hσ : 0 < σ) :
    (logDeriv Gammaℂ (σ : ℂ)).re = Real.digamma σ - Real.log (2 * Real.pi) := by
  rw [Complex.logDeriv_Gammaℂ (ofReal_ne_neg_nat_of_pos hσ), Complex.digamma_ofReal]
  simp only [Complex.sub_re, Complex.ofReal_re]

/-- **Archimedean digamma negativity on `(1, 2]`** (Stark 1974, Lemma 3): for every number field
`L` and every real `σ ∈ (1, 2]`, `1 / σ + Re (logDeriv (heckeGammaFactor 1) σ) < 0`. -/
theorem starkWidth_inv_add_heckeGamma_re_neg
    (L : Type*) [Field L] [NumberField L] {σ : ℝ} (hσ : σ ∈ Set.Ioc (1 : ℝ) 2) :
    (((σ : ℂ)⁻¹).re +
      (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter L)) (σ : ℂ)).re) < 0 := by
  obtain ⟨hσ1, hσ2⟩ := hσ
  have hσ_pos : 0 < σ := lt_trans zero_lt_one hσ1
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hld := logDeriv_heckeGammaFactor (1 : PrimitiveRayClassCharacter L)
    (ofReal_ne_neg_nat_of_pos hσ_pos)
  have hcard0 : (1 : PrimitiveRayClassCharacter L).conductor.infinitePart.card = 0 := by simp
  rw [hcard0, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero] at hld
  set r₁ : ℕ := nrRealPlaces L
  set r₂ : ℕ := nrComplexPlaces L
  set g₁ : ℝ := (logDeriv Gammaℝ (σ : ℂ)).re
  set g₂ : ℝ := (logDeriv Gammaℂ (σ : ℂ)).re
  have hre_decomp :
      (logDeriv (heckeGammaFactor (1 : PrimitiveRayClassCharacter L)) (σ : ℂ)).re =
        (r₁ : ℝ) * g₁ + (r₂ : ℝ) * g₂ := by
    rw [hld]
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero]
    rfl
  have hinv_re : (((σ : ℂ)⁻¹).re) = 1 / σ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hg₁_neg : g₁ < 0 := by
    dsimp only [g₁]
    rw [re_logDeriv_Gammaℝ_ofReal hσ_pos]
    have hd := (Real.digamma_le_log_le (by linarith : 0 < σ / 2)).1
    have hlog := Real.log_lt_log (by linarith : 0 < σ / 2) (by linarith : σ / 2 < Real.pi)
    linarith
  have hg₂_neg : g₂ < 0 := by
    dsimp only [g₂]
    rw [re_logDeriv_Gammaℂ_ofReal hσ_pos]
    have hd := (Real.digamma_le_log_le hσ_pos).1
    have hlog := Real.log_lt_log hσ_pos (by linarith : σ < 2 * Real.pi)
    linarith
  have hpair₁ : 1 / σ + g₁ < 0 := by
    dsimp only [g₁]
    rw [re_logDeriv_Gammaℝ_ofReal hσ_pos]
    have hrec := Real.digamma_apply_add_one (real_ne_neg_nat_of_pos (by linarith : 0 < σ / 2))
    have h2div : 1 / (σ / 2) = 2 / σ := by field_simp [hσ_pos.ne']
    rw [h2div] at hrec
    have hhalf : (2 / σ) / 2 = 1 / σ := by ring
    have hd := (Real.digamma_le_log_le (by linarith : 0 < σ / 2 + 1)).1
    have hlog := Real.log_lt_log (by linarith : 0 < σ / 2 + 1) (by linarith : σ / 2 + 1 < Real.pi)
    linarith
  have hpair₂ : 1 / σ + g₂ < 0 := by
    dsimp only [g₂]
    rw [re_logDeriv_Gammaℂ_ofReal hσ_pos]
    have hrec := Real.digamma_apply_add_one (real_ne_neg_nat_of_pos hσ_pos)
    have hd := (Real.digamma_le_log_le (by linarith : 0 < σ + 1)).1
    have hlog := Real.log_lt_log (by linarith : 0 < σ + 1) (by linarith : σ + 1 < 2 * Real.pi)
    linarith
  have hdeg : r₁ + 2 * r₂ = Module.finrank ℚ L :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank L
  have hpos_rank : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hor : 1 ≤ r₁ ∨ 1 ≤ r₂ := by omega
  rw [hinv_re, hre_decomp]
  rcases hor with hr₁ | hr₂
  · have hr₁_split : (r₁ : ℝ) = 1 + ((r₁ - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hr₁, Nat.cast_one]
      ring
    have hrem₁ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (r₁ - 1)) hg₁_neg.le
    have hrem₂ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r₂) hg₂_neg.le
    rw [hr₁_split]
    linarith
  · have hr₂_split : (r₂ : ℝ) = 1 + ((r₂ - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hr₂, Nat.cast_one]
      ring
    have hrem₁ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r₁) hg₁_neg.le
    have hrem₂ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (r₂ - 1)) hg₂_neg.le
    rw [hr₂_split]
    linarith

/-- **Dedekind zeta realization of `StarkWidthHadamardBound`** (Stark 1974, Lemma 3): for every
number field `L` with `1 < [L : ℚ]`, `heckeZeroMult (1 : PrimitiveRayClassCharacter L)` satisfies
`StarkWidthHadamardBound` at scale `log |d_L|`. -/
theorem starkWidth_hadamardBound_heckeZeroMult_one
    (L : Type*) [Field L] [NumberField L] (hL : 1 < Module.finrank ℚ L) :
    StarkWidthHadamardBound
      (heckeZeroMult (1 : PrimitiveRayClassCharacter L))
      (Real.log ((NumberField.discr L).natAbs : ℝ)) := by
  refine ⟨one_lt_log_natAbs_discr_of_one_lt_finrank hL, ?_⟩
  intro σ hσ S
  have hσ1 : 1 < σ := hσ.1
  have hs_re : 1 < ((σ : ℂ)).re := by simpa using hσ1
  have hnonneg := neg_re_logDeriv_heckeL_one_nonneg (K := L) hσ1
  have hhad := neg_re_logDeriv_heckeL_eq (1 : PrimitiveRayClassCharacter L) hs_re
  simp only [↓reduceIte, Complex.add_re, analyticConductor_one] at hhad
  have hpole : ((((σ : ℂ) - 1)⁻¹).re) = 1 / (σ - 1) := by
    simpa using starkWidth_real_kernel_eq σ 1
  rw [hpole] at hhad
  have hγ_neg := starkWidth_inv_add_heckeGamma_re_neg L hσ
  have hξ_ne := entireHeckeL_ne_zero_of_one_le_re (1 : PrimitiveRayClassCharacter L) hs_re.le
  have hsum := summable_heckeZeroMult_mul_re_inv_sub (1 : PrimitiveRayClassCharacter L) hξ_ne
  have hfin_le := hsum.sum_le_tsum S (fun ρ _ ↦ heckeZeroMult_mul_re_inv_sub_nonneg hs_re ρ)
  linarith

end ArchimedeanAndZeta

/-! ### 4. Total Real Multiplicity, Simplicity, and Uniqueness up to `6 - 4 * √2` -/

section RealMultiplicityAndUniqueness

/-- **Optimal single-point Hadamard real-multiplicity bound**: if `StarkWidthHadamardBound m logD`
holds and `0 ≤ c ≤ starkWidthThresh = 6 - 4 * √2`, then for any finite set `T : Finset ℝ` of reals
in `[1 - c / logD, 1)`, `∑ β ∈ T, m (β : ℂ) ≤ 1`. -/
theorem starkWidth_sum_real_mult_le_one {m : ℂ → ℕ} {logD c : ℝ}
    (hB : StarkWidthHadamardBound m logD)
    (hc0 : 0 ≤ c) (hc_le : c ≤ starkWidthThresh)
    (T : Finset ℝ) (hT : ∀ β ∈ T, β ∈ Set.Ico (1 - c / logD) 1) :
    ∑ β ∈ T, m (β : ℂ) ≤ 1 := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · have hempty : T = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun β hβ ↦ ?_
      have hmem := hT β hβ
      simp only [zero_div, sub_zero, Set.mem_Ico] at hmem
      linarith
    rw [hempty, Finset.sum_empty]
    exact Nat.zero_le 1
  · obtain ⟨hD1, hhad⟩ := hB
    have hD_pos : 0 < logD := lt_trans zero_lt_one hD1
    obtain ⟨lam, ⟨hlam_pos, hlam_le1⟩, hopt⟩ := starkWidth_exists_lam_two_div_ge hc_pos hc_le
    set σ : ℝ := 1 + lam / logD
    have hσ_mem : σ ∈ Set.Ioc (1 : ℝ) 2 := by
      refine ⟨?_, ?_⟩
      · have hpos : 0 < lam / logD := div_pos hlam_pos hD_pos
        linarith
      · have hle : lam / logD ≤ 1 := (div_le_one hD_pos).mpr (hlam_le1.trans hD1.le)
        linarith
    let S : Finset ℂ := T.image (fun β : ℝ ↦ (β : ℂ))
    have hhad_S := hhad σ hσ_mem S
    have himg :
        ∑ ρ ∈ S, (m ρ : ℝ) * (((σ : ℂ) - ρ)⁻¹).re =
          ∑ β ∈ T, (m (β : ℂ) : ℝ) * (((σ : ℂ) - (β : ℂ))⁻¹).re :=
      Finset.sum_image (fun x _ y _ hxy ↦ Complex.ofReal_injective hxy)
    rw [himg] at hhad_S
    have hlc_pos : 0 < lam + c := by linarith
    have hterm_ge :
        (∑ β ∈ T, (m (β : ℂ) : ℝ)) * (logD / (lam + c)) ≤
          ∑ β ∈ T, (m (β : ℂ) : ℝ) * (((σ : ℂ) - (β : ℂ))⁻¹).re := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun β hβ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (starkWidth_real_kernel_ge hD_pos hc0 hlam_pos (hT β hβ)).2 (Nat.cast_nonneg _)
    have hpole_eq : 1 / (σ - 1) + logD / 2 = logD * (1 / lam + 1 / 2) := by
      have hsub : σ - 1 = lam / logD := by ring
      rw [hsub]
      field_simp [hlam_pos.ne', hD_pos.ne']
    by_contra hgt
    push Not at hgt
    have hge2 : (2 : ℝ) ≤ ∑ β ∈ T, (m (β : ℂ) : ℝ) := by
      have hcast : (∑ β ∈ T, (m (β : ℂ) : ℝ)) = ((∑ β ∈ T, m (β : ℂ) : ℕ) : ℝ) := by
        push_cast
        rfl
      rw [hcast]
      exact_mod_cast hgt
    have h2_ge :
        1 / (σ - 1) + logD / 2 ≤ (∑ β ∈ T, (m (β : ℂ) : ℝ)) * (logD / (lam + c)) := by
      calc 1 / (σ - 1) + logD / 2
          = logD * (1 / lam + 1 / 2) := hpole_eq
        _ ≤ logD * (2 / (lam + c)) := mul_le_mul_of_nonneg_left hopt hD_pos.le
        _ = 2 * (logD / (lam + c)) := by ring
        _ ≤ (∑ β ∈ T, (m (β : ℂ) : ℝ)) * (logD / (lam + c)) :=
            mul_le_mul_of_nonneg_right hge2 (by positivity)
    linarith

/-- **Simplicity of real zeros in `[1 - c / logD, 1)`** (`0 ≤ c ≤ 6 - 4 * √2`): if `m (β : ℂ) ≠ 0`,
then `m (β : ℂ) = 1`. -/
theorem starkWidth_real_zero_simple {m : ℂ → ℕ} {logD c β : ℝ}
    (hB : StarkWidthHadamardBound m logD)
    (hc0 : 0 ≤ c) (hc_le : c ≤ starkWidthThresh)
    (hβ : β ∈ Set.Ico (1 - c / logD) 1) (hm : m (β : ℂ) ≠ 0) :
    m (β : ℂ) = 1 := by
  have hle1 := starkWidth_sum_real_mult_le_one hB hc0 hc_le {β} (fun x hx ↦ by
    rw [Finset.mem_singleton] at hx
    rwa [hx])
  rw [Finset.sum_singleton] at hle1
  have hpos : 1 ≤ m (β : ℂ) := Nat.pos_of_ne_zero hm
  omega

/-- **Uniqueness of real zeros in `[1 - c / logD, 1)`** (`0 ≤ c ≤ 6 - 4 * √2`): any two real zeros
`β₁, β₂ ∈ [1 - c / logD, 1)` with `m (β₁ : ℂ) ≠ 0` and `m (β₂ : ℂ) ≠ 0` are equal. -/
theorem starkWidth_real_zero_unique {m : ℂ → ℕ} {logD c β₁ β₂ : ℝ}
    (hB : StarkWidthHadamardBound m logD)
    (hc0 : 0 ≤ c) (hc_le : c ≤ starkWidthThresh)
    (hβ₁ : β₁ ∈ Set.Ico (1 - c / logD) 1) (hm₁ : m (β₁ : ℂ) ≠ 0)
    (hβ₂ : β₂ ∈ Set.Ico (1 - c / logD) 1) (hm₂ : m (β₂ : ℂ) ≠ 0) :
    β₁ = β₂ := by
  by_contra hne
  have hle1 := starkWidth_sum_real_mult_le_one hB hc0 hc_le ({β₁, β₂} : Finset ℝ) (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hβ₁
    · exact hβ₂)
  rw [Finset.sum_pair hne] at hle1
  have hp₁ : 1 ≤ m (β₁ : ℂ) := Nat.pos_of_ne_zero hm₁
  have hp₂ : 1 ≤ m (β₂ : ℂ) := Nat.pos_of_ne_zero hm₂
  omega

/-- **Simplicity of a real Dedekind zeta zero in `[1 - 1 / (4 * log |d_L|), 1)`**: for
`1 < [L : ℚ]`, any real zero `β ∈ [1 - 1 / (4 * log |d_L|), 1)` of `entireHeckeL 1` is simple. -/
theorem starkWidth_heckeZeroMult_simple_quarter
    (L : Type*) [Field L] [NumberField L] (hL : 1 < Module.finrank ℚ L) {β : ℝ}
    (hβ : β ∈ Set.Ico (1 - 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ))) 1)
    (hm : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β : ℂ) ≠ 0) :
    heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β : ℂ) = 1 := by
  have hb := starkWidth_thresh_bounds
  have hc_le : (1 / 4 : ℝ) ≤ starkWidthThresh := by linarith
  have hrew : 1 - (1 / 4 : ℝ) / Real.log ((NumberField.discr L).natAbs : ℝ) =
      1 - 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ)) := by ring
  exact starkWidth_real_zero_simple
    (starkWidth_hadamardBound_heckeZeroMult_one L hL)
    (by norm_num) hc_le ⟨hrew.trans_le hβ.1, hβ.2⟩ hm

/-- **Uniqueness of a real Dedekind zeta zero in `[1 - 1 / (4 * log |d_L|), 1)`**: for
`1 < [L : ℚ]`, `entireHeckeL 1` has at most one real zero in `[1 - 1 / (4 * log |d_L|), 1)`. -/
theorem starkWidth_heckeZeroMult_unique_quarter
    (L : Type*) [Field L] [NumberField L] (hL : 1 < Module.finrank ℚ L) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ∈ Set.Ico (1 - 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ))) 1)
    (hm₁ : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₁ : ℂ) ≠ 0)
    (hβ₂ : β₂ ∈ Set.Ico (1 - 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ))) 1)
    (hm₂ : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₂ : ℂ) ≠ 0) :
    β₁ = β₂ := by
  have hb := starkWidth_thresh_bounds
  have hc_le : (1 / 4 : ℝ) ≤ starkWidthThresh := by linarith
  have hrew : 1 - (1 / 4 : ℝ) / Real.log ((NumberField.discr L).natAbs : ℝ) =
      1 - 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ)) := by ring
  exact starkWidth_real_zero_unique
    (starkWidth_hadamardBound_heckeZeroMult_one L hL)
    (by norm_num) hc_le ⟨hrew.trans_le hβ₁.1, hβ₁.2⟩ hm₁ ⟨hrew.trans_le hβ₂.1, hβ₂.2⟩ hm₂

/-- **Uniqueness of a real Dedekind zeta zero in `[1 - 1 / (3 * log |d_L|), 1)`**: for
`1 < [L : ℚ]`, `entireHeckeL 1` has at most one real zero in `[1 - 1 / (3 * log |d_L|), 1)`. -/
theorem starkWidth_heckeZeroMult_unique_third
    (L : Type*) [Field L] [NumberField L] (hL : 1 < Module.finrank ℚ L) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ∈ Set.Ico (1 - 1 / (3 * Real.log ((NumberField.discr L).natAbs : ℝ))) 1)
    (hm₁ : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₁ : ℂ) ≠ 0)
    (hβ₂ : β₂ ∈ Set.Ico (1 - 1 / (3 * Real.log ((NumberField.discr L).natAbs : ℝ))) 1)
    (hm₂ : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₂ : ℂ) ≠ 0) :
    β₁ = β₂ := by
  have hc_le : (1 / 3 : ℝ) ≤ starkWidthThresh := starkWidth_thresh_bounds.2.1.le
  have hrew : 1 - (1 / 3 : ℝ) / Real.log ((NumberField.discr L).natAbs : ℝ) =
      1 - 1 / (3 * Real.log ((NumberField.discr L).natAbs : ℝ)) := by ring
  exact starkWidth_real_zero_unique
    (starkWidth_hadamardBound_heckeZeroMult_one L hL)
    (by norm_num) hc_le ⟨hrew.trans_le hβ₁.1, hβ₁.2⟩ hm₁ ⟨hrew.trans_le hβ₂.1, hβ₂.2⟩ hm₂

end RealMultiplicityAndUniqueness

/-! ### 5. Complex Conjugate-Pair Exclusion and Quantitative Real-Zero Repulsion -/

section ComplexBoxAndRepulsion

/-- **Conjugate symmetry of Dedekind zeta zero multiplicities**: for every number field `L` and
every `ρ : ℂ`, `heckeZeroMult 1 (conj ρ) = heckeZeroMult 1 ρ`. -/
theorem starkWidth_heckeZeroMult_conj_one
    (L : Type*) [Field L] [NumberField L] (ρ : ℂ) :
    heckeZeroMult (1 : PrimitiveRayClassCharacter L) (starRingEnd ℂ ρ) =
      heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ := by
  rw [heckeZeroMult_conj, PrimitiveRayClassCharacter.inv_one]

/-- **Conjugate-pair Hadamard kernel identity**: for any real `σ : ℝ` and non-real `ρ : ℂ`
(`ρ.im ≠ 0`), `conj ρ ≠ ρ` and
`Re ((σ - ρ)⁻¹) + Re ((σ - conj ρ)⁻¹) = 2 * (σ - ρ.re) / ((σ - ρ.re)^2 + ρ.im^2)`. -/
theorem starkWidth_conj_pair_kernel_eq (σ : ℝ) {ρ : ℂ} (him : ρ.im ≠ 0) :
    starRingEnd ℂ ρ ≠ ρ ∧
      (((σ : ℂ) - ρ)⁻¹).re + (((σ : ℂ) - starRingEnd ℂ ρ)⁻¹).re =
        2 * (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) := by
  have hne : starRingEnd ℂ ρ ≠ ρ := by
    intro heq
    have him_eq := congrArg Complex.im heq
    simp only [Complex.conj_im] at him_eq
    exact him (by linarith)
  refine ⟨hne, ?_⟩
  have hre1 : (((σ : ℂ) - ρ)⁻¹).re = (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply]
    have hsr : ((σ : ℂ) - ρ).re = σ - ρ.re := by simp
    have hsi : ((σ : ℂ) - ρ).im = -ρ.im := by simp
    rw [hsr, hsi]
    ring
  have hconj_sub : (σ : ℂ) - starRingEnd ℂ ρ = starRingEnd ℂ ((σ : ℂ) - ρ) := by
    rw [map_sub, Complex.conj_ofReal]
  have hre2 : (((σ : ℂ) - starRingEnd ℂ ρ)⁻¹).re = (((σ : ℂ) - ρ)⁻¹).re := by
    rw [hconj_sub, ← map_inv₀, Complex.conj_re]
  rw [hre2, hre1]
  ring

/-- **Exclusion of conjugate-symmetric non-real zeros from the Stark box**: if
`StarkWidthHadamardBound m logD` holds and `m (conj ρ) = m ρ`, then no non-real `ρ : ℂ`
(`ρ.im ≠ 0`) with `m ρ ≠ 0` and `ρ.re ≤ 1` can satisfy
`1 - ρ.re ≤ 1 / (8 * logD)` and `|ρ.im| ≤ 1 / (4 * logD)`. -/
theorem starkWidth_not_mem_complex_box {m : ℂ → ℕ} {logD : ℝ} {ρ : ℂ}
    (hB : StarkWidthHadamardBound m logD) (hconj : m (starRingEnd ℂ ρ) = m ρ)
    (hm : m ρ ≠ 0) (him : ρ.im ≠ 0) (hre1 : ρ.re ≤ 1) :
    ¬ (1 - ρ.re ≤ 1 / (8 * logD) ∧ |ρ.im| ≤ 1 / (4 * logD)) := by
  rintro ⟨hre_box, him_box⟩
  obtain ⟨hD1, hhad⟩ := hB
  have hD_pos : 0 < logD := lt_trans zero_lt_one hD1
  set σ : ℝ := 1 + 1 / logD
  have hσ_mem : σ ∈ Set.Ioc (1 : ℝ) 2 := by
    refine ⟨?_, ?_⟩
    · have hinv_pos : 0 < 1 / logD := one_div_pos.mpr hD_pos
      linarith
    · have hinv_le : 1 / logD ≤ 1 := (div_le_one hD_pos).mpr hD1.le
      linarith
  obtain ⟨hne_conj, hpair_eq⟩ := starkWidth_conj_pair_kernel_eq σ him
  have hhad_pair := hhad σ hσ_mem ({ρ, starRingEnd ℂ ρ} : Finset ℂ)
  rw [Finset.sum_pair hne_conj.symm, hconj, ← mul_add, hpair_eq] at hhad_pair
  set u : ℝ := (σ - ρ.re) * logD
  set v : ℝ := ρ.im * logD
  have hu_eq : u = 1 + (1 - ρ.re) * logD := by
    dsimp only [u, σ]
    field_simp [hD_pos.ne']
    ring
  have hu_lo : 1 ≤ u := by
    have hnn : 0 ≤ (1 - ρ.re) * logD := mul_nonneg (by linarith) hD_pos.le
    linarith
  have hu_hi : u ≤ 9 / 8 := by
    have hmul := mul_le_mul_of_nonneg_right hre_box hD_pos.le
    have hsimp : 1 / (8 * logD) * logD = 1 / 8 := by field_simp [hD_pos.ne']
    linarith
  have hv_sq : v ^ 2 ≤ 1 / 16 := by
    have hv_abs : |v| ≤ 1 / 4 := by
      dsimp only [v]
      rw [abs_mul, abs_of_pos hD_pos]
      have hmul := mul_le_mul_of_nonneg_right him_box hD_pos.le
      have hsimp : 1 / (4 * logD) * logD = 1 / 4 := by field_simp [hD_pos.ne']
      linarith
    have h1 : |v| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_nonneg v]
    rw [sq_abs] at h1
    linarith
  have hden_uv_pos : 0 < u ^ 2 + v ^ 2 := by nlinarith
  have hquad_gt : 3 * (u ^ 2 + v ^ 2) < 4 * u := by
    have hsos : 4 * u - 3 * u ^ 2 - 3 / 16 =
        33 / 64 + 3 * (9 / 8 - u) * (u - 5 / 24) := by ring
    nlinarith
  have hfrac_gt : (3 / 2 : ℝ) * logD < 2 * (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) := by
    have hscale : 2 * (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) =
        logD * (2 * u / (u ^ 2 + v ^ 2)) := by
      have hden_orig : 0 < (σ - ρ.re) ^ 2 + ρ.im ^ 2 := by
        have hpos_sr : 0 < σ - ρ.re := by
          have hinv_pos : 0 < 1 / logD := one_div_pos.mpr hD_pos
          linarith
        positivity
      dsimp only [u, v]
      field_simp [hD_pos.ne', hden_orig.ne', hden_uv_pos.ne']
    rw [hscale]
    have hdiv_gt : (3 / 2 : ℝ) < 2 * u / (u ^ 2 + v ^ 2) := by
      rw [lt_div_iff₀ hden_uv_pos]
      linarith
    have hmul := mul_lt_mul_of_pos_left hdiv_gt hD_pos
    linarith
  have hpole_eq : 1 / (σ - 1) + logD / 2 = (3 / 2 : ℝ) * logD := by
    have hsub : σ - 1 = 1 / logD := by ring
    rw [hsub]
    field_simp [hD_pos.ne']
    ring
  have hm_ge1 : (1 : ℝ) ≤ (m ρ : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm)
  have hpair_pos : 0 < 2 * (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) :=
    lt_trans (by positivity) hfrac_gt
  have hprod_ge :
      2 * (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) ≤
        (m ρ : ℝ) * (2 * (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2)) := by nlinarith
  linarith

/-- **Dedekind zeta exclusion of non-real zeros in the Stark box**: for any number field `L` with
`1 < [L : ℚ]`, no non-real zero `ρ` (`ρ.im ≠ 0`) of `entireHeckeL 1` lies in
`1 - ρ.re ≤ 1 / (8 * log |d_L|) ∧ |ρ.im| ≤ 1 / (4 * log |d_L|)`. -/
theorem starkWidth_heckeZeroMult_not_mem_complex_box
    (L : Type*) [Field L] [NumberField L] (hL : 1 < Module.finrank ℚ L) {ρ : ℂ}
    (hm : heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ ≠ 0) (him : ρ.im ≠ 0) :
    ¬ (1 - ρ.re ≤ 1 / (8 * Real.log ((NumberField.discr L).natAbs : ℝ)) ∧
        |ρ.im| ≤ 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ))) := by
  have hstrip := re_mem_Ioo_of_heckeZeroMult_ne_zero (1 : PrimitiveRayClassCharacter L) hm
  exact starkWidth_not_mem_complex_box
    (starkWidth_hadamardBound_heckeZeroMult_one L hL)
    (starkWidth_heckeZeroMult_conj_one L ρ) hm him hstrip.2.le

/-- **Single-point Hadamard real-zero repulsion width** `c_rep(δ) = (1 - δ) / (1 + 3 * δ)`. -/
def starkWidthRepulsionWidth (δ : ℝ) : ℝ := (1 - δ) / (1 + 3 * δ)

@[simp]
theorem starkWidth_repulsionWidth_zero : starkWidthRepulsionWidth 0 = 1 := by
  simp [starkWidthRepulsionWidth]

@[simp]
theorem starkWidth_repulsionWidth_one : starkWidthRepulsionWidth 1 = 0 := by
  simp [starkWidthRepulsionWidth]

/-- On `0 < δ < 1 / 4`, `3 / 7 < starkWidthRepulsionWidth δ < 1`. -/
theorem starkWidth_repulsionWidth_gt_three_sevenths {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    3 / 7 < starkWidthRepulsionWidth δ ∧ starkWidthRepulsionWidth δ < 1 := by
  have hden : 0 < 1 + 3 * δ := by linarith
  rw [starkWidthRepulsionWidth, lt_div_iff₀ hden, div_lt_iff₀ hden]
  exact ⟨by linarith, by linarith⟩

/-- `starkWidthRepulsionWidth` is strictly decreasing on `[0, ∞)`, hence strictly increases
toward `1` as `δ → 0⁺`. -/
theorem starkWidth_repulsionWidth_strictAntiOn :
    StrictAntiOn starkWidthRepulsionWidth (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have hdx : 0 < 1 + 3 * x := by linarith
  have hdy : 0 < 1 + 3 * y := by linarith
  rw [starkWidthRepulsionWidth, starkWidthRepulsionWidth, div_lt_div_iff₀ hdy hdx]
  nlinarith

/-- **Logarithmic Deuring–Heilbronn real-zero repulsion width**
`c_DH(δ) = (1 / 420000000) * log ((1 / 42000000000) / δ)`. -/
def starkWidthLogRepulsion (δ : ℝ) : ℝ :=
  (1 / 420000000 : ℝ) * Real.log ((1 / 42000000000 : ℝ) / δ)

/-- Positivity of `starkWidthLogRepulsion δ` whenever `0 < δ < 1 / 42000000000`. -/
theorem starkWidth_logRepulsion_pos_of_lt {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 42000000000) :
    0 < starkWidthLogRepulsion δ := by
  rw [starkWidthLogRepulsion]
  have hlog_pos := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  positivity

/-- Unbounded growth `starkWidthLogRepulsion δ → +∞` as `δ → 0⁺`. -/
theorem starkWidth_logRepulsion_tendsto_atTop :
    Filter.Tendsto starkWidthLogRepulsion (𝓝[>] (0 : ℝ)) Filter.atTop := by
  have hmul : Filter.Tendsto (fun δ : ℝ ↦ (1 / 42000000000 : ℝ) * δ⁻¹)
      (𝓝[>] (0 : ℝ)) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
  have hdiv : Filter.Tendsto (fun δ : ℝ ↦ (1 / 42000000000 : ℝ) / δ)
      (𝓝[>] (0 : ℝ)) Filter.atTop := hmul.congr fun δ ↦ by ring
  exact Filter.Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp hdiv)

/-- **Quantitative single-point Hadamard real-zero repulsion**: if `StarkWidthHadamardBound m logD`
holds and `β₀ = 1 - δ / logD` (`0 < δ < 1`) has `m (β₀ : ℂ) ≠ 0`, then any other real zero `β' < 1`
(`β' ≠ β₀`, `m (β' : ℂ) ≠ 0`) satisfies
`1 / (lam + δ) + 1 / (lam + (1 - β') * logD) < 1 / lam + 1 / 2` for every `lam ∈ (0, 1]`, and in
particular `starkWidthRepulsionWidth δ / logD < 1 - β'`. -/
theorem starkWidth_hadamard_real_repulsion {m : ℂ → ℕ} {logD δ β' : ℝ}
    (hB : StarkWidthHadamardBound m logD) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm₀ : m ((1 - δ / logD : ℝ) : ℂ) ≠ 0)
    (hβ' : β' < 1) (hne : β' ≠ 1 - δ / logD) (hm' : m (β' : ℂ) ≠ 0) :
    (∀ lam ∈ Set.Ioc (0 : ℝ) 1,
      1 / (lam + δ) + 1 / (lam + (1 - β') * logD) < 1 / lam + 1 / 2) ∧
      starkWidthRepulsionWidth δ / logD < 1 - β' := by
  obtain ⟨hD1, hhad⟩ := hB
  have hD_pos : 0 < logD := lt_trans zero_lt_one hD1
  set β₀ : ℝ := 1 - δ / logD
  set c' : ℝ := (1 - β') * logD
  have hc'_pos : 0 < c' := mul_pos (by linarith) hD_pos
  have hneC : (β' : ℂ) ≠ (β₀ : ℂ) := fun h ↦ hne (Complex.ofReal_injective h)
  have hall : ∀ lam ∈ Set.Ioc (0 : ℝ) 1,
      1 / (lam + δ) + 1 / (lam + c') < 1 / lam + 1 / 2 := by
    intro lam ⟨hlam_pos, hlam_le1⟩
    set σ : ℝ := 1 + lam / logD
    have hσ_mem : σ ∈ Set.Ioc (1 : ℝ) 2 := by
      refine ⟨?_, ?_⟩
      · have hpos : 0 < lam / logD := div_pos hlam_pos hD_pos
        linarith
      · have hle : lam / logD ≤ 1 := (div_le_one hD_pos).mpr (hlam_le1.trans hD1.le)
        linarith
    have hhad2 := hhad σ hσ_mem ({(β₀ : ℂ), (β' : ℂ)} : Finset ℂ)
    rw [Finset.sum_pair hneC.symm, starkWidth_real_kernel_eq σ β₀,
      starkWidth_real_kernel_eq σ β'] at hhad2
    have h1_eq : 1 / (σ - β₀) = logD / (lam + δ) := by
      have hsub : σ - β₀ = (lam + δ) / logD := by ring
      have hld_pos : 0 < lam + δ := by linarith
      rw [hsub]
      field_simp [hld_pos.ne', hD_pos.ne']
    have h2_eq : 1 / (σ - β') = logD / (lam + c') := by
      have hsub : σ - β' = (lam + c') / logD := by
        dsimp only [σ, c']
        field_simp [hD_pos.ne']
        ring
      have hlc_pos : 0 < lam + c' := by linarith
      rw [hsub]
      field_simp [hlc_pos.ne', hD_pos.ne']
    have hpole_eq : 1 / (σ - 1) + logD / 2 = logD * (1 / lam + 1 / 2) := by
      have hsub : σ - 1 = lam / logD := by ring
      rw [hsub]
      field_simp [hlam_pos.ne', hD_pos.ne']
    rw [h1_eq, h2_eq, hpole_eq] at hhad2
    have hm₀_ge : (1 : ℝ) ≤ (m (β₀ : ℂ) : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm₀)
    have hm'_ge : (1 : ℝ) ≤ (m (β' : ℂ) : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm')
    have ht₀ : logD / (lam + δ) ≤ (m (β₀ : ℂ) : ℝ) * (logD / (lam + δ)) := by
      have hpos : 0 < logD / (lam + δ) := div_pos hD_pos (by linarith)
      nlinarith
    have ht' : logD / (lam + c') ≤ (m (β' : ℂ) : ℝ) * (logD / (lam + c')) := by
      have hpos : 0 < logD / (lam + c') := div_pos hD_pos (by linarith)
      nlinarith
    have hsum_lt : logD * (1 / (lam + δ) + 1 / (lam + c')) < logD * (1 / lam + 1 / 2) := by
      have hrew : logD * (1 / (lam + δ) + 1 / (lam + c')) =
          logD / (lam + δ) + logD / (lam + c') := by ring
      linarith
    exact lt_of_mul_lt_mul_left hsum_lt hD_pos.le
  refine ⟨hall, ?_⟩
  have h1_ineq := hall 1 ⟨zero_lt_one, le_rfl⟩
  have h1d_pos : 0 < 1 + δ := by linarith
  have h1c_pos : 0 < 1 + c' := by linarith
  have h3d_pos : 0 < 1 + 3 * δ := by linarith
  have hrearr : 1 / (1 + c') < (1 + 3 * δ) / (2 * (1 + δ)) := by
    have hrhs : (1 : ℝ) / 1 + 1 / 2 - 1 / (1 + δ) = (1 + 3 * δ) / (2 * (1 + δ)) := by
      field_simp [h1d_pos.ne']
      ring
    linarith
  rw [div_lt_div_iff₀ h1c_pos (by positivity)] at hrearr
  have hc'_gt : starkWidthRepulsionWidth δ < c' := by
    rw [starkWidthRepulsionWidth, div_lt_iff₀ h3d_pos]
    linarith
  exact (div_lt_iff₀ hD_pos).mpr hc'_gt

/-- Specialization of single-point Hadamard real-zero repulsion to `heckeZeroMult 1`. -/
theorem starkWidth_heckeZeroMult_real_repulsion
    (L : Type*) [Field L] [NumberField L] (hL : 1 < Module.finrank ℚ L) {δ β' : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm₀ : heckeZeroMult (1 : PrimitiveRayClassCharacter L)
      ((1 - δ / Real.log ((NumberField.discr L).natAbs : ℝ) : ℝ) : ℂ) ≠ 0)
    (hβ' : β' < 1)
    (hne : β' ≠ 1 - δ / Real.log ((NumberField.discr L).natAbs : ℝ))
    (hm' : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β' : ℂ) ≠ 0) :
    starkWidthRepulsionWidth δ / Real.log ((NumberField.discr L).natAbs : ℝ) < 1 - β' :=
  (starkWidth_hadamard_real_repulsion
    (starkWidth_hadamardBound_heckeZeroMult_one L hL) hδ0 hδ1 hm₀ hβ' hne hm').2

/-- **Unbounded logarithmic Deuring–Heilbronn real-zero repulsion on `[1 / 2, 1)`**: for any number
field `L` with `1 < [L : ℚ]`, if `β₀ = 1 - δ / log |d_L|` (`0 < δ`) is a real zero of
`entireHeckeL 1` and `β' ∈ [1 / 2, 1)` (`β' ≠ β₀`) is any other real zero of `entireHeckeL 1`, then
`starkWidthLogRepulsion δ / log |d_L| ≤ 1 - β'`. -/
theorem starkWidth_deuringHeilbronn_real_repulsion
    (L : Type*) [Field L] [NumberField L] (hL : 1 < Module.finrank ℚ L) {δ β' : ℝ}
    (hδ0 : 0 < δ)
    (hm₀ : heckeZeroMult (1 : PrimitiveRayClassCharacter L)
      ((1 - δ / Real.log ((NumberField.discr L).natAbs : ℝ) : ℝ) : ℂ) ≠ 0)
    (hβ' : β' ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hne : β' ≠ 1 - δ / Real.log ((NumberField.discr L).natAbs : ℝ))
    (hm' : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β' : ℂ) ≠ 0) :
    starkWidthLogRepulsion δ / Real.log ((NumberField.discr L).natAbs : ℝ) ≤ 1 - β' := by
  set logD : ℝ := Real.log ((NumberField.discr L).natAbs : ℝ)
  have hD1 : 1 < logD := one_lt_log_natAbs_discr_of_one_lt_finrank hL
  have hD_pos : 0 < logD := lt_trans zero_lt_one hD1
  by_cases hsmall : (1 / 42000000000 : ℝ) / δ ≤ 1
  · have hlog_np := Real.log_nonpos (by positivity) hsmall
    have hrep_np : starkWidthLogRepulsion δ ≤ 0 := by
      rw [starkWidthLogRepulsion]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_np
    have hdiv_np := div_nonpos_of_nonpos_of_nonneg hrep_np hD_pos.le
    linarith [hβ'.2]
  · push Not at hsmall
    have hδ_tiny : δ < 1 / 42000000000 := (one_lt_div hδ0).mp hsmall
    set β₀ : ℝ := 1 - δ / logD
    have hβ₀_gt : 3 / 4 < β₀ := by
      have hdiv_lt : δ / logD < 1 / 4 := (div_lt_iff₀ hD_pos).mpr (by linarith)
      linarith
    have hne₁ : (β' : ℂ) ≠ (β₀ : ℂ) := fun h ↦ hne (Complex.ofReal_injective h)
    have hne₂ : (β' : ℂ) ≠ ((1 - β₀ : ℝ) : ℂ) := by
      intro h
      have heq : β' = 1 - β₀ := Complex.ofReal_injective h
      linarith [hβ'.1]
    have hDH := deuringHeilbronn_heckeL_one hm₀ hm' hne₁ hne₂
    simp only [Complex.ofReal_im, Complex.ofReal_re] at hDH
    rw [min_eq_left (by linarith [hβ'.1] : 1 - β' ≤ β')] at hDH
    set L₀ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter L) 0
    have hL₀_pos : 0 < L₀ := lt_trans zero_lt_one (one_lt_logConductorHeight _ 0)
    have hL₀_le : L₀ ≤ 7 * logD := logConductorHeight_one_zero_le_seven_mul_log_discr hL
    have h1sub_eq : 1 - β₀ = δ / logD := by ring
    have hprod_pos : 0 < (1 - β₀) * L₀ := by
      rw [h1sub_eq]
      positivity
    have hprod_le : (1 - β₀) * L₀ ≤ 7 * δ := by
      rw [h1sub_eq]
      calc (δ / logD) * L₀
          ≤ (δ / logD) * (7 * logD) := mul_le_mul_of_nonneg_left hL₀_le (by positivity)
        _ = 7 * δ := by field_simp [hD_pos.ne']
    have harg_le :
        (1 / 42000000000 : ℝ) / δ ≤ (1 / 6000000000 : ℝ) / ((1 - β₀) * L₀) := by
      have hlhs : (1 / 42000000000 : ℝ) / δ = (1 / 6000000000 : ℝ) / (7 * δ) := by ring
      rw [hlhs]
      exact div_le_div_of_nonneg_left (by positivity) hprod_pos hprod_le
    have hlog_pos : 0 < Real.log ((1 / 42000000000 : ℝ) / δ) := Real.log_pos hsmall
    have hlog_le := Real.log_le_log (by positivity) harg_le
    have hlhs :
        starkWidthLogRepulsion δ / logD =
          (1 / 60000000 : ℝ) * Real.log ((1 / 42000000000 : ℝ) / δ) / (7 * logD) := by
      rw [starkWidthLogRepulsion]
      ring
    have hnum_le := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 1 / 60000000)
    have hstep :
        starkWidthLogRepulsion δ / logD ≤
          (1 / 60000000 : ℝ) *
            Real.log ((1 / 6000000000 : ℝ) / ((1 - β₀) * L₀)) / L₀ := by
      rw [hlhs]
      calc (1 / 60000000 : ℝ) * Real.log ((1 / 42000000000 : ℝ) / δ) / (7 * logD)
          ≤ (1 / 60000000 : ℝ) * Real.log ((1 / 42000000000 : ℝ) / δ) / L₀ :=
            div_le_div_of_nonneg_left (by positivity) hL₀_pos hL₀_le
        _ ≤ (1 / 60000000 : ℝ) *
              Real.log ((1 / 6000000000 : ℝ) / ((1 - β₀) * L₀)) / L₀ :=
            div_le_div_of_nonneg_right hnum_le hL₀_pos.le
    exact hstep.trans hDH

end ComplexBoxAndRepulsion

/-! ### 6. Concrete Witnesses and Exact Sharpness of the `6 - 4 * √2` Threshold -/

section WitnessesAndSharpness

/-- **Zero-multiplicity witness**: for every `1 < logD`, `0 : ℂ → ℕ` satisfies
`StarkWidthHadamardBound 0 logD`. -/
theorem starkWidth_hadamardBound_zero {logD : ℝ} (hD : 1 < logD) :
    StarkWidthHadamardBound 0 logD := by
  refine ⟨hD, fun σ hσ S ↦ ?_⟩
  simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
  have hσ_sub : 0 < σ - 1 := by linarith [hσ.1]
  have hD_pos : 0 < logD := lt_trans zero_lt_one hD
  positivity

/-- Concrete binder-free zero-multiplicity witness at `logD = 2`. -/
theorem starkWidth_hadamardBound_zero_two : StarkWidthHadamardBound 0 2 :=
  starkWidth_hadamardBound_zero one_lt_two

/-- **Single-pole witness**: for every `1 < logD` and real `β₀ < 1`, the single simple pole
`m = 1_{β₀}` satisfies `StarkWidthHadamardBound`. -/
theorem starkWidth_hadamardBound_single_pole {logD β₀ : ℝ}
    (hD : 1 < logD) (hβ : β₀ < 1) :
    StarkWidthHadamardBound (fun ρ : ℂ ↦ if ρ = (β₀ : ℂ) then 1 else 0) logD := by
  refine ⟨hD, fun σ hσ S ↦ ?_⟩
  have hσ1 : 1 < σ := hσ.1
  have hD_pos : 0 < logD := lt_trans zero_lt_one hD
  have hsub1_pos : 0 < σ - 1 := by linarith
  by_cases hmem : (β₀ : ℂ) ∈ S
  · have hsum :
        ∑ ρ ∈ S, ((if ρ = (β₀ : ℂ) then 1 else 0 : ℕ) : ℝ) * (((σ : ℂ) - ρ)⁻¹).re =
          (((σ : ℂ) - (β₀ : ℂ))⁻¹).re := by
      rw [← Finset.add_sum_erase _ _ hmem]
      have herase :
          ∑ ρ ∈ S.erase (β₀ : ℂ),
            ((if ρ = (β₀ : ℂ) then 1 else 0 : ℕ) : ℝ) * (((σ : ℂ) - ρ)⁻¹).re = 0 := by
        refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
        have hne : ρ ≠ (β₀ : ℂ) := (Finset.mem_erase.mp hρ).1
        simp [hne]
      rw [herase, add_zero]
      simp
    rw [hsum, starkWidth_real_kernel_eq σ β₀]
    have hlt_inv := one_div_lt_one_div_of_lt hsub1_pos (by linarith : σ - 1 < σ - β₀)
    linarith
  · have hsum0 :
        ∑ ρ ∈ S, ((if ρ = (β₀ : ℂ) then 1 else 0 : ℕ) : ℝ) * (((σ : ℂ) - ρ)⁻¹).re = 0 := by
      refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
      have hne : ρ ≠ (β₀ : ℂ) := fun h ↦ hmem (h ▸ hρ)
      simp [hne]
    rw [hsum0]
    positivity

/-- Concrete binder-free single-pole witness at `logD = 2` and `β₀ = 9 / 10 ∈ [1 - 1 / 8, 1)`. -/
theorem starkWidth_hadamardBound_single_fifth_witness :
    (9 / 10 : ℝ) ∈ Set.Ico (1 - 1 / (4 * (2 : ℝ))) 1 ∧
      StarkWidthHadamardBound (fun ρ : ℂ ↦ if ρ = ((9 / 10 : ℝ) : ℂ) then 1 else 0) 2 :=
  ⟨⟨by norm_num, by norm_num⟩, starkWidth_hadamardBound_single_pole one_lt_two (by norm_num)⟩

private theorem not_isSquare_neg_three_int : ¬ IsSquare (-3 : ℤ) := fun ⟨k, hk⟩ ↦ by
  have hnn : 0 ≤ k * k := mul_self_nonneg k
  omega

private theorem isFundamentalDiscr_neg_three : Int.IsFundamentalDiscr (-3 : ℤ) := by
  rw [Int.isFundamentalDiscr_iff_forall_prime]
  refine ⟨by decide, fun p hp ⟨e, he, _⟩ ↦ ?_⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hnat : 3 = p ^ 2 * e.natAbs := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs he
  rcases Nat.eq_zero_or_pos e.natAbs with h0 | hpos
  · rw [h0, mul_zero] at hnat
    omega
  · have hge4 : 4 ≤ p ^ 2 := by nlinarith
    have hprod := le_trans hge4 (Nat.le_mul_of_pos_right _ hpos)
    omega

private theorem not_isSquare_five_int : ¬ IsSquare (5 : ℤ) := fun ⟨k, hk⟩ ↦ by
  have hnat : 5 = k.natAbs * k.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs hk
  have hlt3 : k.natAbs < 3 := by nlinarith
  interval_cases k.natAbs
  · omega
  · omega
  · omega

private theorem isFundamentalDiscr_five : Int.IsFundamentalDiscr (5 : ℤ) := by
  rw [Int.isFundamentalDiscr_iff_forall_prime]
  refine ⟨by decide, fun p hp ⟨e, he, _⟩ ↦ ?_⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hnat : 5 = p ^ 2 * e.natAbs := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs he
  rcases Nat.eq_zero_or_pos e.natAbs with h0 | hpos
  · rw [h0, mul_zero] at hnat
    omega
  · by_cases hp3 : 3 ≤ p
    · have hprod := le_trans (by nlinarith : 9 ≤ p ^ 2) (Nat.le_mul_of_pos_right _ hpos)
      omega
    · have hp_eq2 : p = 2 := by omega
      rw [hp_eq2] at hnat
      omega

private theorem discr_quadraticAlgebra_of_isFundamentalDiscr {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare D)] :
    NumberField.discr (QuadraticAlgebra ℚ (D : ℚ) 0) = D := by
  have hmod := hD.emod_four_eq_zero_or_one
  let O := TauCeti.QuadraticOrder.numberFieldOrder D hmod
  have hmax := (TauCeti.QuadraticOrder.numberFieldOrder_eq_maximal_iff D hmod).mpr hD
  have hidx : O.index = 1 := O.index_eq_one_iff.mpr hmax
  have hdisc := O.discr_eq_index_sq_mul
  rw [TauCeti.QuadraticOrder.numberFieldOrder_discr, hidx] at hdisc
  simpa using hdisc.symm

/-- **Concrete imaginary quadratic witness `ℚ(√(-3))`** (`|d| = 3`, minimal among number fields
of degree `> 1`): `[L : ℚ] = 2`, `|d_L| = 3`, `2 < 3 * log 3`, and `StarkWidthHadamardBound`. -/
theorem starkWidth_quadratic_witness_neg_three :
    ∃ (L : Type) (hF : Field L) (hNF : @NumberField L hF),
      Module.finrank ℚ L = 2 ∧ (@NumberField.discr L hF hNF).natAbs = 3 ∧
        (2 : ℝ) < 3 * Real.log 3 ∧
        StarkWidthHadamardBound (heckeZeroMult (1 : PrimitiveRayClassCharacter L))
          (Real.log 3) := by
  have hFact : Fact (¬ IsSquare (-3 : ℤ)) := ⟨not_isSquare_neg_three_int⟩
  let L := QuadraticAlgebra ℚ ((-3 : ℤ) : ℚ) 0
  have hdeg : Module.finrank ℚ L = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hnat : (NumberField.discr L).natAbs = 3 := by
    rw [discr_quadraticAlgebra_of_isFundamentalDiscr isFundamentalDiscr_neg_three]
    rfl
  have hgt1 : 1 < Module.finrank ℚ L := by omega
  have hmink := starkWidth_finrank_lt_three_mul_log_discr L hgt1
  have hhad := starkWidth_hadamardBound_heckeZeroMult_one L hgt1
  rw [hdeg, hnat] at hmink
  rw [hnat] at hhad
  exact ⟨L, inferInstance, inferInstance, hdeg, hnat, by simpa using hmink, hhad⟩

/-- **Concrete real quadratic witness `ℚ(√5)`** (`d = 5`, minimal among real quadratic fields):
`[L : ℚ] = 2`, `|d_L| = 5`, `2 < 3 * log 5`, and `StarkWidthHadamardBound` holds. -/
theorem starkWidth_quadratic_witness_five :
    ∃ (L : Type) (hF : Field L) (hNF : @NumberField L hF),
      Module.finrank ℚ L = 2 ∧ (@NumberField.discr L hF hNF).natAbs = 5 ∧
        (2 : ℝ) < 3 * Real.log 5 ∧
        StarkWidthHadamardBound (heckeZeroMult (1 : PrimitiveRayClassCharacter L))
          (Real.log 5) := by
  have hFact : Fact (¬ IsSquare (5 : ℤ)) := ⟨not_isSquare_five_int⟩
  let L := QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0
  have hdeg : Module.finrank ℚ L = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hnat : (NumberField.discr L).natAbs = 5 := by
    rw [discr_quadraticAlgebra_of_isFundamentalDiscr isFundamentalDiscr_five]
    rfl
  have hgt1 : 1 < Module.finrank ℚ L := by omega
  have hmink := starkWidth_finrank_lt_three_mul_log_discr L hgt1
  have hhad := starkWidth_hadamardBound_heckeZeroMult_one L hgt1
  rw [hdeg, hnat] at hmink
  rw [hnat] at hhad
  exact ⟨L, inferInstance, inferInstance, hdeg, hnat, by simpa using hmink, hhad⟩

/-- **Sharpness of `1 < [L : ℚ]` in Minkowski's degree bound**: for `L = ℚ`, `[ℚ : ℚ] = 1` and
`|d_ℚ| = 1`, so `4 * log |d_ℚ| = 0 < 1 = [ℚ : ℚ]`. -/
theorem starkWidth_rat_minkowski_sharp :
    Module.finrank ℚ ℚ = 1 ∧
      (NumberField.discr ℚ).natAbs = 1 ∧
      4 * Real.log ((NumberField.discr ℚ).natAbs : ℝ) < (Module.finrank ℚ ℚ : ℝ) := by
  have hdeg : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hnat : (NumberField.discr ℚ).natAbs = 1 := by
    rw [NumberField.discr_rat]
    rfl
  refine ⟨hdeg, hnat, ?_⟩
  rw [hdeg, hnat, Nat.cast_one, Real.log_one, mul_zero]
  norm_num

/-- **Exact algebraic sharpness of `starkWidthThresh = 6 - 4 * √2`**: for every `0 < logD`, every
`c ∈ (6 - 4 * √2, 6 + 4 * √2)`, and every `σ > 1`, the two-zero Hadamard sum satisfies
`2 / (σ - (1 - c / logD)) < 1 / (σ - 1) + logD / 2`. -/
theorem starkWidth_two_zero_lt_of_gt_thresh {logD c σ : ℝ}
    (hD : 0 < logD) (hc_lo : starkWidthThresh < c) (hc_hi : c < 6 + 4 * Real.sqrt 2)
    (hσ : 1 < σ) :
    2 / (σ - (1 - c / logD)) < 1 / (σ - 1) + logD / 2 := by
  have hc_pos : 0 < c := lt_trans starkWidth_thresh_pos hc_lo
  set lam : ℝ := (σ - 1) * logD
  have hlam_pos : 0 < lam := mul_pos (by linarith) hD
  have hlc_pos : 0 < lam + c := by linarith
  have hdisc_neg : c ^ 2 - 12 * c + 4 < 0 := by
    rw [← starkWidth_discriminant_factor c]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hc_lo) (sub_pos.mpr hc_hi)
  have hquad_pos : 0 < lam ^ 2 + (c - 2) * lam + 2 * c := by
    have hcomp : lam ^ 2 + (c - 2) * lam + 2 * c =
        (lam - (1 - c / 2)) ^ 2 - (c ^ 2 - 12 * c + 4) / 4 := by ring
    nlinarith [sq_nonneg (lam - (1 - c / 2))]
  have hlhs_eq : 2 / (σ - (1 - c / logD)) = logD * (2 / (lam + c)) := by
    have hsub : σ - (1 - c / logD) = (lam + c) / logD := by
      dsimp only [lam]
      field_simp [hD.ne']
      ring
    rw [hsub]
    field_simp [hlc_pos.ne', hD.ne']
  have hrhs_eq : 1 / (σ - 1) + logD / 2 = logD * (1 / lam + 1 / 2) := by
    have hsub1 : 0 < σ - 1 := by linarith
    dsimp only [lam]
    field_simp [hsub1.ne', hD.ne']
  have hdiff : (1 / lam + 1 / 2) - 2 / (lam + c) =
      (lam ^ 2 + (c - 2) * lam + 2 * c) / (2 * lam * (lam + c)) := by
    field_simp [hlam_pos.ne', hlc_pos.ne']
    ring
  have hquot_pos := div_pos hquad_pos (by positivity : 0 < 2 * lam * (lam + c))
  rw [hlhs_eq, hrhs_eq]
  exact mul_lt_mul_of_pos_left (by linarith) hD

/-- Explicit sharpness specialization at `c = 1 > 6 - 4 * √2` and `c = 1 / 2 > 6 - 4 * √2` for
every `0 < logD` and `σ ∈ (1, 2]`. -/
theorem starkWidth_two_zero_lt_at_one {logD σ : ℝ}
    (hD : 0 < logD) (hσ : σ ∈ Set.Ioc (1 : ℝ) 2) :
    2 / (σ - (1 - 1 / logD)) < 1 / (σ - 1) + logD / 2 ∧
      2 / (σ - (1 - 1 / (2 * logD))) < 1 / (σ - 1) + logD / 2 := by
  have hb := starkWidth_thresh_bounds
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨starkWidth_two_zero_lt_of_gt_thresh hD (by linarith) (by linarith) hσ.1, ?_⟩
  have hrew : 1 - (1 / 2 : ℝ) / logD = 1 - 1 / (2 * logD) := by ring
  rw [← hrew]
  exact starkWidth_two_zero_lt_of_gt_thresh hD (by linarith) (by linarith) hσ.1

/-- **Double-pole sharpness counterexample**: for every `1 < logD` and every
`c ∈ (6 - 4 * √2, 6 + 4 * √2)`, `m = 2 * 1_{1 - c / logD}` satisfies `StarkWidthHadamardBound`,
proving that `6 - 4 * √2` is the exact algebraic threshold of single-point Hadamard positivity. -/
theorem starkWidth_hadamardBound_double_pole_of_gt_thresh {logD c : ℝ}
    (hD : 1 < logD) (hc_lo : starkWidthThresh < c) (hc_hi : c < 6 + 4 * Real.sqrt 2) :
    StarkWidthHadamardBound
      (fun ρ : ℂ ↦ if ρ = ((1 - c / logD : ℝ) : ℂ) then 2 else 0) logD := by
  have hD_pos : 0 < logD := lt_trans zero_lt_one hD
  set β₀ : ℝ := 1 - c / logD
  refine ⟨hD, fun σ hσ S ↦ ?_⟩
  by_cases hmem : (β₀ : ℂ) ∈ S
  · have hsum :
        ∑ ρ ∈ S, ((if ρ = (β₀ : ℂ) then 2 else 0 : ℕ) : ℝ) * (((σ : ℂ) - ρ)⁻¹).re =
          2 * (((σ : ℂ) - (β₀ : ℂ))⁻¹).re := by
      rw [← Finset.add_sum_erase _ _ hmem]
      have herase :
          ∑ ρ ∈ S.erase (β₀ : ℂ),
            ((if ρ = (β₀ : ℂ) then 2 else 0 : ℕ) : ℝ) * (((σ : ℂ) - ρ)⁻¹).re = 0 := by
        refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
        have hne : ρ ≠ (β₀ : ℂ) := (Finset.mem_erase.mp hρ).1
        simp [hne]
      rw [herase, add_zero]
      simp
    rw [hsum, starkWidth_real_kernel_eq σ β₀]
    have hmul : (2 : ℝ) * (1 / (σ - β₀)) = 2 / (σ - β₀) := by ring
    rw [hmul]
    exact starkWidth_two_zero_lt_of_gt_thresh hD_pos hc_lo hc_hi hσ.1
  · have hsum0 :
        ∑ ρ ∈ S, ((if ρ = (β₀ : ℂ) then 2 else 0 : ℕ) : ℝ) * (((σ : ℂ) - ρ)⁻¹).re = 0 := by
      refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
      have hne : ρ ≠ (β₀ : ℂ) := fun h ↦ hmem (h ▸ hρ)
      simp [hne]
    rw [hsum0]
    have hsub1 : 0 < σ - 1 := by linarith [hσ.1]
    positivity

/-- Concrete binder-free double-pole sharpness witness at `c = 1` and `logD = 2` (`β₀ = 1 / 2`). -/
theorem starkWidth_hadamardBound_double_pole_one_witness :
    StarkWidthHadamardBound
      (fun ρ : ℂ ↦ if ρ = ((1 / 2 : ℝ) : ℂ) then 2 else 0) 2 := by
  have hb := starkWidth_thresh_bounds
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hgen := starkWidth_hadamardBound_double_pole_of_gt_thresh (logD := 2) (c := 1)
    one_lt_two (by linarith) (by linarith)
  have hrew : ((1 - (1 : ℝ) / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    congr 1
    norm_num
  rwa [hrew] at hgen

end WitnessesAndSharpness

end NumberField.StarkLagarias

end

end
