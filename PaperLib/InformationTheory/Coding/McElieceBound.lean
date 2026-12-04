module

public import PaperLib.InformationTheory.Coding.JohnsonElias

import PaperLib.InformationTheory.Coding.BinaryMacWilliams

/-!
# Delsarte Dual LP Weak Duality and the McEliece–Tietäväinen Binary Coding Bound

This module develops Delsarte's dual linear programming upper bound for the Hamming scheme and
proves the degree-`3` McEliece–Tietäväinen linear programming bound for binary codes with minimum
distance near half the block length (`2 * d ≤ n`):

1. **Dual Hamming linear programming weak duality**: the Krawtchouk polynomial combination
   `InformationTheory.dualHammingLPPoly`, the dual feasibility predicate
   `InformationTheory.IsDualHammingLPFeasible`, weak duality against
   `TauCeti.IsHammingLPFeasible`, and upper bounds on `TauCeti.hammingLPBound` and
   `TauCeti.maxHammingCodeCard`.
2. **McEliece–Tietäväinen degree-`3` test polynomial and Krawtchouk expansion**: the shift
   parameter `InformationTheory.mcelieceShift`, the cubic test polynomial
   `InformationTheory.mcelieceTestPoly`, its Krawtchouk basis coefficients
   `InformationTheory.mcelieceCoeff`, exact four-term expansion over binary Krawtchouk polynomials
   (`InformationTheory.mcelieceTestPoly_eq_krawtchouk_linear_combination`), nonpositivity on
   `[d, n]`, and positivity/nonnegativity of the four Krawtchouk coefficients.
3. **Finite-length and asymptotic McEliece–Tietäväinen bounds**: upper bounds on
   `TauCeti.hammingLPBound 2 n d`, `TauCeti.maxHammingCodeCard 2 n d`
   (`InformationTheory.maxHammingCodeCard_mceliece_le`), arbitrary finite binary codes
   (`InformationTheory.card_mceliece_le`), and the square-root window asymptotic bound
   (`InformationTheory.maxHammingCodeCard_mceliece_asymptotic`) yielding
   `A_2(n, d) ≤ (1 + ε) n (n - 2d + 2)` whenever `n - 2d ≤ δ √n`.
4. **Base-case recovery and hypothesis-sharpness witnesses**: recovery of the boundary binary
   Plotkin bound `A_2(2d, d) ≤ 4d` at `z_d = 0`, exact attainment `A_2(4, 2) = 8` and
   `LP_2(4, 2) = 8`, an odd-length specialization `A_2(2d + 1, d)` instantiated at `(n, d) = (9, 4)`
   (`A_2(9, 4) ≤ 28`), and explicit failure witnesses when `2 * d ≤ n` or the positive-denominator
   condition is omitted.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `InformationTheory.dualHammingLPPoly`, `InformationTheory.dualHammingLPPoly_def`,
  `InformationTheory.dualHammingLPPoly_apply`, `InformationTheory.IsDualHammingLPFeasible`,
  `InformationTheory.isDualHammingLPFeasible_def`, `InformationTheory.isDualHammingLPFeasible_iff`,
  `InformationTheory.sum_le_of_isHammingLPFeasible_of_isDualHammingLPFeasible`,
  `InformationTheory.hammingLPBound_le_of_isDualHammingLPFeasible`,
  `InformationTheory.maxHammingCodeCard_le_of_isDualHammingLPFeasible`.
* `InformationTheory.mcelieceShift`, `InformationTheory.mcelieceShift_def`,
  `InformationTheory.mcelieceShift_nonneg`, `InformationTheory.mcelieceTestPoly`,
  `InformationTheory.mcelieceTestPoly_def`, `InformationTheory.mcelieceTestPoly_apply`,
  `InformationTheory.mcelieceTestPoly_zero`, `InformationTheory.mcelieceTestPoly_nonpos`,
  `InformationTheory.mcelieceCoeff`, `InformationTheory.mcelieceCoeff_def`,
  `InformationTheory.mcelieceCoeff_zero`, `InformationTheory.mcelieceCoeff_one`,
  `InformationTheory.mcelieceCoeff_two`, `InformationTheory.mcelieceCoeff_three`,
  `InformationTheory.mcelieceCoeff_add_four`,
  `InformationTheory.mcelieceTestPoly_eq_krawtchouk_linear_combination`,
  `InformationTheory.mcelieceCoeff_three_pos`, `InformationTheory.mcelieceCoeff_two_eq_div`,
  `InformationTheory.mcelieceCoeff_two_nonneg`, `InformationTheory.mcelieceCoeff_one_nonneg`,
  `InformationTheory.mcelieceCoeff_zero_eq_div`, `InformationTheory.mcelieceCoeff_zero_pos`,
  `InformationTheory.isDualHammingLPFeasible_mcelieceCoeff`.
* `InformationTheory.hammingLPBound_mceliece_le`,
  `InformationTheory.maxHammingCodeCard_mceliece_le`,
  `InformationTheory.maxHammingCodeCard_mceliece_le_two_mul`,
  `InformationTheory.card_mceliece_le`,
  `InformationTheory.maxHammingCodeCard_mceliece_asymptotic`.
* `InformationTheory.hammingLPBound_two_mul_le`,
  `InformationTheory.maxHammingCodeCard_two_mul_le`,
  `InformationTheory.maxHammingCodeCard_two_four_two`,
  `InformationTheory.hammingLPBound_two_four_two`,
  `InformationTheory.maxHammingCodeCard_two_mul_add_one_le`,
  `InformationTheory.maxHammingCodeCard_two_nine_four_le`,
  `InformationTheory.not_mceliece_bound_of_gt_half_length_witness`,
  `InformationTheory.not_mceliece_bound_of_nonpos_denom_witness`.
-/

namespace InformationTheory

open Finset

/-! ### 1. Dual Hamming linear programming weak duality -/

section DualHammingLP

/-- The Krawtchouk linear combination `f(x) = ∑_{k = 0}^n α_k K_k^{(q, n)}(x)` associated with a
dual coefficient vector `α : Fin (n + 1) → ℝ` in the `q`-ary Hamming scheme of length `n`. -/
public def dualHammingLPPoly (q n : ℕ) (α : Fin (n + 1) → ℝ) (x : ℕ) : ℝ :=
  ∑ k : Fin (n + 1), α k * (TauCeti.krawtchouk q n k.1 x : ℝ)

/-- Unapplied definitional form of `InformationTheory.dualHammingLPPoly`. -/
public theorem dualHammingLPPoly_def (q n : ℕ) (α : Fin (n + 1) → ℝ) :
    dualHammingLPPoly q n α =
      fun x ↦ ∑ k : Fin (n + 1), α k * (TauCeti.krawtchouk q n k.1 x : ℝ) := by
  rfl

@[simp, grind =]
public theorem dualHammingLPPoly_apply (q n : ℕ) (α : Fin (n + 1) → ℝ) (x : ℕ) :
    dualHammingLPPoly q n α x =
      ∑ k : Fin (n + 1), α k * (TauCeti.krawtchouk q n k.1 x : ℝ) := by
  rfl

/-- Dual feasibility predicate for Delsarte's Hamming linear program with parameters `(q, n, d)`:
a Krawtchouk coefficient vector `α : Fin (n + 1) → ℝ` has `0 < α 0`, nonnegative entries `0 ≤ α k`,
and nonpositive Krawtchouk combination `dualHammingLPPoly q n α i ≤ 0` on all nonzero distances
`i ∈ {1, …, n}` satisfying `d ≤ i`. -/
public def IsDualHammingLPFeasible (q n d : ℕ) (α : Fin (n + 1) → ℝ) : Prop :=
  0 < α 0 ∧
    (∀ k : Fin (n + 1), 0 ≤ α k) ∧
    (∀ i : Fin (n + 1), 1 ≤ i.1 → d ≤ i.1 → dualHammingLPPoly q n α i.1 ≤ 0)

/-- Definitional form of `InformationTheory.IsDualHammingLPFeasible`. -/
public theorem isDualHammingLPFeasible_def (q n d : ℕ) (α : Fin (n + 1) → ℝ) :
    IsDualHammingLPFeasible q n d α =
      (0 < α 0 ∧
        (∀ k : Fin (n + 1), 0 ≤ α k) ∧
        (∀ i : Fin (n + 1), 1 ≤ i.1 → d ≤ i.1 → dualHammingLPPoly q n α i.1 ≤ 0)) := by
  rfl

/-- Characterization of `InformationTheory.IsDualHammingLPFeasible`. -/
public theorem isDualHammingLPFeasible_iff {q n d : ℕ} {α : Fin (n + 1) → ℝ} :
    IsDualHammingLPFeasible q n d α ↔
      0 < α 0 ∧
        (∀ k : Fin (n + 1), 0 ≤ α k) ∧
        (∀ i : Fin (n + 1), 1 ≤ i.1 → d ≤ i.1 → dualHammingLPPoly q n α i.1 ≤ 0) := by
  rfl

/-- **Weak duality for the Hamming linear program**: every primal-feasible vector `B` and
dual-feasible Krawtchouk vector `α` satisfy `∑ i, B i ≤ dualHammingLPPoly q n α 0 / α 0`. -/
public theorem sum_le_of_isHammingLPFeasible_of_isDualHammingLPFeasible {q n d : ℕ}
    {B α : Fin (n + 1) → ℝ} (hB : TauCeti.IsHammingLPFeasible q n d B)
    (hα : IsDualHammingLPFeasible q n d α) :
    ∑ i : Fin (n + 1), B i ≤ dualHammingLPPoly q n α 0 / α 0 := by
  obtain ⟨hB0, hBvan, hBnonneg, hBdual⟩ := TauCeti.isHammingLPFeasible_iff.mp hB
  obtain ⟨hα0, hαnonneg, hαneg⟩ := isDualHammingLPFeasible_iff.mp hα
  have hprimal :
      ∑ i : Fin (n + 1), B i * dualHammingLPPoly q n α i.1 ≤ dualHammingLPPoly q n α 0 := by
    rw [← Finset.add_sum_erase univ _ (mem_univ (0 : Fin (n + 1)))]
    have h0 : B 0 * dualHammingLPPoly q n α (0 : Fin (n + 1)).1 = dualHammingLPPoly q n α 0 := by
      rw [hB0, one_mul, Fin.val_zero]
    have herase :
        ∑ i ∈ univ.erase (0 : Fin (n + 1)), B i * dualHammingLPPoly q n α i.1 ≤ 0 := by
      refine sum_nonpos fun i hi ↦ ?_
      have hi_ne : i ≠ 0 := ne_of_mem_erase hi
      have hi1 : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hi_ne)
      rcases lt_or_ge i.1 d with hid | hdi
      · simp [hBvan i hi1 hid]
      · exact mul_nonpos_of_nonneg_of_nonpos (hBnonneg i) (hαneg i hi1 hdi)
    linarith
  have hdual :
      α 0 * ∑ i : Fin (n + 1), B i ≤
        ∑ i : Fin (n + 1), B i * dualHammingLPPoly q n α i.1 := by
    calc α 0 * ∑ i : Fin (n + 1), B i
        = α 0 * ∑ i : Fin (n + 1), B i * (TauCeti.krawtchouk q n (0 : Fin (n + 1)).1 i.1 : ℝ) := by
          simp [TauCeti.krawtchouk_zero]
      _ ≤ ∑ k : Fin (n + 1),
            α k * ∑ i : Fin (n + 1), B i * (TauCeti.krawtchouk q n k.1 i.1 : ℝ) :=
          single_le_sum (fun k _ ↦ mul_nonneg (hαnonneg k) (hBdual k)) (mem_univ 0)
      _ = ∑ i : Fin (n + 1), B i * dualHammingLPPoly q n α i.1 := by
          simp_rw [dualHammingLPPoly_apply, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ by ring
  exact (le_div_iff₀ hα0).mpr (by linarith)

/-- **Dual Hamming LP upper bound on `hammingLPBound`**: whenever `1 ≤ q` and `α` is dual-LP
feasible for `(q, n, d)`, `TauCeti.hammingLPBound q n d ≤ dualHammingLPPoly q n α 0 / α 0`. -/
public theorem hammingLPBound_le_of_isDualHammingLPFeasible {q n d : ℕ} (hq : 1 ≤ q)
    {α : Fin (n + 1) → ℝ} (hα : IsDualHammingLPFeasible q n d α) :
    TauCeti.hammingLPBound q n d ≤ dualHammingLPPoly q n α 0 / α 0 := by
  obtain ⟨B₀, hB₀, -⟩ := TauCeti.exists_sum_eq_hammingLPBound hq n d
  rw [TauCeti.hammingLPBound_def]
  refine csSup_le ⟨∑ i, B₀ i, B₀, hB₀, rfl⟩ ?_
  rintro _ ⟨B, hB, rfl⟩
  exact sum_le_of_isHammingLPFeasible_of_isDualHammingLPFeasible hB hα

/-- **Delsarte dual LP bound on `maxHammingCodeCard`**: whenever `1 ≤ q` and `α` is dual-LP
feasible for `(q, n, d)`,
`(TauCeti.maxHammingCodeCard q n d : ℝ) ≤ dualHammingLPPoly q n α 0 / α 0`. -/
public theorem maxHammingCodeCard_le_of_isDualHammingLPFeasible {q n d : ℕ} (hq : 1 ≤ q)
    {α : Fin (n + 1) → ℝ} (hα : IsDualHammingLPFeasible q n d α) :
    (TauCeti.maxHammingCodeCard q n d : ℝ) ≤ dualHammingLPPoly q n α 0 / α 0 :=
  (TauCeti.maxHammingCodeCard_le_hammingLPBound hq n d).trans
    (hammingLPBound_le_of_isDualHammingLPFeasible hq hα)

end DualHammingLP

/-! ### 2. McEliece–Tietäväinen degree-`3` test polynomial and Krawtchouk basis expansion -/

section McEliecePolynomial

/-- The shift parameter `b = n / ((n - 2d) + 1)` in the McEliece–Tietäväinen degree-`3` dual-LP
test polynomial, where `n - 2 * d` is natural-number subtraction. -/
public noncomputable def mcelieceShift (n d : ℕ) : ℝ :=
  (n : ℝ) / (((n - 2 * d : ℕ) : ℝ) + 1)

/-- Definitional expansion of `InformationTheory.mcelieceShift`. -/
public theorem mcelieceShift_def (n d : ℕ) :
    mcelieceShift n d = (n : ℝ) / (((n - 2 * d : ℕ) : ℝ) + 1) := by
  rfl

/-- Nonnegativity of `InformationTheory.mcelieceShift`. -/
public theorem mcelieceShift_nonneg (n d : ℕ) : 0 ≤ mcelieceShift n d := by
  rw [mcelieceShift_def]
  positivity

/-- The McEliece–Tietäväinen degree-`3` dual-LP test polynomial
`β(x) = ((n - 2x) - z_d) * ((n - 2x) + b)^2` with `z_d = n - 2d` and `b = mcelieceShift n d`. -/
public noncomputable def mcelieceTestPoly (n d x : ℕ) : ℝ :=
  ((n - 2 * x : ℝ) - (n - 2 * d : ℕ)) * ((n - 2 * x : ℝ) + mcelieceShift n d) ^ 2

/-- Unapplied definitional form of `InformationTheory.mcelieceTestPoly`. -/
public theorem mcelieceTestPoly_def (n d : ℕ) :
    mcelieceTestPoly n d =
      fun (x : ℕ) ↦
        ((n - 2 * x : ℝ) - (n - 2 * d : ℕ)) * ((n - 2 * x : ℝ) + mcelieceShift n d) ^ 2 := by
  rfl

@[simp, grind =]
public theorem mcelieceTestPoly_apply (n d x : ℕ) :
    mcelieceTestPoly n d x =
      ((n - 2 * x : ℝ) - (n - 2 * d : ℕ)) * ((n - 2 * x : ℝ) + mcelieceShift n d) ^ 2 := by
  rfl

/-- Closed-form evaluation of `mcelieceTestPoly n d` at `x = 0`:
`β(0) = n^2 * (n - z_d) * (z_d + 2)^2 / (z_d + 1)^2`. -/
public theorem mcelieceTestPoly_zero (n d : ℕ) :
    mcelieceTestPoly n d 0 =
      (n : ℝ) ^ 2 * ((n : ℝ) - (n - 2 * d : ℕ)) * (((n - 2 * d : ℕ) : ℝ) + 2) ^ 2 /
        (((n - 2 * d : ℕ) : ℝ) + 1) ^ 2 := by
  rw [mcelieceTestPoly_apply, mcelieceShift_def]
  have hpos : (((n - 2 * d : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- Whenever `2 * d ≤ n` and `d ≤ x`, the test polynomial `mcelieceTestPoly n d x` is nonpositive
because the linear factor `(n - 2x) - (n - 2d) = 2(d - x)` is nonpositive and the quadratic factor
is a square. -/
theorem mcelieceTestPoly_nonpos {n d x : ℕ} (hd : 2 * d ≤ n) (hx : d ≤ x) :
    mcelieceTestPoly n d x ≤ 0 := by
  rw [mcelieceTestPoly_apply, Nat.cast_sub hd]
  push_cast
  have hlin : (n : ℝ) - 2 * (x : ℝ) - ((n : ℝ) - 2 * (d : ℝ)) ≤ 0 := by
    have hdx : (d : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    linarith
  exact mul_nonpos_of_nonpos_of_nonneg hlin (sq_nonneg _)

/-- The binary Krawtchouk basis coefficients `β_k` of `mcelieceTestPoly n d` for `k : ℕ`
(vanishing for `k ≥ 4`). -/
noncomputable def mcelieceCoeff (n d : ℕ) : ℕ → ℝ
  | 0 => (n : ℝ) * (2 * mcelieceShift n d - (n - 2 * d : ℕ)) -
      mcelieceShift n d ^ 2 * (n - 2 * d : ℕ)
  | 1 => 3 * (n : ℝ) - 2 + mcelieceShift n d ^ 2 - 2 * mcelieceShift n d * (n - 2 * d : ℕ)
  | 2 => 2 * (2 * mcelieceShift n d - (n - 2 * d : ℕ))
  | 3 => 6
  | _ + 4 => 0

/-- Definitional expansion of `InformationTheory.mcelieceCoeff`. -/
theorem mcelieceCoeff_def (n d k : ℕ) :
    mcelieceCoeff n d k =
      match k with
      | 0 => (n : ℝ) * (2 * mcelieceShift n d - (n - 2 * d : ℕ)) -
          mcelieceShift n d ^ 2 * (n - 2 * d : ℕ)
      | 1 => 3 * (n : ℝ) - 2 + mcelieceShift n d ^ 2 - 2 * mcelieceShift n d * (n - 2 * d : ℕ)
      | 2 => 2 * (2 * mcelieceShift n d - (n - 2 * d : ℕ))
      | 3 => 6
      | _ + 4 => 0 := by
  rfl

@[simp, grind =]
theorem mcelieceCoeff_zero (n d : ℕ) :
    mcelieceCoeff n d 0 =
      (n : ℝ) * (2 * mcelieceShift n d - (n - 2 * d : ℕ)) -
        mcelieceShift n d ^ 2 * (n - 2 * d : ℕ) := by
  rfl

@[simp, grind =]
theorem mcelieceCoeff_one (n d : ℕ) :
    mcelieceCoeff n d 1 =
      3 * (n : ℝ) - 2 + mcelieceShift n d ^ 2 - 2 * mcelieceShift n d * (n - 2 * d : ℕ) := by
  rfl

@[simp, grind =]
theorem mcelieceCoeff_two (n d : ℕ) :
    mcelieceCoeff n d 2 = 2 * (2 * mcelieceShift n d - (n - 2 * d : ℕ)) := by
  rfl

@[simp, grind =]
theorem mcelieceCoeff_three (n d : ℕ) : mcelieceCoeff n d 3 = 6 := by
  rfl

@[simp, grind =]
theorem mcelieceCoeff_add_four (n d k : ℕ) : mcelieceCoeff n d (k + 4) = 0 := by
  rfl

private lemma mcelieceCoeff_eq_zero_of_lt {n d k : ℕ} (hk : 3 < k) : mcelieceCoeff n d k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp [Nat.add_comm 4 m]

/-- **Exact binary Krawtchouk basis expansion of the McEliece–Tietäväinen test polynomial**:
for every `x ≤ n`, `β(x) = β₀ K₀(x) + β₁ K₁(x) + β₂ K₂(x) + β₃ K₃(x)`. -/
theorem mcelieceTestPoly_eq_krawtchouk_linear_combination {n x : ℕ} (d : ℕ) (hx : x ≤ n) :
    mcelieceTestPoly n d x =
      mcelieceCoeff n d 0 * (TauCeti.krawtchouk 2 n 0 x : ℝ) +
        mcelieceCoeff n d 1 * (TauCeti.krawtchouk 2 n 1 x : ℝ) +
        mcelieceCoeff n d 2 * (TauCeti.krawtchouk 2 n 2 x : ℝ) +
        mcelieceCoeff n d 3 * (TauCeti.krawtchouk 2 n 3 x : ℝ) := by
  have hk0 : (TauCeti.krawtchouk 2 n 0 x : ℝ) = 1 := by
    exact_mod_cast TauCeti.krawtchouk_two_zero n x
  have hk1 : (TauCeti.krawtchouk 2 n 1 x : ℝ) = (n : ℝ) - 2 * (x : ℝ) := by
    exact_mod_cast TauCeti.krawtchouk_two_one hx
  have hk2 : 2 * (TauCeti.krawtchouk 2 n 2 x : ℝ) = ((n : ℝ) - 2 * (x : ℝ)) ^ 2 - n := by
    exact_mod_cast TauCeti.two_mul_krawtchouk_two_two hx
  have hk3 : 6 * (TauCeti.krawtchouk 2 n 3 x : ℝ) =
      ((n : ℝ) - 2 * (x : ℝ)) ^ 3 - (3 * (n : ℝ) - 2) * ((n : ℝ) - 2 * (x : ℝ)) := by
    exact_mod_cast TauCeti.six_mul_krawtchouk_two_three hx
  rw [mcelieceTestPoly_apply, mcelieceCoeff_zero, mcelieceCoeff_one, mcelieceCoeff_two,
    mcelieceCoeff_three, hk0, hk1,
    show (2 * (2 * mcelieceShift n d - (n - 2 * d : ℕ))) * (TauCeti.krawtchouk 2 n 2 x : ℝ) =
      (2 * mcelieceShift n d - (n - 2 * d : ℕ)) * (2 * (TauCeti.krawtchouk 2 n 2 x : ℝ)) by ring,
    hk2, hk3]
  ring

/-- The degree-`3` Krawtchouk coefficient `β₃ = 6` is strictly positive. -/
theorem mcelieceCoeff_three_pos (n d : ℕ) : 0 < mcelieceCoeff n d 3 := by
  simp

/-- Rational form of the degree-`2` Krawtchouk coefficient `β₂`. -/
theorem mcelieceCoeff_two_eq_div (n d : ℕ) :
    mcelieceCoeff n d 2 =
      2 * (2 * (n : ℝ) - (n - 2 * d : ℕ) * (((n - 2 * d : ℕ) : ℝ) + 1)) /
        (((n - 2 * d : ℕ) : ℝ) + 1) := by
  rw [mcelieceCoeff_two, mcelieceShift_def]
  have hpos : (((n - 2 * d : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos]

/-- Nonnegativity of `β₂`: whenever `z_d * (z_d + 1) ≤ 2 * n` (with `z_d = n - 2d`),
`0 ≤ mcelieceCoeff n d 2`. -/
theorem mcelieceCoeff_two_nonneg {n d : ℕ} (h : (n - 2 * d) * (n - 2 * d + 1) ≤ 2 * n) :
    0 ≤ mcelieceCoeff n d 2 := by
  rw [mcelieceCoeff_two_eq_div]
  have hR : ((n - 2 * d : ℕ) : ℝ) * (((n - 2 * d : ℕ) : ℝ) + 1) ≤ 2 * (n : ℝ) := by
    exact_mod_cast h
  exact div_nonneg (by linarith) (by positivity)

/-- Nonnegativity of `β₁`: whenever `1 ≤ n`, `0 ≤ mcelieceCoeff n d 1`. -/
theorem mcelieceCoeff_one_nonneg {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    0 ≤ mcelieceCoeff n d 1 := by
  rw [mcelieceCoeff_one, mcelieceShift_def]
  set t : ℝ := ((n - 2 * d : ℕ) : ℝ)
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have htn : t ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n (2 * d))
  have hpos : 0 < (t + 1) ^ 2 := by positivity
  have hident :
      3 * (n : ℝ) - 2 + ((n : ℝ) / (t + 1)) ^ 2 - 2 * ((n : ℝ) / (t + 1)) * t =
        (((n : ℝ) - 2) * t ^ 2 + 4 * ((n : ℝ) - 1) * t + ((n : ℝ) ^ 2 + 3 * (n : ℝ) - 2)) /
          (t + 1) ^ 2 := by
    have hne : t + 1 ≠ 0 := by positivity
    field_simp [hne]
    ring
  rw [hident]
  refine div_nonneg ?_ hpos.le
  rcases eq_or_lt_of_le hn with rfl | hn2
  · norm_num at htn ⊢
    nlinarith
  · have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    nlinarith

/-- Rational form of the constant Krawtchouk coefficient `β₀`:
`β₀ = n * ((z_d + 2) * n - z_d * (z_d + 1)^2) / (z_d + 1)^2`. -/
theorem mcelieceCoeff_zero_eq_div (n d : ℕ) :
    mcelieceCoeff n d 0 =
      (n : ℝ) *
          ((((n - 2 * d : ℕ) : ℝ) + 2) * (n : ℝ) -
            (n - 2 * d : ℕ) * (((n - 2 * d : ℕ) : ℝ) + 1) ^ 2) /
        (((n - 2 * d : ℕ) : ℝ) + 1) ^ 2 := by
  rw [mcelieceCoeff_zero, mcelieceShift_def]
  have hpos : (((n - 2 * d : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos]
  ring

private lemma pos_and_quad_le_of_mceliece_denom_pos {n d : ℕ}
    (h : (n - 2 * d) * (n - 2 * d + 1) ^ 2 < (n - 2 * d + 2) * n) :
    1 ≤ n ∧ (n - 2 * d) * (n - 2 * d + 1) ≤ 2 * n := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp at h
    · exact hn_pos
  refine ⟨hn, ?_⟩
  set t := n - 2 * d
  have hmul : t * (t + 1) * (t + 2) < 2 * n * (t + 2) := by
    calc t * (t + 1) * (t + 2)
        ≤ t * (t + 1) * (2 * (t + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (t * (t + 1) ^ 2) := by ring
      _ < 2 * ((t + 2) * n) := Nat.mul_lt_mul_of_pos_left h (by decide)
      _ = 2 * n * (t + 2) := by ring
  exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hmul)

/-- Strict positivity of `β₀`: whenever `z_d * (z_d + 1)^2 < (z_d + 2) * n`,
`0 < mcelieceCoeff n d 0`. -/
theorem mcelieceCoeff_zero_pos {n d : ℕ}
    (h : (n - 2 * d) * (n - 2 * d + 1) ^ 2 < (n - 2 * d + 2) * n) :
    0 < mcelieceCoeff n d 0 := by
  obtain ⟨hn, -⟩ := pos_and_quad_le_of_mceliece_denom_pos h
  rw [mcelieceCoeff_zero_eq_div]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnum :
      ((n - 2 * d : ℕ) : ℝ) * (((n - 2 * d : ℕ) : ℝ) + 1) ^ 2 <
        (((n - 2 * d : ℕ) : ℝ) + 2) * (n : ℝ) := by
    exact_mod_cast h
  exact div_pos (mul_pos hn_pos (sub_pos.mpr hnum)) (by positivity)

private lemma dualHammingLPPoly_mcelieceCoeff_eq {n d x : ℕ} (hn : 3 ≤ n) (hx : x ≤ n) :
    dualHammingLPPoly 2 n (fun k ↦ mcelieceCoeff n d k.1) x = mcelieceTestPoly n d x := by
  rw [dualHammingLPPoly_apply, Fin.sum_univ_eq_sum_range
    (fun k ↦ mcelieceCoeff n d k * (TauCeti.krawtchouk 2 n k x : ℝ)) (n + 1)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsplit :
      ∑ k ∈ range (3 + m + 1), mcelieceCoeff (3 + m) d k * (TauCeti.krawtchouk 2 (3 + m) k x : ℝ) =
        ∑ k ∈ range 4, mcelieceCoeff (3 + m) d k * (TauCeti.krawtchouk 2 (3 + m) k x : ℝ) := by
    refine (sum_subset (range_mono (by omega)) fun k _ hnot ↦ ?_).symm
    have hk3 : 3 < k := by simp only [mem_range] at hnot; omega
    simp [mcelieceCoeff_eq_zero_of_lt hk3]
  rw [hsplit]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  rw [mcelieceTestPoly_eq_krawtchouk_linear_combination d hx]

/-- **Dual Hamming LP feasibility of the McEliece–Tietäväinen coefficients**: for `3 ≤ n`,
`2 * d ≤ n`, and `(n - 2 * d) * (n - 2 * d + 1)^2 < (n - 2 * d + 2) * n`, the coefficient vector
`k ↦ mcelieceCoeff n d k` satisfies `IsDualHammingLPFeasible 2 n d`. -/
theorem isDualHammingLPFeasible_mcelieceCoeff {n d : ℕ} (hn : 3 ≤ n) (hd : 2 * d ≤ n)
    (hden : (n - 2 * d) * (n - 2 * d + 1) ^ 2 < (n - 2 * d + 2) * n) :
    IsDualHammingLPFeasible 2 n d (fun k ↦ mcelieceCoeff n d k.1) := by
  obtain ⟨hn1, hquad⟩ := pos_and_quad_le_of_mceliece_denom_pos hden
  refine ⟨?_, fun k ↦ ?_, fun i _ hdi ↦ ?_⟩
  · simpa using mcelieceCoeff_zero_pos hden
  · rcases k with ⟨k, hk⟩
    match k with
    | 0 => exact (mcelieceCoeff_zero_pos hden).le
    | 1 => exact mcelieceCoeff_one_nonneg hn1 d
    | 2 => exact mcelieceCoeff_two_nonneg hquad
    | 3 => exact (mcelieceCoeff_three_pos n d).le
    | m + 4 => simp
  · rw [dualHammingLPPoly_mcelieceCoeff_eq hn (Nat.lt_succ_iff.mp i.2)]
    exact mcelieceTestPoly_nonpos hd hdi

end McEliecePolynomial

/-! ### 3. The McEliece–Tietäväinen LP bound and square-root asymptotic corollary -/

section McElieceBound

private lemma mceliece_ratio_eq {n d : ℕ} (hn : 1 ≤ n) (hd : 2 * d ≤ n)
    (hden : (n - 2 * d) * (n - 2 * d + 1) ^ 2 < (n - 2 * d + 2) * n) :
    mcelieceTestPoly n d 0 / mcelieceCoeff n d 0 =
      ((n : ℝ) * ((n : ℝ) - (n - 2 * d : ℕ)) * (n - 2 * d + 2 : ℝ) ^ 2) /
        (((n - 2 * d + 2 : ℝ) * n) - (n - 2 * d : ℕ) * (n - 2 * d + 1 : ℝ) ^ 2) := by
  rw [mcelieceTestPoly_zero, mcelieceCoeff_zero_eq_div]
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact this.ne'
  have hsub : ((n - 2 * d : ℕ) : ℝ) = (n : ℝ) - 2 * (d : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_mul, Nat.cast_ofNat]
  have ht1_ne : ((n : ℝ) - 2 * (d : ℝ) + 1) ≠ 0 := by
    rw [← hsub]
    positivity
  have hdenR :
      0 < ((n - 2 * d + 2 : ℝ) * (n : ℝ)) -
        (n - 2 * d : ℕ) * (n - 2 * d + 1 : ℝ) ^ 2 := by
    have hlt : ((n - 2 * d : ℕ) : ℝ) * (((n - 2 * d : ℕ) : ℝ) + 1) ^ 2 <
        (((n - 2 * d : ℕ) : ℝ) + 2) * (n : ℝ) := by exact_mod_cast hden
    rw [hsub] at hlt ⊢
    linarith
  rw [hsub] at hdenR ⊢
  field_simp [hn_ne, ht1_ne, hdenR.ne']

/-- **McEliece–Tietäväinen bound on the binary Hamming LP optimum**: whenever `2 * d ≤ n` and
`(n - 2 * d) * (n - 2 * d + 1)^2 < (n - 2 * d + 2) * n`,
`LP_2(n, d) ≤ n * (n - z_d) * (z_d + 2)^2 / ((z_d + 2) * n - z_d * (z_d + 1)^2)`. -/
theorem hammingLPBound_mceliece_le {n d : ℕ} (hd : 2 * d ≤ n)
    (hden : (n - 2 * d) * (n - 2 * d + 1) ^ 2 < (n - 2 * d + 2) * n) :
    TauCeti.hammingLPBound 2 n d ≤
      ((n : ℝ) * ((n : ℝ) - (n - 2 * d : ℕ)) * (n - 2 * d + 2 : ℝ) ^ 2) /
        (((n - 2 * d + 2 : ℝ) * n) - (n - 2 * d : ℕ) * (n - 2 * d + 1 : ℝ) ^ 2) := by
  obtain ⟨hn1, -⟩ := pos_and_quad_le_of_mceliece_denom_pos hden
  rcases le_or_gt 3 n with hn3 | hn_lt3
  · have hfeas := isDualHammingLPFeasible_mcelieceCoeff hn3 hd hden
    have hlp := hammingLPBound_le_of_isDualHammingLPFeasible (by decide : 1 ≤ 2) hfeas
    rw [dualHammingLPPoly_mcelieceCoeff_eq hn3 (Nat.zero_le n)] at hlp
    simpa only [Fin.val_zero, mceliece_ratio_eq hn1 hd hden] using hlp
  · have hd1 : d ≤ 1 := by omega
    have hnd : n = 2 ∧ d = 1 := by
      interval_cases n <;> interval_cases d <;> simp_all
    rcases hnd with ⟨rfl, rfl⟩
    have hpow := TauCeti.hammingLPBound_le_pow (by decide : 1 ≤ 2) 2 1
    exact hpow.trans_eq (by norm_num)

/-- **McEliece–Tietäväinen LP bound for binary codes**: whenever `2 * d ≤ n` and
`(n - 2 * d) * (n - 2 * d + 1)^2 < (n - 2 * d + 2) * n`, the maximum binary code size
`TauCeti.maxHammingCodeCard 2 n d` satisfies
`A_2(n, d) ≤ n * (n - z_d) * (z_d + 2)^2 / ((z_d + 2) * n - z_d * (z_d + 1)^2)`. -/
theorem maxHammingCodeCard_mceliece_le {n d : ℕ} (hd : 2 * d ≤ n)
    (hden : (n - 2 * d) * (n - 2 * d + 1) ^ 2 < (n - 2 * d + 2) * n) :
    (TauCeti.maxHammingCodeCard 2 n d : ℝ) ≤
      ((n : ℝ) * ((n : ℝ) - (n - 2 * d : ℕ)) * (n - 2 * d + 2 : ℝ) ^ 2) /
        (((n - 2 * d + 2 : ℝ) * n) - (n - 2 * d : ℕ) * (n - 2 * d + 1 : ℝ) ^ 2) :=
  (TauCeti.maxHammingCodeCard_le_hammingLPBound (by decide : 1 ≤ 2) n d).trans
    (hammingLPBound_mceliece_le hd hden)

/-- Equivalent `2 * n * d` numerator form of the McEliece–Tietäväinen binary code bound. -/
theorem maxHammingCodeCard_mceliece_le_two_mul {n d : ℕ} (hd : 2 * d ≤ n)
    (hden : (n - 2 * d) * (n - 2 * d + 1) ^ 2 < (n - 2 * d + 2) * n) :
    (TauCeti.maxHammingCodeCard 2 n d : ℝ) ≤
      (2 * (n : ℝ) * (d : ℝ) * (n - 2 * d + 2 : ℝ) ^ 2) /
        (((n - 2 * d + 2 : ℝ) * n) - (n - 2 * d : ℕ) * (n - 2 * d + 1 : ℝ) ^ 2) := by
  refine (maxHammingCodeCard_mceliece_le hd hden).trans_eq ?_
  rw [Nat.cast_sub hd]
  push_cast
  ring

/-- Universe-polymorphic McEliece–Tietäväinen cardinality bound for any binary block code
`C : Finset (ι → α)` over a `2`-element alphabet `α` on `n = Fintype.card ι` coordinates with
pairwise Hamming distance at least `d`. -/
theorem card_mceliece_le {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {n d : ℕ} {C : Finset (ι → α)} (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hn : Fintype.card ι = n) (hα : Fintype.card α = 2) (hd : 2 * d ≤ n)
    (hden : (n - 2 * d) * (n - 2 * d + 1) ^ 2 < (n - 2 * d + 2) * n) :
    (C.card : ℝ) ≤
      ((n : ℝ) * ((n : ℝ) - (n - 2 * d : ℕ)) * (n - 2 * d + 2 : ℝ) ^ 2) /
        (((n - 2 * d + 2 : ℝ) * n) - (n - 2 * d : ℕ) * (n - 2 * d + 1 : ℝ) ^ 2) := by
  have hle : (C.card : ℝ) ≤ (TauCeti.maxHammingCodeCard 2 n d : ℝ) := by
    exact_mod_cast TauCeti.card_le_maxHammingCodeCard hC hn hα
  exact hle.trans (maxHammingCodeCard_mceliece_le hd hden)

/-- **Asymptotic McEliece–Tietäväinen corollary in the `√n`-window**: for every `ε > 0`, there
exist `δ > 0` and `N₀ : ℕ` such that for all `n ≥ N₀` and `d` with `2 * d ≤ n` and
`n - 2 * d ≤ δ * √n`, `(TauCeti.maxHammingCodeCard 2 n d : ℝ) ≤ (1 + ε) * n * ((n - 2 * d) + 2)`. -/
theorem maxHammingCodeCard_mceliece_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ d : ℕ,
      2 * d ≤ n → ((n - 2 * d : ℕ) : ℝ) ≤ δ * Real.sqrt n →
        (TauCeti.maxHammingCodeCard 2 n d : ℝ) ≤
          (1 + ε) * (n : ℝ) * ((n - 2 * d : ℕ) + 2) := by
  let c : ℝ := ε / (2 * (1 + ε))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_lt_half : c < 1 / 2 := by
    dsimp [c]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let δ : ℝ := min 1 (c / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_half_c : δ ≤ c / 2 := min_le_right _ _
  refine ⟨δ, hδ_pos, 16, fun n hn16 d hd ht_le ↦ ?_⟩
  set t : ℝ := ((n - 2 * d : ℕ) : ℝ)
  have ht_nonneg : 0 ≤ t := Nat.cast_nonneg _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt n := by
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  have h4sqrt_le : 4 * Real.sqrt n ≤ (n : ℝ) := by
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith
  have hδ_sq_le : δ ^ 2 ≤ c / 2 := by nlinarith
  have ht_sq : t ^ 2 ≤ (c / 2) * (n : ℝ) := by
    have hsq1 : t ^ 2 ≤ (δ * Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ ht_nonneg ht_le 2
    have hsq2 : (δ * Real.sqrt n) ^ 2 = δ ^ 2 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
    nlinarith
  have h2t_le : 2 * t ≤ (c / 4) * (n : ℝ) := by
    calc 2 * t ≤ 2 * (δ * Real.sqrt n) := by linarith
      _ = (δ / 2) * (4 * Real.sqrt n) := by ring
      _ ≤ (c / 4) * (n : ℝ) := by nlinarith
  have hquad_le : t ^ 2 + 2 * t ≤ c * (n : ℝ) := by linarith
  have hcube_le : t * (t + 1) ^ 2 ≤ c * (t + 2) * (n : ℝ) := by
    calc t * (t + 1) ^ 2
        ≤ (t + 2) * (t ^ 2 + 2 * t) := by nlinarith
      _ ≤ (t + 2) * (c * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hquad_le (by positivity)
      _ = c * (t + 2) * (n : ℝ) := by ring
  have hdenR_lt : t * (t + 1) ^ 2 < (t + 2) * (n : ℝ) := by
    have htp2_pos : 0 < (t + 2) * (n : ℝ) := by positivity
    nlinarith
  have hden : (n - 2 * d) * (n - 2 * d + 1) ^ 2 < (n - 2 * d + 2) * n := by
    have hcast :
        (((n - 2 * d) * (n - 2 * d + 1) ^ 2 : ℕ) : ℝ) < (((n - 2 * d + 2) * n : ℕ) : ℝ) := by
      push_cast
      exact hdenR_lt
    exact Nat.cast_lt.mp hcast
  have hmceliece := maxHammingCodeCard_mceliece_le hd hden
  have hsub : (n : ℝ) - 2 * (d : ℝ) = t := by
    dsimp [t]
    rw [Nat.cast_sub hd, Nat.cast_mul, Nat.cast_ofNat]
  have hden_eq :
      ((n - 2 * d + 2 : ℝ) * (n : ℝ)) - (n - 2 * d : ℕ) * (n - 2 * d + 1 : ℝ) ^ 2 =
        (t + 2) * (n : ℝ) - t * (t + 1) ^ 2 := by
    change ((n - 2 * d + 2 : ℝ) * (n : ℝ)) - t * (n - 2 * d + 1 : ℝ) ^ 2 =
      (t + 2) * (n : ℝ) - t * (t + 1) ^ 2
    rw [hsub]
  have hnum_eq :
      (n : ℝ) * ((n : ℝ) - (n - 2 * d : ℕ)) * (n - 2 * d + 2 : ℝ) ^ 2 =
        (n : ℝ) * ((n : ℝ) - t) * (t + 2) ^ 2 := by
    change (n : ℝ) * ((n : ℝ) - t) * (n - 2 * d + 2 : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) - t) * (t + 2) ^ 2
    rw [hsub]
  rw [hnum_eq, hden_eq] at hmceliece
  refine hmceliece.trans ?_
  rw [div_le_iff₀ (sub_pos.mpr hdenR_lt)]
  have h1mc : (1 + ε) * (1 - c) = 1 + ε / 2 := by
    dsimp [c]
    have h1e : (1 : ℝ) + ε ≠ 0 := by positivity
    field_simp [h1e]
    ring
  have htp2_nonneg : 0 ≤ (t + 2) * (n : ℝ) := by positivity
  have hfactor :
      ((n : ℝ) - t) * (t + 2) ≤ (1 + ε) * ((t + 2) * (n : ℝ) - t * (t + 1) ^ 2) := by
    calc ((n : ℝ) - t) * (t + 2)
        ≤ (t + 2) * (n : ℝ) := by nlinarith
      _ ≤ (1 + ε / 2) * ((t + 2) * (n : ℝ)) := le_mul_of_one_le_left htp2_nonneg (by linarith)
      _ = (1 + ε) * (1 - c) * ((t + 2) * (n : ℝ)) := by rw [h1mc]
      _ = (1 + ε) * ((t + 2) * (n : ℝ) - c * (t + 2) * (n : ℝ)) := by ring
      _ ≤ (1 + ε) * ((t + 2) * (n : ℝ) - t * (t + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc (n : ℝ) * ((n : ℝ) - t) * (t + 2) ^ 2
      = (n : ℝ) * (t + 2) * (((n : ℝ) - t) * (t + 2)) := by ring
    _ ≤ (n : ℝ) * (t + 2) * ((1 + ε) * ((t + 2) * (n : ℝ) - t * (t + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = (1 + ε) * (n : ℝ) * (t + 2) * ((t + 2) * (n : ℝ) - t * (t + 1) ^ 2) := by ring

end McElieceBound

/-! ### 4. Base-case Plotkin recovery, sharp evaluations, and failure witnesses -/

section Witnesses

/-- **Plotkin boundary base case (`z_d = 0`, `n = 2 * d`) for `hammingLPBound`**: when `1 ≤ d`,
the McEliece–Tietäväinen bound specializes to `LP_2(2d, d) ≤ 4d = 2n`. -/
theorem hammingLPBound_two_mul_le {d : ℕ} (hd : 1 ≤ d) :
    TauCeti.hammingLPBound 2 (2 * d) d ≤ 4 * (d : ℝ) := by
  have hden : (2 * d - 2 * d) * (2 * d - 2 * d + 1) ^ 2 < (2 * d - 2 * d + 2) * (2 * d) := by
    rw [Nat.sub_self]
    omega
  have h := hammingLPBound_mceliece_le (n := 2 * d) (d := d) (le_refl _) hden
  refine h.trans_eq ?_
  have hd_ne : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    exact this.ne'
  rw [Nat.sub_self, Nat.cast_zero]
  push_cast
  field_simp [hd_ne]
  ring

/-- **Plotkin boundary base case (`z_d = 0`, `n = 2 * d`) for `maxHammingCodeCard`**: when
`1 ≤ d`, `A_2(2d, d) ≤ 4d = 2n`. -/
theorem maxHammingCodeCard_two_mul_le {d : ℕ} (hd : 1 ≤ d) :
    TauCeti.maxHammingCodeCard 2 (2 * d) d ≤ 4 * d := by
  have h : (TauCeti.maxHammingCodeCard 2 (2 * d) d : ℝ) ≤ (4 * d : ℕ) := by
    simpa [Nat.cast_mul] using
      (TauCeti.maxHammingCodeCard_le_hammingLPBound (by decide : 1 ≤ 2) (2 * d) d).trans
        (hammingLPBound_two_mul_le hd)
  exact_mod_cast h

private lemma two_pow_pred_le_maxHammingCodeCard_two (n : ℕ) :
    2 ^ (n - 1) ≤ TauCeti.maxHammingCodeCard 2 n 2 := by
  classical
  let P := TauCeti.singleParityCheckCode (ZMod 2) (Fin n)
  let C : Finset (Fin n → ZMod 2) := (P : Set (Fin n → ZMod 2)).toFinset
  have hcard : C.card = 2 ^ (n - 1) := by
    have hnat := TauCeti.natCard_singleParityCheckCode (R := ZMod 2) (ι := Fin n)
    rw [Nat.card_zmod, Fintype.card_fin] at hnat
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact hnat
  have hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ hammingDist x y := by
    intro x hx y hy hxy
    have hxP : ∑ i, x i = 0 := by
      have hx' : x ∈ P := Set.mem_toFinset.mp hx
      rwa [TauCeti.mem_singleParityCheckCode] at hx'
    have hyP : ∑ i, y i = 0 := by
      have hy' : y ∈ P := Set.mem_toFinset.mp hy
      rwa [TauCeti.mem_singleParityCheckCode] at hy'
    by_contra hlt
    have hle1 : (univ.filter fun i : Fin n ↦ x i ≠ y i).card ≤ 1 := by
      change hammingDist x y ≤ 1
      omega
    rcases Nat.eq_zero_or_pos (univ.filter fun i : Fin n ↦ x i ≠ y i).card with h0 | hpos
    · exact hxy (hammingDist_eq_zero.mp h0)
    · have h1 : (univ.filter fun i : Fin n ↦ x i ≠ y i).card = 1 := by omega
      obtain ⟨i₀, hi₀⟩ := card_eq_one.mp h1
      have hdiff : ∑ i : Fin n, (x i - y i) = 0 := by
        rw [sum_sub_distrib, hxP, hyP, sub_self]
      have hsingle : ∑ i : Fin n, (x i - y i) = x i₀ - y i₀ := by
        refine sum_eq_single i₀ (fun j _ hj ↦ ?_) (fun hmem ↦ absurd (mem_univ i₀) hmem)
        have hnot : j ∉ univ.filter (fun i : Fin n ↦ x i ≠ y i) := by
          rw [hi₀, mem_singleton]
          exact hj
        simp only [mem_filter, mem_univ, true_and, not_not] at hnot
        simp [hnot]
      have hi₀_mem : i₀ ∈ univ.filter (fun i : Fin n ↦ x i ≠ y i) := by
        rw [hi₀, mem_singleton]
      exact (mem_filter.mp hi₀_mem).2 (sub_eq_zero.mp (hsingle.symm.trans hdiff))
  rw [← hcard]
  exact TauCeti.card_le_maxHammingCodeCard hsep (Fintype.card_fin n) (ZMod.card 2)

/-- **Exact attainment at `(n, d) = (4, 2)` (`z_d = 0`)**: `A_2(4, 2) = 8`, matching the
McEliece–Tietäväinen upper bound `4 * 2 = 8` via the `[4, 3, 2]_2` single-parity-check code. -/
theorem maxHammingCodeCard_two_four_two : TauCeti.maxHammingCodeCard 2 4 2 = 8 := by
  have hub : TauCeti.maxHammingCodeCard 2 4 2 ≤ 8 :=
    maxHammingCodeCard_two_mul_le (d := 2) (by decide)
  have hlb : 8 ≤ TauCeti.maxHammingCodeCard 2 4 2 :=
    two_pow_pred_le_maxHammingCodeCard_two 4
  omega

/-- **Exact LP attainment at `(n, d) = (4, 2)` (`z_d = 0`)**: `LP_2(4, 2) = 8`. -/
theorem hammingLPBound_two_four_two : TauCeti.hammingLPBound 2 4 2 = 8 := by
  have hub : TauCeti.hammingLPBound 2 4 2 ≤ 8 :=
    (hammingLPBound_two_mul_le (d := 2) (by decide)).trans_eq (by norm_num)
  have hlb : (8 : ℝ) ≤ TauCeti.hammingLPBound 2 4 2 := by
    have h := TauCeti.maxHammingCodeCard_le_hammingLPBound (by decide : 1 ≤ 2) 4 2
    simpa [maxHammingCodeCard_two_four_two] using h
  exact le_antisymm hub hlb

/-- **Odd-length specialization (`z_d = 1`, `n = 2 * d + 1`)**: for every `1 ≤ d`,
`A_2(2d + 1, d) ≤ 18 d (2d + 1) / (6d - 1)`. -/
theorem maxHammingCodeCard_two_mul_add_one_le {d : ℕ} (hd : 1 ≤ d) :
    (TauCeti.maxHammingCodeCard 2 (2 * d + 1) d : ℝ) ≤
      (18 * (d : ℝ) * (2 * (d : ℝ) + 1)) / (6 * (d : ℝ) - 1) := by
  have hz : 2 * d + 1 - 2 * d = 1 := by omega
  have hden :
      (2 * d + 1 - 2 * d) * (2 * d + 1 - 2 * d + 1) ^ 2 <
        (2 * d + 1 - 2 * d + 2) * (2 * d + 1) := by
    rw [hz]
    omega
  have h := maxHammingCodeCard_mceliece_le (n := 2 * d + 1) (d := d) (by omega) hden
  refine h.trans_eq ?_
  rw [hz]
  push_cast
  congr 1 <;> ring

/-- **Intended-domain strict `z_d > 0` witness at `(n, d) = (9, 4)`**: where the large-distance
Plotkin condition `n < 2d` fails (`9 > 8`), the McEliece–Tietäväinen bound yields
`A_2(9, 4) ≤ 648 / 23` and hence `A_2(9, 4) ≤ 28` (strictly improving on the sphere-packing
bound `⌊2^9 / (1 + 9)⌋ = 51`). -/
theorem maxHammingCodeCard_two_nine_four_le :
    (TauCeti.maxHammingCodeCard 2 9 4 : ℝ) ≤ 648 / 23 ∧
      TauCeti.maxHammingCodeCard 2 9 4 ≤ 28 := by
  have h0 := maxHammingCodeCard_two_mul_add_one_le (d := 4) (by decide)
  have h : (TauCeti.maxHammingCodeCard 2 9 4 : ℝ) ≤ 648 / 23 := by linarith
  have hlt : (TauCeti.maxHammingCodeCard 2 9 4 : ℝ) < 29 := by linarith
  have hnat : TauCeti.maxHammingCodeCard 2 9 4 < 29 := by exact_mod_cast hlt
  exact ⟨h, by omega⟩

/-- **Hypothesis-sharpness witness for `2 * d ≤ n`**: at `(n, d) = (3, 2)` (`2 * d = 4 > 3 = n`),
both the natural-number denominator inequality and positivity of the real denominator hold, yet
the McEliece–Tietäväinen inequality fails (`A_2(3, 2) = 4 > 3`). -/
theorem not_mceliece_bound_of_gt_half_length_witness :
    let n : ℕ := 3
    let d : ℕ := 2
    ¬ (2 * d ≤ n) ∧
      (n - 2 * d) * (n - 2 * d + 1) ^ 2 < (n - 2 * d + 2) * n ∧
      0 < (((n - 2 * d + 2 : ℝ) * n) - (n - 2 * d : ℕ) * (n - 2 * d + 1 : ℝ) ^ 2) ∧
      ¬ ((TauCeti.maxHammingCodeCard 2 n d : ℝ) ≤
          ((n : ℝ) * ((n : ℝ) - (n - 2 * d : ℕ)) * (n - 2 * d + 2 : ℝ) ^ 2) /
            (((n - 2 * d + 2 : ℝ) * n) - (n - 2 * d : ℕ) * (n - 2 * d + 1 : ℝ) ^ 2)) := by
  dsimp only
  have hlb : 4 ≤ TauCeti.maxHammingCodeCard 2 3 2 :=
    two_pow_pred_le_maxHammingCodeCard_two 3
  refine ⟨by decide, by decide, by norm_num, ?_⟩
  norm_num
  omega

/-- **Hypothesis-sharpness witness for `(n - 2d)(n - 2d + 1)^2 < (n - 2d + 2) n`**: at
`(n, d) = (6, 1)` (`2 * d ≤ n` with `z_d = 4`), the constant Krawtchouk coefficient `β₀ = -6` is
negative and the McEliece–Tietäväinen ratio evaluates to `-27 / 4 < 0 < A_2(6, 1)`. -/
theorem not_mceliece_bound_of_nonpos_denom_witness :
    let n : ℕ := 6
    let d : ℕ := 1
    2 * d ≤ n ∧
      ¬ ((n - 2 * d) * (n - 2 * d + 1) ^ 2 < (n - 2 * d + 2) * n) ∧
      mcelieceCoeff n d 0 < 0 ∧
      ¬ ((TauCeti.maxHammingCodeCard 2 n d : ℝ) ≤
          ((n : ℝ) * ((n : ℝ) - (n - 2 * d : ℕ)) * (n - 2 * d + 2 : ℝ) ^ 2) /
            (((n - 2 * d + 2 : ℝ) * n) - (n - 2 * d : ℕ) * (n - 2 * d + 1 : ℝ) ^ 2)) := by
  dsimp only
  have hpos : (0 : ℝ) < (TauCeti.maxHammingCodeCard 2 6 1 : ℝ) := by
    exact_mod_cast TauCeti.maxHammingCodeCard_pos (by decide : 1 ≤ 2) 6 1
  have hβ0 : mcelieceCoeff 6 1 0 < 0 := by
    rw [mcelieceCoeff_zero_eq_div]
    norm_num
  refine ⟨by decide, by decide, hβ0, ?_⟩
  norm_num
  linarith

end Witnesses

end InformationTheory
