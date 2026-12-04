module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.RingTheory.HabiroRing.QAnalogue

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Quantitative Bounds for Infinite and Finite $q$-Product Symbols

Sharp monotonicity, Euler pentagonal lower bounds, alternating negative-base chains, and positive-
base Gaussian $q$-binomial sandwich estimates for $\omega_n(q) = (q^{-1}; q^{-1})_n$,
$\omega_n^-(q) = (-q^{-1}; q^{-1})_n$, $\omega_\infty(q) = (q^{-1}; q^{-1})_\infty$, and
$\omega_n(q) / (\omega_k(q) \omega_{n - k}(q))$ (Neumann--Praeger 1995 and elementary
$q$-calculus), proved under standard Lean axioms.

## Main declarations

* `QCalculus.omegaProd`, `QCalculus.omegaMinusProd`, `QCalculus.omegaInf`,
  `QCalculus.qBinomRatio`: product symbols, $q$-binomial ratios, positivity, limits, and
  `TauCeti.qPochhammer`/`qBinom`.
* `QCalculus.one_sub_inv_sub_inv_sq_add_inv_pow_five_lt_omegaInf`,
  `QCalculus.one_sub_inv_sub_inv_sq_lt_omegaInf`: Euler pentagonal lower bounds ($q > 1$).
* `QCalculus.strictAnti_omegaProd`, `QCalculus.omegaInf_lt_omegaProd`,
  `QCalculus.strictAnti_omegaProd_neg_odd`, `QCalculus.omegaInf_neg_lt_omegaProd_neg_odd`,
  `QCalculus.strictMono_omegaProd_neg_even`, `QCalculus.omegaProd_neg_even_lt_omegaInf_neg`,
  `QCalculus.one_lt_omegaInf_neg`, `QCalculus.omegaProd_two_neg_three_halves_lt_one`.
* `QCalculus.qBinomRatio_lt_succ`, `QCalculus.qBinomRatio_succ_lt`,
  `QCalculus.qBinomRatio_succ_le`, `QCalculus.qBinomRatio_le_mid`,
  `QCalculus.qBinomRatio_mid_lt_inv_omegaInf`, `QCalculus.inv_omegaInf_lt_inv_one_sub`,
  `QCalculus.one_le_qBinomRatio`, `QCalculus.inv_one_sub_three_halves_lt_zero_lt_inv_omegaInf`.
-/

public section

namespace QCalculus

/-! ### Core definitions and basic API -/

section CoreDefs

/-- The finite $q$-product $\omega_n(q) = \prod_{i=0}^{n-1} (1 - q^{-(i+1)})$. -/
noncomputable def omegaProd (n : ℕ) (q : ℝ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - q⁻¹ ^ (i + 1))

/-- Explicit finite-product formula for `QCalculus.omegaProd`. -/
theorem omegaProd_def (n : ℕ) (q : ℝ) :
    omegaProd n q = ∏ i ∈ Finset.range n, (1 - q⁻¹ ^ (i + 1)) := by rfl

/-- At length `0`, `QCalculus.omegaProd 0 q = 1`. -/
@[simp, grind =]
theorem omegaProd_zero (q : ℝ) : omegaProd 0 q = 1 := by simp [omegaProd_def]

/-- At length `1`, `QCalculus.omegaProd 1 q = 1 - q⁻¹`. -/
@[simp, grind =]
theorem omegaProd_one (q : ℝ) : omegaProd 1 q = 1 - q⁻¹ := by simp [omegaProd_def]

/-- Step recurrence $\omega_{n+1}(q) = \omega_n(q) (1 - q^{-(n+1)})$. -/
theorem omegaProd_succ (n : ℕ) (q : ℝ) :
    omegaProd (n + 1) q = omegaProd n q * (1 - q⁻¹ ^ (n + 1)) := by
  rw [omegaProd_def, omegaProd_def, Finset.prod_range_succ]

/-- Bridge identity $\omega_n(q) = (q^{-1}; q^{-1})_n$ with `TauCeti.qPochhammer`. -/
theorem omegaProd_eq_qPochhammer (n : ℕ) (q : ℝ) :
    omegaProd n q = TauCeti.qPochhammer q⁻¹ q⁻¹ n := by
  rw [omegaProd_def, TauCeti.qPochhammer_def]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ']

private lemma norm_inv_lt_one {q : ℝ} (hq : 1 < |q|) : ‖q⁻¹‖ < 1 := by
  rw [Real.norm_eq_abs, abs_inv]; exact inv_lt_one_of_one_lt₀ hq

private lemma inv_pow_abs_lt_one {q : ℝ} (hq : 1 < |q|) {k : ℕ} (hk : 1 ≤ k) :
    |q⁻¹ ^ k| < 1 := by
  rw [abs_pow, abs_inv]; exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) (by omega)

private lemma one_sub_inv_pow_ne_zero {q : ℝ} (hq : 1 < |q|) {k : ℕ} (hk : 1 ≤ k) :
    1 - q⁻¹ ^ k ≠ 0 :=
  sub_ne_zero.mpr ((le_abs_self _).trans_lt (inv_pow_abs_lt_one hq hk)).ne'

private lemma abs_neg_of_one_lt {q : ℝ} (hq : 1 < q) : 1 < |-q| := by
  rw [abs_neg, abs_of_pos (by linarith)]; exact hq

/-- Strict positivity $0 < \omega_n(q)$ whenever $1 < |q|$. -/
theorem omegaProd_pos_of_one_lt_abs {q : ℝ} (hq : 1 < |q|) (n : ℕ) : 0 < omegaProd n q := by
  rw [omegaProd_def]
  exact Finset.prod_pos fun i _ ↦
    sub_pos.mpr ((le_abs_self _).trans_lt (inv_pow_abs_lt_one hq (by omega)))

/-- Strict positivity $0 < \omega_n(q)$ for $1 < q$. -/
theorem omegaProd_pos {q : ℝ} (hq : 1 < q) (n : ℕ) : 0 < omegaProd n q :=
  omegaProd_pos_of_one_lt_abs (hq.trans_le (le_abs_self q)) n

/-- Strict positivity $0 < \omega_n(q)$ for $q < -1$. -/
theorem omegaProd_pos_of_lt_neg_one {q : ℝ} (hq : q < -1) (n : ℕ) : 0 < omegaProd n q :=
  omegaProd_pos_of_one_lt_abs (by rw [abs_of_neg (by linarith)]; linarith) n

/-- Nonvanishing $\omega_n(q) \ne 0$ whenever $1 < |q|$. -/
theorem omegaProd_ne_zero {q : ℝ} (hq : 1 < |q|) (n : ℕ) : omegaProd n q ≠ 0 :=
  (omegaProd_pos_of_one_lt_abs hq n).ne'

/-- The finite signed $q$-product $\omega_n^-(q) = \prod_{i=0}^{n-1} (1 + q^{-(i+1)})$. -/
noncomputable def omegaMinusProd (n : ℕ) (q : ℝ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 + q⁻¹ ^ (i + 1))

/-- Explicit finite-product formula for `QCalculus.omegaMinusProd`. -/
theorem omegaMinusProd_def (n : ℕ) (q : ℝ) :
    omegaMinusProd n q = ∏ i ∈ Finset.range n, (1 + q⁻¹ ^ (i + 1)) := by rfl

/-- At length `0`, `QCalculus.omegaMinusProd 0 q = 1`. -/
@[simp, grind =]
theorem omegaMinusProd_zero (q : ℝ) : omegaMinusProd 0 q = 1 := by simp [omegaMinusProd_def]

/-- At length `1`, `QCalculus.omegaMinusProd 1 q = 1 + q⁻¹`. -/
@[simp, grind =]
theorem omegaMinusProd_one (q : ℝ) : omegaMinusProd 1 q = 1 + q⁻¹ := by simp [omegaMinusProd_def]

/-- Step recurrence $\omega_{n+1}^-(q) = \omega_n^-(q) (1 + q^{-(n+1)})$. -/
theorem omegaMinusProd_succ (n : ℕ) (q : ℝ) :
    omegaMinusProd (n + 1) q = omegaMinusProd n q * (1 + q⁻¹ ^ (n + 1)) := by
  rw [omegaMinusProd_def, omegaMinusProd_def, Finset.prod_range_succ]

/-- Bridge identity $\omega_n^-(q) = (-q^{-1}; q^{-1})_n$ with `TauCeti.qPochhammer`. -/
theorem omegaMinusProd_eq_qPochhammer (n : ℕ) (q : ℝ) :
    omegaMinusProd n q = TauCeti.qPochhammer (-q⁻¹) q⁻¹ n := by
  rw [omegaMinusProd_def, TauCeti.qPochhammer_def]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [neg_mul, sub_neg_eq_add, pow_succ']

/-- Strict positivity $0 < \omega_n^-(q)$ whenever $1 < |q|$. -/
theorem omegaMinusProd_pos_of_one_lt_abs {q : ℝ} (hq : 1 < |q|) (n : ℕ) :
    0 < omegaMinusProd n q := by
  rw [omegaMinusProd_def]
  exact Finset.prod_pos fun i _ ↦ by
    linarith [neg_abs_le (q⁻¹ ^ (i + 1)), inv_pow_abs_lt_one hq (by omega : 1 ≤ i + 1)]

/-- Strict positivity $0 < \omega_n^-(q)$ for $1 < q$. -/
theorem omegaMinusProd_pos {q : ℝ} (hq : 1 < q) (n : ℕ) : 0 < omegaMinusProd n q :=
  omegaMinusProd_pos_of_one_lt_abs (hq.trans_le (le_abs_self q)) n

/-- Strict positivity $0 < \omega_n^-(q)$ for $q < -1$. -/
theorem omegaMinusProd_pos_of_lt_neg_one {q : ℝ} (hq : q < -1) (n : ℕ) :
    0 < omegaMinusProd n q :=
  omegaMinusProd_pos_of_one_lt_abs (by rw [abs_of_neg (by linarith)]; linarith) n

/-- Nonvanishing $\omega_n^-(q) \ne 0$ whenever $1 < |q|$. -/
theorem omegaMinusProd_ne_zero {q : ℝ} (hq : 1 < |q|) (n : ℕ) : omegaMinusProd n q ≠ 0 :=
  (omegaMinusProd_pos_of_one_lt_abs hq n).ne'

/-- The infinite $q$-product $\omega_\infty(q) = (q^{-1}; q^{-1})_\infty$. -/
noncomputable def omegaInf (q : ℝ) : ℝ := TauCeti.qPochhammerInf q⁻¹ q⁻¹

/-- Explicit defining formula for `QCalculus.omegaInf`. -/
theorem omegaInf_def (q : ℝ) : omegaInf q = TauCeti.qPochhammerInf q⁻¹ q⁻¹ := by rfl

/-- Convergence $\omega_n(q) \to \omega_\infty(q)$ as $n \to \infty$ whenever $1 < |q|$. -/
theorem tendsto_omegaProd_atTop {q : ℝ} (hq : 1 < |q|) :
    Filter.Tendsto (fun n ↦ omegaProd n q) Filter.atTop (nhds (omegaInf q)) := by
  rw [omegaInf_def]
  exact (TauCeti.tendsto_qPochhammer (norm_inv_lt_one hq) q⁻¹).congr fun n ↦
    (omegaProd_eq_qPochhammer n q).symm

/-- Nonvanishing $\omega_\infty(q) \ne 0$ whenever $1 < |q|$. -/
theorem omegaInf_ne_zero {q : ℝ} (hq : 1 < |q|) : omegaInf q ≠ 0 := by
  rw [omegaInf_def]
  exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_inv_lt_one hq) (norm_inv_lt_one hq)

/-- Strict positivity $0 < \omega_\infty(q)$ whenever $1 < |q|$. -/
theorem omegaInf_pos {q : ℝ} (hq : 1 < |q|) : 0 < omegaInf q :=
  lt_of_le_of_ne (ge_of_tendsto (tendsto_omegaProd_atTop hq)
    (Filter.Eventually.of_forall fun n ↦ (omegaProd_pos_of_one_lt_abs hq n).le))
    (omegaInf_ne_zero hq).symm

/-- The Gaussian $q$-binomial ratio $\omega_n(q) / (\omega_k(q) \omega_{n - k}(q))$. -/
noncomputable def qBinomRatio (q : ℝ) (n k : ℕ) : ℝ :=
  omegaProd n q / (omegaProd k q * omegaProd (n - k) q)

/-- Explicit defining quotient formula for `QCalculus.qBinomRatio`. -/
theorem qBinomRatio_def (q : ℝ) (n k : ℕ) :
    qBinomRatio q n k = omegaProd n q / (omegaProd k q * omegaProd (n - k) q) := by rfl

/-- At `n = 0` and `k = 0`, `QCalculus.qBinomRatio q 0 0 = 1`. -/
@[simp, grind =]
theorem qBinomRatio_zero_zero (q : ℝ) : qBinomRatio q 0 0 = 1 := by simp [qBinomRatio_def]

/-- At `k = 0` with `1 < |q|`, `QCalculus.qBinomRatio q n 0 = 1`. -/
@[simp, grind =]
theorem qBinomRatio_zero_right {q : ℝ} (hq : 1 < |q|) (n : ℕ) : qBinomRatio q n 0 = 1 := by
  rw [qBinomRatio_def, omegaProd_zero, one_mul, Nat.sub_zero, div_self (omegaProd_ne_zero hq n)]

/-- Symmetry $\binom{n}{n - k}_{q^{-1}} = \binom{n}{k}_{q^{-1}}$ for $k \le n$. -/
theorem qBinomRatio_symm {q : ℝ} {n k : ℕ} (hk : k ≤ n) :
    qBinomRatio q n (n - k) = qBinomRatio q n k := by
  rw [qBinomRatio_def, qBinomRatio_def, Nat.sub_sub_self hk, mul_comm]

/-- Diagonal evaluation `QCalculus.qBinomRatio q n n = 1` for $1 < |q|$. -/
@[simp, grind =]
theorem qBinomRatio_self {q : ℝ} (hq : 1 < |q|) (n : ℕ) : qBinomRatio q n n = 1 := by
  rw [← qBinomRatio_symm (le_refl n), Nat.sub_self]; exact qBinomRatio_zero_right hq n

/-- Specialization at `k = 1` for `1 ≤ n` and `1 < |q|`. -/
theorem qBinomRatio_one {q : ℝ} (hq : 1 < |q|) {n : ℕ} (hn : 1 ≤ n) :
    qBinomRatio q n 1 = (1 - q⁻¹ ^ n) / (1 - q⁻¹) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [qBinomRatio_def, omegaProd_succ, omegaProd_one, Nat.add_sub_cancel]
  have hm := omegaProd_ne_zero hq m
  have h1 : 1 - q⁻¹ ≠ 0 := by simpa using one_sub_inv_pow_ne_zero hq (le_refl 1)
  field_simp [hm, h1]

/-- Bridge connecting `QCalculus.qBinomRatio` to `QAnalogue.qBinom` at $q^{-1}$ for
$1 < |q|$ and $k \le n$. -/
theorem qBinomRatio_eq_qBinom {q : ℝ} (hq : 1 < |q|) {n k : ℕ} (hk : k ≤ n) :
    qBinomRatio q n k = QAnalogue.qBinom q⁻¹ n k := by
  rw [qBinomRatio_def, omegaProd_eq_qPochhammer, omegaProd_eq_qPochhammer,
    omegaProd_eq_qPochhammer]
  exact (qBinom_eq_qPochhammer_div_of_norm_lt_one (norm_inv_lt_one hq) hk).symm

/-- Strict positivity $0 < \mathrm{qBinomRatio}\ q\ n\ k$ whenever $1 < |q|$. -/
theorem qBinomRatio_pos {q : ℝ} (hq : 1 < |q|) (n k : ℕ) : 0 < qBinomRatio q n k := by
  rw [qBinomRatio_def]
  exact div_pos (omegaProd_pos_of_one_lt_abs hq n)
    (mul_pos (omegaProd_pos_of_one_lt_abs hq k) (omegaProd_pos_of_one_lt_abs hq (n - k)))

end CoreDefs

/-! ### Euler pentagonal lower bound -/

section PentagonalBound

private def pentEquiv : Sum (Fin 3) (ℕ × Fin 4) ≃ ℤ where
  toFun
    | .inl 0 => 0
    | .inl 1 => 1
    | .inl 2 => -1
    | .inr (m, 0) => (2 * (m + 1) : ℤ)
    | .inr (m, 1) => -(2 * (m + 1) : ℤ)
    | .inr (m, 2) => (2 * (m + 1) + 1 : ℤ)
    | .inr (m, 3) => -(2 * (m + 1) + 1 : ℤ)
  invFun
    | Int.ofNat 0 => .inl 0
    | Int.ofNat 1 => .inl 1
    | Int.ofNat (k + 2) => if k % 2 = 0 then .inr (k / 2, 0) else .inr (k / 2, 2)
    | Int.negSucc 0 => .inl 2
    | Int.negSucc (k + 1) => if k % 2 = 0 then .inr (k / 2, 1) else .inr (k / 2, 3)
  left_inv x := by
    rcases x with i | ⟨m, j⟩
    · fin_cases i <;> rfl
    · fin_cases j <;> dsimp only
      · rw [show (2 * (m + 1) : ℤ) = Int.ofNat (2 * m + 2) by
          simp only [Int.ofNat_eq_natCast]; omega]
        dsimp only; rw [ite_eq_left_iff.mpr (by omega)]; congr 2; omega
      · rw [show -(2 * (m + 1) : ℤ) = Int.negSucc (2 * m + 1) by
          simp only [Int.negSucc_eq]; omega]
        dsimp only; rw [ite_eq_left_iff.mpr (by omega)]; congr 2; omega
      · rw [show (2 * (m + 1) + 1 : ℤ) = Int.ofNat (2 * m + 1 + 2) by
          simp only [Int.ofNat_eq_natCast]; omega]
        dsimp only; rw [ite_eq_right_iff.mpr (by omega)]; congr 2; omega
      · rw [show -(2 * (m + 1) + 1 : ℤ) = Int.negSucc (2 * m + 1 + 1) by
          simp only [Int.negSucc_eq]; omega]
        dsimp only; rw [ite_eq_right_iff.mpr (by omega)]; congr 2; omega
  right_inv n := by
    rcases n with (_ | _ | k) | (_ | k)
    · rfl
    · rfl
    · dsimp only; split_ifs <;> dsimp only <;>
        simp only [Int.ofNat_eq_natCast] <;> norm_cast <;> omega
    · rfl
    · dsimp only; split_ifs <;> dsimp only <;> simp only [Int.negSucc_eq]
      · congr 1; norm_cast; omega
      · congr 1; norm_cast; omega

private noncomputable def pentTerm (x : ℝ) (n : ℤ) : ℝ :=
  (-1 : ℝ) ^ n * x ^ (n * (3 * n - 1) / 2)

private lemma summable_pentTerm {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (pentTerm x) := by
  have hnorm : Summable fun n : ℤ ↦ ‖pentTerm x n‖ := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hgeom : Summable fun k : ℕ ↦ x ^ k := summable_geometric_of_lt_one hx0.le hx1
    have hbd : ∀ k : ℕ, ∀ s : ℤ, s = (k : ℤ) ∨ s = -(k : ℤ) →
        (k : ℤ) ≤ s * (3 * s - 1) / 2 := fun k s hs ↦ by
      cases k with
      | zero => rcases hs with rfl | rfl <;> simp
      | succ m =>
        have hm0 : (0 : ℤ) ≤ (m + 1 : ℕ) := by positivity
        rcases hs with rfl | rfl
        · have := mul_le_mul_of_nonneg_left
            (show (2 : ℤ) ≤ 3 * ((m + 1 : ℕ) : ℤ) - 1 by omega) hm0
          omega
        · have := mul_le_mul_of_nonneg_left
            (show (2 : ℤ) ≤ 3 * ((m + 1 : ℕ) : ℤ) + 1 by omega) hm0
          have heq : (-((m + 1 : ℕ) : ℤ)) * (3 * (-((m + 1 : ℕ) : ℤ)) - 1) =
              ((m + 1 : ℕ) : ℤ) * (3 * ((m + 1 : ℕ) : ℤ) + 1) := by ring
          omega
    refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom,
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom⟩
    · dsimp only [pentTerm]
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
        Real.norm_of_nonneg hx0.le]
      simpa using zpow_le_zpow_right_of_le_one₀ hx0 hx1.le (hbd k k (Or.inl rfl))
    · dsimp only [pentTerm]
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow,
        Real.norm_of_nonneg hx0.le]
      simpa using zpow_le_zpow_right_of_le_one₀ hx0 hx1.le (hbd k (-k) (Or.inr rfl))
  exact hnorm.of_norm

private lemma pent_ediv (a : ℤ) (c : ℕ) (h : a * (3 * a - 1) = 2 * (c : ℤ)) :
    a * (3 * a - 1) / 2 = (c : ℤ) := by
  rw [h, Int.mul_ediv_cancel_left _ two_ne_zero]

private lemma pentTerm_block (x : ℝ) (m : ℕ) :
    pentTerm x (pentEquiv (.inr (m, 0))) + pentTerm x (pentEquiv (.inr (m, 1))) +
      pentTerm x (pentEquiv (.inr (m, 2))) + pentTerm x (pentEquiv (.inr (m, 3))) =
    (x ^ (6 * (m + 1) ^ 2 - (m + 1)) - x ^ (6 * (m + 1) ^ 2 + 5 * (m + 1) + 1)) +
      (x ^ (6 * (m + 1) ^ 2 + (m + 1)) - x ^ (6 * (m + 1) ^ 2 + 7 * (m + 1) + 2)) := by
  dsimp only [pentTerm, pentEquiv, Equiv.coe_fn_mk]
  have hle : m + 1 ≤ 6 * (m + 1) ^ 2 := by nlinarith
  rw [pent_ediv _ (6 * (m + 1) ^ 2 - (m + 1)) (by push_cast [Nat.cast_sub hle]; ring),
    pent_ediv _ (6 * (m + 1) ^ 2 + (m + 1)) (by push_cast; ring),
    pent_ediv _ (6 * (m + 1) ^ 2 + 5 * (m + 1) + 1) (by push_cast; ring),
    pent_ediv _ (6 * (m + 1) ^ 2 + 7 * (m + 1) + 2) (by push_cast; ring)]
  have hz0 : (-1 : ℝ) ^ (2 * ((m : ℤ) + 1)) = 1 := by
    rw [show 2 * ((m : ℤ) + 1) = ((2 * (m + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_mul]
    norm_num
  have hz1 : (-1 : ℝ) ^ (-(2 * ((m : ℤ) + 1))) = 1 := by rw [zpow_neg, hz0, inv_one]
  have hz2 : (-1 : ℝ) ^ (2 * ((m : ℤ) + 1) + 1) = -1 := by
    rw [zpow_add₀ (by norm_num), hz0, zpow_one, one_mul]
  have hz3 : (-1 : ℝ) ^ (-(2 * ((m : ℤ) + 1) + 1)) = -1 := by
    rw [zpow_neg, hz2, inv_neg, inv_one]
  rw [hz0, hz1, hz2, hz3]
  simp only [zpow_natCast, one_mul, neg_one_mul]
  ring

/-- Euler's pentagonal lower bound for $\omega_\infty(q)$: for all $q > 1$,
$1 - q^{-1} - q^{-2} + q^{-5} < \omega_\infty(q)$. -/
theorem one_sub_inv_sub_inv_sq_add_inv_pow_five_lt_omegaInf {q : ℝ} (hq : 1 < q) :
    1 - q⁻¹ - q⁻¹ ^ 2 + q⁻¹ ^ 5 < omegaInf q := by
  set x : ℝ := q⁻¹
  have hx0 : 0 < x := inv_pos.mpr (by linarith)
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ hq
  by_cases hneg : 1 - x - x ^ 2 + x ^ 5 ≤ 0
  · exact hneg.trans_lt (omegaInf_pos (hq.trans_le (le_abs_self q)))
  · have hpos : 0 < (1 - x) * (1 - x ^ 2 - x ^ 3 - x ^ 4) := by
      have hfac : 1 - x - x ^ 2 + x ^ 5 = (1 - x) * (1 - x ^ 2 - x ^ 3 - x ^ 4) := by ring
      linarith [lt_of_not_ge hneg]
    have h234 : x ^ 2 + x ^ 3 + x ^ 4 < 1 := by
      linarith [pos_of_mul_pos_right hpos (sub_pos.mpr hx1).le]
    have h7_12_15 : 0 < x ^ 7 - x ^ 12 - x ^ 15 := by
      have h5 := pow_lt_pow_right_of_lt_one₀ hx0 hx1 (by norm_num : 3 < 5)
      have h8 := pow_lt_pow_right_of_lt_one₀ hx0 hx1 (by norm_num : 4 < 8)
      have h158 : 0 < 1 - x ^ 5 - x ^ 8 := by linarith [show 0 < x ^ 2 by positivity]
      calc 0 < x ^ 7 * (1 - x ^ 5 - x ^ 8) := mul_pos (pow_pos hx0 7) h158
        _ = x ^ 7 - x ^ 12 - x ^ 15 := by ring
    have hpent : omegaInf q = ∑' n : ℤ, pentTerm x n := by
      rw [omegaInf_def]
      exact (tsum_pentagonal_eq_qPochhammerInf
        (norm_inv_lt_one (hq.trans_le (le_abs_self q)))).symm
    have hs_pull : Summable fun y : Sum (Fin 3) (ℕ × Fin 4) ↦ pentTerm x (pentEquiv y) :=
      pentEquiv.summable_iff.mpr (summable_pentTerm hx0 hx1)
    have hs_inl : Summable fun i : Fin 3 ↦ pentTerm x (pentEquiv (.inl i)) :=
      hs_pull.comp_injective Sum.inl_injective
    have hs_inr : Summable fun p : ℕ × Fin 4 ↦ pentTerm x (pentEquiv (.inr p)) :=
      hs_pull.comp_injective Sum.inr_injective
    let B : ℕ → ℝ := fun m ↦
      pentTerm x (pentEquiv (.inr (m, 0))) + pentTerm x (pentEquiv (.inr (m, 1))) +
        pentTerm x (pentEquiv (.inr (m, 2))) + pentTerm x (pentEquiv (.inr (m, 3)))
    have hB_nonneg : ∀ m : ℕ, 0 ≤ B m := fun m ↦ by
      dsimp only [B]; rw [pentTerm_block]
      have h1 := pow_le_pow_of_le_one hx0.le hx1.le
        (by omega : 6 * (m + 1) ^ 2 - (m + 1) ≤ 6 * (m + 1) ^ 2 + 5 * (m + 1) + 1)
      have h2 := pow_le_pow_of_le_one hx0.le hx1.le
        (by omega : 6 * (m + 1) ^ 2 + (m + 1) ≤ 6 * (m + 1) ^ 2 + 7 * (m + 1) + 2)
      linarith
    have hB_sum : Summable B := by
      rw [show B = fun m ↦ ∑ j : Fin 4, pentTerm x (pentEquiv (.inr (m, j))) from funext
        fun m ↦ by simp [B, Fin.sum_univ_four, add_assoc]]
      exact summable_sum fun j _ ↦ hs_inr.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hsum_split := @Summable.tsum_sum (Fin 3) (ℕ × Fin 4) ℝ _ _ _ _
      (fun y ↦ pentTerm x (pentEquiv y)) hs_inl hs_inr
    have hsplit : omegaInf q = (1 - x - x ^ 2) + ∑' m : ℕ, B m := by
      rw [hpent, ← pentEquiv.tsum_eq (pentTerm x), hsum_split, tsum_fintype, Fin.sum_univ_three]
      have hhead : pentTerm x (pentEquiv (.inl 0)) + pentTerm x (pentEquiv (.inl 1)) +
          pentTerm x (pentEquiv (.inl 2)) = 1 - x - x ^ 2 := by
        dsimp only [pentTerm, pentEquiv, Equiv.coe_fn_mk]
        norm_num [show (-1 : ℤ) * (3 * (-1 : ℤ) - 1) / 2 = 2 by norm_num]; ring
      have htail : (∑' p : ℕ × Fin 4, pentTerm x (pentEquiv (.inr p))) = ∑' m : ℕ, B m := by
        rw [hs_inr.tsum_prod]
        exact tsum_congr fun m ↦ by rw [tsum_fintype, Fin.sum_univ_four]
      rw [hhead, htail]
    have hB0 : x ^ 5 < B 0 := by
      have h0 : B 0 = (x ^ 5 - x ^ 12) + (x ^ 7 - x ^ 15) := by
        dsimp only [B]; rw [pentTerm_block]
        simp only [zero_add, one_pow, mul_one, Nat.reduceSub, Nat.reduceAdd]
      linarith
    have hB0_le : B 0 ≤ ∑' m : ℕ, B m := by
      simpa using hB_sum.sum_le_tsum (Finset.range 1) (fun m _ ↦ hB_nonneg m)
    linarith

/-- Corollary of the pentagonal lower bound:
$1 - q^{-1} - q^{-2} < \omega_\infty(q)$ for $q > 1$. -/
theorem one_sub_inv_sub_inv_sq_lt_omegaInf {q : ℝ} (hq : 1 < q) :
    1 - q⁻¹ - q⁻¹ ^ 2 < omegaInf q := by
  have h5 : 0 < q⁻¹ ^ 5 := pow_pos (inv_pos.mpr (by linarith)) 5
  linarith [one_sub_inv_sub_inv_sq_add_inv_pow_five_lt_omegaInf hq]

end PentagonalBound

/-! ### Monotonicity and alternating chains for $\omega_n(\pm q)$ -/

section OmegaChains

/-- For $q > 1$, each factor strictly decreases the finite product:
$\omega_{n+1}(q) < \omega_n(q)$. -/
theorem omegaProd_succ_lt {q : ℝ} (hq : 1 < q) (n : ℕ) :
    omegaProd (n + 1) q < omegaProd n q := by
  rw [omegaProd_succ]
  have hpos := omegaProd_pos hq n
  have hinv : 0 < q⁻¹ ^ (n + 1) := pow_pos (inv_pos.mpr (by linarith)) (n + 1)
  nlinarith

/-- For $q > 1$, the sequence $n \mapsto \omega_n(q)$ is strictly antitone. -/
theorem strictAnti_omegaProd {q : ℝ} (hq : 1 < q) : StrictAnti (fun n ↦ omegaProd n q) :=
  strictAnti_nat_of_succ_lt (omegaProd_succ_lt hq)

/-- For $q > 1$, the infinite limit strictly lies below every finite partial product:
$\omega_\infty(q) < \omega_n(q)$. -/
theorem omegaInf_lt_omegaProd {q : ℝ} (hq : 1 < q) (n : ℕ) : omegaInf q < omegaProd n q := by
  have hshift := (tendsto_omegaProd_atTop (hq.trans_le (le_abs_self q))).comp
    (Filter.tendsto_add_atTop_nat (n + 1))
  have hle : omegaInf q ≤ omegaProd (n + 1) q := le_of_tendsto hshift
    (Filter.Eventually.of_forall fun k ↦ (strictAnti_omegaProd hq).antitone (Nat.le_add_left _ _))
  exact hle.trans_lt (omegaProd_succ_lt hq n)

private lemma neg_inv_pow_even (q : ℝ) (k : ℕ) : (-q)⁻¹ ^ (2 * k) = q⁻¹ ^ (2 * k) := by
  rw [inv_neg, neg_pow, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma neg_inv_pow_odd (q : ℝ) (k : ℕ) :
    (-q)⁻¹ ^ (2 * k + 1) = -(q⁻¹ ^ (2 * k + 1)) := by
  rw [inv_neg, neg_pow, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]

private lemma two_step_odd_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (k : ℕ) :
    (1 - x ^ k) * (1 + x ^ (k + 1)) < 1 := by
  rw [show (1 - x ^ k) * (1 + x ^ (k + 1)) = 1 - x ^ k * (1 - x) - x ^ (2 * k + 1) by
    rw [pow_succ x k, show 2 * k + 1 = k + k + 1 by omega, pow_add, pow_succ]; ring]
  linarith [mul_pos (pow_pos hx0 k) (sub_pos.mpr hx1), pow_pos hx0 (2 * k + 1)]

/-- For all $q > 1$, the odd subsequence of $\omega_n(-q)$ decreases strictly:
$\omega_{2m+3}(-q) < \omega_{2m+1}(-q)$. -/
theorem omegaProd_neg_odd_step_lt {q : ℝ} (hq : 1 < q) (m : ℕ) :
    omegaProd (2 * m + 3) (-q) < omegaProd (2 * m + 1) (-q) := by
  rw [show 2 * m + 3 = (2 * m + 1 + 1) + 1 by omega, omegaProd_succ, omegaProd_succ, mul_assoc,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega, neg_inv_pow_even q (m + 1),
    neg_inv_pow_odd q (m + 1), sub_neg_eq_add]
  have hpos := omegaProd_pos_of_lt_neg_one (neg_lt_neg hq) (2 * m + 1)
  have hlt := two_step_odd_lt_one (inv_pos.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hq)
    (2 * (m + 1))
  nlinarith

/-- For $q > 1$, the odd subsequence $m \mapsto \omega_{2m+1}(-q)$ is strictly antitone. -/
theorem strictAnti_omegaProd_neg_odd {q : ℝ} (hq : 1 < q) :
    StrictAnti (fun m ↦ omegaProd (2 * m + 1) (-q)) :=
  strictAnti_nat_of_succ_lt fun m ↦ by
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]; exact omegaProd_neg_odd_step_lt hq m

/-- For $q > 1$, the infinite limit at $-q$ lies strictly below every odd partial product:
$\omega_\infty(-q) < \omega_{2m+1}(-q)$. -/
theorem omegaInf_neg_lt_omegaProd_neg_odd {q : ℝ} (hq : 1 < q) (m : ℕ) :
    omegaInf (-q) < omegaProd (2 * m + 1) (-q) := by
  have hlim := (tendsto_omegaProd_atTop (abs_neg_of_one_lt hq)).comp
    (Filter.tendsto_atTop_mono (fun k ↦ (by omega : k ≤ 2 * (k + (m + 1)) + 1)) Filter.tendsto_id)
  have hle : omegaInf (-q) ≤ omegaProd (2 * (m + 1) + 1) (-q) := le_of_tendsto hlim
    (Filter.Eventually.of_forall fun k ↦
      (strictAnti_omegaProd_neg_odd hq).antitone (Nat.le_add_left (m + 1) k))
  exact hle.trans_lt (by rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]; exact
    omegaProd_neg_odd_step_lt hq m)

/-- Under the sharp threshold $0 < q^2 - q - 1$ ($q > 1$), every even two-step factor at $-q$
strictly exceeds $1$: $1 < (1 + q^{-(2m+1)})(1 - q^{-(2m+2)})$. -/
theorem one_lt_one_add_inv_pow_odd_mul_one_sub_inv_pow_even {q : ℝ} (hq : 1 < q)
    (hq2 : 0 < q ^ 2 - q - 1) (m : ℕ) :
    1 < (1 + q⁻¹ ^ (2 * m + 1)) * (1 - q⁻¹ ^ (2 * m + 2)) := by
  have hx0 : 0 < q⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hx2 : 0 < 1 - q⁻¹ - q⁻¹ ^ 2 := by
    have hq0 : q ≠ 0 := by linarith
    rw [show 1 - q⁻¹ - q⁻¹ ^ 2 = (q ^ 2 - q - 1) / q ^ 2 by field_simp [hq0]]
    positivity
  have hxpow : q⁻¹ ^ (2 * m + 2) ≤ q⁻¹ ^ 2 := pow_le_pow_of_le_one hx0.le hx1.le (by omega)
  rw [show (1 + q⁻¹ ^ (2 * m + 1)) * (1 - q⁻¹ ^ (2 * m + 2)) =
      1 + q⁻¹ ^ (2 * m + 1) * (1 - q⁻¹ - q⁻¹ ^ (2 * m + 2)) by
    rw [pow_succ q⁻¹ (2 * m + 1)]; ring]
  linarith [mul_pos (pow_pos hx0 (2 * m + 1)) (by linarith : 0 < 1 - q⁻¹ - q⁻¹ ^ (2 * m + 2))]

/-- Under $q > 1$ and $0 < q^2 - q - 1$, the even subsequence of $\omega_n(-q)$ increases
strictly: $\omega_{2m}(-q) < \omega_{2m+2}(-q)$. -/
theorem omegaProd_neg_even_lt_step {q : ℝ} (hq : 1 < q) (hq2 : 0 < q ^ 2 - q - 1) (m : ℕ) :
    omegaProd (2 * m) (-q) < omegaProd (2 * m + 2) (-q) := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, omegaProd_succ, omegaProd_succ, mul_assoc,
    neg_inv_pow_odd q m, sub_neg_eq_add, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
    neg_inv_pow_even q (m + 1), show 2 * (m + 1) = 2 * m + 2 by omega]
  have hpos := omegaProd_pos_of_lt_neg_one (neg_lt_neg hq) (2 * m)
  have hgt := one_lt_one_add_inv_pow_odd_mul_one_sub_inv_pow_even hq hq2 m
  nlinarith

/-- Under $q > 1$ and $0 < q^2 - q - 1$, the even subsequence $m \mapsto \omega_{2m}(-q)$ is
strictly monotone. -/
theorem strictMono_omegaProd_neg_even {q : ℝ} (hq : 1 < q) (hq2 : 0 < q ^ 2 - q - 1) :
    StrictMono (fun m ↦ omegaProd (2 * m) (-q)) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]; exact omegaProd_neg_even_lt_step hq hq2 m

/-- Under $q > 1$ and $0 < q^2 - q - 1$, every even partial product at $-q$ lies strictly below
the infinite limit: $\omega_{2m}(-q) < \omega_\infty(-q)$. -/
theorem omegaProd_neg_even_lt_omegaInf_neg {q : ℝ} (hq : 1 < q) (hq2 : 0 < q ^ 2 - q - 1)
    (m : ℕ) : omegaProd (2 * m) (-q) < omegaInf (-q) := by
  have hlim := (tendsto_omegaProd_atTop (abs_neg_of_one_lt hq)).comp
    (Filter.tendsto_atTop_mono (fun k ↦ (by omega : k ≤ 2 * (k + (m + 1)))) Filter.tendsto_id)
  have hle : omegaProd (2 * (m + 1)) (-q) ≤ omegaInf (-q) := ge_of_tendsto hlim
    (Filter.Eventually.of_forall fun k ↦
      (strictMono_omegaProd_neg_even hq hq2).monotone (Nat.le_add_left (m + 1) k))
  have hstep : omegaProd (2 * m) (-q) < omegaProd (2 * (m + 1)) (-q) := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]; exact omegaProd_neg_even_lt_step hq hq2 m
  exact hstep.trans_le hle

/-- Under $q > 1$ and $0 < q^2 - q - 1$, the infinite product at $-q$ strictly exceeds $1$:
$1 < \omega_\infty(-q)$. -/
theorem one_lt_omegaInf_neg {q : ℝ} (hq : 1 < q) (hq2 : 0 < q ^ 2 - q - 1) :
    1 < omegaInf (-q) := by
  simpa using omegaProd_neg_even_lt_omegaInf_neg hq hq2 0

/-- Counterexample showing the necessity of $0 < q^2 - q - 1$: at $q = 3/2$,
$\omega_2(-3/2) = 25/27 < 1$. -/
theorem omegaProd_two_neg_three_halves_lt_one : omegaProd 2 (-3 / 2 : ℝ) < 1 := by
  rw [omegaProd_succ, omegaProd_one]; norm_num

end OmegaChains

/-! ### Gaussian $q$-binomial monotonicity and limit sandwiches for $q > 1$ -/

section QBinomPos

private lemma qBinomRatio_succ_eq {q : ℝ} (hq : 1 < |q|) {n k : ℕ} (hk : k + 1 ≤ n) :
    qBinomRatio q n (k + 1) =
      qBinomRatio q n k * ((1 - q⁻¹ ^ (n - k)) / (1 - q⁻¹ ^ (k + 1))) := by
  rw [qBinomRatio_def, qBinomRatio_def, omegaProd_succ k q,
    show n - k = (n - (k + 1)) + 1 by omega, omegaProd_succ (n - (k + 1)) q,
    show n - (k + 1) + 1 = n - k by omega]
  have h1nk := one_sub_inv_pow_ne_zero hq (by omega : 1 ≤ n - k)
  rw [div_mul_div_comm, show omegaProd k q * (omegaProd (n - (k + 1)) q *
      (1 - q⁻¹ ^ (n - k))) * (1 - q⁻¹ ^ (k + 1)) =
      omegaProd k q * (1 - q⁻¹ ^ (k + 1)) * omegaProd (n - (k + 1)) q *
        (1 - q⁻¹ ^ (n - k)) by ring,
    mul_div_mul_right _ _ h1nk]

/-- For $q > 1$ and $k + 1 \le \lfloor n / 2 \rfloor$,
$\binom{n}{k}_{q^{-1}} < \binom{n}{k+1}_{q^{-1}}$. -/
theorem qBinomRatio_lt_succ {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : k + 1 ≤ n / 2) :
    qBinomRatio q n k < qBinomRatio q n (k + 1) := by
  have hqabs : 1 < |q| := hq.trans_le (le_abs_self q)
  rw [qBinomRatio_succ_eq hqabs (by omega)]
  have hx0 : 0 < q⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hden : 0 < 1 - q⁻¹ ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hx0.le hx1 (by omega))
  have hpow := pow_lt_pow_right_of_lt_one₀ hx0 hx1 (by omega : k + 1 < n - k)
  exact lt_mul_of_one_lt_right (qBinomRatio_pos hqabs n k) ((one_lt_div hden).mpr (by linarith))

/-- For $q > 1$ and $\lceil n / 2 \rceil \le k < n$,
$\binom{n}{k+1}_{q^{-1}} < \binom{n}{k}_{q^{-1}}$. -/
theorem qBinomRatio_succ_lt {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk₁ : (n + 1) / 2 ≤ k)
    (hk₂ : k < n) : qBinomRatio q n (k + 1) < qBinomRatio q n k := by
  rw [← qBinomRatio_symm (Nat.le_of_lt hk₂), ← qBinomRatio_symm hk₂,
    show n - k = (n - (k + 1)) + 1 by omega]
  exact qBinomRatio_lt_succ hq (by omega)

/-- For $q > 1$ and $\lfloor n / 2 \rfloor \le k < n$,
$\binom{n}{k+1}_{q^{-1}} \le \binom{n}{k}_{q^{-1}}$. -/
theorem qBinomRatio_succ_le {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk₁ : n / 2 ≤ k)
    (hk₂ : k < n) : qBinomRatio q n (k + 1) ≤ qBinomRatio q n k := by
  by_cases heq : k < (n + 1) / 2
  · rw [← qBinomRatio_symm (Nat.le_of_lt hk₂), show n - k = k + 1 by omega]
  · exact (qBinomRatio_succ_lt hq (Nat.le_of_not_lt heq) hk₂).le

private lemma strictMonoOn_Iic_of_step {f : ℕ → ℝ} {u : ℕ}
    (hstep : ∀ k, k + 1 ≤ u → f k < f (k + 1)) : StrictMonoOn f (Set.Iic u) := by
  have hadd : ∀ a d, a + d + 1 ≤ u → f a < f (a + d + 1) := fun a d ↦ by
    induction d with
    | zero => exact hstep a
    | succ d ih => intro h; exact (ih (by omega)).trans (hstep (a + d + 1) h)
  intro a _ b hb hab
  simp only [Set.mem_Iic] at hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  rw [Nat.succ_eq_add_one, add_right_comm]; exact hadd a d (by omega)

private lemma strictAntiOn_Icc_of_step {f : ℕ → ℝ} {l u : ℕ}
    (hstep : ∀ k, l ≤ k → k < u → f (k + 1) < f k) : StrictAntiOn f (Set.Icc l u) := by
  have hadd : ∀ a d, l ≤ a → a + d + 1 ≤ u → f (a + d + 1) < f a := fun a d ha ↦ by
    induction d with
    | zero => intro h; exact hstep a ha (by omega)
    | succ d ih => intro h; exact (hstep (a + d + 1) (by omega) (by omega)).trans (ih (by omega))
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  rw [Nat.succ_eq_add_one, add_right_comm]; exact hadd a d ha.1 (by omega)

private lemma antitoneOn_Icc_of_step {f : ℕ → ℝ} {l u : ℕ}
    (hstep : ∀ k, l ≤ k → k < u → f (k + 1) ≤ f k) : AntitoneOn f (Set.Icc l u) := by
  have hadd : ∀ a d, l ≤ a → a + d ≤ u → f (a + d) ≤ f a := fun a d ha ↦ by
    induction d with
    | zero => intro _; simp
    | succ d ih => intro h; exact (hstep (a + d) (by omega) (by omega)).trans (ih (by omega))
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact hadd a d ha.1 hb.2

/-- Strict monotonicity of $k \mapsto \binom{n}{k}_{q^{-1}}$ on
$\{0, \dots, \lfloor n / 2 \rfloor\}$ for $q > 1$. -/
theorem strictMonoOn_qBinomRatio {q : ℝ} (hq : 1 < q) (n : ℕ) :
    StrictMonoOn (qBinomRatio q n) (Set.Iic (n / 2)) :=
  strictMonoOn_Iic_of_step fun _ hk ↦ qBinomRatio_lt_succ hq hk

/-- Strict antitonicity of $k \mapsto \binom{n}{k}_{q^{-1}}$ on
$\{\lceil n / 2 \rceil, \dots, n\}$ for $q > 1$. -/
theorem strictAntiOn_qBinomRatio {q : ℝ} (hq : 1 < q) (n : ℕ) :
    StrictAntiOn (qBinomRatio q n) (Set.Icc ((n + 1) / 2) n) :=
  strictAntiOn_Icc_of_step fun _ hk₁ hk₂ ↦ qBinomRatio_succ_lt hq hk₁ hk₂

/-- Antitonicity of $k \mapsto \binom{n}{k}_{q^{-1}}$ on
$\{\lfloor n / 2 \rfloor, \dots, n\}$ for $q > 1$. -/
theorem antitoneOn_qBinomRatio {q : ℝ} (hq : 1 < q) (n : ℕ) :
    AntitoneOn (qBinomRatio q n) (Set.Icc (n / 2) n) :=
  antitoneOn_Icc_of_step fun _ hk₁ hk₂ ↦ qBinomRatio_succ_le hq hk₁ hk₂

/-- Maximum at the middle index: for $q > 1$ and $k \le n$,
$\binom{n}{k}_{q^{-1}} \le \binom{n}{\lfloor n / 2 \rfloor}_{q^{-1}}$. -/
theorem qBinomRatio_le_mid {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n) :
    qBinomRatio q n k ≤ qBinomRatio q n (n / 2) := by
  by_cases hk : k ≤ n / 2
  · exact (strictMonoOn_qBinomRatio hq n).monotoneOn hk (le_refl (n / 2)) hk
  · exact antitoneOn_qBinomRatio hq n ⟨le_refl (n / 2), Nat.div_le_self n 2⟩ ⟨by omega, hkn⟩
      (by omega)

/-- Strict upper bound $\binom{n}{\lfloor n / 2 \rfloor}_{q^{-1}} < \omega_\infty(q)^{-1}$ for
$q > 1$. -/
theorem qBinomRatio_mid_lt_inv_omegaInf {q : ℝ} (hq : 1 < q) (n : ℕ) :
    qBinomRatio q n (n / 2) < (omegaInf q)⁻¹ := by
  have hqabs : 1 < |q| := hq.trans_le (le_abs_self q)
  have hden := mul_pos (omegaProd_pos hq (n / 2)) (omegaProd_pos hq (n - n / 2))
  rw [qBinomRatio_def, inv_eq_one_div, div_lt_div_iff₀ hden (omegaInf_pos hqabs), one_mul]
  have hle := (strictAnti_omegaProd hq).antitone (Nat.sub_le n (n / 2))
  calc omegaProd n q * omegaInf q
      < omegaProd n q * omegaProd (n / 2) q :=
        mul_lt_mul_of_pos_left (omegaInf_lt_omegaProd hq (n / 2)) (omegaProd_pos hq n)
    _ ≤ omegaProd (n - n / 2) q * omegaProd (n / 2) q :=
        mul_le_mul_of_nonneg_right hle (omegaProd_pos hq _).le
    _ = omegaProd (n / 2) q * omegaProd (n - n / 2) q := mul_comm _ _

/-- Under $q > 1$ and $0 < q^2 - q - 1$,
$\omega_\infty(q)^{-1} < (1 - q^{-1} - q^{-2})^{-1}$. -/
theorem inv_omegaInf_lt_inv_one_sub {q : ℝ} (hq : 1 < q) (hq2 : 0 < q ^ 2 - q - 1) :
    (omegaInf q)⁻¹ < (1 - q⁻¹ - q⁻¹ ^ 2)⁻¹ := by
  have hpos : 0 < 1 - q⁻¹ - q⁻¹ ^ 2 := by
    have hq0 : q ≠ 0 := by linarith
    rw [show 1 - q⁻¹ - q⁻¹ ^ 2 = (q ^ 2 - q - 1) / q ^ 2 by field_simp [hq0]]
    positivity
  exact inv_strictAnti₀ hpos (one_sub_inv_sub_inv_sq_lt_omegaInf hq)

/-- General lower bound $1 \le \binom{n}{k}_{q^{-1}}$ for $q > 1$ and $k \le n$. -/
theorem one_le_qBinomRatio {q : ℝ} (hq : 1 < q) {n k : ℕ} (hkn : k ≤ n) :
    1 ≤ qBinomRatio q n k := by
  have hqabs : 1 < |q| := hq.trans_le (le_abs_self q)
  by_cases hk : k ≤ n / 2
  · exact (qBinomRatio_zero_right hqabs n).symm.trans_le
      ((strictMonoOn_qBinomRatio hq n).monotoneOn (Nat.zero_le _) hk (Nat.zero_le k))
  · rw [← qBinomRatio_symm hkn]
    exact (qBinomRatio_zero_right hqabs n).symm.trans_le
      ((strictMonoOn_qBinomRatio hq n).monotoneOn (Nat.zero_le _) (show n - k ≤ n / 2 by omega)
        (Nat.zero_le _))

/-- Counterexample showing the necessity of $0 < q^2 - q - 1$: at $q = 3/2$,
$(1 - (3/2)^{-1} - (3/2)^{-2})^{-1} < 0 < \omega_\infty(3/2)^{-1}$. -/
theorem inv_one_sub_three_halves_lt_zero_lt_inv_omegaInf :
    (1 - (3 / 2 : ℝ)⁻¹ - (3 / 2 : ℝ)⁻¹ ^ 2)⁻¹ < 0 ∧ 0 < (omegaInf (3 / 2 : ℝ))⁻¹ :=
  ⟨by norm_num, inv_pos.mpr (omegaInf_pos (by norm_num))⟩

end QBinomPos

end QCalculus
