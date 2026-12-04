module

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.Chebyshev

import PaperLib.NumberTheory.ArithmeticFunction.DirichletHyperbola
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev Bounds, Bertrand's Postulate, Mertens Estimates, and Selberg's Symmetry Formula

This module collects five classical pillars of elementary prime number theory in a single
self-contained development built under standard Lean axioms on canonical `Mathlib` and
`PaperLib` carriers:

1. **Legendre's `p`-adic valuation of `n!` and Chebyshev's factorial identity**:
   exact valuation formulas `padicValNat p (n !) = ∑ i ∈ Ico 1 b, n / p ^ i`, the prime-power
   factorization of `n !`, the base-`p` digit-sum identity `(p - 1) * v_p(n!) = n - s_p(n)`,
   and Chebyshev's identity `log (n!) = ∑_{k=1}^n ψ(n / k)`.
2. **Chebyshev's two-sided linear bounds**:
   upper bounds `θ(x) ≤ 2 log 2 · x ≤ 4 log 2 · x` and explicit two-sided bounds
   `(log 2 / 3) · x ≤ ψ(x) ≤ (log 4 + 4) · x` for all `x ≥ 2`.
3. **Erdős's elementary estimates for Bertrand's postulate**:
   central binomial lower bound `4 ^ n ≤ (2n + 1) · C(2n, n)`, prime-power divisibility bound
   `p ^ (v_p(C(2n, n))) ≤ 2n`, exclusion of primes in `(2n / 3, n]`, and Bertrand's postulate
   `∃ p, p.Prime ∧ n < p ∧ p ≤ 2 * n` for `n ≥ 1`.
4. **Mertens's first and second prime-sum estimates**:
   explicit bounds `|∑_{p ≤ x} log p / p - log x| ≤ 7`,
   `|∑_{p ≤ x} 1 / p - log log x - B| ≤ 15 / log x` for `x ≥ 2`, and their `O(1)` asymptotic
   formulations.
5. **Selberg's fundamental asymptotic symmetry formula**:
   the log-derivation `logDerivArith`, the Selberg weight `Λ · log + Λ * Λ`, the algebraic
   identity `Λ · log + Λ * Λ = μ * log^2`, elementary Möbius-weighted logarithmic sums via
   Dirichlet's hyperbola estimate and discrete summation by parts, and Selberg's symmetry formula
   `ψ(x) log x + ∑_{1 ≤ n ≤ x} Λ(n) ψ(x / n) = 2 x log x + O(x)`.

## Main declarations

- `PaperLib.NumberTheory.UnitsIntPolyPrimes.legendre_padicValNat_factorial`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.legendre_factorial_eq_prod`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.legendre_padicValNat_factorial_sub_digits`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.legendre_padicValNat_factorial_le`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.chebyshev_log_factorial_eq_sum_psi`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.legendre_padicValNat_two_factorial_ten`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.legendre_padicValNat_five_factorial_twentyFive`
- `PaperLib.NumberTheory.UnitsIntPolyPrimes.chebyshevTheta_upper_twoLogTwo`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.chebyshevTheta_upper_fourLogTwo`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.chebyshevPsi_explicit_bounds`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.chebyshevPsi_twoSided_linearBounds`
- `PaperLib.NumberTheory.UnitsIntPolyPrimes.erdos_centralBinom_lower`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.erdos_primePow_dvd_centralBinom_le`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.erdos_no_middle_prime_dvd_centralBinom`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.bertrandPostulate_primeInInterval`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.bertrandPostulate_witness_ten`
- `PaperLib.NumberTheory.UnitsIntPolyPrimes.mertensFirst_explicit_bound`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.mertensSecond_explicit_bound`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.mertensFirstSecond_logSum_asymptotic`
- `PaperLib.NumberTheory.UnitsIntPolyPrimes.logDerivArith`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.selbergWeight`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.selberg_arith_identity`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.selbergSymmetryFormula_explicit`,
  `PaperLib.NumberTheory.UnitsIntPolyPrimes.selbergSymmetryFormula_vonMangoldt`
-/

public section

open scoped Nat ArithmeticFunction

namespace PaperLib.NumberTheory.UnitsIntPolyPrimes

open ArithmeticFunction (vonMangoldt moebius sigma zeta)
open Chebyshev (psi theta)
open Finset (Icc Ico)

/-! ### Private combinatorial and analytic helpers -/

private lemma Icc_one_succ (m : ℕ) : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma Icc_one_eq_insert_Ico {N : ℕ} (hN : 1 ≤ N) : Icc 1 N = insert N (Ico 1 N) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]; omega

private lemma mul_apply_eq_sum_divisors (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f * g) n = ∑ d ∈ n.divisors, f d * g (n / d) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b => f a * g b)]

private lemma sum_Icc_divisors_eq_sum_Icc_div {α : Type*} [AddCommMonoid α]
    (n : ℕ) (f : ℕ → ℕ → α) :
    ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, f d (m / d) =
      ∑ d ∈ Icc 1 n, ∑ k ∈ Icc 1 (n / d), f d k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun q => ⟨q.1 * q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hm1, hmn⟩, ⟨hdvd, _⟩⟩
    have hd1 : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hdl : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hdvd
    exact ⟨⟨hd1, hdl.trans hmn⟩, ⟨Nat.div_pos hdl hd1, Nat.div_le_div_right hmn⟩⟩
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
    rcases hq with ⟨⟨hd1, _⟩, ⟨hk1, hkn⟩⟩
    have hpos : 0 < q.1 * q.2 := Nat.mul_pos hd1 hk1
    have hle : q.1 * q.2 ≤ n := (Nat.mul_le_mul_left q.1 hkn).trans (Nat.mul_div_le n q.1)
    exact ⟨⟨hpos, hle⟩, ⟨dvd_mul_right q.1 q.2, hpos.ne'⟩⟩
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    exact Sigma.ext (Nat.mul_div_cancel' hp.2.1) HEq.rfl
  · rintro ⟨q1, q2⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q2 hq.1.1))
  · intro _ _; rfl

private lemma sum_divisors_swap {α : Type*} [AddCommMonoid α] {m : ℕ} (hm : 1 ≤ m)
    (f : ℕ → ℕ → α) :
    ∑ d ∈ m.divisors, f d (m / d) = ∑ d ∈ m.divisors, f (m / d) d := by
  have hmem : ∀ {d}, d ∈ m.divisors → m / d ∈ m.divisors := fun hd =>
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩
  refine Finset.sum_nbij (fun d => m / d) (fun _ hd => hmem hd) (fun a ha b hb hab => ?_)
    (fun d hd => ⟨m / d, hmem hd, Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)⟩)
    (fun d hd => by simp [Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)])
  dsimp at hab
  have h1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
  have h2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hb).1
  have hq : 0 < m / b := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hb).1)
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hb).1 (by omega))
  rw [hab] at h1
  exact Nat.eq_of_mul_eq_mul_right hq (h1.trans h2.symm)

private lemma floor_div_natCast_eq {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    refine le_antisymm ?_ ?_
    · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd), Nat.le_floor_iff hx]
      push_cast; exact (le_div_iff₀ hd_pos).mp (Nat.floor_le (div_nonneg hx hd_pos.le))
    · rw [Nat.le_floor_iff (div_nonneg hx hd_pos.le), le_div_iff₀ hd_pos]
      have h1 : ((⌊x⌋₊ / d * d : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d
      push_cast at h1; exact h1.trans (Nat.floor_le hx)

private lemma psi_eq_sum_Icc_one (x : ℝ) : psi x = ∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n := by
  rw [Chebyshev.psi_eq_sum_Icc]
  have hmem : (0 : ℕ) ∈ Icc 0 ⌊x⌋₊ := Finset.left_mem_Icc.mpr (Nat.zero_le _)
  rw [← Finset.add_sum_erase _ _ hmem]
  have herase : (Icc 0 ⌊x⌋₊).erase 0 = Icc 1 ⌊x⌋₊ := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [herase, ArithmeticFunction.map_zero, zero_add]

private lemma sum_Icc_mul_eq_summation_by_parts (a w : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 N, a k * w k = (∑ j ∈ Icc 1 N, a j) * w N -
      ∑ k ∈ Ico 1 N, (∑ j ∈ Icc 1 k, a j) * (w (k + 1) - w k) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIco : Ico 1 (m + 1) = insert m (Ico 1 m) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [Icc_one_succ, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih,
      hIco, Finset.sum_insert (by simp)]
    ring

private lemma mvt_sub_eq_mul {F f : ℝ → ℝ} {a b : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hderiv : ∀ t ≥ 1, HasDerivAt F (f t) t) :
    ∃ c ∈ Set.Ioo a b, F b - F a = f c * (b - a) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F f hab
    (fun t ht => (hderiv t (ha.trans ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hderiv t (ha.trans ht.1.le))
  exact ⟨c, hc, ((eq_div_iff (sub_pos.mpr hab).ne').mp hslope).symm⟩

private lemma abs_sum_Icc_sub_antideriv_le {f F : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ici 1)) (hf_nonneg : ∀ t ≥ 1, 0 ≤ f t)
    (hderiv : ∀ t ≥ 1, HasDerivAt F (f t) t) {y : ℝ} (hy : 1 ≤ y) :
    |(∑ m ∈ Icc 1 ⌊y⌋₊, f (m : ℝ)) - (F y - F 1)| ≤ f y := by
  set N := ⌊y⌋₊
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff y).mpr hy
  have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_le_y : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
  have hstep : ∀ m : ℕ, 1 ≤ m →
      f (m : ℝ) ≤ F ((m : ℝ) + 1) - F (m : ℝ) ∧
        F ((m : ℝ) + 1) - F (m : ℝ) ≤ f ((m : ℝ) + 1) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    obtain ⟨c, hc, hmul⟩ := mvt_sub_eq_mul hm1 (by linarith : (m : ℝ) < (m : ℝ) + 1) hderiv
    have hdiff : F ((m : ℝ) + 1) - F (m : ℝ) = f c := by linarith
    have hc1 : (1 : ℝ) ≤ c := hm1.trans hc.1.le
    rw [hdiff]
    exact ⟨hf_mono hm1 hc1 hc.1.le, hf_mono hc1 (by linarith : (1 : ℝ) ≤ (m : ℝ) + 1) hc.2.le⟩
  have htele : ∑ m ∈ Ico 1 N, (F ((m : ℝ) + 1) - F (m : ℝ)) = F (N : ℝ) - F 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using Finset.sum_Ico_sub (fun k : ℕ => F (k : ℝ)) hN1
  have hlo : ∑ m ∈ Ico 1 N, f (m : ℝ) ≤ F (N : ℝ) - F 1 := by
    rw [← htele]; exact Finset.sum_le_sum fun m hm => (hstep m (Finset.mem_Ico.mp hm).1).1
  have hhi : F (N : ℝ) - F 1 ≤ ∑ m ∈ Ico 1 N, f ((m : ℝ) + 1) := by
    rw [← htele]; exact Finset.sum_le_sum fun m hm => (hstep m (Finset.mem_Ico.mp hm).1).2
  have hsum_split : ∑ m ∈ Icc 1 N, f (m : ℝ) = (∑ m ∈ Ico 1 N, f (m : ℝ)) + f (N : ℝ) := by
    rw [Icc_one_eq_insert_Ico hN1, Finset.sum_insert (by simp), add_comm]
  have hsum_shift : ∑ m ∈ Ico 1 N, f ((m : ℝ) + 1) ≤ ∑ m ∈ Icc 1 N, f (m : ℝ) := by
    have h1 : ∑ m ∈ Ico 1 N, f ((m : ℝ) + 1) = ∑ k ∈ Icc 2 N, f (k : ℝ) := by
      refine Finset.sum_nbij (fun m => m + 1)
        (fun m hm => by simp only [Finset.mem_Ico, Finset.mem_Icc] at hm ⊢; omega)
        (fun a _ b _ hab => by dsimp at hab; omega)
        (fun k hk => by
          rw [Finset.mem_coe, Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by
            dsimp; omega⟩)
        (fun m _ => by push_cast; rfl)
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun k hk _ => hf_nonneg _ (by exact_mod_cast (Finset.mem_Icc.mp hk).1))
  have hfNy : f (N : ℝ) ≤ f y := hf_mono hN1' hy hN_le_y
  have htail : 0 ≤ F y - F (N : ℝ) ∧ F y - F (N : ℝ) ≤ f y := by
    rcases eq_or_lt_of_le hN_le_y with heq | hlt
    · rw [heq, sub_self]; exact ⟨le_rfl, hf_nonneg y hy⟩
    · obtain ⟨c, hc, hmul⟩ := mvt_sub_eq_mul hN1' hlt hderiv
      rw [hmul]
      have hfc_nn : 0 ≤ f c := hf_nonneg c (hN1'.trans hc.1.le)
      have hfc_le : f c ≤ f y := hf_mono (hN1'.trans hc.1.le) hy hc.2.le
      exact ⟨mul_nonneg hfc_nn (sub_nonneg.mpr hlt.le),
        (mul_le_mul hfc_le (by linarith : y - (N : ℝ) ≤ 1)
          (sub_nonneg.mpr hlt.le) (hf_nonneg y hy)).trans (by rw [mul_one])⟩
  rw [abs_le]; constructor <;> linarith

private lemma sum_Icc_inv_sqrt_le (N : ℕ) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp)]
    have hm1_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (m : ℝ) ^ 2 = 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; push_cast; ring
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
      rw [div_le_iff₀ hm1_pos]; nlinarith
    linarith

private lemma sum_Ico_abs_le_mul_sqrt {M : ℕ} {C : ℝ} (hC : 0 ≤ C) {g : ℕ → ℝ}
    (hg : ∀ k ∈ Ico 1 M, |g k| ≤ C * ((1 : ℝ) / Real.sqrt (k : ℝ))) :
    |∑ k ∈ Ico 1 M, g k| ≤ 2 * C * Real.sqrt (M : ℝ) := by
  have hsub : Ico 1 M ⊆ Icc 1 M := fun k hk => by
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢; omega
  calc |∑ k ∈ Ico 1 M, g k| ≤ ∑ k ∈ Ico 1 M, |g k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Ico 1 M, C * ((1 : ℝ) / Real.sqrt (k : ℝ)) := Finset.sum_le_sum hg
    _ ≤ ∑ k ∈ Icc 1 M, C * ((1 : ℝ) / Real.sqrt (k : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = C * ∑ k ∈ Icc 1 M, (1 : ℝ) / Real.sqrt (k : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (2 * Real.sqrt (M : ℝ)) := mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le M) hC
    _ = 2 * C * Real.sqrt (M : ℝ) := by ring

private lemma sum_Icc_inv_qsqrt_cube_le (N : ℕ) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / (Real.sqrt (Real.sqrt (k : ℝ))) ^ 3 ≤
      4 * Real.sqrt (Real.sqrt (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp)]
    set a := Real.sqrt (Real.sqrt ((m + 1 : ℕ) : ℝ))
    set b := Real.sqrt (Real.sqrt (m : ℝ))
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
    have hba : b ≤ a := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m))
    have ha4 : a ^ 4 = ((m + 1 : ℕ) : ℝ) := by
      rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    have hb4 : b ^ 4 = (m : ℝ) := by
      rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    have hdiff : (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) = 1 := by
      rw [show (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) = a ^ 4 - b ^ 4 by ring,
        ha4, hb4]; push_cast; ring
    have h1 : a ^ 2 * b ≤ a ^ 3 := by nlinarith [sq_nonneg a]
    have h2 : a * b ^ 2 ≤ a ^ 3 := by nlinarith [sq_nonneg b, mul_nonneg ha_pos.le hb_nn]
    have h3 : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hb_nn hba 3
    have hstep : (1 : ℝ) / a ^ 3 ≤ 4 * (a - b) := by
      rw [div_le_iff₀ (pow_pos ha_pos 3)]; nlinarith
    linarith

private lemma log_le_four_mul_qsqrt {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := by
  set s := Real.sqrt (Real.sqrt y)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hs4 : s ^ 4 = y := by
    rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith)]
  have hlog : Real.log y = 4 * Real.log s := by rw [← hs4, Real.log_pow]; norm_num
  linarith [Real.log_le_sub_one_of_pos hs_pos]

private lemma log_le_two_mul_sqrt {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log y = 2 * Real.log (Real.sqrt y) := by
    conv_lhs => rw [← Real.sq_sqrt (by linarith : (0 : ℝ) ≤ y)]
    rw [Real.log_pow]; norm_num
  linarith [Real.log_le_sub_one_of_pos hs_pos]

private lemma log_succ_sub_log_bounds {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ∧
      Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
  constructor
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [show Real.log ((k : ℝ) / ((k : ℝ) + 1)) = -Real.log (((k : ℝ) + 1) / (k : ℝ)) by
      rw [← Real.log_inv, inv_div]] at h1
    have h2 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -((1 : ℝ) / ((k : ℝ) + 1)) := by field_simp; ring
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    have h2 : ((k : ℝ) + 1) / (k : ℝ) - 1 = (1 : ℝ) / (k : ℝ) := by field_simp; ring
    linarith

private lemma abs_sum_log_sub_le {y : ℝ} (hy : 1 ≤ y) :
    |(∑ m ∈ Icc 1 ⌊y⌋₊, Real.log (m : ℝ)) - (y * Real.log y - y)| ≤ Real.log y + 1 := by
  let F : ℝ → ℝ := fun t => t * Real.log t - t
  have hderiv : ∀ t ≥ 1, HasDerivAt F (Real.log t) t := fun t ht => by
    have ht0 : t ≠ 0 := by linarith
    convert ((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht0)).sub (hasDerivAt_id' t) using 1
    field_simp; ring
  have hmono : MonotoneOn Real.log (Set.Ici 1) := fun a ha _ _ hab =>
    Real.log_le_log (by linarith [Set.mem_Ici.mp ha]) hab
  have hmain := abs_sum_Icc_sub_antideriv_le hmono (fun _ ht => Real.log_nonneg ht) hderiv hy
  have hF1 : F 1 = -1 := by simp [F]
  rw [hF1] at hmain
  rw [show (∑ m ∈ Icc 1 ⌊y⌋₊, Real.log (m : ℝ)) - (y * Real.log y - y) =
    ((∑ m ∈ Icc 1 ⌊y⌋₊, Real.log (m : ℝ)) - (F y - (-1))) + 1 by simp only [F]; ring]
  calc |((∑ m ∈ Icc 1 ⌊y⌋₊, Real.log (m : ℝ)) - (F y - (-1))) + 1|
      ≤ |(∑ m ∈ Icc 1 ⌊y⌋₊, Real.log (m : ℝ)) - (F y - (-1))| + |(1 : ℝ)| := abs_add_le _ _
    _ ≤ Real.log y + 1 := by rw [abs_one]; linarith

private lemma sum_Icc_moebius_err_sqrt_le {x C : ℝ} (hx : 1 ≤ x) (hC : 0 ≤ C) {E : ℕ → ℝ}
    (hE : ∀ d ∈ Icc 1 ⌊x⌋₊, |E d| ≤ C * Real.sqrt (x / (d : ℝ))) :
    |∑ d ∈ Icc 1 ⌊x⌋₊, (moebius d : ℝ) * E d| ≤ 2 * C * x := by
  set N := ⌊x⌋₊
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  calc |∑ d ∈ Icc 1 N, (moebius d : ℝ) * E d|
      ≤ ∑ d ∈ Icc 1 N, |(moebius d : ℝ) * E d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 N, C * Real.sqrt x * ((1 : ℝ) / Real.sqrt (d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hmu : |(moebius d : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        have hEd := hE d hd
        rw [Real.sqrt_div (by linarith)] at hEd
        rw [abs_mul]
        calc |(moebius d : ℝ)| * |E d|
            ≤ 1 * (C * (Real.sqrt x / Real.sqrt (d : ℝ))) :=
              mul_le_mul hmu hEd (abs_nonneg _) zero_le_one
          _ = C * Real.sqrt x * ((1 : ℝ) / Real.sqrt (d : ℝ)) := by ring
    _ = C * Real.sqrt x * ∑ d ∈ Icc 1 N, (1 : ℝ) / Real.sqrt (d : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * Real.sqrt x * (2 * Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le N) (by positivity)
    _ ≤ C * Real.sqrt x * (2 * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN_le) zero_le_two) (by positivity)
    _ = 2 * C * (Real.sqrt x * Real.sqrt x) := by ring
    _ = 2 * C * x := by rw [Real.mul_self_sqrt (by linarith)]

private lemma sum_Icc_moebius_err_qsqrt_le {x C : ℝ} (hx : 1 ≤ x) (hC : 0 ≤ C) {E : ℕ → ℝ}
    (hE : ∀ d ∈ Icc 1 ⌊x⌋₊, |E d| ≤ C * (Real.sqrt (Real.sqrt (x / (d : ℝ)))) ^ 3) :
    |∑ d ∈ Icc 1 ⌊x⌋₊, (moebius d : ℝ) * E d| ≤ 4 * C * x := by
  set N := ⌊x⌋₊
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  set sx := Real.sqrt (Real.sqrt x)
  have hsx4 : sx ^ 4 = x := by
    rw [show sx ^ 4 = (sx ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith)]
  calc |∑ d ∈ Icc 1 N, (moebius d : ℝ) * E d|
      ≤ ∑ d ∈ Icc 1 N, |(moebius d : ℝ) * E d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 N, C * sx ^ 3 * ((1 : ℝ) / (Real.sqrt (Real.sqrt (d : ℝ))) ^ 3) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hmu : |(moebius d : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        have hqdiv : Real.sqrt (Real.sqrt (x / (d : ℝ))) =
            sx / Real.sqrt (Real.sqrt (d : ℝ)) := by
          rw [Real.sqrt_div (by linarith), Real.sqrt_div (Real.sqrt_nonneg _)]
        rw [abs_mul]
        calc |(moebius d : ℝ)| * |E d|
            ≤ 1 * (C * (Real.sqrt (Real.sqrt (x / (d : ℝ)))) ^ 3) :=
              mul_le_mul hmu (hE d hd) (abs_nonneg _) zero_le_one
          _ = C * sx ^ 3 * ((1 : ℝ) / (Real.sqrt (Real.sqrt (d : ℝ))) ^ 3) := by
              rw [hqdiv, div_pow]; ring
    _ = C * sx ^ 3 * ∑ d ∈ Icc 1 N, (1 : ℝ) / (Real.sqrt (Real.sqrt (d : ℝ))) ^ 3 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C * sx ^ 3 * (4 * Real.sqrt (Real.sqrt (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_qsqrt_cube_le N) (by positivity)
    _ ≤ C * sx ^ 3 * (4 * sx) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hN_le))
            (by norm_num)) (by positivity)
    _ = 4 * C * sx ^ 4 := by ring
    _ = 4 * C * x := by rw [hsx4]

/-! ### Section 1: Legendre's `p`-adic Valuation of `n!` & Chebyshev's Factorial Identity -/

/-- Legendre's formula for the `p`-adic valuation of `n !`: for prime `p` and `Nat.log p n < b`,
`padicValNat p (n !) = ∑ i ∈ Finset.Ico 1 b, n / p ^ i`. -/
theorem legendre_padicValNat_factorial {p n b : ℕ} (hp : p.Prime) (hnb : Nat.log p n < b) :
    padicValNat p (n !) = ∑ i ∈ Ico 1 b, n / p ^ i := by
  rw [Nat.padicValNat_def]
  have : Fact p.Prime := ⟨hp⟩
  exact multiplicity_factorial hnb

/-- Legendre's prime-power factorization of `n !` over primes `p ≤ n`. -/
theorem legendre_factorial_eq_prod (n : ℕ) :
    n ! = ∏ p ∈ Nat.primesLE n, p ^ (∑ i ∈ Icc 1 (Nat.log p n), n / p ^ i) := by
  have hpf : (n !).primeFactors = Nat.primesLE n := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primesLE]
    exact ⟨fun ⟨hp, hdvd, _⟩ => ⟨(Nat.Prime.dvd_factorial hp).mp hdvd, hp⟩,
      fun ⟨hle, hp⟩ => ⟨hp, (Nat.Prime.dvd_factorial hp).mpr hle, Nat.factorial_ne_zero n⟩⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)]
  rw [Finsupp.prod, Nat.support_factorization, hpf]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.factorization_factorial (Nat.mem_primesLE.mp hp).2 (Nat.lt_succ_self _)]
  have hIco : Ico 1 (Nat.log p n + 1) = Icc 1 (Nat.log p n) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco]

/-- Legendre's exact digit-sum identity `(p - 1) * v_p(n!) = n - s_p(n)`. -/
theorem legendre_padicValNat_factorial_sub_digits {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * padicValNat p (n !) = n - (p.digits n).sum := by
  rw [Nat.padicValNat_def]; exact hp.sub_one_mul_multiplicity_factorial

/-- Upper bound `(p - 1) * v_p(n!) ≤ n` for every prime `p` and natural number `n`. -/
theorem legendre_padicValNat_factorial_le {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * padicValNat p (n !) ≤ n := by
  rw [legendre_padicValNat_factorial_sub_digits hp n]; exact Nat.sub_le n (p.digits n).sum

/-- Chebyshev's factorial identity: `log (n!) = ∑_{k=1}^n ψ(n / k)`. -/
theorem chebyshev_log_factorial_eq_sum_psi (n : ℕ) :
    Real.log (n ! : ℝ) = ∑ k ∈ Icc 1 n, psi ((n : ℝ) / k) := by
  have hlog_fact : Real.log (n ! : ℝ) = ∑ m ∈ Icc 1 n, Real.log (m : ℝ) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Icc_one_succ, Finset.sum_insert (by simp), Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity), ih]
  rw [hlog_fact]
  have hswap : ∑ m ∈ Icc 1 n, Real.log (m : ℝ) =
      ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, vonMangoldt (m / d) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← ArithmeticFunction.vonMangoldt_sum (n := m),
      sum_divisors_swap (Finset.mem_Icc.mp hm).1 (fun d _ => vonMangoldt d)]
  rw [hswap, sum_Icc_divisors_eq_sum_Icc_div n (fun _ k => vonMangoldt k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [psi_eq_sum_Icc_one, floor_div_natCast_eq (Nat.cast_nonneg n) k, Nat.floor_natCast]

/-- Concrete Legendre valuation witness: `v_2(10!) = 8`. -/
theorem legendre_padicValNat_two_factorial_ten : padicValNat 2 (10 !) = 8 := by
  rw [legendre_padicValNat_factorial Nat.prime_two (b := 4) (by decide)]; decide

/-- Concrete Legendre valuation witness: `v_5(25!) = 6`. -/
theorem legendre_padicValNat_five_factorial_twentyFive : padicValNat 5 (25 !) = 6 := by
  rw [legendre_padicValNat_factorial (by decide : Nat.Prime 5) (b := 3) (by decide)]; decide

/-! ### Section 2: Chebyshev's Two-Sided Linear Bounds -/

/-- Sharp Chebyshev upper bound `θ(x) ≤ 2 log 2 · x` for all `x ≥ 0`. -/
theorem chebyshevTheta_upper_twoLogTwo {x : ℝ} (hx : 0 ≤ x) :
    theta x ≤ 2 * Real.log 2 * x := by
  have h := Chebyshev.theta_le_log4_mul_x hx
  rw [show Real.log (4 : ℝ) = 2 * Real.log 2 by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num] at h
  exact h

/-- Chebyshev upper bound `θ(x) ≤ 4 log 2 · x` for all `x ≥ 0`. -/
theorem chebyshevTheta_upper_fourLogTwo {x : ℝ} (hx : 0 ≤ x) :
    theta x ≤ 4 * Real.log 2 * x := by
  have h := chebyshevTheta_upper_twoLogTwo hx
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith

/-- Explicit two-sided Chebyshev bounds `(log 2 / 3) · x ≤ ψ(x) ≤ (log 4 + 4) · x` for `x ≥ 2`. -/
theorem chebyshevPsi_explicit_bounds {x : ℝ} (hx : 2 ≤ x) :
    (Real.log 2 / 3) * x ≤ psi x ∧ psi x ≤ (Real.log 4 + 4) * x := by
  refine ⟨?_, Chebyshev.psi_le_const_mul_self (by linarith)⟩
  set n := ⌊x⌋₊
  have hn2 : 2 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx)
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  change (Real.log 2 / 3) * x ≤ psi (n : ℝ)
  by_cases hn7 : 7 ≤ n
  · have hge := Chebyshev.psi_ge_of_seven_le hn7
    have hn_real : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
    nlinarith
  · have hlog23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    have hpsi2 : Real.log 2 ≤ psi (2 : ℝ) := by
      rw [psi_eq_sum_Icc_one, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
      simpa [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two] using
        Finset.single_le_sum (f := fun k => vonMangoldt k)
          (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) (by decide : 2 ∈ Icc 1 2)
    have hpsi3 : 2 * Real.log 2 ≤ psi (3 : ℝ) := by
      rw [psi_eq_sum_Icc_one, show ⌊(3 : ℝ)⌋₊ = 3 by norm_num]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => vonMangoldt k)
        (by decide : ({2, 3} : Finset ℕ) ⊆ Icc 1 3)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      rw [Finset.sum_pair (by decide), ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three] at hsub
      norm_num at hsub; linarith
    have hpsi4 : 3 * Real.log 2 ≤ psi (4 : ℝ) := by
      rw [psi_eq_sum_Icc_one, show ⌊(4 : ℝ)⌋₊ = 4 by norm_num]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => vonMangoldt k)
        (by decide : ({2, 3, 4} : Finset ℕ) ⊆ Icc 1 4)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      have h4 : vonMangoldt 4 = Real.log 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by decide),
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]; norm_num
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), h4,
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two,
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three] at hsub
      norm_num at hsub; linarith
    rcases (show n = 2 ∨ n = 3 ∨ (4 ≤ n ∧ n ≤ 6) by omega) with hn2' | hn3' | ⟨hn4, hn6⟩
    · rw [hn2'] at hx_lt ⊢; norm_num at hx_lt ⊢; nlinarith
    · rw [hn3'] at hx_lt ⊢; norm_num at hx_lt ⊢; nlinarith
    · have := Chebyshev.psi_mono (by exact_mod_cast hn4 : (4 : ℝ) ≤ (n : ℝ))
      have : (n : ℝ) ≤ 6 := by exact_mod_cast hn6
      nlinarith

/-- Chebyshev's two-sided linear bounds for `Chebyshev.psi` on `[2, ∞)`. -/
theorem chebyshevPsi_twoSided_linearBounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℝ, 2 ≤ x → c₁ * x ≤ psi x ∧ psi x ≤ c₂ * x :=
  ⟨Real.log 2 / 3, Real.log 4 + 4,
    by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)],
    by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)],
    fun _ hx => chebyshevPsi_explicit_bounds hx⟩

/-! ### Section 3: Erdős's Proof of Bertrand's Postulate -/

/-- Erdős's lower bound on the central binomial coefficient:
`4 ^ n ≤ (2 * n + 1) * Nat.centralBinom n`. -/
theorem erdos_centralBinom_lower (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * Nat.centralBinom n :=
  Nat.four_pow_le_two_mul_add_one_mul_centralBinom n

/-- Erdős's prime-power upper bound: every prime power dividing `C(2n, n)` is at most `2n`. -/
theorem erdos_primePow_dvd_centralBinom_le {p n : ℕ} (hn : 1 ≤ n) :
    p ^ ((Nat.centralBinom n).factorization p) ≤ 2 * n := by
  rw [Nat.centralBinom_eq_two_mul_choose]; exact Nat.pow_factorization_choose_le (by omega)

/-- Erdős's middle-prime exclusion: for `n ≥ 3`, no prime `p ∈ (2n / 3, n]` divides `C(2n, n)`. -/
theorem erdos_no_middle_prime_dvd_centralBinom {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (hlo : 2 * n / 3 < p) (hhi : p ≤ n) : ¬ p ∣ Nat.centralBinom n := by
  have hfac := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
    (by omega : 2 < n) hhi (by omega : 2 * n < 3 * p)
  intro hdvd
  have hpos := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mp hdvd
  omega

/-- Bertrand's postulate via Erdős's central-binomial factorization bound (`n ≥ 512`) and
Landau's prime chain (`1 ≤ n < 512`): for every `n ≥ 1`, there is a prime `p` with `n < p ≤ 2n`. -/
theorem bertrandPostulate_primeInInterval {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n := by
  by_cases h512 : 512 ≤ n
  · by_contra hno
    push Not at hno
    have hlow : 4 ^ n < n * Nat.centralBinom n := by
      have h5 : ∀ m : ℕ, 5 ≤ m → 4 ^ m < m * Nat.centralBinom m := fun m hm => by
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
          have hrec := Nat.succ_mul_centralBinom_succ k
          have hstep : 4 * (k * Nat.centralBinom k) ≤ (k + 1) * Nat.centralBinom (k + 1) := by
            rw [hrec]; nlinarith
          calc 4 ^ (k + 1) = 4 * 4 ^ k := by ring
            _ < 4 * (k * Nat.centralBinom k) := by omega
            _ ≤ (k + 1) * Nat.centralBinom (k + 1) := hstep
      exact h5 n (by omega)
    have hup := Nat.mul_le_mul_left n (centralBinom_le_of_no_bertrand_prime n (by omega) hno)
    have hmain := bertrand_main_inequality h512
    linarith
  · have step : ∀ (q p : ℕ), p.Prime → p ≤ 2 * q →
        (n < q → ∃ r, r.Prime ∧ n < r ∧ r ≤ 2 * n) → n < p →
          ∃ r, r.Prime ∧ n < r ∧ r ≤ 2 * n :=
      fun q p hp _ ih hnp => if h : n < q then ih h else ⟨p, hp, hnp, by omega⟩
    refine step 317 631 (by norm_num) (by omega) (step 163 317 (by norm_num) (by omega)
      (step 83 163 (by norm_num) (by omega) (step 43 83 (by norm_num) (by omega)
      (step 23 43 (by norm_num) (by omega) (step 13 23 (by norm_num) (by omega)
      (step 7 13 (by norm_num) (by omega) (step 5 7 (by norm_num) (by omega)
      (step 3 5 (by norm_num) (by omega) (step 2 3 (by norm_num) (by omega)
        (fun h => ⟨2, by norm_num, by omega, by omega⟩)))))))))) (by omega)

/-- Concrete Bertrand witness at `n = 10` (`p = 11`). -/
theorem bertrandPostulate_witness_ten : ∃ p : ℕ, p.Prime ∧ 10 < p ∧ p ≤ 2 * 10 :=
  ⟨11, by decide, by omega, by omega⟩

/-! ### Section 4: Mertens's First and Second Prime-Sum Estimates -/

/-- Mertens's first estimate with explicit error bound `7` for all `x ≥ 2`. -/
theorem mertensFirst_explicit_bound {x : ℝ} (hx : 2 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤ 7 :=
  EulerProduct.abs_sum_primesLE_log_div_sub_log_le hx

/-- Mertens's second estimate with explicit error bound `15 / log x` for all `x ≥ 2`. -/
theorem mertensSecond_explicit_bound {x : ℝ} (hx : 2 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) -
      Real.log (Real.log x) - EulerProduct.meisselMertensConstant| ≤ 15 / Real.log x := by
  simpa [EulerProduct.mertensSecondSum_eq] using
    EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx

/-- Mertens's first and second prime-sum asymptotic estimates as `O(1)` remainders. -/
theorem mertensFirstSecond_logSum_asymptotic :
    ((fun x : ℝ => (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ)) - Real.log x)
      =O[Filter.atTop] (fun _ : ℝ => (1 : ℝ))) ∧
    ((fun x : ℝ => (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x))
      =O[Filter.atTop] (fun _ : ℝ => (1 : ℝ))) := by
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨7, Filter.eventually_atTop.mpr ⟨2, fun x hx => ?_⟩⟩
    simpa [Real.norm_eq_abs] using mertensFirst_explicit_bound hx
  · rw [Asymptotics.isBigO_iff]
    refine ⟨15 + |EulerProduct.meisselMertensConstant|,
      Filter.eventually_atTop.mpr ⟨Real.exp 1, fun x hx => ?_⟩⟩
    have hx2 : 2 ≤ x := (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans hx
    have hlog1 : 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 1) hx; rwa [Real.log_exp] at this
    have h2 := mertensSecond_explicit_bound hx2
    have hdiv : 15 / Real.log x ≤ 15 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have htri : |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x)| ≤
        |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) -
          EulerProduct.meisselMertensConstant| + |EulerProduct.meisselMertensConstant| := by
      simpa [sub_add_cancel] using abs_add_le
        ((∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) -
          EulerProduct.meisselMertensConstant) EulerProduct.meisselMertensConstant
    have hfin : |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x)| ≤
        15 + |EulerProduct.meisselMertensConstant| := by linarith
    simpa [Real.norm_eq_abs] using hfin

/-! ### Section 5: Selberg's Fundamental Asymptotic Symmetry Formula -/

/-- The logarithmic derivation `L f (n) = f(n) · log n` on real arithmetic functions. -/
noncomputable def logDerivArith (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ where
  toFun n := f n * Real.log (n : ℝ)
  map_zero' := by simp

/-- Unapplied definitional equation for `logDerivArith`. -/
theorem logDerivArith_def (f : ArithmeticFunction ℝ) :
    logDerivArith f = ⟨fun n => f n * Real.log (n : ℝ), by simp⟩ := by rfl

/-- Evaluation of `logDerivArith` at `n : ℕ`. -/
@[simp]
theorem logDerivArith_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    logDerivArith f n = f n * Real.log (n : ℝ) := by rfl

/-- Leibniz rule for `logDerivArith` with respect to Dirichlet convolution. -/
theorem logDerivArith_mul (f g : ArithmeticFunction ℝ) :
    logDerivArith (f * g) = logDerivArith f * g + f * logDerivArith g := by
  ext n
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [logDerivArith_apply, add_apply, ArithmeticFunction.mul_apply,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hmem := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1 : (x.1 : ℝ) ≠ 0 := by
      have : x.1 ≠ 0 := fun h => hn (by simpa [h] using hmem.1.symm)
      exact_mod_cast this
    have hx2 : (x.2 : ℝ) ≠ 0 := by
      have : x.2 ≠ 0 := fun h => hn (by simpa [h] using hmem.1.symm)
      exact_mod_cast this
    rw [← hmem.1, Nat.cast_mul, Real.log_mul hx1 hx2]; ring

/-- The Selberg weight `Λ · log + Λ * Λ` on `ℕ`. -/
noncomputable def selbergWeight : ArithmeticFunction ℝ :=
  logDerivArith vonMangoldt + vonMangoldt * vonMangoldt

/-- Unapplied definitional equation for `selbergWeight`. -/
theorem selbergWeight_def :
    selbergWeight = logDerivArith vonMangoldt + vonMangoldt * vonMangoldt := by rfl

/-- Evaluation of `selbergWeight` at `n : ℕ`. -/
@[simp]
theorem selbergWeight_apply (n : ℕ) :
    selbergWeight n = vonMangoldt n * Real.log (n : ℝ) + (vonMangoldt * vonMangoldt) n := by rfl

/-- Selberg's arithmetic identity: `Λ · log + Λ * Λ = μ * (log · log)`. -/
theorem selberg_arith_identity :
    selbergWeight = (moebius : ArithmeticFunction ℝ) * logDerivArith ArithmeticFunction.log := by
  have hlog_zeta : logDerivArith (zeta : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp
    · simp [ArithmeticFunction.zeta_apply, hn, ArithmeticFunction.log_apply]
  have h1 : (logDerivArith vonMangoldt +
    vonMangoldt * vonMangoldt) * (zeta : ArithmeticFunction ℝ) =
      logDerivArith ArithmeticFunction.log := by
    calc (logDerivArith vonMangoldt + vonMangoldt * vonMangoldt) * (zeta : ArithmeticFunction ℝ)
        = logDerivArith vonMangoldt * (zeta : ArithmeticFunction ℝ) +
          vonMangoldt * (vonMangoldt * (zeta : ArithmeticFunction ℝ)) := by rw [add_mul, mul_assoc]
      _ = logDerivArith vonMangoldt * (zeta : ArithmeticFunction ℝ) +
          vonMangoldt * logDerivArith (zeta : ArithmeticFunction ℝ) := by
          rw [ArithmeticFunction.vonMangoldt_mul_zeta, hlog_zeta]
      _ = logDerivArith (vonMangoldt * (zeta : ArithmeticFunction ℝ)) :=
        (logDerivArith_mul _ _).symm
      _ = logDerivArith ArithmeticFunction.log := by rw [ArithmeticFunction.vonMangoldt_mul_zeta]
  calc selbergWeight = selbergWeight * 1 := (mul_one _).symm
    _ = selbergWeight * ((zeta : ArithmeticFunction ℝ) * (moebius : ArithmeticFunction ℝ)) := by
        rw [ArithmeticFunction.coe_zeta_mul_coe_moebius]
    _ = (selbergWeight * (zeta : ArithmeticFunction ℝ)) * (moebius : ArithmeticFunction ℝ) :=
        (mul_assoc _ _ _).symm
    _ = logDerivArith ArithmeticFunction.log * (moebius : ArithmeticFunction ℝ) := by
        rw [selbergWeight_def, h1]
    _ = (moebius : ArithmeticFunction ℝ) * logDerivArith ArithmeticFunction.log := mul_comm _ _

/-- Pointwise divisor-sum form of Selberg's arithmetic identity. -/
theorem selberg_arith_identity_apply (n : ℕ) :
    vonMangoldt n * Real.log (n : ℝ) + ∑ d ∈ n.divisors, vonMangoldt d * vonMangoldt (n / d) =
      ∑ d ∈ n.divisors, (moebius d : ℝ) * (Real.log ((n / d : ℕ) : ℝ)) ^ 2 := by
  have h := congr_arg (fun f : ArithmeticFunction ℝ => f n) selberg_arith_identity
  rw [selbergWeight_apply, mul_apply_eq_sum_divisors, mul_apply_eq_sum_divisors] at h
  simpa [logDerivArith_apply, ArithmeticFunction.log_apply, sq] using h

/-- Elementary bound `|∑_{1 ≤ d ≤ ⌊x⌋₊} μ(d) / d| ≤ 2` for all `x ≥ 1`. -/
theorem abs_sum_moebius_div_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Icc 1 ⌊x⌋₊, (moebius d : ℝ) / (d : ℝ)| ≤ 2 := by
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hmob_sum : ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, (moebius d : ℝ) = (1 : ℝ) := by
    have hinner : ∀ m ∈ Icc 1 N,
        ∑ d ∈ m.divisors, (moebius d : ℝ) = if m = 1 then (1 : ℝ) else 0 := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have h1 := congr_arg (fun f : ArithmeticFunction ℝ => f m)
        (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
      rw [mul_apply_eq_sum_divisors, ArithmeticFunction.one_apply] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hq0 : m / d ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_dvd_of_pos hdvd (by omega))).ne'
      simp [ArithmeticFunction.zeta_apply, hq0]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Icc 1 N) 1]; simp [Finset.mem_Icc, hN1]
  have hswap : (1 : ℝ) = ∑ d ∈ Icc 1 N, (moebius d : ℝ) * ((N / d : ℕ) : ℝ) := by
    rw [← hmob_sum, sum_Icc_divisors_eq_sum_Icc_div N (fun d _ => (moebius d : ℝ))]
    exact Finset.sum_congr rfl fun _ _ => by simp [Finset.sum_const, Nat.card_Icc, mul_comm]
  have hx_mul : x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) / (d : ℝ)) =
      1 + ∑ d ∈ Icc 1 N, (moebius d : ℝ) * (x / (d : ℝ) - ((N / d : ℕ) : ℝ)) := by
    rw [hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have herr : |∑ d ∈ Icc 1 N, (moebius d : ℝ) * (x / (d : ℝ) - ((N / d : ℕ) : ℝ))| ≤ (N : ℝ) := by
    calc |∑ d ∈ Icc 1 N, (moebius d : ℝ) * (x / (d : ℝ) - ((N / d : ℕ) : ℝ))|
        ≤ ∑ d ∈ Icc 1 N, |(moebius d : ℝ) * (x / (d : ℝ) - ((N / d : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [abs_mul]
          have hmu : |(moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hfl : N / d = ⌊x / (d : ℝ)⌋₊ := (floor_div_natCast_eq (by linarith) d).symm
          have hnn : 0 ≤ x / (d : ℝ) - ((N / d : ℕ) : ℝ) := by
            rw [hfl]; exact sub_nonneg.mpr (Nat.floor_le (by positivity))
          have hle : x / (d : ℝ) - ((N / d : ℕ) : ℝ) ≤ 1 := by
            rw [hfl]; linarith [Nat.lt_floor_add_one (x / (d : ℝ))]
          rw [abs_of_nonneg hnn]
          exact (mul_le_mul hmu hle hnn zero_le_one).trans (by rw [one_mul])
      _ = (N : ℝ) := by simp [Nat.card_Icc]
  have hbound : |x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) / (d : ℝ))| ≤ 2 * x := by
    rw [hx_mul]
    have t := abs_add_le (1 : ℝ)
      (∑ d ∈ Icc 1 N, (moebius d : ℝ) * (x / (d : ℝ) - ((N / d : ℕ) : ℝ)))
    rw [abs_one] at t; linarith
  rw [abs_mul, abs_of_pos (by linarith : 0 < x)] at hbound
  exact le_of_mul_le_mul_left (by linarith) (by linarith : 0 < x)

private lemma exists_abs_sum_Icc_card_divisors_floor_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      |(∑ m ∈ Icc 1 ⌊y⌋₊, (sigma 0 m : ℝ)) -
        (y * Real.log y + (2 * Real.eulerMascheroniConstant - 1) * y)| ≤ C * Real.sqrt y := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := Nat.exists_abs_sum_Icc_card_divisors_sub_le
  set c := 2 * Real.eulerMascheroniConstant - 1
  refine ⟨C₀ + 3 + |c|, by positivity, fun y hy => ?_⟩
  set t := ⌊y⌋₊
  have ht1 : 1 ≤ t := (Nat.one_le_floor_iff y).mpr hy
  have ht_le : (t : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt : y < (t : ℝ) + 1 := Nat.lt_floor_add_one y
  have h1_le_sqrt : 1 ≤ Real.sqrt y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy
  have hlog_diff : |y * Real.log y - (t : ℝ) * Real.log (t : ℝ)| ≤ 3 * Real.sqrt y := by
    rcases eq_or_lt_of_le ht_le with heq | hlt
    · rw [heq, sub_self, abs_zero]; positivity
    · have ht1' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      have hg_deriv : ∀ u ≥ 1, HasDerivAt (fun s : ℝ => s * Real.log s) (Real.log u + 1) u :=
        fun u hu => by
          convert (hasDerivAt_id' u).mul (Real.hasDerivAt_log (by linarith)) using 1; field_simp
      obtain ⟨ξ, hξ, hmul⟩ := mvt_sub_eq_mul ht1' hlt hg_deriv
      rw [hmul, abs_of_nonneg (mul_nonneg (by linarith [Real.log_nonneg (ht1'.trans hξ.1.le)])
        (sub_nonneg.mpr hlt.le))]
      have hlog_xi : Real.log ξ ≤ Real.log y := Real.log_le_log (by linarith [hξ.1]) hξ.2.le
      have h1 : (Real.log ξ + 1) * (y - (t : ℝ)) ≤ (Real.log y + 1) * 1 :=
        mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr hlt.le)
          (by linarith [Real.log_nonneg hy])
      linarith [log_le_two_mul_sqrt hy]
  have hlin_diff : |c * y - c * (t : ℝ)| ≤ |c| * Real.sqrt y := by
    rw [show c * y - c * (t : ℝ) = c * (y - (t : ℝ)) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr ht_le)]
    nlinarith [abs_nonneg c]
  set a₁ := (∑ m ∈ Icc 1 t, (sigma 0 m : ℝ)) - ((t : ℝ) * Real.log (t : ℝ) + c * (t : ℝ))
  set a₂ := y * Real.log y - (t : ℝ) * Real.log (t : ℝ)
  set a₃ := c * y - c * (t : ℝ)
  rw [show (∑ m ∈ Icc 1 t, (sigma 0 m : ℝ)) - (y * Real.log y + c * y) = a₁ - a₂ - a₃ by
    simp only [a₁, a₂, a₃]; ring]
  have hD := hC₀ t ht1
  have hC₀_y : C₀ * Real.sqrt (t : ℝ) ≤ C₀ * Real.sqrt y :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht_le) hC₀_pos.le
  nlinarith [abs_sub (a₁ - a₂) a₃, abs_sub a₁ a₂]

/-- Elementary Möbius-logarithm bound:
`∑_{1 ≤ d ≤ ⌊x⌋₊} μ(d) log(x / d) / d = O(1)` uniformly for `x ≥ 1`. -/
theorem sum_moebius_log_div_isBigO :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |∑ d ∈ Icc 1 ⌊x⌋₊, (moebius d : ℝ) * Real.log (x / (d : ℝ)) / (d : ℝ)| ≤ C := by
  obtain ⟨C₁, hC₁_pos, hD⟩ := exists_abs_sum_Icc_card_divisors_floor_sub_le
  set c := 2 * Real.eulerMascheroniConstant - 1
  refine ⟨1 + 2 * |c| + 2 * C₁, fun x hx => ?_⟩
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hconv : ∀ m : ℕ, 1 ≤ m →
      ∑ d ∈ m.divisors, (moebius d : ℝ) * (sigma 0 (m / d) : ℝ) = 1 := by
    intro m hm
    have hsig : ((sigma 0 : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) =
        (zeta : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) := by
      ext k
      by_cases hk : k = 0
      · subst hk; simp
      · rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.sigma_zero_apply,
          mul_apply_eq_sum_divisors]
        have h1 : ∑ d ∈ k.divisors, (zeta : ArithmeticFunction ℝ) d *
            (zeta : ArithmeticFunction ℝ) (k / d) = ∑ _d ∈ k.divisors, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdvd := (Nat.mem_divisors.mp hd).1
          have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd (by omega)).ne'
          have hq0 : k / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd)
            (Nat.pos_of_dvd_of_pos hdvd (by omega))).ne'
          simp [ArithmeticFunction.zeta_apply, hd0, hq0]
        rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hmul : (moebius : ArithmeticFunction ℝ) *
        ((sigma 0 : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) =
          (zeta : ArithmeticFunction ℝ) := by
      rw [hsig, ← mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
    have heval := congr_arg (fun f : ArithmeticFunction ℝ => f m) hmul
    rw [mul_apply_eq_sum_divisors, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply] at heval
    simpa [show m ≠ 0 by omega] using heval
  have hsum_N : (N : ℝ) =
      ∑ d ∈ Icc 1 N, (moebius d : ℝ) * (∑ k ∈ Icc 1 (N / d), (sigma 0 k : ℝ)) := by
    have h1 : (N : ℝ) =
      ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, (moebius d : ℝ) * (sigma 0 (m / d) : ℝ) := by
      simpa [Nat.card_Icc] using
        Finset.sum_congr rfl (fun m hm => (hconv m (Finset.mem_Icc.mp hm).1).symm)
    rw [h1, sum_Icc_divisors_eq_sum_Icc_div N (fun d k => (moebius d : ℝ) * (sigma 0 k : ℝ))]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  set E : ℕ → ℝ := fun d =>
    (∑ k ∈ Icc 1 (N / d), (sigma 0 k : ℝ)) -
      ((x / (d : ℝ)) * Real.log (x / (d : ℝ)) + c * (x / (d : ℝ)))
  have hdecomp : x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) * Real.log (x / (d : ℝ)) / (d : ℝ)) =
      (N : ℝ) - c * x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) / (d : ℝ)) -
      ∑ d ∈ Icc 1 N, (moebius d : ℝ) * E d := by
    rw [hsum_N, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [E]; ring
  have herr : |∑ d ∈ Icc 1 N, (moebius d : ℝ) * E d| ≤ 2 * C₁ * x := by
    refine sum_Icc_moebius_err_sqrt_le hx hC₁_pos.le fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hxd : 1 ≤ x / (d : ℝ) := (one_le_div hd_pos).mpr
      ((by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ (N : ℝ)).trans hN_le)
    have hfl : N / d = ⌊x / (d : ℝ)⌋₊ := (floor_div_natCast_eq (by linarith) d).symm
    simpa [E, hfl] using hD (x / (d : ℝ)) hxd
  have hcx : |c * x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) / (d : ℝ))| ≤ 2 * |c| * x := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < x)]
    have := mul_le_mul_of_nonneg_left (abs_sum_moebius_div_le hx)
      (mul_nonneg (abs_nonneg c) (by linarith : (0 : ℝ) ≤ x)); linarith
  have hbound : |x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) * Real.log (x / (d : ℝ)) / (d : ℝ))| ≤
      (1 + 2 * |c| + 2 * C₁) * x := by
    rw [hdecomp]
    have hN_abs : |(N : ℝ)| ≤ x := by rw [abs_of_nonneg (Nat.cast_nonneg N)]; exact hN_le
    nlinarith [abs_sub ((N : ℝ) - c * x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) / (d : ℝ)))
      (∑ d ∈ Icc 1 N, (moebius d : ℝ) * E d),
      abs_sub (N : ℝ) (c * x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) / (d : ℝ)))]
  rw [abs_mul, abs_of_pos (by linarith : 0 < x)] at hbound
  exact le_of_mul_le_mul_left (by linarith) (by linarith : 0 < x)

private lemma exists_abs_sum_Icc_card_divisors_mul_log_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      |(∑ k ∈ Icc 1 ⌊y⌋₊, (sigma 0 k : ℝ) * Real.log (k : ℝ)) -
        (y * (Real.log y) ^ 2 + (2 * Real.eulerMascheroniConstant - 2) * y * Real.log y +
          (2 - 2 * Real.eulerMascheroniConstant) * y)| ≤
        C * (Real.sqrt (Real.sqrt y)) ^ 3 := by
  obtain ⟨C₀, hC₀_pos, hD⟩ := Nat.exists_abs_sum_Icc_card_divisors_sub_le
  set c := 2 * Real.eulerMascheroniConstant - 1
  have hint : ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 1 ≤ M →
      |(∑ k ∈ Icc 1 M, (sigma 0 k : ℝ) * Real.log (k : ℝ)) -
        ((M : ℝ) * (Real.log (M : ℝ)) ^ 2 + (c - 1) * (M : ℝ) * Real.log (M : ℝ) +
          (1 - c) * (M : ℝ))| ≤ K * (Real.sqrt (Real.sqrt (M : ℝ))) ^ 3 := by
    refine ⟨6 * C₀ + 12 + 3 * |c|, by positivity, fun M hM => ?_⟩
    set D : ℕ → ℝ := fun k => ∑ j ∈ Icc 1 k, (sigma 0 j : ℝ)
    set E : ℕ → ℝ := fun k => D k - ((k : ℝ) * Real.log (k : ℝ) + c * (k : ℝ))
    have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    set sM := Real.sqrt (Real.sqrt (M : ℝ))
    have hsM_ge1 : 1 ≤ sM := by
      have h1 : 1 ≤ Real.sqrt (M : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM_real
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    have hsqrtM_le : Real.sqrt (M : ℝ) ≤ sM ^ 3 := by
      have hsq : sM ^ 2 = Real.sqrt (M : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
      nlinarith
    have hsbp := sum_Icc_mul_eq_summation_by_parts
      (fun k => (sigma 0 k : ℝ)) (fun k => Real.log (k : ℝ)) M hM
    set δ : ℕ → ℝ := fun k => (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) - 1
    have hδ_le : ∀ k : ℕ, 1 ≤ k → |δ k| ≤ (1 : ℝ) / (k : ℝ) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hb := log_succ_sub_log_bounds hk
      have hhi : δ k ≤ 0 := by
        have := (mul_le_mul_of_nonneg_left hb.2 hk_pos.le).trans
          (by rw [mul_one_div_cancel hk_pos.ne'])
        linarith
      have hlo : -((1 : ℝ) / (k : ℝ)) ≤ δ k := by
        have h1 : (k : ℝ) / ((k : ℝ) + 1) ≤
          (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hb.1 hk_pos.le
        have h2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ (1 : ℝ) / (k : ℝ) :=
          one_div_le_one_div_of_le hk_pos (by linarith)
        have h3 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -((1 : ℝ) / ((k : ℝ) + 1)) := by field_simp; ring
        linarith
      rw [abs_le]; exact ⟨hlo, hhi.trans (by positivity)⟩
    have hIco_eq : ∑ k ∈ Ico 1 M, D k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
        (∑ k ∈ Ico 1 M, Real.log (k : ℝ)) + c * ((M : ℝ) - 1) +
        (∑ k ∈ Ico 1 M, δ k * Real.log (k : ℝ)) + (∑ k ∈ Ico 1 M, c * δ k) +
        (∑ k ∈ Ico 1 M, E k * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ))) := by
      have hterm : ∀ k ∈ Ico 1 M,
          D k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
            Real.log (k : ℝ) + c + δ k * Real.log (k : ℝ) + c * δ k +
              E k * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := fun k _ => by
        simp only [E, δ, Nat.cast_add, Nat.cast_one]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, Nat.cast_sub hM, Nat.cast_one]
      ring
    have hsum_log_err : |(∑ k ∈ Ico 1 M, Real.log (k : ℝ)) -
        ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ))| ≤ 2 * Real.log (M : ℝ) + 1 := by
      have hsplit : ∑ k ∈ Icc 1 M, Real.log (k : ℝ) =
          (∑ k ∈ Ico 1 M, Real.log (k : ℝ)) + Real.log (M : ℝ) := by
        rw [Icc_one_eq_insert_Ico hM, Finset.sum_insert (by simp), add_comm]
      have h1 := abs_sum_log_sub_le hM_real
      rw [Nat.floor_natCast, hsplit] at h1
      have hrew : (∑ k ∈ Ico 1 M, Real.log (k : ℝ)) - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) =
        ((∑ k ∈ Ico 1 M, Real.log (k : ℝ)) + Real.log (M : ℝ) -
          ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ))) - Real.log (M : ℝ) := by ring
      rw [hrew]
      have t1 := abs_sub ((∑ k ∈ Ico 1 M, Real.log (k : ℝ)) + Real.log (M : ℝ) -
        ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ))) (Real.log (M : ℝ))
      rw [abs_of_nonneg (Real.log_nonneg hM_real)] at t1; linarith
    have hδ_log : |∑ k ∈ Ico 1 M, δ k * Real.log (k : ℝ)| ≤ 4 * Real.sqrt (M : ℝ) := by
      have h := sum_Ico_abs_le_mul_sqrt (M := M) (C := 2) zero_le_two
        (g := fun k => δ k * Real.log (k : ℝ)) fun k hk => by
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
          rw [abs_mul, abs_of_nonneg (Real.log_nonneg hk_real)]
          calc |δ k| * Real.log (k : ℝ)
              ≤ ((1 : ℝ) / (k : ℝ)) * (2 * Real.sqrt (k : ℝ)) :=
                mul_le_mul (hδ_le k hk1) (log_le_two_mul_sqrt hk_real)
                  (Real.log_nonneg hk_real) (by positivity)
            _ = 2 * ((1 : ℝ) / Real.sqrt (k : ℝ)) := by
                have hsq := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (k : ℝ))
                field_simp [hsk_pos.ne']; linarith
      linarith
    have hδ_c : |∑ k ∈ Ico 1 M, c * δ k| ≤ 2 * |c| * Real.sqrt (M : ℝ) :=
      sum_Ico_abs_le_mul_sqrt (abs_nonneg c) fun k hk => by
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hsq_le : Real.sqrt (k : ℝ) ≤ (k : ℝ) :=
          (Real.sqrt_le_sqrt (by nlinarith : (k : ℝ) ≤ (k : ℝ) * (k : ℝ))).trans
            (Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ (k : ℝ))).le
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((hδ_le k hk1).trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) hsq_le))
          (abs_nonneg c)
    have hE_sum : |∑ k ∈ Ico 1 M, E k * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ))| ≤
        2 * C₀ * Real.sqrt (M : ℝ) :=
      sum_Ico_abs_le_mul_sqrt hC₀_pos.le fun k hk => by
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hb := log_succ_sub_log_bounds hk1
        have hpd : 0 ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) :=
          (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)).trans hb.1
        rw [abs_mul, abs_of_nonneg hpd]
        calc |E k| * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ))
            ≤ (C₀ * Real.sqrt (k : ℝ)) * ((1 : ℝ) / (k : ℝ)) :=
              mul_le_mul (hD k hk1) hb.2 hpd (by positivity)
          _ = C₀ * ((1 : ℝ) / Real.sqrt (k : ℝ)) := by
              have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
              have hsq := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (k : ℝ))
              field_simp [hsk_pos.ne']; linarith
    have hEM_log : |E M * Real.log (M : ℝ)| ≤ 4 * C₀ * sM ^ 3 := by
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg hM_real)]
      have hsq : Real.sqrt (M : ℝ) = sM ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
      calc |E M| * Real.log (M : ℝ) ≤ (C₀ * Real.sqrt (M : ℝ)) * (4 * sM) :=
            mul_le_mul (hD M hM) (log_le_four_mul_qsqrt hM_real)
              (Real.log_nonneg hM_real) (by positivity)
        _ = 4 * C₀ * sM ^ 3 := by rw [hsq]; ring
    have htotal_eq :
        (∑ k ∈ Icc 1 M, (sigma 0 k : ℝ) * Real.log (k : ℝ)) -
          ((M : ℝ) * (Real.log (M : ℝ)) ^ 2 + (c - 1) * (M : ℝ) * Real.log (M : ℝ) +
            (1 - c) * (M : ℝ)) =
        E M * Real.log (M : ℝ) -
          ((∑ k ∈ Ico 1 M, Real.log (k : ℝ)) - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ))) +
          c - (∑ k ∈ Ico 1 M, δ k * Real.log (k : ℝ)) - (∑ k ∈ Ico 1 M, c * δ k) -
          (∑ k ∈ Ico 1 M, E k * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ))) := by
      rw [hsbp]
      change D M * Real.log (M : ℝ) -
        (∑ k ∈ Ico 1 M, D k * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) - _ = _
      rw [hIco_eq, show D M = (M : ℝ) * Real.log (M : ℝ) + c * (M : ℝ) + E M by simp [E]]; ring
    rw [htotal_eq]
    have hlogM_le : Real.log (M : ℝ) ≤ 2 * sM ^ 3 :=
      (log_le_two_mul_sqrt hM_real).trans (by linarith)
    have h1_le_s3 : (1 : ℝ) ≤ sM ^ 3 := one_le_pow₀ hsM_ge1
    set a₁ := E M * Real.log (M : ℝ)
    set a₂ := (∑ k ∈ Ico 1 M, Real.log (k : ℝ)) - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ))
    set a₄ := ∑ k ∈ Ico 1 M, δ k * Real.log (k : ℝ)
    set a₅ := ∑ k ∈ Ico 1 M, c * δ k
    set a₆ := ∑ k ∈ Ico 1 M, E k * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ))
    have hb : |a₁ - a₂ + c - a₄ - a₅ - a₆| ≤ |a₁| + |a₂| + |c| + |a₄| + |a₅| + |a₆| := by
      linarith [abs_sub (a₁ - a₂ + c - a₄ - a₅) a₆, abs_sub (a₁ - a₂ + c - a₄) a₅,
        abs_sub (a₁ - a₂ + c) a₄, abs_add_le (a₁ - a₂) c, abs_sub a₁ a₂]
    nlinarith [abs_nonneg c]
  obtain ⟨K, hK_pos, hK⟩ := hint
  refine ⟨K + 16 + 4 * |c + 1|, by positivity, fun y hy => ?_⟩
  set M := ⌊y⌋₊
  have hM1 : 1 ≤ M := (Nat.one_le_floor_iff y).mpr hy
  have hM_le : (M : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt : y < (M : ℝ) + 1 := Nat.lt_floor_add_one y
  set sy := Real.sqrt (Real.sqrt y)
  have hsy_ge1 : 1 ≤ sy := by
    have h1 : 1 ≤ Real.sqrt y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hy
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
  let P : ℝ → ℝ := fun u => u * (Real.log u) ^ 2 + (c - 1) * u * Real.log u + (1 - c) * u
  have hP_diff : |P y - P (M : ℝ)| ≤ (16 + 4 * |c + 1|) * sy ^ 3 := by
    rcases eq_or_lt_of_le hM_le with heq | hlt
    · rw [heq, sub_self, abs_zero]; positivity
    · have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      have hP_deriv : ∀ u ≥ 1, HasDerivAt P ((Real.log u) ^ 2 + (c + 1) * Real.log u) u :=
        fun u hu => by
          have hl := Real.hasDerivAt_log (by linarith : u ≠ 0)
          convert (((hasDerivAt_id' u).mul (hl.fun_pow 2)).add
            (((hasDerivAt_id' u).const_mul (c - 1)).mul hl)).add
            ((hasDerivAt_id' u).const_mul (1 - c)) using 1
          field_simp; ring
      obtain ⟨ξ, hξ, hmul⟩ := mvt_sub_eq_mul hM1' hlt hP_deriv
      rw [hmul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      have hlog_nn : 0 ≤ Real.log ξ := Real.log_nonneg (hM1'.trans hξ.1.le)
      have hlog_le : Real.log ξ ≤ 4 * sy :=
        (Real.log_le_log (by linarith [hξ.1]) hξ.2.le).trans (log_le_four_mul_qsqrt hy)
      have hsy_le3 : sy ≤ sy ^ 3 := by have : 1 ≤ sy ^ 2 := one_le_pow₀ hsy_ge1; nlinarith
      have hsq_le : (Real.log ξ) ^ 2 ≤ 16 * sy ^ 3 := by
        have := pow_le_pow_left₀ hlog_nn hlog_le 2; nlinarith
      have hlin_le : |(c + 1) * Real.log ξ| ≤ 4 * |c + 1| * sy ^ 3 := by
        rw [abs_mul, abs_of_nonneg hlog_nn]
        have := mul_le_mul_of_nonneg_left
          (hlog_le.trans (by linarith : 4 * sy ≤ 4 * sy ^ 3)) (abs_nonneg (c + 1))
        linarith
      have hdb : |(Real.log ξ) ^ 2 + (c + 1) * Real.log ξ| ≤ (16 + 4 * |c + 1|) * sy ^ 3 := by
        have t := abs_add_le ((Real.log ξ) ^ 2) ((c + 1) * Real.log ξ)
        rw [abs_of_nonneg (sq_nonneg (Real.log ξ))] at t; linarith
      exact (mul_le_mul hdb (by linarith : y - (M : ℝ) ≤ 1)
        (sub_nonneg.mpr hlt.le) (by positivity)).trans (by rw [mul_one])
  rw [show y * (Real.log y) ^ 2 + (2 * Real.eulerMascheroniConstant - 2) * y * Real.log y +
      (2 - 2 * Real.eulerMascheroniConstant) * y = P y by simp only [P, c]; ring,
    show (∑ k ∈ Icc 1 M, (sigma 0 k : ℝ) * Real.log (k : ℝ)) - P y =
      ((∑ k ∈ Icc 1 M, (sigma 0 k : ℝ) * Real.log (k : ℝ)) - P (M : ℝ)) -
        (P y - P (M : ℝ)) by ring]
  have hmain_M := hK M hM1
  have hKM : K * (Real.sqrt (Real.sqrt (M : ℝ))) ^ 3 ≤ K * sy ^ 3 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hM_le)) 3)
      hK_pos.le
  have t1 := abs_sub ((∑ k ∈ Icc 1 M, (sigma 0 k : ℝ) * Real.log (k : ℝ)) - P (M : ℝ))
    (P y - P (M : ℝ))
  change |(_ - P (M : ℝ)) - (P y - P (M : ℝ))| ≤ _; nlinarith

/-- Elementary Möbius-log-squared asymptotic:
`x * ∑_{1 ≤ d ≤ ⌊x⌋₊} μ(d) (log (x / d))^2 / d = 2 x log x + O(x)` for `x ≥ 1`. -/
theorem sum_moebius_log_sq_div_asymptotic :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |x * (∑ d ∈ Icc 1 ⌊x⌋₊, (moebius d : ℝ) * (Real.log (x / (d : ℝ))) ^ 2 / (d : ℝ)) -
        2 * x * Real.log x| ≤ C * x := by
  obtain ⟨C₂, hC₂_pos, hT⟩ := exists_abs_sum_Icc_card_divisors_mul_log_sub_le
  obtain ⟨C_b, hC_b⟩ := sum_moebius_log_div_isBigO
  set c₁ := 2 * Real.eulerMascheroniConstant - 2
  set c₂ := 2 - 2 * Real.eulerMascheroniConstant
  refine ⟨6 + |c₁| * C_b + 2 * |c₂| + 4 * C₂, fun x hx => ?_⟩
  set N := ⌊x⌋₊
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have htwo_zeta_log : ∀ m : ℕ, 1 ≤ m →
      2 * ((zeta : ArithmeticFunction ℝ) * ArithmeticFunction.log) m =
        (sigma 0 m : ℝ) * Real.log (m : ℝ) := by
    intro m hm; rw [mul_apply_eq_sum_divisors]
    have hsimp : ∑ d ∈ m.divisors, (zeta : ArithmeticFunction ℝ) d *
        ArithmeticFunction.log (m / d) = ∑ d ∈ m.divisors, Real.log ((m / d : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun d hd => by
        have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)).ne'
        simp [ArithmeticFunction.zeta_apply, hd0, ArithmeticFunction.log_apply]
    rw [hsimp]
    have hrev := sum_divisors_swap hm (fun _ k => Real.log (k : ℝ))
    have hadd : (∑ d ∈ m.divisors, Real.log ((m / d : ℕ) : ℝ)) +
        (∑ d ∈ m.divisors, Real.log (d : ℝ)) = ∑ _d ∈ m.divisors, Real.log (m : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
      rw [← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    rw [Finset.sum_const, nsmul_eq_mul, ← ArithmeticFunction.sigma_zero_apply] at hadd; linarith
  have hconv_sum : 2 * ∑ m ∈ Icc 1 N, Real.log (m : ℝ) =
      ∑ d ∈ Icc 1 N, (moebius d : ℝ) * (∑ k ∈ Icc 1 (N / d),
        (sigma 0 k : ℝ) * Real.log (k : ℝ)) := by
    have hpoint : ∀ m ∈ Icc 1 N, 2 * Real.log (m : ℝ) =
        ∑ d ∈ m.divisors,
          (moebius d : ℝ) * ((sigma 0 (m / d) : ℝ) * Real.log ((m / d : ℕ) : ℝ)) := by
      intro m hm
      have hmul : (moebius : ArithmeticFunction ℝ) *
          ((zeta : ArithmeticFunction ℝ) * ArithmeticFunction.log) = ArithmeticFunction.log := by
        rw [← mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
      have heval := congr_arg (fun f : ArithmeticFunction ℝ => 2 * f m) hmul
      rw [mul_apply_eq_sum_divisors, ArithmeticFunction.log_apply, Finset.mul_sum] at heval
      rw [← heval]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hq1 : 1 ≤ m / d :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_dvd_of_pos hdvd (by omega))
      rw [← htwo_zeta_log (m / d) hq1]; simp only [ArithmeticFunction.intCoe_apply]; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hpoint,
      sum_Icc_divisors_eq_sum_Icc_div N
        (fun d k => (moebius d : ℝ) * ((sigma 0 k : ℝ) * Real.log (k : ℝ)))]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  set E : ℕ → ℝ := fun d =>
    (∑ k ∈ Icc 1 (N / d), (sigma 0 k : ℝ) * Real.log (k : ℝ)) -
      ((x / (d : ℝ)) * (Real.log (x / (d : ℝ))) ^ 2 +
        c₁ * (x / (d : ℝ)) * Real.log (x / (d : ℝ)) + c₂ * (x / (d : ℝ)))
  have hdecomp : x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) * (Real.log (x / (d : ℝ))) ^ 2 / (d : ℝ)) -
      2 * x * Real.log x =
      (2 * ∑ m ∈ Icc 1 N, Real.log (m : ℝ) - 2 * (x * Real.log x - x)) - 2 * x -
      c₁ * x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) * Real.log (x / (d : ℝ)) / (d : ℝ)) -
      c₂ * x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) / (d : ℝ)) -
      ∑ d ∈ Icc 1 N, (moebius d : ℝ) * E d := by
    rw [hconv_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hsum_eq : ∑ d ∈ Icc 1 N, x * ((moebius d : ℝ) * (Real.log (x / (d : ℝ))) ^ 2 / (d : ℝ)) =
        (∑ d ∈ Icc 1 N, (moebius d : ℝ) *
          (∑ k ∈ Icc 1 (N / d), (sigma 0 k : ℝ) * Real.log (k : ℝ))) -
        (∑ d ∈ Icc 1 N, c₁ * x * ((moebius d : ℝ) * Real.log (x / (d : ℝ)) / (d : ℝ))) -
        (∑ d ∈ Icc 1 N, c₂ * x * ((moebius d : ℝ) / (d : ℝ))) -
        (∑ d ∈ Icc 1 N, (moebius d : ℝ) * E d) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [E]; ring
    linarith
  have herr : |∑ d ∈ Icc 1 N, (moebius d : ℝ) * E d| ≤ 4 * C₂ * x := by
    refine sum_Icc_moebius_err_qsqrt_le hx hC₂_pos.le fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hxd : 1 ≤ x / (d : ℝ) := (one_le_div hd_pos).mpr
      ((by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ (N : ℝ)).trans hN_le)
    have hfl : N / d = ⌊x / (d : ℝ)⌋₊ := (floor_div_natCast_eq (by linarith) d).symm
    simpa [E, hfl, c₁, c₂] using hT (x / (d : ℝ)) hxd
  have hlog_err : |2 * ∑ m ∈ Icc 1 N, Real.log (m : ℝ) - 2 * (x * Real.log x - x)| ≤ 4 * x := by
    have h1 := abs_sum_log_sub_le hx
    have hlog_le_x : Real.log x ≤ x :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    rw [show 2 * ∑ m ∈ Icc 1 N, Real.log (m : ℝ) - 2 * (x * Real.log x - x) =
      2 * ((∑ m ∈ Icc 1 N, Real.log (m : ℝ)) - (x * Real.log x - x)) by ring,
      abs_mul, abs_of_pos zero_lt_two]
    linarith
  have hc1_err : |c₁ * x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) * Real.log (x / (d : ℝ)) / (d : ℝ))| ≤
      |c₁| * C_b * x := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < x)]
    have := mul_le_mul_of_nonneg_left (hC_b x hx)
      (mul_nonneg (abs_nonneg c₁) (by linarith : (0 : ℝ) ≤ x)); linarith
  have hc2_err : |c₂ * x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) / (d : ℝ))| ≤ 2 * |c₂| * x := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < x)]
    have := mul_le_mul_of_nonneg_left (abs_sum_moebius_div_le hx)
      (mul_nonneg (abs_nonneg c₂) (by linarith : (0 : ℝ) ≤ x)); linarith
  rw [hdecomp]
  set b₁ := 2 * ∑ m ∈ Icc 1 N, Real.log (m : ℝ) - 2 * (x * Real.log x - x)
  set b₃ := c₁ * x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) * Real.log (x / (d : ℝ)) / (d : ℝ))
  set b₄ := c₂ * x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) / (d : ℝ))
  set b₅ := ∑ d ∈ Icc 1 N, (moebius d : ℝ) * E d
  have h2x : |2 * x| = 2 * x := abs_of_pos (by linarith)
  linarith [abs_sub (b₁ - 2 * x - b₃ - b₄) b₅, abs_sub (b₁ - 2 * x - b₃) b₄,
    abs_sub (b₁ - 2 * x) b₃, abs_sub b₁ (2 * x)]

/-- Summation-by-parts comparison between `∑_{1 ≤ n ≤ ⌊x⌋₊} Λ(n) log n` and `ψ(x) log x`. -/
theorem sum_vonMangoldt_mul_log_sub_psi_mul_log :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n * Real.log (n : ℝ)) - psi x * Real.log x| ≤ C * x := by
  set K := Real.log 4 + 4
  have hK_pos : 0 < K := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
  refine ⟨2 * K, fun x hx => ?_⟩
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hsbp := sum_Icc_mul_eq_summation_by_parts
    (fun n => vonMangoldt n) (fun n => Real.log (n : ℝ)) N hN1
  have hsum_rem : |∑ k ∈ Ico 1 N, (∑ j ∈ Icc 1 k, vonMangoldt j) *
      (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))| ≤ K * x := by
    calc |∑ k ∈ Ico 1 N, (∑ j ∈ Icc 1 k, vonMangoldt j) *
            (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))|
        ≤ ∑ k ∈ Ico 1 N, |(∑ j ∈ Icc 1 k, vonMangoldt j) *
            (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Ico 1 N, K := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
          have hAk : ∑ j ∈ Icc 1 k, vonMangoldt j = psi (k : ℝ) := by
            rw [psi_eq_sum_Icc_one, Nat.floor_natCast]
          have hb := log_succ_sub_log_bounds hk1
          have hdiff_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
            push_cast; exact (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)).trans hb.1
          rw [hAk, abs_mul, abs_of_nonneg (Chebyshev.psi_nonneg _), abs_of_nonneg hdiff_nn]
          calc psi (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))
              ≤ (K * (k : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
                push_cast; exact mul_le_mul (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg k))
                  hb.2 (by exact_mod_cast hdiff_nn) (by positivity)
            _ = K := by field_simp [hk_pos.ne']
      _ = ((N - 1 : ℕ) : ℝ) * K := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ K * x := by
          have : ((N - 1 : ℕ) : ℝ) ≤ x :=
            (by exact_mod_cast Nat.sub_le N 1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ)).trans hN_le
          nlinarith
  have htail : |psi x * (Real.log x - Real.log (N : ℝ))| ≤ K * x := by
    have hpsi_N : psi x ≤ K * (N : ℝ) := by
      rw [Chebyshev.psi_eq_psi_coe_floor]; exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hlog_nn : 0 ≤ Real.log x - Real.log (N : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log hN_pos hN_le)
    have hlog_le : Real.log x - Real.log (N : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by
      linarith [Real.log_le_log (by linarith : (0 : ℝ) < x) hx_lt.le,
        (log_succ_sub_log_bounds hN1).2]
    rw [abs_mul, abs_of_nonneg (Chebyshev.psi_nonneg x), abs_of_nonneg hlog_nn]
    calc psi x * (Real.log x - Real.log (N : ℝ))
        ≤ (K * (N : ℝ)) * ((1 : ℝ) / (N : ℝ)) := mul_le_mul hpsi_N hlog_le hlog_nn (by positivity)
      _ = K := by field_simp [hN_pos.ne']
      _ ≤ K * x := by nlinarith
  rw [show (∑ n ∈ Icc 1 N, vonMangoldt n * Real.log (n : ℝ)) - psi x * Real.log x =
      -(psi x * (Real.log x - Real.log (N : ℝ))) -
      (∑ k ∈ Ico 1 N, (∑ j ∈ Icc 1 k, vonMangoldt j) *
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) by
    rw [hsbp, ← psi_eq_sum_Icc_one x]; ring]
  have htri := abs_sub (-(psi x * (Real.log x - Real.log (N : ℝ))))
    (∑ k ∈ Ico 1 N, (∑ j ∈ Icc 1 k, vonMangoldt j) *
      (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)))
  rw [abs_neg] at htri; linarith

/-- Monotone sum-antiderivative asymptotic for `∑_{1 ≤ m ≤ ⌊y⌋₊} (log m)^2`. -/
theorem sum_log_sq_asymptotic :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
      |(∑ m ∈ Icc 1 ⌊y⌋₊, (Real.log (m : ℝ)) ^ 2) -
        (y * (Real.log y) ^ 2 - 2 * y * Real.log y + 2 * y)| ≤ C * ((Real.log y) ^ 2 + 1) := by
  refine ⟨2, fun y hy => ?_⟩
  let G : ℝ → ℝ := fun t => t * (Real.log t) ^ 2 - 2 * t * Real.log t + 2 * t
  have hderiv : ∀ t ≥ 1, HasDerivAt G ((Real.log t) ^ 2) t := fun t ht => by
    have hl := Real.hasDerivAt_log (by linarith : t ≠ 0)
    convert (((hasDerivAt_id' t).mul (hl.fun_pow 2)).sub
      (((hasDerivAt_id' t).const_mul 2).mul hl)).add ((hasDerivAt_id' t).const_mul 2) using 1
    field_simp; ring
  have hmono : MonotoneOn (fun t : ℝ => (Real.log t) ^ 2) (Set.Ici 1) := fun a ha _ _ hab =>
    pow_le_pow_left₀ (Real.log_nonneg (Set.mem_Ici.mp ha))
      (Real.log_le_log (by linarith [Set.mem_Ici.mp ha]) hab) 2
  have hmain := abs_sum_Icc_sub_antideriv_le hmono (fun _ _ => sq_nonneg _) hderiv hy
  rw [show G 1 = 2 by simp [G]] at hmain
  change |(∑ m ∈ Icc 1 ⌊y⌋₊, (Real.log (m : ℝ)) ^ 2) - G y| ≤ _
  rw [show (∑ m ∈ Icc 1 ⌊y⌋₊, (Real.log (m : ℝ)) ^ 2) - G y =
    ((∑ m ∈ Icc 1 ⌊y⌋₊, (Real.log (m : ℝ)) ^ 2) - (G y - 2)) - 2 by ring]
  have t := abs_sub ((∑ m ∈ Icc 1 ⌊y⌋₊, (Real.log (m : ℝ)) ^ 2) - (G y - 2)) (2 : ℝ)
  rw [show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two] at t; nlinarith [sq_nonneg (Real.log y)]

/-- Explicit-constant form of Selberg's fundamental asymptotic symmetry formula for `x ≥ 2`. -/
theorem selbergSymmetryFormula_explicit :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |psi x * Real.log x +
        (∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n * psi (x / (n : ℝ))) - 2 * x * Real.log x| ≤ C * x := by
  obtain ⟨C_b, hC_b⟩ := sum_moebius_log_div_isBigO
  obtain ⟨C_c, hC_c⟩ := sum_moebius_log_sq_div_asymptotic
  obtain ⟨C_d, hC_d⟩ := sum_vonMangoldt_mul_log_sub_psi_mul_log
  obtain ⟨C_e, hC_e⟩ := sum_log_sq_asymptotic
  have hC_e_nn : 0 ≤ C_e := by
    have h1 := hC_e 1 le_rfl; simp at h1; linarith [abs_nonneg ((0 : ℝ) - 2)]
  refine ⟨C_d + C_c + 2 * C_b + 4 + 34 * C_e, fun x hx2 => ?_⟩
  have hx : 1 ≤ x := by linarith
  set N := ⌊x⌋₊
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hselb_sum :
      (∑ m ∈ Icc 1 N, vonMangoldt m * Real.log (m : ℝ)) +
        (∑ n ∈ Icc 1 N, vonMangoldt n * psi (x / (n : ℝ))) =
      ∑ d ∈ Icc 1 N, (moebius d : ℝ) * (∑ k ∈ Icc 1 (N / d), (Real.log (k : ℝ)) ^ 2) := by
    have hpt : ∑ m ∈ Icc 1 N, (vonMangoldt m * Real.log (m : ℝ) +
          ∑ d ∈ m.divisors, vonMangoldt d * vonMangoldt (m / d)) =
        ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, (moebius d : ℝ) * (Real.log ((m / d : ℕ) : ℝ)) ^ 2 :=
      Finset.sum_congr rfl fun m _ => selberg_arith_identity_apply m
    rw [Finset.sum_add_distrib] at hpt
    have hL : ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, vonMangoldt d * vonMangoldt (m / d) =
        ∑ n ∈ Icc 1 N, vonMangoldt n * psi (x / (n : ℝ)) := by
      rw [sum_Icc_divisors_eq_sum_Icc_div N (fun d k => vonMangoldt d * vonMangoldt k)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.mul_sum, psi_eq_sum_Icc_one, floor_div_natCast_eq (by linarith) n]
    have hR : ∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, (moebius d : ℝ) * (Real.log ((m / d : ℕ) : ℝ)) ^ 2 =
        ∑ d ∈ Icc 1 N, (moebius d : ℝ) * (∑ k ∈ Icc 1 (N / d), (Real.log (k : ℝ)) ^ 2) := by
      rw [sum_Icc_divisors_eq_sum_Icc_div N (fun d k => (moebius d : ℝ) * (Real.log (k : ℝ)) ^ 2)]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [← hL, ← hR]; exact hpt
  set E : ℕ → ℝ := fun d =>
    (∑ k ∈ Icc 1 (N / d), (Real.log (k : ℝ)) ^ 2) -
      ((x / (d : ℝ)) * (Real.log (x / (d : ℝ))) ^ 2 -
        2 * (x / (d : ℝ)) * Real.log (x / (d : ℝ)) + 2 * (x / (d : ℝ)))
  set s₁ := (∑ m ∈ Icc 1 N, vonMangoldt m * Real.log (m : ℝ)) - psi x * Real.log x
  set s₂ := x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) * (Real.log (x / (d : ℝ))) ^ 2 / (d : ℝ)) -
    2 * x * Real.log x
  set s₃ := 2 * x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) * Real.log (x / (d : ℝ)) / (d : ℝ))
  set s₄ := 2 * x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) / (d : ℝ))
  set s₅ := ∑ d ∈ Icc 1 N, (moebius d : ℝ) * E d
  have hdecomp : psi x * Real.log x + (∑ n ∈ Icc 1 N, vonMangoldt n * psi (x / (n : ℝ))) -
      2 * x * Real.log x = -s₁ + s₂ - s₃ + s₄ + s₅ := by
    have hR_exp : ∑ d ∈ Icc 1 N, (moebius d : ℝ) * (∑ k ∈ Icc 1 (N / d), (Real.log (k : ℝ)) ^ 2) =
        x * (∑ d ∈ Icc 1 N, (moebius d : ℝ) * (Real.log (x / (d : ℝ))) ^ 2 / (d : ℝ)) -
        s₃ + s₄ + s₅ := by
      simp only [s₃, s₄, s₅]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [E]; ring
    simp only [s₁, s₂]; linarith
  have herr_E : |s₅| ≤ 34 * C_e * x := by
    have h := sum_Icc_moebius_err_sqrt_le hx (by positivity : 0 ≤ 17 * C_e) (E := E) fun d hd => ?_
    · linarith
    · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
      have hxd : 1 ≤ x / (d : ℝ) := (one_le_div hd_pos).mpr
        ((by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ (N : ℝ)).trans hN_le)
      have hfl : N / d = ⌊x / (d : ℝ)⌋₊ := (floor_div_natCast_eq (by linarith) d).symm
      have hEd : |E d| ≤ C_e * ((Real.log (x / (d : ℝ))) ^ 2 + 1) := by
        simpa [E, hfl] using hC_e (x / (d : ℝ)) hxd
      have hlog_sq : (Real.log (x / (d : ℝ))) ^ 2 + 1 ≤ 17 * Real.sqrt (x / (d : ℝ)) := by
        have hsq := pow_le_pow_left₀ (Real.log_nonneg hxd) (log_le_four_mul_qsqrt hxd) 2
        have hq2 := Real.sq_sqrt (Real.sqrt_nonneg (x / (d : ℝ)))
        have h1_le : 1 ≤ Real.sqrt (x / (d : ℝ)) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hxd
        nlinarith
      calc |E d| ≤ C_e * (17 * Real.sqrt (x / (d : ℝ))) :=
            hEd.trans (mul_le_mul_of_nonneg_left hlog_sq hC_e_nn)
        _ = 17 * C_e * Real.sqrt (x / (d : ℝ)) := by ring
  have hd_b : |s₁| ≤ C_d * x := hC_d x hx
  have hc_b : |s₂| ≤ C_c * x := hC_c x hx
  have hb_b : |s₃| ≤ 2 * C_b * x := by
    simp only [s₃]; rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * x)]
    have := mul_le_mul_of_nonneg_left (hC_b x hx) (by linarith : 0 ≤ 2 * x); linarith
  have ha_b : |s₄| ≤ 4 * x := by
    simp only [s₄]; rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * x)]
    have := mul_le_mul_of_nonneg_left (abs_sum_moebius_div_le hx) (by linarith : 0 ≤
      2 * x); linarith
  rw [hdecomp]
  have t4 := abs_add_le (-s₁) s₂; rw [abs_neg] at t4
  linarith [abs_add_le (-s₁ + s₂ - s₃ + s₄) s₅, abs_add_le (-s₁ + s₂ - s₃) s₄,
    abs_sub (-s₁ + s₂) s₃]

/-- Selberg's fundamental asymptotic symmetry formula:
`ψ(x) log x + ∑_{1 ≤ n ≤ ⌊x⌋₊} Λ(n) ψ(x / n) - 2 x log x = O(x)`. -/
theorem selbergSymmetryFormula_vonMangoldt :
    (fun x : ℝ => psi x * Real.log x +
      (∑ n ∈ Icc 1 ⌊x⌋₊, vonMangoldt n * psi (x / (n : ℝ))) - 2 * x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ => x) := by
  obtain ⟨C, hC⟩ := selbergSymmetryFormula_explicit
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨2, fun x hx => ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < x)]
  exact hC x hx

end PaperLib.NumberTheory.UnitsIntPolyPrimes
