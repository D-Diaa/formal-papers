module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.DirichletCharacter.Decomposition
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.DirichletCharacter.GaussSum
import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.NumberTheory.LSeries.Quadratic.Character

/-!
# Exceptional Mollifier, Triple-Divisor Mertens Estimate, and Mollified Second Moment

Infrastructure for the Bui–Pratt–Zaharescu (2021) mollified second moment of
$L(1/2, \chi)\,L(1/2, \chi \boxtimes \psi)$ for an exceptional quadratic character $\psi$ modulo a
squarefree fundamental discriminant $D > 1$:
- **Under standard Lean axioms arithmetic, $d_3$ Mertens estimate, mollifier, and Blaschke phase
  API**:
  `nonprincipalFinset`, `nonprincipalEvenFinset`, `twistedMoebius` ($\mu * (\mu \psi)$),
  `tripleDivisor` ($d_3 = \zeta * \zeta * \zeta$) with $\sum_{n \le Y} d_3(n)^2 / n \ll (\log Y)^9$
  (`exists_sum_Icc_tripleDivisor_sq_div_le`), `exceptionalMollifier` with exact and bilinear $L^2$
  orthogonality estimates, and `blaschkePhase` ($z / \overline{z}$ for $z \neq 0$, $1$ at $0$).
- **Canonical Blaschke-twisted megatheorem and corollaries**:
  `buiPrattZaharescu_mollified_second_moment` (`megatheorem`), its `@[megatheorem_corollary]`
  Markov bound (`card_filter_norm_mollified_sub_ge_le`), and its even-character restriction
  (`buiPrattZaharescu_mollified_second_moment_even`).
- **Base cases (under standard Lean axioms), sharpness, mollifier necessity, and non-realness**:
  unique primitive
  quadratic witness at $D = 5$, fixed-pair realization via $\mathrm{Re}\,L(1, \psi) > 0$, sharpness
  of primitivity ($D = 5, \psi = 1$), fundamental discriminant ($D = 3$), and squarefreeness
  ($D = 8$), mollifier necessity via Weil's Kloosterman bound
  (`sum_norm_one_add_rootNumber_prod_sq_ge`), and $\sum_{\chi \neq 1} (\mathrm{Im}\,M(\chi))^2 \ge
  \varphi(q) / 8$ (`twistedMoebius_four`, `sum_nonprincipal_im_exceptionalMollifier_sq_ge`).

## Main declarations

- `PaperLib.DirichletCharacter.nonprincipalFinset`,
  `PaperLib.DirichletCharacter.nonprincipalEvenFinset`,
  `PaperLib.DirichletCharacter.twistedMoebius`,
  `PaperLib.DirichletCharacter.norm_twistedMoebius_le_card_divisors`,
  `PaperLib.DirichletCharacter.tripleDivisor`,
  `PaperLib.DirichletCharacter.isMultiplicative_tripleDivisor`,
  `PaperLib.DirichletCharacter.tripleDivisor_prime_pow`,
  `PaperLib.DirichletCharacter.exists_sum_Icc_tripleDivisor_sq_div_le`,
  `PaperLib.DirichletCharacter.exceptionalMollifier`,
  `PaperLib.DirichletCharacter.sum_norm_exceptionalMollifier_sq_eq`,
  `PaperLib.DirichletCharacter.sum_norm_mul_dirichletPoly_sq_le`,
  `PaperLib.DirichletCharacter.sum_norm_mul_inv_dirichletPoly_sq_le`,
  `PaperLib.DirichletCharacter.blaschkePhase`, `PaperLib.DirichletCharacter.norm_blaschkePhase`,
  `PaperLib.DirichletCharacter.blaschkePhase_mul_star`,
  `PaperLib.DirichletCharacter.norm_blaschkePhase_sub_one_mul_norm`,
  `PaperLib.DirichletCharacter.blaschkePhase_ne_one_of_im_ne_zero`,
  `PaperLib.DirichletCharacter.buiPrattZaharescu_mollified_second_moment`,
  `PaperLib.DirichletCharacter.card_filter_norm_mollified_sub_ge_le`,
  `PaperLib.DirichletCharacter.buiPrattZaharescu_mollified_second_moment_even`,
  `PaperLib.DirichletCharacter.exists_unique_primitive_quadratic_mod_five`,
  `PaperLib.DirichletCharacter.buiPrattZaharescu_mollified_second_moment_fixed_pair`,
  `PaperLib.DirichletCharacter.not_norm_rootNumber_eq_one_principal_five`,
  `PaperLib.DirichletCharacter.not_isFundamentalDiscr_three_and_not_squarefree_eight`,
  `PaperLib.DirichletCharacter.sum_norm_one_add_rootNumber_prod_sq_ge`,
  `PaperLib.DirichletCharacter.twistedMoebius_four`,
  `PaperLib.DirichletCharacter.sum_nonprincipal_im_exceptionalMollifier_sq_ge`
-/

public section

open Finset Complex
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace PaperLib.DirichletCharacter

open _root_.DirichletCharacter

/-! ### Nonprincipal character finsets -/

section NonprincipalFinset

/-- The finset of nonprincipal complex Dirichlet characters modulo `q`. -/
noncomputable def nonprincipalFinset (q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical exact Finset.univ.erase 1

/-- Definitional unfolding of `PaperLib.DirichletCharacter.nonprincipalFinset`. -/
theorem nonprincipalFinset_def (q : ℕ) :
    nonprincipalFinset q = by classical exact Finset.univ.erase 1 := by rfl

/-- Membership characterization for `PaperLib.DirichletCharacter.nonprincipalFinset`. -/
@[simp, grind =] theorem mem_nonprincipalFinset {q : ℕ} {χ : DirichletCharacter ℂ q} :
    χ ∈ nonprincipalFinset q ↔ χ ≠ 1 := by
  classical rw [nonprincipalFinset]; simp only [Finset.mem_erase, Finset.mem_univ, and_true]

/-- The number of nonprincipal complex Dirichlet characters modulo `q ≠ 0` is `q.totient - 1`. -/
theorem card_nonprincipalFinset (q : ℕ) [NeZero q] :
    (nonprincipalFinset q).card = q.totient - 1 := by
  classical
  rw [nonprincipalFinset, Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ,
    ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity]

/-- The finset of even nonprincipal complex Dirichlet characters modulo `q`. -/
noncomputable def nonprincipalEvenFinset (q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical exact (nonprincipalFinset q).filter _root_.DirichletCharacter.Even

/-- Definitional unfolding of `PaperLib.DirichletCharacter.nonprincipalEvenFinset`. -/
theorem nonprincipalEvenFinset_def (q : ℕ) :
    nonprincipalEvenFinset q = by
      classical exact (nonprincipalFinset q).filter _root_.DirichletCharacter.Even := by rfl

/-- Membership characterization for `PaperLib.DirichletCharacter.nonprincipalEvenFinset`. -/
@[simp, grind =] theorem mem_nonprincipalEvenFinset {q : ℕ}
    {χ : DirichletCharacter ℂ q} : χ ∈ nonprincipalEvenFinset q ↔ χ ≠ 1 ∧ χ.Even := by
  classical rw [nonprincipalEvenFinset]; simp only [Finset.mem_filter, mem_nonprincipalFinset]

/-- Even nonprincipal characters form a subset of all nonprincipal characters. -/
theorem nonprincipalEvenFinset_subset (q : ℕ) :
    nonprincipalEvenFinset q ⊆ nonprincipalFinset q :=
  fun _ hχ ↦ mem_nonprincipalFinset.mpr (mem_nonprincipalEvenFinset.mp hχ).1

end NonprincipalFinset

/-! ### Twisted Möbius convolution -/

section TwistedMoebius

/-- The twisted Möbius Dirichlet convolution `μ * (μ ψ)` for a character `ψ` modulo `D`. -/
noncomputable def twistedMoebius {D : ℕ} (ψ : DirichletCharacter ℂ D) : ArithmeticFunction ℂ :=
  let g : ArithmeticFunction ℂ := ⟨fun n ↦ (ArithmeticFunction.moebius n : ℂ) * ψ n, by simp⟩
  (ArithmeticFunction.moebius : ArithmeticFunction ℂ) * g

/-- Definitional unfolding of `PaperLib.DirichletCharacter.twistedMoebius`. -/
theorem twistedMoebius_def {D : ℕ} (ψ : DirichletCharacter ℂ D) :
    twistedMoebius ψ =
      let g : ArithmeticFunction ℂ := ⟨fun n ↦ (ArithmeticFunction.moebius n : ℂ) * ψ n, by simp⟩
      (ArithmeticFunction.moebius : ArithmeticFunction ℂ) * g := by rfl

/-- `twistedMoebius ψ` vanishes at `0`. -/
theorem twistedMoebius_zero {D : ℕ} (ψ : DirichletCharacter ℂ D) : twistedMoebius ψ 0 = 0 :=
  ArithmeticFunction.map_zero

/-- `twistedMoebius ψ` evaluates to `1` at `1`. -/
@[simp, grind =] theorem twistedMoebius_one {D : ℕ} (ψ : DirichletCharacter ℂ D) :
    twistedMoebius ψ 1 = 1 := by
  let g : ArithmeticFunction ℂ := ⟨fun n ↦ (ArithmeticFunction.moebius n : ℂ) * ψ n, by simp⟩
  change ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * g) 1 = 1
  rw [ArithmeticFunction.mul_apply]; simp [g]

/-- Antidiagonal divisor-sum expansion of `twistedMoebius ψ n`. -/
@[grind =] theorem twistedMoebius_apply {D : ℕ} (ψ : DirichletCharacter ℂ D) (n : ℕ) :
    twistedMoebius ψ n =
      ∑ p ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.moebius p.1 : ℂ) * ((ArithmeticFunction.moebius p.2 : ℂ) * ψ p.2) := by
  let g : ArithmeticFunction ℂ := ⟨fun n ↦ (ArithmeticFunction.moebius n : ℂ) * ψ n, by simp⟩
  change ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * g) n = _
  rw [ArithmeticFunction.mul_apply]; rfl

private lemma norm_moebius_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  by_cases hsf : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; norm_num

private lemma norm_char_apply_le_one {D : ℕ} (ψ : DirichletCharacter ℂ D) (x : ZMod D) :
    ‖ψ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have hpow_one : ∃ k : ℕ, 0 < k ∧ (ψ (u : ZMod D)) ^ k = 1 := by
      rcases eq_or_ne D 0 with rfl | hD
      · refine ⟨2, by decide, ?_⟩
        have hu2 : (u : (ZMod 0)ˣ) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (u : ℤˣ) with h | h <;> rw [h] <;> decide
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hu2, Units.val_one, map_one]
      · have : NeZero D := ⟨hD⟩
        exact ⟨Fintype.card (ZMod D)ˣ, Fintype.card_pos, by
          rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]⟩
    obtain ⟨k, hk, hpow⟩ := hpow_one
    have hnorm : ‖ψ (u : ZMod D)‖ ^ k = 1 := by rw [← norm_pow, hpow, norm_one]
    by_contra hgt; push Not at hgt; linarith [one_lt_pow₀ hgt hk.ne']
  · rw [ψ.map_nonunit hx, norm_zero]; exact zero_le_one

/-- Pointwise divisor bound: `‖twistedMoebius ψ n‖ ≤ n.divisors.card` for every `n : ℕ`. -/
theorem norm_twistedMoebius_le_card_divisors {D : ℕ} (ψ : DirichletCharacter ℂ D) (n : ℕ) :
    ‖twistedMoebius ψ n‖ ≤ (n.divisors.card : ℝ) := by
  rw [twistedMoebius_apply]
  calc ‖∑ p ∈ n.divisorsAntidiagonal, (μ p.1 : ℂ) * ((μ p.2 : ℂ) * ψ p.2)‖
      ≤ ∑ p ∈ n.divisorsAntidiagonal, ‖(μ p.1 : ℂ) * ((μ p.2 : ℂ) * ψ p.2)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ n.divisorsAntidiagonal, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ by
        rw [norm_mul, norm_mul]
        have h23 : ‖(μ p.2 : ℂ)‖ * ‖ψ p.2‖ ≤ 1 := by
          simpa only [mul_one] using mul_le_mul (norm_moebius_le_one p.2)
            (norm_char_apply_le_one ψ (p.2 : ZMod D)) (norm_nonneg _) zero_le_one
        simpa only [mul_one] using mul_le_mul (norm_moebius_le_one p.1) h23
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = (n.divisors.card : ℝ) := by simp [← Nat.map_div_right_divisors]

end TwistedMoebius

/-! ### Triple-divisor function and Mertens harmonic sum estimate -/

section TripleDivisor

/-- The triple-divisor arithmetic function `d₃ = ζ * ζ * ζ`. -/
def tripleDivisor : ArithmeticFunction ℕ :=
  ArithmeticFunction.zeta * ArithmeticFunction.zeta * ArithmeticFunction.zeta

/-- Definitional unfolding of `PaperLib.DirichletCharacter.tripleDivisor`. -/
theorem tripleDivisor_def :
    tripleDivisor = ArithmeticFunction.zeta * ArithmeticFunction.zeta * ArithmeticFunction.zeta :=
  by rfl

/-- `tripleDivisor` vanishes at `0`. -/
theorem tripleDivisor_zero : tripleDivisor 0 = 0 := ArithmeticFunction.map_zero

/-- `tripleDivisor` evaluates to `1` at `1`. -/
@[simp, grind =] theorem tripleDivisor_one : tripleDivisor 1 = 1 := by
  simp [tripleDivisor, ArithmeticFunction.mul_apply]

/-- `tripleDivisor` is a multiplicative arithmetic function. -/
theorem isMultiplicative_tripleDivisor : tripleDivisor.IsMultiplicative :=
  (ArithmeticFunction.isMultiplicative_zeta.mul ArithmeticFunction.isMultiplicative_zeta).mul
    ArithmeticFunction.isMultiplicative_zeta

private lemma zeta_mul_zeta_apply (n : ℕ) :
    (ArithmeticFunction.zeta * ArithmeticFunction.zeta) n = n.divisors.card := by
  rw [ArithmeticFunction.zeta_mul_apply, Finset.sum_congr rfl fun _ hd ↦
    ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne']; simp

/-- Prime-power formula for the triple-divisor function: `d₃(p^r) = (r + 1)(r + 2) / 2`. -/
theorem tripleDivisor_prime_pow {p : ℕ} (hp : p.Prime) (r : ℕ) :
    tripleDivisor (p ^ r) = (r + 1) * (r + 2) / 2 := by
  rw [tripleDivisor, ArithmeticFunction.mul_zeta_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, zeta_mul_zeta_apply, Nat.divisors_prime_pow hp,
    Finset.card_map, Finset.card_range]
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self (k + 1)).two_dvd
    have hm2 : (k + 1 + 1) * (k + 1 + 2) = 2 * (m + k + 2) := by linarith
    rw [hm, hm2, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]; omega

/-- The ordinary divisor count is bounded by `tripleDivisor n` for every `n : ℕ`. -/
theorem card_divisors_le_tripleDivisor (n : ℕ) : n.divisors.card ≤ tripleDivisor n := by
  rw [tripleDivisor, ArithmeticFunction.mul_zeta_apply]
  calc n.divisors.card = ∑ _d ∈ n.divisors, (1 : ℕ) := by simp
    _ ≤ ∑ d ∈ n.divisors, (ArithmeticFunction.zeta * ArithmeticFunction.zeta) d :=
        Finset.sum_le_sum fun _ hd ↦ by
          rw [zeta_mul_zeta_apply]
          exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Nat.pos_of_mem_divisors hd).ne'⟩

/-- Antidiagonal divisor-convolution bound for `twistedMoebius` by `tripleDivisor`. -/
theorem sum_divisors_norm_twistedMoebius_le_tripleDivisor {D : ℕ} (ψ : DirichletCharacter ℂ D)
    (n : ℕ) :
    ∑ p ∈ n.divisorsAntidiagonal, ‖twistedMoebius ψ p.2‖ ≤ (tripleDivisor n : ℝ) := by
  have htriple : tripleDivisor n = ∑ p ∈ n.divisorsAntidiagonal, p.2.divisors.card := by
    rw [tripleDivisor, mul_assoc, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    rw [ArithmeticFunction.zeta_apply_ne (left_ne_zero_of_mul (hmul.symm ▸ hn0)), one_mul,
      zeta_mul_zeta_apply]
  calc ∑ p ∈ n.divisorsAntidiagonal, ‖twistedMoebius ψ p.2‖
      ≤ ∑ p ∈ n.divisorsAntidiagonal, (p.2.divisors.card : ℝ) :=
        Finset.sum_le_sum fun p _ ↦ norm_twistedMoebius_le_card_divisors ψ p.2
    _ = (tripleDivisor n : ℝ) := by rw [htriple]; push_cast; rfl

private lemma tripleDivisor_prime_pow_sq_div_le {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ((tripleDivisor (p ^ r) : ℝ) ^ 2) / ((p ^ r : ℕ) : ℝ) ≤
      256 * ((25 / 16 : ℝ) / (p : ℝ)) ^ r := by
  have hquad : ∀ k : ℕ, 1 + (k : ℝ) / 4 + (k : ℝ) * ((k : ℝ) - 1) / 32 ≤ (5 / 4 : ℝ) ^ k := by
    intro k; induction k with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ']
      refine (?_ : _ ≤ (5 / 4 : ℝ) * (1 + (j : ℝ) / 4 + (j : ℝ) * ((j : ℝ) - 1) / 32)).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))
      rcases j with _ | m
      · norm_num
      · have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; push_cast; nlinarith
  obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self (r + 1)).two_dvd
  have hcast : (tripleDivisor (p ^ r) : ℝ) = ((r : ℝ) + 1) * ((r : ℝ) + 2) / 2 := by
    rw [tripleDivisor_prime_pow hp r, hm, Nat.mul_div_cancel_left _ two_pos]
    have : ((r : ℝ) + 1) * ((r : ℝ) + 2) = 2 * (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlin : (tripleDivisor (p ^ r) : ℝ) ≤ 16 * (5 / 4 : ℝ) ^ r := by
    rw [hcast]; have := hquad r; have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; nlinarith
  have hsq : (tripleDivisor (p ^ r) : ℝ) ^ 2 ≤ 256 * (25 / 16 : ℝ) ^ r :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hlin 2).trans_eq <| by
      rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
  rw [Nat.cast_pow, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsq (pow_nonneg (Nat.cast_nonneg p) r)

private lemma summable_and_tsum_tripleDivisor_sq_div_prime_pow {p : ℕ} (hp : p.Prime) :
    Summable (fun r : ℕ ↦ ‖((tripleDivisor (p ^ r) : ℝ) ^ 2) / ((p ^ r : ℕ) : ℝ)‖) ∧
      (∑' r : ℕ, ((tripleDivisor (p ^ r) : ℝ) ^ 2) / ((p ^ r : ℕ) : ℝ)) ≤
        Real.exp (9 / (p : ℝ) + 5000 / (p : ℝ) ^ 2) := by
  let g : ℕ → ℝ := fun r ↦ ((tripleDivisor (p ^ r) : ℝ) ^ 2) / ((p ^ r : ℕ) : ℝ)
  have hg_nonneg (r : ℕ) : 0 ≤ g r := by positivity
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hgeom : Summable (fun r : ℕ ↦ 256 * ((25 / 16 : ℝ) / (p : ℝ)) ^ r) :=
    (summable_geometric_of_lt_one (by positivity)
      ((div_lt_one hp_pos).mpr (by linarith))).mul_left _
  have hgsumm : Summable g :=
    hgeom.of_nonneg_of_le hg_nonneg (tripleDivisor_prime_pow_sq_div_le hp)
  refine ⟨hgsumm.congr fun r ↦ (Real.norm_of_nonneg (hg_nonneg r)).symm, ?_⟩
  have hle_lin : (∑' r : ℕ, g r) ≤ 1 + 9 / (p : ℝ) + 5000 / (p : ℝ) ^ 2 := by
    by_cases hp_two : p = 2
    · subst hp_two
      have htsum := hgsumm.tsum_le_tsum (tripleDivisor_prime_pow_sq_div_le hp) hgeom
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htsum
      have : (∑' r : ℕ, g r) ≤ 8192 / 7 := htsum.trans_eq (by norm_num)
      norm_num; linarith
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hp.two_le; exact_mod_cast (by omega : 3 ≤ p)
      have htail_dom (k : ℕ) : g (k + 2) ≤ (625 / (p : ℝ) ^ 2) * (25 / 48 : ℝ) ^ k :=
        (tripleDivisor_prime_pow_sq_div_le hp (k + 2)).trans <| by
          rw [pow_add, pow_two, show 256 * (((25 / 16 : ℝ) / p) ^ k * (((25 / 16 : ℝ) / p) *
            ((25 / 16 : ℝ) / p))) = (625 / (p : ℝ) ^ 2) * ((25 / 16 : ℝ) / p) ^ k by ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            ((div_le_iff₀ hp_pos).mpr (by linarith)) k) (by positivity)
      have htail : (∑' k : ℕ, g (k + 2)) ≤ 5000 / (p : ℝ) ^ 2 :=
        (((summable_nat_add_iff 2).mpr hgsumm).tsum_le_tsum htail_dom
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)).trans <| by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            exact (by ring : _ = (30000 / 23 : ℝ) / (p : ℝ) ^ 2).trans_le
              (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
      rw [hgsumm.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hgsumm).tsum_eq_zero_add,
        show g 0 = 1 by simp [g], zero_add,
        show g 1 = 9 / (p : ℝ) by simp only [g]; rw [tripleDivisor_prime_pow hp 1]; norm_num,
        show (∑' k : ℕ, g (k + 1 + 1)) = ∑' k : ℕ, g (k + 2) from rfl]; linarith
  exact hle_lin.trans (by linarith [Real.add_one_le_exp (9 / (p : ℝ) + 5000 / (p : ℝ) ^ 2)])

/-- **Mertens $d_3^2$ harmonic sum estimate**: there exists an absolute constant `C > 0` such that
for every integer `Y ≥ 2`, `∑ n ∈ Finset.Icc 1 Y, (tripleDivisor n)^2 / n ≤ C * (log Y)^9`. -/
theorem exists_sum_Icc_tripleDivisor_sq_div_le :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 2 ≤ Y →
      ∑ n ∈ Finset.Icc 1 Y, ((tripleDivisor n : ℝ) ^ 2) / (n : ℝ) ≤
        C * (Real.log Y) ^ 9 := by
  let S₂ : ℝ := ∑' p : ℕ, if p.Prime then 1 / (p : ℝ) ^ 2 else 0
  let B₀ : ℝ := 9 * (EulerProduct.meisselMertensConstant + 15 / Real.log 2) + 5000 * S₂
  refine ⟨Real.exp B₀, Real.exp_pos B₀, fun Y hY ↦ ?_⟩
  let f : ℕ → ℝ := fun n ↦ ((tripleDivisor n : ℝ) ^ 2) / (n : ℝ)
  have hfmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := fun hcop ↦ by
    simp only [f, isMultiplicative_tripleDivisor.map_mul_of_coprime hcop, Nat.cast_mul, mul_pow]
    ring
  obtain ⟨_, hhas⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (by simp [f] : f 1 = 1) hfmul
    (fun {p} hp ↦ (summable_and_tsum_tripleDivisor_sq_div_prime_pow hp).1) (Nat.primesLE Y)
  rw [Finset.filter_true_of_mem fun _ hp ↦ Nat.prime_of_mem_primesLE hp] at hhas
  let emb : {x // x ∈ Finset.Icc 1 Y} ↪ Nat.factoredNumbers (Nat.primesLE Y) :=
    ⟨fun x ↦ ⟨x.1, by
        have hx := Finset.mem_Icc.mp x.2
        exact Nat.mem_factoredNumbers_of_primeFactors_subset (by omega) fun p hp ↦
          Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega)
            (Nat.dvd_of_mem_primeFactors hp)).trans hx.2, Nat.prime_of_mem_primeFactors hp⟩⟩,
      fun _ _ hxy ↦
        Subtype.ext (congrArg (fun z : Nat.factoredNumbers (Nat.primesLE Y) ↦ (z : ℕ)) hxy)⟩
  have hsum_le_prod : ∑ n ∈ Finset.Icc 1 Y, f n ≤ ∏ p ∈ Nat.primesLE Y, ∑' r : ℕ, f (p ^ r) := by
    rw [show ∑ n ∈ Finset.Icc 1 Y, f n = ∑ m ∈ (Finset.Icc 1 Y).attach.map emb, f m by
        rw [Finset.sum_map, ← Finset.sum_attach (Finset.Icc 1 Y) f]; rfl, ← hhas.tsum_eq]
    exact hhas.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)
  have hprod_le_exp : ∏ p ∈ Nat.primesLE Y, (∑' r : ℕ, f (p ^ r)) ≤
      Real.exp (9 * EulerProduct.mertensSecondSum Y + 5000 * S₂) := by
    have h1 : ∏ p ∈ Nat.primesLE Y, (∑' r : ℕ, f (p ^ r)) ≤
        ∏ p ∈ Nat.primesLE Y, Real.exp (9 / (p : ℝ) + 5000 / (p : ℝ) ^ 2) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ by positivity) fun _ hp ↦
        (summable_and_tsum_tripleDivisor_sq_div_prime_pow (Nat.prime_of_mem_primesLE hp)).2
    rw [← Real.exp_sum, Finset.sum_add_distrib] at h1
    have hsum1 : ∑ p ∈ Nat.primesLE Y, 9 / (p : ℝ) = 9 * EulerProduct.mertensSecondSum Y := by
      rw [EulerProduct.mertensSecondSum_eq, Nat.floor_natCast, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum2 : ∑ p ∈ Nat.primesLE Y, 5000 / (p : ℝ) ^ 2 ≤ 5000 * S₂ := by
      rw [show ∑ p ∈ Nat.primesLE Y, 5000 / (p : ℝ) ^ 2 = 5000 * ∑ p ∈ Nat.primesLE Y,
          (if p.Prime then 1 / (p : ℝ) ^ 2 else 0) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ hp ↦ by
          rw [ite_eq_left (Nat.prime_of_mem_primesLE hp)]; ring]
      exact mul_le_mul_of_nonneg_left (EulerProduct.summable_prime_one_div_sq.sum_le_tsum _
        fun _ _ ↦ by split_ifs <;> positivity) (by norm_num)
    exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  have hY2 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogY_ge : Real.log 2 ≤ Real.log (Y : ℝ) := Real.log_le_log zero_lt_two hY2
  have hmertens := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hY2
  have hdiv_le := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 15) hlog2_pos hlogY_ge
  have hexp_le : Real.exp (9 * EulerProduct.mertensSecondSum (Y : ℝ) + 5000 * S₂) ≤
      Real.exp (B₀ + 9 * Real.log (Real.log (Y : ℝ))) :=
    Real.exp_le_exp.mpr (by dsimp only [B₀]; linarith [(abs_le.mp hmertens).2])
  refine hsum_le_prod.trans (hprod_le_exp.trans (hexp_le.trans_eq ?_))
  rw [Real.exp_add, show (9 : ℝ) * Real.log (Real.log (Y : ℝ)) =
      ((9 : ℕ) : ℝ) * Real.log (Real.log (Y : ℝ)) by norm_num,
    Real.exp_nat_mul, Real.exp_log (hlog2_pos.trans_le hlogY_ge)]

end TripleDivisor

/-! ### Exceptional mollifier and $L^2$ orthogonality -/

section ExceptionalMollifier

/-- The Bui–Pratt–Zaharescu exceptional mollifier of length `X` twisted by `ψ` modulo `D`:
`M(χ) = ∑_{n ≤ X, D ∤ n} (twistedMoebius ψ n) * χ(n) / √n`. -/
noncomputable def exceptionalMollifier {D q : ℕ} (ψ : DirichletCharacter ℂ D) (X : ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n ↦ ¬ D ∣ n),
    (twistedMoebius ψ n * χ n) / ((Real.sqrt n : ℝ) : ℂ)

/-- Definitional unfolding of `PaperLib.DirichletCharacter.exceptionalMollifier`. -/
theorem exceptionalMollifier_def {D q : ℕ} (ψ : DirichletCharacter ℂ D) (X : ℕ)
    (χ : DirichletCharacter ℂ q) :
    exceptionalMollifier ψ X χ =
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n ↦ ¬ D ∣ n),
        (twistedMoebius ψ n * χ n) / ((Real.sqrt n : ℝ) : ℂ) := by rfl

/-- At cutoff `X = 0`, the exceptional mollifier vanishes identically. -/
@[simp, grind =] theorem exceptionalMollifier_zero {D q : ℕ} (ψ : DirichletCharacter ℂ D)
    (χ : DirichletCharacter ℂ q) : exceptionalMollifier ψ 0 χ = 0 := by simp [exceptionalMollifier]

/-- At cutoff `X = 1` with `1 < D`, the exceptional mollifier evaluates to `1`. -/
@[simp, grind =] theorem exceptionalMollifier_one_of_one_lt {D q : ℕ} (hD : 1 < D)
    (ψ : DirichletCharacter ℂ D) (χ : DirichletCharacter ℂ q) : exceptionalMollifier ψ 1 χ = 1 := by
  have hndvd : ¬ D ∣ 1 := fun hd ↦ by have := Nat.le_of_dvd one_pos hd; omega
  rw [exceptionalMollifier, Finset.Icc_self, Finset.filter_singleton, ite_eq_left hndvd,
    Finset.sum_singleton]; simp

private lemma sum_norm_dirichletPoly_sq_eq {q : ℕ} [Fact q.Prime] {X : ℕ} (hXq : X < q)
    (c : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ Finset.Icc 1 X, c n * χ n‖ ^ 2 =
      (q.totient : ℝ) * ∑ n ∈ Finset.Icc 1 X, ‖c n‖ ^ 2 := by
  apply Complex.ofReal_injective; push_cast
  have hmul_conj (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp_rw [hmul_conj, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner (m : ℕ) (hm : m ∈ Finset.Icc 1 X) :
      ∑ χ : DirichletCharacter ℂ q,
          ∑ n ∈ Finset.Icc 1 X, c m * χ m * (starRingEnd ℂ (c n) * starRingEnd ℂ (χ n)) =
        (q.totient : ℂ) * (c m * starRingEnd ℂ (c m)) := by
    rw [Finset.sum_comm]
    have hpair (n : ℕ) (hn : n ∈ Finset.Icc 1 X) :
        ∑ χ : DirichletCharacter ℂ q,
            c m * χ m * (starRingEnd ℂ (c n) * starRingEnd ℂ (χ n)) =
          if n = m then (q.totient : ℂ) * (c m * starRingEnd ℂ (c m)) else 0 := by
      have hn_mem := Finset.mem_Icc.mp hn; have hm_mem := Finset.mem_Icc.mp hm
      have hu : IsUnit (n : ZMod q) := isUnit_iff_ne_zero.mpr fun h0 ↦ by
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff n q).mp h0); omega
      simp_rw [show ∀ χ : DirichletCharacter ℂ q, c m * χ m * (starRingEnd ℂ (c n) *
          starRingEnd ℂ (χ n)) = (c m * starRingEnd ℂ (c n)) * (χ (n : ZMod q)⁻¹ * χ (m : ZMod q))
        from fun χ ↦ by rw [← Complex.star_def, MulChar.star_apply', MulChar.inv_apply']; ring,
        ← Finset.mul_sum]
      rw [sum_char_inv_mul_char_eq ℂ hu (m : ZMod q)]
      have heq : ((n : ZMod q) = (m : ZMod q)) ↔ n = m := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [heq]; split_ifs with hnm
      · subst hnm; ring
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hpair, Finset.sum_ite_eq', ite_eq_left hm]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- **Exact $L^2$ orthogonality for `exceptionalMollifier`**: for prime `q` and cutoff `X < q`,
`∑ χ, ‖exceptionalMollifier ψ X χ‖^2 = φ(q) * ∑_{n ≤ X, D ∤ n} ‖twistedMoebius ψ n‖^2 / n`. -/
theorem sum_norm_exceptionalMollifier_sq_eq {D q : ℕ} [Fact q.Prime]
    (ψ : DirichletCharacter ℂ D) {X : ℕ} (hXq : X < q) :
    ∑ χ : DirichletCharacter ℂ q, ‖exceptionalMollifier ψ X χ‖ ^ 2 =
      (q.totient : ℝ) * ∑ n ∈ (Finset.Icc 1 X).filter (fun n ↦ ¬ D ∣ n),
        ‖twistedMoebius ψ n‖ ^ 2 / (n : ℝ) := by
  let c : ℕ → ℂ := fun n ↦ if ¬ D ∣ n then twistedMoebius ψ n / ((Real.sqrt n : ℝ) : ℂ) else 0
  have hrew (χ : DirichletCharacter ℂ q) :
      exceptionalMollifier ψ X χ = ∑ n ∈ Finset.Icc 1 X, c n * χ n := by
    rw [exceptionalMollifier, Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [c]; split_ifs <;> ring
  simp_rw [hrew]; rw [sum_norm_dirichletPoly_sq_eq hXq c]; congr 1; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; simp only [c]
  by_cases hnd : ¬ D ∣ n
  · rw [ite_eq_left hnd, ite_eq_left hnd, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  · rw [ite_eq_right hnd, ite_eq_right hnd, norm_zero, zero_pow two_ne_zero]

/-- **Bilinear $L^2$ orthogonality bound (same-character form)**: for prime `q`, cutoffs `X, Y`
with `X * Y < q`, and `a, b : ℕ → ℂ`,
`∑ χ, ‖(∑_{l ≤ X} a l χ l) * (∑_{k ≤ Y} b k χ k)‖^2 ≤ φ(q) ∑_{n ≤ XY} (∑_{lk=n} |a l||b k|)^2`. -/
theorem sum_norm_mul_dirichletPoly_sq_le {q : ℕ} [Fact q.Prime] {X Y : ℕ} (hXY : X * Y < q)
    (a b : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q,
        ‖(∑ l ∈ Finset.Icc 1 X, a l * χ l) * (∑ k ∈ Finset.Icc 1 Y, b k * χ k)‖ ^ 2 ≤
      (q.totient : ℝ) * ∑ n ∈ Finset.Icc 1 (X * Y),
        (∑ p ∈ n.divisorsAntidiagonal, ‖a p.1‖ * ‖b p.2‖) ^ 2 := by
  let c : ℕ → ℂ := fun n ↦
    ∑ p ∈ n.divisorsAntidiagonal.filter (fun p ↦ p.1 ≤ X ∧ p.2 ≤ Y), a p.1 * b p.2
  have hprod (χ : DirichletCharacter ℂ q) :
      (∑ l ∈ Finset.Icc 1 X, a l * χ l) * (∑ k ∈ Finset.Icc 1 Y, b k * χ k) =
        ∑ n ∈ Finset.Icc 1 (X * Y), c n * χ n := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 X ×ˢ Finset.Icc 1 Y)
        (t := Finset.Icc 1 (X * Y)) (g := fun lk : ℕ × ℕ ↦ lk.1 * lk.2) (fun lk hlk ↦ by
          rcases Finset.mem_product.mp hlk with ⟨hl, hk⟩; rw [Finset.mem_Icc] at hl hk ⊢
          exact ⟨Nat.mul_pos hl.1 hk.1, Nat.mul_le_mul hl.2 hk.2⟩)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hset : (Finset.Icc 1 X ×ˢ Finset.Icc 1 Y).filter (fun lk ↦ lk.1 * lk.2 = n) =
        n.divisorsAntidiagonal.filter (fun p ↦ p.1 ≤ X ∧ p.2 ≤ Y) := by
      ext ⟨l, k⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Nat.mem_divisorsAntidiagonal]
      exact ⟨fun ⟨⟨⟨_, hl⟩, ⟨_, hk⟩⟩, hm⟩ ↦ ⟨⟨hm, hn_pos.ne'⟩, hl, hk⟩,
        fun ⟨⟨hm, _⟩, hl, hk⟩ ↦ ⟨⟨⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul (hm.symm ▸ hn_pos.ne')),
          hl⟩, ⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul (hm.symm ▸ hn_pos.ne')), hk⟩⟩, hm⟩⟩
    rw [hset, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [← (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp hp).1).1, Nat.cast_mul, map_mul]
      ring
  simp_rw [hprod]; rw [sum_norm_dirichletPoly_sq_eq hXY c]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans <| by
      simp_rw [norm_mul]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) 2) (Nat.cast_nonneg _)

/-- **Bilinear $L^2$ orthogonality bound (inverse-character form)**: for prime `q`, cutoffs `X, Y`
with `X * Y < q`, and `a, b : ℕ → ℂ`,
`∑ χ, ‖(∑_{l ≤ X} a l χ l) * (∑_{k ≤ Y} b k χ⁻¹ k)‖^2 ≤ φ(q) ∑_{n ≤ XY} (∑_{lk=n} |a l||b k|)^2`.
-/
theorem sum_norm_mul_inv_dirichletPoly_sq_le {q : ℕ} [Fact q.Prime] {X Y : ℕ} (hXY : X * Y < q)
    (a b : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q,
        ‖(∑ l ∈ Finset.Icc 1 X, a l * χ l) * (∑ k ∈ Finset.Icc 1 Y, b k * χ⁻¹ k)‖ ^ 2 ≤
      (q.totient : ℝ) * ∑ n ∈ Finset.Icc 1 (X * Y),
        (∑ p ∈ n.divisorsAntidiagonal, ‖a p.1‖ * ‖b p.2‖) ^ 2 := by
  have hnorm_eq (χ : DirichletCharacter ℂ q) :
      ‖(∑ l ∈ Finset.Icc 1 X, a l * χ l) * (∑ k ∈ Finset.Icc 1 Y, b k * χ⁻¹ k)‖ =
        ‖(∑ l ∈ Finset.Icc 1 X, a l * χ l) * (∑ k ∈ Finset.Icc 1 Y, starRingEnd ℂ (b k) * χ k)‖ :=
    by
      rw [norm_mul, norm_mul, ← Complex.norm_conj (∑ k ∈ Finset.Icc 1 Y, b k * χ⁻¹ k)]
      congr 2; rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [map_mul, ← Complex.star_def, MulChar.star_apply', inv_inv]
  simp_rw [hnorm_eq]
  simpa only [Complex.norm_conj] using
    sum_norm_mul_dirichletPoly_sq_le hXY a (fun k ↦ starRingEnd ℂ (b k))

end ExceptionalMollifier

/-! ### Unit-modulus Blaschke phase -/

section BlaschkePhase

/-- Unit-modulus Blaschke phase `z / star z` of `z : ℂ` (defaulting to `1` at `z = 0`),
arising when multiplying the dual piece of a functional equation by a complex mollifier. -/
noncomputable def blaschkePhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / star z

/-- Definitional unfolding of `PaperLib.DirichletCharacter.blaschkePhase`. -/
theorem blaschkePhase_def (z : ℂ) : blaschkePhase z = if z = 0 then 1 else z / star z := by rfl

/-- At `z = 0`, `blaschkePhase 0 = 1`. -/
@[simp, grind =] theorem blaschkePhase_zero : blaschkePhase 0 = 1 := by simp [blaschkePhase]

/-- For `z ≠ 0`, `blaschkePhase z = z / star z`. -/
theorem blaschkePhase_of_ne_zero {z : ℂ} (hz : z ≠ 0) : blaschkePhase z = z / star z := by
  rw [blaschkePhase, ite_eq_right hz]

/-- At `z = 1`, `blaschkePhase 1 = 1`. -/
@[simp, grind =] theorem blaschkePhase_one : blaschkePhase 1 = 1 := by
  simp [blaschkePhase]

/-- `blaschkePhase z` has unit modulus for every `z : ℂ`. -/
@[simp, grind =] theorem norm_blaschkePhase (z : ℂ) : ‖blaschkePhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [blaschkePhase_of_ne_zero hz, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hz)]

/-- Multiplying `star z` by `blaschkePhase z` recovers `z` whenever `z ≠ 0`. -/
theorem blaschkePhase_mul_star {z : ℂ} (hz : z ≠ 0) : blaschkePhase z * star z = z := by
  rw [blaschkePhase_of_ne_zero hz, div_mul_cancel₀ _ (star_ne_zero.mpr hz)]

/-- Exact imaginary-part identity `‖blaschkePhase z - 1‖ * ‖z‖ = 2 * |z.im|` for all `z : ℂ`. -/
theorem norm_blaschkePhase_sub_one_mul_norm (z : ℂ) :
    ‖blaschkePhase z - 1‖ * ‖z‖ = 2 * |z.im| := by
  by_cases hz : z = 0
  · simp [hz]
  · have hsub : z - star z = ((2 * z.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [two_mul]
    rw [blaschkePhase_of_ne_zero hz, ← norm_star z, ← norm_mul, sub_mul,
      div_mul_cancel₀ _ (star_ne_zero.mpr hz), one_mul, hsub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two, norm_I, mul_one]

/-- Whenever `z.im ≠ 0`, the Blaschke phase `blaschkePhase z` is not equal to `1`. -/
theorem blaschkePhase_ne_one_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : blaschkePhase z ≠ 1 := by
  intro h
  have h0 := norm_blaschkePhase_sub_one_mul_norm z
  rw [h, sub_self, norm_zero, zero_mul] at h0
  linarith [abs_pos.mpr hz]

end BlaschkePhase

/-! ### Canonical Bui–Pratt–Zaharescu megatheorem and corollaries -/

section MegatheoremPillar

/-- **Bui–Pratt–Zaharescu mollified second moment** (Bui–Pratt–Zaharescu 2021, *Math. Ann.*):
for `ε > 0` and `C > 300`, there exists `K > 0` such that for every squarefree fundamental
discriminant `D > 1` with primitive quadratic `ψ` modulo `D` and every prime `q` coprime to `D`
with `D ^ 300 ≤ q ≤ D ^ C`, the mean square of
`L(1/2, χ) L(1/2, χ ⊠ ψ) M(χ) - (1 + ε(χ) ε(χ ⊠ ψ) u(M(χ)))` over nonprincipal `χ` mod `q` (where
`u = blaschkePhase`) is at most `K * (Re L(1, ψ) * q * (log q)^(25 + ε) + q / (log q)^(1 - ε))`. -/
megatheorem buiPrattZaharescu_mollified_second_moment :
    ∀ {ε C : ℝ}, 0 < ε → 300 < C →
      ∃ K : ℝ, 0 < K ∧
        ∀ (D : ℕ) [NeZero D], Int.IsFundamentalDiscr (D : ℤ) → Squarefree D → 1 < D →
          ∀ (ψ : DirichletCharacter ℂ D), ψ.IsPrimitive → ψ.IsQuadratic →
          ∀ (q : ℕ) [Fact q.Prime], (D : ℝ) ^ (300 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ (D : ℝ) ^ C →
            ∀ (hcop : Nat.Coprime q D),
              ∑ χ ∈ nonprincipalFinset q,
                ‖χ.LFunction (1 / 2) * (χ.chineseRemainderProd hcop ψ).LFunction (1 / 2) *
                    exceptionalMollifier ψ (D ^ 20) χ -
                  (1 + χ.rootNumber * (χ.chineseRemainderProd hcop ψ).rootNumber *
                    blaschkePhase (exceptionalMollifier ψ (D ^ 20) χ))‖ ^ 2 ≤
                K * ((ψ.LFunction 1).re * (q : ℝ) * (Real.log q) ^ (25 + ε) +
                  (q : ℝ) / (Real.log q) ^ (1 - ε))

/-- **Markov exceptional-set cardinality bound**: for any `δ > 0`, the number of nonprincipal
characters `χ` mod `q` whose Blaschke-twisted mollified deviation is at least `δ` is bounded by
`K * δ^(-2)` times the Bui–Pratt–Zaharescu second-moment error bound. -/
@[megatheorem_corollary]
theorem card_filter_norm_mollified_sub_ge_le {ε C : ℝ} (hε : 0 < ε) (hC : 300 < C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (D : ℕ) [NeZero D], Int.IsFundamentalDiscr (D : ℤ) → Squarefree D → 1 < D →
        ∀ (ψ : DirichletCharacter ℂ D), ψ.IsPrimitive → ψ.IsQuadratic →
        ∀ (q : ℕ) [Fact q.Prime], (D : ℝ) ^ (300 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ (D : ℝ) ^ C →
          ∀ (hcop : Nat.Coprime q D) {δ : ℝ}, 0 < δ →
            ((Nat.card {χ : DirichletCharacter ℂ q // χ ≠ 1 ∧
                δ ≤ ‖χ.LFunction (1 / 2) * (χ.chineseRemainderProd hcop ψ).LFunction (1 / 2) *
                    exceptionalMollifier ψ (D ^ 20) χ -
                  (1 + χ.rootNumber * (χ.chineseRemainderProd hcop ψ).rootNumber *
                    blaschkePhase (exceptionalMollifier ψ (D ^ 20) χ))‖} : ℕ) : ℝ) ≤
              K * δ ^ (-2 : ℝ) * ((ψ.LFunction 1).re * (q : ℝ) * (Real.log q) ^ (25 + ε) +
                (q : ℝ) / (Real.log q) ^ (1 - ε)) := by
  obtain ⟨K, hKpos, hK⟩ := buiPrattZaharescu_mollified_second_moment hε hC
  refine ⟨K, hKpos, fun D _ hfund hsf hD ψ hprim hquad q _ hqlo hqhi hcop δ hδ ↦ ?_⟩
  classical
  let E : DirichletCharacter ℂ q → ℝ := fun χ ↦ ‖χ.LFunction (1 / 2) *
    (χ.chineseRemainderProd hcop ψ).LFunction (1 / 2) * exceptionalMollifier ψ (D ^ 20) χ -
    (1 + χ.rootNumber * (χ.chineseRemainderProd hcop ψ).rootNumber *
      blaschkePhase (exceptionalMollifier ψ (D ^ 20) χ))‖
  let S : Finset (DirichletCharacter ℂ q) := (nonprincipalFinset q).filter (fun χ ↦ δ ≤ E χ)
  have hcard : Nat.card {χ : DirichletCharacter ℂ q // χ ≠ 1 ∧ δ ≤ E χ} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext χ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_nonprincipalFinset]
  have hmarkov : (S.card : ℝ) * δ ^ 2 ≤ ∑ χ ∈ nonprincipalFinset q, E χ ^ 2 :=
    (by simp : (S.card : ℝ) * δ ^ 2 = ∑ _χ ∈ S, δ ^ 2).trans_le <|
      (Finset.sum_le_sum fun _ hχ ↦ pow_le_pow_left₀ hδ.le (Finset.mem_filter.mp hχ).2 2).trans <|
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  rw [hcard, Real.rpow_neg hδ.le, Real.rpow_two]
  have h1 : (S.card : ℝ) ≤ (K * ((ψ.LFunction 1).re * (q : ℝ) * (Real.log q) ^ (25 + ε) +
      (q : ℝ) / (Real.log q) ^ (1 - ε))) * (δ ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hδ)]
    exact hmarkov.trans (hK D hfund hsf hD ψ hprim hquad q hqlo hqhi hcop)
  linarith

/-- **Even-character restriction** of the Bui–Pratt–Zaharescu mollified second moment. -/
@[megatheorem_corollary]
theorem buiPrattZaharescu_mollified_second_moment_even {ε C : ℝ} (hε : 0 < ε) (hC : 300 < C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (D : ℕ) [NeZero D], Int.IsFundamentalDiscr (D : ℤ) → Squarefree D → 1 < D →
        ∀ (ψ : DirichletCharacter ℂ D), ψ.IsPrimitive → ψ.IsQuadratic →
        ∀ (q : ℕ) [Fact q.Prime], (D : ℝ) ^ (300 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ (D : ℝ) ^ C →
          ∀ (hcop : Nat.Coprime q D),
            ∑ χ ∈ nonprincipalEvenFinset q,
              ‖χ.LFunction (1 / 2) * (χ.chineseRemainderProd hcop ψ).LFunction (1 / 2) *
                  exceptionalMollifier ψ (D ^ 20) χ -
                (1 + χ.rootNumber * (χ.chineseRemainderProd hcop ψ).rootNumber *
                  blaschkePhase (exceptionalMollifier ψ (D ^ 20) χ))‖ ^ 2 ≤
              K * ((ψ.LFunction 1).re * (q : ℝ) * (Real.log q) ^ (25 + ε) +
                (q : ℝ) / (Real.log q) ^ (1 - ε)) := by
  obtain ⟨K, hKpos, hK⟩ := buiPrattZaharescu_mollified_second_moment hε hC
  exact ⟨K, hKpos, fun D _ hfund hsf hD ψ hprim hquad q _ hqlo hqhi hcop ↦
    (Finset.sum_le_sum_of_subset_of_nonneg (nonprincipalEvenFinset_subset q)
      fun _ _ _ ↦ sq_nonneg _).trans (hK D hfund hsf hD ψ hprim hquad q hqlo hqhi hcop)⟩

end MegatheoremPillar

/-! ### Base cases (under standard Lean axioms), sharpness witnesses, and mollifier necessity -/

section BaseCasesAndSharpness

private lemma stdAddChar_ne_one_prime (q : ℕ) [Fact q.Prime] :
    (ZMod.stdAddChar (N := q) : AddChar (ZMod q) ℂ) ≠ 1 := fun h ↦ by
  have h1 := ZMod.isPrimitive_stdAddChar q one_ne_zero
  rw [h, AddChar.mulShift_one] at h1; exact h1 rfl

private lemma gaussSum_one_prime (q : ℕ) [Fact q.Prime] :
    gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar = -1 := by
  have hsplit := Fintype.sum_eq_zero_add_sum_units (fun x : ZMod q ↦ ZMod.stdAddChar x)
  rw [AddChar.sum_eq_zero_of_ne_one (stdAddChar_ne_one_prime q), AddChar.map_zero_eq_one] at hsplit
  rw [gaussSum_eq_sum_units,
    Finset.sum_congr rfl fun _ _ ↦ by rw [MulChar.one_apply_coe, one_mul]]
  linear_combination -hsplit

private lemma even_of_isFundamentalDiscr_of_squarefree {D : ℕ} [NeZero D]
    (hfund : Int.IsFundamentalDiscr (D : ℤ)) (hsf : Squarefree D)
    {ψ : DirichletCharacter ℂ D} (hprim : ψ.IsPrimitive) (hquad : ψ.IsQuadratic) :
    ψ.Even := by
  have hmod : (D : ℤ) % 4 = 1 := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hfund with ⟨h1, _⟩ | ⟨h4, _⟩
    · exact h1
    · exfalso; have h4D : 4 ∣ D := Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero h4)
      exact absurd (Nat.isUnit_iff.mp (hsf 2 (by simpa using h4D))) (by decide)
  by_contra hnot
  have hfund_neg : Int.IsFundamentalDiscr (-(D : ℤ)) :=
    (associatedFundamentalDiscr_of_odd (ψ.even_or_odd.resolve_left hnot)) ▸
      isFundamentalDiscr_associatedFundamentalDiscr hprim hquad
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hfund_neg with ⟨h1, _⟩ | ⟨h4, _⟩ <;> omega

/-- **Base-case witness at `D = 5`**: `D = 5` is a squarefree fundamental discriminant greater than
`1`, admitting a unique primitive quadratic character `ψ` modulo `5`, which is even, nonprincipal,
has `ψ.rootNumber = 1`, and satisfies `0 < (ψ.LFunction 1).re`. -/
theorem exists_unique_primitive_quadratic_mod_five :
    Int.IsFundamentalDiscr (5 : ℤ) ∧ Squarefree (5 : ℕ) ∧ 1 < (5 : ℕ) ∧
      ∃ ψ : DirichletCharacter ℂ 5,
        (ψ.IsPrimitive ∧ ψ.IsQuadratic ∧ ψ.Even ∧ ψ ≠ 1 ∧ ψ.rootNumber = 1 ∧
          0 < (ψ.LFunction 1).re) ∧
        ∀ ψ' : DirichletCharacter ℂ 5, ψ'.IsPrimitive → ψ'.IsQuadratic → ψ' = ψ := by
  have hsf5 : Squarefree (5 : ℕ) := (by decide : Nat.Prime 5).squarefree
  have hfund5 : Int.IsFundamentalDiscr (5 : ℤ) := Int.isFundamentalDiscr_iff_squarefree.mpr
    (Or.inl ⟨by norm_num, Int.squarefree_natAbs.mp (by simpa using hsf5)⟩)
  let ψ : DirichletCharacter ℂ 5 := TauCeti.kroneckerChar ℂ 5 hfund5.modEq_four hfund5.ne_zero
  have hprim : ψ.IsPrimitive := isPrimitive_kroneckerChar_of_neZero_two hfund5
  have hquad : ψ.IsQuadratic := TauCeti.kroneckerChar_isQuadratic _ _
  have hne1 : ψ ≠ 1 := fun h ↦ by
    have hc := (isPrimitive_def ψ).mp hprim; rw [h, conductor_one] at hc; omega
  refine ⟨hfund5, hsf5, by decide, ψ, ⟨hprim, hquad,
    even_of_isFundamentalDiscr_of_squarefree hfund5 hsf5 hprim hquad, hne1,
    rootNumber_eq_one_of_isQuadratic_of_isPrimitive hprim hquad,
    (Complex.pos_iff.mp (LFunction_apply_one_pos hquad hne1)).1⟩, fun ψ' hprim' hquad' ↦ ?_⟩
  ext u; obtain ⟨n, hn⟩ := ZMod.intCast_surjective (u : ZMod 5)
  rw [← hn, apply_intCast_eq_kroneckerSym hprim' hquad' n, associatedFundamentalDiscr_of_even
    (even_of_isFundamentalDiscr_of_squarefree hfund5 hsf5 hprim' hquad')]
  exact (TauCeti.kroneckerChar_intCast hfund5.modEq_four hfund5.ne_zero n).symm

/-- **Fixed-pair realization** (under standard Lean axioms): for any fixed `(D, ψ, q)` with `1 < D`,
`ψ` primitive quadratic modulo `D`, and prime `q` coprime to `D`, `0 < (ψ.LFunction 1).re` ensures
the right-hand side is strictly positive, yielding a constant `K > 0` for that fixed pair. -/
theorem buiPrattZaharescu_mollified_second_moment_fixed_pair
    (ε : ℝ) {D : ℕ} [NeZero D] (hD : 1 < D)
    {ψ : DirichletCharacter ℂ D} (hprim : ψ.IsPrimitive) (hquad : ψ.IsQuadratic)
    {q : ℕ} [Fact q.Prime] (hcop : Nat.Coprime q D) :
    ∃ K : ℝ, 0 < K ∧
      ∑ χ ∈ nonprincipalFinset q,
        ‖χ.LFunction (1 / 2) * (χ.chineseRemainderProd hcop ψ).LFunction (1 / 2) *
            exceptionalMollifier ψ (D ^ 20) χ -
          (1 + χ.rootNumber * (χ.chineseRemainderProd hcop ψ).rootNumber *
            blaschkePhase (exceptionalMollifier ψ (D ^ 20) χ))‖ ^ 2 ≤
        K * ((ψ.LFunction 1).re * (q : ℝ) * (Real.log q) ^ (25 + ε) +
          (q : ℝ) / (Real.log q) ^ (1 - ε)) := by
  have hne1 : ψ ≠ 1 := fun h ↦ by
    have hc := (isPrimitive_def ψ).mp hprim; rw [h, conductor_one] at hc; omega
  have hLpos : 0 < (ψ.LFunction 1).re :=
    (Complex.pos_iff.mp (LFunction_apply_one_pos hquad hne1)).1
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
  set RHS : ℝ := (ψ.LFunction 1).re * (q : ℝ) * (Real.log q) ^ (25 + ε) +
    (q : ℝ) / (Real.log q) ^ (1 - ε)
  have hRHS_pos : 0 < RHS := add_pos
    (mul_pos (mul_pos hLpos (zero_lt_one.trans hq1)) (Real.rpow_pos_of_pos (Real.log_pos hq1) _))
    (div_pos (zero_lt_one.trans hq1) (Real.rpow_pos_of_pos (Real.log_pos hq1) _))
  set LHS : ℝ := ∑ χ ∈ nonprincipalFinset q,
    ‖χ.LFunction (1 / 2) * (χ.chineseRemainderProd hcop ψ).LFunction (1 / 2) *
        exceptionalMollifier ψ (D ^ 20) χ -
      (1 + χ.rootNumber * (χ.chineseRemainderProd hcop ψ).rootNumber *
        blaschkePhase (exceptionalMollifier ψ (D ^ 20) χ))‖ ^ 2
  have : 0 ≤ LHS := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨(LHS + 1) / RHS, div_pos (by linarith) hRHS_pos, by
    rw [div_mul_cancel₀ _ hRHS_pos.ne']; linarith⟩

/-- **Sharpness of primitivity (`ψ.IsPrimitive`)**: at `D = 5`, the principal character `1` is
quadratic and imprimitive, and `‖(1 : DirichletCharacter ℂ 5).rootNumber‖ ≠ 1`. -/
theorem not_norm_rootNumber_eq_one_principal_five :
    ¬ (1 : DirichletCharacter ℂ 5).IsPrimitive ∧
      (1 : DirichletCharacter ℂ 5).IsQuadratic ∧
      ‖(1 : DirichletCharacter ℂ 5).rootNumber‖ ≠ 1 := by
  classical
  refine ⟨fun hp ↦ by have hc := (isPrimitive_def _).mp hp; rw [conductor_one] at hc; omega,
    fun x ↦ if hx : IsUnit x then Or.inr (Or.inl (MulChar.one_apply hx))
      else Or.inl (MulChar.map_nonunit 1 hx), ?_⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hev : (1 : DirichletCharacter ℂ 5).Even := MulChar.one_apply isUnit_one.neg
  change ‖gaussSum (1 : DirichletCharacter ℂ 5) ZMod.stdAddChar /
    I ^ (if (1 : DirichletCharacter ℂ 5).Even then 0 else 1) / ((5 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖ ≠ 1
  rw [gaussSum_one_prime 5, ite_eq_left hev, pow_zero, div_one, norm_div, norm_neg, norm_one,
    show ‖((5 : ℕ) : ℂ) ^ (1 / 2 : ℂ)‖ = Real.sqrt 5 by
      rw [show ((5 : ℕ) : ℂ) = ((5 : ℝ) : ℂ) by norm_num,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 5), Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _), Real.sqrt_eq_rpow]]
  intro h1
  have hsq5 : Real.sqrt 5 = 1 := by
    linarith [(div_eq_iff (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne').mp h1]
  have : (5 : ℝ) = 1 := by rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), hsq5]; norm_num
  norm_num at this

/-- **Sharpness of `Int.IsFundamentalDiscr` and `Squarefree`**: `D = 3` is squarefree and `> 1`
but not a fundamental discriminant; `D = 8` is a fundamental discriminant and `> 1` but not
squarefree. -/
theorem not_isFundamentalDiscr_three_and_not_squarefree_eight :
    (Squarefree (3 : ℕ) ∧ 1 < (3 : ℕ) ∧ ¬ Int.IsFundamentalDiscr (3 : ℤ)) ∧
      (Int.IsFundamentalDiscr (8 : ℤ) ∧ 1 < (8 : ℕ) ∧ ¬ Squarefree (8 : ℕ)) := by
  have hfund8 : Int.IsFundamentalDiscr (8 : ℤ) := Int.isFundamentalDiscr_iff_squarefree.mpr
    (Or.inr ⟨by norm_num, Int.squarefree_natAbs.mp (by simpa using Nat.prime_two.squarefree),
      Or.inl (by norm_num)⟩)
  refine ⟨⟨Nat.prime_three.squarefree, by decide, fun h ↦ ?_⟩,
    ⟨hfund8, by decide, fun h ↦ absurd (Nat.isUnit_iff.mp (h 2 (by decide))) (by decide)⟩⟩
  rcases Int.isFundamentalDiscr_iff_squarefree.mp h with ⟨h1, _⟩ | ⟨h4, _⟩ <;> omega

private lemma rootNumber_mul_chineseRemainderProd {D q : ℕ} [NeZero D] [Fact q.Prime]
    (hfund : Int.IsFundamentalDiscr (D : ℤ)) (hsf : Squarefree D)
    {ψ : DirichletCharacter ℂ D} (hprim : ψ.IsPrimitive) (hquad : ψ.IsQuadratic)
    (hcop : Nat.Coprime q D) (χ : DirichletCharacter ℂ q) :
    χ.rootNumber * (χ.chineseRemainderProd hcop ψ).rootNumber =
      (ψ q / (q : ℂ)) * χ (-D : ZMod q) * (gaussSum χ ZMod.stdAddChar) ^ 2 := by
  classical
  have hp : q.Prime := Fact.out
  have hψ_even : ψ.Even := even_of_isFundamentalDiscr_of_squarefree hfund hsf hprim hquad
  have hψ_gs : gaussSum ψ ZMod.stdAddChar = (D : ℂ) ^ (1 / 2 : ℂ) := by
    simpa only [ite_eq_left hψ_even, pow_zero, one_mul] using
      gaussSum_eq_I_pow_mul_sqrt_of_isQuadratic_of_isPrimitive hprim hquad
  have hD_half_ne : (D : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [show (D : ℂ) = ((D : ℝ) : ℂ) by norm_cast,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (Nat.cast_nonneg D)]
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos D)) _).ne'
  have hq_half_sq : (q : ℂ) ^ (1 / 2 : ℂ) * (q : ℂ) ^ (1 / 2 : ℂ) = (q : ℂ) := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne_zero), add_halves, Complex.cpow_one]
  have hmul_half : (((q * D : ℕ) : ℂ) ^ (1 / 2 : ℂ)) =
      ((q : ℂ) ^ (1 / 2 : ℂ)) * ((D : ℂ) ^ (1 / 2 : ℂ)) := by
    rw [Nat.cast_mul, show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
      show (D : ℂ) = ((D : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_mul,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (mul_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg D)),
      ← Complex.ofReal_cpow (Nat.cast_nonneg q), ← Complex.ofReal_cpow (Nat.cast_nonneg D),
      Real.mul_rpow (Nat.cast_nonneg q) (Nat.cast_nonneg D), Complex.ofReal_mul]
  have hI_sq : I ^ (if χ.Even then 0 else 1) * I ^ (if χ.Even then 0 else 1) = χ (-1) := by
    rcases χ.even_or_odd with he | ho
    · rw [ite_eq_left he, pow_zero, one_mul, he]
    · rw [ite_eq_right ho.not_even, pow_one, Complex.I_mul_I, ho]
  have hχneg_sq : χ (-1) * χ (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  change (gaussSum χ ZMod.stdAddChar / I ^ (if χ.Even then 0 else 1) / (q : ℂ) ^ (1 / 2 : ℂ)) *
    (gaussSum (χ.chineseRemainderProd hcop ψ) ZMod.stdAddChar /
      I ^ (if (χ.chineseRemainderProd hcop ψ).Even then 0 else 1) /
      ((q * D : ℕ) : ℂ) ^ (1 / 2 : ℂ)) = _
  rw [show (χ.chineseRemainderProd hcop ψ).Even ↔ χ.Even by
      have hψ1 : ψ (-1) = 1 := hψ_even
      simp only [_root_.DirichletCharacter.Even, chineseRemainderProd_apply_neg_one, hψ1, mul_one],
    gaussSum_chineseRemainderProd_stdAddChar, hψ_gs, hmul_half,
    show χ (-D : ZMod q) = χ (-1) * χ (D : ZMod q) by rw [← map_mul, neg_one_mul],
    div_div, div_div, div_mul_div_comm,
    show (I ^ (if χ.Even then 0 else 1) * (q : ℂ) ^ (1 / 2 : ℂ)) *
        (I ^ (if χ.Even then 0 else 1) * ((q : ℂ) ^ (1 / 2 : ℂ) * (D : ℂ) ^ (1 / 2 : ℂ))) =
        χ (-1) * (q : ℂ) * (D : ℂ) ^ (1 / 2 : ℂ) by
      rw [show (I ^ (if χ.Even then 0 else 1) * (q : ℂ) ^ (1 / 2 : ℂ)) *
          (I ^ (if χ.Even then 0 else 1) * ((q : ℂ) ^ (1 / 2 : ℂ) * (D : ℂ) ^ (1 / 2 : ℂ))) =
          (I ^ (if χ.Even then 0 else 1) * I ^ (if χ.Even then 0 else 1)) *
            ((q : ℂ) ^ (1 / 2 : ℂ) * (q : ℂ) ^ (1 / 2 : ℂ)) * (D : ℂ) ^ (1 / 2 : ℂ) by ring,
        hI_sq, hq_half_sq]]
  field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, hD_half_ne, left_ne_zero_of_mul_eq_one hχneg_sq]
  linear_combination (ψ q * χ D * (gaussSum χ ZMod.stdAddChar) ^ 2) * hχneg_sq.symm

/-- **Mollifier necessity via Weil's Kloosterman bound** (under standard Lean axioms):
when the mollifier `M(χ)` is dropped, for any squarefree fundamental discriminant `D` with
primitive quadratic `ψ` modulo `D` and any prime `q ≥ 25` coprime to `D`,
`∑ χ ∈ nonprincipalFinset q, ‖1 + χ.rootNumber * (χ ⊠ ψ).rootNumber‖ ^ 2 ≥ q`. -/
theorem sum_norm_one_add_rootNumber_prod_sq_ge {D : ℕ} [NeZero D]
    (hfund : Int.IsFundamentalDiscr (D : ℤ)) (hsf : Squarefree D)
    {ψ : DirichletCharacter ℂ D} (hprim : ψ.IsPrimitive) (hquad : ψ.IsQuadratic)
    {q : ℕ} [Fact q.Prime] (hq : 25 ≤ q) (hcop : Nat.Coprime q D) :
    (q : ℝ) ≤ ∑ χ ∈ nonprincipalFinset q,
      ‖1 + χ.rootNumber * (χ.chineseRemainderProd hcop ψ).rootNumber‖ ^ 2 := by
  classical
  have hp : q.Prime := Fact.out
  let w : DirichletCharacter ℂ q → ℂ := fun χ ↦
    χ.rootNumber * (χ.chineseRemainderProd hcop ψ).rootNumber
  have hsum_expand : ∑ χ ∈ nonprincipalFinset q, ‖1 + w χ‖ ^ 2 =
      2 * ((q : ℝ) - 2) + 2 * (∑ χ ∈ nonprincipalFinset q, w χ).re := by
    have hterm (χ : DirichletCharacter ℂ q) (hχ : χ ∈ nonprincipalFinset q) :
        ‖1 + w χ‖ ^ 2 = 2 + 2 * (w χ).re := by
      have hχ_prim : χ.IsPrimitive := (isPrimitive_def χ).mpr <|
        (hp.eq_one_or_self_of_dvd χ.conductor χ.conductor_dvd_level).resolve_left fun h1 ↦
          mem_nonprincipalFinset.mp hχ (eq_one_iff_conductor_eq_one.mpr h1)
      have hsq : ‖w χ‖ ^ 2 = 1 := by
        rw [show w χ = χ.rootNumber * (χ.chineseRemainderProd hcop ψ).rootNumber from rfl, norm_mul,
          norm_rootNumber_of_isPrimitive hχ_prim, norm_rootNumber_of_isPrimitive
            ((isPrimitive_chineseRemainderProd_iff hcop χ ψ).mpr ⟨hχ_prim, hprim⟩), mul_one,
          one_pow]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq ⊢
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      nlinarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      card_nonprincipalFinset, Nat.totient_prime hp, ← Finset.mul_sum, Complex.re_sum,
      show ((q - 1 - 1 : ℕ) : ℝ) = (q : ℝ) - 2 by
        rw [show q - 1 - 1 = q - 2 by omega, Nat.cast_sub (by omega : 2 ≤ q)]; norm_num]; ring
  have hnegD_ne : (-D : ZMod q) ≠ 0 := by
    rw [neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]; intro hd
    have h1 := Nat.dvd_gcd (dvd_refl q) hd; rw [hcop.gcd_eq_one] at h1
    exact hp.ne_one (Nat.dvd_one.mp h1)
  let u : (ZMod q)ˣ := Units.mk0 (-D : ZMod q) hnegD_ne
  let K : ℂ := AddChar.kloostermanSum (ZMod.stdAddChar (N := q)) 1 ((u⁻¹ : (ZMod q)ˣ) : ZMod q)
  have hkloost : ((q : ℂ) - 1) * K =
      ∑ χ : DirichletCharacter ℂ q, χ (-D : ZMod q) * (gaussSum χ ZMod.stdAddChar) ^ 2 := by
    have hinv (χ : DirichletCharacter ℂ q) :
        χ⁻¹ (1 * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) = χ (-D : ZMod q) := by
      rw [one_mul, MulChar.inv_apply', ← Units.val_inv_eq_inv_val, inv_inv]; rfl
    simpa only [hinv, ZMod.card] using AddChar.card_sub_one_mul_kloostermanSum_eq_sum_gaussSum_sq
      (ZMod.stdAddChar (N := q)) (a := (1 : ZMod q)) (b := ((u⁻¹ : (ZMod q)ˣ) : ZMod q))
      one_ne_zero (u⁻¹).ne_zero
  have hsum_w : ∑ χ ∈ nonprincipalFinset q, w χ = (ψ q / (q : ℂ)) * (((q : ℂ) - 1) * K - 1) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ q ↦ χ (-D : ZMod q) * (gaussSum χ ZMod.stdAddChar) ^ 2)
      (Finset.mem_univ (1 : DirichletCharacter ℂ q))
    rw [show (1 : DirichletCharacter ℂ q) (-D : ZMod q) *
        (gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar) ^ 2 = 1 by
        rw [show (-D : ZMod q) = (u : ZMod q) from rfl, MulChar.one_apply_coe,
          gaussSum_one_prime q]; norm_num, ← nonprincipalFinset_def] at hsplit
    rw [Finset.sum_congr rfl fun χ _ ↦ by
        rw [show w χ = _ from rootNumber_mul_chineseRemainderProd hfund hsf hprim hquad hcop χ,
          mul_assoc], ← Finset.mul_sum,
      show ∑ χ ∈ nonprincipalFinset q, χ (-D : ZMod q) * (gaussSum χ ZMod.stdAddChar) ^ 2 =
        ((q : ℂ) - 1) * K - 1 by linear_combination hsplit - hkloost]
  have hweil : ‖K‖ ≤ 2 * Real.sqrt q := by
    simpa only [ZMod.card] using AddChar.norm_kloostermanSum_le_two_mul_sqrt_card
      (stdAddChar_ne_one_prime q) (Or.inl one_ne_zero)
  have hnorm_sum_w : ‖∑ χ ∈ nonprincipalFinset q, w χ‖ ≤ 2 * Real.sqrt q := by
    rw [hsum_w, norm_mul, norm_div, Complex.norm_natCast]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hp.pos
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp.one_lt.le
    have hnorm_q1 : ‖(q : ℂ) - 1‖ = (q : ℝ) - 1 := by
      rw [show (q : ℂ) - 1 = (((q : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have htri : ‖((q : ℂ) - 1) * K - 1‖ ≤ ((q : ℝ) - 1) * (2 * Real.sqrt q) + 1 :=
      (norm_sub_le _ _).trans <| by rw [norm_mul, hnorm_q1, norm_one]; gcongr
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt q := Real.sqrt_one ▸ Real.sqrt_le_sqrt hq_ge1
    refine (mul_le_mul (div_le_div_of_nonneg_right (norm_char_apply_le_one ψ (q : ZMod D))
      hq_pos.le) htri (norm_nonneg _) (by positivity)).trans <|
      (mul_le_mul_of_nonneg_left (by linarith : _ ≤ (q : ℝ) * (2 * Real.sqrt q))
        (by positivity)).trans_eq (by field_simp [hq_pos.ne'])
  have hre_ge : -(2 * Real.sqrt q) ≤ (∑ χ ∈ nonprincipalFinset q, w χ).re := by
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm_sum_w)).1]
  have hsqrt5 : (5 : ℝ) ≤ Real.sqrt q :=
    (by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]; norm_num : (5 : ℝ) = Real.sqrt 25) ▸
      Real.sqrt_le_sqrt (by exact_mod_cast hq)
  have hq_eq : (q : ℝ) = Real.sqrt q ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg q)).symm
  rw [hsum_expand]; nlinarith

/-- At `n = 4`, the twisted Möbius convolution satisfies `twistedMoebius ψ 4 = ψ 2`. -/
theorem twistedMoebius_four {D : ℕ} (ψ : DirichletCharacter ℂ D) : twistedMoebius ψ 4 = ψ 2 := by
  rw [twistedMoebius_apply, show (4 : ℕ).divisorsAntidiagonal = {(1, 4), (2, 2), (4, 1)} by decide]
  have hμ4 : μ 4 = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun h ↦
    absurd (Nat.isUnit_iff.mp (h 2 (by decide))) (by decide)
  simp [hμ4, ArithmeticFunction.moebius_apply_prime Nat.prime_two]

private lemma im_twistedMoebius_eq_zero {D : ℕ} {ψ : DirichletCharacter ℂ D}
    (hquad : ψ.IsQuadratic) (n : ℕ) : (twistedMoebius ψ n).im = 0 := by
  rw [twistedMoebius_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hψ_im : (ψ p.2).im = 0 := by
    (rcases hquad (p.2 : ZMod D) with h | h | h) <;> simp [h]
  simp [Complex.mul_im, hψ_im]

/-- **Non-realness of `exceptionalMollifier` in $L^2$** (under standard Lean axioms):
for any squarefree fundamental discriminant `D > 1` with quadratic character `ψ` modulo `D` and
any prime `q > D ^ 40`, the imaginary part of `exceptionalMollifier ψ (D ^ 20) χ` satisfies
`(q.totient : ℝ) / 8 ≤ ∑ χ ∈ nonprincipalFinset q, (exceptionalMollifier ψ (D ^ 20) χ).im ^ 2`,
witnessing that `blaschkePhase (exceptionalMollifier ψ (D ^ 20) χ)` cannot be replaced by `1`. -/
theorem sum_nonprincipal_im_exceptionalMollifier_sq_ge {D : ℕ}
    (hfund : Int.IsFundamentalDiscr (D : ℤ)) (hsf : Squarefree D) (hD : 1 < D)
    {ψ : DirichletCharacter ℂ D} (hquad : ψ.IsQuadratic)
    {q : ℕ} [Fact q.Prime] (hq : D ^ 40 < q) :
    (q.totient : ℝ) / 8 ≤
      ∑ χ ∈ nonprincipalFinset q, (exceptionalMollifier ψ (D ^ 20) χ).im ^ 2 := by
  have hmod4 : (D : ℤ) % 4 = 1 := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hfund with ⟨h1, _⟩ | ⟨h4, _⟩
    · exact h1
    · exfalso; have h4D : 4 ∣ D := Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero h4)
      exact absurd (Nat.isUnit_iff.mp (hsf 2 (by simpa using h4D))) (by decide)
  have hD5 : 5 ≤ D := by omega
  let X : ℕ := D ^ 20
  have hX5 : 5 ≤ X := le_trans hD5 (Nat.le_self_pow (by decide : 20 ≠ 0) D)
  have h4X_lt_q : 4 * X < q := by
    have hXX : X * X = D ^ 40 := by dsimp [X]; rw [← pow_add]
    have hle : 4 * X ≤ X * X := Nat.mul_le_mul_right X (by omega)
    omega
  let c : ℕ → ℝ := fun n ↦ if ¬ D ∣ n then (twistedMoebius ψ n).re / Real.sqrt n else 0
  have him_eq (χ : DirichletCharacter ℂ q) :
      (exceptionalMollifier ψ X χ).im = ∑ n ∈ Finset.Icc 1 X, c n * (χ n).im := by
    rw [exceptionalMollifier, Finset.sum_filter, Complex.im_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [c]
    by_cases hnd : ¬ D ∣ n
    · rw [ite_eq_left hnd, ite_eq_left hnd]
      have htm : twistedMoebius ψ n = ((twistedMoebius ψ n).re : ℂ) :=
        Complex.ext rfl (by simp [im_twistedMoebius_eq_zero hquad n])
      nth_rw 1 [htm]
      rw [show (((twistedMoebius ψ n).re : ℂ) * χ n) / ((Real.sqrt n : ℝ) : ℂ) =
          (((twistedMoebius ψ n).re / Real.sqrt n : ℝ) : ℂ) * χ n by push_cast; ring,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    · rw [ite_eq_right hnd, ite_eq_right hnd, Complex.zero_im, zero_mul]
  have him_one : (exceptionalMollifier ψ X (1 : DirichletCharacter ℂ q)).im = 0 := by
    rw [him_eq]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have h1im : ((1 : DirichletCharacter ℂ q) n).im = 0 := by
      by_cases hu : IsUnit (n : ZMod q)
      · rw [MulChar.one_apply hu, Complex.one_im]
      · rw [MulChar.map_nonunit 1 hu, Complex.zero_im]
    rw [h1im, mul_zero]
  have hsum_univ : ∑ χ ∈ nonprincipalFinset q, (exceptionalMollifier ψ X χ).im ^ 2 =
      ∑ χ : DirichletCharacter ℂ q, (exceptionalMollifier ψ X χ).im ^ 2 := by
    classical
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ q ↦ (exceptionalMollifier ψ X χ).im ^ 2)
      (Finset.mem_univ (1 : DirichletCharacter ℂ q))
    rw [him_one, zero_pow two_ne_zero, zero_add, ← nonprincipalFinset_def] at hsplit
    exact hsplit
  have hu4 : IsUnit ((4 : ℕ) : ZMod q) := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 4 q).mp h0); omega
  have horth (n : ℕ) (hn : n ∈ Finset.Icc 1 X) :
      ∑ χ : DirichletCharacter ℂ q, (χ n).im * (χ (4 : ℕ)).im =
        if n = 4 then (q.totient : ℝ) / 2 else 0 := by
    have hn_mem := Finset.mem_Icc.mp hn
    have h4n_lt : 4 * n < q := (Nat.mul_le_mul_left 4 hn_mem.2).trans_lt h4X_lt_q
    have hpt (χ : DirichletCharacter ℂ q) : (χ n).im * (χ (4 : ℕ)).im =
        ((χ ((4 : ℕ) : ZMod q)⁻¹ * χ (n : ZMod q)).re -
          (χ (1 : ZMod q)⁻¹ * χ ((4 * n : ℕ) : ZMod q)).re) / 2 := by
      have h1 : χ ((4 : ℕ) : ZMod q)⁻¹ * χ (n : ZMod q) =
          starRingEnd ℂ (χ ((4 : ℕ) : ZMod q)) * χ n := by
        rw [← Complex.star_def, MulChar.star_apply', MulChar.inv_apply']
      have h2 : χ (1 : ZMod q)⁻¹ * χ ((4 * n : ℕ) : ZMod q) = χ ((4 : ℕ) : ZMod q) * χ n := by
        rw [inv_one, map_one, one_mul, Nat.cast_mul, map_mul]
      rw [h1, h2]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, ← Complex.re_sum]
    rw [sum_char_inv_mul_char_eq ℂ hu4 (n : ZMod q),
      sum_char_inv_mul_char_eq ℂ isUnit_one ((4 * n : ℕ) : ZMod q)]
    have hne1 : (1 : ZMod q) ≠ ((4 * n : ℕ) : ZMod q) := by
      rw [show (1 : ZMod q) = ((1 : ℕ) : ZMod q) by norm_num, Ne, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt (by omega : 1 < q), Nat.mod_eq_of_lt h4n_lt]; omega
    have heq4 : (((4 : ℕ) : ZMod q) = (n : ZMod q)) ↔ n = 4 := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 4 < q),
        Nat.mod_eq_of_lt (lt_of_le_of_lt (by omega : n ≤ 4 * n) h4n_lt)]
      exact eq_comm
    rw [ite_eq_right hne1, Complex.zero_re, sub_zero]
    simp only [heq4]; split_ifs <;> simp
  have hc4_sq : c 4 ^ 2 = 1 / 4 := by
    have hnd4 : ¬ D ∣ 4 := fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
    obtain ⟨u2, hu2_eq⟩ := (ZMod.isUnit_iff_coprime 2 D).mpr
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega))
    have hψ2_ne : ψ (2 : ZMod D) ≠ 0 := fun h0 ↦ by
      have h1 : ψ (u2 : ZMod D) * ψ ((u2⁻¹ : (ZMod D)ˣ) : ZMod D) = 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      rw [hu2_eq, Nat.cast_ofNat, h0, zero_mul] at h1; exact zero_ne_one h1
    have hre_sq : (twistedMoebius ψ 4).re ^ 2 = 1 := by
      rw [twistedMoebius_four]
      rcases hquad (2 : ZMod D) with h0 | h1 | hm1
      · exact False.elim (hψ2_ne h0)
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    simp only [c, ite_eq_left hnd4, div_pow, hre_sq,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (4 : ℕ))]
    norm_num
  have hmem4 : 4 ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨by decide, by omega⟩
  have hsum_sq4 : ∑ χ : DirichletCharacter ℂ q, (χ (4 : ℕ)).im ^ 2 = (q.totient : ℝ) / 2 := by
    simpa only [sq, ↓reduceIte] using horth 4 hmem4
  have hinner : ∑ χ : DirichletCharacter ℂ q,
      (exceptionalMollifier ψ X χ).im * (χ (4 : ℕ)).im = c 4 * ((q.totient : ℝ) / 2) := by
    simp_rw [him_eq, Finset.sum_mul]; rw [Finset.sum_comm]
    have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 X) :
        ∑ χ : DirichletCharacter ℂ q, c n * (χ n).im * (χ (4 : ℕ)).im =
          if n = 4 then c 4 * ((q.totient : ℝ) / 2) else 0 := by
      simp_rw [mul_assoc, ← Finset.mul_sum]; rw [horth n hn]
      split_ifs with hn4
      · subst hn4; rfl
      · exact mul_zero _
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hmem4]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun χ : DirichletCharacter ℂ q ↦ (exceptionalMollifier ψ X χ).im)
    (fun χ : DirichletCharacter ℂ q ↦ (χ (4 : ℕ)).im)
  rw [hinner, hsum_sq4, ← hsum_univ, mul_pow, hc4_sq] at hcs
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) / 2 :=
    div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (Fact.out : q.Prime).pos)) zero_lt_two
  exact (mul_le_mul_iff_of_pos_right hφ_pos).mp
    ((by ring : ((q.totient : ℝ) / 8) * ((q.totient : ℝ) / 2) =
      1 / 4 * ((q.totient : ℝ) / 2) ^ 2).trans_le hcs)

end BaseCasesAndSharpness

end PaperLib.DirichletCharacter
