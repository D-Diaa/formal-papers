/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenBernoulliBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenKummerCong
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Basic

/-!
# Odd-Character $p$-Adic $L$-Value Divisibility and Character-Sum Valuation Bounds

Textbook formalization of effective polynomial upper bounds on sums of $\ell$-adic valuations of
Kubota–Leopoldt $p$-adic $L$-values for odd Dirichlet characters, together with zero-hypothesis
ground realizations at $\ell = 11, m = 2$ and a 4-way sharpness suite, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Algebraic-Integer Norm Lower Bound & Odd-Character Sum Upper Bounds**:
   - For any finite extension $E / \mathbb{Q}$, nonzero $\beta \in E$ integral over $\mathbb{Z}$
     with $|\sigma(\beta)| \le B$ ($B \ge 1$) across all complex embeddings $\sigma$, and
     $\iota_\ell : E \toₐ[\mathbb{Q}] K$ into an ultrametric normed $\mathbb{Q}_\ell$-field $K$,
     $B^{-[E : \mathbb{Q}]} \le \|\iota_\ell(\beta)\|$ and
     $v_\ell(\iota_\ell(\beta)) \le [E : \mathbb{Q}] \log B / \log \ell$.
   - Combining this with `KlingenBernoulliBase` (unconditional odd-weight nonvanishing,
     Fourier–Stirling estimates, and integral denominator clearing) plus Dedekind's lemma
     ($|S| \le \varphi(M) \le M$) yields explicit polynomial upper bounds on
     $\sum_{\psi \in S} v_\ell(L_\ell(1 - (2m + 1), \psi_K \omega^{2m + 1}))$ in terms of
     conductor $M$, degree $[E : \mathbb{Q}]$, and weight $2m + 1$.
2. **Ground Realizations & 4-Way Sharpness Suite**:
   - Zero-hypothesis ground realizations at $\ell = 11, m = 2$ for odd quadratic characters
     ($\chi_{-3}, \chi_{-4}, \chi_{-7}, \chi_{-35}$) and odd cyclotomic characters (primitive
     quartic mod $5$ into $\mathbb{C}$ and primitive order-$10$ mod $31$ directly into
     $\mathbb{Q}_{11}$);
   - 4-way sharpness suite witnessing a trivial zero at $m = 0$ ($\chi_{-7}$), even-character
     parity vanishing ($\chi_5$), genuine positive $\ell$-adic divisibility ($\chi_{-35}$), and
     a conductor-divisible pole ($\chi_{-11}$).

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapters 4 and 5.
* T. Kubota and H.-W. Leopoldt, *Eine $p$-adische Theorie der Zetawerte. I*, J. Reine Angew.
  Math. **214/215** (1964), 328–339.
* N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, 2nd ed., GTM **58**,
  Springer, 1984, Chapter II.
-/

public section

open Filter Finset IntermediateField Topology
open scoped BigOperators Nat Polynomial Real

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

private def bdKronNeg3 (r : ℕ) : ℤ :=
  match r % 3 with | 1 => 1 | 2 => -1 | _ => 0

private def bdKron5 (r : ℕ) : ℤ :=
  match r % 5 with | 1 | 4 => 1 | 2 | 3 => -1 | _ => 0

private def bdKronNeg7 (r : ℕ) : ℤ :=
  match r % 7 with | 1 | 2 | 4 => 1 | 3 | 5 | 6 => -1 | _ => 0

private def bdKronNeg11 (r : ℕ) : ℤ :=
  match r % 11 with | 1 | 3 | 4 | 5 | 9 => 1 | 2 | 6 | 7 | 8 | 10 => -1 | _ => 0

private def bdKronNeg35 (r : ℕ) : ℤ := bdKronNeg7 r * bdKron5 r

private def bdDlog5 (a : ℕ) : ℕ :=
  match a % 5 with | 1 => 0 | 2 => 1 | 4 => 2 | 3 => 3 | _ => 0

private def bdDlog31 (a : ℕ) : ℕ :=
  match a % 31 with
  | 1 => 0 | 3 => 1 | 9 => 2 | 27 => 3 | 19 => 4 | 26 => 5 | 16 => 6 | 17 => 7 | 20 => 8
  | 29 => 9 | 25 => 10 | 13 => 11 | 8 => 12 | 24 => 13 | 10 => 14 | 30 => 15 | 28 => 16
  | 22 => 17 | 4 => 18 | 12 => 19 | 5 => 20 | 15 => 21 | 14 => 22 | 11 => 23 | 2 => 24
  | 6 => 25 | 18 => 26 | 23 => 27 | 7 => 28 | 21 => 29 | _ => 0

private lemma bd_two_pow_five_ne_one : (2 : ZMod 11) ^ 5 ≠ 1 := by decide

private lemma bd_kron_neg3_mod : ∀ r : ZMod 3, (bdKronNeg3 r.val : ZMod 3) = r ^ (3 / 2) := by
  decide

private lemma bd_kron_5_mod : ∀ r : ZMod 5, (bdKron5 r.val : ZMod 5) = r ^ (5 / 2) := by decide

private lemma bd_kron_neg7_mod : ∀ r : ZMod 7, (bdKronNeg7 r.val : ZMod 7) = r ^ (7 / 2) := by
  decide

private lemma bd_kron_neg11_mod : ∀ r : ZMod 11, (bdKronNeg11 r.val : ZMod 11) = r ^ (11 / 2) := by
  decide

private lemma bd_mod31_sum_ne_zero :
    (∑ a ∈ Finset.range 31,
      (if a = 0 then (0 : ZMod 11) else (2 : ZMod 11) ^ (bdDlog31 a % 10)) *
        ((6 * (a : ℤ) ^ 5 - 15 * 31 * (a : ℤ) ^ 4 + 10 * 31 ^ 2 * (a : ℤ) ^ 3 -
          31 ^ 4 * (a : ℤ) : ℤ) : ZMod 11)) ≠ 0 := by decide

noncomputable section

/-! ### 1. Algebraic-Integer Norm Lower Bound and Odd-Character Sum Upper Bounds -/

section NormAndOddCharSumBounds

private lemma bd_mul_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

private lemma bd_ultra_norm_sum_le {ι α : Type*} [SeminormedAddCommGroup α]
    [IsUltrametricDist α] (s : Finset ι) (f : ι → α) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma bd_norm_ratCast_eq {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [NormedField K]
    [CharZero K] [NormedAlgebra ℚ_[ℓ] K] (q : ℚ) : ‖algebraMap ℚ K q‖ = ‖(q : ℚ_[ℓ])‖ := by
  have hcomp : algebraMap ℚ K q = algebraMap ℚ_[ℓ] K (q : ℚ_[ℓ]) := by
    have h := RingHom.congr_fun
      (Subsingleton.elim (algebraMap ℚ K) ((algebraMap ℚ_[ℓ] K).comp (algebraMap ℚ ℚ_[ℓ]))) q
    simp [eq_ratCast] at h ⊢
  rw [hcomp, norm_algebraMap']

private lemma bd_norm_intCast_le_one {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [NormedField K]
    [CharZero K] [NormedAlgebra ℚ_[ℓ] K] (z : ℤ) : ‖(z : K)‖ ≤ 1 := by
  rw [show (z : K) = algebraMap ℚ K (z : ℚ) by simp, bd_norm_ratCast_eq (ℓ := ℓ), Rat.cast_intCast]
  exact Padic.norm_int_le_one z

private lemma bd_log_prime_pos {ℓ : ℕ} [Fact ℓ.Prime] : 0 < Real.log (ℓ : ℝ) :=
  Real.log_pos (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)

private lemma bd_norm_le_one_of_isIntegral {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [NormedField K]
    [CharZero K] [IsUltrametricDist K] [NormedAlgebra ℚ_[ℓ] K] {x : K} (hx : IsIntegral ℤ x) :
    ‖x‖ ≤ 1 := by
  obtain ⟨p, hp_monic, hp_eval⟩ := hx
  by_contra hgt
  have h1lt : 1 < ‖x‖ := lt_of_not_ge hgt
  have hlead : Polynomial.aeval x p = x ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, ((p.coeff i : ℤ) : K) * x ^ i := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
      hp_monic.coeff_natDegree, map_one, one_mul, add_comm]
    refine congrArg (x ^ p.natDegree + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [eq_intCast]
  rw [Polynomial.aeval_def, hp_eval] at hlead
  have hlow : ‖∑ i ∈ Finset.range p.natDegree, ((p.coeff i : ℤ) : K) * x ^ i‖ <
      ‖x ^ p.natDegree‖ := by
    rcases eq_or_ne p.natDegree 0 with hd0 | hd0
    · simp only [hd0, Finset.range_zero, Finset.sum_empty, norm_zero, pow_zero, norm_one]; norm_num
    · have hle_pred : ‖∑ i ∈ Finset.range p.natDegree, ((p.coeff i : ℤ) : K) * x ^ i‖ ≤
          ‖x‖ ^ (p.natDegree - 1) :=
        bd_ultra_norm_sum_le _ _ (by positivity) fun i hi ↦ by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_left (by positivity) (bd_norm_intCast_le_one (ℓ := ℓ) _)).trans
            (pow_le_pow_right₀ h1lt.le (by have := Finset.mem_range.mp hi; omega))
      rw [norm_pow]; exact hle_pred.trans_lt (pow_lt_pow_right₀ h1lt (by omega))
  have hsum_norm := congrArg norm hlead
  rw [norm_zero, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlow),
    max_eq_left hlow.le, norm_pow] at hsum_norm
  linarith [pow_pos (by linarith : 0 < ‖x‖) p.natDegree]

/-- **Algebraic-Integer $\ell$-Adic Norm Lower Bound**: if $E / \mathbb{Q}$ is a finite extension,
$\beta \in E \setminus \{0\}$ is integral over $\mathbb{Z}$ with $|\sigma(\beta)| \le B$ ($B \ge 1$)
for every $\sigma : E \toₐ[\mathbb{Q}] \mathbb{C}$, and $\iota_\ell : E \toₐ[\mathbb{Q}] K$ embeds
$E$ into an ultrametric normed $\mathbb{Q}_\ell$-field $K$, then
$B^{-[E : \mathbb{Q}]} \le \|\iota_\ell(\beta)\|$ and
$v_\ell(\iota_\ell(\beta)) \le [E : \mathbb{Q}] \log B / \log \ell$. -/
theorem bernDiv_integral_norm_lower_bound {ℓ : ℕ} [Fact ℓ.Prime] {E K : Type*}
    [Field E] [CharZero E] [FiniteDimensional ℚ E] [NormedField K] [CharZero K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[ℓ] K] (ι : E →ₐ[ℚ] K) {β : E} (hβ0 : β ≠ 0)
    (hβ_int : IsIntegral ℤ β) {B : ℝ} (hB1 : 1 ≤ B) (hB : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ β‖ ≤ B) :
    B ^ (-(Module.finrank ℚ E : ℤ)) ≤ ‖ι β‖ ∧
      bernDivPadicVal ℓ (ι β) ≤ (Module.finrank ℚ E : ℝ) * Real.log B / Real.log (ℓ : ℝ) := by
  set p : ℤ[X] := minpoly ℤ β
  have hp_map : minpoly ℚ β = p.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ_int
  have hβ_intQ : IsIntegral ℚ β := Algebra.IsIntegral.isIntegral β
  have hpb_norm : Algebra.norm ℚ (AdjoinSimple.gen ℚ β) =
      (-1 : ℚ) ^ p.natDegree * (p.coeff 0 : ℚ) := by
    have h1 := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hβ_intQ)
    have hmin : minpoly ℚ (AdjoinSimple.gen ℚ β) = minpoly ℚ β := by
      have h := minpoly.algHom_eq (IntermediateField.val ℚ⟮β⟯) Subtype.val_injective
        (AdjoinSimple.gen ℚ β)
      simpa using h.symm
    rw [adjoin.powerBasis_gen, adjoin.powerBasis_dim, hmin, hp_map,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective, Polynomial.coeff_map] at h1
    exact h1
  set d := Module.finrank ℚ⟮β⟯ E
  have hd_pos : 0 < d := Module.finrank_pos
  set z : ℤ := ((-1 : ℤ) ^ p.natDegree * p.coeff 0) ^ d
  have hz_eq : (z : ℚ) = Algebra.norm ℚ β := by
    rw [Algebra.norm_eq_norm_adjoin ℚ β, hpb_norm]; simp only [z]; push_cast; rfl
  have hz_ne : z ≠ 0 := fun h0 ↦
    (Algebra.norm_ne_zero_iff.mpr hβ0) (by rw [← hz_eq, h0, Int.cast_zero])
  have hι_le1 : ‖ι β‖ ≤ 1 :=
    bd_norm_le_one_of_isIntegral (ℓ := ℓ) (hβ_int.map (ι.restrictScalars ℤ))
  have haeval : Polynomial.aeval (ι β) p = 0 := by
    have hmap := congrArg (ι.restrictScalars ℤ) (minpoly.aeval ℤ β)
    rw [map_zero, ← Polynomial.aeval_algHom_apply] at hmap; exact hmap
  have hc0_le : ‖((p.coeff 0 : ℤ) : K)‖ ≤ ‖ι β‖ := by
    have hsplit : Polynomial.aeval (ι β) p = ((p.coeff 0 : ℤ) : K) +
        (ι β) * ∑ i ∈ Finset.range p.natDegree, ((p.coeff (i + 1) : ℤ) : K) * (ι β) ^ i := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ',
        pow_zero, mul_one, add_comm, Finset.mul_sum]
      refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ ↦ by
        rw [pow_succ', eq_intCast]; ring)
    rw [haeval] at hsplit
    have hc0_eq : ((p.coeff 0 : ℤ) : K) =
        -((ι β) * ∑ i ∈ Finset.range p.natDegree, ((p.coeff (i + 1) : ℤ) : K) * (ι β) ^ i) :=
      eq_neg_of_add_eq_zero_left hsplit.symm
    rw [hc0_eq, norm_neg, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _)
      (bd_ultra_norm_sum_le _ _ zero_le_one fun i _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact bd_mul_le_one (bd_norm_intCast_le_one (ℓ := ℓ) _) (by positivity)
      (pow_le_one₀ (norm_nonneg _) hι_le1)
  have hz_le_ι : ‖(z : ℚ_[ℓ])‖ ≤ ‖ι β‖ := by
    rw [show ‖(z : ℚ_[ℓ])‖ = ‖(z : K)‖ by
      rw [show (z : K) = algebraMap ℚ K (z : ℚ) by simp, bd_norm_ratCast_eq (ℓ := ℓ),
        Rat.cast_intCast]]
    simp only [z, Int.cast_pow, Int.cast_mul, Int.cast_neg, Int.cast_one, norm_pow, norm_mul,
      norm_neg, norm_one, one_pow, one_mul]
    exact (pow_le_of_le_one (norm_nonneg _) (bd_norm_intCast_le_one (ℓ := ℓ) _)
      (Nat.ne_of_gt hd_pos)).trans hc0_le
  have hz_abs_le : (z.natAbs : ℝ) ≤ B ^ Module.finrank ℚ E := by
    have hprod := Algebra.norm_eq_prod_embeddings ℚ ℂ β
    rw [← hz_eq] at hprod
    have hnorm := congrArg norm hprod
    rw [show algebraMap ℚ ℂ (z : ℚ) = (z : ℂ) by simp, Complex.norm_intCast,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, norm_prod] at hnorm
    rw [hnorm]
    have hprod_le : ∀ s : Finset (E →ₐ[ℚ] ℂ), ∏ σ ∈ s, ‖σ β‖ ≤ B ^ s.card := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact mul_le_mul (hB a) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by linarith)
    have hple := hprod_le Finset.univ
    rwa [Finset.card_univ, AlgHom.card ℚ E ℂ] at hple
  have hinv_le : ((z.natAbs : ℝ))⁻¹ ≤ ‖(z : ℚ_[ℓ])‖ := by
    have h1 : ((z.natAbs : ℝ))⁻¹ ≤ ‖(z.natAbs : ℚ_[ℓ])‖ :=
      Padic.inv_natCast_le_norm_natCast z.natAbs
    have habs : ‖(z : ℚ_[ℓ])‖ = ‖(z.natAbs : ℚ_[ℓ])‖ := by
      rcases Int.natAbs_eq z with h | h
      · conv_lhs => rw [h]; rw [Int.cast_natCast]
      · conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast, norm_neg]
    rwa [habs]
  have hlow : B ^ (-(Module.finrank ℚ E : ℤ)) ≤ ‖ι β‖ := by
    rw [zpow_neg, zpow_natCast]
    exact (inv_anti₀ (by exact_mod_cast Int.natAbs_pos.mpr hz_ne) hz_abs_le).trans
      (hinv_le.trans hz_le_ι)
  refine ⟨hlow, ?_⟩
  have hlog_le := Real.log_le_log (by positivity) hlow
  rw [Real.log_zpow, Int.cast_neg, Int.cast_natCast] at hlog_le
  rw [bernDiv_padicVal_eq, div_le_div_iff_of_pos_right bd_log_prime_pos]; linarith

private lemma bd_factorial_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (n + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) n))

private lemma bd_log_prime_gt_half {ℓ : ℕ} [Fact ℓ.Prime] : (1 / 2 : ℝ) < Real.log (ℓ : ℝ) := by
  have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).two_le
  linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]

/-- **Effective Single-Character Polynomial Upper Bound**: for any prime $\ell$, finite extension
$E / \mathbb{Q}$, ultrametric normed $\mathbb{Q}_\ell$-field $K$, $\iota : E \toₐ[\mathbb{Q}] K$,
modulus $M$ coprime to $\ell$, odd character $\psi \bmod M$ valued in $E$, and $m \ge 1$,
$L_\ell(1 - (2m + 1), \psi_K \omega^{2m + 1}) \neq 0$ has nonnegative valuation satisfying both
the Stirling-logarithmic bound and the explicit polynomial bound
$v_\ell(L_\ell(1 - (2m + 1), \psi_K \omega^{2m + 1})) \le
2 [E : \mathbb{Q}] \bigl((2m + 2) M + 2 (2m + 2)^2\bigr)$. -/
theorem bernDiv_single_odd_char_poly_bound {ℓ M m : ℕ} [Fact ℓ.Prime] [NeZero M]
    (hM : Nat.Coprime M ℓ) (hm : 1 ≤ m) {E K : Type*} [Field E] [CharZero E]
    [FiniteDimensional ℚ E] [NormedField K] [CharZero K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[ℓ] K] (ι : E →ₐ[ℚ] K) {ψ : DirichletCharacter E M} (hodd : ψ.Odd) :
    let ψK : DirichletCharacter K M := ψ.ringHomComp ι.toRingHom
    bernDivKubotaLeopoldt ψK (2 * m + 1 : ℕ) (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ])) ≠ 0 ∧
      0 ≤ bernDivPadicVal ℓ
        (bernDivKubotaLeopoldt ψK (2 * m + 1 : ℕ) (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ]))) ∧
      bernDivPadicVal ℓ
        (bernDivKubotaLeopoldt ψK (2 * m + 1 : ℕ) (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ]))) ≤
          (Module.finrank ℚ E : ℝ) *
            Real.log ((M : ℝ) ^ (2 * m + 2) * (((2 * m + 2).factorial : ℝ) ^ 2)) /
              Real.log (ℓ : ℝ) ∧
      bernDivPadicVal ℓ
        (bernDivKubotaLeopoldt ψK (2 * m + 1 : ℕ) (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ]))) ≤
          2 * (Module.finrank ℚ E : ℝ) *
            ((2 * m + 2 : ℝ) * (M : ℝ) + 2 * (2 * m + 2 : ℝ) ^ 2) := by
  set k : ℕ := 2 * m + 1
  have hk2 : 2 ≤ k := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  let ψK : DirichletCharacter K M := ψ.ringHomComp ι.toRingHom
  have hψK_ne : ψK ≠ 1 := fun h1 ↦ by
    have h := congrArg (fun f : DirichletCharacter K M ↦ f (-1)) h1
    change ι (ψ (-1)) = _ at h
    rw [hodd, map_neg, map_one, MulChar.one_apply isUnit_neg_one] at h; norm_num at h
  obtain ⟨σ₀⟩ := Fintype.card_pos_iff.mp (by rw [AlgHom.card ℚ E ℂ]; exact Module.finrank_pos :
    0 < Fintype.card (E →ₐ[ℚ] ℂ))
  have hB_ne : ψ.generalizedBernoulli k ≠ 0 :=
    bernDiv_generalizedBernoulli_odd_ne_zero σ₀ hodd (Or.inl hm)
  have hBK_ne : ψK.generalizedBernoulli k ≠ 0 := by
    have hmap : ι (ψ.generalizedBernoulli k) = ψK.generalizedBernoulli k :=
      DirichletCharacter.map_generalizedBernoulli ψ ι k
    rw [← hmap]; exact (map_ne_zero_iff ι ι.injective).mpr hB_ne
  have hexact := bernDiv_kubotaLeopoldt_exact_valuation_odd hM hm hψK_ne (a := (k : ℤ))
    (by simp [k])
  have ⟨hLne, hLnn⟩ := hexact.2.2.2 hBK_ne
  set β : E := (M : E) * ((k + 1).factorial : E) * ψ.generalizedBernoulli k
  have hβ0 : β ≠ 0 := mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hB_ne
  set B : ℝ := (M : ℝ) ^ (k + 1) * (((k + 1).factorial : ℝ) ^ 2)
  have hB1 : 1 ≤ B := by
    simpa only [one_mul] using mul_le_mul
      (one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M) : (1 : ℝ) ≤ M))
      (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos (k + 1) : (1 : ℝ) ≤ (k + 1).factorial))
      zero_le_one (by positivity)
  have hB_arch : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ β‖ ≤ B := fun σ ↦ by
    let ψC : DirichletCharacter ℂ M := ψ.ringHomComp σ.toRingHom
    have hmap : σ β = (M : ℂ) * ((k + 1).factorial : ℂ) * ψC.generalizedBernoulli k := by
      simp only [β, ψC, map_mul, map_natCast, DirichletCharacter.map_generalizedBernoulli]; rfl
    rw [hmap, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hdiv_le : (k.factorial : ℝ) * (M : ℝ) ^ k / (2 : ℝ) ^ k ≤
        ((k + 1).factorial : ℝ) * (M : ℝ) ^ k :=
      (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))
          (by positivity))
    refine (mul_le_mul_of_nonneg_left
      ((bernDiv_generalizedBernoulli_archimedean_bound hk2 ψC).trans hdiv_le)
      (by positivity)).trans ?_
    rw [show (M : ℝ) * ((k + 1).factorial : ℝ) * (((k + 1).factorial : ℝ) * (M : ℝ) ^ k) =
      ((M : ℝ) * (M : ℝ) ^ k) * (((k + 1).factorial : ℝ) ^ 2) by ring, ← pow_succ']
  have hnorm_β := bernDiv_integral_norm_lower_bound (ℓ := ℓ) ι hβ0
    (bernDiv_scaled_generalizedBernoulli_isIntegral (by omega : 1 ≤ k) ψ) hB1 hB_arch
  have hιβ_eq : ι β = ((M * (k + 1).factorial * k : ℕ) : K) *
      (ψK.generalizedBernoulli k / (k : K)) := by
    have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ι β = (M : K) * ((k + 1).factorial : K) * ψK.generalizedBernoulli k := by
      simp only [β, ψK, map_mul, map_natCast, DirichletCharacter.map_generalizedBernoulli]; rfl
    rw [h1]; push_cast; field_simp [hk0]
  have hnorm_le_quo : ‖ι β‖ ≤ ‖ψK.generalizedBernoulli k / (k : K)‖ := by
    rw [hιβ_eq, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (by
        simpa using
          bd_norm_intCast_le_one (ℓ := ℓ) (K := K) ((M * (k + 1).factorial * k : ℕ) : ℤ))
  have hlog_bound : bernDivPadicVal ℓ (bernDivKubotaLeopoldt ψK k (1 - (k : ℤ_[ℓ]))) ≤
      (Module.finrank ℚ E : ℝ) * Real.log B / Real.log (ℓ : ℝ) := by
    rw [hexact.2.2.1]
    refine (?_ : bernDivPadicVal ℓ (ψK.generalizedBernoulli k / (k : K)) ≤
      bernDivPadicVal ℓ (ι β)).trans hnorm_β.2
    rw [bernDiv_padicVal_eq, bernDiv_padicVal_eq, div_le_div_iff_of_pos_right bd_log_prime_pos]
    linarith [Real.log_le_log (norm_pos_iff.mpr ((map_ne_zero_iff ι ι.injective).mpr hβ0))
      hnorm_le_quo]
  have hlogB_poly : Real.log B ≤ (2 * m + 2 : ℝ) * (M : ℝ) + 2 * (2 * m + 2 : ℝ) ^ 2 := by
    have hkp1 : ((k + 1 : ℕ) : ℝ) = (2 * m + 2 : ℝ) := by
      exact_mod_cast (by omega : k + 1 = 2 * m + 2)
    have hlogM : Real.log (M : ℝ) ≤ (M : ℝ) :=
      (Real.log_le_sub_one_of_pos hM_pos).trans (by linarith)
    have hlogF : Real.log ((k + 1).factorial : ℝ) ≤ (2 * m + 2 : ℝ) ^ 2 := by
      calc Real.log ((k + 1).factorial : ℝ)
          ≤ Real.log (((k + 1 : ℕ) : ℝ) ^ (k + 1)) :=
            Real.log_le_log hfac_pos (by exact_mod_cast bd_factorial_le_pow (k + 1))
        _ = ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pow _ _
        _ ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) (by positivity)
        _ = (2 * m + 2 : ℝ) ^ 2 := by rw [hkp1, sq]
    have hB_log : Real.log B = (2 * m + 2 : ℝ) * Real.log (M : ℝ) +
        2 * Real.log ((k + 1).factorial : ℝ) := by
      simp only [B]
      rw [Real.log_mul (pow_pos hM_pos _).ne' (pow_pos hfac_pos _).ne', Real.log_pow, Real.log_pow,
        hkp1]; ring
    rw [hB_log]; nlinarith [show (0 : ℝ) ≤ (2 * m + 2 : ℝ) by positivity]
  have hpoly_bound : bernDivPadicVal ℓ (bernDivKubotaLeopoldt ψK k (1 - (k : ℤ_[ℓ]))) ≤
      2 * (Module.finrank ℚ E : ℝ) * ((2 * m + 2 : ℝ) * (M : ℝ) + 2 * (2 * m + 2 : ℝ) ^ 2) := by
    refine hlog_bound.trans ?_; rw [div_le_iff₀ bd_log_prime_pos]
    have h1 := mul_le_mul_of_nonneg_left hlogB_poly (Nat.cast_nonneg (Module.finrank ℚ E))
    have hnn := mul_nonneg (Nat.cast_nonneg (Module.finrank ℚ E)) (Real.log_nonneg hB1)
    nlinarith [bd_log_prime_gt_half (ℓ := ℓ)]
  have hB_eq : B = (M : ℝ) ^ (2 * m + 2) * (((2 * m + 2).factorial : ℝ) ^ 2) := by
    simp only [B, k, show 2 * m + 1 + 1 = 2 * m + 2 by omega]
  rw [hB_eq] at hlog_bound
  exact ⟨hLne, hLnn, hlog_bound, hpoly_bound⟩

/-- **Character-Count Bound via Dedekind's Lemma**: any finite set of Dirichlet characters mod $M$
valued in a field $E$ has cardinality at most $\varphi(M) \le M$. -/
theorem bernDiv_card_dirichletChar_le_totient {M : ℕ} [NeZero M] {E : Type*} [Field E]
    (S : Finset (DirichletCharacter E M)) : S.card ≤ Nat.totient M ∧ S.card ≤ M := by
  let emb : S → ((ZMod M)ˣ →* E) := fun ψ ↦ (Units.coeHom E).comp (MulChar.equivToUnitHom ψ.1)
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    Subtype.ext (MulChar.equivToUnitHom.injective (MonoidHom.ext fun u ↦
      Units.ext (congrArg (fun f : (ZMod M)ˣ →* E ↦ f u) hab)))
  have hcard : Fintype.card S ≤ Module.finrank E ((ZMod M)ˣ → E) :=
    ((linearIndependent_monoidHom (ZMod M)ˣ E).comp emb hemb_inj).fintype_card_le_finrank
  rw [Fintype.card_coe, Module.finrank_pi, ZMod.card_units_eq_totient] at hcard
  exact ⟨hcard, hcard.trans (Nat.totient_le M)⟩

/-- **Modulus Polynomial Upper Bound on Odd-Character $p$-Adic $L$-Value Sums**:
for any prime $\ell$, finite extension $E / \mathbb{Q}$, ultrametric normed $\mathbb{Q}_\ell$-field
$K$, $\iota : E \toₐ[\mathbb{Q}] K$, modulus $M$ coprime to $\ell$, weight $2m + 1$ ($m \ge 1$),
and ANY finite set $S$ of odd Dirichlet characters mod $M$ valued in $E$:
1. Every summand $L_\ell(1 - (2m + 1), \psi_K \omega^{2m + 1})$ is nonzero with nonnegative
   $\ell$-adic valuation;
2. $\sum_{\psi \in S} v_\ell(L_\ell(1 - (2m + 1), \psi_K \omega^{2m + 1})) \le
   2 |S| \, [E : \mathbb{Q}] \bigl((2m + 2) M + 2 (2m + 2)^2\bigr) \le
   2 M \, [E : \mathbb{Q}] \bigl((2m + 2) M + 2 (2m + 2)^2\bigr)$. -/
theorem bernDiv_oddChar_sum_poly_bound {ℓ M m : ℕ} [Fact ℓ.Prime] [NeZero M]
    (hM : Nat.Coprime M ℓ) (hm : 1 ≤ m) {E K : Type*} [Field E] [CharZero E]
    [FiniteDimensional ℚ E] [NormedField K] [CharZero K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[ℓ] K] (ι : E →ₐ[ℚ] K) (S : Finset (DirichletCharacter E M))
    (hS : ∀ ψ ∈ S, ψ.Odd) :
    (∀ ψ ∈ S,
      bernDivKubotaLeopoldt (ψ.ringHomComp ι.toRingHom : DirichletCharacter K M) (2 * m + 1 : ℕ)
          (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ])) ≠ 0 ∧
        0 ≤ bernDivPadicVal ℓ
          (bernDivKubotaLeopoldt (ψ.ringHomComp ι.toRingHom : DirichletCharacter K M)
            (2 * m + 1 : ℕ) (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ])))) ∧
      (∑ ψ ∈ S, bernDivPadicVal ℓ
        (bernDivKubotaLeopoldt (ψ.ringHomComp ι.toRingHom : DirichletCharacter K M) (2 * m + 1 : ℕ)
          (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ])))) ≤
        2 * (S.card : ℝ) * (Module.finrank ℚ E : ℝ) *
          ((2 * m + 2 : ℝ) * (M : ℝ) + 2 * (2 * m + 2 : ℝ) ^ 2) ∧
      (∑ ψ ∈ S, bernDivPadicVal ℓ
        (bernDivKubotaLeopoldt (ψ.ringHomComp ι.toRingHom : DirichletCharacter K M) (2 * m + 1 : ℕ)
          (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ])))) ≤
        2 * (M : ℝ) * (Module.finrank ℚ E : ℝ) *
          ((2 * m + 2 : ℝ) * (M : ℝ) + 2 * (2 * m + 2 : ℝ) ^ 2) := by
  have hsingle : ∀ ψ ∈ S, _ := fun ψ hψ ↦ bernDiv_single_odd_char_poly_bound hM hm ι (hS ψ hψ)
  have hsum_card : (∑ ψ ∈ S, bernDivPadicVal ℓ
      (bernDivKubotaLeopoldt (ψ.ringHomComp ι.toRingHom : DirichletCharacter K M) (2 * m + 1 : ℕ)
        (1 - ((2 * m + 1 : ℕ) : ℤ_[ℓ])))) ≤
      2 * (S.card : ℝ) * (Module.finrank ℚ E : ℝ) *
        ((2 * m + 2 : ℝ) * (M : ℝ) + 2 * (2 * m + 2 : ℝ) ^ 2) := by
    refine (Finset.sum_le_sum fun ψ hψ ↦ (hsingle ψ hψ).2.2.2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring_nf; rfl
  refine ⟨fun ψ hψ ↦ ⟨(hsingle ψ hψ).1, (hsingle ψ hψ).2.1⟩, hsum_card, hsum_card.trans ?_⟩
  have hSM : (S.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast (bernDiv_card_dirichletChar_le_totient S).2
  have hpoly_nn : 0 ≤ 2 * (Module.finrank ℚ E : ℝ) *
      ((2 * m + 2 : ℝ) * (M : ℝ) + 2 * (2 * m + 2 : ℝ) ^ 2) := by positivity
  nlinarith

end NormAndOddCharSumBounds

/-! ### 2. Zero-Hypothesis Ground Realizations ($\ell = 11, m = 2$) and 4-Way Sharpness Suite -/

section GroundAndSharpness

private lemma bd_zmod_sum_eq_range {N : ℕ} [NeZero N] {R : Type*} [AddCommMonoid R]
    (f : ZMod N → R) : ∑ a : ZMod N, f a = ∑ r ∈ Finset.range N, f (r : ZMod N) :=
  Finset.sum_bij (fun a _ ↦ a.val) (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a))
    (fun _ _ _ _ h ↦ ZMod.val_injective _ h)
    (fun r hr ↦ ⟨(r : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)⟩)
    (fun a _ ↦ by rw [ZMod.natCast_zmod_val])

private lemma bd_bernoulli5_eval (x : ℚ) :
    (Polynomial.bernoulli 5).eval x =
      x ^ 5 - 5 / 2 * x ^ 4 + 5 / 3 * x ^ 3 - 1 / 6 * x := by
  have h4 : _root_.bernoulli 4 = -1 / 30 := by
    have hs := _root_.sum_bernoulli 5
    simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two,
      _root_.bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide)] at hs
    norm_num [Nat.choose] at hs; linarith
  rw [Polynomial.bernoulli_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.eval_add, Polynomial.eval_monomial]
  norm_num [_root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two, h4,
    _root_.bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide),
    _root_.bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide), Nat.choose]; ring

private lemma bd_jacobiSym_prime_eq {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (f : ℕ → ℤ)
    (hvals : ∀ r : ℕ, f r = -1 ∨ f r = 0 ∨ f r = 1)
    (hmod : ∀ r : ZMod p, (f r.val : ZMod p) = r ^ (p / 2))
    (hper : ∀ r : ℕ, f (r % p) = f r) (r : ℕ) : jacobiSym (r : ℤ) p = f r := by
  have hne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hneg_ne1 : (-1 : ZMod p) ≠ 1 := fun h ↦ by
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_ofNat, show (2 : ZMod p) = 1 + 1 by ring]; linear_combination -h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by decide) hd; omega
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have hL := legendreSym.eq_pow p (r : ℤ)
  have hfr : (f r : ZMod p) = (r : ZMod p) ^ (p / 2) := by
    rw [← hper r]
    have hlt : r % p < p := Nat.mod_lt r (Fact.out : p.Prime).pos
    have hm := hmod ((r % p : ℕ) : ZMod p)
    rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_mod] at hm; exact hm
  have hsame : ((legendreSym p (r : ℤ) : ℤ) : ZMod p) = (f r : ZMod p) := by
    rw [hL, hfr]; simp
  have htri : legendreSym p (r : ℤ) = 0 ∨ legendreSym p (r : ℤ) = 1 ∨
      legendreSym p (r : ℤ) = -1 := by
    by_cases hz : ((r : ℤ) : ZMod p) = 0
    · left; exact (legendreSym.eq_zero_iff p (r : ℤ)).mpr hz
    · right; exact legendreSym.eq_one_or_neg_one p hz
  rcases htri with h | h | h <;>
    rcases hvals r with hf | hf | hf <;> rw [h, hf] at hsame ⊢
  all_goals
    push_cast at hsame
    first
    | exact absurd hsame hne0.symm
    | exact absurd hsame hne0
    | exact absurd hsame (neg_ne_zero.mpr hne0)
    | exact absurd hsame (neg_ne_zero.mpr hne0).symm
    | exact absurd hsame hneg_ne1
    | exact absurd hsame hneg_ne1.symm

private lemma bd_kron_neg3 (r : ℕ) : TauCeti.kroneckerSym (-3) r = bdKronNeg3 r := by
  have _ : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [TauCeti.kroneckerSym_eq_jacobiSym_natAbs (by decide : (-3 : ℤ) ≡ 1 [ZMOD 4])]
  exact bd_jacobiSym_prime_eq (p := 3) (by decide) bdKronNeg3
    (fun k ↦ by dsimp [bdKronNeg3]; rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with
      h | h | h <;> rw [h] <;> decide) bd_kron_neg3_mod (fun k ↦ by simp [bdKronNeg3]) r

private lemma bd_kron_5 (r : ℕ) : TauCeti.kroneckerSym 5 r = bdKron5 r := by
  have _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [TauCeti.kroneckerSym_eq_jacobiSym_natAbs (by decide : (5 : ℤ) ≡ 1 [ZMOD 4])]
  exact bd_jacobiSym_prime_eq (p := 5) (by decide) bdKron5
    (fun k ↦ by dsimp [bdKron5]; rcases (by omega : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨
      k % 5 = 3 ∨ k % 5 = 4) with h | h | h | h | h <;> rw [h] <;> decide)
    bd_kron_5_mod (fun k ↦ by simp [bdKron5]) r

private lemma bd_kron_neg7 (r : ℕ) : TauCeti.kroneckerSym (-7) r = bdKronNeg7 r := by
  have _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [TauCeti.kroneckerSym_eq_jacobiSym_natAbs (by decide : (-7 : ℤ) ≡ 1 [ZMOD 4])]
  exact bd_jacobiSym_prime_eq (p := 7) (by decide) bdKronNeg7
    (fun k ↦ by dsimp [bdKronNeg7]; rcases (by omega : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨
      k % 7 = 3 ∨ k % 7 = 4 ∨ k % 7 = 5 ∨ k % 7 = 6) with
      h | h | h | h | h | h | h <;> rw [h] <;> decide)
    bd_kron_neg7_mod (fun k ↦ by simp [bdKronNeg7]) r

private lemma bd_kron_neg11 (r : ℕ) : TauCeti.kroneckerSym (-11) r = bdKronNeg11 r := by
  have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [TauCeti.kroneckerSym_eq_jacobiSym_natAbs (by decide : (-11 : ℤ) ≡ 1 [ZMOD 4])]
  exact bd_jacobiSym_prime_eq (p := 11) (by decide) bdKronNeg11
    (fun k ↦ by dsimp [bdKronNeg11]; rcases (by omega : k % 11 = 0 ∨ k % 11 = 1 ∨ k % 11 = 2 ∨
      k % 11 = 3 ∨ k % 11 = 4 ∨ k % 11 = 5 ∨ k % 11 = 6 ∨ k % 11 = 7 ∨ k % 11 = 8 ∨
      k % 11 = 9 ∨ k % 11 = 10) with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      decide)
    bd_kron_neg11_mod (fun k ↦ by simp [bdKronNeg11]) r

private lemma bd_kron_neg35 (r : ℕ) : TauCeti.kroneckerSym (-35) r = bdKronNeg35 r := by
  let _ : NeZero (-7 : ℤ).natAbs := ⟨by decide⟩
  rw [TauCeti.kroneckerSym_eq_jacobiSym_natAbs (by decide : (-35 : ℤ) ≡ 1 [ZMOD 4]),
    show (-35 : ℤ).natAbs = (-7 : ℤ).natAbs * (5 : ℤ).natAbs by decide, jacobiSym.mul_right,
    bdKronNeg35, ← TauCeti.kroneckerSym_eq_jacobiSym_natAbs (by decide : (-7 : ℤ) ≡ 1 [ZMOD 4]),
    ← TauCeti.kroneckerSym_eq_jacobiSym_natAbs (by decide : (5 : ℤ) ≡ 1 [ZMOD 4]),
    bd_kron_neg7, bd_kron_5]

private lemma bd_kronecker_B5_div5_of_intSum {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) (hD0 : D ≠ 0)
    [NeZero D.natAbs] (f : ℕ → ℤ) (hf : ∀ r < D.natAbs, TauCeti.kroneckerSym D r = f r)
    {num den : ℤ} (hden : (den : ℚ) ≠ 0)
    (hint : den * (∑ r ∈ Finset.range D.natAbs, f r *
      (6 * (r : ℤ) ^ 5 - 15 * (D.natAbs : ℤ) * (r : ℤ) ^ 4 +
        10 * (D.natAbs : ℤ) ^ 2 * (r : ℤ) ^ 3 - (D.natAbs : ℤ) ^ 4 * (r : ℤ))) =
      num * (30 * (D.natAbs : ℤ))) :
    ∀ {R : Type*} [Field R] [CharZero R],
      (TauCeti.kroneckerChar R D hD hD0).generalizedBernoulli 5 / 5 = ((num / den : ℚ) : R) := by
  intro R _ _
  have hM0 : (D.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D.natAbs)
  have hQ : ((D.natAbs : ℚ) ^ 4 * ∑ r ∈ Finset.range D.natAbs, (f r : ℚ) *
      (Polynomial.bernoulli 5).eval ((r : ℚ) / (D.natAbs : ℚ))) / 5 = (num : ℚ) / (den : ℚ) := by
    have hintQ : (den : ℚ) * (∑ r ∈ Finset.range D.natAbs, (f r : ℚ) *
        (6 * (r : ℚ) ^ 5 - 15 * (D.natAbs : ℚ) * (r : ℚ) ^ 4 +
          10 * (D.natAbs : ℚ) ^ 2 * (r : ℚ) ^ 3 - (D.natAbs : ℚ) ^ 4 * (r : ℚ))) =
        (num : ℚ) * (30 * (D.natAbs : ℚ)) := by
      have h := congrArg (Int.cast (R := ℚ)) hint
      simp only [Int.cast_mul, Int.cast_sum, Int.cast_sub, Int.cast_add, Int.cast_pow,
        Int.cast_natCast, Int.cast_ofNat] at h; exact h
    have hsum_eq : (D.natAbs : ℚ) ^ 4 * ∑ r ∈ Finset.range D.natAbs,
          (f r : ℚ) * (Polynomial.bernoulli 5).eval ((r : ℚ) / (D.natAbs : ℚ)) =
        (∑ r ∈ Finset.range D.natAbs, (f r : ℚ) *
          (6 * (r : ℚ) ^ 5 - 15 * (D.natAbs : ℚ) * (r : ℚ) ^ 4 +
            10 * (D.natAbs : ℚ) ^ 2 * (r : ℚ) ^ 3 - (D.natAbs : ℚ) ^ 4 * (r : ℚ))) /
          (6 * (D.natAbs : ℚ)) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [bd_bernoulli5_eval]; field_simp [hM0]; ring
    rw [hsum_eq, div_div, div_eq_div_iff (by positivity) hden]; linarith
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by decide),
    bd_zmod_sum_eq_range, ← hQ]
  have hcast : ∀ r ∈ Finset.range D.natAbs,
      TauCeti.kroneckerChar R D hD hD0 (r : ZMod D.natAbs) *
        algebraMap ℚ R ((Polynomial.bernoulli 5).eval (((r : ZMod D.natAbs).val : ℚ) / D.natAbs)) =
      algebraMap ℚ R ((f r : ℚ) *
        (Polynomial.bernoulli 5).eval ((r : ℚ) / (D.natAbs : ℚ))) := fun r hr ↦ by
    rw [TauCeti.kroneckerChar_natCast (R := R) (D := D) hD hD0 r, hf r (Finset.mem_range.mp hr),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hr), map_mul (algebraMap ℚ R),
      map_intCast (algebraMap ℚ R)]
  rw [Finset.sum_congr rfl hcast, ← map_sum (algebraMap ℚ R)]
  simp only [eq_ratCast]; push_cast; rfl

private lemma bd_kronecker_ne_one_of_neg {ℓ : ℕ} [Fact ℓ.Prime] {D : ℤ}
    (hD : D % 4 = 0 ∨ D % 4 = 1) (hD0 : D ≠ 0) (hneg : D < 0) :
    TauCeti.kroneckerChar ℚ_[ℓ] D hD hD0 ≠ 1 := fun h1 ↦ by
  have h := congrArg (fun f : DirichletCharacter ℚ_[ℓ] D.natAbs ↦ f (-1)) h1
  rw [TauCeti.kroneckerChar_neg_one (R := ℚ_[ℓ]) hD hD0, Int.sign_eq_neg_one_of_neg hneg,
    MulChar.one_apply isUnit_neg_one] at h; norm_num at h

private lemma bd_val_neg_div {ℓ : ℕ} [Fact ℓ.Prime] (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    bernDivPadicVal ℓ (((-(a : ℚ) / (b : ℚ) : ℚ) : ℚ_[ℓ])) =
      ((multiplicity ℓ a : ℤ) - (multiplicity ℓ b : ℤ) : ℝ) := by
  have hq : (-(a : ℚ) / (b : ℚ)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr ha)) (Nat.cast_ne_zero.mpr hb)
  rw [bernDiv_padicVal_ratCast hq, padicValRat.div (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr ha))
    (Nat.cast_ne_zero.mpr hb), padicValRat.neg, padicValRat.of_nat, padicValRat.of_nat]
  push_cast; rfl

/-- **Zero-Hypothesis Ground Realization ($\ell = 11, m = 2$, Odd Quadratic Characters)**:
exact values of $B_{5, \psi} / 5$ and $v_{11}(L_{11}(-4, \psi \omega^5))$ for $\chi_{-3}$,
$\chi_{-4}$, $\chi_{-7}$, and $\chi_{-35}$. -/
theorem bernDiv_ground_ell11_m2_quadratic :
    have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let _ : NeZero (-3 : ℤ).natAbs := ⟨by decide⟩
    let _ : NeZero (-4 : ℤ).natAbs := ⟨by decide⟩
    let _ : NeZero (-7 : ℤ).natAbs := ⟨by decide⟩
    let _ : NeZero (-35 : ℤ).natAbs := ⟨by decide⟩
    let χ3 := TauCeti.kroneckerChar ℚ_[11] (-3) (by decide) (by decide)
    let χ4 := TauCeti.kroneckerChar ℚ_[11] (-4) (by decide) (by decide)
    let χ7 := TauCeti.kroneckerChar ℚ_[11] (-7) (by decide) (by decide)
    let χ35 := TauCeti.kroneckerChar ℚ_[11] (-35) (by decide) (by decide)
    χ3.generalizedBernoulli 5 / 5 = (-2 / 3 : ℚ_[11]) ∧
      χ4.generalizedBernoulli 5 / 5 = (-5 / 2 : ℚ_[11]) ∧
      χ7.generalizedBernoulli 5 / 5 = (-32 : ℚ_[11]) ∧
      χ35.generalizedBernoulli 5 / 5 = (-42372 : ℚ_[11]) ∧
      bernDivPadicVal 11 (bernDivKubotaLeopoldt χ3 5 (1 - (5 : ℤ_[11]))) = 0 ∧
      bernDivPadicVal 11 (bernDivKubotaLeopoldt χ4 5 (1 - (5 : ℤ_[11]))) = 0 ∧
      bernDivPadicVal 11 (bernDivKubotaLeopoldt χ7 5 (1 - (5 : ℤ_[11]))) = 0 ∧
      bernDivPadicVal 11 (bernDivKubotaLeopoldt χ35 5 (1 - (5 : ℤ_[11]))) = 1 := by
  have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let _ : NeZero (-3 : ℤ).natAbs := ⟨by decide⟩
  let _ : NeZero (-4 : ℤ).natAbs := ⟨by decide⟩
  let _ : NeZero (-7 : ℤ).natAbs := ⟨by decide⟩
  let _ : NeZero (-35 : ℤ).natAbs := ⟨by decide⟩
  let χ3 := TauCeti.kroneckerChar ℚ_[11] (-3) (by decide) (by decide)
  let χ4 := TauCeti.kroneckerChar ℚ_[11] (-4) (by decide) (by decide)
  let χ7 := TauCeti.kroneckerChar ℚ_[11] (-7) (by decide) (by decide)
  let χ35 := TauCeti.kroneckerChar ℚ_[11] (-35) (by decide) (by decide)
  have hB3 : χ3.generalizedBernoulli 5 / 5 = ((-2 / 3 : ℚ) : ℚ_[11]) :=
    bd_kronecker_B5_div5_of_intSum (D := -3) (by decide) (by decide) bdKronNeg3
      (fun r _ ↦ bd_kron_neg3 r) (num := -2) (den := 3) (by norm_num) (by decide)
  have hB4 : χ4.generalizedBernoulli 5 / 5 = ((-5 / 2 : ℚ) : ℚ_[11]) := by
    rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ4 (by decide),
      bd_zmod_sum_eq_range, show Finset.range (-4 : ℤ).natAbs = Finset.range 4 by rfl]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h4_2 : χ4 ((2 : ℕ) : ZMod (-4 : ℤ).natAbs) = 0 := by
      rw [TauCeti.kroneckerChar_natCast (R := ℚ_[11]) (D := -4) (by decide) (by decide) 2,
        Nat.cast_ofNat, TauCeti.kroneckerSym_two_right,
        show ZMod.χ₈ ((-4 : ℤ) : ZMod 8) = 0 by decide]; norm_num
    have h4_3 : χ4 ((3 : ℕ) : ZMod (-4 : ℤ).natAbs) = -1 := by
      rw [show ((3 : ℕ) : ZMod (-4 : ℤ).natAbs) = -1 by decide,
        TauCeti.kroneckerChar_neg_one (R := ℚ_[11]) (by decide) (by decide)]; norm_num
    rw [Nat.cast_zero, Nat.cast_one, χ4.map_zero' (by decide), map_one χ4, h4_2, h4_3,
      show (1 : ZMod (-4 : ℤ).natAbs).val = 1 by decide,
      show ((3 : ℕ) : ZMod (-4 : ℤ).natAbs).val = 3 by decide,
      zero_mul, zero_add, zero_mul, add_zero, bd_bernoulli5_eval, bd_bernoulli5_eval,
      eq_ratCast, eq_ratCast]; push_cast; norm_num
  have hB7 : χ7.generalizedBernoulli 5 / 5 = ((-32 / 1 : ℚ) : ℚ_[11]) :=
    bd_kronecker_B5_div5_of_intSum (D := -7) (by decide) (by decide) bdKronNeg7
      (fun r _ ↦ bd_kron_neg7 r) (num := -32) (den := 1) (by norm_num) (by decide)
  have hB35 : χ35.generalizedBernoulli 5 / 5 = ((-42372 / 1 : ℚ) : ℚ_[11]) :=
    bd_kronecker_B5_div5_of_intSum (D := -35) (by decide) (by decide) bdKronNeg35
      (fun r _ ↦ bd_kron_neg35 r) (num := -42372) (den := 1) (by norm_num) (by decide)
  have hval_step : ∀ {M : ℕ} [NeZero M] (hM : Nat.Coprime M 11) {ψ : DirichletCharacter ℚ_[11] M}
      (hψ : ψ ≠ 1) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0),
      ψ.generalizedBernoulli 5 / 5 = ((-(a : ℚ) / (b : ℚ) : ℚ) : ℚ_[11]) →
      bernDivPadicVal 11 (bernDivKubotaLeopoldt ψ 5 (1 - (5 : ℤ_[11]))) =
        ((multiplicity 11 a : ℤ) - (multiplicity 11 b : ℤ) : ℝ) := by
    intro M _ hM ψ hψ a b ha hb hB
    have h := (bernDiv_kubotaLeopoldt_exact_valuation_odd (ℓ := 11) (m := 2) (hM := hM)
      (hm := by decide) (hψ := hψ) (a := 5) (by decide)).2.2.1
    rw [show ((2 * 2 + 1 : ℕ) : ℤ_[11]) = 5 by norm_num, show (2 * 2 + 1 : ℕ) = 5 by decide,
      show ((5 : ℕ) : ℚ_[11]) = 5 by norm_num, hB] at h
    rw [h, bd_val_neg_div (ℓ := 11) a b ha hb]
  refine ⟨by simpa using hB3, by simpa using hB4, by simpa using hB7, by simpa using hB35,
    ?_, ?_, ?_, ?_⟩
  · rw [hval_step (by decide) (bd_kronecker_ne_one_of_neg (D := -3) (by decide) (by decide)
      (by decide)) (a := 2) (b := 3) (by decide) (by decide) (by simpa using hB3),
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 2),
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 3)]; norm_num
  · rw [hval_step (by decide) (bd_kronecker_ne_one_of_neg (D := -4) (by decide) (by decide)
      (by decide)) (a := 5) (b := 2) (by decide) (by decide) (by simpa using hB4),
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 5),
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 2)]; norm_num
  · rw [hval_step (by decide) (bd_kronecker_ne_one_of_neg (D := -7) (by decide) (by decide)
      (by decide)) (a := 32) (b := 1) (by decide) (by decide) (by simpa using hB7),
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 32),
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 1)]; norm_num
  · rw [hval_step (by decide) (bd_kronecker_ne_one_of_neg (D := -35) (by decide) (by decide)
      (by decide)) (a := 42372) (b := 1) (by decide) (by decide) (by simpa using hB35),
      multiplicity_eq_of_dvd_of_not_dvd (k := 1) (by decide) (by decide),
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 1)]; norm_num

/-- **Zero-Hypothesis Ground Realization ($\ell = 11, m = 2$, Cyclotomic Odd Characters)**:
1. For the primitive quartic odd cyclotomic character $\chi_4 \bmod 5$ ($\chi_4(2) = i$) into
   $\mathbb{C}$, $B_{5, \chi_4} / 5 = -\frac{148}{25} - \frac{86}{25} i \neq 0$ and
   $\|B_{5, \chi_4}\| \le 5! \, 5^5 / 2^5$;
2. For the primitive order-$10$ odd cyclotomic character $\chi_{10} \bmod 31$ valued directly in
   $\mathbb{Q}_{11}$ via $\chi_{10}(3) = \omega_{11}(2)$, the $11$-adic $L$-value is an $11$-adic
   unit: $\|L_{11}(-4, \chi_{10} \omega^5)\|_{11} = 1$ and
   $v_{11}(L_{11}(-4, \chi_{10} \omega^5)) = 0$. -/
theorem bernDiv_ground_ell11_m2_cyclotomic :
    have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    (∃ χ4 : DirichletCharacter ℂ 5, χ4.Odd ∧ χ4 2 = Complex.I ∧
      χ4.generalizedBernoulli 5 / 5 = (-148 / 25 : ℂ) + (-86 / 25 : ℂ) * Complex.I ∧
      χ4.generalizedBernoulli 5 ≠ 0 ∧
      ‖χ4.generalizedBernoulli 5‖ ≤ ((5 : ℕ).factorial : ℝ) * (5 : ℝ) ^ 5 / (2 : ℝ) ^ 5) ∧
    (∃ χ10 : DirichletCharacter ℚ_[11] 31, χ10.Odd ∧
      ‖bernDivKubotaLeopoldt χ10 5 (1 - (5 : ℤ_[11]))‖ = 1 ∧
      bernDivPadicVal 11 (bernDivKubotaLeopoldt χ10 5 (1 - (5 : ℤ_[11]))) = 0) := by
  have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  constructor
  · have h5mul : ∀ u v : (ZMod 5)ˣ,
        bdDlog5 ((u * v : (ZMod 5)ˣ) : ZMod 5).val =
          (bdDlog5 (u : ZMod 5).val + bdDlog5 (v : ZMod 5).val) % 4 := by decide
    let iU : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    have hiU4 : iU ^ 4 = 1 := by
      apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
      change Complex.I ^ 4 = 1; rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]; norm_num
    let f4 : (ZMod 5)ˣ →* ℂˣ :=
      { toFun := fun u ↦ iU ^ bdDlog5 (u : ZMod 5).val
        map_one' := by rw [show bdDlog5 ((1 : (ZMod 5)ˣ) : ZMod 5).val = 0 by decide, pow_zero]
        map_mul' := fun u v ↦ by
          rw [h5mul, ← pow_add]
          conv_rhs => rw [← Nat.div_add_mod (bdDlog5 (u : ZMod 5).val + bdDlog5 (v : ZMod 5).val) 4,
            pow_add, pow_mul, hiU4, one_pow, one_mul] }
    let χ4 : DirichletCharacter ℂ 5 := MulChar.ofUnitHom f4
    have hval4 : ∀ (a : ZMod 5), IsUnit a → χ4 a = Complex.I ^ bdDlog5 a.val := fun a hu ↦ by
      obtain ⟨u, rfl⟩ := hu; rw [MulChar.ofUnitHom_coe]
      change ((iU ^ bdDlog5 (u : ZMod 5).val : ℂˣ) : ℂ) = _; rw [Units.val_pow_eq_pow_val]; rfl
    have h2 : χ4 2 = Complex.I := by
      rw [hval4 2 (isUnit_iff_exists_inv.mpr ⟨3, by decide⟩),
        show bdDlog5 (2 : ZMod 5).val = 1 by decide, pow_one]
    have h4 : χ4 4 = -1 := by
      rw [hval4 4 (isUnit_iff_exists_inv.mpr ⟨4, by decide⟩),
        show bdDlog5 (4 : ZMod 5).val = 2 by decide, Complex.I_sq]
    have h3 : χ4 3 = -Complex.I := by
      rw [show (3 : ZMod 5) = 2 * 4 by decide, map_mul, h2, h4]; ring
    have hodd4 : χ4.Odd := by
      rw [DirichletCharacter.Odd, show (-1 : ZMod 5) = 4 by decide]; exact h4
    have hB5 : χ4.generalizedBernoulli 5 / 5 = (-148 / 25 : ℂ) + (-86 / 25 : ℂ) * Complex.I := by
      rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ4 (by decide),
        bd_zmod_sum_eq_range]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [Nat.cast_zero, Nat.cast_one, χ4.map_zero' (by decide), map_one χ4,
        show ((2 : ℕ) : ZMod 5) = 2 by rfl, h2, show ((3 : ℕ) : ZMod 5) = 3 by rfl, h3,
        show ((4 : ℕ) : ZMod 5) = 4 by rfl, h4, show (1 : ZMod 5).val = 1 by decide,
        show (2 : ZMod 5).val = 2 by decide, show (3 : ZMod 5).val = 3 by decide,
        show (4 : ZMod 5).val = 4 by decide, zero_mul, zero_add, bd_bernoulli5_eval,
        bd_bernoulli5_eval, bd_bernoulli5_eval, bd_bernoulli5_eval]
      simp only [eq_ratCast]; push_cast; ring
    exact ⟨χ4, hodd4, h2, hB5, fun h0 ↦ by
      rw [h0, zero_div] at hB5; have := congrArg Complex.re hB5; norm_num at this,
      bernDiv_generalizedBernoulli_archimedean_bound (by decide) χ4⟩
  · have hdlog_mul : ∀ u v : (ZMod 31)ˣ,
        bdDlog31 ((u * v : (ZMod 31)ˣ) : ZMod 31).val % 10 =
          (bdDlog31 (u : ZMod 31).val % 10 + bdDlog31 (v : ZMod 31).val % 10) % 10 := by decide
    set ζ : ℤ_[11]ˣ := bernDivTeichmuller 11 (bernDivUnitOfNotDvd (ℓ := 11) (a := 2) (by decide))
    have hζ10 : ζ ^ 10 = 1 := bernDiv_teichmuller_pow_pred _
    have hζ_mod : PadicInt.toZMod ((ζ : ℤ_[11]ˣ) : ℤ_[11]) = (2 : ZMod 11) := by
      have h := TauCeti.toZMod_padicIntUnitsEquivProd_apply_fst (p := 11)
        (bernDivUnitOfNotDvd (ℓ := 11) (a := 2) (by decide))
      rw [bernDiv_unitOfNotDvd_val, map_natCast] at h; exact h
    have hζ5 : ((ζ : ℤ_[11]ˣ) : ℤ_[11]) ^ 5 = -1 := by
      have hsq : (((ζ : ℤ_[11]ˣ) : ℤ_[11]) ^ 5 - 1) * (((ζ : ℤ_[11]ˣ) : ℤ_[11]) ^ 5 + 1) = 0 := by
        have h10 : ((ζ : ℤ_[11]ˣ) : ℤ_[11]) ^ 10 = 1 := by
          rw [← Units.val_pow_eq_pow_val, hζ10, Units.val_one]
        linear_combination h10
      rcases mul_eq_zero.mp hsq with hpos | hneg
      · have hmod := congrArg PadicInt.toZMod (sub_eq_zero.mp hpos)
        rw [map_pow, hζ_mod, map_one] at hmod; exact absurd hmod bd_two_pow_five_ne_one
      · exact eq_neg_of_add_eq_zero_left hneg
    let ζQ : ℚ_[11]ˣ := Units.map (algebraMap ℤ_[11] ℚ_[11]).toMonoidHom ζ
    have hζQ10 : ζQ ^ 10 = 1 := by rw [← map_pow, hζ10, map_one]
    let f10 : (ZMod 31)ˣ →* ℚ_[11]ˣ :=
      { toFun := fun u ↦ ζQ ^ (bdDlog31 (u : ZMod 31).val % 10)
        map_one' := by
          rw [show bdDlog31 ((1 : (ZMod 31)ˣ) : ZMod 31).val % 10 = 0 by decide, pow_zero]
        map_mul' := fun u v ↦ by
          rw [hdlog_mul, ← pow_add]
          set s := bdDlog31 (u : ZMod 31).val % 10 + bdDlog31 (v : ZMod 31).val % 10
          conv_rhs => rw [← Nat.div_add_mod s 10, pow_add, pow_mul, hζQ10, one_pow, one_mul] }
    let χ10 : DirichletCharacter ℚ_[11] 31 := MulChar.ofUnitHom f10
    have hχ10_odd : χ10.Odd := by
      rw [DirichletCharacter.Odd]
      obtain ⟨u, hu⟩ : IsUnit (-1 : ZMod 31) := isUnit_neg_one
      rw [← hu, MulChar.ofUnitHom_coe]
      have hv : bdDlog31 (u : ZMod 31).val % 10 = 5 := by
        rw [show (u : ZMod 31).val = 30 by rw [hu]; decide]; decide
      change ((ζQ ^ (bdDlog31 (u : ZMod 31).val % 10) : ℚ_[11]ˣ) : ℚ_[11]) = -1
      rw [hv, Units.val_pow_eq_pow_val]
      change (((((ζ : ℤ_[11]ˣ) : ℤ_[11]) ^ 5 : ℤ_[11]) : ℚ_[11])) = -1
      rw [hζ5, PadicInt.coe_neg, PadicInt.coe_one]
    have hχ10_ne : χ10 ≠ 1 := fun h1 ↦ by
      have h := congrArg (fun f : DirichletCharacter ℚ_[11] 31 ↦ f (-1)) h1
      rw [hχ10_odd, MulChar.one_apply isUnit_neg_one] at h; norm_num at h
    let P : ℕ → ℤ := fun a ↦ 6 * (a : ℤ) ^ 5 - 15 * 31 * (a : ℤ) ^ 4 +
      10 * 31 ^ 2 * (a : ℤ) ^ 3 - 31 ^ 4 * (a : ℤ)
    let S_int : ℤ_[11] := ∑ a ∈ Finset.range 31,
      (if a = 0 then 0 else ((ζ : ℤ_[11]ˣ) : ℤ_[11]) ^ (bdDlog31 a % 10)) * (P a : ℤ_[11])
    have hS_eq :
        ((30 * 31 : ℕ) : ℚ_[11]) * (χ10.generalizedBernoulli 5 / 5) = (S_int : ℚ_[11]) := by
      rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ10 (by decide),
        bd_zmod_sum_eq_range, PadicInt.coe_sum, mul_div_assoc', mul_div_right_comm, ← mul_assoc,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have halt : a < 31 := Finset.mem_range.mp ha
      rcases eq_or_ne a 0 with rfl | ha0
      · rw [ite_eq_left rfl, zero_mul, PadicInt.coe_zero, Nat.cast_zero,
          χ10.map_zero' (by decide), zero_mul, mul_zero]
      · rw [ite_eq_right ha0, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_intCast,
          ZMod.val_natCast_of_lt halt, bd_bernoulli5_eval]
        obtain ⟨u, hu⟩ : IsUnit (a : ZMod 31) := (ZMod.isUnit_iff_coprime a 31).mpr
          (((by norm_num : Nat.Prime 31).coprime_iff_not_dvd.mpr fun hd ↦ by
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hd; omega)).symm
        have hχa : χ10 (a : ZMod 31) =
            ((((ζ : ℤ_[11]ˣ) : ℤ_[11]) : ℚ_[11])) ^ (bdDlog31 a % 10) := by
          rw [← hu, MulChar.ofUnitHom_coe]
          have hv : (u : ZMod 31).val = a := by rw [hu, ZMod.val_natCast_of_lt halt]
          change ((ζQ ^ (bdDlog31 (u : ZMod 31).val % 10) : ℚ_[11]ˣ) : ℚ_[11]) = _
          rw [hv, Units.val_pow_eq_pow_val]; rfl
        rw [hχa, eq_ratCast]; simp only [P]; push_cast; ring
    have hS_mod : PadicInt.toZMod S_int ≠ 0 := by
      have hmod : PadicInt.toZMod S_int = ∑ a ∈ Finset.range 31,
          (if a = 0 then (0 : ZMod 11) else (2 : ZMod 11) ^ (bdDlog31 a % 10)) *
            ((6 * (a : ℤ) ^ 5 - 15 * 31 * (a : ℤ) ^ 4 + 10 * 31 ^ 2 * (a : ℤ) ^ 3 -
              31 ^ 4 * (a : ℤ) : ℤ) : ZMod 11) := by
        simp only [S_int, P, map_sum, map_mul, map_intCast]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha0 : a = 0
        · simp [ha0]
        · rw [ite_eq_right ha0, ite_eq_right ha0, map_pow, hζ_mod]
      rw [hmod]; exact bd_mod31_sum_ne_zero
    have hS_norm : ‖(S_int : ℚ_[11])‖ = 1 := by
      rw [← PadicInt.norm_def]
      refine le_antisymm (PadicInt.norm_le_one S_int) (le_of_not_gt fun hlt ↦ hS_mod ?_)
      obtain ⟨t, ht⟩ := (PadicInt.norm_lt_one_iff_dvd S_int).mp hlt
      rw [ht, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    have hquo_norm : ‖χ10.generalizedBernoulli 5 / 5‖ = 1 := by
      have h := congrArg norm hS_eq
      rw [norm_mul, (Padic.norm_natCast_eq_one_iff (p := 11) (n := 30 * 31)).mpr (by decide),
        one_mul, hS_norm] at h; exact h
    have hLnorm : ‖bernDivKubotaLeopoldt χ10 5 (1 - (5 : ℤ_[11]))‖ = 1 := by
      have h := (bernDiv_kubotaLeopoldt_exact_valuation_odd (ℓ := 11) (m := 2) (by decide)
        (by decide) hχ10_ne (a := 5) (by decide)).2.1
      rw [show ((2 * 2 + 1 : ℕ) : ℤ_[11]) = 5 by norm_num, show (2 * 2 + 1 : ℕ) = 5 by decide,
        show ((5 : ℕ) : ℚ_[11]) = 5 by norm_num] at h
      rw [h, hquo_norm]
    exact ⟨χ10, hχ10_odd, hLnorm,
      by rw [bernDiv_padicVal_eq, hLnorm, Real.log_one, neg_zero, zero_div]⟩

/-- **4-Way Sharpness Suite**:
1. **Trivial zero at $m = 0$**: for $\chi_{-7}$ ($\chi_{-7}(11) = 1$),
   $L_{11}(0, \chi_{-7}\omega) = 0$ despite $B_{1, \chi_{-7}} = -1 \neq 0$;
2. **Even-character parity vanishing**: for even $\chi_5$, $B_{5, \chi_5} = 0$ and
   $L_{11}(-4, \chi_5 \omega^5) = 0$;
3. **Genuine positive $\ell$-adic divisibility**: for odd $\chi_{-35}$ ($\gcd(35, 11) = 1$),
   $L_{11}(-4, \chi_{-35} \omega^5) \neq 0$ with $v_{11}(L_{11}(-4, \chi_{-35} \omega^5)) = 1 > 0$;
4. **Conductor-divisible pole**: for odd $\chi_{-11}$ ($11 \mid 11$),
   $B_{5, \chi_{-11}} / 5 = -2550 / 11$ has $v_{11}(B_{5, \chi_{-11}} / 5) = -1 < 0$. -/
theorem bernDiv_sharpness_four_way :
    have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let _ : NeZero (-7 : ℤ).natAbs := ⟨by decide⟩
    let _ : NeZero (5 : ℤ).natAbs := ⟨by decide⟩
    let _ : NeZero (-35 : ℤ).natAbs := ⟨by decide⟩
    let _ : NeZero (-11 : ℤ).natAbs := ⟨by decide⟩
    let χ7 := TauCeti.kroneckerChar ℚ_[11] (-7) (by decide) (by decide)
    let χ5 := TauCeti.kroneckerChar ℚ_[11] 5 (by decide) (by decide)
    let χ35 := TauCeti.kroneckerChar ℚ_[11] (-35) (by decide) (by decide)
    let χ11 := TauCeti.kroneckerChar ℚ_[11] (-11) (by decide) (by decide)
    (bernDivKubotaLeopoldt χ7 1 (1 - (1 : ℤ_[11])) = 0 ∧ χ7.generalizedBernoulli 1 = -1) ∧
      (χ5.generalizedBernoulli 5 = 0 ∧
        bernDivKubotaLeopoldt χ5 5 (1 - (5 : ℤ_[11])) = 0) ∧
      (bernDivKubotaLeopoldt χ35 5 (1 - (5 : ℤ_[11])) ≠ 0 ∧
        0 < bernDivPadicVal 11 (bernDivKubotaLeopoldt χ35 5 (1 - (5 : ℤ_[11])))) ∧
      (χ11.generalizedBernoulli 5 / 5 = (-2550 / 11 : ℚ_[11]) ∧
        bernDivPadicVal 11 (χ11.generalizedBernoulli 5 / 5) = -1) := by
  have _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let _ : NeZero (-7 : ℤ).natAbs := ⟨by decide⟩
  let _ : NeZero (5 : ℤ).natAbs := ⟨by decide⟩
  let _ : NeZero (-35 : ℤ).natAbs := ⟨by decide⟩
  let _ : NeZero (-11 : ℤ).natAbs := ⟨by decide⟩
  let χ7 := TauCeti.kroneckerChar ℚ_[11] (-7) (by decide) (by decide)
  let χ5 := TauCeti.kroneckerChar ℚ_[11] 5 (by decide) (by decide)
  let χ35 := TauCeti.kroneckerChar ℚ_[11] (-35) (by decide) (by decide)
  let χ11 := TauCeti.kroneckerChar ℚ_[11] (-11) (by decide) (by decide)
  have hχ7_ne := bd_kronecker_ne_one_of_neg (ℓ := 11) (D := -7) (by decide) (by decide) (by decide)
  have hχ35_ne := bd_kronecker_ne_one_of_neg (ℓ := 11) (D := -35) (by decide) (by decide)
    (by decide)
  have hχ5_ne : χ5 ≠ 1 := fun h1 ↦ by
    have h := congrArg (fun f : DirichletCharacter ℚ_[11] (5 : ℤ).natAbs ↦ f (2 : ZMod 5)) h1
    have h2 : χ5 ((2 : ℕ) : ZMod (5 : ℤ).natAbs) = -1 := by
      rw [TauCeti.kroneckerChar_natCast (R := ℚ_[11]) (D := 5) (by decide) (by decide) 2,
        bd_kron_5, show bdKron5 2 = -1 by decide]; norm_num
    rw [show (2 : ZMod 5) = ((2 : ℕ) : ZMod (5 : ℤ).natAbs) by rfl, h2,
      MulChar.one_apply (isUnit_iff_exists_inv.mpr ⟨(3 : ZMod 5), by decide⟩)] at h; norm_num at h
  have h1 : bernDivKubotaLeopoldt χ7 1 (1 - (1 : ℤ_[11])) = 0 ∧ χ7.generalizedBernoulli 1 = -1 := by
    have hχ7_11 : χ7 ((11 : ℕ) : ZMod (-7 : ℤ).natAbs) = 1 := by
      rw [TauCeti.kroneckerChar_natCast (R := ℚ_[11]) (D := -7) (by decide) (by decide) 11,
        bd_kron_neg7, show bdKronNeg7 11 = 1 by decide]; norm_num
    have hL0 : bernDivKubotaLeopoldt χ7 1 (1 - (1 : ℤ_[11])) = 0 := by
      have h := bernDiv_kubotaLeopoldt_eval_neg_int (ℓ := 11) (by decide) hχ7_ne (k := 1)
        (by decide) (a := 1) (by decide)
      rw [Nat.cast_one, kummerCong_eulerFactor_apply, hχ7_11] at h; rw [h]; norm_num
    have hB1 : χ7.generalizedBernoulli 1 = -1 := by
      have h := DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_ne_one hχ7_ne
      rw [bd_zmod_sum_eq_range] at h
      have heval : ∑ r ∈ Finset.range (-7 : ℤ).natAbs,
          χ7 (r : ZMod (-7 : ℤ).natAbs) * ((r : ZMod (-7 : ℤ).natAbs).val : ℚ_[11]) =
          ((-7 : ℤ) : ℚ_[11]) := by
        rw [show ∑ r ∈ Finset.range (-7 : ℤ).natAbs,
              χ7 (r : ZMod (-7 : ℤ).natAbs) * ((r : ZMod (-7 : ℤ).natAbs).val : ℚ_[11]) =
            ((∑ r ∈ Finset.range (-7 : ℤ).natAbs, bdKronNeg7 r * (r : ℤ) : ℤ) : ℚ_[11]) by
          rw [Int.cast_sum]
          refine Finset.sum_congr rfl fun r hr ↦ by
            rw [TauCeti.kroneckerChar_natCast (R := ℚ_[11]) (D := -7) (by decide) (by decide) r,
              bd_kron_neg7, ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)]; push_cast; rfl,
          show (∑ r ∈ Finset.range (-7 : ℤ).natAbs, bdKronNeg7 r * (r : ℤ) : ℤ) = -7 by decide]
      rw [heval, show (((-7 : ℤ).natAbs : ℕ) : ℚ_[11]) = 7 by norm_num] at h
      linear_combination (1 / 7 : ℚ_[11]) * h
    exact ⟨hL0, hB1⟩
  have h2 : χ5.generalizedBernoulli 5 = 0 ∧ bernDivKubotaLeopoldt χ5 5 (1 - (5 : ℤ_[11])) = 0 := by
    have hB5_0 : χ5.generalizedBernoulli 5 = 0 :=
      DirichletCharacter.generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg (Or.inl (by decide))
        (by rw [TauCeti.kroneckerChar_neg_one (R := ℚ_[11]) (by decide) (by decide)]; norm_num)
    refine ⟨hB5_0, ?_⟩
    have h := bernDiv_kubotaLeopoldt_eval_neg_int (ℓ := 11) (by decide) hχ5_ne (k := 5)
      (by decide) (a := 5) (by decide)
    rw [show ((5 : ℕ) : ℤ_[11]) = 5 by norm_num, hB5_0, mul_zero, zero_div, neg_zero] at h; exact h
  have h3 : bernDivKubotaLeopoldt χ35 5 (1 - (5 : ℤ_[11])) ≠ 0 ∧
      0 < bernDivPadicVal 11 (bernDivKubotaLeopoldt χ35 5 (1 - (5 : ℤ_[11]))) := by
    have hg := bernDiv_ground_ell11_m2_quadratic
    have hB35_ne : χ35.generalizedBernoulli 5 ≠ 0 := fun h0 ↦ by
      have h := hg.2.2.2.1; rw [h0, zero_div] at h; norm_num at h
    have hex := (bernDiv_kubotaLeopoldt_exact_valuation_odd (ℓ := 11) (m := 2) (by decide)
      (by decide) hχ35_ne (a := 5) (by decide)).2.2.2 hB35_ne
    rw [show ((2 * 2 + 1 : ℕ) : ℤ_[11]) = 5 by norm_num] at hex
    exact ⟨hex.1, by rw [hg.2.2.2.2.2.2.2]; norm_num⟩
  have h4 : χ11.generalizedBernoulli 5 / 5 = (-2550 / 11 : ℚ_[11]) ∧
      bernDivPadicVal 11 (χ11.generalizedBernoulli 5 / 5) = -1 := by
    have hB11 : χ11.generalizedBernoulli 5 / 5 = ((-2550 / 11 : ℚ) : ℚ_[11]) :=
      bd_kronecker_B5_div5_of_intSum (D := -11) (by decide) (by decide) bdKronNeg11
        (fun r _ ↦ bd_kron_neg11 r) (num := -2550) (den := 11) (by norm_num) (by decide)
    refine ⟨by simpa using hB11, ?_⟩
    rw [hB11, show ((-2550 / 11 : ℚ) : ℚ_[11]) = ((-(2550 : ℕ) / (11 : ℕ) : ℚ) : ℚ_[11]) by
        norm_num, bd_val_neg_div (ℓ := 11) 2550 11 (by decide) (by decide),
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ 11 ∣ 2550),
      Nat.multiplicity_self (by norm_num)]; norm_num
  exact ⟨h1, h2, h3, h4⟩

end GroundAndSharpness

end

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
