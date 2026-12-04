/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicInterp

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kubota–Leopoldt $p$-Adic Dirichlet $L$-Functions via Iwasawa Power Series

Textbook formalization of the Kubota–Leopoldt $p$-adic Dirichlet $L$-function $L_p(s, \chi)$
for an odd prime $p$ via Iwasawa power series $G_\chi(T) \in \mathcal{O}_K\llbracket T \rrbracket$,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Regularized Moment Interpolation**: `klIwasawaRegSeries_moment` evaluates
   $G_{\chi, c}((1 + p)^{1 - n} - 1) = -(1 - \chi(c) \langle c \rangle^n) B_{n, \chi\omega^{-n}}/n$
   for all $n \ge 1$.
2. **Definition of $L_p(s, \chi)$ and $\zeta_p(s)$**: meromorphic quotient
   $L_p(s, \chi) = G_{\chi, 1 + d p}((1 + p)^s - 1) / H_{\chi, 1 + d p}((1 + p)^s - 1)$
   (`klPadicL`, `klPadicZeta`).
3. **Exact Interpolation & Iwasawa Agreement**: `klPadicL_interp_and_iwasawa` establishes
   $L_p(1 - n, \chi) = -(1 - (\chi \omega^{-n})(p) p^{n - 1}) B_{n, \chi \omega^{-n}} / n$
   for all $n \ge 1$, the prime-to-$p$ lift specialization when $(p - 1) \mid n$, and equality
   $L_p(s, \chi) = G_\chi((1 + p)^s - 1)$ for every auxiliary $c$ with $\|1 - \chi(c)\| = 1$.
4. **Residue Formula at $s = 1$**: combining `klBernoulli_tendsto_one_sub_inv_p` with
   interpolation yields $\lim_{s \to 1} (s - 1) L_p(s, \mathbf{1}) = 1 - 1/p$
   (`klPadicZeta_residue_one`).
5. **Functional Congruence $\pmod{p^{k + 1}}$**: `klPadicL_congr` proves
   $\|L_p(1 - n_1, \chi) - L_p(1 - n_2, \chi)\| \le p^{-(k + 1)}$ whenever
   $n_1 \equiv n_2 \pmod{\varphi(p^{k + 1})}$.
6. **Ground Realizations & Sharpness**: zero-hypothesis evaluations at $p = 5$
   (`klPadicL_ground_p5`) and sharpness checks for the $s = 1$ pole and odd-character parity
   vanishing (`klPadicL_sharpness_pole_and_parity`).

## References

* T. Kubota and H.-W. Leopoldt, *Eine $p$-adische Theorie der Zetawerte. Teil I: Einführung der
  $p$-adischen Dirichletschen $L$-Funktionen*, J. Reine Angew. Math. **214/215** (1964), 328–339.
* K. Iwasawa, *Lectures on $p$-Adic $L$-Functions*, Annals of Mathematics Studies **74**,
  Princeton University Press, 1972.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapters 5, 7, 12.
* N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, 2nd ed., GTM **58**,
  Springer, 1984, Chapter II.
-/

public section

noncomputable section

open Filter Finset Topology
open scoped BigOperators Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 0. Local Helpers -/

section Helpers

private lemma ultra_sub_le {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma norm_le_p_inv_of_lt_one {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : ‖x‖ < 1) :
    ‖x‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨y, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd x).mp hx
  rw [norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (PadicInt.norm_le_one y)

private lemma padicInt_continuous_coe {p : ℕ} [Fact p.Prime] :
    Continuous (fun x : ℤ_[p] ↦ (x : ℚ_[p])) := PadicInt.isOpenEmbedding_coe.continuous


private lemma norm_pow_sub_pow_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (k : ℕ) : ‖a ^ k - b ^ k‖ ≤ ‖a - b‖ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, show a ^ m * a - b ^ m * b = (a ^ m - b ^ m) * a + b ^ m * (a - b) by
      ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans ih
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)

private lemma sum_range_mul_eq_double {M : Type*} [AddCommMonoid M] (d m : ℕ) (hd : 0 < d)
    (f : ℕ → M) :
    ∑ a ∈ range (d * m), f a = ∑ b ∈ range d, ∑ j ∈ range m, f (b + d * j) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun x _ ↦ x.1 + d * x.2)
    (fun x hx ↦ by
      simp only [mem_product, mem_range] at hx ⊢
      calc x.1 + d * x.2 < d + d * x.2 := Nat.add_lt_add_right hx.1 _
        _ = d * (x.2 + 1) := by ring
        _ ≤ d * m := Nat.mul_le_mul_left d hx.2)
    (fun x₁ hx₁ x₂ hx₂ h ↦ by
      simp only [mem_product, mem_range] at hx₁ hx₂
      have h1 : (x₁.1 + d * x₁.2) % d = (x₂.1 + d * x₂.2) % d := congrArg (· % d) h
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hx₁.1, Nat.mod_eq_of_lt hx₂.1] at h1
      exact Prod.ext h1 (by nlinarith))
    (fun a ha ↦ ⟨(a % d, a / d), by
      simp only [mem_product, mem_range] at ha ⊢
      exact ⟨Nat.mod_lt a hd, (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_comm] using ha)⟩,
      Nat.mod_add_div a d⟩)
    (fun _ _ ↦ rfl)

private lemma isOpen_padicUnit (p : ℕ) [Fact p.Prime] : IsOpen {y : ℤ_[p] | ‖y‖ = 1} := by
  have heq : {y : ℤ_[p] | ‖y‖ = 1} = {y : ℤ_[p] | (1 / 2 : ℝ) < ‖y‖} := by
    ext y; simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ by rw [h]; norm_num, fun h ↦ by_contra fun hne ↦ ?_⟩
    obtain ⟨z, hz⟩ :=
      (PadicInt.norm_lt_one_iff_dvd y).mp (lt_of_le_of_ne (PadicInt.norm_le_one y) hne)
    have hle : ‖y‖ ≤ (p : ℝ)⁻¹ := by
      rw [hz, norm_mul, PadicInt.norm_p]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (PadicInt.norm_le_one z)
    have h2 := hle.trans
      (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast (Fact.out : p.Prime).two_le))
    linarith
  rw [heq]; exact isOpen_lt continuous_const continuous_norm

private lemma bernoulli_poly_expand (n : ℕ) (hn : 1 ≤ n) (x m : ℚ) (hm : m ≠ 0) :
    m ^ (n - 1) * (Polynomial.bernoulli n).eval (x / m) =
      x ^ n / m - ((n : ℚ) / 2) * x ^ (n - 1) +
      ∑ j ∈ Ico 2 (n + 1), (n.choose j : ℚ) * bernoulli j * m ^ (j - 1) * x ^ (n - j) := by
  rw [Polynomial.bernoulli, ← Polynomial.coe_evalRingHom (x / m), map_sum]
  have h1 : ∀ j ∈ range (n + 1),
      (Polynomial.evalRingHom (x / m))
        (Polynomial.monomial (n - j) (bernoulli j * (n.choose j : ℚ))) =
      (n.choose j : ℚ) * bernoulli j * x ^ (n - j) / m ^ (n - j) := fun j _ ↦ by
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, div_pow]; ring
  rw [Finset.sum_congr rfl h1, Finset.mul_sum]
  have hsplit : range (n + 1) = insert 0 (insert 1 (Ico 2 (n + 1))) := by
    ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have h0 : m ^ (n - 1) * ((n.choose 0 : ℚ) * bernoulli 0 * x ^ (n - 0) / m ^ (n - 0)) =
      x ^ n / m := by
    simp only [Nat.choose_zero_right, Nat.cast_one, bernoulli_zero, Nat.sub_zero, one_mul]
    rw [show m ^ n = m ^ (n - 1) * m by rw [← pow_succ, Nat.sub_add_cancel hn]]; field_simp [hm]
  have h1' : m ^ (n - 1) * ((n.choose 1 : ℚ) * bernoulli 1 * x ^ (n - 1) / m ^ (n - 1)) =
      -((n : ℚ) / 2) * x ^ (n - 1) := by
    simp only [Nat.choose_one_right, bernoulli_one]; field_simp [hm]
  rw [h0, h1']
  have hsum : ∑ j ∈ Ico 2 (n + 1),
      m ^ (n - 1) * ((n.choose j : ℚ) * bernoulli j * x ^ (n - j) / m ^ (n - j)) =
      ∑ j ∈ Ico 2 (n + 1), (n.choose j : ℚ) * bernoulli j * m ^ (j - 1) * x ^ (n - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : 2 ≤ j := (mem_Ico.mp hj).1; have hjn : j ≤ n := by have := (mem_Ico.mp hj).2; omega
    rw [show m ^ (n - 1) = m ^ (n - j) * m ^ (j - 1) by rw [← pow_add]; congr 1; omega]
    field_simp [hm]
  rw [hsum]; ring

end Helpers

/-! ### 1. Regularized Moment Interpolation -/

section RegularizedMoment

/-- **Exact Regularized Moment Interpolation**: for an odd prime $p$, $d \ge 1$ coprime to $p$,
character $\chi$ of modulus $d p$ valued in $\mathcal{O}_K$, auxiliary $\gcd(c, d p) = 1$, and
$n \ge 1$,
$$G_{\chi, c}\bigl((1 + p)^{1 - n} - 1\bigr) =
  -\bigl(1 - \chi(c) \langle c \rangle^n\bigr) \frac{B_{n, \chi \omega^{-n}}}{n}.$$ -/
theorem klIwasawaRegSeries_moment {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2)
    {d : ℕ} [NeZero d] (hd : Nat.Coprime d p) (χ : DirichletCharacter K (d * p))
    (hχ_int : ∀ x, ‖χ x‖ ≤ 1) {c : ℕ} (hcd : Nat.Coprime c d) (hcp : Nat.Coprime c p)
    {n : ℕ} (hn : 1 ≤ n) :
    let ωK : DirichletCharacter K (d * p) :=
      DirichletCharacter.changeLevel (dvd_mul_left p d)
        ((klTeichmullerDirichlet p hp2).ringHomComp
          ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom))
    klSeriesEval (klIwasawaRegSeries p hp2 χ hχ_int hcd hcp)
      (algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) (1 - (n : ℤ_[p])) - 1 : ℤ_[p]) : ℚ_[p])) =
    -(1 - χ (c : ZMod (d * p)) *
        algebraMap ℚ_[p] K
          ((klPadicPow p (klDiamond p hp2 (c : ℤ_[p])) (n : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) *
      (klGenBernoulli n (χ * ωK ^ (-(n : ℤ))) / (n : K)) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (d * p) := ⟨mul_ne_zero (NeZero.ne d) hp.ne_zero⟩
  have halg_rat : ∀ q : ℚ, algebraMap ℚ_[p] K (q : ℚ_[p]) = algebraMap ℚ K q := fun q ↦ by
    rw [map_ratCast, eq_ratCast]
  intro ωK
  set η : DirichletCharacter K (d * p) := χ * ωK ^ (-(n : ℤ))
  have hη_int : ∀ x, ‖η x‖ ≤ 1 := fun x ↦ by
    change ‖χ x * (ωK ^ (-(n : ℤ))) x‖ ≤ 1; rw [norm_mul]
    have hω_le : ‖(ωK ^ (-(n : ℤ))) x‖ ≤ 1 := by
      by_cases hx : IsUnit x
      · have hne : ωK x ≠ 0 := MulChar.apply_ne_zero_iff.mpr hx
        have hwp : (ωK x) ^ p = ωK x := by
          have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd
            ((klTeichmullerDirichlet p hp2).ringHomComp
              ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom))
            (dvd_mul_left p d) hx.unit
          rw [← hx.unit_spec]
          change (DirichletCharacter.changeLevel (dvd_mul_left p d) _ hx.unit) ^ p = _
          rw [h1]
          change (algebraMap ℚ_[p] K ((klTeichmullerDirichlet p hp2 _ : ℤ_[p]) : ℚ_[p])) ^ p =
            algebraMap ℚ_[p] K ((klTeichmullerDirichlet p hp2 _ : ℤ_[p]) : ℚ_[p])
          simp only [← map_pow, ← PadicInt.coe_pow, klTeichmullerDirichlet_apply]
          exact congrArg (fun z : ℤ_[p] ↦ algebraMap ℚ_[p] K (z : ℚ_[p]))
            ((klTeichmuller_props hp2).1 _).1
        have hw1 : (ωK x) ^ (p - 1) = 1 :=
          mul_right_cancel₀ hne (by rw [one_mul, ← pow_succ, Nat.sub_add_cancel hp.one_le, hwp])
        have h1 : ((ωK ^ (-(n : ℤ))) x) ^ (p - 1) = 1 := by
          rw [zpow_neg, zpow_natCast, MulChar.inv_apply_eq_inv', ← hx.unit_spec,
            MulChar.pow_apply_coe, hx.unit_spec, inv_pow, ← pow_mul, mul_comm n (p - 1), pow_mul,
            hw1, one_pow, inv_one]
        have hnorm := congrArg norm h1; rw [norm_pow, norm_one] at hnorm
        by_contra hgt; push Not at hgt
        exact (one_lt_pow₀ hgt (Nat.sub_pos_of_lt hp.one_lt).ne').ne' hnorm
      · rw [MulChar.map_nonunit _ hx, norm_zero]; exact zero_le_one
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_int x)).trans hω_le
  have hηp : η (p : ZMod (d * p)) = 0 := MulChar.map_nonunit _ (by
    rw [ZMod.isUnit_iff_coprime]
    exact fun hc ↦ hp.not_dvd_one (hc.symm ▸ Nat.dvd_gcd (dvd_mul_left p d) dvd_rfl))
  rw [(klIwasawaSeries_eval_and_unit hp2 χ hχ_int hcd hcp).1 (1 - (n : ℤ_[p]))]
  have hmp := klCharMass_props hp2 χ hχ_int hcd hcp
  have hcont : Continuous (fun x : ℤ_[p] ↦
      algebraMap ℚ_[p] K
        ((klPadicPow p (klDiamond p hp2 x) (-(1 - (n : ℤ_[p]))) : ℤ_[p]) : ℚ_[p])) := by
    refine (continuous_algebraMap ℚ_[p] K).comp (padicInt_continuous_coe.comp ?_)
    have hexp : -(1 - (n : ℤ_[p])) = ((n - 1 : ℕ) : ℤ_[p]) := by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring
    rw [hexp, continuous_iff_continuousAt]; intro x
    by_cases hx : ‖x‖ = 1
    · exact ((klDiamond_props hp2).2.2.2.2.pow (n - 1)).continuousAt.congr
        (Filter.eventually_of_mem ((isOpen_padicUnit p).mem_nhds hx) fun y hy ↦
          ((klPadicPow_props hp2 ((klDiamond_props hp2).2.1 (Set.mem_ofPred_eq.mp hy))).2.1
            (n - 1)).symm)
    · have hxlt : ‖x‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one x) hx
      exact (continuousAt_const (y := klPadicPow p 0 ((n - 1 : ℕ) : ℤ_[p]))).congr
        (Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hxlt)
          fun y hy ↦ by
            dsimp only
            rw [klDiamond_eq_zero_of_lt_one hp2 (Set.mem_ofPred_eq.mp hy)])
  have hc1 : ‖(c : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr hcp.symm
  have hηc_eq : η (c : ZMod (d * p)) * (c : K) ^ n =
      χ (c : ZMod (d * p)) *
        algebraMap ℚ_[p] K
          ((klPadicPow p (klDiamond p hp2 (c : ℤ_[p])) (n : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
    rw [(klPadicPow_props hp2 ((klDiamond_props hp2).2.1 hc1)).2.1 n]
    have hcop_c : IsCoprime (c : ℤ) ((d * p : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (hcd.mul_right hcp)
    have hu_c : IsUnit (c : ZMod (d * p)) :=
      (ZMod.isUnit_iff_coprime c (d * p)).mpr (hcd.mul_right hcp)
    have hωc : ωK (c : ZMod (d * p)) =
        algebraMap ℚ_[p] K ((klTeichmuller p (c : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
      have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd'
        ((klTeichmullerDirichlet p hp2).ringHomComp
          ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom))
        (dvd_mul_left p d) hcop_c
      change (DirichletCharacter.changeLevel (dvd_mul_left p d) _ (c : ZMod (d * p))) = _
      simpa [klTeichmullerDirichlet_natCast] using h1
    have hωc_ne : ωK (c : ZMod (d * p)) ≠ 0 := MulChar.apply_ne_zero_iff.mpr hu_c
    have hηc : η (c : ZMod (d * p)) = χ (c : ZMod (d * p)) * (ωK (c : ZMod (d * p)))⁻¹ ^ n := by
      change χ (c : ZMod (d * p)) * (ωK ^ (-(n : ℤ))) (c : ZMod (d * p)) = _
      congr 1
      rw [zpow_neg, zpow_natCast, MulChar.inv_apply_eq_inv', ← hu_c.unit_spec,
        MulChar.pow_apply_coe, hu_c.unit_spec, inv_pow]
    have hdec := congrArg (fun z : ℤ_[p] ↦ algebraMap ℚ_[p] K ((z ^ n : ℤ_[p]) : ℚ_[p]))
      ((klDiamond_props hp2).1 hc1)
    simp only [mul_pow, PadicInt.coe_mul, map_mul, ← hωc, PadicInt.coe_natCast, map_natCast,
      PadicInt.coe_pow, map_pow] at hdec
    rw [hηc, mul_assoc]; congr 1
    apply mul_left_cancel₀ (pow_ne_zero n hωc_ne)
    rw [PadicInt.coe_pow, map_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hωc_ne, one_pow,
      one_mul, hdec]
  rw [← hηc_eq, neg_mul]
  congr 1
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  suffices ht : Tendsto (fun N ↦ (n : K) * klUnitRiemannSum p (klCharMass p hp2 χ c)
      (fun x ↦ algebraMap ℚ_[p] K
        ((klPadicPow p (klDiamond p hp2 x) (-(1 - (n : ℤ_[p]))) : ℤ_[p]) : ℚ_[p])) N)
      atTop (𝓝 ((1 - η (c : ZMod (d * p)) * (c : K) ^ n) * klGenBernoulli n η)) by
    have ht' := (ht.const_mul (n : K)⁻¹).congr fun N ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
    rw [show (n : K)⁻¹ * ((1 - η (c : ZMod (d * p)) * (c : K) ^ n) * klGenBernoulli n η) =
      (1 - η (c : ZMod (d * p)) * (c : K) ^ n) * (klGenBernoulli n η / (n : K)) by
        rw [div_eq_mul_inv]; ring] at ht'
    exact tendsto_nhds_unique (klUnitIntegral_tendsto_and_norm_le hmp.1 hmp.2 hcont).1 ht'
  rw [Metric.tendsto_atTop]; intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ (p : ℝ) ^ (-(N : ℤ) + 1)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p))
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))).mul_const (p : ℝ)
    rw [zero_mul] at h1
    exact h1.congr fun N ↦ by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, zpow_add₀ (by exact_mod_cast hp.ne_zero), zpow_one]
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨max N₀ 2, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right N₀ 2) hN
  have _ : NeZero (p ^ N) := ⟨pow_ne_zero N hp.ne_zero⟩
  have _ : NeZero (d * p ^ N) := ⟨mul_ne_zero (NeZero.ne d) (pow_ne_zero N hp.ne_zero)⟩
  set M := d * p ^ N
  have hdp_dvd : d * p ∣ M := Nat.mul_dvd_mul_left d (dvd_pow_self p (by omega))
  have hcM : Nat.Coprime c M := hcd.mul_right (hcp.pow_right N)
  have huM : IsUnit (c : ZMod M) := (ZMod.isUnit_iff_coprime c M).mpr hcM
  set S := (range M).filter (fun b ↦ ¬p ∣ b)
  have hB_lvl : klGenBernoulli n η = (M : K) ^ (n - 1) * ∑ b ∈ S, η (b : ZMod (d * p)) *
      algebraMap ℚ K ((Polynomial.bernoulli n).eval ((b : ℚ) / (M : ℚ))) := by
    have hcl := klGenBernoulli_changeLevel_prime_pow (p := p) (M := d * p) (r := N - 1) hn
      (by omega) η
    rw [hηp, zero_mul, sub_zero, one_mul] at hcl
    have heq : d * p * p ^ (N - 1) = M := by
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hcl' : klGenBernoulli n (DirichletCharacter.changeLevel hdp_dvd η) =
        klGenBernoulli n η := by
      have htr : ∀ (N₁ N₂ : ℕ) (_ : N₁ = N₂) (h1 : d * p ∣ N₁) (h2 : d * p ∣ N₂),
          klGenBernoulli n (DirichletCharacter.changeLevel h1 η) =
          klGenBernoulli n (DirichletCharacter.changeLevel h2 η) := by
        rintro N₁ _ rfl _ _; rfl
      exact (htr _ _ heq.symm hdp_dvd (dvd_mul_right (d * p) (p ^ (N - 1)))).trans hcl
    rw [← hcl', klGenBernoulli_eq]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (range M) (fun b ↦ ¬p ∣ b)]
    have hzero : ∑ b ∈ (range M).filter (fun b ↦ ¬¬p ∣ b),
        (DirichletCharacter.changeLevel hdp_dvd η) b *
          algebraMap ℚ K ((Polynomial.bernoulli n).eval ((b : ℚ) / M)) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        rw [MulChar.map_nonunit _ (by
          rw [ZMod.isUnit_iff_coprime]
          exact fun h ↦ hp.not_dvd_one (h.symm ▸ Nat.dvd_gcd
            (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) d)
            (by simpa using (mem_filter.mp hb).2))), zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    by_cases hdb : Nat.Coprime b d
    · have hcop : IsCoprime (b : ℤ) (M : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr
          (hdb.mul_right ((hp.coprime_iff_not_dvd.mpr (mem_filter.mp hb).2).symm.pow_right N))
      simpa using congrArg (· * algebraMap ℚ K ((Polynomial.bernoulli n).eval ((b : ℚ) / M)))
        (DirichletCharacter.changeLevel_eq_cast_of_dvd' η hdp_dvd hcop)
    · rw [MulChar.map_nonunit _ (by
            rw [ZMod.isUnit_iff_coprime]
            exact fun h ↦ hdb (h.coprime_dvd_right (dvd_mul_right d _))),
        MulChar.map_nonunit _ (by
          rw [ZMod.isUnit_iff_coprime]
          exact fun h ↦ hdb (h.coprime_dvd_right (dvd_mul_right d p)))]
  have hbij : ∑ b ∈ S, η (b : ZMod (d * p)) * algebraMap ℚ K ((Polynomial.bernoulli n).eval
        ((((c : ZMod M)⁻¹ * (b : ZMod M)).val : ℚ) / M)) =
      η (c : ZMod (d * p)) * ∑ v ∈ S, η (v : ZMod (d * p)) *
        algebraMap ℚ K ((Polynomial.bernoulli n).eval ((v : ℚ) / M)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun b _ ↦ ((c : ZMod M)⁻¹ * (b : ZMod M)).val)
      (fun b hb ↦ by
        simp only [S, mem_filter, mem_range] at hb ⊢
        refine ⟨ZMod.val_lt _, fun hdvd ↦ hb.2 ?_⟩
        set v := (c : ZMod M)⁻¹ * (b : ZMod M)
        have hmod : (c * v.val) % M = b := by
          have := congrArg ZMod.val (show ((c * v.val : ℕ) : ZMod M) = (b : ZMod M) by
            simp only [v, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
              ZMod.mul_inv_of_unit _ huM, one_mul])
          rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hb.1] at this
        have hdiv : b + M * (c * v.val / M) = c * v.val := by rw [← hmod, Nat.mod_add_div]
        exact (Nat.dvd_add_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) d) _)).mp
            (hdiv.symm ▸ dvd_mul_of_dvd_right hdvd c))
      (fun b₁ hb₁ b₂ hb₂ h ↦ by
        simp only [S, mem_filter, mem_range] at hb₁ hb₂
        have hb_eq : (b₁ : ZMod M) = (b₂ : ZMod M) := by
          simpa [← mul_assoc, ZMod.mul_inv_of_unit _ huM] using
            congrArg ((c : ZMod M) * ·) (ZMod.val_injective M h)
        have hv := congrArg ZMod.val hb_eq
        rwa [ZMod.val_natCast_of_lt hb₁.1, ZMod.val_natCast_of_lt hb₂.1] at hv)
      (fun v hv ↦ by
        simp only [S, mem_filter, mem_range] at hv
        set b := ((c : ZMod M) * (v : ZMod M)).val
        refine ⟨b, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), fun hdvd ↦ hv.2 ?_⟩, ?_⟩
        · have hmod : (c * v) % M = b := by simp only [b, ← Nat.cast_mul, ZMod.val_natCast]
          have hdiv : b + M * (c * v / M) = c * v := by rw [← hmod, Nat.mod_add_div]
          exact (hp.dvd_mul.mp (hdiv ▸ dvd_add hdvd
            (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) d) _))).resolve_left
            (hp.coprime_iff_not_dvd.mp hcp.symm)
        · rw [show (b : ZMod M) = (c : ZMod M) * (v : ZMod M) from ZMod.natCast_zmod_val _,
            ← mul_assoc, ZMod.inv_mul_of_unit _ huM, one_mul, ZMod.val_natCast_of_lt hv.1])
      fun b _ ↦ by
        set v := ((c : ZMod M)⁻¹ * (b : ZMod M)).val
        have h1 : (b : ZMod M) = (c : ZMod M) * (v : ZMod M) := by
          simp only [v, ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _ huM, one_mul]
        have h2 := congrArg (ZMod.castHom hdp_dvd (ZMod (d * p))) h1
        simp only [map_mul, map_natCast] at h2; rw [h2, map_mul, mul_assoc]
  have hRHS : (1 - η (c : ZMod (d * p)) * (c : K) ^ n) * klGenBernoulli n η =
      ∑ b ∈ S, η (b : ZMod (d * p)) * ((M : K) ^ (n - 1) *
        (algebraMap ℚ K ((Polynomial.bernoulli n).eval ((b : ℚ) / M)) -
          (c : K) ^ n * algebraMap ℚ K ((Polynomial.bernoulli n).eval
            ((((c : ZMod M)⁻¹ * (b : ZMod M)).val : ℚ) / M)))) := by
    rw [sub_mul, one_mul, hB_lvl]
    rw [show η (c : ZMod (d * p)) * (c : K) ^ n * ((M : K) ^ (n - 1) * ∑ v ∈ S,
          η (v : ZMod (d * p)) * algebraMap ℚ K ((Polynomial.bernoulli n).eval ((v : ℚ) / M))) =
        (c : K) ^ n * (M : K) ^ (n - 1) * (η (c : ZMod (d * p)) * ∑ v ∈ S,
          η (v : ZMod (d * p)) * algebraMap ℚ K ((Polynomial.bernoulli n).eval ((v : ℚ) / M))) by
        ring,
      ← hbij, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hLHS : (n : K) * klUnitRiemannSum p (klCharMass p hp2 χ c)
      (fun x ↦ algebraMap ℚ_[p] K
        ((klPadicPow p (klDiamond p hp2 x) (-(1 - (n : ℤ_[p]))) : ℤ_[p]) : ℚ_[p])) N =
      ∑ b ∈ S, η (b : ZMod (d * p)) * ((n : K) * ((b % p ^ N : ℕ) : K) ^ (n - 1) *
        algebraMap ℚ K (klMazurMass M c (b : ZMod M))) := by
    rw [klUnitRiemannSum_eq]; simp_rw [klCharMass_eq]; rw [Finset.mul_sum]
    have hS : ∑ b ∈ S, η (b : ZMod (d * p)) * ((n : K) * ((b % p ^ N : ℕ) : K) ^ (n - 1) *
        algebraMap ℚ K (klMazurMass M c (b : ZMod M))) =
        ∑ a ∈ (range (p ^ N)).filter (fun a ↦ ¬p ∣ a), ∑ j ∈ range d,
          η ((a + j * p ^ N : ℕ) : ZMod (d * p)) * ((n : K) * (a : K) ^ (n - 1) *
            algebraMap ℚ K (klMazurMass M c ((a + j * p ^ N : ℕ) : ZMod M))) := by
      rw [Finset.sum_filter, show M = p ^ N * d by rw [mul_comm],
        sum_range_mul_eq_double (p ^ N) d (pow_pos hp.pos N), Finset.sum_filter]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hdvd_i : ∀ j, p ∣ a + p ^ N * j ↔ p ∣ a := fun j ↦
        Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) j)
      by_cases hpa : p ∣ a
      · rw [ite_eq_right (not_not.mpr hpa)]
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (not_not.mpr ((hdvd_i j).mpr hpa))
      · rw [ite_eq_left hpa]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ite_eq_left (mt (hdvd_i j).mp hpa), Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (mem_range.mp ha), mul_comm (p ^ N) j]
    rw [hS]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_lt : a < p ^ N := mem_range.mp (mem_filter.mp ha).1
    have hpa : ¬p ∣ a := (mem_filter.mp ha).2
    have ha1 : ‖(a : ℤ_[p])‖ = 1 :=
      PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hpa)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ZMod.val_natCast_of_lt ha_lt]
    set b := a + j * p ^ N
    have hbp : (b : ZMod p) = (a : ZMod p) := by
      have hpN : ((p ^ N : ℕ) : ZMod p) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; exact dvd_pow_self p (by omega)
      simp only [b, Nat.cast_add, Nat.cast_mul, hpN, mul_zero, add_zero]
    have hexp : -(1 - (n : ℤ_[p])) = ((n - 1 : ℕ) : ℤ_[p]) := by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring
    rw [hexp, (klPadicPow_props hp2 ((klDiamond_props hp2).2.1 ha1)).2.1 (n - 1)]
    have hu_a : IsUnit (a : ZMod p) :=
      (ZMod.isUnit_iff_coprime a p).mpr (hp.coprime_iff_not_dvd.mpr hpa).symm
    have hω_a_ne : algebraMap ℚ_[p] K ((klTeichmuller p (a : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
      intro h0
      have := (klTeichmuller_props hp2).2.2.2.2.1 (a : ℤ_[p]) ha1
      have h1 : klTeichmuller p (a : ℤ_[p]) = 0 :=
        PadicInt.coe_inj.mp ((algebraMap ℚ_[p] K).injective (by simpa using h0))
      rw [h1, norm_zero] at this; norm_num at this
    have hinv_a : algebraMap ℚ_[p] K
        (((klTeichmullerDirichlet p hp2)⁻¹ (a : ZMod p) : ℤ_[p]) : ℚ_[p]) =
        (algebraMap ℚ_[p] K ((klTeichmuller p (a : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))⁻¹ := by
      apply mul_left_cancel₀ hω_a_ne
      rw [mul_inv_cancel₀ hω_a_ne, ← map_mul, ← PadicInt.coe_mul,
        ← klTeichmullerDirichlet_natCast hp2 a, ← MulChar.mul_apply, mul_inv_cancel,
        MulChar.one_apply hu_a, PadicInt.coe_one, map_one]
    have hda_eq : algebraMap ℚ_[p] K ((klDiamond p hp2 (a : ℤ_[p]) ^ (n - 1) : ℤ_[p]) : ℚ_[p]) =
        (algebraMap ℚ_[p] K ((klTeichmuller p (a : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))⁻¹ ^ (n - 1) *
          (a : K) ^ (n - 1) := by
      have hm := congrArg (fun z : ℤ_[p] ↦ algebraMap ℚ_[p] K ((z ^ (n - 1) : ℤ_[p]) : ℚ_[p]))
        ((klDiamond_props hp2).1 ha1)
      simp only [mul_pow, PadicInt.coe_mul, PadicInt.coe_pow, map_mul, map_pow,
        PadicInt.coe_natCast, map_natCast] at hm
      apply mul_left_cancel₀ (pow_ne_zero (n - 1) hω_a_ne)
      rw [PadicInt.coe_pow, map_pow, hm, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hω_a_ne, one_pow,
        one_mul]
    have hη_b : η (b : ZMod (d * p)) = χ (b : ZMod (d * p)) *
        (algebraMap ℚ_[p] K ((klTeichmuller p (a : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))⁻¹ ^ n := by
      by_cases hdb : Nat.Coprime b d
      · have hpba : p ∣ b ↔ p ∣ a :=
          Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p (show N ≠ 0 by omega)) j)
        have hu_b : IsUnit (b : ZMod (d * p)) :=
          (ZMod.isUnit_iff_coprime b (d * p)).mpr
            (hdb.mul_right ((hp.coprime_iff_not_dvd.mpr (by rwa [hpba])).symm))
        have hcop_b : IsCoprime (b : ℤ) ((d * p : ℕ) : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime b (d * p)).mp hu_b)
        have hωb : ωK (b : ZMod (d * p)) =
            algebraMap ℚ_[p] K ((klTeichmuller p (a : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
          have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd'
            ((klTeichmullerDirichlet p hp2).ringHomComp
              ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom))
            (dvd_mul_left p d) hcop_b
          change DirichletCharacter.changeLevel (dvd_mul_left p d) _ (b : ZMod (d * p)) = _
          simpa [hbp, klTeichmullerDirichlet_natCast] using h1
        change χ (b : ZMod (d * p)) * (ωK ^ (-(n : ℤ))) (b : ZMod (d * p)) = _
        congr 1
        rw [zpow_neg, zpow_natCast, MulChar.inv_apply_eq_inv', ← hu_b.unit_spec,
          MulChar.pow_apply_coe, hu_b.unit_spec, inv_pow, hωb]
      · have hnu : ¬IsUnit (b : ZMod (d * p)) := by
          rw [ZMod.isUnit_iff_coprime]
          exact fun h ↦ hdb (h.coprime_dvd_right (dvd_mul_right d p))
        rw [MulChar.map_nonunit η hnu, MulChar.map_nonunit χ hnu, zero_mul]
    have halg : algebraMap ℚ_[p] K (klMazurMass M c (b : ZMod M) : ℚ_[p]) =
        algebraMap ℚ K (klMazurMass M c (b : ZMod M)) := halg_rat _
    have hpow_n : (algebraMap ℚ_[p] K ((klTeichmuller p (a : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))⁻¹ *
        (algebraMap ℚ_[p] K ((klTeichmuller p (a : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))⁻¹ ^ (n - 1) =
        (algebraMap ℚ_[p] K ((klTeichmuller p (a : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))⁻¹ ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [hbp, hinv_a, hda_eq, hη_b, halg]
    set ωa := (algebraMap ℚ_[p] K ((klTeichmuller p (a : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))⁻¹
    calc (n : K) * ((ωa ^ (n - 1) * (a : K) ^ (n - 1)) *
            (χ (b : ZMod (d * p)) * ωa * algebraMap ℚ K (klMazurMass M c (b : ZMod M))))
        = χ (b : ZMod (d * p)) * (ωa * ωa ^ (n - 1)) *
          ((n : K) * (a : K) ^ (n - 1) * algebraMap ℚ K (klMazurMass M c (b : ZMod M))) := by ring
      _ = _ := by rw [hpow_n]
  rw [dist_eq_norm, hLHS, hRHS, ← Finset.sum_sub_distrib]
  have hN_err : (p : ℝ) ^ (-(N : ℤ) + 1) < ε := by
    have h1 := hN₀ N (le_trans (le_max_left N₀ 2) hN)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_nonneg (Nat.cast_nonneg p) _)
    fun b hb ↦ ?_).trans_lt hN_err
  rw [← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hη_int _)).trans ?_
  set v : ℕ := ((c : ZMod M)⁻¹ * (b : ZMod M)).val
  set q_v : ℕ := (c * v) / M
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hcv_eq : (b : ℚ) + (M : ℚ) * (q_v : ℚ) = (c : ℚ) * (v : ℚ) := by
    have hmod : (c * v) % M = b := by
      have := congrArg ZMod.val (show ((c * v : ℕ) : ZMod M) = (b : ZMod M) by
        simp only [v, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
          ZMod.mul_inv_of_unit _ huM, one_mul])
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1)] at this
    exact_mod_cast (by rw [← hmod, Nat.mod_add_div] : b + M * q_v = c * v)
  have hp_ge1 : (p : ℝ) ^ (-(N : ℤ)) ≤ (p : ℝ) ^ (-(N : ℤ) + 1) :=
    zpow_le_zpow_right₀ (by exact_mod_cast hp.one_le) (by omega)
  have hMnorm : ‖(M : ℚ_[p])‖ = (p : ℝ) ^ (-(N : ℤ)) := by
    have hdn : ‖(d : ℚ_[p])‖ = 1 := (Padic.norm_natCast_eq_one_iff (p := p)).mpr hd.symm
    have hpn : ‖(p : ℚ_[p]) ^ N‖ = (p : ℝ) ^ (-(N : ℤ)) := by
      rw [norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
    simp only [M, Nat.cast_mul, Nat.cast_pow, norm_mul, hdn, one_mul, hpn]
  have hsplit_b : (n : K) * ((b % p ^ N : ℕ) : K) ^ (n - 1) *
        algebraMap ℚ K (klMazurMass M c (b : ZMod M)) -
      (M : K) ^ (n - 1) * (algebraMap ℚ K ((Polynomial.bernoulli n).eval ((b : ℚ) / M)) -
        (c : K) ^ n * algebraMap ℚ K ((Polynomial.bernoulli n).eval ((v : ℚ) / M))) =
      algebraMap ℚ_[p] K ((((n : ℚ) * (((b % p ^ N : ℕ) : ℚ) ^ (n - 1) - (b : ℚ) ^ (n - 1)) *
        klMazurMass M c (b : ZMod M)) : ℚ) : ℚ_[p]) +
      algebraMap ℚ_[p] K ((((n : ℚ) * (b : ℚ) ^ (n - 1) * klMazurMass M c (b : ZMod M) -
        (M : ℚ) ^ (n - 1) * ((Polynomial.bernoulli n).eval ((b : ℚ) / M) -
          (c : ℚ) ^ n * (Polynomial.bernoulli n).eval ((v : ℚ) / M))) : ℚ) : ℚ_[p]) := by
    rw [← map_add, ← Rat.cast_add, halg_rat]
    simp only [map_add, map_sub, map_mul, map_pow, map_natCast]; ring
  rw [hsplit_b]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_algebraMap', Rat.cast_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ((klMazurMass_props hp2 hcM).2.1 _)).trans ?_
    rw [Rat.cast_mul, norm_mul]
    have hn_le : ‖((n : ℚ) : ℚ_[p])‖ ≤ 1 := by
      rw [Rat.cast_natCast]; exact PadicInt.norm_le_one (n : ℤ_[p])
    refine (mul_le_of_le_one_left (norm_nonneg _) hn_le).trans ?_
    push_cast
    have hmod_le : ‖((b % p ^ N : ℕ) : ℚ_[p]) - (b : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
      have hdvd : ((b % p ^ N : ℕ) : ℤ) - (b : ℤ) = -((p : ℤ) ^ N * ((b / p ^ N : ℕ) : ℤ)) := by
        have hmd : ((b % p ^ N : ℕ) : ℤ) + (p : ℤ) ^ N * ((b / p ^ N : ℕ) : ℤ) = (b : ℤ) := by
          exact_mod_cast Nat.mod_add_div b (p ^ N)
        linarith
      have hq : ((b % p ^ N : ℕ) : ℚ_[p]) - (b : ℚ_[p]) =
          -((p : ℚ_[p]) ^ N * ((b / p ^ N : ℕ) : ℚ_[p])) := by exact_mod_cast hdvd
      rw [hq, norm_neg, norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
      exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _)
        (PadicInt.norm_le_one ((b / p ^ N : ℕ) : ℤ_[p]))
    exact ((norm_pow_sub_pow_le (PadicInt.norm_le_one ((b % p ^ N : ℕ) : ℤ_[p]))
      (PadicInt.norm_le_one (b : ℤ_[p])) (n - 1)).trans hmod_le).trans hp_ge1
  · rw [norm_algebraMap']
    have hbin : ∀ m : ℕ, 1 ≤ m → ((c : ℚ) * (v : ℚ)) ^ m - (b : ℚ) ^ m =
        ∑ j ∈ Ico 1 (m + 1), (m.choose j : ℚ) * (b : ℚ) ^ (m - j) * ((M : ℚ) * (q_v : ℚ)) ^ j :=
      fun m _ ↦ by
        rw [← hcv_eq, add_comm (b : ℚ), add_pow]
        have hsp : range (m + 1) = insert 0 (Ico 1 (m + 1)) := by
          ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, mul_one,
          add_sub_cancel_left]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hbin_n : (((b : ℚ) ^ n - ((c : ℚ) * (v : ℚ)) ^ n) / M) =
        -(n : ℚ) * (b : ℚ) ^ (n - 1) * (q_v : ℚ) -
        ∑ j ∈ Ico 2 (n + 1),
          (n.choose j : ℚ) * (b : ℚ) ^ (n - j) * (M : ℚ) ^ (j - 1) * (q_v : ℚ) ^ j := by
      rw [show (b : ℚ) ^ n - ((c : ℚ) * (v : ℚ)) ^ n =
            -(((c : ℚ) * (v : ℚ)) ^ n - (b : ℚ) ^ n) by ring, hbin n hn]
      have hsp : Ico 1 (n + 1) = insert 1 (Ico 2 (n + 1)) := by
        ext j; simp only [mem_Ico, mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp), neg_div, add_div, Finset.sum_div]
      simp only [Nat.choose_one_right, pow_one]
      have h1 : (n : ℚ) * (b : ℚ) ^ (n - 1) * ((M : ℚ) * (q_v : ℚ)) / M =
          (n : ℚ) * (b : ℚ) ^ (n - 1) * (q_v : ℚ) := by field_simp [hM0]
      have h2 : ∑ j ∈ Ico 2 (n + 1),
          (n.choose j : ℚ) * (b : ℚ) ^ (n - j) * ((M : ℚ) * (q_v : ℚ)) ^ j / M =
          ∑ j ∈ Ico 2 (n + 1),
            (n.choose j : ℚ) * (b : ℚ) ^ (n - j) * (M : ℚ) ^ (j - 1) * (q_v : ℚ) ^ j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj2 : 2 ≤ j := (mem_Ico.mp hj).1
          rw [mul_pow, show (M : ℚ) ^ j = (M : ℚ) ^ (j - 1) * M by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
          field_simp [hM0]
      rw [h1, h2]; ring
    have hdiff_id : (n : ℚ) * (b : ℚ) ^ (n - 1) * klMazurMass M c (b : ZMod M) -
        (M : ℚ) ^ (n - 1) * ((Polynomial.bernoulli n).eval ((b : ℚ) / M) -
          (c : ℚ) ^ n * (Polynomial.bernoulli n).eval ((v : ℚ) / M)) =
        (∑ j ∈ Ico 2 (n + 1),
          (n.choose j : ℚ) * (b : ℚ) ^ (n - j) * (M : ℚ) ^ (j - 1) * (q_v : ℚ) ^ j) -
        ((n : ℚ) * (c : ℚ) / 2) * (((c : ℚ) * (v : ℚ)) ^ (n - 1) - (b : ℚ) ^ (n - 1)) -
        ∑ j ∈ Ico 2 (n + 1), (n.choose j : ℚ) * bernoulli j * (M : ℚ) ^ (j - 1) *
          ((b : ℚ) ^ (n - j) - (c : ℚ) ^ n * (v : ℚ) ^ (n - j)) := by
      have hq_eq : (c * ((c : ZMod M)⁻¹ * (b : ZMod M)).val) / M = q_v := rfl
      rw [(klMazurMass_props hp2 hcM).1 (b : ZMod M), hq_eq, mul_sub ((M : ℚ) ^ (n - 1)),
        bernoulli_poly_expand n hn b M hM0, mul_left_comm ((M : ℚ) ^ (n - 1)),
        bernoulli_poly_expand n hn v M hM0, mul_add ((c : ℚ) ^ n), mul_sub ((c : ℚ) ^ n),
        mul_div_assoc',
        show (c : ℚ) ^ n * (v : ℚ) ^ n = ((c : ℚ) * (v : ℚ)) ^ n by rw [mul_pow],
        show (c : ℚ) ^ n * (((n : ℚ) / 2) * (v : ℚ) ^ (n - 1)) =
          ((n : ℚ) / 2) * ((c : ℚ) * ((c : ℚ) * (v : ℚ)) ^ (n - 1)) by
          rw [mul_pow, ← mul_assoc, mul_comm ((c : ℚ) ^ n) ((n : ℚ) / 2), mul_assoc ((n : ℚ) / 2),
            ← mul_assoc (c : ℚ), ← pow_succ', Nat.sub_add_cancel hn],
        Finset.mul_sum]
      have hsub_s : (∑ j ∈ Ico 2 (n + 1), (n.choose j : ℚ) * bernoulli j * (M : ℚ) ^ (j - 1) *
          (b : ℚ) ^ (n - j)) -
          (∑ j ∈ Ico 2 (n + 1), (c : ℚ) ^ n * ((n.choose j : ℚ) * bernoulli j *
            (M : ℚ) ^ (j - 1) * (v : ℚ) ^ (n - j))) =
          ∑ j ∈ Ico 2 (n + 1), (n.choose j : ℚ) * bernoulli j * (M : ℚ) ^ (j - 1) *
            ((b : ℚ) ^ (n - j) - (c : ℚ) ^ n * (v : ℚ) ^ (n - j)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linear_combination
        -hsub_s - (sub_div ((b : ℚ) ^ n) (((c : ℚ) * (v : ℚ)) ^ n) M).symm - hbin_n
    rw [hdiff_id, Rat.cast_sub, Rat.cast_sub]
    refine (ultra_sub_le _ _).trans (max_le ((ultra_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · rw [Rat.cast_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (zpow_nonneg (Nat.cast_nonneg p) _) fun j hj ↦ ?_
      have hj2 : 2 ≤ j := (mem_Ico.mp hj).1
      push_cast; rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hMnorm]
      have hpow_le : ((p : ℝ) ^ (-(N : ℤ))) ^ (j - 1) ≤ (p : ℝ) ^ (-(N : ℤ) + 1) := by
        rw [← zpow_natCast, ← zpow_mul]
        have hle_exp : (N : ℤ) ≤ (N : ℤ) * ((j - 1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.le_mul_of_pos_right N (by omega : 0 < j - 1)
        exact zpow_le_zpow_right₀ (by exact_mod_cast hp.one_le) (by linarith)
      calc _ ≤ 1 * 1 ^ (n - j) * (p : ℝ) ^ (-(N : ℤ) + 1) * 1 ^ j := by
            gcongr
            · exact PadicInt.norm_le_one (n.choose j : ℤ_[p])
            · exact PadicInt.norm_le_one (b : ℤ_[p])
            · exact PadicInt.norm_le_one (q_v : ℤ_[p])
        _ = _ := by simp
    · rw [Rat.cast_mul, norm_mul]
      have hhalf : ‖(((n : ℚ) * (c : ℚ) / 2 : ℚ) : ℚ_[p])‖ ≤ 1 := by
        push_cast; rw [norm_div, norm_mul, show (2 : ℚ_[p]) = ((2 : ℕ) : ℚ_[p]) by norm_num,
          (Padic.norm_natCast_eq_one_iff (p := p)).mpr (hp.coprime_iff_not_dvd.mpr fun hd' ↦
            hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd')), div_one]
        exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one (n : ℤ_[p]))).trans
          (PadicInt.norm_le_one (c : ℤ_[p]))
      refine (mul_le_of_le_one_left (norm_nonneg _) hhalf).trans ?_
      rcases Nat.eq_zero_or_pos (n - 1) with hn1 | hn1
      · rw [hn1]; simp [zpow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
      · rw [hbin (n - 1) hn1, Rat.cast_sum]
        refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
          (zpow_nonneg (Nat.cast_nonneg p) _) fun j hj ↦ ?_).trans hp_ge1
        have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
        push_cast; rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, hMnorm]
        have hpj : ((p : ℝ) ^ (-(N : ℤ)) * ‖(q_v : ℚ_[p])‖) ^ j ≤ (p : ℝ) ^ (-(N : ℤ)) := by
          have h1 : (p : ℝ) ^ (-(N : ℤ)) * ‖(q_v : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(N : ℤ)) :=
            mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _)
              (PadicInt.norm_le_one (q_v : ℤ_[p]))
          exact (pow_le_pow_left₀ (by positivity) h1 j).trans
            (pow_le_of_le_one (zpow_nonneg (Nat.cast_nonneg p) _)
              (zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.one_le) (by omega)) (by omega))
        calc _ ≤ 1 * 1 ^ (n - 1 - j) * (p : ℝ) ^ (-(N : ℤ)) := by
              gcongr
              · exact PadicInt.norm_le_one ((n - 1).choose j : ℤ_[p])
              · exact PadicInt.norm_le_one (b : ℤ_[p])
          _ = _ := by simp
    · rw [Rat.cast_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (zpow_nonneg (Nat.cast_nonneg p) _) fun j hj ↦ ?_
      have hj2 : 2 ≤ j := (mem_Ico.mp hj).1
      push_cast; rw [norm_mul, norm_mul, norm_mul, norm_pow, hMnorm]
      have hpow_le : ((p : ℝ) ^ (-(N : ℤ))) ^ (j - 1) ≤ (p : ℝ) ^ (-(N : ℤ)) := by
        rw [← zpow_natCast, ← zpow_mul]
        have hle_exp : (N : ℤ) ≤ (N : ℤ) * ((j - 1 : ℕ) : ℤ) := by
          exact_mod_cast Nat.le_mul_of_pos_right N (by omega : 0 < j - 1)
        exact zpow_le_zpow_right₀ (by exact_mod_cast hp.one_le) (by linarith)
      have hrest : ‖(b : ℚ_[p]) ^ (n - j) - (c : ℚ_[p]) ^ n * (v : ℚ_[p]) ^ (n - j)‖ ≤ 1 :=
        (ultra_sub_le _ _).trans (max_le
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one (b : ℤ_[p])))
          (by
            rw [norm_mul, norm_pow, norm_pow]
            exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
              (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one (c : ℤ_[p])))).trans
                (pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one (v : ℤ_[p])))))
      calc _ ≤ 1 * (p : ℝ) * (p : ℝ) ^ (-(N : ℤ)) * 1 := by
            gcongr
            · exact PadicInt.norm_le_one (n.choose j : ℤ_[p])
            · exact klBernoulli_norm_le_p p j
        _ = (p : ℝ) ^ (-(N : ℤ) + 1) := by
            rw [one_mul, mul_one, mul_comm, zpow_add₀ (by exact_mod_cast hp.ne_zero), zpow_one]


end RegularizedMoment

/-! ### 2. Kubota–Leopoldt $L_p(s, \chi)$, Interpolation, Residue, and Congruences -/

section KubotaLeopoldt

/-- **Kubota–Leopoldt $p$-adic Dirichlet $L$-function $L_p(s, \chi)$** for an odd prime $p$ and
a Dirichlet character $\chi$ of modulus $d p$ ($\gcd(d, p) = 1$, $\chi$ valued in $\mathcal{O}_K$),
defined via the Iwasawa power series
$G_{\chi, 1 + d p}(T) \in \mathcal{O}_K\llbracket T \rrbracket$:
$$L_p(s, \chi) = \frac{G_{\chi, 1 + d p}((1 + p)^s - 1)}{1 - (1 + d p)^{1 - s}}.$$ -/
def klPadicL (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter K (d * p)) (hχ_int : ∀ x, ‖χ x‖ ≤ 1) (s : ℤ_[p]) : K :=
  let c := 1 + d * p
  have hcd : Nat.Coprime c d := by simp [c, mul_comm, Nat.coprime_comm]
  have hcp : Nat.Coprime c p := by simp [c, Nat.coprime_comm]
  klSeriesEval (klIwasawaRegSeries p hp2 χ hχ_int hcd hcp)
    (algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p])) /
    klSeriesEval (klSmoothingSeries p hp2 χ hχ_int c)
      (algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]))

/-- **Kubota–Leopoldt $p$-adic zeta function $L_p(s, \mathbf{1})$** ($p$ odd, $d = 1$). -/
def klPadicZeta (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (s : ℤ_[p]) : ℚ_[p] :=
  klPadicL (K := ℚ_[p]) p hp2 (d := 1) (1 : DirichletCharacter ℚ_[p] (1 * p))
    (fun x ↦ by
      by_cases h : IsUnit x
      · simp [MulChar.one_apply h]
      · simp [MulChar.map_nonunit _ h]) s

/-- Unfolding formula for the Kubota–Leopoldt $p$-adic $L$-function $L_p(s, \chi)$. -/
theorem klPadicL_eq (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter K (d * p)) (hχ_int : ∀ x, ‖χ x‖ ≤ 1) (s : ℤ_[p]) :
    let c := 1 + d * p
    let hcd : Nat.Coprime c d := by simp [c, mul_comm, Nat.coprime_comm]
    let hcp : Nat.Coprime c p := by simp [c, Nat.coprime_comm]
    klPadicL p hp2 χ hχ_int s =
      klSeriesEval (klIwasawaRegSeries p hp2 χ hχ_int hcd hcp)
        (algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p])) /
      klSeriesEval (klSmoothingSeries p hp2 χ hχ_int c)
        (algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p])) := by
  unfold klPadicL; rfl

/-- Unfolding formula for the Kubota–Leopoldt $p$-adic zeta function $L_p(s, \mathbf{1})$. -/
theorem klPadicZeta_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (s : ℤ_[p]) :
    klPadicZeta p hp2 s =
      klPadicL (K := ℚ_[p]) p hp2 (d := 1) (1 : DirichletCharacter ℚ_[p] (1 * p))
        (fun x ↦ by
          by_cases h : IsUnit x
          · simp [MulChar.one_apply h]
          · simp [MulChar.map_nonunit _ h]) s := by
  unfold klPadicZeta; rfl

/-- **Exact Interpolation at Non-Positive Integers ($1 - n$, $n \ge 1$) with Euler-Factor Removal**:
for every odd prime $p$, $d \ge 1$ with $\gcd(d, p) = 1$, character $\chi$ of modulus $d p$
valued in $\mathcal{O}_K$, and $n \ge 1$:
1. $L_p(1 - n, \chi) = -(1 - (\chi \omega^{-n})(p) p^{n - 1}) B_{n, \chi \omega^{-n}} / n$.
2. When $\chi$ is lifted from a character $\chi_0$ of modulus $d$ and $(p - 1) \mid n$,
   $L_p(1 - n, \chi) = -(1 - \chi_0(p) p^{n - 1}) B_{n, \chi_0} / n$.
3. When $\|1 - \chi(c)\| = 1$ ($\gcd(c, d p) = 1$), $L_p(s, \chi) = G_\chi((1 + p)^s - 1)$
   for all $s \in \mathbb{Z}_p \setminus \{1\}$ with
   $G_\chi \in \mathcal{O}_K\llbracket T \rrbracket$. -/
theorem klPadicL_interp_and_iwasawa {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K] (hp2 : p ≠ 2)
    {d : ℕ} [NeZero d] (hd : Nat.Coprime d p) (χ : DirichletCharacter K (d * p))
    (hχ_int : ∀ x, ‖χ x‖ ≤ 1) :
    let ωK : DirichletCharacter K (d * p) :=
      DirichletCharacter.changeLevel (dvd_mul_left p d)
        ((klTeichmullerDirichlet p hp2).ringHomComp
          ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom))
    (∀ {n : ℕ}, 1 ≤ n →
      klPadicL p hp2 χ hχ_int (1 - (n : ℤ_[p])) =
        -(1 - (χ * ωK ^ (-(n : ℤ))) (p : ZMod (d * p)) * (p : K) ^ (n - 1)) *
          (klGenBernoulli n (χ * ωK ^ (-(n : ℤ))) / (n : K))) ∧
    (∀ (χ₀ : DirichletCharacter K d) (_ : χ = DirichletCharacter.changeLevel (dvd_mul_right d p) χ₀)
      {n : ℕ}, 1 ≤ n → p - 1 ∣ n →
      klPadicL p hp2 χ hχ_int (1 - (n : ℤ_[p])) =
        -(1 - χ₀ (p : ZMod d) * (p : K) ^ (n - 1)) * (klGenBernoulli n χ₀ / (n : K))) ∧
    (∀ {c : ℕ} (hcd : Nat.Coprime c d) (hcp : Nat.Coprime c p)
      (h1χ : ‖1 - χ (c : ZMod (d * p))‖ = 1) (s : ℤ_[p]), s ≠ 1 →
      klPadicL p hp2 χ hχ_int s =
        klSeriesEval (klIwasawaSeries p hp2 χ hχ_int hcd hcp h1χ)
          (algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]))) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (d * p) := ⟨mul_ne_zero (NeZero.ne d) hp.ne_zero⟩
  intro ωK
  let c₀ := 1 + d * p
  have hcd₀ : Nat.Coprime c₀ d := by simp [c₀, mul_comm, Nat.coprime_comm]
  have hcp₀ : Nat.Coprime c₀ p := by simp [c₀, Nat.coprime_comm]
  have hηp : ∀ n : ℕ, (χ * ωK ^ (-(n : ℤ))) (p : ZMod (d * p)) = 0 := fun n ↦
    MulChar.map_nonunit _ (by
      rw [ZMod.isUnit_iff_coprime]
      exact fun hc ↦ hp.not_dvd_one (hc.symm ▸ Nat.dvd_gcd (dvd_mul_left p d) dvd_rfl))
  have hinterp : ∀ {n : ℕ}, 1 ≤ n → klPadicL p hp2 χ hχ_int (1 - (n : ℤ_[p])) =
      -(1 - (χ * ωK ^ (-(n : ℤ))) (p : ZMod (d * p)) * (p : K) ^ (n - 1)) *
        (klGenBernoulli n (χ * ωK ^ (-(n : ℤ))) / (n : K)) := fun {n} hn ↦ by
    unfold klPadicL
    change klSeriesEval (klIwasawaRegSeries p hp2 χ hχ_int hcd₀ hcp₀) _ /
      klSeriesEval (klSmoothingSeries p hp2 χ hχ_int c₀) _ = _
    rw [klIwasawaRegSeries_moment hp2 hd χ hχ_int hcd₀ hcp₀ hn,
      (klIwasawaSeries_eval_and_unit hp2 χ hχ_int hcd₀ hcp₀).2.1 (1 - (n : ℤ_[p])),
      sub_sub_cancel, hηp n, zero_mul, sub_zero, neg_mul, neg_one_mul]
    have hden_ne : (1 - χ (c₀ : ZMod (d * p)) *
        algebraMap ℚ_[p] K ((klPadicPow p (klDiamond p hp2 (c₀ : ℤ_[p])) (n : ℤ_[p]) : ℤ_[p]) :
          ℚ_[p])) ≠ 0 := by
      have hc₀_mod : (c₀ : ZMod (d * p)) = 1 := by simp [c₀]
      have hc₀_lt : ‖(c₀ : ℤ_[p]) - 1‖ < 1 := by
        rw [show (c₀ : ℤ_[p]) - 1 = (d : ℤ_[p]) * (p : ℤ_[p]) by simp [c₀], norm_mul,
          PadicInt.norm_p]
        exact (mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg p))
          (PadicInt.norm_le_one _)).trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
      rw [hc₀_mod, map_one, one_mul, (klDiamond_props hp2).2.2.2.1 hc₀_lt,
        (klPadicPow_props hp2 (norm_le_p_inv_of_lt_one hc₀_lt)).2.1 n]
      intro h0
      have h1 : (c₀ : K) ^ n = 1 := by
        have : algebraMap ℚ_[p] K (((c₀ : ℤ_[p]) ^ n : ℤ_[p]) : ℚ_[p]) = (c₀ : K) ^ n := by simp
        rw [this] at h0; linear_combination -h0
      have h2 : (c₀ : ℚ) ^ n = 1 := Rat.cast_injective (by
        have := (algebraMap ℚ_[p] K).injective (by simpa using h1 :
          algebraMap ℚ_[p] K ((c₀ : ℚ_[p]) ^ n) = algebraMap ℚ_[p] K 1)
        simpa using this)
      have hc₀_gt : (1 : ℚ) < (c₀ : ℚ) := by
        exact_mod_cast (show 1 < c₀ by
          have hd0 := NeZero.pos d; have hp1 := hp.one_lt; change 1 < 1 + d * p; nlinarith)
      have hgt : (1 : ℚ) < (c₀ : ℚ) ^ n := one_lt_pow₀ hc₀_gt (by omega)
      linarith
    rw [neg_div, mul_div_cancel_left₀ _ hden_ne]
  refine ⟨hinterp, fun χ₀ hχ₀ {n} hn hdiv ↦ ?_, fun {c} hcd hcp h1χ s hs1 ↦ ?_⟩
  · have hωn : ωK ^ (-(n : ℤ)) = 1 := by
      ext a
      rw [MulChar.one_apply a.isUnit, zpow_neg, zpow_natCast, MulChar.inv_apply_eq_inv',
        MulChar.pow_apply_coe]
      have hne : ωK a ≠ 0 := MulChar.apply_ne_zero_iff.mpr a.isUnit
      have hwp : (ωK a) ^ p = ωK a := by
        have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd
          ((klTeichmullerDirichlet p hp2).ringHomComp
            ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom))
          (dvd_mul_left p d) a
        change (DirichletCharacter.changeLevel (dvd_mul_left p d) _ a) ^ p = _
        rw [h1]
        change (algebraMap ℚ_[p] K ((klTeichmullerDirichlet p hp2 _ : ℤ_[p]) : ℚ_[p])) ^ p =
          algebraMap ℚ_[p] K ((klTeichmullerDirichlet p hp2 _ : ℤ_[p]) : ℚ_[p])
        simp only [← map_pow, ← PadicInt.coe_pow, klTeichmullerDirichlet_apply]
        exact congrArg (fun z : ℤ_[p] ↦ algebraMap ℚ_[p] K (z : ℚ_[p]))
          ((klTeichmuller_props hp2).1 _).1
      have hw1 : (ωK a) ^ (p - 1) = 1 :=
        mul_right_cancel₀ hne (by rw [one_mul, ← pow_succ, Nat.sub_add_cancel hp.one_le, hwp])
      obtain ⟨k, rfl⟩ := hdiv
      rw [pow_mul, hw1, one_pow, inv_one]
    rw [hinterp hn, hηp n, zero_mul, sub_zero, hωn, mul_one, hχ₀]
    have hcl := klGenBernoulli_changeLevel_prime_pow (p := p) (M := d) (r := 1) hn le_rfl χ₀
    have htr : ∀ (N₁ N₂ : ℕ) (_ : N₁ = N₂) (h1 : d ∣ N₁) (h2 : d ∣ N₂),
        klGenBernoulli n (DirichletCharacter.changeLevel h1 χ₀) =
        klGenBernoulli n (DirichletCharacter.changeLevel h2 χ₀) := by
      rintro N₁ _ rfl _ _; rfl
    rw [(htr _ _ (by rw [pow_one]) (dvd_mul_right d p) (dvd_mul_right d (p ^ 1))).trans hcl]
    ring
  · have hu : ‖klTopoGen p - 1‖ ≤ (p : ℝ)⁻¹ := by rw [klTopoGen_sub_one, PadicInt.norm_p]
    have ht_lt : ∀ z : ℤ_[p],
        ‖algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) z - 1 : ℤ_[p]) : ℚ_[p])‖ < 1 :=
      fun z ↦ by
        rw [norm_algebraMap', PadicInt.norm_coe]
        have h := (klPadicPow_props hp2 hu).2.2.2 z 0
        rw [show klPadicPow p (klTopoGen p) 0 = 1 by
          simpa using (klPadicPow_props hp2 hu).2.1 0, sub_zero] at h
        exact (h.trans (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p))
          (PadicInt.norm_le_one z))).trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    have hG_eq : ∀ {n : ℕ}, 1 ≤ n →
        klSeriesEval (klIwasawaSeries p hp2 χ hχ_int hcd hcp h1χ)
          (algebraMap ℚ_[p] K
            ((klPadicPow p (klTopoGen p) (1 - (n : ℤ_[p])) - 1 : ℤ_[p]) : ℚ_[p])) =
        -(klGenBernoulli n (χ * ωK ^ (-(n : ℤ))) / (n : K)) := fun {n} hn ↦ by
      have hprod_id := klIwasawaSeries_mul hp2 χ hχ_int hcd hcp h1χ
      have hev := congrArg (fun F ↦ klSeriesEval F
          (algebraMap ℚ_[p] K
            ((klPadicPow p (klTopoGen p) (1 - (n : ℤ_[p])) - 1 : ℤ_[p]) : ℚ_[p]))) hprod_id
      rw [(klSeriesEval_props _ _).2.2.1 (ht_lt _),
        (klIwasawaSeries_eval_and_unit hp2 χ hχ_int hcd hcp).2.1, sub_sub_cancel,
        klIwasawaRegSeries_moment hp2 hd χ hχ_int hcd hcp hn] at hev
      have hfac_ne : (1 - χ (c : ZMod (d * p)) *
          algebraMap ℚ_[p] K
            ((klPadicPow p (klDiamond p hp2 (c : ℤ_[p])) (n : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) ≠ 0 := by
        have hc1 : ‖(c : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr hcp.symm
        have hlt : ‖klPadicPow p (klDiamond p hp2 (c : ℤ_[p])) (n : ℤ_[p]) - 1‖ < 1 := by
          have h := (klPadicPow_props hp2 ((klDiamond_props hp2).2.1 hc1)).2.2.2 (n : ℤ_[p]) 0
          rw [show klPadicPow p (klDiamond p hp2 (c : ℤ_[p])) 0 = 1 by
            simpa using (klPadicPow_props hp2 ((klDiamond_props hp2).2.1 hc1)).2.1 0, sub_zero] at h
          exact (h.trans (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p))
            (PadicInt.norm_le_one _))).trans_lt
              (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
        have hnorm1 : ‖1 - χ (c : ZMod (d * p)) *
            algebraMap ℚ_[p] K
              ((klPadicPow p (klDiamond p hp2 (c : ℤ_[p])) (n : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ = 1 := by
          rw [show 1 - χ (c : ZMod (d * p)) * algebraMap ℚ_[p] K
                ((klPadicPow p (klDiamond p hp2 (c : ℤ_[p])) (n : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) =
              (1 - χ (c : ZMod (d * p))) + -(χ (c : ZMod (d * p)) *
                algebraMap ℚ_[p] K
                  ((klPadicPow p (klDiamond p hp2 (c : ℤ_[p])) (n : ℤ_[p]) - 1 : ℤ_[p]) :
                    ℚ_[p])) by
                simp only [PadicInt.coe_sub, PadicInt.coe_one, map_sub, map_one]; ring]
          have h2lt : ‖-(χ (c : ZMod (d * p)) * algebraMap ℚ_[p] K
              ((klPadicPow p (klDiamond p hp2 (c : ℤ_[p])) (n : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]))‖ <
              1 := by
            rw [norm_neg, norm_mul, norm_algebraMap', PadicInt.norm_coe]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_int _)).trans_lt hlt
          rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1χ]; exact h2lt.ne'),
            h1χ, max_eq_left h2lt.le]
        intro h0; rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
      apply mul_left_cancel₀ hfac_ne; rw [hev]; ring
    have hcont_t : Continuous (fun z : ℤ_[p] ↦
        algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) z - 1 : ℤ_[p]) : ℚ_[p])) :=
      (continuous_algebraMap ℚ_[p] K).comp (padicInt_continuous_coe.comp
        ((klPadicPow_props hp2 hu).1.sub continuous_const))
    have hc1 : Continuous (fun z : ℤ_[p] ↦
        klSeriesEval (klIwasawaRegSeries p hp2 χ hχ_int hcd₀ hcp₀)
          (algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) (1 - z) - 1 : ℤ_[p]) : ℚ_[p]))) :=
      (klSeriesEval_props 1 _).2.2.2.comp_continuous
        (hcont_t.comp (continuous_const.sub continuous_id)) fun z ↦ ht_lt (1 - z)
    have hc2 : Continuous (fun z : ℤ_[p] ↦
        klSeriesEval (klSmoothingSeries p hp2 χ hχ_int c₀)
          (algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) (1 - z) - 1 : ℤ_[p]) : ℚ_[p])) *
        klSeriesEval (klIwasawaSeries p hp2 χ hχ_int hcd hcp h1χ)
          (algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) (1 - z) - 1 : ℤ_[p]) : ℚ_[p]))) :=
      ((klSeriesEval_props 1 _).2.2.2.comp_continuous
        (hcont_t.comp (continuous_const.sub continuous_id)) fun z ↦ ht_lt (1 - z)).mul
      ((klSeriesEval_props 1 _).2.2.2.comp_continuous
        (hcont_t.comp (continuous_const.sub continuous_id)) fun z ↦ ht_lt (1 - z))
    have hdense_pos : DenseRange (fun m : ℕ ↦ ((m + 1 : ℕ) : ℤ_[p])) := by
      have h1 : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℤ_[p])) =
          (Homeomorph.addRight (1 : ℤ_[p])) ∘ (Nat.cast : ℕ → ℤ_[p]) := by ext m; simp
      rw [h1, denseRange_iff_closure_range, Set.range_comp,
        ← Homeomorph.image_closure (Homeomorph.addRight (1 : ℤ_[p])),
        PadicInt.denseRange_natCast.closure_eq, Set.image_univ, Homeomorph.range_coe]
    have hmul_all := congrFun (hc1.ext_on hdense_pos hc2 (by
      rintro _ ⟨m, rfl⟩
      dsimp only
      rw [klIwasawaRegSeries_moment hp2 hd χ hχ_int hcd₀ hcp₀ (Nat.succ_pos m),
        (klIwasawaSeries_eval_and_unit hp2 χ hχ_int hcd₀ hcp₀).2.1, sub_sub_cancel,
        hG_eq (Nat.succ_pos m)]; ring)) (1 - s)
    simp only [sub_sub_cancel] at hmul_all
    have hden_ne : klSeriesEval (klSmoothingSeries p hp2 χ hχ_int c₀)
        (algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p])) ≠ 0 := by
      rw [(klIwasawaSeries_eval_and_unit hp2 χ hχ_int hcd₀ hcp₀).2.1]
      have hc₀_mod : (c₀ : ZMod (d * p)) = 1 := by simp [c₀]
      have hc₀_lt : ‖(c₀ : ℤ_[p]) - 1‖ < 1 := by
        rw [show (c₀ : ℤ_[p]) - 1 = (d : ℤ_[p]) * (p : ℤ_[p]) by simp [c₀], norm_mul,
          PadicInt.norm_p]
        exact (mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg p))
          (PadicInt.norm_le_one _)).trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
      rw [hc₀_mod, map_one, one_mul, (klDiamond_props hp2).2.2.2.1 hc₀_lt]
      intro h0
      have h1 : klPadicPow p (c₀ : ℤ_[p]) (1 - s) = 1 :=
        PadicInt.coe_inj.mp ((algebraMap ℚ_[p] K).injective (by
          rw [PadicInt.coe_one, map_one]; linear_combination -h0))
      have hlog := congrArg (klPadicLogUnit p) h1
      rw [(klPadicLogUnit_props hp2).2.2.2.2 (norm_le_p_inv_of_lt_one hc₀_lt),
        klPadicLogUnit_one] at hlog
      have hlog_ne : klPadicLogUnit p (c₀ : ℤ_[p]) ≠ 0 := fun hl0 ↦ by
        have hn := (klPadicLogUnit_props hp2).1 (norm_le_p_inv_of_lt_one hc₀_lt)
        rw [hl0, norm_zero] at hn
        have hc01 : (c₀ : ℤ_[p]) ≠ 1 := by
          intro he
          have : ((d * p : ℕ) : ℤ_[p]) = 0 := by
            have : (1 : ℤ_[p]) + ((d * p : ℕ) : ℤ_[p]) = 1 := by simpa [c₀] using he
            linear_combination this
          exact Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne d) hp.ne_zero) this
        exact sub_ne_zero.mpr hc01 (norm_eq_zero.mp hn.symm)
      exact sub_ne_zero.mpr hs1.symm
        (PadicInt.coe_inj.mp ((mul_eq_zero.mp hlog).resolve_right hlog_ne))
    unfold klPadicL
    change klSeriesEval (klIwasawaRegSeries p hp2 χ hχ_int hcd₀ hcp₀) _ /
      klSeriesEval (klSmoothingSeries p hp2 χ hχ_int c₀) _ = _
    rw [hmul_all, mul_div_cancel_left₀ _ hden_ne]

/-- **Residue Formula at $s = 1$ for $L_p(s, \mathbf{1})$**: for every odd prime $p$,
$$\lim_{s \to 1} (s - 1)\, L_p(s, \mathbf{1}) = 1 - \frac{1}{p}.$$ -/
theorem klPadicZeta_residue_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Tendsto (fun s : ℤ_[p] ↦ ((s - 1 : ℤ_[p]) : ℚ_[p]) * klPadicZeta p hp2 s)
      (𝓝[≠] (1 : ℤ_[p])) (𝓝 (1 - (p : ℚ_[p])⁻¹)) := by
  have hp : p.Prime := Fact.out
  have hu : ‖klTopoGen p - 1‖ ≤ (p : ℝ)⁻¹ := by rw [klTopoGen_sub_one, PadicInt.norm_p]
  have hu_lt : ‖klTopoGen p - 1‖ < 1 :=
    hu.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  have hcd : Nat.Coprime (1 + 1 * p) 1 := Nat.coprime_one_right _
  have hcp : Nat.Coprime (1 + 1 * p) p := by simp [Nat.coprime_comm]
  let h1i : ∀ x : ZMod (1 * p), ‖(1 : DirichletCharacter ℚ_[p] (1 * p)) x‖ ≤ 1 := fun x ↦ by
    by_cases h : IsUnit x
    · simp [MulChar.one_apply h]
    · simp [MulChar.map_nonunit _ h]
  let G := klIwasawaRegSeries p hp2 (d := 1) (1 : DirichletCharacter ℚ_[p] (1 * p)) h1i hcd hcp
  have hlog_ne : klPadicLogUnit p (klTopoGen p) ≠ 0 := fun h0 ↦ by
    have hn := (klPadicLogUnit_props hp2).1 hu
    rw [h0, norm_zero, klTopoGen_sub_one, PadicInt.norm_p] at hn
    exact (inv_ne_zero (by exact_mod_cast hp.ne_zero)) hn.symm
  have hlim_G : Tendsto (fun s : ℤ_[p] ↦
      klSeriesEval G ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]))
      (𝓝[≠] (1 : ℤ_[p])) (𝓝 (klSeriesEval G (p : ℚ_[p]))) := by
    have hcont : Continuous (fun s : ℤ_[p] ↦
        klSeriesEval G ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p])) :=
      (klSeriesEval_props G G).2.2.2.comp_continuous
        (padicInt_continuous_coe.comp ((klPadicPow_props hp2 hu).1.sub continuous_const))
        fun s ↦ by
          rw [Set.mem_ofPred_eq, PadicInt.norm_coe]
          have h := (klPadicPow_props hp2 hu).2.2.2 s 0
          rw [show klPadicPow p (klTopoGen p) 0 = 1 by
            simpa using (klPadicPow_props hp2 hu).2.1 0, sub_zero] at h
          exact (h.trans (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p))
            (PadicInt.norm_le_one s))).trans_lt
              (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    have h1 : klSeriesEval G ((klPadicPow p (klTopoGen p) 1 - 1 : ℤ_[p]) : ℚ_[p]) =
        klSeriesEval G (p : ℚ_[p]) := by
      have := congrArg (· - 1) ((klPadicPow_props hp2 hu).2.1 1)
      simp only [Nat.cast_one, pow_one, klTopoGen_sub_one] at this; rw [this]; rfl
    rw [← h1]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_den : Tendsto (fun s : ℤ_[p] ↦
      klSeriesEval
        (klSmoothingSeries p hp2 (d := 1) (1 : DirichletCharacter ℚ_[p] (1 * p)) h1i (1 + 1 * p))
        ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]) / ((s - 1 : ℤ_[p]) : ℚ_[p]))
      (𝓝[≠] (1 : ℤ_[p])) (𝓝 (klPadicLogUnit p (klTopoGen p))) := by
    have hmap : Tendsto (fun s : ℤ_[p] ↦ (1 - s : ℤ_[p]))
        (𝓝[≠] (1 : ℤ_[p])) (𝓝[≠] (0 : ℤ_[p])) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        rw [← sub_self (1 : ℤ_[p])]
        exact (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hs ↦
          sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs).symm⟩
    refine (((klPadicLogUnit_props hp2).2.1 hu).comp hmap).congr'
      (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    have hs0 : ((s - 1 : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
      mt PadicInt.coe_eq_zero.mp (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs))
    have hev := (klIwasawaSeries_eval_and_unit (K := ℚ_[p]) hp2 (d := 1)
      (1 : DirichletCharacter ℚ_[p] (1 * p)) h1i hcd hcp).2.1 s
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hev
    change _ / _ = _ / _
    rw [hev]
    have h1p : ((1 + 1 * p : ℕ) : ZMod (1 * p)) = 1 := by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
    have hd1 : klDiamond p hp2 ((1 + 1 * p : ℕ) : ℤ_[p]) = klTopoGen p := by
      have htg : ((1 + 1 * p : ℕ) : ℤ_[p]) = klTopoGen p := by
        have h := klTopoGen_sub_one p; push_cast; linear_combination -h
      rw [htg]; exact (klDiamond_props hp2).2.2.2.1 hu_lt
    rw [h1p, map_one, one_mul, hd1]
    simp only [PadicInt.coe_sub, PadicInt.coe_one]
    have hs10 : ((s : ℚ_[p]) - 1) ≠ 0 := by rwa [PadicInt.coe_sub, PadicInt.coe_one] at hs0
    have h1s0 : (1 - (s : ℚ_[p])) ≠ 0 := fun h ↦ hs10 (by linear_combination -h)
    field_simp [h1s0, hs10]; ring
  have hlim_prod : Tendsto (fun s : ℤ_[p] ↦ ((s - 1 : ℤ_[p]) : ℚ_[p]) * klPadicZeta p hp2 s)
      (𝓝[≠] (1 : ℤ_[p])) (𝓝 (klSeriesEval G (p : ℚ_[p]) / klPadicLogUnit p (klTopoGen p))) := by
    refine (hlim_G.div hlim_den hlog_ne).congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    have hs0 : ((s - 1 : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
      mt PadicInt.coe_eq_zero.mp (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs))
    unfold klPadicZeta klPadicL
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    change klSeriesEval G _ / (_ / _) = _ * (klSeriesEval G _ / _)
    field_simp [hs0]
  let seq : ℕ → ℤ_[p] := fun k ↦ 1 - (((p - 1) * p ^ (k + 1) : ℕ) : ℤ_[p])
  have hseq_t : Tendsto seq atTop (𝓝[≠] (1 : ℤ_[p])) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K, hK⟩ := PadicInt.exists_pow_neg_lt (p := p) hε
      refine ⟨K, fun k hk ↦ ?_⟩
      simp only [dist_eq_norm, seq, sub_sub_cancel_left, norm_neg, Nat.cast_mul, Nat.cast_pow,
        norm_mul, PadicInt.norm_p_pow]
      exact ((mul_le_of_le_one_left (zpow_nonneg (Nat.cast_nonneg p) _)
        (PadicInt.norm_le_one _)).trans
        (zpow_le_zpow_right₀ (by exact_mod_cast hp.one_le) (by omega))).trans_lt hK,
      Eventually.of_forall fun k h1 ↦ by
        simp only [Set.mem_singleton_iff, seq] at h1
        have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
        exact Nat.cast_ne_zero.mpr (mul_ne_zero hp1 (pow_ne_zero _ hp.ne_zero))
          (show (((p - 1) * p ^ (k + 1) : ℕ) : ℤ_[p]) = 0 by linear_combination -h1)⟩
  have hseq_lim : Tendsto (fun k ↦ ((seq k - 1 : ℤ_[p]) : ℚ_[p]) * klPadicZeta p hp2 (seq k))
      atTop (𝓝 (1 - (p : ℚ_[p])⁻¹)) := by
    have hval : ∀ k : ℕ, ((seq k - 1 : ℤ_[p]) : ℚ_[p]) * klPadicZeta p hp2 (seq k) =
        (1 - (p : ℚ_[p]) ^ ((p - 1) * p ^ (k + 1) - 1)) *
          (bernoulli ((p - 1) * p ^ (k + 1)) : ℚ_[p]) := fun k ↦ by
      set n := (p - 1) * p ^ (k + 1)
      have hp1 : 0 < p - 1 := by have := hp.two_le; omega
      have hn : 1 ≤ n := Nat.mul_pos hp1 (pow_pos hp.pos _)
      have hinterp := (klPadicL_interp_and_iwasawa (K := ℚ_[p]) hp2 (d := 1)
        (Nat.coprime_one_left p) (1 : DirichletCharacter ℚ_[p] (1 * p)) h1i).2.1
        (1 : DirichletCharacter ℚ_[p] 1) (by simp) hn (dvd_mul_right (p - 1) _)
      have hBm1 : klGenBernoulli n (1 : DirichletCharacter ℚ_[p] 1) = (bernoulli n : ℚ_[p]) := by
        simp only [klGenBernoulli_eq, Nat.cast_one, one_pow, one_mul, range_one, sum_singleton,
          Nat.cast_zero, zero_div, Polynomial.bernoulli_eval_zero, eq_ratCast]
        rw [Subsingleton.elim (0 : ZMod 1) (1 : ZMod 1), map_one, one_mul]
      have hp1' : (1 : DirichletCharacter ℚ_[p] 1) (p : ZMod 1) = 1 := by
        rw [Subsingleton.elim (p : ZMod 1) (1 : ZMod 1), map_one]
      rw [hBm1, hp1'] at hinterp
      rw [show (1 : ℚ_[p]) * (p : ℚ_[p]) ^ (n - 1) = (p : ℚ_[p]) ^ (n - 1) by
        rw [one_mul]] at hinterp
      have hn0 : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      change ((seq k - 1 : ℤ_[p]) : ℚ_[p]) * klPadicL p hp2 (d := 1) _ _ _ = _
      rw [hinterp]; simp only [seq, sub_sub_cancel_left, PadicInt.coe_neg, PadicInt.coe_natCast]
      field_simp [hn0]; ring
    simp_rw [hval]
    have hB_lim : Tendsto (fun k ↦ (bernoulli ((p - 1) * p ^ (k + 1)) : ℚ_[p]))
        atTop (𝓝 (1 - (p : ℚ_[p])⁻¹)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K, hK⟩ := PadicInt.exists_pow_neg_lt (p := p) hε
      refine ⟨K, fun k hk ↦ ?_⟩; rw [dist_eq_norm]
      exact ((klBernoulli_tendsto_one_sub_inv_p hp2 (k + 1) (by omega)).trans
        (zpow_le_zpow_right₀ (by exact_mod_cast hp.one_le) (by omega))).trans_lt hK
    have hp_lim : Tendsto (fun k ↦ (1 : ℚ_[p]) - (p : ℚ_[p]) ^ ((p - 1) * p ^ (k + 1) - 1))
        atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub (by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p))
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)))
      rw [norm_pow, Padic.norm_p]
      refine pow_le_pow_of_le_one (inv_nonneg.mpr (Nat.cast_nonneg p))
        (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)) ?_
      have hkp := Nat.le_of_lt (Nat.lt_pow_self hp.one_lt (n := k + 1))
      have hp2' : 2 ≤ p - 1 := by have := hp.two_le; omega
      have hmul : 2 * (k + 1) ≤ (p - 1) * p ^ (k + 1) := Nat.mul_le_mul hp2' hkp
      omega)
    simpa using hp_lim.mul hB_lim
  rwa [tendsto_nhds_unique (hlim_prod.comp hseq_t) hseq_lim] at hlim_prod

/-- **Functional Congruence $\pmod{p^{k + 1}}$**: for every odd prime $p$, $d \ge 1$ with
$\gcd(d, p) = 1$, character $\chi$ of modulus $d p$ valued in $\mathcal{O}_K$ admitting
$\gcd(c, d p) = 1$ with $\|1 - \chi(c)\| = 1$, and $n_1, n_2 \ge 1$ with
$n_1 \equiv n_2 \pmod{\varphi(p^{k + 1})}$:
$$\|L_p(1 - n_1, \chi) - L_p(1 - n_2, \chi)\| \le p^{-(k + 1)}.$$ -/
theorem klPadicL_congr {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
    (hp2 : p ≠ 2) {d : ℕ} [NeZero d] (hd : Nat.Coprime d p)
    (χ : DirichletCharacter K (d * p)) (hχ_int : ∀ x, ‖χ x‖ ≤ 1)
    {c : ℕ} (hcd : Nat.Coprime c d) (hcp : Nat.Coprime c p)
    (h1χ : ‖1 - χ (c : ZMod (d * p))‖ = 1)
    {k n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hmod : n₁ ≡ n₂ [MOD Nat.totient (p ^ (k + 1))]) :
    ‖klPadicL p hp2 χ hχ_int (1 - (n₁ : ℤ_[p])) - klPadicL p hp2 χ hχ_int (1 - (n₂ : ℤ_[p]))‖ ≤
      (p : ℝ) ^ (-(k + 1 : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hu : ‖klTopoGen p - 1‖ ≤ (p : ℝ)⁻¹ := by rw [klTopoGen_sub_one, PadicInt.norm_p]
  have hne1 : ∀ {n : ℕ}, 1 ≤ n → (1 - (n : ℤ_[p])) ≠ 1 := fun {n} hn h ↦
    Nat.cast_ne_zero.mpr (by omega) (show (n : ℤ_[p]) = 0 by linear_combination -h)
  rw [(klPadicL_interp_and_iwasawa hp2 hd χ hχ_int).2.2 hcd hcp h1χ _ (hne1 hn₁),
    (klPadicL_interp_and_iwasawa hp2 hd χ hχ_int).2.2 hcd hcp h1χ _ (hne1 hn₂)]
  have ht_lt : ∀ s : ℤ_[p],
      ‖algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p])‖ < 1 := fun s ↦ by
    rw [norm_algebraMap', PadicInt.norm_coe]
    have h := (klPadicPow_props hp2 hu).2.2.2 s 0
    rw [show klPadicPow p (klTopoGen p) 0 = 1 by
      simpa using (klPadicPow_props hp2 hu).2.1 0, sub_zero] at h
    exact (h.trans (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p))
      (PadicInt.norm_le_one s))).trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  refine ((klSeriesEval_props 1
    (klIwasawaSeries p hp2 χ hχ_int hcd hcp h1χ)).2.1 (ht_lt _) (ht_lt _)).trans ?_
  rw [← map_sub, norm_algebraMap', ← PadicInt.coe_sub, PadicInt.norm_coe, sub_sub_sub_cancel_right]
  have hpk : (p ^ k : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) := by
    have htot : Nat.totient (p ^ (k + 1)) = p ^ k * (p - 1) := by
      rw [Nat.totient_prime_pow hp (Nat.succ_pos k)]; simp
    rw [htot] at hmod
    have h1 := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod).symm
    push_cast at h1
    exact dvd_trans (dvd_mul_right _ _) h1
  obtain ⟨m, hm⟩ := hpk
  have hns : ‖(1 - (n₁ : ℤ_[p])) - (1 - (n₂ : ℤ_[p]))‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    have hsub : (1 - (n₁ : ℤ_[p])) - (1 - (n₂ : ℤ_[p])) = -((p : ℤ_[p]) ^ k * (m : ℤ_[p])) := by
      have h1 : (n₁ : ℤ_[p]) - (n₂ : ℤ_[p]) = (p : ℤ_[p]) ^ k * (m : ℤ_[p]) := by exact_mod_cast hm
      linear_combination -h1
    rw [hsub, norm_neg, norm_mul, PadicInt.norm_p_pow]
    exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _) (PadicInt.norm_le_one _)
  calc _ ≤ (p : ℝ)⁻¹ * ‖(1 - (n₁ : ℤ_[p])) - (1 - (n₂ : ℤ_[p]))‖ :=
        (klPadicPow_props hp2 hu).2.2.2 _ _
    _ ≤ (p : ℝ)⁻¹ * (p : ℝ) ^ (-(k : ℤ)) := by gcongr
    _ = (p : ℝ) ^ (-(k + 1 : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ (by exact_mod_cast hp.ne_zero)]; congr 1; omega

end KubotaLeopoldt

/-! ### 2. Ground Realizations and Sharpness Checks -/

section GroundAndSharpness

/-- **Zero-Hypothesis Ground Realization ($p = 5$)**: residue $4/5$ at $s = 1$, exact
interpolation $L_5(-3, \mathbf{1}) = -31/30$, and valuation $\|L_5(-3, \mathbf{1})\|_5 = 5$. -/
theorem klPadicL_ground_p5 :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    Tendsto (fun s : ℤ_[5] ↦ ((s - 1 : ℤ_[5]) : ℚ_[5]) * klPadicZeta 5 (by decide) s)
      (𝓝[≠] (1 : ℤ_[5])) (𝓝 (4 / 5 : ℚ_[5])) ∧
    klPadicZeta 5 (by decide) (-3 : ℤ_[5]) = (-31 / 30 : ℚ_[5]) ∧
    ‖klPadicZeta 5 (by decide) (-3 : ℤ_[5])‖ = (5 : ℝ) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hres := klPadicZeta_residue_one (p := 5) (by decide)
  rw [show (1 - ((5 : ℕ) : ℚ_[5])⁻¹ : ℚ_[5]) = 4 / 5 by norm_num] at hres
  have hval : klPadicZeta 5 (by decide) (-3 : ℤ_[5]) = (-31 / 30 : ℚ_[5]) := by
    rw [show (-3 : ℤ_[5]) = 1 - ((4 : ℕ) : ℤ_[5]) by norm_num]
    have h1i : ∀ x : ZMod (1 * 5), ‖(1 : DirichletCharacter ℚ_[5] (1 * 5)) x‖ ≤ 1 := fun x ↦ by
      by_cases h : IsUnit x
      · simp [MulChar.one_apply h]
      · simp [MulChar.map_nonunit _ h]
    have hinterp := (klPadicL_interp_and_iwasawa (K := ℚ_[5]) (p := 5) (by decide) (d := 1)
      (Nat.coprime_one_left 5) (1 : DirichletCharacter ℚ_[5] (1 * 5)) h1i).2.1
      (1 : DirichletCharacter ℚ_[5] 1) (by simp) (show 1 ≤ 4 by decide) (by decide)
    have hB4 : klGenBernoulli 4 (1 : DirichletCharacter ℚ_[5] 1) = (-1 / 30 : ℚ_[5]) := by
      simp only [klGenBernoulli_eq, Nat.cast_one, one_pow, one_mul, range_one, sum_singleton,
        Nat.cast_zero, zero_div, Polynomial.bernoulli_eval_zero, eq_ratCast]
      rw [Subsingleton.elim (0 : ZMod 1) (1 : ZMod 1), map_one, one_mul,
        bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]
      norm_num
    have hp1 : (1 : DirichletCharacter ℚ_[5] 1) ((5 : ℕ) : ZMod 1) = 1 := by
      rw [Subsingleton.elim ((5 : ℕ) : ZMod 1) (1 : ZMod 1), map_one]
    change klPadicL (K := ℚ_[5]) 5 (by decide) (d := 1) _ _ _ = _
    rw [hinterp, hB4, hp1]; norm_num
  refine ⟨hres, hval, ?_⟩
  rw [hval, norm_div, norm_neg,
    show (31 : ℚ_[5]) = ((31 : ℕ) : ℚ_[5]) by norm_num,
    (Padic.norm_natCast_eq_one_iff (p := 5)).mpr (by decide),
    show (30 : ℚ_[5]) = ((6 : ℕ) : ℚ_[5]) * ((5 : ℕ) : ℚ_[5]) by norm_num, norm_mul,
    (Padic.norm_natCast_eq_one_iff (p := 5)).mpr (by decide), one_mul, Padic.norm_p,
    one_div, inv_inv]; norm_num

/-- **Sharpness Check (Simple Pole Blowup & Odd-Character Vanishing)**:
$L_5(s, \mathbf{1})$ exceeds norm $1$ at $s = -3$, while $B_{2, \omega_5} = 0$ by parity. -/
theorem klPadicL_sharpness_pole_and_parity :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ‖klPadicZeta 5 (by decide) (-3 : ℤ_[5])‖ > 1 ∧
      klGenBernoulli 2
        ((klTeichmullerDirichlet 5 (by decide)).ringHomComp PadicInt.Coe.ringHom) = 0 :=
  by
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    refine ⟨by rw [klPadicL_ground_p5.2.2]; norm_num, ?_⟩
    apply klGenBernoulli_eq_zero_of_parity (by decide)
    change ((klTeichmullerDirichlet 5 (by decide) (-1 : ZMod 5) : ℤ_[5]) : ℚ_[5]) =
      -((-1 : ℚ_[5]) ^ 2)
    rw [show (-1 : ZMod 5) = ((4 : ℕ) : ZMod 5) from rfl, klTeichmullerDirichlet_natCast]
    have h4 : klTeichmuller 5 ((4 : ℕ) : ℤ_[5]) = -1 := by
      rw [show ((4 : ℕ) : ℤ_[5]) = -1 + ((5 : ℕ) : ℤ_[5]) by norm_num]
      exact ((klTeichmuller_props (p := 5) (by decide)).2.2.2.2.2.2 _ (-1) (by
        rw [show (-1 + ((5 : ℕ) : ℤ_[5]) - (-1) : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) by ring,
          PadicInt.norm_p]; norm_num)).trans
        (klTeichmuller_props (p := 5) (by decide)).2.2.1.2.2
    rw [h4]; norm_num

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
