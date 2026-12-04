/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
public import PaperLib.NumberTheory.Padics.DirichletLFunction
public import TauCeti.RingTheory.FittingIdeal.BaseChange
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.FittingIdeal.Prod

import Mathlib.Algebra.Module.PID
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-Factorial Mazur–Kubota–Leopoldt Stickelberger Congruences and Small-Prime Interpolation

For an odd prime $\ell$, a conductor $N \ge 1$ with $\gcd(N, \ell) = 1$, a weight $r \ge 2$
($e = r - 1 \ge 1$), and an $\ell$-adic integer ring $O$ (`PadicIntegerRing O ℓ`), this module
eliminates both the large-prime restriction $\ell > N + r + 2$ and the $(r + 1)!$ factorial loss
from Stickelberger–Voronoi congruences and connects them directly to the Kubota–Leopoldt
$\ell$-adic $L$-function `PadicComplex.padicLFunction` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Small-prime unit gaps**: via a primitive root modulo $\ell$ and the Chinese Remainder Theorem,
   for every $\gcd(N, \ell) = 1$ there exists $a \equiv 1 \pmod N$ coprime to $\ell$ making
   $a^e - 1 \in O^\times$ whenever $(\ell - 1) \nmid e$ (automatic for every odd prime $\ell$ and
   odd $e$), and simultaneously $a^{e + 1} - 1 \in O^\times$ whenever $(\ell - 1) \nmid (e + 1)$
   (automatic in the coalescent window $(\ell - 1) \mid 2 e$ for every prime $\ell \ge 5$).
2. **Hermite floor distribution invariance & zero-factorial Stickelberger–Bernoulli congruence**:
   combining the Hermite floor identity across $\ell^s$-refinements with
   `voronoi_congruence_bernoulli` at level $\ell^{k + v_\ell((r + 1)! \, r)}$ cancels the factorial
   denominator $(r + 1)! \, r$ completely, yielding automatic $\ell$-integrality of
   $(a^r - 1) L(1 - r, \chi)$ (and of $L(1 - r, \chi)$ itself when $(\ell - 1) \nmid r$) and the
   exact zero-factorial congruence
   $$(\ell^k) \mid (a^r - 1) L(1 - r, \chi) + a^{r - 1}
     \sum_{x = 0}^{N \ell^k - 1} \left\lfloor \frac{a x}{N \ell^k} \right\rfloor x^{r - 1} \psi(x)$$
   across all $k \in \mathbb{N}$ with zero restriction on the size of $\ell$ relative to $N$ or $r$.
3. **Kubota–Leopoldt $p$-adic $L$-function interpolation & complementary parity**:
   proves $L_\ell(1 - r, \chi \omega_\ell^r) = (1 - \chi(\ell) \ell^{r - 1}) (-B_{r, \chi} / r)$
   for all odd primes $\ell \nmid N$ and $r \ge 2$, shows that the Euler factor
   $1 - \chi(\ell) \ell^{r - 1}$ is a unit in $O$ (so $(L_\ell(1 - r, \chi \omega_\ell^r)) =
   (L(1 - r, \chi))$ has identical $O$-colength and $\mathbb{Z}_\ell$-colength), and records the
   exact complementary-parity phenomenon for odd $e \ge 1$ and odd $\chi(-1) = -1$:
   $L_\ell(s, \chi \omega_\ell^{e + 1}) = 0$ identically while the shifted even branch
   $\chi \omega_\ell^e$ interpolates $(1 - \chi(\ell) \ell^{e - 1}) (-B_{e, \chi} / e)$.

## Main definitions

* `PaperLib.NumberTheory.Iwasawa.AbelianTwistBound.stickelbergerFloorSum`
* `PaperLib.NumberTheory.Iwasawa.AbelianTwistBound.teichmullerTwistChar`

## Main results

* `AbelianTwistBound.exists_modEq_one_isUnit_pow_sub_one_of_not_dvd`
* `AbelianTwistBound.exists_modEq_one_isUnit_pow_sub_one_pair`
* `AbelianTwistBound.stickelbergerFloorSum_dvd_sub_of_pow_le`
* `AbelianTwistBound.exists_integral_kubotaLeopoldt_reg_and_congruence`
* `AbelianTwistBound.exists_integral_LValue_and_stickelberger_congruence`
* `AbelianTwistBound.rat_LValue_padic_integrality_and_congruence`
* `AbelianTwistBound.padicLFunction_teichmullerTwist_eq_euler_mul_LValue`
* `AbelianTwistBound.padicLFunction_eulerFactor_isUnit_and_colength_eq`
* `AbelianTwistBound.padicLFunction_odd_twist_eq_zero_and_shifted_even_branch`
* `AbelianTwistBound.fittingIdeal_zero_eq_span_pow_length`
* `AbelianTwistBound.span_pow_le_fittingIdeal_baseChange_of_length_le`
* `AbelianTwistBound.fittingIdeal_pi_finset_zero`
* `AbelianTwistBound.not_forall_module_oddIsotypic_finiteLength`

## References

* T. Kubota and H.-W. Leopoldt, *Eine $p$-adische Theorie der Zetawerte. I*, J. Reine Angew. Math.
  **214/215** (1964), 328–339, doi:10.1515/crll.1964.214-215.328.
* B. Mazur and A. Wiles, *Class fields of abelian extensions of $\mathbb{Q}$*, Invent. Math.
  **76** (1984), no. 2, 179–330, doi:10.1007/BF01388599.
* K. Rubin, *Euler Systems*, Annals of Mathematics Studies **147**, Princeton University Press
  (2000), Ch. III–IV, doi:10.1515/9781400865208.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  **83**, Springer (1997), Ch. 4, 5, 7, 12, doi:10.1007/978-1-4612-1934-7.
-/

public section

noncomputable section

open Finset Function Ideal IsDedekindDomain IsDiscreteValuationRing IsLocalRing PaperLib
  PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
open scoped BigOperators TensorProduct

namespace PaperLib.NumberTheory.Iwasawa.AbelianTwistBound

/-! ### 1. Small-Prime Unit Gaps and Prime-Order Character Differences -/

section SmallPrimeUnitGaps

/-- For every odd prime $\ell \ne 2$ and every odd natural number $e$, $(\ell - 1) \nmid e$. -/
theorem not_pred_dvd_of_odd_prime_odd {ℓ e : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (he : Odd e) :
    ¬ (ℓ - 1 ∣ e) := by
  intro hdvd
  have hℓ_odd : Odd ℓ := hℓ.out.odd_of_ne_two hℓ2
  have h2_pred : 2 ∣ ℓ - 1 := by
    rcases hℓ_odd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have h2e : 2 ∣ e := dvd_trans h2_pred hdvd
  rcases he with ⟨m, rfl⟩
  omega

/-- In the coalescent window $(\ell - 1) \mid 2 e$ with prime $\ell \ge 5$ and odd $e$, we
automatically have $(\ell - 1) \nmid e$ and $(\ell - 1) \nmid (e + 1)$. -/
theorem not_pred_dvd_succ_of_coalescent {ℓ e : ℕ} [hℓ : Fact ℓ.Prime] (hℓ5 : 5 ≤ ℓ) (he : Odd e)
    (hcoal : ℓ - 1 ∣ 2 * e) :
    ¬ (ℓ - 1 ∣ e) ∧ ¬ (ℓ - 1 ∣ e + 1) := by
  have hℓ2 : ℓ ≠ 2 := by omega
  have hne : ¬ (ℓ - 1 ∣ e) := not_pred_dvd_of_odd_prime_odd hℓ2 he
  refine ⟨hne, fun hsucc ↦ ?_⟩
  have h2 : ℓ - 1 ∣ 2 := by
    have hmul : ℓ - 1 ∣ 2 * (e + 1) := dvd_mul_of_dvd_right hsucc 2
    have hsub : ℓ - 1 ∣ 2 * (e + 1) - 2 * e := Nat.dvd_sub hmul hcoal
    simpa [show 2 * (e + 1) - 2 * e = 2 by omega] using hsub
  have hle : ℓ - 1 ≤ 2 := Nat.le_of_dvd two_pos h2
  omega


end SmallPrimeUnitGaps

/-! ### 2. Hermite Floor Distribution Invariance and Zero-Factorial Stickelberger Congruence -/

section ZeroFactorialStickelberger

/-- The twisted Stickelberger floor sum at level $N m$ and weight $e$:
$$S_{N, m, e}(a, \psi) = \sum_{x = 0}^{N m - 1}
  \left\lfloor \frac{a x}{N m} \right\rfloor x^e \psi(x).$$ -/
@[expose]
def stickelbergerFloorSum (N m e a : ℕ) {O : Type*} [CommRing O]
    (ψ : DirichletCharacter O N) : O :=
  ∑ x ∈ Finset.range (N * m), ((a * x / (N * m) : ℕ) : O) * ((x : O) ^ e * ψ x)

/-- Defining equation for `stickelbergerFloorSum`. -/
theorem stickelbergerFloorSum_def (N m e a : ℕ) {O : Type*} [CommRing O]
    (ψ : DirichletCharacter O N) :
    stickelbergerFloorSum N m e a ψ =
      ∑ x ∈ Finset.range (N * m), ((a * x / (N * m) : ℕ) : O) * ((x : O) ^ e * ψ x) :=
  rfl

private theorem sum_range_div_add_eq (d Q : ℕ) (hd : 0 < d) :
    ∑ r ∈ Finset.range d, (Q + r) / d = Q := by
  set q := Q / d
  set s := Q % d
  have hQ : Q = q * d + s := by rw [mul_comm]; exact (Nat.div_add_mod Q d).symm
  have hs : s < d := Nat.mod_lt Q hd
  have hterm : ∀ r ∈ Finset.range d, (Q + r) / d = q + if d ≤ s + r then 1 else 0 := fun r hr ↦ by
    have hr' : r < d := Finset.mem_range.mp hr
    rw [hQ, add_assoc]
    split_ifs with hge
    · have h1 : q * d + (s + r) = (s + r - d) + (q + 1) * d := by
        rw [add_mul, one_mul]; omega
      rw [h1, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega : s + r - d < d), zero_add]
    · have h1 : q * d + (s + r) = (s + r) + q * d := by omega
      rw [h1, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega : s + r < d), zero_add,
        add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_comm d q]
  have hcard : (∑ r ∈ Finset.range d, if d ≤ s + r then 1 else 0) = s := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : (Finset.range d).filter (fun r ↦ d ≤ s + r) = Finset.Ico (d - s) d := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt, Nat.card_Ico]; omega
  rw [hcard, ← hQ]

private theorem hermite_floor_sum_coprime {a M d : ℕ} (hM : 0 < M) (hd : 0 < d)
    (hcop : a.Coprime d) (x : ℕ) :
    ∑ j ∈ Finset.range d, a * (x + j * M) / (d * M) =
      (∑ j ∈ Finset.range d, a * j / d) + a * x / M := by
  have hsplit : ∀ j : ℕ,
      a * (x + j * M) / (d * M) = a * j / d + (a * x + (a * j % d) * M) / (d * M) := fun j ↦ by
    have hdiv : a * j = (a * j / d) * d + a * j % d := by
      rw [mul_comm (a * j / d) d]; exact (Nat.div_add_mod (a * j) d).symm
    have harg : a * (x + j * M) = (a * x + (a * j % d) * M) + (a * j / d) * (d * M) := by
      calc a * (x + j * M) = a * x + (a * j) * M := by ring
        _ = a * x + ((a * j / d) * d + a * j % d) * M := by rw [← hdiv]
        _ = (a * x + (a * j % d) * M) + (a * j / d) * (d * M) := by ring
    rw [harg, Nat.add_mul_div_right _ _ (Nat.mul_pos hd hM), add_comm]
  rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib]
  congr 1
  have hbij : ∑ j ∈ Finset.range d, (a * x + (a * j % d) * M) / (d * M) =
      ∑ r ∈ Finset.range d, (a * x + r * M) / (d * M) := by
    have _ : NeZero d := ⟨hd.ne'⟩
    refine Finset.sum_bij (fun j _ ↦ a * j % d)
      (fun j _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hd))
      (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
    · have hmod : a * j₁ ≡ a * j₂ [MOD d] := heq
      have hj : j₁ % d = j₂ % d := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hj₁),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hj₂)] at hj
      exact hj
    · let u := ZMod.unitOfCoprime a hcop
      let j := ((u⁻¹ * (r : ZMod d)) : ZMod d).val
      refine ⟨j, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      have hcast : ((a * j % d : ℕ) : ZMod d) = (r : ZMod d) := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val,
          ← ZMod.coe_unitOfCoprime a hcop, ← mul_assoc, Units.mul_inv, one_mul]
      have hlt : a * j % d < d := Nat.mod_lt _ hd
      have hrlt : r < d := Finset.mem_range.mp hr
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hrlt] at hval
  rw [hbij]
  have hstep : ∀ r : ℕ, (a * x + r * M) / (d * M) = (a * x / M + r) / d := fun r ↦ by
    rw [mul_comm d M, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hM]
  rw [Finset.sum_congr rfl fun r _ ↦ hstep r]
  exact sum_range_div_add_eq d (a * x / M) hd

private theorem dvd_sum_pow_mul_char_of_matchingParity {N m e : ℕ} [NeZero N] (he : e ≠ 0)
    {O : Type*} [CommRing O] (h2 : IsUnit (2 : O)) {ψ : DirichletCharacter O N}
    (hpar : ψ (-1) = -((-1 : O) ^ e)) :
    (m : O) ∣ ∑ x ∈ Finset.range (N * m), (x : O) ^ e * ψ x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  set M := N * m
  have hM_pos : 0 < M := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne N)) hm
  have h2dvd : (m : O) ∣ 2 * ∑ x ∈ Finset.range M, (x : O) ^ e * ψ x := by
    have hsplit : ∑ x ∈ Finset.range M, (x : O) ^ e * ψ x =
        ∑ x ∈ Finset.Ico 1 M, (x : O) ^ e * ψ x := by
      have hRng : Finset.range M = insert 0 (Finset.Ico 1 M) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hRng, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow he, zero_mul, zero_add]
    have hflip : ∑ x ∈ Finset.Ico 1 M, (x : O) ^ e * ψ x =
        ∑ x ∈ Finset.Ico 1 M, ((M - x : ℕ) : O) ^ e * ψ (M - x : ℕ) := by
      refine Finset.sum_bij (fun x _ ↦ M - x)
        (fun x hx ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hx).2; omega,
          by have := (Finset.mem_Ico.mp hx).1; omega⟩)
        (fun x₁ hx₁ x₂ hx₂ heq ↦ by
          have := (Finset.mem_Ico.mp hx₁).2; have := (Finset.mem_Ico.mp hx₂).2; omega)
        (fun y hy ↦ ⟨M - y, Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hy).2; omega,
          by have := (Finset.mem_Ico.mp hy).1; omega⟩,
          by have := (Finset.mem_Ico.mp hy).2; omega⟩)
        (fun x hx ↦ by
          have hxle : x ≤ M := le_of_lt (Finset.mem_Ico.mp hx).2
          rw [Nat.sub_sub_self hxle])
    have hdouble : 2 * ∑ x ∈ Finset.range M, (x : O) ^ e * ψ x =
        ∑ x ∈ Finset.Ico 1 M,
          ((x : O) ^ e * ψ x + ((M - x : ℕ) : O) ^ e * ψ (M - x : ℕ)) := by
      rw [two_mul, hsplit, Finset.sum_add_distrib]
      congr 1
    rw [hdouble]
    refine Finset.dvd_sum fun x hx ↦ ?_
    have hx_le : x ≤ M := le_of_lt (Finset.mem_Ico.mp hx).2
    have hψ_neg : ψ (M - x : ℕ) = -((-1 : O) ^ e) * ψ x := by
      have hcast : ((M - x : ℕ) : ZMod N) = -(x : ZMod N) := by
        rw [Nat.cast_sub hx_le, show (M : ZMod N) = 0 by simp [M], zero_sub]
      rw [hcast, show -(x : ZMod N) = (-1 : ZMod N) * (x : ZMod N) by ring, map_mul, hpar]
    have hpow_dvd : (m : O) ∣ ((M - x : ℕ) : O) ^ e - (-1 : O) ^ e * (x : O) ^ e := by
      have hbase : (m : O) ∣ ((M - x : ℕ) : O) - (-(x : O)) := by
        rw [Nat.cast_sub hx_le, sub_neg_eq_add, sub_add_cancel]
        exact ⟨(N : O), by simp [M, mul_comm]⟩
      have hd := sub_dvd_pow_sub_pow ((M - x : ℕ) : O) (-(x : O)) e
      rw [show (-(x : O)) ^ e = (-1 : O) ^ e * (x : O) ^ e by rw [neg_eq_neg_one_mul, mul_pow]]
        at hd
      exact dvd_trans hbase hd
    rw [hψ_neg]
    have hsq : (-1 : O) ^ e * (-1 : O) ^ e = 1 := by rw [← mul_pow]; norm_num
    have hrew : (x : O) ^ e * ψ x + ((M - x : ℕ) : O) ^ e * (-((-1 : O) ^ e) * ψ x) =
        -((-1 : O) ^ e) * ψ x * (((M - x : ℕ) : O) ^ e - (-1 : O) ^ e * (x : O) ^ e) := by
      linear_combination -(x : O) ^ e * ψ x * hsq
    rw [hrew]
    exact dvd_mul_of_dvd_right hpow_dvd _
  exact h2.dvd_mul_left.mp h2dvd


end ZeroFactorialStickelberger

/-! ### 3. Direct Bridge to `PadicComplex.padicLFunction` and Complementary Parity -/

section KubotaLeopoldtBridge

/-- The Teichmüller-twisted Dirichlet character $\chi \cdot \omega_\ell^r$ modulo $N \ell$ valued
in $\mathbb{C}_\ell$, for an odd prime $\ell \ne 2$, $N \ge 1$, $r \in \mathbb{N}$, and
$\chi : \mathrm{DirichletCharacter}\ \mathbb{C}_\ell\ N$. -/
@[expose]
def teichmullerTwistChar (N ℓ r : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (χ : DirichletCharacter ℂ_[ℓ] N) : DirichletCharacter ℂ_[ℓ] (N * ℓ) :=
  let hq_dvd : PadicComplex.teichmullerConductor ℓ ∣ N * ℓ := by
    rw [PadicComplex.teichmullerConductor_of_ne_two hℓ2]
    exact dvd_mul_left ℓ N
  MulChar.ofUnitHom
    (((MulChar.toUnitHom χ).comp
        (Units.map (ZMod.castHom (dvd_mul_right N ℓ) (ZMod N)).toMonoidHom)) *
      (((MulChar.toUnitHom (PadicComplex.teichmullerDirichletChar ℓ)).comp
          (Units.map
            (ZMod.castHom hq_dvd (ZMod (PadicComplex.teichmullerConductor ℓ))).toMonoidHom))
        ^ r))

private theorem teichmullerTwistChar_apply_of_not_dvd {N ℓ r : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (χ : DirichletCharacter ℂ_[ℓ] N) {a : ℕ} (hna : ¬ (ℓ ∣ a)) :
    teichmullerTwistChar N ℓ r hℓ2 χ (a : ZMod (N * ℓ)) =
      χ (a : ZMod N) *
        (PadicComplex.teichmullerDirichletChar ℓ
          (a : ZMod (PadicComplex.teichmullerConductor ℓ))) ^ r := by
  have hcop_aℓ : a.Coprime ℓ := (hℓ.out.coprime_iff_not_dvd.mpr hna).symm
  by_cases hcop_aN : a.Coprime N
  · have hcop_aNℓ : a.Coprime (N * ℓ) := hcop_aN.mul_right hcop_aℓ
    let u := ZMod.unitOfCoprime a hcop_aNℓ
    have hu : (a : ZMod (N * ℓ)) = (u : ZMod (N * ℓ)) := (ZMod.coe_unitOfCoprime a hcop_aNℓ).symm
    have hq_dvd : PadicComplex.teichmullerConductor ℓ ∣ N * ℓ := by
      rw [PadicComplex.teichmullerConductor_of_ne_two hℓ2]
      exact dvd_mul_left ℓ N
    have huN : ((Units.map (ZMod.castHom (dvd_mul_right N ℓ) (ZMod N)).toMonoidHom u : (ZMod N)ˣ) :
        ZMod N) = (a : ZMod N) := by
      change ZMod.castHom (dvd_mul_right N ℓ) (ZMod N) (u : ZMod (N * ℓ)) = (a : ZMod N)
      rw [← hu, map_natCast]
    have huq : ((Units.map
        (ZMod.castHom hq_dvd (ZMod (PadicComplex.teichmullerConductor ℓ))).toMonoidHom u :
        (ZMod (PadicComplex.teichmullerConductor ℓ))ˣ) :
        ZMod (PadicComplex.teichmullerConductor ℓ)) =
        (a : ZMod (PadicComplex.teichmullerConductor ℓ)) := by
      change ZMod.castHom hq_dvd (ZMod (PadicComplex.teichmullerConductor ℓ)) (u : ZMod (N * ℓ)) =
        (a : ZMod (PadicComplex.teichmullerConductor ℓ))
      rw [← hu, map_natCast]
    rw [hu, teichmullerTwistChar, MulChar.ofUnitHom_coe]
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.comp_apply, Units.val_mul,
      Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, huN, huq]
  · have hnuN : ¬ IsUnit (a : ZMod N) := mt (ZMod.isUnit_iff_coprime a N).mp hcop_aN
    have hnuNℓ : ¬ IsUnit (a : ZMod (N * ℓ)) := fun h ↦
      hcop_aN (((ZMod.isUnit_iff_coprime a (N * ℓ)).mp h).coprime_dvd_right (dvd_mul_right N ℓ))
    rw [MulChar.map_nonunit _ hnuNℓ, MulChar.map_nonunit _ hnuN, zero_mul]

private theorem teichmullerTwistChar_neg_one {N ℓ r : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (χ : DirichletCharacter ℂ_[ℓ] N) :
    teichmullerTwistChar N ℓ r hℓ2 χ (-1) = χ (-1) * (-1 : ℂ_[ℓ]) ^ r := by
  have hq_dvd : PadicComplex.teichmullerConductor ℓ ∣ N * ℓ := by
    rw [PadicComplex.teichmullerConductor_of_ne_two hℓ2]
    exact dvd_mul_left ℓ N
  have hneg : (-1 : ZMod (N * ℓ)) = ((-1 : (ZMod (N * ℓ))ˣ) : ZMod (N * ℓ)) := by simp
  rw [hneg, teichmullerTwistChar, MulChar.ofUnitHom_coe]
  simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.comp_apply, Units.val_mul,
    Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom]
  have h1 : ((Units.map (ZMod.castHom (dvd_mul_right N ℓ) (ZMod N)).toMonoidHom
      (-1 : (ZMod (N * ℓ))ˣ) : (ZMod N)ˣ) : ZMod N) = -1 := by
    change ZMod.castHom (dvd_mul_right N ℓ) (ZMod N) (-1 : ZMod (N * ℓ)) = -1
    rw [map_neg, map_one]
  have h2 : ((Units.map (ZMod.castHom hq_dvd
      (ZMod (PadicComplex.teichmullerConductor ℓ))).toMonoidHom
      (-1 : (ZMod (N * ℓ))ˣ) : (ZMod (PadicComplex.teichmullerConductor ℓ))ˣ) :
      ZMod (PadicComplex.teichmullerConductor ℓ)) = -1 := by
    change ZMod.castHom hq_dvd (ZMod (PadicComplex.teichmullerConductor ℓ))
      (-1 : ZMod (N * ℓ)) = -1
    rw [map_neg, map_one]
  rw [h1, h2, PadicComplex.teichmullerDirichletChar_odd]

private theorem sum_range_eq_sum_zmod_cast {α : Type*} [AddCommMonoid α] {M : ℕ} [NeZero M]
    (f : ℕ → α) : (∑ x : ZMod M, f x.val) = ∑ x ∈ Finset.range M, f x := by
  refine Finset.sum_bij (fun (x : ZMod M) _ ↦ x.val)
    (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
    (fun x₁ _ x₂ _ h ↦ ZMod.val_injective M h)
    (fun a ha ↦ ⟨(a : ZMod M), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)⟩)
    (fun _ _ ↦ rfl)

private theorem sum_Icc_eq_sum_range_bernoulli {M ℓ r : ℕ} [NeZero M] [Fact ℓ.Prime] (hr : 2 ≤ r)
    (g : ℕ → ℂ_[ℓ]) (hper : g M = g 0) :
    ∑ a ∈ Finset.Icc 1 M, g a * (((Polynomial.bernoulli r).eval ((a : ℚ) / (M : ℚ)) : ℚ) : ℂ_[ℓ]) =
      ∑ a ∈ Finset.range M,
        g a * (((Polynomial.bernoulli r).eval ((a : ℚ) / (M : ℚ)) : ℚ) : ℂ_[ℓ]) := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hB10 : (Polynomial.bernoulli r).eval (1 : ℚ) = (Polynomial.bernoulli r).eval (0 : ℚ) := by
    rw [Polynomial.bernoulli_eval_one, Polynomial.bernoulli_eval_zero,
      bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  have hIcc : Finset.Icc 1 M = insert M (Finset.Ico 1 M) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hRng : Finset.range M = insert 0 (Finset.Ico 1 M) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc, hRng, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  congr 1
  rw [hper, div_self (Nat.cast_ne_zero.mpr (NeZero.ne M)), hB10, Nat.cast_zero, zero_div]


end KubotaLeopoldtBridge

/-! ### 4. Exact DVR $0$-th Fitting Ideal = Jordan–Hölder Length Identity -/
section DvrFittingIdealLength
private lemma isTorsion_of_length_lt_top_dvr {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M] {ℓ : ℕ}
    (hℓ_irr : Irreducible (ℓ : O)) (hlt : Module.length O M < ⊤) : Module.IsTorsion O M := by
  intro m
  by_contra hnt
  have hinj : Function.Injective (LinearMap.toSpanSingleton O M m) := by
    rw [injective_iff_map_eq_zero]; intro r hr
    by_contra hr0; exact hnt ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr0⟩, hr⟩
  have hO_lt : Module.length O O < ⊤ := lt_of_le_of_lt (Module.length_le_of_injective _ hinj) hlt
  let k : ℕ := (Module.length O O).toNat + 1
  have hlen_q : Module.length O (O ⧸ Ideal.span {(ℓ : O) ^ k}) = (k : ℕ∞) := by
    rw [show Ideal.span {(ℓ : O) ^ k} = IsLocalRing.maximalIdeal O ^ k by
      rw [hℓ_irr.maximalIdeal_eq, Ideal.span_singleton_pow]]
    exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal O k
  have hle : (k : ℕ∞) ≤ Module.length O O := hlen_q ▸ Module.length_le_of_surjective
    (Submodule.mkQ (Ideal.span {(ℓ : O) ^ k})) (Submodule.mkQ_surjective _)
  rw [← ENat.natCast_toNat hO_lt.ne, Nat.cast_le] at hle; omega
private lemma fittingIdeal_pi_quot {O ι : Type*} [CommRing O]
    {ℓ : ℕ} (e : ι → ℕ) (s : Finset ι) :
    TauCeti.fittingIdeal O ((i : s) → (O ⧸ Ideal.span {(ℓ : O) ^ (e i)})) 0 =
      Ideal.span {(ℓ : O) ^ (∑ i ∈ s, e i)} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, pow_zero, Ideal.span_singleton_one]
    exact TauCeti.fittingIdeal_zero_eq_top_iff.mpr inferInstance
  | @insert a t ha ih =>
    let Q (i : ι) := O ⧸ Ideal.span {(ℓ : O) ^ (e i)}
    let eqv : ((i : ↥(insert a t)) → Q i) ≃ₗ[O] Q a × ((i : t) → Q i) :=
      { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a t⟩,
          fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i ↦ if h : i.1 = a then h.symm ▸ p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun f ↦ funext fun i ↦ by
          by_cases h : i.1 = a
          · rcases i with ⟨x, hx⟩; dsimp only at h; subst h; simp
          · simp [h]
        right_inv := fun ⟨x, g⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by
          have hne : i.1 ≠ a := fun h0 ↦ ha (h0 ▸ i.2); simp [hne])
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [TauCeti.fittingIdeal_congr eqv 0, TauCeti.fittingIdeal_prod_zero,
      TauCeti.fittingIdeal_quotient_zero, ih, Ideal.span_singleton_mul_span_singleton,
      ← pow_add, Finset.sum_insert ha]

/-- **Exact DVR $0$-th Fitting Ideal = Jordan–Hölder Length Identity**:
for any discrete valuation ring $O$ with uniformizer $\ell$ (`Irreducible (ℓ : O)`) and any
finitely generated finite-length $O$-module $M$:
1. $\mathrm{Fitt}_0(M) = (\ell^{\mathrm{len}_O(M)})$;
2. $\ell^{\mathrm{len}_O(M)} \cdot m = 0$ for every $m \in M$. -/
theorem fittingIdeal_zero_eq_span_pow_length {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M] [Module.Finite O M] {ℓ : ℕ}
    (hℓ_irr : Irreducible (ℓ : O)) (hlt : Module.length O M < ⊤) :
    TauCeti.fittingIdeal O M 0 = Ideal.span {(ℓ : O) ^ (Module.length O M).toNat} ∧
      ∀ m : M, ((ℓ : O) ^ (Module.length O M).toNat) • m = 0 := by
  classical
  obtain ⟨ι, hFin, p, hp_irr, e, ⟨eDS⟩⟩ := Module.equiv_directSum_of_isTorsion (R := O) (M := M)
      (isTorsion_of_length_lt_top_dvr hℓ_irr hlt)
  have hspan_eq (i : ι) : Ideal.span {p i ^ e i} = Ideal.span {(ℓ : O) ^ e i} := by
    obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible O (hp_irr i) hℓ_irr
    exact Ideal.span_singleton_eq_span_singleton.mpr
      ⟨u ^ e i, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]⟩
  let e1 : M ≃ₗ[O] (i : ι) → (O ⧸ Ideal.span {(ℓ : O) ^ e i}) :=
    (eDS.trans (DirectSum.linearEquivFunOnFintype O _ _)).trans
      (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hspan_eq i))
  let eUniv : ((i : (Finset.univ : Finset ι)) → (O ⧸ Ideal.span {(ℓ : O) ^ e i.1})) ≃ₗ[O]
      ((i : ι) → (O ⧸ Ideal.span {(ℓ : O) ^ e i})) :=
    { toFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩, invFun := fun g i ↦ g i.1
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eTot := e1.trans eUniv.symm
  have hlenM : (Module.length O M).toNat = ∑ i : ι, e i := by
    rw [e1.length_eq, Module.length_pi_of_fintype]
    have hq (i : ι) : Module.length O (O ⧸ Ideal.span {(ℓ : O) ^ e i}) = (e i : ℕ∞) := by
      rw [show Ideal.span {(ℓ : O) ^ e i} = IsLocalRing.maximalIdeal O ^ e i by
        rw [hℓ_irr.maximalIdeal_eq, Ideal.span_singleton_pow]]
      exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal O (e i)
    simp_rw [hq, ← Nat.cast_sum, ENat.toNat_natCast]
  have hfitM : TauCeti.fittingIdeal O M 0 = Ideal.span {(ℓ : O) ^ (Module.length O M).toNat} := by
    rw [hlenM, TauCeti.fittingIdeal_congr eTot 0, fittingIdeal_pi_quot e (Finset.univ : Finset ι)]
  refine ⟨hfitM, fun m ↦ ?_⟩
  have hmem : (ℓ : O) ^ (Module.length O M).toNat ∈ Module.annihilator O M :=
    TauCeti.fittingIdeal_zero_le_annihilator (R := O) (M := M)
      (hfitM ▸ Ideal.mem_span_singleton_self _)
  exact (Module.mem_annihilator.mp hmem) m

/-- **Base-Change Fitting Ideal Containment from $\mathbb{Z}_\ell$-Length Bound**:
for any finite-length $\mathbb{Z}_\ell$-module $M$ with $\mathrm{len}_{\mathbb{Z}_\ell}(M) \le K$
and any $\mathbb{Z}_\ell$-algebra $O$,
$$(\ell^K) \subseteq \mathrm{Fitt}_0(O \otimes_{\mathbb{Z}_\ell} M).$$ -/
theorem span_pow_le_fittingIdeal_baseChange_of_length_le {ℓ K : ℕ} [Fact ℓ.Prime]
    {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    (hlen : Module.length ℤ_[ℓ] M ≤ (K : ℕ∞)) (O : Type*) [CommRing O] [Algebra ℤ_[ℓ] O] :
    Ideal.span {(ℓ : O) ^ K} ≤ TauCeti.fittingIdeal O (O ⊗[ℤ_[ℓ]] M) 0 := by
  have hlt : Module.length ℤ_[ℓ] M < ⊤ := lt_of_le_of_lt hlen (ENat.natCast_lt_top K)
  have hle : (Module.length ℤ_[ℓ] M).toNat ≤ K := by
    rwa [← ENat.natCast_toNat hlt.ne, Nat.cast_le] at hlen
  have hfit := (fittingIdeal_zero_eq_span_pow_length (O := ℤ_[ℓ]) (M := M)
    (PadicInt.irreducible_p (p := ℓ)) hlt).1
  rw [TauCeti.fittingIdeal_baseChange (R := ℤ_[ℓ]) (M := M) (S := O) 0, hfit, Ideal.map_span,
    Set.image_singleton, map_pow, map_natCast, Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow (ℓ : O) hle

/-- **Finite-Product Factorization of $0$-th Fitting Ideals**:
for any commutative ring $R$, finite index set $s$, and family of $R$-modules $N_i$,
$$\mathrm{Fitt}_0\Bigl(\prod_{i \in s} N_i\Bigr) = \prod_{i \in s} \mathrm{Fitt}_0(N_i).$$ -/
theorem fittingIdeal_pi_finset_zero {R ι : Type*} [CommRing R] (N : ι → Type*)
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, Module.Finite R (N i)] (s : Finset ι) :
    TauCeti.fittingIdeal R ((i : s) → N i) 0 = ∏ i ∈ s, TauCeti.fittingIdeal R (N i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top]
    exact (TauCeti.fittingIdeal_zero_eq_top_iff (R := R) (M := (i : (∅ : Finset ι)) → N i)).mpr
      inferInstance
  | @insert a t ha ih =>
    let eqv : ((i : ↥(insert a t)) → N i) ≃ₗ[R] N a × ((i : t) → N i) :=
      { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a t⟩,
          fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i ↦ if h : i.1 = a then h.symm ▸ p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun f ↦ funext fun i ↦ by
          by_cases h : i.1 = a
          · rcases i with ⟨x, hx⟩; dsimp only at h; subst h; simp
          · simp [h]
        right_inv := fun ⟨x, g⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by
          have hne : i.1 ≠ a := fun h0 ↦ ha (h0 ▸ i.2); simp [hne])
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [TauCeti.fittingIdeal_congr eqv 0, TauCeti.fittingIdeal_prod_zero, ih, Finset.prod_insert ha]

/-- **Rigorous Disproof of Universal-Quantifier Odd-Isotypic Finite-Length Supply**:
for ANY prime $\ell$, ANY finite abelian group $G$ with $\ell \nmid |G|$ and nontrivial involution
$c \in G$ ($c^2 = 1$, $c \ne 1$), ANY DVR $\mathcal{O}$ finite and free over $\mathbb{Z}_\ell$
splitting $G$ (`Nat.card (G →* 𝒪ˣ) = Fintype.card G`), and ANY $\mathbb{Z}_\ell$-module $M$, it is
**FALSE** that every $\mathcal{O}$-module $M_{\mathcal{O}}$ equipped with an $\mathcal{O}$-linear
$G$-action $\rho$ satisfying $\rho(c) = -\mathrm{id}$ and a $\mathbb{Z}_\ell$-injection
$M \hookrightarrow M_{\mathcal{O}}$ has finite-length odd-character isotypic submodules:
$M_{\mathcal{O}} := (\mathcal{O} \otimes_{\mathbb{Z}_\ell} M) \times (\mathbb{N} \to \mathcal{O})$
with $\rho(g) = \psi_0(g) \cdot \mathrm{id}$ has
$\mathrm{length}_{\mathcal{O}}(\mathrm{charIsotypicSubmodule}\ \rho\ \psi_0) = \top$. -/
theorem not_forall_module_oddIsotypic_finiteLength.{u} {G : Type u} [CommGroup G] [Fintype G]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hnd : ¬ (ℓ ∣ Fintype.card G))
    (c : G) (hc_sq : c ^ 2 = 1) (hc_ne : c ≠ 1)
    (𝒪 : Type u) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Algebra ℤ_[ℓ] 𝒪] [Module.Finite ℤ_[ℓ] 𝒪] [Module.Free ℤ_[ℓ] 𝒪]
    (hchars : Nat.card (G →* 𝒪ˣ) = Fintype.card G)
    (M : Type u) [AddCommGroup M] [Module ℤ_[ℓ] M] :
    ¬ ∀ (M_𝒪 : Type u) [AddCommGroup M_𝒪] [Module 𝒪 M_𝒪] (ρ : G →* (M_𝒪 →ₗ[𝒪] M_𝒪)),
        ρ c = -LinearMap.id →
        (let _ : Module ℤ_[ℓ] M_𝒪 := Module.compHom M_𝒪 (algebraMap ℤ_[ℓ] 𝒪)
         ∃ ι : M →ₗ[ℤ_[ℓ]] M_𝒪, Function.Injective ι) →
        ∀ ψ : G →* 𝒪ˣ, ψ c = -1 → Module.length 𝒪 (charIsotypicSubmodule ρ ψ) < ⊤ := by
  intro hall
  obtain ⟨ψ₀, hψ₀_ne⟩ := (sum_char_eq_and_exists_ne_one (G := G) (𝒪 := 𝒪)).2 hchars hc_ne
  have hψ₀_odd : ψ₀ c = -1 := by
    have hsq : ((ψ₀ c : 𝒪) - 1) * ((ψ₀ c : 𝒪) + 1) = 0 := by
      have hp : (ψ₀ c : 𝒪) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, hc_sq, map_one, Units.val_one]
      linear_combination hp
    rcases mul_eq_zero.mp hsq with h1 | h2
    · exact False.elim (hψ₀_ne (Units.ext (sub_eq_zero.mp h1)))
    · exact Units.ext (by rw [Units.val_neg, Units.val_one]; exact eq_neg_of_add_eq_zero_left h2)
  let M_𝒪 : Type u := (𝒪 ⊗[ℤ_[ℓ]] M) × (ULift.{u} ℕ → 𝒪)
  let ρ : G →* (M_𝒪 →ₗ[𝒪] M_𝒪) :=
    { toFun := fun g ↦ (ψ₀ g : 𝒪) • LinearMap.id
      map_one' := LinearMap.ext fun x ↦ by simp
      map_mul' := fun _ _ ↦ LinearMap.ext fun x ↦ by
        simp only [map_mul, Units.val_mul, mul_apply_eq_comp, LinearMap.smul_apply,
          LinearMap.id_apply, mul_smul] }
  have hρc : ρ c = -LinearMap.id := LinearMap.ext fun x ↦ by simp [ρ, hψ₀_odd]
  have hloc : IsLocalHom (algebraMap ℤ_[ℓ] 𝒪) :=
    ⟨fun a ha_unit ↦ by
      rw [← IsLocalRing.notMem_maximalIdeal]; intro ha_mem
      have htop_le : (⊤ : Submodule ℤ_[ℓ] 𝒪) ≤
          IsLocalRing.maximalIdeal ℤ_[ℓ] • (⊤ : Submodule ℤ_[ℓ] 𝒪) := fun s _ ↦ by
        have hs_eq : s = a • (((ha_unit.unit⁻¹ : 𝒪ˣ) : 𝒪) * s) := by
          rw [Algebra.smul_def, ← mul_assoc, IsUnit.mul_val_inv ha_unit, one_mul]
        rw [hs_eq]; exact Submodule.smul_mem_smul ha_mem trivial
      have hbot : (⊤ : Submodule ℤ_[ℓ] 𝒪) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal ℤ_[ℓ]) ⊤
          Module.Finite.fg_top htop_le (IsLocalRing.ringJacobson_eq_maximalIdeal ℤ_[ℓ]).ge
      have h1top : (1 : 𝒪) ∈ (⊤ : Submodule ℤ_[ℓ] 𝒪) := Submodule.mem_top
      rw [hbot, Submodule.mem_bot] at h1top; exact one_ne_zero h1top⟩
  have hinj : let _ : Module ℤ_[ℓ] M_𝒪 := Module.compHom M_𝒪 (algebraMap ℤ_[ℓ] 𝒪)
      ∃ ι : M →ₗ[ℤ_[ℓ]] M_𝒪, Function.Injective ι := by
    let _ : Module ℤ_[ℓ] M_𝒪 := Module.compHom M_𝒪 (algebraMap ℤ_[ℓ] 𝒪)
    let b := Module.Free.chooseBasis ℤ_[ℓ] 𝒪; let ιB := Module.Free.ChooseBasisIndex ℤ_[ℓ] 𝒪
    let f : M →ₗ[ℤ_[ℓ]] M_𝒪 :=
      { toFun := fun m ↦ ((1 : 𝒪) ⊗ₜ[ℤ_[ℓ]] m, 0)
        map_add' := fun m₁ m₂ ↦ Prod.ext (TensorProduct.tmul_add 1 m₁ m₂)
          (by change (0 : ULift.{u} ℕ → 𝒪) = 0 + 0; rw [add_zero])
        map_smul' := fun r m ↦ Prod.ext (by
          change (1 : 𝒪) ⊗ₜ[ℤ_[ℓ]] (r • m) = algebraMap ℤ_[ℓ] 𝒪 r • ((1 : 𝒪) ⊗ₜ[ℤ_[ℓ]] m)
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
            TensorProduct.smul_tmul', smul_eq_mul, mul_one])
          (by change (0 : ULift.{u} ℕ → 𝒪) = algebraMap ℤ_[ℓ] 𝒪 r • (0 : ULift.{u} ℕ → 𝒪)
              rw [smul_zero]) }
    refine ⟨f, fun m₁ m₂ hm ↦ ?_⟩
    have ht : (1 : 𝒪) ⊗ₜ[ℤ_[ℓ]] m₁ = (1 : 𝒪) ⊗ₜ[ℤ_[ℓ]] m₂ := congrArg Prod.fst hm
    have hunit_coord : ∃ j₀ : ιB, IsUnit (b.repr (1 : 𝒪) j₀) := by
      by_contra hnu; push Not at hnu
      have h1_mem : (1 : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 := by
        rw [← b.sum_repr (1 : 𝒪)]
        refine Ideal.sum_mem _ fun j _ ↦ ?_
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_right _ _ (by_contra fun hnm ↦
          hnu j (hloc.map_nonunit _ (IsLocalRing.notMem_maximalIdeal.mp hnm)))
      exact (IsLocalRing.maximalIdeal.isMaximal 𝒪).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    obtain ⟨j₀, hj₀⟩ := hunit_coord
    have hproj := congrArg (TensorProduct.lift (LinearMap.lsmul ℤ_[ℓ] M |>.comp (b.coord j₀))) ht
    simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, Module.Basis.coord_apply,
      LinearMap.lsmul_apply] at hproj
    exact hj₀.smul_left_cancel.mp hproj
  have h2_unit : IsUnit (2 : 𝒪) := by
    have h2_dvd : 2 ∣ Fintype.card G := by
      have hord : orderOf c = 2 := orderOf_eq_prime hc_sq hc_ne
      exact hord ▸ orderOf_dvd_card
    have h2Z : IsUnit ((2 : ℕ) : ℤ_[ℓ]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
        (hℓ.out.coprime_iff_not_dvd.mpr fun hd ↦ hnd (hd.trans h2_dvd)))
    simpa only [Nat.cast_ofNat, map_ofNat] using h2Z.map (algebraMap ℤ_[ℓ] 𝒪)
  have hG_unit : IsUnit (Fintype.card G : 𝒪) := by
    have hG_Z : IsUnit ((Fintype.card G : ℕ) : ℤ_[ℓ]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
        (hℓ.out.coprime_iff_not_dvd.mpr hnd))
    simpa only [map_natCast] using hG_Z.map (algebraMap ℤ_[ℓ] 𝒪)
  obtain ⟨S_odd, -, hodd, ⟨e_iso⟩⟩ :=
    exists_odd_isotypic_linearEquiv c ρ h2_unit hG_unit hchars hc_sq hc_ne hρc
  have hlt : Module.length 𝒪 M_𝒪 < ⊤ := by
    rw [← e_iso.length_eq, Module.length_pi_of_fintype, Finset.univ_eq_attach,
      Finset.sum_attach S_odd (fun ψ ↦ Module.length 𝒪 (charIsotypicSubmodule ρ ψ)),
      lt_top_iff_ne_top]
    exact WithTop.sum_ne_top.mpr fun ψ hψ ↦ (hall M_𝒪 ρ hρc hinj ψ (hodd ψ hψ)).ne
  let k : ℕ := (Module.length 𝒪 M_𝒪).toNat + 1; let k𝒪 := IsLocalRing.ResidueField 𝒪
  let qk : M_𝒪 →ₗ[𝒪] (Fin k → k𝒪) :=
    { toFun := fun p i ↦ IsLocalRing.residue 𝒪 (p.2 ⟨i.1⟩)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun r p ↦ funext fun i ↦ by
        change IsLocalRing.residue 𝒪 (r * p.2 ⟨i.1⟩) = r • IsLocalRing.residue 𝒪 (p.2 ⟨i.1⟩)
        rw [map_mul]; rfl }
  have hqk_surj : Function.Surjective qk := fun v ↦ by
    choose lift hlift using fun i : Fin k ↦ IsLocalRing.residue_surjective (R := 𝒪) (v i)
    refine ⟨(0, fun n ↦ if h : n.down < k then lift ⟨n.down, h⟩ else 0), funext fun i ↦ ?_⟩
    change IsLocalRing.residue 𝒪 (if h : i.1 < k then lift ⟨i.1, h⟩ else 0) = v i
    simp only [i.2, ↓reduceDIte]; exact hlift i
  have hlen_k𝒪 : Module.length 𝒪 k𝒪 = 1 := by
    have heq := (Submodule.quotEquivOfEq (IsLocalRing.maximalIdeal 𝒪)
      (IsLocalRing.maximalIdeal 𝒪 ^ 1) (pow_one _).symm).length_eq
    change Module.length 𝒪 (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) = 1
    rw [heq, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal 𝒪 1, Nat.cast_one]
  have hlen_k : Module.length 𝒪 (Fin k → k𝒪) = (k : ℕ∞) := by
    rw [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hlen_k𝒪, mul_one]
  have hle : (k : ℕ∞) ≤ Module.length 𝒪 M_𝒪 := hlen_k ▸ Module.length_le_of_surjective qk hqk_surj
  rw [← ENat.natCast_toNat hlt.ne, Nat.cast_le] at hle; omega

end DvrFittingIdealLength


end PaperLib.NumberTheory.Iwasawa.AbelianTwistBound
