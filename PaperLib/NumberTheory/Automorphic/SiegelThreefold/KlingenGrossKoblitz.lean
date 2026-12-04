/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicLfunc
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicGamma
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGrossBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGrossEuler
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGrossApprox

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicInterp

/-!
# Ferrero--Greenberg's $L_p'(0, \chi)$ Formula and Ground Verification at $p = 5$

Textbook proof of the Ferrero--Greenberg formula expressing the $p$-adic derivative $L_p'(0, \chi)$
of the Kubota--Leopoldt $p$-adic Dirichlet $L$-function in terms of Morita's $p$-adic Gamma
function $\Gamma_p(a / d)$, together with an explicit zero-hypothesis ground realization and
non-vanishing sharpness check at $p = 5, d = 4$, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Ferrero--Greenberg Formula**: for an odd prime $p$, $\gcd(d, p) = 1$, an odd
   $\mathcal{O}_K$-valued character $\psi \pmod{d}$, and $\chi = \psi_{d p} \omega_p$,
   $L_p(0, \chi) = -(1 - \psi(p)) B_{1, \psi}$ and
   $L_p'(0, \chi) = \sum_{a = 1}^{d - 1} \psi(a) \log_p(\Gamma_p(a / d)) +
   (1 - \psi(p)) B_{1, \psi} \log_p(d)$ (`gkFerreroGreenberg`).
2. **Ground Realization and Sharpness at $p = 5$**: $\Gamma_5(1/4) \equiv 21 \pmod{25}$,
   $\Gamma_5(1/4)\Gamma_5(3/4) = 1$, $L_5(0, \chi_4 \omega_5) = 0$,
   $L_5'(0, \chi_4 \omega_5) = 2 \log_5(\Gamma_5(1/4))$, and
   $\|2 \log_5(\Gamma_5(1/4))\|_5 = 5^{-1} \ne 0$
   (`gkGrossKoblitz_ground_p5`, `gkGrossKoblitz_sharpness_p5`).

## References

* B. Ferrero and R. Greenberg, *On the behavior of $p$-adic $L$-functions at $s = 0$*, Invent.
  Math. **50** (1978/79), 91--102.
* B. H. Gross and N. Koblitz, *Gauss sums and the $p$-adic $\Gamma$-function*, Ann. of Math.
  **109** (1979), 569--581.
* Y. Morita, *A $p$-adic analogue of the $\Gamma$-function*, J. Fac. Sci. Univ. Tokyo **22**
  (1975), 255--266.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapters 5, 14.
* N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, 2nd ed., GTM **58**,
  Springer, 1984, Chapter II.
-/

public section

noncomputable section

open Filter Finset Topology
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

section LocalHelpers

private lemma fg_ultra_sub_le {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma fg_norm_padicInt {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (x : ℤ_[p]) :
    ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ = ‖x‖ := by
  rw [norm_algebraMap', PadicInt.norm_coe]

private lemma fg_teich_pow_pred {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ZMod p}
    (ha : a ≠ 0) : klTeichmuller p (a.val : ℤ_[p]) ^ (p - 1) = 1 := by
  have hp : p.Prime := Fact.out
  have h1 := ((klTeichmuller_props hp2).1 (a.val : ℤ_[p])).1
  have hnz : klTeichmuller p (a.val : ℤ_[p]) ≠ 0 := by
    rw [ne_eq, (klTeichmuller_props hp2).2.2.2.1, PadicInt.norm_natCast_lt_one_iff]
    intro hd
    exact ha (by rw [← ZMod.natCast_zmod_val a, (ZMod.natCast_eq_zero_iff a.val p).mpr hd])
  exact mul_left_cancel₀ hnz (by rw [← pow_succ', Nat.sub_add_cancel hp.one_le, h1, mul_one])

private lemma fg_bernoulli1_eval (q : ℚ) : (Polynomial.bernoulli 1).eval q = q - 1 / 2 := by
  rw [Polynomial.bernoulli_def]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one]
  ring

private lemma fg_sum_zmod_eq_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : ZMod N → M) : ∑ x : ZMod N, f x = ∑ a ∈ range N, f (a : ZMod N) := by
  refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ mem_range.mpr (ZMod.val_lt x))
    (fun _ _ _ _ h ↦ ZMod.val_injective N h)
    (fun a ha ↦ ⟨(a : ZMod N), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp ha)⟩)
    fun x _ ↦ by rw [ZMod.natCast_zmod_val]

end LocalHelpers

/-! ### 1. Ferrero--Greenberg's Formula for $L_p'(0, \chi)$ -/

section FerreroGreenberg

/-- **Ferrero--Greenberg Formula for $L_p'(0, \chi)$**:
for an odd prime $p$, a complete ultrametric normed field $K / \mathbb{Q}_p$, an integer $d \ge 1$
with $\gcd(d, p) = 1$, and an odd $\mathcal{O}_K$-valued Dirichlet character $\psi$ of modulus $d$
($\psi(-1) = -1$), let $\chi = \psi_{d p} \cdot \omega_p$ of modulus $d p$. Then:
1. $L_p(0, \chi) = -(1 - \psi(p)) B_{1, \psi}$;
2. $\lim_{s \to 0} (L_p(s, \chi) - L_p(0, \chi)) / s =
   \sum_{a = 1}^{d - 1} \psi(a) \log_p(\Gamma_p(a / d)) +
   (1 - \psi(p)) B_{1, \psi} \log_p(d)$. -/
theorem gkFerreroGreenberg {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) [NeZero d]
    (hdp : Nat.Coprime d p) {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
    (ψ : DirichletCharacter K d) (hψ_int : ∀ x, ‖ψ x‖ ≤ 1) (hψ_odd : ψ (-1) = -1) :
    let χ : DirichletCharacter K (d * p) :=
      DirichletCharacter.changeLevel (dvd_mul_right d p) ψ *
        DirichletCharacter.changeLevel (dvd_mul_left p d) (gkTeichChar p hp2 K)
    have hχ_int : ∀ x, ‖χ x‖ ≤ 1 := fun x ↦ by
      rw [MulChar.mul_apply, norm_mul]
      have h1 : ‖DirichletCharacter.changeLevel (dvd_mul_right d p) ψ x‖ ≤ 1 := by
        by_cases hx : IsUnit x
        · rw [gkChangeLevel_apply _ _ hx]; exact hψ_int _
        · rw [MulChar.map_nonunit _ hx, norm_zero]; exact zero_le_one
      have h2 :
          ‖DirichletCharacter.changeLevel (dvd_mul_left p d)
            (gkTeichChar p hp2 K) x‖ ≤ 1 := by
        by_cases hx : IsUnit x
        · rw [gkChangeLevel_apply _ _ hx, gkTeichChar_apply,
            fg_norm_padicInt]; exact PadicInt.norm_le_one _
        · rw [MulChar.map_nonunit _ hx, norm_zero]; exact zero_le_one
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
    klPadicL p hp2 χ hχ_int 0 = -(1 - ψ (p : ZMod d)) * klGenBernoulli 1 ψ ∧
    Tendsto (fun s : ℤ_[p] ↦
        (klPadicL p hp2 χ hχ_int s - klPadicL p hp2 χ hχ_int 0) /
          algebraMap ℚ_[p] K (s : ℚ_[p]))
      (𝓝[≠] (0 : ℤ_[p]))
      (𝓝 ((∑ a ∈ Ico 1 d, ψ (a : ZMod d) *
          algebraMap ℚ_[p] K (klPadicLog p hp2 (gkPadicGamma p (gkDivCoprime p a d hdp)))) +
        (1 - ψ (p : ZMod d)) * klGenBernoulli 1 ψ *
          algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p])))) := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (d * p) := ⟨mul_ne_zero (NeZero.ne d) hp.ne_zero⟩
  have hd_gt2 : 2 < d := by
    by_contra hle; push Not at hle
    have h1 : (-1 : ZMod d) = (1 : ZMod d) := by
      have hd0 := NeZero.pos d; interval_cases d <;> decide
    rw [h1, map_one] at hψ_odd
    exact absurd (by linear_combination hψ_odd : (2 : K) = 0) two_ne_zero
  have _ : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  intro χ hχ_int
  set ωK : DirichletCharacter K (d * p) :=
    DirichletCharacter.changeLevel (dvd_mul_left p d) (gkTeichChar p hp2 K)
  set ψdp : DirichletCharacter K (d * p) := DirichletCharacter.changeLevel (dvd_mul_right d p) ψ
  have hω_eq : DirichletCharacter.changeLevel (dvd_mul_left p d)
      ((klTeichmullerDirichlet p hp2).ringHomComp
        ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom)) = ωK := by
    ext x
    simp only [ωK, gkChangeLevel_apply _ _ x.isUnit, gkTeichChar_apply,
      MulChar.ringHomComp_apply, RingHom.comp_apply, PadicInt.Coe.ringHom_apply,
      klTeichmullerDirichlet_apply]
  have hω_pow : ∀ (x : ZMod (d * p)), IsUnit x → ωK x ^ (p - 1) = 1 := fun x hx ↦ by
    rw [gkChangeLevel_apply _ _ hx, gkTeichChar_apply, ← map_pow, ← PadicInt.coe_pow]
    have hx_ne : (ZMod.castHom (dvd_mul_left p d) (ZMod p) x) ≠ 0 := (hx.map _).ne_zero
    rw [fg_teich_pow_pred hp2 hx_ne, PadicInt.coe_one, map_one]
  have hχ_twist :
      ∀ {n : ℕ}, p - 1 ∣ n → χ * ωK ^ (-((n + 1 : ℕ) : ℤ)) = ψdp :=
    fun {n} hnd ↦ by
      ext x
      have hmul_x : (χ * ωK ^ (-((n + 1 : ℕ) : ℤ))) (x : ZMod (d * p)) =
          ψdp (x : ZMod (d * p)) *
            ((ωK * ωK ^ (-((n + 1 : ℕ) : ℤ))) (x : ZMod (d * p))) := by
        simp only [χ, ψdp, ωK, MulChar.mul_apply]; ring
      rw [hmul_x,
        show (ωK * ωK ^ (-((n + 1 : ℕ) : ℤ))) (x : ZMod (d * p)) = 1 by
          rw [← zpow_one_add,
            show (1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -(n : ℤ) by push_cast; ring,
            zpow_neg, zpow_natCast]
          have h1 : (ωK ^ n) (x : ZMod (d * p)) = 1 := by
            obtain ⟨q, rfl⟩ := hnd
            rw [MulChar.pow_apply_coe, pow_mul, hω_pow _ x.isUnit, one_pow]
          have hinv := congrArg (fun η : DirichletCharacter K (d * p) ↦ η (x : ZMod (d * p)))
            (inv_mul_cancel (ωK ^ n))
          rw [MulChar.mul_apply, h1, mul_one, MulChar.one_apply x.isUnit] at hinv; exact hinv,
        mul_one]
  have hB1_dp : klGenBernoulli 1 ψdp = (1 - ψ (p : ZMod d)) * klGenBernoulli 1 ψ := by
    have h1 := klGenBernoulli_changeLevel_prime_pow (p := p) (n := 1) (M := d) (r := 1)
      le_rfl le_rfl ψ
    rw [Nat.sub_self, pow_zero, mul_one] at h1
    have hcast : klGenBernoulli 1 ψdp =
        klGenBernoulli 1 (DirichletCharacter.changeLevel (dvd_mul_right d (p ^ 1)) ψ) := by
      simp only [klGenBernoulli_eq, pow_one]
      refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
      congr 1
      by_cases hau : IsUnit (a : ZMod (d * p))
      · have hau1 : IsUnit (a : ZMod (d * p ^ 1)) := (ZMod.isUnit_iff_coprime a _).mpr
          (by simpa [pow_one] using (ZMod.isUnit_iff_coprime a _).mp hau)
        rw [gkChangeLevel_apply _ _ hau, map_natCast (ZMod.castHom _ _),
          gkChangeLevel_apply _ _ hau1, map_natCast (ZMod.castHom _ _)]
      · have hau1 : ¬IsUnit (a : ZMod (d * p ^ 1)) := fun hu ↦ hau
          ((ZMod.isUnit_iff_coprime a _).mpr
            (by simpa [pow_one] using (ZMod.isUnit_iff_coprime a _).mp hu))
        rw [MulChar.map_nonunit _ hau, MulChar.map_nonunit _ hau1]
    exact hcast.trans h1
  have hL0 : klPadicL p hp2 χ hχ_int 0 = -(1 - ψ (p : ZMod d)) * klGenBernoulli 1 ψ := by
    have hi := (klPadicL_interp_and_iwasawa hp2 hdp χ hχ_int).1 (n := 1) le_rfl
    rw [hω_eq, show (1 : ℤ_[p]) - ((1 : ℕ) : ℤ_[p]) = 0 by simp,
      show (-((1 : ℕ) : ℤ)) = -((0 + 1 : ℕ) : ℤ) by simp, hχ_twist (dvd_zero _),
      MulChar.map_nonunit ψdp (by
        rw [ZMod.isUnit_iff_coprime]
        exact fun hc ↦ hp.not_dvd_one (hc ▸ Nat.dvd_gcd dvd_rfl (dvd_mul_left p d)))] at hi
    rw [hi, zero_mul, sub_zero, Nat.cast_one, div_one, hB1_dp]; ring
  obtain ⟨D, hD⟩ := gkFerreroGreenberg_deriv_exists hp2 hdp ψ χ rfl hχ_int
  set Target : K :=
    (∑ a ∈ Ico 1 d, ψ (a : ZMod d) *
      algebraMap ℚ_[p] K (klPadicLog p hp2 (gkPadicGamma p (gkDivCoprime p a d hdp)))) +
    (1 - ψ (p : ZMod d)) * klGenBernoulli 1 ψ *
      algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p]))
  have hD_eq : D = Target := by
    let mk : ℕ → ℕ := fun k ↦ (p - 1) * p ^ (2 * k)
    have hs_to0 :
        Tendsto (fun k : ℕ ↦ -((mk k : ℕ) : ℤ_[p])) atTop (𝓝[≠] (0 : ℤ_[p])) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k ↦ neg_ne_zero.mpr
          (Nat.cast_ne_zero.mpr (Nat.mul_pos hp1 (pow_pos hp.pos _)).ne'))
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [norm_neg,
          show (mk k : ℤ_[p]) = ((p - 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * k) by simp [mk],
          norm_mul, norm_pow, PadicInt.norm_p]
        exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _))
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0.le)
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))).comp
          (tendsto_id.const_mul_atTop' (by norm_num : (0 : ℕ) < 2)))
    have hψ_ne1 : ψ ≠ 1 := fun h1 ↦ by
      have h := congrArg (fun η : DirichletCharacter K d ↦ η (-1)) h1
      rw [hψ_odd, MulChar.one_apply isUnit_one.neg] at h
      exact absurd (by linear_combination -h : (2 : K) = 0) two_ne_zero
    have hψ_sum0 : ∑ a ∈ Ico 1 d, ψ (a : ZMod d) = 0 := by
      have h0 := MulChar.sum_eq_zero_of_ne_one hψ_ne1
      rw [fg_sum_zmod_eq_range,
        show range d = insert 0 (Ico 1 d) by
          ext j; simp only [mem_range, mem_insert, mem_Ico]; omega,
        Finset.sum_insert (by simp), Nat.cast_zero, MulChar.map_zero, zero_add] at h0
      exact h0
    have hB1_sum :
        klGenBernoulli 1 ψ = ∑ a ∈ Ico 1 d, ψ (a : ZMod d) * ((a : K) / (d : K)) := by
      rw [klGenBernoulli_eq, Nat.sub_self, pow_zero, one_mul,
        show range d = insert 0 (Ico 1 d) by
          ext j; simp only [mem_range, mem_insert, mem_Ico]; omega,
        Finset.sum_insert (by simp), Nat.cast_zero, MulChar.map_zero, zero_mul, zero_add]
      have hrew : ∀ a ∈ Ico 1 d, ψ (a : ZMod d) *
          algebraMap ℚ K ((Polynomial.bernoulli 1).eval ((a : ℚ) / (d : ℚ))) =
          ψ (a : ZMod d) * ((a : K) / (d : K)) - ψ (a : ZMod d) * (1 / 2 : K) := fun a _ ↦ by
        simp only [fg_bernoulli1_eval, map_sub, map_div₀, map_natCast, map_one, map_ofNat]; ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.sum_mul, hψ_sum0, zero_mul,
        sub_zero]
    let xa : ℕ → ℕ → ℕ := fun k a ↦ ((d : ZMod (p ^ k))⁻¹ * (a : ZMod (p ^ k))).val
    have hxa_mul :
        ∀ (k a : ℕ), ((d * xa k a : ℕ) : ZMod (p ^ k)) = (a : ZMod (p ^ k)) := fun k a ↦ by
      have hdu : IsUnit (d : ZMod (p ^ k)) :=
        (ZMod.isUnit_iff_coprime d (p ^ k)).mpr (hdp.pow_right k)
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _ hdu, one_mul]
    have hxa_mod : ∀ (k a : ℕ), ‖(xa k a : ℤ_[p]) - gkDivCoprime p a d hdp‖ ≤
        (p : ℝ) ^ (-(k : ℤ)) := fun k a ↦ by
      have hd1 : ‖(d : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr hdp.symm
      set ud : ℤ_[p]ˣ := (PadicInt.isUnit_iff.mpr hd1).unit
      have hud : (ud : ℤ_[p]) = (d : ℤ_[p]) := rfl
      have hud_inv : ((ud⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (d : ℤ_[p]) = 1 := by
        rw [← hud, ← Units.val_mul]; simp
      rw [show (xa k a : ℤ_[p]) - gkDivCoprime p a d hdp =
          ((ud⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
            ((d : ℤ_[p]) * (xa k a : ℤ_[p]) - (a : ℤ_[p])) by
            rw [mul_sub, ← mul_assoc, hud_inv, one_mul,
              show ((ud⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (a : ℤ_[p]) = gkDivCoprime p a d hdp by
                rw [← gkDivCoprime_mul p a d hdp, ← mul_assoc, hud_inv, one_mul]]]
      rw [norm_mul, show ‖((ud⁻¹ : ℤ_[p]ˣ) : ℤ_[p])‖ = 1 from
        PadicInt.isUnit_iff.mp (Units.isUnit _), one_mul,
        PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
      obtain ⟨q, hq⟩ : ((p ^ k : ℕ) : ℤ) ∣ ((d * xa k a : ℕ) : ℤ) - (a : ℤ) := by
        rw [← Int.modEq_iff_dvd]
        exact (Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mp
          (hxa_mul k a))).symm
      refine ⟨(q : ℤ_[p]), ?_⟩
      have := congrArg (Int.cast (R := ℤ_[p])) hq; simpa using this
    have hxa_to : ∀ a : ℕ,
        Tendsto (fun k : ℕ ↦ (xa k a : ℤ_[p])) atTop
          (𝓝 (gkDivCoprime p a d hdp)) := fun a ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hxa_mod k a) ?_
      simpa [zpow_neg, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0.le)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    let aInv : ℕ → ℕ := fun a ↦ ((p : ZMod d)⁻¹ * (a : ZMod d)).val
    have haInv_mem : ∀ a ∈ Ico 1 d, aInv a ∈ Ico 1 d := fun a ha ↦ by
      have ha_ne : (a : ZMod d) ≠ 0 := fun h0 ↦ by
        have hdvd := (ZMod.natCast_eq_zero_iff a d).mp h0
        have := Nat.le_of_dvd (mem_Ico.mp ha).1 hdvd; have := (mem_Ico.mp ha).2; omega
      have hpu : IsUnit (p : ZMod d) := (ZMod.isUnit_iff_coprime p d).mpr hdp.symm
      have hne : (p : ZMod d)⁻¹ * (a : ZMod d) ≠ 0 := fun h0 ↦ ha_ne (by
        have := congrArg ((p : ZMod d) * ·) h0
        rwa [mul_zero, ← mul_assoc, ZMod.mul_inv_of_unit _ hpu, one_mul] at this)
      exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun h0 ↦ hne (by
        dsimp only [aInv] at h0
        rw [← ZMod.natCast_zmod_val ((p : ZMod d)⁻¹ * (a : ZMod d)), h0, Nat.cast_zero])),
        ZMod.val_lt _⟩
    have haInv_mul : ∀ a ∈ Ico 1 d, ∃ w < p, p * aInv a = a + w * d := fun a ha ↦ by
      have hpu : IsUnit (p : ZMod d) := (ZMod.isUnit_iff_coprime p d).mpr hdp.symm
      have hmod : ((p * aInv a : ℕ) : ZMod d) = (a : ZMod d) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc, ZMod.mul_inv_of_unit _ hpu, one_mul]
      have hge : a ≤ p * aInv a := by
        by_contra hlt; push Not at hlt
        have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mp hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt (hlt.trans (mem_Ico.mp ha).2),
          Nat.mod_eq_of_lt (mem_Ico.mp ha).2] at h1; omega
      obtain ⟨w, hw⟩ :=
        (Nat.modEq_iff_dvd' hge).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hmod).symm
      have hlt_p : w < p := by
        have ha' := (mem_Ico.mp (haInv_mem a ha)).2
        have hadd : d * w + a = p * aInv a := by rw [← hw, Nat.sub_add_cancel hge]
        have hlt_pd : p * aInv a < p * d := Nat.mul_lt_mul_of_pos_left ha' hp.pos
        have : w * d < p * d := by nlinarith
        exact (Nat.mul_lt_mul_right (by omega : 0 < d)).mp this
      exact ⟨w, hlt_p, by rw [mul_comm w d, ← hw, Nat.add_sub_of_le hge]⟩
    have hxa_count : ∀ (k : ℕ), 2 ≤ k → d < p ^ (k - 1) → ∀ a ∈ Ico 1 d,
        ((range (xa k a)).filter (fun t ↦ ¬p ∣ t)).card = xa k a - xa (k - 1) (aInv a) ∧
        xa (k - 1) (aInv a) ≤ xa k a := by
      intro k hk hdk a ha
      obtain ⟨w, hwp, hpa⟩ := haInv_mul a ha
      set y := xa (k - 1) (aInv a)
      have hy_pos : 1 ≤ y := by
        by_contra h0; push Not at h0
        have hy0 : y = 0 := by omega
        have h1 := hxa_mul (k - 1) (aInv a)
        rw [show xa (k - 1) (aInv a) = 0 from hy0, mul_zero, Nat.cast_zero] at h1
        have hdvd := (ZMod.natCast_eq_zero_iff (aInv a) (p ^ (k - 1))).mp h1.symm
        have := Nat.le_of_dvd (mem_Ico.mp (haInv_mem a ha)).1 hdvd
        have := (mem_Ico.mp (haInv_mem a ha)).2; omega
      have hy_lt : y < p ^ (k - 1) := ZMod.val_lt _
      have hxa_eq : xa k a = p * y - w := by
        have hpy_ge : w ≤ p * y := by nlinarith
        have hpy_lt : p * y - w < p ^ k := by
          have : p * y < p ^ k := by
            calc p * y < p * p ^ (k - 1) := Nat.mul_lt_mul_of_pos_left hy_lt hp.pos
              _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
          omega
        have hmod_y : d * y ≡ aInv a [MOD p ^ (k - 1)] :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp (hxa_mul (k - 1) (aInv a))
        have hmod_pk : ((d * (p * y - w) : ℕ) : ZMod (p ^ k)) = (a : ZMod (p ^ k)) := by
          have h1 : p * (d * y) ≡ p * aInv a [MOD p ^ k] := by
            rw [show p ^ k = p * p ^ (k - 1) by
              rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)], Nat.modEq_iff_dvd]
            rw [Nat.modEq_iff_dvd] at hmod_y
            obtain ⟨q, hq⟩ := hmod_y
            refine ⟨q, ?_⟩; push_cast at hq ⊢; linear_combination (p : ℤ) * hq
          have h2 : ((p * (d * y) : ℕ) : ZMod (p ^ k)) = ((p * aInv a : ℕ) : ZMod (p ^ k)) :=
            (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
          rw [hpa] at h2
          rw [Nat.mul_sub, Nat.cast_sub (by nlinarith : d * w ≤ d * (p * y))]
          have : ((d * (p * y) : ℕ) : ZMod (p ^ k)) = ((a + w * d : ℕ) : ZMod (p ^ k)) := by
            simpa [mul_left_comm] using h2
          rw [this]; push_cast; ring
        have hdu : IsUnit (d : ZMod (p ^ k)) :=
          (ZMod.isUnit_iff_coprime d (p ^ k)).mpr (hdp.pow_right k)
        have hval_eq :
            ((p * y - w : ℕ) : ZMod (p ^ k)) = (d : ZMod (p ^ k))⁻¹ * (a : ZMod (p ^ k)) := by
          rw [← hmod_pk, Nat.cast_mul, ← mul_assoc, ZMod.inv_mul_of_unit _ hdu, one_mul]
        rw [show xa k a = ((d : ZMod (p ^ k))⁻¹ * (a : ZMod (p ^ k))).val from rfl, ← hval_eq,
          ZMod.val_natCast_of_lt hpy_lt]
      have hcard_p : ((range (xa k a)).filter (fun t ↦ p ∣ t)).card = y := by
        rw [hxa_eq]
        refine (Finset.card_bij (fun t _ ↦ t / p)
          (fun t ht ↦ by
            simp only [mem_filter, mem_range] at ht ⊢
            exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [mul_comm]; omega))
          (fun t₁ ht₁ t₂ ht₂ h ↦ by
            simp only [mem_filter] at ht₁ ht₂
            rw [← Nat.mul_div_cancel' ht₁.2, ← Nat.mul_div_cancel' ht₂.2, h])
          (fun j hj ↦ ⟨p * j, mem_filter.mpr ⟨mem_range.mpr (by
            have hj1 : j + 1 ≤ y := mem_range.mp hj
            have hle : p * j + p ≤ p * y := by nlinarith
            omega), dvd_mul_right p j⟩,
            Nat.mul_div_cancel_left j hp.pos⟩)).trans (Finset.card_range y)
      have htot := Finset.card_filter_add_card_filter_not (s := range (xa k a)) (fun t ↦ p ∣ t)
      rw [Finset.card_range, hcard_p] at htot
      exact ⟨by omega, by have := hp.two_le; nlinarith⟩
    let Tk : ℕ → K := fun k ↦
      (∑ a ∈ Ico 1 d, ψ (a : ZMod d) * (algebraMap ℚ_[p] K
          (klPadicLog p hp2 (gkPadicGamma p (xa k a : ℤ_[p]))) +
        algebraMap ℚ_[p] K
          (((xa k a : ℤ_[p]) - (xa (k - 1) (aInv a) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) *
          (algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p])) + 1))) -
      klGenBernoulli 1 ψdp
    have hTk_lim : Tendsto Tk atTop (𝓝 Target) := by
      have hsum_lim : Tendsto (fun k : ℕ ↦ ∑ a ∈ Ico 1 d, ψ (a : ZMod d) *
          (algebraMap ℚ_[p] K (klPadicLog p hp2 (gkPadicGamma p (xa k a : ℤ_[p]))) +
          algebraMap ℚ_[p] K
            (((xa k a : ℤ_[p]) - (xa (k - 1) (aInv a) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) *
            (algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p])) + 1)))
          atTop (𝓝 (∑ a ∈ Ico 1 d, ψ (a : ZMod d) *
            (algebraMap ℚ_[p] K (klPadicLog p hp2 (gkPadicGamma p (gkDivCoprime p a d hdp))) +
            algebraMap ℚ_[p] K
              ((gkDivCoprime p a d hdp - gkDivCoprime p (aInv a) d hdp : ℤ_[p]) : ℚ_[p]) *
              (algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p])) + 1)))) := by
        have hterm : ∀ a : ℕ, Tendsto (fun k : ℕ ↦ ψ (a : ZMod d) *
            (algebraMap ℚ_[p] K (klPadicLog p hp2 (gkPadicGamma p (xa k a : ℤ_[p]))) +
            algebraMap ℚ_[p] K
              (((xa k a : ℤ_[p]) - (xa (k - 1) (aInv a) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) *
              (algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p])) + 1)))
            atTop (𝓝 (ψ (a : ZMod d) *
              (algebraMap ℚ_[p] K (klPadicLog p hp2 (gkPadicGamma p (gkDivCoprime p a d hdp))) +
              algebraMap ℚ_[p] K
                ((gkDivCoprime p a d hdp - gkDivCoprime p (aInv a) d hdp : ℤ_[p]) : ℚ_[p]) *
                (algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p])) + 1)))) := fun a ↦ by
          refine tendsto_const_nhds.mul (Tendsto.add ?_ ?_)
          · exact (((continuous_algebraMap ℚ_[p] K).comp
              ((klPadicLog_mul_and_continuous hp2).2.comp
                (gkPadicGamma_props hp2).2.2.2.1)).tendsto _).comp (hxa_to a)
          · refine Tendsto.mul ?_ tendsto_const_nhds
            have h1 : Tendsto (fun k : ℕ ↦ (xa (k - 1) (aInv a) : ℤ_[p])) atTop
                (𝓝 (gkDivCoprime p (aInv a) d hdp)) :=
              (hxa_to (aInv a)).comp (tendsto_sub_atTop_nat 1)
            exact (((continuous_algebraMap ℚ_[p] K).comp
              PadicInt.isOpenEmbedding_coe.continuous).tendsto _).comp ((hxa_to a).sub h1)
        have hfin : ∀ S : Finset ℕ, Tendsto (fun k : ℕ ↦ ∑ a ∈ S, ψ (a : ZMod d) *
            (algebraMap ℚ_[p] K (klPadicLog p hp2 (gkPadicGamma p (xa k a : ℤ_[p]))) +
            algebraMap ℚ_[p] K
              (((xa k a : ℤ_[p]) - (xa (k - 1) (aInv a) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) *
              (algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p])) + 1)))
            atTop (𝓝 (∑ a ∈ S, ψ (a : ZMod d) *
              (algebraMap ℚ_[p] K (klPadicLog p hp2 (gkPadicGamma p (gkDivCoprime p a d hdp))) +
              algebraMap ℚ_[p] K
                ((gkDivCoprime p a d hdp - gkDivCoprime p (aInv a) d hdp : ℤ_[p]) : ℚ_[p]) *
                (algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p])) + 1)))) := fun S ↦ by
          induction S using Finset.cons_induction with
          | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
          | cons a s has ih =>
            simp only [Finset.sum_cons]; exact (hterm a).add ih
        exact hfin (Ico 1 d)
      have hlim_eq : (∑ a ∈ Ico 1 d, ψ (a : ZMod d) *
          (algebraMap ℚ_[p] K (klPadicLog p hp2 (gkPadicGamma p (gkDivCoprime p a d hdp))) +
          algebraMap ℚ_[p] K
            ((gkDivCoprime p a d hdp - gkDivCoprime p (aInv a) d hdp : ℤ_[p]) : ℚ_[p]) *
            (algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p])) + 1))) -
          klGenBernoulli 1 ψdp = Target := by
        have hdiv_K : ∀ a : ℕ,
            algebraMap ℚ_[p] K ((gkDivCoprime p a d hdp : ℤ_[p]) : ℚ_[p]) =
              (a : K) / (d : K) :=
          fun a ↦ by
            have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
            have h1 := congrArg (fun z : ℤ_[p] ↦ algebraMap ℚ_[p] K (z : ℚ_[p]))
              (gkDivCoprime_mul p a d hdp)
            simp only [PadicInt.coe_mul, PadicInt.coe_natCast, map_mul, map_natCast] at h1
            exact eq_div_of_mul_eq hd_ne (by rw [mul_comm]; exact h1)
        have hlin : ∑ a ∈ Ico 1 d, ψ (a : ZMod d) *
            algebraMap ℚ_[p] K
              ((gkDivCoprime p a d hdp - gkDivCoprime p (aInv a) d hdp : ℤ_[p]) : ℚ_[p]) =
            (1 - ψ (p : ZMod d)) * klGenBernoulli 1 ψ := by
          have hrew : ∀ a ∈ Ico 1 d, ψ (a : ZMod d) *
              algebraMap ℚ_[p] K
                ((gkDivCoprime p a d hdp - gkDivCoprime p (aInv a) d hdp : ℤ_[p]) : ℚ_[p]) =
              ψ (a : ZMod d) * ((a : K) / (d : K)) -
                ψ (p : ZMod d) * (ψ (aInv a : ZMod d) * ((aInv a : K) / (d : K))) :=
            fun a _ ↦ by
              rw [PadicInt.coe_sub, map_sub, hdiv_K a, hdiv_K (aInv a), mul_sub]
              congr 1
              have hpu : IsUnit (p : ZMod d) := (ZMod.isUnit_iff_coprime p d).mpr hdp.symm
              have hpa : (p : ZMod d) * (aInv a : ZMod d) = (a : ZMod d) := by
                dsimp only [aInv]; rw [ZMod.natCast_zmod_val, ← mul_assoc,
                  ZMod.mul_inv_of_unit _ hpu, one_mul]
              rw [← hpa, map_mul]; ring
          rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hB1_sum]
          have hbij : ∑ a ∈ Ico 1 d, ψ (aInv a : ZMod d) * ((aInv a : K) / (d : K)) =
              ∑ b ∈ Ico 1 d, ψ (b : ZMod d) * ((b : K) / (d : K)) := by
            have hpu : IsUnit (p : ZMod d) := (ZMod.isUnit_iff_coprime p d).mpr hdp.symm
            refine Finset.sum_bij (fun a _ ↦ aInv a) (fun a ha ↦ haInv_mem a ha)
              (fun a₁ ha₁ a₂ ha₂ h ↦ by
                have h1 :
                    (p : ZMod d)⁻¹ * (a₁ : ZMod d) = (p : ZMod d)⁻¹ * (a₂ : ZMod d) :=
                  ZMod.val_injective d h
                have h2 := congrArg ((p : ZMod d) * ·) h1
                rw [← mul_assoc, ← mul_assoc, ZMod.mul_inv_of_unit _ hpu, one_mul,
                  one_mul] at h2
                have hm := (ZMod.natCast_eq_natCast_iff' a₁ a₂ d).mp h2
                rw [Nat.mod_eq_of_lt (mem_Ico.mp ha₁).2,
                  Nat.mod_eq_of_lt (mem_Ico.mp ha₂).2] at hm; exact hm)
              (fun b hb ↦ by
                set a := ((p : ZMod d) * (b : ZMod d)).val
                have hb_ne : (b : ZMod d) ≠ 0 := fun h0 ↦ by
                  have := Nat.le_of_dvd (mem_Ico.mp hb).1 ((ZMod.natCast_eq_zero_iff b d).mp h0)
                  have := (mem_Ico.mp hb).2; omega
                have ha_ne : (p : ZMod d) * (b : ZMod d) ≠ 0 := fun h0 ↦ hb_ne (by
                  have := congrArg ((p : ZMod d)⁻¹ * ·) h0
                  rwa [mul_zero, ← mul_assoc, ZMod.inv_mul_of_unit _ hpu, one_mul] at this)
                refine ⟨a, mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ ha_ne (by
                  dsimp only [a] at h0
                  rw [← ZMod.natCast_zmod_val ((p : ZMod d) * (b : ZMod d)), h0, Nat.cast_zero]),
                  ZMod.val_lt _⟩, ?_⟩
                dsimp only [aInv, a]
                rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.inv_mul_of_unit _ hpu, one_mul,
                  ZMod.val_natCast_of_lt (mem_Ico.mp hb).2])
              fun _ _ ↦ rfl
          rw [hbij, ← hB1_sum]; ring
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
        rw [hlin, hB1_dp]; dsimp only [Target]; ring
      exact hlim_eq ▸ hsum_lim.sub tendsto_const_nhds
    have hdiff_to0 : Tendsto (fun k : ℕ ↦
        (klPadicL p hp2 χ hχ_int (-((mk k : ℕ) : ℤ_[p])) - klPadicL p hp2 χ hχ_int 0) /
          algebraMap ℚ_[p] K ((-((mk k : ℕ) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) - Tk k)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (show Tendsto (fun k : ℕ ↦ (p : ℝ) ^ (3 : ℤ) * (p : ℝ)⁻¹ ^ k) atTop (𝓝 0) by
          simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
            (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))))
      obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, 2 ≤ K₀ ∧ d < p ^ (K₀ - 1) := by
        have hgt : ∀ n : ℕ, n < p ^ n := fun n ↦ by
          induction n with
          | zero => norm_num
          | succ u ih => rw [pow_succ]; have := hp.two_le; nlinarith
        exact ⟨max 2 (d + 1), le_max_left _ _,
          (hgt d).trans_le (Nat.pow_le_pow_right hp.pos (by omega))⟩
      filter_upwards [Filter.eventually_ge_atTop K₀] with k hk
      have hk2 : 2 ≤ k := hK₀.1.trans hk
      have hdk : d < p ^ (k - 1) := hK₀.2.trans_le (Nat.pow_le_pow_right hp.pos (by omega))
      set m := mk k
      set M : ℕ := d * p ^ k
      have _ : NeZero M := ⟨mul_ne_zero (NeZero.ne d) (pow_ne_zero k hp.ne_zero)⟩
      have hm_pos : 1 ≤ m := Nat.mul_pos hp1 (pow_pos hp.pos _)
      have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hM_ne : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
      have hM_eq : M = (d * p) * p ^ (k - 1) := by
        dsimp only [M]; rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      let ψM : DirichletCharacter K M :=
        DirichletCharacter.changeLevel (hM_eq ▸ dvd_mul_right (d * p) (p ^ (k - 1))) ψdp
      have hLm : klPadicL p hp2 χ hχ_int (-((m : ℕ) : ℤ_[p])) =
          -(klGenBernoulli (m + 1) ψdp / ((m + 1 : ℕ) : K)) := by
        have hi := (klPadicL_interp_and_iwasawa hp2 hdp χ hχ_int).1 (n := m + 1) (by omega)
        rw [hω_eq, show (1 : ℤ_[p]) - ((m + 1 : ℕ) : ℤ_[p]) = -((m : ℕ) : ℤ_[p]) by
            push_cast; ring,
          hχ_twist (dvd_mul_right (p - 1) _),
          MulChar.map_nonunit ψdp (by
            rw [ZMod.isUnit_iff_coprime]
            exact fun hc ↦ hp.not_dvd_one
              (hc ▸ Nat.dvd_gcd dvd_rfl (dvd_mul_left p d)))] at hi
        rw [hi, zero_mul, sub_zero, neg_one_mul]
      have hψM_apply : ∀ b : ℕ, ψM (b : ZMod M) = if p ∣ b then 0 else ψ (b : ZMod d) :=
        fun b ↦ by
          by_cases hpb : p ∣ b
          · rw [ite_eq_left hpb]
            exact MulChar.map_nonunit _ (by
              rw [ZMod.isUnit_iff_coprime]
              exact fun hc ↦ hp.not_dvd_one (hc ▸ Nat.dvd_gcd hpb
                (dvd_mul_of_dvd_right (dvd_pow_self p (by omega : k ≠ 0)) d)))
          · rw [ite_eq_right hpb]
            by_cases hdb : Nat.Coprime b d
            · have hbu : IsUnit (b : ZMod M) := (ZMod.isUnit_iff_coprime b M).mpr
                (hdb.mul_right ((hp.coprime_iff_not_dvd.mpr hpb).symm.pow_right k))
              have hbu_dp : IsUnit (b : ZMod (d * p)) := (ZMod.isUnit_iff_coprime b (d * p)).mpr
                (hdb.mul_right (hp.coprime_iff_not_dvd.mpr hpb).symm)
              rw [gkChangeLevel_apply _ _ hbu, map_natCast (ZMod.castHom _ _),
                gkChangeLevel_apply _ _ hbu_dp, map_natCast (ZMod.castHom _ _)]
            · have hnu1 : ¬IsUnit (b : ZMod M) := fun hu ↦ hdb
                (((ZMod.isUnit_iff_coprime b M).mp hu).coprime_dvd_right (dvd_mul_right d _))
              have hnu2 : ¬IsUnit (b : ZMod d) := fun hu ↦ hdb
                ((ZMod.isUnit_iff_coprime b d).mp hu)
              rw [MulChar.map_nonunit _ hnu1, MulChar.map_nonunit _ hnu2]
      have hB1_M : klGenBernoulli 1 ψdp =
          (∑ b ∈ range M, ψM (b : ZMod M) * (b : K)) / (M : K) := by
        have h1 := klGenBernoulli_changeLevel_prime_pow (p := p) (n := 1) (M := d * p)
          (r := k - 1) le_rfl (by omega) ψdp
        have hp0' : ψdp (p : ZMod (d * p)) = 0 := MulChar.map_nonunit _ (by
          rw [ZMod.isUnit_iff_coprime]
          exact fun hc ↦ hp.not_dvd_one (hc ▸ Nat.dvd_gcd dvd_rfl (dvd_mul_left p d)))
        rw [hp0', zero_mul, sub_zero, one_mul] at h1
        have hBM1 : klGenBernoulli 1 ψM = klGenBernoulli 1 ψdp := by
          have hcast_B : klGenBernoulli 1 ψM =
              klGenBernoulli 1
                (DirichletCharacter.changeLevel (dvd_mul_right (d * p) (p ^ (k - 1))) ψdp) := by
            simp only [klGenBernoulli_eq]
            have hM_q : (M : ℚ) = ((d * p * p ^ (k - 1) : ℕ) : ℚ) := congrArg Nat.cast hM_eq
            rw [hM_q, show (M : K) = ((d * p * p ^ (k - 1) : ℕ) : K) from congrArg Nat.cast hM_eq,
              show range M = range (d * p * p ^ (k - 1)) from congrArg range hM_eq]
            refine congrArg _ (Finset.sum_congr rfl fun b _ ↦ ?_)
            congr 1
            by_cases hpb : p ∣ b
            · rw [hψM_apply, ite_eq_left hpb]
              symm; exact MulChar.map_nonunit _ (by
                rw [ZMod.isUnit_iff_coprime]
                exact fun hc ↦ hp.not_dvd_one (hc ▸ Nat.dvd_gcd hpb
                  (dvd_mul_of_dvd_right (dvd_pow_self p (by omega : k - 1 ≠ 0)) _)))
            · rw [hψM_apply, ite_eq_right hpb]
              by_cases hdb : Nat.Coprime b d
              · have hbu : IsUnit (b : ZMod (d * p * p ^ (k - 1))) :=
                  (ZMod.isUnit_iff_coprime b _).mpr ((hdb.mul_right
                    (hp.coprime_iff_not_dvd.mpr hpb).symm).mul_right
                      ((hp.coprime_iff_not_dvd.mpr hpb).symm.pow_right (k - 1)))
                have hbu_dp : IsUnit (b : ZMod (d * p)) :=
                  (ZMod.isUnit_iff_coprime b (d * p)).mpr
                    (hdb.mul_right (hp.coprime_iff_not_dvd.mpr hpb).symm)
                rw [gkChangeLevel_apply _ _ hbu, map_natCast (ZMod.castHom _ _),
                  gkChangeLevel_apply _ _ hbu_dp, map_natCast (ZMod.castHom _ _)]
              · have hnu1 : ¬IsUnit (b : ZMod (d * p * p ^ (k - 1))) := fun hu ↦ hdb
                  (((ZMod.isUnit_iff_coprime b _).mp hu).coprime_dvd_right
                    (dvd_trans (dvd_mul_right d p) (dvd_mul_right _ _)))
                have hnu2 : ¬IsUnit (b : ZMod d) := fun hu ↦ hdb
                  ((ZMod.isUnit_iff_coprime b d).mp hu)
                rw [MulChar.map_nonunit _ hnu1, MulChar.map_nonunit _ hnu2]
          exact hcast_B.trans h1
        rw [← hBM1, klGenBernoulli_eq, Nat.sub_self, pow_zero, one_mul]
        have hψM_sum0 : ∑ b ∈ range M, ψM (b : ZMod M) = 0 := by
          rw [← fg_sum_zmod_eq_range]
          refine MulChar.sum_eq_zero_of_ne_one fun h1' ↦ ?_
          have h := congrArg (fun η : DirichletCharacter K M ↦ η (-1)) h1'
          have hneg1 : ψM (-1 : ZMod M) = -1 := by
            have h1u : IsUnit (-1 : ZMod M) := isUnit_one.neg
            have h1u_dp : IsUnit (-1 : ZMod (d * p)) := isUnit_one.neg
            rw [gkChangeLevel_apply _ _ h1u, map_neg, map_one,
              gkChangeLevel_apply _ _ h1u_dp, map_neg, map_one, hψ_odd]
          rw [hneg1, MulChar.one_apply isUnit_one.neg] at h
          exact absurd (by linear_combination -h : (2 : K) = 0) two_ne_zero
        have hrew : ∀ b ∈ range M, ψM (b : ZMod M) *
            algebraMap ℚ K ((Polynomial.bernoulli 1).eval ((b : ℚ) / (M : ℚ))) =
            ψM (b : ZMod M) * (b : K) / (M : K) - ψM (b : ZMod M) * (1 / 2 : K) := fun b _ ↦ by
          simp only [fg_bernoulli1_eval, map_sub, map_div₀, map_natCast, map_one, map_ofNat]
          ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.sum_div,
          ← Finset.sum_mul, hψM_sum0, zero_mul, sub_zero]
      set S_log : K := (∑ b ∈ range M, ψM (b : ZMod M) * (b : K) *
        algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p]))) / (M : K)
      have hSlog_diff :
          ‖S_log - (Tk k + klGenBernoulli 1 ψdp)‖ ≤
            (p : ℝ) ^ (2 : ℤ) * (p : ℝ)⁻¹ ^ k := by
        simpa only [S_log, Tk, sub_add_cancel] using gkLogSum_approx hp2 hd_gt2 hdp hk2 hdk ψ
          hψ_int hψ_sum0 xa (fun _ _ ↦ rfl) aInv (hxa_count k hk2 hdk)
      have hrem_bd := gkBernoulli_rem_bound hp2 hdp hk2 ψ hψ_int hψ_odd
      have hmain_eq :
          (klPadicL p hp2 χ hχ_int (-((m : ℕ) : ℤ_[p])) - klPadicL p hp2 χ hχ_int 0) /
            algebraMap ℚ_[p] K ((-((m : ℕ) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) - Tk k =
          (1 / ((m + 1 : ℕ) : K)) *
            ((∑ b ∈ range M, ψM (b : ZMod M) * (b : K) *
                (((b : K) ^ m - 1) / (m : K) -
                  algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p])))) / (M : K)) +
          ((1 / ((m + 1 : ℕ) : K)) * (S_log - klGenBernoulli 1 ψdp) - Tk k) +
          (klGenBernoulli (m + 1) ψdp / ((m + 1 : ℕ) : K) -
            (∑ b ∈ range M, ψM (b : ZMod M) * (b : K) ^ (m + 1)) /
              (((m + 1 : ℕ) : K) * (M : K))) / (m : K) := by
        rw [hLm, hL0, neg_mul, ← hB1_dp, PadicInt.coe_neg, PadicInt.coe_natCast, map_neg,
          map_natCast,
          show (-(klGenBernoulli (m + 1) ψdp / ((m + 1 : ℕ) : K)) - -klGenBernoulli 1 ψdp) /
              -(m : K) =
            (klGenBernoulli (m + 1) ψdp / ((m + 1 : ℕ) : K) - klGenBernoulli 1 ψdp) / (m : K) by
            field_simp [hm_ne]; ring]
        have hsub_s : ∑ b ∈ range M, ψM (b : ZMod M) * (b : K) *
              (((b : K) ^ m - 1) / (m : K) -
                algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p]))) =
            (∑ b ∈ range M, ψM (b : ZMod M) * (b : K) ^ (m + 1)) / (m : K) -
            (∑ b ∈ range M, ψM (b : ZMod M) * (b : K)) / (m : K) -
            ∑ b ∈ range M, ψM (b : ZMod M) * (b : K) *
              algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p])) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_div]
          congr 1; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ by rw [pow_succ]; field_simp [hm_ne]
        dsimp only [S_log]; rw [hsub_s, hB1_M]; field_simp [hm_ne, hm1_ne, hM_ne]; push_cast; ring
      rw [hmain_eq]
      have hm1_norm : ‖((m + 1 : ℕ) : K)‖ = 1 := by
        rw [show ((m + 1 : ℕ) : K) =
              algebraMap ℚ_[p] K (((m + 1 : ℕ) : ℤ_[p]) : ℚ_[p]) by simp,
          fg_norm_padicInt, PadicInt.norm_natCast_eq_one_iff]
        refine hp.coprime_iff_not_dvd.mpr fun hd ↦ hp.not_dvd_one ?_
        have hpm : p ∣ m := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
        exact (Nat.dvd_add_right hpm).mp hd
      have hM_norm : ‖(M : K)‖ = (p : ℝ)⁻¹ ^ k := by
        rw [show (M : K) =
              algebraMap ℚ_[p] K (((d : ℤ_[p]) * (p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) by
                simp [M],
          fg_norm_padicInt, norm_mul, norm_pow,
          PadicInt.norm_natCast_eq_one_iff.mpr hdp.symm, one_mul, PadicInt.norm_p]
      have hlogpow_bd : ‖(1 / ((m + 1 : ℕ) : K)) *
          ((∑ b ∈ range M, ψM (b : ZMod M) * (b : K) *
            (((b : K) ^ m - 1) / (m : K) -
              algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p])))) / (M : K))‖ ≤
          (p : ℝ) ^ (3 : ℤ) * (p : ℝ)⁻¹ ^ k := by
        rw [norm_mul, norm_div, norm_one, hm1_norm, div_one, one_mul, norm_div, hM_norm]
        have hsum_bd : ‖∑ b ∈ range M, ψM (b : ZMod M) * (b : K) *
            (((b : K) ^ m - 1) / (m : K) -
              algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p])))‖ ≤
            (p : ℝ)⁻¹ ^ (2 * k) := by
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ ↦ ?_
          by_cases hpb : p ∣ b
          · have hψ0 : ψM (b : ZMod M) = 0 := by rw [hψM_apply, ite_eq_left hpb]
            rw [hψ0, zero_mul, zero_mul, norm_zero]; positivity
          · have hψM_le : ‖ψM (b : ZMod M)‖ ≤ 1 := by
              rw [hψM_apply, ite_eq_right hpb]; exact hψ_int _
            rw [norm_mul, norm_mul]
            refine (mul_le_of_le_one_left (norm_nonneg _)
              ((mul_le_of_le_one_left (norm_nonneg _) hψM_le).trans (by
                rw [show (b : K) = algebraMap ℚ_[p] K ((b : ℤ_[p]) : ℚ_[p]) by simp,
                  fg_norm_padicInt]; exact PadicInt.norm_le_one _))).trans ?_
            have hb1 : ‖(b : ℤ_[p])‖ = 1 :=
              PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hpb)
            have hdb : ‖klDiamond p hp2 (b : ℤ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ :=
              (klDiamond_props hp2).2.1 hb1
            have hbm : (b : ℤ_[p]) ^ m =
                klPadicPow p (klDiamond p hp2 (b : ℤ_[p])) (m : ℤ_[p]) := by
              rw [(klPadicPow_props hp2 hdb).2.1]
              conv_lhs => rw [← (klDiamond_props hp2).1 hb1]
              rw [mul_pow]
              have hω : klTeichmuller p (b : ℤ_[p]) ^ (p - 1) = 1 := by
                have h1 := ((klTeichmuller_props hp2).1 (b : ℤ_[p])).1
                have hnz : klTeichmuller p (b : ℤ_[p]) ≠ 0 := by
                  rw [ne_eq, (klTeichmuller_props hp2).2.2.2.1]; linarith
                exact mul_left_cancel₀ hnz (by
                  rw [← pow_succ', Nat.sub_add_cancel hp.one_le, h1, mul_one])
              rw [show m = (p - 1) * p ^ (2 * k) from rfl, pow_mul, hω, one_pow, one_mul]
            let db : ℤ_[p] := klDiamond p hp2 (b : ℤ_[p])
            have hK_eq : ((b : K) ^ m - 1) / (m : K) -
                algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p])) =
                algebraMap ℚ_[p] K ((((klPadicPow p db (m : ℤ_[p]) - 1 : ℤ_[p]) : ℚ_[p]) -
                  ((m : ℤ_[p]) : ℚ_[p]) * klPadicLogUnit p db) / (m : ℚ_[p])) := by
              rw [klPadicLog_eq, ite_eq_left hb1, map_div₀, map_sub, map_mul,
                PadicInt.coe_natCast, map_natCast, ← hbm, PadicInt.coe_sub, PadicInt.coe_pow,
                PadicInt.coe_natCast, PadicInt.coe_one, map_sub, map_pow, map_natCast, map_one]
              dsimp only [db]; field_simp [hm_ne]
            rw [hK_eq, norm_algebraMap', norm_div]
            have hm_norm : ‖(m : ℤ_[p])‖ = (p : ℝ)⁻¹ ^ (2 * k) := by
              rw [show (m : ℤ_[p]) =
                  ((p - 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * k) by simp [m, mk],
                norm_mul, PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr
                  (Nat.not_dvd_of_pos_of_lt hp1 (Nat.sub_lt hp.pos one_pos))),
                one_mul, norm_pow, PadicInt.norm_p]
            have hm_q_norm : ‖(m : ℚ_[p])‖ = (p : ℝ)⁻¹ ^ (2 * k) := by
              rw [← PadicInt.coe_natCast, PadicInt.norm_coe, hm_norm]
            have h2 := (gkPadicPow_taylor_second hp2 hdb).1 (m : ℤ_[p])
            calc _ ≤ (‖(m : ℤ_[p])‖ ^ 2 * (p : ℝ)⁻¹) / ‖(m : ℚ_[p])‖ :=
                  div_le_div_of_nonneg_right h2 (norm_nonneg _)
              _ = (p : ℝ)⁻¹ ^ (2 * k) * (p : ℝ)⁻¹ := by
                  rw [hm_norm, hm_q_norm, sq, mul_assoc,
                    mul_div_cancel_left₀ _ (by positivity)]
              _ ≤ (p : ℝ)⁻¹ ^ (2 * k) := mul_le_of_le_one_right (by positivity)
                  (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le))
        calc _ ≤ (p : ℝ)⁻¹ ^ (2 * k) / (p : ℝ)⁻¹ ^ k :=
              div_le_div_of_nonneg_right hsum_bd (by positivity)
          _ = (p : ℝ)⁻¹ ^ k := by
              rw [show 2 * k = k + k by ring, pow_add, mul_div_cancel_right₀ _ (by positivity)]
          _ ≤ (p : ℝ) ^ (3 : ℤ) * (p : ℝ)⁻¹ ^ k :=
              le_mul_of_one_le_left (by positivity)
                (one_le_zpow₀ (by exact_mod_cast hp.one_le) (by norm_num))
      have hTk_scale_bd :
          ‖(1 / ((m + 1 : ℕ) : K)) * (S_log - klGenBernoulli 1 ψdp) - Tk k‖ ≤
          (p : ℝ) ^ (3 : ℤ) * (p : ℝ)⁻¹ ^ k := by
        rw [show (1 / ((m + 1 : ℕ) : K)) * (S_log - klGenBernoulli 1 ψdp) - Tk k =
            (1 / ((m + 1 : ℕ) : K)) * (S_log - (Tk k + klGenBernoulli 1 ψdp)) -
            ((m : K) / ((m + 1 : ℕ) : K)) * Tk k by
              field_simp [hm1_ne]; push_cast; ring]
        refine (fg_ultra_sub_le _ _).trans (max_le ?_ ?_)
        · rw [norm_mul, norm_div, norm_one, hm1_norm, div_one, one_mul]
          exact hSlog_diff.trans (mul_le_mul_of_nonneg_right
            (zpow_le_zpow_right₀ (by exact_mod_cast hp.one_le) (by norm_num)) (by positivity))
        · rw [norm_mul, norm_div, hm1_norm, div_one]
          have hm_K_norm : ‖(m : K)‖ = (p : ℝ)⁻¹ ^ (2 * k) := by
            rw [show (m : K) = algebraMap ℚ_[p] K ((m : ℤ_[p]) : ℚ_[p]) by simp,
              fg_norm_padicInt,
              show (m : ℤ_[p]) = ((p - 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ (2 * k) by
                simp [m, mk],
              norm_mul, PadicInt.norm_natCast_eq_one_iff.mpr
                (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp1
                  (Nat.sub_lt hp.pos one_pos))),
              one_mul, norm_pow, PadicInt.norm_p]
          have hTk_le : ‖Tk k‖ ≤ 1 := by
            dsimp only [Tk]
            have hB1_le : ‖klGenBernoulli 1 ψdp‖ ≤ 1 := by
              rw [hB1_dp, hB1_sum, norm_mul]
              refine (mul_le_of_le_one_left (norm_nonneg _)
                ((fg_ultra_sub_le _ _).trans (max_le (by simp) (hψ_int _)))).trans ?_
              refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a _ ↦ by
                rw [norm_mul, norm_div, show ‖(d : K)‖ = 1 by
                  rw [show (d : K) = algebraMap ℚ_[p] K ((d : ℤ_[p]) : ℚ_[p]) by simp,
                    fg_norm_padicInt, PadicInt.norm_natCast_eq_one_iff.mpr hdp.symm], div_one]
                exact (mul_le_of_le_one_left (norm_nonneg _) (hψ_int _)).trans (by
                  rw [show (a : K) = algebraMap ℚ_[p] K ((a : ℤ_[p]) : ℚ_[p]) by simp,
                    fg_norm_padicInt]; exact PadicInt.norm_le_one _)
            refine (fg_ultra_sub_le _ _).trans (max_le ?_ hB1_le)
            refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a _ ↦ ?_
            rw [norm_mul]
            refine (mul_le_of_le_one_left (norm_nonneg _) (hψ_int _)).trans ?_
            have hlog_le :
                ∀ x : ℤ_[p], ‖algebraMap ℚ_[p] K (klPadicLog p hp2 x)‖ ≤ 1 :=
              fun x ↦ by
              rw [norm_algebraMap', klPadicLog_eq]; split_ifs with hx
              · rw [(klPadicLogUnit_props hp2).1 ((klDiamond_props hp2).2.1 hx)]
                exact ((klDiamond_props hp2).2.1 hx).trans
                  (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le))
              · simp
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hlog_le _) ?_)
            rw [norm_mul, fg_norm_padicInt]
            exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans
              ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hlog_le _) (by simp)))
          rw [hm_K_norm]
          calc (p : ℝ)⁻¹ ^ (2 * k) * ‖Tk k‖ ≤ (p : ℝ)⁻¹ ^ (2 * k) :=
                mul_le_of_le_one_right (by positivity) hTk_le
            _ ≤ (p : ℝ)⁻¹ ^ k := pow_le_pow_of_le_one (inv_nonneg.mpr hp0.le)
                (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)) (by omega)
            _ ≤ (p : ℝ) ^ (3 : ℤ) * (p : ℝ)⁻¹ ^ k :=
                le_mul_of_one_le_left (by positivity)
                  (one_le_zpow₀ (by exact_mod_cast hp.one_le) (by norm_num))
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hlogpow_bd hTk_scale_bd)) hrem_bd)
    have hseq_T : Tendsto (fun k : ℕ ↦
        (klPadicL p hp2 χ hχ_int (-((mk k : ℕ) : ℤ_[p])) - klPadicL p hp2 χ hχ_int 0) /
          algebraMap ℚ_[p] K ((-((mk k : ℕ) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]))
        atTop (𝓝 Target) := by
      have := hdiff_to0.add hTk_lim; rw [zero_add] at this
      exact this.congr fun k ↦ by ring
    exact tendsto_nhds_unique (hD.comp hs_to0) hseq_T
  exact ⟨hL0, hD_eq ▸ hD⟩

end FerreroGreenberg

/-! ### 2. Ground Realization and Sharpness Checks ($p = 5$) -/

section GroundAndSharpness

/-- **Zero-Hypothesis Ground Realization ($p = 5$)**:
1. $\Gamma_5(1/4) \equiv 21 \pmod{25}$ and $\Gamma_5(1/4)\Gamma_5(3/4) = 1$;
2. For $\psi = \chi_4$ (the odd quadratic character mod $4$) and $\chi = \chi_4 \omega_5$,
   $L_5(0, \chi_4 \omega_5) = 0$ (trivial zero since $\chi_4(5) = 1$);
3. $L_5'(0, \chi_4 \omega_5) = 2 \log_5(\Gamma_5(1/4))$. -/
theorem gkGrossKoblitz_ground_p5 :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let ψ : DirichletCharacter ℚ_[5] 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℚ_[5])
    let χ : DirichletCharacter ℚ_[5] (4 * 5) :=
      DirichletCharacter.changeLevel (dvd_mul_right 4 5) ψ *
        DirichletCharacter.changeLevel (dvd_mul_left 5 4) (gkTeichChar 5 (by decide) ℚ_[5])
    have hχ_int : ∀ x, ‖χ x‖ ≤ 1 := fun x ↦ by
      rw [MulChar.mul_apply, norm_mul]
      have h1 : ‖DirichletCharacter.changeLevel (dvd_mul_right 4 5) ψ x‖ ≤ 1 := by
        by_cases hx : IsUnit x
        · rw [gkChangeLevel_apply _ _ hx]
          change ‖((ZMod.χ₄ _ : ℤ) : ℚ_[5])‖ ≤ 1
          rw [← PadicInt.coe_intCast, PadicInt.norm_coe]
          exact PadicInt.norm_le_one (ZMod.χ₄ _ : ℤ_[5])
        · rw [MulChar.map_nonunit _ hx, norm_zero]; exact zero_le_one
      have h2 : ‖DirichletCharacter.changeLevel (dvd_mul_left 5 4)
          (gkTeichChar 5 (by decide) ℚ_[5]) x‖ ≤ 1 := by
        by_cases hx : IsUnit x
        · rw [gkChangeLevel_apply _ _ hx, gkTeichChar_apply,
            fg_norm_padicInt]; exact PadicInt.norm_le_one _
        · rw [MulChar.map_nonunit _ hx, norm_zero]; exact zero_le_one
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
    ‖gkPadicGamma 5 (gkDivPred 5 1) - (21 : ℤ_[5])‖ ≤ (5 : ℝ) ^ (-2 : ℤ) ∧
    gkPadicGamma 5 (gkDivPred 5 1) * gkPadicGamma 5 (1 - gkDivPred 5 1) = 1 ∧
    klPadicL 5 (by decide) χ hχ_int 0 = 0 ∧
    Tendsto (fun s : ℤ_[5] ↦
        (klPadicL 5 (by decide) χ hχ_int s - klPadicL 5 (by decide) χ hχ_int 0) / (s : ℚ_[5]))
      (𝓝[≠] (0 : ℤ_[5]))
      (𝓝 (2 * klPadicLog 5 (by decide) (gkPadicGamma 5 (gkDivPred 5 1)))) := by
  intro _ ψ χ hχ_int
  have h5_norm : ‖(5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 5))
  have h19 : ‖gkDivPred 5 1 - (19 : ℤ_[5])‖ ≤ (5 : ℝ) ^ (-2 : ℤ) := by
    have h4 : ‖(4 : ℤ_[5])‖ = 1 :=
      PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 4)
    have hmul : (4 : ℤ_[5]) * (gkDivPred 5 1 - (19 : ℤ_[5])) =
        (5 : ℤ_[5]) ^ 2 * (-3 : ℤ_[5]) := by
      rw [mul_sub, show (4 : ℤ_[5]) = ((5 - 1 : ℕ) : ℤ_[5]) by norm_num, gkDivPred_mul]
      norm_num
    have hn := congrArg norm hmul
    rw [norm_mul, h4, one_mul, norm_mul, norm_pow, h5_norm] at hn
    rw [hn, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  have hg19 : ‖gkPadicGamma 5 (19 : ℤ_[5]) - (21 : ℤ_[5])‖ ≤ (5 : ℝ) ^ (-2 : ℤ) := by
    rw [show (19 : ℤ_[5]) = ((19 : ℕ) : ℤ_[5]) by norm_num,
      (gkPadicGamma_props (p := 5) (by decide)).1 19, gkGammaNat_eq,
      show (5 : ℝ) ^ (-2 : ℤ) = ((5 : ℕ) : ℝ) ^ (-(2 : ℕ) : ℤ) by norm_num,
      PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    have hval :
        (-1 : ℤ_[5]) ^ 19 *
          ∏ j ∈ (Ico 1 19 : Finset ℕ).filter (fun j ↦ ¬5 ∣ j), ((j : ℕ) : ℤ_[5]) -
        (21 : ℤ_[5]) = (5 : ℤ_[5]) ^ 2 * (-341459930973 : ℤ_[5]) := by
      have hfin : (Ico 1 19 : Finset ℕ).filter (fun j ↦ ¬5 ∣ j) =
          {1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18} := by decide
      rw [hfin]; norm_num
    exact ⟨-341459930973, hval⟩
  have hg_21 :
      ‖gkPadicGamma 5 (gkDivPred 5 1) - (21 : ℤ_[5])‖ ≤ (5 : ℝ) ^ (-2 : ℤ) := by
    rw [show gkPadicGamma 5 (gkDivPred 5 1) - (21 : ℤ_[5]) =
        (gkPadicGamma 5 (gkDivPred 5 1) - gkPadicGamma 5 (19 : ℤ_[5])) +
        (gkPadicGamma 5 (19 : ℤ_[5]) - (21 : ℤ_[5])) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (((gkPadicGamma_props (p := 5) (by decide)).2.2.1 _ _).trans h19) hg19)
  have hrefl : gkPadicGamma 5 (gkDivPred 5 1) * gkPadicGamma 5 (1 - gkDivPred 5 1) = 1 := by
    rw [(gkPadicGamma_props (p := 5) (by decide)).2.2.2.2.2.2]
    have hR : gkResidueModP 5 (gkDivPred 5 1) = 4 := by
      rw [gkResidueModP_eq]
      have hmod : PadicInt.toZMod (gkDivPred 5 1) = (4 : ZMod 5) := by
        have hlt : ‖gkDivPred 5 1 - (19 : ℤ_[5])‖ < 1 := h19.trans_lt (by norm_num)
        have hmem : gkDivPred 5 1 - (19 : ℤ_[5]) ∈ RingHom.ker PadicInt.toZMod := by
          rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
            ← PadicInt.norm_lt_one_iff_dvd]; exact hlt
        rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
        rw [hmem, show (19 : ℤ_[5]) = ((19 : ℕ) : ℤ_[5]) by norm_num, map_natCast]; decide
      rw [hmod]; decide
    rw [hR]; norm_num
  have hψ_int : ∀ x : ZMod 4, ‖ψ x‖ ≤ 1 := fun x ↦ by
    change ‖((ZMod.χ₄ x : ℤ) : ℚ_[5])‖ ≤ 1
    rw [← PadicInt.coe_intCast, PadicInt.norm_coe]
    exact PadicInt.norm_le_one (ZMod.χ₄ x : ℤ_[5])
  have hψ_odd : ψ (-1) = -1 := by
    change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℚ_[5]) = -1
    have : ZMod.χ₄ (-1 : ZMod 4) = -1 := by decide
    rw [this]; norm_num
  have hFG := gkFerreroGreenberg (p := 5) (d := 4) (by decide) (by decide) ψ hψ_int hψ_odd
  have hψ5 : ψ ((5 : ℕ) : ZMod 4) = 1 := by
    change ((ZMod.χ₄ ((5 : ℕ) : ZMod 4) : ℤ) : ℚ_[5]) = 1
    have : ZMod.χ₄ ((5 : ℕ) : ZMod 4) = 1 := by decide
    rw [this]; norm_num
  have hL0 : klPadicL 5 (by decide) χ hχ_int 0 = 0 := by
    rw [hFG.1, hψ5, sub_self, neg_zero, zero_mul]
  have hdiv1 : gkDivCoprime 5 1 4 (by decide) = gkDivPred 5 1 := by
    refine mul_left_cancel₀ (by norm_num : ((4 : ℕ) : ℤ_[5]) ≠ 0) ?_
    rw [gkDivCoprime_mul, show ((4 : ℕ) : ℤ_[5]) = ((5 - 1 : ℕ) : ℤ_[5]) by norm_num,
      gkDivPred_mul]
  have hdiv3 : gkDivCoprime 5 3 4 (by decide) = 1 - gkDivPred 5 1 := by
    refine mul_left_cancel₀ (by norm_num : ((4 : ℕ) : ℤ_[5]) ≠ 0) ?_
    rw [gkDivCoprime_mul, mul_sub, mul_one,
      show ((4 : ℕ) : ℤ_[5]) = ((5 - 1 : ℕ) : ℤ_[5]) by norm_num, gkDivPred_mul]; norm_num
  have hlog3 : klPadicLog 5 (by decide) (gkPadicGamma 5 (1 - gkDivPred 5 1)) =
      -klPadicLog 5 (by decide) (gkPadicGamma 5 (gkDivPred 5 1)) := by
    have hsum := (klPadicLog_mul_and_continuous (p := 5) (by decide)).1
      ((gkPadicGamma_props (p := 5) (by decide)).2.1 (gkDivPred 5 1))
      ((gkPadicGamma_props (p := 5) (by decide)).2.1 (1 - gkDivPred 5 1))
    rw [hrefl, klPadicLog_eq, ite_eq_left norm_one,
      (klDiamond_props (p := 5) (by decide)).2.2.2.1 (by simp : ‖(1 : ℤ_[5]) - 1‖ < 1),
      klPadicLogUnit_one] at hsum
    linear_combination -hsum
  have hderiv := hFG.2
  have htarget : (∑ a ∈ (Ico 1 4 : Finset ℕ), ψ ((a : ℕ) : ZMod 4) *
        algebraMap ℚ_[5] ℚ_[5]
          (klPadicLog 5 (by decide) (gkPadicGamma 5 (gkDivCoprime 5 a 4 (by decide))))) +
      (1 - ψ ((5 : ℕ) : ZMod 4)) * klGenBernoulli 1 ψ *
        algebraMap ℚ_[5] ℚ_[5] (klPadicLog 5 (by decide) ((4 : ℕ) : ℤ_[5])) =
      2 * klPadicLog 5 (by decide) (gkPadicGamma 5 (gkDivPred 5 1)) := by
    rw [hψ5, sub_self, zero_mul, zero_mul, add_zero,
      show (Ico 1 4 : Finset ℕ) = {1, 2, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton,
      Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_one, Nat.cast_ofNat]
    have hψ1 : ψ (1 : ZMod 4) = 1 := by
      change ((ZMod.χ₄ (1 : ZMod 4) : ℤ) : ℚ_[5]) = 1
      have : ZMod.χ₄ (1 : ZMod 4) = 1 := by decide
      rw [this]; norm_num
    have hψ2 : ψ (2 : ZMod 4) = 0 := by
      change ((ZMod.χ₄ (2 : ZMod 4) : ℤ) : ℚ_[5]) = 0
      have : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
      rw [this]; norm_num
    have hψ3 : ψ (3 : ZMod 4) = -1 := by
      change ((ZMod.χ₄ (3 : ZMod 4) : ℤ) : ℚ_[5]) = -1
      have : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
      rw [this]; norm_num
    rw [hψ1, hψ2, hψ3, hdiv1, hdiv3, hlog3]; ring
  rw [htarget] at hderiv
  exact ⟨hg_21, hrefl, hL0,
    by simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hderiv⟩

/-- **Sharpness Check ($p = 5$ Non-Vanishing of Trivial-Zero Derivative)**:
although $L_5(0, \chi_4 \omega_5) = 0$ vanishes by Euler-factor removal ($\chi_4(5) = 1$), its
Ferrero--Greenberg derivative has exact $5$-adic norm
$\|2 \log_5(\Gamma_5(1/4))\|_5 = 5^{-1} \ne 0$. -/
theorem gkGrossKoblitz_sharpness_p5 :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ‖(2 : ℚ_[5]) *
      klPadicLog 5 (by decide) (gkPadicGamma 5 (gkDivPred 5 1))‖ = (5 : ℝ)⁻¹ ∧
    (2 : ℚ_[5]) * klPadicLog 5 (by decide) (gkPadicGamma 5 (gkDivPred 5 1)) ≠ 0 := by
  intro _
  have h5_norm : ‖(5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 5))
  set g : ℤ_[5] := gkPadicGamma 5 (gkDivPred 5 1)
  have hg1 : ‖g‖ = 1 := (gkPadicGamma_props (p := 5) (by decide)).2.1 _
  have hg_21 : ‖g - (21 : ℤ_[5])‖ ≤ (5 : ℝ) ^ (-2 : ℤ) := gkGrossKoblitz_ground_p5.1
  have hg4_6 : ‖g ^ 4 - (6 : ℤ_[5])‖ ≤ (5 : ℝ) ^ (-2 : ℤ) := by
    have hfac : g ^ 4 - (21 : ℤ_[5]) ^ 4 =
        (g - 21) * (g ^ 3 + 21 * g ^ 2 + 21 ^ 2 * g + 21 ^ 3) := by ring
    have h1 : ‖g ^ 4 - (21 : ℤ_[5]) ^ 4‖ ≤ (5 : ℝ) ^ (-2 : ℤ) := by
      rw [hfac, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans hg_21
    have h2 : ‖(21 : ℤ_[5]) ^ 4 - (6 : ℤ_[5])‖ ≤ (5 : ℝ) ^ (-2 : ℤ) := by
      rw [show (21 : ℤ_[5]) ^ 4 - (6 : ℤ_[5]) = (5 : ℤ_[5]) ^ 2 * (7779 : ℤ_[5]) by
            norm_num,
        norm_mul, norm_pow, h5_norm, inv_pow, ← zpow_natCast, ← zpow_neg]
      exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    rw [show g ^ 4 - (6 : ℤ_[5]) =
        (g ^ 4 - (21 : ℤ_[5]) ^ 4) + ((21 : ℤ_[5]) ^ 4 - 6) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  have hg4_sub1 : ‖g ^ 4 - 1‖ = (5 : ℝ)⁻¹ := by
    rw [show g ^ 4 - (1 : ℤ_[5]) = (g ^ 4 - (6 : ℤ_[5])) + (5 : ℤ_[5]) by ring]
    have hlt : ‖g ^ 4 - (6 : ℤ_[5])‖ < ‖(5 : ℤ_[5])‖ := by
      rw [h5_norm]; exact hg4_6.trans_lt (by norm_num)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le,
      h5_norm]
  have hlog4 : klPadicLog 5 (by decide) (g ^ 4) = 4 * klPadicLog 5 (by decide) g := by
    have hg2 : ‖g * g‖ = 1 := by rw [norm_mul, hg1, mul_one]
    have hg3 : ‖g * g * g‖ = 1 := by rw [norm_mul, hg2, hg1, mul_one]
    rw [show g ^ 4 = g * g * g * g by ring,
      (klPadicLog_mul_and_continuous (p := 5) (by decide)).1 hg3 hg1,
      (klPadicLog_mul_and_continuous (p := 5) (by decide)).1 hg2 hg1,
      (klPadicLog_mul_and_continuous (p := 5) (by decide)).1 hg1 hg1]; ring
  have hlog4_norm : ‖klPadicLog 5 (by decide) (g ^ 4)‖ = (5 : ℝ)⁻¹ := by
    have hg4_1 : ‖g ^ 4‖ = 1 := by rw [norm_pow, hg1, one_pow]
    have hdiam : klDiamond 5 (by decide) (g ^ 4) = g ^ 4 :=
      (klDiamond_props (p := 5) (by decide)).2.2.2.1 (by rw [hg4_sub1]; norm_num)
    rw [klPadicLog_eq, ite_eq_left hg4_1, hdiam,
      (klPadicLogUnit_props (p := 5) (by decide)).1 hg4_sub1.le, hg4_sub1]
  have hnorm_log : ‖klPadicLog 5 (by decide) g‖ = (5 : ℝ)⁻¹ := by
    have h4 : ‖(4 : ℚ_[5])‖ = 1 := by
      rw [show (4 : ℚ_[5]) = (((4 : ℕ) : ℤ_[5]) : ℚ_[5]) by
            rw [PadicInt.coe_natCast]; norm_num,
        PadicInt.norm_coe]
      exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 4)
    rw [hlog4, norm_mul, h4, one_mul] at hlog4_norm; exact hlog4_norm
  have h2 : ‖(2 : ℚ_[5])‖ = 1 := by
    rw [show (2 : ℚ_[5]) = (((2 : ℕ) : ℤ_[5]) : ℚ_[5]) by
          rw [PadicInt.coe_natCast]; norm_num,
      PadicInt.norm_coe]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 2)
  have hres : ‖(2 : ℚ_[5]) * klPadicLog 5 (by decide) g‖ = (5 : ℝ)⁻¹ := by
    rw [norm_mul, h2, one_mul, hnorm_log]
  exact ⟨hres, fun h0 ↦ by rw [h0, norm_zero] at hres; norm_num at hres⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
