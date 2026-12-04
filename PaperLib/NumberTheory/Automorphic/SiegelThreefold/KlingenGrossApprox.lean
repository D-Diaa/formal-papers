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

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPadicInterp

/-!
# Coprime $p$-Adic Fractions and Ultrametric Estimates for Ferrero--Greenberg

Textbook proofs of the coprime $p$-adic fraction calculus, existence of the derivative
$L_p'(0, \chi)$, twisted Bernoulli remainder estimates, and Morita-Gamma log-sum grouping
approximations used in Ferrero--Greenberg's formula, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Coprime $p$-Adic Fractions**: $a / d \in \mathbb{Z}_p$ for $\gcd(d, p) = 1$
   (`gkDivCoprime`, `gkDivCoprime_zero`, `gkDivCoprime_mul`).
2. **Derivative Existence & Remainder Bounds**: differentiability of $L_p(s, \chi)$ at $s = 0$
   (`gkFerreroGreenberg_deriv_exists`), twisted Bernoulli remainder bound $O(p^{3 - k})$
   (`gkBernoulli_rem_bound`), and log-sum grouping approximation $O(p^{2 - k})$ (`gkLogSum_approx`).

## References

* B. Ferrero and R. Greenberg, *On the behavior of $p$-adic $L$-functions at $s = 0$*, Invent.
  Math. **50** (1978/79), 91--102.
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

/-! ### 1. Coprime $p$-Adic Fractions $a / d \in \mathbb{Z}_p$ -/

section CoprimeFractions

/-- The $p$-adic integer $a / d \in \mathbb{Z}_p$ for $d$ coprime to $p$. -/
def gkDivCoprime (p a d : ℕ) [Fact p.Prime] (hdp : Nat.Coprime d p) : ℤ_[p] :=
  (a : ℤ_[p]) * ((PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr hdp.symm)).unit⁻¹ : ℤ_[p]ˣ)

/-- At $a = 0$, the coprime $p$-adic fraction $0 / d$ vanishes. -/
@[simp] theorem gkDivCoprime_zero (p d : ℕ) [Fact p.Prime] (hdp : Nat.Coprime d p) :
    gkDivCoprime p 0 d hdp = 0 := by
  unfold gkDivCoprime; simp

/-- Multiplication clears the denominator: $d \cdot (a / d) = a$ in $\mathbb{Z}_p$. -/
theorem gkDivCoprime_mul (p a d : ℕ) [Fact p.Prime] (hdp : Nat.Coprime d p) :
    (d : ℤ_[p]) * gkDivCoprime p a d hdp = (a : ℤ_[p]) := by
  unfold gkDivCoprime
  set u : ℤ_[p]ˣ :=
    (PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hdp.symm)).unit
  have hu : (u : ℤ_[p]) = (d : ℤ_[p]) := rfl
  rw [← hu, mul_left_comm, show (u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 by
    rw [← Units.val_mul]; simp, mul_one]

/-- Evaluation of `DirichletCharacter.changeLevel` on a unit $x \in (\mathbb{Z}/m\mathbb{Z})^\times$
via the canonical reduction homomorphism `ZMod.castHom`. -/
theorem gkChangeLevel_apply {n m : ℕ} {R : Type*} [CommMonoidWithZero R]
    (hm : n ∣ m) (χ : DirichletCharacter R n) {x : ZMod m} (hx : IsUnit x) :
    DirichletCharacter.changeLevel hm χ x = χ (ZMod.castHom hm (ZMod n) x) := by
  rcases hx with ⟨u, rfl⟩
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ hm, ZMod.castHom_apply]

end CoprimeFractions

/-! ### 2. Analytic Estimates for Ferrero--Greenberg -/

section FerreroGreenbergHelpers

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

private lemma fg_teich_toZMod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ZMod p) :
    PadicInt.toZMod (klTeichmuller p (a.val : ℤ_[p])) = a := by
  have hp : p.Prime := Fact.out
  have hmem : klTeichmuller p (a.val : ℤ_[p]) - (a.val : ℤ_[p]) ∈
      RingHom.ker PadicInt.toZMod := by
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
      ← PadicInt.norm_lt_one_iff_dvd]
    exact ((klTeichmuller_props hp2).1 _).2.trans_lt
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at hmem
  exact hmem

private lemma fg_bernoulli1_eval (q : ℚ) : (Polynomial.bernoulli 1).eval q = q - 1 / 2 := by
  rw [Polynomial.bernoulli_def]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one]
  ring

/-- **Existence of the $p$-Adic Derivative $L_p'(0, \chi)$**:
for an odd prime $p$, $\gcd(d, p) = 1$, a Dirichlet character $\psi \pmod{d}$, and
$\chi = \psi_{d p} \omega_p$, the difference quotient $(L_p(s, \chi) - L_p(0, \chi)) / s$
converges in $K$ as $s \to 0$ ($s \neq 0$). -/
theorem gkFerreroGreenberg_deriv_exists {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) [NeZero d]
    (hdp : Nat.Coprime d p) {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
    (ψ : DirichletCharacter K d)
    (χ : DirichletCharacter K (d * p))
    (hχ_def : χ = DirichletCharacter.changeLevel (dvd_mul_right d p) ψ *
      DirichletCharacter.changeLevel (dvd_mul_left p d) (gkTeichChar p hp2 K))
    (hχ_int : ∀ x, ‖χ x‖ ≤ 1) :
    ∃ D : K, Tendsto (fun s : ℤ_[p] ↦
      (klPadicL p hp2 χ hχ_int s - klPadicL p hp2 χ hχ_int 0) /
        algebraMap ℚ_[p] K (s : ℚ_[p]))
      (𝓝[≠] (0 : ℤ_[p])) (𝓝 D) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (d * p) := ⟨mul_ne_zero (NeZero.ne d) hp.ne_zero⟩
  obtain ⟨c, hcd1, hcp2⟩ : ∃ c : ℕ, c ≡ 1 [MOD d] ∧ c ≡ 2 [MOD p] := by
    have hcrt := Nat.chineseRemainder hdp 1 2
    exact ⟨hcrt.val, hcrt.property.1, hcrt.property.2⟩
  have hcd : Nat.Coprime c d := by
    rw [Nat.coprime_iff_gcd_eq_one, hcd1.gcd_eq]; exact Nat.gcd_one_left d
  have hcp : Nat.Coprime c p := by
    rw [Nat.coprime_iff_gcd_eq_one, hcp2.gcd_eq]
    exact (hp.coprime_iff_not_dvd.mpr fun hd ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)).symm
  have hχc : χ (c : ZMod (d * p)) = gkTeichChar p hp2 K (2 : ZMod p) := by
    have hcu : IsUnit (c : ZMod (d * p)) :=
      (ZMod.isUnit_iff_coprime c (d * p)).mpr (hcd.mul_right hcp)
    have hc_d : (c : ZMod d) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff c 1 d).mpr hcd1
    have hc_p : (c : ZMod p) = 2 := by simpa using (ZMod.natCast_eq_natCast_iff c 2 p).mpr hcp2
    rw [hχ_def, MulChar.mul_apply, gkChangeLevel_apply _ _ hcu, gkChangeLevel_apply _ _ hcu,
      map_natCast (ZMod.castHom _ _), map_natCast (ZMod.castHom _ _), hc_d, hc_p, map_one,
      one_mul]
  have h1χ : ‖1 - χ (c : ZMod (d * p))‖ = 1 := by
    rw [hχc, gkTeichChar_apply,
      show (1 : K) - algebraMap ℚ_[p] K (klTeichmuller p ((2 : ZMod p).val : ℤ_[p]) : ℚ_[p]) =
        algebraMap ℚ_[p] K
          ((1 - klTeichmuller p ((2 : ZMod p).val : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) by simp,
      fg_norm_padicInt]
    by_contra hne1
    have hlt : ‖1 - klTeichmuller p ((2 : ZMod p).val : ℤ_[p])‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one _) hne1
    have hmem : 1 - klTeichmuller p ((2 : ZMod p).val : ℤ_[p]) ∈
        RingHom.ker PadicInt.toZMod := by
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
        ← PadicInt.norm_lt_one_iff_dvd]; exact hlt
    rw [RingHom.mem_ker, map_sub, map_one, fg_teich_toZMod hp2, sub_eq_zero] at hmem
    have h12 : (1 : ZMod p) = (2 : ZMod p) := hmem
    have h10 : (1 : ZMod p) = 0 := by linear_combination -h12
    exact one_ne_zero h10
  set G := klIwasawaSeries p hp2 χ hχ_int hcd hcp h1χ
  obtain ⟨DG, hDG⟩ := gkSeriesEval_hasDeriv G (z₀ := (0 : K)) (by simp)
  have hu : ‖klTopoGen p - 1‖ ≤ (p : ℝ)⁻¹ := by rw [klTopoGen_sub_one, PadicInt.norm_p]
  have hL_ne : klPadicLogUnit p (klTopoGen p) ≠ 0 := fun h0 ↦ by
    have hn := (klPadicLogUnit_props hp2).1 hu
    rw [h0, norm_zero, klTopoGen_sub_one, PadicInt.norm_p] at hn
    exact (inv_ne_zero (by exact_mod_cast hp.ne_zero)) hn.symm
  have hT_to0 : Tendsto (fun s : ℤ_[p] ↦
      algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]))
      (𝓝[≠] (0 : ℤ_[p])) (𝓝[≠] (0 : K)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 :
          algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) 0 - 1 : ℤ_[p]) : ℚ_[p]) = 0 := by
        rw [show klPadicPow p (klTopoGen p) 0 = 1 from by
          simpa using (klPadicPow_props hp2 hu).2.1 0, sub_self, PadicInt.coe_zero, map_zero]
      exact h0 ▸ (((continuous_algebraMap ℚ_[p] K).comp
        (PadicInt.isOpenEmbedding_coe.continuous.comp
          ((klPadicPow_props hp2 hu).1.sub continuous_const))).tendsto 0).mono_left
            nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro h0
      have h1 : klPadicPow p (klTopoGen p) s = 1 := by
        have h0' : algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]) =
            algebraMap ℚ_[p] K 0 := by rwa [map_zero]
        exact sub_eq_zero.mp (Subtype.val_injective (by
          simpa using (algebraMap ℚ_[p] K).injective h0'))
      have hlog := congrArg (klPadicLogUnit p) h1
      rw [(klPadicLogUnit_props hp2).2.2.2.2 hu, klPadicLogUnit_one] at hlog
      exact hs (Subtype.val_injective (by
        simpa using (mul_eq_zero.mp hlog).resolve_right hL_ne))
  have hT_deriv : Tendsto (fun s : ℤ_[p] ↦
      algebraMap ℚ_[p] K ((klPadicPow p (klTopoGen p) s - 1 : ℤ_[p]) : ℚ_[p]) /
        algebraMap ℚ_[p] K (s : ℚ_[p]))
      (𝓝[≠] (0 : ℤ_[p])) (𝓝 (algebraMap ℚ_[p] K (klPadicLogUnit p (klTopoGen p)))) := by
    refine (((continuous_algebraMap ℚ_[p] K).tendsto _).comp
      ((klPadicLogUnit_props hp2).2.1 hu)).congr fun s ↦ by
        simp only [Function.comp_apply, map_div₀]
  refine ⟨DG * algebraMap ℚ_[p] K (klPadicLogUnit p (klTopoGen p)),
    ((hDG.comp hT_to0).mul hT_deriv).congr' ?_⟩
  have hne1 : {s : ℤ_[p] | s ≠ 1} ∈ 𝓝 (0 : ℤ_[p]) := isOpen_ne.mem_nhds zero_ne_one
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne1, hT_to0 self_mem_nhdsWithin]
    with s _ hs1 hT_ne
  simp only [Function.comp_apply]
  rw [(klPadicL_interp_and_iwasawa hp2 hdp χ hχ_int).2.2 hcd hcp h1χ s hs1,
    (klPadicL_interp_and_iwasawa hp2 hdp χ hχ_int).2.2 hcd hcp h1χ 0 zero_ne_one,
    show klPadicPow p (klTopoGen p) 0 = 1 from by
      simpa using (klPadicPow_props hp2 hu).2.1 0,
    sub_self, PadicInt.coe_zero, map_zero, sub_zero, div_mul_div_cancel₀ hT_ne]


/-- **Twisted Bernoulli Remainder Bound for Ferrero--Greenberg**:
for an odd prime $p$, $\gcd(d, p) = 1$, $k \ge 2$, $m = (p - 1) p^{2 k}$, $M = d p^k$, and
an odd $\mathcal{O}_K$-valued character $\psi \pmod{d}$, the higher Bernoulli remainder of
$B_{m + 1, \psi_{d p}} / (m + 1)$ divided by $m$ has $p$-adic norm at most $p^3 p^{-k}$. -/
theorem gkBernoulli_rem_bound {p d k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) [NeZero d]
    (hdp : Nat.Coprime d p) (hk2 : 2 ≤ k)
    {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (ψ : DirichletCharacter K d) (hψ_int : ∀ x, ‖ψ x‖ ≤ 1) (hψ_odd : ψ (-1) = -1) :
    let m : ℕ := (p - 1) * p ^ (2 * k)
    let M : ℕ := d * p ^ k
    have _ : NeZero M :=
      ⟨mul_ne_zero (NeZero.ne d) (pow_ne_zero k (Fact.out : p.Prime).ne_zero)⟩
    let ψdp : DirichletCharacter K (d * p) :=
      DirichletCharacter.changeLevel (dvd_mul_right d p) ψ
    let hM_eq : M = (d * p) * p ^ (k - 1) := by
      dsimp only [M]; rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    let ψM : DirichletCharacter K M :=
      DirichletCharacter.changeLevel (hM_eq ▸ dvd_mul_right (d * p) (p ^ (k - 1))) ψdp
    ‖(klGenBernoulli (m + 1) ψdp / ((m + 1 : ℕ) : K) -
      (∑ b ∈ range M, ψM (b : ZMod M) * (b : K) ^ (m + 1)) /
        (((m + 1 : ℕ) : K) * (M : K))) / (m : K)‖ ≤
      (p : ℝ) ^ (3 : ℤ) * (p : ℝ)⁻¹ ^ k := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (d * p) := ⟨mul_ne_zero (NeZero.ne d) hp.ne_zero⟩
  intro m M _ ψdp hM_eq ψM
  have hm_pos : 1 ≤ m := Nat.mul_pos hp1 (pow_pos hp.pos _)
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hM_ne : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hψM_apply :
      ∀ b : ℕ, ψM (b : ZMod M) = if p ∣ b then 0 else ψ (b : ZMod d) := fun b ↦ by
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
        rw [gkChangeLevel_apply _ _ hbu, map_natCast,
          gkChangeLevel_apply _ _ hbu_dp, map_natCast]
      · have hnu1 : ¬IsUnit (b : ZMod M) := fun hu ↦ hdb
          (((ZMod.isUnit_iff_coprime b M).mp hu).coprime_dvd_right (dvd_mul_right d _))
        have hnu2 : ¬IsUnit (b : ZMod d) := fun hu ↦ hdb ((ZMod.isUnit_iff_coprime b d).mp hu)
        rw [MulChar.map_nonunit _ hnu1, MulChar.map_nonunit _ hnu2]
  have hBM : klGenBernoulli (m + 1) ψM = klGenBernoulli (m + 1) ψdp := by
    have h1 := klGenBernoulli_changeLevel_prime_pow (p := p) (n := m + 1) (M := d * p)
      (r := k - 1) (by omega) (by omega) ψdp
    have hp0' : ψdp (p : ZMod (d * p)) = 0 := MulChar.map_nonunit _ (by
      rw [ZMod.isUnit_iff_coprime]
      exact fun hc ↦ hp.not_dvd_one (hc ▸ Nat.dvd_gcd dvd_rfl (dvd_mul_left p d)))
    rw [hp0', zero_mul, sub_zero, one_mul] at h1
    have hcast_B : klGenBernoulli (m + 1) ψM =
        klGenBernoulli (m + 1)
          (DirichletCharacter.changeLevel (dvd_mul_right (d * p) (p ^ (k - 1))) ψdp) := by
      simp only [klGenBernoulli_eq]
      have hM_cast : (M : K) = ((d * p * p ^ (k - 1) : ℕ) : K) := by rw [hM_eq]
      have hM_q : (M : ℚ) = ((d * p * p ^ (k - 1) : ℕ) : ℚ) := by rw [hM_eq]
      rw [hM_cast, hM_q]; congr 1
      refine Finset.sum_congr (by rw [hM_eq]) fun b _ ↦ ?_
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
          have hbu_dp : IsUnit (b : ZMod (d * p)) := (ZMod.isUnit_iff_coprime b (d * p)).mpr
            (hdb.mul_right (hp.coprime_iff_not_dvd.mpr hpb).symm)
          rw [gkChangeLevel_apply _ _ hbu, map_natCast (ZMod.castHom _ _),
            gkChangeLevel_apply _ _ hbu_dp, map_natCast (ZMod.castHom _ _)]
        · have hnu1 : ¬IsUnit (b : ZMod (d * p * p ^ (k - 1))) := fun hu ↦ hdb
            (((ZMod.isUnit_iff_coprime b _).mp hu).coprime_dvd_right
              (dvd_trans (dvd_mul_right d p) (dvd_mul_right _ _)))
          have hnu2 : ¬IsUnit (b : ZMod d) := fun hu ↦ hdb ((ZMod.isUnit_iff_coprime b d).mp hu)
          rw [MulChar.map_nonunit _ hnu1, MulChar.map_nonunit _ hnu2]
    exact hcast_B.trans h1
  have hBM_exp : klGenBernoulli (m + 1) ψdp / ((m + 1 : ℕ) : K) -
      (∑ b ∈ range M, ψM (b : ZMod M) * (b : K) ^ (m + 1)) /
        (((m + 1 : ℕ) : K) * (M : K)) =
      (∑ b ∈ range M, ψM (b : ZMod M) * (-(1 / 2 : K) * (b : K) ^ m)) +
      ∑ r ∈ Ico 2 (m + 2), (((m + 1).choose r : ℕ) : K) / ((m + 1 : ℕ) : K) *
        (bernoulli r : K) * (M : K) ^ (r - 1) *
        ∑ b ∈ range M, ψM (b : ZMod M) * (b : K) ^ (m + 1 - r) := by
    rw [sub_eq_iff_eq_add', ← hBM, klGenBernoulli_eq, Nat.add_sub_cancel]
    have hber_eval : ∀ q : ℚ, (Polynomial.bernoulli (m + 1)).eval q =
        q ^ (m + 1) - ((m + 1 : ℕ) : ℚ) / 2 * q ^ m +
        ∑ r ∈ Ico 2 (m + 2), ((m + 1).choose r : ℚ) * bernoulli r * q ^ (m + 1 - r) :=
      fun q ↦ by
        rw [Polynomial.bernoulli_def,
          show Polynomial.eval q (∑ i ∈ range (m + 2), _) =
            ∑ i ∈ range (m + 2), Polynomial.eval q _ from
              map_sum (Polynomial.evalRingHom q) _ _]
        have hrefl : ∑ i ∈ range (m + 2),
            Polynomial.eval q (Polynomial.monomial i (bernoulli (m + 1 - i) *
              ((m + 1).choose i : ℚ))) =
            ∑ r ∈ range (m + 2),
              ((m + 1).choose r : ℚ) * bernoulli r * q ^ (m + 1 - r) := by
          refine Finset.sum_bij (fun i _ ↦ m + 1 - i)
            (fun i hi ↦ by simp only [mem_range] at hi ⊢; omega)
            (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [mem_range] at hi₁ hi₂; omega)
            (fun r hr ↦ ⟨m + 1 - r, by simp only [mem_range] at hr ⊢; omega,
              by simp only [mem_range] at hr; omega⟩)
            fun i hi ↦ by
              have hle : i ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
              rw [Polynomial.eval_monomial, Nat.sub_sub_self hle, ← Nat.choose_symm hle]; ring
        have hsp : range (m + 2) = insert 0 (insert 1 (Ico 2 (m + 2))) := by
          ext r; simp only [mem_range, mem_insert, mem_Ico]; omega
        rw [hrefl, hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [Nat.choose_zero_right, Nat.choose_one_right, bernoulli_zero, bernoulli_one,
          Nat.sub_zero, Nat.add_sub_cancel, Nat.cast_one, one_mul]
        ring
    have hM_mul : ∀ b ∈ range M, (M : K) ^ m * (ψM (b : ZMod M) *
        algebraMap ℚ K ((Polynomial.bernoulli (m + 1)).eval ((b : ℚ) / (M : ℚ)))) /
        ((m + 1 : ℕ) : K) =
        ψM (b : ZMod M) * (b : K) ^ (m + 1) / (((m + 1 : ℕ) : K) * (M : K)) +
        ψM (b : ZMod M) * (-(1 / 2 : K) * (b : K) ^ m) +
        ∑ r ∈ Ico 2 (m + 2), (((m + 1).choose r : ℕ) : K) / ((m + 1 : ℕ) : K) *
          (bernoulli r : K) * (M : K) ^ (r - 1) *
          (ψM (b : ZMod M) * (b : K) ^ (m + 1 - r)) :=
      fun b _ ↦ by
        have heval_K :
            algebraMap ℚ K ((Polynomial.bernoulli (m + 1)).eval ((b : ℚ) / (M : ℚ))) =
            ((b : K) / (M : K)) ^ (m + 1) - ((m + 1 : ℕ) : K) / 2 * ((b : K) / (M : K)) ^ m +
            ∑ r ∈ Ico 2 (m + 2), algebraMap ℚ K (((m + 1).choose r : ℚ) * bernoulli r *
              ((b : ℚ) / (M : ℚ)) ^ (m + 1 - r)) := by
          simp only [hber_eval, map_add, map_sub, map_pow, map_mul, map_div₀, map_natCast,
            map_ofNat, map_sum]
        have hterm0 :
            (M : K) ^ m * ((b : K) / (M : K)) ^ (m + 1) = (b : K) ^ (m + 1) / (M : K) := by
          rw [div_pow, pow_succ]; field_simp [hM_ne]; ring
        have hterm1 : (M : K) ^ m * (((m + 1 : ℕ) : K) / 2 * ((b : K) / (M : K)) ^ m) =
            ((m + 1 : ℕ) : K) / 2 * (b : K) ^ m := by
          rw [div_pow]; field_simp [hM_ne]
        have hterm_r : ∀ r ∈ Ico 2 (m + 2),
            (M : K) ^ m * (ψM (b : ZMod M) *
              algebraMap ℚ K (((m + 1).choose r : ℚ) * bernoulli r *
                ((b : ℚ) / (M : ℚ)) ^ (m + 1 - r))) / ((m + 1 : ℕ) : K) =
            (((m + 1).choose r : ℕ) : K) / ((m + 1 : ℕ) : K) * (bernoulli r : K) *
              (M : K) ^ (r - 1) * (ψM (b : ZMod M) * (b : K) ^ (m + 1 - r)) := fun r hr ↦ by
          have hr2 : 2 ≤ r := (mem_Ico.mp hr).1
          have hrm : r ≤ m + 1 := by have := (mem_Ico.mp hr).2; omega
          simp only [map_mul, map_natCast, map_pow, map_div₀, eq_ratCast]
          rw [div_pow, show (M : K) ^ m = (M : K) ^ (r - 1) * (M : K) ^ (m + 1 - r) by
            rw [← pow_add]; congr 1; omega]
          field_simp [hM_ne, hm1_ne]
        rw [heval_K, mul_add, mul_sub, mul_add, mul_sub, add_div, sub_div, Finset.mul_sum,
          Finset.mul_sum, Finset.sum_div, Finset.sum_congr rfl hterm_r,
          show (M : K) ^ m * (ψM (b : ZMod M) * ((b : K) / (M : K)) ^ (m + 1)) /
              ((m + 1 : ℕ) : K) =
            ψM (b : ZMod M) * (b : K) ^ (m + 1) / (((m + 1 : ℕ) : K) * (M : K)) by
            rw [mul_left_comm, hterm0]; field_simp [hM_ne, hm1_ne],
          show (M : K) ^ m * (ψM (b : ZMod M) * (((m + 1 : ℕ) : K) / 2 *
              ((b : K) / (M : K)) ^ m)) / ((m + 1 : ℕ) : K) =
            -(ψM (b : ZMod M) * (-(1 / 2 : K) * (b : K) ^ m)) by
            rw [mul_left_comm, hterm1]; field_simp [hm1_ne]]
        ring
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_congr rfl hM_mul,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_comm]
    rw [add_assoc]; congr 1; congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum]
  have hψM_odd :
      ∀ b ∈ Ico 1 M, ψM ((M - b : ℕ) : ZMod M) = -ψM (b : ZMod M) := fun b hb ↦ by
    have h1 : ((M - b : ℕ) : ZMod M) = -(b : ZMod M) := by
      rw [Nat.cast_sub (mem_Ico.mp hb).2.le, ZMod.natCast_self, zero_sub]
    have h2 : ψM (-1 : ZMod M) = -1 := by
      have h1u : IsUnit (-1 : ZMod M) := isUnit_one.neg
      have h1u_dp : IsUnit (-1 : ZMod (d * p)) := isUnit_one.neg
      rw [gkChangeLevel_apply _ _ h1u, map_neg, map_one,
        gkChangeLevel_apply _ _ h1u_dp, map_neg, map_one, hψ_odd]
    rw [h1, show -(b : ZMod M) = (-1 : ZMod M) * (b : ZMod M) by ring, map_mul, h2, neg_one_mul]
  have hM_norm : ‖(M : K)‖ = (p : ℝ)⁻¹ ^ k := by
    rw [show (M : K) =
        algebraMap ℚ_[p] K (((d : ℤ_[p]) * (p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) by simp [M],
      fg_norm_padicInt, norm_mul, norm_pow,
      PadicInt.norm_natCast_eq_one_iff.mpr hdp.symm, one_mul, PadicInt.norm_p]
  have hψM_le : ∀ b : ℕ, ‖ψM (b : ZMod M)‖ ≤ 1 := fun b ↦ by
    rw [hψM_apply]; split_ifs
    · simp
    · exact hψ_int _
  have hnat_le : ∀ n : ℕ, ‖(n : K)‖ ≤ 1 := fun n ↦ by
    rw [show (n : K) = algebraMap ℚ_[p] K ((n : ℤ_[p]) : ℚ_[p]) by simp, fg_norm_padicInt]
    exact PadicInt.norm_le_one _
  have hr1_bd :
      ‖(∑ b ∈ range M, ψM (b : ZMod M) * (-(1 / 2 : K) * (b : K) ^ m)) / (m : K)‖ ≤
      (p : ℝ)⁻¹ ^ k := by
    have h2_ne : (2 : K) ≠ 0 := two_ne_zero
    have hm_even : Even m := by
      obtain ⟨q, hq⟩ := hp.odd_of_ne_two hp2
      exact ⟨q * p ^ (2 * k), by dsimp only [m]; rw [show p - 1 = 2 * q by omega]; ring⟩
    have hpair : ∑ b ∈ range M, ψM (b : ZMod M) * (b : K) ^ m =
        (1 / 2 : K) *
          ∑ b ∈ Ico 1 M, ψM (b : ZMod M) * ((b : K) ^ m - ((M - b : ℕ) : K) ^ m) := by
      have hrg : range M = insert 0 (Ico 1 M) := by
        ext b; simp only [mem_range, mem_insert, mem_Ico]; have := NeZero.pos M; omega
      have hψ0 : ψM (0 : ZMod M) = 0 := by
        rw [show (0 : ZMod M) = ((0 : ℕ) : ZMod M) from Nat.cast_zero.symm, hψM_apply,
          ite_eq_left (dvd_zero p)]
      rw [hrg, Finset.sum_insert (by simp), Nat.cast_zero, hψ0, zero_mul, zero_add]
      have hflip : ∑ b ∈ Ico 1 M, ψM (b : ZMod M) * ((M - b : ℕ) : K) ^ m =
          -∑ b ∈ Ico 1 M, ψM (b : ZMod M) * (b : K) ^ m := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun b _ ↦ M - b)
          (fun b hb ↦ by simp only [mem_Ico] at hb ⊢; omega)
          (fun b₁ hb₁ b₂ hb₂ h ↦ by simp only [mem_Ico] at hb₁ hb₂; omega)
          (fun b hb ↦ ⟨M - b, by simp only [mem_Ico] at hb ⊢; omega,
            by simp only [mem_Ico] at hb; omega⟩)
          fun b hb ↦ by rw [hψM_odd b hb]; ring
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hflip, sub_neg_eq_add]
      field_simp [h2_ne]; ring
    have h2_norm : ‖(2 : K)‖ = 1 := by
      rw [show (2 : K) = algebraMap ℚ_[p] K (((2 : ℕ) : ℤ_[p]) : ℚ_[p]) by
          rw [PadicInt.coe_natCast, map_natCast, Nat.cast_ofNat],
        fg_norm_padicInt, PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr
          fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))]
    have hrew : (∑ b ∈ range M, ψM (b : ZMod M) * (-(1 / 2 : K) * (b : K) ^ m)) / (m : K) =
        -(1 / 4 : K) * ∑ b ∈ Ico 1 M, ψM (b : ZMod M) *
          (((b : K) ^ m - ((M - b : ℕ) : K) ^ m) / (m : K)) := by
      rw [show ∑ b ∈ range M, ψM (b : ZMod M) * (-(1 / 2 : K) * (b : K) ^ m) =
          -(1 / 2 : K) * ∑ b ∈ range M, ψM (b : ZMod M) * (b : K) ^ m by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        hpair, show -(1 / 2 : K) * ((1 / 2 : K) * ∑ b ∈ Ico 1 M,
            ψM (b : ZMod M) * ((b : K) ^ m - ((M - b : ℕ) : K) ^ m)) / (m : K) =
          -(1 / 4 : K) * ((∑ b ∈ Ico 1 M, ψM (b : ZMod M) *
            ((b : K) ^ m - ((M - b : ℕ) : K) ^ m)) / (m : K)) by ring,
        Finset.sum_div]
      congr 1; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrew, norm_mul, norm_neg, show (1 / 4 : K) = ((2 : K) ^ 2)⁻¹ by norm_num, norm_inv,
      norm_pow, h2_norm, one_pow, inv_one, one_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b hb ↦ ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hψM_le b)).trans ?_
    have hbin : ((M - b : ℕ) : K) ^ m - (b : K) ^ m =
        (m : K) * ∑ j ∈ Ico 1 (m + 1), (((m - 1).choose (j - 1) : ℕ) : K) / (j : K) *
          (M : K) ^ j * (-(b : K)) ^ (m - j) := by
      rw [Nat.cast_sub (mem_Ico.mp hb).2.le,
        show ((M : K) - (b : K)) ^ m = ((M : K) + -(b : K)) ^ m by ring, add_pow,
        show range (m + 1) = insert 0 (Ico 1 (m + 1)) by
          ext j; simp only [mem_range, mem_insert, mem_Ico]; omega,
        Finset.sum_insert (by simp), pow_zero, Nat.sub_zero, Nat.choose_zero_right,
        Nat.cast_one, one_mul, mul_one, hm_even.neg_pow, add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
      have hch : (j : K) * (m.choose j : K) = (m : K) * ((m - 1).choose (j - 1) : K) := by
        exact_mod_cast (by
          rw [mul_comm]; simpa [Nat.sub_add_cancel hj1, Nat.sub_add_cancel hm_pos] using
            (Nat.add_one_mul_choose_eq (m - 1) (j - 1)).symm)
      have hj0 : (j : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv : (m.choose j : K) =
          (m : K) * (((m - 1).choose (j - 1) : ℕ) : K) / (j : K) := by
        rw [eq_div_iff hj0]; linear_combination hch
      rw [hdiv]; ring
    rw [show ((b : K) ^ m - ((M - b : ℕ) : K) ^ m) / (m : K) =
        -((((M - b : ℕ) : K) ^ m - (b : K) ^ m) / (m : K)) by ring,
      hbin, mul_div_cancel_left₀ _ hm_ne, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_neg, hM_norm]
    have hv : multiplicity p j ≤ j - 1 := by
      by_contra hgt; push Not at hgt
      have hpow : p ^ j ≤ j :=
        (Nat.pow_le_pow_right hp.pos (by omega)).trans
          (Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p j))
      have h3j : ∀ u : ℕ, u < 3 ^ u := fun u ↦ by
        induction u with | zero => norm_num | succ v ih => rw [pow_succ]; omega
      have := h3j j; have := Nat.pow_le_pow_left hp3 j; omega
    have hj_norm : 1 / ‖(j : K)‖ ≤ (p : ℝ) ^ (j - 1) := by
      rw [show (j : K) = algebraMap ℚ_[p] K ((j : ℚ_[p])) by simp, norm_algebraMap',
        Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (by omega)),
        Padic.valuation_natCast, zpow_neg, zpow_natCast, one_div, inv_inv]
      exact pow_le_pow_right₀ (by exact_mod_cast hp.one_le) hv
    calc ‖(((m - 1).choose (j - 1) : ℕ) : K)‖ / ‖(j : K)‖ *
          ((p : ℝ)⁻¹ ^ k) ^ j * ‖(b : K)‖ ^ (m - j)
        ≤ (1 / ‖(j : K)‖) * ((p : ℝ)⁻¹ ^ k) ^ j := by
          refine (mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ (norm_nonneg _) (hnat_le b))).trans ?_
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hnat_le _) (norm_nonneg _)) (by positivity)
      _ ≤ (p : ℝ) ^ (j - 1) * ((p : ℝ)⁻¹ ^ k) ^ j :=
          mul_le_mul_of_nonneg_right hj_norm (by positivity)
      _ ≤ (p : ℝ)⁻¹ ^ k := by
          rw [← pow_mul, ← zpow_natCast,
            show ((p : ℝ)⁻¹ ^ (k * j)) = (p : ℝ) ^ (-((k * j : ℕ) : ℤ)) by
              rw [inv_pow, ← zpow_natCast, ← zpow_neg],
            ← zpow_add₀ (by exact_mod_cast hp.ne_zero),
            show (p : ℝ)⁻¹ ^ k = (p : ℝ) ^ (-(k : ℤ)) by simp [zpow_neg]]
          refine zpow_le_zpow_right₀ (by exact_mod_cast hp.one_le) ?_
          have h1 : k + (j - 1) ≤ k * j := by
            rcases eq_or_lt_of_le hj1 with rfl | hj2
            · simp
            · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
              rw [show j' + 2 - 1 = j' + 1 by omega]; nlinarith
          omega
  have hr2_bd :
      ‖(∑ r ∈ Ico 2 (m + 2), (((m + 1).choose r : ℕ) : K) / ((m + 1 : ℕ) : K) *
          (bernoulli r : K) * (M : K) ^ (r - 1) *
          ∑ b ∈ range M, ψM (b : ZMod M) * (b : K) ^ (m + 1 - r)) / (m : K)‖ ≤
      (p : ℝ) ^ (3 : ℤ) * (p : ℝ)⁻¹ ^ k := by
    rw [Finset.sum_div]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun r hr ↦ ?_
    have hr2 : 2 ≤ r := (mem_Ico.mp hr).1
    have hch : (((m + 1).choose r : ℕ) : K) / (((m + 1 : ℕ) : K) * (m : K)) =
        (((m - 1).choose (r - 2) : ℕ) : K) / ((r : K) * ((r - 1 : ℕ) : K)) := by
      have h1 : (r : K) * ((m + 1).choose r : K) =
          ((m + 1 : ℕ) : K) * (m.choose (r - 1) : K) := by
        exact_mod_cast (by
          rw [mul_comm]; simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using
            (Nat.add_one_mul_choose_eq m (r - 1)).symm)
      have h2 : ((r - 1 : ℕ) : K) * (m.choose (r - 1) : K) =
          (m : K) * ((m - 1).choose (r - 2) : K) := by
        exact_mod_cast (by
          rw [mul_comm]
          simpa [show r - 2 + 1 = r - 1 by omega, Nat.sub_add_cancel hm_pos] using
            (Nat.add_one_mul_choose_eq (m - 1) (r - 2)).symm)
      have hr0 : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr10 : ((r - 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm1_ne, hm_ne, hr0, hr10]
      linear_combination ((r - 1 : ℕ) : K) * h1 + ((m + 1 : ℕ) : K) * h2
    rw [show (((m + 1).choose r : ℕ) : K) / ((m + 1 : ℕ) : K) * (bernoulli r : K) *
          (M : K) ^ (r - 1) * (∑ b ∈ range M, ψM (b : ZMod M) * (b : K) ^ (m + 1 - r)) /
          (m : K) =
        ((((m + 1).choose r : ℕ) : K) / (((m + 1 : ℕ) : K) * (m : K))) * (bernoulli r : K) *
          (M : K) ^ (r - 1) * ∑ b ∈ range M, ψM (b : ZMod M) * (b : K) ^ (m + 1 - r) by
          field_simp [hm1_ne, hm_ne],
      hch, norm_mul, norm_mul, norm_mul, norm_div, norm_pow, hM_norm]
    have hsum_le : ‖∑ b ∈ range M, ψM (b : ZMod M) * (b : K) ^ (m + 1 - r)‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ ↦ by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (by positivity) (hψM_le b)).trans
          (pow_le_one₀ (norm_nonneg _) (hnat_le b))
    have hber_le : ‖(bernoulli r : K)‖ ≤ (p : ℝ) := by
      rw [show (bernoulli r : K) = algebraMap ℚ_[p] K (bernoulli r : ℚ_[p]) by simp,
        norm_algebraMap']; exact klBernoulli_norm_le_p p r
    have hv : multiplicity p (r * (r - 1)) ≤ r - 1 := by
      by_contra hgt; push Not at hgt
      have hpow : p ^ r ≤ r * (r - 1) :=
        (Nat.pow_le_pow_right hp.pos (by omega)).trans
          (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega))
            (pow_multiplicity_dvd p (r * (r - 1))))
      have h3r : ∀ j : ℕ, 2 ≤ j → j * (j - 1) < 3 ^ j := fun j hj ↦ by
        induction j with
        | zero => omega
        | succ u ih =>
          rcases lt_or_ge u 2 with hu2 | hu2
          · interval_cases u <;> norm_num
          · obtain ⟨v, rfl⟩ : ∃ v, u = v + 2 := ⟨u - 2, by omega⟩
            have hih := ih hu2
            have hsub : v + 2 - 1 = v + 1 := by omega
            rw [hsub] at hih
            rw [pow_succ, Nat.add_sub_cancel]
            have : (v + 2 + 1) * (v + 2) ≤ 3 * ((v + 2) * (v + 1)) := by nlinarith
            omega
      have := h3r r hr2; have := Nat.pow_le_pow_left hp3 r; omega
    have hden : 1 / ‖(r : K) * ((r - 1 : ℕ) : K)‖ ≤ (p : ℝ) ^ (r - 1) := by
      rw [show (r : K) * ((r - 1 : ℕ) : K) =
          algebraMap ℚ_[p] K ((r * (r - 1) : ℕ) : ℚ_[p]) by simp,
        norm_algebraMap',
        Padic.norm_eq_zpow_neg_valuation
          (Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (by omega)).ne'),
        Padic.valuation_natCast, zpow_neg, zpow_natCast, one_div, inv_inv]
      exact pow_le_pow_right₀ (by exact_mod_cast hp.one_le) hv
    calc _ ≤ (1 / ‖(r : K) * ((r - 1 : ℕ) : K)‖) * (p : ℝ) *
          ((p : ℝ)⁻¹ ^ k) ^ (r - 1) := by
          refine (mul_le_of_le_one_right (by positivity) hsum_le).trans ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul
            (div_le_div_of_nonneg_right (hnat_le _) (norm_nonneg _)) hber_le (norm_nonneg _)
            (div_nonneg zero_le_one (norm_nonneg _))) (by positivity)
      _ ≤ (p : ℝ) ^ (r - 1) * (p : ℝ) * ((p : ℝ)⁻¹ ^ k) ^ (r - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hden hp0.le) (by positivity)
      _ ≤ (p : ℝ) ^ (3 : ℤ) * (p : ℝ)⁻¹ ^ k := by
          rw [mul_right_comm, ← pow_mul,
            show (p : ℝ) ^ (r - 1) * (p : ℝ)⁻¹ ^ (k * (r - 1)) =
              (p : ℝ) ^ (((r - 1 : ℕ) : ℤ) - (k * (r - 1) : ℕ)) by
              rw [inv_pow, ← div_eq_mul_inv, ← zpow_natCast,
                ← zpow_natCast (p : ℝ) (k * (r - 1)),
                ← zpow_sub₀ (by exact_mod_cast hp.ne_zero)],
            show (p : ℝ) ^ (((r - 1 : ℕ) : ℤ) - (k * (r - 1) : ℕ)) * (p : ℝ) =
              (p : ℝ) ^ (((r - 1 : ℕ) : ℤ) - (k * (r - 1) : ℕ) + 1) by
              rw [zpow_add_one₀ (by exact_mod_cast hp.ne_zero)],
            show (p : ℝ) ^ (3 : ℤ) * (p : ℝ)⁻¹ ^ k = (p : ℝ) ^ ((3 : ℤ) - (k : ℤ)) by
              rw [inv_pow, ← div_eq_mul_inv, ← zpow_natCast,
                ← zpow_sub₀ (by exact_mod_cast hp.ne_zero)]]
          refine zpow_le_zpow_right₀ (by exact_mod_cast hp.one_le) ?_
          have h1 : k - 1 ≤ (k - 1) * (r - 1) := Nat.le_mul_of_pos_right (k - 1) (by omega)
          have hmul : k * (r - 1) = (k - 1) * (r - 1) + (r - 1) := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
          omega
  rw [hBM_exp, add_div]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hr2_bd)
  exact hr1_bd.trans (le_mul_of_one_le_left (by positivity)
    (one_le_zpow₀ (by exact_mod_cast hp.one_le) (by norm_num)))


/-- **Log-Sum Grouping Approximation for Ferrero--Greenberg**:
for $k \ge 2$ with $d < p^{k - 1}$ and $M = d p^k$, the weighted log-sum
$M^{-1} \sum_{b < M} \psi_M(b) b \log_p(b)$ approximates the Morita-Gamma sum
$\sum_{a = 1}^{d - 1} \psi(a) (\log_p(\Gamma_p(x_a)) + (x_a - y_a)(\log_p(d) + 1))$
up to $p$-adic error $p^2 p^{-k}$. -/
theorem gkLogSum_approx {p d k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) [NeZero d]
    (hd2 : 2 < d) (hdp : Nat.Coprime d p) (hk2 : 2 ≤ k) (hdk : d < p ^ (k - 1))
    {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (ψ : DirichletCharacter K d) (hψ_int : ∀ x, ‖ψ x‖ ≤ 1)
    (hψ_sum0 : ∑ a ∈ Ico 1 d, ψ (a : ZMod d) = 0)
    (xa : ℕ → ℕ → ℕ)
    (hxa_def : ∀ j a, xa j a = ((d : ZMod (p ^ j))⁻¹ * (a : ZMod (p ^ j))).val)
    (aInv : ℕ → ℕ)
    (hxa_count : ∀ a ∈ Ico 1 d,
      ((range (xa k a)).filter (fun t ↦ ¬p ∣ t)).card = xa k a - xa (k - 1) (aInv a) ∧
      xa (k - 1) (aInv a) ≤ xa k a) :
    let M : ℕ := d * p ^ k
    have _ : NeZero M :=
      ⟨mul_ne_zero (NeZero.ne d) (pow_ne_zero k (Fact.out : p.Prime).ne_zero)⟩
    let ψdp : DirichletCharacter K (d * p) :=
      DirichletCharacter.changeLevel (dvd_mul_right d p) ψ
    let hM_eq : M = (d * p) * p ^ (k - 1) := by
      dsimp only [M]; rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    let ψM : DirichletCharacter K M :=
      DirichletCharacter.changeLevel (hM_eq ▸ dvd_mul_right (d * p) (p ^ (k - 1))) ψdp
    ‖(∑ b ∈ range M, ψM (b : ZMod M) * (b : K) *
        algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p]))) / (M : K) -
      ∑ a ∈ Ico 1 d, ψ (a : ZMod d) *
        (algebraMap ℚ_[p] K (klPadicLog p hp2 (gkPadicGamma p (xa k a : ℤ_[p]))) +
        algebraMap ℚ_[p] K
          (((xa k a : ℤ_[p]) - (xa (k - 1) (aInv a) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) *
          (algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p])) + 1))‖ ≤
      (p : ℝ) ^ (2 : ℤ) * (p : ℝ)⁻¹ ^ k := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero (d * p) := ⟨mul_ne_zero (NeZero.ne d) hp.ne_zero⟩
  have _ : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  intro M _ ψdp hM_eq ψM
  have hM_ne : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hM_norm : ‖(M : K)‖ = (p : ℝ)⁻¹ ^ k := by
    rw [show (M : K) =
        algebraMap ℚ_[p] K (((d : ℤ_[p]) * (p : ℤ_[p]) ^ k : ℤ_[p]) : ℚ_[p]) by simp [M],
      fg_norm_padicInt, norm_mul, norm_pow,
      PadicInt.norm_natCast_eq_one_iff.mpr hdp.symm, one_mul, PadicInt.norm_p]
  have hd1 : ‖(d : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr hdp.symm
  have hd1_K : ‖(d : K)‖ = 1 := by
    rw [show (d : K) = algebraMap ℚ_[p] K ((d : ℤ_[p]) : ℚ_[p]) by simp,
      fg_norm_padicInt, hd1]
  have hψM_apply :
      ∀ b : ℕ, ψM (b : ZMod M) = if p ∣ b then 0 else ψ (b : ZMod d) := fun b ↦ by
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
        rw [gkChangeLevel_apply _ _ hbu, map_natCast,
          gkChangeLevel_apply _ _ hbu_dp, map_natCast]
      · have hnu1 : ¬IsUnit (b : ZMod M) := fun hu ↦ hdb
          (((ZMod.isUnit_iff_coprime b M).mp hu).coprime_dvd_right (dvd_mul_right d _))
        have hnu2 : ¬IsUnit (b : ZMod d) := fun hu ↦ hdb ((ZMod.isUnit_iff_coprime b d).mp hu)
        rw [MulChar.map_nonunit _ hnu1, MulChar.map_nonunit _ hnu2]
  have hxa_mul :
      ∀ a : ℕ, ((d * xa k a : ℕ) : ZMod (p ^ k)) = (a : ZMod (p ^ k)) := fun a ↦ by
    have hdu : IsUnit (d : ZMod (p ^ k)) :=
      (ZMod.isUnit_iff_coprime d (p ^ k)).mpr (hdp.pow_right k)
    rw [hxa_def, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc,
      ZMod.mul_inv_of_unit _ hdu, one_mul]
  have hgroup : (∑ b ∈ range M, ψM (b : ZMod M) * (b : K) *
        algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p]))) / (M : K) =
      ∑ a ∈ Ico 1 d, ψ (a : ZMod d) *
        ((∑ t ∈ (range (p ^ k)).filter (fun t ↦ ¬p ∣ t),
          let b := if t < xa k a then d * t + (d - (d * xa k a - a) / p ^ k) * p ^ k
            else d * t - ((d * xa k a - a) / p ^ k) * p ^ k
          (b : K) * algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p]))) / (M : K)) := by
    have hdouble : ∑ b ∈ range M, ψM (b : ZMod M) * (b : K) *
          algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p])) =
        ∑ a ∈ Ico 1 d, ψ (a : ZMod d) * ∑ s ∈ range (p ^ k),
          if p ∣ (a + d * s) then 0 else ((a + d * s : ℕ) : K) *
            algebraMap ℚ_[p] K (klPadicLog p hp2 ((a + d * s : ℕ) : ℤ_[p])) := by
      have h1 : ∑ b ∈ range M, ψM (b : ZMod M) * (b : K) *
            algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p])) =
          ∑ a ∈ range d, ∑ s ∈ range (p ^ k),
            ψM ((a + d * s : ℕ) : ZMod M) * ((a + d * s : ℕ) : K) *
              algebraMap ℚ_[p] K (klPadicLog p hp2 ((a + d * s : ℕ) : ℤ_[p])) := by
        rw [← Finset.sum_product']; symm
        refine Finset.sum_bij (fun x _ ↦ x.1 + d * x.2)
          (fun x hx ↦ by
            simp only [mem_product, mem_range] at hx ⊢
            calc x.1 + d * x.2 < d + d * x.2 := Nat.add_lt_add_right hx.1 _
              _ = d * (x.2 + 1) := by ring
              _ ≤ d * p ^ k := Nat.mul_le_mul_left d hx.2)
          (fun x₁ hx₁ x₂ hx₂ h ↦ by
            simp only [mem_product, mem_range] at hx₁ hx₂
            have hmod : (x₁.1 + d * x₁.2) % d = (x₂.1 + d * x₂.2) % d := congrArg (· % d) h
            rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hx₁.1, Nat.mod_eq_of_lt hx₂.1] at hmod
            exact Prod.ext hmod (by nlinarith [NeZero.pos d]))
          (fun b hb ↦ ⟨(b % d, b / d), by
            simp only [mem_product, mem_range] at hb ⊢
            exact ⟨Nat.mod_lt b (NeZero.pos d),
              (Nat.div_lt_iff_lt_mul (NeZero.pos d)).mpr (by simpa [M, mul_comm] using hb)⟩,
            Nat.mod_add_div b d⟩)
          fun _ _ ↦ rfl
      rw [h1, show range d = insert 0 (Ico 1 d) by
          ext a; simp only [mem_range, mem_insert, mem_Ico]; have := NeZero.pos d; omega,
        Finset.sum_insert (by simp)]
      have h0_zero : ∑ s ∈ range (p ^ k),
          ψM ((0 + d * s : ℕ) : ZMod M) * ((0 + d * s : ℕ) : K) *
            algebraMap ℚ_[p] K (klPadicLog p hp2 ((0 + d * s : ℕ) : ℤ_[p])) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by
          rw [hψM_apply, zero_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
            MulChar.map_zero]; split_ifs <;> simp
      rw [h0_zero, zero_add]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hψM_apply, show ((a + d * s : ℕ) : ZMod d) = (a : ZMod d) by simp]
      split_ifs <;> simp [mul_assoc]
    rw [hdouble, Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [mul_div_assoc]; congr 1; congr 1
    have hxa_lt : xa k a < p ^ k := by rw [hxa_def]; exact ZMod.val_lt _
    have hxa_ge : a ≤ d * xa k a := by
      by_contra hlt; push Not at hlt
      have hpk_gt : d < p ^ k := hdk.trans_le (Nat.pow_le_pow_right hp.pos (by omega))
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mp (hxa_mul a)
      rw [Nat.ModEq, Nat.mod_eq_of_lt (hlt.trans ((mem_Ico.mp ha).2.trans hpk_gt)),
        Nat.mod_eq_of_lt ((mem_Ico.mp ha).2.trans hpk_gt)] at h2; omega
    have hqa_dvd : p ^ k ∣ d * xa k a - a :=
      (Nat.modEq_iff_dvd' hxa_ge).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp (hxa_mul a)).symm
    set qa := (d * xa k a - a) / p ^ k
    have hqa_eq : qa * p ^ k = d * xa k a - a := by
      rw [mul_comm]; exact Nat.mul_div_cancel' hqa_dvd
    have hrew_s : ∑ s ∈ range (p ^ k),
          (if p ∣ a + d * s then (0 : K) else ((a + d * s : ℕ) : K) *
            algebraMap ℚ_[p] K (klPadicLog p hp2 ((a + d * s : ℕ) : ℤ_[p]))) =
        ∑ t ∈ range (p ^ k),
          let b := if t < xa k a then d * t + (d - qa) * p ^ k else d * t - qa * p ^ k
          if p ∣ t then (0 : K) else (b : K) *
            algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p])) := by
      refine Finset.sum_bij (fun s _ ↦ (s + xa k a) % p ^ k)
        (fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos k)))
        (fun s₁ hs₁ s₂ hs₂ h ↦ by
          have h1 : s₁ < p ^ k := mem_range.mp hs₁
          have h2 : s₂ < p ^ k := mem_range.mp hs₂
          by_cases hlt1 : s₁ + xa k a < p ^ k <;> by_cases hlt2 : s₂ + xa k a < p ^ k
          · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h; omega
          · rw [Nat.mod_eq_of_lt hlt1,
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
          · rw [Nat.mod_eq_of_lt hlt2,
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega)
        (fun t ht ↦ by
          have ht_lt : t < p ^ k := mem_range.mp ht
          by_cases htx : t < xa k a
          · refine ⟨t + p ^ k - xa k a, mem_range.mpr (by omega), ?_⟩
            rw [show t + p ^ k - xa k a + xa k a = t + p ^ k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]
          · refine ⟨t - xa k a, mem_range.mpr (by omega), ?_⟩
            rw [show t - xa k a + xa k a = t by omega, Nat.mod_eq_of_lt ht_lt])
        fun s hs ↦ by
          have hs_lt : s < p ^ k := mem_range.mp hs
          set t := (s + xa k a) % p ^ k
          have hb_eq : a + d * s =
              if t < xa k a then d * t + (d - qa) * p ^ k else d * t - qa * p ^ k := by
            by_cases hlt : s + xa k a < p ^ k
            · have ht_eq : t = s + xa k a := Nat.mod_eq_of_lt hlt
              rw [ite_eq_right (by omega : ¬t < xa k a), ht_eq, mul_add, hqa_eq]; omega
            · have ht_eq : t = s + xa k a - p ^ k := by
                dsimp only [t]
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [ite_eq_left (by omega : t < xa k a), ht_eq,
                Nat.mul_sub, Nat.sub_mul, mul_add, hqa_eq]
              have hge_pk : p ^ k ≤ s + xa k a := by omega
              have h1 : d * p ^ k ≤ d * s + d * xa k a := by nlinarith [hge_pk]
              have h2 : d * xa k a - a ≤ d * p ^ k :=
                (Nat.sub_le _ _).trans (Nat.mul_le_mul_left d hxa_lt.le)
              omega
          have hdvd_iff : p ∣ a + d * s ↔ p ∣ t := by
            have hpk : p ∣ p ^ k := dvd_pow_self p (by omega)
            have h1 : (a + d * s : ℕ) ≡ d * t [MOD p] := by
              rw [hb_eq]; split_ifs with hlt_t
              · simpa using (Nat.ModEq.add_left (d * t) (Nat.modEq_zero_iff_dvd.mpr
                  (dvd_mul_of_dvd_right hpk (d - qa)))).symm
              · have hsub : qa * p ^ k ≤ d * t := by
                  rw [hqa_eq]
                  have hxt : xa k a ≤ t := Nat.le_of_not_lt hlt_t
                  have hle : d * xa k a - a ≤ d * xa k a := Nat.sub_le _ _
                  nlinarith [hxt, hle]
                rw [← Nat.sub_add_cancel hsub]
                simpa using (Nat.ModEq.add_left (d * t - qa * p ^ k) (Nat.modEq_zero_iff_dvd.mpr
                  (dvd_mul_of_dvd_right hpk qa))).symm
            rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
            refine ⟨fun h0 ↦ ?_, fun h0 ↦ h1.trans (by simpa using h0.mul_left d)⟩
            have hd0 : p ∣ d * t := Nat.modEq_zero_iff_dvd.mp (h1.symm.trans h0)
            exact Nat.modEq_zero_iff_dvd.mpr ((hp.coprime_iff_not_dvd.mpr fun hd ↦
              hp.not_dvd_one (hdp.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)).dvd_of_dvd_mul_left hd0)
          by_cases hp_t : p ∣ t
          · rw [ite_eq_left (hdvd_iff.mpr hp_t), ite_eq_left hp_t]
          · rw [ite_eq_right (mt hdvd_iff.mp hp_t), ite_eq_right hp_t, hb_eq]
    rw [hrew_s, Finset.sum_filter]
    exact Finset.sum_congr rfl fun t _ ↦ by by_cases hpt : p ∣ t <;> simp [hpt]
  have hTk_exp : ∑ a ∈ Ico 1 d, ψ (a : ZMod d) *
        (algebraMap ℚ_[p] K (klPadicLog p hp2 (gkPadicGamma p (xa k a : ℤ_[p]))) +
        algebraMap ℚ_[p] K
          (((xa k a : ℤ_[p]) - (xa (k - 1) (aInv a) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) *
          (algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p])) + 1)) =
      ∑ a ∈ Ico 1 d, ψ (a : ZMod d) *
        ∑ t ∈ (range (p ^ k)).filter (fun t ↦ ¬p ∣ t),
          if t < xa k a then
            algebraMap ℚ_[p] K
              (klPadicLog p hp2 (t : ℤ_[p]) + klPadicLog p hp2 (d : ℤ_[p]) + 1)
          else 0 := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_; congr 1
    have hsub : ((range (p ^ k)).filter (fun t ↦ ¬p ∣ t)).filter (fun t ↦ t < xa k a) =
        (range (xa k a)).filter (fun t ↦ ¬p ∣ t) := by
      ext t; simp only [mem_filter, mem_range]
      have hxa_lt : xa k a < p ^ k := by rw [hxa_def]; exact ZMod.val_lt _
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1.trans hxa_lt, h2⟩, h1⟩⟩
    rw [← Finset.sum_filter, hsub]
    have hsplit : ∑ t ∈ (range (xa k a)).filter (fun t ↦ ¬p ∣ t),
          algebraMap ℚ_[p] K
            (klPadicLog p hp2 (t : ℤ_[p]) + klPadicLog p hp2 (d : ℤ_[p]) + 1) =
        algebraMap ℚ_[p] K (∑ t ∈ (range (xa k a)).filter (fun t ↦ ¬p ∣ t),
          klPadicLog p hp2 (t : ℤ_[p])) +
        (((range (xa k a)).filter (fun t ↦ ¬p ∣ t)).card : K) *
          (algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p])) + 1) := by
      simp_rw [map_add, map_one, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        map_sum]; ring
    have hlog_gam : klPadicLog p hp2 (gkPadicGamma p (xa k a : ℤ_[p])) =
        ∑ t ∈ (range (xa k a)).filter (fun t ↦ ¬p ∣ t),
          klPadicLog p hp2 (t : ℤ_[p]) := by
      rw [(gkPadicGamma_props hp2).1 (xa k a), gkGammaNat_eq]
      have hlog_sign : klPadicLog p hp2 ((-1 : ℤ_[p]) ^ xa k a) = 0 := by
        rcases Nat.even_or_odd (xa k a) with he | ho
        · rw [he.neg_one_pow, klPadicLog_eq, ite_eq_left norm_one,
            (klDiamond_props hp2).2.2.2.1 (by simp : ‖(1 : ℤ_[p]) - 1‖ < 1),
            klPadicLogUnit_one]
        · rw [ho.neg_one_pow, (gkPadicLog_prod_units hp2).1]
      have hfilt_eq : (Ico 1 (xa k a)).filter (fun t ↦ ¬p ∣ t) =
          (range (xa k a)).filter (fun t ↦ ¬p ∣ t) := by
        ext t; simp only [mem_filter, mem_Ico, mem_range]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦
            ⟨⟨Nat.pos_of_ne_zero (fun h0 ↦ h2 (h0 ▸ dvd_zero p)), h1⟩, h2⟩⟩
      have hfilt1 : ∀ j ∈ (range (xa k a)).filter (fun t ↦ ¬p ∣ t),
          ‖(j : ℤ_[p])‖ = 1 :=
        fun j hj ↦ PadicInt.norm_natCast_eq_one_iff.mpr
          (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hj).2)
      rw [hfilt_eq, (klPadicLog_mul_and_continuous hp2).1 (by rw [norm_pow]; simp)
        (by rw [norm_prod]; exact Finset.prod_eq_one hfilt1), hlog_sign, zero_add,
        (gkPadicLog_prod_units hp2).2 _ hfilt1]
    rw [hsplit, hlog_gam, (hxa_count a ha).1, Nat.cast_sub (hxa_count a ha).2]
    simp [PadicInt.coe_sub]
  rw [hgroup, hTk_exp, ← Finset.sum_sub_distrib]
  have hindep : ∑ a ∈ Ico 1 d, ψ (a : ZMod d) *
      ((∑ t ∈ (range (p ^ k)).filter (fun t ↦ ¬p ∣ t),
        ((d * t : ℕ) : K) * algebraMap ℚ_[p] K
          (klPadicLog p hp2 (d : ℤ_[p]) + klPadicLog p hp2 (t : ℤ_[p]))) / (M : K)) = 0 := by
    rw [← Finset.sum_mul, hψ_sum0, zero_mul]
  have hsub0 : ∀ X : K, X = X - ∑ a ∈ Ico 1 d, ψ (a : ZMod d) *
      ((∑ t ∈ (range (p ^ k)).filter (fun t ↦ ¬p ∣ t),
        ((d * t : ℕ) : K) * algebraMap ℚ_[p] K
          (klPadicLog p hp2 (d : ℤ_[p]) + klPadicLog p hp2 (t : ℤ_[p]))) / (M : K)) :=
    fun X ↦ by rw [hindep, sub_zero]
  rw [hsub0 (∑ a ∈ Ico 1 d, _), ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a _ ↦ ?_
  rw [← mul_sub, ← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hψ_int _)).trans ?_
  set qa := (d * xa k a - a) / p ^ k
  have hqa_le_d : qa < d := by
    have hxa_lt : xa k a < p ^ k := by rw [hxa_def]; exact ZMod.val_lt _
    have h1 : d * xa k a - a < d * p ^ k := by
      have := Nat.mul_lt_mul_of_pos_left hxa_lt (NeZero.pos d); omega
    exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos k)).mpr (by simpa [mul_comm] using h1)
  set ct : ℕ → ℤ := fun t ↦ if t < xa k a then (d : ℤ) - (qa : ℤ) else -(qa : ℤ)
  have hqa_sum_bd : ‖(-(qa : K) / (d : K)) *
      ∑ t ∈ (range (p ^ k)).filter (fun t ↦ ¬p ∣ t),
        algebraMap ℚ_[p] K
          (klPadicLog p hp2 (t : ℤ_[p]) + klPadicLog p hp2 (d : ℤ_[p]) + 1)‖ ≤
      (p : ℝ) ^ (2 : ℤ) * (p : ℝ)⁻¹ ^ k := by
    rw [norm_mul, norm_div, norm_neg, hd1_K, div_one]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by
      rw [show (qa : K) = algebraMap ℚ_[p] K ((qa : ℤ_[p]) : ℚ_[p]) by simp,
        fg_norm_padicInt]; exact PadicInt.norm_le_one _)).trans ?_
    simp_rw [map_add, map_one, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← map_sum]
    have hcard_norm : ‖(((range (p ^ k)).filter (fun t ↦ ¬p ∣ t)).card : K)‖ ≤
        (p : ℝ) * (p : ℝ)⁻¹ ^ k := by
      rw [gkCard_coprime_prime_pow (by omega : 1 ≤ k),
        show (((p - 1) * p ^ (k - 1) : ℕ) : K) =
          algebraMap ℚ_[p] K
            ((((p - 1 : ℕ) : ℤ_[p]) * (p : ℤ_[p]) ^ (k - 1) : ℤ_[p]) : ℚ_[p]) by simp,
        fg_norm_padicInt, norm_mul, norm_pow, PadicInt.norm_p]
      refine (mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)).trans_eq ?_
      rw [show (p : ℝ) * (p : ℝ)⁻¹ ^ k =
          (p : ℝ) * ((p : ℝ)⁻¹ * (p : ℝ)⁻¹ ^ (k - 1)) by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)],
        ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero), one_mul]
    have hlog_sum_bd : ‖algebraMap ℚ_[p] K
        (∑ t ∈ (range (p ^ k)).filter (fun t ↦ ¬p ∣ t),
          klPadicLog p hp2 (t : ℤ_[p]))‖ ≤ (p : ℝ)⁻¹ ^ k := by
      have hlog_eq : ∑ t ∈ (range (p ^ k)).filter (fun t ↦ ¬p ∣ t),
          klPadicLog p hp2 (t : ℤ_[p]) = klPadicLog p hp2 (gkPadicGamma p (p ^ k : ℤ_[p])) := by
        rw [show (p ^ k : ℤ_[p]) = ((p ^ k : ℕ) : ℤ_[p]) by simp,
          (gkPadicGamma_props hp2).1 (p ^ k), gkGammaNat_eq]
        have hfilt_eq : (Ico 1 (p ^ k)).filter (fun t ↦ ¬p ∣ t) =
            (range (p ^ k)).filter (fun t ↦ ¬p ∣ t) := by
          ext t; simp only [mem_filter, mem_Ico, mem_range]
          exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩,
            fun ⟨h1, h2⟩ ↦
              ⟨⟨Nat.pos_of_ne_zero (fun h0 ↦ h2 (h0 ▸ dvd_zero p)), h1⟩, h2⟩⟩
        have hfilt1 : ∀ j ∈ (range (p ^ k)).filter (fun t ↦ ¬p ∣ t),
            ‖(j : ℤ_[p])‖ = 1 :=
          fun j hj ↦ PadicInt.norm_natCast_eq_one_iff.mpr
            (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hj).2)
        rw [hfilt_eq, (klPadicLog_mul_and_continuous hp2).1 (by rw [norm_pow]; simp)
          (by rw [norm_prod]; exact Finset.prod_eq_one hfilt1),
          (hp.odd_of_ne_two hp2).pow.neg_one_pow, (gkPadicLog_prod_units hp2).1, zero_add,
          (gkPadicLog_prod_units hp2).2 _ hfilt1]
      rw [hlog_eq, norm_algebraMap', klPadicLog_eq,
        ite_eq_left ((gkPadicGamma_props hp2).2.1 _)]
      have hgp_le : ‖gkPadicGamma p (p ^ k : ℤ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ ^ k := by
        have h1 := (gkPadicGamma_props hp2).2.2.1 ((p ^ k : ℕ) : ℤ_[p]) 0
        rw [gkPadicGamma_zero hp2, sub_zero, Nat.cast_pow, norm_pow, PadicInt.norm_p] at h1
        simpa using h1
      have hgp_p : ‖gkPadicGamma p (p ^ k : ℤ_[p]) - 1‖ ≤ (p : ℝ)⁻¹ :=
        hgp_le.trans (pow_le_of_le_one (inv_nonneg.mpr hp0.le)
          (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)) (by omega))
      have hdiam : klDiamond p hp2 (gkPadicGamma p (p ^ k : ℤ_[p])) =
          gkPadicGamma p (p ^ k : ℤ_[p]) :=
        (klDiamond_props hp2).2.2.2.1
          (hgp_p.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)))
      rw [hdiam, (klPadicLogUnit_props hp2).1 hgp_p]; exact hgp_le
    have hlogd_le : ‖algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p]))‖ ≤ 1 := by
      rw [norm_algebraMap', klPadicLog_eq, ite_eq_left hd1,
        (klPadicLogUnit_props hp2).1 ((klDiamond_props hp2).2.1 hd1)]
      exact ((klDiamond_props hp2).2.1 hd1).trans
        (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le))
    have hp_le_p2 : (p : ℝ) ≤ (p : ℝ) ^ (2 : ℤ) := by
      rw [show (p : ℝ) ^ (2 : ℤ) = (p : ℝ) * (p : ℝ) by norm_cast; rw [sq]]
      exact le_mul_of_one_le_left hp0.le (by exact_mod_cast hp.one_le)
    have hb1 : ‖algebraMap ℚ_[p] K (∑ t ∈ (range (p ^ k)).filter (fun t ↦ ¬p ∣ t),
        klPadicLog p hp2 (t : ℤ_[p]))‖ ≤ (p : ℝ) ^ (2 : ℤ) * (p : ℝ)⁻¹ ^ k :=
      hlog_sum_bd.trans (le_mul_of_one_le_left (by positivity)
        (one_le_zpow₀ (by exact_mod_cast hp.one_le) (by norm_num)))
    have hb2 : ‖(((range (p ^ k)).filter (fun t ↦ ¬p ∣ t)).card : K) *
        algebraMap ℚ_[p] K (klPadicLog p hp2 (d : ℤ_[p]))‖ ≤
        (p : ℝ) ^ (2 : ℤ) * (p : ℝ)⁻¹ ^ k := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hlogd_le).trans
        (hcard_norm.trans (mul_le_mul_of_nonneg_right hp_le_p2 (by positivity)))
    have hb3 : ‖(((range (p ^ k)).filter (fun t ↦ ¬p ∣ t)).card : K) * (1 : K)‖ ≤
        (p : ℝ) ^ (2 : ℤ) * (p : ℝ)⁻¹ ^ k := by
      rw [mul_one]
      exact hcard_norm.trans (mul_le_mul_of_nonneg_right hp_le_p2 (by positivity))
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb1 hb2)) hb3)
  set rem_t : K :=
    ((∑ t ∈ (range (p ^ k)).filter (fun t ↦ ¬p ∣ t),
        let b := if t < xa k a then d * t + (d - qa) * p ^ k else d * t - qa * p ^ k
        (b : K) * algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p]))) / (M : K) -
      ∑ t ∈ (range (p ^ k)).filter (fun t ↦ ¬p ∣ t),
        if t < xa k a then
          algebraMap ℚ_[p] K
            (klPadicLog p hp2 (t : ℤ_[p]) + klPadicLog p hp2 (d : ℤ_[p]) + 1)
        else 0) -
    (∑ t ∈ (range (p ^ k)).filter (fun t ↦ ¬p ∣ t),
      ((d * t : ℕ) : K) * algebraMap ℚ_[p] K
        (klPadicLog p hp2 (d : ℤ_[p]) + klPadicLog p hp2 (t : ℤ_[p]))) / (M : K)
  have hrem_split : rem_t =
      (∑ t ∈ (range (p ^ k)).filter (fun t ↦ ¬p ∣ t),
        let b := if t < xa k a then d * t + (d - qa) * p ^ k else d * t - qa * p ^ k
        ((b : K) * algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p])) -
          ((d * t : ℕ) : K) * algebraMap ℚ_[p] K
            (klPadicLog p hp2 (d : ℤ_[p]) + klPadicLog p hp2 (t : ℤ_[p]))) / (M : K) -
        ((ct t : K) / (d : K)) * algebraMap ℚ_[p] K
          (klPadicLog p hp2 (t : ℤ_[p]) + klPadicLog p hp2 (d : ℤ_[p]) + 1)) +
      (-(qa : K) / (d : K)) * ∑ t ∈ (range (p ^ k)).filter (fun t ↦ ¬p ∣ t),
        algebraMap ℚ_[p] K
          (klPadicLog p hp2 (t : ℤ_[p]) + klPadicLog p hp2 (d : ℤ_[p]) + 1) := by
    dsimp only [rem_t]; rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [ct]; split_ifs
    · have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      push_cast; field_simp [hd_ne, hM_ne]; ring
    · push_cast; ring
  change ‖rem_t‖ ≤ _
  rw [hrem_split]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hqa_sum_bd)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t ht ↦ ?_
  have hpt : ¬p ∣ t := (mem_filter.mp ht).2
  have ht1 : ‖(t : ℤ_[p])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hpt)
  have hdt1 : ‖((d * t : ℕ) : ℤ_[p])‖ = 1 := by
    rw [Nat.cast_mul, norm_mul, hd1, ht1, mul_one]
  set b := if t < xa k a then d * t + (d - qa) * p ^ k else d * t - qa * p ^ k
  have hb_int :
      (b : ℤ_[p]) = ((d * t : ℕ) : ℤ_[p]) + (ct t : ℤ_[p]) * (p : ℤ_[p]) ^ k := by
    dsimp only [b, ct]; split_ifs with hlt
    · simp [Nat.cast_sub hqa_le_d.le]
    · have hsub : qa * p ^ k ≤ d * t := by
        have hxa_lt_t : xa k a ≤ t := Nat.le_of_not_lt hlt
        have hqa_le : qa * p ^ k ≤ d * xa k a := by
          dsimp only [qa]
          have := Nat.div_mul_le_self (d * xa k a - a) (p ^ k); omega
        nlinarith [hxa_lt_t, hqa_le]
      rw [Nat.cast_sub hsub]; push_cast; ring
  have hb_K : (b : K) = ((d * t : ℕ) : K) + (ct t : K) * (p : K) ^ k := by
    have := congrArg (fun z : ℤ_[p] ↦ algebraMap ℚ_[p] K (z : ℚ_[p])) hb_int
    simpa using this
  set u : ℤ_[p] := (ct t : ℤ_[p]) * (p : ℤ_[p]) ^ k *
    ((PadicInt.isUnit_iff.mpr hdt1).unit⁻¹ : ℤ_[p]ˣ)
  have hu_norm : ‖u‖ ≤ (p : ℝ)⁻¹ ^ k := by
    dsimp only [u]; rw [norm_mul, norm_mul, norm_pow, PadicInt.norm_p,
      PadicInt.isUnit_iff.mp (Units.isUnit _), mul_one]
    exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)
  have hu_p : ‖u‖ ≤ (p : ℝ)⁻¹ := hu_norm.trans (pow_le_of_le_one (inv_nonneg.mpr hp0.le)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)) (by omega))
  have hb_fac : (b : ℤ_[p]) = ((d * t : ℕ) : ℤ_[p]) * (1 + u) := by
    rw [hb_int, mul_add, mul_one]; congr 1
    dsimp only [u]
    set v : ℤ_[p]ˣ := (PadicInt.isUnit_iff.mpr hdt1).unit
    have hv : (v : ℤ_[p]) = ((d * t : ℕ) : ℤ_[p]) := rfl
    rw [← hv,
      show (v : ℤ_[p]) *
          ((ct t : ℤ_[p]) * (p : ℤ_[p]) ^ k * ((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) =
        (ct t : ℤ_[p]) * (p : ℤ_[p]) ^ k *
          ((v : ℤ_[p]) * ((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) by ring,
      show (v : ℤ_[p]) * ((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 by
        rw [← Units.val_mul]; simp, mul_one]
  have h1u_norm : ‖(1 : ℤ_[p]) + u‖ = 1 := by
    have hlt : ‖u‖ < 1 := hu_p.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hlt.ne'),
      norm_one, max_eq_left hlt.le]
  have hlog_b : klPadicLog p hp2 (b : ℤ_[p]) =
      klPadicLog p hp2 (d : ℤ_[p]) + klPadicLog p hp2 (t : ℤ_[p]) +
        klPadicLogUnit p (1 + u) := by
    rw [hb_fac, (klPadicLog_mul_and_continuous hp2).1 hdt1 h1u_norm,
      Nat.cast_mul, (klPadicLog_mul_and_continuous hp2).1 hd1 ht1]
    congr 1
    rw [klPadicLog_eq, ite_eq_left h1u_norm]
    congr 1
    exact (klDiamond_props hp2).2.2.2.1 (by
      simpa using hu_p.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)))
  have hu_K : algebraMap ℚ_[p] K (u : ℚ_[p]) =
      (ct t : K) * (p : K) ^ k / ((d * t : ℕ) : K) := by
    have h1 : ((d * t : ℕ) : ℤ_[p]) * u = (ct t : ℤ_[p]) * (p : ℤ_[p]) ^ k := by
      have := hb_fac; rw [hb_int, mul_add, mul_one] at this; linear_combination -this
    have h2 := congrArg (fun z : ℤ_[p] ↦ algebraMap ℚ_[p] K (z : ℚ_[p])) h1
    simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_intCast,
      PadicInt.coe_pow, map_mul, map_natCast, map_intCast, map_pow] at h2
    have hdt_ne : ((d * t : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne d)
      (fun h0 ↦ hpt (h0 ▸ dvd_zero p)))
    exact eq_div_of_mul_eq hdt_ne (by rw [mul_comm]; exact h2)
  have hterm_eq : ((b : K) * algebraMap ℚ_[p] K (klPadicLog p hp2 (b : ℤ_[p])) -
        ((d * t : ℕ) : K) * algebraMap ℚ_[p] K
          (klPadicLog p hp2 (d : ℤ_[p]) + klPadicLog p hp2 (t : ℤ_[p]))) / (M : K) -
      ((ct t : K) / (d : K)) * algebraMap ℚ_[p] K
        (klPadicLog p hp2 (t : ℤ_[p]) + klPadicLog p hp2 (d : ℤ_[p]) + 1) =
      ((b : K) / (M : K)) * algebraMap ℚ_[p] K (klPadicLogUnit p (1 + u) - (u : ℚ_[p])) +
      ((ct t : K) / (d : K)) * algebraMap ℚ_[p] K (u : ℚ_[p]) := by
    have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hpk_ne : (p : K) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hdt_ne : ((d * t : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne d)
      (fun h0 ↦ hpt (h0 ▸ dvd_zero p)))
    rw [hlog_b, map_add, map_add, map_sub, map_add, map_add, map_one, hb_K, hu_K,
      show (M : K) = (d : K) * (p : K) ^ k by simp [M]]
    field_simp [hd_ne, hpk_ne, hdt_ne]; ring
  rw [hterm_eq]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, norm_div, hM_norm, norm_algebraMap']
    have hb_le : ‖(b : K)‖ ≤ 1 := by
      rw [show (b : K) = algebraMap ℚ_[p] K ((b : ℤ_[p]) : ℚ_[p]) by simp, fg_norm_padicInt]
      exact PadicInt.norm_le_one _
    calc ‖(b : K)‖ / (p : ℝ)⁻¹ ^ k * ‖klPadicLogUnit p (1 + u) - (u : ℚ_[p])‖
        ≤ (1 / (p : ℝ)⁻¹ ^ k) * ‖u‖ ^ 2 :=
          mul_le_mul (div_le_div_of_nonneg_right hb_le (by positivity))
            (gkPadicLog_approx hp2 hu_p) (norm_nonneg _) (by positivity)
      _ ≤ (p : ℝ) ^ k * ((p : ℝ)⁻¹ ^ k) ^ 2 := by
          rw [show 1 / (p : ℝ)⁻¹ ^ k = (p : ℝ) ^ k by rw [one_div, ← inv_pow, inv_inv]]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_norm 2)
            (by positivity)
      _ = (p : ℝ)⁻¹ ^ k := by
          rw [sq, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero),
            one_pow, one_mul]
      _ ≤ (p : ℝ) ^ (2 : ℤ) * (p : ℝ)⁻¹ ^ k :=
          le_mul_of_one_le_left (by positivity)
            (one_le_zpow₀ (by exact_mod_cast hp.one_le) (by norm_num))
  · rw [norm_mul, norm_div, fg_norm_padicInt, hd1_K, div_one]
    have hct_le : ‖(ct t : K)‖ ≤ 1 := by
      rw [show (ct t : K) = algebraMap ℚ_[p] K ((ct t : ℤ_[p]) : ℚ_[p]) by simp,
        fg_norm_padicInt]; exact PadicInt.norm_le_one _
    exact (mul_le_of_le_one_left (norm_nonneg _) hct_le).trans (hu_norm.trans
      (le_mul_of_one_le_left (by positivity)
        (one_le_zpow₀ (by exact_mod_cast hp.one_le) (by norm_num))))

end FerreroGreenbergHelpers

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
