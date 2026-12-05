module

public import PaperLib.NumberTheory.LFunctions.DirichletBounds
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import PaperLib.NumberTheory.ClassFieldHecke.BrauerSiegel
import PaperLib.NumberTheory.ClassFieldHecke.SiegelQuadratic
import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.LFunctions.DirichletBlaschke
import PaperLib.NumberTheory.LFunctions.DirichletLogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv

/-!
# Classical Landau–Page Zero-Free Region and Siegel's Theorem

This module establishes the classical Landau–Page zero-free region for Dirichlet $L$-functions
modulo $q \ge 3$ (allowing at most one simple real exceptional zero across all characters modulo
$q$), together with Siegel's ineffective lower bound for real zeros of real nonprincipal Dirichlet
characters and its resulting upper bounds on the Landau–Siegel parameter $\eta$.

## Main declarations

* `DirichletCharacter.modProductLFunction`, `DirichletCharacter.modProductLFunction_def`:
  the product $Z_q(s) = \prod_{\chi \bmod q} L(s, \chi)$ over all Dirichlet characters modulo $q$.
* `DirichletCharacter.exists_landauPage_zero_free`: the classical Landau–Page zero-free region
  `1 - c / Real.log ((q : ℝ) * max 1 |s.im|) ≤ s.re` for all `q ≥ 3`:
  - every principal, complex (`χ ^ 2 ≠ 1`), or off-real (`s.im ≠ 0`) zero is excluded;
  - across all characters `χ` modulo `q`, there is at most one pair `(χ, ρ)` in the region with
    `χ.LFunction ρ = 0`, and any such zero satisfies `ρ.im = 0`,
    `ρ.re ∈ Set.Ico (1 - c / Real.log q) 1`, `χ ≠ 1`, `χ ^ 2 = 1`, and `dirichletZeroOrder χ ρ = 1`.
* `DirichletCharacter.exists_landauPage_modProductLFunction`: the corresponding statement for the
  modulus product `modProductLFunction q`, showing at most one zero in the region, real and simple
  (`analyticOrderNatAt (modProductLFunction q) ρ = 1`), coming from a unique real nonprincipal
  character `χ₁`.
* `DirichletCharacter.exists_siegel_zero_free`: Siegel's ineffective theorem: for every `ε > 0`,
  there exists `c > 0` such that `χ.LFunction (σ : ℂ) ≠ 0` whenever `χ` is real nonprincipal modulo
  `q` and `1 - c * (q : ℝ) ^ (-ε) < σ`.
* `DirichletCharacter.exists_siegel_eta_le`,
  `DirichletCharacter.exists_siegel_eta_le_mul_level`,
  `DirichletCharacter.exists_siegel_eta_le_mul_sqrt`: Siegel's upper bounds `η ≤ C * q ^ ε`,
  `η ≤ C * q`, and `η ≤ C * Real.sqrt q` for a real zero `1 - 1 / (η * Real.log q)` of a real
  nonprincipal character modulo `q ≥ 3`.
* `DirichletCharacter.exists_real_primitive_nonprincipal_mod_three`: concrete `q = 3` non-vacuity
  witness of a real primitive nonprincipal character.

*
  (`\label{subsec:lf-landau-siegel}`; E. Landau, *Gött. Nachr.* 1918, 285–295; C. L. Siegel,
  *Acta Arith.* 1, 1935, 83–86; D. Koukoulopoulos, *The Distribution of Prime Numbers*, AMS, 2019,
  Chapter 12):
  - `\label{def:lf-landau-siegel-mod-product}`: `DirichletCharacter.modProductLFunction`,
    `DirichletCharacter.modProductLFunction_def`.
  - `\label{thm:lf-landau-siegel-zero-free}`: `DirichletCharacter.exists_landauPage_zero_free`,
    `DirichletCharacter.exists_landauPage_modProductLFunction`.
  - `\label{thm:lf-landau-siegel-theorem}`: `DirichletCharacter.exists_siegel_zero_free`,
    `DirichletCharacter.exists_siegel_eta_le`, `DirichletCharacter.exists_siegel_eta_le_mul_level`,
    `DirichletCharacter.exists_siegel_eta_le_mul_sqrt`,
    `DirichletCharacter.exists_real_primitive_nonprincipal_mod_three`.
-/

@[expose] public section

open Complex Real Filter Set Finset Metric
open scoped Topology ComplexConjugate ArithmeticFunction.vonMangoldt

namespace DirichletCharacter

/-! ### Section 1: Modulus product $Z_q(s)$ -/

/-- The product $Z_q(s) = \prod_{\chi \bmod q} L(s, \chi)$ over all complex Dirichlet characters
modulo `q`. -/
noncomputable def modProductLFunction (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  ∏ χ : DirichletCharacter ℂ q, χ.LFunction s

/-- Definitional expansion of `modProductLFunction`. -/
theorem modProductLFunction_def (q : ℕ) [NeZero q] (s : ℂ) :
    modProductLFunction q s = ∏ χ : DirichletCharacter ℂ q, χ.LFunction s :=
  rfl

/-! ### Section 2: Level reduction, Euler-series positivity, and local partial-fraction bounds -/
private lemma ne_one_primitiveCharacter {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hne : χ ≠ 1) : χ.primitiveCharacter ≠ 1 := fun h1 ↦ hne <| by
  rw [← changeLevel_primitiveCharacter (χ := χ), h1, changeLevel_one]

private lemma sq_primitiveCharacter_eq_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hsq : χ ^ 2 = 1) : χ.primitiveCharacter ^ 2 = 1 := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  apply changeLevel_injective χ.conductor_dvd_level
  rw [map_pow, changeLevel_primitiveCharacter, hsq, map_one]

private lemma dirichletZeroOrder_eq_primitiveCharacter {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} [NeZero χ.conductor] (hne : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    dirichletZeroOrder χ s = dirichletZeroOrder χ.primitiveCharacter s := by
  have hprim_ne : χ.primitiveCharacter ≠ 1 := ne_one_primitiveCharacter hne
  set E : ℂ → ℂ := fun z ↦ ∏ p ∈ q.primeFactors,
    (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-z))
  have hL_eq : χ.LFunction = fun z ↦ χ.primitiveCharacter.LFunction z * E z := by
    ext z
    have h := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (s := z)
      (Or.inl hprim_ne)
    rwa [changeLevel_primitiveCharacter] at h
  have hE_an : AnalyticAt ℂ E s := by
    have hdiff : Differentiable ℂ E := Differentiable.fun_finsetProd fun p hp ↦ by
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      exact (differentiable_const _).sub
        ((differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl hp0)))
    exact hdiff.analyticAt s
  have hE_ne : E s ≠ 0 := prod_one_sub_mul_prime_cpow_ne_zero (N := q) χ.primitiveCharacter hs
  have hE_ord : analyticOrderNatAt E s = 0 := by
    rw [analyticOrderNatAt, hE_an.analyticOrderAt_eq_zero.mpr hE_ne]; rfl
  rw [dirichletZeroOrder_def, dirichletZeroOrder_def, hL_eq]
  change analyticOrderNatAt (χ.primitiveCharacter.LFunction * E) s = _
  rw [analyticOrderNatAt_mul (analyticAt_LFunction_of_ne_one hprim_ne s) hE_an
    (analyticOrderAt_LFunction_ne_top hprim_ne s)
    (by rw [hE_an.analyticOrderAt_eq_zero.mpr hE_ne]; simp), hE_ord, add_zero]

private lemma LFunction_eq_zero_iff_primitiveCharacter {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} [NeZero χ.conductor] (hne : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = 0 ↔ χ.primitiveCharacter.LFunction s = 0 := by
  have hprim_ne : χ.primitiveCharacter ≠ 1 := ne_one_primitiveCharacter hne
  have h := LFunction_changeLevel_eq_zero_iff χ.primitiveCharacter χ.conductor_dvd_level hs
    (Or.inl hprim_ne)
  rwa [changeLevel_primitiveCharacter] at h

private lemma re_natCast_div_sub (m : ℕ) (s ρ : ℂ) :
    ((m : ℂ) / (s - ρ)).re = (m : ℝ) * ((s.re - ρ.re) / ‖s - ρ‖ ^ 2) := by
  rw [div_eq_mul_inv, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.inv_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.normSq_eq_norm_sq, sub_re, div_eq_mul_inv]

private lemma re_term_twist_vonMangoldt_ofReal {q : ℕ} (ψ : DirichletCharacter ℂ q)
    (σ : ℝ) (n : ℕ) :
    (LSeries.term (fun k : ℕ ↦ ψ k * (Λ k : ℂ)) (σ : ℂ) n).re =
      if n = 0 then (0 : ℝ) else (Λ n : ℝ) * (n : ℝ) ^ (-σ) * (ψ n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [hn, ↓reduceIte]
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
      ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hn_pos.le]
    have hrew : ψ n * (Λ n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) =
        (((Λ n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) * ψ n := by push_cast; ring
    rw [hrew, Complex.re_ofReal_mul]

private lemma neg_re_logDeriv_LFunction_ofReal_eq_tsum {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) :
    -(logDeriv ψ.LFunction (σ : ℂ)).re =
      (∑' n : ℕ, if n = 0 then (0 : ℝ) else (Λ n : ℝ) * (n : ℝ) ^ (-σ) * (ψ n).re) ∧
    Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (Λ n : ℝ) * (n : ℝ) ^ (-σ) * (ψ n).re) := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hsumm : Summable (LSeries.term (fun k : ℕ ↦ ψ k * (Λ k : ℂ)) (σ : ℂ)) :=
    LSeriesSummable_twist_vonMangoldt ψ hs
  have hre_summ : Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else (Λ n : ℝ) * (n : ℝ) ^ (-σ) * (ψ n).re) :=
    (Complex.reCLM.summable hsumm).congr (re_term_twist_vonMangoldt_ofReal ψ σ)
  refine ⟨?_, hre_summ⟩
  have hlog := ψ.logDeriv_LFunction_eq_neg_LSeries hs
  have heq : -(logDeriv ψ.LFunction (σ : ℂ)) =
      LSeries (fun k : ℕ ↦ ψ k * (Λ k : ℂ)) (σ : ℂ) := by rw [hlog, neg_neg]; rfl
  rw [show -(logDeriv ψ.LFunction (σ : ℂ)).re = (-(logDeriv ψ.LFunction (σ : ℂ))).re by simp,
    heq, LSeries, Complex.re_tsum hsumm]
  exact tsum_congr (re_term_twist_vonMangoldt_ofReal ψ σ)

private lemma neg_re_logDeriv_zeta_ofReal_eq_tsum {σ : ℝ} (hσ : 1 < σ) :
    -(logDeriv riemannZeta (σ : ℂ)).re =
      (∑' n : ℕ, if n = 0 then (0 : ℝ) else (Λ n : ℝ) * (n : ℝ) ^ (-σ)) ∧
    Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (Λ n : ℝ) * (n : ℝ) ^ (-σ)) := by
  have h := neg_re_logDeriv_LFunction_ofReal_eq_tsum (1 : DirichletCharacter ℂ 1) hσ
  rw [LFunction_modOne_eq] at h
  simpa using h

private lemma neg_re_logDeriv_zeta_add_LFunction_nonneg {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ -(logDeriv riemannZeta (σ : ℂ)).re + -(logDeriv χ.LFunction (σ : ℂ)).re := by
  obtain ⟨hζ, hsζ⟩ := neg_re_logDeriv_zeta_ofReal_eq_tsum hσ
  obtain ⟨hχ, hsχ⟩ := neg_re_logDeriv_LFunction_ofReal_eq_tsum χ hσ
  rw [hζ, hχ, ← hsζ.tsum_add hsχ]
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte]
    have hcoeff : 0 ≤ (Λ n : ℝ) * (n : ℝ) ^ (-σ) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hre_ge : -1 ≤ (χ n).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans (χ.norm_le_one _))).1
    rw [show (Λ n : ℝ) * (n : ℝ) ^ (-σ) + (Λ n : ℝ) * (n : ℝ) ^ (-σ) * (χ n).re =
        (Λ n : ℝ) * (n : ℝ) ^ (-σ) * (1 + (χ n).re) by ring]
    exact mul_nonneg hcoeff (by linarith)

private lemma four_char_logDeriv_nonneg {q : ℕ} [NeZero q]
    (χ₁ χ₂ : DirichletCharacter ℂ q) (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ -(logDeriv riemannZeta (σ : ℂ)).re + -(logDeriv χ₁.LFunction (σ : ℂ)).re +
      -(logDeriv χ₂.LFunction (σ : ℂ)).re + -(logDeriv (χ₁ * χ₂).LFunction (σ : ℂ)).re := by
  obtain ⟨hζ, hsζ⟩ := neg_re_logDeriv_zeta_ofReal_eq_tsum hσ
  obtain ⟨hL₁, hs₁⟩ := neg_re_logDeriv_LFunction_ofReal_eq_tsum χ₁ hσ
  obtain ⟨hL₂, hs₂⟩ := neg_re_logDeriv_LFunction_ofReal_eq_tsum χ₂ hσ
  obtain ⟨hL₁₂, hs₁₂⟩ := neg_re_logDeriv_LFunction_ofReal_eq_tsum (χ₁ * χ₂) hσ
  rw [hζ, hL₁, hL₂, hL₁₂, ← hsζ.tsum_add hs₁, ← (hsζ.add hs₁).tsum_add hs₂,
    ← ((hsζ.add hs₁).add hs₂).tsum_add hs₁₂]
  have hq₁ : χ₁.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr h₁
  have hq₂ : χ₂.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr h₂
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, ↓reduceIte]
    have hcoeff : 0 ≤ (Λ n : ℝ) * (n : ℝ) ^ (-σ) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hmul_re : ((χ₁ * χ₂) n).re = (χ₁ n).re * (χ₂ n).re := by
      rw [MulChar.mul_apply, Complex.mul_re, im_apply_eq_zero_of_isQuadratic hq₁,
        im_apply_eq_zero_of_isQuadratic hq₂]; ring
    have h1 : -1 ≤ (χ₁ n).re := (abs_le.mp ((Complex.abs_re_le_norm _).trans (χ₁.norm_le_one _))).1
    have h2 : -1 ≤ (χ₂ n).re := (abs_le.mp ((Complex.abs_re_le_norm _).trans (χ₂.norm_le_one _))).1
    rw [show (Λ n : ℝ) * (n : ℝ) ^ (-σ) + (Λ n : ℝ) * (n : ℝ) ^ (-σ) * (χ₁ n).re +
        (Λ n : ℝ) * (n : ℝ) ^ (-σ) * (χ₂ n).re + (Λ n : ℝ) * (n : ℝ) ^ (-σ) * ((χ₁ * χ₂) n).re =
        (Λ n : ℝ) * (n : ℝ) ^ (-σ) * ((1 + (χ₁ n).re) * (1 + (χ₂ n).re)) by rw [hmul_re]; ring]
    exact mul_nonneg hcoeff (mul_nonneg (by linarith) (by linarith))

private lemma neg_re_logDeriv_changeLevel_le {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (ψ : DirichletCharacter ℂ M) {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv (changeLevel hMN ψ).LFunction s).re ≤
      -(logDeriv ψ.LFunction s).re + 2 * Real.log N := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  set E : ℂ → ℂ := fun z ↦ ∏ p ∈ N.primeFactors, (1 - ψ p * (p : ℂ) ^ (-z))
  have heq : (changeLevel hMN ψ).LFunction =ᶠ[𝓝 s] fun z ↦ ψ.LFunction z * E z := by
    filter_upwards [(isOpen_compl_singleton (x := (1 : ℂ))).mem_nhds hs1] with z hz
    exact LFunction_changeLevel hMN ψ (Or.inr hz)
  have hfac_deriv : ∀ p ∈ N.primeFactors,
      HasDerivAt (fun z : ℂ ↦ 1 - ψ p * (p : ℂ) ^ (-z))
        (ψ p * ((p : ℂ) ^ (-s) * Complex.log (p : ℂ))) s := fun p hp ↦ by
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have h1 : HasDerivAt (fun z : ℂ ↦ (p : ℂ) ^ (-z))
        ((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1)) s :=
      (hasDerivAt_id s).neg.const_cpow (Or.inl hp0)
    have h2 : HasDerivAt (fun z : ℂ ↦ 1 - ψ p * (p : ℂ) ^ (-z))
        (-(ψ p * ((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1)))) s :=
      (h1.const_mul (ψ p)).const_sub 1
    exact h2.congr_deriv (by ring)
  have hfac_norm : ∀ p ∈ N.primeFactors,
      ‖ψ p * (p : ℂ) ^ (-s)‖ ≤ 1 / (p : ℝ) ∧ 1 - 1 / (p : ℝ) ≤ ‖1 - ψ p * (p : ℂ) ^ (-s)‖ := by
    intro p hp
    have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp_pos : (0 : ℝ) < p := by linarith
    have hpow : ‖ψ p * (p : ℂ) ^ (-s)‖ ≤ 1 / (p : ℝ) := by
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re,
        Real.rpow_neg hp_pos.le, one_div]
      calc ‖ψ p‖ * ((p : ℝ) ^ s.re)⁻¹ ≤ 1 * ((p : ℝ) ^ s.re)⁻¹ :=
            mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (by positivity)
        _ = ((p : ℝ) ^ s.re)⁻¹ := one_mul _
        _ ≤ (p : ℝ)⁻¹ := inv_anti₀ hp_pos (by
            calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (p : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hp_gt1.le hs.le)
    exact ⟨hpow, by linarith [norm_sub_norm_le (1 : ℂ) (ψ p * (p : ℂ) ^ (-s)), norm_one (α := ℂ)]⟩
  have hfac_ne : ∀ p ∈ N.primeFactors, (1 : ℂ) - ψ p * (p : ℂ) ^ (-s) ≠ 0 := fun p hp h0 ↦ by
    have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have h1 := (hfac_norm p hp).2
    rw [h0, norm_zero] at h1
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp_gt1
    linarith
  have hld_E : logDeriv E s =
      ∑ p ∈ N.primeFactors,
        ψ p * ((p : ℂ) ^ (-s) * Complex.log (p : ℂ)) / (1 - ψ p * (p : ℂ) ^ (-s)) := by
    have hprod_ld : ∀ (S : Finset ℕ), (∀ p ∈ S, p ∈ N.primeFactors) →
        logDeriv (fun z : ℂ ↦ ∏ p ∈ S, (1 - ψ p * (p : ℂ) ^ (-z))) s =
          ∑ p ∈ S, ψ p * ((p : ℂ) ^ (-s) * Complex.log (p : ℂ)) /
            (1 - ψ p * (p : ℂ) ^ (-s)) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => intro _; simp [logDeriv_apply]
      | cons a t hat ih =>
        intro hsub
        have ha := hsub a (mem_cons_self a t)
        have ht : ∀ p ∈ t, p ∈ N.primeFactors := fun p hp ↦ hsub p (mem_cons_of_mem hp)
        have hfn : (fun z : ℂ ↦ ∏ p ∈ cons a t hat, (1 - ψ p * (p : ℂ) ^ (-z))) =
            (fun z : ℂ ↦ 1 - ψ a * (a : ℂ) ^ (-z)) *
              (fun z : ℂ ↦ ∏ p ∈ t, (1 - ψ p * (p : ℂ) ^ (-z))) := by
          ext z; simp only [prod_cons, Pi.mul_apply]
        rw [hfn, logDeriv_mul s (hfac_ne a ha) (prod_ne_zero_iff.mpr fun p hp ↦ hfac_ne p (ht p hp))
          (hfac_deriv a ha).differentiableAt
          (DifferentiableAt.fun_finsetProd fun p hp ↦ (hfac_deriv p (ht p hp)).differentiableAt),
          ih ht, sum_cons, logDeriv_apply, (hfac_deriv a ha).deriv]
    exact hprod_ld N.primeFactors (fun _ h ↦ h)
  have hnorm_E : ‖logDeriv E s‖ ≤ 2 * Real.log N := by
    rw [hld_E]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ N.primeFactors,
            ‖ψ p * ((p : ℂ) ^ (-s) * Complex.log (p : ℂ)) / (1 - ψ p * (p : ℂ) ^ (-s))‖
        ≤ ∑ p ∈ N.primeFactors, 2 * Real.log p := sum_le_sum fun p hp ↦ by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have hp_pos : (0 : ℝ) < p := by linarith
          have hlogp_nn : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
          obtain ⟨hpow, hden⟩ := hfac_norm p hp
          have hden_pos : 0 < 1 - 1 / (p : ℝ) := by
            have : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith); linarith
          rw [norm_div, norm_mul, norm_mul, ← Complex.ofReal_natCast,
            ← Complex.ofReal_log hp_pos.le, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hlogp_nn]
          have hnum : ‖ψ p‖ * (‖((p : ℝ) : ℂ) ^ (-s)‖ * Real.log p) ≤ (1 / (p : ℝ)) * Real.log p :=
            (show ‖ψ p‖ * (‖((p : ℝ) : ℂ) ^ (-s)‖ * Real.log p) =
              ‖ψ p * (p : ℂ) ^ (-s)‖ * Real.log p by rw [norm_mul]; simp; ring).trans_le
              (mul_le_mul_of_nonneg_right hpow hlogp_nn)
          calc ‖ψ p‖ * (‖((p : ℝ) : ℂ) ^ (-s)‖ * Real.log p) / ‖1 - ψ p * (p : ℂ) ^ (-s)‖
              ≤ (1 / (p : ℝ)) * Real.log p / (1 - 1 / (p : ℝ)) :=
                div_le_div₀ (by positivity) hnum hden_pos hden
            _ = Real.log p / ((p : ℝ) - 1) := by
                field_simp [hp_pos.ne', (show (p : ℝ) - 1 ≠ 0 by linarith)]
            _ ≤ Real.log p / 1 := div_le_div_of_nonneg_left hlogp_nn zero_lt_one (by linarith)
            _ ≤ 2 * Real.log p := by linarith
      _ = 2 * ∑ p ∈ N.primeFactors, Real.log p := by rw [← mul_sum]
      _ ≤ 2 * Real.log N := by
          gcongr
          rw [← Real.log_prod (fun p hp ↦ by
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
          refine Real.log_le_log (prod_pos fun p hp ↦
            Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos) ?_
          rw [← Nat.cast_prod]
          exact_mod_cast Nat.le_of_dvd (NeZero.pos N) (Nat.prod_primeFactors_dvd N)
  have hld_eq : logDeriv (changeLevel hMN ψ).LFunction s =
      logDeriv ψ.LFunction s + logDeriv E s := by
    rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← logDeriv_apply]
    change logDeriv (ψ.LFunction * E) s = _
    exact logDeriv_mul s (ψ.LFunction_ne_zero_of_one_le_re (Or.inr hs1) hs.le)
      (prod_one_sub_mul_prime_cpow_ne_zero (N := N) ψ (by linarith))
      (differentiableAt_LFunction ψ s (Or.inl hs1))
      (DifferentiableAt.fun_finsetProd fun p hp ↦ (hfac_deriv p hp).differentiableAt)
  have hre_E : -(logDeriv E s).re ≤ 2 * Real.log N :=
    ((neg_re _).symm.trans_le (Complex.re_le_norm _)).trans (by rw [norm_neg]; exact hnorm_E)
  rw [hld_eq, add_re]; linarith

/-- Uniform one-sided Landau logarithmic-derivative upper bound for every nonprincipal character
`χ` modulo `q ≥ 3` on `1 < σ ≤ 2`. -/
private lemma exists_neg_re_logDeriv_LFunction_add_sum_le :
    ∃ C_L : ℝ, 1 ≤ C_L ∧ ∀ {q : ℕ} [NeZero q], 3 ≤ q →
      ∀ (χ : DirichletCharacter ℂ q) [NeZero χ.conductor], χ ≠ 1 →
        ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 →
          -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I)).re +
            ∑ ρ ∈ dirichletZerosInClosedBall χ.primitiveCharacter ((3 : ℂ) + (t : ℂ) * I) 5,
              (dirichletZeroOrder χ.primitiveCharacter ρ : ℝ) *
                ((σ - ρ.re) / ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ ^ 2) ≤
            C_L * Real.log ((q : ℝ) * (|t| + 4)) := by
  obtain ⟨C₁, hC₁, hld⟩ := exists_norm_logDeriv_LFunction_sub_sum_closedBall_le
  refine ⟨C₁ + 2, by linarith, fun {q} _ hq χ _ hne σ t hσ1 hσ2 ↦ ?_⟩
  have hprim_ne : χ.primitiveCharacter ≠ 1 := ne_one_primitiveCharacter hne
  have hcond_le : χ.conductor ≤ q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hcond3 : 3 ≤ χ.conductor := three_le_level_of_ne_one_dirichlet_bounds hprim_ne
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  set c : ℂ := (3 : ℂ) + (t : ℂ) * I
  set S : Finset ℂ := dirichletZerosInClosedBall χ.primitiveCharacter c 5
  have hs_mem : s ∈ closedBall c 4 := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : s - c = ((σ - 3 : ℝ) : ℂ) := by apply Complex.ext <;> simp [s, c]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hs_ne : χ.primitiveCharacter.LFunction s ≠ 0 :=
    χ.primitiveCharacter.LFunction_ne_zero_of_one_le_re (Or.inl hprim_ne) (by simp [s]; linarith)
  have hbd := hld χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hprim_ne t s hs_mem hs_ne
  have hre_bd : -(logDeriv χ.primitiveCharacter.LFunction s -
      ∑ ρ ∈ S, (dirichletZeroOrder χ.primitiveCharacter ρ : ℂ) / (s - ρ)).re ≤
      C₁ * Real.log ((χ.conductor : ℝ) * (|t| + 4)) :=
    (neg_re _ ▸ Complex.re_le_norm _).trans (by rw [norm_neg]; exact hbd)
  rw [sub_re, Complex.re_sum] at hre_bd
  have hsum_re : (∑ ρ ∈ S, ((dirichletZeroOrder χ.primitiveCharacter ρ : ℂ) / (s - ρ)).re) =
      ∑ ρ ∈ S, (dirichletZeroOrder χ.primitiveCharacter ρ : ℝ) *
        ((σ - ρ.re) / ‖s - ρ‖ ^ 2) :=
    sum_congr rfl fun ρ _ ↦ by rw [re_natCast_div_sub]; simp [s]
  rw [hsum_re] at hre_bd
  have hlog_mono : Real.log ((χ.conductor : ℝ) * (|t| + 4)) ≤
      Real.log ((q : ℝ) * (|t| + 4)) := by
    refine Real.log_le_log ?_ (by gcongr)
    have : (3 : ℝ) ≤ χ.conductor := by exact_mod_cast hcond3
    positivity
  have hlog_q_le : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) * (|t| + 4)) := by
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    exact Real.log_le_log hqpos (by nlinarith [abs_nonneg t])
  have hchg := neg_re_logDeriv_changeLevel_le χ.conductor_dvd_level χ.primitiveCharacter
    (s := s) (by simpa [s] using hσ1)
  rw [changeLevel_primitiveCharacter] at hchg
  nlinarith

private lemma zero_sum_term_nonneg {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q} (hne : ψ ≠ 1)
    {σ t : ℝ} (hσ : 1 < σ) {ρ : ℂ} (hρ : ψ.LFunction ρ = 0) :
    0 ≤ (dirichletZeroOrder ψ ρ : ℝ) *
      ((σ - ρ.re) / ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ ^ 2) := by
  have hρ_lt1 : ρ.re < 1 := by
    by_contra h; push Not at h
    exact ψ.LFunction_ne_zero_of_one_le_re (Or.inl hne) h hρ
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (sq_nonneg _))

private lemma exists_neg_re_logDeriv_zeta_all_t_le :
    ∃ C_ζ : ℝ, 1 ≤ C_ζ ∧ ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 →
      -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re +
        ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4,
          (RiemannZeta.zetaZeroOrder ρ : ℝ) *
            ((σ - ρ.re) / ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ ^ 2) ≤
        (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + C_ζ * Real.log (|t| + 4) := by
  obtain ⟨C, _, hpf⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le
  refine ⟨max 1 C, le_max_left _ _, fun σ t hσ1 hσ2 ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_mem : s ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) 3 := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : s - ((2 : ℂ) + (t : ℂ) * I) = ((σ - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [s]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hs_ne1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp [s] at this; linarith
  have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [s]; linarith)
  have hbd := hpf t s hs_mem hs_ne1 hζ_ne
  set S : Finset ℂ := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4
  have hre_bd : -(logDeriv riemannZeta s + (s - 1)⁻¹ -
      ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)).re ≤ C * Real.log (|t| + 2) :=
    (neg_re _ ▸ Complex.re_le_norm _).trans (by rw [norm_neg]; exact hbd)
  have hsum_re : (∑ ρ ∈ S, ((RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)).re) =
      ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ) * ((σ - ρ.re) / ‖s - ρ‖ ^ 2) :=
    sum_congr rfl fun ρ _ ↦ by rw [re_natCast_div_sub]; simp [s]
  have hinv_re : ((s - 1)⁻¹).re = (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) := by
    rw [Complex.inv_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_apply, sub_re, sub_im, one_re, one_im,
      div_eq_mul_inv]
    simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, sub_zero]
    ring
  rw [sub_re, add_re, Complex.re_sum, hsum_re, hinv_re] at hre_bd
  have hlog_le : Real.log (|t| + 2) ≤ Real.log (|t| + 4) :=
    Real.log_le_log (by linarith [abs_nonneg t]) (by linarith)
  have hC_le : C * Real.log (|t| + 2) ≤ max 1 C * Real.log (|t| + 4) :=
    mul_le_mul (le_max_right _ _) hlog_le (Real.log_nonneg (by linarith [abs_nonneg t]))
      (by positivity)
  linarith

private lemma zeta_zero_sum_term_nonneg {σ t : ℝ} (hσ : 1 < σ) {ρ : ℂ}
    (hρ : riemannZeta₁ ρ = 0) :
    0 ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) *
      ((σ - ρ.re) / ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ ^ 2) := by
  have hρ_lt1 : ρ.re < 1 := by
    rcases RiemannZeta.re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hρ with h | h
    · linarith
    · linarith [h.2]
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (sq_nonneg _))

private lemma log_mul_two_abs_add_four_le {q : ℕ} (hq : 3 ≤ q) (t : ℝ) :
    Real.log ((q : ℝ) * (|2 * t| + 4)) ≤ 4 * Real.log ((q : ℝ) * max 1 |t|) := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hτ1 : (1 : ℝ) ≤ max 1 |t| := le_max_left _ _
  have hτ_abs : |t| ≤ max 1 |t| := le_max_right _ _
  have h2t : |2 * t| + 4 ≤ 6 * max 1 |t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hqτ3 : (3 : ℝ) ≤ (q : ℝ) * max 1 |t| := by nlinarith
  have h6 : (6 : ℝ) ≤ ((q : ℝ) * max 1 |t|) ^ (3 : ℕ) := by
    calc (6 : ℝ) ≤ (3 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ ((q : ℝ) * max 1 |t|) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hqτ3 3
  have hprod : (q : ℝ) * (|2 * t| + 4) ≤ ((q : ℝ) * max 1 |t|) ^ (4 : ℕ) := by
    calc (q : ℝ) * (|2 * t| + 4) ≤ (q : ℝ) * (6 * max 1 |t|) := by gcongr
      _ = 6 * ((q : ℝ) * max 1 |t|) := by ring
      _ ≤ ((q : ℝ) * max 1 |t|) ^ (3 : ℕ) * ((q : ℝ) * max 1 |t|) := by gcongr
      _ = ((q : ℝ) * max 1 |t|) ^ (4 : ℕ) := by ring
  calc Real.log ((q : ℝ) * (|2 * t| + 4))
      ≤ Real.log (((q : ℝ) * max 1 |t|) ^ (4 : ℕ)) := Real.log_le_log (by positivity) hprod
    _ = 4 * Real.log ((q : ℝ) * max 1 |t|) := by rw [Real.log_pow]; norm_num

private lemma log_mul_abs_add_four_le {q : ℕ} (hq : 3 ≤ q) (t : ℝ) :
    Real.log ((q : ℝ) * (|t| + 4)) ≤ 4 * Real.log ((q : ℝ) * max 1 |t|) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hle : |t| + 4 ≤ |2 * t| + 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg t]
  exact (Real.log_le_log (by positivity) (by gcongr)).trans (log_mul_two_abs_add_four_le hq t)

private lemma log_abs_add_four_le {q : ℕ} (hq : 3 ≤ q) (t : ℝ) :
    Real.log (|t| + 4) ≤ 4 * Real.log ((q : ℝ) * max 1 |t|) := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  exact (Real.log_le_log (by linarith [abs_nonneg t]) (by nlinarith [abs_nonneg t])).trans
    (log_mul_abs_add_four_le hq t)

private lemma log_two_abs_add_four_le {q : ℕ} (hq : 3 ≤ q) (t : ℝ) :
    Real.log (|2 * t| + 4) ≤ 4 * Real.log ((q : ℝ) * max 1 |t|) := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  exact (Real.log_le_log (by linarith [abs_nonneg (2 * t)])
    (by nlinarith [abs_nonneg (2 * t)])).trans (log_mul_two_abs_add_four_le hq t)

private lemma one_le_log_q_mul_max {q : ℕ} (hq : 3 ≤ q) (t : ℝ) :
    (1 : ℝ) ≤ Real.log ((q : ℝ) * max 1 |t|) := by
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hge : Real.exp 1 ≤ (q : ℝ) * max 1 |t| := by
    have h1 : (3 : ℝ) ≤ (q : ℝ) * max 1 |t| := by nlinarith [le_max_left (1 : ℝ) |t|]
    linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log ((q : ℝ) * max 1 |t|) := Real.log_le_log (Real.exp_pos 1) hge

private lemma log_four_le_four_log {q : ℕ} (hq : 3 ≤ q) (t : ℝ) :
    Real.log 4 ≤ 4 * Real.log ((q : ℝ) * max 1 |t|) :=
  (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])).trans (log_abs_add_four_le hq t)

/-! ### Section 3: Classical Landau–Page zero-free region -/
/-- `ρ` with `0 < ρ.re < 1` lies in `closedBall (c₀ + t * I) r` (`c₀ ≥ 2`, `r ≥ c₀ + 1`)
when `|ρ.im - t| ≤ 1`. -/
private lemma mem_closedBall_strip {c₀ r : ℝ} (hc : 2 ≤ c₀) (hr : c₀ + 1 ≤ r)
    {ρ : ℂ} {t : ℝ} (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) (him : |ρ.im - t| ≤ 1) :
    ρ ∈ closedBall ((c₀ : ℂ) + (t : ℂ) * I) r := by
  rw [mem_closedBall, dist_eq_norm]
  have h1 : |(ρ - ((c₀ : ℂ) + (t : ℂ) * I)).re| ≤ c₀ := by
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero]
    rw [abs_le]; constructor <;> linarith
  have h2 : |(ρ - ((c₀ : ℂ) + (t : ℂ) * I)).im| ≤ 1 := by
    simpa only [sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
      mul_one, zero_add, add_zero] using him
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

private lemma zeta_real_pole_bound {C_ζ : ℝ} (hCζ : 1 ≤ C_ζ)
    (hζ_bd : ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 →
      -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re ≤
        (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + C_ζ * Real.log (|t| + 4))
    {q : ℕ} (hq : 3 ≤ q) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1) (t : ℝ) :
    -(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re ≤
      1 / δ + 4 * C_ζ * Real.log ((q : ℝ) * max 1 |t|) := by
  have h := hζ_bd (1 + δ) 0 (by linarith) (by linarith)
  simp only [ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at h
  have hdiv : ((1 + δ) - 1) / (((1 + δ) - 1) ^ 2 + (0 : ℝ) ^ 2) = 1 / δ := by
    field_simp [hδ_pos.ne']; ring
  rw [hdiv] at h
  have hlog4 := log_four_le_four_log hq t
  nlinarith

private lemma same_im_zero_term_ge {σ t : ℝ} {ρ : ℂ} {m : ℕ} (ht : t = ρ.im)
    (hre : ρ.re < σ) (hm : 1 ≤ m) :
    1 / (σ - ρ.re) ≤
      (m : ℝ) * ((σ - ρ.re) / ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ ^ 2) := by
  have hsub : ((σ : ℂ) + (t : ℂ) * I) - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [ht]
  have hpos : 0 < σ - ρ.re := by linarith
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    show (σ - ρ.re) / (σ - ρ.re) ^ 2 = 1 / (σ - ρ.re) by rw [sq]; field_simp [hpos.ne']]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm)

/-- Principal character (`χ = 1`) has no zeros in `1 - c₀ / log (q * max 1 |s.im|) ≤ s.re`
away from `s = 1`, via de la Vallée-Poussin's 3-4-1 inequality and continuity of
`riemannZeta₁` at `s = 1`. -/
private lemma exists_principal_zero_free :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 4 ∧
      ∀ {q : ℕ} [NeZero q], 3 ≤ q →
        ∀ s : ℂ, s ≠ 1 → 1 - c₀ / Real.log ((q : ℝ) * max 1 |s.im|) ≤ s.re →
          (1 : DirichletCharacter ℂ q).LFunction s ≠ 0 := by
  obtain ⟨C_ζ, hCζ, hζ_bd⟩ := exists_neg_re_logDeriv_zeta_all_t_le
  have hζ_only : ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 →
      -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re ≤
        (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + C_ζ * Real.log (|t| + 4) := fun σ t hσ1 hσ2 ↦ by
    have h := hζ_bd σ t hσ1 hσ2
    have hnn : 0 ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4,
        (RiemannZeta.zetaZeroOrder ρ : ℝ) *
          ((σ - ρ.re) / ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ ^ 2) :=
      sum_nonneg fun ρ hρ ↦ zeta_zero_sum_term_nonneg hσ1
        (RiemannZeta.mem_zetaZerosInClosedBall.mp hρ).2
    linarith
  have hopen : IsOpen {z : ℂ | riemannZeta₁ z ≠ 0} :=
    isOpen_ne_fun differentiable_riemannZeta₁.continuous continuous_const
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen 1 (by simp [riemannZeta₁_one])
  set K_ζ : ℝ := max (64 * C_ζ + 4) (4 / r)
  have hK_ge36 : 36 ≤ K_ζ := le_trans (by linarith) (le_max_left _ _)
  have hK_ge4r : 4 / r ≤ K_ζ := le_max_right _ _
  set c₀ : ℝ := min (1 / 4) (min (r / 4) (1 / (20 * K_ζ)))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨c₀, hc₀_pos, min_le_left _ _, fun {q} _ hq s hs1 hre hL0 ↦ ?_⟩
  set L : ℝ := Real.log ((q : ℝ) * max 1 |s.im|)
  have hL_ge1 : 1 ≤ L := one_le_log_q_mul_max hq s.im
  have hKL_pos : 0 < K_ζ * L := by positivity
  have hs_pos : 0 < s.re := by
    have : c₀ / L ≤ 1 / 4 := (div_le_self hc₀_pos.le hL_ge1).trans (min_le_left _ _)
    linarith
  have htriv : (1 : DirichletCharacter ℂ q).LFunction s =
      (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s :=
    LFunctionTrivChar_eq_mul_riemannZeta (N := q) hs1
  rw [htriv, mul_eq_zero] at hL0
  have hprod_ne : (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) ≠ 0 := by
    have h := prod_one_sub_mul_prime_cpow_ne_zero (N := q) (1 : DirichletCharacter ℂ 1) hs_pos
    refine (Finset.prod_congr rfl fun p _ ↦ ?_).symm.trans_ne h
    simp [MulChar.one_apply (isUnit_of_subsingleton (p : ZMod 1))]
  have hζ0 : riemannZeta s = 0 := hL0.resolve_left hprod_ne
  have hs_lt1 : s.re < 1 := by
    by_contra h1; push Not at h1; exact riemannZeta_ne_zero_of_one_le_re h1 hζ0
  have hs_z1 : riemannZeta₁ s = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hs1).mpr hζ0
  have h1m_le_r4 : 1 - s.re ≤ r / 4 := by
    have : c₀ / L ≤ r / 4 :=
      (div_le_self hc₀_pos.le hL_ge1).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have h1m_le_K : 1 - s.re ≤ 1 / (20 * K_ζ * L) := by
    have hc2 : c₀ ≤ 1 / (20 * K_ζ) := (min_le_right _ _).trans (min_le_right _ _)
    have : c₀ / L ≤ 1 / (20 * K_ζ * L) :=
      (div_le_div_of_nonneg_right hc2 (by linarith)).trans_eq (by ring)
    linarith
  have hnorm_ge : r ≤ ‖s - 1‖ := by
    by_contra hlt; push Not at hlt
    exact hr_ball (by simpa [mem_ball, dist_eq_norm] using hlt) hs_z1
  have him_ge_r2 : r / 2 ≤ |s.im| := by
    have htri := Complex.norm_le_abs_re_add_abs_im (s - 1)
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at htri
    rw [abs_of_neg (by linarith : s.re - 1 < 0)] at htri; linarith
  set δ : ℝ := 1 / (2 * K_ζ * L)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one (by positivity)]; nlinarith
  have h4δ_le : 4 * δ ≤ |s.im| := by
    have h1 : 4 * δ ≤ r / 2 := by
      dsimp only [δ]
      have hKL : 8 / r ≤ 2 * K_ζ * L := by
        have h2 : 8 / r ≤ 2 * K_ζ := by
          have := mul_le_mul_of_nonneg_left hK_ge4r (by norm_num : (0 : ℝ) ≤ 2)
          linarith [show (2 : ℝ) * (4 / r) = 8 / r by ring]
        exact h2.trans (le_mul_of_one_le_right (by linarith) hL_ge1)
      calc 4 * (1 / (2 * K_ζ * L)) = 4 / (2 * K_ζ * L) := by ring
        _ ≤ 4 / (8 / r) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hKL
        _ = r / 2 := by field_simp [hr_pos.ne']; norm_num
    linarith
  set σ : ℝ := 1 + δ
  set t : ℝ := s.im
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  have h341 := three_four_one_logDeriv_LFunction_nonneg (1 : DirichletCharacter ℂ 1) hσ1 t
  simp only [one_pow, LFunction_modOne_eq] at h341
  have h0_bd := zeta_real_pole_bound hCζ hζ_only hq hδ_pos hδ_le1 t
  have h1_bd : -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re ≤
      1 / (17 * δ) + 4 * C_ζ * L - 1 / (σ - s.re) := by
    have h := hζ_bd σ t hσ1 hσ2
    have hball : s ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) 4 := by
      simpa using mem_closedBall_strip (c₀ := 2) (r := 4) le_rfl (by norm_num)
        hs_pos hs_lt1 (by simp [t])
    have hs_mem := RiemannZeta.mem_zetaZerosInClosedBall.mpr ⟨hball, hs_z1⟩
    have hsingle : 1 / (σ - s.re) ≤
        ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4,
          (RiemannZeta.zetaZeroOrder ρ : ℝ) *
            ((σ - ρ.re) / ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ ^ 2) :=
      (same_im_zero_term_ge rfl (by linarith)
        (RiemannZeta.zetaZeroOrder_pos_of_eq_zero hζ0 hs1)).trans
        (single_le_sum (f := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ) *
          ((σ - ρ.re) / ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ ^ 2))
          (fun ρ hρ ↦ zeta_zero_sum_term_nonneg hσ1
            (RiemannZeta.mem_zetaZerosInClosedBall.mp hρ).2) hs_mem)
    have hpole : (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) ≤ 1 / (17 * δ) := by
      rw [show σ - 1 = δ by dsimp only [σ]; ring]
      have ht2 : (4 * δ) ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]; exact sq_le_sq' (by linarith) h4δ_le
      calc δ / (δ ^ 2 + t ^ 2) ≤ δ / (17 * δ ^ 2) :=
            div_le_div_of_nonneg_left hδ_pos.le (by positivity) (by nlinarith)
        _ = 1 / (17 * δ) := by field_simp [hδ_pos.ne']
    have hlog := log_abs_add_four_le hq t
    nlinarith
  have h2_bd : -(logDeriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      1 / (65 * δ) + 4 * C_ζ * L := by
    have h := hζ_only σ (2 * t) hσ1 hσ2
    have hpole : (σ - 1) / ((σ - 1) ^ 2 + (2 * t) ^ 2) ≤ 1 / (65 * δ) := by
      rw [show σ - 1 = δ by dsimp only [σ]; ring]
      have ht2 : (4 * δ) ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t]; exact sq_le_sq' (by linarith) h4δ_le
      calc δ / (δ ^ 2 + (2 * t) ^ 2) ≤ δ / (65 * δ ^ 2) :=
            div_le_div_of_nonneg_left hδ_pos.le (by positivity) (by nlinarith)
        _ = 1 / (65 * δ) := by field_simp [hδ_pos.ne']
    have hlog := log_two_abs_add_four_le hq t
    nlinarith
  have hKL_bound :
      3 * (4 * C_ζ * L) + 4 * (4 * C_ζ * L) + 4 * C_ζ * L ≤ (1 / 2 : ℝ) * (K_ζ * L) := by
    have : 64 * C_ζ ≤ K_ζ := le_trans (by linarith) (le_max_left _ _)
    nlinarith
  have hKL_eq : (1 / 2 : ℝ) * (K_ζ * L) = 1 / (4 * δ) := by
    dsimp only [δ]; field_simp [hKL_pos.ne']; norm_num
  have hσs_le : σ - s.re ≤ (11 / 10 : ℝ) * δ := by
    have : 1 / (20 * K_ζ * L) = δ / 10 := by dsimp only [δ]; ring
    dsimp only [σ]; linarith
  have h4_ge : 4 / ((11 / 10 : ℝ) * δ) ≤ 4 / (σ - s.re) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) hσs_le
  have h4_mul : 4 * (1 / (σ - s.re)) = 4 / (σ - s.re) := by ring
  have hcontra : 4 / ((11 / 10 : ℝ) * δ) ≤
      3 * (1 / δ) + 4 * (1 / (17 * δ)) + 1 / (65 * δ) + 1 / (4 * δ) := by linarith
  have hmul := (mul_le_mul_iff_left₀ hδ_pos).mpr hcontra
  have h1 : 4 / ((11 / 10 : ℝ) * δ) * δ = 40 / 11 := by field_simp [hδ_pos.ne']; norm_num
  have h2 : (3 * (1 / δ) + 4 * (1 / (17 * δ)) + 1 / (65 * δ) + 1 / (4 * δ)) * δ =
      3 + 4 / 17 + 1 / 65 + 1 / 4 := by field_simp [hδ_pos.ne']
  linarith

/-- Core 3-4-1 zero-free exclusion for complex characters (`χ ^ 2 ≠ 1`) or real characters with
large enough imaginary part (`|ρ.im| ≥ 1 / (2 * K * log (q * max 1 |ρ.im|))`). -/
private lemma landau_341_exclude {C_L C_ζ : ℝ} (hCL : 1 ≤ C_L) (hCζ : 1 ≤ C_ζ)
    (hL_bd : ∀ {q : ℕ} [NeZero q], 3 ≤ q →
      ∀ (χ : DirichletCharacter ℂ q) [NeZero χ.conductor], χ ≠ 1 →
      ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 →
        -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I)).re +
          ∑ ρ ∈ dirichletZerosInClosedBall χ.primitiveCharacter ((3 : ℂ) + (t : ℂ) * I) 5,
            (dirichletZeroOrder χ.primitiveCharacter ρ : ℝ) *
              ((σ - ρ.re) / ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ ^ 2) ≤
          C_L * Real.log ((q : ℝ) * (|t| + 4)))
    (hζ_bd : ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 →
      -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re ≤
        (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + C_ζ * Real.log (|t| + 4))
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1)
    {ρ : ℂ} (hρ0 : χ.LFunction ρ = 0) :
    let K : ℝ := 32 * C_ζ + 40 * C_L + 4
    let L : ℝ := Real.log ((q : ℝ) * max 1 |ρ.im|)
    (χ ^ 2 ≠ 1 ∨ 1 / (2 * K * L) ≤ |ρ.im|) →
    ρ.re < 1 - 1 / (20 * K * L) := by
  intro K L hcase
  by_contra hge
  push Not at hge
  have hK_ge : 76 ≤ K := by dsimp only [K]; linarith
  have hL_ge1 : 1 ≤ L := one_le_log_q_mul_max hq ρ.im
  have hKL_pos : 0 < K * L := by positivity
  have hρ_lt1 : ρ.re < 1 := by
    by_contra h1; push Not at h1
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) h1 hρ0
  have hρ_pos : 0 < ρ.re := by
    have : 1 / (20 * K * L) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  set δ : ℝ := 1 / (2 * K * L)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one (by positivity)]; nlinarith
  set σ : ℝ := 1 + δ
  set t : ℝ := ρ.im
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  have h341 := three_four_one_logDeriv_LFunction_nonneg χ hσ1 t
  have h0_bd := zeta_real_pole_bound hCζ hζ_bd hq hδ_pos hδ_le1 t
  have h1_bd : -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I)).re ≤
      4 * C_L * L - 1 / (σ - ρ.re) := by
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hprim_ne := ne_one_primitiveCharacter hne
    have hρ_prim := (LFunction_eq_zero_iff_primitiveCharacter hne hρ_pos).mp hρ0
    have hball : ρ ∈ closedBall ((3 : ℂ) + (t : ℂ) * I) 5 := by
      simpa using mem_closedBall_strip (c₀ := 3) (r := 5) (by norm_num) (by norm_num)
        hρ_pos hρ_lt1 (by simp [t])
    have hρ_mem := (mem_dirichletZerosInClosedBall hprim_ne).mpr ⟨hball, hρ_prim⟩
    have hbd := hL_bd hq χ hne σ t hσ1 hσ2
    have hsingle : 1 / (σ - ρ.re) ≤
        ∑ r ∈ dirichletZerosInClosedBall χ.primitiveCharacter ((3 : ℂ) + (t : ℂ) * I) 5,
          (dirichletZeroOrder χ.primitiveCharacter r : ℝ) *
            ((σ - r.re) / ‖((σ : ℂ) + (t : ℂ) * I) - r‖ ^ 2) :=
      (same_im_zero_term_ge rfl (by linarith)
        (dirichletZeroOrder_pos_of_eq_zero hprim_ne hρ_prim)).trans
        (single_le_sum (f := fun r ↦ (dirichletZeroOrder χ.primitiveCharacter r : ℝ) *
          ((σ - r.re) / ‖((σ : ℂ) + (t : ℂ) * I) - r‖ ^ 2))
          (fun r hr ↦ zero_sum_term_nonneg hprim_ne hσ1
            ((mem_dirichletZerosInClosedBall hprim_ne).mp hr).2) hρ_mem)
    have hlog := log_mul_abs_add_four_le hq t
    nlinarith
  have h2_bd : -(logDeriv (χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      1 / (5 * δ) + (4 * C_L + 4 * C_ζ + 2) * L := by
    by_cases hsq : χ ^ 2 = 1
    · have ht_ge : δ ≤ |t| := hcase.resolve_left (not_not.mpr hsq)
      have hchg := neg_re_logDeriv_changeLevel_le q.one_dvd (1 : DirichletCharacter ℂ 1)
        (s := (σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by simp [hσ1])
      rw [changeLevel_one, LFunction_modOne_eq, ← hsq] at hchg
      have hζ := hζ_bd σ (2 * t) hσ1 hσ2
      have hpole : (σ - 1) / ((σ - 1) ^ 2 + (2 * t) ^ 2) ≤ 1 / (5 * δ) := by
        rw [show σ - 1 = δ by dsimp only [σ]; ring]
        have ht2 : δ ^ 2 ≤ t ^ 2 := by
          rw [← sq_abs t]; exact sq_le_sq' (by linarith) ht_ge
        calc δ / (δ ^ 2 + (2 * t) ^ 2) ≤ δ / (5 * δ ^ 2) :=
              div_le_div_of_nonneg_left hδ_pos.le (by positivity) (by nlinarith)
          _ = 1 / (5 * δ) := by field_simp [hδ_pos.ne']
      have hlog1 := log_two_abs_add_four_le hq t
      have hlogq : Real.log (q : ℝ) ≤ L := by
        have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
        exact Real.log_le_log hqpos (le_mul_of_one_le_right hqpos.le (le_max_left _ _))
      nlinarith
    · let _ : NeZero (χ ^ 2).conductor := ⟨(χ ^ 2).conductor_ne_zero⟩
      have hbd := hL_bd hq (χ ^ 2) hsq σ (2 * t) hσ1 hσ2
      have hprim_ne := ne_one_primitiveCharacter hsq
      have hnn : 0 ≤ ∑ r ∈ dirichletZerosInClosedBall (χ ^ 2).primitiveCharacter
          ((3 : ℂ) + ((2 * t : ℝ) : ℂ) * I) 5,
          (dirichletZeroOrder (χ ^ 2).primitiveCharacter r : ℝ) *
            ((σ - r.re) / ‖((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) - r‖ ^ 2) :=
        sum_nonneg fun r hr ↦ zero_sum_term_nonneg hprim_ne hσ1
          ((mem_dirichletZerosInClosedBall hprim_ne).mp hr).2
      have hlog := log_mul_two_abs_add_four_le hq t
      nlinarith [div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 5 * δ)]
  have hKL_eq : (1 / 2 : ℝ) * (K * L) = 1 / (4 * δ) := by
    dsimp only [δ]; field_simp [hKL_pos.ne']; norm_num
  have hKL_bound : 3 * (4 * C_ζ * L) + 4 * (4 * C_L * L) + (4 * C_L + 4 * C_ζ + 2) * L ≤
      (1 / 2 : ℝ) * (K * L) := by dsimp only [K]; nlinarith
  have h4_mul : 4 * (1 / (σ - ρ.re)) = 4 / (σ - ρ.re) := by ring
  have hσρ_le : σ - ρ.re ≤ (11 / 10 : ℝ) * δ := by
    have : 1 / (20 * K * L) = δ / 10 := by
      dsimp only [δ]; field_simp [hKL_pos.ne']; norm_num
    dsimp only [σ]; linarith
  have h4_ge : 4 / ((11 / 10 : ℝ) * δ) ≤ 4 / (σ - ρ.re) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) hσρ_le
  have hcontra : 4 / ((11 / 10 : ℝ) * δ) ≤ 3 * (1 / δ) + 1 / (5 * δ) + 1 / (4 * δ) := by
    linarith
  have hmul := (mul_le_mul_iff_left₀ hδ_pos).mpr hcontra
  have h1 : 4 / ((11 / 10 : ℝ) * δ) * δ = 40 / 11 := by field_simp [hδ_pos.ne']; norm_num
  have h2 : (3 * (1 / δ) + 1 / (5 * δ) + 1 / (4 * δ)) * δ = 69 / 20 := by
    field_simp [hδ_pos.ne']; norm_num
  linarith

/-- Lower bound on the single real-zero contribution `(σ - ρ.re) / ‖σ - ρ‖ ^ 2` at `σ = 1 + δ`
when `1 - ρ.re ≤ δ / 30` and `ρ.im = 0`. -/
private lemma real_zero_term_lb {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    [NeZero χ.conductor] (hne : χ ≠ 1) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    {ρ : ℂ} (hρ0 : χ.LFunction ρ = 0) (him : ρ.im = 0) (h1m : 1 - ρ.re ≤ δ / 30) :
    ρ ∈ dirichletZerosInClosedBall χ.primitiveCharacter (3 : ℂ) 5 ∧
    (30 / 31 : ℝ) / δ ≤ ((1 + δ) - ρ.re) / ‖((1 + δ : ℝ) : ℂ) - ρ‖ ^ 2 := by
  have hprim_ne := ne_one_primitiveCharacter hne
  have hρ_lt1 : ρ.re < 1 := by
    by_contra h1; push Not at h1
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) h1 hρ0
  have hρ_pos : 0 < ρ.re := by linarith
  have hρ_prim := (LFunction_eq_zero_iff_primitiveCharacter hne hρ_pos).mp hρ0
  have hball : ρ ∈ closedBall (3 : ℂ) 5 := by
    simpa using mem_closedBall_strip (c₀ := 3) (r := 5) (t := 0) (by norm_num) (by norm_num)
      hρ_pos hρ_lt1 (by simp [him])
  refine ⟨(mem_dirichletZerosInClosedBall hprim_ne).mpr ⟨hball, hρ_prim⟩, ?_⟩
  have hdist : ‖((1 + δ : ℝ) : ℂ) - ρ‖ = (1 + δ) - ρ.re := by
    have hsub : ((1 + δ : ℝ) : ℂ) - ρ = (((1 + δ) - ρ.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [hdist]
  have hpos : 0 < (1 + δ) - ρ.re := by linarith
  have hsimp : ((1 + δ) - ρ.re) / ((1 + δ) - ρ.re) ^ 2 = 1 / ((1 + δ) - ρ.re) := by
    rw [sq]; field_simp [hpos.ne']
  rw [hsimp]
  calc (30 / 31 : ℝ) / δ = 1 / ((31 / 30 : ℝ) * δ) := by field_simp [hδ_pos.ne']
    _ ≤ 1 / ((1 + δ) - ρ.re) := div_le_div_of_nonneg_left zero_le_one hpos (by linarith)

/-- Parameter bounds for `δ = 3 / (2 * K * L)` when `76 ≤ K` and `1 ≤ L`. -/
private lemma landau_delta3_props {K L : ℝ} (hK : 76 ≤ K) (hL : 1 ≤ L) :
    let δ : ℝ := 3 / (2 * K * L)
    0 < δ ∧ δ ≤ 1 ∧ 1 < 1 + δ ∧ 1 + δ ≤ 2 ∧ K * L = 3 / (2 * δ) ∧
      1 / (20 * K * L) = δ / 30 := by
  have hKL_pos : 0 < K * L := by positivity
  have hδ_pos : 0 < 3 / (2 * K * L) := by positivity
  have hδ_le1 : 3 / (2 * K * L) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  refine ⟨hδ_pos, hδ_le1, by linarith, by linarith, ?_, by ring⟩
  field_simp [hKL_pos.ne']

/-- For a real nonprincipal character `χ`, excludes off-real zeros (`ρ.im ≠ 0`) with small
imaginary part `|ρ.im| < 1 / (2 * K * log (q * max 1 |ρ.im|))`. -/
private lemma landau_real_small_im_exclude {C_L C_ζ : ℝ} (hCL : 1 ≤ C_L) (hCζ : 1 ≤ C_ζ)
    (hL_bd : ∀ {q : ℕ} [NeZero q], 3 ≤ q →
      ∀ (χ : DirichletCharacter ℂ q) [NeZero χ.conductor], χ ≠ 1 →
      ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 →
        -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I)).re +
          ∑ ρ ∈ dirichletZerosInClosedBall χ.primitiveCharacter ((3 : ℂ) + (t : ℂ) * I) 5,
            (dirichletZeroOrder χ.primitiveCharacter ρ : ℝ) *
              ((σ - ρ.re) / ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ ^ 2) ≤
          C_L * Real.log ((q : ℝ) * (|t| + 4)))
    (hζ_bd : ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 →
      -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re ≤
        (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + C_ζ * Real.log (|t| + 4))
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1)
    (hsq : χ ^ 2 = 1) {ρ : ℂ} (hρ0 : χ.LFunction ρ = 0) (him_ne : ρ.im ≠ 0) :
    let K : ℝ := 32 * C_ζ + 40 * C_L + 4
    let L : ℝ := Real.log ((q : ℝ) * max 1 |ρ.im|)
    |ρ.im| < 1 / (2 * K * L) →
    ρ.re < 1 - 1 / (20 * K * L) := by
  intro K L him_lt
  by_contra hge
  push Not at hge
  have hK_ge : 76 ≤ K := by dsimp only [K]; linarith
  have hL_ge1 : 1 ≤ L := one_le_log_q_mul_max hq ρ.im
  obtain ⟨hδ_pos, hδ_le1, hσ1, hσ2, hKL_eq, h1m_eq⟩ := landau_delta3_props hK_ge hL_ge1
  set δ : ℝ := 3 / (2 * K * L)
  set σ : ℝ := 1 + δ
  have hρ_lt1 : ρ.re < 1 := by
    by_contra h1; push Not at h1
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) h1 hρ0
  have hρ_pos : 0 < ρ.re := by linarith
  have him_le1 : |ρ.im| ≤ 1 := by
    have : 1 / (2 * K * L) = δ / 3 := by dsimp only [δ]; ring
    linarith
  have hpos := neg_re_logDeriv_zeta_add_LFunction_nonneg χ hσ1
  have h0_bd := zeta_real_pole_bound hCζ hζ_bd hq hδ_pos hδ_le1 ρ.im
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hprim_ne := ne_one_primitiveCharacter hne
  have hprim_quad : χ.primitiveCharacter.IsQuadratic :=
    MulChar.isQuadratic_iff_sq_eq_one.mpr (sq_primitiveCharacter_eq_one hsq)
  have hρ_prim := (LFunction_eq_zero_iff_primitiveCharacter hne hρ_pos).mp hρ0
  have hconj_prim := (LFunction_conj_eq_zero_iff_of_isQuadratic hprim_quad ρ).mpr hρ_prim
  have hne_conj : ρ ≠ conj ρ := fun h ↦ him_ne (Complex.conj_eq_iff_im.mp h.symm)
  set S : Finset ℂ := dirichletZerosInClosedBall χ.primitiveCharacter (3 : ℂ) 5
  have hball_ρ : ρ ∈ closedBall (3 : ℂ) 5 := by
    simpa using mem_closedBall_strip (c₀ := 3) (r := 5) (t := 0) (by norm_num) (by norm_num)
      hρ_pos hρ_lt1 (by simpa using him_le1)
  have hball_c : conj ρ ∈ closedBall (3 : ℂ) 5 := by
    simpa using mem_closedBall_strip (c₀ := 3) (r := 5) (t := 0) (by norm_num) (by norm_num)
      (by simpa using hρ_pos) (by simpa using hρ_lt1) (by simpa using him_le1)
  have hρ_mem : ρ ∈ S := (mem_dirichletZerosInClosedBall hprim_ne).mpr ⟨hball_ρ, hρ_prim⟩
  have hconj_mem : conj ρ ∈ S := (mem_dirichletZerosInClosedBall hprim_ne).mpr ⟨hball_c, hconj_prim⟩
  have hpair_sub : ({ρ, conj ρ} : Finset ℂ) ⊆ S := by
    intro z hz; rcases mem_insert.mp hz with rfl | hz'
    · exact hρ_mem
    · rw [mem_singleton.mp hz']; exact hconj_mem
  have hterm_eq : ∀ z : ℂ, z = ρ ∨ z = conj ρ →
      (σ - z.re) / ‖(σ : ℂ) - z‖ ^ 2 = (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) := by
    intro z hz
    have hnorm : ‖(σ : ℂ) - z‖ ^ 2 = (σ - ρ.re) ^ 2 + ρ.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
      rcases hz with rfl | rfl <;> simp <;> ring
    rw [hnorm]; rcases hz with rfl | rfl <;> simp
  have hord_ρ : (1 : ℝ) ≤ dirichletZeroOrder χ.primitiveCharacter ρ := by
    exact_mod_cast dirichletZeroOrder_pos_of_eq_zero hprim_ne hρ_prim
  have hord_c : (1 : ℝ) ≤ dirichletZeroOrder χ.primitiveCharacter (conj ρ) := by
    exact_mod_cast dirichletZeroOrder_pos_of_eq_zero hprim_ne hconj_prim
  have hbd_L := hL_bd hq χ hne σ 0 hσ1 hσ2
  simp only [ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at hbd_L
  have hsum_ge : 2 * ((σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2)) ≤
      ∑ r ∈ S, (dirichletZeroOrder χ.primitiveCharacter r : ℝ) *
        ((σ - r.re) / ‖(σ : ℂ) - r‖ ^ 2) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hpair_sub fun r hr _ ↦ by
      simpa using zero_sum_term_nonneg hprim_ne (t := 0) hσ1
        ((mem_dirichletZerosInClosedBall hprim_ne).mp hr).2)
    rw [sum_pair hne_conj, hterm_eq ρ (Or.inl rfl), hterm_eq (conj ρ) (Or.inr rfl)]
    have hterm_nn : 0 ≤ (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    nlinarith
  have hlog4 : Real.log ((q : ℝ) * 4) ≤ 4 * L := by
    have h1 := log_mul_abs_add_four_le hq ρ.im
    have h2 : Real.log ((q : ℝ) * 4) ≤ Real.log ((q : ℝ) * (|ρ.im| + 4)) :=
      Real.log_le_log (by positivity) (by gcongr; linarith [abs_nonneg ρ.im])
    linarith
  have hcomb : 2 * ((σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2)) ≤
      1 / δ + (4 * C_ζ + 4 * C_L) * L := by nlinarith
  have hγ_le : |ρ.im| ≤ δ / 3 := by
    have : 1 / (2 * K * L) = δ / 3 := by dsimp only [δ]; ring
    linarith
  have hden_le : (σ - ρ.re) ^ 2 + ρ.im ^ 2 ≤ (5 / 4 : ℝ) * δ ^ 2 := by
    have hγ2 : ρ.im ^ 2 ≤ (δ / 3) ^ 2 := by
      rw [← sq_abs ρ.im]; exact sq_le_sq' (by linarith [abs_nonneg ρ.im]) hγ_le
    dsimp only [σ]; nlinarith
  have hLHS_ge : 8 / (5 * δ) ≤ 2 * ((σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2)) := by
    have h1 : δ / ((5 / 4 : ℝ) * δ ^ 2) ≤ (σ - ρ.re) / ((σ - ρ.re) ^ 2 + ρ.im ^ 2) :=
      div_le_div₀ (by linarith) (by dsimp only [σ]; linarith) (by positivity) hden_le
    have h2 : 2 * (δ / ((5 / 4 : ℝ) * δ ^ 2)) = 8 / (5 * δ) := by
      field_simp [hδ_pos.ne']; norm_num
    linarith
  have hRHS_le : 1 / δ + (4 * C_ζ + 4 * C_L) * L ≤ 3 / (2 * δ) := by
    have h3 : (4 * C_ζ + 4 * C_L) * L ≤ (1 / 3 : ℝ) * (K * L) := by dsimp only [K]; nlinarith
    have hsum : 1 / δ + (1 / 3 : ℝ) * (3 / (2 * δ)) = 3 / (2 * δ) := by
      field_simp [hδ_pos.ne']; norm_num
    linarith
  have hmul := (mul_le_mul_iff_left₀ hδ_pos).mpr (le_trans (hLHS_ge.trans hcomb) hRHS_le)
  have h1 : 8 / (5 * δ) * δ = 8 / 5 := by field_simp [hδ_pos.ne']
  have h2 : 3 / (2 * δ) * δ = 3 / 2 := by field_simp [hδ_pos.ne']
  linarith

/-- For a nonprincipal character `χ`, excludes a double real zero or two distinct real zeros
of `χ` in `[1 - 1 / (20 * K * log q), 1)`. -/
private lemma landau_same_char_unique_simple {C_L C_ζ : ℝ} (hCL : 1 ≤ C_L) (hCζ : 1 ≤ C_ζ)
    (hL_bd : ∀ {q : ℕ} [NeZero q], 3 ≤ q →
      ∀ (χ : DirichletCharacter ℂ q) [NeZero χ.conductor], χ ≠ 1 →
      ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 →
        -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I)).re +
          ∑ ρ ∈ dirichletZerosInClosedBall χ.primitiveCharacter ((3 : ℂ) + (t : ℂ) * I) 5,
            (dirichletZeroOrder χ.primitiveCharacter ρ : ℝ) *
              ((σ - ρ.re) / ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ ^ 2) ≤
          C_L * Real.log ((q : ℝ) * (|t| + 4)))
    (hζ_bd : ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 →
      -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re ≤
        (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + C_ζ * Real.log (|t| + 4))
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1) :
    let K : ℝ := 32 * C_ζ + 40 * C_L + 4
    let L : ℝ := Real.log (q : ℝ)
    (∀ ρ : ℂ, χ.LFunction ρ = 0 → ρ.im = 0 → 1 - 1 / (20 * K * L) ≤ ρ.re →
      dirichletZeroOrder χ ρ = 1) ∧
    (∀ ρ₁ ρ₂ : ℂ, χ.LFunction ρ₁ = 0 → χ.LFunction ρ₂ = 0 →
      ρ₁.im = 0 → ρ₂.im = 0 →
      1 - 1 / (20 * K * L) ≤ ρ₁.re → 1 - 1 / (20 * K * L) ≤ ρ₂.re → ρ₁ = ρ₂) := by
  intro K L
  have hK_ge : 76 ≤ K := by dsimp only [K]; linarith
  have hL_ge1 : 1 ≤ L := by simpa using one_le_log_q_mul_max hq 0
  obtain ⟨hδ_pos, hδ_le1, hσ1, hσ2, hKL_eq, h1m_eq⟩ := landau_delta3_props hK_ge hL_ge1
  set δ : ℝ := 3 / (2 * K * L)
  set σ : ℝ := 1 + δ
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hprim_ne := ne_one_primitiveCharacter hne
  set S : Finset ℂ := dirichletZerosInClosedBall χ.primitiveCharacter (3 : ℂ) 5
  have hsum_ub : ∑ r ∈ S, (dirichletZeroOrder χ.primitiveCharacter r : ℝ) *
      ((σ - r.re) / ‖(σ : ℂ) - r‖ ^ 2) ≤ 3 / (2 * δ) := by
    have hpos := neg_re_logDeriv_zeta_add_LFunction_nonneg χ hσ1
    have h0 : -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / δ + 4 * C_ζ * L := by
      simpa [L, σ] using zeta_real_pole_bound hCζ hζ_bd hq hδ_pos hδ_le1 0
    have hbd_L := hL_bd hq χ hne σ 0 hσ1 hσ2
    simp only [ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at hbd_L
    have hlogq4 : Real.log ((q : ℝ) * 4) ≤ 4 * L := by simpa [L] using log_mul_abs_add_four_le hq 0
    have h3 : (4 * C_ζ + 4 * C_L) * L ≤ (1 / 3 : ℝ) * (K * L) := by dsimp only [K]; nlinarith
    have hsum : 1 / δ + (1 / 3 : ℝ) * (3 / (2 * δ)) = 3 / (2 * δ) := by
      field_simp [hδ_pos.ne']; norm_num
    nlinarith
  have hnot2 : ¬ (2 * ((30 / 31 : ℝ) / δ) ≤ 3 / (2 * δ)) := fun h ↦ by
    have hmul := (mul_le_mul_iff_left₀ hδ_pos).mpr h
    have h1 : 2 * ((30 / 31 : ℝ) / δ) * δ = 60 / 31 := by field_simp [hδ_pos.ne']; norm_num
    have h2 : 3 / (2 * δ) * δ = 3 / 2 := by field_simp [hδ_pos.ne']
    linarith
  constructor
  · intro ρ hρ0 him hre
    have hρ_pos : 0 < ρ.re := by linarith
    have hpos_ord := dirichletZeroOrder_pos_of_eq_zero hne hρ0
    rw [dirichletZeroOrder_eq_primitiveCharacter hne hρ_pos] at hpos_ord ⊢
    by_contra hne1
    have h2 : (2 : ℝ) ≤ dirichletZeroOrder χ.primitiveCharacter ρ := by
      exact_mod_cast (show 2 ≤ dirichletZeroOrder χ.primitiveCharacter ρ by omega)
    obtain ⟨hmem, hlb⟩ := real_zero_term_lb hne hδ_pos hδ_le1 hρ0 him (by linarith)
    have hsingle : 2 * ((30 / 31 : ℝ) / δ) ≤
        ∑ r ∈ S, (dirichletZeroOrder χ.primitiveCharacter r : ℝ) *
          ((σ - r.re) / ‖(σ : ℂ) - r‖ ^ 2) := by
      refine le_trans ?_ (single_le_sum (fun r hr ↦ by
        simpa using zero_sum_term_nonneg hprim_ne (t := 0) hσ1
          ((mem_dirichletZerosInClosedBall hprim_ne).mp hr).2) hmem)
      exact mul_le_mul h2 hlb (by positivity) (by linarith)
    exact hnot2 (hsingle.trans hsum_ub)
  · intro ρ₁ ρ₂ h₁ h₂ him₁ him₂ hre₁ hre₂
    by_contra hne12
    obtain ⟨hmem₁, hlb₁⟩ := real_zero_term_lb hne hδ_pos hδ_le1 h₁ him₁ (by linarith)
    obtain ⟨hmem₂, hlb₂⟩ := real_zero_term_lb hne hδ_pos hδ_le1 h₂ him₂ (by linarith)
    have hord₁ : (1 : ℝ) ≤ dirichletZeroOrder χ.primitiveCharacter ρ₁ := by
      exact_mod_cast dirichletZeroOrder_pos_of_eq_zero hprim_ne
        ((LFunction_eq_zero_iff_primitiveCharacter hne (by linarith)).mp h₁)
    have hord₂ : (1 : ℝ) ≤ dirichletZeroOrder χ.primitiveCharacter ρ₂ := by
      exact_mod_cast dirichletZeroOrder_pos_of_eq_zero hprim_ne
        ((LFunction_eq_zero_iff_primitiveCharacter hne (by linarith)).mp h₂)
    have hsub : ({ρ₁, ρ₂} : Finset ℂ) ⊆ S := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz'
      · exact hmem₁
      · rw [mem_singleton.mp hz']; exact hmem₂
    have hpair : 2 * ((30 / 31 : ℝ) / δ) ≤
        ∑ r ∈ S, (dirichletZeroOrder χ.primitiveCharacter r : ℝ) *
          ((σ - r.re) / ‖(σ : ℂ) - r‖ ^ 2) := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun r hr _ ↦ by
        simpa using zero_sum_term_nonneg hprim_ne (t := 0) hσ1
          ((mem_dirichletZerosInClosedBall hprim_ne).mp hr).2)
      rw [sum_pair hne12]
      have hnn : (0 : ℝ) ≤ (30 / 31 : ℝ) / δ := by positivity
      have ht1 := hlb₁.trans (le_mul_of_one_le_left (hnn.trans hlb₁) hord₁)
      have ht2 := hlb₂.trans (le_mul_of_one_le_left (hnn.trans hlb₂) hord₂)
      linarith
    exact hnot2 (hpair.trans hsum_ub)

/-- For two distinct real nonprincipal characters `χ₁ ≠ χ₂` modulo `q ≥ 3`, they cannot both have
real zeros in `[1 - 1 / (20 * K * log q), 1)`. -/
private lemma landau_two_real_chars_exclude {C_L C_ζ : ℝ} (hCL : 1 ≤ C_L) (hCζ : 1 ≤ C_ζ)
    (hL_bd : ∀ {q : ℕ} [NeZero q], 3 ≤ q →
      ∀ (χ : DirichletCharacter ℂ q) [NeZero χ.conductor], χ ≠ 1 →
      ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 →
        -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I)).re +
          ∑ ρ ∈ dirichletZerosInClosedBall χ.primitiveCharacter ((3 : ℂ) + (t : ℂ) * I) 5,
            (dirichletZeroOrder χ.primitiveCharacter ρ : ℝ) *
              ((σ - ρ.re) / ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ ^ 2) ≤
          C_L * Real.log ((q : ℝ) * (|t| + 4)))
    (hζ_bd : ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 →
      -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re ≤
        (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + C_ζ * Real.log (|t| + 4))
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) {χ₁ χ₂ : DirichletCharacter ℂ q}
    (hne₁ : χ₁ ≠ 1) (hne₂ : χ₂ ≠ 1) (hsq₁ : χ₁ ^ 2 = 1) (hsq₂ : χ₂ ^ 2 = 1) (hneq : χ₁ ≠ χ₂)
    {ρ₁ ρ₂ : ℂ} (hρ₁ : χ₁.LFunction ρ₁ = 0) (hρ₂ : χ₂.LFunction ρ₂ = 0)
    (him₁ : ρ₁.im = 0) (him₂ : ρ₂.im = 0) :
    let K : ℝ := 32 * C_ζ + 40 * C_L + 4
    let L : ℝ := Real.log (q : ℝ)
    ¬ (1 - 1 / (20 * K * L) ≤ ρ₁.re ∧ 1 - 1 / (20 * K * L) ≤ ρ₂.re) := by
  intro K L ⟨hre₁, hre₂⟩
  have hK_ge : 76 ≤ K := by dsimp only [K]; linarith
  have hL_ge1 : 1 ≤ L := by simpa using one_le_log_q_mul_max hq 0
  obtain ⟨hδ_pos, hδ_le1, hσ1, hσ2, hKL_eq, h1m_eq⟩ := landau_delta3_props hK_ge hL_ge1
  set δ : ℝ := 3 / (2 * K * L)
  set σ : ℝ := 1 + δ
  have hprod_ne : χ₁ * χ₂ ≠ 1 := by
    intro h1; apply hneq
    calc χ₁ = χ₁ * 1 := (mul_one _).symm
      _ = χ₁ * (χ₂ * χ₂) := by rw [← sq, hsq₂]
      _ = (χ₁ * χ₂) * χ₂ := (mul_assoc _ _ _).symm
      _ = χ₂ := by rw [h1, one_mul]
  have hfour := four_char_logDeriv_nonneg χ₁ χ₂ hsq₁ hsq₂ hσ1
  have h0_bd : -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / δ + 4 * C_ζ * L := by
    simpa [L, σ] using zeta_real_pole_bound hCζ hζ_bd hq hδ_pos hδ_le1 0
  have hlogq4 : Real.log ((q : ℝ) * 4) ≤ 4 * L := by simpa [L] using log_mul_abs_add_four_le hq 0
  have hchar_bd : ∀ (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) (ρ : ℂ),
      χ.LFunction ρ = 0 → ρ.im = 0 → 1 - 1 / (20 * K * L) ≤ ρ.re →
      -(logDeriv χ.LFunction (σ : ℂ)).re ≤ 4 * C_L * L - (30 / 31 : ℝ) / δ := by
    intro χ hne ρ hρ0 him hre
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hprim_ne := ne_one_primitiveCharacter hne
    obtain ⟨hmem, hlb⟩ := real_zero_term_lb hne hδ_pos hδ_le1 hρ0 him (by linarith)
    have hord : (1 : ℝ) ≤ dirichletZeroOrder χ.primitiveCharacter ρ := by
      exact_mod_cast dirichletZeroOrder_pos_of_eq_zero hprim_ne
        ((LFunction_eq_zero_iff_primitiveCharacter hne (by linarith)).mp hρ0)
    have hbd := hL_bd hq χ hne σ 0 hσ1 hσ2
    simp only [ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at hbd
    have hnn : (0 : ℝ) ≤ (30 / 31 : ℝ) / δ := by positivity
    have hsingle : (30 / 31 : ℝ) / δ ≤
        ∑ r ∈ dirichletZerosInClosedBall χ.primitiveCharacter (3 : ℂ) 5,
          (dirichletZeroOrder χ.primitiveCharacter r : ℝ) *
            ((σ - r.re) / ‖(σ : ℂ) - r‖ ^ 2) :=
      (hlb.trans (le_mul_of_one_le_left (hnn.trans hlb) hord)).trans
        (single_le_sum (fun r hr ↦ by
          simpa using zero_sum_term_nonneg hprim_ne (t := 0) hσ1
            ((mem_dirichletZerosInClosedBall hprim_ne).mp hr).2) hmem)
    nlinarith
  have h1_bd := hchar_bd χ₁ hne₁ ρ₁ hρ₁ him₁ hre₁
  have h2_bd := hchar_bd χ₂ hne₂ ρ₂ hρ₂ him₂ hre₂
  have h12_bd : -(logDeriv (χ₁ * χ₂).LFunction (σ : ℂ)).re ≤ 4 * C_L * L := by
    let _ : NeZero (χ₁ * χ₂).conductor := ⟨(χ₁ * χ₂).conductor_ne_zero⟩
    have hbd := hL_bd hq (χ₁ * χ₂) hprod_ne σ 0 hσ1 hσ2
    simp only [ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at hbd
    have hprim_ne := ne_one_primitiveCharacter hprod_ne
    have hnn : 0 ≤ ∑ r ∈ dirichletZerosInClosedBall (χ₁ * χ₂).primitiveCharacter (3 : ℂ) 5,
        (dirichletZeroOrder (χ₁ * χ₂).primitiveCharacter r : ℝ) *
          ((σ - r.re) / ‖(σ : ℂ) - r‖ ^ 2) :=
      sum_nonneg fun r hr ↦ by
        simpa using zero_sum_term_nonneg hprim_ne (t := 0) hσ1
          ((mem_dirichletZerosInClosedBall hprim_ne).mp hr).2
    nlinarith
  have h3 : (4 * C_ζ + 12 * C_L) * L ≤ (3 / 5 : ℝ) * (K * L) := by dsimp only [K]; nlinarith
  have hmul := (mul_le_mul_iff_left₀ hδ_pos).mpr
    (show 2 * ((30 / 31 : ℝ) / δ) ≤ 1 / δ + (3 / 5 : ℝ) * (3 / (2 * δ)) by linarith)
  have h1' : 2 * ((30 / 31 : ℝ) / δ) * δ = 60 / 31 := by field_simp [hδ_pos.ne']; norm_num
  have h2' : (1 / δ + (3 / 5 : ℝ) * (3 / (2 * δ))) * δ = 19 / 10 := by
    field_simp [hδ_pos.ne']; norm_num
  linarith

/-- **Landau–Page zero-free region for Dirichlet $L$-functions**:
there exists an absolute constant `c > 0` such that for every modulus `q ≥ 3`:
1. In the region `R_q := {s : ℂ | s ≠ 1 ∧ 1 - c / Real.log ((q : ℝ) * max 1 |s.im|) ≤ s.re}`,
   every principal (`χ = 1`), complex (`χ ^ 2 ≠ 1`), or off-real (`s.im ≠ 0`) zero is impossible.
2. Across all characters `χ` modulo `q` and points `ρ ∈ R_q` with `χ.LFunction ρ = 0`, at most one
   pair `(χ, ρ)` exists (`χ₁ = χ₂ ∧ ρ₁ = ρ₂`).
3. Any such exceptional zero satisfies `ρ.im = 0`, `ρ.re ∈ Set.Ico (1 - c / Real.log q) 1`,
   `χ ≠ 1`, `χ ^ 2 = 1`, and `dirichletZeroOrder χ ρ = 1`. -/
theorem exists_landauPage_zero_free :
    ∃ c > (0 : ℝ), ∀ {q : ℕ} [NeZero q], 3 ≤ q →
      let R : Set ℂ := {s : ℂ | s ≠ 1 ∧ 1 - c / Real.log ((q : ℝ) * max 1 |s.im|) ≤ s.re}
      (∀ (χ : DirichletCharacter ℂ q) (s : ℂ), s ∈ R →
        (χ = 1 ∨ χ ^ 2 ≠ 1 ∨ s.im ≠ 0) → χ.LFunction s ≠ 0) ∧
      (∀ (χ₁ χ₂ : DirichletCharacter ℂ q) (ρ₁ ρ₂ : ℂ),
        ρ₁ ∈ R → ρ₂ ∈ R → χ₁.LFunction ρ₁ = 0 → χ₂.LFunction ρ₂ = 0 →
        χ₁ = χ₂ ∧ ρ₁ = ρ₂) ∧
      (∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ), ρ ∈ R → χ.LFunction ρ = 0 →
        ρ.im = 0 ∧ ρ.re ∈ Set.Ico (1 - c / Real.log (q : ℝ)) 1 ∧
        χ ≠ 1 ∧ χ ^ 2 = 1 ∧ dirichletZeroOrder χ ρ = 1) := by
  obtain ⟨c₀, hc₀_pos, _, hprinc⟩ := exists_principal_zero_free
  obtain ⟨C_L, hCL, hL_bd⟩ := exists_neg_re_logDeriv_LFunction_add_sum_le
  obtain ⟨C_ζ, hCζ, hζ_bd_full⟩ := exists_neg_re_logDeriv_zeta_all_t_le
  have hζ_bd : ∀ (σ t : ℝ), 1 < σ → σ ≤ 2 →
      -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re ≤
        (σ - 1) / ((σ - 1) ^ 2 + t ^ 2) + C_ζ * Real.log (|t| + 4) := fun σ t hσ1 hσ2 ↦ by
    have h := hζ_bd_full σ t hσ1 hσ2
    have hnn : 0 ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4,
        (RiemannZeta.zetaZeroOrder ρ : ℝ) *
          ((σ - ρ.re) / ‖((σ : ℂ) + (t : ℂ) * I) - ρ‖ ^ 2) :=
      sum_nonneg fun ρ hρ ↦ zeta_zero_sum_term_nonneg hσ1
        (RiemannZeta.mem_zetaZerosInClosedBall.mp hρ).2
    linarith
  set K : ℝ := 32 * C_ζ + 40 * C_L + 4
  have hK_ge : 76 ≤ K := by dsimp only [K]; linarith
  set c : ℝ := min c₀ (1 / (20 * K))
  have hc_pos : 0 < c := lt_min hc₀_pos (by positivity)
  have hc_le_c0 : c ≤ c₀ := min_le_left _ _
  have hc_le_K : c ≤ 1 / (20 * K) := min_le_right _ _
  refine ⟨c, hc_pos, fun {q} _ hq ↦ ?_⟩
  dsimp only
  have hlog_ge : ∀ s : ℂ, 1 - c / Real.log ((q : ℝ) * max 1 |s.im|) ≤ s.re →
      1 - 1 / (20 * K * Real.log ((q : ℝ) * max 1 |s.im|)) ≤ s.re := fun s hs ↦ by
    have hL_pos : 0 < Real.log ((q : ℝ) * max 1 |s.im|) := by
      linarith [one_le_log_q_mul_max hq s.im]
    have hdiv : c / Real.log ((q : ℝ) * max 1 |s.im|) ≤
        1 / (20 * K * Real.log ((q : ℝ) * max 1 |s.im|)) := by
      calc c / Real.log ((q : ℝ) * max 1 |s.im|)
          ≤ (1 / (20 * K)) / Real.log ((q : ℝ) * max 1 |s.im|) := by gcongr
        _ = 1 / (20 * K * Real.log ((q : ℝ) * max 1 |s.im|)) := by
            rw [div_div]
    linarith
  have hprinc_c : ∀ s : ℂ, s ≠ 1 → 1 - c / Real.log ((q : ℝ) * max 1 |s.im|) ≤ s.re →
      (1 : DirichletCharacter ℂ q).LFunction s ≠ 0 := fun s hs1 hre ↦ by
    have hL_pos : 0 < Real.log ((q : ℝ) * max 1 |s.im|) := by
      linarith [one_le_log_q_mul_max hq s.im]
    have hre0 : 1 - c₀ / Real.log ((q : ℝ) * max 1 |s.im|) ≤ s.re := by
      have : c / Real.log ((q : ℝ) * max 1 |s.im|) ≤ c₀ / Real.log ((q : ℝ) * max 1 |s.im|) :=
        div_le_div_of_nonneg_right hc_le_c0 hL_pos.le
      linarith
    exact hprinc hq s hs1 hre0
  have hpart1 : ∀ (χ : DirichletCharacter ℂ q) (s : ℂ),
      (s ≠ 1 ∧ 1 - c / Real.log ((q : ℝ) * max 1 |s.im|) ≤ s.re) →
      (χ = 1 ∨ χ ^ 2 ≠ 1 ∨ s.im ≠ 0) → χ.LFunction s ≠ 0 := by
    intro χ s ⟨hs1, hre⟩ hcond h0
    rcases hcond with rfl | hcomplex | him
    · exact hprinc_c s hs1 hre h0
    · have hne : χ ≠ 1 := fun h1 ↦ hcomplex (by simp [h1])
      have hlt := landau_341_exclude hCL hCζ hL_bd hζ_bd hq hne h0 (Or.inl hcomplex)
      linarith [hlog_ge s hre]
    · by_cases h1 : χ = 1
      · subst h1; exact hprinc_c s hs1 hre h0
      · by_cases hsq : χ ^ 2 = 1
        · rcases le_or_gt (1 / (2 * K * Real.log ((q : ℝ) * max 1 |s.im|))) |s.im| with hge | hlt
          · have hlt' := landau_341_exclude hCL hCζ hL_bd hζ_bd hq h1 h0 (Or.inr hge)
            linarith [hlog_ge s hre]
          · have hlt' := landau_real_small_im_exclude hCL hCζ hL_bd hζ_bd hq h1 hsq h0 him hlt
            linarith [hlog_ge s hre]
        · have hlt := landau_341_exclude hCL hCζ hL_bd hζ_bd hq h1 h0 (Or.inl hsq)
          linarith [hlog_ge s hre]
  have hpart3 : ∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ),
      (ρ ≠ 1 ∧ 1 - c / Real.log ((q : ℝ) * max 1 |ρ.im|) ≤ ρ.re) →
      χ.LFunction ρ = 0 →
      ρ.im = 0 ∧ ρ.re ∈ Set.Ico (1 - c / Real.log (q : ℝ)) 1 ∧
      χ ≠ 1 ∧ χ ^ 2 = 1 ∧ dirichletZeroOrder χ ρ = 1 := by
    intro χ ρ hmem h0
    have hne : χ ≠ 1 := fun h1 ↦ hpart1 χ ρ hmem (Or.inl h1) h0
    have hsq : χ ^ 2 = 1 := by
      by_contra hnsq; exact hpart1 χ ρ hmem (Or.inr (Or.inl hnsq)) h0
    have him : ρ.im = 0 := by
      by_contra hnim; exact hpart1 χ ρ hmem (Or.inr (Or.inr hnim)) h0
    have hre_q : 1 - c / Real.log (q : ℝ) ≤ ρ.re := by simpa [him] using hmem.2
    have hlt1 : ρ.re < 1 := by
      by_contra h1; push Not at h1
      exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) h1 h0
    have hre_K : 1 - 1 / (20 * K * Real.log (q : ℝ)) ≤ ρ.re := by
      simpa [him] using hlog_ge ρ hmem.2
    have hord := (landau_same_char_unique_simple hCL hCζ hL_bd hζ_bd hq hne).1 ρ h0 him hre_K
    exact ⟨him, ⟨hre_q, hlt1⟩, hne, hsq, hord⟩
  refine ⟨hpart1, ?_, hpart3⟩
  intro χ₁ χ₂ ρ₁ ρ₂ hmem₁ hmem₂ h0₁ h0₂
  obtain ⟨him₁, _, hne₁, hsq₁, _⟩ := hpart3 χ₁ ρ₁ hmem₁ h0₁
  obtain ⟨him₂, _, hne₂, hsq₂, _⟩ := hpart3 χ₂ ρ₂ hmem₂ h0₂
  have hre₁ : 1 - 1 / (20 * K * Real.log (q : ℝ)) ≤ ρ₁.re := by
    simpa [him₁] using hlog_ge ρ₁ hmem₁.2
  have hre₂ : 1 - 1 / (20 * K * Real.log (q : ℝ)) ≤ ρ₂.re := by
    simpa [him₂] using hlog_ge ρ₂ hmem₂.2
  have hχ_eq : χ₁ = χ₂ := by
    by_contra hneq
    exact landau_two_real_chars_exclude hCL hCζ hL_bd hζ_bd hq hne₁ hne₂ hsq₁ hsq₂ hneq
      h0₁ h0₂ him₁ him₂ ⟨hre₁, hre₂⟩
  subst hχ_eq
  exact ⟨rfl, (landau_same_char_unique_simple hCL hCζ hL_bd hζ_bd hq hne₁).2
    ρ₁ ρ₂ h0₁ h0₂ him₁ him₂ hre₁ hre₂⟩

private lemma analyticOrderNatAt_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (z₀ : ℂ)
    (han : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀)
    (hne : ∀ i ∈ s, analyticOrderAt (f i) z₀ ≠ ⊤) :
    analyticOrderNatAt (fun z ↦ ∏ i ∈ s, f i z) z₀ = ∑ i ∈ s, analyticOrderNatAt (f i) z₀ := by
  classical
  have haux : ∀ t : Finset ι, (∀ i ∈ t, AnalyticAt ℂ (f i) z₀) →
      (∀ i ∈ t, analyticOrderAt (f i) z₀ ≠ ⊤) →
      AnalyticAt ℂ (fun z ↦ ∏ i ∈ t, f i z) z₀ ∧
        analyticOrderAt (fun z ↦ ∏ i ∈ t, f i z) z₀ ≠ ⊤ ∧
        analyticOrderNatAt (fun z ↦ ∏ i ∈ t, f i z) z₀ =
          ∑ i ∈ t, analyticOrderNatAt (f i) z₀ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ _
      have h0 : analyticOrderAt (fun _ : ℂ ↦ (1 : ℂ)) z₀ = 0 :=
        (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.mpr one_ne_zero
      refine ⟨by simpa using analyticAt_const, by simp [h0], ?_⟩
      simp [analyticOrderNatAt, h0]
    | insert a u hau ih =>
      intro han_u hne_u
      have ha_an := han_u a (mem_insert_self a u)
      have ha_ne := hne_u a (mem_insert_self a u)
      obtain ⟨hu_an, hu_ne, hu_ord⟩ := ih
        (fun i hi ↦ han_u i (mem_insert_of_mem hi)) (fun i hi ↦ hne_u i (mem_insert_of_mem hi))
      have hfn : (fun z ↦ ∏ i ∈ insert a u, f i z) =
          (fun z ↦ f a z) * (fun z ↦ ∏ i ∈ u, f i z) := by ext z; simp [prod_insert hau]
      rw [hfn, analyticOrderAt_mul ha_an hu_an, analyticOrderNatAt_mul ha_an hu_an ha_ne hu_ne,
        hu_ord, sum_insert hau]
      exact ⟨ha_an.mul hu_an, WithTop.add_ne_top.mpr ⟨ha_ne, hu_ne⟩, rfl⟩
  exact (haux s han hne).2.2

/-- **Landau–Page zero-free theorem for the modulus product $Z_q(s)$**:
there exists an absolute constant `c > 0` such that for every `q ≥ 3`, in the region
`R_q := {s : ℂ | s ≠ 1 ∧ 1 - c / Real.log ((q : ℝ) * max 1 |s.im|) ≤ s.re}`:
1. `modProductLFunction q` has at most one zero `ρ ∈ R_q`.
2. If `ρ ∈ R_q` satisfies `modProductLFunction q ρ = 0`, then `ρ.im = 0`,
   `ρ.re ∈ Set.Ico (1 - c / Real.log q) 1`, `analyticOrderNatAt (modProductLFunction q) ρ = 1`
   (so `ρ` is a simple zero of `Z_q`), and there exists a unique `χ₁ : DirichletCharacter ℂ q`
   with `χ₁.LFunction ρ = 0`, satisfying `χ₁ ≠ 1`, `χ₁ ^ 2 = 1`, and
   `dirichletZeroOrder χ₁ ρ = 1`. -/
theorem exists_landauPage_modProductLFunction :
    ∃ c > (0 : ℝ), ∀ {q : ℕ} [NeZero q], 3 ≤ q →
      let R : Set ℂ := {s : ℂ | s ≠ 1 ∧ 1 - c / Real.log ((q : ℝ) * max 1 |s.im|) ≤ s.re}
      (∀ ρ₁ ρ₂ : ℂ, ρ₁ ∈ R → ρ₂ ∈ R →
        modProductLFunction q ρ₁ = 0 → modProductLFunction q ρ₂ = 0 → ρ₁ = ρ₂) ∧
      (∀ ρ : ℂ, ρ ∈ R → modProductLFunction q ρ = 0 →
        ρ.im = 0 ∧ ρ.re ∈ Set.Ico (1 - c / Real.log (q : ℝ)) 1 ∧
        analyticOrderNatAt (modProductLFunction q) ρ = 1 ∧
        ∃! χ₁ : DirichletCharacter ℂ q,
          χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1 ∧ χ₁.LFunction ρ = 0 ∧ dirichletZeroOrder χ₁ ρ = 1) := by
  obtain ⟨c, hc, hLP⟩ := exists_landauPage_zero_free
  refine ⟨c, hc, fun {q} _ hq ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hLP hq
  dsimp only at h1 h2 h3 ⊢
  constructor
  · intro ρ₁ ρ₂ hmem₁ hmem₂ hz₁ hz₂
    rw [modProductLFunction_def, Finset.prod_eq_zero_iff] at hz₁ hz₂
    obtain ⟨χ₁, _, hχ₁⟩ := hz₁; obtain ⟨χ₂, _, hχ₂⟩ := hz₂
    exact (h2 χ₁ χ₂ ρ₁ ρ₂ hmem₁ hmem₂ hχ₁ hχ₂).2
  · intro ρ hmem hz
    rw [modProductLFunction_def, Finset.prod_eq_zero_iff] at hz
    obtain ⟨χ₁, _, hχ₁⟩ := hz
    obtain ⟨him, hre, hne₁, hsq₁, hord₁⟩ := h3 χ₁ ρ hmem hχ₁
    have huniq_χ : ∀ χ : DirichletCharacter ℂ q, χ.LFunction ρ = 0 → χ = χ₁ :=
      fun χ hχ ↦ (h2 χ χ₁ ρ ρ hmem hmem hχ hχ₁).1
    have hord_Z : analyticOrderNatAt (modProductLFunction q) ρ = 1 := by
      have han : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
          AnalyticAt ℂ χ.LFunction ρ := fun χ _ ↦
        (DifferentiableOn.analyticOnNhd (fun z hz ↦
          (differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt)
          isOpen_compl_singleton) ρ hmem.1
      have hne_top : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
          analyticOrderAt χ.LFunction ρ ≠ ⊤ := fun χ _ ↦ by
        by_cases hχ1 : χ = 1
        · subst hχ1
          rw [(han 1 (mem_univ _)).analyticOrderAt_eq_zero.mpr (h1 1 ρ hmem (Or.inl rfl))]; simp
        · exact analyticOrderAt_LFunction_ne_top hχ1 ρ
      change analyticOrderNatAt (fun z ↦ ∏ χ : DirichletCharacter ℂ q, χ.LFunction z) ρ = 1
      rw [analyticOrderNatAt_finset_prod Finset.univ
        (fun χ : DirichletCharacter ℂ q ↦ χ.LFunction) ρ han hne_top,
        Finset.sum_eq_single χ₁ (fun χ _ hneχ ↦ by
          rw [analyticOrderNatAt, (han χ (mem_univ _)).analyticOrderAt_eq_zero.mpr
            (fun h0 ↦ hneχ (huniq_χ χ h0))]; rfl) (fun h ↦ absurd (Finset.mem_univ χ₁) h)]
      exact hord₁
    refine ⟨him, hre, hord_Z, χ₁, ⟨hne₁, hsq₁, hχ₁, hord₁⟩, fun χ hχ ↦ huniq_χ χ hχ.2.2.1⟩

/-! ### Section 4: Siegel's theorem and upper bounds on $\eta$ -/
private lemma exists_siegel_LFunction_one_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q),
      ψ.IsPrimitive → ψ ^ 2 = 1 → ψ ≠ 1 →
      C * (q : ℝ) ^ (-ε) ≤ ‖ψ.LFunction 1‖ := by
  obtain ⟨C, hC, hBS⟩ :=
    TauCeti.Multiquadratic.exists_pos_mul_rpow_le_norm_LFunction_one_fundamentalDiscriminantChar hε
  refine ⟨C, hC, fun {q} _ ψ hprim hsq hne ↦ ?_⟩
  have hquad : ψ.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr hsq
  set D : ℤ := ψ.associatedFundamentalDiscr
  have hD : D.IsFundamentalDiscr := isFundamentalDiscr_associatedFundamentalDiscr hprim hquad
  have habs : D.natAbs = q := natAbs_associatedFundamentalDiscr ψ
  have hD_ne1 : D ≠ 1 := fun h1 ↦ hne (level_one' ψ (by rw [← habs, h1]; rfl))
  let _ : NeZero D.natAbs := hD.neZero_natAbs
  have hL_eq : ψ.LFunction 1 =
      (TauCeti.Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 1 := by
    have haux : ∀ (m : ℕ) [NeZero m] (_ : m = q) (φ : DirichletCharacter ℂ m),
        (∀ n : ℤ, ψ (n : ZMod q) = φ (n : ZMod m)) → ψ.LFunction 1 = φ.LFunction 1 := by
      rintro m _ rfl φ hφ
      have : ψ = φ := MulChar.ext' fun x ↦ by
        obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x; exact hφ n
      subst this; rfl
    exact haux D.natAbs habs _ fun n ↦ by
      rw [apply_intCast_eq_kroneckerSym hprim hquad n,
        TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
        TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast]
  rw [hL_eq, ← habs]; exact hBS D hD hD_ne1

/-- **Siegel's Theorem (1935)** for real nonprincipal Dirichlet characters:
for every `ε > 0`, there exists an ineffective constant `c > 0` such that for every modulus
`q : ℕ` (`[NeZero q]`), every real (`χ ^ 2 = 1`) nonprincipal (`χ ≠ 1`) character
`χ : DirichletCharacter ℂ q`, and every real `σ : ℝ` with `1 - c * (q : ℝ) ^ (-ε) < σ`, we have
`χ.LFunction (σ : ℂ) ≠ 0`. -/
theorem exists_siegel_zero_free {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ^ 2 = 1 → χ ≠ 1 → ∀ {σ : ℝ}, 1 - c * (q : ℝ) ^ (-ε) < σ →
        χ.LFunction (σ : ℂ) ≠ 0 := by
  obtain ⟨C₁, hC₁, hL1⟩ := exists_siegel_LFunction_one_lower (ε := ε / 2) (by positivity)
  set A : ℝ := 32 * (1 + 4 / ε) ^ 2
  have hA_pos : 0 < A := by positivity
  set c : ℝ := min (1 / (4 * (1 + 1 / ε))) (C₁ / A)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc_pos, fun {q} _ χ hsq hne {σ} hσ h0 ↦ ?_⟩
  by_cases hσ1 : 1 ≤ σ
  · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) (by simpa using hσ1) h0
  push Not at hσ1
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hd_le_q : χ.conductor ≤ q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hψ_prim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hψ_ne : χ.primitiveCharacter ≠ 1 := ne_one_primitiveCharacter hne
  have hψ_sq : χ.primitiveCharacter ^ 2 = 1 := sq_primitiveCharacter_eq_one hsq
  have hd3 : 3 ≤ χ.conductor := three_le_level_of_ne_one_dirichlet_bounds hψ_ne
  have hd2 : 2 ≤ χ.conductor := by omega
  have hd_ge1 : (1 : ℝ) ≤ χ.conductor := by exact_mod_cast (by omega : 1 ≤ χ.conductor)
  have hd_pos : (0 : ℝ) < χ.conductor := by linarith
  have hq_pow_le : (q : ℝ) ^ (-ε) ≤ (χ.conductor : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_nonpos hd_pos (by exact_mod_cast hd_le_q) (by linarith)
  have hσ_d : 1 - c * (χ.conductor : ℝ) ^ (-ε) < σ := by
    have := mul_le_mul_of_nonneg_left hq_pow_le hc_pos.le; linarith
  have hlogd_le := NumberField.BrauerSiegel.one_add_log_le_mul_rpow hε hd_ge1
  have hσ_lo : 1 - 1 / (4 * (1 + Real.log χ.conductor)) ≤ σ := by
    have h1 : c * (χ.conductor : ℝ) ^ (-ε) ≤ 1 / (4 * (1 + Real.log χ.conductor)) :=
      calc c * (χ.conductor : ℝ) ^ (-ε)
          ≤ (1 / (4 * (1 + 1 / ε))) * (χ.conductor : ℝ) ^ (-ε) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hd_pos.le _)
        _ = 1 / (4 * ((1 + 1 / ε) * (χ.conductor : ℝ) ^ ε)) := by
            rw [Real.rpow_neg hd_pos.le]
            field_simp [(Real.rpow_pos_of_pos hd_pos ε).ne']
        _ ≤ 1 / (4 * (1 + Real.log χ.conductor)) :=
            div_le_div_of_nonneg_left zero_le_one (by linarith [Real.log_nonneg hd_ge1])
              (by linarith)
    linarith
  have hσ_pos : 0 < σ := by
    have : 1 / (4 * (1 + Real.log χ.conductor)) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [Real.log_nonneg hd_ge1])
    linarith
  have hψ0 : χ.primitiveCharacter.LFunction (σ : ℂ) = 0 :=
    (LFunction_eq_zero_iff_primitiveCharacter hne (by simpa using hσ_pos)).mp h0
  have hM_bound : ∀ t ∈ Icc σ 1,
      ‖deriv (fun x : ℝ ↦ χ.primitiveCharacter.LFunction (x : ℂ)) t‖ ≤
        32 * (1 + Real.log χ.conductor) ^ 2 := fun t ht ↦ by
    have hhd : HasDerivAt (fun x : ℝ ↦ χ.primitiveCharacter.LFunction (x : ℂ))
        (deriv χ.primitiveCharacter.LFunction (t : ℂ)) t := by
      simpa using (differentiable_LFunction hψ_ne (t : ℂ)).hasDerivAt.comp_ofReal
    rw [hhd.deriv]
    exact NumberField.BrauerSiegel.norm_deriv_LFunction_le hd2 hψ_ne (hσ_lo.trans ht.1) ht.2
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc σ 1)
    (fun t _ ↦ (differentiable_LFunction hψ_ne (t : ℂ)).hasDerivAt.comp_ofReal.differentiableAt)
    hM_bound (convex_Icc σ 1) (left_mem_Icc.mpr hσ1.le) (right_mem_Icc.mpr hσ1.le)
  rw [Complex.ofReal_one, hψ0, sub_zero, Real.norm_eq_abs, abs_of_pos (by linarith)] at hmvt
  have hlogd_4 : 1 + Real.log χ.conductor ≤ (1 + 4 / ε) * (χ.conductor : ℝ) ^ (ε / 4) := by
    simpa [one_div_div] using
      NumberField.BrauerSiegel.one_add_log_le_mul_rpow (a := ε / 4) (by positivity) hd_ge1
  have hM_le : 32 * (1 + Real.log χ.conductor) ^ 2 ≤ A * (χ.conductor : ℝ) ^ (ε / 2) := by
    have hsq_le : (1 + Real.log χ.conductor) ^ 2 ≤ (1 + 4 / ε) ^ 2 * (χ.conductor : ℝ) ^ (ε / 2) :=
      calc (1 + Real.log χ.conductor) ^ 2
          ≤ ((1 + 4 / ε) * (χ.conductor : ℝ) ^ (ε / 4)) ^ 2 :=
            pow_le_pow_left₀ (by linarith [Real.log_nonneg hd_ge1]) hlogd_4 2
        _ = (1 + 4 / ε) ^ 2 * ((χ.conductor : ℝ) ^ (ε / 4)) ^ 2 := by ring
        _ = (1 + 4 / ε) ^ 2 * (χ.conductor : ℝ) ^ (ε / 2) := by
            rw [← Real.rpow_natCast ((χ.conductor : ℝ) ^ (ε / 4)) 2, ← Real.rpow_mul hd_pos.le]
            congr 2; ring
    dsimp only [A]; nlinarith
  have hL1_lb := hL1 χ.primitiveCharacter hψ_prim hψ_sq hψ_ne
  have h1mσ_lt : 1 - σ < (C₁ / A) * (χ.conductor : ℝ) ^ (-ε) := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / (4 * (1 + 1 / ε))) (C₁ / A))
      (Real.rpow_nonneg hd_pos.le (-ε))
    linarith
  have hprod_lt :
      A * (χ.conductor : ℝ) ^ (ε / 2) * (1 - σ) < C₁ * (χ.conductor : ℝ) ^ (-(ε / 2)) := by
    refine (mul_lt_mul_of_pos_left h1mσ_lt
      (by positivity : 0 < A * (χ.conductor : ℝ) ^ (ε / 2))).trans_eq ?_
    have hexp : (χ.conductor : ℝ) ^ (ε / 2) * (χ.conductor : ℝ) ^ (-ε) =
        (χ.conductor : ℝ) ^ (-(ε / 2)) := by rw [← Real.rpow_add hd_pos]; congr 1; ring
    calc A * (χ.conductor : ℝ) ^ (ε / 2) * (C₁ / A * (χ.conductor : ℝ) ^ (-ε))
        = (A * (C₁ / A)) * ((χ.conductor : ℝ) ^ (ε / 2) * (χ.conductor : ℝ) ^ (-ε)) := by ring
      _ = C₁ * (χ.conductor : ℝ) ^ (-(ε / 2)) := by rw [mul_div_cancel₀ _ hA_pos.ne', hexp]
  linarith [hL1_lb.trans (hmvt.trans (mul_le_mul_of_nonneg_right hM_le (by linarith)))]

/-- **Siegel's upper bound on the Landau–Siegel parameter $\eta$**:
for every `ε > 0`, there exists `C > 0` such that if `q ≥ 3`, `χ : DirichletCharacter ℂ q` is real
and nonprincipal, `η > 0`, and `1 - 1 / (η * Real.log q)` is a zero of `χ.LFunction`, then
`η ≤ C * (q : ℝ) ^ ε`. -/
theorem exists_siegel_eta_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {q : ℕ} [NeZero q], 3 ≤ q →
      ∀ (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 → χ ≠ 1 →
        ∀ {η : ℝ}, 0 < η →
          χ.LFunction ((1 - 1 / (η * Real.log (q : ℝ)) : ℝ) : ℂ) = 0 →
          η ≤ C * (q : ℝ) ^ ε := by
  obtain ⟨c, hc, hsiegel⟩ := exists_siegel_zero_free hε
  refine ⟨1 / c, by positivity, fun {q} _ hq χ hsq hne {η} hη hzero ↦ ?_⟩
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (q : ℝ) := by simpa using one_le_log_q_mul_max hq 0
  have hle : 1 - 1 / (η * Real.log (q : ℝ)) ≤ 1 - c * (q : ℝ) ^ (-ε) := by
    by_contra hgt; push Not at hgt; exact hsiegel χ hsq hne hgt hzero
  have h2 : c * (q : ℝ) ^ (-ε) * (η * Real.log (q : ℝ)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (by linarith)
  have h3 : c * (q : ℝ) ^ (-ε) * η ≤ 1 := by
    have : 0 ≤ c * (q : ℝ) ^ (-ε) := by positivity
    nlinarith
  refine ((le_div_iff₀' (by positivity)).mpr h3).trans_eq ?_
  rw [Real.rpow_neg hq_pos.le]; field_simp [hc.ne', (Real.rpow_pos_of_pos hq_pos ε).ne']

/-- **Linear Siegel bound on $\eta$** (`ε = 1`): there exists `C > 0` such that any real zero
`1 - 1 / (η * Real.log q)` (`η > 0`) of a real nonprincipal character modulo `q ≥ 3` satisfies
`η ≤ C * q`. -/
theorem exists_siegel_eta_le_mul_level :
    ∃ C > (0 : ℝ), ∀ {q : ℕ} [NeZero q], 3 ≤ q →
      ∀ (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 → χ ≠ 1 →
        ∀ {η : ℝ}, 0 < η →
          χ.LFunction ((1 - 1 / (η * Real.log (q : ℝ)) : ℝ) : ℂ) = 0 → η ≤ C * (q : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_siegel_eta_le (ε := 1) zero_lt_one
  exact ⟨C, hC, fun {_} _ hq χ hsq hne {_} hη h0 ↦ by
    simpa [Real.rpow_one] using h hq χ hsq hne hη h0⟩

/-- **Square-root Siegel bound on $\eta$** (`ε = 1 / 2`): there exists `C > 0` such that any real
zero `1 - 1 / (η * Real.log q)` (`η > 0`) of a real nonprincipal character modulo `q ≥ 3` satisfies
`η ≤ C * Real.sqrt q`. -/
theorem exists_siegel_eta_le_mul_sqrt :
    ∃ C > (0 : ℝ), ∀ {q : ℕ} [NeZero q], 3 ≤ q →
      ∀ (χ : DirichletCharacter ℂ q), χ ^ 2 = 1 → χ ≠ 1 →
        ∀ {η : ℝ}, 0 < η →
          χ.LFunction ((1 - 1 / (η * Real.log (q : ℝ)) : ℝ) : ℂ) = 0 →
          η ≤ C * Real.sqrt (q : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_siegel_eta_le (ε := 1 / 2) (by norm_num)
  exact ⟨C, hC, fun {_} _ hq χ hsq hne {_} hη h0 ↦ by
    simpa [Real.sqrt_eq_rpow] using h hq χ hsq hne hη h0⟩

/-- Concrete `q = 3` non-vacuity witness: a real primitive nonprincipal character modulo `3`. -/
theorem exists_real_primitive_nonprincipal_mod_three :
    ∃ χ : DirichletCharacter ℂ 3, χ.IsPrimitive ∧ χ ^ 2 = 1 ∧ χ ≠ 1 := by
  obtain ⟨χ, hprim, hquad, _, _, _⟩ := witness_primitive_quadratic_neg_three
  exact ⟨χ, hprim, MulChar.isQuadratic_iff_sq_eq_one.mp hquad, fun h1 ↦ by
    have h3 : (3 : ℕ) = 1 := by rw [← (isPrimitive_def χ).mp hprim, h1, conductor_one]
    omega⟩

end DirichletCharacter
