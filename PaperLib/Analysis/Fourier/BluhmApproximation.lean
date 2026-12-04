/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.BluhmPrimeKernel

import TauCeti.Analysis.Fourier.Decay

/-!
# Bluhm's Prime-Averaged Fourier Approximation Lemma

This module proves Bluhm's uniform Fourier approximation theorem
(`Fourier.norm_fourier_mul_bluhmPrimeKernel_sub_le`) for the prime-averaged `1`-periodic kernel
`Fourier.bluhmPrimeKernel` constructed in `PaperLib.Analysis.Fourier.BluhmPrimeKernel`:

For every `ψ ∈ C₀²(ℝ, ℂ)`, `k : ℕ`, and `δ > 0`, there exists `M₀ : ℕ` such that for all `M ≥ M₀`
and all `ξ : ℝ`,
`‖𝓕 (fun x ↦ ψ x * bluhmPrimeKernel M k x) ξ - 𝓕 ψ ξ‖ ≤ δ * bluhmTheta k ξ`.

## Main declarations

* `Fourier.norm_fourier_mul_bluhmPrimeKernel_sub_le`: uniform Fourier approximation of `ψ ∈ C₀²`
  by `ψ * bluhmPrimeKernel M k` with error envelope `δ * bluhmTheta k ξ`.
-/

public section

open Filter MeasureTheory Set
open scoped FourierTransform Topology

namespace Fourier

private lemma fourier_bound_of_contDiff_two {ψ : ℝ → ℂ} (hψ_smooth : ContDiff ℝ 2 ψ)
    (hψ_supp : HasCompactSupport ψ) :
    ∃ Cψ : ℝ, 0 < Cψ ∧ ∀ w : ℝ, (1 + |w|) ^ 2 * ‖𝓕 ψ w‖ ≤ Cψ := by
  have hbound : ∀ p ≤ 2, ∃ Cp : ℝ, ∀ x : ℝ, ‖iteratedFDeriv ℝ p ψ x‖ ≤ Cp := fun p hp ↦ by
    have hcont : Continuous (iteratedFDeriv ℝ p ψ) :=
      hψ_smooth.continuous_iteratedFDeriv (by exact_mod_cast hp)
    obtain ⟨Cp, hCp⟩ := hψ_supp.isCompact.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max Cp 0, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport ψ
    · exact (hCp x hx).trans (le_max_left _ _)
    · rw [Function.notMem_support.mp fun h ↦ hx (support_iteratedFDeriv_subset p h), norm_zero]
      exact le_max_right _ _
  obtain ⟨C0, hC0⟩ := hbound 0 (by omega)
  obtain ⟨C1, hC1⟩ := hbound 1 (by omega)
  obtain ⟨C2, hC2⟩ := hbound 2 le_rfl
  let C : ℝ := max 1 (max C0 (max C1 C2))
  have hC : ∀ p ≤ 2, ∀ x : ℝ, ‖iteratedFDeriv ℝ p ψ x‖ ≤ C := fun p hp x ↦ by
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
    · exact (hC0 x).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hC1 x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hC2 x).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨max (2 ^ 2 * (C * volume.real (tsupport ψ))) 1, by positivity, fun w ↦ ?_⟩
  have htau := TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hψ_smooth
    hψ_supp.isCompact.measure_lt_top.ne Subset.rfl hC w
  rw [Real.norm_eq_abs] at htau
  exact htau.trans (le_max_left _ _)

private lemma bluhmGeneratorFourier_le_one (w : ℝ) : bluhmGeneratorFourier w ≤ 1 := by
  have hnorm : ‖(bluhmGeneratorFourier w : ℂ)‖ ≤ ∫ x : ℝ, ‖(bluhmGenerator x : ℂ)‖ := by
    rw [ofReal_bluhmGeneratorFourier]; exact Real.norm_fourier_le_integral_norm _ w
  have hint : ∫ x : ℝ, ‖(bluhmGenerator x : ℂ)‖ = 1 := by
    simp_rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bluhmGenerator_nonneg _)]
    exact integral_bluhmGenerator
  rw [hint, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bluhmGeneratorFourier_nonneg w)]
    at hnorm
  exact hnorm

private lemma fourier_mul_bluhmPrimeKernel_sub_norm_le {ψ : ℝ → ℂ} (hψ_smooth : ContDiff ℝ 2 ψ)
    (hψ_supp : HasCompactSupport ψ) {M k : ℕ} (hM : 1 ≤ M) (ξ : ℝ) :
    ‖𝓕 (fun x : ℝ ↦ ψ x * (bluhmPrimeKernel M k x : ℂ)) ξ - 𝓕 ψ ξ‖ ≤
      ((primeInterval M).card : ℝ)⁻¹ *
        ∑ p ∈ primeInterval M, ∑' r : ℤ,
          if r = 0 then 0 else
            bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖ := by
  have hψ_cont : Continuous ψ := hψ_smooth.continuous
  have hcard_pos : 0 < (primeInterval M).card := card_primeInterval_pos hM
  have hcard_ne : ((primeInterval M).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  let F : {p // p ∈ primeInterval M} × ℤ → ℝ → ℂ := fun q x ↦
    if q.2 = 0 then 0 else
      ((primeInterval M).card : ℂ)⁻¹ *
        (bluhmGeneratorFourier (bluhmPrimeScale q.1.1 k * q.2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (q.1.1 : ℝ) * (q.2 : ℝ) * x)
  let term : {p // p ∈ primeInterval M} × ℤ → ℝ → ℂ := fun q x ↦
    (𝐞 (-inner ℝ x ξ) • ψ x) * F q x
  have hF_sub : ∀ x : ℝ, HasSum (fun q ↦ F q x) ((bluhmPrimeKernel M k x : ℂ) - 1) := by
    intro x
    let F₀ : {p // p ∈ primeInterval M} × ℤ → ℂ :=
      fun q ↦ if q.2 = 0 then ((primeInterval M).card : ℂ)⁻¹ else 0
    have hF₀ : HasSum F₀ 1 := by
      have hinj : Function.Injective (fun p : {p // p ∈ primeInterval M} ↦ (p, (0 : ℤ))) :=
        fun _ _ h ↦ (Prod.mk.inj h).1
      have h0 : HasSum (fun p : {p // p ∈ primeInterval M} ↦ F₀ (p, (0 : ℤ))) 1 := by
        have hsum1 : (∑ _p : {p // p ∈ primeInterval M}, ((primeInterval M).card : ℂ)⁻¹) = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            mul_inv_cancel₀ hcard_ne]
        simpa [F₀, hsum1] using hsum1 ▸
          hasSum_fintype (fun p : {p // p ∈ primeInterval M} ↦ F₀ (p, (0 : ℤ)))
      exact (hinj.hasSum_iff fun q hq ↦ by
        have hq0 : q.2 ≠ 0 := fun heq ↦ hq ⟨q.1, by ext <;> simp [heq]⟩
        simp [F₀, hq0]).mp h0
    convert (hasSum_bluhmPrimeKernel_fourier (k := k) hM x).sub hF₀ using 1
    ext q
    by_cases hq : q.2 = 0
    · simp [F, F₀, hq, bluhmGeneratorFourier_zero]
    · simp [F, F₀, hq]
  have hcont_exp : Continuous (fun x : ℝ ↦ (𝐞 (-inner ℝ x ξ) : ℂ)) := by
    simp_rw [Real.fourierChar_apply]
    fun_prop
  have hterm_int : ∀ q : {p // p ∈ primeInterval M} × ℤ, Integrable (term q) := fun q ↦ by
    by_cases hq : q.2 = 0
    · simp [term, F, hq]
    · have hcont : Continuous (term q) := by
        dsimp [term, F]
        simp only [hq, ↓reduceIte, Circle.smul_def]
        exact (hcont_exp.mul hψ_cont).mul (by fun_prop)
      exact hcont.integrable_of_hasCompactSupport
        (hψ_supp.mono fun x hx h0 ↦ hx (by simp [term, h0]))
  have hnorm_exp : ∀ (p : ℕ) (r : ℤ) (x : ℝ),
      ‖Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (r : ℂ) * (x : ℂ))‖ = 1 := fun p r x ↦ by
    rw [show (2 * Real.pi * Complex.I * (p : ℂ) * (r : ℂ) * (x : ℂ) : ℂ) =
        ((2 * Real.pi * p * r * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hterm_int_norm : ∀ q : {p // p ∈ primeInterval M} × ℤ,
      ∫ x : ℝ, ‖term q x‖ =
        (if q.2 = 0 then 0 else ((primeInterval M).card : ℝ)⁻¹ *
          bluhmGeneratorFourier (bluhmPrimeScale q.1.1 k * q.2)) * ∫ x : ℝ, ‖ψ x‖ := by
    intro q
    by_cases hq : q.2 = 0
    · simp [term, F, hq]
    · have hfn : (fun x : ℝ ↦ ‖term q x‖) = fun x : ℝ ↦
          (((primeInterval M).card : ℝ)⁻¹ *
            bluhmGeneratorFourier (bluhmPrimeScale q.1.1 k * q.2)) * ‖ψ x‖ := by
        ext x
        have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (q.1.1 : ℝ) * (q.2 : ℝ) * x)‖ = 1 := by
          simpa using hnorm_exp q.1.1 q.2 x
        simp only [term, F, hq, ↓reduceIte, norm_mul, Circle.norm_smul, norm_inv,
          Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (bluhmGeneratorFourier_nonneg _)]
        rw [h1, mul_one]; ring
      rw [hfn, integral_const_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hq]
  have hpiece_summable : ∀ i : {p // p ∈ primeInterval M},
      Summable (fun q : {p // p ∈ primeInterval M} × ℤ ↦
        if q.1 = i then ∫ x : ℝ, ‖term q x‖ else 0) := fun i ↦ by
    have hi2 : 2 ≤ i.1 := (mem_primeInterval.mp i.2).2.2.two_le
    have hbase : Summable (fun r : ℤ ↦ ∫ x : ℝ, ‖term (i, r) x‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun r ↦ ?_) ((summable_bluhmGeneratorFourier_mul_int
          (bluhmPrimeScale_pos (k := k) hi2)).mul_left (((primeInterval M).card : ℝ)⁻¹)
          |>.mul_right (∫ x : ℝ, ‖ψ x‖))
      rw [hterm_int_norm]; dsimp only
      by_cases hr : r = 0
      · simp only [hr, ↓reduceIte, zero_mul]
        exact mul_nonneg (mul_nonneg (by positivity) (bluhmGeneratorFourier_nonneg _))
          (integral_nonneg fun _ ↦ norm_nonneg _)
      · simp only [hr, ↓reduceIte, le_rfl]
    refine (Function.Injective.summable_iff (g := fun r : ℤ ↦ (i, r))
      (fun _ _ h ↦ (Prod.mk.inj h).2)
      (fun q hq ↦ by simp [show q.1 ≠ i from fun h ↦ hq ⟨q.2, by ext <;> simp [h]⟩])).mp ?_
    convert hbase using 1; ext r; simp
  have hterm_sum : Summable (fun q : {p // p ∈ primeInterval M} × ℤ ↦ ∫ x : ℝ, ‖term q x‖) := by
    convert summable_sum (s := (Finset.univ : Finset {p // p ∈ primeInterval M}))
      (fun i _ ↦ hpiece_summable i) using 1
    ext q; simp
  have htsum_eq : ∀ x : ℝ, ∑' q, term q x =
      𝐞 (-inner ℝ x ξ) • (ψ x * (bluhmPrimeKernel M k x : ℂ)) - 𝐞 (-inner ℝ x ξ) • ψ x := by
    intro x
    have hmul := (hF_sub x).mul_left (𝐞 (-inner ℝ x ξ) • ψ x)
    rw [hmul.tsum_eq]
    simp only [Circle.smul_def, smul_eq_mul]; ring
  have hkern_int :
      Integrable (fun x : ℝ ↦ 𝐞 (-inner ℝ x ξ) • (ψ x * (bluhmPrimeKernel M k x : ℂ))) := by
    have hcont :
        Continuous fun x : ℝ ↦ 𝐞 (-inner ℝ x ξ) • (ψ x * (bluhmPrimeKernel M k x : ℂ)) := by
      simp_rw [Circle.smul_def]
      exact hcont_exp.mul (hψ_cont.mul (Complex.continuous_ofReal.comp
        (continuous_bluhmPrimeKernel M k)))
    exact hcont.integrable_of_hasCompactSupport
      (hψ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hpsi_int : Integrable (fun x : ℝ ↦ 𝐞 (-inner ℝ x ξ) • ψ x) := by
    have hcont : Continuous fun x : ℝ ↦ 𝐞 (-inner ℝ x ξ) • ψ x := by
      simp_rw [Circle.smul_def]
      exact hcont_exp.mul hψ_cont
    exact hcont.integrable_of_hasCompactSupport
      (hψ_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hF_diff : 𝓕 (fun x : ℝ ↦ ψ x * (bluhmPrimeKernel M k x : ℂ)) ξ - 𝓕 ψ ξ =
      ∑' q : {p // p ∈ primeInterval M} × ℤ, ∫ x : ℝ, term q x := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_sub hkern_int hpsi_int, ← funext htsum_eq]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hterm_sum).symm
  have hterm_fourier : ∀ q : {p // p ∈ primeInterval M} × ℤ,
      ∫ x : ℝ, term q x =
        if q.2 = 0 then 0 else
          ((primeInterval M).card : ℂ)⁻¹ *
            (bluhmGeneratorFourier (bluhmPrimeScale q.1.1 k * q.2) : ℂ) *
            𝓕 ψ (ξ - (q.1.1 : ℝ) * q.2) := fun q ↦ by
    by_cases hq : q.2 = 0
    · simp [term, F, hq]
    · simp only [term, F, hq, ↓reduceIte]
      have hpull : (fun x : ℝ ↦ (𝐞 (-inner ℝ x ξ) • ψ x) *
            (((primeInterval M).card : ℂ)⁻¹ *
              (bluhmGeneratorFourier (bluhmPrimeScale q.1.1 k * q.2) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (q.1.1 : ℝ) * (q.2 : ℝ) * x))) =
          fun x : ℝ ↦ (((primeInterval M).card : ℂ)⁻¹ *
            (bluhmGeneratorFourier (bluhmPrimeScale q.1.1 k * q.2) : ℂ)) *
            (𝐞 (-inner ℝ x (ξ - (q.1.1 : ℝ) * q.2)) • ψ x) := by
        ext x
        simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply,
          conj_trivial]
        have hexp :
            Complex.exp (↑(2 * Real.pi * -(ξ * x)) * Complex.I) *
                Complex.exp (2 * Real.pi * Complex.I * (q.1.1 : ℝ) * (q.2 : ℝ) * x) =
              Complex.exp (↑(2 * Real.pi * -((ξ - (q.1.1 : ℝ) * q.2) * x)) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc (Complex.exp (↑(2 * Real.pi * -(ξ * x)) * Complex.I) * ψ x) *
              (((primeInterval M).card : ℂ)⁻¹ *
                (bluhmGeneratorFourier (bluhmPrimeScale q.1.1 k * q.2) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (q.1.1 : ℝ) * (q.2 : ℝ) * x))
            = (((primeInterval M).card : ℂ)⁻¹ *
                (bluhmGeneratorFourier (bluhmPrimeScale q.1.1 k * q.2) : ℂ)) *
                ((Complex.exp (↑(2 * Real.pi * -(ξ * x)) * Complex.I) *
                  Complex.exp (2 * Real.pi * Complex.I * (q.1.1 : ℝ) * (q.2 : ℝ) * x)) * ψ x) := by
                ring
          _ = _ := by rw [hexp]
      rw [hpull, integral_const_mul, ← Real.fourier_eq, mul_assoc]
  obtain ⟨Cψ, _, hCψ⟩ := fourier_bound_of_contDiff_two hψ_smooth hψ_supp
  let g : {p // p ∈ primeInterval M} × ℤ → ℝ := fun q ↦
    if q.2 = 0 then 0 else
      ((primeInterval M).card : ℝ)⁻¹ *
        bluhmGeneratorFourier (bluhmPrimeScale q.1.1 k * q.2) * ‖𝓕 ψ (ξ - (q.1.1 : ℝ) * q.2)‖
  have hpiece_g : ∀ i : {p // p ∈ primeInterval M},
      Summable (fun q : {p // p ∈ primeInterval M} × ℤ ↦ if q.1 = i then g q else 0) := fun i ↦ by
    have hi2 : 2 ≤ i.1 := (mem_primeInterval.mp i.2).2.2.two_le
    have hbase : Summable (fun r : ℤ ↦ g (i, r)) := by
      refine Summable.of_nonneg_of_le (fun r ↦ by
        dsimp [g]; split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (by positivity) (bluhmGeneratorFourier_nonneg _))
            (norm_nonneg _)) (fun r ↦ ?_)
        (((summable_bluhmGeneratorFourier_mul_int (bluhmPrimeScale_pos (k := k) hi2)).mul_left
          (((primeInterval M).card : ℝ)⁻¹)).mul_right Cψ)
      dsimp [g]; split_ifs
      · exact mul_nonneg (mul_nonneg (by positivity) (bluhmGeneratorFourier_nonneg _))
          (by linarith [hCψ 0, sq_nonneg (1 + |(0 : ℝ)|), norm_nonneg (𝓕 ψ 0)])
      · have hsq : 1 ≤ (1 + |ξ - (i.1 : ℝ) * r|) ^ 2 := by
          nlinarith [abs_nonneg (ξ - (i.1 : ℝ) * r)]
        have hF : ‖𝓕 ψ (ξ - (i.1 : ℝ) * r)‖ ≤ Cψ :=
          (le_mul_of_one_le_left (norm_nonneg _) hsq).trans (hCψ _)
        exact mul_le_mul_of_nonneg_left hF
          (mul_nonneg (by positivity) (bluhmGeneratorFourier_nonneg _))
    refine (Function.Injective.summable_iff (g := fun r : ℤ ↦ (i, r))
      (fun _ _ h ↦ (Prod.mk.inj h).2)
      (fun q hq ↦ by simp [show q.1 ≠ i from fun h ↦ hq ⟨q.2, by ext <;> simp [h]⟩])).mp ?_
    convert hbase using 1; ext r; simp
  have hg_sum : Summable g := by
    convert summable_sum (s := (Finset.univ : Finset {p // p ∈ primeInterval M}))
      (fun i _ ↦ hpiece_g i) using 1
    ext q; simp
  have hnorm_le : ∀ q, ‖∫ x : ℝ, term q x‖ ≤ g q := fun q ↦ by
    rw [hterm_fourier]; dsimp [g]; split_ifs
    · simp
    · simp only [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (bluhmGeneratorFourier_nonneg _)]
      exact le_rfl
  have htsum_eq_sum : ∑' q, g q =
      ((primeInterval M).card : ℝ)⁻¹ * ∑ p ∈ primeInterval M, ∑' r : ℤ,
        if r = 0 then 0 else
          bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖ := by
    have hhas := hasSum_sum (s := Finset.univ) fun i _ ↦ (hpiece_g i).hasSum
    have hfun : (fun q : {p // p ∈ primeInterval M} × ℤ ↦
        ∑ i : {p // p ∈ primeInterval M}, if q.1 = i then g q else 0) = g := by
      ext q; simp
    rw [hfun] at hhas
    rw [hhas.tsum_eq]
    have hrow : ∀ i : {p // p ∈ primeInterval M},
        ∑' q : {p // p ∈ primeInterval M} × ℤ, (if q.1 = i then g q else 0) =
          ((primeInterval M).card : ℝ)⁻¹ * ∑' r : ℤ,
            if r = 0 then 0 else
              bluhmGeneratorFourier (bluhmPrimeScale i.1 k * r) * ‖𝓕 ψ (ξ - (i.1 : ℝ) * r)‖ :=
      fun i ↦ by
        have hinj : Function.Injective (fun r : ℤ ↦ (i, r)) := fun _ _ h ↦ (Prod.mk.inj h).2
        rw [← hinj.tsum_eq
          (fun q hq ↦ ⟨q.2, Prod.ext (by_contra fun hne ↦ by simp [Ne.symm hne] at hq) rfl⟩)]
        simp only [g, ← tsum_mul_left]
        refine tsum_congr fun r ↦ ?_
        split_ifs <;> ring
    simp_rw [hrow, ← Finset.mul_sum]
    congr 1
    exact (Finset.sum_coe_sort (primeInterval M) fun p ↦ ∑' r : ℤ,
      if r = 0 then 0 else
        bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖)
  rw [hF_diff, ← htsum_eq_sum]
  have hnorm_sum : Summable (fun q ↦ ‖∫ x : ℝ, term q x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hg_sum
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hnorm_le hg_sum)

private lemma sum_inv_one_add_abs_sub_sq_le (S : Finset ℤ) (ξ : ℝ) :
    ∑ n ∈ S, (1 + |ξ - (n : ℝ)|)⁻¹ ^ 2 ≤ 10 := by
  let S' : Finset ℤ := S.image (fun n ↦ n - round ξ)
  have hbij : ∑ n ∈ S, (1 + |ξ - (n : ℝ)|)⁻¹ ^ 2 =
      ∑ m ∈ S', (1 + |(ξ - (round ξ : ℝ)) - (m : ℝ)|)⁻¹ ^ 2 := by
    symm
    refine (Finset.sum_image (fun a _ b _ h ↦ by omega)).trans ?_
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have harg : (ξ - (round ξ : ℝ)) - ((n - round ξ : ℤ) : ℝ) = ξ - (n : ℝ) := by
      push_cast; ring
    rw [harg]
  rw [hbij]
  let small : Finset ℤ := {-1, 0, 1}
  rw [← Finset.sum_filter_add_sum_filter_not S' (· ∈ small)]
  have hinter :
      ∑ m ∈ S'.filter (· ∈ small), (1 + |(ξ - (round ξ : ℝ)) - (m : ℝ)|)⁻¹ ^ 2 ≤ 3 := by
    have hcard : (S'.filter (· ∈ small)).card ≤ 3 :=
      (Finset.card_le_card fun m hm ↦ (Finset.mem_filter.mp hm).2).trans (by decide)
    calc ∑ m ∈ S'.filter (· ∈ small), (1 + |(ξ - (round ξ : ℝ)) - (m : ℝ)|)⁻¹ ^ 2
        ≤ ∑ _m ∈ S'.filter (· ∈ small), (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ by
            have hinv : (1 + |(ξ - (round ξ : ℝ)) - (m : ℝ)|)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (by linarith [abs_nonneg ((ξ - (round ξ : ℝ)) - m)])
            nlinarith [inv_nonneg.mpr (by linarith [abs_nonneg ((ξ - (round ξ : ℝ)) - m)] :
              0 ≤ 1 + |(ξ - (round ξ : ℝ)) - (m : ℝ)|)]
      _ = (S'.filter (· ∈ small)).card := by simp
      _ ≤ 3 := by exact_mod_cast hcard
  let S_big := S'.filter (· ∉ small)
  let K : ℕ := S_big.sup Int.natAbs
  let U : Finset ℤ := (Finset.Icc 2 K).biUnion (fun j : ℕ ↦ {(j : ℤ), -(j : ℤ)})
  have hlhs : ∑ m ∈ S_big, (1 + |(ξ - (round ξ : ℝ)) - (m : ℝ)|)⁻¹ ^ 2 ≤ 2 := by
    have hterm : ∀ m ∈ S_big,
        (1 + |(ξ - (round ξ : ℝ)) - (m : ℝ)|)⁻¹ ^ 2 ≤ ((m.natAbs : ℝ) ^ 2)⁻¹ := fun m hm ↦ by
      have hnot : m ≠ -1 ∧ m ≠ 0 ∧ m ≠ 1 := by
        simpa [S_big, small] using (Finset.mem_filter.mp hm).2
      have habs : (m.natAbs : ℝ) = |(m : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have htri : |(m : ℝ)| - |ξ - (round ξ : ℝ)| ≤ |(ξ - (round ξ : ℝ)) - (m : ℝ)| := by
        rw [abs_sub_comm (ξ - (round ξ : ℝ)) (m : ℝ)]
        exact abs_sub_abs_le_abs_sub (m : ℝ) (ξ - (round ξ : ℝ))
      have hge : (m.natAbs : ℝ) ≤ 1 + |(ξ - (round ξ : ℝ)) - (m : ℝ)| := by
        have h1 : |ξ - (round ξ : ℝ)| ≤ 1 := by linarith [abs_sub_round ξ]
        linarith
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity)
        (inv_anti₀ (by exact_mod_cast (by omega : 0 < m.natAbs)) hge) 2
    have hsub : S_big ⊆ U := fun m hm ↦ by
      rw [Finset.mem_biUnion]
      have hnot : m ≠ -1 ∧ m ≠ 0 ∧ m ≠ 1 := by
        simpa [S_big, small] using (Finset.mem_filter.mp hm).2
      refine ⟨m.natAbs, Finset.mem_Icc.mpr ⟨by omega, Finset.le_sup hm⟩, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq m with h | h
      · exact Or.inl h
      · exact Or.inr h
    calc ∑ m ∈ S_big, (1 + |(ξ - (round ξ : ℝ)) - (m : ℝ)|)⁻¹ ^ 2
        ≤ ∑ m ∈ S_big, ((m.natAbs : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hterm
      _ ≤ ∑ m ∈ U, ((m.natAbs : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ 2 * ∑ j ∈ Finset.Icc 2 K, ((j : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
          have hdisj : Set.PairwiseDisjoint (Finset.Icc 2 K : Set ℕ)
              (fun j : ℕ ↦ ({(j : ℤ), -(j : ℤ)} : Finset ℤ)) := fun a ha b hb hne ↦ by
            rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hxa hxb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxb
            omega
          change ∑ m ∈ (Finset.Icc 2 K).biUnion (fun j : ℕ ↦ {(j : ℤ), -(j : ℤ)}),
              ((m.natAbs : ℝ) ^ 2)⁻¹ ≤ _
          rw [Finset.sum_biUnion hdisj]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [Finset.sum_pair (by omega : (j : ℤ) ≠ -(j : ℤ)), Int.natAbs_natCast, Int.natAbs_neg,
            Int.natAbs_natCast]
          ring_nf; exact le_rfl
      _ ≤ 2 * (2 / (2 : ℝ)) := by gcongr; exact sum_Icc_inv_sq_le (by norm_num)
      _ = 2 := by norm_num
  linarith

private lemma card_primeInterval_dvd_le {M : ℕ} (hM : 2 ≤ M) {n : ℤ} (hn : n ≠ 0) :
    (((primeInterval M).filter (fun p : ℕ ↦ (p : ℤ) ∣ n)).card : ℝ) ≤
      Real.log |(n : ℝ)| / Real.log (M : ℝ) := by
  let S : Finset ℕ := (primeInterval M).filter (fun p : ℕ ↦ (p : ℤ) ∣ n)
  have hsub : S ⊆ n.natAbs.primeFactors := fun p hp ↦ by
    rw [Finset.mem_filter] at hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_primeInterval.mp hp.1).2.2,
      Int.natCast_dvd.mp hp.2, Int.natAbs_ne_zero.mpr hn⟩
  have hdvd : ∏ p ∈ S, p ∣ n.natAbs :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans n.natAbs.prod_primeFactors_dvd
  have hprod_le : ∏ p ∈ S, p ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdvd
  have hM_pow : M ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp ↦ (mem_primeInterval.mp (Finset.mem_filter.mp hp).1).1.le
  have hreal : (M : ℝ) ^ S.card ≤ |(n : ℝ)| := by
    have h1 : ((M ^ S.card : ℕ) : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast (hM_pow.trans hprod_le)
    have h2 : (n.natAbs : ℝ) = |(n : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    simpa [h2] using h1
  have hM_ge2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  rw [le_div_iff₀ hlogM_pos, ← Real.log_pow]
  exact Real.log_le_log (by positivity) hreal

private lemma sum_prime_divisor_bound {M N : ℕ}
    (f : ℕ → ℤ → ℝ) (w : ℤ → ℝ) (hw : ∀ n : ℤ, 0 ≤ w n)
    (hf : ∀ p ∈ primeInterval M, ∀ r : ℤ, r ≠ 0 → ((p : ℤ) * r).natAbs ≤ N →
      f p r ≤ w ((p : ℤ) * r)) :
    ∑ p ∈ primeInterval M,
      ∑' r : ℤ, (if r ≠ 0 ∧ ((p : ℤ) * r).natAbs ≤ N then f p r else 0) ≤
    ∑ n ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0),
      (((primeInterval M).filter (fun p : ℕ ↦ (p : ℤ) ∣ n)).card : ℝ) * w n := by
  let S : Finset (Σ _p : ℕ, ℤ) :=
    (primeInterval M).sigma fun p ↦
      (Finset.Icc (-(N : ℤ)) N).filter (fun r ↦ r ≠ 0 ∧ ((p : ℤ) * r).natAbs ≤ N)
  let T : Finset (Σ _n : ℤ, ℕ) :=
    ((Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0)).sigma
      fun n ↦ (primeInterval M).filter (fun p : ℕ ↦ (p : ℤ) ∣ n)
  let φ : (Σ _p : ℕ, ℤ) → Σ _n : ℤ, ℕ := fun pr ↦ ⟨(pr.1 : ℤ) * pr.2, pr.1⟩
  have htsum_eq : ∀ p ∈ primeInterval M,
      ∑' r : ℤ, (if r ≠ 0 ∧ ((p : ℤ) * r).natAbs ≤ N then f p r else 0) =
        ∑ r ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun r ↦ r ≠ 0 ∧ ((p : ℤ) * r).natAbs ≤ N),
          f p r := fun p hp ↦ by
    have hp1 : 1 ≤ p := (mem_primeInterval.mp hp).2.2.one_le
    rw [tsum_eq_sum (s := (Finset.Icc (-(N : ℤ)) N).filter
        (fun r ↦ r ≠ 0 ∧ ((p : ℤ) * r).natAbs ≤ N))]
    · exact Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and] at hr
      split_ifs with hcond
      · exfalso
        have hr_le : r.natAbs ≤ N := (Nat.le_mul_of_pos_left r.natAbs hp1).trans
          (by simpa [Int.natAbs_mul, Int.natAbs_natCast] using hcond.2)
        exact hr (abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hr_le)) hcond.1 hcond.2
      · rfl
  have h1 :
      ∑ p ∈ primeInterval M,
        ∑ r ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun r ↦ r ≠ 0 ∧ ((p : ℤ) * r).natAbs ≤ N),
          f p r ≤
      ∑ x ∈ S, w ((x.1 : ℤ) * x.2) := by
    refine (Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun r hr ↦
      hf p hp r (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2).trans_eq ?_
    have hsum_sigma : ∑ x ∈ S, w ((x.1 : ℤ) * x.2) =
        ∑ p ∈ primeInterval M,
          ∑ r ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun r ↦ r ≠ 0 ∧ ((p : ℤ) * r).natAbs ≤ N),
            w ((p : ℤ) * r) := Finset.sum_sigma _ _ (fun x : Σ _p : ℕ, ℤ ↦ w ((x.1 : ℤ) * x.2))
    exact hsum_sigma.symm
  have hinj : Set.InjOn φ (S : Set (Σ _p : ℕ, ℤ)) := fun ⟨p₁, r₁⟩ hx₁ ⟨p₂, r₂⟩ _ heq ↦ by
    rcases Sigma.ext_iff.mp heq with ⟨hmul_raw, hp_heq⟩
    have hp_eq : p₁ = p₂ := eq_of_heq hp_heq
    subst hp_eq
    have hp_ne : (p₁ : ℤ) ≠ 0 := by
      simp only [Finset.mem_coe, S, Finset.mem_sigma] at hx₁
      exact Int.natCast_ne_zero.mpr (mem_primeInterval.mp hx₁.1).2.2.ne_zero
    exact Sigma.ext rfl (heq_of_eq (mul_left_cancel₀ hp_ne hmul_raw))
  have hmap_sub : S.image φ ⊆ T := fun ⟨n, p⟩ hy ↦ by
    obtain ⟨⟨p', r⟩, hx, heq⟩ := Finset.mem_image.mp hy
    rcases Sigma.ext_iff.mp heq with ⟨hn_raw, hp_heq⟩
    have hp_eq : p' = p := eq_of_heq hp_heq
    subst hp_eq
    have hn_eq : (p' : ℤ) * r = n := by simpa [φ] using hn_raw
    simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hx
    have hp_ne : (p' : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (mem_primeInterval.mp hx.1).2.2.ne_zero
    have hn_mem : -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ) := by
      rw [← hn_eq]; exact abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hx.2.2.2)
    simp only [T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hn_mem, by rw [← hn_eq]; exact mul_ne_zero hp_ne hx.2.2.1⟩, hx.1,
      by rw [← hn_eq]; exact dvd_mul_right _ _⟩
  rw [Finset.sum_congr rfl htsum_eq]
  calc ∑ p ∈ primeInterval M,
        ∑ r ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun r ↦ r ≠ 0 ∧ ((p : ℤ) * r).natAbs ≤ N), f p r
      ≤ ∑ x ∈ S, w ((x.1 : ℤ) * x.2) := h1
    _ = ∑ y ∈ S.image φ, w y.1 :=
        (Finset.sum_image (f := fun y : Σ _n : ℤ, ℕ ↦ w y.1)
          fun a ha b hb h ↦ hinj ha hb h).symm
    _ ≤ ∑ y ∈ T, w y.1 := Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun y _ _ ↦ hw y.1
    _ = ∑ n ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0),
          (((primeInterval M).filter (fun p : ℕ ↦ (p : ℤ) ∣ n)).card : ℝ) * w n := by
        rw [Finset.sum_sigma]
        exact Finset.sum_congr rfl fun n _ ↦ by simp [Finset.sum_const, nsmul_eq_mul]

private lemma summable_if_inv_sq (P : ℤ → Prop) [DecidablePred P] :
    Summable (fun r : ℤ ↦ if r = 0 then (0 : ℝ) else if P r then ((r : ℝ) ^ 2)⁻¹ else 0) :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun r ↦ by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · by_cases hP : P r
      · simp [hr, hP]
      · simp only [hr, ↓reduceIte, hP, inv_nonneg, sq_nonneg])
    summable_inv_sq_ne_zero

private lemma fourier_psi_inv_sq_le {ψ : ℝ → ℂ} {Cψ : ℝ}
    (hψ_bd : ∀ w : ℝ, (1 + |w|) ^ 2 * ‖𝓕 ψ w‖ ≤ Cψ) (w : ℝ) :
    ‖𝓕 ψ w‖ ≤ Cψ * (1 + |w|)⁻¹ ^ 2 := by
  rw [inv_eq_one_div, one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
  linarith [hψ_bd w]

private lemma fourier_atom_half_dist_le {ψ : ℝ → ℂ} {Cψ D u : ℝ} (hD : 0 < D) (hu : u ≠ 0)
    (hψ_bd : ∀ w : ℝ, (1 + |w|) ^ 2 * ‖𝓕 ψ w‖ ≤ Cψ) {p k : ℕ} {r : ℤ} {ξ : ℝ}
    (hdist : D * |u| / 2 ≤ 1 + |ξ - (p : ℝ) * r|) :
    bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖ ≤
      (4 * Cψ / D ^ 2) * (u ^ 2)⁻¹ := by
  have hsq : (D * |u| / 2) ^ 2 ≤ (1 + |ξ - (p : ℝ) * r|) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdist 2
  have h1 : (D ^ 2 * u ^ 2 / 4) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖ ≤ Cψ :=
    calc (D ^ 2 * u ^ 2 / 4) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖
        = (D * |u| / 2) ^ 2 * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖ := by rw [div_pow, mul_pow, sq_abs]; ring
      _ ≤ (1 + |ξ - (p : ℝ) * r|) ^ 2 * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖ :=
          mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
      _ ≤ Cψ := hψ_bd _
  have hF : ‖𝓕 ψ (ξ - (p : ℝ) * r)‖ ≤ (4 * Cψ / D ^ 2) * (u ^ 2)⁻¹ :=
    ((le_div_iff₀' (by positivity : 0 < D ^ 2 * u ^ 2 / 4)).mpr h1).trans_eq
      (by field_simp [hD.ne', hu])
  calc bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖
      ≤ 1 * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖ := by gcongr; exact bluhmGeneratorFourier_le_one _
    _ ≤ (4 * Cψ / D ^ 2) * (u ^ 2)⁻¹ := by linarith

private lemma inv_card_le {M : ℕ} (hM : 2 ≤ M) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hcard : c₀ * (M : ℝ) / Real.log (M : ℝ) ≤ ((primeInterval M).card : ℝ)) :
    ((primeInterval M).card : ℝ)⁻¹ ≤ Real.log (M : ℝ) / (c₀ * (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hcard_pos : (0 : ℝ) < (primeInterval M).card :=
    Nat.cast_pos.mpr (card_primeInterval_pos (by omega))
  rw [← one_div, div_le_div_iff₀ hcard_pos (by positivity)]
  rw [div_le_iff₀ hlogM_pos] at hcard; linarith

private lemma mul_natAbs_le_floor_of_sub_le {p : ℕ} {r : ℤ} {ξ : ℝ}
    (hnear : |ξ - (p : ℝ) * r| ≤ |ξ| / 2) :
    ((p : ℤ) * r).natAbs ≤ Nat.floor (3 * |ξ| / 2) := by
  have hpr_le : |(p : ℝ) * r| ≤ 3 * |ξ| / 2 := by
    have htri := abs_sub_abs_le_abs_sub ((p : ℝ) * r) ξ
    rw [abs_sub_comm] at htri; linarith
  rw [Nat.le_floor_iff (by positivity), ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  simpa using hpr_le

private lemma inv_le_bluhmTheta_of_one_add_le {ξ C : ℝ} (_hC : 0 < C) (h1 : 1 + |ξ| ≤ C)
    (k : ℕ) : C⁻¹ ≤ bluhmTheta k ξ := by
  have h2 : C⁻¹ ≤ (1 + |ξ|) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; exact inv_anti₀ (by linarith [abs_nonneg ξ]) h1
  have h3 : (1 + |ξ|) ^ (-1 : ℝ) ≤ (1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg ξ]) (by
      have : 1 / (2 + (k : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by positivity)
      linarith)
  exact h2.trans (h3.trans (rpow_neg_le_bluhmTheta k ξ))

private lemma regime_small_xi {ψ : ℝ → ℂ} {Cψ : ℝ}
    (hψ_bd : ∀ w : ℝ, (1 + |w|) ^ 2 * ‖𝓕 ψ w‖ ≤ Cψ)
    {M : ℕ} (hM : 2 ≤ M) {ξ : ℝ} (hξ : |ξ| ≤ (M : ℝ) / 2)
    {p : ℕ} (hp : p ∈ primeInterval M) (k : ℕ) :
    ∑' r : ℤ, (if r = 0 then 0 else
      bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖) ≤
      16 * Cψ / (M : ℝ) ^ 2 := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hpM : (M : ℝ) < p := by exact_mod_cast (mem_primeInterval.mp hp).1
  have hp_pos : (0 : ℝ) < p := by linarith
  have hterm : ∀ r : ℤ,
      (if r = 0 then 0 else
        bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖) ≤
        (4 * Cψ / (M : ℝ) ^ 2) * (if r = 0 then 0 else ((r : ℝ) ^ 2)⁻¹) := fun r ↦ by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · simp only [hr, ↓reduceIte]
      have hr1 : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
      have hdist : (M : ℝ) * |(r : ℝ)| / 2 ≤ 1 + |ξ - (p : ℝ) * r| := by
        have htri : |(p : ℝ) * r| - |ξ| ≤ |ξ - (p : ℝ) * r| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        have hpr : (M : ℝ) * |(r : ℝ)| ≤ |(p : ℝ) * r| := by
          rw [abs_mul, abs_of_pos hp_pos]; gcongr
        nlinarith
      exact fourier_atom_half_dist_le hM_pos (Int.cast_ne_zero.mpr hr) hψ_bd hdist
  have hsum_lhs : Summable (fun r : ℤ ↦ if r = 0 then 0 else
      bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (bluhmGeneratorFourier_nonneg _) (norm_nonneg _))
      hterm (summable_inv_sq_ne_zero.mul_left _)
  have htsum := hsum_lhs.tsum_le_tsum hterm (summable_inv_sq_ne_zero.mul_left _)
  rw [tsum_mul_left] at htsum
  have h4 : ∑' r : ℤ, (if r = 0 then (0 : ℝ) else ((r : ℝ) ^ 2)⁻¹) ≤ 4 := by
    have heq : (fun r : ℤ ↦ if r = 0 then (0 : ℝ) else ((r : ℝ) ^ 2)⁻¹) =
        fun r : ℤ ↦ if (0 : ℕ) < r.natAbs then ((r : ℝ) ^ 2)⁻¹ else 0 := by
      ext r; rcases eq_or_ne r 0 with rfl | hr <;> simp [*, Int.natAbs_pos]
    rw [heq]; simpa using tsum_inv_sq_Igt_le 0
  have hCψ_nn : 0 ≤ Cψ :=
    le_trans (mul_nonneg (by positivity) (norm_nonneg _)) (hψ_bd 0)
  calc ∑' r : ℤ, (if r = 0 then 0 else
        bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖)
      ≤ 4 * Cψ / (M : ℝ) ^ 2 * ∑' r : ℤ, (if r = 0 then (0 : ℝ) else ((r : ℝ) ^ 2)⁻¹) := htsum
    _ ≤ 4 * Cψ / (M : ℝ) ^ 2 * 4 := by gcongr
    _ = 16 * Cψ / (M : ℝ) ^ 2 := by ring

private lemma regime_mid_xi {ψ : ℝ → ℂ} {Cψ c₀ : ℝ} (hCψ : 0 < Cψ) (hc₀ : 0 < c₀)
    (hψ_bd : ∀ w : ℝ, (1 + |w|) ^ 2 * ‖𝓕 ψ w‖ ≤ Cψ)
    {M k : ℕ} (hM : 4 ≤ M)
    (hcard : c₀ * (M : ℝ) / Real.log (M : ℝ) ≤ ((primeInterval M).card : ℝ))
    {ξ : ℝ} (hξ_ub : |ξ| ≤ (2 * (M : ℝ)) ^ (2 + k)) :
    ((primeInterval M).card : ℝ)⁻¹ *
      ∑ p ∈ primeInterval M, ∑' r : ℤ,
        (if r = 0 then 0 else
          bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖) ≤
      (20 * (3 + (k : ℝ)) * Cψ / c₀) * Real.log (M : ℝ) / (M : ℝ) +
        16 * Cψ / (M : ℝ) ^ 3 := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hcard_pos : (0 : ℝ) < (primeInterval M).card :=
    Nat.cast_pos.mpr (card_primeInterval_pos (by omega))
  let B : ℕ := 2 * (2 * M) ^ (2 + k)
  let f : ℕ → ℤ → ℝ := fun p r ↦
    bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖
  let w : ℤ → ℝ := fun n ↦ Cψ * (1 + |ξ - (n : ℝ)|)⁻¹ ^ 2
  have htail_pt : ∀ p ∈ primeInterval M, ∀ r : ℤ, r ≠ 0 → B < ((p : ℤ) * r).natAbs →
      f p r ≤ (4 * Cψ / (M : ℝ) ^ 2) * ((r : ℝ) ^ 2)⁻¹ := fun p hp r hr hB_nat ↦ by
    have hpM : (M : ℝ) < p := by exact_mod_cast (mem_primeInterval.mp hp).1
    have hp_pos : (0 : ℝ) < p := by linarith
    have hB : 2 * (2 * (M : ℝ)) ^ (2 + k) < |(p : ℝ) * r| := by
      have h1 : (B : ℝ) < (((p : ℤ) * r).natAbs : ℝ) := by exact_mod_cast hB_nat
      rw [← Int.cast_natCast ((p : ℤ) * r).natAbs, Int.natCast_natAbs, Int.cast_abs] at h1
      push_cast at h1; simpa [B] using h1
    have hdist : (M : ℝ) * |(r : ℝ)| / 2 ≤ 1 + |ξ - (p : ℝ) * r| := by
      have htri : |(p : ℝ) * r| - |ξ| ≤ |ξ - (p : ℝ) * r| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      have hpr : (M : ℝ) * |(r : ℝ)| ≤ |(p : ℝ) * r| := by
        rw [abs_mul, abs_of_pos hp_pos]; gcongr
      linarith
    exact fourier_atom_half_dist_le hM_pos (Int.cast_ne_zero.mpr hr) hψ_bd hdist
  have hsplit : ∀ p ∈ primeInterval M,
      ∑' r : ℤ, (if r = 0 then 0 else f p r) =
        ∑' r : ℤ, (if r ≠ 0 ∧ ((p : ℤ) * r).natAbs ≤ B then f p r else 0) +
          ∑' r : ℤ, (if r ≠ 0 ∧ B < ((p : ℤ) * r).natAbs then f p r else 0) := fun p hp ↦ by
    have hsum1 : Summable (fun r : ℤ ↦ if r ≠ 0 ∧ ((p : ℤ) * r).natAbs ≤ B then f p r else 0) :=
      summable_of_ne_finset_zero (s := Finset.Icc (-(B : ℤ)) B) fun r hr ↦ by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hr
        split_ifs with hcond
        · exfalso
          have hr_le : r.natAbs ≤ B :=
            (Nat.le_mul_of_pos_left _ (mem_primeInterval.mp hp).2.2.one_le).trans
              (by simpa [Int.natAbs_mul, Int.natAbs_natCast] using hcond.2)
          have hmem := abs_le.mp
            (by rw [← Int.natCast_natAbs]; exact_mod_cast hr_le : |(r : ℤ)| ≤ B)
          rcases hr with h1 | h2 <;> omega
        · rfl
    have hsum2 : Summable (fun r : ℤ ↦ if r ≠ 0 ∧ B < ((p : ℤ) * r).natAbs then f p r else 0) :=
      Summable.of_nonneg_of_le (fun _ ↦ by
        split_ifs
        · exact mul_nonneg (bluhmGeneratorFourier_nonneg _) (norm_nonneg _)
        · exact le_rfl) (fun r ↦ by
        rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · by_cases hB' : B < ((p : ℤ) * r).natAbs
          · simp only [hr0, hB', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            exact htail_pt p hp r hr0 hB'
          · simp only [hr0, hB', ne_eq, not_false_eq_true, and_false, ↓reduceIte]
            exact mul_nonneg (by positivity) (by positivity))
        ((summable_if_inv_sq (fun r ↦ B < ((p : ℤ) * r).natAbs)).mul_left (4 * Cψ / (M : ℝ) ^ 2))
    rw [← hsum1.tsum_add hsum2]
    exact tsum_congr fun r ↦ by
      by_cases hr0 : r = 0
      · simp [hr0]
      · by_cases hle : ((p : ℤ) * r).natAbs ≤ B
        · simp [hr0, hle, show ¬ B < ((p : ℤ) * r).natAbs by omega]
        · simp [hr0, hle, show B < ((p : ℤ) * r).natAbs by omega]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, mul_add]
  have hinv_card := inv_card_le (by omega) hc₀ hcard
  have hmain : ((primeInterval M).card : ℝ)⁻¹ *
      ∑ p ∈ primeInterval M,
        ∑' r : ℤ, (if r ≠ 0 ∧ ((p : ℤ) * r).natAbs ≤ B then f p r else 0) ≤
      (20 * (3 + (k : ℝ)) * Cψ / c₀) * Real.log (M : ℝ) / (M : ℝ) := by
    have hdiv := sum_prime_divisor_bound (M := M) (N := B) f w
        (fun _ ↦ by dsimp [w]; positivity) fun p _ r _ _ ↦ by
      dsimp [f, w]
      calc bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖
          ≤ 1 * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖ := by gcongr; exact bluhmGeneratorFourier_le_one _
        _ ≤ Cψ * (1 + |ξ - ((p : ℤ) * r : ℤ)|)⁻¹ ^ 2 := by
            simpa using fourier_psi_inv_sq_le hψ_bd (ξ - (p : ℝ) * r)
    have hcard_each : ∀ n ∈ (Finset.Icc (-(B : ℤ)) B).filter (· ≠ 0),
        (((primeInterval M).filter (fun p : ℕ ↦ (p : ℤ) ∣ n)).card : ℝ) ≤ 2 * (3 + (k : ℝ)) :=
      fun n hn ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn.2)
        have hn_le : |(n : ℝ)| ≤ 2 * (2 * (M : ℝ)) ^ (2 + k) := by
          simpa [B] using (by exact_mod_cast abs_le.mpr hn.1 : |(n : ℝ)| ≤ B)
        have h2le2M : (2 : ℝ) ≤ 2 * M := by exact_mod_cast (by omega : 2 ≤ 2 * M)
        have hlog_n : Real.log |(n : ℝ)| ≤ (3 + (k : ℝ)) * Real.log (2 * (M : ℝ)) :=
          calc Real.log |(n : ℝ)|
              ≤ Real.log (2 * (2 * (M : ℝ)) ^ (2 + k)) := Real.log_le_log hn_pos hn_le
            _ = Real.log 2 + (2 + (k : ℝ)) * Real.log (2 * (M : ℝ)) := by
                rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
            _ ≤ Real.log (2 * (M : ℝ)) + (2 + (k : ℝ)) * Real.log (2 * (M : ℝ)) := by gcongr
            _ = (3 + (k : ℝ)) * Real.log (2 * (M : ℝ)) := by ring
        have hlog2M : Real.log (2 * (M : ℝ)) ≤ 2 * Real.log (M : ℝ) := by
          rw [Real.log_mul (by norm_num) hM_pos.ne']
          linarith [Real.log_le_log (by norm_num)
            (by exact_mod_cast (by omega : 2 ≤ M) : (2 : ℝ) ≤ M)]
        calc (((primeInterval M).filter (fun p : ℕ ↦ (p : ℤ) ∣ n)).card : ℝ)
            ≤ Real.log |(n : ℝ)| / Real.log (M : ℝ) := card_primeInterval_dvd_le (by omega) hn.2
          _ ≤ (2 * (3 + (k : ℝ)) * Real.log (M : ℝ)) / Real.log (M : ℝ) := by gcongr; nlinarith
          _ = 2 * (3 + (k : ℝ)) := by field_simp [hlogM_pos.ne']
    have hsum_div :
        ∑ n ∈ (Finset.Icc (-(B : ℤ)) B).filter (· ≠ 0),
          (((primeInterval M).filter (fun p : ℕ ↦ (p : ℤ) ∣ n)).card : ℝ) * w n ≤
        20 * (3 + (k : ℝ)) * Cψ :=
      calc ∑ n ∈ (Finset.Icc (-(B : ℤ)) B).filter (· ≠ 0),
            (((primeInterval M).filter (fun p : ℕ ↦ (p : ℤ) ∣ n)).card : ℝ) * w n
          ≤ ∑ n ∈ (Finset.Icc (-(B : ℤ)) B).filter (· ≠ 0), (2 * (3 + (k : ℝ))) * w n :=
            Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right (hcard_each n hn) (by
              dsimp [w]; positivity)
        _ = (2 * (3 + (k : ℝ))) * Cψ *
              ∑ n ∈ (Finset.Icc (-(B : ℤ)) B).filter (· ≠ 0), (1 + |ξ - (n : ℝ)|)⁻¹ ^ 2 := by
            simp only [w, ← Finset.mul_sum, mul_assoc]
        _ ≤ (2 * (3 + (k : ℝ))) * Cψ * 10 := by
            gcongr; exact sum_inv_one_add_abs_sub_sq_le _ ξ
        _ = 20 * (3 + (k : ℝ)) * Cψ := by ring
    calc ((primeInterval M).card : ℝ)⁻¹ *
          ∑ p ∈ primeInterval M,
            ∑' r : ℤ, (if r ≠ 0 ∧ ((p : ℤ) * r).natAbs ≤ B then f p r else 0)
        ≤ (Real.log (M : ℝ) / (c₀ * (M : ℝ))) * (20 * (3 + (k : ℝ)) * Cψ) :=
          mul_le_mul hinv_card (hdiv.trans hsum_div)
            (Finset.sum_nonneg fun p _ ↦ tsum_nonneg fun r ↦ by
              split_ifs
              · exact mul_nonneg (bluhmGeneratorFourier_nonneg _) (norm_nonneg _)
              · exact le_rfl)
            (by positivity)
      _ = (20 * (3 + (k : ℝ)) * Cψ / c₀) * Real.log (M : ℝ) / (M : ℝ) := by ring
  have htail : ((primeInterval M).card : ℝ)⁻¹ *
      ∑ p ∈ primeInterval M,
        ∑' r : ℤ, (if r ≠ 0 ∧ B < ((p : ℤ) * r).natAbs then f p r else 0) ≤
      16 * Cψ / (M : ℝ) ^ 3 := by
    have hp_tail : ∀ p ∈ primeInterval M,
        ∑' r : ℤ, (if r ≠ 0 ∧ B < ((p : ℤ) * r).natAbs then f p r else 0) ≤
          16 * Cψ / (M : ℝ) ^ 3 := fun p hp ↦ by
      have hterm : ∀ r : ℤ,
          (if r ≠ 0 ∧ B < ((p : ℤ) * r).natAbs then f p r else 0) ≤
            (4 * Cψ / (M : ℝ) ^ 2) * (if M < r.natAbs then ((r : ℝ) ^ 2)⁻¹ else 0) := fun r ↦ by
        split_ifs with hcond hMgt
        · exact htail_pt p hp r hcond.1 hcond.2
        · exfalso; apply hMgt
          have h1 : B < p * r.natAbs := by simpa [Int.natAbs_mul, Int.natAbs_natCast] using hcond.2
          have hp2M_nat : p ≤ 2 * M := (mem_primeInterval.mp hp).2.1
          have hrM : r.natAbs ≤ M := Nat.le_of_not_lt hMgt
          have hmul_le : p * r.natAbs ≤ (2 * M) * M := Nat.mul_le_mul hp2M_nat hrM
          have hsq : (2 * M) * M ≤ 2 * (2 * M) ^ 2 := by nlinarith
          have hpow : (2 * M) ^ 2 ≤ (2 * M) ^ (2 + k) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hB_le : p * r.natAbs ≤ B := hmul_le.trans (hsq.trans (Nat.mul_le_mul_left 2 hpow))
          exact absurd hB_le (not_le_of_gt h1)
        · exact mul_nonneg (by positivity) (by positivity)
        · exact mul_nonneg (by positivity) (by positivity)
      have hdom : Summable (fun r : ℤ ↦
          (4 * Cψ / (M : ℝ) ^ 2) * (if M < r.natAbs then ((r : ℝ) ^ 2)⁻¹ else 0)) := by
        have hcongr : ∀ r : ℤ,
            (if r = 0 then (0 : ℝ) else if M < r.natAbs then ((r : ℝ) ^ 2)⁻¹ else 0) =
              if M < r.natAbs then ((r : ℝ) ^ 2)⁻¹ else 0 := fun r ↦ by
          rcases eq_or_ne r 0 with rfl | hr
          · simp [show ¬ M < 0 by omega]
          · simp [hr]
        exact ((summable_if_inv_sq (fun r ↦ M < r.natAbs)).congr hcongr).mul_left _
      have hsum_lhs : Summable (fun r : ℤ ↦
          if r ≠ 0 ∧ B < ((p : ℤ) * r).natAbs then f p r else 0) :=
        Summable.of_nonneg_of_le (fun _ ↦ by
          split_ifs
          · exact mul_nonneg (bluhmGeneratorFourier_nonneg _) (norm_nonneg _)
          · exact le_rfl) hterm hdom
      have hts := hsum_lhs.tsum_le_tsum hterm hdom
      rw [tsum_mul_left] at hts
      calc ∑' r : ℤ, (if r ≠ 0 ∧ B < ((p : ℤ) * r).natAbs then f p r else 0)
          ≤ 4 * Cψ / (M : ℝ) ^ 2 *
              ∑' r : ℤ, (if M < r.natAbs then ((r : ℝ) ^ 2)⁻¹ else 0) := hts
        _ ≤ 4 * Cψ / (M : ℝ) ^ 2 * (4 / ((M + 1 : ℕ) : ℝ)) := by gcongr; exact tsum_inv_sq_Igt_le M
        _ ≤ 4 * Cψ / (M : ℝ) ^ 2 * (4 / (M : ℝ)) := by gcongr; exact_mod_cast Nat.le_succ M
        _ = 16 * Cψ / (M : ℝ) ^ 3 := by ring
    calc ((primeInterval M).card : ℝ)⁻¹ *
          ∑ p ∈ primeInterval M,
            ∑' r : ℤ, (if r ≠ 0 ∧ B < ((p : ℤ) * r).natAbs then f p r else 0)
        ≤ ((primeInterval M).card : ℝ)⁻¹ *
            ∑ _p ∈ primeInterval M, (16 * Cψ / (M : ℝ) ^ 3) := by
          gcongr with p hp; exact hp_tail p hp
      _ = 16 * Cψ / (M : ℝ) ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
  exact add_le_add hmain htail

private lemma regime_large_xi {ψ : ℝ → ℂ} {Cψ C₁ c₀ : ℝ} (hCψ : 0 < Cψ) (hC₁ : 0 < C₁)
    (hF_bd : ∀ w : ℝ, (1 + |w|) * bluhmGeneratorFourier w ≤ C₁) (hc₀ : 0 < c₀)
    (hψ_bd : ∀ w : ℝ, (1 + |w|) ^ 2 * ‖𝓕 ψ w‖ ≤ Cψ)
    {M k : ℕ} (hM : 4 ≤ M)
    (hcard : c₀ * (M : ℝ) / Real.log (M : ℝ) ≤ ((primeInterval M).card : ℝ))
    {ξ : ℝ} (hξ : (2 * (M : ℝ)) ^ (2 + k) < |ξ|) :
    ((primeInterval M).card : ℝ)⁻¹ *
      ∑ p ∈ primeInterval M, ∑' r : ℤ,
        (if r = 0 then 0 else
          bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖) ≤
      (10 * Cψ * C₁ * (2 : ℝ) ^ (1 + k) / c₀) *
          ((M : ℝ) ^ (1 + k) / |ξ|) * Real.log (3 * |ξ| / 2) +
        32 * Cψ / ((M : ℝ) * |ξ|) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hcard_pos : (0 : ℝ) < (primeInterval M).card :=
    Nat.cast_pos.mpr (card_primeInterval_pos (by omega))
  have hξ_pos : 0 < |ξ| := lt_of_le_of_lt (by positivity) hξ
  have hM_lt_xi : (M : ℝ) < |ξ| :=
    ((by linarith : (M : ℝ) ≤ 2 * M).trans_eq (pow_one _).symm |>.trans
      (pow_le_pow_right₀ (by linarith) (by omega))).trans_lt hξ
  let N := Nat.floor (3 * |ξ| / 2)
  let f : ℕ → ℤ → ℝ := fun p r ↦
    bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖
  let near_bd : ℝ := C₁ * (2 * (M : ℝ)) ^ (2 + k) / (2 * |ξ|)
  let w : ℤ → ℝ := fun n ↦ near_bd * (Cψ * (1 + |ξ - (n : ℝ)|)⁻¹ ^ 2)
  have hfar_fin : ∀ p ∈ primeInterval M, ∀ s : Finset ℤ,
      ∑ r ∈ s, (if r ≠ 0 ∧ |ξ| / 2 < |ξ - (p : ℝ) * r| then f p r else 0) ≤
        32 * Cψ / ((M : ℝ) * |ξ|) := fun p hp s ↦ by
    have hpM : (M : ℝ) < p := by exact_mod_cast (mem_primeInterval.mp hp).1
    have hp_pos : (0 : ℝ) < p := by linarith
    let r₀ : ℤ := round (ξ / p)
    let K : ℕ := Nat.floor (|ξ| / M) + 1
    have hK_ge2 : 2 ≤ K := by
      have : 1 ≤ Nat.floor (|ξ| / M) :=
        (Nat.one_le_floor_iff _).mpr ((one_le_div hM_pos).mpr hM_lt_xi.le)
      omega
    let s' : Finset ℤ := s.image (fun r ↦ r - r₀)
    have hrew : ∑ r ∈ s, (if r ≠ 0 ∧ |ξ| / 2 < |ξ - (p : ℝ) * r| then f p r else 0) =
        ∑ m ∈ s', (if (m + r₀) ≠ 0 ∧ |ξ| / 2 < |ξ - (p : ℝ) * (m + r₀)|
          then f p (m + r₀) else 0) := by
      symm
      exact (Finset.sum_image (fun a _ b _ h ↦ by omega)).trans
        (Finset.sum_congr rfl fun r _ ↦ by simp [sub_add_cancel])
    rw [hrew, ← Finset.sum_filter_add_sum_filter_not s' (fun m ↦ m.natAbs ≤ K)]
    have h1 : ∑ m ∈ s'.filter (fun m ↦ m.natAbs ≤ K),
        (if (m + r₀) ≠ 0 ∧ |ξ| / 2 < |ξ - (p : ℝ) * (m + r₀)| then f p (m + r₀) else 0) ≤
        16 * Cψ / ((M : ℝ) * |ξ|) := by
      have hsub : s'.filter (fun m ↦ m.natAbs ≤ K) ⊆ Finset.Icc (-(K : ℤ)) K := fun m hm ↦ by
        rw [Finset.mem_Icc]
        exact abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast (Finset.mem_filter.mp hm).2)
      have hcard_le : ((s'.filter (fun m ↦ m.natAbs ≤ K)).card : ℝ) ≤ 4 * |ξ| / M := by
        have hc1 : (s'.filter (fun m ↦ m.natAbs ≤ K)).card ≤ 2 * K + 1 :=
          (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
        have hc1_real : ((s'.filter (fun m ↦ m.natAbs ≤ K)).card : ℝ) ≤ 2 * (K : ℝ) + 1 := by
          exact_mod_cast hc1
        have hfl : (Nat.floor (|ξ| / M) : ℝ) ≤ |ξ| / M := Nat.floor_le (by positivity)
        have h2' : 2 ≤ |ξ| / M := (le_div_iff₀ hM_pos).mpr (by
          have hpow1 : 2 * (M : ℝ) ≤ (2 * (M : ℝ)) ^ (2 + k) :=
            (pow_one (2 * (M : ℝ))).symm.le.trans (pow_le_pow_right₀ (by linarith) (by omega))
          linarith)
        have hK_real : (K : ℝ) ≤ |ξ| / M + 1 := by
          dsimp [K]; push_cast; linarith
        calc ((s'.filter (fun m ↦ m.natAbs ≤ K)).card : ℝ) ≤ 2 * (K : ℝ) + 1 := hc1_real
          _ ≤ 2 * (|ξ| / M + 1) + 1 := by linarith
          _ ≤ 4 * (|ξ| / M) := by linarith
          _ = 4 * |ξ| / M := by ring
      have hterm_le : ∀ m : ℤ,
          (if (m + r₀) ≠ 0 ∧ |ξ| / 2 < |ξ - (p : ℝ) * (m + r₀)| then f p (m + r₀) else 0) ≤
            4 * Cψ / |ξ| ^ 2 := fun m ↦ by
        split_ifs with hcond
        · have hdist : |ξ| / 2 ≤ 1 + |ξ - (p : ℝ) * (m + r₀)| := by
            linarith [hcond.2, abs_nonneg (ξ - (p : ℝ) * (m + r₀))]
          have hsq : (|ξ| / 2) ^ 2 ≤ (1 + |ξ - (p : ℝ) * (m + r₀)|) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hdist 2
          have hbd := (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans
            (hψ_bd (ξ - (p : ℝ) * (m + r₀)))
          have hF : ‖𝓕 ψ (ξ - (p : ℝ) * (m + r₀))‖ ≤ 4 * Cψ / |ξ| ^ 2 := by
            rw [div_pow] at hbd; rw [le_div_iff₀ (sq_pos_of_pos hξ_pos)]; linarith
          calc f p (m + r₀) ≤ 1 * ‖𝓕 ψ (ξ - (p : ℝ) * ((m + r₀ : ℤ) : ℝ))‖ := by
                dsimp [f]; gcongr; exact bluhmGeneratorFourier_le_one _
            _ ≤ 4 * Cψ / |ξ| ^ 2 := by push_cast; linarith
        · positivity
      calc ∑ m ∈ s'.filter (fun m ↦ m.natAbs ≤ K),
            (if (m + r₀) ≠ 0 ∧ |ξ| / 2 < |ξ - (p : ℝ) * (m + r₀)| then f p (m + r₀) else 0)
          ≤ ((s'.filter (fun m ↦ m.natAbs ≤ K)).card : ℝ) * (4 * Cψ / |ξ| ^ 2) := by
            simpa [nsmul_eq_mul] using Finset.sum_le_sum fun m _ ↦ hterm_le m
        _ ≤ (4 * |ξ| / M) * (4 * Cψ / |ξ| ^ 2) := by gcongr
        _ = 16 * Cψ / ((M : ℝ) * |ξ|) := by field_simp [hξ_pos.ne', hM_pos.ne']; ring
    have h2 : ∑ m ∈ s'.filter (fun m ↦ ¬ m.natAbs ≤ K),
        (if (m + r₀) ≠ 0 ∧ |ξ| / 2 < |ξ - (p : ℝ) * (m + r₀)| then f p (m + r₀) else 0) ≤
        16 * Cψ / ((M : ℝ) * |ξ|) := by
      let s_gt := s'.filter (fun m ↦ ¬ m.natAbs ≤ K)
      have hterm_le : ∀ m ∈ s_gt,
          (if (m + r₀) ≠ 0 ∧ |ξ| / 2 < |ξ - (p : ℝ) * (m + r₀)| then f p (m + r₀) else 0) ≤
            (4 * Cψ / (M : ℝ) ^ 2) * (if K < m.natAbs then ((m : ℝ) ^ 2)⁻¹ else 0) := fun m hm ↦ by
        have hm_gt : K < m.natAbs := by have := (Finset.mem_filter.mp hm).2; omega
        have hm2 : (2 : ℝ) ≤ m.natAbs := by exact_mod_cast (by omega : 2 ≤ m.natAbs)
        simp only [hm_gt, ↓reduceIte]
        split_ifs with hcond
        · have hround : |ξ / p - (r₀ : ℝ)| ≤ 1 / 2 := abs_sub_round (ξ / p)
          have htri : |(m : ℝ)| - |ξ / p - (r₀ : ℝ)| ≤ |(m : ℝ) - (ξ / p - (r₀ : ℝ))| :=
            abs_sub_abs_le_abs_sub _ _
          have heq_m : |ξ - (p : ℝ) * ((m + r₀ : ℤ) : ℝ)| = p * |(m : ℝ) - (ξ / p - (r₀ : ℝ))| :=
            calc |ξ - (p : ℝ) * ((m + r₀ : ℤ) : ℝ)|
                = |(p : ℝ) * ((ξ / p - (r₀ : ℝ)) - (m : ℝ))| := by
                    congr 1; push_cast; field_simp [hp_pos.ne']; ring
              _ = |(p : ℝ)| * |(ξ / p - (r₀ : ℝ)) - (m : ℝ)| := abs_mul _ _
              _ = (p : ℝ) * |(m : ℝ) - (ξ / p - (r₀ : ℝ))| := by
                    rw [abs_of_pos hp_pos, abs_sub_comm]
          have hdist : (M : ℝ) * |(m : ℝ)| / 2 ≤ 1 + |ξ - (p : ℝ) * ((m + r₀ : ℤ) : ℝ)| := by
            have habs_m : |(m : ℝ)| = (m.natAbs : ℝ) := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
            have hpm : (M : ℝ) * (|(m : ℝ)| / 2) ≤
                (p : ℝ) * |(m : ℝ) - (ξ / p - (r₀ : ℝ))| := by gcongr; linarith
            linarith
          exact fourier_atom_half_dist_le hM_pos (Int.cast_ne_zero.mpr (by omega)) hψ_bd hdist
        · positivity
      calc ∑ m ∈ s_gt,
            (if (m + r₀) ≠ 0 ∧ |ξ| / 2 < |ξ - (p : ℝ) * (m + r₀)| then f p (m + r₀) else 0)
          ≤ (4 * Cψ / (M : ℝ) ^ 2) *
              ∑ m ∈ s_gt, (if K < m.natAbs then ((m : ℝ) ^ 2)⁻¹ else 0) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
        _ ≤ (4 * Cψ / (M : ℝ) ^ 2) * (4 / ((K + 1 : ℕ) : ℝ)) := by
            gcongr; exact sum_inv_sq_Igt_le K s_gt
        _ ≤ (4 * Cψ / (M : ℝ) ^ 2) * (4 / (|ξ| / (M : ℝ))) := by
            have hK_le : |ξ| / (M : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
              have := (Nat.lt_floor_add_one (|ξ| / (M : ℝ))).le
              dsimp [K]; push_cast; linarith
            gcongr
        _ = 16 * Cψ / ((M : ℝ) * |ξ|) := by field_simp [hM_pos.ne', hξ_pos.ne']; ring
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hsum_far : ∀ p ∈ primeInterval M,
      Summable (fun r : ℤ ↦ if r ≠ 0 ∧ |ξ| / 2 < |ξ - (p : ℝ) * r| then f p r else 0) :=
    fun p hp ↦ summable_of_sum_le (fun _ ↦ by
      split_ifs
      · exact mul_nonneg (bluhmGeneratorFourier_nonneg _) (norm_nonneg _)
      · exact le_rfl) (hfar_fin p hp)
  have hsum_near : ∀ p ∈ primeInterval M,
      Summable (fun r : ℤ ↦ if r ≠ 0 ∧ |ξ - (p : ℝ) * r| ≤ |ξ| / 2 then f p r else 0) :=
    fun p hp ↦ summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N) fun r hr ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hr
      split_ifs with hcond
      · exfalso
        have hr_le : r.natAbs ≤ N :=
          (Nat.le_mul_of_pos_left _ (mem_primeInterval.mp hp).2.2.one_le).trans
            (by simpa [Int.natAbs_mul, Int.natAbs_natCast] using
              mul_natAbs_le_floor_of_sub_le hcond.2)
        have hmem := abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hr_le : |(r : ℤ)| ≤ N)
        rcases hr with h1 | h2 <;> omega
      · rfl
  have hsplit : ∀ p ∈ primeInterval M,
      ∑' r : ℤ, (if r = 0 then 0 else f p r) =
        ∑' r : ℤ, (if r ≠ 0 ∧ |ξ - (p : ℝ) * r| ≤ |ξ| / 2 then f p r else 0) +
          ∑' r : ℤ, (if r ≠ 0 ∧ |ξ| / 2 < |ξ - (p : ℝ) * r| then f p r else 0) := fun p hp ↦ by
    rw [← (hsum_near p hp).tsum_add (hsum_far p hp)]
    exact tsum_congr fun r ↦ by
      by_cases hr0 : r = 0
      · simp [hr0]
      · by_cases hle : |ξ - (p : ℝ) * r| ≤ |ξ| / 2
        · simp [hr0, hle, not_lt.mpr hle]
        · simp [hr0, hle, lt_of_not_ge hle]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, mul_add]
  have hnear_le : ((primeInterval M).card : ℝ)⁻¹ *
      ∑ p ∈ primeInterval M,
        ∑' r : ℤ, (if r ≠ 0 ∧ |ξ - (p : ℝ) * r| ≤ |ξ| / 2 then f p r else 0) ≤
      (10 * Cψ * C₁ * (2 : ℝ) ^ (1 + k) / c₀) *
          ((M : ℝ) ^ (1 + k) / |ξ|) * Real.log (3 * |ξ| / 2) := by
    let g : ℕ → ℤ → ℝ := fun p r ↦ if |ξ - (p : ℝ) * r| ≤ |ξ| / 2 then f p r else 0
    have hnear_sub : ∀ p ∈ primeInterval M,
        ∑' r : ℤ, (if r ≠ 0 ∧ |ξ - (p : ℝ) * r| ≤ |ξ| / 2 then f p r else 0) ≤
          ∑' r : ℤ, (if r ≠ 0 ∧ ((p : ℤ) * r).natAbs ≤ N then g p r else 0) := fun p _ ↦
      le_of_eq (tsum_congr fun r ↦ by
        by_cases hr0 : r = 0
        · simp [hr0]
        · by_cases hnear : |ξ - (p : ℝ) * r| ≤ |ξ| / 2
          · have hN : ((p : ℤ) * r).natAbs ≤ N := mul_natAbs_le_floor_of_sub_le hnear
            simp only [g, hr0, hnear, hN, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          · simp [g, hr0, hnear])
    have hdiv := sum_prime_divisor_bound (M := M) (N := N) g w
        (fun _ ↦ by dsimp [w]; positivity) fun p hp r _ _ ↦ by
      have hpM_nat : M < p := (mem_primeInterval.mp hp).1
      have hp3 : 3 ≤ p := by omega
      have hp2M : (p : ℝ) ≤ 2 * M := by exact_mod_cast (mem_primeInterval.mp hp).2.1
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      dsimp [g, f, w]
      split_ifs with hnear
      · have hpr_ge : |ξ| / 2 ≤ |(p : ℝ) * r| := by
          have htri := abs_sub_abs_le_abs_sub ξ ((p : ℝ) * r); linarith
        have harg_ge : 2 * |ξ| / (2 * (M : ℝ)) ^ (2 + k) ≤ |bluhmPrimeScale p k * r| := by
          rw [bluhmPrimeScale_eq_of_three_le hp3, abs_mul,
            abs_of_pos (mul_pos (by norm_num) (zpow_pos hp_pos _))]
          have h1 : 4 * (p : ℝ) ^ (-(1 + (k : ℤ))) * |(r : ℝ)| =
              4 * |(p : ℝ) * r| / (p : ℝ) ^ (2 + k) := by
            have hexp : -(1 + (k : ℤ)) = -((1 + k : ℕ) : ℤ) := by push_cast; ring
            rw [hexp, abs_mul, abs_of_pos hp_pos, zpow_neg, zpow_natCast,
              show 2 + k = (1 + k) + 1 by omega, pow_succ]
            field_simp [hp_pos.ne']
          rw [h1]
          have hpow : (p : ℝ) ^ (2 + k) ≤ (2 * (M : ℝ)) ^ (2 + k) :=
            pow_le_pow_left₀ hp_pos.le hp2M _
          calc 2 * |ξ| / (2 * (M : ℝ)) ^ (2 + k)
              = 4 * (|ξ| / 2) / (2 * (M : ℝ)) ^ (2 + k) := by ring
            _ ≤ 4 * |(p : ℝ) * r| / (p : ℝ) ^ (2 + k) := by gcongr
        have hfourier_bd : bluhmGeneratorFourier (bluhmPrimeScale p k * r) ≤ near_bd := by
          have hbd := hF_bd (bluhmPrimeScale p k * r)
          have hle1 : 2 * |ξ| / (2 * (M : ℝ)) ^ (2 + k) ≤ 1 + |bluhmPrimeScale p k * r| := by
            linarith
          calc bluhmGeneratorFourier (bluhmPrimeScale p k * r)
              ≤ C₁ / (1 + |bluhmPrimeScale p k * r|) :=
                  (le_div_iff₀ (by positivity)).mpr (by linarith)
            _ ≤ C₁ / (2 * |ξ| / (2 * (M : ℝ)) ^ (2 + k)) := by gcongr
            _ = near_bd := by dsimp [near_bd]; field_simp [hM_pos.ne', hξ_pos.ne']
        exact mul_le_mul hfourier_bd (by simpa using fourier_psi_inv_sq_le hψ_bd (ξ - (p : ℝ) * r))
          (norm_nonneg _) (by dsimp [near_bd]; positivity)
      · dsimp [near_bd]; positivity
    have hcard_each : ∀ n ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0),
        (((primeInterval M).filter (fun p : ℕ ↦ (p : ℤ) ∣ n)).card : ℝ) ≤
          Real.log (3 * |ξ| / 2) / Real.log (M : ℝ) := fun n hn ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn.2)
      have hn_le : |(n : ℝ)| ≤ 3 * |ξ| / 2 :=
        ((by exact_mod_cast abs_le.mpr hn.1 : |(n : ℝ)| ≤ N)).trans (Nat.floor_le (by positivity))
      exact (card_primeInterval_dvd_le (by omega) hn.2).trans
        (div_le_div_of_nonneg_right (Real.log_le_log hn_pos hn_le) hlogM_pos.le)
    have hsum_div :
        ∑ n ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0),
          (((primeInterval M).filter (fun p : ℕ ↦ (p : ℤ) ∣ n)).card : ℝ) * w n ≤
        (Real.log (3 * |ξ| / 2) / Real.log (M : ℝ)) * (near_bd * (10 * Cψ)) :=
      calc ∑ n ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0),
            (((primeInterval M).filter (fun p : ℕ ↦ (p : ℤ) ∣ n)).card : ℝ) * w n
          ≤ ∑ n ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0),
              (Real.log (3 * |ξ| / 2) / Real.log (M : ℝ)) * w n :=
            Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right (hcard_each n hn)
              (by dsimp [w, near_bd]; positivity)
        _ = (Real.log (3 * |ξ| / 2) / Real.log (M : ℝ)) * (near_bd * Cψ) *
              ∑ n ∈ (Finset.Icc (-(N : ℤ)) N).filter (· ≠ 0), (1 + |ξ - (n : ℝ)|)⁻¹ ^ 2 := by
            simp only [w, ← Finset.mul_sum, mul_assoc]
        _ ≤ (Real.log (3 * |ξ| / 2) / Real.log (M : ℝ)) * (near_bd * Cψ) * 10 :=
            mul_le_mul_of_nonneg_left (sum_inv_one_add_abs_sub_sq_le _ ξ)
              (mul_nonneg (div_nonneg (Real.log_nonneg (by linarith : 1 ≤ 3 * |ξ| / 2))
                hlogM_pos.le) (mul_nonneg (by dsimp [near_bd]; positivity) hCψ.le))
        _ = (Real.log (3 * |ξ| / 2) / Real.log (M : ℝ)) * (near_bd * (10 * Cψ)) := by ring
    have hinv_card := inv_card_le (by omega) hc₀ hcard
    calc ((primeInterval M).card : ℝ)⁻¹ *
          ∑ p ∈ primeInterval M,
            ∑' r : ℤ, (if r ≠ 0 ∧ |ξ - (p : ℝ) * r| ≤ |ξ| / 2 then f p r else 0)
        ≤ (Real.log (M : ℝ) / (c₀ * (M : ℝ))) *
            ((Real.log (3 * |ξ| / 2) / Real.log (M : ℝ)) * (near_bd * (10 * Cψ))) :=
          mul_le_mul hinv_card ((Finset.sum_le_sum hnear_sub).trans (hdiv.trans hsum_div))
            (Finset.sum_nonneg fun p _ ↦ tsum_nonneg fun r ↦ by
              split_ifs
              · exact mul_nonneg (bluhmGeneratorFourier_nonneg _) (norm_nonneg _)
              · exact le_rfl)
            (by positivity)
      _ = (10 * Cψ * C₁ * (2 : ℝ) ^ (1 + k) / c₀) *
            ((M : ℝ) ^ (1 + k) / |ξ|) * Real.log (3 * |ξ| / 2) := by
          dsimp [near_bd]
          rw [show (2 * (M : ℝ)) ^ (2 + k) = 2 * (2 : ℝ) ^ (1 + k) * (M : ℝ) * (M : ℝ) ^ (1 + k) by
            rw [mul_pow, show 2 + k = 1 + (1 + k) by omega, pow_add, pow_add]; ring]
          field_simp [hlogM_pos.ne', hM_pos.ne', hc₀.ne', hξ_pos.ne']
  have hfar_le : ((primeInterval M).card : ℝ)⁻¹ *
      ∑ p ∈ primeInterval M,
        ∑' r : ℤ, (if r ≠ 0 ∧ |ξ| / 2 < |ξ - (p : ℝ) * r| then f p r else 0) ≤
      32 * Cψ / ((M : ℝ) * |ξ|) :=
    calc ((primeInterval M).card : ℝ)⁻¹ *
          ∑ p ∈ primeInterval M,
            ∑' r : ℤ, (if r ≠ 0 ∧ |ξ| / 2 < |ξ - (p : ℝ) * r| then f p r else 0)
        ≤ ((primeInterval M).card : ℝ)⁻¹ *
            ∑ _p ∈ primeInterval M, (32 * Cψ / ((M : ℝ) * |ξ|)) := by
          gcongr with p hp
          exact (hsum_far p hp).tsum_le_of_sum_le (hfar_fin p hp)
      _ = 32 * Cψ / ((M : ℝ) * |ξ|) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
  exact add_le_add hnear_le hfar_le

/-- **Bluhm's uniform Fourier approximation lemma (`lem:Bluhm-generator`)**:
for every `ψ ∈ C₀²(ℝ, ℂ)`, `k : ℕ`, and `δ > 0`, there exists `M₀ : ℕ` such that for all
`M ≥ M₀` and all `ξ : ℝ`,
`‖𝓕 (fun x ↦ ψ x * bluhmPrimeKernel M k x) ξ - 𝓕 ψ ξ‖ ≤ δ * bluhmTheta k ξ`. -/
theorem norm_fourier_mul_bluhmPrimeKernel_sub_le {ψ : ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ 2 ψ) (hψ_supp : HasCompactSupport ψ) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ ξ : ℝ,
      ‖𝓕 (fun x : ℝ ↦ ψ x * (bluhmPrimeKernel M k x : ℂ)) ξ - 𝓕 ψ ξ‖ ≤
        δ * bluhmTheta k ξ := by
  obtain ⟨Cψ, hCψ, hψ_bd⟩ := fourier_bound_of_contDiff_two hψ_smooth hψ_supp
  obtain ⟨C₁, hC₁, hF_bd_raw⟩ := bluhmGeneratorFourier_decay 1
  have hF_bd : ∀ w : ℝ, (1 + |w|) * bluhmGeneratorFourier w ≤ C₁ := fun w ↦ by
    simpa only [pow_one, abs_of_nonneg (bluhmGeneratorFourier_nonneg w)] using hF_bd_raw w
  obtain ⟨c₀, hc₀, M₁, hM₁, hcard_all⟩ := exists_mul_div_log_le_card_primeInterval
  let K_log : ℝ :=
    max (320 * (3 + (k : ℝ)) * Cψ / (c₀ * δ))
      (80 * Cψ * C₁ * (2 : ℝ) ^ (1 + k) / (c₀ * δ))
  let K_lin : ℝ := max (16 * Cψ / δ) (max (128 * Cψ / δ) (176 * Cψ / δ))
  have htend_log2 : Tendsto (fun M : ℕ ↦ Real.log (Real.log ((M : ℝ) / 2))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)))
  have h_ev := ((htend_log2.eventually_ge_atTop K_log).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (max K_lin 16))).and
    (eventually_ge_atTop (max M₁ 16))
  rw [eventually_atTop] at h_ev
  obtain ⟨M₀, hM₀⟩ := h_ev
  refine ⟨max M₀ 16, fun M hM ξ ↦ ?_⟩
  have hM_ev := hM₀ M (le_trans (le_max_left _ _) hM)
  have hlog2 : K_log ≤ Real.log (Real.log ((M : ℝ) / 2)) := hM_ev.1.1
  have hM_lin : max K_lin 16 ≤ (M : ℝ) := hM_ev.1.2
  have hM_nat : max M₁ 16 ≤ M := hM_ev.2
  have hM16 : 16 ≤ M := le_trans (le_max_right _ _) hM_nat
  have hM4 : 4 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hM_16 : (16 : ℝ) ≤ M := by exact_mod_cast hM16
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hcard : c₀ * (M : ℝ) / Real.log (M : ℝ) ≤ ((primeInterval M).card : ℝ) :=
    hcard_all M (le_trans (le_max_left _ _) hM_nat)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hlogM2_pos : 0 < Real.log ((M : ℝ) / 2) := Real.log_pos (by linarith)
  have hlog_log_mono : Real.log (Real.log ((M : ℝ) / 2)) ≤ Real.log (Real.log (M : ℝ)) :=
    Real.log_le_log hlogM2_pos (Real.log_le_log (by linarith) (by linarith))
  refine (fourier_mul_bluhmPrimeKernel_sub_norm_le hψ_smooth hψ_supp hM1 ξ).trans ?_
  have hcard_pos : (0 : ℝ) < (primeInterval M).card := Nat.cast_pos.mpr (card_primeInterval_pos hM1)
  rcases le_or_gt |ξ| ((M : ℝ) / 2) with h_small | h_gt_half
  · have hatom : ((primeInterval M).card : ℝ)⁻¹ *
        ∑ p ∈ primeInterval M, ∑' r : ℤ,
          (if r = 0 then 0 else
            bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖) ≤
        16 * Cψ / (M : ℝ) ^ 2 :=
      calc ((primeInterval M).card : ℝ)⁻¹ *
            ∑ p ∈ primeInterval M, ∑' r : ℤ,
              (if r = 0 then 0 else
                bluhmGeneratorFourier (bluhmPrimeScale p k * r) * ‖𝓕 ψ (ξ - (p : ℝ) * r)‖)
          ≤ ((primeInterval M).card : ℝ)⁻¹ * ∑ _p ∈ primeInterval M, (16 * Cψ / (M : ℝ) ^ 2) := by
            gcongr with p hp; exact regime_small_xi hψ_bd hM2 h_small hp k
        _ = 16 * Cψ / (M : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]
    have htheta_lb : (M : ℝ)⁻¹ ≤ bluhmTheta k ξ :=
      inv_le_bluhmTheta_of_one_add_le hM_pos (by linarith) k
    have hM_bd : 16 * Cψ / δ ≤ M := (le_max_left _ _).trans ((le_max_left K_lin 16).trans hM_lin)
    have hfin : 16 * Cψ / (M : ℝ) ^ 2 ≤ δ * (M : ℝ)⁻¹ := by
      rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]
      have hmul_bd : 16 * Cψ ≤ δ * M := ((div_le_iff₀ hδ).mp hM_bd).trans_eq (mul_comm _ _)
      nlinarith [inv_mul_cancel₀ hM_pos.ne']
    exact hatom.trans (hfin.trans (mul_le_mul_of_nonneg_left htheta_lb hδ.le))
  · rcases le_or_gt |ξ| ((2 * (M : ℝ)) ^ (2 + k)) with h_mid | h_large
    · have hmid := regime_mid_xi hCψ hc₀ hψ_bd hM4 hcard h_mid
      have hrpow_lb : (4 * (M : ℝ))⁻¹ ≤ (1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) := by
        have h1 : 1 + |ξ| ≤ (4 * (M : ℝ)) ^ (2 + k) := by
          have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (2 + k) := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 2 + k)
            linarith
          have h1le : 1 ≤ (2 * (M : ℝ)) ^ (2 + k) := one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 * M)
          calc 1 + |ξ| ≤ 2 * (2 * (M : ℝ)) ^ (2 + k) := by linarith
            _ ≤ (2 : ℝ) ^ (2 + k) * (2 * (M : ℝ)) ^ (2 + k) := by gcongr
            _ = (4 * (M : ℝ)) ^ (2 + k) := by rw [← mul_pow]; ring_nf
        have hpow_rpow : ((4 * (M : ℝ)) ^ (2 + k)) ^ (-(1 / (2 + (k : ℝ)))) = (4 * (M : ℝ))⁻¹ := by
          rw [← Real.rpow_natCast (4 * (M : ℝ)) (2 + k), ← Real.rpow_mul (by positivity)]
          have hne : (2 + (k : ℝ)) ≠ 0 := by positivity
          have : ((2 + k : ℕ) : ℝ) * (-(1 / (2 + (k : ℝ)))) = -1 := by push_cast; field_simp
          rw [this, Real.rpow_neg_one]
        rw [← hpow_rpow]
        exact Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg ξ]) h1
          (neg_nonpos.mpr (by positivity))
      have hlog1_lb : Real.log (M : ℝ) / 2 ≤ Real.log (Real.exp 1 + |ξ|) := by
        have hlog2_le : Real.log 2 ≤ Real.log (M : ℝ) / 2 := by
          rw [le_div_iff₀ (by norm_num), show Real.log 2 * 2 = Real.log ((2 : ℝ) ^ 2) by
            rw [Real.log_pow]; norm_num; ring]
          exact Real.log_le_log (by norm_num) (by linarith)
        have : Real.log (M : ℝ) / 2 ≤ Real.log ((M : ℝ) / 2) := by
          rw [Real.log_div hM_pos.ne' (by norm_num)]; linarith
        exact this.trans (Real.log_le_log (by positivity) (by linarith [Real.exp_pos 1]))
      have hlog2_lb : Real.log (Real.log ((M : ℝ) / 2)) ≤
          Real.log (Real.exp 1 + Real.log (Real.exp 1 + |ξ|)) := by
        refine Real.log_le_log hlogM2_pos ?_
        have := Real.log_le_log (by positivity) (by linarith [Real.exp_pos 1] :
          (M : ℝ) / 2 ≤ Real.exp 1 + |ξ|)
        linarith [Real.exp_pos 1]
      have htheta_mid :
          (8 * (M : ℝ))⁻¹ * Real.log (M : ℝ) * Real.log (Real.log ((M : ℝ) / 2)) ≤
            bluhmTheta k ξ := by
        rw [bluhmTheta_def]
        have h3 : 0 ≤ Real.log (Real.log ((M : ℝ) / 2)) :=
          le_trans (le_trans (by positivity) (le_max_left _ _)) hlog2
        calc (8 * (M : ℝ))⁻¹ * Real.log (M : ℝ) * Real.log (Real.log ((M : ℝ) / 2))
            = (4 * (M : ℝ))⁻¹ * (Real.log (M : ℝ) / 2) * Real.log (Real.log ((M : ℝ) / 2)) := by
                ring
          _ ≤ (1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) * Real.log (Real.exp 1 + |ξ|) *
                Real.log (Real.exp 1 + Real.log (Real.exp 1 + |ξ|)) := by
              gcongr
              exact mul_nonneg (by positivity) (by linarith [one_le_log_exp_add_abs ξ])
      have hp1 : (20 * (3 + (k : ℝ)) * Cψ / c₀) * Real.log (M : ℝ) / (M : ℝ) ≤
          (δ / 2) * bluhmTheta k ξ := by
        have hlog_ge : 320 * (3 + (k : ℝ)) * Cψ / (c₀ * δ) ≤ Real.log (Real.log ((M : ℝ) / 2)) :=
          (le_max_left _ _).trans hlog2
        have hmul : 320 * (3 + (k : ℝ)) * Cψ / c₀ ≤ δ * Real.log (Real.log ((M : ℝ) / 2)) := by
          rw [← div_div] at hlog_ge
          exact ((div_le_iff₀ hδ).mp hlog_ge).trans_eq (mul_comm _ _)
        calc (20 * (3 + (k : ℝ)) * Cψ / c₀) * Real.log (M : ℝ) / (M : ℝ)
            = (320 * (3 + (k : ℝ)) * Cψ / c₀) * ((16 * (M : ℝ))⁻¹ * Real.log (M : ℝ)) := by ring
          _ ≤ (δ * Real.log (Real.log ((M : ℝ) / 2))) *
                ((16 * (M : ℝ))⁻¹ * Real.log (M : ℝ)) := by gcongr
          _ = (δ / 2) * ((8 * (M : ℝ))⁻¹ * Real.log (M : ℝ) *
                Real.log (Real.log ((M : ℝ) / 2))) := by ring
          _ ≤ (δ / 2) * bluhmTheta k ξ := by gcongr
      have hp2 : 16 * Cψ / (M : ℝ) ^ 3 ≤ (δ / 2) * bluhmTheta k ξ := by
        have hM_bd : 128 * Cψ / δ ≤ M :=
          (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left K_lin 16).trans hM_lin))
        have hstep : 16 * Cψ / (M : ℝ) ^ 3 ≤ (δ / 2) * (4 * (M : ℝ))⁻¹ := by
          have hmul_bd : 128 * Cψ ≤ δ * M := ((div_le_iff₀ hδ).mp hM_bd).trans_eq (mul_comm _ _)
          rw [div_le_iff₀ (pow_pos hM_pos 3)]
          have hrhs : (δ / 2) * (4 * (M : ℝ))⁻¹ * (M : ℝ) ^ 3 = δ * (M : ℝ) ^ 2 / 8 := by
            field_simp [hM_pos.ne']; ring
          rw [hrhs]; nlinarith
        exact hstep.trans (mul_le_mul_of_nonneg_left (hrpow_lb.trans (rpow_neg_le_bluhmTheta k ξ))
          (by positivity))
      exact hmid.trans (by linarith)
    · have hlg := regime_large_xi hCψ hC₁ hF_bd hc₀ hψ_bd hM4 hcard h_large
      have hξ_ge1 : 1 ≤ |ξ| := by
        have : (1 : ℝ) ≤ (2 * (M : ℝ)) ^ (2 + k) := one_le_pow₀ (by linarith); linarith
      have hrpow_bd : (M : ℝ) ^ (1 + k) / |ξ| ≤ 2 * (1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) := by
        have hM_pow : ((M : ℝ) ^ (1 + k)) ^ (2 + k) ≤ (1 + |ξ|) ^ (1 + k) := by
          rw [← pow_mul, mul_comm (1 + k) (2 + k), pow_mul]
          refine pow_le_pow_left₀ (by positivity) ?_ (1 + k)
          have h2 : (M : ℝ) ^ (2 + k) ≤ (2 * (M : ℝ)) ^ (2 + k) :=
            pow_le_pow_left₀ hM_pos.le (by linarith) _
          linarith
        have hMk : (M : ℝ) ^ (1 + k) ≤ (1 + |ξ|) ^ (((1 + k : ℝ)) / (2 + (k : ℝ))) := by
          have h1 : (((M : ℝ) ^ (1 + k)) ^ (2 + k : ℕ) : ℝ) ^ (1 / (2 + (k : ℝ))) =
              (M : ℝ) ^ (1 + k) := by
            rw [← Real.rpow_natCast _ (2 + k), ← Real.rpow_mul (by positivity)]
            have hne : (2 + (k : ℝ)) ≠ 0 := by positivity
            have : ((2 + k : ℕ) : ℝ) * (1 / (2 + (k : ℝ))) = 1 := by push_cast; field_simp
            rw [this, Real.rpow_one]
          have h2 : ((1 + |ξ|) ^ (1 + k : ℕ) : ℝ) ^ (1 / (2 + (k : ℝ))) =
              (1 + |ξ|) ^ (((1 + k : ℝ)) / (2 + (k : ℝ))) := by
            rw [← Real.rpow_natCast _ (1 + k), ← Real.rpow_mul (by linarith [abs_nonneg ξ])]
            push_cast; ring_nf
          rw [← h1, ← h2]
          exact Real.rpow_le_rpow (by positivity) hM_pow (by positivity)
        have hexp : (((1 + k : ℝ)) / (2 + (k : ℝ))) = 1 + (-(1 / (2 + (k : ℝ)))) := by
          field_simp [show (2 + (k : ℝ)) ≠ 0 by positivity]; ring
        rw [hexp, Real.rpow_add (by linarith [abs_nonneg ξ]), Real.rpow_one] at hMk
        have h1xi : (1 + |ξ|) / |ξ| ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        calc (M : ℝ) ^ (1 + k) / |ξ|
            ≤ (1 + |ξ|) * (1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) / |ξ| := by gcongr
          _ = ((1 + |ξ|) / |ξ|) * (1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) := by ring
          _ ≤ 2 * (1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) := by gcongr
      have hlog_xi : Real.log (3 * |ξ| / 2) ≤ 2 * Real.log (Real.exp 1 + |ξ|) := by
        have hle : 3 * |ξ| / 2 ≤ (Real.exp 1 + |ξ|) ^ 2 := by
          have hexp2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
          nlinarith [abs_nonneg ξ]
        calc Real.log (3 * |ξ| / 2) ≤ Real.log ((Real.exp 1 + |ξ|) ^ 2) :=
              Real.log_le_log (by linarith) hle
          _ = 2 * Real.log (Real.exp 1 + |ξ|) := by rw [Real.log_pow]; norm_num
      have hloglog_xi : Real.log (Real.log (M : ℝ)) ≤
          Real.log (Real.exp 1 + Real.log (Real.exp 1 + |ξ|)) := by
        refine Real.log_le_log hlogM_pos ?_
        have hM_lt_xi : (M : ℝ) < |ξ| :=
          ((by linarith : (M : ℝ) ≤ 2 * M).trans_eq (pow_one _).symm |>.trans
            (pow_le_pow_right₀ (by linarith) (by omega))).trans_lt h_large
        have h1 : Real.log (M : ℝ) ≤ Real.log (Real.exp 1 + |ξ|) :=
          Real.log_le_log hM_pos (by linarith [Real.exp_pos 1])
        linarith [Real.exp_pos 1]
      have hp1 : (10 * Cψ * C₁ * (2 : ℝ) ^ (1 + k) / c₀) *
            ((M : ℝ) ^ (1 + k) / |ξ|) * Real.log (3 * |ξ| / 2) ≤
          (δ / 2) * bluhmTheta k ξ := by
        have hlog_ge : 80 * Cψ * C₁ * (2 : ℝ) ^ (1 + k) / (c₀ * δ) ≤ Real.log (Real.log (M : ℝ)) :=
          (le_max_right _ _).trans (hlog2.trans hlog_log_mono)
        have hmul : 80 * Cψ * C₁ * (2 : ℝ) ^ (1 + k) / c₀ ≤ δ * Real.log (Real.log (M : ℝ)) := by
          rw [← div_div] at hlog_ge
          exact ((div_le_iff₀ hδ).mp hlog_ge).trans_eq (mul_comm _ _)
        have htheta_ge : (1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) * Real.log (Real.exp 1 + |ξ|) *
            Real.log (Real.log (M : ℝ)) ≤ bluhmTheta k ξ := by
          rw [bluhmTheta_def]
          exact mul_le_mul_of_nonneg_left hloglog_xi
            (mul_nonneg (by positivity) (by linarith [one_le_log_exp_add_abs ξ]))
        have hlog_xi_nn : 0 ≤ Real.log (3 * |ξ| / 2) := Real.log_nonneg (by linarith)
        calc (10 * Cψ * C₁ * (2 : ℝ) ^ (1 + k) / c₀) *
              ((M : ℝ) ^ (1 + k) / |ξ|) * Real.log (3 * |ξ| / 2)
            ≤ (10 * Cψ * C₁ * (2 : ℝ) ^ (1 + k) / c₀) *
                (2 * (1 + |ξ|) ^ (-(1 / (2 + (k : ℝ))))) *
                (2 * Real.log (Real.exp 1 + |ξ|)) := by gcongr
          _ = (80 * Cψ * C₁ * (2 : ℝ) ^ (1 + k) / c₀) / 2 *
                ((1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) * Real.log (Real.exp 1 + |ξ|)) := by ring
          _ ≤ (δ * Real.log (Real.log (M : ℝ))) / 2 *
                ((1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) * Real.log (Real.exp 1 + |ξ|)) := by
              gcongr
              exact mul_nonneg (by positivity) (by linarith [one_le_log_exp_add_abs ξ])
          _ = (δ / 2) * ((1 + |ξ|) ^ (-(1 / (2 + (k : ℝ)))) * Real.log (Real.exp 1 + |ξ|) *
                Real.log (Real.log (M : ℝ))) := by ring
          _ ≤ (δ / 2) * bluhmTheta k ξ := by gcongr
      have hp2 : 32 * Cψ / ((M : ℝ) * |ξ|) ≤ (δ / 2) * bluhmTheta k ξ := by
        have hM_bd : 176 * Cψ / δ ≤ M :=
          (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left K_lin 16).trans hM_lin))
        have htheta_ge : (2 * |ξ|)⁻¹ ≤ bluhmTheta k ξ :=
          inv_le_bluhmTheta_of_one_add_le (by linarith) (by linarith) k
        have hstep : 32 * Cψ / ((M : ℝ) * |ξ|) ≤ (δ / 2) * (2 * |ξ|)⁻¹ := by
          have hmul_bd : 176 * Cψ ≤ δ * M := ((div_le_iff₀ hδ).mp hM_bd).trans_eq (mul_comm _ _)
          rw [div_le_iff₀ (by positivity)]
          have hrhs : (δ / 2) * (2 * |ξ|)⁻¹ * ((M : ℝ) * |ξ|) = δ * M / 4 := by
            field_simp [(by linarith : |ξ| ≠ 0)]; ring
          rw [hrhs]; linarith
        exact hstep.trans (mul_le_mul_of_nonneg_left htheta_ge (by positivity))
      exact hlg.trans (by linarith)

end Fourier
