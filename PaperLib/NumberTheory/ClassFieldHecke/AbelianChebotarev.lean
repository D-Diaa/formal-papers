module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.ClassFieldHecke.AbelianChebotarevAux
import PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Effective Abelian Chebotarev Prime-Ideal Counting Lower Bound

This module proves an unconditional, (under standard Lean axioms) effective Chebotarev prime-ideal
counting lower bound
for finite abelian extensions `F / K` of a fixed number field `K`, uniform in the extension degree
`[F : K]` and admissible modulus `𝔪` up to subexponential size `exp(C √(log T))`.

## Main declarations

- `NumberField.Chebotarev.exists_pos_card_degOne_frobeniusPrimeSet_ge_rpow`:
  for any fixed number field `K`, `C > 0`, and `lam < 1`, there exist `c > 0` and `T₀ ≥ 2` such
  that for every `T ≥ T₀`, every finite abelian extension `F / K` with admissible modulus `𝔪`
  satisfying `N(𝔪_f) ≤ exp(C √(log T))` and `[F : K] ≤ exp(C √(log T))`, and every
  `σ ∈ Gal(F / K)`, at least `c * T ^ lam` degree-one unramified primes `𝔮 ∉ 𝔪.support` with
  `N(𝔮) ≤ T` have Frobenius `ConjClasses.mk σ`.
- `NumberField.Chebotarev.exists_pos_card_degOne_frobeniusPrimeSet_Ioc_ge_rpow`:
  variant imposing an additional lower cutoff `M < N(𝔮) ≤ T` for any `M ≤ √T`.
- `NumberField.Chebotarev.exists_pos_card_degOne_frobeniusPrimeSet_rat_witness`:
  concrete non-vacuity witness instantiating the main theorem at `K = F = ℚ`, `𝔪 = 1`, `σ = 1`,
  `C = 1`, and `lam = 1 / 2`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField Set
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators NumberField nonZeroDivisors Topology

namespace NumberField.Chebotarev

/-! ### 1. Stark Siegel-zero bound and main effective abelian Chebotarev theorems -/

section SiegelZeroAndMainTheorems

private lemma abelianAnalyticConductor_le_modulusAnalyticConductor {K F : Type}
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]
    {𝔪 : Modulus K} (h𝔪 : IsAdmissibleModulus K F 𝔪) :
    abelianAnalyticConductor K F ≤ modulusAnalyticConductor K 𝔪 := by
  rw [abelianAnalyticConductor_def, modulusAnalyticConductor_def]
  refine Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ ((maxConductorNorm_le_iff K F).mpr fun ψ ↦ ?_))
  rw [← of_artinRayClassCharacter h𝔪 ψ]; exact absNorm_primitive_conductor_le _

private lemma one_sub_siegelZero_ge_of_isAdmissibleModulus :
    ∃ c_S > (0 : ℝ),
      ∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F]
        [Algebra K F] [IsAbelianGalois K F] {𝔪 : Modulus K} (h𝔪 : IsAdmissibleModulus K F 𝔪)
        (ψ₁ : (F ≃ₐ[K] F) →* ℂˣ) (β₁ : ℝ),
        IsRealGaloisChar (artinRayClassCharacter h𝔪 ψ₁) → 0 < β₁ → β₁ < 1 →
        rayClassHeckeL (artinRayClassCharacter h𝔪 ψ₁) (β₁ : ℂ) = 0 →
          c_S / ((max (modulusAnalyticConductor K 𝔪 : ℝ) 2) ^ 2 *
            Real.log (max (modulusAnalyticConductor K 𝔪 : ℝ) 2)) ≤ 1 - β₁ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ⟨c_S, hcS, hStark⟩, _⟩ :=
    heckeContinuation_and_zeroExplicit_corollaries.{0, 0}
  refine ⟨c_S, hcS, fun K F _ _ _ _ _ _ 𝔪 h𝔪 ψ₁ β₁ hreal hβ0 hβ1 hzero ↦ ?_⟩
  have hreal_ψ : IsRealGaloisChar ψ₁ := by
    rw [isRealGaloisChar_iff] at hreal ⊢
    exact artinRayClassCharacter_injective h𝔪 (by rw [map_pow, hreal, map_one])
  have hab_zero : abelianHeckeL K F ψ₁ (β₁ : ℂ) = 0 := by
    rwa [abelianHeckeL_def, ← of_artinRayClassCharacter h𝔪 ψ₁, ← rayClassHeckeL_def]
  have hF_gt : 1 < Module.finrank ℚ F := by
    by_contra hle
    have hF1 : Module.finrank ℚ F = 1 := le_antisymm (by omega) Module.finrank_pos
    have hmul := Module.finrank_mul_finrank ℚ K F; rw [hF1] at hmul
    have hK1 : Module.finrank ℚ K = 1 := by
      have : 0 < Module.finrank K F := Module.finrank_pos; nlinarith
    have hKF1 : Module.finrank K F = 1 := by nlinarith
    have hsub : Subsingleton (F ≃ₐ[K] F) :=
      (Nat.card_eq_one_iff_unique.mp (by rw [IsGalois.card_aut_eq_finrank, hKF1])).1
    have hψ1 : ψ₁ = 1 := MonoidHom.ext fun g ↦ by rw [Subsingleton.elim g 1, map_one, map_one]
    rw [hψ1, abelianHeckeL_one] at hab_zero
    have hsurj : Function.Surjective (Algebra.linearMap ℚ K) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Algebra.linearMap ℚ K)
        (by rw [Module.finrank_self, hK1])).mp (algebraMap ℚ K).injective
    let eQK : ℚ ≃ₐ[ℚ] K :=
      AlgEquiv.ofBijective (Algebra.ofId ℚ K) ⟨(algebraMap ℚ K).injective, hsurj⟩
    exact dedekindZetaC_rat_ne_zero_of_Ioo hβ0 hβ1
      (by rw [dedekindZetaC_eq_of_ringEquiv eQK.toRingEquiv]; exact hab_zero)
  have hQab2 : 2 ≤ abelianAnalyticConductor K F :=
    two_le_abelianAnalyticConductor_of_one_lt_finrank K F hF_gt
  have hbound := hStark K F hQab2 hreal_ψ hβ0 hβ1 hab_zero
  have hQle : (abelianAnalyticConductor K F : ℝ) ≤ max (modulusAnalyticConductor K 𝔪 : ℝ) 2 :=
    (Nat.cast_le.mpr (abelianAnalyticConductor_le_modulusAnalyticConductor h𝔪)).trans
      (le_max_left _ _)
  have hQab2R : (2 : ℝ) ≤ abelianAnalyticConductor K F := by exact_mod_cast hQab2
  have hlog_pos : 0 < Real.log (abelianAnalyticConductor K F : ℝ) := Real.log_pos (by linarith)
  refine (div_le_div_of_nonneg_left hcS.le (by positivity) ?_).trans hbound
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) hQle 2)
    (Real.log_le_log (by linarith) hQle) hlog_pos.le (by positivity)

private lemma explicit_formula_re_lower_bound {K F : Type}
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]
    {𝔪 : Modulus K} (h𝔪 : IsAdmissibleModulus K F 𝔪) (σ : F ≃ₐ[K] F)
    {x T_cut η δ₀ C_ZDE c_ZDE C_LO R : ℝ}
    (hx : Real.exp 6 ≤ x) (hTcut : 1 ≤ T_cut) (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 2)
    (hη0 : 0 < η) (hCZDE : 0 < C_ZDE) (hCLO : 0 < C_LO) (hR0 : 0 ≤ R)
    (hM_le : c_ZDE * Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
      T_cut ^ Module.finrank ℚ K) ≤ (1 / 2) * Real.log x)
    (isExc : RayClassCharacter 𝔪 → ℂ → Prop)
    (hmain : (Real.exp (-1) / 8) * (x / Real.log x ^ 2) * R ≤
      (bilatLaplace tentContourWeight (-(Real.log x : ℂ)) -
        ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) *
          ∑' ρ : ℂ, Set.indicator
            {ρ : ℂ | ρ ∈ criticalStrip ∧ isExc (artinRayClassCharacter h𝔪 ψ) ρ}
            (fun ρ ↦ (analyticOrderNatAt (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) ρ : ℂ) *
              bilatLaplace tentContourWeight (-ρ * (Real.log x : ℂ))) ρ).re)
    (hzero_gap : ∀ (ψ : (F ≃ₐ[K] F) →* ℂˣ) (ρ : ℂ),
      ρ ∈ criticalStrip → rayClassHeckeL (artinRayClassCharacter h𝔪 ψ) ρ = 0 →
      ¬ isExc (artinRayClassCharacter h𝔪 ψ) ρ → |ρ.im| ≤ T_cut → η ≤ 1 - ρ.re)
    (hzde_fam : ∀ σ' : ℝ, 1 - δ₀ ≤ σ' → σ' < 1 →
      ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ,
        (TauCeti.zeroCount (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) Set.univ
          {ρ ∈ zeroBox σ' T_cut | ¬ isExc (artinRayClassCharacter h𝔪 ψ) ρ} : ℝ) ≤
        C_ZDE * R * ((modulusAnalyticConductor K 𝔪 : ℝ) *
          T_cut ^ Module.finrank ℚ K) ^ (c_ZDE * (1 - σ')))
    (hband : ∀ (ψ : (F ≃ₐ[K] F) →* ℂˣ) (t : ℝ),
      (rayClassBandZeroCount (artinRayClassCharacter h𝔪 ψ) t 1 : ℝ) ≤
        C_LO * (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
          (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3)))
    (horig : ∀ ψ : (F ≃ₐ[K] F) →* ℂˣ,
      analyticOrderNatAt (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) 0 ≤ Module.finrank ℚ K)
    (hlogd : ∀ (ψ : (F ≃ₐ[K] F) →* ℂˣ) (t : ℝ),
      ‖-(deriv (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) (-1 / 2 + (t : ℂ) * Complex.I) /
          rayClassHeckeL (artinRayClassCharacter h𝔪 ψ) (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
        C_LO * (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
          (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3))) :
    (Real.exp (-1) / 8) * (x / Real.log x ^ 2) * R -
      (96 * C_ZDE * Real.exp (1 / 2) * R * (x / Real.log x ^ 2) *
        Real.exp (-(1 / 2) * η * Real.log x) +
      5 * (Module.finrank K F : ℝ) * C_LO * T_cut *
        (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
          (Module.finrank ℚ K : ℝ) * Real.log (T_cut + 4)) *
        Real.exp ((1 - δ₀) * Real.log x) +
      16 * (Module.finrank K F : ℝ) * C_LO *
        (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) + 8 * (Module.finrank ℚ K : ℝ)) *
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
        (x / Real.log x ^ 2) * T_cut ^ (-(1 / 4 : ℝ))) -
      (Module.finrank K F : ℝ) * ((Module.finrank ℚ K : ℝ) +
        8 * C_LO * (8 * Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
          32 * (Module.finrank ℚ K : ℝ)) *
          (∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))) / Real.log x ^ 2) ≤
      ((Real.log x : ℂ)⁻¹ *
        ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) *
          ∑ᶠ n : ℕ, rayClassLogDerivCoeff (artinRayClassCharacter h𝔪 ψ) n *
            (tentContourWeight (Real.log (n : ℝ) / Real.log x) : ℂ)).re := by
  classical
  obtain ⟨_, _, _, _, hExp, _⟩ := heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (6 : ℝ)]) hx
  let zTerm (ψ : (F ≃ₐ[K] F) →* ℂˣ) (ρ : ℂ) : ℂ :=
    (analyticOrderNatAt (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) ρ : ℂ) *
      bilatLaplace tentContourWeight (-ρ * (Real.log x : ℂ))
  let excT (ψ : (F ≃ₐ[K] F) →* ℂˣ) (ρ : ℂ) : ℂ :=
    Set.indicator {ρ : ℂ | ρ ∈ criticalStrip ∧ isExc (artinRayClassCharacter h𝔪 ψ) ρ}
      (zTerm ψ) ρ
  let nonExcT (ψ : (F ≃ₐ[K] F) →* ℂˣ) (ρ : ℂ) : ℂ :=
    Set.indicator {ρ : ℂ | ρ ∈ criticalStrip ∧ ¬ isExc (artinRayClassCharacter h𝔪 ψ) ρ}
      (zTerm ψ) ρ
  let restT (ψ : (F ≃ₐ[K] F) →* ℂˣ) : ℂ :=
    -((analyticOrderNatAt (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) 0 : ℂ) *
        bilatLaplace tentContourWeight 0) +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ,
        (-(deriv (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) (-1 / 2 + (t : ℂ) * Complex.I) /
            rayClassHeckeL (artinRayClassCharacter h𝔪 ψ) (-1 / 2 + (t : ℂ) * Complex.I))) *
          bilatLaplace tentContourWeight (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))
  have hsum_all (ψ : (F ≃ₐ[K] F) →* ℂˣ) :=
    (hExp K 𝔪 (artinRayClassCharacter h𝔪 ψ) isAdmissibleContourWeight_tentContourWeight hx1).1
  have hsum_non (ψ : (F ≃ₐ[K] F) →* ℂˣ) : Summable (nonExcT ψ) :=
    (hsum_all ψ).norm.of_norm_bounded fun ρ ↦ by
      dsimp only [nonExcT, zTerm]
      by_cases hcs : ρ ∈ criticalStrip
      · rw [Set.indicator_of_mem hcs]
        by_cases he : isExc (artinRayClassCharacter h𝔪 ψ) ρ
        · rw [Set.indicator_of_notMem (s := {ρ : ℂ | ρ ∈ criticalStrip ∧
            ¬ isExc (artinRayClassCharacter h𝔪 ψ) ρ}) (fun h ↦ h.2 he), norm_zero]
          exact norm_nonneg _
        · rw [Set.indicator_of_mem (s := {ρ : ℂ | ρ ∈ criticalStrip ∧
            ¬ isExc (artinRayClassCharacter h𝔪 ψ) ρ}) ⟨hcs, he⟩]
      · rw [Set.indicator_of_notMem (s := {ρ : ℂ | ρ ∈ criticalStrip ∧
          ¬ isExc (artinRayClassCharacter h𝔪 ψ) ρ}) (fun h ↦ hcs h.1), norm_zero]
        exact norm_nonneg _
  have hsum_exc (ψ : (F ≃ₐ[K] F) →* ℂˣ) : Summable (excT ψ) :=
    (hsum_all ψ).norm.of_norm_bounded fun ρ ↦ by
      dsimp only [excT, zTerm]
      by_cases hcs : ρ ∈ criticalStrip
      · rw [Set.indicator_of_mem hcs]
        by_cases he : isExc (artinRayClassCharacter h𝔪 ψ) ρ
        · rw [Set.indicator_of_mem (s := {ρ : ℂ | ρ ∈ criticalStrip ∧
            isExc (artinRayClassCharacter h𝔪 ψ) ρ}) ⟨hcs, he⟩]
        · rw [Set.indicator_of_notMem (s := {ρ : ℂ | ρ ∈ criticalStrip ∧
            isExc (artinRayClassCharacter h𝔪 ψ) ρ}) (fun h ↦ he h.2), norm_zero]
          exact norm_nonneg _
      · rw [Set.indicator_of_notMem (s := {ρ : ℂ | ρ ∈ criticalStrip ∧
          isExc (artinRayClassCharacter h𝔪 ψ) ρ}) (fun h ↦ hcs h.1), norm_zero]
        exact norm_nonneg _
  have htsum_split (ψ : (F ≃ₐ[K] F) →* ℂˣ) :
      (∑' ρ : ℂ, criticalStrip.indicator (zTerm ψ) ρ) =
        (∑' ρ : ℂ, excT ψ ρ) + ∑' ρ : ℂ, nonExcT ψ ρ := by
    rw [← (hsum_exc ψ).tsum_add (hsum_non ψ)]
    congr 1; funext ρ; dsimp only [excT, nonExcT]
    let S₁ : Set ℂ := {ρ : ℂ | ρ ∈ criticalStrip ∧ isExc (artinRayClassCharacter h𝔪 ψ) ρ}
    let S₂ : Set ℂ := {ρ : ℂ | ρ ∈ criticalStrip ∧ ¬ isExc (artinRayClassCharacter h𝔪 ψ) ρ}
    change criticalStrip.indicator (zTerm ψ) ρ = S₁.indicator (zTerm ψ) ρ + S₂.indicator (zTerm ψ) ρ
    by_cases hcs : ρ ∈ criticalStrip
    · rw [Set.indicator_of_mem hcs]
      by_cases he : isExc (artinRayClassCharacter h𝔪 ψ) ρ
      · rw [Set.indicator_of_mem (s := S₁) ⟨hcs, he⟩,
          Set.indicator_of_notMem (s := S₂) (fun h ↦ h.2 he), add_zero]
      · rw [Set.indicator_of_notMem (s := S₁) (fun h ↦ he h.2),
          Set.indicator_of_mem (s := S₂) ⟨hcs, he⟩, zero_add]
    · rw [Set.indicator_of_notMem hcs, Set.indicator_of_notMem (s := S₁) (fun h ↦ hcs h.1),
        Set.indicator_of_notMem (s := S₂) (fun h ↦ hcs h.1), add_zero]
  have hlhs_eq : ((Real.log x : ℂ)⁻¹ *
        ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) *
          ∑ᶠ n : ℕ, rayClassLogDerivCoeff (artinRayClassCharacter h𝔪 ψ) n *
            (tentContourWeight (Real.log (n : ℝ) / Real.log x) : ℂ)) =
      (bilatLaplace tentContourWeight (-(Real.log x : ℂ)) -
        ∑ ψ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * ∑' ρ, excT ψ ρ) -
      (∑ ψ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * ∑' ρ, nonExcT ψ ρ) +
      ∑ ψ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * restT ψ := by
    rw [Finset.mul_sum]
    have hterm : ∀ ψ : (F ≃ₐ[K] F) →* ℂˣ,
        (Real.log x : ℂ)⁻¹ * ((((ψ σ)⁻¹ : ℂˣ) : ℂ) *
          ∑ᶠ n : ℕ, rayClassLogDerivCoeff (artinRayClassCharacter h𝔪 ψ) n *
            (tentContourWeight (Real.log (n : ℝ) / Real.log x) : ℂ)) =
          (if ψ = 1 then bilatLaplace tentContourWeight (-(Real.log x : ℂ)) else 0) -
          (((ψ σ)⁻¹ : ℂˣ) : ℂ) * (∑' ρ, excT ψ ρ) -
          (((ψ σ)⁻¹ : ℂˣ) : ℂ) * (∑' ρ, nonExcT ψ ρ) +
          (((ψ σ)⁻¹ : ℂˣ) : ℂ) * restT ψ := fun ψ ↦ by
      have hf := (hExp K 𝔪 (artinRayClassCharacter h𝔪 ψ)
        isAdmissibleContourWeight_tentContourWeight hx1).2.2
      rw [mul_left_comm, hf, htsum_split ψ]
      have hind : (((ψ σ)⁻¹ : ℂˣ) : ℂ) * Set.indicator ({1} : Set (RayClassCharacter 𝔪))
          (fun _ ↦ bilatLaplace tentContourWeight (-(Real.log x : ℂ)))
            (artinRayClassCharacter h𝔪 ψ) =
          if ψ = 1 then bilatLaplace tentContourWeight (-(Real.log x : ℂ)) else 0 := by
        by_cases hψ : ψ = 1
        · subst hψ; simp [map_one]
        · have hne : artinRayClassCharacter h𝔪 ψ ≠ 1 := fun h ↦
            hψ (artinRayClassCharacter_injective h𝔪 (h.trans (map_one _).symm))
          simp [hψ, hne]
      dsimp only [restT]; rw [mul_add, mul_sub, mul_sub, hind]; ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [hlhs_eq, Complex.add_re, Complex.sub_re]
  have hnon_bound : ‖∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * ∑' ρ, nonExcT ψ ρ‖ ≤
      96 * C_ZDE * Real.exp (1 / 2) * R * (x / Real.log x ^ 2) *
        Real.exp (-(1 / 2) * η * Real.log x) +
      5 * (Module.finrank K F : ℝ) * C_LO * T_cut *
        (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
          (Module.finrank ℚ K : ℝ) * Real.log (T_cut + 4)) *
        Real.exp ((1 - δ₀) * Real.log x) +
      16 * (Module.finrank K F : ℝ) * C_LO *
        (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) + 8 * (Module.finrank ℚ K : ℝ)) *
        (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
        (x / Real.log x ^ 2) * T_cut ^ (-(1 / 4 : ℝ)) := by
    have hsum_norm : Summable (fun ρ : ℂ ↦ ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, ‖nonExcT ψ ρ‖) :=
      summable_sum fun ψ _ ↦ (hsum_non ψ).norm
    have htsum_le : ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, ∑' ρ, ‖nonExcT ψ ρ‖ ≤
        96 * C_ZDE * Real.exp (1 / 2) * R * (x / Real.log x ^ 2) *
          Real.exp (-(1 / 2) * η * Real.log x) +
        5 * (Module.finrank K F : ℝ) * C_LO * T_cut *
          (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
            (Module.finrank ℚ K : ℝ) * Real.log (T_cut + 4)) *
          Real.exp ((1 - δ₀) * Real.log x) +
        16 * (Module.finrank K F : ℝ) * C_LO *
          (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) + 8 * (Module.finrank ℚ K : ℝ)) *
          (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
          (x / Real.log x ^ 2) * T_cut ^ (-(1 / 4 : ℝ)) := by
      rw [← Summable.tsum_finsetSum fun ψ _ ↦ (hsum_non ψ).norm]
      refine le_of_tendsto hsum_norm.hasSum (Eventually.of_forall fun s ↦ ?_)
      rw [Finset.sum_comm]
      exact sum_nonExc_zeros_finset_le h𝔪 hx hTcut hδ0 hδ1 hη0 hCZDE hCLO hR0 hM_le
        hzero_gap hzde_fam hband s
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ψ _ ↦ ?_).trans htsum_le)
    rw [norm_mul, norm_inv_galoisChar_eq_one, one_mul]
    exact norm_tsum_le_tsum_norm (hsum_non ψ).norm
  have hrest_bound : ‖∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * restT ψ‖ ≤
      (Module.finrank K F : ℝ) * ((Module.finrank ℚ K : ℝ) +
        8 * C_LO * (8 * Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
          32 * (Module.finrank ℚ K : ℝ)) *
          (∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))) / Real.log x ^ 2) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ψ _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_galoisChar_eq_finrank_real]))
    rw [norm_mul, norm_inv_galoisChar_eq_one, one_mul]
    exact (norm_add_le _ _).trans (by
      rw [norm_neg]; exact contour_and_origin_norm_le h𝔪 hCLO hx horig hlogd ψ)
  have hmain' : (Real.exp (-1) / 8) * (x / Real.log x ^ 2) * R ≤
      (bilatLaplace tentContourWeight (-(Real.log x : ℂ)) -
        ∑ ψ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * ∑' ρ, excT ψ ρ).re := hmain
  have hnon_re := (Complex.re_le_norm
    (∑ ψ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * ∑' ρ, nonExcT ψ ρ)).trans hnon_bound
  have hrest_re : -(∑ ψ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) * restT ψ).re ≤ _ :=
    ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans hrest_bound
  linarith only [hmain', hnon_re, hrest_re]

private lemma explicit_formula_exists_R {K F : Type}
    [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]
    {𝔪 : Modulus K} (h𝔪 : IsAdmissibleModulus K F 𝔪) (σ : F ≃ₐ[K] F)
    {T T_cut u C₁ B₀ c' c_S c_R δ₀ C_ZDE c_ZDE C_LO : ℝ}
    (hT_ge6 : Real.exp 6 ≤ T) (hT_pos : 0 < T) (ha_eq : Real.log T = u ^ 2) (hu6 : 6 ≤ u)
    (hC₁_pos : 0 < C₁) (hB₀_pos : 0 < B₀) (hc'_pos : 0 < c')
    (hc'_cap : c' ≤ (1 / 2) * Real.log 3) (hcS_pos : 0 < c_S) (hcR_eq : c_R = min 1 c_S)
    (hTcut1 : 1 ≤ T_cut) (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 2)
    (hCZDE : 0 < C_ZDE) (hcZDE : 1 ≤ c_ZDE) (hCLO : 0 < C_LO)
    (hmaxQ_le : max (modulusAnalyticConductor K 𝔪 : ℝ) 2 ≤ Real.exp (C₁ * u))
    (hM3_le : (modulusAnalyticConductor K 𝔪 : ℝ) * (T_cut + 3) ^ Module.finrank ℚ K ≤
      Real.exp (B₀ * u))
    (hM_half : c_ZDE * Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
      T_cut ^ Module.finrank ℚ K) ≤ (1 / 2) * Real.log T)
    (hStark : ∀ (ψ₁ : (F ≃ₐ[K] F) →* ℂˣ) (β₁ : ℝ),
      IsRealGaloisChar (artinRayClassCharacter h𝔪 ψ₁) → 0 < β₁ → β₁ < 1 →
      rayClassHeckeL (artinRayClassCharacter h𝔪 ψ₁) (β₁ : ℂ) = 0 →
        c_S / ((max (modulusAnalyticConductor K 𝔪 : ℝ) 2) ^ 2 *
          Real.log (max (modulusAnalyticConductor K 𝔪 : ℝ) 2)) ≤ 1 - β₁)
    (hband : ∀ (ψ : (F ≃ₐ[K] F) →* ℂˣ) (t : ℝ),
      (rayClassBandZeroCount (artinRayClassCharacter h𝔪 ψ) t 1 : ℝ) ≤
        C_LO * (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
          (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3)))
    (horig : ∀ ψ : (F ≃ₐ[K] F) →* ℂˣ,
      analyticOrderNatAt (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) 0 ≤ Module.finrank ℚ K)
    (hlogd : ∀ (ψ : (F ≃ₐ[K] F) →* ℂˣ) (t : ℝ),
      ‖-(deriv (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) (-1 / 2 + (t : ℂ) * Complex.I) /
          rayClassHeckeL (artinRayClassCharacter h𝔪 ψ) (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
        C_LO * (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
          (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3)))
    (hWeiss : ∃ exc : Option (RayClassCharacter 𝔪 × ℝ),
      (∀ (χ₁ : RayClassCharacter 𝔪) (β₁ : ℝ), exc = some (χ₁, β₁) →
        IsRealGaloisChar χ₁ ∧
        1 - c' / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) * (3 : ℝ) ^ Module.finrank ℚ K) <
          β₁ ∧ β₁ < 1 ∧ rayClassHeckeL χ₁ (β₁ : ℂ) = 0 ∧
        deriv (rayClassHeckeL χ₁) (β₁ : ℂ) ≠ 0) ∧
      (∀ (χ : RayClassCharacter 𝔪) (ρ : ℂ), ρ ∈ criticalStrip → rayClassHeckeL χ ρ = 0 →
        (exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0) →
          c' / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
            (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re))
    (hZDE : ∀ σ' : ℝ, 1 - δ₀ ≤ σ' → σ' < 1 →
      (rayClassFamilyZeroCount K 𝔪 σ' T_cut : ℝ) ≤
        C_ZDE * ((modulusAnalyticConductor K 𝔪 : ℝ) *
          T_cut ^ Module.finrank ℚ K) ^ (c_ZDE * (1 - σ')) ∧
      ∀ (χ₁ : RayClassCharacter 𝔪) (β₁ : ℝ), IsRealGaloisChar χ₁ → 0 < β₁ → β₁ < 1 →
        rayClassHeckeL χ₁ (β₁ : ℂ) = 0 →
        (rayClassFamilyZeroCountExcept K 𝔪 χ₁ β₁ σ' T_cut : ℝ) ≤
          C_ZDE * min 1 ((1 - β₁) * Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
            T_cut ^ Module.finrank ℚ K)) *
          ((modulusAnalyticConductor K 𝔪 : ℝ) *
            T_cut ^ Module.finrank ℚ K) ^ (c_ZDE * (1 - σ'))) :
    ∃ R : ℝ, c_R * Real.exp (-(3 * C₁) * u) ≤ R ∧ R ≤ 1 ∧
      (Real.exp (-1) / 8) * (T / Real.log T ^ 2) * R -
        (96 * C_ZDE * Real.exp (1 / 2) * R * (T / Real.log T ^ 2) *
          Real.exp (-(1 / 2) * (c' / (B₀ * u)) * Real.log T) +
        5 * (Module.finrank K F : ℝ) * C_LO * T_cut *
          (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
            (Module.finrank ℚ K : ℝ) * Real.log (T_cut + 4)) *
          Real.exp ((1 - δ₀) * Real.log T) +
        16 * (Module.finrank K F : ℝ) * C_LO *
          (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) + 8 * (Module.finrank ℚ K : ℝ)) *
          (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
          (T / Real.log T ^ 2) * T_cut ^ (-(1 / 4 : ℝ))) -
        (Module.finrank K F : ℝ) * ((Module.finrank ℚ K : ℝ) +
          8 * C_LO * (8 * Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
            32 * (Module.finrank ℚ K : ℝ)) *
            (∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))) / Real.log T ^ 2) ≤
        ((Real.log T : ℂ)⁻¹ *
          ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) *
            ∑ᶠ n : ℕ, rayClassLogDerivCoeff (artinRayClassCharacter h𝔪 ψ) n *
              (tentContourWeight (Real.log (n : ℝ) / Real.log T) : ℂ)).re := by
  classical
  set nK : ℕ := Module.finrank ℚ K
  set Q : ℝ := (modulusAnalyticConductor K 𝔪 : ℝ)
  set η : ℝ := c' / (B₀ * u)
  have hQ1 : 1 ≤ Q := Nat.one_le_cast.mpr (one_le_modulusAnalyticConductor K 𝔪)
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hη_pos : 0 < η := div_pos hc'_pos (mul_pos hB₀_pos (by linarith only [hu6]))
  obtain ⟨exc, hexc_prop, hzfr⟩ := hWeiss
  have hη_le_zfr : ∀ ρ : ℂ, |ρ.im| ≤ T_cut →
      η ≤ c' / Real.log (Q * (|ρ.im| + 3) ^ nK) := fun ρ him ↦ by
    have habs : 0 ≤ |ρ.im| := abs_nonneg ρ.im
    have h3le : (3 : ℝ) ≤ Q * (|ρ.im| + 3) ^ nK := by
      have h1 : (3 : ℝ) ≤ (|ρ.im| + 3) ^ nK := le_trans (by linarith only [habs] :
        (3 : ℝ) ≤ (|ρ.im| + 3) ^ 1) (pow_le_pow_right₀ (by linarith only [habs])
          Module.finrank_pos)
      nlinarith only [hQ1, h1]
    refine div_le_div_of_nonneg_left hc'_pos.le (Real.log_pos (by linarith only [h3le])) ?_
    rw [← Real.log_exp (B₀ * u)]
    exact Real.log_le_log (by linarith only [h3le]) ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [habs]) (by linarith only [him] : |ρ.im| + 3 ≤ T_cut + 3)
        nK) (by linarith only [hQ1])).trans hM3_le)
  by_cases hcase : ∃ ψ₁ : (F ≃ₐ[K] F) →* ℂˣ, ∃ β₁ : ℝ,
      exc = some (artinRayClassCharacter h𝔪 ψ₁, β₁)
  · obtain ⟨ψ₁, β₁, hexc_eq⟩ := hcase
    obtain ⟨hreal₁, hβ₁_lo, hβ₁_lt1, hzero₁, hderiv₁⟩ := hexc_prop _ _ hexc_eq
    have hβ₁_pos : 0 < β₁ := by
      have h3 : (3 : ℝ) ≤ Q * (3 : ℝ) ^ nK := by
        have h1 : (3 : ℝ) ≤ (3 : ℝ) ^ nK :=
          le_trans (by norm_num : (3 : ℝ) ≤ (3 : ℝ) ^ 1)
            (pow_le_pow_right₀ (by norm_num) Module.finrank_pos)
        nlinarith only [hQ1, h1]
      have hlog_ge : Real.log 3 ≤ Real.log (Q * (3 : ℝ) ^ nK) := Real.log_le_log (by norm_num) h3
      have hfrac : c' / Real.log (Q * (3 : ℝ) ^ nK) ≤ 1 / 2 :=
        (div_le_iff₀ (lt_of_lt_of_le hlog3 hlog_ge)).mpr
          (by nlinarith only [hc'_cap, hlog_ge, hlog3])
      linarith only [hβ₁_lo, hfrac]
    set R : ℝ := min 1 ((1 - β₁) * Real.log T)
    have h1β₁ : c_S * Real.exp (-(3 * C₁) * u) ≤ 1 - β₁ := by
      have hmax2 : (2 : ℝ) ≤ max Q 2 := le_max_right Q 2
      have hden_le : (max Q 2) ^ 2 * Real.log (max Q 2) ≤ Real.exp (3 * C₁ * u) := by
        have hlogm : Real.log (max Q 2) ≤ Real.exp (C₁ * u) :=
          (Real.log_le_log (by linarith only [hmax2]) hmaxQ_le).trans
            ((Real.log_exp _).le.trans (by linarith only [Real.add_one_le_exp (C₁ * u)]))
        calc (max Q 2) ^ 2 * Real.log (max Q 2)
            ≤ (Real.exp (C₁ * u)) ^ 2 * Real.exp (C₁ * u) :=
              mul_le_mul (pow_le_pow_left₀ (by linarith only [hmax2]) hmaxQ_le 2) hlogm
                (Real.log_nonneg (by linarith only [hmax2])) (pow_nonneg (Real.exp_pos _).le 2)
          _ = Real.exp (3 * C₁ * u) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      have hden_pos : 0 < (max Q 2) ^ 2 * Real.log (max Q 2) :=
        mul_pos (pow_pos (by linarith only [hmax2]) 2) (Real.log_pos (by linarith only [hmax2]))
      have hdiv : c_S * Real.exp (-(3 * C₁) * u) ≤ c_S / ((max Q 2) ^ 2 * Real.log (max Q 2)) := by
        rw [show -(3 * C₁) * u = -(3 * C₁ * u) by ring, Real.exp_neg, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hcS_pos.le hden_pos hden_le
      exact hdiv.trans (hStark ψ₁ β₁ hreal₁ hβ₁_pos hβ₁_lt1 hzero₁)
    have hR_ge : c_R * Real.exp (-(3 * C₁) * u) ≤ R := by
      rw [hcR_eq]
      exact le_min
        ((mul_le_mul (min_le_left 1 c_S)
          (Real.exp_le_one_iff.mpr (by nlinarith only [hC₁_pos, hu6]))
          (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1))
        ((mul_le_mul_of_nonneg_right (min_le_right 1 c_S) (Real.exp_pos _).le).trans
          (h1β₁.trans (le_mul_of_one_le_right (by linarith only [hβ₁_lt1])
            (by rw [ha_eq]; nlinarith only [hu6]))))
    have hR0 : 0 ≤ R :=
      le_min zero_le_one
        (mul_nonneg (by linarith only [hβ₁_lt1]) (by rw [ha_eq]; exact sq_nonneg u))
    refine ⟨R, hR_ge, min_le_left _ _, explicit_formula_re_lower_bound h𝔪 σ hT_ge6 hTcut1 hδ0 hδ1
      hη_pos hCZDE hCLO hR0 hM_half
      (fun χ ρ ↦ χ = artinRayClassCharacter h𝔪 ψ₁ ∧ ρ = (β₁ : ℂ)) ?_ ?_ ?_ hband horig hlogd⟩
    · have hord1 := analyticOrderNatAt_eq_one_of_zero_deriv_ne_zero
        (analyticOnNhd_rayClassHeckeL_compl_one _ (β₁ : ℂ) fun h ↦
          hβ₁_lt1.ne (Complex.ofReal_inj.mp (h.trans Complex.ofReal_one.symm))) hzero₁ hderiv₁
      have htsum_eq : ∀ ψ : (F ≃ₐ[K] F) →* ℂˣ,
          (∑' ρ : ℂ, Set.indicator
            {ρ : ℂ | ρ ∈ criticalStrip ∧
              artinRayClassCharacter h𝔪 ψ = artinRayClassCharacter h𝔪 ψ₁ ∧ ρ = (β₁ : ℂ)}
            (fun ρ ↦ (analyticOrderNatAt (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) ρ : ℂ) *
              bilatLaplace tentContourWeight (-ρ * (Real.log T : ℂ))) ρ) =
          if ψ = ψ₁ then bilatLaplace tentContourWeight (-((β₁ * Real.log T : ℝ) : ℂ)) else 0 := by
        intro ψ
        let Sψ : Set ℂ := {ρ : ℂ | ρ ∈ criticalStrip ∧
          artinRayClassCharacter h𝔪 ψ = artinRayClassCharacter h𝔪 ψ₁ ∧ ρ = (β₁ : ℂ)}
        change (∑' ρ : ℂ, Sψ.indicator _ ρ) = _
        by_cases hψ : ψ = ψ₁
        · subst hψ
          have hcsβ : (β₁ : ℂ) ∈ criticalStrip := (mem_criticalStrip_iff _).mpr ⟨by simpa, by simpa⟩
          rw [ite_eq_left rfl, tsum_eq_single (β₁ : ℂ) (fun ρ hρ ↦
            Set.indicator_of_notMem (s := Sψ) (fun h ↦ hρ h.2.2) _),
            Set.indicator_of_mem (s := Sψ) ⟨hcsβ, rfl, rfl⟩, hord1, Nat.cast_one, one_mul]
          congr 1; push_cast; ring
        · have hne : artinRayClassCharacter h𝔪 ψ ≠ artinRayClassCharacter h𝔪 ψ₁ := fun h ↦
            hψ (artinRayClassCharacter_injective h𝔪 h)
          rw [ite_eq_right hψ]
          calc _ = ∑' _ : ℂ, (0 : ℂ) := tsum_congr fun ρ ↦
                Set.indicator_of_notMem (s := Sψ) (fun h ↦ hne h.2.1) _
            _ = 0 := tsum_zero
      have hsum_exc : (∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (((ψ σ)⁻¹ : ℂˣ) : ℂ) *
          ∑' ρ : ℂ, Set.indicator
            {ρ : ℂ | ρ ∈ criticalStrip ∧
              artinRayClassCharacter h𝔪 ψ = artinRayClassCharacter h𝔪 ψ₁ ∧ ρ = (β₁ : ℂ)}
            (fun ρ ↦ (analyticOrderNatAt (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) ρ : ℂ) *
              bilatLaplace tentContourWeight (-ρ * (Real.log T : ℂ))) ρ) =
          (((ψ₁ σ)⁻¹ : ℂˣ) : ℂ) *
            bilatLaplace tentContourWeight (-((β₁ * Real.log T : ℝ) : ℂ)) := by
        simp_rw [htsum_eq, mul_ite, mul_zero]; simp
      rw [hsum_exc, Complex.sub_re, Complex.mul_re, bilatLaplace_tent_neg_ofReal_im, mul_zero,
        sub_zero]
      have hre_le1 : ((((ψ₁ σ)⁻¹ : ℂˣ) : ℂ)).re ≤ 1 :=
        (Complex.re_le_norm _).trans_eq (norm_inv_galoisChar_eq_one ψ₁ σ)
      have hbl_nn := bilatLaplace_tent_neg_ofReal_nonneg (β₁ * Real.log T)
      have hsub := re_bilatLaplace_tent_neg_sub_ge (a := Real.log T) (β := β₁)
        (by rw [ha_eq]; nlinarith only [hu6]) hβ₁_pos hβ₁_lt1
      rw [Real.exp_log hT_pos] at hsub; nlinarith only [hsub, hre_le1, hbl_nn]
    · intro ψ ρ hcs hz hnexc him
      refine (hη_le_zfr ρ him).trans (hzfr _ ρ hcs hz ?_)
      by_cases hre : artinRayClassCharacter h𝔪 ψ = artinRayClassCharacter h𝔪 ψ₁ ∧ ρ.re = β₁
      · right; intro him0; exact hnexc ⟨hre.1, Complex.ext (by simp [hre.2]) (by simp [him0])⟩
      · left; rw [hexc_eq]; intro h; exact hre (Prod.mk.inj (Option.some.inj h).symm)
    · intro σ' hσlo hσhi
      have hset : ∀ ψ : (F ≃ₐ[K] F) →* ℂˣ,
          TauCeti.zeroCount (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) Set.univ
            {ρ ∈ zeroBox σ' T_cut | ¬ (artinRayClassCharacter h𝔪 ψ =
              artinRayClassCharacter h𝔪 ψ₁ ∧ ρ = (β₁ : ℂ))} =
          if artinRayClassCharacter h𝔪 ψ = artinRayClassCharacter h𝔪 ψ₁ then
            TauCeti.zeroCount (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) Set.univ
              (zeroBox σ' T_cut \ {(β₁ : ℂ)})
          else rayClassZeroCount (artinRayClassCharacter h𝔪 ψ) σ' T_cut := fun ψ ↦ by
        by_cases h : artinRayClassCharacter h𝔪 ψ = artinRayClassCharacter h𝔪 ψ₁
        · rw [ite_eq_left h]; congr 1; ext ρ; simp [h]
        · rw [ite_eq_right h, rayClassZeroCount_def]; congr 1; ext ρ; simp [h]
      simp_rw [hset]
      have hlogle : Real.log (Q * T_cut ^ nK) ≤ Real.log T := by
        have hnn :=
          Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQ1 (one_le_pow₀ (n := nK) hTcut1))
        nlinarith only [hcZDE, hM_half, hnn]
      have hminle : min 1 ((1 - β₁) * Real.log (Q * T_cut ^ nK)) ≤ R :=
        min_le_min_left 1 (mul_le_mul_of_nonneg_left hlogle (by linarith only [hβ₁_lt1]))
      calc (∑ ψ, _ : ℝ) ≤ (rayClassFamilyZeroCountExcept K 𝔪
            (artinRayClassCharacter h𝔪 ψ₁) β₁ σ' T_cut : ℝ) := by
              exact_mod_cast sum_artin_zeroCount_le_familyExcept h𝔪 _ β₁ σ' T_cut
        _ ≤ C_ZDE * min 1 ((1 - β₁) * Real.log (Q * T_cut ^ nK)) *
              (Q * T_cut ^ nK) ^ (c_ZDE * (1 - σ')) :=
            (hZDE σ' hσlo hσhi).2 _ β₁ hreal₁ hβ₁_pos hβ₁_lt1 hzero₁
        _ ≤ C_ZDE * R * (Q * T_cut ^ nK) ^ (c_ZDE * (1 - σ')) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hminle hCZDE.le)
              (Real.rpow_nonneg (mul_nonneg (by linarith only [hQ1])
                (pow_nonneg (by linarith only [hTcut1]) _)) _)
  · push Not at hcase
    refine ⟨1, hcR_eq ▸ (mul_le_mul (min_le_left 1 c_S)
      (Real.exp_le_one_iff.mpr (by nlinarith only [hC₁_pos, hu6]))
      (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1), le_rfl,
      explicit_formula_re_lower_bound h𝔪 σ hT_ge6 hTcut1 hδ0 hδ1 hη_pos hCZDE hCLO zero_le_one
        hM_half (fun _ _ ↦ False) ?_ ?_ ?_ hband horig hlogd⟩
    · simp only [and_false, Set.ofPred_false, Set.indicator_empty, tsum_zero, mul_zero,
        Finset.sum_const_zero, sub_zero, mul_one]
      have hge := re_bilatLaplace_tent_neg_ge (a := Real.log T)
        (by rw [ha_eq]; nlinarith only [hu6])
      rw [Real.exp_log hT_pos] at hge
      have hnn : 0 ≤ T / Real.log T ^ 2 := div_nonneg hT_pos.le (sq_nonneg _)
      have hexp_nn : 0 ≤ Real.exp (-1 : ℝ) * (T / Real.log T ^ 2) :=
        mul_nonneg (Real.exp_pos (-1 : ℝ)).le hnn
      linarith only [hge, hexp_nn]
    · intro ψ ρ hcs hz _ him
      exact (hη_le_zfr ρ him).trans (hzfr _ ρ hcs hz (Or.inl fun h ↦ hcase ψ ρ.re h))
    · intro σ' hσlo hσhi
      simp_rw [not_false_eq_true, and_true, Set.ofPred_mem_eq, ← rayClassZeroCount_def, mul_one]
      exact (by exact_mod_cast sum_artin_zeroCount_le_family h𝔪 σ' T_cut :
          ∑ ψ : (F ≃ₐ[K] F) →* ℂˣ, (rayClassZeroCount (artinRayClassCharacter h𝔪 ψ) σ' T_cut : ℝ) ≤
            (rayClassFamilyZeroCount K 𝔪 σ' T_cut : ℝ)).trans
        (hZDE σ' hσlo hσhi).1

private lemma arithmetic_err_quad_bound
    {T u C₁ c_R K_max B_max α₀ K_i E_i α_i R Y : ℝ}
    (hu1 : 1 ≤ u) (hTR_ge : c_R * Real.exp (u ^ 2 - (3 * C₁ + 4) * u) ≤ (T / Real.log T ^ 2) * R)
    (hcR_pos : 0 < c_R) (hKmax_pos : 0 < K_max) (hα₀_pos : 0 < α₀)
    (hu_Bmax : 2 * B_max / α₀ ≤ u) (hu_Kmax : 2 * Real.log K_max / α₀ ≤ u)
    (hKi : K_i ≤ K_max) (hEi : E_i + (3 * C₁ + 4) ≤ B_max) (hαi : α₀ ≤ α_i)
    (hY : Y ≤ (c_R / 240) * K_i * Real.exp (E_i * u) * Real.exp ((1 - α_i) * u ^ 2)) :
    Y ≤ (1 / 240 : ℝ) * (T / Real.log T ^ 2) * R := by
  have hquad : K_i * Real.exp ((E_i + (3 * C₁ + 4)) * u) ≤ Real.exp (α_i * u ^ 2) := by
    calc K_i * Real.exp ((E_i + (3 * C₁ + 4)) * u)
        ≤ K_max * Real.exp (B_max * u) :=
          mul_le_mul hKi (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hKmax_pos.le
      _ ≤ Real.exp (α₀ * u ^ 2) := exp_quad_le hKmax_pos hα₀_pos hu1 hu_Bmax hu_Kmax
      _ ≤ Real.exp (α_i * u ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  refine hY.trans (le_trans ?_ ((mul_le_mul_of_nonneg_left hTR_ge
    (by norm_num : (0 : ℝ) ≤ 1 / 240)).trans_eq (by ring)))
  have h3 := mul_le_mul_of_nonneg_left hquad (by positivity :
    0 ≤ (c_R / 240) * Real.exp (-(3 * C₁ + 4) * u) * Real.exp ((1 - α_i) * u ^ 2))
  refine (le_of_eq ?_).trans (h3.trans_eq ?_)
  · have : Real.exp (-(3 * C₁ + 4) * u) * Real.exp ((E_i + (3 * C₁ + 4)) * u) =
        Real.exp (E_i * u) := by rw [← Real.exp_add]; congr 1; ring
    calc (c_R / 240) * K_i * Real.exp (E_i * u) * Real.exp ((1 - α_i) * u ^ 2)
        = (c_R / 240) * K_i *
            (Real.exp (-(3 * C₁ + 4) * u) * Real.exp ((E_i + (3 * C₁ + 4)) * u)) *
            Real.exp ((1 - α_i) * u ^ 2) := by rw [this]
      _ = _ := by ring
  · have : Real.exp (-(3 * C₁ + 4) * u) * Real.exp ((1 - α_i) * u ^ 2) *
        Real.exp (α_i * u ^ 2) = Real.exp (u ^ 2 - (3 * C₁ + 4) * u) := by
      simp only [← Real.exp_add]; congr 1; ring
    calc _ = (c_R / 240) * (Real.exp (-(3 * C₁ + 4) * u) * Real.exp ((1 - α_i) * u ^ 2) *
            Real.exp (α_i * u ^ 2)) := by ring
      _ = _ := by rw [this]; ring

private lemma arithmetic_err1_le {T u B₀ c' C_ZDE R K₁ : ℝ}
    (ha_eq : Real.log T = u ^ 2) (hT_pos : 0 < T) (hu1 : 1 ≤ u) (hB₀_pos : 0 < B₀)
    (hc'_pos : 0 < c') (hCZDE : 0 < C_ZDE) (hR0 : 0 ≤ R)
    (hK₁ : K₁ = 240 * 96 * C_ZDE * Real.exp (1 / 2))
    (hu_K1 : (2 * B₀ / c') * Real.log K₁ ≤ u) :
    96 * C_ZDE * Real.exp (1 / 2) * R * (T / Real.log T ^ 2) *
      Real.exp (-(1 / 2) * (c' / (B₀ * u)) * Real.log T) ≤
      (1 / 240 : ℝ) * (T / Real.log T ^ 2) * R := by
  have hK₁_pos : 0 < K₁ := by rw [hK₁]; positivity
  have hexp_1 : Real.exp (-(1 / 2) * (c' / (B₀ * u)) * Real.log T) ≤ K₁⁻¹ := by
    have hu_ne : u ≠ 0 := by linarith
    rw [show -(1 / 2) * (c' / (B₀ * u)) * Real.log T = -(c' / (2 * B₀) * u) by
      rw [ha_eq]; field_simp [hB₀_pos.ne', hu_ne],
      Real.exp_neg, ← Real.exp_log hK₁_pos]
    refine inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr ?_)
    have hmul := mul_le_mul_of_nonneg_left hu_K1 (by positivity : 0 ≤ c' / (2 * B₀))
    have heq : Real.log K₁ = c' / (2 * B₀) * (2 * B₀ / c' * Real.log K₁) := by
      field_simp [hB₀_pos.ne', hc'_pos.ne']
    exact heq.le.trans hmul
  have h1 := mul_le_mul_of_nonneg_left hexp_1
    (by positivity : 0 ≤ 96 * C_ZDE * Real.exp (1 / 2) * R * (T / Real.log T ^ 2))
  refine h1.trans_eq ?_
  have hK1_ne : 96 * C_ZDE * Real.exp (1 / 2) ≠ 0 := by positivity
  rw [hK₁]; field_simp [hK1_ne]

private lemma arithmetic_err2_le
    {T u C₁ A₀ c_R δ₀ C_LO nK deg Q T_cut R K₂ K_max B_max α₀ : ℝ}
    (hu6 : 6 ≤ u) (ha_eq : Real.log T = u ^ 2)
    (hC₁_pos : 0 < C₁) (hcR_pos : 0 < c_R) (hCLO : 0 < C_LO) (hnK_pos : 0 < nK)
    (hQ1 : 1 ≤ Q) (hTcut3 : 3 ≤ T_cut) (hα₀_pos : 0 < α₀) (hKmax_pos : 0 < K_max)
    (hA₀ : A₀ = 16 * C₁ + 8) (hTcut_eq : T_cut = Real.exp (A₀ * u))
    (hK₂ : K₂ = 240 * (5 * C_LO * (C₁ + nK * (A₀ + 2))) / c_R)
    (hK2_le : K₂ ≤ K_max) (hB1_le : 4 * C₁ + A₀ + 5 ≤ B_max) (hαδ : α₀ ≤ δ₀)
    (hu_Bmax : 2 * B_max / α₀ ≤ u) (hu_Kmax : 2 * Real.log K_max / α₀ ≤ u)
    (hlogQ_le : Real.log Q ≤ C₁ * u) (hdeg_le : deg ≤ Real.exp (C₁ * u))
    (hTR_ge : c_R * Real.exp (u ^ 2 - (3 * C₁ + 4) * u) ≤ (T / Real.log T ^ 2) * R) :
    5 * deg * C_LO * T_cut * (Real.log Q + nK * Real.log (T_cut + 4)) *
      Real.exp ((1 - δ₀) * Real.log T) ≤ (1 / 240 : ℝ) * (T / Real.log T ^ 2) * R := by
  have hu1 : 1 ≤ u := by linarith
  have hu_le_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  refine arithmetic_err_quad_bound (E_i := C₁ + A₀ + 1) (α_i := δ₀) hu1 hTR_ge hcR_pos hKmax_pos
    hα₀_pos hu_Bmax hu_Kmax hK2_le (by linarith) hαδ ?_
  have hT4 : Real.log (T_cut + 4) ≤ (A₀ + 2) * u := by
    rw [← Real.log_exp ((A₀ + 2) * u)]
    refine Real.log_le_log (by linarith) ?_
    calc T_cut + 4 ≤ 5 * T_cut := by linarith
      _ ≤ Real.exp (2 * u) * Real.exp (A₀ * u) := by
          rw [hTcut_eq]
          exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * u)])
            (Real.exp_pos _).le
      _ = Real.exp ((A₀ + 2) * u) := by rw [← Real.exp_add]; congr 1; ring
  have hA₀_pos : 0 < A₀ := by linarith
  have hlog_bd : Real.log Q + nK * Real.log (T_cut + 4) ≤ (C₁ + nK * (A₀ + 2)) * Real.exp u := by
    have h1 : Real.log Q + nK * Real.log (T_cut + 4) ≤ (C₁ + nK * (A₀ + 2)) * u := by
      have := mul_le_mul_of_nonneg_left hT4 hnK_pos.le
      linarith only [hlogQ_le, this]
    exact h1.trans (mul_le_mul_of_nonneg_left hu_le_exp (by positivity))
  have h1 : deg * T_cut * (Real.log Q + nK * Real.log (T_cut + 4)) ≤
      (C₁ + nK * (A₀ + 2)) * Real.exp ((C₁ + A₀ + 1) * u) := by
    calc _ ≤ Real.exp (C₁ * u) * Real.exp (A₀ * u) * ((C₁ + nK * (A₀ + 2)) * Real.exp u) := by
          rw [← hTcut_eq]
          exact mul_le_mul (mul_le_mul hdeg_le le_rfl (by linarith) (Real.exp_pos _).le) hlog_bd
            (add_nonneg hlogQ_nn (mul_nonneg hnK_pos.le
              (Real.log_nonneg (by linarith)))) (by positivity)
      _ = (C₁ + nK * (A₀ + 2)) * (Real.exp (C₁ * u) * Real.exp (A₀ * u) * Real.exp u) := by ring
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  rw [ha_eq]
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity :
    0 ≤ 5 * C_LO)) (Real.exp_pos ((1 - δ₀) * u ^ 2)).le
  have hK2_eq : (c_R / 240) * K₂ = 5 * C_LO * (C₁ + nK * (A₀ + 2)) := by
    rw [hK₂]; field_simp [hcR_pos.ne']
  rw [hK2_eq]
  calc _ = 5 * C_LO * (deg * T_cut * (Real.log Q + nK * Real.log (T_cut + 4))) *
          Real.exp ((1 - δ₀) * u ^ 2) := by ring
    _ ≤ _ := h2
    _ = _ := by ring

private lemma arithmetic_err3_le
    {T u C₁ A₀ c_R C_LO nK deg Q T_cut S_32 R K₃ : ℝ}
    (hu1 : 1 ≤ u) (hT_pos : 0 < T) (hC₁_pos : 0 < C₁) (hcR_pos : 0 < c_R) (hCLO : 0 < C_LO)
    (hnK_pos : 0 < nK) (hQ1 : 1 ≤ Q) (hS32_nn : 0 ≤ S_32)
    (hA₀ : A₀ = 16 * C₁ + 8) (hTcut_eq : T_cut = Real.exp (A₀ * u))
    (hK₃ : K₃ = 240 * 16 * C_LO * (C₁ + 8 * nK) * (S_32 + 1) / c_R)
    (hu_K3 : Real.log K₃ ≤ u) (hlogQ_le : Real.log Q ≤ C₁ * u)
    (hdeg_le : deg ≤ Real.exp (C₁ * u)) (hR_ge : c_R * Real.exp (-(3 * C₁) * u) ≤ R) :
    16 * deg * C_LO * (Real.log Q + 8 * nK) * S_32 *
      (T / Real.log T ^ 2) * T_cut ^ (-(1 / 4 : ℝ)) ≤
      (1 / 240 : ℝ) * (T / Real.log T ^ 2) * R := by
  have hu_le_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h1_le_exp : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp (by linarith)
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hK3_pos : 0 < K₃ := by rw [hK₃]; positivity
  have hK3_le : K₃ ≤ Real.exp u := by
    rw [← Real.exp_log hK3_pos]; exact Real.exp_le_exp.mpr hu_K3
  have hTrpow : T_cut ^ (-(1 / 4 : ℝ)) = Real.exp (-(4 * C₁ + 2) * u) := by
    rw [hTcut_eq, ← Real.exp_mul]; congr 1; rw [hA₀]; ring
  have hlog8 : Real.log Q + 8 * nK ≤ (C₁ + 8 * nK) * Real.exp u := by
    have h1 := mul_le_mul_of_nonneg_left hu_le_exp hC₁_pos.le
    have h2 := mul_le_mul_of_nonneg_left h1_le_exp (by positivity : 0 ≤ 8 * nK)
    linarith only [hlogQ_le, h1, h2]
  have hS32_le : S_32 ≤ S_32 + 1 := by linarith
  have hK3_eq : (c_R / 240) * K₃ = 16 * C_LO * (C₁ + 8 * nK) * (S_32 + 1) := by
    rw [hK₃]; field_simp [hcR_pos.ne']
  have hexp_comb : Real.exp u * (Real.exp (C₁ * u) * Real.exp u * Real.exp (-(4 * C₁ + 2) * u)) =
      Real.exp (-(3 * C₁) * u) := by simp only [← Real.exp_add]; congr 1; ring
  have hstep1 : 16 * deg * C_LO * (Real.log Q + 8 * nK) * S_32 ≤
      16 * Real.exp (C₁ * u) * C_LO * ((C₁ + 8 * nK) * Real.exp u) * (S_32 + 1) := by gcongr
  have hstep2 := mul_le_mul_of_nonneg_right hstep1
    (by positivity : 0 ≤ (T / Real.log T ^ 2) * Real.exp (-(4 * C₁ + 2) * u))
  have hstep3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK3_le
    (by positivity : 0 ≤ c_R / 240))
    (by positivity : 0 ≤ (Real.exp (C₁ * u) * Real.exp u * Real.exp (-(4 * C₁ + 2) * u)) *
      (T / Real.log T ^ 2))
  have hstep4 := mul_le_mul_of_nonneg_left hR_ge
    (by positivity : 0 ≤ (1 / 240 : ℝ) * (T / Real.log T ^ 2))
  calc 16 * deg * C_LO * (Real.log Q + 8 * nK) * S_32 *
        (T / Real.log T ^ 2) * T_cut ^ (-(1 / 4 : ℝ))
      = (16 * deg * C_LO * (Real.log Q + 8 * nK) * S_32) *
          ((T / Real.log T ^ 2) * Real.exp (-(4 * C₁ + 2) * u)) := by rw [hTrpow]; ring
    _ ≤ (16 * Real.exp (C₁ * u) * C_LO * ((C₁ + 8 * nK) * Real.exp u) * (S_32 + 1)) *
          ((T / Real.log T ^ 2) * Real.exp (-(4 * C₁ + 2) * u)) := hstep2
    _ = ((c_R / 240) * K₃) * ((Real.exp (C₁ * u) * Real.exp u * Real.exp (-(4 * C₁ + 2) * u)) *
          (T / Real.log T ^ 2)) := by rw [hK3_eq]; ring
    _ ≤ ((c_R / 240) * Real.exp u) *
          ((Real.exp (C₁ * u) * Real.exp u * Real.exp (-(4 * C₁ + 2) * u)) *
          (T / Real.log T ^ 2)) := hstep3
    _ = (1 / 240 : ℝ) * (T / Real.log T ^ 2) * (c_R * Real.exp (-(3 * C₁) * u)) := by
          rw [← hexp_comb]; ring
    _ ≤ (1 / 240 : ℝ) * (T / Real.log T ^ 2) * R := hstep4

private lemma arithmetic_err4_le
    {T u C₁ c_R C_LO nK deg Q I_32 R K₄ K_max B_max α₀ : ℝ}
    (hu1 : 1 ≤ u) (ha_eq : Real.log T = u ^ 2)
    (hC₁_pos : 0 < C₁) (hcR_pos : 0 < c_R) (hCLO : 0 < C_LO) (hnK_pos : 0 < nK)
    (hQ1 : 1 ≤ Q) (hI32_nn : 0 ≤ I_32) (hα₀_pos : 0 < α₀) (hKmax_pos : 0 < K_max)
    (hK₄ : K₄ = 240 * (nK + 8 * C_LO * (8 * C₁ + 32 * nK) * (I_32 + 1)) / c_R)
    (hK4_le : K₄ ≤ K_max) (hB2_le : 5 * C₁ + 6 ≤ B_max) (hαhalf : α₀ ≤ 1 / 2)
    (hu_Bmax : 2 * B_max / α₀ ≤ u) (hu_Kmax : 2 * Real.log K_max / α₀ ≤ u)
    (hlogQ_le : Real.log Q ≤ C₁ * u) (hdeg_le : deg ≤ Real.exp (C₁ * u))
    (hTR_ge : c_R * Real.exp (u ^ 2 - (3 * C₁ + 4) * u) ≤ (T / Real.log T ^ 2) * R) :
    deg * (nK + 8 * C_LO * (8 * Real.log Q + 32 * nK) * I_32 / Real.log T ^ 2) ≤
      (1 / 240 : ℝ) * (T / Real.log T ^ 2) * R := by
  have hu_le_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h1_le_exp : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp (by linarith)
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  refine arithmetic_err_quad_bound (E_i := C₁ + 1) (α_i := 1) hu1 hTR_ge hcR_pos hKmax_pos
    hα₀_pos hu_Bmax hu_Kmax hK4_le (by linarith) (by linarith) ?_
  have hdiv1 : 8 * C_LO * (8 * Real.log Q + 32 * nK) * I_32 / Real.log T ^ 2 ≤
      8 * C_LO * (8 * C₁ + 32 * nK) * (I_32 + 1) * Real.exp u := by
    have ha1 : (1 : ℝ) ≤ Real.log T ^ 2 := by
      rw [ha_eq]; exact one_le_pow₀ (one_le_pow₀ hu1)
    have h8 : 8 * Real.log Q + 32 * nK ≤ (8 * C₁ + 32 * nK) * Real.exp u := by
      have h1 := mul_le_mul_of_nonneg_left hu_le_exp (by positivity : 0 ≤ 8 * C₁)
      have h2 := mul_le_mul_of_nonneg_left h1_le_exp (by positivity : 0 ≤ 32 * nK)
      linarith only [hlogQ_le, h1, h2]
    have hI32_le : I_32 ≤ I_32 + 1 := by linarith
    calc _ ≤ 8 * C_LO * (8 * Real.log Q + 32 * nK) * I_32 / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one ha1
      _ ≤ 8 * C_LO * ((8 * C₁ + 32 * nK) * Real.exp u) * (I_32 + 1) := by rw [div_one]; gcongr
      _ = _ := by ring
  have hinner : nK + 8 * C_LO * (8 * Real.log Q + 32 * nK) * I_32 / Real.log T ^ 2 ≤
      (nK + 8 * C_LO * (8 * C₁ + 32 * nK) * (I_32 + 1)) * Real.exp u := by
    have h1 := mul_le_mul_of_nonneg_left h1_le_exp hnK_pos.le
    linarith only [hdiv1, h1]
  have hK4_eq : (c_R / 240) * K₄ = nK + 8 * C_LO * (8 * C₁ + 32 * nK) * (I_32 + 1) := by
    rw [hK₄]; field_simp [hcR_pos.ne']
  calc _ ≤ Real.exp (C₁ * u) *
        ((nK + 8 * C_LO * (8 * C₁ + 32 * nK) * (I_32 + 1)) * Real.exp u) :=
      mul_le_mul hdeg_le hinner (by positivity) (Real.exp_pos _).le
    _ = (c_R / 240) * K₄ * (Real.exp (C₁ * u) * Real.exp u) := by rw [hK4_eq]; ring
    _ = (c_R / 240) * K₄ * Real.exp ((C₁ + 1) * u) * Real.exp ((1 - 1) * u ^ 2) := by
      rw [← Real.exp_add, sub_self, zero_mul, Real.exp_zero, mul_one]; congr 2; ring

private lemma arithmetic_err5_le
    {T u C₁ c_R nK deg N_fin R K₅ K_max B_max α₀ : ℝ}
    (hu1 : 1 ≤ u) (ha_eq : Real.log T = u ^ 2) (hT_exp : Real.exp (u ^ 2) = T)
    (hC₁_pos : 0 < C₁) (hcR_pos : 0 < c_R) (hnK_pos : 0 < nK)
    (hN_nn : 0 ≤ N_fin) (hα₀_pos : 0 < α₀) (hKmax_pos : 0 < K_max)
    (hK₅ : K₅ = 720 * nK / c_R) (hK5_le : K₅ ≤ K_max) (hB2_le : 5 * C₁ + 6 ≤ B_max)
    (hαhalf : α₀ ≤ 1 / 2) (hu_Bmax : 2 * B_max / α₀ ≤ u)
    (hu_Kmax : 2 * Real.log K_max / α₀ ≤ u) (hdeg_le : deg ≤ Real.exp (C₁ * u))
    (hN_le : N_fin ≤ Real.exp (C₁ * u))
    (hTR_ge : c_R * Real.exp (u ^ 2 - (3 * C₁ + 4) * u) ≤ (T / Real.log T ^ 2) * R) :
    deg * nK * N_fin + 2 * deg * nK * Real.sqrt T * Real.log T ≤
      (1 / 240 : ℝ) * (T / Real.log T ^ 2) * R := by
  have hu_le_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  refine arithmetic_err_quad_bound (E_i := 2 * C₁ + 2) (α_i := 1 / 2) hu1 hTR_ge hcR_pos
    hKmax_pos hα₀_pos hu_Bmax hu_Kmax hK5_le (by linarith) hαhalf ?_
  have hsqrtT : Real.sqrt T = Real.exp ((1 / 2) * u ^ 2) := by
    rw [← hT_exp, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  have hu2 : Real.log T ≤ Real.exp (2 * u) := by
    rw [ha_eq, show (2 : ℝ) * u = (2 : ℕ) * u by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) hu_le_exp 2
  have h5a : deg * nK * N_fin ≤
      nK * Real.exp ((2 * C₁ + 2) * u) * Real.exp ((1 / 2) * u ^ 2) := by
    have h1 : deg * nK * N_fin ≤ Real.exp (C₁ * u) * nK * Real.exp (C₁ * u) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hdeg_le hnK_pos.le) hN_le hN_nn (by positivity)
    calc deg * nK * N_fin ≤ Real.exp (C₁ * u) * nK * Real.exp (C₁ * u) := h1
      _ = nK * Real.exp ((2 * C₁) * u) * 1 := by
          rw [show Real.exp (C₁ * u) * nK * Real.exp (C₁ * u) =
            nK * (Real.exp (C₁ * u) * Real.exp (C₁ * u)) by ring, ← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          hnK_pos.le) (Real.one_le_exp (by positivity)) zero_le_one (by positivity)
  have h5b : 2 * deg * nK * Real.sqrt T * Real.log T ≤
      2 * nK * Real.exp ((2 * C₁ + 2) * u) * Real.exp ((1 / 2) * u ^ 2) := by
    rw [hsqrtT]
    have hlogT_nn : 0 ≤ Real.log T := by rw [ha_eq]; positivity
    have hexp_le : (C₁ + 2) * u ≤ (2 * C₁ + 2) * u := by nlinarith
    calc _ ≤ 2 * Real.exp (C₁ * u) * nK * Real.exp ((1 / 2) * u ^ 2) * Real.exp (2 * u) := by
          gcongr
      _ = 2 * nK * Real.exp ((C₁ + 2) * u) * Real.exp ((1 / 2) * u ^ 2) := by
          rw [show 2 * Real.exp (C₁ * u) * nK * Real.exp ((1 / 2) * u ^ 2) *
              Real.exp (2 * u) = 2 * nK * (Real.exp (C₁ * u) * Real.exp (2 * u)) *
              Real.exp ((1 / 2) * u ^ 2) by ring, ← Real.exp_add]; congr 3; ring
      _ ≤ _ := by gcongr
  have hK5_eq : (c_R / 240) * K₅ = 3 * nK := by rw [hK₅]; field_simp [hcR_pos.ne']; ring
  have h12 : (1 - 1 / 2 : ℝ) * u ^ 2 = (1 / 2 : ℝ) * u ^ 2 := by ring
  refine (add_le_add h5a h5b).trans_eq ?_; rw [hK5_eq, h12]; ring

private lemma arithmetic_final_step
    {T u C₁ c_R deg K₆ K_max B_max α₀ R Sgood_card lam : ℝ}
    (hu1 : 1 ≤ u) (hT_exp : Real.exp (u ^ 2) = T)
    (hC₁_pos : 0 < C₁) (hcR_pos : 0 < c_R) (hdeg_pos : 0 < deg)
    (hα₀_pos : 0 < α₀) (hKmax_pos : 0 < K_max)
    (hK₆ : K₆ = 48 / c_R) (hK6_le : K₆ ≤ K_max) (hB2_le : 5 * C₁ + 6 ≤ B_max)
    (hαlam : α₀ ≤ 1 - lam) (hu_Bmax : 2 * B_max / α₀ ≤ u) (hu_Kmax : 2 * Real.log K_max / α₀ ≤ u)
    (hdeg_le : deg ≤ Real.exp (C₁ * u))
    (hTR_ge : c_R * Real.exp (u ^ 2 - (3 * C₁ + 4) * u) ≤ (T / Real.log T ^ 2) * R)
    (h48 : (1 / 48 : ℝ) * (T / Real.log T ^ 2) * R ≤ deg * Sgood_card) :
    (1 : ℝ) * T ^ lam ≤ Sgood_card := by
  have hcomb : (c_R / 48) * Real.exp (u ^ 2 - (3 * C₁ + 4) * u) ≤ deg * Sgood_card := by
    calc (c_R / 48) * Real.exp (u ^ 2 - (3 * C₁ + 4) * u)
        = (1 / 48 : ℝ) * (c_R * Real.exp (u ^ 2 - (3 * C₁ + 4) * u)) := by ring
      _ ≤ (1 / 48 : ℝ) * ((T / Real.log T ^ 2) * R) :=
          mul_le_mul_of_nonneg_left hTR_ge (by norm_num)
      _ = (1 / 48 : ℝ) * (T / Real.log T ^ 2) * R := by ring
      _ ≤ deg * Sgood_card := h48
  have hquad6 : K₆ * Real.exp ((4 * C₁ + 4) * u) ≤ Real.exp ((1 - lam) * u ^ 2) := by
    calc K₆ * Real.exp ((4 * C₁ + 4) * u)
        ≤ K_max * Real.exp (B_max * u) :=
          mul_le_mul hK6_le (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le hKmax_pos.le
      _ ≤ Real.exp (α₀ * u ^ 2) := exp_quad_le hKmax_pos hα₀_pos hu1 hu_Bmax hu_Kmax
      _ ≤ Real.exp ((1 - lam) * u ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  have hTlam : (1 : ℝ) * T ^ lam = Real.exp (lam * u ^ 2) := by
    rw [one_mul, ← hT_exp, ← Real.exp_mul]; congr 1; ring
  rw [hTlam]
  have hK6_eq : (c_R / 48) * K₆ = 1 := by rw [hK₆]; field_simp [hcR_pos.ne']
  have hmul_le : deg * Real.exp (lam * u ^ 2) ≤
      (c_R / 48) * Real.exp (u ^ 2 - (3 * C₁ + 4) * u) := by
    calc deg * Real.exp (lam * u ^ 2)
        ≤ Real.exp (C₁ * u) * Real.exp (lam * u ^ 2) :=
          mul_le_mul_of_nonneg_right hdeg_le (Real.exp_pos _).le
      _ = (c_R / 48) * Real.exp (lam * u ^ 2 - (3 * C₁ + 4) * u) *
            (K₆ * Real.exp ((4 * C₁ + 4) * u)) := by
          have hexp_eq : Real.exp (lam * u ^ 2 - (3 * C₁ + 4) * u) *
              Real.exp ((4 * C₁ + 4) * u) = Real.exp (C₁ * u) * Real.exp (lam * u ^ 2) := by
            simp only [← Real.exp_add]; congr 1; ring
          calc Real.exp (C₁ * u) * Real.exp (lam * u ^ 2)
              = ((c_R / 48) * K₆) * (Real.exp (lam * u ^ 2 - (3 * C₁ + 4) * u) *
                  Real.exp ((4 * C₁ + 4) * u)) := by rw [hK6_eq, one_mul, hexp_eq]
            _ = _ := by ring
      _ ≤ (c_R / 48) * Real.exp (lam * u ^ 2 - (3 * C₁ + 4) * u) *
            Real.exp ((1 - lam) * u ^ 2) :=
          mul_le_mul_of_nonneg_left hquad6 (by positivity)
      _ = (c_R / 48) * Real.exp (u ^ 2 - (3 * C₁ + 4) * u) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  exact le_of_mul_le_mul_left (hmul_le.trans hcomb) hdeg_pos

private lemma combine_five_errors {M E1 E2 E3 E4 E5a E5b S B : ℝ}
    (hM : (1 / 24 : ℝ) * B ≤ M) (h1 : E1 ≤ (1 / 240 : ℝ) * B) (h2 : E2 ≤ (1 / 240 : ℝ) * B)
    (h3 : E3 ≤ (1 / 240 : ℝ) * B) (h4 : E4 ≤ (1 / 240 : ℝ) * B)
    (h5 : E5a + E5b ≤ (1 / 240 : ℝ) * B) (hcomb : M - (E1 + E2 + E3) - E4 ≤ S + E5a + E5b) :
    (1 / 48 : ℝ) * B ≤ S := by
  linarith only [hM, h1, h2, h3, h4, h5, hcomb]

private lemma arithmetic_combine_bounds
    {T u C₁ B₀ A₀ c' c_R δ₀ C_ZDE C_LO nK deg Q T_cut N_fin S_32 I_32
      K₁ K₂ K₃ K₄ K₅ K₆ K_max B_max α₀ R lam Sgood_card : ℝ}
    (hu6 : 6 ≤ u) (ha_eq : Real.log T = u ^ 2) (hT_pos : 0 < T) (hT_exp : Real.exp (u ^ 2) = T)
    (hC₁_pos : 0 < C₁) (hB₀_pos : 0 < B₀) (hc'_pos : 0 < c') (hcR_pos : 0 < c_R)
    (hCZDE : 0 < C_ZDE) (hCLO : 0 < C_LO) (hnK_pos : 0 < nK) (hdeg_pos : 0 < deg)
    (hQ1 : 1 ≤ Q) (hTcut3 : 3 ≤ T_cut) (hN_nn : 0 ≤ N_fin) (hS32_nn : 0 ≤ S_32)
    (hI32_nn : 0 ≤ I_32) (hα₀_pos : 0 < α₀) (hKmax_pos : 0 < K_max)
    (hA₀ : A₀ = 16 * C₁ + 8) (hTcut_eq : T_cut = Real.exp (A₀ * u))
    (hK₁ : K₁ = 240 * 96 * C_ZDE * Real.exp (1 / 2))
    (hK₂ : K₂ = 240 * (5 * C_LO * (C₁ + nK * (A₀ + 2))) / c_R)
    (hK₃ : K₃ = 240 * 16 * C_LO * (C₁ + 8 * nK) * (S_32 + 1) / c_R)
    (hK₄ : K₄ = 240 * (nK + 8 * C_LO * (8 * C₁ + 32 * nK) * (I_32 + 1)) / c_R)
    (hK₅ : K₅ = 720 * nK / c_R) (hK₆ : K₆ = 48 / c_R)
    (hK2_le : K₂ ≤ K_max) (hK4_le : K₄ ≤ K_max) (hK5_le : K₅ ≤ K_max) (hK6_le : K₆ ≤ K_max)
    (hB1_le : 4 * C₁ + A₀ + 5 ≤ B_max) (hB2_le : 5 * C₁ + 6 ≤ B_max)
    (hαδ : α₀ ≤ δ₀) (hαhalf : α₀ ≤ 1 / 2) (hαlam : α₀ ≤ 1 - lam)
    (hu_K1 : (2 * B₀ / c') * Real.log K₁ ≤ u) (hu_K3 : Real.log K₃ ≤ u)
    (hu_Bmax : 2 * B_max / α₀ ≤ u) (hu_Kmax : 2 * Real.log K_max / α₀ ≤ u)
    (hlogQ_le : Real.log Q ≤ C₁ * u) (hdeg_le : deg ≤ Real.exp (C₁ * u))
    (hN_le : N_fin ≤ Real.exp (C₁ * u)) (hR_ge : c_R * Real.exp (-(3 * C₁) * u) ≤ R)
    (hcomb_ineq :
      (Real.exp (-1) / 8) * (T / Real.log T ^ 2) * R -
        (96 * C_ZDE * Real.exp (1 / 2) * R * (T / Real.log T ^ 2) *
          Real.exp (-(1 / 2) * (c' / (B₀ * u)) * Real.log T) +
        5 * deg * C_LO * T_cut * (Real.log Q + nK * Real.log (T_cut + 4)) *
          Real.exp ((1 - δ₀) * Real.log T) +
        16 * deg * C_LO * (Real.log Q + 8 * nK) * S_32 *
          (T / Real.log T ^ 2) * T_cut ^ (-(1 / 4 : ℝ))) -
        deg * (nK + 8 * C_LO * (8 * Real.log Q + 32 * nK) * I_32 / Real.log T ^ 2) ≤
        deg * Sgood_card + deg * nK * N_fin + 2 * deg * nK * Real.sqrt T * Real.log T) :
    (1 : ℝ) * T ^ lam ≤ Sgood_card := by
  have hu1 : 1 ≤ u := by linarith only [hu6]
  have hR0 : 0 ≤ R := (mul_nonneg hcR_pos.le (Real.exp_pos _).le).trans hR_ge
  have hTR_ge : c_R * Real.exp (u ^ 2 - (3 * C₁ + 4) * u) ≤ (T / Real.log T ^ 2) * R := by
    have hu4_le : Real.log T ^ 2 ≤ Real.exp (4 * u) := by
      rw [ha_eq, show (u ^ 2) ^ 2 = u ^ 4 by ring, show (4 : ℝ) * u = (4 : ℕ) * u by norm_num,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith only [hu1])
        (by linarith only [Real.add_one_le_exp u]) 4
    have hlogT_sq_pos : 0 < Real.log T ^ 2 := by
      rw [ha_eq]; exact pow_pos (pow_pos (by linarith only [hu1]) 2) 2
    have h1 : Real.exp (u ^ 2 - 4 * u) ≤ T / Real.log T ^ 2 := by
      rw [Real.exp_sub, hT_exp]
      exact div_le_div_of_nonneg_left hT_pos.le hlogT_sq_pos hu4_le
    calc c_R * Real.exp (u ^ 2 - (3 * C₁ + 4) * u)
        = Real.exp (u ^ 2 - 4 * u) * (c_R * Real.exp (-(3 * C₁) * u)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ (T / Real.log T ^ 2) * R :=
          mul_le_mul h1 hR_ge (mul_nonneg hcR_pos.le (Real.exp_pos _).le)
            (div_nonneg hT_pos.le (sq_nonneg _))
  have herr1 := arithmetic_err1_le ha_eq hT_pos hu1 hB₀_pos hc'_pos hCZDE hR0 hK₁ hu_K1
  have herr2 := arithmetic_err2_le hu6 ha_eq hC₁_pos hcR_pos hCLO hnK_pos hQ1 hTcut3
    hα₀_pos hKmax_pos hA₀ hTcut_eq hK₂ hK2_le hB1_le hαδ hu_Bmax hu_Kmax hlogQ_le hdeg_le hTR_ge
  have herr3 := arithmetic_err3_le hu1 hT_pos hC₁_pos hcR_pos hCLO hnK_pos hQ1 hS32_nn
    hA₀ hTcut_eq hK₃ hu_K3 hlogQ_le hdeg_le hR_ge
  have herr4 := arithmetic_err4_le hu1 ha_eq hC₁_pos hcR_pos hCLO hnK_pos hQ1 hI32_nn
    hα₀_pos hKmax_pos hK₄ hK4_le hB2_le hαhalf hu_Bmax hu_Kmax hlogQ_le hdeg_le hTR_ge
  have herr5 := arithmetic_err5_le hu1 ha_eq hT_exp hC₁_pos hcR_pos hnK_pos hN_nn
    hα₀_pos hKmax_pos hK₅ hK5_le hB2_le hαhalf hu_Bmax hu_Kmax hdeg_le hN_le hTR_ge
  have hexp_m1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos 1)).mpr
      (by linarith only [Real.exp_one_lt_d9])
  have hmain_ge : (1 / 24 : ℝ) * ((T / Real.log T ^ 2) * R) ≤
      (Real.exp (-1) / 8) * (T / Real.log T ^ 2) * R := by
    have hnn : 0 ≤ (T / Real.log T ^ 2) * R := mul_nonneg (div_nonneg hT_pos.le (sq_nonneg _)) hR0
    rw [mul_assoc ((Real.exp (-1) / 8))]
    exact mul_le_mul_of_nonneg_right (by linarith only [hexp_m1]) hnn
  have h48 : (1 / 48 : ℝ) * (T / Real.log T ^ 2) * R ≤ deg * Sgood_card := by
    rw [mul_assoc (1 / 48 : ℝ)]
    rw [mul_assoc (1 / 240 : ℝ)] at herr1 herr2 herr3 herr4 herr5
    exact combine_five_errors hmain_ge herr1 herr2 herr3 herr4 herr5 hcomb_ineq
  exact arithmetic_final_step (K₆ := K₆) (K_max := K_max) (B_max := B_max) (α₀ := α₀)
    hu1 hT_exp hC₁_pos hcR_pos hdeg_pos hα₀_pos hKmax_pos hK₆ hK6_le hB2_le hαlam
    hu_Bmax hu_Kmax hdeg_le hTR_ge h48

private lemma card_degOne_frobeniusPrimeSet_step
    (K : Type) [Field K] [NumberField K]
    (F : Type) [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]
    (𝔪 : GlobalNumberFields.Modulus K) (h𝔪 : ClassFieldTheory.IsAdmissibleModulus K F 𝔪)
    (σ : F ≃ₐ[K] F)
    {C lam T u C₁ c_R A₀ B₀ S_32 I_32 K₁ K₂ K₃ K₄ K₅ K₆ α₀ K_max B_max
      c' c_S δ₀ C_ZDE c_ZDE C_LO : ℝ}
    (hC₁_def : C₁ = C + Real.log (((NumberField.discr K).natAbs : ℝ) *
      (((Module.finrank ℚ K ^ Module.finrank ℚ K : ℕ) : ℝ))) + 1)
    (hC₁_pos : 0 < C₁) (hcR_def : c_R = min 1 c_S) (hcR_pos : 0 < c_R)
    (hA₀_def : A₀ = 16 * C₁ + 8) (hB₀_def : B₀ = C₁ + (Module.finrank ℚ K : ℝ) * (A₀ + 1))
    (hB₀_pos : 0 < B₀)
    (hS32_def : S_32 = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))
    (hI32_def : I_32 = ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ)))
    (hK₁_def : K₁ = 240 * 96 * C_ZDE * Real.exp (1 / 2))
    (hK₂_def : K₂ = 240 * (5 * C_LO * (C₁ + (Module.finrank ℚ K : ℝ) * (A₀ + 2))) / c_R)
    (hK₃_def : K₃ = 240 * 16 * C_LO * (C₁ + 8 * (Module.finrank ℚ K : ℝ)) * (S_32 + 1) / c_R)
    (hK₄_def : K₄ = 240 * ((Module.finrank ℚ K : ℝ) +
      8 * C_LO * (8 * C₁ + 32 * (Module.finrank ℚ K : ℝ)) * (I_32 + 1)) / c_R)
    (hK₅_def : K₅ = 720 * (Module.finrank ℚ K : ℝ) / c_R)
    (hK₆_def : K₆ = 48 / c_R)
    (hα₀_pos : 0 < α₀) (hKmax_pos : 0 < K_max)
    (hK2_le : K₂ ≤ K_max) (hK4_le : K₄ ≤ K_max) (hK5_le : K₅ ≤ K_max) (hK6_le : K₆ ≤ K_max)
    (hB1_le : 4 * C₁ + A₀ + 5 ≤ B_max) (hB2_le : 5 * C₁ + 6 ≤ B_max)
    (hαδ : α₀ ≤ δ₀) (hαhalf : α₀ ≤ 1 / 2) (hαlam : α₀ ≤ 1 - lam)
    (hc'_pos : 0 < c') (hc'_cap : c' ≤ (1 / 2) * Real.log 3) (hcS_pos : 0 < c_S)
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ < 1 / 2) (hCZDE : 0 < C_ZDE) (hcZDE : 1 ≤ c_ZDE) (hCLO : 0 < C_LO)
    (hu6 : 6 ≤ u) (ha_eq : Real.log T = u ^ 2) (hT_pos : 0 < T) (hT_ge6 : Real.exp 6 ≤ T)
    (hu_M : 2 * c_ZDE * B₀ ≤ u) (hu_K1 : (2 * B₀ / c') * Real.log K₁ ≤ u)
    (hu_K3 : Real.log K₃ ≤ u) (hu_Bmax : 2 * B_max / α₀ ≤ u)
    (hu_Kmax : 2 * Real.log K_max / α₀ ≤ u)
    (hN : (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ Real.exp (C * u))
    (hdeg : (Module.finrank K F : ℝ) ≤ Real.exp (C * u))
    (hStark : ∀ (ψ₁ : (F ≃ₐ[K] F) →* ℂˣ) (β₁ : ℝ),
      IsRealGaloisChar (artinRayClassCharacter h𝔪 ψ₁) → 0 < β₁ → β₁ < 1 →
      rayClassHeckeL (artinRayClassCharacter h𝔪 ψ₁) (β₁ : ℂ) = 0 →
        c_S / ((max (modulusAnalyticConductor K 𝔪 : ℝ) 2) ^ 2 *
          Real.log (max (modulusAnalyticConductor K 𝔪 : ℝ) 2)) ≤ 1 - β₁)
    (hBand_raw : ∀ (χ : RayClassCharacter 𝔪) (t : ℝ),
      (rayClassBandZeroCount χ t 1 : ℝ) ≤
        C_LO * (Real.log (((NumberField.discr K).natAbs : ℝ) *
          (Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ)) +
          (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3)))
    (hOrigLogD : ∀ χ : RayClassCharacter 𝔪,
      analyticOrderNatAt (rayClassHeckeL χ) 0 ≤ Module.finrank ℚ K ∧
      ∀ t : ℝ,
        ‖-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
            rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
          C_LO * (Real.log (((NumberField.discr K).natAbs : ℝ) *
            (Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ)) +
            (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3)))
    (hWeiss : ∃ exc : Option (RayClassCharacter 𝔪 × ℝ),
      (∀ (χ₁ : RayClassCharacter 𝔪) (β₁ : ℝ), exc = some (χ₁, β₁) →
        IsRealGaloisChar χ₁ ∧
        1 - c' / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) * (3 : ℝ) ^ Module.finrank ℚ K) <
          β₁ ∧ β₁ < 1 ∧ rayClassHeckeL χ₁ (β₁ : ℂ) = 0 ∧
        deriv (rayClassHeckeL χ₁) (β₁ : ℂ) ≠ 0) ∧
      (∀ (χ : RayClassCharacter 𝔪) (ρ : ℂ), ρ ∈ criticalStrip → rayClassHeckeL χ ρ = 0 →
        (exc ≠ some (χ, ρ.re) ∨ ρ.im ≠ 0) →
          c' / Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
            (|ρ.im| + 3) ^ Module.finrank ℚ K) ≤ 1 - ρ.re))
    (hZDE : ∀ (σ' T_cut : ℝ), 1 - δ₀ ≤ σ' → σ' < 1 → 1 ≤ T_cut →
      (rayClassFamilyZeroCount K 𝔪 σ' T_cut : ℝ) ≤
        C_ZDE * ((modulusAnalyticConductor K 𝔪 : ℝ) *
          T_cut ^ Module.finrank ℚ K) ^ (c_ZDE * (1 - σ')) ∧
      ∀ (χ₁ : RayClassCharacter 𝔪) (β₁ : ℝ), IsRealGaloisChar χ₁ → 0 < β₁ → β₁ < 1 →
        rayClassHeckeL χ₁ (β₁ : ℂ) = 0 →
        (rayClassFamilyZeroCountExcept K 𝔪 χ₁ β₁ σ' T_cut : ℝ) ≤
          C_ZDE * min 1 ((1 - β₁) * Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
            T_cut ^ Module.finrank ℚ K)) *
          ((modulusAnalyticConductor K 𝔪 : ℝ) *
            T_cut ^ Module.finrank ℚ K) ^ (c_ZDE * (1 - σ'))) :
    (1 : ℝ) * T ^ lam ≤
      ({𝔮 : HeightOneSpectrum (𝓞 K) |
        𝔮 ∈ NumberField.Chebotarev.frobeniusPrimeSet K F (ConjClasses.mk σ) ∧
        𝔮 ∉ 𝔪.support ∧
        Nat.Prime (Ideal.absNorm 𝔮.asIdeal) ∧
        (Ideal.absNorm 𝔮.asIdeal : ℝ) ≤ T}.ncard : ℝ) := by
  have hnK_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hdeg_pos : (0 : ℝ) < (Module.finrank K F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hcK1 : 1 ≤ ((NumberField.discr K).natAbs : ℝ) *
      (((Module.finrank ℚ K ^ Module.finrank ℚ K : ℕ) : ℝ)) := by
    rw [← Nat.cast_mul]
    exact Nat.one_le_cast.mpr (Nat.mul_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr
      (NumberField.discr_ne_zero K))) (Nat.one_le_pow _ _ Module.finrank_pos))
  have hlogcK_nn : 0 ≤ Real.log (((NumberField.discr K).natAbs : ℝ) *
      (((Module.finrank ℚ K ^ Module.finrank ℚ K : ℕ) : ℝ))) := Real.log_nonneg hcK1
  have hT_ge2 : 2 ≤ T :=
    (by linarith only [Real.add_one_le_exp (6 : ℝ)] : (2 : ℝ) ≤ Real.exp 6).trans hT_ge6
  have hT_exp : Real.exp (u ^ 2) = T := by rw [← ha_eq, Real.exp_log hT_pos]
  have hQ1 : 1 ≤ (modulusAnalyticConductor K 𝔪 : ℝ) :=
    Nat.one_le_cast.mpr (one_le_modulusAnalyticConductor K 𝔪)
  have hmaxQ_le : max (modulusAnalyticConductor K 𝔪 : ℝ) 2 ≤ Real.exp (C₁ * u) := by
    have hQ_eq : (modulusAnalyticConductor K 𝔪 : ℝ) =
        (((NumberField.discr K).natAbs : ℝ) *
          (((Module.finrank ℚ K ^ Module.finrank ℚ K : ℕ) : ℝ))) *
          (Ideal.absNorm 𝔪.finitePart : ℝ) := by
      rw [modulusAnalyticConductor_def]; push_cast; ring
    refine (max_le (by linarith only [hQ1]) (by linarith only [hQ1]) :
      max (modulusAnalyticConductor K 𝔪 : ℝ) 2 ≤ 2 * (modulusAnalyticConductor K 𝔪 : ℝ)).trans ?_
    rw [hQ_eq]
    have hmul_le :
        2 * ((((NumberField.discr K).natAbs : ℝ) *
            (((Module.finrank ℚ K ^ Module.finrank ℚ K : ℕ) : ℝ))) *
            (Ideal.absNorm 𝔪.finitePart : ℝ)) ≤
          2 * ((((NumberField.discr K).natAbs : ℝ) *
            (((Module.finrank ℚ K ^ Module.finrank ℚ K : ℕ) : ℝ))) * Real.exp (C * u)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hN (by linarith only [hcK1])) (by norm_num)
    refine hmul_le.trans ?_
    calc 2 * ((((NumberField.discr K).natAbs : ℝ) *
            (((Module.finrank ℚ K ^ Module.finrank ℚ K : ℕ) : ℝ))) * Real.exp (C * u))
        = Real.exp (Real.log 2 + Real.log (((NumberField.discr K).natAbs : ℝ) *
            (((Module.finrank ℚ K ^ Module.finrank ℚ K : ℕ) : ℝ))) + C * u) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
            Real.exp_log (by linarith only [hcK1])]; ring
      _ ≤ Real.exp (C₁ * u) := Real.exp_le_exp.mpr (by
          rw [hC₁_def]; nlinarith only [Real.log_two_lt_d9, hlogcK_nn, hu6])
  have hQ_le : (modulusAnalyticConductor K 𝔪 : ℝ) ≤ Real.exp (C₁ * u) :=
    (le_max_left _ _).trans hmaxQ_le
  have hlogQ_le : Real.log (modulusAnalyticConductor K 𝔪 : ℝ) ≤ C₁ * u := by
    rw [← Real.log_exp (C₁ * u)]; exact Real.log_le_log (by linarith only [hQ1]) hQ_le
  have hCu_le : C * u ≤ C₁ * u := by rw [hC₁_def]; nlinarith only [hlogcK_nn, hu6]
  have hdeg_le : (Module.finrank K F : ℝ) ≤ Real.exp (C₁ * u) :=
    hdeg.trans (Real.exp_le_exp.mpr hCu_le)
  have hN_le : (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ Real.exp (C₁ * u) :=
    hN.trans (Real.exp_le_exp.mpr hCu_le)
  obtain ⟨T_cut, hTcut_def⟩ : ∃ x : ℝ, x = Real.exp (A₀ * u) := ⟨_, rfl⟩
  have hA₀u_ge2 : 2 ≤ A₀ * u := by rw [hA₀_def]; nlinarith only [hC₁_pos, hu6]
  have hTcut1 : 1 ≤ T_cut := by
    rw [hTcut_def]; exact Real.one_le_exp (by linarith only [hA₀u_ge2])
  have hTcut3 : 3 ≤ T_cut := by
    rw [hTcut_def]; linarith only [Real.add_one_le_exp (A₀ * u), hA₀u_ge2]
  have hM3_le : (modulusAnalyticConductor K 𝔪 : ℝ) * (T_cut + 3) ^ Module.finrank ℚ K ≤
      Real.exp (B₀ * u) := by
    have h2T : T_cut + 3 ≤ Real.exp ((A₀ + 1) * u) := by
      calc T_cut + 3 ≤ 2 * T_cut := by linarith only [hTcut3]
        _ ≤ Real.exp u * Real.exp (A₀ * u) := by
            rw [hTcut_def]
            exact mul_le_mul (by linarith only [Real.add_one_le_exp u, hu6])
              le_rfl (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp ((A₀ + 1) * u) := by rw [← Real.exp_add]; congr 1; ring
    have hpow_le : (T_cut + 3) ^ Module.finrank ℚ K ≤
        (Real.exp ((A₀ + 1) * u)) ^ Module.finrank ℚ K :=
      pow_le_pow_left₀ (by linarith only [hTcut1]) h2T _
    calc (modulusAnalyticConductor K 𝔪 : ℝ) * (T_cut + 3) ^ Module.finrank ℚ K
        ≤ Real.exp (C₁ * u) * (Real.exp ((A₀ + 1) * u)) ^ Module.finrank ℚ K :=
          mul_le_mul hQ_le hpow_le (pow_nonneg (by linarith only [hTcut1]) _) (Real.exp_pos _).le
      _ = Real.exp (B₀ * u) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; rw [hB₀_def]; ring
  have hlogM_le : Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
      T_cut ^ Module.finrank ℚ K) ≤ B₀ * u := by
    rw [← Real.log_exp (B₀ * u)]
    have hQT_pos : 0 < (modulusAnalyticConductor K 𝔪 : ℝ) * T_cut ^ Module.finrank ℚ K :=
      mul_pos (by linarith only [hQ1]) (pow_pos (by linarith only [hTcut1]) _)
    exact Real.log_le_log hQT_pos ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [hTcut1]) (by linarith only : T_cut ≤ T_cut + 3) _)
      (by linarith only [hQ1])).trans hM3_le)
  have hM_half : c_ZDE * Real.log ((modulusAnalyticConductor K 𝔪 : ℝ) *
      T_cut ^ Module.finrank ℚ K) ≤ (1 / 2) * Real.log T := by
    rw [ha_eq]; nlinarith only [hcZDE, hlogM_le, hu_M, hu6]
  have hlog_cond : ∀ ψ : (F ≃ₐ[K] F) →* ℂˣ,
      Real.log (((NumberField.discr K).natAbs : ℝ) *
        (Ideal.absNorm (PrimitiveRayClassCharacter.of
          (artinRayClassCharacter h𝔪 ψ)).conductor.finitePart : ℝ)) ≤
        Real.log (modulusAnalyticConductor K 𝔪 : ℝ) := fun ψ ↦
    Real.log_le_log (by
      exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr
        (NumberField.discr_ne_zero K))) (Ideal.absNorm_pos_of_nonZeroDivisors
        ⟨_, mem_nonZeroDivisors_of_ne_zero
          (PrimitiveRayClassCharacter.of
            (artinRayClassCharacter h𝔪 ψ)).conductor.finitePart_ne_bot⟩))
      (discr_mul_primitive_conductor_le_modulusConductor _)
  have hband : ∀ (ψ : (F ≃ₐ[K] F) →* ℂˣ) (t : ℝ),
      (rayClassBandZeroCount (artinRayClassCharacter h𝔪 ψ) t 1 : ℝ) ≤
        C_LO * (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
          (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3)) := fun ψ t ↦
    (hBand_raw _ t).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hlog_cond ψ) le_rfl) hCLO.le)
  have horig : ∀ ψ : (F ≃ₐ[K] F) →* ℂˣ,
      analyticOrderNatAt (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) 0 ≤
        Module.finrank ℚ K := fun ψ ↦ (hOrigLogD _).1
  have hlogd : ∀ (ψ : (F ≃ₐ[K] F) →* ℂˣ) (t : ℝ),
      ‖-(deriv (rayClassHeckeL (artinRayClassCharacter h𝔪 ψ)) (-1 / 2 + (t : ℂ) * Complex.I) /
          rayClassHeckeL (artinRayClassCharacter h𝔪 ψ) (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
        C_LO * (Real.log (modulusAnalyticConductor K 𝔪 : ℝ) +
          (Module.finrank ℚ K : ℝ) * Real.log (|t| + 3)) := fun ψ t ↦
    ((hOrigLogD _).2 t).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hlog_cond ψ) le_rfl) hCLO.le)
  obtain ⟨R, hR_ge, _, hrhs⟩ := explicit_formula_exists_R h𝔪 σ hT_ge6 hT_pos ha_eq hu6
    hC₁_pos hB₀_pos hc'_pos hc'_cap hcS_pos hcR_def hTcut1 hδ0 hδ1 hCZDE hcZDE hCLO
    hmaxQ_le hM3_le hM_half hStark hband horig hlogd hWeiss
    (fun σ' h1 h2 ↦ hZDE σ' T_cut h1 h2 hTcut1)
  have hcomb_ineq := hrhs.trans (lhs_character_sum_re_le h𝔪 σ hT_ge2)
  rw [← hS32_def, ← hI32_def] at hcomb_ineq
  have hS32_nn : 0 ≤ S_32 := by
    rw [hS32_def]; exact tsum_nonneg fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hI32_nn : 0 ≤ I_32 := by
    rw [hI32_def]
    exact integral_nonneg fun t ↦ Real.rpow_nonneg (by linarith only [abs_nonneg t]) _
  exact arithmetic_combine_bounds hu6 ha_eq hT_pos hT_exp hC₁_pos hB₀_pos hc'_pos hcR_pos
    hCZDE hCLO hnK_pos hdeg_pos hQ1 hTcut3 (Nat.cast_nonneg _) hS32_nn hI32_nn hα₀_pos hKmax_pos
    hA₀_def hTcut_def hK₁_def hK₂_def hK₃_def hK₄_def hK₅_def hK₆_def
    hK2_le hK4_le hK5_le hK6_le hB1_le hB2_le hαδ hαhalf hαlam
    hu_K1 hu_K3 hu_Bmax hu_Kmax hlogQ_le hdeg_le hN_le hR_ge hcomb_ineq

/-- **Unconditional effective abelian Chebotarev prime-ideal counting lower bound** (in Lean with
standard axioms):
for any fixed base number field `K`, any `C > 0`, and any exponent `lam < 1`, there exist constants
`c > 0` and `T₀ ≥ 2` such that for every `T ≥ T₀`, every finite abelian extension `F / K`, every
admissible modulus `𝔪` with `N(𝔪_f) ≤ exp(C √(log T))` and `[F : K] ≤ exp(C √(log T))`, and
every `σ ∈ Gal(F/K)`, the set of degree-`1` unramified primes `𝔮` of `K` outside `𝔪.support` with
Frobenius `σ` and `N(𝔮) ≤ T` has cardinality at least `c * T ^ lam`. -/
public theorem exists_pos_card_degOne_frobeniusPrimeSet_ge_rpow
    (K : Type) [Field K] [NumberField K] {C lam : ℝ} (hC : 0 < C) (hlam : lam < 1) :
    ∃ c > (0 : ℝ), ∃ T₀ ≥ (2 : ℝ),
      ∀ (T : ℝ), T₀ ≤ T →
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]
          (𝔪 : GlobalNumberFields.Modulus K),
          ClassFieldTheory.IsAdmissibleModulus K F 𝔪 →
          (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ Real.exp (C * Real.sqrt (Real.log T)) →
          (Module.finrank K F : ℝ) ≤ Real.exp (C * Real.sqrt (Real.log T)) →
          ∀ σ : F ≃ₐ[K] F,
            c * T ^ lam ≤
              ({𝔮 : HeightOneSpectrum (𝓞 K) |
                𝔮 ∈ NumberField.Chebotarev.frobeniusPrimeSet K F (ConjClasses.mk σ) ∧
                𝔮 ∉ 𝔪.support ∧
                Nat.Prime (Ideal.absNorm 𝔮.asIdeal) ∧
                (Ideal.absNorm 𝔮.asIdeal : ℝ) ≤ T}.ncard : ℝ) := by
  classical
  obtain ⟨_, _, ⟨_, _, C_LO, hCLO, hPart3⟩,
    ⟨δ₀, hδ0, hδ1, C_ZDE, hCZDE, c_ZDE, hcZDE, hZDE⟩, _⟩ :=
    heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}
  obtain ⟨_, _, _, _, _, _, _, _, _, hShrink, _⟩ :=
    heckeContinuation_and_zeroExplicit_corollaries.{0, 0}
  have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨c', hc'_pos, hc'_cap, _, _, hWeiss⟩ :=
    hShrink (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hlog3)
  obtain ⟨c_S, hcS_pos, hStark⟩ := one_sub_siegelZero_ge_of_isAdmissibleModulus
  have hnK_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hcK1 : 1 ≤ ((NumberField.discr K).natAbs : ℝ) *
      (((Module.finrank ℚ K ^ Module.finrank ℚ K : ℕ) : ℝ)) := by
    rw [← Nat.cast_mul]
    exact Nat.one_le_cast.mpr (Nat.mul_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr
      (NumberField.discr_ne_zero K))) (Nat.one_le_pow _ _ Module.finrank_pos))
  obtain ⟨C₁, hC₁_def⟩ : ∃ x : ℝ, x = C + Real.log (((NumberField.discr K).natAbs : ℝ) *
      (((Module.finrank ℚ K ^ Module.finrank ℚ K : ℕ) : ℝ))) + 1 := ⟨_, rfl⟩
  have hC₁_pos : 0 < C₁ := by rw [hC₁_def]; linarith only [hC, Real.log_nonneg hcK1]
  obtain ⟨c_R, hcR_def⟩ : ∃ x : ℝ, x = min 1 c_S := ⟨_, rfl⟩
  have hcR_pos : 0 < c_R := by rw [hcR_def]; exact lt_min zero_lt_one hcS_pos
  obtain ⟨A₀, hA₀_def⟩ : ∃ x : ℝ, x = 16 * C₁ + 8 := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀_def⟩ : ∃ x : ℝ, x = C₁ + (Module.finrank ℚ K : ℝ) * (A₀ + 1) := ⟨_, rfl⟩
  have hA₀_pos : 0 < A₀ := by rw [hA₀_def]; linarith only [hC₁_pos]
  have hB₀_pos : 0 < B₀ := by
    rw [hB₀_def]; exact add_pos hC₁_pos (mul_pos hnK_pos (by linarith only [hA₀_pos]))
  obtain ⟨S_32, hS32_def⟩ : ∃ x : ℝ, x = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨I_32, hI32_def⟩ : ∃ x : ℝ, x = ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁_def⟩ : ∃ x : ℝ, x = 240 * 96 * C_ZDE * Real.exp (1 / 2) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂_def⟩ :
      ∃ x : ℝ, x = 240 * (5 * C_LO * (C₁ + (Module.finrank ℚ K : ℝ) * (A₀ + 2))) / c_R := ⟨_, rfl⟩
  obtain ⟨K₃, hK₃_def⟩ :
      ∃ x : ℝ, x = 240 * 16 * C_LO * (C₁ + 8 * (Module.finrank ℚ K : ℝ)) * (S_32 + 1) / c_R :=
    ⟨_, rfl⟩
  obtain ⟨K₄, hK₄_def⟩ : ∃ x : ℝ, x = 240 * ((Module.finrank ℚ K : ℝ) +
      8 * C_LO * (8 * C₁ + 32 * (Module.finrank ℚ K : ℝ)) * (I_32 + 1)) / c_R := ⟨_, rfl⟩
  obtain ⟨K₅, hK₅_def⟩ : ∃ x : ℝ, x = 720 * (Module.finrank ℚ K : ℝ) / c_R := ⟨_, rfl⟩
  obtain ⟨K₆, hK₆_def⟩ : ∃ x : ℝ, x = 48 / c_R := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀_def⟩ : ∃ x : ℝ, x = min (min δ₀ (1 / 2)) (1 - lam) := ⟨_, rfl⟩
  have hα₀_pos : 0 < α₀ := by
    rw [hα₀_def]; exact lt_min (lt_min hδ0 (by norm_num)) (by linarith only [hlam])
  obtain ⟨K_max, hKmax_def⟩ : ∃ x : ℝ, x = max K₂ (max K₄ (max K₅ K₆)) := ⟨_, rfl⟩
  have hK₂_pos : 0 < K₂ := by
    rw [hK₂_def]
    exact div_pos (mul_pos (by norm_num) (mul_pos (mul_pos (by norm_num) hCLO)
      (add_pos hC₁_pos (mul_pos hnK_pos (by linarith only [hA₀_pos]))))) hcR_pos
  have hKmax_pos : 0 < K_max := by rw [hKmax_def]; exact lt_of_lt_of_le hK₂_pos (le_max_left _ _)
  obtain ⟨B_max, hBmax_def⟩ : ∃ x : ℝ, x = max (4 * C₁ + A₀ + 5) (5 * C₁ + 6) := ⟨_, rfl⟩
  obtain ⟨u₀, hu₀_def⟩ : ∃ x : ℝ, x = max (max 6 (2 * c_ZDE * B₀)) (
      max (max ((2 * B₀ / c') * Real.log K₁) (Real.log K₃))
        (max (2 * B_max / α₀) (2 * Real.log K_max / α₀))) := ⟨_, rfl⟩
  have hu₀_ge6 : 6 ≤ u₀ := by rw [hu₀_def]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hu₀_sq : (1 : ℝ) ≤ u₀ ^ 2 := by nlinarith only [hu₀_ge6]
  refine ⟨1, zero_lt_one, Real.exp (u₀ ^ 2),
    (by linarith only [Real.add_one_le_exp (u₀ ^ 2), hu₀_sq] : (2 : ℝ) ≤ Real.exp (u₀ ^ 2)),
    fun T hT F _ _ _ _ 𝔪 h𝔪 hN hdeg σ ↦ ?_⟩
  set u : ℝ := Real.sqrt (Real.log T)
  have hlogT_ge : u₀ ^ 2 ≤ Real.log T := by
    rw [← Real.log_exp (u₀ ^ 2)]; exact Real.log_le_log (Real.exp_pos _) hT
  have hu_ge : u₀ ≤ u := by
    rw [← Real.sqrt_sq (by linarith only [hu₀_ge6] : 0 ≤ u₀)]; exact Real.sqrt_le_sqrt hlogT_ge
  have hu6 : 6 ≤ u := hu₀_ge6.trans hu_ge
  have ha_eq : Real.log T = u ^ 2 := (Real.sq_sqrt (by nlinarith only [hlogT_ge, hu₀_sq])).symm
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hT_ge6 : Real.exp 6 ≤ T := (Real.exp_le_exp.mpr (by nlinarith only [hu₀_ge6])).trans hT
  obtain ⟨hBand_raw, hOrigLogD, _⟩ := hPart3 K 𝔪
  have hK5_le : K₅ ≤ K_max := by
    rw [hKmax_def]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK6_le : K₆ ≤ K_max := by
    rw [hKmax_def]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hu_M : 2 * c_ZDE * B₀ ≤ u :=
    le_trans (by rw [hu₀_def]; exact (le_max_right _ _).trans (le_max_left _ _)) hu_ge
  have hu_K1 : (2 * B₀ / c') * Real.log K₁ ≤ u :=
    le_trans (by
      rw [hu₀_def]
      exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))) hu_ge
  have hu_K3 : Real.log K₃ ≤ u :=
    le_trans (by
      rw [hu₀_def]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
      hu_ge
  have hu_Bmax : 2 * B_max / α₀ ≤ u :=
    le_trans (by
      rw [hu₀_def]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      hu_ge
  have hu_Kmax : 2 * Real.log K_max / α₀ ≤ u :=
    le_trans (by
      rw [hu₀_def]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      hu_ge
  exact card_degOne_frobeniusPrimeSet_step K F 𝔪 h𝔪 σ hC₁_def hC₁_pos hcR_def hcR_pos
    hA₀_def hB₀_def hB₀_pos hS32_def hI32_def hK₁_def hK₂_def hK₃_def hK₄_def hK₅_def hK₆_def
    hα₀_pos hKmax_pos (by rw [hKmax_def]; exact le_max_left _ _)
    (by rw [hKmax_def]; exact (le_max_left _ _).trans (le_max_right _ _)) hK5_le hK6_le
    (by rw [hBmax_def]; exact le_max_left _ _) (by rw [hBmax_def]; exact le_max_right _ _)
    (by rw [hα₀_def]; exact (min_le_left _ _).trans (min_le_left _ _))
    (by rw [hα₀_def]; exact (min_le_left _ _).trans (min_le_right _ _))
    (by rw [hα₀_def]; exact min_le_right _ _)
    hc'_pos hc'_cap hcS_pos hδ0 hδ1 hCZDE hcZDE hCLO hu6 ha_eq hT_pos hT_ge6
    hu_M hu_K1 hu_K3 hu_Bmax hu_Kmax hN hdeg (fun ψ₁ β₁ ↦ hStark K F h𝔪 ψ₁ β₁) hBand_raw
    (fun χ ↦ ⟨(hOrigLogD χ).2.1, (hOrigLogD χ).2.2⟩) (hWeiss K 𝔪)
    (fun σ' T_cut h1 h2 h3 ↦ hZDE K 𝔪 σ' T_cut h1 h2 h3)

/-- **Effective abelian Chebotarev prime-ideal counting lower bound with lower norm cutoff**
(under standard Lean axioms): under the same hypotheses as
`exists_pos_card_degOne_frobeniusPrimeSet_ge_rpow`,
for any cutoff `M ≤ √T`, the set of degree-`1` unramified primes `𝔮` outside `𝔪.support` with
Frobenius `σ` and `M < N(𝔮) ≤ T` has cardinality at least `c * T ^ lam`. -/
public theorem exists_pos_card_degOne_frobeniusPrimeSet_Ioc_ge_rpow
    (K : Type) [Field K] [NumberField K] {C lam : ℝ} (hC : 0 < C) (hlam : lam < 1) :
    ∃ c > (0 : ℝ), ∃ T₀ ≥ (2 : ℝ),
      ∀ (T : ℝ), T₀ ≤ T →
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [IsAbelianGalois K F]
          (𝔪 : GlobalNumberFields.Modulus K),
          ClassFieldTheory.IsAdmissibleModulus K F 𝔪 →
          (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ Real.exp (C * Real.sqrt (Real.log T)) →
          (Module.finrank K F : ℝ) ≤ Real.exp (C * Real.sqrt (Real.log T)) →
          ∀ (σ : F ≃ₐ[K] F) {M : ℝ}, M ≤ Real.sqrt T →
            c * T ^ lam ≤
              ({𝔮 : HeightOneSpectrum (𝓞 K) |
                𝔮 ∈ NumberField.Chebotarev.frobeniusPrimeSet K F (ConjClasses.mk σ) ∧
                𝔮 ∉ 𝔪.support ∧
                Nat.Prime (Ideal.absNorm 𝔮.asIdeal) ∧
                M < (Ideal.absNorm 𝔮.asIdeal : ℝ) ∧
                (Ideal.absNorm 𝔮.asIdeal : ℝ) ≤ T}.ncard : ℝ) := by
  set lam' : ℝ := max lam (3 / 4)
  obtain ⟨c', hc', T₁, hT₁, hmain⟩ :=
    exists_pos_card_degOne_frobeniusPrimeSet_ge_rpow K hC (max_lt hlam (by norm_num) : lam' < 1)
  set T₀ : ℝ := max T₁ ((2 * (Module.finrank ℚ K : ℝ) / c') ^ 4 + 2)
  have hT₀2 : 2 ≤ T₀ :=
    (by linarith [show (0 : ℝ) ≤ (2 * (Module.finrank ℚ K : ℝ) / c') ^ 4 by positivity] :
      (2 : ℝ) ≤ (2 * (Module.finrank ℚ K : ℝ) / c') ^ 4 + 2).trans (le_max_right _ _)
  refine ⟨c' / 2, by positivity, T₀, hT₀2, fun T hT F _ _ _ _ 𝔪 h𝔪 hN hdeg σ M hM ↦ ?_⟩
  have hT_T₁ : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT_pos : 0 < T := by linarith
  have htot := hmain T hT_T₁ F 𝔪 h𝔪 hN hdeg σ
  set Stot : Set (HeightOneSpectrum (𝓞 K)) := {𝔮 |
    𝔮 ∈ frobeniusPrimeSet K F (ConjClasses.mk σ) ∧ 𝔮 ∉ 𝔪.support ∧
    Nat.Prime (Ideal.absNorm 𝔮.asIdeal) ∧ (Ideal.absNorm 𝔮.asIdeal : ℝ) ≤ T}
  set Sgood : Set (HeightOneSpectrum (𝓞 K)) := {𝔮 |
    𝔮 ∈ frobeniusPrimeSet K F (ConjClasses.mk σ) ∧ 𝔮 ∉ 𝔪.support ∧
    Nat.Prime (Ideal.absNorm 𝔮.asIdeal) ∧ M < (Ideal.absNorm 𝔮.asIdeal : ℝ) ∧
    (Ideal.absNorm 𝔮.asIdeal : ℝ) ≤ T}
  set Slow : Set (HeightOneSpectrum (𝓞 K)) :=
    ↑(TauCeti.primesLE K (Nat.floor (Real.sqrt T) : ℝ))
  have hsub : Stot ⊆ Sgood ∪ Slow := fun v hv ↦ by
    by_cases hlt : M < (Ideal.absNorm v.asIdeal : ℝ)
    · exact Or.inl ⟨hv.1, hv.2.1, hv.2.2.1, hlt, hv.2.2.2⟩
    · right; rw [Finset.mem_coe, TauCeti.mem_normLE_natCast]
      exact Nat.le_floor ((not_lt.mp hlt).trans hM)
  have hSgood_fin : Sgood.Finite := (TauCeti.primesLE K T).finite_toSet.subset fun v hv ↦ by
    rw [Finset.mem_coe, TauCeti.mem_normLE]; exact hv.2.2.2.2
  have hcard_union : Stot.ncard ≤ Sgood.ncard + Slow.ncard :=
    (Set.ncard_le_ncard hsub (hSgood_fin.union (Finset.finite_toSet _))).trans
      (Set.ncard_union_le Sgood Slow)
  have hSlow_le : (Slow.ncard : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Real.sqrt T := by
    rw [Set.ncard_coe_finset]
    exact (card_primesLE_le K (Nat.floor (Real.sqrt T))).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg T)) (Nat.cast_nonneg _))
  have hlow_half : (Module.finrank ℚ K : ℝ) * Real.sqrt T ≤ (c' / 2) * T ^ lam' := by
    have hT4 : (2 * (Module.finrank ℚ K : ℝ) / c') ^ 4 ≤ T := by
      linarith [(le_max_right T₁ ((2 * (Module.finrank ℚ K : ℝ) / c') ^ 4 + 2)).trans hT]
    have hT14 : 2 * (Module.finrank ℚ K : ℝ) / c' ≤ T ^ (1 / 4 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hT4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at this
    have h34 : T ^ (3 / 4 : ℝ) ≤ T ^ lam' :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right lam (3 / 4))
    have hsplit : Real.sqrt T * T ^ (1 / 4 : ℝ) = T ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT_pos]; norm_num
    have hmul : (Module.finrank ℚ K : ℝ) * Real.sqrt T ≤
        (c' / 2) * (Real.sqrt T * T ^ (1 / 4 : ℝ)) := by
      have : (Module.finrank ℚ K : ℝ) ≤ (c' / 2) * T ^ (1 / 4 : ℝ) := by
        have := (div_le_iff₀ hc').mp hT14; linarith
      nlinarith [Real.sqrt_nonneg T]
    rw [hsplit] at hmul; exact hmul.trans (mul_le_mul_of_nonneg_left h34 (by positivity))
  have hlam_le : T ^ lam ≤ T ^ lam' :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left lam (3 / 4))
  have hcast : (Stot.ncard : ℝ) ≤ (Sgood.ncard : ℝ) + (Slow.ncard : ℝ) := by
    exact_mod_cast hcard_union
  nlinarith

/-- Concrete non-vacuity witness instantiating `exists_pos_card_degOne_frobeniusPrimeSet_ge_rpow`
at `K = F = ℚ`, `𝔪 = Modulus.one ℚ`, `σ = 1`, `C = 1`, and `lam = 1 / 2`. -/
public theorem exists_pos_card_degOne_frobeniusPrimeSet_rat_witness :
    ∃ c > (0 : ℝ), ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      c * T ^ (1 / 2 : ℝ) ≤
        ({𝔮 : HeightOneSpectrum (𝓞 ℚ) |
          𝔮 ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ ℚ (ConjClasses.mk (1 : ℚ ≃ₐ[ℚ] ℚ)) ∧
          𝔮 ∉ (GlobalNumberFields.Modulus.one ℚ).support ∧
          Nat.Prime (Ideal.absNorm 𝔮.asIdeal) ∧
          (Ideal.absNorm 𝔮.asIdeal : ℝ) ≤ T}.ncard : ℝ) := by
  obtain ⟨c, hc, T₀, hT₀, hmain⟩ :=
    exists_pos_card_degOne_frobeniusPrimeSet_ge_rpow ℚ (C := 1) (lam := 1 / 2)
      zero_lt_one (by norm_num)
  refine ⟨c, hc, T₀, hT₀, fun T hT ↦ hmain T hT ℚ (GlobalNumberFields.Modulus.one ℚ)
    (ClassFieldTheory.abelianConductor_self ℚ ▸
      ClassFieldTheory.isAdmissibleModulus_abelianConductor ℚ ℚ) ?_ ?_ 1⟩
  · simp [Real.one_le_exp (Real.sqrt_nonneg _)]
  · simp [Real.one_le_exp (Real.sqrt_nonneg _)]

end SiegelZeroAndMainTheorems

end NumberField.Chebotarev
