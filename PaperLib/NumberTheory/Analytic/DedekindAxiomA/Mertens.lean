module

public import PaperLib.NumberTheory.Analytic.DedekindAxiomA.Defs

import PaperLib.NumberTheory.Analytic.DedekindAxiomA.EulerProduct
import PaperLib.NumberTheory.Analytic.DedekindAxiomA.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.LogIntegral
import TauCeti.NumberTheory.ArithmeticDirichletSeries.AbelSummation

/-!
# Mertens' Theorems for Dedekind Domains under Knopfmacher's Axiom A

Under standard Lean axioms, this module proves Chebyshev's logarithmic identity and Mertens' first
and second theorems for any Dedekind domain `D` with finite quotients
(`Ring.HasFiniteQuotients D`) satisfying Knopfmacher's Axiom A with exponent `ρ > 0`, together with
the critical (`ρ = 1`) and subcritical (`0 < ρ < 1`) prime-reciprocal consequences:

1. **Chebyshev's identity (unconditional):** expresses `∑_{N(I) ≤ x} log N(I)` as
   `∑_{N(A) ≤ x} log N(base A) · idealCount D (x / N(A))` via the ideal von Mangoldt divisor-sum
   identity (`PaperLib.IsDedekindDomain.idealSummatory_log_absNorm_eq`).
2. **Mertens' first theorem under Axiom A:** combines Chebyshev's identity with Abel summation and
   the `ψ_D(t) = O(t ^ ρ)` bound to show
   `∑_{N(A) ≤ x} log N(base A) / N(A) ^ ρ = log x + O(1)` and, after removing higher prime powers,
   `∑_{N(P) ≤ x} log N(P) / N(P) ^ ρ = log x + O(1)` together with a uniform bound on `[2, ∞)`.
3. **Mertens' second theorem under Axiom A:** defines
   `PaperLib.IsDedekindDomain.mertensConstantRho D ρ` and applies Abel summation against `1 / log t`
   to prove `∑_{N(P) ≤ x} N(P) ^ (-ρ) = log (log x) + mertensConstantRho D ρ + O(1 / log x)`.
4. **Critical and subcritical corollaries:** deduces the Mertens upper bound
   `∑_{N(P) ≤ x} N(P)⁻¹ ≤ log (log x) + C` when `ρ = 1`, and proves summability of `N(P)⁻¹`
   with tail `O(X ^ (ρ - 1) / log X)` when `0 < ρ < 1`.
5. **Witnesses (under standard Lean axioms):** specializes the critical Mertens estimates to `ℤ` and
   `𝓞 K` for any number field `K`.

## Main declarations

- `PaperLib.IsDedekindDomain.idealSummatory_log_absNorm_eq`: unconditional Chebyshev identity for
  `D`.
- `PaperLib.IsDedekindDomain.IsAxiomA.isBigO_primePowerSummatory_div_rpow_sub_log`,
  `PaperLib.IsDedekindDomain.IsAxiomA.isBigO_primeSummatory_log_div_rpow_sub_log`,
  `PaperLib.IsDedekindDomain.IsAxiomA.exists_abs_primeSummatory_log_div_rpow_sub_log_le`: Mertens'
  first theorem under Axiom A with exponent `ρ > 0`.
- `PaperLib.IsDedekindDomain.mertensConstantRho`,
  `PaperLib.IsDedekindDomain.mertensConstantRho_def`,
  `PaperLib.IsDedekindDomain.IsAxiomA.isBigO_primeSummatory_inv_rpow_sub_log_log`,
  `PaperLib.IsDedekindDomain.IsAxiomA.tendsto_primeSummatory_inv_rpow_sub_log_log`: generalized
  Mertens constant and Mertens' second theorem under Axiom A.
- `PaperLib.IsDedekindDomain.IsAxiomA.exists_primeSummatory_inv_le_log_log_add_of_one`,
  `PaperLib.IsDedekindDomain.IsAxiomA.summable_inv_absNorm_of_lt_one`,
  `PaperLib.IsDedekindDomain.IsAxiomA.tsum_tail_inv_absNorm_isBigO_of_lt_one`: critical (`ρ = 1`)
  and subcritical (`0 < ρ < 1`) prime-reciprocal estimates.
- `PaperLib.IsDedekindDomain.exists_primeSummatory_inv_le_log_log_add_int`,
  `PaperLib.IsDedekindDomain.exists_primeSummatory_inv_le_log_log_add_ringOfIntegers`,
  `PaperLib.IsDedekindDomain.isBigO_primeSummatory_inv_sub_log_log_int`,
  `PaperLib.IsDedekindDomain.isBigO_primeSummatory_inv_sub_log_log_ringOfIntegers`: concrete
  Mertens witnesses for `ℤ` and `𝓞 K`.

## References

- J. Knopfmacher, *Abstract Analytic Number Theory*, North-Holland, 1975, Chapters 4 and 6.
-/

public section

namespace PaperLib.IsDedekindDomain

open _root_.IsDedekindDomain
open Asymptotics Filter MeasureTheory
open scoped nonZeroDivisors NumberField Topology

/-! ### Chebyshev's identity -/

section ChebyshevsIdentity

private theorem idealSummatory_eq_primePowerSummatory_of_eq_zero {D : Type*} [CommRing D]
    [IsDedekindDomain D] [Ring.HasFiniteQuotients D] (v : (Ideal D)⁰ → ℝ)
    (hv : ∀ I : (Ideal D)⁰, ¬ IsPrimePow (I : Ideal D) → v I = 0) (x : ℝ) :
    idealSummatory D v x =
      primePowerSummatory D (fun A : PrimeIdealPow D ↦ v (A : (Ideal D)⁰)) x := by
  classical
  have hmem {I : (Ideal D)⁰} :
      I ∈ (primePowersLE D x).image (fun A : PrimeIdealPow D ↦ (A : (Ideal D)⁰)) ↔
        IsPrimePow (I : Ideal D) ∧ (Ideal.absNorm (I : Ideal D) : ℝ) ≤ x := by
    simp only [Finset.mem_image, mem_primePowersLE]
    exact ⟨fun ⟨A, hA, hAI⟩ ↦ ⟨hAI ▸ A.2, hAI ▸ hA⟩, fun ⟨h, hI⟩ ↦ ⟨⟨I, h⟩, hI, rfl⟩⟩
  rw [idealSummatory_apply, primePowerSummatory_apply]
  calc ∑ I ∈ idealsLE D x, v I
      = ∑ I ∈ (primePowersLE D x).image (fun A : PrimeIdealPow D ↦ (A : (Ideal D)⁰)), v I := by
        refine (Finset.sum_subset (fun I hI ↦ mem_idealsLE.mpr (hmem.mp hI).2)
          fun I hI hI' ↦ hv I fun h ↦ hI' (hmem.mpr ⟨h, mem_idealsLE.mp hI⟩)).symm
    _ = ∑ A ∈ primePowersLE D x, v (A : (Ideal D)⁰) :=
        Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h

/-- **Chebyshev's identity for a Dedekind domain.** Summing `log N(I) = ∑_{B * C = I} Λ_D(B)`
over the nonzero ideals of absolute norm at most `x` and exchanging the order of summation yields
`∑_{N(I) ≤ x} log N(I) = ∑_{N(A) ≤ x} log N(base A) · idealCount D (x / N(A))`. -/
theorem idealSummatory_log_absNorm_eq (D : Type*) [CommRing D] [IsDedekindDomain D]
    [Ring.HasFiniteQuotients D] (x : ℝ) :
    idealSummatory D (fun I ↦ Real.log (Ideal.absNorm (I : Ideal D))) x =
      primePowerSummatory D (fun A ↦ Real.log (Ideal.absNorm (primePowerBase A).asIdeal) *
        (idealCount D (x / Ideal.absNorm (A : Ideal D)) : ℝ)) x := by
  classical
  have hswap :
      idealSummatory D (fun I ↦ Real.log (Ideal.absNorm (I : Ideal D))) x =
        idealSummatory D (fun B ↦ idealVonMangoldt D B *
          (idealCount D (x / Ideal.absNorm (B : Ideal D)) : ℝ)) x := by
    rw [idealSummatory_apply, idealSummatory_apply]
    have h1 :
        ∑ I ∈ idealsLE D x, Real.log (Ideal.absNorm (I : Ideal D)) =
          ∑ y ∈ (idealsLE D x).sigma idealDivisorsAntidiagonal, idealVonMangoldt D y.2.1 := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun I _ ↦ (sum_idealVonMangoldt_dvd_eq_log_absNorm I).symm
    have h2 :
        ∑ B ∈ idealsLE D x,
            idealVonMangoldt D B * (idealCount D (x / Ideal.absNorm (B : Ideal D)) : ℝ) =
          ∑ z ∈ (idealsLE D x).sigma (fun B ↦ idealsLE D (x / Ideal.absNorm (B : Ideal D))),
            idealVonMangoldt D z.1 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [idealCount_def]; dsimp only; rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1, h2]
    refine Finset.sum_bij (fun y _ ↦ ⟨y.2.1, y.2.2⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨I, ⟨B, C⟩⟩ hy
      rw [Finset.mem_sigma, mem_idealsLE, mem_idealDivisorsAntidiagonal] at hy
      dsimp only at hy
      have hBpos : (0 : ℝ) < Ideal.absNorm (B : Ideal D) :=
        zero_lt_one.trans_le (one_le_absNorm_real B)
      have hmul : (Ideal.absNorm (B : Ideal D) : ℝ) * Ideal.absNorm (C : Ideal D) =
          Ideal.absNorm (I : Ideal D) := by
        rw [← hy.2, Submonoid.coe_mul, map_mul, Nat.cast_mul]
      rw [Finset.mem_sigma, mem_idealsLE, mem_idealsLE, le_div_iff₀ hBpos, mul_comm]
      refine ⟨?_, hmul.symm ▸ hy.1⟩
      calc (Ideal.absNorm (B : Ideal D) : ℝ)
          ≤ (Ideal.absNorm (B : Ideal D) : ℝ) * Ideal.absNorm (C : Ideal D) :=
            le_mul_of_one_le_right hBpos.le (one_le_absNorm_real C)
        _ = Ideal.absNorm (I : Ideal D) := hmul
        _ ≤ x := hy.1
    · rintro ⟨I₁, ⟨B₁, C₁⟩⟩ hy₁ ⟨I₂, ⟨B₂, C₂⟩⟩ hy₂ heq
      rw [Finset.mem_sigma, mem_idealDivisorsAntidiagonal] at hy₁ hy₂
      have hB : B₁ = B₂ := congrArg Sigma.fst heq
      have hC : C₁ = C₂ := by simpa [hB] using congrArg Sigma.snd heq
      subst hB hC; cases hy₁.2.symm.trans hy₂.2; rfl
    · rintro ⟨B, C⟩ hz
      rw [Finset.mem_sigma, mem_idealsLE, mem_idealsLE] at hz
      have hBpos : (0 : ℝ) < Ideal.absNorm (B : Ideal D) :=
        zero_lt_one.trans_le (one_le_absNorm_real B)
      refine ⟨⟨B * C, (B, C)⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, mem_idealsLE, mem_idealDivisorsAntidiagonal]
      exact ⟨by rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, mul_comm, ← le_div_iff₀ hBpos];
                  exact hz.2, rfl⟩
  rw [hswap, idealSummatory_eq_primePowerSummatory_of_eq_zero _ fun I hI ↦ by
    rw [idealVonMangoldt_eq_zero_of_not_isPrimePow hI, zero_mul],
    primePowerSummatory_apply, primePowerSummatory_apply]
  exact Finset.sum_congr rfl fun A _ ↦ by
    rw [idealVonMangoldt_of_eq_prime_pow (prime_primePowerBase A) (primePowerExponent_pos A)
      (primePowerBase_pow_primePowerExponent A)]

end ChebyshevsIdentity

/-! ### Mertens' first theorem under Axiom A -/

section MertensFirst

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

private theorem abs_idealSummatory_log_absNorm_sub_le {ρ κ η C : ℝ} (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (hη : η ∈ Set.Ico 0 ρ) (hC0 : 0 ≤ C)
    (hC : ∀ y ≥ 1, |(idealCount D y : ℝ) - κ * y ^ ρ| ≤ C * y ^ η) {x : ℝ} (hx : 1 ≤ x) :
    |idealSummatory D (fun I ↦ Real.log (Ideal.absNorm (I : Ideal D))) x -
        Real.log x * (idealCount D x : ℝ)| ≤ ((κ + C) / ρ) * x ^ ρ := by
  let S : ℝ → ℝ := fun t ↦ (idealCount D t : ℝ)
  have hS_eq (t : ℝ) :
      TauCeti.summatory (fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D))
        (fun _ ↦ (1 : ℝ)) t = S t := by
    simp [S, idealCount_def, idealsLE_def, TauCeti.summatory_apply]
  have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc 1 x) :=
    continuousOn_inv₀.mono fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'
  have habel := TauCeti.summatory_mul_eq_sub_integral_mul_of_le
    (fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D)) one_le_absNorm_real
    (fun _ ↦ (1 : ℝ)) x (fun t ht ↦ Real.differentiableAt_log (zero_lt_one.trans_le ht.1).ne')
    (by rw [Real.deriv_log']; exact hinv.integrableOn_Icc)
  simp only [one_mul, Real.deriv_log', hS_eq] at habel
  rw [← idealSummatory_def, ← intervalIntegral.integral_of_le hx] at habel
  have hle (t : ℝ) (ht : t ∈ Set.Icc 1 x) : t⁻¹ * S t ≤ (κ + C) * t ^ (ρ - 1) := by
    have ht0 : 0 < t := zero_lt_one.trans_le ht.1
    have hpow : t ^ η ≤ t ^ ρ := Real.rpow_le_rpow_of_exponent_le ht.1 hη.2.le
    have hbd : S t ≤ κ * t ^ ρ + C * t ^ η := by
      have h := (abs_le.mp (hC t ht.1)).2
      linarith
    calc t⁻¹ * S t
        ≤ t⁻¹ * (κ * t ^ ρ + C * t ^ η) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr ht0.le)
      _ ≤ t⁻¹ * (κ * t ^ ρ + C * t ^ ρ) := by gcongr
      _ = (κ + C) * (t ^ ρ * t⁻¹) := by ring
      _ = (κ + C) * t ^ (ρ - 1) := by
          rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_neg_one]
  have hint : IntervalIntegrable (fun t ↦ t⁻¹ * S t) volume 1 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact (TauCeti.integrableOn_mul_summatory (fun I : (Ideal D)⁰ ↦ Ideal.absNorm (I : Ideal D))
      (fun _ ↦ (1 : ℝ)) hinv.integrableOn_Icc).congr_fun
      (fun t _ ↦ by dsimp only; rw [hS_eq]) measurableSet_Icc
  have hmaj : IntervalIntegrable (fun t : ℝ ↦ (κ + C) * t ^ (ρ - 1)) volume 1 x :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hI0 : 0 ≤ ∫ t in (1 : ℝ)..x, t⁻¹ * S t :=
    intervalIntegral.integral_nonneg hx fun t ht ↦
      mul_nonneg (inv_nonneg.mpr (zero_le_one.trans ht.1)) (Nat.cast_nonneg _)
  have hI : ∫ t in (1 : ℝ)..x, t⁻¹ * S t ≤ ((κ + C) / ρ) * x ^ ρ := by
    calc ∫ t in (1 : ℝ)..x, t⁻¹ * S t
        ≤ ∫ t in (1 : ℝ)..x, (κ + C) * t ^ (ρ - 1) :=
          intervalIntegral.integral_mono_on hx hint hmaj hle
      _ = (κ + C) * ((x ^ ρ - 1) / ρ) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
            sub_add_cancel, Real.one_rpow]
      _ ≤ (κ + C) * (x ^ ρ / ρ) := by gcongr; linarith
      _ = ((κ + C) / ρ) * x ^ ρ := by ring
  rw [habel, sub_sub_cancel_left, abs_neg, abs_of_nonneg hI0]
  exact hI

private theorem primePowerSummatory_mul_rpow_neg_le_of_isAxiomA {ρ η : ℝ} (hA : IsAxiomA D ρ)
    (hη : η ∈ Set.Ico 0 ρ) :
    ∃ D₀ ≥ 0, ∀ x ≥ 1,
      primePowerSummatory D (fun A ↦ Real.log (Ideal.absNorm (primePowerBase A).asIdeal) *
        (Ideal.absNorm (A : Ideal D) : ℝ) ^ (-η)) x ≤ D₀ * x ^ (ρ - η) := by
  have hρ : 0 < ρ := ((isAxiomA_iff D ρ).mp hA).1
  obtain ⟨D₁, hD₁0, hD₁⟩ := hA.exists_idealPsi_le_mul_rpow
  have hηρ : 0 < ρ - η := sub_pos.mpr hη.2
  refine ⟨D₁ * ρ / (ρ - η), by positivity, fun x hx ↦ ?_⟩
  let N : PrimeIdealPow D → ℕ := fun A ↦ Ideal.absNorm (A : Ideal D)
  let w : PrimeIdealPow D → ℝ := fun A ↦ Real.log (Ideal.absNorm (primePowerBase A).asIdeal)
  have hN : ∀ A : PrimeIdealPow D, 1 ≤ (N A : ℝ) :=
    fun A ↦ one_le_two.trans (two_le_absNorm_primeIdealPow_real A)
  have hC : ∀ t ∈ Set.Icc (1 : ℝ) x, TauCeti.summatory N w t ≤ D₁ * t ^ ρ := fun t ht ↦ by
    rw [← primePowerSummatory_def, ← idealPsi_eq_primePowerSummatory]
    exact hD₁ t ht.1
  have h := TauCeti.summatory_mul_rpow_neg_le N hN w hη.1 hη.2.ne' hx hC
  rw [← primePowerSummatory_def] at h
  calc primePowerSummatory D (fun A ↦ w A * (N A : ℝ) ^ (-η)) x
      ≤ D₁ * x ^ (ρ - η) + η * D₁ * ((x ^ (ρ - η) - 1) / (ρ - η)) := h
    _ ≤ D₁ * x ^ (ρ - η) + η * D₁ * (x ^ (ρ - η) / (ρ - η)) := by
        gcongr
        · exact mul_nonneg hη.1 hD₁0
        · linarith
    _ = D₁ * ρ / (ρ - η) * x ^ (ρ - η) := by field_simp; ring

private theorem abs_primePowerSummatory_mul_card_sub_le {ρ κ η C D₀ : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ y ≥ 1, |(idealCount D y : ℝ) - κ * y ^ ρ| ≤ C * y ^ η)
    (hD₀ : ∀ x ≥ 1, primePowerSummatory D (fun A ↦
      Real.log (Ideal.absNorm (primePowerBase A).asIdeal) *
        (Ideal.absNorm (A : Ideal D) : ℝ) ^ (-η)) x ≤ D₀ * x ^ (ρ - η))
    {x : ℝ} (hx : 1 ≤ x) :
    |primePowerSummatory D (fun A ↦ Real.log (Ideal.absNorm (primePowerBase A).asIdeal) *
        (idealCount D (x / Ideal.absNorm (A : Ideal D)) : ℝ)) x -
      κ * x ^ ρ * primePowerSummatory D (fun A ↦
        Real.log (Ideal.absNorm (primePowerBase A).asIdeal) /
          (Ideal.absNorm (A : Ideal D) : ℝ) ^ ρ) x| ≤ C * D₀ * x ^ ρ := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [primePowerSummatory_apply, primePowerSummatory_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ A ∈ primePowersLE D x,
          |Real.log (Ideal.absNorm (primePowerBase A).asIdeal) *
            (idealCount D (x / Ideal.absNorm (A : Ideal D)) : ℝ) -
            κ * x ^ ρ * (Real.log (Ideal.absNorm (primePowerBase A).asIdeal) /
              (Ideal.absNorm (A : Ideal D) : ℝ) ^ ρ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ A ∈ primePowersLE D x, C * x ^ η *
          (Real.log (Ideal.absNorm (primePowerBase A).asIdeal) *
            (Ideal.absNorm (A : Ideal D) : ℝ) ^ (-η)) := by
        refine Finset.sum_le_sum fun A hA ↦ ?_
        set n : ℝ := (Ideal.absNorm (A : Ideal D) : ℝ)
        have hn : 1 ≤ n := one_le_two.trans (two_le_absNorm_primeIdealPow_real A)
        have hn0 : 0 < n := zero_lt_one.trans_le hn
        have hy : 1 ≤ x / n := (one_le_div hn0).mpr (mem_primePowersLE.mp hA)
        have hw : 0 ≤ Real.log (Ideal.absNorm (primePowerBase A).asIdeal) :=
          Real.log_natCast_nonneg _
        have hnrpow : n ^ ρ ≠ 0 := (Real.rpow_pos_of_pos hn0 ρ).ne'
        have hsplit :
            Real.log (Ideal.absNorm (primePowerBase A).asIdeal) *
                (idealCount D (x / n) : ℝ) -
              κ * x ^ ρ * (Real.log (Ideal.absNorm (primePowerBase A).asIdeal) / n ^ ρ) =
              Real.log (Ideal.absNorm (primePowerBase A).asIdeal) *
                ((idealCount D (x / n) : ℝ) - κ * (x / n) ^ ρ) := by
          rw [Real.div_rpow hx0.le hn0.le]
          field_simp [hnrpow]
        rw [hsplit, abs_mul, abs_of_nonneg hw]
        calc Real.log (Ideal.absNorm (primePowerBase A).asIdeal) *
              |(idealCount D (x / n) : ℝ) - κ * (x / n) ^ ρ|
            ≤ Real.log (Ideal.absNorm (primePowerBase A).asIdeal) * (C * (x / n) ^ η) :=
              mul_le_mul_of_nonneg_left (hC _ hy) hw
          _ = C * x ^ η * (Real.log (Ideal.absNorm (primePowerBase A).asIdeal) * n ^ (-η)) := by
              rw [Real.div_rpow hx0.le hn0.le, Real.rpow_neg hn0.le]
              ring
    _ = C * x ^ η * primePowerSummatory D (fun A ↦
          Real.log (Ideal.absNorm (primePowerBase A).asIdeal) *
            (Ideal.absNorm (A : Ideal D) : ℝ) ^ (-η)) x := by
        rw [← Finset.mul_sum, primePowerSummatory_apply]
    _ ≤ C * x ^ η * (D₀ * x ^ (ρ - η)) :=
        mul_le_mul_of_nonneg_left (hD₀ x hx) (mul_nonneg hC0 (Real.rpow_nonneg hx0.le η))
    _ = C * D₀ * (x ^ η * x ^ (ρ - η)) := by ring
    _ = C * D₀ * x ^ ρ := by rw [← Real.rpow_add hx0, add_sub_cancel]

/-- **Mertens' first theorem under Axiom A, prime-power form.** For any Dedekind domain `D`
satisfying Axiom A with exponent `ρ > 0`,
`∑_{N(A) ≤ x} log N(base A) / N(A) ^ ρ = log x + O(1)` as `x → ∞`. -/
theorem IsAxiomA.isBigO_primePowerSummatory_div_rpow_sub_log {ρ : ℝ} (hA : IsAxiomA D ρ) :
    (fun x ↦ primePowerSummatory D (fun A ↦ Real.log (Ideal.absNorm (primePowerBase A).asIdeal) /
      (Ideal.absNorm (A : Ideal D) : ℝ) ^ ρ) x - Real.log x) =O[atTop] fun _ ↦ (1 : ℝ) := by
  have hρ : 0 < ρ := ((isAxiomA_iff D ρ).mp hA).1
  set κ : ℝ := axiomAConstant D ρ
  have hκ : 0 < κ := hA.axiomAConstant_pos
  obtain ⟨η, hη, C, hC0, hC⟩ := hA.exists_abs_sub_le
  obtain ⟨D₀, _, hD₀⟩ := primePowerSummatory_mul_rpow_neg_le_of_isAxiomA hA hη
  have hηρ : 0 < ρ - η := sub_pos.mpr hη.2
  refine IsBigO.of_bound ((C / (ρ - η) + (κ + C) / ρ + C * D₀) / κ) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  set W : ℝ := primePowerSummatory D (fun A ↦
    Real.log (Ideal.absNorm (primePowerBase A).asIdeal) /
      (Ideal.absNorm (A : Ideal D) : ℝ) ^ ρ) x
  set P : ℝ := primePowerSummatory D (fun A ↦
    Real.log (Ideal.absNorm (primePowerBase A).asIdeal) *
      (idealCount D (x / Ideal.absNorm (A : Ideal D)) : ℝ)) x
  set E : ℝ := (idealCount D x : ℝ) - κ * x ^ ρ
  have hlog : |E * Real.log x| ≤ (C / (ρ - η)) * x ^ ρ := by
    have hlx : Real.log x ≤ x ^ (ρ - η) / (ρ - η) := Real.log_le_rpow_div hx0.le hηρ
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg hx)]
    calc |E| * Real.log x
        ≤ C * x ^ η * (x ^ (ρ - η) / (ρ - η)) :=
          mul_le_mul (hC x hx) hlx (Real.log_nonneg hx)
            (mul_nonneg hC0 (Real.rpow_nonneg hx0.le η))
      _ = (C / (ρ - η)) * (x ^ η * x ^ (ρ - η)) := by ring
      _ = (C / (ρ - η)) * x ^ ρ := by rw [← Real.rpow_add hx0, add_sub_cancel]
  have h1 := abs_idealSummatory_log_absNorm_sub_le hρ hκ.le hη hC0 hC hx
  rw [idealSummatory_log_absNorm_eq] at h1
  have h2 := abs_primePowerSummatory_mul_card_sub_le hC0 hC hD₀ hx
  have hxρ : 0 < x ^ ρ := Real.rpow_pos_of_pos hx0 ρ
  have hkey : κ * x ^ ρ * |W - Real.log x| ≤ (C / (ρ - η) + (κ + C) / ρ + C * D₀) * x ^ ρ := by
    have hdecomp : κ * x ^ ρ * (W - Real.log x) =
        -(P - κ * x ^ ρ * W) + (P - Real.log x * (idealCount D x : ℝ)) + E * Real.log x := by
      simp only [E]
      ring
    rw [← abs_of_pos (mul_pos hκ hxρ), ← abs_mul, hdecomp]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_neg]
    linarith [h1, h2, hlog]
  rw [norm_one, mul_one, Real.norm_eq_abs, le_div_iff₀ hκ]
  calc |W - Real.log x| * κ
      = (κ * x ^ ρ * |W - Real.log x|) / x ^ ρ := by
        field_simp [hxρ.ne']
    _ ≤ ((C / (ρ - η) + (κ + C) / ρ + C * D₀) * x ^ ρ) / x ^ ρ :=
        div_le_div_of_nonneg_right hkey hxρ.le
    _ = C / (ρ - η) + (κ + C) / ρ + C * D₀ := by
        rw [mul_div_cancel_right₀ _ hxρ.ne']

end MertensFirst

section HigherPrimePowers

private noncomputable def higherPrimePowerWeight (D : Type*) [CommRing D] [IsDedekindDomain D]
    (A : PrimeIdealPow D) : ℝ := by
  classical
  exact if Prime (A : Ideal D) then 0 else Real.log (Ideal.absNorm (primePowerBase A).asIdeal)

private theorem higherPrimePowerWeight_nonneg {D : Type*} [CommRing D] [IsDedekindDomain D]
    (A : PrimeIdealPow D) : 0 ≤ higherPrimePowerWeight D A := by
  classical
  rw [higherPrimePowerWeight]
  split_ifs <;> [exact le_rfl; exact Real.log_natCast_nonneg _]

private theorem primePowerSummatory_eq_primeSummatory_add_higher (D : Type*) [CommRing D]
    [IsDedekindDomain D] [Ring.HasFiniteQuotients D] (g : ℕ → ℝ) (x : ℝ) :
    primePowerSummatory D (fun A ↦
        Real.log (Ideal.absNorm (primePowerBase A).asIdeal) * g (Ideal.absNorm (A : Ideal D))) x =
      primeSummatory D
          (fun P ↦ Real.log (Ideal.absNorm P.asIdeal) * g (Ideal.absNorm P.asIdeal)) x +
        primePowerSummatory D (fun A ↦
          higherPrimePowerWeight D A * g (Ideal.absNorm (A : Ideal D))) x := by
  classical
  let ofP : HeightOneSpectrum D → PrimeIdealPow D := fun P ↦
    ⟨P.primeIdealPow 1, P.asIdeal, 1, Ideal.prime_of_isPrime P.ne_bot P.isPrime, zero_lt_one,
      by simp⟩
  have hofP_base (P : HeightOneSpectrum D) : primePowerBase (ofP P) = P :=
    HeightOneSpectrum.ext (primePowerBase_asIdeal_eq
      (Ideal.prime_of_isPrime P.ne_bot P.isPrime) (k := 1) (by simp [ofP]))
  have hfilt :
      (primePowersLE D x).filter (fun A : PrimeIdealPow D ↦ Prime (A : Ideal D)) =
        (primesLE D x).image ofP := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_image, mem_primePowersLE, mem_primesLE]
    constructor
    · rintro ⟨hle, hAp⟩
      have hexp1 : primePowerExponent A = 1 := (primePowerExponent_eq_one_iff A).mpr hAp
      refine ⟨primePowerBase A, ?_, Subtype.ext (Subtype.ext ?_)⟩
      · rwa [absNorm_eq_absNorm_primePowerBase_pow, hexp1, pow_one] at hle
      · rw [← primePowerBase_pow_primePowerExponent A, hexp1, pow_one]; simp [ofP]
    · rintro ⟨P, hPle, rfl⟩
      exact ⟨by simpa [ofP] using hPle,
        by simpa [ofP] using Ideal.prime_of_isPrime P.ne_bot P.isPrime⟩
  have hprime_sum :
      ∑ A ∈ (primePowersLE D x).filter (fun A : PrimeIdealPow D ↦ Prime (A : Ideal D)),
          Real.log (Ideal.absNorm (primePowerBase A).asIdeal) * g (Ideal.absNorm (A : Ideal D)) =
        primeSummatory D
          (fun P ↦ Real.log (Ideal.absNorm P.asIdeal) * g (Ideal.absNorm P.asIdeal)) x := by
    rw [hfilt, Finset.sum_image, primeSummatory_apply]
    · exact Finset.sum_congr rfl fun P _ ↦ by rw [hofP_base]; simp [ofP]
    · exact fun P _ Q _ hPQ ↦
        HeightOneSpectrum.primeIdealPow_one_injective (congrArg Subtype.val hPQ)
  have hhigh_sum :
      ∑ A ∈ (primePowersLE D x).filter (fun A : PrimeIdealPow D ↦ ¬ Prime (A : Ideal D)),
          Real.log (Ideal.absNorm (primePowerBase A).asIdeal) * g (Ideal.absNorm (A : Ideal D)) =
        primePowerSummatory D (fun A ↦
          higherPrimePowerWeight D A * g (Ideal.absNorm (A : Ideal D))) x := by
    calc ∑ A ∈ (primePowersLE D x).filter (fun A : PrimeIdealPow D ↦ ¬ Prime (A : Ideal D)),
            Real.log (Ideal.absNorm (primePowerBase A).asIdeal) * g (Ideal.absNorm (A : Ideal D))
      _ = ∑ A ∈ (primePowersLE D x).filter (fun A : PrimeIdealPow D ↦ ¬ Prime (A : Ideal D)),
            higherPrimePowerWeight D A * g (Ideal.absNorm (A : Ideal D)) :=
          Finset.sum_congr rfl fun A hA ↦ by
            rw [higherPrimePowerWeight, ite_eq_right (Finset.mem_filter.mp hA).2]
      _ = ∑ A ∈ primePowersLE D x,
            higherPrimePowerWeight D A * g (Ideal.absNorm (A : Ideal D)) :=
          Finset.sum_filter_of_ne fun A _ hne hAp ↦ hne (by simp [higherPrimePowerWeight, hAp])
      _ = primePowerSummatory D (fun A ↦
            higherPrimePowerWeight D A * g (Ideal.absNorm (A : Ideal D))) x :=
          (primePowerSummatory_apply D _ x).symm
  rw [primePowerSummatory_apply, ← Finset.sum_filter_add_sum_filter_not (primePowersLE D x)
      (fun A : PrimeIdealPow D ↦ Prime (A : Ideal D)), hprime_sum, hhigh_sum]

end HigherPrimePowers

section MertensFirstPrimes

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

private theorem idealPsi_sub_idealTheta_le_mul_rpow {ρ : ℝ} (hA : IsAxiomA D ρ) :
    ∃ B₀ ≥ 0, ∀ t ≥ 1, idealPsi D t - idealTheta D t ≤ B₀ * t ^ (3 * ρ / 4) := by
  have hρ : 0 < ρ := ((isAxiomA_iff D ρ).mp hA).1
  obtain ⟨η, hη, C, hC0, hC⟩ := hA.exists_abs_sub_le
  set κ : ℝ := axiomAConstant D ρ
  have hκ : 0 ≤ κ := hA.axiomAConstant_pos.le
  refine ⟨(κ + C) * (4 / ρ), by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hsq1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht
  have hsq_bd : (idealCount D (Real.sqrt t) : ℝ) ≤ (κ + C) * t ^ (ρ / 2) := by
    have hbd := (abs_le.mp (hC (Real.sqrt t) hsq1)).2
    have hpow : (Real.sqrt t) ^ η ≤ (Real.sqrt t) ^ ρ :=
      Real.rpow_le_rpow_of_exponent_le hsq1 hη.2.le
    have hsq_eq : (Real.sqrt t) ^ ρ = t ^ (ρ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le, one_div_mul_eq_div]
    calc (idealCount D (Real.sqrt t) : ℝ)
        ≤ κ * (Real.sqrt t) ^ ρ + C * (Real.sqrt t) ^ η := by linarith
      _ ≤ κ * (Real.sqrt t) ^ ρ + C * (Real.sqrt t) ^ ρ := by gcongr
      _ = (κ + C) * t ^ (ρ / 2) := by rw [hsq_eq]; ring
  have hlog_bd : Real.log t ≤ (4 / ρ) * t ^ (ρ / 4) := by
    calc Real.log t ≤ t ^ (ρ / 4) / (ρ / 4) := Real.log_le_rpow_div ht0.le (by linarith)
      _ = (4 / ρ) * t ^ (ρ / 4) := by ring
  calc idealPsi D t - idealTheta D t
      ≤ (idealCount D (Real.sqrt t) : ℝ) * Real.log t := idealPsi_sub_idealTheta_le D ht
    _ ≤ ((κ + C) * t ^ (ρ / 2)) * ((4 / ρ) * t ^ (ρ / 4)) :=
        mul_le_mul hsq_bd hlog_bd (Real.log_nonneg ht) (by positivity)
    _ = (κ + C) * (4 / ρ) * (t ^ (ρ / 2) * t ^ (ρ / 4)) := by ring
    _ = (κ + C) * (4 / ρ) * t ^ (3 * ρ / 4) := by
        rw [← Real.rpow_add ht0]; congr 2; ring

private theorem exists_higherPrimePower_div_rpow_le {ρ : ℝ} (hA : IsAxiomA D ρ) :
    ∃ B ≥ 0, ∀ x ≥ 1, primePowerSummatory D (fun A ↦
      higherPrimePowerWeight D A * (Ideal.absNorm (A : Ideal D) : ℝ) ^ (-ρ)) x ≤ B := by
  have hρ : 0 < ρ := ((isAxiomA_iff D ρ).mp hA).1
  obtain ⟨B₀, hB₀0, hB₀⟩ := idealPsi_sub_idealTheta_le_mul_rpow hA
  refine ⟨5 * B₀, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  let N : PrimeIdealPow D → ℕ := fun A ↦ Ideal.absNorm (A : Ideal D)
  have hN : ∀ A : PrimeIdealPow D, 1 ≤ (N A : ℝ) :=
    fun A ↦ one_le_two.trans (two_le_absNorm_primeIdealPow_real A)
  have hC : ∀ t ∈ Set.Icc (1 : ℝ) x,
      TauCeti.summatory N (higherPrimePowerWeight D) t ≤ B₀ * t ^ (3 * ρ / 4) := fun t ht ↦ by
    have hsplit := primePowerSummatory_eq_primeSummatory_add_higher D (fun _ ↦ 1) t
    simp only [mul_one] at hsplit
    rw [← idealPsi_eq_primePowerSummatory, ← idealTheta_def] at hsplit
    rw [← primePowerSummatory_def]
    linarith [hB₀ t ht.1]
  have h := TauCeti.summatory_mul_rpow_neg_le N hN (higherPrimePowerWeight D)
    hρ.le (by linarith : 3 * ρ / 4 ≠ ρ) hx hC
  rw [← primePowerSummatory_def] at h
  have hpow0 : 0 ≤ x ^ (3 * ρ / 4 - ρ) := Real.rpow_nonneg hx0.le _
  have hpow1 : x ^ (3 * ρ / 4 - ρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hfrac : (x ^ (3 * ρ / 4 - ρ) - 1) / (3 * ρ / 4 - ρ) =
      (4 / ρ) * (1 - x ^ (3 * ρ / 4 - ρ)) := by field_simp [hρ.ne']; ring
  rw [hfrac] at h
  calc primePowerSummatory D (fun A ↦
        higherPrimePowerWeight D A * (Ideal.absNorm (A : Ideal D) : ℝ) ^ (-ρ)) x
      ≤ B₀ * x ^ (3 * ρ / 4 - ρ) + ρ * B₀ * ((4 / ρ) * (1 - x ^ (3 * ρ / 4 - ρ))) := h
    _ = B₀ * x ^ (3 * ρ / 4 - ρ) + 4 * B₀ * (1 - x ^ (3 * ρ / 4 - ρ)) := by field_simp [hρ.ne']
    _ ≤ B₀ * 1 + 4 * B₀ * 1 := by gcongr; linarith
    _ = 5 * B₀ := by ring

/-- **Mertens' first theorem under Axiom A.** For any Dedekind domain `D` satisfying Axiom A with
exponent `ρ > 0`, `∑_{N(P) ≤ x} log N(P) / N(P) ^ ρ = log x + O(1)` as `x → ∞`. -/
theorem IsAxiomA.isBigO_primeSummatory_log_div_rpow_sub_log {ρ : ℝ} (hA : IsAxiomA D ρ) :
    (fun x ↦ primeSummatory D (fun P ↦ Real.log (Ideal.absNorm P.asIdeal) /
      (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) x - Real.log x) =O[atTop] fun _ ↦ (1 : ℝ) := by
  obtain ⟨B, _, hB⟩ := exists_higherPrimePower_div_rpow_le hA
  let R : ℝ → ℝ := fun x ↦ primePowerSummatory D (fun A ↦
    higherPrimePowerWeight D A * (Ideal.absNorm (A : Ideal D) : ℝ) ^ (-ρ)) x
  have hsplit (x : ℝ) :
      primePowerSummatory D (fun A ↦ Real.log (Ideal.absNorm (primePowerBase A).asIdeal) /
          (Ideal.absNorm (A : Ideal D) : ℝ) ^ ρ) x =
        primeSummatory D (fun P ↦ Real.log (Ideal.absNorm P.asIdeal) /
          (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) x + R x := by
    simpa only [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)] using
      primePowerSummatory_eq_primeSummatory_add_higher D (fun n ↦ (n : ℝ) ^ (-ρ)) x
  have hRO : R =O[atTop] fun _ ↦ (1 : ℝ) := by
    refine IsBigO.of_bound B ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hnn : 0 ≤ R x := by
      dsimp only [R]
      rw [primePowerSummatory_def]
      exact TauCeti.summatory_nonneg _ (fun A ↦
        mul_nonneg (higherPrimePowerWeight_nonneg A) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) x
    rw [norm_one, mul_one, Real.norm_of_nonneg hnn]
    exact hB x hx
  refine ((hA.isBigO_primePowerSummatory_div_rpow_sub_log).sub hRO).congr_left fun x ↦ ?_
  rw [hsplit x]; ring

/-- Uniform form of Mertens' first theorem on `[2, ∞)` under Axiom A with exponent `ρ > 0`. -/
theorem IsAxiomA.exists_abs_primeSummatory_log_div_rpow_sub_log_le {ρ : ℝ} (hA : IsAxiomA D ρ) :
    ∃ C, ∀ t ≥ 2, |primeSummatory D (fun P ↦ Real.log (Ideal.absNorm P.asIdeal) /
      (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) t - Real.log t| ≤ C := by
  set S : ℝ → ℝ := primeSummatory D (fun P ↦ Real.log (Ideal.absNorm P.asIdeal) /
    (Ideal.absNorm P.asIdeal : ℝ) ^ ρ)
  have hnn : ∀ P : HeightOneSpectrum D,
      0 ≤ Real.log (Ideal.absNorm P.asIdeal) / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ :=
    fun P ↦ div_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hmono : Monotone S := fun _ _ hxy ↦ by
    dsimp only [S]
    rw [primeSummatory_def, primeSummatory_def]
    exact TauCeti.summatory_mono _ hnn hxy
  have hS0 (t : ℝ) : 0 ≤ S t := by
    dsimp only [S]
    rw [primeSummatory_def]
    exact TauCeti.summatory_nonneg _ hnn t
  obtain ⟨c, hc⟩ := hA.isBigO_primeSummatory_log_div_rpow_sub_log.bound
  obtain ⟨X, hX⟩ := eventually_atTop.mp hc
  set Y : ℝ := max X 2
  refine ⟨max c (S Y + Real.log Y), fun t ht ↦ ?_⟩
  rcases le_or_gt Y t with hYt | htY
  · have hbd := hX t ((le_max_left X 2).trans hYt)
    rw [Real.norm_eq_abs, norm_one, mul_one] at hbd
    exact hbd.trans (le_max_left _ _)
  · have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    have hlogY : Real.log t ≤ Real.log Y := Real.log_le_log (by linarith) htY.le
    have hStY : S t ≤ S Y := hmono htY.le
    have habs : |S t - Real.log t| ≤ S Y + Real.log Y := by
      rw [abs_le]; constructor <;> linarith [hS0 t, hS0 Y]
    exact habs.trans (le_max_right _ _)

end MertensFirstPrimes

/-! ### Mertens' second theorem under Axiom A -/

section MertensSecond

section ConstantDef

variable (D : Type*) [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- **Generalized Mertens constant** $C_{D,\rho}$ of a Dedekind domain `D` at exponent `ρ > 0`:
the limit of `∑_{N(P) ≤ x} N(P) ^ (-ρ) - log (log x)` as `x → ∞`. -/
noncomputable def mertensConstantRho (ρ : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun x ↦
    primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹) x - Real.log (Real.log x)

/-- Definitional equality for `PaperLib.IsDedekindDomain.mertensConstantRho`. -/
theorem mertensConstantRho_def (ρ : ℝ) :
    mertensConstantRho D ρ = Filter.limUnder Filter.atTop fun x ↦
      primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹) x -
        Real.log (Real.log x) := by rfl

end ConstantDef

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

private theorem primeSummatory_inv_rpow_eq (ρ : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹) x =
      primeSummatory D (fun P ↦ Real.log (Ideal.absNorm P.asIdeal) /
        (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) x / Real.log x +
        (Real.log (Real.log x) - Real.log (Real.log 2)) +
      ∫ t in Set.Ioc 2 x, (primeSummatory D (fun P ↦ Real.log (Ideal.absNorm P.asIdeal) /
        (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) t - Real.log t) * (t⁻¹ / Real.log t ^ 2) := by
  let N : HeightOneSpectrum D → ℕ := fun P ↦ Ideal.absNorm P.asIdeal
  let w : HeightOneSpectrum D → ℝ := fun P ↦
    Real.log (Ideal.absNorm P.asIdeal) / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ
  let S : ℝ → ℝ := primeSummatory D w
  let g : ℝ → ℝ := fun t ↦ (Real.log t)⁻¹
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ g t := fun t ht ↦
    Real.differentiableAt_inv_log (by linarith [ht.1] : (0 : ℝ) < t).ne'
      (by linarith [ht.1] : (1 : ℝ) < t).ne' (by linarith [ht.1] : (-1 : ℝ) < t).ne'
  have hint_g : IntegrableOn (deriv g) (Set.Icc (2 : ℝ) x) := by
    simp only [g, Real.deriv_inv_log, neg_div]
    exact ((TauCeti.Real.continuousOn_inv_div_log_pow 2).neg.mono
      fun t (ht : t ∈ Set.Icc 2 x) ↦ one_lt_two.trans_le ht.1).integrableOn_Icc
  have habel := TauCeti.summatory_mul_eq_sub_integral_mul_of_le N
    (fun P ↦ two_le_absNorm_asIdeal_real P) w x hdiff hint_g
  have hL : TauCeti.summatory N (fun P ↦ w P * g (N P)) x =
      primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹) x := by
    rw [primeSummatory_def]
    refine congrArg (fun u ↦ TauCeti.summatory N u x) (funext fun P ↦ ?_)
    have hlog : Real.log (Ideal.absNorm P.asIdeal : ℝ) ≠ 0 :=
      (Real.log_pos (by linarith [two_le_absNorm_asIdeal_real P])).ne'
    simp only [w, g, N]
    rw [div_mul_eq_mul_div, mul_comm (Real.log _), div_eq_mul_inv, inv_mul_cancel₀ hlog, one_mul]
  have hI : ∫ t in Set.Ioc (2 : ℝ) x, deriv g t * TauCeti.summatory N w t =
      -∫ t in Set.Ioc (2 : ℝ) x, S t / (t * Real.log t ^ 2) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (by linarith [ht.1] : (0 : ℝ) < t).ne'
    have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    rw [← primeSummatory_def]; simp only [g, S, Real.deriv_inv_log_apply]; field_simp
  rw [hL, ← primeSummatory_def, hI, sub_neg_eq_add, inv_mul_eq_div] at habel
  have hsplit : ∫ t in Set.Ioc 2 x, S t / (t * Real.log t ^ 2) =
      ∫ t in Set.Ioc 2 x, (t⁻¹ / Real.log t + (S t - Real.log t) * (t⁻¹ / Real.log t ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (by linarith [ht.1] : (0 : ℝ) < t).ne'
    have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    field_simp; ring
  have hIcc : Set.Icc (2 : ℝ) x ⊆ Set.Ioi 1 := fun t ht ↦ one_lt_two.trans_le ht.1
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹ / Real.log t ^ 2) (Set.Icc 2 x) :=
    (TauCeti.Real.continuousOn_inv_div_log_pow 2).mono hIcc
  have hint₁ : IntegrableOn (fun t : ℝ ↦ t⁻¹ / Real.log t) (Set.Ioc 2 x) := by
    simpa only [pow_one] using ((TauCeti.Real.continuousOn_inv_div_log_pow 1).mono
      hIcc).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint₂ : IntegrableOn (fun t ↦ (S t - Real.log t) * (t⁻¹ / Real.log t ^ 2))
      (Set.Ioc 2 x) := by
    have hS' : IntegrableOn (fun t ↦ t⁻¹ / Real.log t ^ 2 * S t) (Set.Icc 2 x) :=
      (TauCeti.integrableOn_mul_summatory N w hcont.integrableOn_Icc).congr_fun
        (fun t _ ↦ by dsimp only [N, S]; rw [← primeSummatory_def]) measurableSet_Icc
    have hlog' : IntegrableOn (fun t ↦ t⁻¹ / Real.log t ^ 2 * Real.log t) (Set.Icc 2 x) :=
      (hcont.mul (Real.continuousOn_log.mono fun t ht ↦
        (by linarith [ht.1] : (0 : ℝ) < t).ne')).integrableOn_Icc
    refine ((hS'.sub hlog').mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun t _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
  rw [habel, hsplit, integral_add hint₁ hint₂, ← intervalIntegral.integral_of_le hx,
    integral_inv_div_log one_lt_two (by linarith)]
  change _ = S x / Real.log x + (Real.log (Real.log x) - Real.log (Real.log 2)) + _
  ring

private theorem exists_isBigO_primeSummatory_inv_rpow_sub_log_log_sub {ρ : ℝ} (hA : IsAxiomA D ρ) :
    ∃ B, (fun x ↦ primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹) x -
      Real.log (Real.log x) - B) =O[atTop] fun x ↦ (Real.log x)⁻¹ := by
  obtain ⟨C, hC⟩ := hA.exists_abs_primeSummatory_log_div_rpow_sub_log_le
  set S : ℝ → ℝ := primeSummatory D (fun P ↦
    Real.log (Ideal.absNorm P.asIdeal) / (Ideal.absNorm P.asIdeal : ℝ) ^ ρ) with hS
  set R : ℝ → ℝ := fun t ↦ (S t - Real.log t) * (t⁻¹ / Real.log t ^ 2) with hR
  have hRle (t : ℝ) (ht : 2 ≤ t) : ‖R t‖ ≤ C * (t⁻¹ / Real.log t ^ 2) := by
    rw [hR, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg
      (div_nonneg (inv_nonneg.mpr (by linarith)) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hC t ht)
      (div_nonneg (inv_nonneg.mpr (by linarith)) (sq_nonneg _))
  have hRmeas : AEStronglyMeasurable R := by
    have hSmono : Monotone S := fun _ _ hxy ↦ by
      rw [hS, primeSummatory_def, primeSummatory_def]
      exact TauCeti.summatory_mono _ (fun P ↦
        div_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hxy
    exact ((hSmono.measurable.sub Real.measurable_log).mul
      (measurable_inv.div (Real.measurable_log.pow_const 2))).aestronglyMeasurable
  have hRint {a : ℝ} (ha : 2 ≤ a) : IntegrableOn R (Set.Ioi a) :=
    ((integrableOn_inv_div_log_sq_Ioi (by linarith : (1 : ℝ) < a)).const_mul C).mono'
      hRmeas.restrict ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        hRle t (ha.trans (le_of_lt ht)))
  refine ⟨1 - Real.log (Real.log 2) + ∫ t in Set.Ioi 2, R t, IsBigO.of_bound (2 * C) ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsplit : ∫ t in Set.Ioc 2 x, R t = (∫ t in Set.Ioi 2, R t) - ∫ t in Set.Ioi x, R t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi ((hRint le_rfl).mono_set Set.Ioc_subset_Ioi_self) (hRint hx)]
    ring
  have htail : ‖∫ t in Set.Ioi x, R t‖ ≤ C * (Real.log x)⁻¹ := by
    rw [← integral_inv_div_log_sq_Ioi (by linarith : (1 : ℝ) < x), ← integral_const_mul]
    exact norm_integral_le_of_norm_le
      ((integrableOn_inv_div_log_sq_Ioi (by linarith : (1 : ℝ) < x)).const_mul C)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ hRle t (hx.trans (le_of_lt ht)))
  have hSx : |S x / Real.log x - 1| ≤ C * (Real.log x)⁻¹ := by
    rw [← div_self hlogx.ne', ← sub_div, abs_div, abs_of_pos hlogx, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hC x hx) (inv_nonneg.mpr hlogx.le)
  rw [primeSummatory_inv_rpow_eq ρ hx, ← hS, hsplit, Real.norm_eq_abs,
    Real.norm_of_nonneg (inv_nonneg.mpr hlogx.le)]
  rw [Real.norm_eq_abs] at htail
  calc _ = |(S x / Real.log x - 1) - ∫ t in Set.Ioi x, R t| := by congr 1; ring
    _ ≤ |S x / Real.log x - 1| + |∫ t in Set.Ioi x, R t| := abs_sub _ _
    _ ≤ 2 * C * (Real.log x)⁻¹ := by linarith

/-- **Mertens' second theorem under Axiom A.** For any Dedekind domain `D` satisfying Axiom A with
exponent `ρ > 0`, `∑_{N(P) ≤ x} N(P) ^ (-ρ) = log (log x) + mertensConstantRho D ρ + O(1 / log x)`
as `x → ∞`. -/
theorem IsAxiomA.isBigO_primeSummatory_inv_rpow_sub_log_log {ρ : ℝ} (hA : IsAxiomA D ρ) :
    (fun x ↦ primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹) x -
      Real.log (Real.log x) - mertensConstantRho D ρ) =O[atTop] fun x ↦ (Real.log x)⁻¹ := by
  obtain ⟨B, hB⟩ := exists_isBigO_primeSummatory_inv_rpow_sub_log_log_sub hA
  have hlim : Tendsto (fun x ↦ primeSummatory D (fun P ↦
      ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹) x - Real.log (Real.log x)) atTop (𝓝 B) := by
    have h := (hB.trans_tendsto (Real.tendsto_log_atTop.inv_tendsto_atTop)).add_const B
    simpa using h
  rwa [mertensConstantRho_def, hlim.limUnder_eq]

/-- **Mertens' second theorem under Axiom A, limit form.** As `x → ∞`,
`∑_{N(P) ≤ x} N(P) ^ (-ρ) - log (log x)` tends to `mertensConstantRho D ρ`. -/
theorem IsAxiomA.tendsto_primeSummatory_inv_rpow_sub_log_log {ρ : ℝ} (hA : IsAxiomA D ρ) :
    Tendsto (fun x ↦ primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ ρ)⁻¹) x -
      Real.log (Real.log x)) atTop (𝓝 (mertensConstantRho D ρ)) := by
  have h := ((hA.isBigO_primeSummatory_inv_rpow_sub_log_log).trans_tendsto
    (Real.tendsto_log_atTop.inv_tendsto_atTop)).add_const (mertensConstantRho D ρ)
  simpa using h

end MertensSecond

/-! ### Critical (`ρ = 1`) and subcritical (`0 < ρ < 1`) consequences -/

section CriticalAndSubcritical

variable {D : Type*} [CommRing D] [IsDedekindDomain D] [Ring.HasFiniteQuotients D]

/-- Under Axiom A with exponent `1`, there exists `C : ℝ` such that eventually
`∑_{N(P) ≤ x} N(P)⁻¹ ≤ log (log x) + C`. -/
theorem IsAxiomA.exists_primeSummatory_inv_le_log_log_add_of_one (hA : IsAxiomA D 1) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∑ P ∈ primesLE D x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ Real.log (Real.log x) + C := by
  obtain ⟨K, hK⟩ := hA.isBigO_primeSummatory_inv_rpow_sub_log_log.bound
  refine ⟨mertensConstantRho D 1 + K, ?_⟩
  filter_upwards [hK, eventually_ge_atTop (Real.exp 1)] with x hx hxe
  have hlog1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hxe)).mpr hxe
  have hinv_le1 : ‖(Real.log x)⁻¹‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hlog1))]
    exact inv_le_one_of_one_le₀ hlog1
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hx)
    (norm_pos_iff.mpr (inv_ne_zero (by linarith)))
  have hdiff : ∑ P ∈ primesLE D x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ - Real.log (Real.log x) -
      mertensConstantRho D 1 ≤ K := by
    calc ∑ P ∈ primesLE D x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ - Real.log (Real.log x) -
          mertensConstantRho D 1
        ≤ ‖primeSummatory D (fun P ↦ ((Ideal.absNorm P.asIdeal : ℝ) ^ (1 : ℝ))⁻¹) x -
            Real.log (Real.log x) - mertensConstantRho D 1‖ := by
          simp only [Real.rpow_one, primeSummatory_apply]; exact le_abs_self _
      _ ≤ K * ‖(Real.log x)⁻¹‖ := hx
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hinv_le1 hK0
      _ = K := mul_one K
  linarith

/-- Under Axiom A with subcritical exponent `ρ < 1`, the prime-reciprocal series
`∑_P N(P)⁻¹` is summable. -/
theorem IsAxiomA.summable_inv_absNorm_of_lt_one {ρ : ℝ} (hA : IsAxiomA D ρ) (hρ1 : ρ < 1) :
    Summable fun P : HeightOneSpectrum D ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
  have hsum := hA.summable_idealTerm_one_of_lt_re (w := (1 : ℂ)) (by simpa using hρ1)
  have hinj : Function.Injective (fun P : HeightOneSpectrum D ↦
      (⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero P.ne_bot⟩ : (Ideal D)⁰)) :=
    fun P Q h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h)
  have hP := hsum.comp_injective hinj
  refine (Complex.reCLM.summable hP).congr fun P ↦ ?_
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [Complex.cpow_neg_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]

private theorem primeSummatory_inv_sub_le {ρ c X Y : ℝ} (hρ1 : ρ < 1) (hc0 : 0 ≤ c)
    (hX2 : 2 ≤ X) (hXY : X ≤ Y)
    (hpi : ∀ t, X ≤ t → (primeCount D t : ℝ) ≤ c * (t ^ ρ / Real.log t)) :
    primeSummatory D (fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹) Y -
        primeSummatory D (fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹) X ≤
      (primeCount D Y : ℝ) / Y + (c / (1 - ρ)) * (X ^ (ρ - 1) / Real.log X) := by
  let N : HeightOneSpectrum D → ℕ := fun P ↦ Ideal.absNorm P.asIdeal
  let w : HeightOneSpectrum D → ℝ := fun _ ↦ 1
  let g : ℝ → ℝ := fun t ↦ t⁻¹
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hsum_w (t : ℝ) : TauCeti.summatory N w t = (primeCount D t : ℝ) := by
    simp [w, N, TauCeti.summatory_apply, ← primesLE_def, primeCount_def]
  have hsum_f (t : ℝ) :
      TauCeti.summatory N (fun P ↦ w P * g (N P)) t =
        primeSummatory D (fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹) t := by
    rw [primeSummatory_def]; simp [w, g, N]
  have hg_diff : ∀ t ∈ Set.Icc X Y, DifferentiableAt ℝ g t :=
    fun t ht ↦ differentiableAt_inv (by linarith [ht.1] : t ≠ 0)
  have hg_cont : ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Set.Icc X Y) :=
    ((continuous_id.pow 2).continuousOn.inv₀
      fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1] : (t : ℝ) ≠ 0)).neg
  have hg_int : IntegrableOn (deriv g) (Set.Icc X Y) := by
    simpa only [g, deriv_inv'] using hg_cont.integrableOn_Icc
  have habel := TauCeti.summatory_mul_eq_sub_sub_integral_mul N w hXY hg_diff hg_int
  rw [hsum_f Y, hsum_f X, hsum_w Y, hsum_w X] at habel
  have hI : ∫ t in Set.Ioc X Y, deriv g t * TauCeti.summatory N w t =
      -∫ t in Set.Ioc X Y, (t ^ 2)⁻¹ * (primeCount D t : ℝ) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [hsum_w t]; simp only [g, deriv_inv', neg_mul]
  rw [hI, sub_neg_eq_add] at habel
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t ^ 2)⁻¹ * (primeCount D t : ℝ)) volume X Y := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hXY]
    have hpos_cont : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.Icc X Y) :=
      (continuous_id.pow 2).continuousOn.inv₀
        fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1] : (t : ℝ) ≠ 0)
    exact (TauCeti.integrableOn_mul_summatory N w hpos_cont.integrableOn_Icc).congr_fun
      (fun t _ ↦ by dsimp only; rw [hsum_w t]) measurableSet_Icc
  have hmaj : IntervalIntegrable (fun t : ℝ ↦ (c / Real.log X) * t ^ (ρ - 2)) volume X Y :=
    (intervalIntegral.intervalIntegrable_rpow
      (Or.inr (Set.notMem_uIcc_of_lt hX0 hY0))).const_mul _
  have hmono : ∫ t in Set.Ioc X Y, (t ^ 2)⁻¹ * (primeCount D t : ℝ) ≤
      (c / (1 - ρ)) * (X ^ (ρ - 1) / Real.log X) := by
    rw [← intervalIntegral.integral_of_le hXY]
    calc ∫ t in X..Y, (t ^ 2)⁻¹ * (primeCount D t : ℝ)
        ≤ ∫ t in X..Y, (c / Real.log X) * t ^ (ρ - 2) := by
          refine intervalIntegral.integral_mono_on hXY hint hmaj fun t ht ↦ ?_
          have ht0 : 0 < t := by linarith [ht.1]
          have hlog_le : Real.log X ≤ Real.log t := Real.log_le_log hX0 ht.1
          calc (t ^ 2)⁻¹ * (primeCount D t : ℝ)
              ≤ (t ^ 2)⁻¹ * (c * (t ^ ρ / Real.log t)) :=
                mul_le_mul_of_nonneg_left (hpi t ht.1) (by positivity)
            _ ≤ (t ^ 2)⁻¹ * (c * (t ^ ρ / Real.log X)) := by gcongr
            _ = (c / Real.log X) * (t ^ ρ / t ^ 2) := by ring
            _ = (c / Real.log X) * t ^ (ρ - 2) := by
                rw [← Real.rpow_two t, ← Real.rpow_sub ht0]
      _ = (c / Real.log X) * ((Y ^ (ρ - 1) - X ^ (ρ - 1)) / (ρ - 1)) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow
            (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt hX0 hY0⟩)]
          norm_num [show ρ - 2 + 1 = ρ - 1 by ring]
      _ = (c / (1 - ρ)) * ((X ^ (ρ - 1) - Y ^ (ρ - 1)) / Real.log X) := by
          field_simp [hlogX.ne', show 1 - ρ ≠ 0 by linarith, show ρ - 1 ≠ 0 by linarith]; ring
      _ ≤ (c / (1 - ρ)) * (X ^ (ρ - 1) / Real.log X) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hlogX.le)
            (div_nonneg hc0 (by linarith))
          linarith [Real.rpow_nonneg hY0.le (ρ - 1)]
  have hXneg : 0 ≤ X⁻¹ * (primeCount D X : ℝ) :=
    mul_nonneg (inv_nonneg.mpr hX0.le) (Nat.cast_nonneg _)
  rw [habel, inv_mul_eq_div]; linarith

/-- Under Axiom A with subcritical exponent `ρ < 1`, the tail `∑_{N(P) > X} N(P)⁻¹` satisfies
`O(X ^ (ρ - 1) / log X)` as `X → ∞`. -/
theorem IsAxiomA.tsum_tail_inv_absNorm_isBigO_of_lt_one {ρ : ℝ}
    (hA : IsAxiomA D ρ) (hρ1 : ρ < 1) :
    (fun X : ℝ ↦ ∑' P : {P : HeightOneSpectrum D // X < (Ideal.absNorm P.asIdeal : ℝ)},
      (Ideal.absNorm (P : HeightOneSpectrum D).asIdeal : ℝ)⁻¹) =O[atTop]
        fun X ↦ X ^ (ρ - 1) / Real.log X := by
  let f : HeightOneSpectrum D → ℝ := fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹
  have hf_sum : Summable f := hA.summable_inv_absNorm_of_lt_one hρ1
  obtain ⟨c, hc⟩ := hA.primeCount_isBigO_rpow_div_log.bound
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hc
  set X₁ : ℝ := max X₀ 2
  have hc0 : 0 ≤ c := by
    have hX := hX₀ X₁ (le_max_left X₀ 2)
    have hpos : 0 < ‖X₁ ^ ρ / Real.log X₁‖ := by
      have hX2 : 2 ≤ X₁ := le_max_right X₀ 2
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) ρ)
        (Real.log_nonneg (by linarith)))]
      exact div_pos (Real.rpow_pos_of_pos (by linarith) ρ) (Real.log_pos (by linarith))
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hX) hpos
  have hpi_bd (t : ℝ) (ht : X₁ ≤ t) : (primeCount D t : ℝ) ≤ c * (t ^ ρ / Real.log t) := by
    have ht2 : 2 ≤ t := (le_max_right X₀ 2).trans ht
    have h := hX₀ t ((le_max_left X₀ 2).trans ht)
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
      (div_nonneg (Real.rpow_nonneg (by linarith) ρ) (Real.log_nonneg (by linarith)))] at h
  have htail_eq (X : ℝ) :
      ∑' P : {P : HeightOneSpectrum D // X < (Ideal.absNorm P.asIdeal : ℝ)},
          f (P : HeightOneSpectrum D) =
        (∑' P : HeightOneSpectrum D, f P) - primeSummatory D f X := by
    let e : {P : HeightOneSpectrum D // X < (Ideal.absNorm P.asIdeal : ℝ)} ≃
        ↑(primesLE D X : Set (HeightOneSpectrum D))ᶜ :=
      { toFun := fun P ↦ ⟨P.1, by simp [mem_primesLE, not_le.mpr P.2]⟩
        invFun := fun P ↦ ⟨P.1, by
          have hmem : P.1 ∉ primesLE D X := P.2; rwa [mem_primesLE, not_le] at hmem⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have he :
        ∑' P : {P : HeightOneSpectrum D // X < (Ideal.absNorm P.asIdeal : ℝ)},
            f (P : HeightOneSpectrum D) =
          ∑' P : ↑(primesLE D X : Set (HeightOneSpectrum D))ᶜ, f (P : HeightOneSpectrum D) :=
      e.tsum_eq (fun P : ↑(primesLE D X : Set (HeightOneSpectrum D))ᶜ ↦
        f (P : HeightOneSpectrum D))
    rw [he, primeSummatory_apply]
    exact eq_sub_of_add_eq' (hf_sum.sum_add_tsum_compl (s := primesLE D X))
  have hlim_sum : Tendsto (primeSummatory D f) atTop (𝓝 (∑' P : HeightOneSpectrum D, f P)) := by
    have ht := hf_sum.hasSum.comp
      (TauCeti.tendsto_normLE_atTop (fun P : HeightOneSpectrum D ↦ Ideal.absNorm P.asIdeal))
    exact ht.congr fun x ↦ by rw [primeSummatory_apply, primesLE_def]; rfl
  have hlim_piY : Tendsto (fun Y : ℝ ↦ (primeCount D Y : ℝ) / Y) atTop (𝓝 0) := by
    have hneg : Tendsto (fun Y : ℝ ↦ (c / Real.log 2) * Y ^ (ρ - 1)) atTop (𝓝 0) := by
      simpa only [mul_zero, neg_sub] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - ρ)).const_mul (c / Real.log 2)
    refine squeeze_zero' ?_ ?_ hneg
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
      exact div_nonneg (Nat.cast_nonneg _) hY.le
    · filter_upwards [eventually_ge_atTop X₁] with Y hY
      have hY2 : 2 ≤ Y := (le_max_right X₀ 2).trans hY
      have hY0 : 0 < Y := by linarith
      have hlogY : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY2
      calc (primeCount D Y : ℝ) / Y
          ≤ (c * (Y ^ ρ / Real.log Y)) / Y :=
            div_le_div_of_nonneg_right (hpi_bd Y hY) hY0.le
        _ ≤ (c * (Y ^ ρ / Real.log 2)) / Y := by gcongr
        _ = (c / Real.log 2) * (Y ^ ρ / Y) := by ring
        _ = (c / Real.log 2) * Y ^ (ρ - 1) := by rw [Real.rpow_sub_one hY0.ne']
  refine IsBigO.of_bound (c / (1 - ρ)) ?_
  filter_upwards [eventually_ge_atTop X₁] with X hX
  have hX2 : 2 ≤ X := (le_max_right X₀ 2).trans hX
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have htail_nn : 0 ≤ ∑' P : {P : HeightOneSpectrum D // X < (Ideal.absNorm P.asIdeal : ℝ)},
      f (P : HeightOneSpectrum D) := tsum_nonneg fun P ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have htail_bd :
      ∑' P : {P : HeightOneSpectrum D // X < (Ideal.absNorm P.asIdeal : ℝ)},
          f (P : HeightOneSpectrum D) ≤ (c / (1 - ρ)) * (X ^ (ρ - 1) / Real.log X) := by
    rw [htail_eq X]
    have hlimL := hlim_sum.sub_const (primeSummatory D f X)
    have hlimR : Tendsto (fun Y : ℝ ↦ (primeCount D Y : ℝ) / Y +
        (c / (1 - ρ)) * (X ^ (ρ - 1) / Real.log X)) atTop
        (𝓝 ((c / (1 - ρ)) * (X ^ (ρ - 1) / Real.log X))) := by
      simpa using hlim_piY.add_const ((c / (1 - ρ)) * (X ^ (ρ - 1) / Real.log X))
    refine le_of_tendsto_of_tendsto hlimL hlimR ?_
    filter_upwards [eventually_ge_atTop X] with Y hXY
    exact primeSummatory_inv_sub_le hρ1 hc0 hX2 hXY fun t ht ↦ hpi_bd t (hX.trans ht)
  rw [Real.norm_of_nonneg htail_nn,
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hX0.le _) hlogX.le)]
  exact htail_bd

end CriticalAndSubcritical

/-! ### Witnesses (under standard Lean axioms) -/

section Witnesses

/-- Under standard Lean axioms Mertens upper bound for `ℤ`:
`∑_{N(P) ≤ x} N(P)⁻¹ ≤ log (log x) + C` eventually. -/
theorem exists_primeSummatory_inv_le_log_log_add_int :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∑ P ∈ primesLE ℤ x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ Real.log (Real.log x) + C :=
  isAxiomA_int.exists_primeSummatory_inv_le_log_log_add_of_one

/-- Under standard Lean axioms Mertens upper bound for the ring of integers `𝓞 K` of any number
  field `K`:
`∑_{N(P) ≤ x} N(P)⁻¹ ≤ log (log x) + C` eventually. -/
theorem exists_primeSummatory_inv_le_log_log_add_ringOfIntegers (K : Type*) [Field K]
    [NumberField K] :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∑ P ∈ primesLE (𝓞 K) x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ Real.log (Real.log x) + C :=
  (isAxiomA_ringOfIntegers K).exists_primeSummatory_inv_le_log_log_add_of_one

/-- Under standard Lean axioms Mertens second theorem for `ℤ`:
`∑_{N(P) ≤ x} N(P)⁻¹ = log (log x) + mertensConstantRho ℤ 1 + O(1 / log x)`. -/
theorem isBigO_primeSummatory_inv_sub_log_log_int :
    (fun x ↦ primeSummatory ℤ (fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹) x -
      Real.log (Real.log x) - mertensConstantRho ℤ 1) =O[atTop] fun x ↦ (Real.log x)⁻¹ := by
  simpa only [Real.rpow_one] using isAxiomA_int.isBigO_primeSummatory_inv_rpow_sub_log_log

/-- Under standard Lean axioms Mertens second theorem for the ring of integers `𝓞 K` of any number
  field `K`:
`∑_{N(P) ≤ x} N(P)⁻¹ = log (log x) + mertensConstantRho (𝓞 K) 1 + O(1 / log x)`. -/
theorem isBigO_primeSummatory_inv_sub_log_log_ringOfIntegers (K : Type*) [Field K]
    [NumberField K] :
    (fun x ↦ primeSummatory (𝓞 K) (fun P ↦ (Ideal.absNorm P.asIdeal : ℝ)⁻¹) x -
      Real.log (Real.log x) - mertensConstantRho (𝓞 K) 1) =O[atTop]
      fun x ↦ (Real.log x)⁻¹ := by
  simpa only [Real.rpow_one] using
    (isAxiomA_ringOfIntegers K).isBigO_primeSummatory_inv_rpow_sub_log_log

end Witnesses

end PaperLib.IsDedekindDomain
