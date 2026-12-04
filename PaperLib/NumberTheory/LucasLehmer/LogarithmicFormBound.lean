/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.LucasLehmer.ArchimedeanCyclotomic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Polynomial.GaussLemma
import PaperLib.NumberTheory.DiophantineApproximation.LaurentInterpolationDet
import PaperLib.NumberTheory.LehmerSequence.RealPrimitiveDivisor

/-!
# Linear Forms in Two Logarithms and Explicit Finite Upper Bounds on Defective Indices

Unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this
module combines Laurent's interpolation-determinant lower bound for linear forms in two logarithms
`n * log γ - k * π * i` with Voutier's unified Lehmer-height lower bound and the single-form
archimedean Euler-totient lower bound on `log |φ_n(α, β)|` to prove an explicit finite upper bound
`defectiveIndexBound = 10 ^ 17` on defective indices for all Lehmer and Lucas pairs:

1. **Explicit Laurent lower bounds on the unit circle** (`laurent_unitCircle_log_bound`,
   `laurent_unitCircle_voutier_bound`, `laurent_lehmer_unitCircle_log_bound`).
2. **Master Euler-totient cancellation and finite upper bound** (`defectiveIndexBound`,
   `totient_le_of_norm_lehmerCyclotomicComplex_le_general`,
   `totient_le_of_no_primitiveDivisor_of_mul_disc_neg`,
   `index_le_twelve_of_no_primitiveDivisor_of_mul_disc_pos`,
   `index_le_defectiveIndexBound_of_no_primitiveDivisor_of_mul_disc_neg`,
   `exists_primitiveDivisor_of_gt_defectiveIndexBound`,
   `exists_isLucasPrimitiveDivisor_of_gt_defectiveIndexBound`).

## References

* M. Laurent, M. Mignotte, and Yu. Nesterenko, *Formes linéaires en deux logarithmes et
  déterminants d'interpolation*, J. Number Theory **55** (1995), 285–321.
  DOI: `10.1006/jnth.1995.1141`.
* P. M. Voutier, *An effective lower bound for the height of algebraic numbers*, Acta Arith.
  **74** (1996), 81–95. DOI: `10.4064/aa-74-1-81-95`.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften **326**, Springer, 2000. DOI: `10.1007/978-3-662-11569-5`.
* Y. Bilu, G. Hanrot, and P. M. Voutier, *Existence of primitive divisors of Lucas and Lehmer
  numbers*, J. Reine Angew. Math. **539** (2001), 75–122, §§3–4.
  DOI: `10.1515/crll.2001.080`.
-/

public section

namespace PaperLib.NumberTheory.LucasLehmer

open PaperLib.NumberField.BakerThueMahler

/-! ### Section 1: Explicit Laurent Lower Bound on the Unit Circle -/

section UnitCircleLaurent

private lemma linearForm_ne_zero_of_not_rootOfUnity {γ : ℂ} (hγ0 : γ ≠ 0)
    (hnot : ∀ m : ℕ, 0 < m → γ ^ m ≠ 1) {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    (n : ℂ) * Complex.log γ - (k : ℂ) * (Real.pi * Complex.I) ≠ 0 := by
  intro h0
  have heq : ((2 * n : ℕ) : ℂ) * Complex.log γ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hmul : (n : ℂ) * Complex.log γ = (k : ℂ) * (Real.pi * Complex.I) := sub_eq_zero.mp h0
    push_cast; linear_combination 2 * hmul
  have hexp := congrArg Complex.exp heq
  rw [Complex.exp_nat_mul, Complex.exp_log hγ0, Complex.exp_int_mul_two_pi_mul_I] at hexp
  exact hnot (2 * n) (by omega) hexp

private lemma norm_complex_log_of_norm_eq_one {γ : ℂ} (hnorm : ‖γ‖ = 1) :
    ‖Complex.log γ‖ = |γ.arg| := by
  have hlog : Complex.log γ = (γ.arg : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hnorm]
  rw [hlog, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

/-- **Explicit Laurent lower bound for `n * log γ - k * π * i` on the unit circle.** For any
algebraic `γ : ℂ` of degree `D` over `ℚ` with `‖γ‖ = 1` that is not a root of unity, and every
`n ≥ 1` and `k : ℤ` with `|k| ≤ n + 1`, the linear form `n * log γ - k * π * i` is nonzero and
satisfies Laurent's two-logarithm lower bound in terms of `absLogHeight₁ γ`. -/
theorem laurent_unitCircle_log_bound {γ : ℂ} (hγ : IsAlgebraic ℚ γ) (hnorm : ‖γ‖ = 1)
    (hnot : ∀ m : ℕ, 0 < m → γ ^ m ≠ 1) {n : ℕ} (hn : 1 ≤ n) {k : ℤ}
    (hk : k.natAbs ≤ n + 1) :
    let D := (minpoly ℚ γ).natDegree;
    (n : ℂ) * Complex.log γ - (k : ℂ) * (Real.pi * Complex.I) ≠ 0 ∧
      -(10 ^ 9 * (D : ℝ) ^ 4 * max (NumberField.absLogHeight₁ γ) (Real.pi / (D : ℝ)) *
        (Real.pi / (D : ℝ)) * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2) ≤
        Real.log ‖(n : ℂ) * Complex.log γ - (k : ℂ) * (Real.pi * Complex.I)‖ := by
  intro D
  have hγ_int : IsIntegral ℚ γ := isAlgebraic_iff_isIntegral.mp hγ
  have hγ_ne : γ ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hΛ_ne := linearForm_ne_zero_of_not_rootOfUnity hγ_ne hnot hn k
  refine ⟨hΛ_ne, ?_⟩
  let K := ↥(IntermediateField.adjoin ℚ ({γ} : Set ℂ))
  have : NumberField K :=
    { to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hγ_int }
  let σ : K →+* ℂ := algebraMap K ℂ
  let α : K := IntermediateField.AdjoinSimple.gen ℚ γ
  have hσα : σ α = γ := IntermediateField.AdjoinSimple.algebraMap_gen ℚ γ
  have hα_ne : α ≠ 0 := fun h0 ↦ hγ_ne (by rw [← hσα, h0, map_zero])
  have hNoRoot : ∀ m : ℤ, m ≠ 0 → α ^ m ≠ 1 := by
    intro m hm hpow
    have hγpow : γ ^ m = 1 := by rw [← hσα, ← map_zpow₀, hpow, map_one]
    have hnat : γ ^ m.natAbs = 1 := by
      rcases Int.natAbs_eq m with hm_eq | hm_eq
      · have : m = (m.natAbs : ℤ) := hm_eq
        rw [this, zpow_natCast] at hγpow; exact hγpow
      · have : m = -(m.natAbs : ℤ) := hm_eq
        rw [this, zpow_neg, zpow_natCast, inv_eq_one] at hγpow; exact hγpow
    exact hnot m.natAbs (Int.natAbs_pos.mpr hm) hnat
  have hΛ_op : (k : ℂ) * (Real.pi * Complex.I) - (n : ℂ) * Complex.log (σ α) ≠ 0 := by
    rw [hσα]; exact fun h ↦ hΛ_ne (by linear_combination -h)
  have hL := laurent_one_log_and_pi_I σ hα_ne hNoRoot (b₁ := (n : ℤ)) (b₂ := k)
    (by exact_mod_cast (by omega : n ≠ 0)) hΛ_op
  rw [hσα, norm_sub_rev] at hL
  push_cast at hL
  have hfin : Module.finrank ℚ K = D := IntermediateField.adjoin.finrank hγ_int
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast minpoly.natDegree_pos hγ_int
  have hpi_gt : (1 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  have hm_neg1 : modifiedLogHeight σ (-1 : K) = Real.pi / (D : ℝ) := by
    rw [modifiedLogHeight_def, hfin, absLogHeight₁_neg, NumberField.absLogHeight₁_one,
      map_neg, map_one, Complex.log_neg_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    have h1 : 1 / (D : ℝ) ≤ Real.pi / (D : ℝ) := div_le_div_of_nonneg_right hpi_gt.le hD_pos.le
    have h0 : (0 : ℝ) ≤ Real.pi / (D : ℝ) := div_nonneg Real.pi_pos.le hD_pos.le
    rw [max_eq_left h1, max_eq_right h0]
  have hm_α : modifiedLogHeight σ α ≤ max (NumberField.absLogHeight₁ γ) (Real.pi / (D : ℝ)) := by
    rw [modifiedLogHeight_def, hfin]
    have hht : NumberField.absLogHeight₁ α = NumberField.absLogHeight₁ γ :=
      (NumberField.absLogHeight₁_map σ α).symm.trans (by rw [hσα])
    have harg : ‖Complex.log (σ α)‖ ≤ Real.pi := by
      rw [hσα, norm_complex_log_of_norm_eq_one hnorm]
      exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg γ).le, Complex.arg_le_pi γ⟩
    have h1 : ‖Complex.log (σ α)‖ / (D : ℝ) ≤ Real.pi / (D : ℝ) :=
      div_le_div_of_nonneg_right harg hD_pos.le
    have h2 : 1 / (D : ℝ) ≤ Real.pi / (D : ℝ) := div_le_div_of_nonneg_right hpi_gt.le hD_pos.le
    rw [hht]
    exact max_le (le_max_left _ _) (max_le (le_trans h1 (le_max_right _ _))
      (le_trans h2 (le_max_right _ _)))
  have hb_pos : 0 < laurentBPrime σ α (-1) (n : ℤ).natAbs k.natAbs := by
    rw [laurentBPrime_def, hfin, hm_neg1]
    have h1 : 0 < ((n : ℤ).natAbs : ℝ) / ((D : ℝ) * (Real.pi / (D : ℝ))) := by
      rw [mul_div_cancel₀ _ hD_pos.ne']
      exact div_pos (by exact_mod_cast (by omega : 0 < (n : ℤ).natAbs)) Real.pi_pos
    have h2 : 0 ≤ (k.natAbs : ℝ) / ((D : ℝ) * modifiedLogHeight σ α) :=
      div_nonneg (Nat.cast_nonneg _) (mul_nonneg hD_pos.le (modifiedLogHeight_nonneg σ α))
    linarith
  have hb_le : laurentBPrime σ α (-1) (n : ℤ).natAbs k.natAbs ≤ 2 * (n : ℝ) + 1 := by
    rw [laurentBPrime_def]
    have hden1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) * modifiedLogHeight σ (-1) := by
      rw [hfin, hm_neg1, mul_div_cancel₀ _ hD_pos.ne']
      exact hpi_gt.le
    have hden2 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) * modifiedLogHeight σ α :=
      one_le_finrank_mul_modifiedLogHeight σ α
    have ht1 : ((n : ℤ).natAbs : ℝ) / ((Module.finrank ℚ K : ℝ) * modifiedLogHeight σ (-1)) ≤
        (n : ℝ) := by
      simpa using div_le_self (Nat.cast_nonneg n) hden1
    have ht2 : (k.natAbs : ℝ) / ((Module.finrank ℚ K : ℝ) * modifiedLogHeight σ α) ≤
        (n : ℝ) + 1 := by
      calc (k.natAbs : ℝ) / ((Module.finrank ℚ K : ℝ) * modifiedLogHeight σ α)
          ≤ (k.natAbs : ℝ) := div_le_self (Nat.cast_nonneg _) hden2
        _ ≤ (n : ℝ) + 1 := by exact_mod_cast hk
    linarith
  have hlog_le : (max (Real.log (laurentBPrime σ α (-1) (n : ℤ).natAbs k.natAbs))
      laurentLogFloor) ^ 2 ≤ (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 := by
    have hmax_le : max (Real.log (laurentBPrime σ α (-1) (n : ℤ).natAbs k.natAbs)) laurentLogFloor ≤
        max (Real.log (2 * (n : ℝ) + 1)) 20 := by
      rw [laurentLogFloor_def]
      exact max_le_max (Real.log_le_log hb_pos hb_le) le_rfl
    have h0 : 0 ≤
        max (Real.log (laurentBPrime σ α (-1) (n : ℤ).natAbs k.natAbs)) laurentLogFloor := by
      rw [laurentLogFloor_def]; exact le_trans (by norm_num) (le_max_right _ _)
    nlinarith [hmax_le, h0]
  have hconst_le : laurentConst (Module.finrank ℚ K) * modifiedLogHeight σ α *
      modifiedLogHeight σ (-1) *
      (max (Real.log (laurentBPrime σ α (-1) (n : ℤ).natAbs k.natAbs)) laurentLogFloor) ^ 2 ≤
      10 ^ 9 * (D : ℝ) ^ 4 * max (NumberField.absLogHeight₁ γ) (Real.pi / (D : ℝ)) *
        (Real.pi / (D : ℝ)) * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 := by
    rw [laurentConst_def, hfin, hm_neg1]
    have h_m_nonneg : 0 ≤ modifiedLogHeight σ α := modifiedLogHeight_nonneg σ α
    have h_piD_nonneg : 0 ≤ Real.pi / (D : ℝ) := div_nonneg Real.pi_pos.le hD_pos.le
    have h_c_nonneg : 0 ≤ 10 ^ 9 * (D : ℝ) ^ 4 := by positivity
    have h_prod1 : 10 ^ 9 * (D : ℝ) ^ 4 * modifiedLogHeight σ α * (Real.pi / (D : ℝ)) ≤
        10 ^ 9 * (D : ℝ) ^ 4 * max (NumberField.absLogHeight₁ γ) (Real.pi / (D : ℝ)) *
          (Real.pi / (D : ℝ)) := by
      gcongr
    have h_sq_nonneg :
        0 ≤ (max (Real.log (laurentBPrime σ α (-1) (n : ℤ).natAbs k.natAbs)) laurentLogFloor) ^ 2 :=
      sq_nonneg _
    exact mul_le_mul h_prod1 hlog_le h_sq_nonneg (by positivity)
  linarith

/-- **Explicit Laurent-Voutier lower bound on the unit circle.** Combines
`laurent_unitCircle_log_bound` with `lehmerHeightLowerBound_le_absLogHeight` to factor out
`absLogHeight₁ γ`. -/
theorem laurent_unitCircle_voutier_bound {γ : ℂ} (hγ : IsAlgebraic ℚ γ) (hnorm : ‖γ‖ = 1)
    (hnot : ∀ m : ℕ, 0 < m → γ ^ m ≠ 1) {n : ℕ} (hn : 1 ≤ n) {k : ℤ}
    (hk : k.natAbs ≤ n + 1) :
    let D := (minpoly ℚ γ).natDegree;
    -(10 ^ 9 * (D : ℝ) ^ 4 * max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) *
      (Real.pi / (D : ℝ)) * NumberField.absLogHeight₁ γ *
      (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2) ≤
      Real.log ‖(n : ℂ) * Complex.log γ - (k : ℂ) * (Real.pi * Complex.I)‖ := by
  intro D
  have hγ_int : IsIntegral ℚ γ := isAlgebraic_iff_isIntegral.mp hγ
  have hγ_ne : γ ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hD_pos : 1 ≤ D := minpoly.natDegree_pos hγ_int
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hh_pos : 0 < lehmerHeightLowerBound D := lehmerHeightLowerBound_pos hD_pos
  have hh_le : lehmerHeightLowerBound D ≤ NumberField.absLogHeight₁ γ :=
    lehmerHeightLowerBound_le_absLogHeight hγ hγ_ne hnot
  have hmax_le : max (NumberField.absLogHeight₁ γ) (Real.pi / (D : ℝ)) ≤
      max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) * NumberField.absLogHeight₁ γ := by
    refine max_le ?_ ?_
    · exact le_mul_of_one_le_left (le_trans hh_pos.le hh_le) (le_max_left _ _)
    · calc Real.pi / (D : ℝ)
          = (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) * lehmerHeightLowerBound D := by
            field_simp [hD_pos_r.ne', hh_pos.ne']
        _ ≤ max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) * NumberField.absLogHeight₁ γ :=
            mul_le_mul (le_max_right _ _) hh_le hh_pos.le (by positivity)
  have hbase := (laurent_unitCircle_log_bound hγ hnorm hnot hn hk).2
  have hpiD_nonneg : 0 ≤ Real.pi / (D : ℝ) := div_nonneg Real.pi_pos.le hD_pos_r.le
  have hsq_nonneg : 0 ≤ (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 := sq_nonneg _
  have hmul : 10 ^ 9 * (D : ℝ) ^ 4 * max (NumberField.absLogHeight₁ γ) (Real.pi / (D : ℝ)) *
      (Real.pi / (D : ℝ)) * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 ≤
      10 ^ 9 * (D : ℝ) ^ 4 * max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) *
        (Real.pi / (D : ℝ)) * NumberField.absLogHeight₁ γ *
        (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 := by
    have h1 : 10 ^ 9 * (D : ℝ) ^ 4 * max (NumberField.absLogHeight₁ γ) (Real.pi / (D : ℝ)) ≤
        10 ^ 9 * (D : ℝ) ^ 4 *
          (max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) *
            NumberField.absLogHeight₁ γ) := by
      gcongr
    have h2 : 10 ^ 9 * (D : ℝ) ^ 4 * max (NumberField.absLogHeight₁ γ) (Real.pi / (D : ℝ)) *
          (Real.pi / (D : ℝ)) ≤
        10 ^ 9 * (D : ℝ) ^ 4 * max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) *
          (Real.pi / (D : ℝ)) * NumberField.absLogHeight₁ γ := by
      calc 10 ^ 9 * (D : ℝ) ^ 4 * max (NumberField.absLogHeight₁ γ) (Real.pi / (D : ℝ)) *
            (Real.pi / (D : ℝ))
          ≤ 10 ^ 9 * (D : ℝ) ^ 4 *
              (max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) *
                NumberField.absLogHeight₁ γ) * (Real.pi / (D : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 hpiD_nonneg
        _ = 10 ^ 9 * (D : ℝ) ^ 4 * max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) *
              (Real.pi / (D : ℝ)) * NumberField.absLogHeight₁ γ := by ring
    exact mul_le_mul_of_nonneg_right h2 hsq_nonneg
  linarith

/-- **Specialization of Laurent's lower bound to complex Lehmer pairs** (`c₁ * (c₁ - 4 * c₂) < 0`).
Here `D = 2`, `h(ζ / η) = log ‖ζ‖ ≥ (1 / 2) log 2`, and `10 ^ 9 * 16 * π ^ 2 / (2 log 2) <
1.2 * 10 ^ 11`. -/
theorem laurent_lehmer_unitCircle_log_bound {ζ η : ℂ} {c₁ c₂ : ℤ} [hP : IsLehmerPair ζ η c₁ c₂]
    (hneg : c₁ * (c₁ - 4 * c₂) < 0) {n : ℕ} (hn : 1 ≤ n) {k : ℤ} (hk : k.natAbs ≤ n + 1) :
    -(1.2 * 10 ^ 11 * Real.log ‖ζ‖ * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2) ≤
      Real.log ‖(n : ℂ) * Complex.log (ζ / η) - (k : ℂ) * (Real.pi * Complex.I)‖ := by
  have halg : IsAlgebraic ℚ (ζ / η) := isAlgebraic_zeta_div_eta c₁ c₂
  have hζ_pos : 0 < ‖ζ‖ :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr two_pos) (sqrt_two_le_norm_zeta_of_mul_disc_neg η hneg)
  have hnorm_eq : ‖η‖ = ‖ζ‖ := (norm_eta_eq_norm_zeta_of_mul_disc_neg (ζ := ζ) (η := η) hneg).1
  have hnorm_γ : ‖ζ / η‖ = 1 := by rw [norm_div, hnorm_eq, div_self hζ_pos.ne']
  have hD : (minpoly ℚ (ζ / η)).natDegree = 2 := natDegree_minpoly_zeta_div_eta_eq_two hneg
  have hht : NumberField.absLogHeight₁ (ζ / η) = Real.log ‖ζ‖ := absLogHeight_zeta_div_eta_eq hneg
  have hlb : Real.log 2 / 2 ≤ Real.log ‖ζ‖ := half_log_two_le_log_norm_zeta_of_mul_disc_neg η hneg
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogζ_pos : 0 < Real.log ‖ζ‖ := lt_of_lt_of_le (by positivity) hlb
  have hpi_ge_log2 : Real.log 2 ≤ Real.pi := by
    linarith [Real.log_two_lt_d9, Real.pi_gt_three]
  have hmax : max (Real.log ‖ζ‖) (Real.pi / 2) ≤ (Real.pi / Real.log 2) * Real.log ‖ζ‖ := by
    refine max_le ?_ ?_
    · exact le_mul_of_one_le_left hlogζ_pos.le ((one_le_div hlog2_pos).mpr hpi_ge_log2)
    · calc Real.pi / 2
          = (Real.pi / Real.log 2) * (Real.log 2 / 2) := by field_simp [hlog2_pos.ne']
        _ ≤ (Real.pi / Real.log 2) * Real.log ‖ζ‖ :=
            mul_le_mul_of_nonneg_left hlb (div_nonneg Real.pi_pos.le hlog2_pos.le)
  have hnum : 10 ^ 9 * (2 : ℝ) ^ 4 * (Real.pi / Real.log 2) * (Real.pi / 2) ≤ 1.2 * 10 ^ 11 := by
    have h1 : (Real.pi : ℝ) ^ 2 ≤ (3.15 : ℝ) ^ 2 := by
      have hpi0 := Real.pi_pos.le
      have hpi_lt := Real.pi_lt_d2.le
      nlinarith
    have h2 : 8 * (10 : ℝ) ^ 9 * Real.pi ^ 2 ≤ 8 * (10 : ℝ) ^ 9 * (3.15 : ℝ) ^ 2 := by
      gcongr
    have h3 : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
    calc 10 ^ 9 * (2 : ℝ) ^ 4 * (Real.pi / Real.log 2) * (Real.pi / 2)
        = (8 * 10 ^ 9 * Real.pi ^ 2) / Real.log 2 := by ring
      _ ≤ (8 * 10 ^ 9 * (3.15 : ℝ) ^ 2) / 0.6931471803 :=
          div_le_div₀ (by positivity) h2 (by norm_num) h3
      _ ≤ 1.2 * 10 ^ 11 := by norm_num
  have hbase :=
    (laurent_unitCircle_log_bound halg hnorm_γ (fun _ hm ↦ hP.div_pow_ne_one hm) hn hk).2
  rw [hD, hht] at hbase
  have hsq_nonneg : 0 ≤ (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 := sq_nonneg _
  have hcoeff : 10 ^ 9 * ((2 : ℕ) : ℝ) ^ 4 * max (Real.log ‖ζ‖) (Real.pi / ((2 : ℕ) : ℝ)) *
      (Real.pi / ((2 : ℕ) : ℝ)) * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 ≤
      1.2 * 10 ^ 11 * Real.log ‖ζ‖ * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 := by
    rw [Nat.cast_ofNat]
    have hA : 10 ^ 9 * (2 : ℝ) ^ 4 * max (Real.log ‖ζ‖) (Real.pi / 2) * (Real.pi / 2) ≤
        10 ^ 9 * (2 : ℝ) ^ 4 * ((Real.pi / Real.log 2) * Real.log ‖ζ‖) * (Real.pi / 2) := by
      gcongr
    have hB : 10 ^ 9 * (2 : ℝ) ^ 4 * ((Real.pi / Real.log 2) * Real.log ‖ζ‖) * (Real.pi / 2) ≤
        1.2 * 10 ^ 11 * Real.log ‖ζ‖ := by
      calc 10 ^ 9 * (2 : ℝ) ^ 4 * ((Real.pi / Real.log 2) * Real.log ‖ζ‖) * (Real.pi / 2)
          = (10 ^ 9 * (2 : ℝ) ^ 4 * (Real.pi / Real.log 2) * (Real.pi / 2)) * Real.log ‖ζ‖ := by
            ring
        _ ≤ 1.2 * 10 ^ 11 * Real.log ‖ζ‖ :=
            mul_le_mul_of_nonneg_right hnum hlogζ_pos.le
    exact mul_le_mul_of_nonneg_right (le_trans hA hB) hsq_nonneg
  linarith

end UnitCircleLaurent

/-! ### Section 2: Master Totient Cancellation and Finite Upper Bound on Defective Indices -/

section DefectiveIndexBound

/-- Explicit finite upper bound `10 ^ 17` on defective indices for all Lehmer and Lucas pairs. -/
@[expose] def defectiveIndexBound : ℕ := 10 ^ 17

/-- Definitional unfolding of `defectiveIndexBound`. -/
theorem defectiveIndexBound_def : defectiveIndexBound = 10 ^ 17 := rfl

/-- **General algebraic unit-circle Euler-totient bound.** Under `‖α‖ = ‖β‖ > 1` with
`γ := α / β` algebraic and non-torsion and `h(γ) ≤ log ‖α‖`, the inequality `‖φ_n(α, β)‖ ≤ n`
forces an explicit upper bound on `φ(n)`. -/
theorem totient_le_of_norm_lehmerCyclotomicComplex_le_general {α β : ℂ} (hα : 1 < ‖α‖)
    (hβα : ‖β‖ = ‖α‖) (halg : IsAlgebraic ℚ (α / β))
    (hnt : ∀ m : ℕ, 0 < m → (α / β) ^ m ≠ 1)
    (hheight : NumberField.absLogHeight₁ (α / β) ≤ Real.log ‖α‖) {n : ℕ} (hn : 2 ≤ n)
    (hphi : ‖lehmerCyclotomicComplex α β n‖ ≤ (n : ℝ)) :
    (n.totient : ℝ) ≤
      (Real.log (n : ℝ) + (2 : ℝ) ^ (n.primeFactors.card - 1) *
          (Real.log (n : ℝ) + Real.log 2)) /
        lehmerHeightLowerBound (minpoly ℚ (α / β)).natDegree +
      10 ^ 9 * ((minpoly ℚ (α / β)).natDegree : ℝ) ^ 4 *
        max 1 (Real.pi / (((minpoly ℚ (α / β)).natDegree : ℝ) *
          lehmerHeightLowerBound (minpoly ℚ (α / β)).natDegree)) *
        (Real.pi / ((minpoly ℚ (α / β)).natDegree : ℝ)) *
        (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 := by
  set D := (minpoly ℚ (α / β)).natDegree
  have hα_pos : 0 < ‖α‖ := lt_trans zero_lt_one hα
  have hlogα_pos : 0 < Real.log ‖α‖ := Real.log_pos hα
  have hγ_int : IsIntegral ℚ (α / β) := isAlgebraic_iff_isIntegral.mp halg
  have hD_pos : 1 ≤ D := minpoly.natDegree_pos hγ_int
  have hh_pos : 0 < lehmerHeightLowerBound D := lehmerHeightLowerBound_pos hD_pos
  have hnorm_γ : ‖α / β‖ = 1 := by rw [norm_div, hβα, div_self hα_pos.ne']
  have hγ_ne : α / β ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm_γ; norm_num at hnorm_γ
  have hh_le_ht : lehmerHeightLowerBound D ≤ NumberField.absLogHeight₁ (α / β) :=
    lehmerHeightLowerBound_le_absLogHeight halg hγ_ne hnt
  have hh_le_log : lehmerHeightLowerBound D ≤ Real.log ‖α‖ := le_trans hh_le_ht hheight
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog2_nonneg : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hnum_nonneg : 0 ≤ Real.log (n : ℝ) +
      (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2) := by positivity
  have hC_nonneg : 0 ≤ 10 ^ 9 * (D : ℝ) ^ 4 *
      max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) * (Real.pi / (D : ℝ)) *
      (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 := by positivity
  by_cases hpos : Real.log (n : ℝ) +
      (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2) <
      (n.totient : ℝ) * Real.log ‖α‖
  · obtain ⟨k, hk_abs, hk_pos, hk_le⟩ :=
      exists_linearForm_le_of_norm_lehmerCyclotomicComplex_le hα_pos hβα
        (fun _ hd ↦ hnt _ hd) hn hphi hpos
    have hlog_ub : Real.log ‖(n : ℂ) * Complex.log (α / β) - (k : ℂ) * (Real.pi * Complex.I)‖ ≤
        -((n.totient : ℝ) * Real.log ‖α‖ - Real.log (n : ℝ) -
          (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2)) := by
      have := Real.log_le_log hk_pos hk_le
      rwa [Real.log_exp] at this
    have hlog_lb := laurent_unitCircle_voutier_bound halg hnorm_γ hnt (by omega) hk_abs
    have hmul_log : (n.totient : ℝ) * Real.log ‖α‖ ≤
        Real.log (n : ℝ) + (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2) +
          10 ^ 9 * (D : ℝ) ^ 4 * max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) *
            (Real.pi / (D : ℝ)) * NumberField.absLogHeight₁ (α / β) *
            (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 := by linarith
    have hmul_ht : 10 ^ 9 * (D : ℝ) ^ 4 * max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) *
        (Real.pi / (D : ℝ)) * NumberField.absLogHeight₁ (α / β) *
        (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 ≤
        10 ^ 9 * (D : ℝ) ^ 4 * max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) *
          (Real.pi / (D : ℝ)) * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 * Real.log ‖α‖ := by
      calc 10 ^ 9 * (D : ℝ) ^ 4 * max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) *
            (Real.pi / (D : ℝ)) * NumberField.absLogHeight₁ (α / β) *
            (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2
          = (10 ^ 9 * (D : ℝ) ^ 4 * max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) *
              (Real.pi / (D : ℝ)) * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2) *
              NumberField.absLogHeight₁ (α / β) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hheight hC_nonneg
    have hdiv1 : (n.totient : ℝ) ≤
        (Real.log (n : ℝ) + (2 : ℝ) ^ (n.primeFactors.card - 1) *
            (Real.log (n : ℝ) + Real.log 2)) / Real.log ‖α‖ +
          10 ^ 9 * (D : ℝ) ^ 4 * max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) *
            (Real.pi / (D : ℝ)) * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 := by
      rw [← mul_le_mul_iff_left₀ hlogα_pos]
      calc (n.totient : ℝ) * Real.log ‖α‖
          ≤ Real.log (n : ℝ) +
              (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2) +
              10 ^ 9 * (D : ℝ) ^ 4 * max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) *
                (Real.pi / (D : ℝ)) * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 * Real.log ‖α‖ :=
            by linarith
        _ = ((Real.log (n : ℝ) + (2 : ℝ) ^ (n.primeFactors.card - 1) *
                (Real.log (n : ℝ) + Real.log 2)) / Real.log ‖α‖ +
              10 ^ 9 * (D : ℝ) ^ 4 * max 1 (Real.pi / ((D : ℝ) * lehmerHeightLowerBound D)) *
                (Real.pi / (D : ℝ)) * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2) *
              Real.log ‖α‖ := by field_simp [hlogα_pos.ne']
    have hdiv2 : (Real.log (n : ℝ) + (2 : ℝ) ^ (n.primeFactors.card - 1) *
          (Real.log (n : ℝ) + Real.log 2)) / Real.log ‖α‖ ≤
        (Real.log (n : ℝ) + (2 : ℝ) ^ (n.primeFactors.card - 1) *
          (Real.log (n : ℝ) + Real.log 2)) / lehmerHeightLowerBound D :=
      div_le_div_of_nonneg_left hnum_nonneg hh_pos hh_le_log
    linarith
  · push Not at hpos
    have hle1 : (n.totient : ℝ) * lehmerHeightLowerBound D ≤ (n.totient : ℝ) * Real.log ‖α‖ :=
      mul_le_mul_of_nonneg_left hh_le_log (Nat.cast_nonneg _)
    have hle2 : (n.totient : ℝ) ≤
        (Real.log (n : ℝ) + (2 : ℝ) ^ (n.primeFactors.card - 1) *
          (Real.log (n : ℝ) + Real.log 2)) / lehmerHeightLowerBound D :=
      (le_div_iff₀ hh_pos).mpr (le_trans hle1 hpos)
    linarith

/-- **Complex-Lehmer Euler-totient bound from no primitive prime divisor.** When
`c₁ * (c₁ - 4 * c₂) < 0` and `u_n(c₁, c₂)` (`n ≥ 5`, `n ≠ 6`) has no primitive prime divisor,
`φ(n) ≤ 3 log n + 3 * 2^(ω(n) - 1) (log n + log 2) + 1.2 * 10^11 (max (log (2n + 1)) 20)^2`. -/
theorem totient_le_of_no_primitiveDivisor_of_mul_disc_neg {ζ η : ℂ} {c₁ c₂ : ℤ}
    [hP : IsLehmerPair ζ η c₁ c₂] (hneg : c₁ * (c₁ - 4 * c₂) < 0) {n : ℕ} (hn5 : 5 ≤ n)
    (hn6 : n ≠ 6)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧
      ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j) :
    (n.totient : ℝ) ≤
      3 * Real.log (n : ℝ) +
        3 * (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2) +
        1.2 * 10 ^ 11 * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 := by
  have hlb : Real.log 2 / 2 ≤ Real.log ‖ζ‖ :=
    @half_log_two_le_log_norm_zeta_of_mul_disc_neg ζ η c₁ c₂ hP hneg
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogζ_pos : 0 < Real.log ‖ζ‖ := lt_of_lt_of_le (by positivity) hlb
  have hinv_le : (1 : ℝ) / Real.log ‖ζ‖ ≤ 3 := by
    have hlog2_ge : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h_third_le : (1 : ℝ) / 3 ≤ Real.log ‖ζ‖ := by linarith
    calc (1 : ℝ) / Real.log ‖ζ‖ ≤ 1 / ((1 : ℝ) / 3) :=
          one_div_le_one_div_of_le (by norm_num) h_third_le
      _ = 3 := by norm_num
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog2_nonneg : 0 ≤ Real.log 2 := hlog2_pos.le
  have hnum_nonneg : 0 ≤ Real.log (n : ℝ) +
      (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2) := by positivity
  have h_inv_mul : (Real.log (n : ℝ) +
      (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2)) / Real.log ‖ζ‖ ≤
      3 * Real.log (n : ℝ) +
        3 * (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2) := by
    calc (Real.log (n : ℝ) +
          (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2)) / Real.log ‖ζ‖
        = (Real.log (n : ℝ) +
            (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2)) *
            (1 / Real.log ‖ζ‖) := by ring
      _ ≤ (Real.log (n : ℝ) +
            (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2)) * 3 :=
          mul_le_mul_of_nonneg_left hinv_le hnum_nonneg
      _ = 3 * Real.log (n : ℝ) +
            3 * (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2) := by ring
  by_cases hpos : Real.log (n : ℝ) +
      (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2) <
      (n.totient : ℝ) * Real.log ‖ζ‖
  · obtain ⟨k, hk_abs, hk_pos, hk_le⟩ :=
      @exists_linearForm_le_of_no_primitiveDivisor ζ η c₁ c₂ hP hneg n hn5 hn6 hno hpos
    have hlog_ub : Real.log ‖(n : ℂ) * Complex.log (ζ / η) - (k : ℂ) * (Real.pi * Complex.I)‖ ≤
        -((n.totient : ℝ) * Real.log ‖ζ‖ - Real.log (n : ℝ) -
          (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2)) := by
      have := Real.log_le_log hk_pos hk_le
      rwa [Real.log_exp] at this
    have hlog_lb := @laurent_lehmer_unitCircle_log_bound ζ η c₁ c₂ hP hneg n (by omega) k hk_abs
    have hdiv : (n.totient : ℝ) ≤
        (Real.log (n : ℝ) +
          (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2)) / Real.log ‖ζ‖ +
          1.2 * 10 ^ 11 * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 := by
      rw [← mul_le_mul_iff_left₀ hlogζ_pos]
      calc (n.totient : ℝ) * Real.log ‖ζ‖
          ≤ Real.log (n : ℝ) +
              (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2) +
              1.2 * 10 ^ 11 * Real.log ‖ζ‖ * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 := by
            linarith
        _ = ((Real.log (n : ℝ) +
                (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2)) /
                Real.log ‖ζ‖ +
              1.2 * 10 ^ 11 * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2) * Real.log ‖ζ‖ := by
            field_simp [hlogζ_pos.ne']
    linarith
  · push Not at hpos
    have hdiv : (n.totient : ℝ) ≤
        (Real.log (n : ℝ) +
          (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2)) / Real.log ‖ζ‖ :=
      (le_div_iff₀ hlogζ_pos).mpr hpos
    have htail_nonneg : 0 ≤ 1.2 * 10 ^ 11 * (max (Real.log (2 * (n : ℝ) + 1)) 20) ^ 2 := by
      positivity
    linarith

/-- **Real Lehmer regime (`c₁ * (c₁ - 4 * c₂) > 0`).** Whenever `u_n(c₁, c₂)` admits no primitive
prime divisor, `n ≤ 12`. -/
theorem index_le_twelve_of_no_primitiveDivisor_of_mul_disc_pos {ζ η : ℂ} {c₁ c₂ : ℤ}
    [hP : IsLehmerPair ζ η c₁ c₂] (hpos : 0 < c₁ * (c₁ - 4 * c₂)) {n : ℕ}
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧
      ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j) :
    n ≤ 12 := by
  by_contra! hn12
  have hn13 : 13 ≤ n := hn12
  rcases lt_trichotomy c₁ 0 with hc₁_neg | hc₁_zero | hc₁_pos
  · have hdisc_neg : c₁ - 4 * c₂ < 0 := by nlinarith
    have : IsLehmerPair (Complex.I * ζ) (Complex.I * η) (-c₁) (-c₂) := isLehmerPair_I_mul
    have hlt := IsLehmerPair.maxPrimeFac_lt_natAbs_lehmerCyclotomicInt_of_real
      (ζ := Complex.I * ζ) (η := Complex.I * η) (c₁ := -c₁) (c₂ := -c₂)
      (by omega) (by omega) hn13
    rw [natAbs_lehmerCyclotomicInt_neg_neg ζ η n] at hlt
    exact hno (exists_primitiveDivisor_of_lt_maxPrimeFac_natAbs ζ η (by omega) (by omega)
      (by omega) hlt)
  · rw [hc₁_zero, zero_mul] at hpos; exact lt_irrefl 0 hpos
  · have hdisc_pos : 0 < c₁ - 4 * c₂ := by nlinarith
    have hlt := IsLehmerPair.maxPrimeFac_lt_natAbs_lehmerCyclotomicInt_of_real
      (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂) hc₁_pos hdisc_pos hn13
    exact hno (exists_primitiveDivisor_of_lt_maxPrimeFac_natAbs ζ η (by omega) (by omega)
      (by omega) hlt)

/-- **Complex Lehmer regime (`c₁ * (c₁ - 4 * c₂) < 0`).** Whenever `n ≥ 5`, `n ≠ 6`, and
`u_n(c₁, c₂)` admits no primitive prime divisor, `n ≤ defectiveIndexBound = 10 ^ 17`. -/
theorem index_le_defectiveIndexBound_of_no_primitiveDivisor_of_mul_disc_neg
    {ζ η : ℂ} {c₁ c₂ : ℤ} [hP : IsLehmerPair ζ η c₁ c₂] (hneg : c₁ * (c₁ - 4 * c₂) < 0)
    {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧
      ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j) :
    n ≤ defectiveIndexBound := by
  by_contra! hgt
  rw [defectiveIndexBound_def] at hgt
  set u : ℝ := Real.log (2 * (n : ℝ) + 1)
  have h2n1_gt : (2 : ℝ) * 10 ^ 17 + 1 < 2 * (n : ℝ) + 1 := by
    have : (10 ^ 17 : ℝ) < (n : ℝ) := by exact_mod_cast hgt
    linarith
  have hexp39_lt : Real.exp 39 < 2 * (n : ℝ) + 1 := by
    have h1 : Real.exp 39 = (Real.exp 1) ^ 39 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : (Real.exp 1) ^ 39 < (2.7182818286 : ℝ) ^ 39 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide)
    have h3 : (2.7182818286 : ℝ) ^ 39 < 2 * (10 : ℝ) ^ 17 + 1 := by norm_num
    linarith
  have hu_gt39 : 39 < u := by
    rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
    exact hexp39_lt
  have hmax_u : max u 20 = u := max_eq_left (by linarith)
  have htot_ub :=
    @totient_le_of_no_primitiveDivisor_of_mul_disc_neg ζ η c₁ c₂ hP hneg n hn5 hn6 hno
  rw [show Real.log (2 * (n : ℝ) + 1) = u from rfl, hmax_u] at htot_ub
  have hlogn_le : Real.log (n : ℝ) ≤ u :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog2n_le : Real.log (n : ℝ) + Real.log 2 ≤ u := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hpow2_le : (2 : ℝ) ^ (n.primeFactors.card - 1) ≤ Real.sqrt (n : ℝ) := by
    have hpf := two_pow_card_primeFactors_le_two_mul_sqrt (n := n) (by omega)
    have hcard_pos : 1 ≤ n.primeFactors.card :=
      Finset.Nonempty.card_pos (Nat.nonempty_primeFactors.mpr (by omega))
    have hpow_eq : (2 : ℝ) ^ n.primeFactors.card = 2 * (2 : ℝ) ^ (n.primeFactors.card - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hcard_pos]
    linarith
  have htot_lb : (n : ℝ) / (2 * u + 1) ≤ (n.totient : ℝ) := by
    have hlog2_half : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hden_le : Real.log (n : ℝ) / Real.log 2 + 1 ≤ 2 * u + 1 := by
      have h1 : Real.log (n : ℝ) / Real.log 2 ≤ Real.log (n : ℝ) / 0.5 :=
        div_le_div_of_nonneg_left hlogn_nonneg (by norm_num) hlog2_half.le
      have h2 : Real.log (n : ℝ) / 0.5 = 2 * Real.log (n : ℝ) := by ring
      linarith
    have hden_pos : 0 < Real.log (n : ℝ) / Real.log 2 + 1 := by
      have : 0 ≤ Real.log (n : ℝ) / Real.log 2 := div_nonneg hlogn_nonneg (by linarith)
      linarith
    exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hden_pos hden_le)
      (div_log_le_totient (by omega))
  have hn_le_rhs : (n : ℝ) ≤ (2 * u + 1) *
      (3 * u + 3 * Real.sqrt (n : ℝ) * u + 1.2 * 10 ^ 11 * u ^ 2) := by
    have h2u1_pos : 0 < 2 * u + 1 := by linarith
    have hchain : (n.totient : ℝ) ≤
        3 * u + 3 * Real.sqrt (n : ℝ) * u + 1.2 * 10 ^ 11 * u ^ 2 := by
      have h1 : 3 * Real.log (n : ℝ) ≤ 3 * u := by linarith
      have h2 : 3 * (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2) ≤
          3 * Real.sqrt (n : ℝ) * u := by
        have hp_nonneg : 0 ≤ (2 : ℝ) ^ (n.primeFactors.card - 1) := by positivity
        have hs_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
        have hsum_nonneg : 0 ≤ Real.log (n : ℝ) + Real.log 2 := by
          have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
          have : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
          linarith
        calc 3 * (2 : ℝ) ^ (n.primeFactors.card - 1) * (Real.log (n : ℝ) + Real.log 2)
            ≤ 3 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ) + Real.log 2) := by
              nlinarith
          _ ≤ 3 * Real.sqrt (n : ℝ) * u := by
              exact mul_le_mul_of_nonneg_left hlog2n_le (by positivity)
      linarith
    rw [mul_comm]
    exact (div_le_iff₀ h2u1_pos).mp (le_trans htot_lb hchain)
  set v : ℝ := u - 39
  have hv_pos : 0 < v := by dsimp [v]; linarith
  have hu_eq : u = 39 + v := by dsimp [v]; ring
  have hexp39_ge : (8.65 : ℝ) * 10 ^ 16 ≤ Real.exp 39 := by
    have h1 : (2.7182818283 : ℝ) ^ 39 ≤ (Real.exp 1) ^ 39 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 39
    have h2 : (Real.exp 1) ^ 39 = Real.exp 39 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (8.65 : ℝ) * 10 ^ 16 ≤ (2.7182818283 : ℝ) ^ 39 := by norm_num
    linarith
  have hexp_u_ge : (8.65 : ℝ) * 10 ^ 16 *
      (1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24) ≤ 2 * (n : ℝ) + 1 := by
    have hsum : 1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 ≤ Real.exp v := by
      have hs := Real.sum_le_exp_of_nonneg hv_pos.le 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have hexp_eq : 2 * (n : ℝ) + 1 = Real.exp 39 * Real.exp v := by
      rw [← Real.exp_add, show 39 + v = u from hu_eq.symm, Real.exp_log (by positivity)]
    rw [hexp_eq]
    exact mul_le_mul hexp39_ge hsum (by positivity) (by positivity)
  have hn_ge : (4.32 : ℝ) * 10 ^ 16 *
      (1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24) ≤ (n : ℝ) := by
    linarith
  have hsqrt_term : (2 * u + 1) * (3 * Real.sqrt (n : ℝ) * u) ≤ (n : ℝ) / 4 := by
    set A : ℝ := 3 * u * (2 * u + 1)
    have hA_nonneg : 0 ≤ A := by positivity
    have h16A2 : 16 * A ^ 2 ≤ (n : ℝ) := by
      have hpoly : 16 * (3 * (39 + v) * (2 * (39 + v) + 1)) ^ 2 ≤
          4.32 * 10 ^ 16 * (1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24) := by
        nlinarith [hv_pos, sq_nonneg v, sq_nonneg (v ^ 2)]
      dsimp [A]; rw [hu_eq]
      exact le_trans hpoly hn_ge
    have hA_le : 4 * A ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * A)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hgoal_eq : (2 * u + 1) * (3 * Real.sqrt (n : ℝ) * u) = A * Real.sqrt (n : ℝ) := by
      dsimp [A]; ring
    rw [hgoal_eq]
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hpoly_term : (2 * u + 1) * (3 * u + 1.2 * 10 ^ 11 * u ^ 2) < 3 * (n : ℝ) / 4 := by
    have hpoly : (2 * (39 + v) + 1) * (3 * (39 + v) + 1.2 * 10 ^ 11 * (39 + v) ^ 2) <
        3 / 4 * (4.32 * 10 ^ 16 * (1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24)) := by
      have hv0 : 0 ≤ v := hv_pos.le
      have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
      have hv3 : 0 ≤ v ^ 3 := by positivity
      have hv4 : 0 ≤ v ^ 4 := by positivity
      nlinarith
    rw [hu_eq]
    linarith
  linarith

/-- **Unconditional existence of primitive prime divisors beyond `10 ^ 17` for all Lehmer pairs.**
For every `[IsLehmerPair ζ η c₁ c₂]` and every `n > defectiveIndexBound`, `u_n(c₁, c₂)` admits a
primitive prime divisor. -/
theorem exists_primitiveDivisor_of_gt_defectiveIndexBound {ζ η : ℂ} {c₁ c₂ : ℤ}
    [hP : IsLehmerPair ζ η c₁ c₂] {n : ℕ} (hn : defectiveIndexBound < n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ n ∧ ¬ (p : ℤ) ∣ c₁ * (c₁ - 4 * c₂) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ (p : ℤ) ∣ lehmerSeqInt c₁ c₂ j := by
  by_contra hno
  have hmul_ne : c₁ * (c₁ - 4 * c₂) ≠ 0 :=
    mul_ne_zero hP.c1_ne_zero (@IsLehmerPair.disc_ne_zero ζ η c₁ c₂ hP)
  have hbound : n ≤ defectiveIndexBound := by
    rcases lt_trichotomy (c₁ * (c₁ - 4 * c₂)) 0 with hneg | hzero | hpos
    · exact @index_le_defectiveIndexBound_of_no_primitiveDivisor_of_mul_disc_neg ζ η c₁ c₂ hP
        hneg n (by rw [defectiveIndexBound_def] at hn; omega)
        (by rw [defectiveIndexBound_def] at hn; omega) hno
    · exact absurd hzero hmul_ne
    · have h12 := @index_le_twelve_of_no_primitiveDivisor_of_mul_disc_pos ζ η c₁ c₂ hP hpos n hno
      rw [defectiveIndexBound_def]; omega
  omega

/-- **Unconditional existence of primitive prime divisors beyond `10 ^ 17` for all Lucas pairs.**
For every `[IsLucasPair γ δ P Q]` and every `n > defectiveIndexBound`, `L_n(P, Q)` admits a
Lucas primitive prime divisor. -/
theorem exists_isLucasPrimitiveDivisor_of_gt_defectiveIndexBound {γ δ : ℂ} {P Q : ℤ}
    [hL : IsLucasPair γ δ P Q] {n : ℕ} (hn : defectiveIndexBound < n) :
    ∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q n ℓ := by
  obtain ⟨ζ, η, _, hLP⟩ := hL.exists_isLehmerPair
  obtain ⟨ℓ, hℓ⟩ := @exists_primitiveDivisor_of_gt_defectiveIndexBound ζ η (P ^ 2) Q hLP n hn
  have hn3 : 3 ≤ n := by rw [defectiveIndexBound_def] at hn; omega
  refine ⟨ℓ, (isLucasPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd γ δ hn3).mpr ?_⟩
  exact (@isPrimitiveDivisor_iff_dvd_cyclotomic_not_dvd ζ η (P ^ 2) Q hLP n ℓ hn3).mp hℓ

end DefectiveIndexBound

/-! ### Non-vacuity and Sharpness Witnesses -/

section Witnesses

open scoped Polynomial

private lemma isLehmerPair_one_two_witness :
    let ζ : ℂ := ((1 : ℝ) + Complex.I * Real.sqrt 7) / 2
    let η : ℂ := ((1 : ℝ) - Complex.I * Real.sqrt 7) / 2
    IsLehmerPair ζ η 1 2 := by
  let ζ : ℂ := ((1 : ℝ) + Complex.I * Real.sqrt 7) / 2
  let η : ℂ := ((1 : ℝ) - Complex.I * Real.sqrt 7) / 2
  have h7 : ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 = 7 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hadd : (ζ + η) ^ 2 = ((1 : ℤ) : ℂ) := by
    rw [show ζ + η = 1 by simp only [ζ, η]; push_cast; ring]; norm_num
  have hmul : ζ * η = ((2 : ℤ) : ℂ) := by
    rw [show ζ * η = (1 - Complex.I ^ 2 * ((Real.sqrt 7 : ℝ) : ℂ) ^ 2) / 4 by
      simp only [ζ, η]; push_cast; ring, Complex.I_sq, h7]; norm_num
  have hnorm_eq : ‖η‖ = ‖ζ‖ := by
    rw [← show starRingEnd ℂ ζ = η by
      simp only [ζ, η, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring, Complex.norm_conj]
  have hnt : ∀ {m : ℕ}, 1 ≤ m → (ζ / η) ^ m ≠ 1 := fun {m} hm hpow ↦ by
    have hη_ne : η ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; norm_num at hmul
    have hγ_quad : (ζ / η) ^ 2 + (3 / 2 : ℂ) * (ζ / η) + 1 = 0 := by
      have hsum_sq : ζ ^ 2 + η ^ 2 = -3 := by
        rw [show ζ ^ 2 + η ^ 2 = (ζ + η) ^ 2 - 2 * (ζ * η) by ring, hadd, hmul]; norm_num
      field_simp [hη_ne]; linear_combination 2 * hsum_sq + 3 * hmul
    have hint_int : IsIntegral ℤ (ζ / η) :=
      ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C _ (by omega), by simp [hpow]⟩
    have hint_rat : IsIntegral ℚ (ζ / η) := hint_int.tower_top
    let Q : ℚ[X] := Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (3 / 2 : ℚ) * Polynomial.X +
      Polynomial.C 1
    have hQ_deg : Q.natDegree = 2 := by
      have h1 : (Polynomial.C (1 : ℚ) * Polynomial.X ^ 2).natDegree = 2 := by
        rw [Polynomial.natDegree_C_mul one_ne_zero, Polynomial.natDegree_X_pow]
      have h2 : (Polynomial.C (3 / 2 : ℚ) * Polynomial.X).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by simp)
      have h3 : (Polynomial.C (1 : ℚ) * Polynomial.X ^ 2 +
          Polynomial.C (3 / 2 : ℚ) * Polynomial.X).natDegree = 2 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [h3, Polynomial.natDegree_C]; decide), h3]
    have hQ_monic : Q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg]
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have hQ_root : Polynomial.aeval (ζ / η) Q = 0 := by
      simpa [Q] using hγ_quad
    have hdvd : minpoly ℚ (ζ / η) ∣ Q := minpoly.dvd ℚ (ζ / η) hQ_root
    have hdeg_le : (minpoly ℚ (ζ / η)).natDegree ≤ 2 :=
      hQ_deg ▸ Polynomial.natDegree_le_of_dvd hdvd hQ_monic.ne_zero
    have hdeg_pos : 1 ≤ (minpoly ℚ (ζ / η)).natDegree := minpoly.natDegree_pos hint_rat
    by_cases hd1 : (minpoly ℚ (ζ / η)).natDegree = 1
    · have hcoeff1 : (minpoly ℚ (ζ / η)).coeff 1 = 1 := by
        rw [← hd1]; exact (minpoly.monic hint_rat).leadingCoeff
      have hmin_eq : minpoly ℚ (ζ / η) = Polynomial.X +
          Polynomial.C ((minpoly ℚ (ζ / η)).coeff 0) := by
        have h := Polynomial.eq_X_add_C_of_natDegree_le_one hd1.le
        rwa [hcoeff1, Polynomial.C_1, one_mul] at h
      have hrt := minpoly.aeval ℚ (ζ / η)
      rw [hmin_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hrt
      have hγ_rat : ζ / η = ((-(minpoly ℚ (ζ / η)).coeff 0 : ℚ) : ℂ) := by
        push_cast; exact eq_neg_of_add_eq_zero_left hrt
      have hγ_eq : ζ / η = ((-3 : ℂ) + Complex.I * Real.sqrt 7) / 4 := (div_eq_iff hη_ne).mpr <| by
        rw [show ((-3 : ℂ) + Complex.I * Real.sqrt 7) / 4 * η = (1 + Complex.I * Real.sqrt 7) / 2 -
            (1 / 8 : ℂ) * (Complex.I ^ 2 * ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 + 7) by
          simp only [η]; push_cast; ring, Complex.I_sq, h7]; simp only [ζ]; push_cast; ring
      have him := congrArg Complex.im (hγ_rat.symm.trans hγ_eq)
      simp [Complex.div_ofNat_im] at him
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)]
    · have hmap_eq : (minpoly ℤ (ζ / η)).map (algebraMap ℤ ℚ) = Q := by
        rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint_int,
          (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint_rat) hQ_monic hdvd
            (by omega)).symm]
      have hc1 := congrArg (fun f : ℚ[X] ↦ f.coeff 1) hmap_eq
      simp only [Q, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, eq_intCast] at hc1
      norm_num at hc1
      have : 2 * (minpoly ℤ (ζ / η)).coeff 1 = 3 := by
        exact_mod_cast (by linarith : (2 : ℚ) * ((minpoly ℤ (ζ / η)).coeff 1 : ℚ) = 3)
      omega
  exact ⟨hadd, hmul, by decide, by decide, by decide, hnorm_eq.le, fun hm ↦ hnt hm⟩

-- Non-vacuity witness for Section 1 (`laurent_unitCircle_log_bound`,
-- `laurent_unitCircle_voutier_bound`, `laurent_lehmer_unitCircle_log_bound`) and Section 2
-- (`totient_le_of_no_primitiveDivisor_of_mul_disc_neg`,
-- `index_le_defectiveIndexBound_of_no_primitiveDivisor_of_mul_disc_neg`):
-- the complex Lehmer pair `((1 + i√7)/2, (1 - i√7)/2, 1, 2)` at `n = 5` has `u_5 = -1` and
-- admits no primitive prime divisor.
example :
    let ζ : ℂ := ((1 : ℝ) + Complex.I * Real.sqrt 7) / 2
    let η : ℂ := ((1 : ℝ) - Complex.I * Real.sqrt 7) / 2
    IsLehmerPair ζ η 1 2 ∧
      ((5 : ℂ) * Complex.log (ζ / η) - (0 : ℤ) * (Real.pi * Complex.I) ≠ 0) ∧
      (-(1.2 * 10 ^ 11 * Real.log ‖ζ‖ * (max (Real.log (2 * (5 : ℝ) + 1)) 20) ^ 2) ≤
        Real.log ‖(5 : ℂ) * Complex.log (ζ / η) - (0 : ℤ) * (Real.pi * Complex.I)‖) ∧
      (5 : ℕ) ≤ defectiveIndexBound ∧
      (∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt 1 2 (defectiveIndexBound + 1) ∧
        ¬ (p : ℤ) ∣ (1 : ℤ) * (1 - 4 * 2) ∧
        ∀ j : ℕ, 1 ≤ j → j < defectiveIndexBound + 1 → ¬ (p : ℤ) ∣ lehmerSeqInt 1 2 j) := by
  let ζ : ℂ := ((1 : ℝ) + Complex.I * Real.sqrt 7) / 2
  let η : ℂ := ((1 : ℝ) - Complex.I * Real.sqrt 7) / 2
  have hP : IsLehmerPair ζ η 1 2 := isLehmerPair_one_two_witness
  have hneg : (1 : ℤ) * (1 - 4 * 2) < 0 := by decide
  have hnorm_eq : ‖η‖ = ‖ζ‖ := (norm_eta_eq_norm_zeta_of_mul_disc_neg (ζ := ζ) (η := η) hneg).1
  have hζ_pos : 0 < ‖ζ‖ :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr two_pos) (sqrt_two_le_norm_zeta_of_mul_disc_neg η hneg)
  have hnorm_γ : ‖ζ / η‖ = 1 := by rw [norm_div, hnorm_eq, div_self hζ_pos.ne']
  have hne := (laurent_unitCircle_log_bound (@isAlgebraic_zeta_div_eta ζ η 1 2 hP) hnorm_γ
    (fun _ hm ↦ hP.div_pow_ne_one hm) (n := 5) (by decide) (k := 0) (by decide)).1
  have hbd := @laurent_lehmer_unitCircle_log_bound ζ η 1 2 hP hneg 5 (by decide) 0 (by decide)
  have hno5 : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt 1 2 5 ∧
      ¬ (p : ℤ) ∣ (1 : ℤ) * (1 - 4 * 2) ∧
      ∀ j : ℕ, 1 ≤ j → j < 5 → ¬ (p : ℤ) ∣ lehmerSeqInt 1 2 j := by
    rintro ⟨p, hp, hdvd, -⟩
    have hu5 : lehmerSeqInt 1 2 5 = -1 := by decide
    rw [hu5] at hdvd
    exact hp.not_dvd_one (Int.natCast_dvd.mp hdvd)
  have h5 := @index_le_defectiveIndexBound_of_no_primitiveDivisor_of_mul_disc_neg ζ η 1 2 hP
    hneg 5 (by decide) (by decide) hno5
  exact ⟨hP, hne, hbd, h5, @exists_primitiveDivisor_of_gt_defectiveIndexBound ζ η 1 2 hP _
    (by omega)⟩

-- Sharpness of `n ≤ 12` in `index_le_twelve_of_no_primitiveDivisor_of_mul_disc_pos` (Fibonacci at
-- `n = 12`) and non-vacuity of `exists_isLucasPrimitiveDivisor_of_gt_defectiveIndexBound`.
example :
    (0 : ℤ) < 1 * (1 - 4 * (-1)) ∧
      ¬ (∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt 1 (-1) 12 ∧
        ¬ (p : ℤ) ∣ (1 : ℤ) * (1 - 4 * (-1)) ∧
        ∀ j : ℕ, 1 ≤ j → j < 12 → ¬ (p : ℤ) ∣ lehmerSeqInt 1 (-1) j) ∧
      (∃ ℓ : ℕ, IsLucasPrimitiveDivisor 1 (-1) (defectiveIndexBound + 1) ℓ) := by
  have hno12 : ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lehmerSeqInt 1 (-1) 12 ∧
      ¬ (p : ℤ) ∣ (1 : ℤ) * (1 - 4 * (-1)) ∧
      ∀ j : ℕ, 1 ≤ j → j < 12 → ¬ (p : ℤ) ∣ lehmerSeqInt 1 (-1) j := by
    rintro ⟨p, hp, hdvd, _, hmin⟩
    have hu12 : lehmerSeqInt 1 (-1) 12 = 144 := by decide
    rw [hu12] at hdvd
    have hp23 : p = 2 ∨ p = 3 := by
      have hp_nat : p ∣ 2 ^ 4 * 3 ^ 2 := Int.natCast_dvd_natCast.mp hdvd
      rcases hp.dvd_mul.mp hp_nat with h2 | h3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))
    rcases hp23 with rfl | rfl
    · exact hmin 3 (by decide) (by decide) (by decide)
    · exact hmin 4 (by decide) (by decide) (by decide)
  exact ⟨by decide, hno12,
    @exists_isLucasPrimitiveDivisor_of_gt_defectiveIndexBound fibLehmerZeta fibLehmerEta 1 (-1)
      instIsLucasPairFib (defectiveIndexBound + 1) (by omega)⟩

end Witnesses

end PaperLib.NumberTheory.LucasLehmer
