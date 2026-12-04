module

public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.SiegelFactorization
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Shimura Analytic Factorization and Normalized Whittaker Functional Equation

This module establishes Shimura's analytic factorization theorem for the local non-archimedean
Hermitian Siegel series over an unramified quadratic étale algebra $E/F$ (both split and inert
cases, all residue characteristics, and all ranks $n \in \mathbb{N}$), develops the complex
$s$-variable local Hermitian Siegel series and local Euler factor, and deduces Ikeda's functional
equation, palindromic symmetry, and integer-weight integrality and reciprocity from the normalized
$\psi_\beta$-Whittaker intertwining identity.

## Main Results

* `UnitarySiegel.siegelCoeffInt_eq_poly_coeff`: Exact identification of every power-series
  coefficient `siegelCoeffInt ψ B m` with the `m`-th coefficient of
  `siegelEulerPoly U n * siegelPoly U B`.
* `UnitarySiegel.siegelCoeffInt_eq_zero_of_gt_natDegree`: Finiteness of the local Hermitian Siegel
  series for every nondegenerate integral Hermitian matrix `B`.
* `UnitarySiegel.localSiegelSeries_eq_siegelPoly_eval`: Shimura's analytic factorization
  `b_v(B; z) = (E_n · F_B)(z)` valid for all `z : ℂ`.
* `UnitarySiegel.localSiegelSeries_unimodular`: Unimodular evaluation `b_v(B; z) = E_n(z)`.
* `UnitarySiegel.localSiegelSeriesS`, `UnitarySiegel.siegelEulerFactorS`,
  `UnitarySiegel.siegelNormFactorS`, and `UnitarySiegel.localSiegelSeriesS_eq_mul_siegelPoly`:
  Complex `s`-variable local Hermitian Siegel series and local Euler factor factorization.
* `UnitarySiegel.ikeda_funcEq_of_normalized_whittaker`: Deduction of Ikeda's polynomial functional
  equation, exact degree, leading coefficient, palindromic coefficient symmetry, and integer-weight
  integrality and reciprocity from the normalized Siegel intertwining identity.

All theorems are proved under standard Lean axioms.
-/

public section

namespace UnitarySiegel

open scoped Matrix BigOperators

section ShimuraAnalyticFactor

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]
  {U : UnramifiedQuadEtale O F O_E E}

/-! ### Section 1: Power-Series Uniqueness and Shimura's Analytic Factorization Theorem -/

/-- If a complex power series with geometric coefficient growth vanishes along a sequence of nonzero
points tending to `0`, then every coefficient vanishes. -/
private theorem power_series_coeff_eq_zero {c : ℕ → ℂ} {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hbound : ∀ m : ℕ, ‖c m‖ ≤ C * R ^ m) {z : ℕ → ℂ}
    (hz_ne : ∀ᶠ k in Filter.atTop, z k ≠ 0)
    (hz_lim : Filter.Tendsto z Filter.atTop (nhds 0))
    (hsum : ∀ᶠ k in Filter.atTop, ∑' m : ℕ, c m * (z k) ^ m = 0) :
    ∀ m : ℕ, c m = 0 := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hz_small : ∀ᶠ k in Filter.atTop, ‖z k‖ * R ≤ 1 / 2 := by
    have hnorm : Filter.Tendsto (fun k ↦ ‖z k‖) Filter.atTop (nhds 0) := by
      simpa using hz_lim.norm
    have hlt := hnorm.eventually (gt_mem_nhds (show (0 : ℝ) < (2 * R)⁻¹ by positivity))
    filter_upwards [hlt] with k hk
    have hmul : ‖z k‖ * (2 * R) < 1 := by
      have h := mul_lt_mul_of_pos_right hk (show (0 : ℝ) < 2 * R by positivity)
      rwa [inv_mul_cancel₀ (by positivity)] at h
    linarith
  intro m₀
  induction m₀ using Nat.strong_induction_on with
  | ind m₀ ih =>
    have hle_ev : ∀ᶠ k in Filter.atTop,
        ‖c m₀‖ ≤ (C * R ^ (m₀ + 1) * 2) * ‖z k‖ := by
      filter_upwards [hz_ne, hz_small, hsum] with k hzk_ne hzk_small hzk_sum
      have hzk_lt : ‖z k‖ * R < 1 := lt_of_le_of_lt hzk_small (by norm_num)
      have hsumm : Summable (fun m : ℕ ↦ c m * (z k) ^ m) := by
        refine Summable.of_norm_bounded
          ((summable_geometric_of_lt_one (mul_nonneg hRpos.le (norm_nonneg _))
            (by rwa [mul_comm])).mul_left C) fun m ↦ ?_
        rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hbound m) (pow_nonneg (norm_nonneg _) m)
      have hsplit := hsumm.sum_add_tsum_nat_add (m₀ + 1)
      rw [hzk_sum] at hsplit
      have hfin : ∑ m ∈ Finset.range (m₀ + 1), c m * (z k) ^ m = c m₀ * (z k) ^ m₀ := by
        rw [Finset.sum_range_succ,
          Finset.sum_eq_zero fun m hm ↦ by rw [ih m (Finset.mem_range.mp hm), zero_mul], zero_add]
      rw [hfin] at hsplit
      have htail_eq :
          (∑' j : ℕ, c (j + (m₀ + 1)) * (z k) ^ (j + (m₀ + 1))) =
            (z k) ^ m₀ * ∑' j : ℕ, c (j + (m₀ + 1)) * (z k) ^ (j + 1) := by
        rw [← tsum_mul_left]
        congr 1; funext j
        rw [show j + (m₀ + 1) = m₀ + (j + 1) by omega, pow_add]
        ring
      have hcm₀ : c m₀ = - ∑' j : ℕ, c (j + (m₀ + 1)) * (z k) ^ (j + 1) := by
        apply mul_left_cancel₀ (pow_ne_zero m₀ hzk_ne)
        rw [mul_neg, ← htail_eq, mul_comm]
        linear_combination hsplit
      have hsumm_tail : Summable (fun j : ℕ ↦ ‖c (j + (m₀ + 1)) * (z k) ^ (j + 1)‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
          ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (C * R ^ (m₀ + 1) * ‖z k‖))
        calc ‖c (j + (m₀ + 1)) * (z k) ^ (j + 1)‖
            = ‖c (j + (m₀ + 1))‖ * ‖z k‖ ^ (j + 1) := by rw [norm_mul, norm_pow]
          _ ≤ (C * R ^ (j + (m₀ + 1))) * ‖z k‖ ^ (j + 1) :=
              mul_le_mul_of_nonneg_right (hbound _) (pow_nonneg (norm_nonneg _) _)
          _ = C * R ^ (m₀ + 1) * ‖z k‖ * (‖z k‖ * R) ^ j := by
              rw [pow_add, pow_succ, mul_pow]; ring
          _ ≤ C * R ^ (m₀ + 1) * ‖z k‖ * (1 / 2) ^ j :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hRpos.le) hzk_small j)
                (mul_nonneg (mul_nonneg hC (pow_nonneg hRpos.le _)) (norm_nonneg _))
      have htsum_le :
          (∑' j : ℕ, ‖c (j + (m₀ + 1)) * (z k) ^ (j + 1)‖) ≤
            (C * R ^ (m₀ + 1) * 2) * ‖z k‖ := by
        have hgeom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        have hbound_j : ∀ j : ℕ,
            ‖c (j + (m₀ + 1)) * (z k) ^ (j + 1)‖ ≤
              (C * R ^ (m₀ + 1) * ‖z k‖) * (1 / 2 : ℝ) ^ j := fun j ↦ by
          calc ‖c (j + (m₀ + 1)) * (z k) ^ (j + 1)‖
              = ‖c (j + (m₀ + 1))‖ * ‖z k‖ ^ (j + 1) := by rw [norm_mul, norm_pow]
            _ ≤ (C * R ^ (j + (m₀ + 1))) * ‖z k‖ ^ (j + 1) :=
                mul_le_mul_of_nonneg_right (hbound _) (pow_nonneg (norm_nonneg _) _)
            _ = C * R ^ (m₀ + 1) * ‖z k‖ * (‖z k‖ * R) ^ j := by
                rw [pow_add, pow_succ, mul_pow]; ring
            _ ≤ C * R ^ (m₀ + 1) * ‖z k‖ * (1 / 2) ^ j :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hRpos.le) hzk_small j)
                  (mul_nonneg (mul_nonneg hC (pow_nonneg hRpos.le _)) (norm_nonneg _))
        calc ∑' j : ℕ, ‖c (j + (m₀ + 1)) * (z k) ^ (j + 1)‖
            ≤ ∑' j : ℕ, (C * R ^ (m₀ + 1) * ‖z k‖) * (1 / 2 : ℝ) ^ j :=
              hsumm_tail.tsum_le_tsum hbound_j (hgeom.mul_left _)
          _ = (C * R ^ (m₀ + 1) * ‖z k‖) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
          _ = (C * R ^ (m₀ + 1) * ‖z k‖) * 2 := by
              rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
          _ = (C * R ^ (m₀ + 1) * 2) * ‖z k‖ := by ring
      calc ‖c m₀‖
          = ‖∑' j : ℕ, c (j + (m₀ + 1)) * (z k) ^ (j + 1)‖ := by rw [hcm₀, norm_neg]
        _ ≤ ∑' j : ℕ, ‖c (j + (m₀ + 1)) * (z k) ^ (j + 1)‖ := norm_tsum_le_tsum_norm hsumm_tail
        _ ≤ (C * R ^ (m₀ + 1) * 2) * ‖z k‖ := htsum_le
    have htend : Filter.Tendsto (fun k ↦ (C * R ^ (m₀ + 1) * 2) * ‖z k‖) Filter.atTop (nhds 0) := by
      have hnorm : Filter.Tendsto (fun k ↦ ‖z k‖) Filter.atTop (nhds 0) := by
        simpa using hz_lim.norm
      simpa using hnorm.const_mul (C * R ^ (m₀ + 1) * 2)
    have hnorm0 : ‖c m₀‖ ≤ 0 := ge_of_tendsto htend hle_ev
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))

private theorem poly_eval_eq_tsum (P : Polynomial ℂ) (z : ℂ) :
    P.eval z = ∑' m : ℕ, P.coeff m * z ^ m := by
  rw [Polynomial.eval_eq_sum_range, tsum_eq_sum (s := Finset.range (P.natDegree + 1))]
  intro m hm
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
    (Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hm))), zero_mul]

/-- **Coefficient identification for the local Hermitian Siegel series**: for every nondegenerate
integral Hermitian matrix `B`, the `m`-th coefficient `siegelCoeffInt ψ B m` equals the `m`-th
coefficient of `siegelEulerPoly U n * siegelPoly U B`. -/
theorem siegelCoeffInt_eq_poly_coeff (ψ : UnramifiedAddChar U) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) (m : ℕ) :
    siegelCoeffInt ψ B m =
      ((siegelEulerPoly U n * siegelPoly U B).map (Int.castRingHom ℂ)).coeff m := by
  set P : Polynomial ℂ := (siegelEulerPoly U n * siegelPoly U B).map (Int.castRingHom ℂ)
  set c : ℕ → ℂ := fun k ↦ siegelCoeffInt ψ B k - P.coeff k
  set R : ℝ := (U.resCard : ℝ) ^ (n ^ 2)
  set M : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), ‖P.coeff j‖
  have hq_ge : (2 : ℝ) ≤ (U.resCard : ℝ) := by exact_mod_cast U.two_le_resCard
  have hq_gt : (1 : ℝ) < (U.resCard : ℝ) := by linarith
  have hR_ge : 1 ≤ R := one_le_pow₀ (by linarith)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hP_le : ∀ k : ℕ, ‖P.coeff k‖ ≤ M := fun k ↦ by
    by_cases hk : k < P.natDegree + 1
    · exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (P.coeff j)) (Finset.mem_range.mpr hk)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact hM_nonneg
  have hbound : ∀ k : ℕ, ‖c k‖ ≤ (1 + M) * R ^ k := fun k ↦ by
    have hRk : 1 ≤ R ^ k := one_le_pow₀ hR_ge
    calc ‖c k‖
        ≤ ‖siegelCoeffInt ψ B k‖ + ‖P.coeff k‖ := norm_sub_le _ _
      _ ≤ R ^ k + M := add_le_add (norm_siegelCoeffInt_le ψ B k) (hP_le k)
      _ ≤ R ^ k + M * R ^ k := add_le_add le_rfl (le_mul_of_one_le_right hM_nonneg hRk)
      _ = (1 + M) * R ^ k := by ring
  let z : ℕ → ℂ := fun k ↦ ((U.quadSign : ℂ) * (U.resCard : ℂ)⁻¹) ^ k
  have hsign : ‖(U.quadSign : ℂ)‖ = 1 := by rcases U.quadSign_eq with h | h <;> simp [h]
  have hq0 : (U.resCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr U.resCard_pos.ne'
  have hsign0 : (U.quadSign : ℂ) ≠ 0 := by rcases U.quadSign_eq with h | h <;> simp [h]
  have hz_ne : ∀ᶠ k in Filter.atTop, z k ≠ 0 :=
    Filter.Eventually.of_forall fun k ↦ pow_ne_zero k (mul_ne_zero hsign0 (inv_ne_zero hq0))
  have hz_lim : Filter.Tendsto z Filter.atTop (nhds 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    rw [norm_mul, hsign, one_mul, norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ hq_gt
  have hsum : ∀ᶠ k in Filter.atTop, ∑' j : ℕ, c j * (z k) ^ j = 0 := by
    filter_upwards [Filter.eventually_gt_atTop (n ^ 2)] with k hk
    have hnk : n ≤ k := by nlinarith
    have hT : ‖z k‖ * (U.resCard : ℝ) ^ (n ^ 2) < 1 := by
      rw [norm_pow, norm_mul, hsign, one_mul, norm_inv, Complex.norm_natCast, inv_pow,
        inv_mul_lt_iff₀ (pow_pos (Nat.cast_pos.mpr U.resCard_pos) k), mul_one]
      exact pow_lt_pow_right₀ hq_gt hk
    have ht1 := tendsto_repDensity_localSiegelSeries ψ hk hB
    have ht2 : Filter.Tendsto (fun e ↦ repDensity U e k B) Filter.atTop (nhds (P.eval (z k))) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_ge_atTop (2 * hermDetVal U B + 1)] with e he
        exact (repDensity_eq_siegelPoly_eval U hnk hB hdet he).symm)
    have heq : localSiegelSeries ψ (B.map (algebraMap O_E E)) (z k) = P.eval (z k) :=
      tendsto_nhds_unique ht1 ht2
    rw [localSiegelSeries_of_integral ψ hB, poly_eval_eq_tsum] at heq
    have hs1 : Summable (fun j : ℕ ↦ siegelCoeffInt ψ B j * (z k) ^ j) :=
      summable_siegelCoeffInt ψ B hT
    have hs2 : Summable (fun j : ℕ ↦ P.coeff j * (z k) ^ j) :=
      summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun j hj ↦ by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hj))), zero_mul]
    have hsub : (∑' j : ℕ, c j * (z k) ^ j) =
        (∑' j : ℕ, siegelCoeffInt ψ B j * (z k) ^ j) - ∑' j : ℕ, P.coeff j * (z k) ^ j := by
      rw [← hs1.tsum_sub hs2]
      congr 1; funext j; dsimp only [c]; ring
    rw [hsub, heq, sub_self]
  exact sub_eq_zero.mp (power_series_coeff_eq_zero (by linarith) hR_ge hbound hz_ne hz_lim hsum m)

/-- **Finiteness of the local Hermitian Siegel series**: for every nondegenerate integral Hermitian
matrix `B`, `siegelCoeffInt ψ B m = 0` for all `m` exceeding the degree of `E_n · F_B`. -/
theorem siegelCoeffInt_eq_zero_of_gt_natDegree (ψ : UnramifiedAddChar U) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    {m : ℕ} (hm : (siegelEulerPoly U n * siegelPoly U B).natDegree < m) :
    siegelCoeffInt ψ B m = 0 := by
  rw [siegelCoeffInt_eq_poly_coeff ψ hB hdet m]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt Polynomial.natDegree_map_le hm)

/-- **Shimura's Analytic Factorization Theorem**: for every nondegenerate integral Hermitian matrix
`B` and every `z : ℂ`, the local Hermitian Siegel series factors as the polynomial product
`b_v(B; z) = (E_n · F_B)(z)`. -/
theorem localSiegelSeries_eq_siegelPoly_eval (ψ : UnramifiedAddChar U) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    (z : ℂ) :
    localSiegelSeries ψ (B.map (algebraMap O_E E)) z =
      ((siegelEulerPoly U n * siegelPoly U B).map (Int.castRingHom ℂ)).eval z := by
  rw [localSiegelSeries_of_integral ψ hB, poly_eval_eq_tsum]
  congr 1; funext m
  rw [siegelCoeffInt_eq_poly_coeff ψ hB hdet m]

/-- **Unimodular evaluation of the local Hermitian Siegel series**: if `IsUnit B.det`, then
`localSiegelSeries ψ (B.map (algebraMap O_E E)) z = E_n(z)` for all `z : ℂ`. -/
theorem localSiegelSeries_unimodular (ψ : UnramifiedAddChar U) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hunit : IsUnit B.det) (z : ℂ) :
    localSiegelSeries ψ (B.map (algebraMap O_E E)) z =
      ((siegelEulerPoly U n).map (Int.castRingHom ℂ)).eval z := by
  have h10 : (1 : O_E) ≠ 0 := fun h ↦
    one_ne_zero (U.algebraMap_O_OE_inj (by rw [map_one, map_zero, h]))
  have hdet0 : B.det ≠ 0 := fun h ↦ by
    rcases hunit with ⟨u, hu⟩; have := u.mul_inv; rw [hu, h, zero_mul] at this; exact h10 this.symm
  have hdet : hermDetInt U B ≠ 0 := (hermDetInt_eq_zero_iff U hB).not.mpr hdet0
  rw [localSiegelSeries_eq_siegelPoly_eval ψ hB hdet z, siegelPoly_unimodular U hB hunit, mul_one]

/-- Independence of the local Hermitian Siegel series from the choice of unramified additive
character for every nondegenerate integral Hermitian matrix `B`. -/
theorem localSiegelSeries_indep_addChar (ψ₁ ψ₂ : UnramifiedAddChar U) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) (z : ℂ) :
    localSiegelSeries ψ₁ (B.map (algebraMap O_E E)) z =
      localSiegelSeries ψ₂ (B.map (algebraMap O_E E)) z := by
  rw [localSiegelSeries_eq_siegelPoly_eval ψ₁ hB hdet z,
    localSiegelSeries_eq_siegelPoly_eval ψ₂ hB hdet z]

/-! ### Section 2: Complex `s`-Variable Local Hermitian Siegel Series and Local Euler Factor -/

/-- Complex `s`-variable local Hermitian Siegel series
`b_v(B; s, χ) = b_v(B; χ q^{-2s})`. -/
noncomputable def localSiegelSeriesS (ψ : UnramifiedAddChar U) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) E) (s χ : ℂ) : ℂ :=
  localSiegelSeries ψ B (χ * (U.resCard : ℂ) ^ (-2 * s))

theorem localSiegelSeriesS_def (ψ : UnramifiedAddChar U) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) E) (s χ : ℂ) :
    localSiegelSeriesS ψ B s χ = localSiegelSeries ψ B (χ * (U.resCard : ℂ) ^ (-2 * s)) := by
  rfl

/-- Local unitary Siegel Euler factor `E_n(χ q^{-2s}) = ∏_{j=0}^{n-1} (1 - (ε q)^j χ q^{-2s})`,
the reciprocal of the local normalizing factor `b_{n,v}(s, χ) = ∏_{j=0}^{n-1} L_v(2s - j, χ ω^j)`.
-/
noncomputable def siegelEulerFactorS (U : UnramifiedQuadEtale O F O_E E) (n : ℕ) (s χ : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n,
    (1 - ((U.quadSign : ℂ) * (U.resCard : ℂ)) ^ j * (χ * (U.resCard : ℂ) ^ (-2 * s)))

theorem siegelEulerFactorS_def (U : UnramifiedQuadEtale O F O_E E) (n : ℕ) (s χ : ℂ) :
    siegelEulerFactorS U n s χ =
      ∏ j ∈ Finset.range n,
        (1 - ((U.quadSign : ℂ) * (U.resCard : ℂ)) ^ j * (χ * (U.resCard : ℂ) ^ (-2 * s))) := by
  rfl

@[simp] theorem siegelEulerFactorS_zero (U : UnramifiedQuadEtale O F O_E E) (s χ : ℂ) :
    siegelEulerFactorS U 0 s χ = 1 := by
  simp [siegelEulerFactorS]

@[simp] theorem siegelEulerFactorS_succ (U : UnramifiedQuadEtale O F O_E E) (n : ℕ) (s χ : ℂ) :
    siegelEulerFactorS U (n + 1) s χ =
      siegelEulerFactorS U n s χ *
        (1 - ((U.quadSign : ℂ) * (U.resCard : ℂ)) ^ n * (χ * (U.resCard : ℂ) ^ (-2 * s))) := by
  simp [siegelEulerFactorS, Finset.prod_range_succ]

/-- Local normalizing factor `b_{n,v}(s, χ) = E_n(χ q^{-2s})^{-1}` for the Siegel intertwining
operator and normalized Whittaker functional. -/
noncomputable def siegelNormFactorS (U : UnramifiedQuadEtale O F O_E E) (n : ℕ) (s χ : ℂ) : ℂ :=
  (siegelEulerFactorS U n s χ)⁻¹

theorem siegelNormFactorS_def (U : UnramifiedQuadEtale O F O_E E) (n : ℕ) (s χ : ℂ) :
    siegelNormFactorS U n s χ = (siegelEulerFactorS U n s χ)⁻¹ := by
  rfl

@[simp] theorem siegelNormFactorS_zero (U : UnramifiedQuadEtale O F O_E E) (s χ : ℂ) :
    siegelNormFactorS U 0 s χ = 1 := by
  simp [siegelNormFactorS]

/-- Complex-power product representation of the local Siegel Euler factor:
`siegelEulerFactorS U n s χ = ∏_{j=0}^{n-1} (1 - ε^j χ q^{j - 2s})`. -/
theorem siegelEulerFactorS_eq_prod_cpow (U : UnramifiedQuadEtale O F O_E E) (n : ℕ) (s χ : ℂ) :
    siegelEulerFactorS U n s χ =
      ∏ j ∈ Finset.range n,
        (1 - (U.quadSign : ℂ) ^ j * χ * (U.resCard : ℂ) ^ ((j : ℂ) - 2 * s)) := by
  have hq0 : (U.resCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr U.resCard_pos.ne'
  rw [siegelEulerFactorS_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hcpow : (U.resCard : ℂ) ^ j * (U.resCard : ℂ) ^ (-2 * s) =
      (U.resCard : ℂ) ^ ((j : ℂ) - 2 * s) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hq0, sub_eq_add_neg, neg_mul]
  rw [mul_pow, ← hcpow]
  ring

/-- Polynomial evaluation identity for `siegelEulerFactorS`. -/
theorem siegelEulerFactorS_eq_eval (U : UnramifiedQuadEtale O F O_E E) (n : ℕ) (s χ : ℂ) :
    siegelEulerFactorS U n s χ =
      ((siegelEulerPoly U n).map (Int.castRingHom ℂ)).eval (χ * (U.resCard : ℂ) ^ (-2 * s)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [siegelEulerFactorS_succ, siegelEulerPoly_succ, Polynomial.map_mul, Polynomial.eval_mul, ih]
    simp

/-- Nonvanishing of `siegelEulerFactorS U n s χ` in the right half-plane `2 * s.re > n - 1`
whenever `‖χ‖ ≤ 1`. -/
theorem siegelEulerFactorS_ne_zero_of_re_gt (U : UnramifiedQuadEtale O F O_E E) {n : ℕ}
    {s χ : ℂ} (hχ : ‖χ‖ ≤ 1) (hs : (n : ℝ) - 1 < 2 * s.re) :
    siegelEulerFactorS U n s χ ≠ 0 := by
  rw [siegelEulerFactorS_eq_prod_cpow, Finset.prod_ne_zero_iff]
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  have hj_lt : (j : ℝ) - 2 * s.re < 0 := by
    have : (j : ℝ) ≤ (n : ℝ) - 1 := by
      have : j + 1 ≤ n := hjn
      have h' : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hqR_pos : (0 : ℝ) < (U.resCard : ℝ) := Nat.cast_pos.mpr U.resCard_pos
  have hqR_gt : (1 : ℝ) < (U.resCard : ℝ) := by
    exact_mod_cast (show 1 < U.resCard by have := U.two_le_resCard; omega)
  have hsign : ‖(U.quadSign : ℂ)‖ = 1 := by rcases U.quadSign_eq with h | h <;> simp [h]
  have hterm_lt : ‖(U.quadSign : ℂ) ^ j * χ * (U.resCard : ℂ) ^ ((j : ℂ) - 2 * s)‖ < 1 := by
    rw [norm_mul, norm_mul, norm_pow, hsign, one_pow, one_mul,
      show (U.resCard : ℂ) = ((U.resCard : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hqR_pos]
    have hre : ((j : ℂ) - 2 * s).re = (j : ℝ) - 2 * s.re := by simp
    rw [hre]
    have hrpow_lt : (U.resCard : ℝ) ^ ((j : ℝ) - 2 * s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hqR_gt hj_lt
    calc ‖χ‖ * (U.resCard : ℝ) ^ ((j : ℝ) - 2 * s.re)
        ≤ 1 * (U.resCard : ℝ) ^ ((j : ℝ) - 2 * s.re) :=
          mul_le_mul_of_nonneg_right hχ (Real.rpow_nonneg hqR_pos.le _)
      _ < 1 := by simpa using hrpow_lt
  intro hsub
  have h1 : (U.quadSign : ℂ) ^ j * χ * (U.resCard : ℂ) ^ ((j : ℂ) - 2 * s) = 1 :=
    (sub_eq_zero.mp hsub).symm
  rw [h1, norm_one] at hterm_lt
  exact lt_irrefl 1 hterm_lt

/-- Exact dual-lattice support criterion in the complex `s`-variable. -/
theorem localSiegelSeriesS_eq_zero_of_not_dualIntegral (ψ : UnramifiedAddChar U) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) E} (hB : B.IsHermitian)
    (hnot : ¬ IsDualIntegralHerm O O_E B) (s χ : ℂ) :
    localSiegelSeriesS ψ B s χ = 0 :=
  localSiegelSeries_eq_zero_of_not_dualIntegral ψ hB hnot _

/-- $\mathrm{GL}_n(\mathcal{O}_E)$-invariance of the `s`-variable local Hermitian Siegel series. -/
theorem localSiegelSeriesS_conj_gl (ψ : UnramifiedAddChar U) {n : ℕ} (g : GL (Fin n) O_E)
    {B : Matrix (Fin n) (Fin n) E} (hB : B.IsHermitian) (s χ : ℂ) :
    localSiegelSeriesS ψ
        ((g.val.map (algebraMap O_E E))ᴴ * B * g.val.map (algebraMap O_E E)) s χ =
      localSiegelSeriesS ψ B s χ :=
  localSiegelSeries_conj_gl ψ g hB _

/-- **Complex `s`-variable Shimura factorization**:
`b_v(B; s, χ) = E_n(χ q^{-2s}) · F_B(χ q^{-2s})`. -/
theorem localSiegelSeriesS_eq_mul_siegelPoly (ψ : UnramifiedAddChar U) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    (s χ : ℂ) :
    localSiegelSeriesS ψ (B.map (algebraMap O_E E)) s χ =
      siegelEulerFactorS U n s χ *
        ((siegelPoly U B).map (Int.castRingHom ℂ)).eval (χ * (U.resCard : ℂ) ^ (-2 * s)) := by
  rw [localSiegelSeriesS_def, localSiegelSeries_eq_siegelPoly_eval ψ hB hdet,
    Polynomial.map_mul, Polynomial.eval_mul, siegelEulerFactorS_eq_eval]

/-- Factorization in terms of the reciprocal normalizing factor `b_{n,v}(s, χ)⁻¹`:
`b_v(B; s, χ) = b_{n,v}(s, χ)⁻¹ · F_B(χ q^{-2s})`. -/
theorem localSiegelSeriesS_eq_inv_normFactor_mul_siegelPoly (ψ : UnramifiedAddChar U) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    (s χ : ℂ) :
    localSiegelSeriesS ψ (B.map (algebraMap O_E E)) s χ =
      (siegelNormFactorS U n s χ)⁻¹ *
        ((siegelPoly U B).map (Int.castRingHom ℂ)).eval (χ * (U.resCard : ℂ) ^ (-2 * s)) := by
  rw [siegelNormFactorS_def, inv_inv, localSiegelSeriesS_eq_mul_siegelPoly ψ hB hdet]

/-- Away from the zeros of `siegelEulerFactorS U n s χ`, multiplying `localSiegelSeriesS` by
`siegelNormFactorS U n s χ` recovers the local Siegel polynomial `F_B(χ q^{-2s})`. -/
theorem siegelNormFactorS_mul_localSiegelSeriesS (ψ : UnramifiedAddChar U) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    {s χ : ℂ} (hE : siegelEulerFactorS U n s χ ≠ 0) :
    siegelNormFactorS U n s χ * localSiegelSeriesS ψ (B.map (algebraMap O_E E)) s χ =
      ((siegelPoly U B).map (Int.castRingHom ℂ)).eval (χ * (U.resCard : ℂ) ^ (-2 * s)) := by
  rw [localSiegelSeriesS_eq_mul_siegelPoly ψ hB hdet, siegelNormFactorS_def, ← mul_assoc,
    inv_mul_cancel₀ hE, one_mul]

/-- Unimodular evaluation in the complex `s`-variable: if `IsUnit B.det`, then
`localSiegelSeriesS ψ (B.map (algebraMap O_E E)) s χ = siegelEulerFactorS U n s χ`. -/
theorem localSiegelSeriesS_unimodular (ψ : UnramifiedAddChar U) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hunit : IsUnit B.det) (s χ : ℂ) :
    localSiegelSeriesS ψ (B.map (algebraMap O_E E)) s χ = siegelEulerFactorS U n s χ := by
  rw [localSiegelSeriesS_def, localSiegelSeries_unimodular ψ hB hunit, siegelEulerFactorS_eq_eval]

/-! ### Section 3: Normalized Siegel Intertwining Operator and Ikeda's Functional Equation -/

private theorem exists_complex_cpow_neg_two_eq {q : ℕ} (hq : 2 ≤ q) {z : ℂ} (hz : z ≠ 0) :
    ∃ s : ℂ, (q : ℂ) ^ (-2 * s) = z := by
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqR_gt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogR_pos : 0 < Real.log (q : ℝ) := Real.log_pos hqR_gt
  have hlogC : Complex.log (q : ℂ) = (Real.log (q : ℝ) : ℂ) := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by simp, ← Complex.ofReal_log hqR_pos.le]
  have hlog_ne : Complex.log (q : ℂ) ≠ 0 := by
    rw [hlogC]; exact Complex.ofReal_ne_zero.mpr hlogR_pos.ne'
  refine ⟨-Complex.log z / (2 * Complex.log (q : ℂ)), ?_⟩
  rw [Complex.cpow_def_of_ne_zero hqC]
  have harg : Complex.log (q : ℂ) * (-2 * (-Complex.log z / (2 * Complex.log (q : ℂ)))) =
      Complex.log z := by
    field_simp [hlog_ne]
  rw [harg, Complex.exp_log hz]

/-- Passing from the complex `s`-variable normalized Whittaker intertwining identity to the
polynomial functional equation for `siegelPoly U B` at every nonzero `z : ℂ`. -/
theorem siegelPoly_funcEq_of_normalized_whittaker {n d : ℕ} {B : Matrix (Fin n) (Fin n) O_E}
    {γ : ℂ} {Wstar : ℂ → ℂ}
    (hW : ∀ s : ℂ, Wstar s =
      ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((U.resCard : ℂ) ^ (-2 * s)))
    (hinter : ∀ s : ℂ,
      Wstar ((n : ℂ) - s) = γ * ((U.resCard : ℂ) ^ ((n : ℂ) - 2 * s)) ^ (-(d : ℤ)) * Wstar s)
    {z : ℂ} (hz : z ≠ 0) :
    ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((U.resCard : ℂ) ^ (-(2 * n : ℤ)) * z⁻¹) =
      γ * ((U.resCard : ℂ) ^ n * z) ^ (-(d : ℤ)) *
        ((siegelPoly U B).map (Int.castRingHom ℂ)).eval z := by
  have hq0 : (U.resCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr U.resCard_pos.ne'
  obtain ⟨s, hs⟩ := exists_complex_cpow_neg_two_eq U.two_le_resCard hz
  have h1 : (U.resCard : ℂ) ^ (-2 * ((n : ℂ) - s)) = (U.resCard : ℂ) ^ (-(2 * n : ℤ)) * z⁻¹ := by
    have hexp : -2 * ((n : ℂ) - s) = ((-(2 * n : ℤ) : ℤ) : ℂ) + -(-2 * s) := by push_cast; ring
    rw [hexp, Complex.cpow_add _ _ hq0, Complex.cpow_intCast, Complex.cpow_neg, hs]
  have h2 : (U.resCard : ℂ) ^ ((n : ℂ) - 2 * s) = (U.resCard : ℂ) ^ n * z := by
    have hexp : (n : ℂ) - 2 * s = (n : ℂ) + (-2 * s) := by ring
    rw [hexp, Complex.cpow_add _ _ hq0, Complex.cpow_natCast, hs]
  have hstep := hinter s
  rw [hW ((n : ℂ) - s), hW s, h1, h2, hs] at hstep
  exact hstep

/-- **Normalized Whittaker uniqueness deduction of Ikeda's functional equation**:
if the normalized local `ψ_β`-Whittaker functional `W* s = F_B(q^{-2s})` satisfies the normalized
Siegel intertwining identity
`W*(n - s) = γ · (q^{n - 2s})^{-d} · W*(s)` with `γ ∈ {1, -1}`, then `F_B` satisfies:
1. the global polynomial functional equation for all `z ≠ 0`;
2. exact degree `(siegelPoly U B).natDegree = d`;
3. leading coefficient `((siegelPoly U B).leadingCoeff : ℂ) = γ * q^{n d}`;
4. palindromic coefficient symmetry;
5. integer-weight integrality at `χ q^{-k}`;
6. integer-weight reciprocity at `χ q^{-k}` (`χ = ±1`). -/
theorem ikeda_funcEq_of_normalized_whittaker {n d : ℕ} {B : Matrix (Fin n) (Fin n) O_E}
    (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0) {γ : ℂ} (hγ : γ = 1 ∨ γ = -1)
    {Wstar : ℂ → ℂ}
    (hW : ∀ s : ℂ, Wstar s =
      ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((U.resCard : ℂ) ^ (-2 * s)))
    (hinter : ∀ s : ℂ,
      Wstar ((n : ℂ) - s) = γ * ((U.resCard : ℂ) ^ ((n : ℂ) - 2 * s)) ^ (-(d : ℤ)) * Wstar s) :
    (∀ z : ℂ, z ≠ 0 →
      ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((U.resCard : ℂ) ^ (-(2 * n : ℤ)) * z⁻¹) =
        γ * ((U.resCard : ℂ) ^ n * z) ^ (-(d : ℤ)) *
          ((siegelPoly U B).map (Int.castRingHom ℂ)).eval z) ∧
    (siegelPoly U B).natDegree = d ∧
    ((siegelPoly U B).leadingCoeff : ℂ) = γ * (U.resCard : ℂ) ^ (n * d) ∧
    (∀ j ≤ d, ((siegelPoly U B).coeff (d - j) : ℂ) =
      γ * (U.resCard : ℂ) ^ ((n : ℤ) * ((d : ℤ) - 2 * (j : ℤ))) *
        ((siegelPoly U B).coeff j : ℂ)) ∧
    (∀ (k : ℕ) (χ : ℤ),
      (U.resCard : ℂ) ^ (k * d) *
          ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((χ : ℂ) * (U.resCard : ℂ) ^ (-(k : ℤ))) =
        ((∑ j ∈ Finset.range (d + 1),
          (siegelPoly U B).coeff j * χ ^ j * (U.resCard : ℤ) ^ (k * (d - j)) : ℤ) : ℂ)) ∧
    (∀ (k χ : ℤ), (χ = 1 ∨ χ = -1) →
      ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((χ : ℂ) * (U.resCard : ℂ) ^ (k - 2 * n)) =
        γ * (χ : ℂ) ^ d * (U.resCard : ℂ) ^ ((k - n) * d) *
          ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((χ : ℂ) * (U.resCard : ℂ) ^ (-k))) := by
  have hfe : ∀ z : ℂ, z ≠ 0 →
      ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((U.resCard : ℂ) ^ (-(2 * n : ℤ)) * z⁻¹) =
        γ * ((U.resCard : ℂ) ^ n * z) ^ (-(d : ℤ)) *
          ((siegelPoly U B).map (Int.castRingHom ℂ)).eval z :=
    fun _ hz ↦ siegelPoly_funcEq_of_normalized_whittaker hW hinter hz
  obtain ⟨hdeg, hlc, hsym⟩ :=
    ikeda_funcEq_of_intertwining U.two_le_resCard hγ (siegelPoly_eval_zero U hB hdet) hfe
  refine ⟨hfe, hdeg, hlc, hsym, ?_, ?_⟩
  · exact fun k χ ↦ ikeda_integer_weight_integrality U.resCard_pos.ne' hdeg.le k χ
  · exact fun k χ hχ ↦ ikeda_integer_weight_reciprocity U.resCard_pos.ne' hfe k hχ

/-- Compatibility between the entire normalized Whittaker functional `Wstar` and the product
`siegelNormFactorS U n s 1 * localSiegelSeriesS ψ (B.map (algebraMap O_E E)) s 1` away from the
zeros of `siegelEulerFactorS U n s 1`. -/
theorem normalizedWhittaker_eq_siegelNormFactorS_mul (ψ : UnramifiedAddChar U) {n : ℕ}
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : hermDetInt U B ≠ 0)
    {Wstar : ℂ → ℂ}
    (hW : ∀ s : ℂ, Wstar s =
      ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((U.resCard : ℂ) ^ (-2 * s)))
    {s : ℂ} (hE : siegelEulerFactorS U n s 1 ≠ 0) :
    Wstar s = siegelNormFactorS U n s 1 * localSiegelSeriesS ψ (B.map (algebraMap O_E E)) s 1 := by
  rw [siegelNormFactorS_mul_localSiegelSeriesS ψ hB hdet hE, one_mul, hW s]

/-- **Central-point vanishing from the normalized Whittaker intertwining identity**: if
`γ * χ^d = -1` for `χ ∈ {1, -1}`, then `F_B(χ q^{-n}) = 0`. -/
theorem ikeda_central_vanishing_of_normalized_whittaker {n d : ℕ} {B : Matrix (Fin n) (Fin n) O_E}
    {γ : ℂ} {Wstar : ℂ → ℂ}
    (hW : ∀ s : ℂ, Wstar s =
      ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((U.resCard : ℂ) ^ (-2 * s)))
    (hinter : ∀ s : ℂ,
      Wstar ((n : ℂ) - s) = γ * ((U.resCard : ℂ) ^ ((n : ℂ) - 2 * s)) ^ (-(d : ℤ)) * Wstar s)
    {χ : ℤ} (hχ : χ = 1 ∨ χ = -1) (hsign : γ * (χ : ℂ) ^ d = -1) :
    ((siegelPoly U B).map (Int.castRingHom ℂ)).eval ((χ : ℂ) * (U.resCard : ℂ) ^ (-(n : ℤ))) =
      0 :=
  ikeda_central_vanishing U.resCard_pos.ne'
    (fun _ hz ↦ siegelPoly_funcEq_of_normalized_whittaker hW hinter hz) hχ hsign

end ShimuraAnalyticFactor

end UnitarySiegel
