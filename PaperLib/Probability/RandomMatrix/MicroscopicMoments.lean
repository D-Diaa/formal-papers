/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.MicroscopicCounting
public import PaperLib.Probability.RandomMatrix.MicroscopicDistortionNorm

import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration

/-!
# Operator-Norm Moments, Undercrowding Tails, and Bulk Singular-Value Moments

Building on `PaperLib.Probability.RandomMatrix.MicroscopicCounting` and
`PaperLib.Probability.RandomMatrix.MicroscopicDistortionNorm`, this module establishes:

1. **Under standard Lean axioms, operator-norm moments**:
   `ProbabilityTheory.HasSymmEntryLaw.integrable_l2_opNorm_rpow` and
   `ProbabilityTheory.HasSymmEntryLaw.integral_l2_opNorm_rpow_le` for all real $q > 0$.
2. **Microscopic undercrowding and complementary tails (`\label{cl:ESY-consequence}`,
   `\label{cl:ESY-other-direction}`)**:
   * standard Lean axioms `HasSymmEntryLaw.measureReal_singularValues_sub_ge_le` for
     $s k \ge C_{\mathrm{esy}} \max(1, \log n)$.
   * Conditional `HasMicroESYCounting.measureReal_singularValues_sub_ge_le`,
     `HasMicroESYCounting.measureReal_inv_singularValues_ge_le`,
     `HasMicroESYCounting.measureReal_singularValues_sub_le_le`, and
     `HasMicroESYCounting.measureReal_inv_singularValues_ge_four_sqrt_div_le`.
3. **Bulk and inverse singular-value moments (`\label{lem:upper-moments}`)**:
   * standard Lean axioms `HasSymmEntryLaw.integral_singularValues_sub_mul_div_rpow_le` on
     $C_{\mathrm{esy}} \max(1, \log n) \le k \le n$.
   * Full-range ($1 \le k \le n$) conditional
     `HasMicroESYCounting.integral_singularValues_sub_mul_div_rpow_le`,
     `HasSymmEntryLaw.integrable_inv_singularValues_rpow`, and
     `HasMicroESYCounting.integral_inv_singularValues_rpow_le`.
-/

public section
noncomputable section

open PaperLib.ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

section MomentsAndUndercrowding

open MeasureTheory TauCeti.Probability

private lemma matrix_inv_eq_zero_of_not_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : ¬ IsUnit M) : M⁻¹ = 0 := by
  have hdet : ¬ IsUnit M.det := fun hd ↦ h ((Matrix.isUnit_iff_isUnit_det M).mpr hd)
  rw [Matrix.inv_def, Ring.inverse_non_unit _ hdet, zero_smul]

private lemma HasSymmEntryLaw.hasSubexpTail_scaled_l2_opNorm {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 1 ≤ n) {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω}
    {B : ℝ} (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B) :
    HasSubexpTail (fun ω ↦ ((‖A ω‖ / (64 * B * Real.sqrt n) : ℝ) : ℂ)) P 2
      (2 * Real.exp 4) := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hB_pos : 0 < B := hμ.pos_bound
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hscale_pos : 0 < 64 * B * Real.sqrt n := by positivity
  refine (hasSubexpTail_def _ _ _ _).mpr ⟨two_pos, by positivity, fun u hu ↦ ?_⟩
  have hnormZ (ω : Ω) : ‖((‖A ω‖ / (64 * B * Real.sqrt n) : ℝ) : ℂ)‖ =
      ‖A ω‖ / (64 * B * Real.sqrt n) := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) hscale_pos.le)]
  by_cases hu2 : u ≤ 2
  · calc P.real {ω | u ≤ ‖((‖A ω‖ / (64 * B * Real.sqrt n) : ℝ) : ℂ)‖}
        ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp [Measure.real, measure_univ]
      _ ≤ 2 * Real.exp 4 * Real.exp (-(u ^ (2 : ℝ))) := by
          have hle4 : u ^ (2 : ℝ) ≤ 4 := by rw [Real.rpow_two]; nlinarith
          have h1 : (1 : ℝ) ≤ Real.exp 4 * Real.exp (-(u ^ (2 : ℝ))) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
          linarith [Real.exp_pos (-(u ^ (2 : ℝ)))]
  · push Not at hu2
    let t : ℝ := 32 * u
    have ht64 : 64 ≤ t := by dsimp only [t]; linarith
    have hsub : {ω | u ≤ ‖((‖A ω‖ / (64 * B * Real.sqrt n) : ℝ) : ℂ)‖} ⊆
        {ω | t * B * Real.sqrt n < ‖A ω‖} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, hnormZ] at hω
      have hge := (le_div_iff₀ hscale_pos).mp hω
      have hlt : t * B * Real.sqrt n < u * (64 * B * Real.sqrt n) := by
        dsimp only [t]; nlinarith [mul_pos hB_pos hsqrt_pos]
      exact hlt.trans_le hge
    refine (measureReal_mono hsub (measure_ne_top P _)).trans
      ((hA.measureReal_l2_opNorm_gt_le hμ ht64).trans ?_)
    have h1 : (n : ℝ) ≥ 1 := Nat.one_le_cast.mpr hn
    have hexp : -(1 / 1024 : ℝ) * t ^ 2 * (n : ℝ) ≤ -(u ^ (2 : ℝ)) := by
      have htu : (1 / 1024 : ℝ) * t ^ 2 = u ^ (2 : ℝ) := by
        dsimp only [t]; rw [Real.rpow_two]; ring
      rw [show -(1 / 1024 : ℝ) * t ^ 2 * (n : ℝ) = -(u ^ (2 : ℝ)) * (n : ℝ) by rw [← htu]; ring,
        Real.rpow_two]
      nlinarith [sq_nonneg u]
    calc 2 * Real.exp (-(1 / 1024 : ℝ) * t ^ 2 * (n : ℝ))
        ≤ 2 * Real.exp (-(u ^ (2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) zero_le_two
      _ = 2 * 1 * Real.exp (-(u ^ (2 : ℝ))) := by ring
      _ ≤ 2 * Real.exp 4 * Real.exp (-(u ^ (2 : ℝ))) := by
          gcongr; exact Real.one_le_exp (by norm_num)

/-- Under standard Lean axioms, integrability of `‖A‖^q` for `q > 0` when `A ∼ Sym_n(μ)` with `μ ∈
Γ_B`. -/
theorem HasSymmEntryLaw.integrable_l2_opNorm_rpow {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω} {B : ℝ}
    (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B) {q : ℝ} (hq : 0 < q) :
    Integrable (fun ω ↦ ‖A ω‖ ^ q) P := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hA0 (ω : Ω) : ‖A ω‖ ^ q = 0 := by
      rw [show A ω = 0 from Matrix.ext fun i _ ↦ Fin.elim0 i, norm_zero, Real.zero_rpow hq.ne']
    simp_rw [hA0]; exact integrable_zero _ _ _
  have hB_pos : 0 < B := hμ.pos_bound
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hscale_pos : 0 < 64 * B * Real.sqrt n := by positivity
  let Z : Ω → ℂ := fun ω ↦ ((‖A ω‖ / (64 * B * Real.sqrt n) : ℝ) : ℂ)
  have hZ_meas : AEMeasurable Z P :=
    (Complex.continuous_ofReal.measurable.comp
      ((Matrix.measurable_l2_opNorm.comp hA.measurable).div_const _)).aemeasurable
  have hmemLp :=
    (HasSymmEntryLaw.hasSubexpTail_scaled_l2_opNorm hn hA hμ).memLp_of_pos hZ_meas hq
  have hZ_int : Integrable (fun ω ↦ ‖Z ω‖ ^ q) P := by
    refine ⟨(hZ_meas.norm.pow_const q).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hl := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
      hZ_meas.aestronglyMeasurable).mp hmemLp.eLpNorm_lt_top
    simp only [ENNReal.toReal_ofReal hq.le] at hl
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q),
      ← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le] using hl
  have heq : (fun ω ↦ ‖A ω‖ ^ q) = fun ω ↦ (64 * B * Real.sqrt n) ^ q * ‖Z ω‖ ^ q := by
    ext ω
    simp only [Z, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) hscale_pos.le)]
    rw [Real.div_rpow (norm_nonneg _) hscale_pos.le, mul_div_cancel₀ _
      (Real.rpow_pos_of_pos hscale_pos q).ne']
  rw [heq]; exact hZ_int.const_mul _

/-- **Under standard Lean axioms, real-order operator-norm moment bound**: for `A ∼ Sym_n(μ)` with
`μ ∈ Γ_B` and
`q > 0`, `E[‖A‖_{op}^q] ≤ 2 exp(4) Γ(q/2 + 1) (64 B)^q n^{q/2}`. -/
theorem HasSymmEntryLaw.integral_l2_opNorm_rpow_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω} {B : ℝ}
    (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B) {q : ℝ} (hq : 0 < q) :
    ∫ ω, ‖A ω‖ ^ q ∂P ≤
      (2 * Real.exp 4 * Real.Gamma (q / 2 + 1) * (64 * B) ^ q) * (n : ℝ) ^ (q / 2) := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hA0 (ω : Ω) : ‖A ω‖ = 0 := by
      rw [show A ω = 0 from Matrix.ext fun i _ ↦ Fin.elim0 i, norm_zero]
    simp [hA0, Real.zero_rpow hq.ne', Real.zero_rpow (by positivity : q / 2 ≠ 0)]
  have hB_pos : 0 < B := hμ.pos_bound
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hscale_pos : 0 < 64 * B * Real.sqrt n := by positivity
  let Z : Ω → ℂ := fun ω ↦ ((‖A ω‖ / (64 * B * Real.sqrt n) : ℝ) : ℂ)
  have hZ_meas : AEMeasurable Z P :=
    (Complex.continuous_ofReal.measurable.comp
      ((Matrix.measurable_l2_opNorm.comp hA.measurable).div_const _)).aemeasurable
  have hmom :=
    (HasSymmEntryLaw.hasSubexpTail_scaled_l2_opNorm hn hA hμ).integral_norm_rpow_le hZ_meas hq
  have hZ_eq : ∫ ω, ‖Z ω‖ ^ q ∂P = ((64 * B * Real.sqrt n) ^ q)⁻¹ * ∫ ω, ‖A ω‖ ^ q ∂P := by
    have hfun : (fun ω ↦ ‖Z ω‖ ^ q) = fun ω ↦ ((64 * B * Real.sqrt n) ^ q)⁻¹ * ‖A ω‖ ^ q := by
      ext ω
      simp only [Z, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (norm_nonneg _) hscale_pos.le)]
      rw [Real.div_rpow (norm_nonneg _) hscale_pos.le, div_eq_inv_mul]
    rw [hfun, integral_const_mul]
  rw [hZ_eq] at hmom
  have hmul := (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hscale_pos q)).mp hmom
  refine hmul.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hn_pos.le, show (1 / 2 : ℝ) * q = q / 2 by ring]
  ring

private lemma singularValues_sub_ge_sub_esy {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) {s : ℝ} (hs : 4 ≤ s)
    (hsing : s * k / Real.sqrt n ≤ M.toEuclideanLin.singularValues (n - k)) :
    let t : ℝ := s * k / Real.sqrt n
    Real.pi⁻¹ < |(symmEigCount hM (-t) t : ℝ) / (Real.sqrt n * t) - 2 * Real.pi⁻¹| := by
  intro t
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le hk1 hkn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hcount : symmEigCount hM (-t) t < k :=
    symmEigCount_lt_of_le_singularValues hk1 hkn hM hsing
  have hnt : Real.sqrt n * t = s * k := by dsimp only [t]; rw [mul_div_cancel₀ _ hsqrt_pos.ne']
  have hratio : (symmEigCount hM (-t) t : ℝ) / (Real.sqrt n * t) < 1 / s := by
    rw [hnt]
    have hnum : (symmEigCount hM (-t) t : ℝ) < k := Nat.cast_lt.mpr hcount
    have h1 := div_lt_div_of_pos_right hnum (by positivity : 0 < s * k)
    rw [div_mul_cancel_right₀ hk_pos.ne'] at h1
    simpa only [one_div] using h1
  have hinv_pi : (1 : ℝ) / s < Real.pi⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by linarith) Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hdiff : Real.pi⁻¹ < 2 * Real.pi⁻¹ - (symmEigCount hM (-t) t : ℝ) / (Real.sqrt n * t) := by
    linarith
  exact hdiff.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)

/-- **Under standard Lean axioms, microscopic singular-value undercrowding tail
(`\label{cl:ESY-consequence}`)**
for $A \sim \mathrm{Sym}_n(\mu)$ ($\mu \in \Gamma_B$): whenever $1 \le k \le n$,
$s \ge \max(C_{\mathrm{esy}} \max(1, \log n) / k, 4)$, and $s k \le n$,
$\mathbb{P}(\sigma_{n-k}(A) \ge s k / \sqrt{n}) \le 2 \exp(-c_{\mathrm{esy}} s k)$. -/
theorem HasSymmEntryLaw.measureReal_singularValues_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    {μ : Measure ℝ} {P : Measure Ω} {B : ℝ} (hA : HasSymmEntryLaw A μ P)
    (hμ : IsSubgaussianUnitVar id μ B) {s : ℝ} (hs4 : 4 ≤ s)
    (hsk_lo : (80 * 480000000 * (300000 * 4 * 16416 * (32 * B ^ 2) ^ 2)) *
      max 1 (Real.log n) ≤ s * k)
    (hsk_hi : s * k ≤ n) :
    P.real {ω | s * k / Real.sqrt n ≤ (A ω).toEuclideanLin.singularValues (n - k)} ≤
      2 * Real.exp (-((2 * 480000000 * (300000 * 4 * 16416 * (32 * B ^ 2) ^ 2))⁻¹ * s * k)) := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let t : ℝ := s * k / Real.sqrt n
  have ht_lo : (80 * 480000000 * (300000 * 4 * 16416 * (32 * B ^ 2) ^ 2)) *
      max 1 (Real.log n) / Real.sqrt n ≤ t :=
    div_le_div_of_nonneg_right hsk_lo hsqrt_pos.le
  have ht_hi : t ≤ Real.sqrt n := by
    dsimp only [t]; rw [div_le_iff₀ hsqrt_pos, Real.mul_self_sqrt hn_pos.le]; exact hsk_hi
  have hsub : {ω | t ≤ (A ω).toEuclideanLin.singularValues (n - k)} ⊆
      {ω | Real.pi⁻¹ <
        |(symmEigCount (hA.isSymm ω) (-t) t : ℝ) / (Real.sqrt n * t) - 2 * Real.pi⁻¹|} :=
    fun ω hω ↦ singularValues_sub_ge_sub_esy hk1 hkn (hA.isSymm ω) hs4 hω
  have hbound := (measureReal_mono hsub (measure_ne_top P _)).trans
    (HasSymmEntryLaw.measureReal_esy_counting_gt_le hn1 hA hμ ht_lo ht_hi)
  refine hbound.trans_eq ?_
  congr 2; dsimp only [t]; field_simp [hsqrt_pos.ne']

/-- **Conditional microscopic singular-value undercrowding tail (`\label{cl:ESY-consequence}`)**
under `HasMicroESYCounting`: for $s \ge \max(C_{\mathrm{esy}}, 4)$, $1 \le k$, and $s k \le n$,
$\mathbb{P}(\sigma_{n-k}(A) \ge s k / \sqrt{n}) \le C_0 \exp(-c_1 \sqrt{s k})$. -/
theorem HasMicroESYCounting.measureReal_singularValues_sub_ge_le {n k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {A : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {C₀ C_esy c₁ : ℝ} (hESY : HasMicroESYCounting A P C₀ C_esy c₁)
    {s : ℝ} (hs : max C_esy 4 ≤ s) (hk1 : 1 ≤ k) (hsk : s * k ≤ n) :
    P.real {ω | s * k / Real.sqrt n ≤ (A ω).toEuclideanLin.singularValues (n - k)} ≤
      C₀ * Real.exp (-(c₁ * Real.sqrt (s * k))) := by
  have hs_esy : C_esy ≤ s := (le_max_left _ _).trans hs
  have hs4 : (4 : ℝ) ≤ s := (le_max_right _ _).trans hs
  have hk_real : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
  have hn_pos : (0 : ℝ) < n := by nlinarith
  have hkn : k ≤ n := by exact_mod_cast (by nlinarith : (k : ℝ) ≤ n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let t : ℝ := s * k / Real.sqrt n
  have ht_lo : C_esy / Real.sqrt n ≤ t :=
    div_le_div_of_nonneg_right (by nlinarith) hsqrt_pos.le
  have ht_hi : t ≤ Real.sqrt n := by
    dsimp only [t]; rw [div_le_iff₀ hsqrt_pos, Real.mul_self_sqrt hn_pos.le]; exact hsk
  have hsub : {ω | t ≤ (A ω).toEuclideanLin.singularValues (n - k)} ⊆
      {ω | Real.pi⁻¹ <
        |(symmEigCount (hESY.isSymm ω) (-t) t : ℝ) / (Real.sqrt n * t) - 2 * Real.pi⁻¹|} :=
    fun ω hω ↦ singularValues_sub_ge_sub_esy hk1 hkn (hESY.isSymm ω) hs4 hω
  have hbound := (measureReal_mono hsub (measure_ne_top P _)).trans (hESY.bound ht_lo ht_hi)
  have hexp_eq : (t ^ 2 * n) ^ ((1 : ℝ) / 4) = Real.sqrt (s * k) := by
    have hsq : t ^ 2 * n = (s * k) ^ (2 : ℝ) := by
      dsimp only [t]; rw [div_pow, Real.sq_sqrt hn_pos.le, div_mul_cancel₀ _ hn_pos.ne',
        Real.rpow_two]
    rw [hsq, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]; norm_num
  rwa [hexp_eq] at hbound

private lemma singularValues_sub_mul_div_ge_inv_singularValues {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Real.sqrt n / ((M⁻¹).toEuclideanLin.singularValues (k - 1) * k) ≤
      M.toEuclideanLin.singularValues (n - k) * Real.sqrt n / k := by
  by_cases hunit : IsUnit M
  · let i : Fin n := ⟨k - 1, by omega⟩
    have hinv_eq := Matrix.singularValues_inv_apply hunit i
    have hirev : (i.rev : ℕ) = n - k := by simp only [i, Fin.val_rev]; omega
    rw [show (k - 1 : ℕ) = (i : ℕ) from rfl, hinv_eq, hirev]
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
    have hpos : 0 < M.toEuclideanLin.singularValues (n - k) := by
      refine (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos _).mp (fun x y hxy ↦ ?_)
        (n - k) (by rw [finrank_euclideanSpace_fin]; omega)
      have hm := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ M⁻¹ *ᵥ v.ofLp) hxy
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec] at hm
      exact WithLp.ofLp_injective 2 hm
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp [hpos.ne', hk_ne]; exact le_rfl
  · have hinv0 : (M⁻¹).toEuclideanLin.singularValues (k - 1) = 0 := by
      rw [matrix_inv_eq_zero_of_not_isUnit hunit]
      exact le_antisymm ((Matrix.singularValues_le_l2_opNorm 0 ⟨k - 1, by omega⟩).trans_eq
        norm_zero) (LinearMap.singularValues_nonneg _ _)
    rw [hinv0, zero_mul, div_zero]
    exact div_nonneg (mul_nonneg (LinearMap.singularValues_nonneg _ _) (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)

/-- **Inverse singular-value lower tail (`\label{cl:ESY-consequence}`)**:
for $s \ge \max(C_{\mathrm{esy}}, 4)$, $1 \le k$, and $s k \le n$,
$\mathbb{P}(\sqrt{n} / (\sigma_{k-1}(A^{-1}) k) \ge s) \le C_0 \exp(-c_1 \sqrt{s k})$. -/
theorem HasMicroESYCounting.measureReal_inv_singularValues_ge_le {n k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {A : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {C₀ C_esy c₁ : ℝ} (hESY : HasMicroESYCounting A P C₀ C_esy c₁)
    {s : ℝ} (hs : max C_esy 4 ≤ s) (hk1 : 1 ≤ k) (hsk : s * k ≤ n) :
    P.real {ω | s ≤ Real.sqrt n / (((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) * k)} ≤
      C₀ * Real.exp (-(c₁ * Real.sqrt (s * k))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hs4 : (4 : ℝ) ≤ s := (le_max_right _ _).trans hs
  have hn_pos : (0 : ℝ) < n := by nlinarith
  have hkn : k ≤ n := by exact_mod_cast (by nlinarith : (k : ℝ) ≤ n)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsub : {ω | s ≤ Real.sqrt n / (((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) * k)} ⊆
      {ω | s * k / Real.sqrt n ≤ (A ω).toEuclideanLin.singularValues (n - k)} := by
    intro ω hω
    have h1 : s ≤ (A ω).toEuclideanLin.singularValues (n - k) * Real.sqrt n / k :=
      hω.trans (singularValues_sub_mul_div_ge_inv_singularValues hk1 hkn (A ω))
    rw [Set.mem_ofPred_eq, div_le_iff₀ hsqrt_pos]
    linarith [(le_div_iff₀ hk_pos).mp h1]
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (hESY.measureReal_singularValues_sub_ge_le hs hk1 hsk)

/-- **Complementary ESY tail (`\label{cl:ESY-other-direction}`)** for $1 \le k \le n$:
$\mathbb{P}(\sigma_{n-k}(A) \le k / (4 \sqrt{n})) \le
\max(C_0, 1) \exp(c_1 \sqrt{C_{\mathrm{esy}}}) \exp(-(c_1 / \sqrt{2}) \sqrt{k})$. -/
theorem HasMicroESYCounting.measureReal_singularValues_sub_le_le {n k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {A : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {C₀ C_esy c₁ : ℝ} (hESY : HasMicroESYCounting A P C₀ C_esy c₁)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    P.real {ω | (A ω).toEuclideanLin.singularValues (n - k) ≤ k / (4 * Real.sqrt n)} ≤
      (max C₀ 1 * Real.exp (c₁ * Real.sqrt C_esy)) *
        Real.exp (-(c₁ / Real.sqrt 2 * Real.sqrt k)) := by
  have hk_real : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  by_cases hbig : 2 * C_esy ≤ k
  · let t : ℝ := k / (2 * Real.sqrt n)
    have ht_lo : C_esy / Real.sqrt n ≤ t := by
      dsimp only [t]; rw [div_le_div_iff₀ hsqrt_pos (by positivity)]; nlinarith
    have ht_hi : t ≤ Real.sqrt n := by
      dsimp only [t]; rw [div_le_iff₀ (by positivity)]
      have hkn_r : (k : ℝ) ≤ n := Nat.cast_le.mpr hkn
      nlinarith [Real.mul_self_sqrt hn_pos.le]
    have hsub : {ω | (A ω).toEuclideanLin.singularValues (n - k) ≤ k / (4 * Real.sqrt n)} ⊆
        {ω | Real.pi⁻¹ <
          |(symmEigCount (hESY.isSymm ω) (-t) t : ℝ) / (Real.sqrt n * t) - 2 * Real.pi⁻¹|} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      have hsing_lt : (A ω).toEuclideanLin.singularValues (n - k) < t :=
        hω.trans_lt (div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith))
      have hcount := le_symmEigCount_of_singularValues_lt hk1 hkn (hESY.isSymm ω) hsing_lt
      have hnt : Real.sqrt n * t = (k : ℝ) / 2 := by dsimp only [t]; field_simp [hsqrt_pos.ne']
      have hratio : (2 : ℝ) ≤ (symmEigCount (hESY.isSymm ω) (-t) t : ℝ) / (Real.sqrt n * t) := by
        rw [hnt, le_div_iff₀ (by positivity)]; linarith [Nat.cast_le (α := ℝ).mpr hcount]
      have hpi3 : 3 * Real.pi⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one Real.pi_pos]; exact Real.pi_gt_three
      exact (by linarith : Real.pi⁻¹ < _ - 2 * Real.pi⁻¹).trans_le (le_abs_self _)
    have hbound := (measureReal_mono hsub (measure_ne_top P _)).trans (hESY.bound ht_lo ht_hi)
    have hexp_eq : (t ^ 2 * n) ^ ((1 : ℝ) / 4) = Real.sqrt k / Real.sqrt 2 := by
      have hsq : t ^ 2 * n = ((k : ℝ) / 2) ^ (2 : ℝ) := by
        dsimp only [t]; rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.rpow_two]
        field_simp [hn_pos.ne']
      rw [hsq, ← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow, Real.sqrt_div (Nat.cast_nonneg k)]
    rw [hexp_eq] at hbound
    calc P.real {ω | (A ω).toEuclideanLin.singularValues (n - k) ≤ k / (4 * Real.sqrt n)}
        ≤ C₀ * Real.exp (-(c₁ * (Real.sqrt k / Real.sqrt 2))) := hbound
      _ ≤ (max C₀ 1 * Real.exp (c₁ * Real.sqrt C_esy)) *
            Real.exp (-(c₁ / Real.sqrt 2 * Real.sqrt k)) := by
          rw [show c₁ * (Real.sqrt k / Real.sqrt 2) = c₁ / Real.sqrt 2 * Real.sqrt k by ring]
          gcongr
          calc C₀ ≤ max C₀ 1 := le_max_left _ _
            _ = max C₀ 1 * 1 := (mul_one _).symm
            _ ≤ max C₀ 1 * Real.exp (c₁ * Real.sqrt C_esy) := by
                gcongr; exact Real.one_le_exp (mul_nonneg hESY.hc₁.le (Real.sqrt_nonneg _))
  · push Not at hbig
    have h1 : P.real {ω | (A ω).toEuclideanLin.singularValues (n - k) ≤ k / (4 * Real.sqrt n)} ≤
        1 := (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq
      (by simp [Measure.real, measure_univ])
    have hexp : 1 ≤ Real.exp (c₁ * Real.sqrt C_esy) *
        Real.exp (-(c₁ / Real.sqrt 2 * Real.sqrt k)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hsqrt_le : Real.sqrt k ≤ Real.sqrt (2 * C_esy) := Real.sqrt_le_sqrt hbig.le
      rw [Real.sqrt_mul zero_le_two] at hsqrt_le
      have hle : c₁ / Real.sqrt 2 * Real.sqrt k ≤ c₁ * Real.sqrt C_esy := by
        calc c₁ / Real.sqrt 2 * Real.sqrt k
            ≤ c₁ / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt C_esy) := by
              gcongr; exact div_nonneg hESY.hc₁.le (Real.sqrt_nonneg _)
          _ = c₁ * Real.sqrt C_esy := by field_simp
      linarith
    have hmax : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
    calc P.real {ω | (A ω).toEuclideanLin.singularValues (n - k) ≤ k / (4 * Real.sqrt n)}
        ≤ 1 := h1
      _ ≤ max C₀ 1 * (Real.exp (c₁ * Real.sqrt C_esy) *
            Real.exp (-(c₁ / Real.sqrt 2 * Real.sqrt k))) := by
          nlinarith [Real.exp_pos (c₁ * Real.sqrt C_esy),
            Real.exp_pos (-(c₁ / Real.sqrt 2 * Real.sqrt k))]
      _ = _ := by ring

/-- Inverse-singular-value form of `\label{cl:ESY-other-direction}`: for $1 \le k \le n$,
$\mathbb{P}(\sigma_{k-1}(A^{-1}) \ge 4 \sqrt{n} / k) \le
\max(C_0, 1) \exp(c_1 \sqrt{C_{\mathrm{esy}}}) \exp(-(c_1 / \sqrt{2}) \sqrt{k})$. -/
theorem HasMicroESYCounting.measureReal_inv_singularValues_ge_four_sqrt_div_le {n k : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {C₀ C_esy c₁ : ℝ} (hESY : HasMicroESYCounting A P C₀ C_esy c₁)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    P.real {ω | 4 * Real.sqrt n / k ≤ ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1)} ≤
      (max C₀ 1 * Real.exp (c₁ * Real.sqrt C_esy)) *
        Real.exp (-(c₁ / Real.sqrt 2 * Real.sqrt k)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hsub : {ω | 4 * Real.sqrt n / k ≤ ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1)} ⊆
      {ω | (A ω).toEuclideanLin.singularValues (n - k) ≤ k / (4 * Real.sqrt n)} := by
    intro ω hω
    have hinv_pos : 0 < ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) :=
      lt_of_lt_of_le (by positivity) hω
    have h1 : (4 * Real.sqrt n / k) * (A ω).toEuclideanLin.singularValues (n - k) ≤
        ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) *
          (A ω).toEuclideanLin.singularValues (n - k) :=
      mul_le_mul_of_nonneg_right hω (LinearMap.singularValues_nonneg _ _)
    have h2 : ((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) *
        (A ω).toEuclideanLin.singularValues (n - k) = 1 := by
      have hunit : IsUnit (A ω) := by
        by_contra hnu
        rw [matrix_inv_eq_zero_of_not_isUnit hnu] at hinv_pos
        have h0 : ((0 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.singularValues (k - 1)) = 0 :=
          le_antisymm ((Matrix.singularValues_le_l2_opNorm 0 ⟨k - 1, by omega⟩).trans_eq
            norm_zero) (LinearMap.singularValues_nonneg _ _)
        linarith
      let i : Fin n := ⟨k - 1, by omega⟩
      have hirev : (i.rev : ℕ) = n - k := by simp only [i, Fin.val_rev]; omega
      rw [show (k - 1 : ℕ) = (i : ℕ) from rfl, Matrix.singularValues_inv_apply hunit i, hirev]
      have hpos_s : 0 < (A ω).toEuclideanLin.singularValues (n - k) := by
        by_contra hle; push Not at hle
        have h0 : (A ω).toEuclideanLin.singularValues (n - k) = 0 :=
          le_antisymm hle (LinearMap.singularValues_nonneg _ _)
        rw [show (k - 1 : ℕ) = (i : ℕ) from rfl, Matrix.singularValues_inv_apply hunit i, hirev,
          h0, inv_zero] at hinv_pos
        linarith
      exact inv_mul_cancel₀ hpos_s.ne'
    rw [h2] at h1
    have h1' : 4 * Real.sqrt n * (A ω).toEuclideanLin.singularValues (n - k) ≤ k := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos, one_mul] at h1; exact h1
    rw [Set.mem_ofPred_eq, le_div_iff₀ (by positivity)]
    linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (hESY.measureReal_singularValues_sub_le_le hk1 hkn)

/-- Subexponential tail suppression of polynomial growth: for `p : ℝ`, `c > 0`, and `x ≥ 1`,
`x^p * exp(-c * √x) ≤ (⌈2p⌉₊)! / c^{⌈2p⌉₊}`. -/
theorem rpow_mul_exp_neg_sqrt_le (p c : ℝ) (hc : 0 < c) {x : ℝ} (hx : 1 ≤ x) :
    x ^ p * Real.exp (-(c * Real.sqrt x)) ≤
      (Nat.ceil (2 * p)).factorial / c ^ (Nat.ceil (2 * p)) := by
  let m : ℕ := Nat.ceil (2 * p)
  have hm : 2 * p ≤ m := Nat.le_ceil (2 * p)
  have hx_rpow : x ^ p ≤ (Real.sqrt x) ^ m := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hfact := Real.pow_div_factorial_le_exp (c * Real.sqrt x) (by positivity) m
  have hexp : (Real.sqrt x) ^ m * Real.exp (-(c * Real.sqrt x)) ≤ (m.factorial : ℝ) / c ^ m := by
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hfact
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc m)]
    nlinarith [Real.exp_pos (c * Real.sqrt x)]
  exact (mul_le_mul_of_nonneg_right hx_rpow (Real.exp_pos _).le).trans hexp

private lemma integral_singularValues_sub_mul_div_rpow_le_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω} {B : ℝ}
    (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B)
    {p C C₀ c₁ : ℝ} (hp : 0 < p) (hC : 4 ≤ C) (hC₀ : 0 < C₀) (hc₁ : 0 < c₁)
    (htail : ∀ s : ℝ, C ≤ s → s * k ≤ n →
      P.real {ω | s * k / Real.sqrt n ≤ (A ω).toEuclideanLin.singularValues (n - k)} ≤
        C₀ * Real.exp (-(c₁ * Real.sqrt (s * k)))) :
    ∫ ω, ((A ω).toEuclideanLin.singularValues (n - k) * Real.sqrt n / k) ^ p ∂P ≤
      max (C ^ p * (2 * Real.exp 4 * Real.Gamma (p / 2 + 1) * (64 * B) ^ p))
        ((C ^ p + max C₀ (Real.exp (c₁ * Real.sqrt C)) * Real.Gamma (2 * p + 1) / c₁ ^ (2 * p)) +
          Real.sqrt (2 * Real.exp 4 * Real.Gamma (p + 1) * (64 * B) ^ (2 * p)) *
            Real.sqrt C₀ * ((Nat.ceil (2 * p)).factorial / (c₁ / 2) ^ (Nat.ceil (2 * p)))) := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hB_pos : 0 < B := hμ.pos_bound
  have hk_real : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hC_pos : 0 < C := by linarith
  let M1 : ℝ := 2 * Real.exp 4 * Real.Gamma (p / 2 + 1) * (64 * B) ^ p
  let M2 : ℝ := 2 * Real.exp 4 * Real.Gamma (p + 1) * (64 * B) ^ (2 * p)
  have hM2 : 0 ≤ M2 := by positivity
  let B₂ : ℝ := max C₀ (Real.exp (c₁ * Real.sqrt C))
  let m : ℕ := Nat.ceil (2 * p)
  let Y : Ω → ℝ := fun ω ↦ (A ω).toEuclideanLin.singularValues (n - k) * Real.sqrt n / k
  have hY_nn (ω : Ω) : 0 ≤ Y ω :=
    div_nonneg (mul_nonneg (LinearMap.singularValues_nonneg _ _) hsqrt_pos.le) (Nat.cast_nonneg _)
  have hY_meas : Measurable Y :=
    (((Matrix.measurable_singularValues_apply (n - k)).comp hA.measurable).mul measurable_const).div
      measurable_const
  have hY_le_op (ω : Ω) : Y ω ≤ Real.sqrt n * ‖A ω‖ / k := by
    have hsing : (A ω).toEuclideanLin.singularValues (n - k) ≤ ‖A ω‖ :=
      Matrix.singularValues_le_l2_opNorm (A ω) ⟨n - k, by omega⟩
    dsimp only [Y]; rw [mul_comm (Real.sqrt n) ‖A ω‖]; gcongr
  have hYp_int : Integrable (fun ω ↦ Y ω ^ p) P := by
    refine ((HasSymmEntryLaw.integrable_l2_opNorm_rpow hA hμ hp).const_mul
      ((Real.sqrt n / k) ^ p)).mono'
      (hY_meas.pow_const p).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hY_nn ω) p),
      ← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (hY_nn ω) ((hY_le_op ω).trans_eq (by ring)) hp.le
  by_cases hkn_C : (n : ℝ) < C * k
  · have hY_bd (ω : Ω) : Y ω ^ p ≤ (C / Real.sqrt n) ^ p * ‖A ω‖ ^ p := by
      have h1 : Y ω ≤ (C / Real.sqrt n) * ‖A ω‖ := by
        have hnk : (n : ℝ) / k ≤ C := (div_le_iff₀ hk_pos).mpr hkn_C.le
        have hrw : Real.sqrt n * ‖A ω‖ / k = ((n : ℝ) / k) / Real.sqrt n * ‖A ω‖ := by
          field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
        exact (hY_le_op ω).trans (by rw [hrw]; gcongr)
      calc Y ω ^ p ≤ ((C / Real.sqrt n) * ‖A ω‖) ^ p := Real.rpow_le_rpow (hY_nn ω) h1 hp.le
        _ = (C / Real.sqrt n) ^ p * ‖A ω‖ ^ p := Real.mul_rpow (by positivity) (norm_nonneg _)
    have hint_le : ∫ ω, Y ω ^ p ∂P ≤ (C / Real.sqrt n) ^ p * ∫ ω, ‖A ω‖ ^ p ∂P := by
      rw [← integral_const_mul]
      exact integral_mono hYp_int
        ((HasSymmEntryLaw.integrable_l2_opNorm_rpow hA hμ hp).const_mul _) hY_bd
    have hmul_le : (C / Real.sqrt n) ^ p * (M1 * (n : ℝ) ^ (p / 2)) = C ^ p * M1 := by
      rw [Real.div_rpow hC_pos.le hsqrt_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le,
        show (1 / 2 : ℝ) * p = p / 2 by ring]
      have hnp : (n : ℝ) ^ (p / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      field_simp [hnp]
    exact (hint_le.trans (mul_le_mul_of_nonneg_left
      (HasSymmEntryLaw.integral_l2_opNorm_rpow_le hA hμ hp)
      (by positivity))).trans_eq hmul_le |>.trans (le_max_left _ _)
  · push Not at hkn_C
    let Z₂ : Ω → ℝ := fun ω ↦ if C < Y ω ∧ Y ω ≤ (n : ℝ) / k then Y ω else 0
    let E₃ : Set Ω := {ω | (n : ℝ) / k < Y ω}
    have hZ₂_nn (ω : Ω) : 0 ≤ Z₂ ω := by dsimp only [Z₂]; split_ifs; exacts [hY_nn ω, le_rfl]
    have hZ₂_meas : Measurable Z₂ := hY_meas.ite ((measurableSet_lt measurable_const hY_meas).inter
      (measurableSet_le hY_meas measurable_const)) measurable_const
    have hE₃_meas : MeasurableSet E₃ := measurableSet_lt measurable_const hY_meas
    have hZ₂_int : Integrable (fun ω ↦ Z₂ ω ^ p) P :=
      hYp_int.mono' (hZ₂_meas.pow_const p).aestronglyMeasurable (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hZ₂_nn ω) p)]
        refine Real.rpow_le_rpow (hZ₂_nn ω) ?_ hp.le
        dsimp only [Z₂]; split_ifs; exacts [le_rfl, hY_nn ω])
    have hE₃_int : Integrable (E₃.indicator (fun ω ↦ Y ω ^ p)) P := hYp_int.indicator hE₃_meas
    have hsplit (ω : Ω) : Y ω ^ p ≤ C ^ p + Z₂ ω ^ p + E₃.indicator (fun ω ↦ Y ω ^ p) ω := by
      have h0a := Real.rpow_nonneg (hZ₂_nn ω) p
      have h0b : 0 ≤ E₃.indicator (fun ω ↦ Y ω ^ p) ω :=
        Set.indicator_nonneg (fun (x : Ω) _ ↦ Real.rpow_nonneg (hY_nn x) p) ω
      have hCp : 0 ≤ C ^ p := by positivity
      by_cases h1 : Y ω ≤ C
      · have := Real.rpow_le_rpow (hY_nn ω) h1 hp.le; linarith
      · push Not at h1
        by_cases h2 : Y ω ≤ (n : ℝ) / k
        · have hZ : Z₂ ω = Y ω := by
            dsimp only [Z₂]; split_ifs with hc; exacts [rfl, False.elim (hc ⟨h1, h2⟩)]
          rw [hZ]; linarith
        · push Not at h2; rw [Set.indicator_of_mem h2]; linarith
    have hint_split : ∫ ω, Y ω ^ p ∂P ≤
        C ^ p + (∫ ω, Z₂ ω ^ p ∂P) + ∫ ω, E₃.indicator (fun ω ↦ Y ω ^ p) ω ∂P := by
      have h1 := integral_mono hYp_int (((integrable_const (C ^ p)).add hZ₂_int).add hE₃_int) hsplit
      have hadd1 := integral_add ((integrable_const (C ^ p)).add hZ₂_int) hE₃_int
      have hadd2 := integral_add (integrable_const (C ^ p)) hZ₂_int
      simp only [Pi.add_apply, integral_const, smul_eq_mul, Measure.real, measure_univ,
        ENNReal.toReal_one, one_mul] at h1 hadd1 hadd2 ⊢
      linarith
    let W₂ : Ω → ℂ := fun ω ↦ ((c₁ ^ 2 * Z₂ ω : ℝ) : ℂ)
    have hW₂_meas : AEMeasurable W₂ P :=
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hZ₂_meas)).aemeasurable
    have hW₂_tail : HasSubexpTail W₂ P (1 / 2) B₂ := by
      refine (hasSubexpTail_def _ _ _ _).mpr ⟨by norm_num, by positivity, fun t ht ↦ ?_⟩
      have hnormW (ω : Ω) : ‖W₂ ω‖ = c₁ ^ 2 * Z₂ ω := by
        simp only [W₂, Complex.norm_real, Real.norm_eq_abs]
        exact abs_of_nonneg (mul_nonneg (sq_nonneg c₁) (hZ₂_nn ω))
      let s : ℝ := t / c₁ ^ 2
      have hsqrt_eq : c₁ * Real.sqrt s = t ^ ((1 : ℝ) / 2) := by
        dsimp only [s]; rw [Real.sqrt_div ht, Real.sqrt_sq hc₁.le, mul_div_cancel₀ _ hc₁.ne',
          Real.sqrt_eq_rpow]
      by_cases hsC : s ≤ C
      · calc P.real {ω | t ≤ ‖W₂ ω‖} ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
          _ = Real.exp (c₁ * Real.sqrt C) * Real.exp (-(c₁ * Real.sqrt C)) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]; simp [Measure.real, measure_univ]
          _ ≤ B₂ * Real.exp (-(t ^ ((1 : ℝ) / 2))) := by
              rw [← hsqrt_eq]
              exact mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (neg_le_neg
                (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsC) hc₁.le)))
                (Real.exp_pos _).le (by positivity)
      · push Not at hsC
        by_cases hsnk : s ≤ (n : ℝ) / k
        · have hsub : {ω | t ≤ ‖W₂ ω‖} ⊆
              {ω | s * k / Real.sqrt n ≤ (A ω).toEuclideanLin.singularValues (n - k)} := by
            intro ω hω; rw [Set.mem_ofPred_eq, hnormW] at hω
            have hsZ : s ≤ Z₂ ω := (div_le_iff₀' (sq_pos_of_pos hc₁)).mpr hω
            have hsY : s ≤ Y ω := by
              dsimp only [Z₂] at hsZ; split_ifs at hsZ; exacts [hsZ, by linarith]
            dsimp only [Y] at hsY; rw [Set.mem_ofPred_eq, div_le_iff₀ hsqrt_pos]
            have := (le_div_iff₀ hk_pos).mp hsY; linarith
          refine (measureReal_mono hsub (measure_ne_top P _)).trans
            ((htail s hsC.le ((le_div_iff₀ hk_pos).mp hsnk)).trans ?_)
          rw [← hsqrt_eq]
          have hsk_ge : s ≤ s * k := le_mul_of_one_le_right (div_nonneg ht (sq_nonneg _)) hk_real
          exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (neg_le_neg
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsk_ge) hc₁.le)))
            (Real.exp_pos _).le (by positivity)
        · push Not at hsnk
          have hempty : {ω | t ≤ ‖W₂ ω‖} = ∅ := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hnormW]
            have hZ_le : Z₂ ω ≤ (n : ℝ) / k := by
              dsimp only [Z₂]; split_ifs with hc; exacts [hc.2, by positivity]
            exact (lt_div_iff₀' (sq_pos_of_pos hc₁)).mp (hZ_le.trans_lt hsnk)
          rw [hempty, measureReal_empty]; positivity
    have hW₂_mom := hW₂_tail.integral_norm_rpow_le hW₂_meas hp
    have hW₂_eq : ∫ ω, ‖W₂ ω‖ ^ p ∂P = c₁ ^ (2 * p) * ∫ ω, Z₂ ω ^ p ∂P := by
      have hfun : (fun ω ↦ ‖W₂ ω‖ ^ p) = fun ω ↦ c₁ ^ (2 * p) * Z₂ ω ^ p := by
        ext ω; simp only [W₂, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (sq_nonneg c₁) (hZ₂_nn ω))]
        rw [Real.mul_rpow (sq_nonneg c₁) (hZ₂_nn ω), ← Real.rpow_natCast c₁ 2,
          ← Real.rpow_mul hc₁.le]; norm_num
      rw [hfun, integral_const_mul]
    rw [hW₂_eq, show p / ((1 : ℝ) / 2) + 1 = 2 * p + 1 by ring] at hW₂_mom
    have hZ₂_bound : ∫ ω, Z₂ ω ^ p ∂P ≤ B₂ * Real.Gamma (2 * p + 1) / c₁ ^ (2 * p) :=
      (le_div_iff₀' (Real.rpow_pos_of_pos hc₁ _)).mpr hW₂_mom
    have hE₃_prob : P.real E₃ ≤ C₀ * Real.exp (-(c₁ * Real.sqrt n)) := by
      have hsub : E₃ ⊆
          {ω | (n : ℝ) / Real.sqrt n ≤ (A ω).toEuclideanLin.singularValues (n - k)} := by
        intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢
        have h1 : (n : ℝ) / k ≤ Y ω := hω.le
        dsimp only [Y] at h1
        have h2 := (le_div_iff₀ hk_pos).mp h1
        rw [div_mul_cancel₀ _ hk_pos.ne'] at h2
        rw [div_le_iff₀ hsqrt_pos]; exact h2
      have hcon := htail ((n : ℝ) / k) ((le_div_iff₀ hk_pos).mpr hkn_C)
        (by rw [div_mul_cancel₀ _ hk_pos.ne'])
      rw [div_mul_cancel₀ _ hk_pos.ne'] at hcon
      exact (measureReal_mono hsub (measure_ne_top P _)).trans hcon
    have hE₃_bound : ∫ ω, E₃.indicator (fun ω ↦ Y ω ^ p) ω ∂P ≤
        Real.sqrt M2 * Real.sqrt C₀ * ((m.factorial : ℝ) / (c₁ / 2) ^ m) := by
      have hpt (ω : Ω) : ENNReal.ofReal (E₃.indicator (fun ω ↦ Y ω ^ p) ω) ≤
          ENNReal.ofReal ((n : ℝ) ^ (p / 2)) *
            (ENNReal.ofReal (‖A ω‖ ^ p) * E₃.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) := by
        by_cases hω : ω ∈ E₃
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, mul_one,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : Y ω ≤ Real.sqrt n * ‖A ω‖ :=
            (hY_le_op ω).trans (div_le_self (by positivity) hk_real)
          calc Y ω ^ p ≤ (Real.sqrt n * ‖A ω‖) ^ p := Real.rpow_le_rpow (hY_nn ω) h1 hp.le
            _ = (n : ℝ) ^ (p / 2) * ‖A ω‖ ^ p := by
                rw [Real.mul_rpow hsqrt_pos.le (norm_nonneg _), Real.sqrt_eq_rpow,
                  ← Real.rpow_mul hn_pos.le, show (1 / 2 : ℝ) * p = p / 2 by ring]
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, ENNReal.ofReal_zero,
            mul_zero, mul_zero]
      have hf_meas : Measurable (fun ω ↦ ENNReal.ofReal (‖A ω‖ ^ p)) :=
        ((Matrix.measurable_l2_opNorm.comp hA.measurable).pow_const p).ennreal_ofReal
      have hg_meas : Measurable (E₃.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞))) :=
        measurable_const.indicator hE₃_meas
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
        hf_meas.aemeasurable hg_meas.aemeasurable
      have hf2 : ∫⁻ ω, ENNReal.ofReal (‖A ω‖ ^ p) ^ (2 : ℝ) ∂P ≤
          ENNReal.ofReal (M2 * (n : ℝ) ^ p) := by
        have hfun : (fun ω ↦ ENNReal.ofReal (‖A ω‖ ^ p) ^ (2 : ℝ)) =
            fun ω ↦ ENNReal.ofReal (‖A ω‖ ^ (2 * p)) := by
          ext ω; rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.rpow_nonneg (norm_nonneg _) p) 2,
            ← Real.rpow_natCast (_ ^ p) 2, ← Real.rpow_mul (norm_nonneg _),
            show p * ((2 : ℕ) : ℝ) = 2 * p by push_cast; ring]
        rw [hfun, ← ofReal_integral_eq_lintegral_ofReal
          (HasSymmEntryLaw.integrable_l2_opNorm_rpow hA hμ (by positivity))
          (ae_of_all P fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        exact ENNReal.ofReal_le_ofReal (by
          simpa [show (2 * p) / 2 = p by ring] using
            HasSymmEntryLaw.integral_l2_opNorm_rpow_le hA hμ (q := 2 * p) (by positivity))
      have hg2 : ∫⁻ ω, (E₃.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ω) ^ (2 : ℝ) ∂P ≤
          ENNReal.ofReal (C₀ * Real.exp (-(c₁ * Real.sqrt n))) := by
        have hfun : (fun ω ↦ (E₃.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ω) ^ (2 : ℝ)) =
            E₃.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext ω; by_cases hω : ω ∈ E₃ <;> simp [hω]
        rw [hfun, lintegral_indicator hE₃_meas, setLIntegral_const, one_mul,
          ← ENNReal.ofReal_toReal (measure_ne_top P E₃)]
        exact ENNReal.ofReal_le_ofReal hE₃_prob
      have hprod_nn : 0 ≤ Real.sqrt (M2 * (n : ℝ) ^ p) *
          Real.sqrt (C₀ * Real.exp (-(c₁ * Real.sqrt n))) * (n : ℝ) ^ (p / 2) := by positivity
      have hlint : ∫⁻ ω, ENNReal.ofReal (E₃.indicator (fun ω ↦ Y ω ^ p) ω) ∂P ≤
          ENNReal.ofReal (Real.sqrt (M2 * (n : ℝ) ^ p) *
            Real.sqrt (C₀ * Real.exp (-(c₁ * Real.sqrt n))) * (n : ℝ) ^ (p / 2)) := by
        calc ∫⁻ ω, ENNReal.ofReal (E₃.indicator (fun ω ↦ Y ω ^ p) ω) ∂P
            ≤ ∫⁻ ω, ENNReal.ofReal ((n : ℝ) ^ (p / 2)) *
                (ENNReal.ofReal (‖A ω‖ ^ p) * E₃.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂P :=
              lintegral_mono hpt
          _ = ENNReal.ofReal ((n : ℝ) ^ (p / 2)) *
                ∫⁻ ω, ENNReal.ofReal (‖A ω‖ ^ p) * E₃.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P :=
              lintegral_const_mul _ (hf_meas.mul hg_meas)
          _ ≤ ENNReal.ofReal ((n : ℝ) ^ (p / 2)) *
                ((∫⁻ ω, ENNReal.ofReal (‖A ω‖ ^ p) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
                  (∫⁻ ω, (E₃.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞)) ω) ^ (2 : ℝ) ∂P) ^
                    (1 / 2 : ℝ)) := by gcongr; exact hholder
          _ ≤ ENNReal.ofReal ((n : ℝ) ^ (p / 2)) *
                ((ENNReal.ofReal (M2 * (n : ℝ) ^ p)) ^ (1 / 2 : ℝ) *
                  (ENNReal.ofReal (C₀ * Real.exp (-(c₁ * Real.sqrt n)))) ^ (1 / 2 : ℝ)) := by gcongr
          _ = ENNReal.ofReal (Real.sqrt (M2 * (n : ℝ) ^ p) *
                Real.sqrt (C₀ * Real.exp (-(c₁ * Real.sqrt n))) * (n : ℝ) ^ (p / 2)) := by
              have hr1 : (ENNReal.ofReal (M2 * (n : ℝ) ^ p)) ^ (1 / 2 : ℝ) =
                  ENNReal.ofReal (Real.sqrt (M2 * (n : ℝ) ^ p)) := by
                rw [Real.sqrt_eq_rpow,
                  ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
              have hr2 : (ENNReal.ofReal (C₀ * Real.exp (-(c₁ * Real.sqrt n)))) ^ (1 / 2 : ℝ) =
                  ENNReal.ofReal (Real.sqrt (C₀ * Real.exp (-(c₁ * Real.sqrt n)))) := by
                rw [Real.sqrt_eq_rpow (C₀ * _),
                  ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
              rw [hr1, hr2, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
                ← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _)]; congr 1; ring
      have hreal : ∫ ω, E₃.indicator (fun ω ↦ Y ω ^ p) ω ∂P ≤
          Real.sqrt (M2 * (n : ℝ) ^ p) *
            Real.sqrt (C₀ * Real.exp (-(c₁ * Real.sqrt n))) * (n : ℝ) ^ (p / 2) := by
        rw [integral_eq_lintegral_of_nonneg_ae
          (ae_of_all P fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (hY_nn _) p) _)
          hE₃_int.aestronglyMeasurable]
        simpa [ENNReal.toReal_ofReal hprod_nn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
      have hsqrt_prod : Real.sqrt (M2 * (n : ℝ) ^ p) *
            Real.sqrt (C₀ * Real.exp (-(c₁ * Real.sqrt n))) * (n : ℝ) ^ (p / 2) =
          Real.sqrt M2 * Real.sqrt C₀ *
            ((n : ℝ) ^ p * Real.exp (-((c₁ / 2) * Real.sqrt n))) := by
        rw [Real.sqrt_mul hM2, Real.sqrt_mul hC₀.le, Real.sqrt_eq_rpow ((n : ℝ) ^ p),
          ← Real.rpow_mul hn_pos.le, show p * (1 / 2 : ℝ) = p / 2 by ring,
          Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
        have hnp : (n : ℝ) ^ (p / 2) * (n : ℝ) ^ (p / 2) = (n : ℝ) ^ p := by
          rw [← Real.rpow_add hn_pos]; ring_nf
        rw [show -(c₁ * Real.sqrt n) * (1 / 2 : ℝ) = -((c₁ / 2) * Real.sqrt n) by ring]
        calc Real.sqrt M2 * (n : ℝ) ^ (p / 2) *
              (Real.sqrt C₀ * Real.exp (-((c₁ / 2) * Real.sqrt n))) * (n : ℝ) ^ (p / 2)
            = Real.sqrt M2 * Real.sqrt C₀ * (((n : ℝ) ^ (p / 2) * (n : ℝ) ^ (p / 2)) *
                Real.exp (-((c₁ / 2) * Real.sqrt n))) := by ring
          _ = _ := by rw [hnp]
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (hk1.trans hkn)
      calc ∫ ω, E₃.indicator (fun ω ↦ Y ω ^ p) ω ∂P
          ≤ Real.sqrt M2 * Real.sqrt C₀ * ((n : ℝ) ^ p * Real.exp (-((c₁ / 2) * Real.sqrt n))) :=
            hreal.trans_eq hsqrt_prod
        _ ≤ Real.sqrt M2 * Real.sqrt C₀ * ((m.factorial : ℝ) / (c₁ / 2) ^ m) := by
            gcongr; exact rpow_mul_exp_neg_sqrt_le p (c₁ / 2) (by positivity) hn1
    calc ∫ ω, Y ω ^ p ∂P
        ≤ C ^ p + (∫ ω, Z₂ ω ^ p ∂P) + ∫ ω, E₃.indicator (fun ω ↦ Y ω ^ p) ω ∂P := hint_split
      _ ≤ (C ^ p + B₂ * Real.Gamma (2 * p + 1) / c₁ ^ (2 * p)) +
            Real.sqrt M2 * Real.sqrt C₀ * ((m.factorial : ℝ) / (c₁ / 2) ^ m) := by
          linarith [hZ₂_bound, hE₃_bound]
      _ ≤ _ := le_max_right _ _

/-- **Under standard Lean axioms, bulk singular-value moment bound** (`C_esy max(1, log n) ≤ k ≤
n`):
for $A \sim \mathrm{Sym}_n(\mu)$ ($\mu \in \Gamma_B$) and $p > 0$,
$\mathbb{E}[(\sigma_{n-k}(A) \sqrt{n} / k)^p] \le C_{B,p}$ uniformly in $n$ and $k$. -/
theorem HasSymmEntryLaw.integral_singularValues_sub_mul_div_rpow_le {B p : ℝ} (hp : 0 < p) :
    ∃ C_p > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ},
      1 ≤ k → k ≤ n →
      (80 * 480000000 * (300000 * 4 * 16416 * (32 * B ^ 2) ^ 2)) * max 1 (Real.log n) ≤ k →
      ∀ {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
      ∫ ω, ((A ω).toEuclideanLin.singularValues (n - k) * Real.sqrt n / k) ^ p ∂P ≤ C_p := by
  by_cases hB : 0 < B
  · let C_boot : ℝ := 300000 * 4 * 16416 * (32 * B ^ 2) ^ 2
    let c_esy : ℝ := (2 * 480000000 * C_boot)⁻¹
    have hc_pos : 0 < c_esy := by dsimp only [c_esy, C_boot]; positivity
    refine ⟨max ((4 : ℝ) ^ p * (2 * Real.exp 4 * Real.Gamma (p / 2 + 1) * (64 * B) ^ p))
        (((4 : ℝ) ^ p + max (2 : ℝ) (Real.exp (c_esy * Real.sqrt 4)) *
          Real.Gamma (2 * p + 1) / c_esy ^ (2 * p)) +
          Real.sqrt (2 * Real.exp 4 * Real.Gamma (p + 1) * (64 * B) ^ (2 * p)) *
            Real.sqrt 2 * ((Nat.ceil (2 * p)).factorial / (c_esy / 2) ^ (Nat.ceil (2 * p)))) + 1,
      by positivity, fun {Ω} _ {n k} hk1 hkn hk_log {A μ P} hA hμ ↦ ?_⟩
    refine (integral_singularValues_sub_mul_div_rpow_le_of_tail hk1 hkn hA hμ hp (C := 4)
      (C₀ := 2) (c₁ := c_esy) le_rfl two_pos hc_pos fun s hs4 hsk ↦ ?_).trans (by linarith)
    have hsk_lo : (80 * 480000000 * C_boot) * max 1 (Real.log n) ≤ s * k := by
      have : 0 ≤ (80 * 480000000 * C_boot) * max 1 (Real.log n) := by
        dsimp only [C_boot]; positivity
      nlinarith [hk_log]
    refine (HasSymmEntryLaw.measureReal_singularValues_sub_ge_le hk1 hkn hA hμ hs4 hsk_lo
      hsk).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) zero_le_two
    have hsk1 : (1 : ℝ) ≤ s * k := by nlinarith [(Nat.one_le_cast (α := ℝ)).mpr hk1]
    have hsq : Real.sqrt (s * k) ≤ s * k := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    calc c_esy * Real.sqrt (s * k) ≤ c_esy * (s * k) := mul_le_mul_of_nonneg_left hsq hc_pos.le
      _ = c_esy * s * k := by ring
  · exact ⟨1, one_pos, fun {_} _ {_ _} _ _ _ {_ _ _} _ hμ ↦ absurd hμ.pos_bound hB⟩

/-- **Conditional bulk singular-value moment bound** (`1 ≤ k ≤ n`) under `HasMicroESYCounting`. -/
theorem HasMicroESYCounting.integral_singularValues_sub_mul_div_rpow_le {B p C₀ C_esy c₁ : ℝ}
    (hp : 0 < p) (hC₀ : 0 < C₀) (hC_esy : 0 < C_esy) (hc₁ : 0 < c₁) :
    ∃ C_p > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ},
      1 ≤ k → k ≤ n →
      ∀ {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
      HasMicroESYCounting A P C₀ C_esy c₁ →
      ∫ ω, ((A ω).toEuclideanLin.singularValues (n - k) * Real.sqrt n / k) ^ p ∂P ≤ C_p := by
  by_cases hB : 0 < B
  · let C : ℝ := max C_esy 4
    refine ⟨max (C ^ p * (2 * Real.exp 4 * Real.Gamma (p / 2 + 1) * (64 * B) ^ p))
        ((C ^ p + max C₀ (Real.exp (c₁ * Real.sqrt C)) * Real.Gamma (2 * p + 1) / c₁ ^ (2 * p)) +
          Real.sqrt (2 * Real.exp 4 * Real.Gamma (p + 1) * (64 * B) ^ (2 * p)) *
            Real.sqrt C₀ * ((Nat.ceil (2 * p)).factorial / (c₁ / 2) ^ (Nat.ceil (2 * p)))) + 1,
      by positivity, fun {Ω} _ {n k} hk1 hkn {A μ P} hA hμ hESY ↦ ?_⟩
    have : IsProbabilityMeasure P := hA.isProbabilityMeasure
    exact (integral_singularValues_sub_mul_div_rpow_le_of_tail hk1 hkn hA hμ hp (C := C)
      (C₀ := C₀) (c₁ := c₁) (le_max_right _ _) hC₀ hc₁ fun s hs hsk ↦
        hESY.measureReal_singularValues_sub_ge_le hs hk1 hsk).trans (by linarith)
  · exact ⟨1, one_pos, fun {_} _ {_ _} _ _ {_ _ _} _ hμ _ ↦ absurd hμ.pos_bound hB⟩

/-- Under standard Lean axioms, integrability of `(√n / (σ_{k-1}(A⁻¹) * k)) ^ p` for $1 \le k \le
n$ and $p > 0$. -/
theorem HasSymmEntryLaw.integrable_inv_singularValues_rpow {Ω : Type*} [MeasurableSpace Ω]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ}
    {P : Measure Ω} {B p : ℝ} (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B)
    (hp : 0 < p) :
    Integrable (fun ω ↦ (Real.sqrt n / (((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) * k)) ^ p)
      P := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  let f : Ω → ℝ := fun ω ↦
    (Real.sqrt n / (((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) * k)) ^ p
  let g : Ω → ℝ := fun ω ↦ ((A ω).toEuclideanLin.singularValues (n - k) * Real.sqrt n / k) ^ p
  have hf_meas : Measurable f :=
    (measurable_const.div (((Matrix.measurable_singularValues_apply (k - 1)).comp
      (Matrix.measurable_inv.comp hA.measurable)).mul measurable_const)).pow_const p
  have hg_meas : Measurable g :=
    ((((Matrix.measurable_singularValues_apply (n - k)).comp hA.measurable).mul
      measurable_const).div measurable_const).pow_const p
  have hle (ω : Ω) : f ω ≤ g ω := Real.rpow_le_rpow
    (div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (LinearMap.singularValues_nonneg _ _)
      (Nat.cast_nonneg _))) (singularValues_sub_mul_div_ge_inv_singularValues hk1 hkn (A ω)) hp.le
  have hg_int : Integrable g P := by
    refine ((HasSymmEntryLaw.integrable_l2_opNorm_rpow hA hμ hp).const_mul
      ((Real.sqrt n / k) ^ p)).mono'
      hg_meas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    have hgnn : 0 ≤ g ω := Real.rpow_nonneg (div_nonneg (mul_nonneg
      (LinearMap.singularValues_nonneg _ _) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)) p
    rw [Real.norm_eq_abs, abs_of_nonneg hgnn, ← Real.mul_rpow (by positivity) (norm_nonneg _)]
    refine Real.rpow_le_rpow (div_nonneg (mul_nonneg (LinearMap.singularValues_nonneg _ _)
      (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)) ?_ hp.le
    have hs := Matrix.singularValues_le_l2_opNorm (A ω) ⟨n - k, by omega⟩
    calc (A ω).toEuclideanLin.singularValues (n - k) * Real.sqrt n / k
        ≤ ‖A ω‖ * Real.sqrt n / k := by gcongr
      _ = (Real.sqrt n / k) * ‖A ω‖ := by ring
  exact hg_int.mono' hf_meas.aestronglyMeasurable (ae_of_all P fun ω ↦ by
    have hfnn : 0 ≤ f ω := Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (LinearMap.singularValues_nonneg _ _) (Nat.cast_nonneg _))) p
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]; exact hle ω)

/-- **Boundedness of bulk inverse-singular-value moments (`\label{lem:upper-moments}`,
`\label{thm:rmt-microscopic-distortion}`(ii))**: for $p > 0$ and
$B, C_0, C_{\mathrm{esy}}, c_1 > 0$, there exists $C_p > 0$ (independent of $n$ and $k$) such that
for every $A \sim \mathrm{Sym}_n(\mu)$ ($\mu \in \Gamma_B$) satisfying `HasMicroESYCounting` and
all $1 \le k \le n$, $\mathbb{E}[(\sqrt{n} / (\sigma_{k-1}(A^{-1}) k))^p] \le C_p$. -/
theorem HasMicroESYCounting.integral_inv_singularValues_rpow_le {B p C₀ C_esy c₁ : ℝ}
    (hp : 0 < p) (hC₀ : 0 < C₀) (hC_esy : 0 < C_esy) (hc₁ : 0 < c₁) :
    ∃ C_p > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ},
      1 ≤ k → k ≤ n →
      ∀ {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω},
      HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
      HasMicroESYCounting A P C₀ C_esy c₁ →
      ∫ ω, (Real.sqrt n / (((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) * k)) ^ p ∂P ≤ C_p := by
  obtain ⟨C_p, hC_p_pos, hbd⟩ :=
    HasMicroESYCounting.integral_singularValues_sub_mul_div_rpow_le (B := B) hp hC₀ hC_esy hc₁
  refine ⟨C_p, hC_p_pos, fun {Ω} _ {n k} hk1 hkn {A μ P} hA hμ hESY ↦ ?_⟩
  let g : _ → ℝ := fun ω ↦ ((A ω).toEuclideanLin.singularValues (n - k) * Real.sqrt n / k) ^ p
  have hg_meas : Measurable g :=
    ((((Matrix.measurable_singularValues_apply (n - k)).comp hA.measurable).mul
      measurable_const).div measurable_const).pow_const p
  have hle (ω : _) : (Real.sqrt n / (((A ω)⁻¹).toEuclideanLin.singularValues (k - 1) * k)) ^ p ≤
      g ω := Real.rpow_le_rpow
    (div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (LinearMap.singularValues_nonneg _ _)
      (Nat.cast_nonneg _))) (singularValues_sub_mul_div_ge_inv_singularValues hk1 hkn (A ω)) hp.le
  have hg_int : Integrable g P := by
    have : IsProbabilityMeasure P := hA.isProbabilityMeasure
    refine ((HasSymmEntryLaw.integrable_l2_opNorm_rpow hA hμ hp).const_mul
      ((Real.sqrt n / k) ^ p)).mono'
      hg_meas.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    have hgnn : 0 ≤ g ω := Real.rpow_nonneg (div_nonneg (mul_nonneg
      (LinearMap.singularValues_nonneg _ _) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)) p
    rw [Real.norm_eq_abs, abs_of_nonneg hgnn, ← Real.mul_rpow (by positivity) (norm_nonneg _)]
    refine Real.rpow_le_rpow (div_nonneg (mul_nonneg (LinearMap.singularValues_nonneg _ _)
      (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)) ?_ hp.le
    have hs := Matrix.singularValues_le_l2_opNorm (A ω) ⟨n - k, by omega⟩
    calc (A ω).toEuclideanLin.singularValues (n - k) * Real.sqrt n / k
        ≤ ‖A ω‖ * Real.sqrt n / k := by gcongr
      _ = (Real.sqrt n / k) * ‖A ω‖ := by ring
  exact (integral_mono (HasSymmEntryLaw.integrable_inv_singularValues_rpow hk1 hkn hA hμ hp)
    hg_int hle).trans (hbd hk1 hkn hA hμ hESY)

end MomentsAndUndercrowding

end ProbabilityTheory
