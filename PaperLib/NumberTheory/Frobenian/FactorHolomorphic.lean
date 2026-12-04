module

public import PaperLib.NumberTheory.Frobenian.ModelAlgebra
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Separation.Hausdorff

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ConvexityBound
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ZeroDetector
import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation
import PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic

/-!
# Single-Factor Holomorphic Logarithms and Borel–Carathéodory Bounds

This module constructs a global holomorphic branch of the Euler-product logarithm for an individual
weighted primitive ray-class factor `F : NumberTheory.RayClassPowerFactor` on a star-convex
zero-free neighborhood of the half-plane $\mathrm{Re}(s) \ge 1$, proves its regularized limit at
$s = 1$, and establishes Borel–Carathéodory $O(\log(T + 3))$ growth bounds inside the zero-free
strip:

* **Regularized Euler-logarithm constant (`NumberTheory.factorLogAtOne`)**: extracts the
  $s \to 1^+$ limit of `factorEulerLog F s + 1_{\chi_F = 1} \log(s - 1)`.
* **Single-factor holomorphic logarithm (`NumberTheory.exists_factor_holomorphic_log`)**:
  constructs $h_F$ holomorphic on
  $\Omega_F = \{s \in \mathbb{C} : \mathrm{Re}(s) > 1 - \eta_F(\mathrm{Im}(s))\}$
  agreeing with `factorEulerLog F s + 1_{\chi_F = 1} \log(s - 1)` on $\mathrm{Re}(s) > 1$, taking
  value `factorLogAtOne F` at $s = 1$, and satisfying $\|h_F(s)\| \le C_F \log(T + 3)$ for
  $1 - \eta_F(2T)/2 \le \mathrm{Re}(s) \le 2$ and $|\mathrm{Im}(s)| \le T$.

## Main declarations

- `NumberTheory.factorLogAtOne`
- `NumberTheory.exists_factor_holomorphic_log`
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField Set Topology
open PaperLib.LSeries TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators NumberField

namespace NumberTheory

/-! ### Regularized Euler-Product Logarithm at `s = 1` -/

/-- The regularized $s \to 1^+$ value of `factorEulerLog F s + 1_{\chi_F = 1} \log(s - 1)`. -/
@[expose] def factorLogAtOne (F : RayClassPowerFactor) : ℂ :=
  limUnder (𝓝[>] (1 : ℝ)) fun σ : ℝ ↦
    @ite ℂ (F.char.character = 1) (Classical.propDecidable _)
      (Complex.log ((σ : ℂ) - 1) + factorEulerLog F σ)
      (factorEulerLog F σ)

/-- Definitional formula for `NumberTheory.factorLogAtOne`. -/
theorem factorLogAtOne_def (F : RayClassPowerFactor) :
    factorLogAtOne F =
      limUnder (𝓝[>] (1 : ℝ)) fun σ : ℝ ↦
        @ite ℂ (F.char.character = 1) (Classical.propDecidable _)
          (Complex.log ((σ : ℂ) - 1) + factorEulerLog F σ)
          (factorEulerLog F σ) :=
  rfl

/-! ### Half-Plane Bounds and Holomorphic Logarithms for Individual Factors -/

private lemma rayClass_heckeTateDataSpec {K : Type} [Field K] [NumberField K]
    (χ : PrimitiveRayClassCharacter K) :
    HeckeTateDataSpec K χ (rayClassLFunctionData χ) := by
  refine ⟨rayClassLFunctionData_degree χ, rayClassLFunctionData_conductor χ,
    rayClassLFunctionData_coeff χ,
    fun μ hμ ↦ by simp only [rayClassLFunctionData_gammaR, Multiset.mem_add,
      Multiset.mem_replicate] at hμ; rcases hμ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp,
    fun ν hν ↦ by
      simp only [rayClassLFunctionData_gammaC, Multiset.mem_replicate] at hν
      exact hν.2,
    fun hne ↦ by simp [(primitive_character_eq_one_iff χ).not.mp hne],
    fun heq ↦ by simp [(primitive_character_eq_one_iff χ).mp heq],
    rayClassLFunctionData_hasDirichletAgreement χ,
    rayClassLFunctionData_hasMeromorphicContinuation χ,
    rayClassLFunctionData_hasFunctionalEquation χ,
    rayClassLFunctionData_isFiniteOrder χ,
    fun hne ↦ differentiable_rayClassLFunctionData_lFunction hne,
    fun heq s hs ↦ ?_⟩
  have h1 : χ = 1 := (primitive_character_eq_one_iff χ).mp heq
  subst h1
  exact analyticAt_rayClassLFunctionData_lFunction_one hs

private lemma exp_factorEulerLog_eq_heckeLFunctionC (F : RayClassPowerFactor) {s : ℂ}
    (hs : 1 < s.re) :
    Complex.exp (factorEulerLog F s) = heckeLFunctionC F.char.character s := by
  have hw : ∀ P : HeightOneSpectrum (𝓞 F.FieldType),
      ‖F.char.character.toMultiplicativeIdealWeight P.asIdeal‖ ≤ 1 := by
    intro P
    have h := F.char.character.toUnitaryIdealWeight.norm_le_one P.asIdeal
    rwa [RayClassCharacter.val_toUnitaryIdealWeight] at h
  have h1 := LSeries_idealBinomPowPushdown_eq_exp
    F.char.character.toMultiplicativeIdealWeight hw 1 hs
  rw [one_mul, ← factorEulerLog_def] at h1
  rw [← h1, heckeLFunctionC_eq_LSeries F.char.character hs]
  congr 1
  funext n
  rw [idealBinomPowPushdown_def, idealBinomPow_one_exp,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
    RayClassCharacter.val_toUnitaryIdealWeight]

private lemma dedekindZetaC_eq_heckeLFunctionC_one (K : Type) [Field K] [NumberField K] :
    dedekindZetaC K = heckeLFunctionC (1 : PrimitiveRayClassCharacter K).character := by
  rw [dedekindZetaC_def, heckeLFunctionC_def, PrimitiveRayClassCharacter.character_one,
    RayClassCharacter.toUnitaryIdealWeight_one_modulus_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
  congr 1
  funext s
  exact TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s

private lemma exists_norm_dedekindZetaC_mul_sub_one_le (K : Type) [Field K] [NumberField K] :
    ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ‖dedekindZetaC K ((1 + ε : ℝ) : ℂ)‖ ≤ C / ε := by
  obtain ⟨C₁, hC₁, hdir⟩ := norm_LSeries_unitary_le_exp_finrank
  have hconv := hecke_strip_convexity_of_tate
    (rayClass_heckeTateDataSpec (1 : PrimitiveRayClassCharacter K))
    hC₁ (fun w {s} hs ↦ hdir K w hs)
  obtain ⟨H, hH_diff, hH_eq⟩ := hconv.2.1 PrimitiveRayClassCharacter.character_one
  have hcompact : IsCompact (Metric.closedBall (1 : ℂ) 1) := isCompact_closedBall 1 1
  have hcont : Continuous fun z : ℂ ↦ (z - 1) * H z + (NumberField.dedekindZeta_residue K : ℂ) :=
    ((continuous_id.sub continuous_const).mul hH_diff.continuous).add continuous_const
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 0 + 1, by positivity, fun ε hε0 hε1 ↦ ?_⟩
  set s : ℂ := ((1 + ε : ℝ) : ℂ)
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
    linarith
  have hs_mem : s ∈ Metric.closedBall (1 : ℂ) 1 := by
    simp only [Metric.mem_closedBall, dist_eq_norm, s]
    have hsub : ((1 + ε : ℝ) : ℂ) - 1 = (ε : ℂ) := by push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    exact hε1
  have hHeq : (s - 1) * dedekindZetaC K s =
      (s - 1) * H s + (NumberField.dedekindZeta_residue K : ℂ) := by
    rw [dedekindZetaC_eq_heckeLFunctionC_one K,
      ← rayClassLFunctionData_lFunction_eq_heckeLFunctionC (1 : PrimitiveRayClassCharacter K),
      hH_eq s hs1]
    have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hs_sub]
  have hsub_norm : ‖s - 1‖ = ε := by
    have hsub : s - 1 = (ε : ℂ) := by dsimp only [s]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg hε0.le]
  have hmul_le : ε * ‖dedekindZetaC K s‖ ≤ max B 0 + 1 := by
    rw [← hsub_norm, ← norm_mul, hHeq]
    exact (hB s hs_mem).trans (by linarith [le_max_left B 0])
  exact (le_div_iff₀' hε0).mpr hmul_le

private lemma real_le_neg_log_one_sub {x : ℝ} (hx : x ≤ 1 / 2) :
    x ≤ -Real.log (1 - x) := by
  have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hlog := Real.log_le_log (by linarith) hexp
  rw [Real.log_exp] at hlog
  linarith

private lemma neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have h2 : Real.exp (-2 * x) ≤ 1 - x := by
    have h1 := Real.add_one_le_exp (2 * x)
    have hinv : (Real.exp (2 * x))⁻¹ ≤ (2 * x + 1)⁻¹ := inv_anti₀ (by linarith) h1
    rw [← Real.exp_neg, show -(2 * x) = -2 * x by ring] at hinv
    refine hinv.trans ?_
    rw [← one_div, div_le_iff₀ (by linarith)]
    nlinarith
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rw [Real.log_exp] at h3
  linarith

private lemma primeIdeal_rpow_le_half {K : Type} [Field K] [NumberField K]
    {ε : ℝ} (hε0 : 0 ≤ ε) (P : HeightOneSpectrum (𝓞 K)) :
    (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 + ε)) ≤ 1 / 2 := by
  have hN2 : (2 : ℝ) ≤ Ideal.absNorm P.asIdeal :=
    Nat.cast_le.mpr (HeightOneSpectrum.one_lt_absNorm P)
  calc
    (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 + ε))
      ≤ (2 : ℝ) ^ (-(1 + ε)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hN2 (by linarith)
    _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 1 / 2 := by norm_num

private lemma tsum_absNorm_rpow_le_dedekindZeta (K : Type) [Field K] [NumberField K]
    {ε : ℝ} (hε0 : 0 < ε) :
    ∑' P : HeightOneSpectrum (𝓞 K), (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 + ε)) ≤
      (NumberField.dedekindZeta K ((1 + ε : ℝ) : ℂ)).re := by
  have h1 : 1 < 1 + ε := lt_add_of_pos_right 1 hε0
  have hsum_rpow : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 + ε))) :=
    (TauCeti.ClassFieldTheory.summable_primeIdeal_rpow_neg_iff K).mpr h1
  have hlog_le : ∀ P : HeightOneSpectrum (𝓞 K),
      (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 + ε)) ≤
        -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 + ε))) := fun P ↦
    real_le_neg_log_one_sub (primeIdeal_rpow_le_half hε0.le P)
  have hsum_log : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 + ε)))) := by
    refine (hsum_rpow.mul_left 2).of_nonneg_of_le (fun P ↦ ?_) (fun P ↦ ?_)
    · have hNpos : (0 : ℝ) < Ideal.absNorm P.asIdeal :=
        Nat.cast_pos.mpr (lt_trans zero_lt_one (HeightOneSpectrum.one_lt_absNorm P))
      exact (Real.rpow_nonneg hNpos.le _).trans (hlog_le P)
    · have hNpos : (0 : ℝ) < Ideal.absNorm P.asIdeal :=
        Nat.cast_pos.mpr (lt_trans zero_lt_one (HeightOneSpectrum.one_lt_absNorm P))
      exact neg_log_one_sub_le_two_mul (Real.rpow_nonneg hNpos.le _)
        (primeIdeal_rpow_le_half hε0.le P)
  have hzeta_pos := TauCeti.dedekindZeta_re_pos (K := K) h1
  have hstep1 := hsum_rpow.tsum_le_tsum hlog_le hsum_log
  have hstep2 : ∑' P : HeightOneSpectrum (𝓞 K),
      -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 + ε))) =
      Real.log (NumberField.dedekindZeta K ((1 + ε : ℝ) : ℂ)).re :=
    (TauCeti.log_dedekindZeta_re_eq_tsum_neg_log_one_sub (K := K) h1).symm
  rw [hstep2] at hstep1
  exact hstep1.trans ((Real.log_le_sub_one_of_pos hzeta_pos).trans (sub_le_self _ zero_le_one))

private lemma exists_norm_factorEulerLog_le (F : RayClassPowerFactor) :
    ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : ℂ, 1 + ε ≤ s.re →
      ‖factorEulerLog F s‖ ≤ C / ε := by
  obtain ⟨C_K, hCK, hzeta⟩ := exists_norm_dedekindZetaC_mul_sub_one_le F.FieldType
  refine ⟨(3 / 2) * C_K, by positivity, fun ε hε0 hε1 s hs ↦ ?_⟩
  have hw_le : ∀ P : HeightOneSpectrum (𝓞 F.FieldType),
      ‖F.char.character.toMultiplicativeIdealWeight P.asIdeal‖ ≤ 1 := by
    intro P
    have h := F.char.character.toUnitaryIdealWeight.norm_le_one P.asIdeal
    rwa [RayClassCharacter.val_toUnitaryIdealWeight] at h
  have h1 : 1 < 1 + ε := lt_add_of_pos_right 1 hε0
  have hsum_rpow : Summable (fun P : HeightOneSpectrum (𝓞 F.FieldType) ↦
      (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 + ε))) :=
    (TauCeti.ClassFieldTheory.summable_primeIdeal_rpow_neg_iff F.FieldType).mpr h1
  have hterm_le : ∀ P : HeightOneSpectrum (𝓞 F.FieldType),
      ‖-Complex.log (1 - F.char.character.toMultiplicativeIdealWeight P.asIdeal /
        (Ideal.absNorm P.asIdeal : ℂ) ^ s)‖ ≤
        (3 / 2) * (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 + ε)) := by
    intro P
    rw [norm_neg]
    have hN_gt1 : 1 < Ideal.absNorm P.asIdeal := HeightOneSpectrum.one_lt_absNorm P
    have hN1 : (1 : ℝ) ≤ Ideal.absNorm P.asIdeal := Nat.one_le_cast.mpr hN_gt1.le
    have hNpos : (0 : ℝ) < Ideal.absNorm P.asIdeal := lt_of_lt_of_le zero_lt_one hN1
    have hz_norm :
        ‖(F.char.character.toMultiplicativeIdealWeight P.asIdeal : ℂ) /
            (Ideal.absNorm P.asIdeal : ℂ) ^ s‖ ≤
          (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 + ε)) := by
      rw [norm_div, Complex.norm_natCast_cpow_of_pos (lt_trans zero_lt_one hN_gt1)]
      refine (div_le_div_of_nonneg_right (hw_le P) (Real.rpow_nonneg hNpos.le _)).trans ?_
      rw [one_div, ← Real.rpow_neg hNpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg hs)
    have hz_half :
        ‖-(F.char.character.toMultiplicativeIdealWeight P.asIdeal /
            (Ideal.absNorm P.asIdeal : ℂ) ^ s)‖ ≤ 1 / 2 := by
      rw [norm_neg]
      exact hz_norm.trans (primeIdeal_rpow_le_half hε0.le P)
    have hlog := Complex.norm_log_one_add_half_le_self hz_half
    rw [← sub_eq_add_neg, norm_neg] at hlog
    exact hlog.trans (mul_le_mul_of_nonneg_left hz_norm (by norm_num))
  have htsum_le : ‖factorEulerLog F s‖ ≤
      (3 / 2) * ∑' P : HeightOneSpectrum (𝓞 F.FieldType),
        (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 + ε)) := by
    rw [factorEulerLog_def, idealWeightEulerLog_def, ← tsum_mul_left]
    have hsum_norm : Summable (fun P : HeightOneSpectrum (𝓞 F.FieldType) ↦
        ‖-Complex.log (1 - F.char.character.toMultiplicativeIdealWeight P.asIdeal /
          (Ideal.absNorm P.asIdeal : ℂ) ^ s)‖) :=
      (hsum_rpow.mul_left (3 / 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    exact (norm_tsum_le_tsum_norm hsum_norm).trans
      (hsum_norm.tsum_le_tsum hterm_le (hsum_rpow.mul_left (3 / 2)))
  have hzeta_bd : (NumberField.dedekindZeta F.FieldType ((1 + ε : ℝ) : ℂ)).re ≤ C_K / ε := by
    refine (Complex.re_le_norm _).trans ?_
    rw [← dedekindZetaC_eq_dedekindZeta (by rw [Complex.ofReal_re]; exact h1)]
    exact hzeta ε hε0 hε1
  have hsum_le_zeta : ∑' P : HeightOneSpectrum (𝓞 F.FieldType),
      (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 + ε)) ≤ C_K / ε :=
    (tsum_absNorm_rpow_le_dedekindZeta F.FieldType hε0).trans hzeta_bd
  have hmul : (3 / 2 : ℝ) * ∑' P : HeightOneSpectrum (𝓞 F.FieldType),
      (Ideal.absNorm P.asIdeal : ℝ) ^ (-(1 + ε)) ≤ (3 / 2) * (C_K / ε) :=
    mul_le_mul_of_nonneg_left hsum_le_zeta (by norm_num)
  exact htsum_le.trans (hmul.trans_eq (by ring))

private lemma starConvex_zfr_domain {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    StarConvex ℝ (2 : ℂ) {s : ℂ | 1 - min δ (c / Real.log (|s.im| + 3)) < s.re} := by
  intro s hs a b ha hb hab
  set η : ℝ → ℝ := fun t ↦ min δ (c / Real.log (|t| + 3))
  have hη_pos : ∀ t : ℝ, 0 < η t := fun t ↦ by
    refine lt_min hδ (div_pos hc (Real.log_pos ?_))
    linarith [abs_nonneg t]
  have hη_mono : η s.im ≤ η (a • (2 : ℂ) + b • s).im := by
    have him : |(a • (2 : ℂ) + b • s).im| ≤ |s.im| := by
      have him_eq : (a • (2 : ℂ) + b • s).im = b * s.im := by
        simp [Complex.real_smul]
      rw [him_eq, abs_mul, abs_of_nonneg hb]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    refine min_le_min_left δ (div_le_div_of_nonneg_left hc.le (Real.log_pos ?_) ?_)
    · linarith [abs_nonneg (a • (2 : ℂ) + b • s).im]
    · exact Real.log_le_log (by linarith [abs_nonneg (a • (2 : ℂ) + b • s).im]) (by linarith)
  simp only [mem_ofPred_eq] at hs ⊢
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp only [one_smul, zero_smul, add_zero]
    have h2re : (2 : ℂ).re = 2 := by norm_num
    have h2im : (2 : ℂ).im = 0 := by norm_num
    have h0 : 0 < min δ (c / Real.log (0 + 3)) := by simpa [η] using hη_pos 0
    rw [h2re, h2im, abs_zero]
    linarith
  · have hre : (a • (2 : ℂ) + b • s).re = 2 * a + b * s.re := by
      simp [Complex.real_smul]; ring
    rw [hre]
    have hs_mul : b * (1 - η s.im) < b * s.re := mul_lt_mul_of_pos_left hs hb_pos
    have hb_le : b * η s.im ≤ η s.im := mul_le_of_le_one_left (hη_pos s.im).le (by linarith)
    linarith

private lemma norm_log_le_of_bounds {z : ℂ} {r_lo r_hi : ℝ} (hlo0 : 0 < r_lo)
    (hhi1 : 1 ≤ r_hi) (h_lo : r_lo ≤ ‖z‖) (h_hi : ‖z‖ ≤ r_hi) :
    ‖Complex.log z‖ ≤ 1 / r_lo + Real.log r_hi + Real.pi := by
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hlo0 h_lo
  have hlog_abs : |Real.log ‖z‖| ≤ 1 / r_lo + Real.log r_hi := by
    rw [abs_le]
    constructor
    · have h1 := Real.log_le_log hlo0 h_lo
      have h2 : -Real.log r_lo ≤ 1 / r_lo := by
        rw [← Real.log_inv]
        exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hlo0)).trans (by rw [one_div]; linarith)
      linarith [Real.log_nonneg hhi1]
    · have h1 := Real.log_le_log hz_pos h_hi
      have hinv_nn : 0 ≤ 1 / r_lo := by positivity
      linarith
  calc
    ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖z‖| + |Complex.arg z| := by rw [Complex.log_re, Complex.log_im]
    _ ≤ (1 / r_lo + Real.log r_hi) + Real.pi :=
      add_le_add hlog_abs (Complex.abs_arg_le_pi z)

/-- **Single-factor holomorphic logarithm and Borel–Carathéodory growth**: for every
`F : RayClassPowerFactor`, there exist an open star-convex zero-free neighborhood
`Ω_F = {s : ℂ | 1 - min δ_F (c_F / log (|s.im| + 3)) < s.re}` (`0 < δ_F ≤ 1 / 4`, `0 < c_F`)
and a holomorphic function `h_F : ℂ → ℂ` on `Ω_F` agreeing with
`factorEulerLog F s + 1_{F.char.character = 1} * log (s - 1)` on `1 < Re(s)`, taking value
`factorLogAtOne F` at `s = 1`, and satisfying `‖h_F s‖ ≤ C_F * log (T + 3)` on
`1 - min δ_F (c_F / log (2 * T + 3)) / 2 ≤ Re(s) ≤ 2`, `|Im(s)| ≤ T` (`T ≥ 2`). -/
theorem exists_factor_holomorphic_log (F : RayClassPowerFactor) :
    ∃ (h_F : ℂ → ℂ) (δ_F c_F C_F : ℝ),
      0 < δ_F ∧ δ_F ≤ 1 / 4 ∧ 0 < c_F ∧ 0 < C_F ∧
      DifferentiableOn ℂ h_F {s : ℂ | 1 - min δ_F (c_F / Real.log (|s.im| + 3)) < s.re} ∧
      (∀ s : ℂ, 1 < s.re →
        h_F s = factorEulerLog F s +
          @ite ℂ (F.char.character = 1) (Classical.propDecidable _)
            (Complex.log (s - 1)) 0) ∧
      factorLogAtOne F = h_F 1 ∧
      (∀ T : ℝ, 2 ≤ T →
        let η := min δ_F (c_F / Real.log (2 * T + 3))
        ∀ s : ℂ, 1 - η / 2 ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
          ‖h_F s‖ ≤ C_F * Real.log (T + 3)) := by
  classical
  obtain ⟨c_ZFR, hcZFR, _, _, hZFR_all⟩ :=
    heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}.2.2.1
  obtain ⟨_, _, exc, hexc_spec, hno_zero⟩ := hZFR_all F.FieldType F.char.conductor
  let Q : ℕ := modulusAnalyticConductor F.FieldType F.char.conductor
  let d_K : ℕ := max 1 (Module.finrank ℚ F.FieldType)
  let c_F : ℝ := c_ZFR / ((Q + d_K : ℕ) : ℝ)
  have hcF : 0 < c_F := div_pos hcZFR (Nat.cast_pos.mpr (by positivity))
  let δ_F : ℝ := Option.elim exc (1 / 4) (fun p ↦ min (1 / 4) ((1 - p.2) / 2))
  have hδF_pos : 0 < δ_F := by
    dsimp only [δ_F]
    cases hexc : exc with
    | none => norm_num
    | some p =>
      obtain ⟨_, _, hβ₁, _, _⟩ := hexc_spec p.1 p.2 hexc
      exact lt_min (by norm_num) (by linarith)
  have hδF_le : δ_F ≤ 1 / 4 := by
    dsimp only [δ_F]
    cases exc with
    | none => exact le_rfl
    | some _ => exact min_le_left _ _
  have hδF_exc : ∀ χ₁ β₁, exc = some (χ₁, β₁) → β₁ < 1 - δ_F := by
    intro χ₁ β₁ hexc
    dsimp only [δ_F]
    rw [hexc, Option.elim_some]
    obtain ⟨_, _, hβ₁, _, _⟩ := hexc_spec χ₁ β₁ hexc
    linarith [min_le_right (1 / 4 : ℝ) ((1 - β₁) / 2)]
  obtain ⟨C₁, hC₁, hdir⟩ := norm_LSeries_unitary_le_exp_finrank
  have hconv := hecke_strip_convexity_of_tate (rayClass_heckeTateDataSpec F.char)
    hC₁ (fun w {s} hs ↦ hdir F.FieldType w hs)
  have hl_eq : lFunction (rayClassLFunctionData F.char) = heckeLFunctionC F.char.character :=
    hconv.1
  let C_conv : ℝ := 7 * (((rayClassLFunctionData F.char).conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
    (3 * Real.exp C₁) ^ Module.finrank ℚ F.FieldType
  let M_conv : ℕ := Module.finrank ℚ F.FieldType + 1
  have hCconv_pos : 0 < C_conv := by positivity
  have hg_exists : ∃ g_F : ℂ → ℂ, Differentiable ℂ g_F ∧ g_F 1 ≠ 0 ∧
      (∀ s : ℂ, s ≠ 1 → g_F s = (if F.char.character = 1 then s - 1 else 1) *
        heckeLFunctionC F.char.character s) ∧
      (∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 5 / 2 → 1 ≤ |s.im| →
        ‖g_F s‖ ≤ C_conv * (|s.im| + 5) ^ M_conv) := by
    by_cases h1 : F.char.character = 1
    · obtain ⟨H, hH_diff, hH_eq⟩ := hconv.2.1 h1
      refine ⟨fun s ↦ (s - 1) * H s + (NumberField.dedekindZeta_residue F.FieldType : ℂ),
        ((differentiable_id.sub (differentiable_const 1)).mul hH_diff).add (differentiable_const _),
        ?_, fun s hs1 ↦ ?_, fun s hre_lo hre_hi him ↦ ?_⟩
      · simp [NumberField.dedekindZeta_residue_ne_zero F.FieldType]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), ← hl_eq, hH_eq s hs1]
        have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
        field_simp [hs_sub]
      · have hs1 : s ≠ 1 := fun h ↦ by subst h; simp at him; linarith
        have hL_bd := hconv.2.2 s hre_lo (Or.inr him)
        rw [hl_eq] at hL_bd
        have hgs :
            (s - 1) * H s + (NumberField.dedekindZeta_residue F.FieldType : ℂ) =
              (s - 1) * heckeLFunctionC F.char.character s := by
          rw [← hl_eq, hH_eq s hs1]
          have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
          field_simp [hs_sub]
        dsimp only
        rw [hgs, norm_mul]
        have hsub_le : ‖s - 1‖ ≤ |s.im| + 5 := by
          calc
            ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
            _ = |s.re - 1| + |s.im| := by simp
            _ ≤ 3 / 2 + |s.im| := by
                have : |s.re - 1| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
                linarith
            _ ≤ |s.im| + 5 := by linarith
        calc
          ‖s - 1‖ * ‖heckeLFunctionC F.char.character s‖
            ≤ (|s.im| + 5) * (C_conv * (|s.im| + 5) ^ Module.finrank ℚ F.FieldType) :=
              mul_le_mul hsub_le hL_bd (norm_nonneg _) (by positivity)
          _ = C_conv * (|s.im| + 5) ^ M_conv := by
              dsimp only [M_conv]; rw [pow_succ']; ring
    · refine ⟨heckeLFunctionC F.char.character, differentiable_heckeLFunctionC h1, ?_,
        fun s _ ↦ by simp [h1], fun s hre_lo _ him ↦ ?_⟩
      · rw [← hl_eq]
        have hent := entireCompletion_ne_zero_of_one_le_re_zd (rayClass_heckeTateDataSpec F.char)
          (s := 1) (by simp)
        intro h0
        have hM := rayClassLFunctionData_hasMeromorphicContinuation F.char
        have hpol : (rayClassLFunctionData F.char).polarOrder 1 = 0 := by
          rw [(rayClass_heckeTateDataSpec F.char).2.2.2.2.2.1 h1]
          rfl
        have hγ := rayClassLFunctionData_gammaFactor_ne_zero F.char (s := 1) (by simp)
        rw [hM.entireCompletion_eq hpol,
          PaperLib.LSeries.HasMeromorphicContinuation.completed_eq_mul_lFunction hM hpol hγ,
          h0, mul_zero, mul_zero] at hent
        exact hent rfl
      · have hL_bd := hconv.2.2 s hre_lo (Or.inr him)
        rw [hl_eq] at hL_bd
        refine hL_bd.trans ?_
        dsimp only [M_conv]
        rw [pow_succ]
        have hge1 : 1 ≤ |s.im| + 5 := by linarith [abs_nonneg s.im]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (pow_nonneg (by positivity) _) hge1) hCconv_pos.le
  obtain ⟨g_F, hg_diff, hg_one, hg_eq, hg_bd⟩ := hg_exists
  let η_F : ℝ → ℝ := fun t ↦ min δ_F (c_F / Real.log (|t| + 3))
  let Ω_F : Set ℂ := {s : ℂ | 1 - η_F s.im < s.re}
  have hηF_pos : ∀ t : ℝ, 0 < η_F t := fun t ↦
    lt_min hδF_pos (div_pos hcF (Real.log_pos (by linarith [abs_nonneg t])))
  have hΩ_open : IsOpen Ω_F := by
    refine isOpen_lt ?_ Complex.continuous_re
    refine continuous_const.sub (continuous_const.min (Continuous.div continuous_const ?_ ?_))
    · exact Real.continuousOn_log.comp_continuous
        ((continuous_abs.comp Complex.continuous_im).add continuous_const)
        fun s ↦ ne_of_gt (by linarith [abs_nonneg s.im])
    · exact fun s ↦ (Real.log_pos (by linarith [abs_nonneg s.im])).ne'
  have hΩ_star : StarConvex ℝ (2 : ℂ) Ω_F := starConvex_zfr_domain hδF_pos hcF
  have h2_mem : (2 : ℂ) ∈ Ω_F := by
    simp only [Ω_F, mem_ofPred_eq]
    have h2re : (2 : ℂ).re = 2 := by norm_num
    have h2im : (2 : ℂ).im = 0 := by norm_num
    rw [h2re, h2im]
    linarith [hηF_pos 0]
  have hg_ne_zero : ∀ s ∈ Ω_F, g_F s ≠ 0 := by
    intro s hs
    rcases eq_or_ne s 1 with rfl | hs1
    · exact hg_one
    · rw [hg_eq s hs1]
      refine mul_ne_zero (by split_ifs <;> [exact sub_ne_zero.mpr hs1; exact one_ne_zero]) ?_
      by_cases hre1 : 1 ≤ s.re
      · have hent :=
          entireCompletion_ne_zero_of_one_le_re_zd (rayClass_heckeTateDataSpec F.char) hre1
        have hM := rayClassLFunctionData_hasMeromorphicContinuation F.char
        have hpol : (rayClassLFunctionData F.char).polarOrder s = 0 :=
          polarOrder_eq_zero_of_ne_zero_one (rayClass_heckeTateDataSpec F.char)
            (fun h0 ↦ by subst h0; norm_num at hre1) hs1
        have hγ := rayClassLFunctionData_gammaFactor_ne_zero F.char (by linarith)
        intro hL0
        rw [hM.entireCompletion_eq hpol,
          PaperLib.LSeries.HasMeromorphicContinuation.completed_eq_mul_lFunction hM hpol hγ,
          hl_eq, hL0, mul_zero, mul_zero] at hent
        exact hent rfl
      · push Not at hre1
        simp only [Ω_F, mem_ofPred_eq] at hs
        have hre_gt0 : 0 < s.re := by linarith [min_le_left δ_F (c_F / Real.log (|s.im| + 3))]
        have hstrip : s ∈ criticalStrip := (mem_criticalStrip_iff s).mpr ⟨hre_gt0, hre1⟩
        intro hL0
        have hray0 : rayClassHeckeL F.char.character s = 0 := by
          rwa [rayClassHeckeL_def, PrimitiveRayClassCharacter.of_character]
        by_cases hexc_case : exc = some (F.char.character, s.re) ∧ s.im = 0
        · have hlt := hδF_exc F.char.character s.re hexc_case.1
          linarith [min_le_left δ_F (c_F / Real.log (|s.im| + 3))]
        · have hnot : exc ≠ some (F.char.character, s.re) ∨ s.im ≠ 0 := by
            by_cases hA : exc = some (F.char.character, s.re)
            · exact Or.inr fun hB ↦ hexc_case ⟨hA, hB⟩
            · exact Or.inl hA
          have hzfr_bd := hno_zero F.char.character s hstrip hray0 hnot
          have hlog_le : Real.log ((Q : ℝ) * (|s.im| + 3) ^ Module.finrank ℚ F.FieldType) ≤
              ((Q + d_K : ℕ) : ℝ) * Real.log (|s.im| + 3) := by
            have h3 : (3 : ℝ) ≤ |s.im| + 3 := by linarith [abs_nonneg s.im]
            have hQ_le : (Q : ℝ) ≤ (|s.im| + 3) ^ Q := by
              calc
                (Q : ℝ) ≤ (3 : ℝ) ^ Q := by
                  exact_mod_cast (Nat.lt_pow_self (n := Q) (by norm_num : 1 < 3)).le
                _ ≤ (|s.im| + 3) ^ Q := pow_le_pow_left₀ (by norm_num) h3 Q
            have hd_le : (|s.im| + 3) ^ Module.finrank ℚ F.FieldType ≤ (|s.im| + 3) ^ d_K :=
              pow_le_pow_right₀ (by linarith) (le_max_right 1 _)
            have hprod_le : (Q : ℝ) * (|s.im| + 3) ^ Module.finrank ℚ F.FieldType ≤
                (|s.im| + 3) ^ (Q + d_K) := by
              rw [pow_add]
              exact mul_le_mul hQ_le hd_le (by positivity) (by positivity)
            have hQpos : (0 : ℝ) < Q :=
              Nat.cast_pos.mpr (one_le_modulusAnalyticConductor F.FieldType _)
            calc
              Real.log ((Q : ℝ) * (|s.im| + 3) ^ Module.finrank ℚ F.FieldType)
                ≤ Real.log ((|s.im| + 3) ^ (Q + d_K)) :=
                  Real.log_le_log (by positivity) hprod_le
              _ = ((Q + d_K : ℕ) : ℝ) * Real.log (|s.im| + 3) := Real.log_pow _ _
          have hcF_le : c_F / Real.log (|s.im| + 3) ≤
              c_ZFR / Real.log ((Q : ℝ) * (|s.im| + 3) ^ Module.finrank ℚ F.FieldType) := by
            dsimp only [c_F]
            rw [div_div]
            refine div_le_div_of_nonneg_left hcZFR.le (Real.log_pos ?_) hlog_le
            have hQ1 : (1 : ℝ) ≤ Q :=
              Nat.one_le_cast.mpr (one_le_modulusAnalyticConductor F.FieldType _)
            have h3 : (3 : ℝ) ≤ |s.im| + 3 := by linarith [abs_nonneg s.im]
            have hpow3 : (3 : ℝ) ≤ (|s.im| + 3) ^ Module.finrank ℚ F.FieldType :=
              h3.trans (le_self_pow₀ (by linarith)
                (Module.finrank_pos (R := ℚ) (M := F.FieldType)).ne')
            exact one_lt_mul_of_le_of_lt hQ1 (by linarith)
          linarith [min_le_right δ_F (c_F / Real.log (|s.im| + 3))]
  obtain ⟨h₀, hh₀_diff, hh₀_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    (hΩ_star.isSimplyConnected ⟨2, h2_mem⟩) hΩ_open hg_diff.differentiableOn
    (fun ⟨s, hs, h0⟩ ↦ hg_ne_zero s hs h0)
  let f_dir : ℂ → ℂ := fun s ↦
    factorEulerLog F s +
      @ite ℂ (F.char.character = 1) (Classical.propDecidable _) (Complex.log (s - 1)) 0
  let V : Set ℂ := {s : ℂ | 1 < s.re}
  have hV_sub : V ⊆ Ω_F := fun s hs ↦ by
    simp only [V, mem_ofPred_eq] at hs
    simp only [Ω_F, mem_ofPred_eq]
    linarith [hηF_pos s.im]
  have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hf_diff : DifferentiableOn ℂ f_dir V := by
    refine (differentiableOn_factorEulerLog F).add ?_
    by_cases h1 : F.char.character = 1
    · simp only [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      intro s hs
      have hslit : s - 1 ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp only [sub_re, one_re]; exact sub_pos.mpr hs))
      exact ((differentiableAt_id.sub (differentiableAt_const 1)).clog hslit).differentiableWithinAt
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      exact differentiableOn_const 0
  have hf_exp : EqOn (Complex.exp ∘ f_dir) g_F V := by
    intro s hs
    simp only [V, mem_ofPred_eq] at hs
    have hs1 : s ≠ 1 := fun h ↦ by subst h; simp at hs
    simp only [Function.comp_apply, f_dir, Complex.exp_add,
      exp_factorEulerLog_eq_heckeLFunctionC F hs, hg_eq s hs1]
    rw [mul_comm]
    congr 1
    split_ifs
    · exact Complex.exp_log (sub_ne_zero.mpr hs1)
    · exact Complex.exp_zero
  have h2V : (2 : ℂ) ∈ V := by simp [V]
  let h_F : ℂ → ℂ := fun s ↦ h₀ s - (h₀ 2 - f_dir 2)
  have hhF_diff : DifferentiableOn ℂ h_F Ω_F := hh₀_diff.sub (differentiableOn_const _)
  have hhF_exp : EqOn (Complex.exp ∘ h_F) g_F Ω_F := by
    intro s hs
    simp only [Function.comp_apply, h_F]
    have h2_eq : Complex.exp (h₀ 2 - f_dir 2) = 1 := by
      rw [Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
      exact (hh₀_exp (hV_sub h2V)).trans (hf_exp h2V).symm
    rw [Complex.exp_sub, h2_eq, div_one]
    exact hh₀_exp hs
  have hhF_dir : EqOn h_F f_dir V := by
    refine TauCeti.eqOn_of_eqOn_exp_comp hV_open (convex_halfSpace_re_gt 1).isPreconnected
      (hhF_diff.mono hV_sub) hf_diff (hhF_exp.mono hV_sub) hf_exp h2V ?_
    simp [h_F]
  have h1_mem : (1 : ℂ) ∈ Ω_F := by
    simp only [Ω_F, mem_ofPred_eq, one_re, one_im]
    linarith [hηF_pos 0]
  have hlog_at_one : factorLogAtOne F = h_F 1 := by
    have hcont : ContinuousAt h_F 1 := hhF_diff.continuousOn.continuousAt (hΩ_open.mem_nhds h1_mem)
    have htend_ofReal : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    have htend : Tendsto (fun σ : ℝ ↦
        @ite ℂ (F.char.character = 1) (Classical.propDecidable _)
          (Complex.log ((σ : ℂ) - 1) + factorEulerLog F σ)
          (factorEulerLog F σ))
        (𝓝[>] (1 : ℝ)) (𝓝 (h_F 1)) := by
      refine (hcont.tendsto.comp htend_ofReal).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσV : (σ : ℂ) ∈ V := by simp [V, mem_Ioi.mp hσ]
      simp only [Function.comp_apply, hhF_dir hσV, f_dir]
      split_ifs <;> ring
    exact htend.limUnder_eq
  obtain ⟨C_eul, hCeul, heul⟩ := exists_norm_factorEulerLog_le F
  let S_comp : Set ℂ := Set.Icc (1 - min δ_F (c_F / Real.log 7) / 2) 2 ×ℂ Set.Icc (-2) 2
  have hS_sub : S_comp ⊆ Ω_F := by
    intro s hs
    simp only [S_comp, mem_reProdIm, mem_Icc] at hs
    simp only [Ω_F, mem_ofPred_eq]
    have him_le : |s.im| ≤ 2 := abs_le.mpr hs.2
    have hlog_le : Real.log (|s.im| + 3) ≤ Real.log 7 :=
      Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
    have hmin_le : min δ_F (c_F / Real.log 7) ≤ η_F s.im :=
      min_le_min_left δ_F (div_le_div_of_nonneg_left hcF.le
        (Real.log_pos (by linarith [abs_nonneg s.im])) hlog_le)
    have hη_pos_s : 0 < η_F s.im := hηF_pos s.im
    linarith
  have hS_compact : IsCompact S_comp :=
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_Icc.reProdIm isClosed_Icc,
      (Metric.isBounded_Icc _ _).reProdIm (Metric.isBounded_Icc _ _)⟩)
  obtain ⟨B₀, hB₀⟩ := hS_compact.exists_bound_of_continuousOn (hhF_diff.continuousOn.mono hS_sub)
  let K_inv : ℝ := 1 / δ_F + 2 / c_F
  let M₁ : ℝ := |Real.log C_conv| + (M_conv : ℝ) * 2 + 1
  let C_c0 : ℝ := (C_eul + 2) * K_inv + 1 + Real.pi
  let C_F : ℝ := max (max B₀ 0 + 1) (2 * (C_eul + 1) * K_inv + 1 + Real.pi + 6 * M₁ + 7 * C_c0)
  have hKinv_pos : 0 < K_inv := by dsimp only [K_inv]; positivity
  have hM₁_pos : 0 < M₁ := by dsimp only [M₁]; positivity
  have hCc0_pos : 0 < C_c0 := by dsimp only [C_c0]; positivity
  refine ⟨h_F, δ_F, c_F, C_F, hδF_pos, hδF_le, hcF, by positivity, hhF_diff,
    fun s hs ↦ hhF_dir hs, hlog_at_one, fun T hT ↦ ?_⟩
  extract_lets η
  intro s hs_lo hs_hi him_T
  have hlogT_ge1 : 1 ≤ Real.log (T + 3) := by
    have : Real.exp 1 ≤ T + 3 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have hη_pos : 0 < η := lt_min hδF_pos (div_pos hcF (Real.log_pos (by linarith)))
  have hη_le_quarter : η ≤ 1 / 4 := (min_le_left _ _).trans hδF_le
  have hinv_η : 1 / η ≤ K_inv * Real.log (T + 3) := by
    have h2T : Real.log (2 * T + 3) ≤ 2 * Real.log (T + 3) := by
      have hsq : 2 * T + 3 ≤ (T + 3) ^ 2 := by nlinarith
      calc
        Real.log (2 * T + 3) ≤ Real.log ((T + 3) ^ 2) := Real.log_le_log (by linarith) hsq
        _ = 2 * Real.log (T + 3) := by rw [Real.log_pow]; norm_num
    dsimp only [η]
    rcases le_total δ_F (c_F / Real.log (2 * T + 3)) with hmin | hmin
    · rw [min_eq_left hmin]
      calc
        1 / δ_F ≤ (1 / δ_F) * Real.log (T + 3) :=
          le_mul_of_one_le_right (by positivity) hlogT_ge1
        _ ≤ K_inv * Real.log (T + 3) := by
            dsimp only [K_inv]
            exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 2 / c_F by positivity])
              (by positivity)
    · rw [min_eq_right hmin, one_div_div]
      calc
        Real.log (2 * T + 3) / c_F
          ≤ (2 * Real.log (T + 3)) / c_F := div_le_div_of_nonneg_right h2T hcF.le
        _ = (2 / c_F) * Real.log (T + 3) := by ring
        _ ≤ K_inv * Real.log (T + 3) := by
            dsimp only [K_inv]
            exact mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 1 / δ_F by positivity])
              (by positivity)
  by_cases him2 : |s.im| ≤ 2
  · have hs_mem_comp : s ∈ S_comp := by
      simp only [S_comp, mem_reProdIm, mem_Icc]
      refine ⟨⟨?_, hs_hi⟩, abs_le.mp him2⟩
      have h7 : η ≤ min δ_F (c_F / Real.log 7) :=
        min_le_min_left δ_F (div_le_div_of_nonneg_left hcF.le (Real.log_pos (by norm_num))
          (Real.log_le_log (by norm_num) (by linarith)))
      linarith
    have hB₀_le : B₀ ≤ C_F := by
      have h1 : B₀ ≤ max B₀ 0 + 1 := by linarith [le_max_left B₀ 0]
      exact h1.trans (le_max_left _ _)
    have hCF_nn : 0 ≤ C_F :=
      (by linarith [le_max_right B₀ 0] : 0 ≤ max B₀ 0 + 1).trans (le_max_left _ _)
    exact (hB₀ s hs_mem_comp).trans (hB₀_le.trans (le_mul_of_one_le_right hCF_nn hlogT_ge1))
  · push Not at him2
    have hfdir_bd : ∀ w : ℂ, 1 + η / 2 ≤ w.re → w.re ≤ 2 → |w.im| ≤ T + 1 →
        ‖f_dir w‖ ≤ (2 * (C_eul + 1) * K_inv + 1 + Real.pi) * Real.log (T + 3) := by
      intro w hw_lo hw_hi hw_im
      dsimp only [f_dir]
      refine (norm_add_le _ _).trans ?_
      have heul_w := heul (η / 2) (by linarith) (by linarith) w hw_lo
      have hlog_w : ‖if F.char.character = 1 then Complex.log (w - 1) else 0‖ ≤
          2 / η + Real.log (T + 3) + Real.pi := by
        split_ifs
        · rw [show (2 : ℝ) / η = 1 / (η / 2) by ring]
          refine norm_log_le_of_bounds (r_lo := η / 2) (r_hi := T + 3)
            (by linarith) (by linarith) ?_ ?_
          · calc
              η / 2 ≤ w.re - 1 := by linarith
              _ = (w - 1).re := by simp
              _ ≤ ‖w - 1‖ := Complex.re_le_norm _
          · calc
              ‖w - 1‖ ≤ |(w - 1).re| + |(w - 1).im| := Complex.norm_le_abs_re_add_abs_im _
              _ = |w.re - 1| + |w.im| := by simp
              _ ≤ 1 + (T + 1) := add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) hw_im
              _ ≤ T + 3 := by linarith
        · rw [norm_zero]; positivity
      have h2η : 2 / η ≤ 2 * K_inv * Real.log (T + 3) := by
        rw [div_eq_mul_one_div]; linarith
      have hdiv_half : C_eul / (η / 2) = 2 * C_eul * (1 / η) := by ring
      calc
        ‖factorEulerLog F w‖ + ‖if F.char.character = 1 then Complex.log (w - 1) else 0‖
          ≤ C_eul / (η / 2) + (2 / η + Real.log (T + 3) + Real.pi) :=
            add_le_add heul_w hlog_w
        _ ≤ 2 * C_eul * (K_inv * Real.log (T + 3)) +
              (2 * K_inv * Real.log (T + 3) + Real.log (T + 3) + Real.pi * Real.log (T + 3)) := by
            rw [hdiv_half]
            have hpi : Real.pi ≤ Real.pi * Real.log (T + 3) :=
              le_mul_of_one_le_right Real.pi_pos.le hlogT_ge1
            linarith [mul_le_mul_of_nonneg_left hinv_η (by positivity : 0 ≤ 2 * C_eul)]
        _ = (2 * (C_eul + 1) * K_inv + 1 + Real.pi) * Real.log (T + 3) := by ring
    by_cases hs_right : 1 + η / 2 ≤ s.re
    · have hsV : s ∈ V := by simp [V]; linarith
      rw [hhF_dir hsV]
      have hCF_ge : 2 * (C_eul + 1) * K_inv + 1 + Real.pi ≤ C_F := by
        have h1 : 2 * (C_eul + 1) * K_inv + 1 + Real.pi ≤
            2 * (C_eul + 1) * K_inv + 1 + Real.pi + 6 * M₁ + 7 * C_c0 := by
          linarith [hM₁_pos, hCc0_pos]
        exact h1.trans (le_max_right _ _)
      exact (hfdir_bd s hs_right hs_hi (by linarith)).trans
        (mul_le_mul_of_nonneg_right hCF_ge (by positivity))
    · push Not at hs_right
      let s₀ : ℂ := ⟨1 + η, s.im⟩
      let R : ℝ := 2 * η
      have hR : 0 < R := by dsimp only [R]; linarith
      have hs₀_V : s₀ ∈ V := by simp [V, s₀]; linarith
      have hball_sub : ∀ w ∈ Metric.ball (0 : ℂ) R, s₀ + w ∈ Ω_F ∧ 1 / 2 ≤ (s₀ + w).re ∧
          (s₀ + w).re ≤ 5 / 2 ∧ 1 ≤ |(s₀ + w).im| ∧ |(s₀ + w).im| ≤ 2 * T := by
        intro w hw
        rw [Metric.mem_ball, dist_zero_right] at hw
        have hw_re : |w.re| < R := (Complex.abs_re_le_norm w).trans_lt hw
        have hw_im : |w.im| < R := (Complex.abs_im_le_norm w).trans_lt hw
        have hre_lo : 1 - η < (s₀ + w).re := by
          simp only [add_re, s₀]; linarith [(abs_lt.mp hw_re).1]
        have hre_hi : (s₀ + w).re ≤ 5 / 2 := by
          simp only [add_re, s₀]; linarith [(abs_lt.mp hw_re).2]
        have him_lo : 1 ≤ |(s₀ + w).im| := by
          have him_eq : (s₀ + w).im = s.im + w.im := by simp [s₀]
          rw [him_eq]
          have htri : |s.im| - |w.im| ≤ |s.im + w.im| := by
            have := norm_sub_le (s.im + w.im) w.im
            simpa using this
          linarith
        have him_hi : |(s₀ + w).im| ≤ 2 * T := by
          have him_eq : (s₀ + w).im = s.im + w.im := by simp [s₀]
          rw [him_eq]
          exact (abs_add_le _ _).trans (by linarith)
        have hmem_Ω : s₀ + w ∈ Ω_F := by
          simp only [Ω_F, mem_ofPred_eq]
          have hlog_le : Real.log (|(s₀ + w).im| + 3) ≤ Real.log (2 * T + 3) :=
            Real.log_le_log (by linarith [abs_nonneg (s₀ + w).im]) (by linarith)
          have hη_le : η ≤ η_F (s₀ + w).im :=
            min_le_min_left δ_F (div_le_div_of_nonneg_left hcF.le
              (Real.log_pos (by linarith [abs_nonneg (s₀ + w).im])) hlog_le)
          linarith
        exact ⟨hmem_Ω, by linarith, hre_hi, him_lo, him_hi⟩
      have hf_diff_ball : DifferentiableOn ℂ (fun w ↦ h_F (s₀ + w)) (Metric.ball 0 R) := by
        refine hhF_diff.comp (differentiable_const s₀ |>.add differentiable_id).differentiableOn ?_
        intro w hw; exact (hball_sub w hw).1
      let M_BC : ℝ := M₁ * Real.log (T + 3)
      have hMBC_pos : 0 < M_BC := mul_pos hM₁_pos (by positivity)
      have hf_re_le : MapsTo (fun w ↦ h_F (s₀ + w)) (Metric.ball 0 R) {z : ℂ | z.re ≤ M_BC} := by
        intro w hw
        simp only [mem_ofPred_eq]
        obtain ⟨hmem_Ω, hre_lo, hre_hi, him_lo, him_hi⟩ := hball_sub w hw
        have hexp_eq : Real.exp (h_F (s₀ + w)).re = ‖g_F (s₀ + w)‖ := by
          rw [← Complex.norm_exp]
          exact congrArg norm (hhF_exp hmem_Ω)
        have hg_le : ‖g_F (s₀ + w)‖ ≤ C_conv * (2 * T + 5) ^ M_conv := by
          refine (hg_bd (s₀ + w) hre_lo hre_hi him_lo).trans ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) M_conv) hCconv_pos.le
        have hlog_re : (h_F (s₀ + w)).re ≤ Real.log (C_conv * (2 * T + 5) ^ M_conv) := by
          rw [← Real.log_exp (h_F (s₀ + w)).re, hexp_eq]
          exact Real.log_le_log (norm_pos_iff.mpr (hg_ne_zero _ hmem_Ω)) hg_le
        have h2T5 : Real.log (2 * T + 5) ≤ 2 * Real.log (T + 3) := by
          have hsq : 2 * T + 5 ≤ (T + 3) ^ 2 := by nlinarith
          calc
            Real.log (2 * T + 5) ≤ Real.log ((T + 3) ^ 2) := Real.log_le_log (by linarith) hsq
            _ = 2 * Real.log (T + 3) := by rw [Real.log_pow]; norm_num
        calc
          (h_F (s₀ + w)).re
            ≤ Real.log (C_conv * (2 * T + 5) ^ M_conv) := hlog_re
          _ = Real.log C_conv + (M_conv : ℝ) * Real.log (2 * T + 5) := by
              rw [Real.log_mul hCconv_pos.ne' (by positivity), Real.log_pow]
          _ ≤ |Real.log C_conv| + (M_conv : ℝ) * (2 * Real.log (T + 3)) :=
              add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_left h2T5 (Nat.cast_nonneg _))
          _ ≤ |Real.log C_conv| * Real.log (T + 3) + (M_conv : ℝ) * 2 * Real.log (T + 3) +
                1 * Real.log (T + 3) := by
              have h1 := le_mul_of_one_le_right (abs_nonneg (Real.log C_conv)) hlogT_ge1
              linarith
          _ = M_BC := by dsimp only [M_BC, M₁]; ring
      let z : ℂ := s - s₀
      have hz_norm : ‖z‖ = (1 + η) - s.re := by
        have hz_eq : z = (((1 + η) - s.re : ℝ) : ℂ) * (-1) := by
          apply Complex.ext
          · simp [z, s₀]
          · simp [z, s₀]
        rw [hz_eq, norm_mul, norm_neg, norm_one, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      have hz_lo : η / 2 ≤ ‖z‖ := by rw [hz_norm]; linarith
      have hz_hi : ‖z‖ ≤ (3 / 2) * η := by rw [hz_norm]; linarith
      have hz_ball : z ∈ Metric.ball 0 R := by
        rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith
      have hBC := Complex.borelCaratheodory hMBC_pos hf_diff_ball hf_re_le hR hz_ball
      have hsz : s₀ + z = s := by simp [z]
      rw [hsz] at hBC
      have hf0_bd : ‖h_F (s₀ + 0)‖ ≤ C_c0 * Real.log (T + 3) := by
        rw [add_zero, hhF_dir hs₀_V]
        dsimp only [f_dir]
        refine (norm_add_le _ _).trans ?_
        have heul0 := heul η hη_pos (by linarith) s₀ (by simp [s₀])
        have hlog0 : ‖if F.char.character = 1 then Complex.log (s₀ - 1) else 0‖ ≤
            1 / η + Real.log (T + 3) + Real.pi := by
          split_ifs
          · refine norm_log_le_of_bounds (r_lo := η) (r_hi := T + 3)
              hη_pos (by linarith) ?_ ?_
            · calc
                η = (s₀ - 1).re := by simp [s₀]
                _ ≤ ‖s₀ - 1‖ := Complex.re_le_norm _
            · calc
                ‖s₀ - 1‖ ≤ |(s₀ - 1).re| + |(s₀ - 1).im| := Complex.norm_le_abs_re_add_abs_im _
                _ = η + |s.im| := by simp [s₀, abs_of_pos hη_pos]
                _ ≤ T + 3 := by linarith
          · rw [norm_zero]; positivity
        calc
          ‖factorEulerLog F s₀‖ + ‖if F.char.character = 1 then Complex.log (s₀ - 1) else 0‖
            ≤ C_eul / η + (1 / η + Real.log (T + 3) + Real.pi) := add_le_add heul0 hlog0
          _ = (C_eul + 1) * (1 / η) + Real.log (T + 3) + Real.pi := by ring
          _ ≤ (C_eul + 1) * (K_inv * Real.log (T + 3)) + Real.log (T + 3) +
                Real.pi * Real.log (T + 3) := by
              have hpi : Real.pi ≤ Real.pi * Real.log (T + 3) :=
                le_mul_of_one_le_right Real.pi_pos.le hlogT_ge1
              linarith [mul_le_mul_of_nonneg_left hinv_η (by positivity : 0 ≤ C_eul + 1)]
          _ ≤ C_c0 * Real.log (T + 3) := by
              dsimp only [C_c0]
              have hpos_log : 0 ≤ Real.log (T + 3) := by positivity
              have hk : 0 ≤ K_inv * Real.log (T + 3) := mul_nonneg hKinv_pos.le hpos_log
              linarith
      have hdenom : η / 2 ≤ R - ‖z‖ := by dsimp only [R]; linarith
      have hterm1 : 2 * M_BC * ‖z‖ / (R - ‖z‖) ≤ 6 * M_BC := by
        rw [div_le_iff₀ (by linarith)]
        calc
          2 * M_BC * ‖z‖ ≤ 2 * M_BC * ((3 / 2) * η) :=
            mul_le_mul_of_nonneg_left hz_hi (by positivity)
          _ = 6 * M_BC * (η / 2) := by ring
          _ ≤ 6 * M_BC * (R - ‖z‖) := mul_le_mul_of_nonneg_left hdenom (by positivity)
      have hterm2 : ‖h_F (s₀ + 0)‖ * (R + ‖z‖) / (R - ‖z‖) ≤ 7 * C_c0 * Real.log (T + 3) := by
        rw [div_le_iff₀ (by linarith)]
        calc
          ‖h_F (s₀ + 0)‖ * (R + ‖z‖)
            ≤ (C_c0 * Real.log (T + 3)) * (2 * η + (3 / 2) * η) :=
              mul_le_mul hf0_bd (by dsimp only [R]; linarith) (by positivity) (by positivity)
          _ = 7 * C_c0 * Real.log (T + 3) * (η / 2) := by ring
          _ ≤ 7 * C_c0 * Real.log (T + 3) * (R - ‖z‖) :=
              mul_le_mul_of_nonneg_left hdenom (by positivity)
      have hCF_ge2 : 6 * M₁ + 7 * C_c0 ≤ C_F := by
        have hpos_pre : 0 ≤ 2 * (C_eul + 1) * K_inv + 1 + Real.pi := by positivity
        have h1 : 6 * M₁ + 7 * C_c0 ≤
            2 * (C_eul + 1) * K_inv + 1 + Real.pi + 6 * M₁ + 7 * C_c0 := by linarith
        exact h1.trans (le_max_right _ _)
      calc
        ‖h_F s‖
          ≤ 2 * M_BC * ‖z‖ / (R - ‖z‖) + ‖h_F (s₀ + 0)‖ * (R + ‖z‖) / (R - ‖z‖) := hBC
        _ ≤ 6 * M_BC + 7 * C_c0 * Real.log (T + 3) := add_le_add hterm1 hterm2
        _ = (6 * M₁ + 7 * C_c0) * Real.log (T + 3) := by dsimp only [M_BC]; ring
        _ ≤ C_F * Real.log (T + 3) := mul_le_mul_of_nonneg_right hCF_ge2 (by positivity)

end NumberTheory
